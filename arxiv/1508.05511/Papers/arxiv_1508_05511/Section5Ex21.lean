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
# Section 5 Worked Computations and Errata: `ex 21` (`arXiv:1508.05511` `v1`)

Formalizes the complete explicit `s, y', h, Q, g` equations, scaled Taylor congruences, elimination
isomorphism `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)`, localization equivalence, and errata disproofs for
Example 24 (`main.tex:637-733`):

* `ex14DToTarget`: canonical `cuspLocalRing`-algebra map `ex14D →ₐ[cuspLocalRing] ex4TargetRing`.
* `sec5Ex21YPrime`, `sec5Ex21HPoly`, `sec5Ex21Q1`, `sec5Ex21Q2`: exact `y'`, `h₁..h₄`, `Q₁, Q₂`.
* `sec5Ex21_computation`: verifies `y'`, `P(y') = x₂²`, `f₁(y') = f₂(y') = 0`,
  `scaledTaylorH = sec5Ex21HPoly`, `(∂f/∂Y) * G = P diag(..., T₁, T₄)`, `Q₁, Q₂`,
  `g₁ = Q₁ + T₁`, `g₂ = Q₂ + T₄`, `I(Y) ⊆ (h, g)`, `D₁₄[Y, T] / (h, g) ≃ₐ[D₁₄] D₁₄[T] / (g)`,
  and localization invariance (`main.tex:637-733`).
* `sec5Ex21_printed_errata`: disproves `main.tex:657, 673, 718, 728`.

## Formalization notes

* `main.tex:657` (`ex 21`): prints `+ 1/(2a₁a₃+a₁)` in `h₄` (contradicting `- 1/(2a₁a₃+a₁)` at
  `main.tex:702` and `f₂(y') = 0`).
* `main.tex:718` (`ex 21`): prints `f[2] = Y₁ Y₄ + 2 Y₂ Y₄ - x₂²` instead of `- x₂`.
* `main.tex:673, 728` (`ex 21`): prints `g₂ = Q₂ + T₂` instead of `Q₂ + T₄`.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section Section5Ex21

private lemma ex14D_relations :
    let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
    let a₁ : ex14D := mkD (X 0)
    let a₃ : ex14D := mkD (X 1)
    let a : ex14D := mkD (X 2)
    a₃ ^ 2 + a₃ + 1 = 0 ∧ 3 * a₁ * a + 2 * a₃ + 1 = 0 ∧ (2 * a₁ * a₃ + a₁) * a = 1 := by
  intro mkD a₁ a₃ a
  have hr1 : 3 * a₁ * a + 2 * a₃ + 1 = 0 := by
    have h0 : mkD (3 * X 0 * X 2 + 2 * X 1 + 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
    simpa [a₁, a₃, a, map_add, map_mul, map_one, map_ofNat] using h0
  have hr2 : a₃ ^ 2 + a₃ + 1 = 0 := by
    have h0 : mkD (X 1 ^ 2 + X 1 + 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
    simpa [a₃, map_add, map_pow, map_one] using h0
  let inv3 : ex14D := algebraMap cuspLocalRing ex14D (algebraMap ℚ cuspLocalRing (1 / 3))
  have h13 : 3 * inv3 = 1 := by
    have hq : (3 : cuspLocalRing) * algebraMap ℚ cuspLocalRing (1 / 3) = 1 := by
      rw [← map_ofNat (algebraMap ℚ cuspLocalRing) 3, ← map_mul]; norm_num
    dsimp only [inv3]
    rw [← map_ofNat (algebraMap cuspLocalRing ex14D) 3, ← map_mul, hq, map_one]
  have h3w : 3 * ((2 * a₁ * a₃ + a₁) * a - 1) = 0 := by
    linear_combination (2 * a₃ + 1) * hr1 - 4 * hr2
  refine ⟨hr2, hr1, ?_⟩
  linear_combination inv3 * h3w - ((2 * a₁ * a₃ + a₁) * a - 1) * h13

private lemma ex14D_twoA3One_sq :
    let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
    let a₃ : ex14D := mkD (X 1)
    (2 * a₃ + 1) ^ 2 = -3 := by
  intro mkD a₃
  have hr2 : a₃ ^ 2 + a₃ + 1 = 0 := ex14D_relations.1
  linear_combination 4 * hr2

/-- Canonical `ex14D`-algebra morphism `ex14D →ₐ[cuspLocalRing] ex4TargetRing` sending
`(a₁, a₃, a) ↦ (ex4a1, ex4a3, (2 * ex4a1 * ex4a3 + ex4a1)⁻¹)`. -/
noncomputable def ex14DToTarget : ex14D →ₐ[cuspLocalRing] ex4TargetRing :=
  let a : ex4Field := ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2))
  let ha_rel₀ : (2 * ex4a1 * ex4a3 + ex4a1) * a = 1 := by
    dsimp only [a]; rw [ex4ParamToField_X2]; exact ex4_isUnit_deriv.mul_val_inv
  let ha_rel : 3 * ex4a1 * a + 2 * ex4a3 + 1 = 0 := by
    linear_combination 4 * ex4a1 * a * ex4a3_sq - (2 * ex4a3 + 1) * ha_rel₀
  Ideal.Quotient.liftₐ ex14DIdeal
    (aeval ![algebraMap ex4Field ex4TargetRing ex4a1, algebraMap ex4Field ex4TargetRing ex4a3,
      algebraMap ex4Field ex4TargetRing a]) fun p hp ↦ by
    have hker : ex14DIdeal ≤ RingHom.ker
        (aeval ![algebraMap ex4Field ex4TargetRing ex4a1, algebraMap ex4Field ex4TargetRing ex4a3,
          algebraMap ex4Field ex4TargetRing a] :
          MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing).toRingHom := by
      have hdi : ex14DIdeal = Ideal.span {3 * X 0 * X 2 + 2 * X 1 + 1, X 1 ^ 2 + X 1 + 1} := rfl
      rw [hdi, Ideal.span_le]
      rintro q (rfl | rfl)
      · change aeval _ (3 * X 0 * X 2 + 2 * X 1 + 1) = 0
        have h := congrArg (algebraMap ex4Field ex4TargetRing) ha_rel
        simpa [map_add, map_mul, map_one, map_ofNat] using h
      · change aeval _ (X 1 ^ 2 + X 1 + 1) = 0
        have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
        simpa [map_add, map_pow, map_one] using h
    exact hker hp

/-- `y' = (a₁ x₂, a₁ a₃ x₂, a₁ ∑_{i=0}^6 x₁^i/i!, (2a₁a₃ + a₁)⁻¹)` in `ex 21` (`main.tex:650-657`,
corrected sign `+1/(2a₁a₃ + a₁)` from `main.tex:702`). -/
@[expose] noncomputable def sec5Ex21YPrime : Fin 4 → ex14D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let a₁ : ex14D := mkD (X 0)
  let a₃ : ex14D := mkD (X 1)
  let a : ex14D := mkD (X 2)
  let x₁ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX1
  let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
  let y₃ : ex14D := a₁ * ∑ i ∈ Finset.range 7,
    algebraMap cuspLocalRing ex14D (algebraMap ℚ cuspLocalRing (1 / (Nat.factorial i : ℚ))) *
      x₁ ^ i
  ![a₁ * x₂, a₁ * a₃ * x₂, y₃, a]

/-- Linear relations `h₁..h₄` of `ex 21` (`main.tex:650-656, 700-702`), with `h₄` constant
`-1/(2a₁a₃+a₁)` matching `Singular` output `main.tex:702`. -/
@[expose] noncomputable def sec5Ex21HPoly : Fin 4 → MvPolynomial (Fin 4 ⊕ Fin 4) ex14D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let a₁ : ex14D := mkD (X 0)
  let a₃ : ex14D := mkD (X 1)
  let wInv : ex14D := mkD (X 2)
  let twInv : ex14D := a₁ * wInv
  let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
  let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
  let h₁ : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D :=
    X (Sum.inl 0) - C (x₂ ^ 4) * X (Sum.inr 2) - C (sec5Ex21YPrime 0)
  let h₂ : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D :=
    X (Sum.inl 1) - C (x₂ ^ 3 * wInv) * X (Sum.inr 0) +
      C ((a₃ * x₂ ^ 4 + 2 * x₂ ^ 4) * twInv) * X (Sum.inr 2) - C (sec5Ex21YPrime 1)
  let h₃ : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D :=
    X (Sum.inl 2) - C (x₂ ^ 4) * X (Sum.inr 1) - C (sec5Ex21YPrime 2)
  let h₄ : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D :=
    X (Sum.inl 3) + C (2 * x₂ ^ 2 * wInv ^ 3) * X (Sum.inr 0) -
      C (3 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 3) * X (Sum.inr 2) -
      C (x₂ ^ 3 * wInv) * X (Sum.inr 3) - C (sec5Ex21YPrime 3)
  ![h₁, h₂, h₃, h₄]

/-- Quadratic remainder `Q₁` of `ex 21` (`main.tex:662-664`). -/
@[expose] noncomputable def sec5Ex21Q1 : MvPolynomial (Fin 4) ex14D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let a₃ : ex14D := mkD (X 1)
  let wInv : ex14D := mkD (X 2)
  let twInv : ex14D := mkD (X 0) * wInv
  let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
  let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
  C (x₂ ^ 2 * wInv ^ 2) * X 0 ^ 2 - C (3 * x₂ ^ 3 * a₁Inv * twInv ^ 2) * X 0 * X 2 +
    C ((3 * a₃ ^ 2 + 3 * a₃ + 3) * x₂ ^ 4 * twInv ^ 2) * X 2 ^ 2

/-- Quadratic remainder `Q₂` of `ex 21` (`main.tex:665-666`). -/
@[expose] noncomputable def sec5Ex21Q2 : MvPolynomial (Fin 4) ex14D :=
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let a₃ : ex14D := mkD (X 1)
  let wInv : ex14D := mkD (X 2)
  let twInv : ex14D := mkD (X 0) * wInv
  let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
  let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
  C (-4 * x₂ * wInv ^ 4) * X 0 ^ 2 + C (12 * x₂ ^ 2 * a₁Inv ^ 3 * twInv ^ 4) * X 0 * X 2 -
    C (9 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 4) * X 2 ^ 2 +
    C (2 * x₂ ^ 2 * wInv ^ 2) * X 0 * X 3 - C (3 * x₂ ^ 3 * a₁Inv * twInv ^ 2) * X 2 * X 3

@[elab_as_elim]
private lemma fin4_elim {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i <;> assumption

@[elab_as_elim]
private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i <;> assumption

private noncomputable abbrev sec5Ex21MkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D :=
  Ideal.Quotient.mk ex14DIdeal
private noncomputable abbrev sec5Ex21A1 : ex14D := sec5Ex21MkD (X 0)
private noncomputable abbrev sec5Ex21A3 : ex14D := sec5Ex21MkD (X 1)
private noncomputable abbrev sec5Ex21WInv : ex14D := sec5Ex21MkD (X 2)

private lemma sec5Ex21G'_def' (R : Type*) [CommRing R] :
    sec5Ex21G' R = Matrix.of ![![0, 0, (X 0 + 2 * X 1) ^ 2, 0],
      ![X 0 + 2 * X 1, 0, -2 * X 0 ^ 2 - 5 * X 0 * X 1 - 2 * X 1 ^ 2, 0],
      ![0, (X 0 + 2 * X 1) ^ 2, 0, 0], ![-2 * X 3, 0, 3 * X 0 * X 3, X 0 + 2 * X 1]] := rfl

private lemma sec5Ex21G_def' (R : Type*) [CommRing R] :
    sec5Ex21G R = (X 3 ^ 2 : MvPolynomial (Fin 4) R) • sec5Ex21G' R := rfl

private lemma sec5Ex21_G₀ :
    let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
    let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
    let a₁ : ex14D := mkD (X 0)
    let a₃ : ex14D := mkD (X 1)
    let wInv : ex14D := mkD (X 2)
    let twInv : ex14D := a₁ * wInv
    let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
    let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
    ∀ i j : Fin 4, G₀ i j = ![![0, 0, x₂ ^ 2, 0],
      ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
      ![0, x₂ ^ 2, 0, 0],
      ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] i j := by
  intro x₂ mkD a₁ a₃ wInv twInv a₁Inv G₀ i j
  have hr2 : a₃ ^ 2 + a₃ + 1 = 0 := ex14D_relations.1
  have hw : (2 * a₁ * a₃ + a₁) * wInv = 1 := ex14D_relations.2.2
  have h2a3sq : (2 * a₃ + 1) ^ 2 = -3 := ex14D_twoA3One_sq
  have ha1_inv : a₁ * a₁Inv = 1 := by dsimp only [a₁Inv]; linear_combination hw
  have h2a3_inv : (2 * a₃ + 1) * twInv = 1 := by dsimp only [twInv]; linear_combination hw
  have htw3 : 3 * twInv ^ 2 = -1 := by
    linear_combination twInv ^ 2 * h2a3sq - ((2 * a₃ + 1) * twInv + 1) * h2a3_inv
  have hy0 : sec5Ex21YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex21YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex21YPrime 3 = wInv := rfl
  induction i using fin4_elim <;> induction j using fin4_elim
  all_goals try (simp [G₀, sec5Ex21G_def', sec5Ex21G'_def']; done)
  · have hl : G₀ 0 2 = wInv ^ 2 * (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) ^ 2 := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy0, hy1, hy3]
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 0 2 = x₂ ^ 2 := rfl
    rw [hl, hr]
    rw [show wInv ^ 2 * (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) ^ 2 =
      x₂ ^ 2 * ((2 * a₁ * a₃ + a₁) * wInv) ^ 2 by ring, hw, one_pow, mul_one]
  · have hl : G₀ 1 0 = wInv ^ 2 * (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy0, hy1, hy3]
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 1 0 = x₂ * wInv := rfl
    rw [hl, hr]; linear_combination x₂ * wInv * hw
  · have hl : G₀ 1 2 = wInv ^ 2 * (-(2 * (a₁ * x₂) ^ 2) - 5 * (a₁ * x₂) * (a₁ * a₃ * x₂) -
        2 * (a₁ * a₃ * x₂) ^ 2) := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy0, hy1, hy3]
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 1 2 = -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv := rfl
    rw [hl, hr]
    have h2a : -(2 * (a₁ * x₂) ^ 2) - 5 * (a₁ * x₂) * (a₁ * a₃ * x₂) -
        2 * (a₁ * a₃ * x₂) ^ 2 = -3 * a₁ ^ 2 * a₃ * x₂ ^ 2 := by
      linear_combination -2 * a₁ ^ 2 * x₂ ^ 2 * hr2
    calc wInv ^ 2 * (-(2 * (a₁ * x₂) ^ 2) - 5 * (a₁ * x₂) * (a₁ * a₃ * x₂) -
          2 * (a₁ * a₃ * x₂) ^ 2)
        = -(3 * twInv ^ 2) * a₃ * x₂ ^ 2 := by rw [h2a]; dsimp only [twInv]; ring
      _ = a₃ * x₂ ^ 2 := by rw [htw3]; ring
      _ = a₃ * ((2 * a₃ + 1) * twInv) * x₂ ^ 2 := by rw [h2a3_inv, mul_one]
      _ = -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv := by
          linear_combination 2 * twInv * x₂ ^ 2 * hr2
  · have hl : G₀ 2 1 = wInv ^ 2 * (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) ^ 2 := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy0, hy1, hy3]
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 2 1 = x₂ ^ 2 := rfl
    rw [hl, hr]
    rw [show wInv ^ 2 * (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) ^ 2 =
      x₂ ^ 2 * ((2 * a₁ * a₃ + a₁) * wInv) ^ 2 by ring, hw, one_pow, mul_one]
  · have hl : G₀ 3 0 = -(2 * wInv ^ 3) := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy3]; ring
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 3 0 = -2 * wInv ^ 3 := rfl
    rw [hl, hr]; ring
  · have hl : G₀ 3 2 = wInv ^ 2 * (3 * (a₁ * x₂) * wInv) := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy0, hy3]
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 3 2 = 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3 := rfl
    rw [hl, hr]
    calc wInv ^ 2 * (3 * (a₁ * x₂) * wInv)
        = 3 * x₂ * (a₁ * a₁Inv) ^ 2 * (a₁ * wInv ^ 3) := by rw [ha1_inv, one_pow, mul_one]; ring
      _ = 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3 := by dsimp only [twInv]; ring
  · have hl : G₀ 3 3 = wInv ^ 2 * (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) := by
      simp [G₀, sec5Ex21G_def', sec5Ex21G'_def', hy0, hy1, hy3]
    have hr : (![![0, 0, x₂ ^ 2, 0],
        ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
        ![0, x₂ ^ 2, 0, 0],
        ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] :
        Matrix (Fin 4) (Fin 4) ex14D) 3 3 = x₂ * wInv := rfl
    rw [hl, hr]; linear_combination x₂ * wInv * hw

private lemma sec5Ex21_hH_eq :
    let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
    ∀ k : Fin 4, scaledTaylorH 1 (x₂ ^ 2) sec5Ex21YPrime G₀ k = sec5Ex21HPoly k := by
  intro x₂ G₀ k
  let a₃ : ex14D := sec5Ex21A3
  let wInv : ex14D := sec5Ex21WInv
  let twInv : ex14D := sec5Ex21A1 * wInv
  let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
  have hG₀ : ∀ i j : Fin 4, G₀ i j = ![![0, 0, x₂ ^ 2, 0],
      ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
      ![0, x₂ ^ 2, 0, 0],
      ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] i j := sec5Ex21_G₀
  rw [scaledTaylorH_def]
  induction k using fin4_elim
  · have hp0 : sec5Ex21HPoly 0 =
        X (Sum.inl 0) - C (x₂ ^ 4) * X (Sum.inr 2) - C (sec5Ex21YPrime 0) := rfl
    rw [hp0, Fin.sum_univ_four, show G₀ 0 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 2 = x₂ ^ 2 from by rw [hG₀]; rfl,
      show G₀ 0 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add, C_1, one_mul]
    rw [← mul_assoc, ← map_mul, show x₂ ^ 2 * x₂ ^ 2 = x₂ ^ 4 by ring]; ring
  · have hp1 : sec5Ex21HPoly 1 = X (Sum.inl 1) - C (x₂ ^ 3 * wInv) * X (Sum.inr 0) +
        C ((a₃ * x₂ ^ 4 + 2 * x₂ ^ 4) * twInv) * X (Sum.inr 2) - C (sec5Ex21YPrime 1) := rfl
    rw [hp1, Fin.sum_univ_four, show G₀ 1 0 = x₂ * wInv from by rw [hG₀]; rfl,
      show G₀ 1 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 1 2 = -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv from by rw [hG₀]; rfl,
      show G₀ 1 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, C_1, one_mul, mul_add, ← mul_assoc, ← map_mul]
    rw [show x₂ ^ 2 * x₂ * wInv = x₂ ^ 3 * wInv by ring,
      show x₂ ^ 2 * -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv = -((a₃ * x₂ ^ 4 + 2 * x₂ ^ 4) * twInv)
        by ring, map_neg]
    ring
  · have hp2 : sec5Ex21HPoly 2 =
        X (Sum.inl 2) - C (x₂ ^ 4) * X (Sum.inr 1) - C (sec5Ex21YPrime 2) := rfl
    rw [hp2, Fin.sum_univ_four, show G₀ 2 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 2 1 = x₂ ^ 2 from by rw [hG₀]; rfl,
      show G₀ 2 2 = 0 from by rw [hG₀]; rfl,
      show G₀ 2 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add, C_1, one_mul]
    rw [← mul_assoc, ← map_mul, show x₂ ^ 2 * x₂ ^ 2 = x₂ ^ 4 by ring]; ring
  · have hp3 : sec5Ex21HPoly 3 = X (Sum.inl 3) + C (2 * x₂ ^ 2 * wInv ^ 3) * X (Sum.inr 0) -
        C (3 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 3) * X (Sum.inr 2) -
        C (x₂ ^ 3 * wInv) * X (Sum.inr 3) - C (sec5Ex21YPrime 3) := rfl
    rw [hp3, Fin.sum_univ_four, show G₀ 3 0 = -2 * wInv ^ 3 from by rw [hG₀]; rfl,
      show G₀ 3 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 3 2 = 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3 from by rw [hG₀]; rfl,
      show G₀ 3 3 = x₂ * wInv from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, C_1, one_mul, mul_add, ← mul_assoc, ← map_mul]
    rw [show x₂ ^ 2 * -2 * wInv ^ 3 = -(2 * x₂ ^ 2 * wInv ^ 3) by ring,
      show x₂ ^ 2 * 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3 = 3 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 3 by ring,
      show x₂ ^ 2 * x₂ * wInv = x₂ ^ 3 * wInv by ring, map_neg]
    ring

private lemma sec5Ex21_Q1 :
    let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
    taylorScaledQuadRemainder 1 (x₂ ^ 2) sec5Ex21YPrime G₀ 2 (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) =
      sec5Ex21Q1 := by
  intro x₂ G₀
  let a₃ : ex14D := sec5Ex21A3
  let wInv : ex14D := sec5Ex21WInv
  let twInv : ex14D := sec5Ex21A1 * wInv
  let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
  let inv3 : ex14D := algebraMap cuspLocalRing ex14D (algebraMap ℚ cuspLocalRing (1 / 3))
  have hr2 : a₃ ^ 2 + a₃ + 1 = 0 := ex14D_relations.1
  have hw : (2 * sec5Ex21A1 * a₃ + sec5Ex21A1) * wInv = 1 := ex14D_relations.2.2
  have h2a3sq : (2 * a₃ + 1) ^ 2 = -3 := ex14D_twoA3One_sq
  have h2a3_inv : (2 * a₃ + 1) * twInv = 1 := by dsimp only [twInv]; linear_combination hw
  have h13 : (1 : ex14D) = inv3 * 3 := by
    have hq : algebraMap ℚ cuspLocalRing (1 / 3) * (3 : cuspLocalRing) = 1 := by
      rw [← map_ofNat (algebraMap ℚ cuspLocalRing) 3, ← map_mul]; norm_num
    dsimp only [inv3]
    rw [← map_ofNat (algebraMap cuspLocalRing ex14D) 3, ← map_mul, hq, map_one]
  have htw3 : 3 * twInv ^ 2 = -1 := by
    linear_combination twInv ^ 2 * h2a3sq - ((2 * a₃ + 1) * twInv + 1) * h2a3_inv
  have hG₀ : ∀ i j : Fin 4, G₀ i j = ![![0, 0, x₂ ^ 2, 0],
      ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
      ![0, x₂ ^ 2, 0, 0],
      ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] i j := sec5Ex21_G₀
  have hsum01 : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1).sum (fun _ m ↦ m) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have htf1 : taylor sec5Ex21YPrime (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 4) ex14D) =
      (C (sec5Ex21YPrime 0 ^ 2 + sec5Ex21YPrime 0 * sec5Ex21YPrime 1 + sec5Ex21YPrime 1 ^ 2) +
        ∑ k : Fin 4, C (![2 * sec5Ex21YPrime 0 + sec5Ex21YPrime 1,
          sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1, 0, 0] k) * X k) +
        (monomial (Finsupp.single 0 2) 1 + monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 +
          monomial (Finsupp.single 1 2) 1) := by
    have hv2 : (![2 * sec5Ex21YPrime 0 + sec5Ex21YPrime 1,
        sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1, 0, 0] : Fin 4 → ex14D) 2 = 0 := rfl
    have hv3 : (![2 * sec5Ex21YPrime 0 + sec5Ex21YPrime 1,
        sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1, 0, 0] : Fin 4 → ex14D) 3 = 0 := rfl
    have hm02 : monomial (Finsupp.single (0 : Fin 4) 2) (1 : ex14D) = X 0 ^ 2 := by
      rw [X_pow_eq_monomial]
    have hm12 : monomial (Finsupp.single (1 : Fin 4) 2) (1 : ex14D) = X 1 ^ 2 := by
      rw [X_pow_eq_monomial]
    have hm01 : monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1) (1 : ex14D) =
        X 0 * X 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
    simp only [map_add, map_mul, map_pow, taylor_X, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, C_0, zero_mul, add_zero,
      hm02, hm12, hm01, map_ofNat]
    ring
  have hrow0 : ∑ j : Fin 4, C (G₀ 0 j) * X j = C (x₂ ^ 2) * X 2 := by
    rw [Fin.sum_univ_four, show G₀ 0 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 2 = x₂ ^ 2 from by rw [hG₀]; rfl,
      show G₀ 0 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add]
  have hrow1 : ∑ j : Fin 4, C (G₀ 1 j) * X j =
      C (x₂ * wInv) * X 0 + C (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv) * X 2 := by
    rw [Fin.sum_univ_four, show G₀ 1 0 = x₂ * wInv from by rw [hG₀]; rfl,
      show G₀ 1 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 1 2 = -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv from by rw [hG₀]; rfl,
      show G₀ 1 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero]
  rw [taylorScaledQuadRemainder_eq_quadTrunc, htf1, taylorQuadTrunc_add,
    taylorQuadTrunc_of_totalDegree_le_one _ _ _ _ (totalDegree_linear_form _ _), zero_add,
    taylorQuadTrunc_add, taylorQuadTrunc_add,
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum01]),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by simp), hsum01]
  simp only [Finsupp.sum_single_index, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Fin.prod_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero,
    pow_zero, mul_one, Nat.sub_self, C_1, one_mul]
  rw [hrow0, hrow1]
  have hcoeff0 : x₂ ^ 2 * wInv ^ 2 = (x₂ * wInv) ^ 2 := by ring
  have hw_split : wInv = a₁Inv * twInv := by
    dsimp only [a₁Inv, twInv]; linear_combination -wInv * hw
  have hcoeff1 : -(3 * x₂ ^ 3 * a₁Inv * twInv ^ 2) =
      x₂ ^ 2 * (x₂ * wInv) + 2 * ((x₂ * wInv) * (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv)) := by
    rw [hw_split]; linear_combination x₂ ^ 3 * a₁Inv * twInv * h2a3_inv
  have hcoeff2 : (3 * a₃ ^ 2 + 3 * a₃ + 3) * x₂ ^ 4 * twInv ^ 2 =
      (x₂ ^ 2) ^ 2 + x₂ ^ 2 * (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv) +
        (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv) ^ 2 := by
    have h0 : 3 * a₃ ^ 2 + 3 * a₃ + 3 = 0 := by linear_combination 3 * hr2
    have hsq : 1 - (a₃ + 2) * twInv + (a₃ + 2) ^ 2 * twInv ^ 2 = 0 := by
      have hm : 3 * (1 - (a₃ + 2) * twInv + (a₃ + 2) ^ 2 * twInv ^ 2) = 0 := by
        linear_combination (a₃ + 2) ^ 2 * htw3 - (1 + 6 * twInv) * hr2 + 3 * a₃ * h2a3_inv
      linear_combination (1 - (a₃ + 2) * twInv + (a₃ + 2) ^ 2 * twInv ^ 2) * h13 + inv3 * hm
    linear_combination x₂ ^ 4 * twInv ^ 2 * h0 - x₂ ^ 4 * hsq
  rw [show sec5Ex21Q1 = C (x₂ ^ 2 * wInv ^ 2) * X 0 ^ 2 +
      C (-(3 * x₂ ^ 3 * a₁Inv * twInv ^ 2)) * X 0 * X 2 +
      C ((3 * a₃ ^ 2 + 3 * a₃ + 3) * x₂ ^ 4 * twInv ^ 2) * X 2 ^ 2 by
    dsimp only [sec5Ex21Q1, x₂, a₃, wInv, twInv, a₁Inv, sec5Ex21A1, sec5Ex21A3, sec5Ex21WInv,
      sec5Ex21MkD]
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, C_1]; ring]
  rw [hcoeff0, hcoeff1, hcoeff2]
  simp only [map_mul, map_pow, map_add, map_neg, map_ofNat]
  ring

private lemma sec5Ex21_Q2 :
    let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
    let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
    taylorScaledQuadRemainder 1 (x₂ ^ 2) sec5Ex21YPrime G₀ 2
      ((X 0 + 2 * X 1) * X 3 - C x₂) = sec5Ex21Q2 := by
  intro x₂ G₀
  let a₃ : ex14D := sec5Ex21A3
  let wInv : ex14D := sec5Ex21WInv
  let twInv : ex14D := sec5Ex21A1 * wInv
  let a₁Inv : ex14D := (2 * a₃ + 1) * wInv
  have hw : (2 * sec5Ex21A1 * a₃ + sec5Ex21A1) * wInv = 1 := ex14D_relations.2.2
  have h2a3_inv : (2 * a₃ + 1) * twInv = 1 := by dsimp only [twInv]; linear_combination hw
  have hw_split : wInv = a₁Inv * twInv := by
    dsimp only [a₁Inv, twInv]; linear_combination -wInv * hw
  have hG₀ : ∀ i j : Fin 4, G₀ i j = ![![0, 0, x₂ ^ 2, 0],
      ![x₂ * wInv, 0, -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv, 0],
      ![0, x₂ ^ 2, 0, 0],
      ![-2 * wInv ^ 3, 0, 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3, x₂ * wInv]] i j := sec5Ex21_G₀
  have hsum03 : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1).sum (fun _ m ↦ m) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hsum13 : (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1).sum (fun _ m ↦ m) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have htf2 : taylor sec5Ex21YPrime ((X 0 + 2 * X 1) * X 3 - C x₂ : MvPolynomial (Fin 4) ex14D) =
      (C ((sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1) * sec5Ex21YPrime 3 - x₂) +
        ∑ k : Fin 4, C (![sec5Ex21YPrime 3, 2 * sec5Ex21YPrime 3, 0,
          sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1] k) * X k) +
        (monomial (Finsupp.single 0 1 + Finsupp.single 3 1) 1 +
          monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 2) := by
    have hv2 : (![sec5Ex21YPrime 3, 2 * sec5Ex21YPrime 3, 0,
        sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1] : Fin 4 → ex14D) 2 = 0 := rfl
    have hv3 : (![sec5Ex21YPrime 3, 2 * sec5Ex21YPrime 3, 0,
        sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1] : Fin 4 → ex14D) 3 =
        sec5Ex21YPrime 0 + 2 * sec5Ex21YPrime 1 := rfl
    have hm03 : monomial (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1) (1 : ex14D) =
        X 0 * X 3 := by
      rw [X, X, monomial_mul_monomial, one_mul]
    have hm13 : monomial (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1) (2 : ex14D) =
        2 * (X 1 * X 3) := by
      rw [show (2 : MvPolynomial (Fin 4) ex14D) = C 2 by rw [map_ofNat], X, X,
        monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    simp only [map_sub, map_mul, map_add, map_ofNat, taylor_X, taylor_C, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, hv2, hv3, C_0, zero_mul, add_zero, hm03, hm13]
    ring
  have hrow0 : ∑ j : Fin 4, C (G₀ 0 j) * X j = C (x₂ ^ 2) * X 2 := by
    rw [Fin.sum_univ_four, show G₀ 0 0 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 0 2 = x₂ ^ 2 from by rw [hG₀]; rfl,
      show G₀ 0 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero, zero_add]
  have hrow1 : ∑ j : Fin 4, C (G₀ 1 j) * X j =
      C (x₂ * wInv) * X 0 + C (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv) * X 2 := by
    rw [Fin.sum_univ_four, show G₀ 1 0 = x₂ * wInv from by rw [hG₀]; rfl,
      show G₀ 1 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 1 2 = -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv from by rw [hG₀]; rfl,
      show G₀ 1 3 = 0 from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero]
  have hrow3 : ∑ j : Fin 4, C (G₀ 3 j) * X j =
      C (-2 * wInv ^ 3) * X 0 + C (3 * x₂ * a₁Inv ^ 2 * twInv ^ 3) * X 2 +
        C (x₂ * wInv) * X 3 := by
    rw [Fin.sum_univ_four, show G₀ 3 0 = -2 * wInv ^ 3 from by rw [hG₀]; rfl,
      show G₀ 3 1 = 0 from by rw [hG₀]; rfl,
      show G₀ 3 2 = 3 * x₂ * a₁Inv ^ 2 * twInv ^ 3 from by rw [hG₀]; rfl,
      show G₀ 3 3 = x₂ * wInv from by rw [hG₀]; rfl]
    simp only [C_0, zero_mul, add_zero]
  rw [taylorScaledQuadRemainder_eq_quadTrunc, htf2, taylorQuadTrunc_add,
    taylorQuadTrunc_of_totalDegree_le_one _ _ _ _ (totalDegree_linear_form _ _), zero_add,
    taylorQuadTrunc_add, taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum03]),
    taylorQuadTrunc_monomial _ _ _ _ _ _ (by rw [hsum13]), hsum03, hsum13]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.prod_univ_four,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, pow_zero, mul_one,
    Nat.sub_self, C_1, one_mul]
  rw [hrow0, hrow1, hrow3]
  have hcoeff00 : -4 * x₂ * wInv ^ 4 = 2 * ((x₂ * wInv) * (-2 * wInv ^ 3)) := by ring
  have hcoeff02 : 12 * x₂ ^ 2 * a₁Inv ^ 3 * twInv ^ 4 =
      x₂ ^ 2 * (-2 * wInv ^ 3) + 2 * ((x₂ * wInv) * (3 * x₂ * a₁Inv ^ 2 * twInv ^ 3) +
        -(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv * (-2 * wInv ^ 3)) := by
    rw [hw_split]; linear_combination -2 * x₂ ^ 2 * a₁Inv ^ 3 * twInv ^ 3 * h2a3_inv
  have hcoeff22 : -(9 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 4) =
      x₂ ^ 2 * (3 * x₂ * a₁Inv ^ 2 * twInv ^ 3) +
        2 * (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv * (3 * x₂ * a₁Inv ^ 2 * twInv ^ 3)) := by
    linear_combination 3 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 3 * h2a3_inv
  have hcoeff03 : 2 * x₂ ^ 2 * wInv ^ 2 = 2 * ((x₂ * wInv) * (x₂ * wInv)) := by ring
  have hcoeff23 : -(3 * x₂ ^ 3 * a₁Inv * twInv ^ 2) =
      x₂ ^ 2 * (x₂ * wInv) + 2 * (-(a₃ * x₂ ^ 2 + 2 * x₂ ^ 2) * twInv * (x₂ * wInv)) := by
    rw [hw_split]; linear_combination x₂ ^ 3 * a₁Inv * twInv * h2a3_inv
  rw [show sec5Ex21Q2 = C (-4 * x₂ * wInv ^ 4) * X 0 ^ 2 +
      C (12 * x₂ ^ 2 * a₁Inv ^ 3 * twInv ^ 4) * X 0 * X 2 +
      C (-(9 * x₂ ^ 3 * a₁Inv ^ 2 * twInv ^ 4)) * X 2 ^ 2 +
      C (2 * x₂ ^ 2 * wInv ^ 2) * X 0 * X 3 +
      C (-(3 * x₂ ^ 3 * a₁Inv * twInv ^ 2)) * X 2 * X 3 by
    dsimp only [sec5Ex21Q2, x₂, a₃, wInv, twInv, a₁Inv, sec5Ex21A1, sec5Ex21A3, sec5Ex21WInv,
      sec5Ex21MkD]
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, C_1]; ring]
  rw [hcoeff00, hcoeff02, hcoeff22, hcoeff03, hcoeff23]
  simp only [map_mul, map_pow, map_add, map_neg, map_ofNat]
  ring

private lemma sec5Ex21_jac_pderiv {R : Type*} [CommRing R] (x₂ : R) :
    let f₁ : MvPolynomial (Fin 4) R := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
    let f₂ : MvPolynomial (Fin 4) R := (X 0 + 2 * X 1) * X 3 - C x₂
    let f : Fin 2 → MvPolynomial (Fin 4) R := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) R := (X 0 + 2 * X 1) ^ 2 * X 3 ^ 2
    ∀ (i : Fin 2) (j : Fin 4),
      ∑ k : Fin 4, pderiv k (f i) * sec5Ex21G R k j =
        if ![0, 3] i = j then P else 0 := by
  intro f₁ f₂ f P i j
  have hf2c : f₂ = (X 0 + C 2 * X 1) * X 3 - C x₂ := by simp [f₂, map_ofNat]
  have hpd00 : pderiv 0 f₁ = 2 * X 0 + X 1 := by simp [f₁, pderiv_X]
  have hpd01 : pderiv 1 f₁ = X 0 + 2 * X 1 := by simp [f₁, pderiv_X]
  have hpd02 : pderiv 2 f₁ = 0 := by simp [f₁, pderiv_X]
  have hpd03 : pderiv 3 f₁ = 0 := by simp [f₁, pderiv_X]
  have hpd10 : pderiv 0 f₂ = X 3 := by simp [hf2c, pderiv_X]
  have hpd11 : pderiv 1 f₂ = 2 * X 3 := by
    rw [hf2c]; simp [pderiv_X]; simp only [map_ofNat]; ring
  have hpd12 : pderiv 2 f₂ = 0 := by simp [hf2c, pderiv_X]
  have hpd13 : pderiv 3 f₂ = X 0 + 2 * X 1 := by
    rw [hf2c]
    simp only [Fin.isValue, map_sub, Derivation.leibniz, pderiv_X, Pi.single_eq_same,
      smul_eq_mul, mul_one, map_add, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, derivation_C, sub_zero]
    rw [map_ofNat]; ring
  induction i using fin2_elim <;> induction j using fin4_elim
  all_goals try (simp [Fin.sum_univ_four, f, hpd00, hpd01, hpd02, hpd03, hpd10, hpd11, hpd12,
    hpd13, sec5Ex21G_def', sec5Ex21G'_def', P]; done)
  all_goals
    simp [Fin.sum_univ_four, f, hpd00, hpd01, hpd02, hpd03, hpd10, hpd11, hpd12,
      hpd13, sec5Ex21G_def', sec5Ex21G'_def', P]
    ring

private lemma sec5Ex21_hcong :
    let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
    let f₁ : MvPolynomial (Fin 4) ex14D := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
    let f₂ : MvPolynomial (Fin 4) ex14D := (X 0 + 2 * X 1) * X 3 - C x₂
    let f : Fin 2 → MvPolynomial (Fin 4) ex14D := ![f₁, f₂]
    let g : Fin 2 → MvPolynomial (Fin 4) ex14D := ![sec5Ex21Q1 + X 0, sec5Ex21Q2 + X 3]
    ∀ i : Fin 2, rename Sum.inl (f i) - C (x₂ ^ 4) * rename Sum.inr (g i) ∈
      Ideal.span (Set.range sec5Ex21HPoly) := by
  intro x₂ f₁ f₂ f g
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let a₁ : ex14D := mkD (X 0)
  let a₃ : ex14D := mkD (X 1)
  let wInv : ex14D := mkD (X 2)
  have hr2 : a₃ ^ 2 + a₃ + 1 = 0 := ex14D_relations.1
  have hw : (2 * a₁ * a₃ + a₁) * wInv = 1 := ex14D_relations.2.2
  have hy0 : sec5Ex21YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex21YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex21YPrime 3 = wInv := rfl
  let P : MvPolynomial (Fin 4) ex14D := (X 0 + 2 * X 1) ^ 2 * X 3 ^ 2
  let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
  have hf1_0 : eval sec5Ex21YPrime f₁ = 0 := by
    simp only [f₁, map_add, map_mul, map_pow, eval_X, hy0, hy1]
    linear_combination (a₁ * x₂) ^ 2 * hr2
  have hf2_0 : eval sec5Ex21YPrime f₂ = 0 := by
    simp only [f₂, map_sub, map_mul, map_add, map_ofNat, eval_X, eval_C, hy0, hy1, hy3]
    linear_combination x₂ * hw
  have hP_0 : eval sec5Ex21YPrime P = x₂ ^ 2 := by
    simp only [P, map_mul, map_pow, map_add, map_ofNat, eval_X, hy0, hy1, hy3]
    rw [show (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) ^ 2 * wInv ^ 2 =
      x₂ ^ 2 * ((2 * a₁ * a₃ + a₁) * wInv) ^ 2 by ring, hw, one_pow, mul_one]
  have hH_eq : ∀ k : Fin 4, scaledTaylorH 1 (x₂ ^ 2) sec5Ex21YPrime G₀ k = sec5Ex21HPoly k :=
    sec5Ex21_hH_eq
  have hjac := sec5Ex21_jac_pderiv x₂
  have hQ1 : taylorScaledQuadRemainder 1 (x₂ ^ 2) sec5Ex21YPrime G₀ 2 f₁ = sec5Ex21Q1 :=
    sec5Ex21_Q1
  have hQ2 : taylorScaledQuadRemainder 1 (x₂ ^ 2) sec5Ex21YPrime G₀ 2 f₂ = sec5Ex21Q2 :=
    sec5Ex21_Q2
  have hsum_set : Set.range (fun k : Fin 4 ↦ C (1 : ex14D) * (X (Sum.inl k) -
      C (sec5Ex21YPrime k)) - C (x₂ ^ 2) * ∑ j : Fin 4, C (G₀ k j) * X (Sum.inr j)) =
      Set.range sec5Ex21HPoly := by
    congr 1; funext k
    exact (scaledTaylorH_def 1 (x₂ ^ 2) sec5Ex21YPrime G₀ k).symm.trans (hH_eq k)
  have hlin_eval (i : Fin 2) :
      (∑ k : Fin 4, C (eval sec5Ex21YPrime (pderiv k (f i))) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D)) =
        C (x₂ ^ 2) * X (Sum.inr (![0, 3] i)) := by
    calc (∑ k : Fin 4, C (eval sec5Ex21YPrime (pderiv k (f i))) *
          ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D))
        = ∑ j : Fin 4, C (∑ k : Fin 4, eval sec5Ex21YPrime (pderiv k (f i)) * G₀ k j) *
            X (Sum.inr j) := by
          trans ∑ j : Fin 4, (∑ k : Fin 4, C (eval sec5Ex21YPrime (pderiv k (f i))) *
              C (G₀ k j)) * X (Sum.inr j)
          · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_sum, map_mul]
      _ = ∑ j : Fin 4, C (eval sec5Ex21YPrime (if ![0, 3] i = j then P else 0)) *
            X (Sum.inr j) := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * X (Sum.inr j)) (congrArg C ?_)
          have hg : ∀ k, G₀ k j = eval sec5Ex21YPrime (sec5Ex21G ex14D k j) := fun _ ↦ rfl
          simp_rw [hg, ← map_mul, ← map_sum]
          exact congrArg (eval sec5Ex21YPrime) (hjac i j)
      _ = C (x₂ ^ 2) * X (Sum.inr (![0, 3] i)) := by
          induction i using fin2_elim <;>
            simp [Fin.sum_univ_four, apply_ite (eval sec5Ex21YPrime), hP_0]
  intro i; induction i using fin2_elim
  · have hst := scaled_taylor_congruence 1 (x₂ ^ 2) sec5Ex21YPrime G₀
      (show f₁.totalDegree ≤ 2 by
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
          (max_le ?_ ?_)) ?_)
        · simpa using (totalDegree_X_pow_le 2 (R := ex14D) (0 : Fin 4))
        · exact (totalDegree_mul _ _).trans (by
            simpa using Nat.add_le_add (totalDegree_X_le_one 0) (totalDegree_X_le_one 1))
        · simpa using (totalDegree_X_pow_le 2 (R := ex14D) (1 : Fin 4)))
    have hlin0 : (∑ k : Fin 4, C (eval sec5Ex21YPrime (pderiv k f₁)) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D)) =
        C (x₂ ^ 2) * X (Sum.inr 0) := by
      simpa [f] using hlin_eval 0
    dsimp only at hst
    rw [hsum_set] at hst
    have hcoeff : C ((1 : ex14D) ^ (2 - 1) * x₂ ^ 2) *
          (C (x₂ ^ 2) * (X (Sum.inr 0) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D)) +
        C ((x₂ ^ 2) ^ 2) *
          (rename Sum.inr sec5Ex21Q1 : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D) =
        C (x₂ ^ 4) * (rename Sum.inr (g 0) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D) := by
      have hg0 : g 0 = sec5Ex21Q1 + X 0 := rfl
      rw [hg0, map_add, rename_X, one_pow, one_mul, ← mul_assoc, ← map_mul,
        show x₂ ^ 2 * x₂ ^ 2 = x₂ ^ 4 by ring, show (x₂ ^ 2) ^ 2 = x₂ ^ 4 by ring]
      ring
    rw [hf1_0, mul_zero, C_0, sub_zero, hlin0, hQ1, one_pow, C_1, one_mul, hcoeff] at hst
    exact hst
  · have hst := scaled_taylor_congruence 1 (x₂ ^ 2) sec5Ex21YPrime G₀
      (show f₂.totalDegree ≤ 2 by
        refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
          (by rw [totalDegree_C]; exact Nat.zero_le 2))
        have h21 : (2 * X 1 : MvPolynomial (Fin 4) ex14D).totalDegree ≤ 1 := by
          rw [show (2 : MvPolynomial (Fin 4) ex14D) = C 2 by rw [map_ofNat]]
          exact (totalDegree_mul _ _).trans
            (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one 1)
        have h12 : (X 0 + 2 * X 1 : MvPolynomial (Fin 4) ex14D).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) h21)
        exact Nat.add_le_add h12 (totalDegree_X_le_one 3))
    have hlin1 : (∑ k : Fin 4, C (eval sec5Ex21YPrime (pderiv k f₂)) *
        ∑ j : Fin 4, C (G₀ k j) * (X (Sum.inr j) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D)) =
        C (x₂ ^ 2) * X (Sum.inr 3) := by
      simpa [f] using hlin_eval 1
    dsimp only at hst
    rw [hsum_set] at hst
    have hcoeff : C ((1 : ex14D) ^ (2 - 1) * x₂ ^ 2) *
          (C (x₂ ^ 2) * (X (Sum.inr 3) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D)) +
        C ((x₂ ^ 2) ^ 2) *
          (rename Sum.inr sec5Ex21Q2 : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D) =
        C (x₂ ^ 4) * (rename Sum.inr (g 1) : MvPolynomial (Fin 4 ⊕ Fin 4) ex14D) := by
      have hg1 : g 1 = sec5Ex21Q2 + X 3 := rfl
      rw [hg1, map_add, rename_X, one_pow, one_mul, ← mul_assoc, ← map_mul,
        show x₂ ^ 2 * x₂ ^ 2 = x₂ ^ 4 by ring, show (x₂ ^ 2) ^ 2 = x₂ ^ 4 by ring]
      ring
    rw [hf2_0, mul_zero, C_0, sub_zero, hlin1, hQ2, one_pow, C_1, one_mul, hcoeff] at hst
    exact hst

private lemma sec5Ex21_elim :
    let g : Fin 2 → MvPolynomial (Fin 4) ex14D := ![sec5Ex21Q1 + X 0, sec5Ex21Q2 + X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) ex14D) :=
      Ideal.span (Set.range (Sum.elim sec5Ex21HPoly fun i ↦ rename Sum.inr (g i)))
    let I_g : Ideal (MvPolynomial (Fin 4) ex14D) := Ideal.span (Set.range g)
    ∃ e : (MvPolynomial (Fin 4 ⊕ Fin 4) ex14D ⧸ I_hg) ≃ₐ[ex14D]
        (MvPolynomial (Fin 4) ex14D ⧸ I_g),
      ∀ u, Nonempty (Localization.Away u ≃ₐ[ex14D] Localization.Away (e u)) := by
  intro g I_hg I_g
  let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
  let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
  let p : Fin 4 → MvPolynomial (Fin 4) ex14D :=
    fun k ↦ C (sec5Ex21YPrime k) + C (x₂ ^ 2) * ∑ j : Fin 4, C (G₀ k j) * X j
  have hp_eq : ∀ k : Fin 4, sec5Ex21HPoly k = C (1 : ex14D) * X (Sum.inl k) -
      rename Sum.inr (p k) := by
    intro k; rw [← sec5Ex21_hH_eq k, scaledTaylorH_def]
    simp only [p, C_1, one_mul, map_add, map_mul, map_sum, rename_C, rename_X]
    ring
  have hI_hg_eq : I_hg = Ideal.span (Set.range (Sum.elim
      (fun k ↦ C (1 : ex14D) * X (Sum.inl k) - rename Sum.inr (p k))
      fun i ↦ rename Sum.inr (g i))) := by
    refine congrArg Ideal.span <| by
      ext z; constructor <;> rintro ⟨a | i, rfl⟩
      · exact ⟨Sum.inl a, (hp_eq a).symm⟩
      · exact ⟨Sum.inr i, rfl⟩
      · exact ⟨Sum.inl a, hp_eq a⟩
      · exact ⟨Sum.inr i, rfl⟩
  let e : (MvPolynomial (Fin 4 ⊕ Fin 4) ex14D ⧸ I_hg) ≃ₐ[ex14D]
      (MvPolynomial (Fin 4) ex14D ⧸ I_g) :=
    (Ideal.quotientEquivAlgOfEq ex14D hI_hg_eq).trans
      (sec5_linearElimAlgEquiv (1 : ex14D) isUnit_one p g)
  exact ⟨e, fun u ↦ ⟨algEquiv_localizationAway e u⟩⟩

/-- Exact Section 5 computation and `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)` isomorphism for `ex 21`
(`main.tex:637-733`): verifies `P(y') = x₂²`, `f₁(y') = f₂(y') = 0`,
`scaledTaylorH = sec5Ex21HPoly`, `(∂f/∂Y) * G = P diag(..., T₁, T₄)`, `Q₁, Q₂`, `g₁ = Q₁ + T₁`,
`g₂ = Q₂ + T₄`, `I(Y) ⊆ (h, g)`, and the elimination algebra and localization isomorphisms. -/
theorem sec5Ex21_computation :
    let x₂ : ex14D := algebraMap cuspLocalRing ex14D cuspLocalX2
    let f₁ : MvPolynomial (Fin 4) ex14D := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
    let f₂ : MvPolynomial (Fin 4) ex14D := (X 0 + 2 * X 1) * X 3 - C x₂
    let f : Fin 2 → MvPolynomial (Fin 4) ex14D := ![f₁, f₂]
    let P : MvPolynomial (Fin 4) ex14D := (X 0 + 2 * X 1) ^ 2 * X 3 ^ 2
    let G₀ : Matrix (Fin 4) (Fin 4) ex14D := (sec5Ex21G ex14D).map (eval sec5Ex21YPrime)
    let g : Fin 2 → MvPolynomial (Fin 4) ex14D := ![sec5Ex21Q1 + X 0, sec5Ex21Q2 + X 3]
    let I_hg : Ideal (MvPolynomial (Fin 4 ⊕ Fin 4) ex14D) :=
      Ideal.span (Set.range (Sum.elim sec5Ex21HPoly fun i ↦ rename Sum.inr (g i)))
    let I_g : Ideal (MvPolynomial (Fin 4) ex14D) := Ideal.span (Set.range g)
    eval sec5Ex21YPrime f₁ = 0 ∧ eval sec5Ex21YPrime f₂ = 0 ∧
      eval sec5Ex21YPrime P = x₂ ^ 2 ∧
      (∀ k : Fin 4, scaledTaylorH 1 (x₂ ^ 2) sec5Ex21YPrime G₀ k = sec5Ex21HPoly k) ∧
      (∀ (i : Fin 2) (j : Fin 4),
        ∑ k : Fin 4, pderiv k (f i) * sec5Ex21G ex14D k j =
          if ![0, 3] i = j then P else 0) ∧
      taylorScaledQuadRemainder 1 (x₂ ^ 2) sec5Ex21YPrime G₀ 2 f₁ = sec5Ex21Q1 ∧
      taylorScaledQuadRemainder 1 (x₂ ^ 2) sec5Ex21YPrime G₀ 2 f₂ = sec5Ex21Q2 ∧
      (∀ i : Fin 2, rename Sum.inl (f i) - C (x₂ ^ 4) * rename Sum.inr (g i) ∈
        Ideal.span (Set.range sec5Ex21HPoly)) ∧
      Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg ∧
      ∃ e : (MvPolynomial (Fin 4 ⊕ Fin 4) ex14D ⧸ I_hg) ≃ₐ[ex14D]
          (MvPolynomial (Fin 4) ex14D ⧸ I_g),
        ∀ u, Nonempty (Localization.Away u ≃ₐ[ex14D] Localization.Away (e u)) := by
  intro x₂ f₁ f₂ f P G₀ g I_hg I_g
  let mkD : MvPolynomial (Fin 3) cuspLocalRing →+* ex14D := Ideal.Quotient.mk ex14DIdeal
  let a₁ : ex14D := mkD (X 0)
  let a₃ : ex14D := mkD (X 1)
  let wInv : ex14D := mkD (X 2)
  have hr2 : a₃ ^ 2 + a₃ + 1 = 0 := ex14D_relations.1
  have hw : (2 * a₁ * a₃ + a₁) * wInv = 1 := ex14D_relations.2.2
  have hy0 : sec5Ex21YPrime 0 = a₁ * x₂ := rfl
  have hy1 : sec5Ex21YPrime 1 = a₁ * a₃ * x₂ := rfl
  have hy3 : sec5Ex21YPrime 3 = wInv := rfl
  have hf1_0 : eval sec5Ex21YPrime f₁ = 0 := by
    simp only [f₁, map_add, map_mul, map_pow, eval_X, hy0, hy1]
    linear_combination (a₁ * x₂) ^ 2 * hr2
  have hf2_0 : eval sec5Ex21YPrime f₂ = 0 := by
    simp only [f₂, map_sub, map_mul, map_add, map_ofNat, eval_X, eval_C, hy0, hy1, hy3]
    linear_combination x₂ * hw
  have hP_0 : eval sec5Ex21YPrime P = x₂ ^ 2 := by
    simp only [P, map_mul, map_pow, map_add, map_ofNat, eval_X, hy0, hy1, hy3]
    rw [show (a₁ * x₂ + 2 * (a₁ * a₃ * x₂)) ^ 2 * wInv ^ 2 =
      x₂ ^ 2 * ((2 * a₁ * a₃ + a₁) * wInv) ^ 2 by ring, hw, one_pow, mul_one]
  have hcong := sec5Ex21_hcong
  have hI_le : Ideal.map (rename Sum.inl) (Ideal.span (Set.range f)) ≤ I_hg := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    intro i
    have h1 : rename Sum.inl (f i) - C (x₂ ^ 4) * rename Sum.inr (g i) ∈ I_hg :=
      Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) (hcong i)
    have h2 : C (x₂ ^ 4) * rename Sum.inr (g i) ∈ I_hg :=
      I_hg.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr i, rfl⟩)
    simpa using I_hg.add_mem h1 h2
  exact ⟨hf1_0, hf2_0, hP_0, sec5Ex21_hH_eq, sec5Ex21_jac_pderiv x₂, sec5Ex21_Q1, sec5Ex21_Q2,
    hcong, hI_le, sec5Ex21_elim⟩

/-- **Disproof of `main.tex:657, 673, 718, 728` (Example 24)**: over `ex4TargetRing`
(canonical target ring of `ex 4` / `ex 21`),
1. `y'₄ = -1/(2a₁a₃+a₁)` from `main.tex:657` (`+ 1/(2a₁a₃+a₁)` in `h₄`) evaluates
   `f₂ = (Y₁ + 2 Y₂) Y₄ - x₂` at `T = 0` to `-2 x₂ ≠ 0`;
2. `f[2] = Y₁ Y₄ + 2 Y₂ Y₄ - x₂²` (`main.tex:718`) evaluates at `y'` (either sign) to
   `±x₂ - x₂² ≠ 0`;
3. `g₂ = Q₂ + T₂` (`main.tex:673, 728`) disagrees with `(f₂(y' + x₂² G₀ T)) / x₂⁴ = Q₂ + T₄` at
   `T = (0, 1, 0, 0)`: `(Q₂ + T₄) - (Q₂ + T₂)` evaluates to `-1`, while the unscaled difference
   `d² (g₂_exact - g₂_printed)` evaluates to `-x₂⁴ ≠ 0`. -/
theorem sec5Ex21_printed_errata :
    let x₂ : ex4TargetRing := ex14DToTarget (algebraMap cuspLocalRing ex14D cuspLocalX2)
    let y₁ : ex4TargetRing := ex14DToTarget (sec5Ex21YPrime 0)
    let y₂ : ex4TargetRing := ex14DToTarget (sec5Ex21YPrime 1)
    let y₄ : ex4TargetRing := ex14DToTarget (sec5Ex21YPrime 3)
    ((y₁ + 2 * y₂) * (-y₄) - x₂ = -2 * x₂ ∧ (y₁ + 2 * y₂) * (-y₄) - x₂ ≠ 0) ∧
      ((y₁ + 2 * y₂) * y₄ - x₂ ^ 2 = x₂ - x₂ ^ 2 ∧ (y₁ + 2 * y₂) * y₄ - x₂ ^ 2 ≠ 0) ∧
      ((y₁ + 2 * y₂) * (-y₄) - x₂ ^ 2 = -x₂ - x₂ ^ 2 ∧
        (y₁ + 2 * y₂) * (-y₄) - x₂ ^ 2 ≠ 0) ∧
      (aeval ![0, 1, 0, 0] (MvPolynomial.map ex14DToTarget.toRingHom (sec5Ex21Q2 + X 3)) -
        aeval ![0, 1, 0, 0] (MvPolynomial.map ex14DToTarget.toRingHom (sec5Ex21Q2 + X 1)) =
        (-1 : ex4TargetRing) ∧
        x₂ ^ 4 * (-1 : ex4TargetRing) ≠ 0) := by
  intro x₂ y₁ y₂ y₄
  have hxy : (y₁ + 2 * y₂) * y₄ = x₂ := by
    have hmap := congrArg ex14DToTarget sec5Ex21_computation.2.1
    simp only [map_sub, map_mul, map_add, map_ofNat, map_zero, eval_X, eval_C] at hmap
    exact sub_eq_zero.mp hmap
  have hx2_eq : x₂ = algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 :=
    ex14DToTarget.commutes _
  have hx2_ne : x₂ ≠ 0 := by rw [hx2_eq]; simpa using algebraMap_ex4Target_x2_pow_ne_zero 1
  have h2x2_ne : -2 * x₂ ≠ 0 := fun h0 ↦ by
    have hinv : algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (-1 / 2)) *
        (-2 : ex4TargetRing) = 1 := by
      have hq : algebraMap ℚ ex4Field (-1 / 2) * (-2 : ex4Field) = 1 := by
        rw [show (-2 : ex4Field) = algebraMap ℚ ex4Field (-2) by rw [map_neg, map_ofNat],
          ← map_mul]
        norm_num
      rw [show (-2 : ex4TargetRing) = algebraMap ex4Field ex4TargetRing (-2) by
          rw [map_neg, map_ofNat],
        ← map_mul, hq, map_one]
    apply hx2_ne
    calc x₂ = 1 * x₂ := (one_mul _).symm
      _ = (algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (-1 / 2)) *
            (-2 : ex4TargetRing)) * x₂ := by rw [hinv]
      _ = algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (-1 / 2)) * (-2 * x₂) := by ring
      _ = 0 := by rw [h0, mul_zero]
  let x₂ps : cuspPowerSeriesRing ex4Field := x₂
  have hx2_ps : cuspTargetToPS ex4Field x₂ps = PowerSeries.X ^ 3 := by
    have hxeq : x₂ps = cuspLocalToPowerSeries ex4Field cuspLocalX2 := hx2_eq
    rw [hxeq, cuspLocalToPowerSeries_cuspLocalX2 ex4Field, cuspTargetToPS_x2 ex4Field]
  have hx2_sub_ne : x₂ - x₂ ^ 2 ≠ 0 := fun h0 ↦ by
    have h0' : cuspTargetToPS ex4Field x₂ps - cuspTargetToPS ex4Field x₂ps ^ 2 = 0 := by
      rw [← map_pow, ← map_sub]
      exact (congrArg (cuspTargetToPS ex4Field) h0).trans (map_zero _)
    rw [hx2_ps, ← pow_mul] at h0'
    have hc := congrArg (PowerSeries.coeff 3) h0'
    simp [PowerSeries.coeff_X_pow] at hc
  have hx2_neg_sub_ne : -x₂ - x₂ ^ 2 ≠ 0 := fun h0 ↦ by
    have h0' : -(cuspTargetToPS ex4Field x₂ps) - cuspTargetToPS ex4Field x₂ps ^ 2 = 0 := by
      rw [← map_neg, ← map_pow, ← map_sub]
      exact (congrArg (cuspTargetToPS ex4Field) h0).trans (map_zero _)
    rw [hx2_ps, ← pow_mul] at h0'
    have hc := congrArg (PowerSeries.coeff 3) h0'
    simp [PowerSeries.coeff_X_pow] at hc
  refine ⟨⟨by linear_combination -hxy, by
      rw [show (y₁ + 2 * y₂) * (-y₄) - x₂ = -2 * x₂ by linear_combination -hxy]
      exact h2x2_ne⟩,
    ⟨by linear_combination hxy, by
      rw [show (y₁ + 2 * y₂) * y₄ - x₂ ^ 2 = x₂ - x₂ ^ 2 by linear_combination hxy]
      exact hx2_sub_ne⟩,
    ⟨by linear_combination -hxy, by
      rw [show (y₁ + 2 * y₂) * (-y₄) - x₂ ^ 2 = -x₂ - x₂ ^ 2 by linear_combination -hxy]
      exact hx2_neg_sub_ne⟩,
    ⟨by simp [map_add], by
      rw [mul_neg_one, neg_ne_zero, hx2_eq]
      simpa [map_pow] using algebraMap_ex4Target_x2_pow_ne_zero 4⟩⟩

end Section5Ex21

end Papers.arxiv_1508_05511
