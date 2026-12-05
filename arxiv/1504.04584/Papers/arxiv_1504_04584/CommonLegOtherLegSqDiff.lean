module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamuka Meskhishvili, "Diophantine Equations
   and Congruent Number Equation Solutions", arXiv:1504.04584 (v1),
   https://arxiv.org/abs/1504.04584. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_04584.CongruentCurve

import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common Legs and Other Legs $p^2 \pm q^2$

Formalization of Section 4 of Mamuka Meskhishvili, "Diophantine Equations and Congruent Number
Equation Solutions" (`arXiv:1504.04584v1`, lines 431–566):

1. **System Eq. (13)**: `IsCommonLegOtherLegSqDiffSol a p q` captures nontrivial integer
   solutions ($a p q \neq 0$, $p^2 \neq q^2$) of
   $$a^2 + (p^2 + q^2)^2 = \square, \qquad a^2 + (p^2 - q^2)^2 = \square,$$
   producing two non-degenerate Pythagorean right triangles with common leg $a = a_1 = a_2$ and
   other legs $b_{1,2} = p^2 \pm q^2$.
2. **Unit hyperbola parametrization (Eqs. (14) and (15))**:
   - `exists_hyperbola_params_of_commonLegOtherLegSqDiff` constructs rational units
     $\xi, \zeta \in \mathbb{Q}^\times$ ($\xi^2 \neq 1$, $\zeta^2 \neq 1$) satisfying
     $(p^2 + q^2) / a = (1 - \xi^2) / (2 \xi)$ and $(p^2 - q^2) / a = (1 - \zeta^2) / (2 \zeta)$
     with hypotenuse formulas $c_1 / a = (1 + \xi^2) / (2 \xi)$ and
     $c_2 / a = (1 + \zeta^2) / (2 \zeta)$.
   - `sq_formulas_of_hyperbola_params` derives Eq. (15):
     $p^2 = a (\xi + \zeta)(1 - \xi \zeta) / (4 \xi \zeta)$,
     $q^2 = a (\zeta - \xi)(1 + \xi \zeta) / (4 \xi \zeta)$, and the square identity
     $(\zeta^2 - \xi^2)(1 - (\xi \zeta)^2) = (4 \xi \zeta p q / a)^2$.
3. **Theorem 3 and side formulas Eq. (16)**:
   - `commonLegOtherLegSqDiff_of_congruentPair` proves that any pair of distinct nontrivial
     rational points $(x, y_1), (z, y_2)$ on $C_N$ with $r^2 = x z$ ($r \neq 0$) and scaling
     parameter $k \in \mathbb{Q}^\times$ yields a nontrivial solution of Eq. (13) together
     with the exact Pythagorean side identities Eq. (16), accompanied by the integer-$k$
     corollary `commonLegOtherLegSqDiff_of_congruentPair_int`.
   - `exists_congruentPair_of_commonLegOtherLegSqDiff` proves the converse parametrization over
     $k \in \mathbb{Q}^\times$ via Eqs. (14)–(15) and
     `exists_congruentCurve_pair_of_mul_sub_sq`.
   - `commonLegOtherLegSqDiff_example_five`, `commonLegOtherLegSqDiff_example_thirtyFour`, and
     `not_exists_int_scale_example_five` formalize Section 4's Numerical Examples 1 and 2 and the
     necessity of rational scaling $k \in \mathbb{Q}^\times$.

## Main declarations

- `Papers.arxiv_1504_04584.IsCommonLegOtherLegSqDiffSol`,
  `Papers.arxiv_1504_04584.IsCommonLegOtherLegSqDiffSol.exists_rightTriangles`.
- `Papers.arxiv_1504_04584.exists_hyperbola_params_of_commonLegOtherLegSqDiff`,
  `Papers.arxiv_1504_04584.sq_formulas_of_hyperbola_params`,
  `Papers.arxiv_1504_04584.sq_formulas_of_congruent_sub`.
- `Papers.arxiv_1504_04584.commonLegOtherLegSqDiff_of_congruentPair`,
  `Papers.arxiv_1504_04584.commonLegOtherLegSqDiff_of_congruentPair_int`,
  `Papers.arxiv_1504_04584.exists_congruentPair_of_commonLegOtherLegSqDiff`.
- `Papers.arxiv_1504_04584.commonLegOtherLegSqDiff_example_five`,
  `Papers.arxiv_1504_04584.commonLegOtherLegSqDiff_example_thirtyFour`,
  `Papers.arxiv_1504_04584.not_exists_int_scale_example_five`.

## Source correspondence

`main.tex` (`arXiv:1504.04584v1`, Section 4, lines 431–566):

- Equation (13) and nontriviality conditions (lines 434–454):
  `IsCommonLegOtherLegSqDiffSol`, `IsCommonLegOtherLegSqDiffSol.exists_rightTriangles`.
- Equations (14) and (15) and substitution (lines 457–501):
  `exists_hyperbola_params_of_commonLegOtherLegSqDiff`, `sq_formulas_of_hyperbola_params`,
  `sq_formulas_of_congruent_sub`.
- Theorem 3 and Eq. (16) (lines 506–537):
  `commonLegOtherLegSqDiff_of_congruentPair`, `commonLegOtherLegSqDiff_of_congruentPair_int`,
  `exists_congruentPair_of_commonLegOtherLegSqDiff`.
- Numerical Examples 1 & 2 (lines 543–566):
  `commonLegOtherLegSqDiff_example_five`, `commonLegOtherLegSqDiff_example_thirtyFour`,
  `not_exists_int_scale_example_five`.

## Formalization notes

1. In Theorem 3 (line 518), the scaling parameter $k$ is stated to be an integer rather than a
   nonzero rational number $k \in \mathbb{Q}^\times$; in Numerical Examples 1 and 2, the displayed
   congruent-curve pairs require $k = 961 / 100$ and $k = 64 / 289$ respectively, and
   `not_exists_int_scale_example_five` proves that no $k \in \mathbb{Z}$ produces $(4557, 82, 60)$
   from $\{12005 / 31^2, 45\}$ on $C_5$.
2. In Eq. (16) (line 533), $(x + N)(z - N) - (x - N)(z + N) = 2 N (z - x)$ rather than
   $2 N (x - z)$ (differing only by sign before squaring in $a_2^2 + b_2^2 = c_2^2$).
-/

public section

namespace Papers.arxiv_1504_04584

/-! ### 1. Diophantine System Eq. (13) -/

/-- Nontrivial integer solution to Diophantine system Eq. (13):
$a^2 + (p^2 + q^2)^2 = \square$ and $a^2 + (p^2 - q^2)^2 = \square$ with $a p q \neq 0$ and
$p^2 \neq q^2$. -/
@[expose] def IsCommonLegOtherLegSqDiffSol (a p q : ℤ) : Prop :=
  a * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
    IsSquare (a ^ 2 + (p ^ 2 + q ^ 2) ^ 2) ∧
    IsSquare (a ^ 2 + (p ^ 2 - q ^ 2) ^ 2)

/-- Defining formula for `IsCommonLegOtherLegSqDiffSol`. -/
theorem isCommonLegOtherLegSqDiffSol_def (a p q : ℤ) :
    IsCommonLegOtherLegSqDiffSol a p q =
      (a * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
        IsSquare (a ^ 2 + (p ^ 2 + q ^ 2) ^ 2) ∧
        IsSquare (a ^ 2 + (p ^ 2 - q ^ 2) ^ 2)) :=
  rfl

@[simp, grind =]
theorem isCommonLegOtherLegSqDiffSol_iff {a p q : ℤ} :
    IsCommonLegOtherLegSqDiffSol a p q ↔
      a * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
        IsSquare (a ^ 2 + (p ^ 2 + q ^ 2) ^ 2) ∧
        IsSquare (a ^ 2 + (p ^ 2 - q ^ 2) ^ 2) :=
  Iff.rfl

/-- Any nontrivial solution of Eq. (13) produces non-degenerate integer Pythagorean triples
$(a, p^2 + q^2, c_1)$ and $(a, p^2 - q^2, c_2)$ satisfying $a b_1 c_1 a b_2 c_2 \neq 0$ (lines
450–453). -/
theorem IsCommonLegOtherLegSqDiffSol.exists_rightTriangles {a p q : ℤ}
    (h : IsCommonLegOtherLegSqDiffSol a p q) :
    ∃ c₁ c₂ : ℤ,
      0 < c₁ ∧ 0 < c₂ ∧
      a ^ 2 + (p ^ 2 + q ^ 2) ^ 2 = c₁ ^ 2 ∧
      a ^ 2 + (p ^ 2 - q ^ 2) ^ 2 = c₂ ^ 2 ∧
      a * (p ^ 2 + q ^ 2) * c₁ * a * (p ^ 2 - q ^ 2) * c₂ ≠ 0 := by
  obtain ⟨hne, hpq, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := isCommonLegOtherLegSqDiffSol_iff.mp h
  have ha : a ≠ 0 := fun ha0 ↦ hne (by simp [ha0])
  have hp : p ≠ 0 := fun hp0 ↦ hne (by simp [hp0])
  have hb₁_pos : 0 < p ^ 2 + q ^ 2 := by positivity
  have hb₂_ne : p ^ 2 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hpq
  have hr₁_sq : r₁ ^ 2 = a ^ 2 + (p ^ 2 + q ^ 2) ^ 2 := by linear_combination -hr₁
  have hr₂_sq : r₂ ^ 2 = a ^ 2 + (p ^ 2 - q ^ 2) ^ 2 := by linear_combination -hr₂
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0
    have hpos : 0 < a ^ 2 + (p ^ 2 + q ^ 2) ^ 2 := by positivity
    rw [h0, zero_pow two_ne_zero] at hr₁_sq
    linarith
  have hr₂_ne : r₂ ≠ 0 := by
    intro h0
    have hpos : 0 < a ^ 2 + (p ^ 2 - q ^ 2) ^ 2 := by positivity
    rw [h0, zero_pow two_ne_zero] at hr₂_sq
    linarith
  refine ⟨|r₁|, |r₂|, abs_pos.mpr hr₁_ne, abs_pos.mpr hr₂_ne, ?_, ?_, ?_⟩
  · rw [sq_abs, hr₁_sq]
  · rw [sq_abs, hr₂_sq]
  · exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb₁_pos.ne') (abs_ne_zero.mpr hr₁_ne)) ha)
        hb₂_ne)
      (abs_ne_zero.mpr hr₂_ne)

/-! ### 2. Unit Hyperbola Parametrization Eqs. (14) and (15) -/

/-- Rational parametrization of the unit hyperbola (Eq. (14), lines 457–464): from
$a^2 + (p^2 + q^2)^2 = c_1^2$ and $a^2 + (p^2 - q^2)^2 = c_2^2$ over $\mathbb{Q}$ with
$a c_1 c_2 \neq 0$, $p q \neq 0$, and $p^2 \neq q^2$, constructs units
$\xi, \zeta \in \mathbb{Q}^\times$ ($\xi^2 \neq 1$, $\zeta^2 \neq 1$) satisfying
$(p^2 + q^2) / a = (1 - \xi^2) / (2 \xi)$ and $(p^2 - q^2) / a = (1 - \zeta^2) / (2 \zeta)$. -/
theorem exists_hyperbola_params_of_commonLegOtherLegSqDiff {a p q c₁ c₂ : ℚ}
    (hac : a * c₁ * c₂ ≠ 0) (hpq_mul : p * q ≠ 0) (hpq_ne : p ^ 2 ≠ q ^ 2)
    (hc₁ : a ^ 2 + (p ^ 2 + q ^ 2) ^ 2 = c₁ ^ 2)
    (hc₂ : a ^ 2 + (p ^ 2 - q ^ 2) ^ 2 = c₂ ^ 2) :
    ∃ ξ ζ : ℚˣ,
      (ξ : ℚ) ^ 2 ≠ 1 ∧ (ζ : ℚ) ^ 2 ≠ 1 ∧
      (p ^ 2 + q ^ 2) / a = (1 - (ξ : ℚ) ^ 2) / (2 * (ξ : ℚ)) ∧
      (p ^ 2 - q ^ 2) / a = (1 - (ζ : ℚ) ^ 2) / (2 * (ζ : ℚ)) ∧
      c₁ / a = (1 + (ξ : ℚ) ^ 2) / (2 * (ξ : ℚ)) ∧
      c₂ / a = (1 + (ζ : ℚ) ^ 2) / (2 * (ζ : ℚ)) := by
  have ha : a ≠ 0 := fun ha0 ↦ hac (by simp [ha0])
  have hp : p ≠ 0 := fun hp0 ↦ hpq_mul (by simp [hp0])
  let ξ₀ : ℚ := (c₁ - (p ^ 2 + q ^ 2)) / a
  let ζ₀ : ℚ := (c₂ - (p ^ 2 - q ^ 2)) / a
  have hnum₁ : c₁ - (p ^ 2 + q ^ 2) ≠ 0 := by
    intro h0
    have heq : c₁ = p ^ 2 + q ^ 2 := sub_eq_zero.mp h0
    rw [heq] at hc₁
    have ha2 : a ^ 2 = 0 := by linear_combination hc₁
    exact ha (sq_eq_zero_iff.mp ha2)
  have hnum₂ : c₂ - (p ^ 2 - q ^ 2) ≠ 0 := by
    intro h0
    have heq : c₂ = p ^ 2 - q ^ 2 := sub_eq_zero.mp h0
    rw [heq] at hc₂
    have ha2 : a ^ 2 = 0 := by linear_combination hc₂
    exact ha (sq_eq_zero_iff.mp ha2)
  have hξ₀_ne : ξ₀ ≠ 0 := div_ne_zero hnum₁ ha
  have hζ₀_ne : ζ₀ ≠ 0 := div_ne_zero hnum₂ ha
  have hξ_id : (p ^ 2 + q ^ 2) / a = (1 - ξ₀ ^ 2) / (2 * ξ₀) ∧
      c₁ / a = (1 + ξ₀ ^ 2) / (2 * ξ₀) := by
    dsimp only [ξ₀]
    refine ⟨?_, ?_⟩
    · field_simp [ha, hnum₁]
      linear_combination -hc₁
    · field_simp [ha, hnum₁]
      linear_combination -hc₁
  have hζ_id : (p ^ 2 - q ^ 2) / a = (1 - ζ₀ ^ 2) / (2 * ζ₀) ∧
      c₂ / a = (1 + ζ₀ ^ 2) / (2 * ζ₀) := by
    dsimp only [ζ₀]
    refine ⟨?_, ?_⟩
    · field_simp [ha, hnum₂]
      linear_combination -hc₂
    · field_simp [ha, hnum₂]
      linear_combination -hc₂
  have hξ2 : ξ₀ ^ 2 ≠ 1 := by
    intro h1
    have hb0 : (p ^ 2 + q ^ 2) / a = 0 := by rw [hξ_id.1, h1]; norm_num
    have hsum0 : p ^ 2 + q ^ 2 = 0 := (div_eq_zero_iff.mp hb0).resolve_right ha
    have hpos : 0 < p ^ 2 + q ^ 2 := by positivity
    linarith
  have hζ2 : ζ₀ ^ 2 ≠ 1 := by
    intro h1
    have hb0 : (p ^ 2 - q ^ 2) / a = 0 := by rw [hζ_id.1, h1]; norm_num
    have hdiff0 : p ^ 2 - q ^ 2 = 0 := (div_eq_zero_iff.mp hb0).resolve_right ha
    exact hpq_ne (sub_eq_zero.mp hdiff0)
  exact ⟨Units.mk0 ξ₀ hξ₀_ne, Units.mk0 ζ₀ hζ₀_ne, hξ2, hζ2,
    hξ_id.1, hζ_id.1, hξ_id.2, hζ_id.2⟩

/-- Algebraic deduction of Eq. (15) and the square identity on line 483 from Eq. (14):
if $(p^2 + q^2) / a = (1 - \xi^2) / (2 \xi)$ and $(p^2 - q^2) / a = (1 - \zeta^2) / (2 \zeta)$ for
$a \neq 0$ and $\xi, \zeta \in \mathbb{Q}^\times$, then
$$p^2 = \frac{a (\xi + \zeta)(1 - \xi \zeta)}{4 \xi \zeta}, \qquad
  q^2 = \frac{a (\zeta - \xi)(1 + \xi \zeta)}{4 \xi \zeta},$$
and $(\zeta^2 - \xi^2)(1 - (\xi \zeta)^2) = (4 \xi \zeta p q / a)^2$. -/
theorem sq_formulas_of_hyperbola_params {a p q : ℚ} {ξ ζ : ℚˣ} (ha : a ≠ 0)
    (hsum : (p ^ 2 + q ^ 2) / a = (1 - (ξ : ℚ) ^ 2) / (2 * (ξ : ℚ)))
    (hdiff : (p ^ 2 - q ^ 2) / a = (1 - (ζ : ℚ) ^ 2) / (2 * (ζ : ℚ))) :
    p ^ 2 = a * ((ξ : ℚ) + (ζ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) /
        (4 * (ξ : ℚ) * (ζ : ℚ)) ∧
      q ^ 2 = a * ((ζ : ℚ) - (ξ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) /
        (4 * (ξ : ℚ) * (ζ : ℚ)) ∧
      ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) =
        (4 * (ξ : ℚ) * (ζ : ℚ) * p * q / a) ^ 2 := by
  have hξ : (ξ : ℚ) ≠ 0 := ξ.ne_zero
  have hζ : (ζ : ℚ) ≠ 0 := ζ.ne_zero
  have hA : 2 * (p ^ 2 + q ^ 2) * (ξ : ℚ) = a * (1 - (ξ : ℚ) ^ 2) := by
    field_simp [ha, hξ] at hsum
    linear_combination hsum
  have hB : 2 * (p ^ 2 - q ^ 2) * (ζ : ℚ) = a * (1 - (ζ : ℚ) ^ 2) := by
    field_simp [ha, hζ] at hdiff
    linear_combination hdiff
  have hp_eq : p ^ 2 = a * ((ξ : ℚ) + (ζ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) /
      (4 * (ξ : ℚ) * (ζ : ℚ)) := by
    field_simp [hξ, hζ]
    linear_combination (ζ : ℚ) * hA + (ξ : ℚ) * hB
  have hq_eq : q ^ 2 = a * ((ζ : ℚ) - (ξ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) /
      (4 * (ξ : ℚ) * (ζ : ℚ)) := by
    field_simp [hξ, hζ]
    linear_combination (ζ : ℚ) * hA - (ξ : ℚ) * hB
  refine ⟨hp_eq, hq_eq, ?_⟩
  have hprod : 16 * (ξ : ℚ) ^ 2 * (ζ : ℚ) ^ 2 * p ^ 2 * q ^ 2 =
      a ^ 2 * ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) := by
    have hp4 : 4 * (ξ : ℚ) * (ζ : ℚ) * p ^ 2 =
        a * ((ξ : ℚ) + (ζ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) := by
      field_simp [hξ, hζ] at hp_eq
      linear_combination hp_eq
    have hq4 : 4 * (ξ : ℚ) * (ζ : ℚ) * q ^ 2 =
        a * ((ζ : ℚ) - (ξ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) := by
      field_simp [hξ, hζ] at hq_eq
      linear_combination hq_eq
    calc 16 * (ξ : ℚ) ^ 2 * (ζ : ℚ) ^ 2 * p ^ 2 * q ^ 2
        = (4 * (ξ : ℚ) * (ζ : ℚ) * p ^ 2) * (4 * (ξ : ℚ) * (ζ : ℚ) * q ^ 2) := by ring
      _ = (a * ((ξ : ℚ) + (ζ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ))) *
            (a * ((ζ : ℚ) - (ξ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ))) := by rw [hp4, hq4]
      _ = a ^ 2 * ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) := by ring
  field_simp [ha]
  linear_combination -hprod

/-- Algebraic substitution on lines 490–500: substituting $\xi = r / N$ and $\zeta = z / r$ with
$r^2 = x z$ ($N, r, z \neq 0$) into Eq. (15) gives
$$p^2 = \frac{a (x + N)(N - z)}{4 N r}, \qquad q^2 = \frac{a (N - x)(z + N)}{4 N r},$$
which equals Theorem 3's formula after choosing the opposite square-root branch $-r$ (lines
497–500). -/
theorem sq_formulas_of_congruent_sub {N : ℕ} (hN : 0 < N) {a p q x z r : ℚ}
    (hz : z ≠ 0) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z)
    (hp_form : p ^ 2 = a * (r / (N : ℚ) + z / r) * (1 - (r / (N : ℚ)) * (z / r)) /
      (4 * (r / (N : ℚ)) * (z / r)))
    (hq_form : q ^ 2 = a * (z / r - r / (N : ℚ)) * (1 + (r / (N : ℚ)) * (z / r)) /
      (4 * (r / (N : ℚ)) * (z / r))) :
    p ^ 2 = a * (x + (N : ℚ)) * (z - (N : ℚ)) / (4 * (N : ℚ) * (-r)) ∧
      q ^ 2 = a * (x - (N : ℚ)) * (z + (N : ℚ)) / (4 * (N : ℚ) * (-r)) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hr_neg : -r ≠ 0 := neg_ne_zero.mpr hr
  have hd1 : 4 * (r / (N : ℚ)) * (z / r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hr hNq)) (div_ne_zero hz hr)
  have hd2 : 4 * (N : ℚ) * (-r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr_neg
  refine ⟨?_, ?_⟩
  · rw [hp_form, div_eq_div_iff hd1 hd2]
    field_simp [hNq, hr]
    linear_combination -a * ((N : ℚ) - z) * hr_sq
  · rw [hq_form, div_eq_div_iff hd1 hd2]
    field_simp [hNq, hr]
    linear_combination a * ((N : ℚ) + z) * hr_sq

/-! ### 3. Theorem 3 and Pythagorean Side Identities Eq. (16) -/

/-- Theorem 3 (sufficiency and side identities Eq. (16), lines 506–537): given $N > 0$,
distinct nontrivial rational points $(x, y_1), (z, y_2)$ on $C_N$ with $r^2 = x z$ ($r \neq 0$),
scaling factor $k \in \mathbb{Q}^\times$, and integers $(a, p, q)$ given by Theorem 3's formulas,
$(a, p, q)$ is a nontrivial integer solution of Eq. (13) and the Pythagorean right-triangle
sides satisfy Eq. (16) (with $b_2 = p^2 - q^2 = k \cdot 2 N (z - x)$ so
$b_2^2 = (k \cdot 2 N (x - z))^2$ and $a_2^2 + b_2^2 = c_2^2$). -/
theorem commonLegOtherLegSqDiff_of_congruentPair {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r k : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) (hk : k ≠ 0)
    {a p q : ℤ}
    (ha_eq : (a : ℚ) = k * (4 * (N : ℚ) * r))
    (hp_eq : (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ)))) :
    IsCommonLegOtherLegSqDiffSol a p q ∧
      (let a₁ : ℚ := k * (4 * (N : ℚ) * r)
       let b₁ : ℚ := (p ^ 2 + q ^ 2 : ℤ)
       let c₁ : ℚ := k * (2 * (x * z + (N : ℚ) ^ 2))
       let a₂ : ℚ := k * (4 * (N : ℚ) * r)
       let b₂ : ℚ := (p ^ 2 - q ^ 2 : ℤ)
       let c₂ : ℚ := k * (2 * (N : ℚ) * (x + z))
       b₁ = k * (2 * (x * z - (N : ℚ) ^ 2)) ∧
         a₁ ^ 2 + b₁ ^ 2 = c₁ ^ 2 ∧
         b₂ = k * (2 * (N : ℚ) * (z - x)) ∧
         b₂ ^ 2 = (k * (2 * (N : ℚ) * (x - z))) ^ 2 ∧
         a₂ ^ 2 + b₂ ^ 2 = c₂ ^ 2) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hx_add_ne : x + (N : ℚ) ≠ 0 := fun h0 ↦ hx.x_ne_neg_natCast (eq_neg_of_add_eq_zero_left h0)
  have hz_add_ne : z + (N : ℚ) ≠ 0 := fun h0 ↦ hz.x_ne_neg_natCast (eq_neg_of_add_eq_zero_left h0)
  have ha_ne : (a : ℚ) ≠ 0 := by
    rw [ha_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr)
  have hp_ne : (p : ℚ) ^ 2 ≠ 0 := by
    rw [hp_eq]
    exact mul_ne_zero hk (mul_ne_zero hx_add_ne (sub_ne_zero.mpr hz.x_ne_natCast))
  have hq_ne : (q : ℚ) ^ 2 ≠ 0 := by
    rw [hq_eq]
    exact mul_ne_zero hk (mul_ne_zero (sub_ne_zero.mpr hx.x_ne_natCast) hz_add_ne)
  have hb₁_eq : ((p ^ 2 + q ^ 2 : ℤ) : ℚ) = k * (2 * (x * z - (N : ℚ) ^ 2)) := by
    push_cast
    rw [hp_eq, hq_eq]
    ring
  have hb₂_eq : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) = k * (2 * (N : ℚ) * (z - x)) := by
    push_cast
    rw [hp_eq, hq_eq]
    ring
  have hb₂_sq : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ^ 2 = (k * (2 * (N : ℚ) * (x - z))) ^ 2 := by
    rw [hb₂_eq]
    ring
  have hpyth₁ : (k * (4 * (N : ℚ) * r)) ^ 2 + ((p ^ 2 + q ^ 2 : ℤ) : ℚ) ^ 2 =
      (k * (2 * (x * z + (N : ℚ) ^ 2))) ^ 2 := by
    rw [hb₁_eq]
    calc (k * (4 * (N : ℚ) * r)) ^ 2 + (k * (2 * (x * z - (N : ℚ) ^ 2))) ^ 2
        = k ^ 2 * (16 * (N : ℚ) ^ 2 * r ^ 2 + 4 * (x * z - (N : ℚ) ^ 2) ^ 2) := by ring
      _ = k ^ 2 * (16 * (N : ℚ) ^ 2 * (x * z) + 4 * (x * z - (N : ℚ) ^ 2) ^ 2) := by rw [hr_sq]
      _ = (k * (2 * (x * z + (N : ℚ) ^ 2))) ^ 2 := by ring
  have hpyth₂ : (k * (4 * (N : ℚ) * r)) ^ 2 + ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ^ 2 =
      (k * (2 * (N : ℚ) * (x + z))) ^ 2 := by
    rw [hb₂_sq]
    calc (k * (4 * (N : ℚ) * r)) ^ 2 + (k * (2 * (N : ℚ) * (x - z))) ^ 2
        = k ^ 2 * (16 * (N : ℚ) ^ 2 * r ^ 2 + 4 * (N : ℚ) ^ 2 * (x - z) ^ 2) := by ring
      _ = k ^ 2 * (16 * (N : ℚ) ^ 2 * (x * z) + 4 * (N : ℚ) ^ 2 * (x - z) ^ 2) := by rw [hr_sq]
      _ = (k * (2 * (N : ℚ) * (x + z))) ^ 2 := by ring
  have hsq₁ : IsSquare (a ^ 2 + (p ^ 2 + q ^ 2) ^ 2) :=
    Rat.isSquare_intCast_iff.mp ⟨k * (2 * (x * z + (N : ℚ) ^ 2)), by
      push_cast
      rw [ha_eq]
      have h1 : (k * (4 * (N : ℚ) * r)) ^ 2 + ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ^ 2 =
          (k * (2 * (x * z + (N : ℚ) ^ 2))) ^ 2 := by exact_mod_cast hpyth₁
      linear_combination h1⟩
  have hsq₂ : IsSquare (a ^ 2 + (p ^ 2 - q ^ 2) ^ 2) :=
    Rat.isSquare_intCast_iff.mp ⟨k * (2 * (N : ℚ) * (x + z)), by
      push_cast
      rw [ha_eq]
      have h2 : (k * (4 * (N : ℚ) * r)) ^ 2 + ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 =
          (k * (2 * (N : ℚ) * (x + z))) ^ 2 := by exact_mod_cast hpyth₂
      linear_combination h2⟩
  have hb₂_ne : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ≠ 0 := by
    rw [hb₂_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hNq) (sub_ne_zero.mpr hxz_ne.symm))
  refine ⟨?_, hb₁_eq, hpyth₁, hb₂_eq, hb₂_sq, hpyth₂⟩
  rw [isCommonLegOtherLegSqDiffSol_iff]
  refine ⟨?_, ?_, hsq₁, hsq₂⟩
  · have hprod_q : (a : ℚ) * p * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha_ne (ne_of_apply_ne (· ^ 2) hp_ne))
        (ne_of_apply_ne (· ^ 2) hq_ne)
    exact_mod_cast hprod_q
  · have hdiff_int : p ^ 2 - q ^ 2 ≠ 0 := by exact_mod_cast hb₂_ne
    exact sub_ne_zero.mp hdiff_int

/-- Integer-$k$ corollary of Theorem 3 (lines 506–519). -/
theorem commonLegOtherLegSqDiff_of_congruentPair_int {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) {k : ℤ} (hk : k ≠ 0)
    {a p q : ℤ}
    (ha_eq : (a : ℚ) = (k : ℚ) * (4 * (N : ℚ) * r))
    (hp_eq : (p : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z - (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z + (N : ℚ)))) :
    IsCommonLegOtherLegSqDiffSol a p q :=
  (commonLegOtherLegSqDiff_of_congruentPair hN hx hz hxz_ne hr hr_sq (Int.cast_ne_zero.mpr hk)
    ha_eq hp_eq hq_eq).1

/-- Theorem 3 (necessity, lines 457–519): every nontrivial integer solution $(a, p, q)$ of
Eq. (13) arises from a square-free congruent number $N > 0$, two distinct nontrivial
rational points $(x, y_1), (z, y_2)$ on $C_N$ with $r^2 = x z$ ($r \neq 0$), and a rational scaling
parameter $k \in \mathbb{Q}^\times$. -/
theorem exists_congruentPair_of_commonLegOtherLegSqDiff {a p q : ℤ}
    (h : IsCommonLegOtherLegSqDiffSol a p q) :
    ∃ (N : ℕ) (x y₁ z y₂ r k : ℚ),
      0 < N ∧ Squarefree N ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ≠ 0 ∧ r ^ 2 = x * z ∧ k ≠ 0 ∧
      (a : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ))) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hc₁_eq, hc₂_eq, _⟩ := h.exists_rightTriangles
  obtain ⟨hne, hpq_ne, _, _⟩ := isCommonLegOtherLegSqDiffSol_iff.mp h
  have ha_ne : (a : ℚ) ≠ 0 := by
    have : a ≠ 0 := fun ha0 ↦ hne (by simp [ha0])
    exact_mod_cast this
  have hp_ne : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := fun hp0 ↦ hne (by simp [hp0])
    exact_mod_cast this
  have hq_ne : (q : ℚ) ≠ 0 := by
    have : q ≠ 0 := fun hq0 ↦ hne (by simp [hq0])
    exact_mod_cast this
  have hc₁_ne : (c₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₁_pos.ne'
  have hc₂_ne : (c₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc₂_pos.ne'
  have hpq_ne_q : (p : ℚ) ^ 2 ≠ (q : ℚ) ^ 2 := by exact_mod_cast hpq_ne
  have hc₁_q : (a : ℚ) ^ 2 + ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ^ 2 = (c₁ : ℚ) ^ 2 := by
    exact_mod_cast hc₁_eq
  have hc₂_q : (a : ℚ) ^ 2 + ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 = (c₂ : ℚ) ^ 2 := by
    exact_mod_cast hc₂_eq
  obtain ⟨ξ, ζ, hξ2, hζ2, hsum, hdiff, _, _⟩ :=
    exists_hyperbola_params_of_commonLegOtherLegSqDiff
      (mul_ne_zero (mul_ne_zero ha_ne hc₁_ne) hc₂_ne)
      (mul_ne_zero hp_ne hq_ne) hpq_ne_q hc₁_q hc₂_q
  obtain ⟨hp_form, hq_form, hsq_id⟩ := sq_formulas_of_hyperbola_params ha_ne hsum hdiff
  have hξ_ne : (ξ : ℚ) ≠ 0 := ξ.ne_zero
  have hζ_ne : (ζ : ℚ) ≠ 0 := ζ.ne_zero
  let u : ℚ := (ξ : ℚ) / (ζ : ℚ)
  let v : ℚ := (ξ : ℚ) * (ζ : ℚ)
  have hu_ne : u ≠ 0 := div_ne_zero hξ_ne hζ_ne
  have hv_ne : v ≠ 0 := mul_ne_zero hξ_ne hζ_ne
  have huv_ne : u ≠ v := by
    intro heq
    dsimp only [u, v] at heq
    rw [div_eq_iff hζ_ne] at heq
    have hfac : (ξ : ℚ) * (1 - (ζ : ℚ) ^ 2) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact hξ_ne h0
    · exact hζ2 (by linear_combination -h0)
  have hu2 : u ^ 2 ≠ 1 := by
    intro h1
    have hdiff_sq : (ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2 = 0 := by
      dsimp only [u] at h1
      field_simp [hζ_ne] at h1
      linear_combination -h1
    rw [hdiff_sq, zero_mul] at hsq_id
    have hw0 : 4 * (ξ : ℚ) * (ζ : ℚ) * (p : ℚ) * (q : ℚ) / (a : ℚ) = 0 :=
      sq_eq_zero_iff.mp hsq_id.symm
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hξ_ne) hζ_ne) hp_ne) hq_ne)
      ha_ne hw0
  have hv2 : v ^ 2 ≠ 1 := by
    intro h1
    have hprod_sq : 1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2 = 0 := by
      dsimp only [v] at h1
      linear_combination -h1
    rw [hprod_sq, mul_zero] at hsq_id
    have hw0 : 4 * (ξ : ℚ) * (ζ : ℚ) * (p : ℚ) * (q : ℚ) / (a : ℚ) = 0 :=
      sq_eq_zero_iff.mp hsq_id.symm
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hξ_ne) hζ_ne) hp_ne) hq_ne)
      ha_ne hw0
  have hr₀ : u * v = (ξ : ℚ) ^ 2 := by
    dsimp only [u, v]
    field_simp [hζ_ne]
  let w₀ : ℚ := 4 * (ξ : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) / (a : ℚ)
  have hw₀ : u * v * (u ^ 2 - 1) * (v ^ 2 - 1) = w₀ ^ 2 := by
    dsimp only [u, v, w₀]
    have hlhs : ((ξ : ℚ) / (ζ : ℚ)) * ((ξ : ℚ) * (ζ : ℚ)) *
        (((ξ : ℚ) / (ζ : ℚ)) ^ 2 - 1) * (((ξ : ℚ) * (ζ : ℚ)) ^ 2 - 1) =
        ((ξ : ℚ) ^ 2 / (ζ : ℚ) ^ 2) *
          (((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2)) := by
      field_simp [hζ_ne]
      ring
    rw [hlhs, hsq_id]
    field_simp [hζ_ne, ha_ne]
  obtain ⟨N, x, y₁, z, y₂, r, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_ne, hr_sq, hbranch⟩ :=
    exists_congruentCurve_pair_of_mul_sub_sq hu_ne hv_ne huv_ne hu2 hv2 hr₀ hw₀
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hz_ne : z ≠ 0 := hz_pt.x_ne_zero
  have hv_div : v / (ξ : ℚ) = (ζ : ℚ) := by
    dsimp only [v]
    field_simp [hξ_ne]
  rcases hbranch with ⟨hrN, hzr⟩ | ⟨hrN, hzr⟩
  · rw [hv_div] at hzr
    let r' : ℚ := -r
    let k : ℚ := (a : ℚ) / (4 * (N : ℚ) * r')
    have hr'_ne : r' ≠ 0 := neg_ne_zero.mpr hr_ne
    have hr'_sq : r' ^ 2 = x * z := by
      dsimp only [r']; rw [neg_sq]; exact hr_sq
    have hk_ne : k ≠ 0 :=
      div_ne_zero ha_ne (mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr'_ne)
    have hp_sub : (p : ℚ) ^ 2 = (a : ℚ) * (r / (N : ℚ) + z / r) *
        (1 - (r / (N : ℚ)) * (z / r)) / (4 * (r / (N : ℚ)) * (z / r)) := by
      rw [hrN, hzr]; exact hp_form
    have hq_sub : (q : ℚ) ^ 2 = (a : ℚ) * (z / r - r / (N : ℚ)) *
        (1 + (r / (N : ℚ)) * (z / r)) / (4 * (r / (N : ℚ)) * (z / r)) := by
      rw [hrN, hzr]; exact hq_form
    obtain ⟨hp_fin, hq_fin⟩ :=
      sq_formulas_of_congruent_sub hN_pos hz_ne hr_ne hr_sq hp_sub hq_sub
    refine ⟨N, x, y₁, z, y₂, r', k, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr'_ne, hr'_sq, hk_ne,
      ?_, ?_, ?_⟩
    · dsimp only [k]; field_simp [hNq, hr'_ne]
    · rw [hp_fin]; dsimp only [k, r']; ring
    · rw [hq_fin]; dsimp only [k, r']; ring
  · rw [hv_div] at hzr
    have hξ_eq : (ξ : ℚ) = (N : ℚ) / r := by
      have h1 : (r / (N : ℚ))⁻¹ = ((ξ : ℚ)⁻¹)⁻¹ := congrArg Inv.inv hrN
      rw [inv_inv, inv_div] at h1
      exact h1.symm
    have hζ_eq : (ζ : ℚ) = r / z := by
      have h1 : (z / r)⁻¹ = ((ζ : ℚ)⁻¹)⁻¹ := congrArg Inv.inv hzr
      rw [inv_inv, inv_div] at h1
      exact h1.symm
    let k : ℚ := (a : ℚ) / (4 * (N : ℚ) * r)
    have hk_ne : k ≠ 0 :=
      div_ne_zero ha_ne (mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr_ne)
    have hd1 : 4 * ((N : ℚ) / r) * (r / z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hNq hr_ne)) (div_ne_zero hr_ne hz_ne)
    have hd2 : 4 * (N : ℚ) * r ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr_ne
    refine ⟨N, x, y₁, z, y₂, r, k, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_ne, hr_sq, hk_ne,
      ?_, ?_, ?_⟩
    · dsimp only [k]; field_simp [hNq, hr_ne]
    · rw [hp_form, hξ_eq, hζ_eq]
      dsimp only [k]
      have hrat : (a : ℚ) * ((N : ℚ) / r + r / z) * (1 - ((N : ℚ) / r) * (r / z)) /
          (4 * ((N : ℚ) / r) * (r / z)) =
          (a : ℚ) * (x + (N : ℚ)) * (z - (N : ℚ)) / (4 * (N : ℚ) * r) := by
        rw [div_eq_div_iff hd1 hd2]
        field_simp [hNq, hr_ne, hz_ne]
        linear_combination (z - (N : ℚ)) * hr_sq
      rw [hrat]
      ring
    · rw [hq_form, hξ_eq, hζ_eq]
      dsimp only [k]
      have hrat : (a : ℚ) * (r / z - (N : ℚ) / r) * (1 + ((N : ℚ) / r) * (r / z)) /
          (4 * ((N : ℚ) / r) * (r / z)) =
          (a : ℚ) * (x - (N : ℚ)) * (z + (N : ℚ)) / (4 * (N : ℚ) * r) := by
        rw [div_eq_div_iff hd1 hd2]
        field_simp [hNq, hr_ne, hz_ne]
        linear_combination ((N : ℚ) + z) * hr_sq
      rw [hrat]
      ring

/-! ### 4. Section 4 Numerical Examples -/

/-- Section 4 Numerical Example 1 (lines 547–554): for $N = 5$, nontrivial points
$x = 12005 / 31^2$ and $z = 45$ on $C_5$ with $r = 735 / 31$ and rational scale $k = 961 / 100$
yield $(a, p, q) = (4557, 82, 60)$ with
$$4557^2 + (82^2 + 60^2)^2 = 11285^2, \qquad 4557^2 + (82^2 - 60^2)^2 = 5525^2.$$ -/
theorem commonLegOtherLegSqDiff_example_five :
    IsNontrivialCongruentPoint 5 (12005 / 31 ^ 2) (1205400 / 31 ^ 3) ∧
      IsNontrivialCongruentPoint 5 45 300 ∧
      ((735 / 31 : ℚ) ^ 2 = (12005 / 31 ^ 2) * 45) ∧
      ((4557 : ℤ) : ℚ) = (961 / 100 : ℚ) * (4 * (5 : ℚ) * (735 / 31)) ∧
      ((82 : ℤ) : ℚ) ^ 2 = (961 / 100 : ℚ) * ((12005 / 31 ^ 2 + 5) * (45 - 5)) ∧
      ((60 : ℤ) : ℚ) ^ 2 = (961 / 100 : ℚ) * ((12005 / 31 ^ 2 - 5) * (45 + 5)) ∧
      IsCommonLegOtherLegSqDiffSol 4557 82 60 ∧
      (4557 : ℤ) ^ 2 + (82 ^ 2 + 60 ^ 2) ^ 2 = 11285 ^ 2 ∧
      (4557 : ℤ) ^ 2 + (82 ^ 2 - 60 ^ 2) ^ 2 = 5525 ^ 2 := by
  have hx : IsNontrivialCongruentPoint 5 (12005 / 31 ^ 2) (1205400 / 31 ^ 3) := by
    rw [isNontrivialCongruentPoint_iff]; norm_num
  have hz : IsNontrivialCongruentPoint 5 45 300 := by
    rw [isNontrivialCongruentPoint_iff]; norm_num
  have hsol : IsCommonLegOtherLegSqDiffSol 4557 82 60 :=
    (commonLegOtherLegSqDiff_of_congruentPair (by decide : 0 < 5) hx hz (by norm_num)
      (by norm_num : (735 / 31 : ℚ) ≠ 0) (by norm_num) (by norm_num : (961 / 100 : ℚ) ≠ 0)
      (by norm_num) (by norm_num) (by norm_num)).1
  exact ⟨hx, hz, by norm_num, by norm_num, by norm_num, by norm_num, hsol,
    by norm_num, by norm_num⟩

/-- Rational scaling witness for Theorem 3 (line 518): in Section 4 Numerical Example 1, no integer
$k \in \mathbb{Z}$ and $r \in \mathbb{Q}$ with $r^2 = (12005 / 31^2) \cdot 45$ can produce the
displayed solution $(a, p, q) = (4557, 82, 60)$ (whether $(x, z)$ is ordered as
$(12005 / 31^2, 45)$ or $(45, 12005 / 31^2)$). -/
theorem not_exists_int_scale_example_five :
    ¬ ∃ (k : ℤ) (r : ℚ),
      r ^ 2 = (12005 / 31 ^ 2 : ℚ) * 45 ∧
      ((4557 : ℤ) : ℚ) = (k : ℚ) * (4 * (5 : ℚ) * r) ∧
      (((82 : ℤ) : ℚ) ^ 2 = (k : ℚ) * ((12005 / 31 ^ 2 + 5) * (45 - 5)) ∨
        ((82 : ℤ) : ℚ) ^ 2 = (k : ℚ) * ((45 + 5) * (12005 / 31 ^ 2 - 5))) := by
  rintro ⟨k, r, _, _, h82 | h82⟩
  · have hq : ((100 * k : ℤ) : ℚ) = 961 := by
      push_cast
      have hv1 : ((82 : ℤ) : ℚ) ^ 2 = 6724 := by norm_num
      have hv2 : (12005 / 31 ^ 2 + (5 : ℚ)) * (45 - 5) = 672400 / 961 := by norm_num
      rw [hv1, hv2] at h82
      linear_combination -961 * h82 / 6724
    have hint : 100 * k = 961 := by exact_mod_cast hq
    omega
  · have hq : ((360000 * k : ℤ) : ℚ) = 6461764 := by
      push_cast
      have hv1 : ((82 : ℤ) : ℚ) ^ 2 = 6724 := by norm_num
      have hv2 : ((45 : ℚ) + 5) * (12005 / 31 ^ 2 - 5) = 360000 / 961 := by norm_num
      rw [hv1, hv2] at h82
      linear_combination -961 * h82
    have hint : 360000 * k = 6461764 := by exact_mod_cast hq
    omega

/-- Section 4 Numerical Example 2 (lines 557–564): for $N = 34$, nontrivial points
$x = 833 / 4^2$ and $z = 153 / 2^2$ on $C_{34}$ with $r = 357 / 8$ and rational scale
$k = 64 / 289$ yield $(a, p, q) = (1344, 17, 9)$ (with $(z, x) = (153 / 2^2, 833 / 4^2)$, or
$(1344, 9, 17)$ with $(x, z) = (833 / 4^2, 153 / 2^2)$) and
$$1344^2 + (17^2 + 9^2)^2 = 1394^2, \qquad 1344^2 + (17^2 - 9^2)^2 = 1360^2.$$ -/
theorem commonLegOtherLegSqDiff_example_thirtyFour :
    IsNontrivialCongruentPoint 34 (833 / 4 ^ 2) (18207 / 4 ^ 3) ∧
      IsNontrivialCongruentPoint 34 (153 / 2 ^ 2) (867 / 2 ^ 3) ∧
      ((357 / 8 : ℚ) ^ 2 = (153 / 2 ^ 2) * (833 / 4 ^ 2)) ∧
      ((1344 : ℤ) : ℚ) = (64 / 289 : ℚ) * (4 * (34 : ℚ) * (357 / 8)) ∧
      ((17 : ℤ) : ℚ) ^ 2 = (64 / 289 : ℚ) * ((153 / 2 ^ 2 + 34) * (833 / 4 ^ 2 - 34)) ∧
      ((9 : ℤ) : ℚ) ^ 2 = (64 / 289 : ℚ) * ((153 / 2 ^ 2 - 34) * (833 / 4 ^ 2 + 34)) ∧
      IsCommonLegOtherLegSqDiffSol 1344 17 9 ∧
      (1344 : ℤ) ^ 2 + (17 ^ 2 + 9 ^ 2) ^ 2 = 1394 ^ 2 ∧
      (1344 : ℤ) ^ 2 + (17 ^ 2 - 9 ^ 2) ^ 2 = 1360 ^ 2 := by
  have hx : IsNontrivialCongruentPoint 34 (833 / 4 ^ 2) (18207 / 4 ^ 3) := by
    rw [isNontrivialCongruentPoint_iff]; norm_num
  have hz : IsNontrivialCongruentPoint 34 (153 / 2 ^ 2) (867 / 2 ^ 3) := by
    rw [isNontrivialCongruentPoint_iff]; norm_num
  have hsol : IsCommonLegOtherLegSqDiffSol 1344 17 9 :=
    (commonLegOtherLegSqDiff_of_congruentPair (by decide : 0 < 34) hz hx (by norm_num)
      (by norm_num : (357 / 8 : ℚ) ≠ 0) (by norm_num) (by norm_num : (64 / 289 : ℚ) ≠ 0)
      (by norm_num) (by norm_num) (by norm_num)).1
  exact ⟨hx, hz, by norm_num, by norm_num, by norm_num, by norm_num, hsol,
    by norm_num, by norm_num⟩

end Papers.arxiv_1504_04584

end
