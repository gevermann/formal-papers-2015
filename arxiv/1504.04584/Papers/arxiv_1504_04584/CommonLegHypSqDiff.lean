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
# Common Legs and Hypotenuses $p^2 \pm q^2$: System $(p^2 \pm q^2)^2 - a^2 = \square$

Formalization of Section 2 of Mamuka Meskhishvili, "Diophantine Equations and Congruent Number
Equation Solutions" (`arXiv:1504.04584v1`, lines 133–284):

1. **System Eq. (3)**: `IsCommonLegHypSqDiffSol a p q` captures integer solutions
   ($a p q \neq 0$, $p^2 \neq q^2$) of
   $$(p^2 + q^2)^2 - a^2 = \square, \qquad (p^2 - q^2)^2 - a^2 = \square,$$
   together with `hypotenuse_diff_zero_of_eq_neg` showing why $p = -q$ collapses
   $c_2 = p^2 - q^2 = 0$ and `degenerate_second_leg_iff_eq_abs` characterizing when the second
   leg $b_2$ vanishes ($|a| = |p^2 - q^2|$), which is excluded whenever $(p^2 - q^2)^2 \neq a^2$.
2. **Hyperbola parametrization (Eqs. (4)–(5))**:
   - `exists_unitHyperbola_params_of_sq_diff` constructs $\xi, \zeta \in \mathbb{Q}^\times$
     ($\xi^2 \neq 1$, $\zeta^2 \neq 1$) from $(p^2 + q^2)^2 - a^2 = b_1^2$ and
     $(p^2 - q^2)^2 - a^2 = b_2^2$ ($a b_1 b_2 \neq 0$) satisfying
     $(p^2 + q^2) / a = (1 + \xi^2) / (2 \xi)$ and $(p^2 - q^2) / a = (1 + \zeta^2) / (2 \zeta)$.
   - `sq_formulas_of_unitHyperbola_params` deduces Eq. (5):
     $$p^2 = \frac{a(\xi + \zeta)(1 + \xi\zeta)}{4\xi\zeta}, \qquad
       q^2 = \frac{a(\zeta - \xi)(1 - \xi\zeta)}{4\xi\zeta},$$
     together with $(\zeta^2 - \xi^2)(1 - (\xi\zeta)^2) = (4\xi\zeta p q / a)^2$ and the rational
     square identity for $(\xi / \zeta)(\xi\zeta)(1 - (\xi/\zeta)^2)(1 - (\xi\zeta)^2)$.
3. **Theorem 1 and Pythagorean side identities Eq. (7)**:
   - `commonLegHypSqDiff_of_congruentPair` proves sufficiency over $k \in \mathbb{Q}^\times$ and
     the side formulas Eq. (7), with integer-$k$ corollary
     `commonLegHypSqDiff_of_congruentPair_int`.
   - `exists_congruentPair_of_commonLegHypSqDiff` proves necessity for non-degenerate solutions
     (`(p^2 - q^2)^2 ≠ a^2`, i.e. $b_2 \neq 0$) via Eqs. (4)–(5) and
     `exists_congruentCurve_pair_of_mul_sub_sq`.
   - `not_int_k_commonLegHypSqDiff_4653_74_23` proves that $(a, p, q) = (4653, 74, 23)$ satisfies
     `IsCommonLegHypSqDiffSol` (with $(p^2 - q^2)^2 \neq a^2$), yet admits no integer parameter
     $k \in \mathbb{Z}$ in Theorem 1's formulas.
4. **Numerical Examples 1 and 2**: `commonLegHypSqDiff_example_six` ($N = 6$) and
   `commonLegHypSqDiff_example_thirtyFour` ($N = 34$).

## Main declarations

- `Papers.arxiv_1504_04584.IsCommonLegHypSqDiffSol`,
  `Papers.arxiv_1504_04584.hypotenuse_diff_zero_of_eq_neg`,
  `Papers.arxiv_1504_04584.degenerate_second_leg_iff_eq_abs`.
- `Papers.arxiv_1504_04584.exists_unitHyperbola_params_of_sq_diff`,
  `Papers.arxiv_1504_04584.sq_formulas_of_unitHyperbola_params`.
- `Papers.arxiv_1504_04584.commonLegHypSqDiff_of_congruentPair`,
  `Papers.arxiv_1504_04584.commonLegHypSqDiff_of_congruentPair_int`,
  `Papers.arxiv_1504_04584.exists_congruentPair_of_commonLegHypSqDiff`,
  `Papers.arxiv_1504_04584.not_int_k_commonLegHypSqDiff_4653_74_23`.
- `Papers.arxiv_1504_04584.commonLegHypSqDiff_example_six`,
  `Papers.arxiv_1504_04584.commonLegHypSqDiff_example_thirtyFour`.

## Source correspondence

`main.tex` (`arXiv:1504.04584v1`, Section 2, lines 133–284):

- System Eq. (3) and nontriviality (lines 136–160): `IsCommonLegHypSqDiffSol`,
  `hypotenuse_diff_zero_of_eq_neg`, `degenerate_second_leg_iff_eq_abs`.
- Equations (4)–(6) (lines 163–220):
  `exists_unitHyperbola_params_of_sq_diff`, `sq_formulas_of_unitHyperbola_params`.
- Theorem 1 and Eq. (7) (lines 224–256): `commonLegHypSqDiff_of_congruentPair`,
  `commonLegHypSqDiff_of_congruentPair_int`, `exists_congruentPair_of_commonLegHypSqDiff`,
  `not_int_k_commonLegHypSqDiff_4653_74_23`.
- Section 2 Numerical Examples 1 & 2 (lines 259–283): `commonLegHypSqDiff_example_six`,
  `commonLegHypSqDiff_example_thirtyFour`.

## Formalization notes

1. On line 159, the nontriviality condition $a_1 b_1 c_1 a_2 b_2 c_2 \neq 0$ (line 152) is written
   as $a p q \neq 0, p \neq q$, omitting $p \neq -q$ (which collapses $c_2 = p^2 - q^2 = 0$; see
   `hypotenuse_diff_zero_of_eq_neg`) and $|a| \neq |p^2 - q^2|$ (which collapses $b_2 = 0$, e.g.
   $(a, p, q) = (3, 2, 1)$ where $(2^2 + 1^2)^2 - 3^2 = 4^2$ and $(2^2 - 1^2)^2 - 3^2 = 0^2$; see
   `degenerate_second_leg_iff_eq_abs`).
2. In Theorem 1 (line 236), the scaling parameter $k$ is stated to be an integer rather than a
   nonzero rational number $k \in \mathbb{Q}^\times$. Section 2 Numerical Example 1
   $(a, p, q) = (4653, 74, 23)$ requires $k = 2209 / 144 \notin \mathbb{Z}$ and admits no
   representation with $k \in \mathbb{Z}$ (`not_int_k_commonLegHypSqDiff_4653_74_23`).
-/

public section

namespace Papers.arxiv_1504_04584

/-! ### 1. Diophantine System Eq. (3): Common Leg $a$ and Hypotenuses $p^2 \pm q^2$ -/

/-- Integer solution to Diophantine system Eq. (3):
$(p^2 + q^2)^2 - a^2 = \square$ and $(p^2 - q^2)^2 - a^2 = \square$ with $a p q \neq 0$ and
$p^2 \neq q^2$. -/
@[expose] def IsCommonLegHypSqDiffSol (a p q : ℤ) : Prop :=
  a * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
    IsSquare ((p ^ 2 + q ^ 2) ^ 2 - a ^ 2) ∧
    IsSquare ((p ^ 2 - q ^ 2) ^ 2 - a ^ 2)

/-- Defining formula for `IsCommonLegHypSqDiffSol`. -/
theorem isCommonLegHypSqDiffSol_def (a p q : ℤ) :
    IsCommonLegHypSqDiffSol a p q =
      (a * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
        IsSquare ((p ^ 2 + q ^ 2) ^ 2 - a ^ 2) ∧
        IsSquare ((p ^ 2 - q ^ 2) ^ 2 - a ^ 2)) :=
  rfl

@[simp, grind =]
theorem isCommonLegHypSqDiffSol_iff {a p q : ℤ} :
    IsCommonLegHypSqDiffSol a p q ↔
      a * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
        IsSquare ((p ^ 2 + q ^ 2) ^ 2 - a ^ 2) ∧
        IsSquare ((p ^ 2 - q ^ 2) ^ 2 - a ^ 2) :=
  Iff.rfl

/-- If $p = -q$, the second hypotenuse $c_2 = p^2 - q^2$ collapses to $0$, even when $p \neq q$
($q \neq 0$). -/
theorem hypotenuse_diff_zero_of_eq_neg {p q : ℤ} (h : p = -q) :
    p ^ 2 - q ^ 2 = 0 ∧ (q ≠ 0 → p ≠ q) :=
  ⟨by rw [h]; ring, fun hq hpq ↦ hq (by omega)⟩

/-- Whenever $a = \pm (p^2 - q^2)$ with $p q \neq 0$ and $p^2 \neq q^2$, the tuple $(a, p, q)$
satisfies `IsCommonLegHypSqDiffSol a p q` with degenerate second leg $b_2 = 0$ (since
$(p^2 + q^2)^2 - (p^2 - q^2)^2 = (2 p q)^2$), whereas $a_1 b_1 c_1 a_2 b_2 c_2 \neq 0$ holds if and
only if $(p^2 - q^2)^2 \neq a^2$. -/
theorem degenerate_second_leg_iff_eq_abs {a p q : ℤ} (h : IsCommonLegHypSqDiffSol a p q) :
    (∃ b₁ b₂ : ℤ, a * b₁ * (p ^ 2 + q ^ 2) * a * b₂ * (p ^ 2 - q ^ 2) ≠ 0 ∧
      (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = b₁ ^ 2 ∧ (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = b₂ ^ 2) ↔
    (p ^ 2 - q ^ 2) ^ 2 ≠ a ^ 2 := by
  obtain ⟨hne, hpq, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := isCommonLegHypSqDiffSol_iff.mp h
  have ha : a ≠ 0 := fun ha0 ↦ hne (by simp [ha0])
  have hp : p ≠ 0 := fun hp0 ↦ hne (by simp [hp0])
  have hq : q ≠ 0 := fun hq0 ↦ hne (by simp [hq0])
  refine ⟨?_, fun hdiff_ne ↦ ?_⟩
  · rintro ⟨b₁', b₂', hprod, _, hb₂'_sq⟩ heq
    have hb₂'0 : b₂' ^ 2 = 0 := by linear_combination -hb₂'_sq + heq
    have hb₂'_z : b₂' = 0 := sq_eq_zero_iff.mp hb₂'0
    exact hprod (by simp [hb₂'_z])
  · have hb₁_sq : (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = b₁ ^ 2 := by linear_combination hb₁
    have hb₂_sq : (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = b₂ ^ 2 := by linear_combination hb₂
    have hb₂_ne : b₂ ≠ 0 := by
      rintro rfl
      exact hdiff_ne (sub_eq_zero.mp (by linear_combination hb₂_sq))
    have hb₁_ne : b₁ ≠ 0 := by
      rintro rfl
      have heq1 : (p ^ 2 + q ^ 2) ^ 2 = a ^ 2 := by linear_combination hb₁_sq
      have h4pq : 4 * p ^ 2 * q ^ 2 + b₂ ^ 2 = 0 := by linear_combination heq1 - hb₂_sq
      have hpos : 0 < 4 * p ^ 2 * q ^ 2 := by positivity
      have hnn : 0 ≤ b₂ ^ 2 := sq_nonneg b₂
      linarith
    have hc₁_ne : p ^ 2 + q ^ 2 ≠ 0 := (by positivity : 0 < p ^ 2 + q ^ 2).ne'
    have hc₂_ne : p ^ 2 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hpq
    refine ⟨b₁, b₂, ?_, hb₁_sq, hb₂_sq⟩
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb₁_ne) hc₁_ne) ha) hb₂_ne) hc₂_ne

/-! ### 2. Unit Hyperbola Parametrization (Eqs. (4) and (5)) -/

/-- Unit hyperbola parametrization (Eq. (4)): given rational numbers satisfying
$(p^2 + q^2)^2 - a^2 = b_1^2$ and $(p^2 - q^2)^2 - a^2 = b_2^2$ with $a b_1 b_2 \neq 0$,
there exist units $\xi, \zeta \in \mathbb{Q}^\times$ with $\xi^2 \neq 1$ and $\zeta^2 \neq 1$
such that $(p^2 + q^2) / a = (1 + \xi^2) / (2 \xi)$ and
$(p^2 - q^2) / a = (1 + \zeta^2) / (2 \zeta)$. -/
theorem exists_unitHyperbola_params_of_sq_diff {a p q b₁ b₂ : ℚ}
    (hab : a * b₁ * b₂ ≠ 0)
    (hb₁ : (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = b₁ ^ 2)
    (hb₂ : (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = b₂ ^ 2) :
    ∃ ξ ζ : ℚˣ,
      (ξ : ℚ) ^ 2 ≠ 1 ∧ (ζ : ℚ) ^ 2 ≠ 1 ∧
      (p ^ 2 + q ^ 2) / a = (1 + (ξ : ℚ) ^ 2) / (2 * (ξ : ℚ)) ∧
      (p ^ 2 - q ^ 2) / a = (1 + (ζ : ℚ) ^ 2) / (2 * (ζ : ℚ)) := by
  have ha_ne : a ≠ 0 := fun ha0 ↦ hab (by simp [ha0])
  have hb₁_ne : b₁ ≠ 0 := fun hb0 ↦ hab (by simp [hb0])
  have hb₂_ne : b₂ ≠ 0 := fun hb0 ↦ hab (by simp [hb0])
  have hnum₁ : p ^ 2 + q ^ 2 - b₁ ≠ 0 := by
    intro hdiff
    have heq : p ^ 2 + q ^ 2 = b₁ := sub_eq_zero.mp hdiff
    rw [heq] at hb₁
    exact ha_ne (sq_eq_zero_iff.mp (by linear_combination -hb₁))
  have hnum₂ : p ^ 2 - q ^ 2 - b₂ ≠ 0 := by
    intro hdiff
    have heq : p ^ 2 - q ^ 2 = b₂ := sub_eq_zero.mp hdiff
    rw [heq] at hb₂
    exact ha_ne (sq_eq_zero_iff.mp (by linear_combination -hb₂))
  set ξ₀ : ℚ := (p ^ 2 + q ^ 2 - b₁) / a
  set ζ₀ : ℚ := (p ^ 2 - q ^ 2 - b₂) / a
  have hξ₀_ne : ξ₀ ≠ 0 := div_ne_zero hnum₁ ha_ne
  have hζ₀_ne : ζ₀ ≠ 0 := div_ne_zero hnum₂ ha_ne
  have hξ₀_id : (p ^ 2 + q ^ 2) / a = (1 + ξ₀ ^ 2) / (2 * ξ₀) ∧
      b₁ / a = (1 - ξ₀ ^ 2) / (2 * ξ₀) := by
    dsimp only [ξ₀]
    field_simp [ha_ne, hnum₁]
    exact ⟨by linear_combination hb₁, by linear_combination hb₁⟩
  have hζ₀_id : (p ^ 2 - q ^ 2) / a = (1 + ζ₀ ^ 2) / (2 * ζ₀) ∧
      b₂ / a = (1 - ζ₀ ^ 2) / (2 * ζ₀) := by
    dsimp only [ζ₀]
    field_simp [ha_ne, hnum₂]
    exact ⟨by linear_combination hb₂, by linear_combination hb₂⟩
  have hξ₀_sq : ξ₀ ^ 2 ≠ 1 := by
    intro h1
    have hb₁0 : b₁ / a = 0 := by rw [hξ₀_id.2, h1]; norm_num
    exact hb₁_ne ((div_eq_zero_iff.mp hb₁0).resolve_right ha_ne)
  have hζ₀_sq : ζ₀ ^ 2 ≠ 1 := by
    intro h1
    have hb₂0 : b₂ / a = 0 := by rw [hζ₀_id.2, h1]; norm_num
    exact hb₂_ne ((div_eq_zero_iff.mp hb₂0).resolve_right ha_ne)
  exact ⟨Units.mk0 ξ₀ hξ₀_ne, Units.mk0 ζ₀ hζ₀_ne, hξ₀_sq, hζ₀_sq, hξ₀_id.1, hζ₀_id.1⟩

/-- Equation (5) and the quartic square identities: from Eq. (4) with $a \neq 0$ and
$\xi, \zeta \in \mathbb{Q}^\times$, one obtains
$$p^2 = \frac{a(\xi + \zeta)(1 + \xi\zeta)}{4\xi\zeta}, \qquad
  q^2 = \frac{a(\zeta - \xi)(1 - \xi\zeta)}{4\xi\zeta},$$
$(\zeta^2 - \xi^2)(1 - (\xi\zeta)^2) = (4\xi\zeta p q / a)^2$, and
$(\xi/\zeta)(\xi\zeta)(1 - (\xi/\zeta)^2)(1 - (\xi\zeta)^2) = (4 \xi^2 p q / a)^2$. -/
theorem sq_formulas_of_unitHyperbola_params {a p q : ℚ} (ha : a ≠ 0) (ξ ζ : ℚˣ)
    (hsum : (p ^ 2 + q ^ 2) / a = (1 + (ξ : ℚ) ^ 2) / (2 * (ξ : ℚ)))
    (hdiff : (p ^ 2 - q ^ 2) / a = (1 + (ζ : ℚ) ^ 2) / (2 * (ζ : ℚ))) :
    p ^ 2 = a * ((ξ : ℚ) + (ζ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ)) ∧
    q ^ 2 = a * ((ζ : ℚ) - (ξ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ)) ∧
    ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) =
      (4 * (ξ : ℚ) * (ζ : ℚ) * p * q / a) ^ 2 ∧
    ((ξ : ℚ) / (ζ : ℚ)) * ((ξ : ℚ) * (ζ : ℚ)) *
        (1 - ((ξ : ℚ) / (ζ : ℚ)) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) =
      (4 * (ξ : ℚ) ^ 2 * p * q / a) ^ 2 := by
  have hξ : (ξ : ℚ) ≠ 0 := ξ.ne_zero
  have hζ : (ζ : ℚ) ≠ 0 := ζ.ne_zero
  have hA : (p ^ 2 + q ^ 2) * (ξ : ℚ) * 2 = a * (1 + (ξ : ℚ) ^ 2) := by
    field_simp [ha, hξ] at hsum
    exact hsum
  have hB : (p ^ 2 - q ^ 2) * (ζ : ℚ) * 2 = a * (1 + (ζ : ℚ) ^ 2) := by
    field_simp [ha, hζ] at hdiff
    exact hdiff
  have hp2 : p ^ 2 =
      a * ((ξ : ℚ) + (ζ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ)) := by
    field_simp [hξ, hζ]
    linear_combination (ζ : ℚ) * hA + (ξ : ℚ) * hB
  have hq2 : q ^ 2 =
      a * ((ζ : ℚ) - (ξ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ)) := by
    field_simp [hξ, hζ]
    linear_combination (ζ : ℚ) * hA - (ξ : ℚ) * hB
  have hprod : ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) =
      (4 * (ξ : ℚ) * (ζ : ℚ) * p * q / a) ^ 2 := by
    have hpq2 : p ^ 2 * q ^ 2 =
        a ^ 2 * ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) /
          (16 * (ξ : ℚ) ^ 2 * (ζ : ℚ) ^ 2) := by
      rw [hp2, hq2]
      field_simp [hξ, hζ]
      ring
    field_simp [ha]
    have hclear : p ^ 2 * q ^ 2 * (16 * (ξ : ℚ) ^ 2 * (ζ : ℚ) ^ 2) =
        a ^ 2 * ((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) := by
      rw [hpq2]
      field_simp [hξ, hζ]
    linear_combination -hclear
  refine ⟨hp2, hq2, hprod, ?_⟩
  have h4 : ((ξ : ℚ) / (ζ : ℚ)) * ((ξ : ℚ) * (ζ : ℚ)) *
      (1 - ((ξ : ℚ) / (ζ : ℚ)) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2) =
      ((ξ : ℚ) / (ζ : ℚ)) ^ 2 *
        (((ζ : ℚ) ^ 2 - (ξ : ℚ) ^ 2) * (1 - ((ξ : ℚ) * (ζ : ℚ)) ^ 2)) := by
    field_simp [hζ]
  rw [h4, hprod]
  field_simp [hζ, ha]

/-! ### 3. Theorem 1 and Pythagorean Side Formulas Eq. (7) -/

/-- Theorem 1 (sufficiency) and Pythagorean side identities Eq. (7): given $N > 0$,
distinct nontrivial rational points $(x, y_1), (z, y_2)$ on $C_N$ with $r \neq 0$, $r^2 = x z$,
$k \in \mathbb{Q}^\times$, and integers $(a, p, q)$ satisfying Theorem 1's formulas, $(a, p, q)$
is a non-degenerate solution of `IsCommonLegHypSqDiffSol a p q` (with $(p^2 - q^2)^2 \neq a^2$),
and the Pythagorean triples $(a_1, b_1, c_1)$ and $(a_2, b_2, c_2)$ of Eq. (7) satisfy
$a_1^2 + b_1^2 = c_1^2$ and $a_2^2 + b_2^2 = c_2^2$. -/
theorem commonLegHypSqDiff_of_congruentPair {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) {k : ℚ} (hk : k ≠ 0)
    {a p q : ℤ}
    (ha_eq : (a : ℚ) = k * (4 * (N : ℚ) * r))
    (hp_eq : (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ)))) :
    let a₁ : ℚ := k * (4 * (N : ℚ) * r)
    let b₁ : ℚ := k * (2 * (x * z - (N : ℚ) ^ 2))
    let c₁ : ℚ := (p ^ 2 + q ^ 2 : ℤ)
    let a₂ : ℚ := k * (4 * (N : ℚ) * r)
    let b₂ : ℚ := k * (2 * (N : ℚ) * (x - z))
    let c₂ : ℚ := (p ^ 2 - q ^ 2 : ℤ)
    IsCommonLegHypSqDiffSol a p q ∧
      (p ^ 2 - q ^ 2) ^ 2 ≠ a ^ 2 ∧
      c₁ = k * (2 * (x * z + (N : ℚ) ^ 2)) ∧ a₁ ^ 2 + b₁ ^ 2 = c₁ ^ 2 ∧
      c₂ = k * (2 * (N : ℚ) * (x + z)) ∧ a₂ ^ 2 + b₂ ^ 2 = c₂ ^ 2 ∧
      b₁ ≠ 0 ∧ b₂ ≠ 0 := by
  dsimp only
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ha_ne : (a : ℚ) ≠ 0 := by
    rw [ha_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr)
  have hp_ne : (p : ℚ) ^ 2 ≠ 0 := by
    rw [hp_eq]
    exact mul_ne_zero hk (mul_ne_zero (add_eq_zero_iff_eq_neg.not.mpr hx.x_ne_neg_natCast)
      (add_eq_zero_iff_eq_neg.not.mpr hz.x_ne_neg_natCast))
  have hq_ne : (q : ℚ) ^ 2 ≠ 0 := by
    rw [hq_eq]
    exact mul_ne_zero hk (mul_ne_zero (sub_ne_zero.mpr hx.x_ne_natCast)
      (sub_ne_zero.mpr hz.x_ne_natCast))
  have hc₁_eq : ((p ^ 2 + q ^ 2 : ℤ) : ℚ) = k * (2 * (x * z + (N : ℚ) ^ 2)) := by
    push_cast; rw [hp_eq, hq_eq]; ring
  have hc₂_eq : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) = k * (2 * (N : ℚ) * (x + z)) := by
    push_cast; rw [hp_eq, hq_eq]; ring
  have hpyth₁ : (k * (4 * (N : ℚ) * r)) ^ 2 + (k * (2 * (x * z - (N : ℚ) ^ 2))) ^ 2 =
      ((p ^ 2 + q ^ 2 : ℤ) : ℚ) ^ 2 := by
    rw [hc₁_eq]
    calc (k * (4 * (N : ℚ) * r)) ^ 2 + (k * (2 * (x * z - (N : ℚ) ^ 2))) ^ 2
        = k ^ 2 * (16 * (N : ℚ) ^ 2 * r ^ 2 + 4 * (x * z - (N : ℚ) ^ 2) ^ 2) := by ring
      _ = k ^ 2 * (16 * (N : ℚ) ^ 2 * (x * z) + 4 * (x * z - (N : ℚ) ^ 2) ^ 2) := by rw [hr_sq]
      _ = (k * (2 * (x * z + (N : ℚ) ^ 2))) ^ 2 := by ring
  have hpyth₂ : (k * (4 * (N : ℚ) * r)) ^ 2 + (k * (2 * (N : ℚ) * (x - z))) ^ 2 =
      ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ^ 2 := by
    rw [hc₂_eq]
    calc (k * (4 * (N : ℚ) * r)) ^ 2 + (k * (2 * (N : ℚ) * (x - z))) ^ 2
        = k ^ 2 * (16 * (N : ℚ) ^ 2 * r ^ 2 + 4 * (N : ℚ) ^ 2 * (x - z) ^ 2) := by ring
      _ = k ^ 2 * (16 * (N : ℚ) ^ 2 * (x * z) + 4 * (N : ℚ) ^ 2 * (x - z) ^ 2) := by rw [hr_sq]
      _ = (k * (2 * (N : ℚ) * (x + z))) ^ 2 := by ring
  have hb₁_ne : k * (2 * (x * z - (N : ℚ) ^ 2)) ≠ 0 :=
    mul_ne_zero hk (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (hx.mul_ne_sq hz)))
  have hb₂_ne : k * (2 * (N : ℚ) * (x - z)) ≠ 0 :=
    mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hNq) (sub_ne_zero.mpr hxz_ne))
  have hc₂_ne : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ≠ 0 := by
    rw [hc₂_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hNq) (hx.add_ne_zero hz))
  have hsq₁ : IsSquare ((p ^ 2 + q ^ 2) ^ 2 - a ^ 2) :=
    Rat.isSquare_intCast_iff.mp ⟨k * (2 * (x * z - (N : ℚ) ^ 2)), by
      have hcast : (((p ^ 2 + q ^ 2) ^ 2 - a ^ 2 : ℤ) : ℚ) =
          ((p ^ 2 + q ^ 2 : ℤ) : ℚ) ^ 2 - (a : ℚ) ^ 2 := by push_cast; ring
      rw [hcast, ha_eq]
      linear_combination -hpyth₁⟩
  have hsq₂ : IsSquare ((p ^ 2 - q ^ 2) ^ 2 - a ^ 2) :=
    Rat.isSquare_intCast_iff.mp ⟨k * (2 * (N : ℚ) * (x - z)), by
      have hcast : (((p ^ 2 - q ^ 2) ^ 2 - a ^ 2 : ℤ) : ℚ) =
          ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ^ 2 - (a : ℚ) ^ 2 := by push_cast; ring
      rw [hcast, ha_eq]
      linear_combination -hpyth₂⟩
  have hdiff_sq_ne : (p ^ 2 - q ^ 2) ^ 2 ≠ a ^ 2 := by
    intro heq_int
    have heq_q : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ^ 2 = (a : ℚ) ^ 2 := by exact_mod_cast heq_int
    have hb₂_sq0 : (k * (2 * (N : ℚ) * (x - z))) ^ 2 = 0 := by
      have ha_sq : (a : ℚ) ^ 2 = (k * (4 * (N : ℚ) * r)) ^ 2 := by rw [ha_eq]
      linear_combination hpyth₂ + heq_q + ha_sq
    exact hb₂_ne (sq_eq_zero_iff.mp hb₂_sq0)
  refine ⟨?_, hdiff_sq_ne, hc₁_eq, hpyth₁, hc₂_eq, hpyth₂, hb₁_ne, hb₂_ne⟩
  rw [isCommonLegHypSqDiffSol_iff]
  refine ⟨?_, ?_, hsq₁, hsq₂⟩
  · have hprod_q : (a : ℚ) * p * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha_ne (ne_of_apply_ne (· ^ 2) hp_ne))
        (ne_of_apply_ne (· ^ 2) hq_ne)
    exact_mod_cast hprod_q
  · have hpq_q : (p : ℚ) ^ 2 - (q : ℚ) ^ 2 ≠ 0 := by simpa using hc₂_ne
    exact_mod_cast sub_ne_zero.mp hpq_q

/-- Integer-$k$ corollary of Theorem 1. -/
theorem commonLegHypSqDiff_of_congruentPair_int {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) {k : ℤ} (hk : k ≠ 0)
    {a p q : ℤ}
    (ha_eq : (a : ℚ) = (k : ℚ) * (4 * (N : ℚ) * r))
    (hp_eq : (p : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z - (N : ℚ)))) :
    IsCommonLegHypSqDiffSol a p q ∧ (p ^ 2 - q ^ 2) ^ 2 ≠ a ^ 2 := by
  have h := commonLegHypSqDiff_of_congruentPair hN hx hz hxz_ne hr hr_sq
    (Int.cast_ne_zero.mpr hk) ha_eq hp_eq hq_eq
  exact ⟨h.1, h.2.1⟩

/-- Theorem 1 (necessity): every non-degenerate integer solution $(a, p, q)$ of Eq. (3)
(`IsCommonLegHypSqDiffSol a p q` with $(p^2 - q^2)^2 \neq a^2$, i.e. $b_2 \neq 0$) arises from a
square-free congruent number $N > 0$, two distinct nontrivial rational points $(x, y_1), (z, y_2)$
on $C_N$ with $r \neq 0$, $r^2 = x z$, and a nonzero rational scaling parameter
$k \in \mathbb{Q}^\times$. -/
theorem exists_congruentPair_of_commonLegHypSqDiff {a p q : ℤ}
    (h : IsCommonLegHypSqDiffSol a p q) (hndeg : (p ^ 2 - q ^ 2) ^ 2 ≠ a ^ 2) :
    ∃ (N : ℕ) (x y₁ z y₂ r k : ℚ),
      0 < N ∧ Squarefree N ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ≠ 0 ∧ r ^ 2 = x * z ∧ k ≠ 0 ∧
      (a : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) := by
  obtain ⟨b₁, b₂, hprod, hb₁_sq, hb₂_sq⟩ :=
    (degenerate_second_leg_iff_eq_abs h).mpr hndeg
  obtain ⟨hne, _, _, _⟩ := isCommonLegHypSqDiffSol_iff.mp h
  have ha_ne : (a : ℚ) ≠ 0 := by
    have : a ≠ 0 := fun ha0 ↦ hne (by simp [ha0])
    exact_mod_cast this
  have hp_ne : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := fun hp0 ↦ hne (by simp [hp0])
    exact_mod_cast this
  have hq_ne : (q : ℚ) ≠ 0 := by
    have : q ≠ 0 := fun hq0 ↦ hne (by simp [hq0])
    exact_mod_cast this
  have hb₁_ne : (b₁ : ℚ) ≠ 0 := by
    have : b₁ ≠ 0 := fun hb0 ↦ hprod (by simp [hb0])
    exact_mod_cast this
  have hb₂_ne : (b₂ : ℚ) ≠ 0 := by
    have : b₂ ≠ 0 := fun hb0 ↦ hprod (by simp [hb0])
    exact_mod_cast this
  have hab_q : (a : ℚ) * (b₁ : ℚ) * (b₂ : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha_ne hb₁_ne) hb₂_ne
  have hb₁_q : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ^ 2 - (a : ℚ) ^ 2 = (b₁ : ℚ) ^ 2 := by
    exact_mod_cast hb₁_sq
  have hb₂_q : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 - (a : ℚ) ^ 2 = (b₂ : ℚ) ^ 2 := by
    exact_mod_cast hb₂_sq
  obtain ⟨ξ, ζ, hξ2, hζ2, hξ_hyp, hζ_hyp⟩ :=
    exists_unitHyperbola_params_of_sq_diff hab_q hb₁_q hb₂_q
  obtain ⟨hp_form, hq_form, _, hquartic⟩ :=
    sq_formulas_of_unitHyperbola_params ha_ne ξ ζ hξ_hyp hζ_hyp
  have hξ_ne : (ξ : ℚ) ≠ 0 := ξ.ne_zero
  have hζ_ne : (ζ : ℚ) ≠ 0 := ζ.ne_zero
  set u : ℚ := (ξ : ℚ) / (ζ : ℚ)
  set v : ℚ := (ξ : ℚ) * (ζ : ℚ)
  have hu_ne : u ≠ 0 := div_ne_zero hξ_ne hζ_ne
  have hv_ne : v ≠ 0 := mul_ne_zero hξ_ne hζ_ne
  have huv_ne : u ≠ v := by
    intro heq
    apply hζ2
    dsimp only [u, v] at heq
    field_simp [hζ_ne] at heq
    exact heq.symm
  have hu2 : u ^ 2 ≠ 1 := by
    intro h1
    have hdiff0 : ((ζ : ℚ) - (ξ : ℚ)) * ((ζ : ℚ) + (ξ : ℚ)) = 0 := by
      dsimp only [u] at h1
      field_simp [hζ_ne] at h1
      linear_combination -h1
    rcases mul_eq_zero.mp hdiff0 with hsub | hadd
    · apply hq_ne
      exact sq_eq_zero_iff.mp (by rw [hq_form, hsub]; ring)
    · apply hp_ne
      have hcomm : (ξ : ℚ) + (ζ : ℚ) = (ζ : ℚ) + (ξ : ℚ) := add_comm _ _
      exact sq_eq_zero_iff.mp (by rw [hp_form, hcomm, hadd]; ring)
  have hv2 : v ^ 2 ≠ 1 := by
    intro h1
    have hdiff0 : (1 - (ξ : ℚ) * (ζ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) = 0 := by
      dsimp only [v] at h1
      linear_combination -h1
    rcases mul_eq_zero.mp hdiff0 with hsub | hadd
    · apply hq_ne
      exact sq_eq_zero_iff.mp (by rw [hq_form, hsub]; ring)
    · apply hp_ne
      exact sq_eq_zero_iff.mp (by rw [hp_form, hadd]; ring)
  have hr₀_eq : u * v = (ξ : ℚ) ^ 2 := by
    dsimp only [u, v]; field_simp [hζ_ne]
  have hw₀_eq : u * v * (u ^ 2 - 1) * (v ^ 2 - 1) =
      (4 * (ξ : ℚ) ^ 2 * (p : ℚ) * (q : ℚ) / (a : ℚ)) ^ 2 := by
    dsimp only [u, v]
    linear_combination hquartic
  obtain ⟨N, x, y₁, z, y₂, r, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_ne, hr_sq, hbranch⟩ :=
    exists_congruentCurve_pair_of_mul_sub_sq hu_ne hv_ne huv_ne hu2 hv2 hr₀_eq hw₀_eq
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have h4Nr : 4 * (N : ℚ) * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr_ne
  set k : ℚ := (a : ℚ) / (4 * (N : ℚ) * r)
  have hk_ne : k ≠ 0 := div_ne_zero ha_ne h4Nr
  have ha_out : (a : ℚ) = k * (4 * (N : ℚ) * r) := by
    dsimp only [k]; field_simp [h4Nr]
  have hxz_rel : (x + (N : ℚ)) * (z + (N : ℚ)) / (4 * (N : ℚ) * r) =
      ((ξ : ℚ) + (ζ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ)) ∧
      (x - (N : ℚ)) * (z - (N : ℚ)) / (4 * (N : ℚ) * r) =
      ((ζ : ℚ) - (ξ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ)) := by
    have hr_eq_N : r = (N : ℚ) * (r / (N : ℚ)) := (mul_div_cancel₀ r hNq).symm
    have hdiv_x : x = (N : ℚ) * (r / (N : ℚ)) / (z / r) := by
      field_simp [hNq, hr_ne, hz_pt.x_ne_zero]
      exact hr_sq.symm
    have hdiv_z : z = (N : ℚ) * (r / (N : ℚ)) * (z / r) := by
      field_simp [hNq, hr_ne]
    rcases hbranch with ⟨hrN, hzr⟩ | ⟨hrN, hzr⟩
    · rw [hdiv_x, hdiv_z, hrN, hzr, hr_eq_N, hrN]
      dsimp only [v]
      refine ⟨?_, ?_⟩ <;> · field_simp [hNq, hr_ne, hξ_ne, hζ_ne]; ring
    · rw [hdiv_x, hdiv_z, hrN, hzr, hr_eq_N, hrN]
      dsimp only [v]
      refine ⟨by field_simp [hNq, hr_ne, hξ_ne, hζ_ne]; ring,
        by field_simp [hNq, hr_ne, hξ_ne, hζ_ne]⟩
  refine ⟨N, x, y₁, z, y₂, r, k, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_ne, hr_sq, hk_ne,
    ha_out, ?_, ?_⟩
  · rw [hp_form]
    dsimp only [k]
    calc (a : ℚ) * ((ξ : ℚ) + (ζ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ))
        = (a : ℚ) * (((ξ : ℚ) + (ζ : ℚ)) * (1 + (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ))) := by
            ring
      _ = (a : ℚ) * ((x + (N : ℚ)) * (z + (N : ℚ)) / (4 * (N : ℚ) * r)) := by rw [← hxz_rel.1]
      _ = (a : ℚ) / (4 * (N : ℚ) * r) * ((x + (N : ℚ)) * (z + (N : ℚ))) := by ring
  · rw [hq_form]
    dsimp only [k]
    calc (a : ℚ) * ((ζ : ℚ) - (ξ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ))
        = (a : ℚ) * (((ζ : ℚ) - (ξ : ℚ)) * (1 - (ξ : ℚ) * (ζ : ℚ)) / (4 * (ξ : ℚ) * (ζ : ℚ))) := by
            ring
      _ = (a : ℚ) * ((x - (N : ℚ)) * (z - (N : ℚ)) / (4 * (N : ℚ) * r)) := by rw [← hxz_rel.2]
      _ = (a : ℚ) / (4 * (N : ℚ) * r) * ((x - (N : ℚ)) * (z - (N : ℚ))) := by ring

/-- Non-integer $k$ witness for Theorem 1: Section 2 Numerical Example 1
$(a, p, q) = (4653, 74, 23)$ satisfies `IsCommonLegHypSqDiffSol 4653 74 23` with
$(74^2 - 23^2)^2 \neq 4653^2$, yet no integer $k \in \mathbb{Z}$ and $N \in \mathbb{N}$ can
satisfy Theorem 1's equations (as elimination forces $4 k N^2 \in \{2209, 9801\}$, impossible
in $\mathbb{Z}$). -/
theorem not_int_k_commonLegHypSqDiff_4653_74_23 :
    IsCommonLegHypSqDiffSol 4653 74 23 ∧
      ((74 : ℤ) ^ 2 - 23 ^ 2) ^ 2 ≠ 4653 ^ 2 ∧
      ¬ ∃ (N : ℕ) (x z r : ℚ) (k : ℤ),
          r ^ 2 = x * z ∧
          (4653 : ℚ) = (k : ℚ) * (4 * (N : ℚ) * r) ∧
          ((74 : ℤ) : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
          ((23 : ℤ) : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z - (N : ℚ))) := by
  refine ⟨?_, by decide, ?_⟩
  · rw [isCommonLegHypSqDiffSol_iff]
    exact ⟨by decide, by decide, ⟨3796, by decide⟩, ⟨1680, by decide⟩⟩
  · rintro ⟨N, x, z, r, k, hr_sq, ha_eq, hp_eq, hq_eq⟩
    push_cast at hp_eq hq_eq
    have hsum : (k : ℚ) * (x * z + (N : ℚ) ^ 2) = 3002.5 := by
      have : (74 : ℚ) ^ 2 + (23 : ℚ) ^ 2 = 6005 := by norm_num
      linear_combination (this - hp_eq - hq_eq) / 2
    have hprod_rel : ((k : ℚ) * (x * z + (N : ℚ) ^ 2)) ^ 2 -
        ((4653 : ℚ) / 2) ^ 2 = ((k : ℚ) * (x * z - (N : ℚ) ^ 2)) ^ 2 := by
      rw [ha_eq]
      calc ((k : ℚ) * (x * z + (N : ℚ) ^ 2)) ^ 2 - ((k : ℚ) * (4 * (N : ℚ) * r) / 2) ^ 2
          = (k : ℚ) ^ 2 * ((x * z + (N : ℚ) ^ 2) ^ 2 - 4 * (N : ℚ) ^ 2 * r ^ 2) := by ring
        _ = (k : ℚ) ^ 2 * ((x * z + (N : ℚ) ^ 2) ^ 2 - 4 * (N : ℚ) ^ 2 * (x * z)) := by rw [hr_sq]
        _ = ((k : ℚ) * (x * z - (N : ℚ) ^ 2)) ^ 2 := by ring
    have hdiff_sq : ((k : ℚ) * (x * z - (N : ℚ) ^ 2)) ^ 2 = (1898 : ℚ) ^ 2 := by
      rw [hsum] at hprod_rel
      linear_combination -hprod_rel
    have hdiff_cases : (k : ℚ) * (x * z - (N : ℚ) ^ 2) = 1898 ∨
        (k : ℚ) * (x * z - (N : ℚ) ^ 2) = -1898 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq
    rcases hdiff_cases with hpos | hneg
    · have hkN_q : 4 * ((k : ℚ) * (N : ℚ) ^ 2) = 2209 := by
        linear_combination 2 * hsum - 2 * hpos
      have hkN_z : 4 * (k * (N : ℤ) ^ 2) = 2209 := by exact_mod_cast hkN_q
      omega
    · have hkN_q : 4 * ((k : ℚ) * (N : ℚ) ^ 2) = 9801 := by
        linear_combination 2 * hsum - 2 * hneg
      have hkN_z : 4 * (k * (N : ℤ) ^ 2) = 9801 := by exact_mod_cast hkN_q
      omega

/-! ### 4. Section 2 Numerical Examples 1 and 2 -/

/-- Section 2 Numerical Example 1 (`arXiv:1504.04584v1`, lines 264–271):
for $N = 6$, the nontrivial rational points $(18, 72)$ and $(19602 / 47^2, 2021976 / 47^3)$ on
$C_6$ with $r = 594 / 47$ and $k = 2209 / 144$ yield $(a, p, q) = (4653, 74, 23)$ and the
identities $(74^2 + 23^2)^2 - 4653^2 = 3796^2$ and $(74^2 - 23^2)^2 - 4653^2 = 1680^2$. -/
theorem commonLegHypSqDiff_example_six :
    let N : ℕ := 6
    let x : ℚ := 18
    let y₁ : ℚ := 72
    let z : ℚ := 19602 / 47 ^ 2
    let y₂ : ℚ := 2021976 / 47 ^ 3
    let r : ℚ := 594 / 47
    let k : ℚ := 2209 / 144
    IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ^ 2 = x * z ∧
      (4653 : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (74 : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (23 : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
      IsCommonLegHypSqDiffSol 4653 74 23 ∧
      ((74 : ℤ) ^ 2 + 23 ^ 2) ^ 2 - 4653 ^ 2 = 3796 ^ 2 ∧
      ((74 : ℤ) ^ 2 - 23 ^ 2) ^ 2 - 4653 ^ 2 = 1680 ^ 2 := by
  dsimp only
  have hx_pt : IsNontrivialCongruentPoint 6 18 72 := by
    simp only [isNontrivialCongruentPoint_iff]; norm_num
  have hz_pt : IsNontrivialCongruentPoint 6 (19602 / 47 ^ 2) (2021976 / 47 ^ 3) := by
    simp only [isNontrivialCongruentPoint_iff]; norm_num
  have hxz : (18 : ℚ) ≠ 19602 / 47 ^ 2 := by norm_num
  have hr : (594 / 47 : ℚ) ≠ 0 := by norm_num
  have hk : (2209 / 144 : ℚ) ≠ 0 := by norm_num
  have hr_sq : (594 / 47 : ℚ) ^ 2 = 18 * (19602 / 47 ^ 2) := by norm_num
  have ha_eq : ((4653 : ℤ) : ℚ) = (2209 / 144) * (4 * (6 : ℕ) * (594 / 47)) := by
    push_cast; norm_num
  have hp_eq : ((74 : ℤ) : ℚ) ^ 2 =
      (2209 / 144) * ((18 + (6 : ℕ)) * (19602 / 47 ^ 2 + (6 : ℕ))) := by
    push_cast; norm_num
  have hq_eq : ((23 : ℤ) : ℚ) ^ 2 =
      (2209 / 144) * ((18 - (6 : ℕ)) * (19602 / 47 ^ 2 - (6 : ℕ))) := by
    push_cast; norm_num
  refine ⟨hx_pt, hz_pt, hxz, hr_sq, by norm_num, by norm_num, by norm_num,
    (commonLegHypSqDiff_of_congruentPair (by decide : 0 < 6) hx_pt hz_pt
      hxz hr hr_sq hk ha_eq hp_eq hq_eq).1,
    by decide, by decide⟩

/-- Section 2 Numerical Example 2 (`arXiv:1504.04584v1`, lines 274–281):
for $N = 34$, the nontrivial rational points $(162, 2016)$ and $(2178 / 7^2, 65472 / 7^3)$ on
$C_{34}$ with $r = 594 / 7$ and $k = 49 / 16$ yield $(a, p, q) = (35343, 217, 64)$ and the
identities $(217^2 + 64^2)^2 - 35343^2 = 37024^2$ and $(217^2 - 64^2)^2 - 35343^2 = 24480^2$. -/
theorem commonLegHypSqDiff_example_thirtyFour :
    let N : ℕ := 34
    let x : ℚ := 162
    let y₁ : ℚ := 2016
    let z : ℚ := 2178 / 7 ^ 2
    let y₂ : ℚ := 65472 / 7 ^ 3
    let r : ℚ := 594 / 7
    let k : ℚ := 49 / 16
    IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ^ 2 = x * z ∧
      (35343 : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (217 : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (64 : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
      IsCommonLegHypSqDiffSol 35343 217 64 ∧
      ((217 : ℤ) ^ 2 + 64 ^ 2) ^ 2 - 35343 ^ 2 = 37024 ^ 2 ∧
      ((217 : ℤ) ^ 2 - 64 ^ 2) ^ 2 - 35343 ^ 2 = 24480 ^ 2 := by
  dsimp only
  have hx_pt : IsNontrivialCongruentPoint 34 162 2016 := by
    simp only [isNontrivialCongruentPoint_iff]; norm_num
  have hz_pt : IsNontrivialCongruentPoint 34 (2178 / 7 ^ 2) (65472 / 7 ^ 3) := by
    simp only [isNontrivialCongruentPoint_iff]; norm_num
  have hxz : (162 : ℚ) ≠ 2178 / 7 ^ 2 := by norm_num
  have hr : (594 / 7 : ℚ) ≠ 0 := by norm_num
  have hk : (49 / 16 : ℚ) ≠ 0 := by norm_num
  have hr_sq : (594 / 7 : ℚ) ^ 2 = 162 * (2178 / 7 ^ 2) := by norm_num
  have ha_eq : ((35343 : ℤ) : ℚ) = (49 / 16) * (4 * (34 : ℕ) * (594 / 7)) := by
    push_cast; norm_num
  have hp_eq : ((217 : ℤ) : ℚ) ^ 2 =
      (49 / 16) * ((162 + (34 : ℕ)) * (2178 / 7 ^ 2 + (34 : ℕ))) := by
    push_cast; norm_num
  have hq_eq : ((64 : ℤ) : ℚ) ^ 2 =
      (49 / 16) * ((162 - (34 : ℕ)) * (2178 / 7 ^ 2 - (34 : ℕ))) := by
    push_cast; norm_num
  refine ⟨hx_pt, hz_pt, hxz, hr_sq, by norm_num, by norm_num, by norm_num,
    (commonLegHypSqDiff_of_congruentPair (by decide : 0 < 34) hx_pt hz_pt
      hxz hr hr_sq hk ha_eq hp_eq hq_eq).1,
    by decide, by decide⟩

end Papers.arxiv_1504_04584

end
