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
# Common Hypotenuses (Siblings), Legs $p^2 \pm q^2$

Formalization of Section 3 of Mamuka Meskhishvili, "Diophantine Equations and Congruent Number
Equation Solutions" (`arXiv:1504.04584v1`, lines 287–428):

1. **System Eq. (8) and non-degeneracy**:
   - `IsCommonHypLegSqDiffSol c p q` captures integer solutions ($c p q \neq 0$, $p^2 \neq q^2$)
     of the Diophantine system
     $$c^2 - (p^2 + q^2)^2 = \square, \qquad c^2 - (p^2 - q^2)^2 = \square.$$
   - `IsCommonHypLegSqDiffSol.second_leg_sq_pos` proves that $c^2 - (p^2 - q^2)^2 > 0$ holds
     automatically ($b_2 \neq 0$), whereas `commonHypLegSqDiff_degenerate_euclid_family` shows that
     every Euclid triple $c = \pm(p^2 + q^2)$ ($p q \neq 0$, $p^2 \neq q^2$) satisfies
     `IsCommonHypLegSqDiffSol c p q` with degenerate first leg $b_1 = 0$ (where
     $c^2 - (p^2 - q^2)^2 = (2 p q)^2$). Thus non-degenerate Pythagorean sibling pairs
     ($a_1 b_1 c_1 a_2 b_2 c_2 \neq 0$, line 307) additionally satisfy $c^2 \neq (p^2 + q^2)^2$,
     yielding `IsCommonHypLegSqDiffSol.exists_pos_legs`.
2. **Unit circle parametrization (Eqs. (9)–(10))**:
   - `exists_unitCircle_params` constructs from $c^2 - (p^2 + q^2)^2 = b_1^2$ and
     $c^2 - (p^2 - q^2)^2 = b_2^2$ over $\mathbb{Q}$ ($c b_1 b_2 \neq 0$, $p^2 \neq q^2$) rational
     units $\xi, \zeta \in \mathbb{Q}^\times$ ($\xi^2 \neq 1$, $\zeta^2 \neq 1$) satisfying
     $$\frac{p^2 + q^2}{c} = \frac{2 \xi}{1 + \xi^2}, \qquad
       \frac{p^2 - q^2}{c} = \frac{2 \zeta}{1 + \zeta^2}.$$
     (Line 318 of `main.tex` prints denominator $a$ instead of $c$ in the second fraction of
     Eq. (9).)
   - `sq_formulas_of_unitCircle_params` derives Eq. (10):
     $$p^2 = \frac{c (\xi + \zeta)(1 + \xi \zeta)}{(1 + \xi^2)(1 + \zeta^2)}, \qquad
       q^2 = \frac{c (\xi - \zeta)(1 - \xi \zeta)}{(1 + \xi^2)(1 + \zeta^2)},$$
     and $(\xi^2 - \zeta^2)(1 - (\xi \zeta)^2) = ((1 + \xi^2)(1 + \zeta^2) p q / c)^2$.
   - `sq_formulas_of_congruent_substitution` verifies the intermediate substitution of
     $\xi = z / r$, $\zeta = r / N$ ($r^2 = x z$, i.e. Eq. (11) with $\xi \leftrightarrow \zeta$
     swapped) into Eq. (10) (lines 358–360).
3. **Theorem 2 and Pythagorean side formulas (Eqs. (11)–(12))**:
   - `commonHypLegSqDiff_of_congruentPair` proves sufficiency over $k \in \mathbb{Q}^\times$
     (establishing both `IsCommonHypLegSqDiffSol c p q` and $c^2 \neq (p^2 + q^2)^2$) together with
     the exact Pythagorean side identities Eq. (12) for $(a_1, b_1, c_1)$ and
     $(a_2, b_2, c_2)$, accompanied by the integer-$k$ corollary
     `commonHypLegSqDiff_of_congruentPair_int`.
   - `exists_congruentPair_of_commonHypLegSqDiff` proves necessity via Eqs. (9)–(10) and
     `exists_congruentCurve_pair_of_mul_sub_sq`: every non-degenerate solution
     (`IsCommonHypLegSqDiffSol c p q` with $c^2 \neq (p^2 + q^2)^2$) arises from a square-free
     congruent number $N > 0$, two distinct nontrivial rational points $(x, y_1), (z, y_2)$ on
     $C_N$ ($x + z \neq 0$, $x z + N^2 > 0$), $r \in \mathbb{Q}^\times$ ($r^2 = x z$), and
     $k \in \mathbb{Q}^\times$.
4. **Numerical Examples 1 and 2**:
   - `commonHypLegSqDiff_example_six` verifies Example 1 ($N = 6$, $x = 18$, $z = 19602 / 47^2$,
     $k = 10779215329 / 46656$, $(c, p, q) = (15358381995, 114774, 35673)$) and proves that no
     integer $k \in \mathbb{Z}$ yields $(c, p, q)$ from this pair (`not_int_scale_example_six`).
   - `commonHypLegSqDiff_example_thirtyFour` verifies Example 2 ($N = 34$, $x = 162$,
     $z = 2178 / 7^2$, $k = 117649 / 5184$, $(c, p, q) = (3322469535, 50127, 14784)$).

## Main declarations

- `Papers.arxiv_1504_04584.IsCommonHypLegSqDiffSol`,
  `Papers.arxiv_1504_04584.IsCommonHypLegSqDiffSol.second_leg_sq_pos`,
  `Papers.arxiv_1504_04584.IsCommonHypLegSqDiffSol.exists_pos_legs`,
  `Papers.arxiv_1504_04584.commonHypLegSqDiff_degenerate_euclid_family`.
- `Papers.arxiv_1504_04584.exists_unitCircle_params`,
  `Papers.arxiv_1504_04584.sq_formulas_of_unitCircle_params`,
  `Papers.arxiv_1504_04584.sq_formulas_of_congruent_substitution`.
- `Papers.arxiv_1504_04584.commonHypLegSqDiff_of_congruentPair`,
  `Papers.arxiv_1504_04584.commonHypLegSqDiff_of_congruentPair_int`,
  `Papers.arxiv_1504_04584.exists_congruentPair_of_commonHypLegSqDiff`.
- `Papers.arxiv_1504_04584.commonHypLegSqDiff_example_six`,
  `Papers.arxiv_1504_04584.not_int_scale_example_six`,
  `Papers.arxiv_1504_04584.commonHypLegSqDiff_example_thirtyFour`.

## Source correspondence

`main.tex` (`arXiv:1504.04584v1`, Section 3, lines 287–428):

- Equation (8) and nontriviality (lines 290–310): `IsCommonHypLegSqDiffSol`,
  `IsCommonHypLegSqDiffSol.second_leg_sq_pos`, `IsCommonHypLegSqDiffSol.exists_pos_legs`,
  `commonHypLegSqDiff_degenerate_euclid_family`.
- Equations (9)–(10) and quartic square condition (lines 313–340):
  `exists_unitCircle_params`, `sq_formulas_of_unitCircle_params`.
- Equation (11) substitution, Theorem 2, and Eq. (12) (lines 343–399):
  `sq_formulas_of_congruent_substitution`, `commonHypLegSqDiff_of_congruentPair`,
  `commonHypLegSqDiff_of_congruentPair_int`, `exists_congruentPair_of_commonHypLegSqDiff`.
- Section 3 Numerical Examples 1 & 2 (lines 403–427): `commonHypLegSqDiff_example_six`,
  `not_int_scale_example_six`, `commonHypLegSqDiff_example_thirtyFour`.

## Formalization notes

1. On lines 307–308, the triangle non-degeneracy condition $a_1 b_1 c_1 a_2 b_2 c_2 \neq 0$ is
   restated in system variables as $c p q \neq 0, p \neq q$, omitting $p \neq -q$ (needed for
   $a_2 = p^2 - q^2 \neq 0$) and $c \neq \pm(p^2 + q^2)$ (needed for $b_1 \neq 0$, since
   $c = \pm(p^2 + q^2)$ gives $b_1 = 0$ and $b_2 = |2 p q|$; see
   `commonHypLegSqDiff_degenerate_euclid_family`).
2. In Eq. (9) (line 318), the second fraction is printed as
   $(p^2 - q^2)/a = 2\zeta/(1 + \zeta^2)$ with denominator $a$ instead of the common hypotenuse $c$
   (confirmed by Eq. (10) on lines 329–330).
3. In Eq. (11) (line 348), substituting $\xi = r / N$, $\zeta = z / r$ literally into Eq. (10)
   negates $q^2$; swapping $\xi \leftrightarrow \zeta$ yields the positive $q^2$ display on lines
   358–360 (`sq_formulas_of_congruent_substitution`).
4. In Theorem 2 (line 380), the scaling parameter $k$ is stated to be an integer rather than a
   nonzero rational number $k \in \mathbb{Q}^\times$ chosen so that $c, p, q \in \mathbb{Z}$
   (both Numerical Examples 1 and 2 on lines 408–425 require non-integer rational $k$, namely
   $k = 10779215329 / 46656$ and $k = 117649 / 5184$; see `not_int_scale_example_six`).
-/

public section

namespace Papers.arxiv_1504_04584

/-! ### 1. Diophantine System Eq. (8) and Non-Degeneracy -/

/-- Nontrivial integer solution to Diophantine system Eq. (8):
$c^2 - (p^2 + q^2)^2 = \square$ and $c^2 - (p^2 - q^2)^2 = \square$ with $c p q \neq 0$ and
$p^2 \neq q^2$. -/
@[expose] def IsCommonHypLegSqDiffSol (c p q : ℤ) : Prop :=
  c * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
    IsSquare (c ^ 2 - (p ^ 2 + q ^ 2) ^ 2) ∧ IsSquare (c ^ 2 - (p ^ 2 - q ^ 2) ^ 2)

/-- Defining formula for `IsCommonHypLegSqDiffSol`. -/
theorem isCommonHypLegSqDiffSol_def (c p q : ℤ) :
    IsCommonHypLegSqDiffSol c p q =
      (c * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
        IsSquare (c ^ 2 - (p ^ 2 + q ^ 2) ^ 2) ∧ IsSquare (c ^ 2 - (p ^ 2 - q ^ 2) ^ 2)) :=
  rfl

@[simp, grind =]
theorem isCommonHypLegSqDiffSol_iff {c p q : ℤ} :
    IsCommonHypLegSqDiffSol c p q ↔
      c * p * q ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧
        IsSquare (c ^ 2 - (p ^ 2 + q ^ 2) ^ 2) ∧ IsSquare (c ^ 2 - (p ^ 2 - q ^ 2) ^ 2) :=
  Iff.rfl

/-- For every solution `IsCommonHypLegSqDiffSol c p q`, the second square difference
$c^2 - (p^2 - q^2)^2$ is strictly positive ($b_2 \neq 0$). -/
theorem IsCommonHypLegSqDiffSol.second_leg_sq_pos {c p q : ℤ}
    (h : IsCommonHypLegSqDiffSol c p q) :
    0 < c ^ 2 - (p ^ 2 - q ^ 2) ^ 2 := by
  obtain ⟨hcpq, _, ⟨b₁, hb₁⟩, _⟩ := isCommonHypLegSqDiffSol_iff.mp h
  have hp : p ≠ 0 := fun hp0 ↦ hcpq (by simp [hp0])
  have hq : q ≠ 0 := fun hq0 ↦ hcpq (by simp [hq0])
  have h1 : 0 ≤ c ^ 2 - (p ^ 2 + q ^ 2) ^ 2 := by rw [hb₁]; exact mul_self_nonneg b₁
  have hdiff : (c ^ 2 - (p ^ 2 - q ^ 2) ^ 2) - (c ^ 2 - (p ^ 2 + q ^ 2) ^ 2) =
      4 * p ^ 2 * q ^ 2 := by ring
  have h4pq : 0 < 4 * p ^ 2 * q ^ 2 := by positivity
  linarith

/-- Degenerate Euclid family ($b_1 = 0$): for any integers $p, q$ with $p q \neq 0$ and
$p^2 \neq q^2$, setting $c = p^2 + q^2$ satisfies `IsCommonHypLegSqDiffSol c p q` with
$c^2 - (p^2 + q^2)^2 = 0^2$ and $c^2 - (p^2 - q^2)^2 = (2 p q)^2$, collapsing the first triangle
via $b_1 = 0$. -/
theorem commonHypLegSqDiff_degenerate_euclid_family {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : p ^ 2 ≠ q ^ 2) :
    IsCommonHypLegSqDiffSol (p ^ 2 + q ^ 2) p q ∧
      (p ^ 2 + q ^ 2) ^ 2 - (p ^ 2 + q ^ 2) ^ 2 = 0 := by
  have hc_pos : 0 < p ^ 2 + q ^ 2 := by positivity
  rw [isCommonHypLegSqDiffSol_iff]
  refine ⟨⟨mul_ne_zero (mul_ne_zero hc_pos.ne' hp) hq, hpq, ⟨0, by ring⟩, ⟨2 * p * q, by ring⟩⟩,
    sub_self _⟩

/-- Every solution `IsCommonHypLegSqDiffSol c p q` with $c^2 \neq (p^2 + q^2)^2$ yields strictly
positive distinct complementary legs $b_1, b_2 > 0$ satisfying $a_1 b_1 c a_2 b_2 c \neq 0$ (line
307). -/
theorem IsCommonHypLegSqDiffSol.exists_pos_legs {c p q : ℤ}
    (h : IsCommonHypLegSqDiffSol c p q) (hc_ne : c ^ 2 ≠ (p ^ 2 + q ^ 2) ^ 2) :
    ∃ b₁ b₂ : ℤ,
      0 < b₁ ∧ 0 < b₂ ∧ b₁ < b₂ ∧
      c ^ 2 - (p ^ 2 + q ^ 2) ^ 2 = b₁ ^ 2 ∧
      c ^ 2 - (p ^ 2 - q ^ 2) ^ 2 = b₂ ^ 2 ∧
      (p ^ 2 + q ^ 2) * b₁ * c * (p ^ 2 - q ^ 2) * b₂ * c ≠ 0 := by
  obtain ⟨hcpq, hpq, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := isCommonHypLegSqDiffSol_iff.mp h
  have hc0 : c ≠ 0 := fun hc ↦ hcpq (by simp [hc])
  have hp0 : p ≠ 0 := fun hp ↦ hcpq (by simp [hp])
  have hq0 : q ≠ 0 := fun hq ↦ hcpq (by simp [hq])
  have hu₁_ne : u₁ ≠ 0 := by
    rintro rfl
    exact hc_ne (sub_eq_zero.mp (by linear_combination hu₁))
  have hb₂_pos_sq := h.second_leg_sq_pos
  have hu₂_ne : u₂ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu₂
    exact hb₂_pos_sq.ne' hu₂
  refine ⟨|u₁|, |u₂|, abs_pos.mpr hu₁_ne, abs_pos.mpr hu₂_ne, ?_, ?_, ?_, ?_⟩
  · have hsq_lt : |u₁| ^ 2 < |u₂| ^ 2 := by
      rw [sq_abs, sq_abs, sq, sq, ← hu₁, ← hu₂]
      have h4pq : 0 < 4 * p ^ 2 * q ^ 2 := by positivity
      linarith
    nlinarith [abs_nonneg u₁, abs_nonneg u₂]
  · rw [sq_abs]; linear_combination hu₁
  · rw [sq_abs]; linear_combination hu₂
  · have ha₁_pos : 0 < p ^ 2 + q ^ 2 := by positivity
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero ha₁_pos.ne' (abs_pos.mpr hu₁_ne).ne') hc0)
          (sub_ne_zero.mpr hpq))
        (abs_pos.mpr hu₂_ne).ne')
      hc0

/-! ### 2. Unit Circle Parametrization (Eqs. (9) and (10)) -/

/-- Unit circle parametrization (Eq. (9)): from $c^2 - (p^2 + q^2)^2 = b_1^2$ and
$c^2 - (p^2 - q^2)^2 = b_2^2$ over $\mathbb{Q}$ with $c b_1 b_2 \neq 0$ and $p^2 \neq q^2$
($p q \neq 0$), there exist units $\xi, \zeta \in \mathbb{Q}^\times$ with $\xi^2 \neq 1$ and
$\zeta^2 \neq 1$ satisfying
$$\frac{p^2 + q^2}{c} = \frac{2 \xi}{1 + \xi^2}, \qquad
  \frac{p^2 - q^2}{c} = \frac{2 \zeta}{1 + \zeta^2}.$$ -/
theorem exists_unitCircle_params {c p q b₁ b₂ : ℚ} (hcb : c * b₁ * b₂ ≠ 0)
    (hpq_ne : p * q ≠ 0) (hpq_sq : p ^ 2 ≠ q ^ 2)
    (hb₁ : c ^ 2 - (p ^ 2 + q ^ 2) ^ 2 = b₁ ^ 2)
    (hb₂ : c ^ 2 - (p ^ 2 - q ^ 2) ^ 2 = b₂ ^ 2) :
    ∃ ξ ζ : ℚˣ,
      (ξ : ℚ) ^ 2 ≠ 1 ∧ (ζ : ℚ) ^ 2 ≠ 1 ∧
      (p ^ 2 + q ^ 2) / c = 2 * (ξ : ℚ) / (1 + (ξ : ℚ) ^ 2) ∧
      (p ^ 2 - q ^ 2) / c = 2 * (ζ : ℚ) / (1 + (ζ : ℚ) ^ 2) := by
  have hc0 : c ≠ 0 := fun hc ↦ hcb (by simp [hc])
  have hb₁0 : b₁ ≠ 0 := fun hb ↦ hcb (by simp [hb])
  have hb₂0 : b₂ ≠ 0 := fun hb ↦ hcb (by simp [hb])
  have hp0 : p ≠ 0 := (mul_ne_zero_iff.mp hpq_ne).1
  have ha₁_pos : 0 < p ^ 2 + q ^ 2 := by positivity
  have ha₁_ne : p ^ 2 + q ^ 2 ≠ 0 := ha₁_pos.ne'
  have ha₂_ne : p ^ 2 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hpq_sq
  have hden₁ : c + b₁ ≠ 0 := by
    intro h0
    have hcb_eq : b₁ = -c := eq_neg_of_add_eq_zero_right h0
    rw [hcb_eq] at hb₁
    have ha0 : (p ^ 2 + q ^ 2) ^ 2 = 0 := by linear_combination -hb₁
    exact ha₁_ne (sq_eq_zero_iff.mp ha0)
  have hden₂ : c + b₂ ≠ 0 := by
    intro h0
    have hcb_eq : b₂ = -c := eq_neg_of_add_eq_zero_right h0
    rw [hcb_eq] at hb₂
    have ha0 : (p ^ 2 - q ^ 2) ^ 2 = 0 := by linear_combination -hb₂
    exact ha₂_ne (sq_eq_zero_iff.mp ha0)
  set ξ₀ : ℚ := (p ^ 2 + q ^ 2) / (c + b₁)
  set ζ₀ : ℚ := (p ^ 2 - q ^ 2) / (c + b₂)
  have hξ₀_ne : ξ₀ ≠ 0 := div_ne_zero ha₁_ne hden₁
  have hζ₀_ne : ζ₀ ≠ 0 := div_ne_zero ha₂_ne hden₂
  have h1ξ : 1 + ξ₀ ^ 2 = 2 * c / (c + b₁) := by
    dsimp only [ξ₀]
    field_simp [hden₁]
    linear_combination -hb₁
  have h1ζ : 1 + ζ₀ ^ 2 = 2 * c / (c + b₂) := by
    dsimp only [ζ₀]
    field_simp [hden₂]
    linear_combination -hb₂
  have hξ2_ne : ξ₀ ^ 2 ≠ 1 := by
    intro h1
    rw [h1] at h1ξ
    have hcb_zero : b₁ = 0 := by
      field_simp [hden₁] at h1ξ
      linear_combination h1ξ / 2
    exact hb₁0 hcb_zero
  have hζ2_ne : ζ₀ ^ 2 ≠ 1 := by
    intro h1
    rw [h1] at h1ζ
    have hcb_zero : b₂ = 0 := by
      field_simp [hden₂] at h1ζ
      linear_combination h1ζ / 2
    exact hb₂0 hcb_zero
  refine ⟨Units.mk0 ξ₀ hξ₀_ne, Units.mk0 ζ₀ hζ₀_ne, hξ2_ne, hζ2_ne, ?_, ?_⟩
  · change (p ^ 2 + q ^ 2) / c = 2 * ξ₀ / (1 + ξ₀ ^ 2)
    rw [h1ξ]
    dsimp only [ξ₀]
    field_simp [hc0, hden₁]
  · change (p ^ 2 - q ^ 2) / c = 2 * ζ₀ / (1 + ζ₀ ^ 2)
    rw [h1ζ]
    dsimp only [ζ₀]
    field_simp [hc0, hden₂]

/-- Equation (10) and quartic square relation: from Eq. (9) over $\mathbb{Q}$
($c \neq 0$), we have
$$p^2 = \frac{c (\xi + \zeta)(1 + \xi \zeta)}{(1 + \xi^2)(1 + \zeta^2)}, \qquad
  q^2 = \frac{c (\xi - \zeta)(1 - \xi \zeta)}{(1 + \xi^2)(1 + \zeta^2)},$$
and $(\xi^2 - \zeta^2)(1 - (\xi \zeta)^2) = ((1 + \xi^2)(1 + \zeta^2) p q / c)^2$. -/
theorem sq_formulas_of_unitCircle_params {c p q ξ ζ : ℚ} (hc : c ≠ 0)
    (h1 : (p ^ 2 + q ^ 2) / c = 2 * ξ / (1 + ξ ^ 2))
    (h2 : (p ^ 2 - q ^ 2) / c = 2 * ζ / (1 + ζ ^ 2)) :
    p ^ 2 = c * (ξ + ζ) * (1 + ξ * ζ) / ((1 + ξ ^ 2) * (1 + ζ ^ 2)) ∧
      q ^ 2 = c * (ξ - ζ) * (1 - ξ * ζ) / ((1 + ξ ^ 2) * (1 + ζ ^ 2)) ∧
      (ξ ^ 2 - ζ ^ 2) * (1 - (ξ * ζ) ^ 2) =
        ((1 + ξ ^ 2) * (1 + ζ ^ 2) * p * q / c) ^ 2 := by
  have hdξ : 1 + ξ ^ 2 ≠ 0 := by positivity
  have hdζ : 1 + ζ ^ 2 ≠ 0 := by positivity
  have hsum : p ^ 2 + q ^ 2 = 2 * c * ξ / (1 + ξ ^ 2) := by
    field_simp [hc, hdξ] at h1 ⊢
    linear_combination h1
  have hdiff : p ^ 2 - q ^ 2 = 2 * c * ζ / (1 + ζ ^ 2) := by
    field_simp [hc, hdζ] at h2 ⊢
    linear_combination h2
  have hp_eq : p ^ 2 = c * (ξ + ζ) * (1 + ξ * ζ) / ((1 + ξ ^ 2) * (1 + ζ ^ 2)) := by
    have h2p : 2 * p ^ 2 = 2 * c * ξ / (1 + ξ ^ 2) + 2 * c * ζ / (1 + ζ ^ 2) := by
      linear_combination hsum + hdiff
    field_simp [hdξ, hdζ] at h2p ⊢
    linear_combination h2p
  have hq_eq : q ^ 2 = c * (ξ - ζ) * (1 - ξ * ζ) / ((1 + ξ ^ 2) * (1 + ζ ^ 2)) := by
    have h2q : 2 * q ^ 2 = 2 * c * ξ / (1 + ξ ^ 2) - 2 * c * ζ / (1 + ζ ^ 2) := by
      linear_combination hsum - hdiff
    field_simp [hdξ, hdζ] at h2q ⊢
    linear_combination h2q
  refine ⟨hp_eq, hq_eq, ?_⟩
  have hprod : p ^ 2 * q ^ 2 =
      c ^ 2 * ((ξ ^ 2 - ζ ^ 2) * (1 - (ξ * ζ) ^ 2)) / ((1 + ξ ^ 2) ^ 2 * (1 + ζ ^ 2) ^ 2) := by
    rw [hp_eq, hq_eq]
    field_simp [hdξ, hdζ]
    ring
  field_simp [hc]
  have hclear : p ^ 2 * q ^ 2 * ((1 + ξ ^ 2) ^ 2 * (1 + ζ ^ 2) ^ 2) =
      c ^ 2 * ((ξ ^ 2 - ζ ^ 2) * (1 - (ξ * ζ) ^ 2)) := by
    field_simp [hdξ, hdζ] at hprod
    linear_combination hprod
  linear_combination -hclear

/-- Substitution of $\xi = z / r$ and $\zeta = r / N$ ($r^2 = x z$, equivalent to Eq. (11)
after swapping $\xi \leftrightarrow \zeta$) into Eq. (10) yields the intermediate formulas on
lines 358–360:
$$p^2 = \frac{c r (x + N)(z + N)}{(x + z)(x z + N^2)}, \qquad
  q^2 = \frac{c r (x - N)(z - N)}{(x + z)(x z + N^2)}.$$ -/
theorem sq_formulas_of_congruent_substitution {N : ℕ} (hN : 0 < N) {c p q x z r : ℚ}
    (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) (hxz_sum : x + z ≠ 0)
    (hp_xi : p ^ 2 = c * (z / r + r / (N : ℚ)) * (1 + (z / r) * (r / (N : ℚ))) /
      ((1 + (z / r) ^ 2) * (1 + (r / (N : ℚ)) ^ 2)))
    (hq_xi : q ^ 2 = c * (z / r - r / (N : ℚ)) * (1 - (z / r) * (r / (N : ℚ))) /
      ((1 + (z / r) ^ 2) * (1 + (r / (N : ℚ)) ^ 2))) :
    p ^ 2 = c * r * (x + (N : ℚ)) * (z + (N : ℚ)) / ((x + z) * (x * z + (N : ℚ) ^ 2)) ∧
      q ^ 2 = c * r * (x - (N : ℚ)) * (z - (N : ℚ)) / ((x + z) * (x * z + (N : ℚ) ^ 2)) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNq_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hxz_pos : 0 < x * z := by rw [← hr_sq]; positivity
  have hz_ne : z ≠ 0 := fun hz0 ↦ by simp [hz0] at hxz_pos
  have hxzN_pos : 0 < x * z + (N : ℚ) ^ 2 := by positivity
  have hxzN_ne : x * z + (N : ℚ) ^ 2 ≠ 0 := hxzN_pos.ne'
  have h1 : 1 + (r / (N : ℚ)) ^ 2 = (x * z + (N : ℚ) ^ 2) / (N : ℚ) ^ 2 := by
    field_simp [hNq]; rw [hr_sq]; ring
  have h2 : 1 + (z / r) ^ 2 = z * (x + z) / r ^ 2 := by
    field_simp [hr]; rw [hr_sq]; ring
  have h3p : z / r + r / (N : ℚ) = z * (x + (N : ℚ)) / ((N : ℚ) * r) := by
    field_simp [hNq, hr]; rw [hr_sq]; ring
  have h3q : z / r - r / (N : ℚ) = -(z * (x - (N : ℚ))) / ((N : ℚ) * r) := by
    field_simp [hNq, hr]; rw [hr_sq]; ring
  have h4p : 1 + (z / r) * (r / (N : ℚ)) = (z + (N : ℚ)) / (N : ℚ) := by
    field_simp [hNq, hr]; ring
  have h4q : 1 - (z / r) * (r / (N : ℚ)) = -(z - (N : ℚ)) / (N : ℚ) := by
    field_simp [hNq, hr]; ring
  refine ⟨?_, ?_⟩
  · rw [hp_xi, h2, h1, h3p, h4p]
    field_simp [hNq, hr, hz_ne, hxz_sum, hxzN_ne]
  · rw [hq_xi, h2, h1, h3q, h4q]
    field_simp [hNq, hr, hz_ne, hxz_sum, hxzN_ne]

/-! ### 3. Theorem 2 and Pythagorean Side Identities (Eq. (12)) -/

/-- Theorem 2 (sufficiency) and Pythagorean side formulas Eq. (12): given $N > 0$, distinct
nontrivial rational points $(x, y_1), (z, y_2)$ on $C_N$, $r \in \mathbb{Q}^\times$ with
$r^2 = x z$, $k \in \mathbb{Q}^\times$, and integers $c, p, q$ satisfying Theorem 2's formulas,
$(c, p, q)$ is a non-degenerate solution (`IsCommonHypLegSqDiffSol c p q` with
$c^2 \neq (p^2 + q^2)^2$) and the explicit rational expressions Eq. (12) satisfy the two
Pythagorean equations $a_1^2 + b_1^2 = c_1^2$ and $a_2^2 + b_2^2 = c_2^2$. -/
theorem commonHypLegSqDiff_of_congruentPair {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r k : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) (hk : k ≠ 0)
    {c p q : ℤ}
    (hc_eq : (c : ℚ) = k * (r * (x + z) * (x * z + (N : ℚ) ^ 2)))
    (hp_eq : (p : ℚ) ^ 2 = k * (x * z * (x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = k * (x * z * (x - (N : ℚ)) * (z - (N : ℚ)))) :
    IsCommonHypLegSqDiffSol c p q ∧
      c ^ 2 ≠ (p ^ 2 + q ^ 2) ^ 2 ∧
      (let a₁ : ℚ := (p ^ 2 + q ^ 2 : ℤ)
       let b₁ : ℚ := k * (r * (x - z) * (x * z + (N : ℚ) ^ 2))
       let c₁ : ℚ := k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))
       let a₂ : ℚ := (p ^ 2 - q ^ 2 : ℤ)
       let b₂ : ℚ := k * (r * (x + z) * (x * z - (N : ℚ) ^ 2))
       let c₂ : ℚ := k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))
       a₁ = k * (2 * x * z * (x * z + (N : ℚ) ^ 2)) ∧
         c₁ = (c : ℚ) ∧ b₁ ≠ 0 ∧ a₁ ^ 2 + b₁ ^ 2 = c₁ ^ 2 ∧
       a₂ = k * (2 * (N : ℚ) * x * z * (x + z)) ∧
         c₂ = (c : ℚ) ∧ b₂ ≠ 0 ∧ a₂ ^ 2 + b₂ ^ 2 = c₂ ^ 2) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNq_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hxz_pos : 0 < x * z := by rw [← hr_sq]; positivity
  have hxzN_pos : 0 < x * z + (N : ℚ) ^ 2 := by positivity
  have hxz_sum_ne : x + z ≠ 0 := hx.add_ne_zero hz
  have hxz_mul_ne : x * z ≠ (N : ℚ) ^ 2 := hx.mul_ne_sq hz
  have hx_add_ne : x + (N : ℚ) ≠ 0 :=
    fun h0 ↦ hx.x_ne_neg_natCast (eq_neg_of_add_eq_zero_left h0)
  have hz_add_ne : z + (N : ℚ) ≠ 0 :=
    fun h0 ↦ hz.x_ne_neg_natCast (eq_neg_of_add_eq_zero_left h0)
  have ha₁_eq : ((p ^ 2 + q ^ 2 : ℤ) : ℚ) = k * (2 * x * z * (x * z + (N : ℚ) ^ 2)) := by
    push_cast; rw [hp_eq, hq_eq]; ring
  have ha₂_eq : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) = k * (2 * (N : ℚ) * x * z * (x + z)) := by
    push_cast; rw [hp_eq, hq_eq]; ring
  set b₁_q : ℚ := k * (r * (x - z) * (x * z + (N : ℚ) ^ 2))
  set b₂_q : ℚ := k * (r * (x + z) * (x * z - (N : ℚ) ^ 2))
  have hb₁_ne : b₁_q ≠ 0 :=
    mul_ne_zero hk (mul_ne_zero (mul_ne_zero hr (sub_ne_zero.mpr hxz_ne)) hxzN_pos.ne')
  have hb₂_ne : b₂_q ≠ 0 :=
    mul_ne_zero hk (mul_ne_zero (mul_ne_zero hr hxz_sum_ne) (sub_ne_zero.mpr hxz_mul_ne))
  have hc_ne_q : (c : ℚ) ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero hr hxz_sum_ne) hxzN_pos.ne')
  have hp2_ne : (p : ℚ) ^ 2 ≠ 0 := by
    rw [hp_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero hxz_pos.ne' hx_add_ne) hz_add_ne)
  have hq2_ne : (q : ℚ) ^ 2 ≠ 0 := by
    rw [hq_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero hxz_pos.ne'
      (sub_ne_zero.mpr hx.x_ne_natCast)) (sub_ne_zero.mpr hz.x_ne_natCast))
  have hpyth₁ : ((p ^ 2 + q ^ 2 : ℤ) : ℚ) ^ 2 + b₁_q ^ 2 =
      (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by
    rw [ha₁_eq]
    dsimp only [b₁_q]
    calc (k * (2 * x * z * (x * z + (N : ℚ) ^ 2))) ^ 2 +
          (k * (r * (x - z) * (x * z + (N : ℚ) ^ 2))) ^ 2
        = k ^ 2 * (x * z + (N : ℚ) ^ 2) ^ 2 * (4 * (x * z) ^ 2 + r ^ 2 * (x - z) ^ 2) := by ring
      _ = k ^ 2 * (x * z + (N : ℚ) ^ 2) ^ 2 *
            (4 * (x * z) ^ 2 + (x * z) * (x - z) ^ 2) := by rw [hr_sq]
      _ = k ^ 2 * (x * z + (N : ℚ) ^ 2) ^ 2 * ((x * z) * (x + z) ^ 2) := by ring
      _ = k ^ 2 * (x * z + (N : ℚ) ^ 2) ^ 2 * (r ^ 2 * (x + z) ^ 2) := by rw [← hr_sq]
      _ = (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by ring
  have hpyth₂ : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ^ 2 + b₂_q ^ 2 =
      (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by
    rw [ha₂_eq]
    dsimp only [b₂_q]
    calc (k * (2 * (N : ℚ) * x * z * (x + z))) ^ 2 +
          (k * (r * (x + z) * (x * z - (N : ℚ) ^ 2))) ^ 2
        = k ^ 2 * (x + z) ^ 2 *
            (4 * (N : ℚ) ^ 2 * (x * z) ^ 2 + r ^ 2 * (x * z - (N : ℚ) ^ 2) ^ 2) := by ring
      _ = k ^ 2 * (x + z) ^ 2 *
            (4 * (N : ℚ) ^ 2 * (x * z) ^ 2 + (x * z) * (x * z - (N : ℚ) ^ 2) ^ 2) := by rw [hr_sq]
      _ = k ^ 2 * (x + z) ^ 2 * ((x * z) * (x * z + (N : ℚ) ^ 2) ^ 2) := by ring
      _ = k ^ 2 * (x + z) ^ 2 * (r ^ 2 * (x * z + (N : ℚ) ^ 2) ^ 2) := by rw [← hr_sq]
      _ = (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by ring
  have hsq₁ : IsSquare (c ^ 2 - (p ^ 2 + q ^ 2) ^ 2) :=
    Rat.isSquare_intCast_iff.mp ⟨b₁_q, by
      push_cast
      have hc2 : (c : ℚ) ^ 2 = (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by rw [hc_eq]
      have ha₁_cast : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) = ((p ^ 2 + q ^ 2 : ℤ) : ℚ) := by push_cast; rfl
      rw [ha₁_cast]
      linear_combination hc2 - hpyth₁⟩
  have hsq₂ : IsSquare (c ^ 2 - (p ^ 2 - q ^ 2) ^ 2) :=
    Rat.isSquare_intCast_iff.mp ⟨b₂_q, by
      push_cast
      have hc2 : (c : ℚ) ^ 2 = (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by rw [hc_eq]
      have ha₂_cast : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) = ((p ^ 2 - q ^ 2 : ℤ) : ℚ) := by push_cast; rfl
      rw [ha₂_cast]
      linear_combination hc2 - hpyth₂⟩
  have hpq_diff_ne : p ^ 2 ≠ q ^ 2 := by
    have ha₂_ne : ((p ^ 2 - q ^ 2 : ℤ) : ℚ) ≠ 0 := by
      rw [ha₂_eq]
      exact mul_ne_zero hk
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hNq) hx.x_ne_zero) hz.x_ne_zero)
          hxz_sum_ne)
    exact sub_ne_zero.mp (by exact_mod_cast ha₂_ne)
  have hc2_ne : c ^ 2 ≠ (p ^ 2 + q ^ 2) ^ 2 := by
    intro heq
    have hb₁_sq0 : b₁_q ^ 2 = 0 := by
      have hc2 : (c : ℚ) ^ 2 = (k * (r * (x + z) * (x * z + (N : ℚ) ^ 2))) ^ 2 := by rw [hc_eq]
      have heq_q : (c : ℚ) ^ 2 = ((p ^ 2 + q ^ 2 : ℤ) : ℚ) ^ 2 := by exact_mod_cast heq
      linear_combination hpyth₁ - hc2 + heq_q
    exact hb₁_ne (sq_eq_zero_iff.mp hb₁_sq0)
  have hcpq_ne : c * p * q ≠ 0 := by
    have hq_prod : (c : ℚ) * p * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc_ne_q (ne_of_apply_ne (· ^ 2) hp2_ne))
        (ne_of_apply_ne (· ^ 2) hq2_ne)
    exact_mod_cast hq_prod
  exact ⟨⟨hcpq_ne, hpq_diff_ne, hsq₁, hsq₂⟩, hc2_ne,
    ha₁_eq, hc_eq.symm, hb₁_ne, hpyth₁, ha₂_eq, hc_eq.symm, hb₂_ne, hpyth₂⟩

/-- Integer-$k$ specialization of Theorem 2 (`commonHypLegSqDiff_of_congruentPair`). -/
theorem commonHypLegSqDiff_of_congruentPair_int {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) {k : ℤ} (hk : k ≠ 0)
    {c p q : ℤ}
    (hc_eq : (c : ℚ) = (k : ℚ) * (r * (x + z) * (x * z + (N : ℚ) ^ 2)))
    (hp_eq : (p : ℚ) ^ 2 = (k : ℚ) * (x * z * (x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = (k : ℚ) * (x * z * (x - (N : ℚ)) * (z - (N : ℚ)))) :
    IsCommonHypLegSqDiffSol c p q ∧ c ^ 2 ≠ (p ^ 2 + q ^ 2) ^ 2 := by
  have h := commonHypLegSqDiff_of_congruentPair hN hx hz hxz_ne hr hr_sq
    (Int.cast_ne_zero.mpr hk) hc_eq hp_eq hq_eq
  exact ⟨h.1, h.2.1⟩

/-- Theorem 2 (necessity): every non-degenerate integer solution (`IsCommonHypLegSqDiffSol c p q`
with $c^2 \neq (p^2 + q^2)^2$) arises from a square-free congruent number $N > 0$, two distinct
nontrivial rational points $(x, y_1), (z, y_2)$ on $C_N$ (satisfying $x + z \neq 0$ and
$x z + N^2 > 0$), $r \in \mathbb{Q}^\times$ with $r^2 = x z$, and $k \in \mathbb{Q}^\times$ via
Theorem 2's formulas. -/
theorem exists_congruentPair_of_commonHypLegSqDiff {c p q : ℤ}
    (h : IsCommonHypLegSqDiffSol c p q) (hc_ne : c ^ 2 ≠ (p ^ 2 + q ^ 2) ^ 2) :
    ∃ (N : ℕ) (x y₁ z y₂ r k : ℚ),
      0 < N ∧ Squarefree N ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ x + z ≠ 0 ∧ 0 < x * z + (N : ℚ) ^ 2 ∧
      r ≠ 0 ∧ r ^ 2 = x * z ∧ k ≠ 0 ∧
      (c : ℚ) = k * (r * (x + z) * (x * z + (N : ℚ) ^ 2)) ∧
      (p : ℚ) ^ 2 = k * (x * z * (x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * (x * z * (x - (N : ℚ)) * (z - (N : ℚ))) := by
  obtain ⟨b₁, b₂, hb₁_pos, hb₂_pos, _, hb₁_sq, hb₂_sq, _⟩ := h.exists_pos_legs hc_ne
  obtain ⟨hcpq, hpq, _, _⟩ := isCommonHypLegSqDiffSol_iff.mp h
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun hc ↦ hcpq (by simp [hc]))
  have hp0 : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun hp ↦ hcpq (by simp [hp]))
  have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun hq ↦ hcpq (by simp [hq]))
  have hb₁0 : (b₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb₁_pos.ne'
  have hb₂0 : (b₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb₂_pos.ne'
  have hcb_q : (c : ℚ) * b₁ * b₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hb₁0) hb₂0
  have hpq_ne_q : (p : ℚ) * q ≠ 0 := mul_ne_zero hp0 hq0
  have hpq_sq_q : (p : ℚ) ^ 2 ≠ (q : ℚ) ^ 2 := by exact_mod_cast hpq
  have hb₁_q : (c : ℚ) ^ 2 - ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ^ 2 = (b₁ : ℚ) ^ 2 := by
    exact_mod_cast hb₁_sq
  have hb₂_q : (c : ℚ) ^ 2 - ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 = (b₂ : ℚ) ^ 2 := by
    exact_mod_cast hb₂_sq
  obtain ⟨ξu, ζu, hξ2, hζ2, h9_1, h9_2⟩ :=
    exists_unitCircle_params hcb_q hpq_ne_q hpq_sq_q hb₁_q hb₂_q
  set ξ : ℚ := (ξu : ℚ)
  set ζ : ℚ := (ζu : ℚ)
  have hξ0 : ξ ≠ 0 := ξu.ne_zero
  have hζ0 : ζ ≠ 0 := ζu.ne_zero
  obtain ⟨_, _, hquartic⟩ := sq_formulas_of_unitCircle_params hc0 h9_1 h9_2
  have hdξ : 1 + ξ ^ 2 ≠ 0 := by positivity
  have hdζ : 1 + ζ ^ 2 ≠ 0 := by positivity
  have hw_ne : (1 + ξ ^ 2) * (1 + ζ ^ 2) * (p : ℚ) * q / c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hdξ hdζ) hp0) hq0) hc0
  have hquartic_ne : (ξ ^ 2 - ζ ^ 2) * (1 - (ξ * ζ) ^ 2) ≠ 0 := by
    rw [hquartic]
    exact pow_ne_zero 2 hw_ne
  set u : ℚ := ζ / ξ
  set v : ℚ := ξ * ζ
  have hu_ne : u ≠ 0 := div_ne_zero hζ0 hξ0
  have hv_ne : v ≠ 0 := mul_ne_zero hξ0 hζ0
  have huv_ne : u ≠ v := by
    intro heq
    apply hξ2
    dsimp only [u, v] at heq
    field_simp [hξ0, hζ0] at heq
    exact heq.symm
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro hu1
    apply hquartic_ne
    have hdiff0 : ξ ^ 2 - ζ ^ 2 = 0 := by
      dsimp only [u] at hu1
      field_simp [hξ0] at hu1
      linear_combination -hu1
    rw [hdiff0, zero_mul]
  have hv2_ne : v ^ 2 ≠ 1 := by
    intro hv1
    apply hquartic_ne
    dsimp only [v] at hv1
    rw [hv1, sub_self, mul_zero]
  have hr₀_eq : u * v = ζ ^ 2 := by dsimp only [u, v]; field_simp [hξ0]
  have hw₀_eq : u * v * (u ^ 2 - 1) * (v ^ 2 - 1) =
      (ζ / ξ * ((1 + ξ ^ 2) * (1 + ζ ^ 2) * (p : ℚ) * q / c)) ^ 2 := by
    have hrel : u * v * (u ^ 2 - 1) * (v ^ 2 - 1) =
        (ζ / ξ) ^ 2 * ((ξ ^ 2 - ζ ^ 2) * (1 - (ξ * ζ) ^ 2)) := by
      dsimp only [u, v]
      field_simp [hξ0]
      ring
    rw [hrel, hquartic]
    ring
  obtain ⟨N, x, y₁, z, y₂, r_raw, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_raw_ne, hr_raw_sq,
    hbranch⟩ :=
    exists_congruentCurve_pair_of_mul_sub_sq hu_ne hv_ne huv_ne hu2_ne hv2_ne hr₀_eq hw₀_eq
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hxz_sum_ne : x + z ≠ 0 := hx_pt.add_ne_zero hz_pt
  have hxz_pos : 0 < x * z := by rw [← hr_raw_sq]; positivity
  have hxzN_pos : 0 < x * z + (N : ℚ) ^ 2 := by positivity
  have hxzN_ne : x * z + (N : ℚ) ^ 2 ≠ 0 := hxzN_pos.ne'
  have hinv_circle : ∀ {t : ℚ}, t ≠ 0 → 2 * t⁻¹ / (1 + (t⁻¹) ^ 2) = 2 * t / (1 + t ^ 2) := by
    intro t ht
    have hdt : 1 + t ^ 2 ≠ 0 := by positivity
    have hdt_inv : 1 + (t⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [ht, hdt, hdt_inv]
    ring
  have h_sub_circle :
      ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) / c =
        2 * (z / r_raw) / (1 + (z / r_raw) ^ 2) ∧
      ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / c =
        2 * (r_raw / (N : ℚ)) / (1 + (r_raw / (N : ℚ)) ^ 2) := by
    rcases hbranch with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hvb : v / ζ = ξ := by dsimp only [v]; field_simp [hζ0]
      rw [hb1, hb2, hvb]
      exact ⟨h9_1, h9_2⟩
    · have hvb : v / ζ = ξ := by dsimp only [v]; field_simp [hζ0]
      rw [hb1, hb2, hvb, hinv_circle hξ0, hinv_circle hζ0]
      exact ⟨h9_1, h9_2⟩
  obtain ⟨hp_sub_raw, hq_sub_raw, _⟩ :=
    sq_formulas_of_unitCircle_params hc0 h_sub_circle.1 h_sub_circle.2
  obtain ⟨hp_sub, hq_sub⟩ := sq_formulas_of_congruent_substitution hN_pos hr_raw_ne
    hr_raw_sq hxz_sum_ne hp_sub_raw hq_sub_raw
  set k : ℚ := (c : ℚ) / (r_raw * (x + z) * (x * z + (N : ℚ) ^ 2))
  have hden_k : r_raw * (x + z) * (x * z + (N : ℚ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr_raw_ne hxz_sum_ne) hxzN_ne
  have hk_ne : k ≠ 0 := div_ne_zero hc0 hden_k
  have hc_out : (c : ℚ) = k * (r_raw * (x + z) * (x * z + (N : ℚ) ^ 2)) := by
    dsimp only [k]; exact (div_mul_cancel₀ _ hden_k).symm
  refine ⟨N, x, y₁, z, y₂, r_raw, k, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hxz_sum_ne,
    hxzN_pos, hr_raw_ne, hr_raw_sq, hk_ne, hc_out, ?_, ?_⟩
  · rw [hp_sub]
    dsimp only [k]
    field_simp [hr_raw_ne, hxz_sum_ne, hxzN_ne]
    rw [hr_raw_sq]
    ring
  · rw [hq_sub]
    dsimp only [k]
    field_simp [hr_raw_ne, hxz_sum_ne, hxzN_ne]
    rw [hr_raw_sq]
    ring

/-- Section 3, Numerical Example 1 ($N = 6$, lines 408–415): from the nontrivial rational points
$(18, 72)$ and $(19602 / 47^2, 2021976 / 47^3)$ on $C_6$ with $r = 594 / 47$ and scaling factor
$k = 10779215329 / 46656 = 47^6 / 36^3$, Theorem 2 yields
$(c, p, q) = (15358381995, 114774, 35673)$ satisfying
$$15358381995^2 - (114774^2 + 35673^2)^2 = 5215702800^2,$$
$$15358381995^2 - (114774^2 - 35673^2)^2 = 9708645804^2.$$ -/
theorem commonHypLegSqDiff_example_six :
    let N : ℕ := 6
    let x : ℚ := 18
    let y₁ : ℚ := 72
    let z : ℚ := 19602 / 47 ^ 2
    let y₂ : ℚ := 2021976 / 47 ^ 3
    let r : ℚ := 594 / 47
    let k : ℚ := 10779215329 / 46656
    let c : ℤ := 15358381995
    let p : ℤ := 114774
    let q : ℤ := 35673
    IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ^ 2 = x * z ∧
      (c : ℚ) = k * (r * (x + z) * (x * z + (N : ℚ) ^ 2)) ∧
      (p : ℚ) ^ 2 = k * (x * z * (x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * (x * z * (x - (N : ℚ)) * (z - (N : ℚ))) ∧
      IsCommonHypLegSqDiffSol c p q ∧
      c ^ 2 - (p ^ 2 + q ^ 2) ^ 2 = 5215702800 ^ 2 ∧
      c ^ 2 - (p ^ 2 - q ^ 2) ^ 2 = 9708645804 ^ 2 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num⟩
  · rw [isNontrivialCongruentPoint_iff]; norm_num
  · rw [isNontrivialCongruentPoint_iff]; norm_num
  · rw [isCommonHypLegSqDiffSol_iff]
    exact ⟨by norm_num, by norm_num, ⟨5215702800, by norm_num⟩, ⟨9708645804, by norm_num⟩⟩

/-- Non-integer scaling witness for Example 1: the parameter $k = 10779215329 / 46656$ producing
$(c, p, q) = (15358381995, 114774, 35673)$ from $N = 6, x = 18, z = 19602 / 47^2$ is not an
integer. -/
theorem not_int_scale_example_six :
    ¬ ∃ k : ℤ, (15358381995 : ℚ) =
      (k : ℚ) * ((594 / 47) * (18 + 19602 / 47 ^ 2) * (18 * (19602 / 47 ^ 2) + 6 ^ 2)) := by
  rintro ⟨k, hk⟩
  have h1 : (10779215329 : ℚ) = (k : ℚ) * 46656 := by
    have hval : (594 / 47 : ℚ) * (18 + 19602 / 47 ^ 2) * (18 * (19602 / 47 ^ 2) + 6 ^ 2) =
        15358381995 * 46656 / 10779215329 := by norm_num
    rw [hval] at hk
    linear_combination (10779215329 / 15358381995) * hk
  have hz : (10779215329 : ℤ) = k * 46656 := by exact_mod_cast h1
  omega

/-- Section 3, Numerical Example 2 ($N = 34$, lines 418–425): from the nontrivial rational points
$(162, 2016)$ and $(2178 / 7^2, 65472 / 7^3)$ on $C_{34}$ with $r = 594 / 7$ and scaling factor
$k = 117649 / 5184 = 7^6 / 72^2$, Theorem 2 yields
$(c, p, q) = (3322469535, 50127, 14784)$ satisfying
$$3322469535^2 - (50127^2 + 14784^2)^2 = 1891797600^2,$$
$$3322469535^2 - (50127^2 - 14784^2)^2 = 2403264864^2.$$ -/
theorem commonHypLegSqDiff_example_thirtyFour :
    let N : ℕ := 34
    let x : ℚ := 162
    let y₁ : ℚ := 2016
    let z : ℚ := 2178 / 7 ^ 2
    let y₂ : ℚ := 65472 / 7 ^ 3
    let r : ℚ := 594 / 7
    let k : ℚ := 117649 / 5184
    let c : ℤ := 3322469535
    let p : ℤ := 50127
    let q : ℤ := 14784
    IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ^ 2 = x * z ∧
      (c : ℚ) = k * (r * (x + z) * (x * z + (N : ℚ) ^ 2)) ∧
      (p : ℚ) ^ 2 = k * (x * z * (x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * (x * z * (x - (N : ℚ)) * (z - (N : ℚ))) ∧
      IsCommonHypLegSqDiffSol c p q ∧
      c ^ 2 - (p ^ 2 + q ^ 2) ^ 2 = 1891797600 ^ 2 ∧
      c ^ 2 - (p ^ 2 - q ^ 2) ^ 2 = 2403264864 ^ 2 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num⟩
  · rw [isNontrivialCongruentPoint_iff]; norm_num
  · rw [isNontrivialCongruentPoint_iff]; norm_num
  · rw [isCommonHypLegSqDiffSol_iff]
    exact ⟨by norm_num, by norm_num, ⟨1891797600, by norm_num⟩, ⟨2403264864, by norm_num⟩⟩

end Papers.arxiv_1504_04584

end
