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
# Simultaneous Square Differences $(p^2 \pm q^2)^2 - a^2 = (r^2 \pm s^2)^2$ and Biquadratic Sums

Formalization of Section 5 of Mamuka Meskhishvili, "Diophantine Equations and Congruent Number
Equation Solutions" (`arXiv:1504.04584v1`, lines 570–840):

1. **System Eq. (17)**: `IsSimultaneousSqDiffSol a p q r s` captures nontrivial integer
   solutions ($a p q r s \neq 0$, $p^2 \neq q^2$, $r^2 \neq s^2$) of
   $$(p^2 + q^2)^2 - a^2 = (r^2 + s^2)^2, \qquad (p^2 - q^2)^2 - a^2 = (r^2 - s^2)^2,$$
   producing two Pythagorean right triangles $(a, r^2 + s^2, p^2 + q^2)$ and
   $(a, r^2 - s^2, p^2 - q^2)$ with common leg $a$, other legs $r^2 \pm s^2$, and hypotenuses
   $p^2 \pm q^2$.
2. **Intersection derivation (Eqs. (18)–(25))**:
   `simultaneous_intersection_uniqueness` proves that matching the triangle side formulas of the
   two subsystems forces $N_1 = N_2$, $x_1 = x_2$, $z_1 = z_2$, and $k_1 = k_2$.
3. **Theorem 4 (Eq. (26)) and Fibonacci pairs**:
   - `simultaneousSqDiff_of_congruentPair` proves that any pair of distinct nontrivial rational
     points on $C_N$ with $x z = r^2$ and $k \in \mathbb{Q}^\times$ yields a solution of
     Eq. (17) and verifies the triangle side formulas (with integer-$k$ corollary
     `simultaneousSqDiff_of_congruentPair_int`).
   - `exists_congruentPair_of_simultaneousSqDiff` proves the converse parametrization over
     $k \in \mathbb{Q}^\times$ via the unit hyperbola and
     `exists_congruentCurve_pair_of_mul_sub_sq`.
   - `exists_simultaneousSqDiff_of_fibonacciPair` proves that every pair of distinct Fibonacci
     solutions $(x, z)$ of $C_N$ produces an integer solution of Eq. (17).
   - Verified on Section 5 Numerical Examples 1 ($N = 5$, non-Fibonacci pair) and 2 ($N = 6$,
     Fibonacci pair).
4. **System Eq. (27) and Theorem 5 (Eq. (28))**:
   - `simultaneousSqDiff_iff_biquadratic_pm` and `simultaneousSqDiff_of_biquadratic_eq` prove
     equivalence with $p^4 + q^4 - a^2 = r^4 + s^4$ and $p q = \pm r s$.
   - `biquadratic_with_prod_eq_of_congruentPair` and
     `exists_congruentPair_of_biquadratic_with_prod_eq` establish Theorem 5 (repaired exponent
     $s^4$), while `biquadratic_literal_exponent_counterexample` exhibits
     $(p, q, r, s, a) = (8, 3, 1, 24, 60)$ satisfying $p q = r s$ and $p^4 + q^4 - a^2 = r^4 + s^2$
     but failing $r^4 + s^4$.
   - Formalizes Dickson's three non-$pq = rs$ biquadratic identities and Section 5's two numerical
     biquadratic examples.

## Main declarations

- `Papers.arxiv_1504_04584.IsSimultaneousSqDiffSol`,
  `Papers.arxiv_1504_04584.IsSimultaneousSqDiffSol.rightTriangles`.
- `Papers.arxiv_1504_04584.simultaneous_intersection_uniqueness`.
- `Papers.arxiv_1504_04584.simultaneousSqDiff_of_congruentPair`,
  `Papers.arxiv_1504_04584.simultaneousSqDiff_of_congruentPair_int`,
  `Papers.arxiv_1504_04584.exists_congruentPair_of_simultaneousSqDiff`,
  `Papers.arxiv_1504_04584.exists_simultaneousSqDiff_of_fibonacciPair`.
- `Papers.arxiv_1504_04584.simultaneousSqDiff_iff_biquadratic_pm`,
  `Papers.arxiv_1504_04584.biquadratic_with_prod_eq_of_congruentPair`,
  `Papers.arxiv_1504_04584.exists_congruentPair_of_biquadratic_with_prod_eq`,
  `Papers.arxiv_1504_04584.biquadratic_literal_exponent_counterexample`.

## Source correspondence

`main.tex` (`arXiv:1504.04584v1`, Section 5, lines 570–840):

- Equation (17) (lines 593–605): `IsSimultaneousSqDiffSol`,
  `IsSimultaneousSqDiffSol.rightTriangles`.
- Equations (18)–(25) (lines 627–725): `simultaneous_intersection_uniqueness`.
- Theorem 4 and Eq. (26) (lines 731–763): `simultaneousSqDiff_of_congruentPair`,
  `simultaneousSqDiff_of_congruentPair_int`, `exists_congruentPair_of_simultaneousSqDiff`,
  `exists_simultaneousSqDiff_of_fibonacciPair`.
- Section 5 Numerical Examples 1 & 2 (lines 768–790): `simultaneousSqDiff_example_five`,
  `simultaneousSqDiff_example_six`.
- Equation (27) and Theorem 5 Eq. (28) (lines 796–839):
  `simultaneousSqDiff_iff_biquadratic_pm`, `simultaneousSqDiff_of_biquadratic_eq`,
  `biquadratic_with_prod_eq_of_congruentPair`, `exists_congruentPair_of_biquadratic_with_prod_eq`,
  `biquadratic_literal_exponent_counterexample`, `dickson_biquadratic_sum_identities`,
  `biquadratic_numerical_examples`.

## Formalization notes

1. In Theorem 4 (line 747), the parameter $k$ is stated to be an integer rather than a nonzero
   rational number $k \in \mathbb{Q}^\times$, and the converse parametrizations require $q^2 < p^2$
   (achievable without loss of generality by swapping $p \leftrightarrow q$).
2. In Theorem 5 (Eq. (28), line 813), the right-hand side is printed as $r^4 + s^2$
   instead of $r^4 + s^4$ (contradicting Eq. (27) on line 798 and the numerical examples on
   lines 836–837); see `biquadratic_literal_exponent_counterexample`. Forward Theorem 5 also
   includes the sign-alignment guard $0 \le (p q)(r s)$ selecting $p q = +r s$ from $p q = \pm r s$.
-/

public section

namespace Papers.arxiv_1504_04584

/-! ### 1. Simultaneous Square Difference System Eq. (17) -/

/-- Nontrivial integer solution to Diophantine system Eq. (17):
$(p^2 + q^2)^2 - a^2 = (r^2 + s^2)^2$ and $(p^2 - q^2)^2 - a^2 = (r^2 - s^2)^2$ with
$a p q r s \neq 0$, $p^2 \neq q^2$, and $r^2 \neq s^2$. -/
@[expose] def IsSimultaneousSqDiffSol (a p q r s : ℤ) : Prop :=
  a * p * q * r * s ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧ r ^ 2 ≠ s ^ 2 ∧
    (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 + s ^ 2) ^ 2 ∧
    (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 - s ^ 2) ^ 2

/-- Defining formula for `IsSimultaneousSqDiffSol`. -/
theorem isSimultaneousSqDiffSol_def (a p q r s : ℤ) :
    IsSimultaneousSqDiffSol a p q r s =
      (a * p * q * r * s ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧ r ^ 2 ≠ s ^ 2 ∧
        (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 + s ^ 2) ^ 2 ∧
        (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 - s ^ 2) ^ 2) :=
  rfl

@[simp, grind =]
theorem isSimultaneousSqDiffSol_iff {a p q r s : ℤ} :
    IsSimultaneousSqDiffSol a p q r s ↔
      a * p * q * r * s ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧ r ^ 2 ≠ s ^ 2 ∧
        (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 + s ^ 2) ^ 2 ∧
        (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 - s ^ 2) ^ 2 :=
  Iff.rfl

/-- Any nontrivial solution of Eq. (17) yields two non-degenerate integer right triangles
$(a, r^2 + s^2, p^2 + q^2)$ and $(a, r^2 - s^2, p^2 - q^2)$ with common leg $a$. -/
theorem IsSimultaneousSqDiffSol.rightTriangles {a p q r s : ℤ}
    (h : IsSimultaneousSqDiffSol a p q r s) :
    (a ^ 2 + (r ^ 2 + s ^ 2) ^ 2 = (p ^ 2 + q ^ 2) ^ 2 ∧
      a * (r ^ 2 + s ^ 2) * (p ^ 2 + q ^ 2) ≠ 0) ∧
    (a ^ 2 + (r ^ 2 - s ^ 2) ^ 2 = (p ^ 2 - q ^ 2) ^ 2 ∧
      a * (r ^ 2 - s ^ 2) * (p ^ 2 - q ^ 2) ≠ 0) := by
  obtain ⟨hne, hpq, hrs, h1, h2⟩ := isSimultaneousSqDiffSol_iff.mp h
  have ha0 : a ≠ 0 := by
    intro ha
    simp [ha] at hne
  have hp0 : p ≠ 0 := by
    intro hp
    simp [hp] at hne
  have hr0 : r ≠ 0 := by
    intro hr
    simp [hr] at hne
  have hpq_pos : 0 < p ^ 2 + q ^ 2 := by positivity
  have hrs_pos : 0 < r ^ 2 + s ^ 2 := by positivity
  refine ⟨⟨by linear_combination -h1, mul_ne_zero (mul_ne_zero ha0 hrs_pos.ne') hpq_pos.ne'⟩,
    ⟨by linear_combination -h2,
      mul_ne_zero (mul_ne_zero ha0 (sub_ne_zero.mpr hrs)) (sub_ne_zero.mpr hpq)⟩⟩

/-! ### 2. Intersection Derivation Eqs. (18)–(25) -/

/-- Intersection uniqueness (Eqs. (18)–(25)): if nontrivial points on square-free congruent number
curves $C_{N_1}$ and $C_{N_2}$ together with rational $z_1, z_2$ and $k_1, k_2 \neq 0$ produce
matching right-triangle side expressions (Eqs. $(19_2)$–$(19_5)$), then $N_1 = N_2$, $x_1 = x_2$,
$z_1 = z_2$, and $k_1 = k_2$. -/
theorem simultaneous_intersection_uniqueness {N₁ N₂ : ℕ} (hN₁_sf : Squarefree N₁)
    (hN₂_sf : Squarefree N₂) {x₁ y₁₁ z₁ x₂ y₂₁ z₂ k₁ k₂ : ℚ}
    (hx₁ : IsNontrivialCongruentPoint N₁ x₁ y₁₁)
    (hx₂ : IsNontrivialCongruentPoint N₂ x₂ y₂₁)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (h19_2 : k₁ * (2 * (x₁ * z₁ - (N₁ : ℚ) ^ 2)) = k₂ * (2 * (x₂ * z₂ - (N₂ : ℚ) ^ 2)))
    (h19_3 : k₁ * (2 * (x₁ * z₁ + (N₁ : ℚ) ^ 2)) = k₂ * (2 * (x₂ * z₂ + (N₂ : ℚ) ^ 2)))
    (h19_4 : k₁ * (2 * (N₁ : ℚ) * (x₁ - z₁)) = k₂ * (2 * (N₂ : ℚ) * (x₂ - z₂)))
    (h19_5 : k₁ * (2 * (N₁ : ℚ) * (x₁ + z₁)) = k₂ * (2 * (N₂ : ℚ) * (x₂ + z₂))) :
    N₁ = N₂ ∧ x₁ = x₂ ∧ z₁ = z₂ ∧ k₁ = k₂ := by
  have h20_1 : k₁ * (N₁ : ℚ) ^ 2 = k₂ * (N₂ : ℚ) ^ 2 := by linear_combination (h19_3 - h19_2) / 4
  have h20_3 : k₁ * (N₁ : ℚ) * x₁ = k₂ * (N₂ : ℚ) * x₂ := by linear_combination (h19_4 + h19_5) / 4
  have h20_4 : k₁ * (N₁ : ℚ) * z₁ = k₂ * (N₂ : ℚ) * z₂ := by linear_combination (h19_5 - h19_4) / 4
  have hN₁_ne : (N₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁_sf.ne_zero
  have hN₂_ne : (N₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂_sf.ne_zero
  have hx₁_ne : x₁ ≠ 0 := hx₁.x_ne_zero
  have hx₂_ne : x₂ ≠ 0 := hx₂.x_ne_zero
  have h21_1 : x₁ * (N₂ : ℚ) = x₂ * (N₁ : ℚ) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hk₁ hk₂) (mul_ne_zero hN₁_ne hN₂_ne))
    calc k₁ * k₂ * ((N₁ : ℚ) * (N₂ : ℚ)) * (x₁ * (N₂ : ℚ))
        = (k₁ * (N₁ : ℚ) * x₁) * (k₂ * (N₂ : ℚ) ^ 2) := by ring
      _ = (k₂ * (N₂ : ℚ) * x₂) * (k₁ * (N₁ : ℚ) ^ 2) := by rw [h20_3, h20_1]
      _ = k₁ * k₂ * ((N₁ : ℚ) * (N₂ : ℚ)) * (x₂ * (N₁ : ℚ)) := by ring
  have h21_2 : z₁ * (N₂ : ℚ) = z₂ * (N₁ : ℚ) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hk₁ hk₂) (mul_ne_zero hN₁_ne hN₂_ne))
    calc k₁ * k₂ * ((N₁ : ℚ) * (N₂ : ℚ)) * (z₁ * (N₂ : ℚ))
        = (k₁ * (N₁ : ℚ) * z₁) * (k₂ * (N₂ : ℚ) ^ 2) := by ring
      _ = (k₂ * (N₂ : ℚ) * z₂) * (k₁ * (N₁ : ℚ) ^ 2) := by rw [h20_4, h20_1]
      _ = k₁ * k₂ * ((N₁ : ℚ) * (N₂ : ℚ)) * (z₂ * (N₁ : ℚ)) := by ring
  obtain ⟨heq₁, hy₁₁⟩ := isNontrivialCongruentPoint_iff.mp hx₁
  obtain ⟨heq₂, hy₂₁⟩ := isNontrivialCongruentPoint_iff.mp hx₂
  have h22 : x₂ ^ 3 * y₁₁ ^ 2 = x₁ ^ 3 * y₂₁ ^ 2 := by
    rw [heq₁, heq₂]
    have hsq : x₂ ^ 2 * (N₁ : ℚ) ^ 2 = x₁ ^ 2 * (N₂ : ℚ) ^ 2 := by
      calc x₂ ^ 2 * (N₁ : ℚ) ^ 2 = (x₂ * (N₁ : ℚ)) ^ 2 := by ring
        _ = (x₁ * (N₂ : ℚ)) ^ 2 := by rw [h21_1]
        _ = x₁ ^ 2 * (N₂ : ℚ) ^ 2 := by ring
    linear_combination -x₁ * x₂ * hsq
  set q_rat : ℚ := (x₂ * y₁₁) / (x₁ * y₂₁)
  have h23 : x₁ / x₂ = q_rat ^ 2 := by
    dsimp only [q_rat]
    field_simp [hx₁_ne, hx₂_ne, hy₂₁]
    linear_combination -h22
  have hN_ratio : (N₁ : ℚ) / (N₂ : ℚ) = q_rat ^ 2 := by
    rw [← h23]
    field_simp [hN₂_ne, hx₂_ne]
    linear_combination -h21_1
  have hN_int : (N₁ : ℤ) = (N₂ : ℤ) :=
    Rat.sq_mul_squarefree_unique
      (Int.squarefree_natAbs.mp (by simpa using hN₁_sf))
      (Int.squarefree_natAbs.mp (by simpa using hN₂_sf))
      1 q_rat one_ne_zero (by
        push_cast
        field_simp [hN₂_ne] at hN_ratio
        linear_combination hN_ratio)
  have hN_eq : N₁ = N₂ := by exact_mod_cast hN_int
  subst hN_eq
  have hx_eq : x₁ = x₂ := mul_right_cancel₀ hN₁_ne h21_1
  have hz_eq : z₁ = z₂ := mul_right_cancel₀ hN₁_ne h21_2
  have hk_eq : k₁ = k₂ := mul_right_cancel₀ (pow_ne_zero 2 hN₁_ne) h20_1
  exact ⟨rfl, hx_eq, hz_eq, hk_eq⟩

/-! ### 3. Theorem 4 (Eq. (26)) and Fibonacci Pair Construction -/

/-- Theorem 4 (Eq. (26), sufficiency and triangle sides): any two distinct nontrivial
rational points $(x, y_1), (z, y_2)$ on $C_N$ with $x z = r^2$ and $k \in \mathbb{Q}^\times$
satisfying Eq. (26) yield a nontrivial integer solution of Eq. (17) and the two
Pythagorean right triangles on lines 755–762. -/
theorem simultaneousSqDiff_of_congruentPair {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r k : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) (hk : k ≠ 0)
    {a p q r_s s_s : ℤ}
    (hp_eq : (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))))
    (ha_eq : (a : ℚ) = k * (4 * (N : ℚ) * r))
    (hr_eq : (r_s : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))))
    (hs_eq : (s_s : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ)))) :
    IsSimultaneousSqDiffSol a p q r_s s_s ∧
      ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 = k * (2 * (x * z + (N : ℚ) ^ 2)) ∧
       (p : ℚ) ^ 2 - (q : ℚ) ^ 2 = k * (2 * (N : ℚ) * (x + z)) ∧
       (r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2 = k * (2 * (x * z - (N : ℚ) ^ 2)) ∧
       (r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2 = k * (2 * (N : ℚ) * (z - x))) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hx_add_ne : x + (N : ℚ) ≠ 0 := fun h0 ↦ hx.x_ne_neg_natCast (eq_neg_of_add_eq_zero_left h0)
  have hz_add_ne : z + (N : ℚ) ≠ 0 := fun h0 ↦ hz.x_ne_neg_natCast (eq_neg_of_add_eq_zero_left h0)
  have hp_ne : (p : ℚ) ^ 2 ≠ 0 := by
    rw [hp_eq]
    exact mul_ne_zero hk (mul_ne_zero hx_add_ne hz_add_ne)
  have hq_ne : (q : ℚ) ^ 2 ≠ 0 := by
    rw [hq_eq]
    exact mul_ne_zero hk (mul_ne_zero (sub_ne_zero.mpr hx.x_ne_natCast)
      (sub_ne_zero.mpr hz.x_ne_natCast))
  have hr_s_ne : (r_s : ℚ) ^ 2 ≠ 0 := by
    rw [hr_eq]
    exact mul_ne_zero hk (mul_ne_zero hx_add_ne (sub_ne_zero.mpr hz.x_ne_natCast))
  have hs_s_ne : (s_s : ℚ) ^ 2 ≠ 0 := by
    rw [hs_eq]
    exact mul_ne_zero hk (mul_ne_zero (sub_ne_zero.mpr hx.x_ne_natCast) hz_add_ne)
  have ha_ne : (a : ℚ) ≠ 0 := by
    rw [ha_eq]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr)
  have hpq_sum : (p : ℚ) ^ 2 + (q : ℚ) ^ 2 = k * (2 * (x * z + (N : ℚ) ^ 2)) := by
    rw [hp_eq, hq_eq]; ring
  have hpq_diff : (p : ℚ) ^ 2 - (q : ℚ) ^ 2 = k * (2 * (N : ℚ) * (x + z)) := by
    rw [hp_eq, hq_eq]; ring
  have hrs_sum : (r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2 = k * (2 * (x * z - (N : ℚ) ^ 2)) := by
    rw [hr_eq, hs_eq]; ring
  have hrs_diff : (r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2 = k * (2 * (N : ℚ) * (z - x)) := by
    rw [hr_eq, hs_eq]; ring
  have h1_q : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ^ 2 - (a : ℚ) ^ 2 =
      ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2) ^ 2 := by
    rw [hpq_sum, hrs_sum, ha_eq]
    calc (k * (2 * (x * z + (N : ℚ) ^ 2))) ^ 2 - (k * (4 * (N : ℚ) * r)) ^ 2
        = k ^ 2 * (4 * (x * z + (N : ℚ) ^ 2) ^ 2 - 16 * (N : ℚ) ^ 2 * r ^ 2) := by ring
      _ = k ^ 2 * (4 * (x * z + (N : ℚ) ^ 2) ^ 2 - 16 * (N : ℚ) ^ 2 * (x * z)) := by rw [hr_sq]
      _ = (k * (2 * (x * z - (N : ℚ) ^ 2))) ^ 2 := by ring
  have h2_q : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 - (a : ℚ) ^ 2 =
      ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2) ^ 2 := by
    rw [hpq_diff, hrs_diff, ha_eq]
    calc (k * (2 * (N : ℚ) * (x + z))) ^ 2 - (k * (4 * (N : ℚ) * r)) ^ 2
        = k ^ 2 * (4 * (N : ℚ) ^ 2 * (x + z) ^ 2 - 16 * (N : ℚ) ^ 2 * r ^ 2) := by ring
      _ = k ^ 2 * (4 * (N : ℚ) ^ 2 * (x + z) ^ 2 - 16 * (N : ℚ) ^ 2 * (x * z)) := by rw [hr_sq]
      _ = (k * (2 * (N : ℚ) * (z - x))) ^ 2 := by ring
  have hpq_diff_ne : (p : ℚ) ^ 2 - (q : ℚ) ^ 2 ≠ 0 := by
    rw [hpq_diff]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hNq) (hx.add_ne_zero hz))
  have hrs_diff_ne : (r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2 ≠ 0 := by
    rw [hrs_diff]
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hNq) (sub_ne_zero.mpr hxz_ne.symm))
  refine ⟨?_, hpq_sum, hpq_diff, hrs_sum, hrs_diff⟩
  rw [isSimultaneousSqDiffSol_iff]
  refine ⟨?_, ?_, ?_, by exact_mod_cast h1_q, by exact_mod_cast h2_q⟩
  · have hprod_q : (a : ℚ) * p * q * r_s * s_s ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne (ne_of_apply_ne (· ^ 2) hp_ne))
        (ne_of_apply_ne (· ^ 2) hq_ne)) (ne_of_apply_ne (· ^ 2) hr_s_ne))
        (ne_of_apply_ne (· ^ 2) hs_s_ne)
    exact_mod_cast hprod_q
  · exact_mod_cast sub_ne_zero.mp hpq_diff_ne
  · exact_mod_cast sub_ne_zero.mp hrs_diff_ne

/-- Integer-$k$ corollary of Theorem 4 (Eq. (26)). -/
theorem simultaneousSqDiff_of_congruentPair_int {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) {k : ℤ} (hk : k ≠ 0)
    {a p q r_s s_s : ℤ}
    (hp_eq : (p : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z - (N : ℚ))))
    (ha_eq : (a : ℚ) = (k : ℚ) * (4 * (N : ℚ) * r))
    (hr_eq : (r_s : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z - (N : ℚ))))
    (hs_eq : (s_s : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z + (N : ℚ)))) :
    IsSimultaneousSqDiffSol a p q r_s s_s :=
  (simultaneousSqDiff_of_congruentPair hN hx hz hxz_ne hr hr_sq (Int.cast_ne_zero.mpr hk)
    hp_eq hq_eq ha_eq hr_eq hs_eq).1

/-- Theorem 4 (Eq. (26), necessity): every nontrivial integer solution $(a, p, q, r_s, s_s)$
of Eq. (17) with $q^2 < p^2$ arises from a square-free congruent number $N > 0$, two
distinct nontrivial rational points $(x, y_1), (z, y_2)$ on $C_N$ with $x z = r^2$, and
$k \in \mathbb{Q}^\times$. (If $p^2 < q^2$, swapping $p$ and $q$ preserves Eq. (17) and
gives $q^2 < p^2$.) -/
theorem exists_congruentPair_of_simultaneousSqDiff {a p q r_s s_s : ℤ}
    (h : IsSimultaneousSqDiffSol a p q r_s s_s) (hq_lt_p : q ^ 2 < p ^ 2) :
    ∃ (N : ℕ) (x y₁ z y₂ r k : ℚ),
      0 < N ∧ Squarefree N ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ≠ 0 ∧ r ^ 2 = x * z ∧ k ≠ 0 ∧
      (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
      (a : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (r_s : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))) ∧
      (s_s : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ))) := by
  obtain ⟨hne, _, hrs, h1, h2⟩ := isSimultaneousSqDiffSol_iff.mp h
  have ha_ne : (a : ℚ) ≠ 0 := by
    have : a ≠ 0 := fun ha ↦ by simp [ha] at hne
    exact_mod_cast this
  have hp_ne : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := fun hp ↦ by simp [hp] at hne
    exact_mod_cast this
  have hq_ne : (q : ℚ) ≠ 0 := by
    have : q ≠ 0 := fun hq ↦ by simp [hq] at hne
    exact_mod_cast this
  have h1q : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) ^ 2 - (a : ℚ) ^ 2 =
      ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2) ^ 2 := by exact_mod_cast h1
  have h2q : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) ^ 2 - (a : ℚ) ^ 2 =
      ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2) ^ 2 := by exact_mod_cast h2
  set num₁ : ℚ := (p : ℚ) ^ 2 + (q : ℚ) ^ 2 - ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2)
  set num₂ : ℚ := (p : ℚ) ^ 2 - (q : ℚ) ^ 2 - ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2)
  have hnum₁_ne : num₁ ≠ 0 := by
    intro h0
    have hsum_eq : (p : ℚ) ^ 2 + (q : ℚ) ^ 2 = (r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2 :=
      sub_eq_zero.mp h0
    rw [hsum_eq] at h1q
    exact ha_ne (sq_eq_zero_iff.mp (by linear_combination -h1q))
  have hnum₂_ne : num₂ ≠ 0 := by
    intro h0
    have hdiff_eq : (p : ℚ) ^ 2 - (q : ℚ) ^ 2 = (r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2 :=
      sub_eq_zero.mp h0
    rw [hdiff_eq] at h2q
    exact ha_ne (sq_eq_zero_iff.mp (by linear_combination -h2q))
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ : ℚ, ξ = num₁ / (a : ℚ) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ : ℚ, ζ = num₂ / (a : ℚ) := ⟨_, rfl⟩
  have hξ_ne : ξ ≠ 0 := hξ_def ▸ div_ne_zero hnum₁_ne ha_ne
  have hζ_ne : ζ ≠ 0 := hζ_def ▸ div_ne_zero hnum₂_ne ha_ne
  have hξ_eq : ξ * (a : ℚ) = (p : ℚ) ^ 2 + (q : ℚ) ^ 2 - ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2) := by
    rw [hξ_def]; exact div_mul_cancel₀ _ ha_ne
  have hζ_eq : ζ * (a : ℚ) = (p : ℚ) ^ 2 - (q : ℚ) ^ 2 - ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2) := by
    rw [hζ_def]; exact div_mul_cancel₀ _ ha_ne
  have hξ_inv : ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2)) * ξ = (a : ℚ) := by
    apply mul_left_cancel₀ ha_ne
    calc (a : ℚ) * (((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2)) * ξ)
        = ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2)) * (ξ * (a : ℚ)) := by ring
      _ = ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2)) *
            ((p : ℚ) ^ 2 + (q : ℚ) ^ 2 - ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2)) := by rw [hξ_eq]
      _ = (a : ℚ) * (a : ℚ) := by linear_combination h1q
  have hζ_inv : ((p : ℚ) ^ 2 - (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2)) * ζ = (a : ℚ) := by
    apply mul_left_cancel₀ ha_ne
    calc (a : ℚ) * (((p : ℚ) ^ 2 - (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2)) * ζ)
        = ((p : ℚ) ^ 2 - (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2)) * (ζ * (a : ℚ)) := by ring
      _ = ((p : ℚ) ^ 2 - (q : ℚ) ^ 2 + ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2)) *
            ((p : ℚ) ^ 2 - (q : ℚ) ^ 2 - ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2)) := by rw [hζ_eq]
      _ = (a : ℚ) * (a : ℚ) := by linear_combination h2q
  have hA₁ : 2 * ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) * ξ = (a : ℚ) * (1 + ξ ^ 2) := by
    linear_combination hξ_inv - ξ * hξ_eq
  have hA₂ : 2 * ((r_s : ℚ) ^ 2 + (s_s : ℚ) ^ 2) * ξ = (a : ℚ) * (1 - ξ ^ 2) := by
    linear_combination hξ_inv + ξ * hξ_eq
  have hB₁ : 2 * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) * ζ = (a : ℚ) * (1 + ζ ^ 2) := by
    linear_combination hζ_inv - ζ * hζ_eq
  have hB₂ : 2 * ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2) * ζ = (a : ℚ) * (1 - ζ ^ 2) := by
    linear_combination hζ_inv + ζ * hζ_eq
  have hζ2 : ζ ^ 2 ≠ 1 := by
    intro h1_eq
    have hrs0 : 2 * ((r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2) * ζ = 0 := by rw [hB₂, h1_eq]; ring
    have hrs_diff0 : (r_s : ℚ) ^ 2 - (s_s : ℚ) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hrs0 with hleft | h0
      · exact (mul_eq_zero.mp hleft).resolve_left two_ne_zero
      · exact absurd h0 hζ_ne
    have hrs_q : (r_s : ℚ) ^ 2 ≠ (s_s : ℚ) ^ 2 := by exact_mod_cast hrs
    exact hrs_q (sub_eq_zero.mp hrs_diff0)
  have hp_form : (p : ℚ) ^ 2 = (a : ℚ) * ((ξ + ζ) * (1 + ξ * ζ) / (4 * ξ * ζ)) := by
    field_simp [hξ_ne, hζ_ne]
    linear_combination ζ * hA₁ + ξ * hB₁
  have hq_form : (q : ℚ) ^ 2 = (a : ℚ) * ((ζ - ξ) * (1 - ξ * ζ) / (4 * ξ * ζ)) := by
    field_simp [hξ_ne, hζ_ne]
    linear_combination ζ * hA₁ - ξ * hB₁
  have hr_form : (r_s : ℚ) ^ 2 = (a : ℚ) * ((ξ + ζ) * (1 - ξ * ζ) / (4 * ξ * ζ)) := by
    field_simp [hξ_ne, hζ_ne]
    linear_combination ζ * hA₂ + ξ * hB₂
  have hs_form : (s_s : ℚ) ^ 2 = (a : ℚ) * ((ζ - ξ) * (1 + ξ * ζ) / (4 * ξ * ζ)) := by
    field_simp [hξ_ne, hζ_ne]
    linear_combination ζ * hA₂ - ξ * hB₂
  have hu_ne : ξ / ζ ≠ 0 := div_ne_zero hξ_ne hζ_ne
  have hv_ne : ξ * ζ ≠ 0 := mul_ne_zero hξ_ne hζ_ne
  have huv_ne : ξ / ζ ≠ ξ * ζ := by
    intro heq
    apply hζ2
    field_simp [hζ_ne] at heq
    exact heq.symm
  have hu2 : (ξ / ζ) ^ 2 ≠ 1 := by
    intro h1_eq
    have hdiff0 : (ζ - ξ) * (ζ + ξ) = 0 := by
      field_simp [hζ_ne] at h1_eq
      linear_combination -h1_eq
    rcases mul_eq_zero.mp hdiff0 with hsub | hadd
    · apply hq_ne
      have hq2_0 : (q : ℚ) ^ 2 = 0 := by rw [hq_form, hsub]; ring
      exact sq_eq_zero_iff.mp hq2_0
    · apply hp_ne
      have hp2_0 : (p : ℚ) ^ 2 = 0 := by
        rw [hp_form, show ξ + ζ = ζ + ξ by ring, hadd]; ring
      exact sq_eq_zero_iff.mp hp2_0
  have hv2 : (ξ * ζ) ^ 2 ≠ 1 := by
    intro h1_eq
    have hdiff0 : (1 - ξ * ζ) * (1 + ξ * ζ) = 0 := by linear_combination -h1_eq
    rcases mul_eq_zero.mp hdiff0 with hsub | hadd
    · apply hq_ne
      have hq2_0 : (q : ℚ) ^ 2 = 0 := by rw [hq_form, hsub]; ring
      exact sq_eq_zero_iff.mp hq2_0
    · apply hp_ne
      have hp2_0 : (p : ℚ) ^ 2 = 0 := by rw [hp_form, hadd]; ring
      exact sq_eq_zero_iff.mp hp2_0
  have hpq_prod : (p : ℚ) ^ 2 * (q : ℚ) ^ 2 =
      (a : ℚ) ^ 2 * (ζ ^ 2 - ξ ^ 2) * (1 - (ξ * ζ) ^ 2) / (16 * ξ ^ 2 * ζ ^ 2) := by
    rw [hp_form, hq_form]
    field_simp [hξ_ne, hζ_ne]
    ring
  have hw₀_clean : (ξ / ζ) * (ξ * ζ) * ((ξ / ζ) ^ 2 - 1) * ((ξ * ζ) ^ 2 - 1) =
      (4 * ξ ^ 2 * (p : ℚ) * (q : ℚ) / (a : ℚ)) ^ 2 := by
    rw [show (4 * ξ ^ 2 * (p : ℚ) * (q : ℚ) / (a : ℚ)) ^ 2 =
      16 * ξ ^ 4 * ((p : ℚ) ^ 2 * (q : ℚ) ^ 2) / (a : ℚ) ^ 2 by ring, hpq_prod]
    field_simp [hξ_ne, hζ_ne, ha_ne]
    ring
  have haξ_pos : 0 < (a : ℚ) * ξ := by
    have hsum_pos : (0 : ℚ) < (p : ℚ) ^ 2 + (q : ℚ) ^ 2 := by positivity
    have hmul_pos : 0 < (2 * ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) * ((a : ℚ) * ξ) := by
      have h1 : (2 * ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) * ((a : ℚ) * ξ) =
          (a : ℚ) ^ 2 * (1 + ξ ^ 2) := by
        calc (2 * ((p : ℚ) ^ 2 + (q : ℚ) ^ 2)) * ((a : ℚ) * ξ)
            = (a : ℚ) * (2 * ((p : ℚ) ^ 2 + (q : ℚ) ^ 2) * ξ) := by ring
          _ = (a : ℚ) * ((a : ℚ) * (1 + ξ ^ 2)) := by rw [hA₁]
          _ = (a : ℚ) ^ 2 * (1 + ξ ^ 2) := by ring
      rw [h1]
      positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hmul_pos
  have haζ_pos : 0 < (a : ℚ) * ζ := by
    have hdiff_pos : (0 : ℚ) < (p : ℚ) ^ 2 - (q : ℚ) ^ 2 := by
      have : (q : ℚ) ^ 2 < (p : ℚ) ^ 2 := by exact_mod_cast hq_lt_p
      linarith
    have hmul_pos : 0 < (2 * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2)) * ((a : ℚ) * ζ) := by
      have h1 : (2 * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2)) * ((a : ℚ) * ζ) =
          (a : ℚ) ^ 2 * (1 + ζ ^ 2) := by
        calc (2 * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2)) * ((a : ℚ) * ζ)
            = (a : ℚ) * (2 * ((p : ℚ) ^ 2 - (q : ℚ) ^ 2) * ζ) := by ring
          _ = (a : ℚ) * ((a : ℚ) * (1 + ζ ^ 2)) := by rw [hB₁]
          _ = (a : ℚ) ^ 2 * (1 + ζ ^ 2) := by ring
      rw [h1]
      positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hmul_pos
  have hξζ_pos : 0 < ξ * ζ := by
    have hprod_pos : 0 < (a : ℚ) ^ 2 * (ξ * ζ) := by
      have h1 : (a : ℚ) ^ 2 * (ξ * ζ) = ((a : ℚ) * ξ) * ((a : ℚ) * ζ) := by ring
      rw [h1]
      exact mul_pos haξ_pos haζ_pos
    exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ha_ne)).mp hprod_pos
  have hu_pos : 0 < ξ / ζ := by
    have hdiv_eq : ξ / ζ = (ξ * ζ) / ζ ^ 2 := by field_simp [hζ_ne]
    rw [hdiv_eq]
    exact div_pos hξζ_pos (sq_pos_of_ne_zero hζ_ne)
  have hu_sq_lt_one : (ξ / ζ) ^ 2 < 1 := by
    have hps_pos : 0 < (p : ℚ) ^ 2 * (s_s : ℚ) ^ 2 := by
      have hs_s_ne : (s_s : ℚ) ≠ 0 := by
        have : s_s ≠ 0 := fun hs0 ↦ by simp [hs0] at hne
        exact_mod_cast this
      positivity
    have hps_eq : (p : ℚ) ^ 2 * (s_s : ℚ) ^ 2 =
        ((a : ℚ) ^ 2 * (1 + ξ * ζ) ^ 2 / (16 * ξ ^ 2 * ζ ^ 2)) * (ζ ^ 2 - ξ ^ 2) := by
      rw [hp_form, hs_form]
      field_simp [hξ_ne, hζ_ne]
      ring
    rw [hps_eq] at hps_pos
    have h1_pos : 0 < 1 + ξ * ζ := by linarith
    have hcoeff_pos : 0 < (a : ℚ) ^ 2 * (1 + ξ * ζ) ^ 2 / (16 * ξ ^ 2 * ζ ^ 2) := by positivity
    have hζξ_pos : 0 < ζ ^ 2 - ξ ^ 2 := (mul_pos_iff_of_pos_left hcoeff_pos).mp hps_pos
    rw [div_pow]
    exact (div_lt_one (sq_pos_of_ne_zero hζ_ne)).mpr (by linarith)
  have hu_cub_neg : (ξ / ζ) * ((ξ / ζ) ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg hu_pos (sub_neg.mpr hu_sq_lt_one)
  obtain ⟨N, x, y₁, z, y₂, r, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_ne, hr_sq, hbranch⟩ :=
    exists_congruentCurve_pair_of_mul_sub_sq hu_ne hv_ne huv_ne hu2 hv2
      (by field_simp [hζ_ne]) hw₀_clean
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN_mul_r : 4 * (N : ℚ) * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hNq) hr_ne
  set k : ℚ := (a : ℚ) / (4 * (N : ℚ) * r)
  have hk_ne : k ≠ 0 := div_ne_zero ha_ne hN_mul_r
  have ha_out : (a : ℚ) = k * (4 * (N : ℚ) * r) := by dsimp only [k]; field_simp [hN_mul_r]
  have hz0 : z ≠ 0 := hz_pt.x_ne_zero
  have hdiv_x : x = (N : ℚ) * (r / (N : ℚ)) / (z / r) := by
    field_simp [hNq, hr_ne, hz0]
    linear_combination -hr_sq
  have hdiv_z : z = (N : ℚ) * (r / (N : ℚ)) * (z / r) := by field_simp [hNq, hr_ne]
  rcases hbranch with ⟨hrN, hzr⟩ | ⟨hrN, hzr⟩
  · exfalso
    have hx_val : x = (N : ℚ) * (ξ / ζ) := by
      rw [hdiv_x, hrN, hzr]
      field_simp [hNq, hξ_ne, hζ_ne]
    obtain ⟨heqx, hy₁_ne⟩ := isNontrivialCongruentPoint_iff.mp hx_pt
    have hy₁_pos : 0 < y₁ ^ 2 := sq_pos_of_ne_zero hy₁_ne
    have hy₁_neg : y₁ ^ 2 < 0 := by
      rw [heqx, hx_val]
      have hfac : ((N : ℚ) * (ξ / ζ)) ^ 3 - (N : ℚ) ^ 2 * ((N : ℚ) * (ξ / ζ)) =
          (N : ℚ) ^ 3 * ((ξ / ζ) * ((ξ / ζ) ^ 2 - 1)) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg (by positivity) hu_cub_neg
    linarith
  · have hrN' : r = (N : ℚ) / ξ := by
      field_simp [hNq, hξ_ne] at hrN ⊢
      exact hrN
    have hxz_rel1 : (x + (N : ℚ)) * (z + (N : ℚ)) / (4 * (N : ℚ) * r) =
        (ξ + ζ) * (1 + ξ * ζ) / (4 * ξ * ζ) := by
      rw [hdiv_x, hdiv_z, hrN, hzr, hrN']; field_simp [hNq, hξ_ne, hζ_ne]; ring
    have hxz_rel2 : (x - (N : ℚ)) * (z - (N : ℚ)) / (4 * (N : ℚ) * r) =
        (ζ - ξ) * (1 - ξ * ζ) / (4 * ξ * ζ) := by
      rw [hdiv_x, hdiv_z, hrN, hzr, hrN']; field_simp [hNq, hξ_ne, hζ_ne]
    have hxz_rel3 : (x + (N : ℚ)) * (z - (N : ℚ)) / (4 * (N : ℚ) * r) =
        (ξ + ζ) * (1 - ξ * ζ) / (4 * ξ * ζ) := by
      rw [hdiv_x, hdiv_z, hrN, hzr, hrN']; field_simp [hNq, hξ_ne, hζ_ne]; ring
    have hxz_rel4 : (x - (N : ℚ)) * (z + (N : ℚ)) / (4 * (N : ℚ) * r) =
        (ζ - ξ) * (1 + ξ * ζ) / (4 * ξ * ζ) := by
      rw [hdiv_x, hdiv_z, hrN, hzr, hrN']; field_simp [hNq, hξ_ne, hζ_ne]
    refine ⟨N, x, y₁, z, y₂, r, k, hN_pos, hN_sf, hx_pt, hz_pt, hxz_ne, hr_ne, hr_sq, hk_ne,
      ?_, ?_, ha_out, ?_, ?_⟩
    · rw [hp_form, ← hxz_rel1]; dsimp only [k]; field_simp [hN_mul_r]
    · rw [hq_form, ← hxz_rel2]; dsimp only [k]; field_simp [hN_mul_r]
    · rw [hr_form, ← hxz_rel3]; dsimp only [k]; field_simp [hN_mul_r]
    · rw [hs_form, ← hxz_rel4]; dsimp only [k]; field_simp [hN_mul_r]

/-- Fibonacci pair construction (Section 5, line 750): any two distinct Fibonacci solutions $x, z$
of $C_N$ ($N > 0$) yield an integer multiplier $k > 0$ and a nontrivial integer solution
$(a, p, q, r_s, s_s)$ of Eq. (17) via Eq. (26). -/
theorem exists_simultaneousSqDiff_of_fibonacciPair {N : ℕ} (hN : 0 < N) {x z : ℚ}
    (hxz_ne : x ≠ z) (hx : IsFibonacciRational N x) (hz : IsFibonacciRational N z) :
    ∃ (k a p q r_s s_s : ℤ),
      0 < k ∧
      IsSimultaneousSqDiffSol a p q r_s s_s ∧
      ∃ r : ℚ, r ≠ 0 ∧ r ^ 2 = x * z ∧
        (p : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
        (q : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
        (a : ℚ) = (k : ℚ) * (4 * (N : ℚ) * r) ∧
        (r_s : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z - (N : ℚ))) ∧
        (s_s : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z + (N : ℚ))) := by
  obtain ⟨ax, bx, cx, hax_pos, _, hcx, hpythx, hareax, hax_lt, hxc⟩ :=
    (isFibonacciRational_iff_exists_rightTriangle hN x).mp hx
  obtain ⟨az, bz, cz, haz_pos, _, hcz, hpythz, hareaz, haz_lt, hzc⟩ :=
    (isFibonacciRational_iff_exists_rightTriangle hN z).mp hz
  have hx_pt : IsNontrivialCongruentPoint N x (((bx ^ 2 - ax ^ 2) * cx) / 8) := by
    rw [isNontrivialCongruentPoint_iff]
    refine ⟨?_, ?_⟩
    · rw [hxc]
      have hN_sub : (N : ℚ) ^ 2 = (ax * bx / 2) ^ 2 := by rw [hareax]
      rw [hN_sub]
      calc (((bx ^ 2 - ax ^ 2) * cx) / 8) ^ 2
          = ((ax ^ 2 + bx ^ 2) ^ 2 - 4 * ax ^ 2 * bx ^ 2) * cx ^ 2 / 64 := by ring
        _ = (cx ^ 4 - 4 * ax ^ 2 * bx ^ 2) * cx ^ 2 / 64 := by
            have : (ax ^ 2 + bx ^ 2) ^ 2 = cx ^ 4 := by
              calc (ax ^ 2 + bx ^ 2) ^ 2 = (cx ^ 2) ^ 2 := by rw [hpythx]
                _ = cx ^ 4 := by ring
            rw [this]
        _ = ((cx / 2) ^ 2) ^ 3 - (ax * bx / 2) ^ 2 * (cx / 2) ^ 2 := by ring
    · apply div_ne_zero (mul_ne_zero _ hcx.ne') (by norm_num)
      nlinarith
  have hz_pt : IsNontrivialCongruentPoint N z (((bz ^ 2 - az ^ 2) * cz) / 8) := by
    rw [isNontrivialCongruentPoint_iff]
    refine ⟨?_, ?_⟩
    · rw [hzc]
      have hN_sub : (N : ℚ) ^ 2 = (az * bz / 2) ^ 2 := by rw [hareaz]
      rw [hN_sub]
      calc (((bz ^ 2 - az ^ 2) * cz) / 8) ^ 2
          = ((az ^ 2 + bz ^ 2) ^ 2 - 4 * az ^ 2 * bz ^ 2) * cz ^ 2 / 64 := by ring
        _ = (cz ^ 4 - 4 * az ^ 2 * bz ^ 2) * cz ^ 2 / 64 := by
            have : (az ^ 2 + bz ^ 2) ^ 2 = cz ^ 4 := by
              calc (az ^ 2 + bz ^ 2) ^ 2 = (cz ^ 2) ^ 2 := by rw [hpythz]
                _ = cz ^ 4 := by ring
            rw [this]
        _ = ((cz / 2) ^ 2) ^ 3 - (az * bz / 2) ^ 2 * (cz / 2) ^ 2 := by ring
    · apply div_ne_zero (mul_ne_zero _ hcz.ne') (by norm_num)
      nlinarith
  set r : ℚ := (cx / 2) * (cz / 2)
  have hr_ne : r ≠ 0 := mul_ne_zero (div_ne_zero hcx.ne' two_ne_zero)
    (div_ne_zero hcz.ne' two_ne_zero)
  have hr_sq : r ^ 2 = x * z := by dsimp only [r]; rw [hxc, hzc]; ring
  set u₁ : ℚ := ((ax + bx) / 2) * ((az + bz) / 2)
  set u₂ : ℚ := ((bx - ax) / 2) * ((bz - az) / 2)
  set u₃ : ℚ := ((ax + bx) / 2) * ((bz - az) / 2)
  set u₄ : ℚ := ((bx - ax) / 2) * ((az + bz) / 2)
  set u₅ : ℚ := 4 * (N : ℚ) * r
  set D : ℕ := u₁.den * u₂.den * u₃.den * u₄.den * u₅.den
  have hD_pos : 0 < D := by
    dsimp only [D]
    exact mul_pos (mul_pos (mul_pos (mul_pos u₁.den_pos u₂.den_pos) u₃.den_pos) u₄.den_pos)
      u₅.den_pos
  have hD_int : ∀ q₀ : ℚ, q₀.den ∣ D → ∃ m : ℤ, (D : ℚ) * q₀ = (m : ℚ) := by
    intro q₀ hdvd
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨q₀.num * (c : ℤ), ?_⟩
    have hq₀ : (q₀.den : ℚ) * q₀ = (q₀.num : ℚ) :=
      (congrArg ((q₀.den : ℚ) * ·) q₀.num_div_den.symm).trans
        (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q₀.den_ne_zero))
    have hc_q : (D : ℚ) = (q₀.den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    calc (D : ℚ) * q₀ = (q₀.den : ℚ) * q₀ * (c : ℚ) := by rw [hc_q]; ring
      _ = (q₀.num : ℚ) * (c : ℚ) := by rw [hq₀]
      _ = ((q₀.num * (c : ℤ) : ℤ) : ℚ) := by push_cast; ring
  obtain ⟨p, hp⟩ := hD_int u₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  obtain ⟨q, hq⟩ := hD_int u₂ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  obtain ⟨r_s, hr_s⟩ := hD_int u₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_left _ _) _) _)
  obtain ⟨s_s, hs_s⟩ := hD_int u₄ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨a₀, ha₀⟩ := hD_int u₅ (dvd_mul_left _ _)
  set k : ℤ := (D : ℤ) ^ 2
  set a : ℤ := (D : ℤ) * a₀
  have hk_pos : 0 < k := sq_pos_of_ne_zero (Int.natCast_ne_zero.mpr hD_pos.ne')
  have hx_add : x + (N : ℚ) = ((ax + bx) / 2) ^ 2 := by
    rw [hxc]; linear_combination -hareax - hpythx / 4
  have hx_sub : x - (N : ℚ) = ((bx - ax) / 2) ^ 2 := by
    rw [hxc]; linear_combination hareax - hpythx / 4
  have hz_add : z + (N : ℚ) = ((az + bz) / 2) ^ 2 := by
    rw [hzc]; linear_combination -hareaz - hpythz / 4
  have hz_sub : z - (N : ℚ) = ((bz - az) / 2) ^ 2 := by
    rw [hzc]; linear_combination hareaz - hpythz / 4
  have hp_eq : (p : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z + (N : ℚ))) := by
    rw [← hp, hx_add, hz_add]; dsimp only [k, u₁]; push_cast; ring
  have hq_eq : (q : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z - (N : ℚ))) := by
    rw [← hq, hx_sub, hz_sub]; dsimp only [k, u₂]; push_cast; ring
  have hr_eq : (r_s : ℚ) ^ 2 = (k : ℚ) * ((x + (N : ℚ)) * (z - (N : ℚ))) := by
    rw [← hr_s, hx_add, hz_sub]; dsimp only [k, u₃]; push_cast; ring
  have hs_eq : (s_s : ℚ) ^ 2 = (k : ℚ) * ((x - (N : ℚ)) * (z + (N : ℚ))) := by
    rw [← hs_s, hx_sub, hz_add]; dsimp only [k, u₄]; push_cast; ring
  have ha_eq : (a : ℚ) = (k : ℚ) * (4 * (N : ℚ) * r) := by
    dsimp only [a, k]; push_cast; rw [← ha₀]; dsimp only [u₅]; ring
  exact ⟨k, a, p, q, r_s, s_s, hk_pos,
    simultaneousSqDiff_of_congruentPair_int hN hx_pt hz_pt hxz_ne hr_ne hr_sq hk_pos.ne'
      hp_eq hq_eq ha_eq hr_eq hs_eq,
    r, hr_ne, hr_sq, hp_eq, hq_eq, ha_eq, hr_eq, hs_eq⟩

/-! ### 4. Section 5 Numerical Examples (`N = 5` and `N = 6`) -/

/-- Section 5, Numerical Example 1 (lines 769–777): non-Fibonacci pair $N = 5$,
$x = (5/2)^2$, $z = (41/12)^2$, $k = 2880$ gives
$(a, p, q, r, s) = (492000, 735, 155, 465, 245)$. -/
theorem simultaneousSqDiff_example_five :
    let N : ℕ := 5
    let x : ℚ := (5 / 2) ^ 2
    let y₁ : ℚ := 75 / 8
    let z : ℚ := (41 / 12) ^ 2
    let y₂ : ℚ := 62279 / 1728
    let r : ℚ := 205 / 24
    let k : ℚ := 2880
    let a : ℤ := 492000
    let p : ℤ := 735
    let q : ℤ := 155
    let r_s : ℤ := 465
    let s_s : ℤ := 245
    IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      r ^ 2 = x * z ∧
      (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
      (a : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (r_s : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))) ∧
      (s_s : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ))) ∧
      IsSimultaneousSqDiffSol a p q r_s s_s := by
  dsimp only
  rw [isNontrivialCongruentPoint_iff, isNontrivialCongruentPoint_iff, isSimultaneousSqDiffSol_iff]
  norm_num

/-- Section 5, Numerical Example 2 (lines 780–788): Fibonacci pair $N = 6$,
$x = (5/2)^2$, $z = (1201/140)^2$, $k = 78400$ gives
$(a, p, q, r, s) = (40353600, 8743, 1151, 8057, 1249)$. -/
theorem simultaneousSqDiff_example_six :
    let N : ℕ := 6
    let x : ℚ := (5 / 2) ^ 2
    let y₁ : ℚ := 35 / 8
    let z : ℚ := (1201 / 140) ^ 2
    let y₂ : ℚ := 1726556399 / 2744000
    let r : ℚ := 1201 / 56
    let k : ℚ := 78400
    let a : ℤ := 40353600
    let p : ℤ := 8743
    let q : ℤ := 1151
    let r_s : ℤ := 8057
    let s_s : ℤ := 1249
    IsFibonacciRational N x ∧
      IsFibonacciRational N z ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      r ^ 2 = x * z ∧
      (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
      (a : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (r_s : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))) ∧
      (s_s : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ))) ∧
      IsSimultaneousSqDiffSol a p q r_s s_s := by
  dsimp only
  rw [isFibonacciRational_iff, isFibonacciRational_iff, isNontrivialCongruentPoint_iff,
    isNontrivialCongruentPoint_iff, isSimultaneousSqDiffSol_iff]
  refine ⟨⟨⟨5 / 2, by norm_num⟩, ⟨7 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩⟩,
    ⟨⟨1201 / 140, by norm_num⟩, ⟨1249 / 140, by norm_num⟩, ⟨1151 / 140, by norm_num⟩⟩, ?_⟩
  norm_num

/-! ### 5. System Eq. (27) and Theorem 5 (Eq. (28)) -/

/-- Equivalence between Eq. (17) and Eq. (27) up to sign on $r s$:
$(p^2 + q^2)^2 - a^2 = (r^2 + s^2)^2$ and $(p^2 - q^2)^2 - a^2 = (r^2 - s^2)^2$ hold if and only if
$p^4 + q^4 - a^2 = r^4 + s^4$ and $p q = \pm r s$. -/
theorem simultaneousSqDiff_iff_biquadratic_pm (a p q r s : ℤ) :
    ((p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 + s ^ 2) ^ 2 ∧
      (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 - s ^ 2) ^ 2) ↔
    (p ^ 4 + q ^ 4 - a ^ 2 = r ^ 4 + s ^ 4 ∧ (p * q = r * s ∨ p * q = -(r * s))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hbq_2 : 2 * (p ^ 4 + q ^ 4 - a ^ 2) = 2 * (r ^ 4 + s ^ 4) := by
      linear_combination h1 + h2
    refine ⟨mul_left_cancel₀ two_ne_zero hbq_2, ?_⟩
    have hprod_4 : 4 * ((p * q - r * s) * (p * q + r * s)) = 0 := by
      linear_combination h1 - h2
    have hprod_sq : (p * q - r * s) * (p * q + r * s) = 0 :=
      (mul_eq_zero.mp hprod_4).resolve_left (by decide)
    rcases mul_eq_zero.mp hprod_sq with hsub | hadd
    · exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
  · rintro ⟨hbq, hpm⟩
    have hpq_sq : p ^ 2 * q ^ 2 = r ^ 2 * s ^ 2 := by
      rcases hpm with heq | heq
      · calc p ^ 2 * q ^ 2 = (p * q) ^ 2 := by ring
          _ = (r * s) ^ 2 := by rw [heq]
          _ = r ^ 2 * s ^ 2 := by ring
      · calc p ^ 2 * q ^ 2 = (p * q) ^ 2 := by ring
          _ = (-(r * s)) ^ 2 := by rw [heq]
          _ = r ^ 2 * s ^ 2 := by ring
    refine ⟨by linear_combination hbq + 2 * hpq_sq, by linear_combination hbq - 2 * hpq_sq⟩

/-- System Eq. (27) ($p^4 + q^4 - a^2 = r^4 + s^4$ and $p q = r s$) implies
Eq. (17). -/
theorem simultaneousSqDiff_of_biquadratic_eq {a p q r s : ℤ}
    (hbq : p ^ 4 + q ^ 4 - a ^ 2 = r ^ 4 + s ^ 4) (hprod : p * q = r * s) :
    (p ^ 2 + q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 + s ^ 2) ^ 2 ∧
      (p ^ 2 - q ^ 2) ^ 2 - a ^ 2 = (r ^ 2 - s ^ 2) ^ 2 :=
  (simultaneousSqDiff_iff_biquadratic_pm a p q r s).mpr ⟨hbq, Or.inl hprod⟩

/-- Theorem 5 (Eq. (28) repaired to $r^4 + s^4$, sufficiency): formulas Eq. (26)
with matching sign choice $p q = r_s s_s$ solve $p^4 + q^4 - a^2 = r_s^4 + s_s^4$ and
$p q = r_s s_s$. -/
theorem biquadratic_with_prod_eq_of_congruentPair {N : ℕ} (hN : 0 < N) {x y₁ z y₂ r k : ℚ}
    (hx : IsNontrivialCongruentPoint N x y₁) (hz : IsNontrivialCongruentPoint N z y₂)
    (hxz_ne : x ≠ z) (hr : r ≠ 0) (hr_sq : r ^ 2 = x * z) (hk : k ≠ 0)
    {a p q r_s s_s : ℤ}
    (hp_eq : (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))))
    (hq_eq : (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))))
    (ha_eq : (a : ℚ) = k * (4 * (N : ℚ) * r))
    (hr_eq : (r_s : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))))
    (hs_eq : (s_s : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ))))
    (hsign : 0 ≤ (p * q) * (r_s * s_s)) :
    a * p * q * r_s * s_s ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧ r_s ^ 2 ≠ s_s ^ 2 ∧
      p ^ 4 + q ^ 4 - a ^ 2 = r_s ^ 4 + s_s ^ 4 ∧ p * q = r_s * s_s := by
  obtain ⟨hsim, _⟩ := simultaneousSqDiff_of_congruentPair hN hx hz hxz_ne hr hr_sq hk
    hp_eq hq_eq ha_eq hr_eq hs_eq
  obtain ⟨hne, hpq, hrs, h1, h2⟩ := isSimultaneousSqDiffSol_iff.mp hsim
  obtain ⟨hbq, hpm⟩ := (simultaneousSqDiff_iff_biquadratic_pm a p q r_s s_s).mp ⟨h1, h2⟩
  refine ⟨hne, hpq, hrs, hbq, ?_⟩
  rcases hpm with heq | heq
  · exact heq
  · exfalso
    rw [heq] at hsign
    have hrs_ne : r_s * s_s ≠ 0 := by
      intro h0
      have : a * p * q * r_s * s_s = 0 := by linear_combination a * p * q * h0
      exact hne this
    have hpos : 0 < (r_s * s_s) ^ 2 := sq_pos_of_ne_zero hrs_ne
    nlinarith

/-- Theorem 5 (Eq. (28) repaired to $r^4 + s^4$, necessity): every nontrivial integer
solution of $p^4 + q^4 - a^2 = r_s^4 + s_s^4$ with $p q = r_s s_s$ and $q^2 < p^2$ arises from
Eq. (26). -/
theorem exists_congruentPair_of_biquadratic_with_prod_eq {a p q r_s s_s : ℤ}
    (hne : a * p * q * r_s * s_s ≠ 0) (hq_lt_p : q ^ 2 < p ^ 2) (hrs : r_s ^ 2 ≠ s_s ^ 2)
    (hbq : p ^ 4 + q ^ 4 - a ^ 2 = r_s ^ 4 + s_s ^ 4) (hprod : p * q = r_s * s_s) :
    ∃ (N : ℕ) (x y₁ z y₂ r k : ℚ),
      0 < N ∧ Squarefree N ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ≠ 0 ∧ r ^ 2 = x * z ∧ k ≠ 0 ∧
      (p : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z + (N : ℚ))) ∧
      (q : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z - (N : ℚ))) ∧
      (a : ℚ) = k * (4 * (N : ℚ) * r) ∧
      (r_s : ℚ) ^ 2 = k * ((x + (N : ℚ)) * (z - (N : ℚ))) ∧
      (s_s : ℚ) ^ 2 = k * ((x - (N : ℚ)) * (z + (N : ℚ))) := by
  obtain ⟨h1, h2⟩ := simultaneousSqDiff_of_biquadratic_eq hbq hprod
  exact exists_congruentPair_of_simultaneousSqDiff ⟨hne, hq_lt_p.ne', hrs, h1, h2⟩ hq_lt_p

/-- Counterexample to the literal printed exponent in Theorem 5 (Eq. (28), line 813):
$(p, q, r, s, a) = (8, 3, 1, 24, 60)$ satisfies $p q = r s = 24$ and
$p^4 + q^4 - a^2 = r^4 + s^2 = 577$, whereas $r^4 + s^4 = 331777 \neq 577$. -/
theorem biquadratic_literal_exponent_counterexample :
    let p : ℤ := 8
    let q : ℤ := 3
    let r : ℤ := 1
    let s : ℤ := 24
    let a : ℤ := 60
    a * p * q * r * s ≠ 0 ∧ p ^ 2 ≠ q ^ 2 ∧ r ^ 2 ≠ s ^ 2 ∧
      p * q = r * s ∧
      p ^ 4 + q ^ 4 - a ^ 2 = r ^ 4 + s ^ 2 ∧
      p ^ 4 + q ^ 4 - a ^ 2 ≠ r ^ 4 + s ^ 4 := by
  norm_num

/-- Dickson's three equal sums of biquadratic identities (Section 5, lines 824–828), giving
solutions of $p^4 + q^4 - a^2 = r^4 + s^4$ without $p q = r s$. -/
theorem dickson_biquadratic_sum_identities :
    (7 : ℤ) ^ 4 + 28 ^ 4 = 3 ^ 4 + 20 ^ 4 + 26 ^ 4 ∧
    (7 : ℤ) ^ 4 + 28 ^ 4 - 20 ^ 2 ^ 2 = 3 ^ 4 + 26 ^ 4 ∧
    (7 : ℤ) * 28 ≠ 3 * 26 ∧
    (51 : ℤ) ^ 4 + 76 ^ 4 = 5 ^ 4 + 42 ^ 4 + 78 ^ 4 ∧
    (51 : ℤ) ^ 4 + 76 ^ 4 - 42 ^ 2 ^ 2 = 5 ^ 4 + 78 ^ 4 ∧
    (51 : ℤ) * 76 ≠ 5 * 78 ∧
    (37 : ℤ) ^ 4 + 38 ^ 4 = 25 ^ 4 + 26 ^ 4 + 42 ^ 4 ∧
    (37 : ℤ) ^ 4 + 38 ^ 4 - 26 ^ 2 ^ 2 = 25 ^ 4 + 42 ^ 4 ∧
    (37 : ℤ) * 38 ≠ 25 * 42 := by
  norm_num

/-- Section 5 Numerical Examples for Eq. (27) (lines 836–837). -/
theorem biquadratic_numerical_examples :
    ((735 : ℤ) ^ 4 + 155 ^ 4 - 492000 ^ 2 = 465 ^ 4 + 245 ^ 4 ∧
      (735 : ℤ) * 155 = 465 * 245) ∧
    ((8743 : ℤ) ^ 4 + 1151 ^ 4 - 40353600 ^ 2 = 8057 ^ 4 + 1249 ^ 4 ∧
      (8743 : ℤ) * 1151 = 8057 * 1249) := by
  norm_num

end Papers.arxiv_1504_04584

end
