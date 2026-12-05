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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Squarefree
import TauCeti.Data.Rat.SquarefreePart

/-!
# Congruent Number Curve, Fibonacci Solutions, and Rational Curve Lifts

Foundational definitions and Section 1 results for Mamuka Meskhishvili,
"Diophantine Equations and Congruent Number Equation Solutions" (`arXiv:1504.04584v1`):

1. **Congruent number curve $C_N$**: `IsCongruentCurvePoint` and `IsNontrivialCongruentPoint`
   characterize rational points $(x, y)$ on `WeierstrassCurve.shortCurve (-(N : ℚ) ^ 2) 0`
   ($y^2 = x^3 - N^2 x$) with $y \neq 0$, together with sign/non-vanishing invariants
   ($x \notin \{0, N, -N\}$, $x + z \neq 0$, $x z \neq N^2$) for pairs of nontrivial points.
2. **Fibonacci conditions and right triangles of area $N$**: `IsFibonacciRational` captures
   $x = \square$, $x + N = \square$, $x - N = \square$ in $\mathbb{Q}$ (Eq. (2)), proved
   equivalent (for $N > 0$) to rational right triangles $(a, b, c)$ of area $N$ with $a < b$ and
   real square-root formulas $a = \sqrt{x + N} - \sqrt{x - N}$, $b = \sqrt{x + N} + \sqrt{x - N}$,
   $c = 2\sqrt{x}$ (Eq. (1)), verified on Fibonacci's example $N = 5, x = (41/12)^2$, and
   accompanied by the arithmetic properties $x = (L/K)^2$, $2 \mid K$, and $\gcd(L, N) = 1$
   for reduced fractions and square-free $N > 0$ (with sharpness witness at non-square-free
   $N = 24, x = 25$).
3. **Tangent and secant intersections on $C_N$**: `tangentSecondPoint` and `secantThirdPoint`
   give the third intersection points of tangent and secant lines with $C_N$, showing that the
   tangent abscissa $((x^2 + N^2)/(2 y))^2$ satisfies `IsFibonacciRational` and noting the
   ordinate sign discrepancy in Section 1 of `arXiv:1504.04584v1` at $(N, x, y) = (5, -4, 6)$.
4. **Square-free congruent curve lift**: `exists_congruentCurve_pair_of_mul_sub_sq` lifts any
   rational parameters $(u, v)$ with $u v = \square$ and $u v (u^2 - 1)(v^2 - 1) = \square > 0$ to
   a square-free congruent number $N > 0$ and two distinct nontrivial rational points on $C_N$.

## Main declarations

- `Papers.arxiv_1504_04584.IsCongruentCurvePoint`,
  `Papers.arxiv_1504_04584.IsNontrivialCongruentPoint`,
  `Papers.arxiv_1504_04584.IsNontrivialCongruentPoint.add_ne_zero`,
  `Papers.arxiv_1504_04584.IsNontrivialCongruentPoint.mul_ne_sq`.
- `Papers.arxiv_1504_04584.IsFibonacciRational`,
  `Papers.arxiv_1504_04584.isFibonacciRational_iff_exists_rightTriangle`,
  `Papers.arxiv_1504_04584.isFibonacciRational_five_fortyOne_twelfth`,
  `Papers.arxiv_1504_04584.IsFibonacciRational.coprime_representation_props`.
- `Papers.arxiv_1504_04584.tangentSecondPoint`,
  `Papers.arxiv_1504_04584.tangentSecondPoint_spec`,
  `Papers.arxiv_1504_04584.IsNontrivialCongruentPoint.isFibonacciRational_tangent_fst`,
  `Papers.arxiv_1504_04584.secantThirdPoint`,
  `Papers.arxiv_1504_04584.secantThirdPoint_spec`.
- `Papers.arxiv_1504_04584.exists_congruentCurve_pair_of_mul_sub_sq`.

## Source correspondence

`main.tex` (`arXiv:1504.04584v1`, Section 1, lines 70–130):

- Equation (1) (lines 84–90): `isFibonacciRational_iff_exists_rightTriangle`,
  `IsFibonacciRational.real_sqrt_triangle_sides`.
- Equation (2) (lines 98–100): `IsFibonacciRational`,
  `isFibonacciRational_five_fortyOne_twelfth`.
- Fibonacci solution properties (lines 111–118):
  `IsFibonacciRational.coprime_representation_props`,
  `not_even_den_fibonacci_twentyFour_twentyFive`.
- Tangent and secant constructions (lines 120–127): `tangentSecondPoint`,
  `tangentSecondPoint_spec`, `IsNontrivialCongruentPoint.isFibonacciRational_tangent_fst`,
  `secantThirdPoint`, `secantThirdPoint_spec`, `tangent_sign_counterexample_five`.

## Formalization notes

1. In Section 1 (line 123), the ordinate of the second intersection point of the tangent line at
   $(x, y)$ with $C_N$ is printed with the opposite sign (giving the ordinate of $2P$ in the
   elliptic curve group law rather than the collinear point $-2P$ on the tangent line); see
   `tangentSecondPoint_spec` and `tangent_sign_counterexample_five`.
2. On lines 111–118, the divisibility and coprimality properties $2 \mid K$ and $\gcd(L, N) = 1$
   require reduced fraction $\gcd(L, K) = 1$ and square-free $N$ (as assumed in Section 5,
   line 708); see `not_even_den_fibonacci_twentyFour_twentyFive`.
-/

public section

namespace Papers.arxiv_1504_04584

/-! ### 1. Rational Points on the Congruent Number Curve $C_N : y^2 = x^3 - N^2 x$ -/

/-- Predicate asserting that $(x, y) \in \mathbb{Q}^2$ lies on the congruent number curve
$C_N : y^2 = x^3 - N^2 x$. -/
@[expose] def IsCongruentCurvePoint (N : ℕ) (x y : ℚ) : Prop :=
  (WeierstrassCurve.shortCurve (-(N : ℚ) ^ 2) 0).toAffine.Equation x y

/-- Defining formula for `IsCongruentCurvePoint`. -/
theorem isCongruentCurvePoint_def (N : ℕ) (x y : ℚ) :
    IsCongruentCurvePoint N x y =
      (WeierstrassCurve.shortCurve (-(N : ℚ) ^ 2) 0).toAffine.Equation x y :=
  rfl

@[simp, grind =]
theorem isCongruentCurvePoint_iff {N : ℕ} {x y : ℚ} :
    IsCongruentCurvePoint N x y ↔ y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x := by
  rw [isCongruentCurvePoint_def, WeierstrassCurve.shortCurve_equation_iff]
  simp [sub_eq_add_neg]

/-- Predicate asserting that $(x, y) \in \mathbb{Q}^2$ is a nontrivial rational point on $C_N$,
namely $y^2 = x^3 - N^2 x$ with $y \neq 0$. -/
@[expose] def IsNontrivialCongruentPoint (N : ℕ) (x y : ℚ) : Prop :=
  IsCongruentCurvePoint N x y ∧ y ≠ 0

/-- Defining formula for `IsNontrivialCongruentPoint`. -/
theorem isNontrivialCongruentPoint_def (N : ℕ) (x y : ℚ) :
    IsNontrivialCongruentPoint N x y = (IsCongruentCurvePoint N x y ∧ y ≠ 0) :=
  rfl

@[simp, grind =]
theorem isNontrivialCongruentPoint_iff {N : ℕ} {x y : ℚ} :
    IsNontrivialCongruentPoint N x y ↔ y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x ∧ y ≠ 0 := by
  rw [isNontrivialCongruentPoint_def, isCongruentCurvePoint_iff]

section CurvePointInvariants

variable {N : ℕ} {x y z w : ℚ}

/-- A nontrivial point $(x, y)$ on $C_N$ has $x \neq 0$. -/
theorem IsNontrivialCongruentPoint.x_ne_zero (h : IsNontrivialCongruentPoint N x y) : x ≠ 0 := by
  rintro rfl
  obtain ⟨heq, hy⟩ := isNontrivialCongruentPoint_iff.mp h
  have : y ^ 2 = 0 := by linear_combination heq
  exact hy (sq_eq_zero_iff.mp this)

/-- A nontrivial point $(x, y)$ on $C_N$ has $x \neq N$. -/
theorem IsNontrivialCongruentPoint.x_ne_natCast (h : IsNontrivialCongruentPoint N x y) :
    x ≠ (N : ℚ) := by
  rintro rfl
  obtain ⟨heq, hy⟩ := isNontrivialCongruentPoint_iff.mp h
  have : y ^ 2 = 0 := by linear_combination heq
  exact hy (sq_eq_zero_iff.mp this)

/-- A nontrivial point $(x, y)$ on $C_N$ has $x \neq -N$. -/
theorem IsNontrivialCongruentPoint.x_ne_neg_natCast (h : IsNontrivialCongruentPoint N x y) :
    x ≠ -(N : ℚ) := by
  rintro rfl
  obtain ⟨heq, hy⟩ := isNontrivialCongruentPoint_iff.mp h
  have : y ^ 2 = 0 := by linear_combination heq
  exact hy (sq_eq_zero_iff.mp this)

/-- Two nontrivial rational points $(x, y)$ and $(z, w)$ on $C_N$ satisfy $x + z \neq 0$. -/
theorem IsNontrivialCongruentPoint.add_ne_zero (hx : IsNontrivialCongruentPoint N x y)
    (hz : IsNontrivialCongruentPoint N z w) : x + z ≠ 0 := by
  intro hsum
  have hz_eq : z = -x := eq_neg_of_add_eq_zero_right hsum
  obtain ⟨heqx, hy⟩ := isNontrivialCongruentPoint_iff.mp hx
  obtain ⟨heqz, _⟩ := isNontrivialCongruentPoint_iff.mp hz
  rw [hz_eq] at heqz
  have hy_sum : y ^ 2 + w ^ 2 = 0 := by linear_combination heqx + heqz
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hw2_nonneg : 0 ≤ w ^ 2 := sq_nonneg w
  linarith

/-- Two nontrivial rational points $(x, y)$ and $(z, w)$ on $C_N$ satisfy $x z \neq N^2$. -/
theorem IsNontrivialCongruentPoint.mul_ne_sq (hx : IsNontrivialCongruentPoint N x y)
    (hz : IsNontrivialCongruentPoint N z w) : x * z ≠ (N : ℚ) ^ 2 := by
  intro hmul
  obtain ⟨heqx, hy⟩ := isNontrivialCongruentPoint_iff.mp hx
  obtain ⟨heqz, _⟩ := isNontrivialCongruentPoint_iff.mp hz
  have hx0 : x ≠ 0 := hx.x_ne_zero
  have hz_eq : z = (N : ℚ) ^ 2 / x := eq_div_of_mul_eq hx0 (mul_comm z x ▸ hmul)
  rw [hz_eq] at heqz
  have hrel : x ^ 4 * w ^ 2 + (N : ℚ) ^ 4 * y ^ 2 = 0 := by
    have hclear : x ^ 3 * w ^ 2 = (N : ℚ) ^ 6 - (N : ℚ) ^ 4 * x ^ 2 := by
      field_simp [hx0] at heqz
      linear_combination heqz
    linear_combination x * hclear + (N : ℚ) ^ 4 * heqx
  have hterm1 : 0 ≤ x ^ 4 * w ^ 2 := by positivity
  have hN0 : (N : ℚ) ≠ 0 := by
    intro hN
    rw [hN, zero_pow two_ne_zero, zero_div] at hz_eq
    exact hz.x_ne_zero hz_eq
  have hterm2 : 0 < (N : ℚ) ^ 4 * y ^ 2 := by positivity
  linarith

end CurvePointInvariants

/-! ### 2. Fibonacci Conditions and Rational Right Triangles of Area $N$ -/

/-- Fibonacci conditions (Eq. (2)): $x$, $x + N$, and $x - N$ are all rational squares. -/
@[expose] def IsFibonacciRational (N : ℕ) (x : ℚ) : Prop :=
  IsSquare x ∧ IsSquare (x + (N : ℚ)) ∧ IsSquare (x - (N : ℚ))

/-- Defining formula for `IsFibonacciRational`. -/
theorem isFibonacciRational_def (N : ℕ) (x : ℚ) :
    IsFibonacciRational N x = (IsSquare x ∧ IsSquare (x + (N : ℚ)) ∧ IsSquare (x - (N : ℚ))) :=
  rfl

@[simp, grind =]
theorem isFibonacciRational_iff {N : ℕ} {x : ℚ} :
    IsFibonacciRational N x ↔ IsSquare x ∧ IsSquare (x + (N : ℚ)) ∧ IsSquare (x - (N : ℚ)) :=
  Iff.rfl

private lemma rat_isSquare_nonneg {q : ℚ} (hq : IsSquare q) : 0 ≤ q := by
  rcases hq with ⟨r, rfl⟩
  exact mul_self_nonneg r

private lemma exists_pos_sq_rat {q : ℚ} (hq_pos : 0 < q) (hq : IsSquare q) :
    ∃ r : ℚ, 0 < r ∧ q = r ^ 2 := by
  rcases hq with ⟨r, rfl⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hq_pos
  refine ⟨|r|, abs_pos.mpr hr, ?_⟩
  rw [sq_abs, sq]

/-- Equations (1) and (2): for $N > 0$, a rational number $x$ satisfies the Fibonacci conditions
if and only if $x = (c/2)^2$ for a rational right triangle $(a, b, c)$ of area $N$ with $a < b$. -/
theorem isFibonacciRational_iff_exists_rightTriangle {N : ℕ} (hN : 0 < N) (x : ℚ) :
    IsFibonacciRational N x ↔
      ∃ a b c : ℚ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (N : ℚ) ∧
          a < b ∧ x = (c / 2) ^ 2 := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hadd, hsub⟩
    have hx_ge_N : (N : ℚ) ≤ x := sub_nonneg.mp (rat_isSquare_nonneg hsub)
    obtain ⟨u, hu, hxu⟩ := exists_pos_sq_rat (lt_of_lt_of_le hNq hx_ge_N) hx
    obtain ⟨v, hv, hxv⟩ := exists_pos_sq_rat (by linarith) hadd
    obtain ⟨w, hw, hxw⟩ := exists_pos_sq_rat (by
      have hne : x - (N : ℚ) ≠ 0 := by
        intro h0
        have hv2 : v ^ 2 = 2 * (N : ℚ) := by linear_combination -hxv + h0
        have hu2 : u ^ 2 = (N : ℚ) := by linear_combination -hxu + h0
        have h4 : (u * v) ^ 2 = 2 * (N : ℚ) ^ 2 := by
          linear_combination u ^ 2 * hv2 + 2 * (N : ℚ) * hu2
        have hsq2 : IsSquare ((2 : ℤ) : ℚ) := ⟨u * v / (N : ℚ), by
          have hNq0 : (N : ℚ) ≠ 0 := hNq.ne'
          push_cast
          field_simp [hNq0]
          linear_combination -h4⟩
        exact not_isSquare_intCast_of_squarefree_of_ne_one
          (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree (by decide) hsq2
      exact lt_of_le_of_ne (rat_isSquare_nonneg hsub) hne.symm) hsub
    have hvw : v ^ 2 - w ^ 2 = 2 * (N : ℚ) := by linear_combination -hxv + hxw
    have hvw_sum : v ^ 2 + w ^ 2 = 2 * u ^ 2 := by linear_combination -hxv - hxw + 2 * hxu
    refine ⟨v - w, v + w, 2 * u, ?_, by positivity, by positivity, ?_, ?_, by linarith, ?_⟩
    · have hlt : w < v := by nlinarith
      linarith
    · linear_combination 2 * hvw_sum
    · linear_combination hvw / 2
    · rw [hxu]
      ring
  · rintro ⟨a, b, c, _, _, _, hpyth, harea, _, rfl⟩
    rw [isFibonacciRational_iff]
    refine ⟨⟨c / 2, by ring⟩, ⟨(a + b) / 2, ?_⟩, ⟨(b - a) / 2, ?_⟩⟩
    · linear_combination -harea - hpyth / 4
    · linear_combination harea - hpyth / 4

/-- Real square-root side formulas (Eq. (1)) for a Fibonacci solution $x$ of $C_N$. -/
theorem IsFibonacciRational.real_sqrt_triangle_sides {N : ℕ} (hN : 0 < N) {x : ℚ}
    (hx : IsFibonacciRational N x) :
    ∃ a b c : ℚ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (N : ℚ) ∧ a < b ∧
      (a : ℝ) = Real.sqrt ((x : ℝ) + N) - Real.sqrt ((x : ℝ) - N) ∧
      (b : ℝ) = Real.sqrt ((x : ℝ) + N) + Real.sqrt ((x : ℝ) - N) ∧
      (c : ℝ) = 2 * Real.sqrt (x : ℝ) := by
  obtain ⟨a, b, c, ha, hb, hc, hpyth, harea, hab, hxc⟩ :=
    (isFibonacciRational_iff_exists_rightTriangle hN x).mp hx
  have h1 : ((x : ℝ) + N) = (((a + b) / 2 : ℚ) : ℝ) ^ 2 := by
    have hq : x + (N : ℚ) = ((a + b) / 2) ^ 2 := by
      rw [hxc]; linear_combination -harea - hpyth / 4
    exact_mod_cast hq
  have h2 : ((x : ℝ) - N) = (((b - a) / 2 : ℚ) : ℝ) ^ 2 := by
    have hq : x - (N : ℚ) = ((b - a) / 2) ^ 2 := by
      rw [hxc]; linear_combination harea - hpyth / 4
    exact_mod_cast hq
  have hba_nonneg : (0 : ℝ) ≤ (((b - a) / 2 : ℚ) : ℝ) := by
    have : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hab)
    push_cast; linarith
  refine ⟨a, b, c, ha, hb, hc, hpyth, harea, hab, ?_, ?_, ?_⟩
  · rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq hba_nonneg]
    push_cast; ring
  · rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq hba_nonneg]
    push_cast; ring
  · have h0 : (x : ℝ) = ((c / 2 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hxc
    rw [h0, Real.sqrt_sq (by positivity)]
    push_cast; ring

/-- Fibonacci's classical solution $x = (41/12)^2$ for $N = 5$. -/
theorem isFibonacciRational_five_fortyOne_twelfth :
    IsFibonacciRational 5 ((41 / 12) ^ 2) := by
  rw [isFibonacciRational_iff]
  exact ⟨⟨41 / 12, by norm_num⟩, ⟨49 / 12, by norm_num⟩, ⟨31 / 12, by norm_num⟩⟩

private lemma mod_eight_sq_of_odd_nat {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  obtain ⟨t, ht⟩ := heven
  have hmul : (2 * k + 1) ^ 2 = 8 * t + 1 := by
    have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, ht]; ring
  omega

private lemma mod_eight_sq_int_cases (z : ℤ) :
    (z ^ 2) % 8 = 0 ∨ (z ^ 2) % 8 = 1 ∨ (z ^ 2) % 8 = 4 := by
  have hq : z = 8 * (z / 8) + z % 8 := (Int.mul_ediv_add_emod z 8).symm
  have hmod : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
      z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
  rcases hmod with h | h | h | h | h | h | h | h
  · left; rw [hq, h]; ring_nf; omega
  · right; left; rw [hq, h]; ring_nf; omega
  · right; right; rw [hq, h]; ring_nf; omega
  · right; left; rw [hq, h]; ring_nf; omega
  · left; rw [hq, h]; ring_nf; omega
  · right; left; rw [hq, h]; ring_nf; omega
  · right; right; rw [hq, h]; ring_nf; omega
  · right; left; rw [hq, h]; ring_nf; omega

/-- Arithmetic properties of a reduced Fibonacci solution $x = (L/K)^2$ when $N$ is square-free:
the reduced denominator $K = 2 M$ is even ($M > 0$) and $\gcd(L, N) = 1$. -/
theorem IsFibonacciRational.coprime_representation_props {N L K : ℕ}
    (hN_sf : Squarefree N) (hK : 0 < K) (hcop : Nat.Coprime L K)
    (hx : IsFibonacciRational N (((L : ℚ) / K) ^ 2)) :
    (∃ M : ℕ, 0 < M ∧ K = 2 * M) ∧ Nat.Coprime L N := by
  obtain ⟨_, hadd, hsub⟩ := isFibonacciRational_iff.mp hx
  have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hadd_int : IsSquare ((L : ℤ) ^ 2 + (N : ℤ) * (K : ℤ) ^ 2) := by
    rcases hadd with ⟨r, hr⟩
    refine Rat.isSquare_intCast_iff.mp ⟨r * K, ?_⟩
    push_cast; field_simp [hK_ne] at hr ⊢; linear_combination hr
  have hsub_int : IsSquare ((L : ℤ) ^ 2 - (N : ℤ) * (K : ℤ) ^ 2) := by
    rcases hsub with ⟨r, hr⟩
    refine Rat.isSquare_intCast_iff.mp ⟨r * K, ?_⟩
    push_cast; field_simp [hK_ne] at hr ⊢; linear_combination hr
  obtain ⟨A, hA⟩ := hadd_int
  obtain ⟨B, hB⟩ := hsub_int
  have hA_sq : A ^ 2 = (L : ℤ) ^ 2 + (N : ℤ) * (K : ℤ) ^ 2 := by linear_combination -hA
  have hB_sq : B ^ 2 = (L : ℤ) ^ 2 - (N : ℤ) * (K : ℤ) ^ 2 := by linear_combination -hB
  have hcop_LN : Nat.Coprime L N := by
    by_contra hnot
    obtain ⟨p, hp, hpL, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpL_z : (p : ℤ) ∣ (L : ℤ) := Int.natCast_dvd.mpr hpL
    have hpN_z : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd.mpr hpN
    have hpA2 : (p : ℤ) ∣ A ^ 2 := by
      rw [hA_sq]; exact dvd_add (dvd_pow hpL_z two_ne_zero) (dvd_mul_of_dvd_left hpN_z _)
    have hpA : (p : ℤ) ∣ A := hp_int.dvd_of_dvd_pow hpA2
    have hp2_NK2 : (p : ℤ) ^ 2 ∣ (N : ℤ) * (K : ℤ) ^ 2 := by
      have hdiff : (N : ℤ) * (K : ℤ) ^ 2 = A ^ 2 - (L : ℤ) ^ 2 := by linear_combination -hA_sq
      rw [hdiff]
      exact dvd_sub (pow_dvd_pow_of_dvd hpA 2) (pow_dvd_pow_of_dvd hpL_z 2)
    have hp2_nat : p ^ 2 ∣ N * K ^ 2 := by exact_mod_cast hp2_NK2
    have hcop_pK : Nat.Coprime p K :=
      hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpL hd)
    have hp2_N : p ^ 2 ∣ N := (hcop_pK.pow 2 2).dvd_of_dvd_mul_right hp2_nat
    exact hp.not_isUnit (hN_sf p (by simpa [sq] using hp2_N))
  have hK_even : 2 ∣ K := by
    by_contra hK_not_even
    have hK_odd : K % 2 = 1 := by omega
    have hL_odd : L % 2 = 1 := by
      by_contra hL_not_odd
      have hL_even : L % 2 = 0 := by omega
      have hN_odd : N % 2 = 1 := by
        by_contra hN_not_odd
        exact Nat.prime_two.not_dvd_one
          (hcop_LN ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hL_even)
            (Nat.dvd_of_mod_eq_zero (by omega)))
      have hL4 : ((L : ℤ) ^ 2) % 4 = 0 := by
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hL_even
        have hm' : (L : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
        rw [hm', show (2 * (m : ℤ)) ^ 2 = 4 * (m : ℤ) ^ 2 by ring, Int.mul_emod_right]
      have hK4 : ((K : ℤ) ^ 2) % 4 = 1 := by
        have hK8 : K ^ 2 % 8 = 1 := mod_eight_sq_of_odd_nat hK_odd
        exact_mod_cast (show K ^ 2 % 4 = 1 by omega)
      have hNK4 : ((N : ℤ) * (K : ℤ) ^ 2) % 4 = (N : ℤ) % 4 := by
        rw [Int.mul_emod, hK4, mul_one, Int.emod_emod]
      have hsq4 : ∀ z : ℤ, (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
        intro z
        have h8 := mod_eight_sq_int_cases z
        omega
      have hA4 := hsq4 A
      have hB4 := hsq4 B
      rw [hA_sq] at hA4
      rw [hB_sq] at hB4
      omega
    have hL8_z : ((L : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast mod_eight_sq_of_odd_nat hL_odd
    have hK8_z : ((K : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast mod_eight_sq_of_odd_nat hK_odd
    have hA8 := mod_eight_sq_int_cases A
    have hB8 := mod_eight_sq_int_cases B
    rw [hA_sq] at hA8
    rw [hB_sq] at hB8
    have hNK8 : ((N : ℤ) * (K : ℤ) ^ 2) % 8 = (N : ℤ) % 8 := by
      rw [Int.mul_emod, hK8_z, mul_one, Int.emod_emod]
    have hN8_zero : (N : ℤ) % 8 = 0 := by omega
    have h8_dvd_N : 8 ∣ N := by
      have : (8 : ℤ) ∣ (N : ℤ) := Int.dvd_of_emod_eq_zero hN8_zero
      exact_mod_cast this
    have h4_dvd_N : 2 * 2 ∣ N := dvd_trans (by decide : 2 * 2 ∣ 8) h8_dvd_N
    exact Nat.prime_two.not_isUnit (hN_sf 2 h4_dvd_N)
  obtain ⟨M, rfl⟩ := hK_even
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hK
  exact ⟨⟨M, hM, rfl⟩, hcop_LN⟩

/-- Sharpness witness: when $N = 24$ is not square-free, $x = 25 = (5/1)^2$ is a Fibonacci solution
with odd reduced denominator $K = 1$. -/
theorem not_even_den_fibonacci_twentyFour_twentyFive :
    IsFibonacciRational 24 (((5 : ℚ) / 1) ^ 2) := by
  rw [isFibonacciRational_iff]
  exact ⟨⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-! ### 3. Tangent and Secant Intersections on $C_N$ -/

/-- Second intersection point of the tangent line at $(x, y)$ with $C_N : y^2 = x^3 - N^2 x$:
$$\left(\left(\frac{x^2 + N^2}{2 y}\right)^2,\;
-\frac{(x^2 + N^2)(x^4 + N^4 - 6 x^2 N^2)}{8 y^3}\right).$$ -/
@[expose] def tangentSecondPoint (N : ℕ) (x y : ℚ) : ℚ × ℚ :=
  (((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2,
    -((x ^ 2 + (N : ℚ) ^ 2) * (x ^ 4 + (N : ℚ) ^ 4 - 6 * x ^ 2 * (N : ℚ) ^ 2)) / (8 * y ^ 3))

/-- Defining formula for `tangentSecondPoint`. -/
theorem tangentSecondPoint_def (N : ℕ) (x y : ℚ) :
    tangentSecondPoint N x y =
      (((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2,
        -((x ^ 2 + (N : ℚ) ^ 2) * (x ^ 4 + (N : ℚ) ^ 4 - 6 * x ^ 2 * (N : ℚ) ^ 2)) / (8 * y ^ 3)) :=
  rfl

/-- `tangentSecondPoint N x y` lies on both $C_N$ and the tangent line at $(x, y)$. -/
theorem tangentSecondPoint_spec {N : ℕ} {x y : ℚ} (h : IsNontrivialCongruentPoint N x y) :
    IsCongruentCurvePoint N (tangentSecondPoint N x y).1 (tangentSecondPoint N x y).2 ∧
      (tangentSecondPoint N x y).2 - y =
        ((3 * x ^ 2 - (N : ℚ) ^ 2) / (2 * y)) * ((tangentSecondPoint N x y).1 - x) := by
  obtain ⟨heq, hy⟩ := isNontrivialCongruentPoint_iff.mp h
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have h8y : 8 * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
  rw [tangentSecondPoint_def, isCongruentCurvePoint_iff]
  dsimp only
  refine ⟨?_, ?_⟩
  · field_simp [h2y, h8y]
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
    ring
  · field_simp [h2y, h8y]
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, heq]
    ring

/-- For any nontrivial point $(x, y)$ on $C_N$, the tangent intersection abscissa
$x' = ((x^2 + N^2)/(2 y))^2$ satisfies the Fibonacci conditions `IsFibonacciRational N x'`. -/
theorem IsNontrivialCongruentPoint.isFibonacciRational_tangent_fst {N : ℕ} {x y : ℚ}
    (h : IsNontrivialCongruentPoint N x y) :
    IsFibonacciRational N (tangentSecondPoint N x y).1 := by
  obtain ⟨heq, hy⟩ := isNontrivialCongruentPoint_iff.mp h
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [tangentSecondPoint_def, isFibonacciRational_iff]
  dsimp only
  refine ⟨⟨(x ^ 2 + (N : ℚ) ^ 2) / (2 * y), by ring⟩,
    ⟨(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y), ?_⟩,
    ⟨(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y), ?_⟩⟩
  · field_simp [h2y]; linear_combination 4 * (N : ℚ) * heq
  · field_simp [h2y]; linear_combination -4 * (N : ℚ) * heq

/-- Third intersection point of the secant line through distinct points $(x_1, y_1)$ and
$(x_2, y_2)$ ($x_1 \neq x_2$) with $C_N : y^2 = x^3 - N^2 x$. -/
@[expose] def secantThirdPoint (x₁ y₁ x₂ y₂ : ℚ) : ℚ × ℚ :=
  (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂,
    y₁ + ((y₂ - y₁) / (x₂ - x₁)) * (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ - x₁))

/-- Defining formula for `secantThirdPoint`. -/
theorem secantThirdPoint_def (x₁ y₁ x₂ y₂ : ℚ) :
    secantThirdPoint x₁ y₁ x₂ y₂ =
      (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂,
        y₁ + ((y₂ - y₁) / (x₂ - x₁)) * (((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂ - x₁)) :=
  rfl

/-- `secantThirdPoint x₁ y₁ x₂ y₂` lies on $C_N$ and on the secant line through $(x_1, y_1)$ and
$(x_2, y_2)$. -/
theorem secantThirdPoint_spec {N : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h₁ : IsCongruentCurvePoint N x₁ y₁)
    (h₂ : IsCongruentCurvePoint N x₂ y₂) (hne : x₁ ≠ x₂) :
    IsCongruentCurvePoint N (secantThirdPoint x₁ y₁ x₂ y₂).1 (secantThirdPoint x₁ y₁ x₂ y₂).2 ∧
      (secantThirdPoint x₁ y₁ x₂ y₂).2 - y₁ =
        ((y₂ - y₁) / (x₂ - x₁)) * ((secantThirdPoint x₁ y₁ x₂ y₂).1 - x₁) := by
  have heq₁ := isCongruentCurvePoint_iff.mp h₁
  have heq₂ := isCongruentCurvePoint_iff.mp h₂
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [secantThirdPoint_def, isCongruentCurvePoint_iff]
  dsimp only
  refine ⟨?_, by ring⟩
  set lam : ℚ := (y₂ - y₁) / (x₂ - x₁)
  set x₃ : ℚ := lam ^ 2 - x₁ - x₂
  have hlam : lam * (x₂ - x₁) = y₂ - y₁ := div_mul_cancel₀ _ hdx
  have hdiff : (y₂ - y₁) * (y₂ + y₁) =
      (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 - (N : ℚ) ^ 2) := by
    linear_combination heq₂ - heq₁
  have hquad : x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 - (N : ℚ) ^ 2 = lam * (y₂ + y₁) := by
    apply mul_left_cancel₀ hdx
    calc (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 - (N : ℚ) ^ 2)
        = (y₂ - y₁) * (y₂ + y₁) := hdiff.symm
      _ = (x₂ - x₁) * (lam * (y₂ + y₁)) := by linear_combination (y₂ + y₁) * hlam.symm
  have hcub : x₃ ^ 3 - (N : ℚ) ^ 2 * x₃ - (x₁ ^ 3 - (N : ℚ) ^ 2 * x₁) =
      (x₃ - x₁) * ((x₃ - x₂) * lam ^ 2 + lam * (y₂ + y₁)) := by
    rw [← hquad]
    dsimp only [x₃]
    ring
  have hline_sq : (y₁ + lam * (x₃ - x₁)) ^ 2 - y₁ ^ 2 =
      (x₃ - x₁) * ((x₃ - x₂) * lam ^ 2 + lam * (y₂ + y₁)) := by
    have hzero : 2 * y₁ + lam * (x₃ - x₁) - ((x₃ - x₂) * lam + (y₂ + y₁)) = 0 := by
      dsimp only [lam, x₃]
      field_simp [hdx]
      ring
    linear_combination (x₃ - x₁) * lam * hzero
  linear_combination heq₁ + hline_sq - hcub

/-- Counterexample to the ordinate sign in Section 1 (line 123) at $N = 5, (x, y) = (-4, 6)$: the
point with $+$ sign lies on $C_5$ (it is $2P$) rather than on the tangent line at $(-4, 6)$. -/
theorem tangent_sign_counterexample_five :
    let x : ℚ := -4
    let y : ℚ := 6
    let N : ℕ := 5
    let x₂ : ℚ := ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2
    let y_plus : ℚ :=
      ((x ^ 2 + (N : ℚ) ^ 2) * (x ^ 4 + (N : ℚ) ^ 4 - 6 * x ^ 2 * (N : ℚ) ^ 2)) / (8 * y ^ 3)
    IsNontrivialCongruentPoint N x y ∧
      IsCongruentCurvePoint N x₂ y_plus ∧
      y_plus - y ≠ ((3 * x ^ 2 - (N : ℚ) ^ 2) / (2 * y)) * (x₂ - x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNontrivialCongruentPoint_iff]; norm_num
  · rw [isCongruentCurvePoint_iff]; norm_num
  · norm_num

/-! ### 4. Square-Free Congruent Curve Lift from Rational Parameters -/

/-- Lifts rational parameters $u, v \in \mathbb{Q}^\times$ ($u \neq v$, $u^2 \neq 1$, $v^2 \neq 1$)
with $u v = r_0^2$ and $u v (u^2 - 1)(v^2 - 1) = w_0^2$ to a square-free congruent number
$N \in \mathbb{N}_{>0}$, two distinct nontrivial rational points $(x, y_1), (z, y_2)$ on $C_N$,
and $r \in \mathbb{Q} \setminus \{0\}$ such that $r^2 = x z$ and either
$(r / N, z / r) = (r_0, v / r_0)$ or $(r / N, z / r) = (r_0^{-1}, (v / r_0)^{-1})$. -/
theorem exists_congruentCurve_pair_of_mul_sub_sq {u v r₀ w₀ : ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv_ne : u ≠ v) (hu2 : u ^ 2 ≠ 1) (hv2 : v ^ 2 ≠ 1) (hr₀ : u * v = r₀ ^ 2)
    (hw₀ : u * v * (u ^ 2 - 1) * (v ^ 2 - 1) = w₀ ^ 2) :
    ∃ (N : ℕ) (x y₁ z y₂ r : ℚ),
      0 < N ∧ Squarefree N ∧
      IsNontrivialCongruentPoint N x y₁ ∧
      IsNontrivialCongruentPoint N z y₂ ∧
      x ≠ z ∧ r ≠ 0 ∧ r ^ 2 = x * z ∧
      (r / (N : ℚ) = r₀ ∧ z / r = v / r₀ ∨
        r / (N : ℚ) = r₀⁻¹ ∧ z / r = (v / r₀)⁻¹) := by
  have hu_cub : u * (u ^ 2 - 1) ≠ 0 := mul_ne_zero hu (sub_ne_zero.mpr hu2)
  have hv_cub : v * (v ^ 2 - 1) ≠ 0 := mul_ne_zero hv (sub_ne_zero.mpr hv2)
  have hr₀_ne : r₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hr₀
    exact mul_ne_zero hu hv hr₀
  have hw₀_ne : w₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hw₀
    have hprod_ne : u * v * (u ^ 2 - 1) * (v ^ 2 - 1) ≠ 0 := by
      have : u * (u ^ 2 - 1) * (v * (v ^ 2 - 1)) ≠ 0 := mul_ne_zero hu_cub hv_cub
      intro h0
      apply this
      linear_combination h0
    exact hprod_ne hw₀
  set d : ℤ := (u * (u ^ 2 - 1)).squarefreePart
  have hd_sf : Squarefree d := Rat.squarefree_squarefreePart hu_cub
  obtain ⟨c, hc, huc_eq_raw⟩ := Rat.exists_eq_squarefreePart_mul_sq hu_cub
  have huc_eq : u * (u ^ 2 - 1) = (d : ℚ) * c ^ 2 := huc_eq_raw
  set N : ℕ := d.natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hd_sf.ne_zero
  have hN_sf : Squarefree N := Int.squarefree_natAbs.mpr hd_sf
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  rcases lt_or_gt_of_ne hu_cub with hneg | hpos
  · have hd_neg : d < 0 := Rat.squarefreePart_neg_iff.mpr hneg
    have hd_cast : (d : ℚ) = -(N : ℚ) := by
      have h1 : d = -(N : ℤ) := by
        have habs : (N : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd_neg.le
        omega
      exact_mod_cast h1
    have h_inner : -(N : ℚ) * (u * (u ^ 2 - 1)) = (N : ℚ) ^ 2 * c ^ 2 := by
      rw [huc_eq, hd_cast]; ring
    refine ⟨N, (N : ℚ) / u, (N : ℚ) ^ 2 * c / u ^ 2, (N : ℚ) / v,
      (N : ℚ) ^ 2 * w₀ / ((N : ℚ) * c * v ^ 2), (N : ℚ) / r₀,
      hN_pos, hN_sf, ?_, ?_, ?_, div_ne_zero hNq hr₀_ne, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [isNontrivialCongruentPoint_iff]
      refine ⟨?_, div_ne_zero (by positivity) (pow_ne_zero 2 hu)⟩
      field_simp [hu]
      calc (N : ℚ) * c ^ 2
          = (N : ℚ)⁻¹ * ((N : ℚ) ^ 2 * c ^ 2) := by field_simp [hNq]
        _ = (N : ℚ)⁻¹ * (-(N : ℚ) * (u * (u ^ 2 - 1))) := by rw [← h_inner]
        _ = u * (1 - u ^ 2) := by field_simp [hNq]; ring
    · rw [isNontrivialCongruentPoint_iff]
      refine ⟨?_, div_ne_zero (by positivity) (mul_ne_zero (mul_ne_zero hNq hc) (pow_ne_zero 2 hv))⟩
      field_simp [hNq, hc, hv]
      calc w₀ ^ 2
          = u * v * (u ^ 2 - 1) * (v ^ 2 - 1) := hw₀.symm
        _ = (N : ℚ)⁻¹ * (-(N : ℚ) * (u * (u ^ 2 - 1))) * (-(v * (v ^ 2 - 1))) := by
            field_simp [hNq]
        _ = (N : ℚ)⁻¹ * ((N : ℚ) ^ 2 * c ^ 2) * (-(v * (v ^ 2 - 1))) := by rw [h_inner]
        _ = (N : ℚ) * c ^ 2 * v * (1 - v ^ 2) := by field_simp [hNq]; ring
    · intro heq
      apply huv_ne
      field_simp [hu, hv] at heq
      exact heq.symm
    · field_simp [hr₀_ne, hu, hv]; exact hr₀
    · field_simp [hNq, hr₀_ne]
    · field_simp [hNq, hr₀_ne, hv]
  · have hd_pos : 0 < d := Rat.squarefreePart_pos_iff.mpr hpos
    have hd_cast : (d : ℚ) = (N : ℚ) := by
      have h1 : d = (N : ℤ) := (Int.natAbs_of_nonneg hd_pos.le).symm
      exact_mod_cast h1
    have h_inner : (N : ℚ) * (u * (u ^ 2 - 1)) = (N : ℚ) ^ 2 * c ^ 2 := by
      rw [huc_eq, hd_cast]; ring
    refine ⟨N, (N : ℚ) * u, (N : ℚ) ^ 2 * c, (N : ℚ) * v,
      (N : ℚ) ^ 2 * w₀ / ((N : ℚ) * c), (N : ℚ) * r₀,
      hN_pos, hN_sf, ?_, ?_, ?_, mul_ne_zero hNq hr₀_ne, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [isNontrivialCongruentPoint_iff]
      refine ⟨?_, by positivity⟩
      have h1 : ((N : ℚ) * u) ^ 3 - (N : ℚ) ^ 2 * ((N : ℚ) * u) =
          (N : ℚ) ^ 3 * (u * (u ^ 2 - 1)) := by ring
      rw [h1, huc_eq, hd_cast]
      ring
    · rw [isNontrivialCongruentPoint_iff]
      refine ⟨?_, div_ne_zero (by positivity) (mul_ne_zero hNq hc)⟩
      have h1 : ((N : ℚ) * v) ^ 3 - (N : ℚ) ^ 2 * ((N : ℚ) * v) =
          (N : ℚ) ^ 3 * (v * (v ^ 2 - 1)) := by ring
      rw [h1]
      field_simp [hNq, hc]
      calc w₀ ^ 2
          = u * v * (u ^ 2 - 1) * (v ^ 2 - 1) := hw₀.symm
        _ = (N : ℚ)⁻¹ * ((N : ℚ) * (u * (u ^ 2 - 1))) * (v * (v ^ 2 - 1)) := by
            field_simp [hNq]
        _ = (N : ℚ)⁻¹ * ((N : ℚ) ^ 2 * c ^ 2) * (v * (v ^ 2 - 1)) := by rw [h_inner]
        _ = (N : ℚ) * c ^ 2 * v * (v ^ 2 - 1) := by field_simp [hNq]
    · intro heq
      apply huv_ne
      exact mul_left_cancel₀ hNq heq
    · calc ((N : ℚ) * r₀) ^ 2 = (N : ℚ) ^ 2 * r₀ ^ 2 := by ring
        _ = (N : ℚ) ^ 2 * (u * v) := by rw [hr₀]
        _ = (N : ℚ) * u * ((N : ℚ) * v) := by ring
    · field_simp [hNq]
    · field_simp [hNq, hr₀_ne]

end Papers.arxiv_1504_04584

end
