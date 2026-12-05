module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim,
   "Some identities of symmetry for q-Bernoulli polynomials under symmetric group of degree n",
   arXiv:1504.05499 (v1), https://arxiv.org/abs/1504.05499. Original paper copyright (c) 2015
   Dae San Kim, Taekyun Kim, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.QVolkenborn
public import Papers.arxiv_1504_05499.Defs

/-!
# Analytic $q$-Bracket Expansions and Power-Sum Bridges for $q$-Bernoulli Polynomials

For any prime $p$ and complete ultrametric extension $K / \mathbb{Q}_p$, this module establishes
the analytic $q$-bracket scale-factorization, exponential moment series expansions, binomial
shifted-bracket decompositions, and multivariate $q$-power-sum bridge identities connecting Kim's
bosonic $p$-adic $q$-Volkenborn integrals to permuted Carlitz $q$-Bernoulli polynomials in
`arXiv:1504.05499v1`.

## Main declarations

- `Papers.arxiv_1504_05499.permShiftedArg`,
  `Papers.arxiv_1504_05499.norm_permShiftedArg_mul_one_sub_pow_lt`: the permuted rational shifted
  argument $w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j = 1}^{n - 1} \frac{k_j}{w_{\sigma(j)}}$ and its
  denominator-cancelling ultrametric convergence bound against $\|1 - q^{w_{\sigma(1)} \cdots
  w_{\sigma(n - 1)}}\|$.
- `Papers.arxiv_1504_05499.qBracket_linear_eq_qInt_mul_qBracket`,
  `Papers.arxiv_1504_05499.qBracket_linear_ne_sum_prefix_typo`,
  `Papers.arxiv_1504_05499.exists_eq10_sum_prefix_typo_counterexample`: analytic $q$-bracket
  scale-factorization and counterexamples on $\mathbb{C}_p$ for every prime $p$ refuting the
  sum-prefix prefactor variant.
- `Papers.arxiv_1504_05499.permQBernoulliSum`, `Papers.arxiv_1504_05499.permPowerSumBernoulliSum`:
  the permuted weighted Carlitz $q$-Bernoulli sum and permuted $q$-power-sum expansion formulated
  with integer powers $[\prod_{j = 1}^{n - 1} w_{\sigma(j)}]_q^{m - 1}$ and $[\prod_{j = 1}^{n - 1}
  w_{\sigma(j)}]_q^{l - 1}$ covering $m = 0$ and $l = 0$.
- `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_linear_pow`,
  `Papers.arxiv_1504_05499.summable_qInt_pow_mul_qBernoulliPoly_permShiftedArg`,
  `Papers.arxiv_1504_05499.qVolkenbornIntegral_exp_linear_eq_tsum`,
  `Papers.arxiv_1504_05499.isBoundedPadic_permQBernoulliSeries`,
  `Papers.arxiv_1504_05499.permExpGenIntegral_rhs_eq_ultrametricEval`: bosonic $q$-Volkenborn
  moment evaluation, exponential series expansion, ultrametric power-series boundedness, and
  generating-function evaluation bridge.
- `Papers.arxiv_1504_05499.qBracket_add_permShiftedArg_eq`,
  `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_shifted_pow_eq_sum_integral`,
  `Papers.arxiv_1504_05499.qBernoulliPoly_permShiftedArg_eq_sum`,
  `Papers.arxiv_1504_05499.permQBernoulliSum_eq_permPowerSumBernoulliSum`,
  `Papers.arxiv_1504_05499.permQBernoulliSum_ne_prod_bracket_typo`,
  `Papers.arxiv_1504_05499.exists_thm3_derivation_prod_typo_counterexample`: shifted $q$-bracket
  addition split, binomial moment expansion, derivation of the $T_{m, q}$ expansion, and
  counterexamples on $\mathbb{C}_p$ for every prime $p$ refuting the intermediate product-bracket
  variant.

## Source correspondence

- `arXiv:1504.05499v1`, Section 2 (`main.tex`, lines 210–309):
  - Equation (2.3) (lines 212–217): `Papers.arxiv_1504_05499.permShiftedArg`,
    `Papers.arxiv_1504_05499.norm_permShiftedArg_mul_one_sub_pow_lt`,
    `Papers.arxiv_1504_05499.qBracket_linear_eq_qInt_mul_qBracket`,
    `Papers.arxiv_1504_05499.qBracket_linear_ne_sum_prefix_typo`,
    `Papers.arxiv_1504_05499.exists_eq10_sum_prefix_typo_counterexample`.
  - Equations (2.4)–(2.5) (lines 223–240) and Theorem 2.2 expression (lines 249–253):
    `Papers.arxiv_1504_05499.permQBernoulliSum`,
    `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_linear_pow`,
    `Papers.arxiv_1504_05499.summable_qInt_pow_mul_qBernoulliPoly_permShiftedArg`,
    `Papers.arxiv_1504_05499.qVolkenbornIntegral_exp_linear_eq_tsum`,
    `Papers.arxiv_1504_05499.isBoundedPadic_permQBernoulliSeries`,
    `Papers.arxiv_1504_05499.permExpGenIntegral_rhs_eq_ultrametricEval`.
  - Equations (2.6)–(2.8) (lines 259–290), display derivation (lines 294–309), and Theorem 2.3
    expression (lines 326–328): `Papers.arxiv_1504_05499.permPowerSumBernoulliSum`,
    `Papers.arxiv_1504_05499.qBracket_add_permShiftedArg_eq`,
    `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_shifted_pow_eq_sum_integral`,
    `Papers.arxiv_1504_05499.qBernoulliPoly_permShiftedArg_eq_sum`,
    `Papers.arxiv_1504_05499.permQBernoulliSum_eq_permPowerSumBernoulliSum`,
    `Papers.arxiv_1504_05499.permQBernoulliSum_ne_prod_bracket_typo`,
    `Papers.arxiv_1504_05499.exists_thm3_derivation_prod_typo_counterexample`.

## Formalization notes

Two statement discrepancies in intermediate display lines of Section 2 of
`main.tex` are recorded as formalization notes with compiling
counterexamples over $\mathbb{C}_p$ for every prime $p$:
- In Equation (2.3), line 216 states the valid prefactor $\left[\prod_{j = 1}^{n - 1} w_j\right]_q$
  (`Papers.arxiv_1504_05499.qBracket_linear_eq_qInt_mul_qBracket`), whereas line 217 writes
  $\left[\sum_{j = 1}^{n - 1} w_j\right]_q$ (refuted at $n = 3$, $w = (1, 1, 1)$ by
  `Papers.arxiv_1504_05499.qBracket_linear_ne_sum_prefix_typo` and
  `Papers.arxiv_1504_05499.exists_eq10_sum_prefix_typo_counterexample`; subsequent equations revert
  to the product).
- In the unnumbered derivation at lines 294–309, lines 304–307 write $\prod_{j = 1}^{n - 1}$ in
  place of $\sum_{j = 1}^{n - 1}$ inside the $q$-bracket factor, whereas line 308 reverts to $T_{m,
  q^{w_n}}(w_1, \dots, w_{n - 1} \mid l)$
  (`Papers.arxiv_1504_05499.permQBernoulliSum_eq_permPowerSumBernoulliSum`, contrasted with
  `Papers.arxiv_1504_05499.permQBernoulliSum_ne_prod_bracket_typo` and
  `Papers.arxiv_1504_05499.exists_thm3_derivation_prod_typo_counterexample` at $n = 3$, $w = (2, 1,
  1)$, $m = 1$).
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_1504_05499

open Padic PadicInt

/-! ### 1. Shifted rational argument, denominator-cancellation bound, and bracket scaling -/

section ShiftedArgDefs

/-- The permuted shifted rational argument
$w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j = 1}^{n - 1} \frac{k_j}{w_{\sigma(j)}}$
in a division ring `K`. -/
def permShiftedArg {K : Type*} [DivisionRing K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (k : Fin (n - 1) → ℕ) : K :=
  (w (σ (permLastIdx hn)) : K) * x +
    (w (σ (permLastIdx hn)) : K) *
      ∑ j : Fin (n - 1), (k j : K) / (w (σ (permInitIdx j)) : K)

/-- Definitional unfolding of `permShiftedArg`. -/
theorem permShiftedArg_def {K : Type*} [DivisionRing K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (k : Fin (n - 1) → ℕ) :
    permShiftedArg hn w σ x k =
      (w (σ (permLastIdx hn)) : K) * x +
        (w (σ (permLastIdx hn)) : K) *
          ∑ j : Fin (n - 1), (k j : K) / (w (σ (permInitIdx j)) : K) := rfl

@[simp, grind =]
theorem permShiftedArg_zero {K : Type*} [DivisionRing K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) :
    permShiftedArg hn w σ x 0 = (w (σ (permLastIdx hn)) : K) * x := by
  simp [permShiftedArg_def]

private lemma prefixWeightProd_mul_permShiftedArg {F : Type*} [DivisionRing F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n))
    (x : F) (k : Fin (n - 1) → ℕ) :
    (prefixWeightProd w σ : F) * permShiftedArg hn w σ x k =
      (fullWeightProd w : F) * x +
        ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : F) := by
  simpa only [permShiftedArg_def, zero_add, mul_zero] using
    prefixWeightProd_mul_shift_div_sum hn hw σ k x (0 : F)

private lemma prefixWeightProd_mul_add_permShiftedArg {F : Type*} [DivisionRing F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n))
    (y x : F) (k : Fin (n - 1) → ℕ) :
    (prefixWeightProd w σ : F) * (y + permShiftedArg hn w σ x k) =
      (prefixWeightProd w σ : F) * y + (fullWeightProd w : F) * x +
        ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : F) := by
  rw [mul_add, prefixWeightProd_mul_permShiftedArg hn hw σ x k, add_assoc]

end ShiftedArgDefs

section ShiftedArgAnalytic

private lemma max_one_norm_mul_one_sub_lt {p : ℕ} {K : Type*} [NormedField K] {q x : K}
    (hq : ‖1 - q‖ < expRadius p) (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    max 1 ‖x‖ * ‖1 - q‖ < expRadius p := by
  rw [max_mul_of_nonneg 1 ‖x‖ (norm_nonneg _), one_mul]
  exact max_lt hq hx

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

private lemma norm_linear_combination_le_max (a b c : ℕ) (y : ℤ_[p]) (x : K) :
    ‖(a : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) + (b : K) * x + (c : K)‖ ≤ max 1 ‖x‖ := by
  have hay : ‖(a : K) * algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K a)).trans (PadicInt.norm_le_one y)
  have hbx : ‖(b : K) * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg x) (IsUltrametricDist.norm_natCast_le_one K b)
  have hc : ‖(c : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K c
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hc.trans (le_max_left 1 ‖x‖)))
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hay hbx)

variable [CompleteSpace K]

/-- Denominator-cancelling ultrametric convergence bound: for $\|1 - q\| < r_p$,
$\|x\| \cdot \|1 - q\| < r_p$, $1 \le n$, and positive weights $1 \le w_i$ (even when $p \mid w_i$),
the product $\|w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j = 1}^{n - 1} k_j / w_{\sigma(j)}\| \cdot
\|1 - q^{\prod_{j = 1}^{n - 1} w_{\sigma(j)}}\|$ is strictly bounded by $r_p$. -/
theorem norm_permShiftedArg_mul_one_sub_pow_lt {q : K} (hq : ‖1 - q‖ < expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    ‖permShiftedArg hn w σ x k‖ * ‖1 - q ^ prefixWeightProd w σ‖ < expRadius p := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [norm_one_sub_pow_eq hq, ← mul_assoc, mul_comm ‖permShiftedArg hn w σ x k‖, ← norm_mul,
    prefixWeightProd_mul_permShiftedArg hn hw σ x k]
  have hle : ‖(fullWeightProd w : K) * x +
      ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)‖ ≤
      max 1 ‖x‖ := by
    simpa only [Nat.cast_zero, zero_mul, zero_add] using
      norm_linear_combination_le_max (p := p) 0 (fullWeightProd w)
        (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) 0 x
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
    (max_one_norm_mul_one_sub_lt hq hx)

/-- Analytic $q$-bracket scale-factorization for permuted linear weight combinations:
for $\|1 - q\| < r_p$, $1 \le n$, and $1 \le w_i$, the $q$-bracket of
$(\prod_{j = 1}^{n - 1} w_{\sigma(j)}) y + (\prod_{j = 1}^n w_j) x +
w_{\sigma(n)} \sum_{j = 1}^{n - 1} (\prod_{i \neq j} w_{\sigma(i)}) k_j$ factors as
$[\prod_{j = 1}^{n - 1} w_{\sigma(j)}]_q$ times the
$q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}$-bracket of $y + \mathrm{permShiftedArg}$. -/
theorem qBracket_linear_eq_qInt_mul_qBracket {q : K} (hq : ‖1 - q‖ < expRadius p) {n : ℕ}
    (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (x : K)
    (k : Fin (n - 1) → ℕ) (y : ℤ_[p]) :
    qBracket q
        ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
          (fullWeightProd w : K) * x +
          ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)) =
      QAnalogue.qInt q (prefixWeightProd w σ) *
        qBracket (q ^ prefixWeightProd w σ)
          (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [← prefixWeightProd_mul_add_permShiftedArg hn hw σ (algebraMap ℚ_[p] K (y : ℚ_[p])) x k,
    qBracket_natCast_mul hq]

end ShiftedArgAnalytic

section Eq10Counterexample

private lemma ne_zero_of_norm_one_sub_lt_expRadius {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] {q : K} (hq : ‖1 - q‖ < expRadius p) : q ≠ 0 := by
  rintro rfl
  rw [sub_zero, norm_one] at hq
  exact lt_irrefl (1 : ℝ) (hq.trans expRadius_lt_one)

private lemma norm_one_sub_one_add_sq_prime_lt_expRadius (p : ℕ) [hp : Fact p.Prime] :
    ‖(1 : ℂ_[p]) - (1 + (p : ℂ_[p]) ^ 2)‖ < expRadius p := by
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ :=
    (TauCeti.norm_natCast_eq_norm_padic (p := p) (K := ℂ_[p]) p).trans (by simp)
  rw [show (1 : ℂ_[p]) - (1 + (p : ℂ_[p]) ^ 2) = -((p : ℂ_[p]) ^ 2) by ring,
    norm_neg, norm_pow, hp_norm]
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [expRadius_two]; norm_num
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    calc ((p : ℝ)⁻¹) ^ 2 = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := sq _
      _ < 1 * (p : ℝ)⁻¹ := mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ hp1) hinv_pos
      _ = (p : ℝ)⁻¹ := one_mul _
      _ < expRadius p := inv_lt_expRadius hp2

private lemma one_add_sq_prime_ne_one (p : ℕ) [hp : Fact p.Prime] :
    (1 + (p : ℂ_[p]) ^ 2) ≠ 1 := by
  have : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] ℂ_[p]).injective
  exact fun h ↦ pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (by linear_combination h : (p : ℂ_[p]) ^ 2 = 0)

/-- On $\mathbb{C}_p$ for every prime $p$ at $q = 1 + p^2$ (with $\|1 - q\| < r_p$), $n = 3$,
$w = (1, 1, 1)$, $\sigma = 1$, $y = 1$, $x = 0$, and $k = (0, 0)$, the linear $q$-bracket equals
$1$ whereas replacing the product prefactor $[\prod_{j = 1}^2 w_j]_q$ by the sum prefactor
$[\sum_{j = 1}^2 w_j]_q$ yields $1 + q \neq 1$. -/
theorem qBracket_linear_ne_sum_prefix_typo (p : ℕ) [Fact p.Prime] :
    ‖(1 : ℂ_[p]) - (1 + (p : ℂ_[p]) ^ 2)‖ < expRadius p ∧
      (∀ i : Fin 3, 1 ≤ (![1, 1, 1] : Fin 3 → ℕ) i) ∧
      qBracket (1 + (p : ℂ_[p]) ^ 2)
          ((prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1 : ℂ_[p]) *
              algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p]) +
            (fullWeightProd (![1, 1, 1] : Fin 3 → ℕ) : ℂ_[p]) * (0 : ℂ_[p]) +
            (((![1, 1, 1] : Fin 3 → ℕ)
                  ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))) *
                prefixWeightSum (![1, 1, 1] : Fin 3 → ℕ) 1 ![0, 0] : ℕ) : ℂ_[p])) = 1 ∧
      QAnalogue.qInt (1 + (p : ℂ_[p]) ^ 2)
          (∑ j : Fin (3 - 1), (![1, 1, 1] : Fin 3 → ℕ) (permInitIdx j)) *
        qBracket ((1 + (p : ℂ_[p]) ^ 2) ^ prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1)
          (algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p]) +
            permShiftedArg (by decide) (![1, 1, 1] : Fin 3 → ℕ) 1 (0 : ℂ_[p]) ![0, 0]) =
        1 + (1 + (p : ℂ_[p]) ^ 2) ∧
      qBracket (1 + (p : ℂ_[p]) ^ 2)
          ((prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1 : ℂ_[p]) *
              algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p]) +
            (fullWeightProd (![1, 1, 1] : Fin 3 → ℕ) : ℂ_[p]) * (0 : ℂ_[p]) +
            (((![1, 1, 1] : Fin 3 → ℕ)
                  ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))) *
                prefixWeightSum (![1, 1, 1] : Fin 3 → ℕ) 1 ![0, 0] : ℕ) : ℂ_[p])) ≠
        QAnalogue.qInt (1 + (p : ℂ_[p]) ^ 2)
            (∑ j : Fin (3 - 1), (![1, 1, 1] : Fin 3 → ℕ) (permInitIdx j)) *
          qBracket ((1 + (p : ℂ_[p]) ^ 2) ^ prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1)
            (algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p]) +
              permShiftedArg (by decide) (![1, 1, 1] : Fin 3 → ℕ) 1 (0 : ℂ_[p]) ![0, 0]) := by
  set q : ℂ_[p] := 1 + (p : ℂ_[p]) ^ 2
  have hq : ‖(1 : ℂ_[p]) - q‖ < expRadius p := norm_one_sub_one_add_sq_prime_lt_expRadius p
  have hw : ∀ i : Fin 3, 1 ≤ (![1, 1, 1] : Fin 3 → ℕ) i := by intro i; fin_cases i <;> decide
  have hW' : prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1 = 1 := by decide
  have hW : fullWeightProd (![1, 1, 1] : Fin 3 → ℕ) = 1 := by decide
  have hS : prefixWeightSum (![1, 1, 1] : Fin 3 → ℕ) 1 ![0, 0] = 0 := by decide
  have hsum : (∑ j : Fin (3 - 1), (![1, 1, 1] : Fin 3 → ℕ) (permInitIdx j)) = 2 := by
    decide
  have hk0 : (![0, 0] : Fin (3 - 1) → ℕ) = 0 := by funext j; fin_cases j <;> rfl
  have hlhs : qBracket q
      ((prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1 : ℂ_[p]) *
          algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p]) +
        (fullWeightProd (![1, 1, 1] : Fin 3 → ℕ) : ℂ_[p]) * (0 : ℂ_[p]) +
        (((![1, 1, 1] : Fin 3 → ℕ)
              ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))) *
            prefixWeightSum (![1, 1, 1] : Fin 3 → ℕ) 1 ![0, 0] : ℕ) : ℂ_[p])) = 1 := by
    rw [hW', hW, hS]; simpa using qBracket_one_right hq
  have hrhs :
      QAnalogue.qInt q
          (∑ j : Fin (3 - 1), (![1, 1, 1] : Fin 3 → ℕ) (permInitIdx j)) *
        qBracket (q ^ prefixWeightProd (![1, 1, 1] : Fin 3 → ℕ) 1)
          (algebraMap ℚ_[p] ℂ_[p] ((1 : ℤ_[p]) : ℚ_[p]) +
            permShiftedArg (by decide) (![1, 1, 1] : Fin 3 → ℕ) 1 (0 : ℂ_[p]) ![0, 0]) = 1 + q := by
    rw [hsum, hW', pow_one, hk0, permShiftedArg_zero, mul_zero, add_zero, PadicInt.coe_one,
      map_one, qBracket_one_right hq, mul_one, QAnalogue.qInt_succ, QAnalogue.qInt_one_right,
      pow_one]
  refine ⟨hq, hw, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  exact fun heq ↦ ne_zero_of_norm_one_sub_lt_expRadius hq (by linear_combination -heq)

/-- Existential witness on $\mathbb{C}_p$ for every prime $p$ demonstrating that the linear
$q$-bracket does not factor through $[\sum_{j = 1}^{n - 1} w_{\sigma(j)}]_q$. -/
theorem exists_eq10_sum_prefix_typo_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (q : ℂ_[p]) (w : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (y : ℤ_[p]) (x : ℂ_[p])
      (k : Fin (3 - 1) → ℕ),
      q ≠ 1 ∧ ‖1 - q‖ < expRadius p ∧ ‖x‖ * ‖1 - q‖ < expRadius p ∧ (∀ i, 1 ≤ w i) ∧
        qBracket q
            ((prefixWeightProd w σ : ℂ_[p]) * algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]) +
              (fullWeightProd w : ℂ_[p]) * x +
              ((w (σ (permLastIdx (by decide))) *
                  prefixWeightSum w σ k : ℕ) : ℂ_[p])) ≠
          QAnalogue.qInt q (∑ j : Fin (3 - 1), w (σ (permInitIdx j))) *
            qBracket (q ^ prefixWeightProd w σ)
              (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]) + permShiftedArg (by decide) w σ x k) := by
  obtain ⟨hq, hw, _, _, hne⟩ := qBracket_linear_ne_sum_prefix_typo p
  exact ⟨1 + (p : ℂ_[p]) ^ 2, ![1, 1, 1], 1, 1, 0, ![0, 0], one_add_sq_prime_ne_one p, hq,
    by simp [expRadius_pos], hw, hne⟩

end Eq10Counterexample

/-! ### 2. Named permuted $q$-Bernoulli and $q$-power-sum expressions -/

section PermutedBernoulliSums

variable {K : Type*} [Field K] [TopologicalSpace K] [Algebra ℚ K]

/-- Permuted weighted Carlitz $q$-Bernoulli sum
$$\left[\prod_{j = 1}^{n - 1} w_{\sigma(j)}\right]_q^{m - 1}
  \sum_{k \in \prod_{l = 1}^{n - 1} \{0, \dots, w_{\sigma(l)} - 1\}}
    q^{w_{\sigma(n)} \sum_{j = 1}^{n - 1} (\prod_{i \neq j} w_{\sigma(i)}) k_j}
    \beta_{m, q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}}\!
      \left(w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j = 1}^{n - 1} \frac{k_j}{w_{\sigma(j)}}\right)$$
in a topological $\mathbb{Q}$-algebra field `K`, using integer exponentiation `(m : ℤ) - 1`. -/
noncomputable def permQBernoulliSum (q : K) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) : K :=
  (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((m : ℤ) - 1) *
    ∑ k ∈ prefixTupleBox w σ,
      q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
        qBernoulliPoly (q ^ prefixWeightProd w σ) m (permShiftedArg hn w σ x k)

/-- Definitional unfolding of `permQBernoulliSum`. -/
theorem permQBernoulliSum_def (q : K) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) :
    permQBernoulliSum q m hn w σ x =
      (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
            qBernoulliPoly (q ^ prefixWeightProd w σ) m (permShiftedArg hn w σ x k) :=
  rfl

@[simp, grind =]
theorem permQBernoulliSum_one_deg (q : K) (m : ℕ) (hn : 1 ≤ 1) (w : Fin 1 → ℕ)
    (σ : Equiv.Perm (Fin 1)) (x : K) :
    permQBernoulliSum q m hn w σ x = qBernoulliPoly q m ((w 0 : K) * x) := by
  have hbox : prefixTupleBox w σ = {0} := by
    ext k
    simp only [mem_prefixTupleBox, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun l ↦ l.elim0, fun _ l ↦ l.elim0⟩
  have hlast : σ (permLastIdx hn) = 0 := Subsingleton.elim _ _
  rw [permQBernoulliSum_def, prefixWeightProd_one_deg, QAnalogue.qInt_one_right,
    one_zpow, one_mul, hbox, Finset.sum_singleton, prefixWeightSum_one_deg, mul_zero,
    pow_zero, one_mul, pow_one, permShiftedArg_zero, hlast]

/-- Permuted $q$-power-sum expansion
$$\sum_{l = 0}^m \binom{m}{l} \left[\prod_{j = 1}^{n - 1} w_{\sigma(j)}\right]_q^{l - 1}
  \left[w_{\sigma(n)}\right]_q^{m - l}
  \beta_{l, q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}}\!\left(w_{\sigma(n)} x\right)
  T_{m, q^{w_{\sigma(n)}}}\!\left(w_{\sigma(1)}, \dots, w_{\sigma(n - 1)} \mid l\right)$$
in a topological $\mathbb{Q}$-algebra field `K`, using integer exponentiation `(l : ℤ) - 1`. -/
noncomputable def permPowerSumBernoulliSum (q : K) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) : K :=
  ∑ l ∈ Finset.range (m + 1),
    (m.choose l : K) *
      (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((l : ℤ) - 1) *
      QAnalogue.qInt q (w (σ (permLastIdx hn))) ^ (m - l) *
      qBernoulliPoly (q ^ prefixWeightProd w σ) l
        ((w (σ (permLastIdx hn)) : K) * x) *
      permSymmetricQPowerSum (q ^ w (σ (permLastIdx hn))) w σ m l

/-- Definitional unfolding of `permPowerSumBernoulliSum`. -/
theorem permPowerSumBernoulliSum_def (q : K) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) :
    permPowerSumBernoulliSum q m hn w σ x =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) *
          (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((l : ℤ) - 1) *
          QAnalogue.qInt q (w (σ (permLastIdx hn))) ^ (m - l) *
          qBernoulliPoly (q ^ prefixWeightProd w σ) l
            ((w (σ (permLastIdx hn)) : K) * x) *
          permSymmetricQPowerSum (q ^ w (σ (permLastIdx hn))) w σ m l := rfl

@[simp, grind =]
theorem permPowerSumBernoulliSum_one_deg (q : K) (m : ℕ) (hn : 1 ≤ 1) (w : Fin 1 → ℕ)
    (σ : Equiv.Perm (Fin 1)) (x : K) :
    permPowerSumBernoulliSum q m hn w σ x = qBernoulliPoly q m ((w 0 : K) * x) := by
  have hlast : σ (permLastIdx hn) = 0 := Subsingleton.elim _ _
  rw [permPowerSumBernoulliSum_def, Finset.sum_eq_single m]
  · simp [hlast]
  · intro l hl hne
    have hlt : l < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne
    rw [permSymmetricQPowerSum_one_deg, ite_eq_right (Nat.not_le_of_lt hlt), mul_zero]
  · simp

end PermutedBernoulliSums

/-! ### 3. Bosonic $q$-Volkenborn exponential series and bounded power-series bridge -/

section ExpSeriesAndBoundedBridge

private lemma isBoundedPadic_finset_sum {K : Type*} [NormedCommRing K] {ι : Type*} (s : Finset ι)
    {r : ℝ} (hr : 0 ≤ r) {g : ι → K⟦X⟧} (hg : ∀ i ∈ s, PowerSeries.IsBoundedPadic r (g i)) :
    PowerSeries.IsBoundedPadic r (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PowerSeries.IsBoundedPadic.zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add hr
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma ultrametricEval_finset_sum {K : Type*} [NormedCommRing K] [CompleteSpace K]
    {ι : Type*} (s : Finset ι) {r : ℝ} {g : ι → K⟦X⟧}
    (hg : ∀ i ∈ s, PowerSeries.IsBoundedPadic r (g i)) {t : K} (ht : ‖t‖ < r) :
    PowerSeries.ultrametricEval (∑ i ∈ s, g i) t =
      ∑ i ∈ s, PowerSeries.ultrametricEval (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : 0 ≤ r := (norm_nonneg t).trans ht.le
    have hsum := isBoundedPadic_finset_sum s hne fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, PowerSeries.ultrametricEval_add
      (hg a (Finset.mem_insert_self a s)) hsum ht,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma contDiffOne_qBracket_coe_add {q z : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (hz : ‖z‖ * ‖1 - q‖ < Padic.expRadius p) :
    ContDiffOne (fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p]) + z)) := by
  rw [show (fun y : ℤ_[p] ↦ Padic.qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p]) + z)) =
      fun y : ℤ_[p] ↦ Padic.qBracket q (z + 1 * algebraMap ℚ_[p] K (y : ℚ_[p])) by
    ext y; rw [one_mul, add_comm]]
  exact Padic.contDiffOne_qBracket_affine hq hz (by simp)

private lemma contDiffOne_qBracket_linear {q x : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    ContDiffOne (fun y : ℤ_[p] ↦
      Padic.qBracket q
        ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
          (fullWeightProd w : K) * x +
          ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K))) := by
  set z₀ : K := (fullWeightProd w : K) * x +
    ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)
  have hz₀_le : ‖z₀‖ ≤ max 1 ‖x‖ := by
    simpa only [z₀, Nat.cast_zero, zero_mul, zero_add] using
      norm_linear_combination_le_max (p := p) 0 (fullWeightProd w)
        (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) 0 x
  have hz₀_lt : ‖z₀‖ * ‖1 - q‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right hz₀_le (norm_nonneg _)).trans_lt
      (max_one_norm_mul_one_sub_lt hq hx)
  rw [show (fun y : ℤ_[p] ↦
        Padic.qBracket q
          ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
            (fullWeightProd w : K) * x +
            ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K))) =
      fun y : ℤ_[p] ↦
        Padic.qBracket q
          (z₀ + (prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p])) by
    ext y; dsimp only [z₀]; ring_nf]
  exact Padic.contDiffOne_qBracket_affine hq hz₀_lt
    (IsUltrametricDist.norm_natCast_le_one K (prefixWeightProd w σ))

private lemma max_one_norm_contDiffOne_qBracket_linear_le {q x : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    max 1 ‖(contDiffOne_qBracket_linear hq hx hn w σ k).toContinuousMap‖ ≤ max 1 ‖x‖ := by
  refine max_le (le_max_left 1 ‖x‖) ((ContinuousMap.norm_le _ (le_max_of_le_left zero_le_one)).mpr
    fun y ↦ ?_)
  rw [congrFun (contDiffOne_qBracket_linear hq hx hn w σ k).coe_toContinuousMap y]
  have hu_le := norm_linear_combination_le_max (prefixWeightProd w σ)
    (fullWeightProd w)
    (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) y x
  have hu_lt := (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)).trans_lt
    (max_one_norm_mul_one_sub_lt hq hx)
  rwa [Padic.norm_qBracket_eq hq hu_lt]

variable [Algebra ℚ K]

/-- Bosonic $q$-Volkenborn moment evaluation for powers of the permuted linear $q$-bracket:
integrating the $m$-th power against $\mathrm{d}\mu_{q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}}$
yields $[\prod_{j = 1}^{n - 1} w_{\sigma(j)}]_q^m
\beta_{m, q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}}$ evaluated at `permShiftedArg`. -/
theorem qVolkenbornIntegral_qBracket_linear_pow {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (m : ℕ) (k : Fin (n - 1) → ℕ) :
    qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
        (fun y : ℤ_[p] ↦
          Padic.qBracket q
            ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
              (fullWeightProd w : K) * x +
              ((w (σ (permLastIdx hn)) *
                  prefixWeightSum w σ k : ℕ) : K)) ^ m) =
      QAnalogue.qInt q (prefixWeightProd w σ) ^ m *
        Padic.qBernoulliPoly (q ^ prefixWeightProd w σ) m
          (permShiftedArg hn w σ x k) := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  have hz := norm_permShiftedArg_mul_one_sub_pow_lt hq hx hn hw σ k
  have hc1 : ContDiffOne (fun y : ℤ_[p] ↦
      Padic.qBracket (q ^ prefixWeightProd w σ)
        (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) ^ m) :=
    (contDiffOne_qBracket_coe_add hqW hz).pow m
  rw [qVolkenbornIntegral_congr fun y ↦ by
      rw [qBracket_linear_eq_qInt_mul_qBracket hq hn hw σ x k y, mul_pow],
    qVolkenbornIntegral_const_mul hqW _ hc1,
    qVolkenbornIntegral_qBracket_coe_add_pow hqW hz m]

/-- Summability of both exponential moment series in the expansion of the bosonic $q$-Volkenborn
integral of $\exp([(\prod_{j = 1}^{n - 1} w_{\sigma(j)}) y + \dots]_q t)$ when
$\max(1, \|x\|) \cdot \|t\| < r_p$. -/
theorem summable_qInt_pow_mul_qBernoulliPoly_permShiftedArg {q : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {t : K}
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    Summable (fun m : ℕ ↦
        QAnalogue.qInt q (prefixWeightProd w σ) ^ m *
          qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
            (fun y : ℤ_[p] ↦
              Padic.qBracket (q ^ prefixWeightProd w σ)
                (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) ^ m) *
          (t ^ m / (m.factorial : K))) ∧
      Summable (fun m : ℕ ↦
        QAnalogue.qInt q (prefixWeightProd w σ) ^ m *
          Padic.qBernoulliPoly (q ^ prefixWeightProd w σ) m
            (permShiftedArg hn w σ x k) *
          (t ^ m / (m.factorial : K))) := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  have hz := norm_permShiftedArg_mul_one_sub_pow_lt hq hx hn hw σ k
  have hf := contDiffOne_qBracket_linear hq hx hn w σ k
  have ht_f : max 1 ‖hf.toContinuousMap‖ * ‖t‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right
      (max_one_norm_contDiffOne_qBracket_linear_le hq hx hn w σ k) (norm_nonneg t)).trans_lt ht
  obtain ⟨_, hsumm, _⟩ := hf.qVolkenbornIntegral_exp_mul_eq_tsum hqW ht_f
  have hsumm2 := hsumm.congr fun m ↦ by
    rw [qVolkenbornIntegral_qBracket_linear_pow hq hx hn hw σ m k]
  exact ⟨hsumm2.congr fun m ↦ by rw [qVolkenbornIntegral_qBracket_coe_add_pow hqW hz m], hsumm2⟩

/-- Termwise exponential moment expansion of the bosonic $q$-Volkenborn integral of
$\exp([(\prod_{j = 1}^{n - 1} w_{\sigma(j)}) y + (\prod_{j = 1}^n w_j) x +
w_{\sigma(n)} \sum_{j = 1}^{n - 1} (\prod_{i \neq j} w_{\sigma(i)}) k_j]_q t)$ into both the
shifted-bracket integral series and the Carlitz $q$-Bernoulli polynomial series when
$\max(1, \|x\|) \cdot \|t\| < r_p$. -/
theorem qVolkenbornIntegral_exp_linear_eq_tsum {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {t : K}
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    qVolkenbornIntegral p (q ^ prefixWeightProd w σ) (fun y : ℤ_[p] ↦
        Padic.exp (Padic.qBracket q
          ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
            (fullWeightProd w : K) * x +
            ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)) *
          t)) =
      (∑' m : ℕ, QAnalogue.qInt q (prefixWeightProd w σ) ^ m *
        qVolkenbornIntegral p (q ^ prefixWeightProd w σ) (fun y : ℤ_[p] ↦
          Padic.qBracket (q ^ prefixWeightProd w σ)
            (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) ^ m) *
        (t ^ m / (m.factorial : K))) ∧
    qVolkenbornIntegral p (q ^ prefixWeightProd w σ) (fun y : ℤ_[p] ↦
        Padic.exp (Padic.qBracket q
          ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
            (fullWeightProd w : K) * x +
            ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)) *
          t)) =
      ∑' m : ℕ, QAnalogue.qInt q (prefixWeightProd w σ) ^ m *
        Padic.qBernoulliPoly (q ^ prefixWeightProd w σ) m
          (permShiftedArg hn w σ x k) *
        (t ^ m / (m.factorial : K)) := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  have hz := norm_permShiftedArg_mul_one_sub_pow_lt hq hx hn hw σ k
  have hf := contDiffOne_qBracket_linear hq hx hn w σ k
  have ht_f := (mul_le_mul_of_nonneg_right
    (max_one_norm_contDiffOne_qBracket_linear_le hq hx hn w σ k) (norm_nonneg t)).trans_lt ht
  obtain ⟨_, _, htsum⟩ := hf.qVolkenbornIntegral_exp_mul_eq_tsum hqW ht_f
  have heq2 := htsum.trans (tsum_congr fun m ↦ by
    rw [qVolkenbornIntegral_qBracket_linear_pow hq hx hn hw σ m k])
  exact ⟨heq2.trans (tsum_congr fun m ↦ by
    rw [qVolkenbornIntegral_qBracket_coe_add_pow hqW hz m]), heq2⟩

private lemma permQBernoulliSeries_eq_smul_sum {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) :
    (PowerSeries.mk fun m : ℕ ↦ permQBernoulliSum q m hn w σ x * (m.factorial : K)⁻¹) =
      (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ •
        ∑ k ∈ prefixTupleBox w σ,
          (q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k)) •
            PowerSeries.mk fun m : ℕ ↦
              qVolkenbornIntegral p (q ^ prefixWeightProd w σ) (fun y : ℤ_[p] ↦
                Padic.qBracket q
                  ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
                    (fullWeightProd w : K) * x +
                    ((w (σ (permLastIdx hn)) *
                        prefixWeightSum w σ k : ℕ) : K)) ^ m) * (m.factorial : K)⁻¹ := by
  have hC :=
    Padic.qInt_ne_zero_of_norm_one_sub_lt_expRadius hq (prefixWeightProd_pos hw σ)
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_sum, smul_eq_mul,
    permQBernoulliSum_def, zpow_sub₀ hC, zpow_natCast, zpow_one, div_eq_inv_mul,
    mul_assoc (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹, Finset.mul_sum,
    mul_assoc (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul,
    qVolkenbornIntegral_qBracket_linear_pow hq hx hn hw σ m k]; ring

/-- Ultrametric power-series boundedness of the exponential generating series of
`permQBernoulliSum` at any nonnegative radius `r` satisfying
$\max(1, \|x\|) \cdot r \le r_p$. -/
theorem isBoundedPadic_permQBernoulliSeries {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : max 1 ‖x‖ * r ≤ Padic.expRadius p) :
    PowerSeries.IsBoundedPadic r
      (PowerSeries.mk fun m : ℕ ↦
        permQBernoulliSum q m hn w σ x * (m.factorial : K)⁻¹) := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  rw [permQBernoulliSeries_eq_smul_sum hq hx hn hw σ]
  refine PowerSeries.IsBoundedPadic.smul hr0 _ (isBoundedPadic_finset_sum _ hr0 fun k _ ↦ ?_)
  refine PowerSeries.IsBoundedPadic.smul hr0 _ ?_
  exact (contDiffOne_qBracket_linear hq hx hn w σ k).isBoundedPadic_qVolkenbornIntegral_pow hqW hr0
    ((mul_le_mul_of_nonneg_right
      (max_one_norm_contDiffOne_qBracket_linear_le hq hx hn w σ k) hr0).trans hr)

/-- Generating-function evaluation bridge: for $\max(1, \|x\|) \cdot \|t\| < r_p$, the normalized
tuple-box sum of bosonic $q$-Volkenborn exponential integrals equals the ultrametric power-series
evaluation of $\sum_{m = 0}^\infty \mathrm{permQBernoulliSum}(m) \frac{X^m}{m!}$ at `t`. -/
theorem permExpGenIntegral_rhs_eq_ultrametricEval {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {t : K}
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) :
    (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
            qVolkenbornIntegral p (q ^ prefixWeightProd w σ) (fun y : ℤ_[p] ↦
              Padic.exp (Padic.qBracket q
                ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
                  (fullWeightProd w : K) * x +
                  ((w (σ (permLastIdx hn)) *
                      prefixWeightSum w σ k : ℕ) : K)) * t)) =
      PowerSeries.ultrametricEval
        (PowerSeries.mk fun m : ℕ ↦
          permQBernoulliSum q m hn w σ x * (m.factorial : K)⁻¹) t := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  have hM_pos : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  set r : ℝ := Padic.expRadius p / max 1 ‖x‖
  have hr_pos : 0 < r := div_pos Padic.expRadius_pos hM_pos
  have hr_le : max 1 ‖x‖ * r ≤ Padic.expRadius p :=
    (mul_div_cancel₀ (Padic.expRadius p) hM_pos.ne').le
  have ht_r : ‖t‖ < r := (lt_div_iff₀' hM_pos).mpr ht
  let Fk : (Fin (n - 1) → ℕ) → K⟦X⟧ := fun k ↦ PowerSeries.mk fun m : ℕ ↦
    qVolkenbornIntegral p (q ^ prefixWeightProd w σ) (fun y : ℤ_[p] ↦
      Padic.qBracket q
        ((prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
          (fullWeightProd w : K) * x +
          ((w (σ (permLastIdx hn)) *
              prefixWeightSum w σ k : ℕ) : K)) ^ m) * (m.factorial : K)⁻¹
  have hFk_bdd : ∀ k : Fin (n - 1) → ℕ, PowerSeries.IsBoundedPadic r (Fk k) := fun k ↦
    (contDiffOne_qBracket_linear hq hx hn w σ k).isBoundedPadic_qVolkenbornIntegral_pow hqW
      hr_pos.le ((mul_le_mul_of_nonneg_right
        (max_one_norm_contDiffOne_qBracket_linear_le hq hx hn w σ k) hr_pos.le).trans hr_le)
  have hsum_bdd := isBoundedPadic_finset_sum (prefixTupleBox w σ) hr_pos.le
    fun k _ ↦ (hFk_bdd k).smul hr_pos.le
      (q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k))
  rw [permQBernoulliSeries_eq_smul_sum hq hx hn hw σ]
  change _ = PowerSeries.ultrametricEval
    ((QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ •
      ∑ k ∈ prefixTupleBox w σ,
        (q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k)) • Fk k) t
  rw [PowerSeries.ultrametricEval_smul _ hsum_bdd ht_r,
    ultrametricEval_finset_sum _ (fun k _ ↦ (hFk_bdd k).smul hr_pos.le _) ht_r]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.ultrametricEval_smul _ (hFk_bdd k) ht_r]; congr 1
  have hf := contDiffOne_qBracket_linear hq hx hn w σ k
  have ht_f := (mul_le_mul_of_nonneg_right
    (max_one_norm_contDiffOne_qBracket_linear_le hq hx hn w σ k) (norm_nonneg t)).trans_lt ht
  rw [(hf.qVolkenbornIntegral_exp_mul_eq_tsum hqW ht_f).2.2, PowerSeries.ultrametricEval_def]
  exact tsum_congr fun m ↦ by dsimp only [Fk]; rw [PowerSeries.coeff_mk, div_eq_mul_inv]; ring

end ExpSeriesAndBoundedBridge

/-! ### 4. Shifted $q$-bracket decomposition, binomial moments, and $T_{m, q}$ bridge -/

section ShiftedBracketDecomposition

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Shifted $q$-bracket decomposition splitting the prefix-tuple rational shift away from
$y + w_{\sigma(n)} x$ inside the $q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}$-bracket of
$y + \mathrm{permShiftedArg}$. -/
theorem qBracket_add_permShiftedArg_eq {q : K} (hq : ‖1 - q‖ < expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (y : ℤ_[p]) :
    qBracket (q ^ prefixWeightProd w σ)
        (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) =
      (QAnalogue.qInt q (w (σ (permLastIdx hn))) /
          QAnalogue.qInt q (prefixWeightProd w σ)) *
        qBracket (q ^ w (σ (permLastIdx hn))) (prefixWeightSum w σ k : K) +
      q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
        qBracket (q ^ prefixWeightProd w σ)
          (algebraMap ℚ_[p] K (y : ℚ_[p]) + (w (σ (permLastIdx hn)) : K) * x) := by
  have hC : QAnalogue.qInt q (prefixWeightProd w σ) ≠ 0 :=
    qInt_ne_zero_of_norm_one_sub_lt_expRadius hq (prefixWeightProd_pos hw σ)
  refine mul_left_cancel₀ hC ?_
  rw [← qBracket_linear_eq_qInt_mul_qBracket hq hn hw σ x k y]
  set z₁ : K := ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)
  set z₂ : K := (prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
    (fullWeightProd w : K) * x
  have hz₁ : ‖z₁‖ * ‖1 - q‖ < expRadius p :=
    (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans_lt hq
  have hz₂_le : ‖z₂‖ ≤ max 1 ‖x‖ := by
    simpa only [z₂, Nat.cast_zero, add_zero] using
      norm_linear_combination_le_max (prefixWeightProd w σ) (fullWeightProd w)
        0 y x
  have hz₂ : ‖z₂‖ * ‖1 - q‖ < expRadius p :=
    (mul_le_mul_of_nonneg_right hz₂_le (norm_nonneg _)).trans_lt
      (max_one_norm_mul_one_sub_lt hq hx)
  have hz₂_fac : z₂ = (prefixWeightProd w σ : K) *
      (algebraMap ℚ_[p] K (y : ℚ_[p]) + (w (σ (permLastIdx hn)) : K) * x) := by
    dsimp only [z₂]
    rw [← prefixWeightProd_mul_last hn w σ, Nat.cast_mul, mul_add, mul_assoc]
  rw [show z₂ + z₁ = z₁ + z₂ from add_comm z₂ z₁, qBracket_add hq hz₁ hz₂,
    show z₁ = (w (σ (permLastIdx hn)) : K) * (prefixWeightSum w σ k : K) by
      dsimp only [z₁]; rw [Nat.cast_mul],
    qBracket_natCast_mul hq (w (σ (permLastIdx hn)))
      (prefixWeightSum w σ k : K),
    ← Nat.cast_mul, qPow_natCast hq, hz₂_fac,
    qBracket_natCast_mul hq (prefixWeightProd w σ)]
  field_simp [hC]

end ShiftedBracketDecomposition

section BinomialShiftedMoments

/-- Binomial expansion of the bosonic $q$-Volkenborn integral of the $m$-th power of the shifted
$q$-bracket into powers of $y + w_{\sigma(n)} x$ integrated with respect to
$\mathrm{d}\mu_{q^{w_{\sigma(1)} \cdots w_{\sigma(n - 1)}}}$. -/
theorem qVolkenbornIntegral_qBracket_shifted_pow_eq_sum_integral {p : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (m : ℕ) (k : Fin (n - 1) → ℕ) :
    qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
        (fun y : ℤ_[p] ↦
          Padic.qBracket (q ^ prefixWeightProd w σ)
            (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) ^ m) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) *
          (QAnalogue.qInt q (w (σ (permLastIdx hn))) /
              QAnalogue.qInt q (prefixWeightProd w σ)) ^ (m - l) *
          QAnalogue.qInt (q ^ w (σ (permLastIdx hn)))
            (prefixWeightSum w σ k) ^ (m - l) *
          q ^ (l * (w (σ (permLastIdx hn)) * prefixWeightSum w σ k)) *
          qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
            (fun y : ℤ_[p] ↦
              Padic.qBracket (q ^ prefixWeightProd w σ)
                (algebraMap ℚ_[p] K (y : ℚ_[p]) +
                  (w (σ (permLastIdx hn)) : K) * x) ^ l) := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  have hqw_last := Padic.norm_one_sub_pow_lt_expRadius hq (w (σ (permLastIdx hn)))
  have hwx : ‖(w (σ (permLastIdx hn)) : K) * x‖ *
      ‖1 - q ^ prefixWeightProd w σ‖ < Padic.expRadius p := by
    simpa only [permShiftedArg_zero] using
      norm_permShiftedArg_mul_one_sub_pow_lt hq hx hn hw σ 0
  let B : ℤ_[p] → K := fun y ↦
    Padic.qBracket (q ^ prefixWeightProd w σ)
      (algebraMap ℚ_[p] K (y : ℚ_[p]) + (w (σ (permLastIdx hn)) : K) * x)
  have hB : ContDiffOne B := contDiffOne_qBracket_coe_add hqW hwx
  let coeffL : ℕ → K := fun l ↦
    (m.choose l : K) *
      (QAnalogue.qInt q (w (σ (permLastIdx hn))) /
          QAnalogue.qInt q (prefixWeightProd w σ)) ^ (m - l) *
      QAnalogue.qInt (q ^ w (σ (permLastIdx hn)))
        (prefixWeightSum w σ k) ^ (m - l) *
      q ^ (l * (w (σ (permLastIdx hn)) * prefixWeightSum w σ k))
  have hexp :
      (fun y : ℤ_[p] ↦
          Padic.qBracket (q ^ prefixWeightProd w σ)
            (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ x k) ^ m) =
        fun y : ℤ_[p] ↦ ∑ l ∈ Finset.range (m + 1), coeffL l * B y ^ l := by
    ext y
    rw [qBracket_add_permShiftedArg_eq hq hx hn hw σ k y,
      Padic.qBracket_natCast hqw_last (prefixWeightSum w σ k), add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [coeffL, B]
    rw [mul_pow, mul_pow, ← pow_mul,
      mul_comm (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) l]
    ring
  rw [hexp, qVolkenbornIntegral_finset_sum (Finset.range (m + 1)) hqW
    (f := fun l y ↦ coeffL l * B y ^ l) (fun l _ ↦ (ContDiffOne.const (coeffL l)).mul (hB.pow l))]
  exact Finset.sum_congr rfl fun l _ ↦ qVolkenbornIntegral_const_mul hqW (coeffL l) (hB.pow l)

end BinomialShiftedMoments

section PowerSumBridge

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]

/-- Binomial addition expansion of Carlitz's $q$-Bernoulli polynomial at `permShiftedArg`
into values at $w_{\sigma(n)} x$. -/
theorem qBernoulliPoly_permShiftedArg_eq_sum {q : K} (hq : ‖1 - q‖ < expRadius p) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) (m : ℕ) (k : Fin (n - 1) → ℕ) :
    qBernoulliPoly (q ^ prefixWeightProd w σ) m (permShiftedArg hn w σ x k) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) *
          (QAnalogue.qInt q (w (σ (permLastIdx hn))) /
              QAnalogue.qInt q (prefixWeightProd w σ)) ^ (m - l) *
          QAnalogue.qInt (q ^ w (σ (permLastIdx hn)))
            (prefixWeightSum w σ k) ^ (m - l) *
          q ^ (l * (w (σ (permLastIdx hn)) * prefixWeightSum w σ k)) *
          qBernoulliPoly (q ^ prefixWeightProd w σ) l
            ((w (σ (permLastIdx hn)) : K) * x) := by
  have hqW := norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  have hz := norm_permShiftedArg_mul_one_sub_pow_lt hq hx hn hw σ k
  have hwx : ‖(w (σ (permLastIdx hn)) : K) * x‖ *
      ‖1 - q ^ prefixWeightProd w σ‖ < expRadius p := by
    simpa only [permShiftedArg_zero] using norm_permShiftedArg_mul_one_sub_pow_lt hq hx hn hw σ 0
  rw [← PadicInt.qVolkenbornIntegral_qBracket_coe_add_pow hqW hz m,
    qVolkenbornIntegral_qBracket_shifted_pow_eq_sum_integral hq hx hn hw σ m k]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [PadicInt.qVolkenbornIntegral_qBracket_coe_add_pow hqW hwx l]

/-- Bridge identity equating the permuted weighted Carlitz $q$-Bernoulli sum
`permQBernoulliSum` and the permuted multivariate $q$-power-sum expansion
`permPowerSumBernoulliSum` for all $m \ge 0$, $1 \le n$, positive weights $1 \le w_i$, and
permutations $\sigma \in S_n$. -/
theorem permQBernoulliSum_eq_permPowerSumBernoulliSum {q : K} (hq : ‖1 - q‖ < expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    permQBernoulliSum q m hn w σ x = permPowerSumBernoulliSum q m hn w σ x := by
  set W' : ℕ := prefixWeightProd w σ
  set wn : ℕ := w (σ (permLastIdx hn))
  set C : K := QAnalogue.qInt q W'
  set D : K := QAnalogue.qInt q wn
  have hC : C ≠ 0 :=
    qInt_ne_zero_of_norm_one_sub_lt_expRadius hq (prefixWeightProd_pos hw σ)
  rw [permQBernoulliSum_def, permPowerSumBernoulliSum_def]
  simp_rw [qBernoulliPoly_permShiftedArg_eq_sum hq hx hn hw σ m, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hzpow : C ^ ((m : ℤ) - 1) * (D / C) ^ (m - l) = C ^ ((l : ℤ) - 1) * D ^ (m - l) := by
    rw [div_pow, div_eq_mul_inv, ← zpow_natCast C (m - l), ← zpow_neg,
      show C ^ ((m : ℤ) - 1) * (D ^ (m - l) * C ^ (-((m - l : ℕ) : ℤ))) =
        (C ^ ((m : ℤ) - 1) * C ^ (-((m - l : ℕ) : ℤ))) * D ^ (m - l) by ring,
      ← zpow_add₀ hC, Int.ofNat_sub hle]
    congr 2; omega
  rw [permSymmetricQPowerSum_eq_sum_prefixTupleBox, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set S : ℕ := prefixWeightSum w σ k
  have hqpow : q ^ (wn * S) * q ^ (l * (wn * S)) = (q ^ wn) ^ ((l + 1) * S) := by
    rw [← pow_add, show wn * S + l * (wn * S) = wn * ((l + 1) * S) by ring, pow_mul]
  calc
    C ^ ((m : ℤ) - 1) * (q ^ (wn * S) *
        ((m.choose l : K) * (D / C) ^ (m - l) * QAnalogue.qInt (q ^ wn) S ^ (m - l) *
          q ^ (l * (wn * S)) * qBernoulliPoly (q ^ W') l ((wn : K) * x))) =
      (m.choose l : K) * (C ^ ((m : ℤ) - 1) * (D / C) ^ (m - l)) *
        qBernoulliPoly (q ^ W') l ((wn : K) * x) *
        ((q ^ (wn * S) * q ^ (l * (wn * S))) * QAnalogue.qInt (q ^ wn) S ^ (m - l)) := by ring
    _ = (m.choose l : K) * C ^ ((l : ℤ) - 1) * D ^ (m - l) *
          qBernoulliPoly (q ^ W') l ((wn : K) * x) *
          ((q ^ wn) ^ ((l + 1) * S) * QAnalogue.qInt (q ^ wn) S ^ (m - l)) := by
        rw [hzpow, hqpow]; ring

end PowerSumBridge

section Erratum3Counterexample

/-- On $\mathbb{C}_p$ for every prime $p$ at $q = 1 + p^2$ (with $\|1 - q\| < r_p$), $n = 3$,
$w = (2, 1, 1)$, $\sigma = 1$, $m = 1$, and $x = 0$, `permQBernoulliSum` (which equals
`permPowerSumBernoulliSum`) differs from the intermediate sum in which
$\prod_{j = 1}^{n - 1}$ replaces $\sum_{j = 1}^{n - 1}$ inside the $q$-bracket factor. -/
theorem permQBernoulliSum_ne_prod_bracket_typo (p : ℕ) [Fact p.Prime] :
    ‖(1 : ℂ_[p]) - (1 + (p : ℂ_[p]) ^ 2)‖ < expRadius p ∧
      (∀ i : Fin 3, 1 ≤ (![2, 1, 1] : Fin 3 → ℕ) i) ∧
      permQBernoulliSum (1 + (p : ℂ_[p]) ^ 2) 1 (by decide) (![2, 1, 1] : Fin 3 → ℕ) 1 0 ≠
        ∑ l ∈ Finset.range (1 + 1),
          ((1 : ℕ).choose l : ℂ_[p]) *
            (QAnalogue.qInt (1 + (p : ℂ_[p]) ^ 2)
              (prefixWeightProd (![2, 1, 1] : Fin 3 → ℕ) 1)) ^ ((l : ℤ) - 1) *
            QAnalogue.qInt (1 + (p : ℂ_[p]) ^ 2)
              ((![2, 1, 1] : Fin 3 → ℕ)
                ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide)))) ^ (1 - l) *
            qBernoulliPoly
              ((1 + (p : ℂ_[p]) ^ 2) ^ prefixWeightProd (![2, 1, 1] : Fin 3 → ℕ) 1) l
              (((![2, 1, 1] : Fin 3 → ℕ)
                ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))) : ℂ_[p]) * 0) *
            ∑ k ∈ prefixTupleBox (![2, 1, 1] : Fin 3 → ℕ) 1,
              (1 + (p : ℂ_[p]) ^ 2) ^
                  (prefixWeightSum (![2, 1, 1] : Fin 3 → ℕ) 1 k *
                    (![2, 1, 1] : Fin 3 → ℕ)
                      ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))) *
                    (l + 1)) *
                QAnalogue.qInt
                  ((1 + (p : ℂ_[p]) ^ 2) ^
                    (![2, 1, 1] : Fin 3 → ℕ)
                      ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))))
                  (∏ j : Fin (3 - 1),
                    prefixHatProd (![2, 1, 1] : Fin 3 → ℕ) 1 j * k j) ^ (1 - l) := by
  set q : ℂ_[p] := 1 + (p : ℂ_[p]) ^ 2
  set w : Fin 3 → ℕ := ![2, 1, 1]
  have hq : ‖(1 : ℂ_[p]) - q‖ < expRadius p := norm_one_sub_one_add_sq_prime_lt_expRadius p
  have hw : ∀ i : Fin 3, 1 ≤ w i := by intro i; fin_cases i <;> decide
  have hx : ‖(0 : ℂ_[p])‖ * ‖(1 : ℂ_[p]) - q‖ < expRadius p := by simp [expRadius_pos]
  refine ⟨hq, hw, ?_⟩
  rw [permQBernoulliSum_eq_permPowerSumBernoulliSum hq hx (by decide) hw 1 1,
    permPowerSumBernoulliSum_def]
  have hlast : w ((1 : Equiv.Perm (Fin 3)) (permLastIdx (by decide))) = 1 := by decide
  have hW' : prefixWeightProd w 1 = 2 := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hlast, hW', pow_one, mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero, QAnalogue.qInt_one_right, mul_one, qBernoulliPoly_zero_deg, Nat.choose_self,
    Nat.sub_self, pow_zero]
  have hpow0 :
      (∑ k ∈ prefixTupleBox w 1,
          q ^ (prefixWeightSum w 1 k * (0 + 1)) *
            QAnalogue.qInt q (∏ j : Fin (3 - 1), prefixHatProd w 1 j * k j)) = 0 := by
    simpa only [Nat.sub_zero, pow_one, mul_comm (0 + 1)] using
      prod_bracket_variant_two_one_one_eq_zero q
  have hpow1 : permSymmetricQPowerSum q w 1 1 1 =
      ∑ k ∈ prefixTupleBox w 1, q ^ (prefixWeightSum w 1 k * (1 + 1)) := by
    rw [permSymmetricQPowerSum_eq_sum_prefixTupleBox]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.sub_self, pow_zero, mul_one, mul_comm]
  rw [permSymmetricQPowerSum_two_one_one q, hpow0, mul_zero, zero_add, hpow1]
  intro heq
  have hprod_zero : (QAnalogue.qInt q 2) ^ ((0 : ℤ) - 1) * q = 0 := by linear_combination heq
  have hqInt2_ne : QAnalogue.qInt q 2 ≠ 0 :=
    qInt_ne_zero_of_norm_one_sub_lt_expRadius hq (by decide : 1 ≤ 2)
  exact mul_ne_zero (zpow_ne_zero _ hqInt2_ne) (ne_zero_of_norm_one_sub_lt_expRadius hq) hprod_zero

/-- Existential witness on $\mathbb{C}_p$ for every prime $p$ demonstrating that
`permQBernoulliSum` does not equal the intermediate expansion with $\prod_{j = 1}^{n - 1}$
replacing $\sum_{j = 1}^{n - 1}$ inside the $q$-bracket factor. -/
theorem exists_thm3_derivation_prod_typo_counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (q : ℂ_[p]) (w : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (m : ℕ) (x : ℂ_[p]),
      q ≠ 1 ∧ ‖1 - q‖ < expRadius p ∧ ‖x‖ * ‖1 - q‖ < expRadius p ∧ (∀ i, 1 ≤ w i) ∧
        permQBernoulliSum q m (by decide) w σ x ≠
          ∑ l ∈ Finset.range (m + 1),
            (m.choose l : ℂ_[p]) *
              (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((l : ℤ) - 1) *
              QAnalogue.qInt q (w (σ (permLastIdx (by decide)))) ^ (m - l) *
              qBernoulliPoly (q ^ prefixWeightProd w σ) l
                ((w (σ (permLastIdx (by decide))) : ℂ_[p]) * x) *
              ∑ k ∈ prefixTupleBox w σ,
                q ^ (prefixWeightSum w σ k *
                      w (σ (permLastIdx (by decide))) * (l + 1)) *
                  QAnalogue.qInt (q ^ w (σ (permLastIdx (by decide))))
                    (∏ j : Fin (3 - 1), prefixHatProd w σ j * k j) ^ (m - l) := by
  obtain ⟨hq, hw, hne⟩ := permQBernoulliSum_ne_prod_bracket_typo p
  exact ⟨1 + (p : ℂ_[p]) ^ 2, ![2, 1, 1], 1, 1, 0, one_add_sq_prime_ne_one p, hq,
    by simp [expRadius_pos], hw, hne⟩

end Erratum3Counterexample

end Papers.arxiv_1504_05499
