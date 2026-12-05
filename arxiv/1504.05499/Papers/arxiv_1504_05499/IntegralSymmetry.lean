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
# Symmetric $p$-adic $q$-Integral Identities for Exponential Generating Functions

This module formalizes Section 1 and the first half of Section 2 (Equations (2.1)–(2.2) and Theorem
2.1) of Dae San Kim and Taekyun Kim, *Some identities of symmetry for $q$-Bernoulli polynomials
under symmetric group of degree $n$* (`arXiv:1504.05499v1`).

In Section 1, we specialize the analytic $q$-bracket $[x]_q$, Kim's bosonic $p$-adic $q$-Volkenborn
integral $I_q(f) = \int_{\mathbb{Z}_p} f(x)\,\mathrm{d}\mu_q(x)$, and Carlitz's $q$-Bernoulli
numbers $\beta_{n, q}$ and polynomials $\beta_{n, q}(x)$ to $\mathbb{C}_p$, establishing both the
repaired integral identity $\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x + y]_q^n\,\mathrm{d}\mu_q(y)$
and universal as well as concrete counterexamples to the bound-variable typo $\mathrm{d}\mu_q(x)$
in Equation (1.6).

In Section 2, we define the permuted linear argument `Papers.arxiv_1504_05499.permLinearArg` and
the permuted exponential generating $q$-integral `Papers.arxiv_1504_05499.permExpGenIntegral`,
establish the single-sum and Euclidean block-sum limit representations of Equation (2.1) and the
finite-level $S_n$ tuple-box reindexing and limit identity of Equation (2.2), and deduce the
$S_n$-invariance of the permuted exponential generating $q$-integral over any complete ultrametric
extension $K / \mathbb{Q}_p$ as well as on $\mathbb{C}_p$, $\mathbb{Z}_p$, and
$\mathcal{O}_{\mathbb{C}_p}$.

## Main declarations

- **Section 1 on $\mathbb{C}_p$ and Equation (1.6) bound-variable analysis**:
  - `Papers.arxiv_1504_05499.tendsto_qBracket_padicComplex_one`,
    `Papers.arxiv_1504_05499.tendsto_qVolkenbornSum_one_padicComplex`,
    `Papers.arxiv_1504_05499.qVolkenbornIntegral_shift_padicComplex`: limit $\lim_{q \to 1} [x]_q =
    x$, Riemann-sum convergence, and the bosonic $q$-shift equation on $\mathbb{C}_p$.
  - `Papers.arxiv_1504_05499.qBernoulli_zero_padicComplex`,
    `Papers.arxiv_1504_05499.qBernoulli_umbral_padicComplex`,
    `Papers.arxiv_1504_05499.qBernoulliPoly_eq_sum_padicComplex`: Carlitz umbral recurrence and
    polynomial expansion on $\mathbb{C}_p$.
  - `Papers.arxiv_1504_05499.qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex`,
    `Papers.arxiv_1504_05499.qBernoulliPoly_padicInt_eq_qVolkenbornIntegral_padicComplex`: repaired
    $q$-Volkenborn integral representation $\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x +
    y]_q^n\,\mathrm{d}\mu_q(y)$ on $\mathbb{C}_p$ and on $\mathbb{Z}_p$.
  - `Papers.arxiv_1504_05499.qBernoulliPoly_ne_qVolkenbornIntegral_bound_x`,
    `Papers.arxiv_1504_05499.exists_eq6_bound_var_typo_counterexample`: disproof of the literal
    $\mathrm{d}\mu_q(x)$ bound-variable formula at $(n, x, y) = (1, 1, 0)$ for every prime $p$ and
    every $q \in \mathbb{C}_p$ with $\|1 - q\| < r_p$, together with the explicit non-unit-base
    witness $q = 1 + p^2$.
  - `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_add_one_pow_sub_padicComplex`,
    `Papers.arxiv_1504_05499.mul_qBernoulliPoly_one_sub_qBernoulli_padicComplex`: $q$-bracket
    moment shift differences and Carlitz polynomial difference identities at $x = 1$.
- **Section 2, Equations (2.1)–(2.2) and $S_n$-invariance of exponential generating
  $q$-integrals**:
  - `Papers.arxiv_1504_05499.permLinearArg`, `Papers.arxiv_1504_05499.norm_permLinearArg_le`,
    `Papers.arxiv_1504_05499.permExpGenIntegral`: permuted linear argument and permuted exponential
    generating $q$-integral.
  - `Papers.arxiv_1504_05499.tendsto_eq8_single_sum`,
    `Papers.arxiv_1504_05499.tendsto_eq8_double_block_sum`: single-sum and Euclidean block-sum
    limits for the inner $q$-Volkenborn exponential integral.
  - `Papers.arxiv_1504_05499.eq9_finite_sum_eq_fullTupleBox`,
    `Papers.arxiv_1504_05499.tendsto_eq9_permExpGenIntegral`: finite-level collapse onto
    `Papers.arxiv_1504_05499.fullTupleBox` and convergence to `permExpGenIntegral`.
  - `Papers.arxiv_1504_05499.permExpGenIntegral_symm`,
    `Papers.arxiv_1504_05499.thm1_qVolkenbornIntegral_exp_symm`,
    `Papers.arxiv_1504_05499.permExpGenIntegral_padicInt_symm`,
    `Papers.arxiv_1504_05499.thm1_qVolkenbornIntegral_exp_padicInt_symm`,
    `Papers.arxiv_1504_05499.permExpGenIntegral_padicComplexInt_symm`,
    `Papers.arxiv_1504_05499.permExpGenIntegral_two_three_zero_padicComplex_three`: $S_n$-symmetry
    over general $K$, over $\mathbb{C}_p$, unconditionally in $x$ for $x \in \mathbb{Z}_p$ or $x
    \in \mathcal{O}_{\mathbb{C}_p}$, and the $\mathbb{C}_3$ benchmark witness.

## Source correspondence

- `arXiv:1504.05499v1` (`main.tex`, lines 64–209):
  - Line 73 ($\lim_{q \to 1} [x]_q = x$):
    `Papers.arxiv_1504_05499.tendsto_qBracket_padicComplex_one`.
  - Equation (1.1) (line 78): `Papers.arxiv_1504_05499.tendsto_qVolkenbornSum_one_padicComplex`.
  - Equation (1.2) (line 84): `Papers.arxiv_1504_05499.qVolkenbornIntegral_shift_padicComplex`.
  - Lines 88–100 and Equation (1.3) (classical Bernoulli numbers and polynomials): Mathlib's
    `bernoulli_zero`, `sum_bernoulli`, and `Polynomial.bernoulli_def` (linked to $q = 1$ via
    `Padic.qBernoulli_one_left` and `Padic.qBernoulliPoly_one_q`).
  - Equation (1.4) (lines 106–109): `Papers.arxiv_1504_05499.qBernoulli_zero_padicComplex`,
    `Papers.arxiv_1504_05499.qBernoulli_umbral_padicComplex`.
  - Equation (1.5) (line 115): `Papers.arxiv_1504_05499.qBernoulliPoly_eq_sum_padicComplex`.
  - Equation (1.6) (line 122):
    `Papers.arxiv_1504_05499.qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex`,
    `Papers.arxiv_1504_05499.qBernoulliPoly_padicInt_eq_qVolkenbornIntegral_padicComplex`,
    `Papers.arxiv_1504_05499.qBernoulliPoly_ne_qVolkenbornIntegral_bound_x`,
    `Papers.arxiv_1504_05499.exists_eq6_bound_var_typo_counterexample`.
  - Equation (1.7) (lines 128–132):
    `Papers.arxiv_1504_05499.qVolkenbornIntegral_qBracket_add_one_pow_sub_padicComplex`.
  - Lines 138–141: `Papers.arxiv_1504_05499.qBernoulli_zero_padicComplex`,
    `Papers.arxiv_1504_05499.mul_qBernoulliPoly_one_sub_qBernoulli_padicComplex`.
  - Equation (2.1) (lines 155–169): `Papers.arxiv_1504_05499.permLinearArg`,
    `Papers.arxiv_1504_05499.tendsto_eq8_single_sum`,
    `Papers.arxiv_1504_05499.tendsto_eq8_double_block_sum`.
  - Equation (2.2) (lines 173–190): `Papers.arxiv_1504_05499.permExpGenIntegral`,
    `Papers.arxiv_1504_05499.eq9_finite_sum_eq_fullTupleBox`,
    `Papers.arxiv_1504_05499.tendsto_eq9_permExpGenIntegral`.
  - Theorem 2.1 (lines 195–209): `Papers.arxiv_1504_05499.permExpGenIntegral_symm`,
    `Papers.arxiv_1504_05499.thm1_qVolkenbornIntegral_exp_symm`,
    `Papers.arxiv_1504_05499.permExpGenIntegral_padicInt_symm`,
    `Papers.arxiv_1504_05499.thm1_qVolkenbornIntegral_exp_padicInt_symm`,
    `Papers.arxiv_1504_05499.permExpGenIntegral_padicComplexInt_symm`.

## Formalization notes

- **Equation (1.6) (line 122)**: The source writes $\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x +
  y]_q^n\,\mathrm{d}\mu_q(x)$, integrating with respect to $x$ rather than $y$ (so the right-hand
  side depends on the free variable $y$ instead of $x$). We formalize the intended integral in $y$
  in `Papers.arxiv_1504_05499.qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex` and
  `Papers.arxiv_1504_05499.qBernoulliPoly_padicInt_eq_qVolkenbornIntegral_padicComplex`, and show
  in `Papers.arxiv_1504_05499.qBernoulliPoly_ne_qVolkenbornIntegral_bound_x` and
  `Papers.arxiv_1504_05499.exists_eq6_bound_var_typo_counterexample` that the literal
  $\mathrm{d}\mu_q(x)$ expression disagrees with $\beta_{1, q}(1)$ at $y = 0$ for every prime $p$
  and every $q \in \mathbb{C}_p$ satisfying $\|1 - q\| < p^{-1/(p-1)}$.
- **Section 2 analytic convergence hypotheses (Equations (2.1)–(2.2) and Theorem 2.1)**: Throughout
  Section 2, $\mathbb{N}$ denotes positive integers ($1 \le n$ and $1 \le w_i$), and the analytic
  expressions $q^z$, $[z]_q$, and $e^{[z]_q t}$ require $\|1 - q\| < p^{-1/(p-1)}$, $\|x\| \cdot
  \|1 - q\| < p^{-1/(p-1)}$, and $\max(1, \|x\|) \cdot \|t\| < p^{-1/(p-1)}$ (which simplify to
  $\|1 - q\| < p^{-1/(p-1)}$ and $\|t\| < p^{-1/(p-1)}$ whenever $\|x\| \le 1$, e.g. for $x \in
  \mathbb{Z}_p$ or $x \in \mathcal{O}_{\mathbb{C}_p}$).
-/

@[expose] public section

open Filter Topology Finset

namespace Papers.arxiv_1504_05499

open Padic PadicInt

/-! ### 1. Section 1 on $\mathbb{C}_p$: $q$-Volkenborn integrals, Carlitz $q$-Bernoulli polynomials,
and Equation (1.6) bound-variable analysis -/

private lemma norm_padicInt_cast_padicComplex_le_one {p : ℕ} [Fact p.Prime] (y : ℤ_[p]) :
    ‖algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])‖ ≤ 1 := by
  rw [norm_algebraMap', PadicInt.norm_coe]
  exact PadicInt.norm_le_one y

private lemma norm_padicInt_cast_padicComplex_mul_lt {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (y : ℤ_[p]) :
    ‖algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])‖ * ‖1 - q‖ < expRadius p :=
  (mul_le_of_le_one_left (norm_nonneg _) (norm_padicInt_cast_padicComplex_le_one y)).trans_lt hq

/-- Classical limit $\lim_{q \to 1} [x]_q = x$ on $\mathbb{C}_p$ for any $x \in \mathbb{C}_p$. -/
theorem tendsto_qBracket_padicComplex_one {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) :
    Tendsto (fun q : ℂ_[p] ↦ qBracket q x) (𝓝 1) (𝓝 x) :=
  tendsto_qBracket_one (p := p) x

/-- Convergence of the normalized $p$-adic $q$-Riemann sums $[p^N]_q^{-1} \sum_{x=0}^{p^N - 1}
f(x) q^x$ to Kim's bosonic $q$-Volkenborn integral $\int_{\mathbb{Z}_p} f(x)\,\mathrm{d}\mu_q(x)$
for $f \in C^1(\mathbb{Z}_p, \mathbb{C}_p)$ and $\|1 - q\| < p^{-1/(p-1)}$. -/
theorem tendsto_qVolkenbornSum_one_padicComplex {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] → ℂ_[p]} (hf : ContDiffOne f) {q : ℂ_[p]}
    (hq : ‖1 - q‖ < Padic.expRadius p) :
    Tendsto
      (fun N : ℕ ↦
        (QAnalogue.qInt q (p ^ N))⁻¹ * ∑ x ∈ Finset.range (p ^ N), f (x : ℤ_[p]) * q ^ x)
      atTop (𝓝 (qVolkenbornIntegral p q f)) :=
  (hf.tendsto_qVolkenbornSum hq (le_refl 1)).congr fun N ↦ by rw [qVolkenbornSum_def, one_mul]

/-- Bosonic $q$-shift difference equation $q I_q(f_1) - I_q(f) = (q - 1) f(0) +
\frac{q - 1}{\log_p q} f'(0)$ for $f \in C^1(\mathbb{Z}_p, \mathbb{C}_p)$ and $q \in \mathbb{C}_p$
with $\|1 - q\| < p^{-1/(p-1)}$ and $q \neq 1$. -/
theorem qVolkenbornIntegral_shift_padicComplex {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] → ℂ_[p]} (hf : ContDiffOne f) {q : ℂ_[p]}
    (hq : ‖1 - q‖ < Padic.expRadius p) (hq1 : q ≠ 1) :
    q * qVolkenbornIntegral p q (fun x ↦ f (x + 1)) - qVolkenbornIntegral p q f =
      (q - 1) * f 0 + ((q - 1) / Padic.qLog q) * padicDeriv f 0 :=
  hf.qVolkenbornIntegral_shift hq hq1

/-- Zeroth Carlitz $q$-Bernoulli number $\beta_{0, q} = 1$ on $\mathbb{C}_p$. -/
theorem qBernoulli_zero_padicComplex {p : ℕ} [Fact p.Prime] (q : ℂ_[p]) :
    qBernoulli q 0 = 1 :=
  qBernoulli_zero q

/-- Carlitz's umbral recurrence $q \sum_{l=0}^n \binom{n}{l} q^l \beta_{l, q} - \beta_{n, q} =
\delta_{n, 1}$ on $\mathbb{C}_p$ for $1 \le n$ and $\|1 - q\| < p^{-1/(p-1)}$. -/
theorem qBernoulli_umbral_padicComplex {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) :
    q * (∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ_[p]) * q ^ l * qBernoulli q l) -
      qBernoulli q n = if n = 1 then 1 else 0 := by
  refine qBernoulli_umbral hn ?_
  rcases eq_or_ne q 1 with rfl | hq1
  · exact Or.inl rfl
  · exact Or.inr (pow_ne_one_of_norm_one_sub_lt_expRadius hq hq1 (by omega))

/-- Power-scaling binomial expansion $\beta_{n, q}(x) = \sum_{l=0}^n \binom{n}{l} q^{l x}
[x]_q^{n - l} \beta_{l, q}$ on $\mathbb{C}_p$ for $\|1 - q\| < p^{-1/(p-1)}$ and
$\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$. -/
theorem qBernoulliPoly_eq_sum_padicComplex {p : ℕ} [Fact p.Prime] {q x : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (n : ℕ) :
    qBernoulliPoly q n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℂ_[p]) * qPow q ((l : ℂ_[p]) * x) * qBracket q x ^ (n - l) *
          qBernoulli q l :=
  qBernoulliPoly_eq_sum_qPow_mul (p := p) hq hx n

/-- Kim's $q$-Volkenborn integral representation $\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x + y]_q^n
\,\mathrm{d}\mu_q(y)$ on $\mathbb{C}_p$ for $\|1 - q\| < p^{-1/(p-1)}$ and
$\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$. -/
theorem qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex {p : ℕ} [Fact p.Prime] {q x : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (n : ℕ) :
    qBernoulliPoly q n x =
      PadicInt.qVolkenbornIntegral p q
        (fun y : ℤ_[p] ↦ qBracket q (x + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) ^ n) :=
  (PadicInt.qVolkenbornIntegral_qBracket_add_pow hq hx n).symm

/-- For $p$-adic integer arguments $x \in \mathbb{Z}_p$, the integral representation
$\beta_{n, q}(x) = \int_{\mathbb{Z}_p} [x + y]_q^n\,\mathrm{d}\mu_q(y)$ on $\mathbb{C}_p$ holds
under $\|1 - q\| < p^{-1/(p-1)}$ alone. -/
theorem qBernoulliPoly_padicInt_eq_qVolkenbornIntegral_padicComplex {p : ℕ} [Fact p.Prime]
    {q : ℂ_[p]} (hq : ‖1 - q‖ < expRadius p) (x : ℤ_[p]) (n : ℕ) :
    qBernoulliPoly q n (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) =
      PadicInt.qVolkenbornIntegral p q
        (fun y : ℤ_[p] ↦
          qBracket q
            (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) ^ n) :=
  qBernoulliPoly_eq_qVolkenbornIntegral_padicComplex hq
    (norm_padicInt_cast_padicComplex_mul_lt hq x) n

/-- Disproof of the literal bound-variable formula $\beta_{n, q}(x) = \int_{\mathbb{Z}_p}
[x + y]_q^n\,\mathrm{d}\mu_q(x)$: for every prime $p$ and every $q \in \mathbb{C}_p$ satisfying
$\|1 - q\| < p^{-1/(p-1)}$, evaluating at $n = 1$, $x = 1$, and $y = 0$ yields
$\beta_{1, q}(1) \neq \int_{\mathbb{Z}_p} [x + 0]_q^1\,\mathrm{d}\mu_q(x)$. -/
theorem qBernoulliPoly_ne_qVolkenbornIntegral_bound_x {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) :
    qBernoulliPoly q 1 1 ≠
      PadicInt.qVolkenbornIntegral p q
        (fun x : ℤ_[p] ↦
          qBracket q
            (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) +
              algebraMap ℚ_[p] ℂ_[p] ((0 : ℤ_[p]) : ℚ_[p])) ^ 1) := by
  have h1q : 1 + q ≠ 0 := by
    intro h0
    have hq_eq : q = -1 := eq_neg_of_add_eq_zero_right h0
    have hq1 : q ≠ 1 := by
      rw [hq_eq]
      norm_num
    exact pow_ne_one_of_norm_one_sub_lt_expRadius hq hq1 (by decide : 1 ≤ 2)
      (by rw [hq_eq, neg_one_sq])
  have hrhs :
      PadicInt.qVolkenbornIntegral p q
        (fun x : ℤ_[p] ↦
          qBracket q
            (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) +
              algebraMap ℚ_[p] ℂ_[p] ((0 : ℤ_[p]) : ℚ_[p])) ^ 1) =
        qBernoulli q 1 := by
    rw [PadicInt.qVolkenbornIntegral_congr fun x ↦ by
      rw [PadicInt.coe_zero, map_zero, add_zero]]
    exact PadicInt.qVolkenbornIntegral_qBracket_pow hq 1
  rw [hrhs]
  intro heq
  have hshift := mul_qBernoulliPoly_one_sub_qBernoulli (p := p) hq (le_refl 1)
  simp only [↓reduceIte] at hshift
  rw [heq, qBernoulli_one_right h1q] at hshift
  have h2q : (2 : ℂ_[p]) * q = 0 := by
    have hmul : (q * -(1 + q)⁻¹ - -(1 + q)⁻¹) * (1 + q) = 1 * (1 + q) :=
      congrArg (· * (1 + q)) hshift
    field_simp [h1q] at hmul
    linear_combination -hmul
  have hq0 : q = 0 := (mul_eq_zero.mp h2q).resolve_left (by norm_num)
  rw [hq0, sub_zero, norm_one] at hq
  exact lt_irrefl (1 : ℝ) (hq.trans expRadius_lt_one)

/-- Explicit non-unit-base counterexample to the $\mathrm{d}\mu_q(x)$ bound-variable formula on
$\mathbb{C}_p$: for every prime $p$, $q = 1 + p^2 \in \mathbb{C}_p$ satisfies $q \neq 1$,
$\|1 - q\| < p^{-1/(p-1)}$, and $\beta_{1, q}(1) \neq \int_{\mathbb{Z}_p} [x + 0]_q^1\,
\mathrm{d}\mu_q(x)$. -/
theorem exists_eq6_bound_var_typo_counterexample (p : ℕ) [hp : Fact p.Prime] :
    ∃ (q : ℂ_[p]) (n : ℕ) (x : ℂ_[p]) (y : ℤ_[p]),
      q = 1 + (p : ℂ_[p]) ^ 2 ∧ q ≠ 1 ∧ ‖1 - q‖ < expRadius p ∧
        qBernoulliPoly q n x ≠
          PadicInt.qVolkenbornIntegral p q
            (fun x' : ℤ_[p] ↦
              qBracket q
                (algebraMap ℚ_[p] ℂ_[p] (x' : ℚ_[p]) +
                  algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) ^ n) := by
  let q : ℂ_[p] := 1 + (p : ℂ_[p]) ^ 2
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hq1 : q ≠ 1 := fun h ↦ pow_ne_zero 2 hp_ne (add_eq_left.mp h)
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ :=
    (TauCeti.norm_natCast_eq_norm_padic (p := p) (K := ℂ_[p]) p).trans (by simp)
  have hq_lt : ‖1 - q‖ < expRadius p := by
    dsimp only [q]
    rw [show (1 : ℂ_[p]) - (1 + (p : ℂ_[p]) ^ 2) = -((p : ℂ_[p]) ^ 2) by ring,
      norm_neg, norm_pow, hp_norm, inv_pow, expRadius_def,
      ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_neg (by positivity)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
    rw [Nat.cast_ofNat, neg_div, neg_lt_neg_iff, div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨q, 1, 1, 0, rfl, hq1, hq_lt, qBernoulliPoly_ne_qVolkenbornIntegral_bound_x hq_lt⟩

/-- Shift difference $q \int_{\mathbb{Z}_p} [x + 1]_q^n\,\mathrm{d}\mu_q(x) -
\int_{\mathbb{Z}_p} [x]_q^n\,\mathrm{d}\mu_q(x)$ on $\mathbb{C}_p$ for
$\|1 - q\| < p^{-1/(p-1)}$. -/
theorem qVolkenbornIntegral_qBracket_add_one_pow_sub_padicComplex {p : ℕ} [Fact p.Prime]
    {q : ℂ_[p]} (hq : ‖1 - q‖ < Padic.expRadius p) (n : ℕ) :
    q * qVolkenbornIntegral p q
          (fun x ↦ Padic.qBracket q (algebraMap ℚ_[p] ℂ_[p] ((x + 1 : ℤ_[p]) : ℚ_[p])) ^ n) -
        qVolkenbornIntegral p q
          (fun x ↦ Padic.qBracket q (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) ^ n) =
      if n = 0 then q - 1 else if n = 1 then 1 else 0 :=
  qVolkenbornIntegral_qBracket_add_one_pow_sub (p := p) hq n

/-- Carlitz polynomial difference identity $q \beta_{n, q}(1) - \beta_{n, q} = \delta_{n, 1}$ on
$\mathbb{C}_p$ for $1 \le n$ and $\|1 - q\| < p^{-1/(p-1)}$. -/
theorem mul_qBernoulliPoly_one_sub_qBernoulli_padicComplex {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) :
    q * qBernoulliPoly q n 1 - qBernoulli q n = if n = 1 then 1 else 0 :=
  mul_qBernoulliPoly_one_sub_qBernoulli (p := p) hq hn

/-! ### 2. Section 2: Permuted linear arguments, exponential generating $q$-integrals, and $S_n$
symmetry -/

section PermDefs

/-- Permuted linear argument
$\left(\prod_{j=1}^{n-1} w_{\sigma(j)}\right) y + \left(\prod_{j=1}^n w_j\right) x +
w_{\sigma(n)} \sum_{j=1}^{n-1} \left(\prod_{i \neq j} w_{\sigma(i)}\right) k_j$ inside the analytic
$q$-bracket of the exponential generating $q$-integral. -/
noncomputable def permLinearArg {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (x : K) (k : Fin (n - 1) → ℕ) (y : ℤ_[p]) : K :=
  (prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
    (fullWeightProd w : K) * x +
    ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)

/-- Definitional unfolding of `permLinearArg`. -/
theorem permLinearArg_def {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (x : K) (k : Fin (n - 1) → ℕ) (y : ℤ_[p]) :
    permLinearArg hn w σ x k y =
      (prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
        (fullWeightProd w : K) * x +
        ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K) :=
  rfl

/-- Ultrametric norm bound `‖permLinearArg hn w σ x k y‖ ≤ max 1 ‖x‖` for every $y \in \mathbb{Z}_p$
and multi-index $k$. -/
theorem norm_permLinearArg_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (k : Fin (n - 1) → ℕ) (y : ℤ_[p]) :
    ‖permLinearArg hn w σ x k y‖ ≤ max 1 ‖x‖ := by
  rw [permLinearArg_def]
  have hy_le : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap', PadicInt.norm_coe]
    exact PadicInt.norm_le_one y
  have h1 : ‖(prefixWeightProd w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans hy_le
  have h2 : ‖(fullWeightProd w : K) * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg x) (IsUltrametricDist.norm_natCast_le_one K _)
  have h3 :
      ‖((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one K _
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 h2))
      (h3.trans (le_max_left 1 ‖x‖)))

/-- Permuted exponential generating $p$-adic $q$-integral indexed by $\sigma \in S_n$. -/
noncomputable def permExpGenIntegral (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q t : K) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) : K :=
  (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ *
    ∑ k ∈ prefixTupleBox w σ,
      q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
        qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
          (fun y : ℤ_[p] ↦ Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k y) * t))

/-- Definitional unfolding of `permExpGenIntegral`. -/
theorem permExpGenIntegral_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q t : K) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) :
    permExpGenIntegral p q t hn w σ x =
      (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
            qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
              (fun y : ℤ_[p] ↦
                Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k y) * t)) :=
  rfl

end PermDefs

section Eq8AndEq9

/-- Finite-level algebraic collapse of the nested prefix-tuple and Euclidean block sums onto the
$\sigma$-independent Cartesian box `fullTupleBox w`. -/
theorem eq9_finite_sum_eq_fullTupleBox (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q t : K) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (x : K) (N : ℕ) :
    (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
            ((QAnalogue.qInt (q ^ prefixWeightProd w σ)
                (w (σ (permLastIdx hn)) * p ^ N))⁻¹ *
              ∑ m ∈ Finset.range (w (σ (permLastIdx hn))),
                ∑ y ∈ Finset.range (p ^ N),
                  Padic.exp
                      (Padic.qBracket q
                        (permLinearArg hn w σ x k
                          ((m + w (σ (permLastIdx hn)) * y : ℕ) : ℤ_[p])) * t) *
                    q ^ (prefixWeightProd w σ *
                      (m + w (σ (permLastIdx hn)) * y))) =
      (QAnalogue.qInt q (fullWeightProd w * p ^ N))⁻¹ *
        ∑ K_tup ∈ fullTupleBox w,
          ∑ y ∈ Finset.range (p ^ N),
            q ^ (fullWeightProd w * y + fullWeightSum w K_tup) *
              Padic.exp
                (Padic.qBracket q
                  ((fullWeightProd w : K) *
                      (algebraMap ℚ_[p] K ((y : ℤ_[p]) : ℚ_[p]) + x) +
                    (fullWeightSum w K_tup : K)) * t) := by
  set P := prefixWeightProd w σ
  set W_n := w (σ (permLastIdx hn))
  set W := fullWeightProd w
  have hPW : P * W_n = W := prefixWeightProd_mul_last hn w σ
  have hpref :
      (QAnalogue.qInt q P)⁻¹ * (QAnalogue.qInt (q ^ P) (W_n * p ^ N))⁻¹ =
        (QAnalogue.qInt q (W * p ^ N))⁻¹ := by
    rw [mul_comm, ← mul_inv_rev, ← QAnalogue.qInt_mul, ← mul_assoc, hPW]
  simp_rw [mul_left_comm (q ^ (W_n * prefixWeightSum w σ _))
    (QAnalogue.qInt (q ^ P) (W_n * p ^ N))⁻¹, ← Finset.mul_sum, ← mul_assoc, hpref]
  congr 1
  let G : ℕ → ℕ → K := fun y s ↦
    q ^ (W * y + s) *
      Padic.exp
        (Padic.qBracket q
          ((W : K) * (algebraMap ℚ_[p] K ((y : ℤ_[p]) : ℚ_[p]) + x) + (s : K)) * t)
  have hterm :
      ∀ (k : Fin (n - 1) → ℕ) (m y : ℕ),
        q ^ (W_n * prefixWeightSum w σ k) *
            (Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k ((m + W_n * y : ℕ) : ℤ_[p])) *
                t) * q ^ (P * (m + W_n * y))) =
          G y (P * m + W_n * prefixWeightSum w σ k) := by
    intro k m y
    have hexp_nat :
        W_n * prefixWeightSum w σ k + P * (m + W_n * y) =
          W * y + (P * m + W_n * prefixWeightSum w σ k) := by
      rw [mul_add, ← mul_assoc, hPW]
      ring
    have harg :
        permLinearArg hn w σ x k ((m + W_n * y : ℕ) : ℤ_[p]) =
          (W : K) * (algebraMap ℚ_[p] K ((y : ℤ_[p]) : ℚ_[p]) + x) +
            ((P * m + W_n * prefixWeightSum w σ k : ℕ) : K) := by
      rw [permLinearArg_def, Nat.cast_add, Nat.cast_mul, PadicInt.coe_add, PadicInt.coe_mul,
        PadicInt.coe_natCast m, PadicInt.coe_natCast W_n, map_add, map_mul,
        map_natCast (algebraMap ℚ_[p] K) m, map_natCast (algebraMap ℚ_[p] K) W_n]
      have hPW_cast : (P : K) * (W_n : K) = (W : K) := by rw [← Nat.cast_mul, hPW]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linear_combination (algebraMap ℚ_[p] K ((y : ℤ_[p]) : ℚ_[p])) * hPW_cast
    dsimp only [G]
    rw [harg, mul_comm (Padic.exp _), ← mul_assoc, ← pow_add, hexp_nat]
  have hlhs :
      (∑ k ∈ prefixTupleBox w σ,
          q ^ (W_n * prefixWeightSum w σ k) *
            ∑ m ∈ Finset.range W_n,
              ∑ y ∈ Finset.range (p ^ N),
                Padic.exp
                    (Padic.qBracket q (permLinearArg hn w σ x k ((m + W_n * y : ℕ) : ℤ_[p])) *
                      t) *
                  q ^ (P * (m + W_n * y))) =
        ∑ y ∈ Finset.range (p ^ N),
          ∑ k ∈ prefixTupleBox w σ,
            ∑ m ∈ Finset.range W_n,
              G y (P * m + W_n * prefixWeightSum w σ k) := by
    simp_rw [Finset.mul_sum, hterm]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hlhs, Finset.sum_congr rfl fun y _ ↦
    sum_prefixTupleBox_range_eq_sum_fullTupleBox hn w σ (G y), Finset.sum_comm]

private lemma tendsto_sum_atTop {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma contDiffOne_exp_qBracket_permLinearArg {q t x : K}
    (hq : ‖1 - q‖ < Padic.expRadius p) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    ContDiffOne
      (fun y : ℤ_[p] ↦ Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k y) * t)) := by
  have hmax_q : max 1 ‖x‖ * ‖1 - q‖ < Padic.expRadius p := by
    rw [max_mul_of_nonneg 1 ‖x‖ (norm_nonneg _), one_mul]
    exact max_lt hq hx
  set z : K :=
    (fullWeightProd w : K) * x +
      ((w (σ (permLastIdx hn)) * prefixWeightSum w σ k : ℕ) : K)
  set c : K := (prefixWeightProd w σ : K)
  have hz_le : ‖z‖ ≤ max 1 ‖x‖ := by
    dsimp only [z]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg x)
        (IsUltrametricDist.norm_natCast_le_one K _)).trans (le_max_right 1 ‖x‖)
    · exact (IsUltrametricDist.norm_natCast_le_one K _).trans (le_max_left 1 ‖x‖)
  have hz_lt : ‖z‖ * ‖1 - q‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _)).trans_lt hmax_q
  have hc_le : ‖c‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  have hf : ContDiffOne (fun y : ℤ_[p] ↦ Padic.qBracket q (permLinearArg hn w σ x k y)) := by
    have hrew :
        (fun y : ℤ_[p] ↦ Padic.qBracket q (permLinearArg hn w σ x k y)) =
          fun y : ℤ_[p] ↦ Padic.qBracket q (z + c * algebraMap ℚ_[p] K (y : ℚ_[p])) := by
      ext y
      rw [permLinearArg_def]
      dsimp only [z, c]
      ring_nf
    rw [hrew]
    exact Padic.contDiffOne_qBracket_affine hq hz_lt hc_le
  have hf_norm : ‖hf.toContinuousMap‖ ≤ max 1 ‖x‖ := by
    refine (ContinuousMap.norm_le _ (le_max_of_le_left zero_le_one)).mpr fun y ↦ ?_
    rw [congrFun hf.coe_toContinuousMap y]
    have harg_lt : ‖permLinearArg hn w σ x k y‖ * ‖1 - q‖ < Padic.expRadius p :=
      (mul_le_mul_of_nonneg_right (norm_permLinearArg_le hn w σ x k y)
        (norm_nonneg _)).trans_lt hmax_q
    rw [Padic.norm_qBracket_eq hq harg_lt]
    exact norm_permLinearArg_le hn w σ x k y
  have ht_f : max 1 ‖hf.toContinuousMap‖ * ‖t‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right (max_le (le_max_left 1 ‖x‖) hf_norm)
      (norm_nonneg t)).trans_lt ht
  exact (hf.qVolkenbornIntegral_exp_mul_eq_tsum hq ht_f).1

/-- Single-sum $q$-Volkenborn limit representation for the inner exponential generating integral at
base $q^{w_{\sigma(1)} \cdots w_{\sigma(n-1)}}$. -/
theorem tendsto_eq8_single_sum {q t x : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) :
    Tendsto
      (fun N : ℕ ↦
        (QAnalogue.qInt (q ^ prefixWeightProd w σ) (p ^ N))⁻¹ *
          ∑ y ∈ Finset.range (p ^ N),
            Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k (y : ℤ_[p])) * t) *
              q ^ (prefixWeightProd w σ * y))
      atTop
      (𝓝 (qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
        (fun y : ℤ_[p] ↦ Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k y) * t)))) := by
  have hF := contDiffOne_exp_qBracket_permLinearArg hq hx ht hn w σ k
  have hqP := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  refine (hF.tendsto_qVolkenbornSum hqP (le_refl 1)).congr fun N ↦ ?_
  rw [qVolkenbornSum_def, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [← pow_mul]

/-- Euclidean double-block-sum limit representation at block scale $w_{\sigma(n)}$ for the inner
exponential generating $q$-Volkenborn integral when $1 \le w_i$ for all $i$. -/
theorem tendsto_eq8_double_block_sum {q t x : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p)
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) :
    Tendsto
      (fun N : ℕ ↦
        (QAnalogue.qInt (q ^ prefixWeightProd w σ)
            (w (σ (permLastIdx hn)) * p ^ N))⁻¹ *
          ∑ m ∈ Finset.range (w (σ (permLastIdx hn))),
            ∑ y ∈ Finset.range (p ^ N),
              Padic.exp
                  (Padic.qBracket q
                    (permLinearArg hn w σ x k
                      ((m + w (σ (permLastIdx hn)) * y : ℕ) : ℤ_[p])) * t) *
                q ^ (prefixWeightProd w σ *
                  (m + w (σ (permLastIdx hn)) * y)))
      atTop
      (𝓝 (qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
        (fun y : ℤ_[p] ↦ Padic.exp (Padic.qBracket q (permLinearArg hn w σ x k y) * t)))) := by
  have hF := contDiffOne_exp_qBracket_permLinearArg hq hx ht hn w σ k
  have hqP := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd w σ)
  refine (hF.tendsto_qVolkenbornSum hqP (hw (σ (permLastIdx hn)))).congr fun N ↦ ?_
  rw [qVolkenbornSum_def, ← sum_range_add_mul_eq_sum_range_mul]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [← pow_mul]

/-- The $\sigma$-independent `fullTupleBox` sequence converges as $N \to \infty$ to
`permExpGenIntegral p q t hn w σ x` for every $\sigma \in S_n$. -/
theorem tendsto_eq9_permExpGenIntegral {q t x : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p)
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (σ : Equiv.Perm (Fin n)) :
    Tendsto
      (fun N : ℕ ↦
        (QAnalogue.qInt q (fullWeightProd w * p ^ N))⁻¹ *
          ∑ K_tup ∈ fullTupleBox w,
            ∑ y ∈ Finset.range (p ^ N),
              q ^ (fullWeightProd w * y + fullWeightSum w K_tup) *
                Padic.exp
                  (Padic.qBracket q
                    ((fullWeightProd w : K) *
                        (algebraMap ℚ_[p] K ((y : ℤ_[p]) : ℚ_[p]) + x) +
                      (fullWeightSum w K_tup : K)) * t))
      atTop (𝓝 (permExpGenIntegral p q t hn w σ x)) := by
  simp_rw [← eq9_finite_sum_eq_fullTupleBox p q t hn w σ x]
  rw [permExpGenIntegral_def]
  exact (tendsto_sum_atTop _ fun k _ ↦
    (tendsto_eq8_double_block_sum hq hx ht hn hw σ k).const_mul _).const_mul _

/-- Symmetry under the symmetric group $S_n$: in any complete ultrametric extension
$K / \mathbb{Q}_p$, `permExpGenIntegral p q t hn w σ x` takes the same value for all permutations
$\sigma, \tau \in S_n$. -/
theorem permExpGenIntegral_symm {q t x : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p)
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (σ τ : Equiv.Perm (Fin n)) :
    permExpGenIntegral p q t hn w σ x = permExpGenIntegral p q t hn w τ x :=
  tendsto_nhds_unique (tendsto_eq9_permExpGenIntegral hq hx ht hn hw σ)
    (tendsto_eq9_permExpGenIntegral hq hx ht hn hw τ)

end Eq8AndEq9

section PadicComplexSpecializations

private lemma norm_padicComplexInt_le_one {p : ℕ} [Fact p.Prime] (x : 𝓞_ℂ_[p]) :
    ‖(x : ℂ_[p])‖ ≤ 1 := by
  have hv : (PadicComplex.valued p).v (x : ℂ_[p]) ≤ 1 := (PadicComplexInt.integers p).map_le_one x
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def,
    show Valuation.RankLeOne.hom' (v := (PadicComplex.valued p).v) =
      Valuation.RankOne.hom (PadicComplex.valued p).v from rfl,
    PadicComplex.RankOne.hom_eq_embedding, Valuation.embedding_restrict]
  exact_mod_cast hv

/-- Expanded $\mathbb{C}_p$ statement of $S_n$-invariance for the permuted exponential generating
$p$-adic $q$-integral over `prefixTupleBox` when $\|1 - q\| < p^{-1/(p-1)}$,
$\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$, $\max(1, \|x\|) \cdot \|t\| < p^{-1/(p-1)}$, $1 \le n$,
and $1 \le w_i$. -/
theorem thm1_qVolkenbornIntegral_exp_symm {p : ℕ} [Fact p.Prime] {q t x : ℂ_[p]}
    (hq : ‖1 - q‖ < Padic.expRadius p) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (σ τ : Equiv.Perm (Fin n)) :
    (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
            qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
              (fun y : ℤ_[p] ↦
                Padic.exp
                  (Padic.qBracket q
                    ((prefixWeightProd w σ : ℂ_[p]) *
                        algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]) +
                      (fullWeightProd w : ℂ_[p]) * x +
                      ((w (σ (permLastIdx hn)) *
                        prefixWeightSum w σ k : ℕ) : ℂ_[p])) * t)) =
      (QAnalogue.qInt q (prefixWeightProd w τ))⁻¹ *
        ∑ k ∈ prefixTupleBox w τ,
          q ^ (w (τ (permLastIdx hn)) * prefixWeightSum w τ k) *
            qVolkenbornIntegral p (q ^ prefixWeightProd w τ)
              (fun y : ℤ_[p] ↦
                Padic.exp
                  (Padic.qBracket q
                    ((prefixWeightProd w τ : ℂ_[p]) *
                        algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]) +
                      (fullWeightProd w : ℂ_[p]) * x +
                      ((w (τ (permLastIdx hn)) *
                        prefixWeightSum w τ k : ℕ) : ℂ_[p])) * t)) :=
  permExpGenIntegral_symm hq hx ht hn hw σ τ

/-- For $x \in \mathbb{Z}_p$, `permExpGenIntegral` on $\mathbb{C}_p$ is $S_n$-invariant under
$\|1 - q\| < p^{-1/(p-1)}$ and $\|t\| < p^{-1/(p-1)}$ alone, with no norm hypothesis on $x$. -/
theorem permExpGenIntegral_padicInt_symm {p : ℕ} [Fact p.Prime] {q t : ℂ_[p]}
    (hq : ‖1 - q‖ < Padic.expRadius p) (ht : ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (x : ℤ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    permExpGenIntegral p q t hn w σ (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) =
      permExpGenIntegral p q t hn w τ (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) := by
  have hx_le : ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap', PadicInt.norm_coe]
    exact PadicInt.norm_le_one x
  refine permExpGenIntegral_symm hq
    ((mul_le_of_le_one_left (norm_nonneg _) hx_le).trans_lt hq) ?_ hn hw σ τ
  rwa [max_eq_left hx_le, one_mul]

/-- Expanded $\mathbb{C}_p$ statement of $S_n$-invariance for $x \in \mathbb{Z}_p$ requiring only
$\|1 - q\| < p^{-1/(p-1)}$, $\|t\| < p^{-1/(p-1)}$, $1 \le n$, and $1 \le w_i$. -/
theorem thm1_qVolkenbornIntegral_exp_padicInt_symm {p : ℕ} [Fact p.Prime] {q t : ℂ_[p]}
    (hq : ‖1 - q‖ < Padic.expRadius p) (ht : ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (x : ℤ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    (QAnalogue.qInt q (prefixWeightProd w σ))⁻¹ *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (w (σ (permLastIdx hn)) * prefixWeightSum w σ k) *
            qVolkenbornIntegral p (q ^ prefixWeightProd w σ)
              (fun y : ℤ_[p] ↦
                Padic.exp
                  (Padic.qBracket q
                    ((prefixWeightProd w σ : ℂ_[p]) *
                        algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]) +
                      (fullWeightProd w : ℂ_[p]) *
                        algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) +
                      ((w (σ (permLastIdx hn)) *
                        prefixWeightSum w σ k : ℕ) : ℂ_[p])) * t)) =
      (QAnalogue.qInt q (prefixWeightProd w τ))⁻¹ *
        ∑ k ∈ prefixTupleBox w τ,
          q ^ (w (τ (permLastIdx hn)) * prefixWeightSum w τ k) *
            qVolkenbornIntegral p (q ^ prefixWeightProd w τ)
              (fun y : ℤ_[p] ↦
                Padic.exp
                  (Padic.qBracket q
                    ((prefixWeightProd w τ : ℂ_[p]) *
                        algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]) +
                      (fullWeightProd w : ℂ_[p]) *
                        algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) +
                      ((w (τ (permLastIdx hn)) *
                        prefixWeightSum w τ k : ℕ) : ℂ_[p])) * t)) :=
  permExpGenIntegral_padicInt_symm hq ht hn hw x σ τ

/-- For integral elements $x \in \mathcal{O}_{\mathbb{C}_p}$, `permExpGenIntegral` on $\mathbb{C}_p$
is $S_n$-invariant under $\|1 - q\| < p^{-1/(p-1)}$ and $\|t\| < p^{-1/(p-1)}$ alone. -/
theorem permExpGenIntegral_padicComplexInt_symm {p : ℕ} [Fact p.Prime] {q t : ℂ_[p]}
    (hq : ‖1 - q‖ < Padic.expRadius p) (ht : ‖t‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (x : 𝓞_ℂ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    permExpGenIntegral p q t hn w σ (x : ℂ_[p]) =
      permExpGenIntegral p q t hn w τ (x : ℂ_[p]) := by
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := norm_padicComplexInt_le_one x
  refine permExpGenIntegral_symm hq
    ((mul_le_of_le_one_left (norm_nonneg _) hx_le).trans_lt hq) ?_ hn hw σ τ
  rwa [max_eq_left hx_le, one_mul]

/-- Concrete $3$-adic benchmark on $\mathbb{C}_3$ at $q = 4$, $t = 0$, $n = 2$, and $w = (2, 3)$:
both the identity permutation and the transposition $\mathrm{swap}(0, 1) \in S_2$ evaluate
`permExpGenIntegral` to $13 \in \mathbb{C}_3$. -/
theorem permExpGenIntegral_two_three_zero_padicComplex_three :
    permExpGenIntegral 3 (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![2, 3] 1 0 = 13 ∧
      permExpGenIntegral 3 (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![2, 3] (Equiv.swap 0 1) 0 = 13 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using
      (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans (Padic.norm_p (p := 3))
  have hq4 : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 := by
    rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, h3]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  have h1 : permExpGenIntegral 3 (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![2, 3] 1 0 = 13 := by
    rw [permExpGenIntegral_def]
    simp only [mul_zero, Padic.exp_zero]
    have hqP : ‖(1 : ℂ_[3]) - (4 : ℂ_[3]) ^ prefixWeightProd (![2, 3] : Fin 2 → ℕ) 1‖ <
        Padic.expRadius 3 :=
      Padic.norm_one_sub_pow_lt_expRadius hq4 _
    rw [qVolkenbornIntegral_const hqP (1 : ℂ_[3])]
    have hP : prefixWeightProd (![2, 3] : Fin 2 → ℕ) 1 = 2 := by decide
    have hbox : prefixTupleBox (![2, 3] : Fin 2 → ℕ) 1 = {![0], ![1]} := by
      ext k
      simp only [mem_prefixTupleBox, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        have hk0 : k 0 < 2 := hk 0
        rcases (by omega : k 0 = 0 ∨ k 0 = 1) with h0 | h1
        · left; funext i; fin_cases i; exact h0
        · right; funext i; fin_cases i; exact h1
      · rintro (rfl | rfl) l <;> fin_cases l <;> decide
    rw [hP, hbox, Finset.sum_pair fun h ↦ by have := congrFun h 0; norm_num at this]
    have hs0 : prefixWeightSum (![2, 3] : Fin 2 → ℕ) 1 ![0] = 0 := by decide
    have hs1 : prefixWeightSum (![2, 3] : Fin 2 → ℕ) 1 ![1] = 1 := by decide
    have hwlast : (![2, 3] : Fin 2 → ℕ) ((1 : Equiv.Perm (Fin 2))
        (permLastIdx Nat.one_le_ofNat)) = 3 := by decide
    rw [hwlast, hs0, hs1, QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hsymm :
      permExpGenIntegral 3 (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![2, 3] (Equiv.swap 0 1) 0 =
        permExpGenIntegral 3 (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![2, 3] 1 0 :=
    permExpGenIntegral_symm (x := (0 : ℂ_[3])) (t := (0 : ℂ_[3])) hq4
      (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos]) Nat.one_le_ofNat
      (fun i ↦ by fin_cases i <;> decide) (Equiv.swap 0 1) 1
  exact ⟨h1, hsymm.trans h1⟩

end PadicComplexSpecializations

end Papers.arxiv_1504_05499
