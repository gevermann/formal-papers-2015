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

public import Papers.arxiv_1504_05499.BracketExpansion
public import Papers.arxiv_1504_05499.IntegralSymmetry

/-!
# Symmetric Identities for Carlitz $q$-Bernoulli Polynomials under $S_n$

This module completes the formalization of Section 2 of Dae San Kim and Taekyun Kim, *Some
identities of symmetry for $q$-Bernoulli polynomials under symmetric group of degree $n$*
(`arXiv:1504.05499v1`), establishing the main $S_n$-symmetric identities for Carlitz $q$-Bernoulli
polynomials, their specializations to $\mathbb{C}_p$, $\mathbb{Z}_p$, $\mathcal{O}_{\mathbb{C}_p}$,
and $q = 1$, and a joint non-degenerate $S_3$ witness on $\mathbb{C}_3$.

Combining the $S_n$-invariance of `Papers.arxiv_1504_05499.permExpGenIntegral` from
`Papers.arxiv_1504_05499.IntegralSymmetry` with the bounded ultrametric exponential generating
series bridge `Papers.arxiv_1504_05499.permExpGenIntegral_rhs_eq_ultrametricEval` and the power-sum
expansion `Papers.arxiv_1504_05499.permQBernoulliSum_eq_permPowerSumBernoulliSum` from
`Papers.arxiv_1504_05499.BracketExpansion`, we extract coefficientwise $S_n$-invariance via the
ultrametric power-series identity theorem `PowerSeries.coeff_eq_of_ultrametricEval_eq`.

## Main declarations

- **Generating-series evaluation identity**:
  - `Papers.arxiv_1504_05499.permExpGenIntegral_eq_ultrametricEval`: identifies
    `Papers.arxiv_1504_05499.permExpGenIntegral` with the ultrametric power-series evaluation of
    the exponential generating series of `Papers.arxiv_1504_05499.permQBernoulliSum`.
- **$S_n$-symmetry of permuted Carlitz $q$-Bernoulli tuple sums**:
  - `Papers.arxiv_1504_05499.permQBernoulliSum_symm`: $S_n$-invariance of
    `Papers.arxiv_1504_05499.permQBernoulliSum` over any complete ultrametric extension $K /
    \mathbb{Q}_p$.
  - `Papers.arxiv_1504_05499.thm2_qBernoulliPoly_symm`: verbatim expanded $\mathbb{C}_p$ statement
    of the first polynomial symmetry theorem.
  - `Papers.arxiv_1504_05499.permQBernoulliSum_padicInt_symm`,
    `Papers.arxiv_1504_05499.thm2_qBernoulliPoly_padicInt_symm`,
    `Papers.arxiv_1504_05499.permQBernoulliSum_padicComplexInt_symm`: specializations to $x \in
    \mathbb{Z}_p$ and $x \in \mathcal{O}_{\mathbb{C}_p}$ requiring only $\|1 - q\| < p^{-1/(p-1)}$.
- **$S_n$-symmetry of multivariate $q$-power-sum expansions**:
  - `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_symm`: $S_n$-invariance of
    `Papers.arxiv_1504_05499.permPowerSumBernoulliSum` over any complete ultrametric extension $K /
    \mathbb{Q}_p$.
  - `Papers.arxiv_1504_05499.thm3_qBernoulliPoly_powerSum_symm`: verbatim expanded $\mathbb{C}_p$
    statement of the multivariate $q$-power-sum symmetry theorem.
  - `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_padicInt_symm`,
    `Papers.arxiv_1504_05499.thm3_qBernoulliPoly_powerSum_padicInt_symm`,
    `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_padicComplexInt_symm`: specializations to $x
    \in \mathbb{Z}_p$ and $x \in \mathcal{O}_{\mathbb{C}_p}$ requiring only $\|1 - q\| <
    p^{-1/(p-1)}$.
- **Classical $q = 1$ Bernoulli specializations and joint $S_3$ witness**:
  - `Papers.arxiv_1504_05499.permQBernoulliSum_one_q_symm`,
    `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_one_q_symm`,
    `Papers.arxiv_1504_05499.classicalBernoulli_prefixTupleBox_symm`,
    `Papers.arxiv_1504_05499.classicalBernoulli_permSymmetric_symm`: unconditional $S_n$-identities
    at $q = 1$ valid for every $x \in K$.
  - `Papers.arxiv_1504_05499.exists_joint_nondegenerate_S3_witness_padicComplex_three`: joint
    non-degenerate $S_3$ witness on $\mathbb{C}_3$ at $q = 4$, $t = 3$, $w = (1, 2, 3)$ (with $3
    \mid w_3$), $m = 2$, $x = 1$, and non-commuting $\sigma, \tau \in S_3$, together with
    non-vanishing evaluation at $m = 0$.

## Source correspondence

- `arXiv:1504.05499v1`, Section 2 (`main.tex`, lines 242–333):
  - Equations (2.4)–(2.5) generating-series link to `permExpGenIntegral`:
    `Papers.arxiv_1504_05499.permExpGenIntegral_eq_ultrametricEval`.
  - Theorem 2.2 (lines 245–256): `Papers.arxiv_1504_05499.permQBernoulliSum_symm`,
    `Papers.arxiv_1504_05499.thm2_qBernoulliPoly_symm`,
    `Papers.arxiv_1504_05499.permQBernoulliSum_padicInt_symm`,
    `Papers.arxiv_1504_05499.thm2_qBernoulliPoly_padicInt_symm`,
    `Papers.arxiv_1504_05499.permQBernoulliSum_padicComplexInt_symm`,
    `Papers.arxiv_1504_05499.permQBernoulliSum_one_q_symm`,
    `Papers.arxiv_1504_05499.classicalBernoulli_prefixTupleBox_symm`.
  - Theorem 2.3 (lines 323–332): `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_symm`,
    `Papers.arxiv_1504_05499.thm3_qBernoulliPoly_powerSum_symm`,
    `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_padicInt_symm`,
    `Papers.arxiv_1504_05499.thm3_qBernoulliPoly_powerSum_padicInt_symm`,
    `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_padicComplexInt_symm`,
    `Papers.arxiv_1504_05499.permPowerSumBernoulliSum_one_q_symm`,
    `Papers.arxiv_1504_05499.classicalBernoulli_permSymmetric_symm`.

## Formalization notes

None in the statements of Theorem 2.2 and Theorem 2.3 beyond the standard $p$-adic convergence
conditions $\|1 - q\| < p^{-1/(p-1)}$ and $\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$, positive weights
$1 \le w_i$ (for $\mathbb{N} = \mathbb{Z}_{\ge 1}$), and integer-exponent interpretation of
$[\prod_{j=1}^{n-1} w_{\sigma(j)}]_q^{m - 1}$ and $[\prod_{j=1}^{n-1} w_{\sigma(j)}]_q^{l - 1}$ at
$m = 0$ and $l = 0$ (where non-vanishing holds on $\|1 - q\| < p^{-1/(p-1)}$). See
`Papers.arxiv_1504_05499.BracketExpansion` for the formalization note on the intermediate display
line 304 preceding Theorem 2.3.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_1504_05499

open Padic PadicInt

/-! ### 1. Generating-series evaluation identity and general $S_n$-symmetry theorems -/

section GeneralSymmetry

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]

/-- Generating-series evaluation identity: for $\|1 - q\| < p^{-1/(p-1)}$,
$\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$, $\max(1, \|x\|) \cdot \|t\| < p^{-1/(p-1)}$, $1 \le n$, and
$1 \le w_i$, `permExpGenIntegral` equals the ultrametric power-series evaluation at $t$ of
$\sum_{m=0}^\infty \mathrm{permQBernoulliSum}(m) \frac{X^m}{m!}$. -/
theorem permExpGenIntegral_eq_ultrametricEval {q x t : K} (hq : ‖1 - q‖ < expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (ht : max 1 ‖x‖ * ‖t‖ < expRadius p)
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin n)) :
    permExpGenIntegral p q t hn w σ x =
      PowerSeries.ultrametricEval
        (PowerSeries.mk fun m : ℕ ↦ permQBernoulliSum q m hn w σ x * (m.factorial : K)⁻¹) t := by
  rw [permExpGenIntegral_def]
  simp_rw [permLinearArg_def]
  exact permExpGenIntegral_rhs_eq_ultrametricEval hq hx ht hn hw σ

/-- Permuted Carlitz $q$-Bernoulli tuple-sum symmetry under $S_n$: in any complete ultrametric
extension $K / \mathbb{Q}_p$, for $\|1 - q\| < p^{-1/(p-1)}$,
$\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$, $m \ge 0$, $1 \le n$, and positive weights $1 \le w_i$,
`permQBernoulliSum q m hn w σ x` is invariant across all $\sigma, \tau \in S_n$. -/
theorem permQBernoulliSum_symm {q x : K} (hq : ‖1 - q‖ < expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ τ : Equiv.Perm (Fin n)) :
    permQBernoulliSum q m hn w σ x = permQBernoulliSum q m hn w τ x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hM_pos : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  set r : ℝ := expRadius p / (2 * max 1 ‖x‖)
  have hr_pos : 0 < r := div_pos expRadius_pos (mul_pos zero_lt_two hM_pos)
  have hr_lt : max 1 ‖x‖ * r < expRadius p := by
    dsimp only [r]
    rw [show max 1 ‖x‖ * (expRadius p / (2 * max 1 ‖x‖)) = expRadius p / 2 by
      field_simp [hM_pos.ne']]
    exact half_lt_self expRadius_pos
  let fσ : K⟦X⟧ :=
    PowerSeries.mk fun k : ℕ ↦ permQBernoulliSum q k hn w σ x * (k.factorial : K)⁻¹
  let fτ : K⟦X⟧ :=
    PowerSeries.mk fun k : ℕ ↦ permQBernoulliSum q k hn w τ x * (k.factorial : K)⁻¹
  have hfσ : PowerSeries.IsBoundedPadic r fσ :=
    isBoundedPadic_permQBernoulliSeries hq hx hn hw σ hr_pos.le hr_lt.le
  have hfτ : PowerSeries.IsBoundedPadic r fτ :=
    isBoundedPadic_permQBernoulliSeries hq hx hn hw τ hr_pos.le hr_lt.le
  have hcoeff : PowerSeries.coeff m fσ = PowerSeries.coeff m fτ :=
    PowerSeries.coeff_eq_of_ultrametricEval_eq (p := p) hr_pos le_rfl hfσ hfτ (fun t ht_r ↦ by
      have ht : max 1 ‖x‖ * ‖t‖ < expRadius p :=
        (mul_lt_mul_of_pos_left ht_r hM_pos).trans hr_lt
      dsimp only [fσ, fτ]
      rw [← permExpGenIntegral_eq_ultrametricEval hq hx ht hn hw σ,
        ← permExpGenIntegral_eq_ultrametricEval hq hx ht hn hw τ,
        permExpGenIntegral_symm hq hx ht hn hw σ τ]) m
  dsimp only [fσ, fτ] at hcoeff
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hcoeff
  exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hcoeff

/-- Permuted $q$-power-sum expansion symmetry under $S_n$: in any complete ultrametric extension
$K / \mathbb{Q}_p$, for $\|1 - q\| < p^{-1/(p-1)}$, $\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$,
$m \ge 0$, $1 \le n$, and positive weights $1 \le w_i$, `permPowerSumBernoulliSum q m hn w σ x` is
invariant across all $\sigma, \tau \in S_n$. -/
theorem permPowerSumBernoulliSum_symm {q x : K} (hq : ‖1 - q‖ < expRadius p)
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (σ τ : Equiv.Perm (Fin n)) :
    permPowerSumBernoulliSum q m hn w σ x = permPowerSumBernoulliSum q m hn w τ x := by
  rw [← permQBernoulliSum_eq_permPowerSumBernoulliSum hq hx hn hw m σ,
    ← permQBernoulliSum_eq_permPowerSumBernoulliSum hq hx hn hw m τ]
  exact permQBernoulliSum_symm hq hx m hn hw σ τ

end GeneralSymmetry

/-! ### 2. Expanded $\mathbb{C}_p$, $\mathbb{Z}_p$, and $\mathcal{O}_{\mathbb{C}_p}$ statements -/

section PadicComplexSpecializations

private lemma last_mul_prefixWeightSum_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) :
    w (σ (permLastIdx hn)) * prefixWeightSum w σ k =
      ∑ j : Fin (n - 1),
        prefixHatProd w σ j * k j * w (σ (permLastIdx hn)) := by
  rw [prefixWeightSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_padicInt_cast_mul_lt {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ * ‖1 - q‖ < expRadius p := by
  have hx_le : ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap', PadicInt.norm_coe]
    exact PadicInt.norm_le_one x
  exact (mul_le_of_le_one_left (norm_nonneg _) hx_le).trans_lt hq

private lemma norm_padicComplexInt_mul_lt {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (x : 𝓞_ℂ_[p]) :
    ‖(x : ℂ_[p])‖ * ‖1 - q‖ < expRadius p := by
  have hv : (PadicComplex.valued p).v (x : ℂ_[p]) ≤ 1 := (PadicComplexInt.integers p).map_le_one x
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := by
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def,
      show Valuation.RankLeOne.hom' (v := (PadicComplex.valued p).v) =
        Valuation.RankOne.hom (PadicComplex.valued p).v from rfl,
      PadicComplex.RankOne.hom_eq_embedding, Valuation.embedding_restrict]
    exact_mod_cast hv
  exact (mul_le_of_le_one_left (norm_nonneg _) hx_le).trans_lt hq

/-- Expanded $\mathbb{C}_p$ statement of $S_n$-symmetry for permuted Carlitz $q$-Bernoulli
polynomial tuple sums when $\|1 - q\| < p^{-1/(p-1)}$, $\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$,
$1 \le n$, and $1 \le w_i$. -/
theorem thm2_qBernoulliPoly_symm {p : ℕ} [Fact p.Prime] {q x : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (σ τ : Equiv.Perm (Fin n)) :
    (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (∑ j : Fin (n - 1),
              prefixHatProd w σ j * k j * w (σ (permLastIdx hn))) *
            qBernoulliPoly (q ^ prefixWeightProd w σ) m
              ((w (σ (permLastIdx hn)) : ℂ_[p]) * x +
                (w (σ (permLastIdx hn)) : ℂ_[p]) *
                  ∑ j : Fin (n - 1),
                    (k j : ℂ_[p]) / (w (σ (permInitIdx j)) : ℂ_[p])) =
      (QAnalogue.qInt q (prefixWeightProd w τ)) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w τ,
          q ^ (∑ j : Fin (n - 1),
              prefixHatProd w τ j * k j * w (τ (permLastIdx hn))) *
            qBernoulliPoly (q ^ prefixWeightProd w τ) m
              ((w (τ (permLastIdx hn)) : ℂ_[p]) * x +
                (w (τ (permLastIdx hn)) : ℂ_[p]) *
                  ∑ j : Fin (n - 1),
                    (k j : ℂ_[p]) / (w (τ (permInitIdx j)) : ℂ_[p])) := by
  simp_rw [← last_mul_prefixWeightSum_eq, ← permShiftedArg_def, ← permQBernoulliSum_def]
  exact permQBernoulliSum_symm hq hx m hn hw σ τ

/-- For $x \in \mathbb{Z}_p$, `permQBernoulliSum` on $\mathbb{C}_p$ is $S_n$-invariant under
$\|1 - q\| < p^{-1/(p-1)}$, $1 \le n$, and $1 \le w_i$ alone, with no norm hypothesis on $x$. -/
theorem permQBernoulliSum_padicInt_symm {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : ℤ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    permQBernoulliSum q m hn w σ (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) =
      permQBernoulliSum q m hn w τ (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) :=
  permQBernoulliSum_symm hq (norm_padicInt_cast_mul_lt hq x) m hn hw σ τ

/-- Expanded $\mathbb{C}_p$ statement of $S_n$-symmetry for permuted Carlitz $q$-Bernoulli
polynomial tuple sums at $x \in \mathbb{Z}_p$, requiring only $\|1 - q\| < p^{-1/(p-1)}$,
$1 \le n$, and $1 \le w_i$. -/
theorem thm2_qBernoulliPoly_padicInt_symm {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : ℤ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w σ,
          q ^ (∑ j : Fin (n - 1),
              prefixHatProd w σ j * k j * w (σ (permLastIdx hn))) *
            qBernoulliPoly (q ^ prefixWeightProd w σ) m
              ((w (σ (permLastIdx hn)) : ℂ_[p]) *
                  algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) +
                (w (σ (permLastIdx hn)) : ℂ_[p]) *
                  ∑ j : Fin (n - 1),
                    (k j : ℂ_[p]) / (w (σ (permInitIdx j)) : ℂ_[p])) =
      (QAnalogue.qInt q (prefixWeightProd w τ)) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w τ,
          q ^ (∑ j : Fin (n - 1),
              prefixHatProd w τ j * k j * w (τ (permLastIdx hn))) *
            qBernoulliPoly (q ^ prefixWeightProd w τ) m
              ((w (τ (permLastIdx hn)) : ℂ_[p]) *
                  algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) +
                (w (τ (permLastIdx hn)) : ℂ_[p]) *
                  ∑ j : Fin (n - 1),
                    (k j : ℂ_[p]) / (w (τ (permInitIdx j)) : ℂ_[p])) :=
  thm2_qBernoulliPoly_symm hq (norm_padicInt_cast_mul_lt hq x) m hn hw σ τ

/-- For integral elements $x \in \mathcal{O}_{\mathbb{C}_p}$, `permQBernoulliSum` on $\mathbb{C}_p$
is $S_n$-invariant under $\|1 - q\| < p^{-1/(p-1)}$, $1 \le n$, and $1 \le w_i$ alone. -/
theorem permQBernoulliSum_padicComplexInt_symm {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : 𝓞_ℂ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    permQBernoulliSum q m hn w σ (x : ℂ_[p]) = permQBernoulliSum q m hn w τ (x : ℂ_[p]) :=
  permQBernoulliSum_symm hq (norm_padicComplexInt_mul_lt hq x) m hn hw σ τ

/-- Expanded $\mathbb{C}_p$ statement of $S_n$-symmetry for the multivariate $q$-power-sum
expansion of Carlitz $q$-Bernoulli polynomials when $\|1 - q\| < p^{-1/(p-1)}$,
$\|x\| \cdot \|1 - q\| < p^{-1/(p-1)}$, $1 \le n$, and $1 \le w_i$. -/
theorem thm3_qBernoulliPoly_powerSum_symm {p : ℕ} [Fact p.Prime] {q x : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (σ τ : Equiv.Perm (Fin n)) :
    ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ_[p]) *
          (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((l : ℤ) - 1) *
          QAnalogue.qInt q (w (σ (permLastIdx hn))) ^ (m - l) *
          qBernoulliPoly (q ^ prefixWeightProd w σ) l
            ((w (σ (permLastIdx hn)) : ℂ_[p]) * x) *
          permSymmetricQPowerSum (q ^ w (σ (permLastIdx hn))) w σ m l =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ_[p]) *
          (QAnalogue.qInt q (prefixWeightProd w τ)) ^ ((l : ℤ) - 1) *
          QAnalogue.qInt q (w (τ (permLastIdx hn))) ^ (m - l) *
          qBernoulliPoly (q ^ prefixWeightProd w τ) l
            ((w (τ (permLastIdx hn)) : ℂ_[p]) * x) *
          permSymmetricQPowerSum (q ^ w (τ (permLastIdx hn))) w τ m l :=
  permPowerSumBernoulliSum_symm hq hx m hn hw σ τ

/-- For $x \in \mathbb{Z}_p$, `permPowerSumBernoulliSum` on $\mathbb{C}_p$ is $S_n$-invariant
under $\|1 - q\| < p^{-1/(p-1)}$, $1 \le n$, and $1 \le w_i$ alone, with no norm hypothesis on
$x$. -/
theorem permPowerSumBernoulliSum_padicInt_symm {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : ℤ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    permPowerSumBernoulliSum q m hn w σ (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) =
      permPowerSumBernoulliSum q m hn w τ (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) :=
  permPowerSumBernoulliSum_symm hq (norm_padicInt_cast_mul_lt hq x) m hn hw σ τ

/-- Expanded $\mathbb{C}_p$ statement of $S_n$-symmetry for the multivariate $q$-power-sum
expansion at $x \in \mathbb{Z}_p$, requiring only $\|1 - q\| < p^{-1/(p-1)}$, $1 \le n$, and
$1 \le w_i$. -/
theorem thm3_qBernoulliPoly_powerSum_padicInt_symm {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : ℤ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ_[p]) *
          (QAnalogue.qInt q (prefixWeightProd w σ)) ^ ((l : ℤ) - 1) *
          QAnalogue.qInt q (w (σ (permLastIdx hn))) ^ (m - l) *
          qBernoulliPoly (q ^ prefixWeightProd w σ) l
            ((w (σ (permLastIdx hn)) : ℂ_[p]) *
              algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) *
          permSymmetricQPowerSum (q ^ w (σ (permLastIdx hn))) w σ m l =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ_[p]) *
          (QAnalogue.qInt q (prefixWeightProd w τ)) ^ ((l : ℤ) - 1) *
          QAnalogue.qInt q (w (τ (permLastIdx hn))) ^ (m - l) *
          qBernoulliPoly (q ^ prefixWeightProd w τ) l
            ((w (τ (permLastIdx hn)) : ℂ_[p]) *
              algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) *
          permSymmetricQPowerSum (q ^ w (τ (permLastIdx hn))) w τ m l :=
  permPowerSumBernoulliSum_padicInt_symm hq m hn hw x σ τ

/-- For integral elements $x \in \mathcal{O}_{\mathbb{C}_p}$, `permPowerSumBernoulliSum` on
$\mathbb{C}_p$ is $S_n$-invariant under $\|1 - q\| < p^{-1/(p-1)}$, $1 \le n$, and $1 \le w_i$
alone. -/
theorem permPowerSumBernoulliSum_padicComplexInt_symm {p : ℕ} [Fact p.Prime] {q : ℂ_[p]}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : 𝓞_ℂ_[p]) (σ τ : Equiv.Perm (Fin n)) :
    permPowerSumBernoulliSum q m hn w σ (x : ℂ_[p]) =
      permPowerSumBernoulliSum q m hn w τ (x : ℂ_[p]) :=
  permPowerSumBernoulliSum_symm hq (norm_padicComplexInt_mul_lt hq x) m hn hw σ τ

end PadicComplexSpecializations

/-! ### 3. Classical $q = 1$ Bernoulli specializations (unconditional on $x \in K$) -/

section ClassicalBernoulliSpecializations

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K] [CompleteSpace K] [Algebra ℚ K]

include hp hK in
/-- At $q = 1$, `permQBernoulliSum` is $S_n$-invariant for every $x \in K$ (with no norm bound on
$x$), since $\|x\| \cdot \|1 - 1\| = 0 < p^{-1/(p-1)}$. -/
theorem permQBernoulliSum_one_q_symm (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : K) (σ τ : Equiv.Perm (Fin n)) :
    permQBernoulliSum (1 : K) m hn w σ x = permQBernoulliSum (1 : K) m hn w τ x :=
  permQBernoulliSum_symm (p := p) (by simpa using expRadius_pos)
    (by simpa using expRadius_pos) m hn hw σ τ

include hp hK in
/-- At $q = 1$, `permPowerSumBernoulliSum` is $S_n$-invariant for every $x \in K$ (with no norm
bound on $x$). -/
theorem permPowerSumBernoulliSum_one_q_symm (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : K) (σ τ : Equiv.Perm (Fin n)) :
    permPowerSumBernoulliSum (1 : K) m hn w σ x =
      permPowerSumBernoulliSum (1 : K) m hn w τ x :=
  permPowerSumBernoulliSum_symm (p := p) (by simpa using expRadius_pos)
    (by simpa using expRadius_pos) m hn hw σ τ

include hp hK in
/-- Classical $q = 1$ tuple-box symmetry for Mathlib's Bernoulli polynomials `Polynomial.bernoulli`
over any complete ultrametric extension $K / \mathbb{Q}_p$ and every $x \in K$. -/
theorem classicalBernoulli_prefixTupleBox_symm (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : K) (σ τ : Equiv.Perm (Fin n)) :
    (prefixWeightProd w σ : K) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w σ,
          Polynomial.aeval
            ((w (σ (permLastIdx hn)) : K) * x +
              (w (σ (permLastIdx hn)) : K) *
                ∑ j : Fin (n - 1), (k j : K) / (w (σ (permInitIdx j)) : K))
            (Polynomial.bernoulli m) =
      (prefixWeightProd w τ : K) ^ ((m : ℤ) - 1) *
        ∑ k ∈ prefixTupleBox w τ,
          Polynomial.aeval
            ((w (τ (permLastIdx hn)) : K) * x +
              (w (τ (permLastIdx hn)) : K) *
                ∑ j : Fin (n - 1), (k j : K) / (w (τ (permInitIdx j)) : K))
            (Polynomial.bernoulli m) := by
  have h := permQBernoulliSum_one_q_symm (p := p) m hn hw x σ τ
  simpa only [permQBernoulliSum_def, QAnalogue.qInt_one_left, one_pow, one_mul,
    qBernoulliPoly_one_q, permShiftedArg_def] using h

include hp hK in
/-- Classical $q = 1$ power-sum symmetry for Mathlib's Bernoulli polynomials `Polynomial.bernoulli`
weighted by `permSymmetricQPowerSum 1` over any complete ultrametric extension
$K / \mathbb{Q}_p$ and every $x \in K$. -/
theorem classicalBernoulli_permSymmetric_symm (m : ℕ) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 1 ≤ w i) (x : K) (σ τ : Equiv.Perm (Fin n)) :
    ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) *
          (prefixWeightProd w σ : K) ^ ((l : ℤ) - 1) *
          (w (σ (permLastIdx hn)) : K) ^ (m - l) *
          Polynomial.aeval ((w (σ (permLastIdx hn)) : K) * x) (Polynomial.bernoulli l) *
          permSymmetricQPowerSum (1 : K) w σ m l =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) *
          (prefixWeightProd w τ : K) ^ ((l : ℤ) - 1) *
          (w (τ (permLastIdx hn)) : K) ^ (m - l) *
          Polynomial.aeval ((w (τ (permLastIdx hn)) : K) * x) (Polynomial.bernoulli l) *
          permSymmetricQPowerSum (1 : K) w τ m l := by
  have h := permPowerSumBernoulliSum_one_q_symm (p := p) m hn hw x σ τ
  simpa only [permPowerSumBernoulliSum_def, QAnalogue.qInt_one_left, one_pow,
    qBernoulliPoly_one_q] using h

end ClassicalBernoulliSpecializations

/-! ### 4. Joint non-degenerate $S_3$ witness on $\mathbb{C}_3$ -/

section JointWitness

/-- Joint intended-domain non-vacuity and non-degeneracy witness on $\mathbb{C}_3$ ($p = 3$) at
$q = 4$, $t = 3$, $n = 3$, $w = (1, 2, 3)$ (with $3 \mid w_3$), $m = 2$, $x = 1$, and
non-commuting permutations $\sigma = (0\ 2)$ and $\tau = (0\ 1)(1\ 2)$ in $S_3$: simultaneously
verifies all convergence hypotheses, all three $S_3$-symmetry identities, and non-vanishing of
`permQBernoulliSum` at $m = 0, x = 0$ (where it evaluates to $13 \neq 0$). -/
theorem exists_joint_nondegenerate_S3_witness_padicComplex_three :
    ∃ (q t x : ℂ_[3]) (w : Fin 3 → ℕ) (m : ℕ) (σ τ : Equiv.Perm (Fin 3)),
      q = 4 ∧ t = 3 ∧ x = 1 ∧ w = ![1, 2, 3] ∧ m = 2 ∧
        σ = Equiv.swap 0 2 ∧ τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
        q ≠ 1 ∧ t ≠ 0 ∧ 3 ∣ w 2 ∧ σ * τ ≠ τ * σ ∧
        ‖(1 : ℂ_[3]) - q‖ < expRadius 3 ∧
        ‖x‖ * ‖(1 : ℂ_[3]) - q‖ < expRadius 3 ∧
        max 1 ‖x‖ * ‖t‖ < expRadius 3 ∧
        (∀ i, 1 ≤ w i) ∧
        permExpGenIntegral 3 q t Nat.one_le_ofNat w σ x =
          permExpGenIntegral 3 q t Nat.one_le_ofNat w τ x ∧
        permQBernoulliSum q m Nat.one_le_ofNat w σ x =
          permQBernoulliSum q m Nat.one_le_ofNat w τ x ∧
        permPowerSumBernoulliSum q m Nat.one_le_ofNat w σ x =
          permPowerSumBernoulliSum q m Nat.one_le_ofNat w τ x ∧
        permQBernoulliSum (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![1, 2, 3] σ 0 ≠ 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set q : ℂ_[3] := 4
  set t : ℂ_[3] := 3
  set x : ℂ_[3] := 1
  set w : Fin 3 → ℕ := ![1, 2, 3]
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  set τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have h3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using
      (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans (Padic.norm_p (p := 3))
  have h3_lt : (3 : ℝ)⁻¹ < expRadius 3 := inv_lt_expRadius (p := 3) (by decide)
  have hq : ‖(1 : ℂ_[3]) - q‖ < expRadius 3 := by
    dsimp only [q]
    rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, h3]
    exact h3_lt
  have hx : ‖x‖ * ‖(1 : ℂ_[3]) - q‖ < expRadius 3 := by
    dsimp only [x]
    rwa [norm_one, one_mul]
  have ht : max 1 ‖x‖ * ‖t‖ < expRadius 3 := by
    dsimp only [x, t]
    rwa [norm_one, max_self, one_mul, h3]
  have hw : ∀ i : Fin 3, 1 ≤ w i := fun i ↦ by fin_cases i <;> decide
  have hnoncomm : σ * τ ≠ τ * σ := by
    intro h
    have h0 := Equiv.Perm.ext_iff.mp h 0
    revert h0
    decide
  have hval0 : permQBernoulliSum (4 : ℂ_[3]) 0 Nat.one_le_ofNat ![1, 2, 3] σ 0 = 13 := by
    rw [permQBernoulliSum_symm (p := 3) hq (by simp [expRadius_pos]) 0 Nat.one_le_ofNat hw σ 1,
      permQBernoulliSum_def]
    simp only [Nat.cast_zero, zero_sub, qBernoulliPoly_zero_deg, mul_one]
    have hP : prefixWeightProd (![1, 2, 3] : Fin 3 → ℕ) 1 = 2 := by decide
    have hbox : prefixTupleBox (![1, 2, 3] : Fin 3 → ℕ) 1 = {![0, 0], ![0, 1]} := by
      ext k
      simp only [mem_prefixTupleBox, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        have hk0 : k 0 < 1 := hk 0
        have hk1 : k 1 < 2 := hk 1
        rcases (by omega : k 1 = 0 ∨ k 1 = 1) with h0 | h1
        · left
          funext i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> omega
        · right
          funext i
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> omega
      · rintro (rfl | rfl) l <;> fin_cases l <;> decide
    rw [hP, hbox, Finset.sum_pair fun h ↦ by have := congrFun h 1; norm_num at this]
    have hs0 : prefixWeightSum w 1 ![0, 0] = 0 := by decide
    have hs1 : prefixWeightSum w 1 ![0, 1] = 1 := by decide
    have hwlast : w ((1 : Equiv.Perm (Fin 3)) (permLastIdx Nat.one_le_ofNat)) = 3 := by
      decide
    rw [hwlast, hs0, hs1, QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [q]
    norm_num
  exact ⟨q, t, x, w, 2, σ, τ, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by dsimp only [q]; norm_num, by dsimp only [t]; norm_num, ⟨1, rfl⟩, hnoncomm,
    hq, hx, ht, hw,
    permExpGenIntegral_symm hq hx ht Nat.one_le_ofNat hw σ τ,
    permQBernoulliSum_symm hq hx 2 Nat.one_le_ofNat hw σ τ,
    permPowerSumBernoulliSum_symm hq hx 2 Nat.one_le_ofNat hw σ τ,
    by rw [hval0]; norm_num⟩

end JointWitness

end Papers.arxiv_1504_05499
