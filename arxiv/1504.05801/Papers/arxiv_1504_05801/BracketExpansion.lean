module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry V. Dolgy, Dae San Kim, Taekyun Kim,
   "Some identities of symmetry for q-Euler polynomials under the symmetric group of degree n
   arising from fermionic p-adic q-integrals on Z_p", arXiv:1504.05801 (v1),
   https://arxiv.org/abs/1504.05801v1. Original paper copyright (c) 2015 Dmitry V. Dolgy,
   Dae San Kim, Taekyun Kim, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_05801.IntegralSymmetry

/-!
# Bracket Scaling, Moment Series, and Alternating $q$-Power Sum Expansions

This module formalizes the $q$-bracket scaling identities, exponential generating series
expansions, binomial moment decompositions, and alternating $q$-power sum expansions of
Section 2 of Dolgy, Kim, and Kim's *Some identities of symmetry for $q$-Euler polynomials under
the symmetric group of degree $n$ arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$*
(`arXiv:1504.05801v1`).

## Main declarations

* `Papers.arxiv_1504_05801.qBracket_permLinearArg`,
  `Papers.arxiv_1504_05801.qBracket_permLinearArg_eq_qBracket`: repaired scaling factorization
  of $[ \cdot ]_q$ on `Papers.arxiv_1504_05801.permLinearArg`.
* `Papers.arxiv_1504_05801.permShiftedBracketMap`,
  `Papers.arxiv_1504_05801.permBracketMap_eq_qInt_smul_permShiftedBracketMap`:
  continuous shifted $q$-bracket integrand on $\mathbb{Z}_p$ and scalar factorization.
* `Papers.arxiv_1504_05801.fermionicQIntegral_permShiftedBracket_pow`,
  `Papers.arxiv_1504_05801.fermionicQIntegral_permBracket_pow`: evaluation of fermionic
  $q$-moments in terms of Carlitz $q$-Euler polynomials $\mathcal{E}_{m, q^W}$.
* `Papers.arxiv_1504_05801.fermionicQIntegral_permExpGenIntegrand_eq_tsum_integral`,
  `Papers.arxiv_1504_05801.fermionicQIntegral_permExpGenIntegrand_eq_tsum`,
  `Papers.arxiv_1504_05801.permExpGenIntegral_eq_tsum`,
  `Papers.arxiv_1504_05801.isBoundedPadic_permQEulerSum`: exponential generating series expansion
  in $\mathcal{E}_{m, q^W}$ and $p$-adic boundedness for coefficient extraction.
* `Papers.arxiv_1504_05801.qBracket_add_permShiftedArg`,
  `Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow`:
  repaired shifted $q$-bracket decomposition and binomial $q$-Euler moment identity.
* `Papers.arxiv_1504_05801.permQEulerSum`, `Papers.arxiv_1504_05801.permPowerSumEulerSum`,
  `Papers.arxiv_1504_05801.permQEulerSum_eq_permPowerSumEulerSum`,
  `Papers.arxiv_1504_05801.eq15_integral_sum_eq_permPowerSumEulerSum`: permutation-indexed
  $q$-Euler and $\hat{T}$-weighted sums and their connecting expansion.

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`):
  - Equation (2.3) (repaired): `Papers.arxiv_1504_05801.qBracket_permLinearArg`,
    `Papers.arxiv_1504_05801.qBracket_permLinearArg_eq_qBracket`.
  - Equation (2.4):
    `Papers.arxiv_1504_05801.fermionicQIntegral_permExpGenIntegrand_eq_tsum_integral`,
    `Papers.arxiv_1504_05801.fermionicQIntegral_permExpGenIntegrand_eq_tsum`,
    `Papers.arxiv_1504_05801.permExpGenIntegral_eq_tsum`.
  - Equation (2.5): `Papers.arxiv_1504_05801.fermionicQIntegral_permBracket_pow`,
    `Papers.arxiv_1504_05801.fermionicQIntegral_permShiftedBracket_pow`.
  - Equation (2.6) (repaired): `Papers.arxiv_1504_05801.qBracket_add_permShiftedArg`.
  - Equation (2.7) (repaired):
    `Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow`.
  - Equation (2.8) (repaired): `Papers.arxiv_1504_05801.permQEulerSum`,
    `Papers.arxiv_1504_05801.permPowerSumEulerSum`,
    `Papers.arxiv_1504_05801.permQEulerSum_eq_permPowerSumEulerSum`,
    `Papers.arxiv_1504_05801.eq15_integral_sum_eq_permPowerSumEulerSum`.

## Formalization notes

- Equation (2.3) (`main.tex` lines 229–230) prints $\prod_{i \ne j}^{n-1} w_j$ instead of
  $\prod_{i \ne j}^{n-1} w_i$ inside the sum on the left-hand side and carries an extraneous factor
  $t$ on the left-hand side absent from the right-hand side;
  `Papers.arxiv_1504_05801.qBracket_permLinearArg` formalizes the corrected $q$-bracket scaling
  identity.
- Equation (2.6) (`main.tex` line 272) starts the shifted sum at $j = 0$ instead of $j = 1$;
  `Papers.arxiv_1504_05801.qBracket_add_permShiftedArg` formalizes the corrected identity over
  `Fin (n - 1)`.
- Equation (2.7) (`main.tex` line 285) starts the shifted sum at $j = 0$ instead of $j = 1$ and
  prints $\mathrm{d}\mu_{q^{-w_1 \cdots w_{n-1}}}(y)$ instead of
  $\mathrm{d}\mu_{-q^{w_1 \cdots w_{n-1}}}(y)$;
  `Papers.arxiv_1504_05801.fermionicQIntegral_qBracket_permShiftedArg_pow` formalizes the
  corrected moment formula.
- Equation (2.8) (`main.tex` line 311) prints exponent $n$ instead of $m$ inside the left-hand
  fermionic integral; `Papers.arxiv_1504_05801.eq15_integral_sum_eq_permPowerSumEulerSum`
  formalizes the corrected exponent $m$.
-/

@[expose] public section

namespace Papers.arxiv_1504_05801

open Filter Topology Padic PadicInt QAnalogue
open scoped PowerSeries

/-! ### 1. Bracket scaling (Equation (2.3)) and moment identities (Equation (2.5)) -/

section BracketScaling

/-- Repaired $q$-bracket scaling identity (Equation (2.3)) on `permLinearArg`:
`[permLinearArg hn w σ k x y]_q = [prefixWeightProd hn w σ]_q * [y + permShiftedArg]_{q^W}`
for any positive weights `w` (`∀ i, 0 < w i`) without coprimality assumptions. -/
theorem qBracket_permLinearArg {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K) (y : ℤ_[p]) :
    qBracket q (permLinearArg hn w σ k x y) =
      QAnalogue.qInt q (prefixWeightProd hn w σ) *
        qBracket (q ^ prefixWeightProd hn w σ)
          (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x) := by
  rw [permLinearArg_eq_prefixWeightProd_mul hn hw σ k x y, qBracket_natCast_mul hq]

/-- Variant of `qBracket_permLinearArg` writing the leading factor via `Padic.qBracket`. -/
theorem qBracket_permLinearArg_eq_qBracket {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K) (y : ℤ_[p]) :
    qBracket q (permLinearArg hn w σ k x y) =
      qBracket q (prefixWeightProd hn w σ : K) *
        qBracket (q ^ prefixWeightProd hn w σ)
          (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x) := by
  rw [qBracket_permLinearArg hq hn hw, qBracket_natCast hq]

end BracketScaling

section MomentIdentities

/-- Continuous shifted $q$-bracket map
`y ↦ Padic.qBracket (q ^ W) (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x)`
on `ℤ_[p]`. -/
noncomputable def permShiftedBracketMap (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦
      Padic.qBracket (q ^ prefixWeightProd hn w σ)
        (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x), by
    have heq :
        (fun y : ℤ_[p] ↦
          Padic.qBracket (q ^ prefixWeightProd hn w σ)
            (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x)) =
          fun y : ℤ_[p] ↦
            Padic.qBracket (q ^ prefixWeightProd hn w σ)
              (permShiftedArg hn w σ k x + 1 * algebraMap ℚ_[p] K (y : ℚ_[p])) := by
      ext y
      rw [one_mul, add_comm]
    rw [heq]
    exact (Padic.contDiffOne_qBracket_affine (p := p)
      (Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd hn w σ))
      (norm_permShiftedArg_mul_one_sub_pow_lt hn hw σ k hq hx) (by simp)).continuous⟩

@[simp]
theorem permShiftedBracketMap_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    {hq : ‖1 - q‖ < Padic.expRadius p} {n : ℕ} {hn : 1 ≤ n} {w : Fin n → ℕ}
    {hw : ∀ i, 0 < w i} {σ : Equiv.Perm (Fin n)} {k : Fin (n - 1) → ℕ} {x : K}
    {hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p} (y : ℤ_[p]) :
    permShiftedBracketMap p q hq hn hw σ k x hx y =
      Padic.qBracket (q ^ prefixWeightProd hn w σ)
        (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x) := rfl

/-- Scalar factorization of `permBracketMap` as
`QAnalogue.qInt q W • permShiftedBracketMap ...` in `C(ℤ_[p], K)`. -/
theorem permBracketMap_eq_qInt_smul_permShiftedBracketMap {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K)
    (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) :
    permBracketMap p q hq hn w σ k x hx =
      QAnalogue.qInt q (prefixWeightProd hn w σ) •
        permShiftedBracketMap p q hq hn hw σ k x hx :=
  ContinuousMap.ext fun y ↦ qBracket_permLinearArg hq hn hw σ k x y

/-- Fermionic $q$-moment evaluation of `permShiftedBracketMap ^ m` as the Carlitz $q$-Euler
polynomial `Padic.qEulerPoly (q ^ W) m (permShiftedArg hn w σ k x)`. -/
theorem fermionicQIntegral_permShiftedBracket_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (m : ℕ) :
    fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
        (by
          rw [norm_sub_rev]
          exact (Padic.norm_one_sub_pow_lt_expRadius hq
            (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
        (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) =
      Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
        (permShiftedArg hn w σ k x) := by
  have hqW := Padic.norm_one_sub_pow_lt_expRadius hq (prefixWeightProd hn w σ)
  have harg := norm_permShiftedArg_mul_one_sub_pow_lt hn hw σ k hq hx
  refine Eq.trans (congrArg _ (ContinuousMap.ext fun y ↦ rfl))
    (fermionicQIntegral_qBracket_coe_add_pow hp2 hqW harg m)

/-- Moment identity (Equation (2.5)) evaluating the $m$-th moment of `permBracketMap` in terms of
`Padic.qEulerPoly`. -/
theorem fermionicQIntegral_permBracket_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (m : ℕ) :
    fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
        (by
          rw [norm_sub_rev]
          exact (Padic.norm_one_sub_pow_lt_expRadius hq
            (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
        (permBracketMap p q hq hn w σ k x hx ^ m) =
      QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
        Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
          (permShiftedArg hn w σ k x) := by
  rw [permBracketMap_eq_qInt_smul_permShiftedBracketMap q hq hn hw σ k x hx, smul_pow, map_smul,
    smul_eq_mul, fermionicQIntegral_permShiftedBracket_pow p hp2 q hq hn hw σ k x hx m]

end MomentIdentities

/-! ### 2. Generating series definitions and Equation (2.4) expansions -/

section QEulerSumDef

/-- Permutation-indexed sum of Carlitz $q$-Euler polynomials (Theorem 2.2):
$\frac{[\prod_{j=1}^{n-1} w_{\sigma(j)}]_q^m}{[2]_{q^{W_\sigma}}}
\sum_{k} (-1)^{\sum k_i} q^{w_{\sigma(n)} S} \mathcal{E}_{m, q^{W_\sigma}}(\cdot)$. -/
noncomputable def permQEulerSum {K : Type*} [Field K] [TopologicalSpace K] (q : K) {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) : K :=
  (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
    QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
    ∑ k ∈ prefixBox hn w σ,
      (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
        q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
        qEulerPoly (q ^ prefixWeightProd hn w σ) m (permShiftedArg hn w σ k x)

/-- Definitional unfolding of `permQEulerSum`. -/
theorem permQEulerSum_def {K : Type*} [Field K] [TopologicalSpace K] (q : K) {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) :
    permQEulerSum q hn w σ m x =
      (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
        QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
        ∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            qEulerPoly (q ^ prefixWeightProd hn w σ) m (permShiftedArg hn w σ k x) :=
  rfl

/-- Permutation-indexed binomial power-sum expansion (Theorem 2.3):
$\frac{1}{[2]_{q^{W_\sigma}}} \sum_{l=0}^m \binom{m}{l} [W_\sigma]_q^l [w_{\sigma(n)}]_q^{m-l}
\mathcal{E}_{l, q^{W_\sigma}}(w_{\sigma(n)} x)
\hat{T}_{m, q^{w_{\sigma(n)}}}(w_{\sigma(1)}, \dots, w_{\sigma(n-1)} \mid l)$. -/
noncomputable def permPowerSumEulerSum {K : Type*} [Field K] [TopologicalSpace K] (q : K)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) : K :=
  (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
    ∑ l ∈ Finset.range (m + 1),
      (m.choose l : K) *
        QAnalogue.qInt q (prefixWeightProd hn w σ) ^ l *
        QAnalogue.qInt q (w (permLastIdx hn σ)) ^ (m - l) *
        qEulerPoly (q ^ prefixWeightProd hn w σ) l
          ((w (permLastIdx hn σ) : K) * x) *
        permSymmetricAltQPowerSum hn w σ q m l

/-- Definitional unfolding of `permPowerSumEulerSum`. -/
theorem permPowerSumEulerSum_def {K : Type*} [Field K] [TopologicalSpace K] (q : K)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) :
    permPowerSumEulerSum q hn w σ m x =
      (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
        ∑ l ∈ Finset.range (m + 1),
          (m.choose l : K) *
            QAnalogue.qInt q (prefixWeightProd hn w σ) ^ l *
            QAnalogue.qInt q (w (permLastIdx hn σ)) ^ (m - l) *
            qEulerPoly (q ^ prefixWeightProd hn w σ) l
              ((w (permLastIdx hn σ) : K) * x) *
            permSymmetricAltQPowerSum hn w σ q m l := rfl

end QEulerSumDef

section ExpSeriesExpansion

/-- Intermediate exponential series expansion (middle line of Equation (2.4)): summability and
`tsum` formula for `fermionicQIntegral ... (permExpGenIntegrand ...)` in terms of moments of
`permShiftedBracketMap`. -/
theorem fermionicQIntegral_permExpGenIntegrand_eq_tsum_integral (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [CompleteSpace K] (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ)
    (x : K) (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Summable (fun m : ℕ ↦
        QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
            (by
              rw [norm_sub_rev]
              exact (Padic.norm_one_sub_pow_lt_expRadius hq
                (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
            (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) *
          (t ^ m / (m.factorial : K))) ∧
      fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
          (by
            rw [norm_sub_rev]
            exact (Padic.norm_one_sub_pow_lt_expRadius hq
              (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
          (permExpGenIntegrand p q hq hn w σ k x hx t ht) =
        ∑' m : ℕ,
          QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
            fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
              (by
                rw [norm_sub_rev]
                exact (Padic.norm_one_sub_pow_lt_expRadius hq
                  (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
              (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) *
            (t ^ m / (m.factorial : K)) := by
  have hqW : ‖q ^ prefixWeightProd hn w σ - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact (Padic.norm_one_sub_pow_lt_expRadius hq
      (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one
  have hft : ‖permBracketMap p q hq hn w σ k x hx‖ * ‖t‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right (norm_permBracketMap_le hq hn w σ k hx)
      (norm_nonneg t)).trans_lt ht
  obtain ⟨hc, hsumm, heq⟩ :=
    fermionicQIntegral_exp_mul_eq_tsum (p := p) hp2 hqW (permBracketMap p q hq hn w σ k x hx) hft
  have heq' := heq hc
  have hcongr :
      (⟨fun y : ℤ_[p] ↦ Padic.exp (permBracketMap p q hq hn w σ k x hx y * t), hc⟩ :
        C(ℤ_[p], K)) = permExpGenIntegrand p q hq hn w σ k x hx t ht :=
    ContinuousMap.ext fun y ↦ rfl
  have hterm : ∀ m : ℕ,
      fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ) hqW
          (permBracketMap p q hq hn w σ k x hx ^ m) * (t ^ m / (m.factorial : K)) =
        QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ) hqW
            (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) *
          (t ^ m / (m.factorial : K)) := fun m ↦ by
    rw [permBracketMap_eq_qInt_smul_permShiftedBracketMap q hq hn hw σ k x hx, smul_pow, map_smul,
      smul_eq_mul]
  refine ⟨hsumm.congr hterm, ?_⟩
  rw [← hcongr, heq']
  exact tsum_congr hterm

/-- Full exponential series expansion (Equation (2.4)) of the inner fermionic $q$-integral in
terms of Carlitz $q$-Euler polynomials `Padic.qEulerPoly`. -/
theorem fermionicQIntegral_permExpGenIntegrand_eq_tsum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Summable (fun m : ℕ ↦
        (QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
            (permShiftedArg hn w σ k x)) *
          (t ^ m / (m.factorial : K))) ∧
      fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
          (by
            rw [norm_sub_rev]
            exact (Padic.norm_one_sub_pow_lt_expRadius hq
              (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
          (permExpGenIntegrand p q hq hn w σ k x hx t ht) =
        ∑' m : ℕ,
          (QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
            Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
              (permShiftedArg hn w σ k x)) *
            (t ^ m / (m.factorial : K)) := by
  obtain ⟨hsumm, heq⟩ :=
    fermionicQIntegral_permExpGenIntegrand_eq_tsum_integral p hp2 q hq hn hw σ k x hx t ht
  have hterm : ∀ m : ℕ,
      QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
            (by
              rw [norm_sub_rev]
              exact (Padic.norm_one_sub_pow_lt_expRadius hq
                (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
            (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) *
          (t ^ m / (m.factorial : K)) =
        (QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
            (permShiftedArg hn w σ k x)) *
          (t ^ m / (m.factorial : K)) := fun m ↦ by
    rw [fermionicQIntegral_permShiftedBracket_pow p hp2 q hq hn hw σ k x hx m]
  refine ⟨hsumm.congr hterm, ?_⟩
  rw [heq]
  exact tsum_congr hterm

/-- Full power-series expansion of `permExpGenIntegral` in terms of
`permQEulerSum`. -/
theorem permExpGenIntegral_eq_tsum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (t : K)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    permExpGenIntegral p hp2 q hq hn w σ x hx t ht =
      ∑' m : ℕ, permQEulerSum q hn w σ m x * (t ^ m / (m.factorial : K)) := by
  let c : (Fin (n - 1) → ℕ) → K := fun k ↦
    (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
      q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k)
  have hterm_summ : ∀ k ∈ prefixBox hn w σ,
      Summable (fun m : ℕ ↦
        c k * (QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
            (permShiftedArg hn w σ k x)) * (t ^ m / (m.factorial : K))) := fun k _ ↦ by
    obtain ⟨hs, _⟩ := fermionicQIntegral_permExpGenIntegrand_eq_tsum p hp2 q hq hn hw σ k x hx t ht
    simpa only [mul_assoc] using hs.mul_left (c k)
  rw [permExpGenIntegral_def]
  have hbox : ∑ k ∈ prefixBox hn w σ,
      c k * fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
        (by
          rw [norm_sub_rev]
          exact (Padic.norm_one_sub_pow_lt_expRadius hq
            (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
        (permExpGenIntegrand p q hq hn w σ k x hx t ht) =
      ∑' m : ℕ, ∑ k ∈ prefixBox hn w σ,
        c k * (QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
          Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
            (permShiftedArg hn w σ k x)) * (t ^ m / (m.factorial : K)) := by
    rw [Summable.tsum_finsetSum (s := prefixBox hn w σ) hterm_summ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hs, heq⟩ :=
      fermionicQIntegral_permExpGenIntegrand_eq_tsum p hp2 q hq hn hw σ k x hx t ht
    rw [heq, ← hs.tsum_mul_left (c k)]
    exact tsum_congr fun m ↦ by ring
  have hbox_summ : Summable (fun m : ℕ ↦ ∑ k ∈ prefixBox hn w σ,
      c k * (QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
        Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
          (permShiftedArg hn w σ k x)) * (t ^ m / (m.factorial : K))) :=
    (hasSum_sum fun k hk ↦ (hterm_summ k hk).hasSum).summable
  change (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
      ∑ k ∈ prefixBox hn w σ,
        c k * fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ) _ _ = _
  rw [hbox, ← hbox_summ.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [Finset.mul_sum, permQEulerSum_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [c]
  ring

end ExpSeriesExpansion

section Boundedness

/-- Ultrametric boundedness of the exponential generating series
`∑ m, permQEulerSum q hn w σ m x * (m!)⁻¹ * X ^ m` at radius `r ≥ 0` whenever
`max 1 ‖x‖ * r ≤ Padic.expRadius p`. -/
theorem isBoundedPadic_permQEulerSum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : max 1 ‖x‖ * r ≤ expRadius p) :
    PowerSeries.IsBoundedPadic r
      (PowerSeries.mk fun m : ℕ ↦ permQEulerSum q hn w σ m x * (m.factorial : K)⁻¹) := by
  have hq1 : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans expRadius_lt_one
  have hq_norm : ‖q‖ = 1 := PadicInt.norm_eq_one_of_norm_sub_one_lt_one hq1
  have hqW1 : ‖q ^ prefixWeightProd hn w σ - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_one_sub_pow_lt_expRadius hq _).trans expRadius_lt_one
  have h2_norm : ‖(QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹‖ = 1 := by
    rw [norm_inv, QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one, show (1 : K) + q ^ prefixWeightProd hn w σ =
        1 + (q ^ prefixWeightProd hn w σ) ^ (1 : ℤ) by rw [zpow_one],
      PadicInt.norm_one_add_zpow_eq_one hp2 hqW1 1, inv_one]
  rw [PowerSeries.isBoundedPadic_def]
  refine ⟨1, zero_le_one, fun m ↦ ?_⟩
  rw [PowerSeries.coeff_mk, norm_mul, permQEulerSum_def, norm_mul, norm_mul, h2_norm, one_mul]
  have hterm_norm : ∀ k ∈ prefixBox hn w σ,
      ‖(-1 : K) ^ (∑ i : Fin (n - 1), k i) *
          q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
          qEulerPoly (q ^ prefixWeightProd hn w σ) m
            (permShiftedArg hn w σ k x)‖ *
        ‖QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m‖ ≤ max 1 ‖x‖ ^ m := by
    intro k _
    have hpow_norm :
        ‖(-1 : K) ^ (∑ i : Fin (n - 1), k i) *
          q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k)‖ = 1 := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hq_norm, one_pow]
    rw [norm_mul, hpow_norm, one_mul, mul_comm, ← norm_mul,
      ← fermionicQIntegral_permBracket_pow p hp2 q hq hn hw σ k x hx m]
    have hbd := (PadicInt.norm_fermionicQIntegral_le hp2 hqW1
      (permBracketMap p q hq hn w σ k x hx ^ m))
    have hpow_le : ‖permBracketMap p q hq hn w σ k x hx ^ m‖ ≤ max 1 ‖x‖ ^ m := by
      refine (ContinuousMap.norm_le _ (pow_nonneg (le_max_of_le_left zero_le_one) m)).mpr fun y ↦ ?_
      rw [ContinuousMap.coe_pow, Pi.pow_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((ContinuousMap.norm_coe_le_norm _ y).trans
          (norm_permBracketMap_le hq hn w σ k hx)) m
    exact hbd.trans hpow_le
  have hsum_norm :
      ‖QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m‖ *
        ‖∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            qEulerPoly (q ^ prefixWeightProd hn w σ) m
              (permShiftedArg hn w σ k x)‖ ≤ max 1 ‖x‖ ^ m := by
    rw [← norm_mul, Finset.mul_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (pow_nonneg (le_max_of_le_left zero_le_one) m) fun k hk ↦ ?_
    rw [norm_mul, mul_comm ‖QAnalogue.qInt q _ ^ m‖]
    exact hterm_norm k hk
  calc
    ‖QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m‖ *
        ‖∑ k ∈ prefixBox hn w σ, _‖ * ‖(m.factorial : K)⁻¹‖ * r ^ m
      ≤ max 1 ‖x‖ ^ m * ‖(m.factorial : K)⁻¹‖ * r ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum_norm (norm_nonneg _)) (pow_nonneg hr0 m)
    _ = ‖(m.factorial : K)⁻¹‖ * (max 1 ‖x‖ * r) ^ m := by rw [mul_pow]; ring
    _ ≤ ‖(m.factorial : K)⁻¹‖ * expRadius p ^ m :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (le_max_of_le_left zero_le_one) hr0) hr m)
          (norm_nonneg _)
    _ ≤ 1 := norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m

end Boundedness

/-! ### 3. Shifted bracket decomposition (Equation (2.6)), Equations (2.7) and (2.8) -/

section ShiftedDecomposition

/-- Repaired $q$-bracket decomposition (Equation (2.6)) of
`[y + w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j=1}^{n-1} k_j / w_{\sigma(j)}]_{q^{W_\sigma}}`. -/
theorem qBracket_add_permShiftedArg {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) {x : K}
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (y : ℤ_[p]) :
    qBracket (q ^ prefixWeightProd hn w σ)
        (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x) =
      (QAnalogue.qInt q (w (permLastIdx hn σ)) /
          QAnalogue.qInt q (prefixWeightProd hn w σ)) *
        QAnalogue.qInt (q ^ w (permLastIdx hn σ))
          (prefixWeightSum hn w σ k) +
        q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
          qBracket (q ^ prefixWeightProd hn w σ)
            (algebraMap ℚ_[p] K (y : ℚ_[p]) + (w (permLastIdx hn σ) : K) * x) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  set W : ℕ := prefixWeightProd hn w σ
  set d : ℕ := w (permLastIdx hn σ)
  set S : ℕ := prefixWeightSum hn w σ k
  have hW_pos : 0 < W := pos_prefixWeightProd hn hw σ
  have hW_ne : (W : K) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
  have hne : ∀ i, (w i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hw i).ne'
  have hsplit : permShiftedArg hn w σ k x = (d : K) * x + ((d * S : ℕ) : K) / (W : K) := by
    refine mul_left_cancel₀ hW_ne ?_
    rw [prefixWeightProd_mul_permShiftedArg hn w σ k x hne, mul_add,
      mul_div_cancel₀ _ hW_ne, ← prefixWeightProd_mul_last hn w σ, Nat.cast_mul]
    ring
  have harg : algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x =
      ((d * S : ℕ) : K) / (W : K) + (algebraMap ℚ_[p] K (y : ℚ_[p]) + (d : K) * x) := by
    rw [hsplit]
    ring
  have hqW : ‖1 - q ^ W‖ < expRadius p := norm_one_sub_pow_lt_expRadius hq W
  have h1 : ‖((d * S : ℕ) : K) / (W : K)‖ * ‖1 - q ^ W‖ < expRadius p := by
    have hWnorm : ‖(W : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hW_ne
    rw [norm_one_sub_pow_eq hq W, norm_div,
      show ‖((d * S : ℕ) : K)‖ / ‖(W : K)‖ * (‖(W : K)‖ * ‖1 - q‖) =
        ‖((d * S : ℕ) : K)‖ * ‖1 - q‖ by field_simp [hWnorm]]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans_lt hq
  have h2 : ‖algebraMap ℚ_[p] K (y : ℚ_[p]) + (d : K) * x‖ * ‖1 - q ^ W‖ < expRadius p := by
    have hnorm : ‖algebraMap ℚ_[p] K (y : ℚ_[p]) + (d : K) * x‖ ≤ max 1 ‖x‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_algebraMap', PadicInt.norm_coe]
        exact (PadicInt.norm_le_one y).trans (le_max_left 1 ‖x‖)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg x)
          (IsUltrametricDist.norm_natCast_le_one K d)).trans (le_max_right 1 ‖x‖)
    have hW1 : ‖1 - q ^ W‖ ≤ ‖1 - q‖ := by
      rw [norm_one_sub_pow_eq hq W]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K W)
    calc
      ‖algebraMap ℚ_[p] K (y : ℚ_[p]) + (d : K) * x‖ * ‖1 - q ^ W‖
        ≤ max 1 ‖x‖ * ‖1 - q‖ :=
          mul_le_mul hnorm hW1 (norm_nonneg _) (le_max_of_le_left zero_le_one)
      _ = max ‖1 - q‖ (‖x‖ * ‖1 - q‖) := by
          rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
      _ < expRadius p := max_lt hq hx
  rw [harg, qBracket_add hqW h1 h2]
  have hqPow_eq : qPow (q ^ W) (((d * S : ℕ) : K) / (W : K)) = q ^ (d * S) := by
    rw [qPow_pow_left hq W, mul_div_cancel₀ _ hW_ne, qPow_natCast hq (d * S)]
  have hqIntW_ne : QAnalogue.qInt q W ≠ 0 :=
    qInt_ne_zero_of_norm_one_sub_lt_expRadius hq hW_pos
  have hqBrack_eq : qBracket (q ^ W) (((d * S : ℕ) : K) / (W : K)) =
      (QAnalogue.qInt q d / QAnalogue.qInt q W) * QAnalogue.qInt (q ^ d) S := by
    refine mul_left_cancel₀ hqIntW_ne ?_
    rw [← qBracket_natCast_mul hq W, mul_div_cancel₀ _ hW_ne, qBracket_natCast hq (d * S),
      QAnalogue.qInt_mul, ← mul_assoc, mul_div_cancel₀ _ hqIntW_ne]
  rw [hqPow_eq, hqBrack_eq]

end ShiftedDecomposition

section BinomialMomentAndPowerSum

/-- Repaired binomial moment expansion (Equation (2.7)) of `permShiftedBracketMap ^ m`. -/
theorem fermionicQIntegral_qBracket_permShiftedArg_pow (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (m : ℕ) :
    fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
        (by
          rw [norm_sub_rev]
          exact (Padic.norm_one_sub_pow_lt_expRadius hq
            (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
        (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) *
          (QAnalogue.qInt q (w (permLastIdx hn σ)) /
              QAnalogue.qInt q (prefixWeightProd hn w σ)) ^ (m - l) *
            QAnalogue.qInt (q ^ w (permLastIdx hn σ))
              (prefixWeightSum hn w σ k) ^ (m - l) *
            q ^ (l * w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) l
              ((w (permLastIdx hn σ) : K) * x) := by
  set W : ℕ := prefixWeightProd hn w σ
  set d : ℕ := w (permLastIdx hn σ)
  set S : ℕ := prefixWeightSum hn w σ k
  have hqW : ‖1 - q ^ W‖ < Padic.expRadius p := Padic.norm_one_sub_pow_lt_expRadius hq W
  have hqW1 : ‖q ^ W - 1‖ < 1 := by rw [norm_sub_rev]; exact hqW.trans Padic.expRadius_lt_one
  have hdx : ‖(d : K) * x‖ * ‖1 - q ^ W‖ < Padic.expRadius p := by
    rw [norm_mul, Padic.norm_one_sub_pow_eq hq W]
    have hle1 : ‖(d : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K d
    have hle2 : ‖(W : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K W
    calc
      ‖(d : K)‖ * ‖x‖ * (‖(W : K)‖ * ‖1 - q‖)
        ≤ 1 * ‖x‖ * (1 * ‖1 - q‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hle1 (norm_nonneg x))
            (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)) (by positivity) (by positivity)
      _ = ‖x‖ * ‖1 - q‖ := by ring
      _ < Padic.expRadius p := hx
  let B_dx : C(ℤ_[p], K) :=
    ⟨fun y : ℤ_[p] ↦ Padic.qBracket (q ^ W) (algebraMap ℚ_[p] K (y : ℚ_[p]) + (d : K) * x), by
      simpa only [add_comm _ ((d : K) * x)] using
        Padic.continuous_qBracket_add_coe_pow hqW hdx 1 |>.comp continuous_id |>.congr
          fun y ↦ by simp⟩
  have hpow : permShiftedBracketMap p q hq hn hw σ k x hx ^ m =
      ∑ l ∈ Finset.range (m + 1),
        ((m.choose l : K) *
          (QAnalogue.qInt q d / QAnalogue.qInt q W) ^ (m - l) *
          QAnalogue.qInt (q ^ d) S ^ (m - l) *
          q ^ (l * d * S)) • (B_dx ^ l) := by
    ext y
    simp only [ContinuousMap.coe_pow, Pi.pow_apply, permShiftedBracketMap_apply,
      ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, B_dx,
      ContinuousMap.coe_mk]
    rw [qBracket_add_permShiftedArg hq hn hw σ k hx y, add_comm, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul, show d * S * l = l * d * S by ring]
    dsimp only [d, S, W]
    ring
  rw [hpow, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hint : fermionicQIntegral p hp2 (q ^ W) hqW1 (B_dx ^ l) =
      Padic.qEulerPoly (q ^ W) l ((d : K) * x) := by
    refine Eq.trans (congrArg (fermionicQIntegral p hp2 (q ^ W) hqW1)
      (ContinuousMap.ext fun y ↦ rfl))
      (fermionicQIntegral_qBracket_coe_add_pow hp2 hqW hdx l)
  rw [hint]

end BinomialMomentAndPowerSum

section EqFifteen

/-- Algebraic identity (Equation (2.8)) equating `permQEulerSum` to
`permPowerSumEulerSum`. -/
theorem permQEulerSum_eq_permPowerSumEulerSum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    permQEulerSum q hn w σ m x = permPowerSumEulerSum q hn w σ m x := by
  set W : ℕ := prefixWeightProd hn w σ
  set d : ℕ := w (permLastIdx hn σ)
  have hW_pos : 0 < W := pos_prefixWeightProd hn hw σ
  have hqW_ne : QAnalogue.qInt q W ≠ 0 := qInt_ne_zero_of_norm_one_sub_lt_expRadius hq hW_pos
  rw [permQEulerSum_def, permPowerSumEulerSum_def,
    mul_assoc (QAnalogue.qInt (q ^ W) 2)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  have hinner : ∀ k ∈ prefixBox hn w σ,
      QAnalogue.qInt q W ^ m *
        ((-1 : K) ^ (∑ i : Fin (n - 1), k i) *
          q ^ (d * prefixWeightSum hn w σ k) *
          qEulerPoly (q ^ W) m (permShiftedArg hn w σ k x)) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) * QAnalogue.qInt q W ^ l * QAnalogue.qInt q d ^ (m - l) *
          qEulerPoly (q ^ W) l ((d : K) * x) *
          (q ^ ((l + 1) * d * prefixWeightSum hn w σ k) *
            QAnalogue.qInt (q ^ d) (prefixWeightSum hn w σ k) ^ (m - l) *
            (-1 : K) ^ (∑ i : Fin (n - 1), k i)) := by
    intro k _
    set S : ℕ := prefixWeightSum hn w σ k
    rw [← fermionicQIntegral_permShiftedBracket_pow p hp2 q hq hn hw σ k x hx m,
      fermionicQIntegral_qBracket_permShiftedArg_pow p hp2 q hq hn hw σ k x hx m,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hW_pow : QAnalogue.qInt q W ^ m * (QAnalogue.qInt q d / QAnalogue.qInt q W) ^ (m - l) =
        QAnalogue.qInt q W ^ l * QAnalogue.qInt q d ^ (m - l) := by
      nth_rw 1 [show m = l + (m - l) by omega]
      rw [pow_add, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (m - l) hqW_ne)]
    have hq_exp : q ^ (d * S) * q ^ (l * d * S) = q ^ ((l + 1) * d * S) := by
      rw [← pow_add, show d * S + l * d * S = (l + 1) * d * S by ring]
    calc
      QAnalogue.qInt q W ^ m *
          ((-1 : K) ^ (∑ i : Fin (n - 1), k i) * q ^ (d * S) *
            ((m.choose l : K) * (QAnalogue.qInt q d / QAnalogue.qInt q W) ^ (m - l) *
              QAnalogue.qInt (q ^ d) S ^ (m - l) * q ^ (l * d * S) *
              qEulerPoly (q ^ W) l ((d : K) * x)))
        = (m.choose l : K) *
            (QAnalogue.qInt q W ^ m * (QAnalogue.qInt q d / QAnalogue.qInt q W) ^ (m - l)) *
            qEulerPoly (q ^ W) l ((d : K) * x) *
            ((q ^ (d * S) * q ^ (l * d * S)) * QAnalogue.qInt (q ^ d) S ^ (m - l) *
              (-1 : K) ^ (∑ i : Fin (n - 1), k i)) := by ring
      _ = (m.choose l : K) * QAnalogue.qInt q W ^ l * QAnalogue.qInt q d ^ (m - l) *
            qEulerPoly (q ^ W) l ((d : K) * x) *
            (q ^ ((l + 1) * d * S) * QAnalogue.qInt (q ^ d) S ^ (m - l) *
              (-1 : K) ^ (∑ i : Fin (n - 1), k i)) := by
          rw [hW_pow, hq_exp]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum, permSymmetricAltQPowerSum_eq hn w σ q m l]

end EqFifteen

/-- Direct integral form of Equation (2.8) (repaired exponent `m` in place of `n`):
the weighted sum of fermionic moments of `permShiftedBracketMap ^ m` equals
`permPowerSumEulerSum`. -/
theorem eq15_integral_sum_eq_permPowerSumEulerSum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < Padic.expRadius p) {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (m : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) :
    (QAnalogue.qInt (q ^ prefixWeightProd hn w σ) 2)⁻¹ *
        QAnalogue.qInt q (prefixWeightProd hn w σ) ^ m *
        ∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
              (by
                rw [norm_sub_rev]
                exact (Padic.norm_one_sub_pow_lt_expRadius hq
                  (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
              (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) =
      permPowerSumEulerSum q hn w σ m x := by
  have hsum :
      ∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            fermionicQIntegral p hp2 (q ^ prefixWeightProd hn w σ)
              (by
                rw [norm_sub_rev]
                exact (Padic.norm_one_sub_pow_lt_expRadius hq
                  (prefixWeightProd hn w σ)).trans Padic.expRadius_lt_one)
              (permShiftedBracketMap p q hq hn hw σ k x hx ^ m) =
        ∑ k ∈ prefixBox hn w σ,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            q ^ (w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
            Padic.qEulerPoly (q ^ prefixWeightProd hn w σ) m
              (permShiftedArg hn w σ k x) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [fermionicQIntegral_permShiftedBracket_pow p hp2 q hq hn hw σ k x hx m]
  rw [hsum, ← permQEulerSum_def,
    permQEulerSum_eq_permPowerSumEulerSum hp2 q hq hn hw σ m x hx]

end Papers.arxiv_1504_05801
