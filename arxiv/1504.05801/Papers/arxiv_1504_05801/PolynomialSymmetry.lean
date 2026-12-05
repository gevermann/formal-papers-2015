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

public import Papers.arxiv_1504_05801.BracketExpansion

/-!
# $S_n$-Symmetry Identities for Carlitz $q$-Euler Polynomials and Power Sums

This module establishes Theorems 2.2 and 2.3 of Section 2 of Dolgy, Kim, and Kim's
*Some identities of symmetry for $q$-Euler polynomials under the symmetric group of degree $n$
arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$* (`arXiv:1504.05801v1`),
specializes both identities to the unit ball, $\mathbb{Z}_p$, $\mathbb{C}_p$, and the classical
Euler polynomial limit $q = 1$, and verifies joint intended-domain satisfiability and
nonvanishing on a $3$-adic $S_3$ witness in $\mathbb{C}_3$.

## Main declarations

* `Papers.arxiv_1504_05801.permQEulerSum_symm`,
  `Papers.arxiv_1504_05801.permQEulerSum_unitBall_symm`,
  `Papers.arxiv_1504_05801.permQEulerSum_padicInt_symm`,
  `Papers.arxiv_1504_05801.permQEulerSum_padicComplex_symm`,
  `Papers.arxiv_1504_05801.permQEulerSum_one_q_symm`: $S_n$-symmetry of
  `Papers.arxiv_1504_05801.permQEulerSum` extracted from
  `Papers.arxiv_1504_05801.permExpGenIntegral_symm` via
  `Papers.arxiv_1504_05801.permExpGenIntegral_eq_tsum` and ultrametric coefficient extraction,
  together with closed unit-ball, $\mathbb{Z}_p$, $\mathbb{C}_p$, and $q = 1$ Euler polynomial
  specializations.
* `Papers.arxiv_1504_05801.permPowerSumEulerSum_symm`,
  `Papers.arxiv_1504_05801.permPowerSumEulerSum_unitBall_symm`,
  `Papers.arxiv_1504_05801.permPowerSumEulerSum_padicInt_symm`,
  `Papers.arxiv_1504_05801.permPowerSumEulerSum_padicComplex_symm`,
  `Papers.arxiv_1504_05801.permPowerSumEulerSum_one_q_symm`: $S_n$-symmetry of
  `Papers.arxiv_1504_05801.permPowerSumEulerSum` derived via
  `Papers.arxiv_1504_05801.permQEulerSum_eq_permPowerSumEulerSum`, together with
  specializations.
* `Papers.arxiv_1504_05801.s3_joint_witness_padicComplex_three_four`,
  `Papers.arxiv_1504_05801.s3_classical_witness_padicComplex_three`: non-degenerate $S_3$
  witnesses on $\mathbb{C}_3$ with $q = 4$, odd weights $w = (3, 5, 7)$ (where $3 \mid w_0$),
  $x = 1$, $t = 3$, and $m = 1, 2$.

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`):
  - Theorem 2.2 (repaired): `Papers.arxiv_1504_05801.permQEulerSum_symm`,
    `Papers.arxiv_1504_05801.permQEulerSum_unitBall_symm`,
    `Papers.arxiv_1504_05801.permQEulerSum_padicInt_symm`,
    `Papers.arxiv_1504_05801.permQEulerSum_padicComplex_symm`,
    `Papers.arxiv_1504_05801.permQEulerSum_one_q_symm`.
  - Theorem 2.3: `Papers.arxiv_1504_05801.permPowerSumEulerSum_symm`,
    `Papers.arxiv_1504_05801.permPowerSumEulerSum_unitBall_symm`,
    `Papers.arxiv_1504_05801.permPowerSumEulerSum_padicInt_symm`,
    `Papers.arxiv_1504_05801.permPowerSumEulerSum_padicComplex_symm`,
    `Papers.arxiv_1504_05801.permPowerSumEulerSum_one_q_symm`.

## Formalization notes

- Theorem 2.2 (`main.tex` line 266) prints $\sum_{j=1}^{m-1} \frac{k_j}{w_{\sigma(j)}}$ in
  place of $\sum_{j=1}^{n-1} \frac{k_j}{w_{\sigma(j)}}$ inside the argument of
  $\mathcal{E}_{m, q^{w_{\sigma(1)} \cdots w_{\sigma(n-1)}}}$;
  `Papers.arxiv_1504_05801.permQEulerSum` and `Papers.arxiv_1504_05801.permQEulerSum_symm`
  formalize the corrected identity indexed over `Fin (n - 1)`.
-/

@[expose] public section

namespace Papers.arxiv_1504_05801

open Filter Topology Padic PadicInt QAnalogue
open scoped PowerSeries

/-! ### 1. Theorem 2.2: $S_n$-symmetry of `permQEulerSum` -/

section TheoremTwoPointTwo

/-- $S_n$-symmetry of Carlitz $q$-Euler polynomial sums (Theorem 2.2, repaired
`\sum_{j=1}^{n-1}`): extracted from `permExpGenIntegral_symm` via
`permExpGenIntegral_eq_tsum` and `PowerSeries.coeff_eq_of_tsum_eq_eventually`. -/
theorem permQEulerSum_symm (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    permQEulerSum q hn w σ₁ m x = permQEulerSum q hn w σ₂ m x := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hw_pos : ∀ i, 0 < w i := fun i ↦ (hw i).pos
  have hM_pos : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
  set r : ℝ := expRadius p / max 1 ‖x‖
  have hr : 0 < r := div_pos expRadius_pos hM_pos
  have hr_mul : max 1 ‖x‖ * r ≤ expRadius p :=
    (mul_div_cancel₀ (expRadius p) hM_pos.ne').le
  have hb₁ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ‖permQEulerSum q hn w σ₁ k x * (k.factorial : K)⁻¹‖ * r ^ k ≤ C := by
    simpa only [PowerSeries.isBoundedPadic_iff, PowerSeries.coeff_mk] using
      isBoundedPadic_permQEulerSum hp2 q hq hn hw_pos σ₁ hx hr.le hr_mul
  have hb₂ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ‖permQEulerSum q hn w σ₂ k x * (k.factorial : K)⁻¹‖ * r ^ k ≤ C := by
    simpa only [PowerSeries.isBoundedPadic_iff, PowerSeries.coeff_mk] using
      isBoundedPadic_permQEulerSum hp2 q hq hn hw_pos σ₂ hx hr.le hr_mul
  let s : ℕ → K := fun k ↦ algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ k)
  have hsn : ∀ k : ℕ, ‖s k‖ = (p : ℝ)⁻¹ ^ k := fun k ↦ by
    simp only [s, norm_algebraMap', norm_pow, Padic.norm_p]
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simp_rw [hsn]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
  have hs_ne : ∀ k : ℕ, s k ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp
      (by rw [hsn]; exact pow_ne_zero k (inv_ne_zero (by exact_mod_cast hp.out.ne_zero)))
  have heq : ∀ᶠ k in atTop,
      ∑' l : ℕ, (permQEulerSum q hn w σ₁ l x * (l.factorial : K)⁻¹) * s k ^ l =
        ∑' l : ℕ, (permQEulerSum q hn w σ₂ l x * (l.factorial : K)⁻¹) * s k ^ l := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually (Iio_mem_nhds hr)]
      with k hk
    have htk : max 1 ‖x‖ * ‖s k‖ < expRadius p := (lt_div_iff₀' hM_pos).mp hk
    have hsymm := permExpGenIntegral_symm p hp2 q hq hn w hw σ₁ σ₂ x hx (s k) htk
    rw [permExpGenIntegral_eq_tsum p hp2 q hq hn hw_pos σ₁ x hx (s k) htk,
      permExpGenIntegral_eq_tsum p hp2 q hq hn hw_pos σ₂ x hx (s k) htk] at hsymm
    refine Eq.trans (tsum_congr fun l ↦ ?_)
      (hsymm.trans (tsum_congr fun l ↦ ?_)) <;> ring
  have hcoeff := PowerSeries.coeff_eq_of_tsum_eq_eventually hr hb₁ hb₂ hs0 hs_ne heq m
  have hfact_ne : ((m.factorial : K)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact mul_right_cancel₀ hfact_ne hcoeff

/-- Closed unit-ball specialization of `permQEulerSum_symm` for `‖x‖ ≤ 1`. -/
theorem permQEulerSum_unitBall_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) (hx : ‖x‖ ≤ 1) :
    permQEulerSum q hn w σ₁ m x = permQEulerSum q hn w σ₂ m x :=
  permQEulerSum_symm p hp2 q hq hn w hw σ₁ σ₂ m x
    ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hq)

/-- `ℤ_[p]`-point specialization of `permQEulerSum_symm`. -/
theorem permQEulerSum_padicInt_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : ℤ_[p]) :
    permQEulerSum q hn w σ₁ m (algebraMap ℚ_[p] K (x : ℚ_[p])) =
      permQEulerSum q hn w σ₂ m (algebraMap ℚ_[p] K (x : ℚ_[p])) :=
  permQEulerSum_unitBall_symm p hp2 q hq hn w hw σ₁ σ₂ m _
    (by rw [norm_algebraMap', PadicInt.norm_coe]; exact x.norm_le_one)

/-- `ℂ_[p]` specialization of `permQEulerSum_symm`. -/
theorem permQEulerSum_padicComplex_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (q : ℂ_[p]) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : ℂ_[p])
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    permQEulerSum q hn w σ₁ m x = permQEulerSum q hn w σ₂ m x :=
  permQEulerSum_symm p hp2 q hq hn w hw σ₁ σ₂ m x hx

/-- Classical $q = 1$ specialization of `permQEulerSum_symm` in terms of `Polynomial.euler`
for every `x : K`. -/
theorem permQEulerSum_one_q_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, Odd (w i))
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) :
    (2 : K)⁻¹ * (prefixWeightProd hn w σ₁ : K) ^ m *
        ∑ k ∈ prefixBox hn w σ₁,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            Polynomial.aeval (permShiftedArg hn w σ₁ k x) (Polynomial.euler m) =
      (2 : K)⁻¹ * (prefixWeightProd hn w σ₂ : K) ^ m *
        ∑ k ∈ prefixBox hn w σ₂,
          (-1 : K) ^ (∑ i : Fin (n - 1), k i) *
            Polynomial.aeval (permShiftedArg hn w σ₂ k x) (Polynomial.euler m) := by
  have h1 : ‖(1 : K) - 1‖ < expRadius p := by simpa using expRadius_pos
  have hx : ‖x‖ * ‖(1 : K) - 1‖ < expRadius p := by simpa using expRadius_pos
  have hsymm := permQEulerSum_symm p hp2 (1 : K) h1 hn w hw σ₁ σ₂ m x hx
  simpa only [permQEulerSum_def, one_pow, QAnalogue.qInt_one_left, Nat.cast_ofNat, mul_one,
    qEulerPoly_one_q] using hsymm

end TheoremTwoPointTwo

/-! ### 2. Theorem 2.3: $S_n$-symmetry of `permPowerSumEulerSum` -/

section TheoremTwoPointThree

/-- $S_n$-symmetry of alternating $q$-power sum Euler expansions (Theorem 2.3), derived from
`permQEulerSum_symm` and `permQEulerSum_eq_permPowerSumEulerSum`. -/
theorem permPowerSumEulerSum_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : K)
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    permPowerSumEulerSum q hn w σ₁ m x = permPowerSumEulerSum q hn w σ₂ m x := by
  have hw_pos : ∀ i, 0 < w i := fun i ↦ (hw i).pos
  rw [← permQEulerSum_eq_permPowerSumEulerSum hp2 q hq hn hw_pos σ₁ m x hx,
    ← permQEulerSum_eq_permPowerSumEulerSum hp2 q hq hn hw_pos σ₂ m x hx]
  exact permQEulerSum_symm p hp2 q hq hn w hw σ₁ σ₂ m x hx

/-- Closed unit-ball specialization of `permPowerSumEulerSum_symm` for `‖x‖ ≤ 1`. -/
theorem permPowerSumEulerSum_unitBall_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) (hx : ‖x‖ ≤ 1) :
    permPowerSumEulerSum q hn w σ₁ m x = permPowerSumEulerSum q hn w σ₂ m x :=
  permPowerSumEulerSum_symm p hp2 q hq hn w hw σ₁ σ₂ m x
    ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hq)

/-- `ℤ_[p]`-point specialization of `permPowerSumEulerSum_symm`. -/
theorem permPowerSumEulerSum_padicInt_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : ℤ_[p]) :
    permPowerSumEulerSum q hn w σ₁ m (algebraMap ℚ_[p] K (x : ℚ_[p])) =
      permPowerSumEulerSum q hn w σ₂ m (algebraMap ℚ_[p] K (x : ℚ_[p])) :=
  permPowerSumEulerSum_unitBall_symm p hp2 q hq hn w hw σ₁ σ₂ m _
    (by rw [norm_algebraMap', PadicInt.norm_coe]; exact x.norm_le_one)

/-- `ℂ_[p]` specialization of `permPowerSumEulerSum_symm`. -/
theorem permPowerSumEulerSum_padicComplex_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (q : ℂ_[p]) (hq : ‖1 - q‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (hw : ∀ i, Odd (w i)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : ℂ_[p])
    (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    permPowerSumEulerSum q hn w σ₁ m x = permPowerSumEulerSum q hn w σ₂ m x :=
  permPowerSumEulerSum_symm p hp2 q hq hn w hw σ₁ σ₂ m x hx

/-- Classical $q = 1$ specialization of `permPowerSumEulerSum_symm` in terms of
`Polynomial.euler` and classical alternating power sums for every `x : K`. -/
theorem permPowerSumEulerSum_one_q_symm (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    [Algebra ℚ K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, Odd (w i))
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (m : ℕ) (x : K) :
    (2 : K)⁻¹ * ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) * (prefixWeightProd hn w σ₁ : K) ^ l *
          (w (permLastIdx hn σ₁) : K) ^ (m - l) *
          Polynomial.aeval ((w (permLastIdx hn σ₁) : K) * x) (Polynomial.euler l) *
          ∑ k ∈ prefixBox hn w σ₁,
            ((prefixWeightSum hn w σ₁ k : ℕ) : K) ^ (m - l) *
              (-1 : K) ^ (∑ j : Fin (n - 1), k j) =
      (2 : K)⁻¹ * ∑ l ∈ Finset.range (m + 1),
        (m.choose l : K) * (prefixWeightProd hn w σ₂ : K) ^ l *
          (w (permLastIdx hn σ₂) : K) ^ (m - l) *
          Polynomial.aeval ((w (permLastIdx hn σ₂) : K) * x) (Polynomial.euler l) *
          ∑ k ∈ prefixBox hn w σ₂,
            ((prefixWeightSum hn w σ₂ k : ℕ) : K) ^ (m - l) *
              (-1 : K) ^ (∑ j : Fin (n - 1), k j) := by
  have h1 : ‖(1 : K) - 1‖ < expRadius p := by simpa using expRadius_pos
  have hx : ‖x‖ * ‖(1 : K) - 1‖ < expRadius p := by simpa using expRadius_pos
  have hsymm := permPowerSumEulerSum_symm p hp2 (1 : K) h1 hn w hw σ₁ σ₂ m x hx
  simp only [permPowerSumEulerSum_def, one_pow, QAnalogue.qInt_one_left, Nat.cast_ofNat,
    qEulerPoly_one_q, permSymmetricAltQPowerSum_eq, one_mul] at hsymm
  exact hsymm

end TheoremTwoPointThree

/-! ### 3. Non-degenerate $3$-adic $S_3$ witnesses on $\mathbb{C}_3$ -/

section SThreeWitnesses

private lemma norm_three_padicComplex : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
    (by simpa using Padic.norm_p (p := 3))

private lemma norm_one_sub_four_padicComplex : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, norm_three_padicComplex]
  exact inv_lt_expRadius (p := 3) (by decide)

private lemma odd_weights_three_five_seven : ∀ i : Fin 3, Odd ((![3, 5, 7] : Fin 3 → ℕ) i) := by
  intro i
  fin_cases i <;> decide

private lemma norm_four_pow_sub_one_le : ∀ k : ℕ, ‖(4 : ℂ_[3]) ^ k - 1‖ ≤ (3 : ℝ)⁻¹ := fun k ↦ by
  have hq : ‖(4 : ℂ_[3]) - 1‖ = (3 : ℝ)⁻¹ := by
    rw [show (4 : ℂ_[3]) - 1 = (3 : ℂ_[3]) by norm_num, norm_three_padicComplex]
  have hq1 : ‖(4 : ℂ_[3]) - 1‖ < 1 := by rw [hq]; norm_num
  simpa only [zpow_natCast, hq] using PadicInt.norm_zpow_sub_one_le hq1 (k : ℤ)

private lemma norm_qInt_four_sub_natCast_le (k : ℕ) :
    ‖QAnalogue.qInt (4 : ℂ_[3]) k - (k : ℂ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
  rw [QAnalogue.qInt_def,
    show (k : ℂ_[3]) = ∑ _i ∈ Finset.range k, (1 : ℂ_[3]) by simp,
    ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun i _ ↦ norm_four_pow_sub_one_le i

private lemma norm_qInt_four_pow_sub_natCast_le (d k : ℕ) :
    ‖QAnalogue.qInt ((4 : ℂ_[3]) ^ d) k - (k : ℂ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
  rw [QAnalogue.qInt_def,
    show (k : ℂ_[3]) = ∑ _i ∈ Finset.range k, (1 : ℂ_[3]) by simp,
    ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun i _ ↦ by rw [← pow_mul]; exact norm_four_pow_sub_one_le (d * i)

private lemma norm_sub_mul_le_of_le_one {a a' b b' : ℂ_[3]} {δ : ℝ} (ha : ‖a - a'‖ ≤ δ)
    (hb : ‖b - b'‖ ≤ δ) (ha' : ‖a'‖ ≤ 1) (hbb : ‖b‖ ≤ 1) (hδ : 0 ≤ δ) :
    ‖a * b - a' * b'‖ ≤ δ := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right hδ hbb).trans' (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · rw [norm_mul]
    exact (mul_le_of_le_one_left hδ ha').trans' (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

private lemma norm_natCast_padicComplex_three_eq_one {m : ℕ} (hm : ¬ 3 ∣ m) :
    ‖(m : ℂ_[3])‖ = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : ‖(2 : ℂ_[3])‖ = 1 := PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)
  have hr : ‖((m % 3 : ℕ) : ℂ_[3])‖ = 1 := by
    have hr' : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr' with h | h <;> rw [h] <;> simp [h2]
  have hlt : ‖(3 : ℂ_[3]) * ((m / 3 : ℕ) : ℂ_[3])‖ < ‖((m % 3 : ℕ) : ℂ_[3])‖ := by
    rw [hr, norm_mul, norm_three_padicComplex]
    exact (mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] (m / 3))).trans_lt (by norm_num)
  rw [show (m : ℂ_[3]) = ((m % 3 : ℕ) : ℂ_[3]) + (3 : ℂ_[3]) * ((m / 3 : ℕ) : ℂ_[3]) by
      exact_mod_cast (by omega : m = m % 3 + 3 * (m / 3)),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hr]

private lemma norm_qEulerPoly_one_three_sub_le (W : ℕ) :
    ‖qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3 - Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)‖ ≤
      (3 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h4W : ‖(1 : ℂ_[3]) - (4 : ℂ_[3]) ^ W‖ < expRadius 3 :=
    norm_one_sub_pow_lt_expRadius norm_one_sub_four_padicComplex W
  have h4W1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := by
    rw [norm_sub_rev]; exact h4W.trans expRadius_lt_one
  have hden : (1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ 2 ≠ 0 := by
    simpa only [zpow_ofNat] using PadicInt.one_add_zpow_ne_zero (p := 3) (by decide) h4W1 2
  have hden_norm : ‖(1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ 2‖ = 1 := by
    simpa only [zpow_ofNat] using PadicInt.norm_one_add_zpow_eq_one (p := 3) (by decide) h4W1 2
  have h2_norm : ‖(2 : ℂ_[3])‖ = 1 :=
    PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)
  have hlhs : qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3 =
      QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 3 -
        ((4 : ℂ_[3]) ^ W) ^ 4 / ((1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ 2) := by
    rw [qEulerPoly_one_deg hden, show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num,
      qBracket_natCast h4W 3, qPow_natCast h4W 3]
    ring_nf
  have hrhs : Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1) = (3 : ℂ_[3]) - 1 / 2 := by
    rw [Polynomial.euler_one]
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_div₀, map_one, map_ofNat]
  rw [hlhs, hrhs, show (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 3 -
      ((4 : ℂ_[3]) ^ W) ^ 4 / ((1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ 2)) - ((3 : ℂ_[3]) - 1 / 2) =
      (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 3 - (3 : ℂ_[3])) +
        ((1 - ((4 : ℂ_[3]) ^ W) ^ 4) + (((4 : ℂ_[3]) ^ W) ^ 2 - 1) +
          (-(((4 : ℂ_[3]) ^ W) ^ 4 - 1))) / (2 * (1 + ((4 : ℂ_[3]) ^ W) ^ 2)) by
      field_simp [hden]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (norm_qInt_four_pow_sub_natCast_le W 3) ?_)
  rw [norm_div, norm_mul, h2_norm, hden_norm, mul_one, div_one]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [norm_sub_rev, ← pow_mul]
    exact norm_four_pow_sub_one_le (W * 4)
  · rw [← pow_mul]
    exact norm_four_pow_sub_one_le (W * 2)
  · rw [norm_neg, ← pow_mul]
    exact norm_four_pow_sub_one_le (W * 4)

/-- Non-degenerate classical $q = 1$, $S_3$ witness on `ℂ_[3]` at `w = ![3, 5, 7]` (`3 ∣ w 0`),
`x = 1`, `m = 1`: all six permutations produce `349 / 4 ≠ 0`. -/
theorem s3_classical_witness_padicComplex_three (σ : Equiv.Perm (Fin 3)) :
    permQEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) ![3, 5, 7] σ 1 1 = 349 / 4 ∧
      permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) ![3, 5, 7] σ 1 1 = 349 / 4 ∧
      (349 / 4 : ℂ_[3]) ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 : ‖(1 : ℂ_[3]) - 1‖ < expRadius 3 := by simpa using expRadius_pos
  have hx : ‖(1 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 1‖ < expRadius 3 := by simpa using expRadius_pos
  have hsymm_qe := permQEulerSum_symm 3 (by decide) (1 : ℂ_[3]) h1 (by decide : 1 ≤ 3)
    ![3, 5, 7] odd_weights_three_five_seven σ 1 1 1 hx
  have heq : permQEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) ![3, 5, 7] σ 1 1 =
      permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) ![3, 5, 7] σ 1 1 :=
    permQEulerSum_eq_permPowerSumEulerSum (by decide) (1 : ℂ_[3]) h1 (by decide : 1 ≤ 3)
      (fun i ↦ (odd_weights_three_five_seven i).pos) σ 1 1 hx
  have hval : permQEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) ![3, 5, 7] 1 1 1 = 349 / 4 := by
    rw [permQEulerSum_def]
    simp only [one_pow, QAnalogue.qInt_one_left, Nat.cast_ofNat, mul_one, qEulerPoly_one_q,
      Polynomial.euler_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_div₀, map_one,
      map_ofNat]
    rw [prefixBox_def, prefixWeightProd_def]
    simp only [permInitIdx_def, permLastIdx_def, Equiv.Perm.one_apply,
      permShiftedArg_def]
    have hbox : (Fintype.piFinset fun j : Fin 2 ↦
        Finset.range ((![3, 5, 7] : Fin 3 → ℕ) ⟨j.1, by omega⟩)) =
        (Finset.range 3).biUnion fun a ↦ (Finset.range 5).image fun b ↦ ![a, b] := by
      ext k
      simp only [Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      constructor
      · intro ⟨ha, hb⟩
        refine ⟨k 0, ha, k 1, hb, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨ha, hb⟩
    rw [hbox, Finset.sum_biUnion (fun a₁ _ a₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b₂, _, heq'⟩ := Finset.mem_image.mp h2
      exact hne (by simpa using (congrFun heq' 0).symm))]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_image (fun b₁ _ b₂ _ heq' ↦ by
      simpa using congrFun heq' 1)]
    have huniv2 : (Finset.univ : Finset (Fin (3 - 1))) = {0, 1} := by decide
    rw [show (Finset.univ : Finset (Fin (3 - 1))) = {0, 1} from huniv2]
    simp only [Finset.sum_insert (by decide : (0 : Fin (3 - 1)) ∉ ({1} : Finset (Fin (3 - 1)))),
      Finset.sum_singleton, Finset.prod_insert
        (by decide : (0 : Fin (3 - 1)) ∉ ({1} : Finset (Fin (3 - 1)))),
      Finset.prod_singleton]
    norm_num [Finset.sum_range_succ]
  exact ⟨hsymm_qe.trans hval, heq.symm.trans (hsymm_qe.trans hval), by norm_num⟩

private lemma s3_joint_witness_alt_qPowerSum_sub_le (l : ℕ) :
    ‖permSymmetricAltQPowerSum (by decide : 1 ≤ 3) ![3, 5, 7] (Equiv.swap 0 2)
          (4 : ℂ_[3]) 1 l -
        permSymmetricAltQPowerSum (by decide : 1 ≤ 3) ![3, 5, 7] (Equiv.swap 0 2)
          (1 : ℂ_[3]) 1 l‖ ≤ (3 : ℝ)⁻¹ := by
  set w : Fin 3 → ℕ := ![3, 5, 7]
  set σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  set d : ℕ := w (permLastIdx (by decide : 1 ≤ 3) σ₂)
  have h4_norm : ‖(4 : ℂ_[3])‖ = 1 := norm_natCast_padicComplex_three_eq_one (by decide)
  rw [permSymmetricAltQPowerSum_eq, permSymmetricAltQPowerSum_eq,
    ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
  set S : ℕ := prefixWeightSum (by decide : 1 ≤ 3) w σ₂ k
  have h1_le : ‖(-1 : ℂ_[3]) ^ (∑ j : Fin (3 - 1), k j)‖ = 1 := by
    rw [norm_pow, norm_neg, norm_one, one_pow]
  simp only [one_pow, QAnalogue.qInt_one_left, one_mul]
  have hA : ‖(4 : ℂ_[3]) ^ ((l + 1) * d * S) - 1‖ ≤ (3 : ℝ)⁻¹ :=
    norm_four_pow_sub_one_le _
  have hB : ‖QAnalogue.qInt ((4 : ℂ_[3]) ^ d) S ^ (1 - l) - (S : ℂ_[3]) ^ (1 - l)‖ ≤
      (3 : ℝ)⁻¹ := by
    rcases eq_or_ne (1 - l) 0 with h0 | h1
    · rw [h0, pow_zero, pow_zero, sub_self, norm_zero]; positivity
    · obtain rfl : l = 0 := by omega
      simp only [Nat.sub_zero, pow_one]
      exact norm_qInt_four_pow_sub_natCast_le d S
  have hC : ‖(4 : ℂ_[3]) ^ ((l + 1) * d * S) *
        QAnalogue.qInt ((4 : ℂ_[3]) ^ d) S ^ (1 - l) -
      (1 : ℂ_[3]) * (S : ℂ_[3]) ^ (1 - l)‖ ≤ (3 : ℝ)⁻¹ := by
    refine norm_sub_mul_le_of_le_one hA hB (by simp) ?_ (by positivity)
    rcases eq_or_ne (1 - l) 0 with h0 | h1
    · rw [h0, pow_zero, norm_one]
    · obtain rfl : l = 0 := by omega
      rw [Nat.sub_zero, pow_one, QAnalogue.qInt_def]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
        rw [norm_pow, norm_pow, h4_norm, one_pow, one_pow]
  rw [show (4 : ℂ_[3]) ^ ((l + 1) * d * S) *
      QAnalogue.qInt ((4 : ℂ_[3]) ^ d) S ^ (1 - l) *
      (-1 : ℂ_[3]) ^ (∑ j : Fin (3 - 1), k j) -
    (S : ℂ_[3]) ^ (1 - l) * (-1 : ℂ_[3]) ^ (∑ j : Fin (3 - 1), k j) =
    ((4 : ℂ_[3]) ^ ((l + 1) * d * S) * QAnalogue.qInt ((4 : ℂ_[3]) ^ d) S ^ (1 - l) -
      (1 : ℂ_[3]) * (S : ℂ_[3]) ^ (1 - l)) *
      (-1 : ℂ_[3]) ^ (∑ j : Fin (3 - 1), k j) by rw [one_mul]; ring,
    norm_mul, h1_le, mul_one]
  exact hC

private lemma s3_joint_witness_permPowerSum_sub_le :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    ‖permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 -
        permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1‖ ≤ (3 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let w : Fin 3 → ℕ := ![3, 5, 7]
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 3) w σ₂
  set d : ℕ := w (permLastIdx (by decide : 1 ≤ 3) σ₂)
  have hq : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := norm_one_sub_four_padicComplex
  have hd_eq : d = 3 := by
    rw [show d = w (permLastIdx (by decide : 1 ≤ 3) σ₂) from rfl,
      permLastIdx_def]
    decide
  have h4W1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := by
    rw [norm_sub_rev]; exact (norm_one_sub_pow_lt_expRadius hq W).trans expRadius_lt_one
  have h2_norm : ‖(2 : ℂ_[3])‖ = 1 :=
    PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)
  have h2W_norm : ‖(1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W‖ = 1 := by
    simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one (p := 3) (by decide) h4W1 1
  have hinv_diff : ‖(QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)⁻¹ - (2 : ℂ_[3])⁻¹‖ ≤ (3 : ℝ)⁻¹ := by
    have hne2 : (2 : ℂ_[3]) ≠ 0 := by norm_num
    have hne2W : (1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [h2W_norm]; exact one_ne_zero)
    rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      show ((1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W)⁻¹ - (2 : ℂ_[3])⁻¹ =
        (1 - (4 : ℂ_[3]) ^ W) / (((1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W) * 2) by
        field_simp [hne2, hne2W]; ring,
      norm_div, norm_mul, h2W_norm, h2_norm, mul_one, div_one, norm_sub_rev]
    exact norm_four_pow_sub_one_le W
  have h4_norm : ‖(4 : ℂ_[3])‖ = 1 := norm_natCast_padicComplex_three_eq_one (by decide)
  have hT_norm : ∀ l : ℕ, ‖permSymmetricAltQPowerSum (by decide : 1 ≤ 3) w σ₂
      (4 : ℂ_[3]) 1 l‖ ≤ 1 := fun l ↦ by
    rw [permSymmetricAltQPowerSum_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
    simp only [norm_mul, norm_pow, h4_norm, one_pow, one_mul, norm_neg, norm_one, mul_one]
    rcases eq_or_ne (1 - l) 0 with h0 | h1
    · rw [h0, pow_zero]
    · obtain rfl : l = 0 := by omega
      rw [Nat.sub_zero, pow_one, QAnalogue.qInt_def]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
        rw [norm_pow, norm_pow, h4_norm, one_pow, one_pow]
  have hqInt_le : ∀ k : ℕ, ‖QAnalogue.qInt (4 : ℂ_[3]) k‖ ≤ 1 := fun k ↦ by
    rw [QAnalogue.qInt_def]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
      rw [norm_pow, h4_norm, one_pow]
  have hE3 : ‖Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)‖ = 1 := by
    rw [Polynomial.euler_one]
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_div₀, map_one, map_ofNat]
    rw [show (3 : ℂ_[3]) - 1 / 2 = (5 : ℂ_[3]) / 2 by norm_num, norm_div, h2_norm,
      show ‖(5 : ℂ_[3])‖ = 1 from norm_natCast_padicComplex_three_eq_one (m := 5) (by decide),
      div_one]
  have hE1 : ‖qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3‖ ≤ 1 := by
    have hE1d := norm_qEulerPoly_one_three_sub_le W
    have hlt : ‖qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3 -
        Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)‖ <
        ‖Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)‖ := by
      rw [hE3]; exact hE1d.trans_lt (by norm_num)
    rw [show qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3 =
        Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1) +
          (qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3 -
            Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne.symm, max_eq_left hlt.le, hE3]
  have hsum_diff : ‖∑ l ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose l : ℂ_[3]) * QAnalogue.qInt (4 : ℂ_[3]) W ^ l *
          QAnalogue.qInt (4 : ℂ_[3]) d ^ (1 - l) *
          qEulerPoly ((4 : ℂ_[3]) ^ W) l ((d : ℂ_[3]) * 1) *
          permSymmetricAltQPowerSum (by decide : 1 ≤ 3) w σ₂ (4 : ℂ_[3]) 1 l -
      ∑ l ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose l : ℂ_[3]) * QAnalogue.qInt (1 : ℂ_[3]) W ^ l *
          QAnalogue.qInt (1 : ℂ_[3]) d ^ (1 - l) *
          qEulerPoly ((1 : ℂ_[3]) ^ W) l ((d : ℂ_[3]) * 1) *
          permSymmetricAltQPowerSum (by decide : 1 ≤ 3) w σ₂ (1 : ℂ_[3]) 1 l‖ ≤
      (3 : ℝ)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l hl ↦ ?_
    rcases Finset.mem_range.mp hl with hl2
    interval_cases l
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_one,
        one_mul, qEulerPoly_zero_deg, QAnalogue.qInt_one_left]
      exact norm_sub_mul_le_of_le_one (norm_qInt_four_sub_natCast_le d)
        (s3_joint_witness_alt_qPowerSum_sub_le 0)
        (IsUltrametricDist.norm_natCast_le_one ℂ_[3] d) (hT_norm 0) (by positivity)
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_one, Nat.sub_self, pow_zero,
        mul_one, one_pow, qEulerPoly_one_q, hd_eq, Nat.cast_ofNat, QAnalogue.qInt_one_left]
      have hWE : ‖QAnalogue.qInt (4 : ℂ_[3]) W * qEulerPoly ((4 : ℂ_[3]) ^ W) 1 3 -
          (W : ℂ_[3]) * Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)‖ ≤ (3 : ℝ)⁻¹ :=
        norm_sub_mul_le_of_le_one (norm_qInt_four_sub_natCast_le W)
          (norm_qEulerPoly_one_three_sub_le W)
          (IsUltrametricDist.norm_natCast_le_one ℂ_[3] W) hE1 (by positivity)
      have hWEnorm : ‖(W : ℂ_[3]) * Polynomial.aeval (3 : ℂ_[3]) (Polynomial.euler 1)‖ ≤ 1 := by
        rw [norm_mul, hE3, mul_one]
        exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] W
      exact norm_sub_mul_le_of_le_one hWE (s3_joint_witness_alt_qPowerSum_sub_le 1) hWEnorm
        (hT_norm 1) (by positivity)
  have hsum4_norm : ‖∑ l ∈ Finset.range (1 + 1),
      ((1 : ℕ).choose l : ℂ_[3]) * QAnalogue.qInt (4 : ℂ_[3]) W ^ l *
        QAnalogue.qInt (4 : ℂ_[3]) d ^ (1 - l) *
        qEulerPoly ((4 : ℂ_[3]) ^ W) l ((d : ℂ_[3]) * 1) *
        permSymmetricAltQPowerSum (by decide : 1 ≤ 3) w σ₂ (4 : ℂ_[3]) 1 l‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l hl ↦ ?_
    rcases Finset.mem_range.mp hl with hl2
    interval_cases l
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_one,
        one_mul, qEulerPoly_zero_deg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hqInt_le d)).trans (hT_norm 0)
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_one, Nat.sub_self, pow_zero,
        mul_one, hd_eq, Nat.cast_ofNat, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hqInt_le W)).trans hE1)).trans (hT_norm 1)
  have h12 : (QAnalogue.qInt ((1 : ℂ_[3]) ^ W) 2)⁻¹ = (2 : ℂ_[3])⁻¹ := by
    simp [QAnalogue.qInt_one_left]
  dsimp only
  rw [permPowerSumEulerSum_def, permPowerSumEulerSum_def]
  change ‖(QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)⁻¹ * _ -
      (QAnalogue.qInt ((1 : ℂ_[3]) ^ W) 2)⁻¹ * _‖ ≤ (3 : ℝ)⁻¹
  rw [h12]
  exact norm_sub_mul_le_of_le_one hinv_diff hsum_diff (by rw [norm_inv, h2_norm, inv_one])
    hsum4_norm (by positivity)

/-- Joint non-degenerate $S_3$ intended-domain witness on `ℂ_[3]` at `q = 4` (`q ≠ 1`),
`w = ![3, 5, 7]` (with `3 ∣ w 0`), `x = 1`, `t = 3`, and degrees `m = 1, 2`:
verifies joint satisfiability of all generating-integral, $q$-Euler polynomial, and alternating
$q$-power-sum symmetry hypotheses, $S_3$-symmetry across `1` and `Equiv.swap 0 2`, agreement
between `permQEulerSum` and `permPowerSumEulerSum`, and nonvanishing at `m = 1`. -/
theorem s3_joint_witness_padicComplex_three_four :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let σ₁ : Equiv.Perm (Fin 3) := 1
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    ∃ (hq : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3)
      (hx : ‖(1 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < expRadius 3)
      (ht : max 1 ‖(1 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < expRadius 3),
      permExpGenIntegral 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w σ₁ 1 hx 3
          ht =
        permExpGenIntegral 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w σ₂ 1 hx 3
          ht ∧
      permQEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₁ 1 1 =
        permQEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 ∧
      permQEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₁ 2 1 =
        permQEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 2 1 ∧
      permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₁ 1 1 =
        permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 ∧
      permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₁ 2 1 =
        permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 2 1 ∧
      permQEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₁ 1 1 =
        permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₁ 1 1 ∧
      permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let w : Fin 3 → ℕ := ![3, 5, 7]
  let σ₁ : Equiv.Perm (Fin 3) := 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hq : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := norm_one_sub_four_padicComplex
  have hx : ‖(1 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
    simpa only [norm_one, one_mul] using hq
  have ht : max 1 ‖(1 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < expRadius 3 := by
    rw [norm_one, max_self, one_mul, norm_three_padicComplex]
    exact inv_lt_expRadius (p := 3) (by decide)
  refine ⟨hq, hx, ht,
    permExpGenIntegral_symm 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w
      odd_weights_three_five_seven σ₁ σ₂ 1 hx 3 ht,
    permQEulerSum_symm 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w
      odd_weights_three_five_seven σ₁ σ₂ 1 1 hx,
    permQEulerSum_symm 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w
      odd_weights_three_five_seven σ₁ σ₂ 2 1 hx,
    permPowerSumEulerSum_symm 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w
      odd_weights_three_five_seven σ₁ σ₂ 1 1 hx,
    permPowerSumEulerSum_symm 3 (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3) w
      odd_weights_three_five_seven σ₁ σ₂ 2 1 hx,
    permQEulerSum_eq_permPowerSumEulerSum (by decide) (4 : ℂ_[3]) hq (by decide : 1 ≤ 3)
      (fun i ↦ (odd_weights_three_five_seven i).pos) σ₁ 1 1 hx,
    ?_⟩
  have hdist : ‖permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 -
      permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1‖ ≤ (3 : ℝ)⁻¹ :=
    s3_joint_witness_permPowerSum_sub_le
  have h1_val := (s3_classical_witness_padicComplex_three σ₂).2.1
  have h1_norm : ‖permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1‖ = 1 := by
    rw [h1_val, norm_div,
      show ‖(349 : ℂ_[3])‖ = 1 from norm_natCast_padicComplex_three_eq_one (m := 349) (by decide),
      show ‖(4 : ℂ_[3])‖ = 1 from norm_natCast_padicComplex_three_eq_one (m := 4) (by decide),
      div_one]
  have hnorm_eq : ‖permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1‖ = 1 := by
    rw [show permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 =
        permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 +
          (permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1 -
            permPowerSumEulerSum (1 : ℂ_[3]) (by decide : 1 ≤ 3) w σ₂ 1 1) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [h1_norm]; exact (hdist.trans_lt (by norm_num)).ne.symm),
      max_eq_left (by rw [h1_norm]; exact hdist.trans (by norm_num))]
    exact h1_norm
  exact norm_ne_zero_iff.mp (by rw [hnorm_eq]; exact one_ne_zero)

end SThreeWitnesses

end Papers.arxiv_1504_05801
