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

public import PaperLib.NumberTheory.Padics.QEuler

/-!
# Foundations and Combinatorial Weights for $S_n$-Symmetry of $q$-Euler Polynomials

This module establishes the foundational Section 1 identities and Section 2 $S_n$-weight and
box combinatorics for the formalization of Dolgy, Kim, and Kim's
*Some identities of symmetry for $q$-Euler polynomials under the symmetric group of degree $n$
arising from fermionic $p$-adic $q$-integrals on $\mathbb{Z}_p$* (`arXiv:1504.05801v1`).

## Main declarations

* `Papers.arxiv_1504_05801.qEuler_umbral_of_norm_lt`,
  `Papers.arxiv_1504_05801.qEuler_umbral_of_unitBall`: Carlitz $q$-Euler umbral
  recurrence on $\lVert 1 - q \rVert < r_p$ (any prime $p$) and on $\lVert q - 1 \rVert < 1$
  ($p \ne 2$).
* `Papers.arxiv_1504_05801.inv_qInt_neg_pow_prime`,
  `Papers.arxiv_1504_05801.tendsto_fermionicQSum_qInt`: $[p^N]_{-q}^{-1}$
  rational identity and $[p^N]_{-q}^{-1}$-normalized limit representation of $I_{-q}(f)$.
* `Papers.arxiv_1504_05801.fermionicQIntegral_shift_natCast`,
  `Papers.arxiv_1504_05801.qEulerPoly_eq_sum_fermionicQIntegral`:
  repaired $n$-step fermionic shift relation and integral expansion of $\mathcal{E}_{n, q}(x)$.
* `Papers.arxiv_1504_05801.permInitIdx`, `Papers.arxiv_1504_05801.permLastIdx`,
  `Papers.arxiv_1504_05801.permSplitEquiv`, `Papers.arxiv_1504_05801.fullWeightProd`,
  `Papers.arxiv_1504_05801.prefixWeightProd`, `Papers.arxiv_1504_05801.fullHatProd`,
  `Papers.arxiv_1504_05801.prefixHatProd`, `Papers.arxiv_1504_05801.prefixWeightSum`,
  `Papers.arxiv_1504_05801.fullWeightSum`, `Papers.arxiv_1504_05801.fullBox`,
  `Papers.arxiv_1504_05801.prefixBox`, `Papers.arxiv_1504_05801.assembleIdx`,
  `Papers.arxiv_1504_05801.sum_piFinset_prod_eq_prod_sum`: $S_n$ permutation index
  splitting, weight products and hat products, box decompositions, and product-of-sums
  factorization.
* `Papers.arxiv_1504_05801.symmetricAltQPowerSum`,
  `Papers.arxiv_1504_05801.permSymmetricAltQPowerSum`,
  `Papers.arxiv_1504_05801.permSymmetricAltQPowerSum_eq`,
  `Papers.arxiv_1504_05801.symmetricAltQPowerSum_one_left`:
  characteristic-free alternating $q$-power sum $\hat{T}_{m, q}(w_1, \dots, w_{n-1} \mid l)$.
* `Papers.arxiv_1504_05801.permLinearArg`, `Papers.arxiv_1504_05801.fullLinearArg`,
  `Papers.arxiv_1504_05801.permShiftedArg`,
  `Papers.arxiv_1504_05801.permLinearArg_assemble`,
  `Papers.arxiv_1504_05801.prefixWeightProd_mul_permShiftedArg`,
  `Papers.arxiv_1504_05801.permLinearArg_eq_prefixWeightProd_mul`,
  `Papers.arxiv_1504_05801.norm_permLinearArg_le`,
  `Papers.arxiv_1504_05801.norm_permLinearArg_mul_one_sub_lt`,
  `Papers.arxiv_1504_05801.norm_permShiftedArg_mul_one_sub_pow_lt`:
  linear and shifted $p$-adic arguments and sharp convergence-disc bounds without coprimality
  hypotheses $p \nmid w_i$.

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`):
  - Equation (1.1): `Papers.arxiv_1504_05801.qEuler_umbral_of_norm_lt`,
    `Papers.arxiv_1504_05801.qEuler_umbral_of_unitBall` (with `Padic.qEuler_zero`).
  - Equation (1.3): `Papers.arxiv_1504_05801.inv_qInt_neg_pow_prime`,
    `Papers.arxiv_1504_05801.tendsto_fermionicQSum_qInt`.
  - Equation (1.4): `Papers.arxiv_1504_05801.fermionicQIntegral_shift_natCast` (repaired).
  - Equation (1.6): `Papers.arxiv_1504_05801.qEulerPoly_eq_sum_fermionicQIntegral` (repaired).
  - Equation (2.9): `Papers.arxiv_1504_05801.symmetricAltQPowerSum`,
    `Papers.arxiv_1504_05801.permSymmetricAltQPowerSum`,
    `Papers.arxiv_1504_05801.permSymmetricAltQPowerSum_eq`,
    `Papers.arxiv_1504_05801.symmetricAltQPowerSum_one_left`.
  - Section 2 linear/shifted arguments (Equations (2.1)–(2.8)): weight and box
    combinatorics together with `Papers.arxiv_1504_05801.permLinearArg`,
    `Papers.arxiv_1504_05801.fullLinearArg`, `Papers.arxiv_1504_05801.permShiftedArg`,
    and norm bounds.

## Formalization notes

- Equation (1.4) (`main.tex` line 122) omits the factor $q^l$ inside the right-hand sum over
  $0 \le l \le n - 1$; `Papers.arxiv_1504_05801.fermionicQIntegral_shift_natCast` formalizes
  the corrected identity with $(-1)^{n - 1 - l} q^l f(l)$.
- Equation (1.6) (`main.tex` line 136) writes $\mathrm{d}\mu_q(y)$ in place of the fermionic
  measure $\mathrm{d}\mu_{-q}(y)$ in the intermediate integral expansion of $\mathcal{E}_{n,q}(x)$;
  `Papers.arxiv_1504_05801.qEulerPoly_eq_sum_fermionicQIntegral` formalizes the corrected
  expansion using `PadicInt.fermionicQIntegral`.
-/

@[expose] public section

namespace Papers.arxiv_1504_05801

open Filter Topology Padic PadicInt QAnalogue

/-! ### 1. Section 1 equations: umbral recurrence, `[p^N]_{-q}` limit, shift, and expansion -/

section SectionOneUmbral

private lemma norm_two_eq_expRadius_or_one {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] : expRadius p ≤ ‖(2 : K)‖ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [show (2 : K) = ((2 : ℕ) : K) by norm_num,
      TauCeti.norm_natCast_eq_norm_padic (p := 2) 2, expRadius_two, Padic.norm_p]
    norm_num
  · rw [PadicInt.norm_two_eq_one_of_ne_two hp2]
    exact expRadius_lt_one.le

private lemma one_add_pow_ne_zero_of_norm_lt {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) (m : ℕ) : 1 + q ^ m ≠ 0 := by
  have hq1 : ‖q - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact hq.trans expRadius_lt_one
  have hqm : ‖1 - q ^ m‖ < ‖(2 : K)‖ := by
    rw [norm_sub_rev]
    simpa only [zpow_natCast] using
      ((PadicInt.norm_zpow_sub_one_le hq1 (m : ℤ)).trans_lt
        (by simpa only [norm_sub_rev] using hq)).trans_le
          (norm_two_eq_expRadius_or_one (p := p) (K := K))
  have hnorm : ‖1 + q ^ m‖ = ‖(2 : K)‖ := by
    rw [show 1 + q ^ m = (2 : K) + (-(1 - q ^ m)) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by simpa only [norm_neg] using hqm.ne'),
      max_eq_left (by simpa only [norm_neg] using hqm.le)]
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr (by norm_num))

/-- Carlitz $q$-Euler umbral recurrence (Equation (1.1)) on the exponential disc
`‖1 - q‖ < Padic.expRadius p` for any prime `p` (including `p = 2`). -/
theorem qEuler_umbral_of_norm_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q : K} (hq : ‖1 - q‖ < expRadius p) (n : ℕ) :
    q * (∑ i ∈ Finset.range (n + 1), (n.choose i : K) * q ^ i * qEuler q i) + qEuler q n =
      if n = 0 then QAnalogue.qInt q 2 else 0 :=
  qEuler_umbral (Or.inr (one_add_pow_ne_zero_of_norm_lt (p := p) hq (n + 1)))

/-- Carlitz $q$-Euler umbral recurrence (Equation (1.1)) on the open unit ball `‖q - 1‖ < 1`
for any odd prime `p ≠ 2`. -/
theorem qEuler_umbral_of_unitBall {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    q * (∑ i ∈ Finset.range (n + 1), (n.choose i : K) * q ^ i * qEuler q i) + qEuler q n =
      if n = 0 then QAnalogue.qInt q 2 else 0 :=
  qEuler_umbral (Or.inr (by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq ((n + 1 : ℕ) : ℤ)))

end SectionOneUmbral

section SectionOneFermionic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- Rational identity `[p ^ N]_{-q}⁻¹ = (1 + q) / (1 + q ^ (p ^ N))` (Equation (1.3)) for any
odd prime `p ≠ 2` and `‖q - 1‖ < 1`. -/
theorem inv_qInt_neg_pow_prime (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (N : ℕ) :
    (QAnalogue.qInt (-q) (p ^ N))⁻¹ = (1 + q) / (1 + q ^ (p ^ N)) := by
  have hodd : Odd (p ^ N) := (hp.out.odd_of_ne_two hp2).pow
  have hmul : (1 + q) * QAnalogue.qInt (-q) (p ^ N) = 1 + q ^ (p ^ N) := by
    have h := QAnalogue.one_sub_mul_qInt (-q) (p ^ N)
    rw [sub_neg_eq_add, hodd.neg_pow, sub_neg_eq_add] at h
    exact h
  have hden : 1 + q ^ (p ^ N) ≠ 0 := by
    simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hq ((p ^ N : ℕ) : ℤ)
  have hqint : QAnalogue.qInt (-q) (p ^ N) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hden hmul.symm
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by
    simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1), mul_comm]
  exact hmul

/-- Convergence of the `[p ^ N]_{-q}⁻¹`-normalized fermionic $q$-sums to
`PadicInt.fermionicQIntegral` (middle formula of Equation (1.3)). -/
theorem tendsto_fermionicQSum_qInt (hp2 : p ≠ 2) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦
        (QAnalogue.qInt (-q) (p ^ N))⁻¹ •
          ∑ x ∈ Finset.range (p ^ N), (-q) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 (fermionicQIntegral p hp2 q hq f)) := by
  refine (tendsto_fermionicQSum hp2 hq f).congr fun N ↦ ?_
  rw [fermionicQSum_def, inv_qInt_neg_pow_prime hp2 hq N]

/-- Repaired $n$-step fermionic $q$-shift relation (Equation (1.4)) for `1 ≤ n`:
`q ^ n • I_{-q}(f(· + n)) + (-1) ^ (n - 1) • I_{-q}(f) =
[2]_q • ∑ l < n, (-1) ^ (n - 1 - l) • q ^ l • f l`. -/
theorem fermionicQIntegral_shift_natCast (hp2 : p ≠ 2) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {n : ℕ} (hn : 1 ≤ n) :
    q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
        (-1 : K) ^ (n - 1) • fermionicQIntegral p hp2 q hq f =
      QAnalogue.qInt q 2 •
        ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : ℤ_[p]) := by
  have hsh := congrArg ((-1 : K) ^ n • ·) (fermionicQIntegral_add_natCast hp2 hq f n)
  have h1q : 1 + q = QAnalogue.qInt q 2 := by
    rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  rw [smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, smul_smul, mul_comm ((-1 : K) ^ n),
    ← smul_smul, Finset.smul_sum, h1q] at hsh
  have hrhs : ∑ l ∈ Finset.range n, (-1 : K) ^ n • (-q) ^ l • f (l : ℤ_[p]) =
      -(∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : ℤ_[p])) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n - 1 := by
      have := Finset.mem_range.mp hl
      omega
    rw [smul_smul, smul_smul, neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add,
      show n + l = (n - 1 - l) + (2 * l + 1) by omega, pow_add, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul, mul_neg_one, ← neg_smul, neg_mul]
  have hlhs : (-1 : K) ^ n = -((-1 : K) ^ (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_neg_one]
  rw [hrhs, hlhs, neg_smul, smul_neg] at hsh
  exact eq_of_sub_eq_zero (by
    have h0 := sub_eq_zero.mpr hsh
    rw [sub_neg_eq_add] at h0
    calc
      q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
          (-1 : K) ^ (n - 1) • fermionicQIntegral p hp2 q hq f -
          QAnalogue.qInt q 2 •
            ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : ℤ_[p])
        = q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
            -(QAnalogue.qInt q 2 •
              ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : ℤ_[p])) +
            (-1 : K) ^ (n - 1) • fermionicQIntegral p hp2 q hq f := by abel
      _ = 0 := h0)

end SectionOneFermionic

/-- Repaired fermionic $q$-integral expansion (Equation (1.6)) of Carlitz $q$-Euler polynomials:
$\mathcal{E}_{n,q}(x) = \sum_{l=0}^n \binom{n}{l} q^{lx}
\left(\int_{\mathbb{Z}_p} [y]_q^l\,\mathrm{d}\mu_{-q}(y)\right) [x]_q^{n-l}$. -/
theorem qEulerPoly_eq_sum_fermionicQIntegral {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q : K}
    (hq : ‖1 - q‖ < expRadius p) {x : K} (hx : ‖x‖ * ‖1 - q‖ < expRadius p) (n : ℕ) :
    qEulerPoly q n x = ∑ l ∈ Finset.range (n + 1),
      (n.choose l : K) * qPow q ((l : K) * x) *
        PadicInt.fermionicQIntegral p hp2 q (by rw [norm_sub_rev]; exact hq.trans expRadius_lt_one)
          ⟨fun y : ℤ_[p] ↦ qBracket q (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ l,
            (by
              simp_rw [qBracket_eq_padicQBracket hq]
              exact (PadicInt.padicQBracket p q
                (by rw [norm_sub_rev]; exact hq.trans expRadius_lt_one)).continuous.pow l)⟩ *
        qBracket q x ^ (n - l) := by
  rw [qEulerPoly_eq_sum_qPow_mul hq hx n]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [PadicInt.fermionicQIntegral_qBracket_pow hp2 hq l]

/-! ### 2. Symmetric-group weight, hat-product, and box combinatorics -/

section PermSplit

/-- Image of prefix coordinate `j : Fin (n - 1)` under `σ : Equiv.Perm (Fin n)`. -/
def permInitIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) : Fin n :=
  σ ⟨j.1, by omega⟩

/-- Definitional unfolding of `permInitIdx`. -/
theorem permInitIdx_def {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    permInitIdx hn σ j = σ ⟨j.1, by omega⟩ := rfl

/-- Image of the distinguished last coordinate `n - 1` under `σ : Equiv.Perm (Fin n)`. -/
def permLastIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : Fin n :=
  σ ⟨n - 1, by omega⟩

/-- Definitional unfolding of `permLastIdx`. -/
theorem permLastIdx_def {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permLastIdx hn σ = σ ⟨n - 1, by omega⟩ := rfl

/-- Splitting equivalence `Fin (n - 1) ⊕ Unit ≃ Fin n` matching `(permInitIdx, permLastIdx)`. -/
def permSplitEquiv {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin (n - 1) ⊕ Unit ≃ Fin n where
  toFun
    | Sum.inl j => permInitIdx hn σ j
    | Sum.inr _ => permLastIdx hn σ
  invFun i :=
    if h : (σ.symm i).1 < n - 1 then Sum.inl ⟨(σ.symm i).1, h⟩ else Sum.inr ()
  left_inv s := by
    cases s with
    | inl j =>
      simp only [permInitIdx_def, Equiv.symm_apply_apply, Fin.is_lt, ↓reduceDIte, Fin.eta]
    | inr u =>
      simp only [permLastIdx_def, Equiv.symm_apply_apply, lt_self_iff_false, ↓reduceDIte]
  right_inv i := by
    by_cases h : (σ.symm i).1 < n - 1
    · simp only [h, ↓reduceDIte, permInitIdx_def, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, permLastIdx_def]
      have hlast : (⟨n - 1, by omega⟩ : Fin n) = σ.symm i := by
        apply Fin.ext
        dsimp only
        have hlt : (σ.symm i).1 < n := (σ.symm i).2
        omega
      rw [hlast, Equiv.apply_symm_apply]

@[simp]
theorem permSplitEquiv_inl {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    permSplitEquiv hn σ (Sum.inl j) = permInitIdx hn σ j := rfl

@[simp]
theorem permSplitEquiv_inr {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (u : Unit) :
    permSplitEquiv hn σ (Sum.inr u) = permLastIdx hn σ := rfl

@[simp]
theorem permSplitEquiv_symm_permInitIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    (permSplitEquiv hn σ).symm (permInitIdx hn σ j) = Sum.inl j := by
  rw [← permSplitEquiv_inl hn σ j, Equiv.symm_apply_apply]

@[simp]
theorem permSplitEquiv_symm_permLastIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permSplitEquiv hn σ).symm (permLastIdx hn σ) = Sum.inr () := by
  rw [← permSplitEquiv_inr hn σ (), Equiv.symm_apply_apply]

/-- Every prefix image `permInitIdx hn σ j` is distinct from `permLastIdx hn σ`. -/
theorem permInitIdx_ne_permLastIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) : permInitIdx hn σ j ≠ permLastIdx hn σ := by
  rw [← permSplitEquiv_inl hn σ j, ← permSplitEquiv_inr hn σ ()]
  exact (permSplitEquiv hn σ).injective.ne Sum.inl_ne_inr

/-- The prefix map `permInitIdx hn σ : Fin (n - 1) → Fin n` is injective. -/
theorem permInitIdx_injective {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permInitIdx hn σ) := by
  have hcomp : permInitIdx hn σ = permSplitEquiv hn σ ∘ Sum.inl := rfl
  rw [hcomp]
  exact (permSplitEquiv hn σ).injective.comp Sum.inl_injective

end PermSplit

section WeightsAndHats

/-- Full product of weights `∏ i : Fin n, w i`. -/
def fullWeightProd {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, w i

/-- Definitional unfolding of `fullWeightProd`. -/
theorem fullWeightProd_def {n : ℕ} (w : Fin n → ℕ) :
    fullWeightProd w = ∏ i : Fin n, w i := rfl

/-- Prefix product of weights `∏ j : Fin (n - 1), w (permInitIdx hn σ j)`. -/
def prefixWeightProd {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ j : Fin (n - 1), w (permInitIdx hn σ j)

/-- Definitional unfolding of `prefixWeightProd`. -/
theorem prefixWeightProd_def {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    prefixWeightProd hn w σ = ∏ j : Fin (n - 1), w (permInitIdx hn σ j) := rfl

/-- Full leave-one-out weight product `∏ i ∈ Finset.univ.erase j, w i`. -/
def fullHatProd {n : ℕ} (w : Fin n → ℕ) (j : Fin n) : ℕ :=
  ∏ i ∈ Finset.univ.erase j, w i

/-- Definitional unfolding of `fullHatProd`. -/
theorem fullHatProd_def {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    fullHatProd w j = ∏ i ∈ Finset.univ.erase j, w i := rfl

/-- Prefix leave-one-out weight product
`∏ i ∈ Finset.univ.erase j, w (permInitIdx hn σ i)`. -/
def prefixHatProd {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) : ℕ :=
  ∏ i ∈ Finset.univ.erase j, w (permInitIdx hn σ i)

/-- Definitional unfolding of `prefixHatProd`. -/
theorem prefixHatProd_def {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    prefixHatProd hn w σ j = ∏ i ∈ Finset.univ.erase j, w (permInitIdx hn σ i) := rfl

/-- Weighted prefix coordinate sum `∑ j : Fin (n - 1), prefixHatProd hn w σ j * k j`. -/
def prefixWeightSum {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) : ℕ :=
  ∑ j : Fin (n - 1), prefixHatProd hn w σ j * k j

/-- Definitional unfolding of `prefixWeightSum`. -/
theorem prefixWeightSum_def {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) :
    prefixWeightSum hn w σ k = ∑ j : Fin (n - 1), prefixHatProd hn w σ j * k j := rfl

/-- Weighted full coordinate sum `∑ i : Fin n, fullHatProd w i * k i`. -/
def fullWeightSum {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, fullHatProd w i * k i

/-- Definitional unfolding of `fullWeightSum`. -/
theorem fullWeightSum_def {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) :
    fullWeightSum w k = ∑ i : Fin n, fullHatProd w i * k i := rfl

/-- Splitting `fullWeightProd` into `prefixWeightProd * w (permLastIdx hn σ)`. -/
theorem prefixWeightProd_mul_last {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    prefixWeightProd hn w σ * w (permLastIdx hn σ) = fullWeightProd w := by
  rw [fullWeightProd_def, prefixWeightProd_def,
    ← Equiv.prod_comp (permSplitEquiv hn σ) w, Fintype.prod_sum_type,
    Fintype.prod_unique (ι := Unit)]
  simp only [permSplitEquiv_inl, permSplitEquiv_inr]

/-- Absorbing the last weight `w (permLastIdx hn σ)` into `prefixHatProd` yields `fullHatProd`. -/
theorem mul_prefixHatProd_eq_fullHatProd {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    w (permLastIdx hn σ) * prefixHatProd hn w σ j = fullHatProd w (permInitIdx hn σ j) := by
  classical
  rw [prefixHatProd_def, fullHatProd_def]
  have hmem : permLastIdx hn σ ∈ Finset.univ.erase (permInitIdx hn σ j) :=
    Finset.mem_erase.mpr ⟨(permInitIdx_ne_permLastIdx hn σ j).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ w hmem]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ permInitIdx hn σ i)
    (fun i hi ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      exact ⟨(permInitIdx_ne_permLastIdx hn σ i), (permInitIdx_injective hn σ).ne hi⟩)
    (fun _ _ _ _ h ↦ permInitIdx_injective hn σ h)
    (fun b hb ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      obtain ⟨s, rfl⟩ := (permSplitEquiv hn σ).surjective b
      rcases s with i | u
      · refine ⟨i, Finset.mem_erase.mpr ⟨fun hij ↦ hb.2 (by simp [hij]), Finset.mem_univ i⟩, rfl⟩
      · exact absurd rfl hb.1)
    (fun _ _ ↦ rfl)

/-- `prefixWeightProd hn w σ` equals `fullHatProd w (permLastIdx hn σ)`. -/
theorem prefixWeightProd_eq_fullHatProd_last {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    prefixWeightProd hn w σ = fullHatProd w (permLastIdx hn σ) := by
  classical
  rw [prefixWeightProd_def, fullHatProd_def]
  refine Finset.prod_bij (fun j _ ↦ permInitIdx hn σ j)
    (fun j _ ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact permInitIdx_ne_permLastIdx hn σ j)
    (fun _ _ _ _ h ↦ permInitIdx_injective hn σ h)
    (fun b hb ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      obtain ⟨s, rfl⟩ := (permSplitEquiv hn σ).surjective b
      rcases s with j | u
      · exact ⟨j, Finset.mem_univ j, rfl⟩
      · exact absurd rfl hb)
    (fun _ _ ↦ rfl)

/-- Recovering `prefixWeightProd` from `w (permInitIdx hn σ j) * prefixHatProd hn w σ j`. -/
theorem mul_prefixHatProd_eq_prefixWeightProd {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    w (permInitIdx hn σ j) * prefixHatProd hn w σ j = prefixWeightProd hn w σ := by
  classical
  rw [prefixHatProd_def, prefixWeightProd_def]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ w (permInitIdx hn σ i)) (Finset.mem_univ j)

/-- If every `w i` is odd, then `fullWeightProd w` is odd. -/
theorem odd_fullWeightProd {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, Odd (w i)) :
    Odd (fullWeightProd w) := by
  classical
  rw [fullWeightProd_def]
  exact Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun i _ ↦ hw i

/-- If every `w i` is odd, then `prefixWeightProd hn w σ` is odd. -/
theorem odd_prefixWeightProd {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, Odd (w i))
    (σ : Equiv.Perm (Fin n)) : Odd (prefixWeightProd hn w σ) := by
  classical
  rw [prefixWeightProd_def]
  exact Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one
    fun j _ ↦ hw (permInitIdx hn σ j)

/-- If every `w i` is positive, then `fullWeightProd w` is positive. -/
theorem pos_fullWeightProd {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) :
    0 < fullWeightProd w := by
  rw [fullWeightProd_def]
  exact Finset.prod_pos fun i _ ↦ hw i

/-- If every `w i` is positive, then `prefixWeightProd hn w σ` is positive. -/
theorem pos_prefixWeightProd {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin n)) : 0 < prefixWeightProd hn w σ := by
  rw [prefixWeightProd_def]
  exact Finset.prod_pos fun j _ ↦ hw (permInitIdx hn σ j)

end WeightsAndHats

section BoxesAndAssemble

/-- Full Cartesian summation box `∏ i : Fin n, {0, ..., w i - 1}`. -/
def fullBox {n : ℕ} (w : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i : Fin n ↦ Finset.range (w i))

/-- Definitional unfolding of `fullBox`. -/
theorem fullBox_def {n : ℕ} (w : Fin n → ℕ) :
    fullBox w = Fintype.piFinset (fun i : Fin n ↦ Finset.range (w i)) := rfl

/-- Prefix Cartesian summation box `∏ j : Fin (n - 1), {0, ..., w (permInitIdx hn σ j) - 1}`. -/
def prefixBox {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1) → ℕ) :=
  Fintype.piFinset (fun j : Fin (n - 1) ↦ Finset.range (w (permInitIdx hn σ j)))

/-- Definitional unfolding of `prefixBox`. -/
theorem prefixBox_def {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    prefixBox hn w σ =
      Fintype.piFinset (fun j : Fin (n - 1) ↦ Finset.range (w (permInitIdx hn σ j))) := rfl

/-- Reassemble a prefix tuple `k : Fin (n - 1) → ℕ` and a last coordinate `m : ℕ` into
`Fin n → ℕ` along `σ`. -/
def assembleIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (m : ℕ) :
    Fin n → ℕ :=
  fun i ↦ Sum.elim k (fun _ ↦ m) ((permSplitEquiv hn σ).symm i)

/-- Definitional unfolding of `assembleIdx`. -/
theorem assembleIdx_def {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ)
    (m : ℕ) :
    assembleIdx hn σ k m = fun i ↦ Sum.elim k (fun _ ↦ m) ((permSplitEquiv hn σ).symm i) := rfl

@[simp]
theorem assembleIdx_permInitIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) (m : ℕ) (j : Fin (n - 1)) :
    assembleIdx hn σ k m (permInitIdx hn σ j) = k j := by
  simp [assembleIdx_def]

@[simp]
theorem assembleIdx_permLastIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) (m : ℕ) :
    assembleIdx hn σ k m (permLastIdx hn σ) = m := by
  simp [assembleIdx_def]

/-- Bijection between nested sums over `prefixBox hn w σ` and `Finset.range (w (permLastIdx hn σ))`
and the single sum over `fullBox w`. -/
theorem sum_prefixBox_sum_range_eq_sum_fullBox {A : Type*} [AddCommMonoid A] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℕ) → A) :
    ∑ k ∈ prefixBox hn w σ, ∑ m ∈ Finset.range (w (permLastIdx hn σ)),
        F (assembleIdx hn σ k m) =
      ∑ k ∈ fullBox w, F k := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p ↦ assembleIdx hn σ p.1 p.2)
    (fun k ↦ (fun j ↦ k (permInitIdx hn σ j), k (permLastIdx hn σ))) ?_ ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_product, prefixBox_def, Fintype.mem_piFinset, Finset.mem_range] at hp
    rw [fullBox_def, Fintype.mem_piFinset]
    intro i
    obtain ⟨s, rfl⟩ := (permSplitEquiv hn σ).surjective i
    rcases s with j | u
    · simpa only [permSplitEquiv_inl, assembleIdx_permInitIdx, Finset.mem_range] using hp.1 j
    · simpa only [permSplitEquiv_inr, assembleIdx_permLastIdx, Finset.mem_range] using hp.2
  · intro k hk
    rw [fullBox_def, Fintype.mem_piFinset] at hk
    simp only [Finset.mem_product, prefixBox_def, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun j ↦ Finset.mem_range.mp (hk (permInitIdx hn σ j)),
      Finset.mem_range.mp (hk (permLastIdx hn σ))⟩
  · intro p _
    ext j
    · simp
    · simp
  · intro k _
    ext i
    obtain ⟨s, rfl⟩ := (permSplitEquiv hn σ).surjective i
    rcases s with j | u <;> simp

/-- Combining `w (permLastIdx hn σ) * prefixWeightSum hn w σ k` and `prefixWeightProd hn w σ * m`
yields `fullWeightSum w (assembleIdx hn σ k m)`. -/
theorem mul_prefixWeightSum_add_mul_eq_fullWeightSum {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (m : ℕ) :
    w (permLastIdx hn σ) * prefixWeightSum hn w σ k + prefixWeightProd hn w σ * m =
      fullWeightSum w (assembleIdx hn σ k m) := by
  rw [fullWeightSum_def, ← Equiv.sum_comp (permSplitEquiv hn σ)
    (fun i ↦ fullHatProd w i * assembleIdx hn σ k m i), Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), prefixWeightSum_def, Finset.mul_sum,
    prefixWeightProd_eq_fullHatProd_last]
  simp only [permSplitEquiv_inl, permSplitEquiv_inr, assembleIdx_permInitIdx,
    assembleIdx_permLastIdx]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_prefixHatProd_eq_fullHatProd]

/-- Coordinate sum of `assembleIdx hn σ k m` equals `(∑ j, k j) + m`. -/
theorem sum_assembleIdx {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ)
    (m : ℕ) :
    ∑ i : Fin n, assembleIdx hn σ k m i = (∑ j : Fin (n - 1), k j) + m := by
  rw [← Equiv.sum_comp (permSplitEquiv hn σ) (assembleIdx hn σ k m), Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [permSplitEquiv_inl, permSplitEquiv_inr, assembleIdx_permInitIdx,
    assembleIdx_permLastIdx]

/-- Factorizing a sum over `Fintype.piFinset` of a product `∏ s, f s (k s)` into the product of
coordinate sums `∏ s, ∑ j ∈ t s, f s j`. -/
theorem sum_piFinset_prod_eq_prod_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {R : Type*} [CommSemiring R] (t : ∀ s : ι, Finset (α s)) (f : ∀ s : ι, α s → R) :
    ∑ k ∈ Fintype.piFinset t, ∏ s : ι, f s (k s) = ∏ s : ι, ∑ j ∈ t s, f s j :=
  (Finset.prod_univ_sum t f).symm

end BoxesAndAssemble

section SymmetricAltQPowerSum

/-- Characteristic-free alternating $q$-power sum `\hat{T}_{m, q}(v_0, \dots, v_{r-1} \mid l)`
(Equation (2.9)) over any commutative ring `A`. -/
def symmetricAltQPowerSum {A : Type*} [CommRing A] {r : ℕ} (q : A) (v : Fin r → ℕ)
    (m l : ℕ) : A :=
  ∑ k ∈ Fintype.piFinset (fun j : Fin r ↦ Finset.range (v j)),
    q ^ ((l + 1) * ∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, v i) * k j) *
      qInt q (∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, v i) * k j) ^ (m - l) *
      (-1 : A) ^ (∑ j : Fin r, k j)

/-- Definitional unfolding of `symmetricAltQPowerSum`. -/
theorem symmetricAltQPowerSum_def {A : Type*} [CommRing A] {r : ℕ} (q : A) (v : Fin r → ℕ)
    (m l : ℕ) :
    symmetricAltQPowerSum q v m l =
      ∑ k ∈ Fintype.piFinset (fun j : Fin r ↦ Finset.range (v j)),
        q ^ ((l + 1) * ∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, v i) * k j) *
          qInt q (∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, v i) * k j) ^ (m - l) *
          (-1 : A) ^ (∑ j : Fin r, k j) := rfl

/-- Permuted `\hat{T}_{m, q^{w_{\sigma(n)}}}(w_{\sigma(1)}, \dots, w_{\sigma(n-1)} \mid l)`
associated to `σ : Equiv.Perm (Fin n)` (`1 ≤ n`). -/
def permSymmetricAltQPowerSum {A : Type*} [CommRing A] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (q : A) (m l : ℕ) : A :=
  symmetricAltQPowerSum (q ^ w (permLastIdx hn σ))
    (fun j : Fin (n - 1) ↦ w (permInitIdx hn σ j)) m l

/-- Definitional unfolding of `permSymmetricAltQPowerSum`. -/
theorem permSymmetricAltQPowerSum_def {A : Type*} [CommRing A] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (q : A) (m l : ℕ) :
    permSymmetricAltQPowerSum hn w σ q m l =
      symmetricAltQPowerSum (q ^ w (permLastIdx hn σ))
        (fun j : Fin (n - 1) ↦ w (permInitIdx hn σ j)) m l := rfl

/-- Expanded formula for `permSymmetricAltQPowerSum` over `prefixBox hn w σ` in terms of
`prefixWeightSum hn w σ k`. -/
theorem permSymmetricAltQPowerSum_eq {A : Type*} [CommRing A] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (q : A) (m l : ℕ) :
    permSymmetricAltQPowerSum hn w σ q m l =
      ∑ k ∈ prefixBox hn w σ,
        q ^ ((l + 1) * w (permLastIdx hn σ) * prefixWeightSum hn w σ k) *
          qInt (q ^ w (permLastIdx hn σ)) (prefixWeightSum hn w σ k) ^ (m - l) *
          (-1 : A) ^ (∑ j : Fin (n - 1), k j) := by
  rw [permSymmetricAltQPowerSum_def, symmetricAltQPowerSum_def, prefixBox_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ∑ j : Fin (n - 1),
      (∏ i ∈ Finset.univ.erase j, w (permInitIdx hn σ i)) * k j = prefixWeightSum hn w σ k := by
    rw [prefixWeightSum_def]
    rfl
  rw [hsum, ← pow_mul, show w (permLastIdx hn σ) * ((l + 1) * prefixWeightSum hn w σ k) =
    (l + 1) * w (permLastIdx hn σ) * prefixWeightSum hn w σ k by ring]

/-- Classical $q = 1$ specialization of `symmetricAltQPowerSum`. -/
@[simp]
theorem symmetricAltQPowerSum_one_left {A : Type*} [CommRing A] {r : ℕ} (v : Fin r → ℕ)
    (m l : ℕ) :
    symmetricAltQPowerSum (1 : A) v m l =
      ∑ k ∈ Fintype.piFinset (fun j : Fin r ↦ Finset.range (v j)),
        ((∑ j : Fin r, (∏ i ∈ Finset.univ.erase j, v i) * k j : ℕ) : A) ^ (m - l) *
          (-1 : A) ^ (∑ j : Fin r, k j) := by
  rw [symmetricAltQPowerSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, one_mul, qInt_one_left]

end SymmetricAltQPowerSum

/-! ### 3. Linear and shifted $p$-adic arguments and convergence-disc bounds -/

section LinearArgs

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]

/-- Permuted linear argument
$\left(\prod_{j=1}^{n-1} w_{\sigma(j)}\right) y + \left(\prod_{j=1}^n w_j\right) x +
w_{\sigma(n)} \sum_{j=1}^{n-1} \left(\prod_{i \ne j}^{n-1} w_{\sigma(i)}\right) k_j$
for $y \in \mathbb{Z}_p$ and $x \in K$. -/
noncomputable def permLinearArg {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) (x : K) (y : ℤ_[p]) : K :=
  (prefixWeightProd hn w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
    (fullWeightProd w : K) * x +
    ((w (permLastIdx hn σ) * prefixWeightSum hn w σ k : ℕ) : K)

/-- Definitional unfolding of `permLinearArg`. -/
theorem permLinearArg_def {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) (x : K) (y : ℤ_[p]) :
    permLinearArg hn w σ k x y =
      (prefixWeightProd hn w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
        (fullWeightProd w : K) * x +
        ((w (permLastIdx hn σ) * prefixWeightSum hn w σ k : ℕ) : K) := rfl

/-- Full symmetric linear argument
$\left(\prod_{j=1}^n w_j\right) y + \left(\prod_{j=1}^n w_j\right) x +
\sum_{i=1}^n \left(\prod_{l \ne i}^n w_l\right) k_i$
for $y \in \mathbb{Z}_p$ and $x \in K$. -/
noncomputable def fullLinearArg {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) (x : K)
    (y : ℤ_[p]) : K :=
  (fullWeightProd w : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
    (fullWeightProd w : K) * x +
    (fullWeightSum w k : K)

/-- Definitional unfolding of `fullLinearArg`. -/
theorem fullLinearArg_def {n : ℕ} (w : Fin n → ℕ) (k : Fin n → ℕ) (x : K) (y : ℤ_[p]) :
    fullLinearArg w k x y =
      (fullWeightProd w : K) * algebraMap ℚ_[p] K (y : ℚ_[p]) +
        (fullWeightProd w : K) * x +
        (fullWeightSum w k : K) := rfl

/-- Substitution $y \mapsto m + w_{\sigma(n)} y$ turns `permLinearArg` into `fullLinearArg` at
`assembleIdx hn σ k m`. -/
theorem permLinearArg_assemble {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) (m : ℕ) (x : K) (y : ℤ_[p]) :
    permLinearArg hn w σ k x ((m : ℤ_[p]) + (w (permLastIdx hn σ) : ℤ_[p]) * y) =
      fullLinearArg w (assembleIdx hn σ k m) x y := by
  rw [permLinearArg_def, fullLinearArg_def, PadicInt.coe_add, PadicInt.coe_natCast,
    PadicInt.coe_mul, PadicInt.coe_natCast, map_add, map_natCast, map_mul, map_natCast,
    ← prefixWeightProd_mul_last hn w σ,
    ← mul_prefixWeightSum_add_mul_eq_fullWeightSum hn w σ k m]
  push_cast
  ring

end LinearArgs

section ShiftedArg

/-- Shifted argument $w_{\sigma(n)} x + w_{\sigma(n)} \sum_{j=1}^{n-1} \frac{k_j}{w_{\sigma(j)}}$
appearing in $\mathcal{E}_{m, q^{w_{\sigma(1)}\cdots w_{\sigma(n-1)}}}(\cdot)$. -/
noncomputable def permShiftedArg {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K) : K :=
  (w (permLastIdx hn σ) : K) * x +
    (w (permLastIdx hn σ) : K) *
      ∑ j : Fin (n - 1), (k j : K) / (w (permInitIdx hn σ j) : K)

/-- Definitional unfolding of `permShiftedArg`. -/
theorem permShiftedArg_def {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K) :
    permShiftedArg hn w σ k x =
      (w (permLastIdx hn σ) : K) * x +
        (w (permLastIdx hn σ) : K) *
          ∑ j : Fin (n - 1), (k j : K) / (w (permInitIdx hn σ j) : K) := rfl

/-- Clearing the denominators of `permShiftedArg` by multiplying by `prefixWeightProd`:
no coprimality condition `p ∤ w i` is needed, only `(w i : K) ≠ 0`. -/
theorem prefixWeightProd_mul_permShiftedArg {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) (x : K)
    (hw : ∀ i, (w i : K) ≠ 0) :
    (prefixWeightProd hn w σ : K) * permShiftedArg hn w σ k x =
      (fullWeightProd w : K) * x +
        ((w (permLastIdx hn σ) * prefixWeightSum hn w σ k : ℕ) : K) := by
  rw [permShiftedArg_def, mul_add, ← mul_assoc,
    show (prefixWeightProd hn w σ : K) * (w (permLastIdx hn σ) : K) =
      (fullWeightProd w : K) by
      rw [← Nat.cast_mul, prefixWeightProd_mul_last hn w σ],
    mul_left_comm (prefixWeightProd hn w σ : K), prefixWeightSum_def,
    Nat.cast_mul, Nat.cast_sum]
  congr 1
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : (prefixWeightProd hn w σ : K) =
      (w (permInitIdx hn σ j) : K) * (prefixHatProd hn w σ j : K) := by
    rw [← Nat.cast_mul, mul_prefixHatProd_eq_prefixWeightProd hn w σ j]
  rw [hprod, Nat.cast_mul]
  field_simp [hw (permInitIdx hn σ j)]

end ShiftedArg

section LinearAndShiftedBounds

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*}

/-- Factorization of `permLinearArg` as `prefixWeightProd * (y + permShiftedArg)`. -/
theorem permLinearArg_eq_prefixWeightProd_mul [Field K] [Algebra ℚ_[p] K] {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ)
    (x : K) (y : ℤ_[p]) :
    permLinearArg hn w σ k x y =
      (prefixWeightProd hn w σ : K) *
        (algebraMap ℚ_[p] K (y : ℚ_[p]) + permShiftedArg hn w σ k x) := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hne : ∀ i, (w i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hw i).ne'
  rw [permLinearArg_def, mul_add, prefixWeightProd_mul_permShiftedArg hn w σ k x hne,
    add_assoc]

variable [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

/-- Ultrametric norm bound `‖permLinearArg hn w σ k x y‖ ≤ max 1 ‖x‖`. -/
theorem norm_permLinearArg_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (n - 1) → ℕ) (x : K) (y : ℤ_[p]) :
    ‖permLinearArg hn w σ k x y‖ ≤ max 1 ‖x‖ := by
  rw [permLinearArg_def]
  have hy : ‖(prefixWeightProd hn w σ : K) * algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤
      max 1 ‖x‖ := by
    rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
    exact ((mul_le_of_le_one_right (norm_nonneg _)
      (PadicInt.norm_le_one y)).trans (IsUltrametricDist.norm_natCast_le_one K _)).trans
      (le_max_left 1 ‖x‖)
  have hx : ‖(fullWeightProd w : K) * x‖ ≤ max 1 ‖x‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg x)
      (IsUltrametricDist.norm_natCast_le_one K _)).trans (le_max_right 1 ‖x‖)
  have hk : ‖((w (permLastIdx hn σ) *
      prefixWeightSum hn w σ k : ℕ) : K)‖ ≤ max 1 ‖x‖ :=
    (IsUltrametricDist.norm_natCast_le_one K _).trans (le_max_left 1 ‖x‖)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hx)) hk)

/-- Convergence-disc bound `‖permLinearArg hn w σ k x y‖ * ‖1 - q‖ < Padic.expRadius p`
whenever `‖1 - q‖ < Padic.expRadius p` and `‖x‖ * ‖1 - q‖ < Padic.expRadius p`. -/
theorem norm_permLinearArg_mul_one_sub_lt {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {x : K} (hx : ‖x‖ * ‖1 - q‖ < Padic.expRadius p) (y : ℤ_[p]) :
    ‖permLinearArg hn w σ k x y‖ * ‖1 - q‖ < Padic.expRadius p := by
  calc
    ‖permLinearArg hn w σ k x y‖ * ‖1 - q‖
      ≤ max 1 ‖x‖ * ‖1 - q‖ :=
        mul_le_mul_of_nonneg_right (norm_permLinearArg_le hn w σ k x y) (norm_nonneg _)
    _ = max ‖1 - q‖ (‖x‖ * ‖1 - q‖) := by
        rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    _ < Padic.expRadius p := max_lt hq hx

end LinearAndShiftedBounds

/-- Sharp convergence-disc bound for `permShiftedArg` with shifted base
`q ^ prefixWeightProd hn w σ`:
`‖permShiftedArg hn w σ k x‖ * ‖1 - q ^ prefixWeightProd hn w σ‖ < Padic.expRadius p`
without any coprimality assumption `p ∤ w i`. -/
theorem norm_permShiftedArg_mul_one_sub_pow_lt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1) → ℕ) {q : K}
    (hq : ‖1 - q‖ < expRadius p) {x : K} (hx : ‖x‖ * ‖1 - q‖ < expRadius p) :
    ‖permShiftedArg hn w σ k x‖ * ‖1 - q ^ prefixWeightProd hn w σ‖ < expRadius p := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hne : ∀ i, (w i : K) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hw i).ne'
  rw [norm_one_sub_pow_eq hq (prefixWeightProd hn w σ), ← mul_assoc, ← norm_mul,
    mul_comm (permShiftedArg hn w σ k x), prefixWeightProd_mul_permShiftedArg hn w σ k x hne]
  have hnorm : ‖(fullWeightProd w : K) * x +
      ((w (permLastIdx hn σ) * prefixWeightSum hn w σ k : ℕ) : K)‖ ≤
      max ‖x‖ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg x)
        (IsUltrametricDist.norm_natCast_le_one K _)).trans (le_max_left ‖x‖ 1)
    · exact (IsUltrametricDist.norm_natCast_le_one K _).trans (le_max_right ‖x‖ 1)
  calc
    ‖(fullWeightProd w : K) * x +
        ((w (permLastIdx hn σ) * prefixWeightSum hn w σ k : ℕ) : K)‖ *
        ‖1 - q‖
      ≤ max ‖x‖ 1 * ‖1 - q‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = max (‖x‖ * ‖1 - q‖) ‖1 - q‖ := by
        rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    _ < expRadius p := max_lt hx hq

end Papers.arxiv_1504_05801
