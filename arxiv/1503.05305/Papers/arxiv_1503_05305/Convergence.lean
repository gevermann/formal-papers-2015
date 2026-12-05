module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerico B. Bacani, Julius Fergy T. Rabago,
   "On Generalized Fibonacci Numbers", arXiv:1503.05305 (v1), https://arxiv.org/abs/1503.05305v1,
   DOI: https://doi.org/10.12988/ams.2015.5163. Original paper copyright (c) 2015 Jerico B. Bacani
   and Julius Fergy T. Rabago, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1503_05305.HigherOrderRecurrence

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Characteristic Root Location, Exponential Asymptotics, and Ratio Convergence

This module formalizes under standard Lean axioms the characteristic-polynomial root bounds,
dominant-root exponential asymptotics, and ratio-convergence theorems for `k`-generalized
Fibonacci, Fibonacci-like, Horadam, and Horadam-like sequences from Section 2 (subsection
*Convergence properties*) of Jerico B. Bacani and Julius Fergy T. Rabago,
*"On Generalized Fibonacci Numbers"* (`arXiv:1503.05305v1`).

We define the `k`-Horadam characteristic polynomial `kHoradamCharPoly` and its unit-weight
specialization `kFibCharPoly`, establish the `(X - 1)` telescoping identity, and prove the root
enclosure of Wu and Zhang under the antitone positive weight condition `IsAntitonePosWeights`:
`kHoradamCharPoly k q` has a unique positive real root `kHoradamConst k q ∈ (q 1, q 1 + 1)`, while
factoring out `X - C (kHoradamConst k q)` produces a degree-`(k - 1)` quotient polynomial
`kHoradamQuotientPoly k q` with strictly increasing positive coefficients whose `k - 1` complex
roots lie strictly inside the open unit disk via the Eneström–Kakeya upper ratio bound. From this
factorization we derive `u n = c * (kHoradamConst k q) ^ n + O(d ^ (-n))` (`c > 0`, `d > 1`),
deduce consecutive-term ratio convergence for `kHoradam`, `kHoradamLike`, `kGenFib`, and
`kGenFibLike`, and prove that `kFibConst k ∈ (1, 2)` satisfies
`kFibConst k + (kFibConst k) ^ (-k) = 2` and converges to `2` as `k → ∞`.

## Main declarations

* `Papers.arxiv_1503_05305.kHoradamCharPoly`, `Papers.arxiv_1503_05305.kFibCharPoly`,
  `Papers.arxiv_1503_05305.X_sub_one_mul_kHoradamCharPoly`,
  `Papers.arxiv_1503_05305.X_sub_one_mul_kFibCharPoly`,
  `Papers.arxiv_1503_05305.IsAntitonePosWeights`: characteristic polynomials of `k`-Horadam and
  `k`-Fibonacci recurrences, `(X - 1)` telescoping identities, and antitone positive weight
  predicate `q_1 ≥ q_2 ≥ ... ≥ q_k ≥ 1`.
* `Papers.arxiv_1503_05305.existsUnique_pos_isRoot_kHoradamCharPoly`,
  `Papers.arxiv_1503_05305.kHoradamConst`, `Papers.arxiv_1503_05305.kFibConst`,
  `Papers.arxiv_1503_05305.lt_kHoradamConst`, `Papers.arxiv_1503_05305.kHoradamConst_lt`,
  `Papers.arxiv_1503_05305.kFibConst_pow_mul_two_sub_eq_one`,
  `Papers.arxiv_1503_05305.kFibConst_add_zpow_neg_eq_two`: unique positive real zero
  `kHoradamConst k q ∈ (q 1, q 1 + 1)` and `k`-nacci constant equations.
* `Papers.arxiv_1503_05305.kHoradamQuotientPoly`,
  `Papers.arxiv_1503_05305.X_sub_C_kHoradamConst_mul_kHoradamQuotientPoly`,
  `Papers.arxiv_1503_05305.norm_lt_one_of_aeval_kHoradamQuotientPoly`,
  `Papers.arxiv_1503_05305.isUniqueSimpleDominantRoot_kHoradamCharPoly`,
  `Papers.arxiv_1503_05305.norm_lt_one_of_isRoot_kHoradamCharPoly`,
  `Papers.arxiv_1503_05305.card_roots_lt_one_kHoradamCharPoly`: explicit quotient polynomial,
  Eneström–Kakeya unit-disk bound, simplicity of `kHoradamConst k q`, and open-unit-disk root count.
* `Papers.arxiv_1503_05305.lemma_2_8_gt_counterexample`,
  `Papers.arxiv_1503_05305.exists_pos_exp_bound_of_kHoradam_rec`,
  `Papers.arxiv_1503_05305.exists_pos_asymptotic_of_kHoradam_rec`: counterexample to the literal
  `n > k` index range and sharp `n ≥ k` exponential asymptotic expansion.
* `Papers.arxiv_1503_05305.exists_pos_asymptotic_kHoradam`,
  `Papers.arxiv_1503_05305.tendsto_kHoradam_ratio`,
  `Papers.arxiv_1503_05305.IsKHoradamLike.tendsto_ratio`,
  `Papers.arxiv_1503_05305.tendsto_kHoradamLike_ratio`,
  `Papers.arxiv_1503_05305.tendsto_kGenFib_ratio`,
  `Papers.arxiv_1503_05305.IsKGenFibLike.tendsto_ratio`,
  `Papers.arxiv_1503_05305.tendsto_kGenFibLike_ratio`: asymptotic expansion and ratio limits for
  `kHoradam`, `kHoradamLike`, `kGenFib`, and `kGenFibLike`.
* `Papers.arxiv_1503_05305.kFibConst_two_eq_goldenRatio`,
  `Papers.arxiv_1503_05305.strictMonoOn_kFibConst`,
  `Papers.arxiv_1503_05305.tendsto_kFibConst_atTop`,
  `Papers.arxiv_1503_05305.kHoradamLike_three_weighted_example`: `k`-nacci constant properties
  and concrete weighted order-`3` verification.

## Source correspondence

* `arXiv:1503.05305v1`, Abstract (line 117), Section 1 (line 146), and Section 2 (line 275):
  `x + x^{-k} = 2`, `x^k (2 - x) - 1 = 0`, and `lim_{n → ∞} F_n^{(k)} / F_{n - 1}^{(k)} = α`
  (`X_sub_one_mul_kFibCharPoly`, `kFibConst_pow_mul_two_sub_eq_one`,
  `kFibConst_add_zpow_neg_eq_two`, `tendsto_kGenFib_ratio`).
* `arXiv:1503.05305v1`, Section 2, Theorem 2.6 (Eq. (8)):
  `IsKGenFibLike.tendsto_ratio`, `tendsto_kGenFibLike_ratio`.
* `arXiv:1503.05305v1`, Section 2, Lemma 2.7 (Eq. (9)):
  `existsUnique_pos_isRoot_kHoradamCharPoly`, `lt_kHoradamConst`, `kHoradamConst_lt`,
  `isUniqueSimpleDominantRoot_kHoradamCharPoly`, `norm_lt_one_of_isRoot_kHoradamCharPoly`,
  `card_roots_lt_one_kHoradamCharPoly`.
* `arXiv:1503.05305v1`, Section 2, Lemma 2.8 (Eqs. (10)--(11)):
  `lemma_2_8_gt_counterexample`, `exists_pos_exp_bound_of_kHoradam_rec`,
  `exists_pos_asymptotic_of_kHoradam_rec`.
* `arXiv:1503.05305v1`, Section 2, Theorem 2.9 (Eqs. (12)--(13)):
  `exists_pos_asymptotic_kHoradam`, `tendsto_kHoradam_ratio`,
  `kHoradam_asymptotic_and_tendsto_ratio`.
* `arXiv:1503.05305v1`, Section 2, Corollary 2.10 (Eq. (14)):
  `IsKHoradamLike.tendsto_ratio`, `tendsto_kHoradamLike_ratio`.
* `arXiv:1503.05305v1`, Section 2, Remark 2.11:
  `one_lt_kFibConst_and_lt_two`, `kFibConst_two_eq_goldenRatio`, `strictMonoOn_kFibConst`,
  `tendsto_kFibConst_atTop`.

## Formalization notes

* In `arXiv:1503.05305v1`, Section 2, Lemma 2.8 (Eq. (10), line 321), the recurrence
  `u_n = q_1 u_{n - 1} + ... + q_k u_{n - k}` is stated for `n > k` while initial conditions are
  prescribed only for `0 ≤ i < k`. Leaving `u_k` unconstrained permits sequences such as
  `u = (1, 0, 0, 0, ...)` at `k = 2` and `q_1 = q_2 = 1`, which vanishes for all `n ≥ 1` and
  therefore satisfies no expansion `u_n = c α^n + O(d^{-n})` with `c > 0` and `d > 1`
  (`lemma_2_8_gt_counterexample`). Imposing the recurrence for `n ≥ k` (together with the
  subsection's standing weight assumption `q_1 ≥ q_2 ≥ ... ≥ q_k ≥ 1` from line 305) yields the
  intended asymptotic formula (`exists_pos_asymptotic_of_kHoradam_rec`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_1503_05305

/-! ### Characteristic polynomials and monotone weight condition -/

/-- The characteristic polynomial `X ^ k - ∑ i ∈ Finset.Icc 1 k, C (q i) * X ^ (k - i)` associated
to an order-`k` Horadam recurrence with 1-indexed weights `q : ℕ → R`. -/
noncomputable def kHoradamCharPoly {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) : R[X] :=
  Polynomial.X ^ k - ∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i)

/-- Explicit polynomial formula for `kHoradamCharPoly`. -/
theorem kHoradamCharPoly_def {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) :
    kHoradamCharPoly k q =
      Polynomial.X ^ k - ∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i) := by
  rfl

/-- `kHoradamCharPoly k q` coincides with `(kHoradamRecurrence k q).charPoly`. -/
theorem kHoradamCharPoly_eq_charPoly {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) :
    kHoradamCharPoly k q = (kHoradamRecurrence k q).charPoly :=
  (charPoly_kHoradamRecurrence k q).symm

/-- Mapping `kHoradamCharPoly k q` along a ring homomorphism composes the weight function. -/
theorem map_kHoradamCharPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ)
    (q : ℕ → R) : (kHoradamCharPoly k q).map f = kHoradamCharPoly k (f ∘ q) := by
  simp [kHoradamCharPoly_def, Polynomial.map_sum]

/-- `kHoradamCharPoly k q` is monic for every `k` and `q`. -/
theorem monic_kHoradamCharPoly {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) :
    (kHoradamCharPoly k q).Monic :=
  kHoradamCharPoly_eq_charPoly k q ▸ (kHoradamRecurrence k q).charPoly_monic

/-- Evaluation formula for `kHoradamCharPoly k q`. -/
theorem eval_kHoradamCharPoly {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) (x : R) :
    (kHoradamCharPoly k q).eval x = x ^ k - ∑ i ∈ Finset.Icc 1 k, q i * x ^ (k - i) := by
  rw [kHoradamCharPoly_def, ← Polynomial.coe_evalRingHom, map_sub, map_pow, map_sum]
  simp

/-- Algebra evaluation formula for `kHoradamCharPoly k q`. -/
theorem aeval_kHoradamCharPoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (k : ℕ)
    (q : ℕ → R) (z : A) :
    Polynomial.aeval z (kHoradamCharPoly k q) =
      z ^ k - ∑ i ∈ Finset.Icc 1 k, algebraMap R A (q i) * z ^ (k - i) := by
  simp [kHoradamCharPoly_def, map_sum]

/-- At degree `k`, the leading coefficient of `kHoradamCharPoly k q` equals `1`. -/
@[simp] theorem coeff_kHoradamCharPoly_self {R : Type*} [CommRing R] (k : ℕ) (q : ℕ → R) :
    (kHoradamCharPoly k q).coeff k = 1 := by
  rw [kHoradamCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
    ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  simp [show k ≠ k - i by omega]

/-- Below degree `k`, the `m`-th coefficient of `kHoradamCharPoly k q` equals `- q (k - m)`. -/
theorem coeff_kHoradamCharPoly_of_lt {R : Type*} [CommRing R] {k m : ℕ} (hm : m < k)
    (q : ℕ → R) : (kHoradamCharPoly k q).coeff m = -q (k - m) := by
  rw [kHoradamCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  simp only [hm.ne, ↓reduceIte, zero_sub, neg_inj, ← Polynomial.lcoeff_apply, map_sum]
  rw [Finset.sum_eq_single (k - m)]
  · simp [show k - (k - m) = m by omega]
  · intro i hi hne
    have hi2 := (Finset.mem_Icc.mp hi).2
    simp [show m ≠ k - i by omega]
  · exact fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem

/-- Above degree `k`, all coefficients of `kHoradamCharPoly k q` vanish. -/
theorem coeff_kHoradamCharPoly_of_gt {R : Type*} [CommRing R] {k m : ℕ} (hm : k < m)
    (q : ℕ → R) : (kHoradamCharPoly k q).coeff m = 0 := by
  rw [kHoradamCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
  · simp [hm.ne']
  · intro i _
    simp [show m ≠ k - i by omega]

/-- Over any nontrivial commutative ring `R`, `kHoradamCharPoly k q` has natural degree `k`. -/
@[simp] theorem natDegree_kHoradamCharPoly {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ)
    (q : ℕ → R) : (kHoradamCharPoly k q).natDegree = k :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ coeff_kHoradamCharPoly_of_gt hm q)
    (by rw [coeff_kHoradamCharPoly_self]; exact one_ne_zero)

/-- Telescoping identity multiplying `kHoradamCharPoly k q` by `X - 1` (`1 ≤ k`). -/
theorem X_sub_one_mul_kHoradamCharPoly {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (q : ℕ → R) :
    (Polynomial.X - 1) * kHoradamCharPoly k q =
      Polynomial.X ^ (k + 1) - Polynomial.C (q 1 + 1) * Polynomial.X ^ k +
        (∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (q j - q (j + 1)) * Polynomial.X ^ (k - j)) +
        Polynomial.C (q k) := by
  have h1 : ∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i + 1) =
      Polynomial.C (q 1) * Polynomial.X ^ k +
        ∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (q (j + 1)) * Polynomial.X ^ (k - j) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
      show k - 1 + 1 = k by omega]
    congr 1
    rw [← Finset.sum_Ico_add' (fun i ↦ Polynomial.C (q i) * Polynomial.X ^ (k - i + 1)) 1 k 1]
    have hIco : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, show k - 1 + 1 = k by omega]
    rw [hIco]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 := (Finset.mem_Icc.mp hj).2
    rw [show k - (j + 1) + 1 = k - j by omega]
  have h2 : ∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i) =
      (∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (q j) * Polynomial.X ^ (k - j)) +
        Polynomial.C (q k) := by
    have htop : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [htop, Finset.sum_insert (by simp; omega), Nat.sub_self, pow_zero, mul_one, add_comm]
  have hmul : Polynomial.X *
      (∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i)) =
      ∑ i ∈ Finset.Icc 1 k, Polynomial.C (q i) * Polynomial.X ^ (k - i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', ← mul_assoc, mul_comm Polynomial.X (Polynomial.C (q i)), mul_assoc]
  have hdiff : (∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (q j) * Polynomial.X ^ (k - j)) -
      (∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (q (j + 1)) * Polynomial.X ^ (k - j)) =
      ∑ j ∈ Finset.Icc 1 (k - 1), Polynomial.C (q j - q (j + 1)) * Polynomial.X ^ (k - j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, sub_mul]
  rw [kHoradamCharPoly_def, sub_mul, mul_sub, one_mul, hmul, h1, h2, ← pow_succ', map_add,
    map_one, add_mul, one_mul]
  linear_combination hdiff

/-- The `k`-Fibonacci (`k`-nacci) characteristic polynomial `X ^ k - ∑_{i=1}^k X ^ (k - i)`. -/
noncomputable def kFibCharPoly {R : Type*} [CommRing R] (k : ℕ) : R[X] :=
  kHoradamCharPoly k (fun _ ↦ 1)

/-- Definitional relation expressing `kFibCharPoly` via `kHoradamCharPoly` at unit weights. -/
theorem kFibCharPoly_def {R : Type*} [CommRing R] (k : ℕ) :
    kFibCharPoly (R := R) k = kHoradamCharPoly k (fun _ ↦ 1) := by
  rfl

/-- Mapping `kFibCharPoly k` along any ring homomorphism yields `kFibCharPoly k`. -/
@[simp] theorem map_kFibCharPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (kFibCharPoly k).map f = kFibCharPoly k := by
  simp [kFibCharPoly_def, map_kHoradamCharPoly, Function.comp_def]

/-- `kFibCharPoly k` is monic. -/
theorem monic_kFibCharPoly {R : Type*} [CommRing R] (k : ℕ) : (kFibCharPoly (R := R) k).Monic :=
  monic_kHoradamCharPoly k _

/-- Over any nontrivial commutative ring `R`, `kFibCharPoly k` has natural degree `k`. -/
@[simp] theorem natDegree_kFibCharPoly {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    (kFibCharPoly (R := R) k).natDegree = k :=
  natDegree_kHoradamCharPoly k _

/-- Evaluation formula for `kFibCharPoly k`. -/
theorem eval_kFibCharPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (kFibCharPoly k).eval x = x ^ k - ∑ i ∈ Finset.Icc 1 k, x ^ (k - i) := by
  simp [kFibCharPoly_def, eval_kHoradamCharPoly]

/-- Telescoping identity `(X - 1) * kFibCharPoly k = X ^ (k + 1) - 2 * X ^ k + 1` for `1 ≤ k`. -/
theorem X_sub_one_mul_kFibCharPoly {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X - 1) * kFibCharPoly (R := R) k =
      Polynomial.X ^ (k + 1) - 2 * Polynomial.X ^ k + 1 := by
  rw [kFibCharPoly_def, X_sub_one_mul_kHoradamCharPoly hk,
    show (1 : R) + 1 = 2 from one_add_one_eq_two, map_ofNat]
  simp

/-- Antitone positive integer weight condition `q_1 ≥ q_2 ≥ ... ≥ q_k ≥ 1` on 1-indexed Horadam
weights `q : ℕ → ℕ` of order `k`. -/
def IsAntitonePosWeights (k : ℕ) (q : ℕ → ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → 1 ≤ q j ∧ q j ≤ q i

/-- Definitional formula for `IsAntitonePosWeights`. -/
theorem isAntitonePosWeights_def (k : ℕ) (q : ℕ → ℕ) :
    IsAntitonePosWeights k q = (∀ i j, 1 ≤ i → i ≤ j → j ≤ k → 1 ≤ q j ∧ q j ≤ q i) := by
  rfl

/-- Logical characterization of `IsAntitonePosWeights`. -/
@[simp, grind =] theorem isAntitonePosWeights_iff (k : ℕ) (q : ℕ → ℕ) :
    IsAntitonePosWeights k q ↔ ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → 1 ≤ q j ∧ q j ≤ q i := by
  rfl

/-- Every active weight `q i` (`1 ≤ i ≤ k`) under `IsAntitonePosWeights k q` is at least `1`. -/
theorem IsAntitonePosWeights.one_le {k : ℕ} {q : ℕ → ℕ} (hq : IsAntitonePosWeights k q) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) : 1 ≤ q i :=
  (hq i i hi1 le_rfl hik).1

/-- Every active weight `q i` (`1 ≤ i ≤ k`) under `IsAntitonePosWeights k q` is positive. -/
theorem IsAntitonePosWeights.pos {k : ℕ} {q : ℕ → ℕ} (hq : IsAntitonePosWeights k q) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) : 0 < q i :=
  hq.one_le hi1 hik

/-- Active weights under `IsAntitonePosWeights k q` are nonincreasing (`q j ≤ q i` for `i ≤ j`). -/
theorem IsAntitonePosWeights.antitone {k : ℕ} {q : ℕ → ℕ} (hq : IsAntitonePosWeights k q)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) : q j ≤ q i :=
  (hq i j hi1 hij hjk).2

/-- Unit weights `fun _ ↦ 1` satisfy `IsAntitonePosWeights k` for every `k`. -/
theorem isAntitonePosWeights_ones (k : ℕ) : IsAntitonePosWeights k (fun _ ↦ 1) :=
  fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩

/-! ### Unique positive real root and `kHoradamConst` / `kFibConst` -/

private theorem eval_kHoradamCharPoly_eq_pow_mul {k : ℕ} (q : ℕ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    (kHoradamCharPoly k q).eval x = x ^ k * (1 - ∑ i ∈ Finset.Icc 1 k, q i / x ^ i) := by
  rw [eval_kHoradamCharPoly, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : x ^ k = x ^ (k - i) * x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).2]
  rw [hpow]
  field_simp [pow_ne_zero i hx]

private theorem isRoot_kHoradamCharPoly_iff_sum_div_eq_one {k : ℕ} (q : ℕ → ℝ) {x : ℝ}
    (hx : 0 < x) :
    (kHoradamCharPoly k q).IsRoot x ↔ ∑ i ∈ Finset.Icc 1 k, q i / x ^ i = 1 := by
  rw [Polynomial.IsRoot.def, eval_kHoradamCharPoly_eq_pow_mul q hx.ne', mul_eq_zero,
    or_iff_right (pow_ne_zero k hx.ne'), sub_eq_zero, eq_comm]

private theorem eq_of_pos_of_isRoot_kHoradamCharPoly {k : ℕ} {q : ℕ → ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hxr : (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot x)
    (hyr : (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot y) : x = y := by
  have hxs := (isRoot_kHoradamCharPoly_iff_sum_div_eq_one _ hx).mp hxr
  have hys := (isRoot_kHoradamCharPoly_iff_sum_div_eq_one _ hy).mp hyr
  obtain ⟨i₀, hi₀, hqi₀⟩ : ∃ i ∈ Finset.Icc 1 k, 0 < (q i : ℝ) := by
    by_contra! hall
    have hzero : ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) / x ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [le_antisymm (hall i hi) (Nat.cast_nonneg _)]
    linarith
  have hstrict : ∀ {a b : ℝ}, 0 < a → a < b →
      ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) / b ^ i < ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) / a ^ i :=
    fun ha hab ↦ Finset.sum_lt_sum
      (fun i _ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos ha i)
        (pow_le_pow_left₀ ha.le hab.le i))
      ⟨i₀, hi₀, div_lt_div_of_pos_left hqi₀ (pow_pos ha i₀)
        (pow_lt_pow_left₀ hab ha.le (by have := (Finset.mem_Icc.mp hi₀).1; omega))⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · linarith [hstrict hx hlt]
  · rfl
  · linarith [hstrict hy hgt]

private theorem eval_kHoradamCharPoly_q_one_lt_zero {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).eval (q 1 : ℝ) < 0 := by
  have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (hq.pos le_rfl (by omega))
  have hq2_pos : (0 : ℝ) < q 2 := Nat.cast_pos.mpr (hq.pos (by omega) hk)
  rw [eval_kHoradamCharPoly_eq_pow_mul _ hq1_pos.ne']
  have hsum_gt : 1 < ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) / (q 1 : ℝ) ^ i := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1),
      pow_one, div_self hq1_pos.ne']
    have hpos_rest : 0 < ∑ i ∈ Finset.Ico 2 (k + 1), (q i : ℝ) / (q 1 : ℝ) ^ i :=
      lt_of_lt_of_le (div_pos hq2_pos (pow_pos hq1_pos 2))
        (Finset.single_le_sum (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq1_pos.le i))
          (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    linarith
  exact mul_neg_of_pos_of_neg (pow_pos hq1_pos k) (sub_neg.mpr hsum_gt)

private theorem eval_kHoradamCharPoly_q_one_add_one_pos {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    0 < (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).eval ((q 1 : ℝ) + 1) := by
  have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (hq.pos le_rfl (by omega))
  have hqk_pos : (0 : ℝ) < q k := Nat.cast_pos.mpr (hq.pos (by omega) le_rfl)
  set x : ℝ := (q 1 : ℝ) + 1
  have hx_pos : 0 < x := by positivity
  have htel := congrArg (Polynomial.evalRingHom x)
    (X_sub_one_mul_kHoradamCharPoly (by omega : 1 ≤ k) (fun i ↦ (q i : ℝ)))
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at htel
  have hcancel : x ^ (k + 1) - ((q 1 : ℝ) + 1) * x ^ k = 0 := by
    change x ^ (k + 1) - x * x ^ k = 0; rw [pow_succ', sub_self]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 (k - 1),
      ((q j : ℝ) - (q (j + 1) : ℝ)) * x ^ (k - j) :=
    Finset.sum_nonneg fun j hj ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hq.antitone hj1 (Nat.le_succ j)
        (by omega)))) (pow_nonneg hx_pos.le _)
  have hmul_pos : 0 < (q 1 : ℝ) * (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).eval x := by
    have hsub : x - 1 = (q 1 : ℝ) := add_sub_cancel_right _ 1
    rw [hsub, hcancel, zero_add] at htel; linarith
  exact pos_of_mul_pos_right hmul_pos hq1_pos.le

private theorem exists_root_Ioo_kHoradamCharPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ∃ α : ℝ, (q 1 : ℝ) < α ∧ α < (q 1 : ℝ) + 1 ∧ 0 < α ∧
      (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot α := by
  set f : ℝ[X] := kHoradamCharPoly k (fun i ↦ (q i : ℝ))
  obtain ⟨α, hα_mem, hα_eval⟩ := intermediate_value_Ioo (by linarith : (q 1 : ℝ) ≤ (q 1 : ℝ) + 1)
    f.continuous.continuousOn
    ⟨eval_kHoradamCharPoly_q_one_lt_zero hk hq, eval_kHoradamCharPoly_q_one_add_one_pos hk hq⟩
  have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (hq.pos le_rfl (by omega))
  exact ⟨α, hα_mem.1, hα_mem.2, hq1_pos.trans hα_mem.1, hα_eval⟩

/-- When `2 ≤ k` and `IsAntitonePosWeights k q`, `kHoradamCharPoly k q` has a unique positive real
zero `α`. -/
theorem existsUnique_pos_isRoot_kHoradamCharPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ∃! α : ℝ, 0 < α ∧ (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot α := by
  obtain ⟨α, _, _, hα_pos, hα_root⟩ := exists_root_Ioo_kHoradamCharPoly hk hq
  exact ⟨α, ⟨hα_pos, hα_root⟩, fun β ⟨hβ_pos, hβ_root⟩ ↦
    eq_of_pos_of_isRoot_kHoradamCharPoly hβ_pos hα_pos hβ_root hα_root⟩

/-- The dominant positive real root of `kHoradamCharPoly k q`, defined as the supremum of its
positive real roots (equal to the unique positive root whenever one exists, and `0` otherwise). -/
noncomputable def kHoradamConst (k : ℕ) (q : ℕ → ℕ) : ℝ :=
  sSup {α : ℝ | 0 < α ∧ (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot α}

/-- Definitional formula for `kHoradamConst`. -/
theorem kHoradamConst_def (k : ℕ) (q : ℕ → ℕ) :
    kHoradamConst k q =
      sSup {α : ℝ | 0 < α ∧ (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot α} := by
  rfl

/-- At degenerate order `k = 0`, `kHoradamConst 0 q = 0`. -/
@[simp] theorem kHoradamConst_zero_left (q : ℕ → ℕ) : kHoradamConst 0 q = 0 := by
  have hemp : {α : ℝ | 0 < α ∧ (kHoradamCharPoly 0 (fun i ↦ (q i : ℝ))).IsRoot α} = ∅ := by
    ext α; simp [Polynomial.IsRoot.def, eval_kHoradamCharPoly]
  rw [kHoradamConst_def, hemp, Real.sSup_empty]

/-- Any positive real root of `kHoradamCharPoly k q` coincides with `kHoradamConst k q`. -/
theorem eq_kHoradamConst_of_pos_of_isRoot {k : ℕ} {q : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hroot : (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot α) :
    α = kHoradamConst k q := by
  have hset : {x : ℝ | 0 < x ∧ (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot x} = {α} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hxr⟩ ↦ eq_of_pos_of_isRoot_kHoradamCharPoly hx hα hxr hroot,
      fun h ↦ h ▸ ⟨hα, hroot⟩⟩
  rw [kHoradamConst_def, hset, csSup_singleton]

private theorem kHoradamConst_spec {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (q 1 : ℝ) < kHoradamConst k q ∧ kHoradamConst k q < (q 1 : ℝ) + 1 ∧
      0 < kHoradamConst k q ∧
      (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot (kHoradamConst k q) := by
  obtain ⟨α, h1, h2, hpos, hroot⟩ := exists_root_Ioo_kHoradamCharPoly hk hq
  rw [← eq_kHoradamConst_of_pos_of_isRoot hpos hroot]
  exact ⟨h1, h2, hpos, hroot⟩

/-- `kHoradamConst k q` is a root of `kHoradamCharPoly k q` (`2 ≤ k`, antitone positive weights).
-/
theorem isRoot_kHoradamConst {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : IsAntitonePosWeights k q) :
    (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).IsRoot (kHoradamConst k q) :=
  (kHoradamConst_spec hk hq).2.2.2

/-- Evaluation of `kHoradamCharPoly k q` at `kHoradamConst k q` vanishes (`2 ≤ k`, antitone
positive weights). -/
theorem eval_kHoradamCharPoly_kHoradamConst {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (kHoradamCharPoly k (fun i ↦ (q i : ℝ))).eval (kHoradamConst k q) = 0 :=
  (isRoot_kHoradamConst hk hq).eq_zero

/-- Strict positivity of `kHoradamConst k q` for `2 ≤ k` and `IsAntitonePosWeights k q`. -/
theorem kHoradamConst_pos {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : IsAntitonePosWeights k q) :
    0 < kHoradamConst k q :=
  (kHoradamConst_spec hk hq).2.2.1

/-- Lower bound `q 1 < kHoradamConst k q` for `2 ≤ k` and `IsAntitonePosWeights k q`. -/
theorem lt_kHoradamConst {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : IsAntitonePosWeights k q) :
    (q 1 : ℝ) < kHoradamConst k q :=
  (kHoradamConst_spec hk hq).1

/-- Upper bound `kHoradamConst k q < q 1 + 1` for `2 ≤ k` and `IsAntitonePosWeights k q`. -/
theorem kHoradamConst_lt {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : IsAntitonePosWeights k q) :
    kHoradamConst k q < (q 1 : ℝ) + 1 :=
  (kHoradamConst_spec hk hq).2.1

/-- Under `2 ≤ k` and `IsAntitonePosWeights k q`, `1 < kHoradamConst k q`. -/
theorem one_lt_kHoradamConst {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k) (hq : IsAntitonePosWeights k q) :
    1 < kHoradamConst k q :=
  (Nat.one_le_cast.mpr (hq.one_le le_rfl (by omega))).trans_lt (lt_kHoradamConst hk hq)

/-- Weighted reciprocal-power equation `∑_{i=1}^k q_i / (kHoradamConst k q) ^ i = 1`. -/
theorem sum_div_pow_kHoradamConst {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) / (kHoradamConst k q) ^ i = 1 :=
  (isRoot_kHoradamCharPoly_iff_sum_div_eq_one _ (kHoradamConst_pos hk hq)).mp
    (isRoot_kHoradamConst hk hq)

/-- The `k`-nacci (`k`-generalized Fibonacci) constant, equal to the unique positive real root of
`kFibCharPoly k`. -/
noncomputable def kFibConst (k : ℕ) : ℝ :=
  kHoradamConst k (fun _ ↦ 1)

/-- Definitional unfolding of `kFibConst` via `kHoradamConst` at unit weights. -/
theorem kFibConst_def (k : ℕ) : kFibConst k = kHoradamConst k (fun _ ↦ 1) := by
  rfl

/-- Any positive real root of `kFibCharPoly k` equals `kFibConst k`. -/
theorem eq_kFibConst_of_pos_of_isRoot {k : ℕ} {α : ℝ} (hα : 0 < α)
    (hroot : (kFibCharPoly (R := ℝ) k).IsRoot α) : α = kFibConst k :=
  eq_kHoradamConst_of_pos_of_isRoot hα (by simpa [kFibCharPoly_def] using hroot)

/-- Strict positivity of `kFibConst k` for `2 ≤ k`. -/
theorem kFibConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kFibConst k :=
  kHoradamConst_pos hk (isAntitonePosWeights_ones k)

/-- Lower bound `1 < kFibConst k` for `2 ≤ k`. -/
theorem one_lt_kFibConst {k : ℕ} (hk : 2 ≤ k) : 1 < kFibConst k := by
  simpa [kFibConst_def] using lt_kHoradamConst hk (isAntitonePosWeights_ones k)

/-- Upper bound `kFibConst k < 2` for `2 ≤ k`. -/
theorem kFibConst_lt_two {k : ℕ} (hk : 2 ≤ k) : kFibConst k < 2 := by
  have h := kHoradamConst_lt hk (isAntitonePosWeights_ones k)
  norm_num [kFibConst_def] at h ⊢; exact h

/-- `kFibConst k` is a root of `kFibCharPoly k` for `2 ≤ k`. -/
theorem isRoot_kFibConst {k : ℕ} (hk : 2 ≤ k) :
    (kFibCharPoly (R := ℝ) k).IsRoot (kFibConst k) := by
  simpa [kFibCharPoly_def, kFibConst_def] using
    isRoot_kHoradamConst hk (isAntitonePosWeights_ones k)

/-- Two-term polynomial equation `(kFibConst k) ^ k * (2 - kFibConst k) = 1` for `2 ≤ k`. -/
theorem kFibConst_pow_mul_two_sub_eq_one {k : ℕ} (hk : 2 ≤ k) :
    kFibConst k ^ k * (2 - kFibConst k) = 1 := by
  have h := congrArg (Polynomial.eval (kFibConst k))
    (X_sub_one_mul_kFibCharPoly (R := ℝ) (by omega : 1 ≤ k))
  rw [Polynomial.eval_mul, (isRoot_kFibConst hk).eq_zero, mul_zero] at h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, pow_succ] at h
  linear_combination h

/-- Negative-exponent root equation `kFibConst k + (kFibConst k) ^ (-(k : ℤ)) = 2` for `2 ≤ k`. -/
theorem kFibConst_add_zpow_neg_eq_two {k : ℕ} (hk : 2 ≤ k) :
    kFibConst k + (kFibConst k) ^ (-(k : ℤ)) = 2 := by
  have hpow_ne : kFibConst k ^ k ≠ 0 := pow_ne_zero k (kFibConst_pos hk).ne'
  have hmul := kFibConst_pow_mul_two_sub_eq_one hk
  rw [zpow_neg, zpow_natCast]
  field_simp [hpow_ne]
  linear_combination -hmul

/-! ### Explicit quotient polynomial and Eneström–Kakeya unit-disk root bound -/

private noncomputable def kHoradamQuotCoeff (k : ℕ) (q : ℕ → ℕ) : ℕ → ℝ
  | 0 => (q k : ℝ) / kHoradamConst k q
  | m + 1 => ((q (k - 1 - m) : ℝ) + kHoradamQuotCoeff k q m) / kHoradamConst k q

/-- Quotient polynomial of degree `k - 1` obtained upon factoring `X - C (kHoradamConst k q)` out
of `kHoradamCharPoly k q`. -/
noncomputable def kHoradamQuotientPoly (k : ℕ) (q : ℕ → ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range k, Polynomial.C (kHoradamQuotCoeff k q m) * Polynomial.X ^ m

private theorem coeff_kHoradamQuotientPoly (k : ℕ) (q : ℕ → ℕ) (n : ℕ) :
    (kHoradamQuotientPoly k q).coeff n = if n < k then kHoradamQuotCoeff k q n else 0 := by
  rw [kHoradamQuotientPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · exact fun m _ hmn ↦ by simp [hmn.symm]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hn) hmem
  · exact Finset.sum_eq_zero fun m hm ↦ by
      simp [show n ≠ m by have := Finset.mem_range.mp hm; omega]

private theorem pow_mul_kHoradamQuotCoeff {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ∀ m < k, (kHoradamConst k q) ^ (m + 1) * kHoradamQuotCoeff k q m =
      ∑ j ∈ Finset.Icc (k - m) k, (q j : ℝ) * (kHoradamConst k q) ^ (k - j)
  | 0, _ => by simp [kHoradamQuotCoeff, mul_div_cancel₀ _ (kHoradamConst_pos hk hq).ne']
  | m + 1, hm => by
    have hα : kHoradamConst k q ≠ 0 := (kHoradamConst_pos hk hq).ne'
    have ih := pow_mul_kHoradamQuotCoeff hk hq m (by omega)
    have hstep : (kHoradamConst k q) ^ (m + 2) * kHoradamQuotCoeff k q (m + 1) =
        (q (k - 1 - m) : ℝ) * (kHoradamConst k q) ^ (m + 1) +
          (kHoradamConst k q) ^ (m + 1) * kHoradamQuotCoeff k q m := by
      rw [kHoradamQuotCoeff, pow_succ (kHoradamConst k q) (m + 1), mul_assoc,
        mul_div_cancel₀ _ hα, mul_add, mul_comm ((kHoradamConst k q) ^ (m + 1))]
    have hbot : Finset.Icc (k - (m + 1)) k = insert (k - (m + 1)) (Finset.Icc (k - m) k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, ih, hbot, Finset.sum_insert (by simp; omega)]
    congr 1
    rw [show k - (m + 1) = k - 1 - m by omega, show k - (k - 1 - m) = m + 1 by omega]

private theorem kHoradamQuotCoeff_pred_eq_one {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) : kHoradamQuotCoeff k q (k - 1) = 1 := by
  have hα_pos : 0 < kHoradamConst k q := kHoradamConst_pos hk hq
  have hpow := pow_mul_kHoradamQuotCoeff hk hq (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, show k - (k - 1) = 1 by omega] at hpow
  have hroot := eval_kHoradamCharPoly_kHoradamConst hk hq
  rw [eval_kHoradamCharPoly (R := ℝ), sub_eq_zero] at hroot
  rw [← hroot] at hpow
  exact mul_left_cancel₀ (pow_ne_zero k hα_pos.ne') (hpow.trans (mul_one _).symm)

private theorem kHoradamQuotCoeff_pos {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) : ∀ m < k, 0 < kHoradamQuotCoeff k q m
  | 0, _ => div_pos (Nat.cast_pos.mpr (hq.pos (by omega) le_rfl)) (kHoradamConst_pos hk hq)
  | m + 1, hm => div_pos (add_pos (Nat.cast_pos.mpr (hq.pos (by omega) (by omega)))
      (kHoradamQuotCoeff_pos hk hq m (by omega))) (kHoradamConst_pos hk hq)

private theorem kHoradamQuotCoeff_strictMono {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ∀ m, m + 1 < k → kHoradamQuotCoeff k q m < kHoradamQuotCoeff k q (m + 1)
  | 0, _ => by
    have hα : 0 < kHoradamConst k q := kHoradamConst_pos hk hq
    have hb0_pos : 0 < kHoradamQuotCoeff k q 0 := kHoradamQuotCoeff_pos hk hq 0 (by omega)
    have h0 : kHoradamConst k q * kHoradamQuotCoeff k q 0 = (q k : ℝ) :=
      mul_div_cancel₀ _ hα.ne'
    have h1 : kHoradamConst k q * kHoradamQuotCoeff k q 1 =
        (q (k - 1) : ℝ) + kHoradamQuotCoeff k q 0 := by
      simp [kHoradamQuotCoeff, mul_div_cancel₀ _ hα.ne']
    have hq_le : (q k : ℝ) ≤ (q (k - 1) : ℝ) :=
      Nat.cast_le.mpr (hq.antitone (by omega) (by omega) le_rfl)
    exact lt_of_mul_lt_mul_left (by linarith) hα.le
  | m + 1, hm => by
    have hα : 0 < kHoradamConst k q := kHoradamConst_pos hk hq
    have ih := kHoradamQuotCoeff_strictMono hk hq m (by omega)
    have h1 : kHoradamConst k q * kHoradamQuotCoeff k q (m + 1) =
        (q (k - 1 - m) : ℝ) + kHoradamQuotCoeff k q m := by
      simp [kHoradamQuotCoeff, mul_div_cancel₀ _ hα.ne']
    have h2 : kHoradamConst k q * kHoradamQuotCoeff k q (m + 2) =
        (q (k - 1 - (m + 1)) : ℝ) + kHoradamQuotCoeff k q (m + 1) := by
      simp [kHoradamQuotCoeff, mul_div_cancel₀ _ hα.ne']
    have hq_le : (q (k - 1 - m) : ℝ) ≤ (q (k - 1 - (m + 1)) : ℝ) :=
      Nat.cast_le.mpr (hq.antitone (by omega) (by omega) (by omega))
    exact lt_of_mul_lt_mul_left (by linarith) hα.le

/-- Exact polynomial factorization
`(X - C (kHoradamConst k q)) * kHoradamQuotientPoly k q = kHoradamCharPoly k q` over `ℝ`. -/
theorem X_sub_C_kHoradamConst_mul_kHoradamQuotientPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (Polynomial.X - Polynomial.C (kHoradamConst k q)) * kHoradamQuotientPoly k q =
      kHoradamCharPoly k (fun i ↦ (q i : ℝ)) := by
  have hα : kHoradamConst k q ≠ 0 := (kHoradamConst_pos hk hq).ne'
  ext n
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases n with _ | m
  · rw [Polynomial.coeff_X_mul_zero, coeff_kHoradamQuotientPoly,
      coeff_kHoradamCharPoly_of_lt (by omega)]
    simp [show 0 < k by omega, kHoradamQuotCoeff, mul_div_cancel₀ _ hα]
  · rw [Polynomial.coeff_X_mul]
    rcases lt_trichotomy (m + 1) k with hlt | heq | hgt
    · rw [coeff_kHoradamQuotientPoly, coeff_kHoradamQuotientPoly, coeff_kHoradamCharPoly_of_lt hlt]
      simp only [show m < k by omega, hlt, ↓reduceIte, kHoradamQuotCoeff, mul_div_cancel₀ _ hα,
        show k - (m + 1) = k - 1 - m by omega]
      ring
    · rw [heq, show m = k - 1 by omega, coeff_kHoradamQuotientPoly, coeff_kHoradamQuotientPoly,
        coeff_kHoradamCharPoly_self]
      simp [show k - 1 < k by omega, kHoradamQuotCoeff_pred_eq_one hk hq]
    · rw [coeff_kHoradamQuotientPoly, coeff_kHoradamQuotientPoly, coeff_kHoradamCharPoly_of_gt hgt]
      simp [show ¬ (m < k) by omega, show ¬ (m + 1 < k) by omega]

/-- `kHoradamQuotientPoly k q` is monic when `2 ≤ k` and `IsAntitonePosWeights k q`. -/
theorem monic_kHoradamQuotientPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) : (kHoradamQuotientPoly k q).Monic :=
  (Polynomial.monic_X_sub_C (kHoradamConst k q)).of_mul_monic_left
    (X_sub_C_kHoradamConst_mul_kHoradamQuotientPoly hk hq ▸ monic_kHoradamCharPoly k _)

/-- `kHoradamQuotientPoly k q` has natural degree `k - 1` when `2 ≤ k` and
`IsAntitonePosWeights k q`. -/
theorem natDegree_kHoradamQuotientPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) : (kHoradamQuotientPoly k q).natDegree = k - 1 := by
  have hdeg := congrArg Polynomial.natDegree
    (X_sub_C_kHoradamConst_mul_kHoradamQuotientPoly hk hq)
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
    (monic_kHoradamQuotientPoly hk hq).ne_zero, Polynomial.natDegree_X_sub_C,
    natDegree_kHoradamCharPoly] at hdeg
  omega

/-- Every coefficient of `kHoradamQuotientPoly k q` below `k` is strictly positive. -/
theorem coeff_kHoradamQuotientPoly_pos {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {m : ℕ} (hm : m < k) :
    0 < (kHoradamQuotientPoly k q).coeff m := by
  rw [coeff_kHoradamQuotientPoly]; simp [hm, kHoradamQuotCoeff_pos hk hq m hm]

/-- Evaluated at any positive real `x`, `kHoradamQuotientPoly k q` is strictly positive (`2 ≤ k`,
antitone positive weights). -/
theorem eval_kHoradamQuotientPoly_pos {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {x : ℝ} (hx : 0 < x) :
    0 < (kHoradamQuotientPoly k q).eval x := by
  rw [kHoradamQuotientPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_pos (fun m hm ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  exact mul_pos (kHoradamQuotCoeff_pos hk hq m (Finset.mem_range.mp hm)) (pow_pos hx m)

private theorem enestromUpper_kHoradamQuotientPoly_lt_one {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    Polynomial.enestromUpper (k - 1) (kHoradamQuotientPoly k q) < 1 := by
  have hk1 : 1 ≤ k - 1 := by omega
  simp only [Polynomial.enestromUpper_def, hk1, ↓reduceDIte, Finset.sup'_lt_iff, Finset.mem_range]
  intro m hmk
  rw [coeff_kHoradamQuotientPoly, coeff_kHoradamQuotientPoly]
  simp only [show m < k by omega, show m + 1 < k by omega, ↓reduceIte]
  exact (div_lt_one (kHoradamQuotCoeff_pos hk hq (m + 1) (by omega))).mpr
    (kHoradamQuotCoeff_strictMono hk hq m (by omega))

/-- Every complex root `z` of `kHoradamQuotientPoly k q` lies strictly inside the open unit disk
(`‖z‖ < 1`). -/
theorem norm_lt_one_of_aeval_kHoradamQuotientPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {z : ℂ}
    (hz : Polynomial.aeval z (kHoradamQuotientPoly k q) = 0) : ‖z‖ < 1 := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hdeg : ∀ j > k - 1, (kHoradamQuotientPoly k q).coeff j = 0 := fun j hj ↦ by
    rw [coeff_kHoradamQuotientPoly]; simp [show ¬ (j < k) by omega]
  have hpos : ∀ j ≤ k - 1, 0 < (kHoradamQuotientPoly k q).coeff j := fun j hj ↦
    coeff_kHoradamQuotientPoly_pos hk hq (by omega)
  exact (Polynomial.norm_le_enestromUpper hk1 hdeg hpos hz).trans_lt
    (enestromUpper_kHoradamQuotientPoly_lt_one hk hq)

private theorem kHoradamCharPoly_complex_eq_mul {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    kHoradamCharPoly k (fun i ↦ (q i : ℂ)) =
      (Polynomial.X - Polynomial.C (kHoradamConst k q : ℂ)) *
        (kHoradamQuotientPoly k q).map (algebraMap ℝ ℂ) := by
  have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (X_sub_C_kHoradamConst_mul_kHoradamQuotientPoly hk hq)
  simpa [map_kHoradamCharPoly, Function.comp_def] using hmap.symm

/-- For `2 ≤ k` and `IsAntitonePosWeights k q`, `(kHoradamConst k q : ℂ)` is the unique simple
dominant root of `kHoradamCharPoly k (fun i ↦ (q i : ℂ))`. -/
theorem isUniqueSimpleDominantRoot_kHoradamCharPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (kHoradamCharPoly k (fun i ↦ (q i : ℂ))).IsUniqueSimpleDominantRoot
      (kHoradamConst k q : ℂ) := by
  rw [kHoradamCharPoly_complex_eq_mul hk hq]
  set Q : ℂ[X] := (kHoradamQuotientPoly k q).map (algebraMap ℝ ℂ)
  have hQ_monic : Q.Monic := (monic_kHoradamQuotientPoly hk hq).map (algebraMap ℝ ℂ)
  refine Polynomial.isUniqueSimpleDominantRoot_X_sub_C_mul hQ_monic.ne_zero fun w hw ↦ ?_
  have haeval : Polynomial.aeval w (kHoradamQuotientPoly k q) = 0 := by
    rw [Polynomial.mem_rootSet_of_ne hQ_monic.ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map] at hw
    change (Q.map (RingHom.id ℂ)).eval w = 0 at hw
    rw [Polynomial.map_id, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hw
    exact hw
  have hα_gt : 1 < ‖(kHoradamConst k q : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (kHoradamConst_pos hk hq).le]
    exact one_lt_kHoradamConst hk hq
  exact (norm_lt_one_of_aeval_kHoradamQuotientPoly hk hq haeval).trans hα_gt

/-- `(kHoradamConst k q : ℂ)` has multiplicity `1` as a root of `kHoradamCharPoly k q` (`2 ≤ k`,
antitone positive weights). -/
theorem rootMultiplicity_kHoradamCharPoly_kHoradamConst {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (kHoradamCharPoly k (fun i ↦ (q i : ℂ))).rootMultiplicity (kHoradamConst k q : ℂ) = 1 :=
  (isUniqueSimpleDominantRoot_kHoradamCharPoly hk hq).rootMultiplicity_eq_one

/-- Every complex root `z ≠ (kHoradamConst k q : ℂ)` of `kHoradamCharPoly k q` satisfies
`‖z‖ < 1` (`2 ≤ k`, antitone positive weights). -/
theorem norm_lt_one_of_isRoot_kHoradamCharPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {z : ℂ}
    (hz : (kHoradamCharPoly k (fun i ↦ (q i : ℂ))).IsRoot z)
    (hne : z ≠ (kHoradamConst k q : ℂ)) : ‖z‖ < 1 := by
  rw [Polynomial.IsRoot.def, kHoradamCharPoly_complex_eq_mul hk hq, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz
  have hQz : ((kHoradamQuotientPoly k q).map (algebraMap ℝ ℂ)).eval z = 0 :=
    (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hQz
  exact norm_lt_one_of_aeval_kHoradamQuotientPoly hk hq hQz

/-- Counted with multiplicity, `kHoradamCharPoly k (fun i ↦ (q i : ℂ))` has `k - 1` complex roots
inside the open unit disk `{z : ℂ | ‖z‖ < 1}` (`2 ≤ k`, antitone positive weights). -/
theorem card_roots_lt_one_kHoradamCharPoly {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ((kHoradamCharPoly k (fun i ↦ (q i : ℂ))).roots.filter (fun z ↦ ‖z‖ < 1)).card = k - 1 := by
  set Q : ℂ[X] := (kHoradamQuotientPoly k q).map (algebraMap ℝ ℂ)
  have hQ_monic : Q.Monic := (monic_kHoradamQuotientPoly hk hq).map (algebraMap ℝ ℂ)
  have hprod_ne : (Polynomial.X - Polynomial.C (kHoradamConst k q : ℂ)) * Q ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hQ_monic.ne_zero
  rw [kHoradamCharPoly_complex_eq_mul hk hq, Polynomial.roots_mul hprod_ne,
    Polynomial.roots_X_sub_C, Multiset.filter_add, Multiset.filter_singleton]
  have hα_not_lt : ¬ (‖(kHoradamConst k q : ℂ)‖ < 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (kHoradamConst_pos hk hq).le]
    exact not_lt.mpr (one_lt_kHoradamConst hk hq).le
  have hQ_filter : Q.roots.filter (fun z ↦ ‖z‖ < 1) = Q.roots := by
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    have heval : Q.eval z = 0 := ((Polynomial.mem_roots hQ_monic.ne_zero).mp hz).eq_zero
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at heval
    exact norm_lt_one_of_aeval_kHoradamQuotientPoly hk hq heval
  simp only [hα_not_lt, ↓reduceIte, hQ_filter, Multiset.empty_eq_zero, zero_add]
  rw [IsAlgClosed.card_roots_eq_natDegree, (monic_kHoradamQuotientPoly hk hq).natDegree_map,
    natDegree_kHoradamQuotientPoly hk hq]

/-- For `2 ≤ k`, `(kFibConst k : ℂ)` is the unique simple dominant root of `kFibCharPoly k`. -/
theorem isUniqueSimpleDominantRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    (kFibCharPoly (R := ℂ) k).IsUniqueSimpleDominantRoot (kFibConst k : ℂ) := by
  simpa [kFibCharPoly_def, kFibConst_def] using
    isUniqueSimpleDominantRoot_kHoradamCharPoly hk (isAntitonePosWeights_ones k)

/-- Every complex root `z ≠ (kFibConst k : ℂ)` of `kFibCharPoly k` (`2 ≤ k`) satisfies
`‖z‖ < 1`. -/
theorem norm_lt_one_of_isRoot_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : (kFibCharPoly (R := ℂ) k).IsRoot z) (hne : z ≠ (kFibConst k : ℂ)) : ‖z‖ < 1 :=
  norm_lt_one_of_isRoot_kHoradamCharPoly hk (isAntitonePosWeights_ones k)
    (by simpa [kFibCharPoly_def] using hz) (by simpa [kFibConst_def] using hne)

/-- Counted with multiplicity, `kFibCharPoly (R := ℂ) k` (`2 ≤ k`) has `k - 1` complex roots in
`{z : ℂ | ‖z‖ < 1}`. -/
theorem card_roots_lt_one_kFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kFibCharPoly (R := ℂ) k).roots.filter (fun z ↦ ‖z‖ < 1)).card = k - 1 := by
  simpa [kFibCharPoly_def] using
    card_roots_lt_one_kHoradamCharPoly hk (isAntitonePosWeights_ones k)

/-! ### Counterexample to the `n > k` recurrence range and sharp `n ≥ k` exponential asymptotics -/

/-- Counterexample showing that imposing the order-`k` recurrence only for `n > k` (rather than
`n ≥ k`) leaves `u k` unconstrained: at `k = 2` and unit weights `q = 1`, the sequence
`u = (1, 0, 0, 0, ...)` satisfies `0 ≤ u i` for `i < 2`, `u 0 ≠ 0`, and
`u n = u (n - 1) + u (n - 2)` for all `n > 2`, yet admits no expansion
`u n = c * α ^ n + O(d ^ (-n))` with `c > 0` and `d > 1`. -/
theorem lemma_2_8_gt_counterexample :
    let u : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 0
    let q : ℕ → ℕ := fun _ ↦ 1
    2 ≤ 2 ∧ IsAntitonePosWeights 2 q ∧ (∀ i < 2, 0 ≤ u i) ∧ (∃ i < 2, u i ≠ 0) ∧
      (∀ n > 2, u n = ∑ i ∈ Finset.Icc 1 2, (q i : ℤ) * u (n - i)) ∧
      ¬ ∃ c > (0 : ℝ), ∃ d > (1 : ℝ),
        (fun n : ℕ ↦ (u n : ℝ) - c * (kHoradamConst 2 q) ^ n) =O[Filter.atTop]
          (fun n : ℕ ↦ d ^ (-(n : ℤ))) := by
  refine ⟨le_rfl, isAntitonePosWeights_ones 2, ?_, ⟨0, by omega, by simp⟩, ?_, ?_⟩
  · intro i _; dsimp only; split_ifs <;> omega
  · intro n hn
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega]
  · rintro ⟨c, hc, d, hd, hO⟩
    set α : ℝ := kHoradamConst 2 (fun _ ↦ 1)
    have hα1 : 1 < α := one_lt_kHoradamConst le_rfl (isAntitonePosWeights_ones 2)
    have hα_pos : 0 < α := zero_lt_one.trans hα1
    have hd_pos : 0 < d := zero_lt_one.trans hd
    obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hO
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hC_ev
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hα1).eventually_gt_atTop (max C 0 / c))
    set m : ℕ := max (max N₁ N₂) 1
    have hbound := hN₁ m ((le_max_left N₁ N₂).trans (le_max_left _ 1))
    have hum : ((if m = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) = 0 := by
      have hm1 : 1 ≤ m := le_max_right _ 1; simp [show m ≠ 0 by omega]
    have hlhs : ‖((if m = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) - c * α ^ m‖ = c * α ^ m := by
      rw [hum, zero_sub, norm_neg, Real.norm_of_nonneg (mul_nonneg hc.le (pow_nonneg hα_pos.le m))]
    have hd_zpow : ‖d ^ (-(m : ℤ))‖ ≤ 1 := by
      rw [zpow_neg, zpow_natCast, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hd_pos.le m))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hd.le)
    have hd_zpow_pos : 0 < ‖d ^ (-(m : ℤ))‖ := by
      rw [zpow_neg, zpow_natCast, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hd_pos.le m))]
      exact inv_pos.mpr (pow_pos hd_pos m)
    rw [hlhs] at hbound
    have hC_pos : 0 < C := pos_of_mul_pos_left
      ((mul_pos hc (pow_pos hα_pos m)).trans_le hbound) hd_zpow_pos.le
    have hle_C : c * α ^ m ≤ max C 0 :=
      (hbound.trans (mul_le_of_le_one_right hC_pos.le hd_zpow)).trans (le_max_left C 0)
    linarith [(div_lt_iff₀ hc).mp (hN₂ m ((le_max_right N₁ N₂).trans (le_max_left _ 1)))]

private theorem conv_geom_bound {a θ : ℝ} (ha : 0 ≤ a) (hdiff : 0 < θ - a) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, a ^ (n - 1 - j) * θ ^ j ≤ θ ^ n / (θ - a)
  | 0 => by simpa using div_nonneg zero_le_one hdiff.le
  | n + 1 => by
    have hstep : ∑ j ∈ Finset.range (n + 1), a ^ (n - j) * θ ^ j =
        a * (∑ j ∈ Finset.range n, a ^ (n - 1 - j) * θ ^ j) + θ ^ n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, ← pow_succ', show n - 1 - j + 1 = n - j by
        have := Finset.mem_range.mp hj; omega]
    calc ∑ j ∈ Finset.range (n + 1), a ^ (n + 1 - 1 - j) * θ ^ j
        = a * (∑ j ∈ Finset.range n, a ^ (n - 1 - j) * θ ^ j) + θ ^ n := hstep
      _ ≤ a * (θ ^ n / (θ - a)) + θ ^ n :=
          add_le_add_left (mul_le_mul_of_nonneg_left (conv_geom_bound ha hdiff n) ha) _
      _ = θ ^ (n + 1) / (θ - a) := by field_simp [hdiff.ne']; ring

private theorem linear_step_solution {E : ℕ → ℂ} {ζ : ℂ} :
    ∀ n : ℕ, E n = ζ ^ n * E 0 + ∑ j ∈ Finset.range n, ζ ^ (n - 1 - j) * (E (j + 1) - ζ * E j)
  | 0 => by simp
  | n + 1 => by
    have ih := linear_step_solution (E := E) (ζ := ζ) n
    have hsum : ∑ j ∈ Finset.range (n + 1), ζ ^ (n - j) * (E (j + 1) - ζ * E j) =
        ζ * (∑ j ∈ Finset.range n, ζ ^ (n - 1 - j) * (E (j + 1) - ζ * E j)) +
          (E (n + 1) - ζ * E n) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, ← pow_succ', show n - 1 - j + 1 = n - j by
        have := Finset.mem_range.mp hj; omega]
    change E (n + 1) = ζ ^ (n + 1) * E 0 +
      ∑ j ∈ Finset.range (n + 1), ζ ^ (n - j) * (E (j + 1) - ζ * E j)
    rw [hsum, pow_succ']; linear_combination ζ * ih

private theorem exists_exp_decay_of_monic_roots_lt_one :
    ∀ (r : ℕ) (P : ℂ[X]), P.Monic → P.natDegree = r →
      (∀ ζ : ℂ, P.IsRoot ζ → ‖ζ‖ < 1) →
      ∀ E : ℕ → ℂ, (∀ n : ℕ, ∑ m ∈ Finset.range (r + 1), P.coeff m * E (n + m) = 0) →
        ∃ C ≥ (0 : ℝ), ∃ d > (1 : ℝ), ∀ n : ℕ, ‖E n‖ ≤ C * d ^ (-(n : ℤ))
  | 0, P, hP_monic, hP_deg, _, E, hE => by
    refine ⟨0, le_rfl, 2, one_lt_two, fun n ↦ ?_⟩
    have hcoeff0 : P.coeff 0 = 1 := by
      rw [← hP_deg, Polynomial.coeff_natDegree, hP_monic.leadingCoeff]
    have hEn : E n = 0 := by simpa [hcoeff0] using hE n
    simp [hEn]
  | r + 1, P, hP_monic, hP_deg, hP_roots, E, hE => by
    have hdeg_pos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
      exact WithBot.coe_lt_coe.mpr (Nat.succ_pos r)
    obtain ⟨ζ, hζ_root⟩ := Complex.exists_root hdeg_pos
    have hζ_lt : ‖ζ‖ < 1 := hP_roots ζ hζ_root
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hζ_root
    have hQ_monic : Q.Monic := (Polynomial.monic_X_sub_C ζ).of_mul_monic_left (hPQ ▸ hP_monic)
    have hQ_deg : Q.natDegree = r := by
      have hmul_deg := congrArg Polynomial.natDegree hPQ
      rw [hP_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ζ) hQ_monic.ne_zero,
        Polynomial.natDegree_X_sub_C] at hmul_deg
      omega
    have hQ_roots : ∀ ξ : ℂ, Q.IsRoot ξ → ‖ξ‖ < 1 := fun ξ hξ ↦
      hP_roots ξ (by rw [Polynomial.IsRoot.def, hPQ, Polynomial.eval_mul, hξ.eq_zero, mul_zero])
    let E' : ℕ → ℂ := fun n ↦ E (n + 1) - ζ * E n
    have hE' : ∀ n : ℕ, ∑ m ∈ Finset.range (r + 1), Q.coeff m * E' (n + m) = 0 := by
      intro n
      have hQr1 : Q.coeff (r + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hs1 : ∑ m ∈ Finset.range (r + 1), Q.coeff m * E (n + m + 1) =
          ∑ m ∈ Finset.range (r + 2), (Polynomial.X * Q).coeff m * E (n + m) := by
        rw [Finset.sum_range_succ' _ (r + 1), Polynomial.coeff_X_mul_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.coeff_X_mul, add_assoc]
      have hs2 : ζ * (∑ m ∈ Finset.range (r + 1), Q.coeff m * E (n + m)) =
          ∑ m ∈ Finset.range (r + 2), (Polynomial.C ζ * Q).coeff m * E (n + m) := by
        rw [Finset.sum_range_succ _ (r + 1), Polynomial.coeff_C_mul, hQr1, mul_zero, zero_mul,
          add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc]
      calc ∑ m ∈ Finset.range (r + 1), Q.coeff m * E' (n + m)
          = (∑ m ∈ Finset.range (r + 1), Q.coeff m * E (n + m + 1)) -
              ζ * (∑ m ∈ Finset.range (r + 1), Q.coeff m * E (n + m)) := by
            simp only [E', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ m ∈ Finset.range (r + 2),
              ((Polynomial.X - Polynomial.C ζ) * Q).coeff m * E (n + m) := by
            rw [hs1, hs2, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [sub_mul, Polynomial.coeff_sub, sub_mul]
        _ = 0 := by rw [← hPQ]; exact hE n
    obtain ⟨C₁, hC₁, d₁, hd₁, hE'_bound⟩ :=
      exists_exp_decay_of_monic_roots_lt_one r Q hQ_monic hQ_deg hQ_roots E' hE'
    have hd₁_pos : 0 < d₁ := zero_lt_one.trans hd₁
    set ρ₁ : ℝ := max ‖ζ‖ d₁⁻¹
    have hρ₁_lt : ρ₁ < 1 := max_lt hζ_lt (inv_lt_one_of_one_lt₀ hd₁)
    set θ : ℝ := (ρ₁ + 1) / 2 with hθ_def
    have hζ_lt_θ : ‖ζ‖ < θ := by linarith [hθ_def, le_max_left ‖ζ‖ d₁⁻¹]
    have hd₁_le_θ : d₁⁻¹ ≤ θ := by linarith [hθ_def, le_max_right ‖ζ‖ d₁⁻¹]
    have hθ_pos : 0 < θ := (norm_nonneg ζ).trans_lt hζ_lt_θ
    have hθ_lt : θ < 1 := by linarith [hθ_def]
    have hdiff_pos : 0 < θ - ‖ζ‖ := sub_pos.mpr hζ_lt_θ
    refine ⟨‖E 0‖ + C₁ / (θ - ‖ζ‖), by positivity, θ⁻¹, (one_lt_inv₀ hθ_pos).mpr hθ_lt, fun n ↦ ?_⟩
    have hzpow_θ : (θ⁻¹) ^ (-(n : ℤ)) = θ ^ n := by rw [zpow_neg, zpow_natCast, ← inv_pow, inv_inv]
    rw [hzpow_θ, linear_step_solution (E := E) (ζ := ζ) n]
    calc ‖ζ ^ n * E 0 + ∑ j ∈ Finset.range n, ζ ^ (n - 1 - j) * E' j‖
        ≤ ‖ζ ^ n * E 0‖ + ‖∑ j ∈ Finset.range n, ζ ^ (n - 1 - j) * E' j‖ := norm_add_le _ _
      _ ≤ ‖ζ‖ ^ n * ‖E 0‖ + ∑ j ∈ Finset.range n, ‖ζ‖ ^ (n - 1 - j) * ‖E' j‖ := by
          refine add_le_add (by rw [norm_mul, norm_pow]) ?_
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ θ ^ n * ‖E 0‖ + ∑ j ∈ Finset.range n, ‖ζ‖ ^ (n - 1 - j) * (C₁ * θ ^ j) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg ζ) hζ_lt_θ.le n)
              (norm_nonneg _))
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (pow_nonneg (norm_nonneg ζ) _))
          calc ‖E' j‖ ≤ C₁ * d₁ ^ (-(j : ℤ)) := hE'_bound j
            _ = C₁ * (d₁⁻¹) ^ j := by rw [zpow_neg, zpow_natCast, inv_pow]
            _ ≤ C₁ * θ ^ j := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (inv_nonneg.mpr hd₁_pos.le) hd₁_le_θ j) hC₁
      _ = θ ^ n * ‖E 0‖ + C₁ * ∑ j ∈ Finset.range n, ‖ζ‖ ^ (n - 1 - j) * θ ^ j := by
          rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ θ ^ n * ‖E 0‖ + C₁ * (θ ^ n / (θ - ‖ζ‖)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (conv_geom_bound (norm_nonneg ζ) hdiff_pos n) hC₁)
      _ = (‖E 0‖ + C₁ / (θ - ‖ζ‖)) * θ ^ n := by ring

private theorem quotient_weighted_shift_eq {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {u : ℕ → ℝ}
    (hrec : ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) * u (n - i)) (n : ℕ) :
    ∑ m ∈ Finset.range k, (kHoradamQuotientPoly k q).coeff m * u (n + 1 + m) =
      kHoradamConst k q *
        ∑ m ∈ Finset.range k, (kHoradamQuotientPoly k q).coeff m * u (n + m) := by
  set h : ℝ[X] := kHoradamQuotientPoly k q
  set α : ℝ := kHoradamConst k q
  set f : ℝ[X] := kHoradamCharPoly k (fun i ↦ (q i : ℝ))
  have hhk : h.coeff k = 0 := by rw [coeff_kHoradamQuotientPoly]; simp
  have hs1 : ∑ m ∈ Finset.range k, h.coeff m * u (n + 1 + m) =
      ∑ j ∈ Finset.range (k + 1), (Polynomial.X * h).coeff j * u (n + j) := by
    rw [Finset.sum_range_succ' _ k, Polynomial.coeff_X_mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Polynomial.coeff_X_mul, show n + 1 + m = n + (m + 1) by omega]
  have hs2 : α * (∑ m ∈ Finset.range k, h.coeff m * u (n + m)) =
      ∑ j ∈ Finset.range (k + 1), (Polynomial.C α * h).coeff j * u (n + j) := by
    rw [Finset.sum_range_succ _ k, Polynomial.coeff_C_mul, hhk, mul_zero, zero_mul, add_zero,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc]
  have hdiff : (∑ m ∈ Finset.range k, h.coeff m * u (n + 1 + m)) -
      α * (∑ m ∈ Finset.range k, h.coeff m * u (n + m)) =
      ∑ j ∈ Finset.range (k + 1), f.coeff j * u (n + j) := by
    have hfac : (Polynomial.X - Polynomial.C α) * h = f :=
      X_sub_C_kHoradamConst_mul_kHoradamQuotientPoly hk hq
    rw [hs1, hs2, ← Finset.sum_sub_distrib, ← hfac]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_mul, Polynomial.coeff_sub, sub_mul]
  have hf_sum : ∑ j ∈ Finset.range (k + 1), f.coeff j * u (n + j) = 0 := by
    rw [Finset.sum_range_succ, coeff_kHoradamCharPoly_self, one_mul]
    have hrev : ∑ j ∈ Finset.range k, f.coeff j * u (n + j) =
        -∑ i ∈ Finset.Icc 1 k, (q i : ℝ) * u (n + k - i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · exact fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
      · intro i hi
        have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
        exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjk := Finset.mem_range.mp hj
        rw [coeff_kHoradamCharPoly_of_lt hjk, neg_mul, show n + k - (k - j) = n + j by omega]
    rw [hrev, ← hrec (n + k) (Nat.le_add_left k n), neg_add_cancel]
  exact sub_eq_zero.mp (hdiff.trans hf_sum)

/-- Real-sequence uniform exponential bound for order-`k` Horadam recurrences (`2 ≤ k`, antitone
positive weights): any solution `u : ℕ → ℝ` with nonnegative initial values not all zero satisfies
`|u n - c * (kHoradamConst k q) ^ n| ≤ C * d ^ (-(n : ℤ))` for some `c > 0`, `d > 1`, `C ≥ 0`. -/
theorem exists_pos_exp_bound_of_kHoradam_rec_real {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {u : ℕ → ℝ}
    (hrec : ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) * u (n - i))
    (hnonneg : ∀ i < k, 0 ≤ u i) (hpos : ∃ i < k, 0 < u i) :
    ∃ c > (0 : ℝ), ∃ d > (1 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ n : ℕ, |u n - c * (kHoradamConst k q) ^ n| ≤ C * d ^ (-(n : ℤ)) := by
  set h : ℝ[X] := kHoradamQuotientPoly k q
  set α : ℝ := kHoradamConst k q
  have hα_pos : 0 < α := kHoradamConst_pos hk hq
  let w : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range k, h.coeff m * u (n + m)
  have hw_step : ∀ n : ℕ, w n = w 0 * α ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      change ∑ m ∈ Finset.range k, h.coeff m * u (n + 1 + m) = w 0 * α ^ (n + 1)
      rw [quotient_weighted_shift_eq hk hq hrec n]
      change α * w n = w 0 * α ^ (n + 1)
      rw [ih, pow_succ]; ring
  obtain ⟨i₀, hi₀, hui₀⟩ := hpos
  have hw0_pos : 0 < w 0 := by
    refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨i₀, Finset.mem_range.mpr hi₀, ?_⟩
    · have hmk := Finset.mem_range.mp hm
      exact mul_nonneg (coeff_kHoradamQuotientPoly_pos hk hq hmk).le (by simpa using hnonneg m hmk)
    · simpa using mul_pos (coeff_kHoradamQuotientPoly_pos hk hq hi₀) hui₀
  have h_eval_pos : 0 < h.eval α := eval_kHoradamQuotientPoly_pos hk hq hα_pos
  set c : ℝ := w 0 / h.eval α
  have hc_pos : 0 < c := div_pos hw0_pos h_eval_pos
  have h_eval_eq : h.eval α = ∑ m ∈ Finset.range k, h.coeff m * α ^ m :=
    Polynomial.eval_eq_sum_range' (by rw [natDegree_kHoradamQuotientPoly hk hq]; omega) _
  let e : ℕ → ℝ := fun n ↦ u n - c * α ^ n
  have he_ann : ∀ n : ℕ, ∑ m ∈ Finset.range k, h.coeff m * e (n + m) = 0 := by
    intro n
    have hpow_sum : ∑ m ∈ Finset.range k, h.coeff m * (c * α ^ (n + m)) =
        c * α ^ n * h.eval α := by
      rw [h_eval_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
    have hc_mul : c * α ^ n * h.eval α = w 0 * α ^ n := by
      dsimp [c]; field_simp [h_eval_pos.ne']
    calc ∑ m ∈ Finset.range k, h.coeff m * e (n + m)
        = w n - ∑ m ∈ Finset.range k, h.coeff m * (c * α ^ (n + m)) := by
          simp only [w, e, mul_sub, Finset.sum_sub_distrib]
      _ = w 0 * α ^ n - w 0 * α ^ n := by rw [hw_step n, hpow_sum, hc_mul]
      _ = 0 := sub_self _
  set hℂ : ℂ[X] := h.map (algebraMap ℝ ℂ)
  have hhℂ_monic : hℂ.Monic := (monic_kHoradamQuotientPoly hk hq).map (algebraMap ℝ ℂ)
  have hhℂ_deg : hℂ.natDegree = k - 1 := by
    rw [(monic_kHoradamQuotientPoly hk hq).natDegree_map, natDegree_kHoradamQuotientPoly hk hq]
  have hhℂ_roots : ∀ ζ : ℂ, hℂ.IsRoot ζ → ‖ζ‖ < 1 := fun ζ hζ ↦
    norm_lt_one_of_aeval_kHoradamQuotientPoly hk hq
      (by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hζ.eq_zero)
  have heℂ_ann : ∀ n : ℕ, ∑ m ∈ Finset.range (k - 1 + 1), hℂ.coeff m * (e (n + m) : ℂ) = 0 := by
    intro n; rw [show k - 1 + 1 = k by omega]
    simpa [hℂ, map_sum] using congrArg (algebraMap ℝ ℂ) (he_ann n)
  obtain ⟨C, hC, d, hd, hbound⟩ := exists_exp_decay_of_monic_roots_lt_one (k - 1) hℂ
    hhℂ_monic hhℂ_deg hhℂ_roots (fun n ↦ (e n : ℂ)) heℂ_ann
  refine ⟨c, hc_pos, d, hd, C, hC, fun n ↦ ?_⟩
  have hb := hbound n
  rw [Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- Uniform exponential bound for integer sequences satisfying the order-`k` Horadam recurrence for
all `n ≥ k` under `2 ≤ k`, `IsAntitonePosWeights k q`, and nonnegative initial values not all zero.
-/
theorem exists_pos_exp_bound_of_kHoradam_rec {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {u : ℕ → ℤ}
    (hrec : ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, (q i : ℤ) * u (n - i))
    (hnonneg : ∀ i < k, 0 ≤ u i) (hne : ∃ i < k, u i ≠ 0) :
    ∃ c > (0 : ℝ), ∃ d > (1 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ n : ℕ, |(u n : ℝ) - c * (kHoradamConst k q) ^ n| ≤ C * d ^ (-(n : ℤ)) := by
  have hrec_real : ∀ n, k ≤ n → (u n : ℝ) = ∑ i ∈ Finset.Icc 1 k, (q i : ℝ) * (u (n - i) : ℝ) :=
    fun n hn ↦ by simpa using congrArg (Int.cast (R := ℝ)) (hrec n hn)
  obtain ⟨i₀, hi₀, hne₀⟩ := hne
  have hpos₀ : 0 < (u i₀ : ℝ) := by exact_mod_cast lt_of_le_of_ne (hnonneg i₀ hi₀) hne₀.symm
  exact exists_pos_exp_bound_of_kHoradam_rec_real hk hq hrec_real
    (fun i hi ↦ by exact_mod_cast hnonneg i hi) ⟨i₀, hi₀, hpos₀⟩

/-- Asymptotic expansion `u n = c * (kHoradamConst k q) ^ n + O(d ^ (-n))` (`c > 0`, `d > 1`) for
any integer sequence solving the order-`k` Horadam recurrence for all `n ≥ k` under `2 ≤ k`,
`IsAntitonePosWeights k q`, and nonnegative initial values not all zero. -/
theorem exists_pos_asymptotic_of_kHoradam_rec {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) {u : ℕ → ℤ}
    (hrec : ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, (q i : ℤ) * u (n - i))
    (hnonneg : ∀ i < k, 0 ≤ u i) (hne : ∃ i < k, u i ≠ 0) :
    ∃ c > (0 : ℝ), ∃ d > (1 : ℝ),
      (fun n : ℕ ↦ (u n : ℝ) - c * (kHoradamConst k q) ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ d ^ (-(n : ℤ))) := by
  obtain ⟨c, hc, d, hd, C, _, hbound⟩ :=
    exists_pos_exp_bound_of_kHoradam_rec hk hq hrec hnonneg hne
  have hd_pos : 0 < d := zero_lt_one.trans hd
  refine ⟨c, hc, d, hd, Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg hd_pos.le _)]
  exact hbound n

/-! ### Ratio convergence for `kHoradam`, `kHoradamLike`, `kGenFib`, and `kGenFibLike` -/

private theorem tendsto_ratio_of_isBigO {u : ℕ → ℝ} {c α d : ℝ} (hc : 0 < c) (hα : 1 < α)
    (hd : 1 < d)
    (hO : (fun n : ℕ ↦ u n - c * α ^ n) =O[Filter.atTop] (fun n : ℕ ↦ d ^ (-(n : ℤ)))) :
    Filter.Tendsto (fun n : ℕ ↦ u n / u (n - 1)) Filter.atTop (nhds α) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hdα_gt : 1 < d * α := one_lt_mul_of_lt_of_le hd hα.le
  have hdα_pos : 0 < d * α := zero_lt_one.trans hdα_gt
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hO
  set C' : ℝ := max C 0
  have herr_zero : Filter.Tendsto (fun n : ℕ ↦ (u n - c * α ^ n) / α ^ n)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hgeom : Filter.Tendsto (fun n : ℕ ↦ C' * ((d * α)⁻¹) ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hdα_pos.le)
          (inv_lt_one_of_one_lt₀ hdα_gt)).const_mul C'
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgeom
    refine hC_ev.mono fun n hn ↦ ?_
    have hnorm_d : ‖d ^ (-(n : ℤ))‖ = (d⁻¹) ^ n := by
      rw [Real.norm_of_nonneg (zpow_pos hd_pos _).le, zpow_neg, zpow_natCast, inv_pow]
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg hα_pos.le n)]
    calc ‖u n - c * α ^ n‖ / α ^ n
        ≤ (C * ‖d ^ (-(n : ℤ))‖) / α ^ n := div_le_div_of_nonneg_right hn (pow_nonneg hα_pos.le n)
      _ ≤ (C' * (d⁻¹) ^ n) / α ^ n := by
          rw [hnorm_d]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (inv_nonneg.mpr hd_pos.le) n))
            (pow_nonneg hα_pos.le n)
      _ = C' * ((d * α)⁻¹) ^ n := by
          rw [mul_div_assoc, ← div_pow]
          congr 2; field_simp [hd_pos.ne', hα_pos.ne']
  have hdiv_pow : Filter.Tendsto (fun n : ℕ ↦ u n / α ^ n) Filter.atTop (nhds c) := by
    have hcongr : (fun n : ℕ ↦ (u n - c * α ^ n) / α ^ n + c) = fun n : ℕ ↦ u n / α ^ n := by
      ext n; field_simp [pow_ne_zero n hα_pos.ne']; ring
    simpa only [zero_add, hcongr] using herr_zero.add_const c
  have hdiv_succ : Filter.Tendsto (fun n : ℕ ↦ u (n + 1) / α ^ n) Filter.atTop (nhds (c * α)) := by
    refine (((Filter.tendsto_add_atTop_iff_nat 1).mpr hdiv_pow).mul_const α).congr fun n ↦ ?_
    rw [pow_succ]; field_simp [pow_ne_zero n hα_pos.ne', hα_pos.ne']
  have hquot := hdiv_succ.div hdiv_pow hc.ne'
  rw [mul_div_cancel_left₀ α hc.ne'] at hquot
  have hsucc_ratio : Filter.Tendsto (fun n : ℕ ↦ u (n + 1) / u n) Filter.atTop (nhds α) := by
    refine hquot.congr' ((hdiv_pow.eventually_ne hc.ne').mono fun n hn ↦ ?_)
    have hun : u n ≠ 0 := fun h0 ↦ hn (by simp [h0])
    dsimp only [Pi.div_apply]
    field_simp [pow_ne_zero n hα_pos.ne', hun]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp (by simpa using hsucc_ratio)

/-- Dominant-root exponential asymptotic expansion for `kHoradam k q` under `2 ≤ k` and
`IsAntitonePosWeights k q`. -/
theorem exists_pos_asymptotic_kHoradam {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    ∃ c > (0 : ℝ), ∃ d > (1 : ℝ),
      (fun n : ℕ ↦ (↑(kHoradam k q n) : ℝ) - c * (kHoradamConst k q) ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ d ^ (-(n : ℤ))) := by
  let u : ℕ → ℤ := fun n ↦ ↑(kHoradam k q n)
  have hrec : ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, (q i : ℤ) * u (n - i) := fun n hn ↦ by
    simpa [u] using congrArg (Nat.cast (R := ℤ)) (kHoradam_rec (by omega : 1 ≤ k) hn)
  have hne : ∃ i < k, u i ≠ 0 :=
    ⟨k - 1, by omega, by simp [u, kHoradam_pred (by omega : 1 ≤ k)]⟩
  simpa [u] using
    exists_pos_asymptotic_of_kHoradam_rec hk hq hrec (fun _ _ ↦ by simp [u]) hne

/-- Consecutive terms of `kHoradam k q` have asymptotic ratio `kHoradamConst k q` (`2 ≤ k`,
antitone positive weights). -/
theorem tendsto_kHoradam_ratio {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    Filter.Tendsto (fun n : ℕ ↦ (↑(kHoradam k q n) : ℝ) / (↑(kHoradam k q (n - 1)) : ℝ))
      Filter.atTop (nhds (kHoradamConst k q)) := by
  obtain ⟨c, hc, d, hd, hO⟩ := exists_pos_asymptotic_kHoradam hk hq
  exact tendsto_ratio_of_isBigO hc (one_lt_kHoradamConst hk hq) hd hO

/-- Combined asymptotic expansion and consecutive-term ratio convergence for `kHoradam k q` under
`2 ≤ k` and `IsAntitonePosWeights k q`. -/
theorem kHoradam_asymptotic_and_tendsto_ratio {k : ℕ} {q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) :
    (∃ c > (0 : ℝ), ∃ d > (1 : ℝ),
      (fun n : ℕ ↦ (↑(kHoradam k q n) : ℝ) - c * (kHoradamConst k q) ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ d ^ (-(n : ℤ)))) ∧
      Filter.Tendsto (fun n : ℕ ↦ (↑(kHoradam k q n) : ℝ) / (↑(kHoradam k q (n - 1)) : ℝ))
        Filter.atTop (nhds (kHoradamConst k q)) :=
  ⟨exists_pos_asymptotic_kHoradam hk hq, tendsto_kHoradam_ratio hk hq⟩

/-- Every `ℕ`-valued `k`-Horadam-like sequence `V` (`2 ≤ k`, `IsAntitonePosWeights k q`) admits an
exponential asymptotic expansion `V n = c * (kHoradamConst k q) ^ n + O(d ^ (-n))` (`c > 0`,
`d > 1`). -/
theorem IsKHoradamLike.exists_pos_asymptotic {k : ℕ} {q V : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) (hV : IsKHoradamLike k q V) :
    ∃ c > (0 : ℝ), ∃ d > (1 : ℝ),
      (fun n : ℕ ↦ (V n : ℝ) - c * (kHoradamConst k q) ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ d ^ (-(n : ℤ))) := by
  let u : ℕ → ℤ := fun n ↦ (V n : ℤ)
  have hrec : ∀ n, k ≤ n → u n = ∑ i ∈ Finset.Icc 1 k, (q i : ℤ) * u (n - i) := fun n hn ↦ by
    simpa [u] using congrArg (Nat.cast (R := ℤ)) (hV.rec_eq hn)
  obtain ⟨i₀, hi₀, hne₀⟩ := hV.exists_lt_ne_zero
  simpa [u] using exists_pos_asymptotic_of_kHoradam_rec hk hq hrec (fun _ _ ↦ by simp [u])
    ⟨i₀, hi₀, Nat.cast_ne_zero.mpr hne₀⟩

/-- For any `ℕ`-valued `k`-Horadam-like sequence `V` under `2 ≤ k` and `IsAntitonePosWeights k q`,
the consecutive-term ratio `V n / V (n - 1)` converges to `kHoradamConst k q`. -/
theorem IsKHoradamLike.tendsto_ratio {k : ℕ} {q V : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) (hV : IsKHoradamLike k q V) :
    Filter.Tendsto (fun n : ℕ ↦ (V n : ℝ) / (V (n - 1) : ℝ))
      Filter.atTop (nhds (kHoradamConst k q)) := by
  obtain ⟨c, hc, d, hd, hO⟩ := hV.exists_pos_asymptotic hk hq
  exact tendsto_ratio_of_isBigO hc (one_lt_kHoradamConst hk hq) hd hO

/-- Consecutive terms of `kHoradamLike k a q` (`2 ≤ k`, `IsAntitonePosWeights k q`, nonzero initial
window) have asymptotic ratio `kHoradamConst k q`. -/
theorem tendsto_kHoradamLike_ratio {k : ℕ} {a q : ℕ → ℕ} (hk : 2 ≤ k)
    (hq : IsAntitonePosWeights k q) (ha : ∃ i < k, a i ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ (↑(kHoradamLike k a q n) : ℝ) / (↑(kHoradamLike k a q (n - 1)) : ℝ))
      Filter.atTop (nhds (kHoradamConst k q)) :=
  (isKHoradamLike_kHoradamLike ha).tendsto_ratio hk hq

/-- Dominant-root exponential asymptotic expansion for the `k`-generalized Fibonacci sequence
`kGenFib k` (`2 ≤ k`). -/
theorem exists_pos_asymptotic_kGenFib {k : ℕ} (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ), ∃ d > (1 : ℝ),
      (fun n : ℕ ↦ (kGenFib k n : ℝ) - c * (kFibConst k) ^ n) =O[Filter.atTop]
        (fun n : ℕ ↦ d ^ (-(n : ℤ))) := by
  simpa [kHoradam_ones_nat, kFibConst_def] using
    exists_pos_asymptotic_kHoradam hk (isAntitonePosWeights_ones k)

/-- Consecutive terms of the `k`-generalized Fibonacci sequence `kGenFib k` (`2 ≤ k`) have
asymptotic ratio `kFibConst k`. -/
theorem tendsto_kGenFib_ratio {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (kGenFib k n : ℝ) / (kGenFib k (n - 1) : ℝ))
      Filter.atTop (nhds (kFibConst k)) := by
  simpa [kHoradam_ones_nat, kFibConst_def] using
    tendsto_kHoradam_ratio hk (isAntitonePosWeights_ones k)

/-- For any `ℕ`-valued `k`-generalized Fibonacci-like sequence `G` (`2 ≤ k`), the consecutive-term
ratio `G n / G (n - 1)` converges to `kFibConst k`. -/
theorem IsKGenFibLike.tendsto_ratio {k : ℕ} {G : ℕ → ℕ} (hk : 2 ≤ k) (hG : IsKGenFibLike k G) :
    Filter.Tendsto (fun n : ℕ ↦ (G n : ℝ) / (G (n - 1) : ℝ))
      Filter.atTop (nhds (kFibConst k)) := by
  rw [← isKHoradamLike_ones_iff] at hG
  simpa [kFibConst_def] using hG.tendsto_ratio hk (isAntitonePosWeights_ones k)

/-- Consecutive terms of `kGenFibLike k g` (`2 ≤ k`, nonzero initial window) have asymptotic ratio
`kFibConst k`. -/
theorem tendsto_kGenFibLike_ratio {k : ℕ} {g : ℕ → ℕ} (hk : 2 ≤ k) (hg : ∃ i < k, g i ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (↑(kGenFibLike k g n) : ℝ) / (↑(kGenFibLike k g (n - 1)) : ℝ))
      Filter.atTop (nhds (kFibConst k)) :=
  (isKGenFibLike_kGenFibLike hg).tendsto_ratio hk

/-! ### Asymptotics and monotonicity of the `k`-nacci constants `kFibConst` -/

/-- Two-sided enclosure `1 < kFibConst k ∧ kFibConst k < 2` for all `2 ≤ k`. -/
theorem one_lt_kFibConst_and_lt_two {k : ℕ} (hk : 2 ≤ k) :
    1 < kFibConst k ∧ kFibConst k < 2 :=
  ⟨one_lt_kFibConst hk, kFibConst_lt_two hk⟩

/-- At order `k = 2`, the `k`-nacci constant `kFibConst 2` equals the golden ratio `φ`. -/
theorem kFibConst_two_eq_goldenRatio : kFibConst 2 = Real.goldenRatio := by
  symm
  refine eq_kFibConst_of_pos_of_isRoot Real.goldenRatio_pos ?_
  rw [Polynomial.IsRoot.def, eval_kFibCharPoly, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  norm_num [Real.goldenRatio_sq]

/-- The `k`-nacci constants are strictly increasing in the order `k` on `{k : ℕ | 2 ≤ k}`. -/
theorem strictMonoOn_kFibConst {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k) :
    kFibConst j < kFibConst k := by
  have hxj_pos : 0 < kFibConst j := kFibConst_pos hj
  have hxk_pos : 0 < kFibConst k := kFibConst_pos (by omega)
  have hsum_j : ∑ i ∈ Finset.Icc 1 j, (1 : ℝ) / (kFibConst j) ^ i = 1 := by
    simpa [kFibConst_def] using sum_div_pow_kHoradamConst hj (isAntitonePosWeights_ones j)
  have hsum_k : ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (kFibConst k) ^ i = 1 := by
    simpa [kFibConst_def] using
      sum_div_pow_kHoradamConst (by omega : 2 ≤ k) (isAntitonePosWeights_ones k)
  have hlt_sum : 1 < ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (kFibConst j) ^ i := by
    have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right hjk.le
    have hk_mem : k ∈ Finset.Icc 1 k \ Finset.Icc 1 j :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        fun hm ↦ absurd (Finset.mem_Icc.mp hm).2 (not_le.mpr hjk)⟩
    have hpos_diff : 0 < ∑ i ∈ Finset.Icc 1 k \ Finset.Icc 1 j, (1 : ℝ) / (kFibConst j) ^ i :=
      lt_of_lt_of_le (div_pos one_pos (pow_pos hxj_pos k))
        (Finset.single_le_sum (fun i _ ↦ div_nonneg zero_le_one (pow_nonneg hxj_pos.le i)) hk_mem)
    have hsplit := Finset.sum_sdiff hsub (f := fun i ↦ (1 : ℝ) / (kFibConst j) ^ i)
    linarith
  by_contra! hle
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (kFibConst j) ^ i ≤
      ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / (kFibConst k) ^ i :=
    Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left zero_le_one
      (pow_pos hxk_pos i) (pow_le_pow_left₀ hxk_pos.le hle i)
  linarith

/-- As the recurrence order `k → ∞`, the `k`-nacci constant `kFibConst k` converges to `2`. -/
theorem tendsto_kFibConst_atTop : Filter.Tendsto kFibConst Filter.atTop (nhds 2) := by
  have hφ_gt : 1 < kFibConst 2 := one_lt_kFibConst le_rfl
  have hφ_pos : 0 < kFibConst 2 := zero_lt_one.trans hφ_gt
  have hlo_tendsto : Filter.Tendsto (fun k : ℕ ↦ 2 - ((kFibConst 2)⁻¹) ^ k)
      Filter.atTop (nhds 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hφ_pos.le)
        (inv_lt_one_of_one_lt₀ hφ_gt))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tendsto tendsto_const_nhds ?_ ?_
  · refine (Filter.eventually_ge_atTop 2).mono fun k hk ↦ ?_
    have hk_le : kFibConst 2 ≤ kFibConst k := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · exact (strictMonoOn_kFibConst le_rfl hlt).le
    have hk_pos : 0 < kFibConst k := kFibConst_pos hk
    have heq : 2 - kFibConst k = ((kFibConst k)⁻¹) ^ k := by
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_right (kFibConst_pow_mul_two_sub_eq_one hk)
    have hpow_le : ((kFibConst k)⁻¹) ^ k ≤ ((kFibConst 2)⁻¹) ^ k :=
      pow_le_pow_left₀ (inv_nonneg.mpr hk_pos.le) (inv_anti₀ hφ_pos hk_le) k
    linarith
  · exact (Filter.eventually_ge_atTop 2).mono fun k hk ↦ (kFibConst_lt_two hk).le

/-! ### Concrete weighted order-`3` Horadam-like verification -/

/-- Concrete intended-domain verification on a non-constant weighted order-`3` Horadam-like system
(`q_1 = 3 > q_2 = 2 > q_3 = 1`, `a = (2, 0, 5)`): all hypotheses hold jointly, the dominant root
satisfies `7 / 2 < kHoradamConst 3 q < 4`, and consecutive ratios converge to `kHoradamConst 3 q`.
-/
theorem kHoradamLike_three_weighted_example :
    let q : ℕ → ℕ := fun i ↦ if i = 1 then 3 else if i = 2 then 2 else 1
    let a : ℕ → ℕ := fun i ↦ if i = 0 then 2 else if i = 1 then 0 else 5
    IsAntitonePosWeights 3 q ∧
      IsKHoradamLike 3 q (kHoradamLike 3 a q) ∧
      (7 : ℝ) / 2 < kHoradamConst 3 q ∧
      kHoradamConst 3 q < 4 ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (↑(kHoradamLike 3 a q n) : ℝ) / (↑(kHoradamLike 3 a q (n - 1)) : ℝ))
        Filter.atTop (nhds (kHoradamConst 3 q)) := by
  intro q a
  have hq : IsAntitonePosWeights 3 q := by
    rw [isAntitonePosWeights_iff]
    intro i j hi1 hij hjk; dsimp [q]; split_ifs <;> omega
  have ha : ∃ i < 3, a i ≠ 0 := ⟨0, by omega, by simp [a]⟩
  have hlt4 : kHoradamConst 3 q < 4 := by
    have h := kHoradamConst_lt (by omega : 2 ≤ 3) hq
    norm_num [q] at h; exact h
  have hgt_half : (7 : ℝ) / 2 < kHoradamConst 3 q := by
    set f : ℝ[X] := kHoradamCharPoly 3 (fun i ↦ (q i : ℝ))
    have heval_neg : f.eval ((7 : ℝ) / 2) < 0 := by
      rw [eval_kHoradamCharPoly (R := ℝ), show Finset.Icc 1 3 = {1, 2, 3} by decide]
      norm_num [q]
    have heval_pos : 0 < f.eval ((q 1 : ℝ) + 1) :=
      eval_kHoradamCharPoly_q_one_add_one_pos (by omega : 2 ≤ 3) hq
    obtain ⟨α, hα_mem, hα_eval⟩ := intermediate_value_Ioo
      (by norm_num [q] : (7 : ℝ) / 2 ≤ (q 1 : ℝ) + 1) f.continuous.continuousOn
      ⟨heval_neg, heval_pos⟩
    have hα_pos : 0 < α := (by norm_num : (0 : ℝ) < 7 / 2).trans hα_mem.1
    rw [← eq_kHoradamConst_of_pos_of_isRoot hα_pos hα_eval]
    exact hα_mem.1
  exact ⟨hq, isKHoradamLike_kHoradamLike ha, hgt_half, hlt4,
    tendsto_kHoradamLike_ratio (by omega) hq ha⟩

end Papers.arxiv_1503_05305
