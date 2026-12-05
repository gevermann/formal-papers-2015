module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Pavel Pudlák, Neil Thapen,
   "The Space Complexity of Cutting Planes Refutations", lipics-ccc-2015-433, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2015.433. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2015_433.SpaceUpperBoundHelpers

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Lemma 3.2 and the Space-5 $\mathrm{CT}_n$ Refutation Engine

Formalization of Lemma 3.2 and Claims 1–3 of Galesi, Pudlák, and Thapen (CCC 2015),
*The Space Complexity of Cutting Planes Refutations*:

* Lexicographic threshold inequalities `lexIneq` ($T_a$), binary-expansion assignments
  `natToAssign`, and auxiliary clause inequalities `mIneq` ($M_a$) and `lIneq` ($L_a^k$).
* **Lemma 3.2, Claims 1–3** (`lemma_3_2_claim1_from_I`, `lemma_3_2_claim2`,
  `lemma_3_2_claim3_trace`, `lemma_3_2_claim_1`, `lemma_3_2_claim_2`, `lemma_3_2_claim_3`).
* Master space-5 refutation engine (`refute_from_ct_traces`) reducing any family with space-3
  derivations of all $\mathrm{CT}_n$ clauses to a space-5 refutation with explicit coefficient and
  RHS bounds.
* **Lemma 3.2** (`lemma_3_2_bounded`, `lemma_3_2`): refuting $\mathrm{CT}_n$ in inequality
  space 5, with coefficient bound $2^{n+1}$ and right-hand side bound $2^{n+2} + n + 1$.
-/

public section

namespace Papers.lipics_ccc_2015_433

open ProofComplexity.CuttingPlanes PropositionalResolution

/-! ### 3. Definitions and Claims 1–3 for Lemma 3.2 ($\mathrm{CT}_n$ in Space 5) -/

section Lemma32

/-- Lexicographic threshold inequality $T_a : \sum_{i < n} 2^i x_i \ge a$. -/
noncomputable def lexIneq (n a : ℕ) : LinIneq (Fin n) :=
  ⟨∑ i : Fin n, Finsupp.single i ((2 : ℤ) ^ (i : ℕ)), (a : ℤ)⟩

/-- Binary expansion assignment: `natToAssign n a i` is the `i`-th bit $(a)_i$ of `a`. -/
def natToAssign (n a : ℕ) : Fin n → Bool :=
  fun i ↦ Nat.testBit a i

/-- The inequality $M_a : \sum_{i \in Z} x_i \ge 1$ where $Z = \{i < n : (a)_i = 0\}$. -/
noncomputable def mIneq (n a : ℕ) : LinIneq (Fin n) :=
  clauseToLinIneq (Finset.univ.filter fun i : Fin n ↦ !natToAssign n a i) ∅

/-- The inequality $L_a^k : x_k + \sum_{i > k,\, i \in Z} x_i \ge 1$. -/
noncomputable def lIneq (n a : ℕ) (k : Fin n) : LinIneq (Fin n) :=
  clauseToLinIneq
    (insert k (Finset.univ.filter fun i : Fin n ↦ k < i ∧ !natToAssign n a i)) ∅

private lemma lexIneq_coeff (n a : ℕ) (i : Fin n) :
    (lexIneq n a).coeff i = (2 : ℤ) ^ (i : ℕ) := by
  simp [lexIneq, finset_sum_single_apply]

private lemma lexIneq_rhs (n a : ℕ) : (lexIneq n a).rhs = (a : ℤ) := rfl

private lemma cast_two_pow_sub_one (k : ℕ) :
    ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private lemma sum_pow_two_lt (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 : ℕ) ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private lemma sum_pow_two_lt_int (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 : ℤ) ^ i = (2 : ℤ) ^ k - 1 := by
  have h := sum_pow_two_lt k
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  zify [h1] at h
  exact h

private lemma sum_pow_two_fin_lt {n : ℕ} (k : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < k), (2 : ℤ) ^ (i : ℕ) =
      (2 : ℤ) ^ (k : ℕ) - 1 := by
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < k), (2 : ℤ) ^ (i : ℕ) =
      ∑ j ∈ Finset.range (k : ℕ), (2 : ℤ) ^ j := by
    refine Finset.sum_nbij (fun i : Fin n ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨⟨j, hj.trans k.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact hj
    · intro i _; rfl
  rw [hbij, sum_pow_two_lt_int]

private lemma binary_expansion_nat (n : ℕ) : ∀ a < 2 ^ n,
    ∑ i : Fin n, (if Nat.testBit a i then 2 ^ (i : ℕ) else 0) = a := by
  induction n with
  | zero =>
    intro a ha
    have : a = 0 := by omega
    simp [this]
  | succ n ih =>
    intro a ha
    rw [Fin.sum_univ_succ]
    have hdiv : a / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hih := ih (a / 2) hdiv
    have hshift :
        ∑ i : Fin n, (if Nat.testBit a (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
          2 * ∑ i : Fin n, (if Nat.testBit (a / 2) i then 2 ^ (i : ℕ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ]
      split_ifs <;> ring
    rw [hshift, hih]
    have h0 : Nat.testBit a 0 = (a % 2 == 1) := by
      rw [Nat.testBit_zero]; cases Nat.mod_two_eq_zero_or_one a with
      | inl h => simp [h]
      | inr h => simp [h]
    simp only [Fin.val_zero, pow_zero, h0]
    cases hmod : a % 2 with
    | zero => simp; omega
    | succ r =>
      have hr : r = 0 := by omega
      subst hr; simp; omega

private lemma sum_filter_pow_two_eq {n a : ℕ} (ha : a < 2 ^ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ natToAssign n a i = true), (2 : ℤ) ^ (i : ℕ) =
      (a : ℤ) := by
  have hnat := binary_expansion_nat n a ha
  have hrew : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ natToAssign n a i = true),
      (2 : ℕ) ^ (i : ℕ) = a := by
    rw [Finset.sum_filter]
    exact hnat
  exact_mod_cast hrew

private lemma sum_pow_two_sub_le (n : ℕ) (S : Finset (Fin n)) :
    ∑ i ∈ S, (2 : ℤ) ^ (i : ℕ) ≤ (2 : ℤ) ^ n - 1 := by
  calc ∑ i ∈ S, (2 : ℤ) ^ (i : ℕ)
      ≤ ∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ by positivity
    _ = ∑ j ∈ Finset.range n, (2 : ℤ) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℤ) ^ j) n]
    _ = (2 : ℤ) ^ n - 1 := sum_pow_two_lt_int n

theorem coeffRhsBounded_lexIneq {n a : ℕ} (ha : a ≤ 2 ^ n) :
    CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1) (lexIneq n a) := by
  refine CoeffRhsBounded.mk ((coeffBounded_iff _ _).mpr fun i ↦ ?_) ?_
  · rw [lexIneq_coeff]
    have h1 : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [lexIneq_rhs]
    have h2 : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem coeffRhsBounded_ctIneq (n : ℕ) (α : Fin n → Bool) :
    CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1) (ctIneq n α) := by
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
  refine CoeffRhsBounded.mk ((coeffBounded_iff _ _).mpr fun i ↦ ?_) ?_
  · rw [ctIneq_coeff]; split_ifs <;> simp [h1]
  · rw [ctIneq_rhs]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ α j = true).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    omega

/-- **Lemma 3.2, Claim 1 (composable trace form)**:
Starting from `{ctIneq n (natToAssign n a)}` with axiom set `{lexIneq n a}`, derive `{mIneq n a}`
in inequality space `≤ 3`, with coefficients `≤ 2 ^ (n + 1)` and RHS `≤ 2 ^ (n + 2) + n + 1`. -/
noncomputable def lemma_3_2_claim1_from_I {n a : ℕ} (ha : a < 2 ^ n) :
    CPTrace ({lexIneq n a} : Finset (LinIneq (Fin n)))
      (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1) Y)
      {ctIneq n (natToAssign n a)} {mIneq n a} := by
  classical
  set B : ℕ := 2 ^ (n + 1)
  set R : ℕ := 2 ^ (n + 2) + n + 1
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hR1 : 1 ≤ R := Nat.le_add_left 1 _
  let α : Fin n → Bool := natToAssign n a
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ !α i
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = true
  have hI₀ : CoeffRhsBounded B R (ctIneq n α) := coeffRhsBounded_ctIneq n α
  -- Step 1: add `(2^i - 1) • boolAxiomPos i` for `i ∈ Z`.
  have hEnd1 : ∀ i ∈ Z, ((ctIneq n α).coeff i + ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ)).natAbs ≤ B := by
    intro i hi
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hi
    rw [ctIneq_coeff, hi, cast_two_pow_sub_one]
    have heq : (1 : ℤ) + ((2 : ℤ) ^ (i : ℕ) - 1) = (2 : ℤ) ^ (i : ℕ) := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, heq]
    have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
    rw [habs]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let t1 := addPosBoolAxioms (F := {lexIneq n a}) hB1 (ctIneq n α) Z
    (fun i ↦ 2 ^ (i : ℕ) - 1) hI₀ hEnd1
  set I₁ : LinIneq (Fin n) :=
    ⟨(ctIneq n α).coeff + ∑ i ∈ Z, Finsupp.single i ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ),
      (ctIneq n α).rhs⟩
  have hI₁_coeff : ∀ i : Fin n, I₁.coeff i = if α i then -1 else (2 : ℤ) ^ (i : ℕ) := by
    intro i
    simp only [I₁, Finsupp.add_apply, ctIneq_coeff, finset_sum_single_apply, Z,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases α i
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, cast_two_pow_sub_one]; ring
    · simp
  have hQI₁ : CoeffRhsBounded B R I₁ := by
    refine CoeffRhsBounded.mk ((coeffBounded_iff B I₁).mpr fun i ↦ ?_) hI₀.rhs_le
    rw [hI₁_coeff i]
    split_ifs
    · simp [hB1]
    · have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
      rw [habs]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Step 2: add `(2^i - 1) • boolAxiomNeg i` for `i ∈ A`.
  have hEnd2 : ∀ i ∈ A, (I₁.coeff i - ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ)).natAbs ≤ B := by
    intro i hi
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hI₁_coeff i, hi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, cast_two_pow_sub_one]
    have heq : (-1 : ℤ) - ((2 : ℤ) ^ (i : ℕ) - 1) = -((2 : ℤ) ^ (i : ℕ)) := by ring
    rw [heq]
    have habs : (-((2 : ℤ) ^ (i : ℕ))).natAbs = 2 ^ (i : ℕ) := by simp
    rw [habs]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hRhs2 : ∀ U ⊆ A, (I₁.rhs - ∑ i ∈ U, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ)).natAbs ≤ R := by
    intro U _
    have hU_nn : 0 ≤ ∑ i ∈ U, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hU_le : ∑ i ∈ U, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by
      calc ∑ i ∈ U, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ)
          ≤ ∑ i ∈ U, (2 : ℤ) ^ (i : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ by rw [cast_two_pow_sub_one]; omega
        _ ≤ (2 : ℤ) ^ n - 1 := sum_pow_two_sub_le n U
        _ ≤ ((2 ^ n : ℕ) : ℤ) := by push_cast; omega
    have hcard : A.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    have hr : I₁.rhs = 1 - (A.card : ℤ) := ctIneq_rhs n α
    have hpow2 : (2 : ℕ) ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hr]; dsimp [R]; omega
  let t2 := addNegBoolAxioms (F := {lexIneq n a}) hB1 hR1 I₁ A
    (fun i ↦ 2 ^ (i : ℕ) - 1) hQI₁ hEnd2 hRhs2
  set I₂ : LinIneq (Fin n) :=
    ⟨I₁.coeff + ∑ i ∈ A, Finsupp.single i (-((2 ^ (i : ℕ) - 1 : ℕ) : ℤ)),
      I₁.rhs - ∑ i ∈ A, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ)⟩
  have hI₂_coeff : ∀ i : Fin n, I₂.coeff i =
      if α i then -((2 : ℤ) ^ (i : ℕ)) else (2 : ℤ) ^ (i : ℕ) := by
    intro i
    simp only [I₂, Finsupp.add_apply, hI₁_coeff i, finset_sum_single_apply, A,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases α i
    · simp
    · simp only [↓reduceIte, cast_two_pow_sub_one]; ring
  have hI₂_rhs : I₂.rhs = 1 - (a : ℤ) := by
    have hsum : ∑ i ∈ A, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ) = (a : ℤ) - (A.card : ℤ) := by
      have h1 : ∑ i ∈ A, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ) =
          ∑ i ∈ A, ((2 : ℤ) ^ (i : ℕ) - 1) :=
        Finset.sum_congr rfl fun i _ ↦ cast_two_pow_sub_one (i : ℕ)
      rw [h1, Finset.sum_sub_distrib, sum_filter_pow_two_eq ha]
      simp
    have hr1 : I₁.rhs = 1 - (A.card : ℤ) := ctIneq_rhs n α
    change I₁.rhs - ∑ i ∈ A, ((2 ^ (i : ℕ) - 1 : ℕ) : ℤ) = 1 - (a : ℤ)
    rw [hr1, hsum]; ring
  have hQI₂ : CoeffRhsBounded B R I₂ := by
    refine CoeffRhsBounded.mk ((coeffBounded_iff B I₂).mpr fun i ↦ ?_) ?_
    · rw [hI₂_coeff i]
      split_ifs
      · have habs : (-((2 : ℤ) ^ (i : ℕ))).natAbs = 2 ^ (i : ℕ) := by simp
        rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
        rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
    · rw [hI₂_rhs]
      have h2 : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [R]; omega
  -- Step 3: add `1 • lexIneq n a` to `I₂` giving `2 ∑_{i ∈ Z} 2^i x_i ≥ 1`.
  have hQTa : CoeffRhsBounded B R (lexIneq n a) := coeffRhsBounded_lexIneq (le_of_lt ha)
  set I₃ : LinIneq (Fin n) := I₂ + ((1 : ℕ) : ℤ) • lexIneq n a
  have hI₃_eq : I₃ = ⟨(∑ i ∈ Z, Finsupp.single i ((2 * 2 ^ (i : ℕ) : ℕ) : ℤ)) +
      (∑ i ∈ (∅ : Finset (Fin n)), Finsupp.single i (-((2 * 2 ^ (i : ℕ) : ℕ) : ℤ))),
      ((1 : ℕ) : ℤ) - ∑ i ∈ (∅ : Finset (Fin n)), ((2 * 2 ^ (i : ℕ) : ℕ) : ℤ)⟩ := by
    ext i
    · simp only [I₃, LinIneq.coeff_add, LinIneq.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, hI₂_coeff i, lexIneq_coeff, Finset.sum_empty, add_zero,
        finset_sum_single_apply, Z, Finset.mem_filter, Finset.mem_univ, true_and]
      cases α i
      · simp; ring
      · simp
    · simp only [I₃, LinIneq.rhs_add, LinIneq.rhs_smul, hI₂_rhs, lexIneq_rhs,
        Finset.sum_empty, sub_zero]
      ring
  have hQI₃ : CoeffRhsBounded B R I₃ := by
    rw [hI₃_eq]
    refine CoeffRhsBounded.mk ((coeffBounded_iff B _).mpr fun i ↦ ?_) (by simp; dsimp [R]; omega)
    simp only [Finset.sum_empty, add_zero, finset_sum_single_apply]
    split_ifs
    · have habs : (((2 * 2 ^ (i : ℕ) : ℕ) : ℤ)).natAbs = 2 ^ ((i : ℕ) + 1) := by
        rw [Int.natAbs_natCast]; ring
      rw [habs]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp
  let t3 := lemma_2_1_add_axiom (F := {lexIneq n a}) (Q := CoeffRhsBounded B R)
    (s := 1) Nat.one_pos (Or.inl (Finset.mem_singleton_self _)) hQI₂ hQTa hQI₃
  -- Step 4: apply Lemma 3.1 with `c = 2 ^ (n + 1)` to obtain `mIneq n a`.
  have hlam : ∀ i ∈ Z ∪ (∅ : Finset (Fin n)), 2 * 2 ^ (i : ℕ) ≤ B := by
    intro i _
    have : 2 * 2 ^ (i : ℕ) = 2 ^ ((i : ℕ) + 1) := by ring
    rw [this]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let t4_raw := lemma_3_1_trace (F := {lexIneq n a}) (Finset.disjoint_empty_right Z)
    (fun i : Fin n ↦ 2 * 2 ^ (i : ℕ)) (b := 1) (c := B) le_rfl hB1 hlam
  have ht4_mono : ∀ (X : Finset (LinIneq (Fin n))),
      (X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffBounded B Y ∧
        Y.rhs.natAbs ≤ 1 + (∅ : Finset (Fin n)).card * B + 1) →
      X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y := by
    intro X ⟨hcard, hY⟩
    refine ⟨hcard, fun Y hYX ↦ CoeffRhsBounded.mk (hY Y hYX).1 ((hY Y hYX).2.trans ?_)⟩
    have hpow : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    simp only [Finset.card_empty, zero_mul, add_zero]
    dsimp [R]; omega
  let t4 := (hI₃_eq ▸ t4_raw).mono Finset.Subset.rfl ht4_mono
  exact ((t1.trans t2).trans t3).trans t4

/-- **Lemma 3.2, Claim 2 (composable trace form)**:
From axiom set `{lexIneq n a}` starting at `∅`, for any `k : Fin n` with
`natToAssign n a k = true`, derive `{lIneq n a k}` in inequality space `≤ 3`, with
coefficients `≤ 2 ^ (n + 1)` and RHS `≤ 2 ^ (n + 2) + n + 1`. -/
noncomputable def lemma_3_2_claim2 {n a : ℕ} (ha : a < 2 ^ n)
    {k : Fin n} (hk : natToAssign n a k = true) :
    CPTrace ({lexIneq n a} : Finset (LinIneq (Fin n)))
      (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1) Y)
      ∅ {lIneq n a k} := by
  classical
  set B : ℕ := 2 ^ (n + 1)
  set R : ℕ := 2 ^ (n + 2) + n + 1
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hR1 : 1 ≤ R := Nat.le_add_left 1 _
  let α : Fin n → Bool := natToAssign n a
  let S : Finset (Fin n) := insert k (Finset.univ.filter fun i : Fin n ↦ k < i ∧ !α i)
  let K : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i < k ∨ (k < i ∧ α i = true)
  have hSK : Disjoint S K := by
    rw [Finset.disjoint_left]; intro i hiS hiK
    simp only [S, K, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiK
    rcases hiS with rfl | ⟨hki, hnot⟩
    · rcases hiK with hlt | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt
    · rcases hiK with hlt | ⟨_, hαi⟩
      · exact lt_asymm hki hlt
      · simp [hαi] at hnot
  have hSK_univ : ∀ i : Fin n, i ∈ S ∨ i ∈ K := by
    intro i
    simp only [S, K, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl (Or.inl rfl)
    · cases α i
      · exact Or.inl (Or.inr ⟨hgt, rfl⟩)
      · exact Or.inr (Or.inr ⟨hgt, rfl⟩)
  -- Step 1: download `lexIneq n a`.
  have hQTa : CoeffRhsBounded B R (lexIneq n a) := coeffRhsBounded_lexIneq (le_of_lt ha)
  let t0 : CPTrace ({lexIneq n a} : Finset (LinIneq (Fin n)))
      (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y) ∅ {lexIneq n a} :=
    CPTrace.single
      (IsCPStep.of_axiom (Finset.mem_singleton_self _)
        (isInsertConfig_empty_singleton (lexIneq n a)))
      ⟨by simp, fun Y hY ↦ absurd hY (Finset.notMem_empty Y)⟩
      ⟨by simp, fun Y hY ↦ by simp only [Finset.mem_singleton] at hY; subst hY; exact hQTa⟩
  -- Step 2: add `2^i • boolAxiomNeg i` for `i ∈ K` to cancel all variables outside `S`.
  have hEnd : ∀ i ∈ K, ((lexIneq n a).coeff i - ((2 ^ (i : ℕ) : ℕ) : ℤ)).natAbs ≤ B := by
    intro i _
    rw [lexIneq_coeff]
    have h0 : (2 : ℤ) ^ (i : ℕ) - ((2 ^ (i : ℕ) : ℕ) : ℤ) = 0 := by simp
    rw [h0]; simp
  have hRhs : ∀ U ⊆ K, ((lexIneq n a).rhs - ∑ i ∈ U, ((2 ^ (i : ℕ) : ℕ) : ℤ)).natAbs ≤ R := by
    intro U _
    rw [lexIneq_rhs]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hU_nn : 0 ≤ ∑ i ∈ U, (2 : ℤ) ^ (i : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hU_le : ∑ i ∈ U, (2 : ℤ) ^ (i : ℕ) ≤ ((2 ^ n : ℕ) : ℤ) := by
      have h1 := sum_pow_two_sub_le n U
      have h2 : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
      omega
    have hpow2 : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [R]; omega
  let t1 := addNegBoolAxioms (F := {lexIneq n a}) hB1 hR1 (lexIneq n a) K
    (fun i ↦ 2 ^ (i : ℕ)) hQTa hEnd hRhs
  set I₁ : LinIneq (Fin n) :=
    ⟨(lexIneq n a).coeff + ∑ i ∈ K, Finsupp.single i (-((2 ^ (i : ℕ) : ℕ) : ℤ)),
      (lexIneq n a).rhs - ∑ i ∈ K, ((2 ^ (i : ℕ) : ℕ) : ℤ)⟩
  -- Compute the RHS of `I₁` and verify it is `≥ 1` and `≤ B`.
  have hI₁_rhs_pos : 1 ≤ I₁.rhs := by
    have hA_eq : (a : ℤ) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < k ∧ α i = true), (2 : ℤ) ^ (i : ℕ)) +
        (2 : ℤ) ^ (k : ℕ) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i ∧ α i = true), (2 : ℤ) ^ (i : ℕ)) := by
      rw [← sum_filter_pow_two_eq ha]
      let A := Finset.univ.filter (fun i : Fin n ↦ α i = true)
      let A_lt := Finset.univ.filter (fun i : Fin n ↦ i < k ∧ α i = true)
      let A_gt := Finset.univ.filter (fun i : Fin n ↦ k < i ∧ α i = true)
      have hpart : A = insert k (A_lt ∪ A_gt) := by
        ext i
        simp only [A, A_lt, A_gt, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hαi
          rcases lt_trichotomy i k with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hlt, hαi⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hgt, hαi⟩)
        · rintro (rfl | ⟨_, hαi⟩ | ⟨_, hαi⟩)
          · exact hk
          · exact hαi
          · exact hαi
      have hk_not : k ∉ A_lt ∪ A_gt := by simp [A_lt, A_gt]
      have hdisjA : Disjoint A_lt A_gt := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [A_lt, A_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1.1 h2.1
      change ∑ i ∈ A, (2 : ℤ) ^ (i : ℕ) =
        (∑ i ∈ A_lt, (2 : ℤ) ^ (i : ℕ)) + (2 : ℤ) ^ (k : ℕ) + ∑ i ∈ A_gt, (2 : ℤ) ^ (i : ℕ)
      rw [hpart, Finset.sum_insert hk_not, Finset.sum_union hdisjA]
      ring
    have hK_split : ∑ i ∈ K, ((2 ^ (i : ℕ) : ℕ) : ℤ) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < k), (2 : ℤ) ^ (i : ℕ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k < i ∧ α i = true), (2 : ℤ) ^ (i : ℕ)) := by
      let K1 := Finset.univ.filter (fun i : Fin n ↦ i < k)
      let K2 := Finset.univ.filter (fun i : Fin n ↦ k < i ∧ α i = true)
      have hKu : K = K1 ∪ K2 := by ext i; simp [K, K1, K2]
      have hKd : Disjoint K1 K2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [K1, K2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2.1
      have hcast : ∀ i : Fin n, ((2 ^ (i : ℕ) : ℕ) : ℤ) = (2 : ℤ) ^ (i : ℕ) := fun _ ↦ by simp
      simp_rw [hcast]
      rw [hKu, Finset.sum_union hKd]
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < k ∧ α i = true),
        (2 : ℤ) ^ (i : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    change (a : ℤ) - ∑ i ∈ K, ((2 ^ (i : ℕ) : ℕ) : ℤ) ≥ 1
    rw [hA_eq, hK_split, sum_pow_two_fin_lt k]
    linarith
  have hI₁_rhs_le : I₁.rhs ≤ (B : ℤ) := by
    have hK_nn : 0 ≤ ∑ i ∈ K, ((2 ^ (i : ℕ) : ℕ) : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have _h2 : 2 ^ n ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    change (a : ℤ) - ∑ i ∈ K, ((2 ^ (i : ℕ) : ℕ) : ℤ) ≤ (B : ℤ)
    omega
  set b : ℕ := I₁.rhs.toNat
  have hb_eq : (b : ℤ) = I₁.rhs := Int.toNat_of_nonneg (by omega)
  have hb1 : 1 ≤ b := by omega
  have hbc : b ≤ B := by omega
  have hI₁_eq : I₁ = ⟨(∑ i ∈ S, Finsupp.single i ((2 ^ (i : ℕ) : ℕ) : ℤ)) +
      (∑ i ∈ (∅ : Finset (Fin n)), Finsupp.single i (-((2 ^ (i : ℕ) : ℕ) : ℤ))),
      (b : ℤ) - ∑ i ∈ (∅ : Finset (Fin n)), ((2 ^ (i : ℕ) : ℕ) : ℤ)⟩ := by
    ext i
    · simp only [I₁, Finsupp.add_apply, lexIneq_coeff, finset_sum_single_apply,
        Finset.sum_empty, add_zero]
      by_cases hiS : i ∈ S
      · have hiK : i ∉ K := Finset.disjoint_left.mp hSK hiS
        simp [hiS, hiK]
      · have hiK : i ∈ K := (hSK_univ i).resolve_left hiS
        simp [hiS, hiK]
    · simp only [Finset.sum_empty, sub_zero, hb_eq]
  -- Step 3: apply Lemma 3.1 with `c = B = 2 ^ (n + 1)` to get `lIneq n a k`.
  have hlam : ∀ i ∈ S ∪ (∅ : Finset (Fin n)), 2 ^ (i : ℕ) ≤ B := fun i _ ↦
    Nat.pow_le_pow_right (by omega) (by omega)
  let t2_raw := lemma_3_1_trace (F := {lexIneq n a}) (Finset.disjoint_empty_right S)
    (fun i : Fin n ↦ 2 ^ (i : ℕ)) hb1 hbc hlam
  have ht2_mono : ∀ (X : Finset (LinIneq (Fin n))),
      (X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffBounded B Y ∧
        Y.rhs.natAbs ≤ b + (∅ : Finset (Fin n)).card * B + 1) →
      X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y := by
    intro X ⟨hcard, hY⟩
    refine ⟨hcard, fun Y hYX ↦ CoeffRhsBounded.mk (hY Y hYX).1 ((hY Y hYX).2.trans ?_)⟩
    have hB_le : B ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Finset.card_empty, zero_mul, add_zero]
    dsimp [R]; omega
  let t2 := (hI₁_eq ▸ t2_raw).mono Finset.Subset.rfl ht2_mono
  exact (t0.trans t1).trans t2

/-- **Lemma 3.2, Claim 3 (composable trace form)**:
Given any trace `tI` from `∅` to `{ctIneq n (natToAssign n a)}` in space `≤ 3` under axiom set `F`
preserving predicate `Q` (which holds for all `(2^(n+1), 2^(n+2)+n+1)`-bounded inequalities),
advance `{lexIneq n a}` to `{lexIneq n (a + 1)}` under `F` alone in inequality space `≤ 5`,
preserving `Q`. -/
noncomputable def lemma_3_2_claim3_trace {n a : ℕ} (ha : a < 2 ^ n)
    {F : Finset (LinIneq (Fin n))} {Q : LinIneq (Fin n) → Prop}
    (hQ : ∀ I : LinIneq (Fin n), CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1) I → Q I)
    (tI : CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) ∅ {ctIneq n (natToAssign n a)}) :
    CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {lexIneq n a} {lexIneq n (a + 1)} := by
  classical
  set B : ℕ := 2 ^ (n + 1)
  set R : ℕ := 2 ^ (n + 2) + n + 1
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  let α : Fin n → Bool := natToAssign n a
  let Ta : LinIneq (Fin n) := lexIneq n a
  let Ia : LinIneq (Fin n) := ctIneq n α
  let Ma : LinIneq (Fin n) := mIneq n a
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ !α i
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = true
  have hQTa : Q Ta := hQ Ta (coeffRhsBounded_lexIneq (le_of_lt ha))
  -- Step 1: With `{Ta}` framed in register 1, derive `Ia` via `tI` (space ≤ 1 + 3 = 4 ≤ 5),
  -- then derive `Ma` via Claim 1 (space ≤ 1 + 3 = 4 ≤ 5), ending at `{Ta, Ma}`.
  have hframe_Ia : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {Ta} {Ta, Ia} := by
    have hsub : F ⊆ F ∪ {Ta} := Finset.subset_union_left
    let tI' := tI.mono hsub fun _ h ↦ h
    have hP : ∀ M, (M.card ≤ 3 ∧ ∀ Y ∈ M, Q Y) →
        ({Ta} ∪ M).card ≤ 5 ∧ ∀ Y ∈ ({Ta} ∪ M : Finset (LinIneq (Fin n))), Q Y := by
      intro M ⟨hcard, hQM⟩
      refine ⟨(Finset.card_union_le _ _).trans (by simp; omega), fun Y hY ↦ ?_⟩
      rcases Finset.mem_union.mp hY with h1 | h2
      · simp only [Finset.mem_singleton] at h1; subst h1; exact hQTa
      · exact hQM Y h2
    have hf := tI'.frameWithAxioms (K := {Ta}) (P' := fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) hP
    have hstart : ({Ta} : Finset (LinIneq (Fin n))) ∪ ∅ = {Ta} := by simp
    have hend : ({Ta} : Finset (LinIneq (Fin n))) ∪ {Ia} = {Ta, Ia} := by
      ext x; simp
    simpa [hstart, hend] using hf
  have hframe_Ma : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {Ta, Ia} {Ta, Ma} := by
    have hsub : ({Ta} : Finset (LinIneq (Fin n))) ⊆ F ∪ {Ta} := Finset.subset_union_right
    let tc1 : CPTrace (F ∪ {Ta}) (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) {Ia} {Ma} :=
      (lemma_3_2_claim1_from_I ha).mono hsub fun X ⟨hc, hY⟩ ↦
        ⟨hc, fun Y hYX ↦ hQ Y (hY Y hYX)⟩
    have hP : ∀ M, (M.card ≤ 3 ∧ ∀ Y ∈ M, Q Y) →
        ({Ta} ∪ M).card ≤ 5 ∧ ∀ Y ∈ ({Ta} ∪ M : Finset (LinIneq (Fin n))), Q Y := by
      intro M ⟨hcard, hQM⟩
      refine ⟨(Finset.card_union_le _ _).trans (by simp; omega), fun Y hY ↦ ?_⟩
      rcases Finset.mem_union.mp hY with h1 | h2
      · simp only [Finset.mem_singleton] at h1; subst h1; exact hQTa
      · exact hQM Y h2
    have hf := tc1.frameWithAxioms (K := {Ta}) (P' := fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) hP
    have hstart : ({Ta} : Finset (LinIneq (Fin n))) ∪ {Ia} = {Ta, Ia} := by
      ext x; simp
    have hend : ({Ta} : Finset (LinIneq (Fin n))) ∪ {Ma} = {Ta, Ma} := by
      ext x; simp
    simpa [hstart, hend] using hf
  -- Step 2: Iteratively fold over `k ∈ A` to accumulate `Ma + ∑_{k ∈ S} 2^k • L_a^k` in reg 2,
  -- keeping `{Ta}` in reg 1 (total space ≤ 2 + 3 = 5).
  let accOf (S : Finset (Fin n)) : LinIneq (Fin n) :=
    ⟨Ma.coeff + ∑ k ∈ S, ((2 : ℤ) ^ (k : ℕ)) • (lIneq n a k).coeff,
      Ma.rhs + ∑ k ∈ S, ((2 : ℤ) ^ (k : ℕ)) * (lIneq n a k).rhs⟩
  have hlIneq_coeff : ∀ (k i : Fin n),
      (lIneq n a k).coeff i = if i = k ∨ (k < i ∧ !α i) then 1 else 0 := by
    intro k i
    simp only [lIneq, α, clauseToLinIneq_def, Finset.sum_empty, add_zero, finset_sum_single_apply,
      Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlIneq_rhs : ∀ k : Fin n, (lIneq n a k).rhs = 1 := by
    intro k; simp [lIneq, clauseToLinIneq_def]
  have hMa_coeff : ∀ i : Fin n, Ma.coeff i = if !α i then 1 else 0 := by
    intro i
    simp only [Ma, mIneq, α, clauseToLinIneq_def, Finset.sum_empty, add_zero,
      finset_sum_single_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  have hMa_rhs : Ma.rhs = 1 := by simp [Ma, mIneq, clauseToLinIneq_def]
  have hacc_coeff : ∀ (S : Finset (Fin n)), S ⊆ A → ∀ i : Fin n,
      (accOf S).coeff i =
        if α i then (if i ∈ S then (2 : ℤ) ^ (i : ℕ) else 0)
        else 1 + ∑ k ∈ S.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) := by
    intro S hSA i
    simp only [accOf, Finsupp.add_apply, finsupp_finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, hMa_coeff i, hlIneq_coeff]
    cases hαi : α i
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      congr 1
      have h1 : ∀ k ∈ S, ((2 : ℤ) ^ (k : ℕ)) * (if i = k ∨ k < i ∧ True then 1 else 0) =
          if k < i then (2 : ℤ) ^ (k : ℕ) else 0 := by
        intro k hk
        have hαk : α k = true := (Finset.mem_filter.mp (hSA hk)).2
        have hne : i ≠ k := fun h ↦ by subst h; simp [hαi] at hαk
        simp [hne]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      have h1 : ∀ k ∈ S, ((2 : ℤ) ^ (k : ℕ)) * (if i = k ∨ k < i ∧ False then 1 else 0) =
          if k = i then (2 : ℤ) ^ (k : ℕ) else 0 := by
        intro k _
        by_cases h : k = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  have hacc_rhs : ∀ (S : Finset (Fin n)),
      (accOf S).rhs = 1 + ∑ k ∈ S, (2 : ℤ) ^ (k : ℕ) := by
    intro S
    simp [accOf, hMa_rhs, hlIneq_rhs]
  have hacc_bounded : ∀ (S : Finset (Fin n)), S ⊆ A →
      CoeffRhsBounded B R (accOf S) := by
    intro S hSA
    refine CoeffRhsBounded.mk ((coeffBounded_iff B _).mpr fun i ↦ ?_) ?_
    · rw [hacc_coeff S hSA i]
      split_ifs with hαi hiS
      · have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
        rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · simp
      · have hnn : 0 ≤ ∑ k ∈ S.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hle : ∑ k ∈ S.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) ≤
            ((2 ^ (i : ℕ) : ℕ) : ℤ) - 1 := by
          calc ∑ k ∈ S.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ)
              ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2)
                  (fun _ _ _ ↦ by positivity)
            _ = (2 : ℤ) ^ (i : ℕ) - 1 := sum_pow_two_fin_lt i
            _ = ((2 ^ (i : ℕ) : ℕ) : ℤ) - 1 := by push_cast; rfl
        have hpow : (2 : ℕ) ^ (i : ℕ) ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · rw [hacc_rhs S]
      have hnn : 0 ≤ ∑ k ∈ S, (2 : ℤ) ^ (k : ℕ) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hle : ∑ k ∈ S, (2 : ℤ) ^ (k : ℕ) ≤ ((2 ^ n : ℕ) : ℤ) - 1 := by
        have h1 := sum_pow_two_sub_le n S
        have h2 : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
        omega
      have hpow : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [R]; omega
  have hstep_k : ∀ (S : Finset (Fin n)), S ⊆ A → ∀ (k : Fin n), k ∈ A → k ∉ S →
      CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y)
        {Ta, accOf S} {Ta, accOf (insert k S)} := by
    intro S hSA k hkA hkS
    have hk_true : α k = true := (Finset.mem_filter.mp hkA).2
    have hQaccS : Q (accOf S) := hQ _ (hacc_bounded S hSA)
    have hS'A : insert k S ⊆ A := Finset.insert_subset hkA hSA
    have hQaccS' : Q (accOf (insert k S)) := hQ _ (hacc_bounded _ hS'A)
    let tc2 : CPTrace (F ∪ {Ta, accOf S}) (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) ∅ {lIneq n a k} :=
      (lemma_3_2_claim2 ha hk_true).mono
        (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [Ta])
        fun X ⟨hc, hY⟩ ↦ ⟨hc, fun Y hYX ↦ hQ Y (hY Y hYX)⟩
    have hP2 : ∀ M, (M.card ≤ 3 ∧ ∀ Y ∈ M, Q Y) →
        ({Ta, accOf S} ∪ M).card ≤ 5 ∧
        ∀ Y ∈ ({Ta, accOf S} ∪ M : Finset (LinIneq (Fin n))), Q Y := by
      intro M ⟨hcard, hQM⟩
      have hcardK : ({Ta, accOf S} : Finset (LinIneq (Fin n))).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      refine ⟨(Finset.card_union_le _ _).trans (by omega), fun Y hY ↦ ?_⟩
      rcases Finset.mem_union.mp hY with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact hQTa
        · exact hQaccS
      · exact hQM Y h2
    have hderL_raw := tc2.frameWithAxioms (K := {Ta, accOf S})
      (P' := fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) hP2
    have hstart2 : ({Ta, accOf S} : Finset (LinIneq (Fin n))) ∪ ∅ =
        {Ta, accOf S} := by simp
    let hderL : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y)
        {Ta, accOf S} ({Ta, accOf S} ∪ {lIneq n a k}) := by
      simpa [hstart2] using hderL_raw
    set Mmid : Finset (LinIneq (Fin n)) := {Ta, accOf S} ∪ {lIneq n a k}
    have hacc_eq : accOf (insert k S) = accOf S + ((2 ^ (k : ℕ) : ℕ) : ℤ) • lIneq n a k := by
      ext i
      · simp only [accOf, LinIneq.coeff_add, LinIneq.coeff_smul, Finset.sum_insert hkS,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      · simp only [accOf, LinIneq.rhs_add, LinIneq.rhs_smul, Finset.sum_insert hkS,
          Nat.cast_pow, Nat.cast_ofNat]
        ring
    have hcomb : IsPosLinComb Mmid (accOf (insert k S)) := by
      have h1 : accOf S ∈ Mmid := by simp [Mmid]
      have h2 : lIneq n a k ∈ Mmid := by simp [Mmid]
      have h := IsPosLinComb.add_smul h1 h2 Nat.one_pos (Nat.two_pow_pos (k : ℕ))
      have heq : ((1 : ℕ) : ℤ) • accOf S + ((2 ^ (k : ℕ) : ℕ) : ℤ) • lIneq n a k =
          accOf (insert k S) := by
        rw [hacc_eq]; ext i <;> simp
      rwa [heq] at h
    have hMmid_inv : Mmid.card ≤ 5 ∧ ∀ Y ∈ Mmid, Q Y := by
      have hmem : hderL.configs.getLast hderL.nonempty ∈ hderL.configs := List.getLast_mem _
      rw [hderL.last_eq] at hmem
      exact hderL.inv Mmid hmem
    have hMmid_card : Mmid.card ≤ 3 := by
      have h1 : ({Ta, accOf S} : Finset (LinIneq (Fin n))).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      exact (Finset.card_union_le _ _).trans (by simp; omega)
    set Mplus : Finset (LinIneq (Fin n)) := insert (accOf (insert k S)) Mmid
    have hMplus_inv : Mplus.card ≤ 5 ∧ ∀ Y ∈ Mplus, Q Y :=
      ⟨(Finset.card_insert_le _ _).trans (by omega), fun Y hY ↦ by
        rcases Finset.mem_insert.mp hY with rfl | hYM
        · exact hQaccS'
        · exact hMmid_inv.2 Y hYM⟩
    have hstep_add : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) Mmid Mplus :=
      CPTrace.single
        (IsCPStep.of_inference (IsCPInference.of_posLinComb hcomb) (isInsertConfig_insert _ _))
        hMmid_inv hMplus_inv
    have hsub_fin : ({Ta, accOf (insert k S)} : Finset (LinIneq (Fin n))) ⊆ Mplus := by
      intro Y hY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl
      · exact Finset.mem_insert_of_mem (by simp [Mmid])
      · exact Finset.mem_insert_self _ _
    have hfin_inv : ({Ta, accOf (insert k S)} : Finset (LinIneq (Fin n))).card ≤ 5 ∧
        ∀ Y ∈ ({Ta, accOf (insert k S)} : Finset (LinIneq (Fin n))), Q Y :=
      ⟨(Finset.card_insert_le _ _).trans (by simp), fun Y hY ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl
        · exact hQTa
        · exact hQaccS'⟩
    have hstep_erase : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y)
        Mplus {Ta, accOf (insert k S)} :=
      CPTrace.single (IsCPStep.of_subset hsub_fin) hMplus_inv hfin_inv
    exact (hderL.trans hstep_add).trans hstep_erase
  have hfold_list : ∀ (l : List (Fin n)), l.Nodup → (∀ k ∈ l, k ∈ A) →
      CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {Ta, Ma} {Ta, accOf l.toFinset} := by
    intro l
    induction l with
    | nil =>
      intro _ _
      have heq : accOf (List.toFinset ([] : List (Fin n))) = Ma := by ext i <;> simp [accOf]
      rw [heq]
      exact CPTrace.refl ⟨(Finset.card_insert_le _ _).trans (by simp), fun Y hY ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl
        · exact hQTa
        · exact hQ Ma (by
            have h0 := hacc_bounded ∅ (Finset.empty_subset A)
            have h0eq : accOf ∅ = Ma := by ext i <;> simp [accOf]
            rwa [h0eq] at h0)⟩
    | cons k rest ih =>
      intro hnd hsub
      rcases List.nodup_cons.mp hnd with ⟨hkrest, hnd_rest⟩
      have hkA : k ∈ A := hsub k List.mem_cons_self
      have hrestA : ∀ x ∈ rest, x ∈ A := fun x hx ↦ hsub x (List.mem_cons_of_mem k hx)
      have hSA : rest.toFinset ⊆ A := fun x hx ↦ hrestA x (List.mem_toFinset.mp hx)
      have hkS : k ∉ rest.toFinset := by simpa using hkrest
      rw [List.toFinset_cons]
      exact (ih hnd_rest hrestA).trans (hstep_k rest.toFinset hSA k hkA hkS)
  have hA_toFinset : A.toList.toFinset = A := Finset.toList_toFinset A
  let t_acc : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {Ta, Ma} {Ta, accOf A} :=
    hA_toFinset ▸ hfold_list A.toList (Finset.nodup_toList A) (fun k hk ↦ Finset.mem_toList.mp hk)
  -- Step 3: Erase `Ta` to keep `{accOf A}`, then add `(2^i - λ_i) • boolAxiomPos i` for `i ∈ Z`
  -- to obtain `{lexIneq n (a + 1)}`.
  have hQaccA : CoeffRhsBounded B R (accOf A) := hacc_bounded A Finset.Subset.rfl
  let t_eraseTa : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {Ta, accOf A} {accOf A} :=
    CPTrace.single
      (IsCPStep.of_subset (Finset.singleton_subset_iff.mpr (by simp)))
      ⟨(Finset.card_insert_le _ _).trans (by simp), fun Y hY ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl
        · exact hQTa
        · exact hQ _ hQaccA⟩
      ⟨by simp, fun Y hY ↦ by simp only [Finset.mem_singleton] at hY; subst hY; exact hQ _ hQaccA⟩
  let diffFn : Fin n → ℕ := fun i ↦ ((2 : ℤ) ^ (i : ℕ) - (accOf A).coeff i).toNat
  have haccA_le : ∀ i ∈ Z, (accOf A).coeff i ≤ (2 : ℤ) ^ (i : ℕ) := by
    intro i hiZ
    have hαi : α i = false := by
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hiZ
      exact hiZ
    rw [hacc_coeff A Finset.Subset.rfl i, hαi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : ∑ k ∈ A.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) ≤
        (2 : ℤ) ^ (i : ℕ) - 1 := by
      calc ∑ k ∈ A.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2)
              (fun _ _ _ ↦ by positivity)
        _ = (2 : ℤ) ^ (i : ℕ) - 1 := sum_pow_two_fin_lt i
    linarith
  have hEnd3 : ∀ i ∈ Z, ((accOf A).coeff i + (diffFn i : ℤ)).natAbs ≤ B := by
    intro i hiZ
    have hle := haccA_le i hiZ
    have hd : (diffFn i : ℤ) = (2 : ℤ) ^ (i : ℕ) - (accOf A).coeff i :=
      Int.toNat_of_nonneg (by omega)
    rw [hd, add_sub_cancel]
    have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
    rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
  let t_topup_raw := addPosBoolAxioms (F := F) hB1 (accOf A) Z diffFn hQaccA hEnd3
  have hfinal_eq :
      (⟨(accOf A).coeff + ∑ i ∈ Z, Finsupp.single i (diffFn i : ℤ), (accOf A).rhs⟩ :
        LinIneq (Fin n)) = lexIneq n (a + 1) := by
    ext i
    · simp only [Finsupp.add_apply, finset_sum_single_apply, lexIneq_coeff]
      by_cases hiZ : i ∈ Z
      · have hle := haccA_le i hiZ
        have hd : (diffFn i : ℤ) = (2 : ℤ) ^ (i : ℕ) - (accOf A).coeff i :=
          Int.toNat_of_nonneg (by omega)
        simp [hiZ, hd]
      · have hαi : α i = true := by
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hiZ
          cases h : α i <;> simp_all
        have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩
        simp [hiZ, hacc_coeff A Finset.Subset.rfl i, hαi, hiA]
    · rw [hacc_rhs A, sum_filter_pow_two_eq ha, lexIneq_rhs]
      push_cast; ring
  let t_topup : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {accOf A} {lexIneq n (a + 1)} :=
    (hfinal_eq ▸ t_topup_raw).mono Finset.Subset.rfl
      fun X (h : X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y) ↦
        ⟨h.1.trans (by omega), fun Y hYX ↦ hQ Y (h.2 Y hYX)⟩
  exact (((hframe_Ia.trans hframe_Ma).trans t_acc).trans t_eraseTa).trans t_topup

/-- **Lemma 3.2, Claim 1 (standalone paper statement)**:
From `{lexIneq n a, ctIneq n (natToAssign n a)}`, we can derive `mIneq n a` in space at most `3`. -/
theorem lemma_3_2_claim_1 {n a : ℕ} (ha : a < 2 ^ n) :
    ∃ π : CPSpaceDeriv (by classical exact ({lexIneq n a, ctIneq n (natToAssign n a)} :
        Finset (LinIneq (Fin n)))),
      π.Proves (mIneq n a) ∧ π.ineqSpace ≤ 3 := by
  classical
  let F : Finset (LinIneq (Fin n)) := {lexIneq n a, ctIneq n (natToAssign n a)}
  let Ia : LinIneq (Fin n) := ctIneq n (natToAssign n a)
  let t0 : CPTrace F (fun X ↦ X.card ≤ 3) ∅ {Ia} :=
    CPTrace.single
      (IsCPStep.of_axiom (by simp [F, Ia]) (isInsertConfig_empty_singleton Ia))
      (by simp) (by simp)
  let t1 : CPTrace F (fun X ↦ X.card ≤ 3) {Ia} {mIneq n a} :=
    (lemma_3_2_claim1_from_I ha).mono
      (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [F])
      fun _ h ↦ h.1
  let t := t0.trans t1
  exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_proves (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h⟩

/-- **Lemma 3.2, Claim 2 (standalone paper statement)**:
From `{lexIneq n a}`, for any `k : Fin n` with `natToAssign n a k = true`, we can derive
`lIneq n a k` in space at most `3`. -/
theorem lemma_3_2_claim_2 {n a : ℕ} (ha : a < 2 ^ n) {k : Fin n} (hk : natToAssign n a k = true) :
    ∃ π : CPSpaceDeriv {lexIneq n a}, π.Proves (lIneq n a k) ∧ π.ineqSpace ≤ 3 := by
  let t := (lemma_3_2_claim2 ha hk).mono Finset.Subset.rfl fun _ h ↦ h.1
  exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_proves (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h⟩

/-- **Lemma 3.2, Claim 3 (standalone paper statement)**:
From `{lexIneq n a, ctIneq n (natToAssign n a)}`, we can derive `lexIneq n (a + 1)`
in space at most `4`. -/
theorem lemma_3_2_claim_3 {n a : ℕ} (ha : a < 2 ^ n) :
    ∃ π : CPSpaceDeriv (by classical exact ({lexIneq n a, ctIneq n (natToAssign n a)} :
        Finset (LinIneq (Fin n)))),
      π.Proves (lexIneq n (a + 1)) ∧ π.ineqSpace ≤ 4 := by
  classical
  let α : Fin n → Bool := natToAssign n a
  let Ta : LinIneq (Fin n) := lexIneq n a
  let Ia : LinIneq (Fin n) := ctIneq n α
  let Ma : LinIneq (Fin n) := mIneq n a
  let F : Finset (LinIneq (Fin n)) := {Ta, Ia}
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ !α i
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i = true
  let t0 : CPTrace F (fun X ↦ X.card ≤ 4) ∅ {Ia} :=
    CPTrace.single
      (IsCPStep.of_axiom (by simp [F, Ia]) (isInsertConfig_empty_singleton Ia))
      (by simp) (by simp)
  let t1 : CPTrace F (fun X ↦ X.card ≤ 4) {Ia} {Ma} :=
    (lemma_3_2_claim1_from_I ha).mono
      (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [F, Ta])
      fun _ h ↦ h.1.trans (by omega)
  let accOf (S : Finset (Fin n)) : LinIneq (Fin n) :=
    ⟨Ma.coeff + ∑ k ∈ S, ((2 : ℤ) ^ (k : ℕ)) • (lIneq n a k).coeff,
      Ma.rhs + ∑ k ∈ S, ((2 : ℤ) ^ (k : ℕ)) * (lIneq n a k).rhs⟩
  have hstep_k : ∀ (S : Finset (Fin n)) (k : Fin n), k ∈ A → k ∉ S →
      CPTrace F (fun X ↦ X.card ≤ 4) {accOf S} {accOf (insert k S)} := by
    intro S k hkA hkS
    have hk_true : α k = true := (Finset.mem_filter.mp hkA).2
    let tc2 : CPTrace (F ∪ {accOf S}) (fun X ↦ X.card ≤ 3) ∅ {lIneq n a k} :=
      (lemma_3_2_claim2 ha hk_true).mono
        (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp [F, Ta])
        fun _ h ↦ h.1
    have hP : ∀ M : Finset (LinIneq (Fin n)), M.card ≤ 3 → ({accOf S} ∪ M).card ≤ 4 :=
      fun M hM ↦ (Finset.card_union_le _ _).trans (by simp; omega)
    have hderL_raw := tc2.frameWithAxioms (K := {accOf S}) (P' := fun X ↦ X.card ≤ 4) hP
    have hstart : ({accOf S} : Finset (LinIneq (Fin n))) ∪ ∅ = {accOf S} := by simp
    let hderL : CPTrace F (fun X ↦ X.card ≤ 4) {accOf S} ({accOf S} ∪ {lIneq n a k}) := by
      simpa [hstart] using hderL_raw
    set Mmid : Finset (LinIneq (Fin n)) := {accOf S} ∪ {lIneq n a k}
    have hacc_eq : accOf (insert k S) = accOf S + ((2 ^ (k : ℕ) : ℕ) : ℤ) • lIneq n a k := by
      ext i
      · simp only [accOf, LinIneq.coeff_add, LinIneq.coeff_smul, Finset.sum_insert hkS,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      · simp only [accOf, LinIneq.rhs_add, LinIneq.rhs_smul, Finset.sum_insert hkS,
          Nat.cast_pow, Nat.cast_ofNat]
        ring
    have hcomb : IsPosLinComb Mmid (accOf (insert k S)) := by
      have h1 : accOf S ∈ Mmid := by simp [Mmid]
      have h2 : lIneq n a k ∈ Mmid := by simp [Mmid]
      have h := IsPosLinComb.add_smul h1 h2 Nat.one_pos (Nat.two_pow_pos (k : ℕ))
      have heq : ((1 : ℕ) : ℤ) • accOf S + ((2 ^ (k : ℕ) : ℕ) : ℤ) • lIneq n a k =
          accOf (insert k S) := by
        rw [hacc_eq]; ext i <;> simp
      rwa [heq] at h
    have hMmid_card : Mmid.card ≤ 2 := (Finset.card_union_le _ _).trans (by simp)
    set Mplus : Finset (LinIneq (Fin n)) := insert (accOf (insert k S)) Mmid
    have hMplus_card : Mplus.card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
    let tadd : CPTrace F (fun X ↦ X.card ≤ 4) Mmid Mplus :=
      CPTrace.single
        (IsCPStep.of_inference (IsCPInference.of_posLinComb hcomb) (isInsertConfig_insert _ _))
        (hMmid_card.trans (by omega)) hMplus_card
    let terase : CPTrace F (fun X ↦ X.card ≤ 4) Mplus {accOf (insert k S)} :=
      CPTrace.single
        (IsCPStep.of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
        hMplus_card (by simp)
    exact (hderL.trans tadd).trans terase
  have hfold_list : ∀ (l : List (Fin n)), l.Nodup → (∀ k ∈ l, k ∈ A) →
      CPTrace F (fun X ↦ X.card ≤ 4) {Ma} {accOf l.toFinset} := by
    intro l
    induction l with
    | nil =>
      intro _ _
      have heq : accOf (List.toFinset ([] : List (Fin n))) = Ma := by ext i <;> simp [accOf]
      rw [heq]; exact CPTrace.refl (by simp)
    | cons k rest ih =>
      intro hnd hsub
      rcases List.nodup_cons.mp hnd with ⟨hkrest, hnd_rest⟩
      have hkA : k ∈ A := hsub k List.mem_cons_self
      have hrestA : ∀ x ∈ rest, x ∈ A := fun x hx ↦ hsub x (List.mem_cons_of_mem k hx)
      have hkS : k ∉ rest.toFinset := by simpa using hkrest
      rw [List.toFinset_cons]
      exact (ih hnd_rest hrestA).trans (hstep_k rest.toFinset k hkA hkS)
  have hA_toFinset : A.toList.toFinset = A := Finset.toList_toFinset A
  let t2 : CPTrace F (fun X ↦ X.card ≤ 4) {Ma} {accOf A} :=
    hA_toFinset ▸ hfold_list A.toList (Finset.nodup_toList A) (fun k hk ↦ Finset.mem_toList.mp hk)
  set B : ℕ := 2 ^ (n + 1)
  set R : ℕ := 2 ^ (n + 2) + n + 1
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hMa_coeff : ∀ i : Fin n, Ma.coeff i = if !α i then 1 else 0 := fun i ↦ by
    simp only [Ma, mIneq, α, clauseToLinIneq_def, Finset.sum_empty, add_zero,
      finset_sum_single_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlIneq_coeff : ∀ (k i : Fin n),
      (lIneq n a k).coeff i = if i = k ∨ (k < i ∧ !α i) then 1 else 0 := fun k i ↦ by
    simp only [lIneq, α, clauseToLinIneq_def, Finset.sum_empty, add_zero, finset_sum_single_apply,
      Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  have haccA_coeff : ∀ i : Fin n, (accOf A).coeff i =
      if α i then (2 : ℤ) ^ (i : ℕ)
      else 1 + ∑ k ∈ A.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) := by
    intro i
    simp only [accOf, Finsupp.add_apply, finsupp_finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, hMa_coeff i, hlIneq_coeff]
    cases hαi : α i
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      congr 1
      have h1 : ∀ k ∈ A, ((2 : ℤ) ^ (k : ℕ)) * (if i = k ∨ k < i ∧ True then 1 else 0) =
          if k < i then (2 : ℤ) ^ (k : ℕ) else 0 := by
        intro k hk
        have hαk : α k = true := (Finset.mem_filter.mp hk).2
        have hne : i ≠ k := fun h ↦ by subst h; simp [hαi] at hαk
        simp [hne]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      have h1 : ∀ k ∈ A, ((2 : ℤ) ^ (k : ℕ)) * (if i = k ∨ k < i ∧ False then 1 else 0) =
          if k = i then (2 : ℤ) ^ (k : ℕ) else 0 := by
        intro k _
        by_cases h : k = i
        · subst h; simp
        · simp [h, Ne.symm h]
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hiA h]
  have haccA_le : ∀ i ∈ Z, (accOf A).coeff i ≤ (2 : ℤ) ^ (i : ℕ) := by
    intro i hiZ
    have hαi : α i = false := by
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hiZ
      exact hiZ
    rw [haccA_coeff i, hαi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : ∑ k ∈ A.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) ≤
        (2 : ℤ) ^ (i : ℕ) - 1 := by
      calc ∑ k ∈ A.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.2)
              (fun _ _ _ ↦ by positivity)
        _ = (2 : ℤ) ^ (i : ℕ) - 1 := sum_pow_two_fin_lt i
    linarith
  have haccA_rhs : (accOf A).rhs = (a : ℤ) + 1 := by
    have hMa_rhs : Ma.rhs = 1 := by simp [Ma, mIneq, clauseToLinIneq_def]
    have hl_rhs : ∀ k : Fin n, (lIneq n a k).rhs = 1 := fun k ↦ by
      simp [lIneq, clauseToLinIneq_def]
    dsimp only [accOf, A]
    simp only [hMa_rhs, hl_rhs, mul_one]
    rw [sum_filter_pow_two_eq ha]
    ring
  have hQaccA : CoeffRhsBounded B R (accOf A) := by
    refine CoeffRhsBounded.mk ((coeffBounded_iff B _).mpr fun i ↦ ?_) ?_
    · rw [haccA_coeff i]
      split_ifs with hαi
      · have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
        rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · have hnn : 0 ≤ ∑ k ∈ A.filter (fun k : Fin n ↦ k < i), (2 : ℤ) ^ (k : ℕ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hiZ : i ∈ Z := by
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
          cases h : α i <;> simp_all
        have hle := haccA_le i hiZ
        rw [haccA_coeff i, ite_eq_right_iff.mpr fun h ↦ absurd h hαi] at hle
        have hcast : (2 : ℤ) ^ (i : ℕ) = ((2 ^ (i : ℕ) : ℕ) : ℤ) := by push_cast; rfl
        have hpow : (2 : ℕ) ^ (i : ℕ) ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · rw [haccA_rhs]
      have hpow : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [R]; omega
  let diffFn : Fin n → ℕ := fun i ↦ ((2 : ℤ) ^ (i : ℕ) - (accOf A).coeff i).toNat
  have hEnd3 : ∀ i ∈ Z, ((accOf A).coeff i + (diffFn i : ℤ)).natAbs ≤ B := by
    intro i hiZ
    have hle := haccA_le i hiZ
    have hd : (diffFn i : ℤ) = (2 : ℤ) ^ (i : ℕ) - (accOf A).coeff i :=
      Int.toNat_of_nonneg (by omega)
    rw [hd, add_sub_cancel]
    have habs : ((2 : ℤ) ^ (i : ℕ)).natAbs = 2 ^ (i : ℕ) := by simp
    rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
  let t3_raw := addPosBoolAxioms (F := F) hB1 (accOf A) Z diffFn hQaccA hEnd3
  have hfinal_eq :
      (⟨(accOf A).coeff + ∑ i ∈ Z, Finsupp.single i (diffFn i : ℤ), (accOf A).rhs⟩ :
        LinIneq (Fin n)) = lexIneq n (a + 1) := by
    ext i
    · simp only [Finsupp.add_apply, finset_sum_single_apply, lexIneq_coeff]
      by_cases hiZ : i ∈ Z
      · have hle := haccA_le i hiZ
        have hd : (diffFn i : ℤ) = (2 : ℤ) ^ (i : ℕ) - (accOf A).coeff i :=
          Int.toNat_of_nonneg (by omega)
        simp [hiZ, hd]
      · have hαi : α i = true := by
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hiZ
          cases h : α i <;> simp_all
        simp [hiZ, haccA_coeff i, hαi]
    · rw [haccA_rhs, lexIneq_rhs]; push_cast; ring
  let t3 : CPTrace F (fun X ↦ X.card ≤ 4) {accOf A} {lexIneq n (a + 1)} :=
    (hfinal_eq ▸ t3_raw).mono Finset.Subset.rfl
      fun X (h : X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y) ↦ h.1.trans (by omega)
  let t := ((t0.trans t1).trans t2).trans t3
  exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_proves (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h⟩

/-- Master space-5 refutation engine: given any axiom set `F` on `Fin n`, an inequality predicate
`Q` covering all `(2^(n+1), 2^(n+2)+n+1)`-bounded inequalities, and a space-3 trace from `∅` to
`{ctIneq n α}` under `F` preserving `Q` for every assignment `α : Fin n → Bool`, construct a
space-5 Cutting Planes refutation of `F` preserving `Q`. -/
noncomputable def refute_from_ct_traces {n : ℕ} {F : Finset (LinIneq (Fin n))}
    {Q : LinIneq (Fin n) → Prop}
    (hQ : ∀ I : LinIneq (Fin n), CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1) I → Q I)
    (hCT : ∀ α : Fin n → Bool,
      CPTrace F (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) ∅ {ctIneq n α}) :
    CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) ∅ {LinIneq.zeroLeOne} := by
  classical
  set B : ℕ := 2 ^ (n + 1)
  set R : ℕ := 2 ^ (n + 2) + n + 1
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  -- Special case `n = 0`: `ctIneq 0 α = zeroLeOne`.
  by_cases hn : n = 0
  · subst hn
    let α₀ : Fin 0 → Bool := Fin.elim0
    have hct0 : ctIneq 0 α₀ = LinIneq.zeroLeOne := by
      ext i
      · exact Fin.elim0 i
      · rw [ctIneq_rhs, LinIneq.rhs_zeroLeOne]
        simp
    exact (hct0 ▸ hCT α₀).mono Finset.Subset.rfl
      fun X (h : X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) ↦ ⟨h.1.trans (by omega), h.2⟩
  -- For `n ≥ 1`: start by deriving `T_0` in space `≤ 3`.
  have h0 : 0 < n := Nat.pos_of_ne_zero hn
  let i0 : Fin n := ⟨0, h0⟩
  have hQi0 : CoeffRhsBounded B R (boolAxiomPos i0) := coeffRhsBounded_boolAxiomPos hB1 i0
  let t_start : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) ∅ {boolAxiomPos i0} :=
    CPTrace.single
      (IsCPStep.of_inference (IsCPInference.of_boolAxiom (isBoolAxiom_boolAxiomPos i0))
        (isInsertConfig_empty_singleton (boolAxiomPos i0)))
      ⟨by simp, fun Y hY ↦ absurd hY (Finset.notMem_empty Y)⟩
      ⟨by simp, fun Y hY ↦ by
        simp only [Finset.mem_singleton] at hY; subst hY; exact hQ _ hQi0⟩
  let rem : Finset (Fin n) := Finset.univ.erase i0
  have hEnd0 : ∀ i ∈ rem, ((boolAxiomPos i0).coeff i + ((2 ^ (i : ℕ) : ℕ) : ℤ)).natAbs ≤ B := by
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    rw [coeff_boolAxiomPos, Finsupp.single_eq_of_ne hne, zero_add]
    have habs : (((2 ^ (i : ℕ) : ℕ) : ℤ)).natAbs = 2 ^ (i : ℕ) := by simp
    rw [habs]; exact Nat.pow_le_pow_right (by omega) (by omega)
  let t_T0_raw := addPosBoolAxioms (F := F) hB1 (boolAxiomPos i0) rem (fun i ↦ 2 ^ (i : ℕ))
    hQi0 hEnd0
  have hT0_eq :
      (⟨(boolAxiomPos i0).coeff + ∑ i ∈ rem, Finsupp.single i ((2 ^ (i : ℕ) : ℕ) : ℤ),
        (boolAxiomPos i0).rhs⟩ : LinIneq (Fin n)) = lexIneq n 0 := by
    ext i
    · simp only [coeff_boolAxiomPos, Finsupp.add_apply, finset_sum_single_apply, lexIneq_coeff,
        rem, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hi : i = i0
      · subst hi; simp [i0]
      · simp [hi]
    · simp [rhs_boolAxiomPos, lexIneq_rhs]
  let t_T0 : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) ∅ {lexIneq n 0} :=
    t_start.trans ((hT0_eq ▸ t_T0_raw).mono Finset.Subset.rfl
      fun X (h : X.card ≤ 3 ∧ ∀ Y ∈ X, CoeffRhsBounded B R Y) ↦
        ⟨h.1.trans (by omega), fun Y hYX ↦ hQ Y (h.2 Y hYX)⟩)
  -- Iterate Claim 3 from `a = 0` up to `a = 2^n - 1`.
  have hiter : ∀ m ≤ 2 ^ n - 1,
      CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {lexIneq n 0} {lexIneq n m} := by
    intro m
    induction m with
    | zero =>
      intro _
      exact CPTrace.refl ⟨by simp, fun Y hY ↦ by
        simp only [Finset.mem_singleton] at hY; subst hY
        exact hQ _ (coeffRhsBounded_lexIneq (Nat.zero_le _))⟩
    | succ m ih =>
      intro hm
      have hm_lt : m < 2 ^ n := by
        have _hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      exact (ih (by omega)).trans (lemma_3_2_claim3_trace hm_lt hQ (hCT (natToAssign n m)))
  let aLast : ℕ := 2 ^ n - 1
  have haLast_lt : aLast < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  let t_reach : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) ∅ {lexIneq n aLast} :=
    t_T0.trans (hiter aLast le_rfl)
  -- At `aLast = 2^n - 1`, all bits `i < n` are `1`, so `mIneq n aLast = LinIneq.zeroLeOne`.
  have hbits_all_true : ∀ i : Fin n, natToAssign n aLast i = true := by
    intro i
    simp only [natToAssign, aLast, Nat.testBit_two_pow_sub_one, i.isLt, decide_true]
  have hmLast_eq : mIneq n aLast = LinIneq.zeroLeOne := by
    have hZempty : (Finset.univ.filter fun i : Fin n ↦ !natToAssign n aLast i) = ∅ := by
      ext i; simp [hbits_all_true i]
    rw [mIneq, hZempty]
    ext i <;> simp [clauseToLinIneq_def]
  let Tlast : LinIneq (Fin n) := lexIneq n aLast
  let Ilast : LinIneq (Fin n) := ctIneq n (natToAssign n aLast)
  have hQTlast : Q Tlast := hQ Tlast (coeffRhsBounded_lexIneq (le_of_lt haLast_lt))
  have hQ01 : Q LinIneq.zeroLeOne := by
    have hpow : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    exact hQ _ (CoeffRhsBounded.mk (CoeffBounded.zeroLeOne B) (by simp; dsimp [R]; omega))
  have hframe_last1 : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) {Tlast} {Tlast, Ilast} := by
    let tI := (hCT (natToAssign n aLast)).mono
      (Finset.subset_union_left (s₂ := {Tlast})) fun _ h ↦ h
    have hP : ∀ M, (M.card ≤ 3 ∧ ∀ Y ∈ M, Q Y) →
        ({Tlast} ∪ M).card ≤ 5 ∧ ∀ Y ∈ ({Tlast} ∪ M : Finset (LinIneq (Fin n))), Q Y := by
      intro M ⟨hc, hQM⟩
      refine ⟨(Finset.card_union_le _ _).trans (by simp; omega), fun Y hY ↦ ?_⟩
      rcases Finset.mem_union.mp hY with h1 | h2
      · simp only [Finset.mem_singleton] at h1; subst h1; exact hQTlast
      · exact hQM Y h2
    have hf := tI.frameWithAxioms (K := {Tlast}) (P' := fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) hP
    have h1 : ({Tlast} : Finset (LinIneq (Fin n))) ∪ ∅ = {Tlast} := by simp
    have h2 : ({Tlast} : Finset (LinIneq (Fin n))) ∪ {Ilast} =
        {Tlast, Ilast} := by ext x; simp
    simpa [h1, h2] using hf
  have hframe_last2 : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y)
      {Tlast, Ilast} {Tlast, LinIneq.zeroLeOne} := by
    let tc1 : CPTrace (F ∪ {Tlast}) (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y)
        {Ilast} {mIneq n aLast} :=
      (lemma_3_2_claim1_from_I haLast_lt).mono Finset.subset_union_right
        fun X ⟨hc, hY⟩ ↦ ⟨hc, fun Y hYX ↦ hQ Y (hY Y hYX)⟩
    have hP : ∀ M, (M.card ≤ 3 ∧ ∀ Y ∈ M, Q Y) →
        ({Tlast} ∪ M).card ≤ 5 ∧ ∀ Y ∈ ({Tlast} ∪ M : Finset (LinIneq (Fin n))), Q Y := by
      intro M ⟨hc, hQM⟩
      refine ⟨(Finset.card_union_le _ _).trans (by simp; omega), fun Y hY ↦ ?_⟩
      rcases Finset.mem_union.mp hY with h1 | h2
      · simp only [Finset.mem_singleton] at h1; subst h1; exact hQTlast
      · exact hQM Y h2
    have hf := tc1.frameWithAxioms (K := {Tlast}) (P' := fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y) hP
    have h1 : ({Tlast} : Finset (LinIneq (Fin n))) ∪ {Ilast} =
        {Tlast, Ilast} := by ext x; simp
    have h2 : ({Tlast} : Finset (LinIneq (Fin n))) ∪ {mIneq n aLast} =
        {Tlast, LinIneq.zeroLeOne} := by rw [hmLast_eq]; ext x; simp
    simpa [h1, h2] using hf
  let t_erase : CPTrace F (fun X ↦ X.card ≤ 5 ∧ ∀ Y ∈ X, Q Y)
      {Tlast, LinIneq.zeroLeOne} {LinIneq.zeroLeOne} :=
    CPTrace.single
      (IsCPStep.of_subset (Finset.singleton_subset_iff.mpr (by simp)))
      ⟨(Finset.card_insert_le _ _).trans (by simp), fun Y hY ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl
        · exact hQTlast
        · exact hQ01⟩
      ⟨by simp, fun Y hY ↦ by simp only [Finset.mem_singleton] at hY; subst hY; exact hQ01⟩
  exact ((t_reach.trans hframe_last1).trans hframe_last2).trans t_erase

/-- **Lemma 3.2 (with explicit coefficient and RHS bounds)**:
$\mathrm{CT}_n$ has a Cutting Planes refutation in inequality space at most `5`, where every
inequality in every configuration has coefficients bounded by $2^{n+1}$ and right-hand side
bounded by $2^{n+2} + n + 1$. -/
theorem lemma_3_2_bounded (n : ℕ) :
    ∃ π : CPSpaceDeriv (ctCP n),
      π.IsRefutation ∧ π.ineqSpace ≤ 5 ∧
      ∀ M ∈ π.configs, ∀ I ∈ M,
        CoeffBounded (2 ^ (n + 1)) I ∧ I.rhs.natAbs ≤ 2 ^ (n + 2) + n + 1 := by
  let Q : LinIneq (Fin n) → Prop := CoeffRhsBounded (2 ^ (n + 1)) (2 ^ (n + 2) + n + 1)
  have hCT : ∀ α : Fin n → Bool,
      CPTrace (ctCP n) (fun X ↦ X.card ≤ 3 ∧ ∀ Y ∈ X, Q Y) ∅ {ctIneq n α} := by
    intro α
    exact CPTrace.single
      (IsCPStep.of_axiom (ctIneq_mem_ctCP n α) (isInsertConfig_empty_singleton (ctIneq n α)))
      ⟨by simp, fun Y hY ↦ absurd hY (Finset.notMem_empty Y)⟩
      ⟨by simp, fun Y hY ↦ by
        simp only [Finset.mem_singleton] at hY; subst hY
        exact coeffRhsBounded_ctIneq n α⟩
  let t := refute_from_ct_traces (F := ctCP n) (Q := Q) (fun _ h ↦ h) hCT
  exact ⟨t.toCPSpaceDeriv, t.toCPSpaceDeriv_isRefutation (Finset.mem_singleton_self _),
    t.toCPSpaceDeriv_ineqSpace_le fun _ h ↦ h.1,
    fun M hM I hI ↦ (coeffRhsBounded_iff _ _ I).mp ((t.toCPSpaceDeriv_inv M hM).2 I hI)⟩

/-- **Lemma 3.2**: $\mathrm{CT}_n$ has a Cutting Planes refutation in space at most `5`. -/
theorem lemma_3_2 (n : ℕ) :
    ∃ π : CPSpaceDeriv (ctCP n), π.IsRefutation ∧ π.ineqSpace ≤ 5 := by
  rcases lemma_3_2_bounded n with ⟨π, href, hspace, _⟩
  exact ⟨π, href, hspace⟩

end Lemma32

end Papers.lipics_ccc_2015_433
