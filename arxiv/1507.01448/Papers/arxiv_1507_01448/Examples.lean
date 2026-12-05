module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Bae Jun, J. Kavikumar, Muhmmad Akram,
   "Characterizations of Fuzzy Fated Filters of $R_0$-algebras Based on Fuzzy Points",
   arXiv:1507.01448 (v1), https://arxiv.org/abs/1507.01448. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_01448.Characterizations

/-!
# Concrete Counterexamples and Finite $R_0$-Algebra Models

This module formalizes Examples 3.4, 3.7, 3.15, and 3.23 of Section 3 of Jun, Kavikumar, and
Akram (`arXiv:1507.01448v1`) on the canonical $6$-element linearly ordered non-Boolean
$R_0$-algebra `R0SixChain` ($0 < a < b < c < d < 1$) under standard Lean axioms:

1. Crisp fated filter verification `isFatedFilter_R0SixChain_cdf` for $\{c, d, 1\} \subseteq
   \mathrm{R0SixChain}$.
2. Example 3.4: `exampleMu` is a strong $(\in, \in \vee q_{0.4})$-fuzzy fated filter (hence an
   $(\in, \in \vee q_{0.4})$-fuzzy fated filter), whereas `exampleNu` is an
   $(\in, \in \vee q_{0.2})$-fuzzy fated filter that is not strong.
3. Example 3.7: `exampleNu` is not an $(\in, \in)$-fuzzy fated filter, showing the converse of
   Theorem 3.5 fails.
4. Example 3.15: explicit level subsets $U(\rho; t)$ of `exampleRho`, showing `exampleRho` is
   an $(\in, \in \vee q_{0.4})$-fuzzy fated filter but not an $(\in, \in \vee q_{0.3})$-fuzzy
   fated filter (converse of Theorem 3.14 fails).
5. Example 3.23: explicit generalized quasi-coincidence level sets
   $Q_{0.2}(\nu; t) = \mathrm{R0SixChain}$ for $t \in (0.5, 1]$ and
   $Q_{0.2}(\nu; t) = \{c, d, 1\}$ for $t \in (0.4, 0.5]$ are fated filters even though `exampleNu`
   is not a strong $(\in, \in \vee q_{0.2})$-fuzzy fated filter (converse of Corollary 3.22 fails).

## Main declarations

- `Papers.arxiv_1507_01448.isFatedFilter_R0SixChain_cdf`: $\{c, d, 1\}$ is a fated filter of
  `R0SixChain`.
- `Papers.arxiv_1507_01448.exampleMu`,
  `Papers.arxiv_1507_01448.isStrongInOrQuasiKFuzzyFatedFilter_exampleMu`,
  `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_exampleMu`,
  `Papers.arxiv_1507_01448.exampleNu`,
  `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_exampleNu`,
  `Papers.arxiv_1507_01448.not_isStrongInOrQuasiKFuzzyFatedFilter_exampleNu`: Example 3.4.
- `Papers.arxiv_1507_01448.not_isFuzzyFatedFilter_exampleNu`: Example 3.7.
- `Papers.arxiv_1507_01448.exampleRho`,
  `Papers.arxiv_1507_01448.levelSet_exampleRho_of_mem_Ioc_mid`,
  `Papers.arxiv_1507_01448.levelSet_exampleRho_of_mem_Ioc_low`,
  `Papers.arxiv_1507_01448.levelSet_exampleRho_of_mem_Ioc_bot`,
  `Papers.arxiv_1507_01448.isInOrQuasiKFuzzyFatedFilter_exampleRho`,
  `Papers.arxiv_1507_01448.not_isInOrQuasiKFuzzyFatedFilter_exampleRho`: Example 3.15.
- `Papers.arxiv_1507_01448.quasiKLevelSet_exampleNu_of_mem_Ioc_high`,
  `Papers.arxiv_1507_01448.isFatedFilter_quasiKLevelSet_exampleNu_of_mem_Ioc_high`,
  `Papers.arxiv_1507_01448.quasiKLevelSet_exampleNu_of_mem_Ioc_mid`,
  `Papers.arxiv_1507_01448.isFatedFilter_quasiKLevelSet_exampleNu_of_mem_Ioc_mid`: Example 3.23.

## Source correspondence

Compiled source `mysample.tex` (`arXiv:1507.01448v1`):
- Example 3.4 (lines 316–386): `isFatedFilter_R0SixChain_cdf`, `exampleMu`,
  `isStrongInOrQuasiKFuzzyFatedFilter_exampleMu`, `isInOrQuasiKFuzzyFatedFilter_exampleMu`,
  `exampleNu`, `isInOrQuasiKFuzzyFatedFilter_exampleNu`,
  `not_isStrongInOrQuasiKFuzzyFatedFilter_exampleNu`.
- Example 3.7 (lines 406–409): `not_isFuzzyFatedFilter_exampleNu`.
- Example 3.15 (lines 562–583): `exampleRho`, `levelSet_exampleRho_of_mem_Ioc_mid`,
  `levelSet_exampleRho_of_mem_Ioc_low`, `levelSet_exampleRho_of_mem_Ioc_bot`,
  `isInOrQuasiKFuzzyFatedFilter_exampleRho`, `not_isInOrQuasiKFuzzyFatedFilter_exampleRho`.
- Example 3.23 (lines 727–739):
  `quasiKLevelSet_exampleNu_of_mem_Ioc_high`,
  `isFatedFilter_quasiKLevelSet_exampleNu_of_mem_Ioc_high`,
  `quasiKLevelSet_exampleNu_of_mem_Ioc_mid`,
  `isFatedFilter_quasiKLevelSet_exampleNu_of_mem_Ioc_mid`.
-/

public section

namespace Papers.arxiv_1507_01448

open FuzzySet

section R0SixChainFilter

/-- Decidable fated-filter closure check for $\{c, d, 1\}$ on `R0SixChain`. -/
private theorem r0SixChain_cdf_closure :
    ∀ x y u : R0SixChain,
      (u = .c ∨ u = .d ∨ u = .one) →
      (u ⇨ ((x ⇨ y) ⇨ x) = .c ∨ u ⇨ ((x ⇨ y) ⇨ x) = .d ∨ u ⇨ ((x ⇨ y) ⇨ x) = .one) →
      (x = .c ∨ x = .d ∨ x = .one) := by
  decide

/-- The subset $\{c, d, 1\}$ of `R0SixChain` is a fated filter. -/
theorem isFatedFilter_R0SixChain_cdf :
    IsFatedFilter ({R0SixChain.c, R0SixChain.d, R0SixChain.one} : Set R0SixChain) := by
  rw [isFatedFilter_iff]
  refine ⟨?_, fun x y u hu himp ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (Or.inr rfl)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu himp ⊢
    exact r0SixChain_cdf_closure x y u hu himp

end R0SixChainFilter

section Example3_4

/-- Fuzzy subset $\mu$ on `R0SixChain` in Example 3.4:
$\mu(1) = 0.7$, $\mu(c) = 0.6$, $\mu(d) = 0.4$, and $\mu(0) = \mu(a) = \mu(b) = 0.2$. -/
noncomputable def exampleMu : LFuzzySet unitInterval R0SixChain where
  memGrade
    | .zero => ⟨1 / 5, by norm_num, by norm_num⟩
    | .a => ⟨1 / 5, by norm_num, by norm_num⟩
    | .b => ⟨1 / 5, by norm_num, by norm_num⟩
    | .c => ⟨3 / 5, by norm_num, by norm_num⟩
    | .d => ⟨2 / 5, by norm_num, by norm_num⟩
    | .one => ⟨7 / 10, by norm_num, by norm_num⟩

/-- Evaluation of `exampleMu` at `0`. -/
@[simp]
lemma exampleMu_apply_zero : (exampleMu .zero : ℝ) = 1 / 5 := by
  simp [exampleMu]

/-- Evaluation of `exampleMu` at `a`. -/
@[simp]
lemma exampleMu_apply_a : (exampleMu .a : ℝ) = 1 / 5 := by
  simp [exampleMu]

/-- Evaluation of `exampleMu` at `b`. -/
@[simp]
lemma exampleMu_apply_b : (exampleMu .b : ℝ) = 1 / 5 := by
  simp [exampleMu]

/-- Evaluation of `exampleMu` at `c`. -/
@[simp]
lemma exampleMu_apply_c : (exampleMu .c : ℝ) = 3 / 5 := by
  simp [exampleMu]

/-- Evaluation of `exampleMu` at `d`. -/
@[simp]
lemma exampleMu_apply_d : (exampleMu .d : ℝ) = 2 / 5 := by
  simp [exampleMu]

/-- Evaluation of `exampleMu` at `1`. -/
@[simp]
lemma exampleMu_apply_one : (exampleMu .one : ℝ) = 7 / 10 := by
  simp [exampleMu]

/-- Integer-scaled scores $10 \mu(x)$ for `exampleMu` used for kernel decidability. -/
private def exampleMuScore : R0SixChain → ℕ
  | .zero => 2
  | .a => 2
  | .b => 2
  | .c => 6
  | .d => 4
  | .one => 7

private lemma exampleMuScore_cast (z : R0SixChain) :
    (exampleMuScore z : ℝ) = 10 * (exampleMu z : ℝ) := by
  cases z <;> simp [exampleMuScore] <;> norm_num

private theorem exampleMuScore_peirce_ineq :
    ∀ x u y : R0SixChain,
      min (min (exampleMuScore (u ⇨ ((x ⇨ y) ⇨ x))) (exampleMuScore u)) 3 ≤
        exampleMuScore x := by
  decide

/-- Auxiliary inequality `(2)` of Theorem 3.8 for `exampleMu` at $k = 0.4$
($(1 - k)/2 = 0.3$). -/
private lemma exampleMu_peirce_ineq (x u y : R0SixChain) :
    min (min (exampleMu (u ⇨ ((x ⇨ y) ⇨ x)) : ℝ) (exampleMu u : ℝ)) (3 / 10) ≤
      (exampleMu x : ℝ) := by
  have hnat :
      ((min (min (exampleMuScore (u ⇨ ((x ⇨ y) ⇨ x))) (exampleMuScore u)) 3 : ℕ) : ℝ) ≤
        (exampleMuScore x : ℝ) :=
    Nat.cast_le.mpr (exampleMuScore_peirce_ineq x u y)
  simp only [Nat.cast_min, Nat.cast_ofNat, exampleMuScore_cast] at hnat
  have h10 :
      min (min (10 * (exampleMu (u ⇨ ((x ⇨ y) ⇨ x)) : ℝ)) (10 * (exampleMu u : ℝ)))
        (10 * (3 / 10 : ℝ)) ≤ 10 * (exampleMu x : ℝ) := by
    linarith
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 10),
    ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 10)] at h10
  linarith

/-- **Example 3.4** (first part): `exampleMu` is a strong
$(\in, \in \vee q_{0.4})$-fuzzy fated filter of `R0SixChain`. -/
theorem isStrongInOrQuasiKFuzzyFatedFilter_exampleMu :
    IsStrongInOrQuasiKFuzzyFatedFilter (2 / 5) exampleMu := by
  rw [isStrongInOrQuasiKFuzzyFatedFilter_iff]
  refine ⟨fun x ↦ ?_, fun x u y t s ht0 ht1 hs0 hs1 himp hu ↦ ?_⟩
  · rw [← Subtype.coe_le_coe]
    change (exampleMu x : ℝ) ≤ (exampleMu .one : ℝ)
    cases x <;> simp <;> norm_num
  · have hmin : min (min t s) (3 / 10) ≤ (exampleMu x : ℝ) :=
      (min_le_min_right _ (min_le_min himp hu)).trans (exampleMu_peirce_ineq x u y)
    by_cases hts : min t s ≤ 3 / 10
    · left
      rw [min_eq_left hts] at hmin
      exact hmin
    · right
      push Not at hts
      rw [min_eq_right hts.le] at hmin
      simp only [FuzzyPoint.quasiCoincidentK_iff]
      linarith

/-- **Example 3.4** (first part): `exampleMu` is an
$(\in, \in \vee q_{0.4})$-fuzzy fated filter of `R0SixChain`. -/
theorem isInOrQuasiKFuzzyFatedFilter_exampleMu :
    IsInOrQuasiKFuzzyFatedFilter (2 / 5) exampleMu :=
  isStrongInOrQuasiKFuzzyFatedFilter_exampleMu.isInOrQuasiKFuzzyFatedFilter

/-- Fuzzy subset $\nu$ on `R0SixChain` in Example 3.4:
$\nu(c) = \nu(d) = 0.8$, $\nu(1) = 0.7$, and $\nu(0) = \nu(a) = \nu(b) = 0.3$. -/
noncomputable def exampleNu : LFuzzySet unitInterval R0SixChain where
  memGrade
    | .zero => ⟨3 / 10, by norm_num, by norm_num⟩
    | .a => ⟨3 / 10, by norm_num, by norm_num⟩
    | .b => ⟨3 / 10, by norm_num, by norm_num⟩
    | .c => ⟨4 / 5, by norm_num, by norm_num⟩
    | .d => ⟨4 / 5, by norm_num, by norm_num⟩
    | .one => ⟨7 / 10, by norm_num, by norm_num⟩

/-- Evaluation of `exampleNu` at `0`. -/
@[simp]
lemma exampleNu_apply_zero : (exampleNu .zero : ℝ) = 3 / 10 := by
  simp [exampleNu]

/-- Evaluation of `exampleNu` at `a`. -/
@[simp]
lemma exampleNu_apply_a : (exampleNu .a : ℝ) = 3 / 10 := by
  simp [exampleNu]

/-- Evaluation of `exampleNu` at `b`. -/
@[simp]
lemma exampleNu_apply_b : (exampleNu .b : ℝ) = 3 / 10 := by
  simp [exampleNu]

/-- Evaluation of `exampleNu` at `c`. -/
@[simp]
lemma exampleNu_apply_c : (exampleNu .c : ℝ) = 4 / 5 := by
  simp [exampleNu]

/-- Evaluation of `exampleNu` at `d`. -/
@[simp]
lemma exampleNu_apply_d : (exampleNu .d : ℝ) = 4 / 5 := by
  simp [exampleNu]

/-- Evaluation of `exampleNu` at `1`. -/
@[simp]
lemma exampleNu_apply_one : (exampleNu .one : ℝ) = 7 / 10 := by
  simp [exampleNu]

/-- Integer-scaled scores $10 \nu(x)$ for `exampleNu` used for kernel decidability. -/
private def exampleNuScore : R0SixChain → ℕ
  | .zero => 3
  | .a => 3
  | .b => 3
  | .c => 8
  | .d => 8
  | .one => 7

private lemma exampleNuScore_cast (z : R0SixChain) :
    (exampleNuScore z : ℝ) = 10 * (exampleNu z : ℝ) := by
  cases z <;> simp [exampleNuScore] <;> norm_num

private theorem exampleNuScore_peirce_ineq :
    ∀ x u y : R0SixChain,
      min (min (exampleNuScore (u ⇨ ((x ⇨ y) ⇨ x))) (exampleNuScore u)) 4 ≤
        exampleNuScore x := by
  decide

/-- **Example 3.4** (second part): `exampleNu` is an
$(\in, \in \vee q_{0.2})$-fuzzy fated filter of `R0SixChain`. -/
theorem isInOrQuasiKFuzzyFatedFilter_exampleNu :
    IsInOrQuasiKFuzzyFatedFilter (1 / 5) exampleNu := by
  rw [isInOrQuasiKFuzzyFatedFilter_iff_min (by norm_num) (by norm_num)]
  refine ⟨fun x ↦ ?_, fun x u y ↦ ?_⟩
  · change min (exampleNu x : ℝ) ((1 - (1 / 5 : ℝ)) / 2) ≤ (exampleNu .one : ℝ)
    cases x <;> simp <;> norm_num
  · have hnat :
        ((min (min (exampleNuScore (u ⇨ ((x ⇨ y) ⇨ x))) (exampleNuScore u)) 4 : ℕ) : ℝ) ≤
          (exampleNuScore x : ℝ) :=
      Nat.cast_le.mpr (exampleNuScore_peirce_ineq x u y)
    simp only [Nat.cast_min, Nat.cast_ofNat, exampleNuScore_cast] at hnat
    have h10 :
        min (min (10 * (exampleNu (u ⇨ ((x ⇨ y) ⇨ x)) : ℝ)) (10 * (exampleNu u : ℝ)))
          (10 * ((1 - (1 / 5 : ℝ)) / 2)) ≤ 10 * (exampleNu x : ℝ) := by
      linarith
    rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 10),
      ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 10)] at h10
    linarith

/-- **Example 3.4** (second part): `exampleNu` is not a strong
$(\in, \in \vee q_{0.2})$-fuzzy fated filter of `R0SixChain` since
$\nu(c) = 0.8 > 0.7 = \nu(1)$. -/
theorem not_isStrongInOrQuasiKFuzzyFatedFilter_exampleNu :
    ¬ IsStrongInOrQuasiKFuzzyFatedFilter (1 / 5) exampleNu := by
  intro h
  have htop := (isStrongInOrQuasiKFuzzyFatedFilter_iff.mp h).1 .c
  have hle : (exampleNu .c : ℝ) ≤ (exampleNu .one : ℝ) := Subtype.coe_le_coe.mpr htop
  simp only [exampleNu_apply_c, exampleNu_apply_one] at hle
  norm_num at hle

end Example3_4

section Example3_7

/-- **Example 3.7**: The $(\in, \in \vee q_{0.2})$-fuzzy fated filter `exampleNu` of `R0SixChain`
is not an $(\in, \in)$-fuzzy fated filter because $c_{0.8} \in \nu$ whereas $1_{0.8} \notin \nu$. -/
theorem not_isFuzzyFatedFilter_exampleNu : ¬ IsFuzzyFatedFilter exampleNu := by
  intro h
  have hc :
      (FuzzyPoint.mk R0SixChain.c (4 / 5) (by norm_num) (by norm_num)).BelongTo exampleNu := by
    simp [FuzzyPoint.belongTo_iff, exampleNu_apply_c]
  have htop := (isFuzzyFatedFilter_iff.mp h).1 R0SixChain.c (4 / 5) (by norm_num) (by norm_num) hc
  simp only [FuzzyPoint.belongTo_iff] at htop
  change (4 / 5 : ℝ) ≤ (exampleNu .one : ℝ) at htop
  simp only [exampleNu_apply_one] at htop
  norm_num at htop

end Example3_7

section Example3_15

/-- Fuzzy subset $\rho$ on `R0SixChain` in Example 3.15:
$\rho(d) = 0.9$, $\rho(c) = 0.7$, $\rho(1) = 0.3$, and $\rho(0) = \rho(a) = \rho(b) = 0.1$. -/
noncomputable def exampleRho : LFuzzySet unitInterval R0SixChain where
  memGrade
    | .zero => ⟨1 / 10, by norm_num, by norm_num⟩
    | .a => ⟨1 / 10, by norm_num, by norm_num⟩
    | .b => ⟨1 / 10, by norm_num, by norm_num⟩
    | .c => ⟨7 / 10, by norm_num, by norm_num⟩
    | .d => ⟨9 / 10, by norm_num, by norm_num⟩
    | .one => ⟨3 / 10, by norm_num, by norm_num⟩

/-- Evaluation of `exampleRho` at `0`. -/
@[simp]
lemma exampleRho_apply_zero : (exampleRho .zero : ℝ) = 1 / 10 := by
  simp [exampleRho]

/-- Evaluation of `exampleRho` at `a`. -/
@[simp]
lemma exampleRho_apply_a : (exampleRho .a : ℝ) = 1 / 10 := by
  simp [exampleRho]

/-- Evaluation of `exampleRho` at `b`. -/
@[simp]
lemma exampleRho_apply_b : (exampleRho .b : ℝ) = 1 / 10 := by
  simp [exampleRho]

/-- Evaluation of `exampleRho` at `c`. -/
@[simp]
lemma exampleRho_apply_c : (exampleRho .c : ℝ) = 7 / 10 := by
  simp [exampleRho]

/-- Evaluation of `exampleRho` at `d`. -/
@[simp]
lemma exampleRho_apply_d : (exampleRho .d : ℝ) = 9 / 10 := by
  simp [exampleRho]

/-- Evaluation of `exampleRho` at `1`. -/
@[simp]
lemma exampleRho_apply_one : (exampleRho .one : ℝ) = 3 / 10 := by
  simp [exampleRho]

/-- **Example 3.15** (level subset formula 1): for $t \in (0.3, 0.35]$,
$U(\rho; t) = \{c, d\}$. -/
theorem levelSet_exampleRho_of_mem_Ioc_mid {t : ℝ} (ht : t ∈ Set.Ioc (3 / 10 : ℝ) (7 / 20)) :
    levelSet exampleRho t = {.c, .d} := by
  rcases ht with ⟨ht0, ht1⟩
  ext x
  cases x
  · simp only [mem_levelSet_iff, exampleRho_apply_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_a, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_b, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_c, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_d, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_one, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith

/-- **Example 3.15** (level subset formula 2): for $t \in (0.1, 0.3]$,
$U(\rho; t) = \{c, d, 1\}$. -/
theorem levelSet_exampleRho_of_mem_Ioc_low {t : ℝ} (ht : t ∈ Set.Ioc (1 / 10 : ℝ) (3 / 10)) :
    levelSet exampleRho t = {.c, .d, .one} := by
  rcases ht with ⟨ht0, ht1⟩
  ext x
  cases x
  · simp only [mem_levelSet_iff, exampleRho_apply_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_a, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_b, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_le]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_c, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_d, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true, true_or, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_one, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true, iff_true]; linarith

/-- **Example 3.15** (level subset formula 3): for $t \in (0, 0.1]$,
$U(\rho; t) = \mathrm{R0SixChain}$. -/
theorem levelSet_exampleRho_of_mem_Ioc_bot {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 10)) :
    levelSet exampleRho t = Set.univ := by
  rcases ht with ⟨_, ht1⟩
  ext x
  cases x
  · simp only [mem_levelSet_iff, exampleRho_apply_zero, Set.mem_univ, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_a, Set.mem_univ, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_b, Set.mem_univ, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_c, Set.mem_univ, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_d, Set.mem_univ, iff_true]; linarith
  · simp only [mem_levelSet_iff, exampleRho_apply_one, Set.mem_univ, iff_true]; linarith

/-- **Example 3.15** (positive part): `exampleRho` is an
$(\in, \in \vee q_{0.4})$-fuzzy fated filter of `R0SixChain`. -/
theorem isInOrQuasiKFuzzyFatedFilter_exampleRho :
    IsInOrQuasiKFuzzyFatedFilter (2 / 5) exampleRho := by
  rw [isInOrQuasiKFuzzyFatedFilter_iff_levelSet (by norm_num) (by norm_num)]
  intro t ht0 ht1
  by_cases ht_low : t ≤ 1 / 10
  · rw [levelSet_exampleRho_of_mem_Ioc_bot ⟨ht0, ht_low⟩]
    exact Or.inr isFatedFilter_univ
  · push Not at ht_low
    rw [levelSet_exampleRho_of_mem_Ioc_low ⟨ht_low, by linarith⟩]
    exact Or.inr isFatedFilter_R0SixChain_cdf

/-- **Example 3.15** (negative part): `exampleRho` is not an
$(\in, \in \vee q_{0.3})$-fuzzy fated filter of `R0SixChain`, since
$U(\rho; 0.35) = \{c, d\}$ does not contain $1$. -/
theorem not_isInOrQuasiKFuzzyFatedFilter_exampleRho :
    ¬ IsInOrQuasiKFuzzyFatedFilter (3 / 10) exampleRho := by
  intro h
  have hlev := (isInOrQuasiKFuzzyFatedFilter_iff_levelSet (by norm_num) (by norm_num)).mp h
    (7 / 20) (by norm_num) (by norm_num)
  rw [levelSet_exampleRho_of_mem_Ioc_mid ⟨by norm_num, le_rfl⟩] at hlev
  rcases hlev with hemp | hFF
  · have hc : R0SixChain.c ∈ ({R0SixChain.c, R0SixChain.d} : Set R0SixChain) := by simp
    rw [hemp] at hc
    exact hc
  · have htop : (⊤ : R0SixChain) ∈ ({R0SixChain.c, R0SixChain.d} : Set R0SixChain) := hFF.top_mem
    change R0SixChain.one ∈ ({R0SixChain.c, R0SixChain.d} : Set R0SixChain) at htop
    simp at htop

end Example3_15

section Example3_23

/-- **Example 3.23** (high range): for $t \in (0.5, 1]$,
$Q_{0.2}(\nu; t) = \mathrm{R0SixChain}$. -/
theorem quasiKLevelSet_exampleNu_of_mem_Ioc_high {t : ℝ} (ht : t ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    quasiKLevelSet (1 / 5) exampleNu t = Set.univ := by
  rcases ht with ⟨ht0, _⟩
  ext x
  cases x
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_zero, Set.mem_univ, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_a, Set.mem_univ, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_b, Set.mem_univ, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_c, Set.mem_univ, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_d, Set.mem_univ, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_one, Set.mem_univ, iff_true]; linarith

/-- **Example 3.23** (high range): for $t \in (0.5, 1]$,
$Q_{0.2}(\nu; t)$ is a fated filter of `R0SixChain`. -/
theorem isFatedFilter_quasiKLevelSet_exampleNu_of_mem_Ioc_high {t : ℝ}
    (ht : t ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    IsFatedFilter (quasiKLevelSet (1 / 5) exampleNu t) := by
  rw [quasiKLevelSet_exampleNu_of_mem_Ioc_high ht]
  exact isFatedFilter_univ

/-- **Example 3.23** (mid range): for $t \in (0.4, 0.5]$,
$Q_{0.2}(\nu; t) = \{c, d, 1\}$. -/
theorem quasiKLevelSet_exampleNu_of_mem_Ioc_mid {t : ℝ} (ht : t ∈ Set.Ioc (2 / 5 : ℝ) (1 / 2)) :
    quasiKLevelSet (1 / 5) exampleNu t = {.c, .d, .one} := by
  rcases ht with ⟨ht0, ht1⟩
  ext x
  cases x
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_lt]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_a, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_lt]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_b, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false, not_lt]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_c, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_d, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true, true_or, iff_true]; linarith
  · simp only [mem_quasiKLevelSet_iff, exampleNu_apply_one, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true, iff_true]; linarith

/-- **Example 3.23** (mid range): for $t \in (0.4, 0.5]$,
$Q_{0.2}(\nu; t)$ is a fated filter of `R0SixChain`. -/
theorem isFatedFilter_quasiKLevelSet_exampleNu_of_mem_Ioc_mid {t : ℝ}
    (ht : t ∈ Set.Ioc (2 / 5 : ℝ) (1 / 2)) :
    IsFatedFilter (quasiKLevelSet (1 / 5) exampleNu t) := by
  rw [quasiKLevelSet_exampleNu_of_mem_Ioc_mid ht]
  exact isFatedFilter_R0SixChain_cdf

end Example3_23

end Papers.arxiv_1507_01448
