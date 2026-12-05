module
/- Source paper attribution (adapted work):
Authors: Jerico B. Bacani and Julius Fergy T. Rabago.
Title: "On Linear Recursive Sequences with Coefficients in Arithmetic-Geometric Progressions",
arXiv:1503.05301 (arXiv:1503.05301v1), https://arxiv.org/abs/1503.05301.
Copyright © 2014 Jerico B. Bacani and Julius Fergy T. Rabago. This is an open access article
distributed under the Creative Commons Attribution License, which permits unrestricted use,
distribution, and reproduction in any medium, provided the original work is properly cited.
Source license: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
https://creativecommons.org/licenses/by/3.0/
(legal code: https://creativecommons.org/licenses/by/3.0/legalcode).
Provided "as-is" without warranties of any kind; see Sections 5–6 (Disclaimer of Warranties and
Limitation on Liability) of CC BY 3.0. Adaptation notice: this Lean 4 module is an AI-generated
formalization adapted and modified from the source preprint. Non-endorsement notice: neither the
authors nor any licensor endorses this adaptation or its use; nothing herein implies endorsement. -/

public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Classical Integer Sequences: Jacobsthal, Pell, and Balancing Numbers

This module formalizes under standard Lean axioms the classical second-order integer sequences,
characteristic roots, Diophantine characterizations, Binet formulas, and printed-formula checks
appearing in Section 2 of Jerico B. Bacani and Julius Fergy T. Rabago, *On Linear Recursive
Sequences with Coefficients in Arithmetic-Geometric Progressions* (`arXiv:1503.05301v1`), reusing
`Nat.fib`, `Real.goldenRatio`, and `Real.goldenConj` from Mathlib.

## Main declarations

- **Jacobsthal sequence**:
  - `Papers.arxiv_1503_05301.jacobsthal`, `Papers.arxiv_1503_05301.jacobsthal_def`,
    `Papers.arxiv_1503_05301.jacobsthal_zero`, `Papers.arxiv_1503_05301.jacobsthal_one`,
    `Papers.arxiv_1503_05301.jacobsthal_add_two`, benchmark values
    `Papers.arxiv_1503_05301.jacobsthal_two` through `Papers.arxiv_1503_05301.jacobsthal_six`,
    integer closed form `Papers.arxiv_1503_05301.three_mul_cast_jacobsthal_int`, and real closed
    form `Papers.arxiv_1503_05301.cast_jacobsthal_real`.
- **Pell sequence and the silver ratio**:
  - `Papers.arxiv_1503_05301.pellNum`, `Papers.arxiv_1503_05301.pellNum_def`,
    `Papers.arxiv_1503_05301.pellNum_zero`, `Papers.arxiv_1503_05301.pellNum_one`,
    `Papers.arxiv_1503_05301.pellNum_add_two`, and benchmark values
    `Papers.arxiv_1503_05301.pellNum_two`, `Papers.arxiv_1503_05301.pellNum_three`,
    `Papers.arxiv_1503_05301.pellNum_four`.
  - `Papers.arxiv_1503_05301.silverRatio` ($1 + \sqrt{2}$) and `Papers.arxiv_1503_05301.silverConj`
    ($1 - \sqrt{2}$), algebraic identities `Papers.arxiv_1503_05301.silverRatio_add_silverConj`,
    `Papers.arxiv_1503_05301.silverRatio_sub_silverConj`,
    `Papers.arxiv_1503_05301.silverRatio_mul_silverConj`, `Papers.arxiv_1503_05301.silverRatio_sq`,
    `Papers.arxiv_1503_05301.silverConj_sq`, `Papers.arxiv_1503_05301.two_sub_silverRatio`, exact
    Binet formula `Papers.arxiv_1503_05301.cast_pellNum_real`, and printed-formula discrepancy check
    `Papers.arxiv_1503_05301.printed_pell_formula_counterexample`.
- **Behera--Panda balancing numbers and balancers**:
  - Genuine Diophantine predicates `Papers.arxiv_1503_05301.IsBalancingPair` and
    `Papers.arxiv_1503_05301.IsBalancingNumber`, Pell characterization
    `Papers.arxiv_1503_05301.isBalancingPair_iff_pell`, and concrete benchmark witnesses for $(1,
    0)$, $(6, 2)$, $(35, 14)$, and $(204, 84)$ together with negative checks at $0$ and $2$.
  - Companion-pair recurrence `Papers.arxiv_1503_05301.balancingPairStep`,
    `Papers.arxiv_1503_05301.balancingCompanion`, `Papers.arxiv_1503_05301.balancingNum`, and
    explicit balancer sequence `Papers.arxiv_1503_05301.balancerNum`, proving the second-order
    recurrence `Papers.arxiv_1503_05301.cast_balancingNum_add_two`,
    `Papers.arxiv_1503_05301.balancingNum_add_two`, and
    `Papers.arxiv_1503_05301.cast_balancingNum_succ_of_two_le`, the Pell identity
    `Papers.arxiv_1503_05301.balancingCompanion_sq_eq`, positivity
    `Papers.arxiv_1503_05301.balancingNum_pos`, lower bound
    `Papers.arxiv_1503_05301.two_mul_balancingNum_add_one_le_companion`, parity
    `Papers.arxiv_1503_05301.even_balancingCompanion_sub`, and the Diophantine bridge
    `Papers.arxiv_1503_05301.isBalancingPair_balancingNum` and
    `Papers.arxiv_1503_05301.isBalancingNumber_balancingNum`.
  - Characteristic roots `Papers.arxiv_1503_05301.balancingRootPos` ($3 + 2\sqrt{2}$) and
    `Papers.arxiv_1503_05301.balancingRootNeg` ($3 - 2\sqrt{2}$), quadratic equation
    `Papers.arxiv_1503_05301.balancingRootPos_quad` and
    `Papers.arxiv_1503_05301.balancingRootNeg_quad`, printed-sign check
    `Papers.arxiv_1503_05301.balancingRootPos_printed_quad_ne_zero`, and exact Binet formula
    `Papers.arxiv_1503_05301.cast_balancingNum_real`.
- **Even-index Fibonacci Binet formula**:
  - `Papers.arxiv_1503_05301.cast_fib_two_mul_real`, expressing $F_{2n}$ as $\bigl(((3 +
    \sqrt{5})/2)^n - ((3 - \sqrt{5})/2)^n\bigr)/\sqrt{5}$.

## Source correspondence

- `arXiv:1503.05301v1`, Section 2:
  - Remark 2.3 (lines 376--395): Fibonacci and Jacobsthal specializations (`jacobsthal`,
    `three_mul_cast_jacobsthal_int`, `cast_jacobsthal_real`).
  - Example 2.4 (1) (lines 402--410): Pell sequence and silver-ratio Binet formula (`pellNum`,
    `silverRatio`, `silverConj`, `cast_pellNum_real`, `printed_pell_formula_counterexample`).
  - Example 2.4 (2) (lines 411--428): Behera--Panda balancing numbers, balancers, second-order
    recurrence, and Binet formula (`IsBalancingPair`, `IsBalancingNumber`,
    `isBalancingPair_iff_pell`, `balancingNum`, `balancerNum`, `isBalancingPair_balancingNum`,
    `balancingRootPos`, `balancingRootNeg`, `cast_balancingNum_real`).
  - Remark 2.7 (lines 458--468, Eq. (22)): Even-index Fibonacci closed form
    (`cast_fib_two_mul_real`).

## Formalization notes

Two minor printed-formula discrepancies in Example 2.4 of `arXiv:1503.05301v1` are recorded and
accompanied by explicit counterexamples alongside the repaired statements:
1. In Example 2.4 (1) (lines 408--410), the printed display defines $\sigma = (1 + \sqrt{2})/2$ and
   writes $(\sigma^{n-1} - (1 - \sigma)^{n-1})/\sqrt{2}$ for $P_{n-1}$ (with $x_{n+1} = 2x_n -
   x_{n-1}$ on line 402 for $x_{n+1} = 2x_n + x_{n-1}$). For $n - 1 = 2$, this expression equals $1
   \neq 2 = P_2$ (`printed_pell_formula_counterexample`); using the silver ratio $1 + \sqrt{2}$ and
   its conjugate $1 - \sqrt{2}$ yields the exact formula $P_n = ((1 + \sqrt{2})^n - (1 -
   \sqrt{2})^n)/(2\sqrt{2})$ (`cast_pellNum_real`).
2. In Example 2.4 (2) (line 427), the characteristic roots $\lambda_{1,2} = 3 \pm 2\sqrt{2}$ of
   $B_{n+1} = 6 B_n - B_{n-1}$ satisfy $x^2 - 6x + 1 = 0$ (`balancingRootPos_quad`,
   `balancingRootNeg_quad`), whereas the printed quadratic $x^2 - 6x - 1$ evaluates to $-2 \neq 0$
   at $3 \pm 2\sqrt{2}$ (`balancingRootPos_printed_quad_ne_zero`,
   `balancingRootNeg_printed_quad_ne_zero`).
-/

public section

namespace Papers.arxiv_1503_05301

/-! ### 1. Jacobsthal numbers -/

/-- The Jacobsthal sequence $J_n$, defined recursively by $J_0 = 0$, $J_1 = 1$, and
$J_{n + 2} = J_{n + 1} + 2 J_n$. -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- Recursive unfolding equation for `Papers.arxiv_1503_05301.jacobsthal`. -/
theorem jacobsthal_def (n : ℕ) :
    jacobsthal n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem jacobsthal_zero : jacobsthal 0 = 0 := by
  rfl

@[simp, grind =]
theorem jacobsthal_one : jacobsthal 1 = 1 := by
  rfl

@[simp, grind =]
theorem jacobsthal_add_two (n : ℕ) :
    jacobsthal (n + 2) = jacobsthal (n + 1) + 2 * jacobsthal n := by
  rfl

/-- Benchmark evaluation $J_2 = 1$. -/
theorem jacobsthal_two : jacobsthal 2 = 1 := by
  rfl

/-- Benchmark evaluation $J_3 = 3$. -/
theorem jacobsthal_three : jacobsthal 3 = 3 := by
  rfl

/-- Benchmark evaluation $J_4 = 5$. -/
theorem jacobsthal_four : jacobsthal 4 = 5 := by
  rfl

/-- Benchmark evaluation $J_5 = 11$. -/
theorem jacobsthal_five : jacobsthal 5 = 11 := by
  rfl

/-- Benchmark evaluation $J_6 = 21$. -/
theorem jacobsthal_six : jacobsthal 6 = 21 := by
  rfl

/-- Division-free integer closed form $3 J_n = 2^n - (-1)^n$ for the Jacobsthal numbers. -/
theorem three_mul_cast_jacobsthal_int (n : ℕ) :
    3 * (jacobsthal n : ℤ) = 2 ^ n - (-1 : ℤ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more k ih0 ih1 =>
    rw [jacobsthal_add_two]
    push_cast
    calc
      3 * ((jacobsthal (k + 1) : ℤ) + 2 * (jacobsthal k : ℤ))
        = 3 * (jacobsthal (k + 1) : ℤ) + 2 * (3 * (jacobsthal k : ℤ)) := by ring
      _ = (2 ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) + 2 * (2 ^ k - (-1 : ℤ) ^ k) := by rw [ih1, ih0]
      _ = 2 ^ (k + 2) - (-1 : ℤ) ^ (k + 2) := by ring

/-- Real Binet closed form $J_n = (2^n - (-1)^n) / 3$ for the Jacobsthal numbers. -/
theorem cast_jacobsthal_real (n : ℕ) :
    (jacobsthal n : ℝ) = (2 ^ n - (-1 : ℝ) ^ n) / 3 := by
  have h : ((3 * (jacobsthal n : ℤ) : ℤ) : ℝ) = ((2 ^ n - (-1 : ℤ) ^ n : ℤ) : ℝ) :=
    congrArg Int.cast (three_mul_cast_jacobsthal_int n)
  push_cast at h
  linarith

/-! ### 2. Pell numbers and the silver ratio -/

/-- The Pell sequence $P_n$, defined recursively by $P_0 = 0$, $P_1 = 1$, and
$P_{n + 2} = 2 P_{n + 1} + P_n$. -/
def pellNum : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellNum (n + 1) + pellNum n

/-- Recursive unfolding equation for `Papers.arxiv_1503_05301.pellNum`. -/
theorem pellNum_def (n : ℕ) :
    pellNum n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => 2 * pellNum (n + 1) + pellNum n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem pellNum_zero : pellNum 0 = 0 := by
  rfl

@[simp, grind =]
theorem pellNum_one : pellNum 1 = 1 := by
  rfl

@[simp, grind =]
theorem pellNum_add_two (n : ℕ) :
    pellNum (n + 2) = 2 * pellNum (n + 1) + pellNum n := by
  rfl

/-- Benchmark evaluation $P_2 = 2$. -/
theorem pellNum_two : pellNum 2 = 2 := by
  rfl

/-- Benchmark evaluation $P_3 = 5$. -/
theorem pellNum_three : pellNum 3 = 5 := by
  rfl

/-- Benchmark evaluation $P_4 = 12$. -/
theorem pellNum_four : pellNum 4 = 12 := by
  rfl

/-- The silver ratio $\delta_S = 1 + \sqrt{2}$, the dominant root of $X^2 - 2X - 1$. -/
noncomputable def silverRatio : ℝ :=
  1 + √2

/-- The conjugate of the silver ratio $1 - \sqrt{2}$, the subdominant root of $X^2 - 2X - 1$. -/
noncomputable def silverConj : ℝ :=
  1 - √2

/-- Defining equation for `Papers.arxiv_1503_05301.silverRatio`. -/
theorem silverRatio_def : silverRatio = 1 + √2 := by
  rfl

/-- Defining equation for `Papers.arxiv_1503_05301.silverConj`. -/
theorem silverConj_def : silverConj = 1 - √2 := by
  rfl

@[simp, grind =]
theorem silverRatio_add_silverConj : silverRatio + silverConj = 2 := by
  rw [silverRatio_def, silverConj_def]
  ring

@[simp, grind =]
theorem silverRatio_sub_silverConj : silverRatio - silverConj = 2 * √2 := by
  rw [silverRatio_def, silverConj_def]
  ring

@[simp, grind =]
theorem silverRatio_mul_silverConj : silverRatio * silverConj = -1 := by
  rw [silverRatio_def, silverConj_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

@[simp, grind =]
theorem silverConj_mul_silverRatio : silverConj * silverRatio = -1 := by
  rw [mul_comm]
  exact silverRatio_mul_silverConj

@[simp, grind =]
theorem silverRatio_sq : silverRatio ^ 2 = 2 * silverRatio + 1 := by
  rw [silverRatio_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

@[simp, grind =]
theorem silverConj_sq : silverConj ^ 2 = 2 * silverConj + 1 := by
  rw [silverConj_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Expresses the silver conjugate as $2 - \delta_S$. -/
theorem two_sub_silverRatio : 2 - silverRatio = silverConj := by
  linarith [silverRatio_add_silverConj]

/-- The silver ratio and its conjugate are distinct. -/
theorem silverRatio_ne_silverConj : silverRatio ≠ silverConj := by
  intro h
  have hsub : silverRatio - silverConj = 0 := sub_eq_zero.mpr h
  rw [silverRatio_sub_silverConj] at hsub
  have hpos : (0 : ℝ) < 2 * √2 := by positivity
  linarith

private lemma two_mul_sqrt_two_mul_cast_pellNum (n : ℕ) :
    2 * √2 * (pellNum n : ℝ) = silverRatio ^ n - silverConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [pellNum_add_two]
    push_cast
    calc
      2 * √2 * (2 * (pellNum (k + 1) : ℝ) + (pellNum k : ℝ))
        = 2 * (2 * √2 * (pellNum (k + 1) : ℝ)) + 2 * √2 * (pellNum k : ℝ) := by ring
      _ = 2 * (silverRatio ^ (k + 1) - silverConj ^ (k + 1)) +
            (silverRatio ^ k - silverConj ^ k) := by rw [ih1, ih0]
      _ = silverRatio ^ k * (2 * silverRatio + 1) -
            silverConj ^ k * (2 * silverConj + 1) := by ring
      _ = silverRatio ^ k * silverRatio ^ 2 - silverConj ^ k * silverConj ^ 2 := by
            rw [← silverRatio_sq, ← silverConj_sq]
      _ = silverRatio ^ (k + 2) - silverConj ^ (k + 2) := by ring

/-- Exact Binet formula for the Pell sequence:
$P_n = ((1 + \sqrt{2})^n - (1 - \sqrt{2})^n) / (2\sqrt{2})$. -/
theorem cast_pellNum_real (n : ℕ) :
    (pellNum n : ℝ) = (silverRatio ^ n - silverConj ^ n) / (2 * √2) := by
  have hne : (2 * √2 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm]
  exact two_mul_sqrt_two_mul_cast_pellNum n

/-- Counterexample to the printed Pell expression $(\sigma^m - (1 - \sigma)^m)/\sqrt{2}$ with
$\sigma = (1 + \sqrt{2})/2$: at $m = 2$, the expression evaluates to $1$ rather than $P_2 = 2$. -/
theorem printed_pell_formula_counterexample :
    let σ : ℝ := (1 + √2) / 2
    (σ ^ 2 - (1 - σ) ^ 2) / √2 = 1 ∧
      (σ ^ 2 - (1 - σ) ^ 2) / √2 ≠ (pellNum 2 : ℝ) := by
  intro σ
  have hnum : σ ^ 2 - (1 - σ) ^ 2 = √2 := by
    change ((1 + √2) / 2) ^ 2 - (1 - (1 + √2) / 2) ^ 2 = √2
    ring
  have hval : (σ ^ 2 - (1 - σ) ^ 2) / √2 = 1 := by
    rw [hnum, div_self (by positivity)]
  refine ⟨hval, ?_⟩
  rw [hval, pellNum_two]
  norm_num

/-! ### 3. Behera--Panda balancing numbers and balancers -/

/-- A pair $(m, r) \in \mathbb{N}^2$ is a Behera--Panda balancing pair if $m \ge 1$ and
$1 + 2 + \dots + (m - 1) = (m + 1) + (m + 2) + \dots + (m + r)$, where $r = 0$ corresponds to
both sums being $0$ at $m = 1$. -/
def IsBalancingPair (m r : ℕ) : Prop :=
  1 ≤ m ∧ ∑ k ∈ Finset.Ico 1 m, k = ∑ j ∈ Finset.Icc 1 r, (m + j)

/-- A natural number $m$ is a Behera--Panda balancing number if it admits a balancer
$r \in \mathbb{N}$ such that `IsBalancingPair m r` holds. -/
def IsBalancingNumber (m : ℕ) : Prop :=
  ∃ r, IsBalancingPair m r

/-- Defining equation for `Papers.arxiv_1503_05301.IsBalancingPair`. -/
theorem isBalancingPair_def (m r : ℕ) :
    IsBalancingPair m r =
      (1 ≤ m ∧ ∑ k ∈ Finset.Ico 1 m, k = ∑ j ∈ Finset.Icc 1 r, (m + j)) := by
  rfl

@[grind =]
theorem isBalancingPair_iff {m r : ℕ} :
    IsBalancingPair m r ↔
      1 ≤ m ∧ ∑ k ∈ Finset.Ico 1 m, k = ∑ j ∈ Finset.Icc 1 r, (m + j) :=
  Iff.rfl

/-- Defining equation for `Papers.arxiv_1503_05301.IsBalancingNumber`. -/
theorem isBalancingNumber_def (m : ℕ) :
    IsBalancingNumber m = ∃ r, IsBalancingPair m r := by
  rfl

@[grind =]
theorem isBalancingNumber_iff {m : ℕ} :
    IsBalancingNumber m ↔ ∃ r, IsBalancingPair m r :=
  Iff.rfl

private lemma two_mul_sum_Ico_one_succ (d : ℕ) :
    2 * ∑ k ∈ Finset.Ico 1 (d + 1), k = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    ring

private lemma two_mul_sum_Icc_one_add (m r : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 r, (m + j) = 2 * r * m + r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- Algebraic Pell characterization of balancing pairs: $(m, r)$ is a balancing pair if and only
if $1 \le m$ and $(2m + 2r + 1)^2 = 8m^2 + 1$. -/
theorem isBalancingPair_iff_pell {m r : ℕ} :
    IsBalancingPair m r ↔ 1 ≤ m ∧ (2 * m + 2 * r + 1) ^ 2 = 8 * m ^ 2 + 1 := by
  rw [isBalancingPair_iff]
  refine and_congr_right fun hm ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have h1 := two_mul_sum_Ico_one_succ d
  have h2 := two_mul_sum_Icc_one_add (d + 1) r
  have hpoly : (2 * (d + 1) + 2 * r + 1) ^ 2 + 4 * (d * (d + 1)) =
      (8 * (d + 1) ^ 2 + 1) + 4 * (2 * r * (d + 1) + r * (r + 1)) := by ring
  omega

/-- Benchmark check: $(1, 0)$ is the initial balancing pair. -/
theorem isBalancingPair_one_zero : IsBalancingPair 1 0 := by
  rw [isBalancingPair_iff_pell]
  norm_num

/-- Benchmark check: $6$ is a balancing number with balancer $2$. -/
theorem isBalancingPair_six_two : IsBalancingPair 6 2 := by
  rw [isBalancingPair_iff_pell]
  norm_num

/-- Benchmark check: $35$ is a balancing number with balancer $14$. -/
theorem isBalancingPair_35_14 : IsBalancingPair 35 14 := by
  rw [isBalancingPair_iff_pell]
  norm_num

/-- Benchmark check: $204$ is a balancing number with balancer $84$. -/
theorem isBalancingPair_204_84 : IsBalancingPair 204 84 := by
  rw [isBalancingPair_iff_pell]
  norm_num

/-- Benchmark check: $1$ is a balancing number. -/
theorem isBalancingNumber_one : IsBalancingNumber 1 :=
  ⟨0, isBalancingPair_one_zero⟩

/-- Benchmark check: $6$ is a balancing number. -/
theorem isBalancingNumber_six : IsBalancingNumber 6 :=
  ⟨2, isBalancingPair_six_two⟩

/-- Benchmark check: $35$ is a balancing number. -/
theorem isBalancingNumber_35 : IsBalancingNumber 35 :=
  ⟨14, isBalancingPair_35_14⟩

/-- Benchmark check: $204$ is a balancing number. -/
theorem isBalancingNumber_204 : IsBalancingNumber 204 :=
  ⟨84, isBalancingPair_204_84⟩

/-- Negative benchmark check: $0$ is not a balancing number. -/
theorem not_isBalancingNumber_zero : ¬ IsBalancingNumber 0 := by
  rintro ⟨r, hr⟩
  have hm := (isBalancingPair_iff_pell.mp hr).1
  omega

/-- Negative benchmark check: $2$ is not a balancing number. -/
theorem not_isBalancingNumber_two : ¬ IsBalancingNumber 2 := by
  rintro ⟨r, hr⟩
  have hpell := (isBalancingPair_iff_pell.mp hr).2
  have hle : r ≤ 1 := by nlinarith
  interval_cases r <;> omega

/-- Positive linear transition $(c, b) \mapsto (3c + 8b, c + 3b)$ generating the Pell solutions
$c^2 - 8b^2 = 1$ associated with balancing numbers. -/
def balancingPairStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (3 * p.1 + 8 * p.2, p.1 + 3 * p.2)

/-- Defining equation for `Papers.arxiv_1503_05301.balancingPairStep`. -/
theorem balancingPairStep_def (p : ℕ × ℕ) :
    balancingPairStep p = (3 * p.1 + 8 * p.2, p.1 + 3 * p.2) := by
  rfl

@[simp, grind =]
theorem balancingPairStep_fst (p : ℕ × ℕ) :
    (balancingPairStep p).1 = 3 * p.1 + 8 * p.2 := by
  rfl

@[simp, grind =]
theorem balancingPairStep_snd (p : ℕ × ℕ) :
    (balancingPairStep p).2 = p.1 + 3 * p.2 := by
  rfl

/-- The companion sequence $C_n$ satisfying $C_n^2 = 8 B_n^2 + 1$, obtained as the first
coordinate of iterating `balancingPairStep` from $(1, 0)$. -/
def balancingCompanion (n : ℕ) : ℕ :=
  (balancingPairStep^[n] (1, 0)).1

/-- The sequence $B_n$ of Behera--Panda balancing numbers (with $B_0 = 0$, $B_1 = 1$, $B_2 = 6$),
obtained as the second coordinate of iterating `balancingPairStep` from $(1, 0)$. -/
def balancingNum (n : ℕ) : ℕ :=
  (balancingPairStep^[n] (1, 0)).2

/-- Defining equation for `Papers.arxiv_1503_05301.balancingCompanion`. -/
theorem balancingCompanion_def (n : ℕ) :
    balancingCompanion n = (balancingPairStep^[n] (1, 0)).1 := by
  rfl

/-- Defining equation for `Papers.arxiv_1503_05301.balancingNum`. -/
theorem balancingNum_def (n : ℕ) :
    balancingNum n = (balancingPairStep^[n] (1, 0)).2 := by
  rfl

/-- First-order recurrence step for `balancingCompanion`. -/
theorem balancingCompanion_succ (n : ℕ) :
    balancingCompanion (n + 1) = 3 * balancingCompanion n + 8 * balancingNum n := by
  rw [balancingCompanion_def, Function.iterate_succ_apply', balancingPairStep_fst,
    ← balancingCompanion_def, ← balancingNum_def]

/-- First-order recurrence step for `balancingNum`. -/
theorem balancingNum_succ (n : ℕ) :
    balancingNum (n + 1) = balancingCompanion n + 3 * balancingNum n := by
  rw [balancingNum_def, Function.iterate_succ_apply', balancingPairStep_snd,
    ← balancingCompanion_def, ← balancingNum_def]

@[simp, grind =]
theorem balancingCompanion_zero : balancingCompanion 0 = 1 := by
  rfl

@[simp, grind =]
theorem balancingCompanion_one : balancingCompanion 1 = 3 := by
  rfl

@[simp, grind =]
theorem balancingCompanion_two : balancingCompanion 2 = 17 := by
  rfl

@[simp, grind =]
theorem balancingCompanion_three : balancingCompanion 3 = 99 := by
  rfl

@[simp, grind =]
theorem balancingCompanion_four : balancingCompanion 4 = 577 := by
  rfl

@[simp, grind =]
theorem balancingNum_zero : balancingNum 0 = 0 := by
  rfl

@[simp, grind =]
theorem balancingNum_one : balancingNum 1 = 1 := by
  rfl

@[simp, grind =]
theorem balancingNum_two : balancingNum 2 = 6 := by
  rfl

@[simp, grind =]
theorem balancingNum_three : balancingNum 3 = 35 := by
  rfl

@[simp, grind =]
theorem balancingNum_four : balancingNum 4 = 204 := by
  rfl

/-- Subtraction-free second-order recurrence $B_{n + 2} + B_n = 6 B_{n + 1}$ in $\mathbb{N}$. -/
theorem balancingNum_add_two_add_self (n : ℕ) :
    balancingNum (n + 2) + balancingNum n = 6 * balancingNum (n + 1) := by
  rw [balancingNum_succ (n + 1), balancingCompanion_succ n]
  have hb1 := balancingNum_succ n
  omega

/-- Growth bound $B_n \le 6 B_{n + 1}$ ensuring exact natural-number subtraction in the
second-order recurrence for balancing numbers. -/
theorem balancingNum_le_six_mul_succ (n : ℕ) :
    balancingNum n ≤ 6 * balancingNum (n + 1) := by
  have h := balancingNum_add_two_add_self n
  omega

/-- Second-order recurrence $B_{n + 2} = 6 B_{n + 1} - B_n$ in $\mathbb{N}$. -/
@[grind =]
theorem balancingNum_add_two (n : ℕ) :
    balancingNum (n + 2) = 6 * balancingNum (n + 1) - balancingNum n := by
  have h := balancingNum_add_two_add_self n
  omega

/-- Second-order recurrence $B_{n + 2} = 6 B_{n + 1} - B_n$ cast to $\mathbb{Z}$. -/
theorem cast_balancingNum_add_two (n : ℕ) :
    (balancingNum (n + 2) : ℤ) = 6 * (balancingNum (n + 1) : ℤ) - (balancingNum n : ℤ) := by
  have h : ((balancingNum (n + 2) + balancingNum n : ℕ) : ℤ) =
      ((6 * balancingNum (n + 1) : ℕ) : ℤ) :=
    congrArg Nat.cast (balancingNum_add_two_add_self n)
  push_cast at h
  linarith

/-- Indexed second-order recurrence $B_{n + 1} = 6 B_n - B_{n - 1}$ in $\mathbb{N}$ for
$n \ge 2$. -/
theorem balancingNum_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    balancingNum (n + 1) = 6 * balancingNum n - balancingNum (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 2 k, Nat.add_assoc] using balancingNum_add_two (k + 1)

/-- Second-order recurrence $B_{n + 2} = 6 B_{n + 1} - B_n$ cast to $\mathbb{R}$. -/
theorem cast_balancingNum_add_two_real (n : ℕ) :
    (balancingNum (n + 2) : ℝ) = 6 * (balancingNum (n + 1) : ℝ) - (balancingNum n : ℝ) := by
  have h : ((balancingNum (n + 2) : ℤ) : ℝ) =
      ((6 * (balancingNum (n + 1) : ℤ) - (balancingNum n : ℤ) : ℤ) : ℝ) :=
    congrArg Int.cast (cast_balancingNum_add_two n)
  push_cast at h
  exact h

/-- Indexed second-order recurrence $B_{n + 1} = 6 B_n - B_{n - 1}$ in $\mathbb{Z}$ for
$n \ge 2$. -/
theorem cast_balancingNum_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (balancingNum (n + 1) : ℤ) = 6 * (balancingNum n : ℤ) - (balancingNum (n - 1) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 2 k, Nat.add_assoc] using cast_balancingNum_add_two (k + 1)

/-- Pell identity $C_n^2 = 8 B_n^2 + 1$ connecting `balancingCompanion` and `balancingNum`. -/
theorem balancingCompanion_sq_eq (n : ℕ) :
    balancingCompanion n ^ 2 = 8 * balancingNum n ^ 2 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [balancingCompanion_succ, balancingNum_succ]
    nlinarith

/-- Every companion term $C_n$ is strictly positive. -/
theorem balancingCompanion_pos (n : ℕ) : 0 < balancingCompanion n := by
  have h := balancingCompanion_sq_eq n
  nlinarith

/-- For $n \ge 1$, the $n$-th balancing number $B_n$ is strictly positive. -/
theorem balancingNum_pos {n : ℕ} (hn : 1 ≤ n) : 0 < balancingNum n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, balancingNum_succ]
  have hc := balancingCompanion_pos k
  omega

/-- Lower bound $2 B_n + 1 \le C_n$ for $n \ge 1$, ensuring nonnegativity of the balancer
formula $(C_n - (2 B_n + 1)) / 2$. -/
theorem two_mul_balancingNum_add_one_le_companion {n : ℕ} (hn : 1 ≤ n) :
    2 * balancingNum n + 1 ≤ balancingCompanion n := by
  have hb : 0 < balancingNum n := balancingNum_pos hn
  have hpell := balancingCompanion_sq_eq n
  nlinarith

private lemma two_mul_balancingNum_add_one_le_companion_all (n : ℕ) :
    2 * balancingNum n + 1 ≤ balancingCompanion n := by
  cases n with
  | zero => simp
  | succ k => exact two_mul_balancingNum_add_one_le_companion (Nat.succ_pos k)

private lemma balancingCompanion_mod_two (n : ℕ) :
    balancingCompanion n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep := balancingCompanion_succ k
    omega

/-- Parity of $C_n - (2 B_n + 1)$, ensuring exact divisibility by $2$ in the balancer sequence. -/
theorem even_balancingCompanion_sub (n : ℕ) :
    Even (balancingCompanion n - (2 * balancingNum n + 1)) := by
  have hle := two_mul_balancingNum_add_one_le_companion_all n
  have hmod := balancingCompanion_mod_two n
  rw [Nat.even_iff]
  omega

/-- The balancer sequence $R_n = (C_n - (2 B_n + 1)) / 2$ paired with $B_n$. -/
def balancerNum (n : ℕ) : ℕ :=
  (balancingCompanion n - (2 * balancingNum n + 1)) / 2

/-- Defining equation for `Papers.arxiv_1503_05301.balancerNum`. -/
theorem balancerNum_def (n : ℕ) :
    balancerNum n = (balancingCompanion n - (2 * balancingNum n + 1)) / 2 := by
  rfl

@[simp, grind =]
theorem balancerNum_zero : balancerNum 0 = 0 := by
  rfl

@[simp, grind =]
theorem balancerNum_one : balancerNum 1 = 0 := by
  rfl

@[simp, grind =]
theorem balancerNum_two : balancerNum 2 = 2 := by
  rfl

@[simp, grind =]
theorem balancerNum_three : balancerNum 3 = 14 := by
  rfl

@[simp, grind =]
theorem balancerNum_four : balancerNum 4 = 84 := by
  rfl

/-- Exact reconstruction $2 B_n + 2 R_n + 1 = C_n$ relating `balancingNum`, `balancerNum`, and
`balancingCompanion`. -/
theorem two_mul_balancingNum_add_two_mul_balancerNum_add_one (n : ℕ) :
    2 * balancingNum n + 2 * balancerNum n + 1 = balancingCompanion n := by
  have hle := two_mul_balancingNum_add_one_le_companion_all n
  have hmod := balancingCompanion_mod_two n
  rw [balancerNum_def]
  omega

/-- Main Diophantine bridge: for every $n \ge 1$, $(B_n, R_n)$ is a Behera--Panda balancing
pair. -/
theorem isBalancingPair_balancingNum {n : ℕ} (hn : 1 ≤ n) :
    IsBalancingPair (balancingNum n) (balancerNum n) := by
  rw [isBalancingPair_iff_pell]
  refine ⟨balancingNum_pos hn, ?_⟩
  rw [two_mul_balancingNum_add_two_mul_balancerNum_add_one, balancingCompanion_sq_eq]

/-- Every positive-index term $B_n$ ($n \ge 1$) of `balancingNum` is a Behera--Panda balancing
number. -/
theorem isBalancingNumber_balancingNum {n : ℕ} (hn : 1 ≤ n) :
    IsBalancingNumber (balancingNum n) :=
  ⟨balancerNum n, isBalancingPair_balancingNum hn⟩

/-- Dominant characteristic root $\lambda_1 = 3 + 2\sqrt{2}$ of the balancing number recurrence
$B_{n + 2} = 6 B_{n + 1} - B_n$. -/
noncomputable def balancingRootPos : ℝ :=
  3 + 2 * √2

/-- Subdominant characteristic root $\lambda_2 = 3 - 2\sqrt{2}$ of the balancing number
recurrence $B_{n + 2} = 6 B_{n + 1} - B_n$. -/
noncomputable def balancingRootNeg : ℝ :=
  3 - 2 * √2

/-- Defining equation for `Papers.arxiv_1503_05301.balancingRootPos`. -/
theorem balancingRootPos_def : balancingRootPos = 3 + 2 * √2 := by
  rfl

/-- Defining equation for `Papers.arxiv_1503_05301.balancingRootNeg`. -/
theorem balancingRootNeg_def : balancingRootNeg = 3 - 2 * √2 := by
  rfl

@[simp, grind =]
theorem balancingRootPos_sub_neg : balancingRootPos - balancingRootNeg = 4 * √2 := by
  rw [balancingRootPos_def, balancingRootNeg_def]
  ring

@[simp, grind =]
theorem balancingRootPos_add_neg : balancingRootPos + balancingRootNeg = 6 := by
  rw [balancingRootPos_def, balancingRootNeg_def]
  ring

@[simp, grind =]
theorem balancingRootPos_mul_neg : balancingRootPos * balancingRootNeg = 1 := by
  rw [balancingRootPos_def, balancingRootNeg_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The dominant characteristic root $\lambda_1 = 3 + 2\sqrt{2}$ satisfies
$\lambda_1^2 - 6\lambda_1 + 1 = 0$. -/
theorem balancingRootPos_quad :
    balancingRootPos ^ 2 - 6 * balancingRootPos + 1 = 0 := by
  rw [balancingRootPos_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The subdominant characteristic root $\lambda_2 = 3 - 2\sqrt{2}$ satisfies
$\lambda_2^2 - 6\lambda_2 + 1 = 0$. -/
theorem balancingRootNeg_quad :
    balancingRootNeg ^ 2 - 6 * balancingRootNeg + 1 = 0 := by
  rw [balancingRootNeg_def]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

@[simp, grind =]
theorem balancingRootPos_sq : balancingRootPos ^ 2 = 6 * balancingRootPos - 1 := by
  linarith [balancingRootPos_quad]

@[simp, grind =]
theorem balancingRootNeg_sq : balancingRootNeg ^ 2 = 6 * balancingRootNeg - 1 := by
  linarith [balancingRootNeg_quad]

/-- The two characteristic roots $\lambda_1 = 3 + 2\sqrt{2}$ and $\lambda_2 = 3 - 2\sqrt{2}$ are
distinct. -/
theorem balancingRootPos_ne_neg : balancingRootPos ≠ balancingRootNeg := by
  intro h
  have hsub : balancingRootPos - balancingRootNeg = 0 := sub_eq_zero.mpr h
  rw [balancingRootPos_sub_neg] at hsub
  have hpos : (0 : ℝ) < 4 * √2 := by positivity
  linarith

/-- Evaluation $\lambda_1^2 - 6\lambda_1 - 1 = -2$ on the printed quadratic with negative constant
term. -/
theorem balancingRootPos_printed_quad_eq :
    balancingRootPos ^ 2 - 6 * balancingRootPos - 1 = -2 := by
  have hq := balancingRootPos_quad
  linarith

/-- Evaluation $\lambda_2^2 - 6\lambda_2 - 1 = -2$ on the printed quadratic with negative constant
term. -/
theorem balancingRootNeg_printed_quad_eq :
    balancingRootNeg ^ 2 - 6 * balancingRootNeg - 1 = -2 := by
  have hq := balancingRootNeg_quad
  linarith

/-- Discrepancy witness for the printed constant-term sign: $\lambda_1 = 3 + 2\sqrt{2}$ satisfies
$\lambda_1^2 - 6\lambda_1 - 1 = -2 \neq 0$. -/
theorem balancingRootPos_printed_quad_ne_zero :
    balancingRootPos ^ 2 - 6 * balancingRootPos - 1 ≠ 0 := by
  rw [balancingRootPos_printed_quad_eq]
  norm_num

/-- Discrepancy witness for the printed constant-term sign: $\lambda_2 = 3 - 2\sqrt{2}$ satisfies
$\lambda_2^2 - 6\lambda_2 - 1 = -2 \neq 0$. -/
theorem balancingRootNeg_printed_quad_ne_zero :
    balancingRootNeg ^ 2 - 6 * balancingRootNeg - 1 ≠ 0 := by
  rw [balancingRootNeg_printed_quad_eq]
  norm_num

private lemma sub_roots_mul_cast_balancingNum (n : ℕ) :
    (balancingRootPos - balancingRootNeg) * (balancingNum n : ℝ) =
      balancingRootPos ^ n - balancingRootNeg ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [cast_balancingNum_add_two_real k]
    calc
      (balancingRootPos - balancingRootNeg) *
          (6 * (balancingNum (k + 1) : ℝ) - (balancingNum k : ℝ))
        = 6 * ((balancingRootPos - balancingRootNeg) * (balancingNum (k + 1) : ℝ)) -
            (balancingRootPos - balancingRootNeg) * (balancingNum k : ℝ) := by ring
      _ = 6 * (balancingRootPos ^ (k + 1) - balancingRootNeg ^ (k + 1)) -
            (balancingRootPos ^ k - balancingRootNeg ^ k) := by rw [ih1, ih0]
      _ = balancingRootPos ^ k * (6 * balancingRootPos - 1) -
            balancingRootNeg ^ k * (6 * balancingRootNeg - 1) := by ring
      _ = balancingRootPos ^ k * balancingRootPos ^ 2 -
            balancingRootNeg ^ k * balancingRootNeg ^ 2 := by
            rw [← balancingRootPos_sq, ← balancingRootNeg_sq]
      _ = balancingRootPos ^ (k + 2) - balancingRootNeg ^ (k + 2) := by ring

/-- Exact Binet formula for the balancing number sequence:
$B_n = (\lambda_1^n - \lambda_2^n) / (\lambda_1 - \lambda_2)$ with
$\lambda_{1,2} = 3 \pm 2\sqrt{2}$. -/
theorem cast_balancingNum_real (n : ℕ) :
    (balancingNum n : ℝ) =
      (balancingRootPos ^ n - balancingRootNeg ^ n) / (balancingRootPos - balancingRootNeg) := by
  have hne : balancingRootPos - balancingRootNeg ≠ 0 := by
    rw [balancingRootPos_sub_neg]
    positivity
  rw [eq_div_iff hne, mul_comm]
  exact sub_roots_mul_cast_balancingNum n

/-! ### 4. Even-index Fibonacci Binet formula -/

/-- Closed-form Binet expression for the even-indexed Fibonacci numbers:
$F_{2n} = \bigl(((3 + \sqrt{5}) / 2)^n - ((3 - \sqrt{5}) / 2)^n\bigr) / \sqrt{5}$. -/
theorem cast_fib_two_mul_real (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) = (((3 + √5) / 2) ^ n - ((3 - √5) / 2) ^ n) / √5 := by
  have hφ : Real.goldenRatio ^ 2 = (3 + √5) / 2 := by
    rw [Real.goldenRatio_sq]
    ring
  have hψ : Real.goldenConj ^ 2 = (3 - √5) / 2 := by
    rw [Real.goldenConj_sq]
    ring
  rw [Real.coe_fib_eq, pow_mul, pow_mul, hφ, hψ]

end Papers.arxiv_1503_05301

end
