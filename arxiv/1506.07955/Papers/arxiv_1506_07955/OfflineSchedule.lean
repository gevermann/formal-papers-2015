module

public import Papers.arxiv_1506_07955.SystemModel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Offline Sensor Power Schedule and Performance Analysis

Closed-form construction of the optimal periodic offline transmission power schedule
$\theta_{\text{off}}^\star$, integer-division block-count identities, discrete convexity of the
expected block covariance trace sum, balanced-spacing optimality, and exact average energy and
estimation error covariance trace formulas.

## Main declarations

- `Papers.arxiv_1506_07955.offlineBaseZeros`,
  `Papers.arxiv_1506_07955.offlineLongCount`,
  `Papers.arxiv_1506_07955.offlineShortCount`: block-length and block-count parameters
  $s_0 = \lfloor q/p \rfloor - 1$, $m = q - p(s_0 + 1)$, and $n = p(s_0 + 2) - q$.
- `Papers.arxiv_1506_07955.offlineLongCount_add_offlineShortCount`,
  `Papers.arxiv_1506_07955.offline_period_eq`,
  `Papers.arxiv_1506_07955.offline_lowSteps_eq`,
  `Papers.arxiv_1506_07955.one_le_offlineShortCount`: exact block-partition identities.
- `Papers.arxiv_1506_07955.optimalOfflineSchedule`: periodic offline schedule of period $q$
  consisting of $m$ blocks of $(1, 0^{s_0+1})$ followed by $n$ blocks of $(1, 0^{s_0})$.
- `Papers.arxiv_1506_07955.offlineBlockTraceSum`,
  `Papers.arxiv_1506_07955.offlineBlockTraceSum_succ_sub`,
  `Papers.arxiv_1506_07955.offlineBlockTraceSum_second_diff`,
  `Papers.arxiv_1506_07955.offlineBlockTraceSum_second_diff_nonneg`,
  `Papers.arxiv_1506_07955.offlineBlockTraceSum_balanced_le`: expected block covariance trace sum,
  discrete first and second differences, discrete convexity, and balanced-spacing optimality.
- `Papers.arxiv_1506_07955.energyCost_optimalOfflineSchedule`,
  `Papers.arxiv_1506_07955.isFeasibleSchedule_optimalOfflineSchedule`,
  `Papers.arxiv_1506_07955.offlineOptimalTraceCost`,
  `Papers.arxiv_1506_07955.estimationCost_offlineOptimalExpectedTrace`,
  `Papers.arxiv_1506_07955.offlineOptimalTraceCost_le_of_partition`: Proposition 3.2 and
  Theorem 3.1 exact energy feasibility, closed-form asymptotic trace cost, and optimality over
  period-$q$ $p$-transmission block partitions.

## Source correspondence

- `fake_ACK_attack.tex` (`arXiv:1506.07955v1`), Section III-A: Theorem 3.1 and Proposition 3.2.

## Formalization Notes

- In Theorem 3.1 (`fake_ACK_attack.tex`, Section III-A, unnumbered display on line 254), the
  underbrace multiplicity labels $n$ and $m$ on the two block types $(1, 0^{s_0+1})$ and
  $(1, 0^{s_0})$ are swapped relative to the parameter definitions $m = q - p(s_0 + 1)$,
  $n = p(s_0 + 2) - q$ and Proposition 3.2: since $m(s_0 + 2) + n(s_0 + 1) = q$, the period-$q$
  schedule consists of $m$ blocks of $(1, 0^{s_0+1})$ followed by $n$ blocks of $(1, 0^{s_0})$.
- `offlineOptimalTraceCost_le_of_partition` proves Theorem 3.1 optimality over all period-$q$
  $p$-transmission block partitions $r : \mathrm{Fin}\,p \to \mathbb{N}$ summing to $q - p$.
-/

public section

namespace Papers.arxiv_1506_07955

open Filter Matrix

section Parameters

/-- Baseline low-power block length $s_0 = \lfloor q / p \rfloor - 1$. -/
def offlineBaseZeros (p q : ℕ) : ℕ :=
  q / p - 1

/-- Definitional unfolding of `offlineBaseZeros`. -/
lemma offlineBaseZeros_def (p q : ℕ) :
    offlineBaseZeros p q = q / p - 1 := by
  delta offlineBaseZeros; rfl

/-- Number of long blocks $(1, 0^{s_0 + 1})$ in one period: $m = q - p(s_0 + 1)$. -/
def offlineLongCount (p q : ℕ) : ℕ :=
  q - p * (offlineBaseZeros p q + 1)

/-- Definitional unfolding of `offlineLongCount`. -/
lemma offlineLongCount_def (p q : ℕ) :
    offlineLongCount p q = q - p * (offlineBaseZeros p q + 1) := by
  delta offlineLongCount; rfl

/-- Number of short blocks $(1, 0^{s_0})$ in one period: $n = p(s_0 + 2) - q$. -/
def offlineShortCount (p q : ℕ) : ℕ :=
  p * (offlineBaseZeros p q + 2) - q

/-- Definitional unfolding of `offlineShortCount`. -/
lemma offlineShortCount_def (p q : ℕ) :
    offlineShortCount p q = p * (offlineBaseZeros p q + 2) - q := by
  delta offlineShortCount; rfl

private lemma offlineBaseZeros_add_one {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineBaseZeros p q + 1 = q / p := by
  rw [offlineBaseZeros_def]
  have hdiv : 1 ≤ q / p := Nat.div_pos hpq hp
  omega

private lemma offlineLongCount_eq_mod {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineLongCount p q = q % p := by
  rw [offlineLongCount_def, offlineBaseZeros_add_one hp hpq]
  have hdm : p * (q / p) + q % p = q := Nat.div_add_mod q p
  omega

private lemma offlineShortCount_eq_sub_mod {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineShortCount p q = p - q % p := by
  rw [offlineShortCount_def]
  have hs : offlineBaseZeros p q + 2 = q / p + 1 := by
    have := offlineBaseZeros_add_one hp hpq; omega
  rw [hs]
  have hdm : p * (q / p) + q % p = q := Nat.div_add_mod q p
  have hmul : p * (q / p + 1) = p * (q / p) + p := by ring
  omega

/-- Total number of high-power transmissions per period: $m + n = p$. -/
theorem offlineLongCount_add_offlineShortCount {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineLongCount p q + offlineShortCount p q = p := by
  rw [offlineLongCount_eq_mod hp hpq, offlineShortCount_eq_sub_mod hp hpq]
  have hmod : q % p < p := Nat.mod_lt q hp
  omega

/-- Period length decomposition: $m(s_0 + 2) + n(s_0 + 1) = q$. -/
theorem offline_period_eq {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineLongCount p q * (offlineBaseZeros p q + 2) +
      offlineShortCount p q * (offlineBaseZeros p q + 1) = q := by
  have hmn := offlineLongCount_add_offlineShortCount hp hpq
  have hs1 := offlineBaseZeros_add_one hp hpq
  have hlong := offlineLongCount_eq_mod hp hpq
  have hdm : p * (q / p) + q % p = q := Nat.div_add_mod q p
  calc offlineLongCount p q * (offlineBaseZeros p q + 2) +
        offlineShortCount p q * (offlineBaseZeros p q + 1)
    _ = (offlineLongCount p q + offlineShortCount p q) * (offlineBaseZeros p q + 1) +
          offlineLongCount p q := by ring
    _ = p * (q / p) + q % p := by rw [hmn, hs1, hlong]
    _ = q := hdm

/-- Low-power step count decomposition: $m(s_0 + 1) + n s_0 = q - p$. -/
theorem offline_lowSteps_eq {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineLongCount p q * (offlineBaseZeros p q + 1) +
      offlineShortCount p q * offlineBaseZeros p q = q - p := by
  have hper := offline_period_eq hp hpq
  have hmn := offlineLongCount_add_offlineShortCount hp hpq
  have hlin : offlineLongCount p q * (offlineBaseZeros p q + 2) +
      offlineShortCount p q * (offlineBaseZeros p q + 1) =
      (offlineLongCount p q * (offlineBaseZeros p q + 1) +
        offlineShortCount p q * offlineBaseZeros p q) +
      (offlineLongCount p q + offlineShortCount p q) := by ring
  omega

/-- At least one short block occurs in every period: $1 \le n$. -/
theorem one_le_offlineShortCount {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    1 ≤ offlineShortCount p q := by
  rw [offlineShortCount_eq_sub_mod hp hpq]
  have hmod : q % p < p := Nat.mod_lt q hp
  omega

/-- When $p \nmid q$ (in particular when $\gcd(p, q) = 1$ and $2 \le p$), at least one long block
occurs: $1 \le m$. -/
theorem one_le_offlineLongCount_of_not_dvd {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hdvd : ¬ p ∣ q) : 1 ≤ offlineLongCount p q := by
  rw [offlineLongCount_eq_mod hp hpq]
  exact Nat.pos_of_ne_zero fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)

/-- Energy budget ratio identity: if $p / q = (\Psi - \delta) / (\Delta - \delta)$ with
$\delta < \Delta$ and $0 < q$, then $(p \Delta + (q - p) \delta) / q = \Psi$. -/
theorem energy_budget_div_eq {p q : ℕ} {Ψ Δ δ : ℝ} (hq : 0 < q) (hpq : p ≤ q)
    (hδΔ : δ < Δ) (hratio : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ)) :
    ((p : ℝ) * Δ + ((q - p : ℕ) : ℝ) * δ) / (q : ℝ) = Ψ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiff : Δ - δ ≠ 0 := sub_ne_zero.mpr hδΔ.ne'
  have hcross : (p : ℝ) * (Δ - δ) = (Ψ - δ) * (q : ℝ) :=
    (div_eq_div_iff hqpos.ne' hdiff).mp hratio
  rw [Nat.cast_sub hpq, div_eq_iff hqpos.ne']
  linarith

end Parameters

section ScheduleConstruction

/-- Single-period binary pattern of length $q$ consisting of $m$ blocks of $(1, 0^{s_0+1})$
followed by $n$ blocks of $(1, 0^{s_0})$. -/
def offlinePeriodPattern (p q r : ℕ) : Bool :=
  let s₀ := offlineBaseZeros p q
  let m := offlineLongCount p q
  if r < m * (s₀ + 2) then
    r % (s₀ + 2) == 0
  else
    (r - m * (s₀ + 2)) % (s₀ + 1) == 0

/-- Definitional unfolding of `offlinePeriodPattern`. -/
lemma offlinePeriodPattern_def (p q r : ℕ) :
    offlinePeriodPattern p q r =
      if r < offlineLongCount p q * (offlineBaseZeros p q + 2) then
        r % (offlineBaseZeros p q + 2) == 0
      else
        (r - offlineLongCount p q * (offlineBaseZeros p q + 2)) %
          (offlineBaseZeros p q + 1) == 0 := by
  delta offlinePeriodPattern; rfl

/-- Optimal periodic offline power schedule $\theta_{\text{off}}^\star$ of period $q$. -/
def optimalOfflineSchedule (p q : ℕ) : PowerSchedule :=
  fun k ↦ if q = 0 then false else offlinePeriodPattern p q (k % q)

/-- Pointwise evaluation of `optimalOfflineSchedule`. -/
@[simp]
lemma optimalOfflineSchedule_apply (p q k : ℕ) :
    optimalOfflineSchedule p q k =
      if q = 0 then false else offlinePeriodPattern p q (k % q) := by
  delta optimalOfflineSchedule; rfl

/-- Periodicity of `optimalOfflineSchedule p q` with period $q$. -/
theorem optimalOfflineSchedule_periodic (p q k : ℕ) :
    optimalOfflineSchedule p q (k + q) = optimalOfflineSchedule p q k := by
  simp [Nat.add_mod_right]

/-- Multi-period shift invariance of `optimalOfflineSchedule p q`. -/
theorem optimalOfflineSchedule_add_mul (p q d k : ℕ) :
    optimalOfflineSchedule p q (d * q + k) = optimalOfflineSchedule p q k := by
  simp [Nat.mul_add_mod_self_right]

/-- Action of `optimalOfflineSchedule p q` within the $j$-th long block ($0 \le j < m$,
$0 \le u < s_0 + 2$). -/
theorem optimalOfflineSchedule_long_block {p q j u : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hj : j < offlineLongCount p q) (hu : u < offlineBaseZeros p q + 2) :
    optimalOfflineSchedule p q (j * (offlineBaseZeros p q + 2) + u) = decide (u = 0) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hper := offline_period_eq hp hpq
  set s₀ := offlineBaseZeros p q
  set m := offlineLongCount p q
  have hlt_long : j * (s₀ + 2) + u < m * (s₀ + 2) := by
    calc j * (s₀ + 2) + u
      _ < j * (s₀ + 2) + (s₀ + 2) := Nat.add_lt_add_left hu _
      _ = (j + 1) * (s₀ + 2) := by ring
      _ ≤ m * (s₀ + 2) := Nat.mul_le_mul_right (s₀ + 2) hj
  have hlt_q : j * (s₀ + 2) + u < q := lt_of_lt_of_le hlt_long (by omega)
  rw [optimalOfflineSchedule_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hq.ne'),
    Nat.mod_eq_of_lt hlt_q, offlinePeriodPattern_def,
    ite_eq_left_iff.mpr (fun hc ↦ absurd hlt_long hc),
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
  by_cases hu0 : u = 0 <;> simp [hu0]

/-- Action of `optimalOfflineSchedule p q` within the $j$-th short block ($0 \le j < n$,
$0 \le u < s_0 + 1$). -/
theorem optimalOfflineSchedule_short_block {p q j u : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hj : j < offlineShortCount p q) (hu : u < offlineBaseZeros p q + 1) :
    optimalOfflineSchedule p q
      (offlineLongCount p q * (offlineBaseZeros p q + 2) + j * (offlineBaseZeros p q + 1) + u) =
      decide (u = 0) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hper := offline_period_eq hp hpq
  set s₀ := offlineBaseZeros p q
  set m := offlineLongCount p q
  set n := offlineShortCount p q
  have hlt_short : j * (s₀ + 1) + u < n * (s₀ + 1) := by
    calc j * (s₀ + 1) + u
      _ < j * (s₀ + 1) + (s₀ + 1) := Nat.add_lt_add_left hu _
      _ = (j + 1) * (s₀ + 1) := by ring
      _ ≤ n * (s₀ + 1) := Nat.mul_le_mul_right (s₀ + 1) hj
  have hlt_q : m * (s₀ + 2) + j * (s₀ + 1) + u < q := by omega
  have hnot_long : ¬ (m * (s₀ + 2) + j * (s₀ + 1) + u < m * (s₀ + 2)) := by omega
  rw [optimalOfflineSchedule_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hq.ne'),
    Nat.mod_eq_of_lt hlt_q, offlinePeriodPattern_def,
    ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot_long)]
  have hsub : m * (s₀ + 2) + j * (s₀ + 1) + u - m * (s₀ + 2) = j * (s₀ + 1) + u := by omega
  rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
  by_cases hu0 : u = 0 <;> simp [hu0]

/-- The schedule starts with a high-power transmission at time $0$. -/
theorem optimalOfflineSchedule_zero {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    optimalOfflineSchedule p q 0 = true := by
  by_cases hm : 0 < offlineLongCount p q
  · simpa using optimalOfflineSchedule_long_block hp hpq hm (Nat.zero_lt_succ _)
  · have hn : 0 < offlineShortCount p q :=
      lt_of_lt_of_le Nat.zero_lt_one (one_le_offlineShortCount hp hpq)
    have hm0 : offlineLongCount p q = 0 := Nat.eq_zero_of_not_pos hm
    simpa [hm0] using optimalOfflineSchedule_short_block hp hpq hn (Nat.zero_lt_succ _)

private lemma sum_block_indices {α : Type*} [AddCommMonoid α] (f : ℕ → α) (c len : ℕ) :
    ∑ k ∈ Finset.range (c * len), f k =
      ∑ j ∈ Finset.range c, ∑ u ∈ Finset.range len, f (j * len + u) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hmul : (c + 1) * len = c * len + len := by ring
    rw [hmul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_period_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {p q : ℕ}
    (hp : 0 < p) (hpq : p ≤ q) :
    ∑ k ∈ Finset.range q, f k =
      (∑ j ∈ Finset.range (offlineLongCount p q),
        ∑ u ∈ Finset.range (offlineBaseZeros p q + 2),
          f (j * (offlineBaseZeros p q + 2) + u)) +
      (∑ j ∈ Finset.range (offlineShortCount p q),
        ∑ u ∈ Finset.range (offlineBaseZeros p q + 1),
          f (offlineLongCount p q * (offlineBaseZeros p q + 2) +
            j * (offlineBaseZeros p q + 1) + u)) := by
  conv_lhs => rw [← offline_period_eq hp hpq]
  rw [Finset.sum_range_add, sum_block_indices f, sum_block_indices]
  simp only [Nat.add_assoc]

private lemma sum_stepEnergy_block (Δ δ : ℝ) (θ : PowerSchedule) (t₀ r : ℕ)
    (hblock : ∀ u < r + 1, θ (t₀ + u) = decide (u = 0)) :
    ∑ u ∈ Finset.range (r + 1), stepEnergy Δ δ (θ (t₀ + u)) = Δ + (r : ℝ) * δ := by
  rw [Finset.sum_range_succ', hblock 0 (Nat.zero_lt_succ _), decide_eq_true rfl, stepEnergy_true]
  have hterm : ∀ u ∈ Finset.range r, stepEnergy Δ δ (θ (t₀ + (u + 1))) = δ := by
    intro u hu
    rw [hblock (u + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hu))]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_comm]

/-- Total transmission energy consumed by `optimalOfflineSchedule p q` over one period $q$ equals
$p \Delta + (q - p) \delta$. -/
theorem sum_stepEnergy_optimalOfflineSchedule_period (Δ δ : ℝ) {p q : ℕ}
    (hp : 0 < p) (hpq : p ≤ q) :
    ∑ k ∈ Finset.range q, stepEnergy Δ δ (optimalOfflineSchedule p q k) =
      (p : ℝ) * Δ + ((q - p : ℕ) : ℝ) * δ := by
  rw [sum_period_split _ hp hpq]
  set s₀ := offlineBaseZeros p q
  set m := offlineLongCount p q
  set n := offlineShortCount p q
  have hlong : ∀ j ∈ Finset.range m,
      ∑ u ∈ Finset.range (s₀ + 2),
        stepEnergy Δ δ (optimalOfflineSchedule p q (j * (s₀ + 2) + u)) =
        Δ + ((s₀ + 1 : ℕ) : ℝ) * δ := fun j hj ↦
    sum_stepEnergy_block Δ δ (optimalOfflineSchedule p q) (j * (s₀ + 2)) (s₀ + 1)
      (fun _ hu ↦ optimalOfflineSchedule_long_block hp hpq (Finset.mem_range.mp hj) hu)
  have hshort : ∀ j ∈ Finset.range n,
      ∑ u ∈ Finset.range (s₀ + 1),
        stepEnergy Δ δ (optimalOfflineSchedule p q (m * (s₀ + 2) + j * (s₀ + 1) + u)) =
        Δ + (s₀ : ℝ) * δ := fun j hj ↦
    sum_stepEnergy_block Δ δ (optimalOfflineSchedule p q)
      (m * (s₀ + 2) + j * (s₀ + 1)) s₀
      (fun _ hu ↦ optimalOfflineSchedule_short_block hp hpq (Finset.mem_range.mp hj) hu)
  rw [Finset.sum_congr rfl hlong, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_congr rfl hshort, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmn : (m : ℝ) + (n : ℝ) = (p : ℝ) := by
    exact_mod_cast offlineLongCount_add_offlineShortCount hp hpq
  have hlow : (m : ℝ) * ((s₀ + 1 : ℕ) : ℝ) + (n : ℝ) * (s₀ : ℝ) = ((q - p : ℕ) : ℝ) := by
    exact_mod_cast offline_lowSteps_eq hp hpq
  calc (m : ℝ) * (Δ + ((s₀ + 1 : ℕ) : ℝ) * δ) + (n : ℝ) * (Δ + (s₀ : ℝ) * δ)
    _ = ((m : ℝ) + (n : ℝ)) * Δ +
          ((m : ℝ) * ((s₀ + 1 : ℕ) : ℝ) + (n : ℝ) * (s₀ : ℝ)) * δ := by ring
    _ = (p : ℝ) * Δ + ((q - p : ℕ) : ℝ) * δ := by rw [hmn, hlow]

end ScheduleConstruction

section DiscreteConvexity

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- Expected cumulative error covariance trace over a block of length $r + 1$ consisting of one
high-power step followed by $r$ low-power steps:
$\mathrm{Tr}\!\left((1 + \lambda r)\overline{P} + \sum_{i=1}^{r} (1 + \lambda(r - i))(1 - \lambda)^i
h^i(\overline{P})\right)$. -/
def offlineBlockTraceSum (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (r : ℕ) : ℝ :=
  ((1 + lam * (r : ℝ)) • Pbar +
    ∑ i ∈ Finset.Icc 1 r,
      ((1 + lam * ((r : ℝ) - i)) * (1 - lam) ^ i) • ((lyapunovOp A Q)^[i] Pbar)).trace

/-- Definitional unfolding of `offlineBlockTraceSum`. -/
lemma offlineBlockTraceSum_def (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (r : ℕ) :
    offlineBlockTraceSum A Q Pbar lam r =
      ((1 + lam * (r : ℝ)) • Pbar +
        ∑ i ∈ Finset.Icc 1 r,
          ((1 + lam * ((r : ℝ) - i)) * (1 - lam) ^ i) • ((lyapunovOp A Q)^[i] Pbar)).trace := by
  delta offlineBlockTraceSum; rfl

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, f i = ∑ k ∈ Finset.range r, f (k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma offlineBlockTraceSum_eq_sum_range (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (r : ℕ) :
    offlineBlockTraceSum A Q Pbar lam r =
      ∑ i ∈ Finset.range (r + 1),
        (1 + lam * ((r : ℝ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace := by
  rw [offlineBlockTraceSum_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, Function.iterate_zero_apply]
  rw [add_comm]

/-- Discrete first difference of `offlineBlockTraceSum`:
$B(r + 1) - B(r) = \sum_{i=0}^{r} \lambda (1 - \lambda)^i \mathrm{Tr}(h^i(\overline{P})) +
(1 - \lambda)^{r+1} \mathrm{Tr}(h^{r+1}(\overline{P}))$. -/
theorem offlineBlockTraceSum_succ_sub (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (r : ℕ) :
    offlineBlockTraceSum A Q Pbar lam (r + 1) - offlineBlockTraceSum A Q Pbar lam r =
      (∑ i ∈ Finset.range (r + 1),
        lam * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace) +
        (1 - lam) ^ (r + 1) * ((lyapunovOp A Q)^[r + 1] Pbar).trace := by
  rw [offlineBlockTraceSum_eq_sum_range, offlineBlockTraceSum_eq_sum_range, Finset.sum_range_succ,
    ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib]
  simp only [Nat.cast_succ, sub_self, mul_zero, add_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Discrete second difference of `offlineBlockTraceSum`:
$B(r + 2) - 2 B(r + 1) + B(r) = (1 - \lambda)^{r+2}
\left(\mathrm{Tr}(h^{r+2}(\overline{P})) - \mathrm{Tr}(h^{r+1}(\overline{P}))\right)$. -/
theorem offlineBlockTraceSum_second_diff (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (r : ℕ) :
    offlineBlockTraceSum A Q Pbar lam (r + 2) -
      2 * offlineBlockTraceSum A Q Pbar lam (r + 1) +
      offlineBlockTraceSum A Q Pbar lam r =
      (1 - lam) ^ (r + 2) *
        (((lyapunovOp A Q)^[r + 2] Pbar).trace - ((lyapunovOp A Q)^[r + 1] Pbar).trace) := by
  have hd1 := offlineBlockTraceSum_succ_sub A Q Pbar lam (r + 1)
  have hd0 := offlineBlockTraceSum_succ_sub A Q Pbar lam r
  have hsplit : offlineBlockTraceSum A Q Pbar lam (r + 2) -
      2 * offlineBlockTraceSum A Q Pbar lam (r + 1) +
      offlineBlockTraceSum A Q Pbar lam r =
      (offlineBlockTraceSum A Q Pbar lam (r + 2) - offlineBlockTraceSum A Q Pbar lam (r + 1)) -
        (offlineBlockTraceSum A Q Pbar lam (r + 1) - offlineBlockTraceSum A Q Pbar lam r) := by
    ring
  rw [hsplit, hd1, hd0, Finset.sum_range_succ, pow_succ (1 - lam) (r + 1)]
  ring

/-- Nonnegativity of the discrete second difference (discrete convexity of `offlineBlockTraceSum`)
whenever $Q \succeq 0$, $R \succ 0$, $\overline{P}$ is a steady-state covariance, and
$\lambda \le 1$. -/
theorem offlineBlockTraceSum_second_diff_nonneg {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hlam : lam ≤ 1) (r : ℕ) :
    0 ≤ offlineBlockTraceSum A Q Pbar lam (r + 2) -
      2 * offlineBlockTraceSum A Q Pbar lam (r + 1) +
      offlineBlockTraceSum A Q Pbar lam r := by
  rw [offlineBlockTraceSum_second_diff]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hlam) (r + 2))
    (sub_nonneg.mpr (trace_lyapunovOp_iter_mono hQ hR hss (Nat.le_succ (r + 1))))

private lemma discrete_convex_tangent {f : ℕ → ℝ}
    (hconv : ∀ k : ℕ, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) (s₀ x : ℕ) :
    f s₀ + (f (s₀ + 1) - f s₀) * ((x : ℝ) - (s₀ : ℝ)) ≤ f x := by
  have hmono : ∀ a b : ℕ, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have ih' := ih (Nat.le_add_right a d)
      have hstep := hconv (a + d)
      have heq1 : a + (d + 1) + 1 = a + d + 2 := by ring
      have heq2 : a + (d + 1) = a + d + 1 := by ring
      rw [heq1, heq2]; linarith
  rcases le_total s₀ x with hle | hge
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hsum : (t : ℝ) * (f (s₀ + 1) - f s₀) ≤ f (s₀ + t) - f s₀ := by
      induction t with
      | zero => simp
      | succ t ih =>
        have ih' := ih (Nat.le_add_right s₀ t)
        have ht := hmono s₀ (s₀ + t) (Nat.le_add_right s₀ t)
        have heq : s₀ + (t + 1) = s₀ + t + 1 := by ring
        rw [heq]; push_cast; linarith
    push_cast; linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hsum : f (x + t) - f x ≤ (t : ℝ) * (f (x + t + 1) - f (x + t)) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have ih' := ih (Nat.le_add_right x t)
        have ht := hmono (x + t) (x + t + 1) (Nat.le_succ (x + t))
        have heq1 : x + (t + 1) = x + t + 1 := by ring
        have heq2 : x + t + 1 + 1 = x + t + 2 := by ring
        rw [heq1]; rw [heq2] at ht ⊢
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        push_cast; nlinarith
    push_cast; linarith

/-- Balanced-spacing optimality (majorization inequality): among all $p$-tuples of low-power block
lengths $r : \mathrm{Fin}\,p \to \mathbb{N}$ summing to $q - p$, the balanced configuration with
$m$ blocks of length $s_0 + 1$ and $n$ blocks of length $s_0$ minimizes
$\sum_{j=0}^{p-1} B(r_j)$. -/
theorem offlineBlockTraceSum_balanced_le {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hlam : lam ≤ 1) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (r : Fin p → ℕ) (hr : ∑ j : Fin p, r j = q - p) :
    (offlineLongCount p q : ℝ) *
        offlineBlockTraceSum A Q Pbar lam (offlineBaseZeros p q + 1) +
      (offlineShortCount p q : ℝ) *
        offlineBlockTraceSum A Q Pbar lam (offlineBaseZeros p q) ≤
      ∑ j : Fin p, offlineBlockTraceSum A Q Pbar lam (r j) := by
  set f := offlineBlockTraceSum A Q Pbar lam
  set s₀ := offlineBaseZeros p q
  set m := offlineLongCount p q
  set n := offlineShortCount p q
  have hsum_tangent :
      ∑ j : Fin p, (f s₀ + (f (s₀ + 1) - f s₀) * ((r j : ℝ) - (s₀ : ℝ))) ≤
        ∑ j : Fin p, f (r j) :=
    Finset.sum_le_sum fun j _ ↦
      discrete_convex_tangent (offlineBlockTraceSum_second_diff_nonneg hQ hR hss hlam) s₀ (r j)
  have hmn : (m : ℝ) + (n : ℝ) = (p : ℝ) := by
    exact_mod_cast offlineLongCount_add_offlineShortCount hp hpq
  have hlow : (m : ℝ) * ((s₀ + 1 : ℕ) : ℝ) + (n : ℝ) * (s₀ : ℝ) = ((q - p : ℕ) : ℝ) := by
    exact_mod_cast offline_lowSteps_eq hp hpq
  have hr_real : ∑ j : Fin p, (r j : ℝ) = ((q - p : ℕ) : ℝ) := by exact_mod_cast hr
  have hlhs : ∑ j : Fin p, (f s₀ + (f (s₀ + 1) - f s₀) * ((r j : ℝ) - (s₀ : ℝ))) =
      (m : ℝ) * f (s₀ + 1) + (n : ℝ) * f s₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hr_real]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hmn, ← hlow]; push_cast; ring
  linarith

end DiscreteConvexity

section MainTheorems

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

private lemma tendsto_cesaro_of_periodic {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hper : ∀ k : ℕ, f (k + q) = f k) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k) atTop
      (nhds ((1 / (q : ℝ)) * ∑ k ∈ Finset.range q, f k)) := by
  have hsum_shift : ∀ r : ℕ, ∑ k ∈ Finset.range q, f (r + k) = ∑ k ∈ Finset.range q, f k := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← ih, Finset.sum_range_succ, Finset.sum_range_succ']
      have heq : f (r + 1 + q') = f (r + 0) := by
        have : r + 1 + q' = r + (q' + 1) := by ring
        rw [this, hper, Nat.add_zero]
      rw [heq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ring
  have hsum_mul : ∀ d r : ℕ, ∑ k ∈ Finset.range (d * q + r), f k =
      (d : ℝ) * (∑ k ∈ Finset.range q, f k) + ∑ k ∈ Finset.range r, f k := by
    intro d r
    induction d with
    | zero => simp
    | succ d ih =>
      have heq : (d + 1) * q + r = (d * q + r) + q := by ring
      rw [heq, Finset.sum_range_add, ih, hsum_shift]; push_cast; ring
  set S : ℝ := ∑ k ∈ Finset.range q, f k
  set C : ℝ := ∑ k ∈ Finset.range q, |f k|
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + |S|) / ε)
  refine ⟨max N 1, fun T hT ↦ ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hT)
  have hdm : T / q * q + T % q = T := by linarith [Nat.div_add_mod T q]
  have hrem_lt : T % q < q := Nat.mod_lt T hq
  have hrem_bound : |∑ k ∈ Finset.range (T % q), f k| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrem_lt.le)
        (fun _ _ _ ↦ abs_nonneg _))
  have hdm_real : ((T / q : ℕ) : ℝ) * (q : ℝ) + ((T % q : ℕ) : ℝ) = (T : ℝ) := by
    exact_mod_cast hdm
  have hsumT : ∑ k ∈ Finset.range T, f k =
      ((T / q : ℕ) : ℝ) * S + ∑ k ∈ Finset.range (T % q), f k := by
    conv_lhs => rw [← hdm]
    exact hsum_mul (T / q) (T % q)
  have hdiff : (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k - (1 / (q : ℝ)) * S =
      ((∑ k ∈ Finset.range (T % q), f k) - (((T % q : ℕ) : ℝ) / (q : ℝ)) * S) / (T : ℝ) := by
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k - (1 / (q : ℝ)) * S
      _ = (((T / q : ℕ) : ℝ) * S + ∑ k ∈ Finset.range (T % q), f k) / (T : ℝ) -
            S / (q : ℝ) := by rw [hsumT, one_div_mul_eq_div, one_div_mul_eq_div]
      _ = ((((T / q : ℕ) : ℝ) * S + ∑ k ∈ Finset.range (T % q), f k) * (q : ℝ) -
            S * (T : ℝ)) / ((T : ℝ) * (q : ℝ)) := by
          rw [div_sub_div _ _ hTpos.ne' hqpos.ne', mul_comm (T : ℝ) S]
      _ = (((∑ k ∈ Finset.range (T % q), f k) - (((T % q : ℕ) : ℝ) / (q : ℝ)) * S) * (q : ℝ)) /
            ((T : ℝ) * (q : ℝ)) := by
          congr 1; field_simp [hqpos.ne']; linear_combination S * hdm_real
      _ = ((∑ k ∈ Finset.range (T % q), f k) - (((T % q : ℕ) : ℝ) / (q : ℝ)) * S) / (T : ℝ) :=
          mul_div_mul_right _ _ hqpos.ne'
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
  have hrem_ratio : |((T % q : ℕ) : ℝ) / (q : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hqpos]
    exact_mod_cast hrem_lt.le
  have hnum : |(∑ k ∈ Finset.range (T % q), f k) - (((T % q : ℕ) : ℝ) / (q : ℝ)) * S| ≤
      C + |S| := by
    calc |(∑ k ∈ Finset.range (T % q), f k) - (((T % q : ℕ) : ℝ) / (q : ℝ)) * S|
      _ ≤ |∑ k ∈ Finset.range (T % q), f k| + |(((T % q : ℕ) : ℝ) / (q : ℝ)) * S| :=
          abs_sub _ _
      _ = |∑ k ∈ Finset.range (T % q), f k| + |((T % q : ℕ) : ℝ) / (q : ℝ)| * |S| := by
          rw [abs_mul]
      _ ≤ C + 1 * |S| :=
          add_le_add hrem_bound (mul_le_mul_of_nonneg_right hrem_ratio (abs_nonneg S))
      _ = C + |S| := by ring
  have hN_lt : (C + |S|) / ε < (T : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hT))
  have hCS_lt : C + |S| < ε * (T : ℝ) := by
    have := (div_lt_iff₀ hε).mp hN_lt
    linarith [mul_comm (T : ℝ) ε]
  linarith

/-- Convergence of finite-horizon energy averages for `optimalOfflineSchedule p q` to $\Psi$. -/
theorem tendsto_avg_stepEnergy_optimalOfflineSchedule {p q : ℕ} {Ψ Δ δ : ℝ}
    (hp : 0 < p) (hpq : p < q) (hδΔ : δ < Δ)
    (hratio : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ)) :
    Tendsto
      (fun T : ℕ ↦
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, stepEnergy Δ δ (optimalOfflineSchedule p q k))
      atTop (nhds Ψ) := by
  have hq : 0 < q := lt_trans hp hpq
  have ht := tendsto_cesaro_of_periodic
    (f := fun k ↦ stepEnergy Δ δ (optimalOfflineSchedule p q k)) hq
    (fun k ↦ by rw [optimalOfflineSchedule_periodic])
  have heq : (1 / (q : ℝ)) * ∑ k ∈ Finset.range q, stepEnergy Δ δ (optimalOfflineSchedule p q k) =
      Ψ := by
    rw [sum_stepEnergy_optimalOfflineSchedule_period Δ δ hp hpq.le, one_div_mul_eq_div]
    exact energy_budget_div_eq hq hpq.le hδΔ hratio
  rwa [heq] at ht

/-- Asymptotic $\limsup$ average energy consumption of `optimalOfflineSchedule p q` equals
$\Psi$. -/
theorem limsup_stepEnergy_optimalOfflineSchedule {p q : ℕ} {Ψ Δ δ : ℝ}
    (hp : 0 < p) (hpq : p < q) (hδΔ : δ < Δ)
    (hratio : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ)) :
    limsup
      (fun T : ℕ ↦
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, stepEnergy Δ δ (optimalOfflineSchedule p q k))
      atTop = Ψ :=
  (tendsto_avg_stepEnergy_optimalOfflineSchedule hp hpq hδΔ hratio).limsup_eq

/-- Proposition 3.2 (energy part): `energyCost Δ δ (optimalOfflineSchedule p q) = Ψ`. -/
theorem energyCost_optimalOfflineSchedule {p q : ℕ} {Ψ Δ δ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hδΔ : δ < Δ) (hratio : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ)) :
    energyCost Δ δ (optimalOfflineSchedule p q) = Ψ := by
  rw [energyCost_def, funext (finiteEnergyAvg_def _ _ _)]
  exact limsup_stepEnergy_optimalOfflineSchedule hp hpq hδΔ hratio

/-- Theorem 3.1 (energy feasibility): `optimalOfflineSchedule p q` satisfies the energy constraint
$\Phi(\theta_{\text{off}}^\star) \le \Psi$ of Problem 2.2. -/
theorem isFeasibleSchedule_optimalOfflineSchedule {p q : ℕ} {Ψ Δ δ : ℝ} (hp : 0 < p)
    (hpq : p < q) (hδΔ : δ < Δ) (hratio : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ)) :
    IsFeasibleSchedule Δ δ Ψ (optimalOfflineSchedule p q) := by
  rw [isFeasibleSchedule_iff, energyCost_optimalOfflineSchedule hp hpq hδΔ hratio]

/-- Closed-form asymptotic expected estimation error covariance trace $J(\theta_{\text{off}}^\star)$
from Proposition 3.2. -/
noncomputable def offlineOptimalTraceCost (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (p q : ℕ) : ℝ :=
  let s₀ := offlineBaseZeros p q
  let m := offlineLongCount p q
  let n := offlineShortCount p q
  (1 / ((m * (s₀ + 2) + n * (s₀ + 1) : ℕ) : ℝ)) *
    ((m : ℝ) * offlineBlockTraceSum A Q Pbar lam (s₀ + 1) +
      (n : ℝ) * offlineBlockTraceSum A Q Pbar lam s₀)

/-- Definitional unfolding of `offlineOptimalTraceCost`. -/
lemma offlineOptimalTraceCost_def (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (p q : ℕ) :
    offlineOptimalTraceCost A Q Pbar lam p q =
      (1 / ((offlineLongCount p q * (offlineBaseZeros p q + 2) +
        offlineShortCount p q * (offlineBaseZeros p q + 1) : ℕ) : ℝ)) *
        ((offlineLongCount p q : ℝ) *
            offlineBlockTraceSum A Q Pbar lam (offlineBaseZeros p q + 1) +
          (offlineShortCount p q : ℝ) *
            offlineBlockTraceSum A Q Pbar lam (offlineBaseZeros p q)) := by
  delta offlineOptimalTraceCost; rfl

/-- Expanded trace formula matching Proposition 3.2 of the paper verbatim. -/
theorem offlineOptimalTraceCost_eq_expanded (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (p q : ℕ) :
    offlineOptimalTraceCost A Q Pbar lam p q =
      (1 / ((offlineLongCount p q * (offlineBaseZeros p q + 2) +
        offlineShortCount p q * (offlineBaseZeros p q + 1) : ℕ) : ℝ)) *
        (((offlineLongCount p q : ℝ) * (1 + lam * ((offlineBaseZeros p q + 1 : ℕ) : ℝ))) • Pbar +
          ((offlineShortCount p q : ℝ) * (1 + lam * (offlineBaseZeros p q : ℝ))) • Pbar +
          (offlineLongCount p q : ℝ) • ∑ i ∈ Finset.Icc 1 (offlineBaseZeros p q + 1),
            ((1 + lam * (((offlineBaseZeros p q + 1 : ℕ) : ℝ) - i)) * (1 - lam) ^ i) •
              ((lyapunovOp A Q)^[i] Pbar) +
          (offlineShortCount p q : ℝ) • ∑ i ∈ Finset.Icc 1 (offlineBaseZeros p q),
            ((1 + lam * ((offlineBaseZeros p q : ℝ) - i)) * (1 - lam) ^ i) •
              ((lyapunovOp A Q)^[i] Pbar)).trace := by
  rw [offlineOptimalTraceCost_def]
  congr 1
  simp only [offlineBlockTraceSum_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Deterministic recursion for the expected remote error covariance matrix $\mathbb{E}[P_k]$
under a power schedule $\theta$ and low-power packet arrival probability $\lambda$. -/
def expectedErrorCov (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (θ : PowerSchedule) :
    ℕ → Matrix nx nx ℝ :=
  Nat.rec Pbar (fun k ih ↦
    if θ k then Pbar else lam • Pbar + (1 - lam) • lyapunovOp A Q ih)

@[simp]
lemma expectedErrorCov_zero (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (θ : PowerSchedule) :
    expectedErrorCov A Q Pbar lam θ 0 = Pbar := by
  delta expectedErrorCov; rfl

@[simp]
lemma expectedErrorCov_succ (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (θ : PowerSchedule) (k : ℕ) :
    expectedErrorCov A Q Pbar lam θ (k + 1) =
      if θ k then Pbar else lam • Pbar + (1 - lam) • lyapunovOp A Q
        (expectedErrorCov A Q Pbar lam θ k) := by
  delta expectedErrorCov; rfl

private lemma lyapunovOp_sum_of_sum_eq_one {ι : Type*} (A Q : Matrix nx nx ℝ)
    (s : Finset ι) (w : ι → ℝ) (X : ι → Matrix nx nx ℝ) (hw : ∑ i ∈ s, w i = 1) :
    lyapunovOp A Q (∑ i ∈ s, w i • X i) = ∑ i ∈ s, w i • lyapunovOp A Q (X i) := by
  rw [lyapunovOp_def, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, lyapunovOp_def, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, hw, one_smul]

private def geomBlockWeight (lam : ℝ) (u i : ℕ) : ℝ :=
  if i = u then (1 - lam) ^ u else lam * (1 - lam) ^ i

private lemma sum_geomBlockWeight (lam : ℝ) (u : ℕ) :
    ∑ i ∈ Finset.range (u + 1), geomBlockWeight lam u i = 1 := by
  induction u with
  | zero => simp [geomBlockWeight]
  | succ u ih =>
    rw [Finset.sum_range_succ]
    have hlast : geomBlockWeight lam (u + 1) (u + 1) = (1 - lam) ^ (u + 1) := by
      simp [geomBlockWeight]
    have hprev : ∑ i ∈ Finset.range (u + 1), geomBlockWeight lam (u + 1) i =
        ∑ i ∈ Finset.range (u + 1), lam * (1 - lam) ^ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : i ≠ u + 1 := by have := Finset.mem_range.mp hi; omega
        simp [geomBlockWeight, hne]
    rw [hlast, hprev, Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range u, lam * (1 - lam) ^ i =
        ∑ i ∈ Finset.range u, geomBlockWeight lam u i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : i ≠ u := by have := Finset.mem_range.mp hi; omega
        simp [geomBlockWeight, hne]
    rw [hsplit]
    have hih : ∑ i ∈ Finset.range u, geomBlockWeight lam u i = 1 - (1 - lam) ^ u := by
      have h1 := ih
      rw [Finset.sum_range_succ] at h1
      have h2 : geomBlockWeight lam u u = (1 - lam) ^ u := by simp [geomBlockWeight]
      linarith
    rw [hih, pow_succ]; ring

private lemma expectedErrorCov_block_step (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ)
    {θ : PowerSchedule} {t₀ r u : ℕ} (ht₀ : θ t₀ = true)
    (hlow : ∀ v : ℕ, 1 ≤ v → v ≤ r → θ (t₀ + v) = false) (hu : u ≤ r) :
    expectedErrorCov A Q Pbar lam θ (t₀ + 1 + u) =
      ∑ i ∈ Finset.range (u + 1), geomBlockWeight lam u i • ((lyapunovOp A Q)^[i] Pbar) := by
  induction u with
  | zero => simp [ht₀, geomBlockWeight]
  | succ u ih =>
    have hidx : t₀ + 1 + (u + 1) = (t₀ + (u + 1)) + 1 := by ring
    have hidx' : t₀ + (u + 1) = t₀ + 1 + u := by ring
    have hlow_step : θ (t₀ + (u + 1)) = false :=
      hlow (u + 1) (Nat.succ_le_succ (Nat.zero_le u)) hu
    rw [hidx, expectedErrorCov_succ,
      ite_eq_right_iff.mpr (fun hc ↦ absurd (hlow_step.symm.trans hc) Bool.false_ne_true),
      hidx', ih (Nat.le_of_succ_le hu),
      lyapunovOp_sum_of_sum_eq_one A Q _ _ _ (sum_geomBlockWeight lam u), Finset.smul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [geomBlockWeight, Nat.zero_ne_add_one, ↓reduceIte, pow_zero, mul_one,
      Function.iterate_zero_apply, Function.iterate_succ_apply', smul_smul]
    rw [add_comm (lam • Pbar)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiu : i = u
    · subst hiu; simp only [↓reduceIte, pow_succ]; congr 1; ring
    · have hne : i + 1 ≠ u + 1 := by omega
      simp only [hiu, hne, ↓reduceIte, pow_succ]; congr 1; ring

private lemma trace_sum_expectedErrorCov_block (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ)
    {θ : PowerSchedule} {t₀ r : ℕ} (ht₀ : θ t₀ = true)
    (hlow : ∀ v : ℕ, 1 ≤ v → v ≤ r → θ (t₀ + v) = false) :
    ∑ u ∈ Finset.range (r + 1),
      (expectedErrorCov A Q Pbar lam θ (t₀ + 1 + u)).trace =
      offlineBlockTraceSum A Q Pbar lam r := by
  rw [offlineBlockTraceSum_eq_sum_range]
  have hstep : ∑ u ∈ Finset.range (r + 1),
      (expectedErrorCov A Q Pbar lam θ (t₀ + 1 + u)).trace =
      ∑ u ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (u + 1),
        geomBlockWeight lam u i * ((lyapunovOp A Q)^[i] Pbar).trace := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu' : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [expectedErrorCov_block_step A Q Pbar lam ht₀ hlow hu', trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul]
  rw [hstep]
  have hrewrite : ∀ u ∈ Finset.range (r + 1),
      ∑ i ∈ Finset.range (u + 1), geomBlockWeight lam u i * ((lyapunovOp A Q)^[i] Pbar).trace =
      ∑ i ∈ Finset.range (r + 1),
        (if i ≤ u then geomBlockWeight lam u i else 0) * ((lyapunovOp A Q)^[i] Pbar).trace := by
    intro u hu
    have hu' : u < r + 1 := Finset.mem_range.mp hu
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_mul]
  congr 1
  have hico_all : ∑ u ∈ Finset.range (r + 1), (if i ≤ u then geomBlockWeight lam u i else 0) =
      ∑ u ∈ Finset.Ico i (r + 1), geomBlockWeight lam u i := by
    rw [← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hico_all, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hi')]
  simp only [geomBlockWeight, ↓reduceIte]
  have hrest : ∑ u ∈ Finset.Ico (i + 1) (r + 1),
      (if i = u then (1 - lam) ^ u else lam * (1 - lam) ^ i) =
      ∑ _ ∈ Finset.Ico (i + 1) (r + 1), lam * (1 - lam) ^ i :=
    Finset.sum_congr rfl fun u hu ↦ by
      have hne : i ≠ u := by have := (Finset.mem_Ico.mp hu).1; omega
      simp [hne]
  have hsub : r + 1 - (i + 1) = r - i := by omega
  rw [hrest, Finset.sum_const, Nat.card_Ico, hsub, nsmul_eq_mul, Nat.cast_sub hi']; ring

private lemma expectedErrorCov_optimalOfflineSchedule_succ_periodic (A Q Pbar : Matrix nx nx ℝ)
    (lam : ℝ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (k : ℕ) :
    expectedErrorCov A Q Pbar lam (optimalOfflineSchedule p q) ((k + 1) + q) =
      expectedErrorCov A Q Pbar lam (optimalOfflineSchedule p q) (k + 1) := by
  induction k with
  | zero =>
    have h0 : optimalOfflineSchedule p q q = true := by
      have hq0 : optimalOfflineSchedule p q (0 + q) = true := by
        rw [optimalOfflineSchedule_periodic, optimalOfflineSchedule_zero hp hpq]
      simpa using hq0
    have hq1 : (0 + 1) + q = q + 1 := by ring
    rw [hq1, expectedErrorCov_succ, ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc),
      expectedErrorCov_succ,
      ite_eq_left_iff.mpr (fun hc ↦ absurd (optimalOfflineSchedule_zero hp hpq) hc)]
  | succ k ih =>
    have heq : (k + 1 + 1) + q = ((k + 1) + q) + 1 := by ring
    rw [heq, expectedErrorCov_succ, optimalOfflineSchedule_periodic, ih, ← expectedErrorCov_succ]

/-- Expected error covariance trace sequence $\mathrm{Tr}(\mathbb{E}[P_k])$ induced by
`optimalOfflineSchedule p q`. -/
def offlineOptimalExpectedTrace (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (p q k : ℕ) : ℝ :=
  (expectedErrorCov A Q Pbar lam (optimalOfflineSchedule p q) k).trace

/-- Pointwise evaluation of `offlineOptimalExpectedTrace`. -/
@[simp]
lemma offlineOptimalExpectedTrace_apply (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (p q k : ℕ) :
    offlineOptimalExpectedTrace A Q Pbar lam p q k =
      (expectedErrorCov A Q Pbar lam (optimalOfflineSchedule p q) k).trace := by
  delta offlineOptimalExpectedTrace; rfl

private lemma trace_sum_expectedErrorCov_decide_block (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ)
    (θ : PowerSchedule) (t₀ r : ℕ) (hblock : ∀ u < r + 1, θ (t₀ + u) = decide (u = 0)) :
    ∑ u ∈ Finset.range (r + 1), (expectedErrorCov A Q Pbar lam θ (t₀ + u + 1)).trace =
      offlineBlockTraceSum A Q Pbar lam r := by
  have hfirst : θ t₀ = true := by
    have h := hblock 0 (Nat.zero_lt_succ _); rw [Nat.add_zero, decide_eq_true rfl] at h; exact h
  have hsub := trace_sum_expectedErrorCov_block A Q Pbar lam hfirst
    (fun v hv1 hvr ↦ by rw [hblock v (Nat.lt_succ_of_le hvr)]; simp [Nat.ne_of_gt hv1])
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hsub
  congr 2; ring

/-- Convergence of finite-horizon expected error covariance trace averages for
`optimalOfflineSchedule p q` to `offlineOptimalTraceCost A Q Pbar lam p q`. -/
theorem tendsto_avg_offlineOptimalExpectedTrace (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ k ∈ Finset.range T, offlineOptimalExpectedTrace A Q Pbar lam p q (k + 1))
      atTop (nhds (offlineOptimalTraceCost A Q Pbar lam p q)) := by
  have hq : 0 < q := lt_trans hp hpq
  have hper_seq : ∀ k : ℕ,
      offlineOptimalExpectedTrace A Q Pbar lam p q ((k + q) + 1) =
        offlineOptimalExpectedTrace A Q Pbar lam p q (k + 1) := by
    intro k
    simp only [offlineOptimalExpectedTrace_apply]
    have heq : (k + q) + 1 = (k + 1) + q := by ring
    rw [heq, expectedErrorCov_optimalOfflineSchedule_succ_periodic A Q Pbar lam hp hpq.le]
  have ht := tendsto_cesaro_of_periodic
    (f := fun k ↦ offlineOptimalExpectedTrace A Q Pbar lam p q (k + 1)) hq hper_seq
  have hlim : (1 / (q : ℝ)) *
      ∑ k ∈ Finset.range q, offlineOptimalExpectedTrace A Q Pbar lam p q (k + 1) =
      offlineOptimalTraceCost A Q Pbar lam p q := by
    rw [offlineOptimalTraceCost_def, offline_period_eq hp hpq.le]
    congr 1
    simp only [offlineOptimalExpectedTrace_apply]
    rw [sum_period_split _ hp hpq.le]
    set s₀ := offlineBaseZeros p q
    set m := offlineLongCount p q
    set n := offlineShortCount p q
    have hlong : ∀ j ∈ Finset.range m, ∑ u ∈ Finset.range (s₀ + 2),
        (expectedErrorCov A Q Pbar lam (optimalOfflineSchedule p q) (j * (s₀ + 2) + u + 1)).trace =
        offlineBlockTraceSum A Q Pbar lam (s₀ + 1) := fun j hj ↦
      trace_sum_expectedErrorCov_decide_block A Q Pbar lam (optimalOfflineSchedule p q)
        (j * (s₀ + 2)) (s₀ + 1)
        (fun _ hu ↦ optimalOfflineSchedule_long_block hp hpq.le (Finset.mem_range.mp hj) hu)
    have hshort : ∀ j ∈ Finset.range n, ∑ u ∈ Finset.range (s₀ + 1),
        (expectedErrorCov A Q Pbar lam (optimalOfflineSchedule p q)
          (m * (s₀ + 2) + j * (s₀ + 1) + u + 1)).trace =
        offlineBlockTraceSum A Q Pbar lam s₀ := fun j hj ↦
      trace_sum_expectedErrorCov_decide_block A Q Pbar lam (optimalOfflineSchedule p q)
        (m * (s₀ + 2) + j * (s₀ + 1)) s₀
        (fun _ hu ↦ optimalOfflineSchedule_short_block hp hpq.le (Finset.mem_range.mp hj) hu)
    rw [Finset.sum_congr rfl hlong, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_congr rfl hshort, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [hlim] at ht

/-- Asymptotic $\limsup$ expected error covariance trace of `optimalOfflineSchedule p q` equals
`offlineOptimalTraceCost A Q Pbar lam p q`. -/
theorem limsup_offlineOptimalExpectedTrace (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    limsup
      (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ k ∈ Finset.range T, offlineOptimalExpectedTrace A Q Pbar lam p q (k + 1))
      atTop = offlineOptimalTraceCost A Q Pbar lam p q :=
  (tendsto_avg_offlineOptimalExpectedTrace A Q Pbar lam hp hpq).limsup_eq

/-- Proposition 3.2 (estimation trace part): `estimationCost` of `offlineOptimalExpectedTrace`
equals `offlineOptimalTraceCost A Q Pbar lam p q`. -/
theorem estimationCost_offlineOptimalExpectedTrace (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    estimationCost (offlineOptimalExpectedTrace A Q Pbar lam p q) =
      offlineOptimalTraceCost A Q Pbar lam p q := by
  rw [estimationCost_def, funext (finiteEstimationAvg_def _)]
  exact limsup_offlineOptimalExpectedTrace A Q Pbar lam hp hpq

/-- Theorem 3.1 (optimality among period-$q$ schedules with $p$ high-power steps): for any
partition of the $q - p$ low-power steps into $p$ inter-transmission intervals
$r : \mathrm{Fin}\,p \to \mathbb{N}$ summing to $q - p$, `optimalOfflineSchedule p q` achieves
the minimum per-period average expected covariance trace. -/
theorem offlineOptimalTraceCost_le_of_partition {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hlam : lam ≤ 1) {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (r : Fin p → ℕ) (hr : ∑ j : Fin p, r j = q - p) :
    offlineOptimalTraceCost A Q Pbar lam p q ≤
      (1 / (q : ℝ)) * ∑ j : Fin p, offlineBlockTraceSum A Q Pbar lam (r j) := by
  have hq : 0 < q := lt_trans hp hpq
  rw [offlineOptimalTraceCost_def, offline_period_eq hp hpq.le]
  exact mul_le_mul_of_nonneg_left
    (offlineBlockTraceSum_balanced_le hQ hR hss hlam hp hpq.le r hr) (by positivity)

end MainTheorems

end Papers.arxiv_1506_07955
