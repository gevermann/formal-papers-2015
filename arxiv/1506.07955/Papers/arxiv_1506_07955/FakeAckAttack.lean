module

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_1506_07955.SystemModel

/-!
# Fake-Acknowledgment Attack Pattern, Markov Chain Model, and Ergodic Performance

Formalization of the periodic denial-of-service fake-acknowledgment attack pattern against the
ACK-based online remote state estimation power schedule $\theta_{\mathrm{on}}$, its worked
illustrative trajectory, the induced finite-state Markov chain $(\tau_k, \sigma_k)$ on
$\mathcal{S}$ with exact cardinality $|\mathcal{S}| = \frac{1}{2}r(r+1)z_0 + t(z_0+1)$, the
transition probability matrix $\mathcal{T}_s$ (including the $11 \times 11$ instance for
$z_0 = 2, r = 1, t = 3$), unichain ergodicity, uniqueness of the stationary distribution
$\Pi^\star$, and Cesàro convergence of the attacked expected estimation cost
$J(\tilde{\theta}_{\mathrm{on}})$.

## Main declarations

- `Papers.arxiv_1506_07955.attackerStep`, `Papers.arxiv_1506_07955.onlineWithAttackStep`,
  `Papers.arxiv_1506_07955.example_4_1_attacker_period`,
  `Papers.arxiv_1506_07955.example_4_1_trajectory`: periodic fake-ACK blocker and coupled
  online schedule transition step with worked period-3 example (Example 4.1).
- `Papers.arxiv_1506_07955.IsAttackState`, `Papers.arxiv_1506_07955.AttackState`,
  `Papers.arxiv_1506_07955.card_attackState`, `Papers.arxiv_1506_07955.card_attackState_real`,
  `Papers.arxiv_1506_07955.card_attackState_example`: finite state space $\mathcal{S}$ and
  exact cardinality formula.
- `Papers.arxiv_1506_07955.attackTransitionMatrix`,
  `Papers.arxiv_1506_07955.isStochasticMatrix_attackTransitionMatrix`: transition probability
  matrix $\mathcal{T}_s$ and row-stochasticity proof, plus concrete entries for
  $z_0 = 2, r = 1, t = 3$ (Eq. (12)).
- `Papers.arxiv_1506_07955.isUnichain_attackTransitionMatrix`,
  `Papers.arxiv_1506_07955.attackStationaryDist`,
  `Papers.arxiv_1506_07955.attackedExpectedTraceCost`,
  `Papers.arxiv_1506_07955.tendsto_cesaro_attackedExpectedTrace`,
  `Papers.arxiv_1506_07955.tendsto_cesaro_attackedExpectedTrace_succ`,
  `Papers.arxiv_1506_07955.tendsto_cesaro_attackedExpectedTrace_of_isProbDist`: unichain
  ergodicity, unique stationary distribution $\Pi^\star$ (Eq. (13)), and Cesàro trace convergence
  to $J(\tilde{\theta}_{\mathrm{on}})$.

## Source correspondence

- `fake_ACK_attack.tex` (`arXiv:1506.07955v1`), Section IV-A and Section IV-B: Algorithm 1,
  Example 4.1 (Figure 4), state space $\mathcal{S}$ and cardinality (unnumbered displays),
  concrete $11 \times 11$ transition matrix $\mathcal{T}_s$ (Eq. (12)), stationary equations
  (Eq. (13)), and ergodic performance $J(\tilde{\theta}_{\text{on}})$ (unnumbered display).

## Formalization Notes

- In Algorithm 1 (`fake_ACK_attack.tex`, line 329), the blocking guard is written `counter ≤ r`
  with `counter` initialized to `0`, which would block the first `r + 1` flag-ACKs
  (`counter = 0, 1, ..., r`) rather than the first `r` flag-ACKs (`counter = 0, 1, ..., r - 1`)
  stated in Section IV-A (item 2), Example 4.1, and Section IV-B (transition rules 2 and 3,
  `σ_k < r` vs. `r ≤ σ_k < t - 1`). `attackerStep` uses `decide (r ≤ counter)` for
  `passedFlagAck`, blocking precisely when `counter < r`.
- In Eq. (12) (`fake_ACK_attack.tex`, lines 448–464), the $11 \times 11$ matrix for
  $z_0 = 2, r = 1, t = 3$ is displayed in column-stochastic transpose form $\mathcal{T}_s^\top$
  (consistent with $\mathcal{T}_s \Pi = \Pi$ in Eq. (13)), and places the $\lambda$ entry of
  state $(2, 0)$ (column 3) in row 1 corresponding to $(0, 0)$ rather than row 4 corresponding to
  $(0, 1)$; transition rule 2 (lines 420–427) sends $(2, 0) \mapsto (0, 1)$ with probability
  $\lambda$ and $(2, 0) \mapsto (3, 1)$ with probability $1 - \lambda$.
-/

public section

namespace Papers.arxiv_1506_07955

open Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### Section IV-A: Periodic Fake-ACK Attack Pattern and Example -/

section AttackPattern

/-- Single-step action of the periodic fake-ACK attacker with blocking budget `r` and period `t`.
When `flagAck` is `false`, the counter is unchanged and no flag-ACK passes; when `flagAck` is
`true`, the packet passes iff `r ≤ counter` (blocking the first `r` flag-ACKs in each period)
and `counter` increments modulo `t`. -/
def attackerStep (r t counter : ℕ) (flagAck : Bool) : ℕ × Bool :=
  if flagAck then
    (if counter + 1 = t then 0 else counter + 1, decide (r ≤ counter))
  else
    (counter, false)

/-- Definitional unfolding of `attackerStep`. -/
lemma attackerStep_def (r t counter : ℕ) (flagAck : Bool) :
    attackerStep r t counter flagAck =
      if flagAck then
        (if counter + 1 = t then 0 else counter + 1, decide (r ≤ counter))
      else
        (counter, false) := by
  delta attackerStep; rfl

/-- Evaluation of `attackerStep` when no flag-ACK is sent. -/
@[simp, grind =]
lemma attackerStep_false (r t counter : ℕ) :
    attackerStep r t counter false = (counter, false) := by
  delta attackerStep; rfl

/-- Evaluation of `attackerStep` when a flag-ACK is sent. -/
@[simp, grind =]
lemma attackerStep_true (r t counter : ℕ) :
    attackerStep r t counter true =
      (if counter + 1 = t then 0 else counter + 1, decide (r ≤ counter)) := by
  delta attackerStep; rfl

/-- One time-step transition of the coupled `(τ, σ)` process under activated memory length `z₀`,
attacker parameters `(r, t)`, and low-power Bernoulli channel realization `lowArrival`. A
flag-ACK is emitted whenever `0 < τ` and `z₀ ∣ τ`; if unblocked by the attacker, the sensor uses
high power `Δ` and succeeds with probability `1`, otherwise it uses low power `δ` and succeeds
iff `lowArrival = true`. Returns `((nextTau, nextCounter), flagAck)`. -/
def onlineWithAttackStep (z₀ r t : ℕ) (state : ℕ × ℕ) (lowArrival : Bool) :
    (ℕ × ℕ) × Bool :=
  let flagAck : Bool := decide (0 < state.1 ∧ state.1 % z₀ = 0)
  let step := attackerStep r t state.2 flagAck
  let arrival : Bool := step.2 || lowArrival
  ((if arrival then 0 else state.1 + 1, step.1), flagAck)

/-- Definitional unfolding of `onlineWithAttackStep`. -/
lemma onlineWithAttackStep_def (z₀ r t : ℕ) (state : ℕ × ℕ) (lowArrival : Bool) :
    onlineWithAttackStep z₀ r t state lowArrival =
      let flagAck : Bool := decide (0 < state.1 ∧ state.1 % z₀ = 0)
      let step := attackerStep r t state.2 flagAck
      let arrival : Bool := step.2 || lowArrival
      ((if arrival then 0 else state.1 + 1, step.1), flagAck) := by
  delta onlineWithAttackStep; rfl

/-- Entrywise evaluation of `onlineWithAttackStep`. -/
@[simp, grind =]
lemma onlineWithAttackStep_apply (z₀ r t : ℕ) (state : ℕ × ℕ) (lowArrival : Bool) :
    onlineWithAttackStep z₀ r t state lowArrival =
      let flagAck : Bool := decide (0 < state.1 ∧ state.1 % z₀ = 0)
      let step := attackerStep r t state.2 flagAck
      ((if step.2 || lowArrival then 0 else state.1 + 1, step.1), flagAck) := by
  delta onlineWithAttackStep; rfl

/-- Worked attacker cycle for Example 4.1 (`z₀ = 2, r = 2, t = 3`): the first two flag-ACKs
(`counter = 0, 1`) are blocked (`passedFlagAck = false`), while the third flag-ACK (`counter = 2`)
passes unblocked and resets `counter` to `0`. -/
theorem example_4_1_attacker_period :
    attackerStep 2 3 0 true = (1, false) ∧
      attackerStep 2 3 1 true = (2, false) ∧
      attackerStep 2 3 2 true = (0, true) := by
  decide

/-- Worked realization of `onlineWithAttackStep 2 2 3` from `(0, 0)` (Example 4.1): two
consecutive packet losses trigger the first flag-ACK at `(2, 0)` (blocked, `counter : 0 → 1`), an
arrival followed by two losses triggers the second flag-ACK at `(2, 1)` (blocked,
`counter : 1 → 2`), and two further losses reach `(4, 2)` where the third flag-ACK passes
unblocked and resets the state to `(0, 0)`. -/
theorem example_4_1_trajectory :
    let s1 := onlineWithAttackStep 2 2 3 (0, 0) false
    let s2 := onlineWithAttackStep 2 2 3 s1.1 false
    let s3 := onlineWithAttackStep 2 2 3 s2.1 true
    let s4 := onlineWithAttackStep 2 2 3 s3.1 false
    let s5 := onlineWithAttackStep 2 2 3 s4.1 false
    let s6 := onlineWithAttackStep 2 2 3 s5.1 false
    let s7 := onlineWithAttackStep 2 2 3 s6.1 false
    let s8 := onlineWithAttackStep 2 2 3 s7.1 false
    s1 = ((1, 0), false) ∧
      s2 = ((2, 0), false) ∧
      s3 = ((0, 1), true) ∧
      s4 = ((1, 1), false) ∧
      s5 = ((2, 1), false) ∧
      s6 = ((3, 2), true) ∧
      s7 = ((4, 2), false) ∧
      s8 = ((0, 0), true) := by
  decide

end AttackPattern

/-! ### Section IV-B: Markov State Space $\mathcal{S}$ and Cardinality -/

section StateSpace

/-- Membership predicate for the finite Markov state space $\mathcal{S}$ of pairs $(\tau, \sigma)$:
`0 ≤ τ ≤ z₀ * (σ + 1)` when `σ ≤ r`, and `0 ≤ τ ≤ z₀` when `r < σ < t`. -/
def IsAttackState (z₀ r t : ℕ) (s : ℕ × ℕ) : Prop :=
  (s.2 ≤ r ∧ s.1 ≤ z₀ * (s.2 + 1)) ∨ (r < s.2 ∧ s.2 < t ∧ s.1 ≤ z₀)

/-- Definitional unfolding of `IsAttackState`. -/
lemma isAttackState_def (z₀ r t : ℕ) (s : ℕ × ℕ) :
    IsAttackState z₀ r t s =
      ((s.2 ≤ r ∧ s.1 ≤ z₀ * (s.2 + 1)) ∨ (r < s.2 ∧ s.2 < t ∧ s.1 ≤ z₀)) := by
  delta IsAttackState; rfl

/-- Unfolding equivalence for `IsAttackState`. -/
@[simp, grind =]
lemma isAttackState_iff (z₀ r t : ℕ) (s : ℕ × ℕ) :
    IsAttackState z₀ r t s ↔
      (s.2 ≤ r ∧ s.1 ≤ z₀ * (s.2 + 1)) ∨ (r < s.2 ∧ s.2 < t ∧ s.1 ≤ z₀) := by
  delta IsAttackState; exact Iff.rfl

instance instDecidableIsAttackState (z₀ r t : ℕ) (s : ℕ × ℕ) :
    Decidable (IsAttackState z₀ r t s) :=
  inferInstanceAs (Decidable ((s.2 ≤ r ∧ s.1 ≤ z₀ * (s.2 + 1)) ∨
    (r < s.2 ∧ s.2 < t ∧ s.1 ≤ z₀)))

/-- The finite Markov state space $\mathcal{S}$ for the attacked online schedule. -/
abbrev AttackState (z₀ r t : ℕ) := {s : ℕ × ℕ // IsAttackState z₀ r t s}

instance instFintypeAttackState (z₀ r t : ℕ) : Fintype (AttackState z₀ r t) :=
  Fintype.ofEquiv
    {p : Fin (z₀ * (max r t + 1) + 1) × Fin (max r t + 1) //
      IsAttackState z₀ r t (p.1.1, p.2.1)}
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.2.1), p.2⟩
      invFun := fun s ↦
        ⟨(⟨s.1.1, by
            have h1 : z₀ ≤ z₀ * (max r t + 1) := Nat.le_mul_of_pos_right z₀ (Nat.succ_pos _)
            have h2 : z₀ * (s.1.2 + 1) ≤ z₀ * (max r t + 1) :=
              Nat.mul_le_mul_left z₀ (by rcases s.2 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
            rcases s.2 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩,
          ⟨s.1.2, by rcases s.2 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega⟩), s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical dependent-sum decomposition of `AttackState z₀ r t` over `σ : Fin t` when `r < t`. -/
def attackStateEquivSigma (z₀ r t : ℕ) (hrt : r < t) :
    AttackState z₀ r t ≃ Σ σ : Fin t, Fin (if σ.1 ≤ r then z₀ * (σ.1 + 1) + 1 else z₀ + 1) where
  toFun s :=
    ⟨⟨s.1.2, by rcases s.2 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega⟩,
      ⟨s.1.1, by
        by_cases h1 : s.1.2 ≤ r
        · simp only [h1, ↓reduceIte]
          rcases s.2 with ⟨_, h2⟩ | ⟨hgt, _, _⟩ <;> omega
        · simp only [h1, ↓reduceIte]
          rcases s.2 with ⟨hle, _⟩ | ⟨_, _, h2⟩
          · exact absurd hle h1
          · omega⟩⟩
  invFun p :=
    ⟨(p.2.1, p.1.1), by
      have hp := p.2.2
      by_cases h1 : p.1.1 ≤ r
      · simp only [h1, ↓reduceIte] at hp
        left; exact ⟨h1, by dsimp; omega⟩
      · simp only [h1, ↓reduceIte] at hp
        right; exact ⟨by omega, p.1.2, by omega⟩⟩
  left_inv s := by ext <;> rfl
  right_inv p := by
    ext
    · rfl
    · simp

private lemma two_mul_sum_fiber_le (z₀ r : ℕ) :
    2 * ∑ i ∈ Finset.range (r + 1), (z₀ * (i + 1) + 1) = (r + 1) * (z₀ * (r + 2) + 2) := by
  induction r with
  | zero => simp; ring
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Exact cardinality formula $|\mathcal{S}| = \frac{1}{2} r(r + 1) z_0 + t(z_0 + 1)$ in `ℕ` for
`r < t`. -/
theorem card_attackState {z₀ r t : ℕ} (hrt : r < t) :
    Fintype.card (AttackState z₀ r t) = r * (r + 1) * z₀ / 2 + t * (z₀ + 1) := by
  rw [Fintype.card_congr (attackStateEquivSigma z₀ r t hrt), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ r then z₀ * (i + 1) + 1 else z₀ + 1) t]
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun i ↦ if i ≤ r then z₀ * (i + 1) + 1 else z₀ + 1) (Nat.succ_le_of_lt hrt)).symm
  rw [hsplit]
  have h1 : ∑ i ∈ Finset.range (r + 1), (if i ≤ r then z₀ * (i + 1) + 1 else z₀ + 1) =
      ∑ i ∈ Finset.range (r + 1), (z₀ * (i + 1) + 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [Nat.lt_succ_iff.mp hi]
  have h2 : ∑ i ∈ Finset.Ico (r + 1) t, (if i ≤ r then z₀ * (i + 1) + 1 else z₀ + 1) =
      (t - (r + 1)) * (z₀ + 1) := by
    have hcongr : ∑ i ∈ Finset.Ico (r + 1) t, (if i ≤ r then z₀ * (i + 1) + 1 else z₀ + 1) =
        ∑ _ ∈ Finset.Ico (r + 1) t, (z₀ + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      simp [not_le.mpr (Nat.lt_of_succ_le hi.1)]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [h1, h2]
  have hdouble : 2 * (∑ i ∈ Finset.range (r + 1), (z₀ * (i + 1) + 1) +
      (t - (r + 1)) * (z₀ + 1)) = r * (r + 1) * z₀ + 2 * (t * (z₀ + 1)) := by
    have ht : (t - (r + 1)) + (r + 1) = t := Nat.sub_add_cancel (Nat.succ_le_of_lt hrt)
    calc 2 * (∑ i ∈ Finset.range (r + 1), (z₀ * (i + 1) + 1) + (t - (r + 1)) * (z₀ + 1))
      _ = 2 * ∑ i ∈ Finset.range (r + 1), (z₀ * (i + 1) + 1) + 2 * ((t - (r + 1)) * (z₀ + 1)) :=
          mul_add 2 _ _
      _ = (r + 1) * (z₀ * (r + 2) + 2) + 2 * ((t - (r + 1)) * (z₀ + 1)) := by
          rw [two_mul_sum_fiber_le]
      _ = r * (r + 1) * z₀ + 2 * (((t - (r + 1)) + (r + 1)) * (z₀ + 1)) := by ring
      _ = r * (r + 1) * z₀ + 2 * (t * (z₀ + 1)) := by rw [ht]
  omega

/-- Real-valued cardinality identity $|\mathcal{S}| = \frac{1}{2} r(r + 1) z_0 + t(z_0 + 1)$ for
`r < t`. -/
theorem card_attackState_real {z₀ r t : ℕ} (hrt : r < t) :
    (Fintype.card (AttackState z₀ r t) : ℝ) =
      (1 / 2 : ℝ) * r * (r + 1) * z₀ + t * (z₀ + 1) := by
  have hnat := card_attackState (z₀ := z₀) hrt
  have heven : 2 ∣ r * (r + 1) * z₀ :=
    dvd_mul_of_dvd_left (Even.two_dvd (Nat.even_mul_succ_self r)) z₀
  have hdouble : 2 * Fintype.card (AttackState z₀ r t) = r * (r + 1) * z₀ + 2 * (t * (z₀ + 1)) := by
    omega
  have hcast : ((2 * Fintype.card (AttackState z₀ r t) : ℕ) : ℝ) =
      ((r * (r + 1) * z₀ + 2 * (t * (z₀ + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hdouble
  push_cast at hcast
  linarith

/-- State-space size $|\mathcal{S}| = 11$ for the concrete parameters $z_0 = 2, r = 1, t = 3$. -/
theorem card_attackState_example : Fintype.card (AttackState 2 1 3) = 11 := by
  rw [card_attackState (by omega)]

end StateSpace

/-! ### Section IV-B: State Transition Probability Matrix $\mathcal{T}_s$ -/

section TransitionMatrix

/-- One-step transition probability matrix $\mathcal{T}_s$ on `AttackState z₀ r t` parameterized by
low-power packet arrival probability `lam`:
1. If `τ % z₀ ≠ 0 ∨ τ = 0`, transition to `(0, σ)` with probability `lam` and `(τ + 1, σ)` with
   probability `1 - lam`;
2. If `τ % z₀ = 0 ∧ τ ≠ 0 ∧ σ < r`, transition to `(0, σ + 1)` with probability `lam` and
   `(τ + 1, σ + 1)` with probability `1 - lam`;
3. If `τ % z₀ = 0 ∧ τ ≠ 0 ∧ r ≤ σ ∧ σ < t - 1`, transition to `(0, σ + 1)` with probability `1`;
4. If `τ % z₀ = 0 ∧ τ ≠ 0 ∧ σ = t - 1`, transition to `(0, 0)` with probability `1`. -/
def attackTransitionMatrix (z₀ r t : ℕ) (lam : ℝ) :
    Matrix (AttackState z₀ r t) (AttackState z₀ r t) ℝ :=
  Matrix.of fun s s' ↦
    if s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0 then
      if s'.1 = (0, s.1.2) then lam else if s'.1 = (s.1.1 + 1, s.1.2) then 1 - lam else 0
    else if s.1.2 < r then
      if s'.1 = (0, s.1.2 + 1) then lam else if s'.1 = (s.1.1 + 1, s.1.2 + 1) then 1 - lam else 0
    else if s.1.2 < t - 1 then
      if s'.1 = (0, s.1.2 + 1) then 1 else 0
    else
      if s'.1 = (0, 0) then 1 else 0

/-- Definitional unfolding of `attackTransitionMatrix`. -/
lemma attackTransitionMatrix_def (z₀ r t : ℕ) (lam : ℝ) :
    attackTransitionMatrix z₀ r t lam =
      Matrix.of fun s s' ↦
        if s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0 then
          if s'.1 = (0, s.1.2) then lam else if s'.1 = (s.1.1 + 1, s.1.2) then 1 - lam else 0
        else if s.1.2 < r then
          if s'.1 = (0, s.1.2 + 1) then lam
          else if s'.1 = (s.1.1 + 1, s.1.2 + 1) then 1 - lam else 0
        else if s.1.2 < t - 1 then
          if s'.1 = (0, s.1.2 + 1) then 1 else 0
        else
          if s'.1 = (0, 0) then 1 else 0 := by
  delta attackTransitionMatrix; rfl

/-- Entrywise evaluation of `attackTransitionMatrix`. -/
@[simp, grind =]
lemma attackTransitionMatrix_apply (z₀ r t : ℕ) (lam : ℝ) (s s' : AttackState z₀ r t) :
    attackTransitionMatrix z₀ r t lam s s' =
      if s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0 then
        if s'.1 = (0, s.1.2) then lam else if s'.1 = (s.1.1 + 1, s.1.2) then 1 - lam else 0
      else if s.1.2 < r then
        if s'.1 = (0, s.1.2 + 1) then lam else if s'.1 = (s.1.1 + 1, s.1.2 + 1) then 1 - lam else 0
      else if s.1.2 < t - 1 then
        if s'.1 = (0, s.1.2 + 1) then 1 else 0
      else
        if s'.1 = (0, 0) then 1 else 0 := by
  delta attackTransitionMatrix; rfl

private lemma isAttackState_zero_snd {z₀ r t : ℕ} (s : AttackState z₀ r t) :
    IsAttackState z₀ r t (0, s.1.2) := by
  rcases s.2 with ⟨h1, _⟩ | ⟨h1, h2, _⟩
  · left; exact ⟨h1, Nat.zero_le _⟩
  · right; exact ⟨h1, h2, Nat.zero_le _⟩

private lemma isAttackState_succ_fst_of_not_trigger {z₀ r t : ℕ} (hz : 1 ≤ z₀)
    (s : AttackState z₀ r t) (hnt : s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0) :
    IsAttackState z₀ r t (s.1.1 + 1, s.1.2) := by
  rcases s.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨h1, ?_⟩
    by_cases heq : s.1.1 = z₀ * (s.1.2 + 1)
    · exfalso
      rcases hnt with hmod | hzero
      · exact hmod (by rw [heq]; exact Nat.mul_mod_right _ _)
      · have hpos : 0 < z₀ * (s.1.2 + 1) := Nat.mul_pos hz (Nat.succ_pos _)
        omega
    · dsimp; omega
  · right
    refine ⟨h1, h2, ?_⟩
    by_cases heq : s.1.1 = z₀
    · exfalso
      rcases hnt with hmod | hzero
      · exact hmod (by rw [heq]; exact Nat.mod_self _)
      · omega
    · dsimp; omega

private lemma isAttackState_zero_succ_of_lt_r {z₀ r t : ℕ} (s : AttackState z₀ r t)
    (hr : s.1.2 < r) : IsAttackState z₀ r t (0, s.1.2 + 1) := by
  left; exact ⟨Nat.succ_le_of_lt hr, Nat.zero_le _⟩

private lemma isAttackState_succ_succ_of_lt_r {z₀ r t : ℕ} (hz : 1 ≤ z₀)
    (s : AttackState z₀ r t) (hr : s.1.2 < r) : IsAttackState z₀ r t (s.1.1 + 1, s.1.2 + 1) := by
  left
  refine ⟨Nat.succ_le_of_lt hr, ?_⟩
  rcases s.2 with ⟨_, h2⟩ | ⟨hgt, _, _⟩
  · have hstep : z₀ * (s.1.2 + 1) + 1 ≤ z₀ * (s.1.2 + 1 + 1) := by
      have : z₀ * (s.1.2 + 1 + 1) = z₀ * (s.1.2 + 1) + z₀ := by ring
      omega
    dsimp; omega
  · dsimp; omega

private lemma isAttackState_zero_succ_of_ge_r {z₀ r t : ℕ} (s : AttackState z₀ r t)
    (hge : ¬ s.1.2 < r) (hlt : s.1.2 < t - 1) : IsAttackState z₀ r t (0, s.1.2 + 1) := by
  right; exact ⟨by omega, by omega, Nat.zero_le _⟩

theorem isAttackState_zero_zero {z₀ r t : ℕ} : IsAttackState z₀ r t (0, 0) := by
  left; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private lemma sum_ite_two_targets {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (p q : ℝ) :
    (∑ x : α, if x = a then p else if x = b then q else 0) = p + q := by
  have h1 : (∑ x : α, if x = a then p else if x = b then q else 0) =
      (∑ x : α, if x = a then p else 0) + ∑ x : α, if x = b then q else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa]
  rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- The transition matrix $\mathcal{T}_s$ is row-stochastic whenever `1 ≤ z₀`, `r < t`, and
`0 ≤ lam ≤ 1`. -/
theorem isStochasticMatrix_attackTransitionMatrix {z₀ r t : ℕ} (hz : 1 ≤ z₀) (_hrt : r < t)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsStochasticMatrix (attackTransitionMatrix z₀ r t lam) := by
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · simp only [attackTransitionMatrix_apply]
    split_ifs <;> linarith
  · simp only [attackTransitionMatrix_apply]
    by_cases hnt : s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0
    · simp only [hnt, ↓reduceIte]
      let a : AttackState z₀ r t := ⟨(0, s.1.2), isAttackState_zero_snd s⟩
      let b : AttackState z₀ r t :=
        ⟨(s.1.1 + 1, s.1.2), isAttackState_succ_fst_of_not_trigger hz s hnt⟩
      have hab : a ≠ b := by intro h; have := congrArg (fun x ↦ x.1.1) h; simp [a, b] at this
      have hcongr : (∑ s' : AttackState z₀ r t,
          if s'.1 = (0, s.1.2) then lam else if s'.1 = (s.1.1 + 1, s.1.2) then 1 - lam else 0) =
          ∑ s' : AttackState z₀ r t,
            if s' = a then lam else if s' = b then 1 - lam else 0 := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        simp only [Subtype.ext_iff, a, b]
      rw [hcongr, sum_ite_two_targets hab, add_sub_cancel]
    · simp only [hnt, ↓reduceIte]
      by_cases hr : s.1.2 < r
      · simp only [hr, ↓reduceIte]
        let a : AttackState z₀ r t := ⟨(0, s.1.2 + 1), isAttackState_zero_succ_of_lt_r s hr⟩
        let b : AttackState z₀ r t :=
          ⟨(s.1.1 + 1, s.1.2 + 1), isAttackState_succ_succ_of_lt_r hz s hr⟩
        have hab : a ≠ b := by intro h; have := congrArg (fun x ↦ x.1.1) h; simp [a, b] at this
        have hcongr : (∑ s' : AttackState z₀ r t,
            if s'.1 = (0, s.1.2 + 1) then lam
            else if s'.1 = (s.1.1 + 1, s.1.2 + 1) then 1 - lam else 0) =
            ∑ s' : AttackState z₀ r t,
              if s' = a then lam else if s' = b then 1 - lam else 0 := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          simp only [Subtype.ext_iff, a, b]
        rw [hcongr, sum_ite_two_targets hab, add_sub_cancel]
      · simp only [hr, ↓reduceIte]
        by_cases hlt : s.1.2 < t - 1
        · simp only [hlt, ↓reduceIte]
          let a : AttackState z₀ r t := ⟨(0, s.1.2 + 1), isAttackState_zero_succ_of_ge_r s hr hlt⟩
          have hcongr : (∑ s' : AttackState z₀ r t, if s'.1 = (0, s.1.2 + 1) then (1 : ℝ) else 0) =
              ∑ s' : AttackState z₀ r t, if s' = a then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            simp only [Subtype.ext_iff, a]
          rw [hcongr, Finset.sum_ite_eq']
          simp
        · simp only [hlt, ↓reduceIte]
          let a : AttackState z₀ r t := ⟨(0, 0), isAttackState_zero_zero⟩
          have hcongr : (∑ s' : AttackState z₀ r t, if s'.1 = (0, 0) then (1 : ℝ) else 0) =
              ∑ s' : AttackState z₀ r t, if s' = a then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            simp only [Subtype.ext_iff, a]
          rw [hcongr, Finset.sum_ite_eq']
          simp

/-- Concrete transition probabilities of $\mathcal{T}_s$ for $z_0 = 2, r = 1, t = 3$ on the
representative states `(0, 0)`, `(2, 0)`, `(2, 1)`, `(4, 1)`, and `(2, 2)`. -/
theorem attackTransitionMatrix_example_entries (lam : ℝ) :
    let T := attackTransitionMatrix 2 1 3 lam
    let s00 : AttackState 2 1 3 := ⟨(0, 0), by decide⟩
    let s10 : AttackState 2 1 3 := ⟨(1, 0), by decide⟩
    let s20 : AttackState 2 1 3 := ⟨(2, 0), by decide⟩
    let s01 : AttackState 2 1 3 := ⟨(0, 1), by decide⟩
    let s31 : AttackState 2 1 3 := ⟨(3, 1), by decide⟩
    let s21 : AttackState 2 1 3 := ⟨(2, 1), by decide⟩
    let s41 : AttackState 2 1 3 := ⟨(4, 1), by decide⟩
    let s02 : AttackState 2 1 3 := ⟨(0, 2), by decide⟩
    let s22 : AttackState 2 1 3 := ⟨(2, 2), by decide⟩
    T s00 s00 = lam ∧ T s00 s10 = 1 - lam ∧
      T s20 s01 = lam ∧ T s20 s31 = 1 - lam ∧
      T s21 s02 = 1 ∧ T s41 s02 = 1 ∧ T s22 s00 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [attackTransitionMatrix_apply]

end TransitionMatrix

/-! ### Section IV-B: Unichain Ergodicity, Stationary Distribution $\Pi^\star$, and Cesàro Cost -/

section ErgodicPerformance

/-- Canonical origin state `(0, 0)` in `AttackState z₀ r t`. -/
def attackZeroState (z₀ r t : ℕ) : AttackState z₀ r t :=
  ⟨(0, 0), isAttackState_zero_zero⟩

/-- Definitional unfolding of `attackZeroState`. -/
lemma attackZeroState_def (z₀ r t : ℕ) :
    attackZeroState z₀ r t = ⟨(0, 0), isAttackState_zero_zero⟩ := by
  delta attackZeroState; rfl

@[simp, grind =]
lemma attackZeroState_val (z₀ r t : ℕ) : (attackZeroState z₀ r t).1 = (0, 0) := by
  delta attackZeroState; rfl

private lemma pow_entry_nonneg {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnonneg : ∀ a b, 0 ≤ P a b) (k : ℕ) (a b : S) : 0 ≤ (P ^ k) a b := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih a w) (hnonneg w b)

private lemma pow_pos_add {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnonneg : ∀ a b, 0 ≤ P a b) {m n : ℕ} {x y z : S}
    (hm : 0 < (P ^ m) x y) (hn : 0 < (P ^ n) y z) :
    0 < (P ^ (m + n)) x z := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos hm hn) ?_
  exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (pow_entry_nonneg hnonneg m x w)
    (pow_entry_nonneg hnonneg n w z)) (Finset.mem_univ y)

private lemma reach_trigger_of_state {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (s : AttackState z₀ r t) :
    ∃ (d : ℕ) (s' : AttackState z₀ r t),
      s'.1 = (s.1.1 + d, s.1.2) ∧ s'.1.1 % z₀ = 0 ∧ s'.1.1 ≠ 0 ∧
        0 < ((attackTransitionMatrix z₀ r t lam) ^ d) s s' := by
  by_cases htrig : s.1.1 % z₀ = 0 ∧ s.1.1 ≠ 0
  · exact ⟨0, s, by simp, htrig.1, htrig.2, by simp⟩
  · have hnt0 : s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0 := by
      by_cases h0 : s.1.1 = 0
      · exact Or.inr h0
      · exact Or.inl fun hmod ↦ htrig ⟨hmod, h0⟩
    have hnonneg := (isStochasticMatrix_attackTransitionMatrix hz hrt hlam0.le hlam1.le).nonneg
    let d := z₀ - s.1.1 % z₀
    have hmod_lt : s.1.1 % z₀ < z₀ := Nat.mod_lt _ hz
    have hstep : ∀ k ≤ d, ∃ sk : AttackState z₀ r t,
        sk.1 = (s.1.1 + k, s.1.2) ∧ 0 < ((attackTransitionMatrix z₀ r t lam) ^ k) s sk := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨s, by simp, ?_⟩
        simp
      | succ k ih =>
        obtain ⟨sk, hsk_eq, hsk_pos⟩ := ih (Nat.le_of_succ_le hk)
        have hnt : sk.1.1 % z₀ ≠ 0 ∨ sk.1.1 = 0 := by
          rw [hsk_eq]
          by_cases hk0 : k = 0
          · subst hk0; simpa using hnt0
          · left
            have hk_lt_d : k < z₀ - s.1.1 % z₀ := hk
            have hrem : (s.1.1 + k) % z₀ = s.1.1 % z₀ + k := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k < z₀),
                Nat.mod_eq_of_lt (by omega : s.1.1 % z₀ + k < z₀)]
            rw [hrem]; omega
        let sk1 : AttackState z₀ r t :=
          ⟨(sk.1.1 + 1, sk.1.2), isAttackState_succ_fst_of_not_trigger hz sk hnt⟩
        have h1 : 0 < attackTransitionMatrix z₀ r t lam sk sk1 := by
          simp only [attackTransitionMatrix_apply, hnt, ↓reduceIte, sk1]
          have hne : (sk.1.1 + 1, sk.1.2) ≠ (0, sk.1.2) := by simp
          simp [hne, sub_pos.mpr hlam1]
        refine ⟨sk1, ?_, pow_pos_add hnonneg (n := 1) hsk_pos (by simpa using h1)⟩
        simp [sk1, hsk_eq, Nat.add_assoc]
    obtain ⟨sd, hsd_eq, hsd_pos⟩ := hstep d le_rfl
    refine ⟨d, sd, hsd_eq, ?_, ?_, hsd_pos⟩
    · rw [hsd_eq]
      have hsum : s.1.1 + d = (s.1.1 / z₀ + 1) * z₀ := by
        have hdiv := Nat.div_add_mod s.1.1 z₀
        have hmul : (s.1.1 / z₀ + 1) * z₀ = z₀ * (s.1.1 / z₀) + z₀ := by ring
        omega
      rw [hsum]
      exact Nat.mul_mod_left _ _
    · rw [hsd_eq]; omega

private lemma reach_next_counter_or_zero {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (s : AttackState z₀ r t) :
    ∃ (n : ℕ) (s' : AttackState z₀ r t),
      (if s.1.2 < t - 1 then s'.1.2 = s.1.2 + 1 else s' = attackZeroState z₀ r t) ∧
        0 < ((attackTransitionMatrix z₀ r t lam) ^ n) s s' := by
  have hnonneg := (isStochasticMatrix_attackTransitionMatrix hz hrt hlam0.le hlam1.le).nonneg
  obtain ⟨d, sd, hsd_eq, hmod, hne0, hsd_pos⟩ := reach_trigger_of_state hz hrt hlam0 hlam1 s
  have hnt : ¬ (sd.1.1 % z₀ ≠ 0 ∨ sd.1.1 = 0) := by simp [hmod, hne0]
  have hsd_snd : sd.1.2 = s.1.2 := by rw [hsd_eq]
  by_cases hr : sd.1.2 < r
  · have hs_lt : s.1.2 < t - 1 := by omega
    let s' : AttackState z₀ r t :=
      ⟨(sd.1.1 + 1, sd.1.2 + 1), isAttackState_succ_succ_of_lt_r hz sd hr⟩
    have h1 : 0 < attackTransitionMatrix z₀ r t lam sd s' := by
      simp only [attackTransitionMatrix_apply, hnt, hr, ↓reduceIte, s']
      have hne : (sd.1.1 + 1, sd.1.2 + 1) ≠ (0, sd.1.2 + 1) := by simp
      simp [hne, sub_pos.mpr hlam1]
    refine ⟨d + 1, s', ?_, pow_pos_add hnonneg (n := 1) hsd_pos (by simpa using h1)⟩
    simp [hs_lt, s', hsd_snd]
  · by_cases hlt : sd.1.2 < t - 1
    · have hs_lt : s.1.2 < t - 1 := by omega
      let s' : AttackState z₀ r t :=
        ⟨(0, sd.1.2 + 1), isAttackState_zero_succ_of_ge_r sd hr hlt⟩
      have h1 : 0 < attackTransitionMatrix z₀ r t lam sd s' := by
        simp [attackTransitionMatrix_apply, hnt, hr, hlt, s']
      refine ⟨d + 1, s', ?_, pow_pos_add hnonneg (n := 1) hsd_pos (by simpa using h1)⟩
      simp [hs_lt, s', hsd_snd]
    · have hs_not_lt : ¬ s.1.2 < t - 1 := by omega
      have h1 : 0 < attackTransitionMatrix z₀ r t lam sd (attackZeroState z₀ r t) := by
        simp [attackTransitionMatrix_apply, hnt, hr, hlt]
      refine ⟨d + 1, attackZeroState z₀ r t, ?_,
        pow_pos_add hnonneg (n := 1) hsd_pos (by simpa using h1)⟩
      simp [hs_not_lt]

/-- From every state `s : AttackState z₀ r t`, the origin `(0, 0)` is accessible in finitely many
steps with strictly positive probability whenever `1 ≤ z₀`, `r < t`, and `0 < lam < 1`. -/
theorem exists_pow_pos_zero_zero {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (s : AttackState z₀ r t) :
    ∃ n : ℕ, 0 < ((attackTransitionMatrix z₀ r t lam) ^ n) s (attackZeroState z₀ r t) := by
  have hnonneg := (isStochasticMatrix_attackTransitionMatrix hz hrt hlam0.le hlam1.le).nonneg
  suffices hrem : ∀ k : ℕ, ∀ x : AttackState z₀ r t, (t - 1) - x.1.2 = k →
      ∃ n : ℕ, 0 < ((attackTransitionMatrix z₀ r t lam) ^ n) x (attackZeroState z₀ r t) by
    exact hrem ((t - 1) - s.1.2) s rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx_top : x.1.2 = t - 1 := by
      have hx_lt : x.1.2 < t := by rcases x.2 with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
      omega
    obtain ⟨n, y, hy, hpos⟩ := reach_next_counter_or_zero hz hrt hlam0 hlam1 x
    have hnot : ¬ x.1.2 < t - 1 := by omega
    simp only [hnot, ↓reduceIte] at hy
    subst hy
    exact ⟨n, hpos⟩
  | succ k ih =>
    intro x hx
    have hx_lt : x.1.2 < t - 1 := by omega
    obtain ⟨n₁, y, hy, hpos₁⟩ := reach_next_counter_or_zero hz hrt hlam0 hlam1 x
    simp only [hx_lt, ↓reduceIte] at hy
    obtain ⟨n₂, hpos₂⟩ := ih y (by omega)
    exact ⟨n₁ + n₂, pow_pos_add hnonneg hpos₁ hpos₂⟩

/-- **Unichain ergodicity of $\mathcal{T}_s$**: for `1 ≤ z₀`, `r < t`, and `0 < lam < 1`, the
state transition probability matrix `attackTransitionMatrix z₀ r t lam` is unichain. -/
theorem isUnichain_attackTransitionMatrix {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (attackTransitionMatrix z₀ r t lam).IsUnichain :=
  (Matrix.isUnichain_iff_exists_forall_pow_pos
    (isStochasticMatrix_attackTransitionMatrix hz hrt hlam0.le hlam1.le)).mpr
    ⟨attackZeroState z₀ r t, exists_pow_pos_zero_zero hz hrt hlam0 hlam1⟩

/-- The unique stationary probability distribution $\Pi^\star$ of $\mathcal{T}_s$. -/
noncomputable def attackStationaryDist {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) : AttackState z₀ r t → ℝ :=
  (isUnichain_attackTransitionMatrix hz hrt hlam0 hlam1).stationary

/-- Definitional unfolding of `attackStationaryDist`. -/
lemma attackStationaryDist_def {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    attackStationaryDist hz hrt hlam0 hlam1 =
      (isUnichain_attackTransitionMatrix hz hrt hlam0 hlam1).stationary := by
  delta attackStationaryDist; rfl

/-- `attackStationaryDist` is a probability distribution on `AttackState z₀ r t`. -/
theorem isProbDist_attackStationaryDist {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsProbDist (attackStationaryDist hz hrt hlam0 hlam1) :=
  (isUnichain_attackTransitionMatrix hz hrt hlam0 hlam1).isProbDist_stationary

/-- Normalization $\sum_{s \in \mathcal{S}} \Pi^\star(s) = 1$. -/
theorem sum_attackStationaryDist_eq_one {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∑ s : AttackState z₀ r t, attackStationaryDist hz hrt hlam0 hlam1 s = 1 :=
  (isProbDist_attackStationaryDist hz hrt hlam0 hlam1).sum_eq_one

/-- `attackStationaryDist` satisfies $\Pi^\star \mathcal{T}_s = \Pi^\star$. -/
theorem isStationaryMeasure_attackStationaryDist {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsStationaryMeasure (attackTransitionMatrix z₀ r t lam)
      (attackStationaryDist hz hrt hlam0 hlam1) :=
  (isUnichain_attackTransitionMatrix hz hrt hlam0 hlam1).isStationaryMeasure_stationary

/-- Column-vector stationary equation $\mathcal{T}_s^\top \Pi^\star = \Pi^\star$. -/
theorem attackTransitionMatrix_transpose_mulVec_stationary {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (attackTransitionMatrix z₀ r t lam)ᵀ *ᵥ attackStationaryDist hz hrt hlam0 hlam1 =
      attackStationaryDist hz hrt hlam0 hlam1 := by
  rw [Matrix.mulVec_transpose]
  exact isStationaryMeasure_attackStationaryDist hz hrt hlam0 hlam1

/-- Uniqueness of the stationary probability distribution $\Pi^\star$ of $\mathcal{T}_s$. -/
theorem eq_attackStationaryDist {z₀ r t : ℕ} (hz : 1 ≤ z₀) (hrt : r < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {π : AttackState z₀ r t → ℝ}
    (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure (attackTransitionMatrix z₀ r t lam) π) :
    π = attackStationaryDist hz hrt hlam0 hlam1 :=
  (isUnichain_attackTransitionMatrix hz hrt hlam0 hlam1).eq_stationary hπ_prob hπ_stat

section TraceCost

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Stationary expected estimation error covariance trace $J(\tilde{\theta}_{\mathrm{on}}) =
\sum_{s \in \mathcal{S}} \Pi^\star(s) \mathrm{Tr}(h^{\tau(s)}(\overline{P}))$ under the periodic
fake-ACK attack. -/
noncomputable def attackedExpectedTraceCost (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (hz : 1 ≤ z₀) (hrt : r < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ℝ :=
  ∑ s : AttackState z₀ r t,
    attackStationaryDist hz hrt hlam0 hlam1 s * ((lyapunovOp A Q)^[s.1.1] Pbar).trace

/-- Definitional unfolding of `attackedExpectedTraceCost`. -/
lemma attackedExpectedTraceCost_def (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (hz : 1 ≤ z₀) (hrt : r < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    attackedExpectedTraceCost A Q Pbar z₀ r t lam hz hrt hlam0 hlam1 =
      ∑ s : AttackState z₀ r t,
        attackStationaryDist hz hrt hlam0 hlam1 s * ((lyapunovOp A Q)^[s.1.1] Pbar).trace := by
  delta attackedExpectedTraceCost; rfl

/-- Expected estimation error covariance trace at step `k` starting from state `s₀` in the
attacked Markov chain. -/
noncomputable def attackedStepExpectedTrace (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (s₀ : AttackState z₀ r t) (k : ℕ) : ℝ :=
  ∑ s : AttackState z₀ r t,
    ((attackTransitionMatrix z₀ r t lam) ^ k) s₀ s * ((lyapunovOp A Q)^[s.1.1] Pbar).trace

/-- Definitional unfolding of `attackedStepExpectedTrace`. -/
lemma attackedStepExpectedTrace_def (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (s₀ : AttackState z₀ r t) (k : ℕ) :
    attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ k =
      ∑ s : AttackState z₀ r t,
        ((attackTransitionMatrix z₀ r t lam) ^ k) s₀ s * ((lyapunovOp A Q)^[s.1.1] Pbar).trace := by
  delta attackedStepExpectedTrace; rfl

/-- **Cesàro convergence of the attacked chain trace average**: from every initial state `s₀`, the
Cesàro average of `attackedStepExpectedTrace` converges to `attackedExpectedTraceCost`. -/
theorem tendsto_cesaro_attackedExpectedTrace (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (hz : 1 ≤ z₀) (hrt : r < t) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (s₀ : AttackState z₀ r t) :
    Tendsto (fun N : ℕ ↦
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ k)
      atTop (𝓝 (attackedExpectedTraceCost A Q Pbar z₀ r t lam hz hrt hlam0 hlam1)) := by
  have hU := isUnichain_attackTransitionMatrix hz hrt hlam0 hlam1
  have hid (N : ℕ) :
      ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ k) =
        ∑ s : AttackState z₀ r t,
          ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            ((attackTransitionMatrix z₀ r t lam) ^ k) s₀ s) *
              ((lyapunovOp A Q)^[s.1.1] Pbar).trace := by
    simp only [attackedStepExpectedTrace_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.sum_mul, mul_assoc]
  simp_rw [hid, attackedExpectedTraceCost_def]
  exact tendsto_finsetSum Finset.univ fun s _ ↦
    (hU.tendsto_cesaro_pow s₀ s).mul (tendsto_const_nhds)

/-- **1-indexed Cesàro convergence of the attacked chain trace average**: matching the
1-indexed time average $\frac{1}{T} \sum_{k=1}^{T} \mathrm{Tr}(\mathbb{E}[P_k])$, the shifted
Cesàro average also converges to `attackedExpectedTraceCost`. -/
theorem tendsto_cesaro_attackedExpectedTrace_succ (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (hz : 1 ≤ z₀) (hrt : r < t) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (s₀ : AttackState z₀ r t) :
    Tendsto (fun N : ℕ ↦
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ (k + 1))
      atTop (𝓝 (attackedExpectedTraceCost A Q Pbar z₀ r t lam hz hrt hlam0 hlam1)) := by
  have hStoch := isStochasticMatrix_attackTransitionMatrix hz hrt hlam0.le hlam1.le
  let f : ℕ → ℝ := attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀
  let B : ℝ := ∑ s : AttackState z₀ r t, |((lyapunovOp A Q)^[s.1.1] Pbar).trace|
  have hf_bound : ∀ k : ℕ, |f k| ≤ B := by
    intro k
    calc |f k|
      _ ≤ ∑ s : AttackState z₀ r t,
            |((attackTransitionMatrix z₀ r t lam) ^ k) s₀ s *
              ((lyapunovOp A Q)^[s.1.1] Pbar).trace| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : AttackState z₀ r t,
            ((attackTransitionMatrix z₀ r t lam) ^ k) s₀ s *
              |((lyapunovOp A Q)^[s.1.1] Pbar).trace| := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_entry_nonneg hStoch.nonneg k s₀ s)]
      _ ≤ ∑ s : AttackState z₀ r t, 1 * |((lyapunovOp A Q)^[s.1.1] Pbar).trace| := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hpow_stoch : IsStochasticMatrix ((attackTransitionMatrix z₀ r t lam) ^ k) :=
            (isStochasticMatrix_iff_mem_rowStochastic _).mpr
              (pow_mem ((isStochasticMatrix_iff_mem_rowStochastic _).mp hStoch) k)
          rw [← hpow_stoch.row_sum s₀]
          exact Finset.single_le_sum (fun w _ ↦ hpow_stoch.nonneg s₀ w) (Finset.mem_univ s)
      _ = B := by simp [B]
  have hlim0 : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, f k)
      atTop (𝓝 (attackedExpectedTraceCost A Q Pbar z₀ r t lam hz hrt hlam0 hlam1)) :=
    tendsto_cesaro_attackedExpectedTrace A Q Pbar z₀ r t lam hz hrt hlam0 hlam1 s₀
  have hshift : Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, f (k + 1) -
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, f k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * B))
    by_cases hN : N = 0
    · simp [hN]
    · have hsum : ∑ k ∈ Finset.range N, f (k + 1) - ∑ k ∈ Finset.range N, f k = f N - f 0 := by
        have h1 := Finset.sum_range_succ f N
        have h2 := Finset.sum_range_succ' f N
        linarith
      rw [← mul_sub, hsum, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity), one_div, ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have htri : |f N - f 0| ≤ |f N| + |f 0| := abs_sub _ _
      linarith [hf_bound N, hf_bound 0]
  change Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, f (k + 1))
    atTop (𝓝 (attackedExpectedTraceCost A Q Pbar z₀ r t lam hz hrt hlam0 hlam1))
  simpa using hshift.add hlim0

/-- **Cesàro convergence from an arbitrary initial state distribution**: for any probability
distribution `ν` on `AttackState z₀ r t`, the Cesàro average of expected covariance traces
converges to `attackedExpectedTraceCost`. -/
theorem tendsto_cesaro_attackedExpectedTrace_of_isProbDist (A Q Pbar : Matrix nx nx ℝ)
    (z₀ r t : ℕ) (lam : ℝ) (hz : 1 ≤ z₀) (hrt : r < t) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {ν : AttackState z₀ r t → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun N : ℕ ↦
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          ∑ s₀ : AttackState z₀ r t, ν s₀ * attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ k)
      atTop (𝓝 (attackedExpectedTraceCost A Q Pbar z₀ r t lam hz hrt hlam0 hlam1)) := by
  have hid (N : ℕ) :
      ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
          ∑ s₀ : AttackState z₀ r t, ν s₀ * attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ k) =
        ∑ s₀ : AttackState z₀ r t, ν s₀ *
          ((1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
            attackedStepExpectedTrace A Q Pbar z₀ r t lam s₀ k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hid]
  have hlim := tendsto_finsetSum Finset.univ fun s₀ _ ↦
    (tendsto_const_nhds (x := ν s₀)).mul
      (tendsto_cesaro_attackedExpectedTrace A Q Pbar z₀ r t lam hz hrt hlam0 hlam1 s₀)
  simpa [← Finset.sum_mul, hν.sum_eq_one] using hlim

end TraceCost

end ErgodicPerformance

end Papers.arxiv_1506_07955
