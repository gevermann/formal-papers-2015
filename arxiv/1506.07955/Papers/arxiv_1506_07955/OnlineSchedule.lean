module

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_1506_07955.SystemModel

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online ACK-Based Sensor Power Schedule and Optimal Offline Comparison

Finite-state holding-time Markov chain for the event-triggered ACK-based online sensor power
schedule $\theta_{\mathrm{on}}$, its unichain ergodic structure and exact closed-form stationary
distribution, the closed-form asymptotic estimation error covariance trace cost
$J(\theta_{\mathrm{on}})$ (Theorem 3.3 / Han et al. 2014 Theorem 4.5) and fixed-window
specialization ($\mu = 1$, Remark 4.2), expected energy cost $\Phi(\theta_{\mathrm{on}})$, and
strict estimation performance dominance $J(\theta_{\mathrm{on}}) < J(\theta_{\mathrm{off}}^\star)$
over the optimal offline schedule under an equal average energy budget (Theorem 3.4 / Han et al.
2014 Theorem 5.3).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07955.onlineTransitionMatrix`,
  `Papers.arxiv_1506_07955.isStochasticMatrix_onlineTransitionMatrix`,
  `Papers.arxiv_1506_07955.isUnichain_onlineTransitionMatrix`: transition matrix on
  `Fin (z₀ + 2)`, row-stochasticity, and unichain property.
- `Papers.arxiv_1506_07955.onlineStationaryDist`,
  `Papers.arxiv_1506_07955.isProbDist_onlineStationaryDist`,
  `Papers.arxiv_1506_07955.isStationaryMeasure_onlineTransitionMatrix`,
  `Papers.arxiv_1506_07955.isUnichain_onlineTransitionMatrix_stationary`: closed-form invariant
  probability distribution and identification with `Matrix.IsUnichain.stationary`.
- `Papers.arxiv_1506_07955.onlineExpectedTraceCost`,
  `Papers.arxiv_1506_07955.onlineExpectedTraceCost_eq`,
  `Papers.arxiv_1506_07955.tendsto_onlineCesaroTraceAvg`,
  `Papers.arxiv_1506_07955.fixedOnlineExpectedTraceCost`,
  `Papers.arxiv_1506_07955.fixedOnlineExpectedTraceCost_eq`: closed-form expected trace cost,
  Cesàro ergodic convergence, and $\mu = 1$ fixed-window specialization.
- `Papers.arxiv_1506_07955.onlineStepEnergy`,
  `Papers.arxiv_1506_07955.onlineExpectedEnergyCost`,
  `Papers.arxiv_1506_07955.onlineExpectedEnergyCost_eq`: expected energy consumption of the
  online schedule.
- `Papers.arxiv_1506_07955.offlineClosedFormCost`,
  `Papers.arxiv_1506_07955.onlineExpectedTraceCost_lt_offlineClosedFormCost`: closed-form
  optimal offline cost and strict dominance $J(\theta_{\mathrm{on}}) <
  J(\theta_{\mathrm{off}}^\star)$ under equal energy budget $\Phi(\theta_{\mathrm{on}}) = \Psi$.

## Source correspondence

- `fake_ACK_attack.tex` (`arXiv:1506.07955v1`), Section III: Proposition 3.2 (optimal offline
  closed-form cost), Section III-B (online ACK-based schedule mechanism), Theorem 3.3 (Han et al.
  2014 Theorem 4.5), Section IV-B Remark 4.2 ($\mu = 1$ fixed-window specialization), and
  Theorem 3.4 (Han et al. 2014 Theorem 5.3).

## Formalization Notes

- In Theorem 3.3 of `fake_ACK_attack.tex` (Section III-B, quoting Theorem 4.5 of Han et al. 2014),
  the display for $J(\theta_{\mathrm{on}})$ writes $\mu(1 - \lambda)^{z_0 + 2}$ in the denominator
  and $\mu(1 - \lambda)^{z_0 + 1} h^{z_0 + 1}(\overline{P})$ in the numerator, whereas the
  event-detector activates memory length $z_0 + 1$ with complementary probability $1 - \mu$.
  Replacing those two occurrences of $\mu$ by $1 - \mu$ yields the exact stationary expectation
  proved in `onlineExpectedTraceCost_eq` (and specializes to the fixed-window formula at
  $\mu = 1$).
- Theorem 3.4 (`onlineExpectedTraceCost_lt_offlineClosedFormCost` and
  `onlineExpectedTraceCost_lt_offlineClosedFormCost_of_observable_controllable`) inherits the
  nonsingularity hypothesis `IsUnit A` from Lemma 2.1, since strict inequality fails with equality
  at singular $A = 0, C = Q = R = 1, \overline{P} = 1/2$.
-/

public section

namespace Papers.arxiv_1506_07955

open Filter Matrix ProbabilityTheory Topology

section OnlineMarkovChain

/-- Transition probability matrix on `Fin (z₀ + 2)` of the holding time under the online
ACK-based power schedule with base window `z₀`, low-power arrival probability `lam`, and
window-`z₀` activation probability `μ`. -/
def onlineTransitionMatrix (z₀ : ℕ) (lam μ : ℝ) :
    Matrix (Fin (z₀ + 2)) (Fin (z₀ + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < z₀ then
      if j.val = 0 then lam else if j.val = i.val + 1 then 1 - lam else 0
    else if i.val = z₀ then
      if j.val = 0 then μ + (1 - μ) * lam
      else if j.val = z₀ + 1 then (1 - μ) * (1 - lam)
      else 0
    else
      if j.val = 0 then 1 else 0

/-- Definitional unfolding of `onlineTransitionMatrix`. -/
lemma onlineTransitionMatrix_def (z₀ : ℕ) (lam μ : ℝ) :
    onlineTransitionMatrix z₀ lam μ =
      Matrix.of fun i j ↦
        if i.val < z₀ then
          if j.val = 0 then lam else if j.val = i.val + 1 then 1 - lam else 0
        else if i.val = z₀ then
          if j.val = 0 then μ + (1 - μ) * lam
          else if j.val = z₀ + 1 then (1 - μ) * (1 - lam)
          else 0
        else
          if j.val = 0 then 1 else 0 := by
  delta onlineTransitionMatrix; rfl

/-- Entrywise evaluation of `onlineTransitionMatrix`. -/
@[simp, grind =]
lemma onlineTransitionMatrix_apply (z₀ : ℕ) (lam μ : ℝ) (i j : Fin (z₀ + 2)) :
    onlineTransitionMatrix z₀ lam μ i j =
      if i.val < z₀ then
        if j.val = 0 then lam else if j.val = i.val + 1 then 1 - lam else 0
      else if i.val = z₀ then
        if j.val = 0 then μ + (1 - μ) * lam
        else if j.val = z₀ + 1 then (1 - μ) * (1 - lam)
        else 0
      else
        if j.val = 0 then 1 else 0 := by
  delta onlineTransitionMatrix; rfl

private lemma onlineTransitionMatrix_of_lt {z₀ : ℕ} {i : Fin (z₀ + 2)} (hi : i.val < z₀)
    (lam μ : ℝ) (j : Fin (z₀ + 2)) :
    onlineTransitionMatrix z₀ lam μ i j =
      if j.val = 0 then lam else if j.val = i.val + 1 then 1 - lam else 0 := by
  rw [onlineTransitionMatrix_apply, ite_eq_left hi]

private lemma onlineTransitionMatrix_of_eq {z₀ : ℕ} {i : Fin (z₀ + 2)} (hi : i.val = z₀)
    (lam μ : ℝ) (j : Fin (z₀ + 2)) :
    onlineTransitionMatrix z₀ lam μ i j =
      if j.val = 0 then μ + (1 - μ) * lam
      else if j.val = z₀ + 1 then (1 - μ) * (1 - lam)
      else 0 := by
  rw [onlineTransitionMatrix_apply, hi, ite_eq_right (lt_irrefl z₀), ite_eq_left rfl]

private lemma onlineTransitionMatrix_of_gt {z₀ : ℕ} {i : Fin (z₀ + 2)} (hi : z₀ < i.val)
    (lam μ : ℝ) (j : Fin (z₀ + 2)) :
    onlineTransitionMatrix z₀ lam μ i j = if j.val = 0 then 1 else 0 := by
  rw [onlineTransitionMatrix_apply, ite_eq_right (not_lt.mpr hi.le), ite_eq_right (ne_of_gt hi)]

private lemma sum_fin_two_terms {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℝ)
    (hf : ∀ j : Fin n, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin n, f j = f a + f b := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
    Finset.sum_eq_zero, add_zero]
  intro x hx
  simp only [Finset.mem_erase] at hx
  exact hf x hx.2.1 hx.1

/-- `onlineTransitionMatrix z₀ lam μ` is row-stochastic whenever `0 ≤ lam ≤ 1` and `0 ≤ μ ≤ 1`. -/
theorem isStochasticMatrix_onlineTransitionMatrix (z₀ : ℕ) {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    IsStochasticMatrix (onlineTransitionMatrix z₀ lam μ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [onlineTransitionMatrix_apply]
    split_ifs <;> nlinarith
  · by_cases hi1 : i.val < z₀
    · let a : Fin (z₀ + 2) := ⟨0, by omega⟩
      let b : Fin (z₀ + 2) := ⟨i.val + 1, by omega⟩
      have hab : a ≠ b := by
        intro h; have := congr_arg Fin.val h; dsimp [a, b] at this; omega
      rw [sum_fin_two_terms hab, onlineTransitionMatrix_of_lt hi1, onlineTransitionMatrix_of_lt hi1]
      · have ha : a.val = 0 := rfl
        have hb0 : b.val ≠ 0 := by dsimp [b]; omega
        have hb1 : b.val = i.val + 1 := rfl
        rw [ite_eq_left ha, ite_eq_right hb0, ite_eq_left hb1]
        ring
      · intro j hja hjb
        rw [onlineTransitionMatrix_of_lt hi1, ite_eq_right (fun h ↦ hja (Fin.ext h)),
          ite_eq_right (fun h ↦ hjb (Fin.ext h))]
    · by_cases hi2 : i.val = z₀
      · let a : Fin (z₀ + 2) := ⟨0, by omega⟩
        let b : Fin (z₀ + 2) := ⟨z₀ + 1, by omega⟩
        have hab : a ≠ b := by
          intro h; have := congr_arg Fin.val h; dsimp [a, b] at this; omega
        rw [sum_fin_two_terms hab, onlineTransitionMatrix_of_eq hi2,
          onlineTransitionMatrix_of_eq hi2]
        · have ha : a.val = 0 := rfl
          have hb0 : b.val ≠ 0 := by dsimp [b]; omega
          have hb1 : b.val = z₀ + 1 := rfl
          rw [ite_eq_left ha, ite_eq_right hb0, ite_eq_left hb1]
          ring
        · intro j hja hjb
          rw [onlineTransitionMatrix_of_eq hi2, ite_eq_right (fun h ↦ hja (Fin.ext h)),
            ite_eq_right (fun h ↦ hjb (Fin.ext h))]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (z₀ + 2))]
        · rw [onlineTransitionMatrix_of_gt (by omega)]
          rfl
        · intro j _ hj0
          rw [onlineTransitionMatrix_of_gt (by omega), ite_eq_right (fun h ↦ hj0 (Fin.ext h))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `onlineTransitionMatrix z₀ lam μ` is unichain because state `0` is accessible from every
state. -/
theorem isUnichain_onlineTransitionMatrix {z₀ : ℕ} (_hz : 1 ≤ z₀) {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (onlineTransitionMatrix z₀ lam μ).IsUnichain := by
  have hStoch := isStochasticMatrix_onlineTransitionMatrix z₀ hlam0.le hlam1.le hμ0.le hμ1
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ?_⟩
  have hreach : ∀ d : ℕ, ∀ y : Fin (z₀ + 2), z₀ + 1 - y.val ≤ d →
      ∃ n : ℕ, 0 < ((onlineTransitionMatrix z₀ lam μ) ^ n) y 0 := by
    intro d
    induction d with
    | zero =>
      intro y hy
      refine ⟨1, ?_⟩
      rw [pow_one, onlineTransitionMatrix_of_gt (by omega)]
      simp
    | succ d ih =>
      intro y hy
      by_cases hy1 : y.val < z₀
      · let y' : Fin (z₀ + 2) := ⟨y.val + 1, by omega⟩
        obtain ⟨m, hm⟩ := ih y' (by dsimp [y']; omega)
        refine ⟨m + 1, ?_⟩
        rw [pow_succ', Matrix.mul_apply]
        have hnonneg : ∀ z ∈ (Finset.univ : Finset (Fin (z₀ + 2))),
            0 ≤ onlineTransitionMatrix z₀ lam μ y z *
              ((onlineTransitionMatrix z₀ lam μ) ^ m) z 0 := fun z _ ↦
          mul_nonneg (hStoch.nonneg y z) ((hStoch.pow m).nonneg z 0)
        have hle := Finset.single_le_sum hnonneg (Finset.mem_univ y')
        have hstep : 0 < onlineTransitionMatrix z₀ lam μ y y' := by
          have hy'0 : y'.val ≠ 0 := by dsimp [y']; omega
          rw [onlineTransitionMatrix_of_lt hy1, ite_eq_right hy'0, ite_eq_left rfl]
          linarith
        exact lt_of_lt_of_le (mul_pos hstep hm) hle
      · refine ⟨1, ?_⟩
        rw [pow_one]
        by_cases hy2 : y.val = z₀
        · rw [onlineTransitionMatrix_of_eq hy2, ite_eq_left (Fin.val_zero _)]
          nlinarith
        · rw [onlineTransitionMatrix_of_gt (by omega)]
          simp
  exact hreach (z₀ + 1 - x.val) x le_rfl

/-- Closed-form stationary probability distribution of `onlineTransitionMatrix z₀ lam μ`. -/
noncomputable def onlineStationaryDist (z₀ : ℕ) (lam μ : ℝ) (i : Fin (z₀ + 2)) : ℝ :=
  (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
    (if i.val ≤ z₀ then (1 - lam) ^ i.val else (1 - μ) * (1 - lam) ^ (z₀ + 1))

/-- Definitional unfolding of `onlineStationaryDist`. -/
lemma onlineStationaryDist_def (z₀ : ℕ) (lam μ : ℝ) :
    onlineStationaryDist z₀ lam μ = fun i : Fin (z₀ + 2) ↦
      (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
        (if i.val ≤ z₀ then (1 - lam) ^ i.val else (1 - μ) * (1 - lam) ^ (z₀ + 1)) := by
  delta onlineStationaryDist; rfl

/-- Entrywise evaluation of `onlineStationaryDist`. -/
@[simp, grind =]
lemma onlineStationaryDist_apply (z₀ : ℕ) (lam μ : ℝ) (i : Fin (z₀ + 2)) :
    onlineStationaryDist z₀ lam μ i =
      (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
        (if i.val ≤ z₀ then (1 - lam) ^ i.val else (1 - μ) * (1 - lam) ^ (z₀ + 1)) := by
  delta onlineStationaryDist; rfl

private lemma geom_sum_mul_one_sub (z₀ : ℕ) (lam : ℝ) :
    lam * ∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i = 1 - (1 - lam) ^ (z₀ + 1) := by
  induction z₀ with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma onlineNormConst_eq_lam_sum (z₀ : ℕ) (lam μ : ℝ) :
    1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2) =
      lam * (∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i + (1 - μ) * (1 - lam) ^ (z₀ + 1)) := by
  rw [mul_add, geom_sum_mul_one_sub]; ring

private lemma onlineNormConst_pos (z₀ : ℕ) {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ1 : μ ≤ 1) :
    0 < 1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2) := by
  rw [onlineNormConst_eq_lam_sum]
  refine mul_pos hlam0 ?_
  have hsum_pos : 0 < ∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos (sub_pos.mpr hlam1) i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have htail : 0 ≤ (1 - μ) * (1 - lam) ^ (z₀ + 1) :=
    mul_nonneg (sub_nonneg.mpr hμ1) (pow_nonneg (sub_nonneg.mpr hlam1.le) _)
  linarith

private lemma sum_onlineStationaryDist_unnorm (z₀ : ℕ) (lam μ : ℝ) :
    (∑ i : Fin (z₀ + 2),
      if i.val ≤ z₀ then (1 - lam) ^ i.val else (1 - μ) * (1 - lam) ^ (z₀ + 1)) =
      ∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i + (1 - μ) * (1 - lam) ^ (z₀ + 1) := by
  rw [Fin.sum_univ_castSucc, ite_eq_right (by simp)]
  simp only [Fin.val_castSucc, Fin.is_le, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 - lam) ^ i)]

/-- `onlineStationaryDist z₀ lam μ` is a probability distribution. -/
theorem isProbDist_onlineStationaryDist (z₀ : ℕ) {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ1 : μ ≤ 1) :
    IsProbDist (onlineStationaryDist z₀ lam μ) := by
  have hD := onlineNormConst_pos z₀ hlam0 hlam1 hμ1
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [onlineStationaryDist_apply]
    refine mul_nonneg (div_nonneg hlam0.le hD.le) ?_
    split_ifs
    · exact pow_nonneg (sub_nonneg.mpr hlam1.le) _
    · exact mul_nonneg (sub_nonneg.mpr hμ1) (pow_nonneg (sub_nonneg.mpr hlam1.le) _)
  · simp_rw [onlineStationaryDist_apply, ← Finset.mul_sum, sum_onlineStationaryDist_unnorm]
    rw [div_mul_eq_mul_div, ← onlineNormConst_eq_lam_sum, div_self hD.ne']

/-- `onlineStationaryDist z₀ lam μ` is a stationary distribution of
`onlineTransitionMatrix z₀ lam μ`. -/
theorem isStationaryMeasure_onlineTransitionMatrix (z₀ : ℕ) (lam μ : ℝ) :
    IsStationaryMeasure (onlineTransitionMatrix z₀ lam μ) (onlineStationaryDist z₀ lam μ) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, onlineStationaryDist_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  by_cases hj0 : j.val = 0
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      onlineTransitionMatrix_of_eq (by rw [Fin.val_castSucc, Fin.val_last]),
      onlineTransitionMatrix_of_gt (by rw [Fin.val_last]; omega)]
    have hlast1 : ¬ (Fin.last (z₀ + 1)).val ≤ z₀ := by rw [Fin.val_last]; omega
    have hmid1 : ((Fin.last z₀).castSucc : Fin (z₀ + 2)).val ≤ z₀ := by
      rw [Fin.val_castSucc, Fin.val_last]
    have hlt (x : Fin z₀) : x.castSucc.castSucc.val < z₀ := by
      rw [Fin.val_castSucc, Fin.val_castSucc]; exact x.isLt
    have hrow (x : Fin z₀) :
        onlineTransitionMatrix z₀ lam μ x.castSucc.castSucc j = lam := by
      rw [onlineTransitionMatrix_of_lt (hlt x), ite_eq_left hj0]
    have hle_z (x : Fin z₀) :
        (if x.castSucc.castSucc.val ≤ z₀ then (1 - lam) ^ x.castSucc.castSucc.val
          else (1 - μ) * (1 - lam) ^ (z₀ + 1)) = (1 - lam) ^ x.val := by
      rw [ite_eq_left (le_of_lt (hlt x)), Fin.val_castSucc, Fin.val_castSucc]
    simp_rw [hrow, hle_z]
    rw [ite_eq_right hlast1, ite_eq_left hmid1, ite_eq_left hj0,
      ite_eq_left (show j.val ≤ z₀ by omega), hj0, pow_zero, ite_eq_left rfl, mul_one]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ (1 - lam) ^ x * lam)]
    have hmul : (∑ x ∈ Finset.range z₀, (1 - lam) ^ x * lam) +
        (1 - lam) ^ z₀ * (μ + (1 - μ) * lam) + (1 - μ) * (1 - lam) ^ (z₀ + 1) =
        lam * ∑ x ∈ Finset.range (z₀ + 1), (1 - lam) ^ x + (1 - lam) ^ (z₀ + 1) := by
      rw [Finset.sum_range_succ, mul_add, ← Finset.sum_mul]; ring
    rw [hmul, geom_sum_mul_one_sub]; ring
  · by_cases hj_le : j.val ≤ z₀
    · let prev : Fin (z₀ + 2) := ⟨j.val - 1, by omega⟩
      rw [Finset.sum_eq_single prev]
      · have hprev_lt : prev.val < z₀ := by dsimp [prev]; omega
        have hj_eq : j.val = prev.val + 1 := by dsimp [prev]; omega
        rw [onlineTransitionMatrix_of_lt hprev_lt, ite_eq_left (le_of_lt hprev_lt),
          ite_eq_right hj0, ite_eq_left hj_eq, ite_eq_left hj_le, ← pow_succ, ← hj_eq]
      · intro i _ hiprev
        have hiv : i.val ≠ j.val - 1 := fun h ↦ hiprev (Fin.ext h)
        by_cases hi1 : i.val < z₀
        · have hj_ne_i : j.val ≠ i.val + 1 := by omega
          rw [onlineTransitionMatrix_of_lt hi1, ite_eq_right hj0, ite_eq_right hj_ne_i, mul_zero]
        · by_cases hi2 : i.val = z₀
          · have hj_ne_z : j.val ≠ z₀ + 1 := by omega
            rw [onlineTransitionMatrix_of_eq hi2, ite_eq_right hj0, ite_eq_right hj_ne_z, mul_zero]
          · rw [onlineTransitionMatrix_of_gt (by omega), ite_eq_right hj0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hj_last : j.val = z₀ + 1 := by omega
      let prev : Fin (z₀ + 2) := ⟨z₀, by omega⟩
      rw [Finset.sum_eq_single prev]
      · rw [onlineTransitionMatrix_of_eq (by dsimp [prev]), ite_eq_left le_rfl,
          ite_eq_right hj0, ite_eq_left hj_last, ite_eq_right hj_le]
        dsimp only [prev]; ring
      · intro i _ hiprev
        have hiv : i.val ≠ z₀ := fun h ↦ hiprev (Fin.ext h)
        by_cases hi1 : i.val < z₀
        · have hj_ne_i : j.val ≠ i.val + 1 := by omega
          rw [onlineTransitionMatrix_of_lt hi1, ite_eq_right hj0, ite_eq_right hj_ne_i, mul_zero]
        · rw [onlineTransitionMatrix_of_gt (by omega), ite_eq_right hj0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `Matrix.IsUnichain.stationary` of `onlineTransitionMatrix z₀ lam μ` coincides with
`onlineStationaryDist z₀ lam μ`. -/
theorem isUnichain_onlineTransitionMatrix_stationary {z₀ : ℕ} (hz : 1 ≤ z₀) {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (isUnichain_onlineTransitionMatrix hz hlam0 hlam1 hμ0 hμ1).stationary =
      onlineStationaryDist z₀ lam μ :=
  ((isUnichain_onlineTransitionMatrix hz hlam0 hlam1 hμ0 hμ1).eq_stationary
    (isProbDist_onlineStationaryDist z₀ hlam0 hlam1 hμ1)
    (isStationaryMeasure_onlineTransitionMatrix z₀ lam μ)).symm

end OnlineMarkovChain

section OnlineTraceAndEnergy

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Stationary expected estimation error covariance trace cost $J(\theta_{\mathrm{on}})$ of the
online ACK-based power schedule. -/
noncomputable def onlineExpectedTraceCost (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ)
    (lam μ : ℝ) : ℝ :=
  ∑ i : Fin (z₀ + 2),
    onlineStationaryDist z₀ lam μ i * ((lyapunovOp A Q)^[i.val] Pbar).trace

/-- Definitional unfolding of `onlineExpectedTraceCost`. -/
lemma onlineExpectedTraceCost_def (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ) (lam μ : ℝ) :
    onlineExpectedTraceCost A Q Pbar z₀ lam μ =
      ∑ i : Fin (z₀ + 2),
        onlineStationaryDist z₀ lam μ i * ((lyapunovOp A Q)^[i.val] Pbar).trace := by
  delta onlineExpectedTraceCost; rfl

/-- **Theorem 3.3 (Han et al. 2014 Theorem 4.5)**: closed-form expected estimation error
covariance trace cost of the online ACK-based power schedule. -/
theorem onlineExpectedTraceCost_eq (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ) (lam μ : ℝ) :
    onlineExpectedTraceCost A Q Pbar z₀ lam μ =
      (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
        ((∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i • ((lyapunovOp A Q)^[i] Pbar) +
          ((1 - μ) * (1 - lam) ^ (z₀ + 1)) • ((lyapunovOp A Q)^[z₀ + 1] Pbar)).trace) := by
  rw [onlineExpectedTraceCost_def, Matrix.trace_add, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul, onlineStationaryDist_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_castSucc, ite_eq_right (by simp), Fin.val_last]
  simp only [Fin.val_castSucc, Fin.is_le, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace)]
  ring

/-- Cesàro convergence of the expected estimation error covariance trace starting from state `0`
to `onlineExpectedTraceCost A Q Pbar z₀ lam μ`. -/
theorem tendsto_onlineCesaroTraceAvg (A Q Pbar : Matrix nx nx ℝ) {z₀ : ℕ} (hz : 1 ≤ z₀)
    {lam μ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∑ j : Fin (z₀ + 2),
      ((onlineTransitionMatrix z₀ lam μ) ^ k) 0 j * ((lyapunovOp A Q)^[j.val] Pbar).trace)
      atTop (𝓝 (onlineExpectedTraceCost A Q Pbar z₀ lam μ)) := by
  let hU := isUnichain_onlineTransitionMatrix hz hlam0 hlam1 hμ0 hμ1
  have hstat := isUnichain_onlineTransitionMatrix_stationary hz hlam0 hlam1 hμ0 hμ1
  have hlim := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
    (hU.tendsto_cesaro_pow 0 j).mul_const (((lyapunovOp A Q)^[j.val] Pbar).trace)
  simp_rw [hstat] at hlim
  rw [onlineExpectedTraceCost_def]
  refine hlim.congr' (Filter.Eventually.of_forall fun T ↦ ?_)
  dsimp only
  calc ∑ j : Fin (z₀ + 2),
        ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ((onlineTransitionMatrix z₀ lam μ) ^ k) 0 j) *
          ((lyapunovOp A Q)^[j.val] Pbar).trace
    _ = ∑ j : Fin (z₀ + 2), (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          ((onlineTransitionMatrix z₀ lam μ) ^ k) 0 j * ((lyapunovOp A Q)^[j.val] Pbar).trace := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∑ j : Fin (z₀ + 2),
          ((onlineTransitionMatrix z₀ lam μ) ^ k) 0 j * ((lyapunovOp A Q)^[j.val] Pbar).trace := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- Fixed-window ($\mu = 1$) online expected estimation error covariance trace cost. -/
noncomputable def fixedOnlineExpectedTraceCost (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ)
    (lam : ℝ) : ℝ :=
  onlineExpectedTraceCost A Q Pbar z₀ lam 1

/-- Definitional unfolding of `fixedOnlineExpectedTraceCost`. -/
lemma fixedOnlineExpectedTraceCost_def (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ) (lam : ℝ) :
    fixedOnlineExpectedTraceCost A Q Pbar z₀ lam =
      onlineExpectedTraceCost A Q Pbar z₀ lam 1 := by
  delta fixedOnlineExpectedTraceCost; rfl

/-- **Remark 4.2**: fixed-window specialization ($\mu = 1$) of the online expected estimation
error covariance trace cost. -/
theorem fixedOnlineExpectedTraceCost_eq (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ) (lam : ℝ) :
    fixedOnlineExpectedTraceCost A Q Pbar z₀ lam =
      (lam / (1 - (1 - lam) ^ (z₀ + 1))) *
        ∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace := by
  rw [fixedOnlineExpectedTraceCost_def, onlineExpectedTraceCost_eq, Matrix.trace_add,
    Matrix.trace_sum]
  simp only [sub_self, zero_mul, zero_smul, Matrix.trace_zero, add_zero, sub_zero,
    Matrix.trace_smul, smul_eq_mul, one_mul]

/-- Expected single-step transmission energy conditioned on holding-time state
`i : Fin (z₀ + 2)`. -/
def onlineStepEnergy (Δ δ μ : ℝ) (z₀ : ℕ) (i : Fin (z₀ + 2)) : ℝ :=
  if i.val < z₀ then δ else if i.val = z₀ then μ * Δ + (1 - μ) * δ else Δ

/-- Entrywise evaluation of `onlineStepEnergy`. -/
@[simp, grind =]
lemma onlineStepEnergy_apply (Δ δ μ : ℝ) (z₀ : ℕ) (i : Fin (z₀ + 2)) :
    onlineStepEnergy Δ δ μ z₀ i =
      if i.val < z₀ then δ else if i.val = z₀ then μ * Δ + (1 - μ) * δ else Δ := by
  delta onlineStepEnergy; rfl

/-- Stationary average energy consumption $\Phi(\theta_{\mathrm{on}})$ of the online ACK-based
power schedule. -/
noncomputable def onlineExpectedEnergyCost (Δ δ : ℝ) (z₀ : ℕ) (lam μ : ℝ) : ℝ :=
  ∑ i : Fin (z₀ + 2), onlineStationaryDist z₀ lam μ i * onlineStepEnergy Δ δ μ z₀ i

/-- Definitional unfolding of `onlineExpectedEnergyCost`. -/
lemma onlineExpectedEnergyCost_def (Δ δ : ℝ) (z₀ : ℕ) (lam μ : ℝ) :
    onlineExpectedEnergyCost Δ δ z₀ lam μ =
      ∑ i : Fin (z₀ + 2), onlineStationaryDist z₀ lam μ i * onlineStepEnergy Δ δ μ z₀ i := by
  delta onlineExpectedEnergyCost; rfl

/-- Closed-form stationary average energy consumption of the online ACK-based power schedule. -/
theorem onlineExpectedEnergyCost_eq (Δ δ : ℝ) (z₀ : ℕ) {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ1 : μ ≤ 1) :
    onlineExpectedEnergyCost Δ δ z₀ lam μ =
      δ + (Δ - δ) * (lam * (1 - lam) ^ z₀ * (μ + (1 - μ) * (1 - lam)) /
        (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) := by
  have hsum1 : ∑ i : Fin (z₀ + 2), onlineStationaryDist z₀ lam μ i = 1 :=
    (isProbDist_onlineStationaryDist z₀ hlam0 hlam1 hμ1).sum_eq_one
  have hstep (i : Fin (z₀ + 2)) :
      onlineStepEnergy Δ δ μ z₀ i =
        δ + (Δ - δ) * (if i.val < z₀ then 0 else if i.val = z₀ then μ else 1) := by
    rw [onlineStepEnergy_apply]; split_ifs <;> ring
  rw [onlineExpectedEnergyCost_def]
  simp_rw [hstep, mul_add, mul_left_comm (onlineStationaryDist z₀ lam μ _) (Δ - δ)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, ← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hzero : ∑ x : Fin z₀, onlineStationaryDist z₀ lam μ x.castSucc.castSucc *
      (if x.castSucc.castSucc.val < z₀ then 0
        else if x.castSucc.castSucc.val = z₀ then μ else 1) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hlt : x.castSucc.castSucc.val < z₀ := by
      rw [Fin.val_castSucc, Fin.val_castSucc]; exact x.isLt
    rw [ite_eq_left hlt, mul_zero]
  have hmid : onlineStationaryDist z₀ lam μ (Fin.last z₀).castSucc *
      (if ((Fin.last z₀).castSucc : Fin (z₀ + 2)).val < z₀ then 0
        else if ((Fin.last z₀).castSucc : Fin (z₀ + 2)).val = z₀ then μ else 1) =
      (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
        (1 - lam) ^ z₀ * μ := by
    have heq : ((Fin.last z₀).castSucc : Fin (z₀ + 2)).val = z₀ := by
      rw [Fin.val_castSucc, Fin.val_last]
    rw [onlineStationaryDist_apply, ite_eq_right (not_lt.mpr heq.ge), ite_eq_left heq,
      ite_eq_left heq.le, heq]
  have hlast : onlineStationaryDist z₀ lam μ (Fin.last (z₀ + 1)) *
      (if (Fin.last (z₀ + 1)).val < z₀ then 0
        else if (Fin.last (z₀ + 1)).val = z₀ then μ else 1) =
      (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
        ((1 - μ) * (1 - lam) ^ (z₀ + 1)) := by
    have hgt : z₀ < (Fin.last (z₀ + 1)).val := by rw [Fin.val_last]; omega
    rw [onlineStationaryDist_apply, ite_eq_right (not_lt.mpr hgt.le),
      ite_eq_right (ne_of_gt hgt), ite_eq_right (not_le.mpr hgt), mul_one]
  rw [hzero, zero_add, hmid, hlast]
  ring

end OnlineTraceAndEnergy

section OfflineComparison

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- Closed-form asymptotic estimation error covariance trace cost $J(\theta_{\mathrm{off}}^\star)$
of the optimal periodic offline schedule for rational energy ratio $p / q$ (Proposition 3.2). -/
noncomputable def offlineClosedFormCost (A Q Pbar : Matrix nx nx ℝ) (p q : ℕ) (lam : ℝ) : ℝ :=
  let s₀ := q / p - 1
  let m := q - p * (s₀ + 1)
  let n := p * (s₀ + 2) - q
  (1 / ((m * (s₀ + 2) + n * (s₀ + 1) : ℕ) : ℝ)) *
    (m * (1 + lam * (s₀ + 1)) * Pbar.trace +
      n * (1 + lam * s₀) * Pbar.trace +
      m * ∑ i ∈ Finset.Icc 1 (s₀ + 1),
        (1 + lam * ((s₀ + 1 : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace +
      n * ∑ i ∈ Finset.Icc 1 s₀,
        (1 + lam * ((s₀ : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace)

/-- Definitional unfolding of `offlineClosedFormCost`. -/
lemma offlineClosedFormCost_def (A Q Pbar : Matrix nx nx ℝ) (p q : ℕ) (lam : ℝ) :
    offlineClosedFormCost A Q Pbar p q lam =
      let s₀ := q / p - 1
      let m := q - p * (s₀ + 1)
      let n := p * (s₀ + 2) - q
      (1 / ((m * (s₀ + 2) + n * (s₀ + 1) : ℕ) : ℝ)) *
        (m * (1 + lam * (s₀ + 1)) * Pbar.trace +
          n * (1 + lam * s₀) * Pbar.trace +
          m * ∑ i ∈ Finset.Icc 1 (s₀ + 1),
            (1 + lam * ((s₀ + 1 : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace +
          n * ∑ i ∈ Finset.Icc 1 s₀,
            (1 + lam * ((s₀ : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace) := by
  delta offlineClosedFormCost; rfl

private noncomputable def offlineWeight (p q : ℕ) (lam : ℝ) (i : ℕ) : ℝ :=
  let s₀ := q / p - 1
  let m := q - p * (s₀ + 1)
  let n := p * (s₀ + 2) - q
  if i = 0 then ((m : ℝ) * (1 + lam * (s₀ + 1)) + (n : ℝ) * (1 + lam * s₀)) / (q : ℝ)
  else if i ≤ s₀ then
    ((m : ℝ) * (1 + lam * ((s₀ + 1 : ℕ) - i)) + (n : ℝ) * (1 + lam * ((s₀ : ℕ) - i))) *
      (1 - lam) ^ i / (q : ℝ)
  else if i = s₀ + 1 then (m : ℝ) * (1 - lam) ^ (s₀ + 1) / (q : ℝ)
  else 0

private lemma offlineWeight_zero (p q : ℕ) (lam : ℝ) :
    offlineWeight p q lam 0 =
      let s₀ := q / p - 1
      let m := q - p * (s₀ + 1)
      let n := p * (s₀ + 2) - q
      ((m : ℝ) * (1 + lam * (s₀ + 1)) + (n : ℝ) * (1 + lam * s₀)) / (q : ℝ) := by
  delta offlineWeight; rfl

private lemma offlineWeight_of_pos_le {p q i : ℕ} (hi0 : 0 < i) (his : i ≤ q / p - 1) (lam : ℝ) :
    offlineWeight p q lam i =
      let s₀ := q / p - 1
      let m := q - p * (s₀ + 1)
      let n := p * (s₀ + 2) - q
      ((m : ℝ) * (1 + lam * ((s₀ + 1 : ℕ) - i)) + (n : ℝ) * (1 + lam * ((s₀ : ℕ) - i))) *
        (1 - lam) ^ i / (q : ℝ) := by
  delta offlineWeight; dsimp only; rw [ite_eq_right (by omega), ite_eq_left his]

private lemma offlineWeight_succ_last (p q : ℕ) (lam : ℝ) :
    offlineWeight p q lam (q / p - 1 + 1) =
      let s₀ := q / p - 1
      let m := q - p * (s₀ + 1)
      (m : ℝ) * (1 - lam) ^ (s₀ + 1) / (q : ℝ) := by
  delta offlineWeight; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private noncomputable def onlineWeight (z₀ : ℕ) (lam μ : ℝ) (i : ℕ) : ℝ :=
  if i ≤ z₀ then
    (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) * (1 - lam) ^ i
  else if i = z₀ + 1 then
    (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) *
      ((1 - μ) * (1 - lam) ^ (z₀ + 1))
  else 0

private lemma offline_period_params {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    let s₀ := q / p - 1
    let m := q - p * (s₀ + 1)
    let n := p * (s₀ + 2) - q
    p * (s₀ + 1) ≤ q ∧ q < p * (s₀ + 2) ∧ m + n = p ∧ m * (s₀ + 2) + n * (s₀ + 1) = q := by
  dsimp only
  have hdiv : 1 ≤ q / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpq)
  have hlo : p * (q / p - 1 + 1) ≤ q := by
    rw [Nat.sub_add_cancel hdiv]; exact Nat.mul_div_le q p
  have hhi : q < p * (q / p - 1 + 2) := by
    rw [show q / p - 1 + 2 = q / p + 1 by omega]; exact Nat.lt_mul_div_succ q hp
  refine ⟨hlo, hhi, by zify [hlo, le_of_lt hhi]; ring, by zify [hlo, le_of_lt hhi]; ring⟩

private lemma geom_weighted_sum_eq (L : ℕ) (lam : ℝ) :
    ∑ i ∈ Finset.range (L + 1), (1 + lam * ((L : ℝ) - (i : ℝ))) * (1 - lam) ^ i =
      (L : ℝ) + 1 := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range (k + 1),
        (1 + lam * (((k + 1 : ℕ) : ℝ) - (i : ℝ))) * (1 - lam) ^ i =
        (∑ i ∈ Finset.range (k + 1), (1 + lam * ((k : ℝ) - (i : ℝ))) * (1 - lam) ^ i) +
          lam * ∑ i ∈ Finset.range (k + 1), (1 - lam) ^ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    rw [hsplit, ih, geom_sum_mul_one_sub]; push_cast; ring

private lemma sum_range_add_two_split (f : ℕ → ℝ) (s₀ : ℕ) :
    ∑ i ∈ Finset.range (s₀ + 2), f i =
      f 0 + (∑ i ∈ Finset.Icc 1 s₀, f i) + f (s₀ + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hicc : Finset.Icc 1 s₀ = Finset.Ico 1 (s₀ + 1) := rfl
  rw [hicc, ← Finset.sum_Ico_add' f 0 s₀ 1, Nat.Ico_zero_eq_range]; ring

private lemma offlineClosedFormCost_eq_sum_weight (A Q Pbar : Matrix nx nx ℝ)
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (lam : ℝ) :
    offlineClosedFormCost A Q Pbar p q lam =
      ∑ i ∈ Finset.range (q / p - 1 + 2),
        offlineWeight p q lam i * ((lyapunovOp A Q)^[i] Pbar).trace := by
  obtain ⟨_, _, _, hq_eq⟩ := offline_period_params hp hpq
  set s₀ := q / p - 1; set m := q - p * (s₀ + 1); set n := p * (s₀ + 2) - q
  have hden : ((m * (s₀ + 2) + n * (s₀ + 1) : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
  rw [offlineClosedFormCost_def]; dsimp only; rw [hden, sum_range_add_two_split]
  have hIcc_succ : ∑ i ∈ Finset.Icc 1 (s₀ + 1),
      (1 + lam * ((s₀ + 1 : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace =
      (∑ i ∈ Finset.Icc 1 s₀,
        (1 + lam * ((s₀ + 1 : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace) +
      (1 - lam) ^ (s₀ + 1) * ((lyapunovOp A Q)^[s₀ + 1] Pbar).trace := by
    have h1 : Finset.Icc 1 (s₀ + 1) = insert (s₀ + 1) (Finset.Icc 1 s₀) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp),
      show (1 + lam * (((s₀ + 1 : ℕ) : ℝ) - ((s₀ + 1 : ℕ) : ℝ))) = 1 by ring, one_mul, add_comm]
  rw [hIcc_succ]
  have hmid : ∑ i ∈ Finset.Icc 1 s₀,
      offlineWeight p q lam i * ((lyapunovOp A Q)^[i] Pbar).trace =
      (1 / (q : ℝ)) * ((m : ℝ) * ∑ i ∈ Finset.Icc 1 s₀,
        (1 + lam * ((s₀ + 1 : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace +
        (n : ℝ) * ∑ i ∈ Finset.Icc 1 s₀,
          (1 + lam * ((s₀ : ℕ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [offlineWeight_of_pos_le (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2]; dsimp only; ring
  rw [hmid, offlineWeight_zero, offlineWeight_succ_last]; dsimp only
  simp only [Function.iterate_zero, id_eq]; ring

private lemma offlineWeight_sum_one {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (lam : ℝ) :
    ∑ i ∈ Finset.range (q / p - 1 + 2), offlineWeight p q lam i = 1 := by
  obtain ⟨_, _, _, hq_eq⟩ := offline_period_params hp hpq
  set s₀ := q / p - 1; set m := q - p * (s₀ + 1); set n := p * (s₀ + 2) - q
  have h1 := geom_weighted_sum_eq (s₀ + 1) lam
  have h2 := geom_weighted_sum_eq s₀ lam
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at h1
  rw [Finset.sum_range_succ'] at h2
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, Nat.cast_add, Nat.cast_one,
    sub_self, mul_zero, add_zero, one_mul] at h1 h2
  rw [sum_range_add_two_split]
  have hmid : ∑ i ∈ Finset.Icc 1 s₀, offlineWeight p q lam i =
      ((m : ℝ) * ∑ i ∈ Finset.range s₀,
        (1 + lam * ((s₀ : ℝ) + 1 - ((i : ℝ) + 1))) * (1 - lam) ^ (i + 1) +
        (n : ℝ) * ∑ i ∈ Finset.range s₀,
          (1 + lam * ((s₀ : ℝ) - ((i : ℝ) + 1))) * (1 - lam) ^ (i + 1)) / (q : ℝ) := by
    have hicc : Finset.Icc 1 s₀ = Finset.Ico 1 (s₀ + 1) := rfl
    rw [hicc, ← Finset.sum_Ico_add' (fun i ↦ offlineWeight p q lam i) 0 s₀ 1,
      Nat.Ico_zero_eq_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < s₀ := Finset.mem_range.mp hi
    rw [offlineWeight_of_pos_le (by omega) (by omega)]; dsimp only; push_cast; ring
  rw [offlineWeight_zero, hmid, offlineWeight_succ_last]; dsimp only
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hp hpq)
  have hq_real : (m : ℝ) * ((s₀ : ℝ) + 2) + (n : ℝ) * ((s₀ : ℝ) + 1) = (q : ℝ) := by
    exact_mod_cast hq_eq
  rw [← add_div, ← add_div, div_eq_one_iff_eq hq_pos.ne']
  linear_combination (m : ℝ) * h1 + (n : ℝ) * h2 + hq_real

private lemma onlineWeight_sum_one {z₀ : ℕ} {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ1 : μ ≤ 1) :
    ∑ i ∈ Finset.range (z₀ + 2), onlineWeight z₀ lam μ i = 1 := by
  have h1 := (isProbDist_onlineStationaryDist z₀ hlam0 hlam1 hμ1).sum_eq_one
  refine Eq.trans ?_ h1
  symm
  refine Finset.sum_nbij (fun i : Fin (z₀ + 2) ↦ i.val)
    (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun a _ b _ hab ↦ Fin.ext hab)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
  have hlt : i.val < z₀ + 2 := i.isLt
  rw [onlineStationaryDist_apply]; delta onlineWeight
  by_cases hle : i.val ≤ z₀
  · rw [ite_eq_left hle, ite_eq_left hle]
  · have heq : i.val = z₀ + 1 := by omega
    rw [ite_eq_right hle, ite_eq_right hle, ite_eq_left heq]

private lemma z₀_le_s₀_of_matching_energy {z₀ p q : ℕ} {lam μ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hp : 0 < p) (hq : 0 < q)
    (hratio : (p : ℝ) / (q : ℝ) =
      lam * (1 - lam) ^ z₀ * (μ + (1 - μ) * (1 - lam)) /
        (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) :
    z₀ ≤ q / p - 1 := by
  set r := 1 - lam
  have hr0 : 0 < r := sub_pos.mpr hlam1
  have hr1 : r < 1 := sub_lt_self _ hlam0
  have hD := onlineNormConst_pos z₀ hlam0 hlam1 hμ1
  have hN_pos : 0 < lam * r ^ z₀ * (μ + (1 - μ) * r) := by
    have : 0 < μ + (1 - μ) * r := by nlinarith
    positivity
  have hN_le : lam * r ^ z₀ * (μ + (1 - μ) * r) ≤ lam * r ^ z₀ := by
    have h1 : μ + (1 - μ) * r ≤ 1 := by nlinarith
    simpa using mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam0.le (pow_nonneg hr0.le z₀))
  have hsum_ge : ((z₀ + 1 : ℕ) : ℝ) * r ^ z₀ ≤ ∑ i ∈ Finset.range (z₀ + 1), r ^ i := by
    calc ((z₀ + 1 : ℕ) : ℝ) * r ^ z₀
      _ = ∑ _ ∈ Finset.range (z₀ + 1), r ^ z₀ := by simp
      _ ≤ ∑ i ∈ Finset.range (z₀ + 1), r ^ i := Finset.sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hD_ge : ((z₀ + 1 : ℕ) : ℝ) * (lam * r ^ z₀ * (μ + (1 - μ) * r)) ≤
      1 - μ * r ^ (z₀ + 1) - (1 - μ) * r ^ (z₀ + 2) := by
    rw [onlineNormConst_eq_lam_sum]
    have htail : 0 ≤ (1 - μ) * r ^ (z₀ + 1) := mul_nonneg (sub_nonneg.mpr hμ1) (pow_nonneg hr0.le _)
    calc ((z₀ + 1 : ℕ) : ℝ) * (lam * r ^ z₀ * (μ + (1 - μ) * r))
      _ ≤ ((z₀ + 1 : ℕ) : ℝ) * (lam * r ^ z₀) :=
          mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg _)
      _ = lam * (((z₀ + 1 : ℕ) : ℝ) * r ^ z₀) := by ring
      _ ≤ lam * (∑ i ∈ Finset.range (z₀ + 1), r ^ i + (1 - μ) * r ^ (z₀ + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam0.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcross : (p : ℝ) * (1 - μ * r ^ (z₀ + 1) - (1 - μ) * r ^ (z₀ + 2)) =
      (q : ℝ) * (lam * r ^ z₀ * (μ + (1 - μ) * r)) := by
    have h := (div_eq_div_iff hq_pos.ne' hD.ne').mp hratio; linarith
  have hp_le : (p : ℝ) * ((z₀ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    have h1 : (p : ℝ) * (((z₀ + 1 : ℕ) : ℝ) * (lam * r ^ z₀ * (μ + (1 - μ) * r))) ≤
        (q : ℝ) * (lam * r ^ z₀ * (μ + (1 - μ) * r)) := by
      rw [← hcross]; exact mul_le_mul_of_nonneg_left hD_ge (Nat.cast_nonneg p)
    exact le_of_mul_le_mul_right (by linarith) hN_pos
  have hp_nat : (z₀ + 1) * p ≤ q := by
    have : p * (z₀ + 1) ≤ q := by exact_mod_cast hp_le
    linarith
  have hdiv : z₀ + 1 ≤ q / p := (Nat.le_div_iff_mul_le hp).mpr hp_nat
  omega

private lemma single_crossing_sum_neg {N k : ℕ} {d c : ℕ → ℝ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hsum0 : ∑ i ∈ Finset.range (N + 1), d i = 0)
    (hd_pos : ∀ i ≤ k, 0 ≤ d i) (hd1 : 0 < d 1)
    (hd_neg : ∀ i, k < i → d i ≤ 0)
    (hc_le : ∀ i ≤ k, c i ≤ c k) (hc_ge : ∀ i, k < i → c (k + 1) ≤ c i)
    (hc_strict : c k < c (k + 1)) :
    ∑ i ∈ Finset.range (N + 1), d i * c i < 0 := by
  have hk_lt : k + 1 ≤ N + 1 := Nat.succ_le_succ hkN
  rw [← Finset.sum_range_add_sum_Ico (fun i ↦ d i * c i) hk_lt]
  have hsum_split : ∑ i ∈ Finset.range (k + 1), d i +
      ∑ i ∈ Finset.Ico (k + 1) (N + 1), d i = 0 := by
    rw [Finset.sum_range_add_sum_Ico d hk_lt, hsum0]
  set S := ∑ i ∈ Finset.range (k + 1), d i
  have hS_pos : 0 < S := lt_of_lt_of_le hd1 (Finset.single_le_sum (fun i hi ↦
    hd_pos i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (Finset.mem_range.mpr (by omega)))
  have hleft : ∑ i ∈ Finset.range (k + 1), d i * c i ≤ S * c k := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hc_le i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (hd_pos i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hright : ∑ i ∈ Finset.Ico (k + 1) (N + 1), d i * c i ≤ -(S * c (k + 1)) := by
    have hneg_sum : ∑ i ∈ Finset.Ico (k + 1) (N + 1), (-d i) = S := by
      rw [Finset.sum_neg_distrib]; linarith
    have hge : S * c (k + 1) ≤ ∑ i ∈ Finset.Ico (k + 1) (N + 1), (-d i) * c i := by
      rw [← hneg_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hc_ge i (Finset.mem_Ico.mp hi).1)
          (neg_nonneg.mpr (hd_neg i (Finset.mem_Ico.mp hi).1))
    simp only [neg_mul, Finset.sum_neg_distrib] at hge; linarith
  have hSc : S * c k < S * c (k + 1) := mul_lt_mul_of_pos_left hc_strict hS_pos
  linarith

/-- **Theorem 3.4 (Han et al. 2014 Theorem 5.3)**: under an equal average energy budget
$\Phi(\theta_{\mathrm{on}}) = \Psi$, the online ACK-based power schedule achieves strictly
smaller asymptotic estimation error covariance trace cost than the optimal offline schedule:
$J(\theta_{\mathrm{on}}) < J(\theta_{\mathrm{off}}^\star)$. -/
theorem onlineExpectedTraceCost_lt_offlineClosedFormCost
    {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hA : IsUnit A) (hne : lyapunovOp A Q Pbar ≠ Pbar)
    {z₀ p q : ℕ} (hz : 1 ≤ z₀) (hp : 0 < p) (hq : 0 < q)
    {lam μ Δ δ Ψ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδΨ : δ < Ψ) (hΨΔ : Ψ < Δ)
    (hpq_rat : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ))
    (henergy : onlineExpectedEnergyCost Δ δ z₀ lam μ = Ψ) :
    onlineExpectedTraceCost A Q Pbar z₀ lam μ < offlineClosedFormCost A Q Pbar p q lam := by
  have hΔδ : 0 < Δ - δ := sub_pos.mpr (lt_trans hδΨ hΨΔ)
  have hpq_lt_one : (p : ℝ) / (q : ℝ) < 1 := by rw [hpq_rat, div_lt_one hΔδ]; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hp_lt_q : p < q := by
    have : (p : ℝ) < (q : ℝ) := (div_lt_one hq_pos).mp hpq_lt_one
    exact_mod_cast this
  rw [onlineExpectedEnergyCost_eq Δ δ z₀ hlam0 hlam1 hμ1] at henergy
  have hratio : (p : ℝ) / (q : ℝ) =
      lam * (1 - lam) ^ z₀ * (μ + (1 - μ) * (1 - lam)) /
        (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2)) := by
    have h1 : (Δ - δ) * (lam * (1 - lam) ^ z₀ * (μ + (1 - μ) * (1 - lam)) /
        (1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2))) = Ψ - δ := by linarith
    rw [hpq_rat, div_eq_iff hΔδ.ne', mul_comm]; exact h1.symm
  have hz_le_s₀ : z₀ ≤ q / p - 1 :=
    z₀_le_s₀_of_matching_energy hlam0 hlam1 hμ0 hμ1 hp hq hratio
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = q / p - 1 := ⟨_, rfl⟩
  rw [← hs₀] at hz_le_s₀
  set m := q - p * (s₀ + 1); set n := p * (s₀ + 2) - q
  obtain ⟨_, _, hm_add_n, hq_eq⟩ := offline_period_params hp (le_of_lt hp_lt_q)
  rw [← hs₀] at hm_add_n hq_eq
  set D := 1 - μ * (1 - lam) ^ (z₀ + 1) - (1 - μ) * (1 - lam) ^ (z₀ + 2)
  have hD : 0 < D := onlineNormConst_pos z₀ hlam0 hlam1 hμ1
  have hmn_sum : (m : ℝ) + (n : ℝ) = (p : ℝ) := by exact_mod_cast hm_add_n
  have hq_real : (m : ℝ) * ((s₀ : ℝ) + 2) + (n : ℝ) * ((s₀ : ℝ) + 1) = (q : ℝ) := by
    exact_mod_cast hq_eq
  have hpq_D : (p : ℝ) / (q : ℝ) + lam * (1 - (p : ℝ) / (q : ℝ)) = lam / D := by
    set N := lam * (1 - lam) ^ z₀ * (μ + (1 - μ) * (1 - lam))
    have hND : N + lam * (D - N) = lam := by dsimp only [N, D]; ring
    rw [hratio]
    calc N / D + lam * (1 - N / D) = (N + lam * (D - N)) / D := by field_simp [hD.ne']
      _ = lam / D := by rw [hND]
  have hd0 : onlineWeight z₀ lam μ 0 - offlineWeight p q lam 0 = 0 := by
    have hw0_on : onlineWeight z₀ lam μ 0 = lam / D := by simp [onlineWeight, D]
    rw [hw0_on, offlineWeight_zero]; dsimp only; rw [← hs₀]
    have h0_eq : ((m : ℝ) * (1 + lam * ((s₀ : ℝ) + 1)) + (n : ℝ) * (1 + lam * (s₀ : ℝ))) /
        (q : ℝ) = (p : ℝ) / (q : ℝ) + lam * (1 - (p : ℝ) / (q : ℝ)) := by
      field_simp [hq_pos.ne']; linear_combination (1 - lam) * hmn_sum + lam * hq_real
    rw [h0_eq, hpq_D, sub_self]
  have hd_mid : ∀ i : ℕ, 1 ≤ i → i ≤ z₀ →
      onlineWeight z₀ lam μ i - offlineWeight p q lam i =
        lam * ((p : ℝ) / (q : ℝ)) * (i : ℝ) * (1 - lam) ^ i := by
    intro i hi1 hiz
    have his : i ≤ s₀ := le_trans hiz hz_le_s₀
    have hwi_on : onlineWeight z₀ lam μ i = (lam / D) * (1 - lam) ^ i := by
      simp [onlineWeight, hiz, D]
    rw [hwi_on, offlineWeight_of_pos_le (by omega) (by omega)]; dsimp only; rw [← hs₀]
    have hcoeff : ((m : ℝ) * (1 + lam * (((s₀ + 1 : ℕ) : ℝ) - (i : ℝ))) +
        (n : ℝ) * (1 + lam * (((s₀ : ℕ) : ℝ) - (i : ℝ)))) / (q : ℝ) =
        (p : ℝ) / (q : ℝ) + lam * (1 - (p : ℝ) / (q : ℝ)) -
          lam * ((p : ℝ) / (q : ℝ)) * (i : ℝ) := by
      field_simp [hq_pos.ne']; push_cast
      linear_combination (1 - lam * (1 + (i : ℝ))) * hmn_sum + lam * hq_real
    have hi_eq : ((m : ℝ) * (1 + lam * (((s₀ + 1 : ℕ) : ℝ) - (i : ℝ))) +
        (n : ℝ) * (1 + lam * (((s₀ : ℕ) : ℝ) - (i : ℝ)))) * (1 - lam) ^ i / (q : ℝ) =
        ((p : ℝ) / (q : ℝ) + lam * (1 - (p : ℝ) / (q : ℝ)) -
          lam * ((p : ℝ) / (q : ℝ)) * (i : ℝ)) * (1 - lam) ^ i := by
      calc ((m : ℝ) * (1 + lam * (((s₀ + 1 : ℕ) : ℝ) - (i : ℝ))) +
            (n : ℝ) * (1 + lam * (((s₀ : ℕ) : ℝ) - (i : ℝ)))) * (1 - lam) ^ i / (q : ℝ)
        _ = (((m : ℝ) * (1 + lam * (((s₀ + 1 : ℕ) : ℝ) - (i : ℝ))) +
              (n : ℝ) * (1 + lam * (((s₀ : ℕ) : ℝ) - (i : ℝ)))) / (q : ℝ)) * (1 - lam) ^ i := by
            ring
        _ = ((p : ℝ) / (q : ℝ) + lam * (1 - (p : ℝ) / (q : ℝ)) -
              lam * ((p : ℝ) / (q : ℝ)) * (i : ℝ)) * (1 - lam) ^ i := by rw [hcoeff]
    rw [hi_eq, hpq_D]; ring
  have hd_tail : ∀ i : ℕ, z₀ + 2 ≤ i → onlineWeight z₀ lam μ i - offlineWeight p q lam i ≤ 0 := by
    intro i hi
    have hon0 : onlineWeight z₀ lam μ i = 0 := by
      simp [onlineWeight, show ¬ i ≤ z₀ by omega, show i ≠ z₀ + 1 by omega]
    rw [hon0, zero_sub, neg_nonpos]; delta offlineWeight; dsimp only; rw [← hs₀]
    split_ifs with h0 hle heq
    · omega
    · refine div_nonneg (mul_nonneg ?_ (pow_nonneg (sub_nonneg.mpr hlam1.le) _)) hq_pos.le
      have h1 : 0 ≤ 1 + lam * (((s₀ + 1 : ℕ) : ℝ) - (i : ℝ)) := by
        have : (i : ℝ) ≤ (s₀ : ℝ) + 1 := by exact_mod_cast (show i ≤ s₀ + 1 by omega)
        push_cast; nlinarith
      have h2 : 0 ≤ 1 + lam * (((s₀ : ℕ) : ℝ) - (i : ℝ)) := by
        have : (i : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hle
        nlinarith
      positivity
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hlam1.le) _))
        hq_pos.le
    · exact le_rfl
  set d : ℕ → ℝ := fun i ↦ onlineWeight z₀ lam μ i - offlineWeight p q lam i
  set c : ℕ → ℝ := fun i ↦ ((lyapunovOp A Q)^[i] Pbar).trace
  have hsum_d : ∑ i ∈ Finset.range (s₀ + 2), d i = 0 := by
    have hon_sum : ∑ i ∈ Finset.range (s₀ + 2), onlineWeight z₀ lam μ i = 1 := by
      rw [← Finset.sum_range_add_sum_Ico (onlineWeight z₀ lam μ) (show z₀ + 2 ≤ s₀ + 2 by omega),
        onlineWeight_sum_one hlam0 hlam1 hμ1, Finset.sum_eq_zero, add_zero]
      intro i hi
      simp [onlineWeight, show ¬ i ≤ z₀ by have := (Finset.mem_Ico.mp hi).1; omega,
        show i ≠ z₀ + 1 by have := (Finset.mem_Ico.mp hi).1; omega]
    have hoff_sum : ∑ i ∈ Finset.range (s₀ + 2), offlineWeight p q lam i = 1 := by
      rw [hs₀]; exact offlineWeight_sum_one hp (le_of_lt hp_lt_q) lam
    simp only [d, Finset.sum_sub_distrib, hon_sum, hoff_sum, sub_self]
  have hd1_pos : 0 < d 1 := by
    change onlineWeight z₀ lam μ 1 - offlineWeight p q lam 1 > 0
    rw [hd_mid 1 le_rfl hz]
    have : 0 < (p : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hp) hq_pos
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  have hnot_all_nonneg : ¬ (0 ≤ d (s₀ + 1) ∧ z₀ = s₀) := by
    rintro ⟨hlast, rfl⟩
    have hnonneg : ∀ i ∈ Finset.range (z₀ + 2), 0 ≤ d i := by
      intro i hi
      have hlt : i < z₀ + 2 := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst hi0; exact le_of_eq hd0.symm
      · by_cases hiz : i ≤ z₀
        · rw [show d i = onlineWeight z₀ lam μ i - offlineWeight p q lam i from rfl,
            hd_mid i (by omega) hiz]; positivity
        · have : i = z₀ + 1 := by omega
          subst this; exact hlast
    have hpos_sum : 0 < ∑ i ∈ Finset.range (z₀ + 2), d i :=
      lt_of_lt_of_le hd1_pos (Finset.single_le_sum hnonneg (Finset.mem_range.mpr (by omega)))
    linarith
  let k : ℕ := if 0 ≤ d (z₀ + 1) then z₀ + 1 else z₀
  have hk1 : 1 ≤ k := by dsimp only [k]; split_ifs <;> omega
  have hkN : k ≤ s₀ + 1 := by
    dsimp only [k]; split_ifs with h0
    · by_cases heq : z₀ = s₀
      · exact absurd ⟨by rwa [← heq], heq⟩ hnot_all_nonneg
      · omega
    · omega
  have hd_pos : ∀ i ≤ k, 0 ≤ d i := by
    intro i hik
    by_cases hi0 : i = 0
    · subst hi0; exact le_of_eq hd0.symm
    · by_cases hiz : i ≤ z₀
      · rw [show d i = onlineWeight z₀ lam μ i - offlineWeight p q lam i from rfl,
          hd_mid i (by omega) hiz]; positivity
      · dsimp only [k] at hik; split_ifs at hik with h0
        · have : i = z₀ + 1 := by omega
          subst this; exact h0
        · omega
  have hd_neg : ∀ i, k < i → d i ≤ 0 := by
    intro i hki; dsimp only [k] at hki; split_ifs at hki with h0
    · exact hd_tail i (by omega)
    · by_cases heq : i = z₀ + 1
      · subst heq; linarith
      · exact hd_tail i (by omega)
  have hdiff_neg := single_crossing_sum_neg hk1 hkN hsum_d hd_pos hd1_pos hd_neg
    (fun i hik ↦ trace_lyapunovOp_iter_mono hQ hR hss hik)
    (fun i hki ↦ trace_lyapunovOp_iter_mono hQ hR hss (Nat.succ_le_of_lt hki))
    (trace_lyapunovOp_iter_strictMono_of_isUnit hQ hR hss hA hne (Nat.lt_succ_self k))
  have hon_eq : onlineExpectedTraceCost A Q Pbar z₀ lam μ =
      ∑ i ∈ Finset.range (s₀ + 2), onlineWeight z₀ lam μ i * c i := by
    have hsplit_on := Finset.sum_range_add_sum_Ico (fun i ↦ onlineWeight z₀ lam μ i * c i)
      (show z₀ + 2 ≤ s₀ + 2 by omega)
    have htail_zero : ∑ i ∈ Finset.Ico (z₀ + 2) (s₀ + 2), onlineWeight z₀ lam μ i * c i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : z₀ + 2 ≤ i := (Finset.mem_Ico.mp hi).1
      delta onlineWeight
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    rw [← hsplit_on, htail_zero, add_zero, onlineExpectedTraceCost_def]
    refine Finset.sum_nbij (fun i : Fin (z₀ + 2) ↦ i.val)
      (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun a _ b _ hab ↦ Fin.ext hab)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
    have hlt : i.val < z₀ + 2 := i.isLt
    rw [onlineStationaryDist_apply]; delta onlineWeight; dsimp only [c]
    by_cases hle : i.val ≤ z₀
    · rw [ite_eq_left hle, ite_eq_left hle]
    · have heq : i.val = z₀ + 1 := by omega
      rw [ite_eq_right hle, ite_eq_right hle, ite_eq_left heq]
  have hoff_eq : offlineClosedFormCost A Q Pbar p q lam =
      ∑ i ∈ Finset.range (s₀ + 2), offlineWeight p q lam i * c i := by
    rw [hs₀]; exact offlineClosedFormCost_eq_sum_weight A Q Pbar hp (le_of_lt hp_lt_q) lam
  rw [hon_eq, hoff_eq]
  have hsub : (∑ i ∈ Finset.range (s₀ + 2), onlineWeight z₀ lam μ i * c i) -
      (∑ i ∈ Finset.range (s₀ + 2), offlineWeight p q lam i * c i) =
      ∑ i ∈ Finset.range (s₀ + 2), d i * c i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; ring
  linarith

/-- Corollary of Theorem 3.4 under observability of $(A, C)$, controllability of $(A, B)$ with
$Q = B B^\top$, invertibility of $A$, and `Nonempty nx`. -/
theorem onlineExpectedTraceCost_lt_offlineClosedFormCost_of_observable_controllable
    [Nonempty nx] {nw : Type*} [Fintype nw]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ}
    (hA : IsUnit A) (hobs : Matrix.IsObservable A C)
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef)
    (hss : IsSteadyStateCov A C (B * Bᵀ) R Pbar)
    {z₀ p q : ℕ} (hz : 1 ≤ z₀) (hp : 0 < p) (hq : 0 < q)
    {lam μ Δ δ Ψ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδΨ : δ < Ψ) (hΨΔ : Ψ < Δ)
    (hpq_rat : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ))
    (henergy : onlineExpectedEnergyCost Δ δ z₀ lam μ = Ψ) :
    onlineExpectedTraceCost A (B * Bᵀ) Pbar z₀ lam μ <
      offlineClosedFormCost A (B * Bᵀ) Pbar p q lam :=
  onlineExpectedTraceCost_lt_offlineClosedFormCost
    (by simpa using Matrix.posSemidef_self_mul_conjTranspose B) hR hss hA
    (lyapunovOp_ne_self_of_observable_controllable hobs hctrl hR hss)
    hz hp hq hlam0 hlam1 hμ0 hμ1 hδΨ hΨΔ hpq_rat henergy

end OfflineComparison

end Papers.arxiv_1506_07955
