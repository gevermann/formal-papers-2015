module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gugan Thoppe, Vivek S. Borkar, "A
   Concentration Bound for Stochastic Approximation via Alekseev's Formula",
   arXiv:1506.08657v6 (2019-03-30), https://arxiv.org/abs/1506.08657. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_1506_08657.Defs
public import Papers.arxiv_1506_08657.MainProof

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Order Estimates for the Concentration Bound (Appendix B and Theorem 1.2)

Formalization of Appendix B (lines 1566–1716) and Theorem 1.2 (lines 272–285) of Thoppe and
Borkar (`arXiv:1506.08657v6`) for polynomial step sizes
`a n = 1 / ((n : ℝ) + 1) ^ μ = ProbabilityTheory.polyStepSize 1 1 μ n` with `μ ∈ (0, 1]`.

## Main declarations and source correspondence

* `isStepAssump_polyStepSize`, `isStepAssump_one_div_succ_rpow`: `A₂` (`IsStepAssump`) for
  `a n = 1 / (n + 1) ^ μ`, `μ ∈ (0, 1]`.
* Lemma B.1 (lines 1572–1595): `summable_exp_neg_div_sqrt_polyStepSize`,
  `sum_exp_neg_div_sqrt_polyStepSize_isBigO` (`O(n₀^{1 - μ/2} exp(-C n₀^{μ/2}))`).
* Lemma B.2 (lines 1597–1678): `sum_exp_neg_div_betaSeq_one_isBigO_of_one_lt` (`1 < λ`),
  `sum_exp_neg_div_betaSeq_one_isBigO_of_le_one` (`0 < λ ≤ 1`),
  `sum_exp_neg_div_betaSeq_one_isBigO`.
* Remark B.1 (lines 1611–1613): `sum_exp_neg_div_betaSeq_one_isBigO_of_lt` (`O(exp(-C' n₀))`).
* Lemma B.3 (lines 1680–1711): `summable_exp_neg_div_betaSeq`,
  `sum_exp_neg_div_betaSeq_isBigO_rpow`, `sum_exp_neg_div_betaSeq_isBigO`.
* Theorem 1.2 (lines 272–285): `orderEstimate_conc_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_1506_08657

universe u

/-! ### 1. Standing Step-Size Assumption `A₂` for `a_n = 1 / (n + 1) ^ μ` -/

section PolyStepSizeAssump

/-- Polynomial step sizes `ProbabilityTheory.polyStepSize 1 1 μ` (`a n = 1 / (n + 1) ^ μ`)
satisfy standing assumption `A₂` (`IsStepAssump`) whenever `0 < μ ≤ 1`. -/
theorem isStepAssump_polyStepSize {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    IsStepAssump (ProbabilityTheory.polyStepSize 1 1 μ) := by
  rw [isStepAssump_iff]
  refine ⟨ProbabilityTheory.polyStepSize_pos one_pos one_pos, ?_, ?_, fun n ↦ ?_⟩
  · exact (ProbabilityTheory.summable_polyStepSize_iff one_pos one_pos).not.mpr (not_lt.mpr hμ1)
  · refine ((tendsto_rpow_neg_atTop hμ0).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_neg (by positivity), one_div]
  · rw [ProbabilityTheory.polyStepSize_apply]
    refine (div_le_one (by positivity)).mpr ?_
    simpa using Real.rpow_le_rpow zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n]) hμ0.le

/-- Direct `1 / ((n : ℝ) + 1) ^ μ` version of `isStepAssump_polyStepSize`. -/
theorem isStepAssump_one_div_succ_rpow {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    IsStepAssump (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ μ) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ μ) = ProbabilityTheory.polyStepSize 1 1 μ :=
    funext fun n ↦ (ProbabilityTheory.polyStepSize_apply 1 1 μ n).symm
  rw [heq]; exact isStepAssump_polyStepSize hμ0 hμ1

private lemma tendsto_one_div_polyStepSize_atTop {μ : ℝ} (hμ0 : 0 < μ) :
    Tendsto (fun n : ℕ ↦ 1 / ProbabilityTheory.polyStepSize 1 1 μ n) atTop atTop := by
  refine ((tendsto_rpow_atTop hμ0).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [ProbabilityTheory.polyStepSize_apply, one_div_one_div]

end PolyStepSizeAssump

/-! ### 2. Explicit FTC Tail Bound for `∑ exp (-c * (M₀ + m + 1) ^ α)` -/

section FTCTailBound

private lemma summable_and_tsum_exp_neg_mul_rpow_le {c α M₀ : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM₀ : max 1 ((2 * (1 - α) / (c * α)) ^ (1 / α)) ≤ M₀) :
    Summable (fun m : ℕ ↦ Real.exp (-c * (M₀ + (m : ℝ) + 1) ^ α)) ∧
      ∑' m : ℕ, Real.exp (-c * (M₀ + (m : ℝ) + 1) ^ α) ≤
        (2 / (c * α)) * M₀ ^ (1 - α) * Real.exp (-c * M₀ ^ α) := by
  let F : ℝ → ℝ := fun s ↦ (2 / (c * α)) * s ^ (1 - α) * Real.exp (-c * s ^ α)
  let g' : ℝ → ℝ := fun s ↦ (2 - 2 * (1 - α) / (c * α * s ^ α)) * Real.exp (-c * s ^ α)
  have hM1 : 1 ≤ M₀ := (le_max_left _ _).trans hM₀
  have hM_thr : (2 * (1 - α) / (c * α)) ^ (1 / α) ≤ M₀ := (le_max_right _ _).trans hM₀
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt (fun u ↦ -F u) (g' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ u ^ (1 - α)) ((1 - α) * s ^ (1 - α - 1)) s := by
      simpa using (hasDerivAt_id s).rpow_const (p := 1 - α) (Or.inl hs.ne')
    have hpow : HasDerivAt (fun u ↦ -c * u ^ α) (-c * (α * s ^ (α - 1))) s := by
      simpa using ((hasDerivAt_id s).rpow_const (p := α) (Or.inl hs.ne')).const_mul (-c)
    have hprod : HasDerivAt (fun u ↦ -F u)
        (-(2 / (c * α)) * ((1 - α) * s ^ (1 - α - 1) * Real.exp (-c * s ^ α) +
          s ^ (1 - α) * (Real.exp (-c * s ^ α) * (-c * (α * s ^ (α - 1)))))) s :=
      ((h1.mul hpow.exp).const_mul (-(2 / (c * α)))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [F, Pi.mul_apply]; ring)
    refine hprod.congr_deriv ?_
    have hsα_ne : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs α).ne'
    have hneg : s ^ (1 - α - 1) = (s ^ α)⁻¹ := by
      rw [show (1 : ℝ) - α - 1 = -α by ring, Real.rpow_neg hs.le]
    have hcan : s ^ (1 - α) * s ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hs, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    dsimp [g']; rw [hneg]
    calc -(2 / (c * α)) * ((1 - α) * (s ^ α)⁻¹ * Real.exp (-c * s ^ α) +
            s ^ (1 - α) * (Real.exp (-c * s ^ α) * (-c * (α * s ^ (α - 1)))))
        = -(2 / (c * α)) * ((1 - α) * (s ^ α)⁻¹ * Real.exp (-c * s ^ α) -
            c * α * (s ^ (1 - α) * s ^ (α - 1)) * Real.exp (-c * s ^ α)) := by ring
      _ = (2 - 2 * (1 - α) / (c * α * s ^ α)) * Real.exp (-c * s ^ α) := by
          rw [hcan]; field_simp [hc.ne', hα0.ne', hsα_ne]; ring
  have hge_one : ∀ s : ℝ, M₀ ≤ s → 1 ≤ 2 - 2 * (1 - α) / (c * α * s ^ α) := fun s hs ↦ by
    have hA_nn : 0 ≤ 2 * (1 - α) / (c * α) := div_nonneg (by linarith) (by positivity)
    have hs_pos : 0 < s := lt_of_lt_of_le (zero_lt_one.trans_le hM1) hs
    have hA_le : 2 * (1 - α) / (c * α) ≤ s ^ α := by
      calc 2 * (1 - α) / (c * α) = ((2 * (1 - α) / (c * α)) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hA_nn, one_div_mul_cancel hα0.ne', Real.rpow_one]
        _ ≤ s ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hA_nn _) (hM_thr.trans hs) hα0.le
    have hdiv : 2 * (1 - α) / (c * α * s ^ α) ≤ 1 := by
      rw [show 2 * (1 - α) / (c * α * s ^ α) = (2 * (1 - α) / (c * α)) / s ^ α by ring]
      exact (div_le_one (Real.rpow_pos_of_pos hs_pos α)).mpr hA_le
    linarith
  have hstep : ∀ m : ℕ,
      Real.exp (-c * (M₀ + (m : ℝ) + 1) ^ α) ≤ F (M₀ + (m : ℝ)) - F (M₀ + (m : ℝ) + 1) :=
    fun m ↦ by
    set a₀ := M₀ + (m : ℝ); set b₀ := M₀ + (m : ℝ) + 1
    have hab : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith
    have haM : M₀ ≤ a₀ := by dsimp [a₀]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have ha_pos : 0 < a₀ := lt_of_lt_of_le (zero_lt_one.trans_le hM1) haM
    have hcont : ContinuousOn g' (Set.uIcc a₀ b₀) := by
      rw [Set.uIcc_of_le hab]; intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
      have hsα : ContinuousAt (fun u : ℝ ↦ u ^ α) s :=
        continuousAt_id.rpow continuousAt_const (Or.inl hs_pos.ne')
      have hden : c * α * s ^ α ≠ 0 := by positivity [Real.rpow_pos_of_pos hs_pos α]
      exact ((continuousAt_const.sub (continuousAt_const.div (continuousAt_const.mul hsα) hden)).mul
        (Real.continuous_exp.continuousAt.comp (hsα.const_mul (-c)))).continuousWithinAt
    have hint : IntervalIntegrable g' volume a₀ b₀ := hcont.intervalIntegrable
    have hftc : ∫ s in a₀..b₀, g' s = F a₀ - F b₀ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx; exact hderiv x (lt_of_lt_of_le ha_pos hx.1)) hint]; ring
    have hmono : ∫ s in a₀..b₀, Real.exp (-c * b₀ ^ α) ≤ ∫ s in a₀..b₀, g' s :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun s hs ↦ by
        have hle := Real.rpow_le_rpow (lt_of_lt_of_le ha_pos hs.1).le hs.2 hα0.le
        exact (Real.exp_le_exp.mpr (by nlinarith)).trans
          (le_mul_of_one_le_left (Real.exp_pos _).le (hge_one s (haM.trans hs.1)))
    rw [intervalIntegral.integral_const, show b₀ - a₀ = 1 by dsimp [a₀, b₀]; ring,
      smul_eq_mul, one_mul, hftc] at hmono
    exact hmono
  have hsum_le : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, Real.exp (-c * (M₀ + (m : ℝ) + 1) ^ α) ≤ F M₀ := fun N ↦ by
    have hle := Finset.sum_le_sum (s := Finset.range N) fun m _ ↦ hstep m
    have htel : ∑ m ∈ Finset.range N, (F (M₀ + (m : ℝ)) - F (M₀ + (m : ℝ) + 1)) =
        F M₀ - F (M₀ + (N : ℝ)) := by
      have heq : ∀ m : ℕ, F (M₀ + (m : ℝ) + 1) = F (M₀ + ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
        push_cast; ring_nf
      simp_rw [heq]; simpa using Finset.sum_range_sub' (fun m : ℕ ↦ F (M₀ + (m : ℝ))) N
    have hF_nn : 0 ≤ F (M₀ + (N : ℝ)) := mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]) _)) (Real.exp_pos _).le
    linarith
  have hsum := summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hsum_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hsum_le⟩

private lemma summable_exp_neg_mul_rpow_shift {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦ Real.exp (-c * ((n₀ + m + 1 : ℕ) : ℝ) ^ α)) := by
  set k₀ := Nat.ceil (max 1 ((2 * (1 - α) / (c * α)) ^ (1 / α)))
  have hsum_nat : Summable (fun m : ℕ ↦ Real.exp (-c * (m : ℝ) ^ α)) :=
    (summable_nat_add_iff (k₀ + 1)).mp
      ((summable_and_tsum_exp_neg_mul_rpow_le hc hα0 hα1 (Nat.le_ceil _)).1.congr fun m ↦ by
        rw [show (k₀ : ℝ) + (m : ℝ) + 1 = ((m + (k₀ + 1) : ℕ) : ℝ) by push_cast; ring])
  exact ((summable_nat_add_iff (n₀ + 1)).mpr hsum_nat).congr fun m ↦ by
    rw [show ((m + (n₀ + 1) : ℕ) : ℝ) = ((n₀ + m + 1 : ℕ) : ℝ) by push_cast; ring]

end FTCTailBound

/-! ### 3. Lemma B.1 (lines 1572–1595): `∑ exp (-C / √a_n)` -/

section SqrtStepSizeSeries

private lemma exp_neg_div_sqrt_polyStepSize_eq {C μ : ℝ} (n₀ m : ℕ) :
    Real.exp (-C / Real.sqrt (ProbabilityTheory.polyStepSize 1 1 μ (n₀ + m))) =
      Real.exp (-C * ((n₀ + m + 1 : ℕ) : ℝ) ^ (μ / 2)) := by
  have hpos : (0 : ℝ) < ((n₀ + m + 1 : ℕ) : ℝ) := by positivity
  rw [ProbabilityTheory.polyStepSize_apply,
    show ((n₀ + m : ℕ) : ℝ) + 1 = ((n₀ + m + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hpos.le, mul_one_div, neg_mul]

/-- Appendix B Lemma 1 (summability): for `C > 0` and `μ ∈ (0, 1]`,
`m ↦ exp (-C / √(a (n₀ + m)))` is summable for `a = ProbabilityTheory.polyStepSize 1 1 μ`. -/
theorem summable_exp_neg_div_sqrt_polyStepSize {C μ : ℝ} (hC : 0 < C) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦
      Real.exp (-C / Real.sqrt (ProbabilityTheory.polyStepSize 1 1 μ (n₀ + m)))) :=
  (summable_exp_neg_mul_rpow_shift hC (by positivity : 0 < μ / 2)
    (by linarith : μ / 2 ≤ 1) n₀).congr fun m ↦ (exp_neg_div_sqrt_polyStepSize_eq n₀ m).symm

/-- Lemma B.1 (lines 1572–1595): for `C > 0`, `μ ∈ (0, 1]`, and
`a = ProbabilityTheory.polyStepSize 1 1 μ`,
`∑' m, exp (-C / √(a (n₀ + m))) = O(n₀ ^ (1 - μ / 2) * exp (-C * n₀ ^ (μ / 2)))`. -/
theorem sum_exp_neg_div_sqrt_polyStepSize_isBigO {C μ : ℝ} (hC : 0 < C) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) :
    (fun n₀ : ℕ ↦
      ∑' m : ℕ, Real.exp (-C / Real.sqrt (ProbabilityTheory.polyStepSize 1 1 μ (n₀ + m))))
      =O[atTop] fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (1 - μ / 2) * Real.exp (-C * (n₀ : ℝ) ^ (μ / 2)) := by
  set α := μ / 2
  set N₀ := Nat.ceil (max 1 ((2 * (1 - α) / (C * α)) ^ (1 / α)))
  refine Asymptotics.IsBigO.of_bound (2 / (C * α)) ?_
  filter_upwards [eventually_ge_atTop N₀] with n₀ hn₀
  have hftc := (summable_and_tsum_exp_neg_mul_rpow_le hC (by dsimp [α]; positivity)
    (by dsimp [α]; linarith) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn₀))).2
  have heq : (∑' m : ℕ, Real.exp (-C / √(ProbabilityTheory.polyStepSize 1 1 μ (n₀ + m)))) =
      ∑' m : ℕ, Real.exp (-C * ((n₀ : ℝ) + (m : ℝ) + 1) ^ α) := tsum_congr fun m ↦ by
    rw [exp_neg_div_sqrt_polyStepSize_eq,
      show ((n₀ + m + 1 : ℕ) : ℝ) = (n₀ : ℝ) + (m : ℝ) + 1 by push_cast; ring]
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le), heq]
  exact hftc.trans_eq (mul_assoc _ _ _)

end SqrtStepSizeSeries

/-! ### 4. `betaSeq` Monotonicity Helpers and Harmonic Step-Size Lemma B.2 -/

section HarmonicBetaSeq

private lemma betaSeq_eq_last_of_step {a : ℕ → ℝ} {lam : ℝ} {n₀ n : ℕ} (hn : n₀ < n)
    (hstep : ∀ k, n₀ ≤ k → k + 1 < n → Real.exp (-lam * a (k + 1)) * a k ≤ a (k + 1)) :
    betaSeq a lam n₀ n = a (n - 1) := by
  let g : ℕ → ℝ := fun k ↦ Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k
  have hle_last : ∀ d k : ℕ, n₀ ≤ k → k + d = n - 1 → g k ≤ g (n - 1) := fun d ↦ by
    induction d with
    | zero => intro k _ hkd; rw [add_zero] at hkd; rw [hkd]
    | succ d ih =>
      intro k hk hkd
      have hg : g k ≤ g (k + 1) := by
        dsimp [g]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k + 1 < n), mul_add,
          Real.exp_add, mul_assoc, show k + 1 + 1 = k + 2 by omega, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hstep k hk (by omega)) (Real.exp_pos _).le
      exact hg.trans (ih (k + 1) (by omega) (by omega))
  have hlast : g (n - 1) = a (n - 1) := by
    dsimp [g]; rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Finset.Ico_self, Finset.sum_empty,
      mul_zero, Real.exp_zero, one_mul]
  refine le_antisymm (betaSeq_le_of_forall hn fun k hk ↦ ?_)
    (hlast.symm.trans_le (le_betaSeq (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))
  rw [Finset.mem_Ico] at hk; exact (hle_last (n - 1 - k) k hk.1 (by omega)).trans_eq hlast

private lemma betaSeq_tail_le_of_step {a : ℕ → ℝ} {lam : ℝ} {N n₀ k n : ℕ}
    (hN : ∀ j, N ≤ j → j + 1 < n → Real.exp (-lam * a (j + 1)) * a j ≤ a (j + 1))
    (hkN : N ≤ k) (hkn₀ : n₀ ≤ k) (hkn : k < n) :
    Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k ≤ a (n - 1) := by
  have heq := betaSeq_eq_last_of_step (a := a) (lam := lam) (n₀ := max n₀ N) (n := n) (by omega)
    fun j hj hjn ↦ hN j (le_of_max_le_right hj) hjn
  have hle := le_betaSeq (a := a) (lam := lam) (n₀ := max n₀ N) (k := k) (n := n)
    (Finset.mem_Ico.mpr ⟨max_le hkn₀ hkN, hkn⟩)
  rwa [heq] at hle

private lemma summable_exp_neg_div_betaSeq_of_bound {a : ℕ → ℝ} {C lam M : ℝ}
    (hC : 0 < C) (hM : 0 < M) (ha_pos : ∀ k, 0 < a k) {n₀ K₀ : ℕ}
    (hbound : ∀ m ≥ K₀, betaSeq a lam n₀ (n₀ + 1 + m) ≤ M * a (n₀ + m))
    (hsum_cmp : Summable (fun m : ℕ ↦ Real.exp (-(C / M) / a (n₀ + m)))) :
    Summable (fun m : ℕ ↦ Real.exp (-C / betaSeq a lam n₀ (n₀ + 1 + m))) := by
  refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun m ↦ Real.exp_le_exp.mpr ?_) ((summable_nat_add_iff K₀).mpr hsum_cmp))
  have hβ := betaSeq_pos (lam := lam) ha_pos (by omega : n₀ < n₀ + 1 + (m + K₀))
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (ha_pos _) hβ]
  exact (mul_le_mul_of_nonneg_left (hbound (m + K₀) (Nat.le_add_left K₀ m))
    (by positivity)).trans_eq (by field_simp [hM.ne'])

private lemma log_div_le_sum_one_div_succ (m n : ℕ) (hmn : m ≤ n) :
    Real.log (((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.Ico m n, ProbabilityTheory.polyStepSize 1 1 1 i := by
  have hterm : ∀ i : ℕ, Real.log (((i + 1 + 1 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ)) ≤
      ProbabilityTheory.polyStepSize 1 1 1 i := fun i ↦ by
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [show ((i + 1 + 1 : ℕ) : ℝ) = (i : ℝ) + 2 by push_cast; ring,
      show ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 by push_cast; ring, ← Real.log_div (by positivity)
      hi1.ne', ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
    have := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (i : ℝ) + 2) hi1)
    have : ((i : ℝ) + 2) / ((i : ℝ) + 1) - 1 = 1 / ((i : ℝ) + 1) := by field_simp [hi1.ne']; ring
    linarith
  have htel : ∑ i ∈ Finset.Ico m n,
      (Real.log (((i + 1 + 1 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))) =
      Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (((m + 1 : ℕ) : ℝ)) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih]; ring
  have hsum := Finset.sum_le_sum (s := Finset.Ico m n) fun i _ ↦ hterm i
  rwa [htel, ← Real.log_div (by positivity) (by positivity)] at hsum

private lemma polyStepSize_one_step_of_le {lam : ℝ} {N : ℕ} (hN : 1 / (lam - 1) ≤ (N : ℝ) + 1)
    (hlam : 1 < lam) {k : ℕ} (hk : N ≤ k) :
    Real.exp (-lam * ProbabilityTheory.polyStepSize 1 1 1 (k + 1)) *
      ProbabilityTheory.polyStepSize 1 1 1 k ≤ ProbabilityTheory.polyStepSize 1 1 1 (k + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  have hmul : 1 ≤ (lam - 1) * ((k : ℝ) + 1) := by
    calc 1 = (lam - 1) * (1 / (lam - 1)) := by field_simp [hlam1.ne']
      _ ≤ (lam - 1) * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left
          (hN.trans (by linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk])) hlam1.le
  have hexp1 : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
    rw [show ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 by field_simp [hk1.ne']; ring]
    exact Real.add_one_le_exp _
  have hexp2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ Real.exp (lam / ((k : ℝ) + 2)) :=
    hexp1.trans (Real.exp_le_exp.mpr ((div_le_div_iff₀ hk1 hk2).mpr (by linarith)))
  rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply, Real.rpow_one,
    Real.rpow_one]; push_cast
  rw [show Real.exp (-lam * (1 / ((k : ℝ) + 1 + 1))) = (Real.exp (lam / ((k : ℝ) + 2)))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  calc (Real.exp (lam / ((k : ℝ) + 2)))⁻¹ * (1 / ((k : ℝ) + 1))
      ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ * (1 / ((k : ℝ) + 1)) := by gcongr
    _ = 1 / ((k : ℝ) + 2) := by field_simp [hk1.ne', hk2.ne']

/-- In Lemma B.2 (`μ = 1`) with `1 < λ`, eventually `β_{n₀ + 1 + m} = a_{n₀ + m}`
for all `m : ℕ`. -/
theorem betaSeq_polyStepSize_one_eventually_eq {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ n₀ in atTop, ∀ m : ℕ,
      betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m) =
        ProbabilityTheory.polyStepSize 1 1 1 (n₀ + m) := by
  set N := Nat.ceil (1 / (lam - 1))
  filter_upwards [eventually_ge_atTop N] with n₀ hn₀ m
  simpa [show n₀ + 1 + m - 1 = n₀ + m by omega] using betaSeq_eq_last_of_step
    (a := ProbabilityTheory.polyStepSize 1 1 1) (lam := lam) (by omega : n₀ < n₀ + 1 + m)
    fun k hk _ ↦ polyStepSize_one_step_of_le ((Nat.le_ceil _).trans (by linarith)) hlam
      (hn₀.trans hk)

/-- Summability of `exp (-C / β_{n₀ + 1 + m})` for `μ = 1`, `1 < λ`, and every `n₀ : ℕ`. -/
theorem summable_exp_neg_div_betaSeq_one_of_one_lt {C lam : ℝ} (hC : 0 < C)
    (hlam : 1 < lam) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m))) := by
  let a := ProbabilityTheory.polyStepSize 1 1 1
  have ha_pos : ∀ k, 0 < a k := ProbabilityTheory.polyStepSize_pos one_pos one_pos
  have ha_le1 := (isStepAssump_polyStepSize zero_lt_one le_rfl).le_one
  set N := Nat.ceil (1 / (lam - 1))
  have hN : 1 / (lam - 1) ≤ (N : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  set M := max 1 (((N : ℝ) + 1) ^ lam)
  have hbound : ∀ m ≥ N, betaSeq a lam n₀ (n₀ + 1 + m) ≤ M * a (n₀ + m) := fun m hm ↦ by
    set n := n₀ + 1 + m
    refine betaSeq_le_of_forall (by omega : n₀ < n) fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    by_cases hkN : N ≤ k
    · have hle := betaSeq_tail_le_of_step (fun j hj _ ↦ polyStepSize_one_step_of_le hN hlam hj)
        hkN hk.1 hk.2
      rw [show n - 1 = n₀ + m by omega] at hle
      exact hle.trans (le_mul_of_one_le_left (ha_pos _).le (le_max_left _ _))
    · have hsum_ge : Real.log (((n + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.Ico (k + 1) n, a i := (log_div_le_sum_one_div_succ N n (by omega)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
          fun i _ _ ↦ (ha_pos i).le)
      have hexp_le : Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) ≤
          ((N + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ lam := by
        calc Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i)
            ≤ Real.exp (-lam * Real.log (((n + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ = (((n + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (-lam) := by
              rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
          _ = ((N + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ lam := by
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
              push_cast; rfl
      have hrpow_ge : ((n₀ + m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ lam :=
        (show ((n₀ + m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : _)).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ n + 1)) hlam.le))
      calc Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k
          ≤ ((N + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ lam * 1 :=
            mul_le_mul hexp_le (ha_le1 k) (ha_pos k).le (by positivity)
        _ = ((N : ℝ) + 1) ^ lam / ((n + 1 : ℕ) : ℝ) ^ lam := by
            rw [mul_one, Real.div_rpow (by positivity) (by positivity)]
        _ ≤ M / ((n₀ + m + 1 : ℕ) : ℝ) := by gcongr; exact le_max_right _ _
        _ = M * a (n₀ + m) := by
            dsimp [a]; rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]; push_cast; ring
  have hsum_cmp : Summable (fun m : ℕ ↦ Real.exp (-(C / M) / a (n₀ + m))) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos (-(C / M))).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))).mul_left
      (Real.exp (-(C / M) * ((n₀ + 1 : ℕ) : ℝ)))).congr fun m ↦ ?_
    dsimp [a]; rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one, one_div, div_inv_eq_mul,
      ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  exact summable_exp_neg_div_betaSeq_of_bound hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    ha_pos hbound hsum_cmp

/-- Lemma B.2 (lines 1597–1678, `μ = 1`, case `1 < λ`):
`∑' m, exp (-C / β_{n₀ + 1 + m}) = O(exp (-C n₀))`. -/
theorem sum_exp_neg_div_betaSeq_one_isBigO_of_one_lt {C lam : ℝ} (hC : 0 < C) (hlam : 1 < lam) :
    (fun n₀ : ℕ ↦ ∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m)))
      =O[atTop] fun n₀ : ℕ ↦ Real.exp (-C * (n₀ : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (1 / (1 - Real.exp (-C))) ?_
  filter_upwards [betaSeq_polyStepSize_one_eventually_eq hlam] with n₀ hn₀
  have htsum_eq : (∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m))) =
      Real.exp (-C * ((n₀ + 1 : ℕ) : ℝ)) * ∑' m : ℕ, (Real.exp (-C)) ^ m := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [hn₀ m, ProbabilityTheory.polyStepSize_apply, Real.rpow_one, one_div, div_inv_eq_mul,
      ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.exp_pos _).le, htsum_eq,
    tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)),
    ← div_eq_mul_inv, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

/-- In Lemma B.2 (`μ = 1`, `λ ≤ 1`), for all `n₀` and `m`, the supremum in `β_{n₀ + 1 + m}`
is attained at `k = n₀`. -/
theorem betaSeq_polyStepSize_one_eq_of_le_one {lam : ℝ} (hlam : lam ≤ 1) (n₀ m : ℕ) :
    betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m) =
      Real.exp (-lam * ∑ i ∈ Finset.Ico (n₀ + 1) (n₀ + 1 + m),
        ProbabilityTheory.polyStepSize 1 1 1 i) *
        ProbabilityTheory.polyStepSize 1 1 1 n₀ := by
  let a := ProbabilityTheory.polyStepSize 1 1 1
  let n := n₀ + 1 + m
  let g : ℕ → ℝ := fun k ↦ Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k
  have hstep : ∀ k : ℕ, a (k + 1) ≤ Real.exp (-lam * a (k + 1)) * a k := fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1' : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hexp_inv : Real.exp (1 / ((k : ℝ) + 2)) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      have h1 := Real.one_sub_le_exp_neg (1 / ((k : ℝ) + 2)); rw [Real.exp_neg] at h1
      have h2 := inv_anti₀ (by rw [sub_pos, div_lt_one hk2]; linarith) h1; rw [inv_inv] at h2
      have hs : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        field_simp [hk2.ne']; ring
      exact h2.trans_eq ((congrArg Inv.inv hs).trans (inv_div _ _))
    have hexp_lam := (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hlam hk2.le)).trans hexp_inv
    dsimp [a]; rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply,
      Real.rpow_one, Real.rpow_one, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
      show -lam * (1 / ((k : ℝ) + 2)) = -(lam / ((k : ℝ) + 2)) by ring, Real.exp_neg]
    calc 1 / ((k : ℝ) + 2) = (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ * (1 / ((k : ℝ) + 1)) := by
          field_simp [hk1.ne', hk2.ne', hk1']
      _ ≤ (Real.exp (lam / ((k : ℝ) + 2)))⁻¹ * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) hexp_lam) (by positivity)
  have hanti : ∀ k ∈ Finset.Ico n₀ n, g k ≤ g n₀ := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hk_le : ∀ j, n₀ ≤ j → j < n → g j ≤ g n₀ := fun j hj ↦ by
      induction j, hj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k _ ih =>
        intro hk1_lt; refine le_trans ?_ (ih (Nat.lt_of_succ_lt hk1_lt)); dsimp [g]
        rw [Finset.sum_eq_sum_Ico_succ_bot hk1_lt, mul_add, Real.exp_add, mul_assoc,
          show k + 1 + 1 = k + 2 by omega, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hstep k) (Real.exp_pos _).le
    exact hk_le k hk.1 hk.2
  exact le_antisymm (betaSeq_le_of_forall (by omega : n₀ < n) hanti)
    (le_betaSeq (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))

private lemma polyStepSize_one_ratio_le_two {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (n₀ : ℕ) : (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ^ lam ≤ 2 := by
  have h1 : ((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  exact (Real.rpow_le_rpow (by positivity) h1 hlam0.le).trans
    ((Real.rpow_le_rpow_of_exponent_le one_le_two hlam1).trans_eq (Real.rpow_one 2))

private lemma betaSeq_polyStepSize_one_le_ratio {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (n₀ m : ℕ) :
    betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m) ≤
      (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ^ lam /
        (((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam * ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam)) := by
  rw [betaSeq_polyStepSize_one_eq_of_le_one hlam1 n₀ m]
  have hsum := log_div_le_sum_one_div_succ (n₀ + 1) (n₀ + 1 + m) (by omega)
  rw [show n₀ + 1 + 1 = n₀ + 2 by omega] at hsum
  have hexp_le : Real.exp (-lam * ∑ i ∈ Finset.Ico (n₀ + 1) (n₀ + 1 + m),
      ProbabilityTheory.polyStepSize 1 1 1 i) ≤
      (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 + m + 1 : ℕ) : ℝ)) ^ lam := by
    calc Real.exp (-lam * ∑ i ∈ Finset.Ico (n₀ + 1) (n₀ + 1 + m),
            ProbabilityTheory.polyStepSize 1 1 1 i)
        ≤ Real.exp (-lam * Real.log (((n₀ + 1 + m + 1 : ℕ) : ℝ) / ((n₀ + 2 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = (((n₀ + 1 + m + 1 : ℕ) : ℝ) / ((n₀ + 2 : ℕ) : ℝ)) ^ (-lam) := by
          rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ = (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 + m + 1 : ℕ) : ℝ)) ^ lam := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have ha0 : ProbabilityTheory.polyStepSize 1 1 1 n₀ =
      1 / (((n₀ + 1 : ℕ) : ℝ) ^ lam * ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam)) := by
    rw [ProbabilityTheory.polyStepSize_apply, Real.rpow_one,
      ← Real.rpow_add (by positivity : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ)), add_sub_cancel,
      Real.rpow_one]; push_cast; rfl
  refine (mul_le_mul hexp_le ha0.le
    (ProbabilityTheory.polyStepSize_pos one_pos one_pos n₀).le (by positivity)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity)]
  have : ((n₀ + 1 : ℕ) : ℝ) ^ lam ≠ 0 := by positivity
  have : ((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam ≠ 0 := by positivity
  have : ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam) ≠ 0 := by positivity
  field_simp

/-- In Lemma B.2 (`μ = 1`, `0 < λ ≤ 1`), for all `n₀ ≥ 1` and `m : ℕ`,
`β_{n₀ + 1 + m} ≤ 2 / ((n₀ + 1 + m + 1) ^ λ * n₀ ^ (1 - λ))`. -/
theorem betaSeq_polyStepSize_one_le_of_le_one {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (m : ℕ) :
    betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m) ≤
      2 / (((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam * (n₀ : ℝ) ^ (1 - lam)) := by
  refine (betaSeq_polyStepSize_one_le_ratio hlam0 hlam1 n₀ m).trans ?_
  have := polyStepSize_one_ratio_le_two hlam0 hlam1 n₀
  have : (n₀ : ℝ) ^ (1 - lam) ≤ ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) (sub_nonneg.mpr hlam1)
  have : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  gcongr

/-- Summability of `exp (-C / β_{n₀ + 1 + m})` for `μ = 1`, `0 < λ ≤ 1`, and every `n₀ : ℕ`. -/
theorem summable_exp_neg_div_betaSeq_one_of_le_one {C lam : ℝ} (hC : 0 < C)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m))) := by
  let a := ProbabilityTheory.polyStepSize 1 1 1
  have ha_pos : ∀ k, 0 < a k := ProbabilityTheory.polyStepSize_pos one_pos one_pos
  set c := (C / 2) * ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ Real.exp_le_exp.mpr ?_)
    (summable_exp_neg_mul_rpow_shift (by positivity : 0 < c) hlam0 hlam1 (n₀ + 1))
  have hrat2 := polyStepSize_one_ratio_le_two hlam0 hlam1 n₀
  have hβ_pos := betaSeq_pos (lam := lam) ha_pos (by omega : n₀ < n₀ + 1 + m)
  have hβ_le : betaSeq a lam n₀ (n₀ + 1 + m) ≤
      2 / (((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam * ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam)) :=
    (betaSeq_polyStepSize_one_le_ratio hlam0 hlam1 n₀ m).trans (by gcongr)
  rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hβ_pos,
    show n₀ + 1 + m + 1 = (n₀ + 1) + m + 1 by omega]
  calc c * (((n₀ + 1) + m + 1 : ℕ) : ℝ) ^ lam * betaSeq a lam n₀ (n₀ + 1 + m)
      ≤ c * (((n₀ + 1) + m + 1 : ℕ) : ℝ) ^ lam *
          (2 / ((((n₀ + 1) + m + 1 : ℕ) : ℝ) ^ lam * ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam))) := by gcongr
    _ = C := by
        dsimp [c]; have : (((n₀ + 1) + m + 1 : ℕ) : ℝ) ^ lam ≠ 0 := by positivity
        have : ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam) ≠ 0 := by positivity
        field_simp

private lemma tsum_exp_neg_div_betaSeq_one_le_of_ratio {C C' lam : ℝ} (hC' : 0 < C')
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (h_thr : 2 * (1 - lam) / (C' * lam) ≤ (n₀ : ℝ))
    (h_ratio : (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ^ lam ≤ C / C') :
    ∑' m : ℕ,
        Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m)) ≤
      (2 / (C' * lam)) * Real.exp (-C' * (n₀ : ℝ)) := by
  let a := ProbabilityTheory.polyStepSize 1 1 1
  have ha_pos : ∀ k, 0 < a k := ProbabilityTheory.polyStepSize_pos one_pos one_pos
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  set c := C' * (n₀ : ℝ) ^ (1 - lam)
  have hM₀ : max 1 ((2 * (1 - lam) / (c * lam)) ^ (1 / lam)) ≤ (n₀ : ℝ) := by
    refine max_le (by exact_mod_cast hn₀) ?_
    have hA_nn : 0 ≤ 2 * (1 - lam) / (c * lam) := div_nonneg (by linarith) (by positivity)
    have hA_le : 2 * (1 - lam) / (c * lam) ≤ (n₀ : ℝ) ^ lam := by
      have h1 : (2 * (1 - lam) / (c * lam)) * (n₀ : ℝ) ^ (1 - lam) =
          2 * (1 - lam) / (C' * lam) := by
        dsimp [c]; have hp : (n₀ : ℝ) ^ (1 - lam) ≠ 0 := by positivity
        field_simp
      have h2 : (n₀ : ℝ) ^ lam * (n₀ : ℝ) ^ (1 - lam) = (n₀ : ℝ) := by
        rw [← Real.rpow_add hn₀_pos, add_sub_cancel, Real.rpow_one]
      exact le_of_mul_le_mul_right (by rw [h1, h2]; exact h_thr) (Real.rpow_pos_of_pos hn₀_pos _)
    exact (Real.rpow_le_rpow hA_nn hA_le (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hn₀_pos.le, mul_one_div_cancel hlam0.ne', Real.rpow_one])
  have hftc := summable_and_tsum_exp_neg_mul_rpow_le (by positivity : 0 < c) hlam0 hlam1 hM₀
  have hC : 0 < C := lt_of_lt_of_le hC' ((one_mul C').symm.trans_le ((le_div_iff₀ hC').mp
    ((show (1 : ℝ) ≤ (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ^ lam by
      simpa using Real.rpow_le_rpow zero_le_one ((one_le_div (by positivity)).mpr
        (by exact_mod_cast Nat.le_succ (n₀ + 1))) hlam0.le).trans h_ratio)))
  have hpw : ∀ m : ℕ, Real.exp (-C / betaSeq a lam n₀ (n₀ + 1 + m)) ≤
      Real.exp (-c * ((n₀ : ℝ) + (m : ℝ) + 1) ^ lam) := fun m ↦ by
    have hβ_pos := betaSeq_pos (lam := lam) ha_pos (by omega : n₀ < n₀ + 1 + m)
    have hden_le : (n₀ : ℝ) ^ (1 - lam) ≤ ((n₀ + 1 : ℕ) : ℝ) ^ (1 - lam) :=
      Real.rpow_le_rpow hn₀_pos.le (by push_cast; linarith) (sub_nonneg.mpr hlam1)
    have hβ_le : betaSeq a lam n₀ (n₀ + 1 + m) ≤
        (C / C') / (((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam * (n₀ : ℝ) ^ (1 - lam)) :=
      (betaSeq_polyStepSize_one_le_ratio hlam0 hlam1 n₀ m).trans (by gcongr)
    have hrpow : ((n₀ : ℝ) + (m : ℝ) + 1) ^ lam ≤ ((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam :=
      Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hlam0.le
    refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hβ_pos]
    calc c * ((n₀ : ℝ) + (m : ℝ) + 1) ^ lam * betaSeq a lam n₀ (n₀ + 1 + m)
        ≤ c * ((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam *
            ((C / C') / (((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam * (n₀ : ℝ) ^ (1 - lam))) := by gcongr
      _ = C := by
          dsimp [c]; have : ((n₀ + 1 + m + 1 : ℕ) : ℝ) ^ lam ≠ 0 := by positivity
          have : (n₀ : ℝ) ^ (1 - lam) ≠ 0 := by positivity
          field_simp [hC'.ne']
  calc ∑' m : ℕ, Real.exp (-C / betaSeq a lam n₀ (n₀ + 1 + m))
      ≤ ∑' m : ℕ, Real.exp (-c * ((n₀ : ℝ) + (m : ℝ) + 1) ^ lam) :=
        (summable_exp_neg_div_betaSeq_one_of_le_one hC hlam0 hlam1 n₀).tsum_le_tsum hpw hftc.1
    _ ≤ (2 / (c * lam)) * (n₀ : ℝ) ^ (1 - lam) * Real.exp (-c * (n₀ : ℝ) ^ lam) := hftc.2
    _ = (2 / (C' * lam)) * Real.exp (-C' * (n₀ : ℝ)) := by
        have hc_eq : (2 / (c * lam)) * (n₀ : ℝ) ^ (1 - lam) = 2 / (C' * lam) := by
          dsimp [c]; have hp : (n₀ : ℝ) ^ (1 - lam) ≠ 0 := by positivity
          field_simp
        have he_eq : c * (n₀ : ℝ) ^ lam = C' * (n₀ : ℝ) := by
          dsimp [c]; rw [mul_assoc, ← Real.rpow_add hn₀_pos, sub_add_cancel, Real.rpow_one]
        rw [neg_mul, he_eq, ← neg_mul, hc_eq]

/-- Remark B.1 (lines 1611–1613): when `μ = 1` and `0 < λ ≤ 1`, for every `0 < C' < C`,
`∑' m, exp (-C / β_{n₀ + 1 + m}) = O(exp (-C' n₀))`. -/
theorem sum_exp_neg_div_betaSeq_one_isBigO_of_lt {C C' lam : ℝ} (hC' : 0 < C') (hC'C : C' < C)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (fun n₀ : ℕ ↦ ∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m)))
      =O[atTop] fun n₀ : ℕ ↦ Real.exp (-C' * (n₀ : ℝ)) := by
  have hgap : 0 < C / C' - 1 := sub_pos.mpr ((one_lt_div hC').mpr hC'C)
  set N₁ := max 1 (max (Nat.ceil (2 * (1 - lam) / (C' * lam))) (Nat.ceil (1 / (C / C' - 1))))
  refine Asymptotics.IsBigO.of_bound (2 / (C' * lam)) ?_
  filter_upwards [eventually_ge_atTop N₁] with n₀ hn₀
  have h_thr : 2 * (1 - lam) / (C' * lam) ≤ (n₀ : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hn₀))
  have h_inv : 1 / (C / C' - 1) ≤ (n₀ : ℝ) + 1 := (Nat.le_ceil _).trans (by
    have := Nat.cast_le (α := ℝ).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hn₀)
    linarith)
  have h_ratio : (((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) ^ lam ≤ C / C' := by
    have h1 : ((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) ≤ C / C' := by
      have hdiv := (one_div_le (by positivity : (0 : ℝ) < (n₀ : ℝ) + 1) hgap).mpr h_inv
      have heq : ((n₀ + 2 : ℕ) : ℝ) / ((n₀ + 1 : ℕ) : ℝ) = 1 + 1 / ((n₀ : ℝ) + 1) := by
        have hne : (n₀ : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp; ring
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr
      (by push_cast; linarith)) hlam1).trans ((Real.rpow_one _).symm ▸ h1)
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact tsum_exp_neg_div_betaSeq_one_le_of_ratio hC' hlam0 hlam1 ((le_max_left _ _).trans hn₀)
    h_thr h_ratio

/-- Lemma B.2 (lines 1597–1678, `μ = 1`, case `0 < λ ≤ 1`):
`∑' m, exp (-C / β_{n₀ + 1 + m}) = O(exp (-(C / 2) n₀))`. -/
theorem sum_exp_neg_div_betaSeq_one_isBigO_of_le_one {C lam : ℝ} (hC : 0 < C)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (fun n₀ : ℕ ↦ ∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m)))
      =O[atTop] fun n₀ : ℕ ↦ Real.exp (-(C / 2) * (n₀ : ℝ)) :=
  sum_exp_neg_div_betaSeq_one_isBigO_of_lt (half_pos hC) (half_lt_self hC) hlam0 hlam1

/-- Summability of `exp (-C / β_{n₀ + 1 + m})` for `μ = 1`, every `0 < λ`, and every `n₀ : ℕ`. -/
theorem summable_exp_neg_div_betaSeq_one {C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m))) := by
  rcases le_or_gt lam 1 with hlam1 | hlam1
  · exact summable_exp_neg_div_betaSeq_one_of_le_one hC hlam0 hlam1 n₀
  · exact summable_exp_neg_div_betaSeq_one_of_one_lt hC hlam1 n₀

/-- Combined Lemma B.2 (lines 1597–1678) for `a n = 1 / (n + 1)` and `0 < λ`. -/
theorem sum_exp_neg_div_betaSeq_one_isBigO {C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) :
    (fun n₀ : ℕ ↦ ∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 1) lam n₀ (n₀ + 1 + m)))
      =O[atTop] fun n₀ : ℕ ↦
        if 1 < lam then Real.exp (-C * (n₀ : ℝ)) else Real.exp (-(C / 2) * (n₀ : ℝ)) := by
  by_cases hlam1 : 1 < lam
  · simpa [hlam1] using sum_exp_neg_div_betaSeq_one_isBigO_of_one_lt hC hlam1
  · simpa [hlam1] using sum_exp_neg_div_betaSeq_one_isBigO_of_le_one hC hlam0 (not_lt.mp hlam1)

end HarmonicBetaSeq

/-! ### 5. Lemma B.3 (lines 1680–1711): Subharmonic Step Sizes `μ ∈ (0, 1)` -/

section SubharmonicBetaSeq

private lemma polyStepSize_step_of_lt_one_exists {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) :
    ∃ N : ℕ, ∀ k ≥ N,
      Real.exp (-lam * ProbabilityTheory.polyStepSize 1 1 μ (k + 1)) *
        ProbabilityTheory.polyStepSize 1 1 μ k ≤
          ProbabilityTheory.polyStepSize 1 1 μ (k + 1) := by
  have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - μ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hμ1)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (μ * (2 : ℝ) ^ μ / lam))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hmul : μ * (2 : ℝ) ^ μ ≤ lam * ((k : ℝ) + 1) ^ (1 - μ) := (div_le_iff₀' hlam).mp (hN k hk)
  have hpow2 : ((k : ℝ) + 2) ^ μ ≤ (2 : ℝ) ^ μ * ((k : ℝ) + 1) ^ μ := by
    rw [← Real.mul_rpow zero_le_two hk1.le]; exact Real.rpow_le_rpow hk2.le (by linarith) hμ0.le
  have hnum_le : μ * ((k : ℝ) + 2) ^ μ ≤ lam * ((k : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left hpow2 hμ0.le).trans (by
      rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hk1.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hk1, sub_add_cancel, Real.rpow_one]))
  have hexp1 : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
    rw [show ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 by field_simp [hk1.ne']; ring]
    exact Real.add_one_le_exp _
  have hexpμ : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ μ ≤ Real.exp (μ / ((k : ℝ) + 1)) :=
    (Real.rpow_le_rpow (by positivity) hexp1 hμ0.le).trans_eq
      (by rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf)
  have hexp2 : ((k : ℝ) + 2) ^ μ / ((k : ℝ) + 1) ^ μ ≤ Real.exp (lam / ((k : ℝ) + 2) ^ μ) := by
    rw [← Real.div_rpow hk2.le hk1.le]
    exact hexpμ.trans (Real.exp_le_exp.mpr ((div_le_div_iff₀ hk1 (Real.rpow_pos_of_pos hk2 μ)).mpr
      hnum_le))
  rw [ProbabilityTheory.polyStepSize_apply, ProbabilityTheory.polyStepSize_apply,
    show (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 by push_cast; ring,
    show -lam * (1 / ((k : ℝ) + 2) ^ μ) = -(lam / ((k : ℝ) + 2) ^ μ) by ring, Real.exp_neg]
  have : ((k : ℝ) + 1) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hk1 μ).ne'
  have : ((k : ℝ) + 2) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hk2 μ).ne'
  calc (Real.exp (lam / ((k : ℝ) + 2) ^ μ))⁻¹ * (1 / ((k : ℝ) + 1) ^ μ)
      ≤ (((k : ℝ) + 2) ^ μ / ((k : ℝ) + 1) ^ μ)⁻¹ * (1 / ((k : ℝ) + 1) ^ μ) := by gcongr
    _ = 1 / ((k : ℝ) + 2) ^ μ := by field_simp

/-- For `μ ∈ (0, 1)` and `λ > 0`, eventually `β_{n₀ + 1 + m} = a_{n₀ + m}` for all `m : ℕ`. -/
theorem betaSeq_polyStepSize_eventually_eq {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) :
    ∀ᶠ n₀ in atTop, ∀ m : ℕ,
      betaSeq (ProbabilityTheory.polyStepSize 1 1 μ) lam n₀ (n₀ + 1 + m) =
        ProbabilityTheory.polyStepSize 1 1 μ (n₀ + m) := by
  obtain ⟨N, hN⟩ := polyStepSize_step_of_lt_one_exists hμ0 hμ1 hlam
  filter_upwards [eventually_ge_atTop N] with n₀ hn₀ m
  simpa [show n₀ + 1 + m - 1 = n₀ + m by omega] using betaSeq_eq_last_of_step
    (a := ProbabilityTheory.polyStepSize 1 1 μ) (lam := lam) (by omega : n₀ < n₀ + 1 + m)
    fun k hk _ ↦ hN k (hn₀.trans hk)

/-- Summability of `exp (-C / β_{n₀ + 1 + m})` for `μ ∈ (0, 1)`, `λ > 0`, and every `n₀ : ℕ`. -/
theorem summable_exp_neg_div_betaSeq_of_lt_one {C μ lam : ℝ} (hC : 0 < C) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hlam : 0 < lam) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 μ) lam n₀ (n₀ + 1 + m))) := by
  let a := ProbabilityTheory.polyStepSize 1 1 μ
  have ha_pos : ∀ k, 0 < a k := ProbabilityTheory.polyStepSize_pos one_pos one_pos
  have ha_le1 := (isStepAssump_polyStepSize hμ0 hμ1.le).le_one
  have ha_anti : Antitone a := ProbabilityTheory.polyStepSize_antitone zero_le_one one_pos hμ0.le
  obtain ⟨N, hN⟩ := polyStepSize_step_of_lt_one_exists hμ0 hμ1 hlam
  set K := Nat.ceil (1 / (1 - μ))
  have hK_ge : μ ≤ (K : ℝ) * (1 - μ) := by
    have := (div_le_iff₀ (sub_pos.mpr hμ1)).mp (Nat.le_ceil (1 / (1 - μ))); linarith
  set M := max 1 ((K.factorial : ℝ) / (lam / 2) ^ K)
  have hbound : ∀ m ≥ 2 * N, betaSeq a lam n₀ (n₀ + 1 + m) ≤ M * a (n₀ + m) := fun m hm ↦ by
    set n := n₀ + 1 + m
    refine betaSeq_le_of_forall (by omega : n₀ < n) fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    by_cases hkN : N ≤ k
    · have hle := betaSeq_tail_le_of_step (fun j hj _ ↦ hN j hj) hkN hk.1 hk.2
      rw [show n - 1 = n₀ + m by omega] at hle
      exact hle.trans (le_mul_of_one_le_left (ha_pos _).le (le_max_left _ _))
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsum_ge : (1 / 2) * (n : ℝ) ^ (1 - μ) ≤ ∑ i ∈ Finset.Ico (k + 1) n, a i := by
        calc (1 / 2) * (n : ℝ) ^ (1 - μ)
            = ((n : ℝ) / 2) / (n : ℝ) ^ μ := by rw [Real.rpow_sub hn_pos, Real.rpow_one]; ring
          _ ≤ ((n - N : ℕ) : ℝ) / (n : ℝ) ^ μ := by
              have h2r : (n : ℝ) ≤ 2 * ((n - N : ℕ) : ℝ) := by
                exact_mod_cast (by omega : n ≤ 2 * (n - N))
              gcongr; linarith
          _ = ∑ _i ∈ Finset.Ico N n, a (n₀ + m) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; dsimp [a]
              rw [ProbabilityTheory.polyStepSize_apply]
              push_cast [show n = n₀ + 1 + m from rfl]; ring_nf
          _ ≤ ∑ i ∈ Finset.Ico N n, a i := Finset.sum_le_sum fun i hi ↦
              ha_anti (by rw [Finset.mem_Ico] at hi; omega)
          _ ≤ ∑ i ∈ Finset.Ico (k + 1) n, a i := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_left (by omega)) fun i _ _ ↦ (ha_pos i).le
      set x := (lam / 2) * (n : ℝ) ^ (1 - μ)
      have hx_pos : 0 < x := by positivity
      have hexp_bound : Real.exp (-x) ≤ (K.factorial : ℝ) / x ^ K := by
        have hpow := Real.pow_div_factorial_le_exp x hx_pos.le K
        rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos K), inv_mul_eq_div,
          div_le_iff₀ (Real.exp_pos _)]
        exact ((div_le_iff₀ (by positivity)).mp hpow).trans_eq (mul_comm _ _)
      have hfac_le : (K.factorial : ℝ) / x ^ K ≤ M * a (n₀ + m) := by
        have hxK : x ^ K = (lam / 2) ^ K * (n : ℝ) ^ ((K : ℝ) * (1 - μ)) := by
          dsimp [x]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - μ)) K,
            ← Real.rpow_mul hn_pos.le, mul_comm (1 - μ) (K : ℝ)]
        have : (n : ℝ) ^ μ ≤ (n : ℝ) ^ ((K : ℝ) * (1 - μ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hK_ge
        calc (K.factorial : ℝ) / x ^ K
            = ((K.factorial : ℝ) / (lam / 2) ^ K) / (n : ℝ) ^ ((K : ℝ) * (1 - μ)) := by
              rw [hxK, div_div]
          _ ≤ M / (n : ℝ) ^ μ := by gcongr; exact le_max_right _ _
          _ = M * a (n₀ + m) := by
              dsimp [a]; rw [ProbabilityTheory.polyStepSize_apply]
              push_cast [show n = n₀ + 1 + m from rfl]; ring_nf
      calc Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k
          ≤ Real.exp (-x) * 1 := mul_le_mul (Real.exp_le_exp.mpr (by dsimp [x]; nlinarith))
              (ha_le1 k) (ha_pos k).le (by positivity)
        _ ≤ M * a (n₀ + m) := by rw [mul_one]; exact hexp_bound.trans hfac_le
  have hsum_cmp : Summable (fun m : ℕ ↦ Real.exp (-(C / M) / a (n₀ + m))) :=
    (summable_exp_neg_mul_rpow_shift (by positivity : 0 < C / M) hμ0 hμ1.le n₀).congr fun m ↦ by
      dsimp [a]; rw [ProbabilityTheory.polyStepSize_apply, one_div, div_inv_eq_mul,
        show ((n₀ + m : ℕ) : ℝ) + 1 = ((n₀ + m + 1 : ℕ) : ℝ) by push_cast; ring, neg_mul]
  exact summable_exp_neg_div_betaSeq_of_bound hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    ha_pos hbound hsum_cmp

/-- Combined summability of `exp (-C / β_{n₀ + 1 + m})` for all `μ ∈ (0, 1]`, `λ > 0`,
and every `n₀ : ℕ`. -/
theorem summable_exp_neg_div_betaSeq {C μ lam : ℝ} (hC : 0 < C) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam : 0 < lam) (n₀ : ℕ) :
    Summable (fun m : ℕ ↦
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 μ) lam n₀ (n₀ + 1 + m))) := by
  rcases eq_or_lt_of_le hμ1 with rfl | hμ_lt
  · exact summable_exp_neg_div_betaSeq_one hC hlam n₀
  · exact summable_exp_neg_div_betaSeq_of_lt_one hC hμ0 hμ_lt hlam n₀

/-- Sharp Lemma B.3 (lines 1680–1711) for `μ ∈ (0, 1)` and `λ > 0`:
`∑' m, exp (-C / β_{n₀ + 1 + m}) = O(n₀ ^ (1 - μ) * exp (-C * n₀ ^ μ))`. -/
theorem sum_exp_neg_div_betaSeq_isBigO_rpow {C μ lam : ℝ} (hC : 0 < C) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hlam : 0 < lam) :
    (fun n₀ : ℕ ↦ ∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 μ) lam n₀ (n₀ + 1 + m)))
      =O[atTop] fun n₀ : ℕ ↦ (n₀ : ℝ) ^ (1 - μ) * Real.exp (-C * (n₀ : ℝ) ^ μ) := by
  set N₀ := Nat.ceil (max 1 ((2 * (1 - μ) / (C * μ)) ^ (1 / μ)))
  refine Asymptotics.IsBigO.of_bound (2 / (C * μ)) ?_
  filter_upwards [betaSeq_polyStepSize_eventually_eq hμ0 hμ1 hlam,
    eventually_ge_atTop N₀] with n₀ hn₀ hge
  have hftc := (summable_and_tsum_exp_neg_mul_rpow_le hC hμ0 hμ1.le
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hge))).2
  have heq : (∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 μ) lam n₀ (n₀ + 1 + m))) =
      ∑' m : ℕ, Real.exp (-C * ((n₀ : ℝ) + (m : ℝ) + 1) ^ μ) := tsum_congr fun m ↦ by
    rw [hn₀ m, ProbabilityTheory.polyStepSize_apply, one_div, div_inv_eq_mul,
      show ((n₀ + m : ℕ) : ℝ) + 1 = (n₀ : ℝ) + (m : ℝ) + 1 by push_cast; ring, neg_mul]
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le), heq]
  exact hftc.trans_eq (mul_assoc _ _ _)

/-- Lemma B.3 (lines 1680–1711) for `μ ∈ (0, 1)` and `λ > 0`:
`∑' m, exp (-C / β_{n₀ + 1 + m}) = O(n₀ ^ (1 - μ) * exp (-C * (n₀ - 1) ^ μ))`. -/
theorem sum_exp_neg_div_betaSeq_isBigO {C μ lam : ℝ} (hC : 0 < C) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hlam : 0 < lam) :
    (fun n₀ : ℕ ↦ ∑' m : ℕ,
      Real.exp (-C / betaSeq (ProbabilityTheory.polyStepSize 1 1 μ) lam n₀ (n₀ + 1 + m)))
      =O[atTop] fun n₀ : ℕ ↦
        (n₀ : ℝ) ^ (1 - μ) * Real.exp (-C * ((n₀ - 1 : ℕ) : ℝ) ^ μ) := by
  refine (sum_exp_neg_div_betaSeq_isBigO_rpow hC hμ0 hμ1 hlam).trans
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n₀ ↦ ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le),
    one_mul]
  have := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) (n₀ - 1))
    (Nat.cast_le.mpr (Nat.sub_le n₀ 1)) hμ0.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end SubharmonicBetaSeq

/-! ### 6. Theorem 1.2 (lines 272–285) -/

section OrderEstimateTheorem

private lemma exp_neg_mul_isBigO_half_rpow {c C : ℝ} (hC : 0 < C) (hCc : C ≤ c) :
    (fun n₀ : ℕ ↦ Real.exp (-c * (n₀ : ℝ)))
      =O[atTop] fun n₀ : ℕ ↦
        (n₀ : ℝ) ^ (1 - (1 : ℝ) / 2) * Real.exp (-C * (n₀ : ℝ) ^ ((1 : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
  have hn₁ : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le), one_mul]
  have h2 : (n₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ (n₀ : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hrp : 0 ≤ (n₀ : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hn₁ (by norm_num)))

variable {d : ℕ} [NeZero d] {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV : Set (EuclideanSpace ℝ (Fin d))} {r lam' κ Ktilde : ℝ}
  {c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ} {uL : ℝ}
  (hA1 : IsDriftAssump h xStar) (hr : 0 < r) (hdomV : IsOpen domV) (hxStar : xStar ∈ domV)
  (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
  (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
  (hK_comp : IsCompact (lyapunovSublevel V domV r))
  (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
  (hexp : ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t))
  (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hc₁_pos : ∀ y, 0 < c₁ y) (hc₂_pos : ∀ y, 0 < c₂ y)

include hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hlam' hκ0 hκ1 hKtilde hexp hc₁ hc₂ hc₁_pos hc₂_pos

/-- **Theorem 1.2** (lines 272–285): for polynomial step sizes
`a n = 1 / (n + 1) ^ μ` (`μ ∈ (0, 1]`), fixing all other parameters and treating `n₀` as the
variable, `1 - P[|x_{n₀} ∈ B]{∀ t ≥ t_{n₀} + T + 1, ‖x̄(t) - x*‖ ≤ ε} =
O(n₀^{1 - μ/2} exp(-C n₀^{μ/2}))` for some `C > 0`. -/
theorem orderEstimate_conc_bound :
    ∃ g₁ : ℝ → ℝ, (g₁ =O[𝓝[>] (0 : ℝ)] fun t ↦ Real.log (1 / t)) ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ},
        IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ _} {μ : ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          0 < μ → μ ≤ 1 →
          IsNoiseAssump P ℱ x M c₁ c₂ uL →
          IsSARecursion h (ProbabilityTheory.polyStepSize 1 1 μ) x M →
          ∀ {T : ℝ}, g₁ ε ≤ T →
            (∀ᶠ n₀ in atTop, P {ω | x n₀ ω ∈ B} ≠ 0) →
            ∃ C > (0 : ℝ),
              (fun n₀ : ℕ ↦ 1 - (P[|{ω | x n₀ ω ∈ B}]).real
                {ω | ∀ t ≥ ProbabilityTheory.stepClock
                    (ProbabilityTheory.polyStepSize 1 1 μ) n₀ + T + 1,
                  ‖ProbabilityTheory.interpolatedPath
                      (ProbabilityTheory.polyStepSize 1 1 μ) (fun j ↦ x j ω) t -
                    xStar‖ ≤ ε})
                =O[atTop] fun n₀ : ℕ ↦
                  (n₀ : ℝ) ^ (1 - μ / 2) * Real.exp (-C * (n₀ : ℝ) ^ (μ / 2)) := by
  obtain ⟨g₁, g₂, C₁, hC₁, C₂, hC₂, hg₁, _, hmain⟩ :=
    mainResult_conc_bound (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hlam' hκ0 hκ1
      hKtilde hexp hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨g₁, hg₁, fun {B r₀ ε ε₀} hA4 {Ω _} {P} _ {ℱ μ x M} hμ0 hμ1 hA3 hrec {T} hT hE₀ ↦ ?_⟩
  let a := ProbabilityTheory.polyStepSize 1 1 μ
  let lam := decayRateLambda Ktilde lam' κ
  have ha : IsStepAssump a := isStepAssump_polyStepSize hμ0 hμ1
  have hlam : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  have hε : 0 < ε := hA4.eps_pos
  set c₁' := C₂ * √ε
  set c₂' := C₂ * (if ε ≤ 1 then ε ^ 2 else ε)
  have hc₁' : 0 < c₁' := by positivity
  have hc₂' : 0 < c₂' := mul_pos hC₂ (by split_ifs <;> positivity)
  set C := min c₁' (c₂' / 2)
  have hC : 0 < C := lt_min hc₁' (half_pos hc₂')
  refine ⟨C, hC, ?_⟩
  let target : ℕ → ℝ := fun n₀ ↦ (n₀ : ℝ) ^ (1 - μ / 2) * Real.exp (-C * (n₀ : ℝ) ^ (μ / 2))
  let S₁ : ℕ → ℝ := fun n₀ ↦ ∑' m : ℕ, C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m)))
  let S₂ : ℕ → ℝ := fun n₀ ↦
    ∑' m : ℕ, C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) / betaSeq a lam n₀ (n₀ + 1 + m))
  have htarget_nn : ∀ n₀ : ℕ, 0 ≤ target n₀ := fun n₀ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  have hS₁_eq : S₁ = fun n₀ ↦ C₁ * ∑' m : ℕ, Real.exp (-c₁' / Real.sqrt (a (n₀ + m))) := by
    ext n₀; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; dsimp [c₁']; rw [neg_mul]
  have hS₂_eq : S₂ = fun n₀ ↦ C₁ * ∑' m : ℕ, Real.exp (-c₂' / betaSeq a lam n₀ (n₀ + 1 + m)) := by
    ext n₀; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; dsimp [c₂']; rw [neg_mul]
  have hS₁_bigO : S₁ =O[atTop] target := by
    rw [hS₁_eq]
    refine ((sum_exp_neg_div_sqrt_polyStepSize_isBigO hc₁' hμ0 hμ1).const_mul_left C₁).trans
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n₀ ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.exp_pos _).le), Real.norm_of_nonneg (htarget_nn n₀), one_mul]
    have := min_le_left c₁' (c₂' / 2)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n₀) (μ / 2)]))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS₂_bigO : S₂ =O[atTop] target := by
    rw [hS₂_eq]; rcases eq_or_lt_of_le hμ1 with rfl | hμ_lt
    · by_cases hlam_gt : 1 < lam
      · exact ((sum_exp_neg_div_betaSeq_one_isBigO_of_one_lt hc₂' hlam_gt).const_mul_left C₁).trans
          (exp_neg_mul_isBigO_half_rpow hC ((min_le_right _ _).trans (by linarith)))
      · exact ((sum_exp_neg_div_betaSeq_one_isBigO_of_le_one hc₂' hlam
          (not_lt.mp hlam_gt)).const_mul_left C₁).trans
          (exp_neg_mul_isBigO_half_rpow hC (min_le_right _ _))
    · refine ((sum_exp_neg_div_betaSeq_isBigO_rpow hc₂' hμ0 hμ_lt hlam).const_mul_left C₁).trans
        (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with n₀ hn₀
      have hn₁ : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.exp_pos _).le), Real.norm_of_nonneg (htarget_nn n₀), one_mul]
      have hcoef : (n₀ : ℝ) ^ (1 - μ) ≤ (n₀ : ℝ) ^ (1 - μ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
      have hpow : (n₀ : ℝ) ^ (μ / 2) ≤ (n₀ : ℝ) ^ μ :=
        Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
      have hC2 : C ≤ c₂' := (min_le_right _ _).trans (by linarith)
      have hrp : 0 ≤ (n₀ : ℝ) ^ (μ / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact mul_le_mul hcoef (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_polyStepSize_atTop hμ0).eventually_ge_atTop (g₂ ε))
  have hle_ev : ∀ᶠ n₀ : ℕ in atTop,
      ‖1 - (P[|{ω | x n₀ ω ∈ B}]).real
        {ω | ∀ t ≥ ProbabilityTheory.stepClock a n₀ + T + 1,
          ‖ProbabilityTheory.interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε}‖ ≤
        ‖S₁ n₀ + S₂ n₀‖ := by
    filter_upwards [eventually_ge_atTop N, hE₀] with n₀ hn₀ hE₀_n₀
    have hs1 : Summable (fun m : ℕ ↦ C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m)))) :=
      ((summable_exp_neg_div_sqrt_polyStepSize hc₁' hμ0 hμ1 n₀).mul_left C₁).congr fun m ↦ by
        dsimp [c₁']; rw [neg_mul]
    have hs2 : Summable (fun m : ℕ ↦
        C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) / betaSeq a lam n₀ (n₀ + 1 + m))) :=
      ((summable_exp_neg_div_betaSeq hc₂' hμ0 hμ1 hlam n₀).mul_left C₁).congr fun m ↦ by
        dsimp [c₂']; rw [neg_mul]
    have hconc := hmain hA4 ha hA3 hrec hT hN hn₀ hE₀_n₀ hs1 hs2
    have hprob : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀_n₀
    have hle1 : (P[|{ω | x n₀ ω ∈ B}]).real
        {ω | ∀ t ≥ ProbabilityTheory.stepClock a n₀ + T + 1,
          ‖ProbabilityTheory.interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hle1), Real.norm_of_nonneg (add_nonneg
      (tsum_nonneg fun _ ↦ mul_nonneg hC₁.le (Real.exp_pos _).le)
      (tsum_nonneg fun _ ↦ mul_nonneg hC₁.le (Real.exp_pos _).le))]
    change _ ≤ S₁ n₀ + S₂ n₀; linarith
  exact (Asymptotics.IsBigO.of_norm_eventuallyLE hle_ev).trans (hS₁_bigO.add hS₂_bigO).norm_left

end OrderEstimateTheorem

end Papers.arxiv_1506_08657
