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

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Dynamics.Flow.Variational

/-!
# Standing Assumptions, Cut-off Flow, Variational Matrix, and SA Quantities

Core definitions and APIs for the stochastic approximation setup of Thoppe and Borkar
(`arXiv:1506.08657v6`, Sections 1, 3, and 4):
1. Discrete SA recursion `IsSARecursion`, discounted step-size sequence `betaSeq`, and exit-time
   events `saEventG`.
2. Standing assumptions `IsDriftAssump` (`A₁` + equilibrium + Hurwitz stability), `IsStepAssump`
   (`A₂`), `IsNoiseAssump` (`A₃`), and `IsLyapunovAssump` (`A₄`), together with sublevel sets
   `lyapunovSublevel` and `lyapunovRadius`.
3. Eigenvalue spectral abscissa `lambdaMin`, shifted Hurwitz exponential decay
   `exists_exp_decay_of_lt_lambdaMin`, and decay rate `decayRateLambda` (Eq. (1.11)).
4. Smooth `ContDiffBump`-localized drift `cutoffDrift`, global flow `localODEFlow`, variational
   matrix `variationalMatrix`, and error suprema `saApproxErr` (`ρ_{n+1}`) and
   `saEqErr` (`ρ^*_{n+1}`).

## Main declarations

* `Papers.arxiv_1506_08657.IsSARecursion`, `betaSeq`, `saEventG`, `measurableSet_saEventG`
* `Papers.arxiv_1506_08657.IsDriftAssump`, `IsStepAssump`, `IsNoiseAssump`,
  `IsLyapunovAssump`
* `Papers.arxiv_1506_08657.lambdaMin`, `exists_exp_decay_of_lt_lambdaMin`, `decayRateLambda`
* `Papers.arxiv_1506_08657.cutoffRadius`, `cutoffDrift`, `localODEFlow`, `variationalMatrix`
* `Papers.arxiv_1506_08657.saApproxErr`, `saEqErr`
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped NNReal Topology

namespace Papers.arxiv_1506_08657

/-! ### 1. SA Recursion, Discounted Step Sizes, and Good Events -/

section SARecursion

/-- The `d`-dimensional stochastic approximation recursion
`x (n + 1) ω = x n ω + a n • (h (x n ω) + M (n + 1) ω)` (Eq. (1.1)). -/
def IsSARecursion {d : ℕ} {Ω : Type*}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ℕ → ℝ)
    (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ n : ℕ, ∀ ω : Ω, x (n + 1) ω = x n ω + a n • (h (x n ω) + M (n + 1) ω)

/-- Definitional expansion of `IsSARecursion`. -/
theorem isSARecursion_def {d : ℕ} {Ω : Type*}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ℕ → ℝ)
    (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSARecursion h a x M =
      (∀ n : ℕ, ∀ ω : Ω, x (n + 1) ω = x n ω + a n • (h (x n ω) + M (n + 1) ω)) := by rfl

/-- Characterization of `IsSARecursion`. -/
@[simp, grind =]
theorem isSARecursion_iff {d : ℕ} {Ω : Type*}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsSARecursion h a x M ↔
      ∀ n : ℕ, ∀ ω : Ω, x (n + 1) ω = x n ω + a n • (h (x n ω) + M (n + 1) ω) := by rfl

/-- Discounted maximum step size
`β_n = max_{n₀ ≤ k ≤ n - 1} exp (-λ ∑_{i = k + 1}^{n - 1} a_i) a_k` for `n > n₀`, and `0`
for `n ≤ n₀` (empty index range). -/
noncomputable def betaSeq (a : ℕ → ℝ) (lam : ℝ) (n₀ n : ℕ) : ℝ :=
  if h : n₀ < n then
    (Finset.Ico n₀ n).sup' (Finset.nonempty_Ico.mpr h)
      fun k ↦ Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k
  else 0

/-- Definitional expansion of `betaSeq`. -/
theorem betaSeq_def (a : ℕ → ℝ) (lam : ℝ) (n₀ n : ℕ) :
    betaSeq a lam n₀ n =
      if h : n₀ < n then
        (Finset.Ico n₀ n).sup' (Finset.nonempty_Ico.mpr h)
          fun k ↦ Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k
      else 0 := by rfl

@[simp]
theorem betaSeq_of_le {a : ℕ → ℝ} {lam : ℝ} {n₀ n : ℕ} (h : n ≤ n₀) :
    betaSeq a lam n₀ n = 0 := by
  rw [betaSeq_def, dite_eq_right]
  exact fun hk ↦ (not_lt_of_ge h hk).elim

theorem betaSeq_eq_sup' {a : ℕ → ℝ} {lam : ℝ} {n₀ n : ℕ} (h : n₀ < n) :
    betaSeq a lam n₀ n =
      (Finset.Ico n₀ n).sup' (Finset.nonempty_Ico.mpr h)
        fun k ↦ Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k := by
  rw [betaSeq_def, dite_eq_left h]

theorem le_betaSeq {a : ℕ → ℝ} {lam : ℝ} {n₀ k n : ℕ} (hk : k ∈ Finset.Ico n₀ n) :
    Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k ≤ betaSeq a lam n₀ n := by
  have hn : n₀ < n := (Finset.mem_Ico.mp hk).1.trans_lt (Finset.mem_Ico.mp hk).2
  rw [betaSeq_eq_sup' hn]
  exact Finset.le_sup' (fun j ↦ Real.exp (-lam * ∑ i ∈ Finset.Ico (j + 1) n, a i) * a j) hk

theorem betaSeq_le_of_forall {a : ℕ → ℝ} {lam : ℝ} {n₀ n : ℕ} (hn : n₀ < n) {B : ℝ}
    (hB : ∀ k ∈ Finset.Ico n₀ n,
      Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) n, a i) * a k ≤ B) :
    betaSeq a lam n₀ n ≤ B := by
  rw [betaSeq_eq_sup' hn]
  exact Finset.sup'_le _ _ hB

theorem betaSeq_pos {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) {lam : ℝ} {n₀ n : ℕ} (hn : n₀ < n) :
    0 < betaSeq a lam n₀ n := by
  have hk : n₀ ∈ Finset.Ico n₀ n := Finset.mem_Ico.mpr ⟨le_rfl, hn⟩
  have hpos : 0 < Real.exp (-lam * ∑ i ∈ Finset.Ico (n₀ + 1) n, a i) * a n₀ :=
    mul_pos (Real.exp_pos _) (ha n₀)
  exact hpos.trans_le (le_betaSeq hk)

theorem betaSeq_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {lam : ℝ} (n₀ n : ℕ) :
    0 ≤ betaSeq a lam n₀ n := by
  by_cases hn : n₀ < n
  · have hk : n₀ ∈ Finset.Ico n₀ n := Finset.mem_Ico.mpr ⟨le_rfl, hn⟩
    exact (mul_nonneg (Real.exp_pos _).le (ha n₀)).trans (le_betaSeq hk)
  · rw [betaSeq_of_le (not_lt.mp hn)]

/-- The event `G_n = {ω | ∀ t ∈ [t_{n₀}, t_n], x̄(t) ∈ S}` (Eq. (3.4)). -/
def saEventG {d : ℕ} {Ω : Type*} (a : ℕ → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (n₀ n : ℕ) : Set Ω :=
  {ω : Ω | ∀ t ∈ Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n),
    ProbabilityTheory.interpolatedPath a (fun k ↦ x k ω) t ∈ S}

/-- Definitional expansion of `saEventG`. -/
theorem saEventG_def {d : ℕ} {Ω : Type*} (a : ℕ → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (n₀ n : ℕ) :
    saEventG a x S n₀ n =
      {ω : Ω | ∀ t ∈ Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n),
        ProbabilityTheory.interpolatedPath a (fun k ↦ x k ω) t ∈ S} := by rfl

@[simp, grind =]
theorem mem_saEventG_iff {d : ℕ} {Ω : Type*} {a : ℕ → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {n₀ n : ℕ} {ω : Ω} :
    ω ∈ saEventG a x S n₀ n ↔
      ∀ t ∈ Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n),
        ProbabilityTheory.interpolatedPath a (fun k ↦ x k ω) t ∈ S := by rfl

theorem saEventG_self {d : ℕ} {Ω : Type*} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))) (n₀ : ℕ) :
    saEventG a x S n₀ n₀ = {ω : Ω | x n₀ ω ∈ S} := by
  ext ω
  simp only [mem_saEventG_iff, Set.Icc_self, Set.mem_singleton_iff, forall_eq,
    ProbabilityTheory.interpolatedPath_stepClock ha, Set.mem_ofPred_eq]

theorem saEventG_antitone {d : ℕ} {Ω : Type*} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d))) {n₀ m n : ℕ}
    (hmn : m ≤ n) : saEventG a x S n₀ n ⊆ saEventG a x S n₀ m := by
  intro ω hω t ht
  exact hω t ⟨ht.1, ht.2.trans (ProbabilityTheory.stepClock_mono ha hmn)⟩

theorem saEventG_mem_iterate {d : ℕ} {Ω : Type*} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    {n₀ k n : ℕ} (hk1 : n₀ ≤ k) (hk2 : k ≤ n) {ω : Ω} (hω : ω ∈ saEventG a x S n₀ n) :
    x k ω ∈ S := by
  have hmono := (ProbabilityTheory.stepClock_strictMono ha).monotone
  have hmem : ProbabilityTheory.stepClock a k ∈
      Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n) :=
    ⟨hmono hk1, hmono hk2⟩
  simpa only [ProbabilityTheory.interpolatedPath_stepClock ha] using hω _ hmem

private lemma exists_mem_Icc_stepClock_of_mem {a : ℕ → ℝ}
    {n₀ n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (ProbabilityTheory.stepClock a n₀) (ProbabilityTheory.stepClock a n))
    (hn : n₀ < n) :
    ∃ k ∈ Finset.Ico n₀ n,
      t ∈ Set.Icc (ProbabilityTheory.stepClock a k) (ProbabilityTheory.stepClock a (k + 1)) := by
  have hmem_succ : t ≤ ProbabilityTheory.stepClock a n := ht.2
  have hset : ∃ k : ℕ, n₀ ≤ k ∧ k < n ∧ t ≤ ProbabilityTheory.stepClock a (k + 1) := by
    refine ⟨n - 1, Nat.le_sub_one_of_lt hn, Nat.sub_lt (Nat.zero_lt_of_lt hn) one_pos, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact hmem_succ
  classical
  let k := Nat.find hset
  have hk_spec := Nat.find_spec hset
  refine ⟨k, Finset.mem_Ico.mpr ⟨hk_spec.1, hk_spec.2.1⟩, ?_, hk_spec.2.2⟩
  by_cases hkn₀ : k = n₀
  · rw [hkn₀]; exact ht.1
  · have hlt : n₀ < k := lt_of_le_of_ne hk_spec.1 (Ne.symm hkn₀)
    have hk_pred : k - 1 < k := Nat.sub_lt (Nat.zero_lt_of_lt hlt) one_pos
    have hnot := Nat.find_min hset hk_pred
    push Not at hnot
    have h1 := hnot (Nat.le_sub_one_of_lt hlt) (hk_pred.trans hk_spec.2.1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
    exact h1.le

private lemma mem_closure_ratCast_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    θ ∈ closure ((Rat.cast : ℚ → ℝ) '' Set.Icc (0 : ℚ) 1) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · refine ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, Rat.cast_zero⟩, ?_⟩
    simpa [dist_self] using hδ
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hθ0 (sub_lt_self θ hδ))
    have hq_nonneg : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 (θ - δ)).trans hq1.le
    have hq_le_one : q ≤ (1 : ℚ) := by exact_mod_cast (hq2.le.trans hθ.2)
    refine ⟨(q : ℝ), ⟨q, ⟨hq_nonneg, hq_le_one⟩, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
    linarith [(le_max_right (0 : ℝ) (θ - δ)).trans_lt hq1]

/-- `saEventG a x S n₀ n` is `ℱ n`-measurable whenever `S` is closed, `a` is strictly positive,
and `x` is adapted to `ℱ` with `n₀ ≤ n`. -/
theorem measurableSet_saEventG {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyAdapted ℱ x)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    MeasurableSet[ℱ n] (saEventG a x S n₀ n) := by
  have heq : saEventG a x S n₀ n =
      {ω | x n₀ ω ∈ S} ∩ ⋂ k ∈ Finset.Ico n₀ n, ⋂ q ∈ Set.Icc (0 : ℚ) 1,
        {ω | ((1 - (q : ℝ)) • x k ω + (q : ℝ) • x (k + 1) ω) ∈ S} := by
    ext ω
    constructor
    · intro hω
      refine ⟨saEventG_mem_iterate ha le_rfl hn hω, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
      rw [Finset.mem_Ico] at hk
      refine Set.mem_iInter₂.mpr fun q hq ↦ ?_
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
      let t := ProbabilityTheory.stepClock a k + (q : ℝ) * a k
      have ht_cell : t ∈ Set.Icc (ProbabilityTheory.stepClock a k)
          (ProbabilityTheory.stepClock a (k + 1)) := by
        refine ⟨by linarith [mul_nonneg hq0 (ha k).le], ?_⟩
        rw [ProbabilityTheory.stepClock_succ]
        have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
        nlinarith [ha k]
      have ht_all : t ∈ Set.Icc (ProbabilityTheory.stepClock a n₀)
          (ProbabilityTheory.stepClock a n) :=
        ⟨((ProbabilityTheory.stepClock_strictMono ha).monotone hk.1).trans ht_cell.1,
          ht_cell.2.trans ((ProbabilityTheory.stepClock_strictMono ha).monotone hk.2)⟩
      have hinterp := ProbabilityTheory.interpolatedPath_eq_on_Icc ha (fun j ↦ x j ω) ht_cell
      have ht_sub : (t - ProbabilityTheory.stepClock a k) / a k = (q : ℝ) := by
        dsimp only [t]
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ha k).ne']
      rw [ht_sub] at hinterp
      have hconv : x k ω + (q : ℝ) • (x (k + 1) ω - x k ω) =
          (1 - (q : ℝ)) • x k ω + (q : ℝ) • x (k + 1) ω := by
        rw [sub_smul, smul_sub, one_smul]; abel
      have hmemS : ProbabilityTheory.interpolatedPath a (fun j ↦ x j ω) t ∈ S := hω t ht_all
      rw [hinterp, hconv] at hmemS
      exact hmemS
    · rintro ⟨hn₀_mem, hgrid⟩ t ht
      rcases eq_or_lt_of_le hn with rfl | hn_lt
      · have hteq : t = ProbabilityTheory.stepClock a n₀ := le_antisymm ht.2 ht.1
        rw [hteq, ProbabilityTheory.interpolatedPath_stepClock ha]
        exact hn₀_mem
      · obtain ⟨k, hk, ht_cell⟩ := exists_mem_Icc_stepClock_of_mem ht hn_lt
        rw [ProbabilityTheory.interpolatedPath_eq_on_Icc ha (fun j ↦ x j ω) ht_cell]
        let θ : ℝ := (t - ProbabilityTheory.stepClock a k) / a k
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr ht_cell.1) (ha k).le,
            (div_le_one (ha k)).mpr (by linarith [ht_cell.2, ProbabilityTheory.stepClock_succ a k])⟩
        let f : ℝ → EuclideanSpace ℝ (Fin d) :=
          fun u ↦ (1 - u) • x k ω + u • x (k + 1) ω
        have hf_cont : Continuous f := by fun_prop
        have hconv : x k ω + θ • (x (k + 1) ω - x k ω) = f θ := by
          dsimp only [f]; rw [sub_smul, smul_sub, one_smul]; abel
        rw [hconv]
        have hd : θ ∈ closure ((Rat.cast : ℚ → ℝ) '' Set.Icc (0 : ℚ) 1) :=
          mem_closure_ratCast_Icc hθ_mem
        have himg : (Rat.cast : ℚ → ℝ) '' Set.Icc (0 : ℚ) 1 ⊆ f ⁻¹' S := by
          rintro _ ⟨q, hq, rfl⟩
          exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hgrid k hk) q hq
        exact ((hS.preimage hf_cont).closure_subset_iff.mpr himg) hd
  rw [heq]
  have hS_meas : MeasurableSet S := hS.measurableSet
  refine MeasurableSet.inter ?_ ?_
  · exact hS_meas.preimage ((hx n₀).mono (ℱ.mono hn)).measurable
  · have hcountIco : ({k : ℕ | k ∈ Finset.Ico n₀ n}).Countable :=
      (Finset.Ico n₀ n).countable_toSet
    refine MeasurableSet.biInter hcountIco fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    refine MeasurableSet.biInter (Set.to_countable _) fun q _ ↦ ?_
    have hxk : StronglyMeasurable[ℱ n] (x k) := (hx k).mono (ℱ.mono hk.2.le)
    have hxk1 : StronglyMeasurable[ℱ n] (x (k + 1)) := (hx (k + 1)).mono (ℱ.mono hk.2)
    have hcomb : StronglyMeasurable[ℱ n]
        (fun ω ↦ (1 - (q : ℝ)) • x k ω + (q : ℝ) • x (k + 1) ω) := by
      exact (hxk.const_smul (1 - (q : ℝ))).add (hxk1.const_smul (q : ℝ))
    exact hS_meas.preimage hcomb.measurable

end SARecursion

/-! ### 2. Standing Assumptions A₁–A₄ and Sublevel Geometry -/

section StandingAssumptions

/-- Sublevel set `V^c = {x ∈ domV | V x ≤ c}` (Section 1, Assumption `A₄`). -/
def lyapunovSublevel {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ domV | V x ≤ c}

theorem lyapunovSublevel_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    lyapunovSublevel V domV c = {x ∈ domV | V x ≤ c} := by rfl

@[simp, grind =]
theorem mem_lyapunovSublevel_iff {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lyapunovSublevel V domV c ↔ x ∈ domV ∧ V x ≤ c := by rfl

/-- `R := sup_{x ∈ V^r} ‖x - x*‖` (Eq. (5.2)). -/
noncomputable def lyapunovRadius {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (domV : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  sSup ((fun x ↦ ‖x - xStar‖) '' lyapunovSublevel V domV r)

theorem lyapunovRadius_def {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (domV : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    lyapunovRadius xStar V domV r =
      sSup ((fun x ↦ ‖x - xStar‖) '' lyapunovSublevel V domV r) := by rfl

theorem norm_sub_le_lyapunovRadius {d : ℕ} {xStar : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {domV : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hK : IsCompact (lyapunovSublevel V domV r)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ lyapunovSublevel V domV r) :
    ‖x - xStar‖ ≤ lyapunovRadius xStar V domV r := by
  have hbdd : BddAbove ((fun y ↦ ‖y - xStar‖) '' lyapunovSublevel V domV r) :=
    (hK.image (continuous_id.sub continuous_const).norm).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

theorem lyapunovRadius_nonneg {d : ℕ} {xStar : EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {domV : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} :
    0 ≤ lyapunovRadius xStar V domV r := by
  rw [lyapunovRadius_def]
  exact Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _)

/-- Assumption `A₁` together with the equilibrium (`h xStar = 0`) and Hurwitz stability
`(fderiv ℝ h xStar).IsHurwitzStable` standing hypotheses. -/
def IsDriftAssump {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ 2 h ∧ h xStar = 0 ∧ (fderiv ℝ h xStar).IsHurwitzStable

theorem isDriftAssump_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsDriftAssump h xStar = (ContDiff ℝ 2 h ∧ h xStar = 0 ∧ (fderiv ℝ h xStar).IsHurwitzStable) :=
  by rfl

@[simp, grind =]
theorem isDriftAssump_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    IsDriftAssump h xStar ↔
      ContDiff ℝ 2 h ∧ h xStar = 0 ∧ (fderiv ℝ h xStar).IsHurwitzStable := by rfl

theorem IsDriftAssump.contDiff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (hh : IsDriftAssump h xStar) : ContDiff ℝ 2 h := hh.1

theorem IsDriftAssump.eq_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (hh : IsDriftAssump h xStar) : h xStar = 0 := hh.2.1

theorem IsDriftAssump.isHurwitzStable {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (hh : IsDriftAssump h xStar) :
    (fderiv ℝ h xStar).IsHurwitzStable := hh.2.2

/-- Assumption `A₂`: strictly positive step sizes summing to `∞`, vanishing, and bounded by `1`. -/
def IsStepAssump (a : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < a n) ∧ ¬ Summable a ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n : ℕ, a n ≤ 1

theorem isStepAssump_def (a : ℕ → ℝ) :
    IsStepAssump a =
      ((∀ n : ℕ, 0 < a n) ∧ ¬ Summable a ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n : ℕ, a n ≤ 1) := by rfl

@[simp, grind =]
theorem isStepAssump_iff {a : ℕ → ℝ} :
    IsStepAssump a ↔
      (∀ n : ℕ, 0 < a n) ∧ ¬ Summable a ∧ Tendsto a atTop (𝓝 0) ∧ ∀ n : ℕ, a n ≤ 1 := by rfl

theorem IsStepAssump.pos {a : ℕ → ℝ} (ha : IsStepAssump a) (n : ℕ) : 0 < a n := ha.1 n

theorem IsStepAssump.not_summable {a : ℕ → ℝ} (ha : IsStepAssump a) : ¬ Summable a := ha.2.1

theorem IsStepAssump.tendsto_zero {a : ℕ → ℝ} (ha : IsStepAssump a) :
    Tendsto a atTop (𝓝 0) := ha.2.2.1

theorem IsStepAssump.le_one {a : ℕ → ℝ} (ha : IsStepAssump a) (n : ℕ) : a n ≤ 1 := ha.2.2.2 n

theorem IsStepAssump.tendsto_stepClock_atTop {a : ℕ → ℝ} (ha : IsStepAssump a) :
    Tendsto (ProbabilityTheory.stepClock a) atTop atTop :=
  (ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable fun n ↦ (ha.pos n).le).mpr
    ha.not_summable

/-- Assumption `A₃`: adaptedness of `x` (`x₀` `ℱ₀`-measurable), martingale-difference property of
`n ↦ M (n + 1)` wrt `ℱ`, and conditional exponential tail bound Eq. (1.8) for `u ≥ uL`. -/
def IsNoiseAssump {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ) (uL : ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] (x 0) ∧
    IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ P ∧
    Continuous c₁ ∧ Continuous c₂ ∧ (∀ y, 0 < c₁ y) ∧ (∀ y, 0 < c₂ y) ∧
    ∀ n : ℕ, ∀ u : ℝ, uL ≤ u →
      MeasureTheory.condExp (ℱ n) P (fun ω : Ω ↦ if u < ‖M (n + 1) ω‖ then (1 : ℝ) else 0) ≤ᵐ[P]
        fun ω ↦ c₁ (x n ω) * Real.exp (-c₂ (x n ω) * u)

theorem isNoiseAssump_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ) (uL : ℝ) :
    IsNoiseAssump P ℱ x M c₁ c₂ uL =
      (StronglyMeasurable[ℱ 0] (x 0) ∧
        IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ P ∧
        Continuous c₁ ∧ Continuous c₂ ∧ (∀ y, 0 < c₁ y) ∧ (∀ y, 0 < c₂ y) ∧
        ∀ n : ℕ, ∀ u : ℝ, uL ≤ u →
          MeasureTheory.condExp (ℱ n) P
              (fun ω : Ω ↦ if u < ‖M (n + 1) ω‖ then (1 : ℝ) else 0) ≤ᵐ[P]
            fun ω ↦ c₁ (x n ω) * Real.exp (-c₂ (x n ω) * u)) := by rfl

@[simp, grind =]
theorem isNoiseAssump_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ} {uL : ℝ} :
    IsNoiseAssump P ℱ x M c₁ c₂ uL ↔
      StronglyMeasurable[ℱ 0] (x 0) ∧
        IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ P ∧
        Continuous c₁ ∧ Continuous c₂ ∧ (∀ y, 0 < c₁ y) ∧ (∀ y, 0 < c₂ y) ∧
        ∀ n : ℕ, ∀ u : ℝ, uL ≤ u →
          MeasureTheory.condExp (ℱ n) P
              (fun ω : Ω ↦ if u < ‖M (n + 1) ω‖ then (1 : ℝ) else 0) ≤ᵐ[P]
            fun ω ↦ c₁ (x n ω) * Real.exp (-c₂ (x n ω) * u) := by rfl

/-- Under `IsSARecursion` and `IsNoiseAssump`, the SA iterates `x` are strongly `ℱ`-adapted. -/
theorem stronglyAdapted_of_isSARecursion {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : Continuous h) {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hrec : IsSARecursion h a x M) (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hM : IsMartingaleDifference (fun n ω ↦ M (n + 1) ω) ℱ P) :
    StronglyAdapted ℱ x := by
  intro n
  induction n with
  | zero => exact hx0
  | succ k ih =>
    have hfn : x (k + 1) = fun ω ↦ x k ω + a k • (h (x k ω) + M (k + 1) ω) :=
      funext (hrec k)
    rw [hfn]
    have hxk := ih.mono (ℱ.mono (Nat.le_succ k))
    have hhx := hh.comp_stronglyMeasurable hxk
    have hMk := hM.stronglyMeasurable_succ k
    exact hxk.add ((hhx.add hMk).const_smul (a k))

/-- Assumption `A₄`: existence of a `C¹` strict Lyapunov function `V` on open `domV ∋ xStar` with
compact sublevel `V^r` satisfying `{‖x - x*‖ ≤ ε} ⊆ B ⊆ V^{r₀} ⊂ N_{ε₀}(V^{r₀}) ⊆ V^r`. -/
def IsLyapunovAssump {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV B : Set (EuclideanSpace ℝ (Fin d))) (r r₀ ε ε₀ : ℝ) : Prop :=
  0 < r₀ ∧ r₀ < r ∧ 0 < ε ∧ ε ≤ ε₀ ∧
    IsOpen domV ∧ xStar ∈ domV ∧ ContDiffOn ℝ 1 V domV ∧
    V xStar = 0 ∧ (∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0) ∧
    IsCompact (lyapunovSublevel V domV r) ∧ MeasurableSet B ∧
    Metric.closedBall xStar ε ⊆ B ∧
    B ⊆ lyapunovSublevel V domV r₀ ∧
    {y : EuclideanSpace ℝ (Fin d) |
      ∃ x ∈ lyapunovSublevel V domV r₀, ‖y - x‖ ≤ ε₀} ⊆ lyapunovSublevel V domV r

theorem isLyapunovAssump_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV B : Set (EuclideanSpace ℝ (Fin d))) (r r₀ ε ε₀ : ℝ) :
    IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ =
      (0 < r₀ ∧ r₀ < r ∧ 0 < ε ∧ ε ≤ ε₀ ∧
        IsOpen domV ∧ xStar ∈ domV ∧ ContDiffOn ℝ 1 V domV ∧
        V xStar = 0 ∧ (∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0) ∧
        IsCompact (lyapunovSublevel V domV r) ∧ MeasurableSet B ∧
        Metric.closedBall xStar ε ⊆ B ∧
        B ⊆ lyapunovSublevel V domV r₀ ∧
        {y : EuclideanSpace ℝ (Fin d) |
          ∃ x ∈ lyapunovSublevel V domV r₀, ‖y - x‖ ≤ ε₀} ⊆ lyapunovSublevel V domV r) := by
  rfl

@[simp, grind =]
theorem isLyapunovAssump_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV B : Set (EuclideanSpace ℝ (Fin d))} {r r₀ ε ε₀ : ℝ} :
    IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ ↔
      0 < r₀ ∧ r₀ < r ∧ 0 < ε ∧ ε ≤ ε₀ ∧
        IsOpen domV ∧ xStar ∈ domV ∧ ContDiffOn ℝ 1 V domV ∧
        V xStar = 0 ∧ (∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0) ∧
        IsCompact (lyapunovSublevel V domV r) ∧ MeasurableSet B ∧
        Metric.closedBall xStar ε ⊆ B ∧
        B ⊆ lyapunovSublevel V domV r₀ ∧
        {y : EuclideanSpace ℝ (Fin d) |
          ∃ x ∈ lyapunovSublevel V domV r₀, ‖y - x‖ ≤ ε₀} ⊆ lyapunovSublevel V domV r := by
  rfl

section LyapunovAccessors

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV B : Set (EuclideanSpace ℝ (Fin d))} {r r₀ ε ε₀ : ℝ}

theorem IsLyapunovAssump.r₀_pos (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) : 0 < r₀ :=
  hA4.1

theorem IsLyapunovAssump.r₀_lt_r (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) : r₀ < r :=
  hA4.2.1

theorem IsLyapunovAssump.eps_pos (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) : 0 < ε :=
  hA4.2.2.1

theorem IsLyapunovAssump.eps_le_eps₀ (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    ε ≤ ε₀ := hA4.2.2.2.1

theorem IsLyapunovAssump.isOpen_domV (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    IsOpen domV := hA4.2.2.2.2.1

theorem IsLyapunovAssump.xStar_mem_domV (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    xStar ∈ domV := hA4.2.2.2.2.2.1

theorem IsLyapunovAssump.contDiffOn_V (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    ContDiffOn ℝ 1 V domV := hA4.2.2.2.2.2.2.1

theorem IsLyapunovAssump.V_xStar (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    V xStar = 0 := hA4.2.2.2.2.2.2.2.1

theorem IsLyapunovAssump.V_pos_and_deriv_neg
    (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ domV) (hne : x ≠ xStar) : 0 < V x ∧ fderiv ℝ V x (h x) < 0 :=
  hA4.2.2.2.2.2.2.2.2.1 x hx hne

theorem IsLyapunovAssump.isCompact_sublevel
    (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    IsCompact (lyapunovSublevel V domV r) := hA4.2.2.2.2.2.2.2.2.2.1

theorem IsLyapunovAssump.measurableSet_B (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    MeasurableSet B := hA4.2.2.2.2.2.2.2.2.2.2.1

theorem IsLyapunovAssump.closedBall_subset_B
    (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) : Metric.closedBall xStar ε ⊆ B :=
  hA4.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsLyapunovAssump.B_subset_sublevel_r₀
    (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) : B ⊆ lyapunovSublevel V domV r₀ :=
  hA4.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem IsLyapunovAssump.nbhd_subset_sublevel_r
    (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) :
    {y : EuclideanSpace ℝ (Fin d) | ∃ x ∈ lyapunovSublevel V domV r₀, ‖y - x‖ ≤ ε₀} ⊆
      lyapunovSublevel V domV r := hA4.2.2.2.2.2.2.2.2.2.2.2.2.2

end LyapunovAccessors

theorem isCompact_lyapunovSublevel_of_le {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV : Set (EuclideanSpace ℝ (Fin d))} {r c : ℝ}
    (hK : IsCompact (lyapunovSublevel V domV r)) (hV : ContinuousOn V domV) (hc : c ≤ r) :
    IsCompact (lyapunovSublevel V domV c) := by
  have heq : lyapunovSublevel V domV c = lyapunovSublevel V domV r ∩ V ⁻¹' Set.Iic c := by
    ext x
    simp only [mem_lyapunovSublevel_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨hx, hxc⟩ ↦ ⟨⟨hx, hxc.trans hc⟩, hxc⟩, fun ⟨⟨hx, _⟩, hxc⟩ ↦ ⟨hx, hxc⟩⟩
  rw [heq]
  have hclosed : IsClosed (lyapunovSublevel V domV r ∩ V ⁻¹' Set.Iic c) :=
    (hV.mono fun _ hx ↦ (mem_lyapunovSublevel_iff.mp hx).1).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Iic
  exact hK.of_isClosed_subset hclosed Set.inter_subset_left

theorem lyapunovSublevel_mono {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV : Set (EuclideanSpace ℝ (Fin d))) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    lyapunovSublevel V domV c₁ ⊆ lyapunovSublevel V domV c₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩

theorem xStar_mem_lyapunovSublevel {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV B : Set (EuclideanSpace ℝ (Fin d))} {r r₀ ε ε₀ : ℝ}
    (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀) {c : ℝ} (hc : 0 ≤ c) :
    xStar ∈ lyapunovSublevel V domV c := by
  rw [mem_lyapunovSublevel_iff, hA4.V_xStar]
  exact ⟨hA4.xStar_mem_domV, hc⟩

end StandingAssumptions

/-! ### 3. Hurwitz Eigenvalue Gap and Shifted Exponential Decay -/

section HurwitzSpectrum

/-- Spectral gap `λ_min(A) := min {-Re(z) | z root of charpoly(A)}` (Eq. (1.9)). -/
noncomputable def lambdaMin {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  let P := ((A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly).map
    (algebraMap ℝ ℂ)
  if h : P.roots.toFinset.Nonempty then P.roots.toFinset.inf' h (fun z ↦ -z.re) else 0

theorem lambdaMin_def {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    lambdaMin A =
      let P := ((A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly).map
        (algebraMap ℝ ℂ)
      if h : P.roots.toFinset.Nonempty then P.roots.toFinset.inf' h (fun z ↦ -z.re) else 0 :=
  by rfl

private lemma charpoly_add_smul_one {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (L + c • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin d)))).charpoly =
      L.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  have h1 : L + c • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin d))) = L - (-c) • 1 := by
    rw [neg_smul, sub_neg_eq_add]
  rw [h1, LinearMap.charpoly_sub_smul, map_neg, ← sub_eq_add_neg]

private lemma aeval_charpoly_map_iff {p : ℝ[X]} {z : ℂ} :
    Polynomial.aeval z p = 0 ↔ (p.map (algebraMap ℝ ℂ)).IsRoot z := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

theorem lambdaMin_pos_of_isHurwitzStable {d : ℕ} [NeZero d]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hA : A.IsHurwitzStable) :
    0 < lambdaMin A := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := A
  let P : ℂ[X] := L.charpoly.map (algebraMap ℝ ℂ)
  have hdeg : P.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      LinearMap.charpoly_natDegree, finrank_euclideanSpace_fin]
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = d := hsplits.natDegree_eq_card_roots.symm.trans hdeg
  have hne : P.roots.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : P.roots = 0 := by simpa only [Multiset.toFinset_eq_empty] using hemp
    have hd0 : (0 : ℕ) = d := by simpa [this] using hcard
    exact NeZero.ne d hd0.symm
  rw [lambdaMin_def]
  change 0 < (if h : P.roots.toFinset.Nonempty then
    P.roots.toFinset.inf' h (fun z ↦ -z.re) else 0)
  rw [dite_eq_left hne, Finset.lt_inf'_iff]
  intro z hz
  have hP0 : P ≠ 0 := by
    intro hzero
    have hL0 : L.charpoly = 0 := Polynomial.map_injective (algebraMap ℝ ℂ)
      (algebraMap ℝ ℂ).injective (hzero.trans (Polynomial.map_zero _).symm)
    exact (LinearMap.charpoly_monic L).ne_zero hL0
  have hroot_P : P.IsRoot z := ((Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp hz))
  have hroot : Polynomial.aeval z L.charpoly = 0 := aeval_charpoly_map_iff.mpr hroot_P
  linarith [ContinuousLinearMap.isHurwitzStable_iff.mp hA z hroot]

theorem lt_neg_re_of_lt_lambdaMin {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {lam' : ℝ} (hlam' : lam' < lambdaMin A) {z : ℂ}
    (hz : Polynomial.aeval z
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0) :
    z.re < -lam' := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := A
  let P : ℂ[X] := L.charpoly.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := by
    intro hzero
    have hL0 : L.charpoly = 0 := Polynomial.map_injective (algebraMap ℝ ℂ)
      (algebraMap ℝ ℂ).injective (hzero.trans (Polynomial.map_zero _).symm)
    exact (LinearMap.charpoly_monic L).ne_zero hL0
  have hzmem : z ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (aeval_charpoly_map_iff.mp hz))
  have hne : P.roots.toFinset.Nonempty := ⟨z, hzmem⟩
  rw [lambdaMin_def] at hlam'
  change lam' < (if h : P.roots.toFinset.Nonempty then
    P.roots.toFinset.inf' h (fun w ↦ -w.re) else 0) at hlam'
  rw [dite_eq_left hne] at hlam'
  have hle : P.roots.toFinset.inf' hne (fun w ↦ -w.re) ≤ -z.re :=
    Finset.inf'_le (fun w : ℂ ↦ -w.re) hzmem
  linarith

theorem isHurwitzStable_add_smul_id_of_lt_lambdaMin {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {lam' : ℝ} (hlam' : lam' < lambdaMin A) :
    (A + lam' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro z hz
  have hL : ((A + lam' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) +
        lam' • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin d))) := by ext; simp
  rw [hL, charpoly_add_smul_one, Polynomial.aeval_comp] at hz
  have hzsub : Polynomial.aeval (z - (lam' : ℂ))
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0 := by
    simpa [Polynomial.aeval_sub, Polynomial.aeval_C] using hz
  have hre := lt_neg_re_of_lt_lambdaMin hlam' hzsub
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- From Eq. (1.10): for `λ' < λ_min(A)`, there exists `Ktilde ≥ 1` such that
`‖exp (t • A)‖ ≤ Ktilde * exp (-λ' * t)` for all `t ≥ 0`. -/
theorem exists_exp_decay_of_lt_lambdaMin {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {lam' : ℝ} (hlam' : lam' < lambdaMin A) :
    ∃ Ktilde ≥ (1 : ℝ), ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    (isHurwitzStable_add_smul_id_of_lt_lambdaMin hlam').exists_exp_decay
  refine ⟨max 1 K, le_max_left _ _, fun t ht ↦ ?_⟩
  have hcomm : Commute (t • (A + lam' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))
      (-(t * lam') • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    rw [Commute, SemiconjBy]
    ext v; simp
  have hsplit : t • A = t • (A + lam' • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) +
      (-(t * lam') • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
    ext v; simp [smul_add, smul_smul]
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, ← ContinuousLinearMap.one_def,
    NormedSpace.exp_real_smul_one, mul_smul_comm, mul_one, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖NormedSpace.exp (t • (A + lam' • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] _)))‖ ≤ K := by
    rw [ContinuousLinearMap.one_def]
    calc ‖NormedSpace.exp (t • (A + lam' • ContinuousLinearMap.id ℝ _))‖
        ≤ K * Real.exp (-α * t) := hdecay t ht
      _ ≤ K * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht)
      _ = K := mul_one K
  calc Real.exp (-(t * lam')) *
        ‖NormedSpace.exp (t • (A + lam' • (1 : EuclideanSpace ℝ (Fin d) →L[ℝ] _)))‖
      ≤ Real.exp (-(t * lam')) * K := by gcongr
    _ ≤ Real.exp (-(t * lam')) * max 1 K := by gcongr; exact le_max_right 1 K
    _ = max 1 K * Real.exp (-lam' * t) := by ring_nf

/-- Exponential contraction rate `λ := ((1 - κ) / Ktilde ^ 2) * λ'` (Eq. (1.11)). -/
noncomputable def decayRateLambda (Ktilde lam' κ : ℝ) : ℝ :=
  ((1 - κ) / Ktilde ^ 2) * lam'

theorem decayRateLambda_def (Ktilde lam' κ : ℝ) :
    decayRateLambda Ktilde lam' κ = ((1 - κ) / Ktilde ^ 2) * lam' := by rfl

theorem decayRateLambda_pos {Ktilde lam' κ : ℝ} (hK : 1 ≤ Ktilde) (hlam' : 0 < lam')
    (hκ : κ < 1) : 0 < decayRateLambda Ktilde lam' κ := by
  rw [decayRateLambda_def]
  have hKpos : 0 < Ktilde := by linarith
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  positivity

theorem decayRateLambda_le {Ktilde lam' κ : ℝ} (hK : 1 ≤ Ktilde) (hlam' : 0 ≤ lam')
    (hκ : 0 ≤ κ) : decayRateLambda Ktilde lam' κ ≤ lam' := by
  rw [decayRateLambda_def]
  have hKsq : 1 ≤ Ktilde ^ 2 := by nlinarith
  have hdiv : (1 - κ) / Ktilde ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_of_le_one_left hlam' hdiv

theorem decayRateLambda_lt {Ktilde lam' κ : ℝ} (hK : 1 ≤ Ktilde) (hlam' : 0 < lam')
    (hκ : 0 < κ) : decayRateLambda Ktilde lam' κ < lam' := by
  rw [decayRateLambda_def]
  have hKsq : 1 ≤ Ktilde ^ 2 := by nlinarith
  have hdiv : (1 - κ) / Ktilde ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_lt_of_lt_one_left hlam' hdiv

end HurwitzSpectrum

/-! ### 4. Smooth Localized Drift, Global Cutoff Flow, Variational Matrix, and Errors -/

section CutoffFlow

/-- Radius strictly enclosing a compact subset `lyapunovSublevel V domV r` inside
`Metric.ball 0 R`. -/
noncomputable def cutoffRadius {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : ℝ :=
  let S := lyapunovSublevel V domV r
  by classical exact
    if h : IsCompact S then Classical.choose (h.isBounded.subset_closedBall_lt 0 0) + 1 else 1

theorem cutoffRadius_pos {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (domV : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) : 0 < cutoffRadius V domV r := by
  classical
  dsimp only [cutoffRadius]
  split_ifs with h
  · have hpos : 0 < Classical.choose (h.isBounded.subset_closedBall_lt 0 0) :=
      (Classical.choose_spec (h.isBounded.subset_closedBall_lt 0 0)).1
    linarith
  · exact one_pos

theorem lyapunovSublevel_subset_ball_cutoffRadius {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hK : IsCompact (lyapunovSublevel V domV r)) :
    lyapunovSublevel V domV r ⊆ Metric.ball 0 (cutoffRadius V domV r) := by
  classical
  intro x hx
  dsimp only [cutoffRadius]
  rw [dite_eq_left hK]
  have hspec := Classical.choose_spec (hK.isBounded.subset_closedBall_lt 0 0)
  have hmem : x ∈ Metric.closedBall 0 (Classical.choose (hK.isBounded.subset_closedBall_lt 0 0)) :=
    hspec.2 hx
  rw [Metric.mem_closedBall] at hmem
  rw [Metric.mem_ball]
  linarith

/-- Smoothly localized drift agreeing with `h` on `Metric.closedBall 0 R` (`0 < R`) and vanishing
outside `Metric.ball 0 (R + 1)`. -/
noncomputable def cutoffDrift {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  if hR : 0 < R then
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
      { rIn := R, rOut := R + 1, rIn_pos := hR, rIn_lt_rOut := lt_add_one R }
    fun x ↦ (b x) • h x
  else h

theorem cutoffDrift_eq_on_closedBall {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    EqOn (cutoffDrift h R) h (Metric.closedBall 0 R) := fun x hx ↦ by
  unfold cutoffDrift
  rw [dite_eq_left hR]
  rw [ContDiffBump.one_of_mem_closedBall _ hx, one_smul]

theorem fderiv_cutoffDrift_eq_on_ball {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 R) :
    fderiv ℝ (cutoffDrift h R) x = fderiv ℝ h x :=
  (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset
    (Metric.ball_mem_nhds x (sub_pos.mpr (Metric.mem_ball.mp hx))) fun y hy ↦ by
      have hsub : y ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall]
        have hyx := Metric.mem_ball.mp hy
        have hx0 := Metric.mem_ball.mp hx
        linarith [dist_triangle y x 0]
      exact cutoffDrift_eq_on_closedBall h hR hsub))

theorem contDiff_cutoffDrift {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n : ℕ∞} (hh : ContDiff ℝ n h) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ n (cutoffDrift h R) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := R, rOut := R + 1, rIn_pos := hR, rIn_lt_rOut := lt_add_one R }
  have heq : cutoffDrift h R = fun x ↦ b x • h x := by
    unfold cutoffDrift; rw [dite_eq_left hR]
  rw [heq]
  exact (ContDiffBump.contDiff b).smul hh

theorem lipschitzWith_cutoffDrift {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 1 h)
    {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffDrift h R) := by
  have hcd : ContDiff ℝ 1 (cutoffDrift h R) := by
    simpa using contDiff_cutoffDrift (n := 1) (by simpa using hh) hR
  have hdiff : Differentiable ℝ (cutoffDrift h R) := hcd.differentiable one_ne_zero
  have hfcont : Continuous (fderiv ℝ (cutoffDrift h R)) :=
    hcd.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).exists_bound_of_continuousOn
      hfcont.continuousOn
  let K : ℝ≥0 := (max C 0).toNNReal
  refine ⟨K, lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  have hle : ‖fderiv ℝ (cutoffDrift h R) x‖ ≤ max C 0 := by
    by_cases hx : dist x 0 ≤ R + 1
    · exact (hC x (Metric.mem_closedBall.mpr hx)).trans (le_max_left C 0)
    · have hlt : R + 1 < dist x 0 := not_le.mp hx
      have hopen : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))ᶜ ∈ 𝓝 x :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (by simpa [Metric.mem_closedBall] using hlt)
      have hev : cutoffDrift h R =ᶠ[𝓝 x] 0 := Filter.mem_of_superset hopen fun y hy ↦ by
        change cutoffDrift h R y = (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y
        unfold cutoffDrift
        rw [dite_eq_left hR]
        have hy_ge : R + 1 ≤ dist y 0 := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
          exact hy.le
        rw [ContDiffBump.zero_of_le_dist _ hy_ge, zero_smul, Pi.zero_apply]
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right C 0
  exact hle.trans (Real.le_coe_toNNReal _)

private noncomputable def cutoffLipschitzConst {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) : ℝ≥0 :=
  Classical.choose (lipschitzWith_cutoffDrift (hh.of_le (by norm_num)) hR)

private lemma lipschitzWith_cutoffDrift_spec {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) :
    LipschitzWith (cutoffLipschitzConst hh hR) (cutoffDrift h R) :=
  Classical.choose_spec (lipschitzWith_cutoffDrift (hh.of_le (by norm_num)) hR)

/-- Globalized ODE flow `x(t, s, u₀)` corresponding to the cutoff drift on `Metric.ball 0 R`
(agreeing identically with the unperturbed `h`-flow on every forward-invariant compact sublevel
`V^r ⊆ Metric.ball 0 R`). -/
noncomputable def localODEFlow {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (t s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hc : ContDiff ℝ 2 h ∧ 0 < R then
    (TauCeti.flowOfLipschitz (cutoffDrift h R) (lipschitzWith_cutoffDrift_spec hc.1 hc.2))
      (t - s) u₀
  else u₀

private lemma localODEFlow_eq_flowOfLipschitz {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiff ℝ 2 h) {R : ℝ} (hR : 0 < R) (t s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    localODEFlow h R t s u₀ =
      (TauCeti.flowOfLipschitz (cutoffDrift h R) (lipschitzWith_cutoffDrift_spec hh hR))
        (t - s) u₀ := by
  classical
  have hc : ContDiff ℝ 2 h ∧ 0 < R := ⟨hh, hR⟩
  change (if hc : ContDiff ℝ 2 h ∧ 0 < R then _ else u₀) = _
  rw [dite_eq_left hc]

@[simp]
theorem localODEFlow_self {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    localODEFlow h R s s u₀ = u₀ := by
  classical
  change (if hc : ContDiff ℝ 2 h ∧ 0 < R then _ else u₀) = u₀
  split_ifs with hc
  · rw [sub_self, Flow.map_zero]; rfl
  · rfl

theorem localODEFlow_trans {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiff ℝ 2 h) {R : ℝ} (hR : 0 < R) (t s r : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    localODEFlow h R t s (localODEFlow h R s r u₀) = localODEFlow h R t r u₀ := by
  simp only [localODEFlow_eq_flowOfLipschitz hh hR]
  rw [← Flow.map_add, sub_add_sub_cancel]

theorem hasDerivAt_localODEFlow {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiff ℝ 2 h) {R : ℝ} (hR : 0 < R) (s t : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ localODEFlow h R τ s u₀)
      (cutoffDrift h R (localODEFlow h R t s u₀)) t := by
  have hfn : (fun τ ↦ localODEFlow h R τ s u₀) = fun τ ↦
      (TauCeti.flowOfLipschitz (cutoffDrift h R) (lipschitzWith_cutoffDrift_spec hh hR))
        (τ - s) u₀ :=
    funext fun τ ↦ localODEFlow_eq_flowOfLipschitz hh hR τ s u₀
  rw [hfn, localODEFlow_eq_flowOfLipschitz hh hR t s u₀]
  exact (TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_cutoffDrift_spec hh hR)
    u₀ (t - s)).comp_sub_const t s

theorem localODEFlow_eq_of_hasDerivWithinAt_Icc {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {s b : ℝ} (hsb : s ≤ b) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_ball : ∀ τ ∈ Set.Icc s b, γ τ ∈ Metric.closedBall 0 R)
    (hγ_deriv : ∀ τ ∈ Set.Icc s b, HasDerivWithinAt γ (h (γ τ)) (Set.Icc s b) τ) :
    ∀ τ ∈ Set.Icc s b, γ τ = localODEFlow h R τ s (γ s) := by
  let K := cutoffLipschitzConst hh hR
  have hlip := lipschitzWith_cutoffDrift_spec hh hR
  let diff : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ γ τ - localODEFlow h R τ s (γ s)
  let diff' : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun τ ↦ cutoffDrift h R (γ τ) - cutoffDrift h R (localODEFlow h R τ s (γ s))
  have hdiff_deriv : ∀ τ ∈ Set.Icc s b, HasDerivWithinAt diff (diff' τ) (Set.Icc s b) τ := by
    intro τ hτ
    have h1 := (hγ_deriv τ hτ).congr_deriv (cutoffDrift_eq_on_closedBall h hR (hγ_ball τ hτ)).symm
    have h2 := (hasDerivAt_localODEFlow hh hR s τ (γ s)).hasDerivWithinAt (s := Set.Icc s b)
    exact h1.sub h2
  have hbound : ∀ τ ∈ Set.Icc s b, ‖diff' τ‖ ≤ (K : ℝ) * ‖diff τ‖ := fun τ _ ↦ by
    simpa only [diff, diff', dist_eq_norm] using hlip.norm_sub_le (γ τ) (localODEFlow h R τ s (γ s))
  have h0 : diff s = 0 := by simp [diff]
  intro τ hτ
  have heq := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hdiff_deriv hbound
    ⟨le_rfl, hsb⟩ h0 τ hτ
  exact sub_eq_zero.mp heq

/-- For `u₀ ∈ V^c` (`0 ≤ c ≤ r`) under `A₁` and `A₄`, the cutoff flow `localODEFlow h R t s u₀`
remains inside `V^c` for all `t ≥ s` and solves the unperturbed ODE `x'(t) = h(x(t))`. -/
theorem localODEFlow_mem_sublevel_and_hasDerivAt {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (hA1 : IsDriftAssump h xStar)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {domV B : Set (EuclideanSpace ℝ (Fin d))}
    {r r₀ ε ε₀ : ℝ} (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    {R : ℝ} (hR : 0 < R) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 R)
    {c : ℝ} (hc_le : c ≤ r) {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : u₀ ∈ lyapunovSublevel V domV c) {s : ℝ} :
    ∀ t ≥ s, localODEFlow h R t s u₀ ∈ lyapunovSublevel V domV c ∧
      HasDerivAt (fun τ ↦ localODEFlow h R τ s u₀) (h (localODEFlow h R t s u₀)) t := by
  have hV_cont : ContinuousOn V domV := hA4.2.2.2.2.2.2.1.continuousOn
  have hV_diff : ∀ x ∈ domV, HasFDerivAt V (fderiv ℝ V x) x := fun x hx ↦
    ((hA4.2.2.2.2.2.2.1.differentiableOn one_ne_zero x hx).differentiableAt
      (hA4.2.2.2.2.1.mem_nhds hx)).hasFDerivAt
  have hV_neg : ∀ x ∈ domV, fderiv ℝ V x (h x) ≤ 0 := fun x hx ↦ by
    by_cases hxeq : x = xStar
    · subst hxeq; rw [hA1.eq_zero, map_zero]
    · exact (hA4.2.2.2.2.2.2.2.2.1 x hx hxeq).2.le
  have hVu₀_le : V u₀ ≤ r := hu₀.2.trans hc_le
  have hK_sub :
      IsCompact {x ∈ domV | (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x =
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u₀ ∧ V x ≤ V u₀} := by
    have heq : {x ∈ domV | (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x =
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u₀ ∧ V x ≤ V u₀} =
        lyapunovSublevel V domV (V u₀) := by ext x; simp [lyapunovSublevel_def]
    rw [heq]
    exact isCompact_lyapunovSublevel_of_le hA4.2.2.2.2.2.2.2.2.2.1 hV_cont hVu₀_le
  obtain ⟨γ, hγ0, hγ, _⟩ := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    hA4.2.2.2.2.1 (hA1.contDiff.contDiffOn.of_le (by norm_num)) hV_diff hV_neg 0
    (fun _ _ ↦ rfl) hu₀.1 hK_sub
  have hγ_eq : ∀ τ ≥ 0, γ τ = localODEFlow h R (s + τ) s u₀ := fun τ hτ ↦ by
    have hγ_ball : ∀ σ ∈ Set.Icc s (s + τ),
        γ (σ - s) ∈ Metric.closedBall 0 R := fun σ hσ ↦ by
      have hmem := hγ (σ - s) (sub_nonneg.mpr hσ.1)
      have hsub : γ (σ - s) ∈ lyapunovSublevel V domV r :=
        ⟨hmem.1, hmem.2.2.1.trans hVu₀_le⟩
      exact Metric.ball_subset_closedBall (hball hsub)
    have hγ_deriv : ∀ σ ∈ Set.Icc s (s + τ),
        HasDerivWithinAt (fun r ↦ γ (r - s)) (h (γ (σ - s))) (Set.Icc s (s + τ)) σ := fun σ hσ ↦ by
      have hd := (hγ (σ - s) (sub_nonneg.mpr hσ.1)).2.2.2.comp_sub_const σ s
      exact hd.hasDerivWithinAt
    have heq := localODEFlow_eq_of_hasDerivWithinAt_Icc hA1.contDiff hR
      (le_add_of_nonneg_right hτ) hγ_ball hγ_deriv (s + τ) ⟨le_add_of_nonneg_right hτ, le_rfl⟩
    simpa [sub_self, hγ0] using heq
  intro t ht
  have ht0 : 0 ≤ t - s := sub_nonneg.mpr ht
  have heqt : localODEFlow h R t s u₀ = γ (t - s) := by
    simpa [add_sub_cancel] using (hγ_eq (t - s) ht0).symm
  have hmem := hγ (t - s) ht0
  have hmemc : localODEFlow h R t s u₀ ∈ lyapunovSublevel V domV c := by
    rw [heqt]
    exact ⟨hmem.1, hmem.2.2.1.trans hu₀.2⟩
  have hmem_ball : localODEFlow h R t s u₀ ∈ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall (hball (lyapunovSublevel_mono V domV hc_le hmemc))
  refine ⟨hmemc, ?_⟩
  exact (hasDerivAt_localODEFlow hA1.contDiff hR s t u₀).congr_deriv
    (cutoffDrift_eq_on_closedBall h hR hmem_ball)

/-- Variational fundamental matrix `Φ(t, s, u₀) = D_{u₀} x(t, s, u₀)` (Eq. (4.6)). -/
noncomputable def variationalMatrix {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R t s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (fun u ↦ localODEFlow h R t s u) u₀

theorem variationalMatrix_def {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R t s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    variationalMatrix h R t s u₀ = fderiv ℝ (fun u ↦ localODEFlow h R t s u) u₀ := by rfl

@[simp]
theorem variationalMatrix_self {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    variationalMatrix h R s s u₀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [variationalMatrix_def]
  simp only [localODEFlow_self]
  exact fderiv_id

theorem differentiableAt_localODEFlow {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (t s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun u ↦ localODEFlow h R t s u) u₀ := by
  have hfn : (fun u ↦ localODEFlow h R t s u) =
      (TauCeti.flowOfLipschitz (cutoffDrift h R) (lipschitzWith_cutoffDrift_spec hh hR))
        (t - s) :=
    funext fun u ↦ localODEFlow_eq_flowOfLipschitz hh hR t s u
  rw [hfn]
  exact TauCeti.differentiable_flowOfLipschitz_apply (lipschitzWith_cutoffDrift_spec hh hR)
    ((contDiff_cutoffDrift hh hR).of_le (by norm_num)) (t - s) u₀

theorem hasDerivAt_variationalMatrix {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (s t : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ variationalMatrix h R τ s u₀)
      ((fderiv ℝ (cutoffDrift h R) (localODEFlow h R t s u₀)).comp
        (variationalMatrix h R t s u₀)) t := by
  let φ := TauCeti.flowOfLipschitz (cutoffDrift h R) (lipschitzWith_cutoffDrift_spec hh hR)
  have hfn : (fun τ ↦ variationalMatrix h R τ s u₀) = fun τ ↦ fderiv ℝ (φ (τ - s)) u₀ := by
    ext τ v
    rw [variationalMatrix_def]
    have hfun : (fun u ↦ localODEFlow h R τ s u) = φ (τ - s) :=
      funext fun u ↦ localODEFlow_eq_flowOfLipschitz hh hR τ s u
    rw [hfun]
  rw [hfn]
  have hd := (TauCeti.hasDerivAt_fderiv_flowOfLipschitz
    (lipschitzWith_cutoffDrift_spec hh hR)
    ((contDiff_cutoffDrift hh hR).of_le (by norm_num)) u₀ (t - s)).comp_sub_const t s
  refine hd.congr_deriv ?_
  rw [localODEFlow_eq_flowOfLipschitz hh hR t s u₀, variationalMatrix_def]
  have hfun : (fun u ↦ localODEFlow h R t s u) = φ (t - s) :=
    funext fun u ↦ localODEFlow_eq_flowOfLipschitz hh hR t s u
  rw [hfun]

theorem hasDerivAt_variationalMatrix_sublevel {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (hA1 : IsDriftAssump h xStar)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {domV B : Set (EuclideanSpace ℝ (Fin d))}
    {r r₀ ε ε₀ : ℝ} (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    {R : ℝ} (hR : 0 < R) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 R)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ lyapunovSublevel V domV r)
    {s t : ℝ} (ht : s ≤ t) :
    HasDerivAt (fun τ ↦ variationalMatrix h R τ s u₀)
      ((fderiv ℝ h (localODEFlow h R t s u₀)).comp (variationalMatrix h R t s u₀)) t := by
  have hmem := (localODEFlow_mem_sublevel_and_hasDerivAt hA1 hA4 hR hball le_rfl hu₀ t ht).1
  have hfd := fderiv_cutoffDrift_eq_on_ball h hR (hball hmem)
  exact (hasDerivAt_variationalMatrix hA1.contDiff hR s t u₀).congr_deriv (by rw [hfd])

theorem variationalMatrix_comp_flow {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) (t τ s : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) :
    variationalMatrix h R t s u₀ =
      (variationalMatrix h R t τ (localODEFlow h R τ s u₀)).comp
        (variationalMatrix h R τ s u₀) := by
  have hd1 := (differentiableAt_localODEFlow hh hR t τ (localODEFlow h R τ s u₀)).hasFDerivAt
  have hd2 := (differentiableAt_localODEFlow hh hR τ s u₀).hasFDerivAt
  have hcomp := (hd1.comp u₀ hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (localODEFlow_trans hh hR t τ s u).symm)
  rw [variationalMatrix_def, variationalMatrix_def, variationalMatrix_def]
  exact hcomp.fderiv

theorem variationalMatrix_eq_of_linearODE_Icc {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) {s b : ℝ} (hsb : s ≤ b) {u₀ : EuclideanSpace ℝ (Fin d)}
    {Y : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hY_init : Y s = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    (hY_deriv : ∀ τ ∈ Set.Icc s b,
      HasDerivWithinAt Y
        ((fderiv ℝ (cutoffDrift h R) (localODEFlow h R τ s u₀)).comp (Y τ))
        (Set.Icc s b) τ) :
    ∀ τ ∈ Set.Icc s b, Y τ = variationalMatrix h R τ s u₀ := by
  have hcont : Continuous fun τ ↦ fderiv ℝ (cutoffDrift h R) (localODEFlow h R τ s u₀) :=
    ((contDiff_cutoffDrift (hh.of_le (by norm_num)) hR).continuous_fderiv one_ne_zero).comp
      (continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_localODEFlow hh hR s τ u₀).continuousAt)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc s b) hcont.continuousOn
  let diff : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ Y τ - variationalMatrix h R τ s u₀
  let diff' : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ (fderiv ℝ (cutoffDrift h R) (localODEFlow h R τ s u₀)).comp (diff τ)
  have hdiff_deriv : ∀ τ ∈ Set.Icc s b, HasDerivWithinAt diff (diff' τ) (Set.Icc s b) τ := by
    intro τ hτ
    have h1 := hY_deriv τ hτ
    have h2 := (hasDerivAt_variationalMatrix hh hR s τ u₀).hasDerivWithinAt (s := Set.Icc s b)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    simp only [diff, diff', ContinuousLinearMap.comp_sub]
  have hbound : ∀ τ ∈ Set.Icc s b, ‖diff' τ‖ ≤ max M 0 * ‖diff τ‖ := fun τ hτ ↦ by
    calc ‖diff' τ‖
        ≤ ‖fderiv ℝ (cutoffDrift h R) (localODEFlow h R τ s u₀)‖ * ‖diff τ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max M 0 * ‖diff τ‖ :=
          mul_le_mul_of_nonneg_right ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _)
  have h0 : diff s = 0 := by simp [diff, hY_init]
  intro τ hτ
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hdiff_deriv
    hbound ⟨le_rfl, hsb⟩ h0 τ hτ)

theorem continuous_variationalMatrix {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : ContDiff ℝ 2 h)
    {R : ℝ} (hR : 0 < R) :
    Continuous fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      variationalMatrix h R p.1.1 p.1.2 p.2 := by
  let φ := TauCeti.flowOfLipschitz (cutoffDrift h R) (lipschitzWith_cutoffDrift_spec hh hR)
  have hφ_cd : ContDiff ℝ 2 (Function.uncurry φ) :=
    TauCeti.contDiff_flowOfLipschitz 1 (cutoffDrift h R) _ (contDiff_cutoffDrift hh hR)
  have heq : (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) ↦ variationalMatrix h R p.1.1 p.1.2 p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry φ) (p.1.1 - p.1.2, p.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
    ext ⟨⟨t, s⟩, u⟩ v
    rw [variationalMatrix_def]
    have hf1 : HasFDerivAt (fun x ↦ localODEFlow h R t s x)
        (fderiv ℝ (Function.uncurry φ) (t - s, u) |>.comp
          (ContinuousLinearMap.inr ℝ ℝ _)) u := by
      have hφ_at := ((hφ_cd.differentiable (by norm_num)) (t - s, u)).hasFDerivAt
      have hι : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (t - s, x))
          (ContinuousLinearMap.inr ℝ ℝ _) u := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id u)
      exact (hφ_at.comp u hι).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        exact localODEFlow_eq_flowOfLipschitz hh hR t s x)
    rw [hf1.fderiv]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).flip
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous.comp
    ((hφ_cd.continuous_fderiv (by norm_num)).comp
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)
        |>.prodMk continuous_snd))

/-- Interval approximation error `ρ_{n+1} = sup_{t ∈ [t_n, t_{n+1}]} ‖x̄(t) - x(t, t_{n₀}, x_{n₀})‖`
(Eq. (3.2)). -/
noncomputable def saApproxErr {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) : ℝ :=
  sSup ((fun t ↦
    ‖ProbabilityTheory.interpolatedPath a x t -
      localODEFlow h R t (ProbabilityTheory.stepClock a n₀) (x n₀)‖) ''
    Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1)))

theorem saApproxErr_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    saApproxErr h R a x n₀ n =
      sSup ((fun t ↦
        ‖ProbabilityTheory.interpolatedPath a x t -
          localODEFlow h R t (ProbabilityTheory.stepClock a n₀) (x n₀)‖) ''
        Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) := by
  rfl

theorem saApproxErr_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) :
    0 ≤ saApproxErr h R a x n₀ n := by
  rw [saApproxErr_def]
  exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _)

theorem norm_sub_le_saApproxErr {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiff ℝ 2 h) {R : ℝ} (hR : 0 < R) {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) :
    ‖ProbabilityTheory.interpolatedPath a x t -
      localODEFlow h R t (ProbabilityTheory.stepClock a n₀) (x n₀)‖ ≤
      saApproxErr h R a x n₀ n := by
  rw [saApproxErr_def]
  have hcont_interp : ContinuousOn (ProbabilityTheory.interpolatedPath a x)
      (Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) := by
    have haff : Continuous (fun u : ℝ ↦
        x n + ((u - ProbabilityTheory.stepClock a n) / a n) • (x (n + 1) - x n)) := by fun_prop
    exact haff.continuousOn.congr fun u hu ↦ ProbabilityTheory.interpolatedPath_eq_on_Icc ha x hu
  have hcont_flow : Continuous (fun u ↦ localODEFlow h R u
      (ProbabilityTheory.stepClock a n₀) (x n₀)) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_localODEFlow hh hR _ u _).continuousAt
  have hcont : ContinuousOn (fun u ↦ ‖ProbabilityTheory.interpolatedPath a x u -
      localODEFlow h R u (ProbabilityTheory.stepClock a n₀) (x n₀)‖)
      (Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) :=
    (hcont_interp.sub hcont_flow.continuousOn).norm
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨t, ht, rfl⟩

theorem saApproxErr_le {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R : ℝ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (x : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ n : ℕ)
    {B : ℝ}
    (hle : ∀ t ∈ Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1)),
      ‖ProbabilityTheory.interpolatedPath a x t -
        localODEFlow h R t (ProbabilityTheory.stepClock a n₀) (x n₀)‖ ≤ B) :
    saApproxErr h R a x n₀ n ≤ B := by
  rw [saApproxErr_def]
  refine csSup_le ?_ (by rintro _ ⟨t, ht, rfl⟩; exact hle t ht)
  refine ⟨_, ⟨ProbabilityTheory.stepClock a n, ⟨le_rfl, ?_⟩, rfl⟩⟩
  rw [ProbabilityTheory.stepClock_succ]; linarith [ha n]

/-- Equilibrium error `ρ^*_{n+1} = sup_{t ∈ [t_n, t_{n+1}]} ‖x̄(t) - x*‖` (Eq. (3.3)). -/
noncomputable def saEqErr {d : ℕ} (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  sSup ((fun t ↦ ‖ProbabilityTheory.interpolatedPath a x t - xStar‖) ''
    Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1)))

theorem saEqErr_def {d : ℕ} (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    saEqErr a x xStar n =
      sSup ((fun t ↦ ‖ProbabilityTheory.interpolatedPath a x t - xStar‖) ''
        Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) := by
  rfl

theorem saEqErr_nonneg {d : ℕ} (a : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 ≤ saEqErr a x xStar n := by
  rw [saEqErr_def]
  exact Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _)

theorem norm_sub_le_saEqErr {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) :
    ‖ProbabilityTheory.interpolatedPath a x t - xStar‖ ≤ saEqErr a x xStar n := by
  rw [saEqErr_def]
  have hcont_interp : ContinuousOn (ProbabilityTheory.interpolatedPath a x)
      (Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1))) := by
    have haff : Continuous (fun u : ℝ ↦
        x n + ((u - ProbabilityTheory.stepClock a n) / a n) • (x (n + 1) - x n)) := by fun_prop
    exact haff.continuousOn.congr fun u hu ↦ ProbabilityTheory.interpolatedPath_eq_on_Icc ha x hu
  exact le_csSup (isCompact_Icc.image_of_continuousOn
    (hcont_interp.sub continuousOn_const).norm).bddAbove ⟨t, ht, rfl⟩

theorem saEqErr_le {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    {B : ℝ}
    (hle : ∀ t ∈ Set.Icc (ProbabilityTheory.stepClock a n) (ProbabilityTheory.stepClock a (n + 1)),
      ‖ProbabilityTheory.interpolatedPath a x t - xStar‖ ≤ B) :
    saEqErr a x xStar n ≤ B := by
  rw [saEqErr_def]
  refine csSup_le ?_ (by rintro _ ⟨t, ht, rfl⟩; exact hle t ht)
  refine ⟨_, ⟨ProbabilityTheory.stepClock a n, ⟨le_rfl, ?_⟩, rfl⟩⟩
  rw [ProbabilityTheory.stepClock_succ]; linarith [ha n]

end CutoffFlow

end Papers.arxiv_1506_08657
