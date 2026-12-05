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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_1506_08657.Alekseev
public import Papers.arxiv_1506_08657.Defs
public import Papers.arxiv_1506_08657.ErrorBoundsFlow
public import Papers.arxiv_1506_08657.ErrorBoundsIterates
public import Papers.arxiv_1506_08657.MartingaleConc

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Main Concentration Bound and Section 3 / Section 6 Proofs

Formalization of Section 3 (Lemma 3.1), Section 6 (Theorems 6.1–6.3), and Section 1
(Theorem 1.1 and Corollary 1.1) of Thoppe and Borkar (`arXiv:1506.08657v6`).

## Source correspondence

* Eq. (3.1): `exists_stepClock_sub_mem_Icc`
* Lemma 3.1 / Eq. (3.5): `saEqErr_eq_max`, `intConcBound_ennreal`, `intConcBound`
* Theorem 6.1: `concBoundInSn_Mn_succ_ennreal`, `concBoundInSn_Mn_succ`
* Theorem 6.2: `bound_an_Mn_succ_pointwise`, `bound_an_Mn_succ_ennreal`,
  `bound_an_Mn_succ_finset`, `bound_an_Mn_succ`
* Theorem 6.3: `bound_saSn_pointwise`, `bound_saSn_ennreal`, `bound_saSn_finset`, `bound_saSn`
* Theorem 1.1: `saTimeThreshold`, `saStepThreshold`, `saTimeThreshold_isBigO`,
  `saStepThreshold_isBigO`, `mainResult_conc_bound_ennreal`, `mainResult_conc_bound`
* Corollary 1.1: `mainResult_corollary_ennreal`, `mainResult_corollary`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1506_08657

universe u

/-! ### 1. Time Partition Eq. (3.1), `saEqErr` Structure, and Lemma 3.1 (Eq. (3.5)) -/

section IntermediateBound

private lemma stepClock_sub_eq_sum_Ico {a : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    stepClock a n - stepClock a m = ∑ i ∈ Finset.Ico m n, a i := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [stepClock_succ, Finset.sum_Ico_succ_top hmk]; linarith

private lemma exists_mem_Icc_stepClock_of_mem {a : ℕ → ℝ} {n₀ n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (stepClock a n₀) (stepClock a n)) (hn : n₀ < n) :
    ∃ k ∈ Finset.Ico n₀ n, t ∈ Set.Icc (stepClock a k) (stepClock a (k + 1)) := by
  have hset : ∃ k : ℕ, n₀ ≤ k ∧ k < n ∧ t ≤ stepClock a (k + 1) :=
    ⟨n - 1, by omega, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact ht.2⟩
  classical
  set k := Nat.find hset; have hk := Nat.find_spec hset
  refine ⟨k, Finset.mem_Ico.mpr ⟨hk.1, hk.2.1⟩, ?_, hk.2.2⟩
  rcases eq_or_lt_of_le hk.1 with heq | hlt
  · dsimp only [k]; rw [← heq]; exact ht.1
  · have hnot := Nat.find_min hset (by omega : k - 1 < k); push Not at hnot
    have h1 := hnot (by omega) (by omega); rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.le

private lemma exists_stepClock_Icc_of_ge {a : ℕ → ℝ} (ha : IsStepAssump a) {m : ℕ} {t : ℝ}
    (ht : stepClock a m ≤ t) :
    ∃ n ≥ m, t ∈ Set.Icc (stepClock a n) (stepClock a (n + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp ha.tendsto_stepClock_atTop) t)
  have hset : ∃ k : ℕ, m ≤ k ∧ t ≤ stepClock a (k + 1) :=
    ⟨max m N, le_max_left m N, (hN (max m N) (le_max_right m N)).trans
      ((stepClock_strictMono ha.pos).monotone (Nat.le_succ _))⟩
  classical
  set n := Nat.find hset; have hn := Nat.find_spec hset
  refine ⟨n, hn.1, ?_, hn.2⟩
  rcases eq_or_lt_of_le hn.1 with heq | hlt
  · dsimp only [n]; rw [← heq]; exact ht
  · have hnot := Nat.find_min hset (by omega : n - 1 < n); push Not at hnot
    have h1 := hnot (by omega); rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.le

/-- Existence of `n₁ ≥ n₀` satisfying Eq. (3.1): `T ≤ t_{n₁+1} - t_{n₀} ≤ T + 1`. -/
theorem exists_stepClock_sub_mem_Icc {a : ℕ → ℝ} (ha : IsStepAssump a) (n₀ : ℕ) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ n₁ : ℕ, n₀ ≤ n₁ ∧ T ≤ stepClock a (n₁ + 1) - stepClock a n₀ ∧
      stepClock a (n₁ + 1) - stepClock a n₀ ≤ T + 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp ha.tendsto_stepClock_atTop) (stepClock a n₀ + T))
  have hset : ∃ k : ℕ, n₀ ≤ k ∧ T ≤ stepClock a (k + 1) - stepClock a n₀ :=
    ⟨max n₀ N, le_max_left n₀ N, by
      linarith [hN (max n₀ N) (le_max_right n₀ N),
        (stepClock_strictMono ha.pos).monotone (Nat.le_succ (max n₀ N))]⟩
  classical
  set n₁ := Nat.find hset; have hn₁ := Nat.find_spec hset
  refine ⟨n₁, hn₁.1, hn₁.2, ?_⟩
  rcases eq_or_lt_of_le hn₁.1 with heq | hlt
  · dsimp only [n₁]; rw [← heq, stepClock_succ, add_sub_cancel_left]; linarith [ha.le_one n₀]
  · have hnot := Nat.find_min hset (by omega : n₁ - 1 < n₁); push Not at hnot
    have hprev := hnot (by omega); rw [Nat.sub_add_cancel (by omega)] at hprev
    rw [stepClock_succ]; linarith [ha.le_one n₁]

/-- By affinity of `interpolatedPath` on `[t_n, t_{n+1}]`, `ρ^*_{n+1}` equals the endpoint maximum
`max ‖x_n - x*‖ ‖x_{n+1} - x*‖`. -/
theorem saEqErr_eq_max {d : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    saEqErr a x xStar n = max ‖x n - xStar‖ ‖x (n + 1) - xStar‖ := by
  have htn_le : stepClock a n ≤ stepClock a (n + 1) := by rw [stepClock_succ]; linarith [ha n]
  refine le_antisymm (saEqErr_le (fun k ↦ (ha k).le) x xStar n fun t ht ↦ ?_) (max_le
    (by simpa only [interpolatedPath_stepClock ha] using
      norm_sub_le_saEqErr ha x xStar n ⟨le_rfl, htn_le⟩)
    (by simpa only [interpolatedPath_stepClock ha] using
      norm_sub_le_saEqErr ha x xStar n ⟨htn_le, le_rfl⟩))
  let θ : ℝ := (t - stepClock a n) / a n
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (ha n).le
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr
    ((div_le_one (ha n)).mpr (by linarith [ht.2, stepClock_succ a n]))
  have hconv : interpolatedPath a x t - xStar =
      (1 - θ) • (x n - xStar) + θ • (x (n + 1) - xStar) := by
    rw [interpolatedPath_eq_on_Icc ha x ht]; change x n + θ • (x (n + 1) - x n) - xStar = _
    simp only [sub_smul, smul_sub, one_smul]; abel
  calc ‖interpolatedPath a x t - xStar‖
      ≤ (1 - θ) * ‖x n - xStar‖ + θ * ‖x (n + 1) - xStar‖ := by
        rw [hconv]; exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ0])
    _ ≤ (1 - θ) * max ‖x n - xStar‖ ‖x (n + 1) - xStar‖ +
          θ * max ‖x n - xStar‖ ‖x (n + 1) - xStar‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1θ)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max ‖x n - xStar‖ ‖x (n + 1) - xStar‖ := by ring

/-- `{ω | ε < ρ^*_{n+1}(ω)}` is `mΩ`-measurable whenever `x` is adapted and `a > 0`. -/
theorem measurableSet_saEqErr_gt {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyAdapted ℱ x)
    (xStar : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ε : ℝ) :
    MeasurableSet {ω : Ω | ε < saEqErr a (fun j ↦ x j ω) xStar n} := by
  refine measurableSet_lt measurable_const ?_
  rw [show (fun ω ↦ saEqErr a (fun j ↦ x j ω) xStar n) =
      fun ω ↦ max ‖x n ω - xStar‖ ‖x (n + 1) ω - xStar‖ from
    funext fun ω ↦ saEqErr_eq_max ha (fun j ↦ x j ω) xStar n]
  exact (((hx n).mono (ℱ.le n)).measurable.sub measurable_const).norm.max
    (((hx (n + 1)).mono (ℱ.le (n + 1))).measurable.sub measurable_const).norm

/-- `{ω | ∀ n ≥ m, ρ^*_{n+1}(ω) ≤ ε}` is `mΩ`-measurable whenever `x` is adapted and `a > 0`. -/
theorem measurableSet_forall_saEqErr_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {a : ℕ → ℝ} (ha : ∀ k, 0 < a k)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyAdapted ℱ x)
    (xStar : EuclideanSpace ℝ (Fin d)) (m : ℕ) (ε : ℝ) :
    MeasurableSet {ω : Ω | ∀ n ≥ m, saEqErr a (fun j ↦ x j ω) xStar n ≤ ε} := by
  rw [show {ω : Ω | ∀ n ≥ m, saEqErr a (fun j ↦ x j ω) xStar n ≤ ε} =
      (⋃ n ≥ m, {ω : Ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})ᶜ by ext ω; simp [not_lt]]
  exact (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_saEqErr_gt ha hx xStar n ε).compl

/-- Path-tail inclusion: if `t_{n₁+1} - t_{n₀} ≤ T + 1`, then controlling `ρ^*_{n+1} ≤ ε` for all
`n ≥ n₁ + 1` implies `‖x̄(t) - x*‖ ≤ ε` for all `t ≥ t_{n₀} + T + 1`. -/
theorem forall_saEqErr_le_subset_forall_norm_le {d : ℕ} {Ω : Type*} {a : ℕ → ℝ}
    (ha : IsStepAssump a) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) {n₀ n₁ : ℕ} {T ε : ℝ}
    (hupper : stepClock a (n₁ + 1) - stepClock a n₀ ≤ T + 1) :
    {ω : Ω | ∀ n ≥ n₁ + 1, saEqErr a (fun j ↦ x j ω) xStar n ≤ ε} ⊆
      {ω : Ω | ∀ t ≥ stepClock a n₀ + T + 1,
        ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε} := by
  intro ω hω t ht
  obtain ⟨n, hn, ht_cell⟩ := exists_stepClock_Icc_of_ge ha (m := n₁ + 1) (by linarith)
  exact (norm_sub_le_saEqErr ha.pos (fun j ↦ x j ω) xStar n ht_cell).trans (hω n hn)

private lemma intConcBound_set_subset {d : ℕ} {Ω : Type*}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {domV B : Set (EuclideanSpace ℝ (Fin d))} {r r₀ ε ε₀ Rcut : ℝ}
    (hA1 : IsDriftAssump h xStar) (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    (hR : 0 < Rcut) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {n₀ n₁ : ℕ} (hn₀₁ : n₀ ≤ n₁) :
    {ω : Ω | x n₀ ω ∈ B} ∩ (⋃ n ≥ n₁ + 1, {ω : Ω | ε < saEqErr a (fun j ↦ x j ω) xStar n}) ⊆
      (⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω : Ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
      (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω : Ω | ε < saEqErr a (fun j ↦ x j ω) xStar n}) := by
  intro ω ⟨hωB, hωEq⟩
  set xω : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ x j ω
  have hωr₀ : xω n₀ ∈ lyapunovSublevel V domV r₀ := hA4.B_subset_sublevel_r₀ hωB
  have hflow_r₀ : ∀ t ≥ stepClock a n₀,
      localODEFlow h Rcut t (stepClock a n₀) (xω n₀) ∈ lyapunovSublevel V domV r₀ := fun t ht ↦
    (localODEFlow_mem_sublevel_and_hasDerivAt hA1 hA4 hR hball hA4.r₀_lt_r.le hωr₀ t ht).1
  by_cases hcase : ∃ k : ℕ, n₀ ≤ k ∧ k ≤ n₁ ∧ ε₀ < saApproxErr h Rcut a xω n₀ k
  · classical
    left; let m := Nat.find hcase; have hm := Nat.find_spec hcase
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩, ?_,
      hA4.eps_le_eps₀.trans_lt hm.2.2⟩
    rw [mem_saEventG_iff]; intro t ht
    rcases eq_or_lt_of_le hm.1 with heq | hm_lt
    · dsimp only [m] at ht; rw [← heq] at ht
      rw [le_antisymm ht.2 ht.1, interpolatedPath_stepClock ha]
      exact lyapunovSublevel_mono V domV hA4.r₀_lt_r.le hωr₀
    · obtain ⟨k, hk, ht_cell⟩ := exists_mem_Icc_stepClock_of_mem ht hm_lt
      rw [Finset.mem_Ico] at hk
      have hnot := Nat.find_min hcase hk.2; push Not at hnot
      exact hA4.nbhd_subset_sublevel_r ⟨localODEFlow h Rcut t (stepClock a n₀) (xω n₀),
        hflow_r₀ t ht.1, (norm_sub_le_saApproxErr hA1.contDiff hR ha xω n₀ k ht_cell).trans
          (hnot hk.1 (hk.2.le.trans hm.2.1))⟩
  · push Not at hcase
    have hGn₁_succ : ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ (n₁ + 1) := by
      rw [mem_saEventG_iff]; intro t ht
      obtain ⟨k, hk, ht_cell⟩ := exists_mem_Icc_stepClock_of_mem ht (Nat.lt_succ_of_le hn₀₁)
      rw [Finset.mem_Ico] at hk
      exact hA4.nbhd_subset_sublevel_r ⟨localODEFlow h Rcut t (stepClock a n₀) (xω n₀),
        hflow_r₀ t ht.1, (norm_sub_le_saApproxErr hA1.contDiff hR ha xω n₀ k ht_cell).trans
          (hcase k hk.1 (Nat.le_of_lt_succ hk.2))⟩
    right
    have hex : ∃ k : ℕ, n₁ + 1 ≤ k ∧ ε < saEqErr a xω xStar k := by
      obtain ⟨k, hk, hgt⟩ := Set.mem_iUnion₂.mp hωEq; exact ⟨k, hk, hgt⟩
    classical
    let m := Nat.find hex; have hm := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨m, hm.1, ?_, hm.2⟩
    rw [mem_saEventG_iff]; intro t ht
    by_cases htle : t ≤ stepClock a (n₁ + 1)
    · exact (mem_saEventG_iff.mp hGn₁_succ) t ⟨ht.1, htle⟩
    · have hm_lt : n₁ + 1 < m := by
        by_contra hnot; linarith [(stepClock_strictMono ha).monotone (not_lt.mp hnot), ht.2]
      obtain ⟨k, hk, ht_cell⟩ := exists_mem_Icc_stepClock_of_mem ⟨(not_le.mp htle).le, ht.2⟩ hm_lt
      rw [Finset.mem_Ico] at hk
      have hnot := Nat.find_min hex hk.2; push Not at hnot
      exact lyapunovSublevel_mono V domV hA4.r₀_lt_r.le (hA4.B_subset_sublevel_r₀
        (hA4.closedBall_subset_B (by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (norm_sub_le_saEqErr ha xω xStar k ht_cell).trans (hnot hk.1))))

section IntConcTheorems

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV B : Set (EuclideanSpace ℝ (Fin d))} {r r₀ ε ε₀ Rcut : ℝ}
  {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ} {uL : ℝ} {n₀ n₁ : ℕ} {T : ℝ}

omit [IsProbabilityMeasure P] in
/-- Unconditional `ℝ≥0∞` intermediate concentration bound (Lemma 3.1, Eq. (3.5)). -/
theorem intConcBound_ennreal (hA1 : IsDriftAssump h xStar) (hA2 : IsStepAssump a)
    (hA3 : IsNoiseAssump P ℱ x M c₁ c₂ uL) (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    (hrec : IsSARecursion h a x M) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) (hn₀₁ : n₀ ≤ n₁)
    (hupper : stepClock a (n₁ + 1) - stepClock a n₀ ≤ T + 1) :
    P[|{ω | x n₀ ω ∈ B}]
        {ω | ∃ t ≥ stepClock a n₀ + T + 1,
          ε < ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖} ≤
      P[|{ω | x n₀ ω ∈ B}]
        ((⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
          {ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
        (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
          {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})) := by
  have hA3' := isNoiseAssump_iff.mp hA3
  have hx := stronglyAdapted_of_isSARecursion hA1.contDiff.continuous hrec hA3'.1 hA3'.2.1
  have hE₀_meas : MeasurableSet {ω : Ω | x n₀ ω ∈ B} :=
    hA4.measurableSet_B.preimage ((hx n₀).mono (ℱ.le n₀)).measurable
  have hstep1 : {ω : Ω | ∃ t ≥ stepClock a n₀ + T + 1,
      ε < ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖} ⊆
      ⋃ n ≥ n₁ + 1, {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n} := by
    intro ω ⟨t, ht, hgt⟩; by_contra hnot
    have hall : ∀ n ≥ n₁ + 1, saEqErr a (fun j ↦ x j ω) xStar n ≤ ε := fun n hn ↦ by
      by_contra hlt; exact hnot (Set.mem_iUnion₂.mpr ⟨n, hn, not_le.mp hlt⟩)
    exact (not_lt_of_ge (forall_saEqErr_le_subset_forall_norm_le hA2 x xStar hupper hall t ht)) hgt
  refine (measure_mono hstep1).trans ?_
  rw [cond_apply hE₀_meas, cond_apply hE₀_meas]
  exact mul_le_mul_right (measure_mono (Set.subset_inter Set.inter_subset_left
    (intConcBound_set_subset hA1 hA4 hR hball hA2.pos x hn₀₁))) _

/-- Intermediate concentration bound (Lemma 3.1, Eq. (3.5)) in `ℝ`. -/
theorem intConcBound (hA1 : IsDriftAssump h xStar) (hA2 : IsStepAssump a)
    (hA3 : IsNoiseAssump P ℱ x M c₁ c₂ uL) (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    (hrec : IsSARecursion h a x M) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hE₀ : P {ω | x n₀ ω ∈ B} ≠ 0) (hn₀₁ : n₀ ≤ n₁)
    (hupper : stepClock a (n₁ + 1) - stepClock a n₀ ≤ T + 1) :
    1 - (P[|{ω | x n₀ ω ∈ B}]).real
        ((⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
          {ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
        (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
          {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})) ≤
      (P[|{ω | x n₀ ω ∈ B}]).real
        {ω | ∀ t ≥ stepClock a n₀ + T + 1,
          ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε} := by
  have : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀
  have hA3' := isNoiseAssump_iff.mp hA3
  have hx := stronglyAdapted_of_isSARecursion hA1.contDiff.continuous hrec hA3'.1 hA3'.2.1
  have hE₀_meas : MeasurableSet {ω : Ω | x n₀ ω ∈ B} :=
    hA4.measurableSet_B.preimage ((hx n₀).mono (ℱ.le n₀)).measurable
  let P₀ := P[|{ω | x n₀ ω ∈ B}]
  let S_eq := {ω : Ω | ∀ n ≥ n₁ + 1, saEqErr a (fun j ↦ x j ω) xStar n ≤ ε}
  let U_err := (⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
      (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})
  have hle_real : P₀.real S_eqᶜ ≤ P₀.real U_err :=
    ENNReal.toReal_mono (measure_ne_top P₀ U_err) (by
      rw [show S_eqᶜ = ⋃ n ≥ n₁ + 1, {ω : Ω | ε < saEqErr a (fun j ↦ x j ω) xStar n} by
          ext ω; simp [S_eq], cond_apply hE₀_meas, cond_apply hE₀_meas]
      exact mul_le_mul_right (measure_mono (Set.subset_inter Set.inter_subset_left
        (intConcBound_set_subset hA1 hA4 hR hball hA2.pos x hn₀₁))) _)
  have hprob_compl := probReal_compl_eq_one_sub (μ := P₀)
    (measurableSet_forall_saEqErr_le hA2.pos hx xStar (n₁ + 1) ε)
  have hmono : P₀.real S_eq ≤ P₀.real {ω | ∀ t ≥ stepClock a n₀ + T + 1,
      ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε} :=
    measureReal_mono (forall_saEqErr_le_subset_forall_norm_le hA2 x xStar hupper)
  linarith

end IntConcTheorems

end IntermediateBound

/-! ### 2. Theorem 6.1: Reduction to `S_n` and `a_n ‖M_{n+1}‖²` -/

section ReductionToSnMn

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV B : Set (EuclideanSpace ℝ (Fin d))} {r r₀ ε ε₀ Rcut lam' κ Ktilde : ℝ}

private lemma concBoundInSn_Mn_succ_set_subset {Ω : Type*} {K lam : ℝ}
    {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {n₀ n₁ : ℕ} {T : ℝ}
    (ha : ∀ k, 0 < a k) (hKpos : 0 < K) (hlam : 0 < lam) (hε : 0 < ε) (hn₀₁ : n₀ ≤ n₁)
    (hT_low : T ≤ stepClock a (n₁ + 1) - stepClock a n₀)
    (ha_small : ∀ n ≥ n₀, a n ≤ ε / (4 * K))
    (hT_small : Real.exp (-lam * T) ≤ ε / (4 * K))
    (hbound : ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {ω : Ω}, ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
        saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n ≤
          K * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1)) ∧
        saEqErr a (fun j ↦ x j ω) xStar n ≤
          K * (‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ +
            saSupIco a n₀ (n + 1) +
            saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1) +
            Real.exp (-lam * (stepClock a n - stepClock a n₀)))) :
    (⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω : Ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
      (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω : Ω | ε < saEqErr a (fun j ↦ x j ω) xStar n}) ⊆
      (⋃ m : ℕ, saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
        {ω : Ω | ε / (4 * K) <
          ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖}) ∪
      (⋃ m : ℕ, saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
        {ω : Ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2}) := by
  let U := (⋃ m : ℕ, saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
      {ω : Ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖}) ∪
    (⋃ m : ℕ, saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
      {ω : Ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2})
  have hsup_a : ∀ n ≥ n₀, saSupIco a n₀ (n + 1) ≤ ε / (4 * K) := fun n hn ↦
    saSupIco_succ_le hn fun k hk ↦ ha_small k (Finset.mem_Icc.mp hk).1
  have hstep : ∀ {n : ℕ} {ω : Ω}, n₀ ≤ n → ω ∈ saEventG a x (lyapunovSublevel V domV r) n₀ n →
      (ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ ∨
        ε / (4 * K) < saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1)) → ω ∈ U := by
    intro n ω hn hGn hdisj
    rcases hdisj with hSn | hM
    · left; refine Set.mem_iUnion.mpr ⟨n - n₀, ?_⟩; rw [Nat.add_sub_of_le hn]; exact ⟨hGn, hSn⟩
    · right; rw [saSupIco_succ_eq_sup' hn, Finset.lt_sup'_iff] at hM
      obtain ⟨k, hk, hkM⟩ := hM; rw [Finset.mem_Icc] at hk
      refine Set.mem_iUnion.mpr ⟨k - n₀, ?_⟩; rw [Nat.add_sub_of_le hk.1]
      exact ⟨saEventG_antitone (fun j ↦ (ha j).le) x _ hk.2 hGn, hkM⟩
  intro ω hω; rcases hω with h1 | h2
  · obtain ⟨n, hn, hGn, hrho⟩ := Set.mem_iUnion₂.mp h1
    rw [Finset.mem_Icc] at hn; change ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n at hrho
    have hb := (hbound hn.1 hGn).1; have hsa := hsup_a n hn.1
    refine hstep hn.1 hGn ?_; by_contra hnot; push Not at hnot
    have hsum : ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ + saSupIco a n₀ (n + 1) +
        saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1) ≤ 3 * (ε / (4 * K)) := by linarith
    have : K * (3 * (ε / (4 * K))) = 3 / 4 * ε := by field_simp [hKpos.ne']
    linarith [mul_le_mul_of_nonneg_left hsum hKpos.le]
  · obtain ⟨n, hn, hGn, hrhoStar⟩ := Set.mem_iUnion₂.mp h2
    change ε < saEqErr a (fun j ↦ x j ω) xStar n at hrhoStar
    have hn₀n : n₀ ≤ n := by omega
    have hb := (hbound hn₀n hGn).2; have hsa := hsup_a n hn₀n
    have hexp_le : Real.exp (-lam * (stepClock a n - stepClock a n₀)) ≤ ε / (4 * K) :=
      (Real.exp_le_exp.mpr (by
        have := hT_low.trans (sub_le_sub_right ((stepClock_strictMono ha).monotone hn) _)
        nlinarith)).trans hT_small
    refine hstep hn₀n hGn ?_; by_contra hnot; push Not at hnot
    have hsum : ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖ + saSupIco a n₀ (n + 1) +
        saSupIco (fun k ↦ a k * ‖M (k + 1) ω‖ ^ 2) n₀ (n + 1) +
        Real.exp (-lam * (stepClock a n - stepClock a n₀)) ≤ 4 * (ε / (4 * K)) := by linarith
    have : K * (4 * (ε / (4 * K))) = ε := by field_simp [hKpos.ne']
    linarith [mul_le_mul_of_nonneg_left hsum hKpos.le]

section ReductionTheorems

variable (hA1 : IsDriftAssump h xStar) (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
  (hR : 0 < Rcut) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
  (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
  (hexp : ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t))

include hA1 hA4 hR hball hlam' hκ0 hκ1 hKtilde hexp

/-- **Theorem 6.1** (unconditional `ℝ≥0∞` form). -/
theorem concBoundInSn_Mn_succ_ennreal :
    ∃ K > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (a : ℕ → ℝ), IsStepAssump a →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n₁ : ℕ} {T : ℝ}, n₀ ≤ n₁ → T ≤ stepClock a (n₁ + 1) - stepClock a n₀ →
        (∀ n ≥ n₀, a n ≤ ε / (4 * K)) →
        Real.exp (-decayRateLambda Ktilde lam' κ * T) ≤ ε / (4 * K) →
        P[|{ω | x n₀ ω ∈ B}]
            ((⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
              {ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
            (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
              {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})) ≤
          (∑' m : ℕ, P[|{ω | x n₀ ω ∈ B}]
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) <
                ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})) +
          (∑' m : ℕ, P[|{ω | x n₀ ω ∈ B}]
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2})) := by
  obtain ⟨K, hKpos, hbound⟩ := bound_saApproxErr_and_saEqErr_of_isLyapunovAssump hA1 hA4 hR hball
    hlam' hκ0 hκ1 hKtilde hexp
  refine ⟨K, hKpos, fun {Ω _} P a ha x M hrec {n₀ n₁ T} hn₀₁ hT_low ha_small hT_small ↦ ?_⟩
  have hsub := concBoundInSn_Mn_succ_set_subset (h := h) (xStar := xStar) (V := V) (domV := domV)
    (r := r) (Rcut := Rcut) ha.pos hKpos (decayRateLambda_pos hKtilde hlam' hκ1) hA4.eps_pos
    hn₀₁ hT_low ha_small hT_small
    (fun {_} hn {_} hω ↦ hbound a (fun k ↦ ⟨ha.pos k, ha.le_one k⟩) x M hrec hn hω)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_iUnion_le _) (measure_iUnion_le _)))

/-- **Theorem 6.1** (`ℝ` form under `Summable` of both RHS series). -/
theorem concBoundInSn_Mn_succ :
    ∃ K > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : ℕ → ℝ), IsStepAssump a →
      ∀ (x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)), IsSARecursion h a x M →
      ∀ {n₀ n₁ : ℕ} {T : ℝ}, P {ω | x n₀ ω ∈ B} ≠ 0 → n₀ ≤ n₁ →
        T ≤ stepClock a (n₁ + 1) - stepClock a n₀ →
        (∀ n ≥ n₀, a n ≤ ε / (4 * K)) →
        Real.exp (-decayRateLambda Ktilde lam' κ * T) ≤ ε / (4 * K) →
        Summable (fun m : ℕ ↦ (P[|{ω | x n₀ ω ∈ B}]).real
          (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
            {ω | ε / (4 * K) <
              ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})) →
        Summable (fun m : ℕ ↦ (P[|{ω | x n₀ ω ∈ B}]).real
          (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
            {ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2})) →
        (P[|{ω | x n₀ ω ∈ B}]).real
            ((⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
              {ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
            (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
              {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})) ≤
          (∑' m : ℕ, (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) <
                ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})) +
          (∑' m : ℕ, (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2})) := by
  obtain ⟨K, hKpos, henn⟩ := concBoundInSn_Mn_succ_ennreal hA1 hA4 hR hball hlam' hκ0 hκ1 hKtilde
    hexp
  refine ⟨K, hKpos, fun {Ω _} P _ a ha x M hrec {n₀ n₁ T} hE₀ hn₀₁ hT_low ha_small hT_small
      hsum1 hsum2 ↦ ?_⟩
  have : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀
  let P₀ := P[|{ω | x n₀ ω ∈ B}]
  have h1 := henn P a ha x M hrec hn₀₁ hT_low ha_small hT_small
  have htsum : ∀ {f : ℕ → Set Ω}, Summable (fun m ↦ P₀.real (f m)) →
      (∑' m : ℕ, P₀ (f m)) = ENNReal.ofReal (∑' m : ℕ, P₀.real (f m)) := fun hsf ↦ by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsf]
    exact tsum_congr fun _ ↦ (ENNReal.ofReal_toReal (measure_ne_top P₀ _)).symm
  rw [htsum hsum1, htsum hsum2, ← ENNReal.ofReal_add (tsum_nonneg fun _ ↦ measureReal_nonneg)
    (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h1
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (add_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)
    (tsum_nonneg fun _ ↦ measureReal_nonneg))] at h2

end ReductionTheorems

end ReductionToSnMn

/-! ### 3. Shared Conditional Tail Helper and Theorem 6.2 -/

section BoundAnMn

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV : Set (EuclideanSpace ℝ (Fin d))} {r K : ℝ}
  {c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ} {uL : ℝ}

/-- Compact-sublevel uniform bounds `0 < c₁ ≤ C₁_sup` and `0 < C₂_inf ≤ c₂` on `V^r`. -/
private lemma exists_noise_tail_bounds_on_sublevel
    (hxStar : xStar ∈ lyapunovSublevel V domV r) (hK : IsCompact (lyapunovSublevel V domV r))
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hc₁_pos : ∀ y, 0 < c₁ y)
    (hc₂_pos : ∀ y, 0 < c₂ y) :
    ∃ C₁_sup > (0 : ℝ), ∃ C₂_inf > (0 : ℝ),
      ∀ y ∈ lyapunovSublevel V domV r, c₁ y ≤ C₁_sup ∧ C₂_inf ≤ c₂ y := by
  have hne : (lyapunovSublevel V domV r).Nonempty := ⟨xStar, hxStar⟩
  obtain ⟨y₁, _, hy₁_max⟩ := hK.exists_isMaxOn hne hc₁.continuousOn
  obtain ⟨y₂, _, hy₂_min⟩ := hK.exists_isMinOn hne hc₂.continuousOn
  exact ⟨c₁ y₁, hc₁_pos y₁, c₂ y₂, hc₂_pos y₂, fun y hy ↦ ⟨hy₁_max hy, hy₂_min hy⟩⟩

/-- Key conditional tail inequality on any `ℱ k`-measurable `F ⊆ G_k`: for `u ≥ max 0 uL`,
`P.real (F ∩ {u < ‖M (k + 1)‖}) ≤ C₁_sup * exp (-C₂_inf * u) * P.real F`. -/
private lemma measure_inter_norm_gt_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₁_sup C₂_inf : ℝ}
    (ha : ∀ j, 0 < a j) (hA3 : IsNoiseAssump P ℱ x M c₁ c₂ uL) (hC₁ : 0 < C₁_sup)
    (htail : ∀ y ∈ lyapunovSublevel V domV r, c₁ y ≤ C₁_sup ∧ C₂_inf ≤ c₂ y)
    {n₀ k : ℕ} (hk : n₀ ≤ k) {F : Set Ω} (hF_meas : MeasurableSet[ℱ k] F)
    (hF_sub : F ⊆ saEventG a x (lyapunovSublevel V domV r) n₀ k)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : uL ≤ u) :
    P.real (F ∩ {ω | u < ‖M (k + 1) ω‖}) ≤ C₁_sup * Real.exp (-C₂_inf * u) * P.real F := by
  have hA3' := isNoiseAssump_iff.mp hA3
  let S := {ω : Ω | u < ‖M (k + 1) ω‖}; let f : Ω → ℝ := fun ω ↦ if u < ‖M (k + 1) ω‖ then 1 else 0
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    (((hA3'.2.1.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).measurable.norm)
  have hf_eq : f = S.indicator 1 := funext fun _ ↦ by simp [f, S, Set.indicator_apply]
  have hf_int : Integrable f P := by rw [hf_eq]; exact (integrable_const (1 : ℝ)).indicator hS_meas
  have hlhs : ∫ ω in F, f ω ∂P = P.real (F ∩ S) := by
    rw [hf_eq, setIntegral_indicator hS_meas]; simp
  have hae_on : ∀ᵐ ω ∂(P.restrict F), P[f | ℱ k] ω ≤ C₁_sup * Real.exp (-C₂_inf * u) := by
    filter_upwards [ae_restrict_of_ae (hA3'.2.2.2.2.2.2 k u hu),
      ae_restrict_mem (ℱ.le k F hF_meas)] with ω hle hωF
    have ⟨hc1_le, hc2_ge⟩ := htail (x k ω) (saEventG_mem_iterate ha hk le_rfl (hF_sub hωF))
    exact hle.trans (mul_le_mul hc1_le (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le hC₁.le)
  rw [← hlhs, ← setIntegral_condExp (ℱ.le k) hf_int hF_meas]
  exact (integral_mono_ae integrable_condExp.integrableOn integrableOn_const hae_on).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm])

section BoundAnMnTheorems

variable (hh : Continuous h) (hr : 0 < r) (hxStar : xStar ∈ domV) (hV0 : V xStar = 0)
  (hK_comp : IsCompact (lyapunovSublevel V domV r)) (hKpos : 0 < K)
  (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hc₁_pos : ∀ y, 0 < c₁ y) (hc₂_pos : ∀ y, 0 < c₂ y)

include hh hr hxStar hV0 hK_comp hKpos hc₁ hc₂ hc₁_pos hc₂_pos

/-- Single-index bound for **Theorem 6.2**, valid for all `n ≥ n₀` and all
`ε > 0` with uniform constants `K₁₂ > 0`, `K₁₃ > 0` independent of `ε, n₀, n, a, x, M`. -/
theorem bound_an_Mn_succ_pointwise :
    ∃ K₁₂ > (0 : ℝ), ∃ K₁₃ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        (∀ k, 0 < a k) → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ n : ℕ}, 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 → n₀ ≤ n →
          (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
              {ω | ε / (4 * K) < a n * ‖M (n + 1) ω‖ ^ 2}) ≤
            K₁₂ * Real.exp (-K₁₃ * √ε / √(a n)) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨C₁_sup, hC₁, C₂_inf, hC₂, htail⟩ :=
    exists_noise_tail_bounds_on_sublevel hxStar_sub hK_comp hc₁ hc₂ hc₁_pos hc₂_pos
  let K₁₂ := max C₁_sup (Real.exp (C₂_inf * max 0 uL)); let K₁₃ := C₂_inf / (2 * √K)
  refine ⟨K₁₂, hC₁.trans_le (le_max_left _ _), K₁₃,
    div_pos hC₂ (mul_pos two_pos (Real.sqrt_pos.mpr hKpos)),
    fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀ n} hε hE₀ hn ↦ ?_⟩
  have : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀
  let P₀ := P[|{ω | x n₀ ω ∈ B}]; let u := √ε / (2 * √K * √(a n))
  have hu_pos : 0 < u := by have := ha n; positivity
  have hexp_eq : -C₂_inf * u = -K₁₃ * √ε / √(a n) := by dsimp only [u, K₁₃]; ring
  have hset_eq : {ω : Ω | ε / (4 * K) < a n * ‖M (n + 1) ω‖ ^ 2} = {ω : Ω | u < ‖M (n + 1) ω‖} := by
    ext ω
    have hu_sq : u ^ 2 = ε / (4 * K * a n) := by
      dsimp only [u]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le,
        Real.sq_sqrt hKpos.le, Real.sq_sqrt (ha n).le]; ring
    have ha_mul : a n * (ε / (4 * K * a n)) = ε / (4 * K) := by field_simp [(ha n).ne']
    simp only [Set.mem_ofPred_eq]; constructor
    · intro hlt; by_contra hle
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hle) 2
      rw [hu_sq] at hsq; linarith [mul_le_mul_of_nonneg_left hsq (ha n).le]
    · intro hlt
      have hsq : u ^ 2 < ‖M (n + 1) ω‖ ^ 2 := by nlinarith [norm_nonneg (M (n + 1) ω)]
      rw [hu_sq] at hsq; linarith [mul_lt_mul_of_pos_left hsq (ha n)]
  rw [hset_eq, ← hexp_eq]
  by_cases hu : uL ≤ u
  · have hA3' := isNoiseAssump_iff.mp hA3
    have hx := stronglyAdapted_of_isSARecursion hh hrec hA3'.1 hA3'.2.1
    let E₀ := {ω : Ω | x n₀ ω ∈ B}; let G := saEventG a x (lyapunovSublevel V domV r) n₀ n
    have hE₀_meas : MeasurableSet[ℱ n] E₀ := hB.preimage ((hx n₀).mono (ℱ.mono hn)).measurable
    have hF_meas := hE₀_meas.inter (measurableSet_saEventG ha hx hK_comp.isClosed hn)
    have hP_le := measure_inter_norm_gt_le ha hA3 hC₁ htail hn hF_meas Set.inter_subset_right
      hu_pos.le hu
    have hE₀_pos : 0 < P.real E₀ := ENNReal.toReal_pos hE₀ (measure_ne_top P _)
    have hF_le : P.real (E₀ ∩ G) ≤ P.real E₀ := measureReal_mono Set.inter_subset_left
    have hcond_eq : P₀.real (G ∩ {ω | u < ‖M (n + 1) ω‖}) =
        (P.real E₀)⁻¹ * P.real ((E₀ ∩ G) ∩ {ω | u < ‖M (n + 1) ω‖}) := by
      simp only [P₀, E₀, Measure.real, cond_apply (ℱ.le n _ hE₀_meas),
        ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_assoc]
    rw [hcond_eq]
    calc (P.real E₀)⁻¹ * P.real ((E₀ ∩ G) ∩ {ω | u < ‖M (n + 1) ω‖})
        ≤ (P.real E₀)⁻¹ * (C₁_sup * Real.exp (-C₂_inf * u) * P.real (E₀ ∩ G)) := by gcongr
      _ ≤ (P.real E₀)⁻¹ * (C₁_sup * Real.exp (-C₂_inf * u) * P.real E₀) := by gcongr
      _ = C₁_sup * Real.exp (-C₂_inf * u) := by field_simp [hE₀_pos.ne']
      _ ≤ K₁₂ * Real.exp (-C₂_inf * u) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hu_lt : u < max 0 uL := (not_le.mp hu).trans_le (le_max_right 0 uL)
    have hprob1 : P₀.real (saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
        {ω | u < ‖M (n + 1) ω‖}) ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P₀))).trans_eq ENNReal.toReal_one
    exact hprob1.trans <| (show (1 : ℝ) ≤ Real.exp (C₂_inf * max 0 uL) * Real.exp (-C₂_inf * u) by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Theorem 6.2** (unconditional `ℝ≥0∞` series form). -/
theorem bound_an_Mn_succ_ennreal :
    ∃ K₁₂ > (0 : ℝ), ∃ K₁₃ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        (∀ k, 0 < a k) → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ : ℕ}, 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 →
          (∑' m : ℕ, P[|{ω | x n₀ ω ∈ B}]
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2})) ≤
            ∑' m : ℕ, ENNReal.ofReal (K₁₂ * Real.exp (-K₁₃ * √ε / √(a (n₀ + m)))) := by
  obtain ⟨K₁₂, hK₁₂, K₁₃, hK₁₃, hpt⟩ :=
    bound_an_Mn_succ_pointwise (uL := uL) hh hr hxStar hV0 hK_comp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨K₁₂, hK₁₂, K₁₃, hK₁₃, fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀} hε hE₀ ↦ ?_⟩
  have : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀
  refine Summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable CompleteLattice.summable
  rw [← ENNReal.ofReal_toReal (measure_ne_top P[|{ω | x n₀ ω ∈ B}] _)]
  exact ENNReal.ofReal_le_ofReal (hpt hB ha hA3 hrec hε hE₀ (Nat.le_add_right n₀ m))

/-- **Theorem 6.2** (finite partial-sum `ℝ` form without `Summable`). -/
theorem bound_an_Mn_succ_finset :
    ∃ K₁₂ > (0 : ℝ), ∃ K₁₃ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        (∀ k, 0 < a k) → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ : ℕ} (s : Finset ℕ), 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 →
          ∑ m ∈ s, (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2}) ≤
            K₁₂ * ∑ m ∈ s, Real.exp (-K₁₃ * √ε / √(a (n₀ + m))) := by
  obtain ⟨K₁₂, hK₁₂, K₁₃, hK₁₃, hpt⟩ :=
    bound_an_Mn_succ_pointwise (uL := uL) hh hr hxStar hV0 hK_comp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨K₁₂, hK₁₂, K₁₃, hK₁₃, fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀} s hε hE₀ ↦ ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ ↦ hpt hB ha hA3 hrec hε hE₀ (Nat.le_add_right n₀ m)

/-- **Theorem 6.2** (`ℝ` `tsum` form under `Summable` of the RHS). -/
theorem bound_an_Mn_succ :
    ∃ K₁₂ > (0 : ℝ), ∃ K₁₃ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        (∀ k, 0 < a k) → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ : ℕ}, 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 →
          Summable (fun m : ℕ ↦ Real.exp (-K₁₃ * √ε / √(a (n₀ + m)))) →
          (∑' m : ℕ, (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) < a (n₀ + m) * ‖M (n₀ + m + 1) ω‖ ^ 2})) ≤
            K₁₂ * ∑' m : ℕ, Real.exp (-K₁₃ * √ε / √(a (n₀ + m))) := by
  obtain ⟨K₁₂, hK₁₂, K₁₃, hK₁₃, hpt⟩ :=
    bound_an_Mn_succ_pointwise (uL := uL) hh hr hxStar hV0 hK_comp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨K₁₂, hK₁₂, K₁₃, hK₁₃,
    fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀} hε hE₀ hsum ↦ ?_⟩
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun m ↦ hpt hB ha hA3 hrec hε hE₀ (Nat.le_add_right n₀ m)) (hsum.mul_left K₁₂)
  rw [← tsum_mul_left]
  exact hsum_lhs.tsum_le_tsum (fun m ↦ hpt hB ha hA3 hrec hε hE₀ (Nat.le_add_right n₀ m))
    (hsum.mul_left K₁₂)

end BoundAnMnTheorems

end BoundAnMn

/-! ### 4. Theorem 6.3: Concentration Bound for `S_n` -/

section BoundSn

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV : Set (EuclideanSpace ℝ (Fin d))} {r Rcut lam' κ Ktilde K : ℝ}
  {c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ} {uL : ℝ}

/-- Improper integral `∫⁻ t in Ioi U₀, ofReal (1 / t ^ 2) = ofReal (1 / U₀)` for `U₀ > 0`. -/
private lemma lintegral_inv_sq_Ioi {U₀ : ℝ} (hU₀ : 0 < U₀) :
    ∫⁻ t in Set.Ioi U₀, ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (1 / U₀) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2 : ℝ)) (Set.Ioi U₀) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hU₀).congr_fun
      (fun t ht ↦ by dsimp only; rw [Real.rpow_neg (hU₀.trans ht).le, Real.rpow_two, one_div])
      measurableSet_Ioi
  have hderiv : ∀ t ∈ Set.Ici U₀, HasDerivAt (fun x : ℝ ↦ -(1 / x)) (1 / t ^ 2) t := fun t ht ↦
    ((((hasDerivAt_id t).inv (hU₀.trans_le ht).ne').neg).congr_deriv
      (by simp [one_div]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [one_div])
  have hlim : Tendsto (fun x : ℝ ↦ -(1 / x)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg
  have hint_eq : ∫ t in Set.Ioi U₀, (1 / t ^ 2 : ℝ) = 1 / U₀ := by
    simpa [sub_neg_eq_add, zero_add] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ by positivity), hint_eq]

/-- Layer-cake exponential moment bound on `F ∈ ℱ k`:
`∫⁻ ω in F, ofReal (exp (δ * ‖(G k).indicator (M (k + 1)) ω‖)) ∂P ≤ ofReal C_mgf * P F`. -/
private lemma setLIntegral_exp_indicator_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₁_sup C₂_inf : ℝ}
    (hh : Continuous h) (ha : ∀ j, 0 < a j) (hK_comp : IsCompact (lyapunovSublevel V domV r))
    (hA3 : IsNoiseAssump P ℱ x M c₁ c₂ uL) (hrec : IsSARecursion h a x M)
    (hC₁ : 0 < C₁_sup) (hC₂ : 0 < C₂_inf)
    (htail : ∀ y ∈ lyapunovSublevel V domV r, c₁ y ≤ C₁_sup ∧ C₂_inf ≤ c₂ y)
    {n₀ k : ℕ} (hk : n₀ ≤ k) {F : Set Ω} (hF_meas : MeasurableSet[ℱ k] F) :
    let δ := C₂_inf / 2; let U₀ := Real.exp (δ * max uL 1); let C_mgf := U₀ + C₁_sup / U₀ + 1
    let Xk := (saEventG a x (lyapunovSublevel V domV r) n₀ k).indicator (M (k + 1))
    ∫⁻ ω in F, ENNReal.ofReal (Real.exp (δ * ‖Xk ω‖)) ∂P ≤ ENNReal.ofReal C_mgf * P F := by
  intro δ U₀ C_mgf Xk
  have hδ : 0 < δ := by positivity
  have hU₀_pos : 0 < U₀ := Real.exp_pos _
  have hA3' := isNoiseAssump_iff.mp hA3
  have hx := stronglyAdapted_of_isSARecursion hh hrec hA3'.1 hA3'.2.1
  let G := saEventG a x (lyapunovSublevel V domV r) n₀ k
  have hG_meas_k : MeasurableSet[ℱ k] G := measurableSet_saEventG ha hx hK_comp.isClosed hk
  have hG_meas : MeasurableSet G := ℱ.le k G hG_meas_k
  have hF_m : MeasurableSet F := ℱ.le k F hF_meas
  have hsplit : ∫⁻ ω in F, ENNReal.ofReal (Real.exp (δ * ‖Xk ω‖)) ∂P =
      (∫⁻ ω in F ∩ G, ENNReal.ofReal (Real.exp (δ * ‖M (k + 1) ω‖)) ∂P) +
      (∫⁻ ω in F ∩ Gᶜ, ENNReal.ofReal (Real.exp (δ * ‖(0 : EuclideanSpace ℝ (Fin d))‖)) ∂P) := by
    rw [← lintegral_add_compl _ hG_meas, Measure.restrict_restrict hG_meas,
      Measure.restrict_restrict hG_meas.compl, Set.inter_comm G F, Set.inter_comm Gᶜ F]
    congr 1
    · exact setLIntegral_congr_fun (hF_m.inter hG_meas) fun _ hω ↦ by
        dsimp only [Xk]; rw [Set.indicator_of_mem hω.2]
    · exact setLIntegral_congr_fun (hF_m.inter hG_meas.compl) fun _ hω ↦ by
        dsimp only [Xk]; rw [Set.indicator_of_notMem hω.2]
  have hpart2 : ∫⁻ ω in F ∩ Gᶜ,
      ENNReal.ofReal (Real.exp (δ * ‖(0 : EuclideanSpace ℝ (Fin d))‖)) ∂P ≤ P F := by
    simpa [norm_zero, setLIntegral_one] using measure_mono (μ := P) Set.inter_subset_left
  have hpart1 : ∫⁻ ω in F ∩ G, ENNReal.ofReal (Real.exp (δ * ‖M (k + 1) ω‖)) ∂P ≤
      ENNReal.ofReal (U₀ + C₁_sup / U₀) * P F := by
    let ν := P.restrict (F ∩ G)
    have hg_meas : Measurable fun ω ↦ Real.exp (δ * ‖M (k + 1) ω‖) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (((hA3'.2.1.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).measurable.norm))
    have hlayer := lintegral_eq_lintegral_meas_lt ν
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hg_meas.aemeasurable
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) U₀) (Set.Ioi U₀) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hpart1a : ∫⁻ t in Set.Ioc (0 : ℝ) U₀, ν {ω | t < Real.exp (δ * ‖M (k + 1) ω‖)} ≤
        ENNReal.ofReal U₀ * P (F ∩ G) :=
      (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
        (measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _)).trans_eq
        (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm])
    have hpart1b : ∫⁻ t in Set.Ioi U₀, ν {ω | t < Real.exp (δ * ‖M (k + 1) ω‖)} ≤
        ENNReal.ofReal (C₁_sup / U₀) * P (F ∩ G) := by
      have hpt : ∀ t ∈ Set.Ioi U₀, ν {ω | t < Real.exp (δ * ‖M (k + 1) ω‖)} ≤
          ENNReal.ofReal (C₁_sup * (1 / t ^ 2)) * P (F ∩ G) := fun t ht ↦ by
        have ht_pos : 0 < t := hU₀_pos.trans ht; let u := Real.log t / δ
        have hu_gt1 : max uL 1 < u := (lt_div_iff₀' hδ).mpr (by
          rw [← Real.log_exp (δ * max uL 1)]; exact Real.log_lt_log hU₀_pos ht)
        have hset_eq : {ω | t < Real.exp (δ * ‖M (k + 1) ω‖)} = {ω | u < ‖M (k + 1) ω‖} := by
          ext ω; simp only [Set.mem_ofPred_eq, u]
          rw [div_lt_iff₀' hδ, ← Real.log_lt_iff_lt_exp ht_pos]
        have htail_t := measure_inter_norm_gt_le ha hA3 hC₁ htail hk
          (hF_meas.inter hG_meas_k) Set.inter_subset_right
          ((zero_le_one.trans (le_max_right uL 1)).trans hu_gt1.le)
          ((le_max_left uL 1).trans hu_gt1.le)
        rw [show Real.exp (-C₂_inf * u) = 1 / t ^ 2 by
          rw [show -C₂_inf * u = -(2 * Real.log t) by dsimp only [u, δ]; field_simp [hC₂.ne'],
            Real.exp_neg, two_mul, Real.exp_add, Real.exp_log ht_pos, sq, one_div]] at htail_t
        rw [hset_eq, Measure.restrict_apply' (hF_m.inter hG_meas), Set.inter_comm,
          ← ENNReal.ofReal_toReal (measure_ne_top P _),
          ← ENNReal.ofReal_toReal (measure_ne_top P (F ∩ G)), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal htail_t
      refine (setLIntegral_mono' measurableSet_Ioi hpt).trans_eq ?_
      rw [lintegral_mul_const _ (by measurability),
        setLIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ ENNReal.ofReal_mul hC₁.le),
        lintegral_const_mul _ (by measurability), lintegral_inv_sq_Ioi hU₀_pos,
        ← ENNReal.ofReal_mul hC₁.le, mul_one_div]
    rw [hlayer, ← Set.Ioc_union_Ioi_eq_Ioi hU₀_pos.le, lintegral_union measurableSet_Ioi hdisj]
    exact ((add_le_add hpart1a hpart1b).trans_eq
      (by rw [← add_mul, ← ENNReal.ofReal_add hU₀_pos.le (by positivity)])).trans
      (mul_le_mul_right (measure_mono Set.inter_subset_left) _)
  rw [hsplit]
  exact (add_le_add hpart1 hpart2).trans_eq (by
    dsimp only [C_mgf]
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul])

/-- Set-integral identity for conditional measure `P[|E₀]`. -/
private lemma setIntegral_cond_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {E₀ s : Set Ω}
    (hs_m : MeasurableSet s) (f : Ω → E) :
    ∫ ω in s, f ω ∂P[|E₀] = (P.real E₀)⁻¹ • ∫ ω in s ∩ E₀, f ω ∂P := by
  rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict hs_m, ENNReal.toReal_inv]; rfl

private lemma saSn_self_eq_zero (R : ℝ) (a : ℕ → ℝ)
    (x M : ℕ → EuclideanSpace ℝ (Fin d)) (n₀ : ℕ) : saSn h R a x M n₀ n₀ = 0 := by
  simp [saSn_def]

section BoundSnTheorems

variable [NeZero d] (hA1 : IsDriftAssump h xStar) (hr : 0 < r) (hdomV : IsOpen domV)
  (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
  (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
  (hK_comp : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
  (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
  (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
  (hexp : ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t))
  (hKpos : 0 < K) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (hc₁_pos : ∀ y, 0 < c₁ y)
  (hc₂_pos : ∀ y, 0 < c₂ y)

include hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hR hball hlam' hκ0 hκ1 hKtilde hexp hKpos hc₁
  hc₂ hc₁_pos hc₂_pos

/-- Single-index concentration bound for **Theorem 6.3**. -/
theorem bound_saSn_pointwise :
    ∃ K₁₄ > (0 : ℝ), ∃ K₁₅ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ n : ℕ}, 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 → n₀ < n →
          (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
              {ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖}) ≤
            K₁₄ * Real.exp (-K₁₅ * (if ε ≤ 1 then ε ^ 2 else ε) /
              betaSeq a (decayRateLambda Ktilde lam' κ) n₀ n) := by
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  obtain ⟨C₁_sup, hC₁, C₂_inf, hC₂, htail⟩ :=
    exists_noise_tail_bounds_on_sublevel hxStar_sub hK_comp hc₁ hc₂ hc₁_pos hc₂_pos
  obtain ⟨K₃, _, hPhi⟩ := norm_variationalMatrix_le hA1 hr hdomV hxStar hV hV0 hVpos hK_comp
    hR hball hlam' hκ0 hκ1 hKtilde hexp
  let lam := decayRateLambda Ktilde lam' κ; have hlam := decayRateLambda_pos hKtilde hlam' hκ1
  let δ := C₂_inf / 2; have hδ : 0 < δ := by positivity
  let U₀ := Real.exp (δ * max uL 1); have hU₀ : 0 < U₀ := Real.exp_pos _
  let C_mgf := U₀ + C₁_sup / U₀ + 1; have hC_mgf : 0 < C_mgf := by positivity
  let K₃' := max 1 K₃; have hK₃' : 0 < K₃' := zero_lt_one.trans_le (le_max_left 1 K₃)
  let γ₁ := K₃' * (Real.exp lam / lam); have hγ₁ : 0 < γ₁ := by positivity
  let c₁_m := multivariateConcC1 d; let c₂_m := multivariateConcC2 d δ C_mgf γ₁ K₃'
  have hc₁_m := multivariateConcC1_pos d; have hc₂_m := multivariateConcC2_pos d hδ hC_mgf hγ₁ hK₃'
  let K₁₅ := min (c₂_m / (4 * K) ^ 2) (c₂_m / (4 * K))
  refine ⟨c₁_m, hc₁_m, K₁₅, lt_min (by positivity) (by positivity),
    fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀ n} hε hE₀ hn ↦ ?_⟩
  have : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀
  let E₀ := {ω : Ω | x n₀ ω ∈ B}; let P₀ := P[|E₀]
  have hA3' := isNoiseAssump_iff.mp hA3
  have hx := stronglyAdapted_of_isSARecursion hA1.contDiff.continuous hrec hA3'.1 hA3'.2.1
  have hE₀_meas_n₀ : MeasurableSet[ℱ n₀] E₀ := hB.preimage (hx n₀).measurable
  have hE₀_meas : MeasurableSet E₀ := ℱ.le n₀ E₀ hE₀_meas_n₀
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (saEventG a x (lyapunovSublevel V domV r) n₀ k).indicator (M (k + 1))
  let α : ℕ → Ω → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ (saEventG a x (lyapunovSublevel V domV r) n₀ k).indicator
      (fun ω ↦ saCoeffAlpha h Rcut a (x k ω) k n)
  let A : ℕ → ℝ := fun k ↦ K₃' * Real.exp (-lam * (stepClock a n - stepClock a (k + 1))) * a k
  have hX_meas : ∀ k ∈ Finset.Ico n₀ n, StronglyMeasurable[ℱ (k + 1)] (X k) := fun k hk ↦
    (hA3'.2.1.stronglyMeasurable_succ k).indicator (ℱ.mono (Nat.le_succ k) _
      (measurableSet_saEventG ha.pos hx hK_comp.isClosed (Finset.mem_Ico.mp hk).1))
  have hX_int : ∀ k ∈ Finset.Ico n₀ n, Integrable (X k) P₀ := fun k hk ↦
    ((hA3'.2.1.integrable k).indicator (ℱ.le k _ (measurableSet_saEventG ha.pos hx
      hK_comp.isClosed (Finset.mem_Ico.mp hk).1))).integrableOn.smul_measure
      (ENNReal.inv_ne_top.mpr hE₀)
  have hX_md : ∀ k ∈ Finset.Ico n₀ n, P₀[X k | ℱ k] =ᵐ[P₀] 0 := fun k hk ↦ by
    have hk₁ := (Finset.mem_Ico.mp hk).1
    have hG_k := measurableSet_saEventG ha.pos hx hK_comp.isClosed hk₁
    have hE₀_k : MeasurableSet[ℱ k] E₀ := ℱ.mono hk₁ _ hE₀_meas_n₀
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hX_int k hk)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rw [integral_zero, setIntegral_cond_eq (ℱ.le k s hs), setIntegral_indicator (ℱ.le k _ hG_k),
      ← setIntegral_condExp (ℱ.le k) (hA3'.2.1.integrable k) ((hs.inter hE₀_k).inter hG_k),
      setIntegral_congr_ae (ℱ.le k _ ((hs.inter hE₀_k).inter hG_k))
        ((hA3'.2.1.condExp_ae_eq_zero k).mono fun _ hω _ ↦ hω)]
    simp only [Pi.zero_apply, integral_zero, smul_zero]
  have hX_exp_intP : ∀ k ∈ Finset.Ico n₀ n,
      Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) P := fun k hk ↦ by
    have hsm : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (δ * ‖v‖) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_norm)
    refine ⟨hsm.comp_aestronglyMeasurable
      ((hX_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← Measure.restrict_univ (μ := P)]
    exact (setLIntegral_exp_indicator_le hA1.contDiff.continuous ha.pos hK_comp hA3 hrec
      hC₁ hC₂ htail (Finset.mem_Ico.mp hk).1 MeasurableSet.univ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _))
  have hX_exp_int : ∀ k ∈ Finset.Ico n₀ n, Integrable (fun ω ↦ Real.exp (δ * ‖X k ω‖)) P₀ :=
    fun k hk ↦ (hX_exp_intP k hk).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hE₀)
  have hX_exp_cond : ∀ k ∈ Finset.Ico n₀ n,
      P₀[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k] ≤ᵐ[P₀] fun _ ↦ C_mgf := fun k hk ↦ by
    have hk₁ := (Finset.mem_Ico.mp hk).1
    let g := P₀[fun ω ↦ Real.exp (δ * ‖X k ω‖) | ℱ k]; let s := {ω : Ω | C_mgf < g ω}
    have hs_k : MeasurableSet[ℱ k] s :=
      measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
    have hs_m : MeasurableSet s := ℱ.le k s hs_k
    have hset_le : ∫ ω in s, g ω ∂P₀ ≤ C_mgf * P₀.real s := by
      rw [setIntegral_condExp (ℱ.le k) (hX_exp_int k hk) hs_k,
        setIntegral_cond_eq hs_m, smul_eq_mul]
      have hreal_le : ∫ ω in s ∩ E₀, Real.exp (δ * ‖X k ω‖) ∂P ≤ C_mgf * P.real (s ∩ E₀) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_mgf.le measureReal_nonneg)).mp (by
          rw [ofReal_integral_eq_lintegral_ofReal (hX_exp_intP k hk).integrableOn
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), ENNReal.ofReal_mul hC_mgf.le,
            Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact setLIntegral_exp_indicator_le hA1.contDiff.continuous ha.pos hK_comp hA3 hrec
            hC₁ hC₂ htail hk₁ (hs_k.inter (ℱ.mono hk₁ _ hE₀_meas_n₀)))
      have hP₀s : P₀.real s = (P.real E₀)⁻¹ * P.real (s ∩ E₀) := by
        simp only [P₀, Measure.real, cond_apply hE₀_meas, ENNReal.toReal_mul,
          ENNReal.toReal_inv, Set.inter_comm]
      rw [hP₀s, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hreal_le (inv_nonneg.mpr measureReal_nonneg)
    have hdiff_le : ∫ ω in s, (g ω - C_mgf) ∂P₀ ≤ 0 := by
      rw [integral_sub integrable_condExp.integrableOn integrableOn_const,
        setIntegral_const, smul_eq_mul, mul_comm]; linarith
    have hmeas0 : P₀ s = 0 := by
      by_contra hne0
      have hpos : 0 < ∫ ω in s, (g ω - C_mgf) ∂P₀ :=
        (setIntegral_pos_iff_support_of_nonneg_ae (by
            filter_upwards [ae_restrict_mem hs_m] with _ hω; exact sub_nonneg.mpr (le_of_lt hω))
          (integrable_condExp.integrableOn.sub integrableOn_const)).mpr
          (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne0)
            (measure_mono fun ω hω ↦ ⟨ne_of_gt (sub_pos.mpr hω), hω⟩))
      linarith
    rw [Filter.EventuallyLE, ae_iff]
    exact measure_mono_null (fun _ hω ↦ not_le.mp hω) hmeas0
  have hα_meas : ∀ k ∈ Finset.Ico n₀ n, StronglyMeasurable[ℱ k] (α k) := fun k hk ↦
    (stronglyMeasurable_saCoeffAlpha hA1.contDiff hR a hx k n).indicator
      (measurableSet_saEventG ha.pos hx hK_comp.isClosed (Finset.mem_Ico.mp hk).1)
  have hα_bdd : ∀ k ∈ Finset.Ico n₀ n, ∀ ω, ‖α k ω‖ ≤ A k := fun k hk ω ↦ by
    classical
    rw [Finset.mem_Ico] at hk; dsimp only [α, A]; rw [Set.indicator_apply]
    split_ifs with hωG
    · rw [saCoeffAlpha_def]
      have htk_le : stepClock a k ≤ stepClock a (k + 1) := by
        rw [stepClock_succ]; linarith [ha.pos k]
      have hcont : Continuous fun s ↦ variationalMatrix h Rcut (stepClock a n) s (x k ω) :=
        (continuous_variationalMatrix hA1.contDiff hR).comp
          ((continuous_const.prodMk continuous_id).prodMk continuous_const)
      have hpt : ∀ s ∈ Set.Icc (stepClock a k) (stepClock a (k + 1)),
          ‖variationalMatrix h Rcut (stepClock a n) s (x k ω)‖ ≤
            K₃' * Real.exp (-lam * (stepClock a n - stepClock a (k + 1))) := fun s hs ↦
        (hPhi _ (saEventG_mem_iterate ha.pos hk.1 le_rfl hωG) s _
            (hs.2.trans ((stepClock_strictMono ha.pos).monotone hk.2))).trans <|
          (mul_le_mul_of_nonneg_right (le_max_right 1 K₃) (Real.exp_pos _).le).trans <|
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) hK₃'.le
      exact (intervalIntegral.norm_integral_le_integral_norm htk_le).trans
        ((intervalIntegral.integral_mono_on htk_le (hcont.norm.intervalIntegrable _ _)
          intervalIntegrable_const hpt).trans_eq (by
            rw [intervalIntegral.integral_const, smul_eq_mul, stepClock_succ,
              add_sub_cancel_left]; ring))
    · rw [norm_zero]; have := ha.pos k; positivity
  have hA_sum : ∑ k ∈ Finset.Ico n₀ n, A k ≤ γ₁ :=
    (show ∑ k ∈ Finset.Ico n₀ n, A k = K₃' * ∑ k ∈ Finset.Ico n₀ n,
        Real.exp (-lam * (stepClock a n - stepClock a (k + 1))) * a k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [A]; ring).trans_le
      (mul_le_mul_of_nonneg_left
        (sum_exp_neg_stepClock_mul_le (fun k ↦ (ha.pos k).le) ha.le_one hlam hn.le) hK₃'.le)
  have hA_max : ∀ k ∈ Finset.Ico n₀ n, A k ≤ K₃' * betaSeq a lam n₀ n := fun k hk ↦ by
    dsimp only [A]; rw [stepClock_sub_eq_sum_Ico (Finset.mem_Ico.mp hk).2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_betaSeq hk) hK₃'.le
  have hsub : saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
      {ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n‖} ⊆
      {ω | ε / (4 * K) < ‖∑ k ∈ Finset.Ico n₀ n, α k ω (X k ω)‖} := fun ω ⟨hGn, hSn⟩ ↦ by
    have hsum_eq : ∑ k ∈ Finset.Ico n₀ n, α k ω (X k ω) =
        saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ n := by
      rw [saSn_eq_sum_saCoeffAlpha]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [α, X, saEventG_antitone (fun j ↦ (ha.pos j).le) x _ (Finset.mem_Ico.mp hk).2.le hGn]
    simpa only [Set.mem_ofPred_eq, hsum_eq] using hSn
  have hβ : 0 < betaSeq a lam n₀ n := betaSeq_pos ha.pos hn
  have hconc := (measureReal_mono hsub).trans
    (concMartingalesMultivariate_Ico_unitThreshold (μ := P₀) (ℱ := ℱ)
      hδ hC_mgf hγ₁ hK₃' hβ (by positivity : 0 < ε / (4 * K))
      hX_meas hX_int hX_md hX_exp_int hX_exp_cond hα_meas hα_bdd hA_sum hA_max)
  refine hconc.trans ?_
  have hK15_l : K₁₅ ≤ c₂_m / (4 * K) ^ 2 := min_le_left _ _
  have hK15_r : K₁₅ ≤ c₂_m / (4 * K) := min_le_right _ _
  have heq2 : -c₂_m * (ε / (4 * K)) ^ 2 = -(c₂_m / (4 * K) ^ 2) * ε ^ 2 := by ring
  have heq1 : -c₂_m * (ε / (4 * K)) = -(c₂_m / (4 * K)) * ε := by ring
  split_ifs with hξ hε1 hε1
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by rw [heq2]; nlinarith) hβ.le)) hc₁_m.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by
        have hm := mul_le_mul hK15_l (show ε ≤ ε ^ 2 by nlinarith) hε.le (by positivity)
        rw [heq2]; linarith) hβ.le)) hc₁_m.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by
        have hm := mul_le_mul hK15_r (show ε ^ 2 ≤ ε by nlinarith) (sq_nonneg ε) (by positivity)
        rw [heq1]; linarith) hβ.le)) hc₁_m.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by rw [heq1]; nlinarith) hβ.le)) hc₁_m.le

/-- **Theorem 6.3** (unconditional `ℝ≥0∞` series form). -/
theorem bound_saSn_ennreal :
    ∃ K₁₄ > (0 : ℝ), ∃ K₁₅ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ : ℕ}, 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 →
          (∑' m : ℕ, P[|{ω | x n₀ ω ∈ B}]
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) <
                ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})) ≤
            ∑' m : ℕ, ENNReal.ofReal (K₁₄ * Real.exp (-K₁₅ * (if ε ≤ 1 then ε ^ 2 else ε) /
              betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m))) := by
  obtain ⟨K₁₄, hK₁₄, K₁₅, hK₁₅, hpt⟩ :=
    bound_saSn_pointwise (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hR hball hlam' hκ0
      hκ1 hKtilde hexp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨K₁₄, hK₁₄, K₁₅, hK₁₅, fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀} hε hE₀ ↦ ?_⟩
  have : IsProbabilityMeasure P[|{ω | x n₀ ω ∈ B}] := cond_isProbabilityMeasure hE₀
  let P₀ := P[|{ω | x n₀ ω ∈ B}]
  let term : ℕ → ℝ≥0∞ := fun m ↦ P₀ (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
    {ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})
  have hzero : term 0 = 0 := by
    dsimp only [term]
    rw [show saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + 0) ∩
        {ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + 0)‖} = ∅ by
      ext ω; simp [saSn_self_eq_zero, not_lt.mpr (by positivity : (0 : ℝ) ≤ ε / (4 * K))]]; simp
  have hshift : (∑' m : ℕ, term m) = ∑' m : ℕ, term (m + 1) :=
    (Nat.succ_injective.tsum_eq fun y hy ↦ by
      cases y with | zero => exact (hy hzero).elim | succ k => exact ⟨k, rfl⟩).symm
  change (∑' m : ℕ, term m) ≤ _; rw [hshift]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) CompleteLattice.summable CompleteLattice.summable
  dsimp only [term]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ _), show n₀ + (m + 1) = n₀ + 1 + m by omega]
  exact ENNReal.ofReal_le_ofReal (hpt hB ha hA3 hrec hε hE₀ (by omega : n₀ < n₀ + 1 + m))

/-- **Theorem 6.3** (finite partial-sum `ℝ` form without `Summable`). -/
theorem bound_saSn_finset :
    ∃ K₁₄ > (0 : ℝ), ∃ K₁₅ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ : ℕ} (s : Finset ℕ), 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 →
          ∑ m ∈ s, (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + 1 + m) ∩
              {ω | ε / (4 * K) <
                ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + 1 + m)‖}) ≤
            K₁₄ * ∑ m ∈ s, Real.exp (-K₁₅ * (if ε ≤ 1 then ε ^ 2 else ε) /
              betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m)) := by
  obtain ⟨K₁₄, hK₁₄, K₁₅, hK₁₅, hpt⟩ :=
    bound_saSn_pointwise (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hR hball hlam' hκ0
      hκ1 hKtilde hexp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨K₁₄, hK₁₄, K₁₅, hK₁₅, fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀} s hε hE₀ ↦ ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ ↦ hpt hB ha hA3 hrec hε hE₀ (by omega : n₀ < n₀ + 1 + m)

/-- **Theorem 6.3** (`ℝ` `tsum` form under `Summable` of the RHS). -/
theorem bound_saSn :
    ∃ K₁₄ > (0 : ℝ), ∃ K₁₅ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet B →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
        ∀ {ε : ℝ} {n₀ : ℕ}, 0 < ε → P {ω | x n₀ ω ∈ B} ≠ 0 →
          Summable (fun m : ℕ ↦ Real.exp (-K₁₅ * (if ε ≤ 1 then ε ^ 2 else ε) /
            betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m))) →
          (∑' m : ℕ, (P[|{ω | x n₀ ω ∈ B}]).real
            (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
              {ω | ε / (4 * K) <
                ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})) ≤
            K₁₄ * ∑' m : ℕ, Real.exp (-K₁₅ * (if ε ≤ 1 then ε ^ 2 else ε) /
              betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m)) := by
  obtain ⟨K₁₄, hK₁₄, K₁₅, hK₁₅, hpt⟩ :=
    bound_saSn_pointwise (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hR hball hlam' hκ0
      hκ1 hKtilde hexp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨K₁₄, hK₁₄, K₁₅, hK₁₅,
    fun {B} hB {Ω _} {P} _ {ℱ a x M} ha hA3 hrec {ε n₀} hε hE₀ hsum ↦ ?_⟩
  let P₀ := P[|{ω | x n₀ ω ∈ B}]
  let term : ℕ → ℝ := fun m ↦ P₀.real (saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + m) ∩
    {ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + m)‖})
  have hzero : term 0 = 0 := by
    dsimp only [term]
    rw [show saEventG a x (lyapunovSublevel V domV r) n₀ (n₀ + 0) ∩
        {ω | ε / (4 * K) < ‖saSn h Rcut a (fun j ↦ x j ω) (fun j ↦ M j ω) n₀ (n₀ + 0)‖} = ∅ by
      ext ω; simp [saSn_self_eq_zero, not_lt.mpr (by positivity : (0 : ℝ) ≤ ε / (4 * K))]]; simp
  have hle : ∀ m, term (m + 1) ≤ K₁₄ * Real.exp (-K₁₅ * (if ε ≤ 1 then ε ^ 2 else ε) /
      betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m)) := fun m ↦ by
    dsimp only [term]; rw [show n₀ + (m + 1) = n₀ + 1 + m by omega]
    exact hpt hB ha hA3 hrec hε hE₀ (by omega : n₀ < n₀ + 1 + m)
  have hsum1 := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle (hsum.mul_left K₁₄)
  have hsum0 : Summable term := (summable_nat_add_iff 1).mp hsum1
  change (∑' m : ℕ, term m) ≤ _
  rw [hsum0.tsum_eq_zero_add, hzero, zero_add, ← tsum_mul_left]
  exact hsum1.tsum_le_tsum hle (hsum.mul_left K₁₄)
end BoundSnTheorems
end BoundSn

/-! ### 5. Threshold Functions, Theorem 1.1, and Corollary 1.1 -/

section MainResult

/-- Time threshold `g₁(ε) := max 0 (log (4 K / ε) / λ)` for Theorem 1.1. -/
noncomputable def saTimeThreshold (K lam ε : ℝ) : ℝ := max 0 (Real.log (4 * K / ε) / lam)

theorem saTimeThreshold_def (K lam ε : ℝ) :
    saTimeThreshold K lam ε = max 0 (Real.log (4 * K / ε) / lam) := by rfl

/-- Step-size threshold `g₂(ε) := 4 K / ε` for Theorem 1.1. -/
noncomputable def saStepThreshold (K ε : ℝ) : ℝ := 4 * K / ε

theorem saStepThreshold_def (K ε : ℝ) : saStepThreshold K ε = 4 * K / ε := by rfl

/-- Asymptotic order `g₁(ε) = O(log (1 / ε))` as `ε → 0⁺`. -/
theorem saTimeThreshold_isBigO {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    saTimeThreshold K lam =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (1 / ε) := by
  refine Asymptotics.IsBigO.of_bound (2 / lam) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (-max 1 |Real.log (4 * K)|))]
    with ε hball hε0
  have hε_lt : ε < Real.exp (-max 1 |Real.log (4 * K)|) := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hball
  have hlog_ge : max 1 |Real.log (4 * K)| ≤ Real.log (1 / ε) := by
    have := (Real.log_lt_iff_lt_exp hε0).mpr hε_lt; rw [one_div, Real.log_inv]; linarith
  have hlog_pos : 0 < Real.log (1 / ε) := zero_lt_one.trans_le ((le_max_left _ _).trans hlog_ge)
  have hlog_eq : Real.log (4 * K / ε) = Real.log (4 * K) + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (one_div_pos.mpr hε0).ne']
  have hnum_le : Real.log (4 * K / ε) ≤ 2 * Real.log (1 / ε) := by
    linarith [le_abs_self (Real.log (4 * K)), (le_max_right (1 : ℝ) _).trans hlog_ge]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
    abs_of_pos hlog_pos, saTimeThreshold_def]
  exact max_le (by positivity) ((div_le_div_of_nonneg_right hnum_le hlam.le).trans_eq (by ring))

/-- Asymptotic order `g₂(ε) = O(1 / ε)` as `ε → 0⁺`. -/
theorem saStepThreshold_isBigO {K : ℝ} (hK : 0 < K) :
    saStepThreshold K =O[𝓝[>] (0 : ℝ)] fun ε ↦ 1 / ε := by
  refine Asymptotics.IsBigO.of_bound (4 * K) (Eventually.of_forall fun ε ↦ ?_)
  rw [saStepThreshold_def, div_eq_mul_one_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * K)]

section MainResultTheorems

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

/-- Shared core for `mainResult_conc_bound_ennreal` and `mainResult_conc_bound`. -/
private lemma mainResult_core :
    let Rcut := cutoffRadius V domV r; let lam := decayRateLambda Ktilde lam' κ
    ∃ K > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ},
        IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
          ∀ {N n₀ : ℕ} {T : ℝ}, saTimeThreshold K lam ε ≤ T →
            (∀ n ≥ N, saStepThreshold K ε ≤ 1 / a n) → N ≤ n₀ → P {ω | x n₀ ω ∈ B} ≠ 0 →
            ∃ n₁ : ℕ, n₀ ≤ n₁ ∧ stepClock a (n₁ + 1) - stepClock a n₀ ≤ T + 1 ∧
              P[|{ω | x n₀ ω ∈ B}]
                ((⋃ n ∈ Finset.Icc n₀ n₁, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
                  {ω | ε < saApproxErr h Rcut a (fun j ↦ x j ω) n₀ n}) ∪
                (⋃ n ≥ n₁ + 1, saEventG a x (lyapunovSublevel V domV r) n₀ n ∩
                  {ω | ε < saEqErr a (fun j ↦ x j ω) xStar n})) ≤
                (∑' m : ℕ, ENNReal.ofReal (C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m))))) +
                (∑' m : ℕ, ENNReal.ofReal (C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
                  betaSeq a lam n₀ (n₀ + 1 + m)))) := by
  intro Rcut lam
  have hR : 0 < Rcut := cutoffRadius_pos V domV r
  have hball := lyapunovSublevel_subset_ball_cutoffRadius hK_comp
  have hlam : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  obtain ⟨K, hKpos, hbound⟩ := bound_saApproxErr_and_saEqErr hA1 hr hdomV hxStar hV hV0 hVpos
    hK_comp hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₁₂, hK₁₂, K₁₃, hK₁₃, hMn⟩ := bound_an_Mn_succ_ennreal (uL := uL) hA1.contDiff.continuous
    hr hxStar hV0 hK_comp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  obtain ⟨K₁₄, hK₁₄, K₁₅, hK₁₅, hSn⟩ := bound_saSn_ennreal (uL := uL) hA1 hr hdomV hxStar hV hV0
    hVpos hK_comp hR hball hlam' hκ0 hκ1 hKtilde hexp hKpos hc₁ hc₂ hc₁_pos hc₂_pos
  let C₁ := max K₁₂ K₁₄; let C₂ := min K₁₃ K₁₅
  refine ⟨K, hKpos, C₁, lt_of_lt_of_le hK₁₂ (le_max_left _ _), C₂, lt_min hK₁₃ hK₁₅,
    fun {B r₀ ε ε₀} hA4 {Ω _} {P} _ {ℱ a x M} hA2 hA3 hrec {N n₀ T} hT haN hNn₀ hE₀ ↦ ?_⟩
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
  have hT_exp : Real.exp (-lam * T) ≤ ε / (4 * K) := by
    have h1 := (div_le_iff₀' hlam).mp ((le_max_right _ _).trans hT)
    have h2 := (Real.log_le_iff_le_exp (div_pos (by positivity) hA4.eps_pos)).mp h1
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    simpa [one_div_div] using one_div_le_one_div_of_le (div_pos (by positivity) hA4.eps_pos) h2
  have ha_small : ∀ n ≥ n₀, a n ≤ ε / (4 * K) := fun n hn ↦ by
    simpa [one_div_div] using one_div_le_one_div_of_le (div_pos (by positivity) hA4.eps_pos)
      (haN n (hNn₀.trans hn))
  obtain ⟨n₁, hn₀₁, hT_low, hT_high⟩ := exists_stepClock_sub_mem_Icc hA2 n₀ hT0
  refine ⟨n₁, hn₀₁, hT_high, ?_⟩
  let P₀ := P[|{ω | x n₀ ω ∈ B}]
  have hsub := concBoundInSn_Mn_succ_set_subset (h := h) (xStar := xStar) (V := V) (domV := domV)
    (r := r) (Rcut := Rcut) hA2.pos hKpos hlam hA4.eps_pos hn₀₁ hT_low ha_small hT_exp
    (fun {_} hn {_} hω ↦ hbound a (fun k ↦ ⟨hA2.pos k, hA2.le_one k⟩) x M hrec hn hω)
  have hred := ((measure_mono (μ := P₀) hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_iUnion_le _) (measure_iUnion_le _)))).trans_eq (add_comm _ _)
  refine hred.trans (add_le_add ?_ ?_)
  · exact (hMn hA4.measurableSet_B hA2.pos hA3 hrec hA4.eps_pos hE₀).trans
      (Summable.tsum_le_tsum (fun m ↦ ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by nlinarith [min_le_left K₁₃ K₁₅, Real.sqrt_nonneg ε]) (Real.sqrt_nonneg _)))
        (Real.exp_pos _).le (le_trans hK₁₂.le (le_max_left _ _))))
        CompleteLattice.summable CompleteLattice.summable)
  · exact (hSn hA4.measurableSet_B hA2 hA3 hrec hA4.eps_pos hE₀).trans
      (Summable.tsum_le_tsum (fun m ↦ by
        have hβ := (betaSeq_pos (lam := lam) hA2.pos (by omega : n₀ < n₀ + 1 + m)).le
        have hp : 0 ≤ (if ε ≤ 1 then ε ^ 2 else ε) := by
          have := hA4.eps_pos; split_ifs <;> positivity
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by nlinarith [min_le_right K₁₃ K₁₅]) hβ))
          (Real.exp_pos _).le (le_trans hK₁₄.le (le_max_right _ _))))
        CompleteLattice.summable CompleteLattice.summable)

/-- **Theorem 1.1** (unconditional `ℝ≥0∞` form for every `A₂` step size).
The functions `g₁, g₂` and constants `C₁, C₂ > 0` depend only on `(h, x*, V, domV, r, c₁, c₂, uL,
λ', κ, Ktilde)`, independent of `ε, ε₀, r₀, B, a, x, M, n₀, N, T, P, ℱ`. -/
theorem mainResult_conc_bound_ennreal :
    ∃ g₁ g₂ : ℝ → ℝ, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (g₁ =O[𝓝[>] (0 : ℝ)] fun t ↦ Real.log (1 / t)) ∧ (g₂ =O[𝓝[>] (0 : ℝ)] fun t ↦ 1 / t) ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ},
        IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
          ∀ {N n₀ : ℕ} {T : ℝ}, g₁ ε ≤ T → (∀ n ≥ N, g₂ ε ≤ 1 / a n) → N ≤ n₀ →
            P {ω | x n₀ ω ∈ B} ≠ 0 →
            P[|{ω | x n₀ ω ∈ B}]
              {ω | ∃ t ≥ stepClock a n₀ + T + 1,
                ε < ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖} ≤
              (∑' m : ℕ, ENNReal.ofReal (C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m))))) +
              (∑' m : ℕ, ENNReal.ofReal (C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
                betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m)))) := by
  obtain ⟨K, hKpos, C₁, hC₁, C₂, hC₂, hcore⟩ :=
    mainResult_core (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hlam' hκ0 hκ1 hKtilde
      hexp hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨saTimeThreshold K (decayRateLambda Ktilde lam' κ), saStepThreshold K,
    C₁, hC₁, C₂, hC₂, saTimeThreshold_isBigO hKpos (decayRateLambda_pos hKtilde hlam' hκ1),
    saStepThreshold_isBigO hKpos,
    fun {B r₀ ε ε₀} hA4 {Ω _} {P} _ {ℱ a x M} hA2 hA3 hrec {N n₀ T} hT haN hNn₀ hE₀ ↦ ?_⟩
  obtain ⟨n₁, hn₀₁, hT_high, hle⟩ := hcore hA4 hA2 hA3 hrec hT haN hNn₀ hE₀
  exact (intConcBound_ennreal hA1 hA2 hA3 hA4 hrec (cutoffRadius_pos V domV r)
    (lyapunovSublevel_subset_ball_cutoffRadius hK_comp) hn₀₁ hT_high).trans hle

/-- **Theorem 1.1** (`ℝ` form under `Summable` of the two RHS series). -/
theorem mainResult_conc_bound :
    ∃ g₁ g₂ : ℝ → ℝ, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (g₁ =O[𝓝[>] (0 : ℝ)] fun t ↦ Real.log (1 / t)) ∧ (g₂ =O[𝓝[>] (0 : ℝ)] fun t ↦ 1 / t) ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ},
        IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
          ∀ {N n₀ : ℕ} {T : ℝ}, g₁ ε ≤ T → (∀ n ≥ N, g₂ ε ≤ 1 / a n) → N ≤ n₀ →
            P {ω | x n₀ ω ∈ B} ≠ 0 →
            Summable (fun m : ℕ ↦ C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m)))) →
            Summable (fun m : ℕ ↦ C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
              betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m))) →
            1 - (∑' m : ℕ, C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m)))) -
              (∑' m : ℕ, C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
                betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m))) ≤
              (P[|{ω | x n₀ ω ∈ B}]).real
                {ω | ∀ t ≥ stepClock a n₀ + T + 1,
                  ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε} := by
  obtain ⟨K, hKpos, C₁, hC₁, C₂, hC₂, hcore⟩ :=
    mainResult_core (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hlam' hκ0 hκ1 hKtilde
      hexp hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨saTimeThreshold K (decayRateLambda Ktilde lam' κ), saStepThreshold K,
    C₁, hC₁, C₂, hC₂, saTimeThreshold_isBigO hKpos (decayRateLambda_pos hKtilde hlam' hκ1),
    saStepThreshold_isBigO hKpos,
    fun {B r₀ ε ε₀} hA4 {Ω _} {P} _ {ℱ a x M} hA2 hA3 hrec {N n₀ T} hT haN hNn₀ hE₀ hs1 hs2 ↦ ?_⟩
  obtain ⟨n₁, hn₀₁, hT_high, hle⟩ := hcore hA4 hA2 hA3 hrec hT haN hNn₀ hE₀
  have hint_r := intConcBound hA1 hA2 hA3 hA4 hrec (cutoffRadius_pos V domV r)
    (lyapunovSublevel_subset_ball_cutoffRadius hK_comp) hE₀ hn₀₁ hT_high
  have hf_nn : ∀ m, 0 ≤ C₁ * Real.exp (-C₂ * √ε / √(a (n₀ + m))) := fun _ ↦ by positivity
  have hg_nn : ∀ m, 0 ≤ C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
      betaSeq a (decayRateLambda Ktilde lam' κ) n₀ (n₀ + 1 + m)) := fun _ ↦ by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hs1, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hs2,
    ← ENNReal.ofReal_add (tsum_nonneg hf_nn) (tsum_nonneg hg_nn)] at hle
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (add_nonneg (tsum_nonneg hf_nn) (tsum_nonneg hg_nn))] at h1
  change (P[|{ω | x n₀ ω ∈ B}]).real _ ≤ _ at h1; linarith

/-- **Corollary 1.1** (unconditional `ℝ≥0∞` form): `n₀ = 0` and `∀ ω, x 0 ω ∈ B`. -/
theorem mainResult_corollary_ennreal :
    ∃ g₁ g₂ : ℝ → ℝ, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (g₁ =O[𝓝[>] (0 : ℝ)] fun t ↦ Real.log (1 / t)) ∧ (g₂ =O[𝓝[>] (0 : ℝ)] fun t ↦ 1 / t) ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ},
        IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
          ∀ {T : ℝ}, g₁ ε ≤ T → (∀ n : ℕ, g₂ ε ≤ 1 / a n) → (∀ ω, x 0 ω ∈ B) →
            P {ω | ∃ t ≥ T + 1, ε < ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖} ≤
              (∑' m : ℕ, ENNReal.ofReal (C₁ * Real.exp (-C₂ * √ε / √(a m)))) +
              (∑' m : ℕ, ENNReal.ofReal (C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
                betaSeq a (decayRateLambda Ktilde lam' κ) 0 (m + 1)))) := by
  obtain ⟨g₁, g₂, C₁, hC₁, C₂, hC₂, hg₁, hg₂, hmain⟩ :=
    mainResult_conc_bound_ennreal (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hlam' hκ0
      hκ1 hKtilde hexp hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨g₁, g₂, C₁, hC₁, C₂, hC₂, hg₁, hg₂,
    fun {B r₀ ε ε₀} hA4 {Ω _} {P} _ {ℱ a x M} hA2 hA3 hrec {T} hT ha0 hx0 ↦ ?_⟩
  have huniv : {ω : Ω | x 0 ω ∈ B} = Set.univ := Set.eq_univ_iff_forall.mpr hx0
  have hE₀ : P {ω : Ω | x 0 ω ∈ B} ≠ 0 := by rw [huniv, measure_univ]; exact one_ne_zero
  simpa only [huniv, cond_univ, stepClock_zero, zero_add, Nat.add_comm 1] using
    hmain hA4 hA2 hA3 hrec (N := 0) (n₀ := 0) hT (fun n _ ↦ ha0 n) le_rfl hE₀

/-- **Corollary 1.1** (`ℝ` form): `n₀ = 0` and `∀ ω, x 0 ω ∈ B`. -/
theorem mainResult_corollary :
    ∃ g₁ g₂ : ℝ → ℝ, ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (g₁ =O[𝓝[>] (0 : ℝ)] fun t ↦ Real.log (1 / t)) ∧ (g₂ =O[𝓝[>] (0 : ℝ)] fun t ↦ 1 / t) ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ},
        IsLyapunovAssump h xStar V domV B r r₀ ε ε₀ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {ℱ : Filtration ℕ _} {a : ℕ → ℝ} {x M : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
          IsStepAssump a → IsNoiseAssump P ℱ x M c₁ c₂ uL → IsSARecursion h a x M →
          ∀ {T : ℝ}, g₁ ε ≤ T → (∀ n : ℕ, g₂ ε ≤ 1 / a n) → (∀ ω, x 0 ω ∈ B) →
            Summable (fun m : ℕ ↦ C₁ * Real.exp (-C₂ * √ε / √(a m))) →
            Summable (fun m : ℕ ↦ C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
              betaSeq a (decayRateLambda Ktilde lam' κ) 0 (m + 1))) →
            1 - (∑' m : ℕ, C₁ * Real.exp (-C₂ * √ε / √(a m))) -
              (∑' m : ℕ, C₁ * Real.exp (-C₂ * (if ε ≤ 1 then ε ^ 2 else ε) /
                betaSeq a (decayRateLambda Ktilde lam' κ) 0 (m + 1))) ≤
              P.real {ω | ∀ t ≥ T + 1, ‖interpolatedPath a (fun j ↦ x j ω) t - xStar‖ ≤ ε} := by
  obtain ⟨g₁, g₂, C₁, hC₁, C₂, hC₂, hg₁, hg₂, hmain⟩ :=
    mainResult_conc_bound (uL := uL) hA1 hr hdomV hxStar hV hV0 hVpos hK_comp hlam' hκ0 hκ1
      hKtilde hexp hc₁ hc₂ hc₁_pos hc₂_pos
  refine ⟨g₁, g₂, C₁, hC₁, C₂, hC₂, hg₁, hg₂,
    fun {B r₀ ε ε₀} hA4 {Ω _} {P} _ {ℱ a x M} hA2 hA3 hrec {T} hT ha0 hx0 hs1 hs2 ↦ ?_⟩
  have huniv : {ω : Ω | x 0 ω ∈ B} = Set.univ := Set.eq_univ_iff_forall.mpr hx0
  have hE₀ : P {ω : Ω | x 0 ω ∈ B} ≠ 0 := by rw [huniv, measure_univ]; exact one_ne_zero
  simpa only [huniv, cond_univ, stepClock_zero, zero_add, Nat.add_comm 1] using
    hmain hA4 hA2 hA3 hrec (N := 0) (n₀ := 0) hT (fun n _ ↦ ha0 n) le_rfl hE₀
      (by simpa only [zero_add] using hs1) (by simpa only [zero_add, Nat.add_comm 1] using hs2)

end MainResultTheorems

end MainResult

end Papers.arxiv_1506_08657
