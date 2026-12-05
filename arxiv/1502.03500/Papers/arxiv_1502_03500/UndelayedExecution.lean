module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_03500.ConsensusDynamics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Undelayed Event-Triggered Closed-Loop Execution and Modal Duhamel Formula

This module formalizes the undelayed decentralized event-triggered closed-loop execution
(`arXiv:1502.03500v1`, Section II.B and Section III, eqs. (1)–(5), (9), (12)–(14)), including
piecewise-continuous model trajectory integrability, the variation-of-constants residual identity,
and the modal disagreement Duhamel formula `modalTail_duh_eq`.

## Main declarations

- `Papers.arxiv_1502_03500.UndelayedEventExecution`
- `Papers.arxiv_1502_03500.UndelayedEventExecution.modalTail_duh_eq`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section II.B (lines 82–104) and
  Section III (equations (5)–(14), lines 107–228).
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

section Execution

private noncomputable def realMatCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearMap

private lemma continuousAt_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have h1 : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have h1 : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Interval integrability of `s ↦ exp((t - s) A) f(s)` when `f` is interval integrable. -/
theorem intervalIntegrable_exp_sub_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (t : ℝ)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s : ℝ ↦ matMulVec (NormedSpace.exp ((t - s) • A)) (f s))
      volume a b := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let clm := realMatCLM n
  have hΦ : Continuous fun s : ℝ ↦ clm (NormedSpace.exp ((t - s) • A)) := by
    have h1 : Continuous fun s : ℝ ↦ (t - s) • A := by fun_prop
    exact clm.continuous.comp (NormedSpace.exp_continuous.comp h1)
  let bE := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hdecomp :
      (fun s : ℝ ↦ matMulVec (NormedSpace.exp ((t - s) • A)) (f s)) =
      ∑ q : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        fun s ↦ bE.repr (f s) q • clm (NormedSpace.exp ((t - s) • A)) (bE q) := by
    funext s
    rw [Finset.sum_apply]
    change clm (NormedSpace.exp ((t - s) • A)) (f s) = _
    conv_lhs => rw [← bE.sum_repr (f s), map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul]
  rw [hdecomp]
  refine IntervalIntegrable.sum Finset.univ fun q _ ↦ ?_
  let coordCLM := (bE.coord q).toContinuousLinearMap
  have hcoord : IntervalIntegrable (fun s ↦ bE.repr (f s) q) volume a b :=
    ⟨coordCLM.integrable_comp hf.1, coordCLM.integrable_comp hf.2⟩
  exact hcoord.smul_continuousOn ((hΦ.clm_apply continuous_const).continuousOn)

/-- Closed-loop trajectory and event-triggering schedule for `N` agents governed by
$\dot{x}_i(t) = A x_i(t) + c B F \sum_{j \in \mathcal{N}_i}(y_i(t) - y_j(t))$ with decoupled models
$\dot{y}_i(t) = A y_i(t)$ on each inter-event interval and triggering threshold
$\|y_i(t) - x_i(t)\| = \beta e^{-\lambda t}$ (`arXiv:1502.03500v1`, equations (1)–(4)). -/
structure UndelayedEventExecution {N n m : ℕ} (G : Digraph (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (c β lam : ℝ) where
  /-- Continuous state trajectories `x_i(t) ∈ ℝ^n` for `t ≥ 0`. -/
  x : ℝ → Fin N → EuclideanSpace ℝ (Fin n)
  /-- Piecewise-propagated decoupled model states `y_i(t) ∈ ℝ^n` for `t ≥ 0`. -/
  y : ℝ → Fin N → EuclideanSpace ℝ (Fin n)
  /-- Sequence of triggering instants `t_{k_i}` for agent `i`. -/
  trigTime : Fin N → ℕ → ℝ
  /-- Indicator of whether agent `i` triggers a `k`-th event (`k = 0` is initial time `0`). -/
  hasEvent : Fin N → ℕ → Prop
  /-- Every agent initializes at `t_{0_i} = 0`. -/
  hasEvent_zero : ∀ i : Fin N, hasEvent i 0
  /-- Initial event time `t_{0_i} = 0`. -/
  trigTime_zero : ∀ i : Fin N, trigTime i 0 = 0
  /-- Downward closure of active event indices. -/
  hasEvent_mono : ∀ (i : Fin N) (k : ℕ), hasEvent i (k + 1) → hasEvent i k
  /-- Strict monotonicity `t_{k_i} < t_{k_i + 1}` of consecutive event times. -/
  trigTime_strictMono : ∀ (i : Fin N) (k : ℕ), hasEvent i (k + 1) →
    trigTime i k < trigTime i (k + 1)
  /-- Continuity of each agent's physical trajectory `x_i` on `[0, ∞)`. -/
  x_continuousOn : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Ici 0)
  /-- Variation-of-constants integral law for `x_i` on `[0, ∞)` (equations (1)–(2)). -/
  x_integral_eq : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
    x t i =
      matMulVec (NormedSpace.exp (t • A)) (x 0 i) +
        ∫ s in (0 : ℝ)..t,
          matMulVec (NormedSpace.exp ((t - s) • A))
            (matMulVec (c • (B * F)) (consensusDiscrepancy G (y s) i))
  /-- Decoupled model propagation `y_i(t) = exp((t - t_{k_i}) A) x_i(t_{k_i})` on
  `[t_{k_i}, t_{k_i+1})` (equation (3)). -/
  y_eq_on_interval : ∀ (i : Fin N) (k : ℕ) (t : ℝ),
    hasEvent i k → trigTime i k ≤ t → (hasEvent i (k + 1) → t < trigTime i (k + 1)) →
      y t i = matMulVec (NormedSpace.exp ((t - trigTime i k) • A)) (x (trigTime i k) i)
  /-- Every time `t ≥ 0` lies in an active inter-event interval `[t_{k_i}, t_{k_i+1})` of agent `i`
  (no finite-time accumulation of events). -/
  exists_interval : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
    ∃ k : ℕ, hasEvent i k ∧ trigTime i k ≤ t ∧ (hasEvent i (k + 1) → t < trigTime i (k + 1))
  /-- Local error `e_i(t) = y_i(t) - x_i(t)` satisfies `‖e_i(t)‖ ≤ β e^{-λ t}` for all `t ≥ 0`. -/
  error_le_threshold : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
    ‖y t i - x t i‖ ≤ β * Real.exp (-lam * t)
  /-- At every subsequent event `t_{k_i + 1}`, the pre-reset error reaches the threshold
  `‖exp((t_{k_i+1} - t_{k_i}) A) x_i(t_{k_i}) - x_i(t_{k_i+1})‖ = β e^{-λ t_{k_i+1}}` (eq. (4)). -/
  trigger_at_threshold : ∀ (i : Fin N) (k : ℕ), hasEvent i (k + 1) →
    ‖matMulVec (NormedSpace.exp ((trigTime i (k + 1) - trigTime i k) • A))
        (x (trigTime i k) i) - x (trigTime i (k + 1)) i‖ =
      β * Real.exp (-lam * trigTime i (k + 1))

namespace UndelayedEventExecution

variable {N n m : ℕ} {G : Digraph (Fin N)}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {F : Matrix (Fin m) (Fin n) ℝ} {c β lam : ℝ}
  (exec : UndelayedEventExecution G A B F c β lam)

/-- Local state error `e_i(t) = y_i(t) - x_i(t)` (Section II.B, line 95). -/
noncomputable def error (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  exec.y t i - exec.x t i

/-- Model reset `y_i(t_{k_i}) = x_i(t_{k_i})` at every event instant (equation (3)). -/
@[simp]
theorem y_at_trigTime (i : Fin N) (k : ℕ) (hk : exec.hasEvent i k) :
    exec.y (exec.trigTime i k) i = exec.x (exec.trigTime i k) i := by
  have h := exec.y_eq_on_interval i k (exec.trigTime i k) hk le_rfl (exec.trigTime_strictMono i k)
  ext a
  simp [h]

/-- Error reset `e_i(t_{k_i}) = 0` at every event instant (Section III, line 164). -/
@[simp]
theorem error_at_trigTime (i : Fin N) (k : ℕ) (hk : exec.hasEvent i k) :
    exec.error (exec.trigTime i k) i = 0 := by
  simp [error, exec.y_at_trigTime i k hk]

/-- Monotonicity of active event times `trigTime i a ≤ trigTime i b` whenever `a ≤ b` and
`hasEvent i b`. -/
theorem trigTime_mono (i : Fin N) {a b : ℕ} (hab : a ≤ b) (hb : exec.hasEvent i b) :
    exec.trigTime i a ≤ exec.trigTime i b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hle ih =>
    have hc : exec.hasEvent i (c + 1) := hb
    exact (ih (exec.hasEvent_mono i c hc)).trans (exec.trigTime_strictMono i c hc).le

/-- Nonnegativity `0 ≤ trigTime i k` of every active event instant. -/
theorem trigTime_nonneg (i : Fin N) {k : ℕ} (hk : exec.hasEvent i k) :
    0 ≤ exec.trigTime i k := by
  rw [← exec.trigTime_zero i]
  exact exec.trigTime_mono i (Nat.zero_le k) hk

/-- Composite error bound `‖stackEuclidean (exec.error t)‖ ≤ √N * β * exp(-lam * t)` for all `t ≥ 0`
(Section III, line 164). -/
theorem norm_stackError_le (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    ‖stackEuclidean (exec.error t)‖ ≤ Real.sqrt N * β * Real.exp (-lam * t) := by
  have h1 := norm_stackEuclidean_le_sqrt_mul (exec.error t)
    (mul_nonneg hβ (Real.exp_pos _).le) fun i ↦ exec.error_le_threshold i t ht
  linarith

/-- Local control input `u_i(t) = c F ∑_{j ∈ \mathcal{N}_i}(y_i(t) - y_j(t))` (equation (2)). -/
noncomputable def controlInput (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin m) :=
  matMulVec (c • F) (consensusDiscrepancy G (exec.y t) i)

/-- Actuated forcing term `B u_i(t) = c B F z_i(t)` equals `matMulVec (c • (B * F)) z_i`. -/
theorem control_forcing_eq (t : ℝ) (i : Fin N) :
    matMulVec B (exec.controlInput t i) =
      matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y t) i) := by
  rw [controlInput, matMulVec_matMulVec, Matrix.mul_smul]

/-- Differential equation $\dot{y}_i(t) = A y_i(t)$ on every open inter-event interval
`(t_{k_i}, t_{k_i+1})` (equation (3)). -/
theorem hasDerivAt_y_on_interval (i : Fin N) (k : ℕ) (hk : exec.hasEvent i k)
    {t : ℝ} (ht_lo : exec.trigTime i k < t)
    (ht_hi : exec.hasEvent i (k + 1) → t < exec.trigTime i (k + 1)) :
    HasDerivAt (fun r ↦ exec.y r i) (matMulVec A (exec.y t i)) t := by
  let y₀ := exec.x (exec.trigTime i k) i
  have hd := hasDerivAt_exp_sub_mulVec A (exec.trigTime i k) y₀ t
  have hyeq : exec.y t i = matMulVec (NormedSpace.exp ((t - exec.trigTime i k) • A)) y₀ :=
    exec.y_eq_on_interval i k t hk ht_lo.le ht_hi
  rw [hyeq]
  have hev : ∀ᶠ r in 𝓝 t,
      exec.y r i = matMulVec (NormedSpace.exp ((r - exec.trigTime i k) • A)) y₀ := by
    have hmem_lo : Ioi (exec.trigTime i k) ∈ 𝓝 t := Ioi_mem_nhds ht_lo
    by_cases hk1 : exec.hasEvent i (k + 1)
    · have hmem_hi : Iio (exec.trigTime i (k + 1)) ∈ 𝓝 t := Iio_mem_nhds (ht_hi hk1)
      filter_upwards [Filter.inter_mem hmem_lo hmem_hi] with r hr
      exact exec.y_eq_on_interval i k r hk hr.1.le fun _ ↦ hr.2
    · filter_upwards [hmem_lo] with r hr
      exact exec.y_eq_on_interval i k r hk hr.le fun h ↦ absurd h hk1
  exact hd.congr_of_eventuallyEq hev

private lemma intervalIntegrable_y_of_bound (j : Fin N) :
    ∀ (K : ℕ) {b : ℝ},
      exec.hasEvent j K →
      exec.trigTime j K ≤ b →
      (exec.hasEvent j (K + 1) → b ≤ exec.trigTime j (K + 1)) →
      IntervalIntegrable (fun s ↦ exec.y s j) volume 0 b
  | 0, b, hk0, h0b, hb1 => by
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    have h0b' : 0 ≤ b := by rwa [exec.trigTime_zero j] at h0b
    let clm := realMatCLM n
    let g (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
      matMulVec (NormedSpace.exp ((s - exec.trigTime j 0) • A)) (exec.x (exec.trigTime j 0) j)
    have hg_cont : Continuous g := by
      have h1 : Continuous fun s : ℝ ↦ (s - exec.trigTime j 0) • A := by fun_prop
      exact (clm.continuous.comp (NormedSpace.exp_continuous.comp h1)).clm_apply continuous_const
    refine ⟨(hg_cont.intervalIntegrable 0 b).1.congr_fun_ae ?_, ?_⟩
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hne : ({0, b} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({0, b} : Set ℝ)).measure_zero volume
      filter_upwards [hne] with s hs_ne hs_mem
      have hs_ioo : s ∈ Ioo 0 b :=
        ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 fun h ↦ hs_ne (by simp [h])⟩
      symm
      refine exec.y_eq_on_interval j 0 s hk0 ?_ fun h1 ↦ lt_of_lt_of_le hs_ioo.2 (hb1 h1)
      rw [exec.trigTime_zero j]
      exact hs_ioo.1.le
    · rw [Set.Ioc_eq_empty (not_lt.mpr h0b')]
      exact integrableOn_empty
  | m + 1, b, hkm1, hamb, hb2 => by
    let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    let a := exec.trigTime j (m + 1)
    have hkm : exec.hasEvent j m := exec.hasEvent_mono j m hkm1
    have h_left : IntervalIntegrable (fun s ↦ exec.y s j) volume 0 a :=
      intervalIntegrable_y_of_bound j m hkm
        (exec.trigTime_strictMono j m hkm1).le fun _ ↦ le_rfl
    let clm := realMatCLM n
    let g (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
      matMulVec (NormedSpace.exp ((s - a) • A)) (exec.x a j)
    have hg_cont : Continuous g := by
      have h1 : Continuous fun s : ℝ ↦ (s - a) • A := by fun_prop
      exact (clm.continuous.comp (NormedSpace.exp_continuous.comp h1)).clm_apply continuous_const
    have h_right : IntervalIntegrable (fun s ↦ exec.y s j) volume a b := by
      refine ⟨(hg_cont.intervalIntegrable a b).1.congr_fun_ae ?_, ?_⟩
      · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        have hne : ({a, b} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume
        filter_upwards [hne] with s hs_ne hs_mem
        have hs_ioo : s ∈ Ioo a b :=
          ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 fun h ↦ hs_ne (by simp [h])⟩
        symm
        exact exec.y_eq_on_interval j (m + 1) s hkm1 hs_ioo.1.le fun h2 ↦
          lt_of_lt_of_le hs_ioo.2 (hb2 h2)
      · rw [Set.Ioc_eq_empty (not_lt.mpr hamb)]
        exact integrableOn_empty
    exact h_left.trans h_right

/-- Interval integrability of each agent's decoupled model trajectory `s ↦ exec.y s j` on
`[0, t]`. -/
theorem intervalIntegrable_y (j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ exec.y s j) volume 0 t := by
  obtain ⟨K, hk, hKt, hK1⟩ := exec.exists_interval j t ht
  exact intervalIntegrable_y_of_bound exec j K hk hKt fun h ↦ (hK1 h).le

/-- Interval integrability of `s ↦ consensusDiscrepancy G (exec.y s) i` on `[0, t]`. -/
theorem intervalIntegrable_discrepancy (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ consensusDiscrepancy G (exec.y s) i) volume 0 t := by
  have heq : (fun s ↦ consensusDiscrepancy G (exec.y s) i) =
      ∑ j ∈ neighborFinset G i, fun s ↦ exec.y s i - exec.y s j := by
    funext s
    simp [consensusDiscrepancy_def]
  rw [heq]
  refine IntervalIntegrable.sum (neighborFinset G i) fun j _ ↦ ?_
  exact (exec.intervalIntegrable_y i ht).sub (exec.intervalIntegrable_y j ht)

/-- Interval integrability of the stacked complex error vector on `[0, t]`. -/
theorem intervalIntegrable_stackErrorC {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦ (toLp 2 fun p : Fin N × Fin n ↦ ((exec.error s p.1).ofLp p.2 : ℂ) :
        EuclideanSpace ℂ (Fin N × Fin n))) volume 0 t := by
  have hcoord (p : Fin N × Fin n) :
      IntervalIntegrable (fun s : ℝ ↦ ((exec.error s p.1).ofLp p.2 : ℂ)) volume 0 t := by
    have hy_int : IntervalIntegrable (fun s : ℝ ↦ exec.y s p.1) volume 0 t :=
      exec.intervalIntegrable_y p.1 ht
    have hx_int : IntervalIntegrable (fun s : ℝ ↦ exec.x s p.1) volume 0 t :=
      (exec.x_continuousOn p.1 |>.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
    have he_int : IntervalIntegrable (fun s : ℝ ↦ exec.error s p.1) volume 0 t :=
      hy_int.sub hx_int
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) p.2).toContinuousLinearMap)
    exact ⟨proj.integrable_comp he_int.1, proj.integrable_comp he_int.2⟩
  have hsum :
      (fun s : ℝ ↦ (toLp 2 fun p : Fin N × Fin n ↦ ((exec.error s p.1).ofLp p.2 : ℂ) :
        EuclideanSpace ℂ (Fin N × Fin n))) =
      ∑ p : Fin N × Fin n,
        fun s : ℝ ↦ ((exec.error s p.1).ofLp p.2 : ℂ) • EuclideanSpace.single p (1 : ℂ) := by
    ext s q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine IntervalIntegrable.sum Finset.univ fun p _ ↦ ?_
  exact (hcoord p).smul_continuousOn continuousOn_const

/-- Exact variation-of-constants residual on `[t₀, t]` for `0 ≤ t₀ ≤ t`:
`exp((t - t₀) A) x_i(t₀) - x_i(t) = -∫ s in t₀..t, exp((t - s) A) (c B F z_i(s))`. -/
theorem exp_sub_mulVec_sub_x_eq_neg_integral (i : Fin N) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    matMulVec (NormedSpace.exp ((t - t₀) • A)) (exec.x t₀ i) - exec.x t i =
      -(∫ s in t₀..t,
        matMulVec (NormedSpace.exp ((t - s) • A))
          (matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y s) i))) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have ht_nn : 0 ≤ t := ht₀.trans ht
  have ht₀_uIcc : t₀ ∈ uIcc 0 t := by
    rw [uIcc_of_le ht_nn]
    exact ⟨ht₀, ht⟩
  let clm := realMatCLM n
  let f (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
    matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y s) i)
  have hf_int : IntervalIntegrable f volume 0 t := by
    let clmBF : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (c • (B * F)).toEuclideanLin.toContinuousLinearMap
    have hint := exec.intervalIntegrable_discrepancy i ht_nn
    exact ⟨clmBF.integrable_comp hint.1, clmBF.integrable_comp hint.2⟩
  have hint_t (a : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ matMulVec (NormedSpace.exp ((a - s) • A)) (f s)) volume 0 t :=
    intervalIntegrable_exp_sub_mulVec A a hf_int
  have hprop :
      matMulVec (NormedSpace.exp ((t - t₀) • A)) (exec.x t₀ i) =
        matMulVec (NormedSpace.exp (t • A)) (exec.x 0 i) +
          ∫ s in (0 : ℝ)..t₀, matMulVec (NormedSpace.exp ((t - s) • A)) (f s) := by
    rw [exec.x_integral_eq i t₀ ht₀, matMulVec_add, matMulVec_matMulVec]
    have hc0 : Commute ((t - t₀) • A) (t₀ • A) :=
      ((Commute.refl A).smul_left (t - t₀)).smul_right t₀
    rw [← NormedSpace.exp_add_of_commute hc0, ← add_smul, sub_add_cancel]
    congr 1
    let L := clm (NormedSpace.exp ((t - t₀) • A))
    have hcomm :
        (fun s : ℝ ↦ L (matMulVec (NormedSpace.exp ((t₀ - s) • A)) (f s))) =
          fun s : ℝ ↦ matMulVec (NormedSpace.exp ((t - s) • A)) (f s) := by
      funext s
      have hc : Commute ((t - t₀) • A) ((t₀ - s) • A) :=
        ((Commute.refl A).smul_left (t - t₀)).smul_right (t₀ - s)
      change matMulVec (NormedSpace.exp ((t - t₀) • A))
          (matMulVec (NormedSpace.exp ((t₀ - s) • A)) (f s)) =
        matMulVec (NormedSpace.exp ((t - s) • A)) (f s)
      rw [matMulVec_matMulVec, ← NormedSpace.exp_add_of_commute hc, ← add_smul]
      congr 3
      ring
    rw [← hcomm]
    exact (L.intervalIntegral_comp_comm
      ((hint_t t₀).mono_set (uIcc_subset_uIcc_left ht₀_uIcc))).symm
  rw [hprop, exec.x_integral_eq i t ht_nn,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hint_t t).mono_set (uIcc_subset_uIcc_left ht₀_uIcc))
      ((hint_t t).mono_set (uIcc_subset_uIcc_right ht₀_uIcc))]
  abel

private lemma hasDerivAt_x_of_continuousAt_y (i : Fin N) {T t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hy_cont : ∀ j : Fin N, ContinuousAt (fun r ↦ exec.y r j) t₀) :
    HasDerivAt (fun r ↦ exec.x r i)
      (matMulVec A (exec.x t₀ i) +
        matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y t₀) i)) t₀ := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have ht₀_uIcc : t₀ ∈ uIcc 0 T := by
    rw [uIcc_of_le (ht₀.1.trans ht₀.2).le]
    exact ⟨ht₀.1.le, ht₀.2.le⟩
  let clm := realMatCLM n
  let f (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
    matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y s) i)
  let g (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
    matMulVec (NormedSpace.exp ((-s) • A)) (f s)
  have hf_int : IntervalIntegrable f volume 0 T := by
    let clmBF : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (c • (B * F)).toEuclideanLin.toContinuousLinearMap
    have hint := exec.intervalIntegrable_discrepancy i (ht₀.1.trans ht₀.2).le
    exact ⟨clmBF.integrable_comp hint.1, clmBF.integrable_comp hint.2⟩
  have hg_int : IntervalIntegrable g volume 0 T := by
    have h0 : (fun s : ℝ ↦ matMulVec (NormedSpace.exp ((0 - s) • A)) (f s)) = g := by
      funext s
      simp [g]
    rw [← h0]
    exact intervalIntegrable_exp_sub_mulVec A 0 hf_int
  have hg_cont : ContinuousAt g t₀ := by
    have hΦ : ContinuousAt (fun s : ℝ ↦ clm (NormedSpace.exp ((-s) • A))) t₀ := by
      have h1 : Continuous fun s : ℝ ↦ (-s) • A := by fun_prop
      exact (clm.continuous.comp (NormedSpace.exp_continuous.comp h1)).continuousAt
    have hf_cont : ContinuousAt f t₀ := by
      let clmBF : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (c • (B * F)).toEuclideanLin.toContinuousLinearMap
      have hdisc : ContinuousAt (fun s ↦ consensusDiscrepancy G (exec.y s) i) t₀ := by
        have heq : (fun s ↦ consensusDiscrepancy G (exec.y s) i) =
            fun s ↦ ∑ j ∈ neighborFinset G i, (exec.y s i - exec.y s j) := by
          funext s
          simp [consensusDiscrepancy_def]
        rw [heq]
        exact continuousAt_finset_sum_aux (neighborFinset G i) fun j _ ↦
          (hy_cont i).sub (hy_cont j)
      exact clmBF.continuous.continuousAt.comp hdisc
    exact hΦ.clm_apply hf_cont
  have hI_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t₀) t₀ := by
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t₀) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        hg_int.1.aestronglyMeasurable (Ioc_mem_nhds ht₀.1 ht₀.2)
    have hint_nhds : IntervalIntegrable g volume 0 t₀ :=
      hg_int.mono_set (uIcc_subset_uIcc_left ht₀_uIcc)
    exact intervalIntegral.integral_hasDerivAt_right hint_nhds hmeas hg_cont
  let rhs (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
    matMulVec (NormedSpace.exp (r • A)) (exec.x 0 i + ∫ s in (0 : ℝ)..r, g s)
  have hev : ∀ᶠ r in 𝓝 t₀, exec.x r i = rhs r := by
    filter_upwards [Ioi_mem_nhds ht₀.1, Iio_mem_nhds ht₀.2] with r hr_lo hr_hi
    have hr_uIcc : r ∈ uIcc 0 T := by
      rw [uIcc_of_le (ht₀.1.trans ht₀.2).le]
      exact ⟨hr_lo.le, hr_hi.le⟩
    rw [exec.x_integral_eq i r hr_lo.le]
    dsimp only [rhs]
    rw [matMulVec_add]
    congr 1
    let L := clm (NormedSpace.exp (r • A))
    have hcomm :
        (fun s : ℝ ↦ matMulVec (NormedSpace.exp ((r - s) • A)) (f s)) =
          fun s : ℝ ↦ L (g s) := by
      funext s
      have hc : Commute (r • A) ((-s) • A) :=
        ((Commute.refl A).smul_left r).smul_right (-s)
      have hexp_eq : NormedSpace.exp ((r - s) • A) =
          NormedSpace.exp (r • A) * NormedSpace.exp ((-s) • A) := by
        rw [sub_eq_add_neg, add_smul, NormedSpace.exp_add_of_commute hc]
      dsimp only [L, g]
      change matMulVec (NormedSpace.exp ((r - s) • A)) (f s) =
        matMulVec (NormedSpace.exp (r • A)) (matMulVec (NormedSpace.exp ((-s) • A)) (f s))
      rw [hexp_eq, matMulVec_matMulVec, matMulVec_matMulVec, matMulVec_matMulVec]
    rw [hcomm]
    exact L.intervalIntegral_comp_comm (hg_int.mono_set (uIcc_subset_uIcc_left hr_uIcc))
  have hrhs_deriv :
      HasDerivAt rhs
        (matMulVec (A * NormedSpace.exp (t₀ • A)) (exec.x 0 i + ∫ s in (0 : ℝ)..t₀, g s) +
          matMulVec (NormedSpace.exp (t₀ • A)) (g t₀)) t₀ := by
    have hd_exp : HasDerivAt (fun r ↦ clm (NormedSpace.exp (r • A)))
        (clm (A * NormedSpace.exp (t₀ • A))) t₀ :=
      clm.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_exp_smul_const' A t₀)
    have hd_vec : HasDerivAt (fun r ↦ exec.x 0 i + ∫ s in (0 : ℝ)..r, g s) (g t₀) t₀ :=
      hI_deriv.const_add (exec.x 0 i)
    exact hd_exp.clm_apply hd_vec
  refine (hrhs_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
  have h1 :
      matMulVec (A * NormedSpace.exp (t₀ • A)) (exec.x 0 i + ∫ s in (0 : ℝ)..t₀, g s) =
        matMulVec A (exec.x t₀ i) := by
    rw [← matMulVec_matMulVec]
    congr 1
    exact (Filter.EventuallyEq.eq_of_nhds hev).symm
  have h2 : matMulVec (NormedSpace.exp (t₀ • A)) (g t₀) = f t₀ := by
    dsimp only [g]
    have hc : Commute (t₀ • A) ((-t₀) • A) :=
      ((Commute.refl A).smul_left t₀).smul_right (-t₀)
    rw [matMulVec_matMulVec, ← NormedSpace.exp_add_of_commute hc]
    have hzero : t₀ • A + (-t₀) • A = 0 := by simp
    rw [hzero, NormedSpace.exp_zero]
    ext a
    simp
  rw [h1, h2]

private lemma integral_sub_of_hasDerivAt_off_list {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F F' : ℝ → E} :
    ∀ (l : List ℝ) {a b : ℝ},
      a ≤ b →
      ContinuousOn F (Icc a b) →
      IntervalIntegrable F' volume a b →
      l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ Ioo a b) →
      (∀ s ∈ Ioo a b, s ∉ l → HasDerivAt F (F' s) s) →
      (∫ s in a..b, F' s) = F b - F a
  | [], a, b, hab, hcont, hint, _, _, hderiv => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
        (fun s hs ↦ hderiv s hs (List.not_mem_nil)) hint
        ((hcont.continuousWithinAt (left_mem_Icc.mpr hab)).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hlt)))
        ((hcont.continuousWithinAt (right_mem_Icc.mpr hab)).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hlt)))
  | x :: xs, a, b, hab, hcont, hint, hpair, hmem, hderiv => by
    have hx_ioo : x ∈ Ioo a b := hmem x (List.mem_cons_self ..)
    have hax : a < x := hx_ioo.1
    have hxb : x < b := hx_ioo.2
    have hx_mem_uIcc : x ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨hax.le, hxb.le⟩
    have hpair_xs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hx_lt_xs : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpair).1
    have h_left : (∫ s in a..x, F' s) = F x - F a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hax ?_
        (hint.mono_set (uIcc_subset_uIcc_left hx_mem_uIcc))
        (((hcont.mono (Icc_subset_Icc_right hxb.le)).continuousWithinAt
          (left_mem_Icc.mpr hax.le)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hax)))
        (((hcont.mono (Icc_subset_Icc_right hxb.le)).continuousWithinAt
          (right_mem_Icc.mpr hax.le)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hax)))
      intro s hs
      refine hderiv s ⟨hs.1, hs.2.trans hxb⟩ fun hsl ↦ ?_
      rcases List.mem_cons.mp hsl with rfl | hxs
      · exact lt_irrefl s hs.2
      · exact not_lt_of_ge hs.2.le (hx_lt_xs s hxs)
    have h_right : (∫ s in x..b, F' s) = F b - F x := by
      refine integral_sub_of_hasDerivAt_off_list xs hxb.le
        (hcont.mono (Icc_subset_Icc_left hax.le))
        (hint.mono_set (uIcc_subset_uIcc_right hx_mem_uIcc))
        hpair_xs
        (fun y hy ↦ ⟨hx_lt_xs y hy, (hmem y (List.mem_cons_of_mem x hy)).2⟩)
        fun s hs hnotxs ↦ hderiv s ⟨hax.trans hs.1, hs.2⟩ fun hsl ↦ ?_
      rcases List.mem_cons.mp hsl with rfl | hxs
      · exact lt_irrefl s hs.1
      · exact hnotxs hxs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hx_mem_uIcc))
      (hint.mono_set (uIcc_subset_uIcc_right hx_mem_uIcc)), h_left, h_right]
    abel

/-- **Disagreement modal Duhamel integral identity** (equations (9), (13)–(14)):
for any `D : LaplacianJordanDecomposition G` and `T ≥ 0`, the modal disagreement state
`z(T) = toLp 2 (D.modalTail x_ℂ(T))` satisfies
`z(T) = exp(T \hat{A}) z(0) + ∫ s in 0..T, exp((T - s) \hat{A}) \hat{B} e_ℂ(s)`. -/
theorem modalTail_duh_eq (D : LaplacianJordanDecomposition G)
    (T : ℝ) (hT : 0 ≤ T) :
    let xC : ℝ → Fin N × Fin n → ℂ := fun t p ↦ ((exec.x t p.1).ofLp p.2 : ℂ)
    let eC : ℝ → EuclideanSpace ℂ (Fin N × Fin n) :=
      fun t ↦ toLp 2 fun p ↦ ((exec.error t p.1).ofLp p.2 : ℂ)
    let H := hatAMatrix A (B * F) c D.tailMatrix
    let B_hat : Matrix (Fin (N - 1) × Fin n) (Fin N × Fin n) ℂ :=
      ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * F).map Complex.ofReal
    let z : ℝ → EuclideanSpace ℂ (Fin (N - 1) × Fin n) := fun t ↦ toLp 2 (D.modalTail (xC t))
    z T =
      matMulVec (NormedSpace.exp ((T : ℂ) • H)) (z 0) +
        ∫ s in (0 : ℝ)..T,
          matMulVec (NormedSpace.exp (((T - s : ℝ) : ℂ) • H)) (matMulVec B_hat (eC s)) := by
  intro xC eC H B_hat z
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ) :=
    .restrictScalars ℚ ℂ _
  let clmH : Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ →L[ℂ]
      EuclideanSpace ℂ (Fin (N - 1) × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (N - 1) × Fin n) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearMap
  let Φ (s : ℝ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (N - 1) × Fin n) :=
    clmH (NormedSpace.exp (((T - s : ℝ) : ℂ) • H))
  let g (s : ℝ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n) := matMulVec B_hat (eC s)
  let F_fun (s : ℝ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n) := Φ s (z s)
  let F'_fun (s : ℝ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n) := Φ s (g s)
  have hΦ_deriv (s : ℝ) :
      HasDerivAt Φ (clmH (-(NormedSpace.exp (((T - s : ℝ) : ℂ) • H) * H))) s := by
    have hd_sub : HasDerivAt (fun r : ℝ ↦ (((T - r : ℝ) : ℂ))) (-1) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := (hasDerivAt_id s).const_sub T
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_sub,
        Complex.ofReal_neg, Complex.ofReal_one] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    have hd_exp :
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (((T - r : ℝ) : ℂ) • H))
          (-(NormedSpace.exp (((T - s : ℝ) : ℂ) • H) * H)) s := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const H (((T - s : ℝ) : ℂ))).scomp s hd_sub
    exact (clmH.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd_exp
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt
  have hz_decomp : z = ∑ q : Fin (N - 1) × Fin n,
      fun t ↦ D.modalTail (xC t) q • EuclideanSpace.single q (1 : ℂ) := by
    ext t p
    simp [z, Finset.sum_apply, Pi.single_apply]
  have hz_cont : ContinuousOn z (Icc 0 T) := by
    have hz_eq :
        z = fun t ↦ ∑ q : Fin (N - 1) × Fin n,
          D.modalTail (xC t) q •
            (EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)) := by
      ext t p; simp [z, Finset.sum_apply, Pi.single_apply]
    rw [hz_eq]
    refine continuousOn_finset_sum_aux (Finset.univ : Finset (Fin (N - 1) × Fin n))
      (f := fun q t ↦ D.modalTail (xC t) q •
        (EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)))
      fun q _ ↦
        ContinuousOn.smul
          (f := fun t ↦ D.modalTail (xC t) q)
          (g := fun _ : ℝ ↦
            (EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)))
          ?_ continuousOn_const
    simp_rw [D.modalTail_apply]
    refine continuousOn_finset_sum_aux (Finset.univ : Finset (Fin N)) fun j _ ↦
      ContinuousOn.mul continuousOn_const ?_
    have hxj : ContinuousOn (fun t ↦ exec.x t j) (Icc 0 T) :=
      (exec.x_continuousOn j).mono Icc_subset_Ici_self
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) q.2).toContinuousLinearMap)
    exact proj.continuous.comp_continuousOn hxj
  have hg_int : IntervalIntegrable g volume 0 T := by
    let clmB : EuclideanSpace ℂ (Fin N × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (N - 1) × Fin n) :=
      B_hat.toEuclideanLin.toContinuousLinearMap
    have hint := exec.intervalIntegrable_stackErrorC hT
    exact ⟨clmB.integrable_comp hint.1, clmB.integrable_comp hint.2⟩
  have hF'_int : IntervalIntegrable F'_fun volume 0 T := by
    let bE := Module.finBasis ℂ (EuclideanSpace ℂ (Fin (N - 1) × Fin n))
    let dE : ℕ := Module.finrank ℂ (EuclideanSpace ℂ (Fin (N - 1) × Fin n))
    have hdecomp : F'_fun =
        ∑ a : Fin dE, fun s ↦ bE.repr (g s) a • Φ s (bE a) := by
      funext s
      rw [Finset.sum_apply]
      change Φ s (g s) = _
      conv_lhs => rw [← bE.sum_repr (g s), map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul]
    rw [hdecomp]
    refine IntervalIntegrable.sum (Finset.univ : Finset (Fin dE)) fun a _ ↦ ?_
    let coordCLM := (bE.coord a).toContinuousLinearMap
    have hcoord : IntervalIntegrable (fun s ↦ bE.repr (g s) a) volume 0 T :=
      ⟨coordCLM.integrable_comp hg_int.1, coordCLM.integrable_comp hg_int.2⟩
    exact hcoord.smul_continuousOn ((hΦ_cont.clm_apply continuous_const).continuousOn)
  choose K_bound hK_ev hK_le hK_hi using fun j : Fin N ↦ exec.exists_interval j T hT
  let S_pts : Finset ℝ :=
    (Finset.univ.biUnion fun j : Fin N ↦
      (Finset.range (K_bound j + 1)).image (exec.trigTime j)).filter fun r ↦ 0 < r ∧ r < T
  let l : List ℝ := S_pts.sort (· ≤ ·)
  have hF'_deriv : ∀ s ∈ Ioo 0 T, s ∉ l → HasDerivAt F_fun (F'_fun s) s := by
    intro s hs hsl
    have hy_cont (j : Fin N) : ContinuousAt (fun r ↦ exec.y r j) s := by
      obtain ⟨k, hk_ev, hk_le, hk_hi⟩ := exec.exists_interval j s hs.1.le
      have hk_bound : k ≤ K_bound j := by
        by_contra hgt
        push Not at hgt
        have hk1 : exec.hasEvent j (K_bound j + 1) := by
          have hstep : K_bound j + 1 ≤ k := hgt
          clear hgt hk_le hk_hi
          induction hstep with
          | refl => exact hk_ev
          | @step m hle ih => exact ih (exec.hasEvent_mono j m hk_ev)
        have hT_lt := hK_hi j hk1
        have h_mono := exec.trigTime_mono j hgt hk_ev
        linarith [hs.2]
      have hne : s ≠ exec.trigTime j k := by
        intro heq
        have hmemS : s ∈ S_pts := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩, hs.1, hs.2⟩
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), heq.symm⟩
        exact hsl ((Finset.mem_sort (· ≤ ·)).mpr hmemS)
      exact (exec.hasDerivAt_y_on_interval j k hk_ev
        (lt_of_le_of_ne hk_le hne.symm) hk_hi).continuousAt
    have hx_deriv (j : Fin N) :
        HasDerivAt (fun r ↦ exec.x r j)
          (matMulVec A (exec.x s j) +
            matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y s) j)) s :=
      exec.hasDerivAt_x_of_continuousAt_y j hs hy_cont
    have hz_deriv : HasDerivAt z (matMulVec H (z s) + g s) s := by
      have hcoord_deriv (q : Fin (N - 1) × Fin n) :
          HasDerivAt (fun r ↦ D.modalTail (xC r) q) ((matMulVec H (z s) + g s).ofLp q) s := by
        simp_rw [D.modalTail_apply]
        have hterm (j : Fin N) :
            HasDerivAt (fun r ↦ D.S_L_inv_tail q.1 j * xC r (j, q.2))
              (D.S_L_inv_tail q.1 j *
                ((matMulVec A (exec.x s j) +
                  matMulVec (c • (B * F))
                    (consensusDiscrepancy G (exec.y s) j)).ofLp q.2 : ℂ)) s := by
          let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
            Complex.ofRealCLM.comp
              ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) q.2).toContinuousLinearMap)
          have hxj_q :
              HasDerivAt (fun r ↦ xC r (j, q.2))
                (((matMulVec A (exec.x s j) +
                  matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y s) j)).ofLp q.2 : ℂ)) s :=
            proj.hasFDerivAt.comp_hasDerivAt s (hx_deriv j)
          exact hxj_q.const_mul (D.S_L_inv_tail q.1 j)
        have hsum_d := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        have hsum_fun :
            (∑ j : Fin N, fun r ↦ D.S_L_inv_tail q.1 j * xC r (j, q.2)) =
              fun r ↦ ∑ j : Fin N, D.S_L_inv_tail q.1 j * xC r (j, q.2) := by
          funext r
          exact Finset.sum_apply r Finset.univ _
        rw [hsum_fun] at hsum_d
        refine hsum_d.congr_deriv ?_
        let rhsC : Fin N × Fin n → ℂ :=
          ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A.map Complex.ofReal +
            complexLaplacian G ⊗ₖ ((c • (B * F)).map Complex.ofReal)) *ᵥ xC s +
            (complexLaplacian G ⊗ₖ ((c • (B * F)).map Complex.ofReal)) *ᵥ (eC s).ofLp
        have hrhs_eq (j : Fin N) :
            ((matMulVec A (exec.x s j) +
              matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y s) j)).ofLp q.2 : ℂ) =
              rhsC (j, q.2) := by
          rw [WithLp.ofLp_add, Pi.add_apply, Complex.ofReal_add]
          have hA_part :
              ((matMulVec A (exec.x s j)).ofLp q.2 : ℂ) =
                (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A.map Complex.ofReal) *ᵥ xC s) (j, q.2) := by
            rw [ofLp_matMulVec, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
              Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
              Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp [xC]
            · intro j' _ hj'
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              simp [hj'.symm]
            · intro hj
              exact False.elim (hj (Finset.mem_univ j))
          have hy_split (u : Fin N) (b : Fin n) :
              ((exec.y s u).ofLp b : ℂ) = xC s (u, b) + (eC s).ofLp (u, b) := by
            simp [xC, eC, error]
          have hL_part (v : Fin N → EuclideanSpace ℝ (Fin n)) (vC : Fin N × Fin n → ℂ)
              (hvC : ∀ u b, ((v u).ofLp b : ℂ) = vC (u, b)) :
              ((matMulVec (c • (B * F)) (consensusDiscrepancy G v j)).ofLp q.2 : ℂ) =
                ((complexLaplacian G ⊗ₖ ((c • (B * F)).map Complex.ofReal)) *ᵥ vC) (j, q.2) := by
            rw [ofLp_matMulVec, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
              Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
            have h1 :
                (∑ b : Fin n, ((c • (B * F)) q.2 b *
                  (consensusDiscrepancy G v j).ofLp b : ℝ) : ℂ) =
                  ∑ b : Fin n,
                    (((c • (B * F)).map Complex.ofReal) q.2 b) *
                      ∑ u' : Fin N, complexLaplacian G j u' * vC (u', b) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Complex.ofReal_mul]
              congr 1
              have hdisc_eq : (consensusDiscrepancy G v j).ofLp b =
                  ((laplacianMatrix G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
                    fun p : Fin N × Fin n ↦ (v p.1).ofLp p.2) (j, b) := by
                rw [laplacianMatrix_kronecker_one_mulVec_apply G
                  (fun u' b' ↦ (v u').ofLp b') j b]
                simp [consensusDiscrepancy_def, WithLp.ofLp_sum]
              rw [hdisc_eq, Matrix.mulVec, dotProduct, ← Finset.univ_product_univ,
                Finset.sum_product, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun u' _ ↦ ?_
              rw [Finset.sum_eq_single b]
              · simp [hvC]
              · intro b' _ hb'
                simp [hb'.symm]
              · intro hb
                exact False.elim (hb (Finset.mem_univ b))
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [Matrix.kroneckerMap_apply]
            ring
          rw [hA_part]
          have hL_y := hL_part (exec.y s) (fun p ↦ xC s p + (eC s).ofLp p)
            fun u b ↦ hy_split u b
          have h_vec_eq : (fun p ↦ xC s p + (eC s).ofLp p) = xC s + (eC s).ofLp := rfl
          rw [h_vec_eq, Matrix.mulVec_add, Pi.add_apply] at hL_y
          dsimp only [rhsC]
          rw [hL_y, Matrix.add_mulVec]
          simp only [Pi.add_apply]
          ring
        simp_rw [hrhs_eq]
        have hmodal := D.modalTail_closedLoop (A.map Complex.ofReal)
          ((c • (B * F)).map Complex.ofReal) (xC s) (eC s).ofLp
        have hmodal_q := congrFun hmodal q
        rw [D.modalTail_apply] at hmodal_q
        rw [hmodal_q]
        simp only [WithLp.ofLp_add, Pi.add_apply, ofLp_matMulVec]
        congr 1
        · congr 1
          ext p1 p2
          simp only [H, hatAMatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_mul]
          split_ifs <;> ring
        · congr 1
          ext p1 p2
          simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.map_apply, Complex.ofReal_mul]
          ring
      have hsum_s :
          (∑ q : Fin (N - 1) × Fin n,
            fun t ↦ D.modalTail (xC t) q • EuclideanSpace.single q (1 : ℂ)) s = z s := by
        rw [← hz_decomp]
      rw [hz_decomp]
      have hterm_q (q : Fin (N - 1) × Fin n) :
          HasDerivAt (fun r ↦ D.modalTail (xC r) q • EuclideanSpace.single q (1 : ℂ))
            (((matMulVec H (z s) + g s).ofLp q) • EuclideanSpace.single q (1 : ℂ)) s :=
        (hcoord_deriv q).smul_const (EuclideanSpace.single q (1 : ℂ))
      have hsum := HasDerivAt.sum fun q (_ : q ∈ Finset.univ) ↦ hterm_q q
      refine hsum.congr_deriv ?_
      rw [hsum_s]
      ext p
      simp [Finset.sum_apply, Pi.single_apply]
    let restrictR :
        (EuclideanSpace ℂ (Fin (N - 1) × Fin n) →L[ℂ]
          EuclideanSpace ℂ (Fin (N - 1) × Fin n)) →L[ℝ]
        (EuclideanSpace ℂ (Fin (N - 1) × Fin n) →L[ℝ]
          EuclideanSpace ℂ (Fin (N - 1) × Fin n)) :=
      LinearMap.mkContinuous
        { toFun := fun T ↦ T.restrictScalars ℝ
          map_add' := fun _ _ ↦ by ext; rfl
          map_smul' := fun _ _ ↦ by ext; rfl }
        1
        (fun T ↦ by dsimp; rw [ContinuousLinearMap.norm_restrictScalars, one_mul])
    have hΦ_derivR : HasDerivAt (fun r ↦ restrictR (Φ r))
        (restrictR (clmH (-(NormedSpace.exp (((T - s : ℝ) : ℂ) • H) * H)))) s :=
      restrictR.hasFDerivAt.comp_hasDerivAt s (hΦ_deriv s)
    have hd : HasDerivAt F_fun
        ((restrictR (clmH (-(NormedSpace.exp (((T - s : ℝ) : ℂ) • H) * H)))) (z s) +
          (restrictR (Φ s)) (matMulVec H (z s) + g s)) s :=
      hΦ_derivR.clm_apply hz_deriv
    refine hd.congr_deriv ?_
    have hcancel :
        (restrictR (clmH (-(NormedSpace.exp (((T - s : ℝ) : ℂ) • H) * H)))) (z s) +
          (restrictR (Φ s)) (matMulVec H (z s)) = 0 := by
      ext p
      simp only [Complex.ofReal_sub, map_neg, neg_apply, PiLp.add_apply, PiLp.neg_apply,
        PiLp.zero_apply]
      have h1 :
          ((restrictR (clmH (NormedSpace.exp (((T : ℂ) - (s : ℂ)) • H) * H))) (z s)).ofLp p =
            ((NormedSpace.exp (((T : ℂ) - (s : ℂ)) • H) * H) *ᵥ (z s).ofLp) p := rfl
      have h2 :
          ((restrictR (Φ s)) (matMulVec H (z s))).ofLp p =
            (NormedSpace.exp (((T - s : ℝ) : ℂ) • H) *ᵥ (H *ᵥ (z s).ofLp)) p := rfl
      rw [h1, h2, ← Matrix.mulVec_mulVec, ← Complex.ofReal_sub]
      exact neg_add_cancel (G := ℂ) _
    have hlin :
        (restrictR (Φ s)) (matMulVec H (z s) + g s) =
          (restrictR (Φ s)) (matMulVec H (z s)) + F'_fun s :=
      map_add (restrictR (Φ s)) _ _
    rw [hlin, ← add_assoc, hcancel, zero_add]
  have hl_lt : l.Pairwise (· < ·) := by
    have hle : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S_pts (· ≤ ·)
    have hnd : l.Nodup := Finset.sort_nodup S_pts (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hle i j hi hj hij) ?_
    intro heq
    have hij_eq := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    exact (Nat.ne_of_lt hij) (Fin.ext_iff.mp hij_eq)
  have hftc := integral_sub_of_hasDerivAt_off_list l hT
    (hΦ_cont.continuousOn.clm_apply hz_cont) hF'_int
    hl_lt
    (fun x hx ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hx)).2)
    hF'_deriv
  have hFT : F_fun T = z T := by
    ext p
    simp [F_fun, Φ, clmH]
  have hF0 : F_fun 0 = matMulVec (NormedSpace.exp ((T : ℂ) • H)) (z 0) := by
    ext p
    simp [F_fun, Φ, clmH]
  rw [← hFT, ← hF0]
  have hdiff : F_fun T - F_fun 0 = ∫ s in (0 : ℝ)..T, F'_fun s := hftc.symm
  calc
    F_fun T = (F_fun T - F_fun 0) + F_fun 0 := (sub_add_cancel _ _).symm
    _ = F_fun 0 + ∫ s in (0 : ℝ)..T, F'_fun s := by rw [hdiff, add_comm]

end UndelayedEventExecution

end Execution

end Papers.arxiv_1502_03500
