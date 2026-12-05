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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Constant-Delay Event-Triggered Execution and Modal Duhamel Formula

This module formalizes the constant-delay closed-loop event-triggered execution, trajectory
integrability, local and delayed error definitions, reference-trajectory variation-of-constants
bounds, and the modal disagreement Duhamel integral equation (`arXiv:1502.03500v1`, Section IV,
equations (30)–(36), (39)–(41), lines 370–510).

## Main declarations

- `Papers.arxiv_1502_03500.DelayedEventExecution`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.localError`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.delayedError`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.y_d_eq_exp_sub_on_interval`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.y_d_rightContinuousAt`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.delayedError_rightContinuousAt`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.x_sub_exp_mulVec_eq_integral`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.refError_norm_le_integral`,
  `Papers.arxiv_1502_03500.DelayedEventExecution.modalTail_eq_integral`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section IV, eqs. (30)–(36), (39)–(41),
  lines 370–510.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

private noncomputable def realMatCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (n := Fin n) (m := Fin n)).trans
    LinearMap.toContinuousLinearMap |>.toContinuousLinearMap

private noncomputable def complexMatCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℂ] EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) (n := ι) (m := ι)).trans
    LinearMap.toContinuousLinearMap |>.toContinuousLinearMap

private lemma compl_pair_mem_ae (a b : ℝ) : ({a, b} : Set ℝ)ᶜ ∈ ae volume := by
  rw [mem_ae_iff, compl_compl]
  exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume

private lemma continuous_exp_sub_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Continuous fun s : ℝ ↦ matMulVec (NormedSpace.exp ((s - t₀) • A)) v := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  exact ((realMatCLM n).continuous.comp
    (NormedSpace.exp_continuous.comp (by fun_prop))).clm_apply continuous_const

private lemma exp_sub_mulVec_comp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    matMulVec (NormedSpace.exp ((a - b) • A)) (matMulVec (NormedSpace.exp ((b - c) • A)) v) =
      matMulVec (NormedSpace.exp ((a - c) • A)) v := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  rw [matMulVec_matMulVec, ← NormedSpace.exp_add_of_commute
    (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
  congr 2
  ring_nf

private lemma intervalIntegrable_clm {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Φ : ℝ → E →L[𝕜] F} (hΦ : Continuous Φ) {g : ℝ → E} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ Φ s (g s)) volume a b := by
  let bE := Module.finBasis 𝕜 E
  rw [show (fun s ↦ Φ s (g s)) =
      ∑ i : Fin (Module.finrank 𝕜 E), fun s ↦ bE.repr (g s) i • Φ s (bE i) by
    ext s
    rw [Finset.sum_apply]
    conv_lhs => rw [← bE.sum_repr (g s), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  let cCLM := (bE.coord i).toContinuousLinearMap
  have hcoord : IntervalIntegrable (fun s ↦ bE.repr (g s) i) volume a b :=
    ⟨cCLM.integrable_comp hg.1, cCLM.integrable_comp hg.2⟩
  exact hcoord.smul_continuousOn (hΦ.clm_apply continuous_const).continuousOn

private lemma intervalIntegrable_of_eqOn_Ioo_continuous {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (heq : ∀ s ∈ Ioo a b, f s = g s) : IntervalIntegrable f volume a b := by
  have hae : ∀ᵐ s ∂volume.restrict (uIoc a b), f s = g s := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_pair_mem_ae a b] with s hs hmem
    rw [uIoc_of_le hab] at hmem
    exact heq s ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ hs (by simp [h]))⟩
  exact (hg.intervalIntegrable a b).congr_ae (hae.mono fun _ h ↦ h.symm)

private lemma intervalIntegrable_toLp_complex {ι : Type*} [Fintype ι] {f : ℝ → ι → ℂ} {a b : ℝ}
    (hf : ∀ p : ι, IntervalIntegrable (fun s ↦ f s p) volume a b) :
    IntervalIntegrable (fun s ↦ (toLp 2 (f s) : EuclideanSpace ℂ ι)) volume a b := by
  classical
  rw [show (fun s ↦ (toLp 2 (f s) : EuclideanSpace ℂ ι)) =
      ∑ p : ι, fun s ↦ f s p • EuclideanSpace.single p (1 : ℂ) by
    ext s q
    rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [EuclideanSpace.single]]
  exact IntervalIntegrable.sum Finset.univ fun p _ ↦ (hf p).smul_continuousOn continuousOn_const

private lemma continuousAt_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have h1 : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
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
      funext t; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_complexMatCLM_exp_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ complexMatCLM ι (NormedSpace.exp (((b - r : ℝ) : ℂ) • M)))
      (complexMatCLM ι (-(NormedSpace.exp (((b - s : ℝ) : ℂ) • M) * M))) s := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hd_sub : HasDerivAt (fun r : ℝ ↦ (((b - r : ℝ) : ℂ))) (-1) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ b - r) (-1) s := (hasDerivAt_id s).const_sub b
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
  have hd_exp :
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (((b - r : ℝ) : ℂ) • M))
        (-(NormedSpace.exp (((b - s : ℝ) : ℂ) • M) * M)) s := by
    simpa only [Function.comp_def, neg_one_smul] using
      (hasDerivAt_exp_smul_const M (((b - s : ℝ) : ℂ))).scomp s hd_sub
  exact ((complexMatCLM ι).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd_exp

/-! ### Constant-Delay Closed-Loop Event-Triggered Execution -/

section DelayedExecution

/-- Closed-loop trajectory and event-triggering schedule for `N` agents with constant
communication delay `d ≥ 0`, governed by
$\dot{x}_i(t) = A x_i(t) + c B F \sum_{j \in \mathcal{N}_i}(y_i^d(t) - y_j^d(t))$, local
event-monitoring models $y_i(t) = e^{A(t - t_{k_i})} x_i(t_{k_i})$, and delayed models
$y_i^d(t)$ updated at $t_{k_i} + d$ with $y_i^d(t_{k_i} + d) = e^{A d} x_i(t_{k_i})$
(`arXiv:1502.03500v1`, Section IV, equations (30)–(33)). -/
structure DelayedEventExecution {N n m : ℕ} (G : Digraph (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (c β lam d : ℝ) where
  /-- Continuous physical state trajectories `x_i(t) ∈ ℝ^n` for `t ≥ 0`. -/
  x : ℝ → Fin N → EuclideanSpace ℝ (Fin n)
  /-- Local decoupled model states `y_i(t) ∈ ℝ^n` used for local event detection. -/
  y : ℝ → Fin N → EuclideanSpace ℝ (Fin n)
  /-- Delayed model states `y_i^d(t) ∈ ℝ^n` available to neighbors and local control law. -/
  y_d : ℝ → Fin N → EuclideanSpace ℝ (Fin n)
  /-- Sequence of local event-triggering instants `t_{k_i}` for agent `i`. -/
  trigTime : Fin N → ℕ → ℝ
  /-- Predicate recording whether agent `i` generates a `k`-th event (`k = 0` at `t = 0`). -/
  hasEvent : Fin N → ℕ → Prop
  /-- Every agent initializes at `t_{0_i} = 0`. -/
  hasEvent_zero : ∀ i : Fin N, hasEvent i 0
  /-- Initial event instant `t_{0_i} = 0`. -/
  trigTime_zero : ∀ i : Fin N, trigTime i 0 = 0
  /-- Downward closure of active event indices. -/
  hasEvent_mono : ∀ (i : Fin N) (k : ℕ), hasEvent i (k + 1) → hasEvent i k
  /-- Strict monotonicity `t_{k_i} < t_{k_i + 1}` of consecutive event instants. -/
  trigTime_strictMono :
    ∀ (i : Fin N) (k : ℕ), hasEvent i (k + 1) → trigTime i k < trigTime i (k + 1)
  /-- Every time `t ≥ 0` lies in a well-defined inter-event interval `[t_{k_i}, t_{k_i+1})`. -/
  exists_interval : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
    ∃ k : ℕ, hasEvent i k ∧ trigTime i k ≤ t ∧ (hasEvent i (k + 1) → t < trigTime i (k + 1))
  /-- Continuity of each agent's physical trajectory `x_i` on `[0, ∞)`. -/
  x_continuousOn : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Ici 0)
  /-- Variation-of-constants integral law for `x_i` on `[0, ∞)` using `y_d` (eqs. (33), (36)). -/
  x_integral_eq : ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
    x t i = matMulVec (NormedSpace.exp (t • A)) (x 0 i) +
      ∫ s in (0 : ℝ)..t, matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec (c • (B * F)) (consensusDiscrepancy G (y_d s) i))
  /-- Local model propagation `y_i(t) = exp((t - t_{k_i}) A) x_i(t_{k_i})` on `[t_{k_i}, t_{k_i+1})`
  (equations (31)–(32)). -/
  y_eq_on_interval : ∀ (i : Fin N) (k : ℕ) (t : ℝ),
    hasEvent i k → trigTime i k ≤ t → (hasEvent i (k + 1) → t < trigTime i (k + 1)) →
      y t i = matMulVec (NormedSpace.exp ((t - trigTime i k) • A)) (x (trigTime i k) i)
  /-- Initial-window propagation `y_i^d(t) = exp(t A) x_i(0)` for `0 ≤ t < d`. -/
  y_d_eq_before_delay : ∀ (i : Fin N) (t : ℝ), 0 ≤ t → t < d →
    y_d t i = matMulVec (NormedSpace.exp (t • A)) (x 0 i)
  /-- Delayed model propagation `y_i^d(t) = exp((t - (t_{k_i} + d)) A) (exp(d A) x_i(t_{k_i}))`
  on `[t_{k_i} + d, t_{k_i+1} + d)` (equations (31)–(32)). -/
  y_d_eq_on_interval : ∀ (i : Fin N) (k : ℕ) (t : ℝ),
    hasEvent i k → trigTime i k + d ≤ t → (hasEvent i (k + 1) → t < trigTime i (k + 1) + d) →
      y_d t i = matMulVec (NormedSpace.exp ((t - (trigTime i k + d)) • A))
        (matMulVec (NormedSpace.exp (d • A)) (x (trigTime i k) i))
  /-- Local error `e_i(t) = y_i(t) - x_i(t)` satisfies `‖e_i(t)‖ ≤ β e^{-λ t}` for all `t ≥ 0`. -/
  error_le_threshold : ∀ (i : Fin N) (t : ℝ), 0 ≤ t → ‖y t i - x t i‖ ≤ β * Real.exp (-lam * t)
  /-- At every subsequent event `t_{k_i + 1}`, the pre-reset local error reaches the threshold
  `‖exp((t_{k_i+1} - t_{k_i}) A) x_i(t_{k_i}) - x_i(t_{k_i+1})‖ = β e^{-λ t_{k_i+1}}`. -/
  trigger_at_threshold : ∀ (i : Fin N) (k : ℕ), hasEvent i (k + 1) →
    ‖matMulVec (NormedSpace.exp ((trigTime i (k + 1) - trigTime i k) • A))
        (x (trigTime i k) i) - x (trigTime i (k + 1)) i‖ =
      β * Real.exp (-lam * trigTime i (k + 1))

namespace DelayedEventExecution

variable {N n m : ℕ} {G : Digraph (Fin N)}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {F : Matrix (Fin m) (Fin n) ℝ} {c β lam d : ℝ}
  (exec : DelayedEventExecution G A B F c β lam d)

/-- Local state error `e_i(t) = y_i(t) - x_i(t)` used to trigger events (equation (34)). -/
noncomputable def localError (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  exec.y t i - exec.x t i

/-- Definitional expansion of `localError`. -/
theorem localError_def (t : ℝ) (i : Fin N) : exec.localError t i = exec.y t i - exec.x t i := rfl

/-- Delayed state error `e_i^d(t) = y_i^d(t) - x_i(t)` (equation (35)). -/
noncomputable def delayedError (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin n) :=
  exec.y_d t i - exec.x t i

/-- Definitional expansion of `delayedError`. -/
theorem delayedError_def (t : ℝ) (i : Fin N) : exec.delayedError t i = exec.y_d t i - exec.x t i :=
  rfl

/-- Every active event instant satisfies `0 ≤ t_{k_i}`. -/
theorem trigTime_nonneg (i : Fin N) : ∀ (k : ℕ), exec.hasEvent i k → 0 ≤ exec.trigTime i k
  | 0, _ => by rw [exec.trigTime_zero i]
  | k + 1, hk1 => le_trans (trigTime_nonneg i k (exec.hasEvent_mono i k hk1))
      (exec.trigTime_strictMono i k hk1).le

private lemma matMulVec_exp_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matMulVec (NormedSpace.exp ((0 : ℝ) • A)) v = v := by
  ext a; simp [ofLp_matMulVec]

private lemma hasEvent_and_trigTime_le_of_le (i : Fin N) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (he : exec.hasEvent i k₂) : exec.hasEvent i k₁ ∧ exec.trigTime i k₁ ≤ exec.trigTime i k₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction r with
  | zero => exact ⟨he, le_rfl⟩
  | succ r ih =>
    have h1 := ih (exec.hasEvent_mono i (k₁ + r) he)
    exact ⟨h1.1, le_trans h1.2 (exec.trigTime_strictMono i (k₁ + r) he).le⟩

/-- Local model reset `y_i(t_{k_i}) = x_i(t_{k_i})` at every event instant (equations (31)–(32)). -/
@[simp]
theorem y_at_trigTime (i : Fin N) (k : ℕ) (hk : exec.hasEvent i k) :
    exec.y (exec.trigTime i k) i = exec.x (exec.trigTime i k) i := by
  rw [exec.y_eq_on_interval i k (exec.trigTime i k) hk le_rfl (exec.trigTime_strictMono i k),
    sub_self]
  exact matMulVec_exp_zero A _

/-- Local error reset `e_i(t_{k_i}) = 0` at every event instant. -/
@[simp]
theorem localError_at_trigTime (i : Fin N) (k : ℕ) (hk : exec.hasEvent i k) :
    exec.localError (exec.trigTime i k) i = 0 := by
  simp [localError_def, exec.y_at_trigTime i k hk]

/-- Single-exponential form of `y_d` on `[t_{k_i} + d, t_{k_i+1} + d)`:
`y_i^d(t) = exp((t - t_{k_i}) A) x_i(t_{k_i})` (combining equations (31) and (32)). -/
theorem y_d_eq_exp_sub_on_interval (i : Fin N) (k : ℕ) (t : ℝ)
    (hk : exec.hasEvent i k) (hlo : exec.trigTime i k + d ≤ t)
    (hhi : exec.hasEvent i (k + 1) → t < exec.trigTime i (k + 1) + d) :
    exec.y_d t i =
      matMulVec (NormedSpace.exp ((t - exec.trigTime i k) • A)) (exec.x (exec.trigTime i k) i) := by
  rw [exec.y_d_eq_on_interval i k t hk hlo hhi]
  have h1 := exp_sub_mulVec_comp A t (exec.trigTime i k + d) (exec.trigTime i k)
    (exec.x (exec.trigTime i k) i)
  rwa [show (exec.trigTime i k + d) - exec.trigTime i k = d by ring] at h1

/-- When `d = 0`, the delayed model `y_d` coincides with the local model `y` at all `t ≥ 0`. -/
theorem y_d_eq_y_of_delay_zero (hd : d = 0) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    exec.y_d t i = exec.y t i := by
  subst hd
  obtain ⟨k, hk, hlo, hhi⟩ := exec.exists_interval i t ht
  rw [exec.y_d_eq_exp_sub_on_interval i k t hk (by linarith) (fun hk1 ↦ by linarith [hhi hk1]),
    exec.y_eq_on_interval i k t hk hlo hhi]

/-- Right-continuity of `s ↦ exec.y_d s i` at every `t ≥ 0` when `0 ≤ d`. -/
theorem y_d_rightContinuousAt (hd : 0 ≤ d) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ exec.y_d s i) (Ici t) t := by
  have _ := hd
  by_cases htd : t < d
  · have hev : (fun s ↦ exec.y_d s i) =ᶠ[𝓝[≥] t]
        fun s ↦ matMulVec (NormedSpace.exp ((s - 0) • A)) (exec.x 0 i) := by
      filter_upwards [Ico_mem_nhdsGE_of_mem ⟨ht, htd⟩] with s hs
      simpa using exec.y_d_eq_before_delay i s hs.1 hs.2
    exact (continuous_exp_sub_mulVec A 0 (exec.x 0 i)).continuousWithinAt.congr_of_eventuallyEq hev
      (by simpa using exec.y_d_eq_before_delay i t ht htd)
  · push Not at htd
    obtain ⟨k, hk, hlo, hhi⟩ := exec.exists_interval i (t - d) (sub_nonneg.mpr htd)
    have hlo' : exec.trigTime i k + d ≤ t := by linarith
    have hhi' : exec.hasEvent i (k + 1) → t < exec.trigTime i (k + 1) + d :=
      fun hk1 ↦ by linarith [hhi hk1]
    have hev : (fun s ↦ exec.y_d s i) =ᶠ[𝓝[≥] t]
        fun s ↦ matMulVec (NormedSpace.exp ((s - exec.trigTime i k) • A))
          (exec.x (exec.trigTime i k) i) := by
      by_cases hk1 : exec.hasEvent i (k + 1)
      · filter_upwards [Ico_mem_nhdsGE_of_mem ⟨hlo', hhi' hk1⟩] with s hs
        exact exec.y_d_eq_exp_sub_on_interval i k s hk hs.1 fun _ ↦ hs.2
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact exec.y_d_eq_exp_sub_on_interval i k s hk (le_trans hlo' hs) fun h ↦ absurd h hk1
    exact (continuous_exp_sub_mulVec A (exec.trigTime i k)
      (exec.x (exec.trigTime i k) i)).continuousWithinAt.congr_of_eventuallyEq hev
      (exec.y_d_eq_exp_sub_on_interval i k t hk hlo' hhi')

/-- Right-continuity of `s ↦ exec.delayedError s i` at every `t ≥ 0` when `0 ≤ d`. -/
theorem delayedError_rightContinuousAt (hd : 0 ≤ d) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s ↦ exec.delayedError s i) (Ici t) t :=
  (exec.y_d_rightContinuousAt hd i ht).sub
    ((exec.x_continuousOn i t ht).mono (Ici_subset_Ici.mpr ht))

private lemma intervalIntegrable_y_d_aux (hd : 0 ≤ d) (i : Fin N) :
    ∀ (K : ℕ) (b : ℝ), 0 ≤ b →
      (exec.hasEvent i (K + 1) → b ≤ exec.trigTime i (K + 1) + d) →
      IntervalIntegrable (fun s ↦ exec.y_d s i) volume 0 b
  | 0, b, hb, hb1 => by
    let m := min b d
    have h1 := intervalIntegrable_of_eqOn_Ioo_continuous (le_min hb hd)
      (by simpa using continuous_exp_sub_mulVec A 0 (exec.x 0 i)) fun s hs ↦
      exec.y_d_eq_before_delay i s hs.1.le (lt_of_lt_of_le hs.2 (min_le_right b d))
    have h2 : IntervalIntegrable (fun s ↦ exec.y_d s i) volume m b := by
      refine intervalIntegrable_of_eqOn_Ioo_continuous (min_le_left b d)
        (continuous_exp_sub_mulVec A (exec.trigTime i 0) (exec.x (exec.trigTime i 0) i))
        fun s hs ↦ ?_
      have hmd : m = d := by
        by_contra hne
        have hbd : b < d := lt_of_not_ge fun hdb ↦ hne (min_eq_right hdb)
        have hmb_eq : m = b := min_eq_left hbd.le
        linarith [hs.1, hs.2]
      exact exec.y_d_eq_exp_sub_on_interval i 0 s (exec.hasEvent_zero i)
        (by rw [exec.trigTime_zero i, zero_add, ← hmd]; exact hs.1.le)
        (fun h1' ↦ lt_of_lt_of_le hs.2 (hb1 h1'))
    exact h1.trans h2
  | K + 1, b, hb, hb2 => by
    by_cases hK1 : exec.hasEvent i (K + 1)
    · let c := min b (exec.trigTime i (K + 1) + d)
      have hc0 : 0 ≤ c := le_min hb (add_nonneg (exec.trigTime_nonneg i (K + 1) hK1) hd)
      have h2 : IntervalIntegrable (fun s ↦ exec.y_d s i) volume c b := by
        refine intervalIntegrable_of_eqOn_Ioo_continuous (min_le_left b _)
          (continuous_exp_sub_mulVec A (exec.trigTime i (K + 1))
            (exec.x (exec.trigTime i (K + 1)) i)) fun s hs ↦ ?_
        have hct : c = exec.trigTime i (K + 1) + d := by
          by_contra hne
          have hbt : b < exec.trigTime i (K + 1) + d :=
            lt_of_not_ge fun hdb ↦ hne (min_eq_right hdb)
          have hcb_eq : c = b := min_eq_left hbt.le
          linarith [hs.1, hs.2]
        exact exec.y_d_eq_exp_sub_on_interval i (K + 1) s hK1
          (by linarith [hs.1, hct]) (fun h2' ↦ lt_of_lt_of_le hs.2 (hb2 h2'))
      exact (intervalIntegrable_y_d_aux hd i K c hc0 fun _ ↦ min_le_right b _).trans h2
    · exact intervalIntegrable_y_d_aux hd i K b hb fun h ↦ absurd h hK1

/-- Piecewise-exponential delayed model `s ↦ exec.y_d s i` is interval-integrable on `[0, t]`
for every `t ≥ 0` when `0 ≤ d`. -/
theorem intervalIntegrable_y_d (hd : 0 ≤ d) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ exec.y_d s i) volume 0 t := by
  obtain ⟨K, _, _, hhi⟩ := exec.exists_interval i t ht
  exact exec.intervalIntegrable_y_d_aux hd i K t ht fun hK1 ↦ by linarith [hhi hK1]

/-- Delayed consensus discrepancy `s ↦ consensusDiscrepancy G (exec.y_d s) i` is
interval-integrable on `[0, t]` for every `t ≥ 0` when `0 ≤ d`. -/
theorem intervalIntegrable_delayedDiscrepancy (hd : 0 ≤ d) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ consensusDiscrepancy G (exec.y_d s) i) volume 0 t := by
  rw [show (fun s ↦ consensusDiscrepancy G (exec.y_d s) i) =
      ∑ j ∈ neighborFinset G i, fun s ↦ exec.y_d s i - exec.y_d s j by
    ext s; simp [consensusDiscrepancy_def]]
  exact IntervalIntegrable.sum (neighborFinset G i) fun j _ ↦
    (exec.intervalIntegrable_y_d hd i ht).sub (exec.intervalIntegrable_y_d hd j ht)

private noncomputable def complexState (s : ℝ) : Fin N × Fin n → ℂ :=
  fun p ↦ ((exec.x s p.1).ofLp p.2 : ℂ)

private noncomputable def complexDelayedError (s : ℝ) : EuclideanSpace ℂ (Fin N × Fin n) :=
  toLp 2 fun p ↦ ((exec.delayedError s p.1).ofLp p.2 : ℂ)

private noncomputable def modalTailVec (D : LaplacianJordanDecomposition G) (s : ℝ) :
    EuclideanSpace ℂ (Fin (N - 1) × Fin n) :=
  toLp 2 (D.modalTail (exec.complexState s))

private lemma intervalIntegrable_delayedError_complex (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable exec.complexDelayedError volume 0 t := by
  refine intervalIntegrable_toLp_complex fun ⟨j, a⟩ ↦ ?_
  have hj : IntervalIntegrable (fun s ↦ exec.delayedError s j) volume 0 t :=
    (exec.intervalIntegrable_y_d hd j ht).sub
      ((exec.x_continuousOn j).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht)
  let projA : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj a
  have hcoord : IntervalIntegrable (fun s ↦ (exec.delayedError s j).ofLp a) volume 0 t :=
    ⟨projA.integrable_comp hj.1, projA.integrable_comp hj.2⟩
  exact ⟨Complex.ofRealCLM.integrable_comp hcoord.1, Complex.ofRealCLM.integrable_comp hcoord.2⟩

/-- Variation-of-constants propagation of `x_i` over any subinterval `[t₀, t]` with `0 ≤ t₀ ≤ t`. -/
theorem x_sub_exp_mulVec_eq_integral (hd : 0 ≤ d) (i : Fin N) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) :
    exec.x t i - matMulVec (NormedSpace.exp ((t - t₀) • A)) (exec.x t₀ i) =
      ∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) i)) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let clm := realMatCLM n
  let clmBF := (c • (B * F)).toEuclideanLin.toContinuousLinearMap
  let Φ (u s : ℝ) := clm (NormedSpace.exp ((u - s) • A))
  let g (s : ℝ) := matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) i)
  have hΦ_cont (u : ℝ) : Continuous (Φ u) :=
    clm.continuous.comp (NormedSpace.exp_continuous.comp (by fun_prop))
  have hg_int_t : IntervalIntegrable g volume 0 t := by
    have hint := exec.intervalIntegrable_delayedDiscrepancy hd i (le_trans ht₀ ht)
    exact ⟨clmBF.integrable_comp hint.1, clmBF.integrable_comp hint.2⟩
  have hΦg_int_t := intervalIntegrable_clm (hΦ_cont t) hg_int_t
  have hsub_0t₀ : uIcc 0 t₀ ⊆ uIcc 0 t := by
    rw [uIcc_of_le ht₀, uIcc_of_le (le_trans ht₀ ht)]; exact Icc_subset_Icc_right ht
  have hsub_t₀t : uIcc t₀ t ⊆ uIcc 0 t := by
    rw [uIcc_of_le ht, uIcc_of_le (le_trans ht₀ ht)]; exact Icc_subset_Icc_left ht₀
  let L := Φ t t₀
  have hL_xt₀ : L (exec.x t₀ i) =
      matMulVec (NormedSpace.exp (t • A)) (exec.x 0 i) + ∫ s in (0 : ℝ)..t₀, Φ t s (g s) := by
    rw [exec.x_integral_eq i t₀ ht₀, map_add]
    have hinit : L (matMulVec (NormedSpace.exp (t₀ • A)) (exec.x 0 i)) =
        matMulVec (NormedSpace.exp (t • A)) (exec.x 0 i) := by
      simpa [L, Φ, clm, realMatCLM, matMulVec_eq_toEuclideanLin] using
        exp_sub_mulVec_comp A t t₀ 0 (exec.x 0 i)
    rw [hinit]
    congr 1
    have hcomm := L.intervalIntegral_comp_comm
      (intervalIntegrable_clm (hΦ_cont t₀) (hg_int_t.mono_set hsub_0t₀))
    change L (∫ s in (0 : ℝ)..t₀, Φ t₀ s (g s)) = ∫ s in (0 : ℝ)..t₀, Φ t s (g s)
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simpa [L, Φ, clm, realMatCLM, matMulVec_eq_toEuclideanLin] using
      exp_sub_mulVec_comp A t t₀ s (g s)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hΦg_int_t.mono_set hsub_0t₀) (hΦg_int_t.mono_set hsub_t₀t)
  change exec.x t i - L (exec.x t₀ i) = ∫ s in t₀..t, Φ t s (g s)
  rw [exec.x_integral_eq i t (le_trans ht₀ ht), hL_xt₀]
  change (matMulVec (NormedSpace.exp (t • A)) (exec.x 0 i) + ∫ s in (0 : ℝ)..t, Φ t s (g s)) -
    (matMulVec (NormedSpace.exp (t • A)) (exec.x 0 i) + ∫ s in (0 : ℝ)..t₀, Φ t s (g s)) = _
  rw [← hsplit]; abel

/-- Norm bound along any smooth exponential reference trajectory
`e_ref(s) = exp((s - t_a) A) v - x_i(s)` on `[t₀, t]` (`0 ≤ t₀ ≤ t`):
`‖e_ref(t)‖ ≤ exp(‖A‖ (t - t₀)) ‖e_ref(t₀)‖ + ∫ s in t₀..t, exp(‖A‖ (t - s)) ‖c B F‖ ‖z_i^d(s)‖`. -/
theorem refError_norm_le_integral (hd : 0 ≤ d) (i : Fin N) (t_a : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    let e_ref (s : ℝ) := matMulVec (NormedSpace.exp ((s - t_a) • A)) v - exec.x s i
    ‖e_ref t‖ ≤ Real.exp (‖A‖ * (t - t₀)) * ‖e_ref t₀‖ +
      ∫ s in t₀..t, Real.exp (‖A‖ * (t - s)) *
        (‖c • (B * F)‖ * ‖consensusDiscrepancy G (exec.y_d s) i‖) := by
  intro e_ref
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let clm := realMatCLM n
  let clmBF := (c • (B * F)).toEuclideanLin.toContinuousLinearMap
  let Φ (s : ℝ) := clm (NormedSpace.exp ((t - s) • A))
  let g (s : ℝ) := matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) i)
  have hsub_t₀t : uIcc t₀ t ⊆ uIcc 0 t := by
    rw [uIcc_of_le ht, uIcc_of_le (le_trans ht₀ ht)]; exact Icc_subset_Icc_left ht₀
  have hdisc_int :=
    (exec.intervalIntegrable_delayedDiscrepancy hd i (le_trans ht₀ ht)).mono_set hsub_t₀t
  have hg_int : IntervalIntegrable g volume t₀ t :=
    ⟨clmBF.integrable_comp hdisc_int.1, clmBF.integrable_comp hdisc_int.2⟩
  have he_eq : e_ref t =
      matMulVec (NormedSpace.exp ((t - t₀) • A)) (e_ref t₀) - ∫ s in t₀..t, Φ s (g s) := by
    dsimp only [e_ref]; rw [matMulVec_sub, exp_sub_mulVec_comp A t t₀ t_a v]
    have hx := exec.x_sub_exp_mulVec_eq_integral hd i ht₀ ht
    change exec.x t i - matMulVec (NormedSpace.exp ((t - t₀) • A)) (exec.x t₀ i) =
      ∫ s in t₀..t, Φ s (g s) at hx; rw [← hx]; abel
  have hinit : ‖matMulVec (NormedSpace.exp ((t - t₀) • A)) (e_ref t₀)‖ ≤
      Real.exp (‖A‖ * (t - t₀)) * ‖e_ref t₀‖ := by
    rw [mul_comm ‖A‖]; exact (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_exp_smul_le_of_nonneg A (sub_nonneg.mpr ht)) (norm_nonneg _))
  have hint_le : ‖∫ s in t₀..t, Φ s (g s)‖ ≤
      ∫ s in t₀..t, Real.exp (‖A‖ * (t - s)) *
        (‖c • (B * F)‖ * ‖consensusDiscrepancy G (exec.y_d s) i‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans
      (intervalIntegral.integral_mono_on ht (intervalIntegrable_clm
        (clm.continuous.comp (NormedSpace.exp_continuous.comp (by fun_prop))) hg_int).norm
        ((hdisc_int.norm.const_mul _).continuousOn_mul (by fun_prop)) fun s hs ↦ ?_)
    rw [mul_comm ‖A‖]; exact (norm_matMulVec_le (NormedSpace.exp ((t - s) • A)) (g s)).trans
      (mul_le_mul (norm_exp_smul_le_of_nonneg A (sub_nonneg.mpr hs.2))
        (norm_matMulVec_le _ _) (norm_nonneg _) (Real.exp_pos _).le)
  rw [he_eq]; exact (norm_sub_le _ _).trans (add_le_add hinit hint_le)

private lemma modalTail_rhs_eq (D : LaplacianJordanDecomposition G) (s : ℝ) :
    (∑ p : Fin (N - 1) × Fin n,
      (∑ j : Fin N, D.S_L_inv_tail p.1 j *
        (((matMulVec A (exec.x s j) +
          matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) j)).ofLp p.2 : ℝ) : ℂ)) •
        EuclideanSpace.single p (1 : ℂ)) =
    matMulVec (hatAMatrix A (B * F) c D.tailMatrix) (exec.modalTailVec D s) +
      matMulVec (((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * F).map Complex.ofReal)
        (exec.complexDelayedError s) := by
  classical
  ext ⟨k, q⟩
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (k, q)]
  · simp only [EuclideanSpace.single]
    let K_C : Matrix (Fin n) (Fin n) ℂ := ((c : ℂ) • (B * F).map Complex.ofReal)
    have hrow := congrFun (D.modalTail_closedLoop (A.map Complex.ofReal) K_C
      (exec.complexState s) (exec.complexDelayedError s).ofLp) (k, q)
    have hlhs_eq :
        (∑ j : Fin N, D.S_L_inv_tail k j *
          (((matMulVec A (exec.x s j) +
            matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) j)).ofLp q : ℝ) : ℂ)) =
        D.modalTail (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A.map Complex.ofReal +
            complexLaplacian G ⊗ₖ K_C) *ᵥ exec.complexState s +
          (complexLaplacian G ⊗ₖ K_C) *ᵥ (exec.complexDelayedError s).ofLp) (k, q) := by
      rw [D.modalTail_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hdisc_b (b : Fin n) : ((consensusDiscrepancy G (exec.y_d s) j).ofLp b : ℂ) =
          ((complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
            (exec.complexState s + (exec.complexDelayedError s).ofLp)) (j, b) := by
        have hlhs : ((consensusDiscrepancy G (exec.y_d s) j).ofLp b : ℂ) =
            ∑ l ∈ neighborFinset G j,
              (((exec.y_d s j).ofLp b : ℂ) - ((exec.y_d s l).ofLp b : ℂ)) := by
          simp [consensusDiscrepancy_def, WithLp.ofLp_sum, Complex.ofReal_sum]
        have hrhs : ((complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
            (exec.complexState s + (exec.complexDelayedError s).ofLp)) (j, b) =
            (complexLaplacian G *ᵥ fun l ↦
              (exec.complexState s + (exec.complexDelayedError s).ofLp) (l, b)) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [← Finset.univ_product_univ, Finset.sum_product]
          exact Finset.sum_congr rfl fun l _ ↦ by simp
        rw [hlhs, hrhs, complexLaplacian_mulVec_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by
          simp [complexState, complexDelayedError, delayedError_def]
      have hstep1 : (((matMulVec A (exec.x s j) +
          matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) j)).ofLp q : ℝ) : ℂ) =
          (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A.map Complex.ofReal) *ᵥ exec.complexState s) (j, q) +
            ((complexLaplacian G ⊗ₖ K_C) *ᵥ
              (exec.complexState s + (exec.complexDelayedError s).ofLp)) (j, q) := by
        rw [WithLp.ofLp_add, Pi.add_apply, Complex.ofReal_add]
        congr 1
        · simp only [ofLp_matMulVec, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
            Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single j]
          · exact Finset.sum_congr rfl fun b _ ↦ by simp [complexState]
          · exact fun l _ hl ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hl.symm]
          · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
        · rw [show complexLaplacian G ⊗ₖ K_C =
              (1 ⊗ₖ K_C) * (complexLaplacian G ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) by
            rw [← Matrix.mul_kronecker_mul, one_mul, Matrix.mul_one], ← Matrix.mulVec_mulVec]
          simp only [ofLp_matMulVec, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
            Complex.ofReal_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hdisc_b b]
            dsimp only [K_C]
            simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
              Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.map_apply, ↓reduceIte, one_mul, Complex.ofReal_mul]
          · exact fun l _ hl ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hl.symm]
          · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
      rw [hstep1, Matrix.add_mulVec, Matrix.mulVec_add]
      simp only [Pi.add_apply, add_assoc]
    rw [hlhs_eq, hrow, show (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) ⊗ₖ A.map Complex.ofReal +
        D.tailMatrix ⊗ₖ K_C = hatAMatrix A (B * F) c D.tailMatrix by
      dsimp only [K_C]; rw [hatAMatrix_def, Matrix.kronecker_smul, Matrix.smul_kronecker],
      show D.deltaMatrix ⊗ₖ K_C = ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * F).map Complex.ofReal by
      dsimp only [K_C]; rw [Matrix.kronecker_smul, Matrix.smul_kronecker]]
    simp [modalTailVec]
  · exact fun p _ hp ↦ by simp [EuclideanSpace.single, hp.symm]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ _))

private lemma modalTail_x_hasDerivAt (hd : 0 ≤ d) {a b : ℝ} (ha : 0 ≤ a)
    (hy_cont : ∀ (j : Fin N) (s : ℝ), s ∈ Ioo a b → ContinuousAt (fun r ↦ exec.y_d r j) s)
    (j : Fin N) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun r ↦ exec.x r j)
      (matMulVec A (exec.x s j) +
        matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) j)) s := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  let clmR := realMatCLM n
  let clmBF := (c • (B * F)).toEuclideanLin.toContinuousLinearMap
  have hs0 : 0 < s := lt_of_le_of_lt ha hs.1
  let g (r : ℝ) := matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d r) j)
  let h_int (u : ℝ) := matMulVec (NormedSpace.exp ((-u) • A)) (g u)
  have h1_cont : Continuous fun u : ℝ ↦ clmR (NormedSpace.exp ((-u) • A)) :=
    clmR.continuous.comp (NormedSpace.exp_continuous.comp (by fun_prop))
  have hh_cont_on : ContinuousAt h_int s := by
    refine h1_cont.continuousAt.clm_apply (clmBF.continuous.continuousAt.comp ?_)
    rw [show (fun r' ↦ consensusDiscrepancy G (exec.y_d r') j) =
        fun r' ↦ ∑ l ∈ neighborFinset G j, (exec.y_d r' j - exec.y_d r' l) by
      funext r'; simp [consensusDiscrepancy_def]]
    exact continuousAt_finset_sum_aux (neighborFinset G j) fun l _ ↦
      (hy_cont j s hs).sub (hy_cont l s hs)
  have hh_int : IntervalIntegrable h_int volume 0 (s + 1) := by
    have hint := exec.intervalIntegrable_delayedDiscrepancy hd j (t := s + 1) (by linarith)
    exact intervalIntegrable_clm h1_cont
      ⟨clmBF.integrable_comp hint.1, clmBF.integrable_comp hint.2⟩
  have hsub_s1 : uIcc 0 s ⊆ uIcc 0 (s + 1) := by
    rw [uIcc_of_le hs0.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith)
  let w (r : ℝ) : EuclideanSpace ℝ (Fin n) := exec.x 0 j + ∫ u in (0 : ℝ)..r, h_int u
  have hmeas : StronglyMeasurableAtFilter h_int (𝓝 s) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      hh_int.1.aestronglyMeasurable (Ioc_mem_nhds hs0 (lt_add_one s))
  have hw_deriv : HasDerivAt w (h_int s) s := by
    simpa [w] using (intervalIntegral.integral_hasDerivAt_right (hh_int.mono_set hsub_s1)
      hmeas hh_cont_on).const_add (exec.x 0 j)
  have hexp_deriv : HasDerivAt (fun r : ℝ ↦ clmR (NormedSpace.exp (r • A)))
      (clmR (A * NormedSpace.exp (s • A))) s :=
    clmR.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' A s)
  have hev_x : (fun r ↦ exec.x r j) =ᶠ[𝓝 s] (fun r ↦ clmR (NormedSpace.exp (r • A)) (w r)) := by
    filter_upwards [Ioo_mem_nhds hs0 (lt_add_one s)] with r hr
    rw [exec.x_integral_eq j r hr.1.le]; dsimp only [w]; rw [map_add]; congr 1
    have hsub_r : uIcc 0 r ⊆ uIcc 0 (s + 1) := by
      rw [uIcc_of_le hr.1.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hr.2.le
    rw [← (clmR (NormedSpace.exp (r • A))).intervalIntegral_comp_comm (hh_int.mono_set hsub_r)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hcomp := exp_sub_mulVec_comp A r 0 u (g u)
    rw [sub_zero, zero_sub] at hcomp
    exact hcomp.symm
  refine ((hexp_deriv.clm_apply hw_deriv).congr_of_eventuallyEq hev_x).congr_deriv ?_
  change matMulVec (A * NormedSpace.exp (s • A)) (w s) +
      matMulVec (NormedSpace.exp (s • A)) (h_int s) =
    matMulVec A (exec.x s j) + matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) j)
  have hws : matMulVec (NormedSpace.exp (s • A)) (w s) = exec.x s j :=
    (Filter.EventuallyEq.eq_of_nhds hev_x).symm
  rw [← matMulVec_matMulVec A (NormedSpace.exp (s • A)) (w s), hws]
  have h1 := exp_sub_mulVec_comp A s 0 s (g s)
  rw [sub_zero, zero_sub, sub_self, matMulVec_exp_zero] at h1
  change matMulVec A (exec.x s j) +
      matMulVec (NormedSpace.exp (s • A)) (matMulVec (NormedSpace.exp ((-s) • A)) (g s)) =
    matMulVec A (exec.x s j) + g s
  rw [h1]

private lemma modalTail_smooth_step (D : LaplacianJordanDecomposition G) (hd : 0 ≤ d)
    (H : Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ)
    (B_hat : Matrix (Fin (N - 1) × Fin n) (Fin N × Fin n) ℂ)
    (hH_def : H = hatAMatrix A (B * F) c D.tailMatrix)
    (hB_def : B_hat = ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * F).map Complex.ofReal)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy_cont : ∀ (j : Fin N) (s : ℝ), s ∈ Ioo a b → ContinuousAt (fun r ↦ exec.y_d r j) s) :
    exec.modalTailVec D b -
        matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) =
      ∫ s in a..b, matMulVec (NormedSpace.exp (((b - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s)) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hone : matMulVec (1 : Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ)
        (exec.modalTailVec D a) = exec.modalTailVec D a := by
      ext p; simp
    simp [hone]
  let clmH := complexMatCLM (Fin (N - 1) × Fin n)
  let clmB : EuclideanSpace ℂ (Fin N × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (N - 1) × Fin n) :=
    B_hat.toEuclideanLin.toContinuousLinearMap
  have hxhat_decomp (s : ℝ) : exec.modalTailVec D s =
      ∑ p : Fin (N - 1) × Fin n,
        D.modalTail (exec.complexState s) p • EuclideanSpace.single p (1 : ℂ) := by
    ext q; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [modalTailVec, EuclideanSpace.single]
  have hxhat_cont : ContinuousOn (exec.modalTailVec D) (Ici 0) := by
    have heq : exec.modalTailVec D = fun s ↦ ∑ q : Fin (N - 1) × Fin n,
        D.modalTail (exec.complexState s) q •
          (EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)) := by
      ext s p; simp [modalTailVec, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine continuousOn_finset_sum_aux (Finset.univ : Finset (Fin (N - 1) × Fin n))
      (f := fun q s ↦ D.modalTail (exec.complexState s) q •
        (EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)))
      fun q _ ↦ ContinuousOn.smul
        (f := fun s ↦ D.modalTail (exec.complexState s) q)
        (g := fun _ : ℝ ↦
          (EuclideanSpace.single q (1 : ℂ) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)))
        ?_ continuousOn_const
    simp_rw [D.modalTail_apply]
    refine continuousOn_finset_sum_aux (Finset.univ : Finset (Fin N)) fun j _ ↦
      ContinuousOn.mul continuousOn_const ?_
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) q.2).toContinuousLinearMap)
    exact proj.continuous.comp_continuousOn (exec.x_continuousOn j)
  have hxhat_deriv : ∀ s ∈ Ioo a b, HasDerivAt (exec.modalTailVec D)
      (matMulVec H (exec.modalTailVec D s) + matMulVec B_hat (exec.complexDelayedError s)) s := by
    intro s hs
    have hsum_deriv : HasDerivAt
        (fun r ↦ ∑ p : Fin (N - 1) × Fin n,
          D.modalTail (exec.complexState r) p • EuclideanSpace.single p (1 : ℂ))
        (∑ p : Fin (N - 1) × Fin n,
          (∑ j : Fin N, D.S_L_inv_tail p.1 j *
            (((matMulVec A (exec.x s j) +
              matMulVec (c • (B * F)) (consensusDiscrepancy G (exec.y_d s) j)).ofLp p.2 : ℝ) :
              ℂ)) • EuclideanSpace.single p (1 : ℂ)) s := by
      refine HasDerivAt.fun_sum fun ⟨k, q⟩ _ ↦ HasDerivAt.smul_const ?_ _
      rw [show (fun r ↦ D.modalTail (exec.complexState r) (k, q)) =
          fun r ↦ ∑ j : Fin N, D.S_L_inv_tail k j * ((exec.x r j).ofLp q : ℂ) by
        ext r; exact D.modalTail_apply (exec.complexState r) k q]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      let projQ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj q
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (projQ.hasFDerivAt.comp_hasDerivAt s
          (exec.modalTail_x_hasDerivAt hd ha hy_cont j hs))).const_mul _
    rw [show (fun r ↦ ∑ p : Fin (N - 1) × Fin n,
        D.modalTail (exec.complexState r) p • EuclideanSpace.single p (1 : ℂ)) =
      exec.modalTailVec D from funext fun r ↦ (hxhat_decomp r).symm] at hsum_deriv
    rw [hH_def, hB_def]
    exact hsum_deriv.congr_deriv (exec.modalTail_rhs_eq D s)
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
  let ΦH (s : ℝ) := clmH (NormedSpace.exp (((b - s : ℝ) : ℂ) • H))
  have hΦH_deriv (s : ℝ) :
      HasDerivAt ΦH (clmH (-(NormedSpace.exp (((b - s : ℝ) : ℂ) • H) * H))) s :=
    hasDerivAt_complexMatCLM_exp_sub H b s
  let F_int (s : ℝ) := ΦH s (exec.modalTailVec D s)
  have hF_cont : ContinuousOn F_int (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hΦH_deriv s).continuousAt).continuousOn.clm_apply
      (hxhat_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
  have hF_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt F_int (ΦH s (matMulVec B_hat (exec.complexDelayedError s))) s := by
    intro s hs
    have hΦR : HasDerivAt (fun r ↦ restrictR (ΦH r))
        (restrictR (clmH (-(NormedSpace.exp (((b - s : ℝ) : ℂ) • H) * H)))) s :=
      restrictR.hasFDerivAt.comp_hasDerivAt s (hΦH_deriv s)
    refine (hΦR.clm_apply (hxhat_deriv s hs)).congr_deriv ?_
    have hcancel :
        (restrictR (clmH (-(NormedSpace.exp (((b - s : ℝ) : ℂ) • H) * H))))
            (exec.modalTailVec D s) +
          (restrictR (ΦH s)) (matMulVec H (exec.modalTailVec D s)) = 0 := by
      ext p
      simp only [Complex.ofReal_sub, map_neg, neg_apply, PiLp.add_apply, PiLp.neg_apply,
        PiLp.zero_apply]
      have h1 :
          ((restrictR (clmH (NormedSpace.exp (((b : ℂ) - (s : ℂ)) • H) * H)))
            (exec.modalTailVec D s)).ofLp p =
            ((NormedSpace.exp (((b : ℂ) - (s : ℂ)) • H) * H) *ᵥ
              (exec.modalTailVec D s).ofLp) p := rfl
      have h2 :
          ((restrictR (ΦH s)) (matMulVec H (exec.modalTailVec D s))).ofLp p =
            (NormedSpace.exp (((b - s : ℝ) : ℂ) • H) *ᵥ
              (H *ᵥ (exec.modalTailVec D s).ofLp)) p := rfl
      rw [h1, h2, ← Matrix.mulVec_mulVec, ← Complex.ofReal_sub]
      exact neg_add_cancel (G := ℂ) _
    have hlin :
        (restrictR (ΦH s))
            (matMulVec H (exec.modalTailVec D s) + matMulVec B_hat (exec.complexDelayedError s)) =
          (restrictR (ΦH s)) (matMulVec H (exec.modalTailVec D s)) +
            ΦH s (matMulVec B_hat (exec.complexDelayedError s)) :=
      map_add (restrictR (ΦH s)) _ _
    rw [hlin, ← add_assoc, hcancel, zero_add]
  have hsub_ab : uIcc a b ⊆ uIcc 0 b := by
    rw [uIcc_of_le hab, uIcc_of_le (le_trans ha hab)]; exact Icc_subset_Icc_left ha
  have hg_int_ab :
      IntervalIntegrable (fun s ↦ matMulVec B_hat (exec.complexDelayedError s)) volume a b := by
    have hsub :=
      (exec.intervalIntegrable_delayedError_complex hd (le_trans ha hab)).mono_set hsub_ab
    exact ⟨clmB.integrable_comp hsub.1, clmB.integrable_comp hsub.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hF_deriv
    (intervalIntegrable_clm
      (continuous_iff_continuousAt.mpr fun s ↦ (hΦH_deriv s).continuousAt) hg_int_ab)
    ((hF_cont.continuousWithinAt (left_mem_Icc.mpr hab)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hlt)))
    ((hF_cont.continuousWithinAt (right_mem_Icc.mpr hab)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hlt)))
  have hFb : F_int b = exec.modalTailVec D b := by ext p; simp [F_int, ΦH, clmH, complexMatCLM]
  have hFa : F_int a =
      matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) := rfl
  rw [← hFb, ← hFa, ← hftc]
  rfl

private lemma modalTail_paste (D : LaplacianJordanDecomposition G) (hd : 0 ≤ d)
    (H : Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ)
    (B_hat : Matrix (Fin (N - 1) × Fin n) (Fin N × Fin n) ℂ)
    {a r b t : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) (hbt : b ≤ t)
    (h1 : exec.modalTailVec D r -
        matMulVec (NormedSpace.exp (((r - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) =
      ∫ s in a..r, matMulVec (NormedSpace.exp (((r - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s)))
    (h2 : exec.modalTailVec D b -
        matMulVec (NormedSpace.exp (((b - r : ℝ) : ℂ) • H)) (exec.modalTailVec D r) =
      ∫ s in r..b, matMulVec (NormedSpace.exp (((b - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s))) :
    exec.modalTailVec D b -
        matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) =
      ∫ s in a..b, matMulVec (NormedSpace.exp (((b - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ) :=
    .restrictScalars ℚ ℂ _
  let clmH := complexMatCLM (Fin (N - 1) × Fin n)
  let clmB : EuclideanSpace ℂ (Fin N × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (N - 1) × Fin n) :=
    B_hat.toEuclideanLin.toContinuousLinearMap
  have hat : a ≤ t := le_trans har (le_trans hrb hbt)
  have hed_int := exec.intervalIntegrable_delayedError_complex hd (le_trans ha hat)
  have hΦ_cont (u : ℝ) : Continuous fun s : ℝ ↦ clmH (NormedSpace.exp (((u - s : ℝ) : ℂ) • H)) :=
    clmH.continuous.comp (NormedSpace.exp_continuous.comp (by fun_prop))
  have hΦB_int (u p q : ℝ) (hpq : 0 ≤ p ∧ p ≤ q ∧ q ≤ t) : IntervalIntegrable
      (fun s ↦ matMulVec (NormedSpace.exp (((u - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s))) volume p q := by
    have hsub : uIcc p q ⊆ uIcc 0 t := by
      rw [uIcc_of_le hpq.2.1, uIcc_of_le (le_trans ha hat)]; exact Icc_subset_Icc hpq.1 hpq.2.2
    have hsub_ed := hed_int.mono_set hsub
    exact intervalIntegrable_clm (hΦ_cont u)
      ⟨clmB.integrable_comp hsub_ed.1, clmB.integrable_comp hsub_ed.2⟩
  let L := clmH (NormedSpace.exp (((b - r : ℝ) : ℂ) • H))
  have hL1 := congrArg L h1; rw [map_sub] at hL1
  have hL_exp (u : ℝ) (v : EuclideanSpace ℂ (Fin (N - 1) × Fin n)) :
      L (matMulVec (NormedSpace.exp (((r - u : ℝ) : ℂ) • H)) v) =
        matMulVec (NormedSpace.exp (((b - u : ℝ) : ℂ) • H)) v := by
    change matMulVec (NormedSpace.exp (((b - r : ℝ) : ℂ) • H))
      (matMulVec (NormedSpace.exp (((r - u : ℝ) : ℂ) • H)) v) = _
    rw [matMulVec_matMulVec,
      ← NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _), ← add_smul]
    congr 2; push_cast; ring
  rw [hL_exp a (exec.modalTailVec D a),
    ← L.intervalIntegral_comp_comm (hΦB_int r a r ⟨ha, har, le_trans hrb hbt⟩),
    intervalIntegral.integral_congr fun s _ ↦ hL_exp s _,
    show L (exec.modalTailVec D r) =
      matMulVec (NormedSpace.exp (((b - r : ℝ) : ℂ) • H)) (exec.modalTailVec D r) from rfl] at hL1
  have hsum : exec.modalTailVec D b -
      matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) =
      (exec.modalTailVec D b -
        matMulVec (NormedSpace.exp (((b - r : ℝ) : ℂ) • H)) (exec.modalTailVec D r)) +
      (matMulVec (NormedSpace.exp (((b - r : ℝ) : ℂ) • H)) (exec.modalTailVec D r) -
        matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a)) := by abel
  rw [hsum, h2, hL1, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hΦB_int b a r ⟨ha, har, le_trans hrb hbt⟩) (hΦB_int b r b ⟨le_trans ha har, hrb, hbt⟩)]

/-- Modal disagreement trajectory `modalTail` satisfies the exact Duhamel integral equation
driven by `stackEuclidean (exec.delayedError s)` on `[0, t]` (equations (39)–(41)). -/
theorem modalTail_eq_integral (D : LaplacianJordanDecomposition G) (hd : 0 ≤ d) {t : ℝ}
    (ht : 0 ≤ t) :
    let H := hatAMatrix A (B * F) c D.tailMatrix
    let B_hat : Matrix (Fin (N - 1) × Fin n) (Fin N × Fin n) ℂ :=
      ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * F).map Complex.ofReal
    let xC (s : ℝ) : Fin N × Fin n → ℂ := fun p ↦ ((exec.x s p.1).ofLp p.2 : ℂ)
    let edC (s : ℝ) : EuclideanSpace ℂ (Fin N × Fin n) :=
      toLp 2 fun p ↦ ((exec.delayedError s p.1).ofLp p.2 : ℂ)
    (toLp 2 (D.modalTail (xC t)) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)) =
      matMulVec (NormedSpace.exp ((t : ℂ) • H))
          (toLp 2 (D.modalTail (xC 0)) : EuclideanSpace ℂ (Fin (N - 1) × Fin n)) +
        ∫ s in (0 : ℝ)..t,
          matMulVec (NormedSpace.exp (((t - s : ℝ) : ℂ) • H)) (matMulVec B_hat (edC s)) := by
  classical
  intro H B_hat _ _
  choose K _ _ hK_hi using fun j : Fin N ↦ exec.exists_interval j t ht
  let P : Finset ℝ := insert d (Finset.univ.biUnion fun j : Fin N ↦
    (Finset.range (K j + 1)).image fun k ↦ exec.trigTime j k + d)
  have hcont_outside_P : ∀ (j : Fin N) (s : ℝ), 0 < s → s < t → s ∉ P →
      ContinuousAt (fun r ↦ exec.y_d r j) s := by
    intro j s hs0 hst hsP
    rcases lt_or_gt_of_ne (fun (h : s = d) ↦ hsP (h ▸ Finset.mem_insert_self d _)) with
      hlt_d | hgt_d
    · refine (continuous_exp_sub_mulVec A 0 (exec.x 0 j)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hs0 hlt_d] with r hr
      simpa using (exec.y_d_eq_before_delay j r hr.1.le hr.2).symm
    · obtain ⟨k, hk, hlo, hhi⟩ := exec.exists_interval j (s - d) (sub_nonneg.mpr hgt_d.le)
      have hk_le : k ≤ K j := by
        by_contra hgt_K; push Not at hgt_K
        obtain ⟨hK1, _⟩ := exec.hasEvent_and_trigTime_le_of_le j hgt_K hk
        have hK_lt := hK_hi j hK1
        linarith
      have hmemP : exec.trigTime j k + d ∈ P := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), rfl⟩⟩)
      have hlo_strict : exec.trigTime j k + d < s :=
        lt_of_le_of_ne (by linarith) fun h ↦ hsP (h ▸ hmemP)
      refine (continuous_exp_sub_mulVec A (exec.trigTime j k)
        (exec.x (exec.trigTime j k) j)).continuousAt.congr ?_
      by_cases hk1 : exec.hasEvent j (k + 1)
      · have hhi' := hhi hk1
        have hhi_d : s < exec.trigTime j (k + 1) + d := by linarith
        filter_upwards [Ioo_mem_nhds hlo_strict hhi_d] with r hr
        exact (exec.y_d_eq_exp_sub_on_interval j k r hk hr.1.le fun _ ↦ hr.2).symm
      · filter_upwards [Ioi_mem_nhds hlo_strict] with r hr
        exact (exec.y_d_eq_exp_sub_on_interval j k r hk hr.le fun h ↦ absurd h hk1).symm
  have hstep_empty : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ t →
      P.filter (fun r ↦ a < r ∧ r < b) = ∅ →
      exec.modalTailVec D b -
        matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) =
      ∫ s in a..b, matMulVec (NormedSpace.exp (((b - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s)) := by
    intro a b ha hab hbt hempty
    refine exec.modalTail_smooth_step D hd H B_hat rfl rfl ha hab fun j s hs ↦
      hcont_outside_P j s (lt_of_le_of_lt ha hs.1) (lt_of_lt_of_le hs.2 hbt) fun hsP ↦ ?_
    have hmem : s ∈ P.filter (fun r ↦ a < r ∧ r < b) := Finset.mem_filter.mpr ⟨hsP, hs.1, hs.2⟩
    rw [hempty] at hmem; exact Finset.notMem_empty s hmem
  have hind : ∀ (m : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ t →
      (P.filter (fun r ↦ a < r ∧ r < b)).card ≤ m →
      exec.modalTailVec D b -
        matMulVec (NormedSpace.exp (((b - a : ℝ) : ℂ) • H)) (exec.modalTailVec D a) =
      ∫ s in a..b, matMulVec (NormedSpace.exp (((b - s : ℝ) : ℂ) • H))
        (matMulVec B_hat (exec.complexDelayedError s)) := by
    intro m; induction m with
    | zero => exact fun a b ha hab hbt hcard ↦
        hstep_empty a b ha hab hbt (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
    | succ m ih =>
      intro a b ha hab hbt hcard
      by_cases hQ : (P.filter (fun r ↦ a < r ∧ r < b)).Nonempty
      · let r := (P.filter (fun r ↦ a < r ∧ r < b)).min' hQ
        obtain ⟨hrP, har, hrb⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hQ)
        have hleft := exec.modalTail_smooth_step D hd H B_hat rfl rfl ha har.le fun j s hs ↦
          hcont_outside_P j s (lt_of_le_of_lt ha hs.1)
            (lt_of_lt_of_le hs.2 (le_trans hrb.le hbt)) fun hsP ↦
              not_le_of_gt hs.2 (Finset.min'_le _ s
                (Finset.mem_filter.mpr ⟨hsP, hs.1, lt_trans hs.2 hrb⟩))
        have hQ'_lt :
            (P.filter (fun z ↦ r < z ∧ z < b)).card < (P.filter (fun z ↦ a < z ∧ z < b)).card :=
          Finset.card_lt_card ⟨fun z hz ↦ by
            obtain ⟨hzP, hrz, hzb⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzP, lt_trans har hrz, hzb⟩,
            fun hsub ↦ lt_irrefl r (Finset.mem_filter.mp (hsub (Finset.min'_mem _ hQ))).2.1⟩
        exact exec.modalTail_paste D hd H B_hat ha har.le hrb.le hbt hleft
          (ih r b (le_trans ha har.le) hrb.le hbt (by omega))
      · exact hstep_empty a b ha hab hbt (Finset.not_nonempty_iff_eq_empty.mp hQ)
  have heq := eq_add_of_sub_eq (hind _ 0 t le_rfl ht le_rfl le_rfl)
  rwa [add_comm, sub_zero] at heq

end DelayedEventExecution

end DelayedExecution

end Papers.arxiv_1502_03500
