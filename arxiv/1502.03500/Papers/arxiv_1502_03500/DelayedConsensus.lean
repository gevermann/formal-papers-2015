module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_03500.DelayedExecution

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Decentralized Event-Triggered Consensus with Communication Delays (Section IV)

Formalizes the constant-delay design parameters, delayed-model error exponential envelope,
admissible delay bound $\epsilon_{\min} > 0$, asymptotic consensus, and positive inter-event
dwell time (`arXiv:1502.03500v1`, Section IV, equations (37)–(55), Theorem 2 `th:consensusDel`,
lines 415–614):

- `DelayedConsensusParams`: parameters $H_1, H_2$, event-time parameter $H_3(t_{k_i})$ (eq. (54)),
  upper bound $H_{3,\max}$, admissible delay bound $\epsilon(t_{k_i})$ (eq. (53)) with uniform
  lower bound $\epsilon_{\min} > 0$, and dwell-time bound $\tau_{\mathrm{del}}(t_{k_i})$ (eq. (37)).
- `delayed_error_exp_bound`, `inter_event_time_ge_tau_del_at`,
  `theorem_2_consensus_delay_explicit`, and `theorem_2_consensus_delay` (`th:consensusDel`): for
  every constant delay $d \in [0, \epsilon_{\min})$, every agent satisfies
  $\|e_i^d(t)\| \le \gamma e^{-\lambda t}$ for $t \ge 0$, $\lim_{t \to \infty} \|x_i(t) - x_j(t)\|
  = 0$, and $0 < \tau_{\min} \le \tau_{\mathrm{del}}(t_{k_i}) \le t_{k_i+1} - t_{k_i}$ with
  non-Zeno divergence $\lim_{k \to \infty} t_{k_i} = \infty$.

## Main declarations

- `Papers.arxiv_1502_03500.DelayedConsensusParams`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.H₁`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.H₂`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.H₃_at`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.H₃_upper`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.ε_at`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.ε_min`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.τ_del_at`,
  `Papers.arxiv_1502_03500.DelayedConsensusParams.τ_del_min`
- `Papers.arxiv_1502_03500.delayed_error_exp_bound`,
  `Papers.arxiv_1502_03500.inter_event_time_ge_tau_del_at`,
  `Papers.arxiv_1502_03500.theorem_2_consensus_delay_explicit`,
  `Papers.arxiv_1502_03500.theorem_2_consensus_delay`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section IV, equations (37)–(55) and
  Theorem 2 (`th:consensusDel`), lines 415–614.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

private lemma compl_pair_mem_ae' (a b : ℝ) : ({a, b} : Set ℝ)ᶜ ∈ ae volume := by
  rw [mem_ae_iff, compl_compl]
  exact (Set.toFinite ({a, b} : Set ℝ)).measure_zero volume

private lemma matMulVec_exp_zero' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matMulVec (NormedSpace.exp ((0 : ℝ) • A)) v = v := by
  ext a; simp [ofLp_matMulVec]

private lemma intervalIntegrable_toLp_complex' {ι : Type*} [Fintype ι] {f : ℝ → ι → ℂ} {a b : ℝ}
    (hf : ∀ p : ι, IntervalIntegrable (fun s ↦ f s p) volume a b) :
    IntervalIntegrable (fun s ↦ (toLp 2 (f s) : EuclideanSpace ℂ ι)) volume a b := by
  classical
  rw [show (fun s ↦ (toLp 2 (f s) : EuclideanSpace ℂ ι)) =
      ∑ p : ι, fun s ↦ f s p • EuclideanSpace.single p (1 : ℂ) by
    ext s q
    rw [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp [EuclideanSpace.single]]
  exact IntervalIntegrable.sum Finset.univ fun p _ ↦ (hf p).smul_continuousOn continuousOn_const

private lemma integral_le_of_lt_upper {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hfg : ∀ s ∈ Ioo a b, f s ≤ g s) :
    (∫ s in a..b, f s) ≤ ∫ s in a..b, g s := by
  classical
  let f' (s : ℝ) : ℝ := if s ∈ Ioo a b then f s else 0
  have hae : ∀ᵐ s ∂volume.restrict (uIoc a b), f s = f' s := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_pair_mem_ae' a b] with s hs hmem
    rw [uIoc_of_le hab] at hmem
    have hs_ioo : s ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ hs (by simp [h]))⟩
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hs_ioo h).symm
  rw [intervalIntegral.integral_congr_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp hae)]
  refine intervalIntegral.integral_mono_on hab (hf.congr_ae hae) hg fun s hs ↦ ?_
  dsimp only [f']
  split_ifs with hs_ioo
  exacts [hfg s hs_ioo, hg_nn s hs]

/-! ### 1. Delayed Consensus Design Parameters and Bounds (Equations (37), (53)–(54)) -/

section DelayedParams

/-- Design and stability parameters for constant-delay decentralized event-triggered consensus
(`arXiv:1502.03500v1`, Section IV, equations (37)–(54)). -/
structure DelayedConsensusParams {N n m : ℕ} (G : Digraph (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (c β γ lam : ℝ) (D : LaplacianJordanDecomposition G)
    (β_hat lam_hat : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) where
  /-- Riccati LMI decay margin `α > 0`. -/
  hα : 0 < α
  /-- Symmetric positive definite solution `P` of the Riccati LMI. -/
  hP : IsRiccatiLMISolution A B α P
  /-- Coupling gain condition `c ≥ 1 / Re(λ₂)` (equation (8)). -/
  hc : 1 / spectralMargin G ≤ c
  /-- Local triggering amplitude `β > 0`. -/
  hβ : 0 < β
  /-- Delayed error envelope amplitude `γ > β` (line 434). -/
  hγ : β < γ
  /-- Threshold exponential decay rate `λ > 0`. -/
  hlam : 0 < lam
  /-- Strict rate hierarchy `λ < \hat{λ}` (Theorem 2). -/
  hlam_lt : lam < lam_hat
  /-- Exponential decay bound `‖exp(t \hat{A})‖ ≤ \hat{β} exp(-\hat{λ} t)` (line 450). -/
  hdecay : IsHatAExpDecayBound (hatAMatrix A (B * feedbackGain B P) c D.tailMatrix) β_hat lam_hat

namespace DelayedConsensusParams

section

variable {N n m : ℕ} {G : Digraph (Fin N)}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {c β γ lam : ℝ} {D : LaplacianJordanDecomposition G}
  {β_hat lam_hat : ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
  (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)

include params

/-- Modal coupling matrix `\hat{B} = c \Delta \otimes (B F)_{\mathbb{C}}` (equation (40)). -/
noncomputable def B_hat : Matrix (Fin (N - 1) × Fin n) (Fin N × Fin n) ℂ :=
  have _ := params.hP
  ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * feedbackGain B P).map Complex.ofReal

/-- Initial disagreement modal norm `\hat{x}_0 = ‖\hat{x}_{2:N}(0)‖` (line 198). -/
noncomputable def x_hat_0 : ℝ :=
  have _ := params.hP
  ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((x₀ p.1).ofLp p.2 : ℂ)) :
      EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖

/-- Positivity `0 < γ` of the delayed error amplitude. -/
theorem hγ_pos : 0 < γ := lt_trans params.hβ params.hγ

/-- Positivity `0 < \hat{β}` of the modal decay prefactor. -/
theorem hβ_hat : 0 < β_hat := params.hdecay.1

/-- Positivity `0 < \hat{λ}` of the modal decay rate. -/
theorem hlam_hat : 0 < lam_hat := params.hdecay.2.1

/-- Nonnegativity `0 ≤ c` of the coupling gain. -/
theorem hc_nonneg : 0 ≤ c := le_trans (one_div_nonneg.mpr (spectralMargin_nonneg G)) params.hc

/-- Coefficient `H₁ = \hat{Θ} (\hat{β} \hat{x}_0 - √N γ \hat{β} ‖\hat{B}‖ / (\hat{λ} - λ))`
(line 533). -/
noncomputable def H₁ : ℝ :=
  ‖D.thetaMatrix‖ *
    (β_hat * params.x_hat_0 - Real.sqrt N * γ * β_hat * ‖params.B_hat‖ / (lam_hat - lam))

/-- Definitional expansion of `H₁`. -/
theorem H₁_def : params.H₁ = ‖D.thetaMatrix‖ *
    (β_hat * params.x_hat_0 - Real.sqrt N * γ * β_hat * ‖params.B_hat‖ / (lam_hat - lam)) := rfl

/-- Coefficient `H₂ = \hat{Θ} (√N γ \hat{β} ‖\hat{B}‖ / (\hat{λ} - λ)) + ‖\mathcal{L}‖ √N γ`
(line 534). -/
noncomputable def H₂ : ℝ :=
  ‖D.thetaMatrix‖ * (Real.sqrt N * γ * β_hat * ‖params.B_hat‖ / (lam_hat - lam)) +
    ‖laplacianMatrix G‖ * Real.sqrt N * γ

/-- Definitional expansion of `H₂`. -/
theorem H₂_def : params.H₂ = ‖D.thetaMatrix‖ *
    (Real.sqrt N * γ * β_hat * ‖params.B_hat‖ / (lam_hat - lam)) +
    ‖laplacianMatrix G‖ * Real.sqrt N * γ := rfl

/-- Nonnegativity `0 ≤ H₂`. -/
theorem H₂_nonneg : 0 ≤ params.H₂ := by
  have hden : 0 < lam_hat - lam := sub_pos.mpr params.hlam_lt
  have := params.hγ_pos; have := params.hβ_hat; rw [H₂_def]; positivity

/-- Nonnegativity `0 ≤ H₁ + H₂`. -/
theorem H₁_add_H₂_nonneg : 0 ≤ params.H₁ + params.H₂ := by
  have := params.hβ_hat
  have := params.hγ_pos
  have hx0 : 0 ≤ params.x_hat_0 := norm_nonneg _
  rw [show params.H₁ + params.H₂ =
    ‖D.thetaMatrix‖ * (β_hat * params.x_hat_0) + ‖laplacianMatrix G‖ * Real.sqrt N * γ by
    rw [H₁_def, H₂_def]; ring]
  positivity

/-- Event-time-dependent parameter `H₃(t_k)` (equation (54)):
`‖c • (B * F)‖ * (H₁ * exp((λ - \hat{λ}) t_k) / (‖A‖ + \hat{λ}) + H₂ / (‖A‖ + λ))`. -/
noncomputable def H₃_at (t_k : ℝ) : ℝ :=
  ‖c • (B * feedbackGain B P)‖ *
    (params.H₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat) + params.H₂ / (‖A‖ + lam))

/-- Definitional expansion of `H₃_at`. -/
theorem H₃_at_def (t_k : ℝ) : params.H₃_at t_k = ‖c • (B * feedbackGain B P)‖ *
    (params.H₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat) +
      params.H₂ / (‖A‖ + lam)) := rfl

/-- Uniform upper bound `H_{3,\max} = ‖c • (B * F)‖ * (max H₁ 0 / (‖A‖ + \hat{λ}) + H₂ / (‖A‖ + λ))`
valid across all triggering times `t_k ≥ 0` regardless of the sign of `H₁`. -/
noncomputable def H₃_upper : ℝ :=
  ‖c • (B * feedbackGain B P)‖ * (max params.H₁ 0 / (‖A‖ + lam_hat) + params.H₂ / (‖A‖ + lam))

/-- Definitional expansion of `H₃_upper`. -/
theorem H₃_upper_def : params.H₃_upper = ‖c • (B * feedbackGain B P)‖ *
    (max params.H₁ 0 / (‖A‖ + lam_hat) + params.H₂ / (‖A‖ + lam)) := rfl

/-- Nonnegativity `0 ≤ H₃_upper`. -/
theorem H₃_upper_nonneg : 0 ≤ params.H₃_upper := by
  have := params.hlam_hat; have := params.hlam; have := params.H₂_nonneg
  rw [H₃_upper_def]; positivity

/-- Nonnegativity `0 ≤ H₃_at t_k` for every `t_k ≥ 0`. -/
theorem H₃_at_nonneg {t_k : ℝ} (ht : 0 ≤ t_k) : 0 ≤ params.H₃_at t_k := by
  rw [H₃_at_def]; refine mul_nonneg (norm_nonneg _) ?_
  have hden1 : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam_hat
  have hden2 : 0 < ‖A‖ + lam := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam
  rcases le_total 0 params.H₁ with hH1 | hH1
  · have := params.H₂_nonneg; positivity
  · have hexp_le : Real.exp ((lam - lam_hat) * t_k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [params.hlam_lt])
    have hdiv1 : params.H₁ / (‖A‖ + lam_hat) ≤
        params.H₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos ((lam - lam_hat) * t_k)]) hden1.le
    have hdiv2 : params.H₁ / (‖A‖ + lam) ≤ params.H₁ / (‖A‖ + lam_hat) := by
      rw [div_le_div_iff₀ hden2 hden1]; nlinarith [params.hlam_lt]
    have hsum : (params.H₁ + params.H₂) / (‖A‖ + lam) ≤
        params.H₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat) +
          params.H₂ / (‖A‖ + lam) := by rw [add_div]; linarith
    exact le_trans (div_nonneg params.H₁_add_H₂_nonneg hden2.le) hsum

/-- Uniform upper bound `H₃_at t_k ≤ H₃_upper` for every `t_k ≥ 0`. -/
theorem H₃_at_le_H₃_upper {t_k : ℝ} (ht : 0 ≤ t_k) : params.H₃_at t_k ≤ params.H₃_upper := by
  rw [H₃_at_def, H₃_upper_def]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hden1 : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam_hat
  have hexp_le : Real.exp ((lam - lam_hat) * t_k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [params.hlam_lt])
  have hterm1 : params.H₁ * Real.exp ((lam - lam_hat) * t_k) ≤ max params.H₁ 0 := by
    rcases le_total 0 params.H₁ with hH1 | hH1
    · exact le_trans (mul_le_mul_of_nonneg_left hexp_le hH1)
        (by rw [mul_one]; exact le_max_left _ _)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hH1 (Real.exp_pos _).le) (le_max_right _ _)
  linarith [div_le_div_of_nonneg_right hterm1 hden1.le]

/-- Event-time-dependent maximum admissible delay `ε(t_k)` (equation (53)). -/
noncomputable def ε_at (t_k : ℝ) : ℝ := epsilonDelayBound ‖A‖ lam_hat β γ (params.H₃_at t_k)

/-- Uniform positive lower bound `ε_min` on the admissible delay across all `t_k ≥ 0`. -/
noncomputable def ε_min : ℝ := epsilonDelayBound ‖A‖ lam_hat β γ params.H₃_upper

/-- Strict positivity `0 < ε_min`. -/
theorem ε_min_pos : 0 < params.ε_min :=
  epsilonDelayBound_pos (norm_nonneg A) params.hlam_hat params.hβ params.hγ params.H₃_upper_nonneg

/-- Uniform lower bound `ε_min ≤ ε_at t_k` for every `t_k ≥ 0`. -/
theorem ε_min_le_ε_at {t_k : ℝ} (ht : 0 ≤ t_k) : params.ε_min ≤ params.ε_at t_k := by
  rw [ε_min, ε_at, epsilonDelayBound_def, epsilonDelayBound_def]
  have hden : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam_hat
  have hH1 := params.H₃_at_nonneg ht; have hH2 := params.H₃_at_le_H₃_upper ht
  refine div_le_div_of_nonneg_right (Real.log_le_log
    (div_pos (by linarith [params.hγ_pos]) (by linarith [params.hβ])) ?_) hden.le
  rw [div_le_div_iff₀ (by linarith [params.hβ]) (by linarith [params.hβ])]; nlinarith [params.hγ]

/-- Event-time-dependent delayed inter-event lower bound `τ_del(t_k)` (equation (37)). -/
noncomputable def τ_del_at (t_k : ℝ) : ℝ := tauLowerBound ‖A‖ lam_hat β (params.H₃_at t_k)

/-- Uniform delayed inter-event lower bound `τ_del_min`. -/
noncomputable def τ_del_min : ℝ := tauLowerBound ‖A‖ lam_hat β params.H₃_upper

/-- Strict positivity `0 < τ_del_min` whenever `0 < H₃_upper`. -/
theorem τ_del_min_pos (hH : 0 < params.H₃_upper) : 0 < params.τ_del_min :=
  tauLowerBound_pos (norm_nonneg A) params.hlam_hat params.hβ hH

/-- Uniform lower bound `τ_del_min ≤ τ_del_at t_k` whenever `0 ≤ t_k` and `0 < H₃_at t_k`. -/
theorem τ_del_min_le_τ_del_at {t_k : ℝ} (ht : 0 ≤ t_k) (hH : 0 < params.H₃_at t_k) :
    params.τ_del_min ≤ params.τ_del_at t_k := by
  rw [τ_del_min, τ_del_at, tauLowerBound_def, tauLowerBound_def]
  have hden : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam_hat
  have hHu : 0 < params.H₃_upper := lt_of_lt_of_le hH (params.H₃_at_le_H₃_upper ht)
  refine div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith [div_pos params.hβ hHu]) ?_) hden.le
  linarith [div_le_div_of_nonneg_left params.hβ.le hH (params.H₃_at_le_H₃_upper ht)]

/-- Closed-form exponential integral bound on `[t_a, t_a + δ]` (`0 ≤ δ`) (eqs. (47), (55)). -/
theorem integral_H_eq (t_a δ : ℝ) :
    (∫ s in t_a..(t_a + δ), Real.exp (‖A‖ * (t_a + δ - s)) *
      (‖c • (B * feedbackGain B P)‖ *
        (params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s)))) =
      ‖c • (B * feedbackGain B P)‖ *
        ((params.H₁ / (‖A‖ + lam_hat)) *
            (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam_hat * t_a) +
          (params.H₂ / (‖A‖ + lam)) *
            (Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) * Real.exp (-lam * t_a)) := by
  have hden1 : ‖A‖ + lam_hat ≠ 0 := by linarith [norm_nonneg A, params.hlam_hat]
  have hden2 : ‖A‖ + lam ≠ 0 := by linarith [norm_nonneg A, params.hlam]
  rw [show (fun s : ℝ ↦ Real.exp (‖A‖ * (t_a + δ - s)) *
      (‖c • (B * feedbackGain B P)‖ *
        (params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s)))) =
      fun s : ℝ ↦ (‖c • (B * feedbackGain B P)‖ * params.H₁) *
          (Real.exp (‖A‖ * (t_a + δ - s)) * Real.exp (-lam_hat * s)) +
        (‖c • (B * feedbackGain B P)‖ * params.H₂) *
          (Real.exp (‖A‖ * (t_a + δ - s)) * Real.exp (-lam * s)) by ext s; ring,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_norm_mul_exp_neg hden1, integral_exp_norm_mul_exp_neg hden2]
  ring

/-- Upper bound of `integral_H_eq` in terms of `H₃_upper` for `0 ≤ t_a` and `0 ≤ δ ≤ d`. -/
theorem integral_H_le_H₃_upper {t_a δ d : ℝ} (hta : 0 ≤ t_a) (hδ0 : 0 ≤ δ) (hδd : δ ≤ d) :
    (∫ s in t_a..(t_a + δ), Real.exp (‖A‖ * (t_a + δ - s)) *
      (‖c • (B * feedbackGain B P)‖ *
        (params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s)))) ≤
      params.H₃_upper * (Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d)) *
        Real.exp (-lam * t_a) := by
  rw [params.integral_H_eq t_a δ, H₃_upper_def,
    show ‖c • (B * feedbackGain B P)‖ *
        (max params.H₁ 0 / (‖A‖ + lam_hat) + params.H₂ / (‖A‖ + lam)) *
        (Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d)) * Real.exp (-lam * t_a) =
      ‖c • (B * feedbackGain B P)‖ *
        ((max params.H₁ 0 / (‖A‖ + lam_hat)) *
            (Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d)) * Real.exp (-lam * t_a) +
          (params.H₂ / (‖A‖ + lam)) *
            (Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d)) * Real.exp (-lam * t_a)) by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg _)
  · have hden1 : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam_hat
    have hdiff1_nn : 0 ≤ Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A, params.hlam_hat]))
    have hdiff1_le : Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ) ≤
        Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d) :=
      sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hδd (norm_nonneg A)))
        (Real.exp_le_exp.mpr (by nlinarith [params.hlam_hat]))
    rcases le_total 0 params.H₁ with hH1 | hH1
    · exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hden1.le)
        hdiff1_le hdiff1_nn (div_nonneg (le_max_right _ _) hden1.le))
        (Real.exp_le_exp.mpr (by nlinarith [params.hlam_lt])) (Real.exp_pos _).le
        (by have := le_trans hdiff1_nn hdiff1_le; positivity)
    · have h1 : (params.H₁ / (‖A‖ + lam_hat)) *
          (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam_hat * t_a) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg hH1 hden1.le) hdiff1_nn) (Real.exp_pos _).le
      have h2 : 0 ≤ (max params.H₁ 0 / (‖A‖ + lam_hat)) *
          (Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d)) * Real.exp (-lam * t_a) := by
        have := le_trans hdiff1_nn hdiff1_le; positivity
      linarith
  · have hden2 : 0 < ‖A‖ + lam := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam
    have hdiff2_le : Real.exp (‖A‖ * δ) - Real.exp (-lam * δ) ≤
        Real.exp (‖A‖ * d) - Real.exp (-lam_hat * d) :=
      sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hδd (norm_nonneg A)))
        (Real.exp_le_exp.mpr (by nlinarith [params.hlam, params.hlam_lt]))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff2_le (div_nonneg params.H₂_nonneg hden2.le))
      (Real.exp_pos _).le

/-- Upper bound of `integral_H_eq` in terms of `H₃_at t_a` for `0 ≤ δ` (equation (55)). -/
theorem integral_H_le_H₃_at (t_a : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (∫ s in t_a..(t_a + δ), Real.exp (‖A‖ * (t_a + δ - s)) *
      (‖c • (B * feedbackGain B P)‖ *
        (params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s)))) ≤
      params.H₃_at t_a * (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) *
        Real.exp (-lam * t_a) := by
  rw [params.integral_H_eq t_a δ, H₃_at_def,
    show Real.exp (-lam_hat * t_a) = Real.exp ((lam - lam_hat) * t_a) * Real.exp (-lam * t_a) by
      rw [← Real.exp_add]; congr 1; ring,
    show ‖c • (B * feedbackGain B P)‖ *
        (params.H₁ * Real.exp ((lam - lam_hat) * t_a) / (‖A‖ + lam_hat) +
          params.H₂ / (‖A‖ + lam)) *
        (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam * t_a) =
      ‖c • (B * feedbackGain B P)‖ *
        ((params.H₁ / (‖A‖ + lam_hat)) *
            (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) *
            (Real.exp ((lam - lam_hat) * t_a) * Real.exp (-lam * t_a)) +
          (params.H₂ / (‖A‖ + lam)) *
            (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam * t_a)) by ring]
  have hden2 : 0 < ‖A‖ + lam := add_pos_of_nonneg_of_pos (norm_nonneg A) params.hlam
  have hdiff_le : Real.exp (‖A‖ * δ) - Real.exp (-lam * δ) ≤
      Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [params.hlam_lt])) _
  have hterm2 :
      (params.H₂ / (‖A‖ + lam)) * (Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) *
          Real.exp (-lam * t_a) ≤
        (params.H₂ / (‖A‖ + lam)) * (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) *
          Real.exp (-lam * t_a) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff_le (div_nonneg params.H₂_nonneg hden2.le))
      (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm2) (norm_nonneg _)

end

end DelayedConsensusParams

end DelayedParams

/-! ### 2. Delayed Error Exponential Envelope via Auxiliary Trajectory Bootstrap -/

section DelayedErrorBootstrap

variable {N n m : ℕ} {G : Digraph (Fin N)}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {c β γ lam : ℝ}
  {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
  {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}

private lemma modalTail_norm_le_of_delayedError_bound
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) {s : ℝ} (hs0 : 0 ≤ s)
    (herr : ∀ (j : Fin N) (u : ℝ), 0 ≤ u → u ≤ s →
      ‖exec.delayedError u j‖ ≤ γ * Real.exp (-lam * u)) :
    ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x s p.1).ofLp p.2 : ℂ)) :
        EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ ≤
      modalDecayBound N γ β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 s := by
  classical
  let edC (u : ℝ) : EuclideanSpace ℂ (Fin N × Fin n) :=
    toLp 2 fun p ↦ ((exec.delayedError u p.1).ofLp p.2 : ℂ)
  have hed_int (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable edC volume 0 t := by
    refine intervalIntegrable_toLp_complex' fun ⟨j, a⟩ ↦ ?_
    have hj : IntervalIntegrable (fun u ↦ exec.delayedError u j) volume 0 t :=
      (exec.intervalIntegrable_y_d hd0 j ht).sub
        ((exec.x_continuousOn j).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht)
    let projA : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj a
    have hcoord : IntervalIntegrable (fun u ↦ (exec.delayedError u j).ofLp a) volume 0 t :=
      ⟨projA.integrable_comp hj.1, projA.integrable_comp hj.2⟩
    exact ⟨Complex.ofRealCLM.integrable_comp hcoord.1, Complex.ofRealCLM.integrable_comp hcoord.2⟩
  let edC_trunc (u : ℝ) : EuclideanSpace ℂ (Fin N × Fin n) := if u ≤ s then edC u else 0
  have hed_trunc_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable edC_trunc volume 0 t := by
    intro t ht; let m := min t s; have hm0 : 0 ≤ m := le_min ht hs0
    refine ((hed_int m hm0).congr_ae ?_).trans
      ((intervalIntegrable_const (c := (0 : EuclideanSpace ℂ (Fin N × Fin n)))).congr_ae ?_)
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun u hu ↦ ?_; rw [uIoc_of_le hm0] at hu
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (le_trans hu.2 (min_le_right t s)) h).symm
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_pair_mem_ae' s s] with u _ hu; rw [uIoc_of_le (min_le_left t s)] at hu
      have hgt : s < u := by
        by_contra hle; push Not at hle
        exact lt_irrefl m (lt_min (lt_of_lt_of_le hu.1 hu.2) (lt_of_lt_of_le hu.1 hle))
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)).symm
  have hed_trunc_bound :
      ∀ u : ℝ, 0 ≤ u → ‖edC_trunc u‖ ≤ Real.sqrt N * γ * Real.exp (-lam * u) := by
    intro u hu0; dsimp only [edC_trunc]; split_ifs with hus
    · rw [show edC u = toLp 2 fun p : Fin N × Fin n ↦
          ((stackEuclidean (exec.delayedError u)).ofLp p : ℂ) from rfl, norm_toLp_complexOfReal]
      linarith [norm_stackEuclidean_le_sqrt_mul (exec.delayedError u)
        (mul_nonneg params.hγ_pos.le (Real.exp_pos _).le) fun j ↦ herr j u hu0 hus]
    · rw [norm_zero]; have := params.hγ_pos; positivity
  have hduh := exec.modalTail_eq_integral D hd0 hs0
  dsimp only at hduh
  have hx0_norm :
      ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x 0 p.1).ofLp p.2 : ℂ)) :
        EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ = params.x_hat_0 := by
    simp [hx₀, DelayedConsensusParams.x_hat_0]
  have hint_eq :
      (∫ u in (0 : ℝ)..s, matMulVec (NormedSpace.exp (((s - u : ℝ) : ℂ) •
          hatAMatrix A (B * feedbackGain B P) c D.tailMatrix))
        (matMulVec (((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * feedbackGain B P).map Complex.ofReal)
          (edC u))) =
      ∫ u in (0 : ℝ)..s, matMulVec (NormedSpace.exp (((s - u : ℝ) : ℂ) •
          hatAMatrix A (B * feedbackGain B P) c D.tailMatrix))
        (matMulVec params.B_hat (edC_trunc u)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs0] at hu
    simp [edC_trunc, DelayedConsensusParams.B_hat, hu.2]
  rw [hduh, ← hx0_norm, hint_eq]
  exact norm_modalTail_duh_le (B_hat := params.B_hat) params.hdecay params.hlam_lt
    params.hγ_pos.le _ hed_trunc_int hed_trunc_bound hs0

private lemma discrepancy_bound_of_delayedError_le
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) {s : ℝ} (hs0 : 0 ≤ s)
    (herr : ∀ (j : Fin N) (u : ℝ), 0 ≤ u → u ≤ s →
      ‖exec.delayedError u j‖ ≤ γ * Real.exp (-lam * u)) (i : Fin N) :
    ‖c • (B * feedbackGain B P)‖ * ‖consensusDiscrepancy G (exec.y_d s) i‖ ≤
      ‖c • (B * feedbackGain B P)‖ *
        (params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s)) := by
  have hxhat_le := modalTail_norm_le_of_delayedError_bound params hd0 exec hx₀ hs0 herr
  have hdisc := norm_consensusDiscrepancy_le D (exec.x s) (exec.y_d s) (exec.delayedError s)
    (fun _ ↦ rfl) i
  have hstack_le :
      ‖stackEuclidean (exec.delayedError s)‖ ≤ Real.sqrt N * γ * Real.exp (-lam * s) := by
    linarith [norm_stackEuclidean_le_sqrt_mul (exec.delayedError s)
      (mul_nonneg params.hγ_pos.le (Real.exp_pos _).le) fun j ↦ herr j s hs0 le_rfl]
  have heq : ‖D.thetaMatrix‖ *
      modalDecayBound N γ β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 s +
      ‖laplacianMatrix G‖ * (Real.sqrt N * γ * Real.exp (-lam * s)) =
      params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s) := by
    rw [modalDecayBound_def, params.H₁_def, params.H₂_def]; ring
  have h1 := add_le_add (mul_le_mul_of_nonneg_left hxhat_le (norm_nonneg D.thetaMatrix))
    (mul_le_mul_of_nonneg_left hstack_le (norm_nonneg (laplacianMatrix G)))
  exact mul_le_mul_of_nonneg_left (by linarith [hdisc, h1, heq]) (norm_nonneg _)

private lemma integral_exp_disc_le_integral_H
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) {t_a δ : ℝ} (hta : 0 ≤ t_a) (hδ0 : 0 ≤ δ)
    (herr_lt : ∀ (s : ℝ), s ∈ Ioo t_a (t_a + δ) → ∀ (j : Fin N) (u : ℝ), 0 ≤ u → u ≤ s →
      ‖exec.delayedError u j‖ ≤ γ * Real.exp (-lam * u)) (i : Fin N) :
    (∫ s in t_a..(t_a + δ), Real.exp (‖A‖ * (t_a + δ - s)) *
      (‖c • (B * feedbackGain B P)‖ * ‖consensusDiscrepancy G (exec.y_d s) i‖)) ≤
      ∫ s in t_a..(t_a + δ), Real.exp (‖A‖ * (t_a + δ - s)) *
        (‖c • (B * feedbackGain B P)‖ *
          (params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s))) := by
  have hsub : uIcc t_a (t_a + δ) ⊆ uIcc 0 (t_a + δ) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left hta
  have h1 : IntervalIntegrable
      (fun s ↦ ‖c • (B * feedbackGain B P)‖ * ‖consensusDiscrepancy G (exec.y_d s) i‖)
      volume t_a (t_a + δ) :=
    ((exec.intervalIntegrable_delayedDiscrepancy hd0 i
      (by linarith)).mono_set hsub).norm.const_mul _
  refine integral_le_of_lt_upper (by linarith) (h1.continuousOn_mul (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    fun s hs ↦ mul_le_mul_of_nonneg_left (discrepancy_bound_of_delayedError_le params hd0 exec hx₀
      (le_trans hta hs.1.le) (herr_lt s hs) i) (Real.exp_pos _).le
  intro s hs_icc
  rw [show params.H₁ * Real.exp (-lam_hat * s) + params.H₂ * Real.exp (-lam * s) =
      ‖D.thetaMatrix‖ * modalDecayBound N γ β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 s +
        ‖laplacianMatrix G‖ * (Real.sqrt N * γ * Real.exp (-lam * s)) by
    rw [modalDecayBound_def, params.H₁_def, params.H₂_def]; ring]
  have hmod_nn := @modalDecayBound_nonneg N γ β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 s
    params.hγ_pos.le params.hβ_hat.le (norm_nonneg params.B_hat) (norm_nonneg _)
    params.hlam_lt (le_trans hta hs_icc.1)
  have := params.hγ_pos
  positivity

private lemma delayedError_norm_lt_of_strict_past
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (hd_lt : d < params.ε_min)
    (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) {t : ℝ} (ht : 0 ≤ t)
    (hpast : ∀ (j : Fin N) (s : ℝ), 0 ≤ s → s < t →
      ‖exec.delayedError s j‖ ≤ γ * Real.exp (-lam * s)) (i : Fin N) :
    ‖exec.delayedError t i‖ < γ * Real.exp (-lam * t) := by
  have hthresh := lt_delay_threshold_of_lt_epsilonDelayBound (norm_nonneg A) params.hlam_hat
    params.hlam_lt params.hβ params.hγ params.H₃_upper_nonneg hd0 hd_lt
  by_cases htd : t < d
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [DelayedEventExecution.delayedError_def, exec.y_d_eq_before_delay i 0 le_rfl htd,
        matMulVec_exp_zero', sub_self, norm_zero]
      exact mul_pos params.hγ_pos (Real.exp_pos _)
    · have hbound := exec.refError_norm_le_integral hd0 i 0 (exec.x 0 i) le_rfl ht
      dsimp only at hbound
      rw [sub_self, matMulVec_exp_zero', sub_self, norm_zero, mul_zero, zero_add,
        show matMulVec (NormedSpace.exp ((t - (0 : ℝ)) • A)) (exec.x 0 i) - exec.x t i =
          exec.delayedError t i by
          simp [DelayedEventExecution.delayedError_def,
            exec.y_d_eq_before_delay i t ht htd]] at hbound
      have hint_le := integral_exp_disc_le_integral_H params hd0 exec hx₀ le_rfl ht
        (fun s hs j u hu0 hus ↦ hpast j u hu0 (lt_of_le_of_lt hus (by simpa using hs.2))) i
      have hH_le := params.integral_H_le_H₃_upper (t_a := 0) (δ := t) (d := d) le_rfl ht htd.le
      simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at hint_le hH_le
      have hexp_td : γ * Real.exp (-lam * d) ≤ γ * Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [params.hlam])) params.hγ_pos.le
      have hβ_pos : 0 < β * Real.exp (‖A‖ * d) := mul_pos params.hβ (Real.exp_pos _)
      linarith [le_trans hbound (le_trans hint_le hH_le)]
  · push Not at htd
    obtain ⟨k, hk, hlo, hhi⟩ := exec.exists_interval i (t - d) (sub_nonneg.mpr htd)
    have hlo' : exec.trigTime i k + d ≤ t := by linarith
    have hhi' : exec.hasEvent i (k + 1) → t < exec.trigTime i (k + 1) + d :=
      fun hk1 ↦ by linarith [hhi hk1]
    by_cases h_in_local : exec.hasEvent i (k + 1) → t < exec.trigTime i (k + 1)
    · have htk_le : exec.trigTime i k ≤ t := by linarith [exec.trigTime_nonneg i k hk]
      rw [show exec.delayedError t i = exec.y t i - exec.x t i by
        rw [DelayedEventExecution.delayedError_def,
          exec.y_d_eq_exp_sub_on_interval i k t hk hlo' hhi',
          exec.y_eq_on_interval i k t hk htk_le h_in_local]]
      exact lt_of_le_of_lt (exec.error_le_threshold i t ht)
        (mul_lt_mul_of_pos_right params.hγ (Real.exp_pos _))
    · push Not at h_in_local; obtain ⟨hk1, htk1_le⟩ := h_in_local
      let t_k1 := exec.trigTime i (k + 1); let δ := t - t_k1
      have htk1_nn : 0 ≤ t_k1 := exec.trigTime_nonneg i (k + 1) hk1
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr htk1_le; have hδd : δ ≤ d := by linarith [hhi' hk1]
      have hbound := exec.refError_norm_le_integral hd0 i (exec.trigTime i k)
        (exec.x (exec.trigTime i k) i) htk1_nn htk1_le; dsimp only at hbound
      rw [exec.trigger_at_threshold i k hk1,
        show matMulVec (NormedSpace.exp ((t - exec.trigTime i k) • A))
            (exec.x (exec.trigTime i k) i) - exec.x t i = exec.delayedError t i by
          rw [DelayedEventExecution.delayedError_def,
            exec.y_d_eq_exp_sub_on_interval i k t hk hlo' hhi'],
        show t = t_k1 + δ by ring] at hbound
      have hint_le := integral_exp_disc_le_integral_H params hd0 exec hx₀ htk1_nn hδ0
        (fun s hs j u hu0 hus ↦ hpast j u hu0 (lt_of_le_of_lt hus (by linarith [hs.2]))) i
      have hH_le := params.integral_H_le_H₃_upper htk1_nn hδ0 hδd
      have hinit_le : Real.exp (‖A‖ * (t_k1 + δ - t_k1)) * (β * Real.exp (-lam * t_k1)) ≤
          β * Real.exp (‖A‖ * d) * Real.exp (-lam * t_k1) := by
        rw [show t_k1 + δ - t_k1 = δ by ring]
        have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hδd (norm_nonneg A))
        have hpos : 0 < β * Real.exp (-lam * t_k1) := mul_pos params.hβ (Real.exp_pos _)
        nlinarith
      have hmul_tk1 := mul_lt_mul_of_pos_right hthresh (Real.exp_pos (-lam * t_k1))
      have hexp_rhs :
          γ * Real.exp (-lam * d) * Real.exp (-lam * t_k1) ≤ γ * Real.exp (-lam * t) := by
        rw [mul_assoc, ← Real.exp_add, show -lam * d + -lam * t_k1 = -lam * (t_k1 + d) by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [params.hlam, hhi' hk1])) params.hγ_pos.le
      have hfinal : ‖exec.delayedError (t_k1 + δ) i‖ < γ * Real.exp (-lam * t) := by linarith
      rwa [show t_k1 + δ = t by ring] at hfinal

/-- **Delayed model error exponential envelope** (`arXiv:1502.03500v1`, Section IV, eqs. (38),
(45)–(53)): for any constant delay `d ∈ [0, params.ε_min)` and any closed-loop execution
initialized at `exec.x 0 = x₀`, every agent's delayed model error satisfies
`‖e_i^d(t)‖ ≤ γ e^{-λ t}` for all `t ≥ 0`. -/
theorem delayed_error_exp_bound
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (hd_lt : d < params.ε_min)
    (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) :
    ∀ (i : Fin N) (t : ℝ), 0 ≤ t → ‖exec.delayedError t i‖ ≤ γ * Real.exp (-lam * t) := by
  intro i₀ T hT; by_contra hbad; push Not at hbad
  let S : Set ℝ := { t ∈ Icc 0 T | ∃ i : Fin N, γ * Real.exp (-lam * t) < ‖exec.delayedError t i‖ }
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, i₀, hbad⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t_star := sInf S
  have ht_star_nn : 0 ≤ t_star := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have ht_star_le_T : t_star ≤ T := csInf_le hS_bdd ⟨⟨hT, le_rfl⟩, i₀, hbad⟩
  have hpast : ∀ (j : Fin N) (s : ℝ), 0 ≤ s → s < t_star →
      ‖exec.delayedError s j‖ ≤ γ * Real.exp (-lam * s) := by
    intro j s hs0 hst; by_contra hgt; push Not at hgt
    exact not_le_of_gt hst (csInf_le hS_bdd ⟨⟨hs0, le_trans hst.le ht_star_le_T⟩, j, hgt⟩)
  have hat_star : ∀ i : Fin N, ‖exec.delayedError t_star i‖ < γ * Real.exp (-lam * t_star) :=
    fun i ↦ delayedError_norm_lt_of_strict_past params hd0 hd_lt exec hx₀ ht_star_nn hpast i
  have hall_right := eventually_all.mpr fun i ↦
    ((exec.delayedError_rightContinuousAt hd0 i ht_star_nn).norm.sub
      (by fun_prop : Continuous fun s : ℝ ↦ γ * Real.exp (-lam * s)).continuousWithinAt).eventually
      (Iio_mem_nhds (sub_neg.mpr (hat_star i)))
  rw [nhdsWithin_hasBasis Metric.nhds_basis_ball _ |>.eventually_iff] at hall_right
  obtain ⟨η, hη_pos, hη_ball⟩ := hall_right
  have hlb : t_star + η / 2 ≤ t_star := by
    refine le_csInf hS_ne fun s hs ↦ ?_; by_contra hlt_half; push Not at hlt_half
    rcases lt_or_ge s t_star with hlt_star | hge_star
    · obtain ⟨j, hj⟩ := hs.2; exact not_le_of_gt hj (hpast j s hs.1.1 hlt_star)
    · have hmem_ball : s ∈ Metric.ball t_star η := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_star)]; linarith
      obtain ⟨j, hj⟩ := hs.2
      exact not_lt_of_ge (sub_neg.mp (hη_ball ⟨hmem_ball, hge_star⟩ j)).le hj
  linarith

end DelayedErrorBootstrap

/-! ### 3. Theorem 2: Asymptotic Consensus and Positive Dwell Time (`th:consensusDel`) -/

section TheoremTwo

variable {N n m : ℕ} {G : Digraph (Fin N)}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {α : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {c β γ lam : ℝ}
  {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
  {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}

private lemma H₃_at_pos_of_τ_del_at_pos
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {t_k : ℝ} (htk_nn : 0 ≤ t_k) (hτ_pos : 0 < params.τ_del_at t_k) : 0 < params.H₃_at t_k := by
  refine lt_of_le_of_ne (params.H₃_at_nonneg htk_nn) fun h0 ↦ ?_
  rw [DelayedConsensusParams.τ_del_at, ← h0, tauLowerBound_def, div_zero, add_zero,
    Real.log_one, zero_div] at hτ_pos
  exact lt_irrefl 0 hτ_pos

/-- **Positive inter-event dwell-time bound under constant delay** (`arXiv:1502.03500v1`,
Section IV, equations (37) and (55)): for `0 ≤ d < params.ε_min`, every consecutive event pair
`(t_{k_i}, t_{k_i+1})` satisfies `0 < params.τ_del_at t_{k_i} ≤ t_{k_i+1} - t_{k_i}`. -/
theorem inter_event_time_ge_tau_del_at
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (hd_lt : d < params.ε_min)
    (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) (i : Fin N) (k : ℕ) (hk1 : exec.hasEvent i (k + 1)) :
    0 < params.τ_del_at (exec.trigTime i k) ∧
      params.τ_del_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k := by
  have hk : exec.hasEvent i k := exec.hasEvent_mono i k hk1
  let t_k := exec.trigTime i k; let t_k1 := exec.trigTime i (k + 1)
  have htk_nn : 0 ≤ t_k := exec.trigTime_nonneg i k hk
  have htk_lt : t_k < t_k1 := exec.trigTime_strictMono i k hk1
  let δ := t_k1 - t_k; have hδ0 : 0 ≤ δ := sub_nonneg.mpr htk_lt.le
  have herr_all := delayed_error_exp_bound params hd0 hd_lt exec hx₀
  have hbound := exec.refError_norm_le_integral hd0 i t_k (exec.x t_k i) htk_nn htk_lt.le
  dsimp only at hbound
  rw [sub_self, matMulVec_exp_zero', sub_self, norm_zero, mul_zero, zero_add,
    exec.trigger_at_threshold i k hk1,
    show t_k1 = t_k + δ by dsimp only [t_k, t_k1, δ]; ring] at hbound
  have hint_le := integral_exp_disc_le_integral_H params hd0 exec hx₀ htk_nn hδ0
    (fun _ _ j u hu0 _ ↦ herr_all j u hu0) i
  have herr_le : β * Real.exp (-lam * t_k1) ≤
      params.H₃_at t_k * (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) *
        Real.exp (-lam * t_k) :=
    le_trans hbound (le_trans hint_le (params.integral_H_le_H₃_at t_k hδ0))
  have hH3_nn : 0 ≤ params.H₃_at t_k := params.H₃_at_nonneg htk_nn
  have hexp_eq : β * Real.exp (-lam * δ) * Real.exp (-lam * t_k) = β * Real.exp (-lam * t_k1) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [t_k, t_k1, δ]; ring
  have hcontra
      (hc : params.H₃_at t_k = 0 ∨ δ < tauLowerBound ‖A‖ lam_hat β (params.H₃_at t_k)) : False := by
    have h2 := mul_lt_mul_of_pos_right
      (lt_threshold_of_lt_tauLowerBound (norm_nonneg A) params.hlam_hat params.hlam_lt
        params.hβ hH3_nn hδ0 hc) (Real.exp_pos (-lam * t_k))
    rw [hexp_eq] at h2; linarith
  refine ⟨tauLowerBound_pos (norm_nonneg A) params.hlam_hat params.hβ
    (lt_of_le_of_ne hH3_nn fun h0 ↦ hcontra (Or.inl h0.symm)), ?_⟩
  by_contra hlt_τ; push Not at hlt_τ; exact hcontra (Or.inr hlt_τ)

/-- **Theorem 2 (quantitative form)** (`arXiv:1502.03500v1`, Section IV,
Theorem 2 `th:consensusDel`):
for any constant communication delay `d ∈ [0, params.ε_min)` (with `0 < params.ε_min`), every
closed-loop execution initialized at `exec.x 0 = x₀` achieves:
1. Asymptotic consensus `lim_{t → ∞} ‖x_i(t) - x_j(t)‖ = 0` for all agents `i, j`;
2. Uniform strictly positive inter-event times
   `0 < τ_min ≤ params.τ_del_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k`;
3. Non-Zeno divergence `lim_{k → ∞} exec.trigTime i k = ∞` whenever agent `i` triggers
   infinitely many events. -/
theorem theorem_2_consensus_delay_explicit
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀)
    {d : ℝ} (hd0 : 0 ≤ d) (hd_lt : d < params.ε_min)
    (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d)
    (hx₀ : exec.x 0 = x₀) :
    (∀ i j : Fin N, Tendsto (fun t ↦ ‖exec.x t i - exec.x t j‖) atTop (𝓝 0)) ∧
      (∃ τ_min > 0, ∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
        τ_min ≤ params.τ_del_at (exec.trigTime i k) ∧
          params.τ_del_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k) ∧
      (∀ i : Fin N, (∀ k : ℕ, exec.hasEvent i k) → Tendsto (exec.trigTime i) atTop atTop) := by
  have herr_all := delayed_error_exp_bound params hd0 hd_lt exec hx₀
  let τ_min := if 0 < params.H₃_upper then params.τ_del_min else 1
  have hτ_min_pos : 0 < τ_min := by
    dsimp only [τ_min]; split_ifs with hHu; exacts [params.τ_del_min_pos hHu, zero_lt_one]
  have hτ_step : ∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
      τ_min ≤ params.τ_del_at (exec.trigTime i k) ∧
        params.τ_del_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k := by
    intro i k hk1
    obtain ⟨hτ_pos, hτ_le⟩ := inter_event_time_ge_tau_del_at params hd0 hd_lt exec hx₀ i k hk1
    have htk_nn := exec.trigTime_nonneg i k (exec.hasEvent_mono i k hk1)
    have hH3_pos := H₃_at_pos_of_τ_del_at_pos params htk_nn hτ_pos
    dsimp only [τ_min]; split_ifs with hHu
    · exact ⟨params.τ_del_min_le_τ_del_at htk_nn hH3_pos, hτ_le⟩
    · exact absurd (lt_of_lt_of_le hH3_pos (params.H₃_at_le_H₃_upper htk_nn)) hHu
  refine ⟨?_, ⟨τ_min, hτ_min_pos, hτ_step⟩, ?_⟩
  · intro i j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_modalDecayBound_zero N γ β_hat ‖params.B_hat‖ params.x_hat_0
        params.hlam_hat params.hlam).const_mul (2 * ‖D.S_L_tail‖))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact le_trans (norm_sub_le_two_mul_S_L_tail_modalTail D (exec.x t) i j)
      (mul_le_mul_of_nonneg_left (modalTail_norm_le_of_delayedError_bound params hd0 exec hx₀ ht
        (fun l u hu0 _ ↦ herr_all l u hu0)) (by positivity))
  · intro i hinf
    have hlin : ∀ k : ℕ, (k : ℝ) * τ_min ≤ exec.trigTime i k := by
      intro k; induction k with
      | zero => simp [exec.trigTime_zero i]
      | succ k ih =>
        obtain ⟨h1, h2⟩ := hτ_step i k (hinf (k + 1))
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith
    exact tendsto_atTop_mono hlin (tendsto_natCast_atTop_atTop.atTop_mul_const hτ_min_pos)

/-- **Theorem 2 (`th:consensusDel`, existential delay threshold form)** (`arXiv:1502.03500v1`,
Section IV, Theorem 2, lines 415–427): there exists `ε > 0` (explicitly `ε = params.ε_min`)
such that for every constant communication delay `d ∈ [0, ε)` and every closed-loop execution
initialized at `exec.x 0 = x₀`, all agents achieve asymptotic consensus, consecutive inter-event
times are uniformly bounded below by a strictly positive dwell time `τ_min > 0`, and event
instants diverge to `∞`. -/
theorem theorem_2_consensus_delay
    (params : DelayedConsensusParams G A B α P c β γ lam D β_hat lam_hat x₀) :
    ∃ ε > 0, ∀ d ∈ Ico 0 ε,
      ∀ (exec : DelayedEventExecution G A B (feedbackGain B P) c β lam d),
        exec.x 0 = x₀ →
          (∀ i j : Fin N, Tendsto (fun t ↦ ‖exec.x t i - exec.x t j‖) atTop (𝓝 0)) ∧
          (∃ τ_min > 0, ∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
            τ_min ≤ params.τ_del_at (exec.trigTime i k) ∧
              params.τ_del_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k) ∧
          (∀ i : Fin N, (∀ k : ℕ, exec.hasEvent i k) → Tendsto (exec.trigTime i) atTop atTop) :=
  ⟨params.ε_min, params.ε_min_pos, fun _ hd exec hx₀ ↦
    theorem_2_consensus_delay_explicit params hd.1 hd.2 exec hx₀⟩

end TheoremTwo

end Papers.arxiv_1502_03500
