module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_03500.UndelayedExecution

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Decentralized Event-Triggered Consensus under Directed Graphs (Section III)

This module formalizes Theorem 1 (`th:consensus`) and Remarks 1–4 (`arXiv:1502.03500v1`,
Section III,
equations (10)–(29), lines 150–368) for undelayed decentralized event-triggered consensus:

1. **Design parameters and inter-event dwell time**: `UndelayedConsensusParams` packaging
   $K_1, K_2$ (following eq. (22)), $K_3(t_{k_i})$ (eq. (29)), the uniform worst-case bound
   $K_{3,\mathrm{upper}}$, the positive dwell time
   $\tau(t_{k_i}) = \ln(1 + \beta / K_3(t_{k_i})) / (\|A\| + \hat{\lambda})$ (eq. (11)),
   and its uniform positive lower bound $\tau_{\min} > 0$.
2. **Theorem 1 (`theorem_1_consensus`) and Remarks 1–4**:
   - Hurwitz stability of $\hat{A}$ (`Re(μ) < 0` for all roots `μ` of `params.H.charpoly`).
   - Asymptotic consensus $\lim_{t \to \infty} \|x_i(t) - x_j(t)\| = 0$ for all agents $i, j$
     (eqs. (14)–(15)).
   - Strictly positive inter-event times $0 < \tau_{\min} \le \tau(t_{k_i}) \le t_{k_i+1} - t_{k_i}$
     and non-Zeno behavior (eqs. (10)–(11), (16)–(29)).
   - Heterogeneous per-agent thresholds $\beta_i, \lambda_i$ (`remark_1_heterogeneous_thresholds`),
     Zeno collapse when $\lambda > \hat{\lambda}$ (`remark_2_zeno_collapse_of_fast_threshold`),
     and convergence-rate / communication tradeoff (`remark_3_and_4_convergence_rate_tradeoff`).

## Main declarations

- `Papers.arxiv_1502_03500.UndelayedConsensusParams`,
  `Papers.arxiv_1502_03500.theorem_1_consensus`,
  `Papers.arxiv_1502_03500.remark_1_heterogeneous_thresholds`,
  `Papers.arxiv_1502_03500.remark_2_zeno_collapse_of_fast_threshold`,
  `Papers.arxiv_1502_03500.remark_3_and_4_convergence_rate_tradeoff`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section III (equations (10)–(29),
  Theorem 1 `th:consensus`, Remarks 1–4, lines 205–368).
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

/-! ### Design Parameters, Theorem 1 (`th:consensus`), and Remarks 1–4 -/

section Theorem1

/-- Design parameters and worst-case inter-event bounds for undelayed decentralized event-triggered
consensus (`arXiv:1502.03500v1`, Section III, equations (10)–(11), (14), (22)–(29)). -/
structure UndelayedConsensusParams {N n m : ℕ} (G : Digraph (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (c β lam : ℝ)
    (D : LaplacianJordanDecomposition G) (β_hat lam_hat : ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) where
  /-- Local feedback gain `F = -B^T P` (equation (7)). -/
  F : Matrix (Fin m) (Fin n) ℝ := feedbackGain B P
  /-- Disagreement closed-loop matrix `\hat{A} = I_{N-1} \otimes A + c J_{2:N} \otimes B F`. -/
  H : Matrix (Fin (N - 1) × Fin n) (Fin (N - 1) × Fin n) ℂ :=
    hatAMatrix A (B * F) c D.tailMatrix
  /-- Error-coupling matrix `\hat{B} = c \Delta \otimes B F` (equation (13)). -/
  B_hat : Matrix (Fin (N - 1) × Fin n) (Fin N × Fin n) ℂ :=
    ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * F).map Complex.ofReal
  /-- Initial modal disagreement norm `\hat{x}_0 = \|\hat{x}_{2:N}(0)\|` (equation (14)). -/
  x_hat_0 : ℝ :=
    ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((x₀ p.1).ofLp p.2 : ℂ)) :
      EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖

namespace UndelayedConsensusParams

variable {N n m : ℕ} {G : Digraph (Fin N)}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
  {P : Matrix (Fin n) (Fin n) ℝ} {c β lam : ℝ}
  {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
  {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
  (params : UndelayedConsensusParams G A B P c β lam D β_hat lam_hat x₀)

/-- Parameter
`K₁ = \|\Theta\| (\hat{\beta} \hat{x}_0 - \sqrt{N} \beta \hat{\beta} \|\hat{B}\| /`
`(\hat{\lambda} - \lambda))` (following equation (22)). -/
noncomputable def K₁ : ℝ :=
  ‖D.thetaMatrix‖ *
    (β_hat * params.x_hat_0 - Real.sqrt N * β * β_hat * ‖params.B_hat‖ / (lam_hat - lam))

/-- Parameter
`K₂ = \|\Theta\| (\sqrt{N} \beta \hat{\beta} \|\hat{B}\| / (\hat{\lambda} - \lambda)) +`
`\|\mathcal{L}\| \sqrt{N} \beta` (following equation (22)). -/
noncomputable def K₂ : ℝ :=
  ‖D.thetaMatrix‖ * (Real.sqrt N * β * β_hat * ‖params.B_hat‖ / (lam_hat - lam)) +
    ‖laplacianMatrix G‖ * Real.sqrt N * β

/-- Time-dependent coefficient
`K₃(t_{k_i}) = \|c B F\| (K₁ e^{(\lambda - \hat{\lambda}) t_{k_i}} / (\|A\| + \hat{\lambda}) +`
`K₂ / (\|A\| + \lambda))` (equation (29)). -/
noncomputable def K₃_at (t_k : ℝ) : ℝ :=
  ‖c • (B * params.F)‖ *
    (params.K₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat) +
      params.K₂ / (‖A‖ + lam))

/-- Uniform worst-case upper bound `K₃_upper` on `K₃(t_{k_i})` over all `t_{k_i} ≥ 0`. -/
noncomputable def K₃_upper : ℝ :=
  ‖c • (B * params.F)‖ *
    (max params.K₁ 0 / (‖A‖ + lam_hat) + params.K₂ / (‖A‖ + lam))

/-- Event-dependent positive dwell time
`\tau(t_{k_i}) = \ln(1 + \beta / K₃(t_{k_i})) / (\|A\| + \hat{\lambda})` (equation (11)). -/
noncomputable def τ_at (t_k : ℝ) : ℝ :=
  tauLowerBound ‖A‖ lam_hat β (params.K₃_at t_k)

/-- Uniform positive inter-event lower bound
`\tau_{\min} = \ln(1 + \beta / K₃_upper) / (\|A\| + \hat{\lambda})`. -/
noncomputable def τ_min : ℝ :=
  tauLowerBound ‖A‖ lam_hat β params.K₃_upper

/-- Nonnegativity `0 ≤ K₂`. -/
theorem K₂_nonneg (hβ : 0 ≤ β) (hβ_hat : 0 ≤ β_hat) (hlam_lt : lam < lam_hat) :
    0 ≤ params.K₂ := by
  unfold K₂
  have hden : 0 < lam_hat - lam := sub_pos.mpr hlam_lt
  have h1 : 0 ≤ ‖D.thetaMatrix‖ *
      (Real.sqrt N * β * β_hat * ‖params.B_hat‖ / (lam_hat - lam)) :=
    mul_nonneg (norm_nonneg _) (div_nonneg (by positivity) hden.le)
  have h2 : 0 ≤ ‖laplacianMatrix G‖ * Real.sqrt N * β :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg N)) hβ
  linarith

/-- Nonnegativity `0 ≤ K₃(t_k)` for all `t_k ≥ 0` when `0 < lam < lam_hat` (even when `K₁ < 0`). -/
theorem K₃_at_nonneg (hβ : 0 ≤ β) (hβ_hat : 0 ≤ β_hat) (hx0 : 0 ≤ params.x_hat_0)
    (hlam : 0 < lam) (hlam_lt : lam < lam_hat) {t_k : ℝ} (ht_k : 0 ≤ t_k) :
    0 ≤ params.K₃_at t_k := by
  unfold K₃_at K₁ K₂
  refine mul_nonneg (norm_nonneg _) ?_
  set M := Real.sqrt N * β * β_hat * ‖params.B_hat‖ / (lam_hat - lam)
  have hM : 0 ≤ M := div_nonneg (by positivity) (sub_pos.mpr hlam_lt).le
  have hexp_le : Real.exp ((lam - lam_hat) * t_k) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hden_pos : 0 < ‖A‖ + lam := add_pos_of_nonneg_of_pos (norm_nonneg A) hlam
  have hden_hat_pos : 0 < ‖A‖ + lam_hat :=
    add_pos_of_nonneg_of_pos (norm_nonneg A) (hlam.trans hlam_lt)
  have hden_le : ‖A‖ + lam ≤ ‖A‖ + lam_hat := by linarith
  have hinv_le : 1 / (‖A‖ + lam_hat) ≤ 1 / (‖A‖ + lam) :=
    one_div_le_one_div_of_le hden_pos hden_le
  have hdiff_nn :
      0 ≤ M * (1 / (‖A‖ + lam) - Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat)) := by
    refine mul_nonneg hM (sub_nonneg.mpr ?_)
    calc
      Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat)
        ≤ 1 / (‖A‖ + lam_hat) := div_le_div_of_nonneg_right hexp_le hden_hat_pos.le
      _ ≤ 1 / (‖A‖ + lam) := hinv_le
  have hrewrite :
      ‖D.thetaMatrix‖ * (β_hat * params.x_hat_0 - M) * Real.exp ((lam - lam_hat) * t_k) /
          (‖A‖ + lam_hat) +
        (‖D.thetaMatrix‖ * M + ‖laplacianMatrix G‖ * Real.sqrt N * β) / (‖A‖ + lam) =
      ‖D.thetaMatrix‖ * β_hat * params.x_hat_0 * Real.exp ((lam - lam_hat) * t_k) /
          (‖A‖ + lam_hat) +
        ‖D.thetaMatrix‖ * (M * (1 / (‖A‖ + lam) -
          Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat))) +
        ‖laplacianMatrix G‖ * Real.sqrt N * β / (‖A‖ + lam) := by
    ring
  rw [hrewrite]
  have t1 : 0 ≤ ‖D.thetaMatrix‖ * β_hat * params.x_hat_0 * Real.exp ((lam - lam_hat) * t_k) /
      (‖A‖ + lam_hat) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hβ_hat) hx0)
      (Real.exp_pos _).le) hden_hat_pos.le
  have t2 : 0 ≤ ‖D.thetaMatrix‖ * (M * (1 / (‖A‖ + lam) -
      Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat))) :=
    mul_nonneg (norm_nonneg _) hdiff_nn
  have t3 : 0 ≤ ‖laplacianMatrix G‖ * Real.sqrt N * β / (‖A‖ + lam) :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg N)) hβ) hden_pos.le
  linarith

/-- Uniform bound `K₃(t_k) ≤ K₃_upper` for all `t_k ≥ 0`. -/
theorem K₃_at_le_K₃_upper (hlam : 0 < lam) (hlam_lt : lam < lam_hat) {t_k : ℝ} (ht_k : 0 ≤ t_k) :
    params.K₃_at t_k ≤ params.K₃_upper := by
  unfold K₃_at K₃_upper
  have hden_hat_pos : 0 < ‖A‖ + lam_hat :=
    add_pos_of_nonneg_of_pos (norm_nonneg A) (hlam.trans hlam_lt)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine add_le_add_left ?_ (params.K₂ / (‖A‖ + lam))
  refine div_le_div_of_nonneg_right ?_ hden_hat_pos.le
  have hexp_le : Real.exp ((lam - lam_hat) * t_k) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc
    params.K₁ * Real.exp ((lam - lam_hat) * t_k)
      ≤ max params.K₁ 0 * Real.exp ((lam - lam_hat) * t_k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max params.K₁ 0 * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (le_max_right _ _)
    _ = max params.K₁ 0 := mul_one _

/-- Positivity `0 < K₃_upper` whenever `2 ≤ N`, `HasDirectedSpanningTree G`, `0 < β`,
`0 < lam < lam_hat`, and `0 < ‖c • (B * F)‖`. -/
theorem K₃_upper_pos (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N)
    (hBF : 0 < ‖c • (B * params.F)‖) (hβ : 0 < β) (hβ_hat : 0 ≤ β_hat)
    (hlam : 0 < lam) (hlam_lt : lam < lam_hat) :
    0 < params.K₃_upper := by
  unfold K₃_upper
  refine mul_pos hBF ?_
  have hden_pos : 0 < ‖A‖ + lam := add_pos_of_nonneg_of_pos (norm_nonneg A) hlam
  have hden_hat_pos : 0 < ‖A‖ + lam_hat :=
    add_pos_of_nonneg_of_pos (norm_nonneg A) (hlam.trans hlam_lt)
  have h1 : 0 ≤ max params.K₁ 0 / (‖A‖ + lam_hat) :=
    div_nonneg (le_max_right _ _) hden_hat_pos.le
  have hL_pos : 0 < ‖laplacianMatrix G‖ := by
    by_contra hle
    have hL0 : ‖laplacianMatrix G‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hLmat0 : laplacianMatrix G = 0 := norm_eq_zero.mp hL0
    have hSM0 : spectralMargin G = 0 := by
      rw [spectralMargin_def, nonzeroEigenvalueReSet_def, complexLaplacian_def,
        hLmat0, Matrix.map_zero _ Complex.ofReal_zero, Matrix.charpoly_zero]
      have hset : {r : ℝ | ∃ μ : ℂ, μ ≠ 0 ∧ (Polynomial.X ^ Fintype.card (Fin N)).IsRoot μ ∧
          r = μ.re} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, ne_eq, Polynomial.IsRoot.def, Polynomial.eval_pow,
          Polynomial.eval_X, pow_eq_zero_iff', Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro μ hμ hpow
        exact absurd hpow.1 hμ
      rw [hset, Real.sInf_empty]
    exact (spectralMargin_pos hG hN).ne' hSM0
  have hK₂_pos : 0 < params.K₂ := by
    unfold K₂
    have hterm1 :
        0 ≤ ‖D.thetaMatrix‖ * (Real.sqrt N * β * β_hat * ‖params.B_hat‖ / (lam_hat - lam)) :=
      mul_nonneg (norm_nonneg _) (div_nonneg (by positivity) (sub_pos.mpr hlam_lt).le)
    have hN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    have hterm2 : 0 < ‖laplacianMatrix G‖ * Real.sqrt N * β :=
      mul_pos (mul_pos hL_pos hN_pos) hβ
    linarith
  have h2 : 0 < params.K₂ / (‖A‖ + lam) := div_pos hK₂_pos hden_pos
  linarith

/-- Uniform positivity `0 < τ_min` of the worst-case inter-event time lower bound. -/
theorem τ_min_pos (hK₃ : 0 < params.K₃_upper) (hlam_hat : 0 < lam_hat) (hβ : 0 < β) :
    0 < params.τ_min :=
  tauLowerBound_pos (norm_nonneg A) hlam_hat hβ hK₃

/-- Monotonicity `τ_min ≤ τ(t_k)` whenever `0 < K₃(t_k) ≤ K₃_upper`. -/
theorem τ_min_le_τ_at (hlam_hat : 0 < lam_hat) (hβ : 0 < β)
    {t_k : ℝ} (hK₃_pos : 0 < params.K₃_at t_k) (hK₃_le : params.K₃_at t_k ≤ params.K₃_upper) :
    params.τ_min ≤ params.τ_at t_k := by
  unfold τ_min τ_at
  rw [tauLowerBound_def, tauLowerBound_def]
  have hden_hat_pos : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) hlam_hat
  have hratio_pos : 0 < 1 + β / params.K₃_upper := by
    linarith [div_pos hβ (lt_of_lt_of_le hK₃_pos hK₃_le)]
  refine div_le_div_of_nonneg_right (Real.log_le_log hratio_pos ?_) hden_hat_pos.le
  linarith [div_le_div_of_nonneg_left hβ.le hK₃_pos hK₃_le]

end UndelayedConsensusParams

/-- **Theorem 1 (`arXiv:1502.03500v1`, Theorem `th:consensus`, equations (10)–(29))**:
Under a directed spanning tree (`2 ≤ N`), controllable `(A, B)`, Riccati LMI solution
`IsRiccatiLMISolution A B α P` (`α > 0`), `F = -B^T P`, `c ≥ 1 / Re(λ₂)`, `β > 0`, and
`0 < λ < \hat{λ}` where `\|\exp(t \hat{A})\| \le \hat{\beta} e^{-\hat{\lambda} t}`:
(1) exponential decay (14) of `\hat{x}_{2:N}(t)`, (2) asymptotic consensus (15) across all agents,
and (3)–(4) strictly positive inter-event lower bounds
`0 < τ_min ≤ τ(t_{k_i}) ≤ t_{k_i+1} - t_{k_i}` and non-Zeno divergence
(equations (10)–(11), (17)–(29)). -/
theorem theorem_1_consensus {N n m : ℕ} {G : Digraph (Fin N)}
    (hG : HasDirectedSpanningTree G) (hN : 2 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ} (hα : 0 < α) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsRiccatiLMISolution A B α P)
    {c : ℝ} (hc : 1 / spectralMargin G ≤ c)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (D : LaplacianJordanDecomposition G)
    {β_hat lam_hat : ℝ}
    (hdecay :
      IsHatAExpDecayBound (hatAMatrix A (B * feedbackGain B P) c D.tailMatrix) β_hat lam_hat)
    (hlam_lt : lam < lam_hat)
    (exec : UndelayedEventExecution G A B (feedbackGain B P) c β lam) :
    let params : UndelayedConsensusParams G A B P c β lam D β_hat lam_hat (exec.x 0) :=
      { F := feedbackGain B P
        H := hatAMatrix A (B * feedbackGain B P) c D.tailMatrix
        B_hat := ((c : ℂ) • D.deltaMatrix) ⊗ₖ (B * feedbackGain B P).map Complex.ofReal
        x_hat_0 :=
          ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x 0 p.1).ofLp p.2 : ℂ)) :
            EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ }
    (∀ μ ∈ params.H.charpoly.roots, μ.re < 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x t p.1).ofLp p.2 : ℂ)) :
        EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ ≤
        modalDecayBound N β β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 t) ∧
    (∀ i j : Fin N, Tendsto (fun t : ℝ ↦ ‖exec.x t i - exec.x t j‖) atTop (𝓝 0)) ∧
    (∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
      0 < params.τ_at (exec.trigTime i k) ∧
        params.τ_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k) ∧
    (0 < ‖c • (B * feedbackGain B P)‖ →
      0 < params.τ_min ∧
        (∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
          params.τ_min ≤ exec.trigTime i (k + 1) - exec.trigTime i k) ∧
        (∀ i : Fin N, (∀ k : ℕ, exec.hasEvent i k) →
          Tendsto (exec.trigTime i) atTop atTop)) := by
  intro params
  have hHurwitz : ∀ μ ∈ params.H.charpoly.roots, μ.re < 0 := by
    intro μ hμ
    have hroot : params.H.charpoly.eval μ = 0 := Polynomial.isRoot_of_mem_roots hμ
    have hJ : D.tailMatrix.IsUpperTriangular :=
      Matrix.isUpperTriangular_jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes
    have hdiag : ∀ k : Fin (N - 1), 1 ≤ c * (D.tailMatrix k k).re := by
      intro k
      let e : (Σ i : Fin D.numBlocks, Fin (D.blockSizes i)) ≃ Fin (N - 1) :=
        finSigmaFinEquiv.trans (finCongr D.sum_blockSizes)
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
      change 1 ≤ c * (Matrix.jordanNormalMatrix D.blockSizes D.blockEigenvalues D.sum_blockSizes
        (Fin.cast D.sum_blockSizes (finSigmaFinEquiv ⟨i, j⟩))
        (Fin.cast D.sum_blockSizes (finSigmaFinEquiv ⟨i, j⟩))).re
      rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
      exact D.one_le_mul_blockEigenvalues_re hG hN hc i
    exact (re_lt_neg_of_hatAMatrix_charpoly hP hJ hdiag hroot).trans (neg_lt_zero.mpr hα)
  rcases hdecay with ⟨hβ_hat_pos, hlam_hat_pos, hexp_bound⟩
  have hdecay' : IsHatAExpDecayBound params.H β_hat lam_hat :=
    ⟨hβ_hat_pos, hlam_hat_pos, hexp_bound⟩
  have hx0_nn : 0 ≤ params.x_hat_0 := norm_nonneg _
  have h_modal_bound : ∀ t : ℝ, 0 ≤ t →
      ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x t p.1).ofLp p.2 : ℂ)) :
        EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ ≤
        modalDecayBound N β β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 t := by
    intro t ht
    have hduh := exec.modalTail_duh_eq D t ht
    dsimp only at hduh
    rw [hduh]
    refine norm_modalTail_duh_le hdecay' hlam_lt hβ.le _
      (fun s hs ↦ exec.intervalIntegrable_stackErrorC hs) (fun s hs ↦ ?_) ht
    have hnorm_eq :
        ‖(toLp 2 fun p : Fin N × Fin n ↦ ((exec.error s p.1).ofLp p.2 : ℂ) :
          EuclideanSpace ℂ (Fin N × Fin n))‖ =
          ‖stackEuclidean (exec.error s)‖ := by
      have hvec :
          (toLp 2 fun p : Fin N × Fin n ↦ ((exec.error s p.1).ofLp p.2 : ℂ) :
            EuclideanSpace ℂ (Fin N × Fin n)) =
          toLp 2 fun p : Fin N × Fin n ↦ ((stackEuclidean (exec.error s)).ofLp p : ℂ) := by
        ext p
        rfl
      rw [hvec]
      exact norm_toLp_complexOfReal (stackEuclidean (exec.error s))
    rw [hnorm_eq]
    exact exec.norm_stackError_le hβ.le hs
  have h_consensus :
      ∀ i j : Fin N, Tendsto (fun t : ℝ ↦ ‖exec.x t i - exec.x t j‖) atTop (𝓝 0) := by
    intro i j
    have hlim_rhs :
        Tendsto (fun t : ℝ ↦
          2 * ‖D.S_L_tail‖ *
            modalDecayBound N β β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 t) atTop (𝓝 0) := by
      simpa using
        (tendsto_modalDecayBound_zero N β β_hat ‖params.B_hat‖ params.x_hat_0
          hlam_hat_pos hlam).const_mul (2 * ‖D.S_L_tail‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · exact Eventually.of_forall fun t ↦ norm_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      calc
        ‖exec.x t i - exec.x t j‖
          ≤ 2 * ‖D.S_L_tail‖ *
              ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x t p.1).ofLp p.2 : ℂ)) :
                EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ :=
            norm_sub_le_two_mul_S_L_tail_modalTail D (exec.x t) i j
        _ ≤ 2 * ‖D.S_L_tail‖ *
              modalDecayBound N β β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 t :=
            mul_le_mul_of_nonneg_left (h_modal_bound t ht) (by positivity)
  have h_err_growth :
      ∀ (i : Fin N) (k : ℕ) (hk : exec.hasEvent i k) (t : ℝ),
        exec.trigTime i k ≤ t →
        ‖matMulVec (NormedSpace.exp ((t - exec.trigTime i k) • A)) (exec.x (exec.trigTime i k) i) -
            exec.x t i‖ ≤
          params.K₃_at (exec.trigTime i k) *
            (Real.exp (‖A‖ * (t - exec.trigTime i k)) -
              Real.exp (-lam_hat * (t - exec.trigTime i k))) *
            Real.exp (-lam * exec.trigTime i k) := by
    intro i k hk t htk_le
    set t_k := exec.trigTime i k
    set δ := t - t_k
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr htk_le
    have htk_nn : 0 ≤ t_k := exec.trigTime_nonneg i hk
    have ht_eq : t_k + δ = t := add_sub_cancel t_k t
    let f (s : ℝ) : EuclideanSpace ℝ (Fin n) :=
      matMulVec (c • (B * feedbackGain B P)) (consensusDiscrepancy G (exec.y s) i)
    have hf_int : IntervalIntegrable f volume 0 t := by
      let clmBF : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (c • (B * feedbackGain B P)).toEuclideanLin.toContinuousLinearMap
      have hint := exec.intervalIntegrable_discrepancy i (htk_nn.trans htk_le)
      exact ⟨clmBF.integrable_comp hint.1, clmBF.integrable_comp hint.2⟩
    have htk_mem : t_k ∈ uIcc 0 t := by
      rw [uIcc_of_le (htk_nn.trans htk_le)]
      exact ⟨htk_nn, htk_le⟩
    have hint_f :
        IntervalIntegrable (fun s : ℝ ↦ matMulVec (NormedSpace.exp ((t - s) • A)) (f s))
          volume t_k t :=
      (intervalIntegrable_exp_sub_mulVec A t hf_int).mono_set (uIcc_subset_uIcc_right htk_mem)
    have hf_bound (s : ℝ) (hs : 0 ≤ s) :
        ‖f s‖ ≤ ‖c • (B * params.F)‖ *
          (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s)) := by
      have hz_le := norm_consensusDiscrepancy_le D (exec.x s) (exec.y s) (exec.error s)
        (fun u ↦ rfl) i
      dsimp only at hz_le
      have hmod_s := h_modal_bound s hs
      have herr_s := exec.norm_stackError_le hβ.le hs
      have hcombine :
          ‖D.thetaMatrix‖ *
              ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x s p.1).ofLp p.2 : ℂ)) :
                EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ +
            ‖laplacianMatrix G‖ * ‖stackEuclidean (exec.error s)‖ ≤
          params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s) := by
        have h1 :
            ‖D.thetaMatrix‖ *
                ‖(toLp 2 (D.modalTail fun p : Fin N × Fin n ↦ ((exec.x s p.1).ofLp p.2 : ℂ)) :
                  EuclideanSpace ℂ (Fin (N - 1) × Fin n))‖ +
              ‖laplacianMatrix G‖ * ‖stackEuclidean (exec.error s)‖ ≤
            ‖D.thetaMatrix‖ *
                modalDecayBound N β β_hat lam_hat lam ‖params.B_hat‖ params.x_hat_0 s +
              ‖laplacianMatrix G‖ * (Real.sqrt N * β * Real.exp (-lam * s)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hmod_s (norm_nonneg _))
            (mul_le_mul_of_nonneg_left herr_s (norm_nonneg _))
        refine h1.trans (le_of_eq ?_)
        dsimp only [UndelayedConsensusParams.K₁, UndelayedConsensusParams.K₂]
        rw [modalDecayBound_def]
        ring
      calc
        ‖f s‖ ≤ ‖c • (B * params.F)‖ * ‖consensusDiscrepancy G (exec.y s) i‖ :=
          norm_matMulVec_le (c • (B * params.F)) _
        _ ≤ ‖c • (B * params.F)‖ *
              (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s)) :=
          mul_le_mul_of_nonneg_left (hz_le.trans hcombine) (norm_nonneg _)
    have hcont_rhs :
        Continuous fun s : ℝ ↦
          Real.exp (‖A‖ * (t - s)) *
            (‖c • (B * params.F)‖ *
              (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s))) := by
      fun_prop
    have hden_pos : 0 < ‖A‖ + lam := add_pos_of_nonneg_of_pos (norm_nonneg A) hlam
    have hden_hat_pos : 0 < ‖A‖ + lam_hat :=
      add_pos_of_nonneg_of_pos (norm_nonneg A) (hlam.trans hlam_lt)
    have hint_eval :
        (∫ s in t_k..t,
          Real.exp (‖A‖ * (t - s)) *
            (‖c • (B * params.F)‖ *
              (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s)))) =
        ‖c • (B * params.F)‖ *
          (params.K₁ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam_hat)) *
              Real.exp (-lam_hat * t_k) +
            params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) / (‖A‖ + lam)) *
              Real.exp (-lam * t_k)) := by
      have hsplit :
          (fun s : ℝ ↦
            Real.exp (‖A‖ * (t - s)) *
              (‖c • (B * params.F)‖ *
                (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s)))) =
          fun s : ℝ ↦
            (‖c • (B * params.F)‖ * params.K₁) *
                (Real.exp (‖A‖ * (t_k + δ - s)) * Real.exp (-lam_hat * s)) +
              (‖c • (B * params.F)‖ * params.K₂) *
                (Real.exp (‖A‖ * (t_k + δ - s)) * Real.exp (-lam * s)) := by
        ext s
        rw [ht_eq]
        ring
      rw [hsplit, ← ht_eq]
      have hc1 : Continuous fun s : ℝ ↦
          (‖c • (B * params.F)‖ * params.K₁) *
            (Real.exp (‖A‖ * (t_k + δ - s)) * Real.exp (-lam_hat * s)) := by fun_prop
      have hc2 : Continuous fun s : ℝ ↦
          (‖c • (B * params.F)‖ * params.K₂) *
            (Real.exp (‖A‖ * (t_k + δ - s)) * Real.exp (-lam * s)) := by fun_prop
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_norm_mul_exp_neg (a := ‖A‖) (μ := lam_hat) (t₀ := t_k) (τ := δ)
          hden_hat_pos.ne',
        integral_exp_norm_mul_exp_neg (a := ‖A‖) (μ := lam) (t₀ := t_k) (τ := δ) hden_pos.ne']
      ring
    have hexp_δ_le :
        Real.exp (‖A‖ * δ) - Real.exp (-lam * δ) ≤
          Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ) := by
      have h1 : Real.exp (-lam_hat * δ) ≤ Real.exp (-lam * δ) := by
        rw [Real.exp_le_exp]
        nlinarith
      linarith
    have hK₂_nn : 0 ≤ params.K₂ := params.K₂_nonneg hβ.le hβ_hat_pos.le hlam_lt
    have h_upper :
        ‖c • (B * params.F)‖ *
            (params.K₁ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam_hat)) *
                Real.exp (-lam_hat * t_k) +
              params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) / (‖A‖ + lam)) *
                Real.exp (-lam * t_k)) ≤
          params.K₃_at t_k *
            (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam * t_k) := by
      have hterm2 :
          params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) / (‖A‖ + lam)) *
              Real.exp (-lam * t_k) ≤
            params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam)) *
              Real.exp (-lam * t_k) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hexp_δ_le hden_pos.le) hK₂_nn
      have hfactor :
          ‖c • (B * params.F)‖ *
              (params.K₁ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam_hat)) *
                  Real.exp (-lam_hat * t_k) +
                params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam)) *
                  Real.exp (-lam * t_k)) =
            params.K₃_at t_k *
              (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam * t_k) := by
        have hexp_split : Real.exp (-lam_hat * t_k) =
            Real.exp ((lam - lam_hat) * t_k) * Real.exp (-lam * t_k) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [UndelayedConsensusParams.K₃_at]
        rw [hexp_split]
        ring
      calc
        ‖c • (B * params.F)‖ *
            (params.K₁ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam_hat)) *
                Real.exp (-lam_hat * t_k) +
              params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) / (‖A‖ + lam)) *
                Real.exp (-lam * t_k))
          ≤ ‖c • (B * params.F)‖ *
              (params.K₁ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam_hat)) *
                  Real.exp (-lam_hat * t_k) +
                params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam)) *
                  Real.exp (-lam * t_k)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hterm2 _) (norm_nonneg _)
        _ = params.K₃_at t_k *
              (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam * t_k) := hfactor
    calc
      ‖matMulVec (NormedSpace.exp ((t - t_k) • A)) (exec.x t_k i) - exec.x t i‖
        = ‖-(∫ s in t_k..t, matMulVec (NormedSpace.exp ((t - s) • A)) (f s))‖ := by
            rw [exec.exp_sub_mulVec_sub_x_eq_neg_integral i htk_nn htk_le]
      _ = ‖∫ s in t_k..t, matMulVec (NormedSpace.exp ((t - s) • A)) (f s)‖ := norm_neg _
      _ ≤ ∫ s in t_k..t, ‖matMulVec (NormedSpace.exp ((t - s) • A)) (f s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm htk_le
      _ ≤ ∫ s in t_k..t,
            Real.exp (‖A‖ * (t - s)) *
              (‖c • (B * params.F)‖ *
                (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s))) := by
            refine intervalIntegral.integral_mono_on htk_le hint_f.norm
              (hcont_rhs.intervalIntegrable _ _) fun s hs ↦ ?_
            calc
              ‖matMulVec (NormedSpace.exp ((t - s) • A)) (f s)‖
                ≤ ‖NormedSpace.exp ((t - s) • A)‖ * ‖f s‖ := norm_matMulVec_le _ _
              _ ≤ Real.exp ((t - s) * ‖A‖) * ‖f s‖ :=
                  mul_le_mul_of_nonneg_right (norm_exp_smul_le_of_nonneg A (sub_nonneg.mpr hs.2))
                    (norm_nonneg _)
              _ = Real.exp (‖A‖ * (t - s)) * ‖f s‖ := by ring_nf
              _ ≤ Real.exp (‖A‖ * (t - s)) *
                    (‖c • (B * params.F)‖ *
                      (params.K₁ * Real.exp (-lam_hat * s) + params.K₂ * Real.exp (-lam * s))) :=
                  mul_le_mul_of_nonneg_left (hf_bound s (htk_nn.trans hs.1)) (Real.exp_pos _).le
      _ = ‖c • (B * params.F)‖ *
            (params.K₁ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) / (‖A‖ + lam_hat)) *
                Real.exp (-lam_hat * t_k) +
              params.K₂ * ((Real.exp (‖A‖ * δ) - Real.exp (-lam * δ)) / (‖A‖ + lam)) *
                Real.exp (-lam * t_k)) := hint_eval
      _ ≤ params.K₃_at t_k *
            (Real.exp (‖A‖ * δ) - Real.exp (-lam_hat * δ)) * Real.exp (-lam * t_k) := h_upper
  have h_dwell_at :
      ∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
        0 < params.τ_at (exec.trigTime i k) ∧
          params.τ_at (exec.trigTime i k) ≤ exec.trigTime i (k + 1) - exec.trigTime i k := by
    intro i k hk1
    have hk : exec.hasEvent i k := exec.hasEvent_mono i k hk1
    set t_k := exec.trigTime i k
    set t_k1 := exec.trigTime i (k + 1)
    set δ := t_k1 - t_k
    have htk_nn : 0 ≤ t_k := exec.trigTime_nonneg i hk
    have hδ_pos : 0 < δ := sub_pos.mpr (exec.trigTime_strictMono i k hk1)
    have hK₃_nn := params.K₃_at_nonneg hβ.le hβ_hat_pos.le hx0_nn hlam hlam_lt htk_nn
    have htrig := exec.trigger_at_threshold i k hk1
    have hgrowth := h_err_growth i k hk t_k1 (exec.trigTime_strictMono i k hk1).le
    have hK₃_pos : 0 < params.K₃_at t_k := by
      refine lt_of_le_of_ne hK₃_nn fun h0 ↦ ?_
      rw [← h0, zero_mul, zero_mul] at hgrowth
      have hpos_rhs : 0 < β * Real.exp (-lam * t_k1) := mul_pos hβ (Real.exp_pos _)
      linarith [norm_nonneg (matMulVec (NormedSpace.exp ((t_k1 - t_k) • A)) (exec.x t_k i) -
        exec.x t_k1 i)]
    refine ⟨tauLowerBound_pos (norm_nonneg A) hlam_hat_pos hβ hK₃_pos, ?_⟩
    by_contra hlt_τ
    push Not at hlt_τ
    have hstrict := lt_threshold_of_lt_tauLowerBound (norm_nonneg A) hlam_hat_pos hlam_lt hβ
      hK₃_nn hδ_pos.le (Or.inr hlt_τ)
    have hstrict_tk := mul_lt_mul_of_pos_right hstrict (Real.exp_pos (-lam * t_k))
    have hrhs_eq :
        β * Real.exp (-lam * δ) * Real.exp (-lam * t_k) = β * Real.exp (-lam * t_k1) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [δ]
      ring
    linarith [htrig, hgrowth, hstrict_tk, hrhs_eq]
  have h_uniform :
      0 < ‖c • (B * feedbackGain B P)‖ →
        0 < params.τ_min ∧
          (∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
            params.τ_min ≤ exec.trigTime i (k + 1) - exec.trigTime i k) ∧
          (∀ i : Fin N, (∀ k : ℕ, exec.hasEvent i k) →
            Tendsto (exec.trigTime i) atTop atTop) := by
    intro hBF_pos
    have hK₃_up_pos : 0 < params.K₃_upper :=
      params.K₃_upper_pos hG hN hBF_pos hβ hβ_hat_pos.le hlam hlam_lt
    have hτ_min_pos : 0 < params.τ_min := params.τ_min_pos hK₃_up_pos hlam_hat_pos hβ
    have h_step_min : ∀ (i : Fin N) (k : ℕ), exec.hasEvent i (k + 1) →
        params.τ_min ≤ exec.trigTime i (k + 1) - exec.trigTime i k := by
      intro i k hk1
      have hk := exec.hasEvent_mono i k hk1
      have htk_nn := exec.trigTime_nonneg i hk
      have hK₃_nn := params.K₃_at_nonneg hβ.le hβ_hat_pos.le hx0_nn hlam hlam_lt htk_nn
      have htrig := exec.trigger_at_threshold i k hk1
      have hgrowth := h_err_growth i k hk (exec.trigTime i (k + 1))
        (exec.trigTime_strictMono i k hk1).le
      have hK₃_pos : 0 < params.K₃_at (exec.trigTime i k) := by
        refine lt_of_le_of_ne hK₃_nn fun h0 ↦ ?_
        rw [← h0, zero_mul, zero_mul] at hgrowth
        have hpos_rhs : 0 < β * Real.exp (-lam * exec.trigTime i (k + 1)) :=
          mul_pos hβ (Real.exp_pos _)
        linarith [norm_nonneg (matMulVec
          (NormedSpace.exp ((exec.trigTime i (k + 1) - exec.trigTime i k) • A))
          (exec.x (exec.trigTime i k) i) - exec.x (exec.trigTime i (k + 1)) i)]
      exact (params.τ_min_le_τ_at hlam_hat_pos hβ hK₃_pos
        (params.K₃_at_le_K₃_upper hlam hlam_lt htk_nn)).trans (h_dwell_at i k hk1).2
    refine ⟨hτ_min_pos, h_step_min, fun i hall ↦ ?_⟩
    have hlinear (k : ℕ) : (k : ℝ) * params.τ_min ≤ exec.trigTime i k := by
      induction k with
      | zero => simp [exec.trigTime_zero i]
      | succ m ih =>
        have hstep := h_step_min i m (hall (m + 1))
        push_cast
        linarith
    refine tendsto_atTop_mono hlinear ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hτ_min_pos
  exact ⟨hHurwitz, h_modal_bound, h_consensus, h_dwell_at, h_uniform⟩

/-! ### 3. Remarks 1–4 (`arXiv:1502.03500v1`, Section III, lines 353–368) -/

/-- **Remark 1 (`arXiv:1502.03500v1`, lines 353–355)**:
Heterogeneous per-agent thresholds `β_i > 0`, `0 < λ_i < \hat{λ}` reduce to Theorem 1 via
`β = max_i β_i` and `λ = min_i λ_i`. -/
theorem remark_1_heterogeneous_thresholds {N : ℕ} (hN : 1 ≤ N)
    {β_i lam_i : Fin N → ℝ} {lam_hat : ℝ}
    (hβ_pos : ∀ i : Fin N, 0 < β_i i)
    (hlam_pos : ∀ i : Fin N, 0 < lam_i i)
    (hlam_lt : ∀ i : Fin N, lam_i i < lam_hat) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
    let β : ℝ := Finset.univ.sup' hne β_i
    let lam : ℝ := Finset.univ.inf' hne lam_i
    0 < β ∧ 0 < lam ∧ lam < lam_hat ∧
      ∀ (i : Fin N) (t : ℝ), 0 ≤ t →
        β_i i * Real.exp (-lam_i i * t) ≤ β * Real.exp (-lam * t) := by
  intro hne β lam
  let i₀ : Fin N := ⟨0, hN⟩
  have hβ_gt : 0 < β :=
    lt_of_lt_of_le (hβ_pos i₀) (Finset.le_sup' (f := β_i) (Finset.mem_univ i₀))
  have hlam_gt : 0 < lam :=
    (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hlam_pos i
  have hlam_lt' : lam < lam_hat :=
    lt_of_le_of_lt (Finset.inf'_le (f := lam_i) (Finset.mem_univ i₀)) (hlam_lt i₀)
  refine ⟨hβ_gt, hlam_gt, hlam_lt', fun i t ht ↦ ?_⟩
  have hβ_le : β_i i ≤ β := Finset.le_sup' (f := β_i) (Finset.mem_univ i)
  have hlam_ge : lam ≤ lam_i i := Finset.inf'_le (f := lam_i) (Finset.mem_univ i)
  have hexp_le : Real.exp (-lam_i i * t) ≤ Real.exp (-lam * t) := by
    rw [Real.exp_le_exp]
    nlinarith
  exact mul_le_mul hβ_le hexp_le (Real.exp_pos _).le hβ_gt.le

/-- **Remark 2 (`arXiv:1502.03500v1`, lines 357–360)**:
When `\hat{λ} < λ` and `0 < K₁`, `0 < \|c B F\|`, `K₃(t_k) → ∞` and `τ(t_k) → 0` as `t_k → ∞`. -/
theorem remark_2_zeno_collapse_of_fast_threshold {N n m : ℕ} {G : Digraph (Fin N)}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {c β lam : ℝ}
    {D : LaplacianJordanDecomposition G} {β_hat lam_hat : ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (params : UndelayedConsensusParams G A B P c β lam D β_hat lam_hat x₀)
    (hlam_fast : lam_hat < lam) (hlam_hat_pos : 0 < lam_hat)
    (hBF_pos : 0 < ‖c • (B * params.F)‖) (hK₁_pos : 0 < params.K₁) :
    Tendsto params.K₃_at atTop atTop ∧
      Tendsto params.τ_at atTop (𝓝 0) := by
  have hexp_atTop : Tendsto (fun t_k : ℝ ↦ Real.exp ((lam - lam_hat) * t_k)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hlam_fast))
  have hden_hat_pos : 0 < ‖A‖ + lam_hat := add_pos_of_nonneg_of_pos (norm_nonneg A) hlam_hat_pos
  have hK₃_atTop : Tendsto params.K₃_at atTop atTop := by
    unfold UndelayedConsensusParams.K₃_at
    have hmul : Tendsto (fun t_k : ℝ ↦ params.K₁ * Real.exp ((lam - lam_hat) * t_k)) atTop atTop :=
      hexp_atTop.const_mul_atTop hK₁_pos
    have hdiv : Tendsto (fun t_k : ℝ ↦
        params.K₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat)) atTop atTop :=
      hmul.atTop_div_const hden_hat_pos
    have hadd : Tendsto (fun t_k : ℝ ↦
        params.K₁ * Real.exp ((lam - lam_hat) * t_k) / (‖A‖ + lam_hat) +
          params.K₂ / (‖A‖ + lam)) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (params.K₂ / (‖A‖ + lam)) hdiv
    exact hadd.const_mul_atTop hBF_pos
  have hratio_zero : Tendsto (fun t_k : ℝ ↦ β / params.K₃_at t_k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hK₃_atTop
  have h1_ratio : Tendsto (fun t_k : ℝ ↦ 1 + β / params.K₃_at t_k) atTop (𝓝 1) := by
    simpa using hratio_zero.const_add (1 : ℝ)
  have hlog_zero : Tendsto (fun t_k : ℝ ↦ Real.log (1 + β / params.K₃_at t_k)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1_ratio
  have hτ_zero : Tendsto params.τ_at atTop (𝓝 0) := by
    unfold UndelayedConsensusParams.τ_at
    simp_rw [tauLowerBound_def]
    simpa using hlog_zero.div_const (‖A‖ + lam_hat)
  exact ⟨hK₃_atTop, hτ_zero⟩

/-- **Remarks 3 and 4 (`arXiv:1502.03500v1`, lines 361–368)**:
Increasing `β` or decreasing `λ` (`λ₁ ≤ λ₂`) increases `τ(t_k)` (`K₃₂ ≤ K₃₁`), while increasing `β`
relaxes `modalDecayBound` and increasing `λ` accelerates the asymptotic exponential factor
`exp(-λ t)` and decreases `modalDecayBound` for every `t ≥ 0`. -/
theorem remark_3_and_4_convergence_rate_tradeoff {N : ℕ}
    {norm_A lam_hat β₁ β₂ lam₁ lam₂ K₃₁ K₃₂ β_hat norm_B_hat x_hat_0 t : ℝ}
    (hA : 0 ≤ norm_A) (hlam_hat : 0 < lam_hat)
    (hβ₁ : 0 < β₁) (hβ_le : β₁ ≤ β₂)
    (hlam_le : lam₁ ≤ lam₂) (hlam₂_lt : lam₂ < lam_hat)
    (hK₃₂ : 0 < K₃₂) (hK₃_le : K₃₂ ≤ K₃₁)
    (hβ_hat : 0 ≤ β_hat) (hB : 0 ≤ norm_B_hat) (ht : 0 ≤ t) :
    (tauLowerBound norm_A lam_hat β₁ K₃₁ ≤ tauLowerBound norm_A lam_hat β₂ K₃₂ ∧
      modalDecayBound N β₁ β_hat lam_hat lam₁ norm_B_hat x_hat_0 t ≤
        modalDecayBound N β₂ β_hat lam_hat lam₁ norm_B_hat x_hat_0 t) ∧
    (tauLowerBound norm_A lam_hat β₁ K₃₁ ≤ tauLowerBound norm_A lam_hat β₁ K₃₂ ∧
      Real.exp (-lam₂ * t) ≤ Real.exp (-lam₁ * t) ∧
      modalDecayBound N β₁ β_hat lam_hat lam₂ norm_B_hat x_hat_0 t ≤
        modalDecayBound N β₁ β_hat lam_hat lam₁ norm_B_hat x_hat_0 t) := by
  have hden_hat : 0 < norm_A + lam_hat := add_pos_of_nonneg_of_pos hA hlam_hat
  have hK₃₁ : 0 < K₃₁ := lt_of_lt_of_le hK₃₂ hK₃_le
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ_le
  have hlam₁_lt : lam₁ < lam_hat := lt_of_le_of_lt hlam_le hlam₂_lt
  have hden₁ : 0 < lam_hat - lam₁ := sub_pos.mpr hlam₁_lt
  have hden₂ : 0 < lam_hat - lam₂ := sub_pos.mpr hlam₂_lt
  have ht_tradeoff :
      (lam_hat - lam₁) * (Real.exp (-lam₂ * t) - Real.exp (-lam_hat * t)) ≤
        (lam_hat - lam₂) * (Real.exp (-lam₁ * t) - Real.exp (-lam_hat * t)) := by
    have hconv := convexOn_exp.2 (Set.mem_univ (-lam₁ * t)) (Set.mem_univ (-lam_hat * t))
      (div_nonneg hden₂.le hden₁.le) (div_nonneg (sub_nonneg.mpr hlam_le) hden₁.le)
      (by field_simp [hden₁.ne']; ring)
    have harg : ((lam_hat - lam₂) / (lam_hat - lam₁)) • (-lam₁ * t) +
        ((lam₂ - lam₁) / (lam_hat - lam₁)) • (-lam_hat * t) = -lam₂ * t := by
      simp only [smul_eq_mul]
      field_simp [hden₁.ne']
      ring
    rw [harg] at hconv
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hden₁.le
    have h1 : (lam_hat - lam₁) * ((lam_hat - lam₂) / (lam_hat - lam₁) * Real.exp (-lam₁ * t) +
        (lam₂ - lam₁) / (lam_hat - lam₁) * Real.exp (-lam_hat * t)) =
        (lam_hat - lam₂) * Real.exp (-lam₁ * t) + (lam₂ - lam₁) * Real.exp (-lam_hat * t) := by
      field_simp [hden₁.ne']
    linarith
  have hdiff₁_nn : 0 ≤ Real.exp (-lam₁ * t) - Real.exp (-lam_hat * t) := by
    rw [sub_nonneg, Real.exp_le_exp]
    nlinarith
  have hbase_nn : 0 < 1 + β₁ / K₃₁ := by linarith [div_pos hβ₁ hK₃₁]
  let head := β_hat * x_hat_0 * Real.exp (-lam_hat * t)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [tauLowerBound_def, tauLowerBound_def]
    refine div_le_div_of_nonneg_right (Real.log_le_log hbase_nn ?_) hden_hat.le
    linarith [div_le_div₀ hβ₂.le hβ_le hK₃₂ hK₃_le]
  · rw [modalDecayBound_def, modalDecayBound_def]
    refine add_le_add_right ?_ head
    refine mul_le_mul_of_nonneg_right ?_ hdiff₁_nn
    exact div_le_div_of_nonneg_right (by gcongr) hden₁.le
  · rw [tauLowerBound_def, tauLowerBound_def]
    refine div_le_div_of_nonneg_right (Real.log_le_log hbase_nn ?_) hden_hat.le
    linarith [div_le_div_of_nonneg_left hβ₁.le hK₃₂ hK₃_le]
  · rw [Real.exp_le_exp]
    nlinarith
  · rw [modalDecayBound_def, modalDecayBound_def]
    refine add_le_add_right ?_ head
    have hnum : 0 ≤ Real.sqrt N * β₁ * β_hat * norm_B_hat := by positivity
    calc
      Real.sqrt N * β₁ * β_hat * norm_B_hat / (lam_hat - lam₂) *
          (Real.exp (-lam₂ * t) - Real.exp (-lam_hat * t)) =
        Real.sqrt N * β₁ * β_hat * norm_B_hat *
          (Real.exp (-lam₂ * t) - Real.exp (-lam_hat * t)) / (lam_hat - lam₂) := by ring
      _ ≤ Real.sqrt N * β₁ * β_hat * norm_B_hat *
          (Real.exp (-lam₁ * t) - Real.exp (-lam_hat * t)) / (lam_hat - lam₁) := by
        rw [div_le_div_iff₀ hden₂ hden₁]
        have hmul := mul_le_mul_of_nonneg_left ht_tradeoff hnum
        linarith
      _ = Real.sqrt N * β₁ * β_hat * norm_B_hat / (lam_hat - lam₁) *
          (Real.exp (-lam₁ * t) - Real.exp (-lam_hat * t)) := by ring

end Theorem1

end Papers.arxiv_1502_03500
