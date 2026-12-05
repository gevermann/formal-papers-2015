module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1506_07955.FakeAckAttack
public import Papers.arxiv_1506_07955.OfflineSchedule
public import Papers.arxiv_1506_07955.OnlineSchedule
public import Papers.arxiv_1506_07955.SystemModel

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Extreme-Case Attack Bounds, Performance Sandwich, Scalar Benchmark, and Note Witnesses

Formalization of the extreme-budget performance analysis under periodic fake-acknowledgment
attacks ($\beta = 1$ worst-case all-low-power bound and $\beta = 0$ unattacked online
specialization), the sharp spectral-radius stability characterization
$\rho(A)^2 (1 - \lambda) < 1$, the performance sandwich inequality
$J(\theta_{\mathrm{on}}) = J(\tilde{\theta}_{\mathrm{on}})_{\min} \le J(\theta_{\mathrm{off}}^\star)
\le J(\tilde{\theta}_{\mathrm{on}})_{\max}$, instantiation and regime crossover on the Section V
scalar benchmark system, and genuine-carrier witnesses supporting the formalization notes.

## Main declarations

- Worst-case ($\beta = 1$) bound and sharp spectral stability: `allLowCostSeries`,
  `allLowCostSeries_def`, `maxAttackExpectedTraceCost`, `maxAttackExpectedTraceCost_def`,
  `summable_allLowCostSeries_of_opNorm_sq_lt`,
  `summable_allLowCostSeries_of_forall_mem_spectrum_sq_lt`,
  `summable_allLowCostSeries_of_spectralRadius_sq_lt`,
  `summable_allLowCostSeries_iff_forall_mem_spectrum_sq_lt`,
  `summable_allLowCostSeries_iff_spectralRadius_sq_lt`, `tendsto_expectedErrorCov_allLow`,
  `offlineBlockTraceSum_le_mul_maxAttack`, `offlineOptimalTraceCost_le_maxAttackExpectedTraceCost`.
- Zero-budget ($\beta = 0$) and sandwich inequality: `minAttackExpectedTraceCost`,
  `minAttackExpectedTraceCost_def`, `attackedExpectedTraceCost_zero_budget`,
  `offlineClosedFormCost_eq_offlineOptimalTraceCost`, `attack_performance_sandwich`.
- Section V scalar benchmark ($A = 1.2, C = 0.7, Q = R = 0.8, \lambda = 0.5, z_0 = 2$): `simA`,
  `simC`, `simQ`, `simR`, `simPbarVal`, `simPbar`, `isSteadyStateCov_sim`,
  `optimalOfflineSchedule_sim`, `sim_energy_budget_match`, `sim_online_lt_offline`,
  `sim_cost_numerical_bounds`, `sim_attack_unichain_low`, `sim_attack_unichain_high`,
  `sim_attack_low_lt_offline`, `sim_offline_lt_attack_high`.
- Formalization note witnesses: `erratum_lemma_2_1_counterexample`,
  `erratum_thm_3_1_swapped_counts`, `erratum_thm_3_3_mu_factor`,
  `erratum_alg_1_counter_guard`, `erratum_stability_spectral_radius`,
  `attackedExpectedTraceCost_nonmonotone_in_budget`.

## Source correspondence

- `fake_ACK_attack.tex` (`arXiv:1506.07955v1`), Section IV-C (all-low stability condition on
  line 499, Eq. (14), Eq. (15), and unnumbered performance sandwich display) and Section V
  (scalar benchmark parameters and Figures 5–6).

## Formalization Notes

- Documents and verifies seven points in `arXiv:1506.07955v1`: (1) Lemma 2.1 (and downstream
  Theorem 3.4 and `attack_performance_sandwich`) require nonsingular $A$ for strict trace
  monotonicity; (2) Theorem 3.1 swaps $m$ and $n$ on block types $(1, 0^{s_0+1})$ and
  $(1, 0^{s_0})$; (3) Theorem 3.3 writes $\mu$ in place of $1 - \mu$ on the $(z_0 + 1)$-step
  terms; (4) Algorithm 1 writes `counter ≤ r` instead of `counter < r`; (5) Eq. (12) places the
  $\lambda$ transition of state $(2, 0)$ in row $(0, 0)$ instead of $(0, 1)$; (6) stability of
  the all-low-power series holds iff $\rho(A)^2 (1 - \lambda) < 1$ rather than
  $\rho(A)(1 - \lambda) < 1$; and (7) Section IV-C's informal continuous-$\beta$ switching-threshold
  discussion is scoped out as numerical heuristic / future work because Algorithm 1's stationary
  cost depends on the burst pair $(r, t)$ rather than $\beta = r/t$ alone
  (`attackedExpectedTraceCost_nonmonotone_in_budget`), while the Section V regime crossover between
  $\beta = 1/5$ and $\beta = 2/3$ is verified directly (`sim_attack_low_lt_offline`,
  `sim_offline_lt_attack_high`).
-/

public section

namespace Papers.arxiv_1506_07955

open Filter Matrix ProbabilityTheory Topology

/-! ### Section IV-C: Worst-Case ($\beta = 1$) All-Low-Power Bound -/

section WorstCaseAttack

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- The $i$-th term $\lambda (1 - \lambda)^i \mathrm{Tr}(h^i(\overline{P}))$ in the worst-case
($\beta = 1$) all-low-power estimation error covariance trace series. -/
def allLowCostSeries (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (i : ℕ) : ℝ :=
  lam * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace

/-- Definitional unfolding of `allLowCostSeries`. -/
lemma allLowCostSeries_def (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (i : ℕ) :
    allLowCostSeries A Q Pbar lam i =
      lam * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace := by
  delta allLowCostSeries; rfl

/-- Worst-case ($\beta = 1$) expected estimation error covariance trace cost
$J(\tilde{\theta}_{\mathrm{on}})_{\max} = \sum_{i=0}^{\infty} \lambda (1 - \lambda)^i
\mathrm{Tr}(h^i(\overline{P}))$. -/
noncomputable def maxAttackExpectedTraceCost (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) : ℝ :=
  ∑' i : ℕ, allLowCostSeries A Q Pbar lam i

/-- Definitional unfolding of `maxAttackExpectedTraceCost`. -/
lemma maxAttackExpectedTraceCost_def (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) :
    maxAttackExpectedTraceCost A Q Pbar lam =
      ∑' i : ℕ, allLowCostSeries A Q Pbar lam i := by
  delta maxAttackExpectedTraceCost; rfl

private lemma lyapunovOp_iter_eq (A Q Pbar : Matrix nx nx ℝ) (i : ℕ) :
    (lyapunovOp A Q)^[i] Pbar =
      A ^ i * Pbar * (Aᵀ) ^ i + ∑ j ∈ Finset.range i, A ^ j * Q * (Aᵀ) ^ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, lyapunovOp_def, Finset.sum_range_succ',
      pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul, add_assoc]
    congr 1
    · rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]

private lemma mem_spectrum_smul_of_pos {A : Matrix nx nx ℝ} {s : ℝ} (hs : 0 < s) {ν : ℂ} :
    ν ∈ spectrum ℂ ((s • A).map Complex.ofRealHom) ↔
      ((s : ℂ)⁻¹ * ν) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmap : (s • A).map Complex.ofRealHom = (s : ℂ) • (A.map Complex.ofRealHom) := by
    ext i j; simp
  rw [hmap, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv, hAv⟩
    refine ⟨v, hv, ?_⟩
    have h1 : (s : ℂ) • ((A.map Complex.ofRealHom) *ᵥ v) = ν • v := by
      rwa [Matrix.smul_mulVec] at hAv
    have h2 := congrArg (fun w : nx → ℂ ↦ (s : ℂ)⁻¹ • w) h1
    rw [smul_smul, inv_mul_cancel₀ hsC, one_smul, smul_smul] at h2
    exact h2
  · rintro ⟨v, hv, hAv⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.smul_mulVec, hAv, smul_smul, mul_inv_cancel_left₀ hsC]

private lemma isSchurStable_sqrt_smul_iff {A : Matrix nx nx ℝ} {lam : ℝ} (hlam1 : lam < 1) :
    (Real.sqrt (1 - lam) • A).IsSchurStable ↔
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ^ 2 * (1 - lam) < 1 := by
  set s : ℝ := Real.sqrt (1 - lam)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlam1)
  have hs2 : s ^ 2 = 1 - lam := Real.sq_sqrt (sub_nonneg.mpr hlam1.le)
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  constructor
  · intro h μ hμ
    have hmem : ((s : ℂ) * μ) ∈ spectrum ℂ ((s • A).map Complex.ofRealHom) := by
      rw [mem_spectrum_smul_of_pos hs, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
      exact hμ
    have hlt : ‖(s : ℂ) * μ‖ < 1 := h _ hmem
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hlt
    have hsq : (s * ‖μ‖) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hlt (mul_nonneg hs.le (norm_nonneg μ)) (by norm_num)
    nlinarith [hs2]
  · intro h ν hν
    have hμ : ((s : ℂ)⁻¹ * ν) ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
      (mem_spectrum_smul_of_pos hs).mp hν
    have hlt := h _ hμ
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow,
      inv_pow, hs2, mul_comm (1 - lam)⁻¹, mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hlam1).ne',
      mul_one] at hlt
    nlinarith [norm_nonneg ν]

private lemma spectralRadius_sq_lt_iff_forall_mem_spectrum [Nonempty nx] (A : Matrix nx nx ℝ)
    {lam : ℝ} (hlam1 : lam < 1) :
    (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal ^ 2 * (1 - lam) < 1 ↔
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ^ 2 * (1 - lam) < 1 := by
  open scoped Matrix.Norms.L2Operator in
  let Aℂ : Matrix nx nx ℂ := A.map Complex.ofRealHom
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  set r : NNReal := ⟨(Real.sqrt (1 - lam))⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _)⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := inv_pos.mpr (Real.sqrt_pos.mpr h1lam)
  have hr_sq : ((r : ℝ) ^ 2) * (1 - lam) = 1 := by
    change ((Real.sqrt (1 - lam))⁻¹) ^ 2 * (1 - lam) = 1
    rw [inv_pow, Real.sq_sqrt h1lam.le, inv_mul_cancel₀ h1lam.ne']
  have hfin : spectralRadius ℂ Aℂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm Aℂ)
  have hsq_iff : ∀ x : ℝ, 0 ≤ x → (x ^ 2 * (1 - lam) < 1 ↔ x < (r : ℝ)) := fun x hx ↦ by
    have h : x ^ 2 * (1 - lam) < (r : ℝ) ^ 2 * (1 - lam) ↔ x < (r : ℝ) := by
      rw [mul_lt_mul_iff_left₀ h1lam]
      exact ⟨lt_of_pow_lt_pow_left₀ 2 hr_pos.le, fun h ↦ pow_lt_pow_left₀ h hx (by norm_num)⟩
    rwa [hr_sq] at h
  rw [hsq_iff _ ENNReal.toReal_nonneg]
  constructor
  · intro hlt μ hμ
    rw [hsq_iff _ (norm_nonneg μ)]
    have hlt_enn : spectralRadius ℂ Aℂ < (r : ENNReal) := by
      rw [← ENNReal.ofReal_toReal hfin, show (r : ENNReal) = ENNReal.ofReal (r : ℝ) from
        (ENNReal.ofReal_coe_nnreal).symm]
      exact ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hlt
    by_contra! hge
    have hle_enn : (r : ENNReal) ≤ (‖μ‖₊ : ENNReal) := by exact_mod_cast hge
    exact hμ (spectrum.mem_resolventSet_of_spectralRadius_lt (hlt_enn.trans_le hle_enn))
  · intro hall
    have hlt_enn : spectralRadius ℂ Aℂ < (r : ENNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt Aℂ fun μ hμ ↦ by
        exact_mod_cast (hsq_iff _ (norm_nonneg μ)).mp (hall μ hμ)
    have hlt_real := ENNReal.toReal_strict_mono ENNReal.coe_ne_top hlt_enn
    simpa using hlt_real

/-- **Sharp spectral sufficiency for all-low-power stability (Section IV-C, line 499)**:
if every complex eigenvalue $\mu$ of $A$ satisfies $|\mu|^2 (1 - \lambda) < 1$ (equivalently
$\rho(A)^2 (1 - \lambda) < 1$), then `allLowCostSeries A Q Pbar lam` is summable for arbitrary
`Q` and `Pbar`. -/
theorem summable_allLowCostSeries_of_forall_mem_spectrum_sq_lt (A Q Pbar : Matrix nx nx ℝ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ^ 2 * (1 - lam) < 1) :
    Summable (allLowCostSeries A Q Pbar lam) := by
  set s : ℝ := Real.sqrt (1 - lam)
  have hs2 : s ^ 2 = 1 - lam := Real.sq_sqrt (sub_nonneg.mpr hlam1.le)
  set M : Matrix nx nx ℝ := s • A
  have hM : M.IsSchurStable := (isSchurStable_sqrt_smul_iff hlam1).mpr hspec
  have hMT : Mᵀ.IsSchurStable := hM.transpose
  have hscale (X : Matrix nx nx ℝ) (k : ℕ) :
      ((Mᵀ)ᵀ ^ k * X * (Mᵀ) ^ k).trace = (1 - lam) ^ k * (A ^ k * X * (Aᵀ) ^ k).trace := by
    rw [Matrix.transpose_transpose]
    have hMk : M ^ k = s ^ k • A ^ k := by simp [M, smul_pow]
    have hMTk : (Mᵀ) ^ k = s ^ k • (Aᵀ) ^ k := by simp [M, Matrix.transpose_smul, smul_pow]
    rw [hMk, hMTk, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, ← mul_pow, ← sq, hs2]
  have htr_summ (X : Matrix nx nx ℝ) :
      Summable (fun k : ℕ ↦ (1 - lam) ^ k * (A ^ k * X * (Aᵀ) ^ k).trace) := by
    have hmat := hMT.summable_steinSeries X
    have htr : Summable (fun k : ℕ ↦ ((Mᵀ)ᵀ ^ k * X * (Mᵀ) ^ k).trace) :=
      (((Matrix.traceLinearMap nx ℝ ℝ).toContinuousLinearMap).summable hmat).congr
        fun _ ↦ by simp
    exact htr.congr fun k ↦ hscale X k
  have hP : Summable (fun i : ℕ ↦ lam * ((1 - lam) ^ i * (A ^ i * Pbar * (Aᵀ) ^ i).trace)) :=
    (htr_summ Pbar).mul_left lam
  let f : ℕ → ℝ := fun j ↦ (1 - lam) ^ j * (A ^ j * Q * (Aᵀ) ^ j).trace
  let g : ℕ → ℝ := fun k ↦ (1 - lam) ^ k
  have hf : Summable f := htr_summ Q
  have hg : Summable g :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hlam1.le) (sub_lt_self 1 hlam0)
  have hconv : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), f j * g (n - j)) :=
    summable_sum_mul_range_of_summable_norm' (hf.norm) hf (hg.norm) hg
  have hQ_succ : Summable (fun n : ℕ ↦
      lam * (1 - lam) ^ (n + 1) * ∑ j ∈ Finset.range (n + 1), (A ^ j * Q * (Aᵀ) ^ j).trace) := by
    refine (hconv.mul_left (lam * (1 - lam))).congr fun n ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (1 - lam) ^ (n + 1) = (1 - lam) * ((1 - lam) ^ j * (1 - lam) ^ (n - j)) := by
      rw [← pow_add, Nat.add_sub_of_le hjle, pow_succ']
    dsimp only [f, g]
    rw [hpow]; ring
  have hQ : Summable (fun i : ℕ ↦
      lam * (1 - lam) ^ i * ∑ j ∈ Finset.range i, (A ^ j * Q * (Aᵀ) ^ j).trace) :=
    (summable_nat_add_iff 1).mp hQ_succ
  refine (hP.add hQ).congr fun i ↦ ?_
  rw [allLowCostSeries_def, lyapunovOp_iter_eq, Matrix.trace_add, Matrix.trace_sum]
  ring

/-- **Sharp spectral-radius sufficiency for all-low-power stability (Section IV-C, line 499)**:
when `[Nonempty nx]` and $\rho(A)^2 (1 - \lambda) < 1$, `allLowCostSeries A Q Pbar lam` is
summable. -/
theorem summable_allLowCostSeries_of_spectralRadius_sq_lt [Nonempty nx]
    (A Q Pbar : Matrix nx nx ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hrho : (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal ^ 2 * (1 - lam) < 1) :
    Summable (allLowCostSeries A Q Pbar lam) :=
  summable_allLowCostSeries_of_forall_mem_spectrum_sq_lt A Q Pbar hlam0 hlam1
    ((spectralRadius_sq_lt_iff_forall_mem_spectrum A hlam1).mp hrho)

/-- Sufficient operator-norm stability criterion $\|A\|_2^2 (1 - \lambda) < 1$ ensuring
summability of the all-low-power trace series. -/
theorem summable_allLowCostSeries_of_opNorm_sq_lt (A Q Pbar : Matrix nx nx ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ^ 2 * (1 - lam) < 1) :
    Summable (allLowCostSeries A Q Pbar lam) := by
  open scoped Matrix.Norms.L2Operator in
  refine summable_allLowCostSeries_of_forall_mem_spectrum_sq_lt A Q Pbar hlam0 hlam1 fun μ hμ ↦ ?_
  obtain ⟨v, hv, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let u : EuclideanSpace ℝ nx := (EuclideanSpace.equiv nx ℝ).symm (fun i ↦ (v i).re)
  let w : EuclideanSpace ℝ nx := (EuclideanSpace.equiv nx ℝ).symm (fun i ↦ (v i).im)
  have hbound (x : EuclideanSpace ℝ nx) :
      ∑ i : nx, (A *ᵥ x) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ i : nx, (x i) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hre (i : nx) : (A *ᵥ u) i = (μ * v i).re := by
    simpa [Matrix.mulVec, dotProduct, u] using congrArg (fun f : nx → ℂ ↦ (f i).re) hAv
  have him (i : nx) : (A *ᵥ w) i = (μ * v i).im := by
    simpa [Matrix.mulVec, dotProduct, w] using congrArg (fun f : nx → ℂ ↦ (f i).im) hAv
  have hsum := add_le_add (hbound u) (hbound w)
  have hlhs : (∑ i : nx, (A *ᵥ u) i ^ 2) + (∑ i : nx, (A *ᵥ w) i ^ 2) =
      ‖μ‖ ^ 2 * ∑ i : nx, ‖v i‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hre i, him i, ← mul_pow, ← norm_mul, Complex.sq_norm, Complex.normSq_apply]; ring
  have hrhs : ‖A‖ ^ 2 * (∑ i : nx, (u i) ^ 2) + ‖A‖ ^ 2 * (∑ i : nx, (w i) ^ 2) =
      ‖A‖ ^ 2 * ∑ i : nx, ‖v i‖ ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]; rfl
  have hV_pos : 0 < ∑ i : nx, ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i₀))
  rw [hlhs, hrhs] at hsum
  have hμA : ‖μ‖ ^ 2 ≤ ‖A‖ ^ 2 := le_of_mul_le_mul_right hsum hV_pos
  nlinarith [sub_pos.mpr hlam1]

private lemma mem_spectrum_transpose {A : Matrix nx nx ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    μ ∈ spectrum ℂ Aᵀ := by
  rw [spectrum.mem_iff] at hμ ⊢
  intro hu
  apply hμ
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  have htr : (algebraMap ℂ (Matrix nx nx ℂ) μ - A)ᵀ = algebraMap ℂ (Matrix nx nx ℂ) μ - Aᵀ := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.transpose_sub, Matrix.transpose_smul]
  rwa [← Matrix.det_transpose, htr]

private lemma transpose_mulVec_ne_zero_of_isControllable {nw : Type*} [Fintype nw]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} (hctrl : Matrix.IsControllable A B)
    {μ : ℂ} {v : nx → ℂ} (hv : v ≠ 0) (hAv : (A.map Complex.ofRealHom)ᵀ *ᵥ v = μ • v) :
    (B.map Complex.ofRealHom)ᵀ *ᵥ v ≠ 0 := by
  intro hBv
  let Aℂ : Matrix nx nx ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix nx nw ℂ := B.map Complex.ofRealHom
  have hpow : ∀ k : ℕ, (Aℂᵀ ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, ← pow_succ]
  have hterm0 : ∀ (k : ℕ) (u : nw → ℝ),
      v ⬝ᵥ (fun i ↦ (((A ^ k * B) *ᵥ u) i : ℂ)) = 0 := by
    intro k u
    have hmap_pow : (A ^ k * B).map Complex.ofRealHom = Aℂ ^ k * Bℂ := by
      have hAk : (A ^ k).map Complex.ofRealHom = Aℂ ^ k := by
        simpa [Aℂ] using map_pow Complex.ofRealHom.mapMatrix A k
      have hmul : (A ^ k * B).map Complex.ofRealHom =
          (A ^ k).map Complex.ofRealHom * B.map Complex.ofRealHom := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmul, hAk]
    have hvec : (fun i ↦ (((A ^ k * B) *ᵥ u) i : ℂ)) =
        (Aℂ ^ k * Bℂ) *ᵥ (fun j ↦ (u j : ℂ)) := by
      rw [← hmap_pow]
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.transpose_pow, ← Matrix.mulVec_mulVec, hpow k, Matrix.mulVec_smul, hBv, smul_zero,
      zero_dotProduct]
  apply hv
  ext i
  obtain ⟨N, u, hu⟩ := (Matrix.isControllable_iff_forall_exists_control_zero.mp hctrl)
    (Pi.single i (1 : ℝ))
  have hsum : (Pi.single i (1 : ℝ) : nx → ℝ) =
      ∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
    rw [← hu, ← Matrix.forcedResponseLinearMap_apply, Matrix.forcedResponseLinearMap_eq_sum]
  have hdot : v ⬝ᵥ (fun a ↦ ((Pi.single i (1 : ℝ) : nx → ℝ) a : ℂ)) = v i := by
    simp [dotProduct, Pi.single_apply, apply_ite Complex.ofReal]
  rw [← hdot, hsum]
  have hcast : (fun a ↦ ((∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k) a : ℂ)) =
      ∑ k ∈ Finset.range N, (fun a ↦ (((A ^ (N - 1 - k) * B) *ᵥ u k) a : ℂ)) := by
    ext a; simp
  rw [hcast, dotProduct_sum]
  exact Finset.sum_eq_zero fun k _ ↦ hterm0 (N - 1 - k) (u k)

/-- **Sharp eigenvalue necessary and sufficient condition for all-low-power stability (Section IV-C,
line 499)**: under controllability of $(A, B)$ with $Q = B B^\top$, $\overline{P} \succeq 0$, and
$0 < \lambda < 1$, `allLowCostSeries A (B * Bᵀ) Pbar lam` is summable if and only if every complex
eigenvalue $\mu$ of $A$ satisfies $|\mu|^2 (1 - \lambda) < 1$. -/
theorem summable_allLowCostSeries_iff_forall_mem_spectrum_sq_lt
    {nw : Type*} [Fintype nw]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hctrl : Matrix.IsControllable A B) (hP : Pbar.PosSemidef)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Summable (allLowCostSeries A (B * Bᵀ) Pbar lam) ↔
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ^ 2 * (1 - lam) < 1 := by
  refine ⟨fun hsumm μ hμ ↦ ?_,
    summable_allLowCostSeries_of_forall_mem_spectrum_sq_lt A (B * Bᵀ) Pbar hlam0 hlam1⟩
  by_contra hnot
  have hge : 1 ≤ ‖μ‖ ^ 2 * (1 - lam) := le_of_not_gt hnot
  let Aℂ : Matrix nx nx ℂ := A.map Complex.ofRealHom
  let Bℂ : Matrix nx nw ℂ := B.map Complex.ofRealHom
  obtain ⟨v, hv, hAv⟩ :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp (mem_spectrum_transpose hμ)
  have hBv : Bℂᵀ *ᵥ v ≠ 0 := transpose_mulVec_ne_zero_of_isControllable hctrl hv hAv
  let V : ℝ := ∑ a : nx, ‖v a‖ ^ 2
  let W : ℝ := ∑ b : nw, ‖(Bℂᵀ *ᵥ v) b‖ ^ 2
  have hV_pos : 0 < V := by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha₀))
      (Finset.single_le_sum (fun a _ ↦ sq_nonneg ‖v a‖) (Finset.mem_univ a₀))
  have hW_pos : 0 < W := by
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hBv
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hb₀))
      (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖(Bℂᵀ *ᵥ v) b‖) (Finset.mem_univ b₀))
  have hpow : ∀ k : ℕ, (Aℂᵀ ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, ← pow_succ]
  have hQ_psd : (B * Bᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have hlow : ∀ k : ℕ,
      lam * (1 - lam) * (W / V) ≤ allLowCostSeries A (B * Bᵀ) Pbar lam (k + 1) := by
    intro k
    let X : Matrix nx nw ℝ := A ^ k * B
    have hX_map : (X.map Complex.ofRealHom)ᵀ *ᵥ v = (μ ^ k) • (Bℂᵀ *ᵥ v) := by
      have hAk : (A ^ k).map Complex.ofRealHom = Aℂ ^ k := by
        simpa [Aℂ] using map_pow Complex.ofRealHom.mapMatrix A k
      have hXm : X.map Complex.ofRealHom = Aℂ ^ k * Bℂ := by
        rw [← hAk]; ext i j; simp [X, Bℂ, Matrix.mul_apply]
      rw [hXm, Matrix.transpose_mul, Matrix.transpose_pow, ← Matrix.mulVec_mulVec, hpow k,
        Matrix.mulVec_smul]
    have hlhs : ∑ b : nw, ‖((X.map Complex.ofRealHom)ᵀ *ᵥ v) b‖ ^ 2 = (‖μ‖ ^ 2) ^ k * W := by
      rw [hX_map]
      calc ∑ b : nw, ‖((μ ^ k) • (Bℂᵀ *ᵥ v)) b‖ ^ 2
        _ = ∑ b : nw, (‖μ‖ ^ 2) ^ k * ‖(Bℂᵀ *ᵥ v) b‖ ^ 2 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul,
              mul_comm k 2]
        _ = (‖μ‖ ^ 2) ^ k * W := by rw [← Finset.mul_sum]
    have hcs : ∀ b : nw,
        ‖((X.map Complex.ofRealHom)ᵀ *ᵥ v) b‖ ^ 2 ≤ (∑ a : nx, X a b ^ 2) * V := by
      intro b
      have htri : ‖((X.map Complex.ofRealHom)ᵀ *ᵥ v) b‖ ≤ ∑ a : nx, |X a b| * ‖v a‖ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
        calc ‖∑ a : nx, (X a b : ℂ) * v a‖
          _ ≤ ∑ a : nx, ‖(X a b : ℂ) * v a‖ := norm_sum_le _ _
          _ = ∑ a : nx, |X a b| * ‖v a‖ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsq1 : ‖((X.map Complex.ofRealHom)ᵀ *ᵥ v) b‖ ^ 2 ≤
          (∑ a : nx, |X a b| * ‖v a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (∑ a : nx, |X a b| * ‖v a‖) ^ 2 ≤ (∑ a : nx, |X a b| ^ 2) * V :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ |X a b|) (fun a ↦ ‖v a‖)
      simpa [sq_abs] using hsq1.trans hsq2
    have htr_XXT : (X * Xᵀ).trace = ∑ b : nw, ∑ a : nx, X a b ^ 2 := by
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.mul_apply, sq]
    have hXXT_ge : (‖μ‖ ^ 2) ^ k * W ≤ (X * Xᵀ).trace * V := by
      rw [← hlhs, htr_XXT, Finset.sum_mul]
      exact Finset.sum_le_sum fun b _ ↦ hcs b
    have hXXT_eq : X * Xᵀ = A ^ k * (B * Bᵀ) * (Aᵀ) ^ k := by
      simp only [X, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]
    have htr_le : (X * Xᵀ).trace ≤ ((lyapunovOp A (B * Bᵀ))^[k + 1] Pbar).trace := by
      rw [lyapunovOp_iter_eq, Matrix.trace_add, Matrix.trace_sum, hXXT_eq]
      have hP_nonneg : 0 ≤ (A ^ (k + 1) * Pbar * (Aᵀ) ^ (k + 1)).trace := by
        rw [← Matrix.transpose_pow]
        exact (hP.mul_mul_conjTranspose_same (A ^ (k + 1))).trace_nonneg
      have hQ_nonneg : ∀ j ∈ Finset.range (k + 1),
          0 ≤ (A ^ j * (B * Bᵀ) * (Aᵀ) ^ j).trace := fun j _ ↦ by
        rw [← Matrix.transpose_pow]
        exact (hQ_psd.mul_mul_conjTranspose_same (A ^ j)).trace_nonneg
      have hsingle := Finset.single_le_sum hQ_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self k))
      linarith
    have hdiv : (‖μ‖ ^ 2) ^ k * (W / V) ≤ ((lyapunovOp A (B * Bᵀ))^[k + 1] Pbar).trace := by
      have h1 : (‖μ‖ ^ 2) ^ k * W / V ≤ (X * Xᵀ).trace :=
        (div_le_iff₀ hV_pos).mpr hXXT_ge
      rw [mul_div_assoc] at h1
      exact h1.trans htr_le
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    have hpow_ge : 1 ≤ (‖μ‖ ^ 2 * (1 - lam)) ^ k := one_le_pow₀ hge
    rw [allLowCostSeries_def]
    calc lam * (1 - lam) * (W / V)
      _ ≤ lam * (1 - lam) * (W / V) * (‖μ‖ ^ 2 * (1 - lam)) ^ k :=
          le_mul_of_one_le_right (by positivity) hpow_ge
      _ = lam * (1 - lam) ^ (k + 1) * ((‖μ‖ ^ 2) ^ k * (W / V)) := by
          rw [mul_pow, pow_succ']; ring
      _ ≤ lam * (1 - lam) ^ (k + 1) * ((lyapunovOp A (B * Bᵀ))^[k + 1] Pbar).trace :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hshift : Tendsto (fun k : ℕ ↦ allLowCostSeries A (B * Bᵀ) Pbar lam (k + 1)) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hle0 : lam * (1 - lam) * (W / V) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hshift (Filter.Eventually.of_forall hlow)
  have hpos : 0 < lam * (1 - lam) * (W / V) := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    positivity
  linarith

/-- **Sharp spectral-radius necessary and sufficient condition for all-low-power stability
(Section IV-C, line 499)**: on a nonempty state space with controllable $(A, B)$, $Q = B B^\top$,
$\overline{P} \succeq 0$, and $0 < \lambda < 1$, `allLowCostSeries A (B * Bᵀ) Pbar lam` is summable
if and only if $\rho(A)^2 (1 - \lambda) < 1$. -/
theorem summable_allLowCostSeries_iff_spectralRadius_sq_lt
    [Nonempty nx] {nw : Type*} [Fintype nw]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hctrl : Matrix.IsControllable A B) (hP : Pbar.PosSemidef)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Summable (allLowCostSeries A (B * Bᵀ) Pbar lam) ↔
      (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal ^ 2 * (1 - lam) < 1 :=
  (summable_allLowCostSeries_iff_forall_mem_spectrum_sq_lt hctrl hP hlam0 hlam1).trans
    (spectralRadius_sq_lt_iff_forall_mem_spectrum A hlam1).symm

private lemma lyapunovOp_affine_combo {ι : Type*} (A Q : Matrix nx nx ℝ)
    (s : Finset ι) (w : ι → ℝ) (X : ι → Matrix nx nx ℝ) (hw : ∑ i ∈ s, w i = 1) :
    lyapunovOp A Q (∑ i ∈ s, w i • X i) = ∑ i ∈ s, w i • lyapunovOp A Q (X i) := by
  rw [lyapunovOp_def, Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, lyapunovOp_def, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, hw, one_smul]

private lemma geom_tail_sum_eq_one (lam : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, lam * (1 - lam) ^ i) + (1 - lam) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma expectedErrorCov_allLow_eq (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (k : ℕ) :
    expectedErrorCov A Q Pbar lam (fun _ ↦ false) k =
      (∑ i ∈ Finset.range k, (lam * (1 - lam) ^ i) • ((lyapunovOp A Q)^[i] Pbar)) +
        (1 - lam) ^ k • ((lyapunovOp A Q)^[k] Pbar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w : ℕ → ℝ := fun i ↦ if i = k then (1 - lam) ^ k else lam * (1 - lam) ^ i
    have hprev_eq : ∀ i ∈ Finset.range k, w i = lam * (1 - lam) ^ i := fun i hi ↦ by
      simp [w, Nat.ne_of_lt (Finset.mem_range.mp hi)]
    have hw_sum : ∑ i ∈ Finset.range (k + 1), w i = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hprev_eq]
      simpa [w] using geom_tail_sum_eq_one lam k
    have hcombo : (∑ i ∈ Finset.range k, (lam * (1 - lam) ^ i) • ((lyapunovOp A Q)^[i] Pbar)) +
        (1 - lam) ^ k • ((lyapunovOp A Q)^[k] Pbar) =
        ∑ i ∈ Finset.range (k + 1), w i • ((lyapunovOp A Q)^[i] Pbar) := by
      simp only [Finset.sum_range_succ, w, ↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Nat.ne_of_lt (Finset.mem_range.mp hi)]
    rw [expectedErrorCov_succ, ite_eq_right_iff.mpr (fun hc ↦ absurd hc Bool.false_ne_true),
      ih, hcombo, lyapunovOp_affine_combo A Q _ _ _ hw_sum, Finset.smul_sum, Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [w, ↓reduceIte, pow_zero, mul_one,
      Function.iterate_zero_apply, Function.iterate_succ_apply', smul_smul]
    have hsum_eq : ∑ x ∈ Finset.range k,
        ((1 - lam) * if x = k then (1 - lam) ^ k else lam * (1 - lam) ^ x) •
          lyapunovOp A Q ((lyapunovOp A Q)^[x] Pbar) =
        ∑ x ∈ Finset.range k,
          (lam * (1 - lam) ^ (x + 1)) • lyapunovOp A Q ((lyapunovOp A Q)^[x] Pbar) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Nat.ne_of_lt (Finset.mem_range.mp hi), ↓reduceIte, pow_succ]; congr 1; ring
    rw [hsum_eq, ← pow_succ']; simp_rw [Nat.add_comm _ 1]; rw [add_comm _ (lam • Pbar), add_assoc]

/-- Convergence of the all-low-power expected error covariance trace to
`maxAttackExpectedTraceCost A Q Pbar lam` whenever the series is summable and $0 < \lambda < 1$. -/
theorem tendsto_expectedErrorCov_allLow (A Q Pbar : Matrix nx nx ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (_hlam1 : lam < 1)
    (hsumm : Summable (allLowCostSeries A Q Pbar lam)) :
    Tendsto (fun k : ℕ ↦ (expectedErrorCov A Q Pbar lam (fun _ ↦ false) k).trace)
      atTop (𝓝 (maxAttackExpectedTraceCost A Q Pbar lam)) := by
  have hid (k : ℕ) : (expectedErrorCov A Q Pbar lam (fun _ ↦ false) k).trace =
      (∑ i ∈ Finset.range k, allLowCostSeries A Q Pbar lam i) +
        lam⁻¹ * allLowCostSeries A Q Pbar lam k := by
    rw [expectedErrorCov_allLow_eq, Matrix.trace_add, trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, allLowCostSeries_def]
    congr 1; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul]
  simp_rw [hid]
  rw [maxAttackExpectedTraceCost_def, ← add_zero (∑' i : ℕ, allLowCostSeries A Q Pbar lam i)]
  simpa using hsumm.tendsto_sum_tsum_nat.add (hsumm.tendsto_atTop_zero.const_mul lam⁻¹)

private lemma offlineBlockTraceSum_eq_range (A Q Pbar : Matrix nx nx ℝ) (lam : ℝ) (r : ℕ) :
    offlineBlockTraceSum A Q Pbar lam r =
      ∑ i ∈ Finset.range (r + 1),
        (1 + lam * ((r : ℝ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace := by
  rw [offlineBlockTraceSum_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_range_succ']
  have hicc : Finset.Icc 1 r = Finset.Ico 1 (r + 1) := rfl
  rw [hicc, ← Finset.sum_Ico_add' (fun i ↦
    (1 + lam * ((r : ℝ) - i)) * (1 - lam) ^ i * ((lyapunovOp A Q)^[i] Pbar).trace) 0 r 1,
    Nat.Ico_zero_eq_range]
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, Function.iterate_zero_apply,
    Nat.cast_add, Nat.cast_one]
  rw [add_comm]

/-- Block trace sum bound: each block of length $r + 1$ has expected covariance trace sum bounded
above by $(r + 1) J(\tilde{\theta}_{\mathrm{on}})_{\max}$. -/
theorem offlineBlockTraceSum_le_mul_maxAttack
    {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsumm : Summable (allLowCostSeries A Q Pbar lam)) (r : ℕ) :
    offlineBlockTraceSum A Q Pbar lam r ≤
      ((r + 1 : ℕ) : ℝ) * maxAttackExpectedTraceCost A Q Pbar lam := by
  have h1lam0 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1.le
  have hgeom : Summable (fun j : ℕ ↦ (1 - lam) ^ j) :=
    summable_geometric_of_lt_one h1lam0 (sub_lt_self _ hlam0)
  have hblock_id : offlineBlockTraceSum A Q Pbar lam r =
      ∑ u ∈ Finset.range (r + 1),
        ((∑ i ∈ Finset.range u, allLowCostSeries A Q Pbar lam i) +
          (1 - lam) ^ u * ((lyapunovOp A Q)^[u] Pbar).trace) := by
    rw [offlineBlockTraceSum_eq_range, Finset.sum_add_distrib]
    have htri : (∑ u ∈ Finset.range (r + 1),
        ∑ i ∈ Finset.range u, allLowCostSeries A Q Pbar lam i) =
        ∑ i ∈ Finset.range (r + 1), ((r - i : ℕ) : ℝ) * allLowCostSeries A Q Pbar lam i := by
      have hpad : ∀ u ∈ Finset.range (r + 1),
          (∑ i ∈ Finset.range u, allLowCostSeries A Q Pbar lam i) =
          ∑ i ∈ Finset.range (r + 1), if i < u then allLowCostSeries A Q Pbar lam i else 0 := by
        intro u hu; have hu' := Finset.mem_range.mp hu
        rw [← Finset.sum_filter]; congr 1; ext i
        simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range (r + 1)).filter (fun u ↦ i < u) = Finset.Ico (i + 1) (r + 1) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]; congr 2; omega
    rw [htri, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [allLowCostSeries_def, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
  rw [hblock_id, maxAttackExpectedTraceCost_def]
  have hle : ∑ u ∈ Finset.range (r + 1),
      ((∑ i ∈ Finset.range u, allLowCostSeries A Q Pbar lam i) +
        (1 - lam) ^ u * ((lyapunovOp A Q)^[u] Pbar).trace) ≤
      ∑ _u ∈ Finset.range (r + 1), ∑' i : ℕ, allLowCostSeries A Q Pbar lam i := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← hsumm.sum_add_tsum_nat_add u]
    refine add_le_add_right ?_ _
    have htail_eq : (1 - lam) ^ u * ((lyapunovOp A Q)^[u] Pbar).trace =
        ∑' j : ℕ, (lam * (1 - lam) ^ u * ((lyapunovOp A Q)^[u] Pbar).trace) * (1 - lam) ^ j := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one h1lam0 (sub_lt_self _ hlam0)]
      field_simp [hlam0.ne']; ring
    rw [htail_eq]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hgeom.mul_left _)
      ((summable_nat_add_iff u).mpr hsumm)
    rw [allLowCostSeries_def, show j + u = u + j by omega, pow_add]
    have hmul : lam * ((1 - lam) ^ u * (1 - lam) ^ j) * ((lyapunovOp A Q)^[u] Pbar).trace =
        (lam * (1 - lam) ^ u * ((lyapunovOp A Q)^[u] Pbar).trace) * (1 - lam) ^ j := by ring
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left
      (trace_lyapunovOp_iter_mono hQ hR hss (Nat.le_add_right u j))
      (mul_nonneg hlam0.le (mul_nonneg (pow_nonneg h1lam0 u) (pow_nonneg h1lam0 j)))
  simpa using hle

/-- **Upper bound of the sandwich inequality (Eq. (14))**:
$J(\theta_{\mathrm{off}}^\star) \le J(\tilde{\theta}_{\mathrm{on}})_{\max}$. -/
theorem offlineOptimalTraceCost_le_maxAttackExpectedTraceCost
    {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ} {lam : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsumm : Summable (allLowCostSeries A Q Pbar lam))
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    offlineOptimalTraceCost A Q Pbar lam p q ≤ maxAttackExpectedTraceCost A Q Pbar lam := by
  have hper_real : ((offlineLongCount p q * (offlineBaseZeros p q + 2) +
      offlineShortCount p q * (offlineBaseZeros p q + 1) : ℕ) : ℝ) = (q : ℝ) := by
    exact_mod_cast offline_period_eq hp hpq
  set s₀ := offlineBaseZeros p q; set m := offlineLongCount p q; set n := offlineShortCount p q
  have hb1 := offlineBlockTraceSum_le_mul_maxAttack hQ hR hss hlam0 hlam1 hsumm (s₀ + 1)
  have hb0 := offlineBlockTraceSum_le_mul_maxAttack hQ hR hss hlam0 hlam1 hsumm s₀
  rw [offlineOptimalTraceCost_def, hper_real, one_div_mul_eq_div,
    div_le_iff₀ (Nat.cast_pos.mpr (lt_of_lt_of_le hp hpq))]
  have hsum_le := add_le_add (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg n))
  have hid : (m : ℝ) * (((s₀ + 1 + 1 : ℕ) : ℝ) * maxAttackExpectedTraceCost A Q Pbar lam) +
      (n : ℝ) * (((s₀ + 1 : ℕ) : ℝ) * maxAttackExpectedTraceCost A Q Pbar lam) =
      maxAttackExpectedTraceCost A Q Pbar lam * (q : ℝ) := by
    rw [← hper_real]; push_cast; ring
  exact hsum_le.trans_eq hid

end WorstCaseAttack

/-! ### Section IV-C: Zero-Budget ($\beta = 0$) Specialization and Sandwich Inequality -/

section ZeroBudgetAndSandwich

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- Zero-budget ($\beta = 0$) minimum attacked expected estimation error covariance trace cost
$J(\tilde{\theta}_{\mathrm{on}})_{\min} = J(\theta_{\mathrm{on}})$. -/
noncomputable def minAttackExpectedTraceCost (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ)
    (lam μ : ℝ) : ℝ :=
  onlineExpectedTraceCost A Q Pbar z₀ lam μ

/-- Definitional unfolding of `minAttackExpectedTraceCost`. -/
lemma minAttackExpectedTraceCost_def (A Q Pbar : Matrix nx nx ℝ) (z₀ : ℕ) (lam μ : ℝ) :
    minAttackExpectedTraceCost A Q Pbar z₀ lam μ =
      onlineExpectedTraceCost A Q Pbar z₀ lam μ := by
  delta minAttackExpectedTraceCost; rfl

private lemma isAttackState_zero_r_iff {z₀ t : ℕ} (ht : 0 < t) (s : ℕ × ℕ) :
    IsAttackState z₀ 0 t s ↔ s.2 < t ∧ s.1 ≤ z₀ := by
  rw [isAttackState_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, h2, h3⟩)
    · have hs2 : s.2 = 0 := Nat.eq_zero_of_not_pos (not_lt.mpr h1)
      refine ⟨by omega, ?_⟩
      simpa [hs2] using h2
    · exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩
    by_cases hs2 : s.2 = 0
    · left; exact ⟨by omega, by simpa [hs2] using h2⟩
    · right; exact ⟨by omega, h1, h2⟩

private noncomputable def zeroBudgetStationaryDist (z₀ t : ℕ) (ht : 0 < t) (lam : ℝ)
    (s : AttackState z₀ 0 t) : ℝ :=
  have hs := (isAttackState_zero_r_iff ht s.1).mp s.2
  (1 / (t : ℝ)) * onlineStationaryDist z₀ lam 1 ⟨s.1.1, by omega⟩

private lemma onlineStationaryDist_one_last (z₀ : ℕ) (lam : ℝ) :
    onlineStationaryDist z₀ lam 1 (Fin.last (z₀ + 1)) = 0 := by
  rw [onlineStationaryDist_apply, ite_eq_right (by rw [Fin.val_last]; omega)]
  simp

private lemma sum_attackState_eq {z₀ r t : ℕ} (hrt : r < t) (f : ℕ × ℕ → ℝ) :
    ∑ s : AttackState z₀ r t, f s.1 =
      ∑ b ∈ Finset.range t,
        ∑ a ∈ Finset.range (if b ≤ r then z₀ * (b + 1) + 1 else z₀ + 1), f (a, b) := by
  rw [← Finset.sum_sigma (f := fun p : (_ : ℕ) × ℕ ↦ f (p.2, p.1))]
  refine Finset.sum_nbij (fun s : AttackState z₀ r t ↦ (⟨s.1.2, s.1.1⟩ : (_ : ℕ) × ℕ))
    (fun s _ ↦ ?_) (fun a _ b _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range]
    rcases (isAttackState_iff _ _ _ _).mp s.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨lt_of_le_of_lt h1 hrt, by simp only [h1, ↓reduceIte]; omega⟩
    · exact ⟨h2, by simp only [not_le.mpr h1, ↓reduceIte]; omega⟩
  · rcases Sigma.mk.inj h with ⟨h2, h1⟩
    exact Subtype.ext (Prod.ext (eq_of_heq h1) h2)
  · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨(p.2, p.1), (isAttackState_iff _ _ _ _).mpr ?_⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    by_cases h1 : p.1 ≤ r
    · left; simp only [h1, ↓reduceIte] at hp; exact ⟨h1, by dsimp; omega⟩
    · right; simp only [h1, ↓reduceIte] at hp; exact ⟨by dsimp; omega, hp.1, by dsimp; omega⟩

private lemma sum_attackState_zero_r {z₀ t : ℕ} (ht : 0 < t) (f : ℕ → ℝ) :
    ∑ s : AttackState z₀ 0 t, f s.1.1 = (t : ℝ) * ∑ i ∈ Finset.range (z₀ + 1), f i := by
  rw [sum_attackState_eq ht (fun p ↦ f p.1)]
  have hinner : ∀ b ∈ Finset.range t,
      (∑ a ∈ Finset.range (if b ≤ 0 then z₀ * (b + 1) + 1 else z₀ + 1), f a) =
        ∑ i ∈ Finset.range (z₀ + 1), f i := fun b _ ↦ by
    by_cases hb : b ≤ 0
    · have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb; simp [hb0]
    · simp [hb]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_zeroBudget_weighted {z₀ t : ℕ} (ht : 0 < t) (lam : ℝ) (h : ℕ → ℝ) :
    ∑ s : AttackState z₀ 0 t, zeroBudgetStationaryDist z₀ t ht lam s * h s.1.1 =
      ∑ i : Fin (z₀ + 2), onlineStationaryDist z₀ lam 1 i * h i.val := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < z₀ + 1 then
    (1 / (t : ℝ)) * onlineStationaryDist z₀ lam 1 ⟨i, Nat.lt_succ_of_lt hi⟩ * h i else 0
  have hcongr : ∑ s : AttackState z₀ 0 t, zeroBudgetStationaryDist z₀ t ht lam s * h s.1.1 =
      ∑ s : AttackState z₀ 0 t, g s.1.1 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := (isAttackState_zero_r_iff ht s.1).mp s.2
    simp only [g, dite_eq_left (by omega : s.1.1 < z₀ + 1), zeroBudgetStationaryDist]
  rw [hcongr, sum_attackState_zero_r (z₀ := z₀) ht g, Fin.sum_univ_castSucc,
    onlineStationaryDist_one_last, zero_mul, add_zero]
  have hrange : ∑ i ∈ Finset.range (z₀ + 1), g i =
      (1 / (t : ℝ)) * ∑ i : Fin (z₀ + 1),
        onlineStationaryDist z₀ lam 1 i.castSucc * h i.castSucc.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun i (hi : i ∈ Finset.range (z₀ + 1)) ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin (z₀ + 1)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ congrArg Fin.val hab)
      (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, Fin.ext rfl⟩) (fun i hi ↦ ?_)
    simp only [g, dite_eq_left (Finset.mem_range.mp hi), Fin.castSucc_mk, mul_assoc]
  rw [hrange, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr ht.ne'), one_mul]

private lemma isProbDist_zeroBudgetStationaryDist {z₀ t : ℕ} (ht : 0 < t)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsProbDist (zeroBudgetStationaryDist z₀ t ht lam) := by
  have hon := isProbDist_onlineStationaryDist z₀ hlam0 hlam1 le_rfl
  rw [isProbDist_iff]
  refine ⟨fun s ↦ mul_nonneg (by positivity) (hon.nonneg _), ?_⟩
  have h1 := sum_zeroBudget_weighted (z₀ := z₀) ht lam (fun _ ↦ 1)
  simp only [mul_one] at h1
  exact h1.trans hon.sum_eq_one

private lemma geom_sum_mul_lam (lam : ℝ) (z₀ : ℕ) :
    (∑ k ∈ Finset.range z₀, (1 - lam) ^ k) * lam = 1 - (1 - lam) ^ z₀ := by
  induction z₀ with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma isStationaryMeasure_zeroBudgetStationaryDist {z₀ t : ℕ} (hz : 1 ≤ z₀) (ht : 0 < t)
    {lam : ℝ} (_hlam0 : 0 < lam) (_hlam1 : lam < 1) :
    IsStationaryMeasure (attackTransitionMatrix z₀ 0 t lam)
      (zeroBudgetStationaryDist z₀ t ht lam) := by
  rw [isStationaryMeasure_iff]
  ext s'
  simp only [Matrix.vecMul, dotProduct]
  have hs' := (isAttackState_zero_r_iff ht s'.1).mp s'.2
  let c : ℝ := lam / (1 - 1 * (1 - lam) ^ (z₀ + 1) - (1 - 1) * (1 - lam) ^ (z₀ + 2))
  have hval (s : AttackState z₀ 0 t) :
      zeroBudgetStationaryDist z₀ t ht lam s = (1 / (t : ℝ)) * (c * (1 - lam) ^ s.1.1) := by
    have hs := (isAttackState_zero_r_iff ht s.1).mp s.2
    simp only [zeroBudgetStationaryDist, onlineStationaryDist_apply, ite_eq_left hs.2, c]
  have hnt_of_lt {k : ℕ} (hk : k < z₀) : k % z₀ ≠ 0 ∨ k = 0 := by
    by_cases h0 : k = 0
    · exact Or.inr h0
    · exact Or.inl (by rw [Nat.mod_eq_of_lt hk]; exact h0)
  by_cases hτ' : s'.1.1 = 0
  · let σprev : Fin t := ⟨if s'.1.2 = 0 then t - 1 else s'.1.2 - 1, by split_ifs <;> omega⟩
    let stop : AttackState z₀ 0 t :=
      ⟨(z₀, σprev.1), (isAttackState_zero_r_iff ht _).mpr ⟨σprev.2, le_rfl⟩⟩
    have hterm (s : AttackState z₀ 0 t) :
        zeroBudgetStationaryDist z₀ t ht lam s * attackTransitionMatrix z₀ 0 t lam s s' =
          (if s.1.2 = s'.1.2 ∧ s.1.1 < z₀ then
            zeroBudgetStationaryDist z₀ t ht lam s * lam else 0) +
          (if s = stop then zeroBudgetStationaryDist z₀ t ht lam stop else 0) := by
      have hs := (isAttackState_zero_r_iff ht s.1).mp s.2
      rw [attackTransitionMatrix_apply]
      by_cases hlt : s.1.1 < z₀
      · have hne_stop : s ≠ stop := fun h ↦ by
          have := congrArg (fun x ↦ x.1.1) h; dsimp [stop] at this; omega
        rw [ite_eq_left (hnt_of_lt hlt), ite_eq_right hne_stop, add_zero]
        by_cases hσ : s.1.2 = s'.1.2
        · have hs'eq : s'.1 = (0, s.1.2) := Prod.ext hτ' hσ.symm
          rw [ite_eq_left hs'eq, ite_eq_left ⟨hσ, hlt⟩]
        · have h1 : s'.1 ≠ (0, s.1.2) := fun h ↦ hσ (congrArg Prod.snd h).symm
          have h2 : s'.1 ≠ (s.1.1 + 1, s.1.2) := fun h ↦ hσ (congrArg Prod.snd h).symm
          rw [ite_eq_right h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h ↦ hσ h.1)]
      · have hτz : s.1.1 = z₀ := by omega
        have hz0 : z₀ ≠ 0 := by omega
        have htrig : ¬ (s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0) := by simp [hτz, hz0]
        rw [ite_eq_right htrig, ite_eq_right (Nat.not_lt_zero _),
          ite_eq_right (fun h : s.1.2 = s'.1.2 ∧ s.1.1 < z₀ ↦ hlt h.2), zero_add]
        have hstep : s'.1 = (0, if s.1.2 < t - 1 then s.1.2 + 1 else 0) ↔ s = stop := by
          constructor
          · intro heq; have h2 := congrArg Prod.snd heq; ext
            · exact hτz
            · dsimp [stop, σprev]; split_ifs at h2 ⊢ <;> omega
          · rintro rfl; ext
            · exact hτ'
            · dsimp [stop, σprev]; split_ifs <;> omega
        by_cases htop : s.1.2 < t - 1 <;> (
          first | rw [ite_eq_left htop] at hstep ⊢ | rw [ite_eq_right htop] at hstep ⊢
          split_ifs with hmatch hEq1 hEq2
          · rw [hEq1, mul_one]
          · exact absurd (hstep.mp hmatch) hEq1
          · exact absurd (hstep.mpr hEq2) hmatch
          · exact mul_zero _)
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ stop)]
    have hlow_sum : (∑ s : AttackState z₀ 0 t,
        if s.1.2 = s'.1.2 ∧ s.1.1 < z₀ then zeroBudgetStationaryDist z₀ t ht lam s * lam else 0) =
        ∑ k ∈ Finset.range z₀, (1 / (t : ℝ)) * (c * (1 - lam) ^ k) * lam := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun s : AttackState z₀ 0 t ↦ s.1.1)
        (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2.2)
        (fun a ha b hb hab ↦ Subtype.ext (Prod.ext hab
          ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm)))
        (fun k hk ↦ ⟨⟨(k, s'.1.2), (isAttackState_zero_r_iff ht _).mpr
            ⟨hs'.1, le_of_lt (Finset.mem_range.mp hk)⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.mem_range.mp hk⟩, rfl⟩)
        (fun s _ ↦ by rw [hval])
    rw [hlow_sum, hval stop, hval s', hτ', pow_zero, mul_one]
    have hfactor : (∑ k ∈ Finset.range z₀, (1 / (t : ℝ)) * (c * (1 - lam) ^ k) * lam) =
        (1 / (t : ℝ)) * c * ((∑ k ∈ Finset.range z₀, (1 - lam) ^ k) * lam) := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor, geom_sum_mul_lam]; dsimp only [stop]; ring
  · let sprev : AttackState z₀ 0 t :=
      ⟨(s'.1.1 - 1, s'.1.2), (isAttackState_zero_r_iff ht _).mpr ⟨hs'.1, by omega⟩⟩
    rw [Finset.sum_eq_single sprev]
    · have hsprev_lt : sprev.1.1 < z₀ := by dsimp [sprev]; omega
      have hs'ne0 : s'.1 ≠ (0, sprev.1.2) := fun h ↦ hτ' (congrArg Prod.fst h)
      have hs'eq : s'.1 = (sprev.1.1 + 1, sprev.1.2) := by
        ext <;> simp [sprev, Nat.sub_add_cancel (by omega : 1 ≤ s'.1.1)]
      rw [attackTransitionMatrix_apply, ite_eq_left (hnt_of_lt hsprev_lt), ite_eq_right hs'ne0,
        ite_eq_left hs'eq, hval sprev, hval s']
      dsimp only [sprev]
      have hpow : (1 - lam) ^ (s'.1.1 - 1) * (1 - lam) = (1 - lam) ^ s'.1.1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s'.1.1)]
      calc (1 / (t : ℝ)) * (c * (1 - lam) ^ (s'.1.1 - 1)) * (1 - lam)
        _ = (1 / (t : ℝ)) * (c * ((1 - lam) ^ (s'.1.1 - 1) * (1 - lam))) := by ring
        _ = (1 / (t : ℝ)) * (c * (1 - lam) ^ s'.1.1) := by rw [hpow]
    · intro s _ hne
      have hs := (isAttackState_zero_r_iff ht s.1).mp s.2
      rw [attackTransitionMatrix_apply]
      by_cases hlt : s.1.1 < z₀
      · have hs'ne0 : s'.1 ≠ (0, s.1.2) := fun h ↦ hτ' (congrArg Prod.fst h)
        have hs'ne1 : s'.1 ≠ (s.1.1 + 1, s.1.2) := fun h ↦ hne (Subtype.ext (by
          ext
          · have := congrArg Prod.fst h; dsimp [sprev]; omega
          · exact (congrArg Prod.snd h).symm))
        rw [ite_eq_left (hnt_of_lt hlt), ite_eq_right hs'ne0, ite_eq_right hs'ne1, mul_zero]
      · have hτz : s.1.1 = z₀ := by omega
        have hz0 : z₀ ≠ 0 := by omega
        have htrig : ¬ (s.1.1 % z₀ ≠ 0 ∨ s.1.1 = 0) := by simp [hτz, hz0]
        rw [ite_eq_right htrig, ite_eq_right (Nat.not_lt_zero _)]
        split_ifs with _ hs'1 hs'0
        · exact absurd (congrArg Prod.fst hs'1) hτ'
        · exact mul_zero _
        · exact absurd (congrArg Prod.fst hs'0) hτ'
        · exact mul_zero _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Zero-budget attack specialization ($\beta = 0$, Eq. (15))**: when $r = 0$ and $0 < t$, the
attacked stationary expected covariance trace equals the fixed-window ($\mu = 1$) online cost. -/
theorem attackedExpectedTraceCost_zero_budget (A Q Pbar : Matrix nx nx ℝ)
    {z₀ t : ℕ} (hz : 1 ≤ z₀) (ht : 0 < t) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    attackedExpectedTraceCost A Q Pbar z₀ 0 t lam hz ht hlam0 hlam1 =
      fixedOnlineExpectedTraceCost A Q Pbar z₀ lam := by
  have hstat : attackStationaryDist hz ht hlam0 hlam1 = zeroBudgetStationaryDist z₀ t ht lam :=
    (eq_attackStationaryDist hz ht hlam0 hlam1
      (isProbDist_zeroBudgetStationaryDist ht hlam0 hlam1)
      (isStationaryMeasure_zeroBudgetStationaryDist hz ht hlam0 hlam1)).symm
  rw [attackedExpectedTraceCost_def, hstat, fixedOnlineExpectedTraceCost_def,
    onlineExpectedTraceCost_def]
  exact sum_zeroBudget_weighted ht lam fun i ↦ ((lyapunovOp A Q)^[i] Pbar).trace

/-- Equivalence between the expanded closed-form offline cost `offlineClosedFormCost` and
`offlineOptimalTraceCost`. -/
theorem offlineClosedFormCost_eq_offlineOptimalTraceCost (A Q Pbar : Matrix nx nx ℝ)
    {p q : ℕ} (_hp : 0 < p) (_hpq : p ≤ q) (lam : ℝ) :
    offlineClosedFormCost A Q Pbar p q lam = offlineOptimalTraceCost A Q Pbar lam p q := by
  rw [offlineClosedFormCost_def, offlineOptimalTraceCost_def, offlineBlockTraceSum_def,
    offlineBlockTraceSum_def]
  dsimp only
  simp only [Matrix.trace_add, trace_sum, Matrix.trace_smul, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, offlineBaseZeros_def, offlineLongCount_def, offlineShortCount_def]
  ring

/-- **Performance sandwich inequality (Section IV-C, unnumbered display)**: under equal average
energy budget $\Psi$, $J(\theta_{\mathrm{on}}) = J(\tilde{\theta}_{\mathrm{on}})_{\min} \le
J(\theta_{\mathrm{off}}^\star) \le J(\tilde{\theta}_{\mathrm{on}})_{\max}$. -/
theorem attack_performance_sandwich
    {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hA : IsUnit A) (hne : lyapunovOp A Q Pbar ≠ Pbar)
    {z₀ p q : ℕ} (hz : 1 ≤ z₀) (hp : 0 < p) (hq : 0 < q)
    {lam μ Δ δ Ψ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδΨ : δ < Ψ) (hΨΔ : Ψ < Δ)
    (hpq_rat : (p : ℝ) / (q : ℝ) = (Ψ - δ) / (Δ - δ))
    (henergy : onlineExpectedEnergyCost Δ δ z₀ lam μ = Ψ)
    (hsumm : Summable (allLowCostSeries A Q Pbar lam)) :
    minAttackExpectedTraceCost A Q Pbar z₀ lam μ ≤ offlineOptimalTraceCost A Q Pbar lam p q ∧
      offlineOptimalTraceCost A Q Pbar lam p q ≤ maxAttackExpectedTraceCost A Q Pbar lam := by
  have hlt := onlineExpectedTraceCost_lt_offlineClosedFormCost hQ hR hss hA hne hz hp hq
    hlam0 hlam1 hμ0 hμ1 hδΨ hΨΔ hpq_rat henergy
  have hp_lt_q : p < q := by
    have hpq_lt : (p : ℝ) / (q : ℝ) < 1 := by
      rw [hpq_rat, div_lt_one (sub_pos.mpr (lt_trans hδΨ hΨΔ))]; linarith
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hq)).mp hpq_lt
  rw [offlineClosedFormCost_eq_offlineOptimalTraceCost A Q Pbar hp hp_lt_q.le lam] at hlt
  exact ⟨by rw [minAttackExpectedTraceCost_def]; exact hlt.le,
    offlineOptimalTraceCost_le_maxAttackExpectedTraceCost hQ hR hss hlam0 hlam1 hsumm hp hp_lt_q.le⟩

end ZeroBudgetAndSandwich

/-! ### Section V: Scalar Benchmark System Instantiation -/

section ScalarBenchmark

/-- Scalar benchmark state matrix $A = [1.2]$. -/
noncomputable def simA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (6 / 5 : ℝ)

/-- Entrywise evaluation of `simA`. -/
@[simp, grind =] lemma simA_apply (i j : Fin 1) : simA i j = 6 / 5 := by delta simA; rfl

/-- Scalar benchmark observation matrix $C = [0.7]$. -/
noncomputable def simC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (7 / 10 : ℝ)

/-- Entrywise evaluation of `simC`. -/
@[simp, grind =] lemma simC_apply (i j : Fin 1) : simC i j = 7 / 10 := by delta simC; rfl

/-- Scalar benchmark process noise covariance $Q = [0.8]$. -/
noncomputable def simQ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 / 5 : ℝ)

/-- Entrywise evaluation of `simQ`. -/
@[simp, grind =] lemma simQ_apply (i j : Fin 1) : simQ i j = 4 / 5 := by delta simQ; rfl

/-- Scalar benchmark measurement noise covariance $R = [0.8]$. -/
noncomputable def simR : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 / 5 : ℝ)

/-- Entrywise evaluation of `simR`. -/
@[simp, grind =] lemma simR_apply (i j : Fin 1) : simR i j = 4 / 5 := by delta simR; rfl

/-- Scalar steady-state error covariance value $\overline{P} = (-25 + \sqrt{706225}) / 882$. -/
noncomputable def simPbarVal : ℝ := (-25 + Real.sqrt 706225) / 882

/-- Definitional unfolding of `simPbarVal`. -/
lemma simPbarVal_def : simPbarVal = (-25 + Real.sqrt 706225) / 882 := by delta simPbarVal; rfl

/-- Scalar benchmark steady-state error covariance matrix $\overline{P} = [\text{simPbarVal}]$. -/
noncomputable def simPbar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ simPbarVal

/-- Entrywise evaluation of `simPbar`. -/
@[simp, grind =] lemma simPbar_apply (i j : Fin 1) : simPbar i j = simPbarVal := by
  delta simPbar; rfl

/-- Positivity of the scalar steady-state error covariance $\overline{P} > 0$. -/
theorem simPbarVal_pos : 0 < simPbarVal := by
  rw [simPbarVal_def]
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (840 : ℝ) ^ 2 < 706225)]

/-- Quadratic Riccati equation $441 \overline{P}^2 + 25 \overline{P} - 400 = 0$ satisfied by
`simPbarVal`. -/
theorem simPbarVal_sq : 441 * simPbarVal ^ 2 + 25 * simPbarVal - 400 = 0 := by
  rw [simPbarVal_def]
  have hsq : Real.sqrt 706225 ^ 2 = 706225 := Real.sq_sqrt (by norm_num)
  calc 441 * ((-25 + Real.sqrt 706225) / 882) ^ 2 + 25 * ((-25 + Real.sqrt 706225) / 882) - 400
    _ = (Real.sqrt 706225 ^ 2 - 706225) / 1764 := by ring
    _ = 0 := by rw [hsq]; ring

private lemma isSteadyStateCov_fin_one {a c q r p : ℝ} (hp : 0 ≤ p)
    (hden : c ^ 2 * (a ^ 2 * p + q) + r ≠ 0)
    (hquad : c ^ 2 * (a ^ 2 * p + q) * p + r * (p - (a ^ 2 * p + q)) = 0) :
    IsSteadyStateCov (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ q) (Matrix.of fun _ _ : Fin 1 ↦ r)
      (Matrix.of fun _ _ : Fin 1 ↦ p) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ q
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ r
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ p
  rw [isSteadyStateCov_iff]
  refine ⟨⟨by ext i j; fin_cases i; fin_cases j; simp, fun x ↦ ?_⟩, ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial,
      Matrix.of_apply]
    nlinarith [mul_self_nonneg (x 0)]
  · ext i j; fin_cases i; fin_cases j
    change (riccatiMeasOp C R (lyapunovOp A Q P)) 0 0 = P 0 0
    rw [riccatiMeasOp_eq_sub]
    have hlyap : lyapunovOp A Q P 0 0 = a ^ 2 * p + q := by
      rw [lyapunovOp_apply]; simp [A, Q, P, Matrix.mul_apply]; ring
    have hinnov : (C * lyapunovOp A Q P * Cᵀ + R) 0 0 = c ^ 2 * (a ^ 2 * p + q) + r := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, C, R, Matrix.of_apply, hlyap]; ring
    let invM : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (c ^ 2 * (a ^ 2 * p + q) + r)⁻¹
    have hinv : (C * lyapunovOp A Q P * Cᵀ + R)⁻¹ = invM := Matrix.inv_eq_right_inv (by
      ext u v; fin_cases u; fin_cases v
      change ((C * lyapunovOp A Q P * Cᵀ + R) * invM) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, hinnov, invM, Matrix.of_apply, mul_inv_cancel₀ hden])
    rw [hinv]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hlyap, C, P, invM, Matrix.of_apply]
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_mul_eq_mul_div, sub_eq_iff_eq_add',
      show ((a ^ 2 * p + q) * c * c * (a ^ 2 * p + q)) / (c ^ 2 * (a ^ 2 * p + q) + r) =
        (a ^ 2 * p + q) - p by rw [div_eq_iff hden]; linear_combination hquad]
    linarith

/-- Steady-state covariance verification `IsSteadyStateCov simA simC simQ simR simPbar`. -/
theorem isSteadyStateCov_sim : IsSteadyStateCov simA simC simQ simR simPbar := by
  refine isSteadyStateCov_fin_one simPbarVal_pos.le ?_ ?_
  · have := simPbarVal_pos; linarith
  · linear_combination (4 / 2500 : ℝ) * simPbarVal_sq

/-- Periodic structure $\{1000000, 1000000, \dots\}$ of the optimal offline schedule for
$(p, q) = (1, 7)$. -/
theorem optimalOfflineSchedule_sim (k : ℕ) :
    optimalOfflineSchedule 1 7 k = decide (k % 7 = 0) := by
  have hb : offlineBaseZeros 1 7 = 6 := by rw [offlineBaseZeros_def]
  have hm : offlineLongCount 1 7 = 0 := by rw [offlineLongCount_def, hb]
  rw [optimalOfflineSchedule_apply, ite_eq_right_iff.mpr (by omega), offlinePeriodPattern_def,
    hb, hm]
  by_cases hk : k % 7 = 0 <;> simp [hk]

/-- Energy budget match $\Phi(\theta_{\mathrm{on}}) = \frac{1}{7}\Delta + \frac{6}{7}\delta$
for $z_0 = 2, \lambda = 1/2, \mu = 1$. -/
theorem sim_energy_budget_match (Δ δ : ℝ) :
    onlineExpectedEnergyCost Δ δ 2 (1 / 2) 1 = (1 / 7) * Δ + (6 / 7) * δ := by
  rw [onlineExpectedEnergyCost_eq Δ δ 2 (by norm_num) (by norm_num) le_rfl]; ring

private lemma sim_lyapunovOp_iter_trace (k : ℕ) :
    ((lyapunovOp simA simQ)^[k] simPbar).trace =
      (36 / 25 : ℝ) ^ k * simPbarVal + (20 / 11 : ℝ) * ((36 / 25 : ℝ) ^ k - 1) := by
  have h00 : ((lyapunovOp simA simQ)^[k] simPbar) 0 0 =
      (36 / 25 : ℝ) ^ k * simPbarVal + (20 / 11 : ℝ) * ((36 / 25 : ℝ) ^ k - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', lyapunovOp_apply]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, simA_apply, simQ_apply, ih, pow_succ]
      ring
  simpa [Matrix.trace] using h00

private lemma sim_online_cost_formula :
    onlineExpectedTraceCost simA simQ simPbar 2 (1 / 2) 1 =
      (5596 / 4375 : ℝ) * simPbarVal + 444 / 875 := by
  rw [onlineExpectedTraceCost_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, onlineStationaryDist_apply,
    sim_lyapunovOp_iter_trace]
  norm_num; ring

private lemma simPbarVal_bounds :
    (81537 / 88200 : ℝ) < simPbarVal ∧ simPbarVal < (81538 / 88200 : ℝ) := by
  rw [simPbarVal_def]
  have hlo : (84037 / 100 : ℝ) < Real.sqrt 706225 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 706225 < (84038 / 100 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

private lemma sim_offline_cost_bounds :
    (208 / 100 : ℝ) < offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 ∧
      offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 < (210 / 100 : ℝ) := by
  have hb : offlineBaseZeros 1 7 = 6 := by rw [offlineBaseZeros_def]
  have hm : offlineLongCount 1 7 = 0 := by rw [offlineLongCount_def, hb]
  have hn : offlineShortCount 1 7 = 1 := by rw [offlineShortCount_def, hb]
  have htr : simPbar.trace = simPbarVal := by simp [Matrix.trace]
  rw [offlineOptimalTraceCost_def, hb, hm, hn, offlineBlockTraceSum_def, offlineBlockTraceSum_def,
    show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, sim_lyapunovOp_iter_trace, htr]
  norm_num; obtain ⟨hlo, hhi⟩ := simPbarVal_bounds; constructor <;> linarith

/-- Scalar benchmark instantiation of Theorem 3.4: $J(\theta_{\mathrm{on}}) <
J(\theta_{\mathrm{off}}^\star)$. -/
theorem sim_online_lt_offline :
    onlineExpectedTraceCost simA simQ simPbar 2 (1 / 2) 1 <
      offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 := by
  rw [sim_online_cost_formula]; obtain ⟨_, hhi⟩ := simPbarVal_bounds
  obtain ⟨hoff_lo, _⟩ := sim_offline_cost_bounds; linarith

/-- Explicit numerical bounds confirming the Section V benchmark values
$J(\theta_{\mathrm{on}}) \approx 1.69$ and $J(\theta_{\mathrm{off}}^\star) \approx 2.10$. -/
theorem sim_cost_numerical_bounds :
    (168 / 100 : ℝ) < onlineExpectedTraceCost simA simQ simPbar 2 (1 / 2) 1 ∧
      onlineExpectedTraceCost simA simQ simPbar 2 (1 / 2) 1 < (170 / 100 : ℝ) ∧
      (208 / 100 : ℝ) < offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 ∧
      offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 < (210 / 100 : ℝ) := by
  rw [sim_online_cost_formula]; obtain ⟨hlo, hhi⟩ := simPbarVal_bounds
  obtain ⟨hoff_lo, hoff_hi⟩ := sim_offline_cost_bounds
  exact ⟨by linarith, by linarith, hoff_lo, hoff_hi⟩

/-- Unichain ergodicity of the attacked Markov chain for the low attack budget $\beta = 1/5$
($z_0 = 2, r = 1, t = 5, \lambda = 1/2$). -/
theorem sim_attack_unichain_low :
    (attackTransitionMatrix 2 1 5 (1 / 2)).IsUnichain :=
  isUnichain_attackTransitionMatrix (by omega) (by omega) (by norm_num) (by norm_num)

/-- Unichain ergodicity of the attacked Markov chain for the high attack budget $\beta = 2/3$
($z_0 = 2, r = 2, t = 3, \lambda = 1/2$). -/
theorem sim_attack_unichain_high :
    (attackTransitionMatrix 2 2 3 (1 / 2)).IsUnichain :=
  isUnichain_attackTransitionMatrix (by omega) (by omega) (by norm_num) (by norm_num)

private noncomputable def attackStepProb (z₀ r t : ℕ) (lam : ℝ) (p q : ℕ × ℕ) : ℝ :=
  if p.1 % z₀ ≠ 0 ∨ p.1 = 0 then
    if q = (0, p.2) then lam else if q = (p.1 + 1, p.2) then 1 - lam else 0
  else if p.2 < r then
    if q = (0, p.2 + 1) then lam else if q = (p.1 + 1, p.2 + 1) then 1 - lam else 0
  else if p.2 < t - 1 then
    if q = (0, p.2 + 1) then 1 else 0
  else
    if q = (0, 0) then 1 else 0

private lemma attackTransitionMatrix_eq_stepProb {z₀ r t : ℕ} {lam : ℝ}
    (s s' : AttackState z₀ r t) :
    attackTransitionMatrix z₀ r t lam s s' = attackStepProb z₀ r t lam s.1 s'.1 := by
  rw [attackTransitionMatrix_apply]; rfl

private noncomputable def simPiLow : ℕ × ℕ → ℝ
  | (0, 0) => 2 / 17 | (1, 0) => 1 / 17 | (2, 0) => 1 / 34
  | (0, 1) => 3 / 34 | (1, 1) => 3 / 68 | (2, 1) => 3 / 136 | (3, 1) => 1 / 68 | (4, 1) => 1 / 136
  | (0, 2) => 2 / 17 | (1, 2) => 1 / 17 | (2, 2) => 1 / 34
  | (0, 3) => 2 / 17 | (1, 3) => 1 / 17 | (2, 3) => 1 / 34
  | (0, 4) => 2 / 17 | (1, 4) => 1 / 17 | (2, 4) => 1 / 34
  | _ => 0

private lemma simPiLow_stationary :
    IsProbDist (fun s : AttackState 2 1 5 ↦ simPiLow s.1) ∧
      IsStationaryMeasure (attackTransitionMatrix 2 1 5 (1 / 2)) (fun s ↦ simPiLow s.1) := by
  refine ⟨⟨fun ⟨⟨a, b⟩, hs⟩ ↦ ?_, ?_⟩, ?_⟩
  · rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [simPiLow]
  · rw [sum_attackState_eq (by omega) simPiLow]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]; norm_num [simPiLow]
  · rw [isStationaryMeasure_iff]; ext ⟨⟨a, b⟩, hs⟩
    simp only [Matrix.vecMul, dotProduct, attackTransitionMatrix_eq_stepProb]
    rw [sum_attackState_eq (by omega) (fun p ↦ simPiLow p * attackStepProb 2 1 5 (1 / 2) p (a, b))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]
    rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [simPiLow, attackStepProb]

/-- **Section V benchmark low-budget regime (Figure 5, $\beta = 1/5$)**: on the scalar benchmark
system with $z_0 = 2, \lambda = 1/2$, the attacked online schedule at $(r, t) = (1, 5)$ still
outperforms the optimal offline schedule ($J(\tilde{\theta}_{\mathrm{on}}) \approx 1.82 <
2.10 \approx J(\theta_{\mathrm{off}}^\star)$). -/
theorem sim_attack_low_lt_offline :
    attackedExpectedTraceCost simA simQ simPbar 2 1 5 (1 / 2)
      (by omega) (by omega) (by norm_num) (by norm_num) <
      offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 := by
  have hstat : attackStationaryDist (z₀ := 2) (r := 1) (t := 5) (lam := 1 / 2)
      (by omega) (by omega) (by norm_num) (by norm_num) = fun s ↦ simPiLow s.1 :=
    (eq_attackStationaryDist (by omega) (by omega) (by norm_num) (by norm_num)
      simPiLow_stationary.1 simPiLow_stationary.2).symm
  have hval : attackedExpectedTraceCost simA simQ simPbar 2 1 5 (1 / 2)
      (by omega) (by omega) (by norm_num) (by norm_num) =
      (17616229 / 13281250 : ℝ) * simPbarVal + 788178 / 1328125 := by
    rw [attackedExpectedTraceCost_def, hstat,
      sum_attackState_eq (by omega)
        (fun p ↦ simPiLow p * ((lyapunovOp simA simQ)^[p.1] simPbar).trace)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul, simPiLow, sim_lyapunovOp_iter_trace]
    norm_num; ring
  rw [hval]
  obtain ⟨_, hhi⟩ := simPbarVal_bounds
  obtain ⟨hoff_lo, _⟩ := sim_offline_cost_bounds
  linarith

private noncomputable def simPiHigh : ℕ × ℕ → ℝ
  | (0, 0) => 4 / 19 | (1, 0) => 2 / 19 | (2, 0) => 1 / 19
  | (0, 1) => 3 / 19 | (1, 1) => 3 / 38 | (2, 1) => 3 / 76 | (3, 1) => 1 / 38 | (4, 1) => 1 / 76
  | (0, 2) => 3 / 19 | (1, 2) => 3 / 38 | (2, 2) => 3 / 76 | (3, 2) => 3 / 152
  | (4, 2) => 3 / 304 | (5, 2) => 1 / 152 | (6, 2) => 1 / 304
  | _ => 0

private lemma simPiHigh_stationary :
    IsProbDist (fun s : AttackState 2 2 3 ↦ simPiHigh s.1) ∧
      IsStationaryMeasure (attackTransitionMatrix 2 2 3 (1 / 2)) (fun s ↦ simPiHigh s.1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ⟨⟨a, b⟩, hs⟩
    rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [simPiHigh]
  · rw [sum_attackState_eq (by omega) simPiHigh]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]
    norm_num [simPiHigh]
  · rw [isStationaryMeasure_iff]
    ext ⟨⟨a, b⟩, hs⟩
    simp only [Matrix.vecMul, dotProduct, attackTransitionMatrix_eq_stepProb]
    rw [sum_attackState_eq (by omega) (fun p ↦ simPiHigh p * attackStepProb 2 2 3 (1 / 2) p (a, b))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]
    rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [simPiHigh, attackStepProb]

/-- **Section V benchmark high-budget regime (Figure 5, $\beta = 2/3$)**: on the scalar benchmark
system with $z_0 = 2, \lambda = 1/2$, the attacked online schedule at $(r, t) = (2, 3)$ performs
worse than the optimal offline schedule ($J(\theta_{\mathrm{off}}^\star) \approx 2.10 <
2.25 \approx J(\tilde{\theta}_{\mathrm{on}})$). -/
theorem sim_offline_lt_attack_high :
    offlineOptimalTraceCost simA simQ simPbar (1 / 2) 1 7 <
      attackedExpectedTraceCost simA simQ simPbar 2 2 3 (1 / 2)
        (by omega) (by omega) (by norm_num) (by norm_num) := by
  have hstat : attackStationaryDist (z₀ := 2) (r := 2) (t := 3) (lam := 1 / 2)
      (by omega) (by omega) (by norm_num) (by norm_num) = fun s ↦ simPiHigh s.1 :=
    (eq_attackStationaryDist (by omega) (by omega) (by norm_num) (by norm_num)
      simPiHigh_stationary.1 simPiHigh_stationary.2).symm
  have hval : attackedExpectedTraceCost simA simQ simPbar 2 2 3 (1 / 2)
      (by omega) (by omega) (by norm_num) (by norm_num) =
      (6886994446 / 4638671875 : ℝ) * simPbarVal + 817571844 / 927734375 := by
    rw [attackedExpectedTraceCost_def, hstat,
      sum_attackState_eq (by omega)
        (fun p ↦ simPiHigh p * ((lyapunovOp simA simQ)^[p.1] simPbar).trace)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul, simPiHigh, sim_lyapunovOp_iter_trace]
    norm_num; ring
  rw [hval]
  obtain ⟨hlo, _⟩ := simPbarVal_bounds
  obtain ⟨_, hoff_hi⟩ := sim_offline_cost_bounds
  linarith

end ScalarBenchmark

/-! ### Genuine-Carrier Witnesses for Formalization Notes -/

section ErrataCounterexamples

private lemma fin_one_one_eq_of :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- **Erratum 1 counterexample (Lemma 2.1)**: for the observable and controllable $1 \times 1$
system $A = [0], C = [1], Q = [1], R = [1]$ with steady-state covariance $\overline{P} = [1/2]$,
$\mathrm{Tr}(h^1(\overline{P})) = \mathrm{Tr}(h^2(\overline{P})) = 1$, refuting strict trace
monotonicity when $A$ is singular. -/
theorem erratum_lemma_2_1_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    Matrix.IsObservable A C ∧ Matrix.IsControllable A Q ∧ IsSteadyStateCov A C Q R Pbar ∧
      ((lyapunovOp A Q)^[1] Pbar).trace = ((lyapunovOp A Q)^[2] Pbar).trace := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx; simpa using hx 0
  · rw [Matrix.isControllable_iff_forall_exists_control_zero]
    intro x
    exact ⟨1, fun _ ↦ x, by simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩
  · have hA0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ (0 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hA0, fin_one_one_eq_of]
    exact isSteadyStateCov_fin_one (by norm_num) (by norm_num) (by norm_num)
  · simp [Function.iterate_succ_apply', lyapunovOp_apply, Matrix.trace]

/-- **Erratum 2 counterexample (Theorem 3.1)**: for $p = 3, q = 5$, swapping the block counts
$m = 2$ and $n = 1$ on the block types $(1, 0^{s_0+1})$ and $(1, 0^{s_0})$ gives total period
$n(s_0 + 2) + m(s_0 + 1) = 4 \ne 5$. -/
theorem erratum_thm_3_1_swapped_counts :
    offlineShortCount 3 5 * (offlineBaseZeros 3 5 + 2) +
      offlineLongCount 3 5 * (offlineBaseZeros 3 5 + 1) = 4 := by
  rw [offlineShortCount_def, offlineLongCount_def, offlineBaseZeros_def]

/-- **Erratum 3 counterexample (Theorem 3.3)**: at $z_0 = 2, \lambda = 1/2, \mu = 1$ on the
$1 \times 1$ system $A = [1], Q = [1], \overline{P} = [1]$, the literal formula with $\mu$ in
place of $1 - \mu$ evaluates to $2$, whereas `onlineExpectedTraceCost` equals $11/7$. -/
theorem erratum_thm_3_3_mu_factor :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let z₀ : ℕ := 2
    let lam : ℝ := 1 / 2
    let μ : ℝ := 1
    let literalFormula : ℝ :=
      (lam / (1 - μ * (1 - lam) ^ (z₀ + 1) - μ * (1 - lam) ^ (z₀ + 2))) *
        ((∑ i ∈ Finset.range (z₀ + 1), (1 - lam) ^ i • ((lyapunovOp A Q)^[i] Pbar) +
          (μ * (1 - lam) ^ (z₀ + 1)) • ((lyapunovOp A Q)^[z₀ + 1] Pbar)).trace)
    literalFormula = 2 ∧ onlineExpectedTraceCost A Q Pbar z₀ lam μ = 11 / 7 := by
  dsimp only
  have hiter : ∀ k : ℕ, ((lyapunovOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)^[k] 1).trace =
      (k : ℝ) + 1 := by
    intro k
    have h00 : ((lyapunovOp (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)^[k] 1) 0 0 = (k : ℝ) + 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', lyapunovOp_apply]; simp [ih]
    simpa [Matrix.trace] using h00
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hiter]; norm_num
  · rw [onlineExpectedTraceCost_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, onlineStationaryDist_apply, hiter]; norm_num

/-- **Erratum 4 counterexample (Algorithm 1)**: for $t = 3$ and $r = 2$, the inclusive guard
`counter ≤ r` triggers on $3$ values of `counter : Fin 3` rather than $r = 2$ values
(`counter < r`). -/
theorem erratum_alg_1_counter_guard :
    (Finset.univ.filter fun c : Fin 3 ↦ decide (c.val ≤ 2)).card = 3 ∧
      (Finset.univ.filter fun c : Fin 3 ↦ decide (c.val < 2)).card = 2 := by
  decide

/-- **Erratum 5 counterexample (Section IV-C stability condition)**: for the $1 \times 1$ system
$A = [3/2], C = [1], Q = [1], R = [1]$ and $\lambda = 1/2$, we have
$\rho(A)(1 - \lambda) = 3/4 < 1$, yet for the steady-state covariance
$\overline{P} = [(1 + \sqrt{145})/18]$, the all-low-power covariance trace series diverges because
$\rho(A)^2 (1 - \lambda) = 9/8 > 1$. -/
theorem erratum_stability_spectral_radius :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 / 2 : ℝ)
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let pbarVal : ℝ := (1 + Real.sqrt 145) / 18
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ pbarVal
    (3 / 2 : ℝ) * (1 - 1 / 2) < 1 ∧ IsSteadyStateCov A C Q R Pbar ∧
      ¬ Summable (allLowCostSeries A Q Pbar (1 / 2)) := by
  dsimp only
  set pbarVal : ℝ := (1 + Real.sqrt 145) / 18
  have hpbar_pos : 0 < pbarVal := by
    have hsqrt : (12 : ℝ) < Real.sqrt 145 := Real.lt_sqrt_of_sq_lt (by norm_num)
    dsimp only [pbarVal]; linarith
  have hpbar_sq : 9 * pbarVal ^ 2 - pbarVal - 4 = 0 := by
    dsimp only [pbarVal]
    have hsq : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
    calc 9 * ((1 + Real.sqrt 145) / 18) ^ 2 - (1 + Real.sqrt 145) / 18 - 4
      _ = (Real.sqrt 145 ^ 2 - 145) / 36 := by ring
      _ = 0 := by rw [hsq]; ring
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [fin_one_one_eq_of]
    refine isSteadyStateCov_fin_one hpbar_pos.le (by linarith) ?_
    linear_combination (1 / 4 : ℝ) * hpbar_sq
  · intro hsumm
    let A0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 / 2 : ℝ)
    let P0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ pbarVal
    have hgrow : ∀ i : ℕ, (1 / 2 : ℝ) * pbarVal ≤ allLowCostSeries A0 1 P0 (1 / 2) i := by
      intro i
      have hiter : ((lyapunovOp A0 1)^[i] P0) 0 0 ≥ (9 / 4 : ℝ) ^ i * pbarVal := by
        induction i with
        | zero => simp [P0]
        | succ i ih =>
          rw [Function.iterate_succ_apply', lyapunovOp_apply]
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
            Fin.default_eq_zero, Finset.sum_singleton, A0, Matrix.one_apply_eq,
            Matrix.of_apply, pow_succ]
          nlinarith
      rw [allLowCostSeries_def]
      simp only [Matrix.trace, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have h98 : (9 / 8 : ℝ) ^ i = (1 - 1 / 2 : ℝ) ^ i * (9 / 4 : ℝ) ^ i := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) * pbarVal
        _ ≤ (1 / 2 : ℝ) * pbarVal * (9 / 8 : ℝ) ^ i :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        _ = (1 / 2 : ℝ) * (1 - 1 / 2) ^ i * ((9 / 4 : ℝ) ^ i * pbarVal) := by rw [h98]; ring
        _ ≤ (1 / 2 : ℝ) * (1 - 1 / 2) ^ i * ((lyapunovOp A0 1)^[i] P0) 0 0 :=
            mul_le_mul_of_nonneg_left hiter (by positivity)
    have hge_lim : (1 / 2 : ℝ) * pbarVal ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      hsumm.tendsto_atTop_zero (Filter.Eventually.of_forall hgrow)
    linarith

private noncomputable def nonmonoPi12 : ℕ × ℕ → ℝ
  | (0, 0) => 5 / 11 | (1, 0) => 1 / 11
  | (0, 1) => 4 / 11 | (1, 1) => 4 / 55 | (2, 1) => 1 / 55
  | _ => 0

private noncomputable def nonmonoPi25 : ℕ × ℕ → ℝ
  | (0, 0) => 5 / 28 | (1, 0) => 1 / 28
  | (0, 1) => 1 / 7  | (1, 1) => 1 / 35 | (2, 1) => 1 / 140
  | (0, 2) => 1 / 7  | (1, 2) => 1 / 35 | (2, 2) => 1 / 175 | (3, 2) => 1 / 700
  | (0, 3) => 5 / 28 | (1, 3) => 1 / 28
  | (0, 4) => 5 / 28 | (1, 4) => 1 / 28
  | _ => 0

private lemma nonmonoPi12_stationary :
    IsProbDist (fun s : AttackState 1 1 2 ↦ nonmonoPi12 s.1) ∧
      IsStationaryMeasure (attackTransitionMatrix 1 1 2 (4 / 5)) (fun s ↦ nonmonoPi12 s.1) := by
  refine ⟨⟨fun ⟨⟨a, b⟩, hs⟩ ↦ ?_, ?_⟩, ?_⟩
  · rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [nonmonoPi12]
  · rw [sum_attackState_eq (by omega) nonmonoPi12]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]; norm_num [nonmonoPi12]
  · rw [isStationaryMeasure_iff]; ext ⟨⟨a, b⟩, hs⟩
    simp only [Matrix.vecMul, dotProduct, attackTransitionMatrix_eq_stepProb]
    rw [sum_attackState_eq (by omega)
      (fun p ↦ nonmonoPi12 p * attackStepProb 1 1 2 (4 / 5) p (a, b))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]
    rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [nonmonoPi12, attackStepProb]

private lemma nonmonoPi25_stationary :
    IsProbDist (fun s : AttackState 1 2 5 ↦ nonmonoPi25 s.1) ∧
      IsStationaryMeasure (attackTransitionMatrix 1 2 5 (4 / 5)) (fun s ↦ nonmonoPi25 s.1) := by
  refine ⟨⟨fun ⟨⟨a, b⟩, hs⟩ ↦ ?_, ?_⟩, ?_⟩
  · rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [nonmonoPi25]
  · rw [sum_attackState_eq (by omega) nonmonoPi25]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]; norm_num [nonmonoPi25]
  · rw [isStationaryMeasure_iff]; ext ⟨⟨a, b⟩, hs⟩
    simp only [Matrix.vecMul, dotProduct, attackTransitionMatrix_eq_stepProb]
    rw [sum_attackState_eq (by omega)
      (fun p ↦ nonmonoPi25 p * attackStepProb 1 2 5 (4 / 5) p (a, b))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceMul]
    rcases (isAttackState_iff _ _ _ _).mp hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      interval_cases b <;> interval_cases a <;> norm_num [nonmonoPi25, attackStepProb]

/-- **Burst-length non-monotonicity of Algorithm 1 in coprime budget $\beta = r/t$** (Section IV-C,
lines 515–526): on the invertible, observable, controllable, stable steady-state system
$A = [2], C = [2], Q = [1], R = [5], \overline{P} = [1]$ with $z_0 = 1, \lambda = 4/5$, the
coprime budgets $2/5 < 1/2$ reverse order under `attackedExpectedTraceCost`
($111/55 < 356/175$), showing that the exact stationary cost depends on the burst length $r$ and
period $t$ rather than on the reduced fraction $\beta = r/t$ alone. -/
theorem attackedExpectedTraceCost_nonmonotone_in_budget :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (5 : ℝ)
    let Pbar : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsSteadyStateCov A C Q R Pbar ∧ Nat.Coprime 2 5 ∧ Nat.Coprime 1 2 ∧
      (2 / 5 : ℝ) < (1 / 2 : ℝ) ∧
      attackedExpectedTraceCost A Q Pbar 1 1 2 (4 / 5)
        (by omega) (by omega) (by norm_num) (by norm_num) <
      attackedExpectedTraceCost A Q Pbar 1 2 5 (4 / 5)
        (by omega) (by omega) (by norm_num) (by norm_num) := by
  intro A C Q R Pbar
  refine ⟨?_, by decide, by decide, by norm_num, ?_⟩
  · rw [show Q = Matrix.of fun _ _ ↦ (1 : ℝ) from fin_one_one_eq_of,
      show Pbar = Matrix.of fun _ _ ↦ (1 : ℝ) from fin_one_one_eq_of]
    exact isSteadyStateCov_fin_one (by norm_num) (by norm_num) (by norm_num)
  · have heq12 : attackStationaryDist (z₀ := 1) (r := 1) (t := 2) (lam := 4 / 5)
        (by omega) (by omega) (by norm_num) (by norm_num) = fun s ↦ nonmonoPi12 s.1 :=
      (eq_attackStationaryDist (by omega) (by omega) (by norm_num) (by norm_num)
        nonmonoPi12_stationary.1 nonmonoPi12_stationary.2).symm
    have heq25 : attackStationaryDist (z₀ := 1) (r := 2) (t := 5) (lam := 4 / 5)
        (by omega) (by omega) (by norm_num) (by norm_num) = fun s ↦ nonmonoPi25 s.1 :=
      (eq_attackStationaryDist (by omega) (by omega) (by norm_num) (by norm_num)
        nonmonoPi25_stationary.1 nonmonoPi25_stationary.2).symm
    have htr (k : ℕ) : ((lyapunovOp A Q)^[k] Pbar).trace = (4 ^ k + (4 ^ k - 1) / 3 : ℝ) := by
      have h00 : ((lyapunovOp A Q)^[k] Pbar) 0 0 = (4 ^ k + (4 ^ k - 1) / 3 : ℝ) := by
        induction k with
        | zero => simp [Pbar]
        | succ m ih =>
          rw [Function.iterate_succ_apply', lyapunovOp_apply]
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
            Fin.default_eq_zero, Finset.sum_singleton, A, Q, Matrix.of_apply, Matrix.one_apply_eq,
            ih, pow_succ]; ring
      simpa [Matrix.trace] using h00
    have hcost12 : attackedExpectedTraceCost A Q Pbar 1 1 2 (4 / 5)
        (by omega) (by omega) (by norm_num) (by norm_num) = 111 / 55 := by
      rw [attackedExpectedTraceCost_def, heq12,
        sum_attackState_eq (by omega) (fun p ↦ nonmonoPi12 p * ((lyapunovOp A Q)^[p.1] Pbar).trace)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
        Nat.reduceAdd, Nat.reduceMul, nonmonoPi12, htr]; norm_num
    have hcost25 : attackedExpectedTraceCost A Q Pbar 1 2 5 (4 / 5)
        (by omega) (by omega) (by norm_num) (by norm_num) = 356 / 175 := by
      rw [attackedExpectedTraceCost_def, heq25,
        sum_attackState_eq (by omega) (fun p ↦ nonmonoPi25 p * ((lyapunovOp A Q)^[p.1] Pbar).trace)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceLeDiff, ↓reduceIte,
        Nat.reduceAdd, Nat.reduceMul, nonmonoPi25, htr]; norm_num
    rw [hcost12, hcost25]; norm_num

end ErrataCounterexamples

end Papers.arxiv_1506_07955
