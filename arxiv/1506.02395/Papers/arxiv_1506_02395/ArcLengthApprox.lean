module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Moser, "On statistical arc length of the Riemann Z(t)-curve", arXiv:1506.02395v1,
https://arxiv.org/abs/1506.02395v1 (first published in Acta Math. Univ. Comen. 54-55 (1988),
147-163). Original paper copyright (c) 2015 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.HardyZDeriv
public import Papers.arxiv_1506_02395.AsymptoticLength
public import Papers.arxiv_1506_02395.Errata
public import Papers.arxiv_1506_02395.StochasticModel

import PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.ExponentialSum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Arc Length Transformation for Hardy's $Z$-Function (Sections 1 and 2)

Formalization under standard Lean axioms of Sections 1 and 2 of
`main.tex` (`arXiv:1506.02395v1`):

1. **Riemann curve arc length and derivative splitting** (Eq. `(1.1)`, `(1.3)`, `(2.2)`):
   - The arc length `riemannArcLength T U = ∫ t in T..(T + U), √(1 + (Z'(t))^2)` of `y = Z(t)`
     over `[T, T + U]`, where `Z = hardyZ` is `C^∞`.
   - The weighted Dirichlet polynomial `approxDerivMain` (`Z_1(t)`), its identity with both the
     negative-sine sum in Eq. `(1.3)` and the zero-phase realization `statPhaseProcess T t 0` of
     the Section 3 stochastic process `Φ_1`, and the remainder
     `approxDerivRem T t = Z'(t) - Z_1(t)`.
2. **Uniform derivative and polynomial estimates** (Eq. `(1.3)`, Section 2):
   - Unconditional proof of `R_1(t) = O(T^{-1/4} log T)` on `[T, T + U]`, `U ∈ (0, √T]`
     (`exists_abs_approxDerivRem_le`), derived from
     `RiemannSiegel.exists_abs_deriv_hardyZ_sub_sum_sin_le`.
   - Weight bounds and strict antitone decay of `log(P / n)` (`log_div_le_log`,
     `log_div_strictAnti`).
   - Uniform van der Corput bound `Z_1(t) = O(T^{1/6} (log T)^2)` (`exists_abs_approxDerivMain_le`),
     derived from `RiemannSiegel.exists_abs_sum_cos_phase_le`.
   - Pointwise quadratic and square-root differences
     `|(Z'(t))^2 - (Z_1(t))^2| = O(T^{-1/12} (log T)^3)` (`exists_abs_deriv_hardyZ_sq_sub_le`),
     `|√(1 + (Z'(t))^2) - √(1 + (Z_1(t))^2)| = O(T^{-1/12} (log T)^3)`
     (`exists_abs_sqrt_deriv_hardyZ_sub_le`), and the sharper `1`-Lipschitz bound
     `O(T^{-1/4} log T)` (`exists_abs_sqrt_deriv_hardyZ_sub_le_sharp`).
3. **Repaired Lemma 1 and intended-domain sanity checks** (Eq. `(2.1)`):
   - Integrating the pointwise error over `[T, T + U]` yields the repaired `U`-scaled bounds
     `O(U T^{-1/12} (log T)^3)` (`exists_abs_riemannArcLength_sub_le_scaled`) and sharper
     `O(U T^{-1/4} log T)` (`exists_abs_riemannArcLength_sub_le_sharp`) uniformly for
     `U ∈ (0, √T]`, recovering the unscaled `O(T^{-1/12} (log T)^3)` bound whenever
     `U ≤ T^{1/6} (log T)^2` (`exists_abs_riemannArcLength_sub_le_unscaled_of_le`, and in
     particular for every fixed `U > 0` in `exists_abs_riemannArcLength_sub_le_fixed_U`).
   - Non-degeneracy checks (`riemannArcLength_ge_length`, `statArcLength_pos_witness`,
     `variance_statPhaseProcess_pos_witness`) confirming the paper's objects are jointly
     non-degenerate.

## Main declarations

* `riemannArcLength`, `riemannArcLength_def`, `intervalIntegrable_sqrt_one_add_deriv_hardyZ_sq`,
  `riemannArcLength_ge_length`: arc length `L(T, U)` of `y = hardyZ t` on `[T, T + U]`.
* `approxDerivMain`, `approxDerivMain_def`, `approxDerivMain_eq_neg_sin`,
  `approxDerivMain_eq_statPhaseProcess_zero`, `continuous_approxDerivMain`,
  `intervalIntegrable_sqrt_one_add_approxDerivMain_sq`: main derivative sum `Z_1(t)` and its
  bridge to Eq. `(1.3)` and Section 3 `statPhaseProcess`.
* `approxDerivRem`, `approxDerivRem_def`, `deriv_hardyZ_eq_add`, `continuous_approxDerivRem`,
  `exists_abs_approxDerivRem_le`: derivative remainder `R_1(t) = Z'(t) - Z_1(t)` and Eq. `(1.3)`.
* `log_div_le_log`, `log_div_strictAnti`, `exists_abs_approxDerivMain_le`,
  `exists_abs_deriv_hardyZ_sq_sub_le`, `exists_abs_sqrt_deriv_hardyZ_sub_le`,
  `exists_abs_sqrt_deriv_hardyZ_sub_le_sharp`: Section 2 weight, exponential-sum, quadratic, and
  pointwise square-root estimates.
* `exists_abs_riemannArcLength_sub_le_scaled`, `exists_abs_riemannArcLength_sub_le_sharp`,
  `exists_abs_riemannArcLength_sub_le_unscaled_of_le`, `exists_abs_riemannArcLength_sub_le_fixed_U`:
  repaired Lemma 1 (`Eq. (2.1)`) with `U`-scaling, sharper `1`-Lipschitz error, and small-`U`
  unscaled recovery.
* `statArcLength_pos_witness`, `variance_statPhaseProcess_pos_witness`: concrete non-degeneracy
  witnesses at `T = 100`.

## Source correspondence

* `main.tex` (`arXiv:1506.02395v1`):
  - Section 1, Eq. `(1.1)` (line 195) and Section 2 (line 330): `riemannArcLength`,
    `riemannArcLength_def`, `intervalIntegrable_sqrt_one_add_deriv_hardyZ_sq`.
  - Section 1, Eq. `(1.3)` (lines 240–245) and Section 2 (lines 334–341): `approxDerivMain`,
    `approxDerivMain_eq_neg_sin`, `approxDerivRem`, `deriv_hardyZ_eq_add`,
    `exists_abs_approxDerivRem_le`.
  - Section 2 (lines 345–360): `log_div_le_log`, `log_div_strictAnti`,
    `exists_abs_approxDerivMain_le`, `exists_abs_deriv_hardyZ_sq_sub_le`,
    `exists_abs_sqrt_deriv_hardyZ_sub_le`, `exists_abs_sqrt_deriv_hardyZ_sub_le_sharp`.
  - Section 2, Lemma 1, Eqs. `(2.1)`–`(2.2)` (lines 364–371):
    `exists_abs_riemannArcLength_sub_le_scaled`, `exists_abs_riemannArcLength_sub_le_sharp`,
    `exists_abs_riemannArcLength_sub_le_unscaled_of_le`,
    `exists_abs_riemannArcLength_sub_le_fixed_U`.

## Formalization notes

* Section 2, Lemma 1, Eq. `(2.1)` (lines 359–370): integrating the pointwise error
  `O(T^{-1/12} (log T)^3)` over `[T, T + U]` omits the interval-length factor `U` (refuted for
  general smooth witnesses satisfying the Section 2 pointwise hypotheses in
  `not_isBigO_integral_errata_unscaled`). Here `exists_abs_riemannArcLength_sub_le_scaled` and
  `exists_abs_riemannArcLength_sub_le_sharp` supply the valid `U`-scaled bounds on `(0, √T]`, while
  `exists_abs_riemannArcLength_sub_le_unscaled_of_le` recovers the unscaled error whenever
  `U ≤ T^{1/6} (log T)^2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace Papers.arxiv_1506_02395

/-! ### Section 1 & Section 2: Arc length, main derivative sum `Z_1`, and remainder `R_1` -/

/-- Exact arc length `L(T, U) = ∫ t in T..(T + U), √(1 + (Z'(t))^2)` of the Riemann curve
`y = hardyZ t` on `[T, T + U]`. -/
def riemannArcLength (T U : ℝ) : ℝ :=
  ∫ t in T..(T + U), Real.sqrt (1 + (deriv hardyZ t) ^ 2)

/-- Definitional unfolding lemma for `riemannArcLength`. -/
theorem riemannArcLength_def (T U : ℝ) :
    riemannArcLength T U = ∫ t in T..(T + U), Real.sqrt (1 + (deriv hardyZ t) ^ 2) := by
  rfl

private lemma continuous_deriv_hardyZ : Continuous (deriv hardyZ) :=
  PaperLib.RiemannSiegel.contDiff_hardyZ.continuous_deriv (by simp)

/-- The arc-length integrand `t ↦ √(1 + (deriv hardyZ t)^2)` is interval-integrable on every
closed interval `[a, b]`. -/
theorem intervalIntegrable_sqrt_one_add_deriv_hardyZ_sq (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 + (deriv hardyZ t) ^ 2)) volume a b :=
  (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_deriv_hardyZ.pow 2))).intervalIntegrable a b

/-- Lower bound `U ≤ riemannArcLength T U` for every `T : ℝ` and `0 ≤ U`. -/
theorem riemannArcLength_ge_length (T : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    U ≤ riemannArcLength T U := by
  rw [riemannArcLength_def]
  calc
    U = ∫ _ in T..(T + U), (1 : ℝ) := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one]
    _ ≤ ∫ t in T..(T + U), Real.sqrt (1 + (deriv hardyZ t) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (intervalIntegrable_sqrt_one_add_deriv_hardyZ_sq T (T + U)) fun t _ ↦ ?_
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (deriv hardyZ t) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv hardyZ t)])

/-- Main weighted Riemann–Siegel derivative sum
`Z_1(t) = 2 ∑_{1 ≤ n < P} n^{-1/2} log(P / n) cos(ϑ(t) - t log n + π / 2)` with
`P = √(T / (2π))`. -/
def approxDerivMain (T t : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
    (1 / Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
      Real.cos (RiemannSiegel.theta t - t * Real.log n + Real.pi / 2)

/-- Definitional unfolding lemma for `approxDerivMain`. -/
theorem approxDerivMain_def (T t : ℝ) :
    approxDerivMain T t =
      2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        (1 / Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
          Real.cos (RiemannSiegel.theta t - t * Real.log n + Real.pi / 2) := by
  rfl

/-- Equivalence between the cosine form `approxDerivMain` (Eq. `(2.2)`) and the negative-sine
form (Eq. `(1.3)`). -/
theorem approxDerivMain_eq_neg_sin (T t : ℝ) :
    approxDerivMain T t =
      -2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        (1 / Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
          Real.sin (RiemannSiegel.theta t - t * Real.log n) := by
  rw [approxDerivMain_def]
  have hterm : ∀ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
      (1 / Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
        Real.cos (RiemannSiegel.theta t - t * Real.log n + Real.pi / 2) =
      -((1 / Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
        Real.sin (RiemannSiegel.theta t - t * Real.log n)) := fun n _ ↦ by
    rw [Real.cos_add_pi_div_two]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  ring

/-- Exact identification of the deterministic sum `approxDerivMain T t` with the zero-phase
realization `statPhaseProcess T t (fun _ ↦ 0)` of the Section 3 stochastic process `Φ_1`. -/
theorem approxDerivMain_eq_statPhaseProcess_zero (T t : ℝ) :
    approxDerivMain T t = statPhaseProcess T t (fun _ ↦ 0) := by
  rw [approxDerivMain_def, statPhaseProcess_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [statPhaseSummand_def, add_zero]
  ring

/-- For every fixed `T : ℝ`, the main derivative sum `t ↦ approxDerivMain T t` is continuous. -/
theorem continuous_approxDerivMain (T : ℝ) : Continuous (approxDerivMain T) := by
  have heq : approxDerivMain T = fun t ↦ statPhaseProcess T t (fun _ ↦ 0) :=
    funext (approxDerivMain_eq_statPhaseProcess_zero T)
  rw [heq]
  exact continuous_statPhaseProcess T (fun _ ↦ 0)

/-- The approximate arc-length integrand `t ↦ √(1 + (approxDerivMain T t)^2)` is
interval-integrable on every closed interval `[a, b]`. -/
theorem intervalIntegrable_sqrt_one_add_approxDerivMain_sq (T a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 + (approxDerivMain T t) ^ 2)) volume a b :=
  (Real.continuous_sqrt.comp
    (continuous_const.add ((continuous_approxDerivMain T).pow 2))).intervalIntegrable a b

/-- Derivative remainder `R_1(t) = Z'(t) - Z_1(t)` in the Section 2 splitting
`Z'(t) = Z_1(t) + R_1(t)`. -/
def approxDerivRem (T t : ℝ) : ℝ :=
  deriv hardyZ t - approxDerivMain T t

/-- Definitional unfolding lemma for `approxDerivRem`. -/
theorem approxDerivRem_def (T t : ℝ) :
    approxDerivRem T t = deriv hardyZ t - approxDerivMain T t := by
  rfl

/-- Exact decomposition `deriv hardyZ t = approxDerivMain T t + approxDerivRem T t`. -/
theorem deriv_hardyZ_eq_add (T t : ℝ) :
    deriv hardyZ t = approxDerivMain T t + approxDerivRem T t := by
  rw [approxDerivRem_def]
  ring

/-- For every fixed `T : ℝ`, the derivative remainder `t ↦ approxDerivRem T t` is continuous. -/
theorem continuous_approxDerivRem (T : ℝ) : Continuous (approxDerivRem T) := by
  have heq : approxDerivRem T = fun t ↦ deriv hardyZ t - approxDerivMain T t :=
    funext (approxDerivRem_def T)
  rw [heq]
  exact continuous_deriv_hardyZ.sub (continuous_approxDerivMain T)

/-! ### Section 2: Uniform remainder, weight, and Dirichlet-polynomial bounds -/

/-- **Derivative remainder estimate (Eq. `(1.3)`, Section 2)**: there exist constants `C > 0` and
`T₀ ≥ 16` such that `|R_1(t)| ≤ C T^{-1/4} log T` for all `T ≥ T₀`, `U ∈ (0, √T]`, and
`t ∈ [T, T + U]`. -/
theorem exists_abs_approxDerivRem_le :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      ∀ t ∈ Set.Icc T (T + U),
        |approxDerivRem T t| ≤ C * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hbound⟩ := PaperLib.RiemannSiegel.exists_abs_deriv_hardyZ_sub_sum_sin_le
  refine ⟨C, hC, T₀, hT₀, fun T hT U hU t ht ↦ ?_⟩
  rw [approxDerivRem_def, approxDerivMain_eq_neg_sin]
  exact hbound T t hT ht.1 (ht.2.trans (add_le_add_right hU.2 T))

/-- Weight upper bound `log (P / n) ≤ log P` for `1 ≤ n` and `0 < P`. -/
theorem log_div_le_log {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (P / n) ≤ Real.log P :=
  Real.log_le_log (div_pos hP (Nat.cast_pos.mpr hn))
    (div_le_self hP.le (by exact_mod_cast hn))

/-- Strict monotonicity of weights `log (P / n) < log (P / (n - 1))` for `2 ≤ n` and `0 < P`. -/
theorem log_div_strictAnti {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (P / n) < Real.log (P / ((n - 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
  exact Real.log_lt_log (div_pos hP hn_pos) (div_lt_div_of_pos_left hP hnm1_pos hlt)

/-- **Uniform van der Corput bound on `Z_1(t)` (Section 2)**: there exists `C > 0` such that
`|Z_1(t)| ≤ C T^{1/6} (log T)^2` for all `T ≥ 16`, `U ∈ (0, √T]`, and `t ∈ [T, T + U]`. -/
theorem exists_abs_approxDerivMain_le :
    ∃ C > 0, ∀ T : ℝ, 16 ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T), ∀ t ∈ Set.Icc T (T + U),
      |approxDerivMain T t| ≤ C * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := PaperLib.RiemannSiegel.exists_abs_sum_cos_phase_le
  refine ⟨C, hC, fun T hT U hU t ht ↦ ?_⟩
  have hrew : approxDerivMain T t =
      2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
          Real.cos ((RiemannSiegel.theta t + Real.pi / 2) - t * Real.log n) := by
    rw [approxDerivMain_def]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.rpow_neg hn_nn, ← Real.sqrt_eq_rpow, one_div]
    ring_nf
  rw [hrew]
  exact hbound T t (RiemannSiegel.theta t + Real.pi / 2) hT ht.1
    (ht.2.trans (add_le_add_right hU.2 T))

/-- **Quadratic difference bound (Section 2)**:
`|(Z'(t))^2 - (Z_1(t))^2| ≤ C T^{-1/12} (log T)^3` uniformly for `T ≥ T₀`, `U ∈ (0, √T]`, and
`t ∈ [T, T + U]`. -/
theorem exists_abs_deriv_hardyZ_sq_sub_le :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      ∀ t ∈ Set.Icc T (T + U),
        |(deriv hardyZ t) ^ 2 - (approxDerivMain T t) ^ 2| ≤
          C * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
  obtain ⟨C₁, hC₁, hZ1⟩ := exists_abs_approxDerivMain_le
  obtain ⟨C₂, hC₂, T₀, hT₀, hR1⟩ := exists_abs_approxDerivRem_le
  refine ⟨2 * C₁ * C₂ + C₂ ^ 2, by positivity, T₀, hT₀, fun T hT U hU t ht ↦ ?_⟩
  have hT16 : 16 ≤ T := hT₀.trans hT
  have hT_pos : 0 < T := by linarith
  have hT_ge_e : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
  have hlog_ge1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_ge_e
  have h1 := hZ1 T hT16 U hU t ht
  have h2 := hR1 T hT U hU t ht
  have hdiff : (deriv hardyZ t) ^ 2 - (approxDerivMain T t) ^ 2 =
      2 * approxDerivMain T t * approxDerivRem T t + (approxDerivRem T t) ^ 2 := by
    rw [deriv_hardyZ_eq_add T t]
    ring
  have hexp1 : T ^ (1 / 6 : ℝ) * T ^ (-(1 / 4 : ℝ)) = T ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hT_pos]
    norm_num
  have hexp2 : (T ^ (-(1 / 4 : ℝ))) ^ 2 ≤ T ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_natCast (T ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hT_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog_sq_le : (Real.log T) ^ 2 ≤ (Real.log T) ^ 3 := by
    nlinarith [sq_nonneg (Real.log T)]
  have hterm1 : |2 * approxDerivMain T t * approxDerivRem T t| ≤
      (2 * C₁ * C₂) * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc
      2 * |approxDerivMain T t| * |approxDerivRem T t|
          ≤ 2 * (C₁ * T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2) *
              (C₂ * T ^ (-(1 / 4 : ℝ)) * Real.log T) := by gcongr
      _ = (2 * C₁ * C₂) * (T ^ (1 / 6 : ℝ) * T ^ (-(1 / 4 : ℝ))) * (Real.log T) ^ 3 := by ring
      _ = (2 * C₁ * C₂) * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by rw [hexp1]
  have hterm2 : |(approxDerivRem T t) ^ 2| ≤
      C₂ ^ 2 * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
    rw [abs_pow]
    calc
      |approxDerivRem T t| ^ 2 ≤ (C₂ * T ^ (-(1 / 4 : ℝ)) * Real.log T) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = C₂ ^ 2 * (T ^ (-(1 / 4 : ℝ))) ^ 2 * (Real.log T) ^ 2 := by ring
      _ ≤ C₂ ^ 2 * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by gcongr
  rw [hdiff]
  calc
    |2 * approxDerivMain T t * approxDerivRem T t + (approxDerivRem T t) ^ 2|
        ≤ |2 * approxDerivMain T t * approxDerivRem T t| + |(approxDerivRem T t) ^ 2| :=
      abs_add_le _ _
    _ ≤ (2 * C₁ * C₂) * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 +
          C₂ ^ 2 * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := add_le_add hterm1 hterm2
    _ = (2 * C₁ * C₂ + C₂ ^ 2) * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by ring

private lemma abs_sqrt_one_add_sq_sub_le_half_abs_sq_sub (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a ^ 2 - b ^ 2| / 2 := by
  have ha : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have hb : 1 ≤ Real.sqrt (1 + b ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have hsum : 2 ≤ Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by linarith
  have hprod : (Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)) *
      (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) = a ^ 2 - b ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + a ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + b ^ 2)]
  have hdiv : Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2) =
      (a ^ 2 - b ^ 2) / (Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2)) :=
    eq_div_of_mul_eq (by linarith) hprod
  have hsum_pos : 0 < Real.sqrt (1 + a ^ 2) + Real.sqrt (1 + b ^ 2) := by linarith
  rw [hdiv, abs_div, abs_of_pos hsum_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_two hsum

/-- **Pointwise square-root difference bound (Section 2)**:
`|√(1 + (Z'(t))^2) - √(1 + (Z_1(t))^2)| ≤ C T^{-1/12} (log T)^3` uniformly for `T ≥ T₀`,
`U ∈ (0, √T]`, and `t ∈ [T, T + U]`. -/
theorem exists_abs_sqrt_deriv_hardyZ_sub_le :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      ∀ t ∈ Set.Icc T (T + U),
        |Real.sqrt (1 + (deriv hardyZ t) ^ 2) - Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
          C * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
  obtain ⟨C, hC, T₀, hT₀, hsq⟩ := exists_abs_deriv_hardyZ_sq_sub_le
  refine ⟨C / 2, half_pos hC, T₀, hT₀, fun T hT U hU t ht ↦ ?_⟩
  calc
    |Real.sqrt (1 + (deriv hardyZ t) ^ 2) - Real.sqrt (1 + (approxDerivMain T t) ^ 2)|
        ≤ |(deriv hardyZ t) ^ 2 - (approxDerivMain T t) ^ 2| / 2 :=
      abs_sqrt_one_add_sq_sub_le_half_abs_sq_sub _ _
    _ ≤ (C * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3) / 2 :=
      div_le_div_of_nonneg_right (hsq T hT U hU t ht) zero_le_two
    _ = (C / 2) * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by ring

/-- **Sharper `1`-Lipschitz pointwise square-root difference bound**:
`|√(1 + (Z'(t))^2) - √(1 + (Z_1(t))^2)| ≤ C T^{-1/4} log T` uniformly for `T ≥ T₀`,
`U ∈ (0, √T]`, and `t ∈ [T, T + U]`. -/
theorem exists_abs_sqrt_deriv_hardyZ_sub_le_sharp :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      ∀ t ∈ Set.Icc T (T + U),
        |Real.sqrt (1 + (deriv hardyZ t) ^ 2) - Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
          C * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hR1⟩ := exists_abs_approxDerivRem_le
  refine ⟨C, hC, T₀, hT₀, fun T hT U hU t ht ↦ ?_⟩
  have hlip : |Real.sqrt (1 + (deriv hardyZ t) ^ 2) - Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
      |approxDerivRem T t| := by
    have hsum : |deriv hardyZ t + approxDerivMain T t| ≤
        Real.sqrt (1 + (deriv hardyZ t) ^ 2) + Real.sqrt (1 + (approxDerivMain T t) ^ 2) := by
      have h1 : |deriv hardyZ t| ≤ Real.sqrt (1 + (deriv hardyZ t) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : |approxDerivMain T t| ≤ Real.sqrt (1 + (approxDerivMain T t) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hpos : 0 < Real.sqrt (1 + (deriv hardyZ t) ^ 2) +
        Real.sqrt (1 + (approxDerivMain T t) ^ 2) := by positivity
    have hprod : (Real.sqrt (1 + (deriv hardyZ t) ^ 2) -
          Real.sqrt (1 + (approxDerivMain T t) ^ 2)) *
        (Real.sqrt (1 + (deriv hardyZ t) ^ 2) +
          Real.sqrt (1 + (approxDerivMain T t) ^ 2)) =
        (deriv hardyZ t - approxDerivMain T t) * (deriv hardyZ t + approxDerivMain T t) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (deriv hardyZ t) ^ 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (approxDerivMain T t) ^ 2)]
    have hdiv : Real.sqrt (1 + (deriv hardyZ t) ^ 2) -
          Real.sqrt (1 + (approxDerivMain T t) ^ 2) =
        ((deriv hardyZ t - approxDerivMain T t) * (deriv hardyZ t + approxDerivMain T t)) /
          (Real.sqrt (1 + (deriv hardyZ t) ^ 2) +
            Real.sqrt (1 + (approxDerivMain T t) ^ 2)) :=
      eq_div_of_mul_eq hpos.ne' hprod
    rw [hdiv, abs_div, abs_mul, abs_of_pos hpos, ← approxDerivRem_def]
    calc
      |approxDerivRem T t| * |deriv hardyZ t + approxDerivMain T t| /
            (Real.sqrt (1 + (deriv hardyZ t) ^ 2) +
              Real.sqrt (1 + (approxDerivMain T t) ^ 2))
          ≤ |approxDerivRem T t| *
              (Real.sqrt (1 + (deriv hardyZ t) ^ 2) +
                Real.sqrt (1 + (approxDerivMain T t) ^ 2)) /
              (Real.sqrt (1 + (deriv hardyZ t) ^ 2) +
                Real.sqrt (1 + (approxDerivMain T t) ^ 2)) := by gcongr
      _ = |approxDerivRem T t| := mul_div_cancel_right₀ _ hpos.ne'
  exact hlip.trans (hR1 T hT U hU t ht)

/-! ### Section 2: Repaired Lemma 1 (Eq. `(2.1)`) and small-`U` recovery -/

/-- **Repaired Lemma 1 (Eq. `(2.1)` with interval-length factor `U`)**:
`|L(T, U) - ∫_T^{T+U} √(1 + Z_1(t)^2) dt| ≤ C U T^{-1/12} (log T)^3` uniformly for `T ≥ T₀`
and `U ∈ (0, √T]`. -/
theorem exists_abs_riemannArcLength_sub_le_scaled :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      |riemannArcLength T U -
          ∫ t in T..(T + U), Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
        C * U * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
  obtain ⟨C, hC, T₀, hT₀, hpt⟩ := exists_abs_sqrt_deriv_hardyZ_sub_le
  refine ⟨C, hC, T₀, hT₀, fun T hT U hU ↦ ?_⟩
  rw [riemannArcLength_def]
  have h := abs_integral_sqrt_one_add_sq_sub_le hU.1.le
    continuous_deriv_hardyZ.continuousOn (continuous_approxDerivMain T).continuousOn
    (fun t ht ↦ hpt T hT U hU t ht)
  linarith

/-- **Sharpened Lemma 1 (`1`-Lipschitz `U`-scaled bound)**:
`|L(T, U) - ∫_T^{T+U} √(1 + Z_1(t)^2) dt| ≤ C U T^{-1/4} log T` uniformly for `T ≥ T₀`
and `U ∈ (0, √T]`. -/
theorem exists_abs_riemannArcLength_sub_le_sharp :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T → ∀ U ∈ Set.Ioc 0 (Real.sqrt T),
      |riemannArcLength T U -
          ∫ t in T..(T + U), Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
        C * U * T ^ (-(1 / 4 : ℝ)) * Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hpt⟩ := exists_abs_sqrt_deriv_hardyZ_sub_le_sharp
  refine ⟨C, hC, T₀, hT₀, fun T hT U hU ↦ ?_⟩
  rw [riemannArcLength_def]
  have h := abs_integral_sqrt_one_add_sq_sub_le hU.1.le
    continuous_deriv_hardyZ.continuousOn (continuous_approxDerivMain T).continuousOn
    (fun t ht ↦ hpt T hT U hU t ht)
  linarith

/-- **Small-`U` recovery of the unscaled Eq. `(2.1)` remainder**: whenever
`U ∈ (0, min (√T) (T^{1/6} (log T)^2)]`, the sharpened `1`-Lipschitz bound yields the unscaled
remainder `O(T^{-1/12} (log T)^3)` printed in Eq. `(2.1)`. -/
theorem exists_abs_riemannArcLength_sub_le_unscaled_of_le :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      ∀ U ∈ Set.Ioc 0 (min (Real.sqrt T) (T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2)),
        |riemannArcLength T U -
            ∫ t in T..(T + U), Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
          C * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
  obtain ⟨C, hC, T₀, hT₀, hsharp⟩ := exists_abs_riemannArcLength_sub_le_sharp
  refine ⟨C, hC, T₀, hT₀, fun T hT U hU ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hU_sqrt : U ∈ Set.Ioc 0 (Real.sqrt T) := ⟨hU.1, hU.2.trans (min_le_left _ _)⟩
  have hU_le : U ≤ T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := hU.2.trans (min_le_right _ _)
  have hexp : T ^ (1 / 6 : ℝ) * T ^ (-(1 / 4 : ℝ)) = T ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hT_pos]
    norm_num
  calc
    |riemannArcLength T U -
        ∫ t in T..(T + U), Real.sqrt (1 + (approxDerivMain T t) ^ 2)|
        ≤ C * U * T ^ (-(1 / 4 : ℝ)) * Real.log T := hsharp T hT U hU_sqrt
    _ ≤ C * (T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2) * T ^ (-(1 / 4 : ℝ)) * Real.log T := by gcongr
    _ = C * (T ^ (1 / 6 : ℝ) * T ^ (-(1 / 4 : ℝ))) * (Real.log T) ^ 3 := by ring
    _ = C * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by rw [hexp]

/-- **Fixed-`U` unscaled Eq. `(2.1)` corollary**: for every fixed `U > 0`, the arc-length
approximation error is `O(T^{-1/12} (log T)^3)` as `T → ∞`. -/
theorem exists_abs_riemannArcLength_sub_le_fixed_U {U : ℝ} (hU : 0 < U) :
    ∃ C > 0, ∃ T₀ ≥ (16 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      |riemannArcLength T U -
          ∫ t in T..(T + U), Real.sqrt (1 + (approxDerivMain T t) ^ 2)| ≤
        C * T ^ (-(1 / 12 : ℝ)) * (Real.log T) ^ 3 := by
  obtain ⟨C, hC, T₀, hT₀, hbound⟩ := exists_abs_riemannArcLength_sub_le_unscaled_of_le
  let T₁ : ℝ := max T₀ (max (U ^ 2) (U ^ 6))
  have hT₁_ge : 16 ≤ T₁ := hT₀.trans (le_max_left _ _)
  refine ⟨C, hC, T₁, hT₁_ge, fun T hT ↦ ?_⟩
  have hT₀_le : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT16 : 16 ≤ T := hT₀.trans hT₀_le
  have hT_pos : 0 < T := by linarith
  have hU_le_sqrt : U ≤ Real.sqrt T := by
    have hU2 : U ^ 2 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    calc U = Real.sqrt (U ^ 2) := (Real.sqrt_sq hU.le).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hU2
  have hU_le_sixth : U ≤ T ^ (1 / 6 : ℝ) := by
    have hU6 : U ^ 6 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have h := Real.rpow_le_rpow (by positivity) hU6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rwa [← Real.rpow_natCast U 6, ← Real.rpow_mul hU.le,
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hlog_ge1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hU_le_prod : U ≤ T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by
    calc U ≤ T ^ (1 / 6 : ℝ) * 1 := by linarith
      _ ≤ T ^ (1 / 6 : ℝ) * (Real.log T) ^ 2 := by
        gcongr
        nlinarith
  exact hbound T hT₀_le U ⟨hU, le_min hU_le_sqrt hU_le_prod⟩

/-! ### Intended-domain non-degeneracy witnesses -/

/-- Concrete intended-domain sanity check: at `T = 100` and `U = 1`, the statistical arc length
`statArcLength 100 1` is strictly positive. -/
theorem statArcLength_pos_witness : 0 < statArcLength 100 1 := by
  rw [statArcLength_eq_mul, one_mul]
  apply statAsympExpIntegrand_pos
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

/-- Concrete intended-domain sanity check: at `T = 100` and `t = 100`, the randomized phase
process `statPhaseProcess 100 100` has strictly positive variance under `phaseSpaceMeasure`. -/
theorem variance_statPhaseProcess_pos_witness :
    0 < ProbabilityTheory.variance (statPhaseProcess 100 100) phaseSpaceMeasure := by
  apply variance_statPhaseProcess_pos
  linarith [Real.pi_lt_four]

end Papers.arxiv_1506_02395

end
