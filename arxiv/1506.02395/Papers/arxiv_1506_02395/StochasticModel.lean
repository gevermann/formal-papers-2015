module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Moser, "On statistical arc length of the Riemann Z(t)-curve", arXiv:1506.02395v1,
https://arxiv.org/abs/1506.02395v1 (first published in Acta Math. Univ. Comen. 54-55 (1988),
147-163). Original paper copyright (c) 2015 the author, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Stochastic Phase Model and Lyapunov Central Limit Theorem for the Riemann Curve

Formalization of the randomized Riemann–Siegel stochastic processes and their Gaussian limit theory
from `main.tex` (Sections 3 and 4, `arXiv:1506.02395v1`):

1. **Canonical i.i.d. uniform phase space** (Section 3.1):
   - Single-coordinate uniform probability measure `phaseMeasure` on `(-π, π]` and infinite product
     probability measure `phaseSpaceMeasure` on `ℕ → ℝ`, with mutual independence of coordinate
     projections (`iIndepFun_coord_phaseSpaceMeasure`).
2. **Stochastic phase and arc-length processes** (Section 3.1–3.2):
   - Individual randomized summands `statPhaseSummand` and finite Dirichlet-type sum process
     `statPhaseProcess` (`Φ₁`), sample-path continuity and Riemann/interval integrability, the
     randomized arc-length integral `statArcProcess` (`Φ₂`), and Fubini expectation interchange
     (`integral_statArcProcess_eq`).
3. **Exact moments and variance asymptotics** (Section 4.1):
   - Zero expectation of each summand and of `statPhaseProcess`, exact second moments and variance
     decomposition over independent coordinates, two-sided integral comparison bounds on `[1, P]`,
     the `O((log P)^2)` asymptotic error bound (`exists_abs_variance_statPhaseProcess_sub_le`), and
     uniform asymptotic equivalence `Var(Φ₁) ~ (2 / 3) (log P)^3`
     (`tendsto_variance_statPhaseProcess_div_uniform`, `tendsto_variance_statPhaseProcess_div`).
4. **Lyapunov third-moment bound and central limit theorem** (Section 4.2):
   - Strict cubic absolute moment bounds for individual summands and row sums, the explicit
     Lyapunov ratio inequality (`lyapunov_ratio_statPhaseProcess_lt`) and uniform convergence to
     zero (`tendsto_lyapunov_ratio_statPhaseProcess_zero`), and convergence in distribution of the
     standardized phase process `(Var(Φ₁))^{-1/2} Φ₁` to `gaussianReal 0 1`
     (`tendstoInDistribution_std_statPhaseProcess`,
     `tendstoInDistribution_std_statPhaseProcess_id`).

## Main declarations

* `phaseMeasure`, `phaseMeasure_def`, `instIsProbabilityMeasurePhaseMeasure`: uniform phase law
  on `(-π, π]`.
* `phaseSpaceMeasure`, `phaseSpaceMeasure_def`, `instIsProbabilityMeasurePhaseSpaceMeasure`,
  `measurePreserving_coord_phaseSpaceMeasure`, `hasLaw_coord_phaseSpaceMeasure`,
  `iIndepFun_coord_phaseSpaceMeasure`: infinite product phase space and mutual independence of
  coordinates.
* `statPhaseSummand`, `statPhaseSummand_def`, `statPhaseProcess`, `statPhaseProcess_def`,
  `continuous_statPhaseProcess`, `intervalIntegrable_statPhaseProcess`,
  `intervalIntegrable_sqrt_one_add_statPhaseProcess_sq`, `statArcProcess`, `statArcProcess_def`,
  `integrable_statArcProcess`, `integral_statArcProcess_eq`: randomized phase and arc-length
  processes, sample-path regularity, and expectation swap.
* `measurable_statPhaseSummand`, `measurable_statPhaseProcess`, `memLp_statPhaseSummand`,
  `memLp_statPhaseProcess`, `integrable_statPhaseSummand`, `integrable_statPhaseProcess`,
  `integral_statPhaseSummand_eq_zero`, `integral_statPhaseProcess_eq_zero`,
  `integral_statPhaseSummand_sq_eq`, `variance_statPhaseSummand_eq`,
  `variance_statPhaseProcess_eq_integral_sq`, `variance_statPhaseProcess_eq`,
  `variance_statPhaseProcess_ge`, `variance_statPhaseProcess_le`, `variance_statPhaseProcess_pos`,
  `exists_abs_variance_statPhaseProcess_sub_le`, `tendsto_variance_statPhaseProcess_div_uniform`,
  `tendsto_variance_statPhaseProcess_div_atTop`, `tendsto_variance_statPhaseProcess_div`: exact
  first/second moments and asymptotic variance of `statPhaseProcess`.
* `summable_nat_add_one_rpow_three_halves_inv`, `integral_abs_statPhaseSummand_cube_lt`,
  `sum_integral_abs_statPhaseSummand_cube_lt`, `lyapunov_ratio_statPhaseProcess_lt`,
  `tendsto_lyapunov_ratio_statPhaseProcess_zero_uniform`,
  `tendsto_lyapunov_ratio_statPhaseProcess_zero`, `tendstoInDistribution_std_statPhaseProcess`,
  `tendstoInDistribution_std_statPhaseProcess_id`: Lyapunov moment bounds and standardized central
  limit theorem for `statPhaseProcess`.

## Source correspondence

* `main.tex` (`arXiv:1506.02395v1`):
  - Section 3.1, i.i.d. uniform phases `φ_n ∈ [-π, π]` (lines 377–381): `phaseMeasure`,
    `phaseSpaceMeasure`, `hasLaw_coord_phaseSpaceMeasure`, `iIndepFun_coord_phaseSpaceMeasure`.
  - Section 3.1, Eq. `(3.1)` (lines 384–396): `statPhaseSummand`, `statPhaseProcess`.
  - Section 3.1, Remark 4 (lines 398–411): `continuous_statPhaseProcess`,
    `intervalIntegrable_statPhaseProcess`, `intervalIntegrable_sqrt_one_add_statPhaseProcess_sq`.
  - Section 3.2, Eq. `(3.3)`–`(3.4)` (lines 420–427): `statArcProcess`,
    `integrable_statArcProcess`, `integral_statArcProcess_eq`.
  - Section 4.1, Lemma 2, Eq. `(4.1)` (lines 476–515): `integral_statPhaseSummand_eq_zero`,
    `integral_statPhaseProcess_eq_zero`, `integral_statPhaseSummand_sq_eq`,
    `variance_statPhaseSummand_eq`, `variance_statPhaseProcess_eq_integral_sq`,
    `variance_statPhaseProcess_eq`, `variance_statPhaseProcess_ge`, `variance_statPhaseProcess_le`,
    `exists_abs_variance_statPhaseProcess_sub_le`, `tendsto_variance_statPhaseProcess_div_uniform`,
    `tendsto_variance_statPhaseProcess_div_atTop`, `tendsto_variance_statPhaseProcess_div`.
  - Section 4.2, Lemma 3, Eq. `(4.2)` and Remark 5 (lines 521–555):
    `summable_nat_add_one_rpow_three_halves_inv`, `integral_abs_statPhaseSummand_cube_lt`,
    `sum_integral_abs_statPhaseSummand_cube_lt`, `lyapunov_ratio_statPhaseProcess_lt`,
    `tendsto_lyapunov_ratio_statPhaseProcess_zero_uniform`,
    `tendsto_lyapunov_ratio_statPhaseProcess_zero`, `tendstoInDistribution_std_statPhaseProcess`,
    `tendstoInDistribution_std_statPhaseProcess_id`.

## Formalization notes

* In Section 4.2, line 529 (`arXiv:1506.02395v1`), the intermediate display in the proof of Lemma 3
  prints `\ln^3 P` in place of `\ln^3(P/n)` before stating `< (8 / n^{3/2}) \ln^3(P/n)` on
  line 531; `integral_abs_statPhaseSummand_cube_lt` establishes the exact strict bound with
  `(log (P / n))^3`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1506_02395

/-! ### Section 3.1: Canonical i.i.d. uniform phase space -/

/-- Uniform probability measure on `(-π, π]` modeling each random phase coordinate `φ_n`. -/
def phaseMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi

/-- Definitional unfolding lemma for `phaseMeasure`. -/
theorem phaseMeasure_def :
    phaseMeasure = TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi := by rfl

/-- `phaseMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasurePhaseMeasure : IsProbabilityMeasure phaseMeasure := by
  rw [phaseMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (neg_lt_self Real.pi_pos)

/-- Infinite product probability measure on `ℕ → ℝ` with i.i.d. `phaseMeasure` coordinates. -/
def phaseSpaceMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ phaseMeasure)

/-- Definitional unfolding lemma for `phaseSpaceMeasure`. -/
theorem phaseSpaceMeasure_def :
    phaseSpaceMeasure = Measure.infinitePi (fun _ : ℕ ↦ phaseMeasure) := by rfl

/-- `phaseSpaceMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasurePhaseSpaceMeasure : IsProbabilityMeasure phaseSpaceMeasure := by
  rw [phaseSpaceMeasure_def]
  infer_instance

/-- Every coordinate evaluation `ω ↦ ω n` is measure-preserving from `phaseSpaceMeasure` to
`phaseMeasure`. -/
theorem measurePreserving_coord_phaseSpaceMeasure (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ ω n) phaseSpaceMeasure phaseMeasure := by
  rw [phaseSpaceMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ phaseMeasure) n

/-- Every coordinate projection `ω ↦ ω n` has law `phaseMeasure` under `phaseSpaceMeasure`. -/
theorem hasLaw_coord_phaseSpaceMeasure (n : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ ↦ ω n) phaseMeasure phaseSpaceMeasure :=
  (measurePreserving_coord_phaseSpaceMeasure n).hasLaw

/-- The coordinate projections `(fun ω ↦ ω n)_{n : ℕ}` are mutually independent under
`phaseSpaceMeasure`. -/
theorem iIndepFun_coord_phaseSpaceMeasure :
    ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) phaseSpaceMeasure := by
  rw [phaseSpaceMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

/-! ### Trigonometric moment helpers under `phaseMeasure` -/

private lemma integral_phaseMeasure_eq (g : ℝ → ℝ) :
    ∫ x, g x ∂phaseMeasure = (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, g x := by
  rw [phaseMeasure_def,
    TauCeti.Probability.integral_uniformMeasure (neg_le_self Real.pi_pos.le) g,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul]

private lemma integral_cos_add_phaseMeasure (a : ℝ) :
    ∫ x, Real.cos (a + x) ∂phaseMeasure = 0 := by
  rw [integral_phaseMeasure_eq]
  have hderiv : ∀ x ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun y : ℝ ↦ Real.sin (a + y)) (Real.cos (a + x)) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).const_add a).sin
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (a + x)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show a + -Real.pi = a - Real.pi by ring, Real.sin_add_pi, Real.sin_sub_pi, sub_self, mul_zero]

private lemma integral_cos_add_sq_phaseMeasure (a : ℝ) :
    ∫ x, Real.cos (a + x) ^ 2 ∂phaseMeasure = 1 / 2 := by
  rw [integral_phaseMeasure_eq]
  let F : ℝ → ℝ := fun y ↦ y / 2 + (1 / 4) * Real.sin (2 * (a + y))
  have hderiv : ∀ x ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Real.cos (a + x) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (a + y)) 2 x := by
      simpa using ((hasDerivAt_id x).const_add a).const_mul 2
    have h3 : HasDerivAt (fun y : ℝ ↦ (1 / 4) * Real.sin (2 * (a + y)))
        ((1 / 2) * Real.cos (2 * (a + x))) x := by
      refine (h2.sin.const_mul (1 / 4)).congr_deriv ?_
      ring
    refine (h1.add h3).congr_deriv ?_
    rw [Real.cos_sq]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (a + x) ^ 2) volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.add continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hsin_hi : Real.sin (2 * (a + Real.pi)) = Real.sin (2 * a) := by
    rw [show 2 * (a + Real.pi) = 2 * a + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hsin_lo : Real.sin (2 * (a + -Real.pi)) = Real.sin (2 * a) := by
    rw [show 2 * (a + -Real.pi) = 2 * a - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  rw [hsin_hi, hsin_lo]
  field_simp [Real.pi_ne_zero]
  ring

private lemma integral_abs_cos_add_cube_lt_one (a : ℝ) :
    ∫ x, |Real.cos (a + x)| ^ 3 ∂phaseMeasure < 1 := by
  have hint_cube : Integrable (fun x : ℝ ↦ |Real.cos (a + x)| ^ 3) phaseMeasure := by
    rw [phaseMeasure_def]
    exact TauCeti.Probability.integrable_uniformMeasure
      (((continuous_abs.comp (Real.continuous_cos.comp
        (continuous_const.add continuous_id))).pow 3).integrableOn_Ioc)
  have hint_sq : Integrable (fun x : ℝ ↦ Real.cos (a + x) ^ 2) phaseMeasure := by
    rw [phaseMeasure_def]
    exact TauCeti.Probability.integrable_uniformMeasure
      (((Real.continuous_cos.comp (continuous_const.add continuous_id)).pow 2).integrableOn_Ioc)
  have hle : ∫ x, |Real.cos (a + x)| ^ 3 ∂phaseMeasure ≤
      ∫ x, Real.cos (a + x) ^ 2 ∂phaseMeasure := by
    refine integral_mono hint_cube hint_sq fun x ↦ ?_
    calc
      |Real.cos (a + x)| ^ 3 = |Real.cos (a + x)| * |Real.cos (a + x)| ^ 2 := by ring
      _ ≤ 1 * |Real.cos (a + x)| ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)
      _ = Real.cos (a + x) ^ 2 := by rw [one_mul, sq_abs]
  linarith [integral_cos_add_sq_phaseMeasure a]

/-! ### Section 3.1–3.2: Stochastic phase and arc-length processes -/

/-- Individual randomized Riemann–Siegel phase summand
`2 / √n * log(√(T / (2π)) / n) * cos(ϑ(t) - t log n + π / 2 + ω n)`. -/
def statPhaseSummand (T t : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
    Real.cos (RiemannSiegel.theta t - t * Real.log n + Real.pi / 2 + ω n)

/-- Definitional unfolding lemma for `statPhaseSummand`. -/
theorem statPhaseSummand_def (T t : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    statPhaseSummand T t n ω =
      2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
        Real.cos (RiemannSiegel.theta t - t * Real.log n + Real.pi / 2 + ω n) := by rfl

/-- Randomized Riemann–Siegel phase process summing `statPhaseSummand T t n ω` over positive
integers `1 ≤ n < √(T / (2π))`. -/
def statPhaseProcess (T t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊, statPhaseSummand T t n ω

/-- Definitional unfolding lemma for `statPhaseProcess`. -/
theorem statPhaseProcess_def (T t : ℝ) (ω : ℕ → ℝ) :
    statPhaseProcess T t ω =
      ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊, statPhaseSummand T t n ω := by rfl

private lemma continuous_statPhaseSummand_time (T : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    Continuous (fun t ↦ statPhaseSummand T t n ω) := by
  simp_rw [statPhaseSummand_def]
  refine continuous_const.mul (Real.continuous_cos.comp ?_)
  exact ((RiemannSiegel.continuous_theta.sub
    (continuous_id.mul continuous_const)).add continuous_const).add continuous_const

/-- For every fixed `T : ℝ` and phase vector `ω : ℕ → ℝ`, the sample path
`t ↦ statPhaseProcess T t ω` is continuous on `ℝ`. -/
theorem continuous_statPhaseProcess (T : ℝ) (ω : ℕ → ℝ) :
    Continuous (fun t ↦ statPhaseProcess T t ω) := by
  simp_rw [statPhaseProcess_def]
  have hterm : ∀ n, Continuous (fun t ↦ statPhaseSummand T t n ω) := fun n ↦
    continuous_statPhaseSummand_time T n ω
  fun_prop

/-- Every sample path `t ↦ statPhaseProcess T t ω` is interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_statPhaseProcess (T a b : ℝ) (ω : ℕ → ℝ) :
    IntervalIntegrable (fun t ↦ statPhaseProcess T t ω) MeasureTheory.volume a b :=
  (continuous_statPhaseProcess T ω).intervalIntegrable a b

/-- Every arc-length integrand sample path `t ↦ √(1 + statPhaseProcess T t ω ^ 2)` is
interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_sqrt_one_add_statPhaseProcess_sq (T a b : ℝ) (ω : ℕ → ℝ) :
    IntervalIntegrable (fun t ↦ Real.sqrt (1 + statPhaseProcess T t ω ^ 2))
      MeasureTheory.volume a b :=
  (Real.continuous_sqrt.comp
    (continuous_const.add ((continuous_statPhaseProcess T ω).pow 2))).intervalIntegrable a b

/-- Randomized Riemann–Siegel arc-length process over `[T, T + U]`:
`∫ t in T..(T + U), √(1 + statPhaseProcess T t ω ^ 2)`. -/
def statArcProcess (T U : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∫ t in T..(T + U), Real.sqrt (1 + statPhaseProcess T t ω ^ 2)

/-- Definitional unfolding lemma for `statArcProcess`. -/
theorem statArcProcess_def (T U : ℝ) (ω : ℕ → ℝ) :
    statArcProcess T U ω = ∫ t in T..(T + U), Real.sqrt (1 + statPhaseProcess T t ω ^ 2) := by rfl

private lemma abs_statPhaseSummand_le (T t : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    |statPhaseSummand T t n ω| ≤
      |2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)| := by
  rw [statPhaseSummand_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma abs_statPhaseProcess_le (T t : ℝ) (ω : ℕ → ℝ) :
    |statPhaseProcess T t ω| ≤
      ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        |2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)| := by
  rw [statPhaseProcess_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ ↦ abs_statPhaseSummand_le T t n ω)

private lemma sqrt_one_add_statPhaseProcess_sq_le (T t : ℝ) (ω : ℕ → ℝ) :
    Real.sqrt (1 + statPhaseProcess T t ω ^ 2) ≤
      Real.sqrt (1 + (∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        |2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)|) ^ 2) := by
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
  rw [← sq_abs (statPhaseProcess T t ω)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_statPhaseProcess_le T t ω) 2

private lemma measurable_uncurry_statPhaseProcess (T : ℝ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) ↦ statPhaseProcess T p.1 p.2) := by
  simp_rw [statPhaseProcess_def, statPhaseSummand_def]
  refine Finset.measurable_sum _ fun n _ ↦
    measurable_const.mul (Real.continuous_cos.measurable.comp ?_)
  exact (((RiemannSiegel.continuous_theta.measurable.comp measurable_fst).sub
    (measurable_fst.mul measurable_const)).add measurable_const).add
    ((measurable_pi_apply n).comp measurable_snd)

/-- Measurability of `ω ↦ statPhaseSummand T t n ω`. -/
theorem measurable_statPhaseSummand (T t : ℝ) (n : ℕ) :
    Measurable (statPhaseSummand T t n) := by
  unfold statPhaseSummand
  exact measurable_const.mul
    (Real.continuous_cos.measurable.comp (measurable_const.add (measurable_pi_apply n)))

/-- Measurability of `ω ↦ statPhaseProcess T t ω`. -/
theorem measurable_statPhaseProcess (T t : ℝ) :
    Measurable (statPhaseProcess T t) := by
  unfold statPhaseProcess
  exact Finset.measurable_sum _ fun n _ ↦ measurable_statPhaseSummand T t n

private lemma integrable_uncurry_sqrt_one_add_statPhaseProcess_sq (T a b : ℝ) :
    Integrable (fun p : ℝ × (ℕ → ℝ) ↦ Real.sqrt (1 + statPhaseProcess T p.1 p.2 ^ 2))
      ((MeasureTheory.volume.restrict (Ioc a b)).prod phaseSpaceMeasure) := by
  let M : ℝ := Real.sqrt (1 + (∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
    |2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)|) ^ 2)
  have hmeas : Measurable (fun p : ℝ × (ℕ → ℝ) ↦
      Real.sqrt (1 + statPhaseProcess T p.1 p.2 ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((measurable_uncurry_statPhaseProcess T).pow_const 2))
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_one_add_statPhaseProcess_sq_le T p.1 p.2

/-- Integrability of `statArcProcess T U` with respect to `phaseSpaceMeasure`. -/
theorem integrable_statArcProcess (T U : ℝ) :
    Integrable (statArcProcess T U) phaseSpaceMeasure := by
  rcases le_total T (T + U) with hle | hge
  · have heq : statArcProcess T U = fun ω ↦
        ∫ t in Ioc T (T + U), Real.sqrt (1 + statPhaseProcess T t ω ^ 2) := by
      ext ω
      rw [statArcProcess_def, intervalIntegral.integral_of_le hle]
    rw [heq]
    exact (integrable_uncurry_sqrt_one_add_statPhaseProcess_sq T T (T + U)).swap.integral_prod_left
  · have heq : statArcProcess T U = fun ω ↦
        -(∫ t in Ioc (T + U) T, Real.sqrt (1 + statPhaseProcess T t ω ^ 2)) := by
      ext ω
      rw [statArcProcess_def, intervalIntegral.integral_of_ge hge]
    rw [heq]
    exact ((integrable_uncurry_sqrt_one_add_statPhaseProcess_sq T (T + U) T)
      |>.swap.integral_prod_left).neg

/-- Fubini expectation interchange for `statArcProcess T U` when `0 ≤ U`:
`∫ ω, statArcProcess T U ω ∂phaseSpaceMeasure =
  ∫ t in T..(T + U), ∫ ω, √(1 + statPhaseProcess T t ω ^ 2) ∂phaseSpaceMeasure`. -/
theorem integral_statArcProcess_eq (T U : ℝ) (hU : 0 ≤ U) :
    ∫ ω, statArcProcess T U ω ∂phaseSpaceMeasure =
      ∫ t in T..(T + U), ∫ ω, Real.sqrt (1 + statPhaseProcess T t ω ^ 2) ∂phaseSpaceMeasure := by
  have hle : T ≤ T + U := by linarith
  simp_rw [statArcProcess_def, intervalIntegral.integral_of_le hle]
  exact (MeasureTheory.integral_integral_swap
    (f := fun t ω ↦ Real.sqrt (1 + statPhaseProcess T t ω ^ 2))
    (integrable_uncurry_sqrt_one_add_statPhaseProcess_sq T T (T + U))).symm

/-! ### Section 4.1: Exact moments and asymptotic variance of `statPhaseProcess` -/

/-- Every summand `statPhaseSummand T t n` belongs to `L^p(phaseSpaceMeasure)` for all `p`. -/
theorem memLp_statPhaseSummand (T t : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (statPhaseSummand T t n) p phaseSpaceMeasure := by
  refine MemLp.of_bound (measurable_statPhaseSummand T t n).aestronglyMeasurable
    |2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)| (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_statPhaseSummand_le T t n ω

/-- `statPhaseProcess T t` belongs to `L^p(phaseSpaceMeasure)` for all `p`. -/
theorem memLp_statPhaseProcess (T t : ℝ) (p : ℝ≥0∞) :
    MemLp (statPhaseProcess T t) p phaseSpaceMeasure := by
  refine MemLp.of_bound (measurable_statPhaseProcess T t).aestronglyMeasurable
    (∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
      |2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)|)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_statPhaseProcess_le T t ω

/-- Integrability of `statPhaseSummand T t n` under `phaseSpaceMeasure`. -/
theorem integrable_statPhaseSummand (T t : ℝ) (n : ℕ) :
    Integrable (statPhaseSummand T t n) phaseSpaceMeasure :=
  memLp_one_iff_integrable.mp (memLp_statPhaseSummand T t n 1)

/-- Integrability of `statPhaseProcess T t` under `phaseSpaceMeasure`. -/
theorem integrable_statPhaseProcess (T t : ℝ) :
    Integrable (statPhaseProcess T t) phaseSpaceMeasure :=
  memLp_one_iff_integrable.mp (memLp_statPhaseProcess T t 1)

/-- Each randomized summand `statPhaseSummand T t n` has mean zero under `phaseSpaceMeasure`. -/
theorem integral_statPhaseSummand_eq_zero (T t : ℝ) (n : ℕ) :
    ∫ ω, statPhaseSummand T t n ω ∂phaseSpaceMeasure = 0 := by
  let c : ℝ := 2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)
  let a : ℝ := RiemannSiegel.theta t - t * Real.log n + Real.pi / 2
  have heq : statPhaseSummand T t n = fun ω ↦ c * Real.cos (a + ω n) :=
    funext fun ω ↦ statPhaseSummand_def T t n ω
  rw [heq, integral_const_mul]
  have hcomp : ∫ ω, Real.cos (a + ω n) ∂phaseSpaceMeasure =
      ∫ x, Real.cos (a + x) ∂phaseMeasure :=
    (hasLaw_coord_phaseSpaceMeasure n).integral_comp
      (f := fun x : ℝ ↦ Real.cos (a + x))
      (Real.continuous_cos.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  rw [hcomp, integral_cos_add_phaseMeasure, mul_zero]

/-- The randomized phase process `statPhaseProcess T t` has mean zero under `phaseSpaceMeasure`. -/
theorem integral_statPhaseProcess_eq_zero (T t : ℝ) :
    ∫ ω, statPhaseProcess T t ω ∂phaseSpaceMeasure = 0 := by
  simp_rw [statPhaseProcess_def]
  rw [integral_finsetSum _ fun n _ ↦ integrable_statPhaseSummand T t n]
  exact Finset.sum_eq_zero fun n _ ↦ integral_statPhaseSummand_eq_zero T t n

/-- Exact second moment of `statPhaseSummand T t n` for `1 ≤ n`:
`∫ ω, statPhaseSummand T t n ω ^ 2 ∂phaseSpaceMeasure =
  2 / n * (log (√(T / (2π)) / n)) ^ 2`. -/
theorem integral_statPhaseSummand_sq_eq {T : ℝ} (t : ℝ) {n : ℕ} (hn1 : 1 ≤ n) :
    ∫ ω, statPhaseSummand T t n ω ^ 2 ∂phaseSpaceMeasure =
      2 / (n : ℝ) * (Real.log (Real.sqrt (T / (2 * Real.pi)) / n)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let c : ℝ := 2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n)
  let a : ℝ := RiemannSiegel.theta t - t * Real.log n + Real.pi / 2
  have heq : (fun ω ↦ statPhaseSummand T t n ω ^ 2) = fun ω ↦ c ^ 2 * Real.cos (a + ω n) ^ 2 := by
    ext ω
    rw [statPhaseSummand_def]
    dsimp only [c, a]
    ring
  rw [heq, integral_const_mul]
  have hcomp : ∫ ω, Real.cos (a + ω n) ^ 2 ∂phaseSpaceMeasure =
      ∫ x, Real.cos (a + x) ^ 2 ∂phaseMeasure :=
    (hasLaw_coord_phaseSpaceMeasure n).integral_comp
      (f := fun x : ℝ ↦ Real.cos (a + x) ^ 2)
      (((Real.continuous_cos.comp (continuous_const.add continuous_id)).pow 2).aestronglyMeasurable)
  rw [hcomp, integral_cos_add_sq_phaseMeasure]
  dsimp only [c]
  rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
  field_simp [hn_pos.ne']

/-- Exact variance of `statPhaseSummand T t n` for `1 ≤ n`. -/
theorem variance_statPhaseSummand_eq {T : ℝ} (t : ℝ) {n : ℕ} (hn1 : 1 ≤ n) :
    ProbabilityTheory.variance (statPhaseSummand T t n) phaseSpaceMeasure =
      2 / (n : ℝ) * (Real.log (Real.sqrt (T / (2 * Real.pi)) / n)) ^ 2 := by
  rw [ProbabilityTheory.variance_of_integral_eq_zero
      (measurable_statPhaseSummand T t n).aemeasurable
      (integral_statPhaseSummand_eq_zero T t n),
    integral_statPhaseSummand_sq_eq t hn1]

private lemma iIndepFun_statPhaseSummand (T t : ℝ) :
    ProbabilityTheory.iIndepFun (fun n ↦ statPhaseSummand T t n) phaseSpaceMeasure := by
  let g : ℕ → ℝ → ℝ := fun n x ↦
    2 / Real.sqrt (n : ℝ) * Real.log (Real.sqrt (T / (2 * Real.pi)) / n) *
      Real.cos (RiemannSiegel.theta t - t * Real.log n + Real.pi / 2 + x)
  have hg : ∀ n, Measurable (g n) := fun n ↦
    measurable_const.mul (Real.continuous_cos.measurable.comp (measurable_const.add measurable_id))
  exact iIndepFun_coord_phaseSpaceMeasure.comp g hg

/-- Because `statPhaseProcess T t` has mean zero, its variance equals its second moment. -/
theorem variance_statPhaseProcess_eq_integral_sq (T t : ℝ) :
    ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure =
      ∫ ω, statPhaseProcess T t ω ^ 2 ∂phaseSpaceMeasure :=
  ProbabilityTheory.variance_of_integral_eq_zero
    (measurable_statPhaseProcess T t).aemeasurable (integral_statPhaseProcess_eq_zero T t)

/-- Exact variance formula for `statPhaseProcess T t` under `phaseSpaceMeasure`:
`Var(Φ₁) = 2 * ∑_{1 ≤ n < √(T / (2π))} (1 / n) * (log (√(T / (2π)) / n)) ^ 2`. -/
theorem variance_statPhaseProcess_eq (T t : ℝ) :
    ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure =
      2 * ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        (1 / (n : ℝ)) * (Real.log (Real.sqrt (T / (2 * Real.pi)) / n)) ^ 2 := by
  let s : Finset ℕ := Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊
  have hsum_fn : statPhaseProcess T t = ∑ n ∈ s, statPhaseSummand T t n := by
    ext ω
    simp [statPhaseProcess_def, s]
  rw [hsum_fn, ProbabilityTheory.IndepFun.variance_sum
    (fun n _ ↦ memLp_statPhaseSummand T t n 2)
    (fun i _ j _ hij ↦ (iIndepFun_statPhaseSummand T t).indepFun hij),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [variance_statPhaseSummand_eq t (Finset.mem_Ico.mp hn).1]
  ring

/-! ### Sum-integral comparison for `∑_{1 ≤ n < P} (1 / n) (log (P / n))^2` -/

private lemma antitoneOn_inv_mul_log_div_sq {P : ℝ} :
    AntitoneOn (fun x : ℝ ↦ (1 / x) * (Real.log (P / x)) ^ 2) (Icc 1 P) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := by linarith [hx.1]
  have hy_pos : 0 < y := by linarith [hy.1]
  have hP_pos : 0 < P := by linarith [hy.1, hy.2]
  have hdiv_ge1 : 1 ≤ P / y := (one_le_div hy_pos).mpr hy.2
  have hdiv_le : P / y ≤ P / x := div_le_div_of_nonneg_left hP_pos.le hx_pos hxy
  have hlog_le : Real.log (P / y) ≤ Real.log (P / x) :=
    Real.log_le_log (by positivity) hdiv_le
  exact mul_le_mul (one_div_le_one_div_of_le hx_pos hxy)
    (pow_le_pow_left₀ (Real.log_nonneg hdiv_ge1) hlog_le 2)
    (sq_nonneg _) (by positivity)

private lemma intervalIntegrable_inv_mul_log_div_sq {P a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ (1 / x) * (Real.log (P / x)) ^ 2) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine (continuousOn_const.div (continuousOn_id' (Icc a b)) fun x hx ↦ ?_).mul ?_
  · exact (by linarith [ha, hx.1] : x ≠ 0)
  · refine ContinuousOn.pow ?_ 2
    by_cases hP : P = 0
    · subst hP
      simpa using continuousOn_const
    · refine ContinuousOn.log
        (continuousOn_const.div (continuousOn_id' (Icc a b)) fun x hx ↦ ?_) fun x hx ↦ ?_
      · exact (by linarith [ha, hx.1] : x ≠ 0)
      · exact div_ne_zero hP (by linarith [ha, hx.1])

private lemma integral_inv_mul_log_div_sq_eq {P : ℝ} (hP : 1 ≤ P) :
    ∫ x in (1 : ℝ)..P, (1 / x) * (Real.log (P / x)) ^ 2 = (1 / 3) * (Real.log P) ^ 3 := by
  have hP_pos : 0 < P := by linarith
  let F : ℝ → ℝ := fun x ↦ -(1 / 3) * (Real.log (P / x)) ^ 3
  have hderiv : ∀ x ∈ uIcc 1 P,
      HasDerivAt F ((1 / x) * (Real.log (P / x)) ^ 2) x := fun x hx ↦ by
    rw [uIcc_of_le hP] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hev : (fun y : ℝ ↦ Real.log (P / y)) =ᶠ[𝓝 x] fun y : ℝ ↦ Real.log P - Real.log y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx_pos) fun y (hy : 0 < y) ↦
        Real.log_div hP_pos.ne' hy.ne'
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (P / y)) (0 - x⁻¹) x :=
      ((hasDerivAt_const x (Real.log P)).sub (Real.hasDerivAt_log hx_pos.ne')).congr_of_eventuallyEq
        hev
    refine ((hlog.pow 3).const_mul (-(1 / 3))).congr_deriv ?_
    field_simp [hx_pos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_inv_mul_log_div_sq le_rfl hP)]
  dsimp only [F]
  rw [div_self hP_pos.ne', Real.log_one, div_one]
  ring

private lemma integral_le_sum_inv_mul_log_div_sq {P : ℝ} (hP : 1 < P) :
    (1 / 3) * (Real.log P) ^ 3 ≤
      ∑ n ∈ Finset.Ico 1 ⌈P⌉₊, (1 / (n : ℝ)) * (Real.log (P / n)) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (1 / x) * (Real.log (P / x)) ^ 2
  have hN2 : 2 ≤ ⌈P⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hP)
  let m : ℕ := ⌈P⌉₊ - 1
  have hm1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = ⌈P⌉₊ := by omega
  have hm_lt : (m : ℝ) < P := Nat.lt_ceil.mp (by omega : m < ⌈P⌉₊)
  have hP_le : P ≤ (m : ℝ) + 1 := by
    have hceil : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
    rw [← hm_succ, Nat.cast_add, Nat.cast_one] at hceil
    exact hceil
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  rw [← integral_inv_mul_log_div_sq_eq hP.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_mul_log_div_sq le_rfl hm_real)
      (intervalIntegrable_inv_mul_log_div_sq hm_real hm_lt.le)]
  have hanti : AntitoneOn f (Icc (1 : ℕ) m) := by
    simpa [f] using antitoneOn_inv_mul_log_div_sq.mono (Icc_subset_Icc_right hm_lt.le)
  have hleft : ∫ x in (1 : ℝ)..(m : ℝ), f x ≤ ∑ k ∈ Finset.Ico 1 m, f k := by
    simpa using AntitoneOn.integral_le_sum_Ico hm1 hanti
  have hright : ∫ x in (m : ℝ)..P, f x ≤ f m := by
    have hmono : ∫ x in (m : ℝ)..P, f x ≤ ∫ _ in (m : ℝ)..P, f m :=
      intervalIntegral.integral_mono_on hm_lt.le
        (intervalIntegrable_inv_mul_log_div_sq hm_real hm_lt.le) intervalIntegrable_const
        fun x hx ↦ antitoneOn_inv_mul_log_div_sq ⟨hm_real, hm_lt.le⟩
          ⟨by linarith [hx.1], hx.2⟩ hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hfm_nn : 0 ≤ f m := by dsimp only [f]; positivity
    exact hmono.trans (mul_le_of_le_one_left hfm_nn (by linarith))
  calc
    (∫ x in (1 : ℝ)..(m : ℝ), f x) + ∫ x in (m : ℝ)..P, f x
        ≤ (∑ k ∈ Finset.Ico 1 m, f k) + f m := add_le_add hleft hright
    _ = ∑ k ∈ Finset.Ico 1 (m + 1), f k := (Finset.sum_Ico_succ_top hm1 (fun k : ℕ ↦ f k)).symm
    _ = ∑ n ∈ Finset.Ico 1 ⌈P⌉₊, (1 / (n : ℝ)) * (Real.log (P / n)) ^ 2 := by rw [hm_succ]

private lemma sum_inv_mul_log_div_sq_le_integral_add {P : ℝ} (hP : 1 < P) :
    ∑ n ∈ Finset.Ico 1 ⌈P⌉₊, (1 / (n : ℝ)) * (Real.log (P / n)) ^ 2 ≤
      (1 / 3) * (Real.log P) ^ 3 + (Real.log P) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (1 / x) * (Real.log (P / x)) ^ 2
  have hN2 : 2 ≤ ⌈P⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hP)
  let m : ℕ := ⌈P⌉₊ - 1
  have hm1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = ⌈P⌉₊ := by omega
  have hm_lt : (m : ℝ) < P := Nat.lt_ceil.mp (by omega : m < ⌈P⌉₊)
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsplit : ∑ k ∈ Finset.Ico 1 ⌈P⌉₊, f k =
      f (1 : ℕ) + ∑ j ∈ Finset.Ico 1 m, f ↑(j + 1) := by
    rw [← hm_succ, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1) (fun k : ℕ ↦ f k)]
    congr 1
    exact (Finset.sum_Ico_add' (fun k : ℕ ↦ f k) 1 m 1).symm
  have hanti : AntitoneOn f (Icc (1 : ℕ) m) := by
    simpa [f] using antitoneOn_inv_mul_log_div_sq.mono (Icc_subset_Icc_right hm_lt.le)
  have hsum_le : ∑ j ∈ Finset.Ico 1 m, f ↑(j + 1) ≤ ∫ x in (1 : ℝ)..(m : ℝ), f x := by
    simpa using AntitoneOn.sum_le_integral_Ico hm1 hanti
  have hint_nn : 0 ≤ ∫ x in (m : ℝ)..P, f x :=
    intervalIntegral.integral_nonneg hm_lt.le fun x hx ↦ by
      dsimp only [f]
      have : 0 < x := by linarith [hx.1]
      positivity
  have hint_le : ∫ x in (1 : ℝ)..(m : ℝ), f x ≤ (1 / 3) * (Real.log P) ^ 3 := by
    rw [← integral_inv_mul_log_div_sq_eq hP.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_mul_log_div_sq le_rfl hm_real)
        (intervalIntegrable_inv_mul_log_div_sq hm_real hm_lt.le)]
    exact le_add_of_nonneg_right hint_nn
  have hf1 : f (1 : ℕ) = (Real.log P) ^ 2 := by
    dsimp only [f]
    simp
  change ∑ k ∈ Finset.Ico 1 ⌈P⌉₊, f k ≤ (1 / 3) * (Real.log P) ^ 3 + (Real.log P) ^ 2
  rw [hsplit, hf1]
  linarith

private lemma one_lt_sqrt_div_two_pi {T : ℝ} (hT : 2 * Real.pi < T) :
    1 < Real.sqrt (T / (2 * Real.pi)) := by
  have hdiv : 1 < T / (2 * Real.pi) := (one_lt_div (by positivity)).mpr hT
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Explicit lower bound for `Var(statPhaseProcess T t)` when `2π < T`:
`2 / 3 * (log √(T / (2π))) ^ 3 ≤ Var(statPhaseProcess T t)`. -/
theorem variance_statPhaseProcess_ge {T : ℝ} (hT : 2 * Real.pi < T) (t : ℝ) :
    2 / 3 * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3 ≤
      ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure := by
  rw [variance_statPhaseProcess_eq]
  linarith [integral_le_sum_inv_mul_log_div_sq (one_lt_sqrt_div_two_pi hT)]

/-- Explicit upper bound for `Var(statPhaseProcess T t)` when `2π < T`:
`Var(statPhaseProcess T t) ≤
  2 / 3 * (log √(T / (2π))) ^ 3 + 2 * (log √(T / (2π))) ^ 2`. -/
theorem variance_statPhaseProcess_le {T : ℝ} (hT : 2 * Real.pi < T) (t : ℝ) :
    ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure ≤
      2 / 3 * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3 +
        2 * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 2 := by
  rw [variance_statPhaseProcess_eq]
  linarith [sum_inv_mul_log_div_sq_le_integral_add (one_lt_sqrt_div_two_pi hT)]

/-- Strict positivity of `Var(statPhaseProcess T t)` for all `2π < T` and `t : ℝ`. -/
theorem variance_statPhaseProcess_pos {T : ℝ} (hT : 2 * Real.pi < T) (t : ℝ) :
    0 < ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure := by
  have hlog : 0 < Real.log (Real.sqrt (T / (2 * Real.pi))) :=
    Real.log_pos (one_lt_sqrt_div_two_pi hT)
  exact lt_of_lt_of_le (by positivity) (variance_statPhaseProcess_ge hT t)

/-- Uniform `O((log √(T / (2π)))^2)` asymptotic error bound for `Var(statPhaseProcess T t)` on
`16 ≤ T`. -/
theorem exists_abs_variance_statPhaseProcess_sub_le :
    ∃ C > 0, ∀ T t : ℝ, 16 ≤ T →
      |ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure -
          2 / 3 * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3| ≤
        C * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 2 := by
  refine ⟨2, by norm_num, fun T t hT16 ↦ ?_⟩
  have hT : 2 * Real.pi < T := by linarith [Real.pi_le_four]
  have hlo := variance_statPhaseProcess_ge hT t
  have hhi := variance_statPhaseProcess_le hT t
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_log_sqrt_div_two_pi_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.sqrt (T / (2 * Real.pi)))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity)))

/-- Uniform convergence in `t : ℝ` of the variance ratio
`Var(statPhaseProcess T t) / (2 / 3 * (log √(T / (2π))) ^ 3)` to `1` as `T → ∞`. -/
theorem tendsto_variance_statPhaseProcess_div_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      |ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure /
          (2 / 3 * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3) - 1| < ε := by
  have hinv : Tendsto (fun T : ℝ ↦ 3 * (Real.log (Real.sqrt (T / (2 * Real.pi))))⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_log_sqrt_div_two_pi_atTop).const_mul 3
  filter_upwards [eventually_gt_atTop (2 * Real.pi), (tendsto_order.mp hinv).2 ε hε]
    with T hT hTε t
  let L : ℝ := Real.log (Real.sqrt (T / (2 * Real.pi)))
  have hL_pos : 0 < L := Real.log_pos (one_lt_sqrt_div_two_pi hT)
  have hden_pos : 0 < 2 / 3 * L ^ 3 := by positivity
  have hlo := variance_statPhaseProcess_ge hT t
  have hhi := variance_statPhaseProcess_le hT t
  have hsub : |ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure /
        (2 / 3 * L ^ 3) - 1| ≤ 3 * L⁻¹ := by
    rw [div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos,
      abs_of_nonneg (sub_nonneg.mpr hlo)]
    calc
      (ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure - 2 / 3 * L ^ 3) /
          (2 / 3 * L ^ 3)
          ≤ (2 * L ^ 2) / (2 / 3 * L ^ 3) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      _ = 3 * L⁻¹ := by field_simp [hL_pos.ne']
  exact lt_of_le_of_lt hsub hTε

/-- Along any time-evaluation trajectory `t : ℝ → ℝ`,
`Var(statPhaseProcess T (t T)) / (2 / 3 * (log √(T / (2π))) ^ 3) → 1` as `T → ∞`. -/
theorem tendsto_variance_statPhaseProcess_div_atTop (t : ℝ → ℝ) :
    Tendsto
      (fun T : ℝ ↦ ProbabilityTheory.variance (statPhaseProcess T (t T)) phaseSpaceMeasure /
        (2 / 3 * (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_variance_statPhaseProcess_div_uniform hε] with T hT
  simpa [Real.dist_eq] using hT (t T)

/-- Along integer heights `n : ℕ` for any sequence `t : ℕ → ℝ`,
`Var(statPhaseProcess n (t n)) / (2 / 3 * (log √(n / (2π))) ^ 3) → 1` as `n → ∞`. -/
theorem tendsto_variance_statPhaseProcess_div (t : ℕ → ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.variance (statPhaseProcess (n : ℝ) (t n)) phaseSpaceMeasure /
          (2 / 3 * (Real.log (Real.sqrt ((n : ℝ) / (2 * Real.pi)))) ^ 3))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (tendsto_variance_statPhaseProcess_div_uniform hε)] with n hn
  simpa [Real.dist_eq] using hn (t n)

/-! ### Section 4.2: Lyapunov third-moment bound and central limit theorem -/

/-- Summability of the `3 / 2`-Dirichlet series `∑' n : ℕ, ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹`. -/
theorem summable_nat_add_one_rpow_three_halves_inv :
    Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) 1).mpr hp
  simpa [Nat.cast_add, Nat.cast_one] using hshift

/-- Strict third absolute moment bound for each active summand `1 ≤ n < √(T / (2π))`:
`∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
  8 / n ^ (3 / 2) * (log (√(T / (2π)) / n)) ^ 3`. -/
theorem integral_abs_statPhaseSummand_cube_lt {T : ℝ} (t : ℝ) {n : ℕ} (hn1 : 1 ≤ n)
    (hnP : (n : ℝ) < Real.sqrt (T / (2 * Real.pi))) :
    ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
      8 / (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (Real.sqrt (T / (2 * Real.pi)) / n)) ^ 3 := by
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (P / n) := Real.log_pos ((one_lt_div hn_pos).mpr hnP)
  let c : ℝ := 2 / Real.sqrt (n : ℝ) * Real.log (P / n)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let a : ℝ := RiemannSiegel.theta t - t * Real.log n + Real.pi / 2
  have hsqrt_cube : (Real.sqrt (n : ℝ)) ^ 3 = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * (3 : ℕ) = (3 / 2 : ℝ) by norm_num]
  have hc_cube : c ^ 3 = 8 / (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (P / n)) ^ 3 := by
    dsimp only [c]
    rw [mul_pow, div_pow, hsqrt_cube]
    norm_num
  have heq : (fun ω ↦ |statPhaseSummand T t n ω| ^ 3) =
      fun ω ↦ c ^ 3 * |Real.cos (a + ω n)| ^ 3 := by
    ext ω
    rw [statPhaseSummand_def]
    dsimp only [P, c, a]
    rw [abs_mul, abs_of_pos hc_pos, mul_pow]
  rw [heq, integral_const_mul]
  have hcomp : ∫ ω, |Real.cos (a + ω n)| ^ 3 ∂phaseSpaceMeasure =
      ∫ x, |Real.cos (a + x)| ^ 3 ∂phaseMeasure :=
    (hasLaw_coord_phaseSpaceMeasure n).integral_comp
      (f := fun x : ℝ ↦ |Real.cos (a + x)| ^ 3)
      (((continuous_abs.comp (Real.continuous_cos.comp
        (continuous_const.add continuous_id))).pow 3).aestronglyMeasurable)
  rw [hcomp, ← hc_cube]
  exact mul_lt_of_lt_one_right (pow_pos hc_pos 3) (integral_abs_cos_add_cube_lt_one a)

/-- Row-sum third absolute moment bound for `2π < T`:
`∑_{1 ≤ n < √(T / (2π))} ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
  (8 * ∑' n : ℕ, ((n + 1) ^ (3 / 2))⁻¹) * (log √(T / (2π))) ^ 3`. -/
theorem sum_integral_abs_statPhaseSummand_cube_lt {T : ℝ} (hT : 2 * Real.pi < T) (t : ℝ) :
    ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
      (8 * ∑' n : ℕ, ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
        (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3 := by
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  have hP1 : 1 < P := one_lt_sqrt_div_two_pi hT
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  let s : Finset ℕ := Finset.Ico 1 ⌈P⌉₊
  have hs_ne : s.Nonempty :=
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_ceil.mpr (by exact_mod_cast hP1)⟩⟩
  have hterm_lt : ∀ n ∈ s,
      ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
        8 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (Real.log P) ^ 3 := by
    intro n hn
    obtain ⟨hn1, hn_ceil⟩ := Finset.mem_Ico.mp hn
    have hnP : (n : ℝ) < P := Nat.lt_ceil.mp hn_ceil
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_nn : 0 ≤ Real.log (P / n) := Real.log_nonneg ((one_le_div hn_pos).mpr hnP.le)
    have hlog_le : Real.log (P / n) ≤ Real.log P :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) hn_real)
    refine (integral_abs_statPhaseSummand_cube_lt t hn1 hnP).trans_le ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 3) (by positivity)
  have hsum1 : ∑ n ∈ s, ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
      (8 * ∑ n ∈ s, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (Real.log P) ^ 3 := by
    calc
      ∑ n ∈ s, ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure
          < ∑ n ∈ s, 8 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (Real.log P) ^ 3 :=
        Finset.sum_lt_sum_of_nonempty hs_ne hterm_lt
      _ = (8 * ∑ n ∈ s, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (Real.log P) ^ 3 := by
        rw [Finset.mul_sum, Finset.sum_mul]
  have hsum_le_tsum : ∑ n ∈ s, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      ∑' n : ℕ, ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have hrew : ∑ n ∈ Finset.Ico 1 ⌈P⌉₊, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
        ∑ m ∈ Finset.range (⌈P⌉₊ - 1), ((m + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [add_comm 1 m, Nat.cast_add, Nat.cast_one]
    dsimp only [s]
    rw [hrew]
    exact summable_nat_add_one_rpow_three_halves_inv.sum_le_tsum _ fun _ _ ↦ by positivity
  exact hsum1.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_le_tsum (by norm_num)) (by positivity))

/-- Explicit Lyapunov third-moment ratio inequality for `2π < T`:
`(√(Var(Φ₁)) ^ 3)⁻¹ * ∑_{1 ≤ n < P} E(|X_n| ^ 3) <
  2 * (8 * ∑' n : ℕ, ((n + 1) ^ (3 / 2))⁻¹) * ((log P) ^ 3 / (log P) ^ (9 / 2))`. -/
theorem lyapunov_ratio_statPhaseProcess_lt {T : ℝ} (hT : 2 * Real.pi < T) (t : ℝ) :
    (Real.sqrt (ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure) ^ 3)⁻¹ *
        ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
          ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure <
      2 * (8 * ∑' n : ℕ, ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
        ((Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ 3 /
          (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ (9 / 2 : ℝ)) := by
  let P : ℝ := Real.sqrt (T / (2 * Real.pi))
  let L : ℝ := Real.log P
  have hL_pos : 0 < L := Real.log_pos (one_lt_sqrt_div_two_pi hT)
  let V : ℝ := ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure
  have hV_ge : 2 / 3 * L ^ 3 ≤ V := variance_statPhaseProcess_ge hT t
  have hsqrt_ge : Real.sqrt (2 / 3) * L ^ (3 / 2 : ℝ) ≤ Real.sqrt V := by
    have heq : Real.sqrt (2 / 3 * L ^ 3) = Real.sqrt (2 / 3) * L ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (L ^ 3), ← Real.rpow_natCast L 3,
        ← Real.rpow_mul hL_pos.le, show (3 : ℕ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num]
    rw [← heq]
    exact Real.sqrt_le_sqrt hV_ge
  have hc_gt_half : (1 / 2 : ℝ) < (Real.sqrt (2 / 3)) ^ 3 := by
    have hsq : (1 / 2 : ℝ) ^ 2 < ((Real.sqrt (2 / 3)) ^ 3) ^ 2 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [show 0 ≤ (Real.sqrt (2 / 3)) ^ 3 by positivity]
  have hL_rpow_cube : (L ^ (3 / 2 : ℝ)) ^ 3 = L ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 3, ← Real.rpow_mul hL_pos.le,
      show (3 / 2 : ℝ) * (3 : ℕ) = (9 / 2 : ℝ) by norm_num]
  have hB3_gt : (1 / 2) * L ^ (9 / 2 : ℝ) < Real.sqrt V ^ 3 := by
    calc
      (1 / 2 : ℝ) * L ^ (9 / 2 : ℝ)
          < (Real.sqrt (2 / 3)) ^ 3 * (L ^ (3 / 2 : ℝ)) ^ 3 := by
        rw [hL_rpow_cube]
        exact mul_lt_mul_of_pos_right hc_gt_half (Real.rpow_pos_of_pos hL_pos _)
      _ = (Real.sqrt (2 / 3) * L ^ (3 / 2 : ℝ)) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ Real.sqrt V ^ 3 := pow_le_pow_left₀ (by positivity) hsqrt_ge 3
  have hinv_lt : (Real.sqrt V ^ 3)⁻¹ < 2 / L ^ (9 / 2 : ℝ) := by
    have hhalf_pos : 0 < (1 / 2) * L ^ (9 / 2 : ℝ) := by positivity
    calc
      (Real.sqrt V ^ 3)⁻¹ < ((1 / 2) * L ^ (9 / 2 : ℝ))⁻¹ :=
        inv_strictAnti₀ hhalf_pos hB3_gt
      _ = 2 / L ^ (9 / 2 : ℝ) := by field_simp [(Real.rpow_pos_of_pos hL_pos _).ne']
  let S : ℝ := ∑ n ∈ Finset.Ico 1 ⌈P⌉₊, ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  let A : ℝ := 8 * ∑' n : ℕ, ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS_lt : S < A * L ^ 3 := sum_integral_abs_statPhaseSummand_cube_lt hT t
  calc
    (Real.sqrt V ^ 3)⁻¹ * S
        ≤ (2 / L ^ (9 / 2 : ℝ)) * S := mul_le_mul_of_nonneg_right hinv_lt.le hS_nn
    _ < (2 / L ^ (9 / 2 : ℝ)) * (A * L ^ 3) :=
        mul_lt_mul_of_pos_left hS_lt (by positivity)
    _ = 2 * A * (L ^ 3 / L ^ (9 / 2 : ℝ)) := by ring

/-- Uniform convergence in `t : ℝ` of the Lyapunov third-moment ratio of `statPhaseProcess T t` to
`0` as `T → ∞`. -/
theorem tendsto_lyapunov_ratio_statPhaseProcess_zero_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      (Real.sqrt (ProbabilityTheory.variance (statPhaseProcess T t) phaseSpaceMeasure) ^ 3)⁻¹ *
        ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
          ∫ ω, |statPhaseSummand T t n ω| ^ 3 ∂phaseSpaceMeasure < ε := by
  let A : ℝ := 8 * ∑' n : ℕ, ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hbound_zero : Tendsto
      (fun T : ℝ ↦ 2 * A * ((Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ (3 / 2 : ℝ))⁻¹)
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun T : ℝ ↦ (Real.log (Real.sqrt (T / (2 * Real.pi)))) ^ (3 / 2 : ℝ))
        atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_sqrt_div_two_pi_atTop
    simpa using (tendsto_inv_atTop_zero.comp hrpow).const_mul (2 * A)
  filter_upwards [eventually_gt_atTop (2 * Real.pi), (tendsto_order.mp hbound_zero).2 ε hε]
    with T hT hTε t
  let L : ℝ := Real.log (Real.sqrt (T / (2 * Real.pi)))
  have hL_pos : 0 < L := Real.log_pos (one_lt_sqrt_div_two_pi hT)
  have hratio : L ^ 3 / L ^ (9 / 2 : ℝ) = (L ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast L 3, ← Real.rpow_sub hL_pos,
      show (3 : ℕ) - (9 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hL_pos.le]
  exact (lyapunov_ratio_statPhaseProcess_lt hT t).trans
    (by simpa only [A, L, hratio] using hTε)

/-- Along any time-evaluation trajectory `t : ℝ → ℝ`, the Lyapunov third-moment ratio of
`statPhaseProcess T (t T)` converges to `0` as `T → ∞`. -/
theorem tendsto_lyapunov_ratio_statPhaseProcess_zero (t : ℝ → ℝ) :
    Tendsto
      (fun T : ℝ ↦
        (Real.sqrt (ProbabilityTheory.variance
          (statPhaseProcess T (t T)) phaseSpaceMeasure) ^ 3)⁻¹ *
          ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
            ∫ ω, |statPhaseSummand T (t T) n ω| ^ 3 ∂phaseSpaceMeasure)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_lyapunov_ratio_statPhaseProcess_zero_uniform hε] with T hT
  have hnn : 0 ≤ (Real.sqrt (ProbabilityTheory.variance
        (statPhaseProcess T (t T)) phaseSpaceMeasure) ^ 3)⁻¹ *
      ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T / (2 * Real.pi))⌉₊,
        ∫ ω, |statPhaseSummand T (t T) n ω| ^ 3 ∂phaseSpaceMeasure :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hT (t T)

/-- **Standardized Lyapunov central limit theorem for `statPhaseProcess`**: for any sequence
`T : ℕ → ℝ` tending to `+∞`, any sequence of evaluation points `t : ℕ → ℝ`, and any standard
normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`), the standardized phase sums
`(√(Var(statPhaseProcess (T k) (t k))))⁻¹ * statPhaseProcess (T k) (t k) ω` converge in
distribution under `phaseSpaceMeasure` to `Z`. -/
theorem tendstoInDistribution_std_statPhaseProcess {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (t : ℕ → ℝ)
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P') :
    MeasureTheory.TendstoInDistribution
      (fun k ω ↦ (Real.sqrt (ProbabilityTheory.variance
        (statPhaseProcess (T k) (t k)) phaseSpaceMeasure))⁻¹ *
        statPhaseProcess (T k) (t k) ω)
      atTop Z (fun _ ↦ phaseSpaceMeasure) P' := by
  let m : ℕ → ℕ := fun k ↦ ⌈Real.sqrt (T k / (2 * Real.pi))⌉₊ - 1
  let s : ℕ → ℝ := fun k ↦
    (Real.sqrt (ProbabilityTheory.variance (statPhaseProcess (T k) (t k)) phaseSpaceMeasure))⁻¹
  let X : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun k j ω ↦ s k * statPhaseSummand (T k) (t k) (j + 1) ω
  have hrpow3 : ∀ u : ℝ, 0 ≤ u → u ^ (2 + (1 : ℝ)) = u ^ 3 := fun u _ ↦ by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsum_eq : (fun k ω ↦ s k * statPhaseProcess (T k) (t k) ω) =
      fun k ω ↦ ∑ j ∈ Finset.range (m k), X k j ω := by
    ext k ω
    dsimp only [m, X]
    rw [statPhaseProcess_def, Finset.mul_sum]
    rcases Nat.eq_zero_or_pos ⌈Real.sqrt (T k / (2 * Real.pi))⌉₊ with hzero | hpos
    · rw [hzero]
      simp
    · rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j]
  have hmeas : ∀ k, ∀ j < m k, AEStronglyMeasurable (X k j) phaseSpaceMeasure := fun k j _ ↦
    ((measurable_statPhaseSummand (T k) (t k) (j + 1)).const_mul (s k)).aestronglyMeasurable
  have hint : ∀ k, ∀ j < m k,
      Integrable (fun ω ↦ |X k j ω| ^ (2 + (1 : ℝ))) phaseSpaceMeasure := fun k j _ ↦ by
    let B : ℝ := |s k| * |2 / Real.sqrt ((j + 1 : ℕ) : ℝ) *
      Real.log (Real.sqrt (T k / (2 * Real.pi)) / (j + 1 : ℕ))|
    have hXm : Measurable (fun ω ↦ |X k j ω| ^ (2 + (1 : ℝ))) :=
      (continuous_abs.measurable.comp
        ((measurable_statPhaseSummand (T k) (t k) (j + 1)).const_mul (s k))).pow_const _
    refine (integrable_const (B ^ 3)).mono' hXm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [hrpow3 _ (abs_nonneg _), Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
    dsimp only [X, B]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_statPhaseSummand_le (T k) (t k) (j + 1) ω) (abs_nonneg _)
  have hlyap : Tendsto
      (fun k ↦ ∑ j ∈ Finset.range (m k), ∫ ω, |X k j ω| ^ (2 + (1 : ℝ)) ∂phaseSpaceMeasure)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hT.eventually (tendsto_lyapunov_ratio_statPhaseProcess_zero_uniform hε)]
      with k hk_lt
    have hsk_nn : 0 ≤ s k := by dsimp only [s]; positivity
    have hrow_eq : ∑ j ∈ Finset.range (m k), ∫ ω, |X k j ω| ^ (2 + (1 : ℝ)) ∂phaseSpaceMeasure =
        (Real.sqrt (ProbabilityTheory.variance
          (statPhaseProcess (T k) (t k)) phaseSpaceMeasure) ^ 3)⁻¹ *
          ∑ n ∈ Finset.Ico 1 ⌈Real.sqrt (T k / (2 * Real.pi))⌉₊,
            ∫ ω, |statPhaseSummand (T k) (t k) n ω| ^ 3 ∂phaseSpaceMeasure := by
      have hterm : ∀ j ∈ Finset.range (m k),
          ∫ ω, |X k j ω| ^ (2 + (1 : ℝ)) ∂phaseSpaceMeasure =
            s k ^ 3 * ∫ ω, |statPhaseSummand (T k) (t k) (j + 1) ω| ^ 3 ∂phaseSpaceMeasure := by
        intro j _
        have hpt : (fun ω ↦ |X k j ω| ^ (2 + (1 : ℝ))) =
            fun ω ↦ s k ^ 3 * |statPhaseSummand (T k) (t k) (j + 1) ω| ^ 3 := by
          ext ω
          rw [hrpow3 _ (abs_nonneg _)]
          dsimp only [X]
          rw [abs_mul, abs_of_nonneg hsk_nn, mul_pow]
        rw [hpt, integral_const_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      congr 1
      · dsimp only [s]; rw [inv_pow]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_comm 1 j]
    have hnn : 0 ≤ ∑ j ∈ Finset.range (m k),
        ∫ ω, |X k j ω| ^ (2 + (1 : ℝ)) ∂phaseSpaceMeasure :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hrow_eq]
    exact hk_lt (t k)
  have hindep : ∀ k,
      ProbabilityTheory.iIndepFun ((Finset.range (m k)).restrict (X k)) phaseSpaceMeasure := by
    intro k
    have hshift : ProbabilityTheory.iIndepFun
        (fun j ↦ statPhaseSummand (T k) (t k) (j + 1)) phaseSpaceMeasure :=
      (iIndepFun_statPhaseSummand (T k) (t k)).precomp Nat.succ_injective
    have hX_indep : ProbabilityTheory.iIndepFun (X k) phaseSpaceMeasure :=
      hshift.comp (fun _ y ↦ s k * y) (fun _ ↦ measurable_const.mul measurable_id)
    exact hX_indep.restrict (Finset.range (m k))
  have hmean : ∀ k, ∀ j < m k, ∫ ω, X k j ω ∂phaseSpaceMeasure = 0 := fun k j _ ↦ by
    dsimp only [X]
    rw [integral_const_mul, integral_statPhaseSummand_eq_zero, mul_zero]
  have hvar : Tendsto
      (fun k ↦ ∑ j ∈ Finset.range (m k), ∫ ω, X k j ω ^ 2 ∂phaseSpaceMeasure)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop (2 * Real.pi))] with k hk_gt
    symm
    have hV_pos : 0 < ProbabilityTheory.variance
        (statPhaseProcess (T k) (t k)) phaseSpaceMeasure :=
      variance_statPhaseProcess_pos hk_gt (t k)
    have hterm : ∀ j ∈ Finset.range (m k),
        ∫ ω, X k j ω ^ 2 ∂phaseSpaceMeasure =
          s k ^ 2 * ∫ ω, statPhaseSummand (T k) (t k) (j + 1) ω ^ 2 ∂phaseSpaceMeasure := by
      intro j _
      have hpt : (fun ω ↦ X k j ω ^ 2) =
          fun ω ↦ s k ^ 2 * statPhaseSummand (T k) (t k) (j + 1) ω ^ 2 := by
        ext ω; dsimp only [X]; ring
      rw [hpt, integral_const_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_sq : ∑ j ∈ Finset.range (m k),
          ∫ ω, statPhaseSummand (T k) (t k) (j + 1) ω ^ 2 ∂phaseSpaceMeasure =
        ProbabilityTheory.variance (statPhaseProcess (T k) (t k)) phaseSpaceMeasure := by
      rw [variance_statPhaseProcess_eq, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j, integral_statPhaseSummand_sq_eq (t k) (Nat.succ_pos j)]
      ring
    rw [hsum_sq]
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hV_pos.le, inv_mul_cancel₀ hV_pos.ne', NNReal.coe_one]
  change MeasureTheory.TendstoInDistribution (fun k ω ↦ s k * statPhaseProcess (T k) (t k) ω)
    atTop Z (fun _ ↦ phaseSpaceMeasure) P'
  rw [hsum_eq]
  exact ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov zero_lt_one hmeas hint hlyap
    hindep hmean hvar hZ

/-- Canonical specialization of `tendstoInDistribution_std_statPhaseProcess` to the identity random
variable on `(ℝ, gaussianReal 0 1)`, witnessing non-vacuous Gaussian convergence in distribution
without external random-variable binders. -/
theorem tendstoInDistribution_std_statPhaseProcess_id {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (t : ℕ → ℝ) :
    MeasureTheory.TendstoInDistribution
      (fun k ω ↦ (Real.sqrt (ProbabilityTheory.variance
        (statPhaseProcess (T k) (t k)) phaseSpaceMeasure))⁻¹ *
        statPhaseProcess (T k) (t k) ω)
      atTop id (fun _ ↦ phaseSpaceMeasure) (ProbabilityTheory.gaussianReal 0 1) :=
  tendstoInDistribution_std_statPhaseProcess hT t ProbabilityTheory.HasLaw.id

end Papers.arxiv_1506_02395

end
