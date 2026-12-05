module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José de Jesús Hernández Serda, "On the
   classificaction of irrational numbers", arXiv:1506.00144 (v2),
   https://arxiv.org/abs/1506.00144v2. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.RingTheory.Algebraic.Basic
public import Papers.arxiv_1506_00144.Defs
public import Papers.arxiv_1506_00144.EulerExample
public import Papers.arxiv_1506_00144.LyapunovBrjuno

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Circle.ConvergentError
import PaperLib.NumberTheory.DiophantineApproximation.MinimalTypeIndex
import PaperLib.Probability.Ergodic.ErgodicDecomposition
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Papers.arxiv_1506_00144.GaussErgodic

/-!
# Gauss-Invariant Measures, Ergodic Decomposition, and Typical Diophantine Numbers

This module formalizes the ergodic and measure-theoretic results of `arXiv:1506.00144` (*On the
classification of irrational numbers*, by José de Jesús Hernández Serda) under standard Lean
axioms, together with the upper Lyapunov exponent divergence of Euler's constant `e`.

## Main declarations

- `upperLyapunovExp_exp_one_eq_top`: divergence `λ⁺(e) = ⊤` for Euler's constant `e`.
- `integrable_log_abs_gaussDeriv_iff_measureLyapunovExp_lt_top`,
  `measureLyapunovExp_eq_ofReal_measureLyapunovExpReal`: equivalence between `μ`-integrability of
  `log |G'|` and `λ_μ < ∞`, and agreement between Lebesgue and Bochner integrals for `μ ∈ ℳ_G`.
- `ae_hasLyapunovExp_eq_measureLyapunovExpReal_of_ergodic`: Birkhoff's ergodic theorem for ergodic
  `μ ∈ ℳ_G` with `λ_μ < ∞`.
- `ae_irrational_mem_diophantineAll_of_isGaussInvariantProb`,
  `measure_rat_eq_zero_of_isGaussInvariantProb_zero`,
  `ae_mem_diophantineAll_of_isGaussInvariantProb_of_zero`: Fishman–Simmons–Urbański corollary via
  ergodic decomposition (`λ_μ < ∞` implies `μ`-a.e. irrational belongs to `D(+)`), plus vanishing
  of rational mass whenever `μ {0} = 0`.
- `isGaussInvariantProb_gaussMeasure`, `ergodic_gaussMeasure`,
  `gaussMeasure_real_eq_inv_log_two_mul_integral`,
  `eq_gaussMeasure_of_isGaussInvariantProb_ac_volume`, `measureLyapunovExpReal_gaussMeasure`,
  `measureLyapunovExp_gaussMeasure_lt_top`, `measureLyapunovExp_gaussMeasure`,
  `ae_gaussMeasure_hasLyapunovExp`: Gauss measure `μ_g` is the unique ergodic Gauss-invariant
  probability measure absolutely continuous with respect to Lebesgue measure on `[0, 1]`, with
  density `(log 2)⁻¹ (1 + x)⁻¹` and `λ_{μ_g} = π² / (6 log 2)`.
- `ae_volume_Icc_mem_diophantineAll`, `ae_volume_mem_diophantineAll`,
  `volume_isAlgebraic_eq_zero`, `volume_Icc_isBoundedType_eq_zero`, `volume_isBoundedType_eq_zero`,
  `ae_volume_Icc_typical_diophantineAll`: full Lebesgue measure of `D(+)` and of the typical
  transcendental, unbounded-type numbers in `[0, 1]` with Lyapunov exponent `π² / (6 log 2)`.
- `exists_gaussInvariantProb_witness`: joint non-vacuity witness for ergodic Gauss-invariant
  probability measures, instantiated by `GenContFract.gaussMeasure`.

## Source correspondence

- `main.tex:174, 178-185`: Divergence `λ⁺(e) = ∞` for Euler's constant `e`.
- `main.tex:145-146, 189-190`: Gauss-invariant probability measures `ℳ_G`, measure Lyapunov
  exponent `λ_μ`, and Birkhoff's ergodic theorem for ergodic `μ ∈ ℳ_G`.
- `main.tex:194-197`: Corollary (`\label{Lyapunov_measure}`, Fishman–Simmons–Urbański Thm. 2.1):
  if `μ ∈ ℳ_G` has `λ_μ < ∞`, then `μ`-almost every irrational number lies in `D(+)`.
- `main.tex:199-201`: Uniqueness and ergodicity of Gauss measure `μ_g`, density formula
  `μ_g(E) = (log 2)⁻¹ ∫_E (1 + x)⁻¹ dx`, `λ_{μ_g} = π² / (6 log 2)`, full Lebesgue measure of
  `D(+)`, null measure of algebraic and bounded-type numbers, and full Lebesgue measure of typical
  transcendental unbounded-type numbers in `D(+)`.
-/

namespace Papers.arxiv_1506_00144

open Filter MeasureTheory Set
open scoped ENNReal Topology

public section

/-! ### 1. Upper Lyapunov Exponent of Euler's Constant `e` -/

private lemma rat_den_intCast_add_dvd (m : ℤ) (r : ℚ) : ((m : ℚ) + r).den ∣ r.den := by
  have hr : (m : ℚ) + r = Rat.divInt (m * (r.den : ℤ) + r.num) (r.den : ℤ) := by
    rw [Rat.divInt_eq_div]
    have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hd, Rat.num_div_den]
  rw [hr]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd (m * (r.den : ℤ) + r.num) (r.den : ℤ))

private lemma rat_den_intCast_add (m : ℤ) (r : ℚ) : ((m : ℚ) + r).den = r.den :=
  Nat.dvd_antisymm (rat_den_intCast_add_dvd m r) <| by
    have h := rat_den_intCast_add_dvd (-m) ((m : ℚ) + r)
    rw [Int.cast_neg, ← add_assoc, neg_add_cancel, zero_add] at h
    exact h

private lemma den_convergent_fract (ξ : ℝ) (n : ℕ) :
    ((Int.fract ξ).convergent n).den = (ξ.convergent n).den := by
  cases n with
  | zero =>
    rw [Real.convergent_zero, Real.convergent_zero]
    simp
  | succ n =>
    rw [Real.convergent_succ ξ n, Real.convergent_succ (Int.fract ξ) n,
      Int.floor_fract, Int.fract_fract, Int.cast_zero, zero_add]
    exact (rat_den_intCast_add ⌊ξ⌋ _).symm

/-- Euler's constant `e` has infinite upper Lyapunov exponent `λ⁺(e) = ⊤`. -/
theorem upperLyapunovExp_exp_one_eq_top : upperLyapunovExp (Real.exp 1) = ⊤ := by
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have hmem : Int.fract (Real.exp 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hirr : Irrational (Int.fract (Real.exp 1)) := by
    intro ⟨q, hq⟩
    rw [Int.fract] at hq
    exact irrational_exp_one ⟨q + (⌊Real.exp 1⌋ : ℚ), by push_cast; linarith⟩
  rw [upperLyapunovExp_eq_upperLyapunovExp_fract_of_one_lt he1,
    upperLyapunovExp_eq_limsup_two_mul_log_den hmem hirr]
  simp_rw [den_convergent_fract (Real.exp 1)]
  exact limsup_two_div_mul_log_den_exp_one

/-! ### 2. Integrability and Bochner/Lebesgue Bridge for `μ ∈ ℳ_G` -/

private lemma restrict_Icc_eq_self {μ : Measure ℝ} (hμ : IsGaussInvariantProb μ) :
    μ.restrict (Icc (0 : ℝ) 1) = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (isGaussInvariantProb_iff.mp hμ).2.1)

private lemma integral_log_abs_gaussDeriv_eq_measureLyapunovExpReal {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) :
    ∫ x : ℝ, Real.log |gaussDeriv x| ∂μ = measureLyapunovExpReal μ := by
  rw [measureLyapunovExpReal_def, restrict_Icc_eq_self hμ]

private lemma lintegral_enorm_log_abs_gaussDeriv {μ : Measure ℝ} (hμ : IsGaussInvariantProb μ) :
    ∫⁻ x : ℝ, ‖Real.log |gaussDeriv x|‖ₑ ∂μ = measureLyapunovExp μ := by
  rw [measureLyapunovExp_def, restrict_Icc_eq_self hμ]
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr (isGaussInvariantProb_iff.mp hμ).2.1] with x hx
  have hnn : 0 ≤ Real.log |gaussDeriv x| := log_abs_gaussDeriv_nonneg_of_mem_Icc hx
  rw [Real.eNorm_eq_ofReal hnn]

/-- For a Gauss-invariant probability measure `μ ∈ ℳ_G`, `log |G'|` is `μ`-integrable if and only
if the extended-nonnegative Lyapunov exponent `λ_μ` is finite. -/
theorem integrable_log_abs_gaussDeriv_iff_measureLyapunovExp_lt_top {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) :
    Integrable (fun x : ℝ ↦ Real.log |gaussDeriv x|) μ ↔ measureLyapunovExp μ < ⊤ := by
  constructor
  · intro hint
    rw [← lintegral_enorm_log_abs_gaussDeriv hμ]
    exact hint.2
  · intro hfin
    refine ⟨measurable_log_abs_gaussDeriv.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_enorm_log_abs_gaussDeriv hμ]
    exact hfin

/-- When `λ_μ < ∞` for `μ ∈ ℳ_G`, the Lebesgue integral `measureLyapunovExp μ` coincides with
`ENNReal.ofReal` of the Bochner integral `measureLyapunovExpReal μ`. -/
theorem measureLyapunovExp_eq_ofReal_measureLyapunovExpReal {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) (hfin : measureLyapunovExp μ < ⊤) :
    measureLyapunovExp μ = ENNReal.ofReal (measureLyapunovExpReal μ) := by
  have hint : Integrable (fun x : ℝ ↦ Real.log |gaussDeriv x|) μ :=
    (integrable_log_abs_gaussDeriv_iff_measureLyapunovExp_lt_top hμ).mpr hfin
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ Real.log |gaussDeriv x| := by
    filter_upwards [ae_iff.mpr (isGaussInvariantProb_iff.mp hμ).2.1] with x hx
    exact log_abs_gaussDeriv_nonneg_of_mem_Icc hx
  rw [measureLyapunovExp_def, measureLyapunovExpReal_def, restrict_Icc_eq_self hμ]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn).symm

/-! ### 3. Birkhoff Ergodic Theorem for Ergodic `μ ∈ ℳ_G` -/

/-- By Birkhoff's pointwise ergodic theorem, for any ergodic Gauss-invariant probability measure
`μ ∈ ℳ_G` with `λ_μ < ∞`, `μ`-almost every real number has usual Lyapunov exponent equal to
`measureLyapunovExpReal μ`. -/
theorem ae_hasLyapunovExp_eq_measureLyapunovExpReal_of_ergodic {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) (herg : Ergodic (GenContFract.gaussMap : ℝ → ℝ) μ)
    (hfin : measureLyapunovExp μ < ⊤) :
    ∀ᵐ α ∂μ, HasLyapunovExp α (measureLyapunovExpReal μ) := by
  have : IsProbabilityMeasure μ := (isGaussInvariantProb_iff.mp hμ).1
  have hint : Integrable (fun x : ℝ ↦ Real.log |gaussDeriv x|) μ :=
    (integrable_log_abs_gaussDeriv_iff_measureLyapunovExp_lt_top hμ).mpr hfin
  have hae := herg.ae_tendsto_birkhoffAverage_integral hint
  rw [integral_log_abs_gaussDeriv_eq_measureLyapunovExpReal hμ] at hae
  filter_upwards [hae] with α hα
  exact hasLyapunovExp_iff.mpr hα

/-! ### 4. Ergodic Decomposition Corollary and Rational Null-Mass Criterion -/

/-- If `μ ∈ ℳ_G` has finite Lyapunov exponent `λ_μ < ∞`, then `μ`-almost every irrational number
belongs to the Diophantine class `D(+)`. -/
theorem ae_irrational_mem_diophantineAll_of_isGaussInvariantProb {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) (hfin : measureLyapunovExp μ < ⊤) :
    ∀ᵐ α ∂μ, Irrational α → α ∈ diophantineAll := by
  obtain ⟨hprob, _, hmp⟩ := isGaussInvariantProb_iff.mp hμ
  have : IsProbabilityMeasure μ := hprob
  have hint : Integrable (fun x : ℝ ↦ Real.log |gaussDeriv x|) μ :=
    (integrable_log_abs_gaussDeriv_iff_measureLyapunovExp_lt_top hμ).mpr hfin
  have hae :=
    ProbabilityTheory.ae_tendsto_birkhoffAverage_integral_ergodicComponentKernel hmp hint
  filter_upwards [hae] with α hα hirr
  exact mem_diophantineAll_of_hasLyapunovExp hirr (hasLyapunovExp_iff.mpr hα)

private lemma exists_iterate_gaussMap_eq_zero_of_mem_Icc_not_irrational {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hrat : ¬ Irrational x) :
    ∃ k : ℕ, (GenContFract.gaussMap : ℝ → ℝ)^[k] x = 0 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine ⟨1, ?_⟩
    simp [GenContFract.gaussMap_one]
  · have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, hx1⟩
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (GenContFract.eventually_cfDigit_eq_zero_of_not_irrational hxIco hrat)
    have h0 : GenContFract.cfDigit x (N + 1) = 0 := hN (N + 1) (Nat.le_succ N)
    refine ⟨N, ?_⟩
    have hnot_pos : ¬ 0 < (GenContFract.gaussMap : ℝ → ℝ)^[N] x := by
      intro hpos
      have h1 := (GenContFract.one_le_cfDigit_succ_iff hxIco N).mpr hpos
      omega
    linarith [(GenContFract.iterate_gaussMap_mem_Ico hxIco N).1]

/-- Every Gauss-invariant probability measure `μ ∈ ℳ_G` assigning measure zero to `{0}` assigns
measure zero to all rational numbers, since every rational in `[0, 1]` hits `0` in finitely many
iterates of the Gauss map. -/
theorem measure_rat_eq_zero_of_isGaussInvariantProb_zero {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) (h0 : μ {0} = 0) :
    μ (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
  obtain ⟨_, hcompl, hmp⟩ := isGaussInvariantProb_iff.mp hμ
  have hsub : Set.range (Rat.cast : ℚ → ℝ) ⊆
      (Icc (0 : ℝ) 1)ᶜ ∪ ⋃ k : ℕ, (GenContFract.gaussMap : ℝ → ℝ)^[k] ⁻¹' {0} := by
    intro x hx
    by_cases hmem : x ∈ Icc (0 : ℝ) 1
    · right
      have hrat : ¬ Irrational x := fun hirr ↦ hirr hx
      obtain ⟨k, hk⟩ := exists_iterate_gaussMap_eq_zero_of_mem_Icc_not_irrational hmem hrat
      exact mem_iUnion.mpr ⟨k, hk⟩
    · exact Or.inl hmem
  refine measure_mono_null hsub (measure_union_null hcompl (measure_iUnion_null fun k ↦ ?_))
  rw [(hmp.iterate k).measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet]
  exact h0

/-- If `μ ∈ ℳ_G` satisfies `μ {0} = 0` and `λ_μ < ∞`, then `μ`-almost every real number belongs to
`D(+)`. -/
theorem ae_mem_diophantineAll_of_isGaussInvariantProb_of_zero {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) (h0 : μ {0} = 0) (hfin : measureLyapunovExp μ < ⊤) :
    ∀ᵐ α ∂μ, α ∈ diophantineAll := by
  have hirr : ∀ᵐ α ∂μ, Irrational α := by
    rw [ae_iff]
    have hset : {α : ℝ | ¬ Irrational α} = Set.range (Rat.cast : ℚ → ℝ) := by
      ext α
      simp [Irrational]
    rw [hset]
    exact measure_rat_eq_zero_of_isGaussInvariantProb_zero hμ h0
  filter_upwards [hirr, ae_irrational_mem_diophantineAll_of_isGaussInvariantProb hμ hfin]
    with α hα hmem
  exact hmem hα

/-! ### 5. Gauss Measure `μ_g` and Full Lebesgue Measure of Typical `D(+)` Numbers -/

/-- The Gauss measure `GenContFract.gaussMeasure` belongs to `ℳ_G`. -/
theorem isGaussInvariantProb_gaussMeasure : IsGaussInvariantProb GenContFract.gaussMeasure :=
  isGaussInvariantProb_iff.mpr
    ⟨inferInstance, GenContFract.gaussMeasure_compl_Icc, GenContFract.measurePreserving_gaussMap⟩

/-- The Gauss measure `GenContFract.gaussMeasure` is ergodic with respect to
`GenContFract.gaussMap`. -/
theorem ergodic_gaussMeasure :
    Ergodic (GenContFract.gaussMap : ℝ → ℝ) GenContFract.gaussMeasure :=
  ergodic_gaussMap

/-- Density formula for the Gauss measure: for any measurable `E ⊆ ℝ`,
`μ_g(E) = (log 2)⁻¹ * ∫_{E ∩ [0, 1]} (1 + x)⁻¹ dx`. -/
theorem gaussMeasure_real_eq_inv_log_two_mul_integral {E : Set ℝ} (hE : MeasurableSet E) :
    GenContFract.gaussMeasure.real E =
      (Real.log 2)⁻¹ * ∫ x in E ∩ Icc (0 : ℝ) 1, (1 + x)⁻¹ := by
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_real_apply one_pos hE]
  simp_rw [GenContFract.genGaussDensity_def, GenContFract.genGaussNormConst_one, div_eq_mul_inv]
  exact MeasureTheory.integral_const_mul (Real.log 2)⁻¹ fun x ↦ (1 + x)⁻¹

/-- Uniqueness of the Gauss measure: every Gauss-invariant probability measure on `[0, 1]` that is
absolutely continuous with respect to Lebesgue measure on `[0, 1]` equals
`GenContFract.gaussMeasure`. -/
theorem eq_gaussMeasure_of_isGaussInvariantProb_ac_volume {μ : Measure ℝ}
    (hμ : IsGaussInvariantProb μ) (hac : μ ≪ volume.restrict (Icc (0 : ℝ) 1)) :
    μ = GenContFract.gaussMeasure := by
  obtain ⟨hprob, _, hmp⟩ := isGaussInvariantProb_iff.mp hμ
  have : IsProbabilityMeasure μ := hprob
  have hac_g : μ ≪ GenContFract.gaussMeasure :=
    (absolutelyContinuous_gaussMeasure_iff_volume_restrict_Icc μ).mpr hac
  refine Measure.ext fun A hA ↦ ?_
  have hreal : μ.real A = GenContFract.gaussMeasure.real A := by
    let f : ℝ → ℝ := A.indicator (1 : ℝ → ℝ)
    have hf_meas : Measurable f := measurable_const.indicator hA
    have hae_g := ergodic_gaussMap.ae_tendsto_birkhoffAverage_indicator_prob hA
    have hae_μ : ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) f n x)
          atTop (𝓝 (GenContFract.gaussMeasure.real A)) :=
      hac_g.ae_le hae_g
    have hdom_tend :
        Tendsto (fun n : ℕ ↦ ∫ x, birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) f n x ∂μ)
          atTop (𝓝 (∫ _x, GenContFract.gaussMeasure.real A ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ?_) (integrable_const (1 : ℝ)) (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        hae_μ
      · have hsum_meas :
            Measurable (birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f n) := by
          refine Finset.measurable_sum _ fun k _ ↦ ?_
          exact hf_meas.comp (GenContFract.measurable_gaussMap.iterate k)
        exact (measurable_const.mul hsum_meas).aestronglyMeasurable
      · rw [Real.norm_eq_abs, birkhoffAverage, smul_eq_mul, birkhoffSum]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hnn : 0 ≤ ∑ k ∈ Finset.range n, f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x) :=
            Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
          have hle :
              ∑ k ∈ Finset.range n, f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x) ≤ (n : ℝ) := by
            calc ∑ k ∈ Finset.range n, f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x)
                ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ ↦
                    Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
              _ = (n : ℝ) := by simp
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hnn)]
          calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x)
              ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
            _ = 1 := inv_mul_cancel₀ hn_pos.ne'
    have hconst :
        ∫ _x, GenContFract.gaussMeasure.real A ∂μ = GenContFract.gaussMeasure.real A := by
      simp [Measure.real]
    rw [hconst] at hdom_tend
    have hcomp_eq : ∀ k : ℕ,
        (fun x : ℝ ↦ f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x)) =
          ((GenContFract.gaussMap : ℝ → ℝ)^[k] ⁻¹' A).indicator (1 : ℝ → ℝ) := by
      intro k
      ext x
      by_cases hx : (GenContFract.gaussMap : ℝ → ℝ)^[k] x ∈ A <;> simp [f, hx]
    have hint_k : ∀ k : ℕ, Integrable (fun x ↦ f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x)) μ := by
      intro k
      rw [hcomp_eq k]
      exact (integrable_const (1 : ℝ)).indicator
        (hA.preimage (GenContFract.measurable_gaussMap.iterate k))
    have hterm : ∀ k : ℕ,
        ∫ x, f ((GenContFract.gaussMap : ℝ → ℝ)^[k] x) ∂μ = μ.real A := by
      intro k
      rw [hcomp_eq k,
        integral_indicator_one (hA.preimage (GenContFract.measurable_gaussMap.iterate k)),
        Measure.real, Measure.real, (hmp.iterate k).measure_preimage hA.nullMeasurableSet]
    have hint_sum : ∀ n : ℕ, Integrable (birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f n) μ := by
      intro n
      induction n with
      | zero =>
        simp
      | succ n ih =>
        have hstep : birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f (n + 1) =
            fun x ↦ birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f n x +
              f ((GenContFract.gaussMap : ℝ → ℝ)^[n] x) := by
          ext x
          exact birkhoffSum_succ_apply (GenContFract.gaussMap : ℝ → ℝ) f n x
        rw [hstep]
        exact ih.add (hint_k n)
    have hsum_int : ∀ n : ℕ,
        ∫ x, birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f n x ∂μ = (n : ℝ) * μ.real A := by
      intro n
      induction n with
      | zero => simp [birkhoffSum]
      | succ n ih =>
        have hstep : birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f (n + 1) =
            fun x ↦ birkhoffSum (GenContFract.gaussMap : ℝ → ℝ) f n x +
              f ((GenContFract.gaussMap : ℝ → ℝ)^[n] x) := by
          ext x
          exact birkhoffSum_succ_apply (GenContFract.gaussMap : ℝ → ℝ) f n x
        rw [hstep, integral_add (hint_sum n) (hint_k n), ih, hterm n]
        push_cast
        ring
    have hval : ∀ n : ℕ, 1 ≤ n →
        ∫ x, birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) f n x ∂μ = μ.real A := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      simp_rw [birkhoffAverage, smul_eq_mul]
      rw [MeasureTheory.integral_const_mul, hsum_int n]
      field_simp [hn_pos.ne']
    have hconst_tend :
        Tendsto (fun n : ℕ ↦ ∫ x, birkhoffAverage ℝ (GenContFract.gaussMap : ℝ → ℝ) f n x ∂μ)
          atTop (𝓝 (μ.real A)) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hval n hn).symm)
    exact tendsto_nhds_unique hconst_tend hdom_tend
  exact (MeasureTheory.measureReal_eq_measureReal_iff).mp hreal

private lemma log_abs_gaussDeriv_ae_eq_two_mul_neg_log_gaussMeasure :
    (fun x : ℝ ↦ Real.log |gaussDeriv x|) =ᵐ[GenContFract.gaussMeasure]
      fun x : ℝ ↦ 2 * (-Real.log x) := by
  have hirr : ∀ᵐ x ∂GenContFract.gaussMeasure, Irrational x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ Irrational x} = Set.range (Rat.cast : ℚ → ℝ) := by
      ext x; simp [Irrational]
    rw [hset]
    exact measure_rat_eq_zero_of_isGaussInvariantProb_zero
      isGaussInvariantProb_gaussMeasure (GenContFract.gaussMeasure_singleton 0)
  filter_upwards [ae_iff.mpr GenContFract.gaussMeasure_compl_Icc, hirr] with x hx hx_irr
  have hx0 : 0 < x := hx.1.lt_of_ne' hx_irr.ne_zero
  rw [log_abs_gaussDeriv_of_pos_irrational hx0 hx_irr]
  ring

/-- Exact real-valued Lyapunov exponent of the Gauss measure: `λ_{μ_g} = π² / (6 log 2)`. -/
theorem measureLyapunovExpReal_gaussMeasure :
    measureLyapunovExpReal GenContFract.gaussMeasure = Real.pi ^ 2 / (6 * Real.log 2) := by
  rw [← integral_log_abs_gaussDeriv_eq_measureLyapunovExpReal isGaussInvariantProb_gaussMeasure,
    MeasureTheory.integral_congr_ae log_abs_gaussDeriv_ae_eq_two_mul_neg_log_gaussMeasure,
    MeasureTheory.integral_const_mul, integral_neg_log_gaussMeasure]
  ring

/-- The Gauss measure has finite Lyapunov exponent `λ_{μ_g} < ⊤`. -/
theorem measureLyapunovExp_gaussMeasure_lt_top :
    measureLyapunovExp GenContFract.gaussMeasure < ⊤ := by
  rw [← integrable_log_abs_gaussDeriv_iff_measureLyapunovExp_lt_top
    isGaussInvariantProb_gaussMeasure]
  exact (integrable_neg_log_gaussMeasure.const_mul 2).congr
    log_abs_gaussDeriv_ae_eq_two_mul_neg_log_gaussMeasure.symm

/-- Exact extended-nonnegative Lyapunov exponent of the Gauss measure:
`λ_{μ_g} = ENNReal.ofReal (π² / (6 log 2))`. -/
theorem measureLyapunovExp_gaussMeasure :
    measureLyapunovExp GenContFract.gaussMeasure =
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) := by
  rw [measureLyapunovExp_eq_ofReal_measureLyapunovExpReal
    isGaussInvariantProb_gaussMeasure measureLyapunovExp_gaussMeasure_lt_top,
    measureLyapunovExpReal_gaussMeasure]

/-- For Gauss-almost every real number `α`, the usual Lyapunov exponent exists and equals
`π² / (6 log 2)`. -/
theorem ae_gaussMeasure_hasLyapunovExp :
    ∀ᵐ α ∂GenContFract.gaussMeasure, HasLyapunovExp α (Real.pi ^ 2 / (6 * Real.log 2)) := by
  have h := ae_hasLyapunovExp_eq_measureLyapunovExpReal_of_ergodic
    isGaussInvariantProb_gaussMeasure ergodic_gaussMap
    measureLyapunovExp_gaussMeasure_lt_top
  rwa [measureLyapunovExpReal_gaussMeasure] at h

/-- Lebesgue-almost every real number in `[0, 1]` belongs to `D(+)`. -/
theorem ae_volume_Icc_mem_diophantineAll :
    ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)), α ∈ diophantineAll :=
  volume_restrict_Icc_absolutelyContinuous_gaussMeasure.ae_le
    (ae_mem_diophantineAll_of_isGaussInvariantProb_of_zero
      isGaussInvariantProb_gaussMeasure (GenContFract.gaussMeasure_singleton 0)
      measureLyapunovExp_gaussMeasure_lt_top)

private lemma mem_diophantineAll_add_intCast_iff (α : ℝ) (k : ℤ) :
    α + (k : ℝ) ∈ diophantineAll ↔ α ∈ diophantineAll := by
  simp only [mem_diophantineAll_iff, mem_diophantineClassOf_iff_diophantineType]
  refine forall₂_congr fun γ _ ↦ ?_
  simpa using TauCeti.diophantineType_add_ratCast_iff γ α (k : ℚ)

/-- The Diophantine class `D(+)` has full Lebesgue measure on all of `ℝ`. -/
theorem ae_volume_mem_diophantineAll :
    ∀ᵐ α ∂(volume : Measure ℝ), α ∈ diophantineAll := by
  rw [ae_iff]
  have h0 : volume ({α : ℝ | α ∉ diophantineAll} ∩ Icc (0 : ℝ) 1) = 0 := by
    have h := ae_iff.mp ae_volume_Icc_mem_diophantineAll
    rwa [Measure.restrict_apply' measurableSet_Icc] at h
  have hcov : {α : ℝ | α ∉ diophantineAll} ⊆
      ⋃ k : ℤ, {α : ℝ | α ∉ diophantineAll} ∩ Icc (k : ℝ) ((k : ℝ) + 1) := by
    intro α hα
    exact mem_iUnion.mpr ⟨⌊α⌋, hα, Int.floor_le α, (Int.lt_floor_add_one α).le⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹'
      ({α : ℝ | α ∉ diophantineAll} ∩ Icc (k : ℝ) ((k : ℝ) + 1)) =
      {α : ℝ | α ∉ diophantineAll} ∩ Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Icc,
      mem_diophantineAll_add_intCast_iff]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩
  rw [← measure_preimage_add_right (μ := (volume : Measure ℝ)) (k : ℝ) _, hpre]
  exact h0

/-- The set of real algebraic numbers has Lebesgue measure zero. -/
theorem volume_isAlgebraic_eq_zero : (volume : Measure ℝ) {α : ℝ | IsAlgebraic ℚ α} = 0 :=
  (Algebraic.countable ℚ ℝ).measure_zero volume

/-- The set of bounded-type numbers in `[0, 1]` has Lebesgue measure zero. -/
theorem volume_Icc_isBoundedType_eq_zero :
    (volume : Measure ℝ) (Icc (0 : ℝ) 1 ∩ {α : ℝ | IsBoundedType α}) = 0 := by
  have hsub : Icc (0 : ℝ) 1 ∩ {α : ℝ | IsBoundedType α} ⊆
      {x ∈ Ico (0 : ℝ) 1 | BddAbove (Set.range (GenContFract.cfDigit x))} := by
    intro α ⟨hmem, hbt⟩
    obtain ⟨hirr, M, hM⟩ := isBoundedType_iff.mp hbt
    have hxIco : α ∈ Ico (0 : ℝ) 1 :=
      ⟨hmem.1, hmem.2.lt_of_ne (by simpa using hirr.ne_int 1)⟩
    refine ⟨hxIco, max M (GenContFract.cfDigit α 0), ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact le_max_right _ _
    | succ k =>
      rw [GenContFract.cfDigit_eq_cfPartQuotNat hxIco k,
        PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hirr k]
      exact (hM k).trans (le_max_left _ _)
  exact measure_mono_null hsub GenContFract.volume_setOf_bddAbove_cfDigit_eq_zero

/-- The set of bounded-type real numbers has Lebesgue measure zero on all of `ℝ`. -/
theorem volume_isBoundedType_eq_zero : (volume : Measure ℝ) {α : ℝ | IsBoundedType α} = 0 := by
  have hcov : {α : ℝ | IsBoundedType α} ⊆
      ⋃ k : ℤ, {α : ℝ | IsBoundedType α} ∩ Icc (k : ℝ) ((k : ℝ) + 1) := by
    intro α hα
    exact mem_iUnion.mpr ⟨⌊α⌋, hα, Int.floor_le α, (Int.lt_floor_add_one α).le⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹'
      ({α : ℝ | IsBoundedType α} ∩ Icc (k : ℝ) ((k : ℝ) + 1)) =
      Icc (0 : ℝ) 1 ∩ {α : ℝ | IsBoundedType α} := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Icc, isBoundedType_def,
      Real.hasBoundedPartialQuotients_add_intCast_iff]
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, hx⟩
    · rintro ⟨⟨h1, h2⟩, hx⟩
      exact ⟨hx, by linarith, by linarith⟩
  rw [← measure_preimage_add_right (μ := (volume : Measure ℝ)) (k : ℝ) _, hpre]
  exact volume_Icc_isBoundedType_eq_zero

/-- Lebesgue-almost every real number `α ∈ [0, 1]` is irrational, lies in `D(+)`, has Lyapunov
exponent `π² / (6 log 2)`, is transcendental, and is not of bounded type. -/
theorem ae_volume_Icc_typical_diophantineAll :
    ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Irrational α ∧ α ∈ diophantineAll ∧ HasLyapunovExp α (Real.pi ^ 2 / (6 * Real.log 2)) ∧
        ¬ IsAlgebraic ℚ α ∧ ¬ IsBoundedType α := by
  have hlyap : ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
      HasLyapunovExp α (Real.pi ^ 2 / (6 * Real.log 2)) :=
    volume_restrict_Icc_absolutelyContinuous_gaussMeasure.ae_le
      ae_gaussMeasure_hasLyapunovExp
  have htrans : ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)), ¬ IsAlgebraic ℚ α := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using volume_isAlgebraic_eq_zero
  have hnb : ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)), ¬ IsBoundedType α := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    have hset : {α : ℝ | ¬ ¬ IsBoundedType α} ∩ Icc (0 : ℝ) 1 =
        Icc (0 : ℝ) 1 ∩ {α : ℝ | IsBoundedType α} := by
      ext α; simp [and_comm]
    rw [hset]
    exact volume_Icc_isBoundedType_eq_zero
  filter_upwards [ae_volume_Icc_mem_diophantineAll, hlyap, htrans, hnb] with α hD hL hT hB
  exact ⟨irrational_of_mem_diophantineAll hD, hD, hL, hT, hB⟩

/-! ### 6. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for the hypotheses on ergodic Gauss-invariant probability measures:
`GenContFract.gaussMeasure` belongs to `ℳ_G`, is ergodic for `GenContFract.gaussMap`, gives
measure zero to `{0}`, has finite Lyapunov exponent, and has Bochner Lyapunov exponent
`π² / (6 log 2)`. -/
theorem exists_gaussInvariantProb_witness :
    ∃ μ : Measure ℝ, IsGaussInvariantProb μ ∧ Ergodic (GenContFract.gaussMap : ℝ → ℝ) μ ∧
      μ {0} = 0 ∧ measureLyapunovExp μ < ⊤ ∧
      measureLyapunovExpReal μ = Real.pi ^ 2 / (6 * Real.log 2) :=
  ⟨GenContFract.gaussMeasure, isGaussInvariantProb_gaussMeasure, ergodic_gaussMeasure,
    GenContFract.gaussMeasure_singleton 0, measureLyapunovExp_gaussMeasure_lt_top,
    measureLyapunovExpReal_gaussMeasure⟩

end

end Papers.arxiv_1506_00144
