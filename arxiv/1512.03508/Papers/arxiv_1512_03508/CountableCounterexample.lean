module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Countable Non-Closed Dense-Range Model (`arXiv:1512.03508v1`)

Explicit full-support countable model on `ℕ × ℕ` with geometric prior `geomPriorNat` and
sparse-atom Markov kernel `sparseAtomKernelNat` whose unbiasedness and Bayes operators are both
injective (hence have dense ranges) yet fail to have closed ranges. This model witnesses the
infinite-dimensional closure obstruction for Equations `(2)`–`(3)` and Theorem 1 of Siamak
Noorbaloochi and Glen Meeden, *Unbiasedness and Bayes Estimation* (`arXiv:1512.03508v1`, CC0 1.0).

## Main declarations

* `Papers.arxiv_1512_03508.geomPriorNat`, `Papers.arxiv_1512_03508.sparseAtomKernelNat`:
  geometric prior and sparse-atom Markov kernel on `ℕ`.
* `Papers.arxiv_1512_03508.ker_bayesOp_sparseAtomKernelNat_eq_bot`,
  `Papers.arxiv_1512_03508.ker_unbiasedOp_sparseAtomKernelNat_eq_bot`,
  `Papers.arxiv_1512_03508.topologicalClosure_range_unbiasedOp_sparseAtomKernelNat`,
  `Papers.arxiv_1512_03508.topologicalClosure_range_bayesOp_sparseAtomKernelNat`:
  trivial kernels and dense ranges of both operators.
* `Papers.arxiv_1512_03508.exists_not_mem_range_unbiasedOp_sparseAtomKernelNat`,
  `Papers.arxiv_1512_03508.exists_not_mem_range_bayesOp_sparseAtomKernelNat`,
  `Papers.arxiv_1512_03508.exists_nonclosed_dense_range_witness`:
  elements outside the unclosed ranges of `unbiasedOp` and `bayesOp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_1512_03508

/-! ### Countable `ℕ × ℕ` witness with non-closed dense range -/

section CountableWitness

/-- Geometric prior probability measure on `ℕ` assigning mass `2⁻¹ ^ (n + 1)` to `{n}`. -/
noncomputable def geomPriorNat : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n)

/-- Definitional unfolding of `Papers.arxiv_1512_03508.geomPriorNat`. -/
@[grind =] theorem geomPriorNat_def :
    geomPriorNat = Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) := rfl

/-- Singleton mass `geomPriorNat {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1)`. -/
@[grind =] theorem geomPriorNat_singleton (n : ℕ) :
    geomPriorNat {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [geomPriorNat_def, Measure.sum_apply _ (measurableSet_singleton n)]
  refine (tsum_eq_single n fun k hk ↦ ?_).trans ?_
  · simp [hk]
  · simp

private lemma geomPriorNat_singleton_ne_zero (n : ℕ) : geomPriorNat {n} ≠ 0 :=
  geomPriorNat_singleton n ▸ pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

/-- `Papers.arxiv_1512_03508.geomPriorNat` is a probability measure. -/
instance instIsProbabilityMeasureGeomPriorNat : IsProbabilityMeasure geomPriorNat := by
  refine ⟨?_⟩
  rw [geomPriorNat_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Sparse-atom Markov kernel `ℕ → Measure ℕ` placing mass `1 - 2⁻¹ ^ (n + 1)` at `0` and
`2⁻¹ ^ (n + 1)` at `n + 1`. -/
noncomputable def sparseAtomKernelNat : Kernel ℕ ℕ where
  toFun n :=
    ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac 0 +
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac (n + 1)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `Papers.arxiv_1512_03508.sparseAtomKernelNat`. -/
@[grind =] theorem sparseAtomKernelNat_def :
    ⇑sparseAtomKernelNat = fun n : ℕ ↦
      ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac 0 +
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac (n + 1) := rfl

/-- Evaluation of `Papers.arxiv_1512_03508.sparseAtomKernelNat` at `n : ℕ`. -/
@[grind =] theorem sparseAtomKernelNat_apply (n : ℕ) :
    sparseAtomKernelNat n =
      ENNReal.ofReal (1 - (2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac 0 +
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) • Measure.dirac (n + 1) := rfl

private lemma inv_two_pow_le_one (n : ℕ) : (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 :=
  pow_le_one₀ (by positivity) (by norm_num)

/-- `Papers.arxiv_1512_03508.sparseAtomKernelNat` is a Markov kernel. -/
instance instIsMarkovKernelSparseAtomKernelNat : IsMarkovKernel sparseAtomKernelNat := by
  refine ⟨fun n ↦ ⟨?_⟩⟩
  rw [sparseAtomKernelNat_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (inv_two_pow_le_one n)) (by positivity),
    sub_add_cancel, ENNReal.ofReal_one]

private lemma ofReal_inv_two_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_ofNat]

private lemma ofReal_inv_four_pow (n : ℕ) :
    ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 1)) = (4 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_ofNat]

/-- The marginal measure `marginalModelMeasure geomPriorNat sparseAtomKernelNat` assigns mass
`2 / 3` to `{0}`. -/
theorem marginalModelMeasure_sparseAtomKernelNat_zero :
    marginalModelMeasure geomPriorNat sparseAtomKernelNat {0} = 2 / 3 := by
  rw [marginalModelMeasure_def, Measure.comp_eq_sum_of_countable,
    Measure.sum_apply _ (measurableSet_singleton 0)]
  have hterm (n : ℕ) :
      (geomPriorNat {n} • sparseAtomKernelNat n) {0} =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1) * (1 - (2 : ℝ)⁻¹ ^ (n + 1))) := by
    rw [smul_apply, smul_eq_mul, geomPriorNat_singleton, sparseAtomKernelNat_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℕ)),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℕ)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Nat.succ_ne_zero n)),
      Pi.one_apply, mul_one, mul_zero, add_zero]
    rw [← ofReal_inv_two_pow, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)]
  have hsum_add :
      (∑' n : ℕ, (geomPriorNat {n} • sparseAtomKernelNat n) {0}) +
        ∑' n : ℕ, (4 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
    rw [← tsum_add]
    have hpt (n : ℕ) :
        (geomPriorNat {n} • sparseAtomKernelNat n) {0} + (4 : ℝ≥0∞)⁻¹ ^ (n + 1) =
          (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      rw [hterm n, ← ofReal_inv_four_pow,
        ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg (by norm_num) _)
          (sub_nonneg.mpr (inv_two_pow_le_one n))) (pow_nonneg (by norm_num) _),
        ← ofReal_inv_two_pow]
      congr 1
      have hsq : (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = (4 : ℝ)⁻¹ ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      linarith
    simp_rw [hpt, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hgeom4 : ∑' n : ℕ, (4 : ℝ≥0∞)⁻¹ ^ (n + 1) = 3⁻¹ := by
    rw [ENNReal.tsum_geometric_add_one, show (1 - (4 : ℝ≥0∞)⁻¹) = 3 * (4 : ℝ≥0∞)⁻¹ from
      ENNReal.sub_eq_of_eq_add (by simp) (by
        rw [show (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (3 + 1) * (4 : ℝ≥0∞)⁻¹ by ring,
          show (3 + 1 : ℝ≥0∞) = 4 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp)]),
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv, mul_comm (3⁻¹ : ℝ≥0∞) 4,
      ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hgeom4] at hsum_add
  refine (ENNReal.eq_sub_of_add_eq (by simp) hsum_add).trans (ENNReal.sub_eq_of_eq_add (by simp) ?_)
  rw [div_eq_mul_inv, show (2 : ℝ≥0∞) * 3⁻¹ + 3⁻¹ = (2 + 1) * 3⁻¹ by ring,
    show (2 + 1 : ℝ≥0∞) = 3 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- For each `n : ℕ`, `marginalModelMeasure geomPriorNat sparseAtomKernelNat` assigns mass
`(4 : ℝ≥0∞)⁻¹ ^ (n + 1)` to `{n + 1}`. -/
theorem marginalModelMeasure_sparseAtomKernelNat_succ (n : ℕ) :
    marginalModelMeasure geomPriorNat sparseAtomKernelNat {n + 1} = (4 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [marginalModelMeasure_def, Measure.comp_eq_sum_of_countable,
    Measure.sum_apply _ (measurableSet_singleton (n + 1))]
  refine (tsum_eq_single n fun k hk ↦ ?_).trans ?_
  · rw [smul_apply, smul_eq_mul, sparseAtomKernelNat_apply]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (n + 1)), hk]
  · rw [smul_apply, smul_eq_mul, geomPriorNat_singleton, sparseAtomKernelNat_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (n + 1)),
      Set.indicator_of_mem (Set.mem_singleton (n + 1)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Nat.succ_ne_zero n).symm),
      Pi.one_apply, mul_one, mul_zero, zero_add]
    rw [ofReal_inv_two_pow, ← mul_pow,
      show (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ by
        rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]; norm_num]

private lemma marginal_sparse_singleton_ne_zero (x : ℕ) :
    marginalModelMeasure geomPriorNat sparseAtomKernelNat {x} ≠ 0 := by
  cases x with
  | zero => rw [marginalModelMeasure_sparseAtomKernelNat_zero]; simp
  | succ n =>
    rw [marginalModelMeasure_sparseAtomKernelNat_succ]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)

private lemma indicatorConstLp_singleton_pt (k x : ℕ) :
    (indicatorConstLp (μ := marginalModelMeasure geomPriorNat sparseAtomKernelNat) 2
      (measurableSet_singleton k) (measure_ne_top _ _) (1 : ℝ) : ℕ → ℝ) x =
      if x = k then 1 else 0 := by
  have hae := (ae_iff_of_countable.mp (indicatorConstLp_coeFn (p := 2)
    (μ := marginalModelMeasure geomPriorNat sparseAtomKernelNat)
    (hs := measurableSet_singleton k) (hμs := measure_ne_top _ _) (c := (1 : ℝ))))
    x (marginal_sparse_singleton_ne_zero x)
  simpa [Set.indicator, Set.mem_singleton_iff] using hae

/-- Pointwise formula `(1 - 2⁻¹ ^ (n + 1)) * f 0 + 2⁻¹ ^ (n + 1) * f (n + 1)` for
`unbiasedOp geomPriorNat sparseAtomKernelNat f` at `n : ℕ`. -/
theorem coeFn_unbiasedOp_sparseAtomKernelNat
    (f : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) (n : ℕ) :
    (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n =
      (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0 + (2 : ℝ)⁻¹ ^ (n + 1) * f (n + 1) := by
  have hae : (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n =
      ∫ x, (f : ℕ → ℝ) x ∂(sparseAtomKernelNat n) :=
    (ae_iff_of_countable.mp (coeFn_unbiasedOp_ae_eq_integral geomPriorNat sparseAtomKernelNat f))
      n (geomPriorNat_singleton_ne_zero n)
  rw [hae, sparseAtomKernelNat_apply,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_two_pow_le_one n)),
    ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)]

/-- Pointwise shift formula `(bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) = γ n`
for `γ : Lp ℝ 2 geomPriorNat` and `n : ℕ`. -/
theorem coeFn_bayesOp_sparseAtomKernelNat_succ (γ : Lp ℝ 2 geomPriorNat) (n : ℕ) :
    (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) = γ n := by
  let m := marginalModelMeasure geomPriorNat sparseAtomKernelNat
  let e : Lp ℝ 2 m := indicatorConstLp 2 (measurableSet_singleton (n + 1)) (measure_ne_top m _) 1
  have hlhs : ⟪e, bayesOp geomPriorNat sparseAtomKernelNat γ⟫_ℝ =
      (4 : ℝ)⁻¹ ^ (n + 1) * (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) := by
    rw [L2.inner_indicatorConstLp_one, integral_singleton, smul_eq_mul, measureReal_def,
      marginalModelMeasure_sparseAtomKernelNat_succ, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
  have hunb_e (k : ℕ) : (unbiasedOp geomPriorNat sparseAtomKernelNat e : ℕ → ℝ) k =
      if k = n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
    rw [coeFn_unbiasedOp_sparseAtomKernelNat, indicatorConstLp_singleton_pt (n + 1) 0,
      indicatorConstLp_singleton_pt (n + 1) (k + 1)]
    by_cases hk : k = n <;> simp [hk]
  have hrhs : ⟪e, bayesOp geomPriorNat sparseAtomKernelNat γ⟫_ℝ =
      (4 : ℝ)⁻¹ ^ (n + 1) * γ n := by
    rw [real_inner_comm, ← inner_unbiasedOp_eq_inner_bayesOp, L2.inner_def,
      integral_countable (L2.integrable_inner (𝕜 := ℝ) γ _)]
    have hterm (k : ℕ) : geomPriorNat.real {k} • inner ℝ (γ k)
        ((unbiasedOp geomPriorNat sparseAtomKernelNat e : ℕ → ℝ) k) =
        if k = n then (4 : ℝ)⁻¹ ^ (n + 1) * γ n else 0 := by
      rw [hunb_e k]
      by_cases hk : k = n
      · simp only [hk, ↓reduceIte, smul_eq_mul, RCLike.inner_apply, conj_trivial,
          measureReal_def, geomPriorNat_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        rw [← mul_assoc, ← mul_pow, show (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ by norm_num]
      · simp [hk]
    simp_rw [hterm, tsum_ite_eq]
  exact mul_left_cancel₀ (by positivity : (4 : ℝ)⁻¹ ^ (n + 1) ≠ 0) (hlhs.symm.trans hrhs)

private lemma summable_marginal_sq
    (f : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) :
    Summable fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1) * (f (n + 1)) ^ 2 := by
  let m := marginalModelMeasure geomPriorNat sparseAtomKernelNat
  have hsum_dirac : Integrable (fun x : ℕ ↦ (f x) ^ 2)
      (Measure.sum fun x : ℕ ↦ m {x} • Measure.dirac x) := by
    rw [Measure.sum_smul_dirac]; exact (Lp.memLp f).integrable_sq
  refine (hsum_dirac.summable_of_dirac.comp_injective Nat.succ_injective).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, m,
    marginalModelMeasure_sparseAtomKernelNat_succ, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Real.norm_of_nonneg (sq_nonneg _)]

private lemma inv_four_pow_mul_sq (a : ℝ) (n : ℕ) :
    (4 : ℝ)⁻¹ ^ (n + 1) * a ^ 2 = ((2 : ℝ)⁻¹ ^ (n + 1) * a) ^ 2 := by
  have h4 : (4 : ℝ)⁻¹ ^ (n + 1) = ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, ← mul_pow]

private lemma summable_sparse_unbiased_sub
    {f : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)} {g : ℕ → ℝ}
    (hfg : ∀ n : ℕ, (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n = g n) :
    Summable fun n : ℕ ↦ (g n - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2 := by
  refine (summable_marginal_sq f).congr fun n ↦ ?_
  have hpt : (2 : ℝ)⁻¹ ^ (n + 1) * f (n + 1) = g n - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0 := by
    linarith [hfg n, coeFn_unbiasedOp_sparseAtomKernelNat f n]
  rw [inv_four_pow_mul_sq, hpt]

private lemma lp_zero_prior (n : ℕ) : (0 : Lp ℝ 2 geomPriorNat) n = 0 :=
  (ae_iff_of_countable.mp (Lp.coeFn_zero ℝ 2 geomPriorNat)) n (geomPriorNat_singleton_ne_zero n)

private lemma lp_zero_marginal (x : ℕ) :
    (0 : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) x = 0 :=
  (ae_iff_of_countable.mp (Lp.coeFn_zero ℝ 2
    (marginalModelMeasure geomPriorNat sparseAtomKernelNat))) x
    (marginal_sparse_singleton_ne_zero x)

private lemma tendsto_inv_two_pow_succ :
    Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)).comp (tendsto_add_atTop_nat 1)

/-- Injectivity of `bayesOp geomPriorNat sparseAtomKernelNat`. -/
theorem ker_bayesOp_sparseAtomKernelNat_eq_bot :
    (bayesOp geomPriorNat sparseAtomKernelNat).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro γ hγ
  change bayesOp geomPriorNat sparseAtomKernelNat γ = 0 at hγ
  rw [Lp.ext_iff]
  refine ae_iff_of_countable.mpr fun n _ ↦ ?_
  have h0 : (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) =
      (0 : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)) (n + 1) := by rw [hγ]
  rw [coeFn_bayesOp_sparseAtomKernelNat_succ, lp_zero_marginal] at h0
  exact h0.trans (lp_zero_prior n).symm

/-- Density of `(unbiasedOp geomPriorNat sparseAtomKernelNat).range` in `Lp ℝ 2 geomPriorNat`.
-/
theorem topologicalClosure_range_unbiasedOp_sparseAtomKernelNat :
    (unbiasedOp geomPriorNat sparseAtomKernelNat).range.topologicalClosure = ⊤ :=
  (topologicalClosure_range_unbiasedOp_eq_top_iff geomPriorNat sparseAtomKernelNat).mpr
    ker_bayesOp_sparseAtomKernelNat_eq_bot

/-- Injectivity of `unbiasedOp geomPriorNat sparseAtomKernelNat`. -/
theorem ker_unbiasedOp_sparseAtomKernelNat_eq_bot :
    (unbiasedOp geomPriorNat sparseAtomKernelNat).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  change unbiasedOp geomPriorNat sparseAtomKernelNat f = 0 at hf
  have hhz (n : ℕ) : (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n = 0 := by simp [hf]
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ (0 - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2) atTop (𝓝 0) :=
    (summable_sparse_unbiased_sub hhz).tendsto_atTop_zero
  have hlim_f0 :
      Tendsto (fun n : ℕ ↦ (0 - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2) atTop (𝓝 ((f 0) ^ 2)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_two_pow_succ).mul_const (f 0)
    simpa using ((tendsto_const_nhds (x := (0 : ℝ))).sub h1).pow 2
  have hf0 : f 0 = 0 := sq_eq_zero_iff.mp (tendsto_nhds_unique hlim_f0 hlim_zero)
  rw [Lp.ext_iff]
  refine ae_iff_of_countable.mpr fun x _ ↦ ?_
  cases x with
  | zero => exact hf0.trans (lp_zero_marginal 0).symm
  | succ n =>
    have hmul := hhz n
    rw [coeFn_unbiasedOp_sparseAtomKernelNat, hf0, mul_zero, zero_add] at hmul
    exact ((mul_eq_zero.mp hmul).resolve_left (by positivity)).trans
      (lp_zero_marginal (n + 1)).symm

/-- Density of `(bayesOp geomPriorNat sparseAtomKernelNat).range` in
`Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)`. -/
theorem topologicalClosure_range_bayesOp_sparseAtomKernelNat :
    (bayesOp geomPriorNat sparseAtomKernelNat).range.topologicalClosure = ⊤ :=
  (topologicalClosure_range_bayesOp_eq_top_iff geomPriorNat sparseAtomKernelNat).mpr
    ker_unbiasedOp_sparseAtomKernelNat_eq_bot

/-- The bounded estimand `γ_*(n) = (-1)^n` lies in `Lp ℝ 2 geomPriorNat` but not in
`(unbiasedOp geomPriorNat sparseAtomKernelNat).range`. -/
theorem exists_not_mem_range_unbiasedOp_sparseAtomKernelNat :
    ∃ γ : Lp ℝ 2 geomPriorNat, γ ∉ (unbiasedOp geomPriorNat sparseAtomKernelNat).range := by
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hg_mem : MemLp g 2 geomPriorNat :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun n ↦ by simp [g])
  let γ : Lp ℝ 2 geomPriorNat := hg_mem.toLp g
  refine ⟨γ, fun hmem ↦ ?_⟩
  rcases hmem with ⟨f, hf⟩
  change unbiasedOp geomPriorNat sparseAtomKernelNat f = γ at hf
  have hfg (n : ℕ) : (unbiasedOp geomPriorNat sparseAtomKernelNat f : ℕ → ℝ) n = (-1 : ℝ) ^ n := by
    have hγn : (γ : ℕ → ℝ) n = (-1 : ℝ) ^ n :=
      (ae_iff_of_countable.mp hg_mem.coeFn_toLp) n (geomPriorNat_singleton_ne_zero n)
    rw [hf, hγn]
  have hlim_zero :
      Tendsto (fun n : ℕ ↦ ((-1 : ℝ) ^ n - (1 - (2 : ℝ)⁻¹ ^ (n + 1)) * f 0) ^ 2) atTop (𝓝 0) :=
    (summable_sparse_unbiased_sub hfg).tendsto_atTop_zero
  have heven_sub : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hodd_sub : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have heven_lim :
      Tendsto (fun k : ℕ ↦ ((-1 : ℝ) ^ (2 * k) - (1 - (2 : ℝ)⁻¹ ^ (2 * k + 1)) * f 0) ^ 2)
        atTop (𝓝 ((1 - f 0) ^ 2)) := by
    simp_rw [show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 from fun k ↦ by simp [pow_mul]]
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_two_pow_succ.comp heven_sub)).mul_const (f 0)
    simpa only [sub_zero, one_mul, Function.comp_apply] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2
  have hodd_lim :
      Tendsto (fun k : ℕ ↦ ((-1 : ℝ) ^ (2 * k + 1) - (1 - (2 : ℝ)⁻¹ ^ (2 * k + 1 + 1)) * f 0) ^ 2)
        atTop (𝓝 ((-1 - f 0) ^ 2)) := by
    simp_rw [show ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 from fun k ↦ by simp [pow_add, pow_mul]]
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_two_pow_succ.comp hodd_sub)).mul_const (f 0)
    simpa only [sub_zero, one_mul, Function.comp_apply] using
      ((tendsto_const_nhds (x := (-1 : ℝ))).sub h1).pow 2
  have hf0_pos : f 0 = 1 := by
    linarith [sq_eq_zero_iff.mp (tendsto_nhds_unique heven_lim (hlim_zero.comp heven_sub))]
  have hf0_neg : f 0 = -1 := by
    linarith [sq_eq_zero_iff.mp (tendsto_nhds_unique hodd_lim (hlim_zero.comp hodd_sub))]
  linarith

/-- The indicator `1_{0}` lies in `Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat)`
but not in `(bayesOp geomPriorNat sparseAtomKernelNat).range`. -/
theorem exists_not_mem_range_bayesOp_sparseAtomKernelNat :
    ∃ δ : Lp ℝ 2 (marginalModelMeasure geomPriorNat sparseAtomKernelNat),
      δ ∉ (bayesOp geomPriorNat sparseAtomKernelNat).range := by
  let m := marginalModelMeasure geomPriorNat sparseAtomKernelNat
  let δ : Lp ℝ 2 m := indicatorConstLp 2 (measurableSet_singleton (0 : ℕ)) (measure_ne_top m _) 1
  refine ⟨δ, fun hmem ↦ ?_⟩
  rcases hmem with ⟨γ, hγ⟩
  change bayesOp geomPriorNat sparseAtomKernelNat γ = δ at hγ
  have hγ_zero : γ = 0 := by
    rw [Lp.ext_iff]
    refine ae_iff_of_countable.mpr fun n _ ↦ ?_
    have heq : (bayesOp geomPriorNat sparseAtomKernelNat γ : ℕ → ℝ) (n + 1) = δ (n + 1) := by
      rw [hγ]
    rw [coeFn_bayesOp_sparseAtomKernelNat_succ, indicatorConstLp_singleton_pt 0 (n + 1)] at heq
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at heq
    exact heq.trans (lp_zero_prior n).symm
  have hδ_zero : δ = 0 := by rw [← hγ, hγ_zero, map_zero]
  have h0_eq : (δ : ℕ → ℝ) 0 = (0 : Lp ℝ 2 m) 0 := by rw [hδ_zero]
  rw [indicatorConstLp_singleton_pt 0 0, lp_zero_marginal 0] at h0_eq
  norm_num at h0_eq

/-- Concrete countable witness on `ℕ × ℕ` exhibiting injective `unbiasedOp` and `bayesOp` with
proper, non-closed, dense ranges. -/
theorem exists_nonclosed_dense_range_witness :
    ∃ (π : Measure ℕ) (_ : IsProbabilityMeasure π)
      (P : Kernel ℕ ℕ) (_ : IsMarkovKernel P),
      (bayesOp π P).ker = ⊥ ∧
      (unbiasedOp π P).ker = ⊥ ∧
      (unbiasedOp π P).range.topologicalClosure = ⊤ ∧
      (bayesOp π P).range.topologicalClosure = ⊤ ∧
      (∃ γ : Lp ℝ 2 π, γ ∉ (unbiasedOp π P).range) ∧
      (∃ δ : Lp ℝ 2 (marginalModelMeasure π P), δ ∉ (bayesOp π P).range) ∧
      ¬ IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π)) ∧
      ¬ IsClosed ((bayesOp π P).range : Set (Lp ℝ 2 (marginalModelMeasure π P))) := by
  refine ⟨geomPriorNat, instIsProbabilityMeasureGeomPriorNat, sparseAtomKernelNat,
    instIsMarkovKernelSparseAtomKernelNat, ker_bayesOp_sparseAtomKernelNat_eq_bot,
    ker_unbiasedOp_sparseAtomKernelNat_eq_bot,
    topologicalClosure_range_unbiasedOp_sparseAtomKernelNat,
    topologicalClosure_range_bayesOp_sparseAtomKernelNat,
    exists_not_mem_range_unbiasedOp_sparseAtomKernelNat,
    exists_not_mem_range_bayesOp_sparseAtomKernelNat, ?_, ?_⟩
  · intro hclosed
    rcases exists_not_mem_range_unbiasedOp_sparseAtomKernelNat with ⟨γ, hγ⟩
    exact hγ (hclosed.submodule_topologicalClosure_eq ▸
      topologicalClosure_range_unbiasedOp_sparseAtomKernelNat ▸ Submodule.mem_top)
  · intro hclosed
    rcases exists_not_mem_range_bayesOp_sparseAtomKernelNat with ⟨δ, hδ⟩
    exact hδ (hclosed.submodule_topologicalClosure_eq ▸
      topologicalClosure_range_bayesOp_sparseAtomKernelNat ▸ Submodule.mem_top)

end CountableWitness


end Papers.arxiv_1512_03508
