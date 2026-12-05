module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import PaperLib.Statistics.Estimation.EstimatorDuality.Density
public import PaperLib.Statistics.Estimation.EstimatorDuality.SampleAsymptotics
public import Papers.arxiv_1512_03508.BernoulliUniform
public import Papers.arxiv_1512_03508.CountableCounterexample

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_1512_03508.Operators

/-!
# Consequences of Adjoint Duality: Projections, Bias–Risk Identity, and Consistency

Formalization of Section 4 ("Some Consequences", lines 250–401) of `main.tex`
(`arXiv:1512.03508v1` by Siamak Noorbaloochi and Glen Meeden, distributed under CC0 1.0),
built on `PaperLib.Statistics.Estimation.EstimatorDuality.{Basic,Density,SampleAsymptotics}`
and `Papers.arxiv_1512_03508.{Operators,BernoulliUniform,CountableCounterexample}`.

## Main declarations

In namespace `Papers.arxiv_1512_03508`:
- **Theorem 1 (Bayes risk reduction under orthogonal projection)**:
  `theorem1_repaired_closure`, `theorem1_repaired_of_isClosed`,
  `theorem1_repaired_of_finiteDimensional`, `theorem1_repaired_of_finiteDimensional_data`,
  `theorem1_counterexample_without_closed_range`.
- **Theorem 2 & Corollary (bias–risk inner-product identity)**:
  `theorem2_general`, `theorem2`, `bayesRisk_eq_zero_of_unbiased_and_bayes`.
- **Theorem 3 (conditional i.i.d. risk decay and Bayes consistency)**:
  `theorem3_risk_decay_div`, `theorem3_pythagorean`, `theorem3`, `theorem3_unconditional`.
- **Joint intended-domain non-vacuity witness**:
  `exists_bernoulliUniform_consequences_witness`.

## Source correspondence

From `main.tex` (`arXiv:1512.03508v1`, Section 4, lines 250–401):
- Lines 253–291 (Theorem 1 & proof): `theorem1_repaired_closure`,
  `theorem1_repaired_of_isClosed`, `theorem1_repaired_of_finiteDimensional`,
  `theorem1_repaired_of_finiteDimensional_data`, `theorem1_counterexample_without_closed_range`.
  In infinite dimensions, Theorem 1 requires topological closure of $\mathcal{R}(\mathcal{U})$ or a
  closed-range / finite-dimensional hypothesis (witnessed by
  `theorem1_counterexample_without_closed_range`).
- Lines 293–326 (Theorem 2 & Corollary): `theorem2_general`, `theorem2`,
  `bayesRisk_eq_zero_of_unbiased_and_bayes`.
- Lines 344–378 (Theorem 3 & proof): `theorem3_risk_decay_div`, `theorem3_pythagorean`
  (using $U_n$ in the Pythagorean decomposition), `theorem3`, `theorem3_unconditional`.
- Joint infinite-dimensional Bernoulli–Uniform verification of Theorems 1–3:
  `exists_bernoulliUniform_consequences_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_1512_03508

/-! ### Theorem 1: Projection onto estimable functions and strict Bayes-risk reduction -/

section Theorem1

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

private lemma norm_sub_eq_iInf_of_decomp_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Submodule ℝ E} {γ γ_e α_0 : E} (hγe : γ_e ∈ K)
    (hα0 : α_0 ∈ Kᗮ) (hdecomp : γ = γ_e + α_0) :
    ‖γ - γ_e‖ = ⨅ γ' : K, ‖γ - (γ' : E)‖ := by
  have hdiff_eq : γ - γ_e = α_0 := by rw [hdecomp]; abel
  refine le_antisymm ?_
    (ciInf_le (f := fun γ' : K ↦ ‖γ - (γ' : E)‖)
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨γ_e, hγe⟩)
  refine le_ciInf fun γ' ↦ ?_
  have hsplit : γ - (γ' : E) = (γ_e - (γ' : E)) + α_0 := by rw [hdecomp]; abel
  have horth : ⟪γ_e - (γ' : E), α_0⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.sub_mem hγe γ'.2) hα0
  have hsq : ‖γ - γ_e‖ ^ 2 ≤ ‖γ - (γ' : E)‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, hdiff_eq]
    linarith [sq_nonneg ‖γ_e - (γ' : E)‖]
  nlinarith [norm_nonneg (γ - γ_e), norm_nonneg (γ - (γ' : E))]

/-- Repaired Theorem 1 using the topological closure `(unbiasedOp π P).range.topologicalClosure`:
if `γ ∉ (unbiasedOp π P).range.topologicalClosure`, then `γ` decomposes uniquely as `γ_e + α_0`
with `γ_e` in the closure and `α_0 ∈ (bayesOp π P).ker`; moreover `bayesOp π P γ_e = bayesOp π P γ`,
`α_0 ≠ 0`, `γ_e` is the metric projection of `γ` onto the closure, and the Bayes risk of
`bayesOp π P γ` drops strictly by `‖α_0‖ ^ 2` when replacing `γ` by `γ_e`. -/
theorem theorem1_repaired_closure (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] {γ : Lp ℝ 2 π} (hγ : γ ∉ (unbiasedOp π P).range.topologicalClosure) :
    ∃! p : Lp ℝ 2 π × Lp ℝ 2 π,
      p.1 ∈ (unbiasedOp π P).range.topologicalClosure ∧
      p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧
      bayesOp π P p.1 = bayesOp π P γ ∧
      p.2 ≠ 0 ∧
      ‖γ - p.1‖ = ⨅ γ' : (unbiasedOp π P).range.topologicalClosure, ‖γ - (γ' : Lp ℝ 2 π)‖ ∧
      bayesRiskL2 π P (bayesOp π P γ) γ = bayesRiskL2 π P (bayesOp π P γ) p.1 + ‖p.2‖ ^ 2 ∧
      bayesRiskL2 π P (bayesOp π P γ) p.1 < bayesRiskL2 π P (bayesOp π P γ) γ := by
  rcases param_orthogonal_decomp π P γ with ⟨⟨γ_e, α_0⟩, ⟨hγe, hα0, hdecomp, -, -⟩, huniq⟩
  have hγe_orth : γ_e ∈ (bayesOp π P).kerᗮ :=
    (topologicalClosure_range_unbiasedOp_eq_orthogonal_ker π P) ▸ hγe
  have hα0_orth : α_0 ∈ (unbiasedOp π P).range.topologicalClosureᗮ :=
    (topologicalClosure_range_unbiasedOp_orthogonal π P).symm ▸ hα0
  have hα0_ne : α_0 ≠ 0 := fun h0 ↦ hγ (by rw [hdecomp, h0, add_zero]; exact hγe)
  refine ⟨(γ_e, α_0), ⟨hγe, hα0, hdecomp, (bayesOp_eq_bayesOp_proj hdecomp hα0).symm, hα0_ne,
    norm_sub_eq_iInf_of_decomp_orthogonal hγe hα0_orth hdecomp,
    bayesRiskL2_bayesOp_add_norm_sq_of_decomp hdecomp hγe_orth hα0,
    bayesRiskL2_bayesOp_lt_of_decomp hdecomp hγe_orth hα0 hα0_ne⟩, ?_⟩
  rintro ⟨q₁, q₂⟩ ⟨hq1, hq2, hqdecomp, -, -, -, -, -⟩
  have hq1_orth : q₁ ∈ (bayesOp π P).kerᗮ :=
    (topologicalClosure_range_unbiasedOp_eq_orthogonal_ker π P) ▸ hq1
  have hq_inner : ⟪q₁, q₂⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hq2 hq1_orth
  have hq_norm : ‖γ‖ ^ 2 = ‖q₁‖ ^ 2 + ‖q₂‖ ^ 2 := by
    conv_lhs => rw [hqdecomp, norm_add_sq_real, hq_inner, mul_zero, add_zero]
  exact huniq (q₁, q₂) ⟨hq1, hq2, hqdecomp, hq_inner, hq_norm⟩

private lemma iInf_sub_eq_of_submodule_eq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {K₁ K₂ : Submodule ℝ E} (hK : K₁ = K₂) (γ : E) :
    (⨅ γ' : K₁, ‖γ - (γ' : E)‖) = ⨅ γ' : K₂, ‖γ - (γ' : E)‖ := by
  subst hK; rfl

/-- Closed-range Theorem 1: when `(unbiasedOp π P).range` is closed and
`γ ∉ (unbiasedOp π P).range`, `γ` decomposes uniquely as `γ_e + α_0` with
`γ_e ∈ (unbiasedOp π P).range` and `α_0 ∈ (bayesOp π P).ker`, satisfying the same projection,
Bayes-estimator invariance, and strict risk-reduction conclusions without closures. -/
theorem theorem1_repaired_of_isClosed (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (hclosed : IsClosed ((unbiasedOp π P).range : Set (Lp ℝ 2 π)))
    {γ : Lp ℝ 2 π} (hγ : γ ∉ (unbiasedOp π P).range) :
    ∃! p : Lp ℝ 2 π × Lp ℝ 2 π,
      p.1 ∈ (unbiasedOp π P).range ∧
      p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧
      bayesOp π P p.1 = bayesOp π P γ ∧
      p.2 ≠ 0 ∧
      ‖γ - p.1‖ = ⨅ γ' : (unbiasedOp π P).range, ‖γ - (γ' : Lp ℝ 2 π)‖ ∧
      bayesRiskL2 π P (bayesOp π P γ) γ = bayesRiskL2 π P (bayesOp π P γ) p.1 + ‖p.2‖ ^ 2 ∧
      bayesRiskL2 π P (bayesOp π P γ) p.1 < bayesRiskL2 π P (bayesOp π P γ) γ := by
  have hclos : (unbiasedOp π P).range.topologicalClosure = (unbiasedOp π P).range :=
    hclosed.submodule_topologicalClosure_eq
  have hγ_clos : γ ∉ (unbiasedOp π P).range.topologicalClosure := by rwa [hclos]
  rcases theorem1_repaired_closure π P hγ_clos with
    ⟨p, ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩, hp_uniq⟩
  have hinf := iInf_sub_eq_of_submodule_eq hclos γ
  refine ⟨p, ⟨hclos ▸ hp1, hp2, hp3, hp4, hp5, hp6.trans hinf, hp7, hp8⟩, ?_⟩
  rintro q ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩
  exact hp_uniq q ⟨hclos.symm ▸ hq1, hq2, hq3, hq4, hq5, hq6.trans hinf.symm, hq7, hq8⟩

/-- Finite-dimensional parameter-space specialization of Theorem 1. -/
theorem theorem1_repaired_of_finiteDimensional (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (Lp ℝ 2 π)]
    {γ : Lp ℝ 2 π} (hγ : γ ∉ (unbiasedOp π P).range) :
    ∃! p : Lp ℝ 2 π × Lp ℝ 2 π,
      p.1 ∈ (unbiasedOp π P).range ∧
      p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧
      bayesOp π P p.1 = bayesOp π P γ ∧
      p.2 ≠ 0 ∧
      ‖γ - p.1‖ = ⨅ γ' : (unbiasedOp π P).range, ‖γ - (γ' : Lp ℝ 2 π)‖ ∧
      bayesRiskL2 π P (bayesOp π P γ) γ = bayesRiskL2 π P (bayesOp π P γ) p.1 + ‖p.2‖ ^ 2 ∧
      bayesRiskL2 π P (bayesOp π P γ) p.1 < bayesRiskL2 π P (bayesOp π P γ) γ :=
  theorem1_repaired_of_isClosed π P (isClosed_range_unbiasedOp_of_finiteDimensional π P) hγ

/-- Finite-dimensional data-space specialization of Theorem 1 (covering infinite-dimensional
parameter spaces with finitely many data outcomes). -/
theorem theorem1_repaired_of_finiteDimensional_data (π : Measure Θ) [IsProbabilityMeasure π]
    (P : Kernel Θ X) [IsMarkovKernel P] [FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P))]
    {γ : Lp ℝ 2 π} (hγ : γ ∉ (unbiasedOp π P).range) :
    ∃! p : Lp ℝ 2 π × Lp ℝ 2 π,
      p.1 ∈ (unbiasedOp π P).range ∧
      p.2 ∈ (bayesOp π P).ker ∧
      γ = p.1 + p.2 ∧
      bayesOp π P p.1 = bayesOp π P γ ∧
      p.2 ≠ 0 ∧
      ‖γ - p.1‖ = ⨅ γ' : (unbiasedOp π P).range, ‖γ - (γ' : Lp ℝ 2 π)‖ ∧
      bayesRiskL2 π P (bayesOp π P γ) γ = bayesRiskL2 π P (bayesOp π P γ) p.1 + ‖p.2‖ ^ 2 ∧
      bayesRiskL2 π P (bayesOp π P γ) p.1 < bayesRiskL2 π P (bayesOp π P γ) γ :=
  theorem1_repaired_of_isClosed π P (isClosed_range_unbiasedOp_of_finiteDimensional_data π P) hγ

/-- Counterexample showing that Theorem 1 fails without closed range: on
`(geomPriorNat, sparseAtomKernelNat)`, `(unbiasedOp geomPriorNat sparseAtomKernelNat).range` is
proper (`≠ ⊤`), yet there exists `γ` outside the range for which no
`γ_e ∈ (unbiasedOp geomPriorNat sparseAtomKernelNat).range` has the same Bayes estimator. -/
theorem theorem1_counterexample_without_closed_range :
    (unbiasedOp geomPriorNat sparseAtomKernelNat).range ≠ ⊤ ∧
    ∃ γ : Lp ℝ 2 geomPriorNat,
      γ ∉ (unbiasedOp geomPriorNat sparseAtomKernelNat).range ∧
      ¬ ∃ γ_e ∈ (unbiasedOp geomPriorNat sparseAtomKernelNat).range,
        bayesOp geomPriorNat sparseAtomKernelNat γ_e =
          bayesOp geomPriorNat sparseAtomKernelNat γ := by
  rcases exists_not_mem_range_unbiasedOp_sparseAtomKernelNat with ⟨γ, hγ⟩
  refine ⟨fun htop ↦ hγ (htop ▸ Submodule.mem_top), γ, hγ, ?_⟩
  rintro ⟨γ_e, hγe, heq⟩
  have hker : γ - γ_e ∈ (bayesOp geomPriorNat sparseAtomKernelNat).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, heq, sub_self]
  rw [ker_bayesOp_sparseAtomKernelNat_eq_bot, Submodule.mem_bot, sub_eq_zero] at hker
  exact hγ (hker ▸ hγe)

end Theorem1

/-! ### Theorem 2 and Corollary: Bias–risk inner-product identity -/

section Theorem2

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- General bias–risk inner-product identity: for every `γ : Lp ℝ 2 π`, letting
`δ := bayesOp π P γ`, `lam := unbiasedOp π P δ`, and `b := γ - lam`, the Bayes risk of `δ`
for estimating `γ` equals `⟪b, γ⟫_ℝ`. -/
theorem theorem2_general (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (γ : Lp ℝ 2 π) :
    bayesRiskL2 π P (bayesOp π P γ) γ = ⟪γ - unbiasedOp π P (bayesOp π P γ), γ⟫_ℝ :=
  bayesRiskL2_bayesOp_eq_inner_bias π P γ

/-- Paper specialization of Theorem 2 when `γ ∈ (unbiasedOp π P).range`. -/
theorem theorem2 (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X) [IsMarkovKernel P]
    {γ : Lp ℝ 2 π} (hγ : γ ∈ (unbiasedOp π P).range) :
    bayesRiskL2 π P (bayesOp π P γ) γ = ⟪γ - unbiasedOp π P (bayesOp π P γ), γ⟫_ℝ := by
  rcases hγ with ⟨u, hu⟩
  rw [← hu]
  exact theorem2_general π P (unbiasedOp π P u)

/-- Corollary to Theorem 2: any estimator that is both Bayes and unbiased for `γ` has Bayes risk
equal to `0`. -/
theorem bayesRisk_eq_zero_of_unbiased_and_bayes {π : Measure Θ} [IsProbabilityMeasure π]
    {P : Kernel Θ X} [IsMarkovKernel P] {δ : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hbayes : δ = bayesOp π P γ) (hunb : unbiasedOp π P δ = γ) :
    bayesRiskL2 π P δ γ = 0 := by
  rw [hbayes, theorem2_general π P γ, ← hbayes, hunb, sub_self, inner_zero_left]

end Theorem2

/-! ### Theorem 3: Conditional i.i.d. sample-mean risk decay and Bayes consistency -/

section Theorem3

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Exact $1/n$ Bayes-risk decay for the sample mean of `n ≥ 1` conditionally i.i.d. copies of
an unbiased estimator `U` of `γ`. -/
theorem theorem3_risk_decay_div {π : Measure Θ} [IsProbabilityMeasure π] {P : Kernel Θ X}
    [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) {n : ℕ} (hn : 0 < n) :
    bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ = bayesRiskL2 π P U γ / n :=
  bayesRiskL2_iidSampleMeanL2_eq_div hunb hn

/-- Repaired Pythagorean identity for the $n$-sample empirical mean `U_n = iidSampleMeanL2 π P n U`
and the $n$-sample Bayes estimator `δ_{π,n} = bayesOp π (iidKernel P n) γ`. -/
theorem theorem3_pythagorean (π : Measure Θ) [IsProbabilityMeasure π] (P : Kernel Θ X)
    [IsMarkovKernel P] (n : ℕ) (U : Lp ℝ 2 (marginalModelMeasure π P)) (γ : Lp ℝ 2 π) :
    bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ =
      ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2 +
        bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ :=
  (bayesRiskL2_iidSampleMeanL2_eq_add_bayesOp π P n U γ).trans (add_comm _ _)

/-- Theorem 3: given an unbiased estimator `U` of `γ` and `Tendsto` of the empirical-mean Bayes
risk to `0`, both (i) the $n$-sample Bayes risk of `bayesOp π (iidKernel P n) γ` tends to `0` and
(ii) the squared $L^2$ discrepancy `‖U_n - δ_{π,n}‖^2` tends to `0`. -/
theorem theorem3 {π : Measure Θ} [IsProbabilityMeasure π] {P : Kernel Θ X} [IsMarkovKernel P]
    {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π} (hunb : unbiasedOp π P U = γ)
    (hlim : Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ)
      atTop (𝓝 0) := tendsto_bayesRiskL2_bayesOp_iid hunb
  refine ⟨hi, ?_⟩
  have hdiff : (fun n ↦ ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2) =
      fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ -
        bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ := by
    ext n; linarith [theorem3_pythagorean π P n U γ]
  rw [hdiff]
  simpa using hlim.sub hi

/-- Unconditional version of Theorem 3 deriving both limits directly from `unbiasedOp π P U = γ`.
-/
theorem theorem3_unconditional {π : Measure Θ} [IsProbabilityMeasure π] {P : Kernel Θ X}
    [IsMarkovKernel P] {U : Lp ℝ 2 (marginalModelMeasure π P)} {γ : Lp ℝ 2 π}
    (hunb : unbiasedOp π P U = γ) :
    Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ) γ)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ‖ ^ 2)
      atTop (𝓝 0) :=
  ⟨tendsto_bayesRiskL2_bayesOp_iid hunb, tendsto_norm_sq_iidSampleMeanL2_sub_bayesOp hunb⟩

end Theorem3

/-! ### Joint intended-domain non-vacuity witness on Bernoulli–Uniform -/

section BernoulliUniformWitness

private lemma bernoulliUniformPrior_not_finiteDimensional :
    let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
    ¬ FiniteDimensional ℝ (Lp ℝ 2 π) := by
  intro π hfin
  have hprob : IsProbabilityMeasure π := isProbabilityMeasure_bernoulliUniformPrior
  let S : ℕ → Set ℝ := fun n ↦ Ico ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)
  have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_Ico
  have hS_sub (n : ℕ) : S n ⊆ Ioo (0 : ℝ) 1 := by
    intro θ hθ
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have hpow_le : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact ⟨hpow_pos.trans_le hθ.1, hθ.2.trans_le hpow_le⟩
  have hπ_S (n : ℕ) : π (S n) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1)) := by
    dsimp only [π]
    rw [densityPrior_def, withDensity_apply _ (hS_meas n)]
    have hcongr : EqOn (fun θ ↦ ENNReal.ofReal (Set.indicator (Ioo (0 : ℝ) 1) 1 θ))
        (fun _ ↦ 1) (S n) := fun θ hθ ↦ by
      simp [Set.indicator_of_mem (hS_sub n hθ)]
    rw [setLIntegral_congr_fun (hS_meas n) hcongr, setLIntegral_const, one_mul, Real.volume_Ico]
  have hS_pos (n : ℕ) : 0 < π.real (S n) := by
    rw [measureReal_def, hπ_S n, ENNReal.toReal_ofReal]
    · have : (2 : ℝ)⁻¹ ^ (n + 1) < (2 : ℝ)⁻¹ ^ n := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
      linarith
    · have : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
      linarith
  have hS_disj : Pairwise fun m n ↦ Disjoint (S m) (S n) := by
    intro m n hmn
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro θ ⟨hm, hn⟩
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      linarith [hm.1, hn.2]
    · have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      linarith [hm.2, hn.1]
  let e : ℕ → Lp ℝ 2 π := fun n ↦
    indicatorConstLp 2 (hS_meas n) (measure_ne_top π (S n)) (1 : ℝ)
  have he_ne (n : ℕ) : e n ≠ 0 := by
    intro h0
    have hinner : ⟪e n, e n⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self] at hinner
    linarith [hS_pos n]
  have he_orth : Pairwise fun m n ↦ ⟪e m, e n⟫_ℝ = 0 := by
    intro m n hmn
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
      (hS_disj hmn).inter_eq, measureReal_empty]
  have hli : LinearIndependent ℝ e := linearIndependent_of_ne_zero_of_inner_eq_zero he_ne he_orth
  let N := Module.finrank ℝ (Lp ℝ 2 π) + 1
  have hcard := (hli.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  simp only [Fintype.card_fin, N] at hcard
  omega

private lemma indicator_Ioo_meas : Measurable (Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ)) :=
  measurable_one.indicator measurableSet_Ioo

private lemma indicator_Ioo_nonneg' (θ : ℝ) : 0 ≤ Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ := by
  by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma memLp_bernoulliUniform_id :
    MemLp (fun θ : ℝ ↦ θ) 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)) := by
  have hsm : AEStronglyMeasurable (fun θ : ℝ ↦ θ)
      (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hsm,
    integrable_densityPrior_iff indicator_Ioo_meas indicator_Ioo_nonneg']
  have hmul : (fun θ : ℝ ↦ θ ^ 2 * Set.indicator (Ioo (0 : ℝ) 1) 1 θ) =
      (Ioo (0 : ℝ) 1).indicator fun θ ↦ θ ^ 2 := by
    ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]
  rw [hmul, integrable_indicator_iff measurableSet_Ioo]
  exact (((continuous_pow 2).continuousOn.integrableOn_Icc)).mono_set Ioo_subset_Icc_self

private lemma eq_of_ae_eq_bernoulliUniform_marginal {f g : Bool → ℝ}
    (h : f =ᵐ[marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)] g) (x : Bool) : f x = g x := by
  by_contra hne
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rcases marginalModelMeasure_bernoulliUniform with ⟨h0, h1⟩
  cases x
  · rw [h0] at hs; simp at hs
  · rw [h1] at hs; simp at hs

private lemma integral_bernoulliUniform_poly2 (c₀ c₁ c₂ : ℝ) {u : ℝ → ℝ}
    (hu : u =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2) :
    ∫ θ, u θ ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) =
      c₀ + c₁ / 2 + c₂ / 3 := by
  rw [integral_congr_ae hu, integral_densityPrior indicator_Ioo_meas indicator_Ioo_nonneg']
  have hmul : (fun θ ↦ (c₀ + c₁ * θ + c₂ * θ ^ 2) * Set.indicator (Ioo (0 : ℝ) 1) 1 θ) =
      (Ioo (0 : ℝ) 1).indicator fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2 := by
    ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]
  rw [hmul, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hc := (by fun_prop : Continuous fun _ : ℝ ↦ c₀).intervalIntegrable (μ := volume) 0 1
  have h1 := (by fun_prop : Continuous fun θ : ℝ ↦ c₁ * θ).intervalIntegrable (μ := volume) 0 1
  have h2 := (by fun_prop : Continuous fun θ : ℝ ↦ θ ^ 2).intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegral.integral_add (hc.add h1) (h2.const_mul c₂),
    intervalIntegral.integral_add hc h1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_id, integral_pow]; ring

private lemma ae_mem_Ioo_bernoulliUniform :
    ∀ᵐ θ ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1), θ ∈ Ioo (0 : ℝ) 1 := by
  rw [densityPrior_def, ae_withDensity_iff indicator_Ioo_meas.ennreal_ofReal]
  refine ae_of_all _ fun θ hθ ↦ ?_
  by_contra hnot
  apply hθ
  simp [Set.indicator_of_notMem hnot]

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Bernoulli(`θ`)–Uniform
(`0, 1`) model verifying:
- `Lp ℝ 2 π` is infinite-dimensional;
- Theorem 1 applies non-trivially to `γ₁(θ) = 1 - θ^2` (`γ₁ ∉ range`, unique decomposition
  `γ₁ = γ_e + α`, metric-projection characterization, and strict Bayes-risk drop from `11/180` to
  `1/18`);
- Theorem 2 applies both generally (`r(δ_π, γ₁) = ⟪b₁, γ₁⟫ = 11/180`) and on `γ₂ ∈ range`;
- Theorem 3 applies non-trivially to `U(b) = if b then 1 else 0` (`γ₂(θ) = θ`), with strictly
  positive single-sample risk `τ = bayesRiskL2 π P U γ₂ = 1/6 > 0` decaying as `(1/6) / n → 0`
  and `L²` convergence of `U_n` to `δ_{π,n}`. -/
theorem exists_bernoulliUniform_consequences_witness :
    let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
    let P := densityKernel Measure.count bernoulliLikelihood
    ∃ (_ : IsProbabilityMeasure π) (_ : IsMarkovKernel P)
      (γ₁ γ_e α : Lp ℝ 2 π)
      (U : Lp ℝ 2 (marginalModelMeasure π P)) (γ₂ : Lp ℝ 2 π),
      ¬ FiniteDimensional ℝ (Lp ℝ 2 π) ∧
      (γ₁ : ℝ → ℝ) =ᵐ[π] (fun θ ↦ 1 - θ ^ 2) ∧
      γ₁ ∉ (unbiasedOp π P).range.topologicalClosure ∧
      γ₁ ∉ (unbiasedOp π P).range ∧
      γ_e ∈ (unbiasedOp π P).range ∧
      α ∈ (bayesOp π P).ker ∧
      γ₁ = γ_e + α ∧
      α ≠ 0 ∧
      bayesOp π P γ_e = bayesOp π P γ₁ ∧
      ‖γ₁ - γ_e‖ = ⨅ γ' : (unbiasedOp π P).range, ‖γ₁ - (γ' : Lp ℝ 2 π)‖ ∧
      bayesRiskL2 π P (bayesOp π P γ₁) γ_e < bayesRiskL2 π P (bayesOp π P γ₁) γ₁ ∧
      bayesRiskL2 π P (bayesOp π P γ₁) γ₁ =
        ⟪γ₁ - unbiasedOp π P (bayesOp π P γ₁), γ₁⟫_ℝ ∧
      ⟪γ₁ - unbiasedOp π P (bayesOp π P γ₁), γ₁⟫_ℝ = 11 / 180 ∧
      (U : Bool → ℝ) = (fun b ↦ if b then 1 else 0) ∧
      (γ₂ : ℝ → ℝ) =ᵐ[π] (fun θ ↦ θ) ∧
      unbiasedOp π P U = γ₂ ∧
      bayesRiskL2 π P (bayesOp π P γ₂) γ₂ =
        ⟪γ₂ - unbiasedOp π P (bayesOp π P γ₂), γ₂⟫_ℝ ∧
      bayesRiskL2 π P U γ₂ = 1 / 6 ∧
      (0 : ℝ) < bayesRiskL2 π P U γ₂ ∧
      (∀ {n : ℕ}, 0 < n →
        bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ₂ = (1 / 6 : ℝ) / n) ∧
      Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ₂)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (bayesOp π (iidKernel P n) γ₂) γ₂)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖iidSampleMeanL2 π P n U - bayesOp π (iidKernel P n) γ₂‖ ^ 2)
        atTop (𝓝 0) := by
  rcases exists_bernoulliUniform_density_witness with
    ⟨hπ_prob, hP_mark, γ₁, γ_e, α, hγ1_ae, -, -, hdecomp, hγe_range, -, hα_ker, hα_ne, -, -,
      -, -, hrisk1_full, hrisk1_lt⟩
  let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
  let P := densityKernel Measure.count bernoulliLikelihood
  have hγ1_not_clos : γ₁ ∉ (unbiasedOp π P).range.topologicalClosure := by
    intro hmem
    have hγe_clos : γ_e ∈ (unbiasedOp π P).range.topologicalClosure :=
      Submodule.le_topologicalClosure _ hγe_range
    have hα_clos : α ∈ (unbiasedOp π P).range.topologicalClosure := by
      have hα_sub : α = γ₁ - γ_e := by rw [hdecomp]; abel
      exact hα_sub ▸ Submodule.sub_mem _ hmem hγe_clos
    rw [topologicalClosure_range_unbiasedOp_eq_orthogonal_ker π P] at hα_clos
    exact hα_ne (Submodule.disjoint_def.mp (bayesOp π P).ker.orthogonal_disjoint _ hα_ker hα_clos)
  have hγ1_not_range : γ₁ ∉ (unbiasedOp π P).range :=
    fun hmem ↦ hγ1_not_clos (Submodule.le_topologicalClosure _ hmem)
  have hmem_bool : ∀ f : Bool → ℝ, MemLp f 2 (marginalModelMeasure π P) := fun f ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  let φ : (Bool → ℝ) →ₗ[ℝ] Lp ℝ 2 (marginalModelMeasure π P) :=
    { toFun := fun f ↦ (hmem_bool f).toLp f
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hmem_bool (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem_bool f).toLp f) ((hmem_bool g).toLp g),
          (hmem_bool f).coeFn_toLp, (hmem_bool g).coeFn_toLp] with b h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hmem_bool (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem_bool f).toLp f), (hmem_bool f).coeFn_toLp] with b h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3] }
  have hsurj : Function.Surjective φ := fun δ ↦ ⟨(δ : Bool → ℝ), by
    rw [Lp.ext_iff]; exact (hmem_bool (δ : Bool → ℝ)).coeFn_toLp⟩
  have hfin_data : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure π P)) :=
    Module.Finite.of_surjective φ hsurj
  have hthm1 := theorem1_repaired_of_finiteDimensional_data π P hγ1_not_range
  rcases hthm1 with ⟨⟨q₁, q₂⟩, ⟨-, -, -, hqbay, -, hqproj, -, -⟩, hquniq⟩
  have hqeq : (γ_e, α) = (q₁, q₂) :=
    hquniq (γ_e, α) ⟨hγe_range, hα_ker, hdecomp, (bayesOp_eq_bayesOp_proj hdecomp hα_ker).symm,
      hα_ne, by
        have hα_orth : α ∈ (unbiasedOp π P).rangeᗮ := by
          rw [orthogonal_range_unbiasedOp]; exact hα_ker
        exact norm_sub_eq_iInf_of_decomp_orthogonal hγe_range hα_orth hdecomp,
      bayesRiskL2_bayesOp_add_norm_sq_of_decomp hdecomp (by
        rw [← topologicalClosure_range_unbiasedOp_eq_orthogonal_ker π P]
        exact Submodule.le_topologicalClosure _ hγe_range) hα_ker,
      hrisk1_lt⟩
  have hfst : γ_e = q₁ := congrArg Prod.fst hqeq
  have hγe_bay : bayesOp π P γ_e = bayesOp π P γ₁ := by rwa [hfst]
  have hγe_proj : ‖γ₁ - γ_e‖ = ⨅ γ' : (unbiasedOp π P).range, ‖γ₁ - (γ' : Lp ℝ 2 π)‖ := by
    rwa [hfst]
  have hthm2_eq : bayesRiskL2 π P (bayesOp π P γ₁) γ₁ =
      ⟪γ₁ - unbiasedOp π P (bayesOp π P γ₁), γ₁⟫_ℝ := theorem2_general π P γ₁
  have hthm2_val : ⟪γ₁ - unbiasedOp π P (bayesOp π P γ₁), γ₁⟫_ℝ = 11 / 180 := by
    rw [← hthm2_eq]; exact hrisk1_full
  let fU : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hfU_mem : MemLp fU 2 (marginalModelMeasure π P) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  let U : Lp ℝ 2 (marginalModelMeasure π P) := hfU_mem.toLp fU
  have hU_pt : (U : Bool → ℝ) = fU :=
    funext (eq_of_ae_eq_bernoulliUniform_marginal hfU_mem.coeFn_toLp)
  have hfγ2_mem : MemLp (fun θ : ℝ ↦ θ) 2 π := memLp_bernoulliUniform_id
  let γ₂ : Lp ℝ 2 π := hfγ2_mem.toLp (fun θ ↦ θ)
  have hγ2_ae : (γ₂ : ℝ → ℝ) =ᵐ[π] fun θ ↦ θ := hfγ2_mem.coeFn_toLp
  have hunb_U : unbiasedOp π P U = γ₂ := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_unbiasedOp_bernoulliUniform_ae_eq U, hγ2_ae] with θ h1 h2
    rw [h1, hU_pt, h2]; simp only [fU, Bool.false_eq_true, ↓reduceIte]; ring
  have hthm2_γ2 : bayesRiskL2 π P (bayesOp π P γ₂) γ₂ =
      ⟪γ₂ - unbiasedOp π P (bayesOp π P γ₂), γ₂⟫_ℝ :=
    theorem2 π P ⟨U, hunb_U⟩
  have hrisk_U : bayesRiskL2 π P U γ₂ = 1 / 6 := by
    rw [(bayesRisk_eq_integral_joint π P U γ₂).2]
    have hae : (fun θ ↦ ∫ x, ((U : Bool → ℝ) x - (γ₂ : ℝ → ℝ) θ) ^ 2 ∂(P θ)) =ᵐ[π]
        fun θ ↦ 0 + 1 * θ + (-1) * θ ^ 2 := by
      filter_upwards [ae_mem_Ioo_bernoulliUniform, hγ2_ae] with θ hIoo hθ
      rw [integral_densityKernel measurable_bernoulliLikelihood bernoulliLikelihood_nonneg θ,
        integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
        bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hIoo),
        bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hIoo), hU_pt, hθ]
      simp only [fU, Bool.false_eq_true, ↓reduceIte]; ring
    rw [integral_bernoulliUniform_poly2 0 1 (-1) hae]; norm_num
  have hdecay : ∀ {n : ℕ}, 0 < n →
      bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ₂ = (1 / 6 : ℝ) / n := by
    intro n hn; rw [theorem3_risk_decay_div hunb_U hn, hrisk_U]
  have hlim_Un : Tendsto (fun n ↦ bayesRiskL2 π (iidKernel P n) (iidSampleMeanL2 π P n U) γ₂)
      atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 / 6 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hdecay hn).symm
  rcases theorem3 hunb_U hlim_Un with ⟨hlim_bayes, hlim_diff⟩
  exact ⟨hπ_prob, hP_mark, γ₁, γ_e, α, U, γ₂, bernoulliUniformPrior_not_finiteDimensional,
    hγ1_ae, hγ1_not_clos, hγ1_not_range, hγe_range, hα_ker, hdecomp, hα_ne, hγe_bay, hγe_proj,
    hrisk1_lt, hthm2_eq, hthm2_val, hU_pt, hγ2_ae, hunb_U, hthm2_γ2, hrisk_U,
    by rw [hrisk_U]; norm_num, @hdecay, hlim_Un, hlim_bayes, hlim_diff⟩

end BernoulliUniformWitness

end Papers.arxiv_1512_03508
