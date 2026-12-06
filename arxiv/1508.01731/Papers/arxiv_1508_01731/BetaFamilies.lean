module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_1508_01731.AdditiveStieltjes
public import Papers.arxiv_1508_01731.OrderWeights

import Papers.arxiv_1508_01731.BetaIntegrals
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Families of Four-Parameter Beta Distributions from Randomly Weighted Averages

Main distribution theorems, transform factorizations, examples, and non-vacuity benchmarks for
Rasool Roozegar, *Certain Family of Some Beta Distributions Arising from Distribution of Randomly
Weighted Average* (`arXiv:1508.01731v1`, `main.tex`; all declarations live in
`namespace Papers.arxiv_1508_01731`):

1. **Stieltjes and additive Stieltjes transform factorizations for randomly weighted averages**:
   multiplicative factorization of `additiveStieltjesTransform` and `realAdditiveStieltjesTransform`
   on compactly supported laws, multiplicative factorization of `genStieltjesTransform` for
   `selectedRandomlyWeightedAverage` and `randomlyWeightedAverage` across arbitrary real laws on
   `{z : ℂ | z.im ≠ 0}` and across `[a, b]`-supported laws on `ℂ \ [a, b]`, and a probability-space
   counterexample on disconnected supports `[-2, -1]` and `[1, 2]` at `z = 0`.
2. **Closed-form real additive Stieltjes transforms of four-parameter Beta distributions**:
   Gauss hypergeometric representation and exact closed-form evaluations for
   `fourParamBetaMeasure s (r - s) a b`, `fourParamBetaMeasure (r + 1 / 2) (r + 1 / 2) a b`,
   `fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b`, and
   `fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b`.
3. **Closure of four-parameter Beta and power semicircle families under RWAs**:
   distribution laws for `dirichletWeightedAverage`, `selectedRandomlyWeightedAverage`, and
   `randomlyWeightedAverage` on `fourParamBetaMeasure` and `powerSemicircleMeasure` across arbitrary
   real endpoints `a, b`, together with canonical probability-space realizations.
4. **Special two-component and uniform/semicircle examples and non-degenerate benchmarks**:
   exact laws and additive Stieltjes transforms for two-component Beta-weighted averages, uniform
   `Dir(2, ..., 2)` and Wigner semicircle `Dir(3, ..., 3)` averages, a probability-space
   counterexample to the printed prefactor in Example 4.2, and a joint intended-domain witness on
   `n = 5, k = 3` with unequal cut steps `(2, 2, 1)` on `[-1, 2]`.

## Main declarations

* `hasLaw_dirichletWeightedAverage_dirichletWeightedLaw`,
  `additiveStieltjesTransform_dirichletWeightedAverage`,
  `realAdditiveStieltjesTransform_dirichletWeightedAverage`,
  `additiveStieltjesTransform_selectedRandomlyWeightedAverage`,
  `realAdditiveStieltjesTransform_selectedRandomlyWeightedAverage`,
  `additiveStieltjesTransform_randomlyWeightedAverage`,
  `realAdditiveStieltjesTransform_randomlyWeightedAverage`,
  `genStieltjesTransform_selectedRandomlyWeightedAverage`,
  `genStieltjesTransform_randomlyWeightedAverage`,
  `genStieltjesTransform_selectedRandomlyWeightedAverage_of_Icc`,
  `genStieltjesTransform_randomlyWeightedAverage_of_Icc`,
  `exists_randomlyWeightedAverage_disconnected_support_stieltjes_counterexample`.
* `realAdditiveStieltjesTransform_fourParamBetaMeasure_eq_ordinaryHypergeometric`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_sum`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_sub_half`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half_sub_half`.
* `hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_add_half`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half_eq_nat`,
  `hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_sum`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_sum`,
  `hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_half`,
  `hasLaw_randomlyWeightedAverage_arcsine_eq_powerSemicircleMeasure`,
  `exists_randomlyWeightedAverage_hasLaw_powerSemicircleMeasure`.
* `hasLaw_fin_two_dirichletMeasure_of_hasLaw_betaMeasure`,
  `hasLaw_weightedAverage_example_four_one`, `realAdditiveStieltjesTransform_example_four_one`,
  `hasLaw_weightedAverage_example_four_two`, `realAdditiveStieltjesTransform_example_four_two`,
  `exists_example_four_two_printed_ast_counterexample`,
  `hasLaw_dirichletWeightedAverage_uniformMeasure_two`,
  `hasLaw_selectedRandomlyWeightedAverage_uniformMeasure_two`,
  `hasLaw_dirichletWeightedAverage_semicircle_three`,
  `hasLaw_dirichletWeightedAverage_map_semicircleMeasure_three`,
  `hasLaw_selectedRandomlyWeightedAverage_semicircle_three`,
  `exists_nondegenerate_selectedRandomlyWeightedAverage_benchmark`.

## Source correspondence

* `main.tex` (`arXiv:1508.01731v1`), Section 1, lines 80–86,
  equation `(1.3)` and unnumbered `S_n` specialization:
  `genStieltjesTransform_selectedRandomlyWeightedAverage`,
  `genStieltjesTransform_randomlyWeightedAverage`,
  `genStieltjesTransform_selectedRandomlyWeightedAverage_of_Icc`,
  `genStieltjesTransform_randomlyWeightedAverage_of_Icc`,
  `exists_randomlyWeightedAverage_disconnected_support_stieltjes_counterexample`.
* `main.tex` (`arXiv:1508.01731v1`), Section 2, lines 145–155,
  Theorem 2.2: `additiveStieltjesTransform_dirichletWeightedAverage`,
  `realAdditiveStieltjesTransform_dirichletWeightedAverage`,
  `additiveStieltjesTransform_selectedRandomlyWeightedAverage`,
  `realAdditiveStieltjesTransform_selectedRandomlyWeightedAverage`,
  `additiveStieltjesTransform_randomlyWeightedAverage`,
  `realAdditiveStieltjesTransform_randomlyWeightedAverage`.
* `main.tex` (`arXiv:1508.01731v1`), Section 3, lines 160–221,
  Theorem 3.1, Theorem 3.2, Corollary 3.1, and Corollary 3.2:
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half`,
  `hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_add_half`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half_eq_nat`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_eq_ordinaryHypergeometric`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_sum`,
  `hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_sum`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_sum`,
  `hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half`,
  `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_half`,
  `hasLaw_randomlyWeightedAverage_arcsine_eq_powerSemicircleMeasure`,
  `exists_randomlyWeightedAverage_hasLaw_powerSemicircleMeasure`.
* `main.tex` (`arXiv:1508.01731v1`), Section 4, lines 227–243,
  Examples 4.1–4.4: `realAdditiveStieltjesTransform_fourParamBetaMeasure_sub_half`,
  `hasLaw_weightedAverage_example_four_one`,
  `realAdditiveStieltjesTransform_example_four_one`,
  `realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half_sub_half`,
  `hasLaw_weightedAverage_example_four_two`,
  `realAdditiveStieltjesTransform_example_four_two`,
  `hasLaw_dirichletWeightedAverage_uniformMeasure_two`,
  `hasLaw_selectedRandomlyWeightedAverage_uniformMeasure_two`,
  `hasLaw_dirichletWeightedAverage_semicircle_three`,
  `hasLaw_dirichletWeightedAverage_map_semicircleMeasure_three`,
  `hasLaw_selectedRandomlyWeightedAverage_semicircle_three`.

## Formalization notes

* In `main.tex` (`arXiv:1508.01731v1`), Section 1, lines 81 and 85,
  equation `(1.3)` and its `S_n` specialization state the generalized Stieltjes factorization on
  `z ∈ ℂ ∩ ⋂_i (\mathrm{supp} F_i)^c`. When component supports are disconnected, the convex
  combination `S_n` fills the convex hull between them: at `n = 2` with
  `F_1 = \mathrm{Uniform}(-2, -1)` and `F_2 = \mathrm{Uniform}(1, 2)`, `z = 0` lies outside
  `[-2, -1] ∪ [1, 2]` with integrable marginal kernels and strictly negative transform product, yet
  `0 ∈ \mathrm{supp} F_{S_2}` where `(0 - s) ^ (-2)` diverges (`∫⁻ = ⊤`, `¬ Integrable`),
  established in `exists_randomlyWeightedAverage_disconnected_support_stieltjes_counterexample`.
  The factorization holds for arbitrary marginal laws on `z.im ≠ 0`
  (`genStieltjesTransform_selectedRandomlyWeightedAverage`,
  `genStieltjesTransform_randomlyWeightedAverage`) and on `ℂ \ [a, b]` whenever all marginal laws
  are supported in a common interval `[a, b]`
  (`genStieltjesTransform_selectedRandomlyWeightedAverage_of_Icc`,
  `genStieltjesTransform_randomlyWeightedAverage_of_Icc`).
* In `main.tex` (`arXiv:1508.01731v1`), Section 4, Example 4.2,
  line 235, the displayed additive Stieltjes transform prints the first factor as
  `2 / √(1 - z a b + √(1 - z (a + b) + a b z ^ 2))`. Under all assumptions of Example 4.2 at
  `a = -1`, `b = 1`, `m = 2`, the printed expression disagrees with the actual additive Stieltjes
  transform both at `z = 0` (`1 ≠ 2 / √2`) and at `z = 3 / 5` (`50 / 27 ≠ 20 / (9 * √(12 / 5))`),
  established in `exists_example_four_two_printed_ast_counterexample`. The exact transform with
  leading factor `2 / (1 - b * z + √(1 - z * (a + b) + a * b * z ^ 2))` is proved in
  `realAdditiveStieltjesTransform_example_four_two`.
-/

public section

namespace Papers.arxiv_1508_01731

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-! ### Transform factorizations for Dirichlet and order-statistic weighted averages -/

section TransformFactorizations

/-- When `V` has law `dirichletMeasure r`, the `X_i` are mutually independent with marginal laws
`F_i`, and `V` is independent of `(X_1, ..., X_k)`, `dirichletWeightedAverage V X` has law
`dirichletWeightedLaw r F`. -/
theorem hasLaw_dirichletWeightedAverage_dirichletWeightedLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {r : Fin k → ℝ}
    {F : Fin k → Measure ℝ} {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P)
    (hindX : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (F i) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X) (dirichletWeightedLaw r F) P := by
  rw [dirichletWeightedLaw_def]
  exact hasLaw_dirichletWeightedAverage_eq_map_prod hV hindX hX hVX

/-- Complex additive Stieltjes transform factorization for `dirichletWeightedAverage V X` on
`‖z‖ < 1 / a` when `V` has law `dirichletMeasure r` (`1 ≤ k`, `0 < r i`) independently of mutually
independent coordinates `X i` supported in `[-a, a]`. -/
theorem additiveStieltjesTransform_dirichletWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} {V : Ω → EuclideanSpace ℝ (Fin k)}
    {X : Fin k → Ω → ℝ} (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P)
    (hindX : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (F i) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) {a : ℝ} (ha : 0 < a)
    (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : ‖z‖ < 1 / a) :
    additiveStieltjesTransform
        (P.map (dirichletWeightedAverage V X)) (∑ i, r i) z =
      ∏ i, additiveStieltjesTransform (F i) (r i) z := by
  have : ∀ i, IsProbabilityMeasure (F i) := fun i ↦ (hX i).isProbabilityMeasure_iff.mp ‹_›
  rw [(hasLaw_dirichletWeightedAverage_dirichletWeightedLaw hV hindX hX hVX).map_eq]
  exact additiveStieltjesTransform_dirichletWeightedLaw hk hr ha hF hz

/-- Real additive Stieltjes transform factorization for `dirichletWeightedAverage V X` on
`|z| < 1 / a` when `V` has law `dirichletMeasure r` (`1 ≤ k`, `0 < r i`) independently of mutually
independent coordinates `X i` supported in `[-a, a]`. -/
theorem realAdditiveStieltjesTransform_dirichletWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i) {F : Fin k → Measure ℝ} {V : Ω → EuclideanSpace ℝ (Fin k)}
    {X : Fin k → Ω → ℝ} (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P)
    (hindX : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (F i) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) {a : ℝ} (ha : 0 < a)
    (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℝ} (hz : |z| < 1 / a) :
    realAdditiveStieltjesTransform
        (P.map (dirichletWeightedAverage V X)) (∑ i, r i) z =
      ∏ i, realAdditiveStieltjesTransform (F i) (r i) z := by
  have : ∀ i, IsProbabilityMeasure (F i) := fun i ↦ (hX i).isProbabilityMeasure_iff.mp ‹_›
  rw [(hasLaw_dirichletWeightedAverage_dirichletWeightedLaw hV hindX hX hVX).map_eq]
  exact realAdditiveStieltjesTransform_dirichletWeightedLaw hk hr ha hF hz

/-- Complex additive Stieltjes transform factorization for the selected order-statistic randomly
weighted average `selectedRandomlyWeightedAverage U cuts X` on `‖z‖ < 1 / a`. -/
theorem additiveStieltjesTransform_selectedRandomlyWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin k → Measure ℝ} {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (F j) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {a : ℝ} (ha : 0 < a)
    (hF : ∀ j, F j (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : ‖z‖ < 1 / a) :
    additiveStieltjesTransform
        (P.map (selectedRandomlyWeightedAverage U cuts X)) (∑ j, (cutStep cuts j : ℝ)) z =
      ∏ j, additiveStieltjesTransform (F j) (cutStep cuts j : ℝ) z := by
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact additiveStieltjesTransform_dirichletWeightedAverage hk
    (fun j ↦ Nat.cast_pos.mpr (cutStep_pos hmono j))
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX) ha hF hz

/-- Real additive Stieltjes transform factorization for the selected order-statistic randomly
weighted average `selectedRandomlyWeightedAverage U cuts X` on `|z| < 1 / a`. -/
theorem realAdditiveStieltjesTransform_selectedRandomlyWeightedAverage {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin k → Measure ℝ} {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (F j) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {a : ℝ} (ha : 0 < a)
    (hF : ∀ j, F j (Set.Icc (-a) a)ᶜ = 0) {z : ℝ} (hz : |z| < 1 / a) :
    realAdditiveStieltjesTransform
        (P.map (selectedRandomlyWeightedAverage U cuts X)) (∑ j, (cutStep cuts j : ℝ)) z =
      ∏ j, realAdditiveStieltjesTransform (F j) (cutStep cuts j : ℝ) z := by
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact realAdditiveStieltjesTransform_dirichletWeightedAverage hk
    (fun j ↦ Nat.cast_pos.mpr (cutStep_pos hmono j))
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX) ha hF hz

/-- Complex additive Stieltjes transform factorization for the elementary randomly weighted average
`randomlyWeightedAverage U X` on `‖z‖ < 1 / a`. -/
theorem additiveStieltjesTransform_randomlyWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin n → Measure ℝ} {X : Fin n → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {a : ℝ} (ha : 0 < a)
    (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℂ} (hz : ‖z‖ < 1 / a) :
    additiveStieltjesTransform
        (P.map (randomlyWeightedAverage U X)) (n : ℝ) z =
      ∏ i : Fin n, additiveStieltjesTransform (F i) 1 z := by
  rw [randomlyWeightedAverage_eq_dirichletWeightedAverage,
    show (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) by simp]
  exact additiveStieltjesTransform_dirichletWeightedAverage hn (fun _ ↦ one_pos)
    (hasLaw_elementaryOrderWeight_dirichletMeasure hn hindU hlawU)
    hindX hX (indepFun_elementaryOrderWeight_of_indepFun hUX) ha hF hz

/-- Real additive Stieltjes transform factorization for the elementary randomly weighted average
`randomlyWeightedAverage U X` on `|z| < 1 / a`. -/
theorem realAdditiveStieltjesTransform_randomlyWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin n → Measure ℝ} {X : Fin n → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {a : ℝ} (ha : 0 < a)
    (hF : ∀ i, F i (Set.Icc (-a) a)ᶜ = 0) {z : ℝ} (hz : |z| < 1 / a) :
    realAdditiveStieltjesTransform
        (P.map (randomlyWeightedAverage U X)) (n : ℝ) z =
      ∏ i : Fin n, realAdditiveStieltjesTransform (F i) 1 z := by
  rw [randomlyWeightedAverage_eq_dirichletWeightedAverage,
    show (n : ℝ) = ∑ _ : Fin n, (1 : ℝ) by simp]
  exact realAdditiveStieltjesTransform_dirichletWeightedAverage hn (fun _ ↦ one_pos)
    (hasLaw_elementaryOrderWeight_dirichletMeasure hn hindU hlawU)
    hindX hX (indepFun_elementaryOrderWeight_of_indepFun hUX) ha hF hz

/-- Generalized Stieltjes transform factorization of order `n` for
`selectedRandomlyWeightedAverage U cuts X` at every non-real complex point `z` (`z.im ≠ 0`),
without any support restriction on the marginal laws `F j`. -/
theorem genStieltjesTransform_selectedRandomlyWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin k → Measure ℝ} {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (F j) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {z : ℂ} (hz : z.im ≠ 0) :
    genStieltjesTransform (n : ℝ)
        (P.map (selectedRandomlyWeightedAverage U cuts X)) z =
      ∏ j, genStieltjesTransform (cutStep cuts j : ℝ) (F j) z := by
  have : ∀ j, IsProbabilityMeasure (F j) := fun j ↦ (hX j).isProbabilityMeasure_iff.mp ‹_›
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX)
  have hsum : (n : ℝ) = ∑ j : Fin k, (cutStep cuts j : ℝ) := by
    rw [← Nat.cast_sum, sum_cutStep hmono h0, hlast]
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage, hlaw.map_eq, hsum]
  exact genStieltjesTransform_dirichletWeightedLaw_of_im_ne_zero hk
    (fun j ↦ cutStep_pos hmono j) hz

/-- Generalized Stieltjes transform factorization of order `n` into first-order Stieltjes
transforms for `randomlyWeightedAverage U X` at every non-real complex point `z` (`z.im ≠ 0`),
without any support restriction on the marginal laws `F i`. -/
theorem genStieltjesTransform_randomlyWeightedAverage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin n → Measure ℝ} {X : Fin n → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {z : ℂ} (hz : z.im ≠ 0) :
    genStieltjesTransform (n : ℝ) (P.map (randomlyWeightedAverage U X)) z =
      ∏ i : Fin n, genStieltjesTransform 1 (F i) z := by
  have : ∀ i, IsProbabilityMeasure (F i) := fun i ↦ (hX i).isProbabilityMeasure_iff.mp ‹_›
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw
    (hasLaw_elementaryOrderWeight_dirichletMeasure hn hindU hlawU)
    hindX hX (indepFun_elementaryOrderWeight_of_indepFun hUX)
  have hsum : (n : ℝ) = ∑ _ : Fin n, ((1 : ℕ) : ℝ) := by simp
  rw [show (fun _ : Fin n ↦ (1 : ℝ)) = (fun _ : Fin n ↦ ((1 : ℕ) : ℝ)) by simp] at hlaw
  rw [randomlyWeightedAverage_eq_dirichletWeightedAverage, hlaw.map_eq, hsum]
  simpa using genStieltjesTransform_dirichletWeightedLaw_of_im_ne_zero
    (r := fun _ : Fin n ↦ 1) hn (fun _ ↦ Nat.one_pos) hz

/-- Generalized Stieltjes transform factorization of order `n` for
`selectedRandomlyWeightedAverage U cuts X` on `z ∉ Complex.ofReal '' Set.Icc a b` when every
marginal law `F j` assigns zero mass outside `Set.Icc a b` (`a ≤ b`). -/
theorem genStieltjesTransform_selectedRandomlyWeightedAverage_of_Icc {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin k → Measure ℝ} {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (F j) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ j, F j (Set.Icc a b)ᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc a b) :
    genStieltjesTransform (n : ℝ)
        (P.map (selectedRandomlyWeightedAverage U cuts X)) z =
      ∏ j, genStieltjesTransform (cutStep cuts j : ℝ) (F j) z := by
  have : ∀ j, IsProbabilityMeasure (F j) := fun j ↦ (hX j).isProbabilityMeasure_iff.mp ‹_›
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX)
  have hsum : (n : ℝ) = ∑ j : Fin k, (cutStep cuts j : ℝ) := by
    rw [← Nat.cast_sum, sum_cutStep hmono h0, hlast]
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage, hlaw.map_eq, hsum]
  exact genStieltjesTransform_dirichletWeightedLaw_of_Icc hk
    (fun j ↦ cutStep_pos hmono j) hab hF hz

/-- Generalized Stieltjes transform factorization of order `n` into first-order Stieltjes
transforms for `randomlyWeightedAverage U X` on `z ∉ Complex.ofReal '' Set.Icc a b` when every
marginal law `F i` assigns zero mass outside `Set.Icc a b` (`a ≤ b`). -/
theorem genStieltjesTransform_randomlyWeightedAverage_of_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : Fin n → Measure ℝ} {X : Fin n → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ i, F i (Set.Icc a b)ᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc a b) :
    genStieltjesTransform (n : ℝ) (P.map (randomlyWeightedAverage U X)) z =
      ∏ i : Fin n, genStieltjesTransform 1 (F i) z := by
  have : ∀ i, IsProbabilityMeasure (F i) := fun i ↦ (hX i).isProbabilityMeasure_iff.mp ‹_›
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw
    (hasLaw_elementaryOrderWeight_dirichletMeasure hn hindU hlawU)
    hindX hX (indepFun_elementaryOrderWeight_of_indepFun hUX)
  have hsum : (n : ℝ) = ∑ _ : Fin n, ((1 : ℕ) : ℝ) := by simp
  rw [show (fun _ : Fin n ↦ (1 : ℝ)) = (fun _ : Fin n ↦ ((1 : ℕ) : ℝ)) by simp] at hlaw
  rw [randomlyWeightedAverage_eq_dirichletWeightedAverage, hlaw.map_eq, hsum]
  simpa using genStieltjesTransform_dirichletWeightedLaw_of_Icc
    (r := fun _ : Fin n ↦ 1) hn (fun _ ↦ Nat.one_pos) hab hF hz

/-- Explicit probability-space counterexample with `n = 2`, `U 0` distributed as `Uniform(0, 1)`,
and independent atomless coordinates `X 0, X 1` distributed as `Uniform(-2, -1)` and `Uniform(1, 2)`
independently of `U`: their supports are `[-2, -1]` and `[1, 2]`, so `0` lies outside the union of
the coordinate supports and each marginal kernel `(0 - x) ^ (-1)` is `F i`-integrable with strictly
negative product of transforms, whereas `0` lies in the support of the law of
`randomlyWeightedAverage U X` (and of `selectedRandomlyWeightedAverage U ![0, 1, 2] X`), where
`(0 - s) ^ (-2)` has infinite `L¹` seminorm (`= ⊤`), is not integrable, and breaks the second-order
generalized Stieltjes factorization at `z = 0`. -/
theorem exists_randomlyWeightedAverage_disconnected_support_stieltjes_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (U : Fin 1 → Ω → ℝ) (X : Fin 2 → Ω → ℝ),
      let F : Fin 2 → Measure ℝ :=
        ![TauCeti.Probability.uniformMeasure (-2) (-1),
          TauCeti.Probability.uniformMeasure 1 2]
      let cuts : Fin 3 → ℕ := ![0, 1, 2]
      IsProbabilityMeasure P ∧
      StrictMono cuts ∧ cuts 0 = 0 ∧ cuts (Fin.last 2) = 2 ∧
      iIndepFun U P ∧ (∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      iIndepFun X P ∧ (∀ i, HasLaw (X i) (F i) P) ∧
      (∀ i, NullSingletonClass (P.map (X i))) ∧
      IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P ∧
      (F 0).support = Set.Icc (-2) (-1) ∧ (F 1).support = Set.Icc 1 2 ∧
      (0 : ℂ) ∉ ⋃ i : Fin 2, (Complex.ofReal '' (F i).support) ∧
      (∀ i : Fin 2, Integrable (fun x : ℝ ↦ ((0 : ℂ) - (x : ℂ)) ^ (-((1 : ℝ) : ℂ))) (F i)) ∧
      (∏ i : Fin 2, genStieltjesTransform 1 (F i) 0).re < 0 ∧
      (0 : ℝ) ∈ (P.map (randomlyWeightedAverage U X)).support ∧
      (∫⁻ s : ℝ, ‖((0 : ℂ) - (s : ℂ)) ^ (-((2 : ℝ) : ℂ))‖ₑ
        ∂(P.map (randomlyWeightedAverage U X))) = ⊤ ∧
      ¬ Integrable (fun s : ℝ ↦ ((0 : ℂ) - (s : ℂ)) ^ (-((2 : ℝ) : ℂ)))
          (P.map (randomlyWeightedAverage U X)) ∧
      genStieltjesTransform 2 (P.map (randomlyWeightedAverage U X)) 0 ≠
        ∏ i : Fin 2, genStieltjesTransform 1 (F i) 0 ∧
      (0 : ℝ) ∈ (P.map (selectedRandomlyWeightedAverage (n := 2) U cuts X)).support ∧
      (∫⁻ s : ℝ, ‖((0 : ℂ) - (s : ℂ)) ^ (-((2 : ℝ) : ℂ))‖ₑ
        ∂(P.map (selectedRandomlyWeightedAverage (n := 2) U cuts X))) = ⊤ ∧
      ¬ Integrable (fun s : ℝ ↦ ((0 : ℂ) - (s : ℂ)) ^ (-((2 : ℝ) : ℂ)))
          (P.map (selectedRandomlyWeightedAverage (n := 2) U cuts X)) ∧
      genStieltjesTransform 2
          (P.map (selectedRandomlyWeightedAverage (n := 2) U cuts X)) 0 ≠
        ∏ j : Fin 2, genStieltjesTransform (cutStep cuts j : ℝ) (F j) 0 := by
  let F : Fin 2 → Measure ℝ :=
    ![TauCeti.Probability.uniformMeasure (-2) (-1), TauCeti.Probability.uniformMeasure 1 2]
  let cuts : Fin 3 → ℕ := ![0, 1, 2]
  have hF0_eq : F 0 = fourParamBetaMeasure 1 1 (-2) (-1) :=
    (fourParamBetaMeasure_one_one (by norm_num)).symm
  have hF1_eq : F 1 = fourParamBetaMeasure 1 1 1 2 :=
    (fourParamBetaMeasure_one_one (by norm_num)).symm
  have : ∀ i : Fin 2, IsProbabilityMeasure (F i) := fun i ↦ by
    fin_cases i <;> exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let νU : Fin 1 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  let P : Measure ((Fin 1 → ℝ) × (Fin 2 → ℝ)) := (Measure.pi νU).prod (Measure.pi F)
  let U : Fin 1 → (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω.1 i
  let X : Fin 2 → (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω.2 j
  have hmpU : MeasurePreserving Prod.fst P (Measure.pi νU) := measurePreserving_fst
  have hmpX : MeasurePreserving Prod.snd P (Measure.pi F) := measurePreserving_snd
  have hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun i ↦ ((measurePreserving_eval νU i).comp hmpU).hasLaw
  have hlawX : ∀ j, HasLaw (X j) (F j) P :=
    fun j ↦ ((measurePreserving_eval F j).comp hmpX).hasLaw
  have hindU : iIndepFun U P := (iIndepFun_iff_hasLaw_pi_pi hlawU).mpr hmpU.hasLaw
  have hindX : iIndepFun X P := (iIndepFun_iff_hasLaw_pi_pi hlawX).mpr hmpX.hasLaw
  have hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P :=
    indepFun_prod measurable_id measurable_id
  have hsupp0 : (F 0).support = Set.Icc (-2) (-1) :=
    hF0_eq ▸ support_fourParamBetaMeasure one_pos one_pos (by norm_num)
  have hsupp1 : (F 1).support = Set.Icc 1 2 :=
    hF1_eq ▸ support_fourParamBetaMeasure one_pos one_pos (by norm_num)
  have hnotMem : (0 : ℂ) ∉ ⋃ i : Fin 2, (Complex.ofReal '' (F i).support) := by
    rw [Set.mem_iUnion]; rintro ⟨i, x, hx, hx0⟩
    rcases Complex.ofReal_eq_zero.mp hx0 with rfl
    fin_cases i
    · change 0 ∈ (F 0).support at hx; rw [hsupp0] at hx; norm_num at hx
    · change 0 ∈ (F 1).support at hx; rw [hsupp1] at hx; norm_num at hx
  have hker1 : (fun x : ℝ ↦ ((0 : ℂ) - (x : ℂ)) ^ (-((1 : ℝ) : ℂ))) =
      fun x : ℝ ↦ ((-x⁻¹ : ℝ) : ℂ) := funext fun x ↦ by
    rw [zero_sub, Complex.ofReal_one, Complex.cpow_neg_one, inv_neg,
      Complex.ofReal_neg, Complex.ofReal_inv]
  have hint_inv : ∀ i : Fin 2, Integrable (fun x : ℝ ↦ -x⁻¹) (F i) := fun i ↦ by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    fin_cases i <;> filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx <;>
      rw [Real.norm_eq_abs, abs_neg, abs_inv]
    · rw [abs_of_neg (by linarith [hx.2])]; exact inv_le_one_of_one_le₀ (by linarith [hx.2])
    · rw [abs_of_pos (by linarith [hx.1])]; exact inv_le_one_of_one_le₀ (by linarith [hx.1])
  have hintF : ∀ i : Fin 2,
      Integrable (fun x : ℝ ↦ ((0 : ℂ) - (x : ℂ)) ^ (-((1 : ℝ) : ℂ))) (F i) :=
    fun i ↦ hker1 ▸ (hint_inv i).ofReal
  have hrhs_re : (∏ i : Fin 2, genStieltjesTransform 1 (F i) 0).re < 0 := by
    have hg1 : ∀ ν : Measure ℝ,
        genStieltjesTransform 1 ν 0 = ((∫ x : ℝ, -x⁻¹ ∂ν : ℝ) : ℂ) := fun ν ↦ by
      rw [genStieltjesTransform_def, hker1, integral_complex_ofReal]
    have h0_pos : 0 < ∫ x : ℝ, -x⁻¹ ∂(F 0) := by
      refine lt_of_lt_of_le (show (0 : ℝ) < ∫ _, (1 / 2 : ℝ) ∂(F 0) by simp)
        (integral_mono_ae (integrable_const _) (hint_inv 0) ?_)
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      rw [← inv_neg, one_div]; exact inv_anti₀ (by linarith [hx.2]) (by linarith [hx.1])
    have h1_neg : (∫ x : ℝ, -x⁻¹ ∂(F 1)) < 0 := by
      refine lt_of_le_of_lt (integral_mono_ae (hint_inv 1) (integrable_const _) ?_)
        (show (∫ _, (-1 / 2 : ℝ) ∂(F 1)) < 0 by rw [integral_const, probReal_univ]; norm_num)
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      linarith [inv_anti₀ (by linarith [hx.1] : (0 : ℝ) < x) hx.2]
    rw [Fin.prod_univ_two, hg1 (F 0), hg1 (F 1), ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg h0_pos h1_neg
  let g : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ω ↦ ω.1 0 * ω.2 0 + (1 - ω.1 0) * ω.2 1
  have hg : Measurable g := by fun_prop
  have hrwa : randomlyWeightedAverage U X = g := funext fun ω ↦ by
    have hw0 : elementaryOrderWeight (n := 2) ω.1 0 = ω.1 0 := by
      rw [elementaryOrderWeight_def, Fin.val_zero, zero_add,
        extendedOrderStatistic_of_pos_lt zero_lt_one one_lt_two, extendedOrderStatistic_zero,
        sub_zero, TauCeti.orderStatistic_def, Fin.eq_zero (Tuple.sort ω.1 _)]
    have hw1 : elementaryOrderWeight (n := 2) ω.1 1 = 1 - ω.1 0 := by
      linarith [sum_elementaryOrderWeight (n := 2) one_le_two ω.1,
        Fin.sum_univ_two (elementaryOrderWeight (n := 2) ω.1), hw0]
    rw [randomlyWeightedAverage_def, Fin.sum_univ_two, hw0, hw1]
  let μ : Measure ℝ := P.map (randomlyWeightedAverage U X)
  have hmeas_Ioo : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 3 → ENNReal.ofReal δ ≤ μ (Set.Ioo 0 (4 * δ)) := by
    intro δ hδ hδ3
    rw [show μ = P.map g from congrArg P.map hrwa, Measure.map_apply hg measurableSet_Ioo,
      Measure.prod_apply_symm (hg measurableSet_Ioo)]
    calc ENNReal.ofReal δ
        = ∫⁻ _ : Fin 2 → ℝ, ENNReal.ofReal δ ∂Measure.pi F := by simp
      _ ≤ ∫⁻ x, Measure.pi νU ((fun u ↦ (u, x)) ⁻¹' (g ⁻¹' Set.Ioo 0 (4 * δ))) ∂Measure.pi F := by
        refine lintegral_mono_ae ?_
        filter_upwards [(measurePreserving_eval F 0).quasiMeasurePreserving.ae
            (hF0_eq ▸ ae_mem_Ioo_fourParamBetaMeasure (by norm_num)),
          (measurePreserving_eval F 1).quasiMeasurePreserving.ae
            (hF1_eq ▸ ae_mem_Ioo_fourParamBetaMeasure (by norm_num))] with x hx0 hx1
        set uStar : ℝ := x 1 / (x 1 - x 0)
        have hu_gt : 1 / 3 < uStar := by
          rw [lt_div_iff₀ (by linarith [hx0.2, hx1.1])]; linarith [hx0.1, hx1.1]
        have hu_lt : uStar < 1 :=
          (div_lt_one (by linarith [hx0.2, hx1.1])).mpr (by linarith [hx0.2])
        have hmeasU : Measure.pi νU ((fun u : Fin 1 → ℝ ↦ u 0) ⁻¹' Set.Ioo (uStar - δ) uStar) =
            ENNReal.ofReal δ := by
          rw [(measurePreserving_eval νU 0).measure_preimage measurableSet_Ioo.nullMeasurableSet,
            show νU 0 = TauCeti.Probability.uniformMeasure 0 1 from rfl,
            TauCeti.Probability.uniformMeasure_apply,
            Set.inter_eq_self_of_subset_left fun t ht ↦
              Set.mem_Ioc.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            Real.volume_Ioo]
          simp [sub_sub_cancel]
        rw [← hmeasU]
        refine measure_mono fun u hu ↦ ?_
        have hval : g (u, x) = (x 1 - x 0) * (uStar - u 0) := by
          dsimp only [g, uStar]; field_simp [show x 1 - x 0 ≠ 0 by linarith [hx0.2, hx1.1]]; ring
        rw [mem_preimage, mem_preimage, hval]
        exact ⟨mul_pos (by linarith [hx0.2, hx1.1]) (by linarith [hu.2]),
          by nlinarith [hx0.1, hx1.2, hu.1, hu.2]⟩
  have hsupp_rwa : (0 : ℝ) ∈ μ.support :=
    Metric.nhds_basis_ball.mem_measureSupport.mpr fun r hr ↦ by
      have hδ : 0 < min (1 / 3) (r / 4) := by positivity
      refine (ENNReal.ofReal_pos.mpr hδ).trans_le ((hmeas_Ioo hδ (min_le_left _ _)).trans ?_)
      refine measure_mono fun s hs ↦ Metric.mem_ball.mpr ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2, min_le_right (1 / 3) (r / 4)]
  let f : ℝ → ℂ := fun s ↦ ((0 : ℂ) - (s : ℂ)) ^ (-((2 : ℝ) : ℂ))
  have hlint_rwa : (∫⁻ s : ℝ, ‖f s‖ₑ ∂μ) = ⊤ := by
    by_contra hlt
    set M : ℝ := (∫⁻ s : ℝ, ‖f s‖ₑ ∂μ).toReal
    set δ : ℝ := min (1 / 3) ((16 * (M + 1))⁻¹)
    have hδ : 0 < δ := by positivity
    have hle : ENNReal.ofReal ((16 * δ)⁻¹) ≤ ENNReal.ofReal M := by
      rw [ENNReal.ofReal_toReal hlt, show (16 * δ)⁻¹ = (16 * δ ^ 2)⁻¹ * δ by field_simp,
        ENNReal.ofReal_mul (by positivity)]
      refine (by gcongr; exact hmeas_Ioo hδ (min_le_left _ _) : _ ≤ _ * μ _).trans
        ((setLIntegral_const (Set.Ioo 0 (4 * δ)) _).symm.trans_le
          ((setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
            (setLIntegral_le_lintegral _ _)))
      have hs2 : f s = (((s ^ 2)⁻¹ : ℝ) : ℂ) := by
        dsimp only [f]; rw [zero_sub, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
          Complex.cpow_neg, Complex.cpow_natCast, neg_sq]; push_cast; rfl
      rw [hs2, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (sq_pos_of_pos hs.1) (by nlinarith [hs.1, hs.2]))
    have h1 : (16 * δ)⁻¹ ≤ M := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    nlinarith [min_le_right (1 / 3) ((16 * (M + 1))⁻¹), (ENNReal.toReal_nonneg : 0 ≤ M),
      mul_inv_cancel₀ (show 16 * δ ≠ 0 by positivity),
      mul_inv_cancel₀ (show 16 * (M + 1) ≠ 0 by positivity)]
  have hnotInt_rwa : ¬ Integrable f μ := fun h ↦ h.2.ne hlint_rwa
  have hne : genStieltjesTransform 2 μ 0 ≠
      ∏ i : Fin 2, genStieltjesTransform 1 (F i) 0 := by
    rw [genStieltjesTransform_def, integral_undef hnotInt_rwa]
    exact fun h ↦ hrhs_re.ne (by rw [← h, Complex.zero_re])
  have hsel_eq : selectedRandomlyWeightedAverage (n := 2) U cuts X =
      randomlyWeightedAverage U X := by
    have hcuts_eq : cuts = fun m : Fin 3 ↦ m.val := by ext m; fin_cases m <;> rfl
    rw [hcuts_eq, ← randomlyWeightedAverage_eq_selectedRandomlyWeightedAverage]
  refine ⟨(Fin 1 → ℝ) × (Fin 2 → ℝ), inferInstance, P, U, X, inferInstance,
    by decide, rfl, rfl, hindU, hlawU, hindX, hlawX, ?_, hUX, hsupp0, hsupp1, hnotMem,
    hintF, hrhs_re, hsupp_rwa, hlint_rwa, hnotInt_rwa, hne,
    hsel_eq ▸ hsupp_rwa, hsel_eq ▸ hlint_rwa, hsel_eq ▸ hnotInt_rwa, ?_⟩
  · intro i; rw [(hlawX i).map_eq]; fin_cases i
    · exact hF0_eq ▸ nullSingletonClass_fourParamBetaMeasure one_pos one_pos (by norm_num)
    · exact hF1_eq ▸ nullSingletonClass_fourParamBetaMeasure one_pos one_pos (by norm_num)
  · change genStieltjesTransform 2
        (P.map (selectedRandomlyWeightedAverage (n := 2) U cuts X)) 0 ≠
      ∏ j : Fin 2, genStieltjesTransform (cutStep cuts j : ℝ) (F j) 0
    have hstep : ∀ j : Fin 2, (cutStep cuts j : ℝ) = 1 := fun j ↦ by
      fin_cases j <;> simp [cuts, cutStep_def]
    simp_rw [hstep, hsel_eq]; exact hne

end TransformFactorizations

/-! ### Closed-form real additive Stieltjes transforms of four-parameter Beta laws -/

section BetaASTWrappers

/-- Gauss hypergeometric representation of the real additive Stieltjes transform of order `r` of
`fourParamBetaMeasure s (r - s) a b` when `0 < s`, `s < r`, `0 < 1 - z * a`, and
`|z * (b - a) / (1 - z * a)| < 1`. -/
theorem realAdditiveStieltjesTransform_fourParamBetaMeasure_eq_ordinaryHypergeometric
    {s r a b z : ℝ} (hs : 0 < s) (hsr : s < r) (hza : 0 < 1 - z * a)
    (hw : |z * (b - a) / (1 - z * a)| < 1) :
    realAdditiveStieltjesTransform (fourParamBetaMeasure s (r - s) a b) r z =
      (1 - z * a) ^ (-r) * ordinaryHypergeometric r s r (z * (b - a) / (1 - z * a)) := by
  rw [realAdditiveStieltjesTransform_def]
  exact integral_rpow_neg_sub_fourParamBetaMeasure_eq_ordinaryHypergeometric hs hsr hza hw

/-- Closed-form real additive Stieltjes transform of order `r` of
`fourParamBetaMeasure s (r - s) a b` when `0 < s < r`, `0 < 1 - a * z`, and `0 < 1 - b * z`. -/
theorem realAdditiveStieltjesTransform_fourParamBetaMeasure_sum {s r : ℝ} (hs : 0 < s)
    (hsr : s < r) (a b : ℝ) {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    realAdditiveStieltjesTransform (fourParamBetaMeasure s (r - s) a b) r z =
      (1 - z * a) ^ (-(r - s)) * (1 - z * b) ^ (-s) := by
  rw [realAdditiveStieltjesTransform_def]
  exact integral_rpow_neg_sub_fourParamBetaMeasure_sum hs hsr a b haz hbz

/-- Closed-form real additive Stieltjes transform of order `r` of
`fourParamBetaMeasure (r + 1 / 2) (r + 1 / 2) a b` when `0 < r`, `0 < 1 - a * z`, and
`0 < 1 - b * z`. -/
theorem realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half {r : ℝ} (hr : 0 < r)
    (a b : ℝ) {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    realAdditiveStieltjesTransform
        (fourParamBetaMeasure (r + 1 / 2) (r + 1 / 2) a b) r z =
      (4 / (2 - (a + b) * z + 2 * √(1 - (a + b) * z + a * b * z ^ 2))) ^ r := by
  rw [realAdditiveStieltjesTransform_def]
  exact integral_rpow_neg_sub_fourParamBetaMeasure_add_half hr a b haz hbz

/-- Closed-form real additive Stieltjes transform of order `m` of
`fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b` when `1 / 2 < m`, `0 < 1 - a * z`, and
`0 < 1 - b * z`. -/
theorem realAdditiveStieltjesTransform_fourParamBetaMeasure_sub_half {m : ℝ} (hm : 1 / 2 < m)
    (a b : ℝ) {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    realAdditiveStieltjesTransform
        (fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b) m z =
      (1 / √(1 - z * (a + b) + a * b * z ^ 2)) *
        (4 / (2 - z * (a + b) + 2 * √(1 - z * (a + b) + a * b * z ^ 2))) ^ (m - 1) := by
  rw [realAdditiveStieltjesTransform_def]
  exact integral_rpow_neg_sub_fourParamBetaMeasure_sub_half hm a b haz hbz

/-- Closed-form real additive Stieltjes transform of order `m` of
`fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b` when `1 / 2 < m`, `0 < 1 - a * z`, and
`0 < 1 - b * z`. -/
theorem realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half_sub_half {m : ℝ}
    (hm : 1 / 2 < m) (a b : ℝ) {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    realAdditiveStieltjesTransform
        (fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b) m z =
      (2 / (1 - b * z + √(1 - z * (a + b) + a * b * z ^ 2))) *
        (4 / (2 - z * (a + b) + 2 * √(1 - z * (a + b) + a * b * z ^ 2))) ^ (m - 1) := by
  rw [realAdditiveStieltjesTransform_def]
  exact integral_rpow_neg_sub_fourParamBetaMeasure_add_half_sub_half hm a b haz hbz

end BetaASTWrappers

/-! ### Families of randomly weighted averages on four-parameter Beta and power semicircle laws -/

section BetaFamilies

private lemma fourParamBetaMeasure_compl_Icc_max_eq_zero (p q a b : ℝ) :
    fourParamBetaMeasure p q a b (Set.Icc (-(max |a| |b| + 1)) (max |a| |b| + 1))ᶜ = 0 := by
  set M : ℝ := max |a| |b| + 1
  have ha1 : -M ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
  have ha2 : a ≤ M := by linarith [le_abs_self a, le_max_left |a| |b|]
  have hb1 : -M ≤ b := by linarith [neg_abs_le b, le_max_right |a| |b|]
  have hb2 : b ≤ M := by linarith [le_abs_self b, le_max_right |a| |b|]
  rw [fourParamBetaMeasure_def]
  refine ae_iff.mp ((ae_map_iff (by fun_prop) isClosed_Icc.measurableSet).mpr ?_)
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure p q] with t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [show a + (b - a) * t = (1 - t) * a + t * b by ring]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma one_sub_mul_pos_of_abs_lt_inv_max {a b z : ℝ}
    (hz : |z| < 1 / (max |a| |b| + 1)) :
    0 < 1 - a * z ∧ 0 < 1 - b * z := by
  set M : ℝ := max |a| |b| + 1
  have hM : 0 < M := by positivity
  have hzM : M * |z| < 1 := by linarith [(lt_div_iff₀ hM).mp hz]
  have haM : |a| ≤ M := (le_max_left |a| |b|).trans (by linarith)
  have hbM : |b| ≤ M := (le_max_right |a| |b|).trans (by linarith)
  have haz : a * z ≤ M * |z| := (le_abs_self (a * z)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right haM (abs_nonneg z))
  have hbz : b * z ≤ M * |z| := (le_abs_self (b * z)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbM (abs_nonneg z))
  exact ⟨by linarith, by linarith⟩

private lemma four_div_discriminant_pos {a b z : ℝ} (haz : 0 < 1 - a * z)
    (hbz : 0 < 1 - b * z) :
    0 < 4 / (2 - (a + b) * z + 2 * √(1 - (a + b) * z + a * b * z ^ 2)) := by
  have hα : 0 < √(1 - a * z) := Real.sqrt_pos.mpr haz
  have hβ : 0 < √(1 - b * z) := Real.sqrt_pos.mpr hbz
  rw [two_sub_add_two_sqrt_eq_sq haz.le hbz.le]
  positivity

private lemma dirichletWeightedLaw_eq_fourParamBetaMeasure_of_ast {k : ℕ} (hk : 1 ≤ k)
    {r p q : Fin k → ℝ} (hr : ∀ i, 0 < r i) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {pOut qOut : ℝ} (hpOut : 0 < pOut) (hqOut : 0 < qOut) (a b : ℝ)
    (hast : ∀ z : ℝ, 0 < 1 - a * z → 0 < 1 - b * z →
      (∏ i : Fin k,
        realAdditiveStieltjesTransform
          (fourParamBetaMeasure (p i) (q i) a b) (r i) z) =
        realAdditiveStieltjesTransform
          (fourParamBetaMeasure pOut qOut a b) (∑ i : Fin k, r i) z) :
    dirichletWeightedLaw r (fun i ↦ fourParamBetaMeasure (p i) (q i) a b) =
      fourParamBetaMeasure pOut qOut a b := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let F : Fin k → Measure ℝ := fun i ↦ fourParamBetaMeasure (p i) (q i) a b
  have : ∀ i, IsProbabilityMeasure (F i) :=
    fun i ↦ isProbabilityMeasure_fourParamBetaMeasure (hp i) (hq i) a b
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  set M : ℝ := max |a| |b| + 1
  have hM : 0 < M := by positivity
  have : IsProbabilityMeasure (dirichletWeightedLaw r F) :=
    isProbabilityMeasure_dirichletWeightedLaw hk hr
  have : IsProbabilityMeasure (fourParamBetaMeasure pOut qOut a b) :=
    isProbabilityMeasure_fourParamBetaMeasure hpOut hqOut a b
  have hF_supp : ∀ i, F i (Set.Icc (-M) M)ᶜ = 0 :=
    fun _ ↦ fourParamBetaMeasure_compl_Icc_max_eq_zero _ _ a b
  refine eq_of_realAdditiveStieltjesTransform_eq_of_Icc hM hR
    (dirichletWeightedLaw_compl_Icc_eq_zero hk hr (by linarith) hF_supp)
    (fourParamBetaMeasure_compl_Icc_max_eq_zero _ _ a b) fun z hz ↦ ?_
  obtain ⟨haz, hbz⟩ := one_sub_mul_pos_of_abs_lt_inv_max hz
  rw [realAdditiveStieltjesTransform_dirichletWeightedLaw hk hr hM hF_supp hz]
  exact hast z haz hbz

/-- If `V` has law `dirichletMeasure r` (`1 ≤ k`, `0 < r i`) independently of mutually independent
coordinates `X i` with laws `fourParamBetaMeasure (r i + 1 / 2) (r i + 1 / 2) a b`, then
`dirichletWeightedAverage V X` has law
`fourParamBetaMeasure ((∑ i, r i) + 1 / 2) ((∑ i, r i) + 1 / 2) a b`. -/
theorem hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_add_half {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) (a b : ℝ)
    {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P) (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (fourParamBetaMeasure (r i + 1 / 2) (r i + 1 / 2) a b) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X)
      (fourParamBetaMeasure ((∑ i, r i) + 1 / 2) ((∑ i, r i) + 1 / 2) a b) P := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw hV hindX hX hVX
  have heq := dirichletWeightedLaw_eq_fourParamBetaMeasure_of_ast hk hr
    (p := fun i ↦ r i + 1 / 2) (q := fun i ↦ r i + 1 / 2)
    (fun i ↦ by linarith [hr i]) (fun i ↦ by linarith [hr i])
    (pOut := (∑ i, r i) + 1 / 2) (qOut := (∑ i, r i) + 1 / 2) (by linarith) (by linarith) a b
    fun z haz hbz ↦ by
      rw [realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half hR a b haz hbz]
      simp_rw [realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half (hr _) a b haz hbz]
      exact (Real.rpow_sum_of_pos (four_div_discriminant_pos haz hbz) r Finset.univ).symm
  rwa [heq] at hlaw

/-- If `X j` are mutually independent with laws
`fourParamBetaMeasure ((cutStep cuts j : ℝ) + 1 / 2) ((cutStep cuts j : ℝ) + 1 / 2) a b`
independently of an i.i.d. `Uniform(0, 1)` sample `U`, then
`selectedRandomlyWeightedAverage U cuts X` has law `fourParamBetaMeasure` with both shape
parameters equal to `(∑ j, (cutStep cuts j : ℝ)) + 1 / 2`. -/
theorem hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) (a b : ℝ) {U : Fin (n - 1) → Ω → ℝ}
    (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j)
      (fourParamBetaMeasure ((cutStep cuts j : ℝ) + 1 / 2) ((cutStep cuts j : ℝ) + 1 / 2) a b) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (selectedRandomlyWeightedAverage U cuts X)
      (fourParamBetaMeasure ((∑ j, (cutStep cuts j : ℝ)) + 1 / 2)
        ((∑ j, (cutStep cuts j : ℝ)) + 1 / 2) a b) P := by
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_add_half hk
    (fun j ↦ Nat.cast_pos.mpr (cutStep_pos hmono j)) a b
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX)

/-- Companion form of `hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half`
rewriting `∑ j, (cutStep cuts j : ℝ)` to `(n : ℝ)`. -/
theorem hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half_eq_nat {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) (a b : ℝ) {U : Fin (n - 1) → Ω → ℝ}
    (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j)
      (fourParamBetaMeasure ((cutStep cuts j : ℝ) + 1 / 2) ((cutStep cuts j : ℝ) + 1 / 2) a b) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (selectedRandomlyWeightedAverage U cuts X)
      (fourParamBetaMeasure ((n : ℝ) + 1 / 2) ((n : ℝ) + 1 / 2) a b) P := by
  have hsum : (∑ j : Fin k, (cutStep cuts j : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_sum, sum_cutStep hmono h0, hlast]
  simpa [hsum] using hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half hk hmono
    h0 hlast a b hindU hlawU hindX hX hUX

/-- If `V` has law `dirichletMeasure r` (`1 ≤ k`, `0 < s i < r i`) independently of mutually
independent coordinates `X i` with laws `fourParamBetaMeasure (s i) (r i - s i) a b`, then
`dirichletWeightedAverage V X` has law
`fourParamBetaMeasure (∑ i, s i) ((∑ i, r i) - ∑ i, s i) a b`. -/
theorem hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_sum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {r s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (hsr : ∀ i, s i < r i) (a b : ℝ)
    {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P) (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (fourParamBetaMeasure (s i) (r i - s i) a b) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X)
      (fourParamBetaMeasure (∑ i, s i) ((∑ i, r i) - ∑ i, s i) a b) P := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hS : 0 < ∑ i, s i := Finset.sum_pos (fun i _ ↦ hs i) Finset.univ_nonempty
  have hSR : ∑ i, s i < ∑ i, r i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hsr i
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw hV hindX hX hVX
  have heq := dirichletWeightedLaw_eq_fourParamBetaMeasure_of_ast hk
    (fun i ↦ (hs i).trans (hsr i)) hs (fun i ↦ sub_pos.mpr (hsr i)) hS (sub_pos.mpr hSR) a b
    fun z haz hbz ↦ by
      have hza : 0 < 1 - z * a := by linarith
      have hzb : 0 < 1 - z * b := by linarith
      rw [realAdditiveStieltjesTransform_fourParamBetaMeasure_sum hS hSR a b haz hbz]
      simp_rw [realAdditiveStieltjesTransform_fourParamBetaMeasure_sum (hs _) (hsr _) a b haz hbz]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hza, ← Real.rpow_sum_of_pos hzb]
      congr 2 <;> simp [Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  rwa [heq] at hlaw

/-- If `X j` are mutually independent with laws
`fourParamBetaMeasure (s j) ((cutStep cuts j : ℝ) - s j) a b` (`0 < s j < cutStep cuts j`)
independently of an i.i.d. `Uniform(0, 1)` sample `U`, then
`selectedRandomlyWeightedAverage U cuts X` has law
`fourParamBetaMeasure (∑ j, s j) ((∑ j, (cutStep cuts j : ℝ)) - ∑ j, s j) a b`. -/
theorem hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_sum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) {s : Fin k → ℝ} (hs : ∀ j, 0 < s j)
    (hsr : ∀ j, s j < (cutStep cuts j : ℝ)) (a b : ℝ) {U : Fin (n - 1) → Ω → ℝ}
    (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (fourParamBetaMeasure (s j) ((cutStep cuts j : ℝ) - s j) a b) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (selectedRandomlyWeightedAverage U cuts X)
      (fourParamBetaMeasure (∑ j, s j) ((∑ j, (cutStep cuts j : ℝ)) - ∑ j, s j) a b) P := by
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_sum hk hs hsr a b
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX)

/-- Symmetric half-parameter specialization: if `V` has law `dirichletMeasure r` (`1 ≤ k`,
`0 < r i`) independently of mutually independent coordinates `X i` with laws
`fourParamBetaMeasure (r i / 2) (r i / 2) a b`, then `dirichletWeightedAverage V X` has law
`fourParamBetaMeasure (∑ i, r i / 2) (∑ i, r i / 2) a b`. -/
theorem hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) (a b : ℝ)
    {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure r) P) (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (fourParamBetaMeasure (r i / 2) (r i / 2) a b) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X)
      (fourParamBetaMeasure (∑ i, r i / 2) (∑ i, r i / 2) a b) P := by
  have hX' : ∀ i, HasLaw (X i) (fourParamBetaMeasure (r i / 2) (r i - r i / 2) a b) P := by
    intro i; simpa [sub_half] using hX i
  have h := hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_sum hk
    (fun i ↦ half_pos (hr i)) (fun i ↦ half_lt_self (hr i)) a b hV hindX hX' hVX
  have hsum : (∑ i, r i) - ∑ i, r i / 2 = ∑ i, r i / 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_half (r i)
  rwa [hsum] at h

/-- Selected order-statistic randomly weighted average specialization for independent coordinates
`X j` with laws `fourParamBetaMeasure ((cutStep cuts j : ℝ) / 2) ((cutStep cuts j : ℝ) / 2) a b`.
-/
theorem hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_half {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k)
    {cuts : Fin (k + 1) → ℕ} (hmono : StrictMono cuts) (h0 : cuts 0 = 0)
    (hlast : cuts (Fin.last k) = n) (a b : ℝ) {U : Fin (n - 1) → Ω → ℝ}
    (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j)
      (fourParamBetaMeasure ((cutStep cuts j : ℝ) / 2) ((cutStep cuts j : ℝ) / 2) a b) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (selectedRandomlyWeightedAverage U cuts X)
      (fourParamBetaMeasure (∑ j, (cutStep cuts j : ℝ) / 2)
        (∑ j, (cutStep cuts j : ℝ) / 2) a b) P := by
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half hk
    (fun j ↦ Nat.cast_pos.mpr (cutStep_pos hmono j)) a b
    (hasLaw_selectedOrderWeight_dirichletMeasure hk hmono h0 hlast hindU hlawU)
    hindX hX (indepFun_selectedOrderWeight_of_indepFun hUX)

/-- For `1 ≤ n`, the elementary randomly weighted average `randomlyWeightedAverage U X` of `n`
independent `powerSemicircleMeasure (-1) σ` (arcsine) variables weighted by uniform spacings has
law `powerSemicircleMeasure (((n : ℝ) - 3) / 2) σ`. -/
theorem hasLaw_randomlyWeightedAverage_arcsine_eq_powerSemicircleMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (σ : ℝ) {U : Fin (n - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin n → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (powerSemicircleMeasure (-1) σ) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (randomlyWeightedAverage U X) (powerSemicircleMeasure (((n : ℝ) - 3) / 2) σ) P := by
  have hX' : ∀ i, HasLaw (X i) (fourParamBetaMeasure ((1 : ℝ) / 2) ((1 : ℝ) / 2) (-σ) σ) P := by
    intro i; simpa [powerSemicircleMeasure_neg_one] using hX i
  rw [randomlyWeightedAverage_eq_dirichletWeightedAverage, powerSemicircleMeasure_def,
    show ((n : ℝ) - 3) / 2 + 3 / 2 = ∑ _ : Fin n, (1 : ℝ) / 2 by simp; ring]
  exact hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half hn (fun _ ↦ one_pos) (-σ) σ
    (hasLaw_elementaryOrderWeight_dirichletMeasure hn hindU hlawU)
    hindX hX' (indepFun_elementaryOrderWeight_of_indepFun hUX)

/-- For every integer `2 ≤ n` and range parameter `0 < σ`, `powerSemicircleMeasure ((n - 3) / 2) σ`
arises as the law of an elementary randomly weighted average `randomlyWeightedAverage U X` of `n`
independent atomless random variables weighted by uniform order-statistic spacings on a probability
space. -/
theorem exists_randomlyWeightedAverage_hasLaw_powerSemicircleMeasure
    {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (U : Fin (n - 1) → Ω → ℝ) (X : Fin n → Ω → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun U P ∧
      (∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      iIndepFun X P ∧
      (∀ i, NullSingletonClass (P.map (X i))) ∧
      IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P ∧
      HasLaw (randomlyWeightedAverage U X)
        (powerSemicircleMeasure (((n : ℝ) - 3) / 2) σ) P := by
  let νU : Fin (n - 1) → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  let νX : Fin n → Measure ℝ := fun _ ↦ powerSemicircleMeasure (-1) σ
  have : IsProbabilityMeasure (powerSemicircleMeasure (-1) σ) :=
    isProbabilityMeasure_powerSemicircleMeasure (by norm_num) σ
  have : ∀ j : Fin n, IsProbabilityMeasure (νX j) := fun _ ↦ inferInstance
  let P : Measure ((Fin (n - 1) → ℝ) × (Fin n → ℝ)) := (Measure.pi νU).prod (Measure.pi νX)
  let U : Fin (n - 1) → (Fin (n - 1) → ℝ) × (Fin n → ℝ) → ℝ := fun i ω ↦ ω.1 i
  let X : Fin n → (Fin (n - 1) → ℝ) × (Fin n → ℝ) → ℝ := fun j ω ↦ ω.2 j
  have hmpU : MeasurePreserving Prod.fst P (Measure.pi νU) := measurePreserving_fst
  have hmpX : MeasurePreserving Prod.snd P (Measure.pi νX) := measurePreserving_snd
  have hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun i ↦ ((measurePreserving_eval νU i).comp hmpU).hasLaw
  have hlawX : ∀ j, HasLaw (X j) (powerSemicircleMeasure (-1) σ) P :=
    fun j ↦ ((measurePreserving_eval νX j).comp hmpX).hasLaw
  have hindU : iIndepFun U P := (iIndepFun_iff_hasLaw_pi_pi hlawU).mpr hmpU.hasLaw
  have hindX : iIndepFun X P := (iIndepFun_iff_hasLaw_pi_pi hlawX).mpr hmpX.hasLaw
  have hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P :=
    indepFun_prod measurable_id measurable_id
  refine ⟨(Fin (n - 1) → ℝ) × (Fin n → ℝ), inferInstance, P, U, X, inferInstance,
    hindU, hlawU, hindX, ?_, hUX,
    hasLaw_randomlyWeightedAverage_arcsine_eq_powerSemicircleMeasure (by omega) σ hindU hlawU
      hindX hlawX hUX⟩
  intro i; rw [(hlawX i).map_eq, powerSemicircleMeasure_neg_one]
  exact nullSingletonClass_fourParamBetaMeasure (by norm_num) (by norm_num) (by linarith)

end BetaFamilies

/-! ### Two-component Beta examples, uniform/semicircle specializations, and benchmarks -/

section ExamplesAndBenchmarks

/-- If `R` has law `betaMeasure p q` (`0 < p`, `0 < q`), then the Euclidean vector `![R, 1 - R]`
has law `dirichletMeasure ![p, q]`. -/
theorem hasLaw_fin_two_dirichletMeasure_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {R : Ω → ℝ}
    (hR : HasLaw R (betaMeasure p q) P) :
    HasLaw (fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![R ω, 1 - R ω])
      (TauCeti.Probability.dirichletMeasure ![p, q]) P := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r, 1 - r]
  have hg_meas : Measurable g :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j; exacts [measurable_id, measurable_const.sub measurable_id])
  have hpq : ∀ i : Fin 2, 0 < (![p, q] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption
  have hmap0 : (TauCeti.Probability.dirichletMeasure ![p, q]).map (fun v ↦ v 0) =
      betaMeasure p q :=
    TauCeti.Probability.map_eval_zero_dirichletMeasure_fin_two hpq
  have hmap_g : (betaMeasure p q).map g = TauCeti.Probability.dirichletMeasure ![p, q] := by
    have heval_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
      (EuclideanSpace.proj 0).continuous.measurable
    rw [← hmap0, Measure.map_map hg_meas heval_meas]
    calc (TauCeti.Probability.dirichletMeasure ![p, q]).map (g ∘ fun v ↦ v 0)
        = (TauCeti.Probability.dirichletMeasure ![p, q]).map id := by
          refine Measure.map_congr ?_
          filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := ![p, q])]
            with v hv
          rw [Fin.sum_univ_two] at hv
          apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
          ext j; fin_cases j <;> simp [g, eq_sub_of_add_eq' hv]
      _ = TauCeti.Probability.dirichletMeasure ![p, q] := Measure.map_id
  exact (HasLaw.mk hg_meas.aemeasurable hmap_g).fun_comp hR

private lemma indepFun_fin_two_of_iIndepFun_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ R : Ω → ℝ} (hind : iIndepFun ![X₁, X₂, R] P)
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hR : AEMeasurable R P) :
    iIndepFun ![X₁, X₂] P ∧
      IndepFun (fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![R ω, 1 - R ω])
        (fun ω j ↦ (![X₁, X₂] : Fin 2 → Ω → ℝ) j ω) P := by
  have hsub : (![X₁, X₂, R] ∘ Fin.castSucc) = ![X₁, X₂] := by ext j ω; fin_cases j <;> rfl
  have hind12 : iIndepFun ![X₁, X₂] P :=
    hsub ▸ hind.precomp (g := Fin.castSucc) (Fin.castSucc_injective 2)
  have hmeas3 : ∀ i : Fin 3, AEMeasurable (![X₁, X₂, R] i) P := by
    intro i; fin_cases i <;> assumption
  have hpair : IndepFun R (fun ω ↦ (X₁ ω, X₂ ω)) P :=
    (hind.indepFun_prodMk₀ hmeas3 0 1 2 (by decide) (by decide)).symm
  have hg : Measurable (fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r, 1 - r]) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ by
        fin_cases j; exacts [measurable_id, measurable_const.sub measurable_id])
  have hvec : Measurable (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr fun j ↦ by fin_cases j; exacts [measurable_fst, measurable_snd]
  have hcomp := hpair.comp hg hvec
  have hrhs : (fun ω ↦ (![X₁ ω, X₂ ω] : Fin 2 → ℝ)) =
      fun ω j ↦ (![X₁, X₂] : Fin 2 → Ω → ℝ) j ω := by ext ω j; fin_cases j <;> rfl
  exact ⟨hind12, hrhs ▸ hcomp⟩

private lemma hasLaw_fin_two_weightedAverage_dirichletWeightedLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {μ₁ μ₂ : Measure ℝ} {X₁ X₂ R : Ω → ℝ} (hind : iIndepFun ![X₁, X₂, R] P)
    (hX₁ : HasLaw X₁ μ₁ P) (hX₂ : HasLaw X₂ μ₂ P) (hR : HasLaw R (betaMeasure p q) P) :
    HasLaw (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)
      (dirichletWeightedLaw ![p, q] ![μ₁, μ₂]) P := by
  obtain ⟨hind12, hVR⟩ := indepFun_fin_two_of_iIndepFun_three hind
    hX₁.aemeasurable hX₂.aemeasurable hR.aemeasurable
  have hX : ∀ i : Fin 2, HasLaw ((![X₁, X₂] : Fin 2 → Ω → ℝ) i) (![μ₁, μ₂] i) P := by
    intro i; fin_cases i; exacts [hX₁, hX₂]
  have hlaw := hasLaw_dirichletWeightedAverage_dirichletWeightedLaw
    (hasLaw_fin_two_dirichletMeasure_of_hasLaw_betaMeasure hp hq hR) hind12 hX hVR
  have hfun : (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω) =
      dirichletWeightedAverage
        (fun ω ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![R ω, 1 - R ω]) ![X₁, X₂] := by
    ext ω; rw [dirichletWeightedAverage_def, Fin.sum_univ_two]; simp
  rwa [← hfun] at hlaw

/-- For `1 < m` and independent random variables `X₁, X₂, R` with laws
`fourParamBetaMeasure (1 / 2) (1 / 2) a b`, `fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b`,
and `betaMeasure 1 (m - 1)`, the weighted average `R * X₁ + (1 - R) * X₂` has law
`fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b`. -/
theorem hasLaw_weightedAverage_example_four_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ} (hm : 1 < m) (a b : ℝ)
    {X₁ X₂ R : Ω → ℝ} (hind : iIndepFun ![X₁, X₂, R] P)
    (hX₁ : HasLaw X₁ (fourParamBetaMeasure (1 / 2) (1 / 2) a b) P)
    (hX₂ : HasLaw X₂ (fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b) P)
    (hR : HasLaw R (betaMeasure 1 (m - 1)) P) :
    HasLaw (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)
      (fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b) P := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hlaw := hasLaw_fin_two_weightedAverage_dirichletWeightedLaw one_pos hm1 hind hX₁ hX₂ hR
  have hF : (fun i : Fin 2 ↦
      fourParamBetaMeasure (![1 / 2, m - 1 / 2] i) (![1 / 2, m - 1 / 2] i) a b) =
      ![fourParamBetaMeasure (1 / 2) (1 / 2) a b,
        fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b] := by
    ext i : 1; fin_cases i <;> rfl
  have heq := dirichletWeightedLaw_eq_fourParamBetaMeasure_of_ast (k := 2) (by omega)
    (r := ![1, m - 1]) (p := ![1 / 2, m - 1 / 2]) (q := ![1 / 2, m - 1 / 2])
    (fun i ↦ by fin_cases i <;> simp [hm1]) (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
    (pOut := m - 1 / 2) (qOut := m - 1 / 2) (by linarith) (by linarith) a b
    fun z haz hbz ↦ by
      rw [Fin.sum_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_sub_cancel]
      have h0 := realAdditiveStieltjesTransform_fourParamBetaMeasure_sub_half
        (m := 1) (by norm_num) a b haz hbz
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, Real.rpow_zero, mul_one] at h0
      have h1 := realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half hm1 a b haz hbz
      rw [show (m - 1) + 1 / 2 = m - 1 / 2 by ring, mul_comm (a + b) z] at h1
      rw [h0, h1,
        realAdditiveStieltjesTransform_fourParamBetaMeasure_sub_half (by linarith) a b haz hbz]
  rw [hF] at heq
  rwa [heq] at hlaw

/-- Closed-form real additive Stieltjes transform of order `m` for `R * X₁ + (1 - R) * X₂` under
the two-component `fourParamBetaMeasure (1 / 2) (1 / 2) a b` and
`fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b` hypotheses when `0 < 1 - a * z` and
`0 < 1 - b * z`. -/
theorem realAdditiveStieltjesTransform_example_four_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ} (hm : 1 < m) (a b : ℝ)
    {X₁ X₂ R : Ω → ℝ} (hind : iIndepFun ![X₁, X₂, R] P)
    (hX₁ : HasLaw X₁ (fourParamBetaMeasure (1 / 2) (1 / 2) a b) P)
    (hX₂ : HasLaw X₂ (fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b) P)
    (hR : HasLaw R (betaMeasure 1 (m - 1)) P)
    {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    realAdditiveStieltjesTransform
        (P.map (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)) m z =
      (1 / √(1 - z * (a + b) + a * b * z ^ 2)) *
        (4 / (2 - z * (a + b) + 2 * √(1 - z * (a + b) + a * b * z ^ 2))) ^ (m - 1) := by
  rw [(hasLaw_weightedAverage_example_four_one hm a b hind hX₁ hX₂ hR).map_eq]
  exact realAdditiveStieltjesTransform_fourParamBetaMeasure_sub_half (by linarith) a b haz hbz

/-- For `1 < m` and independent random variables `X₁, X₂, R` with laws
`fourParamBetaMeasure (3 / 2) (1 / 2) a b`, `fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b`,
and `betaMeasure 1 (m - 1)`, the weighted average `R * X₁ + (1 - R) * X₂` has law
`fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b`. -/
theorem hasLaw_weightedAverage_example_four_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ} (hm : 1 < m) (a b : ℝ)
    {X₁ X₂ R : Ω → ℝ} (hind : iIndepFun ![X₁, X₂, R] P)
    (hX₁ : HasLaw X₁ (fourParamBetaMeasure (3 / 2) (1 / 2) a b) P)
    (hX₂ : HasLaw X₂ (fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b) P)
    (hR : HasLaw R (betaMeasure 1 (m - 1)) P) :
    HasLaw (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)
      (fourParamBetaMeasure (m + 1 / 2) (m - 1 / 2) a b) P := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hlaw := hasLaw_fin_two_weightedAverage_dirichletWeightedLaw one_pos hm1 hind hX₁ hX₂ hR
  have hF : (fun i : Fin 2 ↦
      fourParamBetaMeasure (![3 / 2, m - 1 / 2] i) (![1 / 2, m - 1 / 2] i) a b) =
      ![fourParamBetaMeasure (3 / 2) (1 / 2) a b,
        fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b] := by
    ext i : 1; fin_cases i <;> rfl
  have heq := dirichletWeightedLaw_eq_fourParamBetaMeasure_of_ast (k := 2) (by omega)
    (r := ![1, m - 1]) (p := ![3 / 2, m - 1 / 2]) (q := ![1 / 2, m - 1 / 2])
    (fun i ↦ by fin_cases i <;> simp [hm1]) (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
    (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
    (pOut := m + 1 / 2) (qOut := m - 1 / 2) (by linarith) (by linarith) a b
    fun z haz hbz ↦ by
      rw [Fin.sum_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_sub_cancel]
      have h0 := realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half_sub_half
        (m := 1) (by norm_num) a b haz hbz
      norm_num at h0
      have h1 := realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half hm1 a b haz hbz
      rw [show (m - 1) + 1 / 2 = m - 1 / 2 by ring, mul_comm (a + b) z] at h1
      rw [h0, h1,
        realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half_sub_half (by linarith) a b
          haz hbz]
  rw [hF] at heq
  rwa [heq] at hlaw

/-- Closed-form real additive Stieltjes transform of order `m` for `R * X₁ + (1 - R) * X₂` under
the two-component `fourParamBetaMeasure (3 / 2) (1 / 2) a b` and
`fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b` hypotheses when `0 < 1 - a * z` and
`0 < 1 - b * z`. -/
theorem realAdditiveStieltjesTransform_example_four_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℝ} (hm : 1 < m) (a b : ℝ)
    {X₁ X₂ R : Ω → ℝ} (hind : iIndepFun ![X₁, X₂, R] P)
    (hX₁ : HasLaw X₁ (fourParamBetaMeasure (3 / 2) (1 / 2) a b) P)
    (hX₂ : HasLaw X₂ (fourParamBetaMeasure (m - 1 / 2) (m - 1 / 2) a b) P)
    (hR : HasLaw R (betaMeasure 1 (m - 1)) P)
    {z : ℝ} (haz : 0 < 1 - a * z) (hbz : 0 < 1 - b * z) :
    realAdditiveStieltjesTransform
        (P.map (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)) m z =
      (2 / (1 - b * z + √(1 - z * (a + b) + a * b * z ^ 2))) *
        (4 / (2 - z * (a + b) + 2 * √(1 - z * (a + b) + a * b * z ^ 2))) ^ (m - 1) := by
  rw [(hasLaw_weightedAverage_example_four_two hm a b hind hX₁ hX₂ hR).map_eq]
  exact realAdditiveStieltjesTransform_fourParamBetaMeasure_add_half_sub_half (by linarith) a b
    haz hbz

/-- Explicit probability-space counterexample on `a = -1`, `b = 1`, `m = 2`: there exist
independent continuous random variables `X₁, X₂, R` with laws
`fourParamBetaMeasure (3 / 2) (1 / 2) (-1) 1`, `fourParamBetaMeasure (3 / 2) (3 / 2) (-1) 1`, and
`betaMeasure 1 1` for which `realAdditiveStieltjesTransform` of `R * X₁ + (1 - R) * X₂` of order
`2` differs from the printed expression
`(2 / √(1 - z * a * b + √(1 - z * (a + b) + a * b * z ^ 2))) * (...)` both at `z = 0` and at the
nonzero interior point `z = 3 / 5` (`|3 / 5| < 1`). -/
theorem exists_example_four_two_printed_ast_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (X₁ X₂ R : Ω → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun ![X₁, X₂, R] P ∧
      HasLaw X₁ (fourParamBetaMeasure (3 / 2) (1 / 2) (-1) 1) P ∧
      HasLaw X₂ (fourParamBetaMeasure ((2 : ℝ) - 1 / 2) ((2 : ℝ) - 1 / 2) (-1) 1) P ∧
      HasLaw R (betaMeasure 1 ((2 : ℝ) - 1)) P ∧
      NullSingletonClass (P.map X₁) ∧
      NullSingletonClass (P.map X₂) ∧
      NullSingletonClass (P.map R) ∧
      |(0 : ℝ)| < 1 ∧
      realAdditiveStieltjesTransform
          (P.map (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)) 2 0 ≠
        (2 / √(1 - (0 : ℝ) * (-1 : ℝ) * 1 +
            √(1 - (0 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (0 : ℝ) ^ 2))) *
          (4 / (2 - (0 : ℝ) * ((-1 : ℝ) + 1) +
            2 * √(1 - (0 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (0 : ℝ) ^ 2))) ^ ((2 : ℝ) - 1) ∧
      |(3 / 5 : ℝ)| < 1 ∧ (3 / 5 : ℝ) ≠ 0 ∧
      realAdditiveStieltjesTransform
          (P.map (fun ω ↦ R ω * X₁ ω + (1 - R ω) * X₂ ω)) 2 (3 / 5) ≠
        (2 / √(1 - (3 / 5 : ℝ) * (-1 : ℝ) * 1 +
            √(1 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (3 / 5 : ℝ) ^ 2))) *
          (4 / (2 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) +
            2 * √(1 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) +
              (-1 : ℝ) * 1 * (3 / 5 : ℝ) ^ 2))) ^ ((2 : ℝ) - 1) := by
  let ν : Fin 3 → Measure ℝ :=
    ![fourParamBetaMeasure (3 / 2) (1 / 2) (-1) 1,
      fourParamBetaMeasure ((2 : ℝ) - 1 / 2) ((2 : ℝ) - 1 / 2) (-1) 1,
      betaMeasure 1 ((2 : ℝ) - 1)]
  have : ∀ i : Fin 3, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i
    exacts [isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) (-1) 1,
      isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) (-1) 1,
      isProbabilityMeasureBeta (by norm_num) (by norm_num)]
  let P : Measure (Fin 3 → ℝ) := Measure.pi ν
  let X₁ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
  let X₂ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 1
  let R : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 2
  have hX₁ : HasLaw X₁ (fourParamBetaMeasure (3 / 2) (1 / 2) (-1) 1) P :=
    (measurePreserving_eval ν 0).hasLaw
  have hX₂ : HasLaw X₂ (fourParamBetaMeasure ((2 : ℝ) - 1 / 2) ((2 : ℝ) - 1 / 2) (-1) 1) P :=
    (measurePreserving_eval ν 1).hasLaw
  have hR : HasLaw R (betaMeasure 1 ((2 : ℝ) - 1)) P :=
    (measurePreserving_eval ν 2).hasLaw
  have hind : iIndepFun ![X₁, X₂, R] P := by
    have hvec : (![X₁, X₂, R] : Fin 3 → (Fin 3 → ℝ) → ℝ) = fun i ω ↦ ω i := by
      ext i ω; fin_cases i <;> rfl
    rw [hvec]; exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  refine ⟨Fin 3 → ℝ, inferInstance, P, X₁, X₂, R, inferInstance, hind, hX₁, hX₂, hR,
    ?_, ?_, ?_, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · exact hX₁.map_eq ▸ nullSingletonClass_fourParamBetaMeasure (by norm_num) (by norm_num)
      (by norm_num)
  · exact hX₂.map_eq ▸ nullSingletonClass_fourParamBetaMeasure (by norm_num) (by norm_num)
      (by norm_num)
  · rw [hR.map_eq, show (2 : ℝ) - 1 = 1 by norm_num, ← fourParamBetaMeasure_zero_one 1 1]
    exact nullSingletonClass_fourParamBetaMeasure one_pos one_pos zero_lt_one
  · have hS := hasLaw_weightedAverage_example_four_two (by norm_num : (1 : ℝ) < 2) (-1) 1
      hind hX₁ hX₂ hR
    have : IsProbabilityMeasure (fourParamBetaMeasure ((2 : ℝ) + 1 / 2) ((2 : ℝ) - 1 / 2) (-1) 1) :=
      isProbabilityMeasure_fourParamBetaMeasure (by norm_num) (by norm_num) (-1) 1
    rw [hS.map_eq, realAdditiveStieltjesTransform_zero_right]
    intro h0
    have hrhs :
        (2 / √(1 - (0 : ℝ) * (-1 : ℝ) * 1 +
          √(1 - (0 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (0 : ℝ) ^ 2))) *
        (4 / (2 - (0 : ℝ) * ((-1 : ℝ) + 1) +
          2 * √(1 - (0 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (0 : ℝ) ^ 2))) ^ ((2 : ℝ) - 1) =
        2 / √(2 : ℝ) := by norm_num
    rw [hrhs] at h0
    have hsqrt_eq : √(2 : ℝ) = 2 := by
      linarith [(eq_div_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne').mp h0]
    have hsq : (√(2 : ℝ)) ^ 2 = 4 := by rw [hsqrt_eq]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · rw [realAdditiveStieltjesTransform_example_four_two (by norm_num) (-1) 1 hind hX₁ hX₂ hR
      (by norm_num) (by norm_num)]
    intro h35
    have hdisc :
        √(1 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) + (-1 : ℝ) * 1 * (3 / 5 : ℝ) ^ 2) =
          (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hdisc] at h35
    have hlhs :
        (2 / (1 - 1 * (3 / 5 : ℝ) + 4 / 5)) *
          (4 / (2 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) + 2 * (4 / 5))) ^ ((2 : ℝ) - 1) = 50 / 27 := by
      norm_num
    have hrhs :
        (2 / √(1 - (3 / 5 : ℝ) * (-1 : ℝ) * 1 + 4 / 5)) *
          (4 / (2 - (3 / 5 : ℝ) * ((-1 : ℝ) + 1) + 2 * (4 / 5))) ^ ((2 : ℝ) - 1) =
        20 / (9 * √(12 / 5 : ℝ)) := by norm_num; ring
    rw [hlhs, hrhs] at h35
    have hsqrt_pos : 0 < √(12 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_eq : √(12 / 5 : ℝ) = 6 / 5 := by
      linarith [(eq_div_iff (show 9 * √(12 / 5 : ℝ) ≠ 0 by positivity)).mp h35]
    have hsq : (√(12 / 5 : ℝ)) ^ 2 = 36 / 25 := by rw [hsqrt_eq]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- If `V` has law `dirichletMeasure (fun _ : Fin k ↦ 2)` (`1 ≤ k`) independently of mutually
independent `uniformMeasure a b` coordinates `X i` (`a < b`), then `dirichletWeightedAverage V X`
has law `fourParamBetaMeasure k k a b`. -/
theorem hasLaw_dirichletWeightedAverage_uniformMeasure_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure (fun _ : Fin k ↦ (2 : ℝ))) P)
    (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure a b) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X) (fourParamBetaMeasure (k : ℝ) (k : ℝ) a b) P := by
  have hX' : ∀ i, HasLaw (X i) (fourParamBetaMeasure ((2 : ℝ) / 2) ((2 : ℝ) / 2) a b) P := by
    intro i
    simpa [div_self (two_ne_zero' ℝ), fourParamBetaMeasure_one_one hab] using hX i
  have h := hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half hk (fun _ ↦ two_pos) a b
    hV hindX hX' hVX
  simpa using h

/-- Selected order-statistic randomly weighted average specialization for `n = 2 * k` and even cuts
`m ↦ 2 * m.val` when the `X j` are mutually independent `uniformMeasure a b` variables (`a < b`).
-/
theorem hasLaw_selectedRandomlyWeightedAverage_uniformMeasure_two {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {a b : ℝ} (hab : a < b) {U : Fin (2 * k - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (TauCeti.Probability.uniformMeasure a b) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (selectedRandomlyWeightedAverage U (fun m : Fin (k + 1) ↦ 2 * m.val) X)
      (fourParamBetaMeasure (k : ℝ) (k : ℝ) a b) P := by
  let cuts : Fin (k + 1) → ℕ := fun m ↦ 2 * m.val
  have hmono : StrictMono cuts := fun m₁ m₂ hlt ↦ Nat.mul_lt_mul_of_pos_left hlt two_pos
  have hstep : (fun j : Fin k ↦ (cutStep cuts j : ℝ)) = fun _ ↦ (2 : ℝ) := by
    ext j
    simp only [cuts, cutStep_def, Fin.val_succ, Fin.val_castSucc]
    have : 2 * (j.val + 1) - 2 * j.val = 2 := by omega
    exact_mod_cast this
  have hV := hasLaw_selectedOrderWeight_dirichletMeasure hk hmono (by simp [cuts])
    (by simp [cuts]) hindU hlawU
  rw [hstep] at hV
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact hasLaw_dirichletWeightedAverage_uniformMeasure_two hk hab hV hindX hX
    (indepFun_selectedOrderWeight_of_indepFun hUX)

/-- If `V` has law `dirichletMeasure (fun _ : Fin k ↦ 3)` (`1 ≤ k`) independently of mutually
independent Wigner semicircle coordinates `X i` with law `powerSemicircleMeasure 0 σ`, then
`dirichletWeightedAverage V X` has law
`fourParamBetaMeasure (3 * k / 2) (3 * k / 2) (-σ) σ`. -/
theorem hasLaw_dirichletWeightedAverage_semicircle_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (σ : ℝ)
    {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure (fun _ : Fin k ↦ (3 : ℝ))) P)
    (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (powerSemicircleMeasure 0 σ) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X)
      (fourParamBetaMeasure (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2) (-σ) σ) P := by
  have hX' : ∀ i, HasLaw (X i) (fourParamBetaMeasure ((3 : ℝ) / 2) ((3 : ℝ) / 2) (-σ) σ) P := by
    intro i; simpa [powerSemicircleMeasure_def] using hX i
  have h := hasLaw_dirichletWeightedAverage_fourParamBetaMeasure_half hk
    (fun _ ↦ by norm_num) (-σ) σ hV hindX hX' hVX
  have hsum : (∑ _ : Fin k, (3 : ℝ) / 2) = 3 * (k : ℝ) / 2 := by simp; ring
  rwa [hsum] at h

/-- Variant of `hasLaw_dirichletWeightedAverage_semicircle_three` expressed directly in terms of
the rescaled Wigner semicircle pushforward `semicircleMeasure.map (fun x ↦ σ * x)`. -/
theorem hasLaw_dirichletWeightedAverage_map_semicircleMeasure_three {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (σ : ℝ)
    {V : Ω → EuclideanSpace ℝ (Fin k)} {X : Fin k → Ω → ℝ}
    (hV : HasLaw V (TauCeti.Probability.dirichletMeasure (fun _ : Fin k ↦ (3 : ℝ))) P)
    (hindX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.semicircleMeasure.map (fun x ↦ σ * x)) P)
    (hVX : IndepFun V (fun ω i ↦ X i ω) P) :
    HasLaw (dirichletWeightedAverage V X)
      (fourParamBetaMeasure (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2) (-σ) σ) P := by
  have hX' : ∀ i, HasLaw (X i) (powerSemicircleMeasure 0 σ) P := by
    intro i; rw [powerSemicircleMeasure_zero]; exact hX i
  exact hasLaw_dirichletWeightedAverage_semicircle_three hk σ hV hindX hX' hVX

/-- Selected order-statistic randomly weighted average specialization for `n = 3 * k` and step-`3`
cuts `m ↦ 3 * m.val` when the `X j` are mutually independent `powerSemicircleMeasure 0 σ`
variables. -/
theorem hasLaw_selectedRandomlyWeightedAverage_semicircle_three {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (σ : ℝ)
    {U : Fin (3 * k - 1) → Ω → ℝ} (hindU : iIndepFun U P)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {X : Fin k → Ω → ℝ} (hindX : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (powerSemicircleMeasure 0 σ) P)
    (hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P) :
    HasLaw (selectedRandomlyWeightedAverage U (fun m : Fin (k + 1) ↦ 3 * m.val) X)
      (fourParamBetaMeasure (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2) (-σ) σ) P := by
  let cuts : Fin (k + 1) → ℕ := fun m ↦ 3 * m.val
  have hmono : StrictMono cuts := fun m₁ m₂ hlt ↦ Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
  have hstep : (fun j : Fin k ↦ (cutStep cuts j : ℝ)) = fun _ ↦ (3 : ℝ) := by
    ext j
    simp only [cuts, cutStep_def, Fin.val_succ, Fin.val_castSucc]
    have : 3 * (j.val + 1) - 3 * j.val = 3 := by omega
    exact_mod_cast this
  have hV := hasLaw_selectedOrderWeight_dirichletMeasure hk hmono (by simp [cuts])
    (by simp [cuts]) hindU hlawU
  rw [hstep] at hV
  rw [selectedRandomlyWeightedAverage_eq_dirichletWeightedAverage]
  exact hasLaw_dirichletWeightedAverage_semicircle_three hk σ hV hindX hX
    (indepFun_selectedOrderWeight_of_indepFun hUX)

/-- Non-degenerate intended-domain joint benchmark on `n = 5`, `k = 3`, unequal cut sequence
`cuts = ![0, 2, 4, 5]` (steps `![2, 2, 1]`), asymmetric interval `[-1, 2]`, and asymmetric shape
parameters `s = ![1 / 2, 3 / 2, 1 / 3]`, simultaneously realizing i.i.d. `Uniform(0, 1)` order
statistics `U` and atomless independent Beta families `X, Y` satisfying the additive Stieltjes
factorizations on `‖z‖ < 1 / 2`, the generalized Stieltjes factorizations on `ℂ \ [-1, 2]`, and the
exact `fourParamBetaMeasure (11 / 2) (11 / 2) (-1) 2` and
`fourParamBetaMeasure (7 / 3) (8 / 3) (-1) 2` laws. -/
theorem exists_nondegenerate_selectedRandomlyWeightedAverage_benchmark :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (U : Fin 4 → Ω → ℝ) (X Y : Fin 3 → Ω → ℝ),
      let cuts : Fin 4 → ℕ := ![0, 2, 4, 5]
      let s : Fin 3 → ℝ := ![1 / 2, 3 / 2, 1 / 3]
      IsProbabilityMeasure P ∧
      StrictMono cuts ∧ cuts 0 = 0 ∧ cuts (Fin.last 3) = 5 ∧ cutStep cuts = ![2, 2, 1] ∧
      iIndepFun U P ∧
      (∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
      iIndepFun X P ∧
      (∀ j, HasLaw (X j)
        (fourParamBetaMeasure ((cutStep cuts j : ℝ) + 1 / 2)
          ((cutStep cuts j : ℝ) + 1 / 2) (-1) 2) P) ∧
      (∀ j, NullSingletonClass (P.map (X j))) ∧
      IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P ∧
      (∀ z : ℂ, ‖z‖ < 1 / 2 →
        additiveStieltjesTransform
            (P.map (selectedRandomlyWeightedAverage (n := 5) U cuts X)) 5 z =
          ∏ j : Fin 3,
            additiveStieltjesTransform (P.map (X j)) (cutStep cuts j : ℝ) z) ∧
      (∀ z : ℂ, z ∉ Complex.ofReal '' Set.Icc (-1) 2 →
        genStieltjesTransform 5
            (P.map (selectedRandomlyWeightedAverage (n := 5) U cuts X)) z =
          ∏ j : Fin 3,
            genStieltjesTransform (cutStep cuts j : ℝ) (P.map (X j)) z) ∧
      HasLaw (selectedRandomlyWeightedAverage (n := 5) U cuts X)
        (fourParamBetaMeasure (11 / 2) (11 / 2) (-1) 2) P ∧
      (∀ j, 0 < s j ∧ s j < (cutStep cuts j : ℝ)) ∧
      iIndepFun Y P ∧
      (∀ j, HasLaw (Y j)
        (fourParamBetaMeasure (s j) ((cutStep cuts j : ℝ) - s j) (-1) 2) P) ∧
      (∀ j, NullSingletonClass (P.map (Y j))) ∧
      IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ Y j ω) P ∧
      (∀ z : ℂ, ‖z‖ < 1 / 2 →
        additiveStieltjesTransform
            (P.map (selectedRandomlyWeightedAverage (n := 5) U cuts Y)) 5 z =
          ∏ j : Fin 3,
            additiveStieltjesTransform (P.map (Y j)) (cutStep cuts j : ℝ) z) ∧
      (∀ z : ℂ, z ∉ Complex.ofReal '' Set.Icc (-1) 2 →
        genStieltjesTransform 5
            (P.map (selectedRandomlyWeightedAverage (n := 5) U cuts Y)) z =
          ∏ j : Fin 3,
            genStieltjesTransform (cutStep cuts j : ℝ) (P.map (Y j)) z) ∧
      HasLaw (selectedRandomlyWeightedAverage (n := 5) U cuts Y)
        (fourParamBetaMeasure (7 / 3) (8 / 3) (-1) 2) P := by
  let cuts : Fin 4 → ℕ := ![0, 2, 4, 5]
  let s : Fin 3 → ℝ := ![1 / 2, 3 / 2, 1 / 3]
  have hmono : StrictMono cuts := by decide
  have h0 : cuts 0 = 0 := rfl
  have hlast : cuts (Fin.last 3) = 5 := rfl
  have hstep : cutStep cuts = ![2, 2, 1] := by ext j; fin_cases j <;> rfl
  have hs_pos : ∀ j : Fin 3, 0 < s j := fun j ↦ by fin_cases j <;> norm_num [s]
  have hs_lt : ∀ j : Fin 3, s j < (cutStep cuts j : ℝ) := fun j ↦ by
    fin_cases j <;> norm_num [s, hstep]
  let νU : Fin 4 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  let FX : Fin 3 → Measure ℝ :=
    fun j ↦ fourParamBetaMeasure ((cutStep cuts j : ℝ) + 1 / 2)
      ((cutStep cuts j : ℝ) + 1 / 2) (-1) 2
  let FY : Fin 3 → Measure ℝ :=
    fun j ↦ fourParamBetaMeasure (s j) ((cutStep cuts j : ℝ) - s j) (-1) 2
  have : ∀ j : Fin 3, IsProbabilityMeasure (FX j) := fun j ↦ by
    have hc : 0 < (cutStep cuts j : ℝ) := Nat.cast_pos.mpr (cutStep_pos hmono j)
    exact isProbabilityMeasure_fourParamBetaMeasure (by linarith) (by linarith) (-1) 2
  have : ∀ j : Fin 3, IsProbabilityMeasure (FY j) :=
    fun j ↦ isProbabilityMeasure_fourParamBetaMeasure (hs_pos j) (sub_pos.mpr (hs_lt j)) (-1) 2
  let P : Measure ((Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    (Measure.pi νU).prod ((Measure.pi FX).prod (Measure.pi FY))
  let U : Fin 4 → (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω.1 i
  let X : Fin 3 → (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω.2.1 j
  let Y : Fin 3 → (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun j ω ↦ ω.2.2 j
  have hmpU : MeasurePreserving Prod.fst P (Measure.pi νU) := measurePreserving_fst
  have hmpXY : MeasurePreserving Prod.snd P ((Measure.pi FX).prod (Measure.pi FY)) :=
    measurePreserving_snd
  have hmpX : MeasurePreserving (fun ω ↦ ω.2.1) P (Measure.pi FX) :=
    measurePreserving_fst.comp hmpXY
  have hmpY : MeasurePreserving (fun ω ↦ ω.2.2) P (Measure.pi FY) :=
    measurePreserving_snd.comp hmpXY
  have hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun i ↦ ((measurePreserving_eval νU i).comp hmpU).hasLaw
  have hlawX : ∀ j, HasLaw (X j) (FX j) P :=
    fun j ↦ ((measurePreserving_eval FX j).comp hmpX).hasLaw
  have hlawY : ∀ j, HasLaw (Y j) (FY j) P :=
    fun j ↦ ((measurePreserving_eval FY j).comp hmpY).hasLaw
  have hindU : iIndepFun U P := (iIndepFun_iff_hasLaw_pi_pi hlawU).mpr hmpU.hasLaw
  have hindX : iIndepFun X P := (iIndepFun_iff_hasLaw_pi_pi hlawX).mpr hmpX.hasLaw
  have hindY : iIndepFun Y P := (iIndepFun_iff_hasLaw_pi_pi hlawY).mpr hmpY.hasLaw
  have hUX : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ X j ω) P :=
    indepFun_prod measurable_id measurable_fst
  have hUY : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ Y j ω) P :=
    indepFun_prod measurable_id measurable_snd
  have hsum_step : (∑ j : Fin 3, (cutStep cuts j : ℝ)) = 5 := by
    rw [hstep, Fin.sum_univ_three]; norm_num
  have hFX_Icc : ∀ j : Fin 3, FX j (Set.Icc (-1 : ℝ) 2)ᶜ = 0 :=
    fun _ ↦ ae_iff.mp (ae_mem_Icc_fourParamBetaMeasure (by norm_num))
  have hFY_Icc : ∀ j : Fin 3, FY j (Set.Icc (-1 : ℝ) 2)ᶜ = 0 :=
    fun _ ↦ ae_iff.mp (ae_mem_Icc_fourParamBetaMeasure (by norm_num))
  have hFX_supp : ∀ j : Fin 3, FX j (Set.Icc (-2 : ℝ) 2)ᶜ = 0 :=
    fun _ ↦ fourParamBetaMeasure_compl_Icc_eq_zero (by norm_num)
      (Icc_subset_Icc (by norm_num) (by norm_num))
  have hFY_supp : ∀ j : Fin 3, FY j (Set.Icc (-2 : ℝ) 2)ᶜ = 0 :=
    fun _ ↦ fourParamBetaMeasure_compl_Icc_eq_zero (by norm_num)
      (Icc_subset_Icc (by norm_num) (by norm_num))
  refine ⟨(Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ), inferInstance, P, U, X, Y,
    inferInstance, hmono, h0, hlast, hstep, hindU, hlawU, hindX, hlawX, ?_, hUX, ?_, ?_, ?_,
    fun j ↦ ⟨hs_pos j, hs_lt j⟩, hindY, hlawY, ?_, hUY, ?_, ?_, ?_⟩
  · intro j
    have hc : 0 < (cutStep cuts j : ℝ) := Nat.cast_pos.mpr (cutStep_pos hmono j)
    rw [(hlawX j).map_eq]
    exact nullSingletonClass_fourParamBetaMeasure (by linarith) (by linarith) (by norm_num)
  · intro z hz
    have h := additiveStieltjesTransform_selectedRandomlyWeightedAverage (by omega) hmono h0 hlast
      hindU hlawU hindX hlawX hUX two_pos hFX_supp hz
    rw [hsum_step] at h; simpa only [(hlawX _).map_eq] using h
  · intro z hz
    have h := genStieltjesTransform_selectedRandomlyWeightedAverage_of_Icc (by omega) hmono h0
      hlast hindU hlawU hindX hlawX hUX (by norm_num) hFX_Icc hz
    simpa only [(hlawX _).map_eq, Nat.cast_ofNat] using h
  · have h := hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_add_half (by omega) hmono
      h0 hlast (-1) 2 hindU hlawU hindX hlawX hUX
    have h11 : (∑ j : Fin 3, (cutStep cuts j : ℝ)) + 1 / 2 = 11 / 2 := by rw [hsum_step]; norm_num
    rwa [h11] at h
  · intro j; rw [(hlawY j).map_eq]
    exact nullSingletonClass_fourParamBetaMeasure (hs_pos j) (sub_pos.mpr (hs_lt j)) (by norm_num)
  · intro z hz
    have h := additiveStieltjesTransform_selectedRandomlyWeightedAverage (by omega) hmono h0 hlast
      hindU hlawU hindY hlawY hUY two_pos hFY_supp hz
    rw [hsum_step] at h; simpa only [(hlawY _).map_eq] using h
  · intro z hz
    have h := genStieltjesTransform_selectedRandomlyWeightedAverage_of_Icc (by omega) hmono h0
      hlast hindU hlawU hindY hlawY hUY (by norm_num) hFY_Icc hz
    simpa only [(hlawY _).map_eq, Nat.cast_ofNat] using h
  · have h := hasLaw_selectedRandomlyWeightedAverage_fourParamBetaMeasure_sum (by omega) hmono
      h0 hlast hs_pos hs_lt (-1) 2 hindU hlawU hindY hlawY hUY
    have hsum_s : (∑ j : Fin 3, s j) = 7 / 3 := by rw [Fin.sum_univ_three]; norm_num [s]
    have hdiff : (∑ j : Fin 3, (cutStep cuts j : ℝ)) - ∑ j : Fin 3, s j = 8 / 3 := by
      rw [hsum_step, hsum_s]; norm_num
    rwa [hdiff, hsum_s] at h

end ExamplesAndBenchmarks

end Papers.arxiv_1508_01731
