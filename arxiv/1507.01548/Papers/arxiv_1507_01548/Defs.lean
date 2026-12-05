module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souad Benchaira, Djamel Meraghni,
   Abdelhakim Necir, "Tail product-limit process for truncated data with application to extreme
   value index estimation", arXiv:1507.01548, https://arxiv.org/abs/1507.01548. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Quantile

/-!
# Definitions for Tail Product-Limit Process and Extreme Value Index Estimation

This module formalizes the mathematical objects and estimators introduced in Sections 1–4 of
Benchaira, Meraghni, and Necir (`arXiv:1507.01548`): survival functions, tail quantile functions,
the harmonic extreme value index $\gamma = \gamma_1 \gamma_2 / (\gamma_1 + \gamma_2)$, observed
marginal distributions and risk-set probability under random right-truncation, the Woodroofe
product-limit estimator $\mathbf{F}_n$, the tail product-limit process $\mathbf{D}_n$, the
limiting Gaussian process $\mathbf{\Gamma}(\cdot; \mathbf{W})$, the Hill-type tail index
estimator $\widehat{\gamma}_1$, its asymptotic variance $\sigma^2$, and the Burr distribution
family used in Section 4.

## Main declarations

- `Papers.«arxiv-1507.01548».survivalFun`, `Papers.«arxiv-1507.01548».tailQuantile`,
  `Papers.«arxiv-1507.01548».harmonicTailIndex`: tail survival, tail quantile function
  $\mathbb{U}_K(t) = K^{\leftarrow}(1 - 1/t)$, and harmonic tail index.
- `Papers.«arxiv-1507.01548».truncationProb`, `Papers.«arxiv-1507.01548».observedXCdf`,
  `Papers.«arxiv-1507.01548».observedYCdf`, `Papers.«arxiv-1507.01548».observedXSurvival`,
  `Papers.«arxiv-1507.01548».observedYSurvival`, `Papers.«arxiv-1507.01548».riskSetProb`,
  `Papers.«arxiv-1507.01548».cumHazard`: random right-truncation model and cumulative hazard.
- `Papers.«arxiv-1507.01548».empiricalCdf`, `Papers.«arxiv-1507.01548».empiricalRiskSet`,
  `Papers.«arxiv-1507.01548».productLimitEst`, `Papers.«arxiv-1507.01548».orderedSample`,
  `Papers.«arxiv-1507.01548».tailProductLimitProcess`: empirical functions, Woodroofe product-limit
  estimator $\mathbf{F}_n$, and tail product-limit process $\mathbf{D}_n$.
- `Papers.«arxiv-1507.01548».limitingGaussianProcess`,
  `Papers.«arxiv-1507.01548».truncatedHillEstimator`,
  `Papers.«arxiv-1507.01548».asymptoticVariance`, `Papers.«arxiv-1507.01548».burrMeasure`:
  limiting Gaussian process, Hill-type tail index estimator $\widehat{\gamma}_1$, asymptotic
  variance $\sigma^2$, and Burr distribution measure.

## Source correspondence

Corresponds to definitions in `main.tex` (`arXiv:1507.01548`):
- Section 1 (`\label{sec1}`, equations `(\ref{RV-1})`, `(\ref{FbarGbar})`, `(\ref{C})`,
  `(\ref{df})`, `(\ref{KM-P})`): `survivalFun`, `harmonicTailIndex`, `truncationProb`,
  `observedXCdf`, `observedYCdf`, `observedXSurvival`, `observedYSurvival`, `riskSetProb`,
  `cumHazard`, `empiricalCdf`, `empiricalRiskSet`, `productLimitEst`, `orderedSample`,
  `tailProductLimitProcess`.
- Section 2 (`\label{sec2}`, `\label{Theorem1}`): `tailQuantile`, `limitingGaussianProcess`.
- Section 3 (`\label{sec3}`, `\label{Cor1}`): `truncatedHillEstimator`, `asymptoticVariance`.
- Section 4 (`\label{sec4}`): `burrMeasure`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1507_01548

/-- Survival function $\overline{F}(x) := 1 - F(x)$ associated with a cumulative distribution
function $F : \mathbb{R} \to \mathbb{R}$. -/
def survivalFun (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - F x

@[simp]
lemma survivalFun_apply (F : ℝ → ℝ) (x : ℝ) : survivalFun F x = 1 - F x := by rfl

lemma survivalFun_def (F : ℝ → ℝ) : survivalFun F = fun x ↦ 1 - F x := by rfl

/-- Tail quantile function $\mathbb{U}_K(t) := K^{\leftarrow}(1 - 1/t)$ ($t > 1$) of a probability
measure $\mu$ on $\mathbb{R}$. -/
noncomputable def tailQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.quantile (1 - 1 / t)

@[simp]
lemma tailQuantile_apply (μ : Measure ℝ) (t : ℝ) : tailQuantile μ t = μ.quantile (1 - 1 / t) := by
  rfl

lemma tailQuantile_def (μ : Measure ℝ) : tailQuantile μ = fun t ↦ μ.quantile (1 - 1 / t) := by rfl

/-- Harmonic tail index $\gamma := \gamma_1 \gamma_2 / (\gamma_1 + \gamma_2)$ of the observed
right-truncated variable $X$. -/
noncomputable def harmonicTailIndex (γ₁ γ₂ : ℝ) : ℝ :=
  γ₁ * γ₂ / (γ₁ + γ₂)

@[simp]
lemma harmonicTailIndex_apply (γ₁ γ₂ : ℝ) :
    harmonicTailIndex γ₁ γ₂ = γ₁ * γ₂ / (γ₁ + γ₂) := by rfl

/-- Unconditional observation probability $p := \mathbf{P}(\mathbf{X} \le \mathbf{Y})$ for
independent underlying variables with laws $\mu_X$ and $\mu_Y$. -/
noncomputable def truncationProb (μX μY : Measure ℝ) : ℝ :=
  (μX.prod μY).real {q : ℝ × ℝ | q.1 ≤ q.2}

lemma truncationProb_def (μX μY : Measure ℝ) :
    truncationProb μX μY = (μX.prod μY).real {q : ℝ × ℝ | q.1 ≤ q.2} := by rfl

/-- Marginal cumulative distribution function $F(x) := p^{-1} \int_{(0, x]} \overline{\mathbf{G}}(z)
\, d\mathbf{F}(z)$ of the observed variable $X$. -/
noncomputable def observedXCdf (μX μY : Measure ℝ) (x : ℝ) : ℝ :=
  (truncationProb μX μY)⁻¹ * ∫ z in Ioc (0 : ℝ) x, survivalFun (cdf μY) z ∂μX

@[simp]
lemma observedXCdf_apply (μX μY : Measure ℝ) (x : ℝ) :
    observedXCdf μX μY x =
      (truncationProb μX μY)⁻¹ * ∫ z in Ioc (0 : ℝ) x, survivalFun (cdf μY) z ∂μX := by rfl

/-- Marginal cumulative distribution function $G(y) := p^{-1} \int_{(0, y]} \mathbf{F}(z) \,
d\mathbf{G}(z)$ of the observed truncation variable $Y$. -/
noncomputable def observedYCdf (μX μY : Measure ℝ) (y : ℝ) : ℝ :=
  (truncationProb μX μY)⁻¹ * ∫ z in Ioc (0 : ℝ) y, cdf μX z ∂μY

@[simp]
lemma observedYCdf_apply (μX μY : Measure ℝ) (y : ℝ) :
    observedYCdf μX μY y =
      (truncationProb μX μY)⁻¹ * ∫ z in Ioc (0 : ℝ) y, cdf μX z ∂μY := by rfl

/-- Marginal survival function $\overline{F}(x) = p^{-1} \int_{(x, \infty)} \overline{\mathbf{G}}(z)
\, d\mathbf{F}(z)$ of the observed variable $X$. -/
noncomputable def observedXSurvival (μX μY : Measure ℝ) (x : ℝ) : ℝ :=
  (truncationProb μX μY)⁻¹ * ∫ z in Ioi x, survivalFun (cdf μY) z ∂μX

@[simp]
lemma observedXSurvival_apply (μX μY : Measure ℝ) (x : ℝ) :
    observedXSurvival μX μY x =
      (truncationProb μX μY)⁻¹ * ∫ z in Ioi x, survivalFun (cdf μY) z ∂μX := by rfl

/-- Marginal survival function $\overline{G}(y) = p^{-1} \int_{(y, \infty)} \mathbf{F}(z) \,
d\mathbf{G}(z)$ of the observed truncation variable $Y$. -/
noncomputable def observedYSurvival (μX μY : Measure ℝ) (y : ℝ) : ℝ :=
  (truncationProb μX μY)⁻¹ * ∫ z in Ioi y, cdf μX z ∂μY

@[simp]
lemma observedYSurvival_apply (μX μY : Measure ℝ) (y : ℝ) :
    observedYSurvival μX μY y =
      (truncationProb μX μY)⁻¹ * ∫ z in Ioi y, cdf μX z ∂μY := by rfl

/-- Risk-set probability $C(z) := F(z) - G(z) = \mathbf{P}(X \le z \le Y)$ at continuity points
of $G$. -/
def riskSetProb (F G : ℝ → ℝ) (z : ℝ) : ℝ :=
  F z - G z

@[simp]
lemma riskSetProb_apply (F G : ℝ → ℝ) (z : ℝ) : riskSetProb F G z = F z - G z := by rfl

/-- Reverse cumulative hazard function $\Lambda(x) := \int_{(x, \infty)} C(z)^{-1} \, dF(z)$
associated with an observed law $\mu_F$ and risk-set function $C$. -/
noncomputable def cumHazard (μF : Measure ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in Ioi x, (C z)⁻¹ ∂μF

@[simp]
lemma cumHazard_apply (μF : Measure ℝ) (C : ℝ → ℝ) (x : ℝ) :
    cumHazard μF C x = ∫ z in Ioi x, (C z)⁻¹ ∂μF := by rfl

/-- Empirical cumulative distribution function $F_n(x) := n^{-1} \sum_{i=1}^n \mathbf{1}(X_i \le x)$
for a sample sequence $X$. -/
noncomputable def empiricalCdf {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ x then (1 : ℝ) else 0

@[simp]
lemma empiricalCdf_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    empiricalCdf X n x ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ x then (1 : ℝ) else 0 := by rfl

/-- Empirical risk-set function $C_n(x) := n^{-1} \sum_{i=1}^n \mathbf{1}(X_i \le x \le Y_i)$ for
an observed truncated sample $(X_i, Y_i)_{1 \le i \le n}$. -/
noncomputable def empiricalRiskSet {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ x ∧ x ≤ Y i ω then (1 : ℝ) else 0

@[simp]
lemma empiricalRiskSet_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    empiricalRiskSet X Y n x ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ x ∧ x ≤ Y i ω then (1 : ℝ) else 0 := by rfl

/-- Woodroofe's product-limit estimator
$\mathbf{F}_n(x) := \prod_{i : X_i > x} \exp(-(n C_n(X_i))^{-1})$ of the underlying distribution
function $\mathbf{F}$. -/
noncomputable def productLimitEst {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range n with x < X i ω,
    Real.exp (-((n : ℝ) * empiricalRiskSet X Y n (X i ω) ω)⁻¹)

@[simp]
lemma productLimitEst_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    productLimitEst X Y n x ω =
      ∏ i ∈ Finset.range n with x < X i ω,
        Real.exp (-((n : ℝ) * empiricalRiskSet X Y n (X i ω) ω)⁻¹) := by rfl

/-- The $(j+1)$-th order statistic $X_{j+1:n}$ ($0 \le j < n$) of the first $n$ observations
$X_0, \dots, X_{n-1}$. -/
noncomputable def orderedSample {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (j : Fin n) (ω : Ω) : ℝ :=
  TauCeti.orderStatistic j (fun i : Fin n ↦ X i.val ω)

@[simp]
lemma orderedSample_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (j : Fin n) (ω : Ω) :
    orderedSample X n j ω = TauCeti.orderStatistic j (fun i : Fin n ↦ X i.val ω) := by rfl

/-- Tail product-limit process
$\mathbf{D}_n(x) := \sqrt{k}\bigl(\overline{\mathbf{F}}_n(x X_{n-k:n}) /
\overline{\mathbf{F}}_n(X_{n-k:n}) - x^{-1/\gamma_1}\bigr)$ for $x > 0$ and $k < n$. -/
noncomputable def tailProductLimitProcess {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (hk : k < n)
    (γ₁ x : ℝ) (ω : Ω) : ℝ :=
  let thresh := orderedSample X n ⟨n - 1 - k, by omega⟩ ω
  let fBar := survivalFun (fun z ↦ productLimitEst X Y n z ω)
  Real.sqrt k * (fBar (x * thresh) / fBar thresh - x ^ (-γ₁⁻¹))

@[simp]
lemma tailProductLimitProcess_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (hk : k < n)
    (γ₁ x : ℝ) (ω : Ω) :
    tailProductLimitProcess X Y n k hk γ₁ x ω =
      Real.sqrt k *
        (survivalFun (fun z ↦ productLimitEst X Y n z ω)
            (x * orderedSample X n ⟨n - 1 - k, by omega⟩ ω) /
          survivalFun (fun z ↦ productLimitEst X Y n z ω)
            (orderedSample X n ⟨n - 1 - k, by omega⟩ ω) - x ^ (-γ₁⁻¹)) := by rfl

/-- Limiting Gaussian process $\mathbf{\Gamma}(x; \mathbf{W})$ ($x > 0$) approximating the tail
product-limit process $\mathbf{D}_n(x)$ in terms of a standard Wiener process $\mathbf{W}$. -/
noncomputable def limitingGaussianProcess {Ω : Type*} (γ₁ γ₂ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (ω : Ω) : ℝ :=
  let γ := harmonicTailIndex γ₁ γ₂
  (γ / γ₁) * x ^ (-γ₁⁻¹) *
      (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹))) ω - W 1 ω) +
    (γ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
      ∫ s in Ioc (0 : ℝ) 1,
        s ^ (-γ / γ₂ - 1) *
          (x ^ γ⁻¹ * W (Real.toNNReal (x ^ (-γ⁻¹) * s)) ω - W (Real.toNNReal s) ω)

@[simp]
lemma limitingGaussianProcess_apply {Ω : Type*} (γ₁ γ₂ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) :
    limitingGaussianProcess γ₁ γ₂ W x ω =
      (harmonicTailIndex γ₁ γ₂ / γ₁) * x ^ (-γ₁⁻¹) *
          (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
            W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹))) ω - W 1 ω) +
        (harmonicTailIndex γ₁ γ₂ / (γ₁ + γ₂)) * x ^ (-γ₁⁻¹) *
          ∫ s in Ioc (0 : ℝ) 1,
            s ^ (-harmonicTailIndex γ₁ γ₂ / γ₂ - 1) *
              (x ^ (harmonicTailIndex γ₁ γ₂)⁻¹ *
                W (Real.toNNReal (x ^ (-(harmonicTailIndex γ₁ γ₂)⁻¹) * s)) ω -
                W (Real.toNNReal s) ω) := by rfl

/-- Hill-type estimator $\widehat{\gamma}_1$ of the extreme value index $\gamma_1$ under random
right-truncation based on the top $k$ upper order statistics ($k < n$). -/
noncomputable def truncatedHillEstimator {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (hk : k < n)
    (ω : Ω) : ℝ :=
  let thresh := orderedSample X n ⟨n - 1 - k, by omega⟩ ω
  let w : Fin k → ℝ := fun i ↦
    let xTop := orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω
    productLimitEst X Y n xTop ω / empiricalRiskSet X Y n xTop ω
  (∑ i : Fin k, w i)⁻¹ *
    ∑ i : Fin k,
      w i * Real.log (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω / thresh)

@[simp]
lemma truncatedHillEstimator_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n k : ℕ) (hk : k < n)
    (ω : Ω) :
    truncatedHillEstimator X Y n k hk ω =
      (∑ i : Fin k,
        productLimitEst X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
          empiricalRiskSet X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω)⁻¹ *
        ∑ i : Fin k,
          (productLimitEst X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
              empiricalRiskSet X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω) *
            Real.log
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω /
                orderedSample X n ⟨n - 1 - k, by omega⟩ ω) := by rfl

/-- Asymptotic variance $\sigma^2 := \gamma^2 (1 + \gamma_1/\gamma_2)(1 + (\gamma_1/\gamma_2)^2) /
(1 - \gamma_1/\gamma_2)^3$ of $\sqrt{k}(\widehat{\gamma}_1 - \gamma_1)$. -/
noncomputable def asymptoticVariance (γ₁ γ₂ : ℝ) : ℝ :=
  (harmonicTailIndex γ₁ γ₂) ^ 2 * (1 + γ₁ / γ₂) * (1 + (γ₁ / γ₂) ^ 2) /
    (1 - γ₁ / γ₂) ^ 3

@[simp]
lemma asymptoticVariance_apply (γ₁ γ₂ : ℝ) :
    asymptoticVariance γ₁ γ₂ =
      (harmonicTailIndex γ₁ γ₂) ^ 2 * (1 + γ₁ / γ₂) * (1 + (γ₁ / γ₂) ^ 2) /
        (1 - γ₁ / γ₂) ^ 3 := by rfl

/-- Burr probability measure on $\mathbb{R}$ with parameters $\delta, \gamma > 0$, supported on
$(0, \infty)$ with density $(1 / \gamma) x^{1/\delta - 1} (1 + x^{1/\delta})^{-\delta/\gamma - 1}$
and survival function $\overline{F}(x) = (1 + x^{1/\delta})^{-\delta/\gamma}$ for $x \ge 0$. -/
noncomputable def burrMeasure (δ γ : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦
    if 0 < x then
      ENNReal.ofReal ((1 / γ) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ - 1))
    else 0

lemma burrMeasure_def (δ γ : ℝ) :
    burrMeasure δ γ =
      volume.withDensity fun x : ℝ ↦
        if 0 < x then
          ENNReal.ofReal ((1 / γ) * x ^ (1 / δ - 1) * (1 + x ^ (1 / δ)) ^ (-δ / γ - 1))
        else 0 := by rfl

end Papers.arxiv_1507_01548
