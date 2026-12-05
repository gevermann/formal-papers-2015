# Tail Product-Limit Process for Truncated Data with Application to Extreme Value Index Estimation

Formalization in Lean 4 of Souad Benchaira, Djamel Meraghni, and Abdelhakim Necir,
*Tail product-limit process for truncated data with application to extreme value index estimation*
(`arXiv:1507.01548v1`).

## Overview

The paper studies random right-truncation where independent heavy-tailed variables $(\mathbf{X},
\mathbf{Y})$ with survival functions $\overline{\mathbf{F}} = 1 - \mathbf{F}$ and
$\overline{\mathbf{G}} = 1 - \mathbf{G}$ of tail indices $\gamma_1, \gamma_2 > 0$ ($\gamma_1 <
\gamma_2$) are observed only when $\mathbf{X} \le \mathbf{Y}$ (with observation probability $p =
\mathbf{P}(\mathbf{X} \le \mathbf{Y}) > 0$). Using Woodroofe's product-limit estimator $\mathbf{F}_n$
and an intermediate order sequence $1 < k_n < n$ ($k_n \to \infty$, $k_n / n \to 0$), the authors
introduce the tail product-limit process $\mathbf{D}_n(x)$ and a Hill-type estimator
$\widehat{\gamma}_1$ for $\gamma_1$.

While the literal fixed-probability-space single-Wiener-process representation claimed in
**Theorem 2.1** and **Theorem 3.1, Part 2** fails on canonical i.i.d. product spaces by
Hewitt–Savage exchangeability, all sound definitions, model identities, **Appendix Lemmas 6.1–6.2**,
**Remarks 2.1, 3.1, and 3.2**, the weak consistency of $\widehat{\gamma}_1$ (**Theorem 3.1,
Part 1**, `Papers.arxiv_1507_01548.theorem2_part1_consistency`), and its asymptotic normality
$\sqrt{k_n}(\widehat{\gamma}_1 - \gamma_1) \xrightarrow{\mathcal{D}} \mathcal{N}(\lambda / (1 -
\tau_1), \sigma^2)$ (**Corollary 3.1**, `Papers.arxiv_1507_01548.cor1_asymptoticNormality`, proved
directly via conditional order-statistic disintegration and Lyapunov/Pólya–Slutsky convergence) hold
unconditionally and are proved in full under standard Lean axioms.

## Refuted Key Results

- **Theorem 2.1 (`main.tex:322-357`, `arXiv:1507.01548v1`)** — Formally refuted
  by `Papers.arxiv_1507_01548.theorem1_disproof` (with standing-hypothesis non-vacuity witness
  `Papers.arxiv_1507_01548.standingHypotheses_nonvacuous_sample`). The theorem asserts that on the
  original probability space $(\Omega, \mathcal{A}, \mathbf{P})$ carrying the i.i.d. truncated
  sample $(X_i, Y_i)_{i \ge 1}$, there exists a standard Brownian motion $\mathbf{W}$ on $(\Omega,
  \mathcal{A}, \mathbf{P})$ such that $\sup_{x \ge x_0} x^{(1/2 - \xi)/\gamma - 1/\gamma_2}
  |\mathbf{D}_n(x) - \mathbf{\Gamma}(x; \mathbf{W}) - x^{-1/\gamma_1} \frac{x^{\tau_1/\gamma_1} -
  1}{\gamma_1 \tau_1} \sqrt{k_n} \mathbf{A}_0(n/k_n)| \xrightarrow{\mathbf{P}} 0$. On the
  canonical i.i.d. infinite-product space of Burr Type XII distributions (`δ = 1`, `γ₁ = 1`,
  `γ₂ = 4`, `k(n) = ⌊n^(1/3)⌋`), $\mathbf{D}_n(2)$ is invariant under all finite permutations
  fixing coordinates $\ge n$, so any limit in probability must be measurable with respect to the
  exchangeable $\sigma$-algebra and hence almost surely constant by the Hewitt–Savage zero–one law,
  contradicting `Papers.arxiv_1507_01548.not_ae_const_limitingGaussianProcess_of_one_lt`.
  - Dependent downstream results: zero claims are omitted because of the refuted Theorem 2.1 — the
    distributional asymptotic normality result in **Corollary 3.1** (`main.tex:451-467`),
    whose informal derivation in `main.tex:1411-1451` invoked Theorem 3.1 Part 2 (and hence
    Theorem 2.1), is proved unconditionally in `Papers.arxiv_1507_01548.cor1_asymptoticNormality`
    without any fixed-space Brownian representation.

- **Theorem 3.1, Part 2 (`main.tex:437-449`, `arXiv:1507.01548v1`)** — Formally
  refuted by `Papers.arxiv_1507_01548.theorem2_part2_disproof` (with standing-hypothesis
  non-vacuity witness `Papers.arxiv_1507_01548.standingHypotheses_nonvacuous_sample`). The second
  assertion of Theorem 3.1 claims that on the sample probability space $(\Omega, \mathcal{A},
  \mathbf{P})$ there exists a standard Brownian motion $\mathbf{W}$ such that
  $\sqrt{k_n}(\widehat{\gamma}_1 - \gamma_1) = \frac{\sqrt{k_n}\mathbf{A}_0(n/k_n)}{1 - \tau_1} -
  \gamma \mathbf{W}(1) + \frac{\gamma}{\gamma_1 + \gamma_2} \int_0^1 (\gamma_2 - \gamma_1 - \gamma
  \log s) s^{-\gamma/\gamma_2 - 1} \mathbf{W}(s)\,ds + o_{\mathbf{P}}(1)$. Because
  $\widehat{\gamma}_1$ is symmetric in the first $n$ observations $(X_0, \dots, X_{n-1})$ and
  $(Y_0, \dots, Y_{n-1})$, any in-probability limit on the canonical Burr product space is almost
  surely constant by Hewitt–Savage, contradicting
  `Papers.arxiv_1507_01548.not_ae_const_limitingGaussianTarget`.
  - Dependent downstream results: zero claims are omitted because of the refuted Theorem 3.1,
    Part 2 — the informal proof of **Corollary 3.1** (`main.tex:1411-1451`) routed through
    Theorem 3.1 Part 2, and `Papers.arxiv_1507_01548.cor1_asymptoticNormality` establishes
    Corollary 3.1 directly under standard Lean axioms.

## Formalization Notes

1. **Fixed-probability-space representation in Theorem 2.1 (`main.tex:322-357`) and Theorem 3.1,
   Part 2 (`main.tex:437-449`) (`arXiv:1507.01548v1`)**:
   In `main.tex:328-331` and `main.tex:592-598`, the paper invokes Einmahl, de Haan, and Li (2006) to
   claim a weighted approximation $\sup_{0 < s \le 1} s^{-\eta} |\alpha_n(s) - \mathbf{W}(s)|
   \xrightarrow{\mathbf{P}} 0$ by a *single* standard Wiener process $\mathbf{W}$ defined on the
   original data probability space $(\Omega, \mathcal{A}, \mathbf{P})$. Standard extreme-value-theory
   versions of such weighted approximations avoid this fixed-space obstacle by working on a
   Skorokhod triangular array (allowing the probability space to vary with $n$) or by using a
   sequence of Wiener processes $\mathbf{W}_n$ (as the paper itself mentions in Section 5.1).
   On any canonical i.i.d. infinite-product probability space
   $\Omega = \prod_{i \in \mathbb{N}} \Omega_0$ carrying an i.i.d. truncated sample
   $(X_i, Y_i)_{i \ge 0}$, both $\mathbf{D}_n(x)$ and $\widehat{\gamma}_1$ depend symmetrically on
   $(X_0, \dots, X_{n-1})$ and $(Y_0, \dots, Y_{n-1})$. Consequently, if $Z_n \to Z$ in probability
   for any sequence of statistics $Z_n$ invariant under finite permutations fixing coordinates
   $\ge n$, extracting an almost-surely convergent subsequence shows $Z$ is measurable with respect
   to the exchangeable $\sigma$-algebra and therefore almost surely constant by the Hewitt–Savage
   zero–one law. By contrast, `limitingGaussianProcess γ₁ γ₂ W x` (for $x > 1$) and
   `limitingGaussianTarget γ₁ γ₂ W` have strictly positive variances for every standard Brownian
   motion $W$ (`not_ae_const_limitingGaussianProcess_of_one_lt` and
   `not_ae_const_limitingGaussianTarget`). This yields formal refutations
   `Papers.arxiv_1507_01548.theorem1_disproof` and
   `Papers.arxiv_1507_01548.theorem2_part2_disproof` under all standing and local hypotheses,
   accompanied by `Papers.arxiv_1507_01548.standingHypotheses_nonvacuous_sample`.

2. **Minor typographical subscript in the bias denominator (`main.tex:1404, 1416, 1431`,
   `arXiv:1507.01548v1`)**:
   In the proof of **Theorem 3.1** (`main.tex:1404`) and the proof of **Corollary 3.1**
   (`main.tex:1416, 1431`), the bias denominator is printed as $1 - \tau$ without a subscript,
   whereas **Theorem 3.1** (`main.tex:442`) and **Corollary 3.1** (`main.tex:457`) write
   $1 - \tau_1$. In `Papers.arxiv_1507_01548.cor1_asymptoticNormality`, the asymptotic mean is
   formalized with the exact parameter $\lambda / (1 - \tau_1)$ stated in Corollary 3.1
   (`main.tex:457`).

## Modules

- `Papers/arxiv_1507_01548.lean`: Top-level umbrella re-exporting all modules in `Papers.arxiv_1507_01548`.
- `Papers/arxiv_1507_01548/Defs.lean`: Core definitions (`survivalFun`, `tailQuantile`, `harmonicTailIndex`, `truncationProb`, `observedXCdf`, `observedYCdf`, `observedXSurvival`, `observedYSurvival`, `riskSetProb`, `cumHazard`, `empiricalCdf`, `empiricalRiskSet`, `productLimitEst`, `orderedSample`, `tailProductLimitProcess`, `limitingGaussianProcess`, `truncatedHillEstimator`, `asymptoticVariance`, `burrMeasure`).
- `Papers/arxiv_1507_01548/Model.lean`: Random right-truncation model, hazard identities (observed survival formulas, risk-set identity, reverse cumulative hazard, and differential relation), empirical risk-set positivity, and Remarks 2.1, 3.1, and 3.2 (`main.tex:359-373, 427-431, 469-477`).
- `Papers/arxiv_1507_01548/BurrModel.lean`: Burr Type XII distribution properties (`main.tex:484-494`) and standing-hypothesis non-vacuity (`standingHypotheses_nonvacuous`).
- `Papers/arxiv_1507_01548/TailAsymptotics.lean`: Second-order tail transfer, observed survival regular variation, Appendix Lemma 6.1 (`main.tex:1626-1666`), Appendix Lemma 6.2 (`main.tex:1668-1787`), and the uniform hazard-risk product limit.
- `Papers/arxiv_1507_01548/LimitingGaussian.lean`: Limiting Gaussian target functional, integral representation (`main.tex:1386-1391`), variance computation (`main.tex:1433-1449`), and non-constancy.
- `Papers/arxiv_1507_01548/Disproof.lean`: Canonical i.i.d. product-space non-vacuity (`standingHypotheses_nonvacuous_sample`) and standard-Lean-axioms refutations `theorem1_disproof` and `theorem2_part2_disproof`.
- `Papers/arxiv_1507_01548/EmpiricalRisk.lean`: Sample regularity, `hillNum`/`hillDenom` decomposition, Radon–Nikodym tail identities, and uniform convergence of $C_n$ and $\mathbf{F}_n$.
- `Papers/arxiv_1507_01548/Consistency.lean`: Weak consistency of $\widehat{\gamma}_1$ (`theorem2_part1_consistency`, Theorem 3.1 Part 1 at `main.tex:433-436`).
- `Papers/arxiv_1507_01548/InfluenceAsymptotics.lean`: Influence-function moments, bias convergence to $\lambda / (1 - \tau_1)$, variance convergence to $\sigma^2$, and $(2 + \delta)$-Lyapunov bound.
- `Papers/arxiv_1507_01548/RemainderBounds.lean`: Weak convergence of the normalized denominator to $1$ and vanishing in probability of the $\sqrt{k_n}$-scaled linear approximation remainder.
- `Papers/arxiv_1507_01548/ThresholdShift.lean`: Conditional order-statistic disintegration and uniform Kolmogorov convergence over shrinking threshold brackets.
- `Papers/arxiv_1507_01548/Normality.lean`: Asymptotic normality of $\widehat{\gamma}_1$ (`cor1_asymptoticNormality`, Corollary 3.1 at `main.tex:451-467`).
- `PaperLib/Analysis/Asymptotics/SecondOrderVariation.lean`: Paper-independent library module for de Haan–Stadtmüller second-order regular variation, Hua–Joe power-law equivalence, and de Haan–Ferreira uniform bounds.

## Source & Attribution

- **Title**: *Tail product-limit process for truncated data with application to extreme value index estimation*
- **Author(s)**: Souad Benchaira, Djamel Meraghni, Abdelhakim Necir
- **Copyright**: Copyright © 2015 Souad Benchaira, Djamel Meraghni, Abdelhakim Necir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.01548 (`arXiv:1507.01548v1`); arXiv math.ST (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
