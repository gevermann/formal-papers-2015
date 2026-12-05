# Four Variants of the Fourier-Analytic Transference Principle

Formalization in Lean 4 of Sean Prendiville's survey note *Four variants of the Fourier-analytic transference principle* (`arXiv:1509.09200v1`).

## Source & Attribution

- **Title**: *Four variants of the Fourier-analytic transference principle*
- **Author(s)**: Sean Prendiville
- **Copyright**: Copyright © 2015 Sean Prendiville (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1509.09200 (`arXiv:1509.09200v1`); arXiv math.NT (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, corollaries, and appendices in `BoundedApproximation.tex` (`arXiv:1509.09200v1`) are formalized under `namespace Papers.arxiv_1509_09200` and exported from [`Papers/arxiv_1509_09200.lean`](Papers/arxiv_1509_09200/).

- **Repaired source statements**: Two literal formulations in `arXiv:1509.09200v1` (Section 4 Lemma 4.1's exponent on `C` for `0 < C < δ/2`, and Appendix B Definition B.1's `i = 1` starting index) and Appendix D Lemma D.1 (`ε^{-2/3}` degree and height bounds, which supply the `exp(C ε^{-2/3})` `ℓ¹` polynomial-approximation step in Section 5's proof of Theorem 5.1) are disproved by compiling counterexamples; `exists_posPart_approx` establishes the sharp `ε⁻¹` polynomial approximation and `hahnBanachBoundedApprox` proves Theorem 5.1 at the resulting repaired exponent `-1`. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Fourier.lean`](Papers/arxiv_1509_09200/Fourier.lean) | Sections 1.2–1.3, 2 | Discrete intervals `[N]`, Fourier transforms on `AddCircle (1 : ℝ)`, `L^\infty` Fourier norm, convolution, inversion, Parseval, linear-equation orthogonality |
| [`Majorant.lean`](Papers/arxiv_1509_09200/Majorant.lean) | Sections 1.2, 2, 3, 4 | Majorants (`IsMajorantSeq`, `IsMajorant`), Fourier decay, restriction, 2-point and `k`-point correlations, `L^2`/`L^\infty`-boundedness |
| [`LargeSpectrumBohr.lean`](Papers/arxiv_1509_09200/LargeSpectrumBohr.lean) | Appendix A, Sections 2–4 | `largeSpectrum`, `haarAddCircle_real_largeSpectrum_le` (`Lemma A.1`), `bohrSet`, `card_bohrSet_ge` (`Lemma A.2`), Bohr-average Fourier approximation |
| [`LinearEqTransfer.lean`](Papers/arxiv_1509_09200/LinearEqTransfer.lean) | Sections 1.2, 4 | `l2_heavy_subset_extraction`, `lk_heavy_subset_extraction`, `not_lk_heavy_subset_literal_formula`, `varnavides_linEq_intervalIcc`, full-generality `l2_suffices`/`lk_suffices`, `l2_suffices_bloom`, `lk_suffices_bloom`, `s = 1, 2` transfers |
| [`GreenApprox.lean`](Papers/arxiv_1509_09200/GreenApprox.lean) | Section 2 | `greenBoundedApprox` (`Theorem 2.1`, truncated double Bohr convolution with Fejér-tent boundary tail bound) |
| [`HelfgottDeRotonNaslund.lean`](Papers/arxiv_1509_09200/HelfgottDeRotonNaslund.lean) | Sections 3, 4 | `helfgottDeRotonBoundedApprox` (`Theorem 3.1`), `naslundBoundedApprox` (`Theorem 4.1`) |
| [`SupportingHyperplane.lean`](Papers/arxiv_1509_09200/SupportingHyperplane.lean) | Appendix B | Affine independence (`IsAffinelyDependent`), open simplices, convex interior closure, real/complex supporting hyperplanes |
| [`Minimax.lean`](Papers/arxiv_1509_09200/Minimax.lean) | Appendix C | `exists_dotProduct_le_of_convexHull` (`Proposition C.1`), `exists_re_stdInner_le_of_convexHull` (`Corollary C.2`) |
| [`WeierstrassUpper.lean`](Papers/arxiv_1509_09200/WeierstrassUpper.lean) | Appendix D | `posPart`, `polyHeight`, `l1CoeffNorm`, `exists_posPart_approx` (sharp `ε⁻¹` Chebyshev approximation) |
| [`WeierstrassLower.lean`](Papers/arxiv_1509_09200/WeierstrassLower.lean) | Appendix D | `one_div_le_natDegree_add_one_of_approx_posPart` and `-2/3` refutations via Fejér kernels |
| [`DualNormHahnBanach.lean`](Papers/arxiv_1509_09200/DualNormHahnBanach.lean) | Section 5 | Dual Fourier norm (`Lemma 5.1 (i)–(iv)`), `hahnBanachBoundedApprox` (`Theorem 5.1`), `joint_witness_all_theorems` |

## Formalization Notes

All references below are to `BoundedApproximation.tex` (`arXiv:1509.09200v1`, Sean Prendiville, *Four variants of the Fourier-analytic transference principle*).

### 1. Section 4, Lemma 4.1 (lines 493 and 505): Exponent on $C$ for $0 < C < \delta/2$

- **Compiled statement**: Lemma 4.1 states that for any $\delta > 0$, any constant $C$, and any $k \ge 2$, a nonnegative function $g$ supported on $[N]$ with $\sum_n g(n)^k \le CN$ and $\sum_n g(n) \ge \delta N$ yields a level set $B = \{x \in [N] : g(x) \ge \delta / 2\}$ satisfying
  $$|B| \ge \left(\frac{\delta}{2C}\right)^{1 + \frac{1}{k-1}} N$$
  and consequently $c(\delta, C, k) = (\delta/2)^s c((\delta/(2C))^{1 + 1/(k-1)})$.
- **Discrepancy**: In the Hölder step $\frac{\delta}{2} N \le |B|^{1 - 1/k} (CN)^{1/k}$, raising both sides to $\frac{k}{k-1} = 1 + \frac{1}{k-1}$ and dividing by $(CN)^{1/(k-1)}$ gives exponent $\frac{1}{k-1}$ on $C$, not $1 + \frac{1}{k-1}$:
  $$|B| \ge \left(\frac{\delta}{2}\right)^{1 + \frac{1}{k-1}} C^{-\frac{1}{k-1}} N.$$
  When $C \ge 1$, the paper's bound holds since $C^{-(1 + 1/(k-1))} \le C^{-1/(k-1)}$. However, when $0 < C < \delta/2$, one has $\delta/(2C) > 1$, so the literal formula demands $|B| > N$, which is impossible for $B \subseteq [N]$.
- **Compiling counterexample**: `Papers.arxiv_1509_09200.not_lk_heavy_subset_literal_formula` in [`LinearEqTransfer.lean`](Papers/arxiv_1509_09200/LinearEqTransfer.lean) constructs $N = 1$, $k = 2$, $\delta = 1/4$, $C = 1/16$, and $g = \frac{1}{4} 1_{[1]}$, proving that all standing hypotheses of Lemma 4.1 hold while $|B| = 1 < 4 = (\delta / (2C))^{1 + 1/(2-1)} \cdot 1$.
- **Formalized repair**: `lk_heavy_subset_extraction` proves the sharp bound $(\delta/2)^{1 + 1/(k-1)} C^{-1/(k-1)} N \le |B|$ unconditionally for all $C > 0$ (`lk_heavy_subset_extraction_of_one_le` deduces the literal $C$-power when $1 \le C$), `lk_suffices` and `lk_suffices_of_pos` establish the full-generality $L^k$ linear-equation transfer under standard Lean axioms for all zero-sum equations and all $C \in \mathbb{R}$, and `lk_suffices_bloom_formula` / `lk_suffices_bloom` establish the explicit Bloom-constant transfer for $s \ge 5$ unconditionally for all $C > 0$.

### 2. Appendix B, Definition B.1 (lines 862–866): Summation Starting Index in Affine Dependence

- **Compiled statement**: Definition B.1 writes that $x_0, x_1, \dots, x_k \in \mathbb{R}^n$ are affinely dependent if there exist $\lambda_i \in \mathbb{R}$ not all zero such that
  $$\sum_{i=1}^k \lambda_i x_i = 0 \quad \text{and} \quad \sum_{i=1}^k \lambda_i = 0,$$
  followed immediately by the assertion: "Equivalently, the differences $x_1 - x_0, \dots, x_k - x_0$ are linearly dependent."
- **Discrepancy**: Starting the sums at $i = 1$ rather than $i = 0$ omits $\lambda_0$ and breaks the stated equivalence for $k = 1$ (and whenever $x_0$ participates nontrivially in an affine relation): for $k = 1$ and $x_0 = x_1 \in \mathbb{R}^n$, the difference $x_1 - x_0 = 0$ is linearly dependent, whereas $\lambda_1 = 0$ precludes any nonzero $\lambda_1$.
- **Compiling counterexample**: `Papers.arxiv_1509_09200.not_equiv_affinelyDependent_from_one_zero` and `Papers.arxiv_1509_09200.exists_not_equiv_affinelyDependent_from_one` in [`SupportingHyperplane.lean`](Papers/arxiv_1509_09200/SupportingHyperplane.lean) exhibit $x_0 = x_1 = 0 \in \mathbb{R}^n$ where the two conditions differ.
- **Formalized repair**: `IsAffinelyDependent` sums over $i = 0, \dots, k$, restoring the stated equivalence in `isAffinelyDependent_iff_not_linearIndependent_sub` and `isAffinelyIndependent_iff_affineIndependent`.

### 3. Appendix D, Lemma D.1 (lines 1199–1235) and Section 5, Theorem 5.1 (line 604): Exponent $-2/3$ vs. $-1$

- **Compiled statement**: Lemma D.1 states that for every $\varepsilon \in (0, 1)$, there exists a real polynomial $P$ of degree at most $C \varepsilon^{-2/3}$ and coefficient height at most $\exp(C \varepsilon^{-2/3})$ satisfying $\sup_{|x| \le 1} |P(x) - x_+| \le \varepsilon$. Theorem 5.1 applies Lemma D.1 to conclude $\|\hat{f} - \hat{g}\|_\infty \ll \log(1/\theta)^{-3/2} N$.
- **Discrepancy**: In the proof of Lemma D.1, the binomial series $(1 - t)^{1/2} = 1 - \sum_{n=1}^\infty c_n t^n$ with $c_n \asymp n^{-3/2}$ is truncated at order $N$ with remainder written as $O(c_{N+1}) = O(N^{-3/2})$. Because all terms $c_n t^n$ are positive on $(0, 1]$, the tail at $t = 1$ (corresponding to $x = 0$) is $\sum_{n > N} c_n \asymp N^{-1/2}$ rather than $N^{-3/2}$. Testing against a frequency-shifted Fejér kernel shows that any polynomial approximating $x_+$ uniformly within $\varepsilon$ on $[-1, 1]$ must satisfy $\deg P + 1 \ge (64 \pi \varepsilon)^{-1}$, ruling out both degree $O(\varepsilon^{-2/3})$ and $\ell^1$ coefficient norm $\exp(O(\varepsilon^{-2/3}))$ (invalidating the polynomial-approximation step in Section 5's proof of Theorem 5.1).
- **Compiling counterexamples**: In [`WeierstrassLower.lean`](Papers/arxiv_1509_09200/WeierstrassLower.lean), `one_div_le_natDegree_add_one_of_approx_posPart` proves $(64 \pi \varepsilon)^{-1} \le \deg P + 1$ for any polynomial uniformly $\varepsilon$-close to $x_+$ on $[-1, 1]$, `not_exists_posPart_approx_two_thirds` refutes Lemma D.1's degree bound $C \varepsilon^{-2/3}$, and `not_exists_l1CoeffNorm_posPart_approx_two_thirds` refutes the $\ell^1$ coefficient-norm bound $\exp(C \varepsilon^{-2/3})$ (the step invoked in Section 5's proof; Theorem 5.1's Fourier bound itself is not refuted by these counterexamples).
- **Formalized repair**: `exists_posPart_approx` in [`WeierstrassUpper.lean`](Papers/arxiv_1509_09200/WeierstrassUpper.lean) establishes the sharp $\varepsilon^{-1}$ polynomial approximation of $x_+$ on $[-1, 1]$ via even Chebyshev expansions (degree $\le 10 \varepsilon^{-1}$, height and $\ell^1$ coefficient norm $\le \exp(10 \varepsilon^{-1})$), and `hahnBanachBoundedApprox` in [`DualNormHahnBanach.lean`](Papers/arxiv_1509_09200/DualNormHahnBanach.lean) proves Theorem 5.1 with the resulting repaired bound $\|\hat{f} - \hat{g}\|_\infty \le C (\log \theta^{-1})^{-1} N$.

### 4. Minor Proof-Level Adjustments (No Statement Change)

- **Section 2, Theorem 2.1 (line 305)**: The paper defines $g := f * \sigma * \sigma$, whose support lies in $[1 - 2M, N + 2M]$ ($M = \lfloor \varepsilon N \rfloor$) rather than $[N]$, while Theorem 2.1 states $0 \le g \ll 1_{[N]}$. [`GreenApprox.lean`](Papers/arxiv_1509_09200/GreenApprox.lean) preserves the theorem statement verbatim by truncating $f * \sigma * \sigma$ to $[N]$ and bounding the boundary tail by $18\varepsilon N + 4\theta N$ using shifted discrete Fejér tent kernels.
- **Section 5, Theorem 5.1 (line 753 vs. line 713)**: Under $\sum_n \nu(n) \le 2N$, one has $\|\nu - 1_{[N]}\|_1 \le \|\nu\|_1 + \|1_{[N]}\|_1 \le 3N$ rather than $2N$, so [`DualNormHahnBanach.lean`](Papers/arxiv_1509_09200/DualNormHahnBanach.lean) takes polynomial approximation error $\varepsilon / 6$ instead of $\varepsilon / 4$ so that $\|\nu - 1_{[N]}\|_1 (\varepsilon / 6) \le \frac{1}{2} \varepsilon N$.
