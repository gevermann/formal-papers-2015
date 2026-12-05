# Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions

Formalization in Lean 4 of Insu Han, Dmitry Malioutov, and Jinwoo Shin, *"Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions"* (`arXiv:1503.06394v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `LogDet_arxiv.tex` of Insu Han, Dmitry Malioutov, and Jinwoo Shin, *"Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions"* (`arXiv:1503.06394v1`), where theorems, lemmas, and corollaries share a single counter (Theorems 1, 2, 6, 8; Corollaries 3, 4, 5; Lemmas 7, 9) and numbered equations run from Eq. (1) through Eq. (5).

### 1. Affine Rescaling and Loop Guard in Algorithm 1 Pseudocode (Section 3.1, lines 263–281)

- **Source statement**: In Algorithm 1 (`LogDet_arxiv.tex`, lines 264 and 270–278), the pseudocode initializes $A \leftarrow I - B$, guards the loop with `if n > 1` (which also omits the $c_1$ term at $n = 1$), and iterates $\mathbf{w}_1 \leftarrow A\mathbf{v}$, $\mathbf{w}_2 \leftarrow 2 A \mathbf{w}_1 - \mathbf{w}_0$ directly on $A = I - B$. By contrast, Section 4.1 (line 509) and Section 4.3 (line 636) define $p_n(x)$ on $[\delta, 1 - \delta]$ as $(p_n \circ g^{-1})(x)$ where $g(t) = ((1 - 2\delta)t + 1)/2$ maps $[-1, 1]$ onto $[\delta, 1 - \delta]$ and $g^{-1}(y) = (2y - 1)/(1 - 2\delta)$ maps $[\delta, 1 - \delta]$ onto $[-1, 1]$.
- **Counterexample**: For $d = 1$, $B = [1/2]$ (whose eigenvalue $1/2$ lies in $[\delta, 1 - \delta] = [1/4, 3/4]$ for $\delta = 1/4$), $m = 1$, $n = 1$, and $\mathbf{v} = [1]$, the unscaled recurrence evaluates $p_1(1 - B) = c_0 + \frac{1}{2} c_1 \neq c_0 = (p_1 \circ g^{-1})(1 - B)$. Formalized in `erratum_alg1_unscaled_counterexample` (`Papers/arxiv_1503_06394/SpanningTrees.lean`).
- **Formalization**: `alg1Estimate` (`Papers/arxiv_1503_06394/Defs.lean`) evaluates the three-term Chebyshev recurrence at the rescaled matrix $g^{-1}(I - B) = -(1 - 2\delta)^{-1} I + 2(1 - 2\delta)^{-1}(I - B)$ for all $n \ge 0$, matching $(p_n \circ g^{-1})(I - B)$ (`alg1Estimate_eq_hutchinsonSampleEst`) and validating Theorem 1 (`thm_main1`).

### 2. Spanning-Tree Lower Bound in Corollary 5 (Section 3.3 & Appendix C, lines 459–472 and 826–837)

- **Source statement**: Appendix C (`LogDet_arxiv.tex`, line 830) asserts that for every simple graph $G = (V, E)$ with a universal vertex $i^*$, the number of spanning trees $\tau(G) = \det L(i^*)$ satisfies $\tau(G) > 2^{(|V|-1)(\Delta_{\mathrm{avg}}-1)/2}$, where $\Delta_{\mathrm{avg}} > 1$ is the average degree in $G$ of vertices in $V \setminus \{i^*\}$. Under this bound, Corollary 5 (Section 3.3, lines 464–465) sets $\varepsilon_0 = \varepsilon(\Delta_{\mathrm{avg}} - 1)/4$.
- **Counterexample**: The inequality does not hold in general on cyclic base graphs. Let $G' = K_{2, 20}$ on $22$ vertices and $G = \mathrm{cone}(G')$ on $|V| = 23$ vertices. Here $G'$ has $40$ edges, maximum degree $\Delta_{\max} = 21$ in $V \setminus \{i^*\}$, and average degree $\Delta_{\mathrm{avg}} = 51/11 > 1$ in $V \setminus \{i^*\}$, so $(|V| - 1)(\Delta_{\mathrm{avg}} - 1)/2 = 40$. However, the grounded Laplacian $L(i^*)$ has eigenvalues $1$, $23$, $21$, and $3$ (multiplicity $19$), so
  $$\tau(G) = \det L(i^*) = 23 \cdot 21 \cdot 3^{19} = 561{,}372{,}288{,}561 < 1{,}099{,}511{,}627{,}776 = 2^{40}.$$
  Formalized on `SimpleGraph.coneGraph kTwoTwentyGraph` in `erratum_cor_tree_cone_K_2_20_counterexample` (`Papers/arxiv_1503_06394/SpanningTrees.lean`). Asymptotically, a linear lower bound $\log \tau(G) \ge c(|V| - 1)(\Delta_{\mathrm{avg}} - 1)$ also fails on dense families such as $G' = K_d$, where $\log \tau(\mathrm{cone}(K_d)) = (d - 1)\log(d + 1) = o(d^2)$ while $(|V| - 1)(\Delta_{\mathrm{avg}} - 1)/2 = d(d - 1)/2$.
- **Formalization**: Both the acyclic case and an unconditional general-graph guarantee are formalized in `Papers/arxiv_1503_06394/MainTheorems.lean` (together with the coupled $\varepsilon_0$ validity bound from Note 5):
  1. `cor_tree_of_isAcyclic` proves the paper's exact parameter choice $\varepsilon_0 = \varepsilon(\Delta_{\mathrm{avg}} - 1)/4$ whenever $G' = G[V \setminus \{i^*\}]$ is acyclic (`two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic`).
  2. `cor_tree` proves an unconditional guarantee for arbitrary graphs $G = \mathrm{cone}(G')$ by extracting a spanning forest of $G'$, replacing $\varepsilon_0 = \varepsilon(\Delta_{\mathrm{avg}} - 1)/4$ with $\varepsilon_0 = \varepsilon(\Delta_{\mathrm{avg}} - 1)/(4(\Delta_{\max} - 1))$ (`two_pow_edgeFinset_card_div_le_card_spanningTree_coneGraph`), which increases the general sample-complexity bound $m$ by a factor of $(\Delta_{\max} - 1)^2$.

### 3. Absolute Value and Constant Factor in Theorem 8 (Section 4.2, lines 570–577)

- **Source statement**: Theorem 8 (`LogDet_arxiv.tex`, lines 570–577) states that for a positive definite or negative definite matrix $A \in \mathbb{R}^{d \times d}$ and $\varepsilon_0, \zeta_0 \in (0, 1)$, if $m \ge 6 \varepsilon_0^{-2} \log(2/\zeta_0)$ then $\Pr[|\mathrm{tr}_m(A) - \mathrm{tr}(A)| \le \varepsilon_0 \,\mathrm{tr}(A)] \ge 1 - \zeta_0$.
- **Notes**:
  1. Line 574 omits absolute value bars around $\mathrm{tr}(A)$ on the right-hand side; when $A$ is negative definite ($\mathrm{tr}(A) < 0$), $\varepsilon_0 \,\mathrm{tr}(A) < 0$ so the stated event is empty, whereas Section 4.3 (Eq. (4), line 613) applies Theorem 8 with $|\mathrm{tr}(A)|$.
  2. In the Rademacher Hutchinson sub-exponential tail bound $\Pr[|\mathrm{tr}_m(A) - \mathrm{tr}(A)| > \varepsilon_0 |\mathrm{tr}(A)|] \le 2 \exp(-m \min\{(\varepsilon_0 - \log(1 + \varepsilon_0))/2,\, \varepsilon_0^2/6\})$, the inequality $(\varepsilon_0 - \log(1 + \varepsilon_0))/2 \ge \varepsilon_0^2 / 6$ holds for $\varepsilon_0 \in (0, 1/2]$ and up to the positive root $\varepsilon_0 \approx 0.7871$ ($0.787064\ldots$, which includes $\varepsilon_0 = \varepsilon/3 \in (0, 1/3)$ used in Theorem 1), but fails for $\varepsilon_0 \in (0.7871, 1)$ where $(\varepsilon_0 - \log(1 + \varepsilon_0))/2 \to (1 - \log 2)/2 \approx 0.1534 < 1/6$.
- **Formalization**: `Papers/arxiv_1503_06394/HutchinsonTrace.lean` proves all bounds with $|\mathrm{tr}(A)|$: `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le` with the exact exponent $\min\{(\varepsilon_0 - \log(1 + \varepsilon_0))/2,\, \varepsilon_0^2/6\}$, `thm_trace_of_le_half` with the paper's exact constant $6$ on $\varepsilon_0 \in (0, 1/2]$, and `thm_trace` with a uniform constant $8$ across all $\varepsilon_0 \in (0, 1)$ (the exact worst-case constant of the sub-exponential bound on $(0, 1)$ is $2 / (1 - \log 2) \approx 6.518 < 8$).

### 4. Absolute Value in Corollary 4 Conclusion (Section 3.2 & Appendix B, lines 429 and 818)

- **Source statement**: Corollary 4 (`LogDet_arxiv.tex`, line 429) writes $\Pr[|\log \det C - \Gamma| \le \varepsilon \log \det C] \ge 1 - \zeta$ (and Appendix B, line 818 writes $\log \det C$ inside $|\cdot|$) for a general non-singular matrix $C$ with singular values in $[\sigma_{\min}, \sigma_{\max}]$ ($\sigma_{\min} > 1$).
- **Note**: When $\det C < 0$ (for example $C = \mathrm{diag}(-2, 2)$), $\log \det C$ is undefined over $\mathbb{R}$, whereas Theorem 2 (Section 3.2, line 376) and Appendix B (line 816) state the bound for $\log |\det C|$.
- **Formalization**: `cor2` (`Papers/arxiv_1503_06394/MainTheorems.lean`) states and proves $\Pr[|\log |\det C| - \Gamma| \le \varepsilon |\log |\det C||] \ge 1 - \zeta$.

### 5. Singular-Value Separation and Coupled $\varepsilon$ Bounds in Theorem 2 and Corollaries 3–5 (Sections 3.2–3.3 & Appendices A–C)

- **Source statement**: Theorem 2 (`LogDet_arxiv.tex`, lines 359–379) and Corollaries 3–4 (lines 399–432) assume $\sigma_{\min}, \sigma_{\max} > 0$ and $\varepsilon \in (0, 1)$ (while Appendix A, line 795 writes $\varepsilon < 2 / \log(\sigma_{\max}^2)$, which is negative when $\sigma_{\max} < 1$).
- **Notes**:
  1. Algorithm 2 sets $\delta = \sigma_{\min}^2 / (\sigma_{\min}^2 + \sigma_{\max}^2)$. If $\sigma_{\min} = \sigma_{\max}$, then $\delta = 1/2$, which lies outside Theorem 1's domain $(0, 1/2)$ and causes division by zero in $g^{-1}(y) = (2y - 1)/(1 - 2\delta)$. Requiring strict separation $\sigma_{\min} < \sigma_{\max}$ guarantees $\kappa = \sigma_{\max}/\sigma_{\min} > 1$ and $\delta \in (0, 1/2)$ (and for any matrix with equal singular values, any slightly larger upper bound $\sigma_{\max}$ satisfies the singular-value enclosure).
  2. Theorem 2 invokes Theorem 1 with $\varepsilon_1 = 2\varepsilon / \log(1 + \kappa^2)$, which requires $\varepsilon_1 < 1$, i.e., $\varepsilon < \frac{1}{2} \log(1 + \kappa^2)$ (stricter than $\varepsilon < 1$ when $1 < \kappa < \sqrt{e^2 - 1} \approx 2.528$, and weaker for larger $\kappa$).
- **Formalization**: `thm_main2`, `cor1`, and `cor2` (`Papers/arxiv_1503_06394/MainTheorems.lean`) assume $\sigma_{\min} < \sigma_{\max}$ together with the exact validity bounds $\varepsilon < \frac{1}{2} \log(1 + \kappa^2)$ (Theorem 2), $\varepsilon \log(1 / \sigma_{\max}) < \frac{1}{2} \log(1 + \kappa^2)$ (Corollary 3, repairing Appendix A line 795's sign-flipped bound), and $\varepsilon \log \sigma_{\min} < \frac{1}{2} \log(1 + \kappa^2)$ (Corollary 4). Likewise, `cor_tree_of_isAcyclic` and `cor_tree` carry the matching bound $\varepsilon_0 < \frac{1}{2} \log(1 + (2\Delta_{\max} - 1)^2)$.

### 6. Boundary Equality in Lemma 9 (Section 4.2, lines 584–602)

- **Source statement**: Lemma 9 (`LogDet_arxiv.tex`, lines 584–602) assumes the non-strict bound $\frac{20 \log(2(1/\delta - 1))}{(K - 1) K^n} \le \log\frac{1}{1 - \delta}$ (line 587) and derives $\max_{[\delta, 1 - \delta]} p_n(x) \le 0$ (line 598), while concluding that $p_n(x)$ is negative-valued so that $p_n(I - B)$ is negative definite in Section 4.3 (line 610).
- **Formalization**: `Papers/arxiv_1503_06394/ChebyshevBounds.lean` splits the boundary equality cleanly into `lmm_neg` ($p_n(x) \le 0$ under non-strict $\le$) and `lmm_neg_strict` / `neg_aeval_logOneSubChebyshevPoly_posDef` ($p_n(x) < 0$ and $(-p_n(I - B)).\mathrm{PosDef}$ under strict $<$, which holds automatically in Theorem 1's proof from Eq. (3), line 608, because $\varepsilon / 2 < 1 / 2 < 1$).

## Source & Attribution

- **Title**: *Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions*
- **Author(s)**: Insu Han, Dmitry Malioutov, Jinwoo Shin
- **Copyright**: Copyright © 2015 Insu Han, Dmitry Malioutov, Jinwoo Shin (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1503.06394 (`arXiv:1503.06394v1`); arXiv cs.DS (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every mathematical definition, algorithm, lemma, theorem, and corollary in Sections 2–4 and Appendices A–C of `arXiv:1503.06394v1` is formalized and proved inside `namespace Papers.arxiv_1503_06394` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 (empirical timing and accuracy experiments on synthetic sparse matrices and Gaussian Markov random field datasets, Figures 1–3) reports numerical experiments rather than mathematical theorems and is not part of the formalization.

## Module Map

- [`Papers/arxiv_1503_06394/Defs.lean`](Papers/arxiv_1503_06394/Defs.lean): Chebyshev approximation coefficients `chebyshevApproxCoeff` and polynomials `chebyshevApproxPoly` (Section 2.1, Eq. (1)), equivalence `chebyshevApproxPoly_eq_lagrangeInterpolate` with Lagrange interpolation at Chebyshev zero nodes, affine interval rescalings `affineToInterval` and `intervalToAffine`, three-term Chebyshev matrix-vector recurrence `chebyshevRecurrenceVec` and `chebyshevPolyVecMul` (Section 2.2, following Eq. (2)), Algorithms 1 and 2 (`alg1Estimate`, `alg2Estimate`, Section 3), and Bernstein rate / sample- and degree-complexity functions (`bernsteinRateK`, `sampleComplexityM`, `degreeComplexityN`).
- [`Papers/arxiv_1503_06394/ChebyshevBounds.lean`](Papers/arxiv_1503_06394/ChebyshevBounds.lean): uniform Bernstein-ellipse Chebyshev interpolation bound `thm_ckn` (Theorem 6, Section 4.1), explicit ellipse convergence rate and uniform error bound `abs_log_one_sub_sub_logOneSubChebyshevPoly_le` for $\log(1 - y)$ on $[\delta, 1 - \delta]$ (Section 4.1), spectral trace approximation bound `thm_dckn` (Lemma 7, Section 4.1), and non-positivity / strict negativity and positive definiteness `lmm_neg`, `lmm_neg_strict`, `neg_aeval_logOneSubChebyshevPoly_posDef` of $-p_n(I - B)$ (Lemma 9, Section 4.2).
- [`Papers/arxiv_1503_06394/HutchinsonTrace.lean`](Papers/arxiv_1503_06394/HutchinsonTrace.lean): finite-sample exponential tail bound `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le` and relative-error sample complexity guarantees `thm_trace_of_le_half` (exact constant $6$ for $\varepsilon_0 \in (0, 1/2]$) and `thm_trace` (uniform constant $8$ for $\varepsilon_0 \in (0, 1)$) for Rademacher Hutchinson trace estimation (Theorem 8, Section 4.2).
- [`Papers/arxiv_1503_06394/SpanningTrees.lean`](Papers/arxiv_1503_06394/SpanningTrees.lean): positive definiteness and eigenvalue bounds `[1, 2 Δ_max - 1]` for the unit-weight grounded Laplacian (`groundedLapMatrix_one_posDef`, `eigenvalues_groundedLapMatrix_one_mem_Icc`), Kirchhoff's Matrix-Tree identity `det_groundedLapMatrix_one_eq_card_spanningTree` for cone graphs (Section 3.3), spanning-tree lower bounds `two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic` (acyclic base) and `two_pow_edgeFinset_card_div_le_card_spanningTree_coneGraph` (general base, Appendix C), and compiling counterexample witnesses (`erratum_cor_tree_cone_K_2_20_counterexample`, `erratum_alg1_unscaled_counterexample`).
- [`Papers/arxiv_1503_06394/MainTheorems.lean`](Papers/arxiv_1503_06394/MainTheorems.lean): main approximation theorems `thm_main1` (Theorem 1), `thm_main2` (Theorem 2), `cor1` (Corollary 3), `cor2` (Corollary 4), and `cor_tree_of_isAcyclic` / `cor_tree` (Corollary 5).

## Statement Notes

Six statement, boundary, and pseudocode adjustments identified during formalization of `arXiv:1503.06394v1`—including compiling Lean 4 counterexample witnesses for Algorithm 1 and Appendix C's spanning-tree bound, together with verified repairs—are documented in `## Formalization Notes`.
