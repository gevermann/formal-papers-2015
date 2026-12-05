# Minimizing the CDF Path Length (`arXiv:1508.01146v1`)

## Source & Attribution

- **Title**: *Minimizing the CDF Path Length: A Novel Perspective on Uniformity and Uncertainty of Bounded Distributions*
- **Author(s)**: Michael E. Beyer
- **Copyright**: Copyright © 2015 Michael E. Beyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1508.01146 (`arXiv:1508.01146v1`); arXiv stat.ME (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This formalization covers all definitions, variational characterizations, optimality theorems, and discretization properties in `SPDLaTeX.tex` (`arXiv:1508.01146v1`):

1. **CDF Path Length and Uniformity Index (`Defs.lean`, `Uniformity.lean`)**:
   - Defines the CDF path length $L[f] = \int_a^b \sqrt{1 + f(t)^2}\,dt$ and uniformity index $\mathcal{U}(f) = \sqrt{1 + (b - a)^2} / L[f]$ for probability densities $f$ on a bounded interval $[a, b]$ ($a < b$).
   - Proves strict convexity of $u \mapsto \sqrt{1 + u^2}$, the sharp lower and upper bounds $\sqrt{1 + (b - a)^2} \le L[f] \le 1 + (b - a)$ and
     $$\frac{1}{\sqrt{2}} \le \frac{\sqrt{1 + (b - a)^2}}{1 + b - a} \le \mathcal{U}(f) \le 1,$$
     the order-reversing equivalence between maximizing $\mathcal{U}$ and minimizing $L$, and unique optimality (almost everywhere, and pointwise for continuous densities) of the uniform density $f_U(x) = 1/(b - a)$ in the unconstrained ($m = 0$) case.

2. **Euler–Lagrange Characterization and Moment-Constrained Optimality (`MomentVariational.lean`)**:
   - Computes the first and second derivatives of the isoperimetric Lagrangian $\phi(x, u, \lambda) = \sqrt{1 + u^2} + \sum_{i=0}^m \lambda_i x^i u$ (Eq. (2)) with respect to $u$, proving strict convexity ($\partial^2 \phi / \partial u^2 = (1 + u^2)^{-3/2} > 0$) and the algebraic inversion equivalence with the Euler–Lagrange stationary density $f(x; \lambda) = P(x) / \sqrt{1 - P(x)^2}$ (Eq. (3)) for $P(x) = \sum_{i=0}^m \lambda_i x^i \in [0, 1)$.
   - Proves via the supporting tangent inequality for $\sqrt{1 + u^2}$ that any feasible Euler–Lagrange density $f(\cdot; \lambda)$ matching raw moments $\mu_0 = 1, \mu_1, \dots, \mu_m$ (Eq. (1)) is a global minimizer of $L[f]$ over all interval-integrable densities with those moments, uniquely up to Lebesgue-null sets.
   - Formalizes the difference ratio $\mathrm{DifferenceRatio}(f_{\mathrm{ME}}, f_{\mathrm{SP}})$ (Eq. (8)), even symmetrization on symmetric intervals $[-b, b]$ with zero first moment ($m = 2$), and divergence of minimum CDF path length as support width grows ($b \to \infty$) as well as non-integrability of $\sqrt{1 + f(x)^2}$ on $(0, \infty)$.

3. **Piecewise-Uniform Discretization (`Discretization.lean`)**:
   - Defines the uniform $n$-subinterval partition $x_i = a + i\delta_n$, midpoints $p_i$, monomial quadrature weights $\delta_{n,i}^k = \int_{x_i}^{x_{i+1}} z^k\,dz$, and piecewise-constant density approximation $f^*$.
   - Proves the exact closed-form quadrature identity $\delta_{n,i}^k = (x_{i+1}^{k+1} - x_i^{k+1}) / (k + 1)$, exact moment and discrete path-length formulas $\int_a^b x^k f^*(x)\,dx = \sum_i f_i \delta_{n,i}^k$ (Eq. (4)) and $L[f^*] = \delta_n \sum_i \sqrt{1 + f_i^2}$ (Eq. (7)), convexity of the linear half-space feasibility region $0 \le \sum_{i=0}^m \lambda_i p_j^i < 1$ (Eq. (6)), and pointwise convergence on $[a, b)$ of midpoint piecewise-uniform approximations for functions continuous on $[a, b]$.

## Formalization Notes

- **Section 3 (Legendre condition, Eq. (2))**: In the source preprint, the second-order Legendre check differentiates the isoperimetric Lagrangian $\phi$ (Eq. (2)) with respect to $f'$ rather than the density argument $u = f = F'$, obtaining $\partial^2 \phi / \partial (f')^2 = 0$ and therefore deferring minimality to informal trial comparisons. In `MomentVariational.lean`, `hasDerivAt_deriv_isoperimetricLagrangian` and `second_deriv_isoperimetricLagrangian_pos` differentiate twice with respect to $u = f = F'$, giving $\partial^2 \phi / \partial u^2 = (1 + u^2)^{-3/2} > 0$ for all $u \in \mathbb{R}$. Combined with the strict supporting-tangent inequality (`sqrt_one_add_sq_sub_ge`, `sqrt_one_add_sq_sub_eq_iff`), this establishes global optimality and almost-everywhere uniqueness over all interval-integrable functions sharing raw moments $0, \dots, m$ (`spdDensity_minimizes_cdfPathLength`, `spdDensity_unique_minimizer`).
- **Section 3 (Eqs. (2)–(3), sign convention and domain guard)**: As noted in Section 3 of the preprint, writing the positive sign in Eq. (3) absorbs the overall sign into the undetermined multipliers $\lambda$. For a fixed multiplier vector $\lambda$, `eulerLagrange_spd_neg_iff` records the signed stationarity equivalence $u / \sqrt{1 + u^2} + \sum_{i=0}^m \lambda_i x^i = 0 \iff u = f(x; -\lambda)$ (`spdDensity (fun i => -lam i) x`), while `eulerLagrange_spd_iff` states $u / \sqrt{1 + u^2} - p = 0 \iff u = p / \sqrt{1 - p^2}$. Both results include the explicit real-denominator guard $|\sum_{i=0}^m \lambda_i x^i| < 1$ (resp. $|p| < 1$), and `spdDensity_isDensityOn` pairs $0 \le \sum_{i=0}^m \lambda_i x^i < 1$ on $[a, b]$ with the unit-mass constraint $\mu_0 = 1$.
- **Section 4 (Eq. (6), linear barrier feasible set)**: The source text describes Eq. (6) ($0 \le \sum_{i=0}^m \lambda_i p_j^i < 1$, $j = 1, \dots, n$) as "two linear half-spaces, which defines a convex polytope in $\mathbb{R}^m$." Because the multiplier vector $\lambda = (\lambda_0, \dots, \lambda_m)$ has $m + 1$ coordinates and Eq. (6) imposes $n$ closed lower and $n$ strict upper linear inequalities ($2n$ half-spaces), `spdFeasiblePolytope_iff` and `convex_spdFeasiblePolytope` formulate the feasible set in $\mathbb{R}^{m+1}$ (`Fin (m + 1) → ℝ`) and prove that it is convex (noting that it need not be closed or bounded).
- **Section 4 (piecewise-uniform pointwise convergence)**: First, because each cell $\Delta_i = [x_{i-1}, x_i)$ is half-open on the right, the right endpoint $b$ does not belong to any cell, so `piecewiseUniform a b vals b = 0` for every $n$; accordingly, `tendsto_piecewiseUniform_midpoint` establishes pointwise convergence for every $x \in [a, b)$ rather than all of $[a, b]$. Second, matching the literal midpoint-sampled formula $f^*(x) = \sum_{i=1}^n \mathbf{1}_{x \in \Delta_i} f(p_i)$ in Section 4, `tendsto_piecewiseUniform_midpoint` proves pointwise convergence of the midpoint interpolant for any function $f$ continuous on $[a, b]$, rather than convergence of the discrete optimizers of the $n$-variable optimization program in Eq. (7).

## Module Map

- `Papers/arxiv_1508_01146/Defs.lean` — core definitions, evaluation/unfolding lemmas, and basic integrability/positivity properties.
- `Papers/arxiv_1508_01146/Uniformity.lean` — uniformity index inequalities and unconstrained ($m = 0$) uniform optimality.
- `Papers/arxiv_1508_01146/MomentVariational.lean` — Euler–Lagrange characterization, moment-constrained global optimality, difference ratio, symmetrization, and unbounded-domain divergence.
- `Papers/arxiv_1508_01146/Discretization.lean` — uniform partition quadrature, piecewise-uniform identities, barrier region convexity, and midpoint convergence.

## Scope & Verification

All definitions, theorems, and proofs are formalized in Lean 4 (`namespace Papers.arxiv_1508_01146`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical plots generated via external R packages (`auglag`/`nlminb` in Figures 1–5) are empirical illustrations in the source preprint and are not part of the formal mathematical claims.
