# Decentralized Event-Triggered Consensus of Linear Multi-agent Systems under Directed Graphs

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Eloy Garcia, Yongcan Cao, Xiaofeng Wang, and David W. Casbeer, *Decentralized Event-Triggered
Consensus of Linear Multi-agent Systems under Directed Graphs* (`arXiv:1502.03500v1`).

## Formalization Notes

Source: `ETCdirGraph_arxiv.tex` (`arXiv:1502.03500v1`), *Decentralized
Event-Triggered Consensus of Linear Multi-agent Systems under Directed Graphs*, by Eloy Garcia,
Yongcan Cao, Xiaofeng Wang, and David W. Casbeer.

- **Standing conventions made explicit**: The spectral margin $\mathrm{Re}(\lambda_2) > 0$ requires
  at least two agents ($N \ge 2$); the main theorems state this explicitly. Theorems 1 and 2 are
  parameterized directly by any Riccati LMI solution `IsRiccatiLMISolution A B α P` (constructed
  from Kalman controllability in `exists_isRiccatiLMISolution_of_isControllable`), together with
  the non-degeneracy condition $0 < \|c B F\|_2$ needed to divide by $K_3$ and $H_3$ in the
  logarithmic dwell-time and delay formulas. Closed-loop executions are modeled globally on
  $[0, \infty)$ (matching the paper's assumption that the event sequences cover $[0, \infty)$ so
  that Zeno exclusion can be proved).
- **Initial delay window in Section IV**: For constant delay $d > 0$, the paper specifies the
  delayed model reset $y_i^d(t_{k_i} + d) = e^{Ad} x_i(t_{k_i})$ on $[t_{k_i} + d, t_{k_i+1} + d)$
  starting from $t_{0_i} = 0$. To fix the canonical trajectory on the initial interval $[0, d)$
  before the first update arrives, `DelayedEventExecution` sets $y_i^d(t) = e^{tA} x_i(0)$ for
  $t \in [0, d)$, which agrees continuously with the reset at $t = d$.
- **Proof-step refinements in Section IV**: In the auxiliary-model derivation around equations (45)
  and (51)–(52), the source prose writes $t_{k_i} + \tau$ where the delayed-update interval is
  $[t_{k_i}, t_{k_i} + d]$ and bounds the interval $[t_{k_i}, t_{k_i} + d]$ as if $d \le \tau$.
  The Lean proof keeps the delay $d$ distinct from the dwell time $\tau$ and uses a right-continuity
  bootstrap (`delayed_error_exp_bound`) that establishes $\|e_i^d(t)\| \le \gamma e^{-\lambda t}$
  and $t_{k_i+1} - t_{k_i} \ge \tau_{\mathrm{del}}(t_{k_i}) > 0$ uniformly for every
  $d \in [0, \epsilon_{\min})$ without requiring $d \le \tau$.

## Source & Attribution

- **Title**: *Decentralized Event-Triggered Consensus of Linear Multi-agent Systems under Directed Graphs*
- **Author(s)**: Eloy Garcia, Yongcan Cao, Xiaofeng Wang, David W. Casbeer
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1502.03500v1 (`arXiv:1502.03500v1`); arXiv math.OC (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, stability derivations, theorems, remarks,
and the six-agent benchmark system of `arXiv:1502.03500v1` under standard Lean axioms:

- **Graph Theory & Laplacian Jordan Decomposition (Section II.A & Section III)**:
  Directed communication graphs (`Digraph (Fin N)`), neighbor sets, directed spanning trees,
  adjacency/degree/Laplacian matrices, one-dimensional right kernel spanned by $1_N$,
  simplicity of the zero eigenvalue, positivity of the spectral margin $\mathrm{Re}(\lambda_2)$
  for $N \ge 2$, and canonical Jordan similarity decomposition
  $S_L^{-1} \mathcal{L} S_L = \mathrm{diag}(0, J_{2:N})$.
- **Riccati LMI & Closed-Loop Modal Stability (Section III)**:
  Constructive existence of a symmetric positive definite Riccati linear matrix inequality
  solution $P A + A^\top P - 2 P B B^\top P + 2 \alpha P < 0$ from Kalman controllability
  (`Matrix.IsControllable A B`), feedback gain $F = -B^\top P$, coupling gain
  $c \ge 1 / \mathrm{Re}(\lambda_2)$, Hurwitz stability of
  $\hat{A} = I_{N-1} \otimes A + c J_{2:N} \otimes B F$, and exponential operator-norm decay
  $\|\exp(t \hat{A})\|_2 \le \hat{\beta} e^{-\hat{\lambda} t}$.
- **Undelayed Event-Triggered Consensus (Section II.B & Section III, Theorem 1 & Remarks 1–4)**:
  Closed-loop trajectories $\dot{x}_i = A x_i + c B F \sum_{j \in \mathcal{N}_i}(y_i - y_j)$ with
  decoupled neighbor models $\dot{y}_i = A y_i$ and exponential thresholds
  $\|e_i(t)\| = \beta e^{-\lambda t}$ ($0 < \lambda < \hat{\lambda}$), proving asymptotic consensus
  $\lim_{t \to \infty} \|x_i(t) - x_j(t)\| = 0$, strictly positive inter-event lower bounds
  $0 < \tau_{\min} \le \tau(t_{k_i}) \le t_{k_i+1} - t_{k_i}$, non-Zeno divergence, heterogeneous
  threshold reduction (Remark 1), Zeno collapse when $\lambda > \hat{\lambda}$ (Remark 2), and
  convergence-rate / communication tradeoffs (Remarks 3–4).
- **Constant-Delay Event-Triggered Consensus (Section IV, Theorem 2)**:
  Dual local/delayed models $y_i(t)$ and $y_i^d(t)$ with update law
  $y_i^d(t_{k_i} + d) = e^{A d} x_i(t_{k_i})$, auxiliary trajectory bootstrap proving
  $\|e_i^d(t)\| \le \gamma e^{-\lambda t}$ for every constant delay $d \in [0, \epsilon_{\min})$,
  asymptotic consensus, and strictly positive inter-event dwell time.
- **Six-Agent Benchmark System (Section V)**:
  Exact verification of controllability, the Riccati LMI solution $P$ ($\alpha = 0.1$), spanning
  tree existence, Laplacian characteristic polynomial $\mu(\mu-1)(\mu-2)^2(\mu^2-3\mu+3)$,
  spectral margin $\mathrm{Re}(\lambda_2) = 1$, asymptotic limits of $H_3(t_{k_i})$,
  $\epsilon(t_{k_i})$, and $\tau(t_{k_i})$ as $t_{k_i} \to \infty$, and joint instantiation of
  Theorem 1 and Theorem 2.

*(Numerical simulation plots in Figures 3–5 of Section V are not rendered as graphics; their
underlying formulas and asymptotic limits are formalized analytically.)*

## Module Map

- [`GraphLaplacian.lean`](Papers/arxiv_1502_03500/GraphLaplacian.lean): Communication digraphs,
  adjacency/degree/Laplacian matrices, spanning-tree kernel, and Gershgorin spectral margin.
- [`LaplacianJordan.lean`](Papers/arxiv_1502_03500/LaplacianJordan.lean): Canonical Jordan
  similarity decomposition $S_L^{-1} \mathcal{L} S_L = \mathrm{diag}(0, J_{2:N})$ and coupling
  gain lower bound $1 \le c\,\mathrm{Re}(\mu)$.
- [`ModalDecomposition.lean`](Papers/arxiv_1502_03500/ModalDecomposition.lean): Auxiliary matrices
  $\Delta, \Theta$, modal coordinates $\hat{x}_1, \hat{x}_{2:N}$, Kronecker decoupling, and
  Euclidean operator-norm bounds.
- [`RiccatiGain.lean`](Papers/arxiv_1502_03500/RiccatiGain.lean): Riccati LMI existence from
  Kalman controllability, feedback gain $F = -B^\top P$, and modal Hurwitz stability.
- [`ControllerGain.lean`](Papers/arxiv_1502_03500/ControllerGain.lean): Kronecker-Jordan closed-loop
  generator $\hat{A}$, exponential decay bound, and Kronecker $\ell_2$ operator-norm identities.
- [`ConsensusDynamics.lean`](Papers/arxiv_1502_03500/ConsensusDynamics.lean): Variation-of-constants
  identity, closed-form exponential integrals, modal decay bound, and threshold equations.
- [`UndelayedExecution.lean`](Papers/arxiv_1502_03500/UndelayedExecution.lean): Undelayed closed-loop
  execution, piecewise-continuous model integrability, and modal Duhamel formula.
- [`UndelayedConsensus.lean`](Papers/arxiv_1502_03500/UndelayedConsensus.lean): Theorem 1
  (`theorem_1_consensus`) and Remarks 1–4.
- [`DelayedExecution.lean`](Papers/arxiv_1502_03500/DelayedExecution.lean): Constant-delay closed-loop
  execution, delayed-model integrability, reference error bounds, and modal Duhamel formula.
- [`DelayedConsensus.lean`](Papers/arxiv_1502_03500/DelayedConsensus.lean): Delayed error envelope
  (`delayed_error_exp_bound`) and Theorem 2 (`theorem_2_consensus_delay_explicit`,
  `theorem_2_consensus_delay`).
- [`Example.lean`](Papers/arxiv_1502_03500/Example.lean): Section V six-agent unstable linear
  system, exact Laplacian spectrum, asymptotic limits, and joint Theorem 1 & Theorem 2
  instantiation.
