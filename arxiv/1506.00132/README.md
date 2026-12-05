# On the Equitable Vertex Arboricity of Graphs (`arXiv:1506.00132v1`)

Lean 4 formalization of Yaping Mao, Zhiwei Guo, Hong-Jian Lai (`Hongjian Lai`), and Haixing Zhao,
*On the Equitable Vertex Arboricity of Graphs* (`arXiv:1506.00132v1`, `main.tex`). All definitions,
theorems, sharpness witnesses, and boundary counterexamples live inside
`namespace Papers.arxiv_1506_00132`, compile with zero `sorry`s, and depend exclusively on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external megatheorem axioms.

Every compiled result from Sections 1–4 of `arXiv:1506.00132v1` is formalized on canonical shared
graph-theoretic carriers from `Mathlib` and `PaperLib`. Several compiled statements omit
necessary side conditions (such as `1 ≤ k`, `2 ≤ k`, `k ≤ n - 1`, `3 ≤ ⌊3n / q⌋`, nonempty color
classes, `|M| = 0`, or connectivity mismatches in Proposition 4.3); each discrepancy is documented
with an explicit counterexample theorem and its sharp repaired statement in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Equitable Vertex Arboricity of Graphs*
- **Author(s)**: Yaping Mao, Zhiwei Guo, Hongjian Lai, Haixing Zhao
- **Copyright**: Copyright © 2015 Yaping Mao, Zhiwei Guo, Hongjian Lai, Haixing Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1506.00132 (`arXiv:1506.00132v1`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers Reused

- **Equitable graph coloring & equitable chromatic number**
  (`PaperLib.Combinatorics.SimpleGraph.{EquitableColoring,EquitableChromaticNumber}`):
  `SimpleGraph.Coloring.IsEquitable`, `SimpleGraph.EquitablyColorable`,
  `SimpleGraph.equitableChromaticNumber`.
- **Wheel graphs** (`PaperLib.Combinatorics.FailedZeroForcing.Products`):
  `SimpleGraph.wheelGraph`.
- **Matchings and matching number** (`PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph`):
  `SimpleGraph.IsMatchingSet`, `SimpleGraph.HasMatchingOfSize`, `SimpleGraph.maxMatchingSize`,
  `SimpleGraph.hasMatchingOfSize_iff_le_maxMatchingSize`,
  `SimpleGraph.exists_isMatchingSet_card_eq_maxMatchingSize`.
- **Complement structural identities**
  (`PaperLib.Combinatorics.StructuralDecomposition.{Modular,Split}`):
  `SimpleGraph.pathGraphFourComplIso`, `SimpleGraph.compl_sum_eq_join_compl`,
  `SimpleGraph.cycleGraphFiveIsoCompl`.
- **Mathlib simple graphs** (`Mathlib.Combinatorics.SimpleGraph.{Acyclic,Finite,Star,Sum,CompleteMultipartite,CycleGraph,DegreeSum}`):
  `SimpleGraph`, `IsAcyclic`, `maxDegree`, `completeBipartiteGraph`, `completeEquipartiteGraph`,
  `completeMultipartiteGraph`, `starGraph`, `cycleGraph`, `pathGraph`, `Sum` (`⊕g`).

## Module Map & Coverage

Lean module root: `Papers.arxiv_1506_00132` (six modules below).

1. **Section 1 — Core definitions & observations** ([`Defs.lean`](Papers/arxiv_1506_00132/Defs.lean), `main.tex:125–198`):
   - Definitions: `IsEquitableColoring`, `IsTreeColoring`, `IsEquitableTreeColoring`,
     `EquitablyTreeColorable`, `equitableVertexArboricity` (`va_k^=`),
     `strongEquitableVertexArboricity` (`va_k^≡`), `equitableChromaticThreshold` (`χ^≡`), and the
     `k = 0` identifications `equitableVertexArboricity_zero_eq`,
     `coe_equitableVertexArboricity_zero_eq` (against canonical `SimpleGraph.equitableChromaticNumber`
     for `χ^=`), and `strongEquitableVertexArboricity_zero_eq`.
   - `Observation 1.1`: `strongEquitableVertexArboricity_mono`.
   - `Observation 1.2`: `equitablyTreeColorable_of_ceil_half_le` (`1 ≤ k`)
     and `not_equitablyTreeColorable_completeGraph_two_one_zero` (`k = 0` counterexample).

2. **Section 2.1 — Complete bipartite graphs** ([`CompleteBipartite.lean`](Papers/arxiv_1506_00132/CompleteBipartite.lean), `main.tex:238–347`):
   - `Theorem 2.1`: `strongEquitableVertexArboricity_completeBipartiteGraph_le`
     and `strongEquitableVertexArboricity_completeBipartiteGraph_sharp`.
   - `Lemma 2.1`: `mem_same_part_of_isTreeColoring_completeBipartiteGraph` and
     `mem_same_part_of_isEquitableTreeColoring_completeBipartiteGraph`.
   - `Proposition 2.1`:
     `strongEquitableVertexArboricity_completeBipartiteGraph_three_mul` and
     `strongEquitableVertexArboricity_completeBipartiteGraph_of_three_mul`.

3. **Section 2.2 — Forests, stars, and wheels** ([`ForestsWheels.lean`](Papers/arxiv_1506_00132/ForestsWheels.lean), `main.tex:348–413`):
   - `Lemma 2.2`: `strongEquitableVertexArboricity_wheelGraph_le` (`1 ≤ k ≤ n - 1`),
     `strongEquitableVertexArboricity_wheelGraph_of_le` (`k ≥ n`),
     `two_le_strongEquitableVertexArboricity_wheelGraph`,
     `not_strongEquitableVertexArboricity_wheelGraph_le_ceil_of_le`, and
     `strongEquitableVertexArboricity_wheelGraph_sharp`.
   - `Proposition 2.2`: `strongEquitableVertexArboricity_star`,
     `strongEquitableVertexArboricity_starGraph`, and `strongEquitableVertexArboricity_star_sharp`.
   - `Proposition 2.3`: `strongEquitableVertexArboricity_eq_one_of_isAcyclic`.

4. **Section 2.3 — Complete tripartite graphs** ([`CompleteTripartite.lean`](Papers/arxiv_1506_00132/CompleteTripartite.lean), `main.tex:415–500`):
   - The `18` color-class families (`triClassX1` through `triClassZ2''`) and balance equations
     (`TripartiteEq1`, `TripartiteEq2`, `TripartiteEq3`).
   - `Theorem 2.2`:
     `isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general` (all `n, q`),
     `isEquitableTreeColoring_completeEquipartiteGraph_three_iff` (sharp equivalence for
     `3 ≤ 3 * n / q` and nonempty color classes),
     `equitablyTreeColorable_completeEquipartiteGraph_three_iff_completeMultipartiteGraph`,
     `isEquitableTreeColoring_completeEquipartiteGraph_three_three_witness`, and three boundary
     counterexamples (`exists_not_isEquitableTreeColoring_of_tripartiteEq_of_empty_class`,
     `exists_isEquitableTreeColoring_not_tripartiteEq_of_div_eq_two`,
     `exists_tripartiteEq_not_isEquitableTreeColoring_of_div_eq_two`).

5. **Section 3 — Characterizations by exact arboricity value** ([`Characterization.lean`](Papers/arxiv_1506_00132/Characterization.lean), `main.tex:507–782`):
   - `Proposition 3.1`: `strongEquitableVertexArboricity_bounds` (`1 ≤ k`).
   - `Proposition 3.2`: `strongEquitableVertexArboricity_eq_one_iff` and
     `strongEquitableVertexArboricity_eq_one_iff_top`.
   - `Theorem 3.1`: `strongEquitableVertexArboricity_eq_ceil_half_iff_two` (`k = 2`)
     and `strongEquitableVertexArboricity_eq_ceil_half_iff` (`2 ≤ k`).
   - `Lemma 3.1`: `strongEquitableVertexArboricity_eq_ceil_half_iff_of_odd`.
   - `Lemma 3.2`:
     `isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl`,
     `strongEquitableVertexArboricity_eq_two_iff_of_card_four`,
     `strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one`, and
     `strongEquitableVertexArboricity_eq_ceil_half_iff_of_even`.
   - `Theorem 3.2`: `strongEquitableVertexArboricity_eq_ceil_half_sub_one_iff`.
   - Non-complete intended-domain witnesses (`n = 6, 9, 12`) and boundary counterexamples across
     `n = 1` and `k = 0, 1, 2, 3` (including `strongEquitableVertexArboricity_fin_one` and
     `strongEquitableVertexArboricity_delete_one_edge_fin_nine_one`).

6. **Section 4 — Nordhaus–Gaddum-type results** ([`NordhausGaddum.lean`](Papers/arxiv_1506_00132/NordhausGaddum.lean), `main.tex:784–906`):
   - `Proposition 4.1`: `strongEquitableVertexArboricity_add_compl_bounds`,
     `strongEquitableVertexArboricity_mul_compl_bounds` (valid for all `n ≥ 2` and `1 ≤ k`),
     sharpness witnesses at `n = 2` and `n = 4`, the strict gap
     `strongEquitableVertexArboricity_add_compl_lt_of_even_six_le` for even `n ≥ 6` and `k ≥ 2`,
     and `k = 0` counterexamples.
   - `Proposition 4.2`: `strongEquitableVertexArboricity_add_compl_bounds_of_odd`,
     `strongEquitableVertexArboricity_mul_compl_bounds_of_odd`, and `k = 0` counterexample.
   - `Example 1`: `strongEquitableVertexArboricity_pathGraph_four_one`,
     `pathGraph_four_isContained_compl_and_strongEquitableVertexArboricity_one`,
     `strongEquitableVertexArboricity_cycleGraph_five`, and
     `strongEquitableVertexArboricity_add_compl_sharp_cycleGraph_five`.
   - `Proposition 4.3`: `strongEquitableVertexArboricity_nordhausGaddum_lower_iff`
     (unrestricted five-graph characterization over `n ≥ 2`),
     `strongEquitableVertexArboricity_nordhausGaddum_lower_iff_of_connected` (literal connected
     specialization yielding `P_4` with `k ≥ 2`), and the four connectivity disproofs.

## Verification & Axioms

All six modules under `Papers.arxiv_1506_00132` build with zero `sorry`s, pass Lean linters and
module-system checks, and depend only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

All line references below refer to the compiled LaTeX source `main.tex` (`arXiv:1506.00132v1`).
Every discrepancy identified in the preprint is a repairable statement-level boundary or hypothesis
omission; all affected results are formalized in sharp repaired form alongside explicit
counterexample theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_1506_00132`.

### 1. Omitted Lower Bound `1 ≤ k` (`Observation 1.2`, `Proposition 3.1`, `Proposition 4.1`, `Proposition 4.2`)

Section 1 explicitly includes $k = 0$ via ${va_0}^\equiv(G) = \chi^\equiv(G)$ (`main.tex:184–185`),
and Section 4 states Nordhaus–Gaddum bounds *"for general $k$"* (`main.tex:103–104`), yet four
results require $1 \le k$ because $0$-tree-colorings must be proper (independent color classes)
rather than admitting monochromatic $K_2$ pairs:

- **Observation 1.2 (`main.tex:195–198`)**: Claims every graph of order $n$ has an equitable
  $(q, k)$-tree-coloring for $\lceil n / 2 \rceil \le q \le n$. At $k = 0$, $n = 2$, $q = 1$, $K_2$
  has no equitable $(1, 0)$-tree-coloring
  (`Papers.arxiv_1506_00132.not_equitablyTreeColorable_completeGraph_two_one_zero`). Repaired for
  $1 \le k$ in `equitablyTreeColorable_of_ceil_half_le`.
- **Proposition 3.1 (`main.tex:511–522`)**: Claims ${va_k}^\equiv(G) \le \lceil n / 2 \rceil$.
  At $k = 0$, $K_3$ satisfies ${va_0}^\equiv(K_3) = 3 > 2 = \lceil 3 / 2 \rceil$
  (`Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeGraph_three_zero`). Repaired
  for $1 \le k$ in `strongEquitableVertexArboricity_bounds`.
- **Proposition 4.1 (`main.tex:788–816`)**: At $k = 0$, $K_4$ violates the sum bound
  ($5 > 2\lceil 4/2 \rceil = 4$,
  `Papers.arxiv_1506_00132.not_add_compl_le_two_mul_ceil_half_zero`), and the disjoint union
  $K_4 \sqcup 2K_1$ of even order $6$ violates the product bound ($\ge 16 > \lceil 6/2 \rceil^2 = 9$,
  `Papers.arxiv_1506_00132.not_mul_compl_le_ceil_half_sq_zero`). Repaired for $1 \le k$ (and all
  orders $n \ge 2$) in `strongEquitableVertexArboricity_add_compl_bounds` and
  `strongEquitableVertexArboricity_mul_compl_bounds`.
- **Proposition 4.2 (`main.tex:818–863`)**: At $k = 0$, $K_5$ violates both odd-order bounds
  ($6 > 4$ and $5 > 4$, `Papers.arxiv_1506_00132.not_add_and_mul_compl_odd_zero`). Repaired for
  $1 \le k$ in `strongEquitableVertexArboricity_add_compl_bounds_of_odd` and
  `strongEquitableVertexArboricity_mul_compl_bounds_of_odd`.

### 2. Upper Bound Range `k ≤ n - 1` for Wheel Graphs (`Lemma 2.2`)

- **Lemma 2.2 (`main.tex:352–370`)**: States ${va_k}^\equiv(W_n) \le \lceil n / k \rceil$
  for a wheel $W_n$ of order $n$ without bounding $k$ above by $n - 1$ (or below by $1$). Every
  wheel $W_n$ of order $n \ge 4$ contains a triangle $C_3$, forcing ${va_k}^\equiv(W_n) \ge 2$ for
  all $k$ (`Papers.arxiv_1506_00132.two_le_strongEquitableVertexArboricity_wheelGraph`). When
  $k \ge n$, $\lceil n / k \rceil = 1 < 2 = {va_k}^\equiv(W_n)$
  (`Papers.arxiv_1506_00132.not_strongEquitableVertexArboricity_wheelGraph_le_ceil_of_le` and
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_wheelGraph_of_le`). The inequality
  ${va_k}^\equiv(W_n) \le \lceil n / k \rceil$ holds sharply for $1 \le k \le n - 1$
  (`strongEquitableVertexArboricity_wheelGraph_le`,
  `strongEquitableVertexArboricity_wheelGraph_sharp`).

### 3. Omitted Hypotheses in Complete Tripartite Characterization (`Theorem 2.2`)

- **Theorem 2.2 (`main.tex:464–500`)**: States that a partial $q$-coloring $c$ of $K_{n,n,n}$ is an
  equitable $(q, \infty)$-tree-coloring if and only if Equations $(1)$–$(3)$ hold for the $18$
  families $X_1, \dots, Z_2''$ defined using $a = \lfloor 3n / q \rfloor$. Two hypotheses are
  needed:
  1. **Nonempty color classes**: Equations $(1)$–$(3)$ only sum over nonempty classes in the $18$
     families and do not detect empty color classes. For $n = 4, q = 4$ ($a = 3$), assigning colors
     $0, 1, 2$ monochromatically to $X, Y, Z$ and leaving color $3$ unused satisfies $(1)$–$(3)$
     yet is not equitable
     (`Papers.arxiv_1506_00132.exists_not_isEquitableTreeColoring_of_tripartiteEq_of_empty_class`).
  2. **Lower bound `3 ≤ ⌊3n / q⌋`**: When $a = \lfloor 3n / q \rfloor \le 2$, $a - 1 \le 1$, causing
     families such as $X_2'$ and $Y_2'$ (at $a = 2$) to overlap and violating both directions even
     for surjective colorings: for $n = 2, q = 3$ ($a = 2$), an equitable $(3, \infty)$-tree-coloring
     fails Equation $(1)$
     (`Papers.arxiv_1506_00132.exists_isEquitableTreeColoring_not_tripartiteEq_of_div_eq_two`), and
     for $n = 4, q = 5$ ($a = 2$), a surjective coloring satisfies $(1)$–$(3)$ while two classes
     induce triangles
     (`Papers.arxiv_1506_00132.exists_tripartiteEq_not_isEquitableTreeColoring_of_div_eq_two`).
  - Repaired in `isEquitableTreeColoring_completeEquipartiteGraph_three_iff` under `3 ≤ 3 * n / q`
    and nonempty color classes, alongside the unrestricted criterion
    `isEquitableTreeColoring_completeEquipartiteGraph_three_iff_general` valid for all $n, q$.

### 4. Parameter and Hypothesis Discrepancies in Section 3 Characterizations

- **Omitted lower bound `2 ≤ k` in `Theorem 3.1` (`main.tex:539–552`), `Lemma 3.1`
  (`main.tex:555–591`), `Lemma 3.2` (`main.tex:593–650`), and `Theorem 3.2` (`main.tex:654–781`)**:
  At $k = 1$, $K_5 - e$ is not complete yet satisfies
  ${va_1}^\equiv(K_5 - e) = 3 = \lceil 5 / 2 \rceil$ because every $3$-vertex subset induces either
  $C_3$ or $P_3$ (which has maximum degree $2 > 1$), refuting the odd-order characterization at
  $k = 1$ (`Papers.arxiv_1506_00132.not_top_and_strongEquitableVertexArboricity_eq_ceil_half_one`).
  Likewise, on $n = 9$ vertices ($9 \le n$, $n \ne 10$), $K_9 - e$ satisfies clause $(2)$ of
  `Theorem 3.2` ($\nu(\overline{K_9 - e}) = 1 \in [1, 2]$), yet ${va_k}^\equiv(K_9 - e) \ne 4$
  for every $k < 2$ (${va_1}^\equiv(K_9 - e) = 5$,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_delete_one_edge_fin_nine_one`).
  All four results hold for `2 ≤ k`.
- **Order range in `Lemma 3.2` (`main.tex:594`) and `Theorem 3.1` (`main.tex:540`)**: `Lemma 3.2`
  writes *"let $n \ge 3$ be an even integer"* right before clause $(1)$ for $n = 2$, and
  `Theorem 3.1` states the characterization for *"a simple graph $G$ of order $n$"* while its cases
  cover $n \ge 3$ odd and $n$ even (`n = 1` satisfies ${va_k}^\equiv(G) = 1 = \lceil 1 / 2 \rceil$
  without satisfying `3 ≤ 1` or `Even 1`,
  `Papers.arxiv_1506_00132.strongEquitableVertexArboricity_fin_one`); formalized for $n \ge 2$.
- **Clause (2) ($n = 4$: $\bar{G}$ contains no $P_4$) in `Lemma 3.2` and `Theorem 3.1`
  (`main.tex:547, 600`)**: Holds verbatim at $k = 2$
  (`strongEquitableVertexArboricity_eq_ceil_half_iff_two`), since $P_4 \sqsubseteq \bar{G}$ is
  equivalent on $4$-vertex graphs to $G$ being acyclic with $\Delta(G) \le 2$
  (`isAcyclic_and_maxDegree_le_two_iff_pathGraph_four_isContained_compl`). For $k = 1$, $P_4$
  satisfies $P_4 \sqsubseteq \bar{P_4}$ yet ${va_1}^\equiv(P_4) = 2 = \lceil 4 / 2 \rceil$
  (`Papers.arxiv_1506_00132.pathGraph_four_isContained_compl_and_strongEquitableVertexArboricity_one`);
  for $k \ge 3$, $K_{1, 3}$ has $P_4 \not\sqsubseteq \overline{K_{1,3}}$ yet
  ${va_3}^\equiv(K_{1, 3}) = 1 < 2 = \lceil 4 / 2 \rceil$
  (`Papers.arxiv_1506_00132.not_pathGraph_four_compl_and_strongEquitableVertexArboricity_star_four_three`).
  For general $k \ge 2$, clause $(2)$ is repaired in `strongEquitableVertexArboricity_eq_ceil_half_iff`
  using `¬(G.IsAcyclic ∧ (G.maxDegree : ℕ∞) ≤ k)`.
- **Clause (3) ($n \ge 6$) in `Lemma 3.2` (`main.tex:603`)**: States $1 \le |M| \le m - 1$ rather
  than $|M| \le m - 1$ (as in `Theorem 3.1`, `main.tex:550`), wrongly excluding $G = K_n$ where
  $\nu(\bar{G}) = 0$
  (`Papers.arxiv_1506_00132.strongEquitableVertexArboricity_completeGraph_six_two_and_maxMatchingSize_zero`
  at $n = 6, k = 2$). Repaired in `strongEquitableVertexArboricity_eq_ceil_half_iff_of_even` and
  `strongEquitableVertexArboricity_eq_ceil_half_iff_maxMatchingSize_le_one`.

### 5. Connectivity Hypothesis in `Proposition 4.3`

- **Proposition 4.3 (`main.tex:883–906`)**: Assumes *"let $G$ and $\bar{G}$ are both connected"*
  while characterizing equality ${va_k}^\equiv(G) + {va_k}^\equiv(\bar{G}) = 2$ or
  ${va_k}^\equiv(G) \cdot {va_k}^\equiv(\bar{G}) = 1$ by the five-graph list
  $G \in \{P_4, P_3, P_2 \cup K_1, P_2, 2K_1\}$. However, four of these graphs fail the simultaneous
  connectivity assumption:
  - $\overline{P_3} = P_2 \cup K_1$ is disconnected (`Papers.arxiv_1506_00132.not_connected_compl_pathGraph_three`),
  - $P_2 \cup K_1$ is disconnected (`Papers.arxiv_1506_00132.not_connected_pathGraph_two_sum_bot`),
  - $\overline{P_2} = 2K_1$ is disconnected (`Papers.arxiv_1506_00132.not_connected_compl_pathGraph_two`),
  - $2K_1$ is disconnected (`Papers.arxiv_1506_00132.not_connected_bot_fin_two`).
- Both versions are formalized: the unrestricted characterization for graphs of order $n \ge 2$
  (`strongEquitableVertexArboricity_nordhausGaddum_lower_iff`, yielding all five graphs with their
  exact $k$-thresholds) and the literal connected specialization
  (`strongEquitableVertexArboricity_nordhausGaddum_lower_iff_of_connected`, yielding $G \simeq P_4$
  with $2 \le k$).
