# On the Pythagorean Holes of Certain Graphs (`arXiv:1504.07714v1`)

Lean 4 formalization of Johan Kok, N. K. Sudev, and K. P. Chithra, *On the Pythagorean Holes of Certain Graphs* (`arXiv:1504.07714v1`, `Paper-3-Revised.tex`), proved in `namespace Papers.arxiv_1504_07714` under standard Lean axioms.

## Overview & Scope

This formalization covers every compiled definition, theorem, corollary, illustration, tabulated sequence, and boundary refinement in `Paper-3-Revised.tex` on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.cliqueFinset`, `SimpleGraph.chromaticNumber`, `SimpleGraph.indepNum`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.dominationNumber`, `PythagoreanTriple`, and `intervalIntegral`):

- **Core definitions** (`Defs.lean`): primitive holes (`3`-cliques), primitive hole number $h(G)$, primitive degree $d^p_G(v)$, ordered and primitive positive integer Pythagorean triples, Pythagorean holes $h^p(G)$, typed Pythagorean holes $h^p_t(G)$, set-graphs $G_{A^{(n)}}$, nested-attachment graphical embodiments of Pythagorean triples, and infinite and finite Jaco graphs of order $1$ ($J_\infty(1)$ and $J^*_n(1)$).
- **Graphical embodiments** (`Embodiment.lean`, `EmbodimentInvariants.lean`): order $n_3 + 1$, size $n_1 + n_2 + n_3 - 3$, order/size minimality, uniqueness up to isomorphism under nested external neighborhoods (Theorem 2.3), minimal non-uniqueness counterexample `altEmbodiment345` for $(3, 4, 5)$, Pythagorean hole count dichotomy ($h^p = 2$ for $(3, 4, 5)$ in Figure 2 vs. $h^p = 1$ for $(n_1, n_2, n_3) \ne (3, 4, 5)$ in Theorem 2.4), primitive hole number $h(G) = 2n_1 + n_2 - 5$ (Theorem 2.6), chromatic, independence, vertex covering, and domination numbers $\chi(G) = 4$, $\alpha(G) = n_3 - 2$, $\beta(G) = 3$, $\gamma(G) = 1$ (Theorem 2.7), and the two Euclidean semicircle and affine line integral identities (Illustrations 1 and 2).
- **Set-graphs** (`SetGraphs.lean`): vertex count $2^n - 1$, exact degree formula $2^n - 2^{n - |S|} - 1$, extremal degree relation $\Delta(G) = 2\,\delta(G)$ and uniqueness of the even-degree top vertex (Theorem 1.2), maximum clique size $2^{n-1}$ together with exact counts for $n \in \{2, 3\}$ and a counterexample showing at least $8 > 2\cdot 4 - 2$ maximum cliques at $n = 4$ (Theorem 1.3), strict degree triangle inequality (Lemma 3.1), and absence of Pythagorean holes $h^p(G_{A^{(n)}}) = 0$ (Theorem 3.2).
- **Jaco graphs** (`JacoGraphs.lean`, `JacoHoles.lean`): in-degree, out-degree, and forward-reach monotonicity in $J_\infty(1)$ and vertex degrees in $J^*_n(1)$; exact primitive hole recursion $h(J^*_{n+1}(1)) = h(J^*_n(1)) + \sum_{i=1}^{d^-(v_{n+1})-1} i$ (Theorem 4.7) and tight-reach Jaconian specialization with $n = 4$ boundary counterexample (Theorem 4.2); exact verification of all $35$ rows ($1 \le n \le 35$) of the adapted Fisher table; primitive hole scaling (Theorem 4.3); central (full-degree) typed Pythagorean holes, exact $(3, 4, 5)$ counts for $1 \le k \le 4$ and $8 \le n \le 39$ with boundary counterexamples at $n = 8, 9, 40$ and $k = 5$ (Corollaries 4.4 and 4.5, Theorem 4.6); primitive-triple decomposition (Theorem 4.8); and floor-division formulas (Corollary 4.9).

Where compiled statements in `Paper-3-Revised.tex` omit hypotheses needed for validity (such as nested external neighborhoods in Theorem 2.3, $n \le 3$ for the $2n - 2$ clique count in Theorem 1.3, tight Jaconian reach in Theorem 4.2, or central full-degree restriction and reach bounds in Corollaries 4.4, 4.5, 4.9 and Theorem 4.6), the formalization proves the sharp amended statements alongside compiling counterexamples; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-1504.07714.lean`](Papers/arxiv_1504_07714/): root umbrella importing all six paper modules.
- [`Papers/arxiv-1504.07714/Defs.lean`](Papers/arxiv_1504_07714/Defs.lean): primitive holes, Pythagorean holes, typed Pythagorean holes, set-graphs, graphical embodiments, and Jaco graphs of order `1` (Section 1, Definition 1.1; Section 2, Definitions 2.1 and 2.2; Section 4, Definition 4.1).
- [`Papers/arxiv-1504.07714/Embodiment.lean`](Papers/arxiv_1504_07714/Embodiment.lean): order, vertex degrees, size, minimality, nested uniqueness, and `(3, 4, 5)` non-uniqueness counterexample (Section 2, Theorems 2.3 and 2.5).
- [`Papers/arxiv-1504.07714/EmbodimentInvariants.lean`](Papers/arxiv_1504_07714/EmbodimentInvariants.lean): Pythagorean hole count dichotomy, primitive hole number, chromatic/independence/covering/domination numbers, and area-integral illustrations (Section 2, Figure 2, Theorems 2.4, 2.6, 2.7, Illustrations 1 and 2).
- [`Papers/arxiv-1504.07714/SetGraphs.lean`](Papers/arxiv_1504_07714/SetGraphs.lean): vertex count, degree bounds, maximum clique bounds and `n = 4` counterexample, degree triangle inequality, and absence of Pythagorean holes in set-graphs (Section 1, Theorems 1.2–1.3; Section 3, Lemma 3.1 and Theorem 3.2).
- [`Papers/arxiv-1504.07714/JacoGraphs.lean`](Papers/arxiv_1504_07714/JacoGraphs.lean): degree/reach monotonicity, primitive hole recursions, `n = 4` Jaconian counterexample, adapted Fisher table (`1 ≤ n ≤ 35`), and primitive hole scaling (Section 4, Theorems 4.2, 4.3, 4.7).
- [`Papers/arxiv-1504.07714/JacoHoles.lean`](Papers/arxiv_1504_07714/JacoHoles.lean): central typed Pythagorean holes, `(3, 4, 5)` counts and `n = 8, 9, 40` / `k = 5` counterexamples, primitive-triple decomposition, and floor-division formulas (Section 4, Corollaries 4.4, 4.5, 4.9 and Theorems 4.6, 4.8).
- `## Formalization Notes`: detailed mathematical notes and formalized counterexamples for boundary discrepancies in `arXiv:1504.07714v1`.

## Formalization Notes

The notes below record statements in Johan Kok, N. K. Sudev, and K. P. Chithra, *On the Pythagorean Holes of Certain Graphs* (`arXiv:1504.07714v1`, compiled source `Paper-3-Revised.tex`), that require additional hypotheses or domain restrictions to hold as stated, together with the corresponding Lean 4 counterexamples and amended theorems in `namespace Papers.arxiv_1504_07714`.

### 1. Maximum Clique Count of Set-Graphs for $n \ge 4$ (Section 1, Theorem 1.3)

- **Source location**: `Paper-3-Revised.tex:106-108` (Theorem 1.3, citing the Corrigendum to `[KS2]`).
- **Source claim**: A set-graph $G_{A^{(n)}}$ with $n \ge 2$ contains exactly $2n - 2$ largest complete subgraphs (cliques) $K_{2^{n-1}}$.
- **Note**: Every clique in $G_{A^{(n)}}$ ($n \ge 1$) has cardinality at most $2^{n-1}$ (since complementary subsets $S$ and $A^{(n)} \setminus S$ are disjoint and non-adjacent), and for $n = 2$ and $n = 3$ the count of $2^{n-1}$-cliques is indeed $2\cdot 2 - 2 = 2$ and $2\cdot 3 - 2 = 4$. However, for $n = 4$, $2n - 2 = 6$, whereas $G_{A^{(4)}}$ contains at least $8$ distinct cliques of maximum size $2^3 = 8$: the $4$ star families $\{S \subseteq A^{(4)} : i \in S\}$ and the $4$ threshold families $\{S \subseteq A^{(4)} : |S \setminus \{i\}| \ge 2\}$ for $i \in \{0, 1, 2, 3\}$ (any two subsets in the latter family have complements of size at most $1$ inside $A^{(4)} \setminus \{i\}$ of size $3$, so they intersect in at least $4 - 2 = 2$ elements).
- **Lean formalization (`SetGraphs.lean`)**:
  - `clique_card_le_setGraph`: upper bound $|C| \le 2^{|A|-1}$ for every clique $C$ of $G_A$.
  - `card_largestCliques_setGraphFin_two`, `card_largestCliques_setGraphFin_three`: exact counts $2$ and $4$ at $n = 2, 3$.
  - `eight_le_card_largestCliques_setGraphFin_four`: counterexample proving $8 \le |\{\text{cliques of size } 8 \text{ in } G_{A^{(4)}}\}|$.

### 2. Uniqueness of the Graphical Embodiment for $(3, 4, 5)$ (Section 2, Theorem 2.3)

- **Source location**: `Paper-3-Revised.tex:145-149` (Section 2, Definition 2.2) and `Paper-3-Revised.tex:151-156` (Section 2, Theorem 2.3).
- **Source claim**: There exists a unique graphical embodiment (minimal-order and minimal-size graph containing a Pythagorean hole of degrees $(n_1, n_2, n_3)$) for every Pythagorean triple of positive integers.
- **Note**: Existence (`graphicalEmbodiment n₁ n₂ n₃`) and minimality of order $n_3 + 1$ and size $n_1 + n_2 + n_3 - 3$ hold for every ordered Pythagorean triple $(n_1, n_2, n_3)$, and uniqueness up to graph isomorphism holds whenever the external neighborhoods of the core triangle $(v_1, v_2, v_3)$ are nested ($N_R(v_1) \subseteq N_R(v_2)$). Without the nested-attachment condition, uniqueness fails for $(3, 4, 5)$: attaching $v_4$ to $\{v_1, v_3\}$ and $v_5, v_6$ to $\{v_2, v_3\}$ yields a $6$-vertex, $9$-edge simple graph `altEmbodiment345` whose core triangle $\{v_1, v_2, v_3\}$ has degrees $(3, 4, 5)$, but which has only $h^p = 1$ Pythagorean hole rather than $h^p(\text{graphicalEmbodiment } 3\ 4\ 5) = 2$, and is therefore non-isomorphic to `graphicalEmbodiment 3 4 5`. (In the proof of Theorem 2.5 at `Paper-3-Revised.tex:192`, the degree of vertices in $V_2$ is also printed as $3$ instead of $2$ before the sum $2(n_2 - n_1)$.)
- **Lean formalization (`Embodiment.lean`, `EmbodimentInvariants.lean`)**:
  - `graphicalEmbodiment_has_pythagoreanHole`, `graphicalEmbodiment_min_order_and_size`, `graphicalEmbodiment_unique_nested`: existence, exact lower bounds on order and size, and uniqueness up to isomorphism under nested external neighborhoods.
  - `altEmbodiment345`, `altEmbodiment345_card_edges`, `altEmbodiment345_has_pythagoreanHole`, `pythagoreanHoleNumber_altEmbodiment345`, `altEmbodiment345_not_iso_graphicalEmbodiment`: non-isomorphic minimal counterexample on `Fin 6`.

### 3. Jaconian Primitive Hole Recursion at $n = 4$ (Section 4, Theorem 4.2)

- **Source location**: `Paper-3-Revised.tex:298-300` (Section 4, Theorem 4.2, citing `[KS1]`).
- **Source claim**: For $J^*_n(1)$ ($n \ge 4$) with Jaconian vertex $v_i$, $h(J^*_{n+1}(1)) = h(J^*_n(1)) + \sum_{j=1}^{(n-i)-1} ((n - i) - j)$.
- **Note**: Because $d^-(v_{n+1}) = |\{k \in \{1, \dots, n\} : 2k - d^-(v_k) \ge n + 1\}|$, the identity $d^-(v_{n+1}) = n - i$ holds precisely when the Jaconian vertex $v_i$ satisfies the tight-reach condition $2i - d^-(v_i) = n$. At $n = 4$, the Jaconian vertex is $v_3$ with $2\cdot 3 - d^-(v_3) = 6 - 1 = 5 > 4$, so $d^-(v_5) = 2 \ne 4 - 3 = 1$; the formula yields $\sum_{j=1}^{0} (1 - j) = 0$, whereas $h(J^*_5(1)) - h(J^*_4(1)) = 1 - 0 = 1$. As noted at `Paper-3-Revised.tex:423`, Theorem 4.7 supplies the unconditional recursion $h(J^*_{n+1}(1)) = h(J^*_n(1)) + \sum_{i=1}^{d^-(v_{n+1})-1} i$.
- **Lean formalization (`JacoGraphs.lean`)**:
  - `primitiveHoleNumber_jacoGraph_succ`: unconditional recursion (Theorem 4.7).
  - `primitiveHoleNumber_jacoGraph_jaconian`: amended Theorem 4.2 under the tight-reach hypothesis $2i - d^-(v_i) = n$.
  - `jaconian_formula_counterexample_four`: counterexample at $n = 4, i = 3$.

### 4. Non-Central Boundary Pythagorean Holes and Uniqueness Range in $J^*_n(1)$ (Section 4, Corollaries 4.4 and 4.5)

- **Source location**: `Paper-3-Revised.tex:321-333` (Section 4, Corollary 4.4 and Corollary 4.5).
- **Source claim**:
  1. For $n = 5k + d^+(v_{5k})$ with $3k + d^+(v_{3k}) \ge 5k$, $h^p_{t_1}(J^*_n(1)) = k$ (Corollary 4.4).
  2. The graphs $J^*_n(1)$ for $8 \le n \le 15$ are the only Jaco graphs with a unique Pythagorean hole (Corollary 4.5).
- **Note**: In $J^*_n(1)$, vertices near the end of $\{v_1, \dots, v_n\}$ have truncated degrees $n - d^+(v_r)$ rather than their asymptotic degrees $r$. At $n = 8$ and $n = 9$, in addition to the central $(3, 4, 5)$-triangle $\{v_3, v_4, v_5\}$, boundary vertices produce two further $(3, 4, 5)$-triangles: $\{v_5, v_6, v_8\}$ and $\{v_5, v_7, v_8\}$ in $J^*_8(1)$ (degrees $(5, 4, 3)$), and $\{v_6, v_7, v_9\}$ and $\{v_6, v_8, v_9\}$ in $J^*_9(1)$ (degrees $(5, 4, 3)$), giving $h^p(J^*_8(1)) = h^p(J^*_9(1)) = 3$. The true uniqueness range is $10 \le n \le 15$, while Corollary 4.4 counts *central* Pythagorean holes (whose vertices have reached their full asymptotic degrees $d_{J^*_n(1)}(v_r) = r$). Furthermore, the reachability hypothesis $3k + d^+(v_{3k}) \ge 5k$ holds if and only if $1 \le k \le 4$, failing at $k = 5$ where $3\cdot 5 + d^+(v_{15}) = 24 < 25$.
- **Lean formalization (`JacoHoles.lean`)**:
  - `centralPythagoreanHoleNumberOfType_three_four_five_exact`: amended Corollary 4.4 for central $(3, 4, 5)$-holes.
  - `three_four_five_reach_iff`, `three_four_five_reach_counterexample_five`: exact characterization $1 \le k \le 4$ and counterexample at $k = 5$.
  - `pythagoreanHoleNumber_jacoGraph_eight`, `pythagoreanHoleNumber_jacoGraph_nine`: counterexamples proving $h^p(J^*_8(1)) = 3$ and $h^p(J^*_9(1)) = 3$.
  - `pythagoreanHoleNumber_jacoGraph_eq_zero_of_le_seven`, `pythagoreanHoleNumber_jacoGraph_eq_one_of_ten_to_fifteen`, `two_le_pythagoreanHoleNumber_jacoGraph_of_sixteen_le`: exact classification showing $10 \le n \le 15$ is the unique range with $h^p(J^*_n(1)) = 1$.

### 5. Asymptotic Failure of the Floor-Division Formulas at $n \ge 40$ (Section 4, Theorem 4.6 and Corollary 4.9)

- **Source location**: `Paper-3-Revised.tex:335-340` (Section 4, Theorem 4.6) and `Paper-3-Revised.tex:445-447` (Section 4, Corollary 4.9).
- **Source claim**: For $n \ge 8$, $h^p_{t_1}(J^*_n(1)) = k$ when $5k + d^+(v_{5k}) \le n < 5(k+1) + d^+(v_{5(k+1)})$ and $h^p_{t_1}(J^*_n(1)) = \lfloor n / 8 \rfloor$ (printed as $h^p_{t_i}$ in `Paper-3-Revised.tex:336`); more generally, $h^p_{t_i}(J^*_n(1)) = \lfloor n / (c_\alpha + d^+(v_{c_\alpha})) \rfloor$ for any Pythagorean triple $(a_\alpha, b_\alpha, c_\alpha)$ (Corollary 4.9).
- **Note**: For central $(3, 4, 5)$-holes, the interval formula holds for $1 \le k \le 4$ and coincides with $\lfloor n / 8 \rfloor$ on $8 \le n \le 39$, because $5k + d^+(v_{5k}) = 8k$ for $k \in \{1, 2, 3, 4\}$. For $k = 5$, however, $5\cdot 5 + d^+(v_{25}) = 25 + 16 = 41 > 40$ (and $3\cdot 5 + d^+(v_{15}) = 24 < 25$), so at $n = 40$ we have $\lfloor 40 / 8 \rfloor = 5$ whereas `centralPythagoreanHoleNumberOfType 40 3 4 5 = 4`. Likewise, Corollary 4.9 requires restricting to central holes and assuming both reachability ($l \cdot c \le l \cdot a + d^+(v_{la})$) and non-drift ($l \cdot c + d^+(v_{lc}) \le n$) up to $q = \lfloor n / (c + d^+(v_c)) \rfloor$. (In the adapted Fisher table header at `Paper-3-Revised.tex:347`, $h(J^*_i(1))$ vs. $h^p_{t_1}(J^*_n(1))$ also uses two dummy index letters $i$ and $n$ for the row index.)
- **Lean formalization (`JacoHoles.lean`)**:
  - `centralPythagoreanHoleNumberOfType_three_four_five_interval`, `centralPythagoreanHoleNumberOfType_three_four_five_eq_div_eight`: amended Theorem 4.6 on $1 \le k \le 4$ and $8 \le n \le 39$.
  - `centralPythagoreanHoleNumberOfType_three_four_five_forty_counterexample`: counterexample at $n = 40$ proving $h^p_{\mathrm{central},(3,4,5)}(J^*_{40}(1)) = 4 \ne 5 = \lfloor 40 / 8 \rfloor$.
  - `centralPythagoreanHoleNumberOfType_eq_div`: amended Corollary 4.9 under explicit reachability and threshold hypotheses.

## Source & Attribution

- **Title**: *On the Pythagorean Holes of Certain Graphs*
- **Author(s)**: Johan Kok, N. K. Sudev, K. P. Chithra
- **Copyright**: Copyright © 2015 Johan Kok, N. K. Sudev, K. P. Chithra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1504.07714 (`arXiv:1504.07714v1`); arXiv math.GM (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
