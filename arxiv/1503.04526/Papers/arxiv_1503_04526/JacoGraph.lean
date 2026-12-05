module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, "The Primitive Hole
   Number of Certain Graphs", arXiv:1503.04526v1, https://arxiv.org/abs/1503.04526v1. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_1503_04526.PrimitiveHole

/-!
# Jaco Graphs and Their Primitive Hole Numbers

This module formalizes Section 3 and the Jaco-graph results of Section 4 of Johan Kok and
N. K. Sudev, *A study on the Primitive Holes of Certain Graphs* (`arXiv:1503.04526v1`), under
standard Lean axioms.

We construct the infinite Jaco digraph $J_\infty(1)$ on positive integers `ℕ+` without circularity
via structural recursion on the vertex index, immediately proving that the recursively defined
in-degree function agrees with `(infiniteJacoDigraph.inNeighborSet i).ncard` and yields the exact
self-referential arc characterization of $J_\infty(1)$. From this we derive the strict monotonicity
of the reach sequence $2i - d^-(v_i)$, monotonicity of in-degrees, the three fundamental properties
of $J_\infty(1)$, the finite Jaco digraphs $J_n(1)$ and underlying simple graphs $J_n^\ast(1)$ on
`JacoVert n`, connectedness, Jaconian and prime Jaconian vertices, the clique property of the Hope
subgraph, the recursive formula for $h(J_{n+1}^\ast(1))$, the universal out-neighborhood clique
decomposition of primitive holes, counterexamples on $J_4^\ast(1)$ and $J_7^\ast(1)$ for the
source's non-prime and linear out-degree summand discrepancies, sharp binomial repairs valid for
all $n$, and an intended-domain joint non-vacuity witness on $J_7^\ast(1)$.

## Main declarations

- **Infinite Jaco digraph and fundamental properties**: `jacoInDegree`, `jacoReach`,
  `infiniteJacoDigraph`, `ncard_inNeighborSet_infiniteJacoDigraph`, `infiniteJacoDigraph_adj_iff`,
  `jacoReach_strictMono`, `jacoInDegree_mono`, `infiniteJacoDigraph_lt_of_adj`,
  `infiniteJacoDigraph_adj_of_between`, `ncard_outNeighborSet_infiniteJacoDigraph`,
  `ncard_neighborSet_infiniteJacoDigraph`.
- **Finite Jaco digraphs and underlying graphs**: `JacoVert`, `jacoVertEquivFin`, `card_jacoVert`,
  `jacoDigraph`, `jacoGraph`, `isOrientationOf_jacoDigraph`, `inDegree_jacoDigraph`,
  `outDegree_jacoDigraph`, `degree_jacoGraph_eq`, `degree_jacoGraph_le`, `jacoGraph_connected`.
- **Jaconian vertices, prime Jaconian vertex, and Hope subgraph**: `jaconianVertices`,
  `IsPrimeJaconianVertex`, `primeJaconianVertex`, `isPrimeJaconianVertex_primeJaconianVertex`,
  `IsPrimeJaconianVertex.eq`, `isPrimeJaconianVertex_iff_jacoReach`,
  `maxDegree_jacoGraph_eq_of_isPrimeJaconianVertex`, `hopeSubgraph`, `isClique_hopeSet`.
- **Recursive primitive hole formula and non-prime counterexample**:
  `primitiveHoleNum_jacoGraph_succ_of_two_le`, `primitiveHoleNum_jacoGraph_succ`,
  `jacoGraph_four_nonprime_jaconian_counterexample`.
- **Out-neighborhood clique formula, closed-form sums, and counterexamples**:
  `isClique_outNeighborSet_jacoDigraph`, `primitiveHoleNum_jacoGraph_eq_sum_choose_outDegree`,
  `jacoGraph_seven_counterexample_sum_outDegree_sub_one`,
  `primitiveHoleNum_jacoGraph_eq_choose_add_sum_choose`,
  `jacoGraph_seven_counterexample_choose_add_sum_sub_one`,
  `jacoGraph_seven_intended_domain_witness`.

## Source correspondence

- Definition 3.1 (`main.tex`, lines 194–196 & 210–214): `jacoInDegree`, `infiniteJacoDigraph`,
  `ncard_inNeighborSet_infiniteJacoDigraph`, `infiniteJacoDigraph_adj_iff`, `JacoVert`,
  `jacoDigraph`, `jacoGraph`.
- Definition 3.2 (`main.tex`, lines 198–200): `jaconianVertices`, `IsPrimeJaconianVertex`,
  `primeJaconianVertex`.
- Fundamental properties 1–3 & finite degree bound (`main.tex`, lines 202–211):
  `infiniteJacoDigraph_lt_of_adj`, `infiniteJacoDigraph_adj_of_between`,
  `ncard_neighborSet_infiniteJacoDigraph`, `degree_jacoGraph_le`, `jacoGraph_connected`.
- Hope subgraph (`main.tex`, line 218): `hopeSubgraph`, `isClique_hopeSet`.
- Theorem 3.3 (`main.tex`, lines 222–240): `primitiveHoleNum_jacoGraph_succ`,
  `primitiveHoleNum_jacoGraph_succ_of_two_le`,
  `jacoGraph_four_nonprime_jaconian_counterexample`.
- Theorem 4.5 (`main.tex`, lines 299–308):
  `jacoGraph_seven_counterexample_sum_outDegree_sub_one`,
  `primitiveHoleNum_jacoGraph_eq_sum_choose_outDegree`.
- Theorem 4.8 (`main.tex`, lines 330–335):
  `jacoGraph_seven_counterexample_choose_add_sum_sub_one`,
  `primitiveHoleNum_jacoGraph_eq_choose_add_sum_choose`.

## Formalization notes

- **Theorem 3.3 (`arXiv:1503.04526v1`, `main.tex`, lines 222–240)**: Line 223 states the recurrence
  for a finite Jaco graph $J_n(1)$ "with Jaconian vertex $v_i$", whereas the abstract (line 43),
  the Hope subgraph definition (line 218), and the first sentence of the proof (line 226) specify
  the *prime* Jaconian vertex $v_i$. On the connected graph $J_4^\ast(1)$ (`n = 4`), degrees are
  $(1, 2, 2, 1)$, so $v_3$ is a non-prime Jaconian vertex, yet $h(J_5^\ast(1)) = 1$ while
  $h(J_4^\ast(1)) + \sum_{j=1}^{(4-3)-1} ((4-3) - j) = 0 + 0 = 0$
  (`jacoGraph_four_nonprime_jaconian_counterexample`). With the prime Jaconian vertex $v_i$, the
  recurrence holds for all $n \ge 4$ (`primitiveHoleNum_jacoGraph_succ`, and more generally for all
  $n \ge 2$ in `primitiveHoleNum_jacoGraph_succ_of_two_le`).
- **Theorem 4.5 (`arXiv:1503.04526v1`, `main.tex`, lines 299–308)**: The statement writes
  $h(J_n^\ast(1)) = \sum_{d^+_{J_n(1)}(v_j) \ge 2} (d^+_{J_n(1)}(v_j) - 1)$ for $n \ge 5$. Because
  the out-neighborhood of each vertex $v_j$ in $J_n(1)$ induces a clique in $J_n^\ast(1)$
  (`isClique_outNeighborSet_jacoDigraph`), a vertex $v_j$ is the minimum-index vertex of
  $\binom{d^+_{J_n(1)}(v_j)}{2}$ triangles rather than $d^+_{J_n(1)}(v_j) - 1$ once
  $d^+_{J_n(1)}(v_j) \ge 3$. On the connected graph $J_7^\ast(1)$ ($n = 7 \ge 5$), vertex $v_4$
  has out-degree $3$, giving $h(J_7^\ast(1)) = 5$ whereas $\sum (d^+ - 1) = 4$
  (`jacoGraph_seven_counterexample_sum_outDegree_sub_one`). Replacing $d^+ - 1$ by $\binom{d^+}{2}$
  gives the exact identity for all $n$ (`primitiveHoleNum_jacoGraph_eq_sum_choose_outDegree`).
- **Theorem 4.8 (`arXiv:1503.04526v1`, `main.tex`, lines 330–335)**: The formula
  $h(J_n^\ast(1)) = \binom{n - i}{3} + \sum_{d^+_{J_n(1)}(v_j) \ge 2,\, j \le i} (d^+ - 1)$
  inherits the linear summand $d^+ - 1$ from Section 4. On $J_7^\ast(1)$ ($n = 7 \ge 5$), every
  Jaconian vertex ($v_4$ and $v_5$) evaluates the right-hand side to $4 \ne 5 = h(J_7^\ast(1))$
  (`jacoGraph_seven_counterexample_choose_add_sum_sub_one`). Replacing $d^+ - 1$ by
  $\binom{d^+}{2}$ yields an exact formula valid for all $n$ and every Jaconian vertex $v_i$
  (`primitiveHoleNum_jacoGraph_eq_choose_add_sum_choose`).
-/

public section

namespace Papers.arxiv_1503_04526

open SimpleGraph Finset

/-! ### 1. Infinite Jaco Digraph $J_\infty(1)$ -/

@[simp]
private theorem coe_one_pnat : ((1 : ℕ+) : ℕ) = 1 := rfl

@[simp]
private theorem coe_add_one_pnat (i : ℕ+) : ((i + 1 : ℕ+) : ℕ) = (i : ℕ) + 1 := rfl

/-- Total structural lookup in a list of natural numbers, defaulting to `0` out of bounds. -/
private def listLookup : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => listLookup as k

private theorem listLookup_append_left :
    ∀ (l : List ℕ) (x idx : ℕ), idx < l.length → listLookup (l ++ [x]) idx = listLookup l idx
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: as, x, k + 1, h => listLookup_append_left as x k (Nat.lt_of_succ_lt_succ h)

private theorem listLookup_append_length :
    ∀ (l : List ℕ) (x : ℕ), listLookup (l ++ [x]) l.length = x
  | [], _ => rfl
  | _ :: as, x => listLookup_append_length as x

/-- Structural prefix table `[d^-(v_1), ..., d^-(v_m)]` of in-degrees in $J_\infty(1)$, computed by
pure structural recursion on `m` so kernel evaluation is immediate. -/
private def jacoInDegreePrefix : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let prev := jacoInDegreePrefix m
    prev ++ [#((Finset.range m).filter fun idx ↦
      m + 1 ≤ 2 * (idx + 1) - listLookup prev idx)]

private theorem length_jacoInDegreePrefix (m : ℕ) : (jacoInDegreePrefix m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [jacoInDegreePrefix, ih]

private theorem listLookup_jacoInDegreePrefix_eq {m n idx : ℕ} (hidx : idx < m) (hmn : m ≤ n) :
    listLookup (jacoInDegreePrefix n) idx = listLookup (jacoInDegreePrefix m) idx := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    rw [jacoInDegreePrefix, listLookup_append_left _ _ _
      (by rw [length_jacoInDegreePrefix]; exact lt_of_lt_of_le hidx hmk), ih]

/-- The finset of positive integers strictly smaller than `i`. -/
private def pnatIio (i : ℕ+) : Finset ℕ+ :=
  (Finset.range ((i : ℕ) - 1)).map
    ⟨fun idx ↦ ⟨idx + 1, Nat.succ_pos idx⟩,
      fun _ _ h ↦ by injection h with h'; omega⟩

private theorem mem_pnatIio {k i : ℕ+} : k ∈ pnatIio i ↔ k < i := by
  simp only [pnatIio, mem_map, mem_range]
  refine ⟨fun ⟨idx, hidx, hk⟩ ↦ ?_, fun hki ↦ ?_⟩
  · have hval : (k : ℕ) = idx + 1 := congrArg PNat.val hk.symm
    have hipos := i.pos
    change (k : ℕ) < (i : ℕ)
    omega
  · change (k : ℕ) < (i : ℕ) at hki
    have hkpos := k.pos
    exact ⟨(k : ℕ) - 1, by omega, Subtype.ext (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega)⟩

private theorem card_pnatIio (i : ℕ+) : #(pnatIio i) = (i : ℕ) - 1 := by
  simp [pnatIio]

/-- The in-degree $d^-(v_i)$ of vertex $v_i$ ($i \in \mathbb{N}^+$) in the infinite Jaco digraph
$J_\infty(1)$, defined recursively over smaller indices. -/
def jacoInDegree (i : ℕ+) : ℕ :=
  listLookup (jacoInDegreePrefix (i : ℕ)) ((i : ℕ) - 1)

/-- The upper reach $2i - d^-(v_i)$ of outgoing arcs from vertex $v_i$ in $J_\infty(1)$. -/
@[expose]
def jacoReach (i : ℕ+) : ℕ :=
  2 * (i : ℕ) - jacoInDegree i

/-- Definitional expansion of `jacoReach`. -/
theorem jacoReach_def (i : ℕ+) : jacoReach i = 2 * (i : ℕ) - jacoInDegree i := rfl

/-- The finset of incoming neighbors of `i` in $J_\infty(1)$. -/
private def jacoInFinset (i : ℕ+) : Finset ℕ+ :=
  (pnatIio i).filter fun k ↦ (i : ℕ) ≤ jacoReach k

private theorem mem_jacoInFinset {k i : ℕ+} :
    k ∈ jacoInFinset i ↔ k < i ∧ (i : ℕ) ≤ jacoReach k := by
  rw [jacoInFinset, mem_filter, mem_pnatIio]

/-- Recursive characterization of `jacoInDegree i` as the number of `k < i` with
`(i : ℕ) ≤ 2 * (k : ℕ) - jacoInDegree k`. -/
theorem jacoInDegree_def (i : ℕ+) :
    jacoInDegree i =
      #((Finset.Ico 1 (i : ℕ)).attach.filter fun k ↦
        (i : ℕ) ≤ 2 * k.1 - jacoInDegree ⟨k.1, Nat.pos_of_ne_zero
          (by have := (Finset.mem_Ico.mp k.2).1; omega)⟩) := by
  obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 1 := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
  have hlookup : jacoInDegree i =
      #((Finset.range m).filter fun idx ↦
        m + 1 ≤ 2 * (idx + 1) - listLookup (jacoInDegreePrefix m) idx) := by
    change listLookup (jacoInDegreePrefix (i : ℕ)) ((i : ℕ) - 1) = _
    rw [hm, Nat.add_sub_cancel, jacoInDegreePrefix]
    simpa [length_jacoInDegreePrefix m] using
      listLookup_append_length (jacoInDegreePrefix m)
        (#((Finset.range m).filter fun idx ↦
          m + 1 ≤ 2 * (idx + 1) - listLookup (jacoInDegreePrefix m) idx))
  rw [hlookup]
  refine Finset.card_bij
    (fun idx hidx ↦ ⟨idx + 1, Finset.mem_Ico.mpr
      ⟨Nat.succ_pos idx, by have := Finset.mem_range.mp (mem_filter.mp hidx).1; omega⟩⟩)
    (fun idx hidx ↦ by
      rcases mem_filter.mp hidx with ⟨hmem, hreach⟩
      have hlt : idx < m := Finset.mem_range.mp hmem
      have hdeg : jacoInDegree ⟨idx + 1, Nat.succ_pos idx⟩ =
          listLookup (jacoInDegreePrefix m) idx := by
        change listLookup (jacoInDegreePrefix (idx + 1)) idx = _
        rw [listLookup_jacoInDegreePrefix_eq (Nat.lt_succ_self idx) (Nat.succ_le_of_lt hlt)]
      exact mem_filter.mpr ⟨mem_attach _ _, by simpa [hm, hdeg] using hreach⟩)
    (fun a _ b _ hab ↦ by
      have hval : a + 1 = b + 1 := congrArg Subtype.val hab
      omega)
    (fun k hk ↦ by
      rcases Finset.mem_Ico.mp k.2 with ⟨hk1, hklt⟩
      have hreach := (mem_filter.mp hk).2
      have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (by omega)
      let idx := k.1 - 1
      have hidx_lt : idx < m := by omega
      have hk_eq : idx + 1 = k.1 := by omega
      have hdeg : listLookup (jacoInDegreePrefix m) idx = jacoInDegree ⟨k.1, hkpos⟩ := by
        change _ = listLookup (jacoInDegreePrefix k.1) (k.1 - 1)
        rw [← hk_eq, Nat.add_sub_cancel]
        exact listLookup_jacoInDegreePrefix_eq (Nat.lt_succ_self idx)
          (Nat.succ_le_of_lt hidx_lt)
      refine ⟨idx, mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt, ?_⟩, Subtype.ext hk_eq⟩
      simpa [hm, hk_eq, hdeg] using hreach)

private theorem jacoInDegree_eq_card_jacoInFinset (i : ℕ+) :
    jacoInDegree i = #(jacoInFinset i) := by
  rw [jacoInDegree_def]
  refine Finset.card_bij
    (fun k _ ↦ (⟨k.1, Nat.pos_of_ne_zero (by have := (Finset.mem_Ico.mp k.2).1; omega)⟩ : ℕ+))
    (fun k hk ↦ by
      rcases Finset.mem_Ico.mp k.2 with ⟨_, hklt⟩
      have hreach := (mem_filter.mp hk).2
      exact mem_jacoInFinset.mpr ⟨hklt, hreach⟩)
    (fun a _ b _ hab ↦ Subtype.ext (congrArg PNat.val hab))
    (fun p hp ↦ by
      rcases mem_jacoInFinset.mp hp with ⟨hplt, hpr⟩
      have hmem : (p : ℕ) ∈ Finset.Ico 1 (i : ℕ) := Finset.mem_Ico.mpr ⟨p.pos, hplt⟩
      have hp_eq : (⟨(p : ℕ), p.pos⟩ : ℕ+) = p := Subtype.ext rfl
      refine ⟨⟨(p : ℕ), hmem⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
      simpa [jacoReach_def, hp_eq] using hpr)

/-- The infinite Jaco digraph $J_\infty(1)$ on positive integers `ℕ+`, with a directed arc from `i`
to `j` whenever `i < j` and `(j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree i`. -/
@[expose]
def infiniteJacoDigraph : Digraph ℕ+ where
  Adj i j := i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree i

/-- Definitional expansion of `infiniteJacoDigraph`. -/
theorem infiniteJacoDigraph_def :
    infiniteJacoDigraph = ⟨fun i j ↦ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree i⟩ := rfl

/-- Adjacency in `infiniteJacoDigraph` in terms of `jacoInDegree`. -/
@[simp, grind =]
theorem infiniteJacoDigraph_adj (i j : ℕ+) :
    infiniteJacoDigraph.Adj i j ↔ i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree i := Iff.rfl

/-- Computable decidability of adjacency in `infiniteJacoDigraph`. -/
instance instDecidableRelInfiniteJacoDigraphAdj : DecidableRel infiniteJacoDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - jacoInDegree i))

private theorem coe_jacoInFinset (i : ℕ+) :
    (jacoInFinset i : Set ℕ+) = infiniteJacoDigraph.inNeighborSet i := by
  ext k
  simp [mem_jacoInFinset, jacoReach_def]

/-- The recursively defined `jacoInDegree i` equals the cardinality of the incoming neighborhood of
`i` in `infiniteJacoDigraph`. -/
@[simp]
theorem ncard_inNeighborSet_infiniteJacoDigraph (i : ℕ+) :
    (infiniteJacoDigraph.inNeighborSet i).ncard = jacoInDegree i := by
  rw [← coe_jacoInFinset, Set.ncard_coe_finset, jacoInDegree_eq_card_jacoInFinset]

/-- Exact self-referential arc characterization for $J_\infty(1)$: there is a directed arc `(i, j)`
if and only if `i < j` and `(j : ℕ) ≤ 2 * (i : ℕ) - d^-(v_i)`, where `d^-(v_i)` is the actual
in-neighborhood cardinality in `infiniteJacoDigraph`. -/
theorem infiniteJacoDigraph_adj_iff (i j : ℕ+) :
    infiniteJacoDigraph.Adj i j ↔
      i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - (infiniteJacoDigraph.inNeighborSet i).ncard := by
  rw [ncard_inNeighborSet_infiniteJacoDigraph, infiniteJacoDigraph_adj]

/-- Every arc of `infiniteJacoDigraph` goes strictly upwards (`i < j`), so `infiniteJacoDigraph` is
an oriented (asymmetric) digraph. -/
theorem isOriented_infiniteJacoDigraph : infiniteJacoDigraph.IsOriented :=
  fun _ _ hij hji ↦ lt_asymm hij.1 hji.1

/-- `infiniteJacoDigraph` has no self-loops. -/
theorem isLoopless_infiniteJacoDigraph : infiniteJacoDigraph.IsLoopless :=
  isOriented_infiniteJacoDigraph.isLoopless

/-! ### 2. Fundamental Properties of $J_\infty(1)$ -/

/-- Every vertex $v_i$ of $J_\infty(1)$ has in-degree at most $i - 1$. -/
theorem jacoInDegree_le_pred (i : ℕ+) : jacoInDegree i ≤ (i : ℕ) - 1 := by
  rw [jacoInDegree_eq_card_jacoInFinset, ← card_pnatIio]
  exact card_filter_le _ _

/-- Every vertex $v_i$ of $J_\infty(1)$ reaches at least $v_{i+1}$: `i + 1 ≤ jacoReach i`. -/
theorem succ_le_jacoReach (i : ℕ+) : (i : ℕ) + 1 ≤ jacoReach i := by
  have hle := jacoInDegree_le_pred i
  have hpos := i.pos
  rw [jacoReach_def]
  omega

/-- Every consecutive pair `(i, i + 1)` is an arc in `infiniteJacoDigraph`. -/
theorem infiniteJacoDigraph_adj_succ (i : ℕ+) : infiniteJacoDigraph.Adj i (i + 1) := by
  rw [infiniteJacoDigraph_adj, ← jacoReach_def]
  refine ⟨?_, ?_⟩
  · change (i : ℕ) < ((i + 1 : ℕ+) : ℕ)
    rw [coe_add_one_pnat]
    exact Nat.lt_succ_self _
  · rw [coe_add_one_pnat]
    exact succ_le_jacoReach i

/-- Advancing from $v_i$ to $v_{i+1}$ increases the in-degree by at most $1$. -/
theorem jacoInDegree_succ_le (i : ℕ+) : jacoInDegree (i + 1) ≤ jacoInDegree i + 1 := by
  rw [jacoInDegree_eq_card_jacoInFinset, jacoInDegree_eq_card_jacoInFinset]
  have hnot : i ∉ jacoInFinset i := fun h ↦ lt_irrefl i (mem_jacoInFinset.mp h).1
  rw [← card_insert_of_notMem hnot]
  refine card_le_card fun k hk ↦ ?_
  rw [mem_jacoInFinset, coe_add_one_pnat] at hk
  have hklt : (k : ℕ) < (i : ℕ) + 1 := hk.1
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hklt) with heq | hlt
  · have hki : k = i := Subtype.ext heq
    rw [hki]
    exact mem_insert_self i _
  · exact mem_insert_of_mem (mem_jacoInFinset.mpr ⟨hlt, by omega⟩)

/-- The reach sequence satisfies `jacoReach i < jacoReach (i + 1)`. -/
theorem jacoReach_lt_succ (i : ℕ+) : jacoReach i < jacoReach (i + 1) := by
  have h1 := jacoInDegree_le_pred i
  have h2 := jacoInDegree_le_pred (i + 1)
  have h3 := jacoInDegree_succ_le i
  have hpos := i.pos
  rw [coe_add_one_pnat] at h2
  rw [jacoReach_def, jacoReach_def, coe_add_one_pnat]
  omega

/-- The reach function $i \mapsto 2i - d^-(v_i)$ is strictly increasing on `ℕ+`. -/
theorem jacoReach_strictMono : StrictMono jacoReach := by
  suffices h : ∀ (m : ℕ) (i j : ℕ+), (j : ℕ) = m → i < j → jacoReach i < jacoReach j from
    fun i j hij ↦ h (j : ℕ) i j rfl hij
  intro m
  induction m with
  | zero =>
    intro i j hj _
    exact absurd hj (Nat.ne_of_gt j.pos)
  | succ m ih =>
    intro i j hj hij
    have hlt : (i : ℕ) < m + 1 := hj ▸ hij
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by have := i.pos; omega)
    let j' : ℕ+ := ⟨m, hm_pos⟩
    have hj_eq : j = j' + 1 := Subtype.ext (by change (j : ℕ) = m + 1; exact hj)
    rw [hj_eq]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with heq | hlt'
    · have hij' : i = j' := Subtype.ext heq
      exact hij' ▸ jacoReach_lt_succ j'
    · exact (ih i j' rfl hlt').trans (jacoReach_lt_succ j')

/-- Exact in-degree step identity: `jacoInDegree (i + 1)` plus the number of predecessors with
`jacoReach k = i` equals `jacoInDegree i + 1`. -/
private theorem jacoInDegree_succ_step (i : ℕ+) :
    jacoInDegree (i + 1) + #((jacoInFinset i).filter fun k ↦ jacoReach k = (i : ℕ)) =
      jacoInDegree i + 1 := by
  set S := (jacoInFinset i).filter fun k ↦ jacoReach k = (i : ℕ)
  have hsub : S ⊆ jacoInFinset i := filter_subset _ _
  have hnot : i ∉ jacoInFinset i \ S := fun h ↦
    lt_irrefl i (mem_jacoInFinset.mp (mem_sdiff.mp h).1).1
  have heq : jacoInFinset (i + 1) = insert i (jacoInFinset i \ S) := by
    ext k
    simp only [S, mem_jacoInFinset, mem_insert, mem_sdiff, mem_filter, coe_add_one_pnat]
    constructor
    · rintro ⟨hklt, hkr⟩
      have hklt_nat : (k : ℕ) < (i : ℕ) + 1 := hklt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hklt_nat) with heq | hlt
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr ⟨⟨hlt, by omega⟩, fun ⟨_, hr⟩ ↦ by omega⟩
    · rintro (hki | ⟨⟨hklt, hkr⟩, hne⟩)
      · rw [hki]
        exact ⟨Nat.lt_succ_self (i : ℕ), succ_le_jacoReach i⟩
      · have hkr' : jacoReach k ≠ (i : ℕ) := fun hr ↦ hne ⟨⟨hklt, hkr⟩, hr⟩
        exact ⟨Nat.lt_succ_of_lt hklt, by omega⟩
  rw [jacoInDegree_eq_card_jacoInFinset (i + 1), jacoInDegree_eq_card_jacoInFinset i, heq,
    card_insert_of_notMem hnot]
  have hsdiff := card_sdiff_add_card_eq_card hsub
  omega

/-- Every vertex $v_i$ satisfies `jacoInDegree i ≤ jacoInDegree (i + 1)`. -/
theorem jacoInDegree_le_succ (i : ℕ+) : jacoInDegree i ≤ jacoInDegree (i + 1) := by
  have hstep := jacoInDegree_succ_step i
  have hle1 : #((jacoInFinset i).filter fun k ↦ jacoReach k = (i : ℕ)) ≤ 1 := by
    refine card_le_one_iff.mpr fun {a b} ha hb ↦ ?_
    exact jacoReach_strictMono.injective
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  omega

/-- The in-degree function $i \mapsto d^-(v_i)$ is monotone on `ℕ+`. -/
theorem jacoInDegree_mono : Monotone jacoInDegree := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · suffices h : ∀ (m : ℕ) (a b : ℕ+), (b : ℕ) = m → a < b → jacoInDegree a ≤ jacoInDegree b from
      h (j : ℕ) i j rfl hlt
    intro m
    induction m with
    | zero =>
      intro a b hb _
      exact absurd hb (Nat.ne_of_gt b.pos)
    | succ m ih =>
      intro a b hb hab
      have hlt' : (a : ℕ) < m + 1 := hb ▸ hab
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by have := a.pos; omega)
      let b' : ℕ+ := ⟨m, hm_pos⟩
      have hb_eq : b = b' + 1 := Subtype.ext (by change (b : ℕ) = m + 1; exact hb)
      rw [hb_eq]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt') with heq | hlt''
      · have hab' : a = b' := Subtype.ext heq
        exact hab' ▸ jacoInDegree_le_succ b'
      · exact (ih a b' rfl hlt'').trans (jacoInDegree_le_succ b')

/-- Advancing from $v_i$ to $v_{i+1}$ increases `jacoReach` by at most $2$. -/
theorem jacoReach_succ_le (i : ℕ+) : jacoReach (i + 1) ≤ jacoReach i + 2 := by
  have h1 := jacoInDegree_le_pred i
  have h2 := jacoInDegree_le_succ i
  have hpos := i.pos
  rw [jacoReach_def, jacoReach_def, coe_add_one_pnat]
  omega

/-- If `(i, j)` is a directed arc in `infiniteJacoDigraph`, then `i < j`. -/
theorem infiniteJacoDigraph_lt_of_adj {i j : ℕ+} (h : infiniteJacoDigraph.Adj i j) : i < j :=
  h.1

/-- Interval-convexity of incoming tails in `infiniteJacoDigraph`: if `(k, j)` is an arc and
`k < l < j`, then `(l, j)` is also an arc. -/
theorem infiniteJacoDigraph_adj_of_between {k l j : ℕ+} (hkj : infiniteJacoDigraph.Adj k j)
    (hkl : k < l) (hlj : l < j) : infiniteJacoDigraph.Adj l j := by
  rw [infiniteJacoDigraph_adj, ← jacoReach_def] at hkj ⊢
  exact ⟨hlj, hkj.2.trans (jacoReach_strictMono hkl).le⟩

/-- The finset of outgoing neighbors of `k` in $J_\infty(1)$. -/
private def jacoOutFinset (k : ℕ+) : Finset ℕ+ :=
  (Finset.range (jacoReach k - (k : ℕ))).map
    ⟨fun d ↦ ⟨(k : ℕ) + 1 + d, Nat.pos_of_ne_zero (by omega)⟩,
      fun _ _ h ↦ by injection h with h'; omega⟩

private theorem coe_jacoOutFinset (k : ℕ+) :
    (jacoOutFinset k : Set ℕ+) = infiniteJacoDigraph.outNeighborSet k := by
  ext j
  simp only [jacoOutFinset, mem_coe, mem_map, mem_range,
    Digraph.mem_outNeighborSet_iff, infiniteJacoDigraph_adj, ← jacoReach_def]
  refine ⟨fun ⟨d, hd, hj⟩ ↦ ?_, fun ⟨hkj, hjr⟩ ↦ ?_⟩
  · have hj_val : (j : ℕ) = (k : ℕ) + 1 + d := congrArg PNat.val hj.symm
    change (k : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ jacoReach k
    omega
  · change (k : ℕ) < (j : ℕ) at hkj
    refine ⟨(j : ℕ) - ((k : ℕ) + 1), by omega, Subtype.ext ?_⟩
    change (k : ℕ) + 1 + ((j : ℕ) - ((k : ℕ) + 1)) = (j : ℕ)
    omega

/-- Every vertex $v_k$ of $J_\infty(1)$ has out-degree $k - d^-(v_k)$. -/
theorem ncard_outNeighborSet_infiniteJacoDigraph (k : ℕ+) :
    (infiniteJacoDigraph.outNeighborSet k).ncard = (k : ℕ) - jacoInDegree k := by
  rw [← coe_jacoOutFinset, Set.ncard_coe_finset]
  simp only [jacoOutFinset, card_map, card_range, jacoReach_def]
  have hle := jacoInDegree_le_pred k
  have hpos := k.pos
  omega

/-- Every vertex $v_k$ ($k \in \mathbb{N}^+$) has total degree $k$ in the underlying simple graph of
`infiniteJacoDigraph`. -/
theorem ncard_neighborSet_infiniteJacoDigraph (k : ℕ+) :
    (infiniteJacoDigraph.toSimpleGraphInclusive.neighborSet k).ncard = (k : ℕ) := by
  have heq : infiniteJacoDigraph.toSimpleGraphInclusive.neighborSet k =
      infiniteJacoDigraph.outNeighborSet k ∪ infiniteJacoDigraph.inNeighborSet k := by
    ext j
    simp only [SimpleGraph.mem_neighborSet, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj, Set.mem_union, Digraph.mem_outNeighborSet_iff,
      Digraph.mem_inNeighborSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨h.elim (fun hkj ↦ hkj.1.ne) (fun hjk ↦ hjk.1.ne'), h⟩⟩
  have hdisj : Disjoint (infiniteJacoDigraph.outNeighborSet k)
      (infiniteJacoDigraph.inNeighborSet k) :=
    Set.disjoint_left.mpr fun _ hkj hjk ↦ lt_asymm hkj.1 hjk.1
  have hfin_out : (infiniteJacoDigraph.outNeighborSet k).Finite := by
    rw [← coe_jacoOutFinset]; exact Finset.finite_toSet _
  have hfin_in : (infiniteJacoDigraph.inNeighborSet k).Finite := by
    rw [← coe_jacoInFinset]; exact Finset.finite_toSet _
  rw [heq, Set.ncard_union_eq hdisj hfin_out hfin_in,
    ncard_outNeighborSet_infiniteJacoDigraph, ncard_inNeighborSet_infiniteJacoDigraph]
  have hle := jacoInDegree_le_pred k
  have hpos := k.pos
  omega

/-! ### 3. Finite Jaco Digraphs $J_n(1)$ and Underlying Simple Graphs $J_n^\ast(1)$ -/

/-- The finite vertex type `{i : ℕ+ // (i : ℕ) ≤ n}` of $J_n(1)$ and $J_n^\ast(1)$, representing
the $1$-indexed vertices $v_1, \dots, v_n$. -/
abbrev JacoVert (n : ℕ) : Type :=
  {i : ℕ+ // (i : ℕ) ≤ n}

/-- Definitional expansion of `JacoVert`. -/
theorem jacoVert_def (n : ℕ) : JacoVert n = {i : ℕ+ // (i : ℕ) ≤ n} := rfl

/-- Extensionality for `JacoVert n` via the underlying natural-number index. -/
theorem JacoVert.ext {n : ℕ} {u v : JacoVert n} (h : (u.1 : ℕ) = (v.1 : ℕ)) : u = v :=
  Subtype.ext (Subtype.ext h)

/-- Canonical bijection between `JacoVert n` ($1$-indexed $\{1, \dots, n\}$) and `Fin n`
($0$-indexed $\{0, \dots, n - 1\}$). -/
@[expose]
def jacoVertEquivFin (n : ℕ) : JacoVert n ≃ Fin n where
  toFun v := ⟨(v.1 : ℕ) - 1, by have := v.1.pos; have := v.2; omega⟩
  invFun k := ⟨⟨k.1 + 1, Nat.succ_pos k.1⟩, Nat.succ_le_of_lt k.2⟩
  left_inv v := by
    apply JacoVert.ext
    have := v.1.pos
    change (v.1 : ℕ) - 1 + 1 = (v.1 : ℕ)
    omega
  right_inv k := Fin.ext (Nat.add_sub_cancel k.1 1)

/-- Evaluation of `jacoVertEquivFin n` on `v : JacoVert n`. -/
@[simp]
theorem jacoVertEquivFin_apply_val {n : ℕ} (v : JacoVert n) :
    (jacoVertEquivFin n v).1 = (v.1 : ℕ) - 1 := rfl

/-- Evaluation of `(jacoVertEquivFin n).symm` on `k : Fin n`. -/
@[simp]
theorem jacoVertEquivFin_symm_apply_coe {n : ℕ} (k : Fin n) :
    (((jacoVertEquivFin n).symm k).1 : ℕ) = k.1 + 1 := rfl

/-- Computable `Fintype` structure on `JacoVert n` via `jacoVertEquivFin n`. -/
instance instFintypeJacoVert (n : ℕ) : Fintype (JacoVert n) where
  elems := (Finset.univ : Finset (Fin n)).map (jacoVertEquivFin n).symm.toEmbedding
  complete v := Finset.mem_map.mpr ⟨jacoVertEquivFin n v, Finset.mem_univ _,
    (jacoVertEquivFin n).symm_apply_apply v⟩

/-- `JacoVert n` has cardinality `n`. -/
@[simp]
theorem card_jacoVert (n : ℕ) : Fintype.card (JacoVert n) = n := by
  rw [Fintype.card_congr (jacoVertEquivFin n), Fintype.card_fin]

/-- The finite Jaco digraph $J_n(1)$ on $n$ vertices, obtained by inducing $J_\infty(1)$ on
$\{v_1, \dots, v_n\}$. -/
@[expose]
def jacoDigraph (n : ℕ) : Digraph (JacoVert n) :=
  infiniteJacoDigraph.induce {i : ℕ+ | (i : ℕ) ≤ n}

/-- Definitional expansion of `jacoDigraph`. -/
theorem jacoDigraph_def (n : ℕ) :
    jacoDigraph n = infiniteJacoDigraph.induce {i : ℕ+ | (i : ℕ) ≤ n} := rfl

/-- Adjacency characterization in `jacoDigraph n`. -/
@[simp, grind =]
theorem jacoDigraph_adj {n : ℕ} (u v : JacoVert n) :
    (jacoDigraph n).Adj u v ↔ u < v ∧ (v.1 : ℕ) ≤ 2 * (u.1 : ℕ) - jacoInDegree u.1 := by
  rw [jacoDigraph_def, Digraph.induce_adj, infiniteJacoDigraph_adj]
  rfl

/-- Computable decidability of adjacency in `jacoDigraph n`. -/
instance instDecidableRelJacoDigraphAdj (n : ℕ) : DecidableRel (jacoDigraph n).Adj :=
  fun u v ↦ decidable_of_iff (infiniteJacoDigraph.Adj u.1 v.1)
    (by rw [jacoDigraph_def, Digraph.induce_adj])

/-- The underlying simple graph $J_n^\ast(1)$ of the finite Jaco digraph $J_n(1)$. -/
@[expose]
def jacoGraph (n : ℕ) : SimpleGraph (JacoVert n) :=
  (jacoDigraph n).toSimpleGraphInclusive

/-- Definitional expansion of `jacoGraph`. -/
theorem jacoGraph_def (n : ℕ) : jacoGraph n = (jacoDigraph n).toSimpleGraphInclusive := rfl

/-- Two vertices in `jacoGraph n` are adjacent if and only if an arc connects them in either
direction in `jacoDigraph n`. -/
@[simp, grind =]
theorem jacoGraph_adj_iff {n : ℕ} (u v : JacoVert n) :
    (jacoGraph n).Adj u v ↔ (jacoDigraph n).Adj u v ∨ (jacoDigraph n).Adj v u := by
  rw [jacoGraph_def]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨h.elim (fun huv ↦ (jacoDigraph_adj u v |>.mp huv).1.ne)
      (fun hvu ↦ (jacoDigraph_adj v u |>.mp hvu).1.ne'), h⟩⟩

/-- Computable decidability of adjacency in `jacoGraph n`. -/
instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun u v ↦ decidable_of_iff ((jacoDigraph n).Adj u v ∨ (jacoDigraph n).Adj v u)
    (jacoGraph_adj_iff u v).symm

/-- When `u < v`, undirected adjacency in `jacoGraph n` coincides with directed adjacency from `u`
to `v` in `jacoDigraph n`. -/
theorem jacoGraph_adj_of_lt {n : ℕ} {u v : JacoVert n} (huv : u < v) :
    (jacoGraph n).Adj u v ↔ (jacoDigraph n).Adj u v := by
  rw [jacoGraph_adj_iff]
  exact ⟨fun h ↦ h.resolve_right fun hvu ↦ lt_asymm huv (jacoDigraph_adj v u |>.mp hvu).1, Or.inl⟩

/-- `jacoDigraph n` is an orientation of its underlying simple graph `jacoGraph n`. -/
theorem isOrientationOf_jacoDigraph (n : ℕ) :
    (jacoDigraph n).IsOrientationOf (jacoGraph n) :=
  Digraph.isOrientationOf_iff.mpr
    ⟨isOriented_infiniteJacoDigraph.induce {i : ℕ+ | (i : ℕ) ≤ n}, rfl⟩

/-- Truncating $J_\infty(1)$ at $n$ preserves all incoming arcs into every vertex $v \in J_n(1)$,
so `(jacoDigraph n).inDegree v = jacoInDegree v.1`. -/
@[simp]
theorem inDegree_jacoDigraph (n : ℕ) (v : JacoVert n) :
    (jacoDigraph n).inDegree v = jacoInDegree v.1 := by
  rw [Digraph.inDegree_eq_card_filter, jacoInDegree_eq_card_jacoInFinset]
  refine Finset.card_bij
    (fun u _ ↦ u.1)
    (fun u hu ↦ by
      have hadj := (mem_filter.mp hu).2
      rw [jacoDigraph_adj, ← jacoReach_def] at hadj
      exact mem_jacoInFinset.mpr ⟨hadj.1, hadj.2⟩)
    (fun a _ b _ hab ↦ Subtype.ext hab)
    (fun k hk ↦ by
      rcases mem_jacoInFinset.mp hk with ⟨hklt, hkr⟩
      have hkle : (k : ℕ) ≤ n := le_trans (le_of_lt hklt) v.2
      refine ⟨⟨k, hkle⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [jacoDigraph_adj, ← jacoReach_def]
      exact ⟨hklt, hkr⟩)

/-- Closed-form out-degree of any vertex `v` in `jacoDigraph n`:
`min n (jacoReach v.1) - (v.1 : ℕ)`. -/
theorem outDegree_jacoDigraph (n : ℕ) (v : JacoVert n) :
    (jacoDigraph n).outDegree v = min n (jacoReach v.1) - (v.1 : ℕ) := by
  rw [Digraph.outDegree_eq_card_filter, ← Nat.card_Ioc (v.1 : ℕ) (min n (jacoReach v.1))]
  refine Finset.card_bij
    (fun w _ ↦ (w.1 : ℕ))
    (fun w hw ↦ by
      have hadj := (mem_filter.mp hw).2
      rw [jacoDigraph_adj, ← jacoReach_def] at hadj
      exact Finset.mem_Ioc.mpr ⟨hadj.1, le_min w.2 hadj.2⟩)
    (fun a _ b _ hab ↦ JacoVert.ext hab)
    (fun m hm ↦ by
      rcases Finset.mem_Ioc.mp hm with ⟨hvm, hm_le⟩
      have hm_pos : 0 < m := Nat.lt_of_lt_of_le v.1.pos hvm.le
      let w : JacoVert n := ⟨⟨m, hm_pos⟩, (le_min_iff.mp hm_le).1⟩
      refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [jacoDigraph_adj, ← jacoReach_def]
      exact ⟨hvm, (le_min_iff.mp hm_le).2⟩)

/-- Exact degree formula for any vertex `v` in the underlying Jaco graph `jacoGraph n`. -/
theorem degree_jacoGraph_eq (n : ℕ) (v : JacoVert n) :
    (jacoGraph n).degree v = min n (jacoReach v.1) - (v.1 : ℕ) + jacoInDegree v.1 := by
  rw [← (isOrientationOf_jacoDigraph n).outDegree_add_inDegree v,
    outDegree_jacoDigraph, inDegree_jacoDigraph]

/-- Truncation bound: every vertex $v_i$ of $J_n^\ast(1)$ satisfies $d(v_i) \le i$. -/
theorem degree_jacoGraph_le (n : ℕ) (v : JacoVert n) :
    (jacoGraph n).degree v ≤ (v.1 : ℕ) := by
  rw [degree_jacoGraph_eq]
  have hle := jacoInDegree_le_pred v.1
  have hmin : min n (jacoReach v.1) ≤ 2 * (v.1 : ℕ) - jacoInDegree v.1 :=
    (min_le_right n (jacoReach v.1)).trans_eq (jacoReach_def v.1)
  have hpos := v.1.pos
  omega

/-- Every nonempty finite underlying Jaco graph $J_n^\ast(1)$ ($n \ge 1$) is connected. -/
theorem jacoGraph_connected {n : ℕ} (hn : 1 ≤ n) : (jacoGraph n).Connected := by
  let v₁ : JacoVert n := ⟨1, hn⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨v₁, fun w ↦ ?_⟩
  suffices h : ∀ (m : ℕ) (u : JacoVert n), (u.1 : ℕ) = m → (jacoGraph n).Reachable v₁ u from
    h (w.1 : ℕ) w rfl
  intro m
  induction m with
  | zero =>
    intro u hu
    exact absurd hu (Nat.ne_of_gt u.1.pos)
  | succ m ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hu_eq : u = v₁ := JacoVert.ext (by simpa [v₁] using hu)
      rw [hu_eq]
    · have hm_le : m ≤ n := by have := u.2; omega
      let u' : JacoVert n := ⟨⟨m, hm_pos⟩, hm_le⟩
      have hadj_inf : infiniteJacoDigraph.Adj u'.1 (u'.1 + 1) := infiniteJacoDigraph_adj_succ u'.1
      have hu_eq : u.1 = u'.1 + 1 := Subtype.ext (by change (u.1 : ℕ) = m + 1; exact hu)
      have hadj_dig : (jacoDigraph n).Adj u' u := by
        rw [jacoDigraph_def, Digraph.induce_adj, hu_eq]
        exact hadj_inf
      have hadj : (jacoGraph n).Adj u' u := (jacoGraph_adj_iff u' u).mpr (Or.inl hadj_dig)
      exact (ih u' rfl).trans hadj.reachable

/-! ### 4. Jaconian Vertices, the Prime Jaconian Vertex, and the Hope Subgraph -/

/-- The finset $\mathbb{J}_n(1)$ of *Jaconian vertices* of $J_n(1)$, attaining the maximum degree
$\Delta(J_n^\ast(1))$. -/
@[expose]
def jaconianVertices (n : ℕ) : Finset (JacoVert n) :=
  Finset.univ.filter fun v ↦ (jacoGraph n).degree v = (jacoGraph n).maxDegree

/-- Definitional expansion of `jaconianVertices`. -/
theorem jaconianVertices_def (n : ℕ) :
    jaconianVertices n =
      Finset.univ.filter fun v ↦ (jacoGraph n).degree v = (jacoGraph n).maxDegree := rfl

/-- Membership characterization for `jaconianVertices n`. -/
@[simp, grind =]
theorem mem_jaconianVertices_iff {n : ℕ} {v : JacoVert n} :
    v ∈ jaconianVertices n ↔ (jacoGraph n).degree v = (jacoGraph n).maxDegree := by
  simp [jaconianVertices_def]

/-- A vertex `v` is the *prime Jaconian vertex* of $J_n(1)$ if it is the smallest-index Jaconian
vertex in $\mathbb{J}_n(1)$. -/
@[expose]
def IsPrimeJaconianVertex (n : ℕ) (v : JacoVert n) : Prop :=
  v ∈ jaconianVertices n ∧ ∀ w ∈ jaconianVertices n, v ≤ w

/-- Definitional expansion of `IsPrimeJaconianVertex`. -/
theorem isPrimeJaconianVertex_def (n : ℕ) (v : JacoVert n) :
    IsPrimeJaconianVertex n v = (v ∈ jaconianVertices n ∧ ∀ w ∈ jaconianVertices n, v ≤ w) := rfl

/-- Unfolding equivalence for `IsPrimeJaconianVertex`. -/
@[simp, grind =]
theorem isPrimeJaconianVertex_iff {n : ℕ} {v : JacoVert n} :
    IsPrimeJaconianVertex n v ↔ v ∈ jaconianVertices n ∧ ∀ w ∈ jaconianVertices n, v ≤ w :=
  Iff.rfl

/-- Computable decidability of `IsPrimeJaconianVertex n v`. -/
instance instDecidableIsPrimeJaconianVertex (n : ℕ) (v : JacoVert n) :
    Decidable (IsPrimeJaconianVertex n v) :=
  decidable_of_iff (v ∈ jaconianVertices n ∧ ∀ w ∈ jaconianVertices n, v ≤ w)
    isPrimeJaconianVertex_iff.symm

/-- Uniqueness of the prime Jaconian vertex of $J_n(1)$. -/
theorem IsPrimeJaconianVertex.eq {n : ℕ} {u v : JacoVert n}
    (hu : IsPrimeJaconianVertex n u) (hv : IsPrimeJaconianVertex n v) : u = v :=
  le_antisymm (hu.2 v hv.1) (hv.2 u hu.1)

/-- For $n \ge 1$, the set of Jaconian vertices $\mathbb{J}_n(1)$ is nonempty. -/
theorem jaconianVertices_nonempty {n : ℕ} (hn : 1 ≤ n) : (jaconianVertices n).Nonempty := by
  let _ : Nonempty (JacoVert n) := ⟨⟨1, hn⟩⟩
  obtain ⟨v, hv⟩ := (jacoGraph n).exists_maximal_degree_vertex
  exact ⟨v, mem_jaconianVertices_iff.mpr hv.symm⟩

/-- The unique prime Jaconian vertex of $J_n(1)$ for $n \ge 1$. -/
@[expose]
def primeJaconianVertex (n : ℕ) (hn : 1 ≤ n) : JacoVert n :=
  (jaconianVertices n).min' (jaconianVertices_nonempty hn)

/-- Definitional expansion of `primeJaconianVertex`. -/
theorem primeJaconianVertex_def (n : ℕ) (hn : 1 ≤ n) :
    primeJaconianVertex n hn = (jaconianVertices n).min' (jaconianVertices_nonempty hn) := rfl

/-- `primeJaconianVertex n hn` satisfies `IsPrimeJaconianVertex`. -/
theorem isPrimeJaconianVertex_primeJaconianVertex {n : ℕ} (hn : 1 ≤ n) :
    IsPrimeJaconianVertex n (primeJaconianVertex n hn) :=
  ⟨min'_mem _ _, fun w hw ↦ min'_le _ w hw⟩

/-- The *Hope subgraph* $\mathbb{H}_n(1)$ associated to a vertex `v` of $J_n^\ast(1)$, induced on
all strictly larger vertices `{w : JacoVert n | v < w}`. -/
@[expose]
def hopeSubgraph (n : ℕ) (v : JacoVert n) : (jacoGraph n).Subgraph :=
  (⊤ : (jacoGraph n).Subgraph).induce {w : JacoVert n | v < w}

/-- Definitional expansion of `hopeSubgraph`. -/
theorem hopeSubgraph_def (n : ℕ) (v : JacoVert n) :
    hopeSubgraph n v = (⊤ : (jacoGraph n).Subgraph).induce {w : JacoVert n | v < w} := rfl

/-- Vertex membership in `hopeSubgraph n v`. -/
@[simp]
theorem mem_verts_hopeSubgraph_iff {n : ℕ} {v w : JacoVert n} :
    w ∈ (hopeSubgraph n v).verts ↔ v < w := by
  simp [hopeSubgraph_def]

/-- When `jacoReach v.1 ≤ n`, vertex `v` attains its full infinite-graph degree `(v.1 : ℕ)` in
`jacoGraph n`. -/
theorem degree_jacoGraph_eq_val_of_jacoReach_le {n : ℕ} {v : JacoVert n}
    (hv : jacoReach v.1 ≤ n) : (jacoGraph n).degree v = (v.1 : ℕ) := by
  rw [degree_jacoGraph_eq, min_eq_right hv, jacoReach_def]
  have hle := jacoInDegree_le_pred v.1
  have hpos := v.1.pos
  omega

/-- When `n < jacoReach v.1`, the degree of `v` in `jacoGraph n` is
`n - (v.1 : ℕ) + jacoInDegree v.1`. -/
theorem degree_jacoGraph_eq_of_lt_jacoReach {n : ℕ} {v : JacoVert n}
    (hv : n < jacoReach v.1) :
    (jacoGraph n).degree v = n - (v.1 : ℕ) + jacoInDegree v.1 := by
  rw [degree_jacoGraph_eq, min_eq_left hv.le]

private theorem reachThresholdFilter_nonempty {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.univ : Finset (JacoVert n)).filter fun k ↦ jacoReach k.1 ≤ n).Nonempty := by
  refine ⟨⟨1, by change 1 ≤ n; omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  have h1 : jacoReach 1 = 2 := by decide
  exact h1 ▸ hn

/-- Auxiliary threshold vertex for $n \ge 2$: the largest vertex `k : JacoVert n` satisfying
`jacoReach k.1 ≤ n`. -/
private def reachThresholdVertex (n : ℕ) (hn : 2 ≤ n) : JacoVert n :=
  ((Finset.univ : Finset (JacoVert n)).filter fun k ↦ jacoReach k.1 ≤ n).max'
    (reachThresholdFilter_nonempty hn)

private theorem jacoReach_reachThresholdVertex_le {n : ℕ} (hn : 2 ≤ n) :
    jacoReach (reachThresholdVertex n hn).1 ≤ n :=
  (mem_filter.mp (max'_mem _ (reachThresholdFilter_nonempty hn))).2

private theorem lt_jacoReach_of_reachThresholdVertex_lt {n : ℕ} (hn : 2 ≤ n) {w : JacoVert n}
    (hw : reachThresholdVertex n hn < w) : n < jacoReach w.1 := by
  by_contra hle
  push Not at hle
  have hmem : w ∈ (Finset.univ : Finset (JacoVert n)).filter (fun k ↦ jacoReach k.1 ≤ n) :=
    mem_filter.mpr ⟨mem_univ _, hle⟩
  exact not_le_of_gt hw (le_max' _ w hmem)

private theorem degree_le_reachThresholdVertex {n : ℕ} (hn : 2 ≤ n) (w : JacoVert n) :
    (jacoGraph n).degree w ≤ ((reachThresholdVertex n hn).1 : ℕ) := by
  set i₀ := reachThresholdVertex n hn
  rcases le_or_gt w i₀ with hle | hgt
  · exact (degree_jacoGraph_le n w).trans hle
  · have hlt_reach : n < jacoReach w.1 := lt_jacoReach_of_reachThresholdVertex_lt hn hgt
    rw [degree_jacoGraph_eq_of_lt_jacoReach hlt_reach]
    suffices h : ∀ (d : ℕ) (u : JacoVert n),
        (u.1 : ℕ) = (i₀.1 : ℕ) + 1 + d → n - (u.1 : ℕ) + jacoInDegree u.1 ≤ (i₀.1 : ℕ) from
      h ((w.1 : ℕ) - ((i₀.1 : ℕ) + 1)) w (by have : (i₀.1 : ℕ) < (w.1 : ℕ) := hgt; omega)
    intro d
    induction d with
    | zero =>
      intro u hu
      have hu_eq : u.1 = i₀.1 + 1 := Subtype.ext (by change (u.1 : ℕ) = (i₀.1 : ℕ) + 1; omega)
      have hu_gt : i₀ < u := by change (i₀.1 : ℕ) < (u.1 : ℕ); omega
      have hreach_gt : n < jacoReach (i₀.1 + 1) :=
        hu_eq ▸ lt_jacoReach_of_reachThresholdVertex_lt hn hu_gt
      have hind_le := jacoInDegree_le_pred (i₀.1 + 1)
      have hu_le := u.2
      rw [jacoReach_def, coe_add_one_pnat] at hreach_gt
      rw [coe_add_one_pnat] at hind_le
      rw [hu_eq, coe_add_one_pnat]
      omega
    | succ d ih =>
      intro u hu
      have hm_le : (i₀.1 : ℕ) + 1 + d ≤ n := by have := u.2; omega
      let u' : JacoVert n := ⟨⟨(i₀.1 : ℕ) + 1 + d, by omega⟩, hm_le⟩
      have hu_eq : u.1 = u'.1 + 1 :=
        Subtype.ext (by change (u.1 : ℕ) = ((i₀.1 : ℕ) + 1 + d) + 1; omega)
      have hstep := jacoInDegree_succ_le u'.1
      have hind_prev := ih u' rfl
      have hu_le := u.2
      rw [hu_eq, coe_add_one_pnat]
      have hu'_val : (u'.1 : ℕ) = (i₀.1 : ℕ) + 1 + d := rfl
      omega

private theorem isPrimeJaconianVertex_reachThresholdVertex {n : ℕ} (hn : 2 ≤ n) :
    IsPrimeJaconianVertex n (reachThresholdVertex n hn) := by
  set i₀ := reachThresholdVertex n hn
  have hdeg_i₀ : (jacoGraph n).degree i₀ = (i₀.1 : ℕ) :=
    degree_jacoGraph_eq_val_of_jacoReach_le (jacoReach_reachThresholdVertex_le hn)
  have hmax : (jacoGraph n).maxDegree = (i₀.1 : ℕ) :=
    le_antisymm
      ((jacoGraph n).maxDegree_le_of_forall_degree_le _ (degree_le_reachThresholdVertex hn))
      (hdeg_i₀ ▸ (jacoGraph n).degree_le_maxDegree i₀)
  refine ⟨mem_jaconianVertices_iff.mpr (hdeg_i₀.trans hmax.symm), fun w hw ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hw_reach : jacoReach w.1 ≤ n :=
    (jacoReach_strictMono hlt).le.trans (jacoReach_reachThresholdVertex_le hn)
  have hw_deg : (jacoGraph n).degree w = (w.1 : ℕ) :=
    degree_jacoGraph_eq_val_of_jacoReach_le hw_reach
  have hw_max : (jacoGraph n).degree w = (i₀.1 : ℕ) :=
    (mem_jaconianVertices_iff.mp hw).trans hmax
  have hlt_nat : (w.1 : ℕ) < (i₀.1 : ℕ) := hlt
  omega

/-- Exact reach characterization of the prime Jaconian vertex for $n \ge 2$: `v` is the prime
Jaconian vertex of $J_n(1)$ if and only if `jacoReach v.1 ≤ n` and every `w > v` in `JacoVert n`
satisfies `n < jacoReach w.1`. -/
theorem isPrimeJaconianVertex_iff_jacoReach {n : ℕ} (hn : 2 ≤ n) {v : JacoVert n} :
    IsPrimeJaconianVertex n v ↔
      jacoReach v.1 ≤ n ∧ ∀ w : JacoVert n, v < w → n < jacoReach w.1 := by
  have hi₀ := isPrimeJaconianVertex_reachThresholdVertex hn
  refine ⟨fun hv ↦ ?_, fun ⟨hv_le, hv_gt⟩ ↦ ?_⟩
  · obtain rfl : v = reachThresholdVertex n hn := hv.eq hi₀
    exact ⟨jacoReach_reachThresholdVertex_le hn, fun _ hw ↦
      lt_jacoReach_of_reachThresholdVertex_lt hn hw⟩
  · have heq : v = reachThresholdVertex n hn := by
      rcases lt_trichotomy v (reachThresholdVertex n hn) with hlt | heq | hgt
      · exact absurd (jacoReach_reachThresholdVertex_le hn) (not_le_of_gt (hv_gt _ hlt))
      · exact heq
      · exact absurd hv_le (not_le_of_gt (lt_jacoReach_of_reachThresholdVertex_lt hn hgt))
    exact heq ▸ hi₀

/-- For $n \ge 2$, the maximum degree $\Delta(J_n^\ast(1))$ equals the index `(v.1 : ℕ)` of its
prime Jaconian vertex `v`. -/
theorem maxDegree_jacoGraph_eq_of_isPrimeJaconianVertex {n : ℕ} (hn : 2 ≤ n) {v : JacoVert n}
    (hv : IsPrimeJaconianVertex n v) :
    (jacoGraph n).maxDegree = (v.1 : ℕ) := by
  have hreach := ((isPrimeJaconianVertex_iff_jacoReach hn).mp hv).1
  rw [← mem_jaconianVertices_iff.mp hv.1, degree_jacoGraph_eq_val_of_jacoReach_le hreach]

/-- For EVERY Jaconian vertex `v ∈ jaconianVertices n` (including the prime Jaconian vertex), the
vertex set `{w : JacoVert n | v < w}` of the Hope subgraph induces a clique in `jacoGraph n`. -/
theorem isClique_hopeSet {n : ℕ} {v : JacoVert n} (hv : v ∈ jaconianVertices n) :
    (jacoGraph n).IsClique {w : JacoVert n | v < w} := by
  intro a ha b hb hab
  by_cases hn2 : 2 ≤ n
  · have hi₀ := isPrimeJaconianVertex_reachThresholdVertex hn2
    have hvi₀ : reachThresholdVertex n hn2 ≤ v := hi₀.2 v hv
    wlog hab_lt : a < b generalizing a b
    · exact (this hb ha hab.symm (lt_of_le_of_ne (le_of_not_gt hab_lt) hab.symm)).symm
    have ha_gt : reachThresholdVertex n hn2 < a := lt_of_le_of_lt hvi₀ ha
    have ha_reach : n < jacoReach a.1 := lt_jacoReach_of_reachThresholdVertex_lt hn2 ha_gt
    rw [jacoGraph_adj_of_lt hab_lt, jacoDigraph_adj, ← jacoReach_def]
    exact ⟨hab_lt, b.2.trans ha_reach.le⟩
  · have ha_le := a.2
    have hb_le := b.2
    have ha_pos := a.1.pos
    have hb_pos := b.1.pos
    exfalso
    exact hab (JacoVert.ext (by omega))

/-! ### 5. Recursive Primitive Hole Formula and Non-Prime Jaconian Counterexample -/

/-- Embedding of `JacoVert n` into `JacoVert (n + 1)` as an induced graph embedding of
`jacoGraph n` into `jacoGraph (n + 1)`. -/
private def jacoCastSuccEmb (n : ℕ) : jacoGraph n ↪g jacoGraph (n + 1) where
  toFun w := ⟨w.1, Nat.le_succ_of_le w.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := by
    intro a b
    simp only [jacoGraph_adj_iff, jacoDigraph_adj]
    rfl

/-- Elementary identity $\sum_{j=1}^{(m-1)} (m - j) = \binom{m}{2}$ for every natural number `m`. -/
private theorem sum_Icc_sub_eq_choose_two (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (m - 1), (m - j)) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k
    · simp
    · change (∑ j ∈ Finset.Icc 1 (k + 1), (k + 2 - j)) = (k + 2).choose 2
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hins, sum_insert hnot]
      have hsum : (∑ j ∈ Finset.Icc 1 k, (k + 2 - j)) =
          (∑ j ∈ Finset.Icc 1 k, (k + 1 - j)) + k := by
        have hcongr : ∀ j ∈ Finset.Icc 1 k, k + 2 - j = (k + 1 - j) + 1 := fun j hj ↦ by
          have := (Finset.mem_Icc.mp hj).2
          omega
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
          Nat.card_Icc, smul_eq_mul, mul_one]
        omega
      have ih' : (∑ j ∈ Finset.Icc 1 k, (k + 1 - j)) = (k + 1).choose 2 := ih
      have hchoose : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
        have hk2 : k + 2 = (k + 1) + 1 := by omega
        rw [hk2, Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, add_comm]
      rw [hsum, ih', hchoose]
      omega

/-- Cardinality of `{w : JacoVert n | v < w}` equals `n - (v.1 : ℕ)`. -/
private theorem card_filter_gt_jacoVert (n : ℕ) (v : JacoVert n) :
    #(Finset.univ.filter fun w : JacoVert n ↦ v < w) = n - (v.1 : ℕ) := by
  rw [← Nat.card_Ioc (v.1 : ℕ) n]
  refine Finset.card_bij
    (fun w _ ↦ (w.1 : ℕ))
    (fun w hw ↦ Finset.mem_Ioc.mpr ⟨(mem_filter.mp hw).2, w.2⟩)
    (fun a _ b _ hab ↦ JacoVert.ext hab)
    (fun m hm ↦ by
      rcases Finset.mem_Ioc.mp hm with ⟨hvm, hmn⟩
      have hm_pos : 0 < m := Nat.lt_of_lt_of_le v.1.pos hvm.le
      exact ⟨⟨⟨m, hm_pos⟩, hmn⟩, mem_filter.mpr ⟨mem_univ _, hvm⟩, rfl⟩)

/-- Recursive primitive hole formula for $J_{n+1}^\ast(1)$ in terms of $J_n^\ast(1)$ and its prime
Jaconian vertex `v`, valid for all $n \ge 2$. -/
theorem primitiveHoleNum_jacoGraph_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) {v : JacoVert n}
    (hv : IsPrimeJaconianVertex n v) :
    primitiveHoleNum (jacoGraph (n + 1)) =
      primitiveHoleNum (jacoGraph n) +
        ∑ j ∈ Finset.Icc 1 ((n - (v.1 : ℕ)) - 1), ((n - (v.1 : ℕ)) - j) := by
  rw [primitiveHoleNum_eq_card_cliqueFinset, primitiveHoleNum_eq_card_cliqueFinset,
    sum_Icc_sub_eq_choose_two]
  rcases isPrimeJaconianVertex_iff_jacoReach hn |>.mp hv with ⟨hv_le, hv_gt⟩
  let topV : JacoVert (n + 1) := ⟨⟨n + 1, Nat.succ_pos n⟩, le_rfl⟩
  let emb := jacoCastSuccEmb n
  have htop_val : (topV.1 : ℕ) = n + 1 := rfl
  have hemb_fst : ∀ w : JacoVert n, (emb w).1 = w.1 := fun _ ↦ rfl
  have hadj_top_iff : ∀ w : JacoVert n, (jacoGraph (n + 1)).Adj (emb w) topV ↔ v < w := by
    intro w
    have hlt_top : emb w < topV := by
      change ((emb w).1 : ℕ) < (topV.1 : ℕ)
      rw [hemb_fst, htop_val]
      exact Nat.lt_succ_of_le w.2
    rw [jacoGraph_adj_of_lt hlt_top, jacoDigraph_adj, ← jacoReach_def, hemb_fst, htop_val]
    refine ⟨fun ⟨_, hreach⟩ ↦ ?_, fun hvw ↦ ⟨hlt_top, hv_gt w hvw⟩⟩
    by_contra hle
    push Not at hle
    have hw_reach : jacoReach w.1 ≤ n := by
      rcases eq_or_lt_of_le hle with rfl | hlt_wv
      · exact hv_le
      · exact (jacoReach_strictMono hlt_wv).le.trans hv_le
    omega
  rw [← Finset.card_filter_add_card_filter_not (fun s ↦ topV ∈ s)
    (s := (jacoGraph (n + 1)).cliqueFinset 3), add_comm]
  congr 1
  · refine (Finset.card_bij
      (fun (s : Finset (JacoVert n)) _ ↦ s.map emb.toEmbedding)
      (fun s hs ↦ by
        rw [mem_filter, mem_cliqueFinset_iff]
        have hs3 := mem_cliqueFinset_iff.mp hs
        refine ⟨⟨?_, (card_map _).trans hs3.card_eq⟩, ?_⟩
        · intro x hx y hy hxy
          rw [mem_coe, mem_map] at hx hy
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          exact emb.map_rel_iff.mpr (hs3.isClique ha hb fun h ↦ hxy (congrArg emb h))
        · intro hmem
          rcases mem_map.mp hmem with ⟨a, _, ha_eq⟩
          have hle : (a.1 : ℕ) ≤ n := a.2
          have heq_nat : (a.1 : ℕ) = n + 1 :=
            congrArg (fun z : JacoVert (n + 1) ↦ (z.1 : ℕ)) ha_eq
          omega)
      (fun s₁ _ s₂ _ h ↦ Finset.map_injective emb.toEmbedding h)
      (fun t ht ↦ by
        rcases mem_filter.mp ht with ⟨ht3, hnot_top⟩
        rw [mem_cliqueFinset_iff] at ht3
        have hall_le : ∀ z ∈ t, (z.1 : ℕ) ≤ n := fun z hz ↦ by
          rcases eq_or_lt_of_le z.2 with heq | hlt
          · exfalso
            have hz_top : z = topV := JacoVert.ext (heq.trans htop_val.symm)
            exact hnot_top (hz_top ▸ hz)
          · exact Nat.le_of_lt_succ hlt
        let s : Finset (JacoVert n) := t.preimage emb emb.injective.injOn
        have hmap : s.map emb.toEmbedding = t := by
          ext z
          simp only [s, mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hz ↦ ?_⟩
          let wz : JacoVert n := ⟨z.1, hall_le z hz⟩
          have hzw : emb wz = z := JacoVert.ext rfl
          exact ⟨wz, hzw.symm ▸ hz, hzw⟩
        refine ⟨s, mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, hmap⟩
        · intro a ha b hb hab
          have ha' : emb a ∈ t := hmap ▸ mem_map_of_mem emb.toEmbedding ha
          have hb' : emb b ∈ t := hmap ▸ mem_map_of_mem emb.toEmbedding hb
          exact emb.map_rel_iff.mp (ht3.isClique ha' hb' (emb.injective.ne hab))
        · rw [← card_map emb.toEmbedding, hmap, ht3.card_eq])).symm
  · let H : Finset (JacoVert n) := Finset.univ.filter fun w : JacoVert n ↦ v < w
    let H' : Finset (JacoVert (n + 1)) := H.map emb.toEmbedding
    have hcard_H' : #H' = n - (v.1 : ℕ) := (card_map _).trans (card_filter_gt_jacoVert n v)
    rw [← hcard_H', ← card_powersetCard 2 H']
    have hH'_clique : (jacoGraph (n + 1)).IsClique (H' : Set (JacoVert (n + 1))) := by
      intro x hx y hy hxy
      rw [mem_coe, mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact emb.map_rel_iff.mpr
        (isClique_hopeSet hv.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
          fun h ↦ hxy (congrArg emb h))
    refine Finset.card_bij
      (fun s _ ↦ s.erase topV)
      (fun s hs ↦ by
        rcases mem_filter.mp hs with ⟨hs3, htop_mem⟩
        rw [mem_cliqueFinset_iff] at hs3
        rw [mem_powersetCard]
        refine ⟨fun z hz ↦ ?_, by rw [card_erase_of_mem htop_mem, hs3.card_eq]⟩
        rcases mem_erase.mp hz with ⟨hz_ne, hz_mem⟩
        have hz_lt : (z.1 : ℕ) ≤ n := by
          rcases eq_or_lt_of_le z.2 with heq | hlt
          · exact absurd (JacoVert.ext heq) hz_ne
          · exact Nat.le_of_lt_succ hlt
        let w : JacoVert n := ⟨z.1, hz_lt⟩
        have hzw : emb w = z := JacoVert.ext rfl
        have hadj : (jacoGraph (n + 1)).Adj (emb w) topV :=
          hzw ▸ hs3.isClique hz_mem htop_mem hz_ne
        exact hzw ▸ mem_map_of_mem emb.toEmbedding
          (mem_filter.mpr ⟨mem_univ _, (hadj_top_iff w).mp hadj⟩))
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 := (mem_filter.mp hs₁).2
        have h2 := (mem_filter.mp hs₂).2
        rw [← insert_erase h1, ← insert_erase h2, heq])
      (fun t ht ↦ by
        rcases mem_powersetCard.mp ht with ⟨ht_sub, ht_card⟩
        have htop_not : topV ∉ t := fun hmem ↦ by
          rcases mem_map.mp (ht_sub hmem) with ⟨w, _, hw_eq⟩
          have hle := w.2
          have heq_nat : (w.1 : ℕ) = n + 1 :=
            congrArg (fun z : JacoVert (n + 1) ↦ (z.1 : ℕ)) hw_eq
          omega
        refine ⟨insert topV t, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
          mem_insert_self _ _⟩, erase_insert htop_not⟩
        · rw [coe_insert, isClique_insert_of_notMem htop_not]
          refine ⟨hH'_clique.subset (Finset.coe_subset.mpr ht_sub), fun z hz ↦ ?_⟩
          rcases mem_map.mp (ht_sub hz) with ⟨w, hw, rfl⟩
          exact ((hadj_top_iff w).mpr (mem_filter.mp hw).2).symm
        · rw [card_insert_of_notMem htop_not, ht_card])

/-- Recursive formula for the primitive hole number of $J_{n+1}^\ast(1)$ ($n \ge 4$) in terms of
$J_n^\ast(1)$ and its prime Jaconian vertex `v`. -/
theorem primitiveHoleNum_jacoGraph_succ {n : ℕ} (hn : 4 ≤ n) {v : JacoVert n}
    (hv : IsPrimeJaconianVertex n v) :
    primitiveHoleNum (jacoGraph (n + 1)) =
      primitiveHoleNum (jacoGraph n) +
        ∑ j ∈ Finset.Icc 1 ((n - (v.1 : ℕ)) - 1), ((n - (v.1 : ℕ)) - j) :=
  primitiveHoleNum_jacoGraph_succ_of_two_le (by omega) hv

/-- Counterexample showing that "prime" cannot be omitted from the Jaconian vertex hypothesis: on
the connected graph $J_4^\ast(1)$, vertex $v_3$ belongs to `jaconianVertices 4` (with maximum
degree $2$), yet $h(J_5^\ast(1)) = 1 \ne 0 + 0 = h(J_4^\ast(1)) + \sum_{j=1}^{0} (1 - j)$. -/
theorem jacoGraph_four_nonprime_jaconian_counterexample :
    let v₃ : JacoVert 4 := ⟨⟨3, by decide⟩, by decide⟩
    4 ≤ 4 ∧ (jacoGraph 4).Connected ∧ v₃ ∈ jaconianVertices 4 ∧ ¬ IsPrimeJaconianVertex 4 v₃ ∧
      primitiveHoleNum (jacoGraph 5) = 1 ∧ primitiveHoleNum (jacoGraph 4) = 0 ∧
      primitiveHoleNum (jacoGraph 5) ≠
        primitiveHoleNum (jacoGraph 4) +
          ∑ j ∈ Finset.Icc 1 ((4 - (v₃.1 : ℕ)) - 1), ((4 - (v₃.1 : ℕ)) - j) := by
  refine ⟨le_rfl, jacoGraph_connected (by decide), by decide, by decide, ?_, ?_, ?_⟩
  · rw [primitiveHoleNum_eq_card_cliqueFinset]; decide
  · rw [primitiveHoleNum_eq_card_cliqueFinset]; decide
  · rw [primitiveHoleNum_eq_card_cliqueFinset, primitiveHoleNum_eq_card_cliqueFinset]; decide

/-! ### 6. Out-Neighborhood Clique Decomposition, Closed-Form Sums, and Non-Vacuity -/

/-- Universal out-neighborhood clique property: for every `n` and every vertex `u : JacoVert n`,
the out-neighborhood `(jacoDigraph n).outNeighborSet u` induces a clique in `jacoGraph n`. -/
theorem isClique_outNeighborSet_jacoDigraph (n : ℕ) (u : JacoVert n) :
    (jacoGraph n).IsClique ((jacoDigraph n).outNeighborSet u) := by
  intro a ha b hb hab
  rw [Digraph.mem_outNeighborSet_iff, jacoDigraph_def, Digraph.induce_adj] at ha hb
  wlog hab_lt : a < b generalizing a b
  · exact (this hb ha hab.symm (lt_of_le_of_ne (le_of_not_gt hab_lt) hab.symm)).symm
  rw [jacoGraph_adj_of_lt hab_lt, jacoDigraph_def, Digraph.induce_adj]
  exact infiniteJacoDigraph_adj_of_between hb ha.1 hab_lt

/-- Every $3$-clique of `jacoGraph n` is nonempty. -/
private theorem cliqueFinset_three_nonempty {n : ℕ} {s : Finset (JacoVert n)}
    (hs : s ∈ (jacoGraph n).cliqueFinset 3) : s.Nonempty :=
  Finset.card_pos.mp (by rw [(mem_cliqueFinset_iff.mp hs).card_eq]; decide)

/-- The number of primitive holes of `jacoGraph n` whose minimum-index vertex is `u` equals
`((jacoDigraph n).outDegree u).choose 2`. -/
private theorem card_cliques_with_min_eq_choose_outDegree (n : ℕ) (u : JacoVert n) :
    #(((jacoGraph n).cliqueFinset 3).filter fun s ↦ u ∈ s ∧ ∀ x ∈ s, u ≤ x) =
      ((jacoDigraph n).outDegree u).choose 2 := by
  let outF : Finset (JacoVert n) := Finset.univ.filter fun w ↦ (jacoDigraph n).Adj u w
  have hout_card : #outF = (jacoDigraph n).outDegree u :=
    ((jacoDigraph n).outDegree_eq_card_filter u).symm
  rw [← hout_card, ← card_powersetCard 2 outF]
  refine Finset.card_bij
    (fun s _ ↦ s.erase u)
    (fun s hs ↦ by
      rcases mem_filter.mp hs with ⟨hs3, hu_mem, hu_min⟩
      rw [mem_cliqueFinset_iff] at hs3
      rw [mem_powersetCard]
      refine ⟨fun w hw ↦ ?_, by rw [card_erase_of_mem hu_mem, hs3.card_eq]⟩
      rcases mem_erase.mp hw with ⟨hw_ne, hw_mem⟩
      have huw_lt : u < w := lt_of_le_of_ne (hu_min w hw_mem) hw_ne.symm
      have hadj : (jacoDigraph n).Adj u w :=
        (jacoGraph_adj_of_lt huw_lt).mp (hs3.isClique hu_mem hw_mem huw_lt.ne)
      exact mem_filter.mpr ⟨mem_univ _, hadj⟩)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have h1 := (mem_filter.mp hs₁).2.1
      have h2 := (mem_filter.mp hs₂).2.1
      rw [← insert_erase h1, ← insert_erase h2, heq])
    (fun t ht ↦ by
      rcases mem_powersetCard.mp ht with ⟨ht_sub, ht_card⟩
      have hu_not : u ∉ t := fun hmem ↦
        lt_irrefl u (jacoDigraph_adj u u |>.mp (mem_filter.mp (ht_sub hmem)).2).1
      refine ⟨insert u t, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
        mem_insert_self _ _, ?_⟩, erase_insert hu_not⟩
      · rw [coe_insert, isClique_insert_of_notMem hu_not]
        refine ⟨(isClique_outNeighborSet_jacoDigraph n u).subset
          (fun w hw ↦ (mem_filter.mp (ht_sub hw)).2), fun w hw ↦ ?_⟩
        exact (jacoGraph_adj_iff u w).mpr (Or.inl (mem_filter.mp (ht_sub hw)).2)
      · rw [card_insert_of_notMem hu_not, ht_card]
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxt
        · exact le_rfl
        · exact (jacoDigraph_adj u x |>.mp (mem_filter.mp (ht_sub hxt)).2).1.le)

/-- Unfiltered out-degree binomial decomposition of `primitiveHoleNum (jacoGraph n)`. -/
private theorem primitiveHoleNum_jacoGraph_eq_sum_univ_choose_outDegree (n : ℕ) :
    primitiveHoleNum (jacoGraph n) =
      ∑ v : JacoVert n, ((jacoDigraph n).outDegree v).choose 2 := by
  rw [primitiveHoleNum_eq_card_cliqueFinset]
  let minMap : Finset (JacoVert n) → Option (JacoVert n) :=
    fun s ↦ if h : s.Nonempty then some (s.min' h) else none
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := minMap) (s := (jacoGraph n).cliqueFinset 3)
    (t := Finset.univ.map ⟨some, Option.some_injective _⟩)
    (fun s hs ↦ by
      have hne := cliqueFinset_three_nonempty hs
      exact mem_map.mpr ⟨s.min' hne, mem_univ _, by simp [minMap, hne]⟩)
  rw [hpart, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← card_cliques_with_min_eq_choose_outDegree n u]
  congr 1
  ext s
  simp only [mem_filter, Function.Embedding.coeFn_mk]
  refine and_congr_right fun hs ↦ ?_
  have hne := cliqueFinset_three_nonempty hs
  have hmin : (minMap s = some u) ↔ s.min' hne = u := by simp [minMap, hne]
  rw [hmin]
  exact ⟨fun h ↦ h ▸ ⟨min'_mem s hne, fun x hx ↦ min'_le s x hx⟩,
    fun ⟨hu_mem, hu_le⟩ ↦ le_antisymm (min'_le s u hu_mem) (hu_le _ (min'_mem s hne))⟩

/-- Closed-form out-degree formula for the primitive hole number of $J_n^\ast(1)$ (valid for all
`n : ℕ`): every vertex $v$ of out-degree $d^+(v) \ge 2$ contributes $\binom{d^+(v)}{2}$ primitive
holes. -/
theorem primitiveHoleNum_jacoGraph_eq_sum_choose_outDegree (n : ℕ) :
    primitiveHoleNum (jacoGraph n) =
      ∑ v ∈ Finset.univ.filter (fun v : JacoVert n ↦ 2 ≤ (jacoDigraph n).outDegree v),
        ((jacoDigraph n).outDegree v).choose 2 := by
  rw [primitiveHoleNum_jacoGraph_eq_sum_univ_choose_outDegree,
    ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun v : JacoVert n ↦ 2 ≤ (jacoDigraph n).outDegree v)]
  have hzero : ∑ v ∈ Finset.univ.filter (fun v : JacoVert n ↦ ¬ 2 ≤ (jacoDigraph n).outDegree v),
      ((jacoDigraph n).outDegree v).choose 2 = 0 :=
    Finset.sum_eq_zero fun v hv ↦
      Nat.choose_eq_zero_of_lt (lt_of_not_ge (mem_filter.mp hv).2)
  rw [hzero, add_zero]

/-- Standing-assumption counterexample on $J_7^\ast(1)$ ($n = 7 \ge 5$, connected) refuting the
linear summand formula $\sum_{d^+(v_j) \ge 2} (d^+(v_j) - 1)$: $h(J_7^\ast(1)) = 5$, whereas the
linear sum equals $4$. -/
theorem jacoGraph_seven_counterexample_sum_outDegree_sub_one :
    5 ≤ 7 ∧ (jacoGraph 7).Connected ∧ primitiveHoleNum (jacoGraph 7) = 5 ∧
      (∑ v ∈ Finset.univ.filter (fun v : JacoVert 7 ↦ 2 ≤ (jacoDigraph 7).outDegree v),
        ((jacoDigraph 7).outDegree v - 1)) = 4 ∧
      primitiveHoleNum (jacoGraph 7) ≠
        ∑ v ∈ Finset.univ.filter (fun v : JacoVert 7 ↦ 2 ≤ (jacoDigraph 7).outDegree v),
          ((jacoDigraph 7).outDegree v - 1) := by
  have h5 : primitiveHoleNum (jacoGraph 7) = 5 := by
    rw [primitiveHoleNum_eq_card_cliqueFinset]; decide
  have h4 : (∑ v ∈ Finset.univ.filter (fun v : JacoVert 7 ↦ 2 ≤ (jacoDigraph 7).outDegree v),
      ((jacoDigraph 7).outDegree v - 1)) = 4 := by
    simp_rw [Digraph.outDegree_eq_card_filter]
    decide
  exact ⟨by decide, jacoGraph_connected (by decide), h5, h4, by omega⟩

/-- Sharp decomposition of $h(J_n^\ast(1))$ across any Jaconian vertex `v ∈ jaconianVertices n`
(valid for all `n : ℕ` and every Jaconian vertex, prime or non-prime): vertices strictly above `v`
form a Hope clique contributing $\binom{n - i}{3}$ primitive holes, while vertices $w \le v$ with
$d^+(w) \ge 2$ contribute $\binom{d^+(w)}{2}$. -/
theorem primitiveHoleNum_jacoGraph_eq_choose_add_sum_choose {n : ℕ} {v : JacoVert n}
    (hv : v ∈ jaconianVertices n) :
    primitiveHoleNum (jacoGraph n) =
      (n - (v.1 : ℕ)).choose 3 +
        ∑ w ∈ Finset.univ.filter (fun w : JacoVert n ↦ 2 ≤ (jacoDigraph n).outDegree w ∧ w ≤ v),
          ((jacoDigraph n).outDegree w).choose 2 := by
  rw [primitiveHoleNum_eq_card_cliqueFinset,
    ← Finset.card_filter_add_card_filter_not
      (fun s : Finset (JacoVert n) ↦ ∀ x ∈ s, v < x) (s := (jacoGraph n).cliqueFinset 3)]
  congr 1
  · let H : Finset (JacoVert n) := Finset.univ.filter fun w : JacoVert n ↦ v < w
    have hcard_H : #H = n - (v.1 : ℕ) := card_filter_gt_jacoVert n v
    rw [← hcard_H, ← card_powersetCard 3 H]
    congr 1
    ext s
    rw [mem_filter, mem_cliqueFinset_iff, mem_powersetCard]
    refine ⟨fun ⟨hs3, hall⟩ ↦ ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, hall x hx⟩, hs3.card_eq⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨(isClique_hopeSet hv).subset
        (fun x hx ↦ (mem_filter.mp (hsub hx)).2), hcard⟩, fun x hx ↦ (mem_filter.mp (hsub hx)).2⟩⟩
  · let S := ((jacoGraph n).cliqueFinset 3).filter fun s ↦ ¬ ∀ x ∈ s, v < x
    let minMap : Finset (JacoVert n) → Option (JacoVert n) :=
      fun s ↦ if h : s.Nonempty then some (s.min' h) else none
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := minMap) (s := S)
      (t := (Finset.univ.filter fun w : JacoVert n ↦ w ≤ v).map ⟨some, Option.some_injective _⟩)
      (fun s hs ↦ by
        rcases mem_filter.mp hs with ⟨hs3, hnot_all⟩
        push Not at hnot_all
        rcases hnot_all with ⟨x, hx, hxv⟩
        have hne := cliqueFinset_three_nonempty hs3
        exact mem_map.mpr ⟨s.min' hne,
          mem_filter.mpr ⟨mem_univ _, (min'_le s x hx).trans hxv⟩, by simp [minMap, hne]⟩)
    rw [hpart, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hfib : ∀ w ∈ Finset.univ.filter (fun w : JacoVert n ↦ w ≤ v),
        #(S.filter fun s ↦ minMap s = some w) = ((jacoDigraph n).outDegree w).choose 2 := by
      intro w hw
      have hw_le : w ≤ v := (mem_filter.mp hw).2
      rw [← card_cliques_with_min_eq_choose_outDegree n w]
      congr 1
      ext s
      simp only [S, mem_filter]
      refine ⟨fun ⟨⟨hs3, _⟩, hmin⟩ ↦ ?_, fun ⟨hs3, hw_mem, hw_min⟩ ↦ ?_⟩
      · have hne := cliqueFinset_three_nonempty hs3
        have hmin' : s.min' hne = w := by simpa [minMap, hne] using hmin
        exact ⟨hs3, hmin' ▸ min'_mem s hne, fun x hx ↦ hmin' ▸ min'_le s x hx⟩
      · have hne := cliqueFinset_three_nonempty hs3
        have hmin_eq : s.min' hne = w :=
          le_antisymm (min'_le s w hw_mem) (hw_min _ (min'_mem s hne))
        refine ⟨⟨hs3, fun hall ↦ not_lt_of_ge hw_le (hall w hw_mem)⟩, ?_⟩
        simp [minMap, hne, hmin_eq]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun w : JacoVert n ↦ w ≤ v)
      (fun w : JacoVert n ↦ 2 ≤ (jacoDigraph n).outDegree w)]
    have hzero : ∑ w ∈ (Finset.univ.filter fun w : JacoVert n ↦ w ≤ v).filter
        (fun w : JacoVert n ↦ ¬ 2 ≤ (jacoDigraph n).outDegree w),
        ((jacoDigraph n).outDegree w).choose 2 = 0 :=
      Finset.sum_eq_zero fun w hw ↦
        Nat.choose_eq_zero_of_lt (lt_of_not_ge (mem_filter.mp hw).2)
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simp [and_comm]

/-- Standing-assumption counterexample on $J_7^\ast(1)$ ($n = 7 \ge 5$, connected): for EVERY
Jaconian vertex $v \in \mathbb{J}_7(1)$, $h(J_7^\ast(1)) = 5$ disagrees with
$\binom{7 - i}{3} + \sum_{d^+(w) \ge 2,\, w \le v} (d^+(w) - 1) = 4$. -/
theorem jacoGraph_seven_counterexample_choose_add_sum_sub_one :
    5 ≤ 7 ∧ (jacoGraph 7).Connected ∧
      ∀ v ∈ jaconianVertices 7,
        primitiveHoleNum (jacoGraph 7) ≠
          (7 - (v.1 : ℕ)).choose 3 +
            ∑ w ∈ Finset.univ.filter
                (fun w : JacoVert 7 ↦ 2 ≤ (jacoDigraph 7).outDegree w ∧ w ≤ v),
              ((jacoDigraph 7).outDegree w - 1) := by
  refine ⟨by decide, jacoGraph_connected (by decide), ?_⟩
  simp_rw [primitiveHoleNum_eq_card_cliqueFinset, Digraph.outDegree_eq_card_filter]
  decide

/-- Joint intended-domain non-vacuity witness on the concrete connected, non-complete, non-acyclic
Jaco graph $J_7^\ast(1)$: it has maximum degree $4$, $10$ edges, $5$ primitive holes (growing to
$8$ in $J_8^\ast(1)$), and possesses internal vertices. -/
theorem jacoGraph_seven_intended_domain_witness :
    (jacoGraph 7).Connected ∧
      jacoGraph 7 ≠ ⊤ ∧
      ¬ (jacoGraph 7).IsAcyclic ∧
      (jacoGraph 7).maxDegree = 4 ∧
      #((jacoGraph 7).edgeFinset) = 10 ∧
      primitiveHoleNum (jacoGraph 7) = 5 ∧
      primitiveHoleNum (jacoGraph 8) = 8 ∧
      ∃ v : JacoVert 7, IsInternalVertex (jacoGraph 7) v := by
  have hph7 : primitiveHoleNum (jacoGraph 7) = 5 := by
    rw [primitiveHoleNum_eq_card_cliqueFinset]; decide
  have hph8 : primitiveHoleNum (jacoGraph 8) = 8 := by
    rw [primitiveHoleNum_eq_card_cliqueFinset]; decide
  refine ⟨jacoGraph_connected (by decide), ?_, ?_, by decide, by decide, hph7, hph8, ?_⟩
  · intro htop
    have hadj : (jacoGraph 7).Adj ⟨⟨1, by decide⟩, by decide⟩ ⟨⟨3, by decide⟩, by decide⟩ := by
      rw [htop]; decide
    exact absurd hadj (by decide)
  · intro hacyc
    have hzero := primitiveHoleNum_eq_zero_of_isAcyclic hacyc
    omega
  · refine ⟨⟨⟨2, by decide⟩, by decide⟩, ?_⟩
    rw [isInternalVertex_iff_two_le_degree]
    decide

end Papers.arxiv_1503_04526
