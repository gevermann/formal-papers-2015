module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "A
   Study on Edge-Set Graphs of Certain Graphs", arXiv:1507.02546 (v1),
   https://arxiv.org/abs/1507.02546v1, DOI: https://doi.org/10.5120/ijca2015906385. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_02546.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Structural and Degree Properties of Edge-Set Graphs

Formalization of the compiled Section 2 structural and extremal degree theorems (excluding
`Thm-2.8`), including minimum-degree and regular-graph results (Theorem 2.18 / `Thm-3.3`,
Proposition 2.19 / `Ppn-3.4`, and the regular-graph minimum-degree formula at L327; line 250 is
`%`-commented in the source) from Johan Kok, N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set
Graphs of Certain Graphs* (`arXiv:1507.02546v1`), under standard Lean axioms inside
`namespace Papers.arxiv_1507_02546`.

## Main declarations

- `edgeSetGraph_pathGraph_two_iso`, `edgeSetGraph_pathGraph_three_iso_top`,
  `edgeSetGraph_pathGraph_three_iso`: concrete edge-set graphs $\mathscr{G}_{P_2} \cong K_1$ and
  $\mathscr{G}_{P_3} \cong C_3 \cong K_3$.
- `edgeDegreeAt_le_of_degree_le`: monotonicity of endpoint edge-degrees with vertex degrees.
- `edgeSetGraph_pathGraph_four_not_complete`, `edgeSetGraph_pathGraph_four_degrees`,
  `edgeSetGraph_cycleGraph_three_iso`, `edgeSetGraph_starGraph_three_iso`: concrete three-edge
  illustrations $\mathscr{G}_{P_4}$, $\mathscr{G}_{C_3} \cong K_7$, and
  $\mathscr{G}_{K_{1,3}} \cong K_7$.
- `edgeSetGraph_induce_singletons_iso_lineGraph`: singleton-induced subgraph of `edgeSetGraph G`
  is isomorphic to `G.lineGraph`.
- `edgeSetGraph_maxDegree_eq`, `edgeSetGraph_minDegree_ge`: $\Delta(\mathscr{G}_G)$ and lower
  bound $\delta(\mathscr{G}_G) \ge 2(\varepsilon - 1)$ for connected graphs.
- `edgeSetGraph_starGraph_eq_top`, `edgeSetGraph_eq_top_iff_iso_starGraph`,
  `edgeSetGraph_cycleGraph_eq_top_iff`: characterization of complete edge-set graphs for
  $\varepsilon \ge 4$ as star graphs, plus small stars and cycles.
- `edgeSetGraph_isUniversal_of_isConnectedEdgeDominatingSet`,
  `edgeSetGraph_degree_eq_maxDegree_of_superset_ced`, `edgeSetGraph_degree_univ_eq_maxDegree`,
  `remark_edgeSet_erase_counterexample_pathGraph_four`,
  `isConnectedEdgeDominatingSet_edgeSet_sdiff_iff`,
  `isConnectedEdgeDominatingSet_edgeSet_sdiff_of_not_isBridge`: CED sets yield universal
  maximum-degree vertices, together with the counterexample and sharp repair for deleting an edge.
- `edgeSetGraph_degree_singleton`, `edgeSetGraph_singleton_minDegree_of_min_edgeDegree`,
  `edgeSetGraph_minDegree_of_isRegularOfDegree`,
  `regular_minDegree_paper_formula_counterexample`: singleton degree formula, minimum-degree
  characterization via minimum edge-degree, and the corrected regular-graph $\delta$ formula.

## Source correspondence

- Section 2 (`Edge_Set_Graphs_Sudev.tex:129`): `edgeSetGraph_pathGraph_two_iso`,
  `edgeSetGraph_pathGraph_three_iso_top`, `edgeSetGraph_pathGraph_three_iso`.
- Section 2 (`Edge_Set_Graphs_Sudev.tex:158`): `edgeDegreeAt_le_of_degree_le`.
- Illustration, `Figure-1`, `Figure-2` (`Edge_Set_Graphs_Sudev.tex:160-178`):
  `edgeSetGraph_pathGraph_four_card_verts`, `edgeSetGraph_pathGraph_four_not_adj_singletons`,
  `edgeSetGraph_pathGraph_four_not_complete`, `edgeSetGraph_pathGraph_four_degrees`,
  `edgeSetGraph_cycleGraph_three_iso`, `edgeSetGraph_starGraph_three_iso`.
- Proposition 2.5 (`Edge_Set_Graphs_Sudev.tex:182-184`):
  `edgeSetGraph_induce_singletons_iso_lineGraph`.
- `Thm-2.6` (`Edge_Set_Graphs_Sudev.tex:191-193`): `edgeSetGraph_maxDegree_eq`,
  `edgeSetGraph_minDegree_ge`.
- `Thm-2.7` (`Edge_Set_Graphs_Sudev.tex:201-203`) and `Edge_Set_Graphs_Sudev.tex:210`:
  `edgeSetGraph_starGraph_eq_top`, `edgeSetGraph_eq_top_iff_iso_starGraph`,
  `edgeSetGraph_starGraph_fin_two`, `edgeSetGraph_starGraph_fin_three`,
  `edgeSetGraph_starGraph_fin_four`, `edgeSetGraph_cycleGraph_ne_top_of_four_le`,
  `edgeSetGraph_cycleGraph_eq_top_iff`.
- `Thm-2.9` / Thm 2.10 (`Edge_Set_Graphs_Sudev.tex:233-235`):
  `edgeSetGraph_isUniversal_of_isConnectedEdgeDominatingSet`,
  `edgeSetGraph_degree_eq_maxDegree_of_superset_ced`.
- Remark 2.11 (`Edge_Set_Graphs_Sudev.tex:246-248`): `edgeSetGraph_degree_univ_eq_maxDegree`,
  `remark_edgeSet_erase_counterexample_pathGraph_four`,
  `isConnectedEdgeDominatingSet_edgeSet_sdiff_iff`,
  `isConnectedEdgeDominatingSet_edgeSet_sdiff_of_not_isBridge`.
- Theorem 2.18 / `Thm-3.3` (`Edge_Set_Graphs_Sudev.tex:309-311`):
  `edgeSetGraph_singleton_minDegree_of_min_edgeDegree`.
- Proposition 2.19 / `Ppn-3.4` and regular-graph corollaries
  (`Edge_Set_Graphs_Sudev.tex:318-327`):
  `edgeSetGraph_degree_singleton`, `edgeDegree_eq_of_isRegularOfDegree`,
  `twice_card_edgeSet_of_isRegularOfDegree`,
  `edgeSetGraph_singleton_degree_eq_minDegree_of_isRegularOfDegree`,
  `edgeSetGraph_minDegree_of_isRegularOfDegree`,
  `regular_minDegree_paper_formula_counterexample`.

## Statement notes

- In `Figure-2` (`Edge_Set_Graphs_Sudev.tex:175`), the caption prints $\mathscr{G}_{C_4} =
  \mathscr{G}_{K_{1,3}} = K_7$, a typo for $\mathscr{G}_{C_3} = \mathscr{G}_{K_{1,3}} = K_7$
  (compare `Edge_Set_Graphs_Sudev.tex:180`, and note `edgeSetGraph_cycleGraph_ne_top_of_four_le`).
- In the Remark (`Edge_Set_Graphs_Sudev.tex:246-248`), deleting an edge $e$ from $E(G)$ need not
  yield a connected edge dominating set or a maximum-degree vertex when $e$ is a cut-edge
  disconnecting $L(G)$; `remark_edgeSet_erase_counterexample_pathGraph_four` exhibits $P_4$ with
  $e = s(1,2)$, while `isConnectedEdgeDominatingSet_edgeSet_sdiff_iff` and
  `isConnectedEdgeDominatingSet_edgeSet_sdiff_of_not_isBridge` provide the sharp condition.
- In `Edge_Set_Graphs_Sudev.tex:327`, the formula for an $r$-regular graph on $\nu$ vertices
  writes $2^{\frac{1}{2} r \nu}(1 - 2^{-\frac{1}{2}(r-1)})$ instead of the true
  $2^\varepsilon - 2^{\varepsilon - 2(r-1)}$ where $2\varepsilon = r\nu$;
  `regular_minDegree_paper_formula_counterexample` refutes the printed formula on $K_4$
  ($r = 3$, $\nu = 4$) and `edgeSetGraph_minDegree_of_isRegularOfDegree` proves the repair.
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

/-! ### General Line-Graph and Completeness Bridges -/

/-- `edgeSetGraph G` is complete if and only if the line graph `G.lineGraph` is complete. -/
theorem edgeSetGraph_eq_top_iff_lineGraph_eq_top {V : Type*} (G : SimpleGraph V) :
    edgeSetGraph G = ⊤ ↔ G.lineGraph = ⊤ := by
  constructor
  · intro htop
    ext e f
    simp only [SimpleGraph.top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun hne ↦ ?_⟩
    let S : NonemptySubset G.edgeSet := ⟨{e}, Finset.singleton_nonempty e⟩
    let T : NonemptySubset G.edgeSet := ⟨{f}, Finset.singleton_nonempty f⟩
    have hST : S ≠ T := fun h ↦ by
      have hmem : e ∈ ({f} : Finset G.edgeSet) := by
        have := congrArg Subtype.val h
        dsimp [S, T] at this
        rw [← this]
        exact Finset.mem_singleton_self e
      exact hne (Finset.mem_singleton.mp hmem)
    have hadj : (edgeSetGraph G).Adj S T := by rw [htop]; exact hST
    rw [edgeSetGraph_adj] at hadj
    obtain ⟨_, e', he', f', hf', hlg⟩ := hadj
    rw [Finset.mem_singleton] at he' hf'
    rwa [← he', ← hf']
  · intro htop
    ext S T
    simp only [SimpleGraph.top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun hST ↦ ?_⟩
    rw [edgeSetGraph_adj]
    refine ⟨hST, ?_⟩
    by_cases hsub : S.1 ⊆ T.1
    · have hssub : S.1 ⊂ T.1 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hST (Subtype.ext h)⟩
      obtain ⟨f, hfT, hfS⟩ := Finset.exists_of_ssubset hssub
      obtain ⟨e, heS⟩ := S.2
      exact ⟨e, heS, f, hfT, by rw [htop]; exact fun h ↦ hfS (h ▸ heS)⟩
    · obtain ⟨e, heS, heT⟩ := Finset.not_subset.mp hsub
      obtain ⟨f, hfT⟩ := T.2
      exact ⟨e, heS, f, hfT, by rw [htop]; exact fun h ↦ heT (h ▸ hfT)⟩

private noncomputable def isoTopOfEqTop {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {n : ℕ} (htop : edgeSetGraph G = ⊤)
    (hcard : Fintype.card (NonemptySubset G.edgeSet) = n) :
    edgeSetGraph G ≃g (⊤ : SimpleGraph (Fin n)) :=
  let φ : NonemptySubset G.edgeSet ≃ Fin n := Fintype.equivFinOfCardEq hcard
  { toEquiv := φ
    map_rel_iff' := fun {S T} ↦ by rw [htop]; simp [φ.apply_eq_iff_eq] }

/-- The induced subgraph of `edgeSetGraph G` on singleton edge-subsets is isomorphic to the line
graph `G.lineGraph`. -/
noncomputable def edgeSetGraph_induce_singletons_iso_lineGraph {V : Type*} (G : SimpleGraph V) :
    (edgeSetGraph G).induce {S : NonemptySubset G.edgeSet | S.1.card = 1} ≃g G.lineGraph := by
  classical
  refine
    { toFun := fun S ↦ Classical.choose S.1.2
      invFun := fun e ↦ ⟨⟨{e}, Finset.singleton_nonempty e⟩, Finset.card_singleton e⟩
      left_inv := fun S ↦ ?_
      right_inv := fun e ↦ ?_
      map_rel_iff' := fun {S T} ↦ ?_ }
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp S.2
    have hmem : Classical.choose S.1.2 ∈ ({a} : Finset G.edgeSet) :=
      ha ▸ Classical.choose_spec S.1.2
    rw [Finset.mem_singleton] at hmem
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    rw [hmem]
    exact ha.symm
  · exact Finset.mem_singleton.mp (Classical.choose_spec (Finset.singleton_nonempty e))
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp S.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp T.2
    have hca : Classical.choose S.1.2 = a :=
      Finset.mem_singleton.mp (ha ▸ Classical.choose_spec S.1.2)
    have hcb : Classical.choose T.1.2 = b :=
      Finset.mem_singleton.mp (hb ▸ Classical.choose_spec T.1.2)
    simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, edgeSetGraph_adj]
    rw [hca, hcb]
    constructor
    · intro hadj
      refine ⟨fun h ↦ hadj.ne ?_, a, by simp [ha], b, by simp [hb], hadj⟩
      have hset : ({a} : Finset G.edgeSet) = {b} := by
        simpa [ha, hb] using congrArg (fun x : NonemptySubset G.edgeSet ↦ x.1) h
      exact Finset.singleton_injective hset
    · rintro ⟨_, e, he, f, hf, hadj⟩
      rw [ha, Finset.mem_singleton] at he
      rw [hb, Finset.mem_singleton] at hf
      rwa [← he, ← hf]

/-! ### Concrete Examples and Monotonicity -/

/-- The edge-set graph of $P_2$ is isomorphic to $K_1$. -/
noncomputable def edgeSetGraph_pathGraph_two_iso :
    edgeSetGraph (pathGraph 2) ≃g (⊤ : SimpleGraph (Fin 1)) := by
  have hcardE : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hcard : Fintype.card (NonemptySubset (pathGraph 2).edgeSet) = 1 := by
    rw [edgeSetGraph_card_verts_edgeFinset, hcardE]; norm_num
  have : Subsingleton (NonemptySubset (pathGraph 2).edgeSet) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact isoTopOfEqTop (pathGraph 2) (Subsingleton.elim _ _) hcard

/-- The edge-set graph of $P_3$ is isomorphic to $K_3$. -/
noncomputable def edgeSetGraph_pathGraph_three_iso_top :
    edgeSetGraph (pathGraph 3) ≃g (⊤ : SimpleGraph (Fin 3)) := by
  have hlg : (pathGraph 3).lineGraph = ⊤ := by
    ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨hne, 1, ?_, ?_⟩
    · induction e₁ using Sym2.ind with | _ a b =>
      have hadj : (pathGraph 3).Adj a b := he₁
      rw [pathGraph_adj] at hadj
      fin_cases a <;> fin_cases b <;> simp_all
    · induction e₂ using Sym2.ind with | _ a b =>
      have hadj : (pathGraph 3).Adj a b := he₂
      rw [pathGraph_adj] at hadj
      fin_cases a <;> fin_cases b <;> simp_all
  have hcardE : (pathGraph 3).edgeFinset.card = 2 := by decide
  have hcard : Fintype.card (NonemptySubset (pathGraph 3).edgeSet) = 3 := by
    rw [edgeSetGraph_card_verts_edgeFinset, hcardE]; norm_num
  exact isoTopOfEqTop (pathGraph 3)
    ((edgeSetGraph_eq_top_iff_lineGraph_eq_top (pathGraph 3)).mpr hlg) hcard

/-- The edge-set graph of $P_3$ is isomorphic to $C_3$. -/
noncomputable def edgeSetGraph_pathGraph_three_iso :
    edgeSetGraph (pathGraph 3) ≃g cycleGraph 3 :=
  edgeSetGraph_pathGraph_three_iso_top.trans
    { toEquiv := Equiv.refl _, map_rel_iff' := by simp [cycleGraph_three_eq_top] }

/-- Endpoint edge-degrees are monotone in the vertex degrees: if `G.degree u ≤ G.degree v`, then
`edgeDegreeAt G u e ≤ edgeDegreeAt G v f` for any incident edges `e`, `f`. -/
theorem edgeDegreeAt_le_of_degree_le {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    {e f : Sym2 V} (he : e ∈ G.incidenceSet u) (hf : f ∈ G.incidenceSet v)
    (hdeg : G.degree u ≤ G.degree v) :
    edgeDegreeAt G u e ≤ edgeDegreeAt G v f := by
  rw [edgeDegreeAt_eq_degree_sub_one G u he, edgeDegreeAt_eq_degree_sub_one G v hf]
  omega

private def p4e1 : (pathGraph 4).edgeSet := ⟨s(0, 1), by decide⟩
private def p4e2 : (pathGraph 4).edgeSet := ⟨s(1, 2), by decide⟩
private def p4e3 : (pathGraph 4).edgeSet := ⟨s(2, 3), by decide⟩

private lemma p4_edge_cases (e : (pathGraph 4).edgeSet) :
    e = p4e1 ∨ e = p4e2 ∨ e = p4e3 := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ a b =>
  have hadj : (pathGraph 4).Adj a b := he
  rw [pathGraph_adj] at hadj
  fin_cases a <;> fin_cases b <;> simp_all [p4e1, p4e2, p4e3]

private lemma p4_lg_adj12 : (pathGraph 4).lineGraph.Adj p4e1 p4e2 :=
  SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨by decide, 1, by simp [p4e1], by simp [p4e2]⟩

private lemma p4_lg_adj23 : (pathGraph 4).lineGraph.Adj p4e2 p4e3 :=
  SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨by decide, 2, by simp [p4e2], by simp [p4e3]⟩

private lemma p4_lg_not_adj13 : ¬ (pathGraph 4).lineGraph.Adj p4e1 p4e3 := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  rintro ⟨_, v, hv1, hv3⟩
  fin_cases v <;> simp [p4e1, p4e3] at hv1 hv3

/-- `edgeSetGraph (pathGraph 4)` has 7 vertices. -/
theorem edgeSetGraph_pathGraph_four_card_verts :
    Fintype.card (NonemptySubset (pathGraph 4).edgeSet) = 7 := by
  have hcardE : (pathGraph 4).edgeFinset.card = 3 := by decide
  rw [edgeSetGraph_card_verts_edgeFinset, hcardE]; norm_num

/-- In `edgeSetGraph (pathGraph 4)`, the singleton subsets `{s(0, 1)}` and `{s(2, 3)}` are not
adjacent. -/
theorem edgeSetGraph_pathGraph_four_not_adj_singletons :
    ¬ (edgeSetGraph (pathGraph 4)).Adj
      ⟨{⟨s(0, 1), by decide⟩}, Finset.singleton_nonempty _⟩
      ⟨{⟨s(2, 3), by decide⟩}, Finset.singleton_nonempty _⟩ := by
  change ¬ (edgeSetGraph (pathGraph 4)).Adj
    ⟨{p4e1}, Finset.singleton_nonempty _⟩ ⟨{p4e3}, Finset.singleton_nonempty _⟩
  rw [edgeSetGraph_adj]
  rintro ⟨_, e, he, f, hf, hadj⟩
  rw [Finset.mem_singleton] at he hf
  subst he hf
  exact p4_lg_not_adj13 hadj

/-- `edgeSetGraph (pathGraph 4)` is not a complete graph. -/
theorem edgeSetGraph_pathGraph_four_not_complete : edgeSetGraph (pathGraph 4) ≠ ⊤ := by
  intro htop
  apply edgeSetGraph_pathGraph_four_not_adj_singletons
  rw [htop, SimpleGraph.top_adj]
  intro h
  have hp : p4e1 = p4e3 := Finset.singleton_injective (congrArg Subtype.val h)
  exact absurd hp (by decide)

private lemma p4_deg_of_nbr (S : NonemptySubset (pathGraph 4).edgeSet)
    (N : Finset (pathGraph 4).edgeSet) (hN : lineNeighborFinset (pathGraph 4) S.1 = N) :
    (edgeSetGraph (pathGraph 4)).degree S =
      8 - 2 ^ (3 - N.card) - (if Disjoint S.1 N then 0 else 1) := by
  rw [edgeSetGraph_degree_eq, hN]
  have hcardE : Fintype.card (pathGraph 4).edgeSet = 3 := by
    rw [← (pathGraph 4).edgeFinset_card]; decide
  rw [hcardE]; norm_num

/-- Exact vertex degrees in `edgeSetGraph (pathGraph 4)`: `{e₂}`, `{e₁,e₂}`, `{e₂,e₃}`,
`{e₁,e₂,e₃}` have degree `6`, while `{e₁}`, `{e₃}`, `{e₁,e₃}` have degree `4`. -/
theorem edgeSetGraph_pathGraph_four_degrees :
    let e₁ : (pathGraph 4).edgeSet := ⟨s(0, 1), by decide⟩
    let e₂ : (pathGraph 4).edgeSet := ⟨s(1, 2), by decide⟩
    let e₃ : (pathGraph 4).edgeSet := ⟨s(2, 3), by decide⟩
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₂}, Finset.singleton_nonempty _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₁, e₂}, Finset.insert_nonempty _ _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₂, e₃}, Finset.insert_nonempty _ _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₁, e₂, e₃}, Finset.insert_nonempty _ _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₁}, Finset.singleton_nonempty _⟩ = 4 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₃}, Finset.singleton_nonempty _⟩ = 4 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{e₁, e₃}, Finset.insert_nonempty _ _⟩ = 4 := by
  intro e₁ e₂ e₃
  change (edgeSetGraph (pathGraph 4)).degree ⟨{p4e2}, Finset.singleton_nonempty _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{p4e1, p4e2}, Finset.insert_nonempty _ _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{p4e2, p4e3}, Finset.insert_nonempty _ _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{p4e1, p4e2, p4e3}, Finset.insert_nonempty _ _⟩ = 6 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{p4e1}, Finset.singleton_nonempty _⟩ = 4 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{p4e3}, Finset.singleton_nonempty _⟩ = 4 ∧
    (edgeSetGraph (pathGraph 4)).degree ⟨{p4e1, p4e3}, Finset.insert_nonempty _ _⟩ = 4
  have h12 : p4e1 ≠ p4e2 := by decide
  have h13 : p4e1 ≠ p4e3 := by decide
  have h23 : p4e2 ≠ p4e3 := by decide
  have hn31 : ¬ (pathGraph 4).lineGraph.Adj p4e3 p4e1 := fun h ↦ p4_lg_not_adj13 h.symm
  have hn2 : lineNeighborFinset (pathGraph 4) {p4e2} = {p4e1, p4e3} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj12.symm, p4_lg_adj23, h12.symm, h13, h13.symm, h23]
  have hn12 : lineNeighborFinset (pathGraph 4) {p4e1, p4e2} = {p4e1, p4e2, p4e3} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj12, p4_lg_adj12.symm, p4_lg_adj23]
  have hn23 : lineNeighborFinset (pathGraph 4) {p4e2, p4e3} = {p4e1, p4e2, p4e3} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj12.symm, p4_lg_adj23, p4_lg_adj23.symm]
  have hn123 : lineNeighborFinset (pathGraph 4) {p4e1, p4e2, p4e3} = {p4e1, p4e2, p4e3} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj12, p4_lg_adj12.symm, p4_lg_adj23]
  have hn1 : lineNeighborFinset (pathGraph 4) {p4e1} = {p4e2} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj12, p4_lg_not_adj13, h12, h23.symm]
  have hn3 : lineNeighborFinset (pathGraph 4) {p4e3} = {p4e2} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj23.symm, hn31, h12, h23.symm]
  have hn13 : lineNeighborFinset (pathGraph 4) {p4e1, p4e3} = {p4e2} := by
    ext f; rw [mem_lineNeighborFinset]
    rcases p4_edge_cases f with rfl | rfl | rfl <;>
      simp [p4_lg_adj12, p4_lg_not_adj13, hn31, h12, h23.symm]
  have hd2 : Disjoint ({p4e2} : Finset (pathGraph 4).edgeSet) {p4e1, p4e3} := by decide
  have hd12 : ¬ Disjoint ({p4e1, p4e2} : Finset (pathGraph 4).edgeSet) {p4e1, p4e2, p4e3} := by
    decide
  have hd23 : ¬ Disjoint ({p4e2, p4e3} : Finset (pathGraph 4).edgeSet) {p4e1, p4e2, p4e3} := by
    decide
  have hd123 :
      ¬ Disjoint ({p4e1, p4e2, p4e3} : Finset (pathGraph 4).edgeSet) {p4e1, p4e2, p4e3} := by
    decide
  have hd1 : Disjoint ({p4e1} : Finset (pathGraph 4).edgeSet) {p4e2} := by decide
  have hd3 : Disjoint ({p4e3} : Finset (pathGraph 4).edgeSet) {p4e2} := by decide
  have hd13 : Disjoint ({p4e1, p4e3} : Finset (pathGraph 4).edgeSet) {p4e2} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | rw [p4_deg_of_nbr _ _ hn2]; simp only [hd2, ↓reduceIte]; decide
    | rw [p4_deg_of_nbr _ _ hn12]; simp only [hd12, ↓reduceIte]; decide
    | rw [p4_deg_of_nbr _ _ hn23]; simp only [hd23, ↓reduceIte]; decide
    | rw [p4_deg_of_nbr _ _ hn123]; simp only [hd123, ↓reduceIte]; decide
    | rw [p4_deg_of_nbr _ _ hn1]; simp only [hd1, ↓reduceIte]; decide
    | rw [p4_deg_of_nbr _ _ hn3]; simp only [hd3, ↓reduceIte]; decide
    | rw [p4_deg_of_nbr _ _ hn13]; simp only [hd13, ↓reduceIte]; decide

/-- For any vertex `r : V`, the edge-set graph of `starGraph r` is complete. -/
theorem edgeSetGraph_starGraph_eq_top {V : Type*} (r : V) :
    edgeSetGraph (starGraph r) = ⊤ := by
  rw [edgeSetGraph_eq_top_iff_lineGraph_eq_top]
  ext e₁ e₂
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  refine ⟨hne, r, ?_, ?_⟩
  · rcases e₁ with ⟨e₁_val, he₁⟩
    induction e₁_val using Sym2.ind with | _ a b =>
    have h1 : (starGraph r).Adj a b := he₁
    rw [SimpleGraph.starGraph_adj] at h1
    rcases h1.2 with rfl | rfl <;> simp
  · rcases e₂ with ⟨e₂_val, he₂⟩
    induction e₂_val using Sym2.ind with | _ a b =>
    have h2 : (starGraph r).Adj a b := he₂
    rw [SimpleGraph.starGraph_adj] at h2
    rcases h2.2 with rfl | rfl <;> simp

/-- The edge-set graph of $C_3$ is isomorphic to $K_7$. -/
noncomputable def edgeSetGraph_cycleGraph_three_iso :
    edgeSetGraph (cycleGraph 3) ≃g (⊤ : SimpleGraph (Fin 7)) := by
  have hlg : (cycleGraph 3).lineGraph = ⊤ := by
    ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨hne, ?_⟩
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have ha₁b₁ : a₁ ≠ b₁ := ((cycleGraph 3).mem_edgeSet.mp he₁).ne
    have ha₂b₂ : a₂ ≠ b₂ := ((cycleGraph 3).mem_edgeSet.mp he₂).ne
    have hnd : ¬ Disjoint ({a₁, b₁} : Finset (Fin 3)) {a₂, b₂} := by
      intro hd
      have hu := Finset.card_union_of_disjoint hd
      rw [Finset.card_pair ha₁b₁, Finset.card_pair ha₂b₂] at hu
      have hle : ({a₁, b₁} ∪ {a₂, b₂} : Finset (Fin 3)).card ≤ 3 := Finset.card_le_univ _
      omega
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    exact ⟨v, by rcases hv1 with rfl | rfl <;> simp, by rcases hv2 with rfl | rfl <;> simp⟩
  have hcardE : (cycleGraph 3).edgeFinset.card = 3 := by decide
  have hcard : Fintype.card (NonemptySubset (cycleGraph 3).edgeSet) = 7 := by
    rw [edgeSetGraph_card_verts_edgeFinset, hcardE]; norm_num
  exact isoTopOfEqTop (cycleGraph 3)
    ((edgeSetGraph_eq_top_iff_lineGraph_eq_top (cycleGraph 3)).mpr hlg) hcard

/-- The edge-set graph of $K_{1,3}$ is isomorphic to $K_7$. -/
noncomputable def edgeSetGraph_starGraph_three_iso :
    edgeSetGraph (starGraph (0 : Fin 4)) ≃g (⊤ : SimpleGraph (Fin 7)) := by
  have hcardE : (starGraph (0 : Fin 4)).edgeFinset.card = 3 := by decide
  have hcard : Fintype.card (NonemptySubset (starGraph (0 : Fin 4)).edgeSet) = 7 := by
    rw [edgeSetGraph_card_verts_edgeFinset, hcardE]; norm_num
  exact isoTopOfEqTop (starGraph (0 : Fin 4)) (edgeSetGraph_starGraph_eq_top 0) hcard

/-! ### Extremal Degrees of Edge-Set Graphs -/

private lemma two_pow_ge_two_mul (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ']; omega

private lemma two_mul_succ_le_three_mul_two_pow (k : ℕ) :
    2 * (k + 1) ≤ 3 * 2 ^ k - 1 := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']; omega

/-- For any connected finite graph `G` with at least one edge, the maximum degree of
`edgeSetGraph G` equals $2(2^{\varepsilon - 1} - 1)$. -/
theorem edgeSetGraph_maxDegree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hne : Nonempty G.edgeSet) :
    (edgeSetGraph G).maxDegree = 2 * (2 ^ (Fintype.card G.edgeSet - 1) - 1) := by
  have hpos : 1 ≤ Fintype.card G.edgeSet := Fintype.card_pos
  have hpow : 2 ^ Fintype.card G.edgeSet = 2 * 2 ^ (Fintype.card G.edgeSet - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have hpow1 : 1 ≤ 2 ^ (Fintype.card G.edgeSet - 1) := Nat.one_le_two_pow
  by_cases hle : Fintype.card G.edgeSet ≤ 1
  · have he1 : Fintype.card G.edgeSet = 1 := le_antisymm hle hpos
    have hverts : Fintype.card (NonemptySubset G.edgeSet) = 1 := by
      rw [edgeSetGraph_card_verts, he1]; norm_num
    have : Subsingleton (NonemptySubset G.edgeSet) :=
      Fintype.card_le_one_iff_subsingleton.mp hverts.le
    rw [SimpleGraph.maxDegree_of_subsingleton, he1]; norm_num
  · have h2 : 2 ≤ Nat.card G.edgeSet := by rw [Nat.card_eq_fintype_card]; omega
    let U : NonemptySubset G.edgeSet := ⟨Finset.univ, Finset.univ_nonempty⟩
    have huniv : (edgeSetGraph G).IsUniversal U := by
      intro S hSU
      rw [edgeSetGraph_adj]
      refine ⟨hSU, ?_⟩
      obtain ⟨e, heS⟩ := S.2
      obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn h2 e
      exact ⟨f, Finset.mem_univ f, e, heS, hadj.symm⟩
    have hdegU : (edgeSetGraph G).degree U = 2 * (2 ^ (Fintype.card G.edgeSet - 1) - 1) := by
      rw [((edgeSetGraph G).degree_eq_card_sub_one U).mpr huniv, edgeSetGraph_card_verts]; omega
    refine le_antisymm ?_ (hdegU ▸ (edgeSetGraph G).degree_le_maxDegree U)
    refine (edgeSetGraph G).maxDegree_le_of_forall_degree_le _ fun S ↦ ?_
    have hlt := (edgeSetGraph G).degree_lt_card_verts S
    rw [edgeSetGraph_card_verts] at hlt; omega

/-- For any connected finite graph `G` with at least one edge, the minimum degree of
`edgeSetGraph G` satisfies $\delta(\mathscr{G}_G) \ge 2(\varepsilon - 1)$. -/
theorem edgeSetGraph_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hne : Nonempty G.edgeSet) :
    2 * (Fintype.card G.edgeSet - 1) ≤ (edgeSetGraph G).minDegree := by
  have hpos : 1 ≤ Fintype.card G.edgeSet := Fintype.card_pos
  by_cases hle : Fintype.card G.edgeSet ≤ 1
  · have he1 : Fintype.card G.edgeSet = 1 := le_antisymm hle hpos
    rw [he1]; simp
  · have h2 : 2 ≤ Nat.card G.edgeSet := by rw [Nat.card_eq_fintype_card]; omega
    have : Nonempty (NonemptySubset G.edgeSet) := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
    refine (edgeSetGraph G).le_minDegree_of_forall_le_degree _ fun S ↦ ?_
    rw [edgeSetGraph_degree_eq]
    set N := lineNeighborFinset G S.1
    have hNle : N.card ≤ Fintype.card G.edgeSet := Finset.card_le_univ N
    by_cases hdisj : Disjoint S.1 N
    · simp only [hdisj, ↓reduceIte, Nat.sub_zero]
      obtain ⟨e, heS⟩ := S.2
      obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn h2 e
      have hfN : f ∈ N := (mem_lineNeighborFinset G S.1 f).mpr ⟨e, heS, hadj⟩
      have hN1 : 1 ≤ N.card := Finset.card_pos.mpr ⟨f, hfN⟩
      have hpow_le : 2 ^ (Fintype.card G.edgeSet - N.card) ≤
          2 ^ (Fintype.card G.edgeSet - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_full : 2 ^ Fintype.card G.edgeSet = 2 * 2 ^ (Fintype.card G.edgeSet - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      have hbound := two_pow_ge_two_mul (Fintype.card G.edgeSet - 1) (by omega)
      omega
    · simp only [hdisj, ↓reduceIte]
      obtain ⟨e, heS, heN⟩ := Finset.not_disjoint_iff.mp hdisj
      obtain ⟨e', he'S, hadj⟩ := (mem_lineNeighborFinset G S.1 e).mp heN
      have he'N : e' ∈ N := (mem_lineNeighborFinset G S.1 e').mpr ⟨e, heS, hadj.symm⟩
      have hsub : ({e, e'} : Finset G.edgeSet) ⊆ N := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact heN
        · rw [Finset.mem_singleton] at hx; subst hx; exact he'N
      have hN2 : 2 ≤ N.card := by
        calc 2 = ({e, e'} : Finset G.edgeSet).card := (Finset.card_pair hadj.ne.symm).symm
        _ ≤ N.card := Finset.card_le_card hsub
      have hpow_le : 2 ^ (Fintype.card G.edgeSet - N.card) ≤
          2 ^ (Fintype.card G.edgeSet - 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_full : 2 ^ Fintype.card G.edgeSet = 4 * 2 ^ (Fintype.card G.edgeSet - 2) := by
        conv_lhs =>
          rw [show Fintype.card G.edgeSet = 2 + (Fintype.card G.edgeSet - 2) by omega, pow_add]
        norm_num
      have hbound := two_mul_succ_le_three_mul_two_pow (Fintype.card G.edgeSet - 2)
      have hpow2 : 1 ≤ 2 ^ (Fintype.card G.edgeSet - 2) := Nat.one_le_two_pow
      omega

/-! ### Characterization of Complete Edge-Set Graphs -/

private lemma exists_common_vertex_of_lineGraph_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 4 ≤ G.edgeFinset.card) (hlg : G.lineGraph = ⊤) :
    ∃ r : V, ∀ e ∈ G.edgeSet, r ∈ e := by
  classical
  have hge2 : 1 < G.edgeFinset.card := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hge2
  have h12 : G.lineGraph.Adj ⟨e₁, G.mem_edgeFinset.mp he₁⟩ ⟨e₂, G.mem_edgeFinset.mp he₂⟩ := by
    rw [hlg, SimpleGraph.top_adj]; exact fun h ↦ hne12 (congrArg Subtype.val h)
  obtain ⟨_, r, hr1, hr2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h12
  by_cases hall : ∀ e ∈ G.edgeSet, r ∈ e
  · exact ⟨r, hall⟩
  · push Not at hall
    obtain ⟨e₃, he₃_set, hr3⟩ := hall
    have he₃ : e₃ ∈ G.edgeFinset := G.mem_edgeFinset.mpr he₃_set
    have hne13 : e₁ ≠ e₃ := fun h ↦ hr3 (h ▸ hr1)
    have hne23 : e₂ ≠ e₃ := fun h ↦ hr3 (h ▸ hr2)
    have h13 : G.lineGraph.Adj ⟨e₁, G.mem_edgeFinset.mp he₁⟩ ⟨e₃, he₃_set⟩ := by
      rw [hlg, SimpleGraph.top_adj]; exact fun h ↦ hne13 (congrArg Subtype.val h)
    have h23 : G.lineGraph.Adj ⟨e₂, G.mem_edgeFinset.mp he₂⟩ ⟨e₃, he₃_set⟩ := by
      rw [hlg, SimpleGraph.top_adj]; exact fun h ↦ hne23 (congrArg Subtype.val h)
    obtain ⟨_, a, ha1, ha3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h13
    obtain ⟨_, b, hb2, hb3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h23
    have har : a ≠ r := fun h ↦ hr3 (h ▸ ha3)
    have hbr : b ≠ r := fun h ↦ hr3 (h ▸ hb3)
    have he₁_eq : e₁ = s(r, a) := by
      induction e₁ using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hr1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp ha1 with rfl | rfl <;>
        first | rfl | exact Sym2.eq_swap | exact absurd rfl har
    have he₂_eq : e₂ = s(r, b) := by
      induction e₂ using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hr2 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hb2 with rfl | rfl <;>
        first | rfl | exact Sym2.eq_swap | exact absurd rfl hbr
    have hab : a ≠ b := fun h ↦ hne12 (by rw [he₁_eq, he₂_eq, h])
    have he₃_eq : e₃ = s(a, b) := by
      induction e₃ using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp ha3 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hb3 with rfl | rfl <;>
        first | rfl | exact Sym2.eq_swap | exact absurd rfl hab
    have hsub3 : ({e₁, e₂, e₃} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he₁
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact he₂
        · rw [Finset.mem_singleton] at hx; subst hx; exact he₃
    have hcard3 : ({e₁, e₂, e₃} : Finset (Sym2 V)).card ≤ 3 := by
      have hc1 := Finset.card_insert_le e₁ {e₂, e₃}
      have hc2 := Finset.card_insert_le e₂ {e₃}
      have hc3 : ({e₃} : Finset (Sym2 V)).card = 1 := Finset.card_singleton e₃
      omega
    have hssub : ({e₁, e₂, e₃} : Finset (Sym2 V)) ⊂ G.edgeFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub3, fun h ↦ by have := congrArg Finset.card h; omega⟩
    obtain ⟨e₄, he₄, he₄_not⟩ := Finset.exists_of_ssubset hssub
    have hne41 : e₄ ≠ e₁ := fun h ↦ he₄_not (by simp [h])
    have hne42 : e₄ ≠ e₂ := fun h ↦ he₄_not (by simp [h])
    have hne43 : e₄ ≠ e₃ := fun h ↦ he₄_not (by simp [h])
    have he₄_set : e₄ ∈ G.edgeSet := G.mem_edgeFinset.mp he₄
    have h41 : G.lineGraph.Adj ⟨e₄, he₄_set⟩ ⟨e₁, G.mem_edgeFinset.mp he₁⟩ := by
      rw [hlg, SimpleGraph.top_adj]; exact fun h ↦ hne41 (congrArg Subtype.val h)
    have h42 : G.lineGraph.Adj ⟨e₄, he₄_set⟩ ⟨e₂, G.mem_edgeFinset.mp he₂⟩ := by
      rw [hlg, SimpleGraph.top_adj]; exact fun h ↦ hne42 (congrArg Subtype.val h)
    have h43 : G.lineGraph.Adj ⟨e₄, he₄_set⟩ ⟨e₃, he₃_set⟩ := by
      rw [hlg, SimpleGraph.top_adj]; exact fun h ↦ hne43 (congrArg Subtype.val h)
    obtain ⟨_, u, hu4, hu1⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h41
    obtain ⟨_, v, hv4, hv2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h42
    obtain ⟨_, w, hw4, hw3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h43
    dsimp only at hu4 hv4 hw4 hu1 hv2 hw3
    rw [he₁_eq, Sym2.mem_iff] at hu1
    rw [he₂_eq, Sym2.mem_iff] at hv2
    rw [he₃_eq, Sym2.mem_iff] at hw3
    exfalso
    induction e₄ using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at hu4 hv4 hw4
    by_cases hrx : r = x
    · subst hrx
      rcases hw4 with h | rfl
      · rcases hw3 with hwa | hwb
        · exact har (hwa.symm.trans h)
        · exact hbr (hwb.symm.trans h)
      · rcases hw3 with rfl | rfl
        · exact hne41 he₁_eq.symm
        · exact hne42 he₂_eq.symm
    · by_cases hry : r = y
      · subst hry
        rcases hw4 with rfl | h
        · rcases hw3 with rfl | rfl
          · exact hne41 (by rw [he₁_eq, Sym2.eq_swap])
          · exact hne42 (by rw [he₂_eq, Sym2.eq_swap])
        · rcases hw3 with hwa | hwb
          · exact har (hwa.symm.trans h)
          · exact hbr (hwb.symm.trans h)
      · have hua : u = a := hu1.resolve_left fun h ↦ by
          rcases hu4 with rfl | rfl <;> exact absurd h.symm (by assumption)
        have hvb : v = b := hv2.resolve_left fun h ↦ by
          rcases hv4 with rfl | rfl <;> exact absurd h.symm (by assumption)
        subst hua hvb
        rcases hu4 with rfl | rfl <;> rcases hv4 with h | h
        · exact hab h.symm
        · exact hne43 (by rw [he₃_eq, h])
        · exact hne43 (by rw [he₃_eq, h, Sym2.eq_swap])
        · exact hab h.symm

private lemma card_edgeFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).edgeFinset.card = Fintype.card V - 1 := by
  have hsum : ∑ v : V, (starGraph r).degree v = 2 * (Fintype.card V - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (starGraph r).degree v) (Finset.mem_univ r),
      SimpleGraph.degree_starGraph_center]
    have hrest : ∑ v ∈ Finset.univ.erase r, (starGraph r).degree v =
        ∑ _ ∈ Finset.univ.erase r, 1 :=
      Finset.sum_congr rfl fun v hv ↦
        SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1
    rw [hrest, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    omega
  have hds := (starGraph r).sum_degrees_eq_twice_card_edges
  omega

/-- For a connected finite graph `G` with at least 4 edges, `edgeSetGraph G` is complete if and
only if `G` is isomorphic to the star graph on `G.edgeFinset.card + 1` vertices. -/
theorem edgeSetGraph_eq_top_iff_iso_starGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 4 ≤ G.edgeFinset.card) :
    edgeSetGraph G = ⊤ ↔ Nonempty (G ≃g starGraph (0 : Fin (G.edgeFinset.card + 1))) := by
  classical
  constructor
  · intro htop
    rw [edgeSetGraph_eq_top_iff_lineGraph_eq_top] at htop
    obtain ⟨r, hr⟩ := exists_common_vertex_of_lineGraph_eq_top hcard htop
    have hG_eq : G = starGraph r := by
      ext u v
      constructor
      · intro huv
        have hmem := hr s(u, v) (G.mem_edgeSet.mpr huv)
        rw [SimpleGraph.starGraph_adj]
        refine ⟨huv.ne, ?_⟩
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro huv
        rw [SimpleGraph.starGraph_adj] at huv
        have : Nontrivial V := ⟨⟨u, v, huv.1⟩⟩
        rcases huv.2 with rfl | rfl
        · obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial v
          rcases Sym2.mem_iff.mp (hr s(v, w) (G.mem_edgeSet.mpr hw)) with rfl | rfl
          · exact absurd rfl huv.1
          · exact hw.symm
        · obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial u
          rcases Sym2.mem_iff.mp (hr s(u, w) (G.mem_edgeSet.mpr hw)) with rfl | rfl
          · exact absurd rfl huv.1.symm
          · exact hw
    have hVcard : Fintype.card V = G.edgeFinset.card + 1 := by
      have h1 := card_edgeFinset_starGraph r
      have h2 : (starGraph r).edgeFinset.card = G.edgeFinset.card := by
        rw [(starGraph r).edgeFinset_card, G.edgeFinset_card]
        exact Fintype.card_congr
          { toFun := fun x ↦ ⟨x.1, by rw [hG_eq]; exact x.2⟩
            invFun := fun x ↦ ⟨x.1, by rw [← hG_eq]; exact x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    let e₀ : V ≃ Fin (G.edgeFinset.card + 1) := Fintype.equivFinOfCardEq hVcard
    let φ : V ≃ Fin (G.edgeFinset.card + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
    have hφr : φ r = 0 := Equiv.swap_apply_left (e₀ r) 0
    refine ⟨{ toEquiv := φ, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    have hadj_iff : G.Adj a b ↔ (starGraph r).Adj a b := by rw [hG_eq]
    rw [hadj_iff, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
    simp only [ne_eq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨hab, ha | hb⟩
      · exact ⟨hab, Or.inl (φ.injective (ha.trans hφr.symm))⟩
      · exact ⟨hab, Or.inr (φ.injective (hb.trans hφr.symm))⟩
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨hab, Or.inl hφr⟩
      · exact ⟨hab, Or.inr hφr⟩
  · rintro ⟨φ⟩
    have hstar : (starGraph (0 : Fin (G.edgeFinset.card + 1))).lineGraph = ⊤ :=
      (edgeSetGraph_eq_top_iff_lineGraph_eq_top _).mp (edgeSetGraph_starGraph_eq_top 0)
    rw [edgeSetGraph_eq_top_iff_lineGraph_eq_top]
    ext e₁ e₂
    simp only [SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have h12 : φ.lineGraph e₁ ≠ φ.lineGraph e₂ := fun h ↦ hne (φ.lineGraph.injective h)
    have htop_adj : ∀ x y : (starGraph (0 : Fin (G.edgeFinset.card + 1))).edgeSet,
        x ≠ y → (starGraph (0 : Fin (G.edgeFinset.card + 1))).lineGraph.Adj x y := by
      intro x y hxy; rw [hstar, SimpleGraph.top_adj]; exact hxy
    exact φ.lineGraph.map_rel_iff.mp (htop_adj _ _ h12)

/-- `edgeSetGraph (starGraph (0 : Fin 2))` is complete ($K_{1,1}$). -/
theorem edgeSetGraph_starGraph_fin_two : edgeSetGraph (starGraph (0 : Fin 2)) = ⊤ :=
  edgeSetGraph_starGraph_eq_top 0

/-- `edgeSetGraph (starGraph (0 : Fin 3))` is complete ($K_{1,2}$). -/
theorem edgeSetGraph_starGraph_fin_three : edgeSetGraph (starGraph (0 : Fin 3)) = ⊤ :=
  edgeSetGraph_starGraph_eq_top 0

/-- `edgeSetGraph (starGraph (0 : Fin 4))` is complete ($K_{1,3}$). -/
theorem edgeSetGraph_starGraph_fin_four : edgeSetGraph (starGraph (0 : Fin 4)) = ⊤ :=
  edgeSetGraph_starGraph_eq_top 0

/-- For `n ≥ 4`, `edgeSetGraph (cycleGraph n)` is not complete. -/
theorem edgeSetGraph_cycleGraph_ne_top_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    edgeSetGraph (cycleGraph n) ≠ ⊤ := by
  intro htop
  rw [edgeSetGraph_eq_top_iff_lineGraph_eq_top] at htop
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let v0 : Fin (m + 2) := ⟨0, by omega⟩
  let v1 : Fin (m + 2) := ⟨1, by omega⟩
  let v2 : Fin (m + 2) := ⟨2, by omega⟩
  let v3 : Fin (m + 2) := ⟨3, by omega⟩
  have h01 : (cycleGraph (m + 2)).Adj v0 v1 := by
    rw [SimpleGraph.cycleGraph_adj]; right; ext
    rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
    simp
  have h23 : (cycleGraph (m + 2)).Adj v2 v3 := by
    rw [SimpleGraph.cycleGraph_adj]; right; ext
    rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
    simp
  let e₁ : (cycleGraph (m + 2)).edgeSet := ⟨s(v0, v1), h01⟩
  let e₂ : (cycleGraph (m + 2)).edgeSet := ⟨s(v2, v3), h23⟩
  have hne : e₁ ≠ e₂ := by
    intro h
    have hv : s(v0, v1) = s(v2, v3) := congrArg Subtype.val h
    have hmem : v0 ∈ s(v2, v3) := by rw [← hv]; simp
    rcases Sym2.mem_iff.mp hmem with h0 | h0 <;>
      have hval := congrArg Fin.val h0 <;> simp [v0, v2, v3] at hval
  have hadj : (cycleGraph (m + 2)).lineGraph.Adj e₁ e₂ := by
    rw [htop, SimpleGraph.top_adj]; exact hne
  obtain ⟨_, w, hw1, hw2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hw2 with h | h <;>
    have hval := congrArg Fin.val h <;> simp [v0, v1, v2, v3] at hval

/-- For `n ≥ 3`, `edgeSetGraph (cycleGraph n)` is complete if and only if `n = 3`. -/
theorem edgeSetGraph_cycleGraph_eq_top_iff {n : ℕ} (hn : 3 ≤ n) :
    edgeSetGraph (cycleGraph n) = ⊤ ↔ n = 3 := by
  constructor
  · intro htop
    by_contra hne
    exact edgeSetGraph_cycleGraph_ne_top_of_four_le (by omega) htop
  · rintro rfl
    ext S T
    exact edgeSetGraph_cycleGraph_three_iso.map_rel_iff.symm.trans (by simp)

/-! ### Connected Edge Dominating Sets and Maximum-Degree Vertices -/

/-- Any vertex of `edgeSetGraph G` whose edge-subset contains a connected edge dominating set of
`G` is a universal vertex in `edgeSetGraph G`. -/
theorem edgeSetGraph_isUniversal_of_isConnectedEdgeDominatingSet {V : Type*}
    {G : SimpleGraph V} {X : Set (Sym2 V)} (hX : IsConnectedEdgeDominatingSet G X)
    {S : NonemptySubset G.edgeSet} (hsub : ∀ e : G.edgeSet, (e : Sym2 V) ∈ X → e ∈ S.1) :
    (edgeSetGraph G).IsUniversal S := by
  have hX' := (isConnectedEdgeDominatingSet_iff G X).mp hX
  intro T hST
  rw [edgeSetGraph_adj]
  refine ⟨hST, ?_⟩
  by_cases hnot : ∃ f ∈ T.1, (f : Sym2 V) ∉ X
  · obtain ⟨f, hfT, hfX⟩ := hnot
    obtain ⟨e', he'X, v, hvf, hve'⟩ := hX'.1.2 f.1 f.2
    let e : G.edgeSet := ⟨e', hX'.1.1 he'X⟩
    have heS : e ∈ S.1 := hsub e he'X
    have hne : e ≠ f := fun h ↦ hfX (h ▸ he'X)
    exact ⟨e, heS, f, hfT, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hve', hvf⟩⟩
  · push Not at hnot
    by_cases hallT : ∀ e : G.edgeSet, (e : Sym2 V) ∈ X → e ∈ T.1
    · have hTS : T.1 ⊆ S.1 := fun f hfT ↦ hsub f (hnot f hfT)
      have hssub : T.1 ⊂ S.1 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun h ↦ hST (Subtype.ext h.symm)⟩
      obtain ⟨e₁, he₁S, he₁T⟩ := Finset.exists_of_ssubset hssub
      have he₁X : (e₁ : Sym2 V) ∉ X := fun h ↦ he₁T (hallT e₁ h)
      obtain ⟨f', hf'X, v, hve₁, hvf'⟩ := hX'.1.2 e₁.1 e₁.2
      let f : G.edgeSet := ⟨f', hX'.1.1 hf'X⟩
      have hfT : f ∈ T.1 := hallT f hf'X
      have hne : e₁ ≠ f := fun h ↦ he₁T (h ▸ hfT)
      exact ⟨e₁, he₁S, f, hfT, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, v, hve₁, hvf'⟩⟩
    · push Not at hallT
      obtain ⟨e₁, he₁X, he₁T⟩ := hallT
      obtain ⟨f₀, hf₀T⟩ := T.2
      have hf₀X : (f₀ : Sym2 V) ∈ X := hnot f₀ hf₀T
      have hlg : (G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ X}).Connected :=
        (isConnectedEdgeDominatingSet_iff_lineGraph_connected.mp hX).2
      obtain ⟨w⟩ := hlg ⟨f₀, hf₀X⟩ ⟨e₁, he₁X⟩
      obtain ⟨d, _, hd1, hd2⟩ :=
        w.exists_boundary_dart {x : {e : G.edgeSet | (e : Sym2 V) ∈ X} | x.1 ∈ T.1} hf₀T he₁T
      exact ⟨d.snd.1, hsub d.snd.1 d.snd.2, d.fst.1, hd1,
        (SimpleGraph.induce_adj.mp d.adj).symm⟩

/-- Any vertex of `edgeSetGraph G` containing a connected edge dominating set attains the maximum
degree $\Delta(\mathscr{G}_G)$. -/
theorem edgeSetGraph_degree_eq_maxDegree_of_superset_ced {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {X : Set (Sym2 V)}
    (hX : IsConnectedEdgeDominatingSet G X) {S : NonemptySubset G.edgeSet}
    (hsub : ∀ e : G.edgeSet, (e : Sym2 V) ∈ X → e ∈ S.1) :
    (edgeSetGraph G).degree S = (edgeSetGraph G).maxDegree := by
  have huniv := edgeSetGraph_isUniversal_of_isConnectedEdgeDominatingSet hX hsub
  have hdegS : (edgeSetGraph G).degree S = Fintype.card (NonemptySubset G.edgeSet) - 1 :=
    (edgeSetGraph G).degree_eq_card_sub_one S |>.mpr huniv
  refine le_antisymm ((edgeSetGraph G).degree_le_maxDegree S) ?_
  refine (edgeSetGraph G).maxDegree_le_of_forall_degree_le _ fun T ↦ ?_
  have hlt := (edgeSetGraph G).degree_lt_card_verts T
  omega

/-- For any connected graph `G` with at least one edge, the full edge-set vertex `Finset.univ`
attains the maximum degree of `edgeSetGraph G`. -/
theorem edgeSetGraph_degree_univ_eq_maxDegree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected) (hne : Nonempty G.edgeSet) :
    (edgeSetGraph G).degree ⟨Finset.univ, Finset.univ_nonempty⟩ = (edgeSetGraph G).maxDegree := by
  have hneSet : G.edgeSet.Nonempty := let ⟨e⟩ := hne; ⟨e.1, e.2⟩
  exact edgeSetGraph_degree_eq_maxDegree_of_superset_ced
    (isConnectedEdgeDominatingSet_edgeSet hconn hneSet) fun e _ ↦ Finset.mem_univ e

/-- Counterexample showing that deleting an arbitrary edge need not preserve connected edge
domination: in `pathGraph 4`, removing `s(1, 2)` leaves a subset that is not a connected edge
dominating set, and its vertex in `edgeSetGraph (pathGraph 4)` has degree `4 < 6 = maxDegree`. -/
theorem remark_edgeSet_erase_counterexample_pathGraph_four :
    let G := pathGraph 4
    let e : G.edgeSet := ⟨s(1, 2), by decide⟩
    let S : NonemptySubset G.edgeSet := ⟨Finset.univ.erase e, by
      have hcard : (Finset.univ.erase e).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, ← G.edgeFinset_card]
        decide
      exact Finset.card_pos.mp (by omega)⟩
    ¬ IsConnectedEdgeDominatingSet G (G.edgeSet \ {e.1}) ∧
      (edgeSetGraph G).degree S = 4 ∧ (edgeSetGraph G).maxDegree = 6 ∧
      (edgeSetGraph G).degree S < (edgeSetGraph G).maxDegree := by
  intro G e S
  have hnot_ced : ¬ IsConnectedEdgeDominatingSet G (G.edgeSet \ {e.1}) := by
    intro hced
    have hconn := ((isConnectedEdgeDominatingSet_iff G _).mp hced).2
    let v0 : {v : Fin 4 // ∃ f ∈ G.edgeSet \ {e.1}, v ∈ f} :=
      ⟨0, s(0, 1), ⟨by simp [G, pathGraph_adj], by simp [e]⟩, by simp⟩
    let v3 : {v : Fin 4 // ∃ f ∈ G.edgeSet \ {e.1}, v ∈ f} :=
      ⟨3, s(2, 3), ⟨by simp [G, pathGraph_adj], by simp [e]⟩, by simp⟩
    obtain ⟨w⟩ := hconn v0 v3
    have hinv : ∀ {a b : {v : Fin 4 // ∃ f ∈ G.edgeSet \ {e.1}, v ∈ f}},
        (edgeInducedGraph G (G.edgeSet \ {e.1})).Walk a b →
        (a.1 = 0 ∨ a.1 = 1) → (b.1 = 0 ∨ b.1 = 1) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        apply ih
        rw [edgeInducedGraph_adj] at hxy
        have hadj : (pathGraph 4).Adj x.1 y.1 := hxy.2
        have hne : s(x.1, y.1) ≠ s(1, 2) := hxy.1.2
        rw [pathGraph_adj] at hadj
        rcases x with ⟨x, hx'⟩
        rcases y with ⟨y, hy'⟩
        rcases hx with hx0 | hx1
        · right; fin_cases x <;> fin_cases y <;> simp_all
        · left; fin_cases x <;> fin_cases y <;> simp_all
    have hv3 := hinv w (Or.inl rfl)
    simp [v3] at hv3
  have hSeq : S = ⟨{p4e1, p4e3}, Finset.insert_nonempty _ _⟩ := by
    apply Subtype.ext
    ext f
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    rcases p4_edge_cases f with rfl | rfl | rfl
    · simp [e, p4e1]
    · simp [e, p4e1, p4e2, p4e3]
    · simp [e, p4e3]
  have hdeg4 : (edgeSetGraph G).degree S = 4 := by
    rw [hSeq]
    exact edgeSetGraph_pathGraph_four_degrees.2.2.2.2.2.2
  have hmax6 : (edgeSetGraph G).maxDegree = 6 := by
    have h := edgeSetGraph_maxDegree_eq G (connected_pathGraph.mpr (by decide)) ⟨p4e1⟩
    have hcardE : Fintype.card G.edgeSet = 3 := by rw [← G.edgeFinset_card]; decide
    rw [h, hcardE]; norm_num
  exact ⟨hnot_ced, hdeg4, hmax6, by omega⟩

/-- Sharp characterization for edge deletion: for a connected finite graph with at least 2 edges,
removing an edge `e` leaves a connected edge dominating set if and only if `e` does not disconnect
`G.lineGraph`. -/
theorem isConnectedEdgeDominatingSet_edgeSet_sdiff_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ G.edgeFinset.card) (e : G.edgeSet) :
    IsConnectedEdgeDominatingSet G (G.edgeSet \ {e.1}) ↔
      (G.lineGraph.induce {f : G.edgeSet | f ≠ e}).Connected := by
  classical
  have h2 : 2 ≤ Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]; exact hcard
  have hdom : G.IsEdgeDominatingSet (G.edgeSet \ {e.1}) := by
    refine ⟨Set.sdiff_subset, fun g hg ↦ ?_⟩
    by_cases hge : g = e.1
    · subst hge
      obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn h2 e
      obtain ⟨hne, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      exact ⟨f.1, ⟨f.2, fun h ↦ hne (Subtype.ext h.symm)⟩, v, hve, hvf⟩
    · induction g using Sym2.ind with | _ a b =>
      exact ⟨s(a, b), ⟨hg, hge⟩, a, by simp, by simp⟩
  have hset : {f : G.edgeSet | (f : Sym2 V) ∈ G.edgeSet \ {e.1}} =
      {f : G.edgeSet | f ≠ e} := by
    ext f; simp [Subtype.ext_iff]
  rw [isConnectedEdgeDominatingSet_iff_lineGraph_connected, hset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdom, h⟩⟩

/-- Sufficient condition for edge deletion: if `e` is not a bridge of a connected finite graph `G`
with at least 2 edges, then `G.edgeSet \ {e.1}` is a connected edge dominating set and its vertex
attains `maxDegree` in `edgeSetGraph G`. -/
theorem isConnectedEdgeDominatingSet_edgeSet_sdiff_of_not_isBridge {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ G.edgeFinset.card) {e : G.edgeSet} (hnb : ¬ G.IsBridge e.1) :
    IsConnectedEdgeDominatingSet G (G.edgeSet \ {e.1}) ∧
      (edgeSetGraph G).degree ⟨Finset.univ.erase e, by
        have hpos : 0 < (Finset.univ.erase e).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, ← G.edgeFinset_card]
          omega
        exact Finset.card_pos.mp hpos⟩ = (edgeSetGraph G).maxDegree := by
  let G' := G.deleteEdges {e.1}
  have hconn' : G'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hG'edges : G'.edgeSet = G.edgeSet \ {e.1} := G.edgeSet_deleteEdges {e.1}
  have hne' : G'.edgeSet.Nonempty := by
    have hlt : 0 < (G.edgeFinset.erase e.1).card := by
      rw [Finset.card_erase_of_mem (G.mem_edgeFinset.mpr e.2)]; omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hlt
    rw [Finset.mem_erase, G.mem_edgeFinset] at hf
    exact ⟨f, by rw [hG'edges]; exact ⟨hf.2, hf.1⟩⟩
  have hced' := (isConnectedEdgeDominatingSet_iff G' G'.edgeSet).mp
    (isConnectedEdgeDominatingSet_edgeSet hconn' hne')
  have hsub : G' ≤ G := SimpleGraph.deleteEdges_le {e.1}
  have hconn_ind : (edgeInducedGraph G (G.edgeSet \ {e.1})).Connected := by
    have : Nonempty {v : V // ∃ f ∈ G.edgeSet \ {e.1}, v ∈ f} := by
      obtain ⟨u⟩ := hced'.2.nonempty
      exact ⟨⟨u.1, by rw [← hG'edges]; exact u.2⟩⟩
    refine Connected.mk fun u v ↦ ?_
    obtain ⟨w⟩ := hced'.2 ⟨u.1, by rw [hG'edges]; exact u.2⟩ ⟨v.1, by rw [hG'edges]; exact v.2⟩
    have hlift : ∀ {a b : {w : V // ∃ f ∈ G'.edgeSet, w ∈ f}}
        (p : (edgeInducedGraph G' G'.edgeSet).Walk a b)
        (ha : ∃ f ∈ G.edgeSet \ {e.1}, a.1 ∈ f)
        (hb : ∃ f ∈ G.edgeSet \ {e.1}, b.1 ∈ f),
        (edgeInducedGraph G (G.edgeSet \ {e.1})).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        intro hx hz
        rw [edgeInducedGraph_adj] at hxy
        have hy : ∃ f ∈ G.edgeSet \ {e.1}, y.1 ∈ f :=
          ⟨s(x.1, y.1), by rw [← hG'edges]; exact hxy.1, by simp⟩
        have hadj : (edgeInducedGraph G (G.edgeSet \ {e.1})).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          rw [edgeInducedGraph_adj]
          exact ⟨by dsimp only; rw [← hG'edges]; exact hxy.1, hsub hxy.2⟩
        exact hadj.reachable.trans (ih hy hz)
    exact hlift w u.2 v.2
  have hdom : G.IsEdgeDominatingSet (G.edgeSet \ {e.1}) := by
    have h2 : 2 ≤ Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]; exact hcard
    refine ⟨Set.sdiff_subset, fun g hg ↦ ?_⟩
    by_cases hge : g = e.1
    · subst hge
      obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn h2 e
      obtain ⟨hne, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      exact ⟨f.1, ⟨f.2, fun h ↦ hne (Subtype.ext h.symm)⟩, v, hve, hvf⟩
    · induction g using Sym2.ind with | _ a b =>
      exact ⟨s(a, b), ⟨hg, hge⟩, a, by simp, by simp⟩
  have hced : IsConnectedEdgeDominatingSet G (G.edgeSet \ {e.1}) :=
    (isConnectedEdgeDominatingSet_iff G (G.edgeSet \ {e.1})).mpr ⟨hdom, hconn_ind⟩
  refine ⟨hced, edgeSetGraph_degree_eq_maxDegree_of_superset_ced hced fun f hf ↦ ?_⟩
  exact Finset.mem_erase.mpr ⟨fun h ↦ hf.2 (congrArg Subtype.val h), Finset.mem_univ f⟩

/-! ### Minimum Degree, Singleton Degrees, and Regular Graphs -/

/-- Exact degree of any singleton vertex `{e}` in `edgeSetGraph G`:
$\deg_{\mathscr{G}_G}(\{e\}) = 2^\varepsilon - 2^{\varepsilon - d_G(e)}$. -/
theorem edgeSetGraph_degree_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (e : G.edgeSet) :
    (edgeSetGraph G).degree ⟨{e}, Finset.singleton_nonempty e⟩ =
      2 ^ Fintype.card G.edgeSet - 2 ^ (Fintype.card G.edgeSet - edgeDegree G e) := by
  classical
  rw [edgeSetGraph_degree_eq, lineNeighborFinset_singleton,
    SimpleGraph.card_neighborFinset_eq_degree, ← edgeDegree_def]
  have hdisj : Disjoint ({e} : Finset G.edgeSet) (G.lineGraph.neighborFinset e) := by
    rw [Finset.disjoint_singleton_left, SimpleGraph.mem_neighborFinset]
    exact G.lineGraph.loopless.irrefl e
  simp only [hdisj, ↓reduceIte, Nat.sub_zero]

/-- If `e_min` minimizes the general edge-degree `edgeDegree G` among all edges of `G`, then the
singleton vertex `{e_min}` attains the minimum degree of `edgeSetGraph G`. -/
theorem edgeSetGraph_singleton_minDegree_of_min_edgeDegree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (e_min : G.edgeSet)
    (hmin : ∀ f : G.edgeSet, edgeDegree G e_min ≤ edgeDegree G f) :
    (edgeSetGraph G).degree ⟨{e_min}, Finset.singleton_nonempty e_min⟩ =
      (edgeSetGraph G).minDegree := by
  classical
  refine le_antisymm ?_ ((edgeSetGraph G).minDegree_le_degree _)
  have : Nonempty (NonemptySubset G.edgeSet) := ⟨⟨{e_min}, Finset.singleton_nonempty e_min⟩⟩
  refine (edgeSetGraph G).le_minDegree_of_forall_le_degree _ fun S ↦ ?_
  rw [edgeSetGraph_degree_singleton, edgeSetGraph_degree_eq]
  set N := lineNeighborFinset G S.1
  have hNle : N.card ≤ Fintype.card G.edgeSet := Finset.card_le_univ N
  have hpow_top : 2 ^ (Fintype.card G.edgeSet - edgeDegree G e_min) ≤
      2 ^ Fintype.card G.edgeSet :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  by_cases hdisj : Disjoint S.1 N
  · simp only [hdisj, ↓reduceIte, Nat.sub_zero]
    obtain ⟨f, hfS⟩ := S.2
    have hsub : G.lineGraph.neighborFinset f ⊆ N := by
      rw [← lineNeighborFinset_singleton]
      exact lineNeighborFinset_mono (Finset.singleton_subset_iff.mpr hfS)
    have hfN : edgeDegree G f ≤ N.card := by
      rw [edgeDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have hminN : edgeDegree G e_min ≤ N.card := (hmin f).trans hfN
    have hpow_le : 2 ^ (Fintype.card G.edgeSet - N.card) ≤
        2 ^ (Fintype.card G.edgeSet - edgeDegree G e_min) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · simp only [hdisj, ↓reduceIte]
    obtain ⟨g, hgS, hgN⟩ := Finset.not_disjoint_iff.mp hdisj
    have hsub : G.lineGraph.neighborFinset g ⊆ N := by
      rw [← lineNeighborFinset_singleton]
      exact lineNeighborFinset_mono (Finset.singleton_subset_iff.mpr hgS)
    have hnot : g ∉ G.lineGraph.neighborFinset g := by
      rw [SimpleGraph.mem_neighborFinset]; exact G.lineGraph.loopless.irrefl g
    have hssub : G.lineGraph.neighborFinset g ⊂ N :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot (h ▸ hgN)⟩
    have hlt : edgeDegree G g < N.card := by
      rw [edgeDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_lt_card hssub
    have hmin_lt : edgeDegree G e_min < N.card := lt_of_le_of_lt (hmin g) hlt
    have hexp : Fintype.card G.edgeSet - N.card + 1 ≤
        Fintype.card G.edgeSet - edgeDegree G e_min := by
      omega
    have hpow1 : 1 ≤ 2 ^ (Fintype.card G.edgeSet - N.card) := Nat.one_le_two_pow
    have hpow_step : 2 ^ (Fintype.card G.edgeSet - N.card) + 1 ≤
        2 ^ (Fintype.card G.edgeSet - edgeDegree G e_min) := by
      calc 2 ^ (Fintype.card G.edgeSet - N.card) + 1
          ≤ 2 ^ (Fintype.card G.edgeSet - N.card) + 2 ^ (Fintype.card G.edgeSet - N.card) :=
            Nat.add_le_add_left hpow1 _
        _ = 2 ^ (Fintype.card G.edgeSet - N.card + 1) := by rw [pow_succ']; ring
        _ ≤ 2 ^ (Fintype.card G.edgeSet - edgeDegree G e_min) :=
            Nat.pow_le_pow_right (by omega) hexp
    omega

/-- In an `r`-regular graph `G`, every edge has general edge-degree `2 * (r - 1)`. -/
theorem edgeDegree_eq_of_isRegularOfDegree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {r : ℕ} (hreg : G.IsRegularOfDegree r) (e : G.edgeSet) :
    edgeDegree G e = 2 * (r - 1) := by
  classical
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  have h1 : 1 ≤ r := by rw [← hreg u]; exact huv.degree_pos_left
  rw [edgeDegree_mk_eq_add_sub_two G huv, hreg u, hreg v]
  omega

/-- Handshaking identity for an `r`-regular graph: $2 |E(G)| = r |V(G)|$. -/
theorem twice_card_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * Fintype.card G.edgeSet = r * Fintype.card V := by
  rw [← G.edgeFinset_card, ← G.sum_degrees_eq_twice_card_edges]
  have hsum : ∑ v : V, G.degree v = ∑ _ : V, r := Finset.sum_congr rfl fun v _ ↦ hreg v
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- In an `r`-regular graph, every singleton vertex `{e}` attains the minimum degree of
`edgeSetGraph G`. -/
theorem edgeSetGraph_singleton_degree_eq_minDegree_of_isRegularOfDegree
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (e : G.edgeSet) :
    (edgeSetGraph G).degree ⟨{e}, Finset.singleton_nonempty e⟩ = (edgeSetGraph G).minDegree :=
  edgeSetGraph_singleton_minDegree_of_min_edgeDegree e fun f ↦ by
    rw [edgeDegree_eq_of_isRegularOfDegree hreg e, edgeDegree_eq_of_isRegularOfDegree hreg f]

/-- Repaired minimum-degree formula for the edge-set graph of an `r`-regular graph with at least
one edge: $\delta(\mathscr{G}_G) = 2^\varepsilon - 2^{\varepsilon - 2(r-1)}$, where
$2\varepsilon = r |V|$. -/
theorem edgeSetGraph_minDegree_of_isRegularOfDegree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hne : Nonempty G.edgeSet) :
    (edgeSetGraph G).minDegree =
      2 ^ Fintype.card G.edgeSet - 2 ^ (Fintype.card G.edgeSet - 2 * (r - 1)) := by
  obtain ⟨e⟩ := hne
  rw [← edgeSetGraph_singleton_degree_eq_minDegree_of_isRegularOfDegree hreg e,
    edgeSetGraph_degree_singleton, edgeDegree_eq_of_isRegularOfDegree hreg e]

/-- Counterexample refuting the regular-graph formula with exponent $\frac{1}{2}(r-1)$: for the
connected `3`-regular complete graph $K_4$ ($\nu = 4$, $\varepsilon = 6$, $(r-1)/2 = 1$),
$\delta(\mathscr{G}_{K_4}) = 60 \ne 32$. -/
theorem regular_minDegree_paper_formula_counterexample :
    let K4 := completeGraph (Fin 4)
    K4.Connected ∧ K4.IsRegularOfDegree 3 ∧ Nonempty K4.edgeSet ∧
      (edgeSetGraph K4).minDegree = 60 ∧
      (edgeSetGraph K4).minDegree ≠
        2 ^ (3 * 4 / 2) - 2 ^ (3 * 4 / 2 - (3 - 1) / 2) := by
  intro K4
  have hconn : K4.Connected := SimpleGraph.connected_top
  have hreg : K4.IsRegularOfDegree 3 := by
    simpa [K4] using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  have hne : Nonempty K4.edgeSet := ⟨⟨s(0, 1), by simp [K4]⟩⟩
  have hcardE : Fintype.card K4.edgeSet = 6 := by
    have h2 := twice_card_edgeSet_of_isRegularOfDegree hreg
    rw [Fintype.card_fin] at h2
    omega
  have hmin : (edgeSetGraph K4).minDegree = 60 := by
    rw [edgeSetGraph_minDegree_of_isRegularOfDegree hreg hne, hcardE]
    norm_num
  refine ⟨hconn, hreg, hne, hmin, ?_⟩
  rw [hmin]
  norm_num

end

end Papers.arxiv_1507_02546
