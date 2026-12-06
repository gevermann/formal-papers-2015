module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_1502_02328.RegularTreeGrammar

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Finite.Basic

/-!
# Directed Ordered Multi-Hypergraphs, Hyperpath-Trees, and Grammar Equivalences

This module formalizes Section 2.5 (`main.tex`, lines 353–447,
`arXiv:1502.02328`) together with hypergraph restrictions (`main.tex:637-639`) and bridges to both
weighted regular tree grammars and Mathlib's `ContextFreeGrammar`:

- **Directed ordered multi-hypergraphs**: `OrderedHypergraph`, `tailSet`, `tailMultiset`,
  `HasNonemptyTails`, vertex restriction `restrict` ($G\langle V'\rangle$), and general closed
  subhypergraphs `subhypergraph`.
- **Hyperpath reachability and hyperpath-trees**: `Hyperpath` ($X \leadsto_G y$), `HyperpathTree`,
  `hyperpath_iff_nonempty_tree`, `HyperpathTree.UsesVertex`, `HyperpathTree.UsesEdge`,
  `HyperpathTree.costGen`, and `HyperpathTree.additiveCost`.
- **wRTG-to-hypergraph isomorphism (`main.tex:432-440`)**: `wrtgHypergraph`,
  `wrtgHypergraphEquivDerivTree`, and the exact negative-log cost identity
  `wrtgHypergraph_cost_eq_neg_log_weight` (proving cost equals $-\ln(\mathrm{weight})$, noting
  the omitted minus sign at `main.tex:437`).
- **Context-free grammar bridge (`main.tex:114, 560-564`)**: `cfgHypergraph` connecting Graehl's
  hyperpath reachability directly to `Mathlib.Computability.ContextFreeGrammar`
  (`hyperpath_cfgHypergraph_iff_exists_derives` and `hyperpath_cfgHypergraph_initial_iff`).
- **Projected multigraph and monadic strings (`main.tex:442-446`)**: `projectedAdj`,
  `revProjectedAdj`, `HyperpathTree.edgeMonadicStrings`, and
  `edgeMonadicString_to_projectedPath`.
-/

public section

namespace Papers.arxiv_1502_02328

universe u v w

/-! ### Directed Ordered Multi-Hypergraphs and Restrictions -/

/-- An indexed directed ordered multi-hypergraph $G = (V, E)$ where each hyperarc `e : E` has a
single head vertex `head e ∈ V` and an ordered sequence of tail vertices `tails e ∈ V*`
(`main.tex:355-367`). -/
@[ext]
structure OrderedHypergraph (V : Type u) (E : Type v) where
  /-- Head vertex $h_e \in V$ of hyperarc `e`. -/
  head : E → V
  /-- Ordered sequence of tail vertices $T_e \in V^\star$ of hyperarc `e`. -/
  tails : E → List V

namespace OrderedHypergraph

variable {V : Type u} {E : Type v}

/-- The set of tail vertices occurring in hyperarc `e`. -/
@[expose]
def tailSet (H : OrderedHypergraph V E) (e : E) : Set V :=
  { v | v ∈ H.tails e }

/-- The multiset of tail vertices of hyperarc `e` (`T_e ∈ M(V)`). -/
@[expose]
def tailMultiset (H : OrderedHypergraph V E) (e : E) : Multiset V :=
  Multiset.ofList (H.tails e)

/-- Predicate stating that every hyperarc has at least one tail vertex (satisfied by the sink-`ω`
construction of `main.tex:435, 560-564`). -/
@[expose]
def HasNonemptyTails (H : OrderedHypergraph V E) : Prop :=
  ∀ e : E, H.tails e ≠ []

/-- Edge subtype for the vertex restriction $G\langle U \rangle$ (`main.tex:637-639`): edges whose
head and all tails belong to `U`. -/
abbrev RestrictEdge (H : OrderedHypergraph V E) (U : Set V) : Type v :=
  { e : E // H.head e ∈ U ∧ ∀ t ∈ H.tails e, t ∈ U }

/-- Vertex restriction $G\langle U \rangle = (U, E')$ where
$E' = \{e \in E \mid h_e \in U \wedge T_e \subseteq U\}$ (`main.tex:637-639`). -/
def restrict (H : OrderedHypergraph V E) (U : Set V) :
    OrderedHypergraph { v : V // v ∈ U } (H.RestrictEdge U) where
  head e := ⟨H.head e.1, e.2.1⟩
  tails e := (H.tails e.1).attach.map fun ⟨t, ht⟩ ↦ ⟨t, e.2.2 t ht⟩

/-- Mapping `Subtype.val` over the tails of a restricted hyperarc recovers `H.tails e.1`. -/
theorem map_val_restrict_tails (H : OrderedHypergraph V E) (U : Set V) (e : H.RestrictEdge U) :
    ((H.restrict U).tails e).map Subtype.val = H.tails e.1 := by
  calc ((H.restrict U).tails e).map Subtype.val
      = ((H.tails e.1).attach.map fun ⟨t, ht⟩ ↦
          (⟨t, e.2.2 t ht⟩ : { v : V // v ∈ U })).map Subtype.val := rfl
    _ = H.tails e.1 := by
        rw [List.map_map, List.map_attach_eq_pmap]
        dsimp only [Function.comp_apply]
        rw [List.pmap_eq_map]
        simp

/-- The head of a restricted hyperarc is `⟨H.head e.1, e.2.1⟩`. -/
@[simp]
theorem restrict_head (H : OrderedHypergraph V E) (U : Set V) (e : H.RestrictEdge U) :
    (H.restrict U).head e = ⟨H.head e.1, e.2.1⟩ := by rfl

/-- Membership in the tail list of a restricted hyperarc reduces to membership in `H.tails e.1`. -/
@[simp]
theorem mem_restrict_tails_iff (H : OrderedHypergraph V E) (U : Set V) (e : H.RestrictEdge U)
    (u : { v : V // v ∈ U }) :
    u ∈ (H.restrict U).tails e ↔ u.1 ∈ H.tails e.1 := by
  simp only [restrict, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨t, ht, hEq⟩
    cases hEq
    exact ht
  · intro hu
    exact ⟨u.1, hu, rfl⟩

/-- Length of tails of a restricted hyperarc equals `(H.tails e.1).length`. -/
@[simp]
theorem length_restrict_tails (H : OrderedHypergraph V E) (U : Set V) (e : H.RestrictEdge U) :
    ((H.restrict U).tails e).length = (H.tails e.1).length := by
  calc ((H.restrict U).tails e).length
      = ((H.tails e.1).attach.map fun ⟨t, ht⟩ ↦
          (⟨t, e.2.2 t ht⟩ : { v : V // v ∈ U })).length := rfl
    _ = (H.tails e.1).length := by simp

/-- Predicate that a pair `(U, F)` of vertex and edge subsets forms a well-formed subhypergraph:
every edge in `F` has its head and all its tails inside `U`. -/
@[expose]
def IsClosedSub (H : OrderedHypergraph V E) (U : Set V) (F : Set E) : Prop :=
  ∀ e ∈ F, H.head e ∈ U ∧ ∀ t ∈ H.tails e, t ∈ U

/-- The closed subhypergraph determined by `(U, F)` satisfying `H.IsClosedSub U F`. -/
def subhypergraph (H : OrderedHypergraph V E) {U : Set V} {F : Set E} (h : H.IsClosedSub U F) :
    OrderedHypergraph { v : V // v ∈ U } { e : E // e ∈ F } where
  head e := ⟨H.head e.1, (h e.1 e.2).1⟩
  tails e := (H.tails e.1).attach.map fun ⟨t, ht⟩ ↦ ⟨t, (h e.1 e.2).2 t ht⟩

/-- Length of tails in a closed subhypergraph equals `(H.tails e.1).length`. -/
@[simp]
theorem length_subhypergraph_tails (H : OrderedHypergraph V E) {U : Set V} {F : Set E}
    (h : H.IsClosedSub U F) (e : { e : E // e ∈ F }) :
    ((H.subhypergraph h).tails e).length = (H.tails e.1).length := by
  calc ((H.subhypergraph h).tails e).length
      = ((H.tails e.1).attach.map fun ⟨t, ht⟩ ↦
          (⟨t, (h e.1 e.2).2 t ht⟩ : { v : V // v ∈ U })).length := rfl
    _ = (H.tails e.1).length := by simp

/-- The `j`-th tail in `H.subhypergraph h` has underlying value `(H.tails e.1).get j`. -/
theorem val_get_subhypergraph_tails (H : OrderedHypergraph V E) {U : Set V} {F : Set E}
    (h : H.IsClosedSub U F) (e : { e : E // e ∈ F })
    (j : Fin ((H.subhypergraph h).tails e).length) :
    (((H.subhypergraph h).tails e).get j).1 =
      (H.tails e.1).get ⟨j.1, by simpa using j.2⟩ := by
  calc (((H.subhypergraph h).tails e).get j).1
      = ((H.subhypergraph h).tails e)[j.1].1 := by rw [List.get_eq_getElem]
    _ = (H.tails e.1).get ⟨j.1, by simpa using j.2⟩ := by
        rw [List.get_eq_getElem]
        simp [subhypergraph]

/-- Projected forward adjacency relation of the multigraph $(V, E')$: there is a directed edge from
tail `u` to head `v` if `∃ e, H.head e = v ∧ u ∈ H.tails e` (`main.tex:442-446`). -/
@[expose]
def projectedAdj (H : OrderedHypergraph V E) (u v : V) : Prop :=
  ∃ e : E, H.head e = v ∧ u ∈ H.tails e

/-- Reversed projected adjacency relation (head `v` to tail `u`), used in single-destination
backward reachability (`main.tex:631-633, 684-693`). -/
@[expose]
def revProjectedAdj (H : OrderedHypergraph V E) (v u : V) : Prop :=
  ∃ e : E, H.head e = v ∧ u ∈ H.tails e

/-- Characterization of reverse projected adjacency `H.revProjectedAdj v u`. -/
theorem revProjectedAdj_iff (H : OrderedHypergraph V E) (v u : V) :
    H.revProjectedAdj v u ↔ ∃ e : E, H.head e = v ∧ u ∈ H.tails e := by rfl

end OrderedHypergraph

/-! ### Hyperpath Reachability and Hyperpath-Trees (`main.tex:377-386`) -/

/-- Inductive hyperpath reachability $X \leadsto_G y$: $y \in X$ or there exists a hyperarc `e`
with head `y` whose tails are all reachable from `X` (`main.tex:377-379`). -/
inductive Hyperpath {V : Type u} {E : Type v} (H : OrderedHypergraph V E) (X : Set V) :
    V → Prop
  /-- Every source vertex $v \in X$ is reachable from `X`. -/
  | base {v : V} (hv : v ∈ X) : Hyperpath H X v
  /-- If all tail vertices of `e` are reachable from `X`, then `H.head e` is reachable from `X`. -/
  | step (e : E) (htails : ∀ t ∈ H.tails e, Hyperpath H X t) : Hyperpath H X (H.head e)

/-- A *hyperpath-tree* witnessing $X \leadsto_G y$ (`main.tex:379-386`): leaves are source vertices
in `X`, and each internal node is labeled by a hyperarc `e` with one child hyperpath-tree per
tail occurrence in `H.tails e`. -/
inductive HyperpathTree {V : Type u} {E : Type v} (H : OrderedHypergraph V E) (X : Set V) :
    V → Type (max u v)
  /-- A trivial hyperpath-tree rooted at a source vertex `v ∈ X`. -/
  | source {v : V} (hv : v ∈ X) : HyperpathTree H X v
  /-- An internal node labeled by hyperarc `e` with one child hyperpath-tree for each tail
  position `j` of `e`. -/
  | edge (e : E)
      (children : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j)) :
      HyperpathTree H X (H.head e)

/-- Hyperpath reachability $X \leadsto_G y$ holds iff there exists a hyperpath-tree in
`HyperpathTree H X y` (`main.tex:377-384`). -/
theorem hyperpath_iff_nonempty_tree {V : Type u} {E : Type v} {H : OrderedHypergraph V E}
    {X : Set V} {y : V} : Hyperpath H X y ↔ Nonempty (HyperpathTree H X y) := by
  constructor
  · intro h
    induction h with
    | base hv => exact ⟨.source hv⟩
    | step e _ ih =>
      have hch : ∀ j : Fin (H.tails e).length, Nonempty (HyperpathTree H X ((H.tails e).get j)) :=
        fun j ↦ ih ((H.tails e).get j) (List.get_mem _ _)
      exact ⟨.edge e fun j ↦ Classical.choice (hch j)⟩
  · rintro ⟨p⟩
    induction p with
    | source hv => exact .base hv
    | edge e _ ih =>
      refine .step e fun t ht ↦ ?_
      rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
      exact ih ⟨k, hk⟩

namespace HyperpathTree

variable {V : Type u} {E : Type v} {H : OrderedHypergraph V E} {X : Set V}

/-- Bottom-up cost of a hyperpath-tree under general per-edge cost functions `costFn` and source
initial costs `initCost` (`main.tex:384-386, 550-558`). -/
def costGen {C : Type w}
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C) (initCost : V → C)
    {y : V} : HyperpathTree H X y → C
  | .source (v := v) _ => initCost v
  | .edge e ch => costFn e fun j ↦ (ch j).costGen costFn initCost

/-- Cost of a source leaf under `costGen`. -/
@[simp]
theorem costGen_source {C : Type w}
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C) (initCost : V → C)
    {v : V} (hv : v ∈ X) :
    (HyperpathTree.source (H := H) hv).costGen costFn initCost = initCost v := by
  rfl

/-- Cost of an edge node under `costGen`. -/
@[simp]
theorem costGen_edge {C : Type w}
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C) (initCost : V → C)
    (e : E) (ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j)) :
    (HyperpathTree.edge e ch).costGen costFn initCost =
      costFn e fun j ↦ (ch j).costGen costFn initCost := by
  rfl

/-- Casting the root index of a hyperpath-tree preserves `costGen`. -/
@[simp]
theorem costGen_cast {C : Type w}
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C) (initCost : V → C)
    {y₁ y₂ : V} (h : y₁ = y₂) (p : HyperpathTree H X y₁) :
    (h ▸ p).costGen costFn initCost = p.costGen costFn initCost := by
  subst h; rfl

/-- Additive hyperpath-tree cost $c(p)$ for edge lengths `length : E → C` and initial costs
`initCost : V → C` (`main.tex:372-374, 384-386`). -/
def additiveCost {C : Type w} [AddCommMonoid C] (length : E → C) (initCost : V → C)
    {y : V} : HyperpathTree H X y → C :=
  costGen (fun e xs ↦ length e + ∑ j : Fin (H.tails e).length, xs j) initCost

/-- Casting the root index of a hyperpath-tree preserves `additiveCost`. -/
@[simp]
theorem additiveCost_cast {C : Type w} [AddCommMonoid C] (length : E → C) (initCost : V → C)
    {y₁ y₂ : V} (h : y₁ = y₂) (p : HyperpathTree H X y₁) :
    (h ▸ p).additiveCost length initCost = p.additiveCost length initCost := by
  subst h; rfl

/-- `additiveCost` is an instance of `costGen` with additive edge cost functions. -/
theorem additiveCost_eq_costGen {C : Type w} [AddCommMonoid C] (length : E → C) (initCost : V → C)
    {y : V} (p : HyperpathTree H X y) :
    p.additiveCost length initCost =
      p.costGen (fun e xs ↦ length e + ∑ j : Fin (H.tails e).length, xs j) initCost := by
  rfl

/-- Cost of a source leaf under `additiveCost`. -/
@[simp]
theorem additiveCost_source {C : Type w} [AddCommMonoid C] (length : E → C) (initCost : V → C)
    {v : V} (hv : v ∈ X) :
    (HyperpathTree.source (H := H) hv).additiveCost length initCost = initCost v := by
  rfl

/-- Cost of an edge node under `additiveCost`. -/
@[simp]
theorem additiveCost_edge {C : Type w} [AddCommMonoid C] (length : E → C) (initCost : V → C)
    (e : E) (ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j)) :
    (HyperpathTree.edge e ch).additiveCost length initCost =
      length e + ∑ j : Fin (H.tails e).length, (ch j).additiveCost length initCost := by
  rfl

/-- Predicate stating that vertex `v` occurs in hyperpath-tree `p`. -/
def UsesVertex (v : V) : ∀ {y : V}, HyperpathTree H X y → Prop
  | _, .source (v := u) _ => v = u
  | _, .edge e ch => v = H.head e ∨ ∃ j, (ch j).UsesVertex v

/-- Vertex membership in a source-leaf hyperpath-tree. -/
@[simp]
theorem usesVertex_source_iff {v u : V} (hu : u ∈ X) :
    (HyperpathTree.source (H := H) hu).UsesVertex v ↔ v = u := by
  rfl

/-- Vertex membership in an edge-node hyperpath-tree. -/
theorem usesVertex_edge_iff {v : V} (e : E)
    (ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j)) :
    (HyperpathTree.edge e ch).UsesVertex v ↔ v = H.head e ∨ ∃ j, (ch j).UsesVertex v := by
  rfl

/-- Casting the root index of a hyperpath-tree preserves `UsesVertex`. -/
@[simp]
theorem usesVertex_cast_iff {v y₁ y₂ : V} (h : y₁ = y₂) (p : HyperpathTree H X y₁) :
    (h ▸ p).UsesVertex v ↔ p.UsesVertex v := by
  subst h; rfl

/-- The root vertex `y` always occurs in any hyperpath-tree rooted at `y`. -/
theorem usesVertex_root {y : V} (p : HyperpathTree H X y) : p.UsesVertex y := by
  cases p with
  | source _ => rfl
  | edge e _ => exact Or.inl rfl

/-- Predicate stating that hyperarc `e'` occurs in hyperpath-tree `p`. -/
def UsesEdge (e' : E) : ∀ {y : V}, HyperpathTree H X y → Prop
  | _, .source _ => False
  | _, .edge e ch => e' = e ∨ ∃ j, (ch j).UsesEdge e'

/-- A source-leaf hyperpath-tree uses no hyperarcs. -/
@[simp]
theorem usesEdge_source_iff {u : V} (hu : u ∈ X) (e' : E) :
    (HyperpathTree.source (H := H) hu).UsesEdge e' ↔ False := by
  rfl

/-- Hyperarc membership in an edge-node hyperpath-tree. -/
theorem usesEdge_edge_iff (e e' : E)
    (ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j)) :
    (HyperpathTree.edge e ch).UsesEdge e' ↔ e' = e ∨ ∃ j, (ch j).UsesEdge e' := by
  rfl

/-- Casting the root index of a hyperpath-tree preserves `UsesEdge`. -/
@[simp]
theorem usesEdge_cast_iff {e' : E} {y₁ y₂ : V} (h : y₁ = y₂) (p : HyperpathTree H X y₁) :
    (h ▸ p).UsesEdge e' ↔ p.UsesEdge e' := by
  subst h; rfl

/-- Every edge used in `p` has its head and all its tails used as vertices in `p`. -/
theorem usesVertex_of_usesEdge {y : V} (p : HyperpathTree H X y) {e : E} (he : p.UsesEdge e) :
    p.UsesVertex (H.head e) ∧ ∀ t ∈ H.tails e, p.UsesVertex t := by
  induction p with
  | source _ => exact False.elim he
  | edge e₀ ch ih =>
    rcases he with rfl | ⟨j, hj⟩
    · refine ⟨Or.inl rfl, fun t ht ↦ ?_⟩
      rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
      exact Or.inr ⟨⟨k, hk⟩, (ch ⟨k, hk⟩).usesVertex_root⟩
    · have hrec := ih j hj
      exact ⟨Or.inr ⟨j, hrec.1⟩, fun t ht ↦ Or.inr ⟨j, hrec.2 t ht⟩⟩

/-- Lift a hyperpath-tree from a closed subhypergraph `(U, F)` back into `H`. -/
def liftSub {U : Set V} {F : Set E} (hsub : H.IsClosedSub U F)
    {y : { v : V // v ∈ U }} :
    HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } y → HyperpathTree H X y.1
  | .source hv => .source hv
  | .edge e ch =>
    .edge e.1 fun j ↦
      have hj' : j.1 < ((H.subhypergraph hsub).tails e).length := by simp
      have hval : (((H.subhypergraph hsub).tails e).get ⟨j.1, hj'⟩).1 = (H.tails e.1).get j :=
        H.val_get_subhypergraph_tails hsub e ⟨j.1, hj'⟩
      hval ▸ (ch ⟨j.1, hj'⟩).liftSub hsub

/-- Restrict a hyperpath-tree of `H` to a closed subhypergraph `(U, F)` when all its vertices lie
in `U` and all its edges lie in `F`. -/
def toSub {U : Set V} {F : Set E} (hsub : H.IsClosedSub U F) :
    ∀ {y : V} (p : HyperpathTree H X y)
      (hvU : ∀ v, p.UsesVertex v → v ∈ U) (_heF : ∀ e, p.UsesEdge e → e ∈ F),
      HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } ⟨y, hvU y p.usesVertex_root⟩
  | _, .source hv, _, _ => .source hv
  | _, .edge e ch, hvU, heF =>
    have he_mem : e ∈ F := heF e (Or.inl rfl)
    HyperpathTree.edge (H := H.subhypergraph hsub) (X := { u | u.1 ∈ X }) ⟨e, he_mem⟩ fun j ↦
      have hj' : j.1 < (H.tails e).length := by simpa using j.2
      have hval : (H.tails e).get ⟨j.1, hj'⟩ =
          (((H.subhypergraph hsub).tails ⟨e, he_mem⟩).get j).1 :=
        (H.val_get_subhypergraph_tails hsub ⟨e, he_mem⟩ j).symm
      have hch_v : ∀ v, (ch ⟨j.1, hj'⟩).UsesVertex v → v ∈ U :=
        fun v hv ↦ hvU v (Or.inr ⟨⟨j.1, hj'⟩, hv⟩)
      have hch_e : ∀ e', (ch ⟨j.1, hj'⟩).UsesEdge e' → e' ∈ F :=
        fun e' he' ↦ heF e' (Or.inr ⟨⟨j.1, hj'⟩, he'⟩)
      have hsub_eq :
          (⟨(H.tails e).get ⟨j.1, hj'⟩, hch_v _ (ch ⟨j.1, hj'⟩).usesVertex_root⟩ :
            { v : V // v ∈ U }) =
          ((H.subhypergraph hsub).tails ⟨e, he_mem⟩).get j :=
        Subtype.ext hval
      hsub_eq ▸ (ch ⟨j.1, hj'⟩).toSub hsub hch_v hch_e

/-- Lifting a subhypergraph hyperpath-tree preserves additive cost. -/
theorem additiveCost_liftSub {C : Type w} [AddCommMonoid C] (length : E → C) (initCost : V → C)
    {U : Set V} {F : Set E} (hsub : H.IsClosedSub U F) {y : { v : V // v ∈ U }}
    (p : HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } y) :
    (p.liftSub hsub).additiveCost length initCost =
      p.additiveCost (fun e ↦ length e.1) (fun v ↦ initCost v.1) := by
  induction p with
  | source hv => rfl
  | edge e ch ih =>
    have hL :
        (liftSub hsub (HyperpathTree.edge e ch)).additiveCost length initCost =
          length e.1 + ∑ j : Fin (H.tails e.1).length,
            ((H.val_get_subhypergraph_tails hsub e ⟨j.1, by simp⟩ ▸
              (ch ⟨j.1, by simp⟩).liftSub hsub)).additiveCost length initCost :=
      additiveCost_edge length initCost e.1 _
    rw [hL, additiveCost_edge]
    congr 1
    have hlen : ((H.subhypergraph hsub).tails e).length = (H.tails e.1).length :=
      H.length_subhypergraph_tails hsub e
    refine Fintype.sum_equiv (finCongr hlen.symm)
      (fun j ↦ (H.val_get_subhypergraph_tails hsub e ⟨j.1, by simp⟩ ▸
        (ch ⟨j.1, by simp⟩).liftSub hsub).additiveCost length initCost)
      (fun j ↦ (ch j).additiveCost (fun e ↦ length e.1) (fun v ↦ initCost v.1)) ?_
    intro j
    have hcast : ∀ {a b : V} (hab : a = b) (q : HyperpathTree H X a),
        (hab ▸ q).additiveCost length initCost = q.additiveCost length initCost := by
      intro a b hab q; subst hab; rfl
    rw [hcast]
    exact ih _

/-- Every vertex used in `p.liftSub hsub` lies in `U`, and every edge used lies in `F`. -/
theorem liftSub_uses_mem {U : Set V} {F : Set E} (hsub : H.IsClosedSub U F)
    {y : { v : V // v ∈ U }}
    (p : HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } y) :
    (∀ v, (p.liftSub hsub).UsesVertex v → v ∈ U) ∧
    (∀ e, (p.liftSub hsub).UsesEdge e → e ∈ F) := by
  induction p with
  | @source v hv =>
    exact ⟨fun w h ↦ by cases h; exact v.2, fun _ h ↦ False.elim h⟩
  | edge e ch ih =>
    have hcastV : ∀ {a b : V} (hab : a = b) (q : HyperpathTree H X a) (v : V),
        (hab ▸ q).UsesVertex v ↔ q.UsesVertex v := by
      intro _ _ hab _ _; subst hab; rfl
    have hcastE : ∀ {a b : V} (hab : a = b) (q : HyperpathTree H X a) (e' : E),
        (hab ▸ q).UsesEdge e' ↔ q.UsesEdge e' := by
      intro _ _ hab _ _; subst hab; rfl
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases hv with rfl | ⟨j, hj⟩
      · exact (hsub e.1 e.2).1
      · rw [hcastV] at hj
        exact (ih _).1 v hj
    · intro e' he'
      rcases he' with rfl | ⟨j, hj⟩
      · exact e.2
      · rw [hcastE] at hj
        exact (ih _).2 e' hj

/-- `liftSub (toSub p) = p`. -/
theorem liftSub_toSub {U : Set V} {F : Set E} (hsub : H.IsClosedSub U F)
    {y : V} (p : HyperpathTree H X y)
    (hvU : ∀ v, p.UsesVertex v → v ∈ U) (heF : ∀ e, p.UsesEdge e → e ∈ F) :
    (p.toSub hsub hvU heF).liftSub hsub = p := by
  induction p with
  | source hv => rfl
  | edge e ch ih =>
    simp only [toSub, liftSub]
    congr 1
    funext j
    have hcastLift : ∀ {a b : { v : V // v ∈ U }} (hab : a = b)
        (q : HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } a),
        (hab ▸ q).liftSub hsub = (congrArg Subtype.val hab) ▸ (q.liftSub hsub) := by
      intro _ _ hab _; subst hab; rfl
    rw [hcastLift]
    have htrans : ∀ {a b : V} (h₁ : a = b) (h₂ : b = a) (q : HyperpathTree H X a),
        h₂ ▸ (h₁ ▸ q) = q := by
      intro _ _ h₁ _ _; subst h₁; rfl
    rw [htrans]
    exact ih j _ _

/-- `toSub (liftSub p) = p`. -/
theorem toSub_liftSub {U : Set V} {F : Set E} (hsub : H.IsClosedSub U F)
    {y : { v : V // v ∈ U }}
    (p : HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } y) :
    (p.liftSub hsub).toSub hsub (p.liftSub_uses_mem hsub).1 (p.liftSub_uses_mem hsub).2 = p := by
  induction p with
  | source hv => rfl
  | edge e ch ih =>
    simp only [liftSub, toSub]
    congr 1
    funext j
    have hcastToSub : ∀ {a b : V} (hab : a = b) (q : HyperpathTree H X a)
        (hvU : ∀ v, (hab ▸ q).UsesVertex v → v ∈ U)
        (heF : ∀ e', (hab ▸ q).UsesEdge e' → e' ∈ F)
        (hvU' : ∀ v, q.UsesVertex v → v ∈ U)
        (heF' : ∀ e', q.UsesEdge e' → e' ∈ F)
        (heq : (⟨a, hvU' a q.usesVertex_root⟩ : { v : V // v ∈ U }) =
          ⟨b, hvU b (hab ▸ q).usesVertex_root⟩),
        (hab ▸ q).toSub hsub hvU heF = heq ▸ q.toSub hsub hvU' heF' := by
      intro _ _ hab _ _ _ _ _ heq
      subst hab
      have : heq = rfl := Subsingleton.elim _ _
      rw [this]
    have hj' : j.1 < ((H.subhypergraph hsub).tails e).length := j.2
    have hrec := ih j
    have hcast := hcastToSub (H.val_get_subhypergraph_tails hsub e j) (ch j |>.liftSub hsub)
      (fun v hv ↦ ((HyperpathTree.edge e ch).liftSub_uses_mem hsub).1 v
        (Or.inr ⟨⟨j.1, by simpa using j.2⟩, hv⟩))
      (fun e' he' ↦ ((HyperpathTree.edge e ch).liftSub_uses_mem hsub).2 e'
        (Or.inr ⟨⟨j.1, by simpa using j.2⟩, he'⟩))
      (ch j |>.liftSub_uses_mem hsub).1 (ch j |>.liftSub_uses_mem hsub).2
      (Subtype.ext (H.val_get_subhypergraph_tails hsub e j))
    rw [hcast]
    have htrans : ∀ {a b : { v : V // v ∈ U }} (h₁ : a = b) (h₂ : b = a)
        (q : HyperpathTree (H.subhypergraph hsub) { u | u.1 ∈ X } a),
        h₂ ▸ (h₁ ▸ q) = q := by
      intro _ _ h₁ _ _; subst h₁; rfl
    rw [htrans]
    exact hrec

/-- All root-to-edge monadic strings `(e₁, ..., e_k)` of hyperarcs occurring in a hyperpath-tree
(`main.tex:444-446`). -/
def edgeMonadicStrings : ∀ {y : V}, HyperpathTree H X y → List (List E)
  | _, .source _ => []
  | _, .edge e ch =>
    [e] :: (List.finRange (H.tails e).length).flatMap fun j ↦
      ((ch j).edgeMonadicStrings).map (e :: ·)

/-- **Monadic String to Projected Multigraph Path Theorem (`main.tex:442-446`)**: every monadic
string `s` of hyperarcs in a hyperpath-tree `p` is nonempty, starts at an edge with head `y`
(and consecutive edges satisfy `H.head e_{i+1} ∈ H.tails e_i`), and hence yields a directed path
from `H.head s.last` to `H.head s.head` in the projected multigraph `(V, E')`. -/
theorem edgeMonadicString_to_projectedPath {y : V} (p : HyperpathTree H X y)
    {s : List E} (hs : s ∈ p.edgeMonadicStrings) :
    ∃ (e₁ eLast : E) (hne : s ≠ []),
      s.head hne = e₁ ∧ s.getLast hne = eLast ∧
      H.head e₁ = y ∧
      Relation.ReflTransGen H.projectedAdj (H.head eLast) (H.head e₁) := by
  induction p generalizing s with
  | source _ => simp [edgeMonadicStrings] at hs
  | edge e ch ih =>
    simp only [edgeMonadicStrings, List.mem_cons, List.mem_flatMap, List.mem_map] at hs
    rcases hs with rfl | ⟨j, _, s', hs', rfl⟩
    · exact ⟨e, e, List.cons_ne_nil _ _, rfl, rfl, rfl, Relation.ReflTransGen.refl⟩
    · rcases ih j hs' with ⟨e₁', eLast', hne', hhead', hlast', hhead_eq, hpath'⟩
      refine ⟨e, eLast', List.cons_ne_nil _ _, rfl, ?_, rfl, ?_⟩
      · rw [List.getLast_cons hne']
        exact hlast'
      · have hstep : H.projectedAdj (H.head e₁') (H.head e) :=
          ⟨e, rfl, hhead_eq ▸ List.get_mem _ j⟩
        exact hpath'.tail hstep

private def treeSize : ∀ {u : V}, HyperpathTree H X u → ℕ
  | _, .source _ => 1
  | _, .edge _ ch => 1 + ∑ j, treeSize (ch j)

private theorem treeSize_child_lt (e : E)
    (ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j))
    (j : Fin (H.tails e).length) :
    treeSize (ch j) < treeSize (HyperpathTree.edge e ch) := by
  have hle : treeSize (ch j) ≤ ∑ i, treeSize (ch i) :=
    Finset.single_le_sum (f := fun i ↦ treeSize (ch i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  change treeSize (ch j) < 1 + ∑ i, treeSize (ch i)
  omega

private def PathDistinct [DecidableEq V] (anc : Finset V) :
    ∀ {u : V}, HyperpathTree H X u → Prop
  | _, .source _ => True
  | _, .edge e ch => H.head e ∉ anc ∧ ∀ j, PathDistinct (insert (H.head e) anc) (ch j)

private theorem pathDistinct_insert_of_not_uses [DecidableEq V] (a : V) :
    ∀ {anc : Finset V} {u : V} {p : HyperpathTree H X u},
      PathDistinct anc p → ¬ p.UsesVertex a → PathDistinct (insert a anc) p
  | _, _, .source _, _, _ => trivial
  | _, _, .edge e ch, hpd, hnu => by
    rw [usesVertex_edge_iff, not_or, not_exists] at hnu
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hnu.1, hpd.1⟩
    · rw [Finset.insert_comm]
      exact pathDistinct_insert_of_not_uses a (hpd.2 j) (hnu.2 j)

private theorem findSubtree_of_usesVertex {C : Type w} [LinearOrder C]
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (hinf : ∀ e x j, x j ≤ costFn e x) (initCost : V → C) (w : V) :
    ∀ {u : V} (p : HyperpathTree H X u), p.UsesVertex w →
      ∃ q : HyperpathTree H X w,
        q.costGen costFn initCost ≤ p.costGen costFn initCost ∧
        treeSize q ≤ treeSize p ∧
        ∀ z, q.UsesVertex z → p.UsesVertex z
  | _, .source (v := u) hv, hw => by
    rw [usesVertex_source_iff] at hw
    subst hw
    exact ⟨.source hv, le_rfl, le_rfl, fun _ hz ↦ hz⟩
  | _, .edge e ch, hw => by
    rw [usesVertex_edge_iff] at hw
    rcases hw with rfl | ⟨j, hj⟩
    · exact ⟨.edge e ch, le_rfl, le_rfl, fun _ hz ↦ hz⟩
    · rcases findSubtree_of_usesVertex costFn hinf initCost w (ch j) hj with
        ⟨q, hcost, hsize, huses⟩
      refine ⟨q, le_trans hcost ?_, le_of_lt (lt_of_le_of_lt hsize
        (treeSize_child_lt e ch j)), fun z hz ↦ ?_⟩
      · rw [costGen_edge]
        exact hinf e (fun i ↦ (ch i).costGen costFn initCost) j
      · rw [usesVertex_edge_iff]
        exact Or.inr ⟨j, huses z hz⟩

private theorem prune_to_pathDistinct_aux [DecidableEq V] {C : Type w} [LinearOrder C]
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (hmono : ∀ e x y, (∀ j, x j ≤ y j) → costFn e x ≤ costFn e y)
    (hinf : ∀ e x j, x j ≤ costFn e x) (initCost : V → C) :
    ∀ (n : ℕ) {u : V} (p : HyperpathTree H X u), treeSize p ≤ n →
      ∃ q : HyperpathTree H X u,
        PathDistinct (∅ : Finset V) q ∧
        q.costGen costFn initCost ≤ p.costGen costFn initCost ∧
        ∀ z, q.UsesVertex z → p.UsesVertex z
  | 0, _, p, hle => by
    exfalso
    cases p <;> simp [treeSize] at hle
  | n + 1, _, .source hv, _ =>
    ⟨.source hv, trivial, le_rfl, fun _ hz ↦ hz⟩
  | n + 1, _, .edge e ch, hle => by
    by_cases hrep : ∃ j : Fin (H.tails e).length, (ch j).UsesVertex (H.head e)
    · rcases hrep with ⟨j, hj⟩
      rcases findSubtree_of_usesVertex costFn hinf initCost (H.head e) (ch j) hj with
        ⟨r, hrcost, hrsize, hruses⟩
      have hrlt : treeSize r < treeSize (HyperpathTree.edge e ch) :=
        lt_of_le_of_lt hrsize (treeSize_child_lt e ch j)
      rcases prune_to_pathDistinct_aux costFn hmono hinf initCost n r (by omega) with
        ⟨q, hqdist, hqcost, hquses⟩
      refine ⟨q, hqdist, le_trans hqcost (le_trans hrcost ?_), fun z hz ↦ ?_⟩
      · rw [costGen_edge]
        exact hinf e (fun i ↦ (ch i).costGen costFn initCost) j
      · rw [usesVertex_edge_iff]
        exact Or.inr ⟨j, hruses z (hquses z hz)⟩
    · push Not at hrep
      have hch : ∀ j : Fin (H.tails e).length,
          ∃ q : HyperpathTree H X ((H.tails e).get j),
            PathDistinct (∅ : Finset V) q ∧
            q.costGen costFn initCost ≤ (ch j).costGen costFn initCost ∧
            ∀ z, q.UsesVertex z → (ch j).UsesVertex z := by
        intro j
        have hjlt := treeSize_child_lt e ch j
        exact prune_to_pathDistinct_aux costFn hmono hinf initCost n (ch j) (by omega)
      let ch' : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j) :=
        fun j ↦ (hch j).choose
      refine ⟨.edge e ch', ⟨Finset.notMem_empty _, fun j ↦ ?_⟩, ?_, ?_⟩
      · have hjspec := (hch j).choose_spec
        have hnu : ¬ (ch' j).UsesVertex (H.head e) :=
          fun h ↦ hrep j (hjspec.2.2 _ h)
        have hpd := pathDistinct_insert_of_not_uses (H.head e) hjspec.1 hnu
        simpa using hpd
      · rw [costGen_edge, costGen_edge]
        exact hmono e _ _ fun j ↦ (hch j).choose_spec.2.1
      · intro z hz
        rw [usesVertex_edge_iff] at hz ⊢
        rcases hz with rfl | ⟨j, hj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, (hch j).choose_spec.2.2 z hj⟩

private noncomputable def boundedTreeCosts [Fintype E] {C : Type w}
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (X : Set V) (initCost : V → C) : ℕ → V → Set C
  | 0, u => { c | u ∈ X ∧ initCost u = c }
  | k + 1, u =>
    boundedTreeCosts H costFn X initCost k u ∪
      ⋃ (e : E) (_ : H.head e = u),
        (costFn e) ''
          { xs | ∀ j, xs j ∈ boundedTreeCosts H costFn X initCost k ((H.tails e).get j) }

private theorem boundedTreeCosts_mono [Fintype E] {C : Type w}
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (X : Set V) (initCost : V → C) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : V) :
    boundedTreeCosts H costFn X initCost k₁ u ⊆
      boundedTreeCosts H costFn X initCost k₂ u := by
  induction hk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans ih Set.subset_union_left

private theorem boundedTreeCosts_finite [Fintype E] {C : Type w}
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (X : Set V) (initCost : V → C) :
    ∀ (k : ℕ) (u : V), (boundedTreeCosts H costFn X initCost k u).Finite
  | 0, u => by
    refine (Set.finite_singleton (initCost u)).subset ?_
    intro c hc
    exact hc.2.symm
  | k + 1, u => by
    refine (boundedTreeCosts_finite H costFn X initCost k u).union ?_
    refine Set.finite_iUnion fun e ↦ Set.finite_iUnion fun _ ↦ ?_
    refine Set.Finite.image (costFn e) ?_
    exact Set.Finite.pi' fun j ↦
      boundedTreeCosts_finite H costFn X initCost k ((H.tails e).get j)

private theorem costGen_mem_boundedTreeCosts [Fintype V] [Fintype E] [DecidableEq V] {C : Type w}
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (initCost : V → C) :
    ∀ {u : V} (p : HyperpathTree H X u) (anc : Finset V),
      PathDistinct anc p →
      p.costGen costFn initCost ∈
        boundedTreeCosts H costFn X initCost (Finset.univ \ anc).card u
  | u, .source hv, anc, _ => by
    rw [costGen_source]
    exact boundedTreeCosts_mono H costFn X initCost (Nat.zero_le _) u ⟨hv, rfl⟩
  | _, .edge e ch, anc, ⟨hnot, hch⟩ => by
    have hmem_diff : H.head e ∈ Finset.univ \ anc :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    have hcard_lt : (Finset.univ \ insert (H.head e) anc).card < (Finset.univ \ anc).card := by
      have hssub : Finset.univ \ insert (H.head e) anc ⊂ Finset.univ \ anc := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨H.head e, hmem_diff, ?_⟩
          simp
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, fun h ↦ hx.2 (Finset.mem_insert_of_mem h)⟩
      exact Finset.card_lt_card hssub
    obtain ⟨m, hm⟩ : ∃ m, (Finset.univ \ anc).card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨H.head e, hmem_diff⟩).ne'
    have hle_m : (Finset.univ \ insert (H.head e) anc).card ≤ m := by omega
    rw [hm]
    refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨e, rfl, ?_⟩)
    refine ⟨fun j ↦ (ch j).costGen costFn initCost, fun j ↦ ?_, by rw [costGen_edge]⟩
    exact boundedTreeCosts_mono H costFn X initCost hle_m ((H.tails e).get j)
      (costGen_mem_boundedTreeCosts costFn initCost (ch j) (insert (H.head e) anc) (hch j))

/-- On any finite hypergraph, a monotone and inflationary cost function attains its minimum
`costGen` value over all `HyperpathTree H X v` whenever `HyperpathTree H X v` is nonempty. -/
theorem exists_minimal_costGen [Finite V] [Finite E] {C : Type w} [LinearOrder C]
    (costFn : ∀ e : E, (Fin (H.tails e).length → C) → C)
    (hmono : ∀ e x y, (∀ j, x j ≤ y j) → costFn e x ≤ costFn e y)
    (hinf : ∀ e x j, x j ≤ costFn e x)
    (initCost : V → C) {v : V} (p₀ : HyperpathTree H X v) :
    ∃ q : HyperpathTree H X v, ∀ p : HyperpathTree H X v,
      q.costGen costFn initCost ≤ p.costGen costFn initCost := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype E
  let S : Set C :=
    { c | ∃ p : HyperpathTree H X v,
      PathDistinct (∅ : Finset V) p ∧ p.costGen costFn initCost = c }
  have hS_sub : S ⊆ boundedTreeCosts H costFn X initCost (Finset.univ \ (∅ : Finset V)).card v := by
    rintro c ⟨p, hpdist, rfl⟩
    exact costGen_mem_boundedTreeCosts costFn initCost p ∅ hpdist
  have hS_fin : S.Finite := (boundedTreeCosts_finite H costFn X initCost _ v).subset hS_sub
  rcases prune_to_pathDistinct_aux costFn hmono hinf initCost (treeSize p₀) p₀ le_rfl with
    ⟨q₀, hq₀dist, _, _⟩
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨q₀.costGen costFn initCost,
    hS_fin.mem_toFinset.mpr ⟨q₀, hq₀dist, rfl⟩⟩
  let cmin : C := hS_fin.toFinset.min' hS_ne
  have hcmin_mem : cmin ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem _ hS_ne)
  rcases hcmin_mem with ⟨popt, _, hpopt⟩
  refine ⟨popt, fun p ↦ ?_⟩
  rcases prune_to_pathDistinct_aux costFn hmono hinf initCost (treeSize p) p le_rfl with
    ⟨q, hqdist, hqcost, _⟩
  have hq_mem : q.costGen costFn initCost ∈ hS_fin.toFinset :=
    hS_fin.mem_toFinset.mpr ⟨q, hqdist, rfl⟩
  rw [hpopt]
  exact le_trans (Finset.min'_le _ _ hq_mem) hqcost

end HyperpathTree

/-! ### Derivation Tree Grammar Bridge (`main.tex:314-319`) -/

section DerivTreeGrammarBridge

variable {T : Type u} {N : Type v} {G : WeightedRTG T N}

private theorem derivTree_weight_cast {T' : Type _} {N' : Type _} {G' : WeightedRTG T' N'}
    {A B : N'} (h : A = B) (d : DerivTree G' A) : (h ▸ d).weight = d.weight := by
  subst h; rfl

private theorem derivTree_eval_cast {T' : Type _} {N' : Type _} {G' : WeightedRTG T' N'}
    {A B : N'} (h : A = B) (d : DerivTree G' A) : (h ▸ d).eval = d.eval := by
  subst h; rfl

/-- Embed a derivation tree `d : DerivTree G A` as a derivation tree of `derivTreeGrammar G`. -/
noncomputable def DerivTree.toDerivTreeGrammar {A : N} :
    DerivTree G A → DerivTree (derivTreeGrammar G) A
  | .mk p hp ch =>
    p.toDerivRule_lhs ▸ .mk p.toDerivRule (mem_derivTreeGrammar_rules hp) fun j ↦
      have hj : j.1 < p.rhs.yieldN.length := by rw [← p.toDerivRule_yieldN]; exact j.2
      have hget : p.rhs.yieldN.get ⟨j.1, hj⟩ = p.toDerivRule.rhs.yieldN.get j := by
        rw [List.get_eq_getElem, List.get_eq_getElem]; simp [p.toDerivRule_yieldN]
      hget ▸ (ch ⟨j.1, hj⟩).toDerivTreeGrammar

/-- `DerivTree.toDerivTreeGrammar` preserves multiplicative tree weights. -/
theorem DerivTree.weight_toDerivTreeGrammar {A : N} (d : DerivTree G A) :
    d.toDerivTreeGrammar.weight = d.weight := by
  induction d with
  | mk p hp ch ih =>
    rw [DerivTree.toDerivTreeGrammar, derivTree_weight_cast, DerivTree.weight_mk,
      DerivTree.weight_mk, RTGProduction.toDerivRule_weight]
    congr 1; apply congrArg List.prod
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    have hi : i < p.rhs.yieldN.length := by simpa using hi₂
    simp only [List.getElem_map]
    rw [List.getElem_finRange, List.getElem_finRange]
    exact (derivTree_weight_cast _ _).trans (ih ⟨i, hi⟩)

private theorem foldl_subst_node_children {α : Type w} (a : α)
    (js : List ℕ) (f : ℕ → LabeledTree α) (cs : List (LabeledTree α)) :
    (js.map fun k ↦ ([k + 1], f k)).foldl
        (fun (acc : LabeledTree α) (pt : TreePath × LabeledTree α) ↦ acc.subst pt.1 pt.2)
        (LabeledTree.node a cs) =
      LabeledTree.node a ((List.range cs.length).map fun i ↦
        if i ∈ js then f i else cs.getD i (.leaf a)) := by
  induction js generalizing cs with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, ↓reduceIte,
      List.getD_eq_getElem?_getD, LabeledTree.node.injEq, true_and]
    apply List.ext_getElem (by simp)
    intro i hi₁ _; simp [List.getElem?_eq_getElem (by simpa using hi₁)]
  | cons k ks ih =>
    rw [List.map_cons, List.foldl_cons, LabeledTree.subst_succ_cons_eq_node, ih]
    congr 1; apply List.ext_getElem (by simp); intro i hi₁ _
    have hlt : i < cs.length := by simpa using hi₁
    simp only [List.getElem_map, List.getElem_range, List.mem_cons]
    by_cases hiks : i ∈ ks
    · simp [hiks]
    · by_cases hik : i = k
      · subst hik
        have heq := LabeledTree.children_subst_succ_cons_getElem?_eq a cs i [] (f i)
        simp only [List.getElem?_eq_getElem hlt, Option.map_some, LabeledTree.subst_nil] at heq
        simp [hiks, List.getD_eq_getElem?_getD, heq]
      · have hne := LabeledTree.children_subst_succ_cons_getElem?_ne a cs hik [] (f k)
        simp only [List.getElem?_eq_getElem hlt] at hne
        simp [hiks, hik, List.getD_eq_getElem?_getD, hne, List.getElem?_eq_getElem hlt]

/-- Evaluating the embedded derivation tree in `derivTreeGrammar G` produces `d.toLabeledTree`. -/
theorem DerivTree.eval_toDerivTreeGrammar {A : N} (d : DerivTree G A) :
    d.toDerivTreeGrammar.eval = d.toLabeledTree := by
  induction d with
  | mk p hp ch ih =>
    apply LabeledTree.map_injective (Sum.inl_injective (α := RTGProduction T N) (β := N))
    rw [DerivTree.toDerivTreeGrammar, derivTree_eval_cast, DerivTree.map_inl_eval_mk]
    let f : ℕ → LabeledTree (RTGProduction T N ⊕ N) := fun k ↦
      if hk : k < p.rhs.yieldN.length then ((ch ⟨k, hk⟩).toLabeledTree).map Sum.inl
      else .leaf (.inl p)
    have hfold :
        ((List.finRange p.toDerivRule.rhs.yieldN.length).map
          fun (j : Fin p.toDerivRule.rhs.yieldN.length) ↦
          ((p.toDerivRule.rhs.nontermPaths.get
              ⟨j.1, by simpa only [LabeledTree.yieldN_eq_map_snd, List.length_map] using j.2⟩).1,
            (have hj : j.1 < p.rhs.yieldN.length := by rw [← p.toDerivRule_yieldN]; exact j.2
             have hget : p.rhs.yieldN.get ⟨j.1, hj⟩ = p.toDerivRule.rhs.yieldN.get j := by
               rw [List.get_eq_getElem, List.get_eq_getElem]; simp [p.toDerivRule_yieldN]
             (hget ▸ (ch ⟨j.1, hj⟩).toDerivTreeGrammar).eval))).foldl
          (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) p.toDerivRule.rhs =
        ((List.range p.rhs.yieldN.length).map fun k ↦ ([k + 1], f k)).foldl
          (fun acc pt ↦ acc.subst pt.1 pt.2) p.toDerivRule.rhs := by
      have harg : ∀ (l₁ : List (TreePath × LabeledTree (RTGProduction T N)))
          (l₃ : List (TreePath × LabeledTree (RTGProduction T N ⊕ N))),
          l₁.map (fun pt ↦ (pt.1, pt.2.map Sum.inl)) = l₃ →
          l₁.foldl (fun acc pt ↦ acc.subst pt.1 (pt.2.map Sum.inl)) p.toDerivRule.rhs =
          l₃.foldl (fun acc pt ↦ acc.subst pt.1 pt.2) p.toDerivRule.rhs := by
        intro l₁ l₃ h; rw [← h, List.foldl_map]
      have hj_eq : ∀ j : Fin p.toDerivRule.rhs.yieldN.length,
          ((p.toDerivRule.rhs.nontermPaths.get
              ⟨j.1, by simpa only [LabeledTree.yieldN_eq_map_snd, List.length_map] using j.2⟩).1,
            LabeledTree.map Sum.inl
              (have hj : j.1 < p.rhs.yieldN.length := by rw [← p.toDerivRule_yieldN]; exact j.2
               have hget : p.rhs.yieldN.get ⟨j.1, hj⟩ = p.toDerivRule.rhs.yieldN.get j := by
                 rw [List.get_eq_getElem, List.get_eq_getElem]; simp [p.toDerivRule_yieldN]
               (hget ▸ (ch ⟨j.1, hj⟩).toDerivTreeGrammar).eval)) =
          ([j.1 + 1], f j.1) := by
        intro j
        have hj : j.1 < p.rhs.yieldN.length := by rw [← p.toDerivRule_yieldN]; exact j.2
        refine Prod.ext ?_ ?_
        · rw [List.get_eq_getElem]; simp [p.toDerivRule_nontermPaths]
        · rw [derivTree_eval_cast, ih ⟨j.1, hj⟩]
          dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hj)]
      refine harg _ _ ?_
      rw [List.map_map]
      refine (List.map_congr_left fun j _ ↦ hj_eq j).trans ?_
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp
    rw [hfold, RTGProduction.toDerivRule_rhs, foldl_subst_node_children,
      DerivTree.toLabeledTree_mk, LabeledTree.map_node]
    congr 1; simp only [List.length_map]
    apply List.ext_getElem (by simp)
    intro i hi₁ _
    have hi : i < p.rhs.yieldN.length := by simpa using hi₁
    simp only [List.getElem_map, List.getElem_range, List.mem_range, hi, ↓reduceIte]
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hi)]
    congr 1
    exact congrArg (fun j : Fin p.rhs.yieldN.length ↦ (ch j).toLabeledTree)
      (Fin.ext (by simp))

/-- Every `d : DerivTree G A` corresponds to a leftmost derivation of `d.toLabeledTree` in
`derivTreeGrammar G` of equal weight (`main.tex:314-319`). -/
theorem DerivTree.leftmostDerives_derivTreeGrammar {A : N} (d : DerivTree G A) :
    LeftmostDerives (derivTreeGrammar G) (.leaf (.inr A)) (d.toLabeledTree.map Sum.inl)
      d.toDerivTreeGrammar.toLeftmostHistory ∧
    historyWeight d.toDerivTreeGrammar.toLeftmostHistory = d.weight := by
  refine ⟨?_, ?_⟩
  · rw [← d.eval_toDerivTreeGrammar]; exact d.toDerivTreeGrammar.leftmostDerives_toLeftmostHistory
  · rw [DerivTree.historyWeight_toLeftmostHistory, d.weight_toDerivTreeGrammar]

end DerivTreeGrammarBridge

/-! ### wRTG-to-Hypergraph Equivalence Theorem (`main.tex:432-440`) -/

section WRTGEquivalence

variable {T : Type u} {N : Type v}

/-- The ordered multi-hypergraph $H = (N \cup \{\omega\}, E)$ associated to the derivation tree
grammar of a wRTG $G = (\Sigma, N, S, P)$ (`main.tex:432-436`): `none` represents the sink
$\omega$, `some n` represents nonterminal $n \in N$, and each rule $p = (l, r, w) \in P$ becomes a
hyperarc with head `some l` and tails `[none]` if $\mathrm{yield}_N(r) = \emptyset$ or
`yieldN r |>.map some` otherwise. -/
def wrtgHypergraph (G : WeightedRTG T N) :
    OrderedHypergraph (Option N) { p : RTGProduction T N // p ∈ G.rules } where
  head e := some e.1.lhs
  tails e :=
    if e.1.rhs.yieldN = [] then [none] else e.1.rhs.yieldN.map some

/-- Every hyperarc in `wrtgHypergraph G` has a nonempty tail list (`main.tex:435`). -/
theorem wrtgHypergraph_hasNonemptyTails (G : WeightedRTG T N) :
    (wrtgHypergraph G).HasNonemptyTails := by
  intro e
  show (wrtgHypergraph G).tails e ≠ []
  simp only [wrtgHypergraph]
  split_ifs with h
  · exact List.cons_ne_nil _ _
  · intro hnil
    exact h (List.map_eq_nil_iff.mp hnil)

/-- Negative-log edge length $l_e = -\ln w$ for a hyperarc of `wrtgHypergraph G`
(`main.tex:436`). -/
noncomputable def wrtgEdgeLength (G : WeightedRTG T N)
    (e : { p : RTGProduction T N // p ∈ G.rules }) : ℝ :=
  -Real.log e.1.weight

/-- Convert a `DerivTree G A` to a hyperpath-tree $\omega \leadsto_H A$ in `wrtgHypergraph G`. -/
def derivTreeToHyperpath (G : WeightedRTG T N) :
    ∀ {A : N}, DerivTree G A → HyperpathTree (wrtgHypergraph G) {none} (some A)
  | _, .mk p hp ch =>
    HyperpathTree.edge (H := wrtgHypergraph G) (X := {none}) ⟨p, hp⟩ fun j ↦
      if hnil : p.rhs.yieldN = [] then
        have hnone : none = ((wrtgHypergraph G).tails ⟨p, hp⟩).get j := by
          rw [List.get_eq_getElem]
          simp [wrtgHypergraph, hnil]
        hnone ▸ HyperpathTree.source (H := wrtgHypergraph G) (X := {none}) (Set.mem_singleton none)
      else
        have hj : j.1 < p.rhs.yieldN.length := by
          have := j.2
          simpa [wrtgHypergraph, hnil] using this
        have hsome : some (p.rhs.yieldN.get ⟨j.1, hj⟩) =
            ((wrtgHypergraph G).tails ⟨p, hp⟩).get j := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          simp [wrtgHypergraph, hnil]
        hsome ▸ derivTreeToHyperpath G (ch ⟨j.1, hj⟩)

private theorem hyperpathTree_wrtg_none_eq (G : WeightedRTG T N)
    (p : HyperpathTree (wrtgHypergraph G) {none} none) :
    p = .source (Set.mem_singleton none) := by
  cases p with
  | source hv => rfl

/-- Convert a hyperpath-tree $\omega \leadsto_H A$ in `wrtgHypergraph G` back to `DerivTree G A`. -/
def hyperpathToDerivTree (G : WeightedRTG T N) :
    ∀ {v : Option N}, HyperpathTree (wrtgHypergraph G) {none} v →
      ∀ (A : N), v = some A → DerivTree G A
  | _, .source hv, A, hEq =>
    False.elim (by
      rw [Set.mem_singleton_iff] at hv
      rw [hv] at hEq
      simp at hEq)
  | _, .edge e ch, A, hEq =>
    have hA : e.1.lhs = A := Option.some.inj hEq
    hA ▸ .mk e.1 e.2 fun j ↦
      have hne : e.1.rhs.yieldN ≠ [] := by
        intro hnil
        have := j.2
        simp [hnil] at this
      have hj : j.1 < ((wrtgHypergraph G).tails e).length := by
        simpa [wrtgHypergraph, hne] using j.2
      have hget : ((wrtgHypergraph G).tails e).get ⟨j.1, hj⟩ = some (e.1.rhs.yieldN.get j) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [wrtgHypergraph, hne]
      hyperpathToDerivTree G (ch ⟨j.1, hj⟩) (e.1.rhs.yieldN.get j) hget

private theorem hyperpathToDerivTree_cast (G : WeightedRTG T N) {u v : Option N} (h : u = v)
    (p : HyperpathTree (wrtgHypergraph G) {none} u) (A : N) (hv : v = some A) :
    hyperpathToDerivTree G (h ▸ p) A hv = hyperpathToDerivTree G p A (h.trans hv) := by
  subst h
  rfl

private theorem hyperpathToDerivTree_toHyperpath (G : WeightedRTG T N) {A : N}
    (d : DerivTree G A) :
    hyperpathToDerivTree G (derivTreeToHyperpath G d) A rfl = d := by
  induction d with
  | mk p hp ch ih =>
    simp only [derivTreeToHyperpath, hyperpathToDerivTree]
    congr 1
    funext j
    have hne : p.rhs.yieldN ≠ [] := by
      intro hnil; have := j.2; simp [hnil] at this
    simp only [hne, ↓reduceDIte]
    rw [hyperpathToDerivTree_cast]
    exact ih j

private theorem derivTreeToHyperpath_toDerivTree (G : WeightedRTG T N)
    {v : Option N} (p : HyperpathTree (wrtgHypergraph G) {none} v) (A : N) (hv : v = some A) :
    derivTreeToHyperpath G (hyperpathToDerivTree G p A hv) = hv ▸ p := by
  induction p generalizing A with
  | source hmem =>
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem] at hv
    simp at hv
  | edge e ch ih =>
    have hA : e.1.lhs = A := Option.some.inj hv
    subst hA
    simp only [hyperpathToDerivTree, derivTreeToHyperpath]
    congr 1
    funext j
    by_cases hnil : e.1.rhs.yieldN = []
    · simp only [hnil, ↓reduceDIte]
      have hnone : none = ((wrtgHypergraph G).tails e).get j := by
        rw [List.get_eq_getElem]
        simp [wrtgHypergraph, hnil]
      have hinv : ∀ {a b : Option N} (h₁ : a = b)
          (q₁ : HyperpathTree (wrtgHypergraph G) {none} b)
          (q₂ : HyperpathTree (wrtgHypergraph G) {none} a),
          h₁.symm ▸ q₁ = q₂ → h₁ ▸ q₂ = q₁ := by
        intro _ _ h₁ _ _ hq; subst h₁; exact hq.symm
      exact hinv hnone (ch j) (.source (Set.mem_singleton none))
        (hyperpathTree_wrtg_none_eq G _)
    · simp only [hnil, ↓reduceDIte]
      have hj : j.1 < e.1.rhs.yieldN.length := by
        have := j.2
        simpa [wrtgHypergraph, hnil] using this
      have hget : ((wrtgHypergraph G).tails e).get j = some (e.1.rhs.yieldN.get ⟨j.1, hj⟩) := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp [wrtgHypergraph, hnil]
      rw [ih j (e.1.rhs.yieldN.get ⟨j.1, hj⟩) hget]
      have htrans : ∀ {a b : Option N} (h₁ : a = b) (h₂ : b = a)
          (q : HyperpathTree (wrtgHypergraph G) {none} a), h₂ ▸ (h₁ ▸ q) = q := by
        intro _ _ h₁ _ _; subst h₁; rfl
      exact htrans _ _ (ch j)

/-- **wRTG-to-Hypergraph Equivalence Theorem (`main.tex:432-440`)**: the hyperpath-trees
$\omega \leadsto_H A$ in `wrtgHypergraph G` are in exact bijection with the derivation trees of
`G` rooted at `A`. -/
def wrtgHypergraphEquivDerivTree (G : WeightedRTG T N) (A : N) :
    HyperpathTree (wrtgHypergraph G) {none} (some A) ≃ DerivTree G A where
  toFun p := hyperpathToDerivTree G p A rfl
  invFun d := derivTreeToHyperpath G d
  left_inv p := derivTreeToHyperpath_toDerivTree G p A rfl
  right_inv d := hyperpathToDerivTree_toHyperpath G d

private theorem neg_log_list_prod : ∀ l : List ℝ, (∀ r ∈ l, 0 < r) →
    -Real.log l.prod = (l.map fun r ↦ -Real.log r).sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx : 0 < x := h x (List.mem_cons_self ..)
    have hxs : ∀ r ∈ xs, 0 < r := fun r hr ↦ h r (List.mem_cons_of_mem _ hr)
    have hprod_pos : 0 < xs.prod := by
      clear hx h
      induction xs with
      | nil => simp
      | cons a as ih =>
        rw [List.prod_cons]
        exact mul_pos (hxs a (List.mem_cons_self ..))
          (ih fun r hr ↦ hxs r (List.mem_cons_of_mem _ hr))
    rw [List.prod_cons, Real.log_mul (ne_of_gt hx) (ne_of_gt hprod_pos), neg_add, List.map_cons,
      List.sum_cons, neg_log_list_prod xs hxs]

/-- **wRTG-to-Hypergraph Cost Identity (`main.tex:436-440`)**: with edge length $l_e = -\ln w$
and initial sink cost $0$, the additive cost of every hyperpath-tree $p : \omega \leadsto_H A$
equals $-\ln(\mathrm{weight}(d))$ for the corresponding derivation tree $d$ (note that
`main.tex:437` inadvertently omitted the minus sign in prose after defining $l_e = -\ln w$ on
line 436). -/
theorem wrtgHypergraph_cost_eq_neg_log_weight (G : WeightedRTG T N) (A : N)
    (p : HyperpathTree (wrtgHypergraph G) {none} (some A)) :
    p.additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) =
      -Real.log (wrtgHypergraphEquivDerivTree G A p).weight := by
  have hinv : ∀ {B : N} (d : DerivTree G B),
      (derivTreeToHyperpath G d).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) =
        -Real.log d.weight := by
    intro B d
    induction d with
    | mk prod hprod ch ih =>
      let childTree : ∀ j : Fin ((wrtgHypergraph G).tails ⟨prod, hprod⟩).length,
          HyperpathTree (wrtgHypergraph G) {none}
            (((wrtgHypergraph G).tails ⟨prod, hprod⟩).get j) := fun j ↦
        if hnil : prod.rhs.yieldN = [] then
          have hnone : none = ((wrtgHypergraph G).tails ⟨prod, hprod⟩).get j := by
            rw [List.get_eq_getElem]
            simp [wrtgHypergraph, hnil]
          hnone ▸ HyperpathTree.source (H := wrtgHypergraph G) (X := {none})
            (Set.mem_singleton none)
        else
          have hj : j.1 < prod.rhs.yieldN.length := by
            have := j.2
            simpa [wrtgHypergraph, hnil] using this
          have hsome : some (prod.rhs.yieldN.get ⟨j.1, hj⟩) =
              ((wrtgHypergraph G).tails ⟨prod, hprod⟩).get j := by
            rw [List.get_eq_getElem, List.get_eq_getElem]
            simp [wrtgHypergraph, hnil]
          hsome ▸ derivTreeToHyperpath G (ch ⟨j.1, hj⟩)
      have hedge :
          (derivTreeToHyperpath G (DerivTree.mk prod hprod ch)).additiveCost
              (wrtgEdgeLength G) (fun _ ↦ 0) =
            wrtgEdgeLength G ⟨prod, hprod⟩ +
              ∑ j : Fin ((wrtgHypergraph G).tails ⟨prod, hprod⟩).length,
                (childTree j).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) :=
        HyperpathTree.additiveCost_edge (wrtgEdgeLength G) (fun _ ↦ 0) ⟨prod, hprod⟩ childTree
      rw [hedge, DerivTree.weight_mk, wrtgEdgeLength]
      have hprod_pos :
          0 < ((List.finRange prod.rhs.yieldN.length).map fun j ↦ (ch j).weight).prod := by
        have hpos :
            ∀ r ∈ (List.finRange prod.rhs.yieldN.length).map fun j ↦ (ch j).weight, 0 < r := by
          intro r hr
          rw [List.mem_map] at hr
          rcases hr with ⟨j, _, rfl⟩
          exact (ch j).weight_pos
        generalize ((List.finRange prod.rhs.yieldN.length).map fun j ↦ (ch j).weight) = l at hpos ⊢
        induction l with
        | nil => simp
        | cons a as ihl =>
          rw [List.prod_cons]
          exact mul_pos (hpos a (List.mem_cons_self ..))
            (ihl fun r hr ↦ hpos r (List.mem_cons_of_mem _ hr))
      rw [Real.log_mul (ne_of_gt prod.weight_pos) (ne_of_gt hprod_pos), neg_add]
      congr 1
      by_cases hnil : prod.rhs.yieldN = []
      · have hsum0 :
            ∑ j : Fin ((wrtgHypergraph G).tails ⟨prod, hprod⟩).length,
              (childTree j).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp only [childTree, hnil, ↓reduceDIte]
          have hcast : ∀ {a b : Option N} (hab : a = b)
              (q : HyperpathTree (wrtgHypergraph G) {none} a),
              (hab ▸ q).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) =
                q.additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) := by
            intro _ _ hab _; subst hab; rfl
          rw [hcast]
          rfl
        rw [hsum0]
        have hlen0 : prod.rhs.yieldN.length = 0 := by simp [hnil]
        have hfin0 : List.finRange prod.rhs.yieldN.length = [] := by rw [hlen0]; rfl
        simp [hfin0]
      · have hlen : ((wrtgHypergraph G).tails ⟨prod, hprod⟩).length = prod.rhs.yieldN.length := by
          simp [wrtgHypergraph, hnil]
        rw [neg_log_list_prod]
        · rw [List.map_map, ← Fin.sum_univ_def]
          refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
          intro j
          simp only [childTree, hnil, ↓reduceDIte, Function.comp_apply]
          have hcast : ∀ {a b : Option N} (hab : a = b)
              (q : HyperpathTree (wrtgHypergraph G) {none} a),
              (hab ▸ q).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) =
                q.additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) := by
            intro _ _ hab _; subst hab; rfl
          rw [hcast]
          exact ih ⟨j.1, hlen ▸ j.2⟩
        · intro r hr
          rw [List.mem_map] at hr
          rcases hr with ⟨j, _, rfl⟩
          exact (ch j).weight_pos
  have h1 := hinv (wrtgHypergraphEquivDerivTree G A p)
  have h2 : derivTreeToHyperpath G (wrtgHypergraphEquivDerivTree G A p) = p :=
    (wrtgHypergraphEquivDerivTree G A).left_inv p
  rwa [h2] at h1

end WRTGEquivalence

/-! ### Bridge to Mathlib `ContextFreeGrammar` (`main.tex:114, 560-564`) -/

section CFGBridge

/-- The ordered multi-hypergraph associated to a Mathlib `ContextFreeGrammar`, using the sink-`ω`
encoding of `main.tex:560-564`. -/
def cfgHypergraph {T : Type u} (g : ContextFreeGrammar T) :
    OrderedHypergraph (Option g.NT) { r : ContextFreeRule T g.NT // r ∈ g.rules } where
  head r := some r.1.input
  tails r :=
    let nts := r.1.output.filterMap fun s ↦
      match s with | .terminal _ => none | .nonterminal A => some A
    if nts = [] then [none] else nts.map some

/-- Every hyperarc in `cfgHypergraph g` has nonempty tails. -/
theorem cfgHypergraph_hasNonemptyTails {T : Type u} (g : ContextFreeGrammar T) :
    (cfgHypergraph g).HasNonemptyTails := by
  intro r
  simp only [cfgHypergraph]
  split_ifs with h
  · exact List.cons_ne_nil _ _
  · intro hnil
    exact h (List.map_eq_nil_iff.mp hnil)

private theorem derives_terminal_of_forall_mem {T : Type u} (g : ContextFreeGrammar T)
    (u : List (Symbol T g.NT))
    (h : ∀ A, Symbol.nonterminal A ∈ u →
      ∃ w : List T, g.Derives [.nonterminal A] (w.map Symbol.terminal)) :
    ∃ w : List T, g.Derives u (w.map Symbol.terminal) := by
  induction u with
  | nil => exact ⟨[], ContextFreeGrammar.Derives.refl []⟩
  | cons s rest ih =>
    rcases ih (fun A hA ↦ h A (List.mem_cons_of_mem _ hA)) with ⟨w₂, hw₂⟩
    cases s with
    | terminal a =>
      refine ⟨a :: w₂, ?_⟩
      simpa using hw₂.append_left [Symbol.terminal a]
    | nonterminal A =>
      rcases h A (List.mem_cons_self ..) with ⟨w₁, hw₁⟩
      refine ⟨w₁ ++ w₂, ?_⟩
      rw [List.map_append]
      exact (hw₁.append_right rest).trans (hw₂.append_left (w₁.map Symbol.terminal))

private theorem hyperpath_of_cfg_derives {T : Type u} (g : ContextFreeGrammar T) :
    ∀ {u v : List (Symbol T g.NT)}, g.Derives u v →
      (∀ A, Symbol.nonterminal A ∈ v → Hyperpath (cfgHypergraph g) {none} (some A)) →
      ∀ A, Symbol.nonterminal A ∈ u → Hyperpath (cfgHypergraph g) {none} (some A) := by
  intro u v hder
  induction hder with
  | refl => intro hv A hA; exact hv A hA
  | tail _ hprod ih =>
    intro hv A hA
    apply ih _ A hA
    intro B hB
    rcases hprod with ⟨r, hr, hrew⟩
    rcases ContextFreeRule.rewrites_iff.mp hrew with ⟨p, q, hu_eq, hv_eq⟩
    rw [hu_eq] at hB
    simp only [List.mem_append, List.mem_singleton] at hB
    rcases hB with (hp | hnt) | hq
    · exact hv B (by rw [hv_eq]; simp [hp])
    · cases hnt
      have htails : ∀ t ∈ (cfgHypergraph g).tails ⟨r, hr⟩,
          Hyperpath (cfgHypergraph g) {none} t := by
        intro t ht
        simp only [cfgHypergraph] at ht
        split_ifs at ht with hnil
        · rw [List.mem_singleton] at ht
          rw [ht]
          exact .base (Set.mem_singleton none)
        · rw [List.mem_map] at ht
          rcases ht with ⟨C, hC, rfl⟩
          rw [List.mem_filterMap] at hC
          rcases hC with ⟨sym, hsym_mem, hsym_eq⟩
          cases sym with
          | terminal _ => simp at hsym_eq
          | nonterminal D =>
            simp only [Option.some.injEq] at hsym_eq
            subst hsym_eq
            exact hv D (by rw [hv_eq]; simp [hsym_mem])
      exact Hyperpath.step (H := cfgHypergraph g) ⟨r, hr⟩ htails
    · exact hv B (by rw [hv_eq]; simp [hq])

/-- **CFG Reachability Equivalence (`main.tex:114, 560-564`)**: a nonterminal `A` of a Mathlib
`ContextFreeGrammar g` is hyperpath-reachable from the sink `ω` in `cfgHypergraph g` iff `A`
derives some terminal string in `g`. -/
theorem hyperpath_cfgHypergraph_iff_exists_derives {T : Type u} (g : ContextFreeGrammar T)
    (A : g.NT) :
    Hyperpath (cfgHypergraph g) {none} (some A) ↔
      ∃ w : List T, g.Derives [.nonterminal A] (w.map Symbol.terminal) := by
  constructor
  · intro hp
    have aux : ∀ v, Hyperpath (cfgHypergraph g) {none} v →
        ∀ B, v = some B → ∃ w : List T, g.Derives [.nonterminal B] (w.map Symbol.terminal) := by
      intro v h
      induction h with
      | base hmem =>
        intro B hv
        rw [Set.mem_singleton_iff] at hmem
        rw [hmem] at hv
        simp at hv
      | step r _ ih =>
        intro B hv
        have hB : r.1.input = B := Option.some.inj hv
        subst hB
        have h1 : g.Produces [.nonterminal r.1.input] r.1.output :=
          ⟨r.1, r.2, ContextFreeRule.Rewrites.input_output⟩
        rcases derives_terminal_of_forall_mem g r.1.output (fun C hC ↦ by
          have hmem_fm : C ∈ r.1.output.filterMap (fun s ↦
              match s with | .terminal _ => none | .nonterminal D => some D) := by
            rw [List.mem_filterMap]
            exact ⟨.nonterminal C, hC, rfl⟩
          have hne : (r.1.output.filterMap fun s ↦
              match s with | .terminal _ => none | .nonterminal D => some D) ≠ [] :=
            List.ne_nil_of_mem hmem_fm
          have ht : some C ∈ (cfgHypergraph g).tails r := by
            simp only [cfgHypergraph, hne, ↓reduceIte, List.mem_map]
            exact ⟨C, hmem_fm, rfl⟩
          exact ih (some C) ht C rfl) with ⟨w, hw⟩
        exact ⟨w, h1.trans_derives hw⟩
    exact aux (some A) hp A rfl
  · rintro ⟨w, hw⟩
    apply hyperpath_of_cfg_derives g hw _ A (List.mem_singleton.mpr rfl)
    intro B hB
    rw [List.mem_map] at hB
    rcases hB with ⟨a, _, ha⟩
    simp at ha

/-- Non-emptiness of `g.language` is equivalent to hyperpath reachability of `g.initial` from the
sink `ω` in `cfgHypergraph g`. -/
theorem hyperpath_cfgHypergraph_initial_iff {T : Type u} (g : ContextFreeGrammar T) :
    Hyperpath (cfgHypergraph g) {none} (some g.initial) ↔
      (g.language : Set (List T)).Nonempty := by
  rw [hyperpath_cfgHypergraph_iff_exists_derives]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (g.mem_language_iff w).mpr hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (g.mem_language_iff w).mp hw⟩

end CFGBridge

end Papers.arxiv_1502_02328
