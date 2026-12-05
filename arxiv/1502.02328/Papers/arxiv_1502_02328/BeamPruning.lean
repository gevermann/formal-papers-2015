module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_1502_02328.ViterbiOutside

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card

/-!
# Inside-Outside Utility Decomposition and Beam Pruning (Algorithm 5)

This module formalizes the inside-outside utility decomposition and Algorithm 5
(`algo_prune_relatively_useless`, `main.tex`, lines 708–741 and
822–874, `arXiv:1502.02328`) of Jonathan Graehl's *Context-free Algorithms*:

- **Inside-Outside Decomposition & Utility Theorems (`main.tex:708-736, 849-851`)**:
  - `vertexUtility` ($\gamma[v] = \beta[v] + \alpha[v]$) and `edgeUtility`
    ($\gamma[e] = \alpha[h_e] + l_e + \sum_j \beta[t_{e,j}]$).
  - Reconstitution (`exists_tree_of_outsidePath`) and decomposition
    (`exists_outsidePath_of_usesVertex`, `exists_outsidePath_of_usesEdge`).
  - Exact minimum-cost characterizations (`vertexUtility_eq_iInf_cost`,
    `edgeUtility_eq_iInf_cost`), explicit witnessing trees (`exists_optimal_tree_using_vertex`,
    `exists_optimal_tree_using_edge`), and shortest-tree vertex characterization
    (`vertexUtility_eq_insideCost_iff`).
- **Algorithm 5 (`Prune` relatively-useless vertices and hyperarcs, `main.tex:822-874`)**:
  - `beamPruneVertices`, `beamPruneEdges`, equivalence with verbatim
    $\gamma[x] \le \beta[y] + \delta$ when $X \leadsto_H y$ (`mem_beamPruneVertices_iff_of_lt_top`,
    `mem_beamPruneEdges_iff_of_lt_top`), closedness (`beamPrune_isClosedSub`), preservation of
    all near-shortest hyperpath-trees of cost $\le \beta[y] + \delta$
    (`beamPrune_preserves_nearShortest`), unique minimality (`beamPrune_minimal`), and
    end-to-end executable pipeline (`pruneRelativelyUseless`, `pruneRelativelyUseless_endToEnd`)
    connecting Algorithms 2, 4, and 5 with exact linear pass complexity $O(t)$.
-/

public section

namespace Papers.arxiv_1502_02328

open scoped ENNReal NNReal

universe u v

/-! ### Inside-Outside Utility Decomposition (`main.tex:708-736, 849-851`) -/

section InsideOutsideDecomposition

variable {V : Type u} {E : Type v}

private theorem coe_finset_sum_nnreal'' {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Vertex utility $\gamma[v] = \beta[v] + \alpha[v]$ (`main.tex:730-732, 863`). -/
@[expose]
noncomputable def vertexUtility (beta alpha : V → ℝ≥0∞) (v : V) : ℝ≥0∞ :=
  beta v + alpha v

/-- Expansion of `vertexUtility` as inside cost plus outside cost. -/
theorem vertexUtility_eq_add (beta alpha : V → ℝ≥0∞) (v : V) :
    vertexUtility beta alpha v = beta v + alpha v := rfl

/-- Hyperarc utility $\gamma[e] = \alpha[h_e] + l_e + \sum_{j} \beta[t_{e,j}]$
(`main.tex:732-733, 866`). -/
@[expose]
noncomputable def edgeUtility (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta alpha : V → ℝ≥0∞) (e : E) : ℝ≥0∞ :=
  alpha (H.head e) + (length e : ℝ≥0∞) +
    ∑ j : Fin (H.tails e).length, beta ((H.tails e).get j)

/-- Reconstitute a full hyperpath-tree $t : X \leadsto_H y$ by plugging an inside subtree
`p : HyperpathTree H X v` into a finite-weight outside path `q : OutsidePath H y v` and completing
all omitted siblings with optimal inside hyperpath-trees (`main.tex:708-715`). -/
theorem exists_tree_of_outsidePath [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0)
    {y v : V} (q : OutsidePath H y v)
    (hq : q.weight length (insideCost H (additiveCostFn H length) X initCost) < ⊤)
    (p : HyperpathTree H X v) :
    ∃ t : HyperpathTree H X y,
      (∀ w, p.UsesVertex w → t.UsesVertex w) ∧
      (∀ e₀, p.UsesEdge e₀ → t.UsesEdge e₀) ∧
      ((t.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
        ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) +
          q.weight length (insideCost H (additiveCostFn H length) X initCost) := by
  classical
  set beta := insideCost H (additiveCostFn H length) X initCost
  revert hq p
  induction q with
  | nil =>
    intro p _
    exact ⟨p, fun _ h ↦ h, fun _ h ↦ h, by simp⟩
  | @step u q' e he j ih =>
    intro p hq
    rw [OutsidePath.weight_step, ENNReal.add_lt_top] at hq
    have hsib_lt : ∀ i ∈ Finset.univ.erase j, beta ((H.tails e).get i) < ⊤ := by
      intro i hi
      have hsum_lt : ∑ k ∈ Finset.univ.erase j, beta ((H.tails e).get k) < ⊤ :=
        (ENNReal.add_lt_top.mp hq.2).2
      exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun k ↦ beta ((H.tails e).get k)) (fun _ _ ↦ zero_le) hi)
        hsum_lt
    have hsib_opt : ∀ i : Fin (H.tails e).length, i ≠ j →
        ∃ s : HyperpathTree H X ((H.tails e).get i),
          ((s.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) = beta ((H.tails e).get i) := by
      intro i hij
      have hreach : Hyperpath H X ((H.tails e).get i) :=
        (insideCost_lt_top_iff H (additiveCostFn H length) X initCost _).mp
          (hsib_lt i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
      rcases exists_optimal_hyperpathTree H hne (additiveCostFn H length)
          (isSuperior_additiveCostFn H length) X initCost hreach with ⟨s, hs⟩
      exact ⟨s, by rw [additiveCost_eq_costGen_additiveCostFn]; exact hs⟩
    let ch : ∀ i : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get i) :=
      fun i ↦ if hij : i = j then hij ▸ p else (hsib_opt i hij).choose
    let eTree : HyperpathTree H X u := he ▸ HyperpathTree.edge e ch
    have heTree_cost : ((eTree.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
        ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) + costExcept H length beta e j := by
      rw [HyperpathTree.additiveCost_cast, HyperpathTree.additiveCost_edge,
        ENNReal.coe_add, coe_finset_sum_nnreal'',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hch_j : ((ch j).additiveCost length initCost : ℝ≥0) =
          p.additiveCost length initCost := by
        simp [ch]
      have hch_other : ∑ i ∈ Finset.univ.erase j,
          (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
          ∑ i ∈ Finset.univ.erase j, beta ((H.tails e).get i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [ch, hij, ↓reduceDIte]
        exact (hsib_opt i hij).choose_spec
      rw [hch_j, hch_other, costExcept_eq_add_sum]
      ac_rfl
    rcases ih eTree hq.1 with ⟨t, htV, htE, ht_cost⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · intro w hw
      refine htV w ?_
      rw [HyperpathTree.usesVertex_cast_iff, HyperpathTree.usesVertex_edge_iff]
      refine Or.inr ⟨j, ?_⟩
      simpa [ch] using hw
    · intro e₀ he₀
      refine htE e₀ ?_
      rw [HyperpathTree.usesEdge_cast_iff, HyperpathTree.usesEdge_edge_iff]
      refine Or.inr ⟨j, ?_⟩
      simpa [ch] using he₀
    · rw [ht_cost, heTree_cost, OutsidePath.weight_step]
      ac_rfl

/-- Decompose any hyperpath-tree $t : X \leadsto_H y$ using vertex `v` into an outside path
`q : OutsidePath H y v` satisfying $\beta[v] + w(q) \le c(t)$ (`main.tex:708-715`). -/
theorem exists_outsidePath_of_usesVertex
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0)
    {y v : V} (t : HyperpathTree H X y) (hv : t.UsesVertex v) :
    ∃ q : OutsidePath H y v,
      insideCost H (additiveCostFn H length) X initCost v +
        q.weight length (insideCost H (additiveCostFn H length) X initCost) ≤
        ((t.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  induction t with
  | @source u hu =>
    rw [HyperpathTree.usesVertex_source_iff] at hv
    subst hv
    refine ⟨.nil, ?_⟩
    simpa [HyperpathTree.additiveCost_source] using
      insideCost_le_init H (additiveCostFn H length) X initCost hu
  | edge e ch ih =>
    rw [HyperpathTree.usesVertex_edge_iff] at hv
    rcases hv with rfl | ⟨j, hj⟩
    · refine ⟨.nil, ?_⟩
      rw [OutsidePath.weight_nil, add_zero, additiveCost_eq_costGen_additiveCostFn]
      exact insideCost_le_costGen H (additiveCostFn H length) X initCost (.edge e ch)
    · rcases ih j hj with ⟨q', hq'⟩
      refine ⟨(OutsidePath.nil.step e rfl j).trans q', ?_⟩
      rw [OutsidePath.weight_trans, OutsidePath.weight_step, OutsidePath.weight_nil, zero_add,
        HyperpathTree.additiveCost_edge, ENNReal.coe_add, coe_finset_sum_nnreal'',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), costExcept_eq_add_sum]
      have hsib : ∑ i ∈ Finset.univ.erase j, beta ((H.tails e).get i) ≤
          ∑ i ∈ Finset.univ.erase j, (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [additiveCost_eq_costGen_additiveCostFn]
          exact insideCost_le_costGen H (additiveCostFn H length) X initCost (ch i)
      calc beta v + ((length e : ℝ≥0∞) + ∑ i ∈ Finset.univ.erase j, beta ((H.tails e).get i) +
              q'.weight length beta)
          = (length e : ℝ≥0∞) + (beta v + q'.weight length beta) +
              ∑ i ∈ Finset.univ.erase j, beta ((H.tails e).get i) := by ac_rfl
        _ ≤ (length e : ℝ≥0∞) + (((ch j).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) +
              ∑ i ∈ Finset.univ.erase j, (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) :=
            add_le_add (add_le_add le_rfl hq') hsib
        _ = (length e : ℝ≥0∞) + ((((ch j).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) +
              ∑ i ∈ Finset.univ.erase j, (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞)) := by
            ac_rfl

/-- Decompose any hyperpath-tree $t : X \leadsto_H y$ using hyperarc `e` into an outside path
`q : OutsidePath H y (H.head e)` satisfying
$w(q) + l_e + \sum_j \beta[t_{e,j}] \le c(t)$ (`main.tex:732-733`). -/
theorem exists_outsidePath_of_usesEdge
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0)
    {y : V} (t : HyperpathTree H X y) {e : E} (he : t.UsesEdge e) :
    ∃ q : OutsidePath H y (H.head e),
      q.weight length (insideCost H (additiveCostFn H length) X initCost) +
        (length e : ℝ≥0∞) +
        ∑ j : Fin (H.tails e).length,
          insideCost H (additiveCostFn H length) X initCost ((H.tails e).get j) ≤
        ((t.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  induction t with
  | source _ =>
    rw [HyperpathTree.usesEdge_source_iff] at he
    exact he.elim
  | edge e₀ ch ih =>
    rw [HyperpathTree.usesEdge_edge_iff] at he
    rcases he with rfl | ⟨j, hj⟩
    · refine ⟨.nil, ?_⟩
      rw [OutsidePath.weight_nil, zero_add, HyperpathTree.additiveCost_edge,
        ENNReal.coe_add, coe_finset_sum_nnreal'']
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ by
        rw [additiveCost_eq_costGen_additiveCostFn]
        exact insideCost_le_costGen H (additiveCostFn H length) X initCost (ch i))
    · rcases ih j hj with ⟨q', hq'⟩
      refine ⟨(OutsidePath.nil.step e₀ rfl j).trans q', ?_⟩
      rw [OutsidePath.weight_trans, OutsidePath.weight_step, OutsidePath.weight_nil, zero_add,
        HyperpathTree.additiveCost_edge, ENNReal.coe_add, coe_finset_sum_nnreal'',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), costExcept_eq_add_sum]
      have hsib : ∑ i ∈ Finset.univ.erase j, beta ((H.tails e₀).get i) ≤
          ∑ i ∈ Finset.univ.erase j, (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [additiveCost_eq_costGen_additiveCostFn]
          exact insideCost_le_costGen H (additiveCostFn H length) X initCost (ch i)
      calc (length e₀ : ℝ≥0∞) + ∑ i ∈ Finset.univ.erase j, beta ((H.tails e₀).get i) +
              q'.weight length beta + (length e : ℝ≥0∞) +
              ∑ i : Fin (H.tails e).length, beta ((H.tails e).get i)
          = (length e₀ : ℝ≥0∞) +
              (q'.weight length beta + (length e : ℝ≥0∞) +
                ∑ i : Fin (H.tails e).length, beta ((H.tails e).get i)) +
              ∑ i ∈ Finset.univ.erase j, beta ((H.tails e₀).get i) := by ac_rfl
        _ ≤ (length e₀ : ℝ≥0∞) + (((ch j).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) +
              ∑ i ∈ Finset.univ.erase j, (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) :=
            add_le_add (add_le_add le_rfl hq') hsib
        _ = (length e₀ : ℝ≥0∞) + ((((ch j).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) +
              ∑ i ∈ Finset.univ.erase j, (((ch i).additiveCost length initCost : ℝ≥0) : ℝ≥0∞)) := by
            ac_rfl

/-- **Attainment of Vertex Utility (`main.tex:730-732`)**: whenever
$\gamma[v] = \beta[v] + \alpha[v] < \infty$, there exists a hyperpath-tree $p : X \leadsto_H y$
using vertex `v` with exact cost $\gamma[v]$. -/
theorem exists_optimal_tree_using_vertex [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y v : V)
    (hfin : vertexUtility (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) v < ⊤) :
    ∃ p : HyperpathTree H X y,
      p.UsesVertex v ∧
      ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
        vertexUtility (insideCost H (additiveCostFn H length) X initCost)
          (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) v := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  rcases ENNReal.add_lt_top.mp hfin with ⟨hb_lt, ha_lt⟩
  have hv_reach : Hyperpath H X v :=
    (insideCost_lt_top_iff H (additiveCostFn H length) X initCost v).mp hb_lt
  rcases exists_optimal_hyperpathTree H hne (additiveCostFn H length)
      (isSuperior_additiveCostFn H length) X initCost hv_reach with ⟨p_in, hp_in⟩
  rcases exists_optimal_outsidePath H length beta ha_lt with ⟨q_out, hq_out⟩
  have hq_lt : q_out.weight length beta < ⊤ := hq_out.symm ▸ ha_lt
  rcases exists_tree_of_outsidePath H hne length X initCost q_out hq_lt p_in with
    ⟨t, htV, _, ht_cost⟩
  refine ⟨t, htV v p_in.usesVertex_root, ?_⟩
  rw [ht_cost, hq_out, additiveCost_eq_costGen_additiveCostFn, hp_in]
  rfl

/-- **Inside-Outside Vertex Utility Theorem (`main.tex:730-732, 849-851`)**:
$\gamma[v] = \beta[v] + \alpha[v]$ equals the exact minimum cost over all hyperpath-trees
$p : X \leadsto_H y$ that use vertex `v` (or $\infty$ if none exists). -/
theorem vertexUtility_eq_iInf_cost [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y v : V) :
    vertexUtility (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) v =
      ⨅ (p : HyperpathTree H X y) (_ : p.UsesVertex v),
        ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  apply le_antisymm
  · refine le_iInf fun p ↦ le_iInf fun hpv ↦ ?_
    rcases exists_outsidePath_of_usesVertex H length X initCost p hpv with ⟨q, hq⟩
    exact le_trans (add_le_add le_rfl (outsideCost_le_weight H length beta q)) hq
  · by_cases hfin : vertexUtility beta alpha v < ⊤
    · rcases exists_optimal_tree_using_vertex H hne length X initCost y v hfin with
        ⟨p, hpv, hpcost⟩
      rw [← hpcost]
      exact iInf₂_le p hpv
    · have htop : vertexUtility beta alpha v = ⊤ := by rwa [not_lt_top_iff] at hfin
      rw [htop]
      exact le_top

/-- **Attainment of Hyperarc Utility (`main.tex:732-733`)**: whenever $\gamma[e] < \infty$, there
exists a hyperpath-tree $p : X \leadsto_H y$ using hyperarc `e` with exact cost $\gamma[e]$. -/
theorem exists_optimal_tree_using_edge [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y : V) (e : E)
    (hfin : edgeUtility H length (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) e < ⊤) :
    ∃ p : HyperpathTree H X y,
      p.UsesEdge e ∧
      ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
        edgeUtility H length (insideCost H (additiveCostFn H length) X initCost)
          (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) e := by
  classical
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  rcases ENNReal.add_lt_top.mp hfin with ⟨hal_lt, hsum_lt⟩
  have ha_lt : alpha (H.head e) < ⊤ := (ENNReal.add_lt_top.mp hal_lt).1
  have hch_opt : ∀ j : Fin (H.tails e).length,
      ∃ s : HyperpathTree H X ((H.tails e).get j),
        ((s.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) = beta ((H.tails e).get j) := by
    intro j
    have hj_lt : beta ((H.tails e).get j) < ⊤ :=
      lt_of_le_of_lt
        (Finset.single_le_sum (f := fun k ↦ beta ((H.tails e).get k))
          (fun _ _ ↦ zero_le) (Finset.mem_univ j))
        hsum_lt
    have hreach : Hyperpath H X ((H.tails e).get j) :=
      (insideCost_lt_top_iff H (additiveCostFn H length) X initCost _).mp hj_lt
    rcases exists_optimal_hyperpathTree H hne (additiveCostFn H length)
        (isSuperior_additiveCostFn H length) X initCost hreach with ⟨s, hs⟩
    exact ⟨s, by rw [additiveCost_eq_costGen_additiveCostFn]; exact hs⟩
  let ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j) :=
    fun j ↦ (hch_opt j).choose
  let eTree : HyperpathTree H X (H.head e) := .edge e ch
  rcases exists_optimal_outsidePath H length beta ha_lt with ⟨q_out, hq_out⟩
  have hq_lt : q_out.weight length beta < ⊤ := hq_out.symm ▸ ha_lt
  rcases exists_tree_of_outsidePath H hne length X initCost q_out hq_lt eTree with
    ⟨t, _, htE, ht_cost⟩
  refine ⟨t, htE e ((HyperpathTree.usesEdge_edge_iff e e ch).mpr (Or.inl rfl)), ?_⟩
  rw [ht_cost, hq_out, HyperpathTree.additiveCost_edge, ENNReal.coe_add, coe_finset_sum_nnreal'']
  have hsum_eq : ∑ j : Fin (H.tails e).length,
      (((ch j).additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
      ∑ j : Fin (H.tails e).length, beta ((H.tails e).get j) :=
    Finset.sum_congr rfl fun j _ ↦ (hch_opt j).choose_spec
  rw [hsum_eq, edgeUtility]
  dsimp only [alpha]
  ac_rfl

/-- **Inside-Outside Hyperarc Utility Theorem (`main.tex:732-733, 849-851`)**:
$\gamma[e] = \alpha[h_e] + l_e + \sum_j \beta[t_{e,j}]$ equals the exact minimum cost over all
hyperpath-trees $p : X \leadsto_H y$ that use hyperarc `e` (or $\infty$ if none exists). -/
theorem edgeUtility_eq_iInf_cost [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y : V) (e : E) :
    edgeUtility H length (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) e =
      ⨅ (p : HyperpathTree H X y) (_ : p.UsesEdge e),
        ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  apply le_antisymm
  · refine le_iInf fun p ↦ le_iInf fun hpe ↦ ?_
    rcases exists_outsidePath_of_usesEdge H length X initCost p hpe with ⟨q, hq⟩
    have hle : edgeUtility H length beta alpha e ≤
        q.weight length beta + (length e : ℝ≥0∞) +
          ∑ j : Fin (H.tails e).length, beta ((H.tails e).get j) :=
      add_le_add (add_le_add (outsideCost_le_weight H length beta q) le_rfl) le_rfl
    exact le_trans hle hq
  · by_cases hfin : edgeUtility H length beta alpha e < ⊤
    · rcases exists_optimal_tree_using_edge H hne length X initCost y e hfin with ⟨p, hpe, hpcost⟩
      rw [← hpcost]
      exact iInf₂_le p hpe
    · have htop : edgeUtility H length beta alpha e = ⊤ := by rwa [not_lt_top_iff] at hfin
      rw [htop]
      exact le_top

/-- Vertex utility is always at least $\beta[y]$ (`main.tex:730-736`; cf. `main.tex:778`). -/
theorem insideCost_le_vertexUtility [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y v : V) :
    insideCost H (additiveCostFn H length) X initCost y ≤
      vertexUtility (insideCost H (additiveCostFn H length) X initCost)
        (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) v := by
  rw [vertexUtility_eq_iInf_cost H hne length X initCost y v]
  refine le_iInf fun p ↦ le_iInf fun _ ↦ ?_
  rw [additiveCost_eq_costGen_additiveCostFn]
  exact insideCost_le_costGen H (additiveCostFn H length) X initCost p

/-- **Shortest-Tree Vertex Characterization**: when $X \leadsto_H y$, $\gamma[v] = \beta[y]$
(equivalently $\beta[v] + \alpha[v] = \beta[y]$) iff `v` lies on a minimum-cost hyperpath-tree
$X \leadsto_H y$ (`main.tex:708-715, 778`). -/
theorem vertexUtility_eq_insideCost_iff [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y v : V)
    (hy : Hyperpath H X y) :
    vertexUtility (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) v =
      insideCost H (additiveCostFn H length) X initCost y ↔
      ∃ p : HyperpathTree H X y, p.UsesVertex v ∧
        ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) =
          insideCost H (additiveCostFn H length) X initCost y := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  constructor
  · intro heq
    have hlt : vertexUtility beta alpha v < ⊤ := by
      rw [heq, insideCost_lt_top_iff]; exact hy
    rcases exists_optimal_tree_using_vertex H hne length X initCost y v hlt with ⟨p, hpv, hpcost⟩
    exact ⟨p, hpv, hpcost.trans heq⟩
  · rintro ⟨p, hpv, hpcost⟩
    apply le_antisymm
    · rw [vertexUtility_eq_iInf_cost H hne length X initCost y v, ← hpcost]
      exact iInf₂_le p hpv
    · exact insideCost_le_vertexUtility H hne length X initCost y v

end InsideOutsideDecomposition

/-! ### Algorithm 5: Pruning Relatively-Useless Vertices and Hyperarcs (`main.tex:822-874`) -/

section Algorithm5

variable {V : Type u} {E : Type v}

/-- Vertices retained by beam pruning with beam `δ : ℝ≥0` (`main.tex:861-870`): vertices with
finite utility $\gamma[v] \le \beta[y] + \delta$. (The finiteness guard agrees verbatim with
$\gamma[v] \le \beta[y] + \delta$ whenever $X \leadsto_H y$, and avoids retaining all vertices
when $\beta[y] = \infty$.) -/
@[expose]
def beamPruneVertices (beta alpha : V → ℝ≥0∞) (y : V) (δ : ℝ≥0) : Set V :=
  { v | vertexUtility beta alpha v < ⊤ ∧ vertexUtility beta alpha v ≤ beta y + (δ : ℝ≥0∞) }

/-- Membership characterization for `beamPruneVertices`. -/
theorem mem_beamPruneVertices_iff (beta alpha : V → ℝ≥0∞) (y : V) (δ : ℝ≥0) (v : V) :
    v ∈ beamPruneVertices beta alpha y δ ↔
      vertexUtility beta alpha v < ⊤ ∧ vertexUtility beta alpha v ≤ beta y + (δ : ℝ≥0∞) :=
  Iff.rfl

/-- Hyperarcs retained by beam pruning with beam `δ : ℝ≥0` (`main.tex:861-870`): hyperarcs with
finite utility $\gamma[e] \le \beta[y] + \delta$. -/
@[expose]
def beamPruneEdges (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta alpha : V → ℝ≥0∞) (y : V) (δ : ℝ≥0) : Set E :=
  { e | edgeUtility H length beta alpha e < ⊤ ∧
    edgeUtility H length beta alpha e ≤ beta y + (δ : ℝ≥0∞) }

/-- When `beta y < ⊤`, the finiteness guard in `beamPruneVertices` is redundant: membership is
verbatim $\gamma[v] \le \beta[y] + \delta$ (`main.tex:869`). -/
theorem mem_beamPruneVertices_iff_of_lt_top {beta alpha : V → ℝ≥0∞} {y : V} (hy : beta y < ⊤)
    (δ : ℝ≥0) (v : V) :
    v ∈ beamPruneVertices beta alpha y δ ↔ vertexUtility beta alpha v ≤ beta y + (δ : ℝ≥0∞) := by
  have hl : beta y + (δ : ℝ≥0∞) < ⊤ := ENNReal.add_lt_top.mpr ⟨hy, ENNReal.coe_lt_top⟩
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h hl, h⟩⟩

/-- When `beta y < ⊤`, the finiteness guard in `beamPruneEdges` is redundant: membership is
verbatim $\gamma[e] \le \beta[y] + \delta$ (`main.tex:869`). -/
theorem mem_beamPruneEdges_iff_of_lt_top {H : OrderedHypergraph V E} {length : E → ℝ≥0}
    {beta alpha : V → ℝ≥0∞} {y : V} (hy : beta y < ⊤) (δ : ℝ≥0) (e : E) :
    e ∈ beamPruneEdges H length beta alpha y δ ↔
      edgeUtility H length beta alpha e ≤ beta y + (δ : ℝ≥0∞) := by
  have hl : beta y + (δ : ℝ≥0∞) < ⊤ := ENNReal.add_lt_top.mpr ⟨hy, ENNReal.coe_lt_top⟩
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h hl, h⟩⟩

/-- **Subhypergraph Closedness of Beam Pruning (`main.tex:738-741, 822-874`)**: every retained
hyperarc has its head and all its tails among the retained vertices. -/
theorem beamPrune_isClosedSub [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y : V) (δ : ℝ≥0) :
    H.IsClosedSub
      (beamPruneVertices (insideCost H (additiveCostFn H length) X initCost)
        (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) y δ)
      (beamPruneEdges H length (insideCost H (additiveCostFn H length) X initCost)
        (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) y δ) := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  intro e ⟨he_lt, he_le⟩
  rcases exists_optimal_tree_using_edge H hne length X initCost y e he_lt with ⟨p, hpe, hpcost⟩
  have hv := p.usesVertex_of_usesEdge hpe
  have hmem : ∀ w : V, p.UsesVertex w → w ∈ beamPruneVertices beta alpha y δ := by
    intro w hw
    have hutil_le : vertexUtility beta alpha w ≤ edgeUtility H length beta alpha e := by
      rw [vertexUtility_eq_iInf_cost H hne length X initCost y w, ← hpcost]
      exact iInf₂_le p hw
    exact ⟨lt_of_le_of_lt hutil_le he_lt, le_trans hutil_le he_le⟩
  exact ⟨hmem _ hv.1, fun t ht ↦ hmem t (hv.2 t ht)⟩

/-- **Preservation of All Near-Shortest Hyperpath-Trees (`main.tex:738-741`)**: every
hyperpath-tree $p : X \leadsto_H y$ of cost $\le \beta[y] + \delta$ lies entirely inside the
beam-pruned subhypergraph `(beamPruneVertices, beamPruneEdges)`. -/
theorem beamPrune_preserves_nearShortest [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y : V) (δ : ℝ≥0)
    (p : HyperpathTree H X y)
    (hp : ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) ≤
      insideCost H (additiveCostFn H length) X initCost y + (δ : ℝ≥0∞)) :
    (∀ v, p.UsesVertex v →
      v ∈ beamPruneVertices (insideCost H (additiveCostFn H length) X initCost)
        (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) y δ) ∧
    (∀ e, p.UsesEdge e →
      e ∈ beamPruneEdges H length (insideCost H (additiveCostFn H length) X initCost)
        (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) y δ) := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
  · have hle : vertexUtility beta alpha v ≤ ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) := by
      rw [vertexUtility_eq_iInf_cost H hne length X initCost y v]
      exact iInf₂_le p hv
    exact ⟨lt_of_le_of_lt hle ENNReal.coe_lt_top, le_trans hle hp⟩
  · have hle : edgeUtility H length beta alpha e ≤
        ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) := by
      rw [edgeUtility_eq_iInf_cost H hne length X initCost y e]
      exact iInf₂_le p he
    exact ⟨lt_of_le_of_lt hle ENNReal.coe_lt_top, le_trans hle hp⟩

/-- **Unique Minimality of Beam Pruning (`main.tex:738-741, 822-874`)**: `(beamPruneVertices,
beamPruneEdges)` is the unique minimal subhypergraph of `H` containing all hyperpath-trees
$p : X \leadsto_H y$ with cost at most $\beta[y] + \delta$ (including the optimal tree of cost
$\beta[y]$). -/
theorem beamPrune_minimal [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (y : V) (δ : ℝ≥0)
    (U : Set V) (F : Set E)
    (hkeep : ∀ p : HyperpathTree H X y,
      ((p.additiveCost length initCost : ℝ≥0) : ℝ≥0∞) ≤
        insideCost H (additiveCostFn H length) X initCost y + (δ : ℝ≥0∞) →
      (∀ v, p.UsesVertex v → v ∈ U) ∧ (∀ e, p.UsesEdge e → e ∈ F)) :
    beamPruneVertices (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) y δ ⊆ U ∧
    beamPruneEdges H length (insideCost H (additiveCostFn H length) X initCost)
      (outsideCost H length (insideCost H (additiveCostFn H length) X initCost) y) y δ ⊆ F := by
  set beta := insideCost H (additiveCostFn H length) X initCost
  set alpha := outsideCost H length beta y
  refine ⟨fun v ⟨hv_lt, hv_le⟩ ↦ ?_, fun e ⟨he_lt, he_le⟩ ↦ ?_⟩
  · rcases exists_optimal_tree_using_vertex H hne length X initCost y v hv_lt with ⟨p, hpv, hpcost⟩
    exact (hkeep p (hpcost.symm ▸ hv_le)).1 v hpv
  · rcases exists_optimal_tree_using_edge H hne length X initCost y e he_lt with ⟨p, hpe, hpcost⟩
    exact (hkeep p (hpcost.symm ▸ he_le)).2 e hpe

/-- Output bundle of executable Algorithm 5 (`Prune` relatively-useless vertices and hyperarcs,
`main.tex:822-874`). -/
structure BeamPruneResult (V : Type u) (E : Type v) where
  /-- Vertex utilities $\gamma[v]$. -/
  gammaV : V → ℝ≥0∞
  /-- Hyperarc utilities $\gamma[e]$. -/
  gammaE : E → ℝ≥0∞
  /-- Retained vertex indicator $\kappa[v]$. -/
  keepV : V → Bool
  /-- Retained hyperarc indicator $\kappa[e]$. -/
  keepE : E → Bool
  /-- Exact linear work count (one pass over vertices, hyperarcs, and all tail occurrences). -/
  steps : ℕ

/-- Executable Algorithm 5 (`main.tex:859-871`) given inside/outside tables `beta`, `alpha`,
destination `y`, and beam `δ`. -/
noncomputable def pruneRelativelyUseless [Fintype V] [Fintype E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta alpha : V → ℝ≥0∞) (y : V) (δ : ℝ≥0) : BeamPruneResult V E := by
  classical
  exact (
  let l := beta y + (δ : ℝ≥0∞)
  { gammaV := vertexUtility beta alpha
    gammaE := edgeUtility H length beta alpha
    keepV := fun v ↦ decide (vertexUtility beta alpha v < ⊤ ∧ vertexUtility beta alpha v ≤ l)
    keepE := fun e ↦
      decide (edgeUtility H length beta alpha e < ⊤ ∧ edgeUtility H length beta alpha e ≤ l)
    steps := Fintype.card V + Fintype.card E + ∑ e : E, (H.tails e).length })

/-- **End-to-End Correctness of Algorithms 2 + 4 + 5 (`main.tex:832-856`)**: running
`viterbiInside` followed by `viterbiOutside` followed by `pruneRelativelyUseless` computes the
exact utility tables $\gamma[v]$, $\gamma[e]$ and retains precisely the unique minimal
beam-pruned subhypergraph `(beamPruneVertices, beamPruneEdges)`. -/
theorem pruneRelativelyUseless_endToEnd [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Finset V) (initCost : V → ℝ≥0) (y : V) (δ : ℝ≥0) :
    let stIn := viterbiInside H (additiveCostFn H length) (additiveLowerBound H length) X initCost
    let stOut := viterbiOutside H length stIn.beta y
    let res := pruneRelativelyUseless H length stIn.beta stOut.alpha y δ
    let beta := insideCost H (additiveCostFn H length) (X : Set V) initCost
    let alpha := outsideCost H length beta y
    (∀ v, res.gammaV v = vertexUtility beta alpha v) ∧
    (∀ e, res.gammaE e = edgeUtility H length beta alpha e) ∧
    (∀ v, res.keepV v = true ↔ v ∈ beamPruneVertices beta alpha y δ) ∧
    (∀ e, res.keepE e = true ↔ e ∈ beamPruneEdges H length beta alpha y δ) ∧
    res.steps = Fintype.card V + Fintype.card E + ∑ e : E, (H.tails e).length := by
  classical
  have hbeta : (viterbiInside H (additiveCostFn H length) (additiveLowerBound H length) X
      initCost).beta = insideCost H (additiveCostFn H length) (X : Set V) initCost := by
    funext v
    exact viterbiInside_beta_eq_insideCost H hne (additiveCostFn H length)
      (isSuperior_additiveCostFn H length) (additiveLowerBound H length) X initCost v
  have halpha : (viterbiOutside H length
      (insideCost H (additiveCostFn H length) (X : Set V) initCost) y).alpha =
      outsideCost H length (insideCost H (additiveCostFn H length) (X : Set V) initCost) y := by
    funext v
    exact viterbiOutside_alpha_eq_outsideCost H length _ y v
  dsimp only [pruneRelativelyUseless]
  rw [hbeta, halpha]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, rfl⟩ <;> intro _ <;> exact decide_eq_true_iff

end Algorithm5

end Papers.arxiv_1502_02328
