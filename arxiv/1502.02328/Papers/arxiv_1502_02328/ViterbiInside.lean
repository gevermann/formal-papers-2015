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
public import Papers.arxiv_1502_02328.Reachability

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Single-Source-Set Shortest Hyperpath-Trees (Algorithm 2: `ViterbiInside`)

This module formalizes Algorithm 2 (`algo_knuth`, `main.tex`,
lines 524–628, `arXiv:1502.02328`) of Jonathan Graehl's *Context-free Algorithms* (adapted from
Knuth's generalization of Dijkstra's algorithm to superior grammar/hypergraph cost functions):

- **Superior cost functions**: `IsSuperior` (monotone and inflationary per Knuth 1977; see
  `README.md` `## Formalization Notes` regarding the footnote at `main.tex:553-555`), plus
  instances for additive edge costs (`isSuperior_additiveCostFn`) and weighted linear costs
  (`isSuperior_weightedLinear`).
- **Semantic inside cost**: `insideCost` ($\beta^*[v] = \inf \{ c(p) \mid p : X \leadsto_H v \}$).
- **`INF`/`BIND` lower-bound oracle (`main.tex:556-558, 609-613`)**: `CostLowerBound` with
  concrete additive (`additiveLowerBound`, matching `main.tex:565-569`) and general
  (`trivialLowerBound`) instances.
- **Executable Algorithm 2 (`viterbiInsideWithAdj`, `viterbiInside`)**: priority-queue extraction
  loop tracking `beta` ($\beta$), `pred` ($\pi$), `settled`, `rem` ($r$), `popOrder`, and exact
  priority-queue operation counters (`extractCount`, `insertCount`, `decreaseKeyCount`,
  `edgeTouchCount`).
- **Correctness, optimal predecessor tree, and complexity bounds**:
  - `viterbiInsideWithAdj_beta_eq_insideCost` / `viterbiInside_beta_eq_insideCost`
  - `viterbiInsideWithAdj_pred_optimal_tree` / `viterbiInside_pred_optimal_tree` (exact
    reconstruction along `pred`, terminating by `popOrder` even with zero-cost cycles)
  - `viterbiInsideWithAdj_op_bounds` / `viterbiInside_op_bounds` ($\le n$ extracts, $\le n$
    inserts, $\le m$ decrease-keys, $\le \sum_e |T_e|$ edge inspections, giving $O(n \lg n + t)$
    with a Fibonacci heap and $O(m \lg n + t)$ with a binary heap)
  - `exists_optimal_hyperpathTree` (semantic attainment on finite hypergraphs)
-/

public section

namespace Papers.arxiv_1502_02328

open scoped ENNReal NNReal

universe u v

/-! ### Superior Cost Functions and Semantic Inside Cost -/

section InsideCost

variable {V : Type u} {E : Type v}

/-- A $k$-ary cost function `f : (Fin k → ℝ≥0) → ℝ≥0` is *superior* (Knuth 1977;
`main.tex:553-555`) if it is monotone in every argument and inflationary (`x j ≤ f x` for every
coordinate `j`). -/
@[expose]
def IsSuperior {k : ℕ} (f : (Fin k → ℝ≥0) → ℝ≥0) : Prop :=
  (∀ x y : Fin k → ℝ≥0, (∀ j, x j ≤ y j) → f x ≤ f y) ∧
  (∀ (x : Fin k → ℝ≥0) (j : Fin k), x j ≤ f x)

/-- Additive edge cost function $c_e(x_1, \dots, x_k) = l_e + \sum_{j=1}^k x_j$
(`main.tex:372-374, 565-569`). -/
@[expose]
def additiveCostFn (H : OrderedHypergraph V E) (length : E → ℝ≥0) :
    ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0 :=
  fun e xs ↦ length e + ∑ j : Fin (H.tails e).length, xs j

/-- `HyperpathTree.additiveCost` coincides with
`HyperpathTree.costGen (additiveCostFn H length)`. -/
theorem additiveCost_eq_costGen_additiveCostFn (H : OrderedHypergraph V E)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) {y : V} (p : HyperpathTree H X y) :
    p.additiveCost length initCost = p.costGen (additiveCostFn H length) initCost := by
  rw [HyperpathTree.additiveCost_eq_costGen]
  rfl

/-- Every additive edge cost function with nonnegative edge length is superior. -/
theorem isSuperior_additiveCostFn (H : OrderedHypergraph V E) (length : E → ℝ≥0) (e : E) :
    IsSuperior (additiveCostFn H length e) := by
  refine ⟨fun x y hxy ↦ ?_, fun x j ↦ ?_⟩
  · exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hxy j)
  · calc x j ≤ ∑ i : Fin (H.tails e).length, x i :=
          Finset.single_le_sum (f := x) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
      _ ≤ length e + ∑ i : Fin (H.tails e).length, x i := le_add_self

/-- Any weighted linear cost function $l + \sum_j w_j x_j$ with $w_j \ge 1$ is superior
(e.g., repeated nonterminals in a rule, `main.tex:566-569`). -/
theorem isSuperior_weightedLinear {k : ℕ} (l : ℝ≥0) (w : Fin k → ℝ≥0) (hw : ∀ j, 1 ≤ w j) :
    IsSuperior (fun xs : Fin k → ℝ≥0 ↦ l + ∑ j : Fin k, w j * xs j) := by
  refine ⟨fun x y hxy ↦ ?_, fun x j ↦ ?_⟩
  · exact add_le_add le_rfl
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) zero_le)
  · calc x j = 1 * x j := (one_mul _).symm
      _ ≤ w j * x j := mul_le_mul_of_nonneg_right (hw j) zero_le
      _ ≤ ∑ i : Fin k, w i * x i :=
          Finset.single_le_sum (f := fun i ↦ w i * x i) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
      _ ≤ l + ∑ i : Fin k, w i * x i := le_add_self

/-- Semantic inside cost $\beta^*[v] = \inf \{ c(p) \mid p : X \leadsto_H v \}$ in `ℝ≥0∞`
(`main.tex:576-579`), taking value `⊤` when `v` is unreachable from `X`. -/
noncomputable def insideCost (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (X : Set V) (initCost : V → ℝ≥0) (v : V) : ℝ≥0∞ :=
  ⨅ p : HyperpathTree H X v, ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞)

/-- The inside cost of `v` is bounded above by the cost of any hyperpath-tree $X \leadsto_H v$. -/
theorem insideCost_le_costGen (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (X : Set V) (initCost : V → ℝ≥0) {v : V} (p : HyperpathTree H X v) :
    insideCost H costFn X initCost v ≤ ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) :=
  iInf_le (fun q : HyperpathTree H X v ↦ ((q.costGen costFn initCost : ℝ≥0) : ℝ≥0∞)) p

/-- A lower bound on the cost of every hyperpath-tree $X \leadsto_H v$ is a lower bound on
`insideCost H costFn X initCost v`. -/
theorem le_insideCost (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (X : Set V) (initCost : V → ℝ≥0) {v : V} {c : ℝ≥0∞}
    (h : ∀ p : HyperpathTree H X v, c ≤ ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞)) :
    c ≤ insideCost H costFn X initCost v :=
  le_iInf h

/-- For every source vertex $v \in X$, $\beta^*[v] \le i_v$. -/
theorem insideCost_le_init (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (X : Set V) (initCost : V → ℝ≥0) {v : V} (hv : v ∈ X) :
    insideCost H costFn X initCost v ≤ (initCost v : ℝ≥0∞) := by
  simpa [HyperpathTree.costGen_source] using
    insideCost_le_costGen H costFn X initCost (.source hv)

/-- `insideCost H costFn X initCost v < ⊤` iff `v` is hyperpath-reachable from `X`. -/
theorem insideCost_lt_top_iff (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (X : Set V) (initCost : V → ℝ≥0) (v : V) :
    insideCost H costFn X initCost v < ⊤ ↔ Hyperpath H X v := by
  rw [hyperpath_iff_nonempty_tree]
  constructor
  · intro hlt
    by_contra hne
    have : IsEmpty (HyperpathTree H X v) := not_nonempty_iff.mp hne
    have htop : insideCost H costFn X initCost v = ⊤ := iInf_of_empty _
    exact (ne_of_lt hlt) htop
  · rintro ⟨p⟩
    exact lt_of_le_of_lt (insideCost_le_costGen H costFn X initCost p) ENNReal.coe_lt_top

/-- `insideCost H costFn X initCost v = ⊤` iff `v` is not hyperpath-reachable from `X`. -/
theorem insideCost_eq_top_iff (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (X : Set V) (initCost : V → ℝ≥0) (v : V) :
    insideCost H costFn X initCost v = ⊤ ↔ ¬ Hyperpath H X v := by
  rw [← insideCost_lt_top_iff H costFn X initCost v, lt_top_iff_ne_top, not_not]

/-- Predicate stating that hyperpath-tree `p` follows the predecessor map `pred` ($\pi$) at every
node: source leaves satisfy `pred v = none` and internal edge nodes satisfy
`pred (H.head e) = some e` (`main.tex:576-579`). -/
def FollowsPred {H : OrderedHypergraph V E} {X : Set V}
    (pred : V → Option E) : ∀ {y : V}, HyperpathTree H X y → Prop
  | _, .source (v := u) _ => pred u = none
  | _, .edge e ch => pred (H.head e) = some e ∧ ∀ j, FollowsPred pred (ch j)

/-- Casting the root index of a hyperpath-tree preserves `FollowsPred`. -/
@[simp]
theorem followsPred_cast_iff {H : OrderedHypergraph V E} {X : Set V} (pred : V → Option E)
    {y₁ y₂ : V} (h : y₁ = y₂) (p : HyperpathTree H X y₁) :
    FollowsPred pred (h ▸ p) ↔ FollowsPred pred p := by
  subst h; rfl

end InsideCost

/-! ### `INF`/`BIND` Lower-Bound Oracle (`main.tex:556-558, 609-613`) -/

section LowerBoundOracle

variable {V : Type u} {E : Type v}

/-- Specification of the `INF`/`BIND` lower-bound interface of Algorithm 2
(`main.tex:556-558, 609-613`): given hyperarc `e`, the finset `S` of already-bound tail vertices,
and current distance map `beta`, `infBound e S beta` depends only on `beta` on `S`, lower-bounds
`costFn e x` for every completion `x` matching `beta` on `S`, and equals `costFn e x` once all
tails of `e` are bound. -/
structure CostLowerBound (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0) where
  /-- Lower bound `INF(c_e)` given bound tail vertices `S` and current `beta`. -/
  infBound : E → Finset V → (V → ℝ≥0∞) → ℝ≥0∞
  /-- `infBound e S beta` depends only on the values of `beta` at vertices in `S`. -/
  congr_on : ∀ (e : E) (S : Finset V) (beta₁ beta₂ : V → ℝ≥0∞),
    (∀ v ∈ S, beta₁ v = beta₂ v) → infBound e S beta₁ = infBound e S beta₂
  /-- Soundness: `infBound e S beta ≤ costFn e x` whenever `x` matches `beta` on `S`. -/
  le_costFn : ∀ (e : E) (S : Finset V) (beta : V → ℝ≥0∞)
    (x : Fin (H.tails e).length → ℝ≥0),
    (∀ j, (H.tails e).get j ∈ S → (x j : ℝ≥0∞) = beta ((H.tails e).get j)) →
    infBound e S beta ≤ (costFn e x : ℝ≥0∞)
  /-- Tightness: when all tails of `e` belong to `S`, `infBound` equals `costFn e x`. -/
  eq_costFn_of_subset : ∀ (e : E) (S : Finset V) (beta : V → ℝ≥0∞)
    (x : Fin (H.tails e).length → ℝ≥0),
    (∀ t ∈ H.tails e, t ∈ S) →
    (∀ j, (x j : ℝ≥0∞) = beta ((H.tails e).get j)) →
    infBound e S beta = (costFn e x : ℝ≥0∞)

private theorem coe_finset_sum_nnreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Exact additive `INF`/`BIND` lower bound from `main.tex:565-569`: starts at $l_e$ and adds
$\#_{e}(y)\,\beta[y]$ as each distinct tail $y$ is bound. -/
noncomputable def additiveLowerBound [DecidableEq V] (H : OrderedHypergraph V E)
    (length : E → ℝ≥0) : CostLowerBound H (additiveCostFn H length) where
  infBound e S beta :=
    (length e : ℝ≥0∞) +
      ∑ j : Fin (H.tails e).length, if (H.tails e).get j ∈ S then beta ((H.tails e).get j) else 0
  congr_on e S beta₁ beta₂ h := by
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact h _ hj
    · rfl
  le_costFn e S beta x hx := by
    simp only [additiveCostFn, ENNReal.coe_add, coe_finset_sum_nnreal]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs with hj
    · rw [← hx j hj]
    · exact zero_le
  eq_costFn_of_subset e S beta x hsub hx := by
    simp only [additiveCostFn, ENNReal.coe_add, coe_finset_sum_nnreal]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (H.tails e).get j ∈ S := hsub _ (List.get_mem _ j)
    split_ifs
    exact (hx j).symm

/-- Universal lower-bound oracle for arbitrary superior cost functions: returns `0` until all
tails are bound, and exact `costFn e` once all tails are bound. -/
noncomputable def trivialLowerBound [DecidableEq V] (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0) : CostLowerBound H costFn where
  infBound e S beta :=
    if ∀ j : Fin (H.tails e).length, (H.tails e).get j ∈ S then
      (costFn e (fun j ↦ (beta ((H.tails e).get j)).toNNReal) : ℝ≥0∞)
    else 0
  congr_on e S beta₁ beta₂ h := by
    split_ifs with hall
    · congr 2
      funext j
      rw [h _ (hall j)]
    · rfl
  le_costFn e S beta x hx := by
    split_ifs with hall
    · have hfun : (fun j ↦ (beta ((H.tails e).get j)).toNNReal) = x := by
        funext j
        rw [← hx j (hall j), ENNReal.toNNReal_coe]
      rw [hfun]
    · exact zero_le
  eq_costFn_of_subset e S beta x hsub hx := by
    have hall : ∀ j : Fin (H.tails e).length, (H.tails e).get j ∈ S :=
      fun j ↦ hsub _ (List.get_mem _ j)
    split_ifs
    congr 1
    have hfun : (fun j ↦ (beta ((H.tails e).get j)).toNNReal) = x := by
      funext j
      rw [← hx j, ENNReal.toNNReal_coe]
    rw [hfun]

end LowerBoundOracle

/-! ### Executable Algorithm 2 (`viterbiInside`, `main.tex:586-625`) -/

section Algorithm2

variable {V : Type u} {E : Type v}

/-- Mutable state of Algorithm 2 (`ViterbiInside`, `main.tex:586-625`), tracking current
distances `beta` ($\beta$), predecessor pointers `pred` ($\pi$), settled vertices `settled`,
remaining unbound tail counts `rem` ($r$), per-edge bound tail sets `bound`, extraction order
`popOrder`, ghost sets `pruned`/`fired`/`processed`, and exact priority-queue operation
counters. -/
structure ViterbiInsideState (V : Type u) (E : Type v) where
  /-- Current upper bound $\beta[v]$ on the inside cost of vertex `v`. -/
  beta : V → ℝ≥0∞
  /-- Current best predecessor hyperarc $\pi[v]$ (`none` for sources/unreached vertices). -/
  pred : V → Option E
  /-- Vertices already extracted from the priority queue $Q$. -/
  settled : Finset V
  /-- Remaining unbound distinct tail count $r[e]$ for each hyperarc `e`. -/
  rem : E → ℕ
  /-- Set of tail vertices bound so far in `c_e` via `BIND`. -/
  bound : E → Finset V
  /-- Order index at which each settled vertex was extracted from $Q$. -/
  popOrder : V → ℕ
  /-- Hyperarcs pruned early by the `INF(c_e) < β[h_e]` check (`main.tex:609`). -/
  pruned : Finset E
  /-- Hyperarcs whose remaining tail counter reached `0` (`main.tex:612`). -/
  fired : Finset E
  /-- Set of `(y, e)` tail-edge pairs scanned in the inner loop (`main.tex:608`). -/
  processed : Finset (V × E)
  /-- Number of `EXTRACT-MIN` operations executed. -/
  extractCount : ℕ
  /-- Number of `INSERT` operations executed (including initial source insertions). -/
  insertCount : ℕ
  /-- Number of `DECREASE-KEY` operations executed. -/
  decreaseKeyCount : ℕ
  /-- Number of inner-loop edge inspections executed. -/
  edgeTouchCount : ℕ

/-- Initial state of Algorithm 2 (`main.tex:588-604`). -/
noncomputable def viterbiInsideInit [DecidableEq V] (H : OrderedHypergraph V E)
    (X : Finset V) (initCost : V → ℝ≥0) : ViterbiInsideState V E where
  beta v := if v ∈ X then (initCost v : ℝ≥0∞) else ⊤
  pred _ := none
  settled := ∅
  rem e := (H.tails e).toFinset.card
  bound _ := ∅
  popOrder _ := 0
  pruned := ∅
  fired := ∅
  processed := ∅
  extractCount := 0
  insertCount := X.card
  decreaseKeyCount := 0
  edgeTouchCount := 0

/-- Deterministic minimum-key extraction from a nonempty finset `Q` (`EXTRACT-MIN(Q)`). -/
noncomputable def pickMin (Q : Finset V) (key : V → ℝ≥0∞) (hQ : Q.Nonempty) : V :=
  (Finset.exists_min_image Q key hQ).choose

/-- `pickMin Q key hQ` belongs to `Q`. -/
theorem pickMin_mem (Q : Finset V) (key : V → ℝ≥0∞) (hQ : Q.Nonempty) :
    pickMin Q key hQ ∈ Q :=
  (Finset.exists_min_image Q key hQ).choose_spec.1

/-- `pickMin Q key hQ` minimizes `key` over all elements of `Q`. -/
theorem pickMin_le (Q : Finset V) (key : V → ℝ≥0∞) (hQ : Q.Nonempty)
    {v : V} (hv : v ∈ Q) : key (pickMin Q key hQ) ≤ key v :=
  (Finset.exists_min_image Q key hQ).choose_spec.2 v hv

/-- Inner-loop relaxation step of Algorithm 2 for one hyperarc `e ∈ Adj[y]` (`main.tex:608-622`). -/
noncomputable def relaxEdge [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn)
    (y : V) (st : ViterbiInsideState V E) (e : E) : ViterbiInsideState V E := by
  classical
  exact (
  let st₁ : ViterbiInsideState V E :=
    { st with
      processed := insert (y, e) st.processed
      edgeTouchCount := st.edgeTouchCount + 1 }
  if lb.infBound e (st₁.bound e) st₁.beta < st₁.beta (H.head e) then
    let bound' := Function.update st₁.bound e (insert y (st₁.bound e))
    let r' := st₁.rem e - 1
    let st₂ : ViterbiInsideState V E :=
      { st₁ with
        bound := bound'
        rem := Function.update st₁.rem e r' }
    if r' = 0 then
      let c := lb.infBound e (bound' e) st₂.beta
      if c < st₂.beta (H.head e) then
        if st₂.beta (H.head e) = ⊤ then
          { st₂ with
            beta := Function.update st₂.beta (H.head e) c
            pred := Function.update st₂.pred (H.head e) (some e)
            fired := insert e st₂.fired
            insertCount := st₂.insertCount + 1 }
        else
          { st₂ with
            beta := Function.update st₂.beta (H.head e) c
            pred := Function.update st₂.pred (H.head e) (some e)
            fired := insert e st₂.fired
            decreaseKeyCount := st₂.decreaseKeyCount + 1 }
      else
        { st₂ with fired := insert e st₂.fired }
    else
      st₂
  else
    { st₁ with pruned := insert e st₁.pruned })

/-- Fuel-bounded priority-queue `while` loop of Algorithm 2 (`main.tex:606-623`). -/
noncomputable def viterbiInsideLoop [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn)
    (adj : V → List E) :
    ℕ → ViterbiInsideState V E → ViterbiInsideState V E
  | 0, st => st
  | fuel + 1, st => by
    classical
    exact (
    let Q := Finset.univ.filter fun v ↦ v ∉ st.settled ∧ st.beta v < ⊤
    if hQ : Q.Nonempty then
      let y := pickMin Q st.beta hQ
      let st₀ : ViterbiInsideState V E :=
        { st with
          settled := insert y st.settled
          popOrder := Function.update st.popOrder y st.settled.card
          extractCount := st.extractCount + 1 }
      let st₁ := (adj y).foldl (relaxEdge H costFn lb y) st₀
      viterbiInsideLoop H costFn lb adj fuel st₁
    else
      st)

/-- Algorithm 2 (`ViterbiInside`) parameterized by a forward adjacency list `adj`. -/
noncomputable def viterbiInsideWithAdj [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn)
    (adj : V → List E) (X : Finset V) (initCost : V → ℝ≥0) : ViterbiInsideState V E :=
  viterbiInsideLoop H costFn lb adj (Fintype.card V) (viterbiInsideInit H X initCost)

/-- Algorithm 2 (`ViterbiInside`, `main.tex:542-628`) using the canonical adjacency list
`defaultOutAdj H`. -/
noncomputable def viterbiInside [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn)
    (X : Finset V) (initCost : V → ℝ≥0) : ViterbiInsideState V E :=
  viterbiInsideWithAdj H costFn lb (defaultOutAdj H) X initCost

/-! ### Invariant and Proof of Optimality, Reconstruction, and Complexity -/

/-- Full outer-loop invariant for `viterbiInsideLoop`, parameterized by `cur : Option V` (set to
`some y` while relaxing edges incident to a freshly extracted vertex `y`, and `none` between
extractions). -/
private structure ViterbiInsideInv [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn)
    (X : Finset V) (initCost : V → ℝ≥0)
    (cur : Option V) (st : ViterbiInsideState V E) : Prop where
  settled_finite : ∀ u ∈ st.settled, st.beta u < ⊤
  settled_optimal : ∀ u ∈ st.settled, ∀ p : HyperpathTree H (X : Set V) u,
    st.beta u ≤ ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞)
  settled_le_unsettled : ∀ u ∈ st.settled, ∀ v ∉ st.settled, st.beta u ≤ st.beta v
  init_le : ∀ v ∈ X, st.beta v ≤ (initCost v : ℝ≥0∞)
  popOrder_lt : ∀ u ∈ st.settled, st.popOrder u < st.settled.card
  pred_spec : ∀ v : V, st.beta v < ⊤ →
    match st.pred v with
    | none => v ∈ X ∧ st.beta v = (initCost v : ℝ≥0∞)
    | some e =>
        H.head e = v ∧
        (∀ t ∈ H.tails e, t ∈ st.settled) ∧
        st.beta v = (costFn e (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) : ℝ≥0∞) ∧
        (v ∈ st.settled → ∀ t ∈ H.tails e, st.popOrder t < st.popOrder v)
  bound_sub_settled : ∀ e : E, st.bound e ⊆ st.settled
  bound_sub_tails : ∀ e : E, st.bound e ⊆ (H.tails e).toFinset
  bound_eq_of_not_pruned : ∀ e : E, e ∉ st.pruned →
    ∀ t ∈ H.tails e, t ∈ st.bound e ↔ (t, e) ∈ st.processed
  rem_eq_of_not_pruned : ∀ e : E, e ∉ st.pruned →
    st.rem e = ((H.tails e).toFinset \ st.bound e).card
  pruned_spec : ∀ e ∈ st.pruned,
    st.beta (H.head e) ≤ lb.infBound e (st.bound e) st.beta
  fired_rem_zero : ∀ e ∈ st.fired, e ∉ st.pruned ∧ st.rem e = 0
  relaxed_of_rem_zero : ∀ e : E, e ∉ st.pruned → st.rem e = 0 →
    st.beta (H.head e) ≤
      (costFn e (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) : ℝ≥0∞)
  proc_sub : ∀ p ∈ st.processed, p.1 ∈ st.settled ∧ p.1 ∈ H.tails p.2
  closed_outside_cur : ∀ u ∈ st.settled, cur ≠ some u →
    ∀ e : E, u ∈ H.tails e → (u, e) ∈ st.processed
  extract_eq : st.extractCount = st.settled.card
  insert_eq : by
    classical
    exact st.insertCount = (Finset.univ.filter fun v ↦ st.beta v < ⊤).card
  decrease_le : st.decreaseKeyCount ≤ st.fired.card
  touch_eq : st.edgeTouchCount = st.processed.card

private theorem edge_relaxed_of_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E}
    {costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0}
    {lb : CostLowerBound H costFn} {X : Finset V} {initCost : V → ℝ≥0}
    {st : ViterbiInsideState V E}
    (hinv : ViterbiInsideInv H costFn lb X initCost none st)
    (e : E) (htails : ∀ t ∈ H.tails e, t ∈ st.settled) :
    st.beta (H.head e) ≤
      (costFn e (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) : ℝ≥0∞) := by
  by_cases hp : e ∈ st.pruned
  · refine le_trans (hinv.pruned_spec e hp) ?_
    refine lb.le_costFn e (st.bound e) st.beta _ fun j hj ↦ ?_
    have hfin : st.beta ((H.tails e).get j) ≠ ⊤ :=
      ne_of_lt (hinv.settled_finite _ (hinv.bound_sub_settled e hj))
    exact ENNReal.coe_toNNReal hfin
  · have hrem0 : st.rem e = 0 := by
      rw [hinv.rem_eq_of_not_pruned e hp, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      intro t ht
      rw [List.mem_toFinset] at ht
      rw [hinv.bound_eq_of_not_pruned e hp t ht]
      exact hinv.closed_outside_cur t (htails t ht) (by simp) e ht
    exact hinv.relaxed_of_rem_zero e hp hrem0

/-- Core Knuth/Dijkstra lower-bound step: if `y ∉ st.settled` minimizes `st.beta` over all
unsettled vertices, then `st.beta y ≤ p.costGen costFn initCost` for EVERY hyperpath-tree `p`
rooted at any unsettled vertex `v ∉ st.settled`. -/
private theorem min_unsettled_le_costGen [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E}
    {costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0}
    (hsup : ∀ e, IsSuperior (costFn e))
    {lb : CostLowerBound H costFn} {X : Finset V} {initCost : V → ℝ≥0}
    {st : ViterbiInsideState V E}
    (hinv : ViterbiInsideInv H costFn lb X initCost none st)
    {y : V} (hy_min : ∀ v ∉ st.settled, st.beta y ≤ st.beta v) :
    ∀ {v : V} (_hv : v ∉ st.settled) (p : HyperpathTree H (X : Set V) v),
      st.beta y ≤ ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) := by
  intro v hv p
  induction p with
  | @source u hu =>
    have huX : u ∈ X := hu
    simpa [HyperpathTree.costGen_source] using le_trans (hy_min u hv) (hinv.init_le u huX)
  | edge e ch ih =>
    by_cases hall : ∀ j : Fin (H.tails e).length, (H.tails e).get j ∈ st.settled
    · have htails_set : ∀ t ∈ H.tails e, t ∈ st.settled := by
        intro t ht
        rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
        exact hall ⟨k, hk⟩
      have hrel := edge_relaxed_of_inv hinv e htails_set
      have hcoord : ∀ j : Fin (H.tails e).length,
          (st.beta ((H.tails e).get j)).toNNReal ≤ (ch j).costGen costFn initCost := by
        intro j
        have hopt := hinv.settled_optimal _ (hall j) (ch j)
        have hfin : st.beta ((H.tails e).get j) ≠ ⊤ :=
          ne_of_lt (hinv.settled_finite _ (hall j))
        rw [← ENNReal.coe_toNNReal hfin] at hopt
        exact ENNReal.coe_le_coe.mp hopt
      have hmono : costFn e (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) ≤
          costFn e (fun j ↦ (ch j).costGen costFn initCost) :=
        (hsup e).1 _ _ hcoord
      exact le_trans (hy_min (H.head e) hv)
        (le_trans hrel (by simpa [HyperpathTree.costGen_edge] using ENNReal.coe_le_coe.mpr hmono))
    · push Not at hall
      rcases hall with ⟨j, hj⟩
      have hsub := ih j hj
      have hinf : (ch j).costGen costFn initCost ≤
          costFn e (fun i ↦ (ch i).costGen costFn initCost) :=
        (hsup e).2 (fun i ↦ (ch i).costGen costFn initCost) j
      exact le_trans hsub (by simpa [HyperpathTree.costGen_edge] using ENNReal.coe_le_coe.mpr hinf)

private theorem viterbiInsideInit_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn) (X : Finset V) (initCost : V → ℝ≥0) :
    ViterbiInsideInv H costFn lb X initCost none (viterbiInsideInit H X initCost) where
  settled_finite _ h := False.elim (Finset.notMem_empty _ h)
  settled_optimal _ h := False.elim (Finset.notMem_empty _ h)
  settled_le_unsettled _ h := False.elim (Finset.notMem_empty _ h)
  init_le v hv := by simp [viterbiInsideInit, hv]
  popOrder_lt _ h := False.elim (Finset.notMem_empty _ h)
  pred_spec v hv := by
    simp only [viterbiInsideInit] at hv ⊢
    split_ifs at hv with hvX
    · exact ⟨hvX, by simp [hvX]⟩
    · exact False.elim ((lt_irrefl ⊤) hv)
  bound_sub_settled _ := Finset.empty_subset _
  bound_sub_tails _ := Finset.empty_subset _
  bound_eq_of_not_pruned _ _ _ _ := by simp [viterbiInsideInit]
  rem_eq_of_not_pruned _ _ := by simp [viterbiInsideInit]
  pruned_spec _ h := False.elim (Finset.notMem_empty _ h)
  fired_rem_zero _ h := False.elim (Finset.notMem_empty _ h)
  relaxed_of_rem_zero e _ hrem := by
    simp only [viterbiInsideInit, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at hrem
    exact False.elim (hne e hrem)
  proc_sub _ h := False.elim (Finset.notMem_empty _ h)
  closed_outside_cur _ h := False.elim (Finset.notMem_empty _ h)
  extract_eq := rfl
  insert_eq := by
    classical
    have hfilt : (Finset.univ.filter fun v ↦ (viterbiInsideInit H X initCost).beta v < ⊤) = X := by
      ext v
      rw [Finset.mem_filter]
      by_cases hvX : v ∈ X <;> simp [viterbiInsideInit, hvX]
    exact (congrArg Finset.card hfilt).symm
  decrease_le := le_refl _
  touch_eq := rfl

/-- Step preservation for a single call `relaxEdge H costFn lb y st e`. -/
private theorem relaxEdge_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E}
    {costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0}
    (hsup : ∀ e, IsSuperior (costFn e))
    {lb : CostLowerBound H costFn} {X : Finset V} {initCost : V → ℝ≥0}
    {y : V} {st : ViterbiInsideState V E} {e : E}
    (hinv : ViterbiInsideInv H costFn lb X initCost (some y) st)
    (hy_set : y ∈ st.settled)
    (hy_max : ∀ u ∈ st.settled, st.beta u ≤ st.beta y)
    (hy_tail : y ∈ H.tails e)
    (hnot_proc : (y, e) ∉ st.processed) :
    let st' := relaxEdge H costFn lb y st e
    ViterbiInsideInv H costFn lb X initCost (some y) st' ∧
    st'.settled = st.settled ∧
    st'.popOrder = st.popOrder ∧
    (∀ u ∈ st.settled, st'.beta u = st.beta u) ∧
    (∀ v : V, st'.beta v ≤ st.beta v) ∧
    st'.processed = insert (y, e) st.processed := by
  classical
  let st₁ : ViterbiInsideState V E :=
    { st with
      processed := insert (y, e) st.processed
      edgeTouchCount := st.edgeTouchCount + 1 }
  have htouch₁ : st₁.edgeTouchCount = st₁.processed.card := by
    simp [st₁, Finset.card_insert_of_notMem hnot_proc, hinv.touch_eq]
  have hproc₁ : ∀ p ∈ st₁.processed, p.1 ∈ st₁.settled ∧ p.1 ∈ H.tails p.2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hy_set, hy_tail⟩
    · exact hinv.proc_sub p hp
  have hclosed₁ : ∀ u ∈ st₁.settled, some y ≠ some u →
      ∀ e' : E, u ∈ H.tails e' → (u, e') ∈ st₁.processed :=
    fun u hu hne e' he' ↦ Finset.mem_insert_of_mem (hinv.closed_outside_cur u hu hne e' he')
  by_cases hinf : lb.infBound e (st₁.bound e) st₁.beta < st₁.beta (H.head e)
  · have he_not_pruned : e ∉ st.pruned := by
      intro hp
      exact not_lt_of_ge (hinv.pruned_spec e hp) hinf
    have hy_not_bound : y ∉ st.bound e := by
      rw [hinv.bound_eq_of_not_pruned e he_not_pruned y hy_tail]
      exact hnot_proc
    let bound' := Function.update st₁.bound e (insert y (st₁.bound e))
    let r' := st₁.rem e - 1
    let st₂ : ViterbiInsideState V E :=
      { st₁ with bound := bound', rem := Function.update st₁.rem e r' }
    have hbound_sub_set₂ : ∀ e' : E, st₂.bound e' ⊆ st₂.settled := by
      intro e'
      by_cases hee : e' = e
      · subst hee
        simp only [st₂, bound', Function.update_self]
        exact Finset.insert_subset hy_set (hinv.bound_sub_settled e')
      · simp only [st₂, bound', Function.update_of_ne hee]
        exact hinv.bound_sub_settled e'
    have hbound_sub_tails₂ : ∀ e' : E, st₂.bound e' ⊆ (H.tails e').toFinset := by
      intro e'
      by_cases hee : e' = e
      · subst hee
        simp only [st₂, bound', Function.update_self]
        exact Finset.insert_subset (List.mem_toFinset.mpr hy_tail) (hinv.bound_sub_tails e')
      · simp only [st₂, bound', Function.update_of_ne hee]
        exact hinv.bound_sub_tails e'
    have hbound_eq₂ : ∀ e' : E, e' ∉ st₂.pruned →
        ∀ t ∈ H.tails e', t ∈ st₂.bound e' ↔ (t, e') ∈ st₂.processed := by
      intro e' he' t ht
      by_cases hee : e' = e
      · subst hee
        simp only [st₂, st₁, bound', Function.update_self, Finset.mem_insert, Prod.mk.injEq,
          and_true]
        rw [hinv.bound_eq_of_not_pruned e' he' t ht]
      · simp only [st₂, st₁, bound', Function.update_of_ne hee, Finset.mem_insert, Prod.mk.injEq,
          hee, and_false, false_or]
        exact hinv.bound_eq_of_not_pruned e' he' t ht
    have hy_in_sdiff : y ∈ (H.tails e).toFinset \ st.bound e :=
      Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hy_tail, hy_not_bound⟩
    have hsdiff_eq : (H.tails e).toFinset \ insert y (st.bound e) =
        ((H.tails e).toFinset \ st.bound e).erase y := by
      ext t; simp [and_left_comm]
    have hrem_e : r' = ((H.tails e).toFinset \ st₂.bound e).card := by
      have hcard : ((H.tails e).toFinset \ st₂.bound e).card =
          ((H.tails e).toFinset \ st.bound e).card - 1 := by
        simp only [st₂, st₁, bound', Function.update_self]
        rw [hsdiff_eq, Finset.card_erase_of_mem hy_in_sdiff]
      rw [hcard, ← hinv.rem_eq_of_not_pruned e he_not_pruned]
    have hrem_eq₂ : ∀ e' : E, e' ∉ st₂.pruned →
        st₂.rem e' = ((H.tails e').toFinset \ st₂.bound e').card := by
      intro e' he'
      by_cases hee : e' = e
      · subst hee
        simp only [st₂, Function.update_self]
        exact hrem_e
      · simp only [st₂, bound', Function.update_of_ne hee]
        exact hinv.rem_eq_of_not_pruned e' he'
    have hrem_pos : 0 < st.rem e := by
      rw [hinv.rem_eq_of_not_pruned e he_not_pruned, Finset.card_pos]
      exact ⟨y, hy_in_sdiff⟩
    have he_not_fired : e ∉ st.fired := by
      intro hf
      have hz := (hinv.fired_rem_zero e hf).2
      omega
    have hpruned₂ : ∀ e' ∈ st₂.pruned,
        st₂.beta (H.head e') ≤ lb.infBound e' (st₂.bound e') st₂.beta := by
      intro e' he'
      have hne : e' ≠ e := fun h ↦ he_not_pruned (h ▸ he')
      simp only [st₂, st₁, bound', Function.update_of_ne hne]
      exact hinv.pruned_spec e' he'
    have hfired₂ : ∀ e' ∈ st₂.fired, e' ∉ st₂.pruned ∧ st₂.rem e' = 0 := by
      intro e' he'
      have hne : e' ≠ e := fun h ↦ he_not_fired (h ▸ he')
      simp only [st₂, st₁, Function.update_of_ne hne]
      exact hinv.fired_rem_zero e' he'
    by_cases hr0 : r' = 0
    · -- Edge `e` fires: all tails of `e` are now bound (hence settled)
      have hall_bound : ∀ t ∈ H.tails e, t ∈ st₂.bound e := by
        have hzero : ((H.tails e).toFinset \ st₂.bound e).card = 0 := hr0 ▸ hrem_e.symm
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hzero
        intro t ht
        exact hzero (List.mem_toFinset.mpr ht)
      have hall_set : ∀ t ∈ H.tails e, t ∈ st.settled :=
        fun t ht ↦ hbound_sub_set₂ e (hall_bound t ht)
      let c := lb.infBound e (bound' e) st₂.beta
      have hc_eq : c =
          (costFn e (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) : ℝ≥0∞) := by
        apply lb.eq_costFn_of_subset e (bound' e) st₂.beta _ hall_bound
        intro j
        exact ENNReal.coe_toNNReal
          (ne_of_lt (hinv.settled_finite _ (hall_set _ (List.get_mem _ j))))
      have hy_le_c : st.beta y ≤ c := by
        rw [hc_eq]
        rcases List.getElem_of_mem hy_tail with ⟨k, hk, hky⟩
        have hinf_y := (hsup e).2 (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) ⟨k, hk⟩
        have hget : (H.tails e).get ⟨k, hk⟩ = y := by simpa [List.get_eq_getElem] using hky
        have hfin_y : st.beta y ≠ ⊤ := ne_of_lt (hinv.settled_finite y hy_set)
        calc st.beta y = ((st.beta y).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin_y).symm
          _ = ((st.beta ((H.tails e).get ⟨k, hk⟩)).toNNReal : ℝ≥0∞) := by rw [hget]
          _ ≤ (costFn e (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) : ℝ≥0∞) :=
              ENNReal.coe_le_coe.mpr hinf_y
      by_cases hlt : c < st₂.beta (H.head e)
      · have hhead_not_set : H.head e ∉ st.settled := by
          intro hmem
          have hle : st.beta (H.head e) ≤ c := le_trans (hy_max _ hmem) hy_le_c
          exact not_lt_of_ge hle hlt
        have hc_lt_top : c < ⊤ := by
          rw [hc_eq]
          exact ENNReal.coe_lt_top
        have hbeta'_eq_on_set : ∀ u ∈ st.settled,
            Function.update st₂.beta (H.head e) c u = st.beta u := by
          intro u hu
          have hne : u ≠ H.head e := fun h ↦ hhead_not_set (h ▸ hu)
          simp [st₂, st₁, Function.update_of_ne hne]
        have hbeta'_le : ∀ v : V, Function.update st₂.beta (H.head e) c v ≤ st.beta v := by
          intro v
          by_cases hv : v = H.head e
          · subst hv
            simp only [Function.update_self]
            exact le_of_lt hlt
          · simp [st₂, st₁, Function.update_of_ne hv]
        -- Helper proving the invariant for both `insert` and `decrease-key` subbranches
        have hcommon : ∀ (insCnt decCnt : ℕ)
            (hins : insCnt = (Finset.univ.filter fun v ↦
              Function.update st₂.beta (H.head e) c v < ⊤).card)
            (hdec : decCnt ≤ (insert e st₂.fired).card),
            let st' : ViterbiInsideState V E :=
              { st₂ with
                beta := Function.update st₂.beta (H.head e) c
                pred := Function.update st₂.pred (H.head e) (some e)
                fired := insert e st₂.fired
                insertCount := insCnt
                decreaseKeyCount := decCnt }
            ViterbiInsideInv H costFn lb X initCost (some y) st' ∧
            st'.settled = st.settled ∧
            st'.popOrder = st.popOrder ∧
            (∀ u ∈ st.settled, st'.beta u = st.beta u) ∧
            (∀ v : V, st'.beta v ≤ st.beta v) ∧
            st'.processed = insert (y, e) st.processed := by
          intro insCnt decCnt hins hdec
          refine ⟨{
            settled_finite := fun u hu ↦ by
              dsimp only
              rw [hbeta'_eq_on_set u hu]; exact hinv.settled_finite u hu
            settled_optimal := fun u hu p ↦ by
              dsimp only
              rw [hbeta'_eq_on_set u hu]; exact hinv.settled_optimal u hu p
            settled_le_unsettled := fun u hu v hv ↦ by
              dsimp only
              rw [hbeta'_eq_on_set u hu]
              by_cases hvh : v = H.head e
              · subst hvh
                simp only [Function.update_self]
                exact le_trans (hy_max u hu) hy_le_c
              · simp only [st₂, st₁, Function.update_of_ne hvh]
                exact hinv.settled_le_unsettled u hu v hv
            init_le := fun v hv ↦ le_trans (hbeta'_le v) (hinv.init_le v hv)
            popOrder_lt := hinv.popOrder_lt
            pred_spec := fun v hv ↦ by
              dsimp only at hv ⊢
              by_cases hvh : v = H.head e
              · subst hvh
                rw [Function.update_self, Function.update_self]
                refine ⟨rfl, hall_set, ?_, fun hmem ↦ (hhead_not_set hmem).elim⟩
                have hfun : (fun j ↦ (Function.update st₂.beta (H.head e) c
                    ((H.tails e).get j)).toNNReal) =
                    (fun j ↦ (st.beta ((H.tails e).get j)).toNNReal) := by
                  funext j
                  rw [hbeta'_eq_on_set _ (hall_set _ (List.get_mem _ j))]
                rw [hfun, hc_eq]
              · simp only [Function.update_of_ne hvh] at hv ⊢
                have hps := hinv.pred_spec v hv
                cases hpred : st.pred v with
                | none => simpa [st₂, st₁, hpred] using hps
                | some e' =>
                  simp only [st₂, st₁, hpred] at hps ⊢
                  refine ⟨hps.1, hps.2.1, ?_, hps.2.2.2⟩
                  rw [hps.2.2.1]
                  congr 2
                  funext j
                  rw [hbeta'_eq_on_set _ (hps.2.1 _ (List.get_mem _ j))]
            bound_sub_settled := hbound_sub_set₂
            bound_sub_tails := hbound_sub_tails₂
            bound_eq_of_not_pruned := hbound_eq₂
            rem_eq_of_not_pruned := hrem_eq₂
            pruned_spec := fun e' he' ↦ by
              dsimp only
              have hcongr : lb.infBound e' (st₂.bound e')
                  (Function.update st₂.beta (H.head e) c) =
                  lb.infBound e' (st₂.bound e') st₂.beta :=
                lb.congr_on e' (st₂.bound e') _ _ fun v hv ↦
                  hbeta'_eq_on_set v (hbound_sub_set₂ e' hv)
              rw [hcongr]
              exact le_trans (hbeta'_le (H.head e')) (hpruned₂ e' he')
            fired_rem_zero := fun e' he' ↦ by
              rcases Finset.mem_insert.mp he' with rfl | he'
              · exact ⟨he_not_pruned, by simp [st₂, hr0]⟩
              · exact hfired₂ e' he'
            relaxed_of_rem_zero := fun e' he' hrem' ↦ by
              dsimp only at hrem' ⊢
              by_cases hee : e' = e
              · subst hee
                rw [Function.update_self]
                have hfun : (fun j ↦ (Function.update st₂.beta (H.head e') c
                    ((H.tails e').get j)).toNNReal) =
                    (fun j ↦ (st.beta ((H.tails e').get j)).toNNReal) := by
                  funext j
                  rw [hbeta'_eq_on_set _ (hall_set _ (List.get_mem _ j))]
                rw [hfun, hc_eq]
              · have hrem_old : st.rem e' = 0 := by
                  simpa [st₂, st₁, Function.update_of_ne hee] using hrem'
                have hall' : ∀ t ∈ H.tails e', t ∈ st.settled := by
                  have hcard0 := hinv.rem_eq_of_not_pruned e' he'
                  rw [hrem_old] at hcard0
                  have hsub := Finset.sdiff_eq_empty_iff_subset.mp
                    (Finset.card_eq_zero.mp hcard0.symm)
                  intro t ht
                  exact hinv.bound_sub_settled e' (hsub (List.mem_toFinset.mpr ht))
                have hfun : (fun j ↦ (Function.update st₂.beta (H.head e) c
                    ((H.tails e').get j)).toNNReal) =
                    (fun j ↦ (st.beta ((H.tails e').get j)).toNNReal) := by
                  funext j
                  rw [hbeta'_eq_on_set _ (hall' _ (List.get_mem _ j))]
                rw [hfun]
                exact le_trans (hbeta'_le (H.head e')) (hinv.relaxed_of_rem_zero e' he' hrem_old)
            proc_sub := hproc₁
            closed_outside_cur := hclosed₁
            extract_eq := hinv.extract_eq
            insert_eq := by convert hins
            decrease_le := hdec
            touch_eq := htouch₁
          }, rfl, rfl, hbeta'_eq_on_set, hbeta'_le, rfl⟩
        by_cases htop : st₂.beta (H.head e) = ⊤
        · have hfilt : (Finset.univ.filter fun v ↦
              Function.update st₂.beta (H.head e) c v < ⊤) =
              insert (H.head e) (Finset.univ.filter fun v ↦ st.beta v < ⊤) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hvh : v = H.head e
            · subst hvh; simp [hc_lt_top]
            · simp [st₂, st₁, hvh]
          have hnot_mem : H.head e ∉ Finset.univ.filter (fun v ↦ st.beta v < ⊤) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt_top_iff]
            exact htop
          have hins : st₂.insertCount + 1 =
              (Finset.univ.filter fun v ↦ Function.update st₂.beta (H.head e) c v < ⊤).card := by
            rw [hfilt, Finset.card_insert_of_notMem hnot_mem]
            exact congrArg (· + 1) hinv.insert_eq
          have hdec : st₂.decreaseKeyCount ≤ (insert e st₂.fired).card := by
            rw [Finset.card_insert_of_notMem he_not_fired]
            exact Nat.le_succ_of_le hinv.decrease_le
          have hEq' : relaxEdge H costFn lb y st e =
              { st₂ with
                beta := Function.update st₂.beta (H.head e) c
                pred := Function.update st₂.pred (H.head e) (some e)
                fired := insert e st₂.fired
                insertCount := st₂.insertCount + 1 } := by
            unfold relaxEdge; dsimp only
            split_ifs <;> rfl
          rw [hEq']
          exact hcommon (st₂.insertCount + 1) st₂.decreaseKeyCount hins hdec
        · have hfilt : (Finset.univ.filter fun v ↦
              Function.update st₂.beta (H.head e) c v < ⊤) =
              Finset.univ.filter (fun v ↦ st.beta v < ⊤) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hvh : v = H.head e
            · subst hvh
              have hlt' : st.beta (H.head e) < ⊤ := lt_top_iff_ne_top.mpr htop
              simp [hc_lt_top, hlt']
            · simp [st₂, st₁, Function.update_of_ne hvh]
          have hins : st₂.insertCount =
              (Finset.univ.filter fun v ↦ Function.update st₂.beta (H.head e) c v < ⊤).card := by
            rw [hfilt]
            exact hinv.insert_eq
          have hdec : st₂.decreaseKeyCount + 1 ≤ (insert e st₂.fired).card := by
            rw [Finset.card_insert_of_notMem he_not_fired]
            exact Nat.add_le_add_right hinv.decrease_le 1
          have hEq' : relaxEdge H costFn lb y st e =
              { st₂ with
                beta := Function.update st₂.beta (H.head e) c
                pred := Function.update st₂.pred (H.head e) (some e)
                fired := insert e st₂.fired
                decreaseKeyCount := st₂.decreaseKeyCount + 1 } := by
            unfold relaxEdge; dsimp only
            split_ifs <;> rfl
          rw [hEq']
          exact hcommon st₂.insertCount (st₂.decreaseKeyCount + 1) hins hdec
      · -- `r' = 0` but `¬ (c < beta (H.head e))`
        have hEq' : relaxEdge H costFn lb y st e = { st₂ with fired := insert e st₂.fired } := by
          unfold relaxEdge; dsimp only
          split_ifs <;> rfl
        rw [hEq']
        refine ⟨{ hinv with
          bound_sub_settled := hbound_sub_set₂
          bound_sub_tails := hbound_sub_tails₂
          bound_eq_of_not_pruned := hbound_eq₂
          rem_eq_of_not_pruned := hrem_eq₂
          pruned_spec := hpruned₂
          fired_rem_zero := fun e' he' ↦ by
            rcases Finset.mem_insert.mp he' with rfl | he'
            · exact ⟨he_not_pruned, by simp [st₂, hr0]⟩
            · exact hfired₂ e' he'
          relaxed_of_rem_zero := fun e' he' hrem' ↦ by
            by_cases hee : e' = e
            · subst hee
              rw [← hc_eq]
              exact le_of_not_gt hlt
            · exact hinv.relaxed_of_rem_zero e' he'
                (by simpa [st₂, st₁, Function.update_of_ne hee] using hrem')
          proc_sub := hproc₁
          closed_outside_cur := hclosed₁
          decrease_le := by
            rw [Finset.card_insert_of_notMem he_not_fired]
            exact Nat.le_succ_of_le hinv.decrease_le
          touch_eq := htouch₁
        }, rfl, rfl, fun _ _ ↦ rfl, fun _ ↦ le_refl _, rfl⟩
    · -- `r' ≠ 0`
      have hEq' : relaxEdge H costFn lb y st e = st₂ := by
        unfold relaxEdge; dsimp only
        split_ifs <;> rfl
      rw [hEq']
      refine ⟨{ hinv with
        bound_sub_settled := hbound_sub_set₂
        bound_sub_tails := hbound_sub_tails₂
        bound_eq_of_not_pruned := hbound_eq₂
        rem_eq_of_not_pruned := hrem_eq₂
        pruned_spec := hpruned₂
        fired_rem_zero := hfired₂
        relaxed_of_rem_zero := fun e' he' hrem' ↦ by
          by_cases hee : e' = e
          · subst hee
            simp only [st₂, Function.update_self] at hrem'
            exact (hr0 hrem').elim
          · exact hinv.relaxed_of_rem_zero e' he'
              (by simpa [st₂, st₁, Function.update_of_ne hee] using hrem')
        proc_sub := hproc₁
        closed_outside_cur := hclosed₁
        touch_eq := htouch₁
      }, rfl, rfl, fun _ _ ↦ rfl, fun _ ↦ le_refl _, rfl⟩
  · -- Early-pruned branch: `¬ (lb.infBound e (st₁.bound e) st₁.beta < st₁.beta (H.head e))`
    have hEq' : relaxEdge H costFn lb y st e = { st₁ with pruned := insert e st₁.pruned } := by
      unfold relaxEdge; dsimp only
      split_ifs <;> first | rfl | contradiction
    rw [hEq']
    refine ⟨{ hinv with
      bound_eq_of_not_pruned := fun e' he' t ht ↦ by
        have hne : e' ≠ e := fun h ↦ he' (h ▸ Finset.mem_insert_self e st₁.pruned)
        have he'_old : e' ∉ st.pruned := fun h ↦ he' (Finset.mem_insert_of_mem h)
        simp only [st₁, Finset.mem_insert, Prod.mk.injEq, hne, and_false, false_or]
        exact hinv.bound_eq_of_not_pruned e' he'_old t ht
      rem_eq_of_not_pruned := fun e' he' ↦
        hinv.rem_eq_of_not_pruned e' (fun h ↦ he' (Finset.mem_insert_of_mem h))
      pruned_spec := fun e' he' ↦ by
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact le_of_not_gt hinf
        · exact hinv.pruned_spec e' he'
      fired_rem_zero := fun e' he' ↦ by
        have hfr := hinv.fired_rem_zero e' he'
        have hne : e' ≠ e := by
          intro h
          subst h
          have hcard0 : ((H.tails e').toFinset \ st.bound e').card = 0 := by
            rw [← hinv.rem_eq_of_not_pruned e' hfr.1, hfr.2]
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0)
          have hyb : y ∈ st.bound e' := hsub (List.mem_toFinset.mpr hy_tail)
          exact hnot_proc ((hinv.bound_eq_of_not_pruned e' hfr.1 y hy_tail).mp hyb)
        exact ⟨by simp [st₁, hne, hfr.1], hfr.2⟩
      relaxed_of_rem_zero := fun e' he' hrem' ↦
        hinv.relaxed_of_rem_zero e' (fun h ↦ he' (Finset.mem_insert_of_mem h)) hrem'
      proc_sub := hproc₁
      closed_outside_cur := hclosed₁
      touch_eq := htouch₁
    }, rfl, rfl, fun _ _ ↦ rfl, fun _ ↦ le_refl _, rfl⟩

/-- Master loop specification for `viterbiInsideLoop`. -/
private theorem viterbiInsideLoop_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (adj : V → List E) (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e)
    (X : Finset V) (initCost : V → ℝ≥0) :
    ∀ (fuel : ℕ) (st : ViterbiInsideState V E),
      ViterbiInsideInv H costFn lb X initCost none st →
      Fintype.card V - st.settled.card ≤ fuel →
      let st' := viterbiInsideLoop H costFn lb adj fuel st
      ViterbiInsideInv H costFn lb X initCost none st' ∧
      (∀ v : V, st'.beta v < ⊤ ↔ v ∈ st'.settled)
  | 0, st, hinv, hfuel => by
    dsimp only [viterbiInsideLoop]
    have hcard : st.settled.card = Fintype.card V := by
      have hle := Finset.card_le_univ st.settled
      omega
    have huniv : st.settled = Finset.univ := Finset.eq_univ_of_card st.settled hcard
    refine ⟨hinv, fun v ↦ ⟨fun _ ↦ by rw [huniv]; exact Finset.mem_univ v,
      fun hv ↦ hinv.settled_finite v hv⟩⟩
  | fuel + 1, st, hinv, hfuel => by
    classical
    dsimp only [viterbiInsideLoop]
    set Q := Finset.univ.filter fun v ↦ v ∉ st.settled ∧ st.beta v < ⊤
    split_ifs with hQ
    · let y := pickMin Q st.beta hQ
      have hy_mem_Q : y ∈ Q := pickMin_mem Q st.beta hQ
      have hy_not_set : y ∉ st.settled := (Finset.mem_filter.mp hy_mem_Q).2.1
      have hy_fin : st.beta y < ⊤ := (Finset.mem_filter.mp hy_mem_Q).2.2
      have hy_min : ∀ v ∉ st.settled, st.beta y ≤ st.beta v := by
        intro v hv
        by_cases hvf : st.beta v < ⊤
        · exact pickMin_le Q st.beta hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hvf⟩)
        · have htop : st.beta v = ⊤ := by rwa [not_lt_top_iff] at hvf
          rw [htop]
          exact le_top
      have hy_opt : ∀ p : HyperpathTree H (X : Set V) y,
          st.beta y ≤ ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) :=
        fun p ↦ min_unsettled_le_costGen hsup hinv hy_min hy_not_set p
      let st₀ : ViterbiInsideState V E :=
        { st with
          settled := insert y st.settled
          popOrder := Function.update st.popOrder y st.settled.card
          extractCount := st.extractCount + 1 }
      have hcard₀ : st₀.settled.card = st.settled.card + 1 :=
        Finset.card_insert_of_notMem hy_not_set
      have hinv₀ : ViterbiInsideInv H costFn lb X initCost (some y) st₀ :=
        { settled_finite := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hy_fin
            · exact hinv.settled_finite u hu
          settled_optimal := fun u hu p ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hy_opt p
            · exact hinv.settled_optimal u hu p
          settled_le_unsettled := fun u hu v hv ↦ by
            have hv_old : v ∉ st.settled := fun h ↦ hv (Finset.mem_insert_of_mem h)
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hy_min v hv_old
            · exact hinv.settled_le_unsettled u hu v hv_old
          init_le := hinv.init_le
          popOrder_lt := fun u hu ↦ by
            rw [hcard₀]
            rcases Finset.mem_insert.mp hu with rfl | hu
            · simp [st₀]
            · have hne : u ≠ y := fun h ↦ hy_not_set (h ▸ hu)
              simp only [st₀, Function.update_of_ne hne]
              exact Nat.lt_succ_of_lt (hinv.popOrder_lt u hu)
          pred_spec := fun v hv ↦ by
            have hps := hinv.pred_spec v hv
            cases hpred : st.pred v with
            | none => simpa [st₀, hpred] using hps
            | some e =>
              simp only [st₀, hpred] at hps ⊢
              refine ⟨hps.1, fun t ht ↦ Finset.mem_insert_of_mem (hps.2.1 t ht), hps.2.2.1, ?_⟩
              intro hv_in t ht
              have ht_old : t ∈ st.settled := hps.2.1 t ht
              have ht_ne_y : t ≠ y := fun h ↦ hy_not_set (h ▸ ht_old)
              simp only [Function.update_of_ne ht_ne_y]
              rcases Finset.mem_insert.mp hv_in with rfl | hv_old
              · simp only [Function.update_self]
                exact hinv.popOrder_lt t ht_old
              · have hv_ne_y : v ≠ y := fun h ↦ hy_not_set (h ▸ hv_old)
                simp only [Function.update_of_ne hv_ne_y]
                exact hps.2.2.2 hv_old t ht
          bound_sub_settled := fun e t ht ↦ Finset.mem_insert_of_mem (hinv.bound_sub_settled e ht)
          bound_sub_tails := hinv.bound_sub_tails
          bound_eq_of_not_pruned := hinv.bound_eq_of_not_pruned
          rem_eq_of_not_pruned := hinv.rem_eq_of_not_pruned
          pruned_spec := hinv.pruned_spec
          fired_rem_zero := hinv.fired_rem_zero
          relaxed_of_rem_zero := hinv.relaxed_of_rem_zero
          proc_sub := fun p hp ↦
            ⟨Finset.mem_insert_of_mem (hinv.proc_sub p hp).1, (hinv.proc_sub p hp).2⟩
          closed_outside_cur := fun u hu hne e he ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact (hne rfl).elim
            · exact hinv.closed_outside_cur u hu (by simp) e he
          extract_eq := by rw [hcard₀]; exact congrArg (· + 1) hinv.extract_eq
          insert_eq := hinv.insert_eq
          decrease_le := hinv.decrease_le
          touch_eq := hinv.touch_eq }
      have hy_max₀ : ∀ u ∈ st₀.settled, st₀.beta u ≤ st₀.beta y := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_refl _
        · exact hinv.settled_le_unsettled u hu y hy_not_set
      -- Inner fold over `adj y`
      have hfold : ∀ (es : List E) (acc : ViterbiInsideState V E),
          es.Nodup →
          (∀ e ∈ es, y ∈ H.tails e) →
          (∀ e ∈ es, (y, e) ∉ acc.processed) →
          ViterbiInsideInv H costFn lb X initCost (some y) acc →
          acc.settled = st₀.settled →
          (∀ u ∈ acc.settled, acc.beta u ≤ acc.beta y) →
          let acc' := es.foldl (relaxEdge H costFn lb y) acc
          ViterbiInsideInv H costFn lb X initCost (some y) acc' ∧
          acc'.settled = acc.settled ∧
          acc.processed ⊆ acc'.processed ∧
          (∀ e ∈ es, (y, e) ∈ acc'.processed) := by
        intro es
        induction es with
        | nil =>
          intro acc _ _ _ hacc _ _
          exact ⟨hacc, rfl, Finset.Subset.refl _, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
        | cons e₀ es' ih =>
          intro acc hnd htails hnot hacc hset hmax
          rw [List.nodup_cons] at hnd
          have hstep := relaxEdge_inv hsup hacc
            (by rw [hset]; exact Finset.mem_insert_self y st.settled)
            hmax (htails e₀ (List.mem_cons_self)) (hnot e₀ (List.mem_cons_self))
          let acc₁ := relaxEdge H costFn lb y acc e₀
          have hnot' : ∀ e' ∈ es', (y, e') ∉ acc₁.processed := by
            intro e' he' hmem
            rw [hstep.2.2.2.2.2, Finset.mem_insert] at hmem
            rcases hmem with heq | hmem
            · exact hnd.1 ((Prod.mk.inj heq).2 ▸ he')
            · exact hnot e' (List.mem_cons_of_mem _ he') hmem
          have hmax₁ : ∀ u ∈ acc₁.settled, acc₁.beta u ≤ acc₁.beta y := by
            intro u hu
            rw [hstep.2.1] at hu
            rw [hstep.2.2.2.1 u hu,
              hstep.2.2.2.1 y (by rw [hset]; exact Finset.mem_insert_self y st.settled)]
            exact hmax u hu
          have hrec := ih acc₁ hnd.2
            (fun e' he' ↦ htails e' (List.mem_cons_of_mem _ he'))
            hnot' hstep.1 (hstep.2.1.trans hset) hmax₁
          refine ⟨hrec.1, hrec.2.1.trans hstep.2.1, ?_, fun e' he' ↦ ?_⟩
          · intro p hp
            exact hrec.2.2.1 (by rw [hstep.2.2.2.2.2]; exact Finset.mem_insert_of_mem hp)
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact hrec.2.2.1 (by rw [hstep.2.2.2.2.2]; exact Finset.mem_insert_self _ _)
            · exact hrec.2.2.2 e' he'
      have hnot_init : ∀ e ∈ adj y, (y, e) ∉ st₀.processed := by
        intro e _ hmem
        exact hy_not_set (hinv.proc_sub (y, e) hmem).1
      have hres := hfold (adj y) st₀ (hadj_nodup y) (fun e he ↦ (hadj_mem y e).mp he)
        hnot_init hinv₀ rfl hy_max₀
      let st₁ := (adj y).foldl (relaxEdge H costFn lb y) st₀
      have hinv₁ : ViterbiInsideInv H costFn lb X initCost none st₁ :=
        { settled_finite := hres.1.settled_finite
          settled_optimal := hres.1.settled_optimal
          settled_le_unsettled := hres.1.settled_le_unsettled
          init_le := hres.1.init_le
          popOrder_lt := hres.1.popOrder_lt
          pred_spec := hres.1.pred_spec
          bound_sub_settled := hres.1.bound_sub_settled
          bound_sub_tails := hres.1.bound_sub_tails
          bound_eq_of_not_pruned := hres.1.bound_eq_of_not_pruned
          rem_eq_of_not_pruned := hres.1.rem_eq_of_not_pruned
          pruned_spec := hres.1.pruned_spec
          fired_rem_zero := hres.1.fired_rem_zero
          relaxed_of_rem_zero := hres.1.relaxed_of_rem_zero
          proc_sub := hres.1.proc_sub
          closed_outside_cur := fun u hu _ e he ↦ by
            by_cases huy : u = y
            · subst huy
              exact hres.2.2.2 e ((hadj_mem y e).mpr he)
            · exact hres.1.closed_outside_cur u hu (fun h ↦ huy (Option.some.inj h).symm) e he
          extract_eq := hres.1.extract_eq
          insert_eq := hres.1.insert_eq
          decrease_le := hres.1.decrease_le
          touch_eq := hres.1.touch_eq }
      have hfuel₁ : Fintype.card V - st₁.settled.card ≤ fuel := by
        rw [hres.2.1, hcard₀]
        omega
      exact viterbiInsideLoop_spec H costFn hsup lb adj hadj_nodup hadj_mem X initCost
        fuel st₁ hinv₁ hfuel₁
    · refine ⟨hinv, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ hinv.settled_finite v hv⟩⟩
      by_contra hnot
      exact hQ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot, hv⟩⟩

/-- Reconstruct an optimal hyperpath-tree following `st.pred` from the `pred_spec` invariant,
terminating strictly by `st.popOrder` even in the presence of zero-cost cycles. -/
private theorem reconstruct_of_pred_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E}
    {costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0}
    {lb : CostLowerBound H costFn} {X : Finset V} {initCost : V → ℝ≥0}
    {st : ViterbiInsideState V E}
    (hinv : ViterbiInsideInv H costFn lb X initCost none st)
    (v : V) (hv : v ∈ st.settled) :
    ∃ p : HyperpathTree H (X : Set V) v,
      FollowsPred st.pred p ∧
      ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) = st.beta v := by
  -- Strong induction on `n = st.popOrder v`
  suffices h : ∀ (n : ℕ) (u : V), u ∈ st.settled → st.popOrder u = n →
      ∃ p : HyperpathTree H (X : Set V) u,
        FollowsPred st.pred p ∧
        ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) = st.beta u from
    h (st.popOrder v) v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hord
    have hps := hinv.pred_spec u (hinv.settled_finite u hu)
    cases hpred : st.pred u with
    | none =>
      simp only [hpred] at hps
      refine ⟨.source hps.1, ?_, ?_⟩
      · exact hpred
      · simpa [HyperpathTree.costGen_source] using hps.2.symm
    | some e =>
      simp only [hpred] at hps
      rcases hps with ⟨he_head, htails_set, hbeta_eq, hord_lt⟩
      have hch_ex : ∀ j : Fin (H.tails e).length,
          ∃ q : HyperpathTree H (X : Set V) ((H.tails e).get j),
            FollowsPred st.pred q ∧
            ((q.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) = st.beta ((H.tails e).get j) := by
        intro j
        have ht_mem : (H.tails e).get j ∈ H.tails e := List.get_mem _ j
        have ht_set : (H.tails e).get j ∈ st.settled := htails_set _ ht_mem
        have ht_lt : st.popOrder ((H.tails e).get j) < n := hord ▸ hord_lt hu _ ht_mem
        exact ih _ ht_lt _ ht_set rfl
      classical
      let ch : ∀ j : Fin (H.tails e).length, HyperpathTree H (X : Set V) ((H.tails e).get j) :=
        fun j ↦ (hch_ex j).choose
      have hch_pred : ∀ j, FollowsPred st.pred (ch j) := fun j ↦ (hch_ex j).choose_spec.1
      have hch_cost : ∀ j, (((ch j).costGen costFn initCost : ℝ≥0) : ℝ≥0∞) =
          st.beta ((H.tails e).get j) := fun j ↦ (hch_ex j).choose_spec.2
      refine ⟨he_head ▸ HyperpathTree.edge e ch, ?_, ?_⟩
      · rw [followsPred_cast_iff]
        exact ⟨he_head.symm ▸ hpred, hch_pred⟩
      · rw [HyperpathTree.costGen_cast, HyperpathTree.costGen_edge, hbeta_eq]
        congr 2
        funext j
        rw [← hch_cost j, ENNReal.toNNReal_coe]

/-- **Optimality of Algorithm 2 (`main.tex:574-580`)**: under `HasNonemptyTails` and superior
cost functions `IsSuperior (costFn e)`, `viterbiInsideWithAdj` computes the exact minimum inside
cost $\beta[v] = \beta^*[v]$ for every vertex $v \in V$. -/
theorem viterbiInsideWithAdj_beta_eq_insideCost [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (adj : V → List E) (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e)
    (X : Finset V) (initCost : V → ℝ≥0) (v : V) :
    (viterbiInsideWithAdj H costFn lb adj X initCost).beta v =
      insideCost H costFn (X : Set V) initCost v := by
  have hspec := viterbiInsideLoop_spec H costFn hsup lb adj hadj_nodup hadj_mem X initCost
    (Fintype.card V) (viterbiInsideInit H X initCost)
    (viterbiInsideInit_inv H hne costFn lb X initCost) (by simp [viterbiInsideInit])
  dsimp only [viterbiInsideWithAdj]
  set st := viterbiInsideLoop H costFn lb adj (Fintype.card V) (viterbiInsideInit H X initCost)
  rcases hspec with ⟨hinv, hdone⟩
  by_cases hv : v ∈ st.settled
  · apply le_antisymm
    · exact le_iInf fun p ↦ hinv.settled_optimal v hv p
    · rcases reconstruct_of_pred_spec hinv v hv with ⟨p, _, hp⟩
      rw [← hp]
      exact insideCost_le_costGen H costFn (X : Set V) initCost p
  · have htop : st.beta v = ⊤ := by
      by_contra hne_top
      exact hv ((hdone v).mp (lt_top_iff_ne_top.mpr hne_top))
    have hnot_reach : ¬ Hyperpath H (X : Set V) v := by
      intro hreach
      have hall_set : ∀ w : V, Hyperpath H (X : Set V) w → w ∈ st.settled := by
        intro w hw
        induction hw with
        | @base u hu =>
          exact (hdone u).mp (lt_of_le_of_lt (hinv.init_le u hu) ENNReal.coe_lt_top)
        | step e _ ih =>
          have hrel := edge_relaxed_of_inv hinv e ih
          exact (hdone (H.head e)).mp (lt_of_le_of_lt hrel ENNReal.coe_lt_top)
      exact hv (hall_set v hreach)
    rw [htop, (insideCost_eq_top_iff H costFn (X : Set V) initCost v).mpr hnot_reach]

/-- **Optimal Predecessor Tree Reconstruction (`main.tex:576-579`)**: for every reachable vertex
$v$ ($X \leadsto_H v$), following the predecessor map `pred` ($\pi$) output by
`viterbiInsideWithAdj` yields a concrete hyperpath-tree $p : X \leadsto_H v$ attaining the exact
minimum inside cost $\beta^*[v]$. -/
theorem viterbiInsideWithAdj_pred_optimal_tree [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (adj : V → List E) (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e)
    (X : Finset V) (initCost : V → ℝ≥0) {v : V} (hv : Hyperpath H (X : Set V) v) :
    let st := viterbiInsideWithAdj H costFn lb adj X initCost
    ∃ p : HyperpathTree H (X : Set V) v,
      FollowsPred st.pred p ∧
      ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) =
        insideCost H costFn (X : Set V) initCost v := by
  have hspec := viterbiInsideLoop_spec H costFn hsup lb adj hadj_nodup hadj_mem X initCost
    (Fintype.card V) (viterbiInsideInit H X initCost)
    (viterbiInsideInit_inv H hne costFn lb X initCost) (by simp [viterbiInsideInit])
  have hbeta := viterbiInsideWithAdj_beta_eq_insideCost H hne costFn hsup lb adj hadj_nodup
    hadj_mem X initCost v
  have hv_lt : (viterbiInsideWithAdj H costFn lb adj X initCost).beta v < ⊤ := by
    rw [hbeta, insideCost_lt_top_iff]
    exact hv
  have hv_set : v ∈ (viterbiInsideWithAdj H costFn lb adj X initCost).settled :=
    (hspec.2 v).mp hv_lt
  rcases reconstruct_of_pred_spec hspec.1 v hv_set with ⟨p, hpred, hcost⟩
  exact ⟨p, hpred, hcost.trans hbeta⟩

/-- **Priority-Queue Operation Bounds for Algorithm 2 (`main.tex:580-582`)**:
`extractCount ≤ |V|`, `insertCount ≤ |V|`, `decreaseKeyCount ≤ |E|`, and
`edgeTouchCount ≤ ∑_e |T_e|`, yielding $O(n \lg n + t)$ with a Fibonacci heap and
$O(m \lg n + t)$ with a binary heap. -/
theorem viterbiInsideWithAdj_op_bounds [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (adj : V → List E) (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e)
    (X : Finset V) (initCost : V → ℝ≥0) :
    let st := viterbiInsideWithAdj H costFn lb adj X initCost
    st.extractCount ≤ Fintype.card V ∧
    st.insertCount ≤ Fintype.card V ∧
    st.decreaseKeyCount ≤ Fintype.card E ∧
    st.edgeTouchCount ≤ ∑ e : E, (H.tails e).toFinset.card := by
  classical
  have hspec := viterbiInsideLoop_spec H costFn hsup lb adj hadj_nodup hadj_mem X initCost
    (Fintype.card V) (viterbiInsideInit H X initCost)
    (viterbiInsideInit_inv H hne costFn lb X initCost) (by simp [viterbiInsideInit])
  dsimp only [viterbiInsideWithAdj]
  set st := viterbiInsideLoop H costFn lb adj (Fintype.card V) (viterbiInsideInit H X initCost)
  have hinv := hspec.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv.extract_eq]
    exact Finset.card_le_univ _
  · rw [hinv.insert_eq]
    exact Finset.card_le_univ _
  · exact le_trans hinv.decrease_le (Finset.card_le_univ _)
  · rw [hinv.touch_eq]
    let S : Finset (V × E) :=
      (Finset.univ.sigma fun e : E ↦ (H.tails e).toFinset).image fun p ↦ (p.2, p.1)
    have hsub : st.processed ⊆ S := by
      intro p hp
      simp only [S, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, List.mem_toFinset,
        true_and]
      exact ⟨⟨p.2, p.1⟩, (hinv.proc_sub p hp).2, rfl⟩
    calc st.processed.card ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.sigma fun e : E ↦ (H.tails e).toFinset).card := Finset.card_image_le
      _ = ∑ e : E, (H.tails e).toFinset.card := Finset.card_sigma _ _

/-- **Optimality of Algorithm 2 (`viterbiInside`) with canonical adjacency `defaultOutAdj H`**. -/
theorem viterbiInside_beta_eq_insideCost [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (X : Finset V) (initCost : V → ℝ≥0) (v : V) :
    (viterbiInside H costFn lb X initCost).beta v =
      insideCost H costFn (X : Set V) initCost v :=
  viterbiInsideWithAdj_beta_eq_insideCost H hne costFn hsup lb (defaultOutAdj H)
    (defaultOutAdj_nodup H) (mem_defaultOutAdj_iff H) X initCost v

/-- **Optimal Predecessor Tree Reconstruction for `viterbiInside`**. -/
theorem viterbiInside_pred_optimal_tree [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (X : Finset V) (initCost : V → ℝ≥0) {v : V} (hv : Hyperpath H (X : Set V) v) :
    let st := viterbiInside H costFn lb X initCost
    ∃ p : HyperpathTree H (X : Set V) v,
      FollowsPred st.pred p ∧
      ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) =
        insideCost H costFn (X : Set V) initCost v :=
  viterbiInsideWithAdj_pred_optimal_tree H hne costFn hsup lb (defaultOutAdj H)
    (defaultOutAdj_nodup H) (mem_defaultOutAdj_iff H) X initCost hv

/-- **Priority-Queue Operation Bounds for `viterbiInside`**. -/
theorem viterbiInside_op_bounds [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (lb : CostLowerBound H costFn)
    (X : Finset V) (initCost : V → ℝ≥0) :
    let st := viterbiInside H costFn lb X initCost
    st.extractCount ≤ Fintype.card V ∧
    st.insertCount ≤ Fintype.card V ∧
    st.decreaseKeyCount ≤ Fintype.card E ∧
    st.edgeTouchCount ≤ ∑ e : E, (H.tails e).toFinset.card :=
  viterbiInsideWithAdj_op_bounds H hne costFn hsup lb (defaultOutAdj H)
    (defaultOutAdj_nodup H) (mem_defaultOutAdj_iff H) X initCost

/-- **Semantic Attainment of Inside Cost**: on any finite hypergraph with nonempty tails and
superior cost functions, every reachable vertex `v` admits a hyperpath-tree attaining the exact
infimum `insideCost H costFn X initCost v`. -/
theorem exists_optimal_hyperpathTree [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (hsup : ∀ e, IsSuperior (costFn e))
    (X : Set V) (initCost : V → ℝ≥0) {v : V} (hv : Hyperpath H X v) :
    ∃ p : HyperpathTree H X v,
      ((p.costGen costFn initCost : ℝ≥0) : ℝ≥0∞) = insideCost H costFn X initCost v := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype E
  let Xf : Finset V := X.toFinset
  have hXf : (Xf : Set V) = X := Set.coe_toFinset X
  have hv' : Hyperpath H (Xf : Set V) v := hXf.symm ▸ hv
  rcases viterbiInside_pred_optimal_tree H hne costFn hsup (trivialLowerBound H costFn)
      Xf initCost hv' with ⟨p, _, hp⟩
  refine ⟨hXf ▸ p, ?_⟩
  have hcast : ∀ {S₁ S₂ : Set V} (h : S₁ = S₂) (q : HyperpathTree H S₁ v),
      (h ▸ q).costGen costFn initCost = q.costGen costFn initCost := by
    intro _ _ h _; subst h; rfl
  have hcost : insideCost H costFn (Xf : Set V) initCost v = insideCost H costFn X initCost v := by
    rw [hXf]
  rw [hcast hXf p, hp, hcost]

/-- **Bellman Inequality for Additive Inside Costs**: for every hyperarc `e`,
$\beta^*[h_e] \le l_e + \sum_{j} \beta^*[t_{e,j}]$. -/
theorem insideCost_le_additive_edge [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails)
    (length : E → ℝ≥0) (X : Set V) (initCost : V → ℝ≥0) (e : E) :
    insideCost H (additiveCostFn H length) X initCost (H.head e) ≤
      (length e : ℝ≥0∞) +
        ∑ j : Fin (H.tails e).length,
          insideCost H (additiveCostFn H length) X initCost ((H.tails e).get j) := by
  by_cases hall : ∀ j : Fin (H.tails e).length, Hyperpath H X ((H.tails e).get j)
  · classical
    have hopt : ∀ j : Fin (H.tails e).length,
        ∃ q : HyperpathTree H X ((H.tails e).get j),
          ((q.costGen (additiveCostFn H length) initCost : ℝ≥0) : ℝ≥0∞) =
            insideCost H (additiveCostFn H length) X initCost ((H.tails e).get j) :=
      fun j ↦ exists_optimal_hyperpathTree H hne (additiveCostFn H length)
        (isSuperior_additiveCostFn H length) X initCost (hall j)
    let ch : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j) :=
      fun j ↦ (hopt j).choose
    have hch : ∀ j, (((ch j).costGen (additiveCostFn H length) initCost : ℝ≥0) : ℝ≥0∞) =
        insideCost H (additiveCostFn H length) X initCost ((H.tails e).get j) :=
      fun j ↦ (hopt j).choose_spec
    have hle := insideCost_le_costGen H (additiveCostFn H length) X initCost (.edge e ch)
    simpa [HyperpathTree.costGen_edge, additiveCostFn, ENNReal.coe_add, coe_finset_sum_nnreal,
      hch] using hle
  · push Not at hall
    rcases hall with ⟨j, hj⟩
    have htop : insideCost H (additiveCostFn H length) X initCost ((H.tails e).get j) = ⊤ :=
      (insideCost_eq_top_iff H _ X initCost _).mpr hj
    have hsum : ∑ i : Fin (H.tails e).length,
        insideCost H (additiveCostFn H length) X initCost ((H.tails e).get i) = ⊤ := by
      refine eq_top_iff.mpr (le_trans (le_of_eq htop.symm) ?_)
      exact Finset.single_le_sum
        (f := fun i : Fin (H.tails e).length ↦
          insideCost H (additiveCostFn H length) X initCost ((H.tails e).get i))
        (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    rw [hsum, add_top]
    exact le_top

/-- With empty source set `∅`, Algorithm 2 leaves every vertex at distance `⊤`. -/
theorem viterbiInside_empty_sources [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E)
    (costFn : ∀ e : E, (Fin (H.tails e).length → ℝ≥0) → ℝ≥0)
    (lb : CostLowerBound H costFn) (initCost : V → ℝ≥0) (v : V) :
    (viterbiInside H costFn lb ∅ initCost).beta v = ⊤ := by
  classical
  dsimp only [viterbiInside, viterbiInsideWithAdj]
  cases Fintype.card V with
  | zero => simp [viterbiInsideLoop, viterbiInsideInit]
  | succ n =>
    dsimp only [viterbiInsideLoop]
    split_ifs with hQ
    · rcases hQ with ⟨w, hw⟩; simp [viterbiInsideInit] at hw
    · simp [viterbiInsideInit]

end Algorithm2

end Papers.arxiv_1502_02328
