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
public import Papers.arxiv_1502_02328.ViterbiInside

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Outside Costs (Algorithm 4: `ViterbiOutside`)

This module formalizes Algorithm 4 (`ViterbiOutside`, `main.tex`,
lines 696–820, `arXiv:1502.02328`) of Jonathan Graehl's *Context-free Algorithms*:

- **Reversed monadic edge cost (`costExcept`) and outside paths (`OutsidePath`, `outsideCost`)**:
  exact formalization of holding out one tail position $j$ from an additive hyperarc
  (`costExcept_add_beta`, `costExcept_eq_of_get_eq`, avoiding $\infty - \infty$ in `main.tex:807`),
  monadic paths from destination $y$ down to $v$, and semantic minimum outside cost $\alpha^*[v]$.
- **Algorithm 4 (`ViterbiOutside`, `main.tex:745-820`)**: Dijkstra's algorithm on the reversed
  monadic graph (`viterbiOutsideWithAdj`, `viterbiOutside`, with the corrected edge-index reverse
  adjacency list and $\alpha[t] = \infty$ insertion test noted in `README.md`
  `## Formalization Notes`), proving exact optimality (`viterbiOutside_alpha_eq_outsideCost`),
  optimal outside-path reconstruction along $\psi$ (`viterbiOutside_psi_optimal_path`),
  semantic attainment (`exists_optimal_outsidePath`), and operation count bounds
  (`viterbiOutside_op_bounds`: $\le n$ extracts, $\le n$ inserts, $\le \sum_e |T_e|$
  decrease-keys and relaxations — $O(n \lg n + t)$ with a Fibonacci heap and $O(t \lg n)$ with a
  binary heap).
-/

public section

namespace Papers.arxiv_1502_02328

open scoped ENNReal NNReal

universe u v

/-! ### Reversed Monadic Edge Costs (`costExcept`) and Outside Paths -/

section OutsideSemantics

variable {V : Type u} {E : Type v}

/-- Sibling-completion edge weight `COSTEXCEPT_β(e, j)` (`main.tex:700-706, 763, 807`): the cost
of taking hyperarc `e` together with the default inside costs `beta` of all sibling tail
occurrences other than position `j`. Computing this directly as a sum over `univ.erase j` avoids
the $\infty - \infty$ hazard of `c - β[t]` in `main.tex:807`. -/
@[expose]
noncomputable def costExcept (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) (e : E) (j : Fin (H.tails e).length) : ℝ≥0∞ :=
  (length e : ℝ≥0∞) + ∑ i ∈ Finset.univ.erase j, beta ((H.tails e).get i)

/-- Expansion of `costExcept` as edge length plus the sum of sibling inside costs. -/
theorem costExcept_eq_add_sum (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) (e : E) (j : Fin (H.tails e).length) :
    costExcept H length beta e j =
      (length e : ℝ≥0∞) + ∑ i ∈ Finset.univ.erase j, beta ((H.tails e).get i) :=
  rfl

/-- Adding back `beta ((H.tails e).get j)` to `costExcept H length beta e j` yields the full
edge inside cost $l_e + \sum_i \beta[t_{e,i}]$ (`main.tex:803, 807`). -/
theorem costExcept_add_beta (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) (e : E) (j : Fin (H.tails e).length) :
    costExcept H length beta e j + beta ((H.tails e).get j) =
      (length e : ℝ≥0∞) + ∑ i : Fin (H.tails e).length, beta ((H.tails e).get i) := by
  simp only [costExcept, add_assoc]
  congr 1
  rw [add_comm]
  exact Finset.add_sum_erase Finset.univ (fun i ↦ beta ((H.tails e).get i)) (Finset.mem_univ j)

/-- `costExcept` depends only on the tail vertex `(H.tails e).get j`, not on which occurrence
position `j` of a repeated tail is held out (`main.tex:805-807`). -/
theorem costExcept_eq_of_get_eq (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) (e : E) {j₁ j₂ : Fin (H.tails e).length}
    (hget : (H.tails e).get j₁ = (H.tails e).get j₂) :
    costExcept H length beta e j₁ = costExcept H length beta e j₂ := by
  by_cases hjj : j₁ = j₂
  · subst hjj; rfl
  · simp only [costExcept]
    congr 1
    have h1 : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j₂⟩
    have h2 : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ j₁⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, hget]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [Finset.mem_erase, and_comm]

/-- A reversed monadic path from destination `y` down to vertex `v` in the monadified reversed
hypergraph (`main.tex:697-706`): either empty (`y = v`) or extending a path to `H.head e` by
descending to tail position `j` of hyperarc `e`. -/
inductive OutsidePath (H : OrderedHypergraph V E) (y : V) : V → Type (max u v)
  /-- Empty outside path at the destination `y`. -/
  | nil : OutsidePath H y y
  /-- One reversed monadic step from `u = H.head e` down to tail occurrence `j` of `e`. -/
  | step {u : V} (q : OutsidePath H y u) (e : E) (he : H.head e = u)
      (j : Fin (H.tails e).length) : OutsidePath H y ((H.tails e).get j)

namespace OutsidePath

/-- Total weight of a reversed monadic path under edge lengths `length` and sibling inside costs
`beta` (`main.tex:702-706`). -/
noncomputable def weight {H : OrderedHypergraph V E} (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    {y : V} : ∀ {v : V}, OutsidePath H y v → ℝ≥0∞
  | _, .nil => 0
  | _, .step q e _ j => q.weight length beta + costExcept H length beta e j

/-- Weight of the empty outside path is `0`. -/
@[simp]
theorem weight_nil {H : OrderedHypergraph V E} (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y : V) :
    (OutsidePath.nil (H := H) (y := y)).weight length beta = 0 := by
  rfl

/-- Weight of a single step adds `costExcept`. -/
@[simp]
theorem weight_step {H : OrderedHypergraph V E} (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    {y u : V} (q : OutsidePath H y u) (e : E) (he : H.head e = u) (j : Fin (H.tails e).length) :
    (q.step e he j).weight length beta = q.weight length beta + costExcept H length beta e j := by
  rfl

/-- Casting the endpoint of an `OutsidePath` preserves its weight. -/
@[simp]
theorem weight_cast {H : OrderedHypergraph V E} (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    {y v₁ v₂ : V} (h : v₁ = v₂) (q : OutsidePath H y v₁) :
    (h ▸ q).weight length beta = q.weight length beta := by
  subst h; rfl

/-- Concatenate two outside paths `y → u` and `u → v`. -/
def trans {H : OrderedHypergraph V E} {y u : V} (q₁ : OutsidePath H y u) :
    ∀ {v : V}, OutsidePath H u v → OutsidePath H y v
  | _, .nil => q₁
  | _, .step q₂ e he j => (q₁.trans q₂).step e he j

/-- Concatenation of outside paths adds their weights. -/
@[simp]
theorem weight_trans {H : OrderedHypergraph V E} (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    {y u v : V} (q₁ : OutsidePath H y u) (q₂ : OutsidePath H u v) :
    (q₁.trans q₂).weight length beta = q₁.weight length beta + q₂.weight length beta := by
  induction q₂ with
  | nil => simp [trans]
  | step q₂ e he j ih =>
    simp [trans, ih, add_assoc]

/-- Predicate stating that outside path `q` follows the parent-edge pointer map `psi` ($\psi$)
output by Algorithm 4 (`main.tex:777-779`). -/
def FollowsPsi {H : OrderedHypergraph V E} (psi : V → Option E) {y : V} :
    ∀ {v : V}, OutsidePath H y v → Prop
  | _, .nil => True
  | _, .step q e _ j => psi ((H.tails e).get j) = some e ∧ q.FollowsPsi psi

/-- Casting the endpoint of an `OutsidePath` preserves `FollowsPsi`. -/
@[simp]
theorem followsPsi_cast_iff {H : OrderedHypergraph V E} (psi : V → Option E)
    {y v₁ v₂ : V} (h : v₁ = v₂) (q : OutsidePath H y v₁) :
    (h ▸ q).FollowsPsi psi ↔ q.FollowsPsi psi := by
  subst h; rfl

end OutsidePath

/-- Semantic minimum outside cost $\alpha^*[v] = \inf \{ w(q) \mid q : \text{OutsidePath } y\, v \}$
in `ℝ≥0∞` (`main.tex:724-728, 777-779`). -/
noncomputable def outsideCost (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) (y v : V) : ℝ≥0∞ :=
  ⨅ q : OutsidePath H y v, q.weight length beta

/-- `outsideCost` is bounded above by the weight of any `OutsidePath H y v`. -/
theorem outsideCost_le_weight (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) {y v : V} (q : OutsidePath H y v) :
    outsideCost H length beta y v ≤ q.weight length beta :=
  iInf_le (fun q' : OutsidePath H y v ↦ q'.weight length beta) q

/-- The outside cost of the destination vertex `y` is always `0` (`main.tex:796`). -/
@[simp]
theorem outsideCost_self (H : OrderedHypergraph V E) (length : E → ℝ≥0)
    (beta : V → ℝ≥0∞) (y : V) :
    outsideCost H length beta y y = 0 :=
  le_antisymm
    (by simpa using outsideCost_le_weight H length beta (OutsidePath.nil (H := H) (y := y)))
    zero_le

end OutsideSemantics

/-! ### Algorithm 4 (`ViterbiOutside`, `main.tex:745-820`) -/

section Algorithm4

variable {V : Type u} {E : Type v}

/-- Mutable state of Algorithm 4 (`ViterbiOutside`, `main.tex:784-817`), tracking current outside
distances `alpha` ($\alpha$), parent-edge pointers `psi` ($\psi$), settled vertices `settled`,
extraction order `popOrder`, processed hyperarcs `processedEdges`, and exact priority-queue
operation counters. -/
structure ViterbiOutsideState (V : Type u) (E : Type v) where
  /-- Current upper bound $\alpha[v]$ on the outside cost of vertex `v`. -/
  alpha : V → ℝ≥0∞
  /-- Parent hyperarc $\psi[v]$ used to reach `y` from `v` (`none` if unreached or `v = y`). -/
  psi : V → Option E
  /-- Vertices already extracted from the priority queue $Q$. -/
  settled : Finset V
  /-- Order index at which each settled vertex was extracted from $Q$. -/
  popOrder : V → ℕ
  /-- Hyperarcs whose head has been settled and whose tails have all been relaxed. -/
  processedEdges : Finset E
  /-- Number of `EXTRACT-MIN` operations executed. -/
  extractCount : ℕ
  /-- Number of `INSERT` operations executed (including initial insertion of `y`). -/
  insertCount : ℕ
  /-- Number of `DECREASE-KEY` operations executed. -/
  decreaseKeyCount : ℕ
  /-- Number of tail-relaxation steps executed in the inner loop (`main.tex:805-814`). -/
  edgeTouchCount : ℕ

/-- Initial state of Algorithm 4 (`main.tex:785-798`). -/
noncomputable def viterbiOutsideInit [DecidableEq V] (y : V) : ViterbiOutsideState V E where
  alpha v := if v = y then 0 else ⊤
  psi _ := none
  settled := ∅
  popOrder _ := 0
  processedEdges := ∅
  extractCount := 0
  insertCount := 1
  decreaseKeyCount := 0
  edgeTouchCount := 0

/-- Relax one tail position `j` of hyperarc `e` (whose head `x = H.head e` was just extracted),
using `costExcept H length beta e j` and the corrected `α[t] = ⊤` insert/decrease-key test
(`main.tex:805-814`). -/
noncomputable def relaxOutsideTail [DecidableEq V]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (e : E) (st : ViterbiOutsideState V E) (j : Fin (H.tails e).length) :
    ViterbiOutsideState V E := by
  classical
  exact (
  let t := (H.tails e).get j
  let c' := st.alpha (H.head e) + costExcept H length beta e j
  let st₁ : ViterbiOutsideState V E :=
    { st with edgeTouchCount := st.edgeTouchCount + 1 }
  if c' < st₁.alpha t then
    if st₁.alpha t = ⊤ then
      { st₁ with
        alpha := Function.update st₁.alpha t c'
        psi := Function.update st₁.psi t (some e)
        insertCount := st₁.insertCount + 1 }
    else
      { st₁ with
        alpha := Function.update st₁.alpha t c'
        psi := Function.update st₁.psi t (some e)
        decreaseKeyCount := st₁.decreaseKeyCount + 1 }
  else
    st₁)

/-- Relax all tail occurrences of hyperarc `e` (`main.tex:801-815`). -/
noncomputable def relaxOutsideEdge [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (st : ViterbiOutsideState V E) (e : E) : ViterbiOutsideState V E :=
  let st' := (List.finRange (H.tails e).length).foldl (relaxOutsideTail H length beta e) st
  { st' with processedEdges := insert e st'.processedEdges }

/-- Fuel-bounded priority-queue `while` loop of Algorithm 4 (`main.tex:799-816`). -/
noncomputable def viterbiOutsideLoop [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (revEdgeAdj : V → List E) :
    ℕ → ViterbiOutsideState V E → ViterbiOutsideState V E
  | 0, st => st
  | fuel + 1, st => by
    classical
    exact (
    let Q := Finset.univ.filter fun v ↦ v ∉ st.settled ∧ st.alpha v < ⊤
    if hQ : Q.Nonempty then
      let x := pickMin Q st.alpha hQ
      let st₀ : ViterbiOutsideState V E :=
        { st with
          settled := insert x st.settled
          popOrder := Function.update st.popOrder x st.settled.card
          extractCount := st.extractCount + 1 }
      let st₁ := (revEdgeAdj x).foldl (relaxOutsideEdge H length beta) st₀
      viterbiOutsideLoop H length beta revEdgeAdj fuel st₁
    else
      st)

/-- Canonical reversed edge-index adjacency list `Adj⁻¹[x] = { e | H.head e = x }`
(`main.tex:792-795, 801-802`). -/
noncomputable def defaultRevEdgeAdj [Fintype E] [DecidableEq V]
    (H : OrderedHypergraph V E) (x : V) : List E :=
  (Finset.univ.filter fun e : E ↦ H.head e = x).toList

/-- `defaultRevEdgeAdj H x` has no duplicate edges. -/
theorem defaultRevEdgeAdj_nodup [Fintype E] [DecidableEq V] (H : OrderedHypergraph V E) (x : V) :
    (defaultRevEdgeAdj H x).Nodup :=
  Finset.nodup_toList (Finset.univ.filter fun e : E ↦ H.head e = x)

/-- Membership in `defaultRevEdgeAdj H x` characterizes hyperarcs with head `x`. -/
@[simp]
theorem mem_defaultRevEdgeAdj_iff [Fintype E] [DecidableEq V] (H : OrderedHypergraph V E)
    (x : V) (e : E) :
    e ∈ defaultRevEdgeAdj H x ↔ H.head e = x := by
  change e ∈ (Finset.univ.filter fun e' : E ↦ H.head e' = x).toList ↔ H.head e = x
  simp

/-- Algorithm 4 (`ViterbiOutside`) parameterized by a reversed edge-index adjacency list
`revEdgeAdj`. -/
noncomputable def viterbiOutsideWithAdj [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (revEdgeAdj : V → List E) (y : V) : ViterbiOutsideState V E :=
  viterbiOutsideLoop H length beta revEdgeAdj (Fintype.card V) (viterbiOutsideInit y)

/-- Algorithm 4 (`ViterbiOutside`, `main.tex:745-820`) using canonical reversed edge adjacency
`defaultRevEdgeAdj H`. -/
noncomputable def viterbiOutside [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y : V) :
    ViterbiOutsideState V E :=
  viterbiOutsideWithAdj H length beta (defaultRevEdgeAdj H) y

/-! ### Invariant and Correctness Proofs for Algorithm 4 -/

private structure ViterbiOutsideInv [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y : V)
    (cur : Option V) (st : ViterbiOutsideState V E) : Prop where
  settled_finite : ∀ u ∈ st.settled, st.alpha u < ⊤
  settled_optimal : ∀ u ∈ st.settled, ∀ q : OutsidePath H y u,
    st.alpha u ≤ q.weight length beta
  settled_le_unsettled : ∀ u ∈ st.settled, ∀ v ∉ st.settled, st.alpha u ≤ st.alpha v
  init_zero : st.alpha y = 0
  popOrder_lt : ∀ u ∈ st.settled, st.popOrder u < st.settled.card
  psi_spec : ∀ v : V, st.alpha v < ⊤ →
    match st.psi v with
    | none => v = y ∧ st.alpha v = 0
    | some e =>
        H.head e ∈ st.settled ∧
        ∃ j : Fin (H.tails e).length, (H.tails e).get j = v ∧
          st.alpha v = st.alpha (H.head e) + costExcept H length beta e j ∧
          (v ∈ st.settled → st.popOrder (H.head e) < st.popOrder v)
  edge_relaxed : ∀ e ∈ st.processedEdges, ∀ j : Fin (H.tails e).length,
    st.alpha ((H.tails e).get j) ≤ st.alpha (H.head e) + costExcept H length beta e j
  proc_sub : ∀ e ∈ st.processedEdges, H.head e ∈ st.settled
  closed_outside_cur : ∀ e : E, H.head e ∈ st.settled → cur ≠ some (H.head e) →
    e ∈ st.processedEdges
  extract_eq : st.extractCount = st.settled.card
  insert_eq : by
    classical
    exact st.insertCount = (Finset.univ.filter fun v ↦ st.alpha v < ⊤).card
  decrease_le : st.decreaseKeyCount ≤ st.edgeTouchCount
  touch_eq : st.edgeTouchCount = ∑ e ∈ st.processedEdges, (H.tails e).length

private theorem min_unsettled_le_outsideWeight [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E} {length : E → ℝ≥0} {beta : V → ℝ≥0∞} {y : V}
    {st : ViterbiOutsideState V E}
    (hinv : ViterbiOutsideInv H length beta y none st)
    {x : V} (hx_min : ∀ v ∉ st.settled, st.alpha x ≤ st.alpha v) :
    ∀ {v : V} (_hv : v ∉ st.settled) (q : OutsidePath H y v),
      st.alpha x ≤ q.weight length beta := by
  intro v hv q
  induction q with
  | nil =>
    have hle := hx_min y hv
    rwa [hinv.init_zero] at hle
  | @step u q' e he j ih =>
    by_cases hu : u ∈ st.settled
    · have he_head_set : H.head e ∈ st.settled := he.symm ▸ hu
      have he_proc : e ∈ st.processedEdges := hinv.closed_outside_cur e he_head_set (by simp)
      have hrel := hinv.edge_relaxed e he_proc j
      have hopt : st.alpha (H.head e) ≤ q'.weight length beta := by
        rw [he]
        exact hinv.settled_optimal u hu q'
      calc st.alpha x ≤ st.alpha ((H.tails e).get j) := hx_min _ hv
        _ ≤ st.alpha (H.head e) + costExcept H length beta e j := hrel
        _ ≤ q'.weight length beta + costExcept H length beta e j := add_le_add hopt le_rfl
    · exact le_trans (ih hu) le_self_add

private theorem viterbiOutsideInit_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y : V) :
    ViterbiOutsideInv H length beta y none (viterbiOutsideInit y) where
  settled_finite _ h := False.elim (Finset.notMem_empty _ h)
  settled_optimal _ h := False.elim (Finset.notMem_empty _ h)
  settled_le_unsettled _ h := False.elim (Finset.notMem_empty _ h)
  init_zero := by simp [viterbiOutsideInit]
  popOrder_lt _ h := False.elim (Finset.notMem_empty _ h)
  psi_spec v hv := by
    simp only [viterbiOutsideInit] at hv ⊢
    split_ifs at hv with hvy
    · exact ⟨hvy, by simp [hvy]⟩
    · exact False.elim ((lt_irrefl ⊤) hv)
  edge_relaxed _ h := False.elim (Finset.notMem_empty _ h)
  proc_sub _ h := False.elim (Finset.notMem_empty _ h)
  closed_outside_cur _ h := False.elim (Finset.notMem_empty _ h)
  extract_eq := rfl
  insert_eq := by
    classical
    have hfilt : (Finset.univ.filter fun v ↦
        (viterbiOutsideInit (E := E) y).alpha v < ⊤) = {y} := by
      ext v
      rw [Finset.mem_filter]
      by_cases hvy : v = y <;> simp [viterbiOutsideInit, hvy]
    exact (congrArg Finset.card hfilt).symm
  decrease_le := le_refl _
  touch_eq := by simp [viterbiOutsideInit]

/-- Step preservation for relaxing one tail position `j` of edge `e` (excluding `touch_eq`, which
advances by `+ 1` per tail until the full edge finishes). -/
private theorem relaxOutsideTail_step [Fintype V] [DecidableEq V]
    {H : OrderedHypergraph V E} {length : E → ℝ≥0} {beta : V → ℝ≥0∞} {y x : V}
    {e : E} (he_head : H.head e = x)
    {st : ViterbiOutsideState V E}
    (hfin : ∀ u ∈ st.settled, st.alpha u < ⊤)
    (hopt : ∀ u ∈ st.settled, ∀ q : OutsidePath H y u, st.alpha u ≤ q.weight length beta)
    (hle : ∀ u ∈ st.settled, ∀ v ∉ st.settled, st.alpha u ≤ st.alpha v)
    (hinit : st.alpha y = 0)
    (hpop : ∀ u ∈ st.settled, st.popOrder u < st.settled.card)
    (hpsi : ∀ v : V, st.alpha v < ⊤ →
      match st.psi v with
      | none => v = y ∧ st.alpha v = 0
      | some e' =>
          H.head e' ∈ st.settled ∧
          ∃ j' : Fin (H.tails e').length, (H.tails e').get j' = v ∧
            st.alpha v = st.alpha (H.head e') + costExcept H length beta e' j' ∧
            (v ∈ st.settled → st.popOrder (H.head e') < st.popOrder v))
    (hrel : ∀ e' ∈ st.processedEdges, ∀ j' : Fin (H.tails e').length,
      st.alpha ((H.tails e').get j') ≤ st.alpha (H.head e') + costExcept H length beta e' j')
    (hproc : ∀ e' ∈ st.processedEdges, H.head e' ∈ st.settled)
    (hins : by
      classical
      exact st.insertCount = (Finset.univ.filter fun v ↦ st.alpha v < ⊤).card)
    (hdec : st.decreaseKeyCount ≤ st.edgeTouchCount)
    (hx_set : x ∈ st.settled)
    (hx_max : ∀ u ∈ st.settled, st.alpha u ≤ st.alpha x)
    (j : Fin (H.tails e).length) :
    let st' := relaxOutsideTail H length beta e st j
    (∀ u ∈ st'.settled, st'.alpha u < ⊤) ∧
    (∀ u ∈ st'.settled, ∀ q : OutsidePath H y u, st'.alpha u ≤ q.weight length beta) ∧
    (∀ u ∈ st'.settled, ∀ v ∉ st'.settled, st'.alpha u ≤ st'.alpha v) ∧
    st'.alpha y = 0 ∧
    (∀ u ∈ st'.settled, st'.popOrder u < st'.settled.card) ∧
    (∀ v : V, st'.alpha v < ⊤ →
      match st'.psi v with
      | none => v = y ∧ st'.alpha v = 0
      | some e' =>
          H.head e' ∈ st'.settled ∧
          ∃ j' : Fin (H.tails e').length, (H.tails e').get j' = v ∧
            st'.alpha v = st'.alpha (H.head e') + costExcept H length beta e' j' ∧
            (v ∈ st'.settled → st'.popOrder (H.head e') < st'.popOrder v)) ∧
    (∀ e' ∈ st'.processedEdges, ∀ j' : Fin (H.tails e').length,
      st'.alpha ((H.tails e').get j') ≤ st'.alpha (H.head e') + costExcept H length beta e' j') ∧
    (by
      classical
      exact st'.insertCount = (Finset.univ.filter fun v ↦ st'.alpha v < ⊤).card) ∧
    st'.decreaseKeyCount ≤ st'.edgeTouchCount ∧
    st'.settled = st.settled ∧
    st'.popOrder = st.popOrder ∧
    st'.processedEdges = st.processedEdges ∧
    st'.extractCount = st.extractCount ∧
    st'.edgeTouchCount = st.edgeTouchCount + 1 ∧
    (∀ u ∈ st.settled, st'.alpha u = st.alpha u) ∧
    (∀ v : V, st'.alpha v ≤ st.alpha v) ∧
    st'.alpha ((H.tails e).get j) ≤ st'.alpha (H.head e) + costExcept H length beta e j := by
  classical
  let t := (H.tails e).get j
  let c' := st.alpha (H.head e) + costExcept H length beta e j
  let st₁ : ViterbiOutsideState V E := { st with edgeTouchCount := st.edgeTouchCount + 1 }
  have hx_le_c' : st.alpha x ≤ c' := by
    simp only [c', he_head]
    exact le_self_add
  by_cases hlt : c' < st₁.alpha t
  · have ht_not_set : t ∉ st.settled := by
      intro hmem
      exact not_lt_of_ge (le_trans (hx_max t hmem) hx_le_c') hlt
    have hc'_lt_top : c' < ⊤ := lt_of_lt_of_le hlt le_top
    have halpha'_eq_set : ∀ u ∈ st.settled, Function.update st.alpha t c' u = st.alpha u := by
      intro u hu
      have hne : u ≠ t := fun h ↦ ht_not_set (h ▸ hu)
      exact Function.update_of_ne hne c' st.alpha
    have halpha'_le : ∀ v : V, Function.update st.alpha t c' v ≤ st.alpha v := by
      intro v
      by_cases hvt : v = t
      · subst hvt
        simp only [Function.update_self]
        exact le_of_lt hlt
      · simp [Function.update_of_ne hvt]
    have hcommon : ∀ (insCnt decCnt : ℕ)
        (hins' : insCnt = (Finset.univ.filter fun v ↦ Function.update st.alpha t c' v < ⊤).card)
        (hdec' : decCnt ≤ st.edgeTouchCount + 1),
        let st' : ViterbiOutsideState V E :=
          { st₁ with
            alpha := Function.update st₁.alpha t c'
            psi := Function.update st₁.psi t (some e)
            insertCount := insCnt
            decreaseKeyCount := decCnt }
        (∀ u ∈ st'.settled, st'.alpha u < ⊤) ∧
        (∀ u ∈ st'.settled, ∀ q : OutsidePath H y u, st'.alpha u ≤ q.weight length beta) ∧
        (∀ u ∈ st'.settled, ∀ v ∉ st'.settled, st'.alpha u ≤ st'.alpha v) ∧
        st'.alpha y = 0 ∧
        (∀ u ∈ st'.settled, st'.popOrder u < st'.settled.card) ∧
        (∀ v : V, st'.alpha v < ⊤ →
          match st'.psi v with
          | none => v = y ∧ st'.alpha v = 0
          | some e' =>
              H.head e' ∈ st'.settled ∧
              ∃ j' : Fin (H.tails e').length, (H.tails e').get j' = v ∧
                st'.alpha v = st'.alpha (H.head e') + costExcept H length beta e' j' ∧
                (v ∈ st'.settled → st'.popOrder (H.head e') < st'.popOrder v)) ∧
        (∀ e' ∈ st'.processedEdges, ∀ j' : Fin (H.tails e').length,
          st'.alpha ((H.tails e').get j') ≤
            st'.alpha (H.head e') + costExcept H length beta e' j') ∧
        (by
          classical
          exact st'.insertCount = (Finset.univ.filter fun v ↦ st'.alpha v < ⊤).card) ∧
        st'.decreaseKeyCount ≤ st'.edgeTouchCount ∧
        st'.settled = st.settled ∧
        st'.popOrder = st.popOrder ∧
        st'.processedEdges = st.processedEdges ∧
        st'.extractCount = st.extractCount ∧
        st'.edgeTouchCount = st.edgeTouchCount + 1 ∧
        (∀ u ∈ st.settled, st'.alpha u = st.alpha u) ∧
        (∀ v : V, st'.alpha v ≤ st.alpha v) ∧
        st'.alpha ((H.tails e).get j) ≤ st'.alpha (H.head e) + costExcept H length beta e j := by
      intro insCnt decCnt hins' hdec'
      refine ⟨?_, ?_, ?_, ?_, hpop, ?_, ?_, by convert hins', hdec', rfl, rfl, rfl, rfl, rfl,
        halpha'_eq_set, halpha'_le, ?_⟩
      · intro u hu
        dsimp only [st₁]
        rw [halpha'_eq_set u hu]; exact hfin u hu
      · intro u hu q
        dsimp only [st₁]
        rw [halpha'_eq_set u hu]; exact hopt u hu q
      · intro u hu v hv
        dsimp only [st₁]
        rw [halpha'_eq_set u hu]
        by_cases hvt : v = t
        · subst hvt
          simp only [Function.update_self]
          exact le_trans (hx_max u hu) hx_le_c'
        · rw [Function.update_of_ne hvt]
          exact hle u hu v hv
      · dsimp only [st₁]
        exact le_antisymm (by rw [← hinit]; exact halpha'_le y) zero_le
      · intro v hv
        dsimp only [st₁] at hv ⊢
        by_cases hvt : v = t
        · subst hvt
          rw [Function.update_self, Function.update_self]
          refine ⟨he_head.symm ▸ hx_set, j, rfl, ?_, fun hmem ↦ (ht_not_set hmem).elim⟩
          rw [halpha'_eq_set (H.head e) (he_head.symm ▸ hx_set)]
        · simp only [Function.update_of_ne hvt] at hv ⊢
          have hps := hpsi v hv
          cases hpsv : st.psi v with
          | none => simpa [hpsv] using hps
          | some e' =>
            simp only [hpsv] at hps ⊢
            rcases hps with ⟨hhead', j', hj', halp', hord'⟩
            refine ⟨hhead', j', hj', ?_, hord'⟩
            rw [halpha'_eq_set _ hhead']
            exact halp'
      · intro e' he' j'
        dsimp only [st₁]
        rw [halpha'_eq_set _ (hproc e' he')]
        exact le_trans (halpha'_le _) (hrel e' he' j')
      · dsimp only [st₁]
        rw [show (H.tails e).get j = t from rfl, Function.update_self,
          halpha'_eq_set (H.head e) (he_head.symm ▸ hx_set)]
    by_cases htop : st₁.alpha t = ⊤
    · have hfilt : (Finset.univ.filter fun v ↦ Function.update st.alpha t c' v < ⊤) =
          insert t (Finset.univ.filter fun v ↦ st.alpha v < ⊤) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hvt : v = t
        · subst hvt; simp [hc'_lt_top]
        · simp [hvt]
      have hnot_mem : t ∉ Finset.univ.filter (fun v ↦ st.alpha v < ⊤) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt_top_iff]
        exact htop
      have hins' : st₁.insertCount + 1 =
          (Finset.univ.filter fun v ↦ Function.update st.alpha t c' v < ⊤).card := by
        rw [hfilt, Finset.card_insert_of_notMem hnot_mem]
        exact congrArg (· + 1) hins
      have hEq : relaxOutsideTail H length beta e st j =
          { st₁ with
            alpha := Function.update st₁.alpha t c'
            psi := Function.update st₁.psi t (some e)
            insertCount := st₁.insertCount + 1 } := by
        unfold relaxOutsideTail; dsimp only
        split_ifs <;> rfl
      rw [hEq]
      exact hcommon (st₁.insertCount + 1) st₁.decreaseKeyCount hins' (Nat.le_succ_of_le hdec)
    · have hfilt : (Finset.univ.filter fun v ↦ Function.update st.alpha t c' v < ⊤) =
          Finset.univ.filter (fun v ↦ st.alpha v < ⊤) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hvt : v = t
        · subst hvt
          have hlt' : st.alpha t < ⊤ := lt_top_iff_ne_top.mpr htop
          simp [hc'_lt_top, hlt']
        · simp [Function.update_of_ne hvt]
      have hins' : st₁.insertCount =
          (Finset.univ.filter fun v ↦ Function.update st.alpha t c' v < ⊤).card := by
        rw [hfilt]; exact hins
      have hEq : relaxOutsideTail H length beta e st j =
          { st₁ with
            alpha := Function.update st₁.alpha t c'
            psi := Function.update st₁.psi t (some e)
            decreaseKeyCount := st₁.decreaseKeyCount + 1 } := by
        unfold relaxOutsideTail; dsimp only
        split_ifs <;> rfl
      rw [hEq]
      exact hcommon st₁.insertCount (st₁.decreaseKeyCount + 1) hins' (Nat.add_le_add_right hdec 1)
  · have hEq : relaxOutsideTail H length beta e st j = st₁ := by
      unfold relaxOutsideTail; dsimp only
      split_ifs <;> first | rfl | contradiction
    rw [hEq]
    exact ⟨hfin, hopt, hle, hinit, hpop, hpsi, hrel, hins, Nat.le_succ_of_le hdec,
      rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ ↦ le_refl _, le_of_not_gt hlt⟩

/-- Step preservation for relaxing an entire hyperarc `e` (`relaxOutsideEdge`). -/
private theorem relaxOutsideEdge_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E} {length : E → ℝ≥0} {beta : V → ℝ≥0∞} {y x : V}
    {st : ViterbiOutsideState V E} {e : E}
    (hinv : ViterbiOutsideInv H length beta y (some x) st)
    (he_head : H.head e = x) (he_not_proc : e ∉ st.processedEdges)
    (hx_set : x ∈ st.settled) (hx_max : ∀ u ∈ st.settled, st.alpha u ≤ st.alpha x) :
    let st' := relaxOutsideEdge H length beta st e
    ViterbiOutsideInv H length beta y (some x) st' ∧
    st'.settled = st.settled ∧
    st'.popOrder = st.popOrder ∧
    (∀ u ∈ st.settled, st'.alpha u = st.alpha u) ∧
    st'.processedEdges = insert e st.processedEdges := by
  classical
  have hfold : ∀ (js : List (Fin (H.tails e).length)) (acc : ViterbiOutsideState V E),
      (∀ u ∈ acc.settled, acc.alpha u < ⊤) →
      (∀ u ∈ acc.settled, ∀ q : OutsidePath H y u, acc.alpha u ≤ q.weight length beta) →
      (∀ u ∈ acc.settled, ∀ v ∉ acc.settled, acc.alpha u ≤ acc.alpha v) →
      acc.alpha y = 0 →
      (∀ u ∈ acc.settled, acc.popOrder u < acc.settled.card) →
      (∀ v : V, acc.alpha v < ⊤ →
        match acc.psi v with
        | none => v = y ∧ acc.alpha v = 0
        | some e' =>
            H.head e' ∈ acc.settled ∧
            ∃ j' : Fin (H.tails e').length, (H.tails e').get j' = v ∧
              acc.alpha v = acc.alpha (H.head e') + costExcept H length beta e' j' ∧
              (v ∈ acc.settled → acc.popOrder (H.head e') < acc.popOrder v)) →
      (∀ e' ∈ acc.processedEdges, ∀ j' : Fin (H.tails e').length,
        acc.alpha ((H.tails e').get j') ≤
          acc.alpha (H.head e') + costExcept H length beta e' j') →
      (∀ e' ∈ acc.processedEdges, H.head e' ∈ acc.settled) →
      (by
        classical
        exact acc.insertCount = (Finset.univ.filter fun v ↦ acc.alpha v < ⊤).card) →
      acc.decreaseKeyCount ≤ acc.edgeTouchCount →
      acc.settled = st.settled →
      (∀ u ∈ acc.settled, acc.alpha u ≤ acc.alpha x) →
      let acc' := js.foldl (relaxOutsideTail H length beta e) acc
      (∀ u ∈ acc'.settled, acc'.alpha u < ⊤) ∧
      (∀ u ∈ acc'.settled, ∀ q : OutsidePath H y u, acc'.alpha u ≤ q.weight length beta) ∧
      (∀ u ∈ acc'.settled, ∀ v ∉ acc'.settled, acc'.alpha u ≤ acc'.alpha v) ∧
      acc'.alpha y = 0 ∧
      (∀ u ∈ acc'.settled, acc'.popOrder u < acc'.settled.card) ∧
      (∀ v : V, acc'.alpha v < ⊤ →
        match acc'.psi v with
        | none => v = y ∧ acc'.alpha v = 0
        | some e' =>
            H.head e' ∈ acc'.settled ∧
            ∃ j' : Fin (H.tails e').length, (H.tails e').get j' = v ∧
              acc'.alpha v = acc'.alpha (H.head e') + costExcept H length beta e' j' ∧
              (v ∈ acc'.settled → acc'.popOrder (H.head e') < acc'.popOrder v)) ∧
      (∀ e' ∈ acc'.processedEdges, ∀ j' : Fin (H.tails e').length,
        acc'.alpha ((H.tails e').get j') ≤
          acc'.alpha (H.head e') + costExcept H length beta e' j') ∧
      (by
        classical
        exact acc'.insertCount = (Finset.univ.filter fun v ↦ acc'.alpha v < ⊤).card) ∧
      acc'.decreaseKeyCount ≤ acc'.edgeTouchCount ∧
      acc'.settled = acc.settled ∧
      acc'.popOrder = acc.popOrder ∧
      acc'.processedEdges = acc.processedEdges ∧
      acc'.extractCount = acc.extractCount ∧
      acc'.edgeTouchCount = acc.edgeTouchCount + js.length ∧
      (∀ u ∈ acc.settled, acc'.alpha u = acc.alpha u) ∧
      (∀ v : V, acc'.alpha v ≤ acc.alpha v) ∧
      (∀ j ∈ js, acc'.alpha ((H.tails e).get j) ≤
        acc'.alpha (H.head e) + costExcept H length beta e j) := by
    intro js
    induction js with
    | nil =>
      intro acc hfin hopt hle hinit hpop hpsi hrel _ hins hdec _ _
      exact ⟨hfin, hopt, hle, hinit, hpop, hpsi, hrel, hins, hdec, rfl, rfl, rfl, rfl,
        (Nat.add_zero _).symm, fun _ _ ↦ rfl, fun _ ↦ le_refl _, fun _ h ↦ by simp at h⟩
    | cons j₀ js' ih =>
      intro acc hfin hopt hle hinit hpop hpsi hrel hproc hins hdec hset hmax
      have hx_in : x ∈ acc.settled := hset ▸ hx_set
      have hstep := relaxOutsideTail_step he_head hfin hopt hle hinit hpop hpsi hrel hproc hins
        hdec hx_in hmax j₀
      let acc₁ := relaxOutsideTail H length beta e acc j₀
      rcases hstep with ⟨hfin₁, hopt₁, hle₁, hinit₁, hpop₁, hpsi₁, hrel₁, hins₁, hdec₁,
        hset₁, hpop_eq₁, hproc_eq₁, hex_eq₁, htouch₁, halp_eq₁, halp_le₁, hj₀_rel⟩
      have hproc₁ : ∀ e' ∈ acc₁.processedEdges, H.head e' ∈ acc₁.settled := by
        rw [hproc_eq₁, hset₁]; exact hproc
      have hmax₁ : ∀ u ∈ acc₁.settled, acc₁.alpha u ≤ acc₁.alpha x := by
        intro u hu
        rw [hset₁] at hu
        rw [halp_eq₁ u hu, halp_eq₁ x hx_in]
        exact hmax u hu
      have hrec := ih acc₁ hfin₁ hopt₁ hle₁ hinit₁ hpop₁ hpsi₁ hrel₁ hproc₁ hins₁ hdec₁
        (hset₁.trans hset) hmax₁
      rcases hrec with ⟨hfin₂, hopt₂, hle₂, hinit₂, hpop₂, hpsi₂, hrel₂, hins₂, hdec₂,
        hset₂, hpop_eq₂, hproc_eq₂, hex_eq₂, htouch₂, halp_eq₂, halp_le₂, hjs_rel⟩
      dsimp only [List.foldl]
      refine ⟨hfin₂, hopt₂, hle₂, hinit₂, hpop₂, hpsi₂, hrel₂, hins₂, hdec₂,
        hset₂.trans hset₁, hpop_eq₂.trans hpop_eq₁, hproc_eq₂.trans hproc_eq₁,
        hex_eq₂.trans hex_eq₁, ?_, ?_, fun v ↦ le_trans (halp_le₂ v) (halp_le₁ v), ?_⟩
      · rw [htouch₂, htouch₁]
        simp only [List.length_cons]
        omega
      · intro u hu
        exact (halp_eq₂ u (hset₁.symm ▸ hu)).trans (halp_eq₁ u hu)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · have hhead_in : H.head e ∈ acc₁.settled := hset₁.symm ▸ (he_head.symm ▸ hx_in)
          rw [halp_eq₂ _ hhead_in]
          exact le_trans (halp_le₂ _) hj₀_rel
        · exact hjs_rel j hj
  have hres := hfold (List.finRange (H.tails e).length) st hinv.settled_finite hinv.settled_optimal
    hinv.settled_le_unsettled hinv.init_zero hinv.popOrder_lt hinv.psi_spec hinv.edge_relaxed
    hinv.proc_sub hinv.insert_eq hinv.decrease_le rfl hx_max
  rcases hres with ⟨hfin', hopt', hle', hinit', hpop', hpsi', hrel', hins', hdec',
    hset', hpop_eq', hproc_eq', hex_eq', htouch', halp_eq', _, hall_rel⟩
  dsimp only [relaxOutsideEdge]
  refine ⟨{
    settled_finite := hfin'
    settled_optimal := hopt'
    settled_le_unsettled := hle'
    init_zero := hinit'
    popOrder_lt := hpop'
    psi_spec := hpsi'
    edge_relaxed := fun e' he' j' ↦ by
      rcases Finset.mem_insert.mp he' with rfl | he'
      · exact hall_rel j' (List.mem_finRange j')
      · exact hrel' e' he' j'
    proc_sub := fun e' he' ↦ by
      rcases Finset.mem_insert.mp he' with rfl | he'
      · rw [hset', he_head]; exact hx_set
      · rw [hset']; exact hinv.proc_sub e' (hproc_eq' ▸ he')
    closed_outside_cur := fun e' he' hne ↦
      Finset.mem_insert_of_mem (hproc_eq'.symm ▸ hinv.closed_outside_cur e' (hset' ▸ he') hne)
    extract_eq := by rw [hex_eq', hset']; exact hinv.extract_eq
    insert_eq := hins'
    decrease_le := hdec'
    touch_eq := by
      rw [hproc_eq', Finset.sum_insert he_not_proc, htouch', List.length_finRange, hinv.touch_eq,
        add_comm]
  }, hset', hpop_eq', halp_eq', by rw [hproc_eq']⟩

private theorem viterbiOutsideLoop_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (revEdgeAdj : V → List E) (hadj_nodup : ∀ x, (revEdgeAdj x).Nodup)
    (hadj_mem : ∀ x e, e ∈ revEdgeAdj x ↔ H.head e = x) (y : V) :
    ∀ (fuel : ℕ) (st : ViterbiOutsideState V E),
      ViterbiOutsideInv H length beta y none st →
      Fintype.card V - st.settled.card ≤ fuel →
      let st' := viterbiOutsideLoop H length beta revEdgeAdj fuel st
      ViterbiOutsideInv H length beta y none st' ∧
      (∀ v : V, st'.alpha v < ⊤ ↔ v ∈ st'.settled)
  | 0, st, hinv, hfuel => by
    dsimp only [viterbiOutsideLoop]
    have hcard : st.settled.card = Fintype.card V := by
      have hle := Finset.card_le_univ st.settled
      omega
    have huniv : st.settled = Finset.univ := Finset.eq_univ_of_card st.settled hcard
    refine ⟨hinv, fun v ↦ ⟨fun _ ↦ by rw [huniv]; exact Finset.mem_univ v,
      fun hv ↦ hinv.settled_finite v hv⟩⟩
  | fuel + 1, st, hinv, hfuel => by
    classical
    dsimp only [viterbiOutsideLoop]
    set Q := Finset.univ.filter fun v ↦ v ∉ st.settled ∧ st.alpha v < ⊤
    split_ifs with hQ
    · let x := pickMin Q st.alpha hQ
      have hx_mem_Q : x ∈ Q := pickMin_mem Q st.alpha hQ
      have hx_not_set : x ∉ st.settled := (Finset.mem_filter.mp hx_mem_Q).2.1
      have hx_fin : st.alpha x < ⊤ := (Finset.mem_filter.mp hx_mem_Q).2.2
      have hx_min : ∀ v ∉ st.settled, st.alpha x ≤ st.alpha v := by
        intro v hv
        by_cases hvf : st.alpha v < ⊤
        · exact pickMin_le Q st.alpha hQ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hvf⟩)
        · have htop : st.alpha v = ⊤ := by rwa [not_lt_top_iff] at hvf
          rw [htop]; exact le_top
      have hx_opt : ∀ q : OutsidePath H y x, st.alpha x ≤ q.weight length beta :=
        fun q ↦ min_unsettled_le_outsideWeight hinv hx_min hx_not_set q
      let st₀ : ViterbiOutsideState V E :=
        { st with
          settled := insert x st.settled
          popOrder := Function.update st.popOrder x st.settled.card
          extractCount := st.extractCount + 1 }
      have hcard₀ : st₀.settled.card = st.settled.card + 1 :=
        Finset.card_insert_of_notMem hx_not_set
      have hinv₀ : ViterbiOutsideInv H length beta y (some x) st₀ :=
        { settled_finite := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hx_fin
            · exact hinv.settled_finite u hu
          settled_optimal := fun u hu q ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hx_opt q
            · exact hinv.settled_optimal u hu q
          settled_le_unsettled := fun u hu v hv ↦ by
            have hv_old : v ∉ st.settled := fun h ↦ hv (Finset.mem_insert_of_mem h)
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact hx_min v hv_old
            · exact hinv.settled_le_unsettled u hu v hv_old
          init_zero := hinv.init_zero
          popOrder_lt := fun u hu ↦ by
            rw [hcard₀]
            rcases Finset.mem_insert.mp hu with rfl | hu
            · simp [st₀]
            · have hne : u ≠ x := fun h ↦ hx_not_set (h ▸ hu)
              simp only [st₀, Function.update_of_ne hne]
              exact Nat.lt_succ_of_lt (hinv.popOrder_lt u hu)
          psi_spec := fun v hv ↦ by
            have hps := hinv.psi_spec v hv
            cases hpsv : st.psi v with
            | none => simpa [st₀, hpsv] using hps
            | some e =>
              simp only [st₀, hpsv] at hps ⊢
              rcases hps with ⟨hhead, j, hj, halp, hord⟩
              refine ⟨Finset.mem_insert_of_mem hhead, j, hj, halp, ?_⟩
              intro hv_in
              have hhead_ne : H.head e ≠ x := fun h ↦ hx_not_set (h ▸ hhead)
              simp only [Function.update_of_ne hhead_ne]
              rcases Finset.mem_insert.mp hv_in with rfl | hv_old
              · simp only [Function.update_self]
                exact hinv.popOrder_lt _ hhead
              · have hv_ne : v ≠ x := fun h ↦ hx_not_set (h ▸ hv_old)
                simp only [Function.update_of_ne hv_ne]
                exact hord hv_old
          edge_relaxed := hinv.edge_relaxed
          proc_sub := fun e he ↦ Finset.mem_insert_of_mem (hinv.proc_sub e he)
          closed_outside_cur := fun e he hne ↦ by
            rcases Finset.mem_insert.mp he with heq | he_old
            · exact (hne (congrArg some heq.symm)).elim
            · exact hinv.closed_outside_cur e he_old (by simp)
          extract_eq := by rw [hcard₀]; exact congrArg (· + 1) hinv.extract_eq
          insert_eq := hinv.insert_eq
          decrease_le := hinv.decrease_le
          touch_eq := hinv.touch_eq }
      have hx_max₀ : ∀ u ∈ st₀.settled, st₀.alpha u ≤ st₀.alpha x := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_refl _
        · exact hinv.settled_le_unsettled u hu x hx_not_set
      have hfold : ∀ (es : List E) (acc : ViterbiOutsideState V E),
          es.Nodup →
          (∀ e ∈ es, H.head e = x) →
          (∀ e ∈ es, e ∉ acc.processedEdges) →
          ViterbiOutsideInv H length beta y (some x) acc →
          acc.settled = st₀.settled →
          (∀ u ∈ acc.settled, acc.alpha u ≤ acc.alpha x) →
          let acc' := es.foldl (relaxOutsideEdge H length beta) acc
          ViterbiOutsideInv H length beta y (some x) acc' ∧
          acc'.settled = acc.settled ∧
          acc.processedEdges ⊆ acc'.processedEdges ∧
          (∀ e ∈ es, e ∈ acc'.processedEdges) := by
        intro es
        induction es with
        | nil =>
          intro acc _ _ _ hacc _ _
          exact ⟨hacc, rfl, Finset.Subset.refl _, fun _ h ↦ by simp at h⟩
        | cons e₀ es' ih =>
          intro acc hnd hheads hnot hacc hset hmax
          rw [List.nodup_cons] at hnd
          have hstep := relaxOutsideEdge_inv hacc (hheads e₀ (List.mem_cons_self))
            (hnot e₀ (List.mem_cons_self))
            (by rw [hset]; exact Finset.mem_insert_self x st.settled) hmax
          let acc₁ := relaxOutsideEdge H length beta acc e₀
          have hnot' : ∀ e' ∈ es', e' ∉ acc₁.processedEdges := by
            intro e' he' hmem
            rw [hstep.2.2.2.2, Finset.mem_insert] at hmem
            rcases hmem with rfl | hmem
            · exact hnd.1 he'
            · exact hnot e' (List.mem_cons_of_mem _ he') hmem
          have hmax₁ : ∀ u ∈ acc₁.settled, acc₁.alpha u ≤ acc₁.alpha x := by
            intro u hu
            rw [hstep.2.1] at hu
            rw [hstep.2.2.2.1 u hu,
              hstep.2.2.2.1 x (by rw [hset]; exact Finset.mem_insert_self x st.settled)]
            exact hmax u hu
          have hrec := ih acc₁ hnd.2
            (fun e' he' ↦ hheads e' (List.mem_cons_of_mem _ he'))
            hnot' hstep.1 (hstep.2.1.trans hset) hmax₁
          refine ⟨hrec.1, hrec.2.1.trans hstep.2.1, ?_, fun e' he' ↦ ?_⟩
          · intro e' he'
            exact hrec.2.2.1 (by rw [hstep.2.2.2.2]; exact Finset.mem_insert_of_mem he')
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact hrec.2.2.1 (by rw [hstep.2.2.2.2]; exact Finset.mem_insert_self _ _)
            · exact hrec.2.2.2 e' he'
      have hnot_init : ∀ e ∈ revEdgeAdj x, e ∉ st₀.processedEdges := by
        intro e he hmem
        have hhead : H.head e = x := (hadj_mem x e).mp he
        exact hx_not_set (hhead ▸ hinv.proc_sub e hmem)
      have hres := hfold (revEdgeAdj x) st₀ (hadj_nodup x) (fun e he ↦ (hadj_mem x e).mp he)
        hnot_init hinv₀ rfl hx_max₀
      let st₁ := (revEdgeAdj x).foldl (relaxOutsideEdge H length beta) st₀
      have hinv₁ : ViterbiOutsideInv H length beta y none st₁ :=
        { settled_finite := hres.1.settled_finite
          settled_optimal := hres.1.settled_optimal
          settled_le_unsettled := hres.1.settled_le_unsettled
          init_zero := hres.1.init_zero
          popOrder_lt := hres.1.popOrder_lt
          psi_spec := hres.1.psi_spec
          edge_relaxed := hres.1.edge_relaxed
          proc_sub := hres.1.proc_sub
          closed_outside_cur := fun e he _ ↦ by
            by_cases hhx : H.head e = x
            · exact hres.2.2.2 e ((hadj_mem x e).mpr hhx)
            · exact hres.1.closed_outside_cur e he (fun h ↦ hhx (Option.some.inj h).symm)
          extract_eq := hres.1.extract_eq
          insert_eq := hres.1.insert_eq
          decrease_le := hres.1.decrease_le
          touch_eq := hres.1.touch_eq }
      have hfuel₁ : Fintype.card V - st₁.settled.card ≤ fuel := by
        rw [hres.2.1, hcard₀]; omega
      exact viterbiOutsideLoop_spec H length beta revEdgeAdj hadj_nodup hadj_mem y fuel st₁ hinv₁
        hfuel₁
    · refine ⟨hinv, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ hinv.settled_finite v hv⟩⟩
      by_contra hnot
      exact hQ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot, hv⟩⟩

/-- Reconstruct an optimal `OutsidePath H y v` following `st.psi` by strong induction on
`st.popOrder v`. -/
private theorem reconstruct_outside_of_psi [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : OrderedHypergraph V E} {length : E → ℝ≥0} {beta : V → ℝ≥0∞} {y : V}
    {st : ViterbiOutsideState V E}
    (hinv : ViterbiOutsideInv H length beta y none st)
    (v : V) (hv : v ∈ st.settled) :
    ∃ q : OutsidePath H y v,
      q.FollowsPsi st.psi ∧ q.weight length beta = st.alpha v := by
  suffices h : ∀ (n : ℕ) (u : V), u ∈ st.settled → st.popOrder u = n →
      ∃ q : OutsidePath H y u,
        q.FollowsPsi st.psi ∧ q.weight length beta = st.alpha u from
    h (st.popOrder v) v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hord
    have hps := hinv.psi_spec u (hinv.settled_finite u hu)
    cases hpsi : st.psi u with
    | none =>
      simp only [hpsi] at hps
      rcases hps with ⟨rfl, halp⟩
      exact ⟨.nil, trivial, halp.symm⟩
    | some e =>
      simp only [hpsi] at hps
      rcases hps with ⟨hhead_set, j, hj, halp, hord_lt⟩
      have hlt : st.popOrder (H.head e) < n := hord ▸ hord_lt hu
      rcases ih _ hlt _ hhead_set rfl with ⟨q', hq'_psi, hq'_wt⟩
      refine ⟨hj ▸ q'.step e rfl j, ?_, ?_⟩
      · rw [OutsidePath.followsPsi_cast_iff]
        exact ⟨hj.symm ▸ hpsi, hq'_psi⟩
      · rw [OutsidePath.weight_cast, OutsidePath.weight_step, hq'_wt, halp]

/-- **Optimality of Algorithm 4 (`main.tex:775-782`)**: `viterbiOutsideWithAdj` computes the exact
minimum outside cost $\alpha[v] = \alpha^*[v]$ for every vertex $v \in V$. -/
theorem viterbiOutsideWithAdj_alpha_eq_outsideCost [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (revEdgeAdj : V → List E) (hadj_nodup : ∀ x, (revEdgeAdj x).Nodup)
    (hadj_mem : ∀ x e, e ∈ revEdgeAdj x ↔ H.head e = x) (y v : V) :
    (viterbiOutsideWithAdj H length beta revEdgeAdj y).alpha v =
      outsideCost H length beta y v := by
  have hspec := viterbiOutsideLoop_spec H length beta revEdgeAdj hadj_nodup hadj_mem y
    (Fintype.card V) (viterbiOutsideInit y) (viterbiOutsideInit_inv H length beta y)
    (by simp [viterbiOutsideInit])
  dsimp only [viterbiOutsideWithAdj]
  set st := viterbiOutsideLoop H length beta revEdgeAdj (Fintype.card V) (viterbiOutsideInit y)
  rcases hspec with ⟨hinv, hdone⟩
  by_cases hv : v ∈ st.settled
  · apply le_antisymm
    · exact le_iInf fun q ↦ hinv.settled_optimal v hv q
    · rcases reconstruct_outside_of_psi hinv v hv with ⟨q, _, hq⟩
      rw [← hq]
      exact outsideCost_le_weight H length beta q
  · have htop : st.alpha v = ⊤ := by
      by_contra hne_top
      exact hv ((hdone v).mp (lt_top_iff_ne_top.mpr hne_top))
    have hall_top : ∀ q : OutsidePath H y v, q.weight length beta = ⊤ := by
      intro q
      by_contra hlt_top
      have hfin_set : ∀ {u : V} (q' : OutsidePath H y u),
          q'.weight length beta < ⊤ → u ∈ st.settled := by
        intro u q' hq'
        induction q' with
        | nil => exact (hdone y).mp (by rw [hinv.init_zero]; exact ENNReal.zero_lt_top)
        | @step w q'' e he j ih =>
          rw [OutsidePath.weight_step, ENNReal.add_lt_top] at hq'
          have hw_set : w ∈ st.settled := ih hq'.1
          have he_proc : e ∈ st.processedEdges :=
            hinv.closed_outside_cur e (he.symm ▸ hw_set) (by simp)
          have hrel := hinv.edge_relaxed e he_proc j
          have hhead_lt : st.alpha (H.head e) < ⊤ := hinv.settled_finite _ (he.symm ▸ hw_set)
          exact (hdone _).mp (lt_of_le_of_lt hrel (ENNReal.add_lt_top.mpr ⟨hhead_lt, hq'.2⟩))
      exact hv (hfin_set q (lt_top_iff_ne_top.mpr hlt_top))
    rw [htop]
    exact (eq_top_iff.mpr (le_iInf fun q ↦ le_of_eq (hall_top q).symm)).symm

/-- **Optimal Outside-Path Reconstruction (`main.tex:777-779`)**: whenever
`outsideCost H length beta y v < ⊤`, following the parent pointer map `psi` ($\psi$) output by
`viterbiOutsideWithAdj` yields an explicit `OutsidePath H y v` attaining `outsideCost`. -/
theorem viterbiOutsideWithAdj_psi_optimal_path [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (revEdgeAdj : V → List E) (hadj_nodup : ∀ x, (revEdgeAdj x).Nodup)
    (hadj_mem : ∀ x e, e ∈ revEdgeAdj x ↔ H.head e = x) (y v : V)
    (hfin : outsideCost H length beta y v < ⊤) :
    let st := viterbiOutsideWithAdj H length beta revEdgeAdj y
    ∃ q : OutsidePath H y v,
      q.FollowsPsi st.psi ∧ q.weight length beta = outsideCost H length beta y v := by
  have hspec := viterbiOutsideLoop_spec H length beta revEdgeAdj hadj_nodup hadj_mem y
    (Fintype.card V) (viterbiOutsideInit y) (viterbiOutsideInit_inv H length beta y)
    (by simp [viterbiOutsideInit])
  have halp := viterbiOutsideWithAdj_alpha_eq_outsideCost H length beta revEdgeAdj hadj_nodup
    hadj_mem y v
  have hv_set : v ∈ (viterbiOutsideWithAdj H length beta revEdgeAdj y).settled :=
    (hspec.2 v).mp (halp.symm ▸ hfin)
  rcases reconstruct_outside_of_psi hspec.1 v hv_set with ⟨q, hpsi, hwt⟩
  exact ⟨q, hpsi, hwt.trans halp⟩

/-- **Priority-Queue Operation Bounds for Algorithm 4 (`main.tex:780-781`)**:
`extractCount ≤ |V|`, `insertCount ≤ |V|`, `decreaseKeyCount ≤ ∑_e |T_e|`, and
`edgeTouchCount ≤ ∑_e |T_e|` (yielding $O(n \lg n + t)$ with a Fibonacci heap and $O(t \lg n)$
with a binary heap; see `README.md` `## Formalization Notes` regarding `main.tex:781`). -/
theorem viterbiOutsideWithAdj_op_bounds [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞)
    (revEdgeAdj : V → List E) (hadj_nodup : ∀ x, (revEdgeAdj x).Nodup)
    (hadj_mem : ∀ x e, e ∈ revEdgeAdj x ↔ H.head e = x) (y : V) :
    let st := viterbiOutsideWithAdj H length beta revEdgeAdj y
    st.extractCount ≤ Fintype.card V ∧
    st.insertCount ≤ Fintype.card V ∧
    st.decreaseKeyCount ≤ ∑ e : E, (H.tails e).length ∧
    st.edgeTouchCount ≤ ∑ e : E, (H.tails e).length := by
  classical
  have hspec := viterbiOutsideLoop_spec H length beta revEdgeAdj hadj_nodup hadj_mem y
    (Fintype.card V) (viterbiOutsideInit y) (viterbiOutsideInit_inv H length beta y)
    (by simp [viterbiOutsideInit])
  dsimp only [viterbiOutsideWithAdj]
  set st := viterbiOutsideLoop H length beta revEdgeAdj (Fintype.card V) (viterbiOutsideInit y)
  have hinv := hspec.1
  have htouch_le : st.edgeTouchCount ≤ ∑ e : E, (H.tails e).length := by
    rw [hinv.touch_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  refine ⟨?_, ?_, le_trans hinv.decrease_le htouch_le, htouch_le⟩
  · rw [hinv.extract_eq]; exact Finset.card_le_univ _
  · rw [hinv.insert_eq]; exact Finset.card_le_univ _

/-- **Optimality of Algorithm 4 (`viterbiOutside`) with canonical reversed edge adjacency**. -/
theorem viterbiOutside_alpha_eq_outsideCost [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y v : V) :
    (viterbiOutside H length beta y).alpha v = outsideCost H length beta y v :=
  viterbiOutsideWithAdj_alpha_eq_outsideCost H length beta (defaultRevEdgeAdj H)
    (defaultRevEdgeAdj_nodup H) (mem_defaultRevEdgeAdj_iff H) y v

/-- **Optimal Outside-Path Reconstruction for `viterbiOutside`**. -/
theorem viterbiOutside_psi_optimal_path [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y v : V)
    (hfin : outsideCost H length beta y v < ⊤) :
    let st := viterbiOutside H length beta y
    ∃ q : OutsidePath H y v,
      q.FollowsPsi st.psi ∧ q.weight length beta = outsideCost H length beta y v :=
  viterbiOutsideWithAdj_psi_optimal_path H length beta (defaultRevEdgeAdj H)
    (defaultRevEdgeAdj_nodup H) (mem_defaultRevEdgeAdj_iff H) y v hfin

/-- **Priority-Queue Operation Bounds for `viterbiOutside`**. -/
theorem viterbiOutside_op_bounds [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) (y : V) :
    let st := viterbiOutside H length beta y
    st.extractCount ≤ Fintype.card V ∧
    st.insertCount ≤ Fintype.card V ∧
    st.decreaseKeyCount ≤ ∑ e : E, (H.tails e).length ∧
    st.edgeTouchCount ≤ ∑ e : E, (H.tails e).length :=
  viterbiOutsideWithAdj_op_bounds H length beta (defaultRevEdgeAdj H)
    (defaultRevEdgeAdj_nodup H) (mem_defaultRevEdgeAdj_iff H) y

/-- **Semantic Attainment of Outside Cost**: on any finite hypergraph, whenever
`outsideCost H length beta y v < ⊤`, there exists a concrete `OutsidePath H y v` attaining
the exact infimum `outsideCost H length beta y v`. -/
theorem exists_optimal_outsidePath [Finite V] [Finite E]
    (H : OrderedHypergraph V E) (length : E → ℝ≥0) (beta : V → ℝ≥0∞) {y v : V}
    (hfin : outsideCost H length beta y v < ⊤) :
    ∃ q : OutsidePath H y v, q.weight length beta = outsideCost H length beta y v := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype E
  rcases viterbiOutside_psi_optimal_path H length beta y v hfin with ⟨q, _, hq⟩
  exact ⟨q, hq⟩

/-- **Decrease-Key Lower Bound for Algorithm 4 (`main.tex:781`)**: on a family of hypergraphs with
constant $m = 2$ hyperarcs of arity $k$ (so $n = k + 1$, $t = 2k$), `viterbiOutsideWithAdj`
executes exactly $k$ `DECREASE-KEY` operations — unboundedly exceeding $m = 2$ and establishing
that binary-heap complexity is $\Theta(t \lg n)$ rather than $O(m \lg n + t)$ (while Fibonacci
heap remains $O(n \lg n + t)$). -/
theorem viterbiOutside_decreaseKey_unbounded_over_m (k : ℕ) :
    let H : OrderedHypergraph (Option (Fin k)) Bool :=
      { head := fun _ ↦ none
        tails := fun _ ↦ (List.finRange k).map some }
    let len : Bool → ℝ≥0 := fun b ↦ if b then 1 else 2
    let revAdj : Option (Fin k) → List Bool := fun | none => [false, true] | some _ => []
    (∀ x, (revAdj x).Nodup) ∧
    (∀ x e, e ∈ revAdj x ↔ H.head e = x) ∧
    Fintype.card Bool = 2 ∧
    (viterbiOutsideWithAdj H len (fun _ ↦ 0) revAdj none).decreaseKeyCount = k := by
  intro H len revAdj
  refine ⟨fun x ↦ by cases x <;> simp [revAdj],
    fun x e ↦ by cases x <;> cases e <;> simp [revAdj, H],
    Fintype.card_bool, ?_⟩
  have hce : ∀ (e : Bool) (j : Fin (H.tails e).length),
      costExcept H len (fun _ ↦ 0) e j = (len e : ℝ≥0∞) := by
    intro e j; simp [costExcept]
  have hlen_tails : ∀ e : Bool, (H.tails e).length = k := fun _ ↦ by simp [H]
  have hget : ∀ (e : Bool) (j : Fin (H.tails e).length),
      (H.tails e).get j = some ⟨j.1, by simpa [H] using j.2⟩ := by
    intro e j; simp [H]
  have hget_inj : ∀ (e : Bool) {j₁ j₂ : Fin (H.tails e).length},
      (H.tails e).get j₁ = (H.tails e).get j₂ → j₁ = j₂ := by
    intro e j₁ j₂ heq
    rw [hget, hget] at heq
    have hfin : (⟨j₁.1, by simpa [H] using j₁.2⟩ : Fin k) = ⟨j₂.1, by simpa [H] using j₂.2⟩ :=
      Option.some.inj heq
    have hval : j₁.1 = j₂.1 := congrArg (Fin.val : Fin k → ℕ) hfin
    exact Fin.ext hval
  have hstep1 :
      let st0 : ViterbiOutsideState (Option (Fin k)) Bool :=
        { viterbiOutsideInit (E := Bool) none with
          settled := {none}
          popOrder := Function.update (fun _ ↦ 0) none 0
          extractCount := 1 }
      let st1 := relaxOutsideEdge H len (fun _ ↦ 0) st0 false
      st1.alpha none = 0 ∧
      (∀ i : Fin k, st1.alpha (some i) = 2) ∧
      st1.settled = {none} ∧
      st1.decreaseKeyCount = 0 := by
    intro st0
    have hfold : ∀ (js : List (Fin (H.tails false).length))
        (acc : ViterbiOutsideState (Option (Fin k)) Bool),
        js.Nodup →
        acc.alpha none = 0 →
        acc.settled = {none} →
        (∀ j ∈ js, acc.alpha ((H.tails false).get j) = ⊤) →
        acc.decreaseKeyCount = 0 →
        let acc' := js.foldl (relaxOutsideTail H len (fun _ ↦ 0) false) acc
        acc'.alpha none = 0 ∧
        acc'.settled = {none} ∧
        (∀ j ∈ js, acc'.alpha ((H.tails false).get j) = 2) ∧
        (∀ i : Fin k, (∀ j ∈ js, (H.tails false).get j ≠ some i) →
          acc'.alpha (some i) = acc.alpha (some i)) ∧
        acc'.decreaseKeyCount = 0 := by
      intro js
      induction js with
      | nil =>
        intro acc _ h0 hset _ hdec
        exact ⟨h0, hset, fun _ h ↦ by simp at h, fun _ _ ↦ rfl, hdec⟩
      | cons j₀ js' ih =>
        intro acc hnd h0 hset htop hdec
        rw [List.nodup_cons] at hnd
        have hj₀_top : acc.alpha ((H.tails false).get j₀) = ⊤ := htop j₀ List.mem_cons_self
        have hc' : acc.alpha (H.head false) + costExcept H len (fun _ ↦ 0) false j₀ = 2 := by
          simp [H, h0, hce, len]
        let acc₁ : ViterbiOutsideState (Option (Fin k)) Bool :=
          { acc with
            alpha := Function.update acc.alpha ((H.tails false).get j₀) 2
            psi := Function.update acc.psi ((H.tails false).get j₀) (some false)
            insertCount := acc.insertCount + 1
            edgeTouchCount := acc.edgeTouchCount + 1 }
        have hstep_eq : relaxOutsideTail H len (fun _ ↦ 0) false acc j₀ = acc₁ := by
          unfold relaxOutsideTail; dsimp only; rw [hc']
          split_ifs with h1
          · rfl
          · exact (h1 (by rw [hj₀_top]; exact ENNReal.coe_lt_top)).elim
        have hne_none : (none : Option (Fin k)) ≠ (H.tails false).get j₀ := by
          rw [hget]; simp
        have hrec := ih acc₁ hnd.2
          (by simp only [acc₁, Function.update_of_ne hne_none, h0]) hset
          (fun j hj ↦ by
            have hne : (H.tails false).get j ≠ (H.tails false).get j₀ := fun heq ↦
              hnd.1 ((hget_inj false heq) ▸ hj)
            simp only [acc₁, Function.update_of_ne hne]
            exact htop j (List.mem_cons_of_mem _ hj))
          hdec
        dsimp only [List.foldl]
        rw [hstep_eq]
        refine ⟨hrec.1, hrec.2.1, fun j hj ↦ ?_, fun i hi ↦ ?_, hrec.2.2.2.2⟩
        · rcases List.mem_cons.mp hj with rfl | hj
          · have hnot : ∀ j' ∈ js',
                (H.tails false).get j' ≠ some ⟨j.1, by simpa [H] using j.2⟩ := by
              intro j' hj' heq
              rw [← hget false j] at heq
              exact hnd.1 ((hget_inj false heq) ▸ hj')
            rw [hget, hrec.2.2.2.1 _ hnot, ← hget]
            simp [acc₁]
          · exact hrec.2.2.1 j hj
        · have hne : some i ≠ (H.tails false).get j₀ := (hi j₀ List.mem_cons_self).symm
          rw [hrec.2.2.2.1 i (fun j hj ↦ hi j (List.mem_cons_of_mem _ hj))]
          simp only [acc₁, Function.update_of_ne hne]
    have hres := hfold (List.finRange (H.tails false).length) st0 (List.nodup_finRange _)
      (by simp [st0, viterbiOutsideInit]) rfl
      (fun j _ ↦ by rw [hget]; simp [st0, viterbiOutsideInit]) rfl
    dsimp only [relaxOutsideEdge]
    refine ⟨hres.1, fun i ↦ ?_, hres.2.1, hres.2.2.2.2⟩
    have hi : i.1 < (H.tails false).length := by simp [H]
    have h2 := hres.2.2.1 ⟨i.1, hi⟩ (List.mem_finRange _)
    rw [hget] at h2
    exact h2
  have hstep2 :
      let st0 : ViterbiOutsideState (Option (Fin k)) Bool :=
        { viterbiOutsideInit (E := Bool) none with
          settled := {none}
          popOrder := Function.update (fun _ ↦ 0) none 0
          extractCount := 1 }
      let st1 := relaxOutsideEdge H len (fun _ ↦ 0) st0 false
      let st2 := relaxOutsideEdge H len (fun _ ↦ 0) st1 true
      st2.alpha none = 0 ∧
      (∀ i : Fin k, st2.alpha (some i) = 1) ∧
      st2.settled = {none} ∧
      st2.decreaseKeyCount = k := by
    intro st0 st1
    have hfold : ∀ (js : List (Fin (H.tails true).length))
        (acc : ViterbiOutsideState (Option (Fin k)) Bool),
        js.Nodup →
        acc.alpha none = 0 →
        acc.settled = {none} →
        (∀ j ∈ js, acc.alpha ((H.tails true).get j) = 2) →
        let acc' := js.foldl (relaxOutsideTail H len (fun _ ↦ 0) true) acc
        acc'.alpha none = 0 ∧
        acc'.settled = {none} ∧
        (∀ j ∈ js, acc'.alpha ((H.tails true).get j) = 1) ∧
        (∀ i : Fin k, (∀ j ∈ js, (H.tails true).get j ≠ some i) →
          acc'.alpha (some i) = acc.alpha (some i)) ∧
        acc'.decreaseKeyCount = acc.decreaseKeyCount + js.length := by
      intro js
      induction js with
      | nil =>
        intro acc _ h0 hset _
        exact ⟨h0, hset, fun _ h ↦ by simp at h, fun _ _ ↦ rfl, rfl⟩
      | cons j₀ js' ih =>
        intro acc hnd h0 hset htwo
        rw [List.nodup_cons] at hnd
        have hj₀_two : acc.alpha ((H.tails true).get j₀) = 2 := htwo j₀ List.mem_cons_self
        have hc' : acc.alpha (H.head true) + costExcept H len (fun _ ↦ 0) true j₀ = 1 := by
          simp [H, h0, hce, len]
        let acc₁ : ViterbiOutsideState (Option (Fin k)) Bool :=
          { acc with
            alpha := Function.update acc.alpha ((H.tails true).get j₀) 1
            psi := Function.update acc.psi ((H.tails true).get j₀) (some true)
            decreaseKeyCount := acc.decreaseKeyCount + 1
            edgeTouchCount := acc.edgeTouchCount + 1 }
        have hstep_eq : relaxOutsideTail H len (fun _ ↦ 0) true acc j₀ = acc₁ := by
          unfold relaxOutsideTail; dsimp only; rw [hc']
          split_ifs with h1 h2
          · rw [hj₀_two] at h2; exact absurd h2 (by norm_num)
          · rfl
          · rw [hj₀_two] at h1; exact absurd (by norm_num : (1 : ℝ≥0∞) < 2) h1
        have hne_none : (none : Option (Fin k)) ≠ (H.tails true).get j₀ := by
          rw [hget]; simp
        have hrec := ih acc₁ hnd.2
          (by simp only [acc₁, Function.update_of_ne hne_none, h0]) hset
          (fun j hj ↦ by
            have hne : (H.tails true).get j ≠ (H.tails true).get j₀ := fun heq ↦
              hnd.1 ((hget_inj true heq) ▸ hj)
            simp only [acc₁, Function.update_of_ne hne]
            exact htwo j (List.mem_cons_of_mem _ hj))
        dsimp only [List.foldl]
        rw [hstep_eq]
        refine ⟨hrec.1, hrec.2.1, fun j hj ↦ ?_, fun i hi ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hj with rfl | hj
          · have hnot : ∀ j' ∈ js',
                (H.tails true).get j' ≠ some ⟨j.1, by simpa [H] using j.2⟩ := by
              intro j' hj' heq
              rw [← hget true j] at heq
              exact hnd.1 ((hget_inj true heq) ▸ hj')
            rw [hget, hrec.2.2.2.1 _ hnot, ← hget]
            simp [acc₁]
          · exact hrec.2.2.1 j hj
        · have hne : some i ≠ (H.tails true).get j₀ := (hi j₀ List.mem_cons_self).symm
          rw [hrec.2.2.2.1 i (fun j hj ↦ hi j (List.mem_cons_of_mem _ hj))]
          simp only [acc₁, Function.update_of_ne hne]
        · rw [hrec.2.2.2.2]; simp only [acc₁, List.length_cons]; omega
    have hres := hfold (List.finRange (H.tails true).length) st1 (List.nodup_finRange _)
      hstep1.1 hstep1.2.2.1 (fun j _ ↦ by rw [hget]; exact hstep1.2.1 _)
    dsimp only [relaxOutsideEdge]
    refine ⟨hres.1, fun i ↦ ?_, hres.2.1, ?_⟩
    · have hi : i.1 < (H.tails true).length := by simp [H]
      have h1 := hres.2.2.1 ⟨i.1, hi⟩ (List.mem_finRange _)
      rw [hget] at h1
      exact h1
    · rw [hres.2.2.2.2, hstep1.2.2.2, zero_add, List.length_finRange, hlen_tails]
  have hnoop : ∀ (fuel : ℕ) (st : ViterbiOutsideState (Option (Fin k)) Bool),
      none ∈ st.settled →
      (viterbiOutsideLoop H len (fun _ ↦ 0) revAdj fuel st).decreaseKeyCount =
        st.decreaseKeyCount := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ f ih =>
      intro st hnone
      classical
      dsimp only [viterbiOutsideLoop]
      split_ifs with hQ
      · let x := pickMin _ st.alpha hQ
        have hx_not : x ∉ st.settled := (Finset.mem_filter.mp (pickMin_mem _ st.alpha hQ)).2.1
        have hx_ne : x ≠ none := fun h ↦ hx_not (h ▸ hnone)
        cases hx : x with
        | none => exact (hx_ne hx).elim
        | some i =>
          simpa [x, hx, revAdj] using ih _ (Finset.mem_insert_of_mem hnone)
      · rfl
  have hcard : Fintype.card (Option (Fin k)) = k + 1 := by simp
  dsimp only [viterbiOutsideWithAdj]
  rw [hcard]
  classical
  dsimp only [viterbiOutsideLoop]
  have hQ0 : (Finset.univ.filter fun v : Option (Fin k) ↦
      v ∉ (viterbiOutsideInit (E := Bool) none).settled ∧
      (viterbiOutsideInit (E := Bool) none).alpha v < ⊤) = {none} := by
    ext v; rw [Finset.mem_filter]; cases v <;> simp [viterbiOutsideInit]
  have hQ0_ne : (Finset.univ.filter fun v : Option (Fin k) ↦
      v ∉ (viterbiOutsideInit (E := Bool) none).settled ∧
      (viterbiOutsideInit (E := Bool) none).alpha v < ⊤).Nonempty := by
    rw [hQ0]; exact Finset.singleton_nonempty none
  split_ifs
  have hpick : pickMin _ (viterbiOutsideInit (E := Bool) none).alpha hQ0_ne = none :=
    Finset.mem_singleton.mp
      (hQ0 ▸ pickMin_mem _ (viterbiOutsideInit (E := Bool) none).alpha hQ0_ne)
  rw [hpick]
  let st0 : ViterbiOutsideState (Option (Fin k)) Bool :=
    { viterbiOutsideInit (E := Bool) none with
      settled := {none}
      popOrder := Function.update (fun _ ↦ 0) none 0
      extractCount := 1 }
  have hst0 :
      ({ viterbiOutsideInit (E := Bool) (none : Option (Fin k)) with
        settled := insert none (viterbiOutsideInit (E := Bool) (none : Option (Fin k))).settled
        popOrder := Function.update
          (viterbiOutsideInit (E := Bool) (none : Option (Fin k))).popOrder none
          (viterbiOutsideInit (E := Bool) (none : Option (Fin k))).settled.card
        extractCount :=
          (viterbiOutsideInit (E := Bool) (none : Option (Fin k))).extractCount + 1 } :
        ViterbiOutsideState (Option (Fin k)) Bool) = st0 := by
    simp [st0, viterbiOutsideInit]
  change (viterbiOutsideLoop H len (fun _ ↦ 0) revAdj k
    (relaxOutsideEdge H len (fun _ ↦ 0)
      (relaxOutsideEdge H len (fun _ ↦ 0) _ false) true)).decreaseKeyCount = k
  rw [hst0]
  have hnone_in : (none : Option (Fin k)) ∈
      (relaxOutsideEdge H len (fun _ ↦ 0)
        (relaxOutsideEdge H len (fun _ ↦ 0) st0 false) true).settled := by
    rw [hstep2.2.2.1]; exact Finset.mem_singleton_self none
  rw [hnoop k _ hnone_in]
  exact hstep2.2.2.2

end Algorithm4

end Papers.arxiv_1502_02328
