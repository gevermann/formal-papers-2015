module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_1502_02328.Hypergraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Reachability (Algorithms 1 & 3) and Minimal Unweighted Pruning

This module formalizes Section 3 (unweighted reachability and pruning) of Jonathan Graehl's
*Context-free Algorithms* (`main.tex`, lines 464–522 and 631–695,
`arXiv:1502.02328`):

- **Algorithm 1 (single-source-set hypergraph reachability, `main.tex:469-522`)**:
  counter-decrementing hypergraph reachability (`reachFromWithAdj`, `reachFrom`), proving exact
  equivalence with `Hyperpath H X y` under `HasNonemptyTails` (`reachFromWithAdj_mem_iff_hyperpath`,
  `reachFrom_mem_iff_hyperpath`) and the exact linear step bound
  `reachFromWithAdj_steps_le` ($\le \sum_e |T_e|$).
- **Algorithm 3 (single-destination hypergraph reachability, `main.tex:653-695`)**:
  backward reachability built directly on `Cslib.Algorithms.Lean.DFS.dfs` (`reachToWithAdj`,
  `reachTo`), proving equivalence with backward projected-graph reachability and existence of a
  hyperpath-tree using the vertex (`mem_reachTo_iff_exists_tree_using`) plus the linear DFS
  edge-traversal bound (`reachToWithAdj_outDegreeSum_le`).
- **Two-pass unweighted pruning minimality (`main.tex:637-652`)**: `unweightedPruneVertices`,
  `unweightedPruneEdges`, exact characterization by occurrence in hyperpath-trees $X \leadsto_G y$
  (`mem_unweightedPruneVertices_iff`, `mem_unweightedPruneEdges_iff`), exact tree-preserving
  bijection (`unweightedPruneEquivTrees`), uniqueness/minimality (`unweightedPrune_minimal`),
  and algorithmic agreement with running Algorithm 1 followed by Algorithm 3 on the restriction
  (`twoPassUnweightedPrune_eq`).
-/

public section

namespace Papers.arxiv_1502_02328

universe u v

/-! ### Algorithm 1: Single-Source-Set Hypergraph Reachability (`main.tex:469-522`) -/

section Algorithm1

variable {V : Type u} {E : Type v}

/-- Mutable state of Algorithm 1 (`main.tex:469-522`), tracking the reached
vertex set `reached` ($B$), remaining unsatisfied tail counts `rem` ($r[i]$), scanned
`(tail, edge)` pairs `processed`, and total inner edge-inspection steps `steps`. -/
@[ext]
structure ReachFromState (V : Type u) (E : Type v) where
  /-- Set of vertices currently marked reachable (`B[y] = true`). -/
  reached : Finset V
  /-- Remaining tail-vertex counter `r[i]` for each hyperarc `e`. -/
  rem : E → ℕ
  /-- Set of `(tail, edge)` incidences already processed by `REACH`. -/
  processed : Finset (V × E)
  /-- Total count of inner edge-inspection iterations executed. -/
  steps : ℕ

/-- Initial state of Algorithm 1: `B[y] := false` for all `y`, `r[i] := |T_i|` for each edge `i`
(`main.tex:493-503`). -/
def reachFromInit [DecidableEq V] (H : OrderedHypergraph V E) : ReachFromState V E where
  reached := ∅
  rem e := (H.tails e).toFinset.card
  processed := ∅
  steps := 0

/-- Recursive `REACH(y)` procedure of Algorithm 1 (`main.tex:509-520`) with explicit recursion
budget `fuel` (sufficient at `Fintype.card V`), given incident-edge adjacency lists `adj`. -/
def reachAux [DecidableEq V] [DecidableEq E] (H : OrderedHypergraph V E) (adj : V → List E) :
    ℕ → V → ReachFromState V E → ReachFromState V E
  | 0, _, st => st
  | fuel + 1, y, st =>
    if y ∈ st.reached then st
    else
      let st₀ : ReachFromState V E := { st with reached := insert y st.reached }
      (adj y).foldl (fun acc e ↦
        let acc₁ : ReachFromState V E :=
          { acc with processed := insert (y, e) acc.processed, steps := acc.steps + 1 }
        if H.head e ∈ acc₁.reached then acc₁
        else
          let r' := acc₁.rem e - 1
          let acc₂ : ReachFromState V E :=
            { acc₁ with rem := Function.update acc₁.rem e r' }
          if r' = 0 then reachAux H adj fuel (H.head e) acc₂ else acc₂) st₀

/-- Executable Algorithm 1 (`main.tex:469-522`) parameterized by explicit
incident-edge adjacency lists `adj` and source list `sources`. -/
def reachFromWithAdj [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (adj : V → List E) (sources : List V) : ReachFromState V E :=
  sources.foldl (fun st y ↦ reachAux H adj (Fintype.card V) y st) (reachFromInit H)

/-- Canonical incident-edge adjacency list `Adj[y] = { i | y ∈ T_i }` for a finite hypergraph. -/
noncomputable def defaultOutAdj [Fintype E] [DecidableEq V]
    (H : OrderedHypergraph V E) (y : V) : List E :=
  (Finset.univ.filter fun e : E ↦ y ∈ H.tails e).toList

/-- `defaultOutAdj H y` contains no duplicate hyperarcs. -/
theorem defaultOutAdj_nodup [Fintype E] [DecidableEq V] (H : OrderedHypergraph V E) (y : V) :
    (defaultOutAdj H y).Nodup :=
  Finset.nodup_toList (Finset.univ.filter fun e : E ↦ y ∈ H.tails e)

/-- Membership in `defaultOutAdj H y` characterizes hyperarcs having `y` as a tail. -/
@[simp]
theorem mem_defaultOutAdj_iff [Fintype E] [DecidableEq V] (H : OrderedHypergraph V E)
    (y : V) (e : E) :
    e ∈ defaultOutAdj H y ↔ y ∈ H.tails e := by
  change e ∈ (Finset.univ.filter fun e' : E ↦ y ∈ H.tails e').toList ↔ y ∈ H.tails e
  simp

/-- Canonical Algorithm 1 (`main.tex:469-522`) on a finite hypergraph and source finset `X`. -/
noncomputable def reachFrom [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (X : Finset V) : ReachFromState V E :=
  reachFromWithAdj H (defaultOutAdj H) X.toList

private structure ReachFromBaseInv [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (X : Set V) (adj : V → List E)
    (active : Finset V) (st : ReachFromState V E) : Prop where
  sound : ∀ v ∈ st.reached, Hyperpath H X v
  proc_sub : ∀ p ∈ st.processed, p.1 ∈ st.reached ∧ p.1 ∈ H.tails p.2
  rem_eq : ∀ e : E, H.head e ∉ st.reached →
    st.rem e = ((H.tails e).toFinset.filter fun t ↦ (t, e) ∉ st.processed).card
  steps_eq : st.steps = st.processed.card
  active_sub : active ⊆ st.reached
  closed_outside : ∀ v ∈ st.reached, v ∉ active → ∀ e ∈ adj v, (v, e) ∈ st.processed

private theorem reachFromInit_baseInv [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (X : Set V) (adj : V → List E) :
    ReachFromBaseInv H X adj ∅ (reachFromInit H) where
  sound _ h := False.elim (Finset.notMem_empty _ h)
  proc_sub _ h := False.elim (Finset.notMem_empty _ h)
  rem_eq _ _ := by simp [reachFromInit]
  steps_eq := rfl
  active_sub := Finset.empty_subset _
  closed_outside _ h := False.elim (Finset.notMem_empty _ h)

private theorem reachFromInit_nonzero [DecidableEq V]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails) (e : E) :
    0 < (reachFromInit H).rem e := by
  simp only [reachFromInit, Finset.card_pos]
  cases ht : H.tails e with
  | nil => exact (hne e ht).elim
  | cons x xs => exact ⟨x, by simp⟩

private theorem reachAux_spec [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (X : Set V) (adj : V → List E)
    (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e) :
    ∀ (fuel : ℕ) (active : Finset V) (y : V) (st : ReachFromState V E),
      ReachFromBaseInv H X adj active st →
      (∀ e : E, H.head e ∉ st.reached → H.head e ≠ y → 0 < st.rem e) →
      Fintype.card V - st.reached.card ≤ fuel →
      Hyperpath H X y →
      let st' := reachAux H adj fuel y st
      ReachFromBaseInv H X adj active st' ∧
      (∀ e : E, H.head e ∉ st'.reached → 0 < st'.rem e) ∧
      st.reached ⊆ st'.reached ∧
      st.processed ⊆ st'.processed ∧
      y ∈ st'.reached ∧
      (∀ v ∈ active, ∀ e, (v, e) ∈ st'.processed ↔ (v, e) ∈ st.processed)
  | 0, active, y, st, hinv, hzero, hfuel, _ => by
    dsimp only [reachAux]
    have hcard : st.reached.card = Fintype.card V := by
      have hle := Finset.card_le_univ st.reached
      omega
    have huniv : st.reached = Finset.univ := Finset.eq_univ_of_card st.reached hcard
    have hy : y ∈ st.reached := by rw [huniv]; exact Finset.mem_univ y
    refine ⟨hinv, fun e he ↦ False.elim (he (by rw [huniv]; exact Finset.mem_univ _)),
      Finset.Subset.refl _, Finset.Subset.refl _, hy, fun _ _ _ ↦ Iff.rfl⟩
  | fuel + 1, active, y, st, hinv, hzero, hfuel, hy_path => by
    dsimp only [reachAux]
    split_ifs with hy
    · refine ⟨hinv, fun e he ↦ hzero e he (fun h ↦ he (h ▸ hy)),
        Finset.Subset.refl _, Finset.Subset.refl _, hy, fun _ _ _ ↦ Iff.rfl⟩
    · have hy_not_active : y ∉ active := fun h ↦ hy (hinv.active_sub h)
      let st₀ : ReachFromState V E := { st with reached := insert y st.reached }
      have hcard₀ : st₀.reached.card = st.reached.card + 1 :=
        Finset.card_insert_of_notMem hy
      have hfuel₀ : Fintype.card V - st₀.reached.card ≤ fuel := by omega
      have hinv₀ : ReachFromBaseInv H X adj (insert y active) st₀ :=
        { sound := fun v hv ↦ by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hy_path
            · exact hinv.sound v hv
          proc_sub := fun p hp ↦
            ⟨Finset.mem_insert_of_mem (hinv.proc_sub p hp).1, (hinv.proc_sub p hp).2⟩
          rem_eq := fun e he ↦
            hinv.rem_eq e (fun h ↦ he (Finset.mem_insert_of_mem h))
          steps_eq := hinv.steps_eq
          active_sub := Finset.insert_subset_insert y hinv.active_sub
          closed_outside := fun v hv hv_not ↦ by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact (hv_not (Finset.mem_insert_self v active)).elim
            · exact hinv.closed_outside v hv (fun h ↦ hv_not (Finset.mem_insert_of_mem h)) }
      have hzero₀ : ∀ e : E, H.head e ∉ st₀.reached → 0 < st₀.rem e := by
        intro e he
        exact hzero e (fun h ↦ he (Finset.mem_insert_of_mem h))
          (fun h ↦ he (h ▸ Finset.mem_insert_self y st.reached))
      have hloop : ∀ (es : List E) (acc : ReachFromState V E),
          es.Nodup →
          (∀ e ∈ es, y ∈ H.tails e) →
          (∀ e ∈ es, (y, e) ∉ acc.processed) →
          ReachFromBaseInv H X adj (insert y active) acc →
          (∀ e : E, H.head e ∉ acc.reached → 0 < acc.rem e) →
          Fintype.card V - acc.reached.card ≤ fuel →
          let acc' := es.foldl (fun acc e ↦
            let acc₁ : ReachFromState V E :=
              { acc with processed := insert (y, e) acc.processed, steps := acc.steps + 1 }
            if H.head e ∈ acc₁.reached then acc₁
            else
              let r' := acc₁.rem e - 1
              let acc₂ : ReachFromState V E :=
                { acc₁ with rem := Function.update acc₁.rem e r' }
              if r' = 0 then reachAux H adj fuel (H.head e) acc₂ else acc₂) acc
          ReachFromBaseInv H X adj (insert y active) acc' ∧
          (∀ e : E, H.head e ∉ acc'.reached → 0 < acc'.rem e) ∧
          acc.reached ⊆ acc'.reached ∧
          acc.processed ⊆ acc'.processed ∧
          (∀ e ∈ es, (y, e) ∈ acc'.processed) ∧
          (∀ v ∈ active, ∀ e, (v, e) ∈ acc'.processed ↔ (v, e) ∈ acc.processed) := by
        intro es
        induction es with
        | nil =>
          intro acc _ _ _ hacc hacc_z _
          exact ⟨hacc, hacc_z, Finset.Subset.refl _, Finset.Subset.refl _,
            fun _ h ↦ by simp at h, fun _ _ _ ↦ Iff.rfl⟩
        | cons e₀ es' ih =>
          intro acc hnd hmem_es hnot_proc hacc hacc_z hfuel_acc
          rw [List.nodup_cons] at hnd
          have he₀_tail : y ∈ H.tails e₀ := hmem_es e₀ (List.mem_cons_self ..)
          have he₀_not_proc : (y, e₀) ∉ acc.processed := hnot_proc e₀ (List.mem_cons_self ..)
          let acc₁ : ReachFromState V E :=
            { acc with processed := insert (y, e₀) acc.processed, steps := acc.steps + 1 }
          have hy_mem_acc : y ∈ acc.reached :=
            hacc.active_sub (Finset.mem_insert_self y active)
          have hsteps₁ : acc₁.steps = acc₁.processed.card := by
            simp only [acc₁, Finset.card_insert_of_notMem he₀_not_proc, hacc.steps_eq]
          have hproc₁ : ∀ p ∈ acc₁.processed, p.1 ∈ acc₁.reached ∧ p.1 ∈ H.tails p.2 := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp
            · exact ⟨hy_mem_acc, he₀_tail⟩
            · exact hacc.proc_sub p hp
          have hfilt_ne : ∀ e : E, e ≠ e₀ →
              ((H.tails e).toFinset.filter fun t ↦ (t, e) ∉ acc₁.processed) =
              ((H.tails e).toFinset.filter fun t ↦ (t, e) ∉ acc.processed) := by
            intro e hne
            ext t
            simp [acc₁, hne]
          let accNext : ReachFromState V E :=
            if H.head e₀ ∈ acc₁.reached then acc₁
            else
              let r' := acc₁.rem e₀ - 1
              let acc₂ : ReachFromState V E :=
                { acc₁ with rem := Function.update acc₁.rem e₀ r' }
              if r' = 0 then reachAux H adj fuel (H.head e₀) acc₂ else acc₂
          have hstep :
              ReachFromBaseInv H X adj (insert y active) accNext ∧
              (∀ e : E, H.head e ∉ accNext.reached → 0 < accNext.rem e) ∧
              acc.reached ⊆ accNext.reached ∧
              acc.processed ⊆ accNext.processed ∧
              (y, e₀) ∈ accNext.processed ∧
              (∀ e ∈ es', (y, e) ∉ accNext.processed) ∧
              (∀ v ∈ active, ∀ e, (v, e) ∈ accNext.processed ↔ (v, e) ∈ acc.processed) := by
            by_cases hhead : H.head e₀ ∈ acc₁.reached
            · have hEq : accNext = acc₁ := by simp [accNext, hhead]
              rw [hEq]
              refine ⟨?_, fun e he ↦ hacc_z e he, Finset.Subset.refl _, Finset.subset_insert _ _,
                Finset.mem_insert_self _ _, ?_, ?_⟩
              · exact
                  { sound := hacc.sound
                    proc_sub := hproc₁
                    rem_eq := fun e he ↦ by
                      have hne : e ≠ e₀ := fun h ↦ he (h ▸ hhead)
                      rw [hfilt_ne e hne]
                      exact hacc.rem_eq e he
                    steps_eq := hsteps₁
                    active_sub := hacc.active_sub
                    closed_outside := fun v hv hv_not e he ↦
                      Finset.mem_insert_of_mem (hacc.closed_outside v hv hv_not e he) }
              · intro e he
                simp only [acc₁, Finset.mem_insert, Prod.mk.injEq, true_and, not_or]
                exact ⟨fun h ↦ hnd.1 (h ▸ he), hnot_proc e (List.mem_cons_of_mem _ he)⟩
              · intro v hv e
                have hvy : v ≠ y := fun h ↦ hy_not_active (h ▸ hv)
                simp [acc₁, hvy]
            · have hfilt_e₀ :
                  ((H.tails e₀).toFinset.filter fun t ↦ (t, e₀) ∉ acc₁.processed) =
                  ((H.tails e₀).toFinset.filter fun t ↦ (t, e₀) ∉ acc.processed).erase y := by
                ext t
                simp only [acc₁, Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq, and_true,
                  not_or, Finset.mem_erase]
                tauto
              have hy_in_filt :
                  y ∈ (H.tails e₀).toFinset.filter fun t ↦ (t, e₀) ∉ acc.processed := by
                simp only [Finset.mem_filter, List.mem_toFinset]
                exact ⟨he₀_tail, he₀_not_proc⟩
              have hcard_e₀ :
                  ((H.tails e₀).toFinset.filter fun t ↦ (t, e₀) ∉ acc₁.processed).card =
                  acc.rem e₀ - 1 := by
                rw [hfilt_e₀, Finset.card_erase_of_mem hy_in_filt, hacc.rem_eq e₀ hhead]
              let r' := acc₁.rem e₀ - 1
              let acc₂ : ReachFromState V E :=
                { acc₁ with rem := Function.update acc₁.rem e₀ r' }
              have hinv₂ : ReachFromBaseInv H X adj (insert y active) acc₂ :=
                { sound := hacc.sound
                  proc_sub := hproc₁
                  rem_eq := fun e he ↦ by
                    by_cases hee : e = e₀
                    · subst hee
                      simp only [acc₂, Function.update_self]
                      exact hcard_e₀.symm
                    · simp only [acc₂, Function.update_of_ne hee]
                      rw [hfilt_ne e hee]
                      exact hacc.rem_eq e he
                  steps_eq := hsteps₁
                  active_sub := hacc.active_sub
                  closed_outside := fun v hv hv_not e he ↦
                    Finset.mem_insert_of_mem (hacc.closed_outside v hv hv_not e he) }
              by_cases hr0 : r' = 0
              · have hEq : accNext = reachAux H adj fuel (H.head e₀) acc₂ := by
                  simp [accNext, hhead, r', acc₂, hr0]
                rw [hEq]
                have hhead_path : Hyperpath H X (H.head e₀) := by
                  apply Hyperpath.step e₀
                  intro t ht
                  have hcard0 :
                      ((H.tails e₀).toFinset.filter fun u ↦ (u, e₀) ∉ acc₁.processed).card = 0 := by
                    rw [hcard_e₀]
                    exact hr0
                  have hempty := Finset.card_eq_zero.mp hcard0
                  have hnot :
                      t ∉ (H.tails e₀).toFinset.filter fun u ↦ (u, e₀) ∉ acc₁.processed := by
                    rw [hempty]; exact Finset.notMem_empty t
                  simp only [Finset.mem_filter, List.mem_toFinset, not_and, not_not] at hnot
                  exact hacc.sound t (hproc₁ (t, e₀) (hnot ht)).1
                have hzero₂ : ∀ e : E, H.head e ∉ acc₂.reached → H.head e ≠ H.head e₀ →
                    0 < acc₂.rem e := by
                  intro e he hne_head
                  have hne_e : e ≠ e₀ := fun h ↦ hne_head (congrArg H.head h)
                  simp only [acc₂, Function.update_of_ne hne_e]
                  exact hacc_z e he
                have hrec := reachAux_spec H X adj hadj_nodup hadj_mem fuel (insert y active)
                  (H.head e₀) acc₂ hinv₂ hzero₂ hfuel_acc hhead_path
                refine ⟨hrec.1, hrec.2.1, hrec.2.2.1,
                  (Finset.subset_insert _ _).trans hrec.2.2.2.1,
                  hrec.2.2.2.1 (Finset.mem_insert_self _ _), ?_, ?_⟩
                · intro e he
                  rw [hrec.2.2.2.2.2 y (Finset.mem_insert_self y active) e]
                  simp only [acc₂, acc₁, Finset.mem_insert, Prod.mk.injEq, true_and, not_or]
                  exact ⟨fun h ↦ hnd.1 (h ▸ he), hnot_proc e (List.mem_cons_of_mem _ he)⟩
                · intro v hv e
                  rw [hrec.2.2.2.2.2 v (Finset.mem_insert_of_mem hv) e]
                  have hvy : v ≠ y := fun h ↦ hy_not_active (h ▸ hv)
                  simp [acc₂, acc₁, hvy]
              · have hEq : accNext = acc₂ := by simp [accNext, hhead, r', acc₂, hr0]
                rw [hEq]
                refine ⟨hinv₂, ?_, Finset.Subset.refl _, Finset.subset_insert _ _,
                  Finset.mem_insert_self _ _, ?_, ?_⟩
                · intro e he
                  by_cases hee : e = e₀
                  · subst hee
                    simp only [acc₂, Function.update_self]
                    omega
                  · simp only [acc₂, Function.update_of_ne hee]
                    exact hacc_z e he
                · intro e he
                  simp only [acc₂, acc₁, Finset.mem_insert, Prod.mk.injEq, true_and, not_or]
                  exact ⟨fun h ↦ hnd.1 (h ▸ he), hnot_proc e (List.mem_cons_of_mem _ he)⟩
                · intro v hv e
                  have hvy : v ≠ y := fun h ↦ hy_not_active (h ▸ hv)
                  simp [acc₂, acc₁, hvy]
          have hfuel_next : Fintype.card V - accNext.reached.card ≤ fuel := by
            have hle := Finset.card_le_card hstep.2.2.1
            omega
          have hih := ih accNext hnd.2 (fun e he ↦ hmem_es e (List.mem_cons_of_mem _ he))
            hstep.2.2.2.2.2.1 hstep.1 hstep.2.1 hfuel_next
          simp only [List.foldl_cons]
          refine ⟨hih.1, hih.2.1, hstep.2.2.1.trans hih.2.2.1,
            hstep.2.2.2.1.trans hih.2.2.2.1, ?_, ?_⟩
          · intro e he
            rw [List.mem_cons] at he
            rcases he with rfl | he
            · exact hih.2.2.2.1 hstep.2.2.2.2.1
            · exact hih.2.2.2.2.1 e he
          · intro v hv e
            exact (hih.2.2.2.2.2 v hv e).trans (hstep.2.2.2.2.2.2 v hv e)
      have hnot_proc₀ : ∀ e ∈ adj y, (y, e) ∉ st₀.processed := by
        intro e _ hp
        exact hy (hinv.proc_sub (y, e) hp).1
      have hfin := hloop (adj y) st₀ (hadj_nodup y) (fun e he ↦ (hadj_mem y e).mp he)
        hnot_proc₀ hinv₀ hzero₀ hfuel₀
      refine ⟨?_, hfin.2.1, (Finset.subset_insert y st.reached).trans hfin.2.2.1,
        hfin.2.2.2.1, hfin.2.2.1 (Finset.mem_insert_self y st.reached), hfin.2.2.2.2.2⟩
      exact
        { sound := hfin.1.sound
          proc_sub := hfin.1.proc_sub
          rem_eq := hfin.1.rem_eq
          steps_eq := hfin.1.steps_eq
          active_sub := (Finset.subset_insert y active).trans hfin.1.active_sub
          closed_outside := fun v hv hv_not e he ↦ by
            by_cases hvy : v = y
            · subst hvy
              exact hfin.2.2.2.2.1 e he
            · exact hfin.1.closed_outside v hv (by simp [hvy, hv_not]) e he }

/-- **Correctness of Algorithm 1 (`main.tex:469-522`)**: for any finite hypergraph
with nonempty tails (`HasNonemptyTails`), valid duplicate-free incident-edge adjacency lists `adj`,
and source list `sources`, a vertex `y` is marked reachable by `reachFromWithAdj` iff
`Hyperpath H { x | x ∈ sources } y`. -/
theorem reachFromWithAdj_mem_iff_hyperpath [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails) (adj : V → List E)
    (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e) (sources : List V) (y : V) :
    y ∈ (reachFromWithAdj H adj sources).reached ↔ Hyperpath H { x | x ∈ sources } y := by
  let X : Set V := { x | x ∈ sources }
  have hfold : ∀ (l : List V) (st : ReachFromState V E),
      (∀ x ∈ l, x ∈ X) →
      ReachFromBaseInv H X adj ∅ st →
      (∀ e : E, H.head e ∉ st.reached → 0 < st.rem e) →
      let st' := l.foldl (fun s v ↦ reachAux H adj (Fintype.card V) v s) st
      ReachFromBaseInv H X adj ∅ st' ∧
      (∀ e : E, H.head e ∉ st'.reached → 0 < st'.rem e) ∧
      st.reached ⊆ st'.reached ∧
      ∀ x ∈ l, x ∈ st'.reached := by
    intro l
    induction l with
    | nil =>
      intro st _ hinv hz
      exact ⟨hinv, hz, Finset.Subset.refl _, fun _ h ↦ by simp at h⟩
    | cons x xs ih =>
      intro st hx hinv hz
      have hstep := reachAux_spec H X adj hadj_nodup hadj_mem (Fintype.card V) ∅ x st
        hinv (fun e he _ ↦ hz e he) (Nat.sub_le _ _) (.base (hx x (List.mem_cons_self ..)))
      have hih := ih (reachAux H adj (Fintype.card V) x st)
        (fun z hz_mem ↦ hx z (List.mem_cons_of_mem _ hz_mem)) hstep.1 hstep.2.1
      refine ⟨hih.1, hih.2.1, hstep.2.2.1.trans hih.2.2.1, fun z hz_mem ↦ ?_⟩
      rw [List.mem_cons] at hz_mem
      rcases hz_mem with rfl | hz_mem
      · exact hih.2.2.1 hstep.2.2.2.2.1
      · exact hih.2.2.2 z hz_mem
  have hres := hfold sources (reachFromInit H) (fun _ h ↦ h)
    (reachFromInit_baseInv H X adj) (fun e _ ↦ reachFromInit_nonzero H hne e)
  constructor
  · exact hres.1.sound y
  · intro hp
    induction hp with
    | base hv => exact hres.2.2.2 _ hv
    | step e _ ih =>
      by_contra hnot
      have hpos : 0 < (reachFromWithAdj H adj sources).rem e := hres.2.1 e hnot
      have hrem := hres.1.rem_eq e hnot
      change (reachFromWithAdj H adj sources).rem e = _ at hrem
      rw [hrem, Finset.card_pos] at hpos
      rcases hpos with ⟨t, ht⟩
      simp only [Finset.mem_filter, List.mem_toFinset] at ht
      have ht_reached : t ∈ (reachFromWithAdj H adj sources).reached := ih t ht.1
      have ht_proc : (t, e) ∈ (reachFromWithAdj H adj sources).processed :=
        hres.1.closed_outside t ht_reached (Finset.notMem_empty t) e ((hadj_mem t e).mpr ht.1)
      exact ht.2 ht_proc

/-- **Linear Time Bound for Algorithm 1 (`main.tex:487`)**: the total number of inner
edge-inspection steps executed by `reachFromWithAdj` is at most
$\sum_{e \in E} |T_e| \le t$. -/
theorem reachFromWithAdj_steps_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails) (adj : V → List E)
    (hadj_nodup : ∀ v, (adj v).Nodup)
    (hadj_mem : ∀ v e, e ∈ adj v ↔ v ∈ H.tails e) (sources : List V) :
    (reachFromWithAdj H adj sources).steps ≤ ∑ e : E, (H.tails e).toFinset.card := by
  let X : Set V := { x | x ∈ sources }
  have hfold : ∀ (l : List V) (st : ReachFromState V E),
      (∀ x ∈ l, x ∈ X) →
      ReachFromBaseInv H X adj ∅ st →
      (∀ e : E, H.head e ∉ st.reached → 0 < st.rem e) →
      ReachFromBaseInv H X adj ∅
        (l.foldl (fun s v ↦ reachAux H adj (Fintype.card V) v s) st) := by
    intro l
    induction l with
    | nil => intro _ _ h _; exact h
    | cons x xs ih =>
      intro st hx hinv hz
      have hstep := reachAux_spec H X adj hadj_nodup hadj_mem (Fintype.card V) ∅ x st
        hinv (fun e he _ ↦ hz e he) (Nat.sub_le _ _) (.base (hx x (List.mem_cons_self ..)))
      exact ih _ (fun z hz_mem ↦ hx z (List.mem_cons_of_mem _ hz_mem)) hstep.1 hstep.2.1
  have hinv := hfold sources (reachFromInit H) (fun _ h ↦ h)
    (reachFromInit_baseInv H X adj) (fun e _ ↦ reachFromInit_nonzero H hne e)
  rw [reachFromWithAdj, hinv.steps_eq]
  let S : Finset (V × E) :=
    (Finset.univ.sigma fun e : E ↦ (H.tails e).toFinset).image fun p ↦ (p.2, p.1)
  have hsub : (sources.foldl (fun s v ↦ reachAux H adj (Fintype.card V) v s)
      (reachFromInit H)).processed ⊆ S := by
    intro p hp
    simp only [S, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, List.mem_toFinset,
      true_and]
    exact ⟨⟨p.2, p.1⟩, (hinv.proc_sub p hp).2, rfl⟩
  calc
    (sources.foldl (fun s v ↦ reachAux H adj (Fintype.card V) v s)
        (reachFromInit H)).processed.card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.sigma fun e : E ↦ (H.tails e).toFinset).card := Finset.card_image_le
    _ = ∑ e : E, (H.tails e).toFinset.card := Finset.card_sigma _ _

/-- **Canonical Algorithm 1 Correctness (`main.tex:469-522`)**: on any finite
hypergraph with nonempty tails, `reachFrom H X` computes exact hyperpath reachability from `X`. -/
theorem reachFrom_mem_iff_hyperpath [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails) (X : Finset V) (y : V) :
    y ∈ (reachFrom H X).reached ↔ Hyperpath H (X : Set V) y := by
  have h := reachFromWithAdj_mem_iff_hyperpath H hne (defaultOutAdj H)
    (fun v ↦ Finset.nodup_toList _)
    (fun v e ↦ by simp [defaultOutAdj]) X.toList y
  have hX : ({ x : V | x ∈ X.toList } : Set V) = (X : Set V) := by
    ext x; simp
  simpa only [reachFrom, hX] using h

/-- **Canonical Algorithm 1 Step Bound**: `reachFrom H X` inspects at most
$\sum_e |T_e|$ tail-edge incidences. -/
theorem reachFrom_steps_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails) (X : Finset V) :
    (reachFrom H X).steps ≤ ∑ e : E, (H.tails e).toFinset.card :=
  reachFromWithAdj_steps_le H hne (defaultOutAdj H)
    (fun v ↦ Finset.nodup_toList _) (fun v e ↦ by simp [defaultOutAdj]) X.toList

/-- With empty source set `∅`, Algorithm 1 marks no vertices reachable (even if `H` has empty-tail
hyperarcs, illustrating why `HasNonemptyTails` / the sink-$\omega$ encoding is essential). -/
theorem reachFrom_empty_sources [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) :
    (reachFrom H ∅).reached = ∅ := by
  change (reachFromWithAdj H (defaultOutAdj H) (∅ : Finset V).toList).reached = ∅
  simp [reachFromWithAdj, reachFromInit]

end Algorithm1

/-! ### Algorithm 3: Single-Destination Reachability (`main.tex:653-695`, via Cslib DFS) -/

section Algorithm3

variable {V : Type u} {E : Type v}

/-- Algorithm 3 (`main.tex:653-695`): single-destination backward hypergraph
reachability via depth-first search `Cslib.Algorithms.Lean.DFS.dfs` on the reversed projected
graph adjacency list `revAdj`. -/
def reachToWithAdj [Fintype V] [DecidableEq V] (revAdj : V → List V) (y : V) : Finset V :=
  (Cslib.Algorithms.Lean.DFS.dfs revAdj (Fintype.card V) [y]).visited

/-- Canonical reversed projected adjacency list listing all tails of all hyperarcs with head `v`. -/
noncomputable def defaultRevProjAdj [Fintype E] [DecidableEq V]
    (H : OrderedHypergraph V E) (v : V) : List V :=
  (Finset.univ.filter fun e : E ↦ H.head e = v).toList.flatMap H.tails

/-- Canonical Algorithm 3 (`main.tex:653-695`) on a finite hypergraph and destination `y`. -/
noncomputable def reachTo [Fintype V] [Fintype E] [DecidableEq V]
    (H : OrderedHypergraph V E) (y : V) : Finset V :=
  reachToWithAdj (defaultRevProjAdj H) y

/-- Algorithm 3 (`reachToWithAdj`) computes exact reflexive-transitive backward reachability along
`H.revProjectedAdj` (`main.tex:670-693`), directly reusing
`Cslib.Algorithms.Lean.DFS.mem_dfs_visited_iff`. -/
theorem mem_reachToWithAdj_iff [Fintype V] [DecidableEq V] (H : OrderedHypergraph V E)
    (revAdj : V → List V) (hrev : ∀ u v, v ∈ revAdj u ↔ H.revProjectedAdj u v) (y x : V) :
    x ∈ reachToWithAdj revAdj y ↔ Relation.ReflTransGen H.revProjectedAdj y x := by
  rw [reachToWithAdj, Cslib.Algorithms.Lean.DFS.mem_dfs_visited_iff (le_refl _) [y] x]
  have hedge : Cslib.Algorithms.Lean.DFS.Edge revAdj = H.revProjectedAdj := by
    funext u v
    exact propext (hrev u v)
  simp [hedge]

/-- Backward reachability in the reversed projected graph is equivalent to the existence of a
hyperpath-tree to `y` (from some source set `F`) in which `x` actually occurs
(`main.tex:670-671`). -/
theorem revProjectedAdj_iff_exists_tree_using (H : OrderedHypergraph V E) (y x : V) :
    Relation.ReflTransGen H.revProjectedAdj y x ↔
      ∃ (F : Set V) (p : HyperpathTree H F y), p.UsesVertex x := by
  constructor
  · intro hpath
    induction hpath with
    | refl =>
      exact ⟨{y}, .source (Set.mem_singleton y), (HyperpathTree.usesVertex_source_iff _).mpr rfl⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨F, p, hp⟩
      rcases huv with ⟨e, he_head, hv_tail⟩
      -- Replace every occurrence of `u` inside `p` (at leaf or root) by expanding edge `e`
      -- with source leaves `H.tails e`.
      let F' : Set V := F ∪ { t | t ∈ H.tails e }
      have hlift : ∀ {z : V} (q : HyperpathTree H F z),
          HyperpathTree H F' z := by
        intro z q
        induction q with
        | source hmem => exact .source (Or.inl hmem)
        | edge e' _ ihq => exact .edge e' ihq
      have hexpand : ∀ {z : V} (q : HyperpathTree H F z), q.UsesVertex u →
          ∃ q' : HyperpathTree H F' z, q'.UsesVertex v := by
        intro z q hqu
        induction q with
        | @source w hw =>
          rw [HyperpathTree.usesVertex_source_iff] at hqu
          subst hqu
          let he_tree : HyperpathTree H F' (H.head e) :=
            .edge e fun j ↦ .source (Or.inr (List.get_mem _ j))
          refine ⟨he_head ▸ he_tree, ?_⟩
          rw [HyperpathTree.usesVertex_cast_iff, HyperpathTree.usesVertex_edge_iff]
          rcases List.getElem_of_mem hv_tail with ⟨k, hk, rfl⟩
          exact Or.inr ⟨⟨k, hk⟩, (HyperpathTree.usesVertex_source_iff _).mpr rfl⟩
        | edge e' ch ihq =>
          rw [HyperpathTree.usesVertex_edge_iff] at hqu
          rcases hqu with rfl | ⟨j, hj⟩
          · let he_tree : HyperpathTree H F' (H.head e) :=
              .edge e fun j ↦ .source (Or.inr (List.get_mem _ j))
            refine ⟨he_head ▸ he_tree, ?_⟩
            rw [HyperpathTree.usesVertex_cast_iff, HyperpathTree.usesVertex_edge_iff]
            rcases List.getElem_of_mem hv_tail with ⟨k, hk, rfl⟩
            exact Or.inr ⟨⟨k, hk⟩, (HyperpathTree.usesVertex_source_iff _).mpr rfl⟩
          · rcases ihq j hj with ⟨qj', hqj'⟩
            classical
            refine ⟨.edge e' (fun j' ↦ if h : j' = j then h ▸ qj' else hlift (ch j')), ?_⟩
            rw [HyperpathTree.usesVertex_edge_iff]
            refine Or.inr ⟨j, ?_⟩
            simp [hqj']
      rcases hexpand p hp with ⟨p', hp'⟩
      exact ⟨F', p', hp'⟩
  · rintro ⟨F, p, hp⟩
    induction p with
    | source _ =>
      rw [HyperpathTree.usesVertex_source_iff] at hp
      subst hp
      exact Relation.ReflTransGen.refl
    | edge e ch ih =>
      rw [HyperpathTree.usesVertex_edge_iff] at hp
      rcases hp with rfl | ⟨j, hj⟩
      · exact Relation.ReflTransGen.refl
      · have hstep : H.revProjectedAdj (H.head e) ((H.tails e).get j) :=
          ⟨e, rfl, List.get_mem _ j⟩
        exact Relation.ReflTransGen.head hstep (ih j hj)

/-- **Correctness of Algorithm 3 (`main.tex:653-695`)**: `x ∈ reachTo H y` iff
there exists a hyperpath-tree $F \leadsto_G y$ using vertex `x`. -/
theorem mem_reachTo_iff_exists_tree_using [Fintype V] [Fintype E] [DecidableEq V]
    (H : OrderedHypergraph V E) (y x : V) :
    x ∈ reachTo H y ↔ ∃ (F : Set V) (p : HyperpathTree H F y), p.UsesVertex x := by
  have hrev : ∀ u v, v ∈ defaultRevProjAdj H u ↔ H.revProjectedAdj u v := by
    intro u v
    simp only [defaultRevProjAdj, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, OrderedHypergraph.revProjectedAdj_iff]
  rw [reachTo, mem_reachToWithAdj_iff H (defaultRevProjAdj H) hrev y x,
    revProjectedAdj_iff_exists_tree_using]

private theorem list_sum_map_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (f : α → ℕ) {l : List α} (hnd : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simpa using hnd.1
    simp [Finset.sum_insert ha, ih hnd.2]

/-- **Linear Edge-Traversal Bound for Algorithm 3 (`main.tex:671-673`)**: because each vertex
appears at most once in `dfs.finished`, the total number of reversed projected edges scanned
(`outDegreeSum`) is at most $\sum_v |\mathrm{revAdj}[v]|$ (and for `defaultRevProjAdj H`,
at most $\sum_e |T_e|$). -/
theorem reachToWithAdj_outDegreeSum_le [Fintype V] [DecidableEq V] (revAdj : V → List V) (y : V) :
    Cslib.Algorithms.Lean.DFS.outDegreeSum revAdj
      (Cslib.Algorithms.Lean.DFS.dfs revAdj (Fintype.card V) [y]).finished ≤
    ∑ v : V, (revAdj v).length := by
  have hnd := Cslib.Algorithms.Lean.DFS.nodup_dfs_finished (adj := revAdj) (le_refl _) [y]
  rw [Cslib.Algorithms.Lean.DFS.outDegreeSum,
    list_sum_map_eq_toFinset_sum (fun v ↦ (revAdj v).length) hnd]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- For `defaultRevProjAdj H`, the sum of reversed adjacency list lengths equals
$\sum_{e \in E} |T_e|$. -/
theorem sum_length_defaultRevProjAdj [Fintype V] [Fintype E] [DecidableEq V]
    (H : OrderedHypergraph V E) :
    ∑ v : V, (defaultRevProjAdj H v).length = ∑ e : E, (H.tails e).length := by
  classical
  have hlen : ∀ v : V,
      (defaultRevProjAdj H v).length =
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ H.head e = v), (H.tails e).length := by
    intro v
    simp only [defaultRevProjAdj, List.length_flatMap]
    rw [list_sum_map_eq_toFinset_sum (fun e ↦ (H.tails e).length) (Finset.nodup_toList _)]
    congr 1
    ext e
    simp
  simp_rw [hlen]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

end Algorithm3

/-! ### Two-Pass Unweighted Pruning and Minimality Theorem (`main.tex:637-652`) -/

section UnweightedPruning

variable {V : Type u} {E : Type v}

/-- Pass 1 vertex set $V' = \{v \in V \mid X \leadsto_G v\}$ (`main.tex:640`). -/
@[expose]
def forwardReachSet (H : OrderedHypergraph V E) (X : Set V) : Set V :=
  { v | Hyperpath H X v }

/-- Pass 2 vertex set $V'' \subseteq V'$: vertices in $V'$ that are backward-reachable from `y` in
the restricted hypergraph $G' = G\langle V' \rangle$ (`main.tex:641-642`). -/
@[expose]
def unweightedPruneVertices (H : OrderedHypergraph V E) (X : Set V) (y : V) : Set V :=
  { v | ∃ (hv : v ∈ forwardReachSet H X) (hy : y ∈ forwardReachSet H X),
    Relation.ReflTransGen (H.restrict (forwardReachSet H X)).revProjectedAdj ⟨y, hy⟩ ⟨v, hv⟩ }

/-- Edge set of the pruned hypergraph $G'' = G'\langle V'' \rangle$ (`main.tex:643-644`). -/
@[expose]
def unweightedPruneEdges (H : OrderedHypergraph V E) (X : Set V) (y : V) : Set E :=
  { e | H.head e ∈ unweightedPruneVertices H X y ∧
    ∀ t ∈ H.tails e, t ∈ unweightedPruneVertices H X y }

/-- `(V'', E'')` is a closed subhypergraph of `H`. -/
theorem unweightedPrune_isClosedSub (H : OrderedHypergraph V E) (X : Set V) (y : V) :
    H.IsClosedSub (unweightedPruneVertices H X y) (unweightedPruneEdges H X y) :=
  fun _ he ↦ ⟨he.1, he.2⟩

/-- Every vertex appearing in a hyperpath-tree $p : X \leadsto_G y$ belongs to
`forwardReachSet H X`. -/
private theorem forwardReach_of_usesVertex {H : OrderedHypergraph V E} {X : Set V} {y : V}
    (p : HyperpathTree H X y) {v : V} (hv : p.UsesVertex v) : v ∈ forwardReachSet H X := by
  induction p with
  | source hmem =>
    rw [HyperpathTree.usesVertex_source_iff] at hv
    subst hv
    exact .base hmem
  | edge e ch ih =>
    rw [HyperpathTree.usesVertex_edge_iff] at hv
    rcases hv with rfl | ⟨j, hj⟩
    · exact hyperpath_iff_nonempty_tree.mpr ⟨.edge e ch⟩
    · exact ih j hj

/-- **Vertex Characterization of Two-Pass Unweighted Pruning (`main.tex:637-652`)**:
$v \in V''$ iff there exists a hyperpath-tree $p : X \leadsto_G y$ in `H` using vertex `v`. -/
theorem mem_unweightedPruneVertices_iff (H : OrderedHypergraph V E) (X : Set V) (y v : V) :
    v ∈ unweightedPruneVertices H X y ↔ ∃ p : HyperpathTree H X y, p.UsesVertex v := by
  constructor
  · rintro ⟨hv, hy, hpath⟩
    have haux : ∀ (u : { w : V // w ∈ forwardReachSet H X }),
        Relation.ReflTransGen (H.restrict (forwardReachSet H X)).revProjectedAdj ⟨y, hy⟩ u →
        ∃ p : HyperpathTree H X y, p.UsesVertex u.1 := by
      intro u hu
      induction hu with
      | refl =>
        rcases hyperpath_iff_nonempty_tree.mp hy with ⟨p⟩
        exact ⟨p, p.usesVertex_root⟩
      | @tail a b _ hab ih =>
        rcases ih with ⟨p, hpa⟩
        rcases hab with ⟨e, he_head, hb_tail⟩
        have he_head_val : H.head e.1 = a.1 := by
          have h := congrArg Subtype.val he_head
          simpa [OrderedHypergraph.restrict_head] using h
        have hb_tail_val : b.1 ∈ H.tails e.1 :=
          (OrderedHypergraph.mem_restrict_tails_iff H _ e b).mp hb_tail
        have hch_all : ∀ j : Fin (H.tails e.1).length, HyperpathTree H X ((H.tails e.1).get j) :=
          fun j ↦ Classical.choice (hyperpath_iff_nonempty_tree.mp (e.2.2 _ (List.get_mem _ j)))
        let eTree : HyperpathTree H X a.1 := he_head_val ▸ .edge e.1 hch_all
        have heTree_uses : eTree.UsesVertex b.1 := by
          rw [HyperpathTree.usesVertex_cast_iff, HyperpathTree.usesVertex_edge_iff]
          rcases List.getElem_of_mem hb_tail_val with ⟨k, hk, hkb⟩
          refine Or.inr ⟨⟨k, hk⟩, ?_⟩
          have hget : (H.tails e.1).get ⟨k, hk⟩ = b.1 := by simpa [List.get_eq_getElem] using hkb
          exact Eq.mp (congrArg (fun w ↦ (hch_all ⟨k, hk⟩).UsesVertex w) hget)
            (hch_all ⟨k, hk⟩).usesVertex_root
        -- Splice `eTree` into `p` at any occurrence of `a.1`
        have hsplice : ∀ {z : V} (q : HyperpathTree H X z), q.UsesVertex a.1 →
            ∃ q' : HyperpathTree H X z, q'.UsesVertex b.1 := by
          intro z q hqa
          induction q with
          | source _ =>
            rw [HyperpathTree.usesVertex_source_iff] at hqa
            subst hqa
            exact ⟨eTree, heTree_uses⟩
          | edge e' ch' ihq =>
            rw [HyperpathTree.usesVertex_edge_iff] at hqa
            rcases hqa with heq | ⟨j, hj⟩
            · exact ⟨heq ▸ eTree, (HyperpathTree.usesVertex_cast_iff heq eTree).mpr heTree_uses⟩
            · rcases ihq j hj with ⟨qj', hqj'⟩
              classical
              refine ⟨.edge e' fun j' ↦ if h : j' = j then h ▸ qj' else ch' j', ?_⟩
              rw [HyperpathTree.usesVertex_edge_iff]
              refine Or.inr ⟨j, ?_⟩
              simp [hqj']
        exact hsplice p hpa
    exact haux ⟨v, hv⟩ hpath
  · rintro ⟨p, hpv⟩
    have hv : v ∈ forwardReachSet H X := forwardReach_of_usesVertex p hpv
    have hy : y ∈ forwardReachSet H X := hyperpath_iff_nonempty_tree.mpr ⟨p⟩
    refine ⟨hv, hy, ?_⟩
    have haux : ∀ {z : V} (q : HyperpathTree H X z) (hz : z ∈ forwardReachSet H X),
        q.UsesVertex v →
        Relation.ReflTransGen (H.restrict (forwardReachSet H X)).revProjectedAdj
          ⟨z, hz⟩ ⟨v, hv⟩ := by
      intro z q hz hqv
      induction q with
      | source _ =>
        rw [HyperpathTree.usesVertex_source_iff] at hqv
        subst hqv
        exact Relation.ReflTransGen.refl
      | edge e ch ih =>
        rw [HyperpathTree.usesVertex_edge_iff] at hqv
        rcases hqv with rfl | ⟨j, hj⟩
        · exact Relation.ReflTransGen.refl
        · have he_sub : H.head e ∈ forwardReachSet H X ∧
              ∀ t ∈ H.tails e, t ∈ forwardReachSet H X := by
            refine ⟨hz, fun t ht ↦ ?_⟩
            rcases List.getElem_of_mem ht with ⟨k, hk, rfl⟩
            exact hyperpath_iff_nonempty_tree.mpr ⟨ch ⟨k, hk⟩⟩
          let e' : H.RestrictEdge (forwardReachSet H X) := ⟨e, he_sub⟩
          have ht_reach : (H.tails e).get j ∈ forwardReachSet H X :=
            he_sub.2 _ (List.get_mem _ j)
          have hmem_tail : (⟨(H.tails e).get j, ht_reach⟩ : { w // w ∈ forwardReachSet H X }) ∈
              (H.restrict (forwardReachSet H X)).tails e' :=
            (OrderedHypergraph.mem_restrict_tails_iff H _ e' _).mpr (List.get_mem _ j)
          have hstep : (H.restrict (forwardReachSet H X)).revProjectedAdj ⟨H.head e, hz⟩
              ⟨(H.tails e).get j, ht_reach⟩ :=
            ⟨e', OrderedHypergraph.restrict_head H _ e', hmem_tail⟩
          exact Relation.ReflTransGen.head hstep (ih j ht_reach hj)
    exact haux p hy hpv

/-- **Edge Characterization of Two-Pass Unweighted Pruning (`main.tex:643-644`)**:
$e \in E(G'')$ iff there exists a hyperpath-tree $p : X \leadsto_G y$ in `H` using hyperarc `e`. -/
theorem mem_unweightedPruneEdges_iff (H : OrderedHypergraph V E) (X : Set V) (y : V) (e : E) :
    e ∈ unweightedPruneEdges H X y ↔ ∃ p : HyperpathTree H X y, p.UsesEdge e := by
  constructor
  · rintro ⟨hhead, htails⟩
    rw [mem_unweightedPruneVertices_iff] at hhead
    rcases hhead with ⟨p, hph⟩
    have hch_all : ∀ j : Fin (H.tails e).length, HyperpathTree H X ((H.tails e).get j) := fun j ↦ by
      have ht := htails ((H.tails e).get j) (List.get_mem _ j)
      exact Classical.choice (hyperpath_iff_nonempty_tree.mp ht.1)
    let eTree : HyperpathTree H X (H.head e) := .edge e hch_all
    have hsplice : ∀ {z : V} (q : HyperpathTree H X z), q.UsesVertex (H.head e) →
        ∃ q' : HyperpathTree H X z, q'.UsesEdge e := by
      intro z q hq
      induction q with
      | source _ =>
        rw [HyperpathTree.usesVertex_source_iff] at hq
        subst hq
        exact ⟨eTree, (HyperpathTree.usesEdge_edge_iff e e hch_all).mpr (Or.inl rfl)⟩
      | edge e' ch' ihq =>
        rw [HyperpathTree.usesVertex_edge_iff] at hq
        rcases hq with heq | ⟨j, hj⟩
        · exact ⟨heq ▸ eTree, (HyperpathTree.usesEdge_cast_iff heq eTree).mpr
            ((HyperpathTree.usesEdge_edge_iff e e hch_all).mpr (Or.inl rfl))⟩
        · rcases ihq j hj with ⟨qj', hqj'⟩
          classical
          refine ⟨.edge e' fun j' ↦ if h : j' = j then h ▸ qj' else ch' j', ?_⟩
          rw [HyperpathTree.usesEdge_edge_iff]
          refine Or.inr ⟨j, ?_⟩
          simp [hqj']
    exact hsplice p hph
  · rintro ⟨p, hpe⟩
    have hv := p.usesVertex_of_usesEdge hpe
    exact ⟨(mem_unweightedPruneVertices_iff H X y _).mpr ⟨p, hv.1⟩,
      fun t ht ↦ (mem_unweightedPruneVertices_iff H X y t).mpr ⟨p, hv.2 t ht⟩⟩

/-- **Hyperpath-Tree Preservation (`main.tex:643-644`)**: when $X \leadsto_G y$, the pruned
hypergraph $G'' = G'\langle V'' \rangle$ has the exact same hyperpath-trees $X \leadsto y$ as $G$
(with identical costs). -/
def unweightedPruneEquivTrees (H : OrderedHypergraph V E) (X : Set V) (y : V)
    (hy : y ∈ unweightedPruneVertices H X y) :
    HyperpathTree (H.subhypergraph (unweightedPrune_isClosedSub H X y))
      { u | u.1 ∈ X } ⟨y, hy⟩ ≃ HyperpathTree H X y where
  toFun p := p.liftSub (unweightedPrune_isClosedSub H X y)
  invFun p := p.toSub (unweightedPrune_isClosedSub H X y)
    (fun v hv ↦ (mem_unweightedPruneVertices_iff H X y v).mpr ⟨p, hv⟩)
    (fun e he ↦ (mem_unweightedPruneEdges_iff H X y e).mpr ⟨p, he⟩)
  left_inv p := p.toSub_liftSub (unweightedPrune_isClosedSub H X y)
  right_inv p := p.liftSub_toSub (unweightedPrune_isClosedSub H X y) _ _

/-- **Minimality of Two-Pass Unweighted Pruning (`main.tex:643-644`)**: any vertex subset `U ⊆ V`
whose restriction $G\langle U \rangle$ preserves all hyperpath-trees $X \leadsto_G y$ must satisfy
$V'' \subseteq U$ and $E'' \subseteq E(G\langle U \rangle)$. -/
theorem unweightedPrune_minimal (H : OrderedHypergraph V E) (X : Set V) (y : V) (U : Set V)
    (hpres : ∀ p : HyperpathTree H X y, ∀ v, p.UsesVertex v → v ∈ U) :
    unweightedPruneVertices H X y ⊆ U ∧
    unweightedPruneEdges H X y ⊆ { e | H.head e ∈ U ∧ ∀ t ∈ H.tails e, t ∈ U } := by
  have hV : unweightedPruneVertices H X y ⊆ U := by
    intro v hv
    rcases (mem_unweightedPruneVertices_iff H X y v).mp hv with ⟨p, hp⟩
    exact hpres p v hp
  exact ⟨hV, fun e he ↦ ⟨hV he.1, fun t ht ↦ hV (he.2 t ht)⟩⟩

/-- **Algorithmic Two-Pass Unweighted Pruning (`main.tex:639-644`)**: on a finite hypergraph with
nonempty tails, running Algorithm 1 (`reachFrom`) to obtain $V'$ and then Algorithm 3 (`reachTo`)
on the restriction $G\langle V' \rangle$ computes the exact minimal pruned vertex set $V''$. -/
theorem twoPassUnweightedPrune_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : OrderedHypergraph V E) (hne : H.HasNonemptyTails) (X : Finset V) (y : V)
    (hy : y ∈ (reachFrom H X).reached) (v : V) :
    (∃ hv : v ∈ (reachFrom H X).reached,
      (⟨v, hv⟩ : { w // w ∈ ((reachFrom H X).reached : Set V) }) ∈
        reachTo (H.restrict ((reachFrom H X).reached : Set V)) ⟨y, hy⟩) ↔
    v ∈ unweightedPruneVertices H (X : Set V) y := by
  have hV' : ((reachFrom H X).reached : Set V) = forwardReachSet H (X : Set V) := by
    ext w
    exact reachFrom_mem_iff_hyperpath H hne X w
  constructor
  · rintro ⟨hv, hmem⟩
    have hrev : ∀ a b, b ∈ defaultRevProjAdj (H.restrict ((reachFrom H X).reached : Set V)) a ↔
        (H.restrict ((reachFrom H X).reached : Set V)).revProjectedAdj a b := by
      intro a b
      simp only [defaultRevProjAdj, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, OrderedHypergraph.revProjectedAdj_iff]
    rw [reachTo, mem_reachToWithAdj_iff _ _ hrev] at hmem
    have hcast : ∀ (U₁ U₂ : Set V) (hU : U₁ = U₂) (a : { w // w ∈ U₁ }) (b : { w // w ∈ U₁ }),
        Relation.ReflTransGen (H.restrict U₁).revProjectedAdj a b →
        Relation.ReflTransGen (H.restrict U₂).revProjectedAdj ⟨a.1, hU ▸ a.2⟩ ⟨b.1, hU ▸ b.2⟩ := by
      intro U₁ U₂ hU a b h; subst hU; exact h
    exact ⟨hV' ▸ hv, hV' ▸ hy, hcast _ _ hV' ⟨y, hy⟩ ⟨v, hv⟩ hmem⟩
  · rintro ⟨hv, hy', hpath⟩
    have hv' : v ∈ (reachFrom H X).reached := by rwa [← hV'] at hv
    refine ⟨hv', ?_⟩
    have hrev : ∀ a b, b ∈ defaultRevProjAdj (H.restrict ((reachFrom H X).reached : Set V)) a ↔
        (H.restrict ((reachFrom H X).reached : Set V)).revProjectedAdj a b := by
      intro a b
      simp only [defaultRevProjAdj, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, OrderedHypergraph.revProjectedAdj_iff]
    rw [reachTo, mem_reachToWithAdj_iff _ _ hrev]
    have hcast : ∀ (U₁ U₂ : Set V) (hU : U₁ = U₂) (a : { w // w ∈ U₁ }) (b : { w // w ∈ U₁ }),
        Relation.ReflTransGen (H.restrict U₁).revProjectedAdj a b →
        Relation.ReflTransGen (H.restrict U₂).revProjectedAdj ⟨a.1, hU ▸ a.2⟩ ⟨b.1, hU ▸ b.2⟩ := by
      intro U₁ U₂ hU a b h; subst hU; exact h
    exact hcast _ _ hV'.symm ⟨y, hy'⟩ ⟨v, hv⟩ hpath

end UnweightedPruning

end Papers.arxiv_1502_02328
