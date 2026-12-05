module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Graehl, "Context-free Algorithms",
   arXiv:1502.02328, https://arxiv.org/abs/1502.02328. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1502_02328.BeamPruning

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End Intended-Domain Witnesses and Formalization-Note Counterexamples

This module provides unconditional, non-degenerate, `sorry`-free witnesses on standard Lean axioms:

1. **End-to-end intended-domain witness (`endToEnd_pipeline_witness`)**: a concrete 5-vertex,
   5-hyperarc weighted hypergraph (`demoHypergraph`, `demoLengths`) with competing derivations
   (optimal cost `2`, suboptimal cost `5`) and a dead-end vertex, wired unconditionally through
   Algorithms 1, 2, 3, 4, and 5 (`reachFrom`, `reachTo`, `unweightedPruneVertices`,
   `viterbiInside`, `viterbiOutside`, `pruneRelativelyUseless`).
2. **Frontier mass-substitution and Mathlib CFG bridge witnesses**:
   `massSubst_witness`, `cfgHypergraph_witness`.
3. **Compiling witnesses for `README.md` `## Formalization Notes`**:
   - `neg_log_sign_counterexample` (`main.tex:436-437`: $-\ln w \ne \ln w$ for $w = 1/2$).
   - `reachFrom_emptyTail_counterexample` (`main.tex:498-505, 599-604`: empty-tail hyperarcs
     require the sink-$\omega$ encoding).
   - `inflationary_without_monotone_counterexample` (`main.tex:553-555`: inflationary without
     monotonicity breaks Knuth's optimal substructure).
   - `literal_reachTo_formula_counterexample` (`main.tex:642`: literal
     $\exists F \supseteq \{v\}, F \leadsto_{G'} y$ holds trivially via $F = \{v, y\}$).
   - `unweightedPrune_order_essential` (`main.tex:646-651`: backward-then-forward fails to prune
     a useless vertex that forward-then-backward eliminates).
   - `outsideCost_ne_inside_sub_counterexample` (`main.tex:778`: $\alpha[v] + \beta[v] > \beta[y]$
     off shortest trees; see also `viterbiOutside_decreaseKey_unbounded_over_m` in
     `ViterbiOutside.lean` for `main.tex:781`).
   - `beamPrune_unreachable_target_counterexample` (`main.tex:861, 869`: unguarded
     $\gamma[v] \le \beta[y] + \delta$ retains all vertices when $\beta[y] = \infty$).
-/

public section

namespace Papers.arxiv_1502_02328

open scoped ENNReal NNReal

/-! ### 1. End-to-End Intended-Domain Pipeline Witness -/

section EndToEndWitness

/-- Concrete 5-vertex (`0 = ω` sink, `1 = A` fast branch, `2 = B` slow branch, `3 = S` target,
`4 = U` dead-end), 5-hyperarc hypergraph used for the end-to-end pipeline witness:
- `0`: `[0] → 1` (length `1`)
- `1`: `[0] → 2` (length `3`)
- `2`: `[1, 1] → 3` (length `0`, optimal total cost `2`)
- `3`: `[2] → 3` (length `2`, suboptimal total cost `5`)
- `4`: `[0] → 4` (length `1`, forward-reachable dead-end). -/
@[expose]
def demoHypergraph : OrderedHypergraph (Fin 5) (Fin 5) where
  head
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 3
    | 4 => 4
  tails
    | 0 => [0]
    | 1 => [0]
    | 2 => [1, 1]
    | 3 => [2]
    | 4 => [0]

/-- Nonnegative edge lengths for `demoHypergraph`. -/
@[expose]
def demoLengths : Fin 5 → ℝ≥0
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 2
  | 4 => 1

private theorem demoHypergraph_nonempty : demoHypergraph.HasNonemptyTails := by
  intro e
  fin_cases e <;> simp [demoHypergraph]

private def demoTreeA : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) 1 :=
  .edge (0 : Fin 5) fun j ↦
    .source (show (demoHypergraph.tails 0).get j ∈ ({(0 : Fin 5)} : Set (Fin 5)) by
      fin_cases j; simp [demoHypergraph])

private def demoTreeB : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) 2 :=
  .edge (1 : Fin 5) fun j ↦
    .source (show (demoHypergraph.tails 1).get j ∈ ({(0 : Fin 5)} : Set (Fin 5)) by
      fin_cases j; simp [demoHypergraph])

private def demoTreeOpt : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) 3 :=
  .edge (2 : Fin 5) fun j ↦
    (show (1 : Fin 5) = (demoHypergraph.tails 2).get j by fin_cases j <;> rfl) ▸ demoTreeA

private def demoTreeSub : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) 3 :=
  .edge (3 : Fin 5) fun j ↦
    (show (2 : Fin 5) = (demoHypergraph.tails 3).get j by fin_cases j; rfl) ▸ demoTreeB

private theorem demoTreeA_cost : demoTreeA.additiveCost demoLengths (fun _ ↦ 0) = 1 := by
  refine (HyperpathTree.additiveCost_edge (H := demoHypergraph) (X := {(0 : Fin 5)})
    demoLengths (fun _ ↦ 0) (0 : Fin 5) _).trans ?_
  change demoLengths 0 + ∑ j : Fin 1, _ = 1
  rw [Fin.sum_univ_one]
  simp [demoLengths]

private theorem demoTreeB_cost : demoTreeB.additiveCost demoLengths (fun _ ↦ 0) = 3 := by
  refine (HyperpathTree.additiveCost_edge (H := demoHypergraph) (X := {(0 : Fin 5)})
    demoLengths (fun _ ↦ 0) (1 : Fin 5) _).trans ?_
  change demoLengths 1 + ∑ j : Fin 1, _ = 3
  rw [Fin.sum_univ_one]
  simp [demoLengths]

private theorem demoTreeOpt_cost : demoTreeOpt.additiveCost demoLengths (fun _ ↦ 0) = 2 := by
  refine (HyperpathTree.additiveCost_edge (H := demoHypergraph) (X := {(0 : Fin 5)})
    demoLengths (fun _ ↦ 0) (2 : Fin 5) _).trans ?_
  change demoLengths 2 + ∑ j : Fin 2, _ = 2
  rw [Fin.sum_univ_two]
  change demoLengths 2 +
    (demoTreeA.additiveCost demoLengths (fun _ ↦ 0) +
      demoTreeA.additiveCost demoLengths (fun _ ↦ 0)) = 2
  rw [demoTreeA_cost]
  simp only [demoLengths]
  norm_num

private theorem demoTreeSub_cost : demoTreeSub.additiveCost demoLengths (fun _ ↦ 0) = 5 := by
  refine (HyperpathTree.additiveCost_edge (H := demoHypergraph) (X := {(0 : Fin 5)})
    demoLengths (fun _ ↦ 0) (3 : Fin 5) _).trans ?_
  change demoLengths 3 + ∑ j : Fin 1, _ = 5
  rw [Fin.sum_univ_one]
  change demoLengths 3 + demoTreeB.additiveCost demoLengths (fun _ ↦ 0) = 5
  rw [demoTreeB_cost]
  simp only [demoLengths]
  norm_num

private def demoMinCost : Fin 5 → ℝ≥0
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 1

private theorem demo_cost_lower :
    ∀ {v : Fin 5} (p : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) v),
      demoMinCost v ≤ p.additiveCost demoLengths (fun _ ↦ 0) := by
  intro v p
  induction p with
  | @source u hu =>
    rcases Set.mem_singleton_iff.mp hu with rfl
    simp [demoMinCost]
  | edge e ch ih =>
    fin_cases e
    · rw [HyperpathTree.additiveCost_edge]
      change demoMinCost 1 ≤ demoLengths 0 + _
      exact le_self_add
    · rw [HyperpathTree.additiveCost_edge]
      change demoMinCost 2 ≤ demoLengths 1 + _
      exact le_self_add
    · rw [HyperpathTree.additiveCost_edge]
      change demoMinCost 3 ≤ demoLengths 2 + ∑ j : Fin 2, _
      rw [Fin.sum_univ_two]
      have h0 : (1 : ℝ≥0) ≤ (ch ⟨0, by decide⟩).additiveCost demoLengths (fun _ ↦ 0) :=
        ih ⟨0, by decide⟩
      have h1 : (1 : ℝ≥0) ≤ (ch ⟨1, by decide⟩).additiveCost demoLengths (fun _ ↦ 0) :=
        ih ⟨1, by decide⟩
      simp only [demoMinCost, demoLengths, zero_add]
      calc (2 : ℝ≥0) = 1 + 1 := by norm_num
        _ ≤ _ := add_le_add h0 h1
    · rw [HyperpathTree.additiveCost_edge]
      change demoMinCost 3 ≤ demoLengths 3 + ∑ j : Fin 1, _
      rw [Fin.sum_univ_one]
      have h0 : (3 : ℝ≥0) ≤ (ch ⟨0, by decide⟩).additiveCost demoLengths (fun _ ↦ 0) :=
        ih ⟨0, by decide⟩
      simp only [demoMinCost, demoLengths]
      calc (2 : ℝ≥0) ≤ 2 + 3 := by norm_num
        _ ≤ _ := add_le_add le_rfl h0
    · rw [HyperpathTree.additiveCost_edge]
      change demoMinCost 4 ≤ demoLengths 4 + _
      exact le_self_add

private theorem demo_inside_values :
    let beta := insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
      {(0 : Fin 5)} (fun _ ↦ 0)
    beta 0 = 0 ∧ beta 1 = 1 ∧ beta 2 = 3 ∧ beta 3 = 2 ∧ beta 4 = 1 := by
  set beta := insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
    {(0 : Fin 5)} (fun _ ↦ 0)
  have h0 : beta 0 = 0 := by
    apply le_antisymm _ zero_le
    have hle := insideCost_le_init demoHypergraph (additiveCostFn demoHypergraph demoLengths)
      {(0 : Fin 5)} (fun _ ↦ 0) (Set.mem_singleton (0 : Fin 5))
    simpa using hle
  have h1 : beta 1 = 1 := by
    apply le_antisymm
    · have hle := insideCost_le_costGen demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        {(0 : Fin 5)} (fun _ ↦ 0) demoTreeA
      rw [← additiveCost_eq_costGen_additiveCostFn, demoTreeA_cost] at hle
      simpa using hle
    · refine le_insideCost _ _ _ _ fun p ↦ ?_
      rw [← additiveCost_eq_costGen_additiveCostFn]
      exact ENNReal.coe_le_coe.mpr (demo_cost_lower p)
  have h2 : beta 2 = 3 := by
    apply le_antisymm
    · have hle := insideCost_le_costGen demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        {(0 : Fin 5)} (fun _ ↦ 0) demoTreeB
      rw [← additiveCost_eq_costGen_additiveCostFn, demoTreeB_cost] at hle
      simpa using hle
    · refine le_insideCost _ _ _ _ fun p ↦ ?_
      rw [← additiveCost_eq_costGen_additiveCostFn]
      exact ENNReal.coe_le_coe.mpr (demo_cost_lower p)
  have h3 : beta 3 = 2 := by
    apply le_antisymm
    · have hle := insideCost_le_costGen demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        {(0 : Fin 5)} (fun _ ↦ 0) demoTreeOpt
      rw [← additiveCost_eq_costGen_additiveCostFn, demoTreeOpt_cost] at hle
      simpa using hle
    · refine le_insideCost _ _ _ _ fun p ↦ ?_
      rw [← additiveCost_eq_costGen_additiveCostFn]
      exact ENNReal.coe_le_coe.mpr (demo_cost_lower p)
  have h4 : beta 4 = 1 := by
    apply le_antisymm
    · let t4 : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) 4 :=
        .edge (4 : Fin 5) fun j ↦
          .source (show (demoHypergraph.tails 4).get j ∈ ({(0 : Fin 5)} : Set (Fin 5)) by
            fin_cases j; simp [demoHypergraph])
      have ht4 : t4.additiveCost demoLengths (fun _ ↦ 0) = 1 := by
        refine (HyperpathTree.additiveCost_edge (H := demoHypergraph) (X := {(0 : Fin 5)})
          demoLengths (fun _ ↦ 0) (4 : Fin 5) _).trans ?_
        change demoLengths 4 + ∑ j : Fin 1, _ = 1
        rw [Fin.sum_univ_one]
        simp [demoLengths]
      have hle := insideCost_le_costGen demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        {(0 : Fin 5)} (fun _ ↦ 0) t4
      rw [← additiveCost_eq_costGen_additiveCostFn, ht4] at hle
      simpa using hle
    · refine le_insideCost _ _ _ _ fun p ↦ ?_
      rw [← additiveCost_eq_costGen_additiveCostFn]
      exact ENNReal.coe_le_coe.mpr (demo_cost_lower p)
  exact ⟨h0, h1, h2, h3, h4⟩

private theorem demo_not_uses_4 :
    ∀ {v : Fin 5} (p : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) v),
      v ≠ 4 → ¬ p.UsesVertex 4 := by
  intro v p
  induction p with
  | @source u hu =>
    intro _ huse
    rw [HyperpathTree.usesVertex_source_iff] at huse
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact absurd huse (by decide)
  | edge e ch ih =>
    intro hne huse
    rw [HyperpathTree.usesVertex_edge_iff] at huse
    rcases huse with heq | ⟨j, hj⟩
    · exact hne heq.symm
    · fin_cases e
      · fin_cases j; exact ih ⟨0, by decide⟩ (by decide) hj
      · fin_cases j; exact ih ⟨0, by decide⟩ (by decide) hj
      · fin_cases j
        · exact ih ⟨0, by decide⟩ (by decide) hj
        · exact ih ⟨1, by decide⟩ (by decide) hj
      · fin_cases j; exact ih ⟨0, by decide⟩ (by decide) hj
      · exact hne rfl

private theorem demo_cost_using_2 :
    ∀ {v : Fin 5} (p : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) v),
      v = 3 → p.UsesVertex 2 → (5 : ℝ≥0) ≤ p.additiveCost demoLengths (fun _ ↦ 0) := by
  intro v p hv huse
  cases p with
  | @source u hu =>
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact absurd hv (by decide)
  | edge e ch =>
    fin_cases e
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · rw [HyperpathTree.usesVertex_edge_iff] at huse
      rcases huse with heq | ⟨j, hj⟩
      · exact absurd heq (by decide)
      · have hno2 : ∀ {w : Fin 5}
            (q : HyperpathTree demoHypergraph ({(0 : Fin 5)} : Set (Fin 5)) w),
            (w = 0 ∨ w = 1) → ¬ q.UsesVertex 2 := by
          intro w q hw hq
          induction q with
          | @source u hu =>
            rw [HyperpathTree.usesVertex_source_iff] at hq
            rcases Set.mem_singleton_iff.mp hu with rfl
            exact absurd hq (by decide)
          | edge e' ch' ih' =>
            rw [HyperpathTree.usesVertex_edge_iff] at hq
            rcases hq with heq' | ⟨j', hj'⟩
            · rcases hw with hw | hw <;> rw [hw] at heq' <;> exact absurd heq' (by decide)
            · fin_cases e'
              · fin_cases j'; exact ih' ⟨0, by decide⟩ (Or.inl rfl) hj'
              · rcases hw with hw | hw <;> exact absurd hw (by decide)
              · rcases hw with hw | hw <;> exact absurd hw (by decide)
              · rcases hw with hw | hw <;> exact absurd hw (by decide)
              · rcases hw with hw | hw <;> exact absurd hw (by decide)
        fin_cases j
        · exact absurd hj (hno2 (ch ⟨0, by decide⟩) (Or.inr rfl))
        · exact absurd hj (hno2 (ch ⟨1, by decide⟩) (Or.inr rfl))
    · rw [HyperpathTree.additiveCost_edge]
      change (5 : ℝ≥0) ≤ demoLengths 3 + ∑ j : Fin 1, _
      rw [Fin.sum_univ_one]
      have h0 : (3 : ℝ≥0) ≤ (ch ⟨0, by decide⟩).additiveCost demoLengths (fun _ ↦ 0) :=
        demo_cost_lower (ch ⟨0, by decide⟩)
      simp only [demoLengths]
      calc (5 : ℝ≥0) = 2 + 3 := by norm_num
        _ ≤ _ := add_le_add le_rfl h0
    · exact absurd hv (by decide)

/-- **End-to-End Intended-Domain Witness**: runs Algorithms 1, 2, 3, 4, and 5 unconditionally on
`demoHypergraph` with competing derivations (optimal cost `2` through vertex `1`, suboptimal cost
`5` through vertex `2`) and dead-end vertex `4`:
1. Two-pass unweighted pruning (`reachFrom` + `reachTo`) retains `{0, 1, 2, 3}` and drops `4`.
2. `viterbiInside` computes exact inside costs `β = (0, 1, 3, 2, 1)`.
3. `viterbiOutside` + `pruneRelativelyUseless` with beam `δ = 1` (threshold `β[3] + 1 = 3`)
   computes `γ[1] = 2`, `γ[2] = 5`, `γ[4] = ⊤`, keeping the optimal branch (`keepV 1 = true`)
   and pruning both the suboptimal branch (`keepV 2 = false`) and the dead-end (`keepV 4 = false`).
-/
theorem endToEnd_pipeline_witness :
    let X : Finset (Fin 5) := {0}
    let stIn := viterbiInside demoHypergraph (additiveCostFn demoHypergraph demoLengths)
      (additiveLowerBound demoHypergraph demoLengths) X (fun _ ↦ 0)
    let stOut := viterbiOutside demoHypergraph demoLengths stIn.beta 3
    let res := pruneRelativelyUseless demoHypergraph demoLengths stIn.beta stOut.alpha 3 1
    (1 : Fin 5) ∈ unweightedPruneVertices demoHypergraph (X : Set (Fin 5)) 3 ∧
    (2 : Fin 5) ∈ unweightedPruneVertices demoHypergraph (X : Set (Fin 5)) 3 ∧
    (4 : Fin 5) ∉ unweightedPruneVertices demoHypergraph (X : Set (Fin 5)) 3 ∧
    stIn.beta 0 = 0 ∧ stIn.beta 1 = 1 ∧ stIn.beta 2 = 3 ∧ stIn.beta 3 = 2 ∧
    res.gammaV 1 = 2 ∧ res.gammaV 2 = 5 ∧ res.gammaV 4 = ⊤ ∧
    res.keepV 0 = true ∧ res.keepV 1 = true ∧ res.keepV 3 = true ∧
    res.keepV 2 = false ∧ res.keepV 4 = false := by
  have hX : (({0} : Finset (Fin 5)) : Set (Fin 5)) = {(0 : Fin 5)} := by simp
  have hbeta_eq : ∀ v : Fin 5,
      (viterbiInside demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        (additiveLowerBound demoHypergraph demoLengths) {0} (fun _ ↦ 0)).beta v =
      insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        {(0 : Fin 5)} (fun _ ↦ 0) v := by
    intro v
    rw [viterbiInside_beta_eq_insideCost demoHypergraph demoHypergraph_nonempty
      (additiveCostFn demoHypergraph demoLengths)
      (isSuperior_additiveCostFn demoHypergraph demoLengths)
      (additiveLowerBound demoHypergraph demoLengths) {0} (fun _ ↦ 0) v, hX]
  have hvals := demo_inside_values
  have hend := pruneRelativelyUseless_endToEnd demoHypergraph demoHypergraph_nonempty
    demoLengths {0} (fun _ ↦ 0) 3 1
  dsimp only at hend
  rw [hX] at hend
  set beta := insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
    {(0 : Fin 5)} (fun _ ↦ 0)
  set alpha := outsideCost demoHypergraph demoLengths beta 3
  have huse1 : demoTreeOpt.UsesVertex 1 :=
    (HyperpathTree.usesVertex_edge_iff _ _).mpr
      (Or.inr ⟨⟨0, by decide⟩,
        (HyperpathTree.usesVertex_cast_iff _ _).mpr demoTreeA.usesVertex_root⟩)
  have huse2 : demoTreeSub.UsesVertex 2 :=
    (HyperpathTree.usesVertex_edge_iff _ _).mpr
      (Or.inr ⟨⟨0, by decide⟩,
        (HyperpathTree.usesVertex_cast_iff _ _).mpr demoTreeB.usesVertex_root⟩)
  have huse0 : demoTreeOpt.UsesVertex 0 :=
    (HyperpathTree.usesVertex_edge_iff _ _).mpr
      (Or.inr ⟨⟨0, by decide⟩, (HyperpathTree.usesVertex_cast_iff _ _).mpr
        ((HyperpathTree.usesVertex_edge_iff _ _).mpr
          (Or.inr ⟨⟨0, by decide⟩, (HyperpathTree.usesVertex_source_iff _).mpr rfl⟩))⟩)
  have hg1 : vertexUtility beta alpha 1 = 2 := by
    apply le_antisymm
    · rw [vertexUtility_eq_iInf_cost demoHypergraph demoHypergraph_nonempty demoLengths
        {(0 : Fin 5)} (fun _ ↦ 0) 3 1]
      calc _ ≤ ((demoTreeOpt.additiveCost demoLengths (fun _ ↦ 0) : ℝ≥0) : ℝ≥0∞) :=
            iInf₂_le demoTreeOpt huse1
        _ = 2 := by rw [demoTreeOpt_cost]; rfl
    · rw [← hvals.2.2.2.1]
      exact insideCost_le_vertexUtility demoHypergraph demoHypergraph_nonempty demoLengths
        {(0 : Fin 5)} (fun _ ↦ 0) 3 1
  have hg2 : vertexUtility beta alpha 2 = 5 := by
    rw [vertexUtility_eq_iInf_cost demoHypergraph demoHypergraph_nonempty demoLengths
      {(0 : Fin 5)} (fun _ ↦ 0) 3 2]
    apply le_antisymm
    · calc _ ≤ ((demoTreeSub.additiveCost demoLengths (fun _ ↦ 0) : ℝ≥0) : ℝ≥0∞) :=
            iInf₂_le demoTreeSub huse2
        _ = 5 := by rw [demoTreeSub_cost]; rfl
    · refine le_iInf fun p ↦ le_iInf fun hp2 ↦ ?_
      exact ENNReal.coe_le_coe.mpr (demo_cost_using_2 p rfl hp2)
  have hg4 : vertexUtility beta alpha 4 = ⊤ := by
    rw [vertexUtility_eq_iInf_cost demoHypergraph demoHypergraph_nonempty demoLengths
      {(0 : Fin 5)} (fun _ ↦ 0) 3 4]
    refine eq_top_iff.mpr (le_iInf fun p ↦ le_iInf fun hp4 ↦ ?_)
    exact (demo_not_uses_4 p (by decide) hp4).elim
  have hg0 : vertexUtility beta alpha 0 = 2 := by
    apply le_antisymm
    · rw [vertexUtility_eq_iInf_cost demoHypergraph demoHypergraph_nonempty demoLengths
        {(0 : Fin 5)} (fun _ ↦ 0) 3 0]
      calc _ ≤ ((demoTreeOpt.additiveCost demoLengths (fun _ ↦ 0) : ℝ≥0) : ℝ≥0∞) :=
            iInf₂_le demoTreeOpt huse0
        _ = 2 := by rw [demoTreeOpt_cost]; rfl
    · rw [← hvals.2.2.2.1]
      exact insideCost_le_vertexUtility demoHypergraph demoHypergraph_nonempty demoLengths
        {(0 : Fin 5)} (fun _ ↦ 0) 3 0
  have hg3 : vertexUtility beta alpha 3 = 2 := by
    rw [vertexUtility_eq_add, hvals.2.2.2.1]
    simp [alpha]
  have h1_prune : (1 : Fin 5) ∈ unweightedPruneVertices demoHypergraph {(0 : Fin 5)} 3 :=
    (mem_unweightedPruneVertices_iff demoHypergraph _ 3 1).mpr ⟨demoTreeOpt, huse1⟩
  have h2_prune : (2 : Fin 5) ∈ unweightedPruneVertices demoHypergraph {(0 : Fin 5)} 3 :=
    (mem_unweightedPruneVertices_iff demoHypergraph _ 3 2).mpr ⟨demoTreeSub, huse2⟩
  have h4_prune : (4 : Fin 5) ∉ unweightedPruneVertices demoHypergraph {(0 : Fin 5)} 3 := by
    rw [mem_unweightedPruneVertices_iff]
    rintro ⟨p, hp4⟩
    exact demo_not_uses_4 p (by decide) hp4
  have hlt3 : (2 : ℝ≥0∞) + (1 : ℝ≥0) = 3 := by norm_cast
  refine ⟨by rwa [hX], by rwa [hX], by rwa [hX],
    (hbeta_eq 0).trans hvals.1, (hbeta_eq 1).trans hvals.2.1,
    (hbeta_eq 2).trans hvals.2.2.1, (hbeta_eq 3).trans hvals.2.2.2.1,
    (hend.1 1).trans hg1, (hend.1 2).trans hg2, (hend.1 4).trans hg4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hend.2.2.1 0, mem_beamPruneVertices_iff, hg0, hvals.2.2.2.1, hlt3]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hend.2.2.1 1, mem_beamPruneVertices_iff, hg1, hvals.2.2.2.1, hlt3]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hend.2.2.1 3, mem_beamPruneVertices_iff, hg3, hvals.2.2.2.1, hlt3]
    exact ⟨by norm_num, by norm_num⟩
  · rw [Bool.eq_false_iff, ne_eq, hend.2.2.1 2, mem_beamPruneVertices_iff, hg2,
      hvals.2.2.2.1, hlt3]
    rintro ⟨_, hle⟩
    norm_num at hle
  · rw [Bool.eq_false_iff, ne_eq, hend.2.2.1 4, mem_beamPruneVertices_iff, hg4]
    rintro ⟨hlt, _⟩
    exact lt_irrefl ⊤ hlt

/-- Non-degenerate ground witness for frontier mass substitution (`massSubst_eq_foldl_subst`,
Section 2.2) on a binary tree with two frontier positions. -/
theorem massSubst_witness :
    let t : LabeledTree ℕ := .node 0 [.node 1 [], .node 2 []]
    let f : Finset TreePath := {[1], [2]}
    let σ : TreePath → LabeledTree ℕ := fun p ↦ if p = [1] then .node 10 [] else .node 20 []
    t.massSubst f σ = .node 0 [.node 10 [], .node 20 []] := by
  intro t f σ
  have hfront : LabeledTree.IsFrontier (f : Set TreePath) := by
    intro p hp q hq hpref
    simp only [f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · simp at hpref
    · simp at hpref
    · rfl
  have hl : ([[1], [2]] : List TreePath).Nodup := by decide
  have hmem : ∀ p : TreePath, p ∈ ([[1], [2]] : List TreePath) ↔ p ∈ f := by
    intro p; simp [f]
  rw [← LabeledTree.massSubst_eq_foldl_subst t f hfront σ [[1], [2]] hl hmem]
  simp only [List.foldl_cons, List.foldl_nil]
  have hσ1 : σ [1] = .node 10 [] := rfl
  have hσ2 : σ [2] = .node 20 [] := rfl
  rw [hσ1, hσ2]
  have ht1 : t.subst [1] (.node 10 []) = .node 0 [.node 10 [], .node 2 []] := by
    dsimp only [t]
    rw [LabeledTree.subst_succ_cons_eq_node 0 [.node 1 [], .node 2 []] 0 [] (.node 10 [])]
    congr 1
    apply List.ext_getElem?
    intro j
    match j with
    | 0 =>
      rw [LabeledTree.children_subst_succ_cons_getElem?_eq]
      simp
    | 1 =>
      rw [LabeledTree.children_subst_succ_cons_getElem?_ne (hjk := by decide)]
      rfl
    | j + 2 =>
      rw [LabeledTree.children_subst_succ_cons_getElem?_ne (hjk := by omega)]
      rfl
  rw [ht1, LabeledTree.subst_succ_cons_eq_node 0 [.node 10 [], .node 2 []] 1 [] (.node 20 [])]
  congr 1
  apply List.ext_getElem?
  intro j
  match j with
  | 0 =>
    rw [LabeledTree.children_subst_succ_cons_getElem?_ne (hjk := by decide)]
    rfl
  | 1 =>
    rw [LabeledTree.children_subst_succ_cons_getElem?_eq]
    simp
  | j + 2 =>
    rw [LabeledTree.children_subst_succ_cons_getElem?_ne (hjk := by omega)]
    rfl

/-- Non-degenerate ground witness for the Mathlib `ContextFreeGrammar` hypergraph bridge
(`hyperpath_cfgHypergraph_initial_iff`, Section 2.5): a 2-nonterminal CFG generating the string
`[true, false]` has its initial nonterminal hyperpath-reachable in `cfgHypergraph g`. -/
theorem cfgHypergraph_witness :
    let r₁ : ContextFreeRule Bool Bool :=
      { input := true, output := [.terminal true, .nonterminal false] }
    let r₂ : ContextFreeRule Bool Bool :=
      { input := false, output := [.terminal false] }
    let g : ContextFreeGrammar Bool := { NT := Bool, initial := true, rules := {r₁, r₂} }
    Hyperpath (cfgHypergraph g) ({none} : Set (Option g.NT)) (some g.initial) := by
  intro r₁ r₂ g
  rw [hyperpath_cfgHypergraph_initial_iff]
  refine ⟨[true, false], (g.mem_language_iff [true, false]).mpr ?_⟩
  have h1 : g.Produces [.nonterminal true] [.terminal true, .nonterminal false] :=
    ⟨r₁, Finset.mem_insert_self _ _, ContextFreeRule.Rewrites.input_output⟩
  have h2 : g.Produces [.terminal true, .nonterminal false] [.terminal true, .terminal false] :=
    ⟨r₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      ContextFreeRule.rewrites_iff.mpr ⟨[.terminal true], [], rfl, rfl⟩⟩
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

end EndToEndWitness

/-! ### 2. Compiling Witnesses for `README.md` `## Formalization Notes` -/

section FormalizationNoteWitnesses

/-- **Note 1 (`main.tex:436-437`)**: When a wRTG production has weight $w = 1/2$ and edge length
$l_e = -\ln(1/2) = \ln 2$, the hyperpath-tree cost equals $-\ln(\text{weight}) = \ln 2 > 0$,
strictly different from $\ln(\text{weight}) = -\ln 2 < 0$. -/
theorem neg_log_sign_counterexample :
    let p : RTGProduction Unit Unit :=
      { lhs := ()
        rhs := .node (Sum.inl ()) []
        rhs_indexed := by simp
        weight := (1 : ℝ) / 2
        weight_pos := by norm_num }
    let G : WeightedRTG Unit Unit :=
      { nonterminals := {()}
        start := ()
        start_mem := Finset.mem_singleton_self ()
        rules := {p}
        rules_valid := fun q hq ↦ by
          rw [Finset.mem_singleton] at hq
          subst hq
          refine ⟨Finset.mem_singleton_self (), fun _ hn ↦ ?_⟩
          simp [p] at hn }
    let d : DerivTree G () := .mk p (Finset.mem_singleton_self p) (fun j ↦ by
      exfalso
      have h0 : p.rhs.yieldN.length = 0 := by simp [p]
      have hj := j.2
      omega)
    ((wrtgHypergraphEquivDerivTree G ()).symm d).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) =
      -Real.log d.weight ∧
    ((wrtgHypergraphEquivDerivTree G ()).symm d).additiveCost (wrtgEdgeLength G) (fun _ ↦ 0) ≠
      Real.log d.weight := by
  intro p G d
  have hneg : ((wrtgHypergraphEquivDerivTree G ()).symm d).additiveCost
      (wrtgEdgeLength G) (fun _ ↦ 0) = -Real.log d.weight := by
    simpa [Equiv.apply_symm_apply] using
      wrtgHypergraph_cost_eq_neg_log_weight G () ((wrtgHypergraphEquivDerivTree G ()).symm d)
  refine ⟨hneg, ?_⟩
  rw [hneg]
  have hnil : p.rhs.yieldN = [] := by
    simp [p]
  have hd : d.weight = (1 : ℝ) / 2 := by
    rw [DerivTree.weight_mk]
    have hfin0 : List.finRange p.rhs.yieldN.length = [] := by simp [hnil]
    rw [hfin0]
    simp [p]
  rw [hd]
  have hlog : Real.log ((1 : ℝ) / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- **Note 2 (`main.tex:498-505, 599-604`)**: On a hypergraph containing an empty-tail hyperarc
$e : [] \to \mathrm{true}$ (violating `HasNonemptyTails`), vertex `true` is semantically
hyperpath-reachable from `∅` with inside cost `0`, yet verbatim Algorithm 1 (`reachFrom`) and
Algorithm 2 (`viterbiInside`) never fire `e` and report `true` as unreachable (`beta true = ⊤`). -/
theorem reachFrom_emptyTail_counterexample :
    let H : OrderedHypergraph Bool Unit := { head := fun _ ↦ true, tails := fun _ ↦ [] }
    Hyperpath H (∅ : Set Bool) true ∧
    true ∉ (reachFrom H ∅).reached ∧
    insideCost H (additiveCostFn H (fun _ ↦ 0)) (∅ : Set Bool) (fun _ ↦ 0) true = 0 ∧
    (viterbiInside H (additiveCostFn H (fun _ ↦ 0)) (additiveLowerBound H (fun _ ↦ 0))
      ∅ (fun _ ↦ 0)).beta true = ⊤ := by
  intro H
  refine ⟨.step () (fun _ h ↦ by simp [H] at h), ?_, ?_, ?_⟩
  · rw [reachFrom_empty_sources]; exact Finset.notMem_empty _
  · apply le_antisymm
    · let t : HyperpathTree H (∅ : Set Bool) true :=
        .edge () fun j ↦ (Nat.not_lt_zero j.1 j.2).elim
      have hle := insideCost_le_costGen H (additiveCostFn H (fun _ ↦ 0)) ∅ (fun _ ↦ 0) t
      have hcost : t.costGen (additiveCostFn H (fun _ ↦ 0)) (fun _ ↦ 0) = 0 := by
        rw [← additiveCost_eq_costGen_additiveCostFn]
        dsimp only [t]
        rw [HyperpathTree.additiveCost_edge]
        simp [H]
      simpa [hcost] using hle
    · exact zero_le
  · exact viterbiInside_empty_sources H _ _ _ true

/-- Helper hypergraph for Note 3 (`main.tex:553-555`). -/
@[expose]
def nonMonotoneH : OrderedHypergraph (Fin 3) (Fin 3) where
  head
    | 0 => 1
    | 1 => 1
    | 2 => 2
  tails
    | 0 => [0]
    | 1 => [0]
    | 2 => [1]

/-- Inflationary but non-monotone edge cost functions on `nonMonotoneH` (`main.tex:553-555`):
edge `2` assigns cost `10` to inputs `≤ 1` and cost `x + 1` to inputs `> 1`. -/
@[expose]
noncomputable def nonMonotoneCostFn :
    ∀ e : Fin 3, (Fin (nonMonotoneH.tails e).length → ℝ≥0) → ℝ≥0
  | 0, xs => xs ⟨0, by simp [nonMonotoneH]⟩ + 1
  | 1, xs => xs ⟨0, by simp [nonMonotoneH]⟩ + 2
  | 2, xs => by
      classical
      exact if xs ⟨0, by simp [nonMonotoneH]⟩ ≤ 1 then 10 else xs ⟨0, by simp [nonMonotoneH]⟩ + 1

/-- **Note 3 (`main.tex:553-555`)**: Every edge cost function in `nonMonotoneCostFn` satisfies
Graehl's parenthetical condition $f(x_1,\dots,x_k) \ge x_i$ (inflationarity), yet omitting
Knuth's monotonicity requirement breaks optimal substructure: plugging the optimal inside cost `1`
of vertex `1` into edge `2` yields `10`, while a hyperpath-tree using the suboptimal cost-`2`
subtree at vertex `1` attains cost `3 < 10`. -/
theorem inflationary_without_monotone_counterexample :
    (∀ (e : Fin 3) (x : Fin (nonMonotoneH.tails e).length → ℝ≥0)
      (j : Fin (nonMonotoneH.tails e).length), x j ≤ nonMonotoneCostFn e x) ∧
    insideCost nonMonotoneH nonMonotoneCostFn {(0 : Fin 3)} (fun _ ↦ 0) 2 ≤ 3 ∧
    (3 : ℝ≥0∞) < (nonMonotoneCostFn 2 (fun _ ↦ 1) : ℝ≥0∞) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e x j
    fin_cases e
    · fin_cases j; exact le_self_add
    · fin_cases j; exact le_self_add
    · fin_cases j
      dsimp only [nonMonotoneCostFn]
      split_ifs with h
      · exact le_trans h (by norm_num)
      · exact le_self_add
  · let t1 : HyperpathTree nonMonotoneH ({(0 : Fin 3)} : Set (Fin 3)) 1 :=
      .edge (1 : Fin 3) fun j ↦
        .source (show (nonMonotoneH.tails 1).get j ∈ ({(0 : Fin 3)} : Set (Fin 3)) by
          fin_cases j; simp [nonMonotoneH])
    let t2 : HyperpathTree nonMonotoneH ({(0 : Fin 3)} : Set (Fin 3)) 2 :=
      .edge (2 : Fin 3) fun j ↦
        (show (1 : Fin 3) = (nonMonotoneH.tails 2).get j by fin_cases j; rfl) ▸ t1
    have hle := insideCost_le_costGen nonMonotoneH nonMonotoneCostFn {(0 : Fin 3)} (fun _ ↦ 0) t2
    have ht1 : t1.costGen nonMonotoneCostFn (fun _ ↦ 0) = 2 := by
      refine (HyperpathTree.costGen_edge (H := nonMonotoneH) (X := {(0 : Fin 3)})
        nonMonotoneCostFn (fun _ ↦ 0) (1 : Fin 3) _).trans ?_
      dsimp only [nonMonotoneCostFn]
      rw [HyperpathTree.costGen_source]
      norm_num
    have ht2 : t2.costGen nonMonotoneCostFn (fun _ ↦ 0) = 3 := by
      refine (HyperpathTree.costGen_edge (H := nonMonotoneH) (X := {(0 : Fin 3)})
        nonMonotoneCostFn (fun _ ↦ 0) (2 : Fin 3) _).trans ?_
      classical
      change (if t1.costGen nonMonotoneCostFn (fun _ ↦ 0) ≤ 1 then 10
        else t1.costGen nonMonotoneCostFn (fun _ ↦ 0) + 1) = 3
      rw [ht1]
      have hnot : ¬ ((2 : ℝ≥0) ≤ 1) := by norm_num
      simp only [hnot, ↓reduceIte]
      norm_num
    simpa [ht2] using hle
  · dsimp only [nonMonotoneCostFn]
    have h1 : (1 : ℝ≥0) ≤ 1 := le_refl _
    simp only [h1, ↓reduceIte]
    norm_num

/-- **Note 4a (`main.tex:642`)**: The literal prose set
$\{ v \in V' \mid \exists F \supseteq \{v\} : F \leadsto_{G'} y \}$ holds trivially for every
vertex $v$ via $F = \{v, y\}$, even when no hyperpath-tree $F \leadsto_H y$ uses `v`. -/
theorem literal_reachTo_formula_counterexample :
    let H : OrderedHypergraph Bool Empty :=
      { head := (fun e ↦ nomatch e), tails := (fun e ↦ nomatch e) }
    (∃ F : Set Bool, false ∈ F ∧ Hyperpath H F true) ∧
    ¬ (∃ (F : Set Bool) (p : HyperpathTree H F true), p.UsesVertex false) := by
  intro H
  refine ⟨⟨{false, true}, Or.inl rfl, .base (Or.inr rfl)⟩, ?_⟩
  rintro ⟨F, p, hp⟩
  have haux : ∀ {y : Bool} (q : HyperpathTree H F y), y = true → ¬ q.UsesVertex false := by
    intro y q hy hq
    cases q with
    | source _ =>
      rw [HyperpathTree.usesVertex_source_iff] at hq
      exact Bool.false_ne_true (hq.trans hy)
    | edge e _ => exact nomatch e
  exact haux p rfl hp

/-- Helper hypergraph for Note 4b (`main.tex:646-651`). -/
@[expose]
def orderEssentialH : OrderedHypergraph (Fin 4) (Fin 3) where
  head
    | 0 => 3
    | 1 => 1
    | 2 => 3
  tails
    | 0 => [0]
    | 1 => [0]
    | 2 => [1, 2]

/-- **Note 4b (`main.tex:646-651`)**: Pass 1 (forward `reachFrom`) MUST precede Pass 2 (backward
`reachTo`): on `orderEssentialH` (`0` source, `1` forward dead-end, `2` unreachable, `3` target),
forward-then-backward eliminates `1`, whereas backward-then-forward leaves `1` forward-reachable
in the backward-restricted hypergraph. -/
theorem unweightedPrune_order_essential :
    (1 : Fin 4) ∉ unweightedPruneVertices orderEssentialH {(0 : Fin 4)} 3 ∧
    ∃ (h0 : (0 : Fin 4) ∈ reachTo orderEssentialH 3)
      (h1 : (1 : Fin 4) ∈ reachTo orderEssentialH 3),
      Hyperpath (orderEssentialH.restrict { v : Fin 4 | v ∈ reachTo orderEssentialH 3 })
        ({⟨0, h0⟩}) ⟨1, h1⟩ := by
  have hnot2 : ¬ Hyperpath orderEssentialH ({(0 : Fin 4)} : Set (Fin 4)) 2 := by
    intro h
    have haux : ∀ w : Fin 4, Hyperpath orderEssentialH ({(0 : Fin 4)} : Set (Fin 4)) w → w ≠ 2 := by
      intro w hw
      induction hw with
      | base hu =>
        rcases Set.mem_singleton_iff.mp hu with rfl
        decide
      | step e _ _ =>
        fin_cases e <;> decide
    exact haux 2 h rfl
  have hno1_of_zero :
      ∀ {v : Fin 4} (q : HyperpathTree orderEssentialH ({(0 : Fin 4)} : Set (Fin 4)) v),
      v = 0 → ¬ q.UsesVertex 1 := by
    intro v q hv hq
    cases q with
    | @source u hu =>
      rw [HyperpathTree.usesVertex_source_iff] at hq
      rcases Set.mem_singleton_iff.mp hu with rfl
      exact absurd hq (by decide)
    | edge e _ =>
      fin_cases e <;> exact absurd hv (by decide)
  have hno1_of_three :
      ∀ {v : Fin 4} (p : HyperpathTree orderEssentialH ({(0 : Fin 4)} : Set (Fin 4)) v),
      v = 3 → ¬ p.UsesVertex 1 := by
    intro v p hv hp1
    cases p with
    | @source u hu =>
      rcases Set.mem_singleton_iff.mp hu with rfl
      exact absurd hv (by decide)
    | edge e ch =>
      fin_cases e
      · rw [HyperpathTree.usesVertex_edge_iff] at hp1
        rcases hp1 with h | ⟨j, hj⟩
        · exact absurd h (by decide)
        · fin_cases j
          exact hno1_of_zero (ch ⟨0, by decide⟩) rfl hj
      · exact absurd hv (by decide)
      · exact hnot2 (hyperpath_iff_nonempty_tree.mpr ⟨ch ⟨1, by decide⟩⟩)
  have h1_not_prune : (1 : Fin 4) ∉ unweightedPruneVertices orderEssentialH {(0 : Fin 4)} 3 := by
    rw [mem_unweightedPruneVertices_iff]
    rintro ⟨p, hp1⟩
    exact hno1_of_three p rfl hp1
  have h0_to : (0 : Fin 4) ∈ reachTo orderEssentialH 3 := by
    rw [mem_reachTo_iff_exists_tree_using]
    let t : HyperpathTree orderEssentialH ({(0 : Fin 4)} : Set (Fin 4)) 3 :=
      .edge (0 : Fin 3) fun j ↦
        .source (show (orderEssentialH.tails 0).get j ∈ ({(0 : Fin 4)} : Set (Fin 4)) by
          fin_cases j; simp [orderEssentialH])
    exact ⟨{0}, t, (HyperpathTree.usesVertex_edge_iff _ _).mpr
      (Or.inr ⟨⟨0, by decide⟩, (HyperpathTree.usesVertex_source_iff _).mpr rfl⟩)⟩
  have h1_to : (1 : Fin 4) ∈ reachTo orderEssentialH 3 := by
    rw [mem_reachTo_iff_exists_tree_using]
    let t : HyperpathTree orderEssentialH ({(1 : Fin 4), 2} : Set (Fin 4)) 3 :=
      .edge (2 : Fin 3) fun j ↦
        .source (show (orderEssentialH.tails 2).get j ∈ ({(1 : Fin 4), 2} : Set (Fin 4)) by
          fin_cases j <;> simp [orderEssentialH])
    exact ⟨{1, 2}, t, (HyperpathTree.usesVertex_edge_iff _ _).mpr
      (Or.inr ⟨⟨0, by decide⟩, (HyperpathTree.usesVertex_source_iff _).mpr rfl⟩)⟩
  refine ⟨h1_not_prune, h0_to, h1_to, ?_⟩
  let e1 : orderEssentialH.RestrictEdge { v : Fin 4 | v ∈ reachTo orderEssentialH 3 } :=
    ⟨1, h1_to, fun t ht ↦ by
      simp only [orderEssentialH, List.mem_singleton] at ht
      subst ht
      exact h0_to⟩
  have hstep := Hyperpath.step
    (H := orderEssentialH.restrict { v : Fin 4 | v ∈ reachTo orderEssentialH 3 })
    (X := {⟨0, h0_to⟩}) e1 (fun t ht ↦ by
      rw [OrderedHypergraph.mem_restrict_tails_iff] at ht
      simp only [e1, orderEssentialH, List.mem_singleton] at ht
      exact .base (Subtype.ext ht))
  simpa [OrderedHypergraph.restrict_head, e1, orderEssentialH] using hstep

/-- **Note 5a (`main.tex:778`)**: Off a shortest hyperpath-tree, $\alpha[v] + \beta[v] = \gamma[v]$
strictly exceeds $\beta[y]$, so the prose formula $\alpha[v] = \beta[y] - \beta[v]$ fails
(here $\beta[2] = 3$, $\beta[3] = 2$, and $\gamma[2] = 5 > 2 = \beta[3]$ on `demoHypergraph`). -/
theorem outsideCost_ne_inside_sub_counterexample :
    let beta := insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
      {(0 : Fin 5)} (fun _ ↦ 0)
    let alpha := outsideCost demoHypergraph demoLengths beta 3
    beta 3 = 2 ∧ beta 2 = 3 ∧ vertexUtility beta alpha 2 = 5 ∧
    alpha 2 ≠ beta 3 - beta 2 := by
  have hvals := demo_inside_values
  have hpipe := endToEnd_pipeline_witness
  have hend := pruneRelativelyUseless_endToEnd demoHypergraph demoHypergraph_nonempty
    demoLengths {0} (fun _ ↦ 0) 3 1
  have hX : (({0} : Finset (Fin 5)) : Set (Fin 5)) = {(0 : Fin 5)} := by simp
  dsimp only at hend hpipe
  rw [hX] at hend
  have hg2 : vertexUtility
      (insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
        {(0 : Fin 5)} (fun _ ↦ 0))
      (outsideCost demoHypergraph demoLengths
        (insideCost demoHypergraph (additiveCostFn demoHypergraph demoLengths)
          {(0 : Fin 5)} (fun _ ↦ 0)) 3) 2 = 5 := by
    rw [← hend.1 2]
    exact hpipe.2.2.2.2.2.2.2.2.1
  refine ⟨hvals.2.2.2.1, hvals.2.2.1, hg2, ?_⟩
  rw [hvals.2.2.2.1, hvals.2.2.1]
  have hsub : (2 : ℝ≥0∞) - 3 = 0 := by
    rw [tsub_eq_zero_iff_le]; norm_num
  rw [hsub]
  intro ha0
  rw [vertexUtility_eq_add, hvals.2.2.1, ha0, add_zero] at hg2
  norm_num at hg2

/-- **Note 6 (`main.tex:861, 869`)**: When destination `y` is unreachable ($\beta[y] = \infty$),
the literal inequality $\gamma[v] \le \beta[y] + \delta$ evaluates to $\infty \le \infty$ (`true`)
for every vertex `v`, whereas the guarded `beamPruneVertices` correctly retains `∅`. -/
theorem beamPrune_unreachable_target_counterexample :
    let H : OrderedHypergraph Bool Empty :=
      { head := (fun e ↦ nomatch e), tails := (fun e ↦ nomatch e) }
    let beta := insideCost H (additiveCostFn H (fun e ↦ nomatch e))
      ({false} : Set Bool) (fun _ ↦ 0)
    let alpha := outsideCost H (fun e ↦ nomatch e) beta true
    (∀ v : Bool, vertexUtility beta alpha v ≤ beta true + (1 : ℝ≥0)) ∧
    beamPruneVertices beta alpha true 1 = ∅ := by
  intro H beta alpha
  have hnot : ¬ Hyperpath H ({false} : Set Bool) true := by
    have haux : ∀ y : Bool, Hyperpath H ({false} : Set Bool) y → y ≠ true := by
      intro y hy
      cases hy with
      | base hb =>
        rcases Set.mem_singleton_iff.mp hb with rfl
        decide
      | step e _ => exact nomatch e
    exact fun h ↦ haux true h rfl
  have htop : beta true = ⊤ := (insideCost_eq_top_iff H _ _ _ true).mpr hnot
  have hutil_top : ∀ v : Bool, vertexUtility beta alpha v = ⊤ := by
    intro v
    rw [vertexUtility_eq_iInf_cost H (fun e ↦ nomatch e) (fun e ↦ nomatch e) {false} (fun _ ↦ 0)
      true v]
    refine eq_top_iff.mpr (le_iInf fun p ↦ le_iInf fun _ ↦ ?_)
    exact (hnot (hyperpath_iff_nonempty_tree.mpr ⟨p⟩)).elim
  refine ⟨fun v ↦ by rw [htop, top_add]; exact le_top, ?_⟩
  ext v
  simp [mem_beamPruneVertices_iff, hutil_top v]

end FormalizationNoteWitnesses

end Papers.arxiv_1502_02328
