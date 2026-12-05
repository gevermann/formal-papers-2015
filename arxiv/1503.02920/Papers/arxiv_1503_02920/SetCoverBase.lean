module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.SetCoverReduce
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Correctness

/-!
# Matching Base Case for Bounded-4 Minimum Set Cover

This module proves Gallai's edge-cover identity for reduced set systems whose sets all have
cardinality at most 2: `scOpt S = some (S.ground.length - (scToGraph S).maximumMatching.length)`,
reusing `Cslib.Complexity.Graph.maximumMatching`.

## Main definitions

* `Papers.arxiv_1503_02920.scToGraph`: graph encoding of a size-2 set system.
* `Papers.arxiv_1503_02920.scBaseCaseSolve`: polynomial-time base-case optimal cover size.

## Main results

* `Papers.arxiv_1503_02920.scBaseCaseSolve_spec`: exactness of `scBaseCaseSolve` on any
  `IsSCReduced` set system with all sets of size `≤ 2`.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity

/-- Convert a set system whose sets have size 2 into a `Cslib.Complexity.Graph`. -/
@[expose] def scToGraph (S : SetSystem) : Graph :=
  ⟨S.ground, S.sets.map (fun A => (A.getD 0 0, A.getD 1 0))⟩

/-- Exact minimum set cover size when every set has size `≤ 2` and `S` is reduced. -/
@[expose] def scBaseCaseSolve (S : SetSystem) : ℕ :=
  S.ground.length - (scToGraph S).maximumMatching.length

private theorem list_len2_eq_getD {A : List ℕ} (hlen : A.length = 2) :
    A = [A.getD 0 0, A.getD 1 0] := by
  cases A with
  | nil => simp at hlen
  | cons a r =>
    cases r with
    | nil => simp at hlen
    | cons b r' =>
      cases r' with
      | nil => simp
      | cons _ _ => simp at hlen

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

private theorem subgraph_isMatching_ncard_verts {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Vm := M.verts.toFinset
  let Em := M.edgeSet.toFinset
  have hV : M.verts.ncard = Vm.card := Set.ncard_eq_toFinset_card' M.verts
  have hE : M.edgeSet.ncard = Em.card := Set.ncard_eq_toFinset_card' M.edgeSet
  rw [hV, hE]
  let edgeOf : V → Sym2 V := fun v =>
    if h : v ∈ M.verts then s(v, (hM h).choose) else s(v, v)
  have hedgeOf_mem : ∀ v ∈ Vm, edgeOf v ∈ Em := fun v hv => by
    have hv' : v ∈ M.verts := Set.mem_toFinset.mp hv
    simp only [edgeOf, hv', ↓reduceDIte]
    exact Set.mem_toFinset.mpr (hM hv').choose_spec.1
  have hfiber : ∀ e ∈ Em, (Vm.filter (fun v => edgeOf v = e)).card = 2 := fun e he => by
    have he' : e ∈ M.edgeSet := Set.mem_toFinset.mp he
    induction e using Sym2.ind with | _ u w =>
      have hadj : M.Adj u w := he'
      have hu : u ∈ M.verts := M.edge_vert hadj
      have hw : w ∈ M.verts := M.edge_vert hadj.symm
      have hne : u ≠ w := G.ne_of_adj (M.adj_sub hadj)
      have hcu : (hM hu).choose = w := ((hM hu).choose_spec.2 w hadj).symm
      have hcw : (hM hw).choose = u := ((hM hw).choose_spec.2 u hadj.symm).symm
      have hset : Vm.filter (fun v => edgeOf v = s(u, w)) = {u, w} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, hve⟩
          have hv' : v ∈ M.verts := Set.mem_toFinset.mp hv
          simp only [edgeOf, hv', ↓reduceDIte, Sym2.eq_iff] at hve
          rcases hve with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨Set.mem_toFinset.mpr hu, ?_⟩
            simp [edgeOf, hu, hcu]
          · refine ⟨Set.mem_toFinset.mpr hw, ?_⟩
            simp [edgeOf, hw, hcw, Sym2.eq_swap]
      rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := edgeOf) (s := Vm) (t := Em) hedgeOf_mem
  rw [hsum]
  calc ∑ e ∈ Em, (Vm.filter (fun v => edgeOf v = e)).card
      = ∑ _e ∈ Em, 2 := Finset.sum_congr rfl fun e he => hfiber e he
    _ = 2 * Em.card := by simp [Nat.mul_comm]

/-- Gallai's edge-cover identity for reduced bounded-2 set systems:
`scOpt S = some (S.ground.length - (scToGraph S).maximumMatching.length)`. -/
theorem scBaseCaseSolve_spec {S : SetSystem} (hR : IsSCReduced S)
    (hle2 : ∀ A ∈ S.sets, A.length ≤ 2) :
    scOpt S = some (scBaseCaseSolve S) := by
  classical
  set G := scToGraph S with hGdef
  have hall2 : ∀ A ∈ S.sets, A.length = 2 := fun A hA =>
    Nat.le_antisymm (hle2 A hA) (isSCReduced_set_length_ge_two hR hA)
  have hadj_to_set : ∀ u v : {x // x ∈ G.vertices}, G.induced.Adj u v →
      ∃ A ∈ S.sets, u.val ∈ A ∧ v.val ∈ A := fun u v hadj => by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    rcases hadj.2 with h1 | h2
    · obtain ⟨A, hA, hpair⟩ := List.mem_map.mp h1
      have hAeq := list_len2_eq_getD (hall2 A hA)
      simp only [Prod.mk.injEq] at hpair
      refine ⟨A, hA, ?_, ?_⟩
      · rw [hAeq, hpair.1]; exact List.mem_cons_self
      · rw [hAeq, hpair.2]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · obtain ⟨A, hA, hpair⟩ := List.mem_map.mp h2
      have hAeq := list_len2_eq_getD (hall2 A hA)
      simp only [Prod.mk.injEq] at hpair
      refine ⟨A, hA, ?_, ?_⟩
      · rw [hAeq, hpair.2]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [hAeq, hpair.1]; exact List.mem_cons_self
  -- 1. Upper bound: construct a cover of size `S.ground.length - G.maximumMatching.length`
  have hupper : ∃ sub, IsSetCover S sub ∧ sub.length ≤ scBaseCaseSolve S := by
    set M := G.maximumMatchingSubgraph
    have hM : M.IsMatching := (Graph.maximumMatchingSubgraph_isMaximumMatching G).isMatching
    have hMcard : G.maximumMatching.length = M.edgeSet.ncard := Graph.length_maximumMatching G
    have hMverts : M.verts.ncard = 2 * M.edgeSet.ncard := subgraph_isMatching_ncard_verts hM
    let Em := M.edgeSet.toFinset
    have hEm_card : Em.card = G.maximumMatching.length := by
      rw [hMcard, ← Set.ncard_eq_toFinset_card' M.edgeSet]
    have hedge_set : ∀ e : Sym2 {x // x ∈ G.vertices}, e ∈ M.edgeSet →
        ∃ A ∈ S.sets, ∀ v ∈ e, v.val ∈ A := fun e he => by
      induction e using Sym2.ind with | _ u w =>
        obtain ⟨A, hA, huA, hwA⟩ := hadj_to_set u w (M.adj_sub he)
        refine ⟨A, hA, fun v hv => ?_⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact huA
        · exact hwA
    let pickEdge : Sym2 {x // x ∈ G.vertices} → List ℕ := fun e =>
      if h : e ∈ M.edgeSet then (hedge_set e h).choose else []
    let matchedSets : List (List ℕ) := Em.toList.map pickEdge
    let unmatched : List ℕ := S.ground.filter (fun u =>
      decide (∀ hu : u ∈ G.vertices, (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∉ M.verts))
    have helem_set : ∀ u ∈ S.ground, ∃ A ∈ S.sets, u ∈ A := fun u hu => by
      have hge2 := hR.2.2.2.1 u hu
      obtain ⟨A, hA, huA⟩ := List.countP_pos_iff.mp (show 0 < elemFreq S u by omega)
      exact ⟨A, hA, decide_eq_true_eq.mp huA⟩
    let pickElem : ℕ → List ℕ := fun u =>
      if h : u ∈ S.ground then (helem_set u h).choose else []
    let unmatchedSets : List (List ℕ) := unmatched.map pickElem
    have hmatched_len : (S.ground.filter (fun u =>
        !decide (∀ hu : u ∈ G.vertices, (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∉ M.verts))).length =
        M.verts.ncard := by
      let f : {x // x ∈ G.vertices} → ℕ := Subtype.val
      have hsub_eq : (S.ground.filter (fun u =>
          !decide (∀ hu : u ∈ G.vertices, (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∉ M.verts))).toFinset =
          M.verts.toFinset.image f := by
        ext u
        simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          not_forall, not_not, Finset.mem_image, Set.mem_toFinset, f]
        constructor
        · rintro ⟨_, hu, hmv⟩; exact ⟨⟨u, hu⟩, hmv, rfl⟩
        · rintro ⟨⟨v, hv⟩, hmv, rfl⟩; exact ⟨hv, hv, hmv⟩
      have hnd_f : (S.ground.filter (fun u =>
          !decide (∀ hu : u ∈ G.vertices, (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∉ M.verts))).Nodup :=
        hR.1.1.filter _
      rw [← List.toFinset_card_of_nodup hnd_f, hsub_eq,
        Finset.card_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_eq_toFinset_card' M.verts]
    have hunmatched_len : unmatched.length + M.verts.ncard = S.ground.length := by
      rw [← hmatched_len]
      exact length_filter_add_not S.ground _
    refine ⟨matchedSets ++ unmatchedSets, ⟨fun A hA => ?_, fun u hu => ?_⟩, ?_⟩
    · rcases List.mem_append.mp hA with hm | hu'
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have he' : e ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_toList.mp he)
        simp only [pickEdge, he', ↓reduceDIte]
        exact (hedge_set e he').choose_spec.1
      · obtain ⟨u, huU, rfl⟩ := List.mem_map.mp hu'
        have huG : u ∈ S.ground := List.mem_of_mem_filter huU
        simp only [pickElem, huG, ↓reduceDIte]
        exact (helem_set u huG).choose_spec.1
    · by_cases hmv : (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∈ M.verts
      · obtain ⟨w, hadj, _⟩ := hM hmv
        have heM : s(⟨u, hu⟩, w) ∈ M.edgeSet := hadj
        have heL : s(⟨u, hu⟩, w) ∈ Em.toList :=
          Finset.mem_toList.mpr (Set.mem_toFinset.mpr heM)
        refine ⟨pickEdge s(⟨u, hu⟩, w), List.mem_append_left _ (List.mem_map.mpr ⟨_, heL, rfl⟩), ?_⟩
        simp only [pickEdge, heM, ↓reduceDIte]
        exact (hedge_set _ heM).choose_spec.2 ⟨u, hu⟩ (Sym2.mem_mk_left _ _)
      · have huU : u ∈ unmatched := List.mem_filter.mpr ⟨hu, decide_eq_true fun _ => hmv⟩
        refine ⟨pickElem u, List.mem_append_right _ (List.mem_map.mpr ⟨u, huU, rfl⟩), ?_⟩
        simp only [pickElem, hu, ↓reduceDIte]
        exact (helem_set u hu).choose_spec.2
    · simp only [List.length_append, matchedSets, unmatchedSets, List.length_map,
        Finset.length_toList, scBaseCaseSolve, ← hGdef]
      omega
  -- 2. Lower bound: every cover `sub` has `|ground| - |maximumMatching| ≤ |sub|`
  have hlower : ∀ sub : List (List ℕ), IsSetCover S sub →
      scBaseCaseSolve S ≤ sub.length := fun sub ⟨hsubS, hcov⟩ => by
    have hind : ∀ l : List (List ℕ), (∀ A ∈ l, A ∈ S.sets) →
        ∃ (cov : Finset ℕ) (M : G.induced.Subgraph),
          (∀ u, u ∈ cov ↔ ∃ A ∈ l, u ∈ A) ∧
          M.IsMatching ∧
          (∀ v ∈ M.verts, v.val ∈ cov) ∧
          cov.card ≤ l.length + M.edgeSet.ncard := fun l => by
      induction l with
      | nil =>
        intro _
        refine ⟨∅, ⊥, by simp, fun _ hv => False.elim hv, by simp, by simp⟩
      | cons A rest ih =>
        intro hAR
        obtain ⟨cov, M, hcov_iff, hM, hMv, hcard⟩ :=
          ih fun B hB => hAR B (List.mem_cons_of_mem _ hB)
        have hAS : A ∈ S.sets := hAR A List.mem_cons_self
        have hA2 := hall2 A hAS
        have hAeq := list_len2_eq_getD hA2
        set a := A.getD 0 0
        set b := A.getD 1 0
        have haA : a ∈ A := by rw [hAeq]; exact List.mem_cons_self
        have hbA : b ∈ A := by rw [hAeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have haG : a ∈ G.vertices := (hR.1.2 A hAS).2.2 a haA
        have hbG : b ∈ G.vertices := (hR.1.2 A hAS).2.2 b hbA
        have hab_ne : a ≠ b := by
          have hnd := (hR.1.2 A hAS).1
          rw [hAeq] at hnd
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_self, and_true] at hnd
          exact hnd
        have hcov_cons : ∀ u, u ∈ insert a (insert b cov) ↔ ∃ X ∈ A :: rest, u ∈ X := fun u => by
          simp only [Finset.mem_insert, List.mem_cons, exists_eq_or_imp, hcov_iff]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inl haA
            · exact Or.inl hbA
            · exact Or.inr h
          · rintro (huA | h)
            · rw [hAeq] at huA
              simp only [List.mem_cons, List.not_mem_nil, or_false] at huA
              rcases huA with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h)
        by_cases hboth_new : a ∉ cov ∧ b ∉ cov
        · let va : {x // x ∈ G.vertices} := ⟨a, haG⟩
          let vb : {x // x ∈ G.vertices} := ⟨b, hbG⟩
          have hva_not : va ∉ M.verts := fun h => hboth_new.1 (hMv va h)
          have hvb_not : vb ∉ M.verts := fun h => hboth_new.2 (hMv vb h)
          have hadj_ab : G.induced.Adj va vb := by
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
            exact ⟨hab_ne, Or.inl (List.mem_map.mpr ⟨A, hAS, rfl⟩)⟩
          let M' : G.induced.Subgraph := {
            verts := M.verts ∪ {va, vb}
            Adj := fun x y => M.Adj x y ∨ (x = va ∧ y = vb) ∨ (x = vb ∧ y = va)
            adj_sub := fun {x y} h => by
              rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact M.adj_sub h
              · exact hadj_ab
              · exact hadj_ab.symm
            edge_vert := fun {x y} h => by
              rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (M.edge_vert h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            symm := ⟨fun _ _ h => by
              rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ }
          have hM' : M'.IsMatching := by
            intro x hx
            rcases hx with hxM | rfl | rfl
            · obtain ⟨y, hxy, huniq⟩ := hM hxM
              have hxne_a : x ≠ va := fun h => hva_not (h ▸ hxM)
              have hxne_b : x ≠ vb := fun h => hvb_not (h ▸ hxM)
              refine ⟨y, Or.inl hxy, fun z hz => ?_⟩
              rcases hz with hxz | ⟨hxa, _⟩ | ⟨hxb, _⟩
              · exact huniq z hxz
              · exact absurd hxa hxne_a
              · exact absurd hxb hxne_b
            · refine ⟨vb, Or.inr (Or.inl ⟨rfl, rfl⟩), fun z hz => ?_⟩
              rcases hz with haz | ⟨_, rfl⟩ | ⟨hab', _⟩
              · exact absurd (M.edge_vert haz) hva_not
              · rfl
              · exact absurd (congrArg Subtype.val hab') hab_ne
            · refine ⟨va, Or.inr (Or.inr ⟨rfl, rfl⟩), fun z hz => ?_⟩
              rcases hz with hbz | ⟨hba', _⟩ | ⟨_, rfl⟩
              · exact absurd (M.edge_vert hbz) hvb_not
              · exact absurd (congrArg Subtype.val hba') hab_ne.symm
              · rfl
          have hE_eq : M'.edgeSet = insert s(va, vb) M.edgeSet := by
            ext e
            induction e using Sym2.ind with | _ x y =>
              simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_insert_iff, Sym2.eq_iff, M']
              tauto
          have hE_not : s(va, vb) ∉ M.edgeSet := fun h => hva_not (M.edge_vert h)
          have hE_card : M'.edgeSet.ncard = M.edgeSet.ncard + 1 := by
            rw [hE_eq, Set.ncard_insert_of_notMem hE_not (Set.toFinite _)]
          have hcard' : (insert a (insert b cov)).card ≤ cov.card + 2 := by
            have h1 := Finset.card_insert_le a (insert b cov)
            have h2 := Finset.card_insert_le b cov
            omega
          refine ⟨insert a (insert b cov), M', hcov_cons, hM', fun v hv => ?_, ?_⟩
          · rcases hv with hvM | rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hMv v hvM))
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · simp only [List.length_cons, hE_card]; omega
        · have hcard' : (insert a (insert b cov)).card ≤ cov.card + 1 := by
            by_cases ha : a ∈ cov
            · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)]
              exact Finset.card_insert_le b cov
            · have hb : b ∈ cov := by tauto
              rw [Finset.insert_eq_of_mem hb]
              exact Finset.card_insert_le a cov
          refine ⟨insert a (insert b cov), M, hcov_cons, hM, fun v hv =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hMv v hv)), ?_⟩
          simp only [List.length_cons]; omega
    obtain ⟨cov, M, hcov_iff, hM, _, hcard⟩ := hind sub hsubS
    have hground_sub : S.ground.toFinset ⊆ cov := fun u hu => by
      obtain ⟨A, hAsub, huA⟩ := hcov u (List.mem_toFinset.mp hu)
      exact (hcov_iff u).mpr ⟨A, hAsub, huA⟩
    have hglen : S.ground.length ≤ cov.card := by
      rw [← List.toFinset_card_of_nodup hR.1.1]
      exact Finset.card_le_card hground_sub
    have hMle := Graph.maximumMatching_cardinality G M hM
    simp only [scBaseCaseSolve, ← hGdef]
    omega
  obtain ⟨sub, hcov, hlen⟩ := hupper
  obtain ⟨c, hc, hle⟩ := (scOpt_le_iff S (scBaseCaseSolve S)).mpr ⟨sub, hcov, hlen⟩
  obtain ⟨sub', hcov', hlen'⟩ := (scOpt_le_iff S c).mp ⟨c, hc, le_rfl⟩
  have hge := hlower sub' hcov'
  rw [hc]; congr; omega

end Papers.arxiv_1503_02920
