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
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Connected Edge Domination Numbers and Indices for Paths and Cycles

Formalization of the connected edge domination results on path graphs and cycle graphs from
Johan Kok, N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs*
(`arXiv:1507.02546v1`), under standard Lean axioms inside `namespace Papers.arxiv_1507_02546`.
Complete-graph results (`Ppn-3.1(c)`) moved to `Papers.arxiv_1507_02546.CompleteCED`.

## Main declarations

- Path graphs (`Ppn-3.1(a)` sharp repair & `L289` observation):
  `cedNumber_pathGraph_two`, `cedIndex_pathGraph_two`, `cedNumber_pathGraph_three`,
  `cedIndex_pathGraph_three`, `cedIndex_pathGraph_three_ne_one`, `pathMinCEDFinset`,
  `cedNumber_pathGraph_of_four_le`, `cedIndex_pathGraph_of_four_le`,
  `cedIndex_pathGraph_eq_one_iff`, `maxDegCount_pathGraph_four`, `maxDegCount_pathGraph_three`,
  `maxDegCount_pathGraph_three_ne_four`, `five_le_maxDegCount_pathGraph_six`.
- Cycle graphs (`Ppn-3.1(b)`): `cedNumber_cycleGraph`, `cedIndex_cycleGraph`.

## Source correspondence

- `Ppn-3.1(a)` (`Edge_Set_Graphs_Sudev.tex:268-273`): `cedIndex_pathGraph_three` counterexample
  (`cedIndex (pathGraph 3) = 2 ≠ 1`), `cedIndex_pathGraph_two`, `cedIndex_pathGraph_of_four_le`,
  and sharp repair `cedIndex_pathGraph_eq_one_iff`.
- L289 observation (`Edge_Set_Graphs_Sudev.tex:289`): `maxDegCount_pathGraph_four`,
  `maxDegCount_pathGraph_three`, `five_le_maxDegCount_pathGraph_six`.
- `Ppn-3.1(b)` (`Edge_Set_Graphs_Sudev.tex:275-280`): `cedNumber_cycleGraph`,
  `cedIndex_cycleGraph`.
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

section SharedCEDUtilities

private lemma not_adj_of_not_mem_covered {V : Type*} {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hdom : G.IsEdgeDominatingSet X) {u v : V}
    (hu : ¬ ∃ e ∈ X, u ∈ e) (hv : ¬ ∃ e ∈ X, v ∈ e) : ¬ G.Adj u v := by
  intro hadj; obtain ⟨e', he'X, w, hw1, hw2⟩ := hdom.2 s(u, v) (G.mem_edgeSet.mpr hadj)
  rcases Sym2.mem_iff.mp hw1 with rfl | rfl
  · exact hu ⟨e', he'X, hw2⟩
  · exact hv ⟨e', he'X, hw2⟩

private lemma mem_covered_of_adj_not_mem {V : Type*} {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hdom : G.IsEdgeDominatingSet X) {u v : V} (huv : G.Adj u v)
    (hu : ¬ ∃ e ∈ X, u ∈ e) : ∃ e ∈ X, v ∈ e :=
  by_contra fun hv ↦ not_adj_of_not_mem_covered hdom hu hv huv

private lemma card_edgeSet_edgeInducedGraph_le {V : Type*} {G : SimpleGraph V}
    (X : Finset (Sym2 V)) :
    Nat.card (edgeInducedGraph G (X : Set (Sym2 V))).edgeSet ≤ X.card := by
  classical
  let f : (edgeInducedGraph G (X : Set (Sym2 V))).edgeSet → X := fun e ↦
    ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e_val, he_mem⟩; induction e_val using Sym2.ind with | _ a b =>
      have hadj : (edgeInducedGraph G (X : Set (Sym2 V))).Adj a b := he_mem
      rw [edgeInducedGraph_adj] at hadj; simpa using hadj.1⟩
  have hf : Function.Injective f := fun ⟨ev₁, _⟩ ⟨ev₂, _⟩ h ↦ Subtype.ext <| by
    have hval := congrArg Subtype.val h
    induction ev₁ using Sym2.ind with | _ a₁ b₁ => induction ev₂ using Sym2.ind with | _ a₂ b₂ =>
    simp only [f, Sym2.map_mk, Sym2.eq_iff, Subtype.ext_iff] at hval ⊢; exact hval
  have : Finite (edgeInducedGraph G (X : Set (Sym2 V))).edgeSet := Finite.of_injective f hf
  have := Fintype.ofFinite (edgeInducedGraph G (X : Set (Sym2 V))).edgeSet
  simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using Fintype.card_le_of_injective f hf

private lemma card_covered_le_card_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X : Finset (Sym2 V)}
    (hconn : (edgeInducedGraph G (X : Set (Sym2 V))).Connected) :
    (Finset.univ.filter fun v : V ↦ ∃ e ∈ X, v ∈ e).card ≤ X.card + 1 := by
  classical
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 := card_edgeSet_edgeInducedGraph_le (G := G) X
  have h3 : Nat.card {v : V // ∃ e ∈ (X : Set (Sym2 V)), v ∈ e} =
      (Finset.univ.filter fun v : V ↦ ∃ e ∈ X, v ∈ e).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  omega

private def pathChainEdges {V : Type*} [DecidableEq V] (k : ℕ) (f : Fin k → V) :
    Finset (Sym2 V) :=
  Finset.univ.image fun i : Fin (k - 1) ↦ s(f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩)

private lemma mem_pathChainEdges {V : Type*} [DecidableEq V] {k : ℕ} {f : Fin k → V}
    {e : Sym2 V} : e ∈ pathChainEdges k f ↔
      ∃ i : Fin (k - 1), s(f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩) = e := by
  simp [pathChainEdges]

private lemma pathChainEdges_card {V : Type*} [DecidableEq V] {k : ℕ} {f : Fin k → V}
    (hinj : Function.Injective f) : (pathChainEdges k f).card = k - 1 := by
  rw [pathChainEdges, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i j h; dsimp only at h
  have h1 : f ⟨i.1, by omega⟩ ∈ s(f ⟨j.1, by omega⟩, f ⟨j.1 + 1, by omega⟩) := h ▸ by simp
  have h2 : f ⟨i.1 + 1, by omega⟩ ∈ s(f ⟨j.1, by omega⟩, f ⟨j.1 + 1, by omega⟩) := h ▸ by simp
  simp only [Sym2.mem_iff, hinj.eq_iff, Fin.ext_iff] at h1 h2; exact Fin.ext (by omega)

private lemma isConnectedEdgeDominatingSet_pathChainEdges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (f : Fin k → V)
    (hadj : ∀ i : Fin (k - 1), G.Adj (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩))
    (hdom : ∀ e ∈ G.edgeSet, ∃ j : Fin k, f j ∈ e) :
    IsConnectedEdgeDominatingSet G (pathChainEdges k f : Set (Sym2 V)) := by
  rw [isConnectedEdgeDominatingSet_iff]
  have hsub : (pathChainEdges k f : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rw [Finset.mem_coe, mem_pathChainEdges] at he
    obtain ⟨i, rfl⟩ := he; exact G.mem_edgeSet.mpr (hadj i)
  have hcov : ∀ j : Fin k, ∃ e ∈ (pathChainEdges k f : Set (Sym2 V)), f j ∈ e := fun j ↦ by
    by_cases hj : j.1 = k - 1
    · refine ⟨s(f ⟨k - 2, by omega⟩, f ⟨k - 1, by omega⟩), Finset.mem_coe.mpr
        (mem_pathChainEdges.mpr ⟨⟨k - 2, by omega⟩, by simp [show k - 2 + 1 = k - 1 by omega]⟩),
        by simp [show (⟨k - 1, by omega⟩ : Fin k) = j from Fin.ext hj.symm]⟩
    · exact ⟨s(f ⟨j.1, by omega⟩, f ⟨j.1 + 1, by omega⟩),
        Finset.mem_coe.mpr (mem_pathChainEdges.mpr ⟨⟨j.1, by omega⟩, rfl⟩), by simp⟩
  refine ⟨⟨hsub, fun e he ↦ ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := hdom e he; obtain ⟨e', he', hj'⟩ := hcov j; exact ⟨e', he', f j, hj, hj'⟩
  · have h0cov := hcov ⟨0, by omega⟩
    let Vsub := {v : V // ∃ e ∈ (pathChainEdges k f : Set (Sym2 V)), v ∈ e}
    have hne : Nonempty Vsub := ⟨⟨f ⟨0, by omega⟩, h0cov⟩⟩
    have hreach : ∀ (m : ℕ) (hm : m < k)
        (hmc : ∃ e ∈ (pathChainEdges k f : Set (Sym2 V)), f ⟨m, hm⟩ ∈ e),
        (edgeInducedGraph G (pathChainEdges k f : Set (Sym2 V))).Reachable
          ⟨f ⟨0, by omega⟩, h0cov⟩ ⟨f ⟨m, hm⟩, hmc⟩ := fun m ↦ by
      induction m with
      | zero => intro _ _; exact Reachable.refl _
      | succ j ih =>
        intro hm hmc; have hjc := hcov ⟨j, by omega⟩
        have hstep : (edgeInducedGraph G (pathChainEdges k f : Set (Sym2 V))).Adj
            ⟨f ⟨j, by omega⟩, hjc⟩ ⟨f ⟨j + 1, hm⟩, hmc⟩ := by
          rw [edgeInducedGraph_adj]
          exact ⟨Finset.mem_coe.mpr (mem_pathChainEdges.mpr ⟨⟨j, by omega⟩, rfl⟩),
            hadj ⟨j, by omega⟩⟩
        exact (ih (by omega) hjc).trans hstep.reachable
    refine Connected.mk fun u v ↦ ?_
    have hex_k : ∀ w : Vsub, ∃ j : Fin k, w.1 = f j := fun ⟨w, e, he, hwe⟩ ↦ by
      rw [Finset.mem_coe, mem_pathChainEdges] at he; obtain ⟨i, rfl⟩ := he
      rcases Sym2.mem_iff.mp hwe with h | h <;> [exact ⟨⟨i.1, by omega⟩, h⟩;
        exact ⟨⟨i.1 + 1, by omega⟩, h⟩]
    obtain ⟨ju, hju⟩ := hex_k u; obtain ⟨jv, hjv⟩ := hex_k v
    have hru : (edgeInducedGraph G (pathChainEdges k f : Set (Sym2 V))).Reachable
        ⟨f ⟨0, by omega⟩, h0cov⟩ u := (Subtype.ext hju.symm :
          (⟨f ⟨ju.1, ju.isLt⟩, hju ▸ u.2⟩ : Vsub) = u) ▸ hreach ju.1 ju.isLt (hju ▸ u.2)
    have hrv : (edgeInducedGraph G (pathChainEdges k f : Set (Sym2 V))).Reachable
        ⟨f ⟨0, by omega⟩, h0cov⟩ v := (Subtype.ext hjv.symm :
          (⟨f ⟨jv.1, jv.isLt⟩, hjv ▸ v.2⟩ : Vsub) = v) ▸ hreach jv.1 jv.isLt (hjv ▸ v.2)
    exact hru.symm.trans hrv

private lemma edgeSetGraph_degree_eq_max_iff {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card G.edgeSet) (S : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).degree S = (edgeSetGraph G).maxDegree ↔
      ∀ e : G.edgeSet, S.1 ≠ {e} → ∃ f ∈ S.1, G.lineGraph.Adj e f := by
  classical
  have : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
  have hmax : (edgeSetGraph G).maxDegree = 2 ^ Fintype.card G.edgeSet - 2 := by
    apply le_antisymm
    · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun T ↦ ?_
      rw [edgeSetGraph_degree_eq]; set N := lineNeighborFinset G T.1
      by_cases hfull : N.card < Fintype.card G.edgeSet
      · have h2 : 2 ≤ 2 ^ (Fintype.card G.edgeSet - N.card) := by
          rw [← pow_one 2]; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hNeq : N.card = Fintype.card G.edgeSet :=
          le_antisymm (by simpa using Finset.card_le_univ N) (Nat.le_of_not_lt hfull)
        have huniv : N = Finset.univ := Finset.eq_univ_of_card N (by simpa using hNeq)
        obtain ⟨e, heT⟩ := T.2
        have hnd : ¬ Disjoint T.1 N :=
          Finset.not_disjoint_iff.mpr ⟨e, heT, huniv ▸ Finset.mem_univ e⟩
        rw [show Fintype.card G.edgeSet - N.card = 0 by omega, pow_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]; omega
    · let U : NonemptySubset G.edgeSet := ⟨Finset.univ, Finset.univ_nonempty⟩
      have huniv : lineNeighborFinset G U.1 = Finset.univ := by
        ext e; simp only [Finset.mem_univ, iff_true, mem_lineNeighborFinset]
        obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn
          (by rw [Nat.card_eq_fintype_card]; exact hcard) e
        exact ⟨f, Finset.mem_univ _, hadj.symm⟩
      have hU : (edgeSetGraph G).degree U = 2 ^ Fintype.card G.edgeSet - 2 := by
        rw [edgeSetGraph_degree_eq, huniv, Finset.card_univ, Nat.sub_self, pow_zero]
        obtain ⟨e, he⟩ := U.2
        have hnd : ¬ Disjoint U.1 Finset.univ :=
          Finset.not_disjoint_iff.mpr ⟨e, he, Finset.mem_univ e⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]; omega
      exact hU ▸ (edgeSetGraph G).degree_le_maxDegree U
  rw [hmax, edgeSetGraph_degree_eq]
  set N := lineNeighborFinset G S.1; set m := Fintype.card G.edgeSet
  have hm2 : 4 ≤ 2 ^ m := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) hcard
  constructor
  · intro hdeg e hne
    have hpow : 2 ^ (m - N.card) + (if Disjoint S.1 N then 0 else 1) = 2 := by
      have hle1 : 1 ≤ 2 ^ (m - N.card) := Nat.one_le_two_pow; omega
    by_contra hnot
    have he_notin : e ∉ N := by
      rw [mem_lineNeighborFinset]; rintro ⟨f, hf, hadj⟩; exact hnot ⟨f, hf, hadj.symm⟩
    have hN_lt : N.card < m := by
      have hle := Finset.card_le_card (fun x hx ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ he_notin (heq ▸ hx), Finset.mem_univ _⟩ :
        N ⊆ Finset.univ.erase e)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle; omega
    have h2 : 2 ≤ 2 ^ (m - N.card) := by
      rw [← pow_one 2]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hm_sub : m - N.card = 1 := by
      by_contra hne1
      have h4 : 4 ≤ 2 ^ (m - N.card) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdisj : Disjoint S.1 N := by
      by_contra hnd; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)] at hpow; omega
    have hNc : (Finset.univ \ N).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hNc
    have he_y : e = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_sdiff.mpr ⟨by simp, he_notin⟩)
    have hSsub : S.1 ⊆ {e} := fun x hx ↦ by
      rw [he_y, ← hy]; exact Finset.mem_sdiff.mpr ⟨by simp, Finset.disjoint_left.mp hdisj hx⟩
    exact hne (Finset.eq_of_subset_of_card_le hSsub
      (by rw [Finset.card_singleton]; exact Finset.one_le_card.mpr S.2))
  · intro hall
    by_cases hN : N = Finset.univ
    · obtain ⟨e, he⟩ := S.2
      have hnd : ¬ Disjoint S.1 N := Finset.not_disjoint_iff.mpr ⟨e, he, hN ▸ Finset.mem_univ e⟩
      rw [show N.card = m by rw [hN, Finset.card_univ], Nat.sub_self, pow_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]; omega
    · obtain ⟨e, heN⟩ : ∃ e : G.edgeSet, e ∉ N := by
        by_contra h; push Not at h; exact hN (Finset.eq_univ_iff_forall.mpr h)
      have hSe : S.1 = {e} := by
        by_contra hne; obtain ⟨f, hf, hadj⟩ := hall e hne
        exact heN ((mem_lineNeighborFinset G S.1 e).mpr ⟨f, hf, hadj.symm⟩)
      have hNe : N = Finset.univ.erase e := by
        ext f; rw [Finset.mem_erase, mem_lineNeighborFinset]; constructor
        · rintro ⟨g, hg, hadj⟩; rw [hSe, Finset.mem_singleton] at hg; subst hg
          exact ⟨hadj.ne.symm, Finset.mem_univ _⟩
        · rintro ⟨hfe, _⟩
          obtain ⟨g, hg, hadj⟩ :=
            hall f (fun h ↦ hfe (Finset.singleton_injective (h.symm.trans hSe)))
          exact ⟨g, hg, hadj.symm⟩
      have hdisj : Disjoint S.1 N := by
        rw [hSe, hNe, Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
      rw [show N.card = m - 1 by rw [hNe, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ], show m - (m - 1) = 1 by omega, pow_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h)]; omega

private lemma cedNumber_eq_one_of_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : G.edgeSet.Nonempty) (e : Sym2 V)
    (hced : IsConnectedEdgeDominatingSet G (({e} : Finset (Sym2 V)) : Set (Sym2 V))) :
    cedNumber G = 1 := by
  have hle : cedNumber G ≤ 1 := by simpa using cedNumber_le_of_isConnectedEdgeDominatingSet hced
  obtain ⟨X, hX, hcard⟩ := exists_isConnectedEdgeDominatingSet_card_eq_cedNumber hconn hne
  have hge : 1 ≤ cedNumber G :=
    hcard ▸ Finset.one_le_card.mpr (by simpa [Finset.coe_nonempty] using hX.nonempty)
  omega

end SharedCEDUtilities

section PathGraphs

/-- The canonical minimum connected edge dominating finset `{s(1,2), ..., s(n-3, n-2)}` of
`pathGraph n` for `4 ≤ n` (empty for `n ≤ 3`). -/
def pathMinCEDFinset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun k : Fin (n - 3) ↦ s(⟨k.1 + 1, by omega⟩, ⟨k.1 + 2, by omega⟩)

/-- Definitional expansion of `pathMinCEDFinset`. -/
theorem pathMinCEDFinset_def (n : ℕ) :
    pathMinCEDFinset n =
      Finset.univ.image fun k : Fin (n - 3) ↦ s(⟨k.1 + 1, by omega⟩, ⟨k.1 + 2, by omega⟩) := by
  unfold pathMinCEDFinset; rfl

/-- Membership characterization for `pathMinCEDFinset`. -/
@[simp]
theorem mem_pathMinCEDFinset (n : ℕ) (e : Sym2 (Fin n)) :
    e ∈ pathMinCEDFinset n ↔
      ∃ k : Fin (n - 3), s(⟨k.1 + 1, by omega⟩, ⟨k.1 + 2, by omega⟩) = e := by
  rw [pathMinCEDFinset_def]; simp

/-- The cardinality of `pathMinCEDFinset n` is `n - 3`. -/
theorem pathMinCEDFinset_card (n : ℕ) : (pathMinCEDFinset n).card = n - 3 := by
  rw [pathMinCEDFinset_def, Finset.card_image_of_injective _ ?_,
    Finset.card_univ, Fintype.card_fin]
  intro i j h; dsimp only at h
  have h1 : (⟨i.1 + 1, by omega⟩ : Fin n) ∈
      s((⟨j.1 + 1, by omega⟩ : Fin n), ⟨j.1 + 2, by omega⟩) := h ▸ by simp
  have h2 : (⟨i.1 + 2, by omega⟩ : Fin n) ∈
      s((⟨j.1 + 1, by omega⟩ : Fin n), ⟨j.1 + 2, by omega⟩) := h ▸ by simp
  simp only [Sym2.mem_iff, Fin.ext_iff] at h1 h2; exact Fin.ext (by omega)

/-- For `4 ≤ n`, `pathMinCEDFinset n` is a connected edge dominating set of `pathGraph n`. -/
theorem isConnectedEdgeDominatingSet_pathMinCEDFinset {n : ℕ} (hn : 4 ≤ n) :
    IsConnectedEdgeDominatingSet (pathGraph n) (pathMinCEDFinset n : Set (Sym2 (Fin n))) := by
  let f : Fin (n - 2) → Fin n := fun j ↦ ⟨j.1 + 1, by omega⟩
  have heq : pathMinCEDFinset n = pathChainEdges (n - 2) f := by
    ext e; rw [mem_pathMinCEDFinset, mem_pathChainEdges]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i.1, by omega⟩, hi⟩⟩
  rw [heq]; refine isConnectedEdgeDominatingSet_pathChainEdges (by omega) f
    (fun i ↦ by simp [f, pathGraph_adj]) (fun e he ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
  have hab : (pathGraph n).Adj a b := he; rw [pathGraph_adj] at hab
  by_cases ha : 1 ≤ a.1 ∧ a.1 ≤ n - 2
  · exact ⟨⟨a.1 - 1, by omega⟩, by simp [f, show a.1 - 1 + 1 = a.1 by omega]⟩
  · exact ⟨⟨b.1 - 1, by omega⟩, by simp [f, show b.1 - 1 + 1 = b.1 by omega]⟩

private lemma walk_pathGraph_exists_step_of_le {n : ℕ} {X : Set (Sym2 (Fin n))}
    {u v : {w : Fin n // ∃ e ∈ X, w ∈ e}} (p : (edgeInducedGraph (pathGraph n) X).Walk u v)
    (i : ℕ) (hi : i + 1 < n) (hiu : u.1.1 ≤ i) (hiv : i + 1 ≤ v.1.1) :
    s(⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ X := by
  revert hiu hiv; induction p with
  | nil => intro hiu hiv; omega
  | @cons a b _ hab _ ih =>
    intro hiu hiv; rw [edgeInducedGraph_adj, pathGraph_adj] at hab
    by_cases hbi : b.1.1 ≤ i
    · exact ih hbi hiv
    · have hlt : a.1.1 + 1 = b.1.1 := by rcases hab.2 with h | h <;> omega
      have ha_val : a.1.1 = i := by omega
      have hb_val : b.1.1 = i + 1 := by omega
      rw [← (Fin.ext ha_val : a.1 = ⟨i, by omega⟩),
        ← (Fin.ext hb_val : b.1 = ⟨i + 1, hi⟩)]
      exact hab.1

/-- Every connected edge dominating finset of `pathGraph n` (`4 ≤ n`) contains
`pathMinCEDFinset n`. -/
theorem pathMinCEDFinset_subset_of_isConnectedEdgeDominatingSet {n : ℕ} (hn : 4 ≤ n)
    {X : Finset (Sym2 (Fin n))}
    (hX : IsConnectedEdgeDominatingSet (pathGraph n) (X : Set (Sym2 (Fin n)))) :
    pathMinCEDFinset n ⊆ X := by
  obtain ⟨hdom, hconn⟩ := (isConnectedEdgeDominatingSet_iff _ _).mp hX
  obtain ⟨e₁, he₁, w₁, hw11, hw12⟩ := hdom.2 _ ((pathGraph n).mem_edgeSet.mpr
    (by simp [pathGraph_adj] : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩))
  obtain ⟨e₂, he₂, w₂, hw21, hw22⟩ := hdom.2 _ ((pathGraph n).mem_edgeSet.mpr
    (by simp [pathGraph_adj]; omega : (pathGraph n).Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩))
  have hu : w₁.1 ≤ 1 := by rcases Sym2.mem_iff.mp hw11 with rfl | rfl <;> simp
  have hv : n - 2 ≤ w₂.1 := by
    rcases Sym2.mem_iff.mp hw21 with rfl | rfl <;> [simp; (simp; omega)]
  obtain ⟨p⟩ := hconn ⟨w₁, e₁, he₁, hw12⟩ ⟨w₂, e₂, he₂, hw22⟩
  intro e he; rw [mem_pathMinCEDFinset] at he; obtain ⟨k, rfl⟩ := he; have hk := k.isLt
  exact walk_pathGraph_exists_step_of_le p (k.1 + 1) (by omega)
    (by dsimp; omega) (by dsimp; omega)

/-- Uniqueness of the minimum CED finset for `pathGraph n` when `4 ≤ n`. -/
theorem eq_pathMinCEDFinset_of_isConnectedEdgeDominatingSet {n : ℕ} (hn : 4 ≤ n)
    {X : Finset (Sym2 (Fin n))}
    (hX : IsConnectedEdgeDominatingSet (pathGraph n) (X : Set (Sym2 (Fin n))))
    (hcard : X.card ≤ n - 3) : X = pathMinCEDFinset n := by
  have hsub := pathMinCEDFinset_subset_of_isConnectedEdgeDominatingSet hn hX
  rw [← pathMinCEDFinset_card n] at hcard; exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- For `4 ≤ n`, `cedNumber (pathGraph n) = n - 3`. -/
theorem cedNumber_pathGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    cedNumber (pathGraph n) = n - 3 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hne : (pathGraph n).edgeSet.Nonempty :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pathGraph_adj]⟩
  have hle : cedNumber (pathGraph n) ≤ n - 3 := (cedNumber_le_of_isConnectedEdgeDominatingSet
    (isConnectedEdgeDominatingSet_pathMinCEDFinset hn)).trans (pathMinCEDFinset_card n).le
  obtain ⟨X, hX, hcard⟩ := exists_isConnectedEdgeDominatingSet_card_eq_cedNumber hconn hne
  have hge : n - 3 ≤ cedNumber (pathGraph n) := by
    calc n - 3 = (pathMinCEDFinset n).card := (pathMinCEDFinset_card n).symm
      _ ≤ X.card :=
          Finset.card_le_card (pathMinCEDFinset_subset_of_isConnectedEdgeDominatingSet hn hX)
      _ = cedNumber (pathGraph n) := hcard
  omega

/-- For `4 ≤ n`, `cedIndex (pathGraph n) = 1`. -/
theorem cedIndex_pathGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) : cedIndex (pathGraph n) = 1 := by
  classical
  rw [cedIndex_eq_card_filter, cedNumber_pathGraph_of_four_le hn]
  have hsub := ((isConnectedEdgeDominatingSet_iff _ _).mp
    (isConnectedEdgeDominatingSet_pathMinCEDFinset hn)).1.1
  have huniq : ((pathGraph n).edgeFinset.powerset.filter fun X : Finset (Sym2 (Fin n)) ↦
      IsConnectedEdgeDominatingSet (pathGraph n) (X : Set (Sym2 (Fin n))) ∧ X.card = n - 3) =
      {pathMinCEDFinset n} := by
    ext X; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun ⟨_, hX, hcard⟩ ↦
        eq_pathMinCEDFinset_of_isConnectedEdgeDominatingSet hn hX hcard.le,
      fun hX ↦ hX ▸ ⟨fun e he ↦ (pathGraph n).mem_edgeFinset.mpr (hsub he),
        isConnectedEdgeDominatingSet_pathMinCEDFinset hn, pathMinCEDFinset_card n⟩⟩
  rw [huniq, Finset.card_singleton]

private lemma isConnectedEdgeDominatingSet_pathGraph_two :
    IsConnectedEdgeDominatingSet (pathGraph 2)
      (({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2))) : Set (Sym2 (Fin 2))) := by
  have heq : ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2))) = pathChainEdges 2 id := by
    ext e; simp only [Finset.mem_singleton, mem_pathChainEdges, id_eq]
    exact ⟨fun h ↦ ⟨0, h.symm⟩,
      fun ⟨i, hi⟩ ↦ by rw [(Fin.ext (by omega) : i = 0)] at hi; exact hi.symm⟩
  rw [heq]; refine isConnectedEdgeDominatingSet_pathChainEdges (by decide) id
    (fun _ ↦ by simp [pathGraph_adj]) (fun e he ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
  have hab : (pathGraph 2).Adj a b := he; rw [pathGraph_adj] at hab
  exact ⟨0, by simp [Sym2.mem_iff, Fin.ext_iff]; omega⟩

/-- `cedNumber (pathGraph 2) = 1`. -/
theorem cedNumber_pathGraph_two : cedNumber (pathGraph 2) = 1 :=
  cedNumber_eq_one_of_singleton (connected_pathGraph.mpr (by decide))
    ⟨s(0, 1), by simp [pathGraph_adj]⟩ _ isConnectedEdgeDominatingSet_pathGraph_two

/-- `cedIndex (pathGraph 2) = 1`. -/
theorem cedIndex_pathGraph_two : cedIndex (pathGraph 2) = 1 := by
  classical
  rw [cedIndex_eq_card_filter, cedNumber_pathGraph_two]
  have hun : ((pathGraph 2).edgeFinset.powerset.filter fun X : Finset (Sym2 (Fin 2)) ↦
      IsConnectedEdgeDominatingSet (pathGraph 2) (X : Set (Sym2 (Fin 2))) ∧ X.card = 1) =
      {({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2)))} := by
    ext X; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hcard⟩; obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      have he := (pathGraph 2).mem_edgeFinset.mp (hsub (Finset.mem_singleton_self e))
      induction e using Sym2.ind with | _ a b =>
      have hab : (pathGraph 2).Adj a b := he; rw [pathGraph_adj] at hab
      rcases hab with h | h
      · have : a = 0 := Fin.ext (by omega); have : b = 1 := Fin.ext (by omega); simp [*]
      · have : b = 0 := Fin.ext (by omega); have : a = 1 := Fin.ext (by omega)
        simp [*, Sym2.eq_swap]
    · rintro rfl
      exact ⟨fun e he ↦ by simp only [Finset.mem_singleton] at he; subst he; simp [pathGraph_adj],
        isConnectedEdgeDominatingSet_pathGraph_two, by simp⟩
  rw [hun, Finset.card_singleton]

private lemma isConnectedEdgeDominatingSet_pathGraph_three_singleton (i : Fin 2) :
    IsConnectedEdgeDominatingSet (pathGraph 3)
      (({s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)} : Finset (Sym2 (Fin 3))) :
        Set (Sym2 (Fin 3))) := by
  let f : Fin 2 → Fin 3 := fun j ↦ ⟨i.1 + j.1, by omega⟩
  have heq : ({s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)} : Finset (Sym2 (Fin 3))) =
      pathChainEdges 2 f := by
    ext e; simp only [Finset.mem_singleton, mem_pathChainEdges, f]
    exact ⟨fun h ↦ ⟨0, h.symm⟩,
      fun ⟨j, hj⟩ ↦ by rw [(Fin.ext (by omega) : j = 0)] at hj; exact hj.symm⟩
  rw [heq]; refine isConnectedEdgeDominatingSet_pathChainEdges (by decide) f
    (fun _ ↦ by simp [f, pathGraph_adj]) (fun e he ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
  have hab : (pathGraph 3).Adj a b := he; rw [pathGraph_adj] at hab
  exact ⟨⟨1 - i.1, by omega⟩, by simp [f, Sym2.mem_iff, Fin.ext_iff]; omega⟩

/-- `cedNumber (pathGraph 3) = 1`. -/
theorem cedNumber_pathGraph_three : cedNumber (pathGraph 3) = 1 :=
  cedNumber_eq_one_of_singleton (connected_pathGraph.mpr (by decide))
    ⟨s(0, 1), by simp [pathGraph_adj]⟩ _
    (isConnectedEdgeDominatingSet_pathGraph_three_singleton 0)

/-- Counterexample at `n = 3`: `cedIndex (pathGraph 3) = 2`. -/
theorem cedIndex_pathGraph_three : cedIndex (pathGraph 3) = 2 := by
  classical
  rw [cedIndex_eq_card_filter, cedNumber_pathGraph_three]
  let X0 : Finset (Sym2 (Fin 3)) := {s(0, 1)}; let X1 : Finset (Sym2 (Fin 3)) := {s(1, 2)}
  have hne : X0 ≠ X1 := fun h ↦ by
    have hm : s((0 : Fin 3), 1) ∈ X1 := h ▸ by simp [X0]
    simp [X1, Fin.ext_iff] at hm
  have hun : ((pathGraph 3).edgeFinset.powerset.filter fun X : Finset (Sym2 (Fin 3)) ↦
      IsConnectedEdgeDominatingSet (pathGraph 3) (X : Set (Sym2 (Fin 3))) ∧ X.card = 1) =
      {X0, X1} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _, hcard⟩; obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
      have he := (pathGraph 3).mem_edgeFinset.mp (hsub (Finset.mem_singleton_self e))
      induction e using Sym2.ind with | _ a b =>
      have hab : (pathGraph 3).Adj a b := he; rw [pathGraph_adj] at hab
      rcases hab with h | h
      · by_cases ha0 : a.1 = 0
        · left; have : a = 0 := Fin.ext ha0; have : b = 1 := Fin.ext (by omega); simp [X0, *]
        · right; have : a = 1 := Fin.ext (by omega); have : b = 2 := Fin.ext (by omega)
          simp [X1, *]
      · by_cases hb0 : b.1 = 0
        · left; have : b = 0 := Fin.ext hb0; have : a = 1 := Fin.ext (by omega)
          simp [X0, *, Sym2.eq_swap]
        · right; have : b = 1 := Fin.ext (by omega); have : a = 2 := Fin.ext (by omega)
          simp [X1, *, Sym2.eq_swap]
    · rintro (rfl | rfl)
      · exact ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; simp [pathGraph_adj],
          isConnectedEdgeDominatingSet_pathGraph_three_singleton 0, Finset.card_singleton _⟩
      · exact ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; simp [pathGraph_adj],
          isConnectedEdgeDominatingSet_pathGraph_three_singleton 1, Finset.card_singleton _⟩
  rw [hun, Finset.card_pair hne]

/-- Counterexample assertion `cedIndex (pathGraph 3) ≠ 1`. -/
theorem cedIndex_pathGraph_three_ne_one : cedIndex (pathGraph 3) ≠ 1 := by
  rw [cedIndex_pathGraph_three]; decide

/-- Characterization for `2 ≤ n`: `cedIndex (pathGraph n) = 1 ↔ n = 2 ∨ 4 ≤ n`. -/
theorem cedIndex_pathGraph_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    cedIndex (pathGraph n) = 1 ↔ n = 2 ∨ 4 ≤ n :=
  ⟨fun h ↦ by by_contra hnot; have hn3 : n = 3 := by omega
              subst hn3; exact cedIndex_pathGraph_three_ne_one h,
   fun h ↦ h.elim (fun h2 ↦ h2 ▸ cedIndex_pathGraph_two) cedIndex_pathGraph_of_four_le⟩

private noncomputable def pathEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (pathGraph n).edgeSet where
  toFun i := ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), by simp [pathGraph_adj]⟩
  invFun e := ⟨Sym2.lift ⟨fun a b ↦ min a.1 b.1, fun a b ↦ min_comm a.1 b.1⟩ e.1, by
    rcases e with ⟨e_val, he⟩; induction e_val using Sym2.ind with | _ a b =>
    have hadj : (pathGraph n).Adj a b := he; rw [pathGraph_adj] at hadj
    simp only [Sym2.lift_mk]; omega⟩
  left_inv i := by ext; simp
  right_inv e := Subtype.ext <| by
    rcases e with ⟨e_val, he⟩; induction e_val using Sym2.ind with | _ a b =>
    have hadj : (pathGraph n).Adj a b := he; rw [pathGraph_adj] at hadj; rcases hadj with h | h
    · simp only [Sym2.lift_mk, Nat.min_eq_left (by omega : a.1 ≤ b.1)]; congr 1; exact Fin.ext h
    · simp only [Sym2.lift_mk, Nat.min_eq_right (by omega : b.1 ≤ a.1)]
      rw [Sym2.eq_swap]; congr 1; exact Fin.ext h

private lemma pathEdgeEquiv_lineGraph_adj_iff (n : ℕ) (i j : Fin (n - 1)) :
    (pathGraph n).lineGraph.Adj (pathEdgeEquiv n i) (pathEdgeEquiv n j) ↔
      (pathGraph (n - 1)).Adj i j := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, pathGraph_adj]; constructor
  · rintro ⟨hne, v, hv1, hv2⟩; have hij : i ≠ j := fun h ↦ hne (congrArg (pathEdgeEquiv n) h)
    simp only [pathEdgeEquiv, Equiv.coe_fn_mk, Sym2.mem_iff, Fin.ext_iff] at hv1 hv2; omega
  · intro hij; refine ⟨fun h ↦ by have := (pathEdgeEquiv n).injective h; omega, ?_⟩
    rcases hij with h | h
    · exact ⟨⟨i.1 + 1, by omega⟩, by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff],
        by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff]; omega⟩
    · exact ⟨⟨j.1 + 1, by omega⟩, by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff]; omega,
        by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff]⟩

private lemma maxDegCount_pathGraph_eq_card_filter {n : ℕ} (hn : 3 ≤ n) :
    maxDegCount (pathGraph n) = ((Finset.univ : Finset (Finset (Fin (n - 1)))).filter
      fun T ↦ T.Nonempty ∧ ∀ j : Fin (n - 1), T ≠ {j} →
        ∃ i ∈ T, (pathGraph (n - 1)).Adj i j).card := by
  classical
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hcard : Fintype.card (pathGraph n).edgeSet = n - 1 := by
    rw [Fintype.card_congr (pathEdgeEquiv n).symm, Fintype.card_fin]
  have h2 : 2 ≤ Fintype.card (pathGraph n).edgeSet := by omega
  rw [maxDegCount_def]; simp_rw [edgeSetGraph_degree_eq_max_iff (pathGraph n) hconn h2]
  refine Finset.card_bij (fun S _ ↦ S.1.map (pathEdgeEquiv n).symm.toEmbedding)
    (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext
      (Finset.map_injective (f := (pathEdgeEquiv n).symm.toEmbedding) h)) (fun T hT ↦ ?_)
  · have hS' := (Finset.mem_filter.mp hS).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨S.2.map, fun j hj ↦ ?_⟩
    obtain ⟨f, hfS, hadj⟩ := hS' (pathEdgeEquiv n j)
      (fun heq ↦ hj (by rw [heq, Finset.map_singleton]; simp))
    obtain ⟨i, rfl⟩ := (pathEdgeEquiv n).surjective f
    exact ⟨i, Finset.mem_map.mpr ⟨pathEdgeEquiv n i, hfS, by simp⟩,
      (pathEdgeEquiv_lineGraph_adj_iff n i j).mp hadj.symm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨⟨T.map (pathEdgeEquiv n).toEmbedding, hT.1.map⟩, ?_, by ext i; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he; obtain ⟨j, rfl⟩ := (pathEdgeEquiv n).surjective e
    obtain ⟨i, hiT, hadj⟩ := hT.2 j (fun h ↦ he (by simp [h]))
    exact ⟨pathEdgeEquiv n i, Finset.mem_map.mpr ⟨i, hiT, rfl⟩,
      (pathEdgeEquiv_lineGraph_adj_iff n j i).mpr hadj.symm⟩

/-- `maxDegCount (pathGraph 4) = 4`. -/
theorem maxDegCount_pathGraph_four : maxDegCount (pathGraph 4) = 4 := by
  rw [maxDegCount_pathGraph_eq_card_filter (by decide)]; decide

/-- `maxDegCount (pathGraph 3) = 3`. -/
theorem maxDegCount_pathGraph_three : maxDegCount (pathGraph 3) = 3 := by
  rw [maxDegCount_pathGraph_eq_card_filter (by decide)]; decide

/-- Counterexample assertion: `maxDegCount (pathGraph 3) ≠ 4`. -/
theorem maxDegCount_pathGraph_three_ne_four : maxDegCount (pathGraph 3) ≠ 4 := by
  rw [maxDegCount_pathGraph_three]; decide

/-- Lower bound `5 ≤ maxDegCount (pathGraph 6)` (exhibiting `{s(0,1), s(1,2), s(3,4), s(4,5)}`
in addition to the four connected edge dominating sets). -/
theorem five_le_maxDegCount_pathGraph_six : 5 ≤ maxDegCount (pathGraph 6) := by
  rw [maxDegCount_pathGraph_eq_card_filter (by decide)]
  let Ts : Finset (Finset (Fin 5)) :=
    {{1, 2, 3}, {0, 1, 2, 3}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}, {0, 1, 3, 4}}
  exact le_trans (by decide : 5 ≤ Ts.card) (Finset.card_le_card (by decide : Ts ⊆
    (Finset.univ : Finset (Finset (Fin 5))).filter
      fun T ↦ T.Nonempty ∧ ∀ j : Fin 5, T ≠ {j} → ∃ i ∈ T, (pathGraph 5).Adj i j))

end PathGraphs

section CycleGraphs

private lemma fin_neg_one_val (n : ℕ) [NeZero n] (hn : 2 ≤ n) : ((-1 : Fin n)).val = n - 1 := by
  rw [Fin.val_neg, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · have := congrArg Fin.val h
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  · omega

private lemma fin_neg_two_val (n : ℕ) [NeZero n] (hn : 3 ≤ n) : ((-2 : Fin n)).val = n - 2 := by
  have h2 : ((2 : Fin n) : ℕ) = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_neg, h2]; split_ifs with h
  · have := congrArg Fin.val h; rw [h2, Fin.val_zero] at this; omega
  · omega

private lemma fin_one_add_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) + 1 = 2 := Fin.ext (by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  change (1 + 1) % n = 2 % n; rw [Nat.mod_eq_of_lt (by omega : 2 < n)])

private lemma cycleGraph_edgeFinset_card (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (cycleGraph n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma cycleGraph_walk_covers_interval {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n)
    {X : Set (Sym2 (Fin n))} (hu_out : ¬ ∃ e ∈ X, u ∈ e)
    {a b : {v : Fin n // ∃ e ∈ X, v ∈ e}} (p : (edgeInducedGraph (cycleGraph n) X).Walk a b)
    (k : ℕ) (ha : (a.1 - (u + 1)).val ≤ k) (hb : k ≤ (b.1 - (u + 1)).val) :
    ∃ v : Fin n, (v - (u + 1)).val = k ∧ ∃ e ∈ X, v ∈ e := by
  have hlt_bound : ∀ w : {v : Fin n // ∃ e ∈ X, v ∈ e}, (w.1 - (u + 1)).val ≤ n - 2 := fun w ↦ by
    have hwne : w.1 - (u + 1) ≠ u - (u + 1) :=
      fun h ↦ hu_out ((by simpa using congrArg (· + (u + 1)) h : w.1 = u) ▸ w.2)
    have huval : (u - (u + 1) : Fin n).val = n - 1 := by
      rw [show u - (u + 1) = (-1 : Fin n) by abel]; exact fin_neg_one_val n (by omega)
    have hlt := (w.1 - (u + 1)).isLt
    have hne : (w.1 - (u + 1)).val ≠ n - 1 := fun h ↦ hwne (Fin.ext (h.trans huval.symm))
    omega
  revert ha hb; induction p with
  | nil => rename_i w; intro ha hb; exact ⟨w.1, by omega, w.2⟩
  | @cons x y _ hxy _ ih =>
    intro ha hb; rw [edgeInducedGraph_adj] at hxy
    have hx_lt := hlt_bound x; have hy_lt := hlt_bound y
    have hadj_step : (y.1 - (u + 1)).val = (x.1 - (u + 1)).val + 1 ∨
        (x.1 - (u + 1)).val = (y.1 - (u + 1)).val + 1 := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy.2 with h1 | h1
      · left; rw [show y.1 - (u + 1) = (x.1 - (u + 1)) + 1 by rw [h1]; abel, Fin.val_add,
          Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
      · right; rw [show x.1 - (u + 1) = (y.1 - (u + 1)) + 1 by rw [h1]; abel, Fin.val_add,
          Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
    by_cases hk_x : k = (x.1 - (u + 1)).val
    · exact ⟨x.1, hk_x.symm, x.2⟩
    · exact ih (by omega) hb

private lemma cycleGraph_ced_at_most_one_uncovered {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {X : Set (Sym2 (Fin n))} (hX : IsConnectedEdgeDominatingSet (cycleGraph n) X)
    {u v : Fin n} (hu : ¬ ∃ e ∈ X, u ∈ e) (hv : ¬ ∃ e ∈ X, v ∈ e) : u = v := by
  by_contra huv; obtain ⟨hdom, hconn⟩ := (isConnectedEdgeDominatingSet_iff _ _).mp hX
  have hadj_l : (cycleGraph n).Adj u (u - 1) := by
    simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hn (u - 1)).symm
  let a₀ : {w : Fin n // ∃ e ∈ X, w ∈ e} :=
    ⟨u + 1, mem_covered_of_adj_not_mem hdom (TauCeti.cycleGraph_adj_add_one hn u) hu⟩
  let b₀ : {w : Fin n // ∃ e ∈ X, w ∈ e} := ⟨u - 1, mem_covered_of_adj_not_mem hdom hadj_l hu⟩
  obtain ⟨p⟩ := hconn a₀ b₀
  have hum1_val : (b₀.1 - (u + 1) : Fin n).val = n - 2 := by
    have h2 : (u - 1) - (u + 1) = -(1 + 1 : Fin n) := by abel
    rw [fin_one_add_one n hn] at h2; change ((u - 1) - (u + 1) : Fin n).val = n - 2
    rw [h2]; exact fin_neg_two_val n hn
  have hv_val : (v - (u + 1)).val ≤ n - 2 := by
    have hvne : v - (u + 1) ≠ u - (u + 1) :=
      fun h ↦ huv (by simpa using congrArg (· + (u + 1)) h.symm)
    have hu_val : (u - (u + 1) : Fin n).val = n - 1 := by
      rw [show u - (u + 1) = (-1 : Fin n) by abel]; exact fin_neg_one_val n (by omega)
    have hlt := (v - (u + 1)).isLt
    have hvalne : (v - (u + 1)).val ≠ n - 1 := fun h ↦ hvne (Fin.ext (h.trans hu_val.symm))
    omega
  have ha₀ : (a₀.1 - (u + 1)).val ≤ (v - (u + 1)).val := by dsimp [a₀]; simp
  obtain ⟨w, hw_eq, hw_cov⟩ :=
    cycleGraph_walk_covers_interval hn u hu p (v - (u + 1)).val ha₀ (by omega)
  exact hv ((by simpa using congrArg (· + (u + 1)) (Fin.ext hw_eq) : w = v) ▸ hw_cov)

private noncomputable def cycleMinCEDFinset (n : ℕ) [NeZero n] (i : Fin n) :
    Finset (Sym2 (Fin n)) := (cycleGraph n).edgeFinset \ {s(i, i + 1), s(i + 1, i + 2)}

private lemma not_mem_covered_cycleMinCEDFinset {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    ¬ ∃ e ∈ (cycleMinCEDFinset n i : Set (Sym2 (Fin n))), i + ⟨1, by omega⟩ ∈ e := by
  rintro ⟨e, he, hi1⟩
  rw [Finset.mem_coe, cycleMinCEDFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
  have hi1' : i + 1 ∈ e := (Fin.ext (by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]) : (⟨1, by omega⟩ : Fin n) = 1) ▸ hi1
  induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hi1' with h | h <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he.1 with hc | hc
  · have ha : a = i + 1 := h.symm; have hb : b = a + 1 := hc; subst ha hb
    rw [add_assoc, fin_one_add_one n hn] at he; exact he.2 (by simp)
  · have ha : a = i + 1 := h.symm; have hb : b = i := add_right_cancel (ha ▸ hc).symm
    subst ha hb; exact he.2 (by simp [Sym2.eq_swap])
  · have hb : b = i + 1 := h.symm; have ha : a = i := add_right_cancel (hb ▸ hc).symm
    subst ha hb; exact he.2 (by simp)
  · have hb : b = i + 1 := h.symm; have ha : a = b + 1 := hc; subst ha hb
    rw [add_assoc, fin_one_add_one n hn] at he; exact he.2 (by simp [Sym2.eq_swap])

private lemma cycleMinCEDFinset_card {n : ℕ} [NeZero n] (hn : 4 ≤ n) (i : Fin n) :
    (cycleMinCEDFinset n i).card = n - 2 := by
  classical
  have h1 : s(i, i + 1) ∈ (cycleGraph n).edgeFinset :=
    (cycleGraph n).mem_edgeFinset.mpr (TauCeti.cycleGraph_adj_add_one (m := n) (by omega) i)
  have h2 : s(i + 1, i + 2) ∈ (cycleGraph n).edgeFinset := (cycleGraph n).mem_edgeFinset.mpr
    (by rw [← fin_one_add_one n (by omega), ← add_assoc]
        exact TauCeti.cycleGraph_adj_add_one (m := n) (by omega) (i + 1))
  have hne : s(i, i + 1) ≠ s(i + 1, i + 2) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ by simp : i ∈ s(i + 1, i + 2)) with h' | h'
    · have hv := congrArg Fin.val (by simpa using sub_eq_zero.mpr h'.symm : (1 : Fin n) = 0)
      rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv; omega
    · have hv := congrArg Fin.val (by simpa using sub_eq_zero.mpr h'.symm : (2 : Fin n) = 0)
      have h2v : ((2 : Fin n) : ℕ) = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
      rw [h2v, Fin.val_zero] at hv; omega
  have hsub : {s(i, i + 1), s(i + 1, i + 2)} ⊆ (cycleGraph n).edgeFinset := fun e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  rw [cycleMinCEDFinset, Finset.card_sdiff_of_subset hsub,
    cycleGraph_edgeFinset_card n (by omega), Finset.card_pair hne]

private lemma isConnectedEdgeDominatingSet_cycleMinCEDFinset {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (i : Fin n) :
    IsConnectedEdgeDominatingSet (cycleGraph n)
      ((cycleMinCEDFinset n i) : Set (Sym2 (Fin n))) := by
  classical
  let f : Fin (n - 1) → Fin n := fun k ↦ (i + 2) + ⟨k.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have h1 := congrArg (fun x : Fin n ↦ (x - (i + 2)).1) h
    simp only [f, add_sub_cancel_left, Fin.val_mk] at h1; exact Fin.ext h1
  have hadd : ∀ k : Fin (n - 2), f ⟨k.1 + 1, by omega⟩ = f ⟨k.1, by omega⟩ + 1 := fun k ↦ by
    have hk := k.isLt
    have h1 : (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨k.1, by omega⟩ + 1 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : k.1 + 1 < n)])
    simp only [f, h1, add_assoc]
  have hsub_chain : pathChainEdges (n - 1) f ⊆ cycleMinCEDFinset n i := by
    intro e he; rw [mem_pathChainEdges] at he; obtain ⟨k, rfl⟩ := he
    rw [cycleMinCEDFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    refine ⟨hadd ⟨k.1, by omega⟩ ▸ TauCeti.cycleGraph_adj_add_one (m := n) (by omega) _, ?_⟩
    have hnot : ∀ (m : ℕ) (hm : m < n - 1), f ⟨m, by omega⟩ ≠ i + 1 := fun m hm h ↦ by
      have hneg : i + 1 - (i + 2) = (-1 : Fin n) := by rw [← fin_one_add_one n (by omega)]; abel
      have h1 : (⟨m, by omega⟩ : Fin n) = (-1 : Fin n) := by
        rw [← hneg]; simpa [f] using congrArg (· - (i + 2)) h
      have hv := congrArg Fin.val h1; rw [fin_neg_one_val n (by omega)] at hv; simp at hv; omega
    have hnot_e : i + 1 ∉ s(f ⟨k.1, by omega⟩, f ⟨k.1 + 1, by omega⟩) := by
      simp only [Sym2.mem_iff, not_or]
      exact ⟨(hnot k.1 (by omega)).symm, (hnot (k.1 + 1) (by omega)).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hnot_e (h ▸ by simp), fun h ↦ hnot_e (h ▸ by simp)⟩
  rw [← Finset.eq_of_subset_of_card_le hsub_chain
    (by rw [pathChainEdges_card hf_inj, cycleMinCEDFinset_card hn i]; omega)]
  refine isConnectedEdgeDominatingSet_pathChainEdges (by omega) f
    (fun k ↦ hadd ⟨k.1, by omega⟩ ▸ TauCeti.cycleGraph_adj_add_one (m := n) (by omega) _)
    (fun e he ↦ ?_)
  have hcov_v : ∀ v : Fin n, v ≠ i + 1 → ∃ j : Fin (n - 1), f j = v := fun v hv ↦ by
    have hne : v - (i + 2) ≠ (i + 1) - (i + 2) :=
      fun h ↦ hv (by simpa only [sub_add_cancel] using congrArg (· + (i + 2)) h)
    have hi1 : ((i + 1) - (i + 2) : Fin n).val = n - 1 := by
      rw [show (i + 1) - (i + 2) = (-1 : Fin n) by rw [← fin_one_add_one n (by omega)]; abel]
      exact fin_neg_one_val n (by omega)
    have hlt0 := (v - (i + 2)).isLt
    have hne_v : (v - (i + 2)).val ≠ n - 1 := fun h ↦ hne (Fin.ext (h.trans hi1.symm))
    refine ⟨⟨(v - (i + 2)).val, by omega⟩, ?_⟩
    simp only [f]; rw [show (⟨(v - (i + 2)).val, by omega⟩ : Fin n) = v - (i + 2) by rfl]; abel
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := ((cycleGraph n).mem_edgeSet.mp he).ne
  by_cases ha : a = i + 1
  · obtain ⟨j, hj⟩ := hcov_v b (ha ▸ hab.symm); exact ⟨j, by simp [hj]⟩
  · obtain ⟨j, hj⟩ := hcov_v a ha; exact ⟨j, by simp [hj]⟩

private lemma eq_cycleMinCEDFinset_of_isConnectedEdgeDominatingSet {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {X : Finset (Sym2 (Fin n))}
    (hX : IsConnectedEdgeDominatingSet (cycleGraph n) (X : Set (Sym2 (Fin n))))
    (hcard : X.card ≤ n - 2) : ∃ i : Fin n, X = cycleMinCEDFinset n i := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ X, v ∈ e
  have hS_le : S.card ≤ X.card + 1 :=
    card_covered_le_card_add_one ((isConnectedEdgeDominatingSet_iff _ _).mp hX).2
  have hcompl_le : (Finset.univ \ S).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hu hv
    exact cycleGraph_ced_at_most_one_uncovered (by omega) hX hu hv
  have hsum := Finset.card_sdiff_of_subset (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ S).card = 1)
  have hu_out : ¬ ∃ e ∈ X, u ∈ e := by
    simpa [S] using (hu ▸ Finset.mem_singleton_self u : u ∈ Finset.univ \ S)
  refine ⟨u - 1, Finset.eq_of_subset_of_card_le (fun e heX ↦ ?_)
    (by rw [cycleMinCEDFinset_card hn (u - 1)]; omega)⟩
  rw [cycleMinCEDFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
  refine ⟨((isConnectedEdgeDominatingSet_iff _ _).mp hX).1.1 heX, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, sub_add_cancel,
    show u - 1 + 2 = u + 1 by rw [← fin_one_add_one n (by omega)]; abel, not_or]
  exact ⟨fun h ↦ hu_out ⟨e, heX, h ▸ by simp⟩, fun h ↦ hu_out ⟨e, heX, h ▸ by simp⟩⟩

private lemma isConnectedEdgeDominatingSet_cycleThree_singleton (e : Sym2 (Fin 3))
    (he : e ∈ (cycleGraph 3).edgeFinset) :
    IsConnectedEdgeDominatingSet (cycleGraph 3) ({e} : Set (Sym2 (Fin 3))) := by
  have he_adj := (cycleGraph 3).mem_edgeFinset.mp he; induction e using Sym2.ind with | _ a b =>
  have heq : ({s(a, b)} : Finset (Sym2 (Fin 3))) = pathChainEdges 2 ![a, b] := by
    ext x; simp only [Finset.mem_singleton, mem_pathChainEdges]
    exact ⟨fun h ↦ ⟨0, by simp [h]⟩, fun ⟨j, hj⟩ ↦ by
      have hj0 : j = 0 := Fin.ext (by omega); subst hj0; simpa using hj.symm⟩
  rw [show ({s(a, b)} : Set (Sym2 (Fin 3))) = (pathChainEdges 2 ![a, b] : Set _) by
    rw [← heq]; simp]
  refine isConnectedEdgeDominatingSet_pathChainEdges (G := cycleGraph 3) (by decide)
    ![a, b] (fun _ ↦ by simpa using he_adj) (fun f hf ↦ ?_)
  induction f using Sym2.ind with | _ c d =>
  have hcd : c ≠ d := ((cycleGraph 3).mem_edgeSet.mp hf).ne
  have hab : a ≠ b := ((cycleGraph 3).mem_edgeSet.mp he_adj).ne
  have hex : c = a ∨ c = b ∨ d = a ∨ d = b := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at hab hcd <;> decide
  rcases hex with rfl | rfl | rfl | rfl <;>
    [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- For `3 ≤ n`, `cedNumber (cycleGraph n) = n - 2`. -/
theorem cedNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) : cedNumber (cycleGraph n) = n - 2 := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact @SimpleGraph.connected_cycleGraph_add_one (m + 2)
  have hne : (cycleGraph n).edgeSet.Nonempty := ⟨s(0, 1), (cycleGraph n).mem_edgeSet.mpr
    (by simpa using TauCeti.cycleGraph_adj_add_one (m := n) hn 0)⟩
  by_cases hn3 : n = 3
  · subst hn3; exact cedNumber_eq_one_of_singleton hconn hne s(0, 1) (by
      simpa using isConnectedEdgeDominatingSet_cycleThree_singleton s(0, 1)
        ((cycleGraph 3).mem_edgeFinset.mpr
          (by simpa using TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 0)))
  · have hn4 : 4 ≤ n := by omega
    have hle : cedNumber (cycleGraph n) ≤ n - 2 :=
      (cedNumber_le_of_isConnectedEdgeDominatingSet
        (isConnectedEdgeDominatingSet_cycleMinCEDFinset hn4 0)).trans
        (cycleMinCEDFinset_card hn4 0).le
    obtain ⟨X, hX, hcard⟩ := exists_isConnectedEdgeDominatingSet_card_eq_cedNumber hconn hne
    obtain ⟨i, hi⟩ := eq_cycleMinCEDFinset_of_isConnectedEdgeDominatingSet hn4 hX (by omega)
    have hge : n - 2 ≤ cedNumber (cycleGraph n) := by
      rw [← hcard, hi, cycleMinCEDFinset_card hn4 i]
    omega

/-- For `3 ≤ n`, `cedIndex (cycleGraph n) = n`. -/
theorem cedIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) : cedIndex (cycleGraph n) = n := by
  classical
  have : NeZero n := ⟨by omega⟩; rw [cedIndex_eq_card_filter, cedNumber_cycleGraph hn]
  by_cases hn3 : n = 3
  · subst hn3
    have hfilt : ((cycleGraph 3).edgeFinset.powerset.filter fun X : Finset (Sym2 (Fin 3)) ↦
        IsConnectedEdgeDominatingSet (cycleGraph 3) (X : Set (Sym2 (Fin 3))) ∧ X.card = 1) =
        (cycleGraph 3).edgeFinset.image (fun e ↦ {e}) := by
      ext X; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      exact ⟨fun ⟨hsub, _, hcard⟩ ↦ let ⟨e, he⟩ := Finset.card_eq_one.mp hcard
        ⟨e, hsub (he ▸ Finset.mem_singleton_self e), he.symm⟩,
        fun ⟨e, he, hX⟩ ↦ hX ▸ ⟨by simpa using he,
          by simpa using isConnectedEdgeDominatingSet_cycleThree_singleton e he, by simp⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ Finset.singleton_injective,
      cycleGraph_edgeFinset_card 3 (by decide)]
  · have hn4 : 4 ≤ n := by omega
    have hfilt : ((cycleGraph n).edgeFinset.powerset.filter fun X : Finset (Sym2 (Fin n)) ↦
        IsConnectedEdgeDominatingSet (cycleGraph n) (X : Set (Sym2 (Fin n))) ∧ X.card = n - 2) =
        Finset.univ.image (cycleMinCEDFinset n) := by
      ext X; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hX, hcard⟩ ↦ let ⟨i, hi⟩ :=
          eq_cycleMinCEDFinset_of_isConnectedEdgeDominatingSet hn4 hX hcard.le; ⟨i, hi.symm⟩,
        fun ⟨i, hX⟩ ↦ hX ▸ ⟨fun e he ↦ (Finset.mem_sdiff.mp he).1,
          isConnectedEdgeDominatingSet_cycleMinCEDFinset hn4 i, cycleMinCEDFinset_card hn4 i⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun i j hij ↦ ?_), Finset.card_univ,
      Fintype.card_fin]
    have hnotj : ¬ ∃ e ∈ (cycleMinCEDFinset n j : Set (Sym2 (Fin n))), i + ⟨1, by omega⟩ ∈ e :=
      by simpa [hij] using not_mem_covered_cycleMinCEDFinset hn i
    exact add_right_cancel (cycleGraph_ced_at_most_one_uncovered hn
      (isConnectedEdgeDominatingSet_cycleMinCEDFinset hn4 j) hnotj
      (not_mem_covered_cycleMinCEDFinset hn j))

end CycleGraphs

end

end Papers.arxiv_1507_02546
