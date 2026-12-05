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

import Papers.arxiv_1507_02546.ConnectedEdgeDomination
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Connected Edge Domination Numbers and Indices for Complete Graphs

Formalization of the connected edge domination results on complete graphs (`Ppn-3.1(c)`) from
Johan Kok, N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs*
(`arXiv:1507.02546v1`), under standard Lean axioms inside `namespace Papers.arxiv_1507_02546`.

## Main declarations

- Complete graphs (`Ppn-3.1(c)` refutation): `cedNumber_completeGraph`,
  `cedIndex_completeGraph_fin_two`, `cedIndex_completeGraph_fin_three`,
  `cedIndex_completeGraph_fin_four`, `cedIndex_completeGraph_fin_five`,
  `cedIndex_completeGraph_gt_paper_formula`, `cedIndex_completeGraph_formula_refuted`,
  `nonvacuity_completeGraph_fin_five`.

## Source correspondence

- `Ppn-3.1(c)` (`Edge_Set_Graphs_Sudev.tex:282-287`): `cedNumber_completeGraph`, small values
  (`n = 2, 3, 4, 5` giving `1, 3, 12, 80`), universal refutation
  `cedIndex_completeGraph_gt_paper_formula` for all `n ≥ 5`,
  `cedIndex_completeGraph_formula_refuted`, and standing-hypothesis witness
  `nonvacuity_completeGraph_fin_five`.
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

private lemma not_adj_of_not_mem_covered {V : Type*} {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hdom : G.IsEdgeDominatingSet X) {u v : V}
    (hu : ¬ ∃ e ∈ X, u ∈ e) (hv : ¬ ∃ e ∈ X, v ∈ e) : ¬ G.Adj u v := by
  intro hadj; obtain ⟨e', he'X, w, hw1, hw2⟩ := hdom.2 s(u, v) (G.mem_edgeSet.mpr hadj)
  rcases Sym2.mem_iff.mp hw1 with rfl | rfl
  · exact hu ⟨e', he'X, hw2⟩
  · exact hv ⟨e', he'X, hw2⟩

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

private def starChainEdges {V : Type*} [DecidableEq V] (c : V) (leaves : Finset V) :
    Finset (Sym2 V) := leaves.image fun v ↦ s(c, v)

private lemma starChainEdges_card {V : Type*} [DecidableEq V] {c : V} {leaves : Finset V}
    (hc : c ∉ leaves) : (starChainEdges c leaves).card = leaves.card := by
  rw [starChainEdges, Finset.card_image_of_injOn]; intro x hx y _ h; dsimp only at h
  rcases Sym2.mem_iff.mp (h ▸ by simp : x ∈ s(c, y)) with rfl | rfl <;>
    [exact absurd hx hc; rfl]

private lemma isConnectedEdgeDominatingSet_starChainEdges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {c : V} {leaves : Finset V} (hne : leaves.Nonempty)
    (hadj : ∀ v ∈ leaves, G.Adj c v) (hdom : ∀ e ∈ G.edgeSet, c ∈ e ∨ ∃ v ∈ leaves, v ∈ e) :
    IsConnectedEdgeDominatingSet G (starChainEdges c leaves : Set (Sym2 V)) := by
  rw [isConnectedEdgeDominatingSet_iff]
  have hsub : (starChainEdges c leaves : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rw [Finset.mem_coe, starChainEdges, Finset.mem_image] at he
    obtain ⟨v, hv, rfl⟩ := he; exact G.mem_edgeSet.mpr (hadj v hv)
  obtain ⟨v0, hv0⟩ := hne
  have hc_cov : ∃ e ∈ (starChainEdges c leaves : Set (Sym2 V)), c ∈ e :=
    ⟨s(c, v0), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v0, hv0, rfl⟩), by simp⟩
  refine ⟨⟨hsub, fun e he ↦ ?_⟩, ?_⟩
  · rcases hdom e he with hce | ⟨v, hv, hve⟩
    · exact ⟨s(c, v0), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v0, hv0, rfl⟩), c, hce, by simp⟩
    · exact ⟨s(c, v), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩), v, hve, by simp⟩
  · have hne' : Nonempty {v : V // ∃ e ∈ (starChainEdges c leaves : Set (Sym2 V)), v ∈ e} :=
      ⟨⟨c, hc_cov⟩⟩
    have hreach : ∀ w : {v : V // ∃ e ∈ (starChainEdges c leaves : Set (Sym2 V)), v ∈ e},
        (edgeInducedGraph G (starChainEdges c leaves : Set (Sym2 V))).Reachable
          ⟨c, hc_cov⟩ w := fun ⟨w, e, he, hwe⟩ ↦ by
      rw [Finset.mem_coe, starChainEdges, Finset.mem_image] at he; obtain ⟨v, hv, rfl⟩ := he
      rcases Sym2.mem_iff.mp hwe with h | h
      · exact (Subtype.ext h.symm : (⟨c, hc_cov⟩ :
          {v : V // ∃ e ∈ (starChainEdges c leaves : Set (Sym2 V)), v ∈ e}) = ⟨w, s(c, v),
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩), hwe⟩) ▸ Reachable.refl _
      · refine Adj.reachable ?_; rw [edgeInducedGraph_adj]
        exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, congrArg (s(c, ·)) h.symm⟩),
          h ▸ hadj v hv⟩
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

section CompleteGraphs

private lemma completeGraph_ced_at_most_one_uncovered {n : ℕ} {X : Set (Sym2 (Fin n))}
    (hX : IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin n)) X)
    {u v : Fin n} (hu : ¬ ∃ e ∈ X, u ∈ e) (hv : ¬ ∃ e ∈ X, v ∈ e) : u = v := by
  by_contra huv
  exact not_adj_of_not_mem_covered ((isConnectedEdgeDominatingSet_iff _ _).mp hX).1 hu hv huv

private def completePathCEDFinset (n : ℕ) : Finset (Sym2 (Fin n)) :=
  pathChainEdges (n - 1) fun k : Fin (n - 1) ↦ ⟨k.1, by omega⟩

private lemma completePathCEDFinset_card (n : ℕ) : (completePathCEDFinset n).card = n - 2 := by
  have h := pathChainEdges_card (k := n - 1)
    (f := fun k : Fin (n - 1) ↦ (⟨k.1, by omega⟩ : Fin n))
    (fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
  rw [completePathCEDFinset, h]; omega

private lemma isConnectedEdgeDominatingSet_completePathCEDFinset {n : ℕ} (hn : 3 ≤ n) :
    IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin n))
      (completePathCEDFinset n : Set (Sym2 (Fin n))) := by
  rw [completePathCEDFinset]; refine isConnectedEdgeDominatingSet_pathChainEdges (by omega)
    (fun k : Fin (n - 1) ↦ (⟨k.1, by omega⟩ : Fin n))
    (fun i ↦ by simp only [top_adj, ne_eq, Fin.ext_iff]; omega) (fun e he ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := he; by_cases ha : a.1 < n - 1
  · exact ⟨⟨a.1, ha⟩, by simp⟩
  · exact ⟨⟨b.1, by by_contra hnot; exact hab (Fin.ext (by omega))⟩, by simp⟩

/-- For `3 ≤ n`, `cedNumber (⊤ : SimpleGraph (Fin n)) = n - 2`. -/
theorem cedNumber_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    cedNumber (⊤ : SimpleGraph (Fin n)) = n - 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
  have hne : (⊤ : SimpleGraph (Fin n)).edgeSet.Nonempty :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hle : cedNumber (⊤ : SimpleGraph (Fin n)) ≤ n - 2 :=
    (cedNumber_le_of_isConnectedEdgeDominatingSet
      (isConnectedEdgeDominatingSet_completePathCEDFinset hn)).trans
      (completePathCEDFinset_card n).le
  obtain ⟨X, hX, hcard⟩ := exists_isConnectedEdgeDominatingSet_card_eq_cedNumber hconn hne
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ ∃ e ∈ X, v ∈ e
  have hS_le : S.card ≤ X.card + 1 :=
    card_covered_le_card_add_one ((isConnectedEdgeDominatingSet_iff _ _).mp hX).2
  have hcompl_le : (Finset.univ \ S).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hu hv
    exact completeGraph_ced_at_most_one_uncovered hX hu hv
  have hsum := Finset.card_sdiff_of_subset (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin] at hsum; omega

/-- `cedIndex (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem cedIndex_completeGraph_fin_two : cedIndex (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [← SimpleGraph.pathGraph_two_eq_top]; exact cedIndex_pathGraph_two

/-- `cedIndex (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem cedIndex_completeGraph_fin_three : cedIndex (⊤ : SimpleGraph (Fin 3)) = 3 := by
  rw [← SimpleGraph.cycleGraph_three_eq_top]; exact cedIndex_cycleGraph (by decide)

/-- `cedIndex (⊤ : SimpleGraph (Fin 4)) = 12`. -/
theorem cedIndex_completeGraph_fin_four : cedIndex (⊤ : SimpleGraph (Fin 4)) = 12 := by
  classical
  rw [cedIndex_eq_card_filter, cedNumber_completeGraph (by decide)]
  have hfilt : ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powerset.filter
      fun X : Finset (Sym2 (Fin 4)) ↦
        IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin 4)) (X : Set (Sym2 (Fin 4))) ∧
          X.card = 2) =
      ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 2).filter fun X ↦
        ∃ e₁ ∈ X, ∃ e₂ ∈ X, e₁ ≠ e₂ ∧ ∃ v : Fin 4, v ∈ e₁ ∧ v ∈ e₂ := by
    ext X; simp only [Finset.mem_filter, Finset.mem_powerset]; constructor
    · rintro ⟨hsub, hced, hcard⟩; refine ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨e₁, by simp, e₂, by simp, hne, ?_⟩
      induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
      obtain ⟨p⟩ := ((isConnectedEdgeDominatingSet_iff _ _).mp hced).2
        ⟨a, s(a, b), by simp, by simp⟩ ⟨c, s(c, d), by simp, by simp⟩
      by_contra hdisj; push Not at hdisj
      have hreach_in : ∀ {x y : {v : Fin 4 // ∃ e ∈ (({s(a, b), s(c, d)} :
          Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))), v ∈ e}},
          (edgeInducedGraph (⊤ : SimpleGraph (Fin 4))
            (({s(a, b), s(c, d)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))).Walk x y →
          x.1 ∈ s(a, b) → y.1 ∈ s(a, b) := by
        intro x y q; induction q with
        | nil => exact fun h ↦ h
        | @cons x₁ y₁ _ hx _ ih =>
          intro hx1; rw [edgeInducedGraph_adj] at hx
          rcases (by simpa using hx.1 : s(x₁.1, y₁.1) = s(a, b) ∨ s(x₁.1, y₁.1) = s(c, d)) with
            h | h
          · have hu : y₁.1 ∈ s(x₁.1, y₁.1) := by simp
            rw [h] at hu; exact ih hu
          · have hu : x₁.1 ∈ s(x₁.1, y₁.1) := by simp
            rw [h] at hu; exact absurd hu (hdisj x₁.1 hx1)
      exact hdisj c (hreach_in p (by simp)) (by simp)
    · rintro ⟨hpow, e₁, he₁, e₂, he₂, hne, v, hv₁, hv₂⟩
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpow
      have hX_eq : X = {e₁, e₂} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩)
        (by rw [Finset.card_pair hne, hcard])).symm; subst hX_eq
      have hmk : ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset, v ∈ e →
          ∃ w : Fin 4, w ≠ v ∧ e = s(v, w) := fun e he hve ↦ by
        have hadj : ∀ {x y : Fin 4}, s(x, y) = e → x ≠ y :=
          fun h ↦ (⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mp (h ▸ he)
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := hadj rfl
        rcases Sym2.mem_iff.mp hve with rfl | rfl <;>
          [exact ⟨y, hxy.symm, rfl⟩; exact ⟨x, hxy, Sym2.eq_swap⟩]
      obtain ⟨a, hav, ha_eq⟩ := hmk e₁ (hsub (by simp)) hv₁
      obtain ⟨b, hbv, hb_eq⟩ := hmk e₂ (hsub (by simp)) hv₂
      have hab : a ≠ b := fun h ↦ hne (by rw [ha_eq, hb_eq, h]); refine ⟨hsub, ?_, hcard⟩
      rw [show ({e₁, e₂} : Finset (Sym2 (Fin 4))) = starChainEdges v {a, b} by
        rw [ha_eq, hb_eq, starChainEdges, Finset.image_insert, Finset.image_singleton]]
      refine isConnectedEdgeDominatingSet_starChainEdges (Finset.insert_nonempty _ _)
        (fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [hav.symm, hbv.symm]) (fun e he ↦ ?_)
      induction e using Sym2.ind with | _ x y =>
      have hxy : x ≠ y := he; by_contra hnone; push Not at hnone
      have hout : ∀ u ∈ s(x, y), u ∉ ({v, a, b} : Finset (Fin 4)) := fun u hu h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1 | h2 | h3 <;> [exact hnone.1 (h1 ▸ hu);
          exact hnone.2 a (by simp) (h2 ▸ hu); exact hnone.2 b (by simp) (h3 ▸ hu)]
      have hcard5 : ({x, y, v, a, b} : Finset (Fin 4)).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hout x (by simp)]),
          Finset.card_insert_of_notMem (by simp [hout y (by simp)]),
          Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
      have hle4 := Finset.card_le_univ ({x, y, v, a, b} : Finset (Fin 4))
      rw [Fintype.card_fin] at hle4; omega
  rw [hfilt]; decide

private lemma connected_edgeInducedGraph_complete_fin_five_of_omit
    {X : Finset (Sym2 (Fin 5))} (hXsub : X ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset)
    (hXcard : X.card = 3) (z : Fin 5) (hz_out : ∀ e ∈ X, z ∉ e)
    (hcov : ∀ w : Fin 5, w ≠ z → ∃ e ∈ X, w ∈ e) :
    (edgeInducedGraph (⊤ : SimpleGraph (Fin 5)) (X : Set (Sym2 (Fin 5)))).Connected := by
  classical
  let H := edgeInducedGraph (⊤ : SimpleGraph (Fin 5)) (X : Set (Sym2 (Fin 5)))
  have hlift : ∀ {w : Fin 5}, w ≠ z → ∃ e ∈ (X : Set (Sym2 (Fin 5))), w ∈ e :=
    fun hw ↦ by simpa using hcov _ hw
  have hdeg1 : ∀ {w : Fin 5} (hw : w ≠ z), ∃ u : Fin 5, ∃ hu : u ≠ z, u ≠ w ∧
      H.Adj ⟨w, hlift hw⟩ ⟨u, hlift hu⟩ := fun {w} hw ↦ by
    obtain ⟨e, heX, hwe⟩ := hcov w hw; induction e using Sym2.ind with | _ a b =>
    have hne : a ≠ b := (⊤ : SimpleGraph (Fin 5)).mem_edgeFinset.mp (hXsub heX)
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact ⟨b, fun h ↦ hz_out _ heX (h ▸ by simp), hne.symm,
        by rw [edgeInducedGraph_adj]; exact ⟨heX, hne⟩⟩
    · exact ⟨a, fun h ↦ hz_out _ heX (h ▸ by simp), hne,
        by rw [edgeInducedGraph_adj]; exact ⟨Sym2.eq_swap ▸ heX, hne.symm⟩⟩
  have hne : Nonempty {v : Fin 5 // ∃ e ∈ (X : Set (Sym2 (Fin 5))), v ∈ e} := by
    obtain ⟨w, hw⟩ : ∃ w : Fin 5, w ≠ z := by fin_cases z <;> decide
    exact ⟨⟨w, hlift hw⟩⟩
  refine Connected.mk fun x y ↦ ?_; by_contra hnot
  have hxz : x.1 ≠ z := fun h ↦ let ⟨e, he, hxe⟩ := x.2; hz_out e he (h ▸ hxe)
  have hyz : y.1 ≠ z := fun h ↦ let ⟨e, he, hye⟩ := y.2; hz_out e he (h ▸ hye)
  let V4 := Finset.univ.erase z
  let C : Finset (Fin 5) := V4.filter fun w ↦ ∃ hw : w ≠ z, H.Reachable x ⟨w, hlift hw⟩
  have hxC : x.1 ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ _⟩, hxz, by rfl⟩
  have hyC : y.1 ∉ C := fun hy ↦ by
    obtain ⟨_, hw, hr⟩ := Finset.mem_filter.mp hy
    exact hnot ((Subtype.ext rfl : (⟨y.1, hlift hw⟩ : _) = y) ▸ hr)
  have hC_ge2 : 2 ≤ C.card := by
    obtain ⟨u, huz, hu_ne, hu_adj⟩ := hdeg1 hxz
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩,
      huz, (Subtype.ext rfl : (⟨x.1, hlift hxz⟩ : _) = x) ▸ hu_adj.reachable⟩
    exact (Finset.card_pair hu_ne.symm).symm ▸ Finset.card_le_card fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  have hVc_ge2 : 2 ≤ (V4 \ C).card := by
    obtain ⟨v, hvz, hv_ne, hv_adj⟩ := hdeg1 hyz
    have hvC : v ∉ C := fun hv ↦ by
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hv
      exact hnot ((Subtype.ext rfl : (⟨y.1, hlift hyz⟩ : _) = y) ▸ hr.trans hv_adj.symm.reachable)
    have hyV : y.1 ∈ V4 \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyz, by simp⟩, hyC⟩
    have hvV : v ∈ V4 \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, by simp⟩, hvC⟩
    exact (Finset.card_pair hv_ne.symm).symm ▸ Finset.card_le_card fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  have hV4_card : V4.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide
  have hC_sub : C ⊆ V4 := Finset.filter_subset _ V4
  have hC_le := Finset.card_le_card hC_sub; have hsum := Finset.card_sdiff_of_subset hC_sub
  obtain ⟨a, b, _, hCab⟩ := Finset.card_eq_two.mp (by omega : C.card = 2)
  obtain ⟨c, d, _, hCcd⟩ := Finset.card_eq_two.mp (by omega : (V4 \ C).card = 2)
  have hX_sub : X ⊆ {s(a, b), s(c, d)} := fun e he ↦ by
    have huv : ∀ {u v : Fin 5}, s(u, v) = e → u ≠ v :=
      fun h ↦ (⊤ : SimpleGraph (Fin 5)).mem_edgeFinset.mp (hXsub (h ▸ he))
    induction e using Sym2.ind with | _ u v =>
    have huv' : u ≠ v := huv rfl
    have huz : u ≠ z := fun h ↦ hz_out s(u, v) he (h ▸ by simp)
    have hvz : v ≠ z := fun h ↦ hz_out s(u, v) he (h ▸ by simp)
    have hadj_H : H.Adj ⟨u, hlift huz⟩ ⟨v, hlift hvz⟩ := by
      rw [edgeInducedGraph_adj]; exact ⟨he, huv'⟩
    have hsame : u ∈ C ↔ v ∈ C := ⟨fun hu ↦ by
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩, hvz, hr.trans hadj_H.reachable⟩,
      fun hv ↦ by
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩, huz, hr.trans hadj_H.symm.reachable⟩⟩
    have hpair : ∀ {p q : Fin 5}, u ∈ ({p, q} : Finset (Fin 5)) →
        v ∈ ({p, q} : Finset (Fin 5)) → s(u, v) = s(p, q) := fun hu hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact absurd rfl huv' | simp [Sym2.eq_swap]
    by_cases hu : u ∈ C
    · simp [hpair (hCab ▸ hu) (hCab ▸ hsame.mp hu)]
    · have hu' : u ∈ V4 \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huz, by simp⟩, hu⟩
      have hv' : v ∈ V4 \ C :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, by simp⟩, mt hsame.mpr hu⟩
      simp [hpair (hCcd ▸ hu') (hCcd ▸ hv')]
  have hle2 := (Finset.card_le_card hX_sub).trans Finset.card_le_two; omega

/-- `cedIndex (⊤ : SimpleGraph (Fin 5)) = 80`. -/
theorem cedIndex_completeGraph_fin_five : cedIndex (⊤ : SimpleGraph (Fin 5)) = 80 := by
  classical
  rw [cedIndex_eq_card_filter, cedNumber_completeGraph (by decide)]
  let fam : Fin 5 → Finset (Finset (Sym2 (Fin 5))) := fun z ↦
    ((⊤ : SimpleGraph (Fin 5)).edgeFinset.filter (z ∉ ·)).powersetCard 3 |>.filter
      fun Y ↦ ∀ w : Fin 5, w ≠ z → ∃ e ∈ Y, w ∈ e
  have hfilt : ((⊤ : SimpleGraph (Fin 5)).edgeFinset.powerset.filter
      fun X : Finset (Sym2 (Fin 5)) ↦
        IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin 5)) (X : Set (Sym2 (Fin 5))) ∧
          X.card = 3) = Finset.univ.biUnion fam := by
    ext X; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, fam, Finset.mem_powersetCard, Finset.subset_iff]; constructor
    · rintro ⟨hsub, hced, hcard⟩
      let S : Finset (Fin 5) := Finset.univ.filter fun v : Fin 5 ↦ ∃ e ∈ X, v ∈ e
      have hS_le : S.card ≤ 4 := by
        simpa [hcard] using
          card_covered_le_card_add_one ((isConnectedEdgeDominatingSet_iff _ _).mp hced).2
      have hcompl_le : (Finset.univ \ S).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hu hv
        exact completeGraph_ced_at_most_one_uncovered hced hu hv
      have hsum := Finset.card_sdiff_of_subset (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ S).card = 1)
      refine ⟨z, ⟨fun e he ↦ ⟨hsub he, fun hze ↦ ?_⟩, hcard⟩, fun w hw ↦ ?_⟩
      · exact (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z : z ∈ Finset.univ \ S)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hze⟩)
      · by_contra hnone
        have hmem : w ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hnone (Finset.mem_filter.mp h).2⟩
        rw [hz, Finset.mem_singleton] at hmem; exact hw hmem
    · rintro ⟨z, ⟨hsub, hcard⟩, hcov⟩
      have hsub' : X ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset := fun e he ↦ (hsub he).1
      refine ⟨hsub', ?_, hcard⟩; rw [isConnectedEdgeDominatingSet_iff]
      refine ⟨⟨fun e he ↦ (⊤ : SimpleGraph (Fin 5)).mem_edgeFinset.mp (hsub' he), fun e he ↦ ?_⟩,
        connected_edgeInducedGraph_complete_fin_five_of_omit hsub' hcard z
          (fun e he ↦ (hsub he).2) hcov⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := he; by_cases ha : a = z
      · obtain ⟨e', he', hbe'⟩ := hcov b (ha ▸ hab.symm); exact ⟨e', he', b, by simp, hbe'⟩
      · obtain ⟨e', he', hae'⟩ := hcov a ha; exact ⟨e', he', a, by simp, hae'⟩
  have hdisj : Pairwise fun z₁ z₂ : Fin 5 ↦ Disjoint (fam z₁) (fam z₂) := by
    intro z₁ z₂ hne; rw [Finset.disjoint_left]; intro X h1 h2
    simp only [fam, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    obtain ⟨e, he, hz2⟩ := h2.2 z₁ hne; exact (Finset.mem_filter.mp (h1.1.1 he)).2 hz2
  have hfam_card : ∀ z : Fin 5, (fam z).card = 16 := fun z ↦ by
    let G4 := ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 3).filter
      fun Y ↦ ∀ w : Fin 4, ∃ e ∈ Y, w ∈ e
    have hG4 : G4.card = 16 := by decide
    let liftE : Sym2 (Fin 4) → Sym2 (Fin 5) := Sym2.map z.succAbove
    have hlift_inj : Function.Injective liftE := fun e₁ e₂ h ↦ by
      induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
      simp only [liftE, Sym2.map_mk, Sym2.eq_iff,
        (Fin.succAbove_right_injective (p := z)).eq_iff] at h; exact Sym2.eq_iff.mpr h
    rw [← hG4]; symm
    refine Finset.card_bij (fun Y _ ↦ Y.image liftE) (fun Y hY ↦ ?_) (fun A _ B _ h ↦ ?_)
      (fun X hX ↦ ?_)
    · simp only [G4, Finset.mem_filter, Finset.mem_powersetCard] at hY
      simp only [fam, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun e he ↦ ?_, by rw [Finset.card_image_of_injective _ hlift_inj, hY.1.2]⟩, ?_⟩
      · rw [Finset.mem_image] at he; obtain ⟨e₀, he₀, rfl⟩ := he
        have he₀' := (⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mp (hY.1.1 he₀)
        induction e₀ using Sym2.ind with | _ a b =>
        refine Finset.mem_filter.mpr ⟨(⊤ : SimpleGraph (Fin 5)).mem_edgeFinset.mpr ?_, ?_⟩
        · simpa [liftE, Sym2.map_mk, (Fin.succAbove_right_injective (p := z)).eq_iff] using he₀'
        · simp [liftE]
      · intro w hw; obtain ⟨w₀, rfl⟩ := Fin.exists_succAbove_eq hw
        obtain ⟨e₀, he₀, hw₀⟩ := hY.2 w₀
        exact ⟨liftE e₀, Finset.mem_image_of_mem _ he₀, Sym2.mem_map.mpr ⟨w₀, hw₀, rfl⟩⟩
    · ext x; simpa [Finset.mem_image, hlift_inj.eq_iff] using congrArg (liftE x ∈ ·) h
    · simp only [fam, Finset.mem_filter, Finset.mem_powersetCard] at hX
      let Y : Finset (Sym2 (Fin 4)) := (⊤ : SimpleGraph (Fin 4)).edgeFinset.filter (liftE · ∈ X)
      have hY_img : Y.image liftE = X := by
        ext e; rw [Finset.mem_image]; constructor
        · rintro ⟨e₀, he₀, rfl⟩; exact (Finset.mem_filter.mp he₀).2
        · intro heX; have hf := Finset.mem_filter.mp (hX.1.1 heX)
          have hadj := (⊤ : SimpleGraph (Fin 5)).mem_edgeFinset.mp hf.1
          induction e using Sym2.ind with | _ u v =>
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hf.2 (h ▸ by simp) : u ≠ z)
          obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hf.2 (h ▸ by simp) : v ≠ z)
          refine ⟨s(a, b), Finset.mem_filter.mpr ⟨(⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mpr
            (fun h ↦ hadj (congrArg z.succAbove h)), ?_⟩, rfl⟩
          simpa [liftE, Sym2.map_mk] using heX
      refine ⟨Y, ?_, hY_img⟩; simp only [G4, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.filter_subset _ _, ?_⟩, fun w₀ ↦ ?_⟩
      · have hcard := hX.1.2; rwa [← hY_img, Finset.card_image_of_injective _ hlift_inj] at hcard
      · obtain ⟨e, heX, hw⟩ := hX.2 (z.succAbove w₀) (Fin.succAbove_ne z w₀)
        rw [← hY_img, Finset.mem_image] at heX; obtain ⟨e₀, he₀, rfl⟩ := heX
        obtain ⟨u, hu, hu_eq⟩ := Sym2.mem_map.mp hw
        exact ⟨e₀, he₀, (Fin.succAbove_right_injective hu_eq) ▸ hu⟩
  rw [hfilt, Finset.card_biUnion (fun z₁ _ z₂ _ h ↦ hdisj h)]; simp [hfam_card]

private noncomputable def completePathEdgeSet {m : ℕ} (z : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Finset (Sym2 (Fin (m + 1))) := pathChainEdges m fun i : Fin m ↦ z.succAbove (σ i)

private lemma completePathEdgeSet_card {m : ℕ} (z : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    (completePathEdgeSet z σ).card = m - 1 :=
  pathChainEdges_card (Fin.succAbove_right_injective.comp σ.injective)

private lemma isConnectedEdgeDominatingSet_completePathEdgeSet {m : ℕ} (hm : 4 ≤ m)
    (z : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin (m + 1)))
      (completePathEdgeSet z σ : Set (Sym2 (Fin (m + 1)))) := by
  refine isConnectedEdgeDominatingSet_pathChainEdges (by omega)
    (fun i : Fin m ↦ z.succAbove (σ i)) (fun i ↦ by
      simp only [top_adj]; intro h
      have := σ.injective (Fin.succAbove_right_injective h); simp [Fin.ext_iff] at this)
    (fun e he ↦ ?_)
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := he; by_cases ha : a = z
  · obtain ⟨k0, hk0⟩ := Fin.exists_succAbove_eq (ha ▸ hab.symm)
    obtain ⟨k, rfl⟩ := σ.surjective k0; exact ⟨k, by simp [hk0]⟩
  · obtain ⟨k0, hk0⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨k, rfl⟩ := σ.surjective k0; exact ⟨k, by simp [hk0]⟩

private lemma completePathEdgeSet_incident_endpoint_card {m : ℕ} (hm : 4 ≤ m)
    (z : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    ((completePathEdgeSet z σ).filter (z.succAbove (σ k) ∈ ·)).card =
      if k.1 = 0 ∨ k.1 = m - 1 then 1 else 2 := by
  have hk := k.isLt
  let f : Fin (m - 1) → Sym2 (Fin (m + 1)) := fun i ↦
    s(z.succAbove (σ ⟨i.1, by omega⟩), z.succAbove (σ ⟨i.1 + 1, by omega⟩))
  have hinj : Function.Injective (fun x : Fin m ↦ z.succAbove (σ x)) :=
    Fin.succAbove_right_injective.comp σ.injective
  have hf_inj : Function.Injective f := fun i j h ↦ by
    have h1 : z.succAbove (σ ⟨i.1, by omega⟩) ∈ f j := h ▸ by simp [f]
    have h2 : z.succAbove (σ ⟨i.1 + 1, by omega⟩) ∈ f j := h ▸ by simp [f]
    simp only [f, Sym2.mem_iff, hinj.eq_iff, Fin.ext_iff] at h1 h2; exact Fin.ext (by omega)
  have hf_mem : ∀ i : Fin (m - 1), z.succAbove (σ k) ∈ f i ↔ i.1 = k.1 ∨ i.1 + 1 = k.1 :=
    fun i ↦ by simp only [f, Sym2.mem_iff, hinj.eq_iff, Fin.ext_iff, eq_comm]
  have himg : (completePathEdgeSet z σ).filter (z.succAbove (σ k) ∈ ·) =
      (Finset.univ.filter fun i : Fin (m - 1) ↦ i.1 = k.1 ∨ i.1 + 1 = k.1).image f := by
    ext e; simp only [Finset.mem_filter, completePathEdgeSet, mem_pathChainEdges,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hi⟩, hmem⟩ ↦ ⟨i, (hf_mem i).mp (by rw [← hi] at hmem; exact hmem), hi⟩,
      fun ⟨i, hi, he⟩ ↦ ⟨⟨i, he⟩, he ▸ (hf_mem i).mpr hi⟩⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, true_or, ↓reduceIte]
    rw [show (Finset.univ.filter fun i : Fin (m - 1) ↦ i.1 = 0 ∨ i.1 + 1 = 0) = {⟨0, by omega⟩}
      by ext i; simp [Fin.ext_iff], Finset.card_singleton]
  · by_cases hkm : k.1 = m - 1
    · simp only [hkm, or_true, ↓reduceIte]
      rw [show (Finset.univ.filter fun i : Fin (m - 1) ↦ i.1 = m - 1 ∨ i.1 + 1 = m - 1) =
        {⟨m - 2, by omega⟩} by ext i; have hi := i.isLt; simp [Fin.ext_iff]; omega,
        Finset.card_singleton]
    · simp only [hk0, hkm, or_self, ↓reduceIte]
      rw [show (Finset.univ.filter fun i : Fin (m - 1) ↦ i.1 = k.1 ∨ i.1 + 1 = k.1) =
          {⟨k.1 - 1, by omega⟩, ⟨k.1, by omega⟩} by
            ext i; have hi := i.isLt; simp [Fin.ext_iff]; omega,
        Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]

private noncomputable def revPerm (m : ℕ) : Equiv.Perm (Fin m) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private lemma completePathEdgeSet_mul_revPerm {m : ℕ} (hm : 4 ≤ m) (z : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) :
    completePathEdgeSet z (σ * revPerm m) = completePathEdgeSet z σ := by
  ext e; simp only [completePathEdgeSet, mem_pathChainEdges]
  have hrev : ∀ i : Fin (m - 1), ∃ j : Fin (m - 1),
      s(z.succAbove ((σ * revPerm m) ⟨i.1, by omega⟩),
        z.succAbove ((σ * revPerm m) ⟨i.1 + 1, by omega⟩)) =
      s(z.succAbove (σ ⟨j.1, by omega⟩), z.succAbove (σ ⟨j.1 + 1, by omega⟩)) ∧
      j.1 = m - 2 - i.1 := fun i ↦ by
    refine ⟨⟨m - 2 - i.1, by omega⟩, ?_, rfl⟩
    have h1 : revPerm m ⟨i.1, by omega⟩ = ⟨m - 2 - i.1 + 1, by omega⟩ :=
      Fin.ext (by simp [revPerm, Fin.val_rev]; omega)
    have h2 : revPerm m ⟨i.1 + 1, by omega⟩ = ⟨m - 2 - i.1, by omega⟩ :=
      Fin.ext (by simp [revPerm, Fin.val_rev]; omega)
    simp only [Equiv.Perm.mul_apply, h1, h2]; exact Sym2.eq_swap
  exact ⟨fun ⟨i, hi⟩ ↦ let ⟨j, hj, _⟩ := hrev i; ⟨j, hj.symm.trans hi⟩,
    fun ⟨j, hj⟩ ↦ let ⟨i, hi, hv⟩ := hrev ⟨m - 2 - j.1, by omega⟩
      ⟨⟨m - 2 - j.1, by omega⟩, ((Fin.ext (by rw [hv]; simp; omega) : i = j) ▸ hi).trans hj⟩⟩

private lemma completePathEdgeSet_eq_of_head_eq {m : ℕ} (hm : 4 ≤ m) (z : Fin (m + 1))
    (τ σ : Equiv.Perm (Fin m)) (heq : completePathEdgeSet z τ = completePathEdgeSet z σ)
    (h0 : τ ⟨0, by omega⟩ = σ ⟨0, by omega⟩) : τ = σ := by
  have hstep : ∀ (k : ℕ) (hk : k < m), τ ⟨k, hk⟩ = σ ⟨k, hk⟩ := fun k ↦ by
    induction k using Nat.strong_induction_on with | _ k ih =>
    intro hk; cases k with
    | zero => exact h0
    | succ j =>
      have hj_eq := ih j (by omega) (by omega)
      have he_mem : s(z.succAbove (σ ⟨j, by omega⟩), z.succAbove (τ ⟨j + 1, hk⟩)) ∈
          completePathEdgeSet z σ := by
        rw [← hj_eq, ← heq, completePathEdgeSet, mem_pathChainEdges]; exact ⟨⟨j, by omega⟩, rfl⟩
      rw [completePathEdgeSet, mem_pathChainEdges] at he_mem; obtain ⟨i, hi⟩ := he_mem
      let u := σ.symm (τ ⟨j + 1, hk⟩)
      have hu_ne : u ≠ ⟨j, by omega⟩ := fun h ↦ by
        have := τ.injective ((by simpa [u] using congrArg σ h :
          τ ⟨j + 1, hk⟩ = σ ⟨j, by omega⟩).trans hj_eq.symm); simp [Fin.ext_iff] at this
      have hmem1 : z.succAbove (σ ⟨j, by omega⟩) ∈
          s(z.succAbove (σ ⟨i.1, by omega⟩), z.succAbove (σ ⟨i.1 + 1, by omega⟩)) := hi ▸ by simp
      have hmem2 : z.succAbove (σ u) ∈
          s(z.succAbove (σ ⟨i.1, by omega⟩), z.succAbove (σ ⟨i.1 + 1, by omega⟩)) := by
        rw [show σ u = τ ⟨j + 1, hk⟩ from σ.apply_symm_apply _]; exact hi ▸ by simp
      simp only [Sym2.mem_iff, (Fin.succAbove_right_injective (p := z)).eq_iff,
        σ.injective.eq_iff] at hmem1 hmem2
      rcases hmem1 with hj1 | hj1 <;> rcases hmem2 with hu1 | hu1
      · exact absurd (hj1.trans hu1.symm) (fun h ↦ hu_ne h.symm)
      · have hij : j = i.1 := congrArg Fin.val hj1
        simpa [u] using congrArg σ (Fin.ext (by rw [hu1]; dsimp only; omega) : u = ⟨j + 1, hk⟩)
      · have hij : j = i.1 + 1 := congrArg Fin.val hj1
        have hui : u.1 = i.1 := congrArg Fin.val hu1
        have h1 : τ ⟨j + 1, hk⟩ = σ ⟨j - 1, by omega⟩ := by
          simpa [u] using congrArg σ (Fin.ext (by dsimp only; omega) : u = ⟨j - 1, by omega⟩)
        have := τ.injective (h1.trans (ih (j - 1) (by omega) (by omega)).symm)
        simp [Fin.ext_iff] at this; omega
      · exact absurd (hj1.trans hu1.symm) (fun h ↦ hu_ne h.symm)
  ext x; exact congrArg Fin.val (hstep x.1 x.isLt)

private lemma completePathEdgeSet_eq_two_to_one {m : ℕ} (hm : 4 ≤ m) (z : Fin (m + 1))
    (τ σ : Equiv.Perm (Fin m)) (heq : completePathEdgeSet z τ = completePathEdgeSet z σ) :
    τ = σ ∨ τ = σ * revPerm m := by
  have h1 := completePathEdgeSet_incident_endpoint_card hm z τ ⟨0, by omega⟩
  simp only [true_or, ↓reduceIte] at h1
  let j := σ.symm (τ ⟨0, by omega⟩); have hj_eq : σ j = τ ⟨0, by omega⟩ := σ.apply_symm_apply _
  have h2 := completePathEdgeSet_incident_endpoint_card hm z σ j; rw [hj_eq, ← heq, h1] at h2
  have hj0 : j.1 = 0 ∨ j.1 = m - 1 := by split_ifs at h2 with hj <;> [exact hj; omega]
  rcases hj0 with hj0 | hj0
  · left; exact completePathEdgeSet_eq_of_head_eq hm z τ σ heq
      (by rw [← hj_eq, show j = ⟨0, by omega⟩ from Fin.ext hj0])
  · right
    have h0' : τ ⟨0, by omega⟩ = (σ * revPerm m) ⟨0, by omega⟩ := by
      rw [← hj_eq]; simp only [Equiv.Perm.mul_apply]
      exact congrArg σ (Fin.ext (by simp [revPerm, Fin.val_rev, hj0]))
    exact completePathEdgeSet_eq_of_head_eq hm z τ (σ * revPerm m)
      (by rw [completePathEdgeSet_mul_revPerm hm]; exact heq) h0'

private noncomputable def completeStarEdgeSet {m : ℕ} (hm : 4 ≤ m) (z : Fin (m + 1)) :
    Finset (Sym2 (Fin (m + 1))) := starChainEdges (z.succAbove ⟨0, by omega⟩)
  ((Finset.univ.filter fun k : Fin m ↦ k.1 ≠ 0).image z.succAbove)

private lemma isConnectedEdgeDominatingSet_completeStarEdgeSet {m : ℕ} (hm : 4 ≤ m)
    (z : Fin (m + 1)) : IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin (m + 1)))
      (completeStarEdgeSet hm z : Set (Sym2 (Fin (m + 1)))) ∧
      (completeStarEdgeSet hm z).card = m - 1 := by
  let leaves := (Finset.univ.filter fun k : Fin m ↦ k.1 ≠ 0).image z.succAbove
  have hne : leaves.Nonempty := ⟨z.succAbove ⟨1, by omega⟩,
    Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩
  have hnotin : z.succAbove ⟨0, by omega⟩ ∉ leaves := fun h ↦ by
    rw [Finset.mem_image] at h; obtain ⟨k, hk, hkeq⟩ := h
    exact (Finset.mem_filter.mp hk).2 (Fin.ext_iff.mp (Fin.succAbove_right_injective hkeq))
  have hadj : ∀ v ∈ leaves, (⊤ : SimpleGraph (Fin (m + 1))).Adj (z.succAbove ⟨0, by omega⟩) v :=
    fun v hv ↦ by simp only [top_adj]; intro h; subst h; exact hnotin hv
  have hcov_v : ∀ v : Fin (m + 1), v ≠ z → z.succAbove ⟨0, by omega⟩ = v ∨ v ∈ leaves := by
    intro v hv; obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hv; by_cases hk0 : k.1 = 0
    · left; simp [← hk, show k = ⟨0, by omega⟩ from Fin.ext hk0]
    · right; exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩, hk⟩
  have hdom : ∀ e ∈ (⊤ : SimpleGraph (Fin (m + 1))).edgeSet,
      z.succAbove ⟨0, by omega⟩ ∈ e ∨ ∃ v ∈ leaves, v ∈ e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := he; by_cases ha : a = z
    · rcases hcov_v b (ha ▸ hab.symm) with h | h <;>
        [exact Or.inl (by simp [h]); exact Or.inr ⟨b, h, by simp⟩]
    · rcases hcov_v a ha with h | h <;>
        [exact Or.inl (by simp [h]); exact Or.inr ⟨a, h, by simp⟩]
  refine ⟨isConnectedEdgeDominatingSet_starChainEdges hne hadj hdom, ?_⟩
  rw [completeStarEdgeSet, starChainEdges_card hnotin, Finset.card_image_of_injective _
    Fin.succAbove_right_injective, show (Finset.univ.filter fun k : Fin m ↦ k.1 ≠ 0) =
      Finset.univ.erase ⟨0, by omega⟩ by ext k; simp [Fin.ext_iff],
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Strict lower bound for all `n ≥ 5`:
`n * (n - 1)! < 2 * cedIndex (⊤ : SimpleGraph (Fin n))`. -/
theorem cedIndex_completeGraph_gt_paper_formula :
    ∀ n : ℕ, 5 ≤ n → n * Nat.factorial (n - 1) < 2 * cedIndex (⊤ : SimpleGraph (Fin n)) := by
  intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 4 ≤ m := by omega
  classical
  rw [cedIndex_eq_card_filter, cedNumber_completeGraph (by omega : 3 ≤ m + 1),
    show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
  let Target : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (⊤ : SimpleGraph (Fin (m + 1))).edgeFinset.powerset.filter fun X ↦
      IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin (m + 1))) (X : Set (Sym2 (Fin (m + 1))))
        ∧ X.card = m - 1
  let family : Fin (m + 1) → Finset (Finset (Sym2 (Fin (m + 1)))) := fun z ↦
    insert (completeStarEdgeSet hm z) (Finset.univ.image (completePathEdgeSet z))
  have hsub_target : ∀ z : Fin (m + 1), family z ⊆ Target := fun z X hX ↦ by
    simp only [family, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hX
    have mkMem : ∀ {Y : Finset (Sym2 (Fin (m + 1)))},
        IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin (m + 1))) (Y : Set _) →
        Y.card = m - 1 → Y ∈ Target := fun hY hcard ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun e he ↦ (⊤ : SimpleGraph (Fin (m + 1))).mem_edgeFinset.mpr
        (((isConnectedEdgeDominatingSet_iff _ _).mp hY).1.1 he), hY, hcard⟩
    rcases hX with rfl | ⟨σ, rfl⟩
    · exact mkMem (isConnectedEdgeDominatingSet_completeStarEdgeSet hm z).1
        (isConnectedEdgeDominatingSet_completeStarEdgeSet hm z).2
    · exact mkMem (isConnectedEdgeDominatingSet_completePathEdgeSet hm z σ)
        (completePathEdgeSet_card z σ)
  have hnot_mem_z : ∀ z : Fin (m + 1), ∀ X ∈ family z, ¬ ∃ e ∈ X, z ∈ e := by
    intro z X hX ⟨e, heX, hze⟩
    simp only [family, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hX
    rcases hX with rfl | ⟨σ, rfl⟩
    · rw [completeStarEdgeSet, starChainEdges, Finset.mem_image] at heX
      obtain ⟨v, hv, rfl⟩ := heX; rw [Finset.mem_image] at hv; obtain ⟨k, _, rfl⟩ := hv
      rcases Sym2.mem_iff.mp hze with h | h <;> exact Fin.succAbove_ne z _ h.symm
    · rw [completePathEdgeSet, mem_pathChainEdges] at heX; obtain ⟨i, rfl⟩ := heX
      rcases Sym2.mem_iff.mp hze with h | h <;> exact Fin.succAbove_ne z _ h.symm
  have hdisj : Pairwise fun z₁ z₂ : Fin (m + 1) ↦ Disjoint (family z₁) (family z₂) := by
    intro z₁ z₂ hne; rw [Finset.disjoint_left]; intro X hX₁ hX₂
    exact hne (completeGraph_ced_at_most_one_uncovered
      (Finset.mem_filter.mp (hsub_target z₁ hX₁)).2.1
      (hnot_mem_z z₁ X hX₁) (hnot_mem_z z₂ X hX₂))
  have hstar_notin : ∀ z : Fin (m + 1),
      completeStarEdgeSet hm z ∉ Finset.univ.image (completePathEdgeSet z) := by
    intro z hmem; rw [Finset.mem_image] at hmem; obtain ⟨σ, _, heq⟩ := hmem
    have hfilt : (completeStarEdgeSet hm z).filter (z.succAbove ⟨0, by omega⟩ ∈ ·) =
        completeStarEdgeSet hm z := Finset.filter_true_of_mem fun e he ↦ by
      rw [completeStarEdgeSet, starChainEdges, Finset.mem_image] at he
      obtain ⟨k, _, rfl⟩ := he; simp
    have hcard_star : ((completeStarEdgeSet hm z).filter (z.succAbove ⟨0, by omega⟩ ∈ ·)).card =
        m - 1 := by rw [hfilt]; exact (isConnectedEdgeDominatingSet_completeStarEdgeSet hm z).2
    have hle2 := completePathEdgeSet_incident_endpoint_card hm z σ (σ.symm ⟨0, by omega⟩)
    rw [σ.apply_symm_apply] at hle2; rw [heq, hcard_star] at hle2; split_ifs at hle2 <;> omega
  have hfam_lb : ∀ z : Fin (m + 1), Nat.factorial m + 2 ≤ 2 * (family z).card := fun z ↦ by
    have hun : (Finset.univ : Finset (Equiv.Perm (Fin m))) =
        (Finset.univ.image (completePathEdgeSet z)).biUnion fun Y ↦
          Finset.univ.filter fun τ ↦ completePathEdgeSet z τ = Y := by ext τ; simp
    have hcov_perm : (Finset.univ : Finset (Equiv.Perm (Fin m))).card ≤
        2 * (Finset.univ.image (completePathEdgeSet z)).card := by
      refine (congrArg Finset.card hun ▸ Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun Y hY ↦ ?_).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
      rw [Finset.mem_image] at hY; obtain ⟨σ, _, rfl⟩ := hY
      exact (Finset.card_le_card (t := {σ, σ * revPerm m}) fun τ hτ ↦ by
        simpa using completePathEdgeSet_eq_two_to_one hm z τ σ (Finset.mem_filter.mp hτ).2).trans
        Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcov_perm
    rw [Finset.card_insert_of_notMem (hstar_notin z)]; omega
  have hsum_le : ∑ z : Fin (m + 1), (family z).card ≤ Target.card :=
    (Finset.card_biUnion fun _ _ _ _ h ↦ hdisj h) ▸
      Finset.card_le_card (Finset.biUnion_subset.mpr fun z _ ↦ hsub_target z)
  have hsum_lb : (m + 1) * (Nat.factorial m + 2) ≤ 2 * ∑ z : Fin (m + 1), (family z).card := by
    rw [Finset.mul_sum]; simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1))))
      fun z _ ↦ hfam_lb z
  have hlt : (m + 1) * Nat.factorial m < (m + 1) * (Nat.factorial m + 2) := by
    rw [Nat.mul_add]; omega
  exact lt_of_lt_of_le hlt (hsum_lb.trans (Nat.mul_le_mul_left 2 hsum_le))

/-- Universal refutation of `2 * cedIndex (⊤ : SimpleGraph (Fin n)) = n * (n - 1)!`. -/
theorem cedIndex_completeGraph_formula_refuted :
    ¬ (∀ n : ℕ, 3 ≤ n → 2 * cedIndex (⊤ : SimpleGraph (Fin n)) = n * Nat.factorial (n - 1)) := by
  intro h; have h5 := cedIndex_completeGraph_gt_paper_formula 5 (by decide)
  have heq := h 5 (by decide); omega

/-- Standing-hypothesis non-vacuity witness at `⊤ : SimpleGraph (Fin 5)`. -/
theorem nonvacuity_completeGraph_fin_five :
    (⊤ : SimpleGraph (Fin 5)).Connected ∧ (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty ∧
      IsConnectedEdgeDominatingSet (⊤ : SimpleGraph (Fin 5))
        ({s((0 : Fin 5), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 5))) := by
  refine ⟨SimpleGraph.connected_top, ⟨s(0, 1), by simp⟩, ?_⟩
  have heq : ({s((0 : Fin 5), 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 5))) =
      completePathCEDFinset 5 := by
    ext e; simp only [completePathCEDFinset, mem_pathChainEdges, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩;
      exact ⟨2, rfl⟩], fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rw [show ({s((0 : Fin 5), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 5))) =
    (completePathCEDFinset 5 : Set (Sym2 (Fin 5))) by rw [← heq]; simp]
  exact isConnectedEdgeDominatingSet_completePathCEDFinset (by decide)

end CompleteGraphs

end

end Papers.arxiv_1507_02546
