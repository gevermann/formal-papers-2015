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
public import Mathlib.Combinatorics.SimpleGraph.Trails

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Eulerian Characterization, Refutation, and Maximum-Degree Characterization

Formalization of Theorem 2.20 (`T-EUG`), the refutation of Theorem 2.21 (`L357`), and the
maximum-degree characterization in `edgeSetGraph` from Johan Kok, N. K. Sudev, and
K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs* (`arXiv:1507.02546v1`), under
standard Lean axioms inside `namespace Papers.arxiv_1507_02546`.

The cycle-graph and complete-graph `maxDegCount` refutations (Proposition 2.16 / `Ppn-3.2(a)` and
Proposition 2.17 / `L300`) have been split into `CycleMaxDegCount.lean` and
`CompleteMaxDegCount.lean`.

## Main declarations

- Maximum-degree characterization in `edgeSetGraph`: `edgeSetGraph_maxDegree_eq_of_connected`,
  `edgeSetGraph_degree_eq_maxDegree_iff`.
- Theorem 2.20 (`T-EUG`) and Theorem 2.21 Eulerian refutations: `eulerian_iff_forall_even_degree`,
  `edgeSetGraph_pathGraph_five_standing`, `edgeSetGraph_pathGraph_five_odd_degree`,
  `edgeSetGraph_pathGraph_five_not_eulerian`, `edgeSetGraph_eulerian_refuted`,
  `edgeSetGraph_pathGraph_six_not_eulerian`, `edgeSetGraph_pathGraph_four_eulerian`.

## Source correspondence

- Theorem 2.20 / `T-EUG` (`Edge_Set_Graphs_Sudev.tex:351-353`):
  `eulerian_iff_forall_even_degree`.
- Theorem 2.21 (`Edge_Set_Graphs_Sudev.tex:357-364`): refutation via `pathGraph 5`
  (`edgeSetGraph_pathGraph_five_not_eulerian`, `edgeSetGraph_eulerian_refuted`) and `pathGraph 6`
  (`edgeSetGraph_pathGraph_six_not_eulerian`), plus small-case witness `pathGraph 4`
  (`edgeSetGraph_pathGraph_four_eulerian`).
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

section MaxDegreeCharacterization

private lemma degree_edgeSetGraph_le_two_pow_sub_two {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] (S : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).degree S ≤ 2 ^ Fintype.card G.edgeSet - 2 := by
  classical
  rw [edgeSetGraph_degree_eq]
  set N := lineNeighborFinset G S.1
  by_cases hfull : N.card < Fintype.card G.edgeSet
  · have h2 : 2 ≤ 2 ^ (Fintype.card G.edgeSet - N.card) := by
      rw [← pow_one 2]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have heq : N.card = Fintype.card G.edgeSet :=
      le_antisymm (by simpa using Finset.card_le_univ N) (Nat.le_of_not_lt hfull)
    have huniv : N = Finset.univ := Finset.eq_univ_of_card N (by simpa using heq)
    obtain ⟨e, heS⟩ := S.2
    have hnd : ¬ Disjoint S.1 N :=
      Finset.not_disjoint_iff.mpr ⟨e, heS, huniv ▸ Finset.mem_univ e⟩
    rw [show Fintype.card G.edgeSet - N.card = 0 by omega, pow_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
    omega

/-- Maximum degree of `edgeSetGraph G` for any connected graph `G` with at least two edges:
$\Delta(\mathscr{G}_G) = 2^{|E(G)|} - 2$. -/
theorem edgeSetGraph_maxDegree_eq_of_connected {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card G.edgeSet) :
    (edgeSetGraph G).maxDegree = 2 ^ Fintype.card G.edgeSet - 2 := by
  classical
  have : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm
  · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _
      (degree_edgeSetGraph_le_two_pow_sub_two G)
  · let U : NonemptySubset G.edgeSet := ⟨Finset.univ, Finset.univ_nonempty⟩
    have huniv : lineNeighborFinset G U.1 = Finset.univ := by
      ext e
      simp only [Finset.mem_univ, iff_true, mem_lineNeighborFinset]
      obtain ⟨f, hadj⟩ := exists_lineGraph_adj_of_connected hconn
        (by rw [Nat.card_eq_fintype_card]; exact hcard) e
      exact ⟨f, Finset.mem_univ _, hadj.symm⟩
    have hU : (edgeSetGraph G).degree U = 2 ^ Fintype.card G.edgeSet - 2 := by
      rw [edgeSetGraph_degree_eq, huniv, Finset.card_univ, Nat.sub_self, pow_zero]
      obtain ⟨e, he⟩ := U.2
      have hnd : ¬ Disjoint U.1 Finset.univ :=
        Finset.not_disjoint_iff.mpr ⟨e, he, Finset.mem_univ e⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
      omega
    calc 2 ^ Fintype.card G.edgeSet - 2 = (edgeSetGraph G).degree U := hU.symm
      _ ≤ (edgeSetGraph G).maxDegree := (edgeSetGraph G).degree_le_maxDegree U

/-- Characterization of maximum-degree vertices in `edgeSetGraph G` when `G` is connected with at
least two edges. -/
theorem edgeSetGraph_degree_eq_maxDegree_iff {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq V] (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card G.edgeSet) (S : NonemptySubset G.edgeSet) :
    (edgeSetGraph G).degree S = (edgeSetGraph G).maxDegree ↔
      ∀ e : G.edgeSet, S.1 ≠ {e} → ∃ f ∈ S.1, G.lineGraph.Adj e f := by
  classical
  rw [edgeSetGraph_maxDegree_eq_of_connected G hconn hcard, edgeSetGraph_degree_eq]
  set N := lineNeighborFinset G S.1
  set m := Fintype.card G.edgeSet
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
      calc N.card ≤ (Finset.univ.erase e).card := Finset.card_le_card fun x hx ↦
            Finset.mem_erase.mpr ⟨fun heq ↦ he_notin (heq ▸ hx), Finset.mem_univ _⟩
        _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ < m := by omega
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
    have he_y : e = y := by
      have hmem : e ∈ ({y} : Finset G.edgeSet) :=
        hy ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he_notin⟩
      exact Finset.mem_singleton.mp hmem
    have hSsub : S.1 ⊆ {e} := fun x hx ↦ by
      rw [he_y, ← hy]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
    exact hne (Finset.eq_of_subset_of_card_le hSsub
      (by rw [Finset.card_singleton]; exact Finset.one_le_card.mpr S.2))
  · intro hall
    by_cases hN : N = Finset.univ
    · obtain ⟨e, he⟩ := S.2
      have hnd : ¬ Disjoint S.1 N :=
        Finset.not_disjoint_iff.mpr ⟨e, he, hN ▸ Finset.mem_univ e⟩
      rw [show N.card = m by rw [hN, Finset.card_univ], Nat.sub_self, pow_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
      omega
    · obtain ⟨e, heN⟩ : ∃ e : G.edgeSet, e ∉ N := by
        by_contra h; push Not at h; exact hN (Finset.eq_univ_iff_forall.mpr h)
      have hSe : S.1 = {e} := by
        by_contra hne; obtain ⟨f, hf, hadj⟩ := hall e hne
        exact heN ((mem_lineNeighborFinset G S.1 e).mpr ⟨f, hf, hadj.symm⟩)
      have hNe : N = Finset.univ.erase e := by
        ext f; rw [Finset.mem_erase, mem_lineNeighborFinset]
        constructor
        · rintro ⟨g, hg, hadj⟩; rw [hSe, Finset.mem_singleton] at hg; subst hg
          exact ⟨hadj.ne.symm, Finset.mem_univ _⟩
        · rintro ⟨hfe, _⟩
          have hne' : S.1 ≠ {f} := fun h ↦ hfe (Finset.singleton_injective (h.symm.trans hSe))
          obtain ⟨g, hg, hadj⟩ := hall f hne'; exact ⟨g, hg, hadj.symm⟩
      have hdisj : Disjoint S.1 N := by
        rw [hSe, hNe, Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
      rw [show N.card = m - 1 by rw [hNe, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ], show m - (m - 1) = 1 by omega, pow_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h)]
      omega

end MaxDegreeCharacterization

section TEUGAndEulerianRefutation

/-- Euler's theorem for connected finite graphs: a connected finite nonempty graph has a
closed Eulerian trail if and only if every vertex has even degree. -/
theorem eulerian_iff_forall_even_degree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (∃ (u : V) (p : G.Walk u u), p.IsEulerian) ↔ ∀ w : V, Even (G.degree w) := by
  rw [SimpleGraph.exists_vertex_closed_isEulerian_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, hconn.isActiveConnected, h⟩⟩

private noncomputable def pathEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (pathGraph n).edgeSet where
  toFun i := ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), by simp [pathGraph_adj]⟩
  invFun e := ⟨Sym2.lift ⟨fun a b ↦ min a.1 b.1, fun a b ↦ min_comm a.1 b.1⟩ e.1, by
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ a b =>
    have hadj : (pathGraph n).Adj a b := he; rw [pathGraph_adj] at hadj
    simp only [Sym2.lift_mk]; omega⟩
  left_inv i := by ext; simp
  right_inv e := by
    rcases e with ⟨e_val, he⟩; apply Subtype.ext
    induction e_val using Sym2.ind with | _ a b =>
    have hadj : (pathGraph n).Adj a b := he; rw [pathGraph_adj] at hadj
    rcases hadj with h | h
    · simp only [Sym2.lift_mk, Nat.min_eq_left (by omega : a.1 ≤ b.1)]
      congr 1; exact Fin.ext h
    · simp only [Sym2.lift_mk, Nat.min_eq_right (by omega : b.1 ≤ a.1)]
      rw [Sym2.eq_swap]; congr 1; exact Fin.ext h

private lemma pathEdgeEquiv_lineGraph_adj_iff (n : ℕ) (i j : Fin (n - 1)) :
    (pathGraph n).lineGraph.Adj (pathEdgeEquiv n i) (pathEdgeEquiv n j) ↔
      (pathGraph (n - 1)).Adj i j := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, pathGraph_adj]
  constructor
  · rintro ⟨hne, v, hv1, hv2⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg (pathEdgeEquiv n) h)
    simp only [pathEdgeEquiv, Equiv.coe_fn_mk, Sym2.mem_iff, Fin.ext_iff] at hv1 hv2; omega
  · intro hij
    refine ⟨fun h ↦ by have := (pathEdgeEquiv n).injective h; omega, ?_⟩
    rcases hij with h | h
    · exact ⟨⟨i.1 + 1, by omega⟩, by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff],
        by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff]; omega⟩
    · exact ⟨⟨j.1 + 1, by omega⟩,
        by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff]; omega,
        by simp [pathEdgeEquiv, Sym2.mem_iff, Fin.ext_iff]⟩

private lemma degree_edgeSetGraph_pathGraph_eq {n : ℕ} (T : Finset (Fin (n - 1)))
    (hT : T.Nonempty) :
    (edgeSetGraph (pathGraph n)).degree
        ⟨T.map (pathEdgeEquiv n).toEmbedding, hT.map⟩ =
      2 ^ (n - 1) -
        2 ^ ((n - 1) - (Finset.univ.filter fun j : Fin (n - 1) ↦
          ∃ i ∈ T, (pathGraph (n - 1)).Adj i j).card) -
        (if Disjoint T (Finset.univ.filter fun j : Fin (n - 1) ↦
          ∃ i ∈ T, (pathGraph (n - 1)).Adj i j) then 0 else 1) := by
  classical
  have hcard : Fintype.card (pathGraph n).edgeSet = n - 1 := by
    rw [Fintype.card_congr (pathEdgeEquiv n).symm, Fintype.card_fin]
  have hN : lineNeighborFinset (pathGraph n) (T.map (pathEdgeEquiv n).toEmbedding) =
      (Finset.univ.filter fun j : Fin (n - 1) ↦ ∃ i ∈ T, (pathGraph (n - 1)).Adj i j).map
        (pathEdgeEquiv n).toEmbedding := by
    ext e; obtain ⟨j, rfl⟩ := (pathEdgeEquiv n).surjective e
    rw [mem_lineNeighborFinset, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    constructor
    · rintro ⟨f, hf, hadj⟩; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hf
      exact ⟨i, hi, (pathEdgeEquiv_lineGraph_adj_iff n i j).mp hadj⟩
    · rintro ⟨i, hi, hadj⟩
      exact ⟨pathEdgeEquiv n i, Finset.mem_map.mpr ⟨i, hi, rfl⟩,
        (pathEdgeEquiv_lineGraph_adj_iff n i j).mpr hadj⟩
  have hdisj_iff : Disjoint (T.map (pathEdgeEquiv n).toEmbedding)
      ((Finset.univ.filter fun j : Fin (n - 1) ↦
        ∃ i ∈ T, (pathGraph (n - 1)).Adj i j).map (pathEdgeEquiv n).toEmbedding) ↔
      Disjoint T (Finset.univ.filter fun j : Fin (n - 1) ↦
        ∃ i ∈ T, (pathGraph (n - 1)).Adj i j) :=
    Finset.disjoint_map (pathEdgeEquiv n).toEmbedding
  rw [edgeSetGraph_degree_eq, hcard, hN, Finset.card_map]
  simp only [hdisj_iff]

/-- Standing-hypothesis witness for the Eulerian theorem counterexample at `pathGraph 5`. -/
theorem edgeSetGraph_pathGraph_five_standing :
    (pathGraph 5).Connected ∧ (pathGraph 5).edgeSet.Nonempty ∧
      (edgeSetGraph (pathGraph 5)).Connected := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph.mpr (by decide)
  have hne : (pathGraph 5).edgeSet.Nonempty := ⟨s(0, 1), by simp [pathGraph_adj]⟩
  exact ⟨hconn, hne, edgeSetGraph_connected hconn hne.to_subtype⟩

/-- In `edgeSetGraph (pathGraph 5)`, the vertex `{s(0,1), s(1,2)}` has odd degree `13`. -/
theorem edgeSetGraph_pathGraph_five_odd_degree :
    let e0 : (pathGraph 5).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
    let e1 : (pathGraph 5).edgeSet := ⟨s(1, 2), by simp [pathGraph_adj]⟩
    let S : NonemptySubset (pathGraph 5).edgeSet := ⟨{e0, e1}, Finset.insert_nonempty _ _⟩
    (edgeSetGraph (pathGraph 5)).degree S = 13 ∧ Odd ((edgeSetGraph (pathGraph 5)).degree S) := by
  dsimp only
  let T : Finset (Fin 4) := {0, 1}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hS : (⟨{⟨s(0, 1), by simp [pathGraph_adj]⟩, ⟨s(1, 2), by simp [pathGraph_adj]⟩},
      Finset.insert_nonempty _ _⟩ : NonemptySubset (pathGraph 5).edgeSet) =
      ⟨T.map (pathEdgeEquiv 5).toEmbedding, hT.map⟩ := by
    apply Subtype.ext; ext e; obtain ⟨i, rfl⟩ := (pathEdgeEquiv 5).surjective e
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Equiv.coe_toEmbedding,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right, T]
    fin_cases i <;> simp [pathEdgeEquiv, Fin.ext_iff]
  rw [hS, degree_edgeSetGraph_pathGraph_eq (n := 5) T hT]
  have hdeg : 2 ^ (5 - 1) - 2 ^ ((5 - 1) - (Finset.univ.filter fun j : Fin 4 ↦
        ∃ i ∈ T, (pathGraph 4).Adj i j).card) -
      (if Disjoint T (Finset.univ.filter fun j : Fin 4 ↦
        ∃ i ∈ T, (pathGraph 4).Adj i j) then 0 else 1) = 13 := by decide
  rw [hdeg]
  exact ⟨rfl, by decide⟩

/-- Refutation of the Eulerian claim on `edgeSetGraph (pathGraph 5)`. -/
theorem edgeSetGraph_pathGraph_five_not_eulerian :
    ¬ ∃ (u : NonemptySubset (pathGraph 5).edgeSet)
      (p : (edgeSetGraph (pathGraph 5)).Walk u u), p.IsEulerian := by
  have : Nonempty (NonemptySubset (pathGraph 5).edgeSet) :=
    ⟨⟨{⟨s(0, 1), by simp [pathGraph_adj]⟩}, Finset.singleton_nonempty _⟩⟩
  rw [eulerian_iff_forall_even_degree edgeSetGraph_pathGraph_five_standing.2.2]
  intro h
  have hev := h ⟨{⟨s(0, 1), by simp [pathGraph_adj]⟩, ⟨s(1, 2), by simp [pathGraph_adj]⟩},
    Finset.insert_nonempty _ _⟩
  rw [edgeSetGraph_pathGraph_five_odd_degree.1] at hev
  exact absurd hev (by decide)

/-- Refutation showing that `edgeSetGraph G` need not admit a closed Eulerian trail for connected
finite graphs `G` with nonempty edge set. -/
theorem edgeSetGraph_eulerian_refuted :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → Nonempty G.edgeSet →
        ∃ (u : NonemptySubset G.edgeSet) (p : (edgeSetGraph G).Walk u u), p.IsEulerian := by
  intro h
  have h5 := h (Fin 5) (pathGraph 5) edgeSetGraph_pathGraph_five_standing.1
    ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩⟩
  exact edgeSetGraph_pathGraph_five_not_eulerian h5

/-- `edgeSetGraph (pathGraph 6)` has three explicit odd-degree vertices (`{e0,e1}`, `{e3,e4}`,
`{e0,e1,e4}` with degrees `27, 27, 29`), so it admits neither a closed nor an open Eulerian
trail. -/
theorem edgeSetGraph_pathGraph_six_not_eulerian :
    ¬ ∃ (u v : NonemptySubset (pathGraph 6).edgeSet)
      (p : (edgeSetGraph (pathGraph 6)).Walk u v), p.IsEulerian := by
  classical
  let mkS : (T : Finset (Fin 5)) → T.Nonempty → NonemptySubset (pathGraph 6).edgeSet :=
    fun T hT ↦ ⟨T.map (pathEdgeEquiv 6).toEmbedding, hT.map⟩
  let S₁ := mkS {0, 1} (Finset.insert_nonempty _ _)
  let S₂ := mkS {3, 4} (Finset.insert_nonempty _ _)
  let S₃ := mkS {0, 1, 4} (Finset.insert_nonempty _ _)
  have h1 : (edgeSetGraph (pathGraph 6)).degree S₁ = 27 := by
    dsimp only [S₁, mkS]
    rw [degree_edgeSetGraph_pathGraph_eq (n := 6) {0, 1} (Finset.insert_nonempty _ _)]; decide
  have h2 : (edgeSetGraph (pathGraph 6)).degree S₂ = 27 := by
    dsimp only [S₂, mkS]
    rw [degree_edgeSetGraph_pathGraph_eq (n := 6) {3, 4} (Finset.insert_nonempty _ _)]; decide
  have h3 : (edgeSetGraph (pathGraph 6)).degree S₃ = 29 := by
    dsimp only [S₃, mkS]
    rw [degree_edgeSetGraph_pathGraph_eq (n := 6) {0, 1, 4} (Finset.insert_nonempty _ _)]; decide
  have hinj : ∀ T₁ T₂ : Finset (Fin 5), ∀ h₁ h₂, mkS T₁ h₁ = mkS T₂ h₂ → T₁ = T₂ :=
    fun _ _ _ _ h ↦ Finset.map_injective (f := (pathEdgeEquiv 6).toEmbedding)
      (congrArg Subtype.val h)
  have hne12 : S₁ ≠ S₂ := fun h ↦
    absurd (hinj {0, 1} {3, 4} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) h)
      (by decide)
  have hne13 : S₁ ≠ S₃ := fun h ↦
    absurd (hinj {0, 1} {0, 1, 4} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) h)
      (by decide)
  have hne23 : S₂ ≠ S₃ := fun h ↦
    absurd (hinj {3, 4} {0, 1, 4} (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) h)
      (by decide)
  have hcard_odd : 3 ≤ Fintype.card {w : NonemptySubset (pathGraph 6).edgeSet |
      Odd ((edgeSetGraph (pathGraph 6)).degree w)} := by
    rw [Fintype.card_subtype]
    have hsub : ({S₁, S₂, S₃} : Finset (NonemptySubset (pathGraph 6).edgeSet)) ⊆
        Finset.univ.filter fun w ↦ Odd ((edgeSetGraph (pathGraph 6)).degree w) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl | rfl
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
    have hcard3 : ({S₁, S₂, S₃} : Finset (NonemptySubset (pathGraph 6).edgeSet)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    exact hcard3 ▸ Finset.card_le_card hsub
  rintro ⟨_, _, _, hp⟩
  have h02 : Fintype.card {w : NonemptySubset (pathGraph 6).edgeSet |
      Odd ((edgeSetGraph (pathGraph 6)).degree w)} = 0 ∨
      Fintype.card {w : NonemptySubset (pathGraph 6).edgeSet |
      Odd ((edgeSetGraph (pathGraph 6)).degree w)} = 2 := by
    convert hp.card_odd_degree
  rcases h02 with h0 | h2 <;> omega

/-- Positive small-case witness: `edgeSetGraph (pathGraph 4)` IS Eulerian (all vertex degrees are
`4` or `6`). -/
theorem edgeSetGraph_pathGraph_four_eulerian :
    ∃ (u : NonemptySubset (pathGraph 4).edgeSet)
      (p : (edgeSetGraph (pathGraph 4)).Walk u u), p.IsEulerian := by
  classical
  have hconn4 : (pathGraph 4).Connected := connected_pathGraph.mpr (by decide)
  have hconn : (edgeSetGraph (pathGraph 4)).Connected :=
    edgeSetGraph_connected hconn4 ⟨s(0, 1), by simp [pathGraph_adj]⟩
  have : Nonempty (NonemptySubset (pathGraph 4).edgeSet) :=
    ⟨⟨{⟨s(0, 1), by simp [pathGraph_adj]⟩}, Finset.singleton_nonempty _⟩⟩
  rw [eulerian_iff_forall_even_degree hconn]
  intro S
  let T : Finset (Fin 3) := S.1.preimage (pathEdgeEquiv 4)
    (fun _ _ _ _ h ↦ (pathEdgeEquiv 4).injective h)
  have hT : T.Nonempty := by
    obtain ⟨e, he⟩ := S.2; obtain ⟨i, rfl⟩ := (pathEdgeEquiv 4).surjective e
    exact ⟨i, Finset.mem_preimage.mpr he⟩
  have hS : S = ⟨T.map (pathEdgeEquiv 4).toEmbedding, hT.map⟩ := by
    apply Subtype.ext; ext e; obtain ⟨i, rfl⟩ := (pathEdgeEquiv 4).surjective e
    rw [Finset.mem_map]; constructor
    · intro he; exact ⟨i, Finset.mem_preimage.mpr he, rfl⟩
    · rintro ⟨j, hj, hij⟩
      have hji : j = i := (pathEdgeEquiv 4).injective hij
      exact hji ▸ Finset.mem_preimage.mp hj
  rw [hS, degree_edgeSetGraph_pathGraph_eq (n := 4) T hT]
  have hall : ∀ A : Finset (Fin 3), A.Nonempty →
      Even (2 ^ (4 - 1) - 2 ^ ((4 - 1) - (Finset.univ.filter fun j : Fin 3 ↦
        ∃ i ∈ A, (pathGraph 3).Adj i j).card) -
      (if Disjoint A (Finset.univ.filter fun j : Fin 3 ↦
        ∃ i ∈ A, (pathGraph 3).Adj i j) then 0 else 1)) := by decide
  exact hall T hT

end TEUGAndEulerianRefutation

end

end Papers.arxiv_1507_02546
