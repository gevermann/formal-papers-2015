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

import Papers.arxiv_1507_02546.EulerianAndMaxDegree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Complete-Graph Maximum-Degree Vertex Counts (Proposition 2.17 Refutation)

Formalization and refutation of Proposition 2.17 (`L300`) on complete graphs from Johan Kok,
N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs*
(`arXiv:1507.02546v1`), under standard Lean axioms inside `namespace Papers.arxiv_1507_02546`.

## Main declarations

- Complete-graph `maxDegCount` refutation (Proposition 2.17, `L300`):
  `maxDegCount_completeGraph_fin_two`, `maxDegCount_completeGraph_fin_three`,
  `maxDegCount_completeGraph_fin_four`, `le_maxDegCount_completeGraph_fin_five`,
  `maxDegCount_completeGraph_gt_paper_formula`, `maxDegCount_completeGraph_ne`,
  `nonvacuity_completeGraph_standing`.

## Source correspondence

- Proposition 2.17 (`Edge_Set_Graphs_Sudev.tex:300-305`): refutation for all `n ≥ 2`
  (`maxDegCount_completeGraph_ne`).
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

public section

section CompleteGraphMaxDegCount

/-- `maxDegCount (⊤ : SimpleGraph (Fin 2)) = 1`. -/
theorem maxDegCount_completeGraph_fin_two :
    maxDegCount (⊤ : SimpleGraph (Fin 2)) = 1 := by
  classical
  have hcard1 : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
    rw [← SimpleGraph.edgeFinset_card]; decide
  have hverts : Fintype.card (NonemptySubset (⊤ : SimpleGraph (Fin 2)).edgeSet) = 1 := by
    rw [edgeSetGraph_card_verts, hcard1]; norm_num
  have : Subsingleton (NonemptySubset (⊤ : SimpleGraph (Fin 2)).edgeSet) :=
    Fintype.card_le_one_iff_subsingleton.mp hverts.le
  have : Nonempty (⊤ : SimpleGraph (Fin 2)).edgeSet := Fintype.card_pos_iff.mp (by omega)
  let v0 : NonemptySubset (⊤ : SimpleGraph (Fin 2)).edgeSet :=
    ⟨Finset.univ, Finset.univ_nonempty⟩
  have hmax : (edgeSetGraph (⊤ : SimpleGraph (Fin 2))).maxDegree =
      (edgeSetGraph (⊤ : SimpleGraph (Fin 2))).degree v0 := by
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun w ↦ by
        rw [Subsingleton.elim w v0]
    · exact (edgeSetGraph (⊤ : SimpleGraph (Fin 2))).degree_le_maxDegree v0
  rw [maxDegCount_def]
  have huniv : (Finset.univ.filter fun v : NonemptySubset (⊤ : SimpleGraph (Fin 2)).edgeSet ↦
      (edgeSetGraph (⊤ : SimpleGraph (Fin 2))).degree v =
        (edgeSetGraph (⊤ : SimpleGraph (Fin 2))).maxDegree) = Finset.univ := by
    ext v; simp [Subsingleton.elim v v0]
  rw [huniv, Finset.card_univ, hverts]

/-- `maxDegCount (⊤ : SimpleGraph (Fin 3)) = 7` (`≠ 10`). -/
theorem maxDegCount_completeGraph_fin_three :
    maxDegCount (⊤ : SimpleGraph (Fin 3)) = 7 := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [← SimpleGraph.edgeFinset_card]; decide
  rw [maxDegCount_def]
  simp_rw [edgeSetGraph_degree_eq_maxDegree_iff (⊤ : SimpleGraph (Fin 3)) hconn (by omega)]
  have huniv : (Finset.univ.filter fun S : NonemptySubset (⊤ : SimpleGraph (Fin 3)).edgeSet ↦
      ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeSet, S.1 ≠ {e} →
        ∃ f ∈ S.1, (⊤ : SimpleGraph (Fin 3)).lineGraph.Adj e f) = Finset.univ := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro e hne
    have hex : ∃ f ∈ S.1, f ≠ e := by
      by_contra hall; push Not at hall
      obtain ⟨f0, hf0⟩ := S.2
      exact hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hall f0 hf0 ▸ hf0, hall⟩)
    obtain ⟨f, hf, hfe⟩ := hex
    refine ⟨f, hf, ?_⟩
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨hfe.symm, ?_⟩
    rcases e with ⟨ev, hev⟩; rcases f with ⟨fv, hfv⟩
    induction ev using Sym2.ind with | _ a b =>
    induction fv using Sym2.ind with | _ c d =>
    have hab : a ≠ b := hev; have hcd : c ≠ d := hfv
    have hne' : s(a, b) ≠ s(c, d) := fun h ↦ hfe (Subtype.ext h.symm)
    have hex_v : ∃ v : Fin 3, v ∈ s(a, b) ∧ v ∈ s(c, d) := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp at hab hcd hne' <;> decide
    exact hex_v
  rw [huniv, Finset.card_univ, edgeSetGraph_card_verts, hcard]; norm_num

/-- `maxDegCount (⊤ : SimpleGraph (Fin 4)) = 54` (`≠ 39`). -/
theorem maxDegCount_completeGraph_fin_four :
    maxDegCount (⊤ : SimpleGraph (Fin 4)) = 54 := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := SimpleGraph.connected_top
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
    rw [← SimpleGraph.edgeFinset_card]; decide
  have h2 : 2 ≤ Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet := by omega
  rw [maxDegCount_def]
  simp_rw [edgeSetGraph_degree_eq_maxDegree_iff (⊤ : SimpleGraph (Fin 4)) hconn h2]
  have htot :
      (Finset.univ : Finset (NonemptySubset (⊤ : SimpleGraph (Fin 4)).edgeSet)).card = 63 := by
    rw [Finset.card_univ, edgeSetGraph_card_verts, hcard]; norm_num
  let Good : Finset (Finset (⊤ : SimpleGraph (Fin 4)).edgeSet) :=
    Finset.univ.filter fun S ↦ S.Nonempty ∧
      ∃ e : (⊤ : SimpleGraph (Fin 4)).edgeSet, S ≠ {e} ∧
        ∀ f ∈ S, ¬ (⊤ : SimpleGraph (Fin 4)).lineGraph.Adj e f
  have hbij : (Finset.univ.filter fun S : NonemptySubset (⊤ : SimpleGraph (Fin 4)).edgeSet ↦
      ¬ ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet, S.1 ≠ {e} →
        ∃ f ∈ S.1, (⊤ : SimpleGraph (Fin 4)).lineGraph.Adj e f).card = Good.card := by
    refine Finset.card_bij (fun S _ ↦ S.1) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ?_)
    · rw [Finset.mem_filter] at hS; push Not at hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2, hS.2⟩
    · rw [Finset.mem_filter] at hS
      exact ⟨⟨S, hS.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by push Not; exact hS.2.2⟩, rfl⟩
  let Singles :=
    (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).image (fun e ↦ ({e} : Finset _))
  let Pairs := ((Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).powersetCard 2).filter
    fun S ↦ ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
      ∀ v : Fin 4, ¬ (v ∈ e₁.1 ∧ v ∈ e₂.1)
  have hGood_eq : Good = Singles ∪ Pairs := by
    ext S
    simp only [Good, Singles, Pairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨hSne, e, hne, hno⟩
      by_cases hc : S.card = 1
      · left; obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨g, rfl⟩
      · right
        have h2le : 2 ≤ S.card := by have := Finset.one_le_card.mpr hSne; omega
        rcases e with ⟨e_val, he_mem⟩
        induction e_val using Sym2.ind with | _ a b =>
        have hab : a ≠ b := he_mem
        have hcompl2 : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab]
        obtain ⟨c, d, hcd, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl2
        have hS_sub : S ⊆ {⟨s(a, b), hab⟩, ⟨s(c, d), hcd⟩} := by
          intro f hf; have hf_no := hno f hf
          rw [SimpleGraph.lineGraph_adj_iff_exists] at hf_no; push Not at hf_no
          by_cases hfe : f = ⟨s(a, b), hab⟩
          · simp [hfe]
          · rcases f with ⟨f_val, hf_mem⟩
            induction f_val using Sym2.ind with | _ x y =>
            have hxy : x ≠ y := hf_mem
            have hx : x ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun h ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact hf_no (Ne.symm hfe) x (by simp) (by simp)
                · exact hf_no (Ne.symm hfe) x (by simp) (by simp)⟩
            have hy : y ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun h ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact hf_no (Ne.symm hfe) y (by simp) (by simp)
                · exact hf_no (Ne.symm hfe) y (by simp) (by simp)⟩
            rw [hcompl_eq] at hx hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            have hfe' :
                (⟨s(x, y), hxy⟩ : (⊤ : SimpleGraph (Fin 4)).edgeSet) = ⟨s(c, d), hcd⟩ := by
              apply Subtype.ext; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact absurd rfl hxy
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hxy
            simp [hfe']
        have hS_eq : S = {⟨s(a, b), hab⟩, ⟨s(c, d), hcd⟩} :=
          Finset.eq_of_subset_of_card_le hS_sub (Finset.card_le_two.trans h2le)
        refine ⟨by rw [hS_eq]; exact Finset.card_pair (fun h ↦ by
            have hval : s(a, b) = s(c, d) := congrArg Subtype.val h
            have hc_mem : c ∈ ({a, b} : Finset (Fin 4)) := by
              have : c ∈ s(a, b) := hval.symm ▸ by simp
              simpa [Sym2.mem_iff] using this
            have hc_out : c ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := hcompl_eq ▸ by simp
            exact (Finset.mem_sdiff.mp hc_out).2 hc_mem),
          fun e₁ he₁ e₂ he₂ he12 v ⟨hv1, hv2⟩ ↦ ?_⟩
        rw [hS_eq] at he₁ he₂; simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact he12 rfl
        · have hv_c : v ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := hcompl_eq ▸ by
            simpa [Sym2.mem_iff] using hv2
          exact (Finset.mem_sdiff.mp hv_c).2 (by simpa [Sym2.mem_iff] using hv1)
        · have hv_c : v ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := hcompl_eq ▸ by
            simpa [Sym2.mem_iff] using hv1
          exact (Finset.mem_sdiff.mp hv_c).2 (by simpa [Sym2.mem_iff] using hv2)
        · exact he12 rfl
    · rintro (⟨g, rfl⟩ | ⟨hcard2, hdisj⟩)
      · rcases g with ⟨g_val, hg_mem⟩
        induction g_val using Sym2.ind with | _ a b =>
        have hab : a ≠ b := hg_mem
        have hcompl2 : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab]
        obtain ⟨c, d, hcd, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl2
        refine ⟨Finset.singleton_nonempty _, ⟨s(c, d), hcd⟩, fun h ↦ ?_, fun f hf ↦ ?_⟩
        · have hval : s(a, b) = s(c, d) := congrArg Subtype.val (Finset.singleton_injective h)
          have hc_in : c ∈ s(a, b) := hval.symm ▸ by simp
          have hc_out : c ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := hcompl_eq ▸ by simp
          exact (Finset.mem_sdiff.mp hc_out).2 (by simpa [Sym2.mem_iff] using hc_in)
        · rw [Finset.mem_singleton] at hf; subst hf
          rw [SimpleGraph.lineGraph_adj_iff_exists]; rintro ⟨_, v, hv1, hv2⟩
          have hv_out : v ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := hcompl_eq ▸ by
            simpa [Sym2.mem_iff] using hv1
          exact (Finset.mem_sdiff.mp hv_out).2 (by simpa [Sym2.mem_iff] using hv2)
      · obtain ⟨e₁, e₂, he12, hS_eq⟩ := Finset.card_eq_two.mp hcard2
        rw [hS_eq] at hdisj ⊢
        refine ⟨Finset.insert_nonempty _ _, e₁, fun h ↦ he12 (Finset.mem_singleton.mp
            (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))).symm, fun f hf ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with hfe1 | hfe2
        · rw [hfe1]; exact SimpleGraph.irrefl _
        · rw [hfe2, SimpleGraph.lineGraph_adj_iff_exists]; rintro ⟨_, v, hv1, hv2⟩
          exact hdisj e₁ (by simp) e₂ (by simp) he12 v ⟨hv1, hv2⟩
  have hS_card : Singles.card = 6 := by
    dsimp only [Singles]
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, hcard]
  have hP_card : Pairs.card = 3 := by
    let P4 := ((⊤ : SimpleGraph (Fin 4)).edgeFinset.powersetCard 2).filter fun S ↦
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ v : Fin 4, ¬ (v ∈ e₁ ∧ v ∈ e₂)
    have hP4 : P4.card = 3 := by decide
    rw [← hP4]
    refine Finset.card_bij (fun S _ ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ Finset.map_injective
        (f := ⟨Subtype.val, Subtype.val_injective⟩) h) (fun T hT ↦ ?_)
    · simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard] at hS
      simp only [P4, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun e he ↦ ?_, by rw [Finset.card_map, hS.1.2]⟩, fun e₁ he₁ e₂ he₂ he12 v hvv ↦ ?_⟩
      · rw [Finset.mem_map] at he; obtain ⟨e₀, _, rfl⟩ := he
        exact (⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mpr e₀.2
      · rw [Finset.mem_map] at he₁ he₂
        obtain ⟨e₁', he1', rfl⟩ := he₁; obtain ⟨e₂', he2', rfl⟩ := he₂
        exact hS.2 e₁' he1' e₂' he2' (fun h ↦ he12 (congrArg Subtype.val h)) v hvv
    · simp only [P4, Finset.mem_filter, Finset.mem_powersetCard] at hT
      let S : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet := Finset.univ.filter fun e ↦ e.1 ∈ T
      have hS_map : S.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
        ext e; simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨e', he', heq⟩ ↦ heq ▸ he', fun he ↦
          ⟨⟨e, (⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mp (hT.1.1 he)⟩, he, rfl⟩⟩
      refine ⟨S, ?_, hS_map⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨by have := hT.1.2; rwa [← hS_map, Finset.card_map] at this,
        fun e₁ he₁ e₂ he₂ he12 v hvv ↦ hT.2 e₁.1 (Finset.mem_filter.mp he₁).2 e₂.1
          (Finset.mem_filter.mp he₂).2 (fun h ↦ he12 (Subtype.ext h)) v hvv⟩
  have hdisj_SP : Disjoint Singles Pairs := by
    rw [Finset.disjoint_left]; intro S h1 h2
    dsimp only [Singles] at h1; rw [Finset.mem_image] at h1; obtain ⟨g, _, rfl⟩ := h1
    have h2' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
    rw [Finset.card_singleton] at h2'; omega
  have hGood_card : Good.card = 9 := by
    rw [hGood_eq, Finset.card_union_of_disjoint hdisj_SP, hS_card, hP_card]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (NonemptySubset (⊤ : SimpleGraph (Fin 4)).edgeSet)))
    (p := fun S ↦ ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet, S.1 ≠ {e} →
      ∃ f ∈ S.1, (⊤ : SimpleGraph (Fin 4)).lineGraph.Adj e f)
  omega

/-- Lower bound at `n = 5`: every edge-subset of size `≥ 5` in `K_5` attains maximum degree,
giving `638 ≤ maxDegCount (⊤ : SimpleGraph (Fin 5))`. -/
theorem le_maxDegCount_completeGraph_fin_five :
    638 ≤ maxDegCount (⊤ : SimpleGraph (Fin 5)) := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin 5)).Connected := SimpleGraph.connected_top
  have hcard10 : Fintype.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10 := by
    rw [← SimpleGraph.edgeFinset_card]; decide
  have h2 : 2 ≤ Fintype.card (⊤ : SimpleGraph (Fin 5)).edgeSet := by omega
  rw [maxDegCount_def]
  simp_rw [edgeSetGraph_degree_eq_maxDegree_iff (⊤ : SimpleGraph (Fin 5)) hconn h2]
  let Big := (Finset.univ : Finset (Finset (⊤ : SimpleGraph (Fin 5)).edgeSet)).filter
    fun S ↦ 5 ≤ S.card
  have hBig_card : Big.card = 638 := by
    have hun : Big = (Finset.Icc 5 10).biUnion fun k ↦
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet).powersetCard k := by
      ext S; simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h5; exact ⟨S.card, ⟨h5, (Finset.card_le_univ S).trans_eq hcard10⟩, rfl⟩
      · rintro ⟨k, ⟨h5, _⟩, rfl⟩; exact h5
    have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint
        ((Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet).powersetCard k₁)
        ((Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet).powersetCard k₂) := by
      intro k₁ k₂ hk; rw [Finset.disjoint_left]; intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2; exact hk (h1.2.symm.trans h2.2)
    rw [hun, Finset.card_biUnion (fun k₁ _ k₂ _ hk ↦ hdisj hk)]
    have hsum : ∑ k ∈ Finset.Icc 5 10,
        ((Finset.univ : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet).powersetCard k).card =
        ∑ k ∈ Finset.Icc 5 10, Nat.choose 10 k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, hcard10]
    rw [hsum]; decide
  have hBig_good : ∀ S ∈ Big, S.Nonempty ∧
      ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet, S ≠ {e} →
        ∃ f ∈ S, (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e f := by
    intro S hS; have h5 : 5 ≤ S.card := (Finset.mem_filter.mp hS).2
    refine ⟨Finset.card_pos.mp (by omega), fun e _ ↦ ?_⟩
    rcases e with ⟨e_val, he_mem⟩
    induction e_val using Sym2.ind with | _ a b =>
    have hab : a ≠ b := he_mem
    let bad : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet :=
      Finset.univ.filter fun f ↦ ¬ (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj ⟨s(a, b), hab⟩ f
    have hbad_le : bad.card ≤ 4 := by
      let disjF : Finset (⊤ : SimpleGraph (Fin 5)).edgeSet :=
        Finset.univ.filter fun f ↦ a ∉ f.1 ∧ b ∉ f.1
      have hsub : bad ⊆ insert ⟨s(a, b), hab⟩ disjF := by
        intro f hf; rw [Finset.mem_filter] at hf
        by_cases hfe : f = ⟨s(a, b), hab⟩
        · simp [hfe]
        · rw [SimpleGraph.lineGraph_adj_iff_exists] at hf; push Not at hf
          have hf' := hf.2 (Ne.symm hfe)
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun ha ↦ hf' a (by simp) ha, fun hb ↦ hf' b (by simp) hb⟩)
      have hcard_disj : disjF.card ≤ 3 := by
        let supp : (⊤ : SimpleGraph (Fin 5)).edgeSet → Finset (Fin 5) := fun f ↦
          Finset.univ.filter (· ∈ f.1)
        have hsupp_inj : Function.Injective supp := fun f₁ f₂ h ↦ by
          apply Subtype.ext; rcases f₁ with ⟨fv1, hf1⟩; rcases f₂ with ⟨fv2, hf2⟩
          induction fv1 using Sym2.ind with | _ u₁ v₁ =>
          induction fv2 using Sym2.ind with | _ u₂ v₂ =>
          have huv1 : u₁ ≠ v₁ := hf1
          have h1 : u₁ ∈ supp ⟨s(u₂, v₂), hf2⟩ :=
            h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          have h2 : v₁ ∈ supp ⟨s(u₂, v₂), hf2⟩ :=
            h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl huv1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv1
        let rem := (Finset.univ : Finset (Fin 5)).erase a |>.erase b
        have hrem_card : rem.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have himg : disjF.image supp ⊆ rem.powersetCard 2 := by
          intro T hT; rw [Finset.mem_image] at hT; obtain ⟨f, hf, rfl⟩ := hT
          have hfd := (Finset.mem_filter.mp hf).2
          rcases f with ⟨fv, hfv⟩; induction fv using Sym2.ind with | _ x y =>
          have hxy : x ≠ y := hfv
          have hsupp_eq : supp ⟨s(x, y), hxy⟩ = {x, y} := by
            ext w; simp [supp, Sym2.mem_iff]
          rw [Finset.mem_powersetCard, hsupp_eq]
          refine ⟨fun w hw ↦ ?_, Finset.card_pair hxy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨fun h ↦ hfd.2 (h ▸ by simp),
              Finset.mem_erase.mpr ⟨fun h ↦ hfd.1 (h ▸ by simp), Finset.mem_univ _⟩⟩
          · exact Finset.mem_erase.mpr ⟨fun h ↦ hfd.2 (h ▸ by simp),
              Finset.mem_erase.mpr ⟨fun h ↦ hfd.1 (h ▸ by simp), Finset.mem_univ _⟩⟩
        calc disjF.card = (disjF.image supp).card :=
              (Finset.card_image_of_injective _ hsupp_inj).symm
          _ ≤ (rem.powersetCard 2).card := Finset.card_le_card himg
          _ = Nat.choose 3 2 := by rw [Finset.card_powersetCard, hrem_card]
          _ = 3 := by decide
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    by_contra hnone; push Not at hnone
    have hS_sub : S ⊆ bad := fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone f hf⟩
    have := (Finset.card_le_card hS_sub).trans hbad_le
    omega
  let Good := (Finset.univ : Finset (Finset (⊤ : SimpleGraph (Fin 5)).edgeSet)).filter
    fun S ↦ S.Nonempty ∧ ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet, S ≠ {e} →
      ∃ f ∈ S, (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e f
  have hbij : Good.card = (Finset.univ.filter fun S : NonemptySubset
      (⊤ : SimpleGraph (Fin 5)).edgeSet ↦ ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet, S.1 ≠ {e} →
        ∃ f ∈ S.1, (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e f).card := by
    refine Finset.card_bij (fun S hS ↦ ⟨S, (Finset.mem_filter.mp hS).2.1⟩) (fun S hS ↦ ?_)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun S hS ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩
    · exact ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2, (Finset.mem_filter.mp hS).2⟩,
        rfl⟩
  have hsub_good : Big ⊆ Good := fun S hS ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBig_good S hS⟩
  rw [← hbij, ← hBig_card]
  exact Finset.card_le_card hsub_good

private lemma completeGraph_edgeSet_card (n : ℕ) :
    Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet = n * (n - 1) / 2 := by
  classical
  rw [← SimpleGraph.edgeFinset_card]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma card_filter_superset_eq {α : Type*} [Fintype α] [DecidableEq α] (K : Finset α) :
    (Finset.univ.filter fun S : Finset α ↦ K ⊆ S).card = 2 ^ (Fintype.card α - K.card) := by
  rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ K),
    ← Finset.card_powerset (Finset.univ \ K)]
  symm
  refine Finset.card_bij (fun T _ ↦ T ∪ K) (fun _ _ ↦ by simp)
    (fun T₁ hT₁ T₂ hT₂ h ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_powerset] at hT₁ hT₂
    ext x
    by_cases hx : x ∈ K
    · exact iff_of_false (fun hm ↦ (Finset.mem_sdiff.mp (hT₁ hm)).2 hx)
        (fun hm ↦ (Finset.mem_sdiff.mp (hT₂ hm)).2 hx)
    · have := congrArg (x ∈ ·) h
      simpa [Finset.mem_union, hx] using this
  · rw [Finset.mem_filter] at hS
    refine ⟨S \ K, Finset.mem_powerset.mpr (fun x hx ↦ ?_), Finset.sdiff_union_of_subset hS.2⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩

private lemma bonferroni_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (A : α → Finset β) :
    2 * ∑ x ∈ s, (A x).card ≤
      2 * (s.biUnion A).card + ∑ x ∈ s, ∑ y ∈ s.erase x, (A x ∩ A y).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcu : ((insert a s).biUnion A).card + (A a ∩ s.biUnion A).card =
        (A a).card + (s.biUnion A).card := by
      rw [Finset.biUnion_insert]; exact Finset.card_union_add_card_inter _ _
    have hinter_eq : A a ∩ s.biUnion A = s.biUnion (fun y ↦ A a ∩ A y) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_biUnion]; constructor
      · rintro ⟨hz, y, hy, hyz⟩; exact ⟨y, hy, hz, hyz⟩
      · rintro ⟨y, hy, hz, hyz⟩; exact ⟨hz, y, hy, hyz⟩
    have hinter : (A a ∩ s.biUnion A).card ≤ ∑ y ∈ s, (A a ∩ A y).card :=
      hinter_eq ▸ Finset.card_biUnion_le
    have hsum1 : ∑ x ∈ insert a s, (A x).card = (A a).card + ∑ x ∈ s, (A x).card :=
      Finset.sum_insert ha
    have hsum2 : ∑ x ∈ insert a s, ∑ y ∈ (insert a s).erase x, (A x ∩ A y).card =
        (∑ y ∈ s, (A a ∩ A y).card) +
          ∑ x ∈ s, ((A x ∩ A a).card + ∑ y ∈ s.erase x, (A x ∩ A y).card) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hax : a ≠ x := fun h ↦ ha (h ▸ hx)
      have heq_er : (insert a s).erase x = insert a (s.erase x) := by
        ext z; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hzx, rfl | hzs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzx, hzs⟩
        · rintro (rfl | ⟨hzx, hzs⟩)
          · exact ⟨hax, Or.inl rfl⟩
          · exact ⟨hzx, Or.inr hzs⟩
      rw [heq_er, Finset.sum_insert (fun h ↦ ha (Finset.erase_subset _ _ h))]
    have hcomm : ∑ x ∈ s, (A x ∩ A a).card = ∑ y ∈ s, (A a ∩ A y).card :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Finset.inter_comm]
    rw [Finset.sum_add_distrib, hcomm] at hsum2
    omega

private lemma sub_one_le_two_pow_sub_two {n : ℕ} (hn : 6 ≤ n) : n - 1 ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]; omega

private lemma paper_formula_lt_bonferroni_rhs :
    ∀ n : ℕ, 6 ≤ n →
      (3 * n + 1) * Nat.factorial (n - 1) < n * 2 ^ (n * (n - 1) / 2 - (n - 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2p : 2 * k ≤ 2 ^ (k - 1) := by
      clear ih
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ihm =>
        have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
          rw [Nat.add_sub_cancel]
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; omega
    have hexp : (k + 1) * k / 2 - k = k * (k - 1) / 2 - (k - 1) + (k - 1) := by
      have hkm : (k + 1) * k = k * (k - 1) + 2 * k := by
        calc (k + 1) * k = k * (k - 1 + 2) := by rw [show k - 1 + 2 = k + 1 by omega]; ring
          _ = k * (k - 1) + 2 * k := by ring
      have hdiv : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        rw [hkm, Nat.add_mul_div_left _ _ (by decide)]
      have hkle : k - 1 ≤ k * (k - 1) / 2 := by
        have h12 : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    rw [Nat.add_sub_cancel, show Nat.factorial k = k * Nat.factorial (k - 1) by
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel], hexp, pow_add]
    have h3k : (3 * (k + 1) + 1) * (k * Nat.factorial (k - 1)) ≤
        2 * k * ((3 * k + 1) * Nat.factorial (k - 1)) := by
      have h3le : 3 * (k + 1) + 1 ≤ 2 * (3 * k + 1) := by omega
      calc (3 * (k + 1) + 1) * (k * Nat.factorial (k - 1))
          = k * ((3 * (k + 1) + 1) * Nat.factorial (k - 1)) := by ring
        _ ≤ k * (2 * (3 * k + 1) * Nat.factorial (k - 1)) :=
              Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ h3le)
        _ = 2 * k * ((3 * k + 1) * Nat.factorial (k - 1)) := by ring
    calc (3 * (k + 1) + 1) * (k * Nat.factorial (k - 1))
        ≤ 2 * k * ((3 * k + 1) * Nat.factorial (k - 1)) := h3k
      _ < 2 * k * (k * 2 ^ (k * (k - 1) / 2 - (k - 1))) :=
            Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 2 ^ (k - 1) * (k * 2 ^ (k * (k - 1) / 2 - (k - 1))) :=
            Nat.mul_le_mul_right _ h2p
      _ = k * (2 ^ (k * (k - 1) / 2 - (k - 1)) * 2 ^ (k - 1)) := by ring
      _ < (k + 1) * (2 ^ (k * (k - 1) / 2 - (k - 1)) * 2 ^ (k - 1)) :=
            Nat.mul_lt_mul_of_pos_right (by omega)
              (mul_pos (pow_pos (by decide : 0 < 2) _) (pow_pos (by decide : 0 < 2) _))

/-- Universal strict lower bound for complete graphs (`n ≥ 5`):
`(3 * n + 1) * (n - 1)! < 2 * maxDegCount (⊤ : SimpleGraph (Fin n))`. -/
theorem maxDegCount_completeGraph_gt_paper_formula :
    ∀ n : ℕ, 5 ≤ n →
      (3 * n + 1) * Nat.factorial (n - 1) < 2 * maxDegCount (⊤ : SimpleGraph (Fin n)) := by
  intro n hn
  by_cases hn5 : n = 5
  · subst hn5
    have h5 := le_maxDegCount_completeGraph_fin_five
    have hfac : (3 * 5 + 1) * Nat.factorial (5 - 1) = 384 := by decide
    omega
  · have hn6 : 6 ≤ n := by omega
    classical
    let m := Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet
    have hm_eq : m = n * (n - 1) / 2 := completeGraph_edgeSet_card n
    have hm_ge : 15 ≤ m := by
      rw [hm_eq]
      have : 30 ≤ n * (n - 1) := by
        calc 30 = 6 * 5 := by decide
          _ ≤ n * (n - 1) := Nat.mul_le_mul hn6 (by omega)
      omega
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
    rw [maxDegCount_def]
    simp_rw [edgeSetGraph_degree_eq_maxDegree_iff (⊤ : SimpleGraph (Fin n)) hconn (by omega)]
    let star : Fin n → Finset (⊤ : SimpleGraph (Fin n)).edgeSet := fun v ↦
      Finset.univ.filter fun e ↦ v ∈ (e : Sym2 (Fin n))
    have hstar_card : ∀ v : Fin n, (star v).card = n - 1 := by
      intro v
      have hcard_er : (Finset.univ.erase v).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_er]
      symm
      refine Finset.card_bij (fun w hw ↦ ⟨s(v, w), (Finset.mem_erase.mp hw).1.symm⟩)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun e he ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · have hw1v : w₁ ≠ v := (Finset.mem_erase.mp hw₁).1
        have hw2v : w₂ ≠ v := (Finset.mem_erase.mp hw₂).1
        have hval : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
        have hmem : w₁ ∈ s(v, w₂) := hval ▸ by simp
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · exact absurd h1 hw1v
        · exact h2
      · have hve := (Finset.mem_filter.mp he).2
        rcases e with ⟨ev, hev⟩; induction ev using Sym2.ind with | _ a b =>
        have hab : a ≠ b := hev
        rcases Sym2.mem_iff.mp hve with h1 | h2
        · subst h1
          exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, rfl⟩
        · subst h2
          exact ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩,
            Subtype.ext Sym2.eq_swap⟩
    have hstar_inter : ∀ u v : Fin n, u ≠ v → (star u ∪ star v).card = 2 * n - 3 := by
      intro u v huv
      have hinter : star u ∩ star v = {⟨s(u, v), huv⟩} := by
        ext e; simp only [star, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hv⟩; apply Subtype.ext
          rcases e with ⟨ev, hev⟩; induction ev using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
        · rintro rfl; exact ⟨by simp, by simp⟩
      have hcu := Finset.card_union_add_card_inter (star u) (star v)
      rw [hstar_card u, hstar_card v, hinter, Finset.card_singleton] at hcu
      omega
    let A : Fin n → Finset (Finset (⊤ : SimpleGraph (Fin n)).edgeSet) := fun v ↦
      Finset.univ.filter fun S ↦ star v ⊆ S
    have hA_card : ∀ v : Fin n, (A v).card = 2 ^ (m - (n - 1)) := fun v ↦ by
      rw [card_filter_superset_eq, hstar_card]
    have hA_inter : ∀ u v : Fin n, u ≠ v → (A u ∩ A v).card = 2 ^ (m - (2 * n - 3)) := by
      intro u v huv
      have heq : A u ∩ A v = Finset.univ.filter fun S : Finset (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          star u ∪ star v ⊆ S := by
        ext S; simp [A, Finset.union_subset_iff]
      rw [heq, card_filter_superset_eq, hstar_inter u v huv]
    have h2n3_le : 2 * n - 3 ≤ m := by
      rw [hm_eq]
      have h2m : 2 * (2 * n - 3) ≤ n * (n - 1) := by
        have : 5 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    have hbonf := bonferroni_biUnion (Finset.univ : Finset (Fin n)) A
    have hsum1 : ∑ v : Fin n, (A v).card = n * 2 ^ (m - (n - 1)) := by
      simp [hA_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum2 : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (A u ∩ A v).card =
        n * (n - 1) * 2 ^ (m - (2 * n - 3)) := by
      have hinner : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, (A u ∩ A v).card =
          (n - 1) * 2 ^ (m - (2 * n - 3)) := by
        intro u
        have hcongr : ∑ v ∈ Finset.univ.erase u, (A u ∩ A v).card =
            ∑ _ ∈ Finset.univ.erase u, 2 ^ (m - (2 * n - 3)) :=
          Finset.sum_congr rfl fun v hv ↦ hA_inter u v (Finset.mem_erase.mp hv).1.symm
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    rw [hsum1, hsum2] at hbonf
    have hexp_diff : m - (n - 1) = (m - (2 * n - 3)) + (n - 2) := by omega
    have hnm_le : n - 1 ≤ 2 ^ (n - 2) := sub_one_le_two_pow_sub_two hn6
    have hpow_rel : 2 ^ (m - (n - 1)) = 2 ^ (n - 2) * 2 ^ (m - (2 * n - 3)) := by
      rw [hexp_diff, pow_add, mul_comm]
    have hnn_le : n * (n - 1) * 2 ^ (m - (2 * n - 3)) ≤ n * 2 ^ (m - (n - 1)) := by
      rw [hpow_rel, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hnm_le)
    have hunion_lb : n * 2 ^ (m - (n - 1)) ≤ 2 * (Finset.univ.biUnion A).card := by omega
    have hunion_good : ∀ S ∈ Finset.univ.biUnion A, S.Nonempty ∧
        ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, S ≠ {e} →
          ∃ f ∈ S, (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e f := by
      intro S hS; rw [Finset.mem_biUnion] at hS; obtain ⟨v, _, hv⟩ := hS
      have hvsub : star v ⊆ S := (Finset.mem_filter.mp hv).2
      have hSne : S.Nonempty := by
        have hpos : 0 < (star v).card := by rw [hstar_card]; omega
        obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
        exact ⟨e₀, hvsub he₀⟩
      refine ⟨hSne, fun e _ ↦ ?_⟩
      rcases e with ⟨ev, hev⟩; induction ev using Sym2.ind with | _ x y =>
      have hxy : x ≠ y := hev
      by_cases hvxy : v ∈ s(x, y)
      · have hrem_pos : 0 < ((Finset.univ : Finset (Fin n)).erase x |>.erase y).card := by
          have h1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n)).erase x)
            (a := y)
          have h2 := Finset.card_erase_of_mem (Finset.mem_univ x)
          rw [Finset.card_univ, Fintype.card_fin] at h2
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem_pos
        have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
        have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have hwv : w ≠ v := fun h ↦ by
          subst h; rcases Sym2.mem_iff.mp hvxy with rfl | rfl
          · exact hwx rfl
          · exact hwy rfl
        refine ⟨⟨s(v, w), hwv.symm⟩,
          hvsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩), ?_⟩
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨fun h ↦ ?_, v, hvxy, by simp⟩
        have hval : s(v, w) = s(x, y) := congrArg Subtype.val h.symm
        have hmem : w ∈ s(x, y) := hval ▸ by simp
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact hwx rfl
        · exact hwy rfl
      · have hxv : x ≠ v := fun h ↦ hvxy (h ▸ by simp)
        refine ⟨⟨s(v, x), hxv.symm⟩,
          hvsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩), ?_⟩
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨fun h ↦ ?_, x, by simp, by simp⟩
        have hval : s(v, x) = s(x, y) := congrArg Subtype.val h.symm
        have hmem : v ∈ s(x, y) := hval ▸ by simp
        exact hvxy hmem
    have hGood_le : (Finset.univ.biUnion A).card ≤ (Finset.univ.filter fun S :
        NonemptySubset (⊤ : SimpleGraph (Fin n)).edgeSet ↦
          ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, S.1 ≠ {e} →
            ∃ f ∈ S.1, (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e f).card := by
      let GoodF := (Finset.univ : Finset (Finset (⊤ : SimpleGraph (Fin n)).edgeSet)).filter
        fun S ↦ S.Nonempty ∧ ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, S ≠ {e} →
          ∃ f ∈ S, (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e f
      have hbij : GoodF.card = (Finset.univ.filter fun S : NonemptySubset
          (⊤ : SimpleGraph (Fin n)).edgeSet ↦
            ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, S.1 ≠ {e} →
              ∃ f ∈ S.1, (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e f).card := by
        refine Finset.card_bij (fun S hS ↦ ⟨S, (Finset.mem_filter.mp hS).2.1⟩) (fun S hS ↦ ?_)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun S hS ↦ ?_)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩
        · exact ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2, (Finset.mem_filter.mp hS).2⟩,
            rfl⟩
      rw [← hbij]
      exact Finset.card_le_card fun S hS ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion_good S hS⟩
    have harith := paper_formula_lt_bonferroni_rhs n hn6
    rw [← hm_eq] at harith
    exact lt_of_lt_of_le harith (hunion_lb.trans (Nat.mul_le_mul_left 2 hGood_le))

/-- Universal refutation for complete graphs:
`2 * maxDegCount (⊤ : SimpleGraph (Fin n)) ≠ (3 * n + 1) * (n - 1)!` for all `n ≥ 2`. -/
theorem maxDegCount_completeGraph_ne :
    ∀ n : ℕ, 2 ≤ n →
      2 * maxDegCount (⊤ : SimpleGraph (Fin n)) ≠ (3 * n + 1) * Nat.factorial (n - 1) := by
  intro n hn
  by_cases h2 : n = 2
  · subst h2; rw [maxDegCount_completeGraph_fin_two]; decide
  · by_cases h3 : n = 3
    · subst h3; rw [maxDegCount_completeGraph_fin_three]; decide
    · by_cases h4 : n = 4
      · subst h4; rw [maxDegCount_completeGraph_fin_four]; decide
      · have h5 := maxDegCount_completeGraph_gt_paper_formula n (by omega)
        omega

/-- Standing-hypothesis non-vacuity for `⊤ : SimpleGraph (Fin 2)` and
`⊤ : SimpleGraph (Fin 5)`. -/
theorem nonvacuity_completeGraph_standing :
    ((⊤ : SimpleGraph (Fin 2)).Connected ∧ (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty) ∧
      ((⊤ : SimpleGraph (Fin 5)).Connected ∧ (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty) :=
  ⟨⟨SimpleGraph.connected_top, ⟨s(0, 1), by simp⟩⟩,
   ⟨SimpleGraph.connected_top, ⟨s(0, 1), by simp⟩⟩⟩

end CompleteGraphMaxDegCount

end

end Papers.arxiv_1507_02546
