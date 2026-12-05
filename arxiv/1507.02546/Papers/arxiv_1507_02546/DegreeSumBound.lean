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

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Degree-Sum Bound for Edge-Set Graphs

Formalizes `Thm-2.8` comparing degree sums of `setGraph G.edgeSet` and `edgeSetGraph G` for
connected finite graphs `G` with at least two edges, under standard Lean axioms.

## Main declarations

- `sum_degrees_setGraph_eq`, `sum_degrees_setGraph_eq_of_card_eq`, `lineGraph_connected`
- `sum_degrees_setGraph_lt_edgeSetGraph`, `sum_degrees_setGraph_lt_edgeSetGraph_of_card_eq`,
  `sum_degrees_setGraph_lt_edgeSetGraph_of_equiv` (`Thm-2.8`, `Edge_Set_Graphs_Sudev.tex:212-214`)
- `pathGraph_four_pointwise_degree_counterexample`: refutes the pointwise bound claimed at
  `Edge_Set_Graphs_Sudev.tex:220` at $S = \{s(0,1), s(2,3)\}$ on $P_4$ ($4 < 5$).
-/

namespace Papers.arxiv_1507_02546

open SimpleGraph Finset
open scoped Papers.arxiv_1507_02546

universe u

public section

section SetGraphDegreeSum

private lemma sum_degrees_add_offdiag_nonadj {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (∑ v : W, H.degree v) + (Finset.univ.filter fun p : W × W ↦
        p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2).card + Fintype.card W = Fintype.card W * Fintype.card W := by
  have hsum : ∑ v : W, (H.degree v + (Finset.univ.filter fun w : W ↦
      v ≠ w ∧ ¬ H.Adj v w).card + 1) = ∑ _v : W, Fintype.card W :=
    Finset.sum_congr rfl fun v _ ↦ by
      have ha := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := H.Adj v)
      have h2 : Finset.univ.filter (fun w ↦ ¬ H.Adj v w) =
          insert v (Finset.univ.filter fun w ↦ v ≠ w ∧ ¬ H.Adj v w) := by
        ext w; by_cases h : v = w <;> [(subst h; simp); simp [h, ne_comm.mp h]]
      rw [show Finset.univ.filter (H.Adj v) = H.neighborFinset v from by ext; simp,
        H.card_neighborFinset_eq_degree, h2, Finset.card_insert_of_notMem (by simp),
        Finset.card_univ] at ha; omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.card_filter] at hsum; rwa [Finset.card_filter, Fintype.sum_prod_type]

private lemma card_finset_pair_eq_add {W : Type*} [Fintype W]
    (F : Finset (Finset W × Finset W)) (h0L : ∀ T : Finset W, (∅, T) ∈ F)
    (h0R : ∀ S : Finset W, S.Nonempty → (S, ∅) ∈ F) :
    F.card = 2 ^ Fintype.card W + Fintype.card (NonemptySubset W) +
      (F.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty).card := by
  classical
  have hs1 := Finset.card_filter_add_card_filter_not (s := F) (p := fun p ↦ p.1 = ∅)
  have hs2 := Finset.card_filter_add_card_filter_not
    (s := F.filter fun p ↦ ¬ p.1 = ∅) (p := fun p ↦ p.2 = ∅)
  rw [Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ h1 _ h2 h ↦ Prod.ext ((Finset.mem_filter.mp h1).2.trans
        (Finset.mem_filter.mp h2).2.symm) h)
      (fun T _ ↦ ⟨(∅, T), Finset.mem_filter.mpr ⟨h0L T, rfl⟩, rfl⟩),
    Finset.card_univ, Fintype.card_finset] at hs1
  rw [Finset.card_bij (fun p h ↦ (⟨p.1, Finset.nonempty_iff_ne_empty.mpr
        (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩ : NonemptySubset W))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ h1 _ h2 h ↦ Prod.ext (congrArg Subtype.val h) ((Finset.mem_filter.mp h1).2.trans
        (Finset.mem_filter.mp h2).2.symm))
      (fun S _ ↦ ⟨(S.1, ∅), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨h0R S.1 S.2, S.2.ne_empty⟩, rfl⟩, rfl⟩),
    Finset.card_univ (α := NonemptySubset W),
    show (F.filter fun p ↦ ¬ p.1 = ∅).filter (fun p ↦ ¬ p.2 = ∅) =
      F.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty from by
        ext p; simp [Finset.nonempty_iff_ne_empty, and_assoc]] at hs2; omega

private lemma card_pair_nonempty_split {W : Type*} [Fintype W] [DecidableEq W]
    (R : SimpleGraph (NonemptySubset W)) [DecidableRel R.Adj] (F : Finset (Finset W × Finset W))
    (h0L : ∀ T : Finset W, (∅, T) ∈ F) (h0R : ∀ S : Finset W, S.Nonempty → (S, ∅) ∈ F)
    (hiff : ∀ S T : NonemptySubset W, S ≠ T → ((S.1, T.1) ∈ F ↔ ¬ R.Adj S T)) :
    2 ^ Fintype.card W + Fintype.card (NonemptySubset W) +
      ((F.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty).filter fun p ↦ p.1 = p.2).card +
      (Finset.univ.filter fun p : NonemptySubset W × NonemptySubset W ↦
        p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2).card = F.card := by
  classical
  have hsplit := card_finset_pair_eq_add F h0L h0R
  let F₂ := F.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty
  have hs3 := Finset.card_filter_add_card_filter_not (s := F₂) (p := fun p ↦ p.1 = p.2)
  have h_off : (Finset.univ.filter fun p : NonemptySubset W × NonemptySubset W ↦
      p.1 ≠ p.2 ∧ ¬ R.Adj p.1 p.2).card = (F₂.filter fun p ↦ ¬ p.1 = p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
      (fun ⟨S, T⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hiff S T hp.1).mpr hp.2, S.2, T.2⟩,
          fun h ↦ hp.1 (Subtype.ext h)⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1)
        (Subtype.ext (Prod.ext_iff.mp h).2))
      (fun ⟨S, T⟩ hp ↦ by
        simp only [F₂, Finset.mem_filter] at hp
        have hne : (⟨S, hp.1.2.1⟩ : NonemptySubset W) ≠ ⟨T, hp.1.2.2⟩ :=
          fun h ↦ hp.2 (congrArg Subtype.val h)
        exact ⟨(_, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, (hiff _ _ hne).mp hp.1.1⟩,
          rfl⟩)
  dsimp only [F₂] at hs3 h_off; omega

private lemma card_finset_disjoint_pairs (α : Type*) [Fintype α] [DecidableEq α] :
    (Finset.univ.filter fun p : Finset α × Finset α ↦ Disjoint p.1 p.2).card =
      3 ^ Fintype.card α := by
  let e : {p : Finset α × Finset α // Disjoint p.1 p.2} ≃ (α → Fin 3) :=
    { toFun := fun p a ↦ if a ∈ p.1.1 then 0 else if a ∈ p.1.2 then 1 else 2
      invFun := fun f ↦ ⟨(Finset.univ.filter (f · = 0), Finset.univ.filter (f · = 1)),
        Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp at h1 h2; omega⟩
      left_inv := fun ⟨⟨S, T⟩, hd⟩ ↦ Subtype.ext (Prod.ext
        (Finset.ext fun a ↦ by
          by_cases h1 : a ∈ S <;> [simp [h1]; (by_cases h2 : a ∈ T <;> simp [h1, h2])])
        (Finset.ext fun a ↦ by
          by_cases h1 : a ∈ S; · simp [h1, Finset.disjoint_left.mp hd h1]
          · by_cases h2 : a ∈ T <;> simp [h1, h2]))
      right_inv := fun f ↦ funext fun a ↦ by
        by_cases h0 : f a = 0
        · simp [h0]
        · by_cases h1 : f a = 1
          · simp [h1]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, h1, ↓reduceIte]
            exact Fin.ext (by have := (f a).isLt; omega) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private lemma card_offdiag_nonadj_setGraph (α : Type*) [Fintype α] [DecidableEq α] :
    (Finset.univ.filter fun p : NonemptySubset α × NonemptySubset α ↦
        p.1 ≠ p.2 ∧ ¬ (setGraph α).Adj p.1 p.2).card +
        2 ^ Fintype.card α + Fintype.card (NonemptySubset α) = 3 ^ Fintype.card α := by
  let D := Finset.univ.filter fun p : Finset α × Finset α ↦ Disjoint p.1 p.2
  have hs := card_pair_nonempty_split (setGraph α) D
    (fun T ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left T⟩)
    (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right S⟩)
    (fun S T h ↦ by simp [D, setGraph_adj, h])
  have h0 : (D.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty).filter (fun p ↦ p.1 = p.2) = ∅ := by
    ext ⟨S, T⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and, and_imp]
    rintro hd ⟨a, ha⟩ _ rfl
    exact Finset.disjoint_left.mp hd ha ha
  rw [h0, Finset.card_empty, card_finset_disjoint_pairs α] at hs; omega

/-- Exact additive identity for the sum of vertex degrees in `setGraph α`. -/
theorem sum_degrees_setGraph_eq (α : Type*) [Fintype α] [DecidableEq α] :
    (∑ S : NonemptySubset α, (setGraph α).degree S) +
        3 ^ Fintype.card α + 2 ^ Fintype.card α = 2 ^ (2 * Fintype.card α) + 1 := by
  have := sum_degrees_add_offdiag_nonadj (setGraph α); have := card_offdiag_nonadj_setGraph α
  have hcard : Fintype.card (NonemptySubset α) + 1 = 2 ^ Fintype.card α := by
    rw [card_nonemptySubset]; have : 1 ≤ 2 ^ Fintype.card α := Nat.one_le_two_pow; omega
  rw [pow_mul']; nlinarith

/-- Any two finite types of the same cardinality produce the same degree sum in `setGraph`. -/
theorem sum_degrees_setGraph_eq_of_card_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (h : Fintype.card α = Fintype.card β) :
    ∑ S : NonemptySubset α, (setGraph α).degree S =
      ∑ S : NonemptySubset β, (setGraph β).degree S := by
  have ha := sum_degrees_setGraph_eq α; have hb := sum_degrees_setGraph_eq β; rw [h] at ha; omega

end SetGraphDegreeSum

section NonAdjacentPairs

private noncomputable def noAdjPairFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) : Finset (Finset W × Finset W) := by
  classical exact Finset.univ.filter fun p ↦ ∀ x ∈ p.1, ∀ y ∈ p.2, ¬ H.Adj x y

private lemma mem_noAdjPairFinset {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {p : Finset W × Finset W} :
    p ∈ noAdjPairFinset H ↔ ∀ x ∈ p.1, ∀ y ∈ p.2, ¬ H.Adj x y := by
  classical simp [noAdjPairFinset]

private lemma noAdjPairFinset_card_congr {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : (noAdjPairFinset H₁).card = (noAdjPairFinset H₂).card := by
  classical
  rw [← Fintype.card_coe (noAdjPairFinset H₁), ← Fintype.card_coe (noAdjPairFinset H₂)]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr
    (Equiv.finsetCongr e.toEquiv) (Equiv.finsetCongr e.toEquiv)) fun ⟨_, _⟩ ↦ ?_)
  simp only [mem_noAdjPairFinset, Equiv.prodCongr_apply, Equiv.finsetCongr_apply, Prod.map_apply,
    Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h x hx y hy ↦ h x hx y hy ∘ e.map_rel_iff.mp,
    fun h x hx y hy ↦ h x hx y hy ∘ e.map_rel_iff.mpr⟩

private lemma noAdjPairFinset_card_anti {W : Type*} [Fintype W] [DecidableEq W]
    {H₁ H₂ : SimpleGraph W} (h : H₁ ≤ H₂) :
    (noAdjPairFinset H₂).card ≤ (noAdjPairFinset H₁).card :=
  Finset.card_le_card fun _ hp ↦
    mem_noAdjPairFinset.mpr fun x hx y hy hadj ↦ mem_noAdjPairFinset.mp hp x hx y hy (h hadj)

private lemma noAdjPairFinset_card_split {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (p : W → Prop) [DecidablePred p] :
    (noAdjPairFinset H).card ≤ (noAdjPairFinset (H.induce {w : W | p w})).card *
        (noAdjPairFinset (H.induce {w : W | ¬ p w})).card := by
  rw [← Finset.card_product]; refine Finset.card_le_card_of_injOn
    (fun q ↦ ((q.1.subtype p, q.2.subtype p), (q.1.subtype (¬ p ·), q.2.subtype (¬ p ·))))
    (fun q hq ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, mem_noAdjPairFinset, Finset.mem_subtype]
        at hq ⊢
      exact ⟨fun x hx y hy ↦ hq x.1 hx y.1 hy, fun x hx y hy ↦ hq x.1 hx y.1 hy⟩)
    (fun _ _ _ _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      obtain ⟨h1a, h1b⟩ := Prod.ext_iff.mp h1; obtain ⟨h2a, h2b⟩ := Prod.ext_iff.mp h2
      refine Prod.ext ?_ ?_ <;> ext w <;> by_cases hw : p w <;>
        [simpa using Finset.ext_iff.mp h1a ⟨w, hw⟩; simpa using Finset.ext_iff.mp h2a ⟨w, hw⟩;
         simpa using Finset.ext_iff.mp h1b ⟨w, hw⟩; simpa using Finset.ext_iff.mp h2b ⟨w, hw⟩])

private lemma two_pow_add_sub_add_le_three_pow {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m + (2 ^ m - 1) + m ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k _ _ => rw [pow_succ, pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega

private lemma noAdjPairFinset_top_card_le {U : Type*} [Fintype U] [DecidableEq U]
    (hU : 2 ≤ Fintype.card U) :
    (noAdjPairFinset (⊤ : SimpleGraph U)).card ≤ 3 ^ Fintype.card U := by
  let F := noAdjPairFinset (⊤ : SimpleGraph U)
  have hsplit := card_finset_pair_eq_add F
    (fun T ↦ mem_noAdjPairFinset.mpr fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun S _ ↦ mem_noAdjPairFinset.mpr fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
  have h3 : (F.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty).card ≤ Fintype.card U := by
    refine (Finset.card_le_card (t := Finset.univ.image fun u : U ↦ ({u}, {u}))
      fun p hp ↦ ?_).trans (Finset.card_image_le.trans (by simp))
    obtain ⟨hpF, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hp
    have hno := mem_noAdjPairFinset.mp hpF
    obtain rfl : u = v := by_contra fun h ↦ hno u hu v hv h
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, Prod.ext
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun z hz ↦ by_contra (hno z hz u hv)⟩).symm
      (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hv, fun z hz ↦ by_contra fun h ↦ hno u hu z hz (Ne.symm h)⟩).symm⟩
  have := card_nonemptySubset U; have := two_pow_add_sub_add_le_three_pow hU
  dsimp only [F] at hsplit h3; omega

private lemma degree_pos_of_connected_nontrivial {W : Type*} [Fintype W] [Nontrivial W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected) (u : W) : 0 < H.degree u := by
  obtain ⟨v, hv⟩ := exists_ne u; obtain ⟨w⟩ := hH u v
  exact (w.adj_snd (Walk.not_nil_of_ne hv.symm)).degree_pos_left

private lemma noAdjPairFinset_pathGraph_three_card :
    (noAdjPairFinset (pathGraph 3)).card = 25 := by
  rw [show noAdjPairFinset (pathGraph 3) = Finset.univ.filter (fun p : Finset (Fin 3) ×
      Finset (Fin 3) ↦ ∀ x ∈ p.1, ∀ y ∈ p.2, ¬ ((x : ℕ) + 1 = y ∨ (y : ℕ) + 1 = x))
    from Finset.ext fun p ↦ by simp [mem_noAdjPairFinset, pathGraph_adj]]; decide

private lemma noAdjPairFinset_card_le_three_pow_of_card_eq_three {U : Type*} [Fintype U]
    [DecidableEq U] (H : SimpleGraph U)
    (hH : H.Connected) (hcard : Fintype.card U = 3) : (noAdjPairFinset H).card ≤ 3 ^ 3 := by
  classical
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : U, 2 ≤ H.degree v₁ := by
    by_contra! hle; have := H.sum_degrees_eq_twice_card_edges
    have h1 u : H.degree u = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (hle u)) (degree_pos_of_connected_nontrivial hH u)
    simp [h1, hcard] at this; omega
  rw [← H.card_neighborFinset_eq_degree] at hv₁
  obtain ⟨v₀, hv₀, v₂, hv₂, h02⟩ := Finset.one_lt_card.mp hv₁
  rw [mem_neighborFinset] at hv₀ hv₂
  let φ : Fin 3 ≃ U := Equiv.ofBijective ![v₀, v₁, v₂]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp at hij <;>
        (first | rfl | exact absurd hij hv₀.ne' | exact absurd hij h02 |
          exact absurd hij hv₀.ne'.symm | exact absurd hij hv₂.ne'.symm |
          exact absurd hij h02.symm | exact absurd hij hv₂.ne'), by simp [hcard]⟩)
  have hle : pathGraph 3 ≤ H.comap φ := fun i j hij ↦ by
    rw [comap_adj]; fin_cases i <;> fin_cases j <;> simp only [pathGraph_adj] at hij
    all_goals first | (exfalso; revert hij; decide) |
      exact hv₀.symm | exact hv₀ | exact hv₂ | exact hv₂.symm
  rw [← noAdjPairFinset_card_congr (H₁ := H.comap φ) { toEquiv := φ, map_rel_iff' := Iff.rfl }]
  exact (noAdjPairFinset_card_anti hle).trans
    (by rw [noAdjPairFinset_pathGraph_three_card]; decide)

end NonAdjacentPairs

section LineGraphDecomposition

private lemma lineGraph_connected_of_cover {V W : Type*} {G : SimpleGraph V}
    (hne : Nonempty G.edgeSet) {ι : W ↪ V} {H : SimpleGraph W} (hH : H.Connected)
    (hmap : ∀ a b : W, H.Adj a b → G.Adj (ι a) (ι b))
    (hcover : ∀ u v : V, G.Adj u v → u ∈ Set.range ι) : G.lineGraph.Connected := by
  classical
  have := hne; refine Connected.mk fun e₁ e₂ ↦ ?_
  have hstep {ex ey : G.edgeSet} {z : V} (hx : z ∈ (ex : Sym2 V)) (hy : z ∈ (ey : Sym2 V)) :
      G.lineGraph.Reachable ex ey := if heq : ex = ey then heq ▸ Reachable.refl _ else
    Adj.reachable (lineGraph_adj_iff_exists.mpr ⟨heq, z, hx, hy⟩)
  have hend (e : G.edgeSet) : ∃ a : W, ι a ∈ (e : Sym2 V) := by
    rcases e with ⟨ev, he⟩; induction ev using Sym2.ind with | _ u v =>
    obtain ⟨a, ha⟩ := hcover u v (G.mem_edgeSet.mp he); exact ⟨a, ha ▸ Sym2.mem_mk_left u v⟩
  obtain ⟨a₁, ha₁⟩ := hend e₁; obtain ⟨a₂, ha₂⟩ := hend e₂; obtain ⟨w⟩ := hH a₁ a₂
  have hwalk {x y : W} (p : H.Walk x y) : ∀ ex ey : G.edgeSet,
      ι x ∈ (ex : Sym2 V) → ι y ∈ (ey : Sym2 V) → G.lineGraph.Reachable ex ey := by
    induction p with
    | @nil _ => exact fun _ _ hx hy ↦ hstep hx hy
    | @cons x y _ hxy _ ih =>
      intro ex ey hx hz; exact (hstep hx (Sym2.mem_mk_left (ι x) (ι y))).trans
        (ih ⟨s(ι x, ι y), hmap x y hxy⟩ ey (Sym2.mem_mk_right (ι x) (ι y)) hz)
  exact hwalk w e₁ e₂ ha₁ ha₂

/-- For every connected graph `G` with at least one edge, `G.lineGraph` is connected. -/
theorem lineGraph_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hne : Nonempty G.edgeSet) : G.lineGraph.Connected :=
  lineGraph_connected_of_cover hne (ι := .refl V) hconn (fun _ _ h ↦ h) (fun u _ _ ↦ ⟨u, rfl⟩)

private lemma adj_of_two_mem_edge {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {x y : V} (hne : x ≠ y) (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) : G.Adj x y := by
  rcases e with ⟨ev, hev⟩; induction ev using Sym2.ind with | _ u v =>
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
  exacts [absurd rfl hne, hev, hev.symm, absurd rfl hne]

private lemma activeSubgraph_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.lineGraph.Connected)
    (hne : G.edgeFinset.Nonempty) : (G.induce {v : V | 0 < G.degree v}).Connected := by
  classical
  let V₀ : Set V := {v : V | 0 < G.degree v}
  have : Nonempty V₀ := by
    obtain ⟨e₀, he₀⟩ := hne; induction e₀ using Sym2.ind with | _ u _ =>
    exact ⟨⟨u, (G.mem_edgeFinset.mp he₀).degree_pos_left⟩⟩
  have hinc (w : V₀) : ∃ ew : G.edgeSet, w.1 ∈ (ew : Sym2 V) := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [G.card_incidenceFinset_eq_degree]; exact w.2)
    exact ⟨⟨e, (G.mem_incidenceFinset.mp he).1⟩, (G.mem_incidenceFinset.mp he).2⟩
  have hstep (e : G.edgeSet) (x y : V₀) (hx : x.1 ∈ (e : Sym2 V)) (hy : y.1 ∈ (e : Sym2 V)) :
      (G.induce V₀).Reachable x y := if hxy : x = y then hxy ▸ Reachable.refl x else
    Adj.reachable (induce_adj.mpr (adj_of_two_mem_edge (Subtype.val_injective.ne hxy) hx hy))
  refine Connected.mk fun a b ↦ ?_
  obtain ⟨ea, ha⟩ := hinc a; obtain ⟨eb, hb⟩ := hinc b; obtain ⟨w⟩ := hconn ea eb
  have hwalk {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂) : ∀ x y : V₀,
      x.1 ∈ (e₁ : Sym2 V) → y.1 ∈ (e₂ : Sym2 V) → (G.induce V₀).Reachable x y := by
    induction p with
    | @nil e => exact hstep e
    | @cons e₁ _ _ hadj _ ih =>
      intro x y hx hy; obtain ⟨_, z, hz1, hz2⟩ := lineGraph_adj_iff_exists.mp hadj
      have hz : 0 < G.degree z := by
        rcases e₁ with ⟨ev, hev⟩; induction ev using Sym2.ind with | _ u v =>
        rcases Sym2.mem_iff.mp hz1 with rfl | rfl <;> [(exact (G.mem_edgeSet.mp
          hev).degree_pos_left); (exact (G.mem_edgeSet.mp hev).degree_pos_right)]
      exact (hstep e₁ x ⟨z, hz⟩ hx hz1).trans (ih ⟨z, hz⟩ y hz2 hy)
  exact hwalk w a b ha hb

private lemma isTree_existsUnique_parent {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (r z : W) (hz : z ≠ r) :
    ∃! p : W, T.Adj p z ∧ T.dist r p + 1 = T.dist r z := by
  classical
  obtain ⟨w, _, _⟩ := hT.connected.exists_path_of_dist r z
  have hnil : ¬ w.Nil := Walk.not_nil_of_ne hz.symm
  have hpen_dist : T.dist r w.penultimate + 1 = T.dist r z := by
    have htail : T.dist r w.penultimate ≤ w.reverse.tail.length := by
      rw [SimpleGraph.dist_comm]
      exact (dist_le (w.reverse.tail.copy (Walk.snd_reverse w) rfl)).trans_eq
        (Walk.length_copy _ _ _)
    have := Walk.length_reverse w ▸ w.reverse.length_tail_add_one (by simpa using hnil)
    rcases hT.dist_eq_dist_add_one_of_adj r (w.adj_penultimate hnil) with h | h <;> omega
  refine ⟨w.penultimate, ⟨w.adj_penultimate hnil, hpen_dist⟩, fun p ⟨hp_adj, hp_dist⟩ ↦ ?_⟩
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist r p
  obtain ⟨q', hq'_path, hq'_len⟩ := hT.connected.exists_path_of_dist r w.penultimate
  have hnz {u} (p₀ : T.Walk r u) (_ : p₀.length = T.dist r u) (_ : T.dist r u + 1 = T.dist r z)
      (hm : z ∈ p₀.support) : False := by
    have := dist_le (p₀.takeUntil z hm); have := p₀.length_takeUntil_le_length hm; omega
  simpa only [← Walk.snd_reverse, Walk.reverse_concat, Walk.snd_cons] using
    congrArg Walk.penultimate (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r z).elim
      ⟨_, hq_path.concat (hnz q hq_len hp_dist) hp_adj⟩
      ⟨_, hq'_path.concat (hnz q' hq'_len hpen_dist) (w.adj_penultimate hnil)⟩))

private lemma isTree_degree_eq_one_of_max_dist {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (r z : W)
    (hz_pos : 0 < T.dist r z) (hz_max : ∀ w : W, T.dist r w ≤ T.dist r z) :
    T.degree z = 1 := by
  classical
  obtain ⟨p, ⟨hp_adj, _⟩, hp_uniq⟩ :=
    isTree_existsUnique_parent hT r z (fun h ↦ by simp [h] at hz_pos)
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨p, hp_adj.symm, fun y hy_adj ↦ hp_uniq y ⟨hy_adj.symm, ?_⟩⟩
  rcases hT.dist_eq_dist_add_one_of_adj r hy_adj with h1 | h2 <;>
    [omega; (have := hz_max y; omega)]

private lemma eq_of_degree_eq_one_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} (hdeg : G.degree u = 1) (hv : G.Adj u v)
    (hw : G.Adj u w) : v = w := by
  obtain ⟨_, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact (hu v hv).trans (hu w hw).symm

private lemma exists_two_adj_of_mem_support_isPath {W : Type*} {T : SimpleGraph W}
    {r v y : W} {P : T.Walk r v} (hP : P.IsPath) (hy : y ∈ P.support)
    (hyr : y ≠ r) (hyv : y ≠ v) :
    ∃ a b : W, a ≠ b ∧ T.Adj y a ∧ T.Adj y b ∧ a ∈ P.support ∧ b ∈ P.support := by
  obtain ⟨p₁, p₂, happ⟩ := Walk.mem_support_iff_exists_append.mp hy
  have hnil₁ : ¬ p₁.Nil := Walk.not_nil_of_ne hyr.symm
  have hnil₂ : ¬ p₂.Nil := Walk.not_nil_of_ne hyv
  have hsupp : P.support = p₁.support ++ p₂.support.tail := by rw [happ, Walk.support_append]
  have hnodup := hsupp ▸ hP.support_nodup
  have ha := p₁.getVert_mem_support (p₁.length - 1); have hb := p₂.snd_mem_tail_support hnil₂
  exact ⟨p₁.penultimate, p₂.snd, fun h ↦ (List.nodup_append.mp hnodup).2.2 _ ha _ hb h,
    (p₁.adj_penultimate hnil₁).symm, p₂.adj_snd hnil₂,
    hsupp ▸ List.mem_append_left _ ha, hsupp ▸ List.mem_append_right _ hb⟩

private lemma isPath_ne_endpoints_imp_not_mem {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {r v z : W} {P : T.Walk r v}
    (hP : P.IsPath) (hz_deg : T.degree z = 1) (hzr : z ≠ r) (hzv : z ≠ v) :
    z ∉ P.support := fun hz ↦ by
  obtain ⟨a, b, hne, ha, hb, _, _⟩ := exists_two_adj_of_mem_support_isPath hP hz hzr hzv
  exact hne (eq_of_degree_eq_one_adj hz_deg ha hb)

private lemma induce_connected_from_root {W : Type*} {T : SimpleGraph W}
    {S : Set W} {r : W} (hr : r ∈ S)
    (hpaths : ∀ v ∈ S, ∃ P : T.Walk r v, ∀ z ∈ P.support, z ∈ S) : (T.induce S).Connected := by
  have : Nonempty S := ⟨⟨r, hr⟩⟩; refine Connected.mk fun a b ↦ ?_
  obtain ⟨Pa, hPa⟩ := hpaths a.1 a.2; obtain ⟨Pb, hPb⟩ := hpaths b.1 b.2
  exact (Reachable.symm ⟨Pa.induce S hPa⟩).trans ⟨Pb.induce S hPb⟩

private lemma noAdjPairFinset_lineGraph_le_of_hub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : 2 ≤ G.edgeFinset.card)
    (v : V) (hv : ∀ e : G.edgeSet, v ∈ (e : Sym2 V)) :
    (noAdjPairFinset G.lineGraph).card ≤ 3 ^ G.edgeFinset.card := by
  classical
  have htop : G.lineGraph = ⊤ := by
    ext e₁ e₂; simp only [top_adj, ne_eq]
    exact ⟨fun h ↦ h.ne, fun h ↦ lineGraph_adj_iff_exists.mpr ⟨h, v, hv e₁, hv e₂⟩⟩
  rw [htop, G.edgeFinset_card]; exact noAdjPairFinset_top_card_le (by rwa [← G.edgeFinset_card])

private lemma noAdjPairFinset_lineGraph_le_of_clique_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS_sub : S ⊆ G.edgeFinset) (hS_card : 2 ≤ S.card) (hS_hub : ∃ v : V, ∀ e ∈ S, v ∈ e) :
    (noAdjPairFinset G.lineGraph).card ≤
      3 ^ S.card * (noAdjPairFinset (G.deleteEdges (S : Set (Sym2 V))).lineGraph).card := by
  classical
  let iso : G.lineGraph.induce {e : G.edgeSet | ¬ (e : Sym2 V) ∈ S} ≃g
      (G.deleteEdges (S : Set (Sym2 V))).lineGraph :=
    { toFun := fun ⟨⟨e, he⟩, hn⟩ ↦ ⟨e, (G.edgeSet_deleteEdges _).symm ▸ ⟨he, hn⟩⟩
      invFun := fun ⟨e, he⟩ ↦ let h := (G.edgeSet_deleteEdges _) ▸ he; ⟨⟨e, h.1⟩, h.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [lineGraph_adj_iff_exists] }
  have hcard_S : Fintype.card {e : G.edgeSet | (e : Sym2 V) ∈ S} = S.card :=
    (Finset.card_univ (α := {e : G.edgeSet | (e : Sym2 V) ∈ S})).symm.trans (Finset.card_bij
      (fun e _ ↦ (e.1 : Sym2 V)) (fun e _ ↦ e.2) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun e he ↦ ⟨⟨⟨e, G.mem_edgeFinset.mp (hS_sub he)⟩, he⟩, Finset.mem_univ _, rfl⟩))
  have htop : G.lineGraph.induce {e : G.edgeSet | (e : Sym2 V) ∈ S} = ⊤ := by
    ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩; obtain ⟨v, hv⟩ := hS_hub
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun h ↦ h.ne, fun h ↦ lineGraph_adj_iff_exists.mpr ⟨h, v, hv _ he₁, hv _ he₂⟩⟩
  have h1 := noAdjPairFinset_card_split G.lineGraph (fun e : G.edgeSet ↦ (e : Sym2 V) ∈ S)
  rw [noAdjPairFinset_card_congr iso, htop] at h1
  exact h1.trans (Nat.mul_le_mul_right _
    (hcard_S ▸ noAdjPairFinset_top_card_le (hcard_S ▸ hS_card)))

private lemma noAdjPairFinset_lineGraph_le_of_tree_delete {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.lineGraph.Connected) (hn4 : 4 ≤ G.edgeFinset.card)
    {S : Finset (Sym2 V)} (hS_sub : S ⊆ G.edgeFinset) (hS_card : 2 ≤ S.card)
    (hS_hub : ∃ v : V, ∀ e ∈ S, v ∈ e) {T : SimpleGraph {v : V | 0 < G.degree v}}
    (hT_le : T ≤ G.induce {v : V | 0 < G.degree v})
    (hG₁_ne : (G.deleteEdges (S : Set (Sym2 V))).edgeFinset.Nonempty)
    {U : Set {v : V | 0 < G.degree v}} (hU_conn : (T.induce U).Connected)
    (hsurv : ∀ a b : U, T.Adj a.1 b.1 → s(a.1.1, b.1.1) ∉ S)
    (hcov : ∀ u v : V, G.Adj u v → s(u, v) ∉ S →
      ∃ hu : 0 < G.degree u, (⟨u, hu⟩ : {v : V | 0 < G.degree v}) ∈ U)
    (ih : ∀ m < G.edgeFinset.card, 2 ≤ m → ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.lineGraph.Connected → H.edgeFinset.card = m →
      (noAdjPairFinset H.lineGraph).card ≤ 3 ^ m) :
    (noAdjPairFinset G.lineGraph).card ≤ 3 ^ G.edgeFinset.card := by
  classical
  let G₁ := G.deleteEdges (S : Set (Sym2 V)); have hG₁_edges := G.edgeFinset_deleteEdges S
  have hG₁_card_add : G₁.edgeFinset.card + S.card = G.edgeFinset.card := by
    rw [hG₁_edges, Finset.card_sdiff_of_subset hS_sub,
      Nat.sub_add_cancel (Finset.card_le_card hS_sub)]
  obtain ⟨e0, he0⟩ := hG₁_ne; have : 0 < G₁.edgeFinset.card := Finset.card_pos.mpr ⟨e0, he0⟩
  by_cases hG₁_two : 2 ≤ G₁.edgeFinset.card
  · have hG₁_conn := lineGraph_connected_of_cover ⟨⟨e0, G₁.mem_edgeFinset.mp he0⟩⟩
      (ι := ⟨fun w : U ↦ w.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩) hU_conn
      (fun a b hab ↦ deleteEdges_adj.mpr ⟨hT_le hab, hsurv a b hab⟩) fun u v huv ↦
        let ⟨h1, h2⟩ := deleteEdges_adj.mp huv; let ⟨hu, hU⟩ := hcov u v h1 h2
        ⟨⟨⟨u, hu⟩, hU⟩, rfl⟩
    exact (noAdjPairFinset_lineGraph_le_of_clique_split G hS_sub hS_card hS_hub).trans
      ((Nat.mul_le_mul_left _ (ih G₁.edgeFinset.card (by omega) hG₁_two G₁ hG₁_conn rfl)).trans_eq
        (by rw [← pow_add, Nat.add_comm, hG₁_card_add]))
  · obtain ⟨e_last, he_last⟩ := Finset.card_eq_one.mp (by omega : G₁.edgeFinset.card = 1)
    have hl := Finset.mem_sdiff.mp (hG₁_edges ▸ he_last ▸ Finset.mem_singleton_self _)
    obtain ⟨e_any, he_any⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨w⟩ := hconn ⟨e_last, G.mem_edgeFinset.mp hl.1⟩
      ⟨e_any, G.mem_edgeFinset.mp (hS_sub he_any)⟩
    have hsnd := w.adj_snd (Walk.not_nil_of_ne fun h ↦ hl.2 (Subtype.mk.inj h ▸ he_any))
    let e_bridge := w.snd.1
    have hb : e_bridge ∈ S := by_contra fun hn ↦ hsnd.ne (Subtype.ext (Finset.mem_singleton.mp
      (he_last ▸ hG₁_edges.symm ▸ Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr w.snd.2, hn⟩)).symm)
    obtain ⟨_, v₀, hv₀_l, hv₀_b⟩ := lineGraph_adj_iff_exists.mp hsnd
    obtain ⟨vS, hvS⟩ := hS_hub; let S₁ := S.erase e_bridge; let G₂ := G.deleteEdges (S₁ : Set _)
    have hG₂_eq : G₂.edgeFinset = {e_bridge, e_last} := by
      ext e; have h1 := Finset.ext_iff.mp (hG₁_edges ▸ he_last : G.edgeFinset \ S = {e_last}) e
      simp only [G₂, G.edgeFinset_deleteEdges, S₁, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_erase] at h1 ⊢
      by_cases h : e = e_bridge <;> [simp [h, hS_sub hb]; tauto]
    have hG₂_card : G₂.edgeFinset.card = 2 := by
      rw [hG₂_eq, Finset.card_pair fun h ↦ hsnd.ne (Subtype.ext h.symm)]
    have hG₂_le := noAdjPairFinset_lineGraph_le_of_hub G₂ hG₂_card.ge v₀ fun e ↦ by
      rcases Finset.mem_insert.mp (hG₂_eq ▸ G₂.mem_edgeFinset.mpr e.2) with h | h <;>
        [exact h ▸ hv₀_b; exact Finset.mem_singleton.mp h ▸ hv₀_l]
    have hS₁ : S₁.card + 2 = G.edgeFinset.card := by rw [Finset.card_erase_of_mem hb]; omega
    exact (noAdjPairFinset_lineGraph_le_of_clique_split G
      ((Finset.erase_subset _ _).trans hS_sub) (by change 2 ≤ S₁.card; omega)
      ⟨vS, fun e he ↦ hvS e (Finset.erase_subset _ _ he)⟩).trans
      ((Nat.mul_le_mul_left _ hG₂_le).trans_eq (by rw [hG₂_card, ← pow_add, hS₁]))

private lemma noAdjPairFinset_lineGraph_card_le_aux (n : ℕ) :
    2 ≤ n → ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.lineGraph.Connected → G.edgeFinset.card = n →
      (noAdjPairFinset G.lineGraph).card ≤ 3 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn V _ _ G _ hconn hcard; classical
    by_cases hn2 : n = 2
    · subst hn2; have hcard_e : Fintype.card G.edgeSet = 2 := by rw [← G.edgeFinset_card, hcard]
      have htop : G.lineGraph = ⊤ := by
        ext e₁ e₂; simp only [top_adj, ne_eq]; refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
        obtain ⟨w⟩ := hconn e₁ e₂; have hadj := w.adj_snd (Walk.not_nil_of_ne hne)
        have : w.snd = e₂ := by_contra fun h2 ↦ by
          have := hcard_e ▸ Finset.card_le_univ ({e₁, e₂, w.snd} : Finset G.edgeSet)
          rw [Finset.card_insert_of_notMem (by simp [hne, hadj.ne]),
            Finset.card_pair (Ne.symm h2)] at this; omega
        rwa [← this]
      rw [htop, ← hcard_e]; exact noAdjPairFinset_top_card_le (by omega)
    by_cases hn3 : n = 3
    · subst hn3; exact noAdjPairFinset_card_le_three_pow_of_card_eq_three G.lineGraph hconn
        (by rw [← G.edgeFinset_card, hcard])
    subst hcard; have hn4 : 4 ≤ G.edgeFinset.card := by omega
    let V₀Set : Set V := {v : V | 0 < G.degree v}; let G_act : SimpleGraph V₀Set := G.induce V₀Set
    have hG_act_conn := activeSubgraph_connected G hconn (Finset.card_pos.mp (by omega))
    have hcard_act_edges : G_act.edgeFinset.card = G.edgeFinset.card := Finset.card_bij
      (fun e _ ↦ e.map Subtype.val)
      (fun e he ↦ by induction e using Sym2.ind; simpa [G_act] using he)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        have h := G.mem_edgeFinset.mp he
        exact ⟨s(⟨u, h.degree_pos_left⟩, ⟨v, h.degree_pos_right⟩), by simpa, rfl⟩)
    have hV₀_three : 3 ≤ Fintype.card V₀Set := by
      by_contra! hle; have := G_act.sum_degrees_eq_twice_card_edges
      have hle2 := Finset.sum_le_sum (s := Finset.univ) fun (u : V₀Set) _ ↦
        (by have := G_act.degree_lt_card_verts u; omega : G_act.degree u ≤ 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hle2; omega
    have : Nontrivial V₀Set := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨T, hT_le, hT⟩ := hG_act_conn.exists_isTree_le
    let r : V₀Set := hT.connected.nonempty.some
    obtain ⟨x_max, _, hx_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset V₀Set) (T.dist r) Finset.univ_nonempty
    let S_max : Finset V₀Set := Finset.univ.filter fun z ↦ T.dist r z = T.dist r x_max
    have hD_pos : 0 < T.dist r x_max := let ⟨y, hy⟩ := exists_ne r
      (hT.connected.pos_dist_of_ne hy.symm).trans_le (hx_max y (Finset.mem_univ y))
    have hT_deg_le_G (v : V₀Set) : T.degree v ≤ G.degree v.1 := by
      rw [← T.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ by
        simp only [Finset.mem_coe, mem_neighborFinset] at hw ⊢; exact hT_le hw)
        fun _ _ _ _ h ↦ Subtype.ext h
    have hT_deg_max z (hz : z ∈ S_max) : T.degree z = 1 :=
      isTree_degree_eq_one_of_max_dist hT r z ((Finset.mem_filter.mp hz).2 ▸ hD_pos)
        (fun w ↦ (Finset.mem_filter.mp hz).2 ▸ hx_max w (Finset.mem_univ w))
    by_cases hcase1 : ∃ x ∈ S_max, 2 ≤ G.degree x.1
    · obtain ⟨x, hx_mem, hx_deg⟩ := hcase1; let S_x := G.incidenceFinset x.1
      have hT_ind_conn :=
        hT.connected.induce_compl_singleton_of_degree_eq_one (hT_deg_max x hx_mem)
      have hsurv : ∀ a b : ({x}ᶜ : Set V₀Set), T.Adj a.1 b.1 → s(a.1.1, b.1.1) ∉ S_x :=
        fun a b _ hm ↦ by rcases Sym2.mem_iff.mp (G.mem_incidenceFinset.mp hm).2 with h | h <;>
          [(exact a.2 (Subtype.ext h.symm)); (exact b.2 (Subtype.ext h.symm))]
      have hG₁_ne : (G.deleteEdges (S_x : Set (Sym2 V))).edgeFinset.Nonempty := by
        have : Nontrivial ({x}ᶜ : Set V₀Set) := Fintype.one_lt_card_iff_nontrivial.mp (by
          change 2 ≤ Fintype.card {w : V₀Set // ¬ w = x}
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
        obtain ⟨a, c, hc⟩ := exists_pair_ne ({x}ᶜ : Set V₀Set); obtain ⟨w⟩ := hT_ind_conn a c
        have hadj := w.adj_snd (Walk.not_nil_of_ne hc)
        exact ⟨s(a.1.1, w.snd.1.1), (G.deleteEdges _).mem_edgeFinset.mpr
          (deleteEdges_adj.mpr ⟨(hT_le hadj : G.Adj _ _), hsurv _ _ hadj⟩)⟩
      exact noAdjPairFinset_lineGraph_le_of_tree_delete G hconn hn4 (G.incidenceFinset_subset x.1)
        (by rwa [G.card_incidenceFinset_eq_degree])
        ⟨x.1, fun e he ↦ (G.mem_incidenceFinset.mp he).2⟩ hT_le hG₁_ne hT_ind_conn hsurv
        (fun u v huv hnot ↦ ⟨huv.degree_pos_left, fun h ↦ hnot (G.mem_incidenceFinset.mpr
          ⟨huv, Sym2.mem_iff.mpr (Or.inl (congrArg Subtype.val h).symm)⟩)⟩) ih
    · push Not at hcase1
      have hG_deg_max z (hz : z ∈ S_max) : G.degree z.1 = 1 := by
        have := degree_pos_of_connected_nontrivial hT.connected z
        have := hT_deg_le_G z; have := hcase1 z hz; omega
      have hx_mem : x_max ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hxr : x_max ≠ r := fun h ↦ by rw [← h, SimpleGraph.dist_self] at hD_pos; omega
      obtain ⟨p, ⟨hp_adj, hp_dist⟩, _⟩ := isTree_existsUnique_parent hT r x_max hxr
      by_cases hpr : p = r
      · have : T.dist r p = 0 := by rw [hpr, SimpleGraph.dist_self]
        exact noAdjPairFinset_lineGraph_le_of_hub G (by omega) r.1 fun ⟨e, he⟩ ↦ by
          induction e using Sym2.ind with | _ u v =>
          have huv := G.mem_edgeSet.mp he
          by_cases hur : u = r.1; · simp [hur]
          by_cases hvr : v = r.1; · simp [hvr]
          let u₀ : V₀Set := ⟨u, huv.degree_pos_left⟩
          have := hT.connected.pos_dist_of_ne (u := r) (v := u₀) fun h ↦
            hur (congrArg Subtype.val h).symm
          have := hx_max u₀ (Finset.mem_univ u₀)
          exact absurd (eq_of_degree_eq_one_adj (hG_deg_max u₀ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega⟩)) huv (hT_le (dist_eq_one_iff_adj.mp
            (by omega : T.dist r u₀ = 1)) : G.Adj r.1 u).symm) hvr
      · obtain ⟨q, ⟨hq_adj, hq_dist⟩, hq_uniq⟩ := isTree_existsUnique_parent hT r p hpr
        let e_p : Sym2 V := s(q.1, p.1); let e_x : Sym2 V := s(p.1, x_max.1)
        have he_p_mem : e_p ∈ G.incidenceFinset p.1 :=
          G.mem_incidenceFinset.mpr ⟨(hT_le hq_adj : G.Adj q.1 p.1), by simp [e_p]⟩
        have hxq : x_max ≠ q := fun h ↦ by have := congrArg (T.dist r) h; omega
        have hex_ne : e_x ≠ e_p := fun h ↦ by
          dsimp only [e_x, e_p] at h
          rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right p.1 x_max.1) with h1 | h2 <;>
            [exact hxq (Subtype.ext h1); exact hp_adj.ne (Subtype.ext h2.symm)]
        let B_p : Finset (Sym2 V) := (G.incidenceFinset p.1).erase e_p
        have hex_Bp : e_x ∈ B_p := Finset.mem_erase.mpr ⟨hex_ne,
          G.mem_incidenceFinset.mpr ⟨(hT_le hp_adj : G.Adj p.1 x_max.1), by simp [e_x]⟩⟩
        by_cases hBp_two : 2 ≤ B_p.card
        · let C_p : Set V₀Set := {y : V₀Set | T.Adj p y ∧ y ≠ q}
          have hCp_max y (hy : y ∈ C_p) : y ∈ S_max := by
            rcases hT.dist_eq_dist_add_one_of_adj r hy.1 with h1 | h2
            · exact absurd ((hq_uniq y ⟨hy.1.symm, by omega⟩).trans
                (hq_uniq q ⟨hq_adj, hq_dist⟩).symm) hy.2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hr_not_Cp : r ∉ C_p := fun h ↦ by
            have := (Finset.mem_filter.mp (hCp_max r h)).2; simp at this; omega
          exact noAdjPairFinset_lineGraph_le_of_tree_delete G hconn hn4
            ((Finset.erase_subset _ _).trans (G.incidenceFinset_subset p.1)) hBp_two
            ⟨p.1, fun e he ↦ (G.mem_incidenceFinset.mp (Finset.erase_subset _ _ he)).2⟩ hT_le
            ⟨e_p, G.edgeFinset_deleteEdges B_p ▸ Finset.mem_sdiff.mpr
              ⟨G.mem_edgeFinset.mpr (hT_le hq_adj : G.Adj q.1 p.1), Finset.notMem_erase _ _⟩⟩
            (induce_connected_from_root (S := {w | w ∉ C_p}) hr_not_Cp fun v hv ↦
              let ⟨P, hP, _⟩ := hT.connected.exists_path_of_dist r v
              ⟨P, fun z hz hC ↦ isPath_ne_endpoints_imp_not_mem hP (hT_deg_max z (hCp_max z hC))
                (fun h ↦ hr_not_Cp (h ▸ hC)) (fun h ↦ hv (h ▸ hC)) hz⟩)
            (fun a b hab hm ↦ by
              obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
              rcases Sym2.mem_iff.mp (G.mem_incidenceFinset.mp hm').2 with hap | hbp
              · exact b.2 ⟨Subtype.ext hap.symm ▸ hab, fun hbq ↦ hne
                  (by dsimp only [e_p]; rw [← hap, ← congrArg Subtype.val hbq, Sym2.eq_swap])⟩
              · exact a.2 ⟨(Subtype.ext hbp.symm ▸ hab).symm, fun haq ↦ hne
                  (by dsimp only [e_p]; rw [← hbp, ← congrArg Subtype.val haq])⟩)
            (fun u v huv hnot ↦ ⟨huv.degree_pos_left, fun hu ↦ hnot (Finset.mem_erase.mpr
              ⟨fun h ↦ by rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u v) with hq | hp <;>
                [exact hu.2 (Subtype.ext hq); exact hu.1.ne' (Subtype.ext hp)],
               G.mem_incidenceFinset.mpr ⟨huv, by simp [eq_of_degree_eq_one_adj
                 (hG_deg_max ⟨u, huv.degree_pos_left⟩ (hCp_max _ hu)) huv
                 (hT_le hu.1 : G.Adj p.1 u).symm]⟩⟩)⟩) ih
        · have hinc_p_eq : G.incidenceFinset p.1 = {e_x, e_p} := by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
              (by have := Finset.card_pos.mpr ⟨e_x, hex_Bp⟩; omega : B_p.card = 1)
            rw [← Finset.insert_erase he_p_mem]; change insert e_p B_p = {e_x, e_p}
            rw [ha, Finset.mem_singleton.mp (ha ▸ hex_Bp : e_x ∈ ({a} : Finset _)),
              Finset.pair_comm]
          have hG₁_ne : (G.deleteEdges (G.incidenceFinset p.1 : Set _)).edgeFinset.Nonempty :=
            Finset.card_pos.mp (by rw [G.edgeFinset_deleteEdges, Finset.card_sdiff_of_subset
              (G.incidenceFinset_subset _), hinc_p_eq, Finset.card_pair hex_ne]; omega)
          have hnbr_p (z : V₀Set) (hz : T.Adj p z) : z = x_max ∨ z = q := by
            have hinc := hinc_p_eq ▸ G.mem_incidenceFinset.mpr
              ⟨(hT_le hz : G.Adj p.1 z.1), Sym2.mem_mk_left p.1 z.1⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, e_x, e_p, Sym2.eq_iff] at hinc
            rcases hinc with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> first
              | exact Or.inl (Subtype.ext h) | exact Or.inr (Subtype.ext h)
              | exact absurd (Subtype.ext h.symm) hz.ne
          have hT_ind_conn : (T.induce {v₀ : V₀Set | v₀ ≠ x_max ∧ v₀ ≠ p}).Connected :=
            induce_connected_from_root ⟨hxr.symm, Ne.symm hpr⟩ fun v₀ hv₀ ↦
              let ⟨P, hP, _⟩ := hT.connected.exists_path_of_dist r v₀
              have hx := isPath_ne_endpoints_imp_not_mem hP (hT_deg_max x_max hx_mem)
                hxr hv₀.1.symm
              ⟨P, fun z hz ↦ ⟨fun h ↦ hx (h ▸ hz), fun h ↦ by
                subst h; obtain ⟨a', b', hne, ha, hb, ham, hbm⟩ :=
                  exists_two_adj_of_mem_support_isPath hP hz hpr hv₀.2.symm
                rcases hnbr_p a' ha with rfl | rfl; · exact hx ham
                rcases hnbr_p b' hb with rfl | rfl <;> [exact hx hbm; exact hne rfl]⟩⟩
          exact noAdjPairFinset_lineGraph_le_of_tree_delete G hconn hn4
            (G.incidenceFinset_subset p.1) (by rw [hinc_p_eq, Finset.card_pair hex_ne])
            ⟨p.1, fun e he ↦ (G.mem_incidenceFinset.mp he).2⟩ hT_le hG₁_ne hT_ind_conn
            (fun a b _ hm ↦ by
              rcases Sym2.mem_iff.mp (G.mem_incidenceFinset.mp hm).2 with hap | hbp <;>
                [(exact a.2.2 (Subtype.ext hap.symm)); (exact b.2.2 (Subtype.ext hbp.symm))])
            (fun u v huv hnot ↦ ⟨huv.degree_pos_left, ⟨fun hux ↦ hnot (by
              have hux' : u = x_max.1 := congrArg Subtype.val hux
              have hv := eq_of_degree_eq_one_adj (hG_deg_max x_max hx_mem)
                (hux' ▸ huv) (hT_le hp_adj : G.Adj p.1 x_max.1).symm
              rw [hinc_p_eq]; simp [e_x, hux', hv, Sym2.eq_swap]), fun hup ↦ hnot
              (G.mem_incidenceFinset.mpr ⟨huv, congrArg Subtype.val hup ▸ by simp⟩)⟩⟩) ih

private lemma noAdjPairFinset_lineGraph_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ G.edgeFinset.card) :
    (noAdjPairFinset G.lineGraph).card ≤ 3 ^ Fintype.card G.edgeSet := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
  rw [← G.edgeFinset_card]; exact noAdjPairFinset_lineGraph_card_le_aux G.edgeFinset.card hcard G
    (lineGraph_connected hconn ⟨⟨e, G.mem_edgeFinset.mp he⟩⟩) rfl

end LineGraphDecomposition

section MainTheorem

private lemma offdiag_nonadj_edgeSetGraph_lt_setGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ G.edgeFinset.card) :
    (Finset.univ.filter fun p : NonemptySubset G.edgeSet × NonemptySubset G.edgeSet ↦
        p.1 ≠ p.2 ∧ ¬ (edgeSetGraph G).Adj p.1 p.2).card <
      (Finset.univ.filter fun p : NonemptySubset G.edgeSet × NonemptySubset G.edgeSet ↦
        p.1 ≠ p.2 ∧ ¬ (setGraph G.edgeSet).Adj p.1 p.2).card := by
  classical
  let n := Fintype.card G.edgeSet; let F := noAdjPairFinset G.lineGraph
  have hn : 2 ≤ n := by dsimp only [n]; rwa [← G.edgeFinset_card]
  have hs := card_pair_nonempty_split (edgeSetGraph G) F
    (fun T ↦ mem_noAdjPairFinset.mpr fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun S _ ↦ mem_noAdjPairFinset.mpr fun _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun S T h ↦ by simp [F, edgeSetGraph_adj, mem_noAdjPairFinset, h])
  have h3_diag : n ≤
      ((F.filter fun p ↦ p.1.Nonempty ∧ p.2.Nonempty).filter (fun p ↦ p.1 = p.2)).card :=
    (Finset.card_univ (α := G.edgeSet)).symm.le.trans (Finset.card_le_card_of_injOn
      (fun e ↦ ({e}, {e})) (fun e _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_noAdjPairFinset.mpr fun _ ha _ hb h ↦ G.lineGraph.irrefl
          (Finset.mem_singleton.mp ha ▸ Finset.mem_singleton.mp hb ▸ h), by simp⟩, rfl⟩))
      (fun _ _ _ _ h ↦ Finset.singleton_injective (Prod.ext_iff.mp h).1))
  have hF_le : F.card ≤ 3 ^ n := noAdjPairFinset_lineGraph_card_le G hconn hcard
  have := card_offdiag_nonadj_setGraph G.edgeSet; dsimp only [n, F] at *; omega

/-- For every finite simple connected graph `G` with at least two edges, the sum of vertex
degrees in `edgeSetGraph G` strictly exceeds the sum of vertex degrees in `setGraph G.edgeSet`. -/
theorem sum_degrees_setGraph_lt_edgeSetGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 2 ≤ G.edgeFinset.card) :
    ∑ S : NonemptySubset G.edgeSet, (setGraph G.edgeSet).degree S <
      ∑ S : NonemptySubset G.edgeSet, (edgeSetGraph G).degree S := by
  classical
  have := sum_degrees_add_offdiag_nonadj (setGraph G.edgeSet)
  have := sum_degrees_add_offdiag_nonadj (edgeSetGraph G)
  have := offdiag_nonadj_edgeSetGraph_lt_setGraph G hconn hcard; omega

/-- Equicardinal variant of `sum_degrees_setGraph_lt_edgeSetGraph` comparing `setGraph α` on any
finite type `α` with `Fintype.card α = Fintype.card G.edgeSet` against `edgeSetGraph G`. -/
theorem sum_degrees_setGraph_lt_edgeSetGraph_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ G.edgeFinset.card)
    (hcard_eq : Fintype.card α = Fintype.card G.edgeSet) :
    ∑ S : NonemptySubset α, (setGraph α).degree S <
      ∑ S : NonemptySubset G.edgeSet, (edgeSetGraph G).degree S := by
  rw [sum_degrees_setGraph_eq_of_card_eq hcard_eq]
  exact sum_degrees_setGraph_lt_edgeSetGraph G hconn hcard

/-- Equivalence-parameterized variant of `sum_degrees_setGraph_lt_edgeSetGraph` comparing
`setGraph α` against `edgeSetGraph G` given `α ≃ G.edgeSet`. -/
theorem sum_degrees_setGraph_lt_edgeSetGraph_of_equiv {α : Type*} [Fintype α] [DecidableEq α]
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ G.edgeFinset.card) (e : α ≃ G.edgeSet) :
    ∑ S : NonemptySubset α, (setGraph α).degree S <
      ∑ S : NonemptySubset G.edgeSet, (edgeSetGraph G).degree S :=
  sum_degrees_setGraph_lt_edgeSetGraph_of_card_eq G hconn hcard (Fintype.card_congr e)

end MainTheorem

section ProofErratum

/-- Counterexample to the pointwise degree inequality: in `pathGraph 4`, the two-edge subset
`S = {s(0, 1), s(2, 3)}` has degree `4` in `edgeSetGraph (pathGraph 4)` and degree `5` in
`setGraph (pathGraph 4).edgeSet`. -/
theorem pathGraph_four_pointwise_degree_counterexample :
    ∃ S : NonemptySubset (pathGraph 4).edgeSet,
      (edgeSetGraph (pathGraph 4)).degree S = 4 ∧
      (setGraph (pathGraph 4).edgeSet).degree S = 5 ∧
      (edgeSetGraph (pathGraph 4)).degree S <
        (setGraph (pathGraph 4).edgeSet).degree S := by
  classical
  let e01 : (pathGraph 4).edgeSet := ⟨s((0 : Fin 4), 1), by simp [pathGraph_adj]⟩
  let e12 : (pathGraph 4).edgeSet := ⟨s((1 : Fin 4), 2), by simp [pathGraph_adj]⟩
  let e23 : (pathGraph 4).edgeSet := ⟨s((2 : Fin 4), 3), by simp [pathGraph_adj]⟩
  let S : NonemptySubset (pathGraph 4).edgeSet := ⟨{e01, e23}, Finset.insert_nonempty _ _⟩
  have hP4 (e : (pathGraph 4).edgeSet) : e = e01 ∨ e = e12 ∨ e = e23 := by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, pathGraph_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [e01, e12, e23, Subtype.ext_iff]
  have hne02 : e01 ≠ e23 := mt (congrArg Subtype.val) (by decide)
  have hne01 : e01 ≠ e12 := mt (congrArg Subtype.val) (by decide)
  have hn02 : ¬ (pathGraph 4).lineGraph.Adj e01 e23 := fun h ↦ by
    obtain ⟨_, _, h1, h2⟩ := lineGraph_adj_iff_exists.mp h
    simp only [e01, e23, Sym2.mem_iff] at h1 h2; omega
  have hnbr : lineNeighborFinset (pathGraph 4) S.1 = {e12} := by
    ext f; rw [mem_lineNeighborFinset, Finset.mem_singleton]
    refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨e01, Finset.mem_insert_self _ _,
      lineGraph_adj_iff_exists.mpr ⟨hne01, 1, by simp [e01], by simp [e12]⟩⟩⟩
    rcases Finset.mem_insert.mp he with rfl | h' <;> [skip; rw [Finset.mem_singleton.mp h'] at h]
    · rcases hP4 f with rfl | rfl | rfl; exacts [absurd h (pathGraph 4).lineGraph.irrefl, rfl,
        absurd h hn02]
    · rcases hP4 f with rfl | rfl | rfl; exacts [absurd h.symm hn02, rfl,
        absurd h (pathGraph 4).lineGraph.irrefl]
  have hcard_E : Fintype.card (pathGraph 4).edgeSet = 3 := by
    rw [← (pathGraph 4).edgeFinset_card]; decide
  have h4 : (edgeSetGraph (pathGraph 4)).degree S = 4 := by
    rw [edgeSetGraph_degree_eq _ S, hcard_E, hnbr, Finset.card_singleton]
    split_ifs with h; · norm_num
    · rw [Finset.disjoint_singleton_right] at h; simp [S, e01, e12, e23] at h
  have h5 : (setGraph (pathGraph 4).edgeSet).degree S = 5 := by
    rw [setGraph_degree_eq S, hcard_E, Finset.card_pair hne02]; norm_num
  exact ⟨S, h4, h5, by omega⟩

end ProofErratum

end

end Papers.arxiv_1507_02546
