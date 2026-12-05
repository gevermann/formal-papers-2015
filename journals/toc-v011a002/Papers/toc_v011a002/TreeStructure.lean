module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Faben and Mark Jerrum, "The Complexity
   of Parity Graph Homomorphism: An Initial Investigation", toc-v011a002, DOI:
   https://doi.org/10.4086/toc.2015.v011a002. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v011a002.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Structure and Automorphisms of Involution-Free Trees (Section 5.1)

This module formalizes the structural tree lemmas of Section 5.1 of Faben–Jerrum (2015):
* **Tree closure under involutions** (`isAcyclic_and_preconnected_fixed_of_isAcyclic_preconnected`,
  `isLoopless_acyclic_preconnected_of_reducesStar_tree`): the fixed-point subgraph of a tree under
  any automorphism is empty or a tree.
* **Lemma 5.3** (`exists_two_deg_two_adj_leaf`): every finite involution-free tree with more than
  one vertex has two distinct vertices of degree `2` that are each adjacent to a leaf.
* **Lemma 5.4** (`aut_eq_one_of_involutionFree_tree`): every finite involution-free tree has
  trivial automorphism group.
-/

public section

namespace Papers.toc_v011a002

open LoopedGraph

universe u

private theorem path_eq_of_isAcyclic {V : Type*} {T : SimpleGraph V} (hA : T.IsAcyclic)
    {u v : V} {p q : T.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hA.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

private theorem snd_mem_support {V : Type*} {T : SimpleGraph V} {u v : V}
    (p : T.Walk u v) : p.snd ∈ p.support := by
  cases p <;> simp

private theorem snd_copy_eq {V : Type*} {T : SimpleGraph V} {a b a' b' : V}
    (w : T.Walk a b) (ha : a = a') (hb : b = b') : (w.copy ha hb).snd = w.snd := by
  subst ha; subst hb; rfl

private theorem snd_tail_cons_cons {V : Type*} {T : SimpleGraph V} {a b c d : V}
    (h1 : T.Adj a b) (h2 : T.Adj b c) (r : T.Walk c d) :
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 r)).tail.snd = c := by
  rw [SimpleGraph.Walk.snd, SimpleGraph.Walk.getVert_tail]
  simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]

private theorem support_tail_cons {V : Type*} {T : SimpleGraph V} {a b c : V}
    (h : T.Adj a b) (q : T.Walk b c) :
    (SimpleGraph.Walk.cons h q).tail.support = q.support := by
  rw [SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons,
    SimpleGraph.Walk.support_cons, List.tail_cons]

private theorem snd_takeUntil_of_ne {V : Type*} [DecidableEq V] {T : SimpleGraph V} {r x y : V}
    (p : T.Walk r x) (hp : ¬ p.Nil) (hy : y ∈ p.support) (hyr : y ≠ r) :
    (p.takeUntil y hy).snd = p.snd := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | cons h q =>
    have hq_mem : y ∈ q.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      exact hy.resolve_left hyr
    rw [SimpleGraph.Walk.takeUntil_cons (hwp := hq_mem) (h := hyr.symm)]
    simp only [SimpleGraph.Walk.snd_cons]

/-! ### Tree preservation under automorphism reduction -/

/-- The fixed-point subgraph of an acyclic preconnected simple graph under any automorphism is
again acyclic and preconnected (i.e., empty or a tree). -/
theorem isAcyclic_and_preconnected_fixed_of_isAcyclic_preconnected {V : Type*}
    {T : SimpleGraph V} (hA : T.IsAcyclic) (hP : T.Preconnected) (σ : T ≃g T) :
    (T.induce {v : V | σ v = v}).IsAcyclic ∧ (T.induce {v : V | σ v = v}).Preconnected := by
  classical
  refine ⟨hA.induce _, fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  obtain ⟨w⟩ := hP u v
  let p := w.toPath
  have hp : p.1.IsPath := p.2
  let pσ : T.Walk u v := (p.1.map σ.toHom).copy hu hv
  have hpσ : pσ.IsPath :=
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.map (f := σ.toHom) σ.injective)
  have hpeq : pσ = p.1 := path_eq_of_isAcyclic hA hpσ hp
  have hfix_mem : ∀ x ∈ p.1.support, σ x = x := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
    have hsup : pσ.support = p.1.support.map σ := by
      simp [pσ, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
    have hget : pσ.support[k]'(by rw [hpeq]; exact hk) = p.1.support[k]'hk := by
      congr 1; exact congrArg SimpleGraph.Walk.support hpeq
    have hget' : pσ.support[k]'(by rw [hpeq]; exact hk) = σ (p.1.support[k]'hk) := by
      simp only [hsup, List.getElem_map]
    rw [← hxk, ← hget', hget]
  have hlift : ∀ {a b : V} (q : T.Walk a b),
      (∀ x ∈ q.support, σ x = x) →
      ∀ (ha : σ a = a) (hb : σ b = b),
        (T.induce {v : V | σ v = v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a c b hac q ih =>
      intro hq ha hb
      have hc : σ c = c := hq c (List.mem_cons_of_mem _ q.start_mem_support)
      have hadj : (T.induce {v : V | σ v = v}).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hac
      exact hadj.reachable.trans (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hc hb)
  exact hlift p.1 hfix_mem hu hv

/-- Any graph reachable from a finite tree (or preconnected acyclic graph) by `ReducesStar k` is
loopless, acyclic, and preconnected. -/
theorem isLoopless_acyclic_preconnected_of_reducesStar_tree {V W : Type u}
    {H : LoopedGraph V} {K : LoopedGraph W} {k : ℕ}
    (hL : H.IsLoopless) (hA : (H.toSimpleGraph hL).IsAcyclic)
    (hP : (H.toSimpleGraph hL).Preconnected) (hred : ReducesStar k H K) :
    ∃ hKL : K.IsLoopless, (K.toSimpleGraph hKL).IsAcyclic ∧ (K.toSimpleGraph hKL).Preconnected := by
  suffices h : ∀ {A B : Type u} {G₁ : LoopedGraph A} {G₂ : LoopedGraph B},
      ReducesStar k G₁ G₂ →
      ∀ (hL₁ : G₁.IsLoopless), (G₁.toSimpleGraph hL₁).IsAcyclic →
        (G₁.toSimpleGraph hL₁).Preconnected →
        ∃ hL₂ : G₂.IsLoopless, (G₂.toSimpleGraph hL₂).IsAcyclic ∧
          (G₂.toSimpleGraph hL₂).Preconnected from h hred hL hA hP
  intro A B G₁ G₂ hred'
  induction hred' with
  | iso e =>
    intro hL₁ hA₁ hP₁
    have hL₂ : IsLoopless _ := (isLoopless_iff _).mpr fun v hv =>
      (isLoopless_iff _).mp hL₁ (e.symm v) (e.symm.map_adj_iff.mpr hv)
    let eS : toSimpleGraph _ hL₁ ≃g toSimpleGraph _ hL₂ :=
      { toEquiv := e.toEquiv, map_rel_iff' := e.map_adj_iff' }
    exact ⟨hL₂, eS.isAcyclic_iff.mp hA₁, fun u v => by
      obtain ⟨w⟩ := hP₁ (eS.symm u) (eS.symm v)
      exact ⟨(w.map eS.toHom).copy (eS.apply_symm_apply u) (eS.apply_symm_apply v)⟩⟩
  | step σ _ e _ ih =>
    intro hL₁ hA₁ hP₁
    let σS : toSimpleGraph _ hL₁ ≃g toSimpleGraph _ hL₁ :=
      { toEquiv := σ.toEquiv, map_rel_iff' := σ.map_adj_iff' }
    have ⟨hAfix, hPfix⟩ := isAcyclic_and_preconnected_fixed_of_isAcyclic_preconnected hA₁ hP₁ σS
    have hML : IsLoopless _ := (isLoopless_iff _).mpr fun v hv =>
      (isLoopless_iff _).mp hL₁ (e.symm v).1 (e.symm.map_adj_iff.mpr hv)
    let eS : (toSimpleGraph _ hL₁).induce {v | σS v = v} ≃g toSimpleGraph _ hML :=
      { toEquiv := e.toEquiv, map_rel_iff' := e.map_adj_iff' }
    refine ih hML (eS.isAcyclic_iff.mp hAfix) (fun u v => ?_)
    obtain ⟨w⟩ := hPfix (eS.symm u) (eS.symm v)
    exact ⟨(w.map eS.toHom).copy (eS.apply_symm_apply u) (eS.apply_symm_apply v)⟩

/-! ### Section 5.1: Lemma 5.3 (two degree-2 vertices adjacent to leaves) -/

/-- Swapping two distinct leaves attached to the same vertex gives an involution of `T`. -/
private theorem exists_involution_of_two_leaves_same_parent {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {u x y : V}
    (hxy : x ≠ y) (hux : T.Adj u x) (huy : T.Adj u y)
    (hx : T.degree x = 1) (hy : T.degree y = 1) :
    ∃ σ : Aut (ofSimpleGraph T), IsInvolution σ := by
  classical
  have hx_uniq : ∀ z, T.Adj x z → z = u := by
    intro z hxz
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hx
    have hu_mem : u ∈ T.neighborFinset x := (T.mem_neighborFinset x u).mpr hux.symm
    have hz_mem : z ∈ T.neighborFinset x := (T.mem_neighborFinset x z).mpr hxz
    rw [ha, Finset.mem_singleton] at hu_mem hz_mem
    exact hz_mem.trans hu_mem.symm
  have hy_uniq : ∀ z, T.Adj y z → z = u := by
    intro z hyz
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hy
    have hu_mem : u ∈ T.neighborFinset y := (T.mem_neighborFinset y u).mpr huy.symm
    have hz_mem : z ∈ T.neighborFinset y := (T.mem_neighborFinset y z).mpr hyz
    rw [ha, Finset.mem_singleton] at hu_mem hz_mem
    exact hz_mem.trans hu_mem.symm
  have hux_ne : u ≠ x := hux.ne
  have huy_ne : u ≠ y := huy.ne
  let σ : Aut (ofSimpleGraph T) :=
    { toEquiv := Equiv.swap x y
      map_adj_iff' := fun {a b} => by
        have hdir : ∀ {p q : V}, T.Adj p q → T.Adj (Equiv.swap x y p) (Equiv.swap x y q) := by
          intro p q hpq
          by_cases hpx : p = x
          · subst hpx; have hqu := hx_uniq q hpq; subst hqu
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hux_ne huy_ne]
            exact huy.symm
          · by_cases hpy : p = y
            · subst hpy; have hqu := hy_uniq q hpq; subst hqu
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hux_ne huy_ne]
              exact hux.symm
            · rw [Equiv.swap_apply_of_ne_of_ne hpx hpy]
              by_cases hqx : q = x
              · subst hqx; have hpu := hx_uniq p hpq.symm; subst hpu
                rw [Equiv.swap_apply_left]; exact huy
              · by_cases hqy : q = y
                · subst hqy; have hpu := hy_uniq p hpq.symm; subst hpu
                  rw [Equiv.swap_apply_right]; exact hux
                · rw [Equiv.swap_apply_of_ne_of_ne hqx hqy]; exact hpq
        rw [ofSimpleGraph_adj, ofSimpleGraph_adj]
        exact ⟨fun h => by simpa only [Equiv.swap_apply_self] using hdir h, hdir⟩ }
  refine ⟨σ, (isInvolution_iff σ).mpr ⟨fun h1 => hxy ?_, ?_⟩⟩
  · have h := DFunLike.congr_fun h1 x
    change Equiv.swap x y x = x at h
    rw [Equiv.swap_apply_left] at h
    exact h.symm
  · ext z
    change Equiv.swap x y (Equiv.swap x y z) = z
    exact Equiv.swap_apply_self x y z

/-- Helper for Lemma 5.3: at the start of a maximum-length path `p` of length `≥ 2` in an
involution-free tree, `p.getVert 0` is a leaf and `p.getVert 1` has degree `2`. -/
private theorem max_path_start_leaf_and_deg_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hfree : IsInvolutionFree (ofSimpleGraph T))
    {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hmax : ∀ a b : V, T.dist a b ≤ p.length) (hlen : 2 ≤ p.length) :
    T.degree u = 1 ∧ T.degree p.snd = 2 ∧ T.Adj p.snd u := by
  classical
  have hnot_nil : ¬ p.Nil := fun hnil => by
    have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
  have hu_snd : T.Adj u p.snd := p.adj_snd hnot_nil
  have hdeg_u : T.degree u = 1 := by
    have hsub : T.neighborFinset u = {p.snd} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro huw
        by_contra hne
        have hw_notin : w ∉ p.support := fun hmem =>
          hne (hT.isAcyclic.eq_snd_of_adj_start hp huw hmem)
        let p' : T.Walk w v := SimpleGraph.Walk.cons huw.symm p
        have hp' : p'.IsPath := hp.cons hw_notin
        have hdist' : T.dist w v = p'.length := by
          obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist w v
          have hqp : q.IsPath := SimpleGraph.Walk.bypass_eq_self_iff_isPath.mp
            ((SimpleGraph.Walk.length_le_bypass_length_iff q).mp
              (hq.trans_le (SimpleGraph.dist_le q.bypass)))
          rw [← path_eq_of_isAcyclic hT.isAcyclic hp' hqp] at hq
          exact hq.symm
        have := hmax w v
        rw [hdist'] at this
        simp [p'] at this
      · rintro rfl; exact hu_snd
    rw [SimpleGraph.degree, hsub, Finset.card_singleton]
  have htail_len : p.tail.length + 1 = p.length := SimpleGraph.Walk.length_tail_add_one hnot_nil
  have htail_not_nil : ¬ p.tail.Nil := fun hnil => by
    have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
  have hu_ne_p2 : u ≠ p.tail.snd := by
    have hnd : p.support.Nodup := hp.support_nodup
    cases p with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hnot_nil
    | cons h1 q =>
      cases q with
      | nil => simp at hlen
      | cons h2 r =>
        intro heq
        rw [snd_tail_cons_cons] at heq
        have hmem : u ∈ (SimpleGraph.Walk.cons h2 r).support := by
          rw [heq]; exact List.mem_cons_of_mem _ r.start_mem_support
        exact (List.nodup_cons.mp hnd).1 hmem
  let p2 := p.tail.snd
  have hsnd_p2 : T.Adj p.snd p2 := p.tail.adj_snd htail_not_nil
  have hdeg_snd : T.degree p.snd = 2 := by
    have hsub : T.neighborFinset p.snd = {u, p2} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hsw
        by_contra hneither
        obtain ⟨hwu, hwp2⟩ := not_or.mp hneither
        have hw_not_tail : w ∉ p.tail.support := fun hmem =>
          hwp2 (hT.isAcyclic.eq_snd_of_adj_start hp.tail hsw hmem)
        have hdeg_w : T.degree w = 1 := by
          have hsubw : T.neighborFinset w = {p.snd} := by
            ext z
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hwz
              by_contra hzsnd
              have hz_not_tail : z ∉ p.tail.support := by
                intro hmem
                have hpath1 : (SimpleGraph.Walk.cons hsw.symm p.tail).IsPath :=
                  hp.tail.cons hw_not_tail
                have htake := hpath1.takeUntil (List.mem_cons_of_mem _ hmem)
                have hlen_ge : 2 ≤
                    ((SimpleGraph.Walk.cons hsw.symm p.tail).takeUntil z
                      (List.mem_cons_of_mem _ hmem)).length := by
                  rw [SimpleGraph.Walk.takeUntil_cons (hwp := hmem) (h := hwz.ne),
                    SimpleGraph.Walk.length_cons]
                  have hpos : 0 < (p.tail.takeUntil z hmem).length :=
                    Nat.pos_of_ne_zero fun h0 =>
                      hzsnd (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
                  omega
                have huniq := path_eq_of_isAcyclic hT.isAcyclic htake
                  (SimpleGraph.Walk.IsPath.cons (h := hwz)
                    SimpleGraph.Walk.IsPath.nil (by simp [hwz.ne]))
                rw [huniq] at hlen_ge
                simp at hlen_ge
              have hzw : z ≠ w := hwz.ne.symm
              let q_long : T.Walk z v :=
                SimpleGraph.Walk.cons hwz.symm (SimpleGraph.Walk.cons hsw.symm p.tail)
              have hq_path : q_long.IsPath :=
                (hp.tail.cons hw_not_tail).cons (by
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
                  exact ⟨hzw, hz_not_tail⟩)
              have hdist_q : T.dist z v = q_long.length := by
                obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist z v
                have hqp : q.IsPath := SimpleGraph.Walk.bypass_eq_self_iff_isPath.mp
                  ((SimpleGraph.Walk.length_le_bypass_length_iff q).mp
                    (hq.trans_le (SimpleGraph.dist_le q.bypass)))
                rw [← path_eq_of_isAcyclic hT.isAcyclic hq_path hqp] at hq
                exact hq.symm
              have hle_max := hmax z v
              rw [hdist_q] at hle_max
              simp only [q_long, SimpleGraph.Walk.length_cons] at hle_max
              omega
            · rintro rfl; exact hsw.symm
          rw [SimpleGraph.degree, hsubw, Finset.card_singleton]
        obtain ⟨σ, hσ⟩ := exists_involution_of_two_leaves_same_parent (Ne.symm hwu) hu_snd.symm hsw
          hdeg_u hdeg_w
        exact (isInvolutionFree_iff _).mp hfree σ hσ
      · rintro (rfl | rfl)
        · exact hu_snd.symm
        · exact hsnd_p2
    rw [SimpleGraph.degree, hsub, Finset.card_pair hu_ne_p2]
  exact ⟨hdeg_u, hdeg_snd, hu_snd.symm⟩

/-- **Lemma 5.3**: an involution-free finite tree with more than one vertex has two distinct
vertices of degree `2` that are each adjacent to a leaf. -/
theorem exists_two_deg_two_adj_leaf {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hcard : 1 < Fintype.card V) (hfree : IsInvolutionFree (ofSimpleGraph T)) :
    ∃ a b : V, a ≠ b ∧
      T.degree a = 2 ∧ (∃ la, T.Adj a la ∧ T.degree la = 1) ∧
      T.degree b = 2 ∧ (∃ lb, T.Adj b lb ∧ T.degree lb = 1) := by
  classical
  have hne : (Finset.univ : Finset (V × V)).Nonempty := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact Finset.univ_nonempty
  obtain ⟨⟨u, v⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => T.dist p.1 p.2) hne
  obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hp : p.IsPath := SimpleGraph.Walk.bypass_eq_self_iff_isPath.mp
    ((SimpleGraph.Walk.length_le_bypass_length_iff p).mp
      (hp_len.trans_le (SimpleGraph.dist_le p.bypass)))
  have hmax' : ∀ a b : V, T.dist a b ≤ p.length := fun a b =>
    (hmax (a, b) (Finset.mem_univ _)).trans_eq hp_len.symm
  have hlen3 : 3 ≤ p.length := by
    by_contra hlt3
    push Not at hlt3
    have hpos : 0 < p.length := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
      obtain ⟨a, b, hab⟩ := exists_pair_ne V
      have hdist_pos : 0 < T.dist a b := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        exact hab ((hT.connected.dist_eq_zero_iff).mp h0)
      have := hmax' a b
      omega
    have h12 : p.length = 1 ∨ p.length = 2 := by omega
    rcases h12 with h1 | h2
    · have hu_ne_v : u ≠ v := by
        intro h; subst h
        have := path_eq_of_isAcyclic hT.isAcyclic hp SimpleGraph.Walk.IsPath.nil
        rw [this] at h1; simp at h1
      have huv : T.Adj u v := by
        cases p with
        | nil => simp at h1
        | cons hadj r =>
          cases r with
          | nil => exact hadj
          | cons _ _ => simp at h1
      have hV2 : ∀ w : V, w = u ∨ w = v := by
        intro w
        by_contra hneither
        obtain ⟨hwu, hwv⟩ := not_or.mp hneither
        have hwu_adj : T.Adj u w := by
          have hd1 : T.dist u w = 1 := by
            have hd0 : 0 < T.dist u w := Nat.pos_of_ne_zero fun h0 =>
              hwu ((hT.connected.dist_eq_zero_iff).mp h0).symm
            have hle := hmax' u w; omega
          exact SimpleGraph.dist_eq_one_iff_adj.mp hd1
        have hwv_adj : T.Adj v w := by
          have hd1 : T.dist v w = 1 := by
            have hd0 : 0 < T.dist v w := Nat.pos_of_ne_zero fun h0 =>
              hwv ((hT.connected.dist_eq_zero_iff).mp h0).symm
            have hle := hmax' v w; omega
          exact SimpleGraph.dist_eq_one_iff_adj.mp hd1
        let c : T.Walk u u :=
          SimpleGraph.Walk.cons huv
            (SimpleGraph.Walk.cons hwv_adj (SimpleGraph.Walk.cons hwu_adj.symm .nil))
        have hc : c.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          have huw_ne : u ≠ w := Ne.symm hwu
          have hvw_ne : v ≠ w := Ne.symm hwv
          refine ⟨⟨by simp [c, SimpleGraph.Walk.edges, hwu, huw_ne, hvw_ne, hu_ne_v, hu_ne_v.symm]⟩,
            by simp [c], by simp [c, hwu, hvw_ne, hu_ne_v.symm]⟩
        exact hT.isAcyclic c hc
      let σ : Aut (ofSimpleGraph T) :=
        { toEquiv := Equiv.swap u v
          map_adj_iff' := fun {a b} => by
            rw [ofSimpleGraph_adj, ofSimpleGraph_adj]
            rcases hV2 a with rfl | rfl <;> rcases hV2 b with rfl | rfl <;>
              simp [huv, huv.symm] }
      refine (isInvolutionFree_iff _).mp hfree σ
        ((isInvolution_iff σ).mpr ⟨fun h1 => hu_ne_v ?_, ?_⟩)
      · have h := DFunLike.congr_fun h1 u
        change Equiv.swap u v u = u at h
        rw [Equiv.swap_apply_left] at h
        exact h.symm
      · ext x
        change Equiv.swap u v (Equiv.swap u v x) = x
        exact Equiv.swap_apply_self u v x
    · have ⟨hdeg_u, _, hcu⟩ := max_path_start_leaf_and_deg_two hT hfree p hp hmax' (by omega)
      have hrev_max : ∀ a b : V, T.dist a b ≤ p.reverse.length := fun a b => by
        rw [SimpleGraph.Walk.length_reverse]; exact hmax' a b
      have ⟨hdeg_v, _, hcv⟩ := max_path_start_leaf_and_deg_two hT hfree p.reverse hp.reverse
        hrev_max (by rw [SimpleGraph.Walk.length_reverse]; omega)
      have hmid : p.reverse.snd = p.snd := by
        cases p with
        | nil => simp at h2
        | cons h1 q =>
          cases q with
          | nil => simp at h2
          | cons h2' r =>
            cases r with
            | nil => rfl
            | cons _ _ => simp at h2
      rw [hmid] at hcv
      have hu_ne_v : u ≠ v := by
        intro h; subst h
        have := path_eq_of_isAcyclic hT.isAcyclic hp SimpleGraph.Walk.IsPath.nil
        rw [this] at h2; simp at h2
      obtain ⟨σ, hσ⟩ := exists_involution_of_two_leaves_same_parent hu_ne_v hcu hcv hdeg_u hdeg_v
      exact (isInvolutionFree_iff _).mp hfree σ hσ
  have ⟨hdeg_u, hdeg_a, hau⟩ := max_path_start_leaf_and_deg_two hT hfree p hp hmax' (by omega)
  have hrev_max : ∀ a b : V, T.dist a b ≤ p.reverse.length := fun a b => by
    rw [SimpleGraph.Walk.length_reverse]; exact hmax' a b
  have ⟨hdeg_v, hdeg_b, hbv⟩ := max_path_start_leaf_and_deg_two hT hfree p.reverse hp.reverse
    hrev_max (by rw [SimpleGraph.Walk.length_reverse]; omega)
  have hab_ne : p.snd ≠ p.reverse.snd := by
    have ha_idx : p.snd = p.getVert 1 := by
      cases p with
      | nil => simp at hlen3
      | cons _ _ => rfl
    have hb_idx : p.reverse.snd = p.getVert (p.length - 1) := by
      have h1 : p.reverse.snd = p.reverse.getVert 1 := by cases p.reverse <;> rfl
      rw [h1, SimpleGraph.Walk.getVert_reverse]
    rw [ha_idx, hb_idx]
    intro heq
    have hget1 : p.getVert 1 = p.support[1]'(by rw [p.length_support]; omega) :=
      p.getVert_eq_support_getElem (by omega)
    have hget2 : p.getVert (p.length - 1) =
        p.support[p.length - 1]'(by rw [p.length_support]; omega) :=
      p.getVert_eq_support_getElem (by omega)
    rw [hget1, hget2] at heq
    have hidx_eq := (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
    omega
  exact ⟨p.snd, p.reverse.snd, hab_ne, hdeg_a, ⟨u, hau, hdeg_u⟩, hdeg_b, ⟨v, hbv, hdeg_v⟩⟩

/-! ### Section 5.1: Lemma 5.4 (involution-free trees have trivial automorphism group) -/

/-- Branch of a tree `T` rooted at `r` below a child `u` (adjacent to `r`): all vertices `x`
whose unique path from `r` passes through `u`. -/
private def treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : Set V :=
  {x : V | u ∈ (hT.existsUnique_path r x).choose.support}

private theorem mem_treeBranch_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} : u ∈ treeBranch hT r u :=
  (hT.existsUnique_path r u).choose.end_mem_support

private theorem root_not_mem_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} (hru : T.Adj r u) : r ∉ treeBranch hT r u := by
  intro hmem
  have hnil : (hT.existsUnique_path r r).choose = .nil :=
    ((hT.existsUnique_path r r).choose_spec.2 .nil .nil).symm
  rw [treeBranch, Set.mem_ofPred_eq, hnil] at hmem
  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
  exact hru.ne hmem.symm

private theorem eq_of_mem_treeBranch_adj_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u x : V} (hru : T.Adj r u) (hrx : T.Adj r x) (hx : x ∈ treeBranch hT r u) : x = u := by
  have hpath : (hT.existsUnique_path r x).choose = SimpleGraph.Walk.cons hrx .nil :=
    ((hT.existsUnique_path r x).choose_spec.2 _
      (SimpleGraph.Walk.IsPath.cons .nil (by simp [hrx.ne]))).symm
  rw [treeBranch, Set.mem_ofPred_eq, hpath] at hx
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with h | h
  · exact (hru.ne h.symm).elim
  · exact h.symm

private theorem disjoint_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (hru : T.Adj r u) (hrv : T.Adj r v) (huv : u ≠ v) :
    Disjoint (treeBranch hT r u) (treeBranch hT r v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  let p := (hT.existsUnique_path r x).choose
  have hp : p.IsPath := (hT.existsUnique_path r x).choose_spec.1
  have hu := hT.isAcyclic.eq_snd_of_adj_start hp hru hxu
  have hv := hT.isAcyclic.eq_snd_of_adj_start hp hrv hxv
  exact huv (hu.trans hv.symm)

private theorem adj_preserves_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u x y : V} (hru : T.Adj r u) (hx : x ∈ treeBranch hT r u) (hxy : T.Adj x y) (hyr : y ≠ r) :
    y ∈ treeBranch hT r u := by
  classical
  let px := (hT.existsUnique_path r x).choose
  have hpx : px.IsPath := (hT.existsUnique_path r x).choose_spec.1
  let py := (hT.existsUnique_path r y).choose
  have hpy : py.IsPath := (hT.existsUnique_path r y).choose_spec.1
  have hx_ne_r : x ≠ r := fun h => root_not_mem_treeBranch hT hru (h ▸ hx)
  by_cases hypx : y ∈ px.support
  · have htake : (px.takeUntil y hypx).IsPath := hpx.takeUntil hypx
    have hpy_eq : py = px.takeUntil y hypx := path_eq_of_isAcyclic hT.isAcyclic hpy htake
    have hpx_not_nil : ¬ px.Nil := SimpleGraph.Walk.not_nil_of_ne hx_ne_r.symm
    have hsnd_eq : py.snd = px.snd := by
      rw [hpy_eq]
      exact snd_takeUntil_of_ne px hpx_not_nil hypx hyr
    have hpx_snd : px.snd = u := (hT.isAcyclic.eq_snd_of_adj_start hpx hru hx).symm
    rw [treeBranch, Set.mem_ofPred_eq]
    change u ∈ py.support
    rw [← hpx_snd, ← hsnd_eq]
    exact snd_mem_support py
  · have hcat : (px.concat hxy).IsPath := hpx.concat hypx hxy
    have hpy_eq : py = px.concat hxy := path_eq_of_isAcyclic hT.isAcyclic hpy hcat
    rw [treeBranch, Set.mem_ofPred_eq]
    change u ∈ py.support
    rw [hpy_eq, SimpleGraph.Walk.support_concat]
    exact List.mem_append_left _ hx

private theorem isTree_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u : V} (hru : T.Adj r u) : (T.induce (treeBranch hT r u)).IsTree := by
  classical
  have : Nonempty (treeBranch hT r u) := ⟨⟨u, mem_treeBranch_self hT⟩⟩
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩, hT.isAcyclic.induce _⟩
  have hreach_u : ∀ (z : V) (hz : z ∈ treeBranch hT r u),
      (T.induce (treeBranch hT r u)).Reachable ⟨u, mem_treeBranch_self hT⟩ ⟨z, hz⟩ := by
    intro z hz
    let p := (hT.existsUnique_path r z).choose
    have hp : p.IsPath := (hT.existsUnique_path r z).choose_spec.1
    let q := p.dropUntil u hz
    have hq_mem : ∀ w ∈ q.support, w ∈ treeBranch hT r u := by
      intro w hw
      have hwp : w ∈ p.support := SimpleGraph.Walk.support_dropUntil_subset_support p hz hw
      have htake : (p.takeUntil w hwp).IsPath := hp.takeUntil hwp
      have hpw : (hT.existsUnique_path r w).choose = p.takeUntil w hwp :=
        path_eq_of_isAcyclic hT.isAcyclic (hT.existsUnique_path r w).choose_spec.1 htake
      have hwr : w ≠ r := by
        intro hwr_eq
        have hnd := hp.support_nodup
        have hr_in_take : r ∈ (p.takeUntil u hz).support := SimpleGraph.Walk.start_mem_support _
        have hsplit := SimpleGraph.Walk.take_spec p hz
        have hsup := congrArg SimpleGraph.Walk.support hsplit
        rw [SimpleGraph.Walk.support_append] at hsup
        rw [← hsup] at hnd
        have hr_ne_u : r ≠ u := hru.ne
        have hw' : w ∈ (p.dropUntil u hz).support := hw
        have hwr_mem : r ∈ (p.dropUntil u hz).support := hwr_eq ▸ hw'
        cases hq_c : p.dropUntil u hz with
        | nil =>
          rw [hq_c, SimpleGraph.Walk.support_nil, List.mem_singleton] at hwr_mem
          exact hr_ne_u hwr_mem
        | cons hadj rest =>
          rw [hq_c, SimpleGraph.Walk.support_cons, List.mem_cons] at hwr_mem
          rcases hwr_mem with hru' | hrest
          · exact hr_ne_u hru'
          · rw [hq_c, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
            exact (List.nodup_append.mp hnd).2.2 r hr_in_take r hrest rfl
      have hpw_snd : (hT.existsUnique_path r w).choose.snd = p.snd := by
        have hp_nn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne
          (fun h => root_not_mem_treeBranch hT hru (h ▸ hz))
        rw [hpw]
        exact snd_takeUntil_of_ne p hp_nn hwp hwr
      have hp_snd : p.snd = u := (hT.isAcyclic.eq_snd_of_adj_start hp hru hz).symm
      rw [treeBranch, Set.mem_ofPred_eq, ← hp_snd, ← hpw_snd]
      exact snd_mem_support _
    have hlift : ∀ {a b : V} (w : T.Walk a b), (∀ x ∈ w.support, x ∈ treeBranch hT r u) →
        ∀ (ha : a ∈ treeBranch hT r u) (hb : b ∈ treeBranch hT r u),
          (T.induce (treeBranch hT r u)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
      | @cons a c b hac w ih =>
        intro hw ha hb
        have hc : c ∈ treeBranch hT r u := hw c (List.mem_cons_of_mem _ w.start_mem_support)
        exact (show (T.induce (treeBranch hT r u)).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac).reachable.trans
          (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hc hb)
    exact hlift q hq_mem (mem_treeBranch_self hT) hz
  exact (hreach_u x hx).symm.trans (hreach_u y hy)

private theorem iso_mem_treeBranch_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (σ : T ≃g T) {r u x : V} (hr : σ r = r) :
    σ x ∈ treeBranch hT r (σ u) ↔ x ∈ treeBranch hT r u := by
  let p := (hT.existsUnique_path r x).choose
  have hp : p.IsPath := (hT.existsUnique_path r x).choose_spec.1
  let pσ : T.Walk r (σ x) := (p.map σ.toHom).copy hr rfl
  have hpσ : pσ.IsPath :=
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.map (f := σ.toHom) σ.injective)
  have heq : (hT.existsUnique_path r (σ x)).choose = pσ :=
    path_eq_of_isAcyclic hT.isAcyclic (hT.existsUnique_path r (σ x)).choose_spec.1 hpσ
  rw [treeBranch, treeBranch, Set.mem_ofPred_eq, Set.mem_ofPred_eq, heq]
  simp only [pσ, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
  exact ⟨fun ⟨w, hw, hwu⟩ => σ.injective hwu ▸ hw, fun h => ⟨u, h, rfl⟩⟩

/-- Part A of Lemma 5.4: a nontrivial rooted automorphism of a finite tree implies a rooted
involution. -/
private theorem exists_rooted_involution_of_ne_one {V : Type u} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (σ : T ≃g T)
    (hr : σ r = r) (hne : σ ≠ SimpleGraph.Iso.refl) :
    ∃ τ : T ≃g T, τ r = r ∧ τ ≠ SimpleGraph.Iso.refl ∧ ∀ x, τ (τ x) = x := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
      (σ : T ≃g T), Fintype.card V = n → σ r = r → σ ≠ SimpleGraph.Iso.refl →
      ∃ τ : T ≃g T, τ r = r ∧ τ ≠ SimpleGraph.Iso.refl ∧ ∀ x, τ (τ x) = x from
    h (Fintype.card V) hT r σ rfl hr hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT r σ hcard hr hne
    by_cases hmove : ∃ u : V, T.Adj r u ∧ σ u ≠ u
    · obtain ⟨u, hru, hσu⟩ := hmove
      let v := σ u
      have hrv : T.Adj r v := by rw [← hr]; exact σ.map_rel_iff.mpr hru
      have hdisj := disjoint_treeBranch hT hru hrv hσu.symm
      let f : V → V := fun x =>
        if x ∈ treeBranch hT r u then σ x
        else if x ∈ treeBranch hT r v then σ.symm x
        else x
      have hf_inv : ∀ x, f (f x) = x := by
        intro x
        dsimp only [f]
        by_cases hxu : x ∈ treeBranch hT r u
        · have hσxv : σ x ∈ treeBranch hT r v := (iso_mem_treeBranch_iff hT σ hr).mpr hxu
          have hσxnu : σ x ∉ treeBranch hT r u := Set.disjoint_right.mp hdisj hσxv
          simp only [hxu, hσxnu, hσxv, ↓reduceIte, σ.symm_apply_apply]
        · by_cases hxv : x ∈ treeBranch hT r v
          · have hsymmu : σ.symm x ∈ treeBranch hT r u := by
              rw [← iso_mem_treeBranch_iff hT σ hr, σ.apply_symm_apply]; exact hxv
            simp only [hxu, hxv, hsymmu, ↓reduceIte, σ.apply_symm_apply]
          · simp only [hxu, hxv, ↓reduceIte]
      have hf_adj : ∀ {x y : V}, T.Adj x y → T.Adj (f x) (f y) := by
        intro x y hxy
        by_cases hxr : x = r
        · subst x
          have hrnu : r ∉ treeBranch hT r u := root_not_mem_treeBranch hT hru
          have hrnv : r ∉ treeBranch hT r v := root_not_mem_treeBranch hT hrv
          dsimp only [f]; simp only [hrnu, hrnv, ↓reduceIte]
          by_cases hyu : y ∈ treeBranch hT r u
          · simp only [hyu, ↓reduceIte]; rw [← hr]; exact σ.map_rel_iff.mpr hxy
          · by_cases hyv : y ∈ treeBranch hT r v
            · simp only [hyu, hyv, ↓reduceIte]
              have hr' : σ.symm r = r := (σ.symm_apply_eq).mpr hr.symm
              rw [← hr']; exact σ.symm.map_rel_iff.mpr hxy
            · simp only [hyu, hyv, ↓reduceIte]; exact hxy
        · by_cases hyr : y = r
          · subst y
            have hrnu : r ∉ treeBranch hT r u := root_not_mem_treeBranch hT hru
            have hrnv : r ∉ treeBranch hT r v := root_not_mem_treeBranch hT hrv
            dsimp only [f]; simp only [hrnu, hrnv, ↓reduceIte]
            by_cases hxu : x ∈ treeBranch hT r u
            · simp only [hxu, ↓reduceIte]; rw [← hr]; exact σ.map_rel_iff.mpr hxy
            · by_cases hxv : x ∈ treeBranch hT r v
              · simp only [hxu, hxv, ↓reduceIte]
                have hr' : σ.symm r = r := (σ.symm_apply_eq).mpr hr.symm
                rw [← hr']; exact σ.symm.map_rel_iff.mpr hxy
              · simp only [hxu, hxv, ↓reduceIte]; exact hxy
          · dsimp only [f]
            by_cases hxu : x ∈ treeBranch hT r u
            · have hyu : y ∈ treeBranch hT r u := adj_preserves_treeBranch hT hru hxu hxy hyr
              simp only [hxu, hyu, ↓reduceIte]; exact σ.map_rel_iff.mpr hxy
            · have hnyu : y ∉ treeBranch hT r u := fun hyu =>
                hxu (adj_preserves_treeBranch hT hru hyu hxy.symm hxr)
              by_cases hxv : x ∈ treeBranch hT r v
              · have hyv : y ∈ treeBranch hT r v := adj_preserves_treeBranch hT hrv hxv hxy hyr
                simp only [hxu, hnyu, hxv, hyv, ↓reduceIte]; exact σ.symm.map_rel_iff.mpr hxy
              · have hnyv : y ∉ treeBranch hT r v := fun hyv =>
                  hxv (adj_preserves_treeBranch hT hrv hyv hxy.symm hxr)
                simp only [hxu, hnyu, hxv, hnyv, ↓reduceIte]; exact hxy
      let τ : T ≃g T :=
        { toEquiv := ⟨f, f, hf_inv, hf_inv⟩
          map_rel_iff' := fun {x y} => ⟨fun h => by
            have h' : T.Adj (f (f x)) (f (f y)) := hf_adj h
            rwa [hf_inv x, hf_inv y] at h', hf_adj⟩ }
      refine ⟨τ, ?_, fun h1 => hσu ?_, hf_inv⟩
      · change f r = r
        dsimp only [f]
        have hnu := root_not_mem_treeBranch hT hru
        have hnv := root_not_mem_treeBranch hT hrv
        simp only [hnu, hnv, ↓reduceIte]
      · have h := DFunLike.congr_fun h1 u
        change f u = u at h
        dsimp only [f] at h
        have hmu := mem_treeBranch_self hT (r := r) (u := u)
        simp only [hmu, ↓reduceIte] at h
        exact h
    · push Not at hmove
      have hex_move : ∃ x : V, σ x ≠ x := by
        by_contra hall
        push Not at hall
        exact hne (by ext x; exact hall x)
      obtain ⟨x, hx⟩ := hex_move
      have hxr : x ≠ r := fun h => hx (h ▸ hr)
      let p := (hT.existsUnique_path r x).choose
      have hp_nn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxr.symm
      let u := p.snd
      have hru : T.Adj r u := p.adj_snd hp_nn
      have hσu : σ u = u := hmove u hru
      have hxu : x ∈ treeBranch hT r u := snd_mem_support p
      have hlt_card : Fintype.card (treeBranch hT r u) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (root_not_mem_treeBranch hT hru)
      let σu : T.induce (treeBranch hT r u) ≃g T.induce (treeBranch hT r u) :=
        { toEquiv :=
            { toFun := fun ⟨y, hy⟩ =>
                ⟨σ y, by rw [← hσu]; exact (iso_mem_treeBranch_iff hT σ hr).mpr hy⟩
              invFun := fun ⟨y, hy⟩ => ⟨σ.symm y, by
                rw [← iso_mem_treeBranch_iff hT σ hr, hσu, σ.apply_symm_apply]; exact hy⟩
              left_inv := fun ⟨y, _⟩ => Subtype.ext (σ.symm_apply_apply y)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) }
          map_rel_iff' := fun {_ _} => σ.map_rel_iff }
      have hσu_ne : σu ≠ SimpleGraph.Iso.refl := fun h1 => hx (by
        have := congrArg Subtype.val (DFunLike.congr_fun h1 ⟨x, hxu⟩)
        exact this)
      obtain ⟨τu, hτu_root, hτu_ne, hτu_inv⟩ := ih _ hlt_card (isTree_treeBranch hT hru)
        ⟨u, mem_treeBranch_self hT⟩ σu rfl (Subtype.ext hσu) hσu_ne
      let f : V → V := fun y => if hy : y ∈ treeBranch hT r u then (τu ⟨y, hy⟩).1 else y
      have hf_inv : ∀ y, f (f y) = y := by
        intro y
        dsimp only [f]
        by_cases hy : y ∈ treeBranch hT r u
        · rw [dite_eq_left hy, dite_eq_left (τu ⟨y, hy⟩).2]
          exact congrArg Subtype.val (hτu_inv ⟨y, hy⟩)
        · rw [dite_eq_right hy, dite_eq_right hy]
      have hf_adj : ∀ {a b : V}, T.Adj a b → T.Adj (f a) (f b) := by
        intro a b hab
        dsimp only [f]
        by_cases ha : a ∈ treeBranch hT r u
        · by_cases hb : b ∈ treeBranch hT r u
          · rw [dite_eq_left ha, dite_eq_left hb]
            exact τu.map_rel_iff.mpr hab
          · have hbr : b = r := by
              by_contra hne'
              exact hb (adj_preserves_treeBranch hT hru ha hab hne')
            subst b
            have hau : a = u := eq_of_mem_treeBranch_adj_root hT hru hab.symm ha
            subst a
            rw [dite_eq_left ha, dite_eq_right hb, congrArg Subtype.val hτu_root]
            exact hab
        · by_cases hb : b ∈ treeBranch hT r u
          · have har : a = r := by
              by_contra hne'
              exact ha (adj_preserves_treeBranch hT hru hb hab.symm hne')
            subst a
            have hbu : b = u := eq_of_mem_treeBranch_adj_root hT hru hab hb
            subst b
            rw [dite_eq_right ha, dite_eq_left hb, congrArg Subtype.val hτu_root]
            exact hab
          · rw [dite_eq_right ha, dite_eq_right hb]; exact hab
      let τ : T ≃g T :=
        { toEquiv := ⟨f, f, hf_inv, hf_inv⟩
          map_rel_iff' := fun {a b} => ⟨fun h => by
            have h' : T.Adj (f (f a)) (f (f b)) := hf_adj h
            rwa [hf_inv a, hf_inv b] at h', hf_adj⟩ }
      refine ⟨τ, ?_, fun h1 => hτu_ne ?_, hf_inv⟩
      · change f r = r
        dsimp only [f]; rw [dite_eq_right (root_not_mem_treeBranch hT hru)]
      · ext ⟨y, hy⟩
        have h := DFunLike.congr_fun h1 y
        change f y = y at h
        dsimp only [f] at h
        rwa [dite_eq_left hy] at h

/-- Part B of Lemma 5.4 (Jordan's center theorem): every finite tree has either a vertex fixed by
all automorphisms or an edge preserved by all automorphisms. -/
private theorem exists_aut_invariant_center_or_edge {V : Type u} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (∃ c : V, ∀ σ : T ≃g T, σ c = c) ∨
    (∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧
      ∀ σ : T ≃g T, (σ c₁ = c₁ ∧ σ c₂ = c₂) ∨ (σ c₁ = c₂ ∧ σ c₂ = c₁)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree),
      Fintype.card V = n →
      (∃ c : V, ∀ σ : T ≃g T, σ c = c) ∨
      (∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧
        ∀ σ : T ≃g T, (σ c₁ = c₁ ∧ σ c₂ = c₂) ∨ (σ c₁ = c₂ ∧ σ c₂ = c₁))
      from h (Fintype.card V) hT rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ T hT hcard
    have : Nonempty V := hT.connected.nonempty
    by_cases h1 : Fintype.card V ≤ 1
    · left
      obtain ⟨c⟩ := hT.connected.nonempty
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
      exact ⟨c, fun σ => Subsingleton.elim _ _⟩
    · by_cases h2 : Fintype.card V = 2
      · right
        obtain ⟨c₁, c₂, hne, hpair⟩ :=
          (Finset.card_eq_two (s := (Finset.univ : Finset V))).mp
            (by rw [Finset.card_univ]; exact h2)
        have hadj : T.Adj c₁ c₂ := by
          obtain ⟨p⟩ := hT.connected c₁ c₂
          have hq : p.toPath.1.length = 1 := by
            have hle : p.toPath.1.support.length ≤ 2 := by
              have := p.toPath.2.support_nodup.length_le_card; omega
            have hpos : 0 < p.toPath.1.length :=
              Nat.pos_of_ne_zero fun h0 => hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
            have := p.toPath.1.length_support
            omega
          cases hpc : p.toPath.1 with
          | nil => rw [hpc] at hq; simp at hq
          | cons h1' r =>
            cases r with
            | nil => exact h1'
            | cons _ _ => rw [hpc] at hq; simp at hq
        refine ⟨c₁, c₂, hadj, fun σ => ?_⟩
        have h1' : σ c₁ = c₁ ∨ σ c₁ = c₂ := by
          have := Finset.mem_univ (σ c₁); rw [hpair] at this; simpa using this
        have h2' : σ c₂ = c₁ ∨ σ c₂ = c₂ := by
          have := Finset.mem_univ (σ c₂); rw [hpair] at this; simpa using this
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
        · exact (hne (σ.injective (h1'.trans h2'.symm))).elim
        · exact Or.inl ⟨h1', h2'⟩
        · exact Or.inr ⟨h1', h2'⟩
        · exact (hne (σ.injective (h1'.trans h2'.symm))).elim
      · have hge3 : 3 ≤ Fintype.card V := by omega
        let IntV : Set V := {v : V | 2 ≤ T.degree v}
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨l₁, l₂, hlne, hdl1, hdl2⟩ := hT.exists_ne_and_degree_eq_one
        have hl1_not : l₁ ∉ IntV := by simp [IntV, hdl1]
        have hlt_card : Fintype.card IntV < n := by
          rw [← hcard]; exact Fintype.card_subtype_lt hl1_not
        have hne_int : IntV.Nonempty := by
          obtain ⟨p⟩ := hT.connected l₁ l₂
          let q := p.toPath
          have hqlen : 2 ≤ q.1.length := by
            by_contra hlt2
            have hpos : 0 < q.1.length :=
              Nat.pos_of_ne_zero fun h0 => hlne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
            have h1' : q.1.length = 1 := by omega
            have hl12 : T.Adj l₁ l₂ := by
              cases hqc : q.1 with
              | nil => rw [hqc] at h1'; simp at h1'
              | cons h r =>
                cases r with
                | nil => exact h
                | cons _ _ => rw [hqc] at h1'; simp at h1'
            have h3 : ∃ z : V, z ≠ l₁ ∧ z ≠ l₂ := by
              by_contra hall
              push Not at hall
              have hsub : (Finset.univ : Finset V) ⊆ {l₁, l₂} := fun z _ => by
                rw [Finset.mem_insert, Finset.mem_singleton]
                by_cases h : z = l₁
                · exact Or.inl h
                · exact Or.inr (hall z h)
              have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
              simp at this; omega
            obtain ⟨z, hzl1, hzl2⟩ := h3
            obtain ⟨w⟩ := hT.connected l₁ z
            let wp := w.toPath
            have hnn : ¬ wp.1.Nil := SimpleGraph.Walk.not_nil_of_ne hzl1.symm
            have hadj1 : T.Adj l₁ wp.1.snd := wp.1.adj_snd hnn
            have hsnd_eq : wp.1.snd = l₂ := by
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdl1
              have h1m := (T.mem_neighborFinset l₁ l₂).mpr hl12
              have h2m := (T.mem_neighborFinset l₁ wp.1.snd).mpr hadj1
              rw [ha, Finset.mem_singleton] at h1m h2m
              exact h2m.trans h1m.symm
            have htail_nn : ¬ wp.1.tail.Nil := by
              intro hnil
              have := SimpleGraph.Walk.eq_of_length_eq_zero
                (SimpleGraph.Walk.length_eq_zero_iff.mpr hnil)
              exact hzl2 (hsnd_eq ▸ this).symm
            have hadj2' : T.Adj l₂ wp.1.tail.snd := hsnd_eq ▸ wp.1.tail.adj_snd htail_nn
            have htail_eq : wp.1.tail.snd = l₁ := by
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdl2
              have h1m := (T.mem_neighborFinset l₂ l₁).mpr hl12.symm
              have h2m := (T.mem_neighborFinset l₂ wp.1.tail.snd).mpr hadj2'
              rw [ha, Finset.mem_singleton] at h1m h2m
              exact h2m.trans h1m.symm
            cases hwc : wp.1 with
            | nil => exact absurd (by rw [hwc]; exact SimpleGraph.Walk.Nil.nil) hnn
            | cons _ r =>
              cases r with
              | nil => rw [hwc] at htail_nn; exact htail_nn SimpleGraph.Walk.Nil.nil
              | cons _ s =>
                have hnd := wp.2.support_nodup
                rw [hwc] at hnd htail_eq
                rw [snd_tail_cons_cons] at htail_eq
                have hmem : l₁ ∈ (SimpleGraph.Walk.cons ‹_› s).support := by
                  rw [← htail_eq]; exact List.mem_cons_of_mem _ s.start_mem_support
                exact (List.nodup_cons.mp hnd).1 hmem
          cases hqc : q.1 with
          | nil => rw [hqc] at hqlen; simp at hqlen
          | cons ha r =>
            cases r with
            | nil => rw [hqc] at hqlen; simp at hqlen
            | cons hb s =>
              rename_i mid nxt
              have hnd := q.2.support_nodup
              rw [hqc] at hnd
              have hne_l1_nxt : l₁ ≠ nxt := by
                intro heq
                have hmem : l₁ ∈ (SimpleGraph.Walk.cons hb s).support := by
                  rw [heq]; exact List.mem_cons_of_mem _ s.start_mem_support
                exact (List.nodup_cons.mp hnd).1 hmem
              have hsub : ({l₁, nxt} : Finset V) ⊆ T.neighborFinset mid := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [T.mem_neighborFinset]
                rcases hx with rfl | rfl
                · exact ha.symm
                · exact hb
              have hdeg : 2 ≤ T.degree mid := by
                rw [SimpleGraph.degree]
                exact (Finset.card_pair hne_l1_nxt).symm.le.trans (Finset.card_le_card hsub)
              exact ⟨mid, hdeg⟩
        have hIntTree : (T.induce IntV).IsTree := by
          have : Nonempty IntV := hne_int.to_subtype
          refine ⟨⟨?_⟩, hT.isAcyclic.induce _⟩
          intro ⟨a, ha⟩ ⟨b, hb⟩
          obtain ⟨w⟩ := hT.connected a b
          let p := w.toPath
          have hmem_p : ∀ x ∈ p.1.support, x ∈ IntV := by
            intro x hx
            by_cases hxa : x = a
            · exact hxa ▸ ha
            · by_cases hxb : x = b
              · exact hxb ▸ hb
              · obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
                have hlen_s := p.1.length_support
                have hk0 : k ≠ 0 := by
                  intro h0; subst h0
                  exact hxa (hxk.symm.trans (by
                    rw [← p.1.getVert_eq_support_getElem (by omega)]; exact p.1.getVert_zero))
                have hkl : k ≠ p.1.length := by
                  intro hl; subst hl
                  exact hxb (hxk.symm.trans (by
                    rw [← p.1.getVert_eq_support_getElem (by omega)]; exact p.1.getVert_length))
                let prev := p.1.getVert (k - 1)
                let next := p.1.getVert (k + 1)
                have hx_eq : p.1.getVert k = x := by
                  rw [p.1.getVert_eq_support_getElem (by omega)]; exact hxk
                have hadj1 : T.Adj prev x := by
                  rw [← hx_eq]
                  have h := p.1.adj_getVert_succ (i := k - 1) (by omega)
                  simpa only [show k - 1 + 1 = k by omega] using h
                have hadj2 : T.Adj x next := by
                  rw [← hx_eq]
                  exact p.1.adj_getVert_succ (i := k) (by omega)
                have hne_pn : prev ≠ next := by
                  dsimp only [prev, next]
                  rw [p.1.getVert_eq_support_getElem (by omega),
                    p.1.getVert_eq_support_getElem (by omega)]
                  intro heq
                  have := (List.Nodup.getElem_inj_iff p.2.support_nodup).mp heq
                  omega
                have hsub : ({prev, next} : Finset V) ⊆ T.neighborFinset x := by
                  intro y hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rw [T.mem_neighborFinset]
                  rcases hy with rfl | rfl
                  · exact hadj1.symm
                  · exact hadj2
                exact (Finset.card_pair hne_pn).symm.le.trans (Finset.card_le_card hsub)
          have hlift : ∀ {u v : V} (q : T.Walk u v), (∀ x ∈ q.support, x ∈ IntV) →
              ∀ (hu : u ∈ IntV) (hv : v ∈ IntV), (T.induce IntV).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
            intro u v q
            induction q with
            | nil => intro _ hu hv; exact SimpleGraph.Reachable.refl _
            | @cons u c v huc q ih =>
              intro hq hu hv
              have hc : c ∈ IntV := hq c (List.mem_cons_of_mem _ q.start_mem_support)
              exact (show (T.induce IntV).Adj ⟨u, hu⟩ ⟨c, hc⟩ from huc).reachable.trans
                (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hc hv)
          exact hlift p.1 hmem_p ha hb
        have hdeg_map (σ : T ≃g T) (x : V) : T.degree (σ x) = T.degree x := by
          simp only [SimpleGraph.degree]
          refine Finset.card_bij (fun y _ => σ.symm y)
            (fun y hy => (T.mem_neighborFinset _ _).mpr (by
              have := (T.mem_neighborFinset _ _).mp hy
              exact σ.map_rel_iff.mp (by simpa only [σ.apply_symm_apply] using this)))
            (fun y₁ _ y₂ _ h => σ.symm.injective h)
            (fun y hy => ⟨σ y, (T.mem_neighborFinset _ _).mpr
              (σ.map_rel_iff.mpr ((T.mem_neighborFinset _ _).mp hy)), σ.symm_apply_apply y⟩)
        let restrictAut (σ : T ≃g T) : T.induce IntV ≃g T.induce IntV :=
          { toEquiv :=
              { toFun := fun ⟨x, hx⟩ =>
                  ⟨σ x, by simp only [IntV, Set.mem_ofPred_eq, hdeg_map]; exact hx⟩
                invFun := fun ⟨x, hx⟩ => ⟨σ.symm x, by
                  have := hdeg_map σ (σ.symm x)
                  rw [σ.apply_symm_apply] at this
                  simp only [IntV, Set.mem_ofPred_eq, ← this]; exact hx⟩
                left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
                right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_symm_apply x) }
            map_rel_iff' := fun {_ _} => σ.map_rel_iff }
        rcases ih _ hlt_card hIntTree rfl with
          ⟨⟨c, hc⟩, hfix⟩ | ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hadj, hpres⟩
        · exact Or.inl ⟨c, fun σ => congrArg Subtype.val (hfix (restrictAut σ))⟩
        · refine Or.inr ⟨c₁, c₂, hadj, fun σ => ?_⟩
          rcases hpres (restrictAut σ) with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨congrArg Subtype.val h1', congrArg Subtype.val h2'⟩
          · exact Or.inr ⟨congrArg Subtype.val h1', congrArg Subtype.val h2'⟩

/-- **Lemma 5.4**: an involution-free finite tree has trivial automorphism group. -/
theorem aut_eq_one_of_involutionFree_tree {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hfree : IsInvolutionFree (ofSimpleGraph T))
    (σ : Aut (ofSimpleGraph T)) : σ = 1 := by
  classical
  by_contra hne
  let σS : T ≃g T := Iso.toSimpleGraphIso σ
  have hneS : σS ≠ SimpleGraph.Iso.refl := fun h => hne (by ext x; exact DFunLike.congr_fun h x)
  have hcontra_of_inv : ∀ τ : T ≃g T, τ ≠ SimpleGraph.Iso.refl → (∀ x, τ (τ x) = x) → False := by
    intro τ hτne hτinv
    exact (isInvolutionFree_iff _).mp hfree (Iso.ofSimpleGraphIso τ)
      ((isInvolution_iff _).mpr ⟨fun h1 => hτne (by ext x; exact DFunLike.congr_fun h1 x),
       by ext x; exact hτinv x⟩)
  rcases exists_aut_invariant_center_or_edge hT with ⟨c, hfix⟩ | ⟨c₁, c₂, hc12, hpres⟩
  · obtain ⟨τ, _, hτne, hτinv⟩ := exists_rooted_involution_of_ne_one hT c σS (hfix σS) hneS
    exact hcontra_of_inv τ hτne hτinv
  · rcases hpres σS with ⟨h1, _⟩ | ⟨h1, h2⟩
    · obtain ⟨τ, _, hτne, hτinv⟩ := exists_rooted_involution_of_ne_one hT c₁ σS h1 hneS
      exact hcontra_of_inv τ hτne hτinv
    · let H₁ : Set V := treeBranch hT c₂ c₁
      let H₂ : Set V := treeBranch hT c₁ c₂
      have hdisj : Disjoint H₁ H₂ := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        let p := (hT.existsUnique_path c₁ x).choose
        have hp : p.IsPath := (hT.existsUnique_path c₁ x).choose_spec.1
        have hp_not_nil : ¬ p.Nil := fun hnil => by
          have hx1' : c₁ = x :=
            SimpleGraph.Walk.eq_of_length_eq_zero (SimpleGraph.Walk.length_eq_zero_iff.mpr hnil)
          subst hx1'
          exact root_not_mem_treeBranch hT hc12 hx2
        have hpsnd : p.snd = c₂ := (hT.isAcyclic.eq_snd_of_adj_start hp hc12 hx2).symm
        have htail_eq : (hT.existsUnique_path c₂ x).choose = p.tail.copy hpsnd rfl :=
          path_eq_of_isAcyclic hT.isAcyclic (hT.existsUnique_path c₂ x).choose_spec.1
            ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hp.tail)
        dsimp only [H₁] at hx1
        rw [treeBranch, Set.mem_ofPred_eq, htail_eq, SimpleGraph.Walk.support_copy] at hx1
        have hnd := hp.support_nodup
        cases hpc : p with
        | nil => exact hp_not_nil (by rw [hpc]; exact SimpleGraph.Walk.Nil.nil)
        | cons _ q =>
          rw [hpc] at hnd hx1
          rw [support_tail_cons] at hx1
          exact (List.nodup_cons.mp hnd).1 hx1
      have hcover : ∀ x : V, x ∈ H₁ ∨ x ∈ H₂ := by
        intro x
        by_cases hx2 : x ∈ H₂
        · exact Or.inr hx2
        · left
          let p := (hT.existsUnique_path c₁ x).choose
          have hp : p.IsPath := (hT.existsUnique_path c₁ x).choose_spec.1
          have hq : (SimpleGraph.Walk.cons hc12.symm p).IsPath := hp.cons hx2
          have heq : (hT.existsUnique_path c₂ x).choose = SimpleGraph.Walk.cons hc12.symm p :=
            path_eq_of_isAcyclic hT.isAcyclic (hT.existsUnique_path c₂ x).choose_spec.1 hq
          dsimp only [H₁]
          rw [treeBranch, Set.mem_ofPred_eq, heq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ p.start_mem_support
      have hmap12 : ∀ x, x ∈ H₁ ↔ σS x ∈ H₂ := by
        intro x
        let p := (hT.existsUnique_path c₂ x).choose
        have hp : p.IsPath := (hT.existsUnique_path c₂ x).choose_spec.1
        let pσ : T.Walk c₁ (σS x) := (p.map σS.toHom).copy h2 rfl
        have hpσ : pσ.IsPath :=
          (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.map (f := σS.toHom) σS.injective)
        have heq : (hT.existsUnique_path c₁ (σS x)).choose = pσ :=
          path_eq_of_isAcyclic hT.isAcyclic (hT.existsUnique_path c₁ (σS x)).choose_spec.1 hpσ
        dsimp only [H₁, H₂]
        rw [treeBranch, treeBranch, Set.mem_ofPred_eq, Set.mem_ofPred_eq, heq]
        simp only [pσ, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
        exact ⟨fun h => ⟨c₁, h, h1⟩, fun ⟨w, hw, hw2⟩ =>
          (σS.injective (hw2.trans h1.symm)) ▸ hw⟩
      let f : V → V := fun x => if x ∈ H₁ then σS x else σS.symm x
      have hf_inv : ∀ x, f (f x) = x := by
        intro x
        dsimp only [f]
        by_cases hx1 : x ∈ H₁
        · have hσx2 : σS x ∈ H₂ := (hmap12 x).mp hx1
          have hσxn1 : σS x ∉ H₁ := Set.disjoint_right.mp hdisj hσx2
          simp only [hx1, hσxn1, ↓reduceIte, σS.symm_apply_apply]
        · have hx2 : x ∈ H₂ := (hcover x).resolve_left hx1
          have hsymm1 : σS.symm x ∈ H₁ := (hmap12 (σS.symm x)).mpr (by simpa using hx2)
          simp only [hx1, hsymm1, ↓reduceIte, σS.apply_symm_apply]
      have hf_adj : ∀ {x y : V}, T.Adj x y → T.Adj (f x) (f y) := by
        intro x y hxy
        dsimp only [f]
        by_cases hx1 : x ∈ H₁
        · by_cases hy1 : y ∈ H₁
          · simp only [hx1, hy1, ↓reduceIte]; exact σS.map_rel_iff.mpr hxy
          · have hyc2 : y = c₂ := by
              by_contra hne2
              exact hy1 (adj_preserves_treeBranch hT hc12.symm hx1 hxy hne2)
            subst y
            have hxc1 : x = c₁ := eq_of_mem_treeBranch_adj_root hT hc12.symm hxy.symm hx1
            subst x
            simp only [hx1, hy1, ↓reduceIte, h1]
            have hsymm2 : σS.symm c₂ = c₁ := by rw [← h1, σS.symm_apply_apply]
            rw [hsymm2]; exact hc12.symm
        · by_cases hy1 : y ∈ H₁
          · have hxc2 : x = c₂ := by
              by_contra hne2
              exact hx1 (adj_preserves_treeBranch hT hc12.symm hy1 hxy.symm hne2)
            subst x
            have hyc1 : y = c₁ := eq_of_mem_treeBranch_adj_root hT hc12.symm hxy hy1
            subst y
            simp only [hx1, hy1, ↓reduceIte, h1]
            have hsymm2 : σS.symm c₂ = c₁ := by rw [← h1, σS.symm_apply_apply]
            rw [hsymm2]; exact hc12
          · simp only [hx1, hy1, ↓reduceIte]; exact σS.symm.map_rel_iff.mpr hxy
      let τ : T ≃g T :=
        { toEquiv := ⟨f, f, hf_inv, hf_inv⟩
          map_rel_iff' := fun {a b} => ⟨fun h => by
            have h' : T.Adj (f (f a)) (f (f b)) := hf_adj h
            rwa [hf_inv a, hf_inv b] at h', hf_adj⟩ }
      have hτne : τ ≠ SimpleGraph.Iso.refl := fun heq => hc12.ne (by
        have h := DFunLike.congr_fun heq c₁
        change f c₁ = c₁ at h
        dsimp only [f] at h
        have hc1m : c₁ ∈ H₁ := mem_treeBranch_self hT
        simp only [hc1m, ↓reduceIte, h1] at h
        exact h.symm)
      exact hcontra_of_inv τ hτne hf_inv

end Papers.toc_v011a002
