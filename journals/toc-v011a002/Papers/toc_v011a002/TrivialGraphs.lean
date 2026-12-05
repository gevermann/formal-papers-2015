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
public import Papers.toc_v011a002.ReductionSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Card

/-!
# Trivial Involution-Free Graphs and Tractable Reductions (Section 5)

This module formalizes the tractability half of Section 5 of Faben–Jerrum (2015):
* **Lemma 5.1**: exact polynomial-time counting (`FP`) and parity solvability (`P`) for the four
  trivial involution-free graphs (List 5.1): the null graph, the single unlooped vertex, the single
  looped vertex, and the two-vertex disconnected graph with one loop and one non-loop.
* **Corollary 5.2**: any finite graph reducing by involutions to one of the four trivial graphs has
  `⊕H-Colouring ∈ P`.
* **Remark after Corollary 5.2**: involution reductions of complete looped graphs and complete
  bipartite loopless graphs to graphs in List 5.1.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph

universe u

/-! ### Lemma 5.1 and Corollary 5.2: The four trivial involution-free graphs -/

/-- Exact count for `nullGraph`: `1` if `G` has no vertices, `0` otherwise. -/
theorem sharpHColoring_nullGraph (G : Cslib.Complexity.Graph) :
    SharpHColoring nullGraph G = if G.vertices.isEmpty then 1 else 0 := by
  rw [sharpHColoring_eq, homCount_eq_card]
  by_cases hv : G.vertices = []
  · simp only [hv, List.isEmpty_nil, ↓reduceIte]
    have e : Hom (toLoopedGraph G) nullGraph ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ =>
          ⟨fun ⟨_, hx⟩ => by simp [hv] at hx,
           fun {u} _ => by cases u with | mk _ hu => simp [hv] at hu⟩
        left_inv := fun f => by ext ⟨_, hx⟩; simp [hv] at hx
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  · obtain ⟨v, rest, hv'⟩ := List.exists_cons_of_ne_nil hv
    simp only [hv', List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have : IsEmpty (Hom (toLoopedGraph G) nullGraph) :=
      ⟨fun f => Empty.elim (f ⟨v, by simp [hv']⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Exact count for `singleLoopless`: `1` iff `G` has no looped adjacency among declared
vertices. -/
theorem sharpHColoring_singleLoopless (G : Cslib.Complexity.Graph) :
    SharpHColoring singleLoopless G =
      if G.vertices.all (fun u => G.vertices.all fun v => !loopedAdjBool G u v) then 1 else 0 := by
  rw [sharpHColoring_eq, homCount_eq_card]
  by_cases h : G.vertices.all (fun u => G.vertices.all fun v => !loopedAdjBool G u v) = true
  · simp only [h, ↓reduceIte]
    simp only [List.all_eq_true, Bool.not_eq_true', loopedAdjBool_eq_false_iff] at h
    have e : Hom (toLoopedGraph G) singleLoopless ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => (), fun {u v} huv => h u.1 u.2 v.1 v.2 huv⟩
        left_inv := fun _ => Hom.ext fun _ => Subsingleton.elim _ _
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hnot : ∃ u : {w // w ∈ G.vertices}, ∃ v : {w // w ∈ G.vertices},
        (toLoopedGraph G).Adj u v := by
      by_contra hall
      push Not at hall
      apply h
      simp only [List.all_eq_true, Bool.not_eq_true', loopedAdjBool_eq_false_iff]
      intro u hu v hv
      exact hall ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨u, v, huv⟩ := hnot
    have : IsEmpty (Hom (toLoopedGraph G) singleLoopless) :=
      ⟨fun f => f.map_adj huv⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Exact count for `singleLooped`: always `1`. -/
theorem sharpHColoring_singleLooped (G : Cslib.Complexity.Graph) :
    SharpHColoring singleLooped G = 1 := by
  rw [sharpHColoring_eq, homCount_eq_card]
  have e : Hom (toLoopedGraph G) singleLooped ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => (), fun _ => trivial⟩
      left_inv := fun _ => Hom.ext fun _ => Subsingleton.elim _ _
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- Executable count of isolated vertices in `G` (vertices with no incident edges or loops). -/
def isolatedVertexCount (G : Cslib.Complexity.Graph) : ℕ :=
  G.distinctVertices.countP fun u => G.distinctVertices.all fun v => !loopedAdjBool G u v

private theorem list_countP_eq_card_fin {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = (Finset.univ.filter fun i : Fin L.length => p L[i.1] = true).card := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ih]
    have hsplit :
        (Finset.univ.filter fun i : Fin (t.length + 1) => p (a :: t)[i.1] = true).card =
          (if p a = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin t.length => p t[i.1] = true).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl
    change _ = (Finset.univ.filter fun i : Fin (t.length + 1) => p (a :: t)[i.1] = true).card
    rw [hsplit]
    cases p a <;> simp [Nat.add_comm]

/-- Exact count for `twoLoopedLoopless`: `2 ^ |Isol(G)|`. -/
theorem sharpHColoring_twoLoopedLoopless (G : Cslib.Complexity.Graph) :
    SharpHColoring twoLoopedLoopless G = 2 ^ isolatedVertexCount G := by
  classical
  let IsIsol (u : {v // v ∈ G.vertices}) : Prop :=
    ∀ v : {v // v ∈ G.vertices}, ¬ (toLoopedGraph G).Adj u v
  have hisol_iff (i : Fin G.distinctVertices.length) :
      (G.distinctVertices.all fun v => !loopedAdjBool G (G.distinctVertices.getD i 0) v) = true ↔
        IsIsol (G.vertexEquiv i) := by
    simp only [List.all_eq_true, Bool.not_eq_true', loopedAdjBool_eq_false_iff, IsIsol,
      toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff, Cslib.Complexity.Graph.mem_distinctVertices,
      Cslib.Complexity.Graph.vertexEquiv_apply]
    exact ⟨fun h v => h v.1 v.2, fun h v hv => h ⟨v, hv⟩⟩
  have hcount : isolatedVertexCount G = Fintype.card {u : {v // v ∈ G.vertices} // IsIsol u} := by
    rw [isolatedVertexCount, List.countP_eq_length_filter]
    have hcard_fin :
        Fintype.card {i : Fin G.distinctVertices.length //
          (G.distinctVertices.all fun v => !loopedAdjBool G (G.distinctVertices.getD i 0) v) =
            true} =
        (G.distinctVertices.filter fun u =>
          G.distinctVertices.all fun v => !loopedAdjBool G u v).length := by
      rw [← List.countP_eq_length_filter, list_countP_eq_card_fin]
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [List.getD_eq_getElem _ _ i.2] using hi⟩⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, by
            simpa only [List.getD_eq_getElem _ _ i.2] using (Finset.mem_filter.mp hi).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← hcard_fin]
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => ⟨G.vertexEquiv i, (hisol_iff i).mp hi⟩
        invFun := fun ⟨u, hu⟩ => ⟨G.vertexEquiv.symm u, (hisol_iff _).mpr (by
          simpa only [Equiv.apply_symm_apply] using hu)⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (G.vertexEquiv.symm_apply_apply i)
        right_inv := fun ⟨u, _⟩ => Subtype.ext (G.vertexEquiv.apply_symm_apply u) }
  have eHom : Hom (toLoopedGraph G) twoLoopedLoopless ≃
      ({u : {v // v ∈ G.vertices} // IsIsol u} → Bool) :=
    { toFun := fun φ u => φ u.1
      invFun := fun f =>
        { toFun := fun u => if hu : IsIsol u then f ⟨u, hu⟩ else true
          map_adj' := fun {u v} huv => by
            have hnu : ¬ IsIsol u := fun h => h v huv
            have hnv : ¬ IsIsol v := fun h => h u huv.symm
            simp [twoLoopedLoopless, hnu, hnv] }
      left_inv := fun φ => by
        apply Hom.ext; intro u
        change (if hu : IsIsol u then φ u else true) = φ u
        by_cases hu : IsIsol u
        · rw [dite_eq_left hu]
        · rw [dite_eq_right hu]
          simp only [IsIsol, not_forall, not_not] at hu
          obtain ⟨v, huv⟩ := hu
          exact (φ.map_adj huv).1.symm
      right_inv := fun f => by
        funext ⟨u, hu⟩
        change (if hu' : IsIsol u then f ⟨u, hu'⟩ else true) = f ⟨u, hu⟩
        rw [dite_eq_left hu] }
  have : Fintype (Hom (toLoopedGraph G) twoLoopedLoopless) := Fintype.ofFinite _
  rw [sharpHColoring_eq, homCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr eHom,
    Fintype.card_fun, Fintype.card_bool, hcount]

/-- **Lemma 5.1 (exact counting in `FP`)**: for any graph `H` in List 5.1, `#H-Colouring` is
computable in polynomial time (in binary). -/
theorem trivialInvolutionFree_sharpHColoring_polyTime {W : Type*} (H : LoopedGraph W)
    (hH : H.IsTrivialInvolutionFree) :
    ComputableInPolyTime (SharpHColoring H) encGraph encNat := by
  rw [isTrivialInvolutionFree_iff] at hH
  rcases hH with h | h | h | h
  · obtain ⟨e⟩ := h
    have heq : SharpHColoring H = fun G => if G.vertices.isEmpty then 1 else 0 := funext fun G => by
      rw [sharpHColoring_eq]
      exact (homCount_congr (Iso.refl _) e).trans
        (sharpHColoring_eq nullGraph G ▸ sharpHColoring_nullGraph G)
    rw [heq]
    have hcond : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices.isEmpty)
        encGraph encBool := by fun_prop
    exact ComputableInPolyTime.ite hcond (.const 1) (.const 0)
  · obtain ⟨e⟩ := h
    have heq : SharpHColoring H = fun G =>
        if G.vertices.all (fun u => G.vertices.all fun v => !loopedAdjBool G u v) then 1 else 0 :=
      funext fun G => by
        rw [sharpHColoring_eq]
        exact (homCount_congr (Iso.refl _) e).trans
          (sharpHColoring_eq singleLoopless G ▸ sharpHColoring_singleLoopless G)
    rw [heq]
    have hcond : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph =>
          G.vertices.all fun u => G.vertices.all fun v => !loopedAdjBool G u v)
        encGraph encBool := by
      refine ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop) ?_
      refine ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop) ?_
      fun_prop
    exact ComputableInPolyTime.ite hcond (.const 1) (.const 0)
  · obtain ⟨e⟩ := h
    have heq : SharpHColoring H = fun _ => 1 := funext fun G => by
      rw [sharpHColoring_eq]
      exact (homCount_congr (Iso.refl _) e).trans
        (sharpHColoring_eq singleLooped G ▸ sharpHColoring_singleLooped G)
    rw [heq]
    exact .const 1
  · obtain ⟨e⟩ := h
    have heq : SharpHColoring H = fun G => 2 ^ isolatedVertexCount G := funext fun G => by
      rw [sharpHColoring_eq]
      exact (homCount_congr (Iso.refl _) e).trans
        (sharpHColoring_eq twoLoopedLoopless G ▸ sharpHColoring_twoLoopedLoopless G)
    rw [heq]
    have hisol : ComputableInPolyTime isolatedVertexCount encGraph encUnary := by
      unfold isolatedVertexCount
      refine ComputableInPolyTime.countPWithInput (encA := encNat) (by fun_prop) ?_
      refine ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop) ?_
      fun_prop
    exact ComputableInPolyTime.binary_two_pow.comp hisol

/-- **Lemma 5.1 (parity in `P`)**: for any graph `H` in List 5.1, `⊕H-Colouring ∈ P`. -/
theorem trivialInvolutionFree_parityHColoring_mem_P {W : Type*} (H : LoopedGraph W)
    (hH : H.IsTrivialInvolutionFree) :
    ParityHColoring H ∈ P encGraph := by
  have hfp := trivialInvolutionFree_sharpHColoring_polyTime H hH
  have hpar : ComputableInPolyTime (fun G => decide (SharpHColoring H G % 2 = 1))
      encGraph encBool :=
    (ComputableInPolyTime.binary_mod.comp (hfp.prod (.const 2))).decide_eq' (.const 1)
  exact ⟨_, hpar, fun G => by rw [mem_parityHColoring_iff, Nat.odd_iff, decide_eq_true_eq]⟩

/-- **Corollary 5.2**: if `H` reduces by involutions to a graph `H₀` in List 5.1, then
`⊕H-Colouring ∈ P`. -/
theorem parityHColoring_mem_P_of_reducesStar_trivial {V W : Type u} [Finite V] [Finite W]
    (H : LoopedGraph V) (H₀ : LoopedGraph W)
    (hred : ReducesStar 2 H H₀) (hH₀ : H₀.IsTrivialInvolutionFree) :
    ParityHColoring H ∈ P encGraph := by
  have heq : ParityHColoring H = ParityHColoring H₀ := by
    ext G
    have hmod := homCount_modeq_of_reducesStar Nat.prime_two hred (toLoopedGraph G)
    rw [Nat.ModEq] at hmod
    rw [mem_parityHColoring_iff, mem_parityHColoring_iff, sharpHColoring_eq, sharpHColoring_eq,
      Nat.odd_iff, Nat.odd_iff]
    exact ⟨fun h => hmod.symm.trans h, fun h => hmod.trans h⟩
  rw [heq]
  exact trivialInvolutionFree_parityHColoring_mem_P H₀ hH₀

/-! ### Remark after Corollary 5.2: Complete looped and complete bipartite graphs -/

/-- Complete graph with loops everywhere on `Fin n`. -/
@[expose]
def completeLoopedGraph (n : ℕ) : LoopedGraph (Fin n) where
  Adj _ _ := True
  symm := fun _ => trivial

/-- Complete bipartite loopless graph `K_{a, b}` on `Fin a ⊕ Fin b`. -/
@[expose]
def completeBipartiteLoopedGraph (a b : ℕ) : LoopedGraph (Fin a ⊕ Fin b) where
  Adj x y := (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
  symm := fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)

/-- **Remark (Section 5)**: a complete graph with loops everywhere on `n` vertices reduces by
involutions to `nullGraph` if `n` is even and to `singleLooped` if `n` is odd. -/
theorem reducesStar_completeLoopedGraph (n : ℕ) :
    if Even n then ReducesStar 2 (completeLoopedGraph n) nullGraph
    else ReducesStar 2 (completeLoopedGraph n) singleLooped := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Even.zero, ↓reduceIte]
      exact ReducesStar.iso ⟨Equiv.equivOfIsEmpty _ _, fun {u _} => Fin.elim0 u⟩
    | 1 =>
      simp only [Nat.not_even_one, ↓reduceIte]
      exact ReducesStar.iso
        ⟨Equiv.equivPUnit _, fun {_ _} => by simp [completeLoopedGraph, singleLooped]⟩
    | m + 2 =>
      let e0 : Fin (m + 2) := ⟨0, by omega⟩
      let e1 : Fin (m + 2) := ⟨1, by omega⟩
      let σ : Aut (completeLoopedGraph (m + 2)) :=
        { toEquiv := Equiv.swap e0 e1
          map_adj_iff' := fun {_ _} => Iff.rfl }
      have hord : orderOf σ = 2 := by
        rw [← isInvolution_iff_orderOf_eq_two, isInvolution_iff]
        refine ⟨fun h1 => by
          have h := DFunLike.congr_fun h1 e0
          change Equiv.swap e0 e1 e0 = e0 at h
          rw [Equiv.swap_apply_left] at h
          have hv := congrArg Fin.val h
          dsimp only [e0, e1] at hv; omega,
          by apply Iso.ext; intro x; rw [Aut.mul_apply, Aut.one_apply]
             change Equiv.swap e0 e1 (Equiv.swap e0 e1 x) = x
             exact Equiv.swap_apply_self _ _ _⟩
      have eFix : Iso ((completeLoopedGraph (m + 2)).fixedSubgraph σ) (completeLoopedGraph m) :=
        { toEquiv :=
            { toFun := fun ⟨i, hi⟩ =>
                ⟨i.1 - 2, by
                  have hne0 : i ≠ e0 := fun h => by
                    rw [h] at hi
                    change Equiv.swap e0 e1 e0 = e0 at hi
                    rw [Equiv.swap_apply_left] at hi
                    have hv := congrArg Fin.val hi
                    dsimp only [e0, e1] at hv; omega
                  have hne1 : i ≠ e1 := fun h => by
                    rw [h] at hi
                    change Equiv.swap e0 e1 e1 = e1 at hi
                    rw [Equiv.swap_apply_right] at hi
                    have hv := congrArg Fin.val hi
                    dsimp only [e0, e1] at hv; omega
                  have h0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
                  have h1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
                  omega⟩
              invFun := fun j =>
                ⟨⟨j.1 + 2, by omega⟩, by
                  change Equiv.swap e0 e1 ⟨j.1 + 2, by omega⟩ = ⟨j.1 + 2, by omega⟩
                  have hne0 : (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) ≠ e0 := by
                    intro h; have hv := congrArg Fin.val h; dsimp only [e0] at hv; omega
                  have hne1 : (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) ≠ e1 := by
                    intro h; have hv := congrArg Fin.val h; dsimp only [e1] at hv; omega
                  exact Equiv.swap_apply_of_ne_of_ne hne0 hne1⟩
              left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by
                dsimp only
                have hne0 : i.1 ≠ 0 := fun h => by
                  have hi0 : i = e0 := Fin.ext h
                  rw [hi0] at hi
                  change Equiv.swap e0 e1 e0 = e0 at hi
                  rw [Equiv.swap_apply_left] at hi
                  have hv := congrArg Fin.val hi
                  dsimp only [e0, e1] at hv; omega
                have hne1 : i.1 ≠ 1 := fun h => by
                  have hi1 : i = e1 := Fin.ext h
                  rw [hi1] at hi
                  change Equiv.swap e0 e1 e1 = e1 at hi
                  rw [Equiv.swap_apply_right] at hi
                  have hv := congrArg Fin.val hi
                  dsimp only [e0, e1] at hv; omega
                omega))
              right_inv := fun j => Fin.ext (by dsimp only; omega) }
          map_adj_iff' := fun {_ _} => Iff.rfl }
      have hih := ih m (by omega)
      have hev : Even (m + 2) ↔ Even m := by
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k + 1, by omega⟩
      by_cases hm : Even m
      · have hm2 : Even (m + 2) := hev.mpr hm
        simp only [hm2, ↓reduceIte]
        simp only [hm, ↓reduceIte] at hih
        exact ReducesStar.step σ hord eFix hih
      · have hm2 : ¬ Even (m + 2) := mt hev.mp hm
        simp only [hm2, ↓reduceIte]
        simp only [hm, ↓reduceIte] at hih
        exact ReducesStar.step σ hord eFix hih

/-- **Remark (Section 5)**: a complete bipartite loopless graph `K_{a, b}` reduces by involutions
to `nullGraph` if `a + b` is even and to `singleLoopless` if `a + b` is odd. -/
theorem reducesStar_completeBipartiteLoopedGraph (a b : ℕ) :
    if Even (a + b) then ReducesStar 2 (completeBipartiteLoopedGraph a b) nullGraph
    else ReducesStar 2 (completeBipartiteLoopedGraph a b) singleLoopless := by
  suffices h : ∀ n a b : ℕ, a + b = n →
      if Even (a + b) then ReducesStar 2 (completeBipartiteLoopedGraph a b) nullGraph
      else ReducesStar 2 (completeBipartiteLoopedGraph a b) singleLoopless from h (a + b) a b rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hab
    by_cases ha2 : 2 ≤ a
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      let e0 : Fin (a' + 2) ⊕ Fin b := Sum.inl ⟨0, by omega⟩
      let e1 : Fin (a' + 2) ⊕ Fin b := Sum.inl ⟨1, by omega⟩
      let σ : Aut (completeBipartiteLoopedGraph (a' + 2) b) :=
        { toEquiv := Equiv.swap e0 e1
          map_adj_iff' := fun {u v} => by
            have hL (x : Fin (a' + 2) ⊕ Fin b) : (Equiv.swap e0 e1 x).isLeft = x.isLeft := by
              by_cases h0 : x = e0
              · subst h0; simp [e0, e1]
              · by_cases h1 : x = e1
                · subst h1; simp [e0, e1]
                · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
            have hR (x : Fin (a' + 2) ⊕ Fin b) : (Equiv.swap e0 e1 x).isRight = x.isRight := by
              by_cases h0 : x = e0
              · subst h0; simp [e0, e1]
              · by_cases h1 : x = e1
                · subst h1; simp [e0, e1]
                · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
            simp [completeBipartiteLoopedGraph, hL, hR] }
      have hord : orderOf σ = 2 := by
        rw [← isInvolution_iff_orderOf_eq_two, isInvolution_iff]
        refine ⟨fun h1 => by
          have h := DFunLike.congr_fun h1 e0
          change Equiv.swap e0 e1 e0 = e0 at h
          rw [Equiv.swap_apply_left] at h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          dsimp only at hv; omega,
          by apply Iso.ext; intro x; rw [Aut.mul_apply, Aut.one_apply]
             change Equiv.swap e0 e1 (Equiv.swap e0 e1 x) = x
             exact Equiv.swap_apply_self _ _ _⟩
      let eqvFix : {x : Fin (a' + 2) ⊕ Fin b // σ x = x} ≃ (Fin a' ⊕ Fin b) :=
        { toFun := fun ⟨x, hx⟩ =>
            match x with
            | Sum.inl i => Sum.inl ⟨i.1 - 2, by
                have h0 : i.1 ≠ 0 := fun h => by
                  have : Sum.inl i = e0 := congrArg Sum.inl (Fin.ext h)
                  rw [this] at hx
                  change Equiv.swap e0 e1 e0 = e0 at hx
                  rw [Equiv.swap_apply_left] at hx
                  have hv := congrArg Fin.val (Sum.inl.inj hx); dsimp only at hv; omega
                have h1 : i.1 ≠ 1 := fun h => by
                  have : Sum.inl i = e1 := congrArg Sum.inl (Fin.ext h)
                  rw [this] at hx
                  change Equiv.swap e0 e1 e1 = e1 at hx
                  rw [Equiv.swap_apply_right] at hx
                  have hv := congrArg Fin.val (Sum.inl.inj hx); dsimp only at hv; omega
                omega⟩
            | Sum.inr j => Sum.inr j
          invFun := fun y =>
            match y with
            | Sum.inl i => ⟨Sum.inl ⟨i.1 + 2, by omega⟩, by
                change Equiv.swap e0 e1 (Sum.inl ⟨i.1 + 2, by omega⟩) =
                  Sum.inl ⟨i.1 + 2, by omega⟩
                refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
                · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv; omega
                · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv; omega⟩
            | Sum.inr j =>
                ⟨Sum.inr j, by
                  change Equiv.swap e0 e1 (Sum.inr j) = Sum.inr j
                  exact Equiv.swap_apply_of_ne_of_ne (by simp [e0]) (by simp [e1])⟩
          left_inv := fun ⟨x, hx⟩ => by
            rcases x with i | j
            · refine Subtype.ext (congrArg Sum.inl (Fin.ext ?_))
              dsimp only
              have h0 : i.1 ≠ 0 := fun h => by
                have : Sum.inl i = e0 := congrArg Sum.inl (Fin.ext h)
                rw [this] at hx
                change Equiv.swap e0 e1 e0 = e0 at hx
                rw [Equiv.swap_apply_left] at hx
                have hv := congrArg Fin.val (Sum.inl.inj hx); dsimp only at hv; omega
              have h1 : i.1 ≠ 1 := fun h => by
                have : Sum.inl i = e1 := congrArg Sum.inl (Fin.ext h)
                rw [this] at hx
                change Equiv.swap e0 e1 e1 = e1 at hx
                rw [Equiv.swap_apply_right] at hx
                have hv := congrArg Fin.val (Sum.inl.inj hx); dsimp only at hv; omega
              omega
            · rfl
          right_inv := fun y => by
            rcases y with i | j
            · exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            · rfl }
      have eFix : Iso ((completeBipartiteLoopedGraph (a' + 2) b).fixedSubgraph σ)
          (completeBipartiteLoopedGraph a' b) :=
        { toEquiv := eqvFix
          map_adj_iff' := fun {u v} => by
            rw [fixedSubgraph_adj]
            rcases u with ⟨i | j, _⟩ <;> rcases v with ⟨i' | j', _⟩ <;>
              simp [eqvFix, completeBipartiteLoopedGraph] }
      have hih := ih (a' + b) (by omega) a' b rfl
      have hev : Even (a' + 2 + b) ↔ Even (a' + b) := by
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k + 1, by omega⟩
      by_cases hm : Even (a' + b)
      · have hm2 : Even (a' + 2 + b) := hev.mpr hm
        simp only [hm2, ↓reduceIte]; simp only [hm, ↓reduceIte] at hih
        exact ReducesStar.step σ hord eFix hih
      · have hm2 : ¬ Even (a' + 2 + b) := mt hev.mp hm
        simp only [hm2, ↓reduceIte]; simp only [hm, ↓reduceIte] at hih
        exact ReducesStar.step σ hord eFix hih
    · by_cases hb2 : 2 ≤ b
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        let e0 : Fin a ⊕ Fin (b' + 2) := Sum.inr ⟨0, by omega⟩
        let e1 : Fin a ⊕ Fin (b' + 2) := Sum.inr ⟨1, by omega⟩
        let σ : Aut (completeBipartiteLoopedGraph a (b' + 2)) :=
          { toEquiv := Equiv.swap e0 e1
            map_adj_iff' := fun {u v} => by
              have hL (x : Fin a ⊕ Fin (b' + 2)) : (Equiv.swap e0 e1 x).isLeft = x.isLeft := by
                by_cases h0 : x = e0
                · subst h0; simp [e0, e1]
                · by_cases h1 : x = e1
                  · subst h1; simp [e0, e1]
                  · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
              have hR (x : Fin a ⊕ Fin (b' + 2)) : (Equiv.swap e0 e1 x).isRight = x.isRight := by
                by_cases h0 : x = e0
                · subst h0; simp [e0, e1]
                · by_cases h1 : x = e1
                  · subst h1; simp [e0, e1]
                  · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
              simp [completeBipartiteLoopedGraph, hL, hR] }
        have hord : orderOf σ = 2 := by
          rw [← isInvolution_iff_orderOf_eq_two, isInvolution_iff]
          refine ⟨fun h1 => by
            have h := DFunLike.congr_fun h1 e0
            change Equiv.swap e0 e1 e0 = e0 at h
            rw [Equiv.swap_apply_left] at h
            have hv := congrArg Fin.val (Sum.inr.inj h)
            dsimp only at hv; omega,
            by apply Iso.ext; intro x; rw [Aut.mul_apply, Aut.one_apply]
               change Equiv.swap e0 e1 (Equiv.swap e0 e1 x) = x
               exact Equiv.swap_apply_self _ _ _⟩
        let eqvFix : {x : Fin a ⊕ Fin (b' + 2) // σ x = x} ≃ (Fin a ⊕ Fin b') :=
          { toFun := fun ⟨x, hx⟩ =>
              match x with
              | Sum.inl i => Sum.inl i
              | Sum.inr j => Sum.inr ⟨j.1 - 2, by
                  have h0 : j.1 ≠ 0 := fun h => by
                    have : Sum.inr j = e0 := congrArg Sum.inr (Fin.ext h)
                    rw [this] at hx
                    change Equiv.swap e0 e1 e0 = e0 at hx
                    rw [Equiv.swap_apply_left] at hx
                    have hv := congrArg Fin.val (Sum.inr.inj hx); dsimp only at hv; omega
                  have h1 : j.1 ≠ 1 := fun h => by
                    have : Sum.inr j = e1 := congrArg Sum.inr (Fin.ext h)
                    rw [this] at hx
                    change Equiv.swap e0 e1 e1 = e1 at hx
                    rw [Equiv.swap_apply_right] at hx
                    have hv := congrArg Fin.val (Sum.inr.inj hx); dsimp only at hv; omega
                  omega⟩
            invFun := fun y =>
              match y with
              | Sum.inl i =>
                  ⟨Sum.inl i, by
                    change Equiv.swap e0 e1 (Sum.inl i) = Sum.inl i
                    exact Equiv.swap_apply_of_ne_of_ne (by simp [e0]) (by simp [e1])⟩
              | Sum.inr j => ⟨Sum.inr ⟨j.1 + 2, by omega⟩, by
                  change Equiv.swap e0 e1 (Sum.inr ⟨j.1 + 2, by omega⟩) =
                    Sum.inr ⟨j.1 + 2, by omega⟩
                  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
                  · intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; omega
                  · intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; omega⟩
            left_inv := fun ⟨x, hx⟩ => by
              rcases x with i | j
              · rfl
              · refine Subtype.ext (congrArg Sum.inr (Fin.ext ?_))
                dsimp only
                have h0 : j.1 ≠ 0 := fun h => by
                  have : Sum.inr j = e0 := congrArg Sum.inr (Fin.ext h)
                  rw [this] at hx
                  change Equiv.swap e0 e1 e0 = e0 at hx
                  rw [Equiv.swap_apply_left] at hx
                  have hv := congrArg Fin.val (Sum.inr.inj hx); dsimp only at hv; omega
                have h1 : j.1 ≠ 1 := fun h => by
                  have : Sum.inr j = e1 := congrArg Sum.inr (Fin.ext h)
                  rw [this] at hx
                  change Equiv.swap e0 e1 e1 = e1 at hx
                  rw [Equiv.swap_apply_right] at hx
                  have hv := congrArg Fin.val (Sum.inr.inj hx); dsimp only at hv; omega
                omega
            right_inv := fun y => by
              rcases y with i | j
              · rfl
              · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)) }
        have eFix : Iso ((completeBipartiteLoopedGraph a (b' + 2)).fixedSubgraph σ)
            (completeBipartiteLoopedGraph a b') :=
          { toEquiv := eqvFix
            map_adj_iff' := fun {u v} => by
              rw [fixedSubgraph_adj]
              rcases u with ⟨i | j, _⟩ <;> rcases v with ⟨i' | j', _⟩ <;>
                simp [eqvFix, completeBipartiteLoopedGraph] }
        have hih' := ih (a + b') (by omega) a b' rfl
        have hev : Even (a + (b' + 2)) ↔ Even (a + b') := by
          constructor <;> rintro ⟨k, hk⟩
          · exact ⟨k - 1, by omega⟩
          · exact ⟨k + 1, by omega⟩
        by_cases hm : Even (a + b')
        · have hm2 : Even (a + (b' + 2)) := hev.mpr hm
          simp only [hm2, ↓reduceIte]; simp only [hm, ↓reduceIte] at hih'
          exact ReducesStar.step σ hord eFix hih'
        · have hm2 : ¬ Even (a + (b' + 2)) := mt hev.mp hm
          simp only [hm2, ↓reduceIte]; simp only [hm, ↓reduceIte] at hih'
          exact ReducesStar.step σ hord eFix hih'
      · interval_cases a <;> interval_cases b
        · simp only [Nat.add_zero, Even.zero, ↓reduceIte]
          exact ReducesStar.iso ⟨Equiv.equivOfIsEmpty _ _, fun {u _} => by
            rcases u with u | u <;> exact Fin.elim0 u⟩
        · simp only [Nat.zero_add, Nat.not_even_one, ↓reduceIte]
          let e01 : (Fin 0 ⊕ Fin 1) ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => Sum.inr 0
              left_inv := fun x => by
                rcases x with x | x
                · exact Fin.elim0 x
                · exact congrArg Sum.inr (Subsingleton.elim _ _)
              right_inv := fun _ => rfl }
          exact ReducesStar.iso ⟨e01, fun {u v} => by
            rcases u with u | u <;> [exact Fin.elim0 u; rcases v with v | v <;>
              [exact Fin.elim0 v; simp [completeBipartiteLoopedGraph, singleLoopless]]]⟩
        · simp only [Nat.add_zero, Nat.not_even_one, ↓reduceIte]
          let e10 : (Fin 1 ⊕ Fin 0) ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => Sum.inl 0
              left_inv := fun x => by
                rcases x with x | x
                · exact congrArg Sum.inl (Subsingleton.elim _ _)
                · exact Fin.elim0 x
              right_inv := fun _ => rfl }
          exact ReducesStar.iso ⟨e10, fun {u v} => by
            rcases u with u | u <;> [rcases v with v | v <;>
              [simp [completeBipartiteLoopedGraph, singleLoopless]; exact Fin.elim0 v];
              exact Fin.elim0 u]⟩
        · have hev2 : Even (1 + 1) := ⟨1, rfl⟩
          simp only [hev2, ↓reduceIte]
          let σ : Aut (completeBipartiteLoopedGraph 1 1) :=
            { toEquiv := Equiv.sumComm (Fin 1) (Fin 1)
              map_adj_iff' := fun {u v} => by
                rcases u with u | u <;> rcases v with v | v <;>
                  simp [completeBipartiteLoopedGraph] }
          have hord : orderOf σ = 2 := by
            rw [← isInvolution_iff_orderOf_eq_two, isInvolution_iff]
            refine ⟨fun h1 => by
              have h := DFunLike.congr_fun h1 (Sum.inl 0)
              change Equiv.sumComm (Fin 1) (Fin 1) (Sum.inl 0) = Sum.inl 0 at h
              simp at h,
              by ext x; rcases x with x | x <;> rfl⟩
          have : IsEmpty {x : Fin 1 ⊕ Fin 1 // σ x = x} :=
            ⟨fun ⟨x, hx⟩ => by
              change Equiv.sumComm (Fin 1) (Fin 1) x = x at hx
              rcases x with x | x <;> simp at hx⟩
          exact ReducesStar.step σ hord
            ⟨Equiv.equivOfIsEmpty _ _, fun {u _} => isEmptyElim u⟩ (ReducesStar.refl _)

end Papers.toc_v011a002
