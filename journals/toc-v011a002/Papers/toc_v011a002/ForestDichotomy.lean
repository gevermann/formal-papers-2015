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
public import Papers.toc_v011a002.DisconnectedTargets
public import Papers.toc_v011a002.ReductionSystem
public import Papers.toc_v011a002.TreeDichotomy
public import Papers.toc_v011a002.TrivialGraphs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Dichotomy for Finite Forests and Disconnected Witness (Section 6)

Combining the tree dichotomy (Theorem 3.8 / Theorem 5.6) with the connected-component reduction
for involution-free targets (Theorem 6.1), this module proves the full complexity dichotomy for
parity homomorphisms into arbitrary finite forests (Section 6 of Faben–Jerrum 2015), together with
an unconditional non-degenerate disconnected witness.

## Main results

* `isLoopless_and_acyclic_of_reducesStar_acyclic`: involution reduction preserves looplessness and
  acyclicity.
* `isInvolutionFree_componentSubgraph`: every connected component of an involution-free graph is
  involution-free.
* `forest_parityHColoring_dichotomy`, `forest_sharpModHColoring_dichotomy`,
  `forest_parityHColoring_dichotomy_exists`: complete dichotomy for all finite forests `H`.
* `disconnectedWitness`, `disconnectedWitness_isInvolutionFree`,
  `disconnectedWitness_parityHColoring_complete`: non-degenerate joint-hypothesis witness for
  Theorem 6.1.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph

universe u

/-! ### Acyclicity preservation and component involution-freeness -/

/-- Involution reduction preserves looplessness and acyclicity (without requiring connectedness). -/
theorem isLoopless_and_acyclic_of_reducesStar_acyclic {V W : Type u}
    {H : SimpleGraph V} (hA : H.IsAcyclic)
    {H₀ : LoopedGraph W} (hred : ReducesStar 2 (ofSimpleGraph H) H₀) :
    ∃ hL : H₀.IsLoopless, (H₀.toSimpleGraph hL).IsAcyclic := by
  suffices h : ∀ {U₁ U₂ : Type u} {G₁ : LoopedGraph U₁} {G₂ : LoopedGraph U₂},
      ReducesStar 2 G₁ G₂ →
      ∀ (hL₁ : G₁.IsLoopless), (G₁.toSimpleGraph hL₁).IsAcyclic →
      ∃ hL₂ : G₂.IsLoopless, (G₂.toSimpleGraph hL₂).IsAcyclic from
    h hred (isLoopless_ofSimpleGraph H) (by
      have heq : (ofSimpleGraph H).toSimpleGraph (isLoopless_ofSimpleGraph H) = H := by
        ext u v; rfl
      rwa [heq])
  intro U₁ U₂ G₁ G₂ hstar
  induction hstar with
  | iso e =>
    intro hL₁ hA₁
    have hL₂ : IsLoopless _ := (isLoopless_iff _).mpr fun v hv =>
      (isLoopless_iff _).mp hL₁ (e.symm v) (e.symm.map_adj_iff.mpr hv)
    let eS : toSimpleGraph _ hL₁ ≃g toSimpleGraph _ hL₂ :=
      { toEquiv := e.toEquiv, map_rel_iff' := e.map_adj_iff' }
    exact ⟨hL₂, eS.isAcyclic_iff.mp hA₁⟩
  | step σ _ e _ ih =>
    intro hL₁ hA₁
    have hLfix : (fixedSubgraph _ σ).IsLoopless := (isLoopless_iff _).mpr fun v hv =>
      (isLoopless_iff _).mp hL₁ v.1 hv
    have hAfix : ((fixedSubgraph _ σ).toSimpleGraph hLfix).IsAcyclic := by
      intro u c hc
      let emb : (fixedSubgraph _ σ).toSimpleGraph hLfix ↪g toSimpleGraph _ hL₁ :=
        { toEmbedding := Function.Embedding.subtype _
          map_rel_iff' := Iff.rfl }
      exact hA₁ (c.map emb.toHom) (hc.map emb.injective)
    have hL₂ : IsLoopless _ := (isLoopless_iff _).mpr fun v hv =>
      (isLoopless_iff _).mp hLfix (e.symm v) (e.symm.map_adj_iff.mpr hv)
    let eS : (fixedSubgraph _ σ).toSimpleGraph hLfix ≃g toSimpleGraph _ hL₂ :=
      { toEquiv := e.toEquiv, map_rel_iff' := e.map_adj_iff' }
    exact ih hL₂ (eS.isAcyclic_iff.mp hAfix)

/-- Every connected component of an involution-free graph is itself involution-free. -/
theorem isInvolutionFree_componentSubgraph {W : Type*}
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (c : H.eraseLoops.ConnectedComponent) :
    IsInvolutionFree (componentSubgraph H c) := by
  classical
  rw [isInvolutionFree_iff]
  intro τ hτ
  obtain ⟨hτne, hτsq⟩ := (isInvolution_iff τ).mp hτ
  let f (w : W) : W :=
    if hw : H.eraseLoops.connectedComponentMk w = c then (τ ⟨w, hw⟩).1 else w
  have hf_inv (w : W) : f (f w) = w := by
    dsimp only [f]
    by_cases hw : H.eraseLoops.connectedComponentMk w = c
    · rw [dite_eq_left hw, dite_eq_left (τ ⟨w, hw⟩).2]
      have h2 := DFunLike.congr_fun hτsq ⟨w, hw⟩
      exact congrArg Subtype.val h2
    · rw [dite_eq_right hw, dite_eq_right hw]
  have hf_adj : ∀ {u v : W}, H.Adj u v → H.Adj (f u) (f v) := by
    intro u v huv
    dsimp only [f]
    have hcomp_eq : H.eraseLoops.connectedComponentMk u =
        H.eraseLoops.connectedComponentMk v := by
      by_cases heq : u = v
      · rw [heq]
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (G := H.eraseLoops) ⟨heq, huv⟩)
    by_cases hu : H.eraseLoops.connectedComponentMk u = c
    · have hv : H.eraseLoops.connectedComponentMk v = c := hcomp_eq.symm.trans hu
      rw [dite_eq_left hu, dite_eq_left hv]
      exact τ.map_adj_iff.mpr huv
    · have hv : H.eraseLoops.connectedComponentMk v ≠ c := fun h => hu (hcomp_eq.trans h)
      rw [dite_eq_right hu, dite_eq_right hv]
      exact huv
  let σ : Aut H :=
    { toEquiv := ⟨f, f, hf_inv, hf_inv⟩
      map_adj_iff' := fun {u v} => ⟨fun h => by
        have h' : H.Adj (f (f u)) (f (f v)) := hf_adj h
        rwa [hf_inv u, hf_inv v] at h', hf_adj⟩ }
  have hσ_inv : IsInvolution σ := (isInvolution_iff σ).mpr ⟨fun h1 => hτne (by
    apply Iso.ext
    intro ⟨w, hw⟩
    have h := DFunLike.congr_fun h1 w
    change f w = w at h
    dsimp only [f] at h
    rw [dite_eq_left hw] at h
    exact Subtype.ext h), by apply Iso.ext; intro w; exact hf_inv w⟩
  exact (isInvolutionFree_iff H).mp hH σ hσ_inv

/-- Every nontrivial finite loopless acyclic involution-free graph contains a connected component
that is a nontrivial involution-free tree. -/
private theorem exists_nontrivial_tree_component_of_acyclic {W : Type*} [Finite W]
    (H₀ : LoopedGraph W) (hL : H₀.IsLoopless) (hA : (H₀.toSimpleGraph hL).IsAcyclic)
    (hfree : IsInvolutionFree H₀) (hgt : 1 < Nat.card W) :
    ∃ c : H₀.eraseLoops.ConnectedComponent,
      1 < Nat.card {w : W // H₀.eraseLoops.connectedComponentMk w = c} ∧
      ∃ hL₁ : (componentSubgraph H₀ c).IsLoopless,
        ((componentSubgraph H₀ c).toSimpleGraph hL₁).IsTree ∧
        IsInvolutionFree (componentSubgraph H₀ c) := by
  classical
  have hex_comp : ∃ c : H₀.eraseLoops.ConnectedComponent,
      1 < Nat.card {w : W // H₀.eraseLoops.connectedComponentMk w = c} := by
    by_contra hall
    push Not at hall
    have hno_adj : ∀ u v : W, ¬ H₀.Adj u v := by
      intro u v huv
      have hne : u ≠ v := fun h => (isLoopless_iff H₀).mp hL u (h ▸ huv)
      let c := H₀.eraseLoops.connectedComponentMk u
      have hvc : H₀.eraseLoops.connectedComponentMk v = c :=
        (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (G := H₀.eraseLoops) ⟨hne, huv⟩)).symm
      have hle1 := hall c
      have : Fintype {w : W // H₀.eraseLoops.connectedComponentMk w = c} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hle1
      have hsub : Subsingleton {w : W // H₀.eraseLoops.connectedComponentMk w = c} :=
        Fintype.card_le_one_iff_subsingleton.mp hle1
      exact hne (congrArg Subtype.val
        (Subsingleton.elim
          (⟨u, rfl⟩ : {w : W // H₀.eraseLoops.connectedComponentMk w = c}) ⟨v, hvc⟩))
    have : Fintype W := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card] at hgt
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hgt
    obtain ⟨u, v, huv⟩ := exists_pair_ne W
    let σ : Aut H₀ :=
      { toEquiv := Equiv.swap u v
        map_adj_iff' := fun {a b} => by simp [hno_adj] }
    have hσ : IsInvolution σ := (isInvolution_iff σ).mpr ⟨fun h1 => huv (by
      have h := DFunLike.congr_fun h1 u
      change Equiv.swap u v u = u at h
      rw [Equiv.swap_apply_left] at h
      exact h.symm), by
      apply Iso.ext; intro x
      change Equiv.swap u v (Equiv.swap u v x) = x
      exact Equiv.swap_apply_self u v x⟩
    exact (isInvolutionFree_iff H₀).mp hfree σ hσ
  obtain ⟨c, hc_card⟩ := hex_comp
  let H₁ := componentSubgraph H₀ c
  have hL₁ : H₁.IsLoopless := (isLoopless_iff H₁).mpr fun w hw =>
    (isLoopless_iff H₀).mp hL w.1 hw
  have hTree₁ : (H₁.toSimpleGraph hL₁).IsTree := by
    have hne : Nonempty {w : W // H₀.eraseLoops.connectedComponentMk w = c} :=
      (Nat.card_pos_iff.mp (by omega)).1
    have hconn : (H₁.toSimpleGraph hL₁).Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have hreach : H₀.eraseLoops.Reachable u.1 v.1 :=
        SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {a b : W} (w : H₀.eraseLoops.Walk a b)
          (ha : H₀.eraseLoops.connectedComponentMk a = c)
          (hb : H₀.eraseLoops.connectedComponentMk b = c),
          (H₁.toSimpleGraph hL₁).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy q ih =>
          intro hx hz
          have hy : H₀.eraseLoops.connectedComponentMk y = c :=
            (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)).symm.trans hx
          exact (SimpleGraph.Adj.reachable (G := H₁.toSimpleGraph hL₁)
            (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy.2).trans (ih hy hz)
      exact hlift w u.2 v.2
    have hA₁ : (H₁.toSimpleGraph hL₁).IsAcyclic := by
      intro u cyc hcyc
      let emb : H₁.toSimpleGraph hL₁ ↪g H₀.toSimpleGraph hL :=
        { toEmbedding := Function.Embedding.subtype _
          map_rel_iff' := Iff.rfl }
      exact hA (cyc.map emb.toHom) (hcyc.map emb.injective)
    exact ⟨hconn, hA₁⟩
  exact ⟨c, hc_card, hL₁, hTree₁, isInvolutionFree_componentSubgraph H₀ hfree c⟩

/-! ### Section 6: Dichotomy for all finite forests -/

/-- **Section 6 Forest Dichotomy**: let `H` be a finite forest (`H.IsAcyclic`) and `H*` be its
involution-free reduced form (`H →_2^* H*`).
* If `|V(H*)| ≤ 1`, then `⊕H-Colouring ∈ P`.
* If `|V(H*)| > 1`, then `⊕H-Colouring` is `⊕P`-complete under polynomial-time Turing reductions. -/
theorem forest_parityHColoring_dichotomy {V W : Type u} [Finite V] [Finite W]
    {H : SimpleGraph V} (hH : H.IsAcyclic)
    {H₀ : LoopedGraph W} (hred : ReducesStar 2 (ofSimpleGraph H) H₀)
    (hfree : IsInvolutionFree H₀) :
    (Nat.card W ≤ 1 → ParityHColoring (ofSimpleGraph H) ∈ P encGraph) ∧
    (1 < Nat.card W → ParityPTuringComplete encGraph (ParityHColoring (ofSimpleGraph H))) := by
  obtain ⟨hL, hA⟩ := isLoopless_and_acyclic_of_reducesStar_acyclic hH hred
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · exact parityHColoring_mem_P_of_reducesStar_trivial (ofSimpleGraph H) H₀ hred
      (isTrivialInvolutionFree_of_isLoopless_card_le_one H₀ hL hle)
  · obtain ⟨c, hc_card, hL₁, hTree₁, hfree₁⟩ :=
      exists_nontrivial_tree_component_of_acyclic H₀ hL hA hfree hgt
    let H₁ := componentSubgraph H₀ c
    have hof₁ : ofSimpleGraph (H₁.toSimpleGraph hL₁) = H₁ := by ext u v; rfl
    have hcomp₁ : ParityPTuringComplete encGraph (ParityHColoring H₁) := by
      rw [← hof₁]
      exact involutionFree_tree_parityHColoring_complete hTree₁ hc_card (by rw [hof₁]; exact hfree₁)
    rw [parityHColoring_eq_of_reducesStar hred]
    exact parityHColoring_hard_of_connectedComponent H₀ hfree c hcomp₁.2

/-- **Section 6 Forest Dichotomy (`#_2 P` view)**: for any finite forest `H` and involution-free
reduced form `H*`, `#_2 H-Colouring` is computable in polynomial time if `|V(H*)| ≤ 1`, and
`#_2 P`-complete if `|V(H*)| > 1`. -/
theorem forest_sharpModHColoring_dichotomy {V W : Type u} [Finite V] [Finite W]
    {H : SimpleGraph V} (hH : H.IsAcyclic)
    {H₀ : LoopedGraph W} (hred : ReducesStar 2 (ofSimpleGraph H) H₀)
    (hfree : IsInvolutionFree H₀) :
    (Nat.card W ≤ 1 →
      ComputableInPolyTime (SharpModHColoring 2 (ofSimpleGraph H)) encGraph encNat) ∧
    (1 < Nat.card W → SharpModPComplete 2 encGraph (SharpModHColoring 2 (ofSimpleGraph H))) := by
  obtain ⟨hL, hA⟩ := isLoopless_and_acyclic_of_reducesStar_acyclic hH hred
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · have hPmem : ParityHColoring (ofSimpleGraph H) ∈ P encGraph :=
      (forest_parityHColoring_dichotomy hH hred hfree).1 hle
    obtain ⟨f, hf, hfspec⟩ := hPmem
    have heq : SharpModHColoring 2 (ofSimpleGraph H) = fun G => (f G).toNat := by
      funext G
      have hG := hfspec G
      rw [mem_parityHColoring_iff, Nat.odd_iff] at hG
      rw [sharpModHColoring_eq]
      cases hfg : f G <;> simp only [hfg, Bool.false_eq_true, iff_false, iff_true] at hG <;>
        simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [heq]
    exact (ComputableInPolyTime.of_finite Bool.toNat).comp hf
  · obtain ⟨c, hc_card, hL₁, hTree₁, hfree₁⟩ :=
      exists_nontrivial_tree_component_of_acyclic H₀ hL hA hfree hgt
    let H₁ := componentSubgraph H₀ c
    have hof₁ : ofSimpleGraph (H₁.toSimpleGraph hL₁) = H₁ := by ext u v; rfl
    have htt₁ : PolyTimeTruthTableReducible encCNF encGraph ParitySAT (ParityHColoring H₁) := by
      rw [← hof₁]
      exact involutionFree_tree_polyTimeTruthTableReducible_from_ParitySAT hTree₁ hc_card
        (by rw [hof₁]; exact hfree₁)
    have htt₀ : PolyTimeTruthTableReducible encCNF encGraph ParitySAT (ParityHColoring H₀) :=
      polyTimeTruthTableReducible_trans htt₁
        (connectedComponent_polyTimeTruthTableReducible H₀ hfree c)
    rw [sharpModHColoring_two_eq_of_reducesStar hred, sharpModPComplete_iff]
    refine ⟨SharpModHColoring_mem_SharpModP 2 H₀, ?_⟩
    have h01 : ∀ G, SharpModHColoring 2 H₀ G ≤ 1 := fun G => by
      rw [sharpModHColoring_eq]; omega
    have hset : {G | SharpModHColoring 2 H₀ G = 1} = ParityHColoring H₀ := by
      ext G
      rw [Set.mem_ofPred_eq, sharpModHColoring_eq, mem_parityHColoring_iff, Nat.odd_iff]
    exact sharpModPHard_two_of_truthTable_from_ParitySAT h01 (hset ▸ htt₀)

/-- **Section 6 Forest Dichotomy (existential form)**: for every finite forest `H`, either
`⊕H-Colouring ∈ P` or `⊕H-Colouring` is `⊕P`-complete. -/
theorem forest_parityHColoring_dichotomy_exists {V : Type u} [Finite V]
    {H : SimpleGraph V} (hH : H.IsAcyclic) :
    ParityHColoring (ofSimpleGraph H) ∈ P encGraph ∨
      ParityPTuringComplete encGraph (ParityHColoring (ofSimpleGraph H)) := by
  obtain ⟨W, _, H₀, hred, hredForm⟩ := exists_reducedForm (ofSimpleGraph H) (k := 2) (by omega)
  have hfree : IsInvolutionFree H₀ :=
    (isInvolutionFree_iff_isReducedForm_two H₀).mpr hredForm
  have hdich := forest_parityHColoring_dichotomy hH hred hfree
  by_cases hle : Nat.card W ≤ 1
  · exact Or.inl (hdich.1 hle)
  · exact Or.inr (hdich.2 (by omega))

/-! ### Unconditional non-degenerate joint-hypothesis witness for Theorem 6.1 -/

/-- Disjoint union of `spiderTree7` and a single looped vertex on `Fin 7 ⊕ Unit`: a disconnected
involution-free graph containing `spiderTree7` as one of its connected components. -/
@[expose]
def disconnectedWitness : LoopedGraph (Fin 7 ⊕ Unit) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => spiderTree7.Adj a b
    | Sum.inr _, Sum.inr _ => True
    | _, _ => False
  symm {u v} h := by
    cases u <;> cases v
    · exact spiderTree7.symm.symm _ _ h
    · exact h
    · exact h
    · exact trivial

/-- Every automorphism of `disconnectedWitness` is the identity, so it is involution-free. -/
theorem disconnectedWitness_isInvolutionFree : IsInvolutionFree disconnectedWitness := by
  rw [isInvolutionFree_iff]
  intro σ hσ
  have hinr : σ (Sum.inr ()) = Sum.inr () := by
    have hloop : disconnectedWitness.Adj (σ (Sum.inr ())) (σ (Sum.inr ())) :=
      (σ.map_adj_iff (u := Sum.inr ()) (v := Sum.inr ())).mpr trivial
    cases hval : σ (Sum.inr ()) with
    | inl a =>
      rw [hval] at hloop
      exact absurd hloop (spiderTree7.loopless.irrefl a)
    | inr u => cases u; rfl
  have hinl (a : Fin 7) : ∃ b : Fin 7, σ (Sum.inl a) = Sum.inl b := by
    cases hval : σ (Sum.inl a) with
    | inl b => exact ⟨b, rfl⟩
    | inr u =>
      cases u
      exact absurd (σ.injective (hval.trans hinr.symm)) (by simp)
  have hsymm_inl (a : Fin 7) : ∃ b : Fin 7, σ.symm (Sum.inl a) = Sum.inl b := by
    cases hval : σ.symm (Sum.inl a) with
    | inl b => exact ⟨b, rfl⟩
    | inr u =>
      cases u
      have := congrArg σ hval
      rw [σ.apply_symm_apply, hinr] at this
      exact absurd this (by simp)
  let τ : Aut (ofSimpleGraph spiderTree7) :=
    { toEquiv :=
        { toFun := fun a => (hinl a).choose
          invFun := fun a => (hsymm_inl a).choose
          left_inv := fun a => by
            have h1 := (hinl a).choose_spec
            have h2 := (hsymm_inl (hinl a).choose).choose_spec
            have h3 := congrArg σ.symm h1
            rw [σ.symm_apply_apply] at h3
            exact Sum.inl.inj (h2.symm.trans h3.symm)
          right_inv := fun a => by
            have h1 := (hsymm_inl a).choose_spec
            have h2 := (hinl (hsymm_inl a).choose).choose_spec
            have h3 := congrArg σ h1
            rw [σ.apply_symm_apply] at h3
            exact Sum.inl.inj (h2.symm.trans h3.symm) }
      map_adj_iff' := fun {a b} => by
        have ha := (hinl a).choose_spec
        have hb := (hinl b).choose_spec
        have h := σ.map_adj_iff (u := Sum.inl a) (v := Sum.inl b)
        change disconnectedWitness.Adj (σ (Sum.inl a)) (σ (Sum.inl b)) ↔ spiderTree7.Adj a b at h
        rw [ha, hb] at h
        exact h }
  have hτ1 : τ = 1 := spiderTree7_aut_eq_one τ
  have hσ1 : σ = 1 := by
    apply Iso.ext
    intro x
    cases x with
    | inl a =>
      have ha := (hinl a).choose_spec
      have hta : (hinl a).choose = a := DFunLike.congr_fun hτ1 a
      rw [ha, hta]; rfl
    | inr u => cases u; exact hinr
  exact ((isInvolution_iff σ).mp hσ).1 hσ1

/-- Joint non-vacuity witness for Theorem 6.1: `⊕(disconnectedWitness)-Colouring` is
`⊕P`-complete via the `spiderTree7` connected component. -/
theorem disconnectedWitness_parityHColoring_complete :
    ParityPTuringComplete encGraph (ParityHColoring disconnectedWitness) := by
  let c := disconnectedWitness.eraseLoops.connectedComponentMk (Sum.inl 0)
  have hlift_reach : ∀ {x y : Fin 7}, spiderTree7.Reachable x y →
      disconnectedWitness.eraseLoops.Reachable (Sum.inl x) (Sum.inl y) := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b d hab q ih =>
      exact (SimpleGraph.Adj.reachable (G := disconnectedWitness.eraseLoops)
        ⟨fun h => hab.ne (Sum.inl.inj h), hab⟩).trans ih
  have heq_comp (w : Fin 7 ⊕ Unit) :
      disconnectedWitness.eraseLoops.connectedComponentMk w = c ↔ w.isLeft := by
    cases w with
    | inl a =>
      simp only [Sum.isLeft_inl, iff_true]
      exact SimpleGraph.ConnectedComponent.sound (hlift_reach (spiderTree7_isTree.connected a 0))
    | inr u =>
      cases u
      simp only [Sum.isLeft_inr, Bool.false_eq_true, iff_false]
      intro heq
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
      cases p with
      | @cons _ v _ h _ =>
        cases v with
        | inl _ => exact h.2
        | inr u => cases u; exact h.1 rfl
  let eEquiv : Fin 7 ≃
      {w : Fin 7 ⊕ Unit // disconnectedWitness.eraseLoops.connectedComponentMk w = c} :=
    { toFun := fun a => ⟨Sum.inl a, (heq_comp (Sum.inl a)).mpr rfl⟩
      invFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | Sum.inl a, _ => a
        | Sum.inr (), hx => absurd ((heq_comp (Sum.inr ())).mp hx) (by simp)
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by
        cases x with
        | inl a => rfl
        | inr u => cases u; exact absurd ((heq_comp (Sum.inr ())).mp hx) (by simp) }
  let eIso : Iso (ofSimpleGraph spiderTree7) (componentSubgraph disconnectedWitness c) :=
    { toEquiv := eEquiv
      map_adj_iff' := fun {_ _} => Iff.rfl }
  have hcomp_eq : ParityHColoring (componentSubgraph disconnectedWitness c) =
      ParityHColoring (ofSimpleGraph spiderTree7) := by
    ext G
    rw [mem_parityHColoring_iff, mem_parityHColoring_iff, sharpHColoring_eq, sharpHColoring_eq,
      homCount_congr (Iso.refl _) eIso.symm]
  exact parityHColoring_hard_of_connectedComponent disconnectedWitness
    disconnectedWitness_isInvolutionFree c
    (hcomp_eq.symm ▸ spiderTree7_parityHColoring_complete.2)

end Papers.toc_v011a002
