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

public import CslibFrontier.Computability.Complexity.Reduction.TruthTable
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import Papers.toc_v011a002.Defs
public import Papers.toc_v011a002.Pinning
public import Papers.toc_v011a002.PinningReduction
public import Papers.toc_v011a002.ReductionSystem
public import Papers.toc_v011a002.TreeDichotomy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Disconnected Target Graphs and Connected-Component Reductions (Theorem 6.1)

This module formalizes Theorem 6.1 of Faben–Jerrum (2015), together with transitivity of
polynomial-time truth-table reductions and executable polynomial-time connected-component
decomposition of encoded graphs.

## Main definitions

* `componentSubgraph`: the induced `LoopedGraph` on a connected component of `H.eraseLoops`.
* `reachMask`, `compReps`, `compGraph`: polynomial-time connected-component decomposition of
  encoded input graphs.

## Main results

* `polyTimeTruthTableReducible_trans`: transitivity of polynomial-time truth-table reductions.
* `connectedComponent_polyTimeTruthTableReducible`, `connectedComponent_polyTimeTuringReducible`
  (**Theorem 6.1**): if `H` is a finite involution-free looped graph and `H₁` is a connected
  component of `H`, then `⊕H₁-Colouring` is polynomial-time truth-table (and Turing) reducible to
  `⊕H-Colouring`.
* `parityHColoring_hard_of_connectedComponent`: if `⊕H₁-Colouring` is `⊕P`-hard for some connected
  component `H₁` of an involution-free graph `H`, then `⊕H-Colouring` is `⊕P`-complete.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph
open scoped BigOperators

/-! ### Transitivity of polynomial-time truth-table reductions -/

private theorem length_le_length_flatMap {α β : Type*} (L : List α) (f : α → List β) {a : α}
    (ha : a ∈ L) : (f a).length ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Transitivity of polynomial-time truth-table reductions: if `A ≤_tt^p B` and `B ≤_tt^p C`, then
`A ≤_tt^p C`. -/
theorem polyTimeTruthTableReducible_trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : PolyTimeTruthTableReducible encA encB A B)
    (hBC : PolyTimeTruthTableReducible encB encC B C) :
    PolyTimeTruthTableReducible encA encC A C := by
  classical
  obtain ⟨r₁, q₁, d₁, ⟨hr₁, hq₁, hd₁⟩, hspec₁⟩ := hAB
  obtain ⟨r₂, q₂, d₂, ⟨hr₂, hq₂, hd₂⟩, hspec₂⟩ := hBC
  let width (a : α) : ℕ :=
    ((List.range (r₁ a)).flatMap fun i => List.replicate (r₂ (q₁ (a, i))) false).length + 1
  have hwidth : ComputableInPolyTime width encA encUnary := by
    have hflat : ComputableInPolyTime
        (fun a => (List.range (r₁ a)).flatMap fun i => List.replicate (r₂ (q₁ (a, i))) false)
        encA encBits :=
      ComputableInPolyTime.flatMapToBitsWithInput
        (ComputableInPolyTime.range.comp hr₁)
        ((ComputableInPolyTime.bitsReplicate false).comp (hr₂.comp hq₁))
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits_comp hflat) (.const 1)
  have hwidth_pos (a : α) : 0 < width a := Nat.succ_pos _
  have hle_width (a : α) (i : ℕ) (hi : i < r₁ a) : r₂ (q₁ (a, i)) < width a := by
    have hlen_le := length_le_length_flatMap (List.range (r₁ a))
      (fun j => List.replicate (r₂ (q₁ (a, j))) false) (List.mem_range.mpr hi)
    rw [List.length_replicate] at hlen_le
    dsimp only [width]
    omega
  let r (a : α) : ℕ := r₁ a * width a
  let q (p : α × ℕ) : γ := q₂ (q₁ (p.1, p.2 / width p.1), p.2 % width p.1)
  let d (p : α × List Bool) : Bool :=
    d₁ (p.1, (List.range (r₁ p.1)).map fun i =>
      d₂ (q₁ (p.1, i), (p.2.drop (i * width p.1)).take (r₂ (q₁ (p.1, i)))))
  have hr : ComputableInPolyTime r encA encUnary :=
    ComputableInPolyTime.unary_mul' hr₁ hwidth
  have hq : ComputableInPolyTime q (encPair encA encUnary) encC := by
    have hdiv : ComputableInPolyTime (fun p : α × ℕ => p.2 / width p.1)
        (encPair encA encUnary) encUnary :=
      ComputableInPolyTime.unary_div' (.snd encA encUnary) (hwidth.comp (.fst encA encUnary))
    have hmod : ComputableInPolyTime (fun p : α × ℕ => p.2 % width p.1)
        (encPair encA encUnary) encUnary :=
      ComputableInPolyTime.unary_mod' (.snd encA encUnary) (hwidth.comp (.fst encA encUnary))
    exact hq₂.comp ((hq₁.comp ((ComputableInPolyTime.fst encA encUnary).prod hdiv)).prod hmod)
  have hd : ComputableInPolyTime d (encPair encA encBits) encBool := by
    have hfst : ComputableInPolyTime (fun p : α × List Bool => p.1)
        (encPair encA encBits) encA := .fst encA encBits
    have hinner : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ =>
          d₂ (q₁ (p.1.1, p.2), (p.1.2.drop (p.2 * width p.1.1)).take (r₂ (q₁ (p.1.1, p.2)))))
        (encPair (encPair encA encBits) encUnary) encBool := by
      have ha : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => p.1.1)
          (encPair (encPair encA encBits) encUnary) encA :=
        hfst.comp (.fst _ _)
      have hans : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => p.1.2)
          (encPair (encPair encA encBits) encUnary) encBits :=
        (ComputableInPolyTime.snd encA encBits).comp (.fst _ _)
      have hi : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => p.2)
          (encPair (encPair encA encBits) encUnary) encUnary := .snd _ _
      have hq1 : ComputableInPolyTime (fun p : (α × List Bool) × ℕ => q₁ (p.1.1, p.2))
          (encPair (encPair encA encBits) encUnary) encB :=
        hq₁.comp (ha.prod hi)
      have hdrop : ComputableInPolyTime
          (fun p : (α × List Bool) × ℕ => p.1.2.drop (p.2 * width p.1.1))
          (encPair (encPair encA encBits) encUnary) encBits :=
        ComputableInPolyTime.bitsDropWithInput hans
          (ComputableInPolyTime.unary_mul' hi (hwidth.comp ha))
      have htake : ComputableInPolyTime
          (fun p : (α × List Bool) × ℕ =>
            (p.1.2.drop (p.2 * width p.1.1)).take (r₂ (q₁ (p.1.1, p.2))))
          (encPair (encPair encA encBits) encUnary) encBits :=
        ComputableInPolyTime.bitsTakeWithInput hdrop (hr₂.comp hq1)
      exact hd₂.comp (hq1.prod htake)
    have hmap : ComputableInPolyTime
        (fun p : α × List Bool => (List.range (r₁ p.1)).map fun i =>
          d₂ (q₁ (p.1, i), (p.2.drop (i * width p.1)).take (r₂ (q₁ (p.1, i)))))
        (encPair encA encBits) encBits :=
      ComputableInPolyTime.mapToBitsWithInput
        ((ComputableInPolyTime.range.comp hr₁).comp hfst) hinner
    exact hd₁.comp (hfst.prod hmap)
  refine ⟨r, q, d, ⟨hr, hq, hd⟩, fun a => ?_⟩
  rw [hspec₁ a]
  dsimp only [d]
  refine (congrArg (fun l => d₁ (a, l) = true) ?_).to_iff
  rw [truthTableAnswers_eq_map_range]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < r₁ a := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range]
  have hslice :
      ((truthTableAnswers (q ⁻¹' C) r a).drop (i * width a)).take (r₂ (q₁ (a, i))) =
      truthTableAnswers (q₂ ⁻¹' C) r₂ (q₁ (a, i)) := by
    have hltW := hle_width a i hi
    rw [truthTableAnswers_eq_map_range, truthTableAnswers_eq_map_range]
    have hlen_lhs :
        ((((List.range (r a)).map fun k => decide ((a, k) ∈ q ⁻¹' C)).drop (i * width a)).take
          (r₂ (q₁ (a, i)))).length = r₂ (q₁ (a, i)) := by
      rw [List.length_take, List.length_drop, List.length_map, List.length_range]
      dsimp only [r]
      have hmul : (i + 1) * width a ≤ r₁ a * width a := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hmul
      omega
    refine List.ext_getElem (by rw [hlen_lhs, List.length_map, List.length_range])
      fun j hj1 hj2 => ?_
    have hj : j < r₂ (q₁ (a, i)) := by rwa [hlen_lhs] at hj1
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_map,
      List.getElem_range, List.getElem_range]
    have hdiv_eq : (i * width a + j) / width a = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hwidth_pos a),
        Nat.div_eq_of_lt (hj.trans hltW), Nat.zero_add]
    have hmod_eq : (i * width a + j) % width a = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hj.trans hltW)]
    simp only [Set.mem_preimage, q, hdiv_eq, hmod_eq]
  rw [hslice]
  have hbi := hspec₂ (q₁ (a, i))
  simp only [Set.mem_preimage]
  cases hval : d₂ (q₁ (a, i), truthTableAnswers (q₂ ⁻¹' C) r₂ (q₁ (a, i))) <;>
    rw [hval] at hbi <;>
    simp [hbi]

/-! ### Connected component induced subgraph and orbit parity -/

/-- The induced `LoopedGraph` on a connected component `c` of `H.eraseLoops`. -/
@[expose]
def componentSubgraph {W : Type*} (H : LoopedGraph W)
    (c : H.eraseLoops.ConnectedComponent) :
    LoopedGraph {w : W // H.eraseLoops.connectedComponentMk w = c} where
  Adj u v := H.Adj u.1 v.1
  symm h := H.symm h

@[simp]
theorem componentSubgraph_adj {W : Type*} (H : LoopedGraph W)
    (c : H.eraseLoops.ConnectedComponent)
    (u v : {w : W // H.eraseLoops.connectedComponentMk w = c}) :
    (componentSubgraph H c).Adj u v ↔ H.Adj u.1 v.1 :=
  Iff.rfl

/-- An automorphism of `H` induces an automorphism of `H.eraseLoops`. -/
private def autEraseLoops {W : Type*} {H : LoopedGraph W} (σ : Aut H) :
    H.eraseLoops ≃g H.eraseLoops where
  toEquiv := σ.toEquiv
  map_rel_iff' := fun {u v} => by
    rw [eraseLoops_adj, eraseLoops_adj]
    exact and_congr σ.injective.ne_iff (σ.map_adj_iff (u := u) (v := v))

/-- Connectedness preservation: any homomorphism `G → H` from a connected `LoopedGraph` maps all
vertices of `G` into the same connected component of `H.eraseLoops`. -/
private theorem hom_mem_same_component_of_preconnected {V W : Type*}
    {G : LoopedGraph V} {H : LoopedGraph W}
    (hG : G.eraseLoops.Preconnected) (φ : Hom G H) (u v : V) :
    H.eraseLoops.connectedComponentMk (φ u) = H.eraseLoops.connectedComponentMk (φ v) := by
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => rfl
  | @cons a b c hab q ih =>
    have hstep : H.eraseLoops.connectedComponentMk (φ a) =
        H.eraseLoops.connectedComponentMk (φ b) := by
      have hadjH : H.Adj (φ a) (φ b) := φ.map_adj hab.2
      by_cases heq : φ a = φ b
      · rw [heq]
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (G := H.eraseLoops) ⟨heq, hadjH⟩)
    exact hstep.trans ih

/-- For a preconnected graph `G` with root `r`, rooted homomorphisms `(G, r) → (H, h)` with `h` in
component `c` are in bijection with rooted homomorphisms `(G, r) → (componentSubgraph H c, h)`. -/
private def rootedHomComponentEquiv {V W : Type*}
    {G : LoopedGraph V} (hG : G.eraseLoops.Preconnected) (r : V)
    (H : LoopedGraph W) (c : H.eraseLoops.ConnectedComponent)
    (h : {w : W // H.eraseLoops.connectedComponentMk w = c}) :
    RootedHom ⟨G, r⟩ ⟨H, h.1⟩ ≃ RootedHom ⟨G, r⟩ ⟨componentSubgraph H c, h⟩ where
  toFun φ :=
    { toHom :=
        { toFun := fun v => ⟨φ v, (hom_mem_same_component_of_preconnected hG φ.toHom r v).symm.trans
            (by
              have hroot : φ.toHom r = h.1 := φ.map_root
              rw [hroot]; exact h.2)⟩
          map_adj' := fun hab => φ.map_adj hab }
      map_root' := Subtype.ext φ.map_root }
  invFun ψ :=
    { toHom :=
        { toFun := fun v => (ψ v).1
          map_adj' := fun hab => ψ.map_adj hab }
      map_root' := congrArg Subtype.val ψ.map_root }
  left_inv _ := RootedHom.ext fun _ => rfl
  right_inv _ := RootedHom.ext fun _ => Subtype.ext rfl

private theorem rootedHomCount_componentSubgraph {V W : Type*}
    {G : LoopedGraph V} (hG : G.eraseLoops.Preconnected) (r : V)
    (H : LoopedGraph W) (c : H.eraseLoops.ConnectedComponent)
    (h : {w : W // H.eraseLoops.connectedComponentMk w = c}) :
    rootedHomCount ⟨G, r⟩ ⟨componentSubgraph H c, h⟩ = rootedHomCount ⟨G, r⟩ ⟨H, h.1⟩ := by
  rw [rootedHomCount_eq_card, rootedHomCount_eq_card]
  exact (Nat.card_congr (rootedHomComponentEquiv hG r H c h)).symm

/-- Subgroup of `Aut H` stabilizing a connected component `c` of `H.eraseLoops`. -/
private def componentStabilizer {W : Type*} (H : LoopedGraph W)
    (c : H.eraseLoops.ConnectedComponent) : Subgroup (Aut H) where
  carrier := {σ : Aut H | ∀ w : W, H.eraseLoops.connectedComponentMk w = c →
    H.eraseLoops.connectedComponentMk (σ w) = c}
  mul_mem' {σ τ} hσ hτ w hw := hσ (τ w) (hτ w hw)
  one_mem' _ hw := hw
  inv_mem' {σ} hσ w hw := by
    obtain ⟨w₀, hw₀⟩ := Quot.exists_rep c
    have hσw₀ : H.eraseLoops.connectedComponentMk (σ w₀) = c := hσ w₀ hw₀
    have hreach : H.eraseLoops.Reachable (σ w₀) w :=
      SimpleGraph.ConnectedComponent.exact (hσw₀.trans hw.symm)
    have hreach' : H.eraseLoops.Reachable ((autEraseLoops σ).symm (σ w₀))
        ((autEraseLoops σ).symm w) :=
      hreach.map (autEraseLoops σ).symm.toHom
    have hsimp : (autEraseLoops σ).symm (σ w₀) = w₀ := σ.symm_apply_apply w₀
    rw [hsimp] at hreach'
    exact (SimpleGraph.ConnectedComponent.sound hreach').symm.trans hw₀

/-- If `H` is finite and involution-free, then for every vertex `h₀` in component `c`, both the
full `Aut(H)`-orbit `O` of `h₀` and its intersection `O ∩ c` have odd cardinality. -/
private theorem odd_card_orbit_and_inter_component {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H)
    (c : H.eraseLoops.ConnectedComponent) {h₀ : W}
    (hh₀ : H.eraseLoops.connectedComponentMk h₀ = c) :
    Odd (Nat.card (MulAction.orbit (Aut H) h₀)) ∧
    Odd (Nat.card {w : W // w ∈ MulAction.orbit (Aut H) h₀ ∧
      H.eraseLoops.connectedComponentMk w = c}) := by
  classical
  have hndvd : ¬ (2 ∣ Nat.card (Aut H)) :=
    not_dvd_card_aut_of_isReducedForm H Nat.prime_two
      ((isInvolutionFree_iff_isReducedForm_two H).mp hH)
  have hodd_of_dvd : ∀ m : ℕ, m ∣ Nat.card (Aut H) → Odd m := fun m hd => by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h2 => hndvd (h2.trans hd)
  have hdvd_orb : Nat.card (MulAction.orbit (Aut H) h₀) ∣ Nat.card (Aut H) := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Aut H) h₀)]
    exact ⟨Nat.card (MulAction.stabilizer (Aut H) h₀), by
      rw [← Subgroup.card_mul_index (MulAction.stabilizer (Aut H) h₀)]
      exact mul_comm _ _⟩
  let S := componentStabilizer H c
  have hS_dvd : Nat.card S ∣ Nat.card (Aut H) := Subgroup.card_subgroup_dvd_card S
  have heqv : {w : W // w ∈ MulAction.orbit (Aut H) h₀ ∧
      H.eraseLoops.connectedComponentMk w = c} ≃ MulAction.orbit S h₀ :=
    { toFun := fun ⟨w, hw, hwc⟩ =>
        ⟨w, by
          rcases hw with ⟨σ, hσ⟩
          refine ⟨⟨σ, fun u hu => ?_⟩, hσ⟩
          have hreach : H.eraseLoops.Reachable h₀ u :=
            SimpleGraph.ConnectedComponent.exact (hh₀.trans hu.symm)
          have hreach' : H.eraseLoops.Reachable (σ h₀) (σ u) :=
            hreach.map (autEraseLoops σ).toHom
          have hσh0 : σ h₀ = w := hσ
          rw [hσh0] at hreach'
          exact (SimpleGraph.ConnectedComponent.sound hreach').symm.trans hwc⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨w,
          by rcases hw with ⟨⟨σ, _⟩, hσ⟩; exact ⟨σ, hσ⟩,
          by
            rcases hw with ⟨⟨σ, hσS⟩, hσw⟩
            have hσh0 : σ h₀ = w := hσw
            rw [← hσh0]
            exact hσS h₀ hh₀⟩
      left_inv := fun ⟨_, _, _⟩ => Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ => Subtype.ext rfl }
  have hdvd_inter : Nat.card {w : W // w ∈ MulAction.orbit (Aut H) h₀ ∧
      H.eraseLoops.connectedComponentMk w = c} ∣ Nat.card (Aut H) := by
    rw [Nat.card_congr heqv, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer S h₀)]
    have h1 : Nat.card (S ⧸ MulAction.stabilizer S h₀) ∣ Nat.card S :=
      ⟨Nat.card (MulAction.stabilizer S h₀), by
        rw [← Subgroup.card_mul_index (MulAction.stabilizer S h₀)]
        exact mul_comm _ _⟩
    exact h1.trans hS_dvd
  exact ⟨hodd_of_dvd _ hdvd_orb, hodd_of_dvd _ hdvd_inter⟩

/-- For a finite involution-free graph `H` and connected component `c`, the indicator vector of the
union of all `Aut(H)`-orbits meeting `c` is implementable by a fixed finite gadget list `Λs`, and
for every preconnected graph `C` with a root `r`, `hom(C, H_c) ≡ ∑_{Λ ∈ Λs} hom(C_r ⊕ Λ, H)
(mod 2)`. -/
private theorem exists_component_gadgetList {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (c : H.eraseLoops.ConnectedComponent) :
    ∃ Λs : List FinGadget, 0 < Λs.length ∧
      ∀ (C : Cslib.Complexity.Graph) (r : ℕ), r ∈ C.vertices →
        (toLoopedGraph C).eraseLoops.Preconnected →
        (SharpHColoring (componentSubgraph H c) C : ZMod 2) =
          (Λs.map fun Λ =>
            (SharpHColoring H (attachGadgetGraph Λ.size (finGadgetEdges Λ) C r) : ZMod 2)).sum := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let Q := MulAction.orbitRel.Quotient (Aut H) W
  have : Finite Q := Finite.of_surjective _ Quotient.mk_surjective
  have : Fintype Q := Fintype.ofFinite Q
  let CSet : Set W := {w : W | H.eraseLoops.connectedComponentMk w = c}
  let inOrbUnion (w : W) : Prop := ∃ h₀ ∈ CSet, w ∈ MulAction.orbit (Aut H) h₀
  let vC : W → ZMod 2 := fun w => if inOrbUnion w then 1 else 0
  have hOrb_eq (q : Q) : ∃ w₀ : W, ∀ w : W, Quotient.mk (MulAction.orbitRel (Aut H) W) w = q ↔
      w ∈ MulAction.orbit (Aut H) w₀ := by
    obtain ⟨w₀, rfl⟩ := Quotient.exists_rep q
    refine ⟨w₀, fun w => ?_⟩
    rw [Quotient.eq]
    exact MulAction.orbitRel_apply
  let orbSet : Finset Q := Finset.univ.filter fun q =>
    ∃ w₀ ∈ CSet, Quotient.mk (MulAction.orbitRel (Aut H) W) w₀ = q
  have hImpl_sum : ∀ s : Finset Q,
      Implementable H (fun w => ∑ q ∈ s,
        if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q then (1 : ZMod 2) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine (implementable_iff H _).mpr ⟨[], ?_⟩
      funext w; simp
    | insert q s hqs ih =>
      obtain ⟨w₀, hw₀⟩ := hOrb_eq q
      have hsingle : Implementable H (fun w =>
          if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q then (1 : ZMod 2) else 0) := by
        have hfun : (fun w =>
            if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q then (1 : ZMod 2) else 0) =
            (fun w => if w ∈ MulAction.orbit (Aut H) w₀ then (1 : ZMod 2) else 0) := by
          funext w; simp [hw₀ w]
        rw [hfun]
        exact implementable_orbitIndicator H hH w₀
      have hfun_add :
          (fun w => ∑ q' ∈ insert q s,
            if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q' then (1 : ZMod 2) else 0) =
          (fun w => if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q then (1 : ZMod 2) else 0) +
          (fun w => ∑ q' ∈ s,
            if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q' then (1 : ZMod 2) else 0) := by
        funext w
        simp [Finset.sum_insert hqs]
      rw [hfun_add]
      exact hsingle.add ih
  have hvC_eq : vC = fun w => ∑ q ∈ orbSet,
      if Quotient.mk (MulAction.orbitRel (Aut H) W) w = q then (1 : ZMod 2) else 0 := by
    funext w
    dsimp only [vC]
    have hiff : inOrbUnion w ↔ Quotient.mk (MulAction.orbitRel (Aut H) W) w ∈ orbSet := by
      simp only [inOrbUnion, orbSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h₀, hh₀, hw⟩
        refine ⟨h₀, hh₀, ?_⟩
        exact (Quotient.sound ((MulAction.orbitRel_apply).mpr hw)).symm
      · rintro ⟨h₀, hh₀, hq⟩
        exact ⟨h₀, hh₀, (MulAction.orbitRel_apply).mp (Quotient.exact hq.symm)⟩
    by_cases hmem : inOrbUnion w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
      have hqmem : Quotient.mk (MulAction.orbitRel (Aut H) W) w ∈ orbSet := hiff.mp hmem
      rw [Finset.sum_eq_single (Quotient.mk (MulAction.orbitRel (Aut H) W) w)
        (fun q _ hne => by simp [Ne.symm hne]) (fun h => absurd hqmem h)]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
      have hqnot : Quotient.mk (MulAction.orbitRel (Aut H) W) w ∉ orbSet := mt hiff.mpr hmem
      symm
      exact Finset.sum_eq_zero fun q hq => by
        have hne : Quotient.mk (MulAction.orbitRel (Aut H) W) w ≠ q := fun h => hqnot (h ▸ hq)
        simp [hne]
  have hImpl_vC : Implementable H vC := hvC_eq ▸ hImpl_sum orbSet
  obtain ⟨Λs, hΛs⟩ := (implementable_iff H vC).mp hImpl_vC
  have hΛs_pos : 0 < Λs.length := by
    obtain ⟨w₀, hw₀⟩ := Quot.exists_rep c
    by_contra h0
    have hnil : Λs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hv := congrFun hΛs w₀
    simp only [gadgetSumVec_nil, Pi.zero_apply, vC] at hv
    have hin : inOrbUnion w₀ := ⟨w₀, hw₀, MulAction.mem_orbit_self w₀⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hin)] at hv
    exact zero_ne_one hv
  refine ⟨Λs, hΛs_pos, fun C r hr hCconn => ?_⟩
  have hsum_gad :
      (Λs.map fun Λ =>
        (SharpHColoring H (attachGadgetGraph Λ.size (finGadgetEdges Λ) C r) : ZMod 2)).sum =
      ∑ w : W, (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) * vC w := by
    rw [← hΛs]
    have hinner (Λ : FinGadget) :
        (SharpHColoring H (attachGadgetGraph Λ.size (finGadgetEdges Λ) C r) : ZMod 2) =
        ∑ w : W, (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) *
          gadgetVec H Λ.toRooted w := by
      rw [homCount_attachGadgetGraph H Λ C hr]
      push_cast
      exact Finset.sum_congr rfl fun w _ => by rw [gadgetVec_apply]
    suffices h : ∀ L : List FinGadget,
        (L.map fun Λ =>
          (SharpHColoring H (attachGadgetGraph Λ.size (finGadgetEdges Λ) C r) : ZMod 2)).sum =
        ∑ w : W, (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) *
          gadgetSumVec H L w from h Λs
    intro L
    simp only [hinner]
    induction L with
    | nil => simp
    | cons Λ rest ih =>
      simp only [List.map_cons, List.sum_cons, gadgetSumVec_cons, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      rw [ih]
  rw [hsum_gad]
  have hlhs :
      (SharpHColoring (componentSubgraph H c) C : ZMod 2) =
      ∑ w ∈ Finset.univ.filter (fun w : W => w ∈ CSet),
        (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) := by
    let H₁ := componentSubgraph H c
    let e : Hom (toLoopedGraph C) H₁ ≃
        Σ h : {w : W // H.eraseLoops.connectedComponentMk w = c},
          RootedHom ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H₁, h⟩ :=
      { toFun := fun φ => ⟨φ ⟨r, hr⟩, ⟨φ, rfl⟩⟩
        invFun := fun p => p.2.toHom
        left_inv := fun _ => rfl
        right_inv := fun ⟨h, φ⟩ => by
          have h1 : φ.toHom ⟨r, hr⟩ = h := φ.map_root
          have hheq : ∀ {a b : {w : W // H.eraseLoops.connectedComponentMk w = c}} (hab : a = b)
              (f₁ : RootedHom ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H₁, a⟩)
              (f₂ : RootedHom ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H₁, b⟩),
              f₁.toHom = f₂.toHom → HEq f₁ f₂ := by
            rintro a _ rfl f₁ f₂ h; exact heq_of_eq (RootedHom.ext fun v => DFunLike.congr_fun h v)
          exact Sigma.ext h1 (hheq h1 _ _ rfl) }
    have : Fintype (Hom (toLoopedGraph C) H₁) := Fintype.ofFinite _
    have (h : {w : W // H.eraseLoops.connectedComponentMk w = c}) :
        Finite (RootedHom ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H₁, h⟩) :=
      Finite.of_injective (fun f : RootedHom _ _ => (f : _ → _)) DFunLike.coe_injective
    have (h : {w : W // H.eraseLoops.connectedComponentMk w = c}) :
        Fintype (RootedHom ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H₁, h⟩) := Fintype.ofFinite _
    rw [sharpHColoring_eq, homCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr e,
      Fintype.card_sigma, Nat.cast_sum]
    let eC : {w : W // H.eraseLoops.connectedComponentMk w = c} ≃
        {w : W // w ∈ Finset.univ.filter (fun w : W => w ∈ CSet)} :=
      { toFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, (Finset.mem_filter.mp hw).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub :
        (∑ h : {w : W // H.eraseLoops.connectedComponentMk w = c},
          (Fintype.card (RootedHom ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H₁, h⟩) : ZMod 2)) =
        ∑ h : {w : W // w ∈ Finset.univ.filter (fun w : W => w ∈ CSet)},
          (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, h.1⟩ : ZMod 2) := by
      refine Fintype.sum_equiv eC _ _ fun h => ?_
      rw [← Nat.card_eq_fintype_card, ← rootedHomCount_eq_card,
        rootedHomCount_componentSubgraph hCconn ⟨r, hr⟩ H c h]
      rfl
    rw [hsub]
    exact Finset.sum_coe_sort (Finset.univ.filter (fun w : W => w ∈ CSet))
      (fun w => (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2))
  rw [hlhs]
  have hodd_cast (m : ℕ) (hm : Odd m) : (m : ZMod 2) = 1 := by
    have h1 := Nat.odd_iff.mp hm
    have h2z : (2 : ZMod 2) = 0 := rfl
    rw [← Nat.mod_add_div m 2, h1]
    push_cast; rw [h2z, zero_mul, add_zero]
  have hgroup_lhs :
      (∑ w ∈ Finset.univ.filter (fun w : W => w ∈ CSet),
        (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2)) =
      ∑ q ∈ orbSet,
        ∑ w ∈ Finset.univ.filter (fun w : W =>
            w ∈ CSet ∧ Quotient.mk (MulAction.orbitRel (Aut H) W) w = q),
          (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel (Aut H) W))
      (t := orbSet) (fun w hw => by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, (Finset.mem_filter.mp hw).2, rfl⟩)]
    refine Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr (by ext w; simp [and_comm]) fun _ _ => rfl
  have hgroup_rhs :
      (∑ w : W, (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) * vC w) =
      ∑ q ∈ orbSet,
        ∑ w ∈ Finset.univ.filter (fun w : W =>
            Quotient.mk (MulAction.orbitRel (Aut H) W) w = q),
          (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) := by
    have hrw :
        (∑ w : W, (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) * vC w) =
        ∑ w ∈ Finset.univ.filter (fun w : W => inOrbUnion w),
          (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [vC]
      by_cases hw : inOrbUnion w <;> simp [hw]
    rw [hrw]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (MulAction.orbitRel (Aut H) W))
      (t := orbSet) (fun w hw => by
        obtain ⟨h₀, hh₀, horb⟩ := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, hh₀, ?_⟩
        exact (Quotient.sound ((MulAction.orbitRel_apply).mpr horb)).symm)]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hwq
    obtain ⟨h₀, hh₀, hq0⟩ := (Finset.mem_filter.mp hq).2
    exact ⟨h₀, hh₀, (MulAction.orbitRel_apply).mp (Quotient.exact (hwq.trans hq0.symm))⟩
  rw [hgroup_lhs, hgroup_rhs]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨h₀, hh₀, hq0⟩ := (Finset.mem_filter.mp hq).2
  have hq_iff (w : W) :
      Quotient.mk (MulAction.orbitRel (Aut H) W) w = q ↔ w ∈ MulAction.orbit (Aut H) h₀ := by
    rw [← hq0, Quotient.eq]
    exact MulAction.orbitRel_apply
  have hconst : ∀ w : W, w ∈ MulAction.orbit (Aut H) h₀ →
      rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ =
        rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, h₀⟩ := by
    rintro w ⟨σ, rfl⟩
    exact (rootedHomCount_congr (RootedIso.refl _) ⟨σ, rfl⟩).symm
  have hsum_l :
      (∑ w ∈ Finset.univ.filter (fun w : W =>
          w ∈ CSet ∧ Quotient.mk (MulAction.orbitRel (Aut H) W) w = q),
        (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2)) =
      ((Finset.univ.filter (fun w : W =>
          w ∈ CSet ∧ Quotient.mk (MulAction.orbitRel (Aut H) W) w = q)).card : ZMod 2) *
        (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, h₀⟩ : ZMod 2) := by
    rw [Finset.sum_congr rfl fun w hw => by
        rw [hconst w ((hq_iff w).mp (Finset.mem_filter.mp hw).2.2)],
      Finset.sum_const, nsmul_eq_mul]
  have hsum_r :
      (∑ w ∈ Finset.univ.filter (fun w : W =>
          Quotient.mk (MulAction.orbitRel (Aut H) W) w = q),
        (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, w⟩ : ZMod 2)) =
      ((Finset.univ.filter (fun w : W =>
          Quotient.mk (MulAction.orbitRel (Aut H) W) w = q)).card : ZMod 2) *
        (rootedHomCount ⟨toLoopedGraph C, ⟨r, hr⟩⟩ ⟨H, h₀⟩ : ZMod 2) := by
    rw [Finset.sum_congr rfl fun w hw => by
        rw [hconst w ((hq_iff w).mp (Finset.mem_filter.mp hw).2)],
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_l, hsum_r]
  obtain ⟨hodd_orb, hodd_inter⟩ := odd_card_orbit_and_inter_component H hH c hh₀
  have hcard_l :
      (Finset.univ.filter (fun w : W =>
          w ∈ CSet ∧ Quotient.mk (MulAction.orbitRel (Aut H) W) w = q)).card =
      Nat.card {w : W // w ∈ MulAction.orbit (Aut H) h₀ ∧
        H.eraseLoops.connectedComponentMk w = c} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ => ⟨w, (hq_iff w).mp (Finset.mem_filter.mp hw).2.2,
          (Finset.mem_filter.mp hw).2.1⟩
        invFun := fun ⟨w, hw1, hw2⟩ =>
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, (hq_iff w).mpr hw1⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard_r :
      (Finset.univ.filter (fun w : W =>
          Quotient.mk (MulAction.orbitRel (Aut H) W) w = q)).card =
      Nat.card (MulAction.orbit (Aut H) h₀) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ => ⟨w, (hq_iff w).mp (Finset.mem_filter.mp hw).2⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq_iff w).mpr hw⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_l, hcard_r, hodd_cast _ hodd_inter, hodd_cast _ hodd_orb]

/-! ### Polynomial-time connected-component decomposition of input graphs -/

/-- One BFS expansion step on a bitmask of vertex indices of `G.distinctVertices`. -/
def reachStep (G : Cslib.Complexity.Graph) (S : List Bool) : List Bool :=
  (List.range G.distinctVertices.length).map fun j =>
    S.getD j false ||
      (List.range G.distinctVertices.length).any fun i =>
        S.getD i false && loopedAdjIndex G i j

/-- Initial reachability bitmask marking index `s`. -/
def reachInit (G : Cslib.Complexity.Graph) (s : ℕ) : List Bool :=
  (List.range G.distinctVertices.length).map fun i => i == s

/-- Reachability bitmask from index `s` in `G` after `|V(G)|` BFS steps. -/
def reachMask (G : Cslib.Complexity.Graph) (s : ℕ) : List Bool :=
  (reachStep G)^[G.distinctVertices.length] (reachInit G s)

/-- Canonical connected-component representative indices of `G`: indices `i < n` that cannot reach
any strictly smaller index `j < i`. -/
def compReps (G : Cslib.Complexity.Graph) : List ℕ :=
  (List.range G.distinctVertices.length).filter fun i =>
    !((List.range i).any fun j => (reachMask G i).getD j false)

/-- Induced connected-component encoded graph containing vertex index `i` of `G`. -/
def compGraph (G : Cslib.Complexity.Graph) (i : ℕ) : Cslib.Complexity.Graph :=
  let mask := reachMask G i
  let verts := ((List.range G.distinctVertices.length).filter fun j => mask.getD j false).map
    fun j => G.distinctVertices.getD j 0
  let edges := G.edges.filter fun e =>
    verts.any (fun v => decide (v = e.1)) && verts.any (fun v => decide (v = e.2))
  ⟨verts, edges⟩

private theorem length_reachStep (G : Cslib.Complexity.Graph) (S : List Bool) :
    (reachStep G S).length = G.distinctVertices.length := by
  simp [reachStep]

private theorem length_reachInit (G : Cslib.Complexity.Graph) (s : ℕ) :
    (reachInit G s).length = G.distinctVertices.length := by
  simp [reachInit]

private theorem length_reachStep_iterate (G : Cslib.Complexity.Graph) (s k : ℕ) :
    ((reachStep G)^[k] (reachInit G s)).length = G.distinctVertices.length := by
  induction k with
  | zero => exact length_reachInit G s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact length_reachStep G _

/-- Polynomial-time certificate for `reachMask`. -/
@[fun_prop]
theorem computableInPolyTime_reachMask :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => reachMask p.1 p.2)
      (encPair encGraph encUnary) encBits := by
  have hpar : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      (encPair encGraph encUnary) encGraph := .fst encGraph encUnary
  have hcount : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hpar)
  have hinit : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => reachInit p.1 p.2)
      (encPair encGraph encUnary) encBits := by
    unfold reachInit
    refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hcount) ?_
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd encGraph encUnary).comp (ComputableInPolyTime.fst _ _))
  have hstep : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool => reachStep p.1 p.2)
      (encPair encGraph encBits) encBits := by
    unfold reachStep
    have hlen : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × List Bool => p.1.distinctVertices.length)
        (encPair encGraph encBits) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
          (ComputableInPolyTime.fst encGraph encBits))
    refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hlen) ?_
    have hb1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List Bool) × ℕ => q.1.2.getD q.2 false)
        (encPair (encPair encGraph encBits) encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.snd encGraph encBits).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) false
    have hb2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List Bool) × ℕ =>
          (List.range q.1.1.distinctVertices.length).any fun i =>
            q.1.2.getD i false && loopedAdjIndex q.1.1 i q.2)
        (encPair (encPair encGraph encBits) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary)
        ((ComputableInPolyTime.range.comp hlen).comp (ComputableInPolyTime.fst _ _)) ?_
      have hget : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => r.1.1.2.getD r.2 false)
          (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encBool :=
        ComputableInPolyTime.bitsGetDWithInput
          (((ComputableInPolyTime.snd encGraph encBits).comp
            (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) false
      have hadj : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ =>
            loopedAdjIndex r.1.1.1 r.2 r.1.2)
          (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encBool :=
        computableInPolyTime_loopedAdjIndex
          (((ComputableInPolyTime.fst encGraph encBits).comp
            (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd (encPair encGraph encBits) encUnary).comp
            (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.bool_and.comp (hget.prod hadj)
    exact ComputableInPolyTime.bool_or.comp (hb1.prod hb2)
  exact ComputableInPolyTime.iterateWith hpar hcount hinit hstep hcount.polyBounded fun p i _ => by
    change ((reachStep p.1)^[i] (reachInit p.1 p.2)).length ≤ p.1.distinctVertices.length
    rw [length_reachStep_iterate]

/-- Polynomial-time certificate for `compReps`. -/
@[fun_prop]
theorem computableInPolyTime_compReps :
    ComputableInPolyTime compReps encGraph (encList encUnary) := by
  unfold compReps
  have hlen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  refine ComputableInPolyTime.filterWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hlen) ?_
  refine ComputableInPolyTime.bool_not.comp ?_
  refine ComputableInPolyTime.anyWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encGraph encUnary)) ?_
  exact ComputableInPolyTime.bitsGetDWithInput
    (computableInPolyTime_reachMask.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) false

/-- Polynomial-time certificate for `compGraph`. -/
@[fun_prop]
theorem computableInPolyTime_compGraph :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => compGraph p.1 p.2)
      (encPair encGraph encUnary) encGraph := by
  have hdv : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encUnary) (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.fst encGraph encUnary)
  have hverts : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (compGraph p.1 p.2).vertices)
      (encPair encGraph encUnary) (encList encNat) := by
    have hlen : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
        (encPair encGraph encUnary) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hdv
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (List.range p.1.distinctVertices.length).filter fun j =>
            (reachMask p.1 p.2).getD j false)
        (encPair encGraph encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hlen) ?_
      exact ComputableInPolyTime.bitsGetDWithInput
        (computableInPolyTime_reachMask.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) false
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat) hfilt ?_
    exact ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (hdv.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) 0
  have hedges : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (compGraph p.1 p.2).edges)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
    have hedg : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => p.1.edges)
        (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by fun_prop
    refine ComputableInPolyTime.filterWithInput (encA := encPair encNat encNat) hedg ?_
    have h1 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) =>
          (compGraph q.1.1 q.1.2).vertices.any fun v => decide (v = q.2.1))
        (encPair (encPair encGraph encUnary) (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encNat)
        (hverts.comp (ComputableInPolyTime.fst _ _)) ?_
      exact (ComputableInPolyTime.snd _ _).decide_eq'
        (((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd _ _)).comp (ComputableInPolyTime.fst _ _))
    have h2 : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) =>
          (compGraph q.1.1 q.1.2).vertices.any fun v => decide (v = q.2.2))
        (encPair (encPair encGraph encUnary) (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encNat)
        (hverts.comp (ComputableInPolyTime.fst _ _)) ?_
      exact (ComputableInPolyTime.snd _ _).decide_eq'
        (((ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd _ _)).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.bool_and.comp (h1.prod h2)
  exact encGraph_mk_polyTime hverts hedges

/-! ### Correctness of `reachMask`, `compReps`, and `compGraph` -/

private theorem reachMask_getD_iff (G : Cslib.Complexity.Graph)
    (s j : Fin G.distinctVertices.length) :
    (reachMask G s.1).getD j.1 false = true ↔
      (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv s) (G.vertexEquiv j) := by
  let n := G.distinctVertices.length
  have hstep_get (S : List Bool) (k : Fin n) :
      (reachStep G S).getD k.1 false = true ↔
      S.getD k.1 false = true ∨
        ∃ i : Fin n, S.getD i.1 false = true ∧ loopedAdjIndex G i.1 k.1 = true := by
    rw [List.getD_eq_getElem _ _ (by rw [length_reachStep]; exact k.2)]
    simp only [reachStep, List.getElem_map, List.getElem_range, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, Bool.and_eq_true]
    exact ⟨fun h => h.elim Or.inl fun ⟨i, hi, h1, h2⟩ => Or.inr ⟨⟨i, hi⟩, h1, h2⟩,
      fun h => h.elim Or.inl fun ⟨i, h1, h2⟩ => Or.inr ⟨i.1, i.2, h1, h2⟩⟩
  have hmono : ∀ (a b : ℕ), a ≤ b → ∀ k : Fin n,
      ((reachStep G)^[a] (reachInit G s.1)).getD k.1 false = true →
      ((reachStep G)^[b] (reachInit G s.1)).getD k.1 false = true := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact fun _ h => h
    | succ b ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hk
      · rw [Function.iterate_succ_apply']
        exact (hstep_get _ k).mpr (Or.inl (ih (Nat.lt_succ_iff.mp hlt) k hk))
  have hfwd : ∀ (m : ℕ) (k : Fin n),
      ((reachStep G)^[m] (reachInit G s.1)).getD k.1 false = true →
      (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv s) (G.vertexEquiv k) := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [Function.iterate_zero_apply,
        List.getD_eq_getElem _ _ (by rw [length_reachInit]; exact k.2)] at hk
      simp only [reachInit, List.getElem_map, List.getElem_range, beq_iff_eq] at hk
      have : k = s := Fin.ext hk
      subst this
      exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro k hk
      rw [Function.iterate_succ_apply'] at hk
      rcases (hstep_get _ k).mp hk with hstay | ⟨i, hi, hadj⟩
      · exact ih k hstay
      · have hreach_i := ih i hi
        have hloop := (toLoopedGraph_adj_vertexEquiv G i k).mpr hadj
        by_cases heq : G.vertexEquiv i = G.vertexEquiv k
        · rwa [heq] at hreach_i
        · exact hreach_i.trans
            (SimpleGraph.Adj.reachable (G := (toLoopedGraph G).eraseLoops) ⟨heq, hloop⟩)
  have hbwd_walk : ∀ {a b : {v // v ∈ G.vertices}} (w : (toLoopedGraph G).eraseLoops.Walk a b),
      ∀ m : ℕ, ((reachStep G)^[m] (reachInit G s.1)).getD (G.vertexEquiv.symm a).1 false = true →
      ((reachStep G)^[m + w.length] (reachInit G s.1)).getD
        (G.vertexEquiv.symm b).1 false = true := by
    intro a b w
    induction w with
    | nil => intro m hm; simpa using hm
    | @cons u v z huv q ih =>
      intro m hm
      have hadj : loopedAdjIndex G (G.vertexEquiv.symm u).1 (G.vertexEquiv.symm v).1 = true := by
        rw [← toLoopedGraph_adj_vertexEquiv]
        simpa only [Equiv.apply_symm_apply] using huv.2
      have hv : ((reachStep G)^[m + 1] (reachInit G s.1)).getD (G.vertexEquiv.symm v).1 false =
          true := by
        rw [Function.iterate_succ_apply']
        exact (hstep_get _ (G.vertexEquiv.symm v)).mpr
          (Or.inr ⟨G.vertexEquiv.symm u, hm, hadj⟩)
      have hres := ih (m + 1) hv
      simpa only [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using hres
  constructor
  · exact hfwd n j
  · intro hreach
    obtain ⟨w⟩ := hreach
    let p := w.toPath
    have hplen : p.1.length ≤ n := by
      have hnd := p.2.support_nodup
      have hle : p.1.support.length ≤ Fintype.card {v // v ∈ G.vertices} := hnd.length_le_card
      have hcard : Fintype.card {v // v ∈ G.vertices} = n := by
        simpa only [Fintype.card_fin] using (Fintype.card_congr G.vertexEquiv).symm
      have hls := p.1.length_support
      omega
    have hinit_s : ((reachStep G)^[0] (reachInit G s.1)).getD
        (G.vertexEquiv.symm (G.vertexEquiv s)).1 false = true := by
      rw [Equiv.symm_apply_apply, Function.iterate_zero_apply,
        List.getD_eq_getElem _ _ (by rw [length_reachInit]; exact s.2)]
      simp [reachInit]
    have hres := hbwd_walk p.1 0 hinit_s
    rw [Nat.zero_add, Equiv.symm_apply_apply] at hres
    exact hmono p.1.length n hplen j hres

private theorem compGraph_vertices_mem_iff (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) (v : ℕ) :
    v ∈ (compGraph G i.1).vertices ↔
      ∃ hv : v ∈ G.vertices,
        (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv i) ⟨v, hv⟩ := by
  simp only [compGraph, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hmask⟩, rfl⟩
    have hv : G.distinctVertices.getD j 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem _ _ hj]
      exact G.mem_distinctVertices.mp (List.getElem_mem hj)
    refine ⟨hv, ?_⟩
    have hreach := (reachMask_getD_iff G i ⟨j, hj⟩).mp hmask
    have heqv : G.vertexEquiv ⟨j, hj⟩ = ⟨G.distinctVertices.getD j 0, hv⟩ :=
      Subtype.ext (G.vertexEquiv_apply ⟨j, hj⟩)
    rwa [heqv] at hreach
  · rintro ⟨hv, hreach⟩
    let j := G.vertexEquiv.symm ⟨v, hv⟩
    refine ⟨j.1, ⟨j.2, ?_⟩, ?_⟩
    · rw [reachMask_getD_iff G i j]
      simpa only [j, Equiv.apply_symm_apply] using hreach
    · have hval := (G.vertexEquiv_apply j).symm
      simpa only [j, Equiv.apply_symm_apply] using hval

private theorem compGraph_root_mem (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    G.distinctVertices.getD i.1 0 ∈ (compGraph G i.1).vertices := by
  rw [compGraph_vertices_mem_iff G i]
  have hv : G.distinctVertices.getD i.1 0 ∈ G.vertices := by
    rw [List.getD_eq_getElem _ _ i.2]
    exact G.mem_distinctVertices.mp (List.getElem_mem i.2)
  refine ⟨hv, ?_⟩
  have heq : (⟨G.distinctVertices.getD i.1 0, hv⟩ : {v // v ∈ G.vertices}) = G.vertexEquiv i :=
    Subtype.ext (G.vertexEquiv_apply i).symm
  rw [heq]

private theorem compGraph_adj_iff (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length)
    (u v : {x // x ∈ (compGraph G i.1).vertices}) :
    (toLoopedGraph (compGraph G i.1)).Adj u v ↔
      (toLoopedGraph G).Adj
        ⟨u.1, ((compGraph_vertices_mem_iff G i u.1).mp u.2).1⟩
        ⟨v.1, ((compGraph_vertices_mem_iff G i v.1).mp v.2).1⟩ := by
  rw [toLoopedGraph_adj_iff, toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff,
    loopedAdjBool_eq_true_iff]
  have hedge_mem (a b : ℕ) :
      (a, b) ∈ (compGraph G i.1).edges ↔
        (a, b) ∈ G.edges ∧ a ∈ (compGraph G i.1).vertices ∧ b ∈ (compGraph G i.1).vertices := by
    change (a, b) ∈ G.edges.filter (fun e =>
      (compGraph G i.1).vertices.any (fun x => decide (x = e.1)) &&
      (compGraph G i.1).vertices.any (fun x => decide (x = e.2))) ↔ _
    simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, ⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩ => ⟨h1, hxa ▸ hx, hyb ▸ hy⟩,
      fun ⟨h1, ha, hb⟩ => ⟨h1, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩⟩
  rw [hedge_mem u.1 v.1, hedge_mem v.1 u.1]
  exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1),
    fun h => h.elim (fun h1 => Or.inl ⟨h1, u.2, v.2⟩) (fun h2 => Or.inr ⟨h2, v.2, u.2⟩)⟩

private theorem compGraph_preconnected (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    (toLoopedGraph (compGraph G i.1)).eraseLoops.Preconnected := by
  intro u v
  obtain ⟨hu, hru⟩ := (compGraph_vertices_mem_iff G i u.1).mp u.2
  obtain ⟨hv, hrv⟩ := (compGraph_vertices_mem_iff G i v.1).mp v.2
  have hreach : (toLoopedGraph G).eraseLoops.Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := hru.symm.trans hrv
  obtain ⟨w⟩ := hreach
  have hlift : ∀ {a b : {x // x ∈ G.vertices}} (w : (toLoopedGraph G).eraseLoops.Walk a b),
      (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv i) a →
      ∀ (ha : a.1 ∈ (compGraph G i.1).vertices) (hb : b.1 ∈ (compGraph G i.1).vertices),
      (toLoopedGraph (compGraph G i.1)).eraseLoops.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b w
    induction w with
    | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q ih =>
      intro hrx hx hz
      have hry : (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv i) y :=
        hrx.trans (SimpleGraph.Adj.reachable hxy)
      have hy : y.1 ∈ (compGraph G i.1).vertices :=
        (compGraph_vertices_mem_iff G i y.1).mpr ⟨y.2, hry⟩
      have hadj : (toLoopedGraph (compGraph G i.1)).eraseLoops.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        refine ⟨fun heq => hxy.1 (Subtype.ext
          (congrArg (Subtype.val : {v // v ∈ (compGraph G i.1).vertices} → ℕ) heq)), ?_⟩
        exact (compGraph_adj_iff G i ⟨x.1, hx⟩ ⟨y.1, hy⟩).mpr hxy.2
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hry hy hz)
  exact hlift w hru u.2 v.2

private theorem compReps_nodup (G : Cslib.Complexity.Graph) : (compReps G).Nodup :=
  (List.nodup_range).filter _

private theorem mem_compReps_iff (G : Cslib.Complexity.Graph) (i : ℕ) :
    i ∈ compReps G ↔
      ∃ hi : i < G.distinctVertices.length,
        ∀ j : Fin G.distinctVertices.length, j.1 < i →
          ¬ (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv ⟨i, hi⟩) (G.vertexEquiv j) := by
  simp only [compReps, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
    Bool.not_eq_true]
  constructor
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, fun j hj hreach => ?_⟩
    have hfalse := hmin j.1 hj
    have htrue := (reachMask_getD_iff G ⟨i, hi⟩ j).mpr hreach
    exact Bool.noConfusion (hfalse.symm.trans htrue)
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, fun j hj => ?_⟩
    have hjlt : j < G.distinctVertices.length := hj.trans hi
    cases hval : (reachMask G i).getD j false with
    | false => rfl
    | true => exact absurd ((reachMask_getD_iff G ⟨i, hi⟩ ⟨j, hjlt⟩).mp hval) (hmin ⟨j, hjlt⟩ hj)

/-- Factoring `SharpHColoring H₁ G` as the product over the connected components produced by
`compReps G`. -/
private theorem sharpHColoring_eq_prod_compReps {W : Type*} [Finite W]
    (H₁ : LoopedGraph W) (G : Cslib.Complexity.Graph) :
    SharpHColoring H₁ G =
      ∏ k : Fin (compReps G).length, SharpHColoring H₁ (compGraph G (compReps G)[k.1]) := by
  classical
  have hrep_lt (k : Fin (compReps G).length) : (compReps G)[k.1] < G.distinctVertices.length :=
    ((mem_compReps_iff G _).mp (List.getElem_mem k.2)).1
  have hrep_of_vert (v : {x // x ∈ G.vertices}) :
      ∃! k : Fin (compReps G).length, v.1 ∈ (compGraph G (compReps G)[k.1]).vertices := by
    let S : Set ℕ := {j | ∃ hj : j < G.distinctVertices.length,
      (toLoopedGraph G).eraseLoops.Reachable (G.vertexEquiv ⟨j, hj⟩) v}
    have hSne : S.Nonempty := ⟨(G.vertexEquiv.symm v).1, (G.vertexEquiv.symm v).2, by
      rw [Equiv.apply_symm_apply]⟩
    let m := Nat.find hSne
    obtain ⟨hm_lt, hm_reach⟩ := Nat.find_spec hSne
    have hm_rep : m ∈ compReps G := (mem_compReps_iff G m).mpr ⟨hm_lt, fun j hjm hmj =>
      Nat.find_min hSne hjm ⟨j.2, hmj.symm.trans hm_reach⟩⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm_rep
    refine ⟨⟨idx, hidx⟩, ?_, fun k hk => ?_⟩
    · have hmem := (compGraph_vertices_mem_iff G ⟨m, hm_lt⟩ v.1).mpr ⟨v.2, hm_reach⟩
      simpa only [hget] using hmem
    · have hk_lt := hrep_lt k
      obtain ⟨_, hk_reach⟩ := (compGraph_vertices_mem_iff G ⟨(compReps G)[k.1], hk_lt⟩ v.1).mp hk
      have hkm_reach : (toLoopedGraph G).eraseLoops.Reachable
          (G.vertexEquiv ⟨(compReps G)[k.1], hk_lt⟩) (G.vertexEquiv ⟨m, hm_lt⟩) :=
        hk_reach.trans hm_reach.symm
      have hm_le : m ≤ (compReps G)[k.1] := Nat.find_min' hSne ⟨hk_lt, hk_reach⟩
      have hk_le : (compReps G)[k.1] ≤ m := by
        by_contra hgt
        have hlt : m < (compReps G)[k.1] := by omega
        exact ((mem_compReps_iff G _).mp (List.getElem_mem k.2)).2 ⟨m, hm_lt⟩ hlt hkm_reach
      have hval_eq : (compReps G)[k.1] = (compReps G)[idx] := by omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff (compReps_nodup G)).mp hval_eq)
  have hsubst_psi (ψ : (k : Fin (compReps G).length) →
        Hom (toLoopedGraph (compGraph G (compReps G)[k.1])) H₁)
      (x : ℕ) {k₁ k₂ : Fin (compReps G).length} (hk : k₁ = k₂)
      (h1 : x ∈ (compGraph G (compReps G)[k₁.1]).vertices)
      (h2 : x ∈ (compGraph G (compReps G)[k₂.1]).vertices) :
      ψ k₁ ⟨x, h1⟩ = ψ k₂ ⟨x, h2⟩ := by
    cases hk; rfl
  let e : Hom (toLoopedGraph G) H₁ ≃
      ((k : Fin (compReps G).length) → Hom (toLoopedGraph (compGraph G (compReps G)[k.1])) H₁) :=
    { toFun := fun φ k =>
        { toFun := fun u => φ ⟨u.1, ((compGraph_vertices_mem_iff G ⟨_, hrep_lt k⟩ u.1).mp u.2).1⟩
          map_adj' := fun {u v} huv =>
            φ.map_adj ((compGraph_adj_iff G ⟨_, hrep_lt k⟩ u v).mp huv) }
      invFun := fun ψ =>
        { toFun := fun v =>
            let k := (hrep_of_vert v).choose
            ψ k ⟨v.1, (hrep_of_vert v).choose_spec.1⟩
          map_adj' := fun {u v} huv => by
            let ku := (hrep_of_vert u).choose
            let kv := (hrep_of_vert v).choose
            have hku_mem : u.1 ∈ (compGraph G (compReps G)[ku.1]).vertices :=
              (hrep_of_vert u).choose_spec.1
            have hkv_mem : v.1 ∈ (compGraph G (compReps G)[kv.1]).vertices :=
              (hrep_of_vert v).choose_spec.1
            have hreach_uv : (toLoopedGraph G).eraseLoops.Reachable u v := by
              by_cases heq : u = v
              · subst heq; exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable (G := (toLoopedGraph G).eraseLoops) ⟨heq, huv⟩
            have hv_in_ku : v.1 ∈ (compGraph G (compReps G)[ku.1]).vertices := by
              obtain ⟨_, hru⟩ := (compGraph_vertices_mem_iff G ⟨_, hrep_lt ku⟩ u.1).mp hku_mem
              exact (compGraph_vertices_mem_iff G ⟨_, hrep_lt ku⟩ v.1).mpr
                ⟨v.2, hru.trans hreach_uv⟩
            have hkeq : ku = kv := (hrep_of_vert v).choose_spec.2 ku hv_in_ku
            have hEq : ψ kv ⟨v.1, hkv_mem⟩ = ψ ku ⟨v.1, hv_in_ku⟩ :=
              hsubst_psi ψ v.1 hkeq.symm hkv_mem hv_in_ku
            rw [hEq]
            exact (ψ ku).map_adj
              ((compGraph_adj_iff G ⟨_, hrep_lt ku⟩ ⟨u.1, hku_mem⟩ ⟨v.1, hv_in_ku⟩).mpr huv) }
      left_inv := fun φ => Hom.ext fun v => rfl
      right_inv := fun ψ => funext fun k => Hom.ext fun u => by
        let v : {x // x ∈ G.vertices} :=
          ⟨u.1, ((compGraph_vertices_mem_iff G ⟨_, hrep_lt k⟩ u.1).mp u.2).1⟩
        have hkeq : (hrep_of_vert v).choose = k := ((hrep_of_vert v).choose_spec.2 k u.2).symm
        change ψ (hrep_of_vert v).choose ⟨u.1, (hrep_of_vert v).choose_spec.1⟩ = ψ k u
        exact hsubst_psi ψ u.1 hkeq _ u.2 }
  have : Fintype (Hom (toLoopedGraph G) H₁) := Fintype.ofFinite _
  have (k : Fin (compReps G).length) :
      Fintype (Hom (toLoopedGraph (compGraph G (compReps G)[k.1])) H₁) := Fintype.ofFinite _
  rw [sharpHColoring_eq, homCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [sharpHColoring_eq, homCount_eq_card, Nat.card_eq_fintype_card]

/-! ### Theorem 6.1: Connected component reduction for involution-free targets -/

/-- **Theorem 6.1 (truth-table form)**: for any finite involution-free looped graph `H` and any
connected component `c` of `H.eraseLoops`, `⊕(componentSubgraph H c)-Colouring` is polynomial-time
truth-table reducible to `⊕H-Colouring`. -/
theorem connectedComponent_polyTimeTruthTableReducible {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (c : H.eraseLoops.ConnectedComponent) :
    PolyTimeTruthTableReducible encGraph encGraph
      (ParityHColoring (componentSubgraph H c)) (ParityHColoring H) := by
  classical
  obtain ⟨Λs, hΛs_pos, hΛs_spec⟩ := exists_component_gadgetList H hH c
  let M := Λs.length
  let r (G : Cslib.Complexity.Graph) : ℕ := (compReps G).length * M
  let q (p : Cslib.Complexity.Graph × ℕ) : Cslib.Complexity.Graph :=
    let cIdx := p.2 / M
    let gIdx := p.2 % M
    let rep := (compReps p.1).getD cIdx 0
    ((Λs.map fun Λ => fun cr : Cslib.Complexity.Graph × ℕ =>
      attachGadgetGraph Λ.size (finGadgetEdges Λ) cr.1 cr.2).getD gIdx Prod.fst)
      (compGraph p.1 rep, p.1.distinctVertices.getD rep 0)
  let d (p : Cslib.Complexity.Graph × List Bool) : Bool :=
    (List.range (compReps p.1).length).all fun cIdx =>
      decide (((List.range M).countP fun gIdx => p.2.getD (cIdx * M + gIdx) false) % 2 = 1)
  have hr : ComputableInPolyTime r encGraph encUnary :=
    ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_compReps)
      (.const M)
  have hq : ComputableInPolyTime q (encPair encGraph encUnary) encGraph := by
    have hcIdx : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2 / M)
        (encPair encGraph encUnary) encUnary :=
      (ComputableInPolyTime.unary_div_const M).comp (ComputableInPolyTime.snd encGraph encUnary)
    have hgIdx : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2 % M)
        (encPair encGraph encUnary) encUnary :=
      ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd encGraph encUnary) (.const M)
    have hrep : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => (compReps p.1).getD (p.2 / M) 0)
        (encPair encGraph encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (encA := encUnary)
        (computableInPolyTime_compReps.comp (ComputableInPolyTime.fst encGraph encUnary)) hcIdx 0
    have hcr : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (compGraph p.1 ((compReps p.1).getD (p.2 / M) 0),
           p.1.distinctVertices.getD ((compReps p.1).getD (p.2 / M) 0) 0))
        (encPair encGraph encUnary) (encPair encGraph encNat) :=
      (computableInPolyTime_compGraph.comp
        ((ComputableInPolyTime.fst encGraph encUnary).prod hrep)).prod
        (ComputableInPolyTime.listGetDWithInput (encA := encNat)
          (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
            (ComputableInPolyTime.fst encGraph encUnary)) hrep 0)
    have hswitch : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          ((Λs.map fun Λ => fun cr : Cslib.Complexity.Graph × ℕ =>
            attachGadgetGraph Λ.size (finGadgetEdges Λ) cr.1 cr.2).getD p.2 Prod.fst) p.1)
        (encPair (encPair encGraph encNat) encUnary) encGraph := by
      refine computableInPolyTime_listSwitch _ Prod.fst ?_
        (ComputableInPolyTime.fst encGraph encNat)
      intro f hf
      obtain ⟨Λ, _, rfl⟩ := List.mem_map.mp hf
      exact computableInPolyTime_attachGadgetGraph Λ.size (finGadgetEdges Λ)
    exact hswitch.comp (hcr.prod hgIdx)
  have hd : ComputableInPolyTime d (encPair encGraph encBits) encBool := by
    have hlen : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × List Bool => (compReps p.1).length)
        (encPair encGraph encBits) encUnary :=
      (ComputableInPolyTime.length_list encUnary).comp
        (computableInPolyTime_compReps.comp (ComputableInPolyTime.fst encGraph encBits))
    refine ComputableInPolyTime.allWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hlen) ?_
    have hcnt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List Bool) × ℕ =>
          (List.range M).countP fun gIdx => q.1.2.getD (q.2 * M + gIdx) false)
        (encPair (encPair encGraph encBits) encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (encA := encUnary) (.const (List.range M)) ?_
      have hans : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => r.1.1.2)
          (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encBits :=
        ((ComputableInPolyTime.snd encGraph encBits).comp
          (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
      have hidx : ComputableInPolyTime
          (fun r : ((Cslib.Complexity.Graph × List Bool) × ℕ) × ℕ => r.1.2 * M + r.2)
          (encPair (encPair (encPair encGraph encBits) encUnary) encUnary) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul'
            ((ComputableInPolyTime.snd (encPair encGraph encBits) encUnary).comp
              (ComputableInPolyTime.fst _ _)) (.const M))
          (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.bitsGetDWithInput hans hidx false
    exact (ComputableInPolyTime.unary_mod' hcnt (.const 2)).decide_eq' (.const 1)
  refine ⟨r, q, d, ⟨hr, hq, hd⟩, fun G => ?_⟩
  have hodd_zmod (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
    rw [Nat.odd_iff]
    constructor
    · intro hm
      have h2z : (2 : ZMod 2) = 0 := rfl
      rw [← Nat.mod_add_div m 2, hm]
      push_cast; rw [h2z, zero_mul, add_zero]
    · intro hm
      have := congrArg ZMod.val hm
      simpa only [ZMod.val_natCast, ZMod.val_one] using this
  have hfactor_iff (k : Fin (compReps G).length) :
      Odd (SharpHColoring (componentSubgraph H c) (compGraph G (compReps G)[k.1])) ↔
      ((List.range M).countP fun gIdx =>
        (truthTableAnswers (q ⁻¹' ParityHColoring H) r G).getD (k.1 * M + gIdx) false) % 2 = 1 := by
    have hk_lt : (compReps G)[k.1] < G.distinctVertices.length :=
      ((mem_compReps_iff G _).mp (List.getElem_mem k.2)).1
    let rep : Fin G.distinctVertices.length := ⟨(compReps G)[k.1], hk_lt⟩
    have hcomp_mod := hΛs_spec (compGraph G rep.1) (G.distinctVertices.getD rep.1 0)
      (compGraph_root_mem G rep) (compGraph_preconnected G rep)
    have hcnt_mod :
        (((List.range M).countP fun gIdx =>
          (truthTableAnswers (q ⁻¹' ParityHColoring H) r G).getD (k.1 * M + gIdx) false) : ZMod 2) =
        (Λs.map fun Λ =>
          (SharpHColoring H (attachGadgetGraph Λ.size (finGadgetEdges Λ) (compGraph G rep.1)
            (G.distinctVertices.getD rep.1 0)) : ZMod 2)).sum := by
      have hcnt_sum (L : List ℕ) (p : ℕ → Bool) :
          (L.countP p : ZMod 2) = (L.map fun x => if p x then (1 : ZMod 2) else 0).sum := by
        induction L with
        | nil => simp
        | cons a rest ih =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
          cases p a <;> simp [add_comm]
      rw [hcnt_sum]
      congr 1
      refine List.ext_getElem (by simp [M]) fun gIdx hg1 hg2 => ?_
      have hg : gIdx < M := by simpa using hg1
      simp only [List.getElem_map, List.getElem_range]
      have hidx_lt : k.1 * M + gIdx <
          ((List.range (r G)).map fun idx =>
            decide ((G, idx) ∈ q ⁻¹' ParityHColoring H)).length := by
        rw [List.length_map, List.length_range]
        dsimp only [r]
        calc k.1 * M + gIdx < k.1 * M + M := Nat.add_lt_add_left hg _
          _ = (k.1 + 1) * M := (Nat.succ_mul k.1 M).symm
          _ ≤ (compReps G).length * M := Nat.mul_le_mul_right M k.2
      rw [truthTableAnswers_eq_map_range, List.getD_eq_getElem _ _ hidx_lt, List.getElem_map,
        List.getElem_range]
      simp only [Set.mem_preimage]
      have hdiv_eq : (k.1 * M + gIdx) / M = k.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΛs_pos, Nat.div_eq_of_lt hg, Nat.zero_add]
      have hmod_eq : (k.1 * M + gIdx) % M = gIdx := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
      have hq_eq : q (G, k.1 * M + gIdx) =
          attachGadgetGraph Λs[gIdx].size (finGadgetEdges Λs[gIdx]) (compGraph G rep.1)
            (G.distinctVertices.getD rep.1 0) := by
        dsimp only [q]
        rw [hdiv_eq, hmod_eq, List.getD_eq_getElem _ _ k.2,
          List.getD_eq_getElem _ _ (by simp [M, hg]), List.getElem_map]
      rw [hq_eq]
      simp only [decide_eq_true_eq, mem_parityHColoring_iff, Nat.odd_iff]
      let Gi := attachGadgetGraph Λs[gIdx].size (finGadgetEdges Λs[gIdx]) (compGraph G rep.1)
        (G.distinctVertices.getD rep.1 0)
      change (if SharpHColoring H Gi % 2 = 1 then (1 : ZMod 2) else 0) =
        (SharpHColoring H Gi : ZMod 2)
      have h2z : (2 : ZMod 2) = 0 := rfl
      by_cases hp : SharpHColoring H Gi % 2 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]; symm
        rw [← Nat.mod_add_div (SharpHColoring H Gi) 2, hp]
        push_cast; rw [h2z, zero_mul, add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]; symm
        have h0 : SharpHColoring H Gi % 2 = 0 := by omega
        rw [← Nat.mod_add_div (SharpHColoring H Gi) 2, h0]
        push_cast; rw [h2z, zero_mul, add_zero]
    rw [hodd_zmod, ← Nat.odd_iff, hodd_zmod, hcnt_mod, ← hcomp_mod]
  rw [mem_parityHColoring_iff, sharpHColoring_eq_prod_compReps]
  have hprod_odd : Odd (∏ k : Fin (compReps G).length,
      SharpHColoring (componentSubgraph H c) (compGraph G (compReps G)[k.1])) ↔
      ∀ k : Fin (compReps G).length,
        Odd (SharpHColoring (componentSubgraph H c) (compGraph G (compReps G)[k.1])) := by
    rw [hodd_zmod, Nat.cast_prod]
    constructor
    · intro hprod k
      rw [hodd_zmod]
      by_contra hne
      have h0 : (SharpHColoring (componentSubgraph H c)
          (compGraph G (compReps G)[k.1]) : ZMod 2) = 0 := by
        generalize (SharpHColoring (componentSubgraph H c)
          (compGraph G (compReps G)[k.1]) : ZMod 2) = z at hne ⊢
        fin_cases z
        · rfl
        · exact absurd rfl hne
      have hzero : (∏ j : Fin (compReps G).length,
          (SharpHColoring (componentSubgraph H c)
            (compGraph G (compReps G)[j.1]) : ZMod 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      exact zero_ne_one (hzero.symm.trans hprod)
    · intro hall
      exact Finset.prod_eq_one fun k _ => (hodd_zmod _).mp (hall k)
  rw [hprod_odd]
  dsimp only [d]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun hall cIdx hcIdx => (hfactor_iff ⟨cIdx, hcIdx⟩).mp (hall ⟨cIdx, hcIdx⟩),
    fun hall k => (hfactor_iff k).mpr (hall k.1 k.2)⟩

/-- **Theorem 6.1**: for any finite involution-free looped graph `H` and any connected component
`c` of `H.eraseLoops`, `⊕(componentSubgraph H c)-Colouring` is polynomial-time Turing reducible to
`⊕H-Colouring`. -/
theorem connectedComponent_polyTimeTuringReducible {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (c : H.eraseLoops.ConnectedComponent) :
    PolyTimeTuringReducible encGraph encGraph
      (ParityHColoring (componentSubgraph H c)) (ParityHColoring H) :=
  (connectedComponent_polyTimeTruthTableReducible H hH c).polyTimeTuringReducible

/-- **Corollary of Theorem 6.1**: if `⊕H₁-Colouring` is `⊕P`-hard for some connected component
`H₁` of an involution-free finite graph `H`, then `⊕H-Colouring` is `⊕P`-complete. -/
theorem parityHColoring_hard_of_connectedComponent {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (c : H.eraseLoops.ConnectedComponent)
    (hhard : ParityPTuringHard encGraph (ParityHColoring (componentSubgraph H c))) :
    ParityPTuringComplete encGraph (ParityHColoring H) :=
  ⟨ParityHColoring_mem_ParityP H,
    polyTimeTuringHard_trans_of_decoder encGraphDecoder hhard
      (connectedComponent_polyTimeTuringReducible H hH c)⟩

end Papers.toc_v011a002
