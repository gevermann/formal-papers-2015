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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Orbit Pinning Reductions (Theorem 4.7 and Corollary 4.18)

This module formalizes the polynomial-time truth-table (and Turing) pinning reductions of Section 4
of Faben–Jerrum (2015):
* **Theorem 4.7**: polynomial-time truth-table (and Turing) reduction from 1-vertex orbit-pinned
  `⊕H-Colouring` to unrestricted `⊕H-Colouring` for any finite involution-free graph `H`.
* **Corollary 4.18**: polynomial-time truth-table (and Turing) reduction from 2-vertex
  orbit-pinned `⊕H-Colouring` to unrestricted `⊕H-Colouring`.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM LoopedGraph
open scoped BigOperators

/-! ### Theorem 4.7 (1-vertex pinning) and Corollary 4.18 (2-vertex pinning) -/

/-- Parity of `H`-colourings of a rooted encoded graph `(G, x)` in which `x` receives a colour
from `S ⊆ V(H)` (Theorem 4.7). Instances with `x ∉ G.vertices` are rejected. -/
def ParityPinnedHColoring {W : Type*} (H : LoopedGraph W) (S : Set W) :
    Set (Cslib.Complexity.Graph × ℕ) :=
  {p | ∃ hx : p.2 ∈ p.1.vertices,
    Odd (Nat.card {φ : Hom (toLoopedGraph p.1) H // φ ⟨p.2, hx⟩ ∈ S})}

theorem mem_parityPinnedHColoring_iff {W : Type*} (H : LoopedGraph W) (S : Set W)
    (p : Cslib.Complexity.Graph × ℕ) :
    p ∈ ParityPinnedHColoring H S ↔
      ∃ hx : p.2 ∈ p.1.vertices,
        Odd (Nat.card {φ : Hom (toLoopedGraph p.1) H // φ ⟨p.2, hx⟩ ∈ S}) := by
  rfl

/-- Parity of `H`-colourings of a doubly rooted encoded graph `((G, x), y)` in which `x` receives
a colour from `S₁` and `y` receives a colour from `S₂` (Corollary 4.18). -/
def ParityDoublePinnedHColoring {W : Type*} (H : LoopedGraph W) (S₁ S₂ : Set W) :
    Set ((Cslib.Complexity.Graph × ℕ) × ℕ) :=
  {p | ∃ (hx : p.1.2 ∈ p.1.1.vertices) (hy : p.2 ∈ p.1.1.vertices),
    Odd (Nat.card {φ : Hom (toLoopedGraph p.1.1) H // φ ⟨p.1.2, hx⟩ ∈ S₁ ∧ φ ⟨p.2, hy⟩ ∈ S₂})}

theorem mem_parityDoublePinnedHColoring_iff {W : Type*} (H : LoopedGraph W) (S₁ S₂ : Set W)
    (p : (Cslib.Complexity.Graph × ℕ) × ℕ) :
    p ∈ ParityDoublePinnedHColoring H S₁ S₂ ↔
      ∃ (hx : p.1.2 ∈ p.1.1.vertices) (hy : p.2 ∈ p.1.1.vertices),
        Odd (Nat.card {φ : Hom (toLoopedGraph p.1.1) H //
          φ ⟨p.1.2, hx⟩ ∈ S₁ ∧ φ ⟨p.2, hy⟩ ∈ S₂}) := by
  rfl

/-- Explicit edge list of a `FinGadget` (using classical decidability of `Γ.graph.Adj`). -/
noncomputable def finGadgetEdges (Γ : FinGadget) : List (ℕ × ℕ) := by
  classical
  exact (List.finRange (Γ.size + 1)).flatMap fun i =>
    ((List.finRange (Γ.size + 1)).filter fun j => decide (Γ.graph.Adj i j)).map fun j =>
      (i.1, j.1)

private theorem mem_finGadgetEdges_iff (Γ : FinGadget) (a b : ℕ) :
    (a, b) ∈ finGadgetEdges Γ ↔
      ∃ (ha : a < Γ.size + 1) (hb : b < Γ.size + 1), Γ.graph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  simp only [finGadgetEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, hadj, rfl, rfl⟩
    exact ⟨i.2, j.2, hadj⟩
  · rintro ⟨ha, hb, hadj⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj, rfl, rfl⟩

/-- Attach a fixed gadget (given by `size : ℕ` and `edges : List (ℕ × ℕ)`) to vertex `x` of `G`:
original vertices `v` become `2 * v`, root `0` of the gadget maps to `2 * x`, and non-root gadget
vertex `j + 1` maps to `2 * j + 1`. -/
def attachGadgetGraph (size : ℕ) (gedges : List (ℕ × ℕ)) (G : Cslib.Complexity.Graph)
    (x : ℕ) : Cslib.Complexity.Graph :=
  let mapG (k : ℕ) : ℕ := if k = 0 then 2 * x else 2 * (k - 1) + 1
  let verts := G.vertices.map (fun v => 2 * v) ++
    (List.range size).map (fun j => 2 * j + 1)
  let edges := G.edges.map (fun e => (2 * e.1, 2 * e.2)) ++
    gedges.map (fun e => (mapG e.1, mapG e.2))
  ⟨verts, edges⟩

/-- Polynomial-time certificate for `attachGadgetGraph` with fixed `(size, gedges)`. -/
theorem computableInPolyTime_attachGadgetGraph (size : ℕ) (gedges : List (ℕ × ℕ)) :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => attachGadgetGraph size gedges p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  have hmapG : ComputableInPolyTime
      (fun q : ℕ × ℕ => if q.2 = 0 then 2 * q.1 else 2 * (q.2 - 1) + 1)
      (encPair encNat encNat) encNat := by
    have hcond : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 = 0))
        (encPair encNat encNat) encBool := by fun_prop
    have hthen : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.1)
        (encPair encNat encNat) encNat := by fun_prop
    have helse : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * (q.2 - 1) + 1)
        (encPair encNat encNat) encNat := by fun_prop
    exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun q => by
      congr 1; simp
  have hv1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.vertices.map (2 * ·))
      (encPair encGraph encNat) (encList encNat) := by fun_prop
  have hv2 : ComputableInPolyTime
      (fun _ : Cslib.Complexity.Graph × ℕ => (List.range size).map (fun j => 2 * j + 1))
      (encPair encGraph encNat) (encList encNat) := .const _
  have hverts : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (attachGadgetGraph size gedges p.1 p.2).vertices)
      (encPair encGraph encNat) (encList encNat) :=
    ComputableInPolyTime.listAppend' hv1 hv2
  have he1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.edges.map fun e => (2 * e.1, 2 * e.2))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by fun_prop
  have he2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => gedges.map fun e =>
        (if e.1 = 0 then 2 * p.2 else 2 * (e.1 - 1) + 1,
         if e.2 = 0 then 2 * p.2 else 2 * (e.2 - 1) + 1))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encPair encNat encNat) (.const gedges) ?_
    have h1 := hmapG.comp
      (((ComputableInPolyTime.snd encGraph encNat).comp (.fst _ _)).prod
        ((ComputableInPolyTime.fst encNat encNat).comp (.snd _ _)))
    have h2 := hmapG.comp
      (((ComputableInPolyTime.snd encGraph encNat).comp (.fst _ _)).prod
        ((ComputableInPolyTime.snd encNat encNat).comp (.snd _ _)))
    exact h1.prod h2
  have hedges : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (attachGadgetGraph size gedges p.1 p.2).edges)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listAppend' he1 he2
  exact encGraph_mk_polyTime hverts hedges

/-- When `x ∈ G.vertices`, `toLoopedGraph (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x)` is
isomorphic to `(rootGlue ⟨toLoopedGraph G, ⟨x, hx⟩⟩ Γ.toRooted).graph`. -/
private noncomputable def attachGadgetGraphIso (Γ : FinGadget) (G : Cslib.Complexity.Graph)
    {x : ℕ} (hx : x ∈ G.vertices) :
    Iso (toLoopedGraph (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x))
      (rootGlue ⟨toLoopedGraph G, ⟨x, hx⟩⟩ Γ.toRooted).graph := by
  let A := attachGadgetGraph Γ.size (finGadgetEdges Γ) G x
  let R := rootGlue ⟨toLoopedGraph G, ⟨x, hx⟩⟩ Γ.toRooted
  have hmemA (z : ℕ) : z ∈ A.vertices ↔
      (∃ v ∈ G.vertices, z = 2 * v) ∨ (∃ j < Γ.size, z = 2 * j + 1) := by
    simp only [A, attachGadgetGraph, List.mem_append, List.mem_map, List.mem_range,
      @eq_comm _ z (2 * _), @eq_comm _ z (2 * _ + 1)]
  let mapG (k : ℕ) : ℕ := if k = 0 then 2 * x else 2 * (k - 1) + 1
  let toF : {z // z ∈ A.vertices} → RootGlueVertex ⟨toLoopedGraph G, ⟨x, hx⟩⟩ Γ.toRooted :=
    fun ⟨z, hz⟩ =>
      if hev : z % 2 = 0 then
        if hzx : z = 2 * x then none
        else
          have hv : z / 2 ∈ G.vertices := by
            rcases (hmemA z).mp hz with ⟨v, hv, rfl⟩ | ⟨j, _, rfl⟩
            · simpa only [Nat.mul_div_right _ (by omega : 0 < 2)] using hv
            · omega
          some (Sum.inl ⟨⟨z / 2, hv⟩, fun h => hzx (by
            have := congrArg Subtype.val h; dsimp only at this; omega)⟩)
      else
        have hj : z / 2 < Γ.size := by
          rcases (hmemA z).mp hz with ⟨v, _, rfl⟩ | ⟨j, hj, rfl⟩
          · omega
          · have hdiv : (2 * j + 1) / 2 = j := by omega
            rwa [hdiv]
        some (Sum.inr ⟨⟨z / 2 + 1, by omega⟩, fun h => by
          have := congrArg Fin.val h; simp [FinGadget.toRooted_root] at this⟩)
  let invF : RootGlueVertex ⟨toLoopedGraph G, ⟨x, hx⟩⟩ Γ.toRooted → {z // z ∈ A.vertices} :=
    fun r =>
      match r with
      | none => ⟨2 * x, (hmemA _).mpr (Or.inl ⟨x, hx, rfl⟩)⟩
      | some (Sum.inl u) => ⟨2 * u.1.1, (hmemA _).mpr (Or.inl ⟨u.1.1, u.1.2, rfl⟩)⟩
      | some (Sum.inr w) =>
          ⟨2 * (w.1.1 - 1) + 1, (hmemA _).mpr (Or.inr ⟨w.1.1 - 1, by
            have hw0 : w.1.1 ≠ 0 := fun h => w.2 (Fin.ext h)
            have := w.1.2; omega, rfl⟩)⟩
  have hleft : Function.LeftInverse invF toF := by
    rintro ⟨z, hz⟩
    dsimp only [toF]
    split_ifs with hev hzx
    · exact Subtype.ext hzx.symm
    · exact Subtype.ext (by dsimp only [invF]; omega)
    · exact Subtype.ext (by dsimp only [invF]; omega)
  have hright : Function.RightInverse invF toF := by
    intro r
    rcases r with _ | (⟨⟨u, hu⟩, hux⟩ | ⟨⟨w, hw⟩, hw0⟩)
    · simp [invF, toF]
    · have hne : 2 * u ≠ 2 * x := fun h => hux (Subtype.ext (by change u = x; omega))
      have hev : (2 * u) % 2 = 0 := by omega
      simp only [invF, toF, hev, hne, ↓reduceDIte]
      congr 1; congr 1; ext; dsimp only; omega
    · have hwne : w ≠ 0 := fun h => hw0 (Fin.ext h)
      have hodd : (2 * (w - 1) + 1) % 2 ≠ 0 := by omega
      simp only [invF, toF, hodd, ↓reduceDIte]
      congr 1; congr 1; ext; dsimp only; omega
  have hadj_inv : ∀ r₁ r₂, (toLoopedGraph A).Adj (invF r₁) (invF r₂) ↔ R.graph.Adj r₁ r₂ := by
    intro r₁ r₂
    have hmemE (a b : ℕ) : (a, b) ∈ A.edges ↔
        (∃ u v, (u, v) ∈ G.edges ∧ a = 2 * u ∧ b = 2 * v) ∨
        (∃ (i j : Fin (Γ.size + 1)), Γ.graph.Adj i j ∧ a = mapG i.1 ∧ b = mapG j.1) := by
      simp only [A, attachGadgetGraph, List.mem_append, List.mem_map, Prod.exists,
        mem_finGadgetEdges_iff, Prod.mk.injEq, mapG]
      constructor
      · rintro (⟨u, v, huv, ha, hb⟩ | ⟨i, j, ⟨hi, hj, hadj⟩, ha, hb⟩)
        · exact Or.inl ⟨u, v, huv, ha.symm, hb.symm⟩
        · exact Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, hadj, ha.symm, hb.symm⟩
      · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨i, j, hadj, rfl, rfl⟩)
        · exact Or.inl ⟨u, v, huv, rfl, rfl⟩
        · exact Or.inr ⟨i.1, j.1, ⟨i.2, j.2, hadj⟩, rfl, rfl⟩
    have hmapG_inj_even (i : Fin (Γ.size + 1)) (v : ℕ) : 2 * v = mapG i.1 ↔ i = 0 ∧ v = x := by
      dsimp only [mapG]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte, Fin.ext_iff, Fin.val_zero, true_and]; omega
      · simp only [hi, ↓reduceIte, Fin.ext_iff, Fin.val_zero, false_and, iff_false]; omega
    have hmapG_inj_odd (i : Fin (Γ.size + 1)) {w : Fin (Γ.size + 1)} (hw : w ≠ 0) :
        2 * (w.1 - 1) + 1 = mapG i.1 ↔ i = w := by
      dsimp only [mapG]
      have hw0 : w.1 ≠ 0 := fun h => hw (Fin.ext h)
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte, Fin.ext_iff]; omega
      · simp only [hi, ↓reduceIte, Fin.ext_iff]; omega
    rw [toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff, hmemE, hmemE]
    rcases r₁ with _ | (⟨u₁, hu₁⟩ | ⟨w₁, hw₁⟩) <;> rcases r₂ with _ | (⟨u₂, hu₂⟩ | ⟨w₂, hw₂⟩)
    · -- none, none
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff, hmapG_inj_even, mul_eq_mul_left_iff,
        OfNat.ofNat_ne_zero, or_false]
      constructor
      · rintro ((⟨u, v, huv, rfl, rfl⟩ | ⟨i, j, hij, ⟨rfl, _⟩, ⟨rfl, _⟩⟩) |
                (⟨u, v, huv, rfl, rfl⟩ | ⟨i, j, hij, ⟨rfl, _⟩, ⟨rfl, _⟩⟩))
        · exact Or.inl (Or.inl huv)
        · exact Or.inr hij
        · exact Or.inl (Or.inr huv)
        · exact Or.inr (Γ.graph.symm hij)
      · rintro ((h | h) | h)
        · exact Or.inl (Or.inl ⟨x, x, h, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨x, x, h, rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨0, 0, h, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩)
    · -- none, inl u₂
      have hu2ne : u₂.1 ≠ x := fun h => hu₂ (Subtype.ext h)
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff, hmapG_inj_even, mul_eq_mul_left_iff,
        OfNat.ofNat_ne_zero, or_false, hu2ne, and_false, false_and, exists_false]
      constructor
      · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
        · exact Or.inl huv
        · exact Or.inr huv
      · rintro (h | h)
        · exact Or.inl ⟨x, u₂.1, h, rfl, rfl⟩
        · exact Or.inr ⟨u₂.1, x, h, rfl, rfl⟩
    · -- none, inr w₂
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        hmapG_inj_even, hmapG_inj_odd _ hw₂]
      constructor
      · rintro ((⟨_, _, _, _, h⟩ | ⟨i, j, hij, ⟨rfl, _⟩, rfl⟩) |
                (⟨_, _, _, h, _⟩ | ⟨i, j, hij, rfl, ⟨rfl, _⟩⟩))
        · omega
        · exact hij
        · omega
        · exact Γ.graph.symm hij
      · intro h
        exact Or.inl (Or.inr ⟨0, w₂, h, ⟨rfl, trivial⟩, rfl⟩)
    · -- inl u₁, none
      have hu1ne : u₁.1 ≠ x := fun h => hu₁ (Subtype.ext h)
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff, hmapG_inj_even, mul_eq_mul_left_iff,
        OfNat.ofNat_ne_zero, or_false, hu1ne, and_false, false_and, exists_false]
      constructor
      · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
        · exact Or.inl huv
        · exact Or.inr huv
      · rintro (h | h)
        · exact Or.inl ⟨u₁.1, x, h, rfl, rfl⟩
        · exact Or.inr ⟨x, u₁.1, h, rfl, rfl⟩
    · -- inl u₁, inl u₂
      have hu1ne : u₁.1 ≠ x := fun h => hu₁ (Subtype.ext h)
      have hu2ne : u₂.1 ≠ x := fun h => hu₂ (Subtype.ext h)
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        toLoopedGraph_adj_iff, loopedAdjBool_eq_true_iff, hmapG_inj_even, mul_eq_mul_left_iff,
        OfNat.ofNat_ne_zero, or_false, hu1ne, hu2ne, and_false, exists_false]
      constructor
      · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩)
        · exact Or.inl huv
        · exact Or.inr huv
      · rintro (h | h)
        · exact Or.inl ⟨u₁.1, u₂.1, h, rfl, rfl⟩
        · exact Or.inr ⟨u₂.1, u₁.1, h, rfl, rfl⟩
    · -- inl u₁, inr w₂
      have hu1ne : u₁.1 ≠ x := fun h => hu₁ (Subtype.ext h)
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        hmapG_inj_even, hmapG_inj_odd _ hw₂, hu1ne, and_false, false_and, exists_false, or_false,
        iff_false]
      rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, h, _⟩) <;> omega
    · -- inr w₁, none
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        hmapG_inj_even, hmapG_inj_odd _ hw₁]
      constructor
      · rintro ((⟨_, _, _, h, _⟩ | ⟨i, j, hij, rfl, ⟨rfl, _⟩⟩) |
                (⟨_, _, _, _, h⟩ | ⟨i, j, hij, ⟨rfl, _⟩, rfl⟩))
        · omega
        · exact hij
        · omega
        · exact Γ.graph.symm hij
      · intro h
        exact Or.inl (Or.inr ⟨w₁, 0, h, rfl, ⟨rfl, trivial⟩⟩)
    · -- inr w₁, inl u₂
      have hu2ne : u₂.1 ≠ x := fun h => hu₂ (Subtype.ext h)
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        hmapG_inj_even, hmapG_inj_odd _ hw₁, hu2ne, and_false, false_and, exists_false, or_false,
        iff_false]
      rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h⟩) <;> omega
    · -- inr w₁, inr w₂
      simp only [invF, R, rootGlue, FinGadget.toRooted_graph, FinGadget.toRooted_root,
        hmapG_inj_odd _ hw₁, hmapG_inj_odd _ hw₂]
      constructor
      · rintro ((⟨_, _, _, h, _⟩ | ⟨i, j, hij, rfl, rfl⟩) |
                (⟨_, _, _, h, _⟩ | ⟨i, j, hij, rfl, rfl⟩))
        · omega
        · exact hij
        · omega
        · exact Γ.graph.symm hij
      · intro h
        exact Or.inl (Or.inr ⟨w₁, w₂, h, rfl, rfl⟩)
  exact
    { toEquiv := ⟨toF, invF, hleft, hright⟩
      map_adj_iff' := fun {u v} => by
        have h := (hadj_inv (toF u) (toF v)).symm
        rwa [hleft u, hleft v] at h }

/-- Counting `H`-colourings of `attachGadgetGraph Γ G x` equals the dot product of the rooted
colouring counts of `(G, x)` and `Γ`. -/
theorem homCount_attachGadgetGraph {W : Type*} [Fintype W] (H : LoopedGraph W) (Γ : FinGadget)
    (G : Cslib.Complexity.Graph) {x : ℕ} (hx : x ∈ G.vertices) :
    SharpHColoring H (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x) =
      ∑ h : W, rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩ *
        rootedHomCount Γ.toRooted ⟨H, h⟩ := by
  classical
  rw [sharpHColoring_eq, homCount_congr (attachGadgetGraphIso Γ G hx) (Iso.refl H),
    homCount_eq_card]
  let R := rootGlue ⟨toLoopedGraph G, ⟨x, hx⟩⟩ Γ.toRooted
  let e : Hom R.graph H ≃ Σ h : W, RootedHom R ⟨H, h⟩ :=
    { toFun := fun φ => ⟨φ R.root, ⟨φ, rfl⟩⟩
      invFun := fun p => p.2.toHom
      left_inv := fun _ => rfl
      right_inv := fun ⟨h, φ⟩ => by
        have h1 : φ.toHom R.root = h := φ.map_root
        have hheq : ∀ {a b : W} (hab : a = b) (f₁ : RootedHom R ⟨H, a⟩) (f₂ : RootedHom R ⟨H, b⟩),
            f₁.toHom = f₂.toHom → HEq f₁ f₂ := by
          rintro a _ rfl f₁ f₂ h; exact heq_of_eq (RootedHom.ext fun v => DFunLike.congr_fun h v)
        exact Sigma.ext h1 (hheq h1 _ _ rfl) }
  have : Fintype (Hom R.graph H) := Fintype.ofFinite _
  have (h : W) : Finite (RootedHom R ⟨H, h⟩) :=
    Finite.of_injective (fun f : RootedHom R ⟨H, h⟩ => (f : _ → W)) DFunLike.coe_injective
  have (h : W) : Fintype (RootedHom R ⟨H, h⟩) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Nat.card_eq_fintype_card, ← rootedHomCount_eq_card, rootedHomCount_rootGlue]

/-- Selecting the `i`-th function from a fixed finite list of polynomial-time functions is
polynomial-time in `(a, i)` (with `i` in unary). -/
theorem computableInPolyTime_listSwitch {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (fs : List (α → β)) (dflt : α → β)
    (hfs : ∀ f ∈ fs, ComputableInPolyTime f encA encB)
    (hdflt : ComputableInPolyTime dflt encA encB) :
    ComputableInPolyTime (fun p : α × ℕ => (fs.getD p.2 dflt) p.1)
      (encPair encA encUnary) encB := by
  induction fs with
  | nil =>
    exact (hdflt.comp (.fst encA encUnary)).of_enc_eq fun p => by simp
  | cons f rest ih =>
    have hf := hfs f List.mem_cons_self
    have hrest := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    have hpred : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = 0))
        (encPair encA encUnary) encBool := by fun_prop
    have hthen : ComputableInPolyTime (fun p : α × ℕ => f p.1) (encPair encA encUnary) encB :=
      hf.comp (.fst encA encUnary)
    have hpred_sub : ComputableInPolyTime (fun p : α × ℕ => (p.1, p.2 - 1))
        (encPair encA encUnary) (encPair encA encUnary) := by fun_prop
    have helse := hrest.comp hpred_sub
    refine (ComputableInPolyTime.ite hpred hthen helse).of_enc_eq fun p => ?_
    congr 1
    cases h : p.2 <;> simp [h]

/-- Parity of a list of Booleans (XOR fold) is computable in polynomial time. -/
theorem computableInPolyTime_listXor :
    ComputableInPolyTime (fun bs : List Bool => decide ((bs.countP fun b => b) % 2 = 1))
      encBits encBool := by
  have hcnt : ComputableInPolyTime (fun bs : List Bool => bs.countP fun b => b)
      encBits encUnary :=
    ComputableInPolyTime.bitsCountPWithInput .id' (ComputableInPolyTime.snd encBits encBool)
  have hbin : ComputableInPolyTime (fun bs : List Bool => bs.countP fun b => b)
      encBits encNat := ComputableInPolyTime.unary_to_binary.comp hcnt
  have hmod : ComputableInPolyTime (fun bs : List Bool => (bs.countP fun b => b) % 2)
      encBits encNat :=
    ComputableInPolyTime.binary_mod.comp (hbin.prod (.const 2))
  exact hmod.decide_eq' (.const 1)

theorem countP_mod_two_eq_one_iff (bs : List Bool) :
    (bs.countP fun b => b) % 2 = 1 ↔
      (bs.map fun b => if b then (1 : ZMod 2) else 0).sum = 1 := by
  have hsum : (bs.map fun b => if b then (1 : ZMod 2) else 0).sum =
      ((bs.countP fun b => b : ℕ) : ZMod 2) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      cases b <;> simp [ih, add_comm]
  rw [hsum]
  constructor
  · intro h
    have h2z : (2 : ZMod 2) = 0 := rfl
    rw [← Nat.mod_add_div (bs.countP fun b => b) 2, h]
    push_cast; rw [h2z, zero_mul, add_zero]
  · intro h
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast, ZMod.val_one] using this

/-- **Theorem 4.7 (truth-table form)**: for any finite involution-free graph `H` and any
`Aut(H)`-orbit `O = Aut(H) · h₀`, 1-vertex orbit-pinned `⊕H-Colouring` is polynomial-time
truth-table reducible to `⊕H-Colouring`. -/
theorem parityPinnedHColoring_polyTimeTruthTableReducible {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (h₀ : W) :
    PolyTimeTruthTableReducible (encPair encGraph encNat) encGraph
      (ParityPinnedHColoring H (MulAction.orbit (Aut H) h₀)) (ParityHColoring H) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨Γs, hΓs⟩ := (implementable_iff H _).mp (implementable_orbitIndicator H hH h₀)
  let r : Cslib.Complexity.Graph × ℕ → ℕ := fun _ => Γs.length
  let q : (Cslib.Complexity.Graph × ℕ) × ℕ → Cslib.Complexity.Graph :=
    fun p =>
      ((Γs.map fun Γ => fun gx : Cslib.Complexity.Graph × ℕ =>
          attachGadgetGraph Γ.size (finGadgetEdges Γ) gx.1 gx.2).getD p.2
        (fun gx => gx.1)) p.1
  let d : (Cslib.Complexity.Graph × ℕ) × List Bool → Bool := fun p =>
    p.1.1.vertices.any (fun v => decide (v = p.1.2)) &&
      decide ((p.2.countP fun b => b) % 2 = 1)
  have hr : ComputableInPolyTime r (encPair encGraph encNat) encUnary := .const Γs.length
  have hq : ComputableInPolyTime q (encPair (encPair encGraph encNat) encUnary) encGraph := by
    refine computableInPolyTime_listSwitch _ _ ?_ (ComputableInPolyTime.fst encGraph encNat)
    intro f hf
    obtain ⟨Γ, _, rfl⟩ := List.mem_map.mp hf
    exact computableInPolyTime_attachGadgetGraph Γ.size (finGadgetEdges Γ)
  have hd : ComputableInPolyTime d (encPair (encPair encGraph encNat) encBits) encBool := by
    have hmem : ComputableInPolyTime
        (fun p : (Cslib.Complexity.Graph × ℕ) × List Bool =>
          p.1.1.vertices.any fun v => decide (v = p.1.2))
        (encPair (encPair encGraph encNat) encBits) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' hmem
      (computableInPolyTime_listXor.comp (.snd _ _))
  refine ⟨r, q, d, ⟨hr, hq, hd⟩, fun ⟨G, x⟩ => ?_⟩
  have heval (hx : x ∈ G.vertices) :
      ((List.range Γs.length).map
        ((fun b => if b then (1 : ZMod 2) else 0) ∘
          fun i => decide (q ((G, x), i) ∈ ParityHColoring H))).sum =
      ((Nat.card {φ : Hom (toLoopedGraph G) H //
          φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₀} : ℕ) : ZMod 2) := by
    have hlist :
        ((List.range Γs.length).map
          ((fun b => if b then (1 : ZMod 2) else 0) ∘
            fun i => decide (q ((G, x), i) ∈ ParityHColoring H))).sum =
        (Γs.map fun Γ =>
          (SharpHColoring H (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x) : ZMod 2)).sum := by
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi : i < Γs.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      have hqi : q ((G, x), i) =
          attachGadgetGraph Γs[i].size (finGadgetEdges Γs[i]) G x := by
        dsimp only [q]
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
      rw [hqi]
      simp only [decide_eq_true_eq, mem_parityHColoring_iff, Nat.odd_iff]
      let Gi := attachGadgetGraph Γs[i].size (finGadgetEdges Γs[i]) G x
      change (if SharpHColoring H Gi % 2 = 1 then (1 : ZMod 2) else 0) =
        (SharpHColoring H Gi : ZMod 2)
      have h2z : (2 : ZMod 2) = 0 := rfl
      by_cases hpar : SharpHColoring H Gi % 2 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpar)]
        symm
        rw [← Nat.mod_add_div (SharpHColoring H Gi) 2, hpar]
        push_cast; rw [h2z, zero_mul, add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpar)]
        symm
        have h0 : SharpHColoring H Gi % 2 = 0 := by omega
        rw [← Nat.mod_add_div (SharpHColoring H Gi) 2, h0]
        push_cast; rw [h2z, zero_mul, add_zero]
    rw [hlist]
    have hsum_comm :
        (Γs.map fun Γ =>
          (SharpHColoring H (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x) : ZMod 2)).sum =
        ∑ h : W, (rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩ : ZMod 2) *
          gadgetSumVec H Γs h := by
      have hinner (Γ : FinGadget) :
          (SharpHColoring H (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x) : ZMod 2) =
          ∑ h : W, (rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩ : ZMod 2) *
            gadgetVec H Γ.toRooted h := by
        rw [homCount_attachGadgetGraph H Γ G hx]
        push_cast
        exact Finset.sum_congr rfl fun h _ => by rw [gadgetVec_apply]
      suffices h : ∀ L : List FinGadget,
          (L.map fun Γ =>
            (SharpHColoring H (attachGadgetGraph Γ.size (finGadgetEdges Γ) G x) : ZMod 2)).sum =
          ∑ h : W, (rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩ : ZMod 2) *
            gadgetSumVec H L h from h Γs
      intro L
      simp only [hinner]
      induction L with
      | nil => simp
      | cons Γ rest ih =>
        simp only [List.map_cons, List.sum_cons, gadgetSumVec_cons, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
        rw [ih]
    rw [hsum_comm, hΓs]
    have hcount_orbit :
        Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₀} =
        ∑ h ∈ Finset.univ.filter (fun h : W => h ∈ MulAction.orbit (Aut H) h₀),
          rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩ := by
      let S := Finset.univ.filter (fun h : W => h ∈ MulAction.orbit (Aut H) h₀)
      let e : {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₀} ≃
          Σ h : {h : W // h ∈ S}, RootedHom ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h.1⟩ :=
        { toFun := fun ⟨φ, hφ⟩ =>
            ⟨⟨φ ⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩⟩, ⟨φ, rfl⟩⟩
          invFun := fun ⟨⟨h, hh⟩, ⟨φ, hφ⟩⟩ =>
            ⟨φ, hφ.symm ▸ (Finset.mem_filter.mp hh).2⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨h, hh⟩, φ⟩ => by
            have h1 : (⟨φ.toHom ⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                φ.map_root.symm ▸ (Finset.mem_filter.mp hh).2⟩⟩ : {h : W // h ∈ S}) = ⟨h, hh⟩ :=
              Subtype.ext φ.map_root
            have hheq : ∀ {a b : {h : W // h ∈ S}} (hab : a = b)
                (f₁ : RootedHom ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, a.1⟩)
                (f₂ : RootedHom ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, b.1⟩),
                f₁.toHom = f₂.toHom → HEq f₁ f₂ := by
              rintro a _ rfl f₁ f₂ h
              exact heq_of_eq (RootedHom.ext fun v => DFunLike.congr_fun h v)
            exact Sigma.ext h1 (hheq h1 _ _ rfl) }
      have : Fintype {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₀} :=
        Fintype.ofFinite _
      have (h : W) : Finite (RootedHom ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩) :=
        Finite.of_injective (fun f : RootedHom _ _ => (f : _ → W)) DFunLike.coe_injective
      have (h : W) : Fintype (RootedHom ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
      have hsub :
          (∑ h : {h : W // h ∈ S}, Fintype.card (RootedHom ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h.1⟩)) =
          ∑ h : {h : W // h ∈ S}, rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h.1⟩ :=
        Finset.sum_congr rfl fun h _ => by rw [rootedHomCount_eq_card, Nat.card_eq_fintype_card]
      rw [hsub]
      exact Finset.sum_coe_sort S
        (fun h => rootedHomCount ⟨toLoopedGraph G, ⟨x, hx⟩⟩ ⟨H, h⟩)
    rw [hcount_orbit, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h ∈ MulAction.orbit (Aut H) h₀ <;> simp [hh]
  simp only [ParityPinnedHColoring, Set.mem_ofPred_eq, d, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hodd⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [countP_mod_two_eq_one_iff, truthTableAnswers_eq_map_range, List.map_map]
    simp only [Set.mem_preimage]
    dsimp only [r]
    rw [heval hx]
    have hmod1 := Nat.odd_iff.mp hodd
    have h2z : (2 : ZMod 2) = 0 := rfl
    rw [← Nat.mod_add_div (Nat.card _) 2, hmod1]
    push_cast; rw [h2z, zero_mul, add_zero]
  · rintro ⟨⟨v, hv, rfl⟩, hpar⟩
    refine ⟨hv, ?_⟩
    rw [countP_mod_two_eq_one_iff, truthTableAnswers_eq_map_range, List.map_map] at hpar
    simp only [Set.mem_preimage] at hpar
    dsimp only [r] at hpar
    rw [heval hv] at hpar
    rw [Nat.odd_iff]
    have := congrArg ZMod.val hpar
    simpa [ZMod.val_natCast, ZMod.val_one] using this

/-- **Theorem 4.7**: for any finite involution-free graph `H` and orbit `O` of `Aut(H)`,
determining the parity of `H`-colourings of a rooted graph `(G, x)` with `x` coloured from `O`
is polynomial-time Turing reducible to `⊕H-Colouring`. -/
theorem parityPinnedHColoring_polyTimeTuringReducible {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (h₀ : W) :
    PolyTimeTuringReducible (encPair encGraph encNat) encGraph
      (ParityPinnedHColoring H (MulAction.orbit (Aut H) h₀)) (ParityHColoring H) :=
  (parityPinnedHColoring_polyTimeTruthTableReducible H hH h₀).polyTimeTuringReducible

/-! ### Corollary 4.18: 2-vertex orbit pinning -/

/-- Attach two fixed gadgets `Γ₁` (at `x`) and `Γ₂` (at `y`) simultaneously to `G` using disjoint
residue classes modulo `4`: vertices of `G` become `4 * v`, non-root vertices of `Γ₁` become
`4 * j + 1` (root `0 ↦ 4 * x`), and non-root vertices of `Γ₂` become `4 * k + 2`
(root `0 ↦ 4 * y`). -/
def attachTwoGadgetsGraph (s₁ : ℕ) (e₁ : List (ℕ × ℕ)) (s₂ : ℕ) (e₂ : List (ℕ × ℕ))
    (G : Cslib.Complexity.Graph) (x y : ℕ) : Cslib.Complexity.Graph :=
  let map1 (k : ℕ) : ℕ := if k = 0 then 4 * x else 4 * (k - 1) + 1
  let map2 (k : ℕ) : ℕ := if k = 0 then 4 * y else 4 * (k - 1) + 2
  let verts := G.vertices.map (fun v => 4 * v) ++
    (List.range s₁).map (fun j => 4 * j + 1) ++
    (List.range s₂).map (fun k => 4 * k + 2)
  let edges := G.edges.map (fun e => (4 * e.1, 4 * e.2)) ++
    e₁.map (fun e => (map1 e.1, map1 e.2)) ++
    e₂.map (fun e => (map2 e.1, map2 e.2))
  ⟨verts, edges⟩

/-- Polynomial-time certificate for `attachTwoGadgetsGraph`. -/
theorem computableInPolyTime_attachTwoGadgetsGraph
    (s₁ : ℕ) (e₁ : List (ℕ × ℕ)) (s₂ : ℕ) (e₂ : List (ℕ × ℕ)) :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        attachTwoGadgetsGraph s₁ e₁ s₂ e₂ p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encGraph := by
  have hmap (r : ℕ) : ComputableInPolyTime
      (fun q : ℕ × ℕ => if q.2 = 0 then 4 * q.1 else 4 * (q.2 - 1) + r)
      (encPair encNat encNat) encNat := by
    have hcond : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 = 0))
        (encPair encNat encNat) encBool := by fun_prop
    have hthen : ComputableInPolyTime (fun q : ℕ × ℕ => 4 * q.1)
        (encPair encNat encNat) encNat := by fun_prop
    have helse : ComputableInPolyTime (fun q : ℕ × ℕ => 4 * (q.2 - 1) + r)
        (encPair encNat encNat) encNat := by fun_prop
    exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun q => by congr 1; simp
  have hv1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.vertices.map (4 * ·))
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by fun_prop
  have hverts : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        (attachTwoGadgetsGraph s₁ e₁ s₂ e₂ p.1.1 p.1.2 p.2).vertices)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hv1 (.const _)) (.const _)
  have he0 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.edges.map fun e => (4 * e.1, 4 * e.2))
      (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat)) := by fun_prop
  have he1 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => e₁.map fun e =>
        (if e.1 = 0 then 4 * p.1.2 else 4 * (e.1 - 1) + 1,
         if e.2 = 0 then 4 * p.1.2 else 4 * (e.2 - 1) + 1))
      (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encPair encNat encNat) (.const e₁) ?_
    have hroot : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
        (encPair (encPair (encPair encGraph encNat) encNat) (encPair encNat encNat)) encNat := by
      fun_prop
    exact ((hmap 1).comp (hroot.prod (by fun_prop))).prod
      ((hmap 1).comp (hroot.prod (by fun_prop)))
  have he2 : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => e₂.map fun e =>
        (if e.1 = 0 then 4 * p.2 else 4 * (e.1 - 1) + 2,
         if e.2 = 0 then 4 * p.2 else 4 * (e.2 - 1) + 2))
      (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encPair encNat encNat) (.const e₂) ?_
    have hroot : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
        (encPair (encPair (encPair encGraph encNat) encNat) (encPair encNat encNat)) encNat := by
      fun_prop
    exact ((hmap 2).comp (hroot.prod (by fun_prop))).prod
      ((hmap 2).comp (hroot.prod (by fun_prop)))
  exact encGraph_mk_polyTime hverts
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' he0 he1) he2)

/-- Counting `H`-colourings of `attachTwoGadgetsGraph Γ₁ Γ₂ G x y` equals the bilinear form
`∑ h₁ h₂, a_{h₁, h₂} * hom*(Γ₁, (H, h₁)) * hom*(Γ₂, (H, h₂))`. -/
theorem homCount_attachTwoGadgetsGraph {W : Type*} [Fintype W] (H : LoopedGraph W)
    (Γ₁ Γ₂ : FinGadget) (G : Cslib.Complexity.Graph)
    {x y : ℕ} (hx : x ∈ G.vertices) (hy : y ∈ G.vertices) :
    SharpHColoring H
        (attachTwoGadgetsGraph Γ₁.size (finGadgetEdges Γ₁) Γ₂.size (finGadgetEdges Γ₂) G x y) =
      ∑ h₁ : W, ∑ h₂ : W,
        Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = h₁ ∧ φ ⟨y, hy⟩ = h₂} *
          rootedHomCount Γ₁.toRooted ⟨H, h₁⟩ * rootedHomCount Γ₂.toRooted ⟨H, h₂⟩ := by
  classical
  let A := attachTwoGadgetsGraph Γ₁.size (finGadgetEdges Γ₁) Γ₂.size (finGadgetEdges Γ₂) G x y
  have hmemA (z : ℕ) : z ∈ A.vertices ↔
      (∃ v ∈ G.vertices, z = 4 * v) ∨ (∃ j < Γ₁.size, z = 4 * j + 1) ∨
        (∃ k < Γ₂.size, z = 4 * k + 2) := by
    simp only [A, attachTwoGadgetsGraph, List.mem_append, List.mem_map, List.mem_range,
      @eq_comm _ z (4 * _), @eq_comm _ z (4 * _ + 1), @eq_comm _ z (4 * _ + 2), or_assoc]
  let map1 (k : ℕ) : ℕ := if k = 0 then 4 * x else 4 * (k - 1) + 1
  let map2 (k : ℕ) : ℕ := if k = 0 then 4 * y else 4 * (k - 1) + 2
  have hmemE (a b : ℕ) : (a, b) ∈ A.edges ↔
      (∃ u v, (u, v) ∈ G.edges ∧ a = 4 * u ∧ b = 4 * v) ∨
      (∃ (i j : Fin (Γ₁.size + 1)), Γ₁.graph.Adj i j ∧ a = map1 i.1 ∧ b = map1 j.1) ∨
      (∃ (i j : Fin (Γ₂.size + 1)), Γ₂.graph.Adj i j ∧ a = map2 i.1 ∧ b = map2 j.1) := by
    simp only [A, attachTwoGadgetsGraph, List.mem_append, List.mem_map, Prod.exists,
      mem_finGadgetEdges_iff, Prod.mk.injEq, map1, map2, or_assoc]
    constructor
    · rintro (⟨u, v, huv, ha, hb⟩ | ⟨i, j, ⟨hi, hj, hadj⟩, ha, hb⟩ |
              ⟨i, j, ⟨hi, hj, hadj⟩, ha, hb⟩)
      · exact Or.inl ⟨u, v, huv, ha.symm, hb.symm⟩
      · exact Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, hadj, ha.symm, hb.symm⟩)
      · exact Or.inr (Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, hadj, ha.symm, hb.symm⟩)
    · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨i, j, hadj, rfl, rfl⟩ | ⟨i, j, hadj, rfl, rfl⟩)
      · exact Or.inl ⟨u, v, huv, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨i.1, j.1, ⟨i.2, j.2, hadj⟩, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨i.1, j.1, ⟨i.2, j.2, hadj⟩, rfl, rfl⟩)
  have hmap1_mem (i : Fin (Γ₁.size + 1)) : map1 i.1 ∈ A.vertices := by
    dsimp only [map1]
    split_ifs with h0
    · exact (hmemA _).mpr (Or.inl ⟨x, hx, rfl⟩)
    · exact (hmemA _).mpr (Or.inr (Or.inl ⟨i.1 - 1, by omega, rfl⟩))
  have hmap2_mem (i : Fin (Γ₂.size + 1)) : map2 i.1 ∈ A.vertices := by
    dsimp only [map2]
    split_ifs with h0
    · exact (hmemA _).mpr (Or.inl ⟨y, hy, rfl⟩)
    · exact (hmemA _).mpr (Or.inr (Or.inr ⟨i.1 - 1, by omega, rfl⟩))
  let valOf {h₁ h₂ : W} (φG : Hom (toLoopedGraph G) H) (φ₁ : RootedHom Γ₁.toRooted ⟨H, h₁⟩)
      (φ₂ : RootedHom Γ₂.toRooted ⟨H, h₂⟩) (z : {z // z ∈ A.vertices}) : W :=
    if hr0 : z.1 % 4 = 0 then
      have hv : z.1 / 4 ∈ G.vertices := by
        rcases (hmemA z.1).mp z.2 with ⟨v, hv, hz⟩ | ⟨j, _, hz⟩ | ⟨k, _, hz⟩
        · rw [hz]; simpa only [Nat.mul_div_right _ (by omega : 0 < 4)] using hv
        · omega
        · omega
      φG ⟨z.1 / 4, hv⟩
    else if hr1 : z.1 % 4 = 1 then
      have hj : z.1 / 4 < Γ₁.size := by
        rcases (hmemA z.1).mp z.2 with ⟨v, _, hz⟩ | ⟨j, hj, hz⟩ | ⟨k, _, hz⟩
        · omega
        · have hdiv : z.1 / 4 = j := by omega
          rwa [hdiv]
        · omega
      φ₁ ⟨z.1 / 4 + 1, by omega⟩
    else
      have hk : z.1 / 4 < Γ₂.size := by
        rcases (hmemA z.1).mp z.2 with ⟨v, _, hz⟩ | ⟨j, _, hz⟩ | ⟨k, hk, hz⟩
        · omega
        · omega
        · have hdiv : z.1 / 4 = k := by omega
          rwa [hdiv]
      φ₂ ⟨z.1 / 4 + 1, by omega⟩
  have hval_G {h₁ h₂ : W} (φG : Hom (toLoopedGraph G) H) (φ₁ : RootedHom Γ₁.toRooted ⟨H, h₁⟩)
      (φ₂ : RootedHom Γ₂.toRooted ⟨H, h₂⟩) (v : {v // v ∈ G.vertices}) :
      valOf φG φ₁ φ₂ ⟨4 * v.1, (hmemA _).mpr (Or.inl ⟨v.1, v.2, rfl⟩)⟩ = φG v := by
    dsimp only [valOf]
    have h0 : (4 * v.1) % 4 = 0 := by omega
    simp only [h0, ↓reduceDIte]
    exact congrArg φG (Subtype.ext (by dsimp only; omega))
  have hval_1 {h₁ h₂ : W} (φG : Hom (toLoopedGraph G) H) (hxφ : φG ⟨x, hx⟩ = h₁)
      (φ₁ : RootedHom Γ₁.toRooted ⟨H, h₁⟩) (φ₂ : RootedHom Γ₂.toRooted ⟨H, h₂⟩)
      (i : Fin (Γ₁.size + 1)) : valOf φG φ₁ φ₂ ⟨map1 i.1, hmap1_mem i⟩ = φ₁ i := by
    dsimp only [valOf, map1]
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp only [Fin.val_zero, ↓reduceIte, show (4 * x) % 4 = 0 by omega, ↓reduceDIte]
      exact (congrArg φG (Subtype.ext (by dsimp only; omega))).trans (hxφ.trans φ₁.map_root.symm)
    · have h1 : (4 * (i.1 - 1) + 1) % 4 = 1 := by omega
      simp only [hi, ↓reduceIte, h1, ↓reduceDIte]
      exact congrArg φ₁ (Fin.ext (by dsimp only; omega))
  have hval_2 {h₁ h₂ : W} (φG : Hom (toLoopedGraph G) H) (hyφ : φG ⟨y, hy⟩ = h₂)
      (φ₁ : RootedHom Γ₁.toRooted ⟨H, h₁⟩) (φ₂ : RootedHom Γ₂.toRooted ⟨H, h₂⟩)
      (i : Fin (Γ₂.size + 1)) : valOf φG φ₁ φ₂ ⟨map2 i.1, hmap2_mem i⟩ = φ₂ i := by
    dsimp only [valOf, map2]
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp only [Fin.val_zero, ↓reduceIte, show (4 * y) % 4 = 0 by omega, ↓reduceDIte]
      exact (congrArg φG (Subtype.ext (by dsimp only; omega))).trans (hyφ.trans φ₂.map_root.symm)
    · simp only [hi, ↓reduceIte, show (4 * (i.1 - 1) + 2) % 4 ≠ 0 by omega,
        show (4 * (i.1 - 1) + 2) % 4 ≠ 1 by omega, ↓reduceDIte]
      exact congrArg φ₂ (Fin.ext (by dsimp only; omega))
  let eHom : Hom (toLoopedGraph A) H ≃
      Σ p : W × W,
        {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = p.1 ∧ φ ⟨y, hy⟩ = p.2} ×
        RootedHom Γ₁.toRooted ⟨H, p.1⟩ × RootedHom Γ₂.toRooted ⟨H, p.2⟩ :=
    { toFun := fun ψ =>
        let h₁ := ψ ⟨4 * x, (hmemA _).mpr (Or.inl ⟨x, hx, rfl⟩)⟩
        let h₂ := ψ ⟨4 * y, (hmemA _).mpr (Or.inl ⟨y, hy, rfl⟩)⟩
        ⟨(h₁, h₂),
          (⟨{ toFun := fun v => ψ ⟨4 * v.1, (hmemA _).mpr (Or.inl ⟨v.1, v.2, rfl⟩)⟩
              map_adj' := fun {u v} huv => ψ.map_adj (by
                rcases huv with h | h
                · exact Or.inl ((hmemE _ _).mpr (Or.inl ⟨u.1, v.1, h, rfl, rfl⟩))
                · exact Or.inr ((hmemE _ _).mpr (Or.inl ⟨v.1, u.1, h, rfl, rfl⟩))) },
            ⟨rfl, rfl⟩⟩,
           { toHom :=
               { toFun := fun i => ψ ⟨map1 i.1, hmap1_mem i⟩
                 map_adj' := fun {i j} hij => ψ.map_adj
                   (Or.inl ((hmemE _ _).mpr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)))) }
             map_root' := by
               change ψ ⟨map1 0, hmap1_mem 0⟩ = h₁
               simp only [map1, ↓reduceIte, h₁] },
           { toHom :=
               { toFun := fun i => ψ ⟨map2 i.1, hmap2_mem i⟩
                 map_adj' := fun {i j} hij => ψ.map_adj
                   (Or.inl ((hmemE _ _).mpr (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩)))) }
             map_root' := by
               change ψ ⟨map2 0, hmap2_mem 0⟩ = h₂
               simp only [map2, ↓reduceIte, h₂] })⟩
      invFun := fun ⟨⟨h₁, h₂⟩, ⟨⟨φG, hxφ, hyφ⟩, φ₁, φ₂⟩⟩ =>
        have hedge_dir : ∀ {a b : {z // z ∈ A.vertices}}, (a.1, b.1) ∈ A.edges →
            H.Adj (valOf φG φ₁ φ₂ a) (valOf φG φ₁ φ₂ b) := by
          intro a b hab
          rw [hmemE] at hab
          rcases hab with ⟨u, v, huv, hau, hbv⟩ | ⟨i, j, hij, hai, hbj⟩ | ⟨i, j, hij, hai, hbj⟩
          · have hu : u ∈ G.vertices := by
              rcases (hmemA a.1).mp a.2 with ⟨w, hw, h⟩ | ⟨j, _, h⟩ | ⟨k, _, h⟩ <;>
                rw [hau] at h <;> [exact (show u = w by omega) ▸ hw; omega; omega]
            have hv : v ∈ G.vertices := by
              rcases (hmemA b.1).mp b.2 with ⟨w, hw, h⟩ | ⟨j, _, h⟩ | ⟨k, _, h⟩ <;>
                rw [hbv] at h <;> [exact (show v = w by omega) ▸ hw; omega; omega]
            have ha' : a = ⟨4 * u, (hmemA _).mpr (Or.inl ⟨u, hu, rfl⟩)⟩ := Subtype.ext hau
            have hb' : b = ⟨4 * v, (hmemA _).mpr (Or.inl ⟨v, hv, rfl⟩)⟩ := Subtype.ext hbv
            rw [ha', hb', hval_G φG φ₁ φ₂ ⟨u, hu⟩, hval_G φG φ₁ φ₂ ⟨v, hv⟩]
            exact φG.map_adj (Or.inl huv)
          · have ha' : a = ⟨map1 i.1, hmap1_mem i⟩ := Subtype.ext hai
            have hb' : b = ⟨map1 j.1, hmap1_mem j⟩ := Subtype.ext hbj
            rw [ha', hb', hval_1 φG hxφ, hval_1 φG hxφ]
            exact φ₁.map_adj hij
          · have ha' : a = ⟨map2 i.1, hmap2_mem i⟩ := Subtype.ext hai
            have hb' : b = ⟨map2 j.1, hmap2_mem j⟩ := Subtype.ext hbj
            rw [ha', hb', hval_2 φG hyφ, hval_2 φG hyφ]
            exact φ₂.map_adj hij
        { toFun := valOf φG φ₁ φ₂
          map_adj' := fun {a b} hab => by
            rcases hab with h | h
            · exact hedge_dir h
            · exact H.symm (hedge_dir h) }
      left_inv := fun ψ => by
        refine Hom.ext fun ⟨z, hz⟩ => ?_
        dsimp only
        change valOf _ _ _ ⟨z, hz⟩ = ψ ⟨z, hz⟩
        dsimp only [valOf]
        rcases (hmemA z).mp hz with ⟨v, hv, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
        · have h0 : (4 * v) % 4 = 0 := by omega
          simp only [h0, ↓reduceDIte]
          exact congrArg ψ (Subtype.ext (by dsimp only; omega))
        · have h1 : (4 * j + 1) % 4 = 1 := by omega
          simp only [h1, ↓reduceDIte]
          refine congrArg ψ (Subtype.ext ?_)
          dsimp only [map1]
          have hne0 : (4 * j + 1) / 4 + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          omega
        · simp only [show (4 * k + 2) % 4 ≠ 0 by omega, show (4 * k + 2) % 4 ≠ 1 by omega,
            ↓reduceDIte]
          refine congrArg ψ (Subtype.ext ?_)
          dsimp only [map2]
          have hne0 : (4 * k + 2) / 4 + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          omega
      right_inv := fun ⟨⟨h₁, h₂⟩, ⟨⟨φG, hxφ, hyφ⟩, φ₁, φ₂⟩⟩ => by
        dsimp only
        have hpair :
            (valOf φG φ₁ φ₂ ⟨4 * x, (hmemA _).mpr (Or.inl ⟨x, hx, rfl⟩)⟩,
             valOf φG φ₁ φ₂ ⟨4 * y, (hmemA _).mpr (Or.inl ⟨y, hy, rfl⟩)⟩) = (h₁, h₂) :=
          Prod.ext ((hval_G φG φ₁ φ₂ ⟨x, hx⟩).trans hxφ) ((hval_G φG φ₁ φ₂ ⟨y, hy⟩).trans hyφ)
        have hheq : ∀ {p₁ p₂ : W × W} (hp : p₁ = p₂)
            (a₁ : {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = p₁.1 ∧ φ ⟨y, hy⟩ = p₁.2} ×
              RootedHom Γ₁.toRooted ⟨H, p₁.1⟩ × RootedHom Γ₂.toRooted ⟨H, p₁.2⟩)
            (a₂ : {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = p₂.1 ∧ φ ⟨y, hy⟩ = p₂.2} ×
              RootedHom Γ₁.toRooted ⟨H, p₂.1⟩ × RootedHom Γ₂.toRooted ⟨H, p₂.2⟩),
            (∀ v, a₁.1.1 v = a₂.1.1 v) → (∀ i, a₁.2.1 i = a₂.2.1 i) →
            (∀ i, a₁.2.2 i = a₂.2.2 i) → HEq a₁ a₂ := by
          rintro p₁ _ rfl a₁ a₂ hG h1 h2
          exact heq_of_eq (Prod.ext (Subtype.ext (Hom.ext hG))
            (Prod.ext (RootedHom.ext h1) (RootedHom.ext h2)))
        exact Sigma.ext hpair (hheq hpair _ _
          (fun v => hval_G φG φ₁ φ₂ v)
          (fun i => hval_1 φG hxφ φ₁ φ₂ i)
          (fun i => hval_2 φG hyφ φ₁ φ₂ i)) }
  have : Fintype (Hom (toLoopedGraph A) H) := Fintype.ofFinite _
  have (p : W × W) : Finite (RootedHom Γ₁.toRooted ⟨H, p.1⟩) :=
    Finite.of_injective (fun f : RootedHom _ _ => (f : _ → W)) DFunLike.coe_injective
  have (p : W × W) : Finite (RootedHom Γ₂.toRooted ⟨H, p.2⟩) :=
    Finite.of_injective (fun f : RootedHom _ _ => (f : _ → W)) DFunLike.coe_injective
  have (p : W × W) : Fintype
      ({φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = p.1 ∧ φ ⟨y, hy⟩ = p.2} ×
        RootedHom Γ₁.toRooted ⟨H, p.1⟩ × RootedHom Γ₂.toRooted ⟨H, p.2⟩) :=
    Fintype.ofFinite _
  rw [sharpHColoring_eq, homCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_congr eHom,
    Fintype.card_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, ← rootedHomCount_eq_card,
    ← rootedHomCount_eq_card, Nat.mul_assoc]

/-- **Corollary 4.18 (truth-table form)**: for any finite involution-free graph `H` and orbits
`O₁, O₂` of `Aut(H)`, 2-vertex orbit-pinned `⊕H-Colouring` is polynomial-time truth-table
reducible to `⊕H-Colouring`. -/
theorem parityDoublePinnedHColoring_polyTimeTruthTableReducible
    {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (h₁ h₂ : W) :
    PolyTimeTruthTableReducible (encPair (encPair encGraph encNat) encNat) encGraph
      (ParityDoublePinnedHColoring H (MulAction.orbit (Aut H) h₁) (MulAction.orbit (Aut H) h₂))
      (ParityHColoring H) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨Γs, hΓs⟩ := (implementable_iff H _).mp (implementable_orbitIndicator H hH h₁)
  obtain ⟨Qs, hQs⟩ := (implementable_iff H _).mp (implementable_orbitIndicator H hH h₂)
  let pairs : List (FinGadget × FinGadget) := Γs.flatMap fun Γ => Qs.map fun Q => (Γ, Q)
  let r : (Cslib.Complexity.Graph × ℕ) × ℕ → ℕ := fun _ => pairs.length
  let q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ → Cslib.Complexity.Graph :=
    fun p =>
      ((pairs.map fun g => fun inst : (Cslib.Complexity.Graph × ℕ) × ℕ =>
          attachTwoGadgetsGraph g.1.size (finGadgetEdges g.1) g.2.size (finGadgetEdges g.2)
            inst.1.1 inst.1.2 inst.2).getD p.2 (fun inst => inst.1.1)) p.1
  let d : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List Bool → Bool := fun p =>
    p.1.1.1.vertices.any (fun v => decide (v = p.1.1.2)) &&
      p.1.1.1.vertices.any (fun v => decide (v = p.1.2)) &&
      decide ((p.2.countP fun b => b) % 2 = 1)
  have hr : ComputableInPolyTime r (encPair (encPair encGraph encNat) encNat) encUnary :=
    .const pairs.length
  have hq : ComputableInPolyTime q
      (encPair (encPair (encPair encGraph encNat) encNat) encUnary) encGraph := by
    refine computableInPolyTime_listSwitch _ _ ?_
      ((ComputableInPolyTime.fst encGraph encNat).comp (.fst _ _))
    intro f hf
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact computableInPolyTime_attachTwoGadgetsGraph
      g.1.size (finGadgetEdges g.1) g.2.size (finGadgetEdges g.2)
  have hd : ComputableInPolyTime d
      (encPair (encPair (encPair encGraph encNat) encNat) encBits) encBool := by
    have hm1 : ComputableInPolyTime
        (fun p : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List Bool =>
          p.1.1.1.vertices.any fun v => decide (v = p.1.1.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encBits) encBool := by fun_prop
    have hm2 : ComputableInPolyTime
        (fun p : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List Bool =>
          p.1.1.1.vertices.any fun v => decide (v = p.1.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encBits) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hm1 hm2)
      (computableInPolyTime_listXor.comp (.snd _ _))
  refine ⟨r, q, d, ⟨hr, hq, hd⟩, fun ⟨⟨G, x⟩, y⟩ => ?_⟩
  have heval (hx : x ∈ G.vertices) (hy : y ∈ G.vertices) :
      ((List.range pairs.length).map
        ((fun b => if b then (1 : ZMod 2) else 0) ∘
          fun i => decide (q (((G, x), y), i) ∈ ParityHColoring H))).sum =
      ((Nat.card {φ : Hom (toLoopedGraph G) H //
          φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₁ ∧
          φ ⟨y, hy⟩ ∈ MulAction.orbit (Aut H) h₂} : ℕ) : ZMod 2) := by
    have hlist :
        ((List.range pairs.length).map
          ((fun b => if b then (1 : ZMod 2) else 0) ∘
            fun i => decide (q (((G, x), y), i) ∈ ParityHColoring H))).sum =
        (pairs.map fun g =>
          (SharpHColoring H (attachTwoGadgetsGraph g.1.size (finGadgetEdges g.1)
            g.2.size (finGadgetEdges g.2) G x y) : ZMod 2)).sum := by
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi : i < pairs.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      have hqi : q (((G, x), y), i) =
          attachTwoGadgetsGraph pairs[i].1.size (finGadgetEdges pairs[i].1)
            pairs[i].2.size (finGadgetEdges pairs[i].2) G x y := by
        dsimp only [q]
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
      rw [hqi]
      simp only [decide_eq_true_eq, mem_parityHColoring_iff, Nat.odd_iff]
      let Gi := attachTwoGadgetsGraph pairs[i].1.size (finGadgetEdges pairs[i].1)
        pairs[i].2.size (finGadgetEdges pairs[i].2) G x y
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
    rw [hlist]
    let aMat (w₁ w₂ : W) : ZMod 2 :=
      (Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = w₁ ∧ φ ⟨y, hy⟩ = w₂} : ZMod 2)
    have hpair_val (g : FinGadget × FinGadget) :
        (SharpHColoring H (attachTwoGadgetsGraph g.1.size (finGadgetEdges g.1)
          g.2.size (finGadgetEdges g.2) G x y) : ZMod 2) =
        ∑ w₁ : W, ∑ w₂ : W,
          aMat w₁ w₂ * gadgetVec H g.1.toRooted w₁ * gadgetVec H g.2.toRooted w₂ := by
      rw [homCount_attachTwoGadgetsGraph H g.1 g.2 G hx hy]
      push_cast
      exact Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => by
        rw [gadgetVec_apply, gadgetVec_apply]
    have hsum_pairs :
        (pairs.map fun g =>
          (SharpHColoring H (attachTwoGadgetsGraph g.1.size (finGadgetEdges g.1)
            g.2.size (finGadgetEdges g.2) G x y) : ZMod 2)).sum =
        ∑ w₁ : W, ∑ w₂ : W, aMat w₁ w₂ * gadgetSumVec H Γs w₁ * gadgetSumVec H Qs w₂ := by
      suffices h : ∀ L₁ L₂ : List FinGadget,
          ((L₁.flatMap fun Γ => L₂.map fun Q => (Γ, Q)).map fun g =>
            (SharpHColoring H (attachTwoGadgetsGraph g.1.size (finGadgetEdges g.1)
              g.2.size (finGadgetEdges g.2) G x y) : ZMod 2)).sum =
          ∑ w₁ : W, ∑ w₂ : W, aMat w₁ w₂ * gadgetSumVec H L₁ w₁ * gadgetSumVec H L₂ w₂ from
        h Γs Qs
      intro L₁ L₂
      simp only [hpair_val]
      induction L₁ with
      | nil => simp
      | cons Γ rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, gadgetSumVec_cons,
          Pi.add_apply]
        rw [ih]
        have hinner :
            ((L₂.map fun Q => (Γ, Q)).map fun g =>
              ∑ w₁ : W, ∑ w₂ : W,
                aMat w₁ w₂ * gadgetVec H g.1.toRooted w₁ * gadgetVec H g.2.toRooted w₂).sum =
            ∑ w₁ : W, ∑ w₂ : W,
              aMat w₁ w₂ * gadgetVec H Γ.toRooted w₁ * gadgetSumVec H L₂ w₂ := by
          clear ih
          induction L₂ with
          | nil => simp
          | cons Q restQ ihQ =>
            simp only [List.map_cons, List.sum_cons, gadgetSumVec_cons, Pi.add_apply]
            rw [ihQ, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w₁ _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w₂ _ => by ring
        rw [hinner, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w₂ _ => by ring
    rw [hsum_pairs, hΓs, hQs]
    have hcount :
        Nat.card {φ : Hom (toLoopedGraph G) H //
            φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₁ ∧ φ ⟨y, hy⟩ ∈ MulAction.orbit (Aut H) h₂} =
        ∑ w₁ ∈ Finset.univ.filter (fun w : W => w ∈ MulAction.orbit (Aut H) h₁),
          ∑ w₂ ∈ Finset.univ.filter (fun w : W => w ∈ MulAction.orbit (Aut H) h₂),
            Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = w₁ ∧ φ ⟨y, hy⟩ = w₂} := by
      let S₁ := Finset.univ.filter (fun w : W => w ∈ MulAction.orbit (Aut H) h₁)
      let S₂ := Finset.univ.filter (fun w : W => w ∈ MulAction.orbit (Aut H) h₂)
      let e : {φ : Hom (toLoopedGraph G) H //
            φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₁ ∧ φ ⟨y, hy⟩ ∈ MulAction.orbit (Aut H) h₂} ≃
          Σ p : {w : W // w ∈ S₁} × {w : W // w ∈ S₂},
            {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = p.1.1 ∧ φ ⟨y, hy⟩ = p.2.1} :=
        { toFun := fun ⟨φ, hφ1, hφ2⟩ =>
            ⟨(⟨φ ⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ1⟩⟩,
              ⟨φ ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ2⟩⟩),
             ⟨φ, rfl, rfl⟩⟩
          invFun := fun ⟨⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩, ⟨φ, h1, h2⟩⟩ =>
            ⟨φ, h1.symm ▸ (Finset.mem_filter.mp hw₁).2, h2.symm ▸ (Finset.mem_filter.mp hw₂).2⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩, ⟨φ, h1, h2⟩⟩ => by
            cases h1; cases h2; rfl }
      have : Fintype {φ : Hom (toLoopedGraph G) H //
            φ ⟨x, hx⟩ ∈ MulAction.orbit (Aut H) h₁ ∧ φ ⟨y, hy⟩ ∈ MulAction.orbit (Aut H) h₂} :=
        Fintype.ofFinite _
      have (w₁ w₂ : W) : Fintype {φ : Hom (toLoopedGraph G) H //
            φ ⟨x, hx⟩ = w₁ ∧ φ ⟨y, hy⟩ = w₂} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma,
        Fintype.sum_prod_type]
      have hsub1 :
          (∑ x₁ : {w : W // w ∈ S₁}, ∑ y₁ : {w : W // w ∈ S₂},
            Fintype.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = x₁.1 ∧ φ ⟨y, hy⟩ = y₁.1}) =
          ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂,
            Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = w₁ ∧ φ ⟨y, hy⟩ = w₂} := by
        have hinner (x₁ : {w : W // w ∈ S₁}) :
            (∑ y₁ : {w : W // w ∈ S₂},
              Fintype.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = x₁.1 ∧ φ ⟨y, hy⟩ = y₁.1}) =
            ∑ w₂ ∈ S₂,
              Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = x₁.1 ∧ φ ⟨y, hy⟩ = w₂} := by
          rw [Finset.sum_congr rfl fun y₁ _ => (Nat.card_eq_fintype_card).symm]
          exact Finset.sum_coe_sort S₂
            (fun w₂ => Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = x₁.1 ∧ φ ⟨y, hy⟩ = w₂})
        rw [Finset.sum_congr rfl fun x₁ _ => hinner x₁]
        exact Finset.sum_coe_sort S₁ (fun w₁ => ∑ w₂ ∈ S₂,
          Nat.card {φ : Hom (toLoopedGraph G) H // φ ⟨x, hx⟩ = w₁ ∧ φ ⟨y, hy⟩ = w₂})
      exact hsub1
    rw [hcount, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    by_cases hw₁ : w₁ ∈ MulAction.orbit (Aut H) h₁
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw₁), Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases hw₂ : w₂ ∈ MulAction.orbit (Aut H) h₂ <;> simp [aMat, hw₁, hw₂]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw₁)]
      refine Finset.sum_eq_zero fun w₂ _ => ?_
      simp [hw₁]
  simp only [ParityDoublePinnedHColoring, Set.mem_ofPred_eq, d, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hy, hodd⟩
    refine ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, ?_⟩
    rw [countP_mod_two_eq_one_iff, truthTableAnswers_eq_map_range, List.map_map]
    simp only [Set.mem_preimage]
    dsimp only [r]
    rw [heval hx hy]
    have hmod1 := Nat.odd_iff.mp hodd
    have h2z : (2 : ZMod 2) = 0 := rfl
    rw [← Nat.mod_add_div (Nat.card _) 2, hmod1]
    push_cast; rw [h2z, zero_mul, add_zero]
  · rintro ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, hpar⟩
    refine ⟨hu, hv, ?_⟩
    rw [countP_mod_two_eq_one_iff, truthTableAnswers_eq_map_range, List.map_map] at hpar
    simp only [Set.mem_preimage] at hpar
    dsimp only [r] at hpar
    rw [heval hu hv] at hpar
    rw [Nat.odd_iff]
    have := congrArg ZMod.val hpar
    simpa [ZMod.val_natCast, ZMod.val_one] using this

/-- **Corollary 4.18**: for any finite involution-free graph `H` and orbits `O₁, O₂` of `Aut(H)`,
determining the parity of `H`-colourings of a graph `G` with distinguished vertices `x, y`
coloured from `O₁, O₂` respectively is polynomial-time Turing reducible to `⊕H-Colouring`. -/
theorem parityDoublePinnedHColoring_polyTimeTuringReducible
    {W : Type*} [Finite W]
    (H : LoopedGraph W) (hH : IsInvolutionFree H) (h₁ h₂ : W) :
    PolyTimeTuringReducible (encPair (encPair encGraph encNat) encNat) encGraph
      (ParityDoublePinnedHColoring H (MulAction.orbit (Aut H) h₁) (MulAction.orbit (Aut H) h₂))
      (ParityHColoring H) :=
  (parityDoublePinnedHColoring_polyTimeTruthTableReducible H hH h₁ h₂).polyTimeTuringReducible

end Papers.toc_v011a002
