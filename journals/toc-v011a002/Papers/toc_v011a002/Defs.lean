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

public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for Parity Graph Homomorphism (`toc-v011a002`)

This module defines the mathematical and complexity-theoretic objects studied in
John Faben and Mark Jerrum, *The Complexity of Parity Graph Homomorphism: An Initial Investigation*
(Theory of Computing, 2015, `doi:10.4086/toc.2015.v011a002`).

## Main definitions

* `LoopedGraph`: undirected graphs allowing self-loops and no multiple edges (Section 1).
* `LoopedGraph.Hom`, `LoopedGraph.homCount`, `LoopedGraph.injCount`: homomorphisms and counts
  (Definition 1.1).
* `LoopedGraph.Iso`, `LoopedGraph.Aut`, `LoopedGraph.IsInvolution`, `LoopedGraph.fixedSubgraph`:
  automorphisms, involutions, and fixed-point subgraphs (Definitions 3.1 and 3.2).
* `ReducesStep`, `ReducesStar`, `IsReducedForm`: reduction by order-`k` automorphisms
  (Definition 3.5).
* `RootedLoopedGraph`, `RootedHom`, `RootedIso`, `RootedAut`, `rootedHomCount`, `rootedInjCount`,
  `rootGlue`: rooted graphs, homomorphisms, and root identification (Definitions 4.1–4.3, 4.9).
* `SharpModP`, `SharpModPHard`, `SharpModPComplete`: the function classes `#_k P` and Turing
  completeness (Definitions 2.1–2.3).
* `ParityPTuringHard`, `ParityPTuringComplete`: language-view `⊕P`-completeness under
  polynomial-time Turing reductions.
* `SharpHColoring`, `SharpModHColoring`, `ParityHColoring`, `SharpIndSet`, `ParityIndSet`:
  counting and parity graph homomorphism and independent-set problems.
* `IsTrivialInvolutionFree`, `FabenJerrumConjecture`: the four trivial reduced graphs (List 5.1)
  and the general dichotomy conjecture.
-/

public section

namespace Papers.toc_v011a002

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Undirected graphs with loops allowed -/

/-- An undirected graph on vertex type `V`, allowing self-loops and forbidding multiple edges
(Section 1). -/
@[ext]
structure LoopedGraph (V : Type*) where
  /-- Symmetric adjacency relation on vertices (loops `Adj v v` are permitted). -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : ∀ {u v : V}, Adj u v → Adj v u

namespace LoopedGraph

universe u

variable {V W U : Type*}

/-- Symmetry of adjacency in a `LoopedGraph`. -/
theorem adj_symm (G : LoopedGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.symm h

/-- Adjacency is symmetric as an equivalence. -/
theorem adj_comm (G : LoopedGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨fun h => G.symm h, fun h => G.symm h⟩

/-- Embed a loopless `SimpleGraph` into `LoopedGraph`. -/
@[expose]
def ofSimpleGraph (G : SimpleGraph V) : LoopedGraph V where
  Adj := G.Adj
  symm := fun h => G.symm.symm _ _ h

@[simp]
theorem ofSimpleGraph_adj (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v :=
  Iff.rfl

/-- Predicate asserting that a `LoopedGraph` has no self-loops. -/
def IsLoopless (G : LoopedGraph V) : Prop :=
  ∀ v : V, ¬ G.Adj v v

theorem isLoopless_iff (G : LoopedGraph V) : G.IsLoopless ↔ ∀ v : V, ¬ G.Adj v v :=
  Iff.rfl

theorem isLoopless_ofSimpleGraph (G : SimpleGraph V) : (ofSimpleGraph G).IsLoopless :=
  fun v => G.loopless.irrefl v

/-- Convert a loopless `LoopedGraph` back into a `SimpleGraph`. -/
@[expose]
def toSimpleGraph (G : LoopedGraph V) (hG : G.IsLoopless) : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := by exact ⟨hG⟩

@[simp]
theorem toSimpleGraph_adj (G : LoopedGraph V) (hG : G.IsLoopless) (u v : V) :
    (G.toSimpleGraph hG).Adj u v ↔ G.Adj u v :=
  Iff.rfl

/-- The underlying simple graph obtained by deleting all self-loops. -/
@[expose]
def eraseLoops (G : LoopedGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem eraseLoops_adj (G : LoopedGraph V) (u v : V) :
    G.eraseLoops.Adj u v ↔ u ≠ v ∧ G.Adj u v :=
  Iff.rfl

/-- The subgraph of `G` induced on a subset `S` of vertices. -/
@[expose]
def induce (G : LoopedGraph V) (S : Set V) : LoopedGraph S where
  Adj u v := G.Adj u.1 v.1
  symm := fun h => G.symm h

@[simp]
theorem induce_adj (G : LoopedGraph V) (S : Set V) (u v : S) :
    (G.induce S).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

/-- The edge set (including self-loops) as unordered pairs in `Sym2 V`. -/
def edgeSet (G : LoopedGraph V) : Set (Sym2 V) :=
  {e | Sym2.lift ⟨G.Adj, fun _ _ => propext (G.adj_comm _ _)⟩ e}

theorem mem_edgeSet_iff (G : LoopedGraph V) {u v : V} :
    s(u, v) ∈ G.edgeSet ↔ G.Adj u v :=
  Iff.rfl

/-- Pullback of a `LoopedGraph` along a function. -/
@[expose]
def comap (f : V → W) (H : LoopedGraph W) : LoopedGraph V where
  Adj u v := H.Adj (f u) (f v)
  symm := fun h => H.symm h

@[simp]
theorem comap_adj (f : V → W) (H : LoopedGraph W) (u v : V) :
    (H.comap f).Adj u v ↔ H.Adj (f u) (f v) :=
  Iff.rfl

/-! ### Homomorphisms and isomorphisms (Definitions 1.1 and 3.1) -/

/-- A homomorphism from `G` to `H` is an adjacency-preserving map on vertices (Definition 1.1). -/
structure Hom (G : LoopedGraph V) (H : LoopedGraph W) where
  /-- The underlying map on vertices. -/
  toFun : V → W
  /-- Adjacency is preserved. -/
  map_adj' : ∀ {u v : V}, G.Adj u v → H.Adj (toFun u) (toFun v)

instance (G : LoopedGraph V) (H : LoopedGraph W) : FunLike (Hom G H) V W where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem Hom.ext {G : LoopedGraph V} {H : LoopedGraph W} {f g : Hom G H}
    (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

theorem Hom.map_adj {G : LoopedGraph V} {H : LoopedGraph W} (f : Hom G H)
    {u v : V} (h : G.Adj u v) : H.Adj (f u) (f v) :=
  f.map_adj' h

/-- Identity homomorphism. -/
@[expose]
def Hom.id (G : LoopedGraph V) : Hom G G where
  toFun := _root_.id
  map_adj' h := h

@[simp]
theorem Hom.id_apply (G : LoopedGraph V) (v : V) : Hom.id G v = v := rfl

/-- Composition of graph homomorphisms. -/
@[expose]
def Hom.comp {G : LoopedGraph V} {H : LoopedGraph W} {K : LoopedGraph U}
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toFun := g ∘ f
  map_adj' h := g.map_adj (f.map_adj h)

@[simp]
theorem Hom.comp_apply {G : LoopedGraph V} {H : LoopedGraph W} {K : LoopedGraph U}
    (g : Hom H K) (f : Hom G H) (v : V) : (g.comp f) v = g (f v) := rfl

theorem Hom.comp_assoc {T : Type*} {G : LoopedGraph V} {H : LoopedGraph W}
    {K : LoopedGraph U} {L : LoopedGraph T}
    (h : Hom K L) (g : Hom H K) (f : Hom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp]
theorem Hom.id_comp {G : LoopedGraph V} {H : LoopedGraph W} (f : Hom G H) :
    (Hom.id H).comp f = f := rfl

@[simp]
theorem Hom.comp_id {G : LoopedGraph V} {H : LoopedGraph W} (f : Hom G H) :
    f.comp (Hom.id G) = f := rfl

/-- Injective homomorphisms from `G` to `H`. -/
abbrev InjHom (G : LoopedGraph V) (H : LoopedGraph W) : Type _ :=
  {f : Hom G H // Function.Injective f}

/-- The number of homomorphisms from `G` to `H` (Definition 1.1). -/
noncomputable def homCount (G : LoopedGraph V) (H : LoopedGraph W) : ℕ :=
  Nat.card (Hom G H)

theorem homCount_eq_card (G : LoopedGraph V) (H : LoopedGraph W) :
    homCount G H = Nat.card (Hom G H) := by
  unfold homCount; rfl

/-- The number of injective homomorphisms from `G` to `H` (Section 3.2). -/
noncomputable def injCount (G : LoopedGraph V) (H : LoopedGraph W) : ℕ :=
  Nat.card (InjHom G H)

theorem injCount_eq_card (G : LoopedGraph V) (H : LoopedGraph W) :
    injCount G H = Nat.card (InjHom G H) := by
  unfold injCount; rfl

/-- An isomorphism between looped graphs is a bijection preserving and reflecting adjacency
(Definition 3.1). -/
structure Iso (G : LoopedGraph V) (H : LoopedGraph W) extends V ≃ W where
  /-- Adjacency is preserved and reflected. -/
  map_adj_iff' : ∀ {u v : V}, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v

instance (G : LoopedGraph V) (H : LoopedGraph W) : EquivLike (Iso G H) V W where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g
    congr
    exact Equiv.coe_fn_injective h

@[ext]
theorem Iso.ext {G : LoopedGraph V} {H : LoopedGraph W} {e₁ e₂ : Iso G H}
    (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext _ _ h

theorem Iso.map_adj_iff {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H)
    {u v : V} : H.Adj (e u) (e v) ↔ G.Adj u v :=
  e.map_adj_iff'

/-- View an isomorphism as a homomorphism. -/
@[expose]
def Iso.toHom {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) : Hom G H where
  toFun := e
  map_adj' h := e.map_adj_iff.mpr h

@[simp]
theorem Iso.toHom_apply {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) (v : V) :
    e.toHom v = e v := rfl

/-- Reflexive isomorphism. -/
@[expose]
def Iso.refl (G : LoopedGraph V) : Iso G G where
  toEquiv := Equiv.refl V
  map_adj_iff' := Iff.rfl

@[simp]
theorem Iso.refl_apply (G : LoopedGraph V) (v : V) : Iso.refl G v = v := rfl

/-- Inverse isomorphism. -/
@[expose]
def Iso.symm {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) : Iso H G where
  toEquiv := e.toEquiv.symm
  map_adj_iff' {u v} := by
    have h := e.map_adj_iff (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
    have hu : e (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
    have hv : e (e.toEquiv.symm v) = v := e.toEquiv.apply_symm_apply v
    change G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v
    rw [← h, hu, hv]

@[simp]
theorem Iso.symm_apply_apply {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) (v : V) :
    e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

@[simp]
theorem Iso.apply_symm_apply {G : LoopedGraph V} {H : LoopedGraph W} (e : Iso G H) (w : W) :
    e (e.symm w) = w :=
  e.toEquiv.apply_symm_apply w

/-- Composition (transitivity) of isomorphisms. -/
@[expose]
def Iso.trans {G : LoopedGraph V} {H : LoopedGraph W} {K : LoopedGraph U}
    (e₁ : Iso G H) (e₂ : Iso H K) : Iso G K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff' := by
    intro u v
    exact e₂.map_adj_iff.trans e₁.map_adj_iff

@[simp]
theorem Iso.trans_apply {G : LoopedGraph V} {H : LoopedGraph W} {K : LoopedGraph U}
    (e₁ : Iso G H) (e₂ : Iso H K) (v : V) : (e₁.trans e₂) v = e₂ (e₁ v) := rfl

/-- Transfer a `SimpleGraph.Iso` to a `LoopedGraph.Iso` on `ofSimpleGraph`. -/
@[expose]
def Iso.ofSimpleGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Iso (ofSimpleGraph G) (ofSimpleGraph H) where
  toEquiv := e.toEquiv
  map_adj_iff' := e.map_rel_iff'

@[simp]
theorem Iso.ofSimpleGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    Iso.ofSimpleGraphIso e v = e v := rfl

/-- Convert a `LoopedGraph.Iso` between `ofSimpleGraph`s back to a `SimpleGraph.Iso`. -/
@[expose]
def Iso.toSimpleGraphIso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : Iso (ofSimpleGraph G) (ofSimpleGraph H)) : G ≃g H where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_adj_iff'

@[simp]
theorem Iso.toSimpleGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : Iso (ofSimpleGraph G) (ofSimpleGraph H)) (v : V) :
    e.toSimpleGraphIso v = e v := rfl

/-- Automorphism group of a looped graph (Definition 3.1). -/
abbrev Aut (G : LoopedGraph V) : Type _ := Iso G G

instance instGroupAut (G : LoopedGraph V) : Group (Aut G) where
  one := Iso.refl G
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x

@[simp]
theorem Aut.one_apply {G : LoopedGraph V} (v : V) : (1 : Aut G) v = v := rfl

@[simp]
theorem Aut.mul_apply {G : LoopedGraph V} (f g : Aut G) (v : V) : (f * g) v = f (g v) := rfl

@[simp]
theorem Aut.inv_apply {G : LoopedGraph V} (f : Aut G) (v : V) : (f⁻¹ : Aut G) v = f.symm v := rfl

/-- Equivalence between `G ≃g G` and `Aut (ofSimpleGraph G)`. -/
def autOfSimpleGraphEquiv (G : SimpleGraph V) : (G ≃g G) ≃ Aut (ofSimpleGraph G) where
  toFun := Iso.ofSimpleGraphIso
  invFun := Iso.toSimpleGraphIso
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

/-- The canonical action of `Aut G` on the vertex set `V`. -/
instance instMulActionAut (G : LoopedGraph V) : MulAction (Aut G) V where
  smul σ v := σ v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem Aut.smul_eq {G : LoopedGraph V} (σ : Aut G) (v : V) : σ • v = σ v := rfl

/-- A homomorphism type between finite looped graphs is finite. -/
instance instFiniteHom [Finite V] [Finite W] (G : LoopedGraph V) (H : LoopedGraph W) :
    Finite (Hom G H) :=
  Finite.of_injective (fun f : Hom G H => (f : V → W)) DFunLike.coe_injective

/-- The automorphism group of a finite looped graph is finite. -/
instance instFiniteAut [Finite V] (G : LoopedGraph V) : Finite (Aut G) :=
  Finite.of_injective (fun f : Aut G => (f : V → V)) DFunLike.coe_injective

/-- An involution of `G` is an automorphism of order 2, i.e., `σ ≠ 1` and `σ * σ = 1`
(Definition 3.1). -/
def IsInvolution {G : LoopedGraph V} (σ : Aut G) : Prop :=
  σ ≠ 1 ∧ σ * σ = 1

theorem isInvolution_iff {G : LoopedGraph V} (σ : Aut G) :
    IsInvolution σ ↔ σ ≠ 1 ∧ σ * σ = 1 :=
  Iff.rfl

theorem isInvolution_iff_orderOf_eq_two {G : LoopedGraph V} (σ : Aut G) :
    IsInvolution σ ↔ orderOf σ = 2 := by
  constructor
  · rintro ⟨hne, hsq⟩
    have hpow : σ ^ 2 = 1 := by simpa [sq] using hsq
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    have hne1 : orderOf σ ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
    have hpos : 0 < orderOf σ :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hpow⟩).orderOf_pos
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro h
    refine ⟨fun h1 => by rw [h1, orderOf_one] at h; omega, ?_⟩
    have hp := pow_orderOf_eq_one σ
    rw [h, sq] at hp
    exact hp

/-- A graph is reduced with respect to order `k` if it has no automorphism of order `k`
(Definition 3.5). -/
def IsReducedForm (k : ℕ) (H : LoopedGraph V) : Prop :=
  ∀ σ : Aut H, orderOf σ ≠ k

theorem isReducedForm_iff (k : ℕ) (H : LoopedGraph V) :
    IsReducedForm k H ↔ ∀ σ : Aut H, orderOf σ ≠ k :=
  Iff.rfl

/-- A graph is involution-free if it has no automorphism of order 2. -/
def IsInvolutionFree (H : LoopedGraph V) : Prop :=
  ∀ σ : Aut H, ¬ IsInvolution σ

theorem isInvolutionFree_iff (H : LoopedGraph V) :
    IsInvolutionFree H ↔ ∀ σ : Aut H, ¬ IsInvolution σ :=
  Iff.rfl

theorem isInvolutionFree_iff_isReducedForm_two (H : LoopedGraph V) :
    IsInvolutionFree H ↔ IsReducedForm 2 H := by
  simp only [IsInvolutionFree, IsReducedForm, isInvolution_iff_orderOf_eq_two]

/-- The subgraph `H^σ` induced by the fixed points of an automorphism `σ` (Definition 3.2). -/
@[expose]
def fixedSubgraph (H : LoopedGraph V) (σ : Aut H) : LoopedGraph {v : V // σ v = v} :=
  H.induce {v : V | σ v = v}

@[simp]
theorem fixedSubgraph_adj (H : LoopedGraph V) (σ : Aut H) (u v : {v : V // σ v = v}) :
    (H.fixedSubgraph σ).Adj u v ↔ H.Adj u.1 v.1 :=
  Iff.rfl

/-- One step `H →_k K` of the automorphism reduction system (Definition 3.5). -/
def ReducesStep (k : ℕ) {V W : Type*} (H : LoopedGraph V) (K : LoopedGraph W) : Prop :=
  ∃ σ : Aut H, orderOf σ = k ∧ Nonempty (Iso (H.fixedSubgraph σ) K)

/-- Reflexive-transitive closure `H →_k^* K` of the automorphism reduction system up to isomorphism
(Definition 3.5). -/
inductive ReducesStar (k : ℕ) : ∀ {V W : Type u}, LoopedGraph V → LoopedGraph W → Prop
  | iso {V W : Type u} {H : LoopedGraph V} {K : LoopedGraph W} (e : Iso H K) :
      ReducesStar k H K
  | step {V W U : Type u} {H : LoopedGraph V} {K : LoopedGraph W} {L : LoopedGraph U}
      (σ : Aut H) (hσ : orderOf σ = k) (e : Iso (H.fixedSubgraph σ) K)
      (hKL : ReducesStar k K L) :
      ReducesStar k H L

theorem ReducesStar.refl {k : ℕ} {V : Type u} (H : LoopedGraph V) : ReducesStar k H H :=
  ReducesStar.iso (Iso.refl H)

theorem ReducesStar.trans {k : ℕ} {V W U : Type u}
    {H : LoopedGraph V} {K : LoopedGraph W} {L : LoopedGraph U}
    (hHK : ReducesStar k H K) (hKL : ReducesStar k K L) : ReducesStar k H L := by
  induction hHK with
  | iso e =>
    cases hKL with
    | iso e₂ => exact ReducesStar.iso (e.trans e₂)
    | step σ hσ e₂ hrest =>
      let σ' : Aut _ := (e.trans σ).trans e.symm
      have hconj : orderOf σ' = k := by
        have hm : ∀ n : ℕ, (σ' ^ n : Aut _) = (e.trans (σ ^ n)).trans e.symm := by
          intro n
          induction n with
          | zero =>
            ext x
            change x = e.symm (e x)
            exact (e.toEquiv.symm_apply_apply x).symm
          | succ n ih =>
            rw [pow_succ, pow_succ]
            ext x
            change (σ' ^ n) (σ' x) = e.symm ((σ ^ n) (σ (e x)))
            rw [ih]
            simp [σ']
        have hpow : ∀ n : ℕ, σ' ^ n = 1 ↔ σ ^ n = 1 := by
          intro n
          rw [hm n]
          constructor
          · intro h1
            ext y
            have hx := DFunLike.congr_fun h1 (e.symm y)
            simp only [Iso.trans_apply, Iso.apply_symm_apply, Aut.one_apply] at hx
            exact e.symm.injective hx
          · intro h1
            ext x
            simp only [Iso.trans_apply, h1, Aut.one_apply, Iso.symm_apply_apply]
        have hdvd1 : orderOf σ' ∣ orderOf σ :=
          orderOf_dvd_of_pow_eq_one ((hpow _).mpr (pow_orderOf_eq_one σ))
        have hdvd2 : orderOf σ ∣ orderOf σ' :=
          orderOf_dvd_of_pow_eq_one ((hpow _).mp (pow_orderOf_eq_one σ'))
        rw [Nat.dvd_antisymm hdvd1 hdvd2, hσ]
      let efix : Iso (fixedSubgraph _ σ') (fixedSubgraph _ σ) :=
        { toEquiv :=
            { toFun := fun ⟨x, hx⟩ => ⟨e x, by
                have := congrArg e hx
                simpa [σ'] using this⟩
              invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by
                have := congrArg e.symm hy
                simpa [σ'] using this⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (e.toEquiv.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (e.toEquiv.apply_symm_apply y) }
          map_adj_iff' := fun {u v} => e.map_adj_iff }
      exact ReducesStar.step σ' hconj (efix.trans e₂) hrest
  | step σ hσ e _ ih =>
    exact ReducesStar.step σ hσ e (ih hKL)

/-- The `homCount` is invariant under isomorphism in both arguments. -/
theorem homCount_congr {V' W' : Type*} {G : LoopedGraph V} {G' : LoopedGraph V'}
    {H : LoopedGraph W} {H' : LoopedGraph W'} (eG : Iso G G') (eH : Iso H H') :
    homCount G H = homCount G' H' := by
  refine Nat.card_congr
    { toFun := fun f => (eH.toHom.comp f).comp eG.symm.toHom
      invFun := fun g => (eH.symm.toHom.comp g).comp eG.toHom
      left_inv := fun f => by ext v; simp
      right_inv := fun g => by ext v; simp }

/-- The `injCount` is invariant under isomorphism in both arguments. -/
theorem injCount_congr {V' W' : Type*} {G : LoopedGraph V} {G' : LoopedGraph V'}
    {H : LoopedGraph W} {H' : LoopedGraph W'} (eG : Iso G G') (eH : Iso H H') :
    injCount G H = injCount G' H' := by
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ => ⟨(eH.toHom.comp f).comp eG.symm.toHom,
        eH.injective.comp (hf.comp eG.symm.injective)⟩
      invFun := fun ⟨g, hg⟩ => ⟨(eH.symm.toHom.comp g).comp eG.toHom,
        eH.symm.injective.comp (hg.comp eG.injective)⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (by ext v; simp)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (by ext v; simp) }

/-- Two finite graphs have the same mod-`p` Lovász vector if they have the same homomorphism counts
modulo `p` from every finite graph (Definition 3.9). -/
def SameModPLovaszVector (p : ℕ) (H : LoopedGraph V) (H' : LoopedGraph W) : Prop :=
  ∀ (n : ℕ) (G : LoopedGraph (Fin n)), homCount G H ≡ homCount G H' [MOD p]

theorem sameModPLovaszVector_iff (p : ℕ) (H : LoopedGraph V) (H' : LoopedGraph W) :
    SameModPLovaszVector p H H' ↔
      ∀ (n : ℕ) (G : LoopedGraph (Fin n)), homCount G H ≡ homCount G H' [MOD p] :=
  Iff.rfl

/-! ### Rooted graphs (Section 4) -/

/-- A rooted looped graph `(G, root)` (Definition 4.1). -/
@[ext]
structure RootedLoopedGraph (V : Type*) where
  /-- The underlying looped graph. -/
  graph : LoopedGraph V
  /-- The distinguished root vertex. -/
  root : V

/-- A homomorphism between rooted graphs maps the root to the root (Definition 4.2). -/
structure RootedHom (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) where
  /-- The underlying graph homomorphism. -/
  toHom : Hom G.graph H.graph
  /-- Preservation of the root vertex. -/
  map_root' : toHom G.root = H.root

instance (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) : FunLike (RootedHom G H) V W where
  coe f := f.toHom
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

@[ext]
theorem RootedHom.ext {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    {f g : RootedHom G H} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext _ _ h

theorem RootedHom.map_adj {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (f : RootedHom G H) {u v : V} (h : G.graph.Adj u v) : H.graph.Adj (f u) (f v) :=
  f.toHom.map_adj h

theorem RootedHom.map_root {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (f : RootedHom G H) : f G.root = H.root :=
  f.map_root'

/-- Injective rooted homomorphisms. -/
abbrev RootedInjHom (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) : Type _ :=
  {f : RootedHom G H // Function.Injective f}

/-- Number of rooted homomorphisms `hom*((G, g), (H, h))` (Definition 4.3). -/
noncomputable def rootedHomCount (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) : ℕ :=
  Nat.card (RootedHom G H)

theorem rootedHomCount_eq_card (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) :
    rootedHomCount G H = Nat.card (RootedHom G H) := by
  unfold rootedHomCount; rfl

/-- Number of injective rooted homomorphisms `inj*((G, g), (H, h))` (Definition 4.3). -/
noncomputable def rootedInjCount (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) : ℕ :=
  Nat.card (RootedInjHom G H)

theorem rootedInjCount_eq_card (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) :
    rootedInjCount G H = Nat.card (RootedInjHom G H) := by
  unfold rootedInjCount; rfl

/-- An isomorphism between rooted graphs (Definition 4.2). -/
structure RootedIso (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) where
  /-- The underlying graph isomorphism. -/
  toIso : Iso G.graph H.graph
  /-- Preservation of the root vertex. -/
  map_root' : toIso G.root = H.root

instance (G : RootedLoopedGraph V) (H : RootedLoopedGraph W) : EquivLike (RootedIso G H) V W where
  coe f := f.toIso
  inv f := f.toIso.toEquiv.symm
  left_inv f := f.toIso.toEquiv.left_inv
  right_inv f := f.toIso.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

@[ext]
theorem RootedIso.ext {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    {e₁ e₂ : RootedIso G H} (h : ∀ v, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext _ _ h

theorem RootedIso.map_root {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (e : RootedIso G H) : e G.root = H.root :=
  e.map_root'

theorem RootedIso.map_adj_iff {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (e : RootedIso G H) {u v : V} : H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v :=
  e.toIso.map_adj_iff

/-- Reflexive rooted isomorphism. -/
@[expose]
def RootedIso.refl (G : RootedLoopedGraph V) : RootedIso G G where
  toIso := Iso.refl G.graph
  map_root' := rfl

@[simp]
theorem RootedIso.refl_apply (G : RootedLoopedGraph V) (v : V) : RootedIso.refl G v = v := rfl

/-- Inverse rooted isomorphism. -/
@[expose]
def RootedIso.symm {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (e : RootedIso G H) : RootedIso H G where
  toIso := e.toIso.symm
  map_root' := by
    have h : e.toIso G.root = H.root := e.map_root'
    have h2 := congrArg e.toIso.symm h
    simpa only [Iso.symm_apply_apply] using h2.symm

@[simp]
theorem RootedIso.symm_apply_apply {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (e : RootedIso G H) (v : V) : e.symm (e v) = v :=
  e.toIso.symm_apply_apply v

@[simp]
theorem RootedIso.apply_symm_apply {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    (e : RootedIso G H) (w : W) : e (e.symm w) = w :=
  e.toIso.apply_symm_apply w

/-- Composition of rooted isomorphisms. -/
@[expose]
def RootedIso.trans {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    {K : RootedLoopedGraph U} (e₁ : RootedIso G H) (e₂ : RootedIso H K) : RootedIso G K where
  toIso := e₁.toIso.trans e₂.toIso
  map_root' := by
    change e₂ (e₁ G.root) = K.root
    rw [e₁.map_root, e₂.map_root]

@[simp]
theorem RootedIso.trans_apply {G : RootedLoopedGraph V} {H : RootedLoopedGraph W}
    {K : RootedLoopedGraph U} (e₁ : RootedIso G H) (e₂ : RootedIso H K) (v : V) :
    (e₁.trans e₂) v = e₂ (e₁ v) := rfl

/-- Automorphism group of a rooted graph (Definition 4.2). -/
abbrev RootedAut (G : RootedLoopedGraph V) : Type _ := RootedIso G G

instance instGroupRootedAut (G : RootedLoopedGraph V) : Group (RootedAut G) where
  one := RootedIso.refl G
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x

/-- Forgetful group homomorphism from `RootedAut G` to `Aut G.graph`. -/
def RootedAut.toAutHom (G : RootedLoopedGraph V) : RootedAut G →* Aut G.graph where
  toFun σ := σ.toIso
  map_one' := rfl
  map_mul' _ _ := rfl

theorem RootedAut.toAutHom_injective (G : RootedLoopedGraph V) :
    Function.Injective (RootedAut.toAutHom G) :=
  fun _ _ h => RootedIso.ext (fun v => DFunLike.congr_fun h v)

/-- Two rooted graphs have the same mod-`p` rooted Lovász vector (Definition 4.4). -/
def SameRootedModPLovaszVector (p : ℕ) (H : RootedLoopedGraph V) (H' : RootedLoopedGraph W) :
    Prop :=
  ∀ (n : ℕ) (G : RootedLoopedGraph (Fin (n + 1))), rootedHomCount G H ≡ rootedHomCount G H' [MOD p]

theorem sameRootedModPLovaszVector_iff (p : ℕ) (H : RootedLoopedGraph V)
    (H' : RootedLoopedGraph W) :
    SameRootedModPLovaszVector p H H' ↔
      ∀ (n : ℕ) (G : RootedLoopedGraph (Fin (n + 1))),
        rootedHomCount G H ≡ rootedHomCount G H' [MOD p] :=
  Iff.rfl

/-- Vertex type for gluing two rooted graphs at their roots (Definition 4.9):
`none` is the identified root, `some (Sum.inl u)` are non-root vertices of `Γ`, and
`some (Sum.inr w)` are non-root vertices of `Q`. -/
abbrev RootGlueVertex (Γ : RootedLoopedGraph V) (Q : RootedLoopedGraph W) : Type _ :=
  Option ({u : V // u ≠ Γ.root} ⊕ {w : W // w ≠ Q.root})

/-- Gluing two rooted graphs `Γ` and `Q` by identifying their roots (`Γ · Q`, Definition 4.9). -/
@[expose]
def rootGlue (Γ : RootedLoopedGraph V) (Q : RootedLoopedGraph W) :
    RootedLoopedGraph (RootGlueVertex Γ Q) where
  root := none
  graph :=
    { Adj := fun x y => match x, y with
        | none, none => Γ.graph.Adj Γ.root Γ.root ∨ Q.graph.Adj Q.root Q.root
        | none, some (Sum.inl u) => Γ.graph.Adj Γ.root u.1
        | some (Sum.inl u), none => Γ.graph.Adj u.1 Γ.root
        | none, some (Sum.inr w) => Q.graph.Adj Q.root w.1
        | some (Sum.inr w), none => Q.graph.Adj w.1 Q.root
        | some (Sum.inl u₁), some (Sum.inl u₂) => Γ.graph.Adj u₁.1 u₂.1
        | some (Sum.inr w₁), some (Sum.inr w₂) => Q.graph.Adj w₁.1 w₂.1
        | some (Sum.inl _), some (Sum.inr _) => False
        | some (Sum.inr _), some (Sum.inl _) => False
      symm := by
        intro x y h
        rcases x with _ | (u | w) <;> rcases y with _ | (u' | w')
        · exact h
        · exact Γ.graph.symm h
        · exact Q.graph.symm h
        · exact Γ.graph.symm h
        · exact Γ.graph.symm h
        · exact h
        · exact Q.graph.symm h
        · exact h
        · exact Q.graph.symm h }

/-! ### Four trivial involution-free graphs (List 5.1) -/

/-- The null graph on `Empty` (0 vertices). -/
@[expose]
def nullGraph : LoopedGraph Empty where
  Adj e := Empty.elim e
  symm := fun {u} => Empty.elim u

/-- The graph on one vertex with no loop. -/
@[expose]
def singleLoopless : LoopedGraph Unit where
  Adj _ _ := False
  symm := fun h => h

/-- The graph on one vertex with a loop. -/
@[expose]
def singleLooped : LoopedGraph Unit where
  Adj _ _ := True
  symm := fun h => h

/-- The graph on two disconnected vertices, `true` with a loop and `false` without. -/
@[expose]
def twoLoopedLoopless : LoopedGraph Bool where
  Adj a b := a = true ∧ b = true
  symm := fun h => ⟨h.2, h.1⟩

/-- A graph belongs to List 5.1 if it is isomorphic to one of the four trivial involution-free
graphs: the null graph, the single unlooped vertex, the single looped vertex, or the two-vertex
disconnected graph with one loop and one non-loop. -/
def IsTrivialInvolutionFree (H : LoopedGraph V) : Prop :=
  Nonempty (Iso H nullGraph) ∨ Nonempty (Iso H singleLoopless) ∨
    Nonempty (Iso H singleLooped) ∨ Nonempty (Iso H twoLoopedLoopless)

theorem isTrivialInvolutionFree_iff (H : LoopedGraph V) :
    H.IsTrivialInvolutionFree ↔
      Nonempty (Iso H nullGraph) ∨ Nonempty (Iso H singleLoopless) ∨
        Nonempty (Iso H singleLooped) ∨ Nonempty (Iso H twoLoopedLoopless) :=
  Iff.rfl

end LoopedGraph

/-! ### Encoded graphs with loops and complexity classes (Sections 1 and 2) -/

/-- Interpret an encoded `Cslib.Complexity.Graph` as a `LoopedGraph` on its declared vertices,
preserving self-loops `(u, u) ∈ G.edges`. -/
@[expose]
def toLoopedGraph (G : Cslib.Complexity.Graph) : LoopedGraph {v // v ∈ G.vertices} where
  Adj u v := (u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges
  symm := fun h => h.symm

/-- Executable adjacency test on an encoded graph allowing self-loops. -/
def loopedAdjBool (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  G.edges.any (fun e => decide (e = (u, v))) || G.edges.any (fun e => decide (e = (v, u)))

@[simp]
theorem loopedAdjBool_eq_true_iff (G : Cslib.Complexity.Graph) (u v : ℕ) :
    loopedAdjBool G u v = true ↔ (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges := by
  simp [loopedAdjBool]

@[simp]
theorem loopedAdjBool_eq_false_iff (G : Cslib.Complexity.Graph) (u v : ℕ) :
    loopedAdjBool G u v = false ↔ ¬((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) := by
  rw [← Bool.not_eq_true, ← loopedAdjBool_eq_true_iff, Bool.not_eq_true]

theorem toLoopedGraph_adj_iff (G : Cslib.Complexity.Graph) (u v : {x // x ∈ G.vertices}) :
    (toLoopedGraph G).Adj u v ↔ loopedAdjBool G u.1 v.1 = true :=
  (loopedAdjBool_eq_true_iff G u.1 v.1).symm

/-- Testing looped adjacency in an encoded graph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_loopedAdjBool :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      loopedAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold loopedAdjBool
  fun_prop

/-- Compositional polynomial-time certificate for `loopedAdjBool`. -/
@[fun_prop]
theorem computableInPolyTime_loopedAdjBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun c => loopedAdjBool (G c) (u c) (v c)) enc encBool :=
  computableInPolyTime_loopedAdjBool.comp ((hG.prod hu).prod hv)

/-- Looped adjacency indexed by positions in `G.distinctVertices`. -/
def loopedAdjIndex (G : Cslib.Complexity.Graph) (i j : ℕ) : Bool :=
  loopedAdjBool G (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)

theorem toLoopedGraph_adj_vertexEquiv (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    (toLoopedGraph G).Adj (G.vertexEquiv i) (G.vertexEquiv j) ↔ loopedAdjIndex G i j = true := by
  rw [toLoopedGraph_adj_iff, loopedAdjIndex, Cslib.Complexity.Graph.vertexEquiv_apply,
    Cslib.Complexity.Graph.vertexEquiv_apply]

/-- Polynomial-time certificate for `loopedAdjIndex`. -/
@[fun_prop]
theorem computableInPolyTime_loopedAdjIndex {γ : Type} {input : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {i j : γ → ℕ}
    (hG : ComputableInPolyTime G input encGraph)
    (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => loopedAdjIndex (G x) (i x) (j x)) input encBool := by
  unfold loopedAdjIndex
  fun_prop

/-- Total polynomial-time decoder for `encGraph`. -/
def encGraphDecoder : Decoder encGraph :=
  (Decoder.nat.list.pair (Decoder.nat.pair Decoder.nat).list).map
    (fun p => ⟨p.1, p.2⟩) (fun G => (G.vertices, G.edges)) (fun _ => rfl) (fun _ => rfl)

/-- If an encoding `encB` has a total polynomial-time decoder, then `B ≤_T^p L` lifts to
`encB '' B ≤_T^p L` on bitstrings. -/
theorem polyTimeTuringReducible_image_of_decoder {β γ : Type}
    {encB : β ↪ List Bool} {encL : γ ↪ List Bool} {B : Set β} {L : Set γ}
    (D : Decoder encB) (hBL : PolyTimeTuringReducible encB encL B L) :
    PolyTimeTuringReducible encBits encL (encB '' B) L := by
  obtain ⟨f, hf, hfB⟩ := hBL
  have hdec : ComputableInPolyTime D.decode encBits encB := D.computableInPolyTime
  have hcheck : ComputableInPolyTime (fun w : List Bool => decide (encB (D.decode w) = w))
      encBits encBool :=
    hdec.encoding_comp.decide_eq' .id'
  have hrun : ComputableInPolyTimeWithOracle (encL '' L) (fun w : List Bool => f (D.decode w))
      encBits encBool := hf.preprocess hdec
  refine ⟨fun w => decide (encB (D.decode w) = w) && f (D.decode w), ?_, fun w => ?_⟩
  · exact hrun.map_with (g := fun w b => decide (encB (D.decode w) = w) && b)
      (ComputableInPolyTime.bool_and.comp ((hcheck.comp (.fst encBits encBool)).prod (.snd _ _)))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, ← hfB]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [D.decode_enc]
      exact ⟨rfl, hb⟩
    · rintro ⟨hw, hb⟩
      exact ⟨D.decode w, hb, hw⟩

/-- Transfer `PolyTimeTuringHard` across a Turing reduction between decoded encoded problems. -/
theorem polyTimeTuringHard_trans_of_decoder
    {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)} {β γ : Type}
    {encB : β ↪ List Bool} {encL : γ ↪ List Bool} {B : Set β} {L : Set γ}
    (D : Decoder encB) (hB : PolyTimeTuringHard C encB B)
    (hBL : PolyTimeTuringReducible encB encL B L) :
    PolyTimeTuringHard C encL L := by
  intro α encA A hA
  have hAB : PolyTimeTuringReducible encA encBits A (encB '' B) := by
    rw [polyTimeTuringReducible_bits_iff_mem_PWithOracle]
    exact hB encA A hA
  exact hAB.trans (polyTimeTuringReducible_image_of_decoder D hBL)

/-! ### Modular counting complexity classes `#_k P` and `⊕P` (Section 2) -/

/-- The modular counting function class `#_k P` (Definition 2.1): functions `f : α → ℕ` of the form
`a ↦ g a % k` for some `g ∈ #P`. -/
def SharpModP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ g ∈ SharpP enc, ∀ a, f a = g a % k}

theorem mem_SharpModP_iff {k : ℕ} {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP k enc ↔ ∃ g ∈ SharpP enc, ∀ a, f a = g a % k :=
  Iff.rfl

/-- `#_k P`-hardness under polynomial-time Turing reductions (Definitions 2.2 and 2.3). -/
def SharpModPHard (k : ℕ) {β : Type} (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpModP k encA → CountingTuringReducible encA encB f g

theorem sharpModPHard_iff {k : ℕ} {β : Type} {encB : β ↪ List Bool} {g : β → ℕ} :
    SharpModPHard k encB g ↔
      ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
        f ∈ SharpModP k encA → CountingTuringReducible encA encB f g :=
  Iff.rfl

/-- `#_k P`-completeness under polynomial-time Turing reductions (Definition 2.3). -/
def SharpModPComplete (k : ℕ) {β : Type} (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  g ∈ SharpModP k encB ∧ SharpModPHard k encB g

theorem sharpModPComplete_iff {k : ℕ} {β : Type} {encB : β ↪ List Bool} {g : β → ℕ} :
    SharpModPComplete k encB g ↔ g ∈ SharpModP k encB ∧ SharpModPHard k encB g :=
  Iff.rfl

/-- Language-view `⊕P`-hardness under polynomial-time Turing reductions. -/
abbrev ParityPTuringHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringHard ParityP encB B

/-- Language-view `⊕P`-completeness under polynomial-time Turing reductions. -/
abbrev ParityPTuringComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringComplete ParityP encB B

/-! ### Counting and parity graph problems -/

/-- Exact `#H-Colouring` function: `G ↦ hom(G, H)`. -/
noncomputable def SharpHColoring {W : Type*} (H : LoopedGraph W) (G : Cslib.Complexity.Graph) : ℕ :=
  LoopedGraph.homCount (toLoopedGraph G) H

theorem sharpHColoring_eq {W : Type*} (H : LoopedGraph W) (G : Cslib.Complexity.Graph) :
    SharpHColoring H G = LoopedGraph.homCount (toLoopedGraph G) H := by
  unfold SharpHColoring; rfl

/-- Modular `#_k H-Colouring` function: `G ↦ hom(G, H) mod k` (Section 1). -/
noncomputable def SharpModHColoring (k : ℕ) {W : Type*} (H : LoopedGraph W)
    (G : Cslib.Complexity.Graph) : ℕ :=
  SharpHColoring H G % k

theorem sharpModHColoring_eq (k : ℕ) {W : Type*} (H : LoopedGraph W) (G : Cslib.Complexity.Graph) :
    SharpModHColoring k H G = SharpHColoring H G % k := by
  unfold SharpModHColoring; rfl

/-- Parity `⊕H-Colouring` language: graphs `G` with an odd number of homomorphisms to `H`
(Section 1). -/
def ParityHColoring {W : Type*} (H : LoopedGraph W) : Set Cslib.Complexity.Graph :=
  {G | Odd (SharpHColoring H G)}

theorem mem_parityHColoring_iff {W : Type*} (H : LoopedGraph W) (G : Cslib.Complexity.Graph) :
    G ∈ ParityHColoring H ↔ Odd (SharpHColoring H G) :=
  Iff.rfl

/-- Modular `#_k SAT` function: `φ ↦ SharpSAT φ % k` (Section 2.1). -/
def SharpModSAT (k : ℕ) (φ : Cslib.Logic.PL.CNF ℕ) : ℕ :=
  SharpSAT φ % k

theorem sharpModSAT_eq (k : ℕ) (φ : Cslib.Logic.PL.CNF ℕ) :
    SharpModSAT k φ = SharpSAT φ % k := by
  unfold SharpModSAT; rfl

/-- The number of independent sets of the simple graph `G.induced` (Section 5.2). -/
noncomputable def SharpIndSet (G : Cslib.Complexity.Graph) : ℕ :=
  Nat.card {S : Finset {v // v ∈ G.vertices} // G.induced.IsIndepSet (S : Set _)}

theorem sharpIndSet_eq (G : Cslib.Complexity.Graph) :
    SharpIndSet G =
      Nat.card {S : Finset {v // v ∈ G.vertices} // G.induced.IsIndepSet (S : Set _)} := by
  unfold SharpIndSet; rfl

/-- The parity independent-set problem `⊕IndSet` (Section 5.2): graphs with an odd number of
independent sets. -/
def ParityIndSet : Set Cslib.Complexity.Graph :=
  {G | Odd (SharpIndSet G)}

theorem mem_parityIndSet_iff (G : Cslib.Complexity.Graph) :
    G ∈ ParityIndSet ↔ Odd (SharpIndSet G) :=
  Iff.rfl

/-- The Faben–Jerrum Dichotomy Conjecture (Sections 1, 3, 5, 6): for every finite looped graph `H`
with involution-free reduced form `H₀`, `⊕H-Colouring` is in `P` if `H₀` is one of the four trivial
graphs of List 5.1, and `⊕P`-complete otherwise. -/
def FabenJerrumConjecture : Prop :=
  ∀ (m : ℕ) (H : LoopedGraph (Fin m)) (k : ℕ) (H₀ : LoopedGraph (Fin k)),
    LoopedGraph.ReducesStar 2 H H₀ → LoopedGraph.IsInvolutionFree H₀ →
      (H₀.IsTrivialInvolutionFree → ParityHColoring H ∈ P encGraph) ∧
      (¬ H₀.IsTrivialInvolutionFree → ParityPTuringComplete encGraph (ParityHColoring H))

end Papers.toc_v011a002
