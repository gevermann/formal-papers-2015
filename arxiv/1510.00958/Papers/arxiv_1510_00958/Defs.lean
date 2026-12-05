module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshar Varma, "Existence of k-ary Trees:
   Subtree Sizes, Heights and Depths", arXiv:1510.00958, https://arxiv.org/abs/1510.00958.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Tree.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Existence of `k`-ary Trees (`arXiv:1510.00958`)

This module defines finite rooted trees, their node attributes (subtree size, height, depth,
levels, strands), tree subclasses (`k`-ary, full `k`-ary, complete `k`-ary, degenerate),
binary tree inorder traversal ranks, and all tree-existence decision problems studied in
Akshar Varma, *"Existence of k-ary Trees: Subtree Sizes, Heights and Depths"*
(`arXiv:1510.00958`, Sections 1, 2, 3, 4, and 5).

## Main definitions

* `Papers.arxiv_1510_00958.RootedTree`: finite rooted ordered trees.
* `Papers.arxiv_1510_00958.RootedTree.numNodes`, `.height`, `.subtreeSizes`, `.heights`,
  `.depths`, `.level`, `.sizeDepths`, `.sizeHeights`, `.heightDepths`, `.sizeHeightDepths`:
  node attributes and synchronized attribute sequences (Definitions 2.2–2.5).
* `Papers.arxiv_1510_00958.RootedTree.IsKary`, `.IsFullKary`, `.IsDegenerate`,
  `completeKaryTree`, `.IsCompleteKary`: tree classes (Definitions 2.1, 2.6, 2.7, Section 3.2).
* `Papers.arxiv_1510_00958.RootedTree.IsStrand`: maximal paths from a node to a leaf
  (Section 4.2).
* `Papers.arxiv_1510_00958.binSizeItrList`: synchronized `(subtreeSize, inorderRank)` pairs on
  Mathlib's `BinaryTree Unit` (Section 5.2, Corollary 5.4).
* Tree realization decision problems for subtree sizes, depths, heights, and combinations.
-/

public section

namespace Papers.arxiv_1510_00958

open Turing.MultiTapeTM

/-! ### Auxiliary list maximum and geometric sums -/

/-- Maximum element of a list of natural numbers, defaulting to `0` on the empty list. -/
@[expose] def listMax (l : List ℕ) : ℕ :=
  l.foldl max 0

/-- `listMax` of the empty list is `0`. -/
@[simp]
theorem listMax_nil : listMax [] = 0 := rfl

/-- `listMax` of a singleton list is its unique element. -/
@[simp]
theorem listMax_singleton (a : ℕ) : listMax [a] = a := by
  simp [listMax]

/-- `listMax` expressed as a left fold with `max` and initial value `0`. -/
theorem listMax_eq_foldl (l : List ℕ) : listMax l = l.foldl max 0 := rfl

/-- `listMax` on a cons list. -/
theorem listMax_cons (a : ℕ) (l : List ℕ) : listMax (a :: l) = max a (listMax l) := by
  have h : ∀ (acc : ℕ) (xs : List ℕ), xs.foldl max acc = max acc (xs.foldl max 0) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max acc x), ih x, Nat.max_assoc]
  simpa [listMax] using h a l

/-- Every element of a list is at most `listMax`. -/
theorem le_listMax_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ listMax l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [listMax_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact Nat.le_max_left _ _
    · exact (ih hxs).trans (Nat.le_max_right _ _)

/-- `listMax l ≤ b` iff every element of `l` is at most `b`. -/
theorem listMax_le_iff {l : List ℕ} {b : ℕ} : listMax l ≤ b ↔ ∀ a ∈ l, a ≤ b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [listMax_cons, max_le_iff, ih]
    simp

/-- A nonempty list attains its `listMax`. -/
theorem listMax_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : listMax l ∈ l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [listMax_cons]
    by_cases hxs : xs = []
    · subst hxs; simp
    · rcases le_total x (listMax xs) with h | h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem x (ih hxs)
      · rw [max_eq_left h]; exact List.mem_cons_self

/-- `listMax` of an append is the maximum of the two `listMax` values. -/
theorem listMax_append (l₁ l₂ : List ℕ) :
    listMax (l₁ ++ l₂) = max (listMax l₁) (listMax l₂) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, listMax_cons, listMax_cons, ih, Nat.max_assoc]

/-- Permuted lists have the same `listMax`. -/
theorem perm_listMax_eq {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : listMax l₁ = listMax l₂ :=
  le_antisymm (listMax_le_iff.mpr fun _ ha => le_listMax_of_mem (h.subset ha))
    (listMax_le_iff.mpr fun _ ha => le_listMax_of_mem (h.symm.subset ha))

/-- Maximum natural number in a list of pairs. -/
@[expose] def pairListMax (l : List (ℕ × ℕ)) : ℕ :=
  max (listMax (l.map Prod.fst)) (listMax (l.map Prod.snd))

/-- Characterization of `pairListMax` via its two coordinate lists. -/
theorem pairListMax_eq_max (l : List (ℕ × ℕ)) :
    pairListMax l = max (listMax (l.map Prod.fst)) (listMax (l.map Prod.snd)) := rfl

/-- Maximum natural number in a list of nested triples `ℕ × (ℕ × ℕ)`. -/
@[expose] def tripleListMax (l : List (ℕ × (ℕ × ℕ))) : ℕ :=
  max (listMax (l.map Prod.fst)) (pairListMax (l.map Prod.snd))

/-- Characterization of `tripleListMax` via its first and tail-pair coordinate lists. -/
theorem tripleListMax_eq_max (l : List (ℕ × (ℕ × ℕ))) :
    tripleListMax l = max (listMax (l.map Prod.fst)) (pairListMax (l.map Prod.snd)) := rfl

/-- Geometric sum `∑_{j < d} k^j`, the total number of nodes in levels `0, ..., d - 1` of a
complete `k`-ary tree. -/
@[expose] def geomSum (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => geomSum k d + k ^ d

/-- `geomSum k 0 = 0`. -/
@[simp]
theorem geomSum_zero (k : ℕ) : geomSum k 0 = 0 := rfl

/-- `geomSum k (d + 1) = geomSum k d + k ^ d`. -/
@[simp]
theorem geomSum_succ (k d : ℕ) : geomSum k (d + 1) = geomSum k d + k ^ d := rfl

/-- Alternative recurrence `geomSum k (d + 1) = 1 + k * geomSum k d`. -/
theorem geomSum_succ_eq_one_add_mul (k d : ℕ) : geomSum k (d + 1) = 1 + k * geomSum k d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc geomSum k (d + 1 + 1) = geomSum k (d + 1) + k ^ (d + 1) := rfl
      _ = (1 + k * geomSum k d) + k * k ^ d := by rw [ih, pow_succ']
      _ = 1 + k * (geomSum k d + k ^ d) := by ring
      _ = 1 + k * geomSum k (d + 1) := rfl

/-- Multiplicative identity `(k - 1) * geomSum k d + 1 = k ^ d` for `k ≥ 1`. -/
theorem mul_geomSum_add_one {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (k - 1) * geomSum k d + 1 = k ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [geomSum_succ, Nat.mul_add, pow_succ']
    have h1 : (k - 1) * k ^ d + k ^ d = k * k ^ d := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk]
    omega

/-- Monotonicity of `geomSum` in `d`. -/
theorem geomSum_mono (k : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : geomSum k d₁ ≤ geomSum k d₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- Strict monotonicity of `geomSum` in `d` for `k ≥ 1`. -/
theorem geomSum_strictMono {k : ℕ} (hk : 1 ≤ k) {d₁ d₂ : ℕ} (h : d₁ < d₂) :
    geomSum k d₁ < geomSum k d₂ := by
  have h1 : geomSum k (d₁ + 1) ≤ geomSum k d₂ := geomSum_mono k h
  have hpow : 1 ≤ k ^ d₁ := Nat.one_le_pow d₁ k hk
  simp only [geomSum_succ] at h1
  omega

/-- `d ≤ geomSum k d` for `k ≥ 1`. -/
theorem le_geomSum {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : d ≤ geomSum k d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 1 ≤ k ^ d := Nat.one_le_pow d k hk
    simp only [geomSum_succ]
    omega

/-! ### Finite Rooted Trees and Node Attributes (Definitions 2.1–2.7) -/

/-- A finite rooted ordered tree (Section 2, Definition 2.1). -/
inductive RootedTree : Type where
  | node (children : List RootedTree) : RootedTree
  deriving Repr

namespace RootedTree

/-- Decidable equality for `RootedTree`. -/
def decEq : (t₁ t₂ : RootedTree) → Decidable (t₁ = t₂)
  | .node cs₁, .node cs₂ =>
    match decEqList cs₁ cs₂ with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro heq; injection heq with hc; exact h hc)
where
  /-- Decidable equality for lists of `RootedTree`. -/
  decEqList : (l₁ l₂ : List RootedTree) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | a :: as, b :: bs =>
      match decEq a b, decEqList as bs with
      | isTrue ha, isTrue has => isTrue (by subst ha; subst has; rfl)
      | isFalse ha, _ => isFalse (by intro h; injection h with h1 _; exact ha h1)
      | _, isFalse has => isFalse (by intro h; injection h with _ h2; exact has h2)

instance : DecidableEq RootedTree := decEq

instance : Inhabited RootedTree := ⟨.node []⟩

/-- Structural induction principle for `RootedTree`. -/
theorem ind {P : RootedTree → Prop}
    (h : ∀ cs : List RootedTree, (∀ c ∈ cs, P c) → P (node cs)) :
    ∀ t : RootedTree, P t
  | .node cs =>
    h cs fun c hc =>
      have : sizeOf c < sizeOf (node cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]
        omega
      ind h c
termination_by t => sizeOf t

/-- The direct children of the root node. -/
@[expose] def children : RootedTree → List RootedTree
  | .node cs => cs

/-- Direct children of `.node cs` are `cs`. -/
@[simp]
theorem children_node (cs : List RootedTree) : (node cs).children = cs := rfl

/-- A single-node (leaf) tree. -/
@[expose] def leaf : RootedTree := .node []

/-- Subtree size of the root: total number of nodes in the tree (Definition 2.2). -/
@[expose] def numNodes : RootedTree → ℕ
  | .node cs => 1 + (cs.map numNodes).sum

/-- `numNodes` equation on `.node cs`. -/
@[simp]
theorem numNodes_node (cs : List RootedTree) :
    (node cs).numNodes = 1 + (cs.map numNodes).sum := by
  rw [numNodes]

/-- Every rooted tree has at least one node. -/
theorem numNodes_pos (t : RootedTree) : 0 < t.numNodes := by
  cases t with
  | node cs => rw [numNodes_node]; omega

/-- Every child subtree has strictly fewer nodes than its parent. -/
theorem numNodes_lt_of_mem {cs : List RootedTree} {c : RootedTree} (hc : c ∈ cs) :
    c.numNodes < (node cs).numNodes := by
  have hle : c.numNodes ≤ (cs.map numNodes).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  rw [numNodes_node]
  omega

/-- Height of the root: `0` for a leaf, and `1 + max` of child heights otherwise
(Definition 2.3). -/
@[expose] def height : RootedTree → ℕ
  | .node cs => if cs.isEmpty then 0 else 1 + listMax (cs.map height)

/-- The height of a leaf is `0`. -/
@[simp]
theorem height_leaf : (node []).height = 0 := by
  rw [height]; rfl

/-- The height of a non-leaf node is `1 + listMax (cs.map height)`. -/
theorem height_node_of_ne_nil {cs : List RootedTree} (h : cs ≠ []) :
    (node cs).height = 1 + listMax (cs.map height) := by
  cases cs with
  | nil => contradiction
  | cons c cs' => rw [height]; rfl

/-- Every child has height strictly less than its parent. -/
theorem height_lt_of_mem {cs : List RootedTree} {c : RootedTree} (hc : c ∈ cs) :
    c.height < (node cs).height := by
  have hne : cs ≠ [] := List.ne_nil_of_mem hc
  rw [height_node_of_ne_nil hne]
  have hle : c.height ≤ listMax (cs.map height) :=
    le_listMax_of_mem (List.mem_map_of_mem hc)
  omega

/-- Every non-leaf node has a child of height `height - 1`. -/
theorem exists_child_height_eq {cs : List RootedTree} (h : cs ≠ []) :
    ∃ c ∈ cs, c.height + 1 = (node cs).height := by
  rw [height_node_of_ne_nil h]
  have hmap : cs.map height ≠ [] := by simpa using h
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp (listMax_mem_of_ne_nil hmap)
  exact ⟨c, hc, by omega⟩

/-- Height of a node is `0` iff it is a leaf. -/
theorem height_eq_zero_iff {cs : List RootedTree} : (node cs).height = 0 ↔ cs = [] := by
  cases cs with
  | nil => simp
  | cons c cs' =>
    have := height_lt_of_mem (cs := c :: cs') List.mem_cons_self
    constructor <;> intro h <;> simp_all

/-- Height is strictly less than the number of nodes. -/
theorem height_lt_numNodes (t : RootedTree) : t.height < t.numNodes := by
  induction t using RootedTree.ind with
  | h cs ih =>
    cases cs with
    | nil => simp
    | cons c cs' =>
      rw [height_node_of_ne_nil (List.cons_ne_nil c cs')]
      have hmem : listMax ((c :: cs').map height) ∈ (c :: cs').map height :=
        listMax_mem_of_ne_nil (by simp)
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
      have hlt := ih d hd
      have hle : d.numNodes ≤ ((c :: cs').map numNodes).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hd)
      rw [numNodes_node]
      omega

/-- A `k`-ary tree: every node has at most `k` children (Definition 2.1). -/
@[expose] def IsKary (k : ℕ) : RootedTree → Prop
  | .node cs => cs.length ≤ k ∧ ∀ c ∈ cs, c.IsKary k

/-- `IsKary` equation on `.node cs`. -/
@[simp]
theorem isKary_node (k : ℕ) (cs : List RootedTree) :
    (node cs).IsKary k ↔ cs.length ≤ k ∧ ∀ c ∈ cs, c.IsKary k := by
  rw [IsKary]

/-- Monotonicity of `IsKary` in `k`. -/
theorem IsKary.mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {t : RootedTree} (ht : t.IsKary k₁) :
    t.IsKary k₂ := by
  induction t using RootedTree.ind with
  | h cs ih =>
    rw [isKary_node] at ht ⊢
    exact ⟨ht.1.trans hle, fun c hc => ih c hc (ht.2 c hc)⟩

/-- A full `k`-ary tree: every node has either `0` or `k` children (Definition 2.7). -/
@[expose] def IsFullKary (k : ℕ) : RootedTree → Prop
  | .node cs => (cs.length = 0 ∨ cs.length = k) ∧ ∀ c ∈ cs, c.IsFullKary k

/-- `IsFullKary` equation on `.node cs`. -/
@[simp]
theorem isFullKary_node (k : ℕ) (cs : List RootedTree) :
    (node cs).IsFullKary k ↔ (cs.length = 0 ∨ cs.length = k) ∧ ∀ c ∈ cs, c.IsFullKary k := by
  rw [IsFullKary]

/-- Every full `k`-ary tree is a `k`-ary tree. -/
theorem IsFullKary.isKary {k : ℕ} {t : RootedTree} (ht : t.IsFullKary k) : t.IsKary k := by
  induction t using RootedTree.ind with
  | h cs ih =>
    rw [isFullKary_node] at ht
    rw [isKary_node]
    exact ⟨by rcases ht.1 with h | h <;> omega, fun c hc => ih c hc (ht.2 c hc)⟩

/-- A degenerate tree (a path): every node has at most `1` child (Section 3.2). -/
@[expose] def IsDegenerate (t : RootedTree) : Prop := t.IsKary 1

/-- Degeneracy is equivalent to being `1`-ary. -/
theorem isDegenerate_iff (t : RootedTree) : t.IsDegenerate ↔ t.IsKary 1 := Iff.rfl

/-- Preorder list of subtree sizes of all nodes in `t` (Definition 2.2, `I_S(T)`). -/
@[expose] def subtreeSizes : RootedTree → List ℕ
  | .node cs => (node cs).numNodes :: cs.flatMap subtreeSizes

/-- Equation for `subtreeSizes` on `.node cs`. -/
@[simp]
theorem subtreeSizes_node (cs : List RootedTree) :
    (node cs).subtreeSizes = (node cs).numNodes :: cs.flatMap subtreeSizes := by
  rw [subtreeSizes]

/-- Preorder list of heights of all nodes in `t` (Definition 2.3, `I_H(T)`). -/
@[expose] def heights : RootedTree → List ℕ
  | .node cs => (node cs).height :: cs.flatMap heights

/-- Equation for `heights` on `.node cs`. -/
@[simp]
theorem heights_node (cs : List RootedTree) :
    (node cs).heights = (node cs).height :: cs.flatMap heights := by
  rw [heights]

/-- Preorder list of depths of all nodes in `t`, shifted by root depth `d`. -/
@[expose] def depthsFrom (d : ℕ) : RootedTree → List ℕ
  | .node cs => d :: cs.flatMap (depthsFrom (d + 1))

/-- Equation for `depthsFrom` on `.node cs`. -/
@[simp]
theorem depthsFrom_node (d : ℕ) (cs : List RootedTree) :
    (node cs).depthsFrom d = d :: cs.flatMap (depthsFrom (d + 1)) := by
  rw [depthsFrom]

/-- Preorder list of depths of all nodes in `t` (Definition 2.4, `I_D(T)`). -/
@[expose] def depths (t : RootedTree) : List ℕ := t.depthsFrom 0

/-- `depths` equals `depthsFrom 0`. -/
theorem depths_eq_depthsFrom (t : RootedTree) : t.depths = t.depthsFrom 0 := rfl

/-- Preorder list of synchronized `(subtreeSize, depth)` pairs shifted by `d`. -/
@[expose] def sizeDepthsFrom (d : ℕ) : RootedTree → List (ℕ × ℕ)
  | .node cs => ((node cs).numNodes, d) :: cs.flatMap (sizeDepthsFrom (d + 1))

/-- Equation for `sizeDepthsFrom` on `.node cs`. -/
@[simp]
theorem sizeDepthsFrom_node (d : ℕ) (cs : List RootedTree) :
    (node cs).sizeDepthsFrom d =
      ((node cs).numNodes, d) :: cs.flatMap (sizeDepthsFrom (d + 1)) := by
  rw [sizeDepthsFrom]

/-- Preorder list of synchronized `(subtreeSize, depth)` pairs (`I_{S,D}(T)`). -/
@[expose] def sizeDepths (t : RootedTree) : List (ℕ × ℕ) := t.sizeDepthsFrom 0

/-- Preorder list of synchronized `(subtreeSize, height)` pairs (`I_{S,H}(T)`). -/
@[expose] def sizeHeights : RootedTree → List (ℕ × ℕ)
  | .node cs => ((node cs).numNodes, (node cs).height) :: cs.flatMap sizeHeights

/-- Equation for `sizeHeights` on `.node cs`. -/
@[simp]
theorem sizeHeights_node (cs : List RootedTree) :
    (node cs).sizeHeights = ((node cs).numNodes, (node cs).height) :: cs.flatMap sizeHeights := by
  rw [sizeHeights]

/-- Preorder list of synchronized `(height, depth)` pairs shifted by `d`. -/
@[expose] def heightDepthsFrom (d : ℕ) : RootedTree → List (ℕ × ℕ)
  | .node cs => ((node cs).height, d) :: cs.flatMap (heightDepthsFrom (d + 1))

/-- Equation for `heightDepthsFrom` on `.node cs`. -/
@[simp]
theorem heightDepthsFrom_node (d : ℕ) (cs : List RootedTree) :
    (node cs).heightDepthsFrom d =
      ((node cs).height, d) :: cs.flatMap (heightDepthsFrom (d + 1)) := by
  rw [heightDepthsFrom]

/-- Preorder list of synchronized `(height, depth)` pairs (`I_{H,D}(T)`). -/
@[expose] def heightDepths (t : RootedTree) : List (ℕ × ℕ) := t.heightDepthsFrom 0

/-- `heightDepths` equals `heightDepthsFrom 0`. -/
theorem heightDepths_eq_heightDepthsFrom (t : RootedTree) :
    t.heightDepths = t.heightDepthsFrom 0 := rfl

/-- Preorder list of synchronized `(subtreeSize, (height, depth))` triples shifted by `d`. -/
@[expose] def sizeHeightDepthsFrom (d : ℕ) : RootedTree → List (ℕ × (ℕ × ℕ))
  | .node cs =>
    ((node cs).numNodes, ((node cs).height, d)) :: cs.flatMap (sizeHeightDepthsFrom (d + 1))

/-- Equation for `sizeHeightDepthsFrom` on `.node cs`. -/
@[simp]
theorem sizeHeightDepthsFrom_node (d : ℕ) (cs : List RootedTree) :
    (node cs).sizeHeightDepthsFrom d =
      ((node cs).numNodes, ((node cs).height, d)) ::
        cs.flatMap (sizeHeightDepthsFrom (d + 1)) := by
  rw [sizeHeightDepthsFrom]

/-- Preorder list of synchronized `(subtreeSize, (height, depth))` triples (`I_{S,H,D}(T)`). -/
@[expose] def sizeHeightDepths (t : RootedTree) : List (ℕ × (ℕ × ℕ)) := t.sizeHeightDepthsFrom 0

/-- `sizeHeightDepths` equals `sizeHeightDepthsFrom 0`. -/
theorem sizeHeightDepths_eq_sizeHeightDepthsFrom (t : RootedTree) :
    t.sizeHeightDepths = t.sizeHeightDepthsFrom 0 := rfl

/-- The level at depth `d`: list of subtrees rooted at depth `d` (Definition 2.5). -/
@[expose] def level : ℕ → RootedTree → List RootedTree
  | 0, t => [t]
  | d + 1, .node cs => cs.flatMap (level d)

/-- `level 0 t = [t]`. -/
@[simp]
theorem level_zero (t : RootedTree) : t.level 0 = [t] := rfl

/-- `level (d + 1) (node cs) = cs.flatMap (level d)`. -/
@[simp]
theorem level_succ (d : ℕ) (cs : List RootedTree) :
    (node cs).level (d + 1) = cs.flatMap (level d) := rfl

/-- A strand of a node is a maximal path from that node to a leaf (Section 4.2). -/
inductive IsStrand : RootedTree → List RootedTree → Prop where
  | leaf : IsStrand (node []) [node []]
  | step {cs : List RootedTree} {c : RootedTree} {p : List RootedTree}
      (hc : c ∈ cs) (hp : IsStrand c p) : IsStrand (node cs) (node cs :: p)

/-- Every rooted tree has a strand of length `height + 1` whose heights descend by `1` at each
step. -/
theorem exists_height_strand (t : RootedTree) :
    ∃ p : List RootedTree, IsStrand t p ∧
      p.map height = (List.range (t.height + 1)).reverse := by
  induction t using RootedTree.ind with
  | h cs ih =>
    cases cs with
    | nil => exact ⟨[node []], .leaf, by simp⟩
    | cons c cs' =>
      obtain ⟨d, hd, hdh⟩ := exists_child_height_eq (cs := c :: cs') (List.cons_ne_nil c cs')
      obtain ⟨p, hp, hmap⟩ := ih d hd
      refine ⟨node (c :: cs') :: p, .step hd hp, ?_⟩
      rw [List.map_cons, hmap, ← hdh, List.range_succ (n := d.height + 1), List.reverse_append]
      simp

/-- Length of `subtreeSizes` equals `numNodes`. -/
theorem length_subtreeSizes (t : RootedTree) : t.subtreeSizes.length = t.numNodes := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [subtreeSizes_node, List.length_cons, List.length_flatMap, numNodes_node]
    have hmap : cs.map (fun c => c.subtreeSizes.length) = cs.map numNodes :=
      List.map_congr_left fun c hc => ih c hc
    rw [hmap]
    omega

/-- Length of `heights` equals `numNodes`. -/
theorem length_heights (t : RootedTree) : t.heights.length = t.numNodes := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [heights_node, List.length_cons, List.length_flatMap, numNodes_node]
    have hmap : cs.map (fun c => c.heights.length) = cs.map numNodes :=
      List.map_congr_left fun c hc => ih c hc
    rw [hmap]
    omega

/-- `depthsFrom d` is obtained from `depths` by adding `d`. -/
theorem depthsFrom_eq_map (d : ℕ) (t : RootedTree) :
    t.depthsFrom d = t.depths.map (· + d) := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [depths, depthsFrom_node, List.map_cons, List.map_flatMap, Nat.zero_add]
    congr 1
    apply List.flatMap_congr
    intro c hc
    rw [ih c hc (d + 1), ih c hc 1, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    omega

/-- Length of `depthsFrom d` equals `numNodes`. -/
theorem length_depthsFrom (d : ℕ) (t : RootedTree) : (t.depthsFrom d).length = t.numNodes := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [depthsFrom_node, List.length_cons, List.length_flatMap, numNodes_node]
    have hmap : cs.map (fun c => (c.depthsFrom (d + 1)).length) = cs.map numNodes :=
      List.map_congr_left fun c hc => ih c hc (d + 1)
    rw [hmap]
    omega

/-- Length of `depths` equals `numNodes`. -/
theorem length_depths (t : RootedTree) : t.depths.length = t.numNodes :=
  length_depthsFrom 0 t

/-- First projection of `sizeDepthsFrom`. -/
theorem map_fst_sizeDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.sizeDepthsFrom d).map Prod.fst = t.subtreeSizes := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [sizeDepthsFrom_node, subtreeSizes_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- Second projection of `sizeDepthsFrom`. -/
theorem map_snd_sizeDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.sizeDepthsFrom d).map Prod.snd = t.depthsFrom d := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [sizeDepthsFrom_node, depthsFrom_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- First projection of `sizeDepths`. -/
@[simp]
theorem map_fst_sizeDepths (t : RootedTree) : t.sizeDepths.map Prod.fst = t.subtreeSizes :=
  map_fst_sizeDepthsFrom 0 t

/-- Second projection of `sizeDepths`. -/
@[simp]
theorem map_snd_sizeDepths (t : RootedTree) : t.sizeDepths.map Prod.snd = t.depths :=
  map_snd_sizeDepthsFrom 0 t

/-- First projection of `sizeHeights`. -/
@[simp]
theorem map_fst_sizeHeights (t : RootedTree) : t.sizeHeights.map Prod.fst = t.subtreeSizes := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [sizeHeights_node, subtreeSizes_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc

/-- Second projection of `sizeHeights`. -/
@[simp]
theorem map_snd_sizeHeights (t : RootedTree) : t.sizeHeights.map Prod.snd = t.heights := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [sizeHeights_node, heights_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc

/-- First projection of `heightDepthsFrom`. -/
theorem map_fst_heightDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.heightDepthsFrom d).map Prod.fst = t.heights := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [heightDepthsFrom_node, heights_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- Second projection of `heightDepthsFrom`. -/
theorem map_snd_heightDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.heightDepthsFrom d).map Prod.snd = t.depthsFrom d := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [heightDepthsFrom_node, depthsFrom_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- First projection of `heightDepths`. -/
@[simp]
theorem map_fst_heightDepths (t : RootedTree) : t.heightDepths.map Prod.fst = t.heights :=
  map_fst_heightDepthsFrom 0 t

/-- Second projection of `heightDepths`. -/
@[simp]
theorem map_snd_heightDepths (t : RootedTree) : t.heightDepths.map Prod.snd = t.depths :=
  map_snd_heightDepthsFrom 0 t

/-- First projection of `sizeHeightDepthsFrom`. -/
theorem map_fst_sizeHeightDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.sizeHeightDepthsFrom d).map Prod.fst = t.subtreeSizes := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [sizeHeightDepthsFrom_node, subtreeSizes_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- Second projection of `sizeHeightDepthsFrom`. -/
theorem map_snd_sizeHeightDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.sizeHeightDepthsFrom d).map Prod.snd = t.heightDepthsFrom d := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [sizeHeightDepthsFrom_node, heightDepthsFrom_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- First projection of `sizeHeightDepths`. -/
@[simp]
theorem map_fst_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.map Prod.fst = t.subtreeSizes :=
  map_fst_sizeHeightDepthsFrom 0 t

/-- Second projection of `sizeHeightDepths`. -/
@[simp]
theorem map_snd_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.map Prod.snd = t.heightDepths :=
  map_snd_sizeHeightDepthsFrom 0 t

/-- Height projection of `sizeHeightDepths`. -/
@[simp]
theorem map_height_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.map (fun x => x.2.1) = t.heights := by
  have h := congrArg (List.map Prod.fst) (map_snd_sizeHeightDepths t)
  simpa only [List.map_map, Function.comp_def, map_fst_heightDepths] using h

/-- Depth projection of `sizeHeightDepths`. -/
@[simp]
theorem map_depth_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.map (fun x => x.2.2) = t.depths := by
  have h := congrArg (List.map Prod.snd) (map_snd_sizeHeightDepths t)
  simpa only [List.map_map, Function.comp_def, map_snd_heightDepths] using h

/-- Size-depth projection of `sizeHeightDepthsFrom`. -/
theorem map_sizeDepth_sizeHeightDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.sizeHeightDepthsFrom d).map (fun x => (x.1, x.2.2)) = t.sizeDepthsFrom d := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [sizeHeightDepthsFrom_node, sizeDepthsFrom_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- Size-depth projection of `sizeHeightDepths`. -/
theorem map_sizeDepth_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.map (fun x => (x.1, x.2.2)) = t.sizeDepths :=
  map_sizeDepth_sizeHeightDepthsFrom 0 t

/-- Size-height projection of `sizeHeightDepthsFrom`. -/
theorem map_sizeHeight_sizeHeightDepthsFrom (d : ℕ) (t : RootedTree) :
    (t.sizeHeightDepthsFrom d).map (fun x => (x.1, x.2.1)) = t.sizeHeights := by
  induction t using RootedTree.ind generalizing d with
  | h cs ih =>
    simp only [sizeHeightDepthsFrom_node, sizeHeights_node, List.map_cons, List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun c hc => ih c hc (d + 1)

/-- Size-height projection of `sizeHeightDepths`. -/
theorem map_sizeHeight_sizeHeightDepths (t : RootedTree) :
    t.sizeHeightDepths.map (fun x => (x.1, x.2.1)) = t.sizeHeights :=
  map_sizeHeight_sizeHeightDepthsFrom 0 t

/-- Every subtree size in `t` is at least `1` and at most `t.numNodes`. -/
theorem mem_subtreeSizes_bounds {t : RootedTree} {s : ℕ}
    (hs : s ∈ t.subtreeSizes) : 1 ≤ s ∧ s ≤ t.numNodes := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [subtreeSizes_node, List.mem_cons, List.mem_flatMap] at hs
    rcases hs with rfl | ⟨c, hc, hcs⟩
    · exact ⟨numNodes_pos _, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih c hc hcs
      exact ⟨h1, h2.trans (numNodes_lt_of_mem hc).le⟩

/-- The root's subtree size occurs once in `t.subtreeSizes`. -/
theorem count_numNodes_subtreeSizes (t : RootedTree) :
    t.subtreeSizes.count t.numNodes = 1 := by
  cases t with
  | node cs =>
    simp only [subtreeSizes_node, List.count_cons_self]
    have hzero : (cs.flatMap subtreeSizes).count (node cs).numNodes = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨c, hc, hcs⟩ := List.mem_flatMap.mp hmem
      have hle := (mem_subtreeSizes_bounds hcs).2
      have hlt := numNodes_lt_of_mem hc
      omega
    omega

/-- The maximum subtree size in `t` is `t.numNodes`. -/
theorem listMax_subtreeSizes (t : RootedTree) : listMax t.subtreeSizes = t.numNodes := by
  apply le_antisymm
  · exact listMax_le_iff.mpr fun _ hs => (mem_subtreeSizes_bounds hs).2
  · cases t with
    | node cs => exact le_listMax_of_mem (by simp)

/-- Every height in `t` is at most `t.height`. -/
theorem mem_heights_le {t : RootedTree} {h : ℕ} (hh : h ∈ t.heights) : h ≤ t.height := by
  induction t using RootedTree.ind with
  | h cs ih =>
    simp only [heights_node, List.mem_cons, List.mem_flatMap] at hh
    rcases hh with rfl | ⟨c, hc, hch⟩
    · exact le_rfl
    · exact (ih c hc hch).trans (height_lt_of_mem hc).le

/-- The root height occurs once in `t.heights`. -/
theorem count_height_heights (t : RootedTree) : t.heights.count t.height = 1 := by
  cases t with
  | node cs =>
    simp only [heights_node, List.count_cons_self]
    have hzero : (cs.flatMap heights).count (node cs).height = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨c, hc, hch⟩ := List.mem_flatMap.mp hmem
      have hle := mem_heights_le hch
      have hlt := height_lt_of_mem hc
      omega
    omega

/-- The maximum height in `t` is `t.height`. -/
theorem listMax_heights (t : RootedTree) : listMax t.heights = t.height := by
  apply le_antisymm
  · exact listMax_le_iff.mpr fun _ hh => mem_heights_le hh
  · cases t with
    | node cs => exact le_listMax_of_mem (by simp)

/-- The maximum depth of `t` equals its height `t.height`. -/
theorem listMax_depths (t : RootedTree) : listMax t.depths = t.height := by
  induction t using RootedTree.ind with
  | h cs ih =>
    cases cs with
    | nil => simp [depths, listMax_cons]
    | cons c cs' =>
      rw [height_node_of_ne_nil (List.cons_ne_nil c cs')]
      simp only [depths, depthsFrom_node, listMax_cons, Nat.zero_max, Nat.zero_add]
      apply le_antisymm
      · rw [listMax_le_iff]
        intro d hd
        obtain ⟨u, hu, hdu⟩ := List.mem_flatMap.mp hd
        rw [depthsFrom_eq_map] at hdu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdu
        have hxle : x ≤ listMax u.depths := le_listMax_of_mem hx
        rw [ih u hu] at hxle
        have huh : u.height ≤ listMax ((c :: cs').map height) :=
          le_listMax_of_mem (List.mem_map_of_mem hu)
        omega
      · have hmem : listMax ((c :: cs').map height) ∈ (c :: cs').map height :=
          listMax_mem_of_ne_nil (by simp)
        obtain ⟨u, hu, hue⟩ := List.mem_map.mp hmem
        have hne : u.depths ≠ [] := by
          cases u; simp [depths]
        have hum : u.height ∈ u.depths := by
          rw [← ih u hu]
          exact listMax_mem_of_ne_nil hne
        have hin : u.height + 1 ∈ (c :: cs').flatMap (depthsFrom 1) := by
          refine List.mem_flatMap.mpr ⟨u, hu, ?_⟩
          rw [depthsFrom_eq_map]
          exact List.mem_map.mpr ⟨u.height, hum, rfl⟩
        have hle := le_listMax_of_mem hin
        omega

/-- Number of nodes in `level d` equals the count of `d` in `depths`. -/
theorem length_level_eq_count_depths (t : RootedTree) (d : ℕ) :
    (t.level d).length = t.depths.count d := by
  have h : ∀ (d0 d : ℕ) (u : RootedTree),
      (u.level d).length = (u.depthsFrom d0).count (d0 + d) := by
    intro d0 d
    induction d generalizing d0 with
    | zero =>
      intro u
      cases u with
      | node cs =>
        simp only [level_zero, List.length_singleton, depthsFrom_node, Nat.add_zero,
          List.count_cons_self]
        have hzero : (cs.flatMap (depthsFrom (d0 + 1))).count d0 = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hmem
          rw [depthsFrom_eq_map] at hc
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hc
          omega
        omega
    | succ d ih =>
      intro u
      cases u with
      | node cs =>
        have hne : (d0 == d0 + (d + 1)) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp only [level_succ, List.length_flatMap, depthsFrom_node, List.count_cons, hne,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hflat : ∀ (ls : List RootedTree),
            (ls.flatMap (depthsFrom (d0 + 1))).count (d0 + (d + 1)) =
              (ls.map fun c => (c.depthsFrom (d0 + 1)).count (d0 + (d + 1))).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons a as iha => simp [List.flatMap_cons, List.count_append, iha]
        rw [hflat]
        congr 1
        apply List.map_congr_left
        intro c _
        have := ih (d0 + 1) c
        rwa [show d0 + 1 + d = d0 + (d + 1) by omega] at this
  simpa [depths] using h 0 d t

/-- Every rooted tree has exactly one node of depth `0` (the root). -/
theorem count_zero_depths (t : RootedTree) : t.depths.count 0 = 1 := by
  rw [← length_level_eq_count_depths]
  simp

/-- Every node at depth `d + 1` has its parent in `level d`, giving `C_{d+1} ≤ k * C_d` for
`k`-ary trees. -/
theorem count_depths_succ_le {k : ℕ} {t : RootedTree} (hk : t.IsKary k) (d : ℕ) :
    t.depths.count (d + 1) ≤ k * t.depths.count d := by
  rw [← length_level_eq_count_depths, ← length_level_eq_count_depths]
  have hstep : ∀ (m : ℕ) (u : RootedTree), u.IsKary k →
      (u.level (m + 1)).length ≤ k * (u.level m).length := by
    intro m
    induction m with
    | zero =>
      intro u hu
      cases u with
      | node cs =>
        rw [isKary_node] at hu
        simp only [level_succ, level_zero, List.length_flatMap, List.length_singleton,
          List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
        exact hu.1
    | succ m ih =>
      intro u hu
      cases u with
      | node cs =>
        rw [isKary_node] at hu
        simp only [level_succ, List.length_flatMap]
        have hsum : ∀ (ls : List RootedTree), (∀ c ∈ ls, c.IsKary k) →
            (ls.map fun c => (c.level (m + 1)).length).sum ≤
              k * (ls.map fun c => (c.level m).length).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons c cs' ihc =>
            simp only [List.map_cons, List.sum_cons, Nat.mul_add]
            exact Nat.add_le_add (ih c (hls c List.mem_cons_self))
              (ihc fun x hx => hls x (List.mem_cons_of_mem c hx))
        exact hsum cs hu.2
  exact hstep d t hk

/-- In a full `k`-ary tree, the count at depth `d + 1` is divisible by `k`. -/
theorem dvd_count_depths_succ {k : ℕ} {t : RootedTree} (hk : t.IsFullKary k) (d : ℕ) :
    k ∣ t.depths.count (d + 1) := by
  rw [← length_level_eq_count_depths]
  have hstep : ∀ (m : ℕ) (u : RootedTree), u.IsFullKary k → k ∣ (u.level (m + 1)).length := by
    intro m
    induction m with
    | zero =>
      intro u hu
      cases u with
      | node cs =>
        rw [isFullKary_node] at hu
        simp only [level_succ, level_zero, List.length_flatMap, List.length_singleton,
          List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
        rcases hu.1 with h0 | hk'
        · rw [h0]; exact dvd_zero k
        · rw [hk']
    | succ m ih =>
      intro u hu
      cases u with
      | node cs =>
        rw [isFullKary_node] at hu
        simp only [level_succ, List.length_flatMap]
        have hsum : ∀ (ls : List RootedTree), (∀ c ∈ ls, c.IsFullKary k) →
            k ∣ (ls.map fun c => (c.level (m + 1)).length).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons c cs' ihc =>
            simp only [List.map_cons, List.sum_cons]
            exact dvd_add (ih c (hls c List.mem_cons_self))
              (ihc fun x hx => hls x (List.mem_cons_of_mem c hx))
        exact hsum cs hu.2
  exact hstep d t hk

end RootedTree

/-! ### Complete `k`-ary Tree Definitions (Definition 2.6) -/

/-- Subtree rooted at `0`-based heap index `i` in the complete `k`-ary tree on `n` nodes.
Defaults to a single leaf when `k = 0` or `i ≥ n`. -/
@[expose] def completeKarySubtree (k n i : ℕ) : RootedTree :=
  if h : 1 ≤ k ∧ i < n then
    .node <| (List.range k).filterMap fun r =>
      if k * i + r + 1 < n then
        some (completeKarySubtree k n (k * i + r + 1))
      else none
  else .node []
termination_by n - i
decreasing_by
  have : i < k * i + r + 1 := by nlinarith
  omega

/-- Unfolding equation for `completeKarySubtree` when `1 ≤ k` and `i < n`. -/
theorem completeKarySubtree_of_lt {k n i : ℕ} (hk : 1 ≤ k) (hi : i < n) :
    completeKarySubtree k n i =
      .node ((List.range k).filterMap fun r =>
        if k * i + r + 1 < n then some (completeKarySubtree k n (k * i + r + 1)) else none) := by
  rw [completeKarySubtree, dite_eq_left]
  exact ⟨hk, hi⟩

/-- Outside the valid range `1 ≤ k ∧ i < n`, `completeKarySubtree` defaults to a leaf. -/
theorem completeKarySubtree_of_not_lt {k n i : ℕ} (h : ¬ (1 ≤ k ∧ i < n)) :
    completeKarySubtree k n i = .node [] := by
  rw [completeKarySubtree, dite_eq_right (fun hc => absurd hc h)]

/-- The unique complete `k`-ary tree `T^c(n)` on `n` nodes (Definition 2.6). -/
@[expose] def completeKaryTree (k n : ℕ) : RootedTree :=
  completeKarySubtree k n 0

/-- `completeKaryTree k n` is the subtree rooted at heap index `0`. -/
theorem completeKaryTree_eq_subtree (k n : ℕ) :
    completeKaryTree k n = completeKarySubtree k n 0 := rfl

/-- A rooted tree is a complete `k`-ary tree iff `k ≥ 1` and it equals `completeKaryTree k n`
for `n = t.numNodes`. -/
@[expose] def RootedTree.IsCompleteKary (k : ℕ) (t : RootedTree) : Prop :=
  1 ≤ k ∧ t = completeKaryTree k t.numNodes

/-! ### Binary Trees and Inorder Traversal Rank (Section 5.2, Corollary 5.4) -/

/-- Synchronized `(subtreeSize, inorderRank)` pairs for Mathlib's `BinaryTree Unit`, with
`1`-based inorder traversal ranks shifted by `offset`. -/
@[expose] def binSizeItrFrom (offset : ℕ) : BinaryTree Unit → List (ℕ × ℕ)
  | .nil => []
  | .node () l r =>
    binSizeItrFrom offset l ++
    [(l.numNodes + r.numNodes + 1, offset + l.numNodes + 1)] ++
    binSizeItrFrom (offset + l.numNodes + 1) r

/-- `binSizeItrFrom` on an empty binary tree is `[]`. -/
@[simp]
theorem binSizeItrFrom_nil (offset : ℕ) : binSizeItrFrom offset .nil = [] := rfl

/-- Recursive equation for `binSizeItrFrom` on a node. -/
theorem binSizeItrFrom_node (offset : ℕ) (l r : BinaryTree Unit) :
    binSizeItrFrom offset (.node () l r) =
      binSizeItrFrom offset l ++
      [(l.numNodes + r.numNodes + 1, offset + l.numNodes + 1)] ++
      binSizeItrFrom (offset + l.numNodes + 1) r := rfl

/-- Synchronized `(subtreeSize, inorderRank)` pairs for a binary tree (`I_{S,ITR}(T)`). -/
@[expose] def binSizeItrList (t : BinaryTree Unit) : List (ℕ × ℕ) :=
  binSizeItrFrom 0 t

/-- `binSizeItrList` starts inorder ranking at offset `0`. -/
theorem binSizeItrList_eq_from_zero (t : BinaryTree Unit) :
    binSizeItrList t = binSizeItrFrom 0 t := rfl

/-- Length of `binSizeItrFrom offset t` equals `t.numNodes`. -/
theorem length_binSizeItrFrom (offset : ℕ) : ∀ t : BinaryTree Unit,
    (binSizeItrFrom offset t).length = t.numNodes
  | .nil => rfl
  | .node () l r => by
    simp only [binSizeItrFrom, List.length_append, List.length_singleton, BinaryTree.numNodes,
      length_binSizeItrFrom]
    omega

/-- Inorder ranks in `binSizeItrFrom offset t` are `[offset + 1, ..., offset + t.numNodes]`. -/
theorem map_snd_binSizeItrFrom (offset : ℕ) : ∀ t : BinaryTree Unit,
    (binSizeItrFrom offset t).map Prod.snd =
      (List.range t.numNodes).map (fun i => offset + i + 1)
  | .nil => rfl
  | .node () l r => by
    simp only [binSizeItrFrom, List.map_append, List.map_singleton, BinaryTree.numNodes,
      map_snd_binSizeItrFrom]
    have h1 : l.numNodes + r.numNodes + 1 = (l.numNodes + 1) + r.numNodes := by omega
    rw [h1, List.range_add, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega

/-! ### Tree Realization Decision Problems (Sections 1, 3, 4, 5) -/

/-- `E(I_S)` for `k`-ary trees: does there exist a `k`-ary tree whose subtree size multiset
equals `S`? (Section 3.1.3) -/
@[expose] def SubtreeSizeRealizable (k : ℕ) : Set (List ℕ) :=
  { S | ∃ t : RootedTree, t.IsKary k ∧ t.subtreeSizes.Perm S }

/-- `E(I_S)` for full `k`-ary trees (Corollary 3.5). -/
@[expose] def FullSubtreeSizeRealizable (k : ℕ) : Set (List ℕ) :=
  { S | ∃ t : RootedTree, t.IsFullKary k ∧ t.subtreeSizes.Perm S }

/-- `E(I_S)` for complete `k`-ary trees (Section 3.2). -/
@[expose] def CompleteSubtreeSizeRealizable (k : ℕ) : Set (List ℕ) :=
  { S | ∃ t : RootedTree, t.IsCompleteKary k ∧ t.subtreeSizes.Perm S }

/-- `E(I_S)` for degenerate trees / paths (Section 3.2). -/
@[expose] def DegenerateSubtreeSizeRealizable : Set (List ℕ) :=
  { S | ∃ t : RootedTree, t.IsDegenerate ∧ t.subtreeSizes.Perm S }

/-- `E(I_D)` for `k`-ary trees (Section 4.1). -/
@[expose] def DepthRealizable (k : ℕ) : Set (List ℕ) :=
  { D | ∃ t : RootedTree, t.IsKary k ∧ t.depths.Perm D }

/-- `E(I_D)` for full `k`-ary trees (Section 4.1). -/
@[expose] def FullDepthRealizable (k : ℕ) : Set (List ℕ) :=
  { D | ∃ t : RootedTree, t.IsFullKary k ∧ t.depths.Perm D }

/-- `E(I_D)` for complete `k`-ary trees (Section 4.1). -/
@[expose] def CompleteDepthRealizable (k : ℕ) : Set (List ℕ) :=
  { D | ∃ t : RootedTree, t.IsCompleteKary k ∧ t.depths.Perm D }

/-- `E(I_D)` for degenerate trees / paths (Section 4.1). -/
@[expose] def DegenerateDepthRealizable : Set (List ℕ) :=
  { D | ∃ t : RootedTree, t.IsDegenerate ∧ t.depths.Perm D }

/-- `E(I_H)` for `k`-ary trees (Section 4.2). -/
@[expose] def HeightRealizable (k : ℕ) : Set (List ℕ) :=
  { H | ∃ t : RootedTree, t.IsKary k ∧ t.heights.Perm H }

/-- `E(I_H)` for full `k`-ary trees (Section 4.2). -/
@[expose] def FullHeightRealizable (k : ℕ) : Set (List ℕ) :=
  { H | ∃ t : RootedTree, t.IsFullKary k ∧ t.heights.Perm H }

/-- `E(I_H)` for complete `k`-ary trees (Section 4.2). -/
@[expose] def CompleteHeightRealizable (k : ℕ) : Set (List ℕ) :=
  { H | ∃ t : RootedTree, t.IsCompleteKary k ∧ t.heights.Perm H }

/-- `E(I_H)` for degenerate trees / paths (Section 4.2). -/
@[expose] def DegenerateHeightRealizable : Set (List ℕ) :=
  { H | ∃ t : RootedTree, t.IsDegenerate ∧ t.heights.Perm H }

/-- `E(I_{H,D})` for `k`-ary trees: synchronized `(height, depth)` pairs (Section 5.1). -/
@[expose] def SyncHeightDepthRealizable (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { HD | ∃ t : RootedTree, t.IsKary k ∧ t.heightDepths.Perm HD }

/-- `E(I_{H,D})` for full `k`-ary trees (Section 5.1 / Section 6). -/
@[expose] def FullSyncHeightDepthRealizable (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { HD | ∃ t : RootedTree, t.IsFullKary k ∧ t.heightDepths.Perm HD }

/-- `E(I_{S,D})` for `k`-ary trees: synchronized `(subtreeSize, depth)` pairs (Corollary 5.1). -/
@[expose] def SyncSizeDepthRealizable (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { SD | ∃ t : RootedTree, t.IsKary k ∧ t.sizeDepths.Perm SD }

/-- `E(I_S, I_D)` for `k`-ary trees: asynchronized subtree sizes and depths (Corollary 5.1). -/
@[expose] def AsyncSizeDepthRealizable (k : ℕ) : Set (List ℕ × List ℕ) :=
  { p | ∃ t : RootedTree, t.IsKary k ∧ t.subtreeSizes.Perm p.1 ∧ t.depths.Perm p.2 }

/-- `E(I_{S,D})` for full `k`-ary trees (Corollary 5.1). -/
@[expose] def FullSyncSizeDepthRealizable (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { SD | ∃ t : RootedTree, t.IsFullKary k ∧ t.sizeDepths.Perm SD }

/-- `E(I_S, I_D)` for full `k`-ary trees (Corollary 5.1). -/
@[expose] def FullAsyncSizeDepthRealizable (k : ℕ) : Set (List ℕ × List ℕ) :=
  { p | ∃ t : RootedTree, t.IsFullKary k ∧ t.subtreeSizes.Perm p.1 ∧ t.depths.Perm p.2 }

/-- `E(I_{S,H})` for `k`-ary trees: synchronized `(subtreeSize, height)` pairs (Corollary 5.2). -/
@[expose] def SyncSizeHeightRealizable (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { SH | ∃ t : RootedTree, t.IsKary k ∧ t.sizeHeights.Perm SH }

/-- `E(I_S, I_H)` for `k`-ary trees: asynchronized subtree sizes and heights (Corollary 5.2). -/
@[expose] def AsyncSizeHeightRealizable (k : ℕ) : Set (List ℕ × List ℕ) :=
  { p | ∃ t : RootedTree, t.IsKary k ∧ t.subtreeSizes.Perm p.1 ∧ t.heights.Perm p.2 }

/-- `E(I_{S,H})` for full `k`-ary trees (Corollary 5.2). -/
@[expose] def FullSyncSizeHeightRealizable (k : ℕ) : Set (List (ℕ × ℕ)) :=
  { SH | ∃ t : RootedTree, t.IsFullKary k ∧ t.sizeHeights.Perm SH }

/-- `E(I_S, I_H)` for full `k`-ary trees (Corollary 5.2). -/
@[expose] def FullAsyncSizeHeightRealizable (k : ℕ) : Set (List ℕ × List ℕ) :=
  { p | ∃ t : RootedTree, t.IsFullKary k ∧ t.subtreeSizes.Perm p.1 ∧ t.heights.Perm p.2 }

/-- `E(I_{S,H,D})` for `k`-ary trees: synchronized `(size, (height, depth))` (Corollary 5.3). -/
@[expose] def SyncSizeHeightDepthRealizable (k : ℕ) : Set (List (ℕ × (ℕ × ℕ))) :=
  { SHD | ∃ t : RootedTree, t.IsKary k ∧ t.sizeHeightDepths.Perm SHD }

/-- `E(I_S, I_H, I_D)` for `k`-ary trees: asynchronized sizes, heights, depths
(Corollary 5.3). -/
@[expose] def AsyncSizeHeightDepthRealizable (k : ℕ) : Set (List ℕ × (List ℕ × List ℕ)) :=
  { p | ∃ t : RootedTree, t.IsKary k ∧
      t.subtreeSizes.Perm p.1 ∧ t.heights.Perm p.2.1 ∧ t.depths.Perm p.2.2 }

/-- `E(I_{S,H,D})` for full `k`-ary trees (Corollary 5.3). -/
@[expose] def FullSyncSizeHeightDepthRealizable (k : ℕ) : Set (List (ℕ × (ℕ × ℕ))) :=
  { SHD | ∃ t : RootedTree, t.IsFullKary k ∧ t.sizeHeightDepths.Perm SHD }

/-- `E(I_S, I_H, I_D)` for full `k`-ary trees (Corollary 5.3). -/
@[expose] def FullAsyncSizeHeightDepthRealizable (k : ℕ) : Set (List ℕ × (List ℕ × List ℕ)) :=
  { p | ∃ t : RootedTree, t.IsFullKary k ∧
      t.subtreeSizes.Perm p.1 ∧ t.heights.Perm p.2.1 ∧ t.depths.Perm p.2.2 }

/-- `E(I_{S,H,D})` for complete `k`-ary trees (Section 5.1, L788–792). -/
@[expose] def CompleteSyncSizeHeightDepthRealizable (k : ℕ) : Set (List (ℕ × (ℕ × ℕ))) :=
  { SHD | ∃ t : RootedTree, t.IsCompleteKary k ∧ t.sizeHeightDepths.Perm SHD }

/-- `E(I_{S,H,D})` for degenerate trees (Section 5.1, L788–792). -/
@[expose] def DegenerateSyncSizeHeightDepthRealizable : Set (List (ℕ × (ℕ × ℕ))) :=
  { SHD | ∃ t : RootedTree, t.IsDegenerate ∧ t.sizeHeightDepths.Perm SHD }

/-- `E(I_{S,ITR})` for binary trees: synchronized `(subtreeSize, inorderRank)` pairs
(Section 5.2, Corollary 5.4). -/
@[expose] def SyncSizeItrRealizable : Set (List (ℕ × ℕ)) :=
  { SI | ∃ t : BinaryTree Unit, t ≠ .nil ∧ (binSizeItrList t).Perm SI }

/-! ### Standard Binary Encodings for Tree Sequence Problems -/

/-- Binary encoding of a natural-number sequence `List ℕ`. -/
abbrev encNatList : List ℕ ↪ List Bool :=
  encList encNat

/-- Binary encoding of a synchronized pair sequence `List (ℕ × ℕ)`. -/
abbrev encPairList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encNat encNat)

/-- Binary encoding of an asynchronized pair of sequences `List ℕ × List ℕ`. -/
abbrev encAsyncPair : List ℕ × List ℕ ↪ List Bool :=
  encPair encNatList encNatList

/-- Binary encoding of a synchronized triple sequence `List (ℕ × (ℕ × ℕ))`. -/
abbrev encTripleList : List (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encList (encPair encNat (encPair encNat encNat))

/-- Binary encoding of an asynchronized triple of sequences `List ℕ × (List ℕ × List ℕ)`. -/
abbrev encAsyncTriple : List ℕ × (List ℕ × List ℕ) ↪ List Bool :=
  encPair encNatList (encPair encNatList encNatList)

/-- Encoding length of `encNatList []` is `0`. -/
@[simp]
theorem length_encNatList_nil : (encNatList []).length = 0 := by
  simp [encNatList]

/-- Encoding length of `encNatList` equals that of `encList encNat`. -/
theorem length_encNatList_eq (l : List ℕ) :
    (encNatList l).length = (encList encNat l).length := rfl

/-- Encoding length of `encNatList (a :: l)`. -/
theorem length_encNatList_cons (a : ℕ) (l : List ℕ) :
    (encNatList (a :: l)).length = 2 * (encNat a).length + 1 + (encNatList l).length := by
  simp [encNatList, length_encList]

/-- Encoding length of `encNatList (l₁ ++ l₂)` is additive. -/
theorem length_encNatList_append (l₁ l₂ : List ℕ) :
    (encNatList (l₁ ++ l₂)).length = (encNatList l₁).length + (encNatList l₂).length := by
  simp [encNatList, length_encList]

/-- Encoding length of `encAsyncPair`. -/
theorem length_encAsyncPair (p : List ℕ × List ℕ) :
    (encAsyncPair p).length = 2 * (encNatList p.1).length + 1 + (encNatList p.2).length :=
  length_encPair p

/-- Encoding length of `encAsyncTriple`. -/
theorem length_encAsyncTriple (p : List ℕ × (List ℕ × List ℕ)) :
    (encAsyncTriple p).length = 2 * (encNatList p.1).length + 1 + (encAsyncPair p.2).length :=
  length_encPair p

end Papers.arxiv_1510_00958
