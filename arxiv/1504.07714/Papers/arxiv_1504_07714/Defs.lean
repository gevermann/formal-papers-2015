module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, N. K. Sudev, K. P. Chithra, "On
   the Pythagorean Holes of Certain Graphs", arXiv:1504.07714 (v1),
   https://arxiv.org/abs/1504.07714. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.NumberTheory.PythagoreanTriples
public import PaperLib.Combinatorics.Domination.Basic

/-!
# Core Definitions for Pythagorean Holes of Graphs

This module defines primitive holes, Pythagorean holes, typed Pythagorean holes, set-graphs,
graphical embodiments of Pythagorean triples, and finite and infinite Jaco graphs of order `1`,
stated on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `primitiveHoleFinset`, `primitiveHoleNumber`, `primitiveDegree`: `3`-cliques (triangles) in a
  finite simple graph and their incident counts.
- `IsOrderedPythagoreanTriple`, `IsPrimitivePythagoreanTriple`: ordered positive integer
  Pythagorean triples `(a, b, c)` with `0 < a < b < c` and `a ^ 2 + b ^ 2 = c ^ 2`.
- `IsPythagoreanHole`, `pythagoreanHoleFinset`, `pythagoreanHoleNumber`: triangles whose vertex
  degrees form an ordered Pythagorean triple.
- `IsPythagoreanHoleOfType`, `pythagoreanHoleFinsetOfType`, `pythagoreanHoleNumberOfType`:
  Pythagorean holes whose degree triple is a positive integer multiple of `(a, b, c)`.
- `SetGraphVertex`, `setGraph`, `setGraphFin`: intersection graphs on non-empty subsets.
- `EmbodimentVertex`, `graphicalEmbodiment`: nested-attachment graphical embodiment of a
  Pythagorean triple `(n₁, n₂, n₃)`.
- `jacoInDegree`, `jacoOutDegree`, `infJacoAdj`, `jacoGraph`: the infinite Jaco digraph
  `J_∞(1)` and finite underlying undirected Jaco graphs `J*_n(1)`.

## Source correspondence

- `Paper-3-Revised.tex:74-76`: primitive hole, primitive hole number `h(G)`, and primitive
  degree `d^p_G(v)`.
- `Paper-3-Revised.tex:89-91`: Definition 1.1 (set-graph `G_{A^{(n)}}`).
- `Paper-3-Revised.tex:131, 135-139`: Definition 2.1 (Pythagorean triple and Pythagorean hole
  number `h^p(G)`).
- `Paper-3-Revised.tex:145-156`: Definition 2.2 and Theorem 2.3 construction (graphical
  embodiment of a Pythagorean triple).
- `Paper-3-Revised.tex:292-294, 315-317`: Definition 4.1 (infinite and finite Jaco graphs
  `J_∞(1)`, `J_n(1)`, `J*_n(1)`) and typed Pythagorean hole counts `h^p_{t_i}(G)`.
-/

namespace Papers.arxiv_1504_07714

open SimpleGraph

public section

/-! ### Primitive Holes -/

/-- The finset of primitive holes (`3`-cliques / triangles) of a finite simple graph `G`. -/
def primitiveHoleFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset V) :=
  G.cliqueFinset 3

lemma primitiveHoleFinset_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    primitiveHoleFinset G = G.cliqueFinset 3 := by
  unfold primitiveHoleFinset
  rfl

@[simp]
lemma mem_primitiveHoleFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {s : Finset V} :
    s ∈ primitiveHoleFinset G ↔ G.IsNClique 3 s := by
  rw [primitiveHoleFinset_def, SimpleGraph.mem_cliqueFinset_iff]

/-- Existence of a primitive hole in `G` is equivalent to existence of a `3`-cycle in `G`. -/
theorem primitiveHoleFinset_nonempty_iff_exists_cycle {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (primitiveHoleFinset G).Nonempty ↔
      ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = 3 := by
  rw [← SimpleGraph.is3Clique_iff_exists_cycle_length_three]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, (mem_primitiveHoleFinset_iff G).mp hs⟩,
    fun ⟨s, hs⟩ ↦ ⟨s, (mem_primitiveHoleFinset_iff G).mpr hs⟩⟩

/-- The primitive hole number `h(G)` of a finite simple graph `G`, counting triangles in `G`. -/
def primitiveHoleNumber {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  (primitiveHoleFinset G).card

lemma primitiveHoleNumber_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    primitiveHoleNumber G = (primitiveHoleFinset G).card := by
  unfold primitiveHoleNumber
  rfl

/-- Isomorphic finite simple graphs have equal primitive hole numbers. -/
theorem primitiveHoleNumber_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (e : G ≃g H) :
    primitiveHoleNumber G = primitiveHoleNumber H := by
  rw [primitiveHoleNumber_def, primitiveHoleNumber_def]
  refine Finset.card_bij (fun s _ ↦ s.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro s hs
    rw [mem_primitiveHoleFinset_iff] at hs ⊢
    exact ⟨fun a ha b hb hab ↦ by
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      change H.Adj (e a') (e b')
      rw [e.map_adj_iff]
      exact hs.1 ha' hb' (fun h ↦ hab (congrArg e h)),
      by simp [hs.2]⟩
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro t ht
    rw [mem_primitiveHoleFinset_iff] at ht
    refine ⟨t.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [mem_primitiveHoleFinset_iff]
      exact ⟨fun a ha b hb hab ↦ by
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        change G.Adj (e.symm a') (e.symm b')
        rw [e.symm.map_adj_iff]
        exact ht.1 ha' hb' (fun h ↦ hab (congrArg e.symm h)),
        by simp [ht.2]⟩
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

/-- The primitive degree `d^p_G(v)` of a vertex `v` in `G`, i.e., the number of primitive holes
containing `v`. -/
def primitiveDegree {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : ℕ :=
  ((primitiveHoleFinset G).filter (fun s ↦ v ∈ s)).card

lemma primitiveDegree_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    primitiveDegree G v = ((primitiveHoleFinset G).filter (fun s ↦ v ∈ s)).card := by
  unfold primitiveDegree
  rfl

/-! ### Pythagorean Triples and Pythagorean Holes -/

/-- An ordered triple `(a, b, c)` of positive integers is a Pythagorean triple if
`0 < a < b < c` and `a ^ 2 + b ^ 2 = c ^ 2`. -/
def IsOrderedPythagoreanTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2

lemma isOrderedPythagoreanTriple_iff (a b c : ℕ) :
    IsOrderedPythagoreanTriple a b c ↔ 0 < a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2 := by
  unfold IsOrderedPythagoreanTriple
  rfl

instance instDecidableIsOrderedPythagoreanTriple (a b c : ℕ) :
    Decidable (IsOrderedPythagoreanTriple a b c) :=
  decidable_of_iff (0 < a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2)
    (isOrderedPythagoreanTriple_iff a b c).symm

/-- Bridge from `IsOrderedPythagoreanTriple` on `ℕ` to Mathlib's `PythagoreanTriple` on `ℤ`. -/
theorem IsOrderedPythagoreanTriple.pythagoreanTriple {a b c : ℕ}
    (h : IsOrderedPythagoreanTriple a b c) :
    PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
  rw [isOrderedPythagoreanTriple_iff] at h
  rcases h with ⟨_, _, _, heq⟩
  unfold PythagoreanTriple
  have hcast : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := congrArg Nat.cast heq
  push_cast at hcast
  linarith [sq (a : ℤ), sq (b : ℤ), sq (c : ℤ)]

/-- Scaling an ordered Pythagorean triple by a positive integer yields an ordered Pythagorean
triple. -/
theorem IsOrderedPythagoreanTriple.mul {a b c k : ℕ}
    (h : IsOrderedPythagoreanTriple a b c) (hk : 0 < k) :
    IsOrderedPythagoreanTriple (k * a) (k * b) (k * c) := by
  rw [isOrderedPythagoreanTriple_iff] at h ⊢
  rcases h with ⟨ha, hab, hbc, heq⟩
  refine ⟨Nat.mul_pos hk ha, Nat.mul_lt_mul_of_pos_left hab hk,
    Nat.mul_lt_mul_of_pos_left hbc hk, ?_⟩
  calc
    (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) := by ring
    _ = k ^ 2 * c ^ 2 := by rw [heq]
    _ = (k * c) ^ 2 := by ring

/-- The smallest leg of an ordered positive Pythagorean triple is at least `3`. -/
theorem IsOrderedPythagoreanTriple.three_le_left {a b c : ℕ}
    (h : IsOrderedPythagoreanTriple a b c) :
    3 ≤ a := by
  rw [isOrderedPythagoreanTriple_iff] at h
  rcases h with ⟨ha, hab, hbc, heq⟩
  by_contra hlt
  have ha2 : a = 1 ∨ a = 2 := by omega
  rcases ha2 with rfl | rfl
  · nlinarith
  · nlinarith

/-- In an ordered Pythagorean triple `(a, b, c)`, the legs `a` and `b` cannot both be odd. -/
theorem IsOrderedPythagoreanTriple.not_both_odd {a b c : ℕ}
    (h : IsOrderedPythagoreanTriple a b c) :
    ¬ (Odd a ∧ Odd b) := by
  rw [isOrderedPythagoreanTriple_iff] at h
  rcases h with ⟨_, _, _, heq⟩
  rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
  have hmod : (2 * m + 1) ^ 2 + (2 * n + 1) ^ 2 ≡ 2 [MOD 4] := by
    have : (2 * m + 1) ^ 2 + (2 * n + 1) ^ 2 =
        4 * (m ^ 2 + m + n ^ 2 + n) + 2 := by ring
    rw [this, Nat.ModEq, Nat.mul_add_mod_self_left]
  rw [heq] at hmod
  have hcmod : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
    have h2 : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
    rcases h2 with h0 | h1
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      left
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this, Nat.mul_mod_right]
    · have : c = 2 * (c / 2) + 1 := by omega
      right
      rw [this]
      have hsq : (2 * (c / 2) + 1) ^ 2 = 4 * ((c / 2) ^ 2 + c / 2) + 1 := by ring
      rw [hsq, Nat.mul_add_mod_self_left]
  change c ^ 2 % 4 = 2 % 4 at hmod
  omega

/-- A primitive ordered Pythagorean triple has `gcd(a, b, c) = 1`. -/
def IsPrimitivePythagoreanTriple (a b c : ℕ) : Prop :=
  IsOrderedPythagoreanTriple a b c ∧ Nat.gcd (Nat.gcd a b) c = 1

lemma isPrimitivePythagoreanTriple_iff (a b c : ℕ) :
    IsPrimitivePythagoreanTriple a b c ↔
      IsOrderedPythagoreanTriple a b c ∧ Nat.gcd (Nat.gcd a b) c = 1 := by
  unfold IsPrimitivePythagoreanTriple
  rfl

instance instDecidableIsPrimitivePythagoreanTriple (a b c : ℕ) :
    Decidable (IsPrimitivePythagoreanTriple a b c) :=
  decidable_of_iff (IsOrderedPythagoreanTriple a b c ∧ Nat.gcd (Nat.gcd a b) c = 1)
    (isPrimitivePythagoreanTriple_iff a b c).symm

/-- A primitive hole `s` of `G` is a Pythagorean hole if its three vertices can be ordered as
`u, v, w` so that `(G.degree u, G.degree v, G.degree w)` is an ordered Pythagorean triple. -/
def IsPythagoreanHole {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (s : Finset V) : Prop :=
  G.IsNClique 3 s ∧ ∃ u v w : V, ({u, v, w} : Finset V) = s ∧
    IsOrderedPythagoreanTriple (G.degree u) (G.degree v) (G.degree w)

lemma isPythagoreanHole_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (s : Finset V) :
    IsPythagoreanHole G s ↔
      G.IsNClique 3 s ∧ ∃ u v w : V, ({u, v, w} : Finset V) = s ∧
        IsOrderedPythagoreanTriple (G.degree u) (G.degree v) (G.degree w) := by
  unfold IsPythagoreanHole
  rfl

/-- The finset of Pythagorean holes of a finite simple graph `G`. -/
def pythagoreanHoleFinset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset (Finset V) :=
  (primitiveHoleFinset G).filter (fun s ↦
    ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s, ({u, v, w} : Finset V) = s ∧
      IsOrderedPythagoreanTriple (G.degree u) (G.degree v) (G.degree w))

@[simp]
lemma mem_pythagoreanHoleFinset_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {s : Finset V} :
    s ∈ pythagoreanHoleFinset G ↔ IsPythagoreanHole G s := by
  unfold pythagoreanHoleFinset
  rw [Finset.mem_filter, mem_primitiveHoleFinset_iff, isPythagoreanHole_iff,
    and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨u, _, v, _, w, _, hs, hp⟩
    exact ⟨u, v, w, hs, hp⟩
  · rintro ⟨u, v, w, rfl, hp⟩
    exact ⟨u, by simp, v, by simp, w, by simp, rfl, hp⟩

/-- The Pythagorean hole number `h^p(G)` of a finite simple graph `G`. -/
def pythagoreanHoleNumber {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  (pythagoreanHoleFinset G).card

lemma pythagoreanHoleNumber_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    pythagoreanHoleNumber G = (pythagoreanHoleFinset G).card := by
  unfold pythagoreanHoleNumber
  rfl

/-- Every Pythagorean hole is a primitive hole, so `h^p(G) ≤ h(G)`. -/
theorem pythagoreanHoleNumber_le_primitiveHoleNumber {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    pythagoreanHoleNumber G ≤ primitiveHoleNumber G := by
  rw [pythagoreanHoleNumber_def, primitiveHoleNumber_def]
  exact Finset.card_filter_le _ _

/-- A primitive hole `s` of `G` is a Pythagorean hole of type `(a, b, c)` if its vertices can
be ordered as `u, v, w` with degrees `(l * a, l * b, l * c)` for some positive integer `l`. -/
def IsPythagoreanHoleOfType {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b c : ℕ) (s : Finset V) : Prop :=
  G.IsNClique 3 s ∧ ∃ l : ℕ, 0 < l ∧ ∃ u v w : V, ({u, v, w} : Finset V) = s ∧
    G.degree u = l * a ∧ G.degree v = l * b ∧ G.degree w = l * c

lemma isPythagoreanHoleOfType_iff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b c : ℕ) (s : Finset V) :
    IsPythagoreanHoleOfType G a b c s ↔
      G.IsNClique 3 s ∧ ∃ l : ℕ, 0 < l ∧ ∃ u v w : V, ({u, v, w} : Finset V) = s ∧
        G.degree u = l * a ∧ G.degree v = l * b ∧ G.degree w = l * c := by
  unfold IsPythagoreanHoleOfType
  rfl

/-- Every Pythagorean hole of type `(a, b, c)` where `(a, b, c)` is an ordered Pythagorean
triple is a Pythagorean hole. -/
theorem IsPythagoreanHoleOfType.isPythagoreanHole {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {a b c : ℕ} {s : Finset V}
    (ht : IsOrderedPythagoreanTriple a b c) (hs : IsPythagoreanHoleOfType G a b c s) :
    IsPythagoreanHole G s := by
  rw [isPythagoreanHoleOfType_iff] at hs
  rw [isPythagoreanHole_iff]
  rcases hs with ⟨hcl, l, hl, u, v, w, hset, hdu, hdv, hdw⟩
  refine ⟨hcl, u, v, w, hset, ?_⟩
  rw [hdu, hdv, hdw]
  exact ht.mul hl

/-- The finset of Pythagorean holes of type `(a, b, c)` in a finite simple graph `G`. -/
def pythagoreanHoleFinsetOfType {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b c : ℕ) : Finset (Finset V) :=
  (primitiveHoleFinset G).filter (fun s ↦
    ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s,
      ({u, v, w} : Finset V) = s ∧
      0 < G.degree u / a ∧
      G.degree u = (G.degree u / a) * a ∧
      G.degree v = (G.degree u / a) * b ∧
      G.degree w = (G.degree u / a) * c)

@[simp]
lemma mem_pythagoreanHoleFinsetOfType_iff {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {a b c : ℕ} (ha : 0 < a) {s : Finset V} :
    s ∈ pythagoreanHoleFinsetOfType G a b c ↔ IsPythagoreanHoleOfType G a b c s := by
  unfold pythagoreanHoleFinsetOfType
  rw [Finset.mem_filter, mem_primitiveHoleFinset_iff, isPythagoreanHoleOfType_iff,
    and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨u, _, v, _, w, _, hs, hl0, hdu, hdv, hdw⟩
    exact ⟨G.degree u / a, hl0, u, v, w, hs, hdu, hdv, hdw⟩
  · rintro ⟨l, hl, u, v, w, rfl, hdu, hdv, hdw⟩
    have hdiv : G.degree u / a = l := by
      rw [hdu, Nat.mul_div_cancel l ha]
    refine ⟨u, by simp, v, by simp, w, by simp, rfl, ?_⟩
    rw [hdiv]
    exact ⟨hl, hdu, hdv, hdw⟩

/-- The number `h^p_t(G)` of Pythagorean holes of type `t = (a, b, c)` in `G`. -/
def pythagoreanHoleNumberOfType {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b c : ℕ) : ℕ :=
  (pythagoreanHoleFinsetOfType G a b c).card

lemma pythagoreanHoleNumberOfType_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (a b c : ℕ) :
    pythagoreanHoleNumberOfType G a b c = (pythagoreanHoleFinsetOfType G a b c).card := by
  unfold pythagoreanHoleNumberOfType
  rfl

/-! ### Set-Graphs -/

/-- The vertex type of the set-graph on a finite ground set `A`: non-empty subsets of `A`. -/
abbrev SetGraphVertex {α : Type*} (A : Finset α) : Type _ :=
  {S : Finset α // S ⊆ A ∧ S.Nonempty}

/-- The set-graph `G_A` on a finite ground set `A`: two distinct non-empty subsets of `A` are
adjacent if and only if they have non-empty intersection (`Paper-3-Revised.tex:89-91`). -/
def setGraph {α : Type*} [DecidableEq α] (A : Finset α) : SimpleGraph (SetGraphVertex A) where
  Adj S T := S ≠ T ∧ (S.1 ∩ T.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma setGraph_adj_iff {α : Type*} [DecidableEq α] (A : Finset α) (S T : SetGraphVertex A) :
    (setGraph A).Adj S T ↔ S ≠ T ∧ (S.1 ∩ T.1).Nonempty := by
  unfold setGraph
  rfl

instance instDecidableRelSetGraphAdj {α : Type*} [DecidableEq α] (A : Finset α) :
    DecidableRel (setGraph A).Adj :=
  fun S T ↦ decidable_of_iff (S ≠ T ∧ (S.1 ∩ T.1).Nonempty) (setGraph_adj_iff A S T).symm

/-- The canonical set-graph `G_{A^{(n)}}` on `Fin n`. -/
abbrev setGraphFin (n : ℕ) : SimpleGraph (SetGraphVertex (Finset.univ : Finset (Fin n))) :=
  setGraph Finset.univ

/-! ### Graphical Embodiment of a Pythagorean Triple -/

/-- The vertex type of the nested-attachment graphical embodiment of `(n₁, n₂, n₃)`:
`Fin 3` represents the core triangle `(v₁, v₂, v₃)`, `Fin (n₁ - 2)` represents `V₁`,
`Fin (n₂ - n₁)` represents `V₂`, and `Fin (n₃ - n₂)` represents `V₃`. -/
abbrev EmbodimentVertex (n₁ n₂ n₃ : ℕ) : Type :=
  Fin 3 ⊕ Fin (n₁ - 2) ⊕ Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂)

/-- Boolean adjacency function for the nested-attachment graphical embodiment of `(n₁, n₂, n₃)`. -/
def embAdjBool (n₁ n₂ n₃ : ℕ) :
    EmbodimentVertex n₁ n₂ n₃ → EmbodimentVertex n₁ n₂ n₃ → Bool
  | .inl i, .inl j => decide (i ≠ j)
  | .inl _, .inr (.inl _) => true
  | .inl i, .inr (.inr (.inl _)) => decide (i = 1 ∨ i = 2)
  | .inl i, .inr (.inr (.inr _)) => decide (i = 2)
  | .inr (.inl _), .inl _ => true
  | .inr (.inr (.inl _)), .inl j => decide (j = 1 ∨ j = 2)
  | .inr (.inr (.inr _)), .inl j => decide (j = 2)
  | .inr _, .inr _ => false

/-- Adjacency predicate for the nested-attachment graphical embodiment of `(n₁, n₂, n₃)`. -/
def embAdjRel (n₁ n₂ n₃ : ℕ) (u v : EmbodimentVertex n₁ n₂ n₃) : Prop :=
  embAdjBool n₁ n₂ n₃ u v = true

lemma embAdjRel_symm (n₁ n₂ n₃ : ℕ) (u v : EmbodimentVertex n₁ n₂ n₃) :
    embAdjRel n₁ n₂ n₃ u v → embAdjRel n₁ n₂ n₃ v u := by
  unfold embAdjRel
  rcases u with i | u | u | u <;> rcases v with j | v | v | v <;>
    unfold embAdjBool <;> simp only [decide_eq_true_eq, Bool.false_eq_true] <;> tauto

lemma embAdjRel_loopless (n₁ n₂ n₃ : ℕ) (u : EmbodimentVertex n₁ n₂ n₃) :
    ¬ embAdjRel n₁ n₂ n₃ u u := by
  unfold embAdjRel
  rcases u with i | u | u | u <;> unfold embAdjBool <;> simp

instance instDecidableRelEmbAdjRel (n₁ n₂ n₃ : ℕ) : DecidableRel (embAdjRel n₁ n₂ n₃) :=
  fun u v ↦ inferInstanceAs (Decidable (embAdjBool n₁ n₂ n₃ u v = true))

/-- The nested-attachment graphical embodiment of a Pythagorean triple `(n₁, n₂, n₃)` constructed
in Theorem 2.3 (`Paper-3-Revised.tex:151-156`). -/
def graphicalEmbodiment (n₁ n₂ n₃ : ℕ) : SimpleGraph (EmbodimentVertex n₁ n₂ n₃) where
  Adj := embAdjRel n₁ n₂ n₃
  symm := ⟨embAdjRel_symm n₁ n₂ n₃⟩
  loopless := ⟨embAdjRel_loopless n₁ n₂ n₃⟩

lemma graphicalEmbodiment_adj_iff (n₁ n₂ n₃ : ℕ) (u v : EmbodimentVertex n₁ n₂ n₃) :
    (graphicalEmbodiment n₁ n₂ n₃).Adj u v ↔ embAdjRel n₁ n₂ n₃ u v := by
  unfold graphicalEmbodiment
  rfl

instance instDecidableRelGraphicalEmbodimentAdj (n₁ n₂ n₃ : ℕ) :
    DecidableRel (graphicalEmbodiment n₁ n₂ n₃).Adj :=
  fun u v ↦ decidable_of_iff (embAdjRel n₁ n₂ n₃ u v)
    (graphicalEmbodiment_adj_iff n₁ n₂ n₃ u v).symm

@[simp]
lemma graphicalEmbodiment_adj_inl_inl {n₁ n₂ n₃ : ℕ} (i j : Fin 3) :
    (graphicalEmbodiment n₁ n₂ n₃).Adj (.inl i) (.inl j) ↔ i ≠ j := by
  rw [graphicalEmbodiment_adj_iff]
  unfold embAdjRel embAdjBool
  simp

@[simp]
lemma graphicalEmbodiment_adj_inl_v1 {n₁ n₂ n₃ : ℕ} (i : Fin 3) (x : Fin (n₁ - 2)) :
    (graphicalEmbodiment n₁ n₂ n₃).Adj (.inl i) (.inr (.inl x)) := by
  rw [graphicalEmbodiment_adj_iff]
  unfold embAdjRel embAdjBool
  simp

@[simp]
lemma graphicalEmbodiment_adj_inl_v2 {n₁ n₂ n₃ : ℕ} (i : Fin 3) (y : Fin (n₂ - n₁)) :
    (graphicalEmbodiment n₁ n₂ n₃).Adj (.inl i) (.inr (.inr (.inl y))) ↔ i = 1 ∨ i = 2 := by
  rw [graphicalEmbodiment_adj_iff]
  unfold embAdjRel embAdjBool
  simp

@[simp]
lemma graphicalEmbodiment_adj_inl_v3 {n₁ n₂ n₃ : ℕ} (i : Fin 3) (z : Fin (n₃ - n₂)) :
    (graphicalEmbodiment n₁ n₂ n₃).Adj (.inl i) (.inr (.inr (.inr z))) ↔ i = 2 := by
  rw [graphicalEmbodiment_adj_iff]
  unfold embAdjRel embAdjBool
  simp

@[simp]
lemma graphicalEmbodiment_not_adj_inr_inr {n₁ n₂ n₃ : ℕ}
    (u v : Fin (n₁ - 2) ⊕ Fin (n₂ - n₁) ⊕ Fin (n₃ - n₂)) :
    ¬ (graphicalEmbodiment n₁ n₂ n₃).Adj (.inr u) (.inr v) := by
  rw [graphicalEmbodiment_adj_iff]
  unfold embAdjRel
  rcases u with _ | u | u <;> rcases v with _ | v | v <;> unfold embAdjBool <;> simp

/-! ### Infinite and Finite Jaco Graphs of Order 1 -/

/-- The in-degree `d^-(v_i)` of vertex `v_i` (`1`-indexed) in the infinite Jaco graph `J_∞(1)`,
defined recursively by `d^-(v_i) = |{k ∈ {1, ..., i - 1} : i ≤ 2 * k - d^-(v_k)}|`. -/
def jacoInDegree : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    ((Finset.Ico 1 (i + 1)).attach.filter
      (fun k ↦ i + 1 ≤ 2 * k.1 - jacoInDegree k.1)).card
termination_by n => n
decreasing_by
  all_goals
    first
    | (have hlt := (Finset.mem_Ico.mp k.2).2; omega)
    | exact (Finset.mem_Ico.mp a.2).2

lemma jacoInDegree_zero : jacoInDegree 0 = 0 := by
  simp [jacoInDegree]

lemma jacoInDegree_succ (i : ℕ) :
    jacoInDegree (i + 1) =
      ((Finset.Ico 1 (i + 1)).filter (fun k ↦ i + 1 ≤ 2 * k - jacoInDegree k)).card := by
  rw [jacoInDegree]
  refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hk
    exact Finset.mem_filter.mpr ⟨k.2, hk⟩
  · intro k₁ _ k₂ _ h
    exact Subtype.ext h
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
    exact ⟨⟨k, hk1⟩, by simpa using hk2, rfl⟩

lemma jacoInDegree_one : jacoInDegree 1 = 0 := by
  simp [jacoInDegree_succ]

/-- The out-degree `d^+(v_i) = i - d^-(v_i)` of vertex `v_i` (`1`-indexed) in `J_∞(1)`. -/
def jacoOutDegree (i : ℕ) : ℕ :=
  i - jacoInDegree i

lemma jacoOutDegree_def (i : ℕ) : jacoOutDegree i = i - jacoInDegree i := by
  unfold jacoOutDegree
  rfl

/-- Directed adjacency in the infinite Jaco digraph `J_∞(1)` (`1`-indexed vertices `v_i, v_j`):
`(v_i, v_j) ∈ E(J_∞(1))` iff `1 ≤ i < j ≤ 2 * i - d^-(v_i)` (`Paper-3-Revised.tex:292-294`). -/
def infJacoAdj (i j : ℕ) : Prop :=
  1 ≤ i ∧ i < j ∧ j ≤ 2 * i - jacoInDegree i

lemma infJacoAdj_iff (i j : ℕ) :
    infJacoAdj i j ↔ 1 ≤ i ∧ i < j ∧ j ≤ 2 * i - jacoInDegree i := by
  unfold infJacoAdj
  rfl

instance instDecidableInfJacoAdj (i j : ℕ) : Decidable (infJacoAdj i j) :=
  decidable_of_iff (1 ≤ i ∧ i < j ∧ j ≤ 2 * i - jacoInDegree i) (infJacoAdj_iff i j).symm

/-- The underlying undirected simple graph `J*_n(1)` of the finite Jaco graph `J_n(1)` on `Fin n`,
where `u : Fin n` corresponds to `1`-indexed vertex `v_{u.1 + 1}`
(`Paper-3-Revised.tex:292-294`). -/
def jacoGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (infJacoAdj (u.1 + 1) (v.1 + 1) ∨ infJacoAdj (v.1 + 1) (u.1 + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma jacoGraph_adj_iff (n : ℕ) (u v : Fin n) :
    (jacoGraph n).Adj u v ↔
      u ≠ v ∧ (infJacoAdj (u.1 + 1) (v.1 + 1) ∨ infJacoAdj (v.1 + 1) (u.1 + 1)) := by
  unfold jacoGraph
  rfl

instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (infJacoAdj (u.1 + 1) (v.1 + 1) ∨ infJacoAdj (v.1 + 1) (u.1 + 1)))
    (jacoGraph_adj_iff n u v).symm

end

end Papers.arxiv_1504_07714
