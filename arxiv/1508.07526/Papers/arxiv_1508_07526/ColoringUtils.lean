module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Tactic.FinCases

/-!
# 3-Coloring and 4-Criticality Utilities

Reusable coloring helpers for 4-critical simple graphs (`SimpleGraph.IsEdgeChromaticCritical G 4`):

1. `isEdgeChromaticCritical_four_iff`: characterization via non-3-colorability and 3-colorability of
   every single-edge deletion `G - e`.
2. `eq_of_coloring_deleteEdges_of_not_colorable`: any `(k - 1)`-coloring of `G - uv` when `G` is
   not `(k - 1)`-colorable assigns `u` and `v` the same color.
3. `exists_perm_fin3_pair` and `coloringCompEquiv`: relabeling colors in `Fin 3` to match a
   target pair of distinct colors.
4. `exists_coloring_delete_snd`, `exists_coloring_delete_fst`, and
   `exists_coloring_delete_other`: prescribed 3-colorings of `G - e` along a 2-edge path
   `u₁ ~ u₂ ~ u₃` in a 4-critical graph `G`.
5. `false_of_odd_cycle_fin3_avoiding`: an odd-length cycle in `Fin 3` avoiding a fixed color `z`
   is impossible.

## Main declarations

- `isEdgeChromaticCritical_four_iff`
- `eq_of_coloring_deleteEdges_of_not_colorable`
- `exists_perm_fin3_pair`, `coloringCompEquiv`
- `exists_coloring_delete_snd`, `exists_coloring_delete_fst`, `exists_coloring_delete_other`
- `false_of_odd_cycle_fin3_avoiding`
-/

public section

namespace Papers.arxiv_1508_07526

open SimpleGraph

/-- A graph `G` is 4-edge-chromatic-critical iff it is not 3-colorable and every single-edge
deletion `G.deleteEdges {e}` is 3-colorable. -/
theorem isEdgeChromaticCritical_four_iff {V : Type*} {G : SimpleGraph V} :
    G.IsEdgeChromaticCritical 4 ↔
      ¬ G.Colorable 3 ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable 3 :=
  isEdgeChromaticCritical_succ_iff_colorable (G := G) (k := 3)

/-- If `G` is not `k`-colorable and `G.Adj u v`, then every `k`-coloring of `G - uv` assigns
`u` and `v` the same color. -/
theorem eq_of_coloring_deleteEdges_of_not_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hnot : ¬ G.Colorable k) {u v : V} (huv : G.Adj u v)
    (C : (G.deleteEdges {s(u, v)}).Coloring (Fin k)) : C u = C v := by
  by_contra hne
  apply hnot
  refine ⟨Coloring.mk C fun {a b} hab ↦ ?_⟩
  by_cases he : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact C.valid (deleteEdges_adj.mpr ⟨hab, he⟩)

/-- Any ordered pair of distinct colors in `Fin 3` can be sent to any other ordered pair of
distinct colors by a permutation of `Fin 3`. -/
theorem exists_perm_fin3_pair {a₁ a₂ b₁ b₂ : Fin 3} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm (Fin 3), σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  classical
  let third (x y : Fin 3) : Fin 3 := -(x + y)
  have hthird_ne_fst : ∀ {x y : Fin 3}, x ≠ y → third x y ≠ x := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hthird_ne_snd : ∀ {x y : Fin 3}, x ≠ y → third x y ≠ y := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hcover : ∀ x : Fin 3, x = a₁ ∨ x = a₂ ∨ x = third a₁ a₂ := by
    intro x; fin_cases a₁ <;> fin_cases a₂ <;> fin_cases x <;> revert ha <;> decide
  let f : Fin 3 → Fin 3 := fun x ↦
    if x = a₁ then b₁ else if x = a₂ then b₂ else third b₁ b₂
  let g : Fin 3 → Fin 3 := fun y ↦
    if y = b₁ then a₁ else if y = b₂ then a₂ else third a₁ a₂
  have hleft : Function.LeftInverse g f := by
    intro x
    rcases hcover x with rfl | rfl | rfl
    · simp [f, g]
    · simp [f, g, ha.symm, hb.symm]
    · simp [f, g, hthird_ne_fst ha, hthird_ne_snd ha, hthird_ne_fst hb, hthird_ne_snd hb]
  have hright : Function.RightInverse g f := by
    intro y
    have hcoverB : y = b₁ ∨ y = b₂ ∨ y = third b₁ b₂ := by
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases y <;> revert hb <;> decide
    rcases hcoverB with rfl | rfl | rfl
    · simp [f, g]
    · simp [f, g, ha.symm, hb.symm]
    · simp [f, g, hthird_ne_fst ha, hthird_ne_snd ha, hthird_ne_fst hb, hthird_ne_snd hb]
  exact ⟨⟨f, g, hleft, hright⟩, by simp [f], by simp [f, ha.symm]⟩

/-- Post-compose a `Fin 3`-coloring with a permutation of `Fin 3`. -/
@[expose] def coloringCompEquiv {V : Type*} {G : SimpleGraph V} (C : G.Coloring (Fin 3))
    (σ : Equiv.Perm (Fin 3)) : G.Coloring (Fin 3) :=
  Coloring.mk (fun v ↦ σ (C v)) fun hab ↦ σ.injective.ne (C.valid hab)

@[simp]
theorem coloringCompEquiv_apply {V : Type*} {G : SimpleGraph V} (C : G.Coloring (Fin 3))
    (σ : Equiv.Perm (Fin 3)) (v : V) : coloringCompEquiv C σ v = σ (C v) := rfl

/-- Along a 2-edge path `u₁ ~ u₂ ~ u₃` (`u₁ ≠ u₃`) in a 4-critical graph `G`, for any distinct
colors `c₁ ≠ c₂ : Fin 3`, `G - u₂u₃` admits a 3-coloring with `u₁ ↦ c₁` and `u₂, u₃ ↦ c₂`. -/
theorem exists_coloring_delete_snd {V : Type*} {G : SimpleGraph V}
    (hcrit : G.IsEdgeChromaticCritical 4) {u₁ u₂ u₃ : V}
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h13 : u₁ ≠ u₃)
    {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) :
    ∃ C : (G.deleteEdges {s(u₂, u₃)}).Coloring (Fin 3),
      C u₁ = c₁ ∧ C u₂ = c₂ ∧ C u₃ = c₂ := by
  obtain ⟨hnot3, hdel⟩ := isEdgeChromaticCritical_four_iff.mp hcrit
  obtain ⟨C₀⟩ := hdel s(u₂, u₃) (G.mem_edgeSet.mpr h23)
  have heq23 : C₀ u₂ = C₀ u₃ := eq_of_coloring_deleteEdges_of_not_colorable hnot3 h23 C₀
  have hne12 : s(u₁, u₂) ≠ s(u₂, u₃) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact h12.ne hu
    · exact h13 hu
  have hcol12 : C₀ u₁ ≠ C₀ u₂ := C₀.valid (deleteEdges_adj.mpr ⟨h12, hne12⟩)
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_fin3_pair hcol12 hc
  refine ⟨coloringCompEquiv C₀ σ, hσ1, hσ2, ?_⟩
  simp [← heq23, hσ2]

/-- Along a 2-edge path `u₁ ~ u₂ ~ u₃` (`u₁ ≠ u₃`) in a 4-critical graph `G`, for any distinct
colors `c₁ ≠ c₂ : Fin 3`, `G - u₁u₂` admits a 3-coloring with `u₁, u₂ ↦ c₁` and `u₃ ↦ c₂`. -/
theorem exists_coloring_delete_fst {V : Type*} {G : SimpleGraph V}
    (hcrit : G.IsEdgeChromaticCritical 4) {u₁ u₂ u₃ : V}
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h13 : u₁ ≠ u₃)
    {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) :
    ∃ C : (G.deleteEdges {s(u₁, u₂)}).Coloring (Fin 3),
      C u₁ = c₁ ∧ C u₂ = c₁ ∧ C u₃ = c₂ := by
  obtain ⟨C, h3, h2, h1⟩ := exists_coloring_delete_snd hcrit h23.symm h12.symm h13.symm hc.symm
  refine ⟨Coloring.mk C fun hab ↦ C.valid (by rwa [Sym2.eq_swap]), h1, h2, h3⟩

/-- Along a 2-edge path `u₁ ~ u₂ ~ u₃` in a 4-critical graph `G`, for any edge `e ∈ G.edgeSet`
distinct from `s(u₁, u₂)` and `s(u₂, u₃)` and any distinct colors `c₁ ≠ c₂ : Fin 3`, `G - e` admits
a 3-coloring with `u₁ ↦ c₁`, `u₂ ↦ c₂`, and `u₃ ≠ c₂`. -/
theorem exists_coloring_delete_other {V : Type*} {G : SimpleGraph V}
    (hcrit : G.IsEdgeChromaticCritical 4) {u₁ u₂ u₃ : V}
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hne12 : e ≠ s(u₁, u₂)) (hne23 : e ≠ s(u₂, u₃))
    {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) :
    ∃ C : (G.deleteEdges {e}).Coloring (Fin 3),
      C u₁ = c₁ ∧ C u₂ = c₂ ∧ C u₃ ≠ c₂ := by
  obtain ⟨_, hdel⟩ := isEdgeChromaticCritical_four_iff.mp hcrit
  obtain ⟨C₀⟩ := hdel e he
  have h12' : (G.deleteEdges {e}).Adj u₁ u₂ := deleteEdges_adj.mpr ⟨h12, hne12.symm⟩
  have h23' : (G.deleteEdges {e}).Adj u₂ u₃ := deleteEdges_adj.mpr ⟨h23, hne23.symm⟩
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_fin3_pair (C₀.valid h12') hc
  refine ⟨coloringCompEquiv C₀ σ, hσ1, hσ2, ?_⟩
  have hne23' := Ne.symm ((coloringCompEquiv C₀ σ).valid h23')
  simpa [hσ2] using hne23'

/-- An odd-length cycle of vertices colored in `Fin 3` avoiding a fixed color `z : Fin 3` cannot
assign distinct colors to every consecutive pair around `Fin (2 * k + 1)`. -/
theorem false_of_odd_cycle_fin3_avoiding {k : ℕ} {f : Fin (2 * k + 1) → Fin 3} {z : Fin 3}
    (hne_z : ∀ i : Fin (2 * k + 1), f i ≠ z)
    (hne_next : ∀ i : Fin (2 * k + 1), f i ≠ f (i + 1)) : False := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact hne_next 0 (congrArg f (Fin.ext (by omega)))
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  let a := f 0
  let b := f ⟨1, by omega⟩
  have h01 : (0 : Fin (2 * k + 1)) + 1 = ⟨1, by omega⟩ := by
    ext; simp [Nat.mod_eq_of_lt (show 1 < 2 * k + 1 by omega)]
  have hab : a ≠ b := by
    dsimp [a, b]
    rw [← h01]
    exact hne_next 0
  have haz : a ≠ z := hne_z 0
  have hbz : b ≠ z := hne_z ⟨1, by omega⟩
  have htwo_gen : ∀ a' b' z' x : Fin 3,
      a' ≠ b' → a' ≠ z' → b' ≠ z' → x ≠ z' → x = a' ∨ x = b' := by
    intro a' b' z' x h1 h2 h3 h4
    fin_cases z' <;> fin_cases a' <;> fin_cases b' <;> fin_cases x <;>
      revert h1 h2 h3 h4 <;> decide
  have htwo : ∀ x : Fin 3, x ≠ z → x = a ∨ x = b :=
    fun x hx ↦ htwo_gen a b z x hab haz hbz hx
  have halt : ∀ m : ℕ, ∀ hm : m < 2 * k + 1,
      (Even m → f ⟨m, hm⟩ = a) ∧ (Odd m → f ⟨m, hm⟩ = b) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨fun _ ↦ rfl, fun hodd ↦ absurd hodd (by decide)⟩
    | succ m ih =>
      intro hm
      have hm0 : m < 2 * k + 1 := Nat.lt_of_succ_lt hm
      have hsucc : (⟨m, hm0⟩ : Fin (2 * k + 1)) + 1 = ⟨m + 1, hm⟩ := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
      have hne_prev : f ⟨m, hm0⟩ ≠ f ⟨m + 1, hm⟩ := hsucc ▸ hne_next ⟨m, hm0⟩
      have hxz : f ⟨m + 1, hm⟩ ≠ z := hne_z ⟨m + 1, hm⟩
      rcases ih hm0 with ⟨ih_even, ih_odd⟩
      constructor
      · intro hev
        have hm_odd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        have hfm : f ⟨m, hm0⟩ = b := ih_odd hm_odd
        rcases htwo (f ⟨m + 1, hm⟩) hxz with h | h
        · exact h
        · exact absurd (hfm.trans h.symm) hne_prev
      · intro hodd
        have hm_even : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have hfm : f ⟨m, hm0⟩ = a := ih_even hm_even
        rcases htwo (f ⟨m + 1, hm⟩) hxz with h | h
        · exact absurd (hfm.trans h.symm) hne_prev
        · exact h
  have hlast_eq : f ⟨2 * k, by omega⟩ = a :=
    (halt (2 * k) (by omega)).1 ⟨k, by omega⟩
  have hlast_next : (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) + 1 = 0 := by
    ext
    simp [Fin.val_add]
  have hcontra := hne_next ⟨2 * k, by omega⟩
  rw [hlast_next, hlast_eq] at hcontra
  exact hcontra rfl

end Papers.arxiv_1508_07526

end
