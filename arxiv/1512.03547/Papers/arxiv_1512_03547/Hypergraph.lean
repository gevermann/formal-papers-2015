module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_03547.Twins
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Section 2.6: Hypergraphs

Proposition `prop:weak-is-strong` and Proposition `prop:proportion` (`main.tex:1762–1928`) of
Babai, *Graph Isomorphism in Quasipolynomial Time*.

A hypergraph on `V` is a finite family `H : Finset (Finset V)` of edges; its automorphism group
`hypAut H` consists of the permutations `σ` with `E^σ ∈ H ↔ E ∈ H`.

## Main declarations

- `prop_weak_is_strong`: in a hypergraph, weak twins are strong twins.
- `prop_proportion`: in a nonempty regular `d`-uniform hypergraph, for every `S ⊆ V` some edge
  `E` has `|E ∩ S| ≥ α d`, where `α = |S| / |V|`.
-/

public section

open Equiv Equiv.Perm Finset

namespace Papers.arxiv_1512_03547

variable {V : Type*} [DecidableEq V]

/-- The automorphism group of the hypergraph `(V, H)`. -/
def hypAut (H : Finset (Finset V)) : Subgroup (Perm V) where
  carrier := {σ | ∀ E : Finset V, E.image σ ∈ H ↔ E ∈ H}
  one_mem' _ := by simp
  mul_mem' {σ τ} hσ hτ E := by
    simp only [Set.mem_ofPred_eq] at hσ hτ
    rw [Perm.coe_mul, ← image_image, hσ, hτ]
  inv_mem' {σ} hσ E := by
    simp only [Set.mem_ofPred_eq] at hσ
    rw [← hσ, image_image, ← Perm.coe_mul, mul_inv_cancel, Perm.coe_one, image_id]

theorem mem_hypAut {H : Finset (Finset V)} {σ : Perm V} :
    σ ∈ hypAut H ↔ ∀ E : Finset V, E.image σ ∈ H ↔ E ∈ H := Iff.rfl

omit [DecidableEq V] in
/-- A transposition preserves `E` when it swaps two members or two non-members of `E`. -/
theorem swap_apply_mem_of_iff [DecidableEq V] {a b u : V} {E : Finset V} (h : a ∈ E ↔ b ∈ E)
    (hu : u ∈ E) : swap a b u ∈ E := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · exact h.mp (h1 ▸ hu)
  · exact h.mpr (h2 ▸ hu)
  · exact hu

theorem image_swap_of_iff {a b : V} {E : Finset V} (h : a ∈ E ↔ b ∈ E) :
    E.image (swap a b) = E := by
  ext w
  simp only [mem_image]
  refine ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ swap_apply_mem_of_iff h hu, fun hw ↦ ⟨swap a b w,
    swap_apply_mem_of_iff h hw, swap_apply_self _ _ _⟩⟩

/-- `E ↦ E^g` agrees with `E ↦ E^{h₁}` when `g = h₁ h₂` and `h₂` preserves `E`. -/
theorem image_mul_of_image_eq {g h₁ h₂ : Perm V} {E : Finset V} (hg : g = h₁ * h₂)
    (h₂E : E.image h₂ = E) : E.image g = E.image h₁ := by
  rw [hg, Perm.coe_mul, ← image_image, h₂E]

/-- **Proposition `prop:weak-is-strong`.** In a hypergraph, weak twins are strong twins. -/
theorem prop_weak_is_strong {H : Finset (Finset V)} {x y : V} (h : WeakTwins (hypAut H) x y) :
    StrongTwins (hypAut H) x y := by
  obtain ⟨hxy, hs | ⟨z, hzx, hzy, hz⟩⟩ := weakTwins_iff.mp h
  · exact strongTwins_iff.mpr ⟨hxy, hs⟩
  refine strongTwins_iff.mpr ⟨hxy, ?_⟩
  have hzi := (hypAut H).inv_mem hz
  rw [cyc3_inv hxy hzx.symm hzy.symm] at hzi
  -- `(x y z) = (x y)(y z)` and `(x y z)⁻¹ = (y x z) = (x y)(x z)`
  have e1 : cyc3 x y z = swap x y * swap y z := cyc3_def x y z
  have e2 : cyc3 y x z = swap x y * swap x z := by rw [cyc3_def, swap_comm y x]
  have key : ∀ E : Finset V, ∃ g ∈ hypAut H, E.image g = E.image (swap x y) := by
    intro E
    have one : (x ∈ E ↔ y ∈ E) → ∃ g ∈ hypAut H, E.image g = E.image (swap x y) := fun h ↦
      ⟨1, (hypAut H).one_mem, by rw [Perm.coe_one, image_id, image_swap_of_iff h]⟩
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · exact one (iff_of_true hxE hyE)
    · by_cases hzE : z ∈ E
      · exact ⟨_, hzi, image_mul_of_image_eq e2 (image_swap_of_iff (iff_of_true hxE hzE))⟩
      · exact ⟨_, hz, image_mul_of_image_eq e1 (image_swap_of_iff (iff_of_false hyE hzE))⟩
    · by_cases hzE : z ∈ E
      · exact ⟨_, hz, image_mul_of_image_eq e1 (image_swap_of_iff (iff_of_true hyE hzE))⟩
      · exact ⟨_, hzi, image_mul_of_image_eq e2 (image_swap_of_iff (iff_of_false hxE hzE))⟩
    · exact one (iff_of_false hxE hyE)
  intro E
  constructor
  · intro hE
    obtain ⟨g, hg, hgE⟩ := key (E.image (swap x y))
    have hss : (E.image (swap x y)).image (swap x y) = E := by
      rw [image_image]
      convert image_id (s := E)
      funext w
      simp
    rw [hss] at hgE
    rw [← hgE]
    exact (hg _).mpr hE
  · intro hE
    obtain ⟨g, hg, hgE⟩ := key E
    rw [← hgE]
    exact (hg E).mpr hE

/-- **Proposition `prop:proportion`.** Let `H` be a nonempty, regular, `d`-uniform hypergraph on
`V` and `S ⊆ V`, `α = |S| / |V|`. Then some edge `E` satisfies `|E ∩ S| ≥ α d`. -/
theorem prop_proportion [Fintype V] {H : Finset (Finset V)} (hne : H.Nonempty) {d r : ℕ}
    (hunif : ∀ E ∈ H, #E = d) (hreg : ∀ x, #{E ∈ H | x ∈ E} = r) (S : Finset V) :
    ∃ E ∈ H, (#S / Fintype.card V : ℝ) * d ≤ #(E ∩ S) := by
  have h1 : ∑ E ∈ H, #(S ∩ E) = #S * r := sum_card_inter fun a _ ↦ hreg a
  have h2 : ∑ E ∈ H, #E = Fintype.card V * r := sum_card hreg
  have h3 : ∑ E ∈ H, #E = #H * d := by rw [sum_congr rfl hunif]; simp
  by_contra! hc
  obtain ⟨E₀, hE₀⟩ := hne
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := by
    have := hc E₀ hE₀
    have h0 : (0 : ℝ) ≤ #(E₀ ∩ S) := Nat.cast_nonneg _
    by_contra hn
    have : n = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
    simp [this] at *
    linarith
  have hlt : ∀ E ∈ H, (#(S ∩ E) : ℝ) * n < #S * d := fun E hE ↦ by
    have := hc E hE
    rw [inter_comm]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hn] at this
    exact this
  have hsum := sum_lt_sum_of_nonempty ⟨E₀, hE₀⟩ hlt
  rw [← sum_mul, sum_const, nsmul_eq_mul] at hsum
  have h1' : (∑ E ∈ H, (#(S ∩ E) : ℝ)) = #S * r := by exact_mod_cast h1
  have h23 : (#H : ℝ) * d = n * r := by
    have := h2.symm.trans h3
    simp only [n]
    exact_mod_cast this.symm
  rw [h1'] at hsum
  have : (#H : ℝ) * (#S * d) = #S * r * n := by linear_combination (#S : ℝ) * h23
  linarith

end Papers.arxiv_1512_03547
