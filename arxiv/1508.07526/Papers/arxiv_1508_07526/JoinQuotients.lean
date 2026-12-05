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

public import Papers.arxiv_1508_07526.Defs

import Mathlib.Tactic.FinCases

/-!
# Quotient and Adjacency Lemmas for Graph Constructions

Pairwise pre-quotient equivalence characterizations, injectivity/distinctness lemmas, and
explicit adjacency characterizations for `ringJoin3`, `ringJoinCycle`, `joinG3`, and `joinG4`.
-/

public section

namespace Papers.arxiv_1508_07526

open SimpleGraph

/-! ### 1. Construction 1 (`ringJoin3`) Quotient & Adjacency -/

section RingJoin3

variable {V₁ V₂ V₃ : Type*}

/-- Pairwise equivalence characterization on pre-quotient elements for `ringJoin3`. -/
private def RingJoin3PairRel (u₁ u₃ : V₁) (v₁ v₃ : V₂) (w₁ w₃ : V₃) :
    Option (V₁ ⊕ V₂ ⊕ V₃) → Option (V₁ ⊕ V₂ ⊕ V₃) → Prop
  | x, y => x = y ∨
      RingJoin3Step u₁ u₃ v₁ v₃ w₁ w₃ x y ∨
      RingJoin3Step u₁ u₃ v₁ v₃ w₁ w₃ y x

private lemma ringJoin3PairRel_of_eqvGen {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃)
    {x y : Option (V₁ ⊕ V₂ ⊕ V₃)}
    (h : Relation.EqvGen (RingJoin3Step u₁ u₃ v₁ v₃ w₁ w₃) x y) :
    RingJoin3PairRel u₁ u₃ v₁ v₃ w₁ w₃ x y := by
  induction h with
  | rel _ _ hxy => exact Or.inr (Or.inl hxy)
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h1 | h1
    · exact ih₂
    · rcases ih₂ with rfl | h2 | h2
      · exact Or.inr (Or.inl h1)
      · cases h1 <;> cases h2; exact absurd rfl hv
      · cases h1 <;> cases h2
        · exact Or.inl rfl
        · exact absurd rfl hw
        · exact Or.inl rfl
        · exact absurd rfl hw
        · exact Or.inl rfl
    · rcases ih₂ with rfl | h2 | h2
      · exact Or.inr (Or.inr h1)
      · cases h1 <;> cases h2
        · exact Or.inl rfl
        · exact absurd rfl hu
        · exact absurd rfl hu
        · exact Or.inl rfl
        · exact Or.inl rfl
      · cases h1 <;> cases h2; exact absurd rfl hv

private theorem ringJoin3_eq_iff {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃)
    {x y : Option (V₁ ⊕ V₂ ⊕ V₃)} :
    Quotient.mk (ringJoin3Setoid u₁ u₃ v₁ v₃ w₁ w₃) x =
      Quotient.mk (ringJoin3Setoid u₁ u₃ v₁ v₃ w₁ w₃) y ↔
      RingJoin3PairRel u₁ u₃ v₁ v₃ w₁ w₃ x y := by
  refine ⟨fun h ↦ ringJoin3PairRel_of_eqvGen hu hv hw (Quotient.exact h), fun h ↦ ?_⟩
  rcases h with rfl | h | h
  · rfl
  · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
  · exact (Quotient.sound (Relation.EqvGen.rel _ _ h)).symm

theorem ringJoin3Center_ne_in₁ (u₁ u₃ : V₁) (v₁ v₃ : V₂) (w₁ w₃ : V₃)
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) (x : V₁) :
    ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃ ≠ ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ x := by
  intro h; rcases (ringJoin3_eq_iff hu hv hw).mp h with h1 | h1 | h1 <;> cases h1

theorem ringJoin3Center_ne_in₂ (u₁ u₃ : V₁) (v₁ v₃ : V₂) (w₁ w₃ : V₃)
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) (x : V₂) :
    ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃ ≠ ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ x := by
  intro h; rcases (ringJoin3_eq_iff hu hv hw).mp h with h1 | h1 | h1 <;> cases h1

theorem ringJoin3Center_ne_in₃ (u₁ u₃ : V₁) (v₁ v₃ : V₂) (w₁ w₃ : V₃)
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) (x : V₃) :
    ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃ ≠ ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ x := by
  intro h; rcases (ringJoin3_eq_iff hu hv hw).mp h with h1 | h1 | h1 <;> cases h1

theorem ringJoin3In₁_injective {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) :
    Function.Injective (ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃) := by
  intro x y h
  rcases (ringJoin3_eq_iff hu hv hw).mp h with h1 | h1 | h1
  · exact Sum.inl.inj (Option.some.inj h1)
  · cases h1
  · cases h1

theorem ringJoin3In₂_injective {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) :
    Function.Injective (ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃) := by
  intro x y h
  rcases (ringJoin3_eq_iff hu hv hw).mp h with h1 | h1 | h1
  · exact Sum.inl.inj (Sum.inr.inj (Option.some.inj h1))
  · cases h1
  · cases h1

theorem ringJoin3In₃_injective {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) :
    Function.Injective (ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃) := by
  intro x y h
  rcases (ringJoin3_eq_iff hu hv hw).mp h with h1 | h1 | h1
  · exact Sum.inr.inj (Sum.inr.inj (Option.some.inj h1))
  · cases h1
  · cases h1

theorem ringJoin3In₁_eq_in₂_iff {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) (x : V₁) (y : V₂) :
    ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ x = ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ y ↔
      x = u₃ ∧ y = v₁ := by
  rw [ringJoin3In₁_def, ringJoin3In₂_def, ringJoin3_eq_iff hu hv hw]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inr (Or.inl RingJoin3Step.u3_v1)⟩
  rintro (h | h | h) <;> cases h; exact ⟨rfl, rfl⟩

theorem ringJoin3In₁_eq_in₃_iff {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) (x : V₁) (y : V₃) :
    ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ x = ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ y ↔
      x = u₁ ∧ y = w₃ := by
  rw [ringJoin3In₁_def, ringJoin3In₃_def, ringJoin3_eq_iff hu hv hw]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inr (Or.inl RingJoin3Step.u1_w3)⟩
  rintro (h | h | h) <;> cases h; exact ⟨rfl, rfl⟩

theorem ringJoin3In₂_eq_in₃_iff {u₁ u₃ : V₁} {v₁ v₃ : V₂} {w₁ w₃ : V₃}
    (hu : u₁ ≠ u₃) (hv : v₁ ≠ v₃) (hw : w₁ ≠ w₃) (x : V₂) (y : V₃) :
    ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ x = ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ y ↔
      x = v₃ ∧ y = w₁ := by
  rw [ringJoin3In₂_def, ringJoin3In₃_def, ringJoin3_eq_iff hu hv hw]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inr (Or.inl RingJoin3Step.v3_w1)⟩
  rintro (h | h | h) <;> cases h; exact ⟨rfl, rfl⟩

theorem ringJoin3_adj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (w₁ w₂ w₃ : V₃)
    {x y : RingJoin3Vertex u₁ u₃ v₁ v₃ w₁ w₃} :
    (ringJoin3 G₁ G₂ G₃ u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃).Adj x y ↔
      x ≠ y ∧
        ((∃ a b, (G₁.deleteEdges {s(u₂, u₃)}).Adj a b ∧
            s(ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ a, ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ b) = s(x, y)) ∨
          (∃ a b, (G₂.deleteEdges {s(v₂, v₃)}).Adj a b ∧
            s(ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ a, ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ b) = s(x, y)) ∨
          (∃ a b, (G₃.deleteEdges {s(w₂, w₃)}).Adj a b ∧
            s(ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ a, ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ b) = s(x, y)) ∨
          s(x, y) = s(ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃, ringJoin3In₁ u₁ u₃ v₁ v₃ w₁ w₃ u₂) ∨
          s(x, y) = s(ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃, ringJoin3In₂ u₁ u₃ v₁ v₃ w₁ w₃ v₂) ∨
          s(x, y) = s(ringJoin3Center u₁ u₃ v₁ v₃ w₁ w₃, ringJoin3In₃ u₁ u₃ v₁ v₃ w₁ w₃ w₂)) := by
  rw [ringJoin3_def]
  simp only [fromEdgeSet_adj, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.exists, Sym2.map_mk, mem_edgeSet, or_assoc, and_comm]

end RingJoin3

/-! ### 2. Construction 2 (`ringJoinCycle`) Quotient & Adjacency -/

section RingJoinCycle

variable {n : ℕ} [NeZero n] {V : Fin n → Type*}

/-- Pairwise equivalence characterization on pre-quotient elements for `ringJoinCycle`. -/
private def RingJoinCyclePairRel (p₁ p₃ : ∀ i : Fin n, V i) :
    Option (Σ i : Fin n, V i) → Option (Σ i : Fin n, V i) → Prop
  | x, y => x = y ∨ RingJoinCycleStep p₁ p₃ x y ∨ RingJoinCycleStep p₁ p₃ y x

private lemma fin_add_one_ne_self (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hval := congrArg Fin.val h
  rw [Fin.val_add, h1] at hval
  have hi := i.isLt
  by_cases hlt : (i : ℕ) + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : (i : ℕ) + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval
    omega

private lemma ringJoinCycleStep_endpoints {p₁ p₃ : ∀ i : Fin n, V i}
    {x y : Option (Σ i : Fin n, V i)} (h : RingJoinCycleStep p₁ p₃ x y) :
    ∃ i : Fin n, x = some ⟨i, p₃ i⟩ ∧ y = some ⟨i + 1, p₁ (i + 1)⟩ := by
  cases h with | link i => exact ⟨i, rfl, rfl⟩

private lemma ringJoinCyclePairRel_of_eqvGen (_hn : 2 ≤ n) {p₁ p₃ : ∀ i : Fin n, V i}
    (hp : ∀ i : Fin n, p₁ i ≠ p₃ i) {x y : Option (Σ i : Fin n, V i)}
    (h : Relation.EqvGen (RingJoinCycleStep p₁ p₃) x y) :
    RingJoinCyclePairRel p₁ p₃ x y := by
  induction h with
  | rel _ _ hxy => exact Or.inr (Or.inl hxy)
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h1 | h1
    · exact ih₂
    · rcases ih₂ with rfl | h2 | h2
      · exact Or.inr (Or.inl h1)
      · obtain ⟨i, rfl, rfl⟩ := ringJoinCycleStep_endpoints h1
        obtain ⟨j, hjb, rfl⟩ := ringJoinCycleStep_endpoints h2
        have hidx : i + 1 = j := (Sigma.ext_iff.mp (Option.some.inj hjb)).1
        have hval := (Sigma.ext_iff.mp (Option.some.inj hjb)).2
        subst hidx
        exact False.elim (hp (i + 1) (eq_of_heq hval))
      · obtain ⟨i, rfl, rfl⟩ := ringJoinCycleStep_endpoints h1
        obtain ⟨j, rfl, hjb⟩ := ringJoinCycleStep_endpoints h2
        obtain rfl : i = j := add_right_cancel (Sigma.ext_iff.mp (Option.some.inj hjb)).1
        exact Or.inl rfl
    · rcases ih₂ with rfl | h2 | h2
      · exact Or.inr (Or.inr h1)
      · obtain ⟨i, rfl, rfl⟩ := ringJoinCycleStep_endpoints h1
        obtain ⟨j, hjb, rfl⟩ := ringJoinCycleStep_endpoints h2
        have hij : i = j := (Sigma.ext_iff.mp (Option.some.inj hjb)).1
        subst hij
        exact Or.inl rfl
      · obtain ⟨i, rfl, rfl⟩ := ringJoinCycleStep_endpoints h1
        obtain ⟨j, rfl, hjb⟩ := ringJoinCycleStep_endpoints h2
        have hidx : i = j + 1 := (Sigma.ext_iff.mp (Option.some.inj hjb)).1
        have hval := (Sigma.ext_iff.mp (Option.some.inj hjb)).2
        subst hidx
        exact False.elim (hp (j + 1) (eq_of_heq hval).symm)

private theorem ringJoinCycle_eq_iff (hn : 2 ≤ n) {p₁ p₃ : ∀ i : Fin n, V i}
    (hp : ∀ i : Fin n, p₁ i ≠ p₃ i) {x y : Option (Σ i : Fin n, V i)} :
    Quotient.mk (ringJoinCycleSetoid p₁ p₃) x =
      Quotient.mk (ringJoinCycleSetoid p₁ p₃) y ↔
      RingJoinCyclePairRel p₁ p₃ x y := by
  refine ⟨fun h ↦ ringJoinCyclePairRel_of_eqvGen hn hp (Quotient.exact h), fun h ↦ ?_⟩
  rcases h with rfl | h | h
  · rfl
  · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
  · exact (Quotient.sound (Relation.EqvGen.rel _ _ h)).symm

theorem ringJoinCycleCenter_ne_in (hn : 2 ≤ n) {p₁ p₃ : ∀ i : Fin n, V i}
    (hp : ∀ i : Fin n, p₁ i ≠ p₃ i) (i : Fin n) (x : V i) :
    ringJoinCycleCenter p₁ p₃ ≠ ringJoinCycleIn p₁ p₃ i x := by
  intro h; rcases (ringJoinCycle_eq_iff hn hp).mp h with h1 | h1 | h1 <;> cases h1

theorem ringJoinCycleIn_injective (hn : 2 ≤ n) {p₁ p₃ : ∀ i : Fin n, V i}
    (hp : ∀ i : Fin n, p₁ i ≠ p₃ i) (i : Fin n) :
    Function.Injective (ringJoinCycleIn p₁ p₃ i) := by
  intro x y h
  rcases (ringJoinCycle_eq_iff hn hp).mp h with h1 | h1 | h1
  · exact eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h1)).2
  · obtain ⟨k, hkx, hky⟩ := ringJoinCycleStep_endpoints h1
    have hki : i = k := (Sigma.ext_iff.mp (Option.some.inj hkx)).1
    have hki1 : i = k + 1 := (Sigma.ext_iff.mp (Option.some.inj hky)).1
    exact False.elim (fin_add_one_ne_self hn k (hki1.symm.trans hki))
  · obtain ⟨k, hky, hkx⟩ := ringJoinCycleStep_endpoints h1
    have hki : i = k := (Sigma.ext_iff.mp (Option.some.inj hky)).1
    have hki1 : i = k + 1 := (Sigma.ext_iff.mp (Option.some.inj hkx)).1
    exact False.elim (fin_add_one_ne_self hn k (hki1.symm.trans hki))

theorem ringJoinCycleIn_eq_iff_of_ne (hn : 2 ≤ n) {p₁ p₃ : ∀ i : Fin n, V i}
    (hp : ∀ i : Fin n, p₁ i ≠ p₃ i) {i j : Fin n} (hij : i ≠ j) (x : V i) (y : V j) :
    ringJoinCycleIn p₁ p₃ i x = ringJoinCycleIn p₁ p₃ j y ↔
      (j = i + 1 ∧ HEq x (p₃ i) ∧ HEq y (p₁ (i + 1))) ∨
        (i = j + 1 ∧ HEq y (p₃ j) ∧ HEq x (p₁ (j + 1))) := by
  rw [ringJoinCycleIn_def, ringJoinCycleIn_def, ringJoinCycle_eq_iff hn hp]
  constructor
  · rintro (h | h | h)
    · exact False.elim (hij (Sigma.ext_iff.mp (Option.some.inj h)).1)
    · obtain ⟨k, hkx, hky⟩ := ringJoinCycleStep_endpoints h
      obtain rfl : i = k := (Sigma.ext_iff.mp (Option.some.inj hkx)).1
      obtain rfl : j = i + 1 := (Sigma.ext_iff.mp (Option.some.inj hky)).1
      exact Or.inl ⟨rfl, (Sigma.ext_iff.mp (Option.some.inj hkx)).2,
        (Sigma.ext_iff.mp (Option.some.inj hky)).2⟩
    · obtain ⟨k, hky, hkx⟩ := ringJoinCycleStep_endpoints h
      obtain rfl : j = k := (Sigma.ext_iff.mp (Option.some.inj hky)).1
      obtain rfl : i = j + 1 := (Sigma.ext_iff.mp (Option.some.inj hkx)).1
      exact Or.inr ⟨rfl, (Sigma.ext_iff.mp (Option.some.inj hky)).2,
        (Sigma.ext_iff.mp (Option.some.inj hkx)).2⟩
  · rintro (⟨rfl, hx, hy⟩ | ⟨rfl, hy, hx⟩)
    · cases eq_of_heq hx; cases eq_of_heq hy
      exact Or.inr (Or.inl (RingJoinCycleStep.link i))
    · cases eq_of_heq hy; cases eq_of_heq hx
      exact Or.inr (Or.inr (RingJoinCycleStep.link j))

theorem ringJoinCycle_adj_iff (G : ∀ i : Fin n, SimpleGraph (V i))
    (p₁ p₂ p₃ : ∀ i : Fin n, V i) {x y : RingJoinCycleVertex p₁ p₃} :
    (ringJoinCycle G p₁ p₂ p₃).Adj x y ↔
      x ≠ y ∧
        ((∃ (i : Fin n) (a b : V i), ((G i).deleteEdges {s(p₂ i, p₃ i)}).Adj a b ∧
            s(ringJoinCycleIn p₁ p₃ i a, ringJoinCycleIn p₁ p₃ i b) = s(x, y)) ∨
          ∃ i : Fin n,
            s(ringJoinCycleCenter p₁ p₃, ringJoinCycleIn p₁ p₃ i (p₂ i)) = s(x, y)) := by
  rw [ringJoinCycle_def]
  simp only [fromEdgeSet_adj, Set.mem_union, Set.mem_iUnion, Set.mem_image,
    Set.mem_range, Sym2.exists, Sym2.map_mk, mem_edgeSet, and_comm]

end RingJoinCycle

/-! ### 3. Construction 3 (`joinG3`) Quotient & Adjacency -/

section JoinG3

variable {V₁ V₂ : Type*}

/-- Pairwise equivalence characterization on pre-quotient elements for `joinG3`. -/
private def JoinG3PairRel (u₁ : V₁) (v₁ : V₂) :
    Option (V₁ ⊕ V₂) → Option (V₁ ⊕ V₂) → Prop
  | x, y => x = y ∨ JoinG3Step u₁ v₁ x y ∨ JoinG3Step u₁ v₁ y x

private lemma joinG3PairRel_of_eqvGen {u₁ : V₁} {v₁ : V₂} {x y : Option (V₁ ⊕ V₂)}
    (h : Relation.EqvGen (JoinG3Step u₁ v₁) x y) : JoinG3PairRel u₁ v₁ x y := by
  induction h with
  | rel _ _ hxy => exact Or.inr (Or.inl hxy)
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h1 | h1
    · exact ih₂
    · rcases ih₂ with rfl | h2 | h2
      · exact Or.inr (Or.inl h1)
      · cases h1; cases h2
      · cases h1; cases h2; exact Or.inl rfl
    · rcases ih₂ with rfl | h2 | h2
      · exact Or.inr (Or.inr h1)
      · cases h1; cases h2; exact Or.inl rfl
      · cases h1; cases h2

private theorem joinG3_eq_iff {u₁ : V₁} {v₁ : V₂} {x y : Option (V₁ ⊕ V₂)} :
    Quotient.mk (joinG3Setoid u₁ v₁) x = Quotient.mk (joinG3Setoid u₁ v₁) y ↔
      JoinG3PairRel u₁ v₁ x y := by
  refine ⟨fun h ↦ joinG3PairRel_of_eqvGen (Quotient.exact h), fun h ↦ ?_⟩
  rcases h with rfl | h | h
  · rfl
  · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
  · exact (Quotient.sound (Relation.EqvGen.rel _ _ h)).symm

theorem joinG3Center_ne_inl (u₁ : V₁) (v₁ : V₂) (x : V₁) :
    joinG3Center u₁ v₁ ≠ joinG3Inl u₁ v₁ x := by
  intro h; rcases joinG3_eq_iff.mp h with h1 | h1 | h1 <;> cases h1

theorem joinG3Center_ne_inr (u₁ : V₁) (v₁ : V₂) (x : V₂) :
    joinG3Center u₁ v₁ ≠ joinG3Inr u₁ v₁ x := by
  intro h; rcases joinG3_eq_iff.mp h with h1 | h1 | h1 <;> cases h1

theorem joinG3Inl_injective (u₁ : V₁) (v₁ : V₂) : Function.Injective (joinG3Inl u₁ v₁) := by
  intro x y h
  rcases joinG3_eq_iff.mp h with h1 | h1 | h1
  · exact Sum.inl.inj (Option.some.inj h1)
  · cases h1
  · cases h1

theorem joinG3Inr_injective (u₁ : V₁) (v₁ : V₂) : Function.Injective (joinG3Inr u₁ v₁) := by
  intro x y h
  rcases joinG3_eq_iff.mp h with h1 | h1 | h1
  · exact Sum.inr.inj (Option.some.inj h1)
  · cases h1
  · cases h1

theorem joinG3Inl_eq_inr_iff (u₁ : V₁) (v₁ : V₂) (x : V₁) (y : V₂) :
    joinG3Inl u₁ v₁ x = joinG3Inr u₁ v₁ y ↔ x = u₁ ∧ y = v₁ := by
  rw [joinG3Inl_def, joinG3Inr_def, joinG3_eq_iff]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inr (Or.inl JoinG3Step.base)⟩
  rintro (h | h | h) <;> cases h; exact ⟨rfl, rfl⟩

theorem joinG3_adj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) {x y : JoinG3Vertex u₁ v₁} :
    (joinG3 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj x y ↔
      x ≠ y ∧
        ((∃ a b, (G₁.deleteEdges {s(u₂, u₃)}).Adj a b ∧
            s(joinG3Inl u₁ v₁ a, joinG3Inl u₁ v₁ b) = s(x, y)) ∨
          (∃ a b, (G₂.deleteEdges {s(v₂, v₃)}).Adj a b ∧
            s(joinG3Inr u₁ v₁ a, joinG3Inr u₁ v₁ b) = s(x, y)) ∨
          s(x, y) = s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₁) ∨
          s(x, y) = s(joinG3Center u₁ v₁, joinG3Inl u₁ v₁ u₂) ∨
          s(x, y) = s(joinG3Center u₁ v₁, joinG3Inr u₁ v₁ v₂) ∨
          s(x, y) = s(joinG3Inl u₁ v₁ u₃, joinG3Inr u₁ v₁ v₃)) := by
  rw [joinG3_def]
  simp only [fromEdgeSet_adj, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.exists, Sym2.map_mk, mem_edgeSet, or_assoc, and_comm]

end JoinG3

/-! ### 4. Construction 4 (`joinG4`) Adjacency -/

section JoinG4

variable {V₁ V₂ : Type*}

theorem joinG4_adj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) {x y : V₁ ⊕ V₂} :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj x y ↔
      x ≠ y ∧
        ((∃ a b, (G₁.deleteEdges {s(u₁, u₂)}).Adj a b ∧ s(Sum.inl a, Sum.inl b) = s(x, y)) ∨
          (∃ a b, (G₂.deleteEdges {s(v₁, v₂)}).Adj a b ∧ s(Sum.inr a, Sum.inr b) = s(x, y)) ∨
          s(x, y) = s(Sum.inl u₁, Sum.inr v₁) ∨
          s(x, y) = s(Sum.inl u₂, Sum.inr v₃) ∨
          s(x, y) = s(Sum.inl u₃, Sum.inr v₂) ∨
          s(x, y) = s(Sum.inl u₃, Sum.inr v₃)) := by
  rw [joinG4_def]
  simp only [fromEdgeSet_adj, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sym2.exists, Sym2.map_mk, mem_edgeSet, or_assoc, and_comm]

@[simp]
theorem joinG4_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (a b : V₁) :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj (.inl a) (.inl b) ↔
      (G₁.deleteEdges {s(u₁, u₂)}).Adj a b := by
  rw [joinG4_adj_iff]
  constructor
  · rintro ⟨_, ⟨a', b', hab, heq⟩ | ⟨a', b', _, heq⟩ | heq | heq | heq | heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases Sum.inl.inj h1 <;> cases Sum.inl.inj h2
      · exact hab
      · exact hab.symm
    all_goals rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · exact fun hab ↦ ⟨fun h ↦ hab.ne (Sum.inl.inj h), Or.inl ⟨a, b, hab, rfl⟩⟩

@[simp]
theorem joinG4_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (a b : V₂) :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj (.inr a) (.inr b) ↔
      (G₂.deleteEdges {s(v₁, v₂)}).Adj a b := by
  rw [joinG4_adj_iff]
  constructor
  · rintro ⟨_, ⟨a', b', _, heq⟩ | ⟨a', b', hab, heq⟩ | heq | heq | heq | heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases Sum.inr.inj h1 <;> cases Sum.inr.inj h2
      · exact hab
      · exact hab.symm
    all_goals rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · exact fun hab ↦ ⟨fun h ↦ hab.ne (Sum.inr.inj h), Or.inr (Or.inl ⟨a, b, hab, rfl⟩)⟩

@[simp]
theorem joinG4_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ u₂ u₃ : V₁) (v₁ v₂ v₃ : V₂) (a : V₁) (b : V₂) :
    (joinG4 G₁ G₂ u₁ u₂ u₃ v₁ v₂ v₃).Adj (.inl a) (.inr b) ↔
      (a = u₁ ∧ b = v₁) ∨ (a = u₂ ∧ b = v₃) ∨ (a = u₃ ∧ b = v₂) ∨ (a = u₃ ∧ b = v₃) := by
  rw [joinG4_adj_iff]
  constructor
  · rintro ⟨_, ⟨a', b', _, heq⟩ | ⟨a', b', _, heq⟩ | heq | heq | heq | heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
      · simp at h1
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩)
      · simp at h1
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩))
      · simp at h1
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩))
      · simp at h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simp, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

end JoinG4

end Papers.arxiv_1508_07526

end
