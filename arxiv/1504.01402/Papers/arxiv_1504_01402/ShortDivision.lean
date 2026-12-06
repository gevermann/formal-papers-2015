module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.FiniteDivision

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Short Division and Stack-Accumulating Shipshaping

This module formalizes Section 4 of Doyle and Qiu, *Division by four* (`arXiv:1504.01402v1`),
proved under standard Lean axioms:

1. **Short Division Single-Pass Shipshaping**:
   With ranks $A$ and racks $B$, an embedding `f : Fin (n + 1) × A ↪ Fin (n + 1) × B` deals out all
   cards into spots without leaving cards in the deck. A single pass of Shipshaping
   (`shortSeq f`) alternates `shortShapeUp` and `shortShipOut` while preserving injectivity at
   every step `k : ℕ`:
   - `shortGoodEquiv`: explicit bijection `↥(ShortGoodRanks f) ≃ ↥(ShortGoodRacks f)`.
   - `shortDivideFinite`: when `[Finite A]`, every rank in $A$ shapes up into spot `0`, yielding a
     direct injection `A ↪ B` without cardinal swallowing.
   - `shortDivide` and `shortDivideFour`: for arbitrary (possibly infinite) $A$, lost bad spades
     trace pairwise disjoint paths `shortBadChain f` into `ShortGoodRacks f`, so
     `ShortGoodRacks f` swallows `ShortBadRanks f` and yields `Nonempty (A ↪ B)`.

2. **Stack-Accumulating Short Division Variant**:
   Each occupied spot `(i, b)` holds a `StackSlot n A` consisting of a top card `(s, a)` and its
   accumulated stack of displaced cards beneath it; when a bad spade ships out from `(i, b)`, spot
   `(i, b)` is vacated (`none`) and the spade places its stack on top of the displaced non-spade
   card:
   - `stackSeq_spade_apply`, `stackSeq_unburied_apply`, `stackSeq_buried_eq_none`,
     `stackSeq_buried_mem_spade_stack`, `stackSeq_top_eq_shortSeq`: spades always remain top cards
     at `shortSeq f k (0, a)`, unburied non-spades sit at `shortSeq f k (s, a)` with empty stack,
     and every buried non-spade vacates `shortSeq f k (s, a)` and lies in the stack of a unique
     spade.
   - `stackSeq_good_eventually_const`: for `a ∈ ShortGoodRanks f`, the stack under `(0, a)`
     stabilizes after finitely many steps.
   - `stackSeq_bad_length`: for `a ∈ ShortBadRanks f`, at step `k` the stack under `(0, a)` has
     exact length `k`.

## Main declarations

- `ShortHasSpadeAt`, `shortLeftmostSpade`, `shortSpotSwap`, `shortShapeUp`, `shortCardSwap`,
  `shortShipOut`, `shortSeq`
- `ShortGoodRanks`, `ShortBadRanks`, `ShortGoodRacks`, `shortGoodEquiv`, `shortDivideFinite`,
  `shortDivide`, `shortDivideFour`
- `StackSlot`, `StackConfig`, `initStackConfig`, `StackHasSpadeAt`, `stackLeftmostSpade`,
  `stackSpotSwap`, `stackShapeUp`, `CanStackShipOut`, `IsStackTargetSpot`, `stackShipOut`,
  `stackSeq`
- `StackUnburied`, `stackSeq_spade_apply`, `stackSeq_unburied_apply`, `stackSeq_buried_eq_none`,
  `stackSeq_buried_mem_spade_stack`, `stackSeq_top_eq_shortSeq`,
  `stackSeq_good_eventually_const`, `stackSeq_bad_length`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 4 (Short Division): Short Division single-pass Shipshaping, finite case, swallowing for
    infinite $A$, and the stack-accumulating variant.
-/

public section

open Function Set

namespace Papers.arxiv_1504_01402

universe u v

/-! ### 1. Short Division Single-Pass Shipshaping -/

section ShortDivision

/-- Predicate asserting that rack `b` holds a spade (suit `0`) at spot `i` under `f`. -/
@[expose] def ShortHasSpadeAt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (i : Fin (n + 1)) (b : B) : Prop :=
  ∃ a : A, f (0, a) = (i, b)

@[simp, grind =]
theorem shortHasSpadeAt_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (i : Fin (n + 1)) (b : B) :
    ShortHasSpadeAt f i b ↔ ∃ a : A, f (0, a) = (i, b) :=
  Iff.rfl

/-- Leftmost spot index in rack `b` holding a spade under `f`. -/
@[expose] noncomputable def shortLeftmostSpade {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (b : B)
    (h : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) : Fin (n + 1) :=
  let p : ∃ k : ℕ, ∃ hk : k < n + 1, ShortHasSpadeAt f ⟨k, hk⟩ b :=
    ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
  ⟨@Nat.find _ (Classical.decPred _) p, (@Nat.find_spec _ (Classical.decPred _) p).1⟩

/-- The spot selected by `shortLeftmostSpade` contains a spade. -/
theorem shortLeftmostSpade_spec {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (b : B)
    (h : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) :
    ShortHasSpadeAt f (shortLeftmostSpade f b h) b :=
  (@Nat.find_spec _ (Classical.decPred _)
    (⟨h.choose.val, h.choose.isLt, h.choose_spec⟩ :
      ∃ k : ℕ, ∃ hk : k < n + 1, ShortHasSpadeAt f ⟨k, hk⟩ b)).2

/-- Characterization of `(shortLeftmostSpade f b h).val = m`. -/
theorem shortLeftmostSpade_eq_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (b : B)
    (h : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) (m : ℕ) :
    (shortLeftmostSpade f b h).val = m ↔
      (∃ hm : m < n + 1, ShortHasSpadeAt f ⟨m, hm⟩ b) ∧
      ∀ k < m, ¬ ∃ hk : k < n + 1, ShortHasSpadeAt f ⟨k, hk⟩ b := by
  let p : ∃ k : ℕ, ∃ hk : k < n + 1, ShortHasSpadeAt f ⟨k, hk⟩ b :=
    ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
  have hle : ∀ k : ℕ, k ≤ @Nat.find _ (Classical.decPred _) p ↔
      ∀ j < k, ¬ ∃ hj : j < n + 1, ShortHasSpadeAt f ⟨j, hj⟩ b :=
    fun k ↦ @Nat.le_find_iff _ (Classical.decPred _) p k
  constructor
  · rintro rfl
    exact ⟨@Nat.find_spec _ (Classical.decPred _) p, (hle _).mp le_rfl⟩
  · rintro ⟨hm, hmin⟩
    exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) p m hm) ((hle m).mpr hmin)

/-- Spot-level involution on `Fin (n + 1) × B` for the Shape Up round of Short Division. -/
@[expose] noncomputable def shortSpotSwap {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × B) : Fin (n + 1) × B :=
  (@dite _ (¬ ShortHasSpadeAt f 0 p.2 ∧ ∃ j : Fin (n + 1), ShortHasSpadeAt f j p.2)
    (Classical.propDecidable _) (fun h ↦ Equiv.swap 0 (shortLeftmostSpade f p.2 h.2) p.1)
    (fun _ ↦ p.1), p.2)

/-- `shortSpotSwap f` fixes any rack `b` that already has a spade at spot `0`. -/
theorem shortSpotSwap_self_of_shortHasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {i : Fin (n + 1)} {b : B}
    (h0 : ShortHasSpadeAt f 0 b) :
    shortSpotSwap f (i, b) = (i, b) := by
  unfold shortSpotSwap; dsimp only
  split_ifs with h
  · exact absurd h0 h.1
  · rfl

/-- `shortSpotSwap f` fixes any rack `b` that contains no spade at all. -/
theorem shortSpotSwap_of_not_exists {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {i : Fin (n + 1)} {b : B}
    (hnot : ¬ ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) :
    shortSpotSwap f (i, b) = (i, b) := by
  unfold shortSpotSwap; dsimp only
  split_ifs with h
  · exact absurd h.2 hnot
  · rfl

/-- Evaluation of `shortSpotSwap f (i, b)` when rack `b` lacks a spade at spot `0` and has a
spade. -/
theorem shortSpotSwap_of_not_shortHasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {i : Fin (n + 1)} {b : B}
    (h0 : ¬ ShortHasSpadeAt f 0 b) (hex : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) :
    shortSpotSwap f (i, b) = (Equiv.swap 0 (shortLeftmostSpade f b hex) i, b) := by
  unfold shortSpotSwap; dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨h0, hex⟩ h

/-- When rack `b` lacks a spade at spot `0` and has a spade, `shortSpotSwap f` sends its leftmost
spade spot to `(0, b)`. -/
theorem shortSpotSwap_leftmost_of_not {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {b : B}
    (h0 : ¬ ShortHasSpadeAt f 0 b) (hex : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) :
    shortSpotSwap f (shortLeftmostSpade f b hex, b) = (0, b) := by
  rw [shortSpotSwap_of_not_shortHasSpadeAt_zero f h0 hex, Equiv.swap_apply_right]

/-- `shortSpotSwap f` is an involution on `Fin (n + 1) × B`. -/
@[simp]
theorem shortSpotSwap_involutive {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Involutive (shortSpotSwap f) := by
  rintro ⟨i, b⟩
  unfold shortSpotSwap; dsimp only
  split_ifs with h₁ h₂
  · exact Prod.ext (Equiv.swap_apply_self 0 (shortLeftmostSpade f b h₁.2) i) rfl
  · exact absurd h₁ h₂
  · rfl

/-- Shape Up round for Short Division: composes `f` with `shortSpotSwap f`. -/
@[expose] noncomputable def shortShapeUp {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  shortSpotSwap f ∘ f

@[simp, grind =]
theorem shortShapeUp_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (c : Fin (n + 1) × A) :
    shortShapeUp f c = shortSpotSwap f (f c) :=
  rfl

/-- `shortShapeUp f` preserves injectivity. -/
theorem shortShapeUp_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) : Injective (shortShapeUp f) :=
  (shortSpotSwap_involutive f).injective.comp hf

/-- `shortShapeUp f` fixes every card in a rack that already had a spade in spot `0`. -/
theorem shortShapeUp_eq_of_shortHasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} {a : A}
    {i : Fin (n + 1)} {b : B} (hfsa : f (s, a) = (i, b)) (h0 : ShortHasSpadeAt f 0 b) :
    shortShapeUp f (s, a) = (i, b) := by
  rw [shortShapeUp_apply, hfsa, shortSpotSwap_self_of_shortHasSpadeAt_zero f h0]

/-- After `shortShapeUp f`, any rack containing a spade has a spade at spot `0`. -/
theorem shortShapeUp_inv {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (i : Fin (n + 1)) (b : B)
    (h : ShortHasSpadeAt (shortShapeUp f) i b) :
    ShortHasSpadeAt (shortShapeUp f) 0 b := by
  classical
  rcases h with ⟨a, ha⟩
  by_cases h0 : ShortHasSpadeAt f 0 b
  · obtain ⟨a₀, ha₀⟩ := h0
    exact ⟨a₀, shortShapeUp_eq_of_shortHasSpadeAt_zero f ha₀ ⟨a₀, ha₀⟩⟩
  · have hb : (f (0, a)).2 = b := by
      simpa [shortShapeUp, shortSpotSwap] using congrArg Prod.snd ha
    have hex : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b := ⟨(f (0, a)).1, a, Prod.ext rfl hb⟩
    obtain ⟨a₀, ha₀⟩ := shortLeftmostSpade_spec f b hex
    exact ⟨a₀, by rw [shortShapeUp_apply, ha₀, shortSpotSwap_leftmost_of_not f h0 hex]⟩

/-- Card-level involution on `Fin (n + 1) × A` for the Ship Out round of Short Division. -/
@[expose] noncomputable def shortCardSwap {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) : Fin (n + 1) × A :=
  @dite _ (p.1 = 0) (Classical.propDecidable _)
    (fun _ ↦ @dite _ (ShortHasSpadeAt g 0 (g (0, p.2)).2 ∧ (g (0, p.2)).1 ≠ 0)
      (Classical.propDecidable _) (fun h0 ↦ ((g (0, p.2)).1, Classical.choose h0.1)) (fun _ ↦ p))
    (fun _ ↦ @dite _ (∃ (b : B) (a' : A),
        ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = p.2 ∧ g (0, a') = (p.1, b))
      (Classical.propDecidable _) (fun ht ↦ (0, Classical.choose ht.choose_spec)) (fun _ ↦ p))

/-- `shortCardSwap g` fixes good spades `(0, a)`. -/
theorem shortCardSwap_good {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {a : A} (hz : (g (0, a)).1 = 0) :
    shortCardSwap g (0, a) = (0, a) := by
  unfold shortCardSwap; dsimp only
  split_ifs with hs h0
  · exact absurd hz h0.2
  · rfl
  · exact absurd rfl hs
  · exact absurd rfl hs

/-- Evaluation of `shortCardSwap g` on a bad spade `(0, a)` whose rack has a good spade. -/
theorem shortCardSwap_bad {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {a : A}
    (h0 : ShortHasSpadeAt g 0 (g (0, a)).2) (hne : (g (0, a)).1 ≠ 0) :
    shortCardSwap g (0, a) = ((g (0, a)).1, Classical.choose h0) := by
  unfold shortCardSwap; dsimp only
  split_ifs with hs h0'
  · rfl
  · exact absurd ⟨h0, hne⟩ h0'
  · exact absurd rfl hs
  · exact absurd rfl hs

/-- Evaluation of `shortCardSwap g` on a non-spade `(s, a)` swapped with a bad spade `(0, a')`. -/
theorem shortCardSwap_target {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    {s : Fin (n + 1)} (hs : s ≠ 0) {a a' : A} {b : B}
    (h0 : ShortHasSpadeAt g 0 b) (hch : Classical.choose h0 = a) (hga' : g (0, a') = (s, b)) :
    shortCardSwap g (s, a) = (0, a') := by
  unfold shortCardSwap; dsimp only
  split_ifs with hs' _ ht
  · exact absurd hs' hs
  · exact absurd hs' hs
  · obtain ⟨h0₁, hch₁, hga₁⟩ := Classical.choose_spec ht.choose_spec
    have hb_eq : ht.choose = b := (Prod.ext_iff.mp ((Classical.choose_spec h0₁).symm.trans
      ((congrArg (fun x ↦ g (0, x)) (hch₁.trans hch.symm)).trans
        (Classical.choose_spec h0)))).2
    have heq : g (0, ht.choose_spec.choose) = g (0, a') :=
      hga₁.trans ((Prod.ext (rfl : s = s) hb_eq).trans hga'.symm)
    exact Prod.ext rfl (Prod.ext_iff.mp (hg heq)).2
  · exact absurd ⟨b, a', h0, hch, hga'⟩ ht

/-- Evaluation of `shortCardSwap g` on a non-spade `(s, a)` untouched by Ship Out. -/
theorem shortCardSwap_fixed {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} (hs : s ≠ 0) {a : A}
    (hnot : ¬ ∃ (b : B) (a' : A),
      ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b)) :
    shortCardSwap g (s, a) = (s, a) := by
  unfold shortCardSwap; dsimp only
  split_ifs
  · exact absurd ‹s = 0› hs
  · exact absurd ‹s = 0› hs
  · rfl

/-- `shortCardSwap g` is an involution when `g` is injective and satisfies the Shape Up
invariant. -/
theorem shortCardSwap_involutive {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    (hinv : ∀ i b, ShortHasSpadeAt g i b → ShortHasSpadeAt g 0 b) :
    Involutive (shortCardSwap g) := by
  classical
  rintro ⟨s, a⟩
  by_cases hs : s = 0
  · subst hs
    by_cases hne : (g (0, a)).1 = 0
    · rw [shortCardSwap_good g hne, shortCardSwap_good g hne]
    · have hga : g (0, a) = ((g (0, a)).1, (g (0, a)).2) := Prod.ext rfl rfl
      have h0 : ShortHasSpadeAt g 0 (g (0, a)).2 := hinv _ _ ⟨a, hga⟩
      rw [shortCardSwap_bad g h0 hne]; exact shortCardSwap_target hg hne h0 rfl hga
  · by_cases ht : ∃ (b : B) (a' : A),
        ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b)
    · obtain ⟨b, a', h0, hch, hga'⟩ := ht
      rw [shortCardSwap_target hg hs h0 hch hga']
      have hne' : (g (0, a')).1 ≠ 0 := by rw [hga']; exact hs
      have h0' : ShortHasSpadeAt g 0 (g (0, a')).2 := by rw [hga']; exact h0
      rw [shortCardSwap_bad g h0' hne']
      have hi' : (g (0, a')).1 = s := by rw [hga']
      have hc1 : g (0, Classical.choose h0') = (0, (g (0, a')).2) := Classical.choose_spec h0'
      have hc2 : g (0, Classical.choose h0) = (0, b) := Classical.choose_spec h0
      have heq : g (0, Classical.choose h0') = g (0, a) := by
        calc g (0, Classical.choose h0') = (0, (g (0, a')).2) := hc1
          _ = (0, b) := by rw [hga']
          _ = g (0, Classical.choose h0) := hc2.symm
          _ = g (0, a) := by rw [hch]
      exact Prod.ext hi' (Prod.ext_iff.mp (hg heq)).2
    · rw [shortCardSwap_fixed g hs ht, shortCardSwap_fixed g hs ht]

/-- Ship Out round for Short Division: composes `g` with `shortCardSwap g`. -/
@[expose] noncomputable def shortShipOut {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  g ∘ shortCardSwap g

@[simp, grind =]
theorem shortShipOut_apply {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) (c : Fin (n + 1) × A) :
    shortShipOut g c = g (shortCardSwap g c) :=
  rfl

/-- `shortShipOut g` preserves injectivity when `g` satisfies the Shape Up invariant. -/
theorem shortShipOut_injective {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    (hinv : ∀ i b, ShortHasSpadeAt g i b → ShortHasSpadeAt g 0 b) :
    Injective (shortShipOut g) :=
  hg.comp (shortCardSwap_involutive hg hinv).injective

/-- Raw step function for single-pass Shipshaping iteration. -/
@[expose] noncomputable def shortSeqFun {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ → Fin (n + 1) × A → Fin (n + 1) × B
  | 0 => f
  | k + 1 => shortShipOut (shortShapeUp (shortSeqFun f k))

/-- Injectivity of `shortSeqFun f k` for every step `k`. -/
theorem shortSeqFun_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) (k : ℕ) :
    Injective (shortSeqFun f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact shortShipOut_injective (shortShapeUp_injective ih) (shortShapeUp_inv (shortSeqFun f k))

/-- Single-pass Shipshaping iteration `shortSeq f : ℕ → Fin (n + 1) × A ↪ Fin (n + 1) × B`. -/
@[expose] noncomputable def shortSeq {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) :
    Fin (n + 1) × A ↪ Fin (n + 1) × B :=
  ⟨shortSeqFun f k, shortSeqFun_injective f.injective k⟩

theorem shortSeq_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (c : Fin (n + 1) × A) :
    shortSeq f k c = shortSeqFun f k c :=
  rfl

@[simp]
theorem shortSeq_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    shortSeq f 0 = f := by
  ext ⟨i, a⟩ <;> rfl

@[simp]
theorem shortSeq_succ {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (c : Fin (n + 1) × A) :
    shortSeq f (k + 1) c = shortShipOut (shortShapeUp (shortSeq f k)) c :=
  rfl

/-- Once spade `(0, a)` reaches spot `(0, b)`, it remains at `(0, b)` in the next round. -/
theorem shortSeq_good_stable {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B}
    {k : ℕ} {a : A} {b : B} (hk : shortSeq f k (0, a) = (0, b)) :
    shortSeq f (k + 1) (0, a) = (0, b) := by
  have hgk := shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f k) hk ⟨a, hk⟩
  have hz : (shortShapeUp (shortSeq f k) (0, a)).1 = 0 := by rw [hgk]
  rw [shortSeq_succ, shortShipOut_apply,
    shortCardSwap_good (shortShapeUp (shortSeq f k)) hz, hgk]

/-- Once spade `(0, a)` reaches spot `(0, b)`, it remains at `(0, b)` for all later steps. -/
theorem shortSeq_good_le {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B}
    {k m : ℕ} (hkm : k ≤ m) {a : A} {b : B} (hk : shortSeq f k (0, a) = (0, b)) :
    shortSeq f m (0, a) = (0, b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hk
  | succ d ih => exact shortSeq_good_stable (ih (Nat.le_add_right k d))

/-- At every step `k` along the path of a lost bad spade `(0, a)`, the good spade `(0, a_good)`
and non-spade `(i, a_good)` lock into `(0, b)` and `(i, b)` at step `k + 1`. -/
theorem shortSeq_bad_step_locks {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B)
    {a : A} (hbad : ∀ m : ℕ, (shortSeq f m (0, a)).1 ≠ 0) (k : ℕ) :
    ∃ (b : B) (a_good : A),
      (shortSeq f k (0, a)).2 = b ∧
      shortSeq f (k + 1) (0, a_good) = (0, b) ∧
      shortSeq f (k + 1) ((shortSeq f k (0, a)).1, a_good) = shortSeq f k (0, a) := by
  classical
  set i := (shortSeq f k (0, a)).1; set b := (shortSeq f k (0, a)).2
  have hfk_eq : shortSeq f k (0, a) = (i, b) := Prod.ext rfl rfl
  have hi : i ≠ 0 := hbad k
  have hgk_eq : shortShapeUp (shortSeq f k) (0, a) = (i, b) := by
    by_cases h0 : ShortHasSpadeAt (shortSeq f k) 0 b
    · exact shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f k) hfk_eq h0
    · have hex : ∃ j : Fin (n + 1), ShortHasSpadeAt (shortSeq f k) j b := ⟨i, a, hfk_eq⟩
      by_cases hil : i = shortLeftmostSpade (shortSeq f k) b hex
      · have hgk0 : shortShapeUp (shortSeq f k) (0, a) = (0, b) := by
          rw [shortShapeUp_apply, hfk_eq, hil,
            shortSpotSwap_leftmost_of_not (shortSeq f k) h0 hex]
        have hz : (shortShapeUp (shortSeq f k) (0, a)).1 = 0 := by rw [hgk0]
        have hnext : shortSeq f (k + 1) (0, a) = (0, b) := by
          rw [shortSeq_succ, shortShipOut_apply,
            shortCardSwap_good (shortShapeUp (shortSeq f k)) hz, hgk0]
        exact absurd (by rw [hnext] : (shortSeq f (k + 1) (0, a)).1 = 0) (hbad (k + 1))
      · have hsw : shortSpotSwap (shortSeq f k) (i, b) = (i, b) := by
          unfold shortSpotSwap; dsimp only
          split_ifs with hc
          · rw [Equiv.swap_apply_of_ne_of_ne hi hil]
          · exact absurd ⟨h0, hex⟩ hc
        rw [shortShapeUp_apply, hfk_eq, hsw]
  have hsp0 := shortShapeUp_inv (shortSeq f k) i b ⟨a, hgk_eq⟩
  set a_good := Classical.choose hsp0
  have hag : shortShapeUp (shortSeq f k) (0, a_good) = (0, b) := Classical.choose_spec hsp0
  refine ⟨b, a_good, rfl, ?_, ?_⟩
  · rw [shortSeq_succ, shortShipOut_apply,
      shortCardSwap_good (shortShapeUp (shortSeq f k)) (by rw [hag]), hag]
  · rw [shortSeq_succ, shortShipOut_apply,
      shortCardSwap_target (shortShapeUp_injective (shortSeq f k).injective) hi hsp0 rfl hgk_eq,
      hgk_eq, hfk_eq]

/-- Once `(0, a_good)` is at `(0, b)` and `(i, a_good)` (`i ≠ 0`) is at `(i, b)`, the non-spade
card `(i, a_good)` stays locked at `(i, b)` for all later steps. -/
theorem shortSeq_locked_forever {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B)
    {k : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) {a_good : A} {b : B}
    (hk_good : shortSeq f k (0, a_good) = (0, b))
    (hk_spot : shortSeq f k (i, a_good) = (i, b)) :
    ∀ m ≥ k, shortSeq f m (i, a_good) = (i, b) := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hk_spot
  | succ d ih =>
    have hkm : k ≤ k + d := Nat.le_add_right k d
    have hgood_m := shortSeq_good_le hkm hk_good
    have hspot_m := ih hkm
    have hsp0 : ShortHasSpadeAt (shortSeq f (k + d)) 0 b := ⟨a_good, hgood_m⟩
    have hgm_spot := shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f (k + d)) hspot_m hsp0
    have hgm_good := shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f (k + d)) hgood_m hsp0
    have hgm_inj := shortShapeUp_injective (shortSeq f (k + d)).injective
    have hnot : ¬ ∃ (b' : B) (a' : A),
        ∃ h0' : ShortHasSpadeAt (shortShapeUp (shortSeq f (k + d))) 0 b',
          Classical.choose h0' = a_good ∧
          shortShapeUp (shortSeq f (k + d)) (0, a') = (i, b') := by
      rintro ⟨b', a', h0', hch', hga'⟩
      have h1 : shortShapeUp (shortSeq f (k + d)) (0, Classical.choose h0') = (0, b') :=
        Classical.choose_spec h0'
      have h2 : shortShapeUp (shortSeq f (k + d)) (0, Classical.choose h0') = (0, b) := by
        rw [hch', hgm_good]
      have hb' : b' = b := (Prod.ext_iff.mp (h1.symm.trans h2)).2
      rw [hb', ← hgm_spot] at hga'
      exact hi (Prod.ext_iff.mp (hgm_inj hga')).1.symm
    change shortSeq f ((k + d) + 1) (i, a_good) = (i, b)
    rw [shortSeq_succ, shortShipOut_apply,
      shortCardSwap_fixed (shortShapeUp (shortSeq f (k + d))) hi hnot, hgm_spot]

/-- Paths traced by lost bad spades `(0, a₁)` and `(0, a₂)` never collide with themselves or with
each other. -/
theorem shortSeq_bad_disjoint {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B)
    {a₁ a₂ : A} (ha₁ : ∀ m : ℕ, (shortSeq f m (0, a₁)).1 ≠ 0)
    (ha₂ : ∀ m : ℕ, (shortSeq f m (0, a₂)).1 ≠ 0)
    {k₁ k₂ : ℕ} (heq : shortSeq f k₁ (0, a₁) = shortSeq f k₂ (0, a₂)) :
    a₁ = a₂ ∧ k₁ = k₂ := by
  have step : ∀ a₁ a₂ k₁ k₂,
      (∀ m, (shortSeq f m (0, a₁)).1 ≠ 0) →
      k₁ < k₂ → shortSeq f k₁ (0, a₁) = shortSeq f k₂ (0, a₂) → False := by
    intro a₁ a₂ k₁ k₂ h1 hlt he
    obtain ⟨b, a_good, hb, hgood, hspot⟩ := shortSeq_bad_step_locks f h1 k₁
    have hlock := shortSeq_locked_forever f (h1 k₁) hgood
      (hspot.trans (Prod.ext rfl hb)) k₂ (Nat.succ_le_of_lt hlt)
    have he' : shortSeq f k₂ (0, a₂) = ((shortSeq f k₁ (0, a₁)).1, b) :=
      he.symm.trans (Prod.ext rfl hb)
    have hinj := (shortSeq f k₂).injective (hlock.trans he'.symm)
    exact absurd (Prod.ext_iff.mp hinj).1 (h1 k₁)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (step a₁ a₂ k₁ k₂ ha₁ hlt)
  · exact ⟨(Prod.ext_iff.mp ((shortSeq f k₁).injective heq)).2, rfl⟩
  · exact absurd heq.symm (step a₂ a₁ k₂ k₁ ha₂ hgt)

/-- The set of good ranks $A_{\mathrm{good}}$ whose spades eventually reach spot `0`. -/
@[expose] def ShortGoodRanks {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : Set A :=
  { a | ∃ k, (shortSeq f k (0, a)).1 = 0 }

@[simp, grind =]
theorem mem_shortGoodRanks_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (a : A) :
    a ∈ ShortGoodRanks f ↔ ∃ k, (shortSeq f k (0, a)).1 = 0 :=
  Iff.rfl

/-- The set of lost ranks $A_{\mathrm{bad}} = A \setminus A_{\mathrm{good}}$ whose spades never
reach spot `0`. -/
@[expose] def ShortBadRanks {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : Set A :=
  (ShortGoodRanks f)ᶜ

@[simp, grind =]
theorem mem_shortBadRanks_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (a : A) :
    a ∈ ShortBadRanks f ↔ ∀ k, (shortSeq f k (0, a)).1 ≠ 0 := by
  simp [ShortBadRanks]

/-- The set of good racks $B_{\mathrm{good}}$ that receive a spade at spot `0`. -/
@[expose] def ShortGoodRacks {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : Set B :=
  { b | ∃ k a, shortSeq f k (0, a) = (0, b) }

@[simp, grind =]
theorem mem_shortGoodRacks_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (b : B) :
    b ∈ ShortGoodRacks f ↔ ∃ k a, shortSeq f k (0, a) = (0, b) :=
  Iff.rfl

/-- Explicit bijection `ShortGoodRanks f ≃ ShortGoodRacks f` matching each good rank `a` with the
unique rack `b` where spade `(0, a)` stabilizes. -/
noncomputable def shortGoodEquiv {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    ↥(ShortGoodRanks f) ≃ ↥(ShortGoodRacks f) := by
  classical
  have hexB : ∀ a : ↥(ShortGoodRanks f), ∃ b : B, ∃ k : ℕ, shortSeq f k (0, a.1) = (0, b) :=
    fun ⟨a, k, hk⟩ ↦ ⟨(shortSeq f k (0, a)).2, k, Prod.ext hk rfl⟩
  have hexA : ∀ b : ↥(ShortGoodRacks f), ∃ a : A, ∃ k : ℕ, shortSeq f k (0, a) = (0, b.1) :=
    fun ⟨_, k, a, hk⟩ ↦ ⟨a, k, hk⟩
  refine
    { toFun := fun a ↦
        ⟨Classical.choose (hexB a),
          let ⟨k, hk⟩ := Classical.choose_spec (hexB a); ⟨k, a.1, hk⟩⟩
      invFun := fun b ↦
        ⟨Classical.choose (hexA b),
          let ⟨k, hk⟩ := Classical.choose_spec (hexA b); ⟨k, by rw [hk]⟩⟩
      left_inv := fun a ↦ by
        obtain ⟨k₁, hk₁⟩ := Classical.choose_spec (hexB a)
        set b : ↥(ShortGoodRacks f) := ⟨Classical.choose (hexB a), k₁, a.1, hk₁⟩
        obtain ⟨k₂, hk₂⟩ := Classical.choose_spec (hexA b)
        let M := max k₁ k₂
        exact Subtype.ext (Prod.ext_iff.mp ((shortSeq f M).injective
          ((shortSeq_good_le (le_max_right k₁ k₂) hk₂).trans
            (shortSeq_good_le (le_max_left k₁ k₂) hk₁).symm))).2
      right_inv := fun b ↦ by
        obtain ⟨k₁, hk₁⟩ := Classical.choose_spec (hexA b)
        set a : ↥(ShortGoodRanks f) := ⟨Classical.choose (hexA b), k₁, by rw [hk₁]⟩
        obtain ⟨k₂, hk₂⟩ := Classical.choose_spec (hexB a)
        let M := max k₁ k₂
        exact Subtype.ext (Prod.ext_iff.mp
          ((shortSeq_good_le (le_max_right k₁ k₂) hk₂).symm.trans
            (shortSeq_good_le (le_max_left k₁ k₂) hk₁))).2 }

/-- When `A` is finite, every rank `a : A` eventually shapes up into spot `0`. -/
theorem shortGoodRanks_of_finite {n : ℕ} {A : Type u} {B : Type v} [Finite A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (a : A) :
    a ∈ ShortGoodRanks f := by
  classical
  by_contra hnot
  have hbad : ∀ m : ℕ, (shortSeq f m (0, a)).1 ≠ 0 := (mem_shortBadRanks_iff f a).mp hnot
  let goodAt : ℕ → A := fun k ↦ (shortSeq_bad_step_locks f hbad k).choose_spec.choose
  let pairAt : ℕ → A × Fin (n + 1) := fun k ↦ (goodAt k, (shortSeq f k (0, a)).1)
  have hpair_inj : Injective pairAt := by
    have step : ∀ k₁ k₂ : ℕ, k₁ < k₂ → pairAt k₁ = pairAt k₂ → False := by
      intro k₁ k₂ hlt hpeq
      have heq : goodAt k₁ = goodAt k₂ := (Prod.ext_iff.mp hpeq).1
      have hi_eq : (shortSeq f k₁ (0, a)).1 = (shortSeq f k₂ (0, a)).1 :=
        (Prod.ext_iff.mp hpeq).2
      have hspec₁ := (shortSeq_bad_step_locks f hbad k₁).choose_spec.choose_spec
      have hspec₂ := (shortSeq_bad_step_locks f hbad k₂).choose_spec.choose_spec
      set b₁ := (shortSeq_bad_step_locks f hbad k₁).choose
      set b₂ := (shortSeq_bad_step_locks f hbad k₂).choose
      set i₁ := (shortSeq f k₁ (0, a)).1
      have hk₂_good : shortSeq f k₂ (0, goodAt k₁) = (0, b₁) :=
        shortSeq_good_le (Nat.succ_le_of_lt hlt) hspec₁.2.1
      have hk₂_spot : shortSeq f k₂ (i₁, goodAt k₁) = (i₁, b₁) :=
        shortSeq_locked_forever f (hbad k₁) hspec₁.2.1
          (hspec₁.2.2.trans (Prod.ext rfl hspec₁.1)) k₂ (Nat.succ_le_of_lt hlt)
      have hk₂_good₂ : shortSeq f k₂ (0, goodAt k₂) = (0, b₁) := by
        dsimp only [goodAt] at heq ⊢; rw [← heq]; exact hk₂_good
      have hb_eq : b₁ = b₂ :=
        (Prod.ext_iff.mp ((shortSeq_good_stable hk₂_good₂).symm.trans hspec₂.2.1)).2
      have hk₂_a : shortSeq f k₂ (0, a) = (i₁, b₁) :=
        Prod.ext hi_eq.symm (hspec₂.1.trans hb_eq.symm)
      exact hbad k₁ (Prod.ext_iff.mp ((shortSeq f k₂).injective (hk₂_spot.trans hk₂_a.symm))).1
    intro k₁ k₂ hpeq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd hpeq (step k₁ k₂ hlt)
    · rfl
    · exact absurd hpeq.symm (step k₂ k₁ hgt)
  exact absurd hpair_inj (not_injective_infinite_finite pairAt)

/-- For finite $A$, Short Division yields a direct injection `A ↪ B` via `shortGoodEquiv`. -/
theorem shortDivideFinite {n : ℕ} {A : Type u} {B : Type v} [Finite A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    Nonempty (A ↪ B) :=
  ⟨(⟨fun a ↦ ⟨a, shortGoodRanks_of_finite f a⟩, fun _ _ h ↦ Subtype.ext_iff.mp h⟩ :
      A ↪ ↥(ShortGoodRanks f)).trans
    ((shortGoodEquiv f).toEmbedding.trans (Embedding.subtype (· ∈ ShortGoodRacks f)))⟩

/-- Pairwise disjoint infinite sequences in `Fin (m + 1) × ↥(ShortGoodRacks f)` traced by lost
bad spades in Short Division. -/
@[expose] noncomputable def shortBadChain {m : ℕ} {A : Type u} {B : Type v}
    (f : Fin (m + 2) × A ↪ Fin (m + 2) × B) :
    ↥(ShortBadRanks f) × ℕ ↪ Fin (m + 1) × ↥(ShortGoodRacks f) := by
  classical
  have hbad_rack : ∀ a : ↥(ShortBadRanks f), ∀ k : ℕ,
      (shortSeq f k (0, a.1)).2 ∈ ShortGoodRacks f := by
    rintro ⟨a, ha⟩ k
    obtain ⟨b, a_good, hb, hgood, _⟩ :=
      shortSeq_bad_step_locks f ((mem_shortBadRanks_iff f a).mp ha) k
    exact ⟨k + 1, a_good, hb ▸ hgood⟩
  have eSub : { i : Fin (m + 2) // i ≠ 0 } ≃ Fin (m + 1) :=
    { toFun := fun ⟨i, _⟩ ↦ ⟨i.val - 1, by omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩, Fin.ne_of_gt (Nat.succ_pos j.val)⟩
      left_inv := by
        rintro ⟨⟨k, hk⟩, hi⟩
        have hk0 : k ≠ 0 := fun h ↦ hi (Fin.ext h)
        exact Subtype.ext (Fin.ext (Nat.sub_add_cancel
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0))))
      right_inv := fun _ ↦ Fin.ext rfl }
  refine
    { toFun := fun (a, k) ↦
        (eSub ⟨(shortSeq f k (0, a.1)).1, (mem_shortBadRanks_iff f a.1).mp a.2 k⟩,
          ⟨(shortSeq f k (0, a.1)).2, hbad_rack a k⟩)
      inj' := by
        rintro ⟨⟨a₁, ha₁⟩, k₁⟩ ⟨⟨a₂, ha₂⟩, k₂⟩ hc
        have heq : shortSeq f k₁ (0, a₁) = shortSeq f k₂ (0, a₂) := Prod.ext
          (Subtype.ext_iff.mp (eSub.injective (Prod.ext_iff.mp hc).1))
          (Subtype.ext_iff.mp (Prod.ext_iff.mp hc).2)
        obtain ⟨rfl, rfl⟩ := shortSeq_bad_disjoint f
          ((mem_shortBadRanks_iff f a₁).mp ha₁) ((mem_shortBadRanks_iff f a₂).mp ha₂) heq
        rfl }

/-- For `n = m + 2`, `ShortGoodRacks f` swallows `ShortBadRanks f`. -/
theorem shortBadRanks_swallows_shortGoodRacks {m : ℕ} {A : Type u} {B : Type v}
    (f : Fin (m + 2) × A ↪ Fin (m + 2) × B) :
    Set.Swallows ↥(ShortBadRanks f) ↥(ShortGoodRacks f) :=
  (Set.swallows_iff_prod_nat.mpr ⟨shortBadChain f⟩).of_fin_mul_right (Nat.succ_pos m)

/-- **General Short Division theorem**: for any (possibly infinite) types $A, B$, any $n \ge 1$,
and any injection `f : Fin n × A ↪ Fin n × B`, single-pass Shipshaping with Hilbert-hotel
swallowing yields an injection `A ↪ B`. -/
theorem shortDivide {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (f : Fin n × A ↪ Fin n × B) :
    Nonempty (A ↪ B) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases k with _ | m
  · have eA : A ≃ Fin 1 × A :=
      ⟨fun a ↦ (0, a), fun p ↦ p.2, fun _ ↦ rfl,
        fun ⟨i, a⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl⟩
    have eB : Fin 1 × B ≃ B :=
      ⟨fun p ↦ p.2, fun b ↦ (0, b),
        fun ⟨i, b⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl, fun _ ↦ rfl⟩
    exact ⟨(eA.toEmbedding.trans f).trans eB.toEmbedding⟩
  · obtain ⟨f_sw⟩ := shortBadRanks_swallows_shortGoodRacks f
    let eA : A ≃ ↥(ShortBadRanks f) ⊕ ↥(ShortGoodRanks f) :=
      (Equiv.Set.sumCompl (ShortGoodRanks f)).symm.trans
        (Equiv.sumComm ↥(ShortGoodRanks f) ↥(ShortBadRanks f))
    let step1 : A ↪ ↥(ShortBadRanks f) ⊕ ↥(ShortGoodRacks f) :=
      eA.toEmbedding.trans
        (Embedding.sumMap (Embedding.refl ↥(ShortBadRanks f)) (shortGoodEquiv f).toEmbedding)
    exact ⟨step1.trans (f_sw.trans (Embedding.subtype (· ∈ ShortGoodRacks f)))⟩

/-- **Short Division by four**: an injection `Fin 4 × A ↪ Fin 4 × B` yields `A ↪ B`. -/
theorem shortDivideFour {A : Type u} {B : Type v} :
    Nonempty (Fin 4 × A ↪ Fin 4 × B) → Nonempty (A ↪ B) :=
  fun ⟨f⟩ ↦ shortDivide (by decide) f

end ShortDivision

/-! ### 2. Stack-Accumulating Short Division Variant -/

section StackVariant

/-- A slot entry `(suit, rank, stack)` in the stack-accumulating Short Division variant. -/
abbrev StackSlot (n : ℕ) (A : Type u) : Type u :=
  Fin (n + 1) × A × List (Fin (n + 1) × A)

/-- Configuration of the stack-accumulating Short Division game. -/
abbrev StackConfig (n : ℕ) (A : Type u) (B : Type v) : Type (max u v) :=
  Fin (n + 1) × B → Option (StackSlot n A)

private lemma dite_true_eq {α : Sort*} {P : Prop} [d : Decidable P] (h : P)
    (t : P → α) (e : ¬ P → α) : (if h' : P then t h' else e h') = t h := by
  cases d with
  | isTrue h' => rfl
  | isFalse h' => exact absurd h h'

private lemma dite_false_eq {α : Sort*} {P : Prop} [d : Decidable P] (h : ¬ P)
    (t : P → α) (e : ¬ P → α) : (if h' : P then t h' else e h') = e h := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse h' => rfl

/-- Initial stack configuration for `f : Fin (n + 1) × A ↪ Fin (n + 1) × B`. -/
noncomputable def initStackConfig {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : StackConfig n A B := by
  classical
  exact fun p ↦
    if h : ∃ c : Fin (n + 1) × A, f c = p then
      let c := Classical.choose h
      some (c.1, c.2, [])
    else
      none

@[simp]
theorem initStackConfig_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (c : Fin (n + 1) × A) :
    initStackConfig f (f c) = some (c.1, c.2, []) := by
  classical
  unfold initStackConfig
  have hex : ∃ c' : Fin (n + 1) × A, f c' = f c := ⟨c, rfl⟩
  rw [dite_true_eq hex, f.injective (Classical.choose_spec hex)]

theorem initStackConfig_eq_none {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {p : Fin (n + 1) × B}
    (hp : p ∉ Set.range f) :
    initStackConfig f p = none := by
  classical
  unfold initStackConfig
  exact dite_false_eq (fun ⟨c, hc⟩ ↦ hp ⟨c, hc⟩) _ _

/-- Predicate asserting that spot `(i, b)` holds a spade on top in `cfg`. -/
def StackHasSpadeAt {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (i : Fin (n + 1)) (b : B) : Prop :=
  ∃ slot : StackSlot n A, cfg (i, b) = some slot ∧ slot.1 = 0

/-- Leftmost spot index in rack `b` holding a spade on top in `cfg`. -/
noncomputable def stackLeftmostSpade {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (b : B)
    (h : ∃ j : Fin (n + 1), StackHasSpadeAt cfg j b) : Fin (n + 1) :=
  let p : ∃ k : ℕ, ∃ hk : k < n + 1, StackHasSpadeAt cfg ⟨k, hk⟩ b :=
    ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
  ⟨@Nat.find _ (Classical.decPred _) p, (@Nat.find_spec _ (Classical.decPred _) p).1⟩

/-- Characterization of `(stackLeftmostSpade cfg b h).val = m`. -/
theorem stackLeftmostSpade_eq_iff {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (b : B)
    (h : ∃ j : Fin (n + 1), StackHasSpadeAt cfg j b) (m : ℕ) :
    (stackLeftmostSpade cfg b h).val = m ↔
      (∃ hm : m < n + 1, StackHasSpadeAt cfg ⟨m, hm⟩ b) ∧
      ∀ k < m, ¬ ∃ hk : k < n + 1, StackHasSpadeAt cfg ⟨k, hk⟩ b := by
  let p : ∃ k : ℕ, ∃ hk : k < n + 1, StackHasSpadeAt cfg ⟨k, hk⟩ b :=
    ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
  have hle : ∀ k : ℕ, k ≤ @Nat.find _ (Classical.decPred _) p ↔
      ∀ j < k, ¬ ∃ hj : j < n + 1, StackHasSpadeAt cfg ⟨j, hj⟩ b :=
    fun k ↦ @Nat.le_find_iff _ (Classical.decPred _) p k
  constructor
  · rintro rfl
    exact ⟨@Nat.find_spec _ (Classical.decPred _) p, (hle _).mp le_rfl⟩
  · rintro ⟨hm, hmin⟩
    exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) p m hm) ((hle m).mpr hmin)

/-- Spot-level involution for `stackShapeUp`. -/
noncomputable def stackSpotSwap {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (p : Fin (n + 1) × B) : Fin (n + 1) × B :=
  (@dite _ (¬ StackHasSpadeAt cfg 0 p.2 ∧ ∃ j : Fin (n + 1), StackHasSpadeAt cfg j p.2)
    (Classical.propDecidable _) (fun h ↦ Equiv.swap 0 (stackLeftmostSpade cfg p.2 h.2) p.1)
    (fun _ ↦ p.1), p.2)

/-- Shape Up round for stack configurations: swaps the entire spade slot into spot `0`. -/
noncomputable def stackShapeUp {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) : StackConfig n A B :=
  fun p ↦ cfg (stackSpotSwap cfg p)

/-- Predicate asserting that spot `(i, b)` holds a bad spade ready to ship out in `cfg`. -/
def CanStackShipOut {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (i : Fin (n + 1)) (b : B) : Prop :=
  i ≠ 0 ∧
  (∃ sBad : StackSlot n A, cfg (i, b) = some sBad ∧ sBad.1 = 0) ∧
  (∃ sGood : StackSlot n A, cfg (0, b) = some sGood ∧ sGood.1 = 0) ∧
  (∃ (q : Fin (n + 1) × B) (sTarget sGood : StackSlot n A),
    cfg (0, b) = some sGood ∧ sGood.1 = 0 ∧
    cfg q = some sTarget ∧ sTarget.1 = i ∧ sTarget.2.1 = sGood.2.1)

/-- Predicate asserting that spot `p` holds a target card `(i, a_good)` displaced by a bad spade.
-/
def IsStackTargetSpot {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (p : Fin (n + 1) × B) : Prop :=
  ∃ (sTarget : StackSlot n A), cfg p = some sTarget ∧ sTarget.1 ≠ 0 ∧
  ∃ (b : B) (sBad sGood : StackSlot n A),
    cfg (sTarget.1, b) = some sBad ∧ sBad.1 = 0 ∧
    cfg (0, b) = some sGood ∧ sGood.1 = 0 ∧
    sTarget.2.1 = sGood.2.1

private lemma ite_true_eq {α : Sort*} {P : Prop} [d : Decidable P] (h : P)
    (t e : α) : (if P then t else e) = t := by
  cases d with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

private lemma ite_false_eq {α : Sort*} {P : Prop} [d : Decidable P] (h : ¬ P)
    (t e : α) : (if P then t else e) = e := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

/-- Ship Out round for stack configurations: each bad spade at `(i, b)` (`i ≠ 0`) vacates `(i, b)`
and places itself together with its accumulated stack on top of the target card `(i, a_good)`. -/
noncomputable def stackShipOut {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) : StackConfig n A B := by
  classical
  exact fun p ↦
    if CanStackShipOut cfg p.1 p.2 then
      none
    else if hIn : IsStackTargetSpot cfg p then
      let sTarget := hIn.choose
      let hB := hIn.choose_spec.2.2.choose_spec
      let sBad := hB.choose
      some (0, sBad.2.1, sBad.2.2 ++ (sTarget.1, sTarget.2.1) :: sTarget.2.2)
    else
      cfg p

/-- Stack-accumulating Short Division iteration `stackSeq f : ℕ → StackConfig n A B`. -/
@[expose] noncomputable def stackSeq {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : ℕ → StackConfig n A B
  | 0 => initStackConfig f
  | k + 1 => stackShipOut (stackShapeUp (stackSeq f k))

@[simp]
theorem stackSeq_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    stackSeq f 0 = initStackConfig f :=
  rfl

@[simp]
theorem stackSeq_succ {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) :
    stackSeq f (k + 1) = stackShipOut (stackShapeUp (stackSeq f k)) :=
  rfl

/-- A card `c : Fin (n + 1) × A` remains unburied (a top card) at step `k` when `c` is a spade
(`c.1 = 0`) or `c` has not yet been displaced during any Ship Out round `t < k`. -/
def StackUnburied {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (c : Fin (n + 1) × A) : Prop :=
  c.1 = 0 ∨ ∀ t < k, shortCardSwap (shortShapeUp (shortSeq f t)) c = c

@[simp, grind =]
theorem stackUnburied_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (c : Fin (n + 1) × A) :
    StackUnburied f k c ↔
      c.1 = 0 ∨ ∀ t < k, shortCardSwap (shortShapeUp (shortSeq f t)) c = c :=
  Iff.rfl

private lemma shortCardSwap_moved_once {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {s : Fin (n + 1)} (hs : s ≠ 0) {a : A}
    {t k : ℕ} (htk : t < k)
    (hmoved : shortCardSwap (shortShapeUp (shortSeq f t)) (s, a) ≠ (s, a)) :
    shortCardSwap (shortShapeUp (shortSeq f k)) (s, a) = (s, a) := by
  classical
  set g_t := shortShapeUp (shortSeq f t)
  have hg_inj : Injective g_t := shortShapeUp_injective (shortSeq f t).injective
  have hex : ∃ (b : B) (a' : A),
      ∃ h0 : ShortHasSpadeAt g_t 0 b, Classical.choose h0 = a ∧ g_t (0, a') = (s, b) := by
    by_contra hnot
    exact hmoved (shortCardSwap_fixed g_t hs hnot)
  obtain ⟨b, a', h0, hch, hga'⟩ := hex
  have hag : g_t (0, a) = (0, b) := hch ▸ Classical.choose_spec h0
  have hgood_next : shortSeq f (t + 1) (0, a) = (0, b) := by
    rw [shortSeq_succ, shortShipOut_apply, shortCardSwap_good g_t (by rw [hag])]
    exact hag
  have hspot_next : shortSeq f (t + 1) (s, a) = (s, b) := by
    rw [shortSeq_succ, shortShipOut_apply, shortCardSwap_target hg_inj hs h0 hch hga']
    exact hga'
  have hle : t + 1 ≤ k := Nat.succ_le_of_lt htk
  have hk_good : shortSeq f k (0, a) = (0, b) := shortSeq_good_le hle hgood_next
  have hk_spot : shortSeq f k (s, a) = (s, b) :=
    shortSeq_locked_forever f hs hgood_next hspot_next k hle
  have hk1_spot : shortSeq f (k + 1) (s, a) = (s, b) :=
    shortSeq_locked_forever f hs hgood_next hspot_next (k + 1) (Nat.le_succ_of_le hle)
  have hgk_spot : shortShapeUp (shortSeq f k) (s, a) = (s, b) :=
    shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f k) hk_spot ⟨a, hk_good⟩
  have heq : shortShapeUp (shortSeq f k) (shortCardSwap (shortShapeUp (shortSeq f k)) (s, a)) =
      shortShapeUp (shortSeq f k) (s, a) := by
    calc shortShapeUp (shortSeq f k) (shortCardSwap (shortShapeUp (shortSeq f k)) (s, a))
        = shortSeq f (k + 1) (s, a) := rfl
      _ = (s, b) := hk1_spot
      _ = shortShapeUp (shortSeq f k) (s, a) := hgk_spot.symm
  exact shortShapeUp_injective (shortSeq f k).injective heq

private lemma stackUnburied_of_swapped {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {k : ℕ} {c : Fin (n + 1) × A}
    (hsw : shortCardSwap (shortShapeUp (shortSeq f k)) c ≠ c) :
    StackUnburied f k c := by
  rcases c with ⟨s, a⟩
  by_cases hs : s = 0
  · exact Or.inl hs
  · refine Or.inr fun t htk ↦ ?_
    by_contra hmt
    exact hsw (shortCardSwap_moved_once f hs htk hmt)

private lemma stackUnburied_succ_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (c : Fin (n + 1) × A) :
    StackUnburied f (k + 1) c ↔
      c.1 = 0 ∨ (StackUnburied f k c ∧ shortCardSwap (shortShapeUp (shortSeq f k)) c = c) := by
  constructor
  · rintro (hc0 | hall)
    · exact Or.inl hc0
    · exact Or.inr ⟨Or.inr fun t htk ↦ hall t (Nat.lt_succ_of_lt htk),
        hall k (Nat.lt_succ_self k)⟩
  · rintro (hc0 | ⟨hc0 | hall, hk⟩)
    · exact Or.inl hc0
    · exact Or.inl hc0
    · refine Or.inr fun t htk ↦ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp htk) with hlt | rfl
      · exact hall t hlt
      · exact hk

private structure Represents {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) (g : Fin (n + 1) × A → Fin (n + 1) × B)
    (act : Fin (n + 1) × A → Prop)
    (stk : Fin (n + 1) × A → List (Fin (n + 1) × A)) : Prop where
  active_eq : ∀ c, act c → cfg (g c) = some (c.1, c.2, stk c)
  buried_eq : ∀ c, ¬ act c → cfg (g c) = none
  outside_eq : ∀ p, p ∉ Set.range g → cfg p = none
  spade_active : ∀ a, act (0, a)
  nonspade_stk : ∀ s a, s ≠ 0 → stk (s, a) = []

private lemma stackHasSpadeAt_iff_of_represents {n : ℕ} {A : Type u} {B : Type v}
    {cfg : StackConfig n A B} {g : Fin (n + 1) × A → Fin (n + 1) × B}
    {act : Fin (n + 1) × A → Prop}
    {stk : Fin (n + 1) × A → List (Fin (n + 1) × A)}
    (hrep : Represents cfg g act stk) (i : Fin (n + 1)) (b : B) :
    StackHasSpadeAt cfg i b ↔ ShortHasSpadeAt g i b := by
  constructor
  · rintro ⟨slot, hcfg, hs0⟩
    have hin : (i, b) ∈ Set.range g := by
      by_contra hnot; rw [hrep.outside_eq (i, b) hnot] at hcfg; cases hcfg
    obtain ⟨⟨s, a⟩, hc⟩ := hin
    have hact : act (s, a) := by
      by_contra hna
      have hn := hrep.buried_eq (s, a) hna
      rw [hc] at hn; rw [hn] at hcfg; cases hcfg
    obtain rfl := Option.some.inj ((hc ▸ hrep.active_eq (s, a) hact).symm.trans hcfg)
    have hs_eq : s = 0 := hs0; subst hs_eq; exact ⟨a, hc⟩
  · rintro ⟨a, ha⟩
    exact ⟨(0, a, stk (0, a)), ha ▸ hrep.active_eq (0, a) (hrep.spade_active a), rfl⟩

private lemma stackLeftmostSpade_eq_short {n : ℕ} {A : Type u} {B : Type v}
    {cfg : StackConfig n A B} {g : Fin (n + 1) × A → Fin (n + 1) × B}
    {act : Fin (n + 1) × A → Prop}
    {stk : Fin (n + 1) × A → List (Fin (n + 1) × A)}
    (hrep : Represents cfg g act stk) (b : B)
    (h₁ : ∃ j : Fin (n + 1), StackHasSpadeAt cfg j b)
    (h₂ : ∃ j : Fin (n + 1), ShortHasSpadeAt g j b) :
    stackLeftmostSpade cfg b h₁ = shortLeftmostSpade g b h₂ := by
  have h1 := (stackLeftmostSpade_eq_iff cfg b h₁ (stackLeftmostSpade cfg b h₁).val).mp rfl
  refine Fin.ext ((shortLeftmostSpade_eq_iff g b h₂
    (stackLeftmostSpade cfg b h₁).val).mpr ⟨?_, ?_⟩).symm
  · exact ⟨h1.1.1, (stackHasSpadeAt_iff_of_represents hrep _ b).mp h1.1.2⟩
  · rintro k hk ⟨hk', hgk⟩
    exact h1.2 k hk ⟨hk', (stackHasSpadeAt_iff_of_represents hrep _ b).mpr hgk⟩

private lemma stackSpotSwap_eq_short {n : ℕ} {A : Type u} {B : Type v}
    {cfg : StackConfig n A B} {g : Fin (n + 1) × A → Fin (n + 1) × B}
    {act : Fin (n + 1) × A → Prop}
    {stk : Fin (n + 1) × A → List (Fin (n + 1) × A)}
    (hrep : Represents cfg g act stk) (p : Fin (n + 1) × B) :
    stackSpotSwap cfg p = shortSpotSwap g p := by
  have hiff : (¬ StackHasSpadeAt cfg 0 p.2 ∧ ∃ j, StackHasSpadeAt cfg j p.2) ↔
      (¬ ShortHasSpadeAt g 0 p.2 ∧ ∃ j, ShortHasSpadeAt g j p.2) := by
    simp only [stackHasSpadeAt_iff_of_represents hrep]
  by_cases h₁ : ¬ StackHasSpadeAt cfg 0 p.2 ∧ ∃ j, StackHasSpadeAt cfg j p.2
  · have h1' := @dite_true_eq _ _ (Classical.propDecidable _) h₁
      (fun h ↦ Equiv.swap 0 (stackLeftmostSpade cfg p.2 h.2) p.1) (fun _ ↦ p.1)
    have h2' := @dite_true_eq _ _ (Classical.propDecidable _) (hiff.mp h₁)
      (fun h ↦ Equiv.swap 0 (shortLeftmostSpade g p.2 h.2) p.1) (fun _ ↦ p.1)
    exact Prod.ext (h1'.trans ((congrArg (fun x ↦ Equiv.swap 0 x p.1)
      (stackLeftmostSpade_eq_short hrep p.2 h₁.2 (hiff.mp h₁).2)).trans h2'.symm)) rfl
  · have h₂ : ¬ (¬ ShortHasSpadeAt g 0 p.2 ∧ ∃ j, ShortHasSpadeAt g j p.2) :=
      fun h ↦ h₁ (hiff.mpr h)
    have h1' := @dite_false_eq _ _ (Classical.propDecidable _) h₁
      (fun h ↦ Equiv.swap 0 (stackLeftmostSpade cfg p.2 h.2) p.1) (fun _ ↦ p.1)
    have h2' := @dite_false_eq _ _ (Classical.propDecidable _) h₂
      (fun h ↦ Equiv.swap 0 (shortLeftmostSpade g p.2 h.2) p.1) (fun _ ↦ p.1)
    exact Prod.ext (h1'.trans h2'.symm) rfl

private lemma represents_stackShapeUp {n : ℕ} {A : Type u} {B : Type v}
    {cfg : StackConfig n A B} {g : Fin (n + 1) × A → Fin (n + 1) × B}
    {act : Fin (n + 1) × A → Prop}
    {stk : Fin (n + 1) × A → List (Fin (n + 1) × A)}
    (hrep : Represents cfg g act stk) :
    Represents (stackShapeUp cfg) (shortShapeUp g) act stk where
  active_eq c hc := by
    dsimp only [stackShapeUp]
    rw [shortShapeUp_apply, stackSpotSwap_eq_short hrep (shortSpotSwap g (g c)),
      shortSpotSwap_involutive g (g c)]
    exact hrep.active_eq c hc
  buried_eq c hnc := by
    dsimp only [stackShapeUp]
    rw [shortShapeUp_apply, stackSpotSwap_eq_short hrep (shortSpotSwap g (g c)),
      shortSpotSwap_involutive g (g c)]
    exact hrep.buried_eq c hnc
  outside_eq p hp := by
    dsimp only [stackShapeUp]
    rw [stackSpotSwap_eq_short hrep p]
    exact hrep.outside_eq (shortSpotSwap g p)
      (fun ⟨c, hc⟩ ↦ hp ⟨c, by rw [shortShapeUp_apply, hc, shortSpotSwap_involutive g p]⟩)
  spade_active := hrep.spade_active
  nonspade_stk := hrep.nonspade_stk

private noncomputable def nextCardStack {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B)
    (stk : Fin (n + 1) × A → List (Fin (n + 1) × A)) :
    Fin (n + 1) × A → List (Fin (n + 1) × A) := by
  classical
  exact fun c ↦
    if h : c.1 = 0 ∧ (g c).1 ≠ 0 ∧ ShortHasSpadeAt g 0 (g c).2 then
      stk c ++ [((g c).1, Classical.choose h.2.2)]
    else
      stk c

private lemma stackShipOut_out {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) {i : Fin (n + 1)} {b : B}
    {sBad sGood sTarget : StackSlot n A} {q : Fin (n + 1) × B}
    (hi : i ≠ 0) (hBad : cfg (i, b) = some sBad) (hsB : sBad.1 = 0)
    (hGood : cfg (0, b) = some sGood) (hsG : sGood.1 = 0)
    (hT : cfg q = some sTarget) (hTi : sTarget.1 = i) (hTa : sTarget.2.1 = sGood.2.1) :
    stackShipOut cfg (i, b) = none := by
  classical
  have hOut : CanStackShipOut cfg i b :=
    ⟨hi, ⟨sBad, hBad, hsB⟩, ⟨sGood, hGood, hsG⟩, ⟨q, sTarget, sGood, hGood, hsG, hT, hTi, hTa⟩⟩
  unfold stackShipOut
  exact ite_true_eq hOut _ _

private lemma stackShipOut_in {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) {p : Fin (n + 1) × B} {b : B}
    {sTarget sBad sGood : StackSlot n A}
    (hp : cfg p = some sTarget) (hTp : sTarget.1 ≠ 0)
    (hBad : cfg (sTarget.1, b) = some sBad) (hsB : sBad.1 = 0)
    (hGood : cfg (0, b) = some sGood) (hsG : sGood.1 = 0) (hTa : sTarget.2.1 = sGood.2.1)
    (huniq : ∀ b' sB' sG', cfg (sTarget.1, b') = some sB' → sB'.1 = 0 →
      cfg (0, b') = some sG' → sG'.1 = 0 → sTarget.2.1 = sG'.2.1 →
      sB' = sBad ∧ sG' = sGood) :
    stackShipOut cfg p =
      some (0, sBad.2.1, sBad.2.2 ++ (sTarget.1, sTarget.2.1) :: sTarget.2.2) := by
  classical
  have hnotOut : ¬ CanStackShipOut cfg p.1 p.2 := by
    rintro ⟨_, ⟨sB, hB, hsB0⟩, _⟩
    have hp' : cfg p = some sB := by rwa [← (Prod.ext rfl rfl : (p.1, p.2) = p)]
    obtain rfl := Option.some.inj (hp.symm.trans hp')
    exact hTp hsB0
  have hIn : IsStackTargetSpot cfg p :=
    ⟨sTarget, hp, hTp, b, sBad, sGood, hBad, hsB, hGood, hsG, hTa⟩
  unfold stackShipOut; rw [ite_false_eq hnotOut, dite_true_eq hIn]
  have hp' : cfg p = some hIn.choose := hIn.choose_spec.1
  obtain ⟨hB', hsB', hG', hsG', hTa'⟩ := hIn.choose_spec.2.2.choose_spec.choose_spec.choose_spec
  obtain rfl : hIn.choose = sTarget := Option.some.inj (hp'.symm.trans hp)
  obtain ⟨rfl, rfl⟩ := huniq hIn.choose_spec.2.2.choose _ _ hB' hsB' hG' hsG' hTa'
  rfl

private lemma stackShipOut_of_eq_none {n : ℕ} {A : Type u} {B : Type v}
    (cfg : StackConfig n A B) {p : Fin (n + 1) × B} (hnone : cfg p = none) :
    stackShipOut cfg p = none := by
  classical
  have hnotOut : ¬ CanStackShipOut cfg p.1 p.2 := by
    rintro ⟨_, ⟨sBad, hcfg, _⟩, _⟩
    have hpeq : (p.1, p.2) = p := Prod.ext rfl rfl
    rw [hpeq, hnone] at hcfg; cases hcfg
  have hnotIn : ¬ IsStackTargetSpot cfg p := by
    rintro ⟨_, hcfg, _⟩; rw [hnone] at hcfg; cases hcfg
  unfold stackShipOut
  rw [ite_false_eq hnotOut, dite_false_eq hnotIn]
  exact hnone

private lemma represents_stackShipOut {n : ℕ} {A : Type u} {B : Type v}
    {cfg : StackConfig n A B} {g : Fin (n + 1) × A → Fin (n + 1) × B}
    {act act' : Fin (n + 1) × A → Prop}
    {stk : Fin (n + 1) × A → List (Fin (n + 1) × A)}
    (hg : Injective g) (hinv : ∀ i b, ShortHasSpadeAt g i b → ShortHasSpadeAt g 0 b)
    (hrep : Represents cfg g act stk)
    (hsw_act : ∀ c, shortCardSwap g c ≠ c → act c)
    (hact' : ∀ c, act' c ↔ c.1 = 0 ∨ (act c ∧ shortCardSwap g c = c)) :
    Represents (stackShipOut cfg) (shortShipOut g) act' (nextCardStack g stk) := by
  classical
  have decode : ∀ p c slot, cfg p = some slot → g c = p → slot = (c.1, c.2, stk c) := by
    intro p c slot hp hc
    have hact : act c := by
      by_contra hna
      have hn := hrep.buried_eq c hna
      rw [hc] at hn; rw [hn] at hp; cases hp
    exact Option.some.inj (hp.symm.trans (hc ▸ hrep.active_eq c hact))
  have fromSpot : ∀ p slot, cfg p = some slot → g (slot.1, slot.2.1) = p := by
    intro p slot hp
    have hin : p ∈ Set.range g := by
      by_contra hnot; rw [hrep.outside_eq p hnot] at hp; cases hp
    obtain ⟨c, hc⟩ := hin; obtain rfl := decode p c slot hp hc; exact hc
  refine ⟨fun c hc' ↦ ?_, fun c hnc' ↦ ?_, fun p hp ↦ ?_, fun a ↦ ?_, fun s a hs ↦ ?_⟩
  · rcases c with ⟨s, a⟩
    by_cases hs : s = 0
    · subst hs
      by_cases hz : (g (0, a)).1 = 0
      · have hnot : ¬ (((0 : Fin (n + 1)), a).1 = 0 ∧
            (g (0, a)).1 ≠ 0 ∧ ShortHasSpadeAt g 0 (g (0, a)).2) := fun h ↦ h.2.1 hz
        have hnxt : nextCardStack g stk (0, a) = stk (0, a) := by
          unfold nextCardStack; exact dite_false_eq hnot _ _
        rw [shortShipOut_apply, shortCardSwap_good g hz, hnxt]
        unfold stackShipOut
        have hnotOut : ¬ CanStackShipOut cfg (g (0, a)).1 (g (0, a)).2 := fun hOut ↦ hOut.1 hz
        have hnotIn : ¬ IsStackTargetSpot cfg (g (0, a)) := by
          rintro ⟨sTarget, hcfg, hsTarget0, _⟩
          obtain rfl := decode (g (0, a)) (0, a) sTarget hcfg rfl; exact hsTarget0 rfl
        rw [ite_false_eq hnotOut, dite_false_eq hnotIn]
        exact hrep.active_eq (0, a) (hrep.spade_active a)
      · set i := (g (0, a)).1; set b := (g (0, a)).2
        have hga : g (0, a) = (i, b) := Prod.ext rfl rfl
        have hi0 : i ≠ 0 := hz
        have h0b : ShortHasSpadeAt g 0 b := hinv i b ⟨a, hga⟩
        set a_good := Classical.choose h0b
        have hag : g (0, a_good) = (0, b) := Classical.choose_spec h0b
        have hcond : ((0 : Fin (n + 1)), a).1 = 0 ∧
            (g (0, a)).1 ≠ 0 ∧ ShortHasSpadeAt g 0 (g (0, a)).2 := ⟨rfl, hi0, h0b⟩
        have hnxt : nextCardStack g stk (0, a) = stk (0, a) ++ [(i, a_good)] := by
          unfold nextCardStack; exact dite_true_eq hcond _ _
        rw [shortShipOut_apply, shortCardSwap_bad g h0b hi0, hnxt]
        have hsw_tgt : shortCardSwap g (i, a_good) ≠ (i, a_good) := by
          rw [shortCardSwap_target hg hi0 h0b rfl hga]
          exact fun heq ↦ hi0 (congrArg Prod.fst heq).symm
        have hact_tgt : act (i, a_good) := hsw_act (i, a_good) hsw_tgt
        have hstk_tgt : stk (i, a_good) = [] := hrep.nonspade_stk i a_good hi0
        have hTgt : cfg (g (i, a_good)) = some (i, a_good, []) :=
          hstk_tgt ▸ hrep.active_eq (i, a_good) hact_tgt
        have hGbad : cfg (i, b) = some (0, a, stk (0, a)) := by
          have h := hrep.active_eq (0, a) (hrep.spade_active a); rwa [hga] at h
        have hGgood : cfg (0, b) = some (0, a_good, stk (0, a_good)) := by
          have h := hrep.active_eq (0, a_good) (hrep.spade_active a_good); rwa [hag] at h
        exact stackShipOut_in cfg hTgt hi0 hGbad rfl hGgood rfl rfl
          (fun b' sB' sG' hB' hsB' hG' hsG' hrank ↦ by
            have hb' : b' = b := by
              have hgG : g (0, sG'.2.1) = (0, b') := by
                have h := fromSpot (0, b') sG' hG'; rwa [hsG'] at h
              rw [hrank.symm] at hgG
              exact (Prod.ext_iff.mp (hgG.symm.trans hag)).2
            subst hb'
            exact ⟨decode (i, b) (0, a) sB' hB' hga, decode (0, b) (0, a_good) sG' hG' hag⟩)
    · have hact_fix : act (s, a) ∧ shortCardSwap g (s, a) = (s, a) := by
        rcases (hact' (s, a)).mp hc' with hs0 | hboth
        · exact absurd hs0 hs
        · exact hboth
      have hnxt : nextCardStack g stk (s, a) = stk (s, a) := by
        unfold nextCardStack; exact dite_false_eq (fun h ↦ hs h.1) _ _
      have hnot_tgt : ¬ ∃ (b : B) (a' : A),
          ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b) := by
        rintro ⟨b, a', h0, hch, hga'⟩
        have hsw := shortCardSwap_target hg hs h0 hch hga'
        exact hs (congrArg Prod.fst (hact_fix.2.symm.trans hsw))
      rw [hnxt, shortShipOut_apply, hact_fix.2]
      unfold stackShipOut
      have hnotOut : ¬ CanStackShipOut cfg (g (s, a)).1 (g (s, a)).2 := by
        rintro ⟨_, ⟨sBad, hcfg, hsBad0⟩, _⟩
        have hgBad : g (sBad.1, sBad.2.1) = g (s, a) :=
          (fromSpot _ sBad hcfg).trans (Prod.ext rfl rfl)
        exact hs ((Prod.ext_iff.mp (hg hgBad)).1.symm.trans hsBad0)
      have hnotIn : ¬ IsStackTargetSpot cfg (g (s, a)) := by
        rintro ⟨sTarget, hcfg, _, b, sBad, sGood, hBad, hsBad0, hGood, hsGood0, hrank⟩
        have hTarget_eq := decode (g (s, a)) (s, a) sTarget hcfg rfl
        have ht1 : sTarget.1 = s := by rw [hTarget_eq]
        have hgGood : g (0, sGood.2.1) = (0, b) := by
          have h := fromSpot (0, b) sGood hGood; rwa [hsGood0] at h
        have hgBad : g (0, sBad.2.1) = (s, b) := by
          have h := fromSpot (sTarget.1, b) sBad hBad; rwa [hsBad0, ht1] at h
        have haGood : sGood.2.1 = a := hrank.symm.trans (congrArg (·.2.1) hTarget_eq)
        rw [haGood] at hgGood
        have hex0 : ShortHasSpadeAt g 0 b := ⟨a, hgGood⟩
        have hch : Classical.choose hex0 = a :=
          (Prod.ext_iff.mp (hg ((Classical.choose_spec hex0).trans hgGood.symm))).2
        exact hnot_tgt ⟨b, sBad.2.1, hex0, hch, hgBad⟩
      rw [ite_false_eq hnotOut, dite_false_eq hnotIn]
      exact hrep.active_eq (s, a) hact_fix.1
  · rcases c with ⟨s, a⟩
    have hs : s ≠ 0 := fun hs0 ↦ hnc' ((hact' (s, a)).mpr (Or.inl hs0))
    by_cases hact : act (s, a)
    · have hsw_ne : shortCardSwap g (s, a) ≠ (s, a) := fun hfix ↦
        hnc' ((hact' (s, a)).mpr (Or.inr ⟨hact, hfix⟩))
      have ht : ∃ (b : B) (a' : A),
          ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b) := by
        by_contra hnot
        exact hsw_ne (shortCardSwap_fixed g hs hnot)
      obtain ⟨b, a', h0, hch, hga'⟩ := ht
      rw [shortShipOut_apply, shortCardSwap_target hg hs h0 hch hga', hga']
      have hag : g (0, a) = (0, b) := hch ▸ Classical.choose_spec h0
      have hGbad : cfg (s, b) = some (0, a', stk (0, a')) := by
        have h := hrep.active_eq (0, a') (hrep.spade_active a'); rwa [hga'] at h
      have hGgood : cfg (0, b) = some (0, a, stk (0, a)) := by
        have h := hrep.active_eq (0, a) (hrep.spade_active a); rwa [hag] at h
      exact stackShipOut_out cfg hs hGbad rfl hGgood rfl (hrep.active_eq (s, a) hact) rfl rfl
    · have hsw_fix : shortCardSwap g (s, a) = (s, a) := by
        by_contra hne; exact hact (hsw_act (s, a) hne)
      rw [shortShipOut_apply, hsw_fix]
      exact stackShipOut_of_eq_none cfg (hrep.buried_eq (s, a) hact)
  · have hpr : p ∉ Set.range g := by
      rintro ⟨c, rfl⟩
      obtain ⟨c', hc'⟩ := (shortCardSwap_involutive hg hinv).surjective c
      exact hp ⟨c', by rw [shortShipOut_apply, hc']⟩
    exact stackShipOut_of_eq_none cfg (hrep.outside_eq p hpr)
  · exact (hact' (0, a)).mpr (Or.inl rfl)
  · unfold nextCardStack
    rw [dite_false_eq (fun h ↦ hs h.1)]
    exact hrep.nonspade_stk s a hs

private noncomputable def stackSeqMap {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    ℕ → Fin (n + 1) × A → List (Fin (n + 1) × A)
  | 0 => fun _ ↦ []
  | k + 1 => nextCardStack (shortShapeUp (shortSeq f k)) (stackSeqMap f k)

private lemma stackSeq_represents {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) :
    Represents (stackSeq f k) (shortSeq f k) (StackUnburied f k) (stackSeqMap f k) := by
  induction k with
  | zero =>
    refine ⟨fun c _ ↦ ?_, fun c hnc ↦ ?_, fun p hp ↦ ?_, fun _ ↦ Or.inl rfl, fun _ _ _ ↦ rfl⟩
    · rw [stackSeq_zero, shortSeq_zero, initStackConfig_apply]; rfl
    · exact absurd (Or.inr fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) hnc
    · rw [stackSeq_zero]; exact initStackConfig_eq_none f (by simpa using hp)
  | succ k ih =>
    rw [stackSeq_succ]
    exact represents_stackShipOut (shortShapeUp_injective (shortSeq f k).injective)
      (shortShapeUp_inv (shortSeq f k)) (represents_stackShapeUp ih)
      (fun _ hsw ↦ stackUnburied_of_swapped f hsw)
      (stackUnburied_succ_iff f k)

private lemma stackSeqMap_spade_mem_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (a' : A) (c : Fin (n + 1) × A) :
    c ∈ stackSeqMap f k (0, a') ↔
      c.1 ≠ 0 ∧ ∃ t < k, shortCardSwap (shortShapeUp (shortSeq f t)) c = (0, a') := by
  classical
  induction k with
  | zero =>
    simp [stackSeqMap]
  | succ k ih =>
    set g := shortShapeUp (shortSeq f k)
    have hg_inj : Injective g := shortShapeUp_injective (shortSeq f k).injective
    have hinv_g := shortShapeUp_inv (shortSeq f k)
    have hinv_sw := shortCardSwap_involutive hg_inj hinv_g
    change c ∈ nextCardStack g (stackSeqMap f k) (0, a') ↔ _
    by_cases hz : (g (0, a')).1 = 0
    · have hnot : ¬ (((0 : Fin (n + 1)), a').1 = 0 ∧
          (g (0, a')).1 ≠ 0 ∧ ShortHasSpadeAt g 0 (g (0, a')).2) := fun h ↦ h.2.1 hz
      unfold nextCardStack
      rw [dite_false_eq hnot, ih]
      constructor
      · rintro ⟨hc1, t, htk, hsw⟩
        exact ⟨hc1, t, Nat.lt_succ_of_lt htk, hsw⟩
      · rintro ⟨hc1, t, htk, hsw⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp htk) with hlt | rfl
        · exact ⟨hc1, t, hlt, hsw⟩
        · have hc_eq : c = (0, a') := by
            calc c = shortCardSwap g (shortCardSwap g c) := (hinv_sw c).symm
              _ = shortCardSwap g (0, a') := congrArg (shortCardSwap g) hsw
              _ = (0, a') := shortCardSwap_good g hz
          exact absurd (congrArg Prod.fst hc_eq) hc1
    · have h0b : ShortHasSpadeAt g 0 (g (0, a')).2 :=
        hinv_g (g (0, a')).1 (g (0, a')).2 ⟨a', Prod.ext rfl rfl⟩
      have hcond : ((0 : Fin (n + 1)), a').1 = 0 ∧
          (g (0, a')).1 ≠ 0 ∧ ShortHasSpadeAt g 0 (g (0, a')).2 := ⟨rfl, hz, h0b⟩
      unfold nextCardStack
      rw [dite_true_eq hcond, List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨hc1, t, htk, hsw⟩ | rfl)
        · exact ⟨hc1, t, Nat.lt_succ_of_lt htk, hsw⟩
        · refine ⟨hz, k, Nat.lt_succ_self k, ?_⟩
          exact shortCardSwap_target hg_inj hz h0b rfl (Prod.ext rfl rfl)
      · rintro ⟨hc1, t, htk, hsw⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp htk) with hlt | rfl
        · exact Or.inl ⟨hc1, t, hlt, hsw⟩
        · right
          calc c = shortCardSwap g (shortCardSwap g c) := (hinv_sw c).symm
            _ = shortCardSwap g (0, a') := congrArg (shortCardSwap g) hsw
            _ = ((g (0, a')).1, Classical.choose h0b) := shortCardSwap_bad g h0b hz

/-- At every step `k` and for every rank `a : A`, spade `(0, a)` sits on top of the slot at
`shortSeq f k (0, a)`. -/
theorem stackSeq_spade_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) (a : A) :
    ∃ stk : List (Fin (n + 1) × A),
      stackSeq f k (shortSeq f k (0, a)) = some (0, a, stk) :=
  ⟨stackSeqMap f k (0, a), (stackSeq_represents f k).active_eq (0, a) (Or.inl rfl)⟩

/-- Every unburied non-spade card `(s, a)` (`s ≠ 0`, `StackUnburied f k (s, a)`) sits at
`shortSeq f k (s, a)` with an empty stack `[]`. -/
theorem stackSeq_unburied_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) {s : Fin (n + 1)} (hs : s ≠ 0) {a : A}
    (hu : StackUnburied f k (s, a)) :
    stackSeq f k (shortSeq f k (s, a)) = some (s, a, []) := by
  have hrep := stackSeq_represents f k
  rw [hrep.active_eq (s, a) hu, hrep.nonspade_stk s a hs]

/-- Every buried card `c` (`¬ StackUnburied f k c`) has vacated its `shortSeq f k c` spot
(`stackSeq f k (shortSeq f k c) = none`). -/
theorem stackSeq_buried_eq_none {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) {c : Fin (n + 1) × A}
    (hbur : ¬ StackUnburied f k c) :
    stackSeq f k (shortSeq f k c) = none :=
  (stackSeq_represents f k).buried_eq c hbur

/-- Every buried card `c` (`¬ StackUnburied f k c`) lies in the accumulated stack of a unique
spade `(0, a')` at step `k`. -/
theorem stackSeq_buried_mem_spade_stack {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ) {c : Fin (n + 1) × A}
    (hbur : ¬ StackUnburied f k c) :
    ∃! a' : A, ∃ stk : List (Fin (n + 1) × A),
      stackSeq f k (shortSeq f k (0, a')) = some (0, a', stk) ∧ c ∈ stk := by
  classical
  rcases c with ⟨s, a⟩
  have hs : s ≠ 0 := fun hs0 ↦ hbur (Or.inl hs0)
  have hex_t : ∃ t < k, shortCardSwap (shortShapeUp (shortSeq f t)) (s, a) ≠ (s, a) := by
    by_contra hall
    push Not at hall
    exact hbur (Or.inr hall)
  obtain ⟨t, htk, hsw_ne⟩ := hex_t
  set g_t := shortShapeUp (shortSeq f t)
  have hg_inj : Injective g_t := shortShapeUp_injective (shortSeq f t).injective
  have hex_tgt : ∃ (b : B) (a' : A),
      ∃ h0 : ShortHasSpadeAt g_t 0 b, Classical.choose h0 = a ∧ g_t (0, a') = (s, b) := by
    by_contra hnot
    exact hsw_ne (shortCardSwap_fixed g_t hs hnot)
  obtain ⟨b, a', h0, hch, hga'⟩ := hex_tgt
  have hsw_eq : shortCardSwap g_t (s, a) = (0, a') :=
    shortCardSwap_target hg_inj hs h0 hch hga'
  refine ⟨a', ⟨stackSeqMap f k (0, a'),
    (stackSeq_represents f k).active_eq (0, a') (Or.inl rfl),
    (stackSeqMap_spade_mem_iff f k a' (s, a)).mpr ⟨hs, t, htk, hsw_eq⟩⟩, ?_⟩
  rintro a'' ⟨stk'', hcfg'', hmem''⟩
  have hstk_eq : stk'' = stackSeqMap f k (0, a'') := by
    have hrep'' := (stackSeq_represents f k).active_eq (0, a'') (Or.inl rfl)
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Option.some.inj (hcfg''.symm.trans hrep''))).2).2
  rw [hstk_eq, stackSeqMap_spade_mem_iff] at hmem''
  obtain ⟨_, t', ht'k, hsw'⟩ := hmem''
  have hsw'_ne : shortCardSwap (shortShapeUp (shortSeq f t')) (s, a) ≠ (s, a) := fun heq ↦
    hs (congrArg Prod.fst (heq.symm.trans hsw'))
  have ht_eq : t' = t := by
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · exact absurd (shortCardSwap_moved_once f hs hlt hsw'_ne) hsw_ne
    · rfl
    · exact absurd (shortCardSwap_moved_once f hs hgt hsw_ne) hsw'_ne
  subst ht_eq
  exact (Prod.ext_iff.mp (hsw'.symm.trans hsw_eq)).2

/-- At every step `k`, if spot `p` holds `some slot`, then `shortSeq f k` places card
`(slot.1, slot.2.1)` at spot `p` and `(slot.1, slot.2.1)` is unburied at step `k`. -/
theorem stackSeq_top_eq_shortSeq {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (k : ℕ)
    {p : Fin (n + 1) × B} {slot : StackSlot n A} (hp : stackSeq f k p = some slot) :
    shortSeq f k (slot.1, slot.2.1) = p := by
  have hrep := stackSeq_represents f k
  have hin : p ∈ Set.range (shortSeq f k) := by
    by_contra hnot; rw [hrep.outside_eq p hnot] at hp; cases hp
  obtain ⟨c, rfl⟩ := hin
  have hact : StackUnburied f k c := by
    by_contra hna; rw [hrep.buried_eq c hna] at hp; cases hp
  obtain rfl := Option.some.inj ((hrep.active_eq c hact).symm.trans hp)
  rfl

/-- For every good rank `a ∈ ShortGoodRanks f`, the slot holding spade `(0, a)` stabilizes to a
fixed rack `b` and a fixed finite accumulated stack `stk` after finitely many steps. -/
theorem stackSeq_good_eventually_const {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {a : A} (ha : a ∈ ShortGoodRanks f) :
    ∃ (K : ℕ) (b : B) (stk : List (Fin (n + 1) × A)),
      ∀ m ≥ K, stackSeq f m (0, b) = some (0, a, stk) := by
  classical
  obtain ⟨K, hK⟩ := ha
  set b := (shortSeq f K (0, a)).2
  have hKb : shortSeq f K (0, a) = (0, b) := Prod.ext hK rfl
  refine ⟨K, b, stackSeqMap f K (0, a), fun m hm ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hmap : ∀ t : ℕ, stackSeqMap f (K + t) (0, a) = stackSeqMap f K (0, a) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hKt := shortSeq_good_le (Nat.le_add_right K t) hKb
      have hgKt := shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f (K + t)) hKt ⟨a, hKt⟩
      change nextCardStack (shortShapeUp (shortSeq f (K + t)))
        (stackSeqMap f (K + t)) (0, a) = stackSeqMap f K (0, a)
      unfold nextCardStack
      have hnot : ¬ (((0 : Fin (n + 1)), a).1 = 0 ∧
          (shortShapeUp (shortSeq f (K + t)) (0, a)).1 ≠ 0 ∧
          ShortHasSpadeAt (shortShapeUp (shortSeq f (K + t))) 0
            (shortShapeUp (shortSeq f (K + t)) (0, a)).2) :=
        fun h ↦ h.2.1 (by rw [hgKt])
      rw [dite_false_eq hnot, ih]
  rw [← shortSeq_good_le (Nat.le_add_right K d) hKb, ← hmap d]
  exact (stackSeq_represents f (K + d)).active_eq (0, a) (Or.inl rfl)

/-- For every lost bad rank `a ∈ ShortBadRanks f`, at every step `k : ℕ`, the stack accumulated
beneath spade `(0, a)` has exact length `k`. -/
theorem stackSeq_bad_length {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {a : A} (ha : a ∈ ShortBadRanks f) (k : ℕ) :
    ∃ stk : List (Fin (n + 1) × A),
      stackSeq f k (shortSeq f k (0, a)) = some (0, a, stk) ∧ stk.length = k := by
  classical
  have hbad : ∀ m : ℕ, (shortSeq f m (0, a)).1 ≠ 0 := (mem_shortBadRanks_iff f a).mp ha
  refine ⟨stackSeqMap f k (0, a),
    (stackSeq_represents f k).active_eq (0, a) (Or.inl rfl), ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    set g := shortShapeUp (shortSeq f k)
    have hg_ne : (g (0, a)).1 ≠ 0 := fun hz ↦
      hbad (k + 1) (by rw [shortSeq_succ, shortShipOut_apply, shortCardSwap_good g hz, hz])
    have h0b := shortShapeUp_inv (shortSeq f k) (g (0, a)).1 (g (0, a)).2 ⟨a, Prod.ext rfl rfl⟩
    have hcond : ((0 : Fin (n + 1)), a).1 = 0 ∧
        (g (0, a)).1 ≠ 0 ∧ ShortHasSpadeAt g 0 (g (0, a)).2 := ⟨rfl, hg_ne, h0b⟩
    change (nextCardStack g (stackSeqMap f k) (0, a)).length = k + 1
    unfold nextCardStack
    rw [dite_true_eq hcond, List.length_append, List.length_singleton, ih]

end StackVariant

end Papers.arxiv_1504_01402
