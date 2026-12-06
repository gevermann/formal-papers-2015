module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.FiniteDivision
public import Mathlib.Logic.Equiv.Basic
public import Papers.arxiv_1504_01402.SequenceTrimming
public import Papers.arxiv_1504_01402.ShortDivision

/-!
# Chipshaping

This module formalizes Section 7.6 (Chipshaping) of Peter G. Doyle
and Cecil Qiu, *Division by four* (`arXiv:1504.01402v1`), proved under standard Lean axioms:

1. **Chipshaping Board and Operations**:
   - `ChipBoard n A B`: pairs `cardLoc : Fin (n + 1) × A ↪ Fin (n + 1) × B` and
     `chipLoc : A ↪ Fin (n + 1) × B`, initialized at `initChipBoard f` by placing chip `a` on top
     of spade `(0, a)` as its representative during `Shape Up` and `Ship Out`.
   - `chipShapeUp`: moves the leftmost chip and its underlying card together to `(0, b)` in every
     rack `b` that holds a chip and has no chip at `(0, b)`.
   - `chipShipOut`: moves only the bad chips `(j, b)` (`j ≠ 0`) to `cardLoc (j, a_good)`, where
     chip `a_good` sits at `(0, b)`.
   - `chipTrimStep` and `chipTrimLoop`: whenever a card `(s, a)` topped by a chip at `(i, b)` sits
     strictly to the left of the spot for its suit (`i < s`), leaves the chip in place and swaps
     the card underneath to `(s, b_home)`, where chip `a` sits at `(0, b_home)`, repeating until
     no card topped by a chip is above its station (`¬ HasActiveTrim`).
   - `chipRound`: synchronous iteration of `Shape Up`, `Ship Out`, and `Trim` loop.

2. **Termination Bound, Exact Equivalence with Short Division, and Cardinal Division**:
   - `chipShipOut_raw_injective`: `rawChipShipOutFun` is unconditionally injective after every
     `chipShapeUp (chipRound f r)`.
   - `chipTrim_terminates_le` and `chipRound_no_active_trim`: after the `(r + 1)`-st `Ship Out`
     round, `chipTrimStep` reaches `¬ HasActiveTrim` in at most `r + 1` steps, and every completed
     round satisfies `¬ HasActiveTrim (chipRound f r)`.
   - `chipRound_chipLoc_eq_shortSeq`: for all `r : ℕ` and `a : A`,
     `(chipRound f r).chipLoc a = shortSeq f r (0, a)`.
   - `chipRound_divide`: for arbitrary (possibly infinite) types `A, B` and `1 ≤ n`, Chipshaping
     yields `Nonempty (A ↪ B)` via the good chips and trimmed lost-chip spot chains.

3. **Sharpness Witnesses and the Single-Trim Variant**:
   - `chipTrim_two_step_round_example`: explicit 3-cycle deal on `Fin 3 × Fin 3` where Round 2
     requires `2` nontrivial `Trim` steps (achieving the `r + 1` bound sharply).
   - `singleTrimChipRound` and `singleTrim_strands_card_example`: formalizes the alternative of
     performing just one `Trim` step per round and exhibits a 5-cycle deal on `Fin 4 × Fin 4`
     where a bad chip ships out before its second trim completes, stranding a card strictly to the
     left of its suit (`i < s`) with no chip remaining on it.

## Main declarations

- `ChipBoard`, `initChipBoard`, `HasChipAt`, `leftmostChip`, `chipShapeUp`, `rawChipShipOutFun`,
  `chipShipOut`, `TrimTargetSpec`, `CleanTrimPair`, `chipTrimSpotPerm`, `chipTrimStep`,
  `HasActiveTrim`, `chipTrimLoop`, `chipRound`, `singleTrimChipRound`
- `UnshippedNonSpade`, `ExactSpadeChain`, `ChipTrimState`, `ChipRoundInv`,
  `chipShipOut_raw_injective`, `chipTrim_terminates_le`, `chipRound_no_active_trim`,
  `chipRound_chipLoc_eq_shortSeq`, `chipRound_divide`
- `twoStepRoundPerm`, `chipTrim_two_step_round_example`, `singleTrimStrandPerm`,
  `singleTrim_strands_card_example`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 7.6 (Chipshaping, lines 1237–1268): `ChipBoard`,
    `initChipBoard`, `chipShapeUp`, `chipShipOut`, `chipTrimStep`, `chipTrimLoop`, `chipRound`,
    `chipTrim_terminates_le`, `chipRound_chipLoc_eq_shortSeq`, `chipRound_divide`,
    `chipTrim_two_step_round_example`, `singleTrimChipRound`, `singleTrim_strands_card_example`.
-/

public section

open Function Set

namespace Papers.arxiv_1504_01402

universe u v

/-! ### 1. Chipshaping Board and Operations -/

section ChipshapingOps

/-- Board state for Chipshaping, tracking card placements and poker-chip placements separately. -/
structure ChipBoard (n : ℕ) (A : Type u) (B : Type v) where
  /-- Embedding placing each card `(suit, rank)` at a board spot `(spot, rack)`. -/
  cardLoc : Fin (n + 1) × A ↪ Fin (n + 1) × B
  /-- Embedding placing each rank's representative chip at a board spot `(spot, rack)`. -/
  chipLoc : A ↪ Fin (n + 1) × B

@[ext]
theorem ChipBoard.ext {n : ℕ} {A : Type u} {B : Type v} {bd₁ bd₂ : ChipBoard n A B}
    (hcard : bd₁.cardLoc = bd₂.cardLoc) (hchip : bd₁.chipLoc = bd₂.chipLoc) :
    bd₁ = bd₂ := by
  cases bd₁
  cases bd₂
  simp only [ChipBoard.mk.injEq]
  exact ⟨hcard, hchip⟩

/-- Initial Chipshaping board placing each rank's poker chip on top of its spade. -/
@[expose] def initChipBoard {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : ChipBoard n A B where
  cardLoc := f
  chipLoc := ⟨fun a ↦ f (0, a), fun _ _ h ↦ (Prod.ext_iff.mp (f.injective h)).2⟩

@[simp, grind =]
theorem initChipBoard_cardLoc {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    (initChipBoard f).cardLoc = f :=
  rfl

@[simp, grind =]
theorem initChipBoard_chipLoc {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (a : A) :
    (initChipBoard f).chipLoc a = f (0, a) :=
  rfl

/-- Predicate asserting that rack `b` holds a chip at spot `i`. -/
@[expose] def HasChipAt {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (i : Fin (n + 1)) (b : B) : Prop :=
  ∃ a : A, bd.chipLoc a = (i, b)

@[simp, grind =]
theorem hasChipAt_iff {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (i : Fin (n + 1)) (b : B) :
    HasChipAt bd i b ↔ ∃ a : A, bd.chipLoc a = (i, b) :=
  ⟨fun ⟨a, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha⟩⟩

/-- Decidability of `HasChipAt bd i b` for finite `A` and decidable equality on `B`. -/
instance instDecidableHasChipAt {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] [DecidableEq B] (bd : ChipBoard n A B) (i : Fin (n + 1)) (b : B) :
    Decidable (HasChipAt bd i b) :=
  Fintype.decidableExistsFintype

/-- Witness helper for `Nat.find` in `leftmostChip`. -/
theorem exists_chip_nat {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (b : B) (h : ∃ j : Fin (n + 1), HasChipAt bd j b) :
    ∃ k : ℕ, ∃ hk : k < n + 1, HasChipAt bd ⟨k, hk⟩ b :=
  ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩

/-- Leftmost spot index in rack `b` holding a chip. -/
noncomputable def leftmostChip {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (b : B) (h : ∃ j : Fin (n + 1), HasChipAt bd j b) : Fin (n + 1) :=
  ⟨@Nat.find _ (Classical.decPred _) (exists_chip_nat bd b h),
    (@Nat.find_spec _ (Classical.decPred _) (exists_chip_nat bd b h)).1⟩

/-- The spot selected by `leftmostChip` contains a chip. -/
theorem leftmostChip_spec {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (b : B) (h : ∃ j : Fin (n + 1), HasChipAt bd j b) :
    HasChipAt bd (leftmostChip bd b h) b :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_chip_nat bd b h)).2

/-- Characterization of `(leftmostChip bd b h).val = m`. -/
theorem leftmostChip_eq_iff {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (b : B) (h : ∃ j : Fin (n + 1), HasChipAt bd j b) (m : ℕ) :
    (leftmostChip bd b h).val = m ↔
      (∃ hm : m < n + 1, HasChipAt bd ⟨m, hm⟩ b) ∧
      ∀ k < m, ¬ ∃ hk : k < n + 1, HasChipAt bd ⟨k, hk⟩ b := by
  have hle : ∀ k : ℕ, k ≤ @Nat.find _ (Classical.decPred _) (exists_chip_nat bd b h) ↔
      ∀ j < k, ¬ ∃ hj : j < n + 1, HasChipAt bd ⟨j, hj⟩ b :=
    fun k ↦ @Nat.le_find_iff _ (Classical.decPred _) (exists_chip_nat bd b h) k
  constructor
  · rintro rfl
    exact ⟨@Nat.find_spec _ (Classical.decPred _) (exists_chip_nat bd b h), (hle _).mp le_rfl⟩
  · rintro ⟨hm, hmin⟩
    exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) (exists_chip_nat bd b h) m hm)
      ((hle m).mpr hmin)

/-- Raw spot map for `chipShapeUp`. -/
@[expose] noncomputable def chipShapeUpSpotFun {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (p : Fin (n + 1) × B) : Fin (n + 1) × B :=
  (@dite _ (¬ HasChipAt bd 0 p.2 ∧ ∃ j : Fin (n + 1), HasChipAt bd j p.2)
    (Classical.propDecidable _) (fun h ↦ Equiv.swap 0 (leftmostChip bd p.2 h.2) p.1)
    (fun _ ↦ p.1), p.2)

/-- `chipShapeUpSpotFun bd` is an involution on `Fin (n + 1) × B`. -/
theorem chipShapeUpSpotFun_involutive {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : Involutive (chipShapeUpSpotFun bd) := by
  rintro ⟨i, b⟩
  unfold chipShapeUpSpotFun
  dsimp only
  split_ifs with h₁ h₂
  · exact Prod.ext (Equiv.swap_apply_self 0 (leftmostChip bd b h₁.2) i) rfl
  · exact absurd h₁ h₂
  · rfl

/-- Spot permutation for `chipShapeUp`. -/
@[expose] noncomputable def chipShapeUpSpotPerm {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : Equiv.Perm (Fin (n + 1) × B) :=
  (chipShapeUpSpotFun_involutive bd).toPerm

/-- Shape Up round for Chipshaping: swaps spot `(0, b)` with `(leftmostChip bd b, b)` in both
`cardLoc` and `chipLoc` when rack `b` holds a chip and has no chip at `(0, b)`. -/
@[expose] noncomputable def chipShapeUp {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : ChipBoard n A B where
  cardLoc := bd.cardLoc.trans (chipShapeUpSpotPerm bd).toEmbedding
  chipLoc := bd.chipLoc.trans (chipShapeUpSpotPerm bd).toEmbedding

@[simp]
theorem chipShapeUp_cardLoc_apply {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (c : Fin (n + 1) × A) :
    (chipShapeUp bd).cardLoc c = chipShapeUpSpotFun bd (bd.cardLoc c) :=
  rfl

@[simp]
theorem chipShapeUp_chipLoc_apply {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (a : A) :
    (chipShapeUp bd).chipLoc a = chipShapeUpSpotFun bd (bd.chipLoc a) :=
  rfl

/-- Raw chip map for `chipShipOut`: moves each bad chip `(j, b)` (`j ≠ 0`) to
`cardLoc (j, a_good)` when rack `b` has representative chip `a_good` in the spades spot `(0, b)`. -/
noncomputable def rawChipShipOutFun {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (a_chip : A) : Fin (n + 1) × B := by
  classical
  exact if h : (bd.chipLoc a_chip).1 ≠ 0 ∧ HasChipAt bd 0 (bd.chipLoc a_chip).2 then
    bd.cardLoc ((bd.chipLoc a_chip).1, Classical.choose h.2)
  else
    bd.chipLoc a_chip

/-- Ship Out round for Chipshaping: updates `chipLoc` to `rawChipShipOutFun bd` when injective
and leaves `cardLoc` unchanged. -/
noncomputable def chipShipOut {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : ChipBoard n A B := by
  classical
  exact if hinj : Injective (rawChipShipOutFun bd) then
    ⟨bd.cardLoc, ⟨rawChipShipOutFun bd, hinj⟩⟩
  else
    bd

/-- Specification of an active `Trim` move from `(i, b)` to `(s, b_home)`: chip `a_chip` sits at
`(i, b)` on top of card `(s, a)` strictly to the left of its suit (`i < s`), and rank `a`'s
representative chip sits in the spades spot `(0, b_home)`. -/
@[expose] def TrimTargetSpec {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (i : Fin (n + 1)) (b : B)
    (s : Fin (n + 1)) (b_home : B) : Prop :=
  ∃ (a_chip a : A),
    bd.chipLoc a_chip = (i, b) ∧
    bd.cardLoc (s, a) = (i, b) ∧
    i < s ∧
    bd.chipLoc a = (0, b_home)

/-- Decidability of `TrimTargetSpec bd i b s b_home` for finite `A` and decidable equality on
`B`. -/
instance instDecidableTrimTargetSpec {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] [DecidableEq B] (bd : ChipBoard n A B)
    (i : Fin (n + 1)) (b : B) (s : Fin (n + 1)) (b_home : B) :
    Decidable (TrimTargetSpec bd i b s b_home) :=
  Fintype.decidableExistsFintype

/-- Right-uniqueness of `TrimTargetSpec`. -/
theorem trimTargetSpec_right_unique {n : ℕ} {A : Type u} {B : Type v}
    {bd : ChipBoard n A B} {q q₁ q₂ : Fin (n + 1) × B}
    (h₁ : TrimTargetSpec bd q.1 q.2 q₁.1 q₁.2) (h₂ : TrimTargetSpec bd q.1 q.2 q₂.1 q₂.2) :
    q₁ = q₂ := by
  rcases h₁ with ⟨_, a₁, _, hc₁, _, hb₁⟩
  rcases h₂ with ⟨_, a₂, _, hc₂, _, hb₂⟩
  have hca : (q₁.1, a₁) = (q₂.1, a₂) := bd.cardLoc.injective (hc₁.trans hc₂.symm)
  have ha_eq : a₁ = a₂ := (Prod.ext_iff.mp hca).2
  subst ha_eq
  have hb_eq : q₁.2 = q₂.2 := (Prod.ext_iff.mp (hb₁.symm.trans hb₂)).2
  exact Prod.ext (Prod.ext_iff.mp hca).1 hb_eq

/-- Left-uniqueness of `TrimTargetSpec`. -/
theorem trimTargetSpec_left_unique {n : ℕ} {A : Type u} {B : Type v}
    {bd : ChipBoard n A B} {q₁ q₂ q : Fin (n + 1) × B}
    (h₁ : TrimTargetSpec bd q₁.1 q₁.2 q.1 q.2) (h₂ : TrimTargetSpec bd q₂.1 q₂.2 q.1 q.2) :
    q₁ = q₂ := by
  rcases h₁ with ⟨_, a₁, _, hc₁, _, hb₁⟩
  rcases h₂ with ⟨_, a₂, _, hc₂, _, hb₂⟩
  have ha_eq : a₁ = a₂ := bd.chipLoc.injective (hb₁.trans hb₂.symm)
  subst ha_eq
  exact hc₁.symm.trans hc₂

/-- Irreflexivity of `TrimTargetSpec`. -/
theorem trimTargetSpec_irrefl {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (q : Fin (n + 1) × B) :
    ¬ TrimTargetSpec bd q.1 q.2 q.1 q.2 := by
  rintro ⟨_, _, _, _, hlt, _⟩
  exact lt_irrefl q.1 hlt

/-- Isolated active `Trim` pair `(q₁, q₂)` whose endpoints participate in no other active `Trim`
pair. -/
@[expose] def CleanTrimPair {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (q₁ q₂ : Fin (n + 1) × B) : Prop :=
  TrimTargetSpec bd q₁.1 q₁.2 q₂.1 q₂.2 ∧
  (∀ q' : Fin (n + 1) × B, ¬ TrimTargetSpec bd q₂.1 q₂.2 q'.1 q'.2) ∧
  (∀ q' : Fin (n + 1) × B, ¬ TrimTargetSpec bd q'.1 q'.2 q₁.1 q₁.2)

/-- Decidability of `CleanTrimPair bd q₁ q₂` for finite `A` and `B`. -/
instance instDecidableCleanTrimPair {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] [Fintype B] [DecidableEq B] (bd : ChipBoard n A B)
    (q₁ q₂ : Fin (n + 1) × B) :
    Decidable (CleanTrimPair bd q₁ q₂) :=
  decidable_of_iff
    (TrimTargetSpec bd q₁.1 q₁.2 q₂.1 q₂.2 ∧
      (∀ q' : Fin (n + 1) × B, ¬ TrimTargetSpec bd q₂.1 q₂.2 q'.1 q'.2) ∧
      (∀ q' : Fin (n + 1) × B, ¬ TrimTargetSpec bd q'.1 q'.2 q₁.1 q₁.2))
    Iff.rfl

/-- Raw spot map swapping all `CleanTrimPair` endpoints. -/
@[expose] noncomputable def chipTrimSpotFun {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (p : Fin (n + 1) × B) : Fin (n + 1) × B := by
  classical
  exact if h₁ : ∃ q₂, CleanTrimPair bd p q₂ then
    Classical.choose h₁
  else if h₂ : ∃ q₁, CleanTrimPair bd q₁ p then
    Classical.choose h₂
  else
    p

/-- `chipTrimSpotFun bd` is unconditionally an involution on `Fin (n + 1) × B`. -/
theorem chipTrimSpotFun_involutive {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : Involutive (chipTrimSpotFun bd) := by
  classical
  intro p
  unfold chipTrimSpotFun
  by_cases h₁ : ∃ q₂, CleanTrimPair bd p q₂
  · rw [dite_eq_left h₁]
    set q := Classical.choose h₁
    have hq : CleanTrimPair bd p q := Classical.choose_spec h₁
    have hnot : ¬ ∃ q₂, CleanTrimPair bd q q₂ := fun ⟨q₂, hq₂⟩ ↦ hq.2.1 q₂ hq₂.1
    have hex : ∃ q₁, CleanTrimPair bd q₁ q := ⟨p, hq⟩
    rw [dite_eq_right hnot, dite_eq_left hex]
    exact trimTargetSpec_left_unique (Classical.choose_spec hex).1 hq.1
  · rw [dite_eq_right h₁]
    by_cases h₂ : ∃ q₁, CleanTrimPair bd q₁ p
    · rw [dite_eq_left h₂]
      set q := Classical.choose h₂
      have hq : CleanTrimPair bd q p := Classical.choose_spec h₂
      have hex : ∃ q₂, CleanTrimPair bd q q₂ := ⟨p, hq⟩
      rw [dite_eq_left hex]
      exact trimTargetSpec_right_unique (Classical.choose_spec hex).1 hq.1
    · rw [dite_eq_right h₂, dite_eq_right h₁, dite_eq_right h₂]

/-- Spot permutation for `chipTrimStep`. -/
@[expose] noncomputable def chipTrimSpotPerm {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : Equiv.Perm (Fin (n + 1) × B) :=
  (chipTrimSpotFun_involutive bd).toPerm

/-- One `Trim` step on `ChipBoard n A B`: swaps cards across all `CleanTrimPair` spots while
leaving `chipLoc` unchanged. -/
@[expose] noncomputable def chipTrimStep {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : ChipBoard n A B where
  cardLoc := bd.cardLoc.trans (chipTrimSpotPerm bd).toEmbedding
  chipLoc := bd.chipLoc

@[simp]
theorem chipTrimStep_chipLoc {n : ℕ} {A : Type u} {B : Type v} (bd : ChipBoard n A B) :
    (chipTrimStep bd).chipLoc = bd.chipLoc :=
  rfl

@[simp]
theorem chipTrimStep_cardLoc_apply {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (c : Fin (n + 1) × A) :
    (chipTrimStep bd).cardLoc c = chipTrimSpotFun bd (bd.cardLoc c) :=
  rfl

/-- Predicate asserting that at least one card topped by a chip sits strictly to the left of the
spot for its suit (`i < s`). -/
@[expose] def HasActiveTrim {n : ℕ} {A : Type u} {B : Type v} (bd : ChipBoard n A B) : Prop :=
  ∃ (a_chip : A) (i : Fin (n + 1)) (b : B) (s : Fin (n + 1)) (a : A),
    bd.chipLoc a_chip = (i, b) ∧ bd.cardLoc (s, a) = (i, b) ∧ i < s

/-- Decidability of `HasActiveTrim bd` for finite `A` and `B`. -/
instance instDecidableHasActiveTrim {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] [Fintype B] [DecidableEq B] (bd : ChipBoard n A B) :
    Decidable (HasActiveTrim bd) :=
  Fintype.decidableExistsFintype

/-- Repeats `chipTrimStep` until no card topped by a chip is above its station
(`¬ HasActiveTrim`). -/
noncomputable def chipTrimLoop {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) : ChipBoard n A B := by
  classical
  exact if h : ∃ m : ℕ, ¬ HasActiveTrim (Nat.iterate chipTrimStep m bd) then
    Nat.iterate chipTrimStep (@Nat.find _ (Classical.decPred _) h) bd
  else
    bd

/-- Full Chipshaping iteration `chipRound f : ℕ → ChipBoard n A B`, alternating `Shape Up`,
`Ship Out`, and repeated `Trim` until quiescence. -/
noncomputable def chipRound {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : ℕ → ChipBoard n A B
  | 0 => initChipBoard f
  | r + 1 => chipTrimLoop (chipShipOut (chipShapeUp (chipRound f r)))

/-- Alternative Chipshaping schedule executing just one `chipTrimStep` per round. -/
noncomputable def singleTrimChipRound {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : ℕ → ChipBoard n A B
  | 0 => initChipBoard f
  | r + 1 => chipTrimStep (chipShipOut (chipShapeUp (singleTrimChipRound f r)))

end ChipshapingOps

/-! ### 2. Termination Bound, Exact Equivalence with Short Division, and Division -/

section EquivalenceAndTermination

/-- A non-spade card `c = (s, a)` (`s ≠ 0`) that has not been swapped during any `shortShipOut`
step prior to round `r`. -/
def UnshippedNonSpade {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) (c : Fin (n + 1) × A) : Prop :=
  c.1 ≠ 0 ∧ ∀ t < r, shortCardSwap (shortShapeUp (shortSeq f t)) c = c

private lemma shortSeq_locked_of_swapped {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {t r : ℕ} (htr : t < r)
    {c : Fin (n + 1) × A} (hc1 : c.1 ≠ 0)
    (hsw : shortCardSwap (shortShapeUp (shortSeq f t)) c ≠ c) :
    ∃ b_home : B, shortSeq f r (0, c.2) = (0, b_home) ∧ shortSeq f r c = (c.1, b_home) := by
  classical
  let g := shortShapeUp (shortSeq f t)
  have hg_inj : Injective g := shortShapeUp_injective (shortSeq f t).injective
  have hex : ∃ (b : B) (a' : A),
      ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = c.2 ∧ g (0, a') = (c.1, b) := by
    by_contra hnot
    exact hsw (shortCardSwap_fixed g hc1 hnot)
  obtain ⟨b_home, a', h0, hch, hga'⟩ := hex
  have h0_eq : g (0, c.2) = (0, b_home) := by
    rw [← hch]
    exact Classical.choose_spec h0
  have ht1_good : shortSeq f (t + 1) (0, c.2) = (0, b_home) := by
    change g (shortCardSwap g (0, c.2)) = (0, b_home)
    rw [shortCardSwap_good g (by rw [h0_eq]), h0_eq]
  have ht1_spot : shortSeq f (t + 1) c = (c.1, b_home) := by
    have hc_eta : c = (c.1, c.2) := Prod.ext rfl rfl
    change g (shortCardSwap g c) = (c.1, b_home)
    rw [hc_eta, shortCardSwap_target hg_inj hc1 h0 hch hga', hga']
  exact ⟨b_home, shortSeq_good_le (Nat.succ_le_of_lt htr) ht1_good,
    shortSeq_locked_forever f hc1 ht1_good ht1_spot r (Nat.succ_le_of_lt htr)⟩

private lemma unshippedNonSpade_of_bad_spade {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {r : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0)
    {a_good a_bad : A} {b : B}
    (hgood : shortShapeUp (shortSeq f r) (0, a_good) = (0, b))
    (hbad : shortShapeUp (shortSeq f r) (0, a_bad) = (j, b)) :
    UnshippedNonSpade f r (j, a_good) := by
  refine ⟨hj, fun t htr ↦ ?_⟩
  by_contra hsw
  obtain ⟨b_home, hr_good, hr_spot⟩ := shortSeq_locked_of_swapped f htr hj hsw
  have hsp0 : ShortHasSpadeAt (shortSeq f r) 0 b_home := ⟨a_good, hr_good⟩
  have hup_good := shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f r) hr_good hsp0
  have hup_spot := shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f r) hr_spot hsp0
  have hb_eq : b_home = b := (Prod.ext_iff.mp (hup_good.symm.trans hgood)).2
  subst hb_eq
  have hinj := shortShapeUp_injective (shortSeq f r).injective (hup_spot.trans hbad.symm)
  exact hj (Prod.ext_iff.mp hinj).1

/-- Inductive spade-chain witness of exact length `d` on `bd` at round `r`: either `d = 0` and
`c` is a spade (`c.1 = 0`), or `d = d' + 1`, `c` is a non-spade swapped in some round `t < r`,
and its home spot `(c.1, b_home)` holds a card `c'` with an `ExactSpadeChain` of length `d'`. -/
def ExactSpadeChain {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ)
    (bd : ChipBoard n A B) : ℕ → Fin (n + 1) × A → Prop
  | 0, c => c.1 = 0
  | d + 1, c =>
    c.1 ≠ 0 ∧ (∃ t < r, shortCardSwap (shortShapeUp (shortSeq f t)) c ≠ c) ∧
    ∃ b_home : B, bd.chipLoc c.2 = (0, b_home) ∧
      (∀ a' : A, bd.chipLoc a' ≠ (c.1, b_home)) ∧
      ∃ c' : Fin (n + 1) × A, bd.cardLoc c' = (c.1, b_home) ∧
        ExactSpadeChain f r bd d c'

private lemma exactSpadeChain_not_unshipped {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r d : ℕ} {bd : ChipBoard n A B}
    {c : Fin (n + 1) × A} (h : ExactSpadeChain f r bd d c) :
    ¬ UnshippedNonSpade f r c := by
  cases d with
  | zero => exact fun hu ↦ hu.1 h
  | succ d =>
    rcases h with ⟨_, ⟨t, ht, hsw⟩, _⟩
    exact fun hu ↦ hsw (hu.2 t ht)

private lemma exactSpadeChain_depth_unique {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r m₁ m₂ : ℕ} {bd : ChipBoard n A B}
    {c : Fin (n + 1) × A}
    (h₁ : ExactSpadeChain f r bd m₁ c) (h₂ : ExactSpadeChain f r bd m₂ c) :
    m₁ = m₂ := by
  induction m₁ generalizing m₂ c with
  | zero =>
    cases m₂ with
    | zero => rfl
    | succ m₂ => exact absurd h₁ h₂.1
  | succ m₁ ih =>
    cases m₂ with
    | zero => exact absurd h₂ h₁.1
    | succ m₂ =>
      rcases h₁ with ⟨_, _, bh₁, hbh₁, _, c₁, hc₁, hm₁⟩
      rcases h₂ with ⟨_, _, bh₂, hbh₂, _, c₂, hc₂, hm₂⟩
      have hbh : bh₁ = bh₂ := (Prod.ext_iff.mp (hbh₁.symm.trans hbh₂)).2
      subst hbh
      have hc12 : c₁ = c₂ := bd.cardLoc.injective (hc₁.trans hc₂.symm)
      subst hc12
      exact congrArg Nat.succ (ih hm₁ hm₂)

/-- When `CleanTrimPair bd q₁ q₂` holds, `chipTrimSpotPerm bd` swaps `q₁` and `q₂`. -/
theorem chipTrimSpotPerm_apply_clean {n : ℕ} {A : Type u} {B : Type v}
    {bd : ChipBoard n A B} {q₁ q₂ : Fin (n + 1) × B} (h : CleanTrimPair bd q₁ q₂) :
    chipTrimSpotPerm bd q₁ = q₂ ∧ chipTrimSpotPerm bd q₂ = q₁ := by
  classical
  have h1 : chipTrimSpotFun bd q₁ = q₂ := by
    unfold chipTrimSpotFun
    have hex : ∃ q', CleanTrimPair bd q₁ q' := ⟨q₂, h⟩
    rw [dite_eq_left hex]
    exact trimTargetSpec_right_unique (Classical.choose_spec hex).1 h.1
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact chipTrimSpotFun_involutive bd q₁

/-- When `¬ HasActiveTrim bd`, `chipTrimSpotPerm bd` is the identity and `chipTrimStep bd = bd`. -/
theorem chipTrimStep_eq_self {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (hnot : ¬ HasActiveTrim bd) :
    chipTrimStep bd = bd := by
  classical
  have hperm : ∀ p : Fin (n + 1) × B, chipTrimSpotFun bd p = p := by
    intro p
    unfold chipTrimSpotFun
    have h₁ : ¬ ∃ q₂, CleanTrimPair bd p q₂ := by
      rintro ⟨q₂, ⟨a_chip, a, hchip, hcard, hlt, _⟩, _⟩
      exact hnot ⟨a_chip, p.1, p.2, q₂.1, a, hchip, hcard, hlt⟩
    have h₂ : ¬ ∃ q₁, CleanTrimPair bd q₁ p := by
      rintro ⟨q₁, ⟨a_chip, a, hchip, hcard, hlt, _⟩, _⟩
      exact hnot ⟨a_chip, q₁.1, q₁.2, p.1, a, hchip, hcard, hlt⟩
    rw [dite_eq_right h₁, dite_eq_right h₂]
  exact ChipBoard.ext (Embedding.ext fun c ↦ hperm (bd.cardLoc c)) rfl

private lemma cleanTrimPair_of_chain_cov {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r : ℕ} {bd : ChipBoard n A B}
    (hcov : ∀ a_chip : A, ∃ c : Fin (n + 1) × A,
      bd.cardLoc c = bd.chipLoc a_chip ∧ ∃ d, ExactSpadeChain f r bd d c)
    {q₁ q₂ : Fin (n + 1) × B} (htrim : TrimTargetSpec bd q₁.1 q₁.2 q₂.1 q₂.2) :
    CleanTrimPair bd q₁ q₂ := by
  have hno_tgt : ∀ p₁ p₂ : Fin (n + 1) × B,
      TrimTargetSpec bd p₁.1 p₁.2 p₂.1 p₂.2 → ∀ a' : A, bd.chipLoc a' ≠ p₂ := by
    rintro p₁ p₂ ⟨a_chip, a, hchip, hcard, hlt, hb⟩
    obtain ⟨c₀, hc₀, d, hd⟩ := hcov a_chip
    have hce : c₀ = (p₂.1, a) := bd.cardLoc.injective (hc₀.trans (hchip.trans hcard.symm))
    subst hce
    cases d with
    | zero =>
      change p₂.1 = 0 at hd
      exact absurd (hd ▸ hlt) (Fin.not_lt_zero p₁.1)
    | succ d =>
      rcases hd with ⟨_, _, b_home, hb', hfree, _⟩
      have hbeq : b_home = p₂.2 := (Prod.ext_iff.mp (hb'.symm.trans hb)).2
      subst hbeq
      exact hfree
  refine ⟨htrim, fun q' ⟨a', _, hchip', _⟩ ↦ hno_tgt q₁ q₂ htrim a' hchip', ?_⟩
  rcases htrim with ⟨a_chip, _, hchip, _⟩
  exact fun q' hq' ↦ hno_tgt q' q₁ hq' a_chip hchip

private lemma chipTrimSpotFun_fix_home {n : ℕ} {A : Type u} {B : Type v}
    {bd : ChipBoard n A B} {c : Fin (n + 1) × A} {b_home : B}
    (hb : bd.chipLoc c.2 = (0, b_home))
    (hfree : ∀ a' : A, bd.chipLoc a' ≠ (c.1, b_home))
    (hnot : ¬ TrimTargetSpec bd (bd.cardLoc c).1 (bd.cardLoc c).2 c.1 b_home) :
    chipTrimSpotFun bd (c.1, b_home) = (c.1, b_home) := by
  classical
  unfold chipTrimSpotFun
  have hn1 : ¬ ∃ q₂, CleanTrimPair bd (c.1, b_home) q₂ := by
    rintro ⟨q₂, ⟨a_chip, _, hchip, _⟩, _⟩
    exact hfree a_chip hchip
  have hn2 : ¬ ∃ q₁, CleanTrimPair bd q₁ (c.1, b_home) := by
    rintro ⟨q₁, ⟨a_chip, a₂, hchip, hcard, hlt, hb₂⟩, _⟩
    have ha_eq : a₂ = c.2 := bd.chipLoc.injective (hb₂.trans hb.symm)
    subst ha_eq
    have hc_eta : (c.1, c.2) = c := Prod.ext rfl rfl
    rw [hc_eta] at hcard
    have hq1 : q₁ = bd.cardLoc c := (Prod.ext rfl rfl).trans hcard.symm
    subst hq1
    exact hnot ⟨a_chip, c.2, hchip, rfl, hlt, hb⟩
  rw [dite_eq_right hn1, dite_eq_right hn2]

private lemma exactSpadeChain_trimStep_of_not_source {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r d : ℕ} {bd : ChipBoard n A B}
    {c : Fin (n + 1) × A} (hd : ExactSpadeChain f r bd d c)
    (hnot : ∀ b_home : B, ¬ TrimTargetSpec bd (bd.cardLoc c).1 (bd.cardLoc c).2 c.1 b_home) :
    ExactSpadeChain f r (chipTrimStep bd) d c := by
  induction d generalizing c with
  | zero => exact hd
  | succ d ih =>
    rcases hd with ⟨hc1, hsw, b_home, hb, hfree, c', hc', hd'⟩
    refine ⟨hc1, hsw, b_home, hb, hfree, c', ?_, ?_⟩
    · rw [chipTrimStep_cardLoc_apply, hc']
      exact chipTrimSpotFun_fix_home hb hfree (hnot b_home)
    · refine ih hd' (fun b' ⟨a_chip, _, hchip, _⟩ ↦ ?_)
      rw [hc'] at hchip
      exact hfree a_chip hchip

/-- Combined invariant propagated through the `m`-step `Trim` iteration in round `r'`:
`K` bounds the strict active chain depth remaining among cards topped by chips that still sit
strictly to the left of their suit. -/
def ChipTrimState {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r' K : ℕ) (bd : ChipBoard n A B) : Prop :=
  (∀ a : A, bd.chipLoc a = shortSeq f r' (0, a)) ∧
  (∀ c : Fin (n + 1) × A, UnshippedNonSpade f r' c → bd.cardLoc c = shortSeq f r' c) ∧
  (∀ a_chip : A, ∃ c : Fin (n + 1) × A, bd.cardLoc c = bd.chipLoc a_chip ∧
    ((c.1 ≤ (bd.cardLoc c).1 ∧ ∃ d ≤ r', ExactSpadeChain f r' bd d c) ∨
     (∃ d < K, (bd.cardLoc c).1 < c.1 ∧ ExactSpadeChain f r' bd (d + 1) c)))

private lemma chipTrimState_cov {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r' K : ℕ} {bd : ChipBoard n A B}
    (hst : ChipTrimState f r' K bd) (hK : K ≤ r') :
    ∀ a_chip : A, ∃ c : Fin (n + 1) × A,
      bd.cardLoc c = bd.chipLoc a_chip ∧ ∃ d ≤ r', ExactSpadeChain f r' bd d c := by
  intro a_chip
  obtain ⟨c, hcc, hdisj⟩ := hst.2.2 a_chip
  rcases hdisj with ⟨_, d, hd, hch⟩ | ⟨d, hdK, _, hch⟩
  · exact ⟨c, hcc, d, hd, hch⟩
  · exact ⟨c, hcc, d + 1, Nat.succ_le_of_lt (lt_of_lt_of_le hdK hK), hch⟩

private lemma chipTrimState_step {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r' K : ℕ} {bd : ChipBoard n A B}
    (hst : ChipTrimState f r' K bd) (hK : K ≤ r') :
    ChipTrimState f r' (K - 1) (chipTrimStep bd) := by
  classical
  have hcov_le := chipTrimState_cov hst hK
  have hcov : ∀ a_chip : A, ∃ c : Fin (n + 1) × A,
      bd.cardLoc c = bd.chipLoc a_chip ∧ ∃ d, ExactSpadeChain f r' bd d c :=
    fun a_chip ↦ let ⟨c, hcc, d, _, hd⟩ := hcov_le a_chip; ⟨c, hcc, d, hd⟩
  refine ⟨hst.1, ?_, ?_⟩
  · intro c hu
    rw [chipTrimStep_cardLoc_apply]
    unfold chipTrimSpotFun
    have hn1 : ¬ ∃ q₂, CleanTrimPair bd (bd.cardLoc c) q₂ := by
      rintro ⟨q₂, ⟨a_chip, _, hchip, _⟩, _⟩
      obtain ⟨c₀, hc₀, d, _, hd⟩ := hcov_le a_chip
      have hce : c₀ = c := bd.cardLoc.injective (hc₀.trans hchip)
      subst hce
      exact exactSpadeChain_not_unshipped hd hu
    have hn2 : ¬ ∃ q₁, CleanTrimPair bd q₁ (bd.cardLoc c) := by
      rintro ⟨q₁, ⟨a_chip, a, hchip, hcard, hlt, hb⟩, _⟩
      obtain ⟨c₀, hc₀, d, _, hd⟩ := hcov_le a_chip
      have hce₀ : c₀ = ((bd.cardLoc c).1, a) :=
        bd.cardLoc.injective (hc₀.trans (hchip.trans hcard.symm))
      subst hce₀
      cases d with
      | zero =>
        change (bd.cardLoc c).1 = 0 at hd
        exact absurd (hd ▸ hlt) (Fin.not_lt_zero q₁.1)
      | succ d =>
        rcases hd with ⟨_, _, b_home, hb', _, c', hc', hd'⟩
        have hbeq : b_home = (bd.cardLoc c).2 := (Prod.ext_iff.mp (hb'.symm.trans hb)).2
        subst hbeq
        have hce : c' = c := bd.cardLoc.injective hc'
        subst hce
        exact exactSpadeChain_not_unshipped hd' hu
    rw [dite_eq_right hn1, dite_eq_right hn2]
    exact hst.2.1 c hu
  · intro a_chip
    obtain ⟨c₀, hc₀, hdisj⟩ := hst.2.2 a_chip
    set p := bd.chipLoc a_chip
    by_cases h1 : ∃ q₂, CleanTrimPair bd p q₂
    · obtain ⟨q₂, hclean⟩ := h1
      rcases hclean.1 with ⟨_, a, _, hcard, hlt, hb⟩
      have hc₀_eq : c₀ = (q₂.1, a) := bd.cardLoc.injective (hc₀.trans hcard.symm)
      subst hc₀_eq
      rcases hdisj with ⟨hle, _⟩ | ⟨d, hdK, _, hd⟩
      · have hle' : q₂.1 ≤ p.1 := by simpa only [hc₀] using hle
        exact absurd hlt (not_lt.mpr hle')
      · rcases hd with ⟨_, _, b_home, hb', hfree, c', hc', hd'⟩
        have hbeq : b_home = q₂.2 := (Prod.ext_iff.mp (hb'.symm.trans hb)).2
        subst hbeq
        have hswap_q2 : chipTrimSpotFun bd q₂ = p := (chipTrimSpotPerm_apply_clean hclean).2
        have hc'_after : (chipTrimStep bd).cardLoc c' = p := by
          rw [chipTrimStep_cardLoc_apply, hc', hswap_q2]
        have hd'_next : ExactSpadeChain f r' (chipTrimStep bd) d c' := by
          refine exactSpadeChain_trimStep_of_not_source hd' (fun b' ⟨ac, _, hac, _⟩ ↦ ?_)
          rw [hc'] at hac
          exact hfree ac hac
        refine ⟨c', hc'_after, ?_⟩
        by_cases hle' : c'.1 ≤ ((chipTrimStep bd).cardLoc c').1
        · exact Or.inl ⟨hle', d, by omega, hd'_next⟩
        · cases d with
          | zero =>
            change c'.1 = 0 at hd'_next
            exact absurd (hd'_next ▸ Fin.zero_le _) hle'
          | succ d' =>
            exact Or.inr ⟨d', by omega, not_le.mp hle', hd'_next⟩
    · have hn2 : ¬ ∃ q₁, CleanTrimPair bd q₁ p := fun ⟨q₁, hq⟩ ↦ by
        rcases hq.1 with ⟨ac, a, hac, hcard, hlt, hb⟩
        obtain ⟨c₁, hc₁, d, _, hd⟩ := hcov_le ac
        have hc₁_eq : c₁ = (p.1, a) := bd.cardLoc.injective (hc₁.trans (hac.trans hcard.symm))
        subst hc₁_eq
        cases d with
        | zero =>
          change p.1 = 0 at hd
          exact absurd (hd ▸ hlt) (Fin.not_lt_zero q₁.1)
        | succ d =>
          rcases hd with ⟨_, _, bh, hbh, hfree, _⟩
          have hbh_eq : bh = p.2 := (Prod.ext_iff.mp (hbh.symm.trans hb)).2
          subst hbh_eq
          exact hfree a_chip rfl
      have hp_fix : chipTrimSpotFun bd p = p := by
        unfold chipTrimSpotFun
        rw [dite_eq_right h1, dite_eq_right hn2]
      have hc₀_after : (chipTrimStep bd).cardLoc c₀ = p := by
        rw [chipTrimStep_cardLoc_apply, hc₀, hp_fix]
      rcases hdisj with ⟨hle, d, hd_le, hd⟩ | ⟨d, _, hlt, hd⟩
      · refine ⟨c₀, hc₀_after, Or.inl ⟨by rw [hc₀_after, ← hc₀]; exact hle, d, hd_le, ?_⟩⟩
        refine exactSpadeChain_trimStep_of_not_source hd (fun b_home ⟨_, _, _, _, hlt', _⟩ ↦ ?_)
        exact absurd hlt' (not_lt.mpr hle)
      · rcases hd with ⟨_, _, b_home, hb, _⟩
        have hlt_p : p.1 < c₀.1 := by simpa only [hc₀] using hlt
        have hspec : TrimTargetSpec bd p.1 p.2 c₀.1 b_home :=
          ⟨a_chip, c₀.2, rfl, hc₀, hlt_p, hb⟩
        exact absurd ⟨(c₀.1, b_home), cleanTrimPair_of_chain_cov hcov hspec⟩ h1

private lemma chipTrimState_iterate {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r' : ℕ} {bd : ChipBoard n A B}
    (hst : ChipTrimState f r' r' bd) (m : ℕ) :
    ChipTrimState f r' (r' - m) (Nat.iterate chipTrimStep m bd) := by
  induction m with
  | zero => simpa using hst
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := chipTrimState_step ih (Nat.sub_le r' m)
    rwa [Nat.sub_sub] at hstep

private lemma not_hasActiveTrim_of_state_zero {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r' : ℕ} {bd : ChipBoard n A B}
    (hst : ChipTrimState f r' 0 bd) :
    ¬ HasActiveTrim bd := by
  rintro ⟨a_chip, i, b, s, a, hchip, hcard, hlt⟩
  obtain ⟨c, hcc, hdisj⟩ := hst.2.2 a_chip
  have hce : c = (s, a) := bd.cardLoc.injective (hcc.trans (hchip.trans hcard.symm))
  subst hce
  rcases hdisj with ⟨hle, _⟩ | ⟨d, hd0, _⟩
  · have hle' : s ≤ i := by simpa only [hcard] using hle
    exact absurd hlt (not_lt.mpr hle')
  · exact Nat.not_lt_zero d hd0

/-- Round-end invariant satisfied by `chipRound f r` for every `r : ℕ`. -/
def ChipRoundInv {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) (bd : ChipBoard n A B) : Prop :=
  (∀ a : A, bd.chipLoc a = shortSeq f r (0, a)) ∧
  (∀ c : Fin (n + 1) × A, UnshippedNonSpade f r c → bd.cardLoc c = shortSeq f r c) ∧
  ¬ HasActiveTrim bd ∧
  (∀ a_chip : A, ∃ c : Fin (n + 1) × A,
    bd.cardLoc c = bd.chipLoc a_chip ∧ ∃ d ≤ r, ExactSpadeChain f r bd d c)

private lemma chipShapeUpSpotFun_eq_shortSpotSwap {n : ℕ} {A : Type u} {B : Type v}
    {bd : ChipBoard n A B} {g : Fin (n + 1) × A → Fin (n + 1) × B}
    (hchip : ∀ a : A, bd.chipLoc a = g (0, a)) (p : Fin (n + 1) × B) :
    chipShapeUpSpotFun bd p = shortSpotSwap g p := by
  rcases p with ⟨i, b⟩
  have hhas : ∀ j b', HasChipAt bd j b' ↔ ShortHasSpadeAt g j b' := by
    intro j b'
    simp only [hasChipAt_iff, shortHasSpadeAt_iff, hchip]
  unfold chipShapeUpSpotFun
  dsimp only
  by_cases hc0 : HasChipAt bd 0 b
  · rw [dite_eq_right (fun h ↦ h.1 hc0),
      shortSpotSwap_self_of_shortHasSpadeAt_zero g ((hhas 0 b).mp hc0)]
  · by_cases hex : ∃ j : Fin (n + 1), HasChipAt bd j b
    · have hs0 : ¬ ShortHasSpadeAt g 0 b := fun h0 ↦ hc0 ((hhas 0 b).mpr h0)
      have hsex : ∃ j : Fin (n + 1), ShortHasSpadeAt g j b :=
        let ⟨j, hj⟩ := hex; ⟨j, (hhas j b).mp hj⟩
      rw [dite_eq_left ⟨hc0, hex⟩, shortSpotSwap_of_not_shortHasSpadeAt_zero g hs0 hsex]
      have hlm : leftmostChip bd b hex = shortLeftmostSpade g b hsex := by
        apply Fin.ext
        have hspec := (leftmostChip_eq_iff bd b hex (leftmostChip bd b hex).val).mp rfl
        refine ((shortLeftmostSpade_eq_iff g b hsex (leftmostChip bd b hex).val).mpr
          ⟨?_, ?_⟩).symm
        · obtain ⟨hm, hcm⟩ := hspec.1
          exact ⟨hm, (hhas ⟨_, hm⟩ b).mp hcm⟩
        · intro k hk ⟨hk', hsk⟩
          exact hspec.2 k hk ⟨hk', (hhas ⟨k, hk'⟩ b).mpr hsk⟩
      rw [hlm]
    · have hnot : ¬ ∃ j : Fin (n + 1), ShortHasSpadeAt g j b :=
        fun ⟨j, hj⟩ ↦ hex ⟨j, (hhas j b).mpr hj⟩
      rw [dite_eq_right (fun h ↦ hex h.2), shortSpotSwap_of_not_exists g hnot]

private lemma exactSpadeChain_shapeUp {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r d : ℕ} {bd : ChipBoard n A B}
    {c : Fin (n + 1) × A} (hd : ExactSpadeChain f r bd d c) :
    ExactSpadeChain f r (chipShapeUp bd) d c := by
  induction d generalizing c with
  | zero => exact hd
  | succ d ih =>
    rcases hd with ⟨hc1, hsw, b_home, hb, hfree, c', hc', hd'⟩
    have hfix : ∀ i : Fin (n + 1), chipShapeUpSpotFun bd (i, b_home) = (i, b_home) := by
      intro i
      unfold chipShapeUpSpotFun
      dsimp only
      rw [dite_eq_right (fun h ↦ h.1 ⟨c.2, hb⟩)]
    refine ⟨hc1, hsw, b_home, ?_, ?_, c', ?_, ih hd'⟩
    · rw [chipShapeUp_chipLoc_apply, hb, hfix 0]
    · intro a' ha'
      rw [chipShapeUp_chipLoc_apply] at ha'
      have hinv := chipShapeUpSpotFun_involutive bd (bd.chipLoc a')
      rw [ha', hfix c.1] at hinv
      exact hfree a' hinv.symm
    · rw [chipShapeUp_cardLoc_apply, hc', hfix c.1]

private lemma rawChipShipOutFun_eq_shortSeq_succ {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r : ℕ} {bd : ChipBoard n A B}
    (hchip : ∀ a : A, bd.chipLoc a = shortSeq f r (0, a))
    (hunshipped : ∀ c : Fin (n + 1) × A, UnshippedNonSpade f r c → bd.cardLoc c = shortSeq f r c)
    (a_chip : A) :
    rawChipShipOutFun (chipShapeUp bd) a_chip = shortSeq f (r + 1) (0, a_chip) := by
  classical
  let bd_up := chipShapeUp bd
  let g_up := shortShapeUp (shortSeq f r)
  have hup_chip : ∀ a : A, bd_up.chipLoc a = g_up (0, a) := by
    intro a
    rw [chipShapeUp_chipLoc_apply, chipShapeUpSpotFun_eq_shortSpotSwap hchip, hchip]
    rfl
  unfold rawChipShipOutFun
  change (if h : (bd_up.chipLoc a_chip).1 ≠ 0 ∧ HasChipAt bd_up 0 (bd_up.chipLoc a_chip).2 then
      bd_up.cardLoc ((bd_up.chipLoc a_chip).1, Classical.choose h.2)
    else bd_up.chipLoc a_chip) = shortSeq f (r + 1) (0, a_chip)
  by_cases hne : (bd_up.chipLoc a_chip).1 = 0
  · rw [dite_eq_right (fun h ↦ h.1 hne), hup_chip a_chip]
    have hne' : (g_up (0, a_chip)).1 = 0 := by rwa [← hup_chip a_chip]
    change g_up (0, a_chip) = g_up (shortCardSwap g_up (0, a_chip))
    rw [shortCardSwap_good g_up hne']
  · have hne' : (g_up (0, a_chip)).1 ≠ 0 := by rwa [← hup_chip a_chip]
    have hsp0 : ShortHasSpadeAt g_up 0 (g_up (0, a_chip)).2 :=
      shortShapeUp_inv (shortSeq f r) (g_up (0, a_chip)).1 (g_up (0, a_chip)).2
        ⟨a_chip, Prod.ext rfl rfl⟩
    have hc0 : HasChipAt bd_up 0 (bd_up.chipLoc a_chip).2 := by
      obtain ⟨ag, hag⟩ := hsp0
      exact ⟨ag, by rw [hup_chip ag, hup_chip a_chip, hag]⟩
    rw [dite_eq_left ⟨hne, hc0⟩]
    set ag := Classical.choose hc0
    have hag_chip : bd_up.chipLoc ag = (0, (bd_up.chipLoc a_chip).2) := Classical.choose_spec hc0
    have hag_up : g_up (0, ag) = (0, (g_up (0, a_chip)).2) := by
      rw [← hup_chip ag, ← hup_chip a_chip, hag_chip]
    have hbad_up : g_up (0, a_chip) = ((g_up (0, a_chip)).1, (g_up (0, a_chip)).2) :=
      Prod.ext rfl rfl
    have hu : UnshippedNonSpade f r ((g_up (0, a_chip)).1, ag) :=
      unshippedNonSpade_of_bad_spade f hne' hag_up hbad_up
    have hcard_eq : bd_up.cardLoc ((bd_up.chipLoc a_chip).1, ag) =
        g_up ((g_up (0, a_chip)).1, ag) := by
      rw [hup_chip a_chip]
      change chipShapeUpSpotFun bd (bd.cardLoc ((g_up (0, a_chip)).1, ag)) =
        shortSpotSwap (shortSeq f r) (shortSeq f r ((g_up (0, a_chip)).1, ag))
      rw [chipShapeUpSpotFun_eq_shortSpotSwap hchip, hunshipped _ hu]
    have hchoose_eq : Classical.choose hsp0 = ag := by
      have h1 : g_up (0, Classical.choose hsp0) = g_up (0, ag) :=
        (Classical.choose_spec hsp0).trans hag_up.symm
      exact (Prod.ext_iff.mp (shortShapeUp_injective (shortSeq f r).injective h1)).2
    change bd_up.cardLoc ((bd_up.chipLoc a_chip).1, ag) = g_up (shortCardSwap g_up (0, a_chip))
    rw [hcard_eq, shortCardSwap_bad g_up hsp0 hne', hchoose_eq]

private lemma exactSpadeChain_shipOut {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r d : ℕ} {bd_up bd_out : ChipBoard n A B}
    (hcard : bd_out.cardLoc = bd_up.cardLoc)
    (hchip_up : ∀ a : A, bd_up.chipLoc a = shortShapeUp (shortSeq f r) (0, a))
    (hchip_out : ∀ a : A, bd_out.chipLoc a = shortSeq f (r + 1) (0, a))
    {c : Fin (n + 1) × A} (hd : ExactSpadeChain f r bd_up d c) :
    ExactSpadeChain f (r + 1) bd_out d c := by
  induction d generalizing c with
  | zero => exact hd
  | succ d ih =>
    rcases hd with ⟨hc1, ⟨t, ht, hsw⟩, b_home, hb, _, c', hc', hd'⟩
    have hb_up : shortShapeUp (shortSeq f r) (0, c.2) = (0, b_home) := by
      rwa [← hchip_up c.2]
    have hb_out : bd_out.chipLoc c.2 = (0, b_home) := by
      rw [hchip_out c.2, shortSeq_succ, shortShipOut_apply,
        shortCardSwap_good (shortShapeUp (shortSeq f r)) (by rw [hb_up]), hb_up]
    obtain ⟨b', hgood_r1, hspot_r1⟩ :=
      shortSeq_locked_of_swapped f (lt_trans ht (Nat.lt_succ_self r)) hc1 hsw
    have hb_eq : b' = b_home := by
      have h1 : shortSeq f (r + 1) (0, c.2) = (0, b_home) := by rwa [← hchip_out c.2]
      exact (Prod.ext_iff.mp (hgood_r1.symm.trans h1)).2
    rw [hb_eq] at hspot_r1
    refine ⟨hc1, ⟨t, lt_trans ht (Nat.lt_succ_self r), hsw⟩, b_home, hb_out, ?_, c', ?_, ih hd'⟩
    · intro a' ha'
      rw [hchip_out a', ← hspot_r1] at ha'
      exact hc1 (Prod.ext_iff.mp ((shortSeq f (r + 1)).injective ha')).1.symm
    · rwa [hcard]

private lemma chipTrimState_after_shipOut {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A ↪ Fin (n + 1) × B} {r : ℕ} {bd : ChipBoard n A B}
    (hinv : ChipRoundInv f r bd) :
    Injective (rawChipShipOutFun (chipShapeUp bd)) ∧
    ChipTrimState f (r + 1) (r + 1) (chipShipOut (chipShapeUp bd)) := by
  classical
  rcases hinv with ⟨hchip, hunshipped, _, hcov⟩
  let bd_up := chipShapeUp bd
  let g_up := shortShapeUp (shortSeq f r)
  have hup_chip : ∀ a : A, bd_up.chipLoc a = g_up (0, a) := by
    intro a
    rw [chipShapeUp_chipLoc_apply, chipShapeUpSpotFun_eq_shortSpotSwap hchip, hchip]
    rfl
  have hraw_eq : ∀ a_chip : A, rawChipShipOutFun bd_up a_chip = shortSeq f (r + 1) (0, a_chip) :=
    rawChipShipOutFun_eq_shortSeq_succ hchip hunshipped
  have hraw_inj : Injective (rawChipShipOutFun bd_up) := by
    intro a₁ a₂ heq
    have h12 : shortSeq f (r + 1) (0, a₁) = shortSeq f (r + 1) (0, a₂) :=
      (hraw_eq a₁).symm.trans (heq.trans (hraw_eq a₂))
    exact (Prod.ext_iff.mp ((shortSeq f (r + 1)).injective h12)).2
  let bd_out := chipShipOut bd_up
  have hout_card : bd_out.cardLoc = bd_up.cardLoc := by
    change (if hinj : Injective (rawChipShipOutFun bd_up) then
        (⟨bd_up.cardLoc, ⟨rawChipShipOutFun bd_up, hinj⟩⟩ : ChipBoard n A B) else bd_up).cardLoc =
      bd_up.cardLoc
    rw [dite_eq_left hraw_inj]
  have hout_chip : ∀ a : A, bd_out.chipLoc a = shortSeq f (r + 1) (0, a) := by
    intro a
    change (if hinj : Injective (rawChipShipOutFun bd_up) then
        (⟨bd_up.cardLoc, ⟨rawChipShipOutFun bd_up, hinj⟩⟩ : ChipBoard n A B) else bd_up).chipLoc a =
      shortSeq f (r + 1) (0, a)
    rw [dite_eq_left hraw_inj]
    exact hraw_eq a
  have hout_unshipped : ∀ c : Fin (n + 1) × A,
      UnshippedNonSpade f (r + 1) c → bd_out.cardLoc c = shortSeq f (r + 1) c := by
    intro c ⟨hc1, hall⟩
    have hu_r : UnshippedNonSpade f r c :=
      ⟨hc1, fun t ht ↦ hall t (lt_trans ht (Nat.lt_succ_self r))⟩
    have hsw_r : shortCardSwap g_up c = c := hall r (Nat.lt_succ_self r)
    rw [hout_card, chipShapeUp_cardLoc_apply, chipShapeUpSpotFun_eq_shortSpotSwap hchip,
      hunshipped c hu_r]
    change shortSpotSwap (shortSeq f r) (shortSeq f r c) = g_up (shortCardSwap g_up c)
    rw [hsw_r]
    rfl
  refine ⟨hraw_inj, hout_chip, hout_unshipped, ?_⟩
  intro a_chip
  obtain ⟨c_old, hc_old_bd, d_old, hd_old_le, hd_old⟩ := hcov a_chip
  have hc_old_up : bd_up.cardLoc c_old = bd_up.chipLoc a_chip :=
    congrArg (chipShapeUpSpotFun bd) hc_old_bd
  have hd_old_out : ExactSpadeChain f (r + 1) bd_out d_old c_old :=
    exactSpadeChain_shipOut hout_card hup_chip hout_chip (exactSpadeChain_shapeUp hd_old)
  by_cases hne : (bd_up.chipLoc a_chip).1 = 0
  · have hsame : bd_out.chipLoc a_chip = bd_up.chipLoc a_chip := by
      rw [hout_chip a_chip, ← hraw_eq a_chip]
      unfold rawChipShipOutFun
      change (if h : (bd_up.chipLoc a_chip).1 ≠ 0 ∧ HasChipAt bd_up 0 (bd_up.chipLoc a_chip).2 then
          bd_up.cardLoc ((bd_up.chipLoc a_chip).1, Classical.choose h.2)
        else bd_up.chipLoc a_chip) = bd_up.chipLoc a_chip
      rw [dite_eq_right (fun h ↦ h.1 hne)]
    have hc_old_out : bd_out.cardLoc c_old = bd_out.chipLoc a_chip := by
      rw [hout_card, hsame]
      exact hc_old_up
    refine ⟨c_old, hc_old_out, ?_⟩
    by_cases hle : c_old.1 ≤ (bd_out.cardLoc c_old).1
    · exact Or.inl ⟨hle, d_old, Nat.le_succ_of_le hd_old_le, hd_old_out⟩
    · cases d_old with
      | zero =>
        change c_old.1 = 0 at hd_old_out
        exact absurd (hd_old_out ▸ Fin.zero_le _) hle
      | succ d' =>
        exact Or.inr ⟨d', by omega, not_le.mp hle, hd_old_out⟩
  · have hne_g : (g_up (0, a_chip)).1 ≠ 0 := by rwa [← hup_chip a_chip]
    have hsp0 : ShortHasSpadeAt g_up 0 (g_up (0, a_chip)).2 :=
      shortShapeUp_inv (shortSeq f r) (g_up (0, a_chip)).1 (g_up (0, a_chip)).2
        ⟨a_chip, Prod.ext rfl rfl⟩
    have hc0 : HasChipAt bd_up 0 (bd_up.chipLoc a_chip).2 := by
      obtain ⟨ag, hag⟩ := hsp0
      exact ⟨ag, by rw [hup_chip ag, hup_chip a_chip, hag]⟩
    set ag := Classical.choose hc0
    have hag_chip : bd_up.chipLoc ag = (0, (bd_up.chipLoc a_chip).2) := Classical.choose_spec hc0
    have hag_up : g_up (0, ag) = (0, (g_up (0, a_chip)).2) := by
      rw [← hup_chip ag, ← hup_chip a_chip, hag_chip]
    let c_new : Fin (n + 1) × A := ((bd_up.chipLoc a_chip).1, ag)
    have hc_new_out : bd_out.cardLoc c_new = bd_out.chipLoc a_chip := by
      rw [hout_chip a_chip, ← hraw_eq a_chip, hout_card]
      unfold rawChipShipOutFun
      change bd_up.cardLoc c_new =
        if h : (bd_up.chipLoc a_chip).1 ≠ 0 ∧ HasChipAt bd_up 0 (bd_up.chipLoc a_chip).2 then
          bd_up.cardLoc ((bd_up.chipLoc a_chip).1, Classical.choose h.2)
        else bd_up.chipLoc a_chip
      rw [dite_eq_left ⟨hne, hc0⟩]
    have hchoose_eq : Classical.choose hsp0 = ag := by
      have h1 : g_up (0, Classical.choose hsp0) = g_up (0, ag) :=
        (Classical.choose_spec hsp0).trans hag_up.symm
      exact (Prod.ext_iff.mp (shortShapeUp_injective (shortSeq f r).injective h1)).2
    have hga_chip : g_up (0, a_chip) = ((bd_up.chipLoc a_chip).1, (g_up (0, a_chip)).2) := by
      rw [hup_chip a_chip]
    have hsw_new : shortCardSwap g_up c_new ≠ c_new := by
      have htar := shortCardSwap_target
        (shortShapeUp_injective (shortSeq f r).injective) hne hsp0 hchoose_eq hga_chip
      rw [htar]
      exact fun heq ↦ hne (Prod.ext_iff.mp heq).1.symm
    have hag_out : bd_out.chipLoc ag = (0, (bd_up.chipLoc a_chip).2) := by
      rw [hout_chip ag]
      change g_up (shortCardSwap g_up (0, ag)) = (0, (bd_up.chipLoc a_chip).2)
      rw [shortCardSwap_good g_up (by rw [hag_up]), hag_up, ← hup_chip a_chip]
    obtain ⟨b', hgood_r1, hspot_r1⟩ :=
      shortSeq_locked_of_swapped f (Nat.lt_succ_self r) hne hsw_new
    have hb'_eq : b' = (bd_up.chipLoc a_chip).2 := by
      have h1 : shortSeq f (r + 1) (0, ag) = (0, (bd_up.chipLoc a_chip).2) := by
        rwa [← hout_chip ag]
      exact (Prod.ext_iff.mp (hgood_r1.symm.trans h1)).2
    rw [hb'_eq] at hspot_r1
    have hfree_new : ∀ a' : A, bd_out.chipLoc a' ≠ ((bd_up.chipLoc a_chip).1,
        (bd_up.chipLoc a_chip).2) := by
      intro a' ha'
      rw [hout_chip a', ← hspot_r1] at ha'
      exact hne (Prod.ext_iff.mp ((shortSeq f (r + 1)).injective ha')).1.symm
    have hc_old_spot : bd_out.cardLoc c_old =
        ((bd_up.chipLoc a_chip).1, (bd_up.chipLoc a_chip).2) := by
      rw [hout_card, hc_old_up]
    have hd_new : ExactSpadeChain f (r + 1) bd_out (d_old + 1) c_new :=
      ⟨hne, ⟨r, Nat.lt_succ_self r, hsw_new⟩, (bd_up.chipLoc a_chip).2, hag_out, hfree_new,
        c_old, hc_old_spot, hd_old_out⟩
    refine ⟨c_new, hc_new_out, ?_⟩
    by_cases hle : c_new.1 ≤ (bd_out.cardLoc c_new).1
    · exact Or.inl ⟨hle, d_old + 1, Nat.succ_le_succ hd_old_le, hd_new⟩
    · exact Or.inr ⟨d_old, Nat.lt_succ_of_le hd_old_le, not_le.mp hle, hd_new⟩

private lemma chipRoundInv_all {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) :
    ChipRoundInv f r (chipRound f r) := by
  classical
  induction r with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, ?_, fun a_chip ↦ ⟨(0, a_chip), rfl, 0, le_rfl, rfl⟩⟩
    rintro ⟨a_chip, i, _, s, a, hchip, hcard, hlt⟩
    have hca : (0, a_chip) = (s, a) := f.injective (hchip.trans hcard.symm)
    have hs0 : s = 0 := (Prod.ext_iff.mp hca).1.symm
    exact absurd (hs0 ▸ hlt) (Fin.not_lt_zero i)
  | succ r ih =>
    obtain ⟨_, hst0⟩ := chipTrimState_after_shipOut ih
    let bd_out := chipShipOut (chipShapeUp (chipRound f r))
    have hdone : ¬ HasActiveTrim (Nat.iterate chipTrimStep (r + 1) bd_out) := by
      have hst_end := chipTrimState_iterate hst0 (r + 1)
      rw [Nat.sub_self] at hst_end
      exact not_hasActiveTrim_of_state_zero hst_end
    have hex : ∃ m : ℕ, ¬ HasActiveTrim (Nat.iterate chipTrimStep m bd_out) := ⟨r + 1, hdone⟩
    set m₀ := @Nat.find _ (Classical.decPred _) hex
    have hm₀_le : m₀ ≤ r + 1 := @Nat.find_min' _ (Classical.decPred _) hex (r + 1) hdone
    have hm₀_done : ¬ HasActiveTrim (Nat.iterate chipTrimStep m₀ bd_out) :=
      @Nat.find_spec _ (Classical.decPred _) hex
    have hloop : chipRound f (r + 1) = Nat.iterate chipTrimStep m₀ bd_out := by
      change chipTrimLoop bd_out = Nat.iterate chipTrimStep m₀ bd_out
      unfold chipTrimLoop
      rw [dite_eq_left hex]
    have hst_m := chipTrimState_iterate hst0 m₀
    rw [hloop]
    exact ⟨hst_m.1, hst_m.2.1, hm₀_done, chipTrimState_cov hst_m (Nat.sub_le (r + 1) m₀)⟩

/-- `rawChipShipOutFun` is unconditionally injective after every `chipShapeUp (chipRound f r)`. -/
theorem chipShipOut_raw_injective {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) :
    Injective (rawChipShipOutFun (chipShapeUp (chipRound f r))) :=
  (chipTrimState_after_shipOut (chipRoundInv_all f r)).1

/-- After the `(r + 1)`-st `Ship Out` round, `chipTrimStep` reaches `¬ HasActiveTrim` in at most
`r + 1` steps. -/
theorem chipTrim_terminates_le {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) :
    ∃ m ≤ r + 1,
      ¬ HasActiveTrim (Nat.iterate chipTrimStep m (chipShipOut (chipShapeUp (chipRound f r)))) := by
  obtain ⟨_, hst0⟩ := chipTrimState_after_shipOut (chipRoundInv_all f r)
  refine ⟨r + 1, le_rfl, ?_⟩
  have hst_end := chipTrimState_iterate hst0 (r + 1)
  rw [Nat.sub_self] at hst_end
  exact not_hasActiveTrim_of_state_zero hst_end

/-- At the end of every Chipshaping round `r`, no card topped by a chip is above its station. -/
theorem chipRound_no_active_trim {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) :
    ¬ HasActiveTrim (chipRound f r) :=
  (chipRoundInv_all f r).2.2.1

/-- **Exact Equivalence of Chipshaping and Short Division**: for all `r : ℕ` and all `a : A`,
rank `a`'s poker chip at round `r` sits at the exact spot occupied by spade `(0, a)` in Short
Division `shortSeq f r`. -/
theorem chipRound_chipLoc_eq_shortSeq {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (r : ℕ) (a : A) :
    (chipRound f r).chipLoc a = shortSeq f r (0, a) :=
  (chipRoundInv_all f r).1 a

/-- **Cardinal Division via Chipshaping**: for any (possibly infinite) types `A, B`, any `1 ≤ n`,
and any injection `f : Fin n × A ↪ Fin n × B`, Chipshaping yields `Nonempty (A ↪ B)` by pairing
good chips (`∃ r, ((chipRound f r).chipLoc a).1 = 0`) with their racks and trimming the disjoint
spot chains visited by lost chips. -/
theorem chipRound_divide {n : ℕ} {A : Type u} {B : Type v}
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
  · let ChipGoodRanks : Set A := { a | ∃ r, ((chipRound f r).chipLoc a).1 = 0 }
    let ChipGoodRacks : Set B := { b | ∃ r a, (chipRound f r).chipLoc a = (0, b) }
    have hgood_eq : ChipGoodRanks = ShortGoodRanks f := by
      ext a
      simp only [ChipGoodRanks, Set.mem_ofPred_eq, chipRound_chipLoc_eq_shortSeq,
        mem_shortGoodRanks_iff]
    have hracks_eq : ChipGoodRacks = ShortGoodRacks f := by
      ext b
      simp only [ChipGoodRacks, Set.mem_ofPred_eq, chipRound_chipLoc_eq_shortSeq,
        mem_shortGoodRacks_iff]
    let ChipBadRanks : Set A := ChipGoodRanksᶜ
    have hbad_eq : ChipBadRanks = ShortBadRanks f := congrArg Compl.compl hgood_eq
    have hsw : Set.Swallows ↥ChipBadRanks ↥ChipGoodRacks := by
      rw [hbad_eq, hracks_eq]
      exact shortBadRanks_swallows_of_trimming f
    obtain ⟨f_sw⟩ := hsw
    have hgood_equiv : ↥ChipGoodRanks ≃ ↥ChipGoodRacks := by
      rw [hgood_eq, hracks_eq]
      exact shortGoodEquiv f
    let eA : A ≃ ↥ChipBadRanks ⊕ ↥ChipGoodRanks :=
      (Equiv.Set.sumCompl ChipGoodRanks).symm.trans
        (Equiv.sumComm ↥ChipGoodRanks ↥ChipBadRanks)
    let step1 : A ↪ ↥ChipBadRanks ⊕ ↥ChipGoodRacks :=
      eA.toEmbedding.trans
        (Embedding.sumMap (Embedding.refl ↥ChipBadRanks) hgood_equiv.toEmbedding)
    exact ⟨step1.trans (f_sw.trans (Embedding.subtype (· ∈ ChipGoodRacks)))⟩

end EquivalenceAndTermination

/-! ### 3. Computable Bridges, Sharpness Witnesses, and Single-Trim Variant -/

section SharpnessAndSingleTrim

/-- Computable bridge for `chipShapeUp` on finite boards. -/
theorem chipShapeUp_eq_of_spec {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (σ : Equiv.Perm (Fin (n + 1) × B))
    (hσ : ∀ b : B,
      (HasChipAt bd 0 b → ∀ i, σ (i, b) = (i, b)) ∧
      ((∀ j, ¬ HasChipAt bd j b) → ∀ i, σ (i, b) = (i, b)) ∧
      (∀ j₀ : Fin (n + 1), ¬ HasChipAt bd 0 b → HasChipAt bd j₀ b →
        (∀ k : Fin (n + 1), ¬ (k < j₀ ∧ HasChipAt bd k b)) →
        ∀ i, σ (i, b) = (Equiv.swap 0 j₀ i, b))) :
    chipShapeUp bd =
      ⟨bd.cardLoc.trans σ.toEmbedding, bd.chipLoc.trans σ.toEmbedding⟩ := by
  have hfun : ∀ p : Fin (n + 1) × B, chipShapeUpSpotFun bd p = σ p := by
    rintro ⟨i, b⟩
    unfold chipShapeUpSpotFun
    dsimp only
    by_cases h0 : HasChipAt bd 0 b
    · rw [dite_eq_right (fun h ↦ h.1 h0), (hσ b).1 h0 i]
    · by_cases hex : ∃ j : Fin (n + 1), HasChipAt bd j b
      · rw [dite_eq_left ⟨h0, hex⟩]
        set j₀ := leftmostChip bd b hex
        have hj₀ : HasChipAt bd j₀ b := leftmostChip_spec bd b hex
        have hmin : ∀ k : Fin (n + 1), ¬ (k < j₀ ∧ HasChipAt bd k b) := by
          intro k ⟨hk, hck⟩
          have hspec := (leftmostChip_eq_iff bd b hex j₀.val).mp rfl
          exact hspec.2 k.val hk ⟨k.isLt, hck⟩
        rw [(hσ b).2.2 j₀ h0 hj₀ hmin i]
      · rw [dite_eq_right (fun h ↦ hex h.2), (hσ b).2.1 (fun j hj ↦ hex ⟨j, hj⟩) i]
  exact ChipBoard.ext (Embedding.ext fun c ↦ hfun (bd.cardLoc c))
    (Embedding.ext fun c ↦ hfun (bd.chipLoc c))

/-- Computable bridge for `chipShipOut` on finite boards. -/
theorem chipShipOut_eq_of_spec {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (g : A → Fin (n + 1) × B) (hg : Injective g)
    (hspec : ∀ a_chip : A,
      ((bd.chipLoc a_chip).1 = 0 → g a_chip = bd.chipLoc a_chip) ∧
      ((¬ HasChipAt bd 0 (bd.chipLoc a_chip).2) → g a_chip = bd.chipLoc a_chip) ∧
      (∀ a_good : A, (bd.chipLoc a_chip).1 ≠ 0 →
        bd.chipLoc a_good = (0, (bd.chipLoc a_chip).2) →
        g a_chip = bd.cardLoc ((bd.chipLoc a_chip).1, a_good))) :
    chipShipOut bd = ⟨bd.cardLoc, ⟨g, hg⟩⟩ := by
  classical
  have hraw : rawChipShipOutFun bd = g := by
    funext a_chip
    unfold rawChipShipOutFun
    change (if h : (bd.chipLoc a_chip).1 ≠ 0 ∧ HasChipAt bd 0 (bd.chipLoc a_chip).2 then
        bd.cardLoc ((bd.chipLoc a_chip).1, Classical.choose h.2)
      else bd.chipLoc a_chip) = g a_chip
    by_cases h1 : (bd.chipLoc a_chip).1 = 0
    · rw [dite_eq_right (fun h ↦ h.1 h1), (hspec a_chip).1 h1]
    · by_cases h2 : HasChipAt bd 0 (bd.chipLoc a_chip).2
      · rw [dite_eq_left ⟨h1, h2⟩]
        exact ((hspec a_chip).2.2 (Classical.choose h2) h1 (Classical.choose_spec h2)).symm
      · rw [dite_eq_right (fun h ↦ h2 h.2), (hspec a_chip).2.1 h2]
  have hinj : Injective (rawChipShipOutFun bd) := hraw ▸ hg
  unfold chipShipOut
  change (if hinj' : Injective (rawChipShipOutFun bd) then
      ⟨bd.cardLoc, ⟨rawChipShipOutFun bd, hinj'⟩⟩ else bd) = ⟨bd.cardLoc, ⟨g, hg⟩⟩
  rw [dite_eq_left hinj]
  exact ChipBoard.ext rfl (Embedding.ext fun c ↦ congrFun hraw c)

/-- When `(q₁, q₂)` is the unique active trim pair on `bd`, `chipTrimStep bd` swaps `q₁` and
`q₂`. -/
theorem chipTrimStep_eq_swap {n : ℕ} {A : Type u} {B : Type v} [DecidableEq B]
    (bd : ChipBoard n A B) (q₁ q₂ : Fin (n + 1) × B)
    (htrim : TrimTargetSpec bd q₁.1 q₁.2 q₂.1 q₂.2)
    (huniq : ∀ (a_chip : A) (i : Fin (n + 1)) (b : B) (s : Fin (n + 1)) (a : A),
      bd.chipLoc a_chip = (i, b) → bd.cardLoc (s, a) = (i, b) → i < s → (i, b) = q₁) :
    chipTrimStep bd =
      ⟨bd.cardLoc.trans (Equiv.swap q₁ q₂).toEmbedding, bd.chipLoc⟩ := by
  classical
  have hclean : CleanTrimPair bd q₁ q₂ := by
    refine ⟨htrim, fun q' hq' ↦ ?_, fun q' hq' ↦ ?_⟩
    · rcases hq' with ⟨a_chip, a, hchip, hcard, hlt, _⟩
      have heq : q₂ = q₁ := huniq a_chip q₂.1 q₂.2 q'.1 a hchip hcard hlt
      exact trimTargetSpec_irrefl bd q₁ (heq ▸ htrim)
    · rcases hq' with ⟨a_chip, a, hchip, hcard, hlt, _⟩
      have heq : q' = q₁ := huniq a_chip q'.1 q'.2 q₁.1 a hchip hcard hlt
      rw [heq] at hlt
      exact lt_irrefl q₁.1 hlt
  have hclean_uniq : ∀ p₁ p₂ : Fin (n + 1) × B, CleanTrimPair bd p₁ p₂ →
      (p₁ = q₁ ∧ p₂ = q₂) ∨ (p₁ = q₂ ∧ p₂ = q₁) := by
    rintro p₁ p₂ ⟨⟨a_chip, a, hchip, hcard, hlt, hb⟩, _⟩
    have hp1 : p₁ = q₁ := huniq a_chip p₁.1 p₁.2 p₂.1 a hchip hcard hlt
    subst hp1
    exact Or.inl ⟨rfl, trimTargetSpec_right_unique ⟨a_chip, a, hchip, hcard, hlt, hb⟩ htrim⟩
  refine ChipBoard.ext (Embedding.ext fun c ↦ ?_) rfl
  change chipTrimSpotPerm bd (bd.cardLoc c) = Equiv.swap q₁ q₂ (bd.cardLoc c)
  by_cases hp1 : bd.cardLoc c = q₁
  · rw [hp1, (chipTrimSpotPerm_apply_clean hclean).1, Equiv.swap_apply_left]
  · by_cases hp2 : bd.cardLoc c = q₂
    · rw [hp2, (chipTrimSpotPerm_apply_clean hclean).2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2]
      change chipTrimSpotFun bd (bd.cardLoc c) = bd.cardLoc c
      unfold chipTrimSpotFun
      have hn1 : ¬ ∃ r₂, CleanTrimPair bd (bd.cardLoc c) r₂ := by
        rintro ⟨r₂, hr⟩
        rcases hclean_uniq (bd.cardLoc c) r₂ hr with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hp1 rfl
        · exact hp2 rfl
      have hn2 : ¬ ∃ r₁, CleanTrimPair bd r₁ (bd.cardLoc c) := by
        rintro ⟨r₁, hr⟩
        rcases hclean_uniq r₁ (bd.cardLoc c) hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hp2 rfl
        · exact hp1 rfl
      rw [dite_eq_right hn1, dite_eq_right hn2]

/-- Bridge for `chipTrimLoop` when `¬ HasActiveTrim bd`. -/
theorem chipTrimLoop_eq_of_not_active {n : ℕ} {A : Type u} {B : Type v}
    (bd : ChipBoard n A B) (hnot : ¬ HasActiveTrim bd) :
    chipTrimLoop bd = bd := by
  classical
  have hex : ∃ m : ℕ, ¬ HasActiveTrim (Nat.iterate chipTrimStep m bd) := ⟨0, hnot⟩
  unfold chipTrimLoop
  change (if h : ∃ m : ℕ, ¬ HasActiveTrim (Nat.iterate chipTrimStep m bd) then
      Nat.iterate chipTrimStep (@Nat.find _ (Classical.decPred _) h) bd else bd) = bd
  rw [dite_eq_left hex]
  have hzero : @Nat.find _ (Classical.decPred _) hex = 0 :=
    (@Nat.find_eq_zero _ (Classical.decPred _) hex).mpr hnot
  rw [hzero]
  rfl

/-- Explicit 3-cycle `(0, 2) ↦ (1, 1) ↦ (2, 1) ↦ (0, 2)` on `Fin 3 × Fin 3` witnessing sharp
2-step `Trim` in Round 2 (`r = 1`, `r + 1 = 2`). -/
def twoStepRoundPerm : Equiv.Perm (Fin 3 × Fin 3) :=
  Equiv.swap ((0 : Fin 3), (2 : Fin 3)) ((1 : Fin 3), (1 : Fin 3)) *
  Equiv.swap ((1 : Fin 3), (1 : Fin 3)) ((2 : Fin 3), (1 : Fin 3))

private def twoStepG1 : Fin 3 → Fin 3 × Fin 3 := fun a ↦
  if a = 2 then (2, 1) else (0, a)
private theorem twoStepG1_inj : Injective twoStepG1 := by decide

private def twoStepG2 : Fin 3 → Fin 3 × Fin 3 := fun a ↦ (0, a)
private theorem twoStepG2_inj : Injective twoStepG2 := by decide

/-- Sharpness of `chipTrim_terminates_le` at Round 2 (`r = 1`): on `twoStepRoundPerm`, Round 1
needs `0` trims, while after Round 2 `Ship Out` (`bd_out`), both `m = 0` and `m = 1` still have
active trims (`HasActiveTrim`) before quiescence at `m = 2 = r + 1`. -/
theorem chipTrim_two_step_round_example :
    let f := twoStepRoundPerm.toEmbedding
    let bd_out := chipShipOut (chipShapeUp (chipRound f 1))
    HasActiveTrim bd_out ∧
    HasActiveTrim (chipTrimStep bd_out) ∧
    ¬ HasActiveTrim (Nat.iterate chipTrimStep 2 bd_out) := by
  let f : Fin 3 × Fin 3 ↪ Fin 3 × Fin 3 := twoStepRoundPerm.toEmbedding
  let bd0 : ChipBoard 2 (Fin 3) (Fin 3) := initChipBoard f
  have h1_up : chipShapeUp bd0 = bd0 := by
    have h := chipShapeUp_eq_of_spec bd0 (Equiv.refl (Fin 3 × Fin 3)) (by decide)
    simpa using h
  let bd1 : ChipBoard 2 (Fin 3) (Fin 3) := ⟨bd0.cardLoc, ⟨twoStepG1, twoStepG1_inj⟩⟩
  have h1 : chipRound f 1 = bd1 := by
    change chipTrimLoop (chipShipOut (chipShapeUp bd0)) = bd1
    rw [h1_up, chipShipOut_eq_of_spec bd0 twoStepG1 twoStepG1_inj (by decide)]
    exact chipTrimLoop_eq_of_not_active bd1 (by decide)
  have h2_up : chipShapeUp bd1 = bd1 := by
    have h := chipShapeUp_eq_of_spec bd1 (Equiv.refl (Fin 3 × Fin 3)) (by decide)
    simpa using h
  let s0 : ChipBoard 2 (Fin 3) (Fin 3) := ⟨bd1.cardLoc, ⟨twoStepG2, twoStepG2_inj⟩⟩
  have h2_out : chipShipOut (chipShapeUp (chipRound f 1)) = s0 := by
    rw [h1, h2_up]
    exact chipShipOut_eq_of_spec bd1 twoStepG2 twoStepG2_inj (by decide)
  let t1 : Equiv.Perm (Fin 3 × Fin 3) :=
    Equiv.swap ((0 : Fin 3), (2 : Fin 3)) ((2 : Fin 3), (1 : Fin 3))
  let t2 : Equiv.Perm (Fin 3 × Fin 3) :=
    Equiv.swap ((0 : Fin 3), (2 : Fin 3)) ((1 : Fin 3), (1 : Fin 3))
  let s1 : ChipBoard 2 (Fin 3) (Fin 3) := ⟨s0.cardLoc.trans t1.toEmbedding, s0.chipLoc⟩
  let s2 : ChipBoard 2 (Fin 3) (Fin 3) := ⟨s1.cardLoc.trans t2.toEmbedding, s1.chipLoc⟩
  have hs1 : chipTrimStep s0 = s1 :=
    chipTrimStep_eq_swap s0 ((0 : Fin 3), (2 : Fin 3)) ((2 : Fin 3), (1 : Fin 3))
      (by decide) (by decide)
  have hs2 : chipTrimStep s1 = s2 :=
    chipTrimStep_eq_swap s1 ((0 : Fin 3), (2 : Fin 3)) ((1 : Fin 3), (1 : Fin 3))
      (by decide) (by decide)
  dsimp only
  rw [h2_out]
  refine ⟨by decide, ?_, ?_⟩
  · rw [hs1]
    decide
  · change ¬ HasActiveTrim (chipTrimStep (chipTrimStep s0))
    rw [hs1, hs2]
    decide

/-- Explicit 5-cycle `(0, 2) ↦ (2, 1) ↦ (3, 1) ↦ (1, 3) ↦ (2, 2) ↦ (0, 2)` on `Fin 4 × Fin 4`
exhibiting card stranding under `singleTrimChipRound`. -/
def singleTrimStrandPerm : Equiv.Perm (Fin 4 × Fin 4) :=
  Equiv.swap ((0 : Fin 4), (2 : Fin 4)) ((2 : Fin 4), (1 : Fin 4)) *
  Equiv.swap ((2 : Fin 4), (1 : Fin 4)) ((3 : Fin 4), (1 : Fin 4)) *
  Equiv.swap ((3 : Fin 4), (1 : Fin 4)) ((1 : Fin 4), (3 : Fin 4)) *
  Equiv.swap ((1 : Fin 4), (3 : Fin 4)) ((2 : Fin 4), (2 : Fin 4))

private def strandG1 : Fin 4 → Fin 4 × Fin 4 := fun a ↦
  if a = 2 then (3, 1) else (0, a)
private theorem strandG1_inj : Injective strandG1 := by decide

private def strandG2 : Fin 4 → Fin 4 × Fin 4 := fun a ↦
  if a = 2 then (1, 3) else (0, a)
private theorem strandG2_inj : Injective strandG2 := by decide

private def strandG3 : Fin 4 → Fin 4 × Fin 4 := fun a ↦
  if a = 2 then (2, 2) else (0, a)
private theorem strandG3_inj : Injective strandG3 := by decide

/-- Performing only a single `Trim` step per round (`singleTrimChipRound`) allows a bad chip to
ship out before its second trim completes, leaving card `(2, 1)` stranded at spot `(1, 3)`
strictly to the left of its suit (`1 < 2`) with no chip remaining on `(1, 3)` at Round 3. -/
theorem singleTrim_strands_card_example :
    let bd3 := singleTrimChipRound singleTrimStrandPerm.toEmbedding 3
    bd3.cardLoc ((2 : Fin 4), (1 : Fin 4)) = ((1 : Fin 4), (3 : Fin 4)) ∧
    (1 : Fin 4) < (2 : Fin 4) ∧
    ¬ HasChipAt bd3 1 3 := by
  let f : Fin 4 × Fin 4 ↪ Fin 4 × Fin 4 := singleTrimStrandPerm.toEmbedding
  let bd0 : ChipBoard 3 (Fin 4) (Fin 4) := initChipBoard f
  have h1_up : chipShapeUp bd0 = bd0 := by
    have h := chipShapeUp_eq_of_spec bd0 (Equiv.refl (Fin 4 × Fin 4)) (by decide)
    simpa using h
  let bd1 : ChipBoard 3 (Fin 4) (Fin 4) := ⟨bd0.cardLoc, ⟨strandG1, strandG1_inj⟩⟩
  have h1 : singleTrimChipRound f 1 = bd1 := by
    change chipTrimStep (chipShipOut (chipShapeUp bd0)) = bd1
    rw [h1_up, chipShipOut_eq_of_spec bd0 strandG1 strandG1_inj (by decide)]
    exact chipTrimStep_eq_self bd1 (by decide)
  have h2_up : chipShapeUp bd1 = bd1 := by
    have h := chipShapeUp_eq_of_spec bd1 (Equiv.refl (Fin 4 × Fin 4)) (by decide)
    simpa using h
  let bd2_out : ChipBoard 3 (Fin 4) (Fin 4) := ⟨bd1.cardLoc, ⟨strandG2, strandG2_inj⟩⟩
  let t_sw : Equiv.Perm (Fin 4 × Fin 4) :=
    Equiv.swap ((1 : Fin 4), (3 : Fin 4)) ((3 : Fin 4), (1 : Fin 4))
  let bd2 : ChipBoard 3 (Fin 4) (Fin 4) := ⟨bd2_out.cardLoc.trans t_sw.toEmbedding, bd2_out.chipLoc⟩
  have h2 : singleTrimChipRound f 2 = bd2 := by
    change chipTrimStep (chipShipOut (chipShapeUp (singleTrimChipRound f 1))) = bd2
    rw [h1, h2_up, chipShipOut_eq_of_spec bd1 strandG2 strandG2_inj (by decide)]
    exact chipTrimStep_eq_swap bd2_out ((1 : Fin 4), (3 : Fin 4)) ((3 : Fin 4), (1 : Fin 4))
      (by decide) (by decide)
  have h3_up : chipShapeUp bd2 = bd2 := by
    have h := chipShapeUp_eq_of_spec bd2 (Equiv.refl (Fin 4 × Fin 4)) (by decide)
    simpa using h
  let bd3_out : ChipBoard 3 (Fin 4) (Fin 4) := ⟨bd2.cardLoc, ⟨strandG3, strandG3_inj⟩⟩
  have h3 : singleTrimChipRound f 3 = bd3_out := by
    change chipTrimStep (chipShipOut (chipShapeUp (singleTrimChipRound f 2))) = bd3_out
    rw [h2, h3_up, chipShipOut_eq_of_spec bd2 strandG3 strandG3_inj (by decide)]
    exact chipTrimStep_eq_self bd3_out (by decide)
  dsimp only
  rw [h3]
  decide

end SharpnessAndSingleTrim

end Papers.arxiv_1504_01402
