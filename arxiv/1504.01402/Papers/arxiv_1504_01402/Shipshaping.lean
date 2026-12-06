module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Embedding.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

/-!
# Division by Four: Long Division Synchronous Shipshaping

This module formalizes Sections 1 and 2.3 of Doyle and Qiu's constructive *Shipshaping* algorithm
("Division by four", `arXiv:1504.01402v1`), proved under standard Lean axioms (see also
`Papers.arxiv_1504_01402.ShipshapingTwoAndExamples` for division by two, asynchronous
confluence for $n = 2$, non-confluence for $n = 3$, and the worked $4 \times 10$ card tables):

1. **Long Division Synchronous Shipshaping**: alternating *Shape Up* (`longSpotSwap`, `longShapeUp`)
   and *Ship Out* (`longCardSwap`, `longShipOut`) rounds on maps
   `Fin (n + 1) × A → Fin (n + 1) × B`, together with the leftmost-bad-spade variant
   (`longShipOutLeftmost`, `longSeqLeftmost`).
2. **Stabilization, Suit Reduction, and Division**: pointwise stabilization of `longSeq` and
   `longSeqLeftmost` to embeddings `longLimit` and `longLimitLeftmost` free of bad spades, and
   inductive suit-by-suit reduction (`longReduceStep`) yielding `longDivide` and `longDivideFour`.
3. **Canonicality / Equivariance**: full equivariance of `longSpotSwap`, `longShapeUp`,
   `longCardSwap`, `longShipOut`, `longSeq`, `longLimit`, `longReduceStep`, and `longDivide` under
   arbitrary equivalences of racks `A ≃ A'` and ranks `B ≃ B'`.

## Main declarations

- `LongHasSpadeAt`, `longSpotSwap`, `longShapeUp`, `longCardSwap`, `longShipOut`, `longSeq`,
  `longShipOutLeftmost`, `longSeqLeftmost`
- `longSeq_good_spade_stable`, `longSeq_shipped_spot_stable`, `longSeq_eventually_const`,
  `longLimit`, `longLimit_no_bad_spades`, `longLimitLeftmost`, `longLimitLeftmost_no_bad_spades`
- `longReduceStep`, `longDivide`, `longDivideFour`, `longShapeUp_conj`, `longShipOut_conj`,
  `longSeq_conj`, `longLimit_conj`, `longDivide_conj`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 1 (The gist of it): `LongHasSpadeAt`, `longSpotSwap`, `longShapeUp`,
    `longCardSwap`, `longShipOut`, `longSeq`, `longShipOutLeftmost`, `longSeqLeftmost`,
    `longLimit`, `longLimit_no_bad_spades`, `longReduceStep`, `longDivide`, `longDivideFour`.
  - Section 2.3 (What is needed for the proof?): `longShapeUp_conj`,
    `longShipOut_conj`, `longSeq_conj`, `longLimit_conj`, `longDivide_conj`.
-/

public section

namespace Papers.arxiv_1504_01402

open Function

universe u v u' v'

/-! ### Auxiliary Helpers on `Fin` -/

/-- Computable search for the smallest index `j : Fin m` satisfying `p j = true`. -/
@[expose] def firstFin? : {m : ℕ} → (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, p => if p 0 then some 0 else (firstFin? (fun i : Fin m => p i.succ)).map Fin.succ

theorem firstFin?_eq_some_iff : ∀ {m : ℕ} {p : Fin m → Bool} {j : Fin m},
    firstFin? p = some j ↔ p j = true ∧ ∀ i < j, p i = false
  | 0, _, j => j.elim0
  | m + 1, p, j => by
    unfold firstFin?; by_cases h0 : p 0 = true
    · simp only [h0, ↓reduceIte, Option.some.injEq]
      refine ⟨fun h => h ▸ ⟨h0, fun i hi => absurd hi (Fin.not_lt_zero i)⟩, fun ⟨_, hm⟩ => ?_⟩
      by_contra hj0; exact Bool.false_ne_true (hm 0 (Fin.pos_iff_ne_zero.mpr (Ne.symm hj0)) ▸ h0)
    · have h0f : p 0 = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [h0f]
      · simp only [Fin.succ_inj, exists_eq_right, firstFin?_eq_some_iff]
        refine ⟨fun ⟨hj', hm⟩ => ⟨hj', fun i hi => ?_⟩,
          fun ⟨hj', hm⟩ => ⟨hj', fun i' hi' => hm i'.succ (Fin.succ_lt_succ_iff.mpr hi')⟩⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact h0f
        · exact hm i' (Fin.succ_lt_succ_iff.mp hi)

theorem firstFin?_eq_none_iff :
    ∀ {m : ℕ} {p : Fin m → Bool}, firstFin? p = none ↔ ∀ j : Fin m, p j = false
  | 0, _ => ⟨fun _ j => j.elim0, fun _ => rfl⟩
  | m + 1, p => by
    unfold firstFin?; by_cases h0 : p 0 = true
    · simp only [h0, ↓reduceIte, reduceCtorEq, false_iff, not_forall]; exact ⟨0, by simp [h0]⟩
    · have h0f : p 0 = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff,
        firstFin?_eq_none_iff, Fin.forall_fin_succ, true_and]

/-- Canonical equivalence `Fin 1 × X ≃ X`. -/
@[expose] def finOneEquivSelf (X : Type u) : Fin 1 × X ≃ X where
  toFun p := p.2; invFun x := (0, x)
  left_inv p := Prod.ext (Fin.eq_zero p.1).symm rfl; right_inv _ := rfl

@[simp] theorem finOneEquivSelf_apply {X : Type u} (p : Fin 1 × X) : finOneEquivSelf X p = p.2 :=
  rfl

@[simp] theorem finOneEquivSelf_symm_apply {X : Type u} (x : X) :
    (finOneEquivSelf X).symm x = (0, x) := rfl

/-- Canonical equivalence `Fin 4 × X ≃ Fin 2 × (Fin 2 × X)`. -/
@[expose] def finFourEquivProdTwo (X : Type u) : Fin 4 × X ≃ Fin 2 × (Fin 2 × X) where
  toFun p := (⟨p.1.val / 2, Nat.div_lt_of_lt_mul p.1.isLt⟩,
    (⟨p.1.val % 2, Nat.mod_lt _ (by decide)⟩, p.2))
  invFun q := (⟨2 * q.1.val + q.2.1.val, by omega⟩, q.2.2)
  left_inv p := Prod.ext (Fin.ext (by simp [Nat.div_add_mod])) rfl
  right_inv q := Prod.ext (Fin.ext (by simp; omega)) (Prod.ext (Fin.ext (by simp)) rfl)

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by omega
private theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private theorem swap_comm_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : α) :
    Equiv.swap a b (Equiv.swap c d x) = Equiv.swap c d (Equiv.swap a b x) := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all

/-! ### 1. Long Division Synchronous Shipshaping -/

/-- `LongHasSpadeAt f j r` holds when spot `(j, r)` contains a spade `(0, x)` under `f`. -/
@[expose] def LongHasSpadeAt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (j : Fin (n + 1)) (r : A) : Prop :=
  ∃ x : B, f (j, r) = (0, x)

theorem longHasSpadeAt_def {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (j : Fin (n + 1)) (r : A) :
    LongHasSpadeAt f j r = ∃ x : B, f (j, r) = (0, x) := rfl

@[simp, grind =] theorem longHasSpadeAt_iff_fst_eq_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (j : Fin (n + 1)) (r : A) :
    LongHasSpadeAt f j r ↔ (f (j, r)).1 = 0 :=
  ⟨fun ⟨x, hx⟩ => by rw [hx], fun h => ⟨(f (j, r)).2, Prod.ext h rfl⟩⟩

/-- Decidability of `LongHasSpadeAt f j r`. -/
instance instDecidableLongHasSpadeAt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (j : Fin (n + 1)) (r : A) :
    Decidable (LongHasSpadeAt f j r) :=
  decidable_of_iff ((f (j, r)).1 = 0) (longHasSpadeAt_iff_fst_eq_zero f j r).symm

/-- Leftmost spot index in rack `r` containing a spade under `f`, if any exists. -/
@[expose] def longLeftmostSpadeOpt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (r : A) : Option (Fin (n + 1)) :=
  firstFin? (fun j : Fin (n + 1) => decide ((f (j, r)).1 = 0))

theorem longLeftmostSpadeOpt_eq_some_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (r : A) (j₀ : Fin (n + 1)) :
    longLeftmostSpadeOpt f r = some j₀ ↔
      LongHasSpadeAt f j₀ r ∧ ∀ i < j₀, ¬ LongHasSpadeAt f i r := by
  simp [longLeftmostSpadeOpt, firstFin?_eq_some_iff]

theorem longLeftmostSpadeOpt_eq_none_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (r : A) :
    longLeftmostSpadeOpt f r = none ↔ ∀ j : Fin (n + 1), ¬ LongHasSpadeAt f j r := by
  simp [longLeftmostSpadeOpt, firstFin?_eq_none_iff]

/-- Spot-permutation round (*Shape Up*). -/
@[expose] def longSpotSwap {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) : Fin (n + 1) × A :=
  match longLeftmostSpadeOpt f p.2 with | none => p | some j₀ => (Equiv.swap 0 j₀ p.1, p.2)

theorem longSpotSwap_def {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) :
    longSpotSwap f p = match longLeftmostSpadeOpt f p.2 with
      | none => p | some j₀ => (Equiv.swap 0 j₀ p.1, p.2) := rfl

@[simp] theorem longSpotSwap_snd {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) :
    (longSpotSwap f p).2 = p.2 := by unfold longSpotSwap; cases longLeftmostSpadeOpt f p.2 <;> rfl

theorem longSpotSwap_involutive {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Involutive (longSpotSwap f) := by
  rintro ⟨j, r⟩; unfold longSpotSwap; cases h : longLeftmostSpadeOpt f r with
  | none => simp [h] | some j₀ => simp only [h]; exact Prod.ext (Equiv.swap_apply_self 0 j₀ j) rfl

theorem longSpotSwap_injective {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Injective (longSpotSwap f) :=
  (longSpotSwap_involutive f).injective

theorem longSpotSwap_of_hasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {r : A} (h0 : LongHasSpadeAt f 0 r)
    (j : Fin (n + 1)) : longSpotSwap f (j, r) = (j, r) := by
  have hopt : longLeftmostSpadeOpt f r = some 0 :=
    (longLeftmostSpadeOpt_eq_some_iff f r 0).mpr ⟨h0, fun i hi => absurd hi (Fin.not_lt_zero i)⟩
  simp [longSpotSwap, hopt]

theorem longSpotSwap_of_not_hasSpadeAt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {r : A}
    (hnone : ∀ j : Fin (n + 1), ¬ LongHasSpadeAt f j r) (j : Fin (n + 1)) :
    longSpotSwap f (j, r) = (j, r) := by
  simp [longSpotSwap, (longLeftmostSpadeOpt_eq_none_iff f r).mpr hnone]

theorem longSpotSwap_zero_of_bad {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {r : A}
    (h0 : ¬ LongHasSpadeAt f 0 r) (hex : ∃ j : Fin (n + 1), LongHasSpadeAt f j r) :
    ∃ j₀ : Fin (n + 1), j₀ ≠ 0 ∧ LongHasSpadeAt f j₀ r ∧ (∀ i < j₀, ¬ LongHasSpadeAt f i r) ∧
      longSpotSwap f (0, r) = (j₀, r) ∧ longSpotSwap f (j₀, r) = (0, r) := by
  have hne : longLeftmostSpadeOpt f r ≠ none := fun hn =>
    let ⟨j, hj⟩ := hex; (longLeftmostSpadeOpt_eq_none_iff f r).mp hn j hj
  obtain ⟨j₀, hj₀⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hsp, hmin⟩ := (longLeftmostSpadeOpt_eq_some_iff f r j₀).mp hj₀
  exact ⟨j₀, fun heq => h0 (heq ▸ hsp), hsp, hmin,
    by simp [longSpotSwap, hj₀], by simp [longSpotSwap, hj₀]⟩

/-- *Shape Up* round: precompose `f` with `longSpotSwap f`. -/
@[expose] def longShapeUp {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  f ∘ longSpotSwap f

theorem longShapeUp_def {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : longShapeUp f = f ∘ longSpotSwap f := rfl

@[simp] theorem longShapeUp_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) :
    longShapeUp f p = f (longSpotSwap f p) := rfl

theorem longShapeUp_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) : Injective (longShapeUp f) :=
  hf.comp (longSpotSwap_injective f)

theorem longShapeUp_eq_of_hasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {r : A} (h0 : LongHasSpadeAt f 0 r)
    (j : Fin (n + 1)) : longShapeUp f (j, r) = f (j, r) := by
  rw [longShapeUp_apply, longSpotSwap_of_hasSpadeAt_zero f h0 j]

theorem longShapeUp_hasSpadeAt_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {j : Fin (n + 1)} {r : A}
    (h : LongHasSpadeAt (longShapeUp f) j r) : LongHasSpadeAt (longShapeUp f) 0 r := by
  by_cases h0 : LongHasSpadeAt f 0 r
  · rw [longHasSpadeAt_iff_fst_eq_zero, longShapeUp_eq_of_hasSpadeAt_zero f h0 0]
    exact (longHasSpadeAt_iff_fst_eq_zero f 0 r).mp h0
  · have hex : ∃ i : Fin (n + 1), LongHasSpadeAt f i r := ⟨(longSpotSwap f (j, r)).1, by
      rw [longHasSpadeAt_iff_fst_eq_zero]
      have hpair : ((longSpotSwap f (j, r)).1, r) = longSpotSwap f (j, r) :=
        Prod.ext rfl (longSpotSwap_snd f (j, r)).symm
      rw [hpair]; exact (longHasSpadeAt_iff_fst_eq_zero (longShapeUp f) j r).mp h⟩
    obtain ⟨j₀, _, hsp, _, hsw0, _⟩ := longSpotSwap_zero_of_bad f h0 hex
    rw [longHasSpadeAt_iff_fst_eq_zero, longShapeUp_apply, hsw0]
    exact (longHasSpadeAt_iff_fst_eq_zero f j₀ r).mp hsp

/-- Card-permutation round (*Ship Out*). -/
noncomputable def longCardSwap {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (c : Fin (n + 1) × B) : Fin (n + 1) × B := by
  classical
  exact if hc : c.1 = 0 then
    if hbad : ∃ (j : Fin (n + 1)) (r : A), j ≠ 0 ∧ f (j, r) = (0, c.2) ∧ (f (0, r)).1 = 0 then
      (hbad.choose, (f (0, hbad.choose_spec.choose)).2)
    else c
  else if htgt : ∃ r : A, f (0, r) = (0, c.2) ∧ (f (c.1, r)).1 = 0 then f (c.1, htgt.choose)
  else c

theorem longCardSwap_bad {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {j : Fin (n + 1)} {r : A} (hj : j ≠ 0) {x x_good : B}
    (hbad : f (j, r) = (0, x)) (hgood : f (0, r) = (0, x_good)) :
    longCardSwap f (0, x) = (j, x_good) := by
  classical
  have hex : ∃ (j' : Fin (n + 1)) (r' : A), j' ≠ 0 ∧ f (j', r') = (0, x) ∧ (f (0, r')).1 = 0 :=
    ⟨j, r, hj, hbad, by rw [hgood]⟩
  unfold longCardSwap; simp only [↓reduceDIte, hex]
  have hpair := hf (hex.choose_spec.choose_spec.2.1.trans hbad.symm)
  exact Prod.ext (Prod.ext_iff.mp hpair).1
    ((congrArg (fun r' : A => (f (0, r')).2) (Prod.ext_iff.mp hpair).2).trans
      (Prod.ext_iff.mp hgood).2)

theorem longCardSwap_target {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {j : Fin (n + 1)} {r : A} (hj : j ≠ 0) {x x_good : B}
    (hbad : f (j, r) = (0, x)) (hgood : f (0, r) = (0, x_good)) :
    longCardSwap f (j, x_good) = (0, x) := by
  classical
  have hex : ∃ r' : A, f (0, r') = (0, x_good) ∧ (f (j, r')).1 = 0 := ⟨r, hgood, by rw [hbad]⟩
  unfold longCardSwap; simp only [hj, ↓reduceDIte, hex]
  have hr : hex.choose = r := (Prod.ext_iff.mp (hf (hex.choose_spec.1.trans hgood.symm))).2
  rw [hr, hbad]

theorem longCardSwap_fixed_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {x : B}
    (hnot : ¬ ∃ (j : Fin (n + 1)) (r : A),
      j ≠ 0 ∧ f (j, r) = (0, x) ∧ (f (0, r)).1 = 0) :
    longCardSwap f (0, x) = (0, x) := by
  classical
  unfold longCardSwap; simp only [↓reduceDIte, hnot]

theorem longCardSwap_fixed_ne_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} (hs : s ≠ 0) {x : B}
    (hnot : ¬ ∃ r : A, f (0, r) = (0, x) ∧ (f (s, r)).1 = 0) :
    longCardSwap f (s, x) = (s, x) := by
  classical
  unfold longCardSwap; simp only [hs, ↓reduceDIte, hnot]

theorem longCardSwap_good {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {r : A} {x : B} (hgood : f (0, r) = (0, x)) : longCardSwap f (0, x) = (0, x) :=
  longCardSwap_fixed_zero f fun ⟨_, _, hj, hbad, _⟩ =>
    hj (Prod.ext_iff.mp (hf (hbad.trans hgood.symm))).1

theorem longCardSwap_involutive {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    Involutive (longCardSwap f) := by
  rintro ⟨s, x⟩; by_cases hs : s = 0
  · subst hs
    by_cases hex : ∃ (j : Fin (n + 1)) (r : A), j ≠ 0 ∧ f (j, r) = (0, x) ∧ (f (0, r)).1 = 0
    · obtain ⟨j, r, hj, hbad, h0⟩ := hex
      rw [longCardSwap_bad hf hj hbad (Prod.ext h0 rfl),
        longCardSwap_target hf hj hbad (Prod.ext h0 rfl)]
    · rw [longCardSwap_fixed_zero f hex, longCardSwap_fixed_zero f hex]
  · by_cases hex : ∃ r : A, f (0, r) = (0, x) ∧ (f (s, r)).1 = 0
    · obtain ⟨r, hgood, hbad0⟩ := hex
      rw [longCardSwap_target hf hs (Prod.ext hbad0 rfl) hgood,
        longCardSwap_bad hf hs (Prod.ext hbad0 rfl) hgood]
    · rw [longCardSwap_fixed_ne_zero f hs hex, longCardSwap_fixed_ne_zero f hs hex]

theorem longCardSwap_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    Injective (longCardSwap f) := (longCardSwap_involutive hf).injective

/-- *Ship Out* round: postcompose `f` with `longCardSwap f`. -/
@[expose] noncomputable def longShipOut {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  longCardSwap f ∘ f

theorem longShipOut_def {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : longShipOut f = longCardSwap f ∘ f := rfl

@[simp] theorem longShipOut_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) :
    longShipOut f p = longCardSwap f (f p) := rfl

theorem longShipOut_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) : Injective (longShipOut f) :=
  (longCardSwap_injective hf).comp hf

/-- Synchronous Long Division Shipshaping sequence `longSeq f k`. -/
@[expose] noncomputable def longSeq {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ → Fin (n + 1) × A → Fin (n + 1) × B
  | 0 => f | k + 1 => longShipOut (longShapeUp (longSeq f k))

@[simp] theorem longSeq_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : longSeq f 0 = f := rfl

@[simp] theorem longSeq_succ {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (k : ℕ) :
    longSeq f (k + 1) = longShipOut (longShapeUp (longSeq f k)) := rfl

theorem longSeq_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) (k : ℕ) :
    Injective (longSeq f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact longShipOut_injective (longShapeUp_injective ih)

/-! #### Leftmost-Bad-Spade Ship Out Variant -/

/-- Leftmost bad spade spot index (`j > 0` with `(f (j, r)).1 = 0`) in rack `r`, if any. -/
def longLeftmostBadSpadeOpt {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (r : A) : Option (Fin (n + 1)) :=
  firstFin? (fun j : Fin (n + 1) => decide (j ≠ 0 ∧ (f (j, r)).1 = 0))

theorem longLeftmostBadSpadeOpt_eq_some_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (r : A) (j₀ : Fin (n + 1)) :
    longLeftmostBadSpadeOpt f r = some j₀ ↔
      (j₀ ≠ 0 ∧ LongHasSpadeAt f j₀ r) ∧ ∀ i < j₀, ¬ (i ≠ 0 ∧ LongHasSpadeAt f i r) := by
  simp [longLeftmostBadSpadeOpt, firstFin?_eq_some_iff]

theorem longLeftmostBadSpadeOpt_eq_none_iff {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (r : A) :
    longLeftmostBadSpadeOpt f r = none ↔ ∀ j : Fin (n + 1), j ≠ 0 → ¬ LongHasSpadeAt f j r := by
  simp [longLeftmostBadSpadeOpt, firstFin?_eq_none_iff]

/-- Single-leftmost-bad-spade card swap. -/
noncomputable def longCardSwapLeftmost {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (c : Fin (n + 1) × B) : Fin (n + 1) × B := by
  classical
  exact if hc : c.1 = 0 then
    if hbad : ∃ r : A, ∃ j₀ : Fin (n + 1),
        longLeftmostBadSpadeOpt f r = some j₀ ∧ f (j₀, r) = (0, c.2) ∧ (f (0, r)).1 = 0 then
      (hbad.choose_spec.choose, (f (0, hbad.choose)).2)
    else c
  else if htgt : ∃ r : A, longLeftmostBadSpadeOpt f r = some c.1 ∧ f (0, r) = (0, c.2) then
    f (c.1, htgt.choose)
  else c

theorem longCardSwapLeftmost_bad {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {j₀ : Fin (n + 1)} {r : A} (hopt : longLeftmostBadSpadeOpt f r = some j₀)
    {x x_good : B} (hbad : f (j₀, r) = (0, x)) (hgood : f (0, r) = (0, x_good)) :
    longCardSwapLeftmost f (0, x) = (j₀, x_good) := by
  classical
  have hex : ∃ r' : A, ∃ j' : Fin (n + 1),
      longLeftmostBadSpadeOpt f r' = some j' ∧ f (j', r') = (0, x) ∧ (f (0, r')).1 = 0 :=
    ⟨r, j₀, hopt, hbad, by rw [hgood]⟩
  unfold longCardSwapLeftmost; simp only [↓reduceDIte, hex]
  have hpair := hf (hex.choose_spec.choose_spec.2.1.trans hbad.symm)
  exact Prod.ext (Prod.ext_iff.mp hpair).1
    ((congrArg (fun r' : A => (f (0, r')).2) (Prod.ext_iff.mp hpair).2).trans
      (Prod.ext_iff.mp hgood).2)

theorem longCardSwapLeftmost_target {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {j₀ : Fin (n + 1)} {r : A} (hopt : longLeftmostBadSpadeOpt f r = some j₀)
    {x x_good : B} (hbad : f (j₀, r) = (0, x)) (hgood : f (0, r) = (0, x_good)) :
    longCardSwapLeftmost f (j₀, x_good) = (0, x) := by
  classical
  have hj₀ : j₀ ≠ 0 := ((longLeftmostBadSpadeOpt_eq_some_iff f r j₀).mp hopt).1.1
  have hex : ∃ r' : A, longLeftmostBadSpadeOpt f r' = some j₀ ∧ f (0, r') = (0, x_good) :=
    ⟨r, hopt, hgood⟩
  unfold longCardSwapLeftmost; simp only [hj₀, ↓reduceDIte, hex]
  have hr : hex.choose = r := (Prod.ext_iff.mp (hf (hex.choose_spec.2.trans hgood.symm))).2
  rw [hr, hbad]

theorem longCardSwapLeftmost_fixed_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {x : B}
    (hnot : ¬ ∃ r : A, ∃ j₀ : Fin (n + 1),
      longLeftmostBadSpadeOpt f r = some j₀ ∧ f (j₀, r) = (0, x) ∧ (f (0, r)).1 = 0) :
    longCardSwapLeftmost f (0, x) = (0, x) := by
  classical
  unfold longCardSwapLeftmost; simp only [↓reduceDIte, hnot]

theorem longCardSwapLeftmost_fixed_ne_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} (hs : s ≠ 0) {x : B}
    (hnot : ¬ ∃ r : A, longLeftmostBadSpadeOpt f r = some s ∧ f (0, r) = (0, x)) :
    longCardSwapLeftmost f (s, x) = (s, x) := by
  classical
  unfold longCardSwapLeftmost; simp only [hs, ↓reduceDIte, hnot]

theorem longCardSwapLeftmost_good {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {r : A} {x : B} (hgood : f (0, r) = (0, x)) :
    longCardSwapLeftmost f (0, x) = (0, x) :=
  longCardSwapLeftmost_fixed_zero f fun ⟨_, j₀, hopt, hbad, _⟩ =>
    ((longLeftmostBadSpadeOpt_eq_some_iff f _ j₀).mp hopt).1.1
      (Prod.ext_iff.mp (hf (hbad.trans hgood.symm))).1

theorem longCardSwapLeftmost_involutive {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    Involutive (longCardSwapLeftmost f) := by
  rintro ⟨s, x⟩; by_cases hs : s = 0
  · subst hs
    by_cases hex : ∃ r : A, ∃ j₀ : Fin (n + 1),
        longLeftmostBadSpadeOpt f r = some j₀ ∧ f (j₀, r) = (0, x) ∧ (f (0, r)).1 = 0
    · obtain ⟨r, j₀, hopt, hbad, h0⟩ := hex
      rw [longCardSwapLeftmost_bad hf hopt hbad (Prod.ext h0 rfl),
        longCardSwapLeftmost_target hf hopt hbad (Prod.ext h0 rfl)]
    · rw [longCardSwapLeftmost_fixed_zero f hex, longCardSwapLeftmost_fixed_zero f hex]
  · by_cases hex : ∃ r : A, longLeftmostBadSpadeOpt f r = some s ∧ f (0, r) = (0, x)
    · obtain ⟨r, hopt, hgood⟩ := hex
      have hbad : f (s, r) = (0, (f (s, r)).2) := Prod.ext
        ((longHasSpadeAt_iff_fst_eq_zero f s r).mp
          ((longLeftmostBadSpadeOpt_eq_some_iff f r s).mp hopt).1.2) rfl
      rw [longCardSwapLeftmost_target hf hopt hbad hgood,
        longCardSwapLeftmost_bad hf hopt hbad hgood]
    · rw [longCardSwapLeftmost_fixed_ne_zero f hs hex,
        longCardSwapLeftmost_fixed_ne_zero f hs hex]

/-- Leftmost-bad-spade Ship Out round. -/
@[expose] noncomputable def longShipOutLeftmost {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : Fin (n + 1) × A → Fin (n + 1) × B :=
  longCardSwapLeftmost f ∘ f

@[simp] theorem longShipOutLeftmost_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (p : Fin (n + 1) × A) :
    longShipOutLeftmost f p = longCardSwapLeftmost f (f p) := rfl

theorem longShipOutLeftmost_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    Injective (longShipOutLeftmost f) := (longCardSwapLeftmost_involutive hf).injective.comp hf

/-- Synchronous Shipshaping sequence using `longShipOutLeftmost`. -/
@[expose] noncomputable def longSeqLeftmost {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ → Fin (n + 1) × A → Fin (n + 1) × B
  | 0 => f | k + 1 => longShipOutLeftmost (longShapeUp (longSeqLeftmost f k))

@[simp] theorem longSeqLeftmost_zero {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : longSeqLeftmost f 0 = f := rfl

@[simp] theorem longSeqLeftmost_succ {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (k : ℕ) :
    longSeqLeftmost f (k + 1) = longShipOutLeftmost (longShapeUp (longSeqLeftmost f k)) := rfl

theorem longSeqLeftmost_injective {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) (k : ℕ) :
    Injective (longSeqLeftmost f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact longShipOutLeftmost_injective (longShapeUp_injective ih)

/-! ### 2. Stabilization, Suit Reduction, Division, and Equivariance -/

private theorem eventually_not_of_monotone_fin {N : ℕ} (P : ℕ → Fin N → Prop)
    (hmono : ∀ k j, P k j → P (k + 1) j) (step : ℕ → Prop)
    (hstep : ∀ k, step k → ∃ j : Fin N, ¬ P k j ∧ P (k + 1) j) :
    ∃ K : ℕ, ∀ k ≥ K, ¬ step k := by
  classical
  have hmono_le : ∀ {k m : ℕ}, k ≤ m → ∀ j, P k j → P m j := by
    intro k m hkm j hpk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simpa using hpk
    | succ d ih => exact hmono _ j (ih (Nat.le_add_right k d))
  have hbound : ∀ m k : ℕ, (Finset.univ.filter (fun j : Fin N => ¬ P k j)).card ≤ m →
      ∃ K ≥ k, ∀ t ≥ K, ¬ step t := by
    intro m; induction m with
    | zero =>
      intro k hk; refine ⟨k, le_rfl, fun t ht hst => ?_⟩; obtain ⟨j, hnt, _⟩ := hstep t hst
      have hmem : j ∈ Finset.univ.filter (fun i : Fin N => ¬ P k i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hpk => hnt (hmono_le ht j hpk)⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)] at hmem; exact Finset.notMem_empty j hmem
    | succ m ih =>
      intro k hk; by_cases hall : ∀ t ≥ k, ¬ step t
      · exact ⟨k, le_rfl, hall⟩
      · push Not at hall; obtain ⟨t, hkt, hst⟩ := hall; obtain ⟨j₀, hnt, hpt1⟩ := hstep t hst
        have hsub : Finset.univ.filter (fun i : Fin N => ¬ P (t + 1) i) ⊂
            Finset.univ.filter (fun i : Fin N => ¬ P k i) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
              fun hpk => hnt (hmono_le hkt j₀ hpk)⟩, by simp [hpt1]⟩
          · intro i hi; rw [Finset.mem_filter] at hi ⊢
            exact ⟨Finset.mem_univ i, fun hpk => hi.2 (hmono_le (Nat.le_succ_of_le hkt) i hpk)⟩
        obtain ⟨K, hK1, hK2⟩ := ih (t + 1)
          (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub) hk))
        exact ⟨K, le_trans (Nat.le_succ_of_le hkt) hK1, hK2⟩
  exact ⟨(hbound N 0 (le_trans (Finset.card_filter_le _ _) (by simp))).choose,
    (hbound N 0 (le_trans (Finset.card_filter_le _ _) (by simp))).choose_spec.2⟩

private theorem sync_stabilizes {n : ℕ} {A : Type u} {B : Type v}
    (shipOut : (Fin (n + 1) × A → Fin (n + 1) × B) → Fin (n + 1) × A → Fin (n + 1) × B)
    (hinj : ∀ g : Fin (n + 1) × A → Fin (n + 1) × B, Injective g → Injective (shipOut g))
    (hgood : ∀ g : Fin (n + 1) × A → Fin (n + 1) × B, Injective g →
      ∀ r x, g (0, r) = (0, x) → shipOut g (0, r) = (0, x))
    (hlock : ∀ g : Fin (n + 1) × A → Fin (n + 1) × B, Injective g →
      ∀ j : Fin (n + 1), j ≠ 0 → ∀ r x,
        g (0, r) = (0, x) → g (j, r) = (j, x) → shipOut g (j, r) = (j, x))
    (hship : ∀ g : Fin (n + 1) × A → Fin (n + 1) × B, Injective g →
      ∀ r x, g (0, r) = (0, x) → (∃ j ≠ 0, LongHasSpadeAt g j r) →
        ∃ j ≠ 0, LongHasSpadeAt g j r ∧ shipOut g (j, r) = (j, x))
    (hmove : ∀ g : Fin (n + 1) × A → Fin (n + 1) × B, Injective g →
      ∀ j r, shipOut g (j, r) ≠ g (j, r) →
        LongHasSpadeAt g j r ∨ LongHasSpadeAt (shipOut g) j r)
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    let seq : ℕ → Fin (n + 1) × A → Fin (n + 1) × B :=
      Nat.rec f (fun _ acc => shipOut (longShapeUp acc))
    (∀ k, Injective (seq k)) ∧ (∀ k r x, seq k (0, r) = (0, x) → seq (k + 1) (0, r) = (0, x)) ∧
    (∀ k j, j ≠ 0 → ∀ r x, seq k (0, r) = (0, x) → seq k (j, r) = (j, x) →
      ∀ m ≥ k, seq m (j, r) = (j, x)) ∧
    (∀ j r, ∃ K : ℕ, ∀ k ≥ K, seq k (j, r) = seq K (j, r)) ∧
    (∀ r, ∃ K : ℕ, ∀ k ≥ K, ∀ j ≠ 0, ¬ LongHasSpadeAt (seq k) j r) := by
  intro seq
  have hseq_inj : ∀ k, Injective (seq k) := fun k => by
    induction k with | zero => exact hf | succ k ih => exact hinj _ (longShapeUp_injective ih)
  have hgood_step : ∀ k r x, seq k (0, r) = (0, x) → seq (k + 1) (0, r) = (0, x) := fun k r x hk =>
    hgood _ (longShapeUp_injective (hseq_inj k)) r x
      ((longShapeUp_eq_of_hasSpadeAt_zero (seq k) ⟨x, hk⟩ 0).trans hk)
  have hgood_le : ∀ {k m : ℕ}, k ≤ m → ∀ r x, seq k (0, r) = (0, x) → seq m (0, r) = (0, x) := by
    intro k m hkm r x hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => simpa using hk
    | succ d ih => exact hgood_step _ r x (ih (Nat.le_add_right k d))
  have hlock_le : ∀ k j, j ≠ 0 → ∀ r x,
      seq k (0, r) = (0, x) → seq k (j, r) = (j, x) → ∀ m ≥ k, seq m (j, r) = (j, x) := by
    intro k j hj r x h0 hjx m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with | zero => simpa using hjx | succ d ih =>
      have hle := Nat.le_add_right k d; have h0d := hgood_le hle r x h0
      exact hlock _ (longShapeUp_injective (hseq_inj (k + d))) j hj r x
        ((longShapeUp_eq_of_hasSpadeAt_zero (seq (k + d)) ⟨x, h0d⟩ 0).trans h0d)
        ((longShapeUp_eq_of_hasSpadeAt_zero (seq (k + d)) ⟨x, h0d⟩ j).trans (ih hle))
  have hnobad : ∀ r, ∃ K : ℕ, ∀ k ≥ K, ∀ j ≠ 0, ¬ LongHasSpadeAt (seq k) j r := by
    intro r
    let P : ℕ → Fin (n + 1) → Prop := fun k j =>
      if j = 0 then LongHasSpadeAt (seq k) 0 r
      else ∃ x : B, seq k (0, r) = (0, x) ∧ seq k (j, r) = (j, x)
    have hmono : ∀ k j, P k j → P (k + 1) j := fun k j hpk => by
      by_cases hj : j = 0
      · subst hj; simp only [P, ↓reduceIte] at hpk ⊢
        obtain ⟨x, hx⟩ := hpk; exact ⟨x, hgood_step k r x hx⟩
      · simp only [P, hj, ↓reduceIte] at hpk ⊢; obtain ⟨x, h0, hjx⟩ := hpk
        exact ⟨x, hgood_step k r x h0, hlock_le k j hj r x h0 hjx (k + 1) (Nat.le_succ k)⟩
    have hstep : ∀ k, (∃ j ≠ 0, LongHasSpadeAt (seq k) j r) →
        ∃ j : Fin (n + 1), ¬ P k j ∧ P (k + 1) j := by
      intro k ⟨j, hj, hsp⟩; by_cases h0 : LongHasSpadeAt (seq k) 0 r
      · rcases h0 with ⟨x, hx⟩; have hsp0 : LongHasSpadeAt (seq k) 0 r := ⟨x, hx⟩
        have hup0 : longShapeUp (seq k) (0, r) = (0, x) :=
          (longShapeUp_eq_of_hasSpadeAt_zero (seq k) hsp0 0).trans hx
        have hex_up : ∃ i ≠ 0, LongHasSpadeAt (longShapeUp (seq k)) i r := ⟨j, hj, by
          rw [longHasSpadeAt_iff_fst_eq_zero, longShapeUp_eq_of_hasSpadeAt_zero _ hsp0 j]
          exact (longHasSpadeAt_iff_fst_eq_zero _ j r).mp hsp⟩
        obtain ⟨j₀, hj₀, hsp₀, hj₀x⟩ :=
          hship _ (longShapeUp_injective (hseq_inj k)) r x hup0 hex_up
        refine ⟨j₀, ?_, by simp only [P, hj₀, ↓reduceIte]; exact ⟨x, hgood_step k r x hx, hj₀x⟩⟩
        simp only [P, hj₀, ↓reduceIte]; rintro ⟨_, _, hjy⟩
        have hfst : (seq k (j₀, r)).1 = 0 := by
          rw [← longShapeUp_eq_of_hasSpadeAt_zero (seq k) hsp0 j₀,
            ← longHasSpadeAt_iff_fst_eq_zero]
          exact hsp₀
        rw [hjy] at hfst; exact hj₀ hfst
      · obtain ⟨j₀, _, ⟨x, hx⟩, _, hsw0, _⟩ := longSpotSwap_zero_of_bad (seq k) h0 ⟨j, hsp⟩
        have hup0 : longShapeUp (seq k) (0, r) = (0, x) := by rw [longShapeUp_apply, hsw0, hx]
        refine ⟨0, by simp only [P, ↓reduceIte]; exact h0, ?_⟩; simp only [P, ↓reduceIte]
        exact ⟨x, hgood _ (longShapeUp_injective (hseq_inj k)) r x hup0⟩
    obtain ⟨K, hK⟩ := eventually_not_of_monotone_fin P hmono _ hstep
    exact ⟨K, fun k hk j hj hsp => hK k hk ⟨j, hj, hsp⟩⟩
  refine ⟨hseq_inj, hgood_step, hlock_le, ?_, hnobad⟩
  intro j r; obtain ⟨Kr, hKr⟩ := hnobad r
  have hup_eq : ∀ k ≥ Kr, ∀ i : Fin (n + 1), longShapeUp (seq k) (i, r) = seq k (i, r) := by
    intro k hk i; by_cases h0 : LongHasSpadeAt (seq k) 0 r
    · exact longShapeUp_eq_of_hasSpadeAt_zero (seq k) h0 i
    · rw [longShapeUp_apply, longSpotSwap_of_not_hasSpadeAt (seq k) ?_ i]
      intro i'; if hi' : i' = 0 then exact hi' ▸ h0 else exact hKr k hk i' hi'
  have hstep_eq : ∀ k ≥ Kr, ∀ i : Fin (n + 1),
      (seq k (i, r)).1 ≠ 0 → (seq (k + 1) (i, r)).1 ≠ 0 →
      seq (k + 1) (i, r) = seq k (i, r) := by
    intro k hk i hfk hfk1; by_contra hne
    have hne' : shipOut (longShapeUp (seq k)) (i, r) ≠ longShapeUp (seq k) (i, r) := by
      change seq (k + 1) (i, r) ≠ longShapeUp (seq k) (i, r); rw [hup_eq k hk i]; exact hne
    rcases hmove _ (longShapeUp_injective (hseq_inj k)) i r hne' with hsp | hsp1
    · rw [longHasSpadeAt_iff_fst_eq_zero, hup_eq k hk i] at hsp; exact hfk hsp
    · rw [longHasSpadeAt_iff_fst_eq_zero] at hsp1; exact hfk1 hsp1
  by_cases hj : j = 0
  · subst hj; by_cases hex : ∃ k₁ ≥ Kr, LongHasSpadeAt (seq k₁) 0 r
    · obtain ⟨k₁, _, x, hx⟩ := hex; exact ⟨k₁, fun k hk => (hgood_le hk r x hx).trans hx.symm⟩
    · push Not at hex; refine ⟨Kr, fun k hk => ?_⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with | zero => rfl | succ d ih =>
        have hle := Nat.le_add_right Kr d
        exact (hstep_eq (Kr + d) hle 0
          (fun h => hex (Kr + d) hle ((longHasSpadeAt_iff_fst_eq_zero _ 0 r).mpr h))
          (fun h => hex (Kr + d + 1) (by omega)
            ((longHasSpadeAt_iff_fst_eq_zero _ 0 r).mpr h))).trans (ih hle)
  · refine ⟨Kr, fun k hk => ?_⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with | zero => rfl | succ d ih =>
      have hle := Nat.le_add_right Kr d
      exact (hstep_eq (Kr + d) hle j
        (fun h => hKr (Kr + d) hle j hj ((longHasSpadeAt_iff_fst_eq_zero _ j r).mpr h))
        (fun h => hKr (Kr + d + 1) (by omega) j hj
          ((longHasSpadeAt_iff_fst_eq_zero _ j r).mpr h))).trans (ih hle)

private theorem longShipOut_spec {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    let seq : ℕ → Fin (n + 1) × A → Fin (n + 1) × B :=
      Nat.rec f (fun _ acc => longShipOut (longShapeUp acc))
    (∀ k, Injective (seq k)) ∧ (∀ k r x, seq k (0, r) = (0, x) → seq (k + 1) (0, r) = (0, x)) ∧
    (∀ k j, j ≠ 0 → ∀ r x, seq k (0, r) = (0, x) → seq k (j, r) = (j, x) →
      ∀ m ≥ k, seq m (j, r) = (j, x)) ∧
    (∀ j r, ∃ K : ℕ, ∀ k ≥ K, seq k (j, r) = seq K (j, r)) ∧
    (∀ r, ∃ K : ℕ, ∀ k ≥ K, ∀ j ≠ 0, ¬ LongHasSpadeAt (seq k) j r) := by
  refine sync_stabilizes longShipOut (fun _ hg => longShipOut_injective hg)
    (fun g hg r x h0 => by rw [longShipOut_apply, h0, longCardSwap_good hg h0]) ?_ ?_ ?_ hf
  · intro g hg j hj r x h0 hjx; rw [longShipOut_apply, hjx]; apply longCardSwap_fixed_ne_zero g hj
    rintro ⟨r', h0', hj'⟩; have hr : r' = r := (Prod.ext_iff.mp (hg (h0'.trans h0.symm))).2
    rw [hr, hjx] at hj'; exact hj hj'
  · rintro g hg r x h0 ⟨j, hj, y, hy⟩
    exact ⟨j, hj, ⟨y, hy⟩, by rw [longShipOut_apply, hy, longCardSwap_bad hg hj hy h0]⟩
  · intro g hg j r hne; by_cases hsp : LongHasSpadeAt g j r
    · exact Or.inl hsp
    · right
      have h1 : (g (j, r)).1 ≠ 0 := fun hz => hsp ((longHasSpadeAt_iff_fst_eq_zero g j r).mpr hz)
      have hgj : g (j, r) = ((g (j, r)).1, (g (j, r)).2) := Prod.ext rfl rfl
      by_cases hex : ∃ r' : A, g (0, r') = (0, (g (j, r)).2) ∧ (g ((g (j, r)).1, r')).1 = 0
      · obtain ⟨r', h0', hbad0⟩ := hex
        rw [longHasSpadeAt_iff_fst_eq_zero, longShipOut_apply, hgj,
          longCardSwap_target hg h1 (Prod.ext hbad0 rfl) h0']
      · exact absurd (by rw [longShipOut_apply, hgj,
          longCardSwap_fixed_ne_zero g h1 hex, ← hgj]) hne

private theorem longSeq_eq_rec {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (k : ℕ) :
    longSeq f k = Nat.rec f (fun _ acc => longShipOut (longShapeUp acc)) k := by
  induction k with | zero => rfl | succ k ih => simp [longSeq_succ, ih]

private theorem longSeqLeftmost_eq_rec {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A → Fin (n + 1) × B) (k : ℕ) :
    longSeqLeftmost f k = Nat.rec f (fun _ acc => longShipOutLeftmost (longShapeUp acc)) k := by
  induction k with | zero => rfl | succ k ih => simp [longSeqLeftmost_succ, ih]

theorem longSeq_good_spade_stable {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {k : ℕ} {r : A} {x : B} (hk : longSeq f k (0, r) = (0, x)) :
    longSeq f (k + 1) (0, r) = (0, x) := by
  simpa [longSeq_eq_rec] using (longShipOut_spec hf).2.1 k r x (by simpa [longSeq_eq_rec] using hk)

theorem longSeq_shipped_spot_stable {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {k : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0) {r : A} {x_bad x_good : B}
    (hgood : longShapeUp (longSeq f k) (0, r) = (0, x_good))
    (hbad : longShapeUp (longSeq f k) (j, r) = (0, x_bad)) :
    ∀ m ≥ k + 1, longSeq f m (j, r) = (j, x_good) := by
  have hginj := longShapeUp_injective (longSeq_injective hf k)
  have hk1_0 : longSeq f (k + 1) (0, r) = (0, x_good) := by
    rw [longSeq_succ, longShipOut_apply, hgood, longCardSwap_good hginj hgood]
  have hk1_j : longSeq f (k + 1) (j, r) = (j, x_good) := by
    rw [longSeq_succ, longShipOut_apply, hbad, longCardSwap_bad hginj hj hbad hgood]
  intro m hm; simpa [longSeq_eq_rec] using (longShipOut_spec hf).2.2.1 (k + 1) j hj r x_good
    (by simpa [longSeq_eq_rec] using hk1_0) (by simpa [longSeq_eq_rec] using hk1_j) m hm

theorem longSeq_eventually_const {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    ∀ (j : Fin (n + 1)) (r : A), ∃ K : ℕ, ∀ k ≥ K, longSeq f k (j, r) = longSeq f K (j, r) := by
  simpa [longSeq_eq_rec] using (longShipOut_spec hf).2.2.2.1

private theorem longShipOutLeftmost_spec {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    let seq : ℕ → Fin (n + 1) × A → Fin (n + 1) × B :=
      Nat.rec f (fun _ acc => longShipOutLeftmost (longShapeUp acc))
    (∀ j r, ∃ K : ℕ, ∀ k ≥ K, seq k (j, r) = seq K (j, r)) ∧
    (∀ r, ∃ K : ℕ, ∀ k ≥ K, ∀ j ≠ 0, ¬ LongHasSpadeAt (seq k) j r) := by
  have h := sync_stabilizes longShipOutLeftmost (fun _ hg => longShipOutLeftmost_injective hg)
    (fun g hg r x h0 => by rw [longShipOutLeftmost_apply, h0, longCardSwapLeftmost_good hg h0])
    ?_ ?_ ?_ hf
  · exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · intro g hg j hj r x h0 hjx; rw [longShipOutLeftmost_apply, hjx]
    apply longCardSwapLeftmost_fixed_ne_zero g hj
    rintro ⟨r', hopt, h0'⟩; have hr : r' = r := (Prod.ext_iff.mp (hg (h0'.trans h0.symm))).2
    have hsp := ((longLeftmostBadSpadeOpt_eq_some_iff g r' j).mp hopt).1.2
    rw [hr, longHasSpadeAt_iff_fst_eq_zero, hjx] at hsp; exact hj hsp
  · rintro g hg r x h0 ⟨j, hj, hsp⟩
    obtain ⟨j₀, hj₀⟩ := Option.ne_none_iff_exists'.mp
      (fun hn => (longLeftmostBadSpadeOpt_eq_none_iff g r).mp hn j hj hsp)
    obtain ⟨⟨hj₀0, y, hy⟩, _⟩ := (longLeftmostBadSpadeOpt_eq_some_iff g r j₀).mp hj₀
    exact ⟨j₀, hj₀0, ⟨y, hy⟩,
      by rw [longShipOutLeftmost_apply, hy, longCardSwapLeftmost_bad hg hj₀ hy h0]⟩
  · intro g hg j r hne; by_cases hsp : LongHasSpadeAt g j r
    · exact Or.inl hsp
    · right
      have h1 : (g (j, r)).1 ≠ 0 := fun hz => hsp ((longHasSpadeAt_iff_fst_eq_zero g j r).mpr hz)
      have hgj : g (j, r) = ((g (j, r)).1, (g (j, r)).2) := Prod.ext rfl rfl
      by_cases hex : ∃ r' : A,
          longLeftmostBadSpadeOpt g r' = some (g (j, r)).1 ∧ g (0, r') = (0, (g (j, r)).2)
      · obtain ⟨r', hopt, h0'⟩ := hex
        have hsp' := ((longLeftmostBadSpadeOpt_eq_some_iff g r' (g (j, r)).1).mp hopt).1.2
        rw [longHasSpadeAt_iff_fst_eq_zero, longShipOutLeftmost_apply, hgj,
          longCardSwapLeftmost_target hg hopt
            (Prod.ext ((longHasSpadeAt_iff_fst_eq_zero g _ r').mp hsp') rfl) h0']
      · exact absurd (by rw [longShipOutLeftmost_apply, hgj,
          longCardSwapLeftmost_fixed_ne_zero g h1 hex, ← hgj]) hne

theorem longSeqLeftmost_eventually_const {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    ∀ (j : Fin (n + 1)) (r : A),
      ∃ K : ℕ, ∀ k ≥ K, longSeqLeftmost f k (j, r) = longSeqLeftmost f K (j, r) := by
  simpa [longSeqLeftmost_eq_rec] using (longShipOutLeftmost_spec hf).1

/-- Limiting embedding of synchronous Long Division Shipshaping. -/
@[expose] noncomputable def longLimit {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : Fin (n + 1) × A ↪ Fin (n + 1) × B where
  toFun p := longSeq f (Classical.choose (longSeq_eventually_const f.injective p.1 p.2)) p
  inj' := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq; dsimp only at heq
    set K := max (Classical.choose (longSeq_eventually_const f.injective j₁ r₁))
      (Classical.choose (longSeq_eventually_const f.injective j₂ r₂))
    exact longSeq_injective f.injective K ((Classical.choose_spec
      (longSeq_eventually_const f.injective j₁ r₁) K (le_max_left _ _)).trans (heq.trans
        (Classical.choose_spec (longSeq_eventually_const f.injective j₂ r₂) K
          (le_max_right _ _)).symm))

theorem longLimit_eq_of_le {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {j : Fin (n + 1)} {r : A} {K : ℕ}
    (hK : ∀ k ≥ K, longSeq f k (j, r) = longSeq f K (j, r)) :
    longLimit f (j, r) = longSeq f K (j, r) := by
  set K₀ := Classical.choose (longSeq_eventually_const f.injective j r)
  exact (Classical.choose_spec (longSeq_eventually_const f.injective j r)
    (max K₀ K) (le_max_left _ _)).symm.trans (hK (max K₀ K) (le_max_right _ _))

theorem longLimit_no_bad_spades {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {j : Fin (n + 1)} {r : A} (hj : j ≠ 0) :
    (longLimit f (j, r)).1 ≠ 0 := by
  obtain ⟨Kr, hKr⟩ := (longShipOut_spec f.injective).2.2.2.2 r
  obtain ⟨K, hK⟩ := longSeq_eventually_const f.injective j r; set M := max Kr K
  rw [longLimit_eq_of_le f fun k hk =>
    (hK k (le_trans (le_max_right _ _) hk)).trans (hK M (le_max_right _ _)).symm]
  intro h0; exact hKr M (le_max_left _ _) j hj
    ((longHasSpadeAt_iff_fst_eq_zero _ j r).mpr (by simpa [longSeq_eq_rec] using h0))

/-- Limiting embedding of leftmost-bad-spade Long Division Shipshaping. -/
noncomputable def longLimitLeftmost {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : Fin (n + 1) × A ↪ Fin (n + 1) × B where
  toFun p :=
    longSeqLeftmost f (Classical.choose (longSeqLeftmost_eventually_const f.injective p.1 p.2)) p
  inj' := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq; dsimp only at heq
    set K := max (Classical.choose (longSeqLeftmost_eventually_const f.injective j₁ r₁))
      (Classical.choose (longSeqLeftmost_eventually_const f.injective j₂ r₂))
    exact longSeqLeftmost_injective f.injective K ((Classical.choose_spec
      (longSeqLeftmost_eventually_const f.injective j₁ r₁) K (le_max_left _ _)).trans
        (heq.trans (Classical.choose_spec (longSeqLeftmost_eventually_const f.injective j₂ r₂) K
          (le_max_right _ _)).symm))

theorem longLimitLeftmost_eq_of_le {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {j : Fin (n + 1)} {r : A} {K : ℕ}
    (hK : ∀ k ≥ K, longSeqLeftmost f k (j, r) = longSeqLeftmost f K (j, r)) :
    longLimitLeftmost f (j, r) = longSeqLeftmost f K (j, r) := by
  set K₀ := Classical.choose (longSeqLeftmost_eventually_const f.injective j r)
  exact (Classical.choose_spec (longSeqLeftmost_eventually_const f.injective j r)
    (max K₀ K) (le_max_left _ _)).symm.trans (hK (max K₀ K) (le_max_right _ _))

theorem longLimitLeftmost_no_bad_spades {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {j : Fin (n + 1)} {r : A} (hj : j ≠ 0) :
    (longLimitLeftmost f (j, r)).1 ≠ 0 := by
  obtain ⟨Kr, hKr⟩ := (longShipOutLeftmost_spec f.injective).2 r
  obtain ⟨K, hK⟩ := longSeqLeftmost_eventually_const f.injective j r; set M := max Kr K
  rw [longLimitLeftmost_eq_of_le f fun k hk =>
    (hK k (le_trans (le_max_right _ _) hk)).trans (hK M (le_max_right _ _)).symm]
  intro h0; exact hKr M (le_max_left _ _) j hj
    ((longHasSpadeAt_iff_fst_eq_zero _ j r).mpr (by simpa [longSeqLeftmost_eq_rec] using h0))

/-- One suit-by-suit reduction step restricting `longLimit f` to spots `1..n` and suits `1..n`. -/
@[expose] noncomputable def longReduceStep {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : Fin n × A ↪ Fin n × B where
  toFun p := ((longLimit f (p.1.succ, p.2)).1.pred
    (longLimit_no_bad_spades f (Fin.succ_ne_zero p.1)), (longLimit f (p.1.succ, p.2)).2)
  inj' := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq; rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
    have hfst : (longLimit f (i₁.succ, r₁)).1 = (longLimit f (i₂.succ, r₂)).1 := by
      simpa [Fin.succ_pred] using congrArg Fin.succ h1
    rcases Prod.ext_iff.mp ((longLimit f).injective (Prod.ext hfst h2)) with ⟨hi, hr⟩
    exact Prod.ext (Fin.succ_injective _ hi) hr

@[simp] theorem longReduceStep_apply {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (i : Fin n) (r : A) :
    longReduceStep f (i, r) = ((longLimit f (i.succ, r)).1.pred
      (longLimit_no_bad_spades f (Fin.succ_ne_zero i)), (longLimit f (i.succ, r)).2) := rfl

/-- Iterated suit-by-suit division constructing `A ↪ B` from `Fin n × A ↪ Fin n × B` (`1 ≤ n`). -/
@[expose] noncomputable def longDivide {A : Type u} {B : Type v} :
    {n : ℕ} → 1 ≤ n → (Fin n × A ↪ Fin n × B) → (A ↪ B)
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, f => (finOneEquivSelf A).symm.toEmbedding.trans (f.trans (finOneEquivSelf B).toEmbedding)
  | n + 2, _, f => longDivide (by omega : 1 ≤ n + 1) (longReduceStep f)

@[simp] theorem longDivide_one {A : Type u} {B : Type v} (f : Fin 1 × A ↪ Fin 1 × B) (r : A) :
    longDivide (Nat.le_refl 1) f r = (f (0, r)).2 := rfl

@[simp] theorem longDivide_succ {n : ℕ} {A : Type u} {B : Type v} (hn : 1 ≤ n + 1)
    (f : Fin (n + 2) × A ↪ Fin (n + 2) × B) :
    longDivide (by omega : 1 ≤ n + 2) f = longDivide hn (longReduceStep f) := rfl

/-- Division by four via Long Division Shipshaping (`Fin 4 × A ↪ Fin 4 × B` to `A ↪ B`). -/
noncomputable def longDivideFour {A : Type u} {B : Type v}
    (f : Fin 4 × A ↪ Fin 4 × B) : A ↪ B := longDivide (by decide : 1 ≤ 4) f

/-! #### Canonicality / Equivariance (Section 2.3) -/

/-- Conjugation of `f : Fin m × A → Fin m × B` by `eA : A ≃ A'` and `eB : B ≃ B'`. -/
@[expose] def conjMap {m : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin m × A → Fin m × B) : Fin m × A' → Fin m × B' :=
  fun p => ((f (p.1, eA.symm p.2)).1, eB (f (p.1, eA.symm p.2)).2)

@[simp] theorem conjMap_apply {m : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin m × A → Fin m × B) (j : Fin m) (r' : A') :
    conjMap eA eB f (j, r') = ((f (j, eA.symm r')).1, eB (f (j, eA.symm r')).2) := rfl

/-- Conjugation of an embedding `f : Fin m × A ↪ Fin m × B` by `eA : A ≃ A'` and `eB : B ≃ B'`. -/
@[expose] def conjEmb {m : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin m × A ↪ Fin m × B) : Fin m × A' ↪ Fin m × B' :=
  ((Equiv.prodCongr (Equiv.refl (Fin m)) eA.symm).toEmbedding.trans f).trans
    (Equiv.prodCongr (Equiv.refl (Fin m)) eB).toEmbedding

@[simp] theorem conjEmb_coe {m : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin m × A ↪ Fin m × B) :
    (conjEmb eA eB f : Fin m × A' → Fin m × B') = conjMap eA eB f := rfl

theorem longSpotSwap_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin (n + 1) × A → Fin (n + 1) × B)
    (j : Fin (n + 1)) (r' : A') :
    longSpotSwap (conjMap eA eB f) (j, r') =
      ((longSpotSwap f (j, eA.symm r')).1, eA (longSpotSwap f (j, eA.symm r')).2) := by
  have hopt : longLeftmostSpadeOpt (conjMap eA eB f) r' =
      longLeftmostSpadeOpt f (eA.symm r') := by unfold longLeftmostSpadeOpt; congr 1
  unfold longSpotSwap; simp only [hopt]; cases longLeftmostSpadeOpt f (eA.symm r') <;> simp

theorem longShapeUp_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin (n + 1) × A → Fin (n + 1) × B) :
    longShapeUp (conjMap eA eB f) = conjMap eA eB (longShapeUp f) := by
  funext ⟨j, r'⟩
  simp only [longShapeUp_apply, longSpotSwap_conj, conjMap_apply, Equiv.symm_apply_apply,
    longSpotSwap_snd]
  have hpair : ((longSpotSwap f (j, eA.symm r')).1, eA.symm r') = longSpotSwap f (j, eA.symm r') :=
    Prod.ext rfl (longSpotSwap_snd f (j, eA.symm r')).symm
  rw [hpair]

theorem longCardSwap_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    (s : Fin (n + 1)) (x : B) :
    longCardSwap (conjMap eA eB f) (s, eB x) =
      ((longCardSwap f (s, x)).1, eB (longCardSwap f (s, x)).2) := by
  have hinj : Injective (conjMap eA eB f) := (conjEmb eA eB ⟨f, hf⟩).injective
  by_cases hs : s = 0
  · subst hs
    by_cases hex : ∃ (j : Fin (n + 1)) (r : A), j ≠ 0 ∧ f (j, r) = (0, x) ∧ (f (0, r)).1 = 0
    · obtain ⟨j, r, hj, hbad, h0⟩ := hex
      rw [longCardSwap_bad hf hj hbad (Prod.ext h0 rfl),
        longCardSwap_bad hinj hj (j := j) (r := eA r) (x := eB x) (x_good := eB (f (0, r)).2)
          (by simp [hbad]) (by simp [h0])]
    · have hnot' : ¬ ∃ (j : Fin (n + 1)) (r' : A'),
          j ≠ 0 ∧ conjMap eA eB f (j, r') = (0, eB x) ∧ (conjMap eA eB f (0, r')).1 = 0 := by
        rintro ⟨j, r', hj, hbad', h0'⟩; rcases Prod.ext_iff.mp hbad' with ⟨h1, h2⟩
        exact hex ⟨j, eA.symm r', hj, Prod.ext h1 (eB.injective h2), h0'⟩
      rw [longCardSwap_fixed_zero f hex, longCardSwap_fixed_zero _ hnot']
  · by_cases hex : ∃ r : A, f (0, r) = (0, x) ∧ (f (s, r)).1 = 0
    · obtain ⟨r, hgood, hbad0⟩ := hex
      rw [longCardSwap_target hf hs (Prod.ext hbad0 rfl) hgood,
        longCardSwap_target hinj hs (r := eA r) (x := eB (f (s, r)).2) (x_good := eB x)
          (by simp [hbad0]) (by simp [hgood])]
    · have hnot' : ¬ ∃ r' : A',
          conjMap eA eB f (0, r') = (0, eB x) ∧ (conjMap eA eB f (s, r')).1 = 0 := by
        rintro ⟨r', hgood', hbad0'⟩; rcases Prod.ext_iff.mp hgood' with ⟨h1, h2⟩
        exact hex ⟨eA.symm r', Prod.ext h1 (eB.injective h2), hbad0'⟩
      rw [longCardSwap_fixed_ne_zero f hs hex, longCardSwap_fixed_ne_zero _ hs hnot']

theorem longShipOut_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) :
    longShipOut (conjMap eA eB f) = conjMap eA eB (longShipOut f) := by
  funext ⟨j, r'⟩; simp [longCardSwap_conj eA eB hf]

theorem longSeq_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    (k : ℕ) : longSeq (conjMap eA eB f) k = conjMap eA eB (longSeq f k) := by
  induction k with | zero => rfl | succ k ih =>
    rw [longSeq_succ, ih, longShapeUp_conj,
      longShipOut_conj eA eB (longShapeUp_injective (longSeq_injective hf k)), ← longSeq_succ]

theorem longLimit_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    longLimit (conjEmb eA eB f) = conjEmb eA eB (longLimit f) := by
  refine DFunLike.ext _ _ fun ⟨j, r'⟩ => ?_
  obtain ⟨K₁, hK₁⟩ := longSeq_eventually_const (conjEmb eA eB f).injective j r'
  obtain ⟨K₂, hK₂⟩ := longSeq_eventually_const f.injective j (eA.symm r')
  set K := max K₁ K₂
  have hs1 : ∀ k ≥ K, longSeq (conjEmb eA eB f) k (j, r') =
      longSeq (conjEmb eA eB f) K (j, r') :=
    fun k hk => (hK₁ k (le_trans (le_max_left _ _) hk)).trans (hK₁ K (le_max_left _ _)).symm
  have hs2 : ∀ k ≥ K, longSeq f k (j, eA.symm r') = longSeq f K (j, eA.symm r') :=
    fun k hk => (hK₂ k (le_trans (le_max_right _ _) hk)).trans (hK₂ K (le_max_right _ _)).symm
  have hR : (conjEmb eA eB (longLimit f)) (j, r') = conjMap eA eB (longLimit f) (j, r') := rfl
  rw [longLimit_eq_of_le _ hs1, hR, conjMap_apply, longLimit_eq_of_le _ hs2]
  exact congrFun (longSeq_conj eA eB f.injective K) (j, r')

theorem longReduceStep_conj {n : ℕ} {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    longReduceStep (conjEmb eA eB f) = conjEmb eA eB (longReduceStep f) := by
  refine DFunLike.ext _ _ fun ⟨i, r'⟩ => ?_; simp [longLimit_conj]

theorem longDivide_conj {A : Type u} {A' : Type u'} {B : Type v} {B' : Type v'}
    (eA : A ≃ A') (eB : B ≃ B') :
    ∀ {n : ℕ} (hn : 1 ≤ n) (f : Fin n × A ↪ Fin n × B),
      longDivide hn (conjEmb eA eB f) =
        (eA.symm.toEmbedding.trans (longDivide hn f)).trans eB.toEmbedding
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, f => by ext r'; simp
  | n + 2, hn, f => by
    have hn' : 1 ≤ n + 1 := by omega
    rw [longDivide_succ hn', longReduceStep_conj, longDivide_conj eA eB hn' (longReduceStep f),
      longDivide_succ hn']

end Papers.arxiv_1504_01402
