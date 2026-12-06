module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.FiniteDivision
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1504_01402.Shipshaping
public import Papers.arxiv_1504_01402.ShortDivision

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division by Four: Timing Bounds, Bijection Division, and Divisor Speedup

This module formalizes Sections 7.1, 7.3, and 7.4 of Doyle and Qiu, *Division by four*
(`arXiv:1504.01402v1`), proved under standard Lean axioms:

1. **Finite Single-Pass Swap Bounds (Section 7.1)**:
   - Long Division: exact per-round swap counts `longRoundSwaps` (Shape Up spot swaps + Ship Out
     non-zero spot swaps) satisfy `(∑ t ∈ Finset.range T, longRoundSwaps (longSeq f t)) ≤
     (n + 1) * Fintype.card A` (`longSeq_totalSwaps_le`) and stabilize by step
     `(n + 1) * Fintype.card A` (`longSeq_stabilizes_finite`).
   - Short Division: exact per-round swap counts `shortRoundSwaps` (Shape Up spade moves + Ship Out
     non-spade locks) satisfy `(∑ t ∈ Finset.range T, shortRoundSwaps (shortSeq f t)) ≤
     (n + 1) * Fintype.card A` (`shortSeq_totalSwaps_le`) and stabilize by step
     `(n + 1) * Fintype.card A` (`shortSeq_stabilizes_finite`).
   - Sped-up Long Division: halving when even and subtracting one when odd (`fastLongNext`,
     `fastLongSuitSeq`) halves at least once every two passes (`fastLongSuitSeq_two_steps_le_half`),
     reaches `1` within `2 * Nat.clog 2 n` passes (`fastLongSuitSeq_reaches_one`), and incurs at
     most `4 * n * Fintype.card A` swaps across all passes (`fastLongSwapBound_le_four_mul`,
     `fastLongDivide_totalSwaps_le`).

2. **Dividing a Bijection (Section 7.3)**:
   - `divideBijectionViaTwoPasses`: combines two single-pass Short Division injections via
     Cantor--Bernstein (`Embedding.antisymm`) to obtain `Nonempty (A ≃ B)` from
     `Fin n × A ≃ Fin n × B` (`1 ≤ n`).

3. **Speeding Up Long Division and Logarithmic Lower Bound (Section 7.4)**:
   - `longReduceDivisor` and `longReduceHalf`: divisor reduction $f_{kq} \to f_{(k-1)q}$ and
     halving $f_{2q} \to f_q$.
   - `pasteLinearCombination`: positive linear combination pasting $\sum_i r_i m_i$.
   - `LongPassReachable`, `longPassReachable_two_pow_mul_ge`, and `longPassReachable_one_clog_le`:
     proof that no combination of divisor reductions and positive linear combination pastings can
     reach multiplier `1` from `n` in fewer than `Nat.clog 2 n` passes.

## Main declarations

- `longRoundSwaps`, `longSeq_totalSwaps_le`, `longSeq_stabilizes_finite`
- `shortRoundSwaps`, `shortSeq_totalSwaps_le`, `shortSeq_stabilizes_finite`
- `fastLongNext`, `fastLongSuitSeq`, `fastLongSuitSeq_two_steps_le_half`,
  `fastLongSuitSeq_reaches_one`, `fastLongSwapBound`, `fastLongSwapBound_le_four_mul`,
  `fastLongDivide`, `fastLongDivideTotalSwaps`, `fastLongDivide_totalSwaps_le`
- `divideBijectionViaTwoPasses`
- `longReduceDivisor`, `longReduceHalf`, `pasteLinearCombination`, `LongPassReachable`,
  `longPassReachable_two_pow_mul_ge`, `longPassReachable_one_clog_le`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 7.1 (The finite case, lines 1020–1068): `longRoundSwaps`,
    `longSeq_totalSwaps_le`, `longSeq_stabilizes_finite`, `shortRoundSwaps`,
    `shortSeq_totalSwaps_le`, `shortSeq_stabilizes_finite`, `fastLongNext`, `fastLongSuitSeq`,
    `fastLongSuitSeq_two_steps_le_half`, `fastLongSuitSeq_reaches_one`, `fastLongSwapBound`,
    `fastLongSwapBound_le_four_mul`, `fastLongDivide_totalSwaps_le`.
  - Section 7.3 (Dividing a bijection, lines 1110–1118):
    `divideBijectionViaTwoPasses`.
  - Section 7.4 (Speeding up Long Division, lines 1126–1161):
    `longReduceDivisor`, `longReduceHalf`, `pasteLinearCombination`, `LongPassReachable`,
    `longPassReachable_two_pow_mul_ge`, `longPassReachable_one_clog_le`.
-/

public section

namespace Papers.arxiv_1504_01402

open Function

universe u v

/-! ### 1. Finite Single-Pass Swap Bounds (Section 7.1) -/

private lemma card_sigma_range_le {T : ℕ} {P : ℕ → Type*} [∀ t, Fintype (P t)]
    {U : Type*} [Fintype U] (φ : (t : Fin T) × P t.1 → U) (hφ : Injective φ) :
    (∑ t ∈ Finset.range T, Fintype.card (P t)) ≤ Fintype.card U := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => Fintype.card (P t)), ← Fintype.card_sigma]
  exact Fintype.card_le_of_injective φ hφ

private def nonZeroSpotEquiv (n : ℕ) (A : Type u) :
    { p : Fin (n + 1) × A // p.1 ≠ 0 } ≃ Fin n × A :=
  { toFun := fun ⟨⟨j, r⟩, hj⟩ => (⟨j.val - 1, by omega⟩, r)
    invFun := fun ⟨i, r⟩ => ⟨(⟨i.val + 1, by omega⟩, r), Fin.succ_ne_zero i⟩
    left_inv := by
      rintro ⟨⟨⟨j, hj⟩, r⟩, hj0⟩
      have hjpos : 0 < j := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
      exact Subtype.ext (Prod.ext (Fin.ext (Nat.sub_add_cancel hjpos)) rfl)
    right_inv := fun ⟨⟨i, hi⟩, r⟩ => Prod.ext (Fin.ext rfl) rfl }

private lemma card_nonZeroSpot (n : ℕ) (A : Type u) [Fintype A] :
    Fintype.card { p : Fin (n + 1) × A // p.1 ≠ 0 } = n * Fintype.card A := by
  rw [Fintype.card_congr (nonZeroSpotEquiv n A), Fintype.card_prod, Fintype.card_fin]

/-! #### Long Division Swap Bound -/

/-- Number of Shape Up spot swaps in racks acquiring a good spade under `f`. -/
def longShapeUpSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ :=
  (Finset.univ.filter (fun r : A =>
    ¬ LongHasSpadeAt f 0 r ∧ ∃ j : Fin (n + 1), LongHasSpadeAt f j r)).card

/-- Number of Ship Out swaps at non-zero spots under `f` (after Shape Up). -/
def longShipOutSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ :=
  (Finset.univ.filter (fun p : Fin (n + 1) × A =>
    p.1 ≠ 0 ∧ LongHasSpadeAt (longShapeUp f) p.1 p.2)).card

/-- Total number of swaps (Shape Up + Ship Out) in one synchronous Long Division round on `f`. -/
@[expose] def longRoundSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ :=
  longShapeUpSwaps f + longShipOutSwaps f

theorem longRoundSwaps_def {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) :
    longRoundSwaps f = longShapeUpSwaps f + longShipOutSwaps f :=
  rfl

private lemma longSeq_hasSpadeAt_zero_le {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f)
    {k m : ℕ} (hkm : k ≤ m) {r : A} (hk : LongHasSpadeAt (longSeq f k) 0 r) :
    LongHasSpadeAt (longSeq f m) 0 r := by
  obtain ⟨x, hx⟩ := hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  suffices h : longSeq f (k + d) (0, r) = (0, x) from ⟨x, h⟩
  induction d with
  | zero => simpa using hx
  | succ d ih => exact longSeq_good_spade_stable hf (ih (Nat.le_add_right k d))

private lemma longSeq_shapeUp_acquires_spade {n : ℕ} {A : Type u} {B : Type v}
    {f : Fin (n + 1) × A → Fin (n + 1) × B} (hf : Injective f) (t : ℕ) {r : A}
    (h0 : ¬ LongHasSpadeAt (longSeq f t) 0 r)
    (hex : ∃ j : Fin (n + 1), LongHasSpadeAt (longSeq f t) j r) :
    LongHasSpadeAt (longSeq f (t + 1)) 0 r := by
  obtain ⟨j₀, _, hsp, _, hsw0, _⟩ := longSpotSwap_zero_of_bad (longSeq f t) h0 hex
  obtain ⟨x, hx⟩ := hsp
  have hup0 : longShapeUp (longSeq f t) (0, r) = (0, x) := by
    rw [longShapeUp_apply, hsw0, hx]
  refine ⟨x, ?_⟩
  rw [longSeq_succ, longShipOut_apply, hup0,
    longCardSwap_good (longShapeUp_injective (longSeq_injective hf t)) hup0]

/-- Across any finite prefix of rounds, Long Division performs at most `|A|` Shape Up swaps. -/
theorem longSeq_shapeUpSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    (∑ t ∈ Finset.range T, longShapeUpSwaps (longSeq f t)) ≤ Fintype.card A := by
  let P : ℕ → Type u := fun t =>
    { r : A // ¬ LongHasSpadeAt (longSeq f t) 0 r ∧
      ∃ j : Fin (n + 1), LongHasSpadeAt (longSeq f t) j r }
  have hcard : ∀ t, Fintype.card (P t) = longShapeUpSwaps (longSeq f t) := fun t =>
    Fintype.card_subtype _
  simp_rw [← hcard]
  refine card_sigma_range_le (fun x : (t : Fin T) × P t.1 => x.2.1) ?_
  rintro ⟨⟨t₁, ht₁⟩, ⟨r₁, hn1, hex1⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨r₂, hn2, hex2⟩⟩ hr
  dsimp only at hr
  subst hr
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hsp1 := longSeq_shapeUp_acquires_spade f.injective t₁ hn1 hex1
      exact absurd (longSeq_hasSpadeAt_zero_le f.injective (Nat.succ_le_of_lt hlt) hsp1) hn2
    · rfl
    · have hsp2 := longSeq_shapeUp_acquires_spade f.injective t₂ hn2 hex2
      exact absurd (longSeq_hasSpadeAt_zero_le f.injective (Nat.succ_le_of_lt hgt) hsp2) hn1
  subst ht_eq
  rfl

/-- Across any finite prefix of rounds, Long Division performs at most `n * |A|` Ship Out swaps. -/
theorem longSeq_shipOutSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    (∑ t ∈ Finset.range T, longShipOutSwaps (longSeq f t)) ≤ n * Fintype.card A := by
  let P : ℕ → Type u := fun t =>
    { p : Fin (n + 1) × A // p.1 ≠ 0 ∧ LongHasSpadeAt (longShapeUp (longSeq f t)) p.1 p.2 }
  have hcard : ∀ t, Fintype.card (P t) = longShipOutSwaps (longSeq f t) := fun t =>
    Fintype.card_subtype _
  simp_rw [← hcard]
  rw [← card_nonZeroSpot n A]
  refine card_sigma_range_le (fun x : (t : Fin T) × P t.1 => ⟨x.2.1, x.2.2.1⟩) ?_
  rintro ⟨⟨t₁, ht₁⟩, ⟨⟨j₁, r₁⟩, hj1, hsp1⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨⟨j₂, r₂⟩, hj2, hsp2⟩⟩ hp
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hp)
  have step : ∀ t₁ t₂ : ℕ, t₁ < t₂ →
      LongHasSpadeAt (longShapeUp (longSeq f t₁)) j₁ r₁ →
      LongHasSpadeAt (longShapeUp (longSeq f t₂)) j₁ r₁ → False := by
    intro t₁ t₂ hlt hs1 hs2
    obtain ⟨x_good, hgood⟩ := longShapeUp_hasSpadeAt_zero (longSeq f t₁) hs1
    obtain ⟨x_bad, hbad⟩ := hs1
    have hstab := longSeq_shipped_spot_stable f.injective hj1 hgood hbad t₂
      (Nat.succ_le_of_lt hlt)
    have h0_t1 : longSeq f (t₁ + 1) (0, r₁) = (0, x_good) := by
      rw [longSeq_succ, longShipOut_apply, hgood,
        longCardSwap_good (longShapeUp_injective (longSeq_injective f.injective t₁)) hgood]
    have h0_t2 := longSeq_hasSpadeAt_zero_le f.injective (Nat.succ_le_of_lt hlt) ⟨x_good, h0_t1⟩
    have hup_eq := longShapeUp_eq_of_hasSpadeAt_zero (longSeq f t₂) h0_t2 j₁
    rw [hstab] at hup_eq
    have hfst0 : (longShapeUp (longSeq f t₂) (j₁, r₁)).1 = 0 :=
      (longHasSpadeAt_iff_fst_eq_zero _ j₁ r₁).mp hs2
    exact hj1 ((congrArg Prod.fst hup_eq).symm.trans hfst0)
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd hsp2 (step t₁ t₂ hlt hsp1)
  · rfl
  · exact absurd hsp1 (step t₂ t₁ hgt hsp2)

/-- **Single-pass Long Division swap bound**: across any number of rounds `T`, the total number of
Shape Up and Ship Out swaps performed by `longSeq f` is at most `(n + 1) * Fintype.card A`. -/
theorem longSeq_totalSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    (∑ t ∈ Finset.range T, longRoundSwaps (longSeq f t)) ≤ (n + 1) * Fintype.card A := by
  simp_rw [longRoundSwaps_def, Finset.sum_add_distrib]
  calc
    (∑ t ∈ Finset.range T, longShapeUpSwaps (longSeq f t)) +
        (∑ t ∈ Finset.range T, longShipOutSwaps (longSeq f t))
      ≤ Fintype.card A + n * Fintype.card A :=
        Nat.add_le_add (longSeq_shapeUpSwaps_le f T) (longSeq_shipOutSwaps_le f T)
    _ = (n + 1) * Fintype.card A := by ring

/-- Across any finite prefix of rounds, at most `n * Fintype.card A` rounds perform any Ship Out
swaps. -/
theorem longSeq_activeShipOut_rounds_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    ((Finset.range T).filter (fun t => 0 < longShipOutSwaps (longSeq f t))).card ≤
      n * Fintype.card A := by
  have hle : ∑ _t ∈ (Finset.range T).filter (fun t => 0 < longShipOutSwaps (longSeq f t)), 1 ≤
      ∑ t ∈ (Finset.range T).filter (fun t => 0 < longShipOutSwaps (longSeq f t)),
        longShipOutSwaps (longSeq f t) :=
    Finset.sum_le_sum (fun _ ht => (Finset.mem_filter.mp ht).2)
  have hsub : ∑ t ∈ (Finset.range T).filter (fun t => 0 < longShipOutSwaps (longSeq f t)),
      longShipOutSwaps (longSeq f t) ≤
      ∑ t ∈ Finset.range T, longShipOutSwaps (longSeq f t) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
  exact le_trans hle (le_trans hsub (longSeq_shipOutSwaps_le f T))

private lemma longSeq_stabilizes_of_shipOutSwaps_eq_zero {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] {f : Fin (n + 1) × A → Fin (n + 1) × B} {t : ℕ}
    (hz : longShipOutSwaps (longSeq f t) = 0) :
    ∀ m ≥ t + 1, longSeq f m = longSeq f (t + 1) := by
  have hnobad : ∀ j : Fin (n + 1), j ≠ 0 → ∀ r : A,
      ¬ LongHasSpadeAt (longShapeUp (longSeq f t)) j r := by
    intro j hj r hsp
    have hmem : (j, r) ∈ Finset.univ.filter (fun p : Fin (n + 1) × A =>
        p.1 ≠ 0 ∧ LongHasSpadeAt (longShapeUp (longSeq f t)) p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (j, r), hj, hsp⟩
    rw [Finset.card_eq_zero.mp hz] at hmem
    exact Finset.notMem_empty _ hmem
  have hship_eq : longShipOut (longShapeUp (longSeq f t)) = longShapeUp (longSeq f t) := by
    funext ⟨j, r⟩
    rw [longShipOut_apply]
    set h := longShapeUp (longSeq f t)
    have hpair : h (j, r) = ((h (j, r)).1, (h (j, r)).2) := Prod.ext rfl rfl
    rw [hpair]
    by_cases hs : (h (j, r)).1 = 0
    · rw [hs]
      apply longCardSwap_fixed_zero
      rintro ⟨j', r', hj', hbad', _⟩
      exact hnobad j' hj' r' ⟨(h (j, r)).2, hbad'⟩
    · apply longCardSwap_fixed_ne_zero h hs
      rintro ⟨r', _, hbad'⟩
      exact hnobad (h (j, r)).1 hs r' ((longHasSpadeAt_iff_fst_eq_zero h _ r').mpr hbad')
  have hnext : longSeq f (t + 1) = longShapeUp (longSeq f t) := by
    rw [longSeq_succ, hship_eq]
  have hstep : longSeq f (t + 2) = longSeq f (t + 1) := by
    have hup_id : longShapeUp (longSeq f (t + 1)) = longSeq f (t + 1) := by
      funext ⟨j, r⟩
      by_cases h0 : LongHasSpadeAt (longSeq f (t + 1)) 0 r
      · exact longShapeUp_eq_of_hasSpadeAt_zero _ h0 j
      · rw [longShapeUp_apply, longSpotSwap_of_not_hasSpadeAt]
        intro j'
        by_cases hj' : j' = 0
        · exact hj' ▸ h0
        · rw [hnext]
          exact hnobad j' hj' r
    have hship_id : longShipOut (longSeq f (t + 1)) = longSeq f (t + 1) := by
      funext ⟨j, r⟩
      rw [longShipOut_apply]
      set g := longSeq f (t + 1)
      have hpair : g (j, r) = ((g (j, r)).1, (g (j, r)).2) := Prod.ext rfl rfl
      rw [hpair]
      by_cases hs : (g (j, r)).1 = 0
      · rw [hs]
        apply longCardSwap_fixed_zero
        rintro ⟨j', r', hj', hbad', _⟩
        have hbad'' : LongHasSpadeAt (longShapeUp (longSeq f t)) j' r' := by
          rw [← hnext]
          exact ⟨(g (j, r)).2, hbad'⟩
        exact hnobad j' hj' r' hbad''
      · apply longCardSwap_fixed_ne_zero g hs
        rintro ⟨r', _, hbad'⟩
        have hbad'' : LongHasSpadeAt (longShapeUp (longSeq f t)) (g (j, r)).1 r' := by
          rw [← hnext, longHasSpadeAt_iff_fst_eq_zero]
          exact hbad'
        exact hnobad (g (j, r)).1 hs r' hbad''
    rw [longSeq_succ, hup_id, hship_id]
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : longSeq f (t + 1 + d) = longSeq f (t + 1) := ih (Nat.le_add_right (t + 1) d)
    rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega, longSeq_succ, h1, ← longSeq_succ, hstep]

/-- Long Division stabilizes within at most `n * Fintype.card A + 1` rounds (at most
`n * Fintype.card A` active Ship Out rounds). -/
theorem longSeq_stabilizes_shipOut_bound {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    ∀ k ≥ n * Fintype.card A + 1, longSeq f k = longSeq f (n * Fintype.card A + 1) := by
  set M := n * Fintype.card A
  have hex : ∃ t ∈ Finset.range (M + 1), longShipOutSwaps (longSeq f t) = 0 := by
    by_contra hnot
    push Not at hnot
    have hge : ∀ t ∈ Finset.range (M + 1), 1 ≤ longShipOutSwaps (longSeq f t) :=
      fun t ht => Nat.pos_of_ne_zero (hnot t ht)
    have hsum := Finset.sum_le_sum hge
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
    have hle := longSeq_shipOutSwaps_le f (M + 1)
    omega
  obtain ⟨t, ht, hzt⟩ := hex
  have ht_le : t + 1 ≤ M + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
  have hstab := longSeq_stabilizes_of_shipOutSwaps_eq_zero hzt
  intro k hk
  exact (hstab k (le_trans ht_le hk)).trans (hstab (M + 1) ht_le).symm

/-- **Finite stabilization of Long Division**: for finite `A`, `longSeq f` is constant from step
`(n + 1) * Fintype.card A` onward. -/
theorem longSeq_stabilizes_finite {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    ∀ k ≥ (n + 1) * Fintype.card A, longSeq f k = longSeq f ((n + 1) * Fintype.card A) := by
  intro k hk
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h0 | hpos
  · have hempty : IsEmpty A := Fintype.card_eq_zero_iff.mp h0
    ext ⟨j, r⟩ <;> exact IsEmpty.elim hempty r
  · have hle : n * Fintype.card A + 1 ≤ (n + 1) * Fintype.card A := by
      have h1 : 1 ≤ Fintype.card A := hpos
      nlinarith
    exact (longSeq_stabilizes_shipOut_bound f k (le_trans hle hk)).trans
      (longSeq_stabilizes_shipOut_bound f ((n + 1) * Fintype.card A) hle).symm

/-! #### Short Division Swap Bound -/

private lemma card_filter_eq_card_subtype {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = Fintype.card { x : α // p x } :=
  (Fintype.card_subtype p).symm

private lemma shortCardSwap_target' {n : ℕ} {A : Type u} {B : Type v}
    {g : Fin (n + 1) × A → Fin (n + 1) × B} (hg : Injective g)
    {s : Fin (n + 1)} (hs : s ≠ 0) {a a' : A} {b : B}
    (h0 : ShortHasSpadeAt g 0 b) (hch : Classical.choose h0 = a) (hga' : g (0, a') = (s, b)) :
    shortCardSwap g (s, a) = (0, a') := by
  change (@dite _ ((s, a).1 = 0) (Classical.propDecidable _)
    (fun _ => @dite _ (ShortHasSpadeAt g 0 (g (0, a)).2 ∧ (g (0, a)).1 ≠ 0)
      (Classical.propDecidable _) (fun h0' => ((g (0, a)).1, Classical.choose h0'.1))
      (fun _ => (s, a)))
    (fun _ => @dite _ (∃ (b' : B) (a'' : A),
        ∃ h0' : ShortHasSpadeAt g 0 b', Classical.choose h0' = a ∧ g (0, a'') = (s, b'))
      (Classical.propDecidable _) (fun ht => (0, Classical.choose ht.choose_spec))
      (fun _ => (s, a)))) = (0, a')
  split_ifs with h1 h2 h2
  · exact absurd h1 hs
  · exact absurd h1 hs
  · obtain ⟨h0₁, hch₁, hga₁⟩ := Classical.choose_spec h2.choose_spec
    have hb_eq : h2.choose = b := (Prod.ext_iff.mp ((Classical.choose_spec h0₁).symm.trans
      ((congrArg (fun x => g (0, x)) (hch₁.trans hch.symm)).trans
        (Classical.choose_spec h0)))).2
    have heq : g (0, h2.choose_spec.choose) = g (0, a') :=
      hga₁.trans ((Prod.ext (rfl : s = s) hb_eq).trans hga'.symm)
    exact Prod.ext rfl (Prod.ext_iff.mp (hg heq)).2
  · exact absurd ⟨b, a', h0, hch, hga'⟩ h2

private lemma shortCardSwap_fixed' {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {s : Fin (n + 1)} (hs : s ≠ 0) {a : A}
    (hnot : ¬ ∃ (b : B) (a' : A),
      ∃ h0 : ShortHasSpadeAt g 0 b, Classical.choose h0 = a ∧ g (0, a') = (s, b)) :
    shortCardSwap g (s, a) = (s, a) := by
  change (@dite _ ((s, a).1 = 0) (Classical.propDecidable _)
    (fun _ => @dite _ (ShortHasSpadeAt g 0 (g (0, a)).2 ∧ (g (0, a)).1 ≠ 0)
      (Classical.propDecidable _) (fun h0' => ((g (0, a)).1, Classical.choose h0'.1))
      (fun _ => (s, a)))
    (fun _ => @dite _ (∃ (b' : B) (a'' : A),
        ∃ h0' : ShortHasSpadeAt g 0 b', Classical.choose h0' = a ∧ g (0, a'') = (s, b'))
      (Classical.propDecidable _) (fun ht => (0, Classical.choose ht.choose_spec))
      (fun _ => (s, a)))) = (s, a)
  have h1 : ((s, a).1 = 0) = False := eq_false hs
  have h2 : (∃ (b' : B) (a'' : A),
      ∃ h0' : ShortHasSpadeAt g 0 b', Classical.choose h0' = a ∧ g (0, a'') = (s, b')) = False :=
    eq_false hnot
  rw [dite_eq_right_of_eq_false h1, dite_eq_right_of_eq_false h2]

/-- Number of Shape Up swaps in Short Division on `f` (spades moving into spot `0`). -/
noncomputable def shortShapeUpSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ :=
  @Finset.card A (@Finset.filter A (fun a : A =>
    (f (0, a)).1 ≠ 0 ∧ (shortShapeUp f (0, a)).1 = 0)
    (Classical.decPred _) Finset.univ)

/-- Number of Ship Out swaps in Short Division on `f` (bad spades swapped with locked cards). -/
noncomputable def shortShipOutSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ :=
  @Finset.card A (@Finset.filter A (fun a : A => (shortShapeUp f (0, a)).1 ≠ 0)
    (Classical.decPred _) Finset.univ)

private lemma shortShapeUpSwaps_eq {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B)
    [DecidablePred (fun a : A => (f (0, a)).1 ≠ 0 ∧ (shortShapeUp f (0, a)).1 = 0)] :
    shortShapeUpSwaps f = (Finset.univ.filter (fun a : A =>
      (f (0, a)).1 ≠ 0 ∧ (shortShapeUp f (0, a)).1 = 0)).card := by
  unfold shortShapeUpSwaps
  congr 1
  apply Finset.filter_congr_decidable

private lemma shortShipOutSwaps_eq {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B)
    [DecidablePred (fun a : A => (shortShapeUp f (0, a)).1 ≠ 0)] :
    shortShipOutSwaps f =
      (Finset.univ.filter (fun a : A => (shortShapeUp f (0, a)).1 ≠ 0)).card := by
  unfold shortShipOutSwaps
  congr 1
  apply Finset.filter_congr_decidable

/-- Total number of swaps (Shape Up + Ship Out) in one synchronous Short Division round on `f`. -/
@[expose] noncomputable def shortRoundSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) : ℕ :=
  shortShapeUpSwaps f + shortShipOutSwaps f

theorem shortRoundSwaps_def {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A → Fin (n + 1) × B) :
    shortRoundSwaps f = shortShapeUpSwaps f + shortShipOutSwaps f :=
  rfl

/-- `shortShapeUpSwaps f` equals the number of `a : A` whose spot-`0` image changes under
`shortShapeUp f`. -/
theorem shortShapeUpSwaps_eq_card_ne {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] [DecidableEq B] (f : Fin (n + 1) × A → Fin (n + 1) × B) :
    shortShapeUpSwaps f =
      (Finset.univ.filter (fun a : A => shortShapeUp f (0, a) ≠ f (0, a))).card := by
  have hiff : ∀ a : A,
      ((f (0, a)).1 ≠ 0 ∧ (shortShapeUp f (0, a)).1 = 0) ↔
        shortShapeUp f (0, a) ≠ f (0, a) := by
    intro a
    constructor
    · rintro ⟨hne0, hz⟩ heq
      exact hne0 ((congrArg Prod.fst heq).symm.trans hz)
    · intro hne
      set i := (f (0, a)).1
      set b := (f (0, a)).2
      have hpair : f (0, a) = (i, b) := Prod.ext rfl rfl
      have h0 : ¬ ShortHasSpadeAt f 0 b := fun h0 =>
        hne (shortShapeUp_eq_of_shortHasSpadeAt_zero f hpair h0)
      have hi0 : i ≠ 0 := fun hi => h0 ⟨a, hi ▸ hpair⟩
      refine ⟨hi0, ?_⟩
      have hex : ∃ j : Fin (n + 1), ShortHasSpadeAt f j b := ⟨i, a, hpair⟩
      have hcond : (¬ ShortHasSpadeAt f 0 b ∧ ∃ j : Fin (n + 1), ShortHasSpadeAt f j b) = True :=
        eq_true ⟨h0, hex⟩
      have hspot : shortShapeUp f (0, a) =
          (Equiv.swap 0 (shortLeftmostSpade f b hex) i, b) := by
        rw [shortShapeUp_apply, hpair]
        change (@dite _ (¬ ShortHasSpadeAt f 0 b ∧ ∃ j : Fin (n + 1), ShortHasSpadeAt f j b)
          (Classical.propDecidable _) (fun h => Equiv.swap 0 (shortLeftmostSpade f b h.2) i)
          (fun _ => i), b) = (Equiv.swap 0 (shortLeftmostSpade f b hex) i, b)
        rw [dite_eq_left_of_eq_true hcond]
      by_cases hij : i = shortLeftmostSpade f b hex
      · rw [hspot, hij, Equiv.swap_apply_right]
      · exfalso
        apply hne
        rw [hspot, Equiv.swap_apply_of_ne_of_ne hi0 hij, ← hpair]
  unfold shortShapeUpSwaps
  refine Finset.card_bij (fun a _ => a) (fun a ha => ?_) (fun _ _ _ _ h => h) (fun a ha => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hiff a).mp ha
  · refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hiff a).mpr ha

private lemma shortCardSwap_bad' {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) {a : A}
    (h0 : ShortHasSpadeAt g 0 (g (0, a)).2) (hne : (g (0, a)).1 ≠ 0) :
    shortCardSwap g (0, a) = ((g (0, a)).1, Classical.choose h0) := by
  change (@dite _ ((0, a).1 = 0) (Classical.propDecidable _)
    (fun _ => @dite _ (ShortHasSpadeAt g 0 (g (0, a)).2 ∧ (g (0, a)).1 ≠ 0)
      (Classical.propDecidable _) (fun h0' => ((g (0, a)).1, Classical.choose h0'.1))
      (fun _ => (0, a)))
    (fun _ => @dite _ (∃ (b' : B) (a'' : A),
        ∃ h0' : ShortHasSpadeAt g 0 b', Classical.choose h0' = a ∧ g (0, a'') = (0, b'))
      (Classical.propDecidable _) (fun ht => (0, Classical.choose ht.choose_spec))
      (fun _ => (0, a)))) = ((g (0, a)).1, Classical.choose h0)
  split_ifs with hs h0' h1
  · rfl
  · exact absurd ⟨h0, hne⟩ h0'
  · exact absurd rfl hs
  · exact absurd rfl hs

/-- `shortShipOutSwaps f` equals the number of `a : A` whose spot-`0` card is moved by
`shortCardSwap (shortShapeUp f)`. -/
theorem shortShipOutSwaps_eq_card_cardSwap_ne {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] [DecidableEq A] (f : Fin (n + 1) × A → Fin (n + 1) × B) :
    shortShipOutSwaps f =
      (Finset.univ.filter (fun a : A =>
        shortCardSwap (shortShapeUp f) (0, a) ≠ (0, a))).card := by
  have hiff : ∀ a : A,
      (shortShapeUp f (0, a)).1 ≠ 0 ↔
        shortCardSwap (shortShapeUp f) (0, a) ≠ (0, a) := by
    intro a
    constructor
    · intro hne heq
      have hsp : ShortHasSpadeAt (shortShapeUp f) 0 (shortShapeUp f (0, a)).2 :=
        shortShapeUp_inv f _ _ ⟨a, Prod.ext rfl rfl⟩
      have hbad := shortCardSwap_bad' (shortShapeUp f) hsp hne
      exact hne ((congrArg Prod.fst hbad).symm.trans (congrArg Prod.fst heq))
    · intro hne hz
      exact hne (shortCardSwap_good (shortShapeUp f) hz)
  unfold shortShipOutSwaps
  refine Finset.card_bij (fun a _ => a) (fun a ha => ?_) (fun _ _ _ _ h => h) (fun a ha => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hiff a).mp ha
  · refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hiff a).mpr ha

/-- Across any finite prefix of rounds, Short Division performs at most `|A|` Shape Up swaps. -/
theorem shortSeq_shapeUpSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    (∑ t ∈ Finset.range T, shortShapeUpSwaps (shortSeq f t)) ≤ Fintype.card A := by
  classical
  let P : ℕ → Type u := fun t =>
    { a : A // (shortSeq f t (0, a)).1 ≠ 0 ∧ (shortShapeUp (shortSeq f t) (0, a)).1 = 0 }
  have hcard : ∀ t, Fintype.card (P t) = shortShapeUpSwaps (shortSeq f t) := fun t => by
    rw [shortShapeUpSwaps_eq]
    exact (card_filter_eq_card_subtype _).symm
  simp_rw [← hcard]
  refine card_sigma_range_le (fun x : (t : Fin T) × P t.1 => x.2.1) ?_
  rintro ⟨⟨t₁, ht₁⟩, ⟨a₁, hne1, hz1⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨a₂, hne2, hz2⟩⟩ ha
  dsimp only at ha
  subst ha
  have step : ∀ t₁ t₂ : ℕ, t₁ < t₂ →
      (shortShapeUp (shortSeq f t₁) (0, a₁)).1 = 0 →
      (shortSeq f t₂ (0, a₁)).1 ≠ 0 → False := by
    intro t₁ t₂ hlt hz hne
    set b := (shortShapeUp (shortSeq f t₁) (0, a₁)).2
    have hup : shortShapeUp (shortSeq f t₁) (0, a₁) = (0, b) := Prod.ext hz rfl
    have ht1 : shortSeq f (t₁ + 1) (0, a₁) = (0, b) := by
      rw [shortSeq_succ, shortShipOut_apply,
        shortCardSwap_good (shortShapeUp (shortSeq f t₁)) hz, hup]
    have htm := shortSeq_good_le (Nat.succ_le_of_lt hlt) ht1
    exact hne (by rw [htm])
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd hne2 (step t₁ t₂ hlt hz1)
  · rfl
  · exact absurd hne1 (step t₂ t₁ hgt hz2)

/-- Across any finite prefix of rounds, Short Division performs at most `n * |A|` Ship Out swaps. -/
theorem shortSeq_shipOutSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    (∑ t ∈ Finset.range T, shortShipOutSwaps (shortSeq f t)) ≤ n * Fintype.card A := by
  classical
  let P : ℕ → Type u := fun t => { a : A // (shortShapeUp (shortSeq f t) (0, a)).1 ≠ 0 }
  have hcard : ∀ t, Fintype.card (P t) = shortShipOutSwaps (shortSeq f t) := fun t => by
    rw [shortShipOutSwaps_eq]
    exact (card_filter_eq_card_subtype _).symm
  simp_rw [← hcard]
  rw [← card_nonZeroSpot n A]
  have hsp0 : ∀ (t : ℕ) (a : A), (shortShapeUp (shortSeq f t) (0, a)).1 ≠ 0 →
      ShortHasSpadeAt (shortShapeUp (shortSeq f t)) 0 (shortShapeUp (shortSeq f t) (0, a)).2 :=
    fun t a _ => shortShapeUp_inv (shortSeq f t) _ _ ⟨a, Prod.ext rfl rfl⟩
  let φ : (t : Fin T) × P t.1 → { p : Fin (n + 1) × A // p.1 ≠ 0 } := fun ⟨t, a, ha⟩ =>
    ⟨((shortShapeUp (shortSeq f t.1) (0, a)).1, Classical.choose (hsp0 t.1 a ha)), ha⟩
  refine card_sigma_range_le φ ?_
  rintro ⟨⟨t₁, ht₁⟩, ⟨a₁, ha₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨a₂, ha₂⟩⟩ heq
  obtain ⟨hi_eq, hag_eq⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
  dsimp only at hi_eq hag_eq
  have step : ∀ (t₁ t₂ : ℕ) (a₁ a₂ : A)
      (ha₁ : (shortShapeUp (shortSeq f t₁) (0, a₁)).1 ≠ 0)
      (ha₂ : (shortShapeUp (shortSeq f t₂) (0, a₂)).1 ≠ 0),
      t₁ < t₂ →
      (shortShapeUp (shortSeq f t₁) (0, a₁)).1 = (shortShapeUp (shortSeq f t₂) (0, a₂)).1 →
      Classical.choose (hsp0 t₁ a₁ ha₁) = Classical.choose (hsp0 t₂ a₂ ha₂) → False := by
    intro t₁ t₂ a₁ a₂ ha₁ ha₂ hlt hi hag
    set g₁ := shortShapeUp (shortSeq f t₁)
    set g₂ := shortShapeUp (shortSeq f t₂)
    set i := (g₁ (0, a₁)).1
    set b₁ := (g₁ (0, a₁)).2
    set b₂ := (g₂ (0, a₂)).2
    set a_good := Classical.choose (hsp0 t₁ a₁ ha₁)
    have hag₁ : g₁ (0, a_good) = (0, b₁) := Classical.choose_spec (hsp0 t₁ a₁ ha₁)
    have hag₂ : g₂ (0, a_good) = (0, b₂) := by
      rw [hag]
      exact Classical.choose_spec (hsp0 t₂ a₂ ha₂)
    have hk1_good : shortSeq f (t₁ + 1) (0, a_good) = (0, b₁) := by
      rw [shortSeq_succ, shortShipOut_apply]
      change g₁ (shortCardSwap g₁ (0, a_good)) = (0, b₁)
      rw [shortCardSwap_good g₁ (by rw [hag₁]), hag₁]
    have hk1_spot : shortSeq f (t₁ + 1) (i, a_good) = (i, b₁) := by
      rw [shortSeq_succ, shortShipOut_apply]
      change g₁ (shortCardSwap g₁ (i, a_good)) = (i, b₁)
      rw [shortCardSwap_target' (shortShapeUp_injective (shortSeq f t₁).injective) ha₁
        (hsp0 t₁ a₁ ha₁) rfl (Prod.ext rfl rfl)]
    have ht2_good := shortSeq_good_le (Nat.succ_le_of_lt hlt) hk1_good
    have ht2_spot := shortSeq_locked_forever f ha₁ hk1_good hk1_spot t₂
      (Nat.succ_le_of_lt hlt)
    have hg2_good : g₂ (0, a_good) = (0, b₁) :=
      shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f t₂) ht2_good ⟨a_good, ht2_good⟩
    have hg2_spot : g₂ (i, a_good) = (i, b₁) :=
      shortShapeUp_eq_of_shortHasSpadeAt_zero (shortSeq f t₂) ht2_spot ⟨a_good, ht2_good⟩
    have hb_eq : b₁ = b₂ := (Prod.ext_iff.mp (hg2_good.symm.trans hag₂)).2
    have hg2_a2 : g₂ (0, a₂) = (i, b₁) := Prod.ext hi.symm hb_eq.symm
    have hinj := (shortShapeUp_injective (shortSeq f t₂).injective) (hg2_spot.trans hg2_a2.symm)
    exact ha₁ (Prod.ext_iff.mp hinj).1
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd hag_eq (step t₁ t₂ a₁ a₂ ha₁ ha₂ hlt hi_eq)
  · set g := shortShapeUp (shortSeq f t₁)
    set ag₁ := Classical.choose (hsp0 t₁ a₁ ha₁)
    set ag₂ := Classical.choose (hsp0 t₁ a₂ ha₂)
    have hg₁ : g (0, ag₁) = (0, (g (0, a₁)).2) := Classical.choose_spec (hsp0 t₁ a₁ ha₁)
    have hg₂ : g (0, ag₂) = (0, (g (0, a₂)).2) := Classical.choose_spec (hsp0 t₁ a₂ ha₂)
    have hag' : ag₁ = ag₂ := hag_eq
    rw [hag'] at hg₁
    have hb_eq : (g (0, a₁)).2 = (g (0, a₂)).2 := (Prod.ext_iff.mp (hg₁.symm.trans hg₂)).2
    have ha_eq : a₁ = a₂ := (Prod.ext_iff.mp
      ((shortShapeUp_injective (shortSeq f t₁).injective) (Prod.ext hi_eq hb_eq))).2
    subst ha_eq
    rfl
  · exact absurd hag_eq.symm (step t₂ t₁ a₂ a₁ ha₂ ha₁ hgt hi_eq.symm)

/-- **Single-pass Short Division swap bound**: across any number of rounds `T`, the total number of
Shape Up and Ship Out swaps performed by `shortSeq f` is at most `(n + 1) * Fintype.card A`. -/
theorem shortSeq_totalSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) (T : ℕ) :
    (∑ t ∈ Finset.range T, shortRoundSwaps (shortSeq f t)) ≤ (n + 1) * Fintype.card A := by
  simp_rw [shortRoundSwaps_def, Finset.sum_add_distrib]
  calc
    (∑ t ∈ Finset.range T, shortShapeUpSwaps (shortSeq f t)) +
        (∑ t ∈ Finset.range T, shortShipOutSwaps (shortSeq f t))
      ≤ Fintype.card A + n * Fintype.card A :=
        Nat.add_le_add (shortSeq_shapeUpSwaps_le f T) (shortSeq_shipOutSwaps_le f T)
    _ = (n + 1) * Fintype.card A := by ring

private lemma shortShapeUp_eq_self_of_all_spades_good {n : ℕ} {A : Type u} {B : Type v}
    (g : Fin (n + 1) × A → Fin (n + 1) × B) (hgood : ∀ a : A, (g (0, a)).1 = 0) :
    shortShapeUp g = g := by
  funext ⟨s', a'⟩
  set i := (g (s', a')).1
  set b := (g (s', a')).2
  have hpair : g (s', a') = (i, b) := Prod.ext rfl rfl
  by_cases h0 : ShortHasSpadeAt g 0 b
  · exact shortShapeUp_eq_of_shortHasSpadeAt_zero g hpair h0
  · have hnot : ¬ ∃ j : Fin (n + 1), ShortHasSpadeAt g j b := by
      rintro ⟨j, a'', ha''⟩
      have hj0 : j = 0 := ((hgood a'').symm.trans (congrArg Prod.fst ha'')).symm
      exact h0 ⟨a'', hj0 ▸ ha''⟩
    rw [shortShapeUp_apply, hpair, shortSpotSwap_of_not_exists g hnot]

private lemma shortSeq_stabilizes_of_all_spades_good {n : ℕ} {A : Type u} {B : Type v}
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {k : ℕ}
    (hgood : ∀ a : A, (shortSeq f k (0, a)).1 = 0) :
    ∀ m ≥ k, shortSeq f m = shortSeq f k := by
  have hstep_pt : ∀ s a, shortSeq f (k + 1) (s, a) = shortSeq f k (s, a) := by
    intro s a
    have hup := shortShapeUp_eq_self_of_all_spades_good (shortSeq f k) hgood
    rw [shortSeq_succ, shortShipOut_apply, hup]
    by_cases hs : s = 0
    · subst hs
      rw [shortCardSwap_good (shortSeq f k) (hgood a)]
    · have hnot : ¬ ∃ (b : B) (a' : A),
          ∃ h0 : ShortHasSpadeAt (shortSeq f k) 0 b,
            Classical.choose h0 = a ∧ shortSeq f k (0, a') = (s, b) := by
        rintro ⟨b, a', _, _, ha'⟩
        exact hs ((hgood a').symm.trans (congrArg Prod.fst ha')).symm
      rw [shortCardSwap_fixed' (shortSeq f k) hs hnot]
  have hstep : shortSeq f (k + 1) = shortSeq f k := by
    ext ⟨s, a⟩ <;> simp [hstep_pt s a]
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : shortSeq f (k + d) = shortSeq f k := ih (Nat.le_add_right k d)
    exact DFunLike.ext _ _ fun p => by
      rw [show k + (d + 1) = (k + d) + 1 by omega, shortSeq_succ, hd, ← shortSeq_succ, hstep]

private lemma shortSeq_stabilizes_of_shipOutSwaps_eq_zero {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) {t : ℕ}
    (hz : shortShipOutSwaps (shortSeq f t) = 0) :
    ∀ m ≥ t + 1, shortSeq f m = shortSeq f (t + 1) := by
  classical
  rw [shortShipOutSwaps_eq] at hz
  have hup0 : ∀ a : A, (shortShapeUp (shortSeq f t) (0, a)).1 = 0 := by
    intro a
    by_contra hne
    have hmem : a ∈ Finset.univ.filter (fun a' : A =>
        (shortShapeUp (shortSeq f t) (0, a')).1 ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
    rw [Finset.card_eq_zero.mp hz] at hmem
    exact Finset.notMem_empty a hmem
  have hk1_good : ∀ a : A, (shortSeq f (t + 1) (0, a)).1 = 0 := by
    intro a
    rw [shortSeq_succ, shortShipOut_apply,
      shortCardSwap_good (shortShapeUp (shortSeq f t)) (hup0 a)]
    exact hup0 a
  exact shortSeq_stabilizes_of_all_spades_good f hk1_good

/-- Short Division stabilizes within at most `n * Fintype.card A + 1` rounds. -/
theorem shortSeq_stabilizes_shipOut_bound {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    ∀ k ≥ n * Fintype.card A + 1, shortSeq f k = shortSeq f (n * Fintype.card A + 1) := by
  set M := n * Fintype.card A
  have hex : ∃ t ∈ Finset.range (M + 1), shortShipOutSwaps (shortSeq f t) = 0 := by
    by_contra hnot
    push Not at hnot
    have hge : ∀ t ∈ Finset.range (M + 1), 1 ≤ shortShipOutSwaps (shortSeq f t) :=
      fun t ht => Nat.pos_of_ne_zero (hnot t ht)
    have hsum := Finset.sum_le_sum hge
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
    have hle := shortSeq_shipOutSwaps_le f (M + 1)
    omega
  obtain ⟨t, ht, hzt⟩ := hex
  have ht_le : t + 1 ≤ M + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
  have hstab := shortSeq_stabilizes_of_shipOutSwaps_eq_zero f hzt
  intro k hk
  exact (hstab k (le_trans ht_le hk)).trans (hstab (M + 1) ht_le).symm

/-- **Finite stabilization of Short Division**: for finite `A`, `shortSeq f` is constant from step
`(n + 1) * Fintype.card A` onward. -/
theorem shortSeq_stabilizes_finite {n : ℕ} {A : Type u} {B : Type v}
    [Fintype A] (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) :
    ∀ k ≥ (n + 1) * Fintype.card A, shortSeq f k = shortSeq f ((n + 1) * Fintype.card A) := by
  intro k hk
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h0 | hpos
  · have hempty : IsEmpty A := Fintype.card_eq_zero_iff.mp h0
    ext ⟨j, a⟩ <;> exact IsEmpty.elim hempty a
  · have hle : n * Fintype.card A + 1 ≤ (n + 1) * Fintype.card A := by
      have h1 : 1 ≤ Fintype.card A := hpos
      nlinarith
    exact (shortSeq_stabilizes_shipOut_bound f k (le_trans hle hk)).trans
      (shortSeq_stabilizes_shipOut_bound f ((n + 1) * Fintype.card A) hle).symm

/-! ### 2. Dividing a Bijection via Two Single-Pass Short Divisions (Section 7.3) -/

/-- **Dividing a bijection**: given `1 ≤ n` and a bijection `Fin n × A ≃ Fin n × B`, single-pass
Short Division in both directions yields `A ↪ B` and `B ↪ A`, which combine via Cantor--Bernstein
to yield `Nonempty (A ≃ B)`. -/
theorem divideBijectionViaTwoPasses {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (e : Fin n × A ≃ Fin n × B) :
    Nonempty (A ≃ B) := by
  obtain ⟨fAB⟩ := shortDivide hn e.toEmbedding
  obtain ⟨fBA⟩ := shortDivide hn e.symm.toEmbedding
  exact Embedding.antisymm fAB fBA

/-! ### 3. Divisor Reduction, Pasting, Sped-Up `4n|A|` Bound, and `⌈log₂ n⌉` Lower Bound -/

/-- Canonical equivalence `Fin (k * q) × X ≃ Fin k × (Fin q × X)`. -/
@[expose] def finMulEquivProd (k q : ℕ) (X : Type u) :
    Fin (k * q) × X ≃ Fin k × (Fin q × X) :=
  (Equiv.prodCongr (finProdFinEquiv (m := k) (n := q)).symm (Equiv.refl X)).trans
    (Equiv.prodAssoc (Fin k) (Fin q) X)

@[simp]
theorem finMulEquivProd_apply {k q : ℕ} {X : Type u} (p : Fin (k * q) × X) :
    finMulEquivProd k q X p =
      (((finProdFinEquiv (m := k) (n := q)).symm p.1).1,
        (((finProdFinEquiv (m := k) (n := q)).symm p.1).2, p.2)) :=
  rfl

/-- Cast equivalence `Fin m × X ≃ Fin n × X` along `m = n`. -/
@[expose] def castFinProd {m n : ℕ} (h : m = n) (X : Type u) : Fin m × X ≃ Fin n × X :=
  Equiv.prodCongr (finCongr h) (Equiv.refl X)

@[simp]
theorem castFinProd_apply {m n : ℕ} (h : m = n) {X : Type u} (p : Fin m × X) :
    castFinProd h X p = (finCongr h p.1, p.2) :=
  rfl

/-- **Divisor reduction $f_{kq} \to f_{(k-1)q}$**: grouping `Fin (k * q)` into `Fin k × Fin q`,
eliminating one `Fin k` suit via `longReduceStep`, and reassociating yields an injection
`Fin ((k - 1) * q) × A ↪ Fin ((k - 1) * q) × B`. -/
noncomputable def longReduceDivisor {k q : ℕ} {A : Type u} {B : Type v}
    (hk : 1 ≤ k) (f : Fin (k * q) × A ↪ Fin (k * q) × B) :
    Fin ((k - 1) * q) × A ↪ Fin ((k - 1) * q) × B :=
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  let eA : Fin ((k - 1) + 1) × (Fin q × A) ≃ Fin (k * q) × A :=
    (castFinProd hk_eq.symm (Fin q × A)).trans (finMulEquivProd k q A).symm
  let eB : Fin (k * q) × B ≃ Fin ((k - 1) + 1) × (Fin q × B) :=
    (finMulEquivProd k q B).trans (castFinProd hk_eq (Fin q × B))
  let step : Fin (k - 1) × (Fin q × A) ↪ Fin (k - 1) × (Fin q × B) :=
    longReduceStep ((eA.toEmbedding.trans f).trans eB.toEmbedding)
  ((finMulEquivProd (k - 1) q A).toEmbedding.trans step).trans
    (finMulEquivProd (k - 1) q B).symm.toEmbedding

/-- **Halving reduction $f_{2q} \to f_q$**: special case `k = 2` of divisor reduction, halving
the suit multiplier in one Shipshaping pass. -/
noncomputable def longReduceHalf {q : ℕ} {A : Type u} {B : Type v}
    (f : Fin (2 * q) × A ↪ Fin (2 * q) × B) :
    Fin q × A ↪ Fin q × B :=
  let step : Fin 1 × (Fin q × A) ↪ Fin 1 × (Fin q × B) :=
    longReduceStep
      (((finMulEquivProd 2 q A).symm.toEmbedding.trans f).trans
        (finMulEquivProd 2 q B).toEmbedding)
  ((finOneEquivSelf (Fin q × A)).symm.toEmbedding.trans step).trans
    (finOneEquivSelf (Fin q × B)).toEmbedding

/-- Equivalence `Fin (∑ i, r i * m i) × X ≃ (i : Fin t) × (Fin (r i) × (Fin (m i) × X))`. -/
@[expose] def finSumMulEquivSigma {t : ℕ} (r m : Fin t → ℕ) (X : Type u) :
    Fin (∑ i : Fin t, r i * m i) × X ≃
      (i : Fin t) × (Fin (r i) × (Fin (m i) × X)) where
  toFun p :=
    let q := finSigmaFinEquiv.symm p.1
    let ab := finProdFinEquiv.symm q.2
    ⟨q.1, (ab.1, (ab.2, p.2))⟩
  invFun
    | ⟨i, (a, (b, x))⟩ => (finSigmaFinEquiv ⟨i, finProdFinEquiv (a, b)⟩, x)
  left_inv := by
    rintro ⟨u, x⟩
    dsimp only
    rw [finProdFinEquiv.apply_symm_apply, finSigmaFinEquiv.apply_symm_apply]
  right_inv := by
    rintro ⟨i, a, b, x⟩
    dsimp only
    rw [finSigmaFinEquiv.symm_apply_apply]
    simp

theorem finSumMulEquivSigma_apply {t : ℕ} (r m : Fin t → ℕ) (X : Type u)
    (i : Fin t) (a : Fin (r i)) (b : Fin (m i)) (x : X) :
    finSumMulEquivSigma r m X (finSigmaFinEquiv ⟨i, finProdFinEquiv (a, b)⟩, x) =
      ⟨i, (a, (b, x))⟩ :=
  (finSumMulEquivSigma r m X).apply_symm_apply ⟨i, (a, (b, x))⟩

theorem finSumMulEquivSigma_symm_apply {t : ℕ} (r m : Fin t → ℕ) (X : Type u)
    (i : Fin t) (a : Fin (r i)) (b : Fin (m i)) (x : X) :
    (finSumMulEquivSigma r m X).symm ⟨i, (a, (b, x))⟩ =
      (finSigmaFinEquiv ⟨i, finProdFinEquiv (a, b)⟩, x) :=
  rfl

/-- **Positive linear combination pasting**: given `g i : Fin (m i) × A ↪ Fin (m i) × B` and
multiplicities `r i : ℕ`, pastes them into `Fin (∑ i, r i * m i) × A ↪ Fin (∑ i, r i * m i) × B`. -/
def pasteLinearCombination {t : ℕ} {m : Fin t → ℕ} {A : Type u} {B : Type v}
    (r : Fin t → ℕ) (g : ∀ i : Fin t, Fin (m i) × A ↪ Fin (m i) × B) :
    Fin (∑ i : Fin t, r i * m i) × A ↪ Fin (∑ i : Fin t, r i * m i) × B :=
  let mid : (i : Fin t) × (Fin (r i) × (Fin (m i) × A)) ↪
      (i : Fin t) × (Fin (r i) × (Fin (m i) × B)) :=
    { toFun := fun ⟨i, a, p⟩ => ⟨i, a, g i p⟩
      inj' := by
        rintro ⟨i₁, a₁, p₁⟩ ⟨i₂, a₂, p₂⟩ h
        obtain rfl : i₁ = i₂ := (Sigma.ext_iff.mp h).1
        obtain ⟨rfl, hp⟩ := Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).2)
        obtain rfl := (g i₁).injective hp
        rfl }
  ((finSumMulEquivSigma r m A).toEmbedding.trans mid).trans
    (finSumMulEquivSigma r m B).symm.toEmbedding

@[simp]
theorem pasteLinearCombination_apply {t : ℕ} {m : Fin t → ℕ} {A : Type u} {B : Type v}
    (r : Fin t → ℕ) (g : ∀ i : Fin t, Fin (m i) × A ↪ Fin (m i) × B)
    (i : Fin t) (a : Fin (r i)) (b : Fin (m i)) (x : A) :
    pasteLinearCombination r g (finSigmaFinEquiv ⟨i, finProdFinEquiv (a, b)⟩, x) =
      (finSigmaFinEquiv ⟨i, finProdFinEquiv (a, (g i (b, x)).1)⟩, (g i (b, x)).2) :=
  congrArg (fun p : (i : Fin t) × (Fin (r i) × (Fin (m i) × A)) =>
      (finSumMulEquivSigma r m B).symm ⟨p.1, (p.2.1, g p.1 p.2.2)⟩)
    ((finSumMulEquivSigma r m A).apply_symm_apply ⟨i, (a, (b, x))⟩)

/-! #### Sped-Up Long Division Suit Sequence and `≤ 4n|A|` Swap Bound -/

/-- One step of the sped-up Long Division suit count: halve when even, subtract one when odd. -/
def fastLongNext (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else n - 1

theorem fastLongNext_even {n : ℕ} (h : n % 2 = 0) : fastLongNext n = n / 2 :=
  ite_eq_left_iff.mpr (fun hnot => absurd h hnot)

theorem fastLongNext_odd {n : ℕ} (h : n % 2 ≠ 0) : fastLongNext n = n - 1 :=
  ite_eq_right_iff.mpr (fun hev => absurd hev h)

theorem fastLongNext_le (n : ℕ) : fastLongNext n ≤ n := by
  unfold fastLongNext
  split_ifs <;> omega

theorem fastLongNext_lt {n : ℕ} (hn : 1 ≤ n) : fastLongNext n < n := by
  unfold fastLongNext
  split_ifs <;> omega

theorem fastLongNext_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ fastLongNext n := by
  unfold fastLongNext
  split_ifs <;> omega

/-- Suit count sequence under sped-up Long Division starting from `n`. -/
@[expose] def fastLongSuitSeq (n : ℕ) : ℕ → ℕ
  | 0 => n
  | t + 1 => fastLongNext (fastLongSuitSeq n t)

@[simp]
theorem fastLongSuitSeq_zero (n : ℕ) : fastLongSuitSeq n 0 = n :=
  rfl

@[simp]
theorem fastLongSuitSeq_succ (n t : ℕ) :
    fastLongSuitSeq n (t + 1) = fastLongNext (fastLongSuitSeq n t) :=
  rfl

theorem fastLongSuitSeq_add (n s t : ℕ) :
    fastLongSuitSeq n (s + t) = fastLongSuitSeq (fastLongSuitSeq n s) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [← add_assoc, fastLongSuitSeq_succ, ih, fastLongSuitSeq_succ]

theorem fastLongSuitSeq_antitone (n : ℕ) : Antitone (fastLongSuitSeq n) :=
  antitone_nat_of_succ_le (fun t => fastLongNext_le (fastLongSuitSeq n t))

/-- Every two passes of sped-up Long Division at least halve the remaining suit count. -/
theorem fastLongSuitSeq_two_steps_le_half (n t : ℕ) :
    fastLongSuitSeq n (t + 2) ≤ fastLongSuitSeq n t / 2 := by
  rw [fastLongSuitSeq_succ, fastLongSuitSeq_succ]
  set m := fastLongSuitSeq n t
  unfold fastLongNext
  split_ifs with h1 h2 h2 <;> omega

/-- After `2 * k` passes, at most `n / 2 ^ k` suits remain. -/
theorem fastLongSuitSeq_even_le (n k : ℕ) :
    fastLongSuitSeq n (2 * k) ≤ n / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      fastLongSuitSeq n (2 * (k + 1)) = fastLongSuitSeq n (2 * k + 2) := rfl
      _ ≤ fastLongSuitSeq n (2 * k) / 2 := fastLongSuitSeq_two_steps_le_half n (2 * k)
      _ ≤ (n / 2 ^ k) / 2 := Nat.div_le_div_right ih
      _ = n / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

theorem fastLongSuitSeq_at_clog_le_one (n : ℕ) :
    fastLongSuitSeq n (2 * Nat.clog 2 n) ≤ 1 := by
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hdiv : n / 2 ^ Nat.clog 2 n ≤ 1 := Nat.div_le_of_le_mul (by simpa using hle)
  exact le_trans (fastLongSuitSeq_even_le n (Nat.clog 2 n)) hdiv

/-- Starting from any `n ≥ 1`, sped-up Long Division reaches `1` within at most
`2 * Nat.clog 2 n` passes. -/
theorem fastLongSuitSeq_reaches_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ t ≤ 2 * Nat.clog 2 n, fastLongSuitSeq n t = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have hpos_clog : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn2
      have hclog_half : Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n := by
        have hle_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
        have hpow_split : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos_clog]
        have hdiv_le : n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) :=
          Nat.div_le_of_le_mul (hpow_split ▸ hle_pow)
        have hclog_le : Nat.clog 2 (n / 2) ≤ Nat.clog 2 n - 1 :=
          (Nat.clog_le_iff_le_pow (by decide)).mpr hdiv_le
        omega
      have hhalf_pos : 1 ≤ n / 2 := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨t, ht, h1⟩ := ih (n / 2) hhalf_lt hhalf_pos
      by_cases hev : n % 2 = 0
      · refine ⟨t + 1, by omega, ?_⟩
        rw [show t + 1 = 1 + t by omega, fastLongSuitSeq_add, fastLongSuitSeq_succ,
          fastLongSuitSeq_zero, fastLongNext_even hev, h1]
      · refine ⟨t + 2, by omega, ?_⟩
        have h3 : 3 ≤ n := by omega
        have hev1 : (n - 1) % 2 = 0 := by omega
        have hdiv1 : (n - 1) / 2 = n / 2 := by omega
        rw [show t + 2 = 2 + t by omega, fastLongSuitSeq_add, fastLongSuitSeq_succ,
          fastLongSuitSeq_succ, fastLongSuitSeq_zero, fastLongNext_odd hev,
          fastLongNext_even hev1, hdiv1, h1]

/-- Clamped suit sequence stopping once `1` suit remains. -/
def fastLongSuitSeqClamped (n : ℕ) : ℕ → ℕ
  | 0 => n
  | t + 1 => if fastLongSuitSeqClamped n t ≤ 1 then fastLongSuitSeqClamped n t
    else fastLongNext (fastLongSuitSeqClamped n t)

theorem fastLongSuitSeqClamped_at_clog {n : ℕ} (hn : 1 ≤ n) :
    fastLongSuitSeqClamped n (2 * Nat.clog 2 n) = 1 := by
  have hmono : ∀ t, fastLongSuitSeqClamped n t ≤ 1 →
      ∀ s ≥ t, fastLongSuitSeqClamped n s = fastLongSuitSeqClamped n t := by
    intro t ht s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      have hd := ih (Nat.le_add_right t d)
      rw [show t + (d + 1) = (t + d) + 1 by omega, fastLongSuitSeqClamped, hd,
        ite_eq_left_iff.mpr (fun hnot => absurd ht hnot)]
  have hge1 : ∀ t, 1 ≤ fastLongSuitSeqClamped n t := by
    intro t
    induction t with
    | zero => exact hn
    | succ t ih =>
      rw [fastLongSuitSeqClamped]
      split_ifs with h1
      · exact ih
      · exact fastLongNext_pos (by omega)
  have hmatch : ∀ t, (∀ s < t, 2 ≤ fastLongSuitSeq n s) →
      fastLongSuitSeqClamped n t = fastLongSuitSeq n t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : 2 ≤ fastLongSuitSeq n t := ht t (Nat.lt_succ_self t)
      have ih' : fastLongSuitSeqClamped n t = fastLongSuitSeq n t :=
        ih (fun s hs => ht s (Nat.lt_succ_of_lt hs))
      rw [fastLongSuitSeqClamped, ih', ite_eq_right_iff.mpr (fun h1 => by omega),
        fastLongSuitSeq_succ]
  by_cases hall : ∀ s < 2 * Nat.clog 2 n, 2 ≤ fastLongSuitSeq n s
  · have hle1 := fastLongSuitSeq_at_clog_le_one n
    rw [← hmatch (2 * Nat.clog 2 n) hall] at hle1
    exact le_antisymm hle1 (hge1 (2 * Nat.clog 2 n))
  · push Not at hall
    let P : ℕ → Prop := fun s => fastLongSuitSeq n s ≤ 1
    have hexP : ∃ s, P s := ⟨hall.choose, Nat.lt_succ_iff.mp hall.choose_spec.2⟩
    let s₀ := Nat.find hexP
    have hs₀_le : s₀ ≤ 2 * Nat.clog 2 n :=
      le_trans (Nat.find_min' hexP (Nat.lt_succ_iff.mp hall.choose_spec.2))
        (Nat.le_of_lt hall.choose_spec.1)
    have hlt2 : ∀ s < s₀, 2 ≤ fastLongSuitSeq n s := fun s hs => by
      have hnot := Nat.find_min hexP hs
      change ¬ (fastLongSuitSeq n s ≤ 1) at hnot
      omega
    have heq_s₀ : fastLongSuitSeqClamped n s₀ = fastLongSuitSeq n s₀ := hmatch s₀ hlt2
    have hs₀_1 : fastLongSuitSeqClamped n s₀ = 1 :=
      le_antisymm (heq_s₀ ▸ Nat.find_spec hexP) (hge1 s₀)
    rw [hmono s₀ (hs₀_1 ▸ le_rfl) (2 * Nat.clog 2 n) hs₀_le, hs₀_1]

/-- Total swap bound for sped-up Long Division: sum of `fastLongSuitSeq n t * cardA` over all
active passes (`1 < fastLongSuitSeq n t`). -/
def fastLongSwapBound (n cardA : ℕ) : ℕ :=
  ∑ t ∈ (Finset.range (2 * Nat.clog 2 n)).filter (fun t => 1 < fastLongSuitSeq n t),
    fastLongSuitSeq n t * cardA

private lemma sum_div_two_pow_le (K m : ℕ) :
    (∑ k ∈ Finset.range K, m / 2 ^ k) ≤ 2 * m := by
  induction K generalizing m with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hshift : (∑ k ∈ Finset.range K, m / 2 ^ (k + 1)) =
        ∑ k ∈ Finset.range K, (m / 2) / 2 ^ k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift]
    have h1 := ih (m / 2)
    have h2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    omega

/-- **4n|A| total swap bound**: for all `n` and `cardA`,
`fastLongSwapBound n cardA ≤ 4 * n * cardA`. -/
theorem fastLongSwapBound_le_four_mul (n cardA : ℕ) :
    fastLongSwapBound n cardA ≤ 4 * n * cardA := by
  unfold fastLongSwapBound
  set c := Nat.clog 2 n
  have hsub : (Finset.range (2 * c)).filter (fun t => 1 < fastLongSuitSeq n t) ⊆
      Finset.range (2 * c) := Finset.filter_subset _ _
  have h1 : (∑ t ∈ (Finset.range (2 * c)).filter (fun t => 1 < fastLongSuitSeq n t),
      fastLongSuitSeq n t * cardA) ≤
      ∑ t ∈ Finset.range (2 * c), fastLongSuitSeq n t * cardA :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : (∑ t ∈ Finset.range (2 * c), fastLongSuitSeq n t * cardA) =
      (∑ k ∈ Finset.range c, (fastLongSuitSeq n (2 * k) + fastLongSuitSeq n (2 * k + 1))) *
        cardA := by
    rw [← Finset.sum_mul]
    congr 1
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have h3 : (∑ k ∈ Finset.range c,
      (fastLongSuitSeq n (2 * k) + fastLongSuitSeq n (2 * k + 1))) ≤ 4 * n := by
    have hterm : ∀ k ∈ Finset.range c,
        fastLongSuitSeq n (2 * k) + fastLongSuitSeq n (2 * k + 1) ≤ 2 * (n / 2 ^ k) := by
      intro k _
      have hev := fastLongSuitSeq_even_le n k
      have hodd : fastLongSuitSeq n (2 * k + 1) ≤ fastLongSuitSeq n (2 * k) :=
        fastLongNext_le _
      omega
    calc
      (∑ k ∈ Finset.range c, (fastLongSuitSeq n (2 * k) + fastLongSuitSeq n (2 * k + 1)))
        ≤ ∑ k ∈ Finset.range c, 2 * (n / 2 ^ k) := Finset.sum_le_sum hterm
      _ = 2 * ∑ k ∈ Finset.range c, (n / 2 ^ k) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 * n) := Nat.mul_le_mul_left 2 (sum_div_two_pow_le c n)
      _ = 4 * n := by ring
  exact le_trans h1 (h2 ▸ Nat.mul_le_mul_right cardA h3)

private lemma sum_active_range_eq_of_le {x cardA B₁ B₂ : ℕ} (hle : B₁ ≤ B₂)
    (hB₁ : ∀ s ≥ B₁, fastLongSuitSeq x s ≤ 1) :
    (∑ s ∈ Finset.range B₂, if 1 < fastLongSuitSeq x s then fastLongSuitSeq x s * cardA else 0) =
      ∑ s ∈ Finset.range B₁,
        if 1 < fastLongSuitSeq x s then fastLongSuitSeq x s * cardA else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_range_succ,
      ite_eq_right_iff.mpr (fun h => absurd (hB₁ (B₁ + d) (Nat.le_add_right B₁ d)) (by omega)),
      add_zero]
    exact ih (Nat.le_add_right B₁ d)

private lemma fastLongSwapBound_succ_eq {n : ℕ} (hn : 2 ≤ n) (cardA : ℕ) :
    fastLongSwapBound n cardA = n * cardA + fastLongSwapBound (fastLongNext n) cardA := by
  unfold fastLongSwapBound
  simp only [Finset.sum_filter]
  set m := fastLongNext n
  have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have h2c : 2 * Nat.clog 2 n = (2 * Nat.clog 2 n - 1) + 1 := by omega
  have hB1 : ∀ s ≥ 2 * Nat.clog 2 n - 1, fastLongSuitSeq m s ≤ 1 := by
    intro s hs
    have hle1 : fastLongSuitSeq m (2 * Nat.clog 2 n - 1) ≤ 1 := by
      have heq : fastLongSuitSeq m (2 * Nat.clog 2 n - 1) =
          fastLongSuitSeq n (2 * Nat.clog 2 n) := by
        nth_rw 2 [h2c]
        rw [show (2 * Nat.clog 2 n - 1) + 1 = 1 + (2 * Nat.clog 2 n - 1) by omega,
          fastLongSuitSeq_add, fastLongSuitSeq_succ, fastLongSuitSeq_zero]
      rw [heq]
      exact fastLongSuitSeq_at_clog_le_one n
    exact le_trans (fastLongSuitSeq_antitone m hs) hle1
  have hB2 : ∀ s ≥ 2 * Nat.clog 2 m, fastLongSuitSeq m s ≤ 1 := fun s hs =>
    le_trans (fastLongSuitSeq_antitone m hs) (fastLongSuitSeq_at_clog_le_one m)
  have h_eq_max1 := sum_active_range_eq_of_le
    (le_max_left (2 * Nat.clog 2 n - 1) (2 * Nat.clog 2 m)) hB1 (cardA := cardA)
  have h_eq_max2 := sum_active_range_eq_of_le
    (le_max_right (2 * Nat.clog 2 n - 1) (2 * Nat.clog 2 m)) hB2 (cardA := cardA)
  rw [← h_eq_max2, h_eq_max1, h2c, Finset.sum_range_succ']
  have h1n : (if 1 < fastLongSuitSeq n 0 then fastLongSuitSeq n 0 * cardA else 0) = n * cardA :=
    ite_eq_left_iff.mpr (fun h => absurd hn h)
  rw [h1n, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [show s + 1 = 1 + s by omega, fastLongSuitSeq_add, fastLongSuitSeq_succ,
    fastLongSuitSeq_zero]

/-- Exact total swap count of one complete Shipshaping pass on `f`. -/
noncomputable def longPassSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (f : Fin (n + 1) × A ↪ Fin (n + 1) × B) : ℕ :=
  ∑ t ∈ Finset.range ((n + 1) * Fintype.card A), longRoundSwaps (longSeq f t)

/-- One pass of sped-up Long Division reducing `n` suits (`2 ≤ n`) to `fastLongNext n` suits. -/
noncomputable def fastLongStep {n : ℕ} {A : Type u} {B : Type v}
    (hn : 2 ≤ n) (f : Fin n × A ↪ Fin n × B) :
    Fin (fastLongNext n) × A ↪ Fin (fastLongNext n) × B :=
  if hev : n % 2 = 0 then
    have hq_eq : 2 * fastLongNext n = n := by
      rw [fastLongNext_even hev]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
    let f_even : Fin (2 * fastLongNext n) × A ↪ Fin (2 * fastLongNext n) × B :=
      ((castFinProd hq_eq A).toEmbedding.trans f).trans (castFinProd hq_eq B).symm.toEmbedding
    longReduceHalf f_even
  else
    have hm_eq : fastLongNext n + 1 = n := by
      rw [fastLongNext_odd hev]
      exact Nat.sub_add_cancel (Nat.one_le_of_lt hn)
    let f_odd : Fin (fastLongNext n + 1) × A ↪ Fin (fastLongNext n + 1) × B :=
      ((castFinProd hm_eq A).toEmbedding.trans f).trans (castFinProd hm_eq B).symm.toEmbedding
    longReduceStep f_odd

/-- Exact number of Shipshaping swaps performed in one `fastLongStep` pass. -/
noncomputable def fastLongStepSwaps {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (hn : 2 ≤ n) (f : Fin n × A ↪ Fin n × B) : ℕ :=
  if hev : n % 2 = 0 then
    have hq_eq : 2 * (n / 2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
    let f_even : Fin (2 * (n / 2)) × A ↪ Fin (2 * (n / 2)) × B :=
      ((castFinProd hq_eq A).toEmbedding.trans f).trans (castFinProd hq_eq B).symm.toEmbedding
    let g : Fin (1 + 1) × (Fin (n / 2) × A) ↪ Fin (1 + 1) × (Fin (n / 2) × B) :=
      ((finMulEquivProd 2 (n / 2) A).symm.toEmbedding.trans f_even).trans
        (finMulEquivProd 2 (n / 2) B).toEmbedding
    longPassSwaps g
  else
    have hm_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hn)
    let f_odd : Fin ((n - 1) + 1) × A ↪ Fin ((n - 1) + 1) × B :=
      ((castFinProd hm_eq A).toEmbedding.trans f).trans (castFinProd hm_eq B).symm.toEmbedding
    longPassSwaps f_odd

theorem fastLongStepSwaps_le {n : ℕ} {A : Type u} {B : Type v} [Fintype A]
    (hn : 2 ≤ n) (f : Fin n × A ↪ Fin n × B) :
    fastLongStepSwaps hn f ≤ n * Fintype.card A := by
  unfold fastLongStepSwaps
  split_ifs with hev
  · have hq_eq : 2 * (n / 2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)
    let f_even : Fin (2 * (n / 2)) × A ↪ Fin (2 * (n / 2)) × B :=
      ((castFinProd hq_eq A).toEmbedding.trans f).trans (castFinProd hq_eq B).symm.toEmbedding
    let g : Fin (1 + 1) × (Fin (n / 2) × A) ↪ Fin (1 + 1) × (Fin (n / 2) × B) :=
      ((finMulEquivProd 2 (n / 2) A).symm.toEmbedding.trans f_even).trans
        (finMulEquivProd 2 (n / 2) B).toEmbedding
    have hle := longSeq_totalSwaps_le g ((1 + 1) * Fintype.card (Fin (n / 2) × A))
    change longPassSwaps g ≤ n * Fintype.card A
    unfold longPassSwaps
    refine le_trans hle ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    have hmul : (1 + 1) * ((n / 2) * Fintype.card A) = (2 * (n / 2)) * Fintype.card A := by ring
    rw [hmul, hq_eq]
  · have hm_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hn)
    let f_odd : Fin ((n - 1) + 1) × A ↪ Fin ((n - 1) + 1) × B :=
      ((castFinProd hm_eq A).toEmbedding.trans f).trans (castFinProd hm_eq B).symm.toEmbedding
    have hle := longSeq_totalSwaps_le f_odd (((n - 1) + 1) * Fintype.card A)
    change longPassSwaps f_odd ≤ n * Fintype.card A
    unfold longPassSwaps
    refine le_trans hle ?_
    rw [hm_eq]

/-- Sped-up Long Division dividing `Fin n × A ↪ Fin n × B` (`1 ≤ n`) into `A ↪ B` by halving
whenever `n` is even and subtracting `1` when odd. -/
noncomputable def fastLongDivide {A : Type u} {B : Type v} :
    {n : ℕ} → 1 ≤ n → (Fin n × A ↪ Fin n × B) → (A ↪ B)
  | n, hn, f =>
    if h2 : 2 ≤ n then
      fastLongDivide (fastLongNext_pos h2) (fastLongStep h2 f)
    else
      have h1 : n = 1 := by omega
      (finOneEquivSelf A).symm.toEmbedding.trans
        (((castFinProd h1 A).symm.toEmbedding.trans f).trans
          ((castFinProd h1 B).toEmbedding.trans (finOneEquivSelf B).toEmbedding))
termination_by n => n
decreasing_by exact fastLongNext_lt hn

/-- Exact total number of Shipshaping swaps executed across all passes of `fastLongDivide`. -/
noncomputable def fastLongDivideTotalSwaps {A : Type u} {B : Type v} [Fintype A] :
    {n : ℕ} → (Fin n × A ↪ Fin n × B) → ℕ
  | n, f =>
    if h2 : 2 ≤ n then
      fastLongStepSwaps h2 f + fastLongDivideTotalSwaps (fastLongStep h2 f)
    else 0
termination_by n => n
decreasing_by exact fastLongNext_lt (Nat.one_le_of_lt h2)

/-- **Actual `≤ 4n|A|` swap bound for sped-up Long Division**: for any `n` and finite `A`,
the total number of swaps across all passes of `fastLongDivide` is bounded by
`fastLongSwapBound n (Fintype.card A)` and hence by `4 * n * Fintype.card A`. -/
theorem fastLongDivide_totalSwaps_le {A : Type u} {B : Type v} [Fintype A] :
    ∀ {n : ℕ} (f : Fin n × A ↪ Fin n × B),
      fastLongDivideTotalSwaps f ≤ fastLongSwapBound n (Fintype.card A) ∧
      fastLongDivideTotalSwaps f ≤ 4 * n * Fintype.card A
  | n, f => by
    rw [fastLongDivideTotalSwaps]
    split_ifs with h2
    · obtain ⟨ih1, _⟩ := fastLongDivide_totalSwaps_le (fastLongStep h2 f)
      have hstep := fastLongStepSwaps_le h2 f
      have hle_sb : fastLongStepSwaps h2 f +
          fastLongDivideTotalSwaps (fastLongStep h2 f) ≤
          fastLongSwapBound n (Fintype.card A) := by
        rw [fastLongSwapBound_succ_eq h2 (Fintype.card A)]
        omega
      exact ⟨hle_sb, le_trans hle_sb (fastLongSwapBound_le_four_mul n (Fintype.card A))⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
termination_by n => n
decreasing_by exact fastLongNext_lt (Nat.one_le_of_lt h2)

/-! #### `⌈log₂ n⌉` Lower Bound on Pass Count (Section 7.4) -/

/-- Inductive reachability of suit multipliers from `n` within `p` passes of Long Division:
- Pass `0`: `n` is reachable, and every pass `p` is closed under arbitrary finite positive linear
  combinations `∑ i, r i * m i`.
- Pass `p + 1`: closed under carrying forward from pass `p` and divisor reduction
  `(k - 1) * q` for `2 ≤ k`, `1 ≤ q` with `k * q` reachable at pass `p`. -/
inductive LongPassReachable (n : ℕ) : ℕ → ℕ → Prop
  | base : LongPassReachable n 0 n
  | step {p m : ℕ} : LongPassReachable n p m → LongPassReachable n (p + 1) m
  | divisorReduce {p k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
      LongPassReachable n p (k * q) → LongPassReachable n (p + 1) ((k - 1) * q)
  | linearComb {p t : ℕ} (r m : Fin t → ℕ) :
      (∀ i : Fin t, LongPassReachable n p (m i)) →
      LongPassReachable n p (∑ i : Fin t, r i * m i)

/-- Every multiplier reachable at pass `p` yields an actual embedding `Fin m × A ↪ Fin m × B`
from `Fin n × A ↪ Fin n × B`. -/
theorem longPassReachable_sound {n p m : ℕ} {A : Type u} {B : Type v}
    (h : LongPassReachable n p m) (hf : Nonempty (Fin n × A ↪ Fin n × B)) :
    Nonempty (Fin m × A ↪ Fin m × B) := by
  induction h with
  | base => exact hf
  | step _ ih => exact ih
  | divisorReduce hk _ _ ih =>
    obtain ⟨g⟩ := ih
    exact ⟨longReduceDivisor (by omega : 1 ≤ _) g⟩
  | linearComb r _ _ ih =>
    exact ⟨pasteLinearCombination r (fun i => Classical.choice (ih i))⟩

/-- **Exponential decay invariant**: if `1 ≤ m` and `m` is reachable from `n` in `p` passes of
divisor reduction and positive linear combination pasting, then `n ≤ 2 ^ p * m`. -/
theorem longPassReachable_two_pow_mul_ge {n p m : ℕ}
    (h : LongPassReachable n p m) (hm : 1 ≤ m) :
    n ≤ 2 ^ p * m := by
  induction h with
  | base => simp
  | @step p m' _ ih =>
    have hle := ih hm
    have hpow : 2 ^ p * m' ≤ 2 ^ (p + 1) * m' := by
      calc
        2 ^ p * m' ≤ 2 * (2 ^ p * m') := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 ^ (p + 1) * m' := by rw [pow_succ', mul_assoc]
    exact le_trans hle hpow
  | @divisorReduce p k q hk hq _ ih =>
    have hkq_pos : 1 ≤ k * q := by nlinarith
    have ih' := ih hkq_pos
    have hk_le : k ≤ 2 * (k - 1) := by omega
    have hmul_le : k * q ≤ 2 * ((k - 1) * q) := by
      calc
        k * q ≤ (2 * (k - 1)) * q := Nat.mul_le_mul_right q hk_le
        _ = 2 * ((k - 1) * q) := by ring
    calc
      n ≤ 2 ^ p * (k * q) := ih'
      _ ≤ 2 ^ p * (2 * ((k - 1) * q)) := Nat.mul_le_mul_left (2 ^ p) hmul_le
      _ = 2 ^ (p + 1) * ((k - 1) * q) := by rw [pow_succ']; ring
  | @linearComb p t r m' _ ih =>
    have hex : ∃ i₀ : Fin t, 1 ≤ r i₀ * m' i₀ := by
      by_contra hnot
      push Not at hnot
      have hzero : ∀ i ∈ Finset.univ, r i * m' i = 0 := fun i _ => Nat.lt_one_iff.mp (hnot i)
      rw [Finset.sum_eq_zero hzero] at hm
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hm₀ : 1 ≤ m' i₀ := Nat.pos_of_mul_pos_left hi₀
    have hr₀ : 1 ≤ r i₀ := Nat.pos_of_mul_pos_right hi₀
    have hterm_le : m' i₀ ≤ ∑ i : Fin t, r i * m' i := by
      calc
        m' i₀ = 1 * m' i₀ := (one_mul _).symm
        _ ≤ r i₀ * m' i₀ := Nat.mul_le_mul_right (m' i₀) hr₀
        _ ≤ ∑ i : Fin t, r i * m' i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (r i * m' i)) (Finset.mem_univ i₀)
    exact le_trans (ih i₀ hm₀) (Nat.mul_le_mul_left (2 ^ p) hterm_le)

/-- **`⌈log₂ n⌉` lower bound on Long Division passes**: no combination of divisor reductions and
positive linear combination pastings can reach multiplier `1` from `n` in fewer than
`Nat.clog 2 n` Shipshaping passes. -/
theorem longPassReachable_one_clog_le {n p : ℕ}
    (h : LongPassReachable n p 1) :
    Nat.clog 2 n ≤ p := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  simpa using longPassReachable_two_pow_mul_ge h le_rfl

/-- Every positive value of `fastLongSuitSeq n t` is `LongPassReachable n t (fastLongSuitSeq n t)`,
showing that halving when even achieves the `⌈log₂ n⌉` lower bound up to a factor of `2`. -/
theorem fastLongSuitSeq_reachable {n : ℕ} (hn : 1 ≤ n) :
    ∀ t : ℕ, 1 ≤ fastLongSuitSeq n t → LongPassReachable n t (fastLongSuitSeq n t) := by
  intro t
  induction t generalizing n with
  | zero =>
    intro _
    exact LongPassReachable.base
  | succ t ih =>
    intro hpos
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have h0 : fastLongSuitSeq 1 (t + 1) = 0 := by
        rw [show t + 1 = 1 + t by omega, fastLongSuitSeq_add, fastLongSuitSeq_succ,
          fastLongSuitSeq_zero]
        have hfn1 : fastLongNext 1 = 0 := rfl
        rw [hfn1]
        clear hpos ih
        induction t with
        | zero => rfl
        | succ t iht => rw [fastLongSuitSeq_succ, iht]; rfl
      omega
    have hnext_pos : 1 ≤ fastLongNext n := fastLongNext_pos hn2
    have hrec : LongPassReachable (fastLongNext n) t (fastLongSuitSeq (fastLongNext n) t) :=
      ih hnext_pos (by
        rw [show t + 1 = 1 + t by omega, fastLongSuitSeq_add, fastLongSuitSeq_succ,
          fastLongSuitSeq_zero] at hpos
        exact hpos)
    have hlift : ∀ {a b p c : ℕ}, LongPassReachable a 1 b → LongPassReachable b p c →
        LongPassReachable a (p + 1) c := by
      intro a b p c hab hbc
      induction hbc with
      | base => exact hab
      | step _ ih' => exact LongPassReachable.step ih'
      | divisorReduce hk hq _ ih' => exact LongPassReachable.divisorReduce hk hq ih'
      | linearComb r m' _ ih' => exact LongPassReachable.linearComb r m' ih'
    have hone : LongPassReachable n 1 (fastLongNext n) := by
      by_cases hev : n % 2 = 0
      · rw [fastLongNext_even hev]
        have hkq : n = 2 * (n / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)).symm
        have hq1 : 1 ≤ n / 2 := by omega
        have hbase : LongPassReachable n 0 (2 * (n / 2)) := hkq ▸ LongPassReachable.base
        have hr := LongPassReachable.divisorReduce (by decide : 2 ≤ 2) hq1 hbase
        simpa using hr
      · rw [fastLongNext_odd hev]
        have hkq : n = n * 1 := (mul_one n).symm
        have hbase : LongPassReachable n 0 (n * 1) := hkq ▸ LongPassReachable.base
        have hr := LongPassReachable.divisorReduce hn2 (le_rfl : 1 ≤ 1) hbase
        simpa using hr
    rw [show t + 1 = 1 + t by omega, fastLongSuitSeq_add, fastLongSuitSeq_succ,
      fastLongSuitSeq_zero, show 1 + t = t + 1 by omega]
    exact hlift hone hrec

end Papers.arxiv_1504_01402
