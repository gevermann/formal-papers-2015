module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1504_01402.Shipshaping

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Division by Two, Asynchronous Confluence, and Worked $4 \times 10$ Card Tables

This module complements `Papers.arxiv_1504_01402.Shipshaping` by formalizing Sections 1
(worked example), 2.4, and 3 of Doyle and Qiu, *Division by four* (`arXiv:1504.01402v1`), proved
under standard Lean axioms:

1. **Division by Two (`n = 2`) and "Whack It in Half, Twice"**: simplified `twoShipOut` without
   Shape Up, inductive spade-acquisition characterization (`TwoAcquiresSpade`), stabilization to
   `twoLimit`, rightmost-heart selection (`twoDivide`, `twoLimit_rightmost_heart`), and repeated
   division by two (`divideFourViaTwo`).
2. **Asynchronous Confluence for $n = 2$ and Non-Confluence for $n = 3$**: single-rack asynchronous
   steps (`twoAsyncStep`, `twoAsyncStep_comm`, `twoAsyncStep_not_comm_of_disabled`), convergence of
   every asynchronous schedule for $n = 2$ under which every two-spade rack is eventually attended
   to (`twoAsync_confluent`, `twoAsync_confluent_uncountable_witness`), and an explicit finite
   counterexample on `Fin 3 × Fin 2` showing asynchronous Shipshaping fails confluence for $n = 3$
   (`threeAsync_not_confluent`).
3. **Worked $4 \times 10$ Card Example**: entry-for-entry verification of all seven configuration
   tables on a full $4 \times 10$ deck (`workedStart`, `worked_tables_match`,
   `worked_stabilizes_at_4`, `worked_limit_eq`).

## Main declarations

- `twoShipOut`, `twoLimit`, `twoLimit_rightmost_heart`, `twoDivide`, `divideFourViaTwo`,
  `twoAsyncStep`, `twoAsyncStep_comm`, `twoAsyncStep_not_comm_of_disabled`,
  `twoAsync_confluent`, `twoAsync_confluent_uncountable_witness`, `threeAsync_not_confluent`
- `workedStart`, `workedStart_bijective`, `worked_tables_match`, `worked_stabilizes_at_4`,
  `worked_limit_eq`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 1 (The gist of it): `workedStart`, `workedTable2`–`workedFinalTable`,
    `worked_tables_match`, `worked_stabilizes_at_4`, `worked_limit_eq`.
  - Section 2.4 (Whack it in half, twice): `divideFourViaTwo`.
  - Section 3 (Division by two): `twoShipOut`, `twoLimit`,
    `twoLimit_rightmost_heart`, `twoDivide`, `twoAsyncStep`, `twoAsyncStep_comm`,
    `twoAsyncStep_not_comm_of_disabled`, `twoAsync_confluent`, `threeAsync_not_confluent`.
-/

public section

namespace Papers.arxiv_1504_01402

open Function

universe u v

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by omega
private theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private theorem swap_comm_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : α) :
    Equiv.swap a b (Equiv.swap c d x) = Equiv.swap c d (Equiv.swap a b x) := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all

/-! ### 3. Division by Two, Asynchronous Confluence, and Non-Confluence for $n = 3$ -/

/-- Card swap for division by two (`n = 2`, no Shape Up). -/
noncomputable def twoCardSwap {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) (c : Fin 2 × B) : Fin 2 × B := by
  classical
  exact if hc : c.1 = 0 then
    if h : ∃ r : A, f (1, r) = (0, c.2) ∧ (f (0, r)).1 = 0 then (1, (f (0, h.choose)).2) else c
  else if h : ∃ r : A, f (0, r) = (0, c.2) ∧ (f (1, r)).1 = 0 then f (1, h.choose) else c

private theorem twoCardSwap_bad {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) {r : A} {x y : B}
    (h0 : f (0, r) = (0, x)) (h1 : f (1, r) = (0, y)) :
    twoCardSwap f (0, y) = ((1 : Fin 2), x) := by
  classical
  have hex : ∃ r' : A, f (1, r') = (0, y) ∧ (f (0, r')).1 = 0 := ⟨r, h1, by rw [h0]⟩
  unfold twoCardSwap; simp only [↓reduceDIte, hex]
  have hr : hex.choose = r := (Prod.ext_iff.mp (hf (hex.choose_spec.1.trans h1.symm))).2
  rw [hr, h0]

private theorem twoCardSwap_target {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) {r : A} {x y : B}
    (h0 : f (0, r) = (0, x)) (h1 : f (1, r) = (0, y)) :
    twoCardSwap f ((1 : Fin 2), x) = (0, y) := by
  classical
  have hex : ∃ r' : A, f (0, r') = (0, x) ∧ (f (1, r')).1 = 0 := ⟨r, h0, by rw [h1]⟩
  have h10 : ((1 : Fin 2), x).1 ≠ 0 := fin2_one_ne_zero
  unfold twoCardSwap; rw [dite_eq_right h10, dite_eq_left hex]
  have hr : hex.choose = r := (Prod.ext_iff.mp (hf (hex.choose_spec.1.trans h0.symm))).2
  rw [hr, h1]

private theorem twoCardSwap_good {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) {r : A} {x : B}
    (h0 : f (0, r) = (0, x)) : twoCardSwap f (0, x) = (0, x) := by
  classical
  have hnot : ¬ ∃ r' : A, f (1, r') = (0, x) ∧ (f (0, r')).1 = 0 := by
    rintro ⟨r', h1, _⟩; exact fin2_one_ne_zero (Prod.ext_iff.mp (hf (h1.trans h0.symm))).1
  unfold twoCardSwap; simp only [↓reduceDIte, hnot]

theorem twoCardSwap_involutive {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) : Involutive (twoCardSwap f) := by
  classical
  rintro ⟨s, x⟩; rcases fin2_cases s with rfl | rfl
  · by_cases hex : ∃ r : A, f (1, r) = (0, x) ∧ (f (0, r)).1 = 0
    · obtain ⟨r, h1, h0f⟩ := hex; have h0 : f (0, r) = (0, (f (0, r)).2) := Prod.ext h0f rfl
      rw [twoCardSwap_bad hf h0 h1, twoCardSwap_target hf h0 h1]
    · have hfx : twoCardSwap f (0, x) = (0, x) := by
        unfold twoCardSwap; simp only [↓reduceDIte, hex]
      rw [hfx, hfx]
  · by_cases hex : ∃ r : A, f (0, r) = (0, x) ∧ (f (1, r)).1 = 0
    · obtain ⟨r, h0, h1f⟩ := hex; have h1 : f (1, r) = (0, (f (1, r)).2) := Prod.ext h1f rfl
      rw [twoCardSwap_target hf h0 h1, twoCardSwap_bad hf h0 h1]
    · have h10 : ((1 : Fin 2), x).1 ≠ 0 := fin2_one_ne_zero
      have hfx : twoCardSwap f ((1 : Fin 2), x) = ((1 : Fin 2), x) := by
        unfold twoCardSwap; exact (dite_eq_right h10).trans (dite_eq_right hex)
      rw [hfx, hfx]

/-- Synchronous Ship Out round for `n = 2` (without Shape Up). -/
@[expose] noncomputable def twoShipOut {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) : Fin 2 × A → Fin 2 × B := twoCardSwap f ∘ f

@[simp] theorem twoShipOut_apply {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) (p : Fin 2 × A) : twoShipOut f p = twoCardSwap f (f p) := rfl

theorem twoShipOut_injective {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) : Injective (twoShipOut f) :=
  (twoCardSwap_involutive hf).injective.comp hf

/-- Synchronous sequence for `n = 2`. -/
@[expose] noncomputable def twoSeq {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) : ℕ → Fin 2 × A → Fin 2 × B
  | 0 => f | k + 1 => twoShipOut (twoSeq f k)

@[simp] theorem twoSeq_zero {A : Type u} {B : Type v} (f : Fin 2 × A → Fin 2 × B) :
    twoSeq f 0 = f := rfl

@[simp] theorem twoSeq_succ {A : Type u} {B : Type v} (f : Fin 2 × A → Fin 2 × B) (k : ℕ) :
    twoSeq f (k + 1) = twoShipOut (twoSeq f k) := rfl

theorem twoSeq_injective {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) (k : ℕ) : Injective (twoSeq f k) := by
  induction k with | zero => exact hf | succ k ih => exact twoShipOut_injective ih

/-- Single-rack asynchronous Ship Out permutation for `n = 2`. -/
noncomputable def twoAsyncSwap {A : Type u} {B : Type v}
    (r : A) (f : Fin 2 × A → Fin 2 × B) : Equiv.Perm (Fin 2 × B) := by
  classical
  exact if (f (0, r)).1 = 0 ∧ (f (1, r)).1 = 0 then
    Equiv.swap (f (1, r)) (1, (f (0, r)).2) else Equiv.refl _

/-- Single-rack asynchronous Ship Out step `twoAsyncStep r f` for `n = 2`. -/
noncomputable def twoAsyncStep {A : Type u} {B : Type v}
    (r : A) (f : Fin 2 × A → Fin 2 × B) : Fin 2 × A → Fin 2 × B :=
  twoAsyncSwap r f ∘ f

theorem twoAsyncStep_injective {A : Type u} {B : Type v}
    (r : A) {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) : Injective (twoAsyncStep r f) :=
  (twoAsyncSwap r f).injective.comp hf

theorem twoAsyncStep_of_not {A : Type u} {B : Type v}
    (r : A) {f : Fin 2 × A → Fin 2 × B} (h : ¬ ((f (0, r)).1 = 0 ∧ (f (1, r)).1 = 0)) :
    twoAsyncStep r f = f := by
  classical
  funext p; simp [twoAsyncStep, twoAsyncSwap, h]

theorem twoAsyncStep_comm {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) {r₁ r₂ : A}
    (h₁ : (f (0, r₁)).1 = 0 ∧ (f (1, r₁)).1 = 0)
    (h₂ : (f (0, r₂)).1 = 0 ∧ (f (1, r₂)).1 = 0) :
    twoAsyncStep r₁ (twoAsyncStep r₂ f) = twoAsyncStep r₂ (twoAsyncStep r₁ f) := by
  classical
  by_cases hr : r₁ = r₂
  · subst hr; rfl
  · have h00 : f (0, r₁) ≠ f (0, r₂) := fun heq => hr (Prod.ext_iff.mp (hf heq)).2
    have h11 : f (1, r₁) ≠ f (1, r₂) := fun heq => hr (Prod.ext_iff.mp (hf heq)).2
    have h01 : f (0, r₁) ≠ f (1, r₂) := fun heq => fin2_zero_ne_one (Prod.ext_iff.mp (hf heq)).1
    have h10 : f (1, r₁) ≠ f (0, r₂) := fun heq => fin2_one_ne_zero (Prod.ext_iff.mp (hf heq)).1
    have h01' : f (0, r₁) ≠ ((1 : Fin 2), (f (0, r₂)).2) := fun heq =>
      fin2_one_ne_zero ((congrArg Prod.fst heq).symm.trans h₁.1)
    have h11' : f (1, r₁) ≠ ((1 : Fin 2), (f (0, r₂)).2) := fun heq =>
      fin2_one_ne_zero ((congrArg Prod.fst heq).symm.trans h₁.2)
    have h02' : f (0, r₂) ≠ ((1 : Fin 2), (f (0, r₁)).2) := fun heq =>
      fin2_one_ne_zero ((congrArg Prod.fst heq).symm.trans h₂.1)
    have h12' : f (1, r₂) ≠ ((1 : Fin 2), (f (0, r₁)).2) := fun heq =>
      fin2_one_ne_zero ((congrArg Prod.fst heq).symm.trans h₂.2)
    have hx : ((1 : Fin 2), (f (0, r₁)).2) ≠ ((1 : Fin 2), (f (0, r₂)).2) := fun heq =>
      h00 (Prod.ext (h₁.1.trans h₂.1.symm) (Prod.ext_iff.mp heq).2)
    have hsw2 : twoAsyncSwap r₂ f = Equiv.swap (f (1, r₂)) ((1 : Fin 2), (f (0, r₂)).2) :=
      ite_eq_left h₂
    have hsw1 : twoAsyncSwap r₁ f = Equiv.swap (f (1, r₁)) ((1 : Fin 2), (f (0, r₁)).2) :=
      ite_eq_left h₁
    have h2_0 : twoAsyncStep r₂ f (0, r₁) = f (0, r₁) := by
      rw [twoAsyncStep, Function.comp_apply, hsw2]; exact Equiv.swap_apply_of_ne_of_ne h01 h01'
    have h2_1 : twoAsyncStep r₂ f (1, r₁) = f (1, r₁) := by
      rw [twoAsyncStep, Function.comp_apply, hsw2]; exact Equiv.swap_apply_of_ne_of_ne h11 h11'
    have h1_0 : twoAsyncStep r₁ f (0, r₂) = f (0, r₂) := by
      rw [twoAsyncStep, Function.comp_apply, hsw1]; exact Equiv.swap_apply_of_ne_of_ne h10.symm h02'
    have h1_1 : twoAsyncStep r₁ f (1, r₂) = f (1, r₂) := by
      rw [twoAsyncStep, Function.comp_apply, hsw1]; exact Equiv.swap_apply_of_ne_of_ne h11.symm h12'
    have hsw1' : twoAsyncSwap r₁ (twoAsyncStep r₂ f) =
        Equiv.swap (f (1, r₁)) ((1 : Fin 2), (f (0, r₁)).2) := by
      unfold twoAsyncSwap; rw [h2_0, h2_1]; exact ite_eq_left h₁
    have hsw2' : twoAsyncSwap r₂ (twoAsyncStep r₁ f) =
        Equiv.swap (f (1, r₂)) ((1 : Fin 2), (f (0, r₂)).2) := by
      unfold twoAsyncSwap; rw [h1_0, h1_1]; exact ite_eq_left h₂
    funext p
    change twoAsyncSwap r₁ (twoAsyncStep r₂ f) (twoAsyncStep r₂ f p) =
      twoAsyncSwap r₂ (twoAsyncStep r₁ f) (twoAsyncStep r₁ f p)
    rw [hsw1', hsw2', twoAsyncStep, Function.comp_apply, twoAsyncStep, Function.comp_apply,
      hsw2, hsw1]
    exact swap_comm_disjoint h11 h11' h12'.symm hx (f p)

/-- Single-rack steps need not commute in one step if one rack is initially disabled. -/
theorem twoAsyncStep_not_comm_of_disabled :
    ∃ f : Fin 2 × Fin 2 → Fin 2 × Fin 3,
      Injective f ∧ twoAsyncStep 0 (twoAsyncStep 1 f) ≠ twoAsyncStep 1 (twoAsyncStep 0 f) := by
  classical
  let f : Fin 2 × Fin 2 → Fin 2 × Fin 3 := fun
    | (0, 0) => (0, 2) | (1, 0) => (1, 0) | (0, 1) => (0, 0) | (1, 1) => (0, 1)
  have hinj : Injective f := by intro a b; decide +revert
  refine ⟨f, hinj, fun heq => ?_⟩
  have h10 := congrFun heq (1, 0)
  have hdis0 : ¬ ((f (0, 0)).1 = 0 ∧ (f (1, 0)).1 = 0) := by decide
  have hen1 : (f (0, 1)).1 = 0 ∧ (f (1, 1)).1 = 0 := by decide
  rw [twoAsyncStep_of_not 0 hdis0] at h10
  have hsw1 : twoAsyncSwap 1 f = Equiv.swap (f (1, 1)) ((1 : Fin 2), (f (0, 1)).2) := by
    unfold twoAsyncSwap; rw [ite_eq_left hen1]; congr 1; exact Subsingleton.elim _ _
  have h21 : twoAsyncStep 1 f (1, 0) = (0, 1) := by
    rw [twoAsyncStep, Function.comp_apply, hsw1]
    exact Equiv.swap_apply_right (f (1, 1)) ((1 : Fin 2), (f (0, 1)).2)
  have h20 : twoAsyncStep 1 f (0, 0) = (0, 2) := by
    rw [twoAsyncStep, Function.comp_apply, hsw1]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hen0' : ((twoAsyncStep 1 f) (0, 0)).1 = 0 ∧ ((twoAsyncStep 1 f) (1, 0)).1 = 0 := by
    rw [h20, h21]; decide
  have hsw0' : twoAsyncSwap 0 (twoAsyncStep 1 f) =
      Equiv.swap (twoAsyncStep 1 f (1, 0)) ((1 : Fin 2), (twoAsyncStep 1 f (0, 0)).2) := by
    unfold twoAsyncSwap; rw [ite_eq_left hen0']; congr 1; exact Subsingleton.elim _ _
  have hLHS : twoAsyncStep 0 (twoAsyncStep 1 f) (1, 0) = ((1 : Fin 2), 2) := by
    rw [twoAsyncStep, Function.comp_apply, hsw0', h21]
    exact (Equiv.swap_apply_left (0, 1) ((1 : Fin 2), (twoAsyncStep 1 f (0, 0)).2)).trans
      (Prod.ext rfl (Prod.ext_iff.mp h20).2)
  rw [hLHS, h21] at h10; exact absurd h10 (by decide)

/-- Inductive characterization of spots `(j, r)` acquiring a spade `(0, x)` under `n = 2`. -/
inductive TwoAcquiresSpade {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) : Fin 2 × A → B → Prop
  | base {j : Fin 2} {r : A} {x : B} : f (j, r) = (0, x) → TwoAcquiresSpade f (j, r) x
  | swap {j : Fin 2} {r r' : A} {x y : B} :
      f (j, r) = (1, x) → TwoAcquiresSpade f (0, r') x → TwoAcquiresSpade f (1, r') y →
      TwoAcquiresSpade f (j, r) y

/-- Canonical limiting map for `n = 2` determined purely by `f` and `TwoAcquiresSpade f`. -/
noncomputable def twoCanonicalLimit {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) : Fin 2 × A → Fin 2 × B
  | (0, r) => by
    classical
    exact if h : ∃ x : B, TwoAcquiresSpade f (0, r) x then (0, h.choose) else f (0, r)
  | (1, r) => by
    classical
    exact if h : ∃ x y : B, TwoAcquiresSpade f (0, r) x ∧ TwoAcquiresSpade f (1, r) y then
      (1, h.choose)
    else if h' : ∃ y : B, TwoAcquiresSpade f (1, r) y then (0, h'.choose) else f (1, r)

private theorem twoExec_converges {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B}
    (seq : ℕ → Fin 2 × A → Fin 2 × B) (fired : ℕ → A → Prop)
    (h0 : seq 0 = f) (hinj : ∀ k, Injective (seq k))
    (hstep_fired : ∀ k r x y, fired k r → seq k (0, r) = (0, x) → seq k (1, r) = (0, y) →
      seq (k + 1) (0, r) = (0, x) ∧ seq (k + 1) (1, r) = ((1 : Fin 2), x))
    (hstep_swap : ∀ k p, seq (k + 1) p ≠ seq k p →
      ∃ r x y, fired k r ∧ seq k (0, r) = (0, x) ∧ seq k (1, r) = (0, y) ∧
        ((p = ((1 : Fin 2), r) ∧ seq (k + 1) p = ((1 : Fin 2), x)) ∨
          (seq k p = ((1 : Fin 2), x) ∧ seq (k + 1) p = (0, y))))
    (hstep_acquire : ∀ k r x y p, fired k r → seq k (0, r) = (0, x) → seq k (1, r) = (0, y) →
      seq k p = ((1 : Fin 2), x) → seq (k + 1) p = (0, y))
    (hfair : ∀ k r, (seq k (0, r)).1 = 0 → (seq k (1, r)).1 = 0 → ∃ m ≥ k, fired m r) :
    ∀ p : Fin 2 × A, ∃ K : ℕ, ∀ k ≥ K, seq k p = twoCanonicalLimit f p := by
  classical
  have hzero_stable : ∀ {k m : ℕ}, k ≤ m → ∀ {r : A} {x : B},
      seq k (0, r) = (0, x) → seq m (0, r) = (0, x) := by
    intro k m hkm r x hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with | zero => simpa using hk | succ d ih =>
      have hkd := ih (Nat.le_add_right k d)
      by_cases heq : seq (k + d + 1) (0, r) = seq (k + d) (0, r)
      · exact heq.trans hkd
      · obtain ⟨_, _, _, _, _, _, ⟨hp, _⟩ | ⟨h1x, _⟩⟩ := hstep_swap (k + d) (0, r) heq
        · exact absurd (Prod.ext_iff.mp hp).1 fin2_zero_ne_one
        · rw [hkd] at h1x; exact absurd (Prod.ext_iff.mp h1x).1 fin2_zero_ne_one
  have hone_locked : ∀ {k m : ℕ}, k ≤ m → ∀ {r : A} {x : B},
      seq k (0, r) = (0, x) → seq k (1, r) = ((1 : Fin 2), x) →
      seq m (1, r) = ((1 : Fin 2), x) := by
    intro k m hkm r x h0k h1k; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with | zero => simpa using h1k | succ d ih =>
      have hle := Nat.le_add_right k d; have h0d := hzero_stable hle h0k; have h1d := ih hle
      by_cases heq : seq (k + d + 1) (1, r) = seq (k + d) (1, r)
      · exact heq.trans h1d
      · obtain ⟨r', _, _, _, h0', h1', ⟨hp, _⟩ | ⟨h1x, _⟩⟩ := hstep_swap (k + d) (1, r) heq
        · rcases (Prod.ext_iff.mp hp).2 with rfl
          rw [h1d] at h1'; exact absurd (Prod.ext_iff.mp h1').1 fin2_one_ne_zero
        · rw [h1d] at h1x; have hx : x = _ := congrArg (fun q : Fin 2 × B => q.2) h1x
          have hr : r' = r := (Prod.ext_iff.mp (hinj (k + d) (h0'.trans (hx ▸ h0d.symm)))).2
          rw [hr, h1d] at h1'; exact absurd (Prod.ext_iff.mp h1').1 fin2_one_ne_zero
  have hone_spade : ∀ {k m : ℕ}, k ≤ m → ∀ {r : A} {y : B},
      seq k (1, r) = (0, y) → seq m (1, r) = (0, y) ∨
      ∃ k' ≥ k, ∃ x : B, k' + 1 ≤ m ∧ fired k' r ∧
        seq k' (0, r) = (0, x) ∧ seq k' (1, r) = (0, y) ∧
        ∀ t ≥ k' + 1, seq t (0, r) = (0, x) ∧ seq t (1, r) = ((1 : Fin 2), x) := by
    intro k m hkm r y hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with | zero => exact Or.inl (by simpa using hk) | succ d ih =>
      rcases ih (Nat.le_add_right k d) with h0d | ⟨k', hk', x, hk'm, hfir, h0', h1', hlock⟩
      · by_cases heq : seq (k + d + 1) (1, r) = seq (k + d) (1, r)
        · exact Or.inl (heq.trans h0d)
        · obtain ⟨r', x', y', hfir, h0', h1', hcase⟩ := hstep_swap (k + d) (1, r) heq
          rcases hcase with ⟨hp, _⟩ | ⟨h1x, _⟩
          · have hr : r = r' := (Prod.ext_iff.mp hp).2
            have hy' : y' = y := (Prod.ext_iff.mp ((hr ▸ h1').symm.trans h0d)).2
            obtain ⟨h0_next, h1_next⟩ := hstep_fired (k + d) r' x' y' hfir h0' h1'
            exact Or.inr ⟨k + d, Nat.le_add_right k d, x', le_rfl, hr ▸ hfir, hr ▸ h0',
              hr ▸ hy' ▸ h1', fun t ht =>
                ⟨hzero_stable ht (hr ▸ h0_next), hone_locked ht (hr ▸ h0_next) (hr ▸ h1_next)⟩⟩
          · rw [h0d] at h1x; exact absurd (Prod.ext_iff.mp h1x).1 fin2_zero_ne_one
      · exact Or.inr ⟨k', hk', x, Nat.le_succ_of_le hk'm, hfir, h0', h1', hlock⟩
  have hheart_fire : ∀ {k' : ℕ} {r' : A} {x y : B} {p : Fin 2 × A},
      f p = ((1 : Fin 2), x) → fired k' r' → seq k' (0, r') = (0, x) → seq k' (1, r') = (0, y) →
      seq (k' + 1) p = (0, y) := by
    intro k' r' x y p hp hfir h0' h1'
    apply hstep_acquire k' r' x y p hfir h0' h1'; by_contra hne
    have hstep_ne : ∃ t < k', seq t p = ((1 : Fin 2), x) ∧ seq (t + 1) p ≠ ((1 : Fin 2), x) := by
      clear hfir h0' h1'; induction k' with
      | zero => exact absurd (h0 ▸ hp) hne
      | succ k' ih =>
        by_cases hk' : seq k' p = ((1 : Fin 2), x)
        · exact ⟨k', Nat.lt_succ_self k', hk', hne⟩
        · obtain ⟨t, ht, htp, htp1⟩ := ih hk'; exact ⟨t, Nat.lt_succ_of_lt ht, htp, htp1⟩
    obtain ⟨t, ht, htp, htp1⟩ := hstep_ne
    obtain ⟨r'', x'', y'', hfir'', h0'', h1'', ⟨hp'', _⟩ | ⟨h1x'', _⟩⟩ :=
      hstep_swap t p (htp.symm ▸ htp1)
    · rw [hp'', h1''] at htp; exact absurd (congrArg Prod.fst htp) fin2_zero_ne_one
    · rw [htp] at h1x''; rcases congrArg (fun q : Fin 2 × B => q.2) h1x'' with rfl
      rcases (Prod.ext_iff.mp (hinj k' ((hzero_stable (Nat.le_of_lt ht) h0'').trans h0'.symm))).2
        with rfl
      obtain ⟨h0_next, h1_next⟩ := hstep_fired t r'' x y'' hfir'' h0'' h1''
      rw [hone_locked ht h0_next h1_next] at h1'
      exact absurd (congrArg Prod.fst h1') fin2_one_ne_zero
  have hsound : ∀ {p : Fin 2 × A} {x : B}, TwoAcquiresSpade f p x → ∃ k : ℕ, seq k p = (0, x) := by
    intro p x hacq; induction hacq with
    | base h => exact ⟨0, h0 ▸ h⟩
    | @swap j r r' x y hp h0a h1a ih0 ih1 =>
      obtain ⟨k₀, hk₀⟩ := ih0; obtain ⟨k₁, hk₁⟩ := ih1; set M := max k₀ k₁
      rcases hone_spade (le_max_right k₀ k₁) hk₁ with hM1 | ⟨k', _, x', _, hfir', h0', h1', _⟩
      · have hM0 : seq M (0, r') = (0, x) := hzero_stable (le_max_left k₀ k₁) hk₀
        obtain ⟨m, hMm, hfirm⟩ := hfair M r' (by rw [hM0]) (by rw [hM1])
        have hm0 : seq m (0, r') = (0, x) := hzero_stable hMm hM0
        rcases hone_spade hMm hM1 with hm1 | ⟨k', _, x', _, hfir', h0', h1', _⟩
        · exact ⟨m + 1, hheart_fire hp hfirm hm0 hm1⟩
        · have hx : x = x' := congrArg (fun q : Fin 2 × B => q.2)
            ((hzero_stable (le_max_left k₀ k') hk₀).symm.trans
              (hzero_stable (le_max_right k₀ k') h0'))
          exact ⟨k' + 1, hheart_fire hp hfir' (hx ▸ h0') h1'⟩
      · have hx : x = x' := congrArg (fun q : Fin 2 × B => q.2)
          ((hzero_stable (le_max_left k₀ k') hk₀).symm.trans
            (hzero_stable (le_max_right k₀ k') h0'))
        exact ⟨k' + 1, hheart_fire hp hfir' (hx ▸ h0') h1'⟩
  have heq_one_imp : ∀ {k : ℕ} {p : Fin 2 × A} {x : B}, seq k p = ((1 : Fin 2), x) →
      f p = ((1 : Fin 2), x) ∨
        ∃ t < k, fired t p.2 ∧ p = ((1 : Fin 2), p.2) ∧ seq t (0, p.2) = (0, x) := by
    intro k; induction k with
    | zero => intro p x hp; exact Or.inl (h0 ▸ hp)
    | succ k ih =>
      intro p x hkp; by_cases hk : seq k p = ((1 : Fin 2), x)
      · rcases ih hk with hfp | ⟨t, ht, hfir, hp1, h0t⟩
        · exact Or.inl hfp
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hfir, hp1, h0t⟩
      · obtain ⟨r, x', _, hfir, h0', _, ⟨hp1, h1x⟩ | ⟨_, h0y⟩⟩ :=
          hstep_swap k p (hkp ▸ fun h => hk h.symm)
        · rw [hkp] at h1x; have hx : x = x' := congrArg (fun q : Fin 2 × B => q.2) h1x
          cases hp1; exact Or.inr ⟨k, Nat.lt_succ_self k, hfir, rfl, hx ▸ h0'⟩
        · rw [hkp] at h0y; exact absurd (congrArg Prod.fst h0y) fin2_one_ne_zero
  have hcomp : ∀ (k : ℕ) (p : Fin 2 × A) (x : B), seq k p = (0, x) → TwoAcquiresSpade f p x := by
    intro k; induction k with
    | zero => intro p x hp; exact TwoAcquiresSpade.base (h0 ▸ hp)
    | succ k ih =>
      intro p x hkp; by_cases hk : seq k p = (0, x)
      · exact ih p x hk
      · obtain ⟨r', x', y', _, h0', h1', ⟨_, h1x⟩ | ⟨h1x, h0y⟩⟩ :=
          hstep_swap k p (hkp ▸ fun h => hk h.symm)
        · rw [hkp] at h1x; exact absurd (congrArg Prod.fst h1x) fin2_zero_ne_one
        · rw [hkp] at h0y; rcases congrArg (fun q : Fin 2 × B => q.2) h0y with rfl
          rcases heq_one_imp h1x with hfp | ⟨t, ht, _, hp1, h0t⟩
          · exact TwoAcquiresSpade.swap hfp (ih (0, r') x' h0') (ih (1, r') x h1')
          · have hr : p.2 = r' := (Prod.ext_iff.mp
              (hinj k ((hzero_stable (Nat.le_of_lt ht) h0t).trans h0'.symm))).2
            rw [hp1, hr] at h1x; rw [h1x] at h1'
            exact absurd (congrArg Prod.fst h1') fin2_one_ne_zero
  rintro ⟨j, r⟩; rcases fin2_cases j with rfl | rfl
  · by_cases hex : ∃ x : B, TwoAcquiresSpade f (0, r) x
    · have hlim : twoCanonicalLimit f (0, r) = (0, hex.choose) := dite_eq_left hex
      obtain ⟨k₀, hk₀⟩ := hsound hex.choose_spec
      exact ⟨k₀, fun k hk => hlim ▸ hzero_stable hk hk₀⟩
    · have hlim : twoCanonicalLimit f (0, r) = f (0, r) := dite_eq_right hex
      suffices ∀ k, seq k (0, r) = f (0, r) from ⟨0, fun k _ => hlim ▸ this k⟩
      intro k; induction k with | zero => exact h0 ▸ rfl | succ k ih =>
        by_cases heq : seq (k + 1) (0, r) = seq k (0, r)
        · exact heq.trans ih
        · obtain ⟨_, _, y', _, _, _, ⟨hp, _⟩ | ⟨_, h0y⟩⟩ := hstep_swap k (0, r) heq
          · exact absurd (Prod.ext_iff.mp hp).1 fin2_zero_ne_one
          · exact absurd ⟨y', hcomp (k + 1) (0, r) y' h0y⟩ hex
  · by_cases hboth : ∃ x y : B, TwoAcquiresSpade f (0, r) x ∧ TwoAcquiresSpade f (1, r) y
    · have hlim : twoCanonicalLimit f (1, r) = ((1 : Fin 2), hboth.choose) := dite_eq_left hboth
      obtain ⟨y, hx, hy⟩ := hboth.choose_spec
      obtain ⟨k₀, hk₀⟩ := hsound hx; obtain ⟨k₁, hk₁⟩ := hsound hy; set M := max k₀ k₁
      rcases hone_spade (le_max_right k₀ k₁) hk₁ with hM1 | ⟨k', _, x', _, _, h0', _, hlock⟩
      · have hM0 : seq M (0, r) = (0, hboth.choose) := hzero_stable (le_max_left k₀ k₁) hk₀
        obtain ⟨m, hMm, hfirm⟩ := hfair M r (by rw [hM0]) (by rw [hM1])
        have hm0 : seq m (0, r) = (0, hboth.choose) := hzero_stable hMm hM0
        rcases hone_spade hMm hM1 with hm1 | ⟨k', _, x', _, _, h0', _, hlock⟩
        · obtain ⟨h0_next, h1_next⟩ := hstep_fired m r hboth.choose y hfirm hm0 hm1
          exact ⟨m + 1, fun k hk => hlim ▸ hone_locked hk h0_next h1_next⟩
        · have hx' : hboth.choose = x' := congrArg (fun q : Fin 2 × B => q.2)
            ((hzero_stable (le_max_left k₀ k') hk₀).symm.trans
              (hzero_stable (le_max_right k₀ k') h0'))
          exact ⟨k' + 1, fun k hk => by rw [hlim, hx', (hlock k hk).2]⟩
      · have hx' : hboth.choose = x' := congrArg (fun q : Fin 2 × B => q.2)
          ((hzero_stable (le_max_left k₀ k') hk₀).symm.trans
            (hzero_stable (le_max_right k₀ k') h0'))
        exact ⟨k' + 1, fun k hk => by rw [hlim, hx', (hlock k hk).2]⟩
    · by_cases hone : ∃ y : B, TwoAcquiresSpade f (1, r) y
      · have hlim : twoCanonicalLimit f (1, r) = (0, hone.choose) :=
          (dite_eq_right hboth).trans (dite_eq_left hone)
        obtain ⟨k₁, hk₁⟩ := hsound hone.choose_spec; refine ⟨k₁, fun k hk => ?_⟩; rw [hlim]
        rcases hone_spade hk hk₁ with hk1 | ⟨k', _, x', _, _, h0', h1', _⟩
        · exact hk1
        · exact absurd ⟨x', hone.choose, hcomp k' (0, r) x' h0', hcomp k' (1, r) hone.choose h1'⟩
            hboth
      · have hlim : twoCanonicalLimit f (1, r) = f (1, r) :=
          (dite_eq_right hboth).trans (dite_eq_right hone)
        suffices ∀ k, seq k (1, r) = f (1, r) from ⟨0, fun k _ => hlim ▸ this k⟩
        intro k; induction k with | zero => exact h0 ▸ rfl | succ k ih =>
          by_cases heq : seq (k + 1) (1, r) = seq k (1, r)
          · exact heq.trans ih
          · obtain ⟨r', _, y', _, _, h1', ⟨hp, _⟩ | ⟨_, h0y⟩⟩ := hstep_swap k (1, r) heq
            · have hr : r' = r := (Prod.ext_iff.mp hp).2.symm
              exact absurd ⟨y', hcomp k (1, r) y' (hr ▸ h1')⟩ hone
            · exact absurd ⟨y', hcomp (k + 1) (1, r) y' h0y⟩ hone

private theorem twoSeq_converges {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) :
    ∀ p : Fin 2 × A, ∃ K : ℕ, ∀ k ≥ K, twoSeq f k p = twoCanonicalLimit f p := by
  refine twoExec_converges (twoSeq f)
    (fun k r => (twoSeq f k (0, r)).1 = 0 ∧ (twoSeq f k (1, r)).1 = 0)
    rfl (twoSeq_injective hf) ?_ ?_ ?_ (fun k r h0 h1 => ⟨k, le_rfl, h0, h1⟩)
  · intro k r x y _ h0 h1; have hginj := twoSeq_injective hf k
    exact ⟨by rw [twoSeq_succ, twoShipOut_apply, h0, twoCardSwap_good hginj h0],
      by rw [twoSeq_succ, twoShipOut_apply, h1, twoCardSwap_bad hginj h0 h1]⟩
  · intro k p hne; set g := twoSeq f k; have hginj := twoSeq_injective hf k
    rcases fin2_cases (g p).1 with hg0 | hg1
    · have hgp : g p = (0, (g p).2) := Prod.ext hg0 rfl
      by_cases hex : ∃ r : A, g (1, r) = (0, (g p).2) ∧ (g (0, r)).1 = 0
      · obtain ⟨r, h1, h0f⟩ := hex; have h0 : g (0, r) = (0, (g (0, r)).2) := Prod.ext h0f rfl
        refine ⟨r, (g (0, r)).2, (g p).2, ⟨h0f, by rw [h1]⟩, h0, h1,
          Or.inl ⟨hginj (hgp.trans h1.symm), ?_⟩⟩
        change twoCardSwap g (g p) = ((1 : Fin 2), (g (0, r)).2)
        rw [hgp, twoCardSwap_bad hginj h0 h1]
      · have hfix : twoCardSwap g (g p) = g p := by rw [hgp]; exact dite_eq_right hex
        exact absurd hfix hne
    · have hgp : g p = ((1 : Fin 2), (g p).2) := Prod.ext hg1 rfl
      by_cases hex : ∃ r : A, g (0, r) = (0, (g p).2) ∧ (g (1, r)).1 = 0
      · obtain ⟨r, h0, h1f⟩ := hex; have h1 : g (1, r) = (0, (g (1, r)).2) := Prod.ext h1f rfl
        refine ⟨r, (g p).2, (g (1, r)).2, ⟨by rw [h0], h1f⟩, h0, h1, Or.inr ⟨hgp, ?_⟩⟩
        change twoCardSwap g (g p) = (0, (g (1, r)).2)
        rw [hgp, twoCardSwap_target hginj h0 h1]
      · have h10 : ((1 : Fin 2), (g p).2).1 ≠ 0 := fin2_one_ne_zero
        have hfix : twoCardSwap g (g p) = g p := by
          rw [hgp]; unfold twoCardSwap; exact (dite_eq_right h10).trans (dite_eq_right hex)
        exact absurd hfix hne
  · intro k r x y p _ h0 h1 hp
    rw [twoSeq_succ, twoShipOut_apply, hp, twoCardSwap_target (twoSeq_injective hf k) h0 h1]

theorem twoSeq_eventually_const {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) :
    ∀ p : Fin 2 × A, ∃ K : ℕ, ∀ k ≥ K, twoSeq f k p = twoSeq f K p := by
  intro p; obtain ⟨K, hK⟩ := twoSeq_converges hf p
  exact ⟨K, fun k hk => (hK k hk).trans (hK K le_rfl).symm⟩

/-- Limiting embedding of Shipshaping for `n = 2`. -/
noncomputable def twoLimit {A : Type u} {B : Type v}
    (f : Fin 2 × A ↪ Fin 2 × B) : Fin 2 × A ↪ Fin 2 × B where
  toFun := twoCanonicalLimit f
  inj' p₁ p₂ heq := by
    obtain ⟨K₁, hK₁⟩ := twoSeq_converges f.injective p₁
    obtain ⟨K₂, hK₂⟩ := twoSeq_converges f.injective p₂
    exact twoSeq_injective f.injective (max K₁ K₂)
      ((hK₁ _ (le_max_left _ _)).trans (heq.trans (hK₂ _ (le_max_right _ _)).symm))

theorem twoLimit_not_both_spades {A : Type u} {B : Type v}
    (f : Fin 2 × A ↪ Fin 2 × B) (r : A) :
    ¬ ((twoLimit f (0, r)).1 = 0 ∧ (twoLimit f (1, r)).1 = 0) := by
  classical
  rintro ⟨h0, h1⟩
  have ha0 : ∃ x : B, TwoAcquiresSpade f (0, r) x := by
    by_cases hex : ∃ x : B, TwoAcquiresSpade f (0, r) x
    · exact hex
    · have hlim : twoLimit f (0, r) = f (0, r) := dite_eq_right hex
      rw [hlim] at h0; exact ⟨(f (0, r)).2, TwoAcquiresSpade.base (Prod.ext h0 rfl)⟩
  have hn_both : ¬ ∃ x y : B, TwoAcquiresSpade f (0, r) x ∧ TwoAcquiresSpade f (1, r) y := by
    intro hboth
    have hlim : twoLimit f (1, r) = ((1 : Fin 2), hboth.choose) := dite_eq_left hboth
    rw [hlim] at h1; exact fin2_one_ne_zero h1
  have ha1 : ∃ y : B, TwoAcquiresSpade f (1, r) y := by
    by_cases hone : ∃ y : B, TwoAcquiresSpade f (1, r) y
    · exact hone
    · have hlim : twoLimit f (1, r) = f (1, r) := (dite_eq_right hn_both).trans (dite_eq_right hone)
      rw [hlim] at h1; exact ⟨(f (1, r)).2, TwoAcquiresSpade.base (Prod.ext h1 rfl)⟩
  exact hn_both ⟨ha0.choose, ha1.choose, ha0.choose_spec, ha1.choose_spec⟩

/-- Division by two via rightmost-heart selection in `twoLimit f`. -/
noncomputable def twoDivide {A : Type u} {B : Type v}
    (f : Fin 2 × A ↪ Fin 2 × B) : A ↪ B where
  toFun r := if (twoLimit f (1, r)).1 = 1 then (twoLimit f (1, r)).2 else (twoLimit f (0, r)).2
  inj' r₁ r₂ heq := by
    have hspec : ∀ r : A, ∃ j : Fin 2, twoLimit f (j, r) = ((1 : Fin 2),
        if (twoLimit f (1, r)).1 = 1 then (twoLimit f (1, r)).2 else (twoLimit f (0, r)).2) := by
      intro r; rcases fin2_cases (twoLimit f (1, r)).1 with h10 | h11
      · refine ⟨0, ?_⟩
        have h01 : (twoLimit f (0, r)).1 = 1 := by
          rcases fin2_cases (twoLimit f (0, r)).1 with h00 | h01
          · exact absurd ⟨h00, h10⟩ (twoLimit_not_both_spades f r)
          · exact h01
        have hne : (twoLimit f (1, r)).1 ≠ 1 := fun h => fin2_zero_ne_one (h10.symm.trans h)
        rw [ite_eq_right hne]; exact Prod.ext h01 rfl
      · exact ⟨1, by rw [ite_eq_left h11]; exact Prod.ext h11 rfl⟩
    obtain ⟨j₁, hj₁⟩ := hspec r₁; obtain ⟨j₂, hj₂⟩ := hspec r₂
    have hcard : ((1 : Fin 2), if (twoLimit f (1, r₁)).1 = 1 then
        (twoLimit f (1, r₁)).2 else (twoLimit f (0, r₁)).2) =
      ((1 : Fin 2), if (twoLimit f (1, r₂)).1 = 1 then
        (twoLimit f (1, r₂)).2 else (twoLimit f (0, r₂)).2) := Prod.ext rfl heq
    exact (Prod.ext_iff.mp ((twoLimit f).injective (hj₁.trans (hcard.trans hj₂.symm)))).2

theorem twoLimit_rightmost_heart {A : Type u} {B : Type v}
    (f : Fin 2 × A ↪ Fin 2 × B) (r : A) :
    ((twoLimit f (1, r)).1 = 1 ∧ twoLimit f (1, r) = (1, twoDivide f r)) ∨
    ((twoLimit f (1, r)).1 = 0 ∧ twoLimit f (0, r) = (1, twoDivide f r)) := by
  rcases fin2_cases (twoLimit f (1, r)).1 with h10 | h11
  · right
    have h01 : (twoLimit f (0, r)).1 = 1 := by
      rcases fin2_cases (twoLimit f (0, r)).1 with h00 | h01
      · exact absurd ⟨h00, h10⟩ (twoLimit_not_both_spades f r)
      · exact h01
    have hne : (twoLimit f (1, r)).1 ≠ 1 := fun h => fin2_zero_ne_one (h10.symm.trans h)
    refine ⟨h10, ?_⟩
    change twoLimit f (0, r) = ((1 : Fin 2), if (twoLimit f (1, r)).1 = 1 then
      (twoLimit f (1, r)).2 else (twoLimit f (0, r)).2)
    rw [ite_eq_right hne]; exact Prod.ext h01 rfl
  · left; refine ⟨h11, ?_⟩
    change twoLimit f (1, r) = ((1 : Fin 2), if (twoLimit f (1, r)).1 = 1 then
      (twoLimit f (1, r)).2 else (twoLimit f (0, r)).2)
    rw [ite_eq_left h11]; exact Prod.ext h11 rfl

/-- Division by four by dividing by two twice ("whack it in half, twice", Section 2.4). -/
noncomputable def divideFourViaTwo {A : Type u} {B : Type v}
    (f : Fin 4 × A ↪ Fin 4 × B) : A ↪ B :=
  twoDivide (twoDivide
    ((finFourEquivProdTwo A).symm.toEmbedding.trans (f.trans (finFourEquivProdTwo B).toEmbedding)))

/-- Asynchronous sequence for `n = 2` along rack schedule `s : ℕ → A`. -/
@[expose] noncomputable def twoAsyncSeq {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) (s : ℕ → A) : ℕ → Fin 2 × A → Fin 2 × B
  | 0 => f | k + 1 => twoAsyncStep (s k) (twoAsyncSeq f s k)

@[simp] theorem twoAsyncSeq_zero {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) (s : ℕ → A) : twoAsyncSeq f s 0 = f := rfl

@[simp] theorem twoAsyncSeq_succ {A : Type u} {B : Type v}
    (f : Fin 2 × A → Fin 2 × B) (s : ℕ → A) (k : ℕ) :
    twoAsyncSeq f s (k + 1) = twoAsyncStep (s k) (twoAsyncSeq f s k) := rfl

theorem twoAsyncSeq_injective {A : Type u} {B : Type v}
    {f : Fin 2 × A → Fin 2 × B} (hf : Injective f) (s : ℕ → A) (k : ℕ) :
    Injective (twoAsyncSeq f s k) := by
  induction k with | zero => exact hf | succ k ih => exact twoAsyncStep_injective (s k) ih

/-- Confluence of asynchronous Shipshaping for `n = 2` (Section 3, `four.tex:396-402`): any schedule
`s : ℕ → A` under which every two-spade rack eventually gets attended to stabilizes pointwise to
the exact same limit `twoLimit f` as synchronous Shipshaping. -/
theorem twoAsync_confluent {A : Type u} {B : Type v}
    (f : Fin 2 × A ↪ Fin 2 × B) (s : ℕ → A)
    (hs : ∀ (k : ℕ) (r : A),
      (twoAsyncSeq f s k (0, r)).1 = 0 →
      (twoAsyncSeq f s k (1, r)).1 = 0 →
      ∃ m ≥ k, s m = r) :
    ∀ p : Fin 2 × A, ∃ K : ℕ, ∀ k ≥ K, twoAsyncSeq f s k p = twoLimit f p := by
  classical
  refine twoExec_converges (twoAsyncSeq f s)
    (fun k r => s k = r ∧ (twoAsyncSeq f s k (0, r)).1 = 0 ∧ (twoAsyncSeq f s k (1, r)).1 = 0)
    rfl (twoAsyncSeq_injective f.injective s) ?_ ?_ ?_ ?_
  · intro k r x y ⟨hsk, _⟩ h0 h1
    have hginj := twoAsyncSeq_injective f.injective s k
    have hne : ((0 : Fin 2), x) ≠ ((0 : Fin 2), y) := fun heq =>
      fin2_zero_ne_one (Prod.ext_iff.mp (hginj (h0.trans (heq.trans h1.symm)))).1
    have hne1 : ((0 : Fin 2), x) ≠ ((1 : Fin 2), x) := fun heq =>
      fin2_zero_ne_one (Prod.ext_iff.mp heq).1
    have hsw : twoAsyncSwap r (twoAsyncSeq f s k) =
        Equiv.swap ((0 : Fin 2), y) ((1 : Fin 2), x) := by
      unfold twoAsyncSwap; rw [h0, h1]; exact ite_eq_left ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [twoAsyncSeq_succ, twoAsyncStep, Function.comp_apply, hsk, hsw, h0]
      exact Equiv.swap_apply_of_ne_of_ne hne hne1
    · rw [twoAsyncSeq_succ, twoAsyncStep, Function.comp_apply, hsk, hsw, h1]
      exact Equiv.swap_apply_left _ _
  · intro k p hne
    set g := twoAsyncSeq f s k; set r := s k; have hginj := twoAsyncSeq_injective f.injective s k
    by_cases hen : (g (0, r)).1 = 0 ∧ (g (1, r)).1 = 0
    · set x := (g (0, r)).2; set y := (g (1, r)).2
      have h0 : g (0, r) = (0, x) := Prod.ext hen.1 rfl
      have h1 : g (1, r) = (0, y) := Prod.ext hen.2 rfl
      have hsw : twoAsyncSwap r g = Equiv.swap (0, y) ((1 : Fin 2), x) := by
        unfold twoAsyncSwap; rw [h0, h1]; exact ite_eq_left ⟨rfl, rfl⟩
      have hstep : twoAsyncSeq f s (k + 1) p = Equiv.swap (0, y) ((1 : Fin 2), x) (g p) := by
        rw [twoAsyncSeq_succ, twoAsyncStep, Function.comp_apply, hsw]
      by_cases hgp1 : g p = (0, y)
      · refine ⟨r, x, y, ⟨rfl, hen⟩, h0, h1,
          Or.inl ⟨hginj (hgp1.trans h1.symm), by rw [hstep, hgp1, Equiv.swap_apply_left]⟩⟩
      · by_cases hgp2 : g p = ((1 : Fin 2), x)
        · refine ⟨r, x, y, ⟨rfl, hen⟩, h0, h1,
            Or.inr ⟨hgp2, by rw [hstep, hgp2, Equiv.swap_apply_right]⟩⟩
        · exact absurd (by rw [hstep, Equiv.swap_apply_of_ne_of_ne hgp1 hgp2]) hne
    · exact absurd (by simp [twoAsyncSeq_succ, twoAsyncStep, twoAsyncSwap, hen, g, r]) hne
  · intro k r x y p ⟨hsk, _⟩ h0 h1 hp
    have hsw : twoAsyncSwap r (twoAsyncSeq f s k) =
        Equiv.swap ((0 : Fin 2), y) ((1 : Fin 2), x) := by
      unfold twoAsyncSwap; rw [h0, h1]; exact ite_eq_left ⟨rfl, rfl⟩
    rw [twoAsyncSeq_succ, twoAsyncStep, Function.comp_apply, hsk, hsw, hp]
    exact Equiv.swap_apply_right ((0 : Fin 2), y) ((1 : Fin 2), x)
  · intro k r h0k h1k
    have hex : ∃ d : ℕ, s (k + d) = r := by
      obtain ⟨m, hm, hsm⟩ := hs k r h0k h1k; exact ⟨m - k, by rw [Nat.add_sub_of_le hm]; exact hsm⟩
    let d₀ := Nat.find hex
    have hstay : ∀ d ≤ d₀,
        (twoAsyncSeq f s (k + d) (0, r)).1 = 0 ∧ (twoAsyncSeq f s (k + d) (1, r)).1 = 0 := by
      intro d hd; induction d with | zero => exact ⟨h0k, h1k⟩ | succ d ih =>
        obtain ⟨h0d, h1d⟩ := ih (Nat.le_of_succ_le hd)
        have hne_r : s (k + d) ≠ r := Nat.find_min hex hd
        have hk_succ : k + (d + 1) = (k + d) + 1 := Nat.add_assoc k d 1
        set r' := s (k + d); set g := twoAsyncSeq f s (k + d)
        have hginj := twoAsyncSeq_injective f.injective s (k + d)
        have hsw : twoAsyncSeq f s (k + (d + 1)) = twoAsyncStep r' g := by
          rw [hk_succ, twoAsyncSeq_succ]
        rw [hsw]
        by_cases hen : (g (0, r')).1 = 0 ∧ (g (1, r')).1 = 0
        · have hne01 : g (0, r) ≠ g (1, r') := fun heq =>
            fin2_zero_ne_one (Prod.ext_iff.mp (hginj heq)).1
          have hne11 : g (1, r) ≠ g (1, r') := fun heq =>
            hne_r (Prod.ext_iff.mp (hginj heq)).2.symm
          have hne0x : g (0, r) ≠ ((1 : Fin 2), (g (0, r')).2) := fun heq =>
            fin2_zero_ne_one (h0d.symm.trans (congrArg Prod.fst heq))
          have hne1x : g (1, r) ≠ ((1 : Fin 2), (g (0, r')).2) := fun heq =>
            fin2_zero_ne_one (h1d.symm.trans (congrArg Prod.fst heq))
          have hswap : twoAsyncSwap r' g =
              Equiv.swap (g (1, r')) ((1 : Fin 2), (g (0, r')).2) := ite_eq_left hen
          simp only [twoAsyncStep, Function.comp_apply, hswap,
            Equiv.swap_apply_of_ne_of_ne hne01 hne0x, Equiv.swap_apply_of_ne_of_ne hne11 hne1x]
          exact ⟨h0d, h1d⟩
        · rw [twoAsyncStep_of_not r' hen]; exact ⟨h0d, h1d⟩
    obtain ⟨h0m, h1m⟩ := hstay d₀ le_rfl
    exact ⟨k + d₀, Nat.le_add_right k d₀, Nat.find_spec hex, h0m, h1m⟩

/-- Non-vacuity witness for `twoAsync_confluent` on the uncountable type `ℕ → Bool`: a concrete
embedding with an active two-spade rack and a non-surjective schedule that still satisfies the
two-spade fairness hypothesis and converges to `twoLimit`. -/
theorem twoAsync_confluent_uncountable_witness :
    ∃ (A : Type) (f : Fin 2 × A ↪ Fin 2 × A) (s : ℕ → A),
      (¬ ∃ g : ℕ → A, Surjective g) ∧
      ¬ Surjective s ∧
      (∃ r : A, (f (0, r)).1 = 0 ∧ (f (1, r)).1 = 0) ∧
      (∀ (k : ℕ) (r : A),
        (twoAsyncSeq f s k (0, r)).1 = 0 →
        (twoAsyncSeq f s k (1, r)).1 = 0 →
        ∃ m ≥ k, s m = r) ∧
      (∀ p : Fin 2 × A, ∃ K : ℕ, ∀ k ≥ K, twoAsyncSeq f s k p = twoLimit f p) := by
  classical
  let r₀ : ℕ → Bool := fun _ => false
  let r₁ : ℕ → Bool := fun _ => true
  let e : Equiv.Perm (Fin 2 × (ℕ → Bool)) := Equiv.swap ((1 : Fin 2), r₀) ((0 : Fin 2), r₁)
  let f : Fin 2 × (ℕ → Bool) ↪ Fin 2 × (ℕ → Bool) := e.toEmbedding
  let s : ℕ → (ℕ → Bool) := fun _ => r₀
  have hr01 : r₀ ≠ r₁ := fun h => Bool.false_ne_true (congrFun h 0)
  have hp0 : ((0 : Fin 2), r₀) ≠ ((1 : Fin 2), r₀) := fun h =>
    fin2_zero_ne_one (Prod.ext_iff.mp h).1
  have hp1 : ((0 : Fin 2), r₀) ≠ ((0 : Fin 2), r₁) := fun h =>
    hr01 (Prod.ext_iff.mp h).2
  have hf0 : f (0, r₀) = (0, r₀) := Equiv.swap_apply_of_ne_of_ne hp0 hp1
  have hf1 : f (1, r₀) = (0, r₁) := Equiv.swap_apply_left ((1 : Fin 2), r₀) ((0 : Fin 2), r₁)
  have hstep1 : twoAsyncSeq f s 1 = id := by
    funext p
    have hsw : twoAsyncSwap r₀ f = e := by
      unfold twoAsyncSwap
      have hen : (f (0, r₀)).1 = 0 ∧ (f (1, r₀)).1 = 0 := by rw [hf0, hf1]; exact ⟨rfl, rfl⟩
      rw [ite_eq_left hen, hf0, hf1]
      exact Equiv.swap_comm ((0 : Fin 2), r₁) ((1 : Fin 2), r₀)
    rw [twoAsyncSeq_succ, twoAsyncSeq_zero, twoAsyncStep, Function.comp_apply, hsw]
    change Equiv.swap ((1 : Fin 2), r₀) ((0 : Fin 2), r₁)
      (Equiv.swap ((1 : Fin 2), r₀) ((0 : Fin 2), r₁) p) = p
    exact Equiv.swap_apply_self ((1 : Fin 2), r₀) ((0 : Fin 2), r₁) p
  have hfixed : ∀ k ≥ 1, twoAsyncSeq f s k = id := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hstep1
    | succ d ih =>
      have hk' : 1 ≤ 1 + d := Nat.le_add_right 1 d
      rw [← Nat.add_assoc, twoAsyncSeq_succ, ih hk']
      exact twoAsyncStep_of_not _ (by simp)
  have hfair : ∀ (k : ℕ) (r : ℕ → Bool),
      (twoAsyncSeq f s k (0, r)).1 = 0 →
      (twoAsyncSeq f s k (1, r)).1 = 0 →
      ∃ m ≥ k, s m = r := by
    intro k r h0 h1
    cases k with
    | zero =>
      rw [twoAsyncSeq_zero] at h0 h1
      by_cases hr_eq : r = r₀
      · exact ⟨0, le_rfl, hr_eq.symm⟩
      · have hne_b : ((1 : Fin 2), r) ≠ ((1 : Fin 2), r₀) := fun h =>
          hr_eq (Prod.ext_iff.mp h).2
        have hne_c : ((1 : Fin 2), r) ≠ ((0 : Fin 2), r₁) := fun h =>
          fin2_one_ne_zero (Prod.ext_iff.mp h).1
        have hfr : f (1, r) = (1, r) := Equiv.swap_apply_of_ne_of_ne hne_b hne_c
        rw [hfr] at h1
        exact absurd h1 fin2_one_ne_zero
    | succ k =>
      rw [hfixed (k + 1) (Nat.succ_pos k)] at h1
      exact absurd h1 fin2_one_ne_zero
  refine ⟨ℕ → Bool, f, s, ?_, ?_, ⟨r₀, ?_, ?_⟩, hfair, twoAsync_confluent f s hfair⟩
  · rintro ⟨g, hg⟩
    obtain ⟨n, hn⟩ := hg (fun n => !(g n n))
    have hnn := congrFun hn n
    cases hgn : g n n <;> simp [hgn] at hnn
  · intro hs_surj
    obtain ⟨m, hm⟩ := hs_surj r₁
    exact hr01 hm
  · rw [hf0]
  · rw [hf1]


/-- Single-rack Shape Up spot swap on `Fin 3 × A`. -/
def threeRackSpotSwap {A : Type u} {B : Type v} [DecidableEq A]
    (r : A) (f : Fin 3 × A → Fin 3 × B) (p : Fin 3 × A) : Fin 3 × A :=
  if p.2 = r then longSpotSwap f p else p

/-- Single-rack Ship Out card swap on `Fin 3 × B`. -/
def threeRackCardSwap {A : Type u} {B : Type v} [DecidableEq B]
    (r : A) (g : Fin 3 × A → Fin 3 × B) (c : Fin 3 × B) : Fin 3 × B :=
  if (g (0, r)).1 = 0 then
    let c1 := if (g (1, r)).1 = 0 then Equiv.swap (g (1, r)) (1, (g (0, r)).2) c else c
    if (g (2, r)).1 = 0 then Equiv.swap (g (2, r)) (2, (g (0, r)).2) c1 else c1
  else c

/-- Single-rack asynchronous Shipshaping step (Shape Up then Ship Out on rack `r`) for `n = 3`. -/
def threeAsyncStep {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
    (r : A) (f : Fin 3 × A → Fin 3 × B) : Fin 3 × A → Fin 3 × B :=
  let g := f ∘ threeRackSpotSwap r f; threeRackCardSwap r g ∘ g

/-- Asynchronous sequence for `n = 3` along rack schedule `s : ℕ → A`. -/
def threeAsyncSeq {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
    (f : Fin 3 × A → Fin 3 × B) (s : ℕ → A) : ℕ → Fin 3 × A → Fin 3 × B
  | 0 => f | k + 1 => threeAsyncStep (s k) (threeAsyncSeq f s k)

/-- Explicit injective map `Fin 3 × Fin 2 → Fin 3 × Fin 3` witnessing non-confluence for `n = 3`. -/
def threeCounterexample : Fin 3 × Fin 2 → Fin 3 × Fin 3
  | (0, 0) => (1, 2) | (1, 0) => (0, 0) | (2, 0) => (2, 0)
  | (0, 1) => (0, 2) | (1, 1) => (0, 1) | (2, 1) => (2, 1)

theorem threeCounterexample_injective : Injective threeCounterexample := by
  intro a b; decide +revert

/-- Fair periodic schedule `0, 1, 0, 1, ...` on `Fin 2`. -/
def threeSched₁ (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩

/-- Fair periodic schedule `1, 0, 1, 0, ...` on `Fin 2`. -/
def threeSched₂ (k : ℕ) : Fin 2 := ⟨(k + 1) % 2, Nat.mod_lt (k + 1) (by decide)⟩

theorem threeSched₁_fair : ∀ (r : Fin 2) (k : ℕ), ∃ m ≥ k, threeSched₁ m = r := by
  intro r k; rcases fin2_cases r with rfl | rfl
  · refine ⟨2 * k, by omega, ?_⟩; ext; simp [threeSched₁]
  · refine ⟨2 * k + 1, by omega, ?_⟩; ext; simp [threeSched₁]

theorem threeSched₂_fair : ∀ (r : Fin 2) (k : ℕ), ∃ m ≥ k, threeSched₂ m = r := by
  intro r k; rcases fin2_cases r with rfl | rfl
  · refine ⟨2 * k + 1, by omega, ?_⟩; ext; simp [threeSched₂]; omega
  · refine ⟨2 * k, by omega, ?_⟩; ext; simp [threeSched₂]

private theorem threeAsync_sched₁_fixed :
    ∀ r : Fin 2, threeAsyncStep r (threeAsyncSeq threeCounterexample threeSched₁ 3) =
      threeAsyncSeq threeCounterexample threeSched₁ 3 := by
  intro r; funext p; decide +revert

private theorem threeAsync_sched₂_fixed :
    ∀ r : Fin 2, threeAsyncStep r (threeAsyncSeq threeCounterexample threeSched₂ 2) =
      threeAsyncSeq threeCounterexample threeSched₂ 2 := by
  intro r; funext p; decide +revert

theorem threeAsync_sched₁_stabilizes :
    ∀ k ≥ 3, threeAsyncSeq threeCounterexample threeSched₁ k =
      threeAsyncSeq threeCounterexample threeSched₁ 3 := by
  intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with | zero => rfl | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 from rfl, threeAsyncSeq, ih (Nat.le_add_right 3 d),
      threeAsync_sched₁_fixed (threeSched₁ (3 + d))]

theorem threeAsync_sched₂_stabilizes :
    ∀ k ≥ 2, threeAsyncSeq threeCounterexample threeSched₂ k =
      threeAsyncSeq threeCounterexample threeSched₂ 2 := by
  intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with | zero => rfl | succ d ih =>
    rw [show 2 + (d + 1) = (2 + d) + 1 from rfl, threeAsyncSeq, ih (Nat.le_add_right 2 d),
      threeAsync_sched₂_fixed (threeSched₂ (2 + d))]

/-- Asynchronous Shipshaping is not confluent for `n = 3`. -/
theorem threeAsync_not_confluent :
    threeAsyncSeq threeCounterexample threeSched₁ 3 ≠
      threeAsyncSeq threeCounterexample threeSched₂ 2 :=
  fun heq => absurd (congrFun heq (0, 0)) (by decide)

/-! ### 4. Worked $4 \times 10$ Card Example -/

/-- Computable Ship Out card swap on `Fin 4 × Fin 10` matching `longCardSwap`. -/
def workedCardSwap (f : Fin 4 × Fin 10 → Fin 4 × Fin 10) (c : Fin 4 × Fin 10) :
    Fin 4 × Fin 10 :=
  if c.1 = 0 then
    match firstFin? (fun idx : Fin 40 =>
      let j : Fin 4 := ⟨idx.val / 10, Nat.div_lt_of_lt_mul idx.isLt⟩
      let r : Fin 10 := ⟨idx.val % 10, Nat.mod_lt _ (by decide)⟩
      decide (j ≠ 0 ∧ f (j, r) = (0, c.2) ∧ (f (0, r)).1 = 0)) with
    | some idx =>
      (⟨idx.val / 10, Nat.div_lt_of_lt_mul idx.isLt⟩,
        (f (0, ⟨idx.val % 10, Nat.mod_lt _ (by decide)⟩)).2)
    | none => c
  else
    match firstFin? (fun r : Fin 10 => decide (f (0, r) = (0, c.2) ∧ (f (c.1, r)).1 = 0)) with
    | some r => f (c.1, r)
    | none => c

/-- Computable single round (`Shape Up` followed by `Ship Out`) on `Fin 4 × Fin 10`. -/
def workedStep (f : Fin 4 × Fin 10 → Fin 4 × Fin 10) : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  let g := longShapeUp f; workedCardSwap g ∘ g

theorem workedCardSwap_eq_longCardSwap {f : Fin 4 × Fin 10 → Fin 4 × Fin 10} (hf : Injective f) :
    workedCardSwap f = longCardSwap f := by
  funext ⟨s, x⟩; by_cases hs : s = 0
  · subst hs; unfold workedCardSwap; simp only [↓reduceIte]
    cases h : firstFin? (fun idx : Fin 40 =>
        let j : Fin 4 := ⟨idx.val / 10, Nat.div_lt_of_lt_mul idx.isLt⟩
        let r : Fin 10 := ⟨idx.val % 10, Nat.mod_lt _ (by decide)⟩
        decide (j ≠ 0 ∧ f (j, r) = (0, x) ∧ (f (0, r)).1 = 0)) with
    | some idx =>
      obtain ⟨hdec, _⟩ := firstFin?_eq_some_iff.mp h
      simp only [decide_eq_true_eq] at hdec; rcases hdec with ⟨hj, hbad, h0⟩
      exact (longCardSwap_bad hf hj hbad (Prod.ext h0 rfl)).symm
    | none =>
      have hnone := firstFin?_eq_none_iff.mp h; symm; apply longCardSwap_fixed_zero
      rintro ⟨j, r, hj, hbad, h0⟩; have hidx := hnone ⟨10 * j.val + r.val, by omega⟩
      have hjv : (⟨(10 * j.val + r.val) / 10, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) = j :=
        Fin.ext (by dsimp only; omega)
      have hrv : (⟨(10 * j.val + r.val) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = r :=
        Fin.ext (by dsimp only; omega)
      simp only [hjv, hrv, decide_eq_false_iff_not, not_and] at hidx; exact hidx hj hbad h0
  · unfold workedCardSwap; simp only [hs, ↓reduceIte]
    cases h : firstFin? (fun r : Fin 10 => decide (f (0, r) = (0, x) ∧ (f (s, r)).1 = 0)) with
    | some r =>
      obtain ⟨hdec, _⟩ := firstFin?_eq_some_iff.mp h; simp only [decide_eq_true_eq] at hdec
      have hfsr : f (s, r) = ((0 : Fin 4), (f (s, r)).2) := Prod.ext hdec.2 rfl
      exact hfsr.trans (longCardSwap_target hf hs hfsr hdec.1).symm
    | none =>
      have hnone := firstFin?_eq_none_iff.mp h; symm; apply longCardSwap_fixed_ne_zero f hs
      rintro ⟨r, h0, hs0⟩; have hr := hnone r
      simp only [decide_eq_false_iff_not, not_and] at hr; exact hr h0 hs0

theorem workedStep_eq_longStep {f : Fin 4 × Fin 10 → Fin 4 × Fin 10} (hf : Injective f) :
    workedStep f = longShipOut (longShapeUp f) := by
  rw [workedStep, longShipOut_def, workedCardSwap_eq_longCardSwap (longShapeUp_injective hf)]

/-- Entry transposition helper for worked example configuration tables. -/
def workedSwapEntries (f : Fin 4 × Fin 10 → Fin 4 × Fin 10) (p q : Fin 4 × Fin 10) :
    Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  fun x => if x = p then f q else if x = q then f p else f x

/-- Table 1 (`Start`) of Section 1 on `Fin 4 × Fin 10`. -/
def workedStart : Fin 4 × Fin 10 → Fin 4 × Fin 10
  | (0, 0) => (2, 1) | (0, 1) => (1, 3) | (0, 2) => (2, 8) | (0, 3) => (2, 4) | (0, 4) => (1, 5)
  | (0, 5) => (0, 8) | (0, 6) => (3, 1) | (0, 7) => (2, 0) | (0, 8) => (3, 3) | (0, 9) => (0, 1)
  | (1, 0) => (1, 7) | (1, 1) => (1, 0) | (1, 2) => (3, 5) | (1, 3) => (1, 4) | (1, 4) => (0, 0)
  | (1, 5) => (3, 6) | (1, 6) => (2, 6) | (1, 7) => (1, 2) | (1, 8) => (3, 8) | (1, 9) => (0, 7)
  | (2, 0) => (3, 9) | (2, 1) => (0, 3) | (2, 2) => (1, 1) | (2, 3) => (2, 3) | (2, 4) => (0, 6)
  | (2, 5) => (0, 5) | (2, 6) => (3, 7) | (2, 7) => (2, 9) | (2, 8) => (0, 4) | (2, 9) => (3, 4)
  | (3, 0) => (3, 2) | (3, 1) => (2, 2) | (3, 2) => (0, 9) | (3, 3) => (0, 2) | (3, 4) => (1, 6)
  | (3, 5) => (2, 7) | (3, 6) => (3, 0) | (3, 7) => (1, 8) | (3, 8) => (2, 5) | (3, 9) => (1, 9)

/-- Table 2 (`Shape up`) of Section 1. -/
def workedTable2 : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  workedSwapEntries (workedSwapEntries (workedSwapEntries (workedSwapEntries (workedSwapEntries
    workedStart (0, 1) (2, 1)) (0, 2) (3, 2)) (0, 3) (3, 3)) (0, 4) (1, 4)) (0, 8) (2, 8)

/-- Table 3 (`Ship out`) of Section 1. -/
def workedTable3 : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  workedSwapEntries (workedSwapEntries (workedSwapEntries
    workedTable2 (0, 7) (2, 4)) (1, 9) (2, 2)) (2, 5) (3, 2)

/-- Table 4 (second `Ship out`) of Section 1. -/
def workedTable4 : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  workedSwapEntries (workedSwapEntries workedTable3 (2, 0) (3, 2)) (2, 2) (2, 7)

/-- Table 5 (`Shape up`) of Section 1. -/
def workedTable5 : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  workedSwapEntries workedTable4 (0, 0) (2, 0)

/-- Table 6 (`Ship out`) of Section 1. -/
def workedTable6 : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  workedSwapEntries workedTable5 (1, 6) (2, 7)

/-- Table 7 (final `Shape up`) of Section 1. -/
def workedFinalTable : Fin 4 × Fin 10 → Fin 4 × Fin 10 :=
  workedSwapEntries workedTable6 (0, 6) (1, 6)

theorem workedStart_bijective : Bijective workedStart :=
  ⟨by intro a b; decide +revert, by decide⟩

theorem worked_tables_match :
    longShapeUp workedStart = workedTable2 ∧ longSeq workedStart 1 = workedTable3 ∧
    longSeq workedStart 2 = workedTable4 ∧
    longShapeUp (longSeq workedStart 2) = workedTable5 ∧
    longSeq workedStart 3 = workedTable6 ∧
    longShapeUp (longSeq workedStart 3) = workedFinalTable := by
  have hinj := workedStart_bijective.injective
  have ht2 : longShapeUp workedStart = workedTable2 :=
    funext (by decide : ∀ p, longShapeUp workedStart p = workedTable2 p)
  have ht3 : longSeq workedStart 1 = workedTable3 := by
    rw [longSeq_succ, longSeq_zero, ← workedStep_eq_longStep hinj]
    exact funext (by decide : ∀ p, workedStep workedStart p = workedTable3 p)
  have ht4 : longSeq workedStart 2 = workedTable4 := by
    rw [longSeq_succ, ht3, ← workedStep_eq_longStep (ht3 ▸ longSeq_injective hinj 1)]
    exact funext (by decide : ∀ p, workedStep workedTable3 p = workedTable4 p)
  have ht5 : longShapeUp (longSeq workedStart 2) = workedTable5 := by
    rw [ht4]; exact funext (by decide : ∀ p, longShapeUp workedTable4 p = workedTable5 p)
  have ht6 : longSeq workedStart 3 = workedTable6 := by
    rw [longSeq_succ, ht4, ← workedStep_eq_longStep (ht4 ▸ longSeq_injective hinj 2)]
    exact funext (by decide : ∀ p, workedStep workedTable4 p = workedTable6 p)
  have ht7 : longShapeUp (longSeq workedStart 3) = workedFinalTable := by
    rw [ht6]; exact funext (by decide : ∀ p, longShapeUp workedTable6 p = workedFinalTable p)
  exact ⟨ht2, ht3, ht4, ht5, ht6, ht7⟩

theorem worked_stabilizes_at_4 : ∀ k ≥ 4, longSeq workedStart k = workedFinalTable := by
  have hinj := workedStart_bijective.injective
  obtain ⟨_, _, _, _, ht6, _⟩ := worked_tables_match
  have h4 : longSeq workedStart 4 = workedFinalTable := by
    rw [longSeq_succ, ht6, ← workedStep_eq_longStep (ht6 ▸ longSeq_injective hinj 3)]
    exact funext (by decide : ∀ p, workedStep workedTable6 p = workedFinalTable p)
  have hfix : longShipOut (longShapeUp workedFinalTable) = workedFinalTable := by
    rw [← workedStep_eq_longStep (h4 ▸ longSeq_injective hinj 4)]
    exact funext (by decide : ∀ p, workedStep workedFinalTable p = workedFinalTable p)
  intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with | zero => exact h4 | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 from rfl, longSeq_succ, ih (Nat.le_add_right 4 d), hfix]

theorem worked_limit_eq :
    (longLimit ⟨workedStart, workedStart_bijective.injective⟩ :
      Fin 4 × Fin 10 → Fin 4 × Fin 10) = workedFinalTable := by
  funext ⟨j, r⟩
  have hstab : ∀ k ≥ 4, longSeq (⟨workedStart, workedStart_bijective.injective⟩ :
      Fin 4 × Fin 10 ↪ Fin 4 × Fin 10) k (j, r) =
      longSeq (⟨workedStart, workedStart_bijective.injective⟩ :
      Fin 4 × Fin 10 ↪ Fin 4 × Fin 10) 4 (j, r) := fun k hk => by
    change longSeq workedStart k (j, r) = longSeq workedStart 4 (j, r)
    rw [worked_stabilizes_at_4 k hk, worked_stabilizes_at_4 4 le_rfl]
  rw [longLimit_eq_of_le _ hstab]
  exact congrFun (worked_stabilizes_at_4 4 le_rfl) (j, r)

end Papers.arxiv_1504_01402
