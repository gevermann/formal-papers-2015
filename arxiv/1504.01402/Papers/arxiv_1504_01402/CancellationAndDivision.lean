module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, Cecil Qiu, "Division by
   four", arXiv:1504.01402v1, https://arxiv.org/abs/1504.01402. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.FiniteDivision
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_1504_01402.Shipshaping
import Papers.arxiv_1504_01402.ShortDivision

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Division by Any Finite Number and Choice-Free Cancellation Laws

This module formalizes Sections 2.1 and 6 of Peter G. Doyle and Cecil Qiu, *Division by four*
(`arXiv:1504.01402v1`), proved under standard Lean axioms:

1. **Division by Any Finite Number** (Section 2.1, Theorems 1–4):
   - `division_by_four_le` (with explicit witnesses via `longDivideFour`, `shortDivideFour`, and
     `Function.Embedding.fin_mul_cancel`) and `division_by_four_eq`.
   - `thleq` (`thleq_long`, `thleq_short`, `thleq_cardinal`), `theq` (`theq_cardinal`), `euclid`,
     and `omnibus_division`.
2. **Subtraction Laws & Valentine-Card Cantor--Bernstein Proofs** (Section 6.1):
   - Forward Valentine passing (`valentineForwardLevel`, `valentineForwardMap`,
     `valentineForwardApprox`): surjectivity for arbitrary functions `f : A → B`
     (`valentineForwardMap_surjective`), bijectivity when `f` is injective
     (`valentineForwardMap_bijective`, `cantorBernstein_via_forward_valentine`), and finite-stage
     bijections stabilizing pointwise (`valentineForwardApprox_bijective`,
     `valentineForwardApprox_stabilizes`).
   - Clawing-back Valentine proof (`clawBackLevel`, `clawBackMap`): $\omega$-step surjectivity for
     finite-to-one maps (`clawBackMap_surjective_of_finiteToOne`), bijectivity for injections
     (`clawBackMap_bijective_of_injective`, `cantorBernstein_via_clawBack`), and a
     non-finite-to-one counterexample on `ℕ ⊕ (ℕ × ℕ)`
     (`clawBackMap_not_surjective_counterexample`).
   - Tarski--Lindenbaum swallowing and subtraction propositions: `multi_swallow`,
     `multi_swallow_const`, `sub_le_swallow`, `sub_eq_swallow`, `cancel_two_swallow`, `sub_mul_le`,
     `preswallow_le`, `preswallow_eq`, `swallow_mul_right` (plus the trimmed-chain construction
     `chainLimitingSuit`, `trimmedRankChain`, `swallow_mul_right_via_trimmed_chains`),
     `euclidean_remainder`, and `conway_doyle_cancel`.
3. **Division Laws** (Section 6.2):
   - Direct step-by-step Tarski Euclidean division (`tarski_euclid_step`, `tarski_euclid_direct`),
     the $n - km$ recursive division step (`euclidean_division_mul_reduction`,
     `euclidean_division_mul_step`), and non-degenerate infinite cardinal witnesses
     (`infinite_division_witness`, `infinite_euclid_witness`).

## Main declarations

- `divisionByFourLongWitness`, `division_by_four_le_via_long`,
  `division_by_four_le_via_short`, `division_by_four_le_via_cancel`, `division_by_four_le`,
  `division_by_four_eq`, `thleq`, `thleq_long`, `thleq_short`, `thleq_cardinal`, `theq`,
  `theq_cardinal`, `euclid`, `omnibus_division`
- `valentineForwardLevel`, `valentineForwardMap`, `valentineForwardApprox`,
  `valentineForwardMap_surjective`, `valentineForwardMap_bijective`,
  `cantorBernstein_via_forward_valentine`, `valentineForwardApprox_bijective`,
  `valentineForwardApprox_stabilizes`
- `clawBackLevel`, `clawBackMap`, `clawBackMap_surjective_of_finiteToOne`,
  `clawBackMap_bijective_of_injective`, `cantorBernstein_via_clawBack`,
  `clawBackMap_not_surjective_counterexample`, `clawBackCounterexample_not_finiteToOne`
- `multi_swallow`, `multi_swallow_const`, `sub_le_swallow`, `sub_eq_swallow`,
  `cancel_two_swallow`, `sub_mul_le`, `preswallow_le`, `preswallow_eq`, `swallow_mul_right`,
  `chainLimitingSuit`, `trimmedRankChain`, `swallow_mul_right_via_trimmed_chains`,
  `trimmedRankChain_step_injection`, `euclidean_remainder`, `conway_doyle_cancel`
- `tarski_euclid_direct`, `euclidean_division_mul_reduction`, `euclidean_division_mul_step`,
  `infinite_division_witness`, `infinite_euclid_witness`

## Source correspondence

- `four.tex` (`arXiv:1504.01402v1`):
  - Section 2.1 (Division by any finite number, lines 244–295; Theorems 1–4):
    `division_by_four_le`, `division_by_four_eq`, `thleq`, `theq`, `euclid`, `omnibus_division`.
  - Section 6.1 (Subtraction laws, lines 552–904; Propositions 5–15):
    Proposition 5 (`valentineForwardMap_bijective`, `cantorBernstein_via_forward_valentine`,
    `clawBackMap_bijective_of_injective`, `cantorBernstein_via_clawBack`,
    `clawBackMap_not_surjective_counterexample`), Proposition 6 (`multi_swallow`,
    `multi_swallow_const`), Proposition 7 (`sub_le_swallow`), Proposition 8 (`sub_eq_swallow`),
    Proposition 9 (`cancel_two_swallow`), Proposition 10 (`sub_mul_le`),
    Proposition 11 (`preswallow_le`), Proposition 12 (`preswallow_eq`),
    Proposition 13 (`swallow_mul_right`, `chainLimitingSuit`, `trimmedRankChain`,
    `swallow_mul_right_via_trimmed_chains`), Proposition 14 (`euclidean_remainder`), and
    Proposition 15 (`conway_doyle_cancel`).
  - Section 6.2 (Division laws, lines 905–1016):
    `tarski_euclid_direct`, `euclidean_division_mul_step`.
-/

public section

namespace Papers.arxiv_1504_01402

open Function Set
open scoped Cardinal

universe u v w

/-! ### 1. Division by Any Finite Number (Section 2.1) -/

section DivisionByFiniteNumber

/-- Explicit embedding `A ↪ B` extracted from `Fin 4 × A ↪ Fin 4 × B` via Long Division. -/
@[expose] noncomputable def divisionByFourLongWitness {A : Type u} {B : Type v}
    (f : Fin 4 × A ↪ Fin 4 × B) : A ↪ B :=
  longDivideFour f

@[simp]
theorem division_by_four_long_witness_eq {A : Type u} {B : Type v}
    (f : Fin 4 × A ↪ Fin 4 × B) :
    divisionByFourLongWitness f = longDivideFour f :=
  rfl

/-- Division by four for injections, witnessed explicitly via `longDivideFour`. -/
theorem division_by_four_le_via_long {A : Type u} {B : Type v}
    (h : Nonempty (Fin 4 × A ↪ Fin 4 × B)) : Nonempty (A ↪ B) :=
  let ⟨f⟩ := h
  ⟨longDivideFour f⟩

/-- Division by four for injections, witnessed explicitly via `shortDivideFour`. -/
theorem division_by_four_le_via_short {A : Type u} {B : Type v}
    (h : Nonempty (Fin 4 × A ↪ Fin 4 × B)) : Nonempty (A ↪ B) :=
  shortDivideFour h

/-- Division by four for injections, witnessed via `Function.Embedding.fin_mul_cancel`. -/
theorem division_by_four_le_via_cancel {A : Type u} {B : Type v}
    (h : Nonempty (Fin 4 × A ↪ Fin 4 × B)) : Nonempty (A ↪ B) :=
  Function.Embedding.fin_mul_cancel (by decide) h

/-- **Division by four (injection form)** (Section 1, `four.tex:103-106`):
`Fin 4 × A ↪ Fin 4 × B` implies `A ↪ B`. -/
theorem division_by_four_le {A : Type u} {B : Type v}
    (h : Nonempty (Fin 4 × A ↪ Fin 4 × B)) : Nonempty (A ↪ B) :=
  division_by_four_le_via_long h

/-- **Division by four (bijection form)** (Section 1 and Theorem 2 at `n = 4`,
`four.tex:103-106,265-268`): `Fin 4 × A ≃ Fin 4 × B` implies `A ≃ B`. -/
theorem division_by_four_eq {A : Type u} {B : Type v}
    (h : Nonempty (Fin 4 × A ≃ Fin 4 × B)) : Nonempty (A ≃ B) := by
  obtain ⟨e⟩ := h
  obtain ⟨f₁⟩ := division_by_four_le ⟨e.toEmbedding⟩
  obtain ⟨f₂⟩ := division_by_four_le ⟨e.symm.toEmbedding⟩
  exact Function.Embedding.antisymm f₁ f₂

/-- **Theorem 1 via Long Division** (`four.tex:256-259`): for `1 ≤ n`,
`Fin n × A ↪ Fin n × B` implies `A ↪ B`. -/
theorem thleq_long {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (h : Nonempty (Fin n × A ↪ Fin n × B)) : Nonempty (A ↪ B) :=
  let ⟨f⟩ := h
  ⟨longDivide hn f⟩

/-- **Theorem 1 via Short Division** (`four.tex:256-259`): for `1 ≤ n`,
`Fin n × A ↪ Fin n × B` implies `A ↪ B`. -/
theorem thleq_short {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (h : Nonempty (Fin n × A ↪ Fin n × B)) : Nonempty (A ↪ B) :=
  let ⟨f⟩ := h
  shortDivide hn f

/-- **Theorem 1 (Finite division for injections)** (`four.tex:256-259`): for `1 ≤ n`,
`Fin n × A ↪ Fin n × B` implies `A ↪ B`. -/
theorem thleq {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (h : Nonempty (Fin n × A ↪ Fin n × B)) : Nonempty (A ↪ B) :=
  thleq_long hn h

/-- **Theorem 1 (Cardinal form)** (`four.tex:256-259`): for `1 ≤ n`,
`(n : Cardinal.{u}) * #A ≤ (n : Cardinal.{u}) * #B` implies `#A ≤ #B`. -/
theorem thleq_cardinal {n : ℕ} (hn : 1 ≤ n) {A B : Type u}
    (h : (n : Cardinal.{u}) * #A ≤ (n : Cardinal.{u}) * #B) : #A ≤ #B := by
  have h1 : #(Fin n × A) ≤ #(Fin n × B) := by simpa using h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h1
  obtain ⟨g⟩ := thleq hn ⟨f⟩
  exact (Cardinal.le_def _ _).mpr ⟨g⟩

/-- **Theorem 2 (Finite division for bijections)** (`four.tex:265-268`): for `1 ≤ n`,
`Fin n × A ≃ Fin n × B` implies `A ≃ B`. -/
theorem theq {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (h : Nonempty (Fin n × A ≃ Fin n × B)) : Nonempty (A ≃ B) := by
  obtain ⟨e⟩ := h
  obtain ⟨f₁⟩ := thleq hn ⟨e.toEmbedding⟩
  obtain ⟨f₂⟩ := thleq hn ⟨e.symm.toEmbedding⟩
  exact Function.Embedding.antisymm f₁ f₂

/-- **Theorem 2 (Cardinal form)** (`four.tex:265-268`): for `1 ≤ n`,
`(n : Cardinal.{u}) * #A = (n : Cardinal.{u}) * #B` implies `#A = #B`. -/
theorem theq_cardinal {n : ℕ} (hn : 1 ≤ n) {A B : Type u}
    (h : (n : Cardinal.{u}) * #A = (n : Cardinal.{u}) * #B) : #A = #B :=
  le_antisymm (thleq_cardinal hn h.le) (thleq_cardinal hn h.ge)

end DivisionByFiniteNumber

/-! ### 2. Subtraction Laws and Valentine-Card Cantor--Bernstein Proofs (Section 6.1) -/

section ValentineProofs

/-- `valentineForwardLevel B f k` is the set of elements of `A` reached at stage `k` of the
forward Valentine-passing process starting from `Bᶜ` along `a ↦ (f a : A)`. -/
@[expose] def valentineForwardLevel {A : Type u} (B : Set A) (f : A → B) : ℕ → Set A
  | 0 => Bᶜ
  | k + 1 => (fun x : A ↦ (f x : A)) '' valentineForwardLevel B f k

@[simp]
theorem valentineForwardLevel_zero {A : Type u} (B : Set A) (f : A → B) :
    valentineForwardLevel B f 0 = Bᶜ :=
  rfl

@[simp]
theorem valentineForwardLevel_succ {A : Type u} (B : Set A) (f : A → B) (k : ℕ) :
    valentineForwardLevel B f (k + 1) =
      (fun x : A ↦ (f x : A)) '' valentineForwardLevel B f k :=
  rfl

/-- Characterization of `a ∈ valentineForwardLevel B f k` via `k`-fold iteration of `f`. -/
theorem mem_valentineForwardLevel_iff {A : Type u} (B : Set A) (f : A → B) (k : ℕ) (a : A) :
    a ∈ valentineForwardLevel B f k ↔
      ∃ a₀ ∉ B, (fun x : A ↦ (f x : A))^[k] a₀ = a := by
  induction k generalizing a with
  | zero =>
    simp [valentineForwardLevel_zero]
  | succ k ih =>
    simp only [valentineForwardLevel_succ, Set.mem_image, ih, Function.iterate_succ_apply']
    constructor
    · rintro ⟨y, ⟨a₀, ha₀, rfl⟩, rfl⟩
      exact ⟨a₀, ha₀, rfl⟩
    · rintro ⟨a₀, ha₀, rfl⟩
      exact ⟨(fun x : A ↦ (f x : A))^[k] a₀, ⟨a₀, ha₀, rfl⟩, rfl⟩

private theorem valentineForwardLevel_subset_of_pos {A : Type u} (B : Set A) (f : A → B)
    {k : ℕ} (hk : 0 < k) : valentineForwardLevel B f k ⊆ B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rintro a ⟨x, _, rfl⟩
  exact (f x).2

private theorem valentineForwardLevel_disjoint {A : Type u} (B : Set A) {f : A → B}
    (hf : Function.Injective f) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (valentineForwardLevel B f j) (valentineForwardLevel B f k) := by
  have hstep : Function.Injective (fun x : A ↦ (f x : A)) :=
    Subtype.val_injective.comp hf
  rw [Set.disjoint_left]
  intro a haj hak
  obtain ⟨a₁, ha₁, ha1_eq⟩ := (mem_valentineForwardLevel_iff B f j a).mp haj
  obtain ⟨a₂, ha₂, ha2_eq⟩ := (mem_valentineForwardLevel_iff B f k a).mp hak
  have heq : (fun x : A ↦ (f x : A))^[k] a₂ = (fun x : A ↦ (f x : A))^[j] a₁ :=
    ha2_eq.trans ha1_eq.symm
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have heq' : (fun x : A ↦ (f x : A))^[j] ((fun x : A ↦ (f x : A))^[d + 1] a₂) =
        (fun x : A ↦ (f x : A))^[j] a₁ := by
      have hcomm : j + d + 1 = j + (d + 1) := by omega
      rw [hcomm, Function.iterate_add_apply] at heq
      exact heq
    have ha1_eq' := hstep.iterate j heq'
    rw [Function.iterate_succ_apply'] at ha1_eq'
    exact ha₁ (ha1_eq' ▸ (f ((fun x : A ↦ (f x : A))^[d] a₂)).2)
  · exact hjk rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have heq' : (fun x : A ↦ (f x : A))^[k] ((fun x : A ↦ (f x : A))^[d + 1] a₁) =
        (fun x : A ↦ (f x : A))^[k] a₂ := by
      have hcomm : k + d + 1 = k + (d + 1) := by omega
      rw [hcomm, Function.iterate_add_apply] at heq
      exact heq.symm
    have ha2_eq' := hstep.iterate k heq'
    rw [Function.iterate_succ_apply'] at ha2_eq'
    exact ha₂ (ha2_eq' ▸ (f ((fun x : A ↦ (f x : A))^[d] a₁)).2)

/-- Limiting map `A → B` of the forward Valentine-passing process: elements reached at some stage
`k` pass their Valentine to `f a`, while unreached elements (necessarily in `B`) keep their own
Valentine. -/
noncomputable def valentineForwardMap {A : Type u} (B : Set A) (f : A → B) (a : A) : B := by
  classical
  exact if h : ∃ k : ℕ, a ∈ valentineForwardLevel B f k then
    f a
  else
    ⟨a, by_contra fun ha ↦ h ⟨0, ha⟩⟩

theorem valentineForwardMap_of_mem {A : Type u} (B : Set A) (f : A → B) {a : A}
    (h : ∃ k : ℕ, a ∈ valentineForwardLevel B f k) :
    valentineForwardMap B f a = f a := by
  classical
  unfold valentineForwardMap
  split_ifs
  rfl

theorem valentineForwardMap_of_not_mem {A : Type u} (B : Set A) (f : A → B) {a : A}
    (ha : a ∈ B) (h : ¬ ∃ k : ℕ, a ∈ valentineForwardLevel B f k) :
    valentineForwardMap B f a = ⟨a, ha⟩ := by
  classical
  unfold valentineForwardMap
  split_ifs
  rfl

/-- For **any** function `f : A → B` (without assuming injectivity), `valentineForwardMap B f`
is surjective onto `B`. -/
theorem valentineForwardMap_surjective {A : Type u} (B : Set A) (f : A → B) :
    Function.Surjective (valentineForwardMap B f) := by
  classical
  intro b
  by_cases h : ∃ k : ℕ, (b : A) ∈ valentineForwardLevel B f k
  · obtain ⟨k, hk⟩ := h
    cases k with
    | zero =>
      exact absurd hk (by simp [b.2])
    | succ m =>
      obtain ⟨a, ha, hab⟩ := hk
      refine ⟨a, ?_⟩
      rw [valentineForwardMap_of_mem B f ⟨m, ha⟩]
      exact Subtype.ext hab
  · exact ⟨(b : A), valentineForwardMap_of_not_mem B f b.2 h⟩

/-- When `f : A → B` is injective, `valentineForwardMap B f` is injective. -/
theorem valentineForwardMap_injective {A : Type u} (B : Set A) {f : A → B}
    (hf : Function.Injective f) : Function.Injective (valentineForwardMap B f) := by
  classical
  intro a₁ a₂ heq
  by_cases h₁ : ∃ k : ℕ, a₁ ∈ valentineForwardLevel B f k <;>
    by_cases h₂ : ∃ k : ℕ, a₂ ∈ valentineForwardLevel B f k
  · rw [valentineForwardMap_of_mem B f h₁, valentineForwardMap_of_mem B f h₂] at heq
    exact hf heq
  · have ha₂ : a₂ ∈ B := by_contra fun ha ↦ h₂ ⟨0, ha⟩
    rw [valentineForwardMap_of_mem B f h₁, valentineForwardMap_of_not_mem B f ha₂ h₂] at heq
    obtain ⟨k, hk⟩ := h₁
    exact absurd ⟨k + 1, ⟨a₁, hk, congrArg Subtype.val heq⟩⟩ h₂
  · have ha₁ : a₁ ∈ B := by_contra fun ha ↦ h₁ ⟨0, ha⟩
    rw [valentineForwardMap_of_not_mem B f ha₁ h₁, valentineForwardMap_of_mem B f h₂] at heq
    obtain ⟨k, hk⟩ := h₂
    exact absurd ⟨k + 1, ⟨a₂, hk, (congrArg Subtype.val heq).symm⟩⟩ h₁
  · have ha₁ : a₁ ∈ B := by_contra fun ha ↦ h₁ ⟨0, ha⟩
    have ha₂ : a₂ ∈ B := by_contra fun ha ↦ h₂ ⟨0, ha⟩
    rw [valentineForwardMap_of_not_mem B f ha₁ h₁,
      valentineForwardMap_of_not_mem B f ha₂ h₂] at heq
    exact congrArg Subtype.val heq

/-- When `f : A → B` is injective, `valentineForwardMap B f` is a bijection `A → B`. -/
theorem valentineForwardMap_bijective {A : Type u} (B : Set A) {f : A → B}
    (hf : Function.Injective f) : Function.Bijective (valentineForwardMap B f) :=
  ⟨valentineForwardMap_injective B hf, valentineForwardMap_surjective B f⟩

/-- **Proposition 5 (Cantor--Bernstein theorem via forward Valentine passing)**
(`four.tex:559-605`): if `A ↪ B` and `B ↪ A`, then `A ≃ B`. -/
theorem cantorBernstein_via_forward_valentine {A : Type u} {B : Type v}
    (hAB : Nonempty (A ↪ B)) (hBA : Nonempty (B ↪ A)) : Nonempty (A ≃ B) := by
  obtain ⟨f⟩ := hAB
  obtain ⟨g⟩ := hBA
  let B' : Set A := Set.range g
  let f' : A → B' := fun a ↦ ⟨g (f a), f a, rfl⟩
  have hf' : Function.Injective f' := fun a₁ a₂ h ↦
    f.injective (g.injective (Subtype.ext_iff.mp h))
  let e₁ : A ≃ B' := Equiv.ofBijective (valentineForwardMap B' f')
    (valentineForwardMap_bijective B' hf')
  let e₂ : B ≃ B' := Equiv.ofInjective g g.injective
  exact ⟨e₁.trans e₂.symm⟩

/-- Finite-stage bijection `A → A` at step `k` of the forward Valentine-passing process:
elements in levels `< k` advance to `f a`, elements at level `k` return to their level-`0` origin
in `Bᶜ`, and all remaining elements stay fixed. -/
noncomputable def valentineForwardApprox {A : Type u} (B : Set A) (f : A → B)
    (k : ℕ) (a : A) : A := by
  classical
  exact if ∃ j < k, a ∈ valentineForwardLevel B f j then
    (f a : A)
  else if h : a ∈ valentineForwardLevel B f k then
    Classical.choose ((mem_valentineForwardLevel_iff B f k a).mp h)
  else
    a

private lemma valentineForwardApprox_of_lt {A : Type u} (B : Set A) (f : A → B) {k : ℕ} {a : A}
    (hlt : ∃ j < k, a ∈ valentineForwardLevel B f j) :
    valentineForwardApprox B f k a = (f a : A) := by
  classical
  unfold valentineForwardApprox
  split_ifs
  rfl

private lemma valentineForwardApprox_of_eq {A : Type u} (B : Set A) (f : A → B) {k : ℕ} {a : A}
    (hnlt : ¬ ∃ j < k, a ∈ valentineForwardLevel B f j)
    (hk : a ∈ valentineForwardLevel B f k) :
    ∃ a₀ ∈ valentineForwardLevel B f 0,
      (fun x : A ↦ (f x : A))^[k] a₀ = a ∧ valentineForwardApprox B f k a = a₀ := by
  classical
  have hspec := Classical.choose_spec ((mem_valentineForwardLevel_iff B f k a).mp hk)
  refine ⟨Classical.choose ((mem_valentineForwardLevel_iff B f k a).mp hk), hspec.1, hspec.2, ?_⟩
  unfold valentineForwardApprox
  split_ifs
  rfl

private lemma valentineForwardApprox_of_not_le {A : Type u} (B : Set A) (f : A → B) {k : ℕ} {a : A}
    (hnle : ∀ j ≤ k, a ∉ valentineForwardLevel B f j) :
    valentineForwardApprox B f k a = a := by
  classical
  unfold valentineForwardApprox
  split_ifs with h₁ h₂
  · obtain ⟨j, hj, haj⟩ := h₁
    exact absurd haj (hnle j (Nat.le_of_lt hj))
  · exact absurd h₂ (hnle k le_rfl)
  · rfl

@[simp]
theorem valentineForwardApprox_zero {A : Type u} (B : Set A) (f : A → B) (a : A) :
    valentineForwardApprox B f 0 a = a := by
  by_cases h0 : a ∈ valentineForwardLevel B f 0
  · obtain ⟨a₀, _, ha₀, heq⟩ :=
      valentineForwardApprox_of_eq B f (fun ⟨j, hj, _⟩ ↦ Nat.not_lt_zero j hj) h0
    exact heq.trans ha₀
  · exact valentineForwardApprox_of_not_le B f fun j hj ↦ by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact h0

/-- For every `k : ℕ`, when `f` is injective, `valentineForwardApprox B f k` is a bijection
`A → A`. -/
theorem valentineForwardApprox_bijective {A : Type u} (B : Set A) {f : A → B}
    (hf : Function.Injective f) (k : ℕ) :
    Function.Bijective (valentineForwardApprox B f k) := by
  have hstep_inj : Function.Injective (fun x : A ↦ (f x : A)) :=
    Subtype.val_injective.comp hf
  constructor
  · intro a₁ a₂ heq
    by_cases hlt₁ : ∃ j < k, a₁ ∈ valentineForwardLevel B f j <;>
      by_cases hlt₂ : ∃ j < k, a₂ ∈ valentineForwardLevel B f j
    · rw [valentineForwardApprox_of_lt B f hlt₁, valentineForwardApprox_of_lt B f hlt₂] at heq
      exact hstep_inj heq
    · obtain ⟨j₁, hj₁, ha₁⟩ := hlt₁
      have hmem₁ : (f a₁ : A) ∈ valentineForwardLevel B f (j₁ + 1) := ⟨a₁, ha₁, rfl⟩
      rw [valentineForwardApprox_of_lt B f ⟨j₁, hj₁, ha₁⟩] at heq
      by_cases hk₂ : a₂ ∈ valentineForwardLevel B f k
      · obtain ⟨a₀, ha₀, _, heq₂⟩ := valentineForwardApprox_of_eq B f hlt₂ hk₂
        rw [heq₂] at heq
        rw [heq] at hmem₁
        exact absurd ha₀ (Set.disjoint_left.mp
          (valentineForwardLevel_disjoint B hf (Nat.succ_ne_zero j₁)) hmem₁)
      · have hnle₂ : ∀ j ≤ k, a₂ ∉ valentineForwardLevel B f j := fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hjlt | rfl
          · exact fun haj ↦ hlt₂ ⟨j, hjlt, haj⟩
          · exact hk₂
        rw [valentineForwardApprox_of_not_le B f hnle₂] at heq
        rw [heq] at hmem₁
        exact absurd hmem₁ (hnle₂ (j₁ + 1) (Nat.succ_le_of_lt hj₁))
    · obtain ⟨j₂, hj₂, ha₂⟩ := hlt₂
      have hmem₂ : (f a₂ : A) ∈ valentineForwardLevel B f (j₂ + 1) := ⟨a₂, ha₂, rfl⟩
      rw [valentineForwardApprox_of_lt B f ⟨j₂, hj₂, ha₂⟩] at heq
      by_cases hk₁ : a₁ ∈ valentineForwardLevel B f k
      · obtain ⟨a₀, ha₀, _, heq₁⟩ := valentineForwardApprox_of_eq B f hlt₁ hk₁
        rw [heq₁] at heq
        rw [← heq] at hmem₂
        exact absurd ha₀ (Set.disjoint_left.mp
          (valentineForwardLevel_disjoint B hf (Nat.succ_ne_zero j₂)) hmem₂)
      · have hnle₁ : ∀ j ≤ k, a₁ ∉ valentineForwardLevel B f j := fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hjlt | rfl
          · exact fun haj ↦ hlt₁ ⟨j, hjlt, haj⟩
          · exact hk₁
        rw [valentineForwardApprox_of_not_le B f hnle₁] at heq
        rw [← heq] at hmem₂
        exact absurd hmem₂ (hnle₁ (j₂ + 1) (Nat.succ_le_of_lt hj₂))
    · by_cases hk₁ : a₁ ∈ valentineForwardLevel B f k <;>
        by_cases hk₂ : a₂ ∈ valentineForwardLevel B f k
      · obtain ⟨a₀₁, _, hs₁, heq₁⟩ := valentineForwardApprox_of_eq B f hlt₁ hk₁
        obtain ⟨a₀₂, _, hs₂, heq₂⟩ := valentineForwardApprox_of_eq B f hlt₂ hk₂
        rw [heq₁, heq₂] at heq
        rw [← hs₁, ← hs₂, heq]
      · obtain ⟨a₀₁, ha₀₁, _, heq₁⟩ := valentineForwardApprox_of_eq B f hlt₁ hk₁
        have hnle₂ : ∀ j ≤ k, a₂ ∉ valentineForwardLevel B f j := fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hjlt | rfl
          · exact fun haj ↦ hlt₂ ⟨j, hjlt, haj⟩
          · exact hk₂
        rw [heq₁, valentineForwardApprox_of_not_le B f hnle₂] at heq
        rw [heq] at ha₀₁
        exact absurd ha₀₁ (hnle₂ 0 (Nat.zero_le k))
      · have hnle₁ : ∀ j ≤ k, a₁ ∉ valentineForwardLevel B f j := fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hjlt | rfl
          · exact fun haj ↦ hlt₁ ⟨j, hjlt, haj⟩
          · exact hk₁
        obtain ⟨a₀₂, ha₀₂, _, heq₂⟩ := valentineForwardApprox_of_eq B f hlt₂ hk₂
        rw [valentineForwardApprox_of_not_le B f hnle₁, heq₂] at heq
        rw [← heq] at ha₀₂
        exact absurd ha₀₂ (hnle₁ 0 (Nat.zero_le k))
      · have hnle₁ : ∀ j ≤ k, a₁ ∉ valentineForwardLevel B f j := fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hjlt | rfl
          · exact fun haj ↦ hlt₁ ⟨j, hjlt, haj⟩
          · exact hk₁
        have hnle₂ : ∀ j ≤ k, a₂ ∉ valentineForwardLevel B f j := fun j hj ↦ by
          rcases lt_or_eq_of_le hj with hjlt | rfl
          · exact fun haj ↦ hlt₂ ⟨j, hjlt, haj⟩
          · exact hk₂
        rw [valentineForwardApprox_of_not_le B f hnle₁,
          valentineForwardApprox_of_not_le B f hnle₂] at heq
        exact heq
  · intro y
    by_cases hy : ∃ m ≤ k, y ∈ valentineForwardLevel B f m
    · obtain ⟨m, hm, hym⟩ := hy
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · let a := (fun x : A ↦ (f x : A))^[k] y
        have ha : a ∈ valentineForwardLevel B f k :=
          (mem_valentineForwardLevel_iff B f k a).mpr ⟨y, hym, rfl⟩
        have hnot : ¬ ∃ j < k, a ∈ valentineForwardLevel B f j := by
          rintro ⟨j, hj, haj⟩
          exact Set.disjoint_left.mp
            (valentineForwardLevel_disjoint B hf (Nat.ne_of_lt hj)) haj ha
        obtain ⟨a₀, _, hs, heq⟩ := valentineForwardApprox_of_eq B f hnot ha
        exact ⟨a, heq.trans (hstep_inj.iterate k hs)⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
        obtain ⟨a, ha, rfl⟩ := hym
        exact ⟨a, valentineForwardApprox_of_lt B f ⟨j, Nat.lt_of_succ_le hm, ha⟩⟩
    · push Not at hy
      exact ⟨y, valentineForwardApprox_of_not_le B f hy⟩

/-- For every `a : A`, `valentineForwardApprox B f k a` agrees with
`(valentineForwardMap B f a : A)` for all sufficiently large `k`. -/
theorem valentineForwardApprox_stabilizes {A : Type u} (B : Set A) (f : A → B) (a : A) :
    ∃ K : ℕ, ∀ k ≥ K,
      valentineForwardApprox B f k a = (valentineForwardMap B f a : A) := by
  classical
  by_cases h : ∃ m : ℕ, a ∈ valentineForwardLevel B f m
  · obtain ⟨m, hm⟩ := h
    refine ⟨m + 1, fun k hk ↦ ?_⟩
    rw [valentineForwardApprox_of_lt B f ⟨m, Nat.lt_of_succ_le hk, hm⟩,
      valentineForwardMap_of_mem B f ⟨m, hm⟩]
  · refine ⟨0, fun k _ ↦ ?_⟩
    have haB : a ∈ B := by_contra fun ha ↦ h ⟨0, ha⟩
    rw [valentineForwardApprox_of_not_le B f fun j _ hj ↦ h ⟨j, hj⟩,
      valentineForwardMap_of_not_mem B f haB h]

/-- `clawBackLevel B f k` is the set of elements of `B` that have demanded their Valentine back
by stage `k` of the clawing-back process. -/
@[expose] def clawBackLevel {A : Type u} (B : Set A) (f : A → B) : ℕ → Set B
  | 0 => { b : B | ¬ ∃ a : A, f a = b }
  | k + 1 => { b : B | ∀ a : A, f a = b → ∃ b' : B, (b' : A) = a ∧ b' ∈ clawBackLevel B f k }

@[simp]
theorem mem_clawBackLevel_zero {A : Type u} (B : Set A) (f : A → B) (b : B) :
    b ∈ clawBackLevel B f 0 ↔ ¬ ∃ a : A, f a = b :=
  Iff.rfl

@[simp]
theorem mem_clawBackLevel_succ {A : Type u} (B : Set A) (f : A → B) (k : ℕ) (b : B) :
    b ∈ clawBackLevel B f (k + 1) ↔
      ∀ a : A, f a = b → ∃ b' : B, (b' : A) = a ∧ b' ∈ clawBackLevel B f k :=
  Iff.rfl

private lemma clawBackLevel_succ_subset {A : Type u} (B : Set A) (f : A → B) (k : ℕ) :
    clawBackLevel B f k ⊆ clawBackLevel B f (k + 1) := by
  induction k with
  | zero =>
    intro b hb a ha
    exact absurd ⟨a, ha⟩ ((mem_clawBackLevel_zero B f b).mp hb)
  | succ k ih =>
    intro b hb a ha
    obtain ⟨b', hb'a, hb'k⟩ := (mem_clawBackLevel_succ B f k b).mp hb a ha
    exact ⟨b', hb'a, ih hb'k⟩

theorem clawBackLevel_mono {A : Type u} (B : Set A) (f : A → B) {j k : ℕ} (hjk : j ≤ k) :
    clawBackLevel B f j ⊆ clawBackLevel B f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    exact Set.Subset.trans (ih (Nat.le_add_right j d)) (clawBackLevel_succ_subset B f (j + d))

/-- Limiting map `A → B` after $\omega$ steps of clawing-back: elements of `B` that demanded their
Valentine back at some finite stage keep their own Valentine, while all other elements of `A`
leave their Valentine at `f a`. -/
noncomputable def clawBackMap {A : Type u} (B : Set A) (f : A → B) (a : A) : B := by
  classical
  exact if h : ∃ ha : a ∈ B, ∃ k : ℕ, (⟨a, ha⟩ : B) ∈ clawBackLevel B f k then
    ⟨a, h.1⟩
  else
    f a

theorem clawBackMap_of_mem {A : Type u} (B : Set A) (f : A → B) {a : A}
    (ha : a ∈ B) {k : ℕ} (hk : (⟨a, ha⟩ : B) ∈ clawBackLevel B f k) :
    clawBackMap B f a = ⟨a, ha⟩ := by
  classical
  unfold clawBackMap
  split_ifs with h
  · rfl
  · exact absurd ⟨ha, k, hk⟩ h

theorem clawBackMap_of_not_mem {A : Type u} (B : Set A) (f : A → B) {a : A}
    (h : ¬ ∃ ha : a ∈ B, ∃ k : ℕ, (⟨a, ha⟩ : B) ∈ clawBackLevel B f k) :
    clawBackMap B f a = f a := by
  classical
  unfold clawBackMap
  split_ifs
  rfl

/-- When `f : A → B` is finite-to-one, `clawBackMap B f` is surjective after $\omega$ steps. -/
theorem clawBackMap_surjective_of_finiteToOne {A : Type u} (B : Set A) (f : A → B)
    (hfin : ∀ b : B, Finite { a : A // f a = b }) :
    Function.Surjective (clawBackMap B f) := by
  classical
  intro b
  by_cases hb : ∃ k : ℕ, b ∈ clawBackLevel B f k
  · obtain ⟨k, hk⟩ := hb
    exact ⟨(b : A), clawBackMap_of_mem B f b.2 hk⟩
  · by_contra hnot
    push Not at hnot
    have hall : ∀ x : { a : A // f a = b },
        ∃ k : ℕ, ∃ ha : x.1 ∈ B, (⟨x.1, ha⟩ : B) ∈ clawBackLevel B f k := by
      rintro ⟨a, ha⟩
      by_contra hnone
      push Not at hnone
      have hcb : clawBackMap B f a = f a :=
        clawBackMap_of_not_mem B f fun ⟨haB, k, hk⟩ ↦ hnone k haB hk
      exact hnot a (hcb.trans ha)
    have hft : Fintype { a : A // f a = b } := Fintype.ofFinite { a : A // f a = b }
    let g : { a : A // f a = b } → ℕ := fun x ↦ Classical.choose (hall x)
    let K : ℕ := (Finset.univ : Finset { a : A // f a = b }).sup g
    have hbK : b ∈ clawBackLevel B f (K + 1) := by
      intro a ha
      let x : { a' : A // f a' = b } := ⟨a, ha⟩
      obtain ⟨haB, hk⟩ := Classical.choose_spec (hall x)
      have hle : g x ≤ K := Finset.le_sup (f := g) (Finset.mem_univ x)
      exact ⟨⟨a, haB⟩, rfl, clawBackLevel_mono B f hle hk⟩
    exact hb ⟨K + 1, hbK⟩

/-- When `f : A → B` is injective, `clawBackMap B f` is injective. -/
theorem clawBackMap_injective_of_injective {A : Type u} (B : Set A) {f : A → B}
    (hf : Function.Injective f) : Function.Injective (clawBackMap B f) := by
  classical
  intro a₁ a₂ heq
  by_cases h₁ : ∃ ha : a₁ ∈ B, ∃ k : ℕ, (⟨a₁, ha⟩ : B) ∈ clawBackLevel B f k <;>
    by_cases h₂ : ∃ ha : a₂ ∈ B, ∃ k : ℕ, (⟨a₂, ha⟩ : B) ∈ clawBackLevel B f k
  · obtain ⟨ha₁, k₁, hk₁⟩ := h₁
    obtain ⟨ha₂, k₂, hk₂⟩ := h₂
    rw [clawBackMap_of_mem B f ha₁ hk₁, clawBackMap_of_mem B f ha₂ hk₂] at heq
    exact congrArg Subtype.val heq
  · obtain ⟨ha₁, k₁, hk₁⟩ := h₁
    rw [clawBackMap_of_mem B f ha₁ hk₁, clawBackMap_of_not_mem B f h₂] at heq
    cases k₁ with
    | zero =>
      exact absurd ⟨a₂, heq.symm⟩ ((mem_clawBackLevel_zero B f ⟨a₁, ha₁⟩).mp hk₁)
    | succ m =>
      obtain ⟨b', hb'a, hb'm⟩ := (mem_clawBackLevel_succ B f m ⟨a₁, ha₁⟩).mp hk₁ a₂ heq.symm
      have ha₂ : a₂ ∈ B := hb'a ▸ b'.2
      have hk₂ : (⟨a₂, ha₂⟩ : B) ∈ clawBackLevel B f m := by
        have hb'eq : (⟨a₂, ha₂⟩ : B) = b' := Subtype.ext hb'a.symm
        exact hb'eq ▸ hb'm
      exact absurd ⟨ha₂, m, hk₂⟩ h₂
  · obtain ⟨ha₂, k₂, hk₂⟩ := h₂
    rw [clawBackMap_of_not_mem B f h₁, clawBackMap_of_mem B f ha₂ hk₂] at heq
    cases k₂ with
    | zero =>
      exact absurd ⟨a₁, heq⟩ ((mem_clawBackLevel_zero B f ⟨a₂, ha₂⟩).mp hk₂)
    | succ m =>
      obtain ⟨b', hb'a, hb'm⟩ := (mem_clawBackLevel_succ B f m ⟨a₂, ha₂⟩).mp hk₂ a₁ heq
      have ha₁ : a₁ ∈ B := hb'a ▸ b'.2
      have hk₁ : (⟨a₁, ha₁⟩ : B) ∈ clawBackLevel B f m := by
        have hb'eq : (⟨a₁, ha₁⟩ : B) = b' := Subtype.ext hb'a.symm
        exact hb'eq ▸ hb'm
      exact absurd ⟨ha₁, m, hk₁⟩ h₁
  · rw [clawBackMap_of_not_mem B f h₁, clawBackMap_of_not_mem B f h₂] at heq
    exact hf heq

/-- When `f : A → B` is injective, `clawBackMap B f` is a bijection `A → B`. -/
theorem clawBackMap_bijective_of_injective {A : Type u} (B : Set A) {f : A → B}
    (hf : Function.Injective f) : Function.Bijective (clawBackMap B f) := by
  have hfin : ∀ b : B, Finite { a : A // f a = b } := fun b ↦
    @Finite.of_subsingleton _ ⟨fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ Subtype.ext (hf (h₁.trans h₂.symm))⟩
  exact ⟨clawBackMap_injective_of_injective B hf, clawBackMap_surjective_of_finiteToOne B f hfin⟩

/-- **Proposition 5 (Cantor--Bernstein theorem via clawing-back)** (`four.tex:559-624`):
if `A ↪ B` and `B ↪ A`, then `A ≃ B`. -/
theorem cantorBernstein_via_clawBack {A : Type u} {B : Type v}
    (hAB : Nonempty (A ↪ B)) (hBA : Nonempty (B ↪ A)) : Nonempty (A ≃ B) := by
  obtain ⟨f⟩ := hAB
  obtain ⟨g⟩ := hBA
  let B' : Set A := Set.range g
  let f' : A → B' := fun a ↦ ⟨g (f a), f a, rfl⟩
  have hf' : Function.Injective f' := fun a₁ a₂ h ↦
    f.injective (g.injective (Subtype.ext_iff.mp h))
  let e₁ : A ≃ B' := Equiv.ofBijective (clawBackMap B' f')
    (clawBackMap_bijective_of_injective B' hf')
  let e₂ : B ≃ B' := Equiv.ofInjective g g.injective
  exact ⟨e₁.trans e₂.symm⟩

/-- Underlying map `ℕ ⊕ (ℕ × ℕ) → ℕ × ℕ` for the non-finite-to-one clawing-back counterexample:
`(0, 0)` receives preimages `(i + 1, 0)` for all `i : ℕ`, each `(i + 1, 0)` sits at the end of a
finite chain `(i + 1, i + 1) → (i + 1, i) → ⋯ → (i + 1, 0) → (0, 0)`, while `(0, 1)` receives
`Sum.inl n` (which never claws back) and `(0, j) → (0, j + 1)` forms an infinite ray. -/
def clawBackCounterexampleRaw : ℕ ⊕ (ℕ × ℕ) → ℕ × ℕ
  | Sum.inl _ => (0, 1)
  | Sum.inr (0, j) => (0, j + 1)
  | Sum.inr (_ + 1, 0) => (0, 0)
  | Sum.inr (i + 1, j + 1) => if j < i then (i + 1, j) else (0, 1)

/-- Target subset `Set.range Sum.inr` in `ℕ ⊕ (ℕ × ℕ)` for the clawing-back counterexample. -/
def clawBackCounterexampleTarget : Set (ℕ ⊕ (ℕ × ℕ)) :=
  Set.range Sum.inr

/-- Map `ℕ ⊕ (ℕ × ℕ) → clawBackCounterexampleTarget` for the clawing-back counterexample. -/
def clawBackCounterexampleMap (x : ℕ ⊕ (ℕ × ℕ)) : clawBackCounterexampleTarget :=
  ⟨Sum.inr (clawBackCounterexampleRaw x), clawBackCounterexampleRaw x, rfl⟩

private lemma clawBackCounterexample_step_eq (m j : ℕ) (hjm : j < m) :
    clawBackCounterexampleMap (Sum.inr (m + 1, j + 1)) =
      ⟨Sum.inr (m + 1, j), (m + 1, j), rfl⟩ := by
  apply Subtype.ext
  change Sum.inr (if j < m then (m + 1, j) else (0, 1)) = Sum.inr (m + 1, j)
  split_ifs
  rfl

private lemma clawBackCounterexample_mem_of_le (i j : ℕ) (hji : j ≤ i) :
    (⟨Sum.inr (i + 1, j), (i + 1, j), rfl⟩ : clawBackCounterexampleTarget) ∈
      clawBackLevel clawBackCounterexampleTarget clawBackCounterexampleMap (i - j) := by
  obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hji
  have hsub : i - j = d := by omega
  rw [hsub]
  clear hji hsub
  induction d generalizing j with
  | zero =>
    have hj : j = i := by omega
    rcases hj with rfl
    rw [mem_clawBackLevel_zero]
    rintro ⟨x, hx⟩
    have hx' : clawBackCounterexampleRaw x = (j + 1, j) :=
      Sum.inr.inj (Subtype.ext_iff.mp hx)
    rcases x with n | ⟨a, b⟩
    · simp [clawBackCounterexampleRaw] at hx'
    · rcases a with _ | a
      · simp [clawBackCounterexampleRaw] at hx'
      · rcases b with _ | b
        · simp [clawBackCounterexampleRaw] at hx'
        · simp only [clawBackCounterexampleRaw] at hx'
          split_ifs at hx' with hlt
          · obtain ⟨ha_eq, _⟩ := Prod.ext_iff.mp hx'
            have ha' : a = j := Nat.succ.inj ha_eq
            omega
          · simp at hx'
  | succ d ih =>
    have hj_lt : j < i := by omega
    rw [mem_clawBackLevel_succ]
    intro x hx
    have hx' : clawBackCounterexampleRaw x = (i + 1, j) :=
      Sum.inr.inj (Subtype.ext_iff.mp hx)
    rcases x with n | ⟨a, b⟩
    · simp [clawBackCounterexampleRaw] at hx'
    · rcases a with _ | a
      · simp [clawBackCounterexampleRaw] at hx'
      · rcases b with _ | b
        · simp [clawBackCounterexampleRaw] at hx'
        · simp only [clawBackCounterexampleRaw] at hx'
          split_ifs at hx' with hlt
          · obtain ⟨ha_eq, hb_eq⟩ := Prod.ext_iff.mp hx'
            have ha' : a = i := Nat.succ.inj ha_eq
            rcases ha' with rfl
            rcases hb_eq with rfl
            exact ⟨⟨Sum.inr (a + 1, b + 1), (a + 1, b + 1), rfl⟩, rfl,
              ih (b + 1) (by omega)⟩
          · simp at hx'

private lemma clawBackCounterexample_not_mem_zero_zero (k : ℕ) :
    (⟨Sum.inr (0, 0), (0, 0), rfl⟩ : clawBackCounterexampleTarget) ∉
      clawBackLevel clawBackCounterexampleTarget clawBackCounterexampleMap k := by
  intro hk
  cases k with
  | zero =>
    rw [mem_clawBackLevel_zero] at hk
    exact hk ⟨Sum.inr (1, 0), rfl⟩
  | succ m =>
    rw [mem_clawBackLevel_succ] at hk
    have hpre : clawBackCounterexampleMap (Sum.inr (m + 2, 0)) =
        ⟨Sum.inr (0, 0), (0, 0), rfl⟩ := rfl
    obtain ⟨b', hb'a, hb'm⟩ := hk (Sum.inr (m + 2, 0)) hpre
    have hb'eq : b' = ⟨Sum.inr (m + 2, 0), (m + 2, 0), rfl⟩ := Subtype.ext hb'a
    rw [hb'eq] at hb'm
    clear hb'eq hb'a hpre hk
    have hmem : ∀ d j : ℕ, j ≤ m + 1 →
        (⟨Sum.inr (m + 2, j), (m + 2, j), rfl⟩ : clawBackCounterexampleTarget) ∈
          clawBackLevel clawBackCounterexampleTarget clawBackCounterexampleMap d →
        m + 1 - j ≤ d := by
      intro d
      induction d with
      | zero =>
        intro j hjm h0
        rw [mem_clawBackLevel_zero] at h0
        by_contra hne
        have hlt : j < m + 1 := by omega
        exact h0 ⟨Sum.inr (m + 2, j + 1), clawBackCounterexample_step_eq (m + 1) j hlt⟩
      | succ d ihd =>
        intro j hjm hd1
        by_cases hj : j = m + 1
        · subst hj
          simp
        · have hlt : j < m + 1 := lt_of_le_of_ne hjm hj
          rw [mem_clawBackLevel_succ] at hd1
          obtain ⟨b'', hb''a, hb''d⟩ := hd1 (Sum.inr (m + 2, j + 1))
            (clawBackCounterexample_step_eq (m + 1) j hlt)
          have hb''eq : b'' = ⟨Sum.inr (m + 2, j + 1), (m + 2, j + 1), rfl⟩ :=
            Subtype.ext hb''a
          have hle := ihd (j + 1) hlt (hb''eq ▸ hb''d)
          omega
    have hle := hmem m 0 (Nat.zero_le _) hb'm
    omega

private def clawBackChainNode (m : ℕ) (j : Fin (m + 2)) : clawBackCounterexampleTarget :=
  ⟨Sum.inr (if j.val = m + 1 then (0, 0) else (m + 1, m - j.val)), _, rfl⟩

/-- **Counterexample to $\omega$-step surjectivity of clawing-back for non-finite-to-one maps**:
on `ℕ ⊕ (ℕ × ℕ)` with `B = Set.range Sum.inr`, `(0, 0)` has infinitely many finite claw-back
chains of lengths `1, 2, 3, ...`, `(0, 0)` never enters `clawBackLevel B f k` for any `k : ℕ`,
and `¬ Function.Surjective (clawBackMap B f)`. -/
theorem clawBackMap_not_surjective_counterexample :
    ∃ (B : Set (ℕ ⊕ (ℕ × ℕ))) (f : (ℕ ⊕ (ℕ × ℕ)) → B),
      B = Set.range Sum.inr ∧
      (∀ m : ℕ, ∃ chain : Fin (m + 2) → B,
        chain 0 ∈ clawBackLevel B f 0 ∧
        (∀ j : Fin (m + 1), f (chain j.castSucc : ℕ ⊕ (ℕ × ℕ)) = chain j.succ) ∧
        (chain ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : ℕ ⊕ (ℕ × ℕ)) = Sum.inr (0, 0) ∧
        (chain 0 : ℕ ⊕ (ℕ × ℕ)) = Sum.inr (m + 1, m)) ∧
      (∀ (k : ℕ) (b₀ : B), (b₀ : ℕ ⊕ (ℕ × ℕ)) = Sum.inr (0, 0) →
        b₀ ∉ clawBackLevel B f k) ∧
      ¬ Function.Surjective (clawBackMap B f) := by
  refine ⟨clawBackCounterexampleTarget, clawBackCounterexampleMap, rfl, ?_, ?_, ?_⟩
  · intro m
    refine ⟨clawBackChainNode m, ?_, ?_, ?_, ?_⟩
    · have h0 : clawBackChainNode m 0 =
          ⟨Sum.inr (m + 1, m), (m + 1, m), rfl⟩ := by
        apply Subtype.ext
        simp [clawBackChainNode]
      rw [h0]
      have hmem := clawBackCounterexample_mem_of_le m m le_rfl
      have hsub : m - m = 0 := Nat.sub_self m
      rw [hsub] at hmem
      exact hmem
    · intro j
      have hj1 : j.val ≠ m + 1 := Nat.ne_of_lt j.isLt
      have hj_eq : clawBackChainNode m j.castSucc =
          ⟨Sum.inr (m + 1, m - j.val), (m + 1, m - j.val), rfl⟩ := by
        apply Subtype.ext
        simp [clawBackChainNode, hj1]
      rw [hj_eq]
      by_cases hj2 : j.val + 1 = m + 1
      · have hj2_eq : clawBackChainNode m j.succ = ⟨Sum.inr (0, 0), (0, 0), rfl⟩ := by
          apply Subtype.ext
          simp [clawBackChainNode, hj2]
        rw [hj2_eq]
        have hsub : m - j.val = 0 := by omega
        rw [hsub]
        rfl
      · have hj2_eq : clawBackChainNode m j.succ =
            ⟨Sum.inr (m + 1, m - (j.val + 1)), (m + 1, m - (j.val + 1)), rfl⟩ := by
          apply Subtype.ext
          have hj2' : j.val ≠ m := by omega
          simp [clawBackChainNode, hj2']
        rw [hj2_eq]
        have hsub : m - j.val = (m - (j.val + 1)) + 1 := by omega
        rw [hsub]
        exact clawBackCounterexample_step_eq m (m - (j.val + 1)) (by omega)
    · simp [clawBackChainNode]
    · simp [clawBackChainNode]
  · intro k b₀ hb₀
    have hb₀_eq : b₀ = ⟨Sum.inr (0, 0), (0, 0), rfl⟩ := Subtype.ext hb₀
    exact hb₀_eq ▸ clawBackCounterexample_not_mem_zero_zero k
  · intro hsurj
    obtain ⟨a, ha⟩ := hsurj ⟨Sum.inr (0, 0), (0, 0), rfl⟩
    by_cases hmem : ∃ haB : a ∈ clawBackCounterexampleTarget, ∃ k : ℕ,
        (⟨a, haB⟩ : clawBackCounterexampleTarget) ∈
          clawBackLevel clawBackCounterexampleTarget clawBackCounterexampleMap k
    · obtain ⟨haB, k, hk⟩ := hmem
      rw [clawBackMap_of_mem clawBackCounterexampleTarget clawBackCounterexampleMap haB hk] at ha
      rw [ha] at hk
      exact clawBackCounterexample_not_mem_zero_zero k hk
    · rw [clawBackMap_of_not_mem clawBackCounterexampleTarget clawBackCounterexampleMap hmem] at ha
      have ha' : clawBackCounterexampleRaw a = (0, 0) :=
        Sum.inr.inj (Subtype.ext_iff.mp ha)
      rcases a with n | ⟨i, j⟩
      · simp [clawBackCounterexampleRaw] at ha'
      · rcases i with _ | i
        · simp [clawBackCounterexampleRaw] at ha'
        · rcases j with _ | j
          · have hmem' : (⟨Sum.inr (i + 1, 0), (i + 1, 0), rfl⟩ :
                clawBackCounterexampleTarget) ∈
                clawBackLevel clawBackCounterexampleTarget clawBackCounterexampleMap i := by
              simpa using clawBackCounterexample_mem_of_le i 0 (Nat.zero_le i)
            exact hmem ⟨⟨(i + 1, 0), rfl⟩, i, hmem'⟩
          · simp only [clawBackCounterexampleRaw] at ha'
            split_ifs at ha' with hle <;> simp at ha'

/-- The counterexample map `clawBackCounterexampleMap` is not finite-to-one: the fiber over
`(0, 0)` contains `Sum.inr (i + 1, 0)` for every `i : ℕ`. -/
theorem clawBackCounterexample_not_finiteToOne :
    ¬ ∀ b : clawBackCounterexampleTarget,
      Finite { a : ℕ ⊕ (ℕ × ℕ) // clawBackCounterexampleMap a = b } := by
  intro hfin
  have hfib := hfin ⟨Sum.inr (0, 0), (0, 0), rfl⟩
  let g : ℕ ↪ { a : ℕ ⊕ (ℕ × ℕ) //
      clawBackCounterexampleMap a = ⟨Sum.inr (0, 0), (0, 0), rfl⟩ } :=
    ⟨fun i ↦ ⟨Sum.inr (i + 1, 0), rfl⟩, fun i₁ i₂ h ↦ by
      have h' := Prod.ext_iff.mp (Sum.inr.inj (Subtype.ext_iff.mp h))
      omega⟩
  have hinf : Infinite { a : ℕ ⊕ (ℕ × ℕ) //
      clawBackCounterexampleMap a = ⟨Sum.inr (0, 0), (0, 0), rfl⟩ } :=
    Infinite.of_injective g g.injective
  exact hinf.not_finite hfib

end ValentineProofs

section SubtractionPropositions

/-- **Proposition 6 (Multiple swallowing, indexed form)** (`four.tex:639-652`): a finite
`Fin n`-indexed disjoint union of sets swallowed by `B` is swallowed by `B`. -/
theorem multi_swallow {n : ℕ} {A : Fin n → Type u} {B : Type v}
    (h : ∀ i : Fin n, Set.Swallows (A i) B) :
    Set.Swallows ((i : Fin n) × A i) B :=
  Set.Swallows.sigma_fin h

/-- **Proposition 6 (Multiple swallowing, constant form)** (`four.tex:639-652`): if `A` is
swallowed by `B`, then `Fin n × A` is swallowed by `B`. -/
theorem multi_swallow_const {n : ℕ} {A : Type u} {B : Type v}
    (h : Set.Swallows A B) :
    Set.Swallows (Fin n × A) B :=
  Set.Swallows.prod_fin h

/-- **Proposition 7 (Tarski subtraction lemma, injection form)** (`four.tex:657-666`):
`A ⊕ C ↪ B ⊕ C` yields `A₀ : Set A` with `Set.Swallows A₀ C` and `↥A₀ᶜ ↪ B`. -/
theorem sub_le_swallow {A : Type u} {B : Type v} {C : Type w}
    (h : Nonempty (A ⊕ C ↪ B ⊕ C)) :
    ∃ A₀ : Set A, Set.Swallows A₀ C ∧ Nonempty (↥A₀ᶜ ↪ B) :=
  let ⟨f⟩ := h
  Function.Embedding.sum_cancel_right_sub f

/-- **Proposition 8 (Tarski subtraction lemma, bijection form)** (`four.tex:668-677`):
`A ⊕ C ≃ B ⊕ C` yields `A₀ : Set A` and `B₀ : Set B` with `Set.Swallows A₀ C`,
`Set.Swallows B₀ C`, and `↥A₀ᶜ ≃ ↥B₀ᶜ`. -/
theorem sub_eq_swallow {A : Type u} {B : Type v} {C : Type w}
    (h : Nonempty (A ⊕ C ≃ B ⊕ C)) :
    ∃ (A₀ : Set A) (B₀ : Set B),
      Set.Swallows A₀ C ∧ Set.Swallows B₀ C ∧ Nonempty (↥A₀ᶜ ≃ ↥B₀ᶜ) :=
  let ⟨e⟩ := h
  Equiv.sum_cancel_right_sub e

/-- **Proposition 9 (Two-copy swallowing cancellation)** (`four.tex:679-684`):
`A ⊕ C ↪ B ⊕ (Fin 2 × C)` implies `A ↪ B ⊕ C`. -/
theorem cancel_two_swallow {A : Type u} {B : Type v} {C : Type w}
    (h : Nonempty (A ⊕ C ↪ B ⊕ (Fin 2 × C))) :
    Nonempty (A ↪ B ⊕ C) :=
  Function.Embedding.add_cancel_two_mul h

/-- **Proposition 10 (General subtraction inequality)** (`four.tex:699-707`): for `m < n`,
`A ⊕ (Fin m × C) ↪ B ⊕ (Fin n × C)` implies `A ↪ B ⊕ (Fin (n - m) × C)`. -/
theorem sub_mul_le {m n : ℕ} {A : Type u} {B : Type v} {C : Type w}
    (hmn : m < n) (h : Nonempty (A ⊕ (Fin m × C) ↪ B ⊕ (Fin n × C))) :
    Nonempty (A ↪ B ⊕ (Fin (n - m) × C)) :=
  Function.Embedding.add_mul_fin_le hmn h

/-- **Proposition 11 (Pre-swallowing cancellation, injection form)** (`four.tex:716-725`):
for `1 ≤ n`, `A ⊕ (Fin n × C) ↪ B ⊕ (Fin n × C)` implies `A ⊕ C ↪ B ⊕ C`. -/
theorem preswallow_le {n : ℕ} {A : Type u} {B : Type v} {C : Type w}
    (hn : 1 ≤ n) (h : Nonempty (A ⊕ (Fin n × C) ↪ B ⊕ (Fin n × C))) :
    Nonempty (A ⊕ C ↪ B ⊕ C) :=
  Function.Embedding.add_mul_fin_cancel_le hn h

/-- **Proposition 12 (Pre-swallowing cancellation, bijection form)** (`four.tex:728-737`):
for `1 ≤ n`, `A ⊕ (Fin n × C) ≃ B ⊕ (Fin n × C)` implies `A ⊕ C ≃ B ⊕ C`. -/
theorem preswallow_eq {n : ℕ} {A : Type u} {B : Type v} {C : Type w}
    (hn : 1 ≤ n) (h : Nonempty (A ⊕ (Fin n × C) ≃ B ⊕ (Fin n × C))) :
    Nonempty (A ⊕ C ≃ B ⊕ C) :=
  Equiv.add_mul_fin_cancel hn h

/-- **Proposition 13 (Swallowing cancellation)** (`four.tex:741-749`): for `1 ≤ n`,
`Set.Swallows A (Fin n × C)` implies `Set.Swallows A C`. -/
theorem swallow_mul_right {n : ℕ} {A : Type u} {C : Type v}
    (hn : 1 ≤ n) (h : Set.Swallows A (Fin n × C)) : Set.Swallows A C :=
  h.of_fin_mul_right hn

theorem exists_infinite_suit_fiber {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) :
    ∃ i : Fin n, { k : ℕ | (s (a, k)).1 = i }.Infinite := by
  by_contra hnot
  push Not at hnot
  have huniv : (Set.univ : Set ℕ) = ⋃ i : Fin n, { k : ℕ | (s (a, k)).1 = i } := by
    ext k
    simp
  have hfin : (Set.univ : Set ℕ).Finite := by
    rw [huniv]
    exact Set.finite_iUnion fun i ↦ hnot i
  exact Set.infinite_univ hfin

/-- Smallest suit `i : Fin n` occurring infinitely often along the chain `k ↦ s (a, k)`. -/
noncomputable def chainLimitingSuit {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) : Fin n := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, { k : ℕ | (s (a, k)).1 = ⟨m, hm⟩ }.Infinite :=
    let ⟨i, hi⟩ := exists_infinite_suit_fiber s a
    ⟨i.val, i.isLt, hi⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

theorem chainLimitingSuit_infinite {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) :
    { k : ℕ | (s (a, k)).1 = chainLimitingSuit s a }.Infinite := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, { k : ℕ | (s (a, k)).1 = ⟨m, hm⟩ }.Infinite :=
    let ⟨i, hi⟩ := exists_infinite_suit_fiber s a
    ⟨i.val, i.isLt, hi⟩
  exact (Nat.find_spec hex).2

theorem chainLimitingSuit_minimal {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) {j : Fin n}
    (hj : j < chainLimitingSuit s a) :
    { k : ℕ | (s (a, k)).1 = j }.Finite := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, { k : ℕ | (s (a, k)).1 = ⟨m, hm⟩ }.Infinite :=
    let ⟨i, hi⟩ := exists_infinite_suit_fiber s a
    ⟨i.val, i.isLt, hi⟩
  by_contra hinf
  exact Nat.find_min hex hj ⟨j.isLt, hinf⟩

/-- Predicate selecting indices `k` where `s (a, k)` has suit `chainLimitingSuit s a` and follows
all cards of strictly smaller suit. -/
def trimmedPred {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) (k : ℕ) : Prop :=
  (s (a, k)).1 = chainLimitingSuit s a ∧
    ∀ m : ℕ, (s (a, m)).1 < chainLimitingSuit s a → m < k

private theorem trimmedPred_infinite {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) :
    { k : ℕ | trimmedPred s a k }.Infinite := by
  have hlow_fin : { m : ℕ | (s (a, m)).1 < chainLimitingSuit s a }.Finite := by
    have hunion : { m : ℕ | (s (a, m)).1 < chainLimitingSuit s a } =
        ⋃ j : { j : Fin n // j < chainLimitingSuit s a },
          { m : ℕ | (s (a, m)).1 = j.1 } := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun hm ↦ ⟨(s (a, m)).1, hm, rfl⟩, fun ⟨j, hj, heq⟩ ↦ heq ▸ hj⟩
    rw [hunion]
    exact Set.finite_iUnion fun j ↦ chainLimitingSuit_minimal s a j.2
  obtain ⟨M, hM⟩ := hlow_fin.bddAbove
  have hdiff : ({ k : ℕ | (s (a, k)).1 = chainLimitingSuit s a } \
      { m : ℕ | m ≤ M }).Infinite :=
    (chainLimitingSuit_infinite s a).sdiff (Set.finite_le_nat M)
  refine hdiff.mono fun k hk ↦ ?_
  rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hk
  refine ⟨hk.1, fun m hm ↦ ?_⟩
  have hmM : m ≤ M := hM hm
  have hkM : ¬ k ≤ M := hk.2
  omega

/-- Strictly increasing index sequence of cards of suit `chainLimitingSuit s a` appearing after
every card of strictly smaller suit along `s (a, ·)`. -/
noncomputable def trimmedIndex {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) : ℕ → ℕ :=
  Nat.nth (trimmedPred s a)

/-- Sequence of ranks in `C` obtained by trimming `s (a, ·)` to cards of suit
`chainLimitingSuit s a` that follow all cards of lower-numbered suits. -/
noncomputable def trimmedRankChain {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) (m : ℕ) : C :=
  (s (a, trimmedIndex s a m)).2

theorem trimmedRankChain_suit {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) (m : ℕ) :
    (s (a, trimmedIndex s a m)).1 = chainLimitingSuit s a := by
  unfold trimmedIndex
  exact (Nat.nth_mem_of_infinite (trimmedPred_infinite s a) m).1

theorem trimmedRankChain_after_lower {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (a : A) (m k : ℕ)
    (hk : (s (a, k)).1 < chainLimitingSuit s a) :
    k < trimmedIndex s a m := by
  unfold trimmedIndex
  exact (Nat.nth_mem_of_infinite (trimmedPred_infinite s a) m).2 k hk

theorem trimmedRankChain_fiber_injective {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (i : Fin n) :
    Function.Injective
      (fun p : { a : A // chainLimitingSuit s a = i } × ℕ ↦
        trimmedRankChain s p.1.1 p.2) := by
  rintro ⟨⟨a₁, ha₁⟩, m₁⟩ ⟨⟨a₂, ha₂⟩, m₂⟩ hrank
  dsimp only [trimmedRankChain] at hrank
  have hsuit : (s (a₁, trimmedIndex s a₁ m₁)).1 = (s (a₂, trimmedIndex s a₂ m₂)).1 := by
    rw [trimmedRankChain_suit s a₁ m₁, trimmedRankChain_suit s a₂ m₂, ha₁, ha₂]
  have heq := s.injective (Prod.ext hsuit hrank)
  obtain ⟨rfl, hm⟩ := Prod.ext_iff.mp heq
  unfold trimmedIndex at hm
  exact Prod.ext rfl ((Nat.nth_strictMono (trimmedPred_infinite s a₁)).injective hm)

theorem swallow_chainLimitingSuit_fiber {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (i : Fin n) :
    Set.Swallows { a : A // chainLimitingSuit s a = i } C :=
  Set.swallows_iff_prod_nat.mpr ⟨⟨_, trimmedRankChain_fiber_injective s i⟩⟩

/-- **Proposition 13 (Explicit trimmed-chain proof of swallowing cancellation)**
(`four.tex:751-794`): partitions `A` by `chainLimitingSuit s` into fibers `A_i`, embeds each
`A_i × ℕ` into `C` via `trimmedRankChain`, and absorbs all `n` fibers into `C`. -/
theorem swallow_mul_right_via_trimmed_chains {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) : Set.Swallows A C := by
  have eA : A ≃ (i : Fin n) × { a : A // chainLimitingSuit s a = i } :=
    { toFun := fun a ↦ ⟨chainLimitingSuit s a, ⟨a, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, ⟨a, ha⟩⟩ ↦ by subst ha; rfl }
  exact (Set.Swallows.congr eA (Equiv.refl C)).mpr
    (multi_swallow fun i ↦ swallow_chainLimitingSuit_fiber s i)

/-- Single absorption step `f_i : A ⊕ C ↪ { a : A // chainLimitingSuit s a ≠ i } ⊕ C` leaving
`{ a : A // chainLimitingSuit s a ≠ i }` fixed (Proposition 13 proof, `four.tex:792-794`). -/
theorem trimmedRankChain_step_injection {n : ℕ} {A : Type u} {C : Type v}
    (s : A × ℕ ↪ Fin n × C) (i : Fin n) :
    ∃ f : A ⊕ C ↪ { a : A // chainLimitingSuit s a ≠ i } ⊕ C,
      ∀ (a : A) (ha : chainLimitingSuit s a ≠ i), f (Sum.inl a) = Sum.inl ⟨a, ha⟩ := by
  classical
  obtain ⟨g⟩ := swallow_chainLimitingSuit_fiber s i
  let toFun : A ⊕ C → { a : A // chainLimitingSuit s a ≠ i } ⊕ C :=
    Sum.elim
      (fun a ↦ if h : chainLimitingSuit s a = i then
        Sum.inr (g (Sum.inl ⟨a, h⟩))
      else
        Sum.inl ⟨a, h⟩)
      (fun c ↦ Sum.inr (g (Sum.inr c)))
  have hinj : Function.Injective toFun := by
    rintro (a₁ | c₁) (a₂ | c₂) h
    · dsimp only [toFun, Sum.elim_inl] at h
      split_ifs at h
      · have hg := Sum.inl.inj (g.injective (Sum.inr.inj h))
        exact congrArg Sum.inl (Subtype.ext_iff.mp hg)
      · exact congrArg Sum.inl (Subtype.ext_iff.mp (Sum.inl.inj h))
    · dsimp only [toFun, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
      cases g.injective (Sum.inr.inj h)
    · dsimp only [toFun, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h
      cases g.injective (Sum.inr.inj h)
    · dsimp only [toFun, Sum.elim_inr] at h
      exact congrArg Sum.inr (Sum.inr.inj (g.injective (Sum.inr.inj h)))
  refine ⟨⟨toFun, hinj⟩, fun a ha ↦ ?_⟩
  dsimp only [Function.Embedding.coeFn_mk, toFun, Sum.elim_inl]
  split_ifs with h
  · exact absurd h ha
  · rfl

/-- **Proposition 14 (Euclidean remainder lemma)** (`four.tex:815-824`): for `m < n`,
`A ⊕ (Fin m × C) ≃ Fin n × C` yields `E` such that `A ⊕ E ≃ Fin (n - m) × C`,
`Set.Swallows E (Fin n × C)`, and `Set.Swallows E C`. -/
theorem euclidean_remainder {m n : ℕ} {A : Type u} {C : Type v}
    (hmn : m < n) (h : Nonempty (A ⊕ (Fin m × C) ≃ Fin n × C)) :
    ∃ E : Type v,
      Nonempty (A ⊕ E ≃ Fin (n - m) × C) ∧
        Set.Swallows E (Fin n × C) ∧ Set.Swallows E C :=
  Equiv.add_mul_fin_remainder hmn h

/-- **Proposition 15 (Conway--Doyle cancellation)** (`four.tex:857-868`): for `1 ≤ n`, if
`Fin n × A ↪ Fin n × B` and `B ↪ A`, then `A ↪ B` and `A ≃ B`. -/
theorem conway_doyle_cancel {n : ℕ} {A : Type u} {B : Type v}
    (hn : 1 ≤ n) (hAB : Nonempty (Fin n × A ↪ Fin n × B)) (hBA : Nonempty (B ↪ A)) :
    Nonempty (A ↪ B) ∧ Nonempty (A ≃ B) :=
  Function.Embedding.conway_doyle_cancel hn hAB hBA

end SubtractionPropositions

/-! ### 3. Division Laws, Tarski's Direct Euclidean Proof, and Infinite Witnesses (Section 6.2) -/

section DivisionLaws

private def finAddMulEquiv (p q : ℕ) (X : Type u) :
    (Fin (p + q) × X) ≃ (Fin p × X) ⊕ (Fin q × X) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl X)).trans
    (Equiv.sumProdDistrib (Fin p) (Fin q) X)

private def finProdMulEquiv (p q : ℕ) (X : Type u) :
    (Fin (p * q) × X) ≃ (Fin p × (Fin q × X)) :=
  (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl X)).trans
    (Equiv.prodAssoc (Fin p) (Fin q) X)

private theorem tarski_euclid_step {m n : ℕ} {A B : Type u}
    (hm2 : 2 ≤ m) (hmn : m < n) (hcop : Nat.Coprime m n) (e : Fin m × A ≃ Fin n × B)
    (ih : ∀ {A' B' : Type u},
      Nat.Coprime m (n - m) → Nonempty (Fin m × A' ≃ Fin (n - m) × B') →
      ∃ R : Type u, Nonempty (A' ≃ Fin (n - m) × R) ∧ Nonempty (B' ≃ Fin m × R)) :
    ∃ R : Type u, Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R) := by
  classical
  have hm : 1 ≤ m := by omega
  have embB : Fin m × B ↪ Fin n × B :=
    ⟨fun (i, b) ↦ (⟨i.val, lt_trans i.isLt hmn⟩, b), fun (i₁, b₁) (i₂, b₂) h ↦ by
      obtain ⟨hi, hb⟩ := Prod.ext_iff.mp h
      exact Prod.ext (Fin.ext (Fin.mk.inj hi)) hb⟩
  obtain ⟨gBA⟩ := thleq hm ⟨embB.trans e.symm.toEmbedding⟩
  let C : Type u := ↥(Set.range gBA)ᶜ
  have eA : A ≃ B ⊕ C :=
    (Equiv.Set.sumCompl (Set.range gBA)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective gBA gBA.injective).symm (Equiv.refl C))
  have emC_mB : Nonempty ((Fin m × C) ⊕ (Fin m × B) ≃ Fin n × B) := by
    refine ⟨((Equiv.sumComm (Fin m × C) (Fin m × B)).trans
      (Equiv.prodSumDistrib (Fin m) B C).symm).trans ?_⟩
    exact (Equiv.prodCongr (Equiv.refl (Fin m)) eA.symm).trans e
  obtain ⟨E, ⟨eCE⟩, _, hswEB⟩ := euclidean_remainder hmn emC_mB
  have hnm_pos : 1 ≤ n - m := by omega
  have hswE_nmB : Set.Swallows E (Fin (n - m) × B) :=
    hswEB.mono_right ⟨fun b ↦ (⟨0, hnm_pos⟩, b), fun _ _ hb ↦ (Prod.ext_iff.mp hb).2⟩
  obtain ⟨e_rem⟩ := (multi_swallow_const (n := m - 1) hswE_nmB).sum_equiv
  have hm_split : m = 1 + (m - 1) := by omega
  have e_mE : (Fin m × E) ≃ E ⊕ (Fin (m - 1) × E) := by
    conv_lhs => rw [hm_split]
    exact (finAddMulEquiv 1 (m - 1) E).trans
      (Equiv.sumCongr (finOneEquivSelf E) (Equiv.refl (Fin (m - 1) × E)))
  have emCE_nmB : Fin m × (C ⊕ E) ≃ Fin (n - m) × B := by
    refine (Equiv.prodSumDistrib (Fin m) C E).trans ?_
    refine (Equiv.sumCongr (Equiv.refl (Fin m × C)) e_mE).trans ?_
    refine (Equiv.sumAssoc (Fin m × C) E (Fin (m - 1) × E)).symm.trans ?_
    refine (Equiv.sumCongr eCE (Equiv.refl (Fin (m - 1) × E))).trans ?_
    exact (Equiv.sumComm (Fin (n - m) × B) (Fin (m - 1) × E)).trans e_rem
  have hcop' : Nat.Coprime m (n - m) := (Nat.coprime_sub_self_right (le_of_lt hmn)).mpr hcop
  obtain ⟨R, ⟨eR_CE⟩, ⟨eR_B⟩⟩ := ih hcop' ⟨emCE_nmB⟩
  obtain ⟨eEA⟩ := (hswEB.mono_right gBA).sum_equiv
  have hn_split : n = m + (n - m) := by omega
  have eA_nR : A ≃ Fin n × R := by
    refine eEA.symm.trans ((Equiv.sumComm E A).trans ?_)
    refine (Equiv.sumCongr eA (Equiv.refl E)).trans ?_
    refine (Equiv.sumAssoc B C E).trans ?_
    refine (Equiv.sumCongr eR_B eR_CE).trans ?_
    conv_rhs => rw [hn_split]
    exact (finAddMulEquiv m (n - m) R).symm
  exact ⟨R, ⟨eA_nR⟩, ⟨eR_B⟩⟩

private theorem tarski_euclid_same :
    ∀ (s m n : ℕ) {A B : Type u},
      m + n = s → Nat.Coprime m n →
      Nonempty (Fin m × A ≃ Fin n × B) →
      ∃ R : Type u, Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R)
  | s, m, n, A, B, hsum, hcop, ⟨e⟩ => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
      subst hn1
      have eEmpty : Fin 0 × A ≃ Empty :=
        ⟨fun p ↦ Fin.elim0 p.1, fun x ↦ Empty.elim x, fun p ↦ Fin.elim0 p.1, fun x ↦ Empty.elim x⟩
      have eB : B ≃ Empty := (finOneEquivSelf B).symm.trans (e.symm.trans eEmpty)
      exact ⟨A, ⟨(finOneEquivSelf A).symm⟩, ⟨eB.trans eEmpty.symm⟩⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
        subst hm1
        have eEmpty : Fin 0 × B ≃ Empty :=
          ⟨fun p ↦ Fin.elim0 p.1, fun x ↦ Empty.elim x,
            fun p ↦ Fin.elim0 p.1, fun x ↦ Empty.elim x⟩
        have eA : A ≃ Empty := (finOneEquivSelf A).symm.trans (e.trans eEmpty)
        exact ⟨B, ⟨eA.trans eEmpty.symm⟩, ⟨(finOneEquivSelf B).symm⟩⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
        · exact ⟨B, ⟨(finOneEquivSelf A).symm.trans e⟩, ⟨(finOneEquivSelf B).symm⟩⟩
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
          · exact ⟨A, ⟨(finOneEquivSelf A).symm⟩, ⟨(finOneEquivSelf B).symm.trans e.symm⟩⟩
          · rcases lt_trichotomy m n with hmn | rfl | hnm
            · exact tarski_euclid_step hm2 hmn hcop e fun hcop' he' ↦
                tarski_euclid_same (s - m) m (n - m) (by omega) hcop' he'
            · have hm1 : m = 1 := (Nat.coprime_self m).mp hcop
              omega
            · obtain ⟨R, ⟨eB⟩, ⟨eA⟩⟩ :=
                tarski_euclid_step hn2 hnm hcop.symm e.symm fun hcop' he' ↦
                  tarski_euclid_same (s - n) n (m - n) (by omega) hcop' he'
              exact ⟨R, ⟨eA⟩, ⟨eB⟩⟩

/-- **Explicit step-by-step Tarski Euclidean proof of Theorem 3** (Section 6.2,
`four.tex:911-970`): constructs `B ↪ A`, decomposes `A ≃ B ⊕ C`, applies `euclidean_remainder` to
obtain `E` with `Fin m × C ⊕ E ≃ Fin (n - m) × B` and `Set.Swallows E B`, reduces
`Fin m × (C ⊕ E) ≃ Fin (n - m) × B`, recurses on `(m, n - m)`, and reassembles `A ≃ Fin n × R`
and `B ≃ Fin m × R`. -/
theorem tarski_euclid_direct {m n : ℕ} {A : Type u} {B : Type v}
    (hcop : Nat.Coprime m n) (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ R : Type (max u v), Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R) := by
  obtain ⟨e⟩ := h
  have e' : Fin m × ULift.{v, u} A ≃ Fin n × ULift.{u, v} B :=
    (Equiv.prodCongr (Equiv.refl (Fin m)) Equiv.ulift).trans
      (e.trans (Equiv.prodCongr (Equiv.refl (Fin n)) Equiv.ulift.symm))
  obtain ⟨R, ⟨eA⟩, ⟨eB⟩⟩ := tarski_euclid_same (m + n) m n rfl hcop ⟨e'⟩
  exact ⟨R, ⟨Equiv.ulift.symm.trans eA⟩, ⟨Equiv.ulift.symm.trans eB⟩⟩

/-- **Theorem 3 (Lindenbaum--Tarski Euclidean division, coprime case)** (`four.tex:276-281`):
if `Nat.Coprime m n` and `Fin m × A ≃ Fin n × B`, there exists `R` with `A ≃ Fin n × R` and
`B ≃ Fin m × R`. -/
theorem euclid {m n : ℕ} {A : Type u} {B : Type v}
    (hcop : Nat.Coprime m n) (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ R : Type (max u v), Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R) :=
  tarski_euclid_direct hcop h

/-- **Theorem 4 (Omnibus division theorem)** (`four.tex:289-294`): if `0 < Nat.gcd m n` and
`Fin m × A ≃ Fin n × B`, there exists `R` such that `A ≃ Fin (n / Nat.gcd m n) × R` and
`B ≃ Fin (m / Nat.gcd m n) × R`. -/
theorem omnibus_division {m n : ℕ} {A : Type u} {B : Type v}
    (hd : 0 < Nat.gcd m n) (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ R : Type (max u v),
      Nonempty (A ≃ Fin (n / Nat.gcd m n) × R) ∧
      Nonempty (B ≃ Fin (m / Nat.gcd m n) × R) := by
  obtain ⟨e⟩ := h
  set d := Nat.gcd m n
  have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have ed : Nonempty (Fin d × (Fin (m / d) × A) ≃ Fin d × (Fin (n / d) × B)) := by
    refine ⟨(finProdMulEquiv d (m / d) A).symm.trans ?_⟩
    refine (Equiv.prodCongr (Equiv.cast (congrArg Fin hm_eq.symm)) (Equiv.refl A)).trans ?_
    refine e.trans ?_
    refine (Equiv.prodCongr (Equiv.cast (congrArg Fin hn_eq)) (Equiv.refl B)).trans ?_
    exact finProdMulEquiv d (n / d) B
  obtain ⟨e'⟩ := theq hd ed
  exact euclid (Nat.coprime_div_gcd_div_gcd hd) ⟨e'⟩

/-- **Multiple-subtraction reduction (`n - k * m`)** (Section 6.2, `four.tex:972-1001`): for
`1 ≤ k`, `2 ≤ m`, `k * m < n`, `Fin m × A ≃ Fin n × B` yields `C` and `E` such that
`A ≃ (Fin k × B) ⊕ C`, `Set.Swallows E B`, `Set.Swallows E A`, and
`Fin m × (C ⊕ E) ≃ Fin (n - k * m) × B`. -/
theorem euclidean_division_mul_reduction {k m n : ℕ} {A : Type u} {B : Type v}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hkmn : k * m < n)
    (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ (C : Type u) (E : Type v),
      Nonempty (A ≃ (Fin k × B) ⊕ C) ∧
      Set.Swallows E B ∧
      Set.Swallows E A ∧
      Nonempty (Fin m × (C ⊕ E) ≃ Fin (n - k * m) × B) := by
  classical
  obtain ⟨e⟩ := h
  have hm : 1 ≤ m := by omega
  have hmk : m * k ≤ n := by rw [Nat.mul_comm]; exact Nat.le_of_lt hkmn
  have embKB : Fin m × (Fin k × B) ↪ Fin n × B :=
    (finProdMulEquiv m k B).symm.toEmbedding.trans
      ⟨fun (i, b) ↦ (⟨i.val, lt_of_lt_of_le i.isLt hmk⟩, b), fun (i₁, b₁) (i₂, b₂) h ↦ by
        obtain ⟨hi, hb⟩ := Prod.ext_iff.mp h
        exact Prod.ext (Fin.ext (Fin.mk.inj hi)) hb⟩
  obtain ⟨gKBA⟩ := thleq hm ⟨embKB.trans e.symm.toEmbedding⟩
  let C : Type u := ↥(Set.range gKBA)ᶜ
  have eA : A ≃ (Fin k × B) ⊕ C :=
    (Equiv.Set.sumCompl (Set.range gKBA)).symm.trans
      (Equiv.sumCongr (Equiv.ofInjective gKBA gKBA.injective).symm (Equiv.refl C))
  have emC_mkB : Nonempty ((Fin m × C) ⊕ (Fin (k * m) × B) ≃ Fin n × B) := by
    refine ⟨(Equiv.sumCongr (Equiv.refl (Fin m × C))
      ((Equiv.prodCongr (Equiv.cast (congrArg Fin (Nat.mul_comm k m))) (Equiv.refl B)).trans
        (finProdMulEquiv m k B))).trans ?_⟩
    refine ((Equiv.sumComm (Fin m × C) (Fin m × (Fin k × B))).trans
      (Equiv.prodSumDistrib (Fin m) (Fin k × B) C).symm).trans ?_
    exact (Equiv.prodCongr (Equiv.refl (Fin m)) eA.symm).trans e
  obtain ⟨E, ⟨eCE⟩, _, hswEB⟩ := euclidean_remainder hkmn emC_mkB
  have hnkm_pos : 1 ≤ n - k * m := by omega
  have hswE_nkmB : Set.Swallows E (Fin (n - k * m) × B) :=
    hswEB.mono_right ⟨fun b ↦ (⟨0, hnkm_pos⟩, b), fun _ _ hb ↦ (Prod.ext_iff.mp hb).2⟩
  obtain ⟨e_rem⟩ := (multi_swallow_const (n := m - 1) hswE_nkmB).sum_equiv
  have hm_split : m = 1 + (m - 1) := by omega
  have e_mE : (Fin m × E) ≃ E ⊕ (Fin (m - 1) × E) := by
    conv_lhs => rw [hm_split]
    exact (finAddMulEquiv 1 (m - 1) E).trans
      (Equiv.sumCongr (finOneEquivSelf E) (Equiv.refl (Fin (m - 1) × E)))
  have emCE_nkmB : Fin m × (C ⊕ E) ≃ Fin (n - k * m) × B := by
    refine (Equiv.prodSumDistrib (Fin m) C E).trans ?_
    refine (Equiv.sumCongr (Equiv.refl (Fin m × C)) e_mE).trans ?_
    refine (Equiv.sumAssoc (Fin m × C) E (Fin (m - 1) × E)).symm.trans ?_
    refine (Equiv.sumCongr eCE (Equiv.refl (Fin (m - 1) × E))).trans ?_
    exact (Equiv.sumComm (Fin (n - k * m) × B) (Fin (m - 1) × E)).trans e_rem
  have embB_KB : B ↪ Fin k × B :=
    ⟨fun b ↦ (⟨0, hk⟩, b), fun _ _ hb ↦ (Prod.ext_iff.mp hb).2⟩
  have hswEA : Set.Swallows E A := hswEB.mono_right (embB_KB.trans gKBA)
  exact ⟨C, E, ⟨eA⟩, hswEB, hswEA, ⟨emCE_nkmB⟩⟩

private theorem coprime_sub_mul_right {k m n : ℕ} (hkmn : k * m ≤ n) (hcop : Nat.Coprime m n) :
    Nat.Coprime m (n - k * m) := by
  induction k generalizing n with
  | zero => simpa using hcop
  | succ k ih =>
    have hkmn' : k * m ≤ n - m := by
      have hsucc : (k + 1) * m = k * m + m := Nat.succ_mul k m
      omega
    have hmn : m ≤ n := by
      have hsucc : (k + 1) * m = k * m + m := Nat.succ_mul k m
      omega
    have hsub : n - (k + 1) * m = (n - m) - k * m := by
      have hsucc : (k + 1) * m = k * m + m := Nat.succ_mul k m
      omega
    rw [hsub]
    exact ih hkmn' ((Nat.coprime_sub_self_right hmn).mpr hcop)

/-- **Recursive `n - k * m` step for Tarski Euclidean division** (Section 6.2,
`four.tex:972-1016`): for `1 ≤ k`, `2 ≤ m`, `k * m < n`, and `Nat.Coprime m n`,
`Fin m × A ≃ Fin n × B` yields `R` with `A ≃ Fin n × R` and `B ≃ Fin m × R`. -/
theorem euclidean_division_mul_step {k m n : ℕ} {A : Type u} {B : Type v}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hkmn : k * m < n) (hcop : Nat.Coprime m n)
    (h : Nonempty (Fin m × A ≃ Fin n × B)) :
    ∃ R : Type (max u v), Nonempty (A ≃ Fin n × R) ∧ Nonempty (B ≃ Fin m × R) := by
  obtain ⟨C, E, ⟨eA⟩, _, hswEA, ⟨emCE_nkmB⟩⟩ := euclidean_division_mul_reduction hk hm2 hkmn h
  have hcop' : Nat.Coprime m (n - k * m) := coprime_sub_mul_right (le_of_lt hkmn) hcop
  obtain ⟨R, ⟨eR_CE⟩, ⟨eR_B⟩⟩ := tarski_euclid_direct hcop' ⟨emCE_nkmB⟩
  obtain ⟨eEA⟩ := hswEA.sum_equiv
  have hn_split : n = k * m + (n - k * m) := by omega
  have eA_nR : A ≃ Fin n × R := by
    refine eEA.symm.trans ((Equiv.sumComm E A).trans ?_)
    refine (Equiv.sumCongr eA (Equiv.refl E)).trans ?_
    refine (Equiv.sumAssoc (Fin k × B) C E).trans ?_
    refine (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin k)) eR_B) eR_CE).trans ?_
    refine (Equiv.sumCongr (finProdMulEquiv k m R).symm
      (Equiv.refl (Fin (n - k * m) × R))).trans ?_
    conv_rhs => rw [hn_split]
    exact (finAddMulEquiv (k * m) (n - k * m) R).symm
  exact ⟨R, ⟨eA_nR⟩, ⟨eR_B⟩⟩

/-- **Non-degenerate infinite division witness**: exhibits an explicit suit-scrambling,
non-surjective embedding `f : Fin 4 × ℕ ↪ Fin 4 × ℕ` (leaving infinitely many cards in the deck)
yielding `Nonempty (ℕ ↪ ℕ)` via `division_by_four_le`, and an explicit non-trivial equivalence
`Fin 4 × ℤ ≃ Fin 4 × ℕ` yielding `Nonempty (ℤ ≃ ℕ)` via `division_by_four_eq`. -/
theorem infinite_division_witness :
    Infinite ℕ ∧ Infinite ℤ ∧
    (∃ f : Fin 4 × ℕ ↪ Fin 4 × ℕ, ¬ Function.Surjective f) ∧
    Nonempty (ℕ ↪ ℕ) ∧
    Nonempty (ℤ ≃ ℕ) := by
  let f : Fin 4 × ℕ ↪ Fin 4 × ℕ :=
    ⟨fun (i, x) ↦ (⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, 2 * x + 1), by
      rintro ⟨⟨i₁, hi₁⟩, x₁⟩ ⟨⟨i₂, hi₂⟩, x₂⟩ h
      obtain ⟨hi, hx⟩ := Prod.ext_iff.mp h
      dsimp only at hi hx
      have hival : (i₁ + 1) % 4 = (i₂ + 1) % 4 := Fin.mk.inj hi
      have hieq : i₁ = i₂ := by omega
      have hxeq : x₁ = x₂ := by omega
      subst hieq
      subst hxeq
      rfl⟩
  have hf_nsurj : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨⟨i, x⟩, hx⟩ := hsurj (0, 0)
    have h2 : 2 * x + 1 = 0 := (Prod.ext_iff.mp hx).2
    omega
  have hdiv_le : Nonempty (ℕ ↪ ℕ) := division_by_four_le ⟨f⟩
  let e : Fin 4 × ℤ ≃ Fin 4 × ℕ :=
    Equiv.prodCongr (Equiv.refl (Fin 4)) Equiv.intEquivNat
  have hdiv_eq : Nonempty (ℤ ≃ ℕ) := division_by_four_eq ⟨e⟩
  exact ⟨inferInstance, inferInstance, ⟨f, hf_nsurj⟩, hdiv_le, hdiv_eq⟩

private def finProdNatEquivNat (k : ℕ) (hk : 0 < k) : Fin k × ℕ ≃ ℕ where
  toFun p := k * p.2 + p.1.val
  invFun n := (⟨n % k, Nat.mod_lt n hk⟩, n / k)
  left_inv p := Prod.ext
    (Fin.ext (by
      dsimp only
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]))
    (by
      dsimp only
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt p.1.isLt, Nat.add_zero])
  right_inv n := Nat.div_add_mod n k

/-- **Non-degenerate infinite Euclidean division witness**: for coprime `m = 3` and `n = 5` on the
infinite types `ℕ` and `ℤ`, constructs an explicit equivalence `Fin 3 × ℕ ≃ Fin 5 × ℤ` and obtains
an infinite quotient type `R` with `ℕ ≃ Fin 5 × R` and `ℤ ≃ Fin 3 × R` via
`tarski_euclid_direct`. -/
theorem infinite_euclid_witness :
    Infinite ℕ ∧ Infinite ℤ ∧ Nat.Coprime 3 5 ∧
    Nonempty (Fin 3 × ℕ ≃ Fin 5 × ℤ) ∧
    ∃ R : Type, Infinite R ∧ Nonempty (ℕ ≃ Fin 5 × R) ∧ Nonempty (ℤ ≃ Fin 3 × R) := by
  have e : Fin 3 × ℕ ≃ Fin 5 × ℤ :=
    (finProdNatEquivNat 3 (by decide)).trans
      ((finProdNatEquivNat 5 (by decide)).symm.trans
        (Equiv.prodCongr (Equiv.refl (Fin 5)) Equiv.intEquivNat.symm))
  obtain ⟨R, ⟨eN⟩, ⟨eZ⟩⟩ := tarski_euclid_direct (by decide : Nat.Coprime 3 5) ⟨e⟩
  have hinfR : Infinite R := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hfinN : Finite ℕ := Finite.of_equiv (Fin 5 × R) eN.symm
    exact not_finite ℕ
  exact ⟨inferInstance, inferInstance, by decide, ⟨e⟩, R, hinfR, ⟨eN⟩, ⟨eZ⟩⟩

end DivisionLaws

end Papers.arxiv_1504_01402
