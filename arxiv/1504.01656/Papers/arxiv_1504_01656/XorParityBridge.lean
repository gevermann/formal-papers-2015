module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Lauria, Jakob Nordström, "Tight
   Size-Degree Bounds for Sums-of-Squares Proofs", arXiv:1504.01656,
   https://arxiv.org/abs/1504.01656. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import Papers.arxiv_1504_01656.SosProof
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-XOR Formulas, Schoenebeck Pseudo-Expectation Bridge, and Expansion Width

This module formalizes Definition 3.5 (`def:randomxor`), counting identities for uniformly sampled
3-XOR constraints, the Schoenebeck pseudo-expectation bridge to `Cslib.Logic.PL.ParitySystem` for
multilinear SOS refutations (including Sherali-Adams box indicators), and the `(7/4)`-vertex
expansion parity-width lower bound from Section 3 of Massimo Lauria and Jakob Nordström,
*Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`).

## Main definitions

* `Papers.arxiv_1504_01656.ThreeXorConstraint`, `ThreeXorFormula`: 3-XOR constraints over `Fin n`
  sampled without replacement (`def:randomxor`) and their polynomial encodings `(3.6a)`–`(3.6h)`.
* `Papers.arxiv_1504_01656.ThreeXorFormula.IsVertexExpander`: `(7/4)`-vertex expansion up to
  size `s`.

## Main results

* `Papers.arxiv_1504_01656.not_sosRefutableInDegree_of_not_derives`: Schoenebeck's
  pseudo-expectation bridge for multilinear SOS refutations.
* `Papers.arxiv_1504_01656.not_derives_of_isVertexExpander`: `(7/4)`-vertex expansion up to
  size `s` rules out width-`(s / 4)` parity derivations of `0 = 1`.
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib Cslib.Logic.PL Finset MultilinPoly
open scoped symmDiff

/-! ### Definition 3.5: Random 3-XOR Formulas and Polynomial Encoding -/

/-- A 3-XOR constraint `v₁ ⊕ v₂ ⊕ v₃ = rhs` on three distinct variables in `Fin n`
(Definition 3.5, `def:randomxor`). -/
@[ext] structure ThreeXorConstraint (n : ℕ) where
  /-- First variable. -/
  v₁ : Fin n
  /-- Second variable. -/
  v₂ : Fin n
  /-- Third variable. -/
  v₃ : Fin n
  /-- `v₁ ≠ v₂`. -/
  h₁₂ : v₁ ≠ v₂
  /-- `v₁ ≠ v₃`. -/
  h₁₃ : v₁ ≠ v₃
  /-- `v₂ ≠ v₃`. -/
  h₂₃ : v₂ ≠ v₃
  /-- Right-hand side parity bit `b ∈ {0, 1}`. -/
  rhs : Bool
  deriving DecidableEq

/-- A 3-XOR formula with `m` constraints over `n` variables. -/
abbrev ThreeXorFormula (n m : ℕ) : Type := Fin m → ThreeXorConstraint n

namespace ThreeXorConstraint

/-- Equivalence between `ThreeXorConstraint n` and distinct triples of `Fin n` with a sign bit. -/
@[expose] def equivSub (n : ℕ) :
    ThreeXorConstraint n ≃
      { t : Fin n × Fin n × Fin n × Bool // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 } where
  toFun c := ⟨(c.v₁, c.v₂, c.v₃, c.rhs), c.h₁₂, c.h₁₃, c.h₂₃⟩
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.2.1, t.2.2.1, t.2.2.2, t.1.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨⟨a, b, c, d⟩, h1, h2, h3⟩; rfl

noncomputable instance instFintype (n : ℕ) : Fintype (ThreeXorConstraint n) :=
  Fintype.ofEquiv _ (equivSub n).symm

/-- The 3-element variable set `{v₁, v₂, v₃}` of a 3-XOR constraint. -/
@[expose] def vars {n : ℕ} (c : ThreeXorConstraint n) : Finset (Fin n) :=
  {c.v₁, c.v₂, c.v₃}

theorem vars_eq_triple {n : ℕ} (c : ThreeXorConstraint n) :
    c.vars = {c.v₁, c.v₂, c.v₃} := by
  rfl

theorem v₁_mem_vars {n : ℕ} (c : ThreeXorConstraint n) : c.v₁ ∈ c.vars := by
  simp [vars]

theorem v₂_mem_vars {n : ℕ} (c : ThreeXorConstraint n) : c.v₂ ∈ c.vars := by
  simp [vars]

theorem v₃_mem_vars {n : ℕ} (c : ThreeXorConstraint n) : c.v₃ ∈ c.vars := by
  simp [vars]

theorem card_vars {n : ℕ} (c : ThreeXorConstraint n) : c.vars.card = 3 := by
  unfold vars
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [c.h₂₃]
  · simp [c.h₁₂, c.h₁₃]

/-- Whether assignment `α` satisfies `v₁ ⊕ v₂ ⊕ v₃ = rhs`. -/
@[expose] def eval {n : ℕ} (α : Fin n → Bool) (c : ThreeXorConstraint n) : Bool :=
  decide ((xor (xor (α c.v₁) (α c.v₂)) (α c.v₃)) = c.rhs)

theorem eval_eq_decide {n : ℕ} (α : Fin n → Bool) (c : ThreeXorConstraint n) :
    c.eval α = decide ((xor (xor (α c.v₁) (α c.v₂)) (α c.v₃)) = c.rhs) := by
  rfl

theorem parityOn_vars {n : ℕ} (c : ThreeXorConstraint n) (α : Fin n → Bool) :
    parityOn c.vars α = xor (xor (α c.v₁) (α c.v₂)) (α c.v₃) := by
  unfold vars
  rw [parityOn_insert (by simp [c.h₁₂, c.h₁₃]), parityOn_insert (by simp [c.h₂₃]),
    parityOn_singleton]
  cases α c.v₁ <;> cases α c.v₂ <;> cases α c.v₃ <;> rfl

theorem eval_eq_true_iff {n : ℕ} (α : Fin n → Bool) (c : ThreeXorConstraint n) :
    c.eval α = true ↔ parityOn c.vars α = c.rhs := by
  rw [eval, decide_eq_true_eq, parityOn_vars]

/-- The corresponding `Cslib.Logic.PL.ParityEquation`. -/
@[expose] def toParityEq {n : ℕ} (c : ThreeXorConstraint n) : ParityEquation (Fin n) :=
  ⟨c.vars, c.rhs⟩

/-- The four falsifying Boolean triples for a constraint with right-hand side `rhs`. -/
@[expose] def badTriples (rhs : Bool) : List (Bool × Bool × Bool) :=
  match rhs with
  | false => [(false, false, true), (false, true, false), (true, false, false), (true, true, true)]
  | true => [(false, false, false), (true, true, false), (true, false, true), (false, true, true)]

theorem mem_badTriples_iff (rhs b₁ b₂ b₃ : Bool) :
    (b₁, b₂, b₃) ∈ badTriples rhs ↔ xor (xor b₁ b₂) b₃ = !rhs := by
  cases rhs <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-- The four degree-3 indicator polynomials `(3.6a)`–`(3.6h)` encoding `c`. -/
@[expose] noncomputable def eqPolys {n : ℕ} (c : ThreeXorConstraint n) :
    List (MultilinPoly (Fin n)) :=
  (badTriples c.rhs).map fun t ↦
    litPoly c.v₁ t.1 * litPoly c.v₂ t.2.1 * litPoly c.v₃ t.2.2

theorem eval_eqPolys_zero_iff {n : ℕ} (α : Fin n → Bool) (c : ThreeXorConstraint n) :
    (∀ f ∈ c.eqPolys, MultilinPoly.eval α f = 0) ↔ c.eval α = true := by
  rw [eval_eq_true_iff, parityOn_vars]
  constructor
  · intro hall
    by_contra hne
    have hbad : (α c.v₁, α c.v₂, α c.v₃) ∈ badTriples c.rhs :=
      (mem_badTriples_iff c.rhs _ _ _).2 (by
        cases h1 : xor (xor (α c.v₁) (α c.v₂)) (α c.v₃) <;> cases h2 : c.rhs <;> simp_all)
    have h0 := hall _ (List.mem_map.2 ⟨_, hbad, rfl⟩)
    simp [map_mul, eval_litPoly] at h0
  · intro hsat f hf
    obtain ⟨⟨b₁, b₂, b₃⟩, hmem, rfl⟩ := List.mem_map.1 hf
    have hbad := (mem_badTriples_iff c.rhs b₁ b₂ b₃).1 hmem
    simp only [map_mul, eval_litPoly]
    by_cases h1 : α c.v₁ = b₁
    · by_cases h2 : α c.v₂ = b₂
      · by_cases h3 : α c.v₃ = b₃
        · rw [h1, h2, h3] at hsat
          rw [hsat] at hbad
          cases c.rhs <;> simp at hbad
        · simp [h3]
      · simp [h2]
    · simp [h1]

/-- Flipping the right-hand side bit of a 3-XOR constraint. -/
def flipRhs {n : ℕ} (c : ThreeXorConstraint n) : ThreeXorConstraint n :=
  { c with rhs := !c.rhs }

theorem flipRhs_involutive (n : ℕ) : Function.Involutive (@flipRhs n) := fun c ↦ by
  cases c; simp [flipRhs]

theorem card_eq (n : ℕ) :
    Fintype.card (ThreeXorConstraint n) = n * (n - 1) * (n - 2) * 2 := by
  let S : Finset (Fin n × Fin n × Fin n × Bool) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1
  have hcard : Fintype.card (ThreeXorConstraint n) = S.card := by
    rw [Fintype.card_congr (equivSub n), Fintype.card_subtype]
  rw [hcard]
  have hbij : S.card =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b, (Finset.univ : Finset Bool).card := by
    have hS : S = Finset.univ.biUnion fun a : Fin n ↦
        (Finset.univ.erase a).biUnion fun b ↦
          ((Finset.univ.erase a).erase b).biUnion fun c ↦
            (Finset.univ : Finset Bool).image fun d ↦ (a, b, c, d) := by
      ext ⟨a, b, c, d⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hac, hbc⟩
        exact ⟨a, b, hab.symm, c, ⟨hbc.symm, hac.symm⟩, d, rfl, rfl, rfl, rfl⟩
      · rintro ⟨a', b', hba', c', ⟨hcb', hca'⟩, d', rfl, rfl, rfl, rfl⟩
        exact ⟨hba'.symm, hca'.symm, hcb'.symm⟩
    rw [hS, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl]
        · intro c₁ _ c₂ _ hne
          refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx₁
          obtain ⟨_, _, h⟩ := Finset.mem_image.1 hx₂
          exact hne (by cases h; rfl)
      · intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, _, _, rfl⟩ := hx₁
        obtain ⟨_, _, _, _, h⟩ := hx₂
        exact hne (by cases h; rfl)
    · intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx₁
      obtain ⟨_, _, _, _, _, _, h⟩ := hx₂
      exact hne (by cases h; rfl)
  rw [hbij]
  have hinner : ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      ∑ _c ∈ (Finset.univ.erase a).erase b, (Finset.univ : Finset Bool).card = (n - 2) * 2 := by
    intro a b hb
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Finset.card_univ,
      Fintype.card_fin]
    have : Fintype.card Bool = 2 := rfl
    rw [this, Nat.sub_sub]
  have hmid : ∀ a : Fin n,
      ∑ b ∈ Finset.univ.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b, (Finset.univ : Finset Bool).card =
        (n - 1) * ((n - 2) * 2) := by
    intro a
    rw [Finset.sum_congr rfl fun b hb ↦ hinner a b hb, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  simp_rw [hmid]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

theorem card_subset_vars {n : ℕ} (T : Finset (Fin n)) :
    (Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.vars ⊆ T).card =
      T.card * (T.card - 1) * (T.card - 2) * 2 := by
  let S : Finset (Fin n × Fin n × Fin n × Bool) :=
    T.biUnion fun a ↦ (T.erase a).biUnion fun b ↦
      ((T.erase a).erase b).biUnion fun c ↦
        (Finset.univ : Finset Bool).image fun d ↦ (a, b, c, d)
  have hcard : (Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.vars ⊆ T).card = S.card := by
    refine Finset.card_bij (fun c _ ↦ (c.v₁, c.v₂, c.v₃, c.rhs)) ?_ ?_ ?_
    · intro c hc
      have hsub : c.vars ⊆ T := (Finset.mem_filter.1 hc).2
      have h1 : c.v₁ ∈ T := hsub (by simp [vars])
      have h2 : c.v₂ ∈ T := hsub (by simp [vars])
      have h3 : c.v₃ ∈ T := hsub (by simp [vars])
      simp only [S, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨c.v₁, h1, c.v₂, ⟨c.h₁₂.symm, h2⟩, c.v₃, ⟨c.h₂₃.symm, c.h₁₃.symm, h3⟩, c.rhs, rfl⟩
    · intro c₁ _ c₂ _ h
      cases c₁; cases c₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · intro x hx
      simp only [S, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      obtain ⟨a, ha, b, ⟨hba, hb⟩, c, ⟨hcb, hca, hc⟩, d, rfl⟩ := hx
      refine ⟨⟨a, b, c, hba.symm, hca.symm, hcb.symm, d⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vars, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨ha, hb, hc⟩
  rw [hcard]
  rw [Finset.card_biUnion]
  · have hstep : ∀ a ∈ T,
        ((T.erase a).biUnion fun b ↦
          ((T.erase a).erase b).biUnion fun c ↦
            (Finset.univ : Finset Bool).image fun d ↦ (a, b, c, d)).card =
          (T.card - 1) * ((T.card - 2) * 2) := by
      intro a ha
      rw [Finset.card_biUnion]
      · have hinner : ∀ b ∈ T.erase a,
            (((T.erase a).erase b).biUnion fun c ↦
              (Finset.univ : Finset Bool).image fun d ↦ (a, b, c, d)).card = (T.card - 2) * 2 := by
          intro b hb
          rw [Finset.card_biUnion]
          · rw [Finset.sum_congr rfl fun c _ ↦
              Finset.card_image_of_injective (Finset.univ : Finset Bool)
                (f := fun d ↦ (a, b, c, d)) fun _ _ h ↦ by simpa using h]
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hb,
              Finset.card_erase_of_mem ha]
            have : (Finset.univ : Finset Bool).card = 2 := rfl
            rw [this, Nat.sub_sub]
          · intro c₁ _ c₂ _ hne
            refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx₁
            obtain ⟨_, _, h⟩ := Finset.mem_image.1 hx₂
            exact hne (by cases h; rfl)
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem ha]
      · intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
        simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
        obtain ⟨_, _, _, _, rfl⟩ := hx₁
        obtain ⟨_, _, _, _, h⟩ := hx₂
        exact hne (by cases h; rfl)
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul]
    ring
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hx₁
    obtain ⟨_, _, _, _, _, _, h⟩ := hx₂
    exact hne (by cases h; rfl)

theorem card_eval_true {n : ℕ} (α : Fin n → Bool) :
    2 * (Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = true).card =
      Fintype.card (ThreeXorConstraint n) := by
  let S := Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = true
  let T := Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = false
  have hcardST : S.card = T.card := by
    refine Finset.card_bij (fun c _ ↦ c.flipRhs) ?_ ?_ ?_
    · intro c hc
      have ht : c.eval α = true := (Finset.mem_filter.1 hc).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold flipRhs eval at ht ⊢
      rw [decide_eq_true_eq] at ht
      simp only [ht, decide_eq_false_iff_not]
      cases c.rhs <;> decide
    · intro c₁ _ c₂ _ h
      exact (flipRhs_involutive n).injective h
    · intro c hc
      have hf : c.eval α = false := (Finset.mem_filter.1 hc).2
      refine ⟨c.flipRhs, ?_, flipRhs_involutive n c⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold flipRhs eval at hf ⊢
      rw [decide_eq_false_iff_not] at hf
      rw [decide_eq_true_eq]
      cases h1 : xor (xor (α c.v₁) (α c.v₂)) (α c.v₃) <;> cases h2 : c.rhs <;> simp_all
  have hunion : S ∪ T = Finset.univ := by
    ext c
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c.eval α <;> simp
  have hdisj : Disjoint S T := Finset.disjoint_left.2 fun c h1 h2 ↦ by
    have ht := (Finset.mem_filter.1 h1).2
    have hf := (Finset.mem_filter.1 h2).2
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, ← hcardST] at hsum
  dsimp only [S] at hsum
  omega

theorem card_mem_vars {n : ℕ} (v : Fin n) :
    (Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∈ c.vars).card =
      3 * ((n - 1) * (n - 2) * 2) := by
  have hcompl : (Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∉ c.vars).card =
      (n - 1) * (n - 2) * (n - 3) * 2 := by
    have heq : (Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∉ c.vars) =
        Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.vars ⊆ Finset.univ.erase v := by
      ext c
      simp [Finset.subset_iff]
    rw [heq, card_subset_vars, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin, Nat.sub_sub, Nat.sub_sub]
  have htot : (Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∈ c.vars).card +
      (Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∉ c.vars).card =
      Fintype.card (ThreeXorConstraint n) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq, Finset.card_univ]
  rw [card_eq, hcompl] at htot
  by_cases hn : n < 3
  · match n, hn with
    | 0, _ => simp at htot ⊢; omega
    | 1, _ => simp at htot ⊢; omega
    | 2, _ => simp at htot ⊢; omega
  · have hle : 3 ≤ n := by omega
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega, hle] at htot ⊢
    linarith

end ThreeXorConstraint

namespace ThreeXorFormula

/-- The `Cslib.Logic.PL.ParitySystem` associated with a 3-XOR formula. -/
@[expose] def toParitySystem {n m : ℕ} (φ : ThreeXorFormula n m) : ParitySystem (Fin n) :=
  (List.finRange m).map fun i ↦ (φ i).toParityEq

/-- The polynomial equation set `(3.6a)`–`(3.6h)` of a 3-XOR formula. -/
@[expose] def eqSet {n m : ℕ} (φ : ThreeXorFormula n m) : Set (MultilinPoly (Fin n)) :=
  {f | ∃ i : Fin m, f ∈ (φ i).eqPolys}

/-- Number of constraints of `φ` satisfied by assignment `α`. -/
@[expose] def satCount {n m : ℕ} (φ : ThreeXorFormula n m) (α : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ (φ i).eval α = true).card

theorem satCount_eq_card {n m : ℕ} (φ : ThreeXorFormula n m) (α : Fin n → Bool) :
    φ.satCount α = (Finset.univ.filter fun i : Fin m ↦ (φ i).eval α = true).card := by
  rfl

/-- Variable occurrence degree `d_v(φ)` of variable `v` in `φ`. -/
@[expose] def varDegree {n m : ℕ} (φ : ThreeXorFormula n m) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ v ∈ (φ i).vars).card

theorem varDegree_eq_card {n m : ℕ} (φ : ThreeXorFormula n m) (v : Fin n) :
    φ.varDegree v = (Finset.univ.filter fun i : Fin m ↦ v ∈ (φ i).vars).card := by
  rfl

/-- The union of variables appearing in a subset `S` of constraints. -/
@[expose] def varsOf {n m : ℕ} (φ : ThreeXorFormula n m) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.biUnion fun i ↦ (φ i).vars

theorem varsOf_eq_biUnion {n m : ℕ} (φ : ThreeXorFormula n m) (S : Finset (Fin m)) :
    φ.varsOf S = S.biUnion fun i ↦ (φ i).vars := by
  rfl

/-- `(7/4)`-vertex expansion up to constraint-set size `s`. -/
@[expose] def IsVertexExpander {n m : ℕ} (φ : ThreeXorFormula n m) (s : ℕ) : Prop :=
  ∀ S : Finset (Fin m), 1 ≤ S.card → S.card ≤ s → 7 * S.card ≤ 4 * (φ.varsOf S).card

instance instDecidableIsVertexExpander {n m : ℕ} (φ : ThreeXorFormula n m) (s : ℕ) :
    Decidable (φ.IsVertexExpander s) := by
  unfold IsVertexExpander
  infer_instance

theorem isVertexExpander_iff {n m : ℕ} (φ : ThreeXorFormula n m) (s : ℕ) :
    φ.IsVertexExpander s ↔
      ∀ S : Finset (Fin m), 1 ≤ S.card → S.card ≤ s → 7 * S.card ≤ 4 * (φ.varsOf S).card :=
  Iff.rfl

end ThreeXorFormula

/-! ### Part 1: Schoenebeck Pseudo-Expectation Bridge for Multilinear SOS -/

section PseudoExpectationBridge

open MvPolynomial

/-- The `ℝ`-linear map `MultilinPoly (Fin n) →ₗ[ℝ] MvPolynomial (Fin n) ℝ` sending
`x_i ↦ (1 - X_i)/2` monomial-wise on the multilinear basis. -/
private noncomputable def toSignLin {n : ℕ} :
    MultilinPoly (Fin n) →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  liftLin fun s : Finset (Fin n) ↦ ∏ i ∈ s, ((1 - X i) * C (1 / 2 : ℝ))

private theorem toSignLin_monomial {n : ℕ} (s : Finset (Fin n)) (c : ℝ) :
    toSignLin (monomial s c) = C c * ∏ i ∈ s, ((1 - X i) * C (1 / 2 : ℝ)) := by
  rw [toSignLin, liftLin_monomial, smul_eq_C_mul]

private theorem toSignLin_one {n : ℕ} : toSignLin (1 : MultilinPoly (Fin n)) = 1 := by
  rw [one_eq_monomial, toSignLin_monomial]
  simp

private theorem totalDegree_toSignLin_le {n : ℕ} (p : MultilinPoly (Fin n)) :
    (toSignLin p).totalDegree ≤ MultilinPoly.degree p := by
  conv_lhs => rw [as_sum p, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [toSignLin_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ i ∈ m.sets,
      ((1 - X i) * C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_one]; omega
    · rw [show (-X i : MvPolynomial (Fin n) ℝ) = C (-1) * X i by simp]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  calc ∑ i ∈ m.sets, ((1 - X i) * C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ).totalDegree
      ≤ ∑ _i ∈ m.sets, 1 := Finset.sum_le_sum h1
    _ = m.sets.card := by simp
    _ ≤ MultilinPoly.degree p := le_degree_of_mem_support hm

private theorem pseudoExp_mul_X_sq_sub_one {n w : ℕ} {P : ParitySystem (Fin n)}
    (hP : ¬ P.Derives w ∅ true) (q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (P.pseudoExpectation (R := ℝ) hP).toLinearMap (q * (X i ^ 2 - 1)) = 0 := by
  conv_lhs => rw [q.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [mul_sub, mul_one, map_sub, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    ParitySystem.pseudoExpectation_monomial, ParitySystem.pseudoExpectation_monomial,
    Finsupp.oddSupport_add, Finsupp.oddSupport_single_two,
    show m.oddSupport ∆ (∅ : Finset (Fin n)) = m.oddSupport from symmDiff_bot _, sub_self]

private theorem pseudoExp_toSignLin_mul {n w : ℕ} {P : ParitySystem (Fin n)}
    (hP : ¬ P.Derives w ∅ true) (p q : MultilinPoly (Fin n)) :
    (P.pseudoExpectation (R := ℝ) hP).toLinearMap (toSignLin (p * q)) =
      (P.pseudoExpectation (R := ℝ) hP).toLinearMap (toSignLin p * toSignLin q) := by
  let E := (P.pseudoExpectation (R := ℝ) hP).toLinearMap
  have hsq : ∀ (r : MvPolynomial (Fin n) ℝ) (i : Fin n),
      E (r * ((1 - X i) * C (1 / 2 : ℝ)) * ((1 - X i) * C (1 / 2 : ℝ))) =
        E (r * ((1 - X i) * C (1 / 2 : ℝ))) := fun r i ↦ by
    have hid : r * ((1 - X i) * C (1 / 2 : ℝ)) * ((1 - X i) * C (1 / 2 : ℝ)) -
        r * ((1 - X i) * C (1 / 2 : ℝ)) =
        (r * C (1 / 4 : ℝ)) * (X i ^ 2 - 1) := by
      have hC : (C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by
        rw [← map_mul]; norm_num
      have hC2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) = C (1 / 4 : ℝ) * 2 := by
        rw [show (2 : MvPolynomial (Fin n) ℝ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
        norm_num
      calc r * ((1 - X i) * C (1 / 2 : ℝ)) * ((1 - X i) * C (1 / 2 : ℝ)) -
            r * ((1 - X i) * C (1 / 2 : ℝ))
          = r * ((1 - X i) ^ 2 * (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) - (1 - X i) * C (1 / 2 : ℝ)) := by
              ring
        _ = r * ((1 - X i) ^ 2 * C (1 / 4 : ℝ) - (1 - X i) * (C (1 / 4 : ℝ) * 2)) := by
              rw [hC, hC2]
        _ = (r * C (1 / 4 : ℝ)) * (X i ^ 2 - 1) := by ring
    have h0 := pseudoExp_mul_X_sq_sub_one hP (r * C (1 / 4 : ℝ)) i
    have : E (r * ((1 - X i) * C (1 / 2 : ℝ)) * ((1 - X i) * C (1 / 2 : ℝ)) -
        r * ((1 - X i) * C (1 / 2 : ℝ))) = 0 := by rw [hid]; exact h0
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hmon : ∀ (s t : Finset (Fin n)),
      E (∏ i ∈ s ∪ t, ((1 - X i) * C (1 / 2 : ℝ))) =
        E ((∏ i ∈ s, ((1 - X i) * C (1 / 2 : ℝ))) *
          (∏ i ∈ t, ((1 - X i) * C (1 / 2 : ℝ)))) := fun s t ↦ by
    have hprod : (∏ i ∈ s, ((1 - X i) * C (1 / 2 : ℝ))) *
        (∏ i ∈ t, ((1 - X i) * C (1 / 2 : ℝ))) =
        (∏ i ∈ s ∪ t, ((1 - X i) * C (1 / 2 : ℝ))) *
          (∏ i ∈ s ∩ t, ((1 - X i) * C (1 / 2 : ℝ))) :=
      (Finset.prod_union_inter (s₁ := s) (s₂ := t)).symm
    rw [hprod]
    have hsub : s ∩ t ⊆ s ∪ t := Finset.inter_subset_left.trans Finset.subset_union_left
    have hgen : ∀ (u : Finset (Fin n)), u ⊆ s ∪ t →
        E (∏ i ∈ s ∪ t, ((1 - X i) * C (1 / 2 : ℝ))) =
          E ((∏ i ∈ s ∪ t, ((1 - X i) * C (1 / 2 : ℝ))) *
            (∏ i ∈ u, ((1 - X i) * C (1 / 2 : ℝ)))) := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | @insert a u ha ih =>
        intro hu
        have ha_mem : a ∈ s ∪ t := hu (Finset.mem_insert_self a u)
        have hu' : u ⊆ s ∪ t := (Finset.subset_insert a u).trans hu
        rw [Finset.prod_insert ha]
        have hfac : (∏ i ∈ s ∪ t, ((1 - X i) * C (1 / 2 : ℝ))) *
            (((1 - X a) * C (1 / 2 : ℝ)) * (∏ i ∈ u, ((1 - X i) * C (1 / 2 : ℝ)))) =
            ((∏ i ∈ (s ∪ t).erase a, ((1 - X i) * C (1 / 2 : ℝ))) *
              (∏ i ∈ u, ((1 - X i) * C (1 / 2 : ℝ)))) *
              ((1 - X a) * C (1 / 2 : ℝ)) * ((1 - X a) * C (1 / 2 : ℝ)) := by
          rw [← Finset.mul_prod_erase (s ∪ t) _ ha_mem]
          ring
        rw [hfac, hsq]
        have hback : ((∏ i ∈ (s ∪ t).erase a, ((1 - X i) * C (1 / 2 : ℝ))) *
              (∏ i ∈ u, ((1 - X i) * C (1 / 2 : ℝ)))) * ((1 - X a) * C (1 / 2 : ℝ)) =
            (∏ i ∈ s ∪ t, ((1 - X i) * C (1 / 2 : ℝ))) *
              (∏ i ∈ u, ((1 - X i) * C (1 / 2 : ℝ))) := by
          rw [← Finset.mul_prod_erase (s ∪ t) _ ha_mem]
          ring
        rw [hback, ih hu']
    exact hgen (s ∩ t) hsub
  change E (toSignLin (p * q)) = E (toSignLin p * toSignLin q)
  conv_lhs => rw [as_sum p, as_sum q, Finset.sum_mul, map_sum, map_sum]
  conv_rhs => rw [as_sum p, as_sum q, map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [MultilinPoly.monomial_mul_monomial, toSignLin_monomial, toSignLin_monomial,
    toSignLin_monomial]
  have h1 : C (p.coeff m₁ * q.coeff m₂) * ∏ i ∈ m₁.sets ∪ m₂.sets, ((1 - X i) * C (1 / 2 : ℝ)) =
      (p.coeff m₁ * q.coeff m₂) • ∏ i ∈ m₁.sets ∪ m₂.sets, ((1 - X i) * C (1 / 2 : ℝ)) := by
    rw [smul_eq_C_mul]
  have h2 : (C (p.coeff m₁) * ∏ i ∈ m₁.sets, ((1 - X i) * C (1 / 2 : ℝ))) *
      (C (q.coeff m₂) * ∏ i ∈ m₂.sets, ((1 - X i) * C (1 / 2 : ℝ))) =
      (p.coeff m₁ * q.coeff m₂) • ((∏ i ∈ m₁.sets, ((1 - X i) * C (1 / 2 : ℝ))) *
        (∏ i ∈ m₂.sets, ((1 - X i) * C (1 / 2 : ℝ)))) := by
    rw [smul_eq_C_mul, map_mul]; ring
  rw [h1, h2, map_smul, map_smul, hmon m₁.sets m₂.sets]

private theorem degree_mul_triple_litPoly {n : ℕ} (c : ThreeXorConstraint n)
    (b₁ b₂ b₃ : Bool) (g : MultilinPoly (Fin n))
    (hdisj : ∀ m ∈ g.coeff.support, Disjoint m.sets c.vars) (hg : g ≠ 0) :
    MultilinPoly.degree g + 3 ≤
      MultilinPoly.degree (g * (litPoly c.v₁ b₁ * litPoly c.v₂ b₂ * litPoly c.v₃ b₃)) := by
  have hne : g.coeff.support.Nonempty := support_nonempty_of_ne_zero hg
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image g.coeff.support (fun m ↦ m.sets.card) hne
  have hdeg_g : MultilinPoly.degree g = m₀.sets.card :=
    le_antisymm (degree_le_iff.2 hmax) (le_degree_of_mem_support hm₀)
  let f := litPoly c.v₁ b₁ * litPoly c.v₂ b₂ * litPoly c.v₃ b₃
  have hf_supp : ∀ m ∈ f.coeff.support, m.sets ⊆ c.vars := by
    intro m hm
    have h12 := support_mul_sets_subset (support_litPoly_subset c.v₁ b₁)
      (support_litPoly_subset c.v₂ b₂)
    have h123 := support_mul_sets_subset h12 (support_litPoly_subset c.v₃ b₃) m hm
    refine h123.trans ?_
    intro x hx
    simp only [ThreeXorConstraint.vars, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert] at hx ⊢
    tauto
  have htop_f : f.coeff ⟨c.vars⟩ =
      (if b₁ then 1 else -1) * (if b₂ then 1 else -1) * (if b₃ then 1 else -1) := by
    have hlit_val : ∀ (v : Fin n) (b : Bool),
        litPoly v b = (if b then monomial ∅ 0 else monomial ∅ 1) +
          monomial {v} (if b then 1 else -1) := by
      intro v b
      cases b with
      | true => rw [litPoly_true, var_eq_monomial]; simp
      | false =>
        rw [litPoly_false, one_eq_monomial, var_eq_monomial, sub_eq_add_neg,
          ← neg_one_smul ℝ (monomial {v} 1), smul_monomial]
        simp
    let a₁ : ℝ := if b₁ then 1 else -1
    let a₂ : ℝ := if b₂ then 1 else -1
    let a₃ : ℝ := if b₃ then 1 else -1
    let c₁ : ℝ := if b₁ then 0 else 1
    let c₂ : ℝ := if b₂ then 0 else 1
    let c₃ : ℝ := if b₃ then 0 else 1
    have hf_eq : f = (monomial ∅ c₁ + monomial {c.v₁} a₁) * (monomial ∅ c₂ + monomial {c.v₂} a₂) *
        (monomial ∅ c₃ + monomial {c.v₃} a₃) := by
      dsimp only [f, a₁, a₂, a₃, c₁, c₂, c₃]
      rw [hlit_val c.v₁ b₁, hlit_val c.v₂ b₂, hlit_val c.v₃ b₃]
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp
    rw [hf_eq]
    simp only [add_mul, mul_add, MultilinPoly.monomial_mul_monomial, coeff_add,
      MultilinPoly.coeff_monomial]
    have hcard_lt : ∀ (s : Finset (Fin n)), s.card < 3 → s ≠ c.vars := fun s hlt heq ↦ by
      rw [heq, c.card_vars] at hlt; omega
    have hU : ({c.v₁} ∪ {c.v₂} ∪ {c.v₃} : Finset (Fin n)) = c.vars := by
      ext x; simp [ThreeXorConstraint.vars]
    have hpair_lt : ∀ u v : Fin n, ({u} ∪ {v} : Finset (Fin n)).card < 3 := fun u v ↦
      (Finset.card_union_le {u} {v}).trans_lt (by simp)
    simp only [hcard_lt (∅ ∪ ∅ ∪ ∅) (by simp),
      hcard_lt (∅ ∪ {c.v₂} ∪ ∅) (by simp),
      hcard_lt ({c.v₁} ∪ ∅ ∪ ∅) (by simp),
      hcard_lt ({c.v₁} ∪ {c.v₂} ∪ ∅) (by simpa using hpair_lt c.v₁ c.v₂),
      hcard_lt (∅ ∪ ∅ ∪ {c.v₃}) (by simp),
      hcard_lt (∅ ∪ {c.v₂} ∪ {c.v₃}) (by simpa using hpair_lt c.v₂ c.v₃),
      hcard_lt ({c.v₁} ∪ ∅ ∪ {c.v₃}) (by simpa using hpair_lt c.v₁ c.v₃),
      hU, ↓reduceIte, zero_add]
    rfl
  have hgf_top : (g * f).coeff ⟨m₀.sets ∪ c.vars⟩ = g.coeff m₀ * f.coeff ⟨c.vars⟩ := by
    conv_lhs => rw [as_sum g, as_sum f, Finset.sum_mul]
    simp only [Finset.mul_sum, MultilinPoly.monomial_mul_monomial, MultilinPoly.coeff_sum,
      MultilinPoly.coeff_monomial]
    rw [Finset.sum_eq_single m₀]
    · rw [Finset.sum_eq_single ⟨c.vars⟩]
      · simp
      · intro m₂ hm₂ hne
        refine ite_eq_right_iff.2 fun hsets ↦ absurd ?_ hne
        have hdisj0 := hdisj m₀ hm₀
        have hm₂_sub := hf_supp m₂ hm₂
        have heq2 : m₂.sets = c.vars := by
          ext x
          constructor
          · intro hx; exact hm₂_sub hx
          · intro hx
            have hxin : x ∈ m₀.sets ∪ m₂.sets := hsets.symm ▸ Finset.mem_union_right _ hx
            rcases Finset.mem_union.1 hxin with h1 | h2
            · exact absurd hx (Finset.disjoint_left.1 hdisj0 h1)
            · exact h2
        cases m₂; simpa using heq2
      · intro hnot
        have h0 : f.coeff ⟨c.vars⟩ = 0 := Finsupp.notMem_support_iff.1 hnot
        simp [h0]
    · intro m₁ hm₁ hne
      refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
      refine ite_eq_right_iff.2 fun hsets ↦ absurd ?_ hne
      have hdisj0 := hdisj m₀ hm₀
      have hdisj1 := hdisj m₁ hm₁
      have hm₂_sub := hf_supp m₂ hm₂
      have heq1 : m₁.sets = m₀.sets := by
        ext x
        constructor
        · intro hx
          have hxin : x ∈ m₀.sets ∪ c.vars := hsets ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.1 hxin with h1 | h2
          · exact h1
          · exact absurd h2 (Finset.disjoint_left.1 hdisj1 hx)
        · intro hx
          have hxin : x ∈ m₁.sets ∪ m₂.sets := hsets.symm ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.1 hxin with h1 | h2
          · exact h1
          · exact absurd (hm₂_sub h2) (Finset.disjoint_left.1 hdisj0 hx)
      cases m₁; cases m₀; simpa using heq1
    · intro hnot
      exact absurd hm₀ hnot
  have htop_ne : (g * f).coeff ⟨m₀.sets ∪ c.vars⟩ ≠ 0 := by
    rw [hgf_top]
    refine mul_ne_zero (Finsupp.mem_support_iff.1 hm₀) ?_
    rw [htop_f]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num
  have hle : (m₀.sets ∪ c.vars).card ≤ MultilinPoly.degree (g * f) :=
    le_degree_of_mem_support (Finsupp.mem_support_iff.2 htop_ne)
  rw [Finset.card_union_of_disjoint (hdisj m₀ hm₀), c.card_vars, ← hdeg_g] at hle
  exact hle

/-- **Schoenebeck's pseudo-expectation bridge for multilinear SOS**: if width-`(2 * d + 1)` parity
derivations from `φ.toParitySystem` do not derive `0 = 1`, then `φ.eqSet` has no multilinear SOS
refutation (even with Sherali-Adams box indicators) of degree at most `d`. -/
theorem not_sosRefutableInDegree_of_not_derives {n m d : ℕ} (φ : ThreeXorFormula n m)
    (hP : ¬ φ.toParitySystem.Derives (2 * d + 1) ∅ true) :
    ¬ SosRefutableInDegree φ.eqSet ∅ d := by
  rintro ⟨r, hr⟩
  let E := (φ.toParitySystem.pseudoExpectation (R := ℝ) hP)
  have hdeg := (SosDerivation.degree_le_iff r d).1 hr
  have heq0 : ∀ t ∈ r.eqTerms, E.toLinearMap (toSignLin (t.1 * t.2)) = 0 := by
    intro ⟨g, f⟩ ht
    have hfmem : f ∈ φ.eqSet := r.eqTerm_mem (g, f) ht
    obtain ⟨idx, hfidx⟩ := hfmem
    let c := φ idx
    obtain ⟨⟨b₁, b₂, b₃⟩, hbad, rfl⟩ := List.mem_map.1 hfidx
    have hxor := (ThreeXorConstraint.mem_badTriples_iff c.rhs b₁ b₂ b₃).1 hbad
    let ρ : Fin n → Option Bool := fun v ↦
      if v = c.v₁ then some b₁ else if v = c.v₂ then some b₂
      else if v = c.v₃ then some b₃ else none
    let g₀ := restrict ρ g
    have hgf : g * (litPoly c.v₁ b₁ * litPoly c.v₂ b₂ * litPoly c.v₃ b₃) =
        g₀ * (litPoly c.v₁ b₁ * litPoly c.v₂ b₂ * litPoly c.v₃ b₃) := by
      apply ext_eval_of_arbitrary
      intro α
      simp only [map_mul, g₀, eval_restrict]
      by_cases h1 : α c.v₁ = b₁
      · by_cases h2 : α c.v₂ = b₂
        · by_cases h3 : α c.v₃ = b₃
          · have hupd : (fun v ↦ match ρ v with | none => α v | some b => b) = α :=
              funext fun v ↦ by
                dsimp only [ρ]
                split_ifs with hv1 hv2 hv3
                · subst hv1; exact h1.symm
                · subst hv2; exact h2.symm
                · subst hv3; exact h3.symm
                · rfl
            exact congrArg (· * _) (congrArg (fun β ↦ MultilinPoly.eval β g) hupd.symm)
          · simp [eval_litPoly, h3]
        · simp [eval_litPoly, h2]
      · simp [eval_litPoly, h1]
    by_cases hg₀ : g₀ = 0
    · rw [hgf, hg₀, zero_mul, map_zero, map_zero]
    · have hdisj : ∀ m ∈ g₀.coeff.support, Disjoint m.sets c.vars := by
        intro m hm
        have hnone := support_restrict_subset ρ g m hm
        refine Finset.disjoint_left.2 fun v hv hvc ↦ ?_
        have hvnone := hnone v hv
        simp only [ThreeXorConstraint.vars, Finset.mem_insert, Finset.mem_singleton] at hvc
        rcases hvc with rfl | rfl | rfl
        · simp [ρ] at hvnone
        · simp [ρ, c.h₁₂.symm] at hvnone
        · simp [ρ, c.h₁₃.symm, c.h₂₃.symm] at hvnone
      have hdeg_g₀ : MultilinPoly.degree g₀ + 3 ≤ d :=
        (degree_mul_triple_litPoly c b₁ b₂ b₃ g₀ hdisj hg₀).trans (hgf ▸ hdeg.1 (g, _) ht)
      rw [hgf, pseudoExp_toSignLin_mul hP]
      let s₁ : ℝ := (-1) ^ b₁.toNat
      let s₂ : ℝ := (-1) ^ b₂.toNat
      let s₃ : ℝ := (-1) ^ b₃.toNat
      let σ : ℝ := (-1) ^ c.rhs.toNat
      have hs_prod : s₁ * s₂ * s₃ = -σ := by
        dsimp only [s₁, s₂, s₃, σ]
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases hrhs : c.rhs <;> simp_all
      have hs₁_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; cases b₁ <;> norm_num
      have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; cases b₂ <;> norm_num
      have hs₃_sq : s₃ * s₃ = 1 := by dsimp only [s₃]; cases b₃ <;> norm_num
      have hlit_sign : ∀ (v : Fin n) (b : Bool),
          toSignLin (litPoly v b) =
            (1 + C ((-1 : ℝ) ^ b.toNat) * X v) * C (1 / 2 : ℝ) := fun v b ↦ by
        cases b with
        | true =>
          rw [litPoly_true, var_eq_monomial, toSignLin_monomial]
          simp [sub_eq_add_neg]
        | false =>
          rw [litPoly_false, map_sub, toSignLin_one, var_eq_monomial, toSignLin_monomial]
          simp only [Finset.prod_singleton, map_one, one_mul, Bool.toNat_false, pow_zero]
          have h2 : (1 : MvPolynomial (Fin n) ℝ) = C (1 / 2 : ℝ) * 2 := by
            rw [show (2 : MvPolynomial (Fin n) ℝ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
            norm_num
          calc (1 : MvPolynomial (Fin n) ℝ) - (1 - X v) * C (1 / 2 : ℝ)
              = C (1 / 2 : ℝ) * 2 - (1 - X v) * C (1 / 2 : ℝ) := by rw [← h2]
            _ = (1 + X v) * C (1 / 2 : ℝ) := by ring
      have hprod_eq : toSignLin (litPoly c.v₁ b₁ * litPoly c.v₂ b₂ * litPoly c.v₃ b₃) =
          toSignLin (litPoly c.v₁ b₁) * toSignLin (litPoly c.v₂ b₂) *
            toSignLin (litPoly c.v₃ b₃) := by
        have hmul_disj : ∀ (p q : MultilinPoly (Fin n)),
            (∀ m₁ ∈ p.coeff.support, ∀ m₂ ∈ q.coeff.support, Disjoint m₁.sets m₂.sets) →
            toSignLin (p * q) = toSignLin p * toSignLin q := fun p q hdj ↦ by
          conv_lhs => rw [as_sum p, as_sum q, Finset.sum_mul, map_sum]
          conv_rhs => rw [as_sum p, as_sum q, map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
          rw [MultilinPoly.monomial_mul_monomial, toSignLin_monomial, toSignLin_monomial,
            toSignLin_monomial, Finset.prod_union (hdj m₁ hm₁ m₂ hm₂), map_mul]
          ring
        have h12 : toSignLin (litPoly c.v₁ b₁ * litPoly c.v₂ b₂) =
            toSignLin (litPoly c.v₁ b₁) * toSignLin (litPoly c.v₂ b₂) :=
          hmul_disj _ _ fun m₁ hm₁ m₂ hm₂ ↦
            Disjoint.mono (support_litPoly_subset c.v₁ b₁ m₁ hm₁)
              (support_litPoly_subset c.v₂ b₂ m₂ hm₂) (by simp [c.h₁₂])
        rw [hmul_disj, h12]
        intro m₁ hm₁ m₂ hm₂
        have hsub1 := support_mul_sets_subset (support_litPoly_subset c.v₁ b₁)
          (support_litPoly_subset c.v₂ b₂) m₁ hm₁
        refine Disjoint.mono hsub1 (support_litPoly_subset c.v₃ b₃ m₂ hm₂) ?_
        simp [c.h₁₃.symm, c.h₂₃.symm]
      rw [hprod_eq, hlit_sign c.v₁ b₁, hlit_sign c.v₂ b₂, hlit_sign c.v₃ b₃]
      let L : MvPolynomial (Fin n) ℝ :=
        C (-σ / 8) * (1 + C s₁ * X c.v₁ + C s₂ * X c.v₂ + C s₃ * X c.v₃)
      have hpar : ParitySystem.parityPoly ℝ c.vars c.rhs =
          X c.v₁ * X c.v₂ * X c.v₃ - C σ := by
        simp only [ParitySystem.parityPoly, ThreeXorConstraint.vars, σ]
        rw [Finset.prod_insert (by simp [c.h₁₂, c.h₁₃]),
          Finset.prod_insert (by simp [c.h₂₃]), Finset.prod_singleton, mul_assoc]
      have halg : (1 + C s₁ * X c.v₁) * C (1 / 2 : ℝ) *
          ((1 + C s₂ * X c.v₂) * C (1 / 2 : ℝ)) *
          ((1 + C s₃ * X c.v₃) * C (1 / 2 : ℝ)) =
          L * ParitySystem.parityPoly ℝ c.vars c.rhs +
            (C (σ * s₁ / 8) * X c.v₂ * X c.v₃) * (X c.v₁ ^ 2 - 1) +
            (C (σ * s₂ / 8) * X c.v₁ * X c.v₃) * (X c.v₂ ^ 2 - 1) +
            (C (σ * s₃ / 8) * X c.v₁ * X c.v₂) * (X c.v₃ ^ 2 - 1) := by
        rw [hpar]
        dsimp only [L]
        have hσs₁ : σ * s₁ = -(s₂ * s₃) := by
          calc σ * s₁ = -(-σ) * s₁ := by ring
            _ = -(s₁ * s₂ * s₃) * s₁ := by rw [← hs_prod]
            _ = -(s₁ * s₁) * (s₂ * s₃) := by ring
            _ = -(s₂ * s₃) := by rw [hs₁_sq]; ring
        have hσs₂ : σ * s₂ = -(s₁ * s₃) := by
          calc σ * s₂ = -(-σ) * s₂ := by ring
            _ = -(s₁ * s₂ * s₃) * s₂ := by rw [← hs_prod]
            _ = -(s₂ * s₂) * (s₁ * s₃) := by ring
            _ = -(s₁ * s₃) := by rw [hs₂_sq]; ring
        have hσs₃ : σ * s₃ = -(s₁ * s₂) := by
          calc σ * s₃ = -(-σ) * s₃ := by ring
            _ = -(s₁ * s₂ * s₃) * s₃ := by rw [← hs_prod]
            _ = -(s₃ * s₃) * (s₁ * s₂) := by ring
            _ = -(s₁ * s₂) := by rw [hs₃_sq]; ring
        have hσsq : σ * σ = 1 := by dsimp only [σ]; cases c.rhs <;> norm_num
        have h8 : (C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) * C (1 / 2 : ℝ) * C (1 / 2 : ℝ) =
            C (1 / 8 : ℝ) := by
          rw [← map_mul, ← map_mul]; norm_num
        have h1 : (C (-σ / 8) : MvPolynomial (Fin n) ℝ) = C (1 / 8 : ℝ) * C (-σ) := by
          rw [← map_mul]; ring_nf
        have h2 : (C (σ * s₁ / 8) : MvPolynomial (Fin n) ℝ) = C (1 / 8 : ℝ) * (C σ * C s₁) := by
          rw [← map_mul, ← map_mul]; ring_nf
        have h3 : (C (σ * s₂ / 8) : MvPolynomial (Fin n) ℝ) = C (1 / 8 : ℝ) * (C σ * C s₂) := by
          rw [← map_mul, ← map_mul]; ring_nf
        have h4 : (C (σ * s₃ / 8) : MvPolynomial (Fin n) ℝ) = C (1 / 8 : ℝ) * (C σ * C s₃) := by
          rw [← map_mul, ← map_mul]; ring_nf
        have hCσsq : (C σ : MvPolynomial (Fin n) ℝ) * C σ = 1 := by
          rw [← map_mul, hσsq, map_one]
        have hC1 : (C σ : MvPolynomial (Fin n) ℝ) * C s₁ = -(C s₂ * C s₃) := by
          rw [← map_mul, ← map_mul, hσs₁, map_neg]
        have hC2 : (C σ : MvPolynomial (Fin n) ℝ) * C s₂ = -(C s₁ * C s₃) := by
          rw [← map_mul, ← map_mul, hσs₂, map_neg]
        have hC3 : (C σ : MvPolynomial (Fin n) ℝ) * C s₃ = -(C s₁ * C s₂) := by
          rw [← map_mul, ← map_mul, hσs₃, map_neg]
        have hCp : (C s₁ : MvPolynomial (Fin n) ℝ) * C s₂ * C s₃ = -C σ := by
          rw [← map_mul, ← map_mul, hs_prod, map_neg]
        have hCneg : C (-σ) = -(C σ : MvPolynomial (Fin n) ℝ) := map_neg C σ
        calc (1 + C s₁ * X c.v₁) * C (1 / 2 : ℝ) *
              ((1 + C s₂ * X c.v₂) * C (1 / 2 : ℝ)) *
              ((1 + C s₃ * X c.v₃) * C (1 / 2 : ℝ))
            = (C (1 / 2 : ℝ) * C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) *
                ((1 + C s₁ * X c.v₁) * (1 + C s₂ * X c.v₂) * (1 + C s₃ * X c.v₃)) := by ring
          _ = C (1 / 8 : ℝ) * (1 + C s₁ * X c.v₁ + C s₂ * X c.v₂ + C s₃ * X c.v₃ +
                (C s₁ * C s₂) * X c.v₁ * X c.v₂ + (C s₁ * C s₃) * X c.v₁ * X c.v₃ +
                (C s₂ * C s₃) * X c.v₂ * X c.v₃ +
                (C s₁ * C s₂ * C s₃) * X c.v₁ * X c.v₂ * X c.v₃) := by rw [h8]; ring
          _ = C (1 / 8 : ℝ) * (C σ * C σ + C s₁ * X c.v₁ * (C σ * C σ) +
                C s₂ * X c.v₂ * (C σ * C σ) + C s₃ * X c.v₃ * (C σ * C σ) -
                (C σ * C s₃) * X c.v₁ * X c.v₂ - (C σ * C s₂) * X c.v₁ * X c.v₃ -
                (C σ * C s₁) * X c.v₂ * X c.v₃ - C σ * X c.v₁ * X c.v₂ * X c.v₃) := by
              rw [hCσsq, hC1, hC2, hC3, hCp]; ring
          _ = C (-σ / 8) * (1 + C s₁ * X c.v₁ + C s₂ * X c.v₂ + C s₃ * X c.v₃) *
                (X c.v₁ * X c.v₂ * X c.v₃ - C σ) +
              C (σ * s₁ / 8) * X c.v₂ * X c.v₃ * (X c.v₁ ^ 2 - 1) +
              C (σ * s₂ / 8) * X c.v₁ * X c.v₃ * (X c.v₂ ^ 2 - 1) +
              C (σ * s₃ / 8) * X c.v₁ * X c.v₂ * (X c.v₃ ^ 2 - 1) := by
              rw [h1, h2, h3, h4, hCneg]; ring
      rw [halg, mul_add, mul_add, mul_add, map_add, map_add, map_add]
      have hz1 : E.toLinearMap (toSignLin g₀ *
          (C (σ * s₁ / 8) * X c.v₂ * X c.v₃ * (X c.v₁ ^ 2 - 1))) = 0 := by
        rw [← mul_assoc]; exact pseudoExp_mul_X_sq_sub_one hP _ c.v₁
      have hz2 : E.toLinearMap (toSignLin g₀ *
          (C (σ * s₂ / 8) * X c.v₁ * X c.v₃ * (X c.v₂ ^ 2 - 1))) = 0 := by
        rw [← mul_assoc]; exact pseudoExp_mul_X_sq_sub_one hP _ c.v₂
      have hz3 : E.toLinearMap (toSignLin g₀ *
          (C (σ * s₃ / 8) * X c.v₁ * X c.v₂ * (X c.v₃ ^ 2 - 1))) = 0 := by
        rw [← mul_assoc]; exact pseudoExp_mul_X_sq_sub_one hP _ c.v₃
      rw [hz1, hz2, hz3, add_zero, add_zero, add_zero, ← mul_assoc]
      have hdegL : L.totalDegree ≤ 1 := by
        dsimp only [L]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega)
            ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))))
          ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]))))
          ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])))
      have hdeg_tot : (toSignLin g₀ * L * ParitySystem.parityPoly ℝ c.vars c.rhs).totalDegree ≤
          2 * d + 1 := by
        refine (totalDegree_mul _ _).trans ?_
        have hpdeg : (ParitySystem.parityPoly ℝ c.vars c.rhs).totalDegree ≤ 3 :=
          (ParitySystem.totalDegree_parityPoly_le c.vars c.rhs).trans (by rw [c.card_vars])
        have hgL : (toSignLin g₀ * L).totalDegree ≤ MultilinPoly.degree g₀ + 1 :=
          (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_toSignLin_le g₀) hdegL)
        omega
      have hmemP : ParitySystem.parityPoly ℝ c.vars c.rhs ∈ φ.toParitySystem.toPolys ℝ :=
        ParitySystem.parityPoly_mem_toPolys (List.mem_map.2 ⟨idx, List.mem_finRange idx, rfl⟩)
      exact E.map_mul_eq_zero _ hmemP (toSignLin g₀ * L) hdeg_tot
  have hsum_nonneg : ∀ s ∈ r.summands, 0 ≤ E.toLinearMap (toSignLin s.toPoly) := by
    intro s hs
    have hineq : s.ineq = none := by
      cases h : s.ineq with
      | none => rfl
      | some f => exact absurd (r.ineq_mem s hs f h) (Set.notMem_empty f)
    have hs_deg : s.degree ≤ d := hdeg.2 s hs
    rw [SosSummand.toPoly_none hineq, map_smul, map_smul, smul_eq_mul]
    refine mul_nonneg (r.weight_nonneg s hs) ?_
    have hinds : indicator s.boxDom s.boxAssign ^ 2 = indicator s.boxDom s.boxAssign :=
      pow_eq_self_of_eval_zero_or_one (fun α ↦ by rw [eval_indicator]; split_ifs <;> simp)
        (by omega)
    have hsq_eq : s.q ^ 2 * indicator s.boxDom s.boxAssign =
        (s.q * indicator s.boxDom s.boxAssign) * (s.q * indicator s.boxDom s.boxAssign) := by
      calc s.q ^ 2 * indicator s.boxDom s.boxAssign
          = s.q ^ 2 * indicator s.boxDom s.boxAssign ^ 2 := by rw [hinds]
        _ = (s.q * indicator s.boxDom s.boxAssign) * (s.q * indicator s.boxDom s.boxAssign) := by
            ring
    rw [hsq_eq, pseudoExp_toSignLin_mul hP, ← sq]
    refine E.map_sq_nonneg _ ?_
    have hdeg_qI : MultilinPoly.degree (s.q * indicator s.boxDom s.boxAssign) ≤ d := by
      refine (degree_mul_le _ _).trans ?_
      have hi := degree_indicator_le s.boxDom s.boxAssign
      rw [SosSummand.degree_none hineq] at hs_deg
      omega
    have := (totalDegree_toSignLin_le (s.q * indicator s.boxDom s.boxAssign)).trans hdeg_qI
    omega
  have hneg1 : E.toLinearMap (toSignLin (-1 : MultilinPoly (Fin n))) = -1 := by
    rw [map_neg, map_neg, toSignLin_one, E.map_one]
  have hcomb := congrArg (fun p ↦ E.toLinearMap (toSignLin p)) r.eq
  rw [map_add, map_add, map_list_sum, map_list_sum, map_list_sum, map_list_sum,
    List.map_map, List.map_map, List.map_map, List.map_map, hneg1] at hcomb
  have hleft0 : (r.eqTerms.map ((⇑E.toLinearMap ∘ ⇑toSignLin) ∘ fun t ↦ t.1 * t.2)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact heq0 t ht
  have hright_nn : 0 ≤
      (r.summands.map ((⇑E.toLinearMap ∘ ⇑toSignLin) ∘ SosSummand.toPoly)).sum := by
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact hsum_nonneg s hs
  linarith

end PseudoExpectationBridge

/-! ### Part 2: Vertex Expansion Implies Parity-Derivation Width Lower Bound -/

section ExpansionWidth

private def xorVars {n m : ℕ} (φ : ThreeXorFormula n m) (S : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ Odd (S.filter fun i ↦ v ∈ (φ i).vars).card

private theorem xorVars_empty {n m : ℕ} (φ : ThreeXorFormula n m) : xorVars φ ∅ = ∅ := by
  ext v; simp [xorVars]

private theorem xorVars_singleton {n m : ℕ} (φ : ThreeXorFormula n m) (i : Fin m) :
    xorVars φ {i} = (φ i).vars := by
  ext v
  simp only [xorVars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_singleton]
  split_ifs with h <;> simp [h]

private theorem xorVars_symmDiff {n m : ℕ} (φ : ThreeXorFormula n m) (S T : Finset (Fin m)) :
    xorVars φ (S ∆ T) = xorVars φ S ∆ xorVars φ T := by
  ext v
  simp only [xorVars, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  let A := S.filter fun i ↦ v ∈ (φ i).vars
  let B := T.filter fun i ↦ v ∈ (φ i).vars
  have hSD : (S ∆ T).filter (fun i ↦ v ∈ (φ i).vars) = A ∆ B := by
    ext i
    simp [A, B, Finset.mem_symmDiff]
    tauto
  rw [hSD]
  have hcard : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have h1 : A ∆ B = (A ∪ B) \ (A ∩ B) := by
      ext x; simp [Finset.mem_symmDiff]; tauto
    rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_union]
    have h2 := Finset.card_union_add_card_inter A B
    have h3 : (A ∩ B).card ≤ (A ∪ B).card := Finset.card_le_card Finset.inter_subset_union
    omega
  have hodd := congrArg Odd hcard
  simp only [Nat.odd_add, even_two_mul, iff_true, ← Nat.not_odd_iff_even] at hodd
  change Odd (A ∆ B).card ↔ (Odd A.card ∧ ¬ Odd B.card) ∨ (Odd B.card ∧ ¬ Odd A.card)
  rw [hodd]
  tauto

private theorem card_le_two_mul_xorVars {n m s : ℕ} {φ : ThreeXorFormula n m}
    (hexp : φ.IsVertexExpander s) {S : Finset (Fin m)} (h1 : 1 ≤ S.card) (hs : S.card ≤ s) :
    S.card ≤ 2 * (xorVars φ S).card := by
  let V := φ.varsOf S
  let U := V.filter fun v ↦ (S.filter fun i ↦ v ∈ (φ i).vars).card = 1
  have hU_sub : U ⊆ xorVars φ S := fun v hv ↦ by
    obtain ⟨_, hcard1⟩ := Finset.mem_filter.1 hv
    simp [xorVars, hcard1]
  have hinc_eq : ∑ v ∈ V, (S.filter fun i ↦ v ∈ (φ i).vars).card = 3 * S.card := by
    have h1 : ∑ v ∈ V, (S.filter fun i ↦ v ∈ (φ i).vars).card =
        ∑ i ∈ S, (V.filter fun v ↦ v ∈ (φ i).vars).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ i ∈ S, (V.filter fun v ↦ v ∈ (φ i).vars).card = 3 := fun i hi ↦ by
      have heq : V.filter (fun v ↦ v ∈ (φ i).vars) = (φ i).vars := by
        ext v
        simp only [Finset.mem_filter, V, ThreeXorFormula.varsOf, Finset.mem_biUnion]
        exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨i, hi, hv⟩, hv⟩⟩
      rw [heq, (φ i).card_vars]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hinc_ge : 2 * V.card ≤ 3 * S.card + U.card := by
    have hsplit : ∑ v ∈ V, (S.filter fun i ↦ v ∈ (φ i).vars).card =
        ∑ v ∈ U, (S.filter fun i ↦ v ∈ (φ i).vars).card +
          ∑ v ∈ V \ U, (S.filter fun i ↦ v ∈ (φ i).vars).card :=
      (Finset.sum_sdiff (Finset.filter_subset _ V)).symm.trans (add_comm _ _)
    have hU_sum : ∑ v ∈ U, (S.filter fun i ↦ v ∈ (φ i).vars).card = U.card := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.1 hv).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have hrest_ge : 2 * (V \ U).card ≤ ∑ v ∈ V \ U, (S.filter fun i ↦ v ∈ (φ i).vars).card := by
      have hge2 : ∀ v ∈ V \ U, 2 ≤ (S.filter fun i ↦ v ∈ (φ i).vars).card := by
        intro v hv
        obtain ⟨hvV, hvU⟩ := Finset.mem_sdiff.1 hv
        obtain ⟨i, hiS, hvi⟩ := Finset.mem_biUnion.1 hvV
        have hpos : 1 ≤ (S.filter fun j ↦ v ∈ (φ j).vars).card :=
          Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hiS, hvi⟩⟩
        have hne1 : (S.filter fun j ↦ v ∈ (φ j).vars).card ≠ 1 :=
          fun h1 ↦ hvU (Finset.mem_filter.2 ⟨hvV, h1⟩)
        omega
      calc 2 * (V \ U).card = ∑ _v ∈ V \ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ V \ U, (S.filter fun i ↦ v ∈ (φ i).vars).card := Finset.sum_le_sum hge2
    have hVU : U.card + (V \ U).card = V.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ V)
    omega
  have hexp' := hexp S h1 hs
  have hUle : U.card ≤ (xorVars φ S).card := Finset.card_le_card hU_sub
  dsimp only [V] at hinc_ge
  omega

/-- **Vertex expansion implies parity-derivation width lower bound**: if `φ` is a `(7/4)`-vertex
expander up to size `s`, then width-`(s / 4)` parity derivations from `φ.toParitySystem` cannot
derive `0 = 1`. -/
theorem not_derives_of_isVertexExpander {n m s : ℕ} {φ : ThreeXorFormula n m}
    (hexp : φ.IsVertexExpander s) :
    ¬ φ.toParitySystem.Derives (s / 4) ∅ true := by
  have hinv : ∀ {T : Finset (Fin n)} {b : Bool},
      φ.toParitySystem.Derives (s / 4) T b →
      ∃ S : Finset (Fin m), xorVars φ S = T ∧ parityOn S (fun i ↦ (φ i).rhs) = b ∧
        S.card ≤ 2 * (s / 4) := by
    intro T b h
    induction h with
    | empty =>
      exact ⟨∅, xorVars_empty φ, parityOn_empty _, Nat.zero_le _⟩
    | @mem T b hmem hcard =>
      obtain ⟨i, _, hi⟩ := List.mem_map.1 hmem
      have hTi : (φ i).vars = T := congrArg ParityEquation.vars hi
      have hbi : (φ i).rhs = b := congrArg ParityEquation.rhs hi
      have h3 : 3 ≤ s / 4 := by rw [← hTi, (φ i).card_vars] at hcard; exact hcard
      refine ⟨{i}, ?_, ?_, by simp; omega⟩
      · rw [xorVars_singleton, hTi]
      · rw [parityOn_singleton, hbi]
    | @symmDiff T₁ T₂ b₁ b₂ _ _ hcard ih₁ ih₂ =>
      obtain ⟨S₁, hX₁, hR₁, hC₁⟩ := ih₁
      obtain ⟨S₂, hX₂, hR₂, hC₂⟩ := ih₂
      refine ⟨S₁ ∆ S₂, ?_, ?_, ?_⟩
      · rw [xorVars_symmDiff, hX₁, hX₂]
      · rw [parityOn_symmDiff, hR₁, hR₂]
      · by_cases hempty : (S₁ ∆ S₂).card = 0
        · omega
        · have hle_s : (S₁ ∆ S₂).card ≤ s :=
            ((Finset.card_le_card Finset.symmDiff_subset_union).trans
              (Finset.card_union_le S₁ S₂)).trans (by omega)
          have hbe := card_le_two_mul_xorVars hexp (by omega) hle_s
          rw [xorVars_symmDiff, hX₁, hX₂] at hbe
          omega
  intro hcontra
  obtain ⟨S, hX, hR, hC⟩ := hinv hcontra
  by_cases hS0 : S = ∅
  · subst hS0
    rw [parityOn_empty] at hR
    exact Bool.false_ne_true hR
  · have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS0)
    have hbe := card_le_two_mul_xorVars hexp hpos (by omega)
    rw [hX, Finset.card_empty] at hbe
    omega

end ExpansionWidth

end Papers.arxiv_1504_01656
