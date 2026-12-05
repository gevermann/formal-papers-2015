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

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.arxiv_1504_01656.Multilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sums-of-Squares Proof System

This module formalizes the multilinear sums-of-squares (SOS) proof system from Section 2
(`sec:preliminaries`, Definition 2.2 `def:sums-of-squares`) of Massimo Lauria and Jakob Nordström,
*Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`).

## Main definitions

* `Papers.arxiv_1504_01656.SosSummand`, `SosDerivation`, `SosRefutation`: sound multilinear
  sums-of-squares derivations and refutations tracking square factors `q`, box-constraint
  indicators `δ_α`, degree, domain-degree, and monomial size.
* `Papers.arxiv_1504_01656.LiteralMultilinSosRefutation`: the literal multilinear definition from
  Definition 2.2 (`def:sums-of-squares`), retained to state formal counterexamples showing why
  tracking square factors explicitly is mathematically necessary.
* `Papers.arxiv_1504_01656.clauseFalsifyPoly`: the clause falsification indicator `δ_{¬C}`.

## Main results

* `Papers.arxiv_1504_01656.SosRefutation.not_exists_eval`: soundness of SOS refutations.
* `Papers.arxiv_1504_01656.SosRefutation.ofCslibSos`: multilinearization embeds standard
  `Cslib.Logic.PL.SOS.Refutation` into `SosRefutation` without increasing degree.
* `Papers.arxiv_1504_01656.literal_multilin_sos_of_unsat_indicators` and
  `literal_multilin_sos_of_unsat_cnf`: counterexamples for the literal multilinear Definition 2.2.
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Sound Sums-of-Squares Proof System -/

/-- A single positive summand `weight • (q ^ 2 * δ_{boxDom = boxAssign} * h)` in a multilinear
sums-of-squares derivation, where `h = 1` when `ineq = none` and `h ∈ I` when `ineq = some h`. -/
structure SosSummand (V : Type*) where
  /-- Nonnegative real scalar weight. -/
  weight : ℝ
  /-- Polynomial whose square multiplies the summand. -/
  q : MultilinPoly V
  /-- Domain of the Sherali-Adams box-constraint indicator `∏_{v ∈ boxDom} δ_{v = boxAssign v}`. -/
  boxDom : Finset V
  /-- Boolean values fixed by the box-constraint indicator. -/
  boxAssign : V → Bool
  /-- Optional inequality constraint `h ∈ I` (`none` stands for `1`). -/
  ineq : Option (MultilinPoly V)

namespace SosSummand

variable {V D : Type*}

/-- The multilinear polynomial `weight • (q ^ 2 * δ_{boxDom = boxAssign} * h)` of a summand. -/
@[expose] noncomputable def toPoly [DecidableEq V] (s : SosSummand V) : MultilinPoly V :=
  s.weight • (s.q ^ 2 * indicator s.boxDom s.boxAssign * s.ineq.getD 1)

/-- The formal SOS degree `2 * deg(q) + |boxDom| + deg(h)` of a summand. -/
@[expose] noncomputable def degree (s : SosSummand V) : ℕ :=
  2 * MultilinPoly.degree s.q + s.boxDom.card + (s.ineq.map MultilinPoly.degree).getD 0

/-- The formal SOS domain-degree `2 * domDeg(q) + |dom(boxDom)| + domDeg(h)` of a summand. -/
@[expose] noncomputable def domDegree [DecidableEq D] (dom : V → Option D) (s : SosSummand V) : ℕ :=
  2 * MultilinPoly.domDegree dom s.q + (domIndices dom s.boxDom).card +
    (s.ineq.map (MultilinPoly.domDegree dom)).getD 0

/-- The monomial size of a summand: monomials of `q` plus monomials of `δ_{boxDom = boxAssign}`. -/
@[expose] noncomputable def size [DecidableEq V] (s : SosSummand V) : ℕ :=
  s.q.monomialCount + (indicator s.boxDom s.boxAssign).monomialCount

theorem toPoly_eq [DecidableEq V] (s : SosSummand V) :
    s.toPoly = s.weight • (s.q ^ 2 * indicator s.boxDom s.boxAssign * s.ineq.getD 1) := by
  rfl

theorem toPoly_none [DecidableEq V] {s : SosSummand V} (h : s.ineq = none) :
    s.toPoly = s.weight • (s.q ^ 2 * indicator s.boxDom s.boxAssign) := by
  rw [toPoly, h, Option.getD_none, mul_one]

theorem toPoly_some [DecidableEq V] {s : SosSummand V} {p : MultilinPoly V} (h : s.ineq = some p) :
    s.toPoly = s.weight • (s.q ^ 2 * indicator s.boxDom s.boxAssign * p) := by
  rw [toPoly, h, Option.getD_some]

@[simp] theorem toPoly_mk [DecidableEq V] (w : ℝ) (q : MultilinPoly V) (S : Finset V)
    (β : V → Bool) (h : Option (MultilinPoly V)) :
    (SosSummand.mk w q S β h).toPoly = w • (q ^ 2 * indicator S β * h.getD 1) := by
  rfl

theorem degree_none {s : SosSummand V} (h : s.ineq = none) :
    s.degree = 2 * MultilinPoly.degree s.q + s.boxDom.card := by
  rw [degree, h, Option.map_none, Option.getD_none, add_zero]

theorem degree_some {s : SosSummand V} {p : MultilinPoly V} (h : s.ineq = some p) :
    s.degree = 2 * MultilinPoly.degree s.q + s.boxDom.card + MultilinPoly.degree p := by
  rw [degree, h, Option.map_some, Option.getD_some]

@[simp] theorem degree_mk (w : ℝ) (q : MultilinPoly V) (S : Finset V)
    (β : V → Bool) (h : Option (MultilinPoly V)) :
    (SosSummand.mk w q S β h).degree =
      2 * MultilinPoly.degree q + S.card + (h.map MultilinPoly.degree).getD 0 := by
  rfl

theorem domDegree_eq [DecidableEq D] (dom : V → Option D) (s : SosSummand V) :
    s.domDegree dom = 2 * MultilinPoly.domDegree dom s.q + (domIndices dom s.boxDom).card +
      (s.ineq.map (MultilinPoly.domDegree dom)).getD 0 := by
  rfl

theorem domDegree_none [DecidableEq D] (dom : V → Option D) {s : SosSummand V}
    (h : s.ineq = none) :
    s.domDegree dom = 2 * MultilinPoly.domDegree dom s.q + (domIndices dom s.boxDom).card := by
  rw [domDegree, h, Option.map_none, Option.getD_none, add_zero]

theorem domDegree_some [DecidableEq D] (dom : V → Option D) {s : SosSummand V}
    {p : MultilinPoly V} (h : s.ineq = some p) :
    s.domDegree dom = 2 * MultilinPoly.domDegree dom s.q + (domIndices dom s.boxDom).card +
      MultilinPoly.domDegree dom p := by
  rw [domDegree, h, Option.map_some, Option.getD_some]

@[simp] theorem domDegree_mk [DecidableEq D] (dom : V → Option D) (w : ℝ) (q : MultilinPoly V)
    (S : Finset V) (β : V → Bool) (h : Option (MultilinPoly V)) :
    (SosSummand.mk w q S β h).domDegree dom =
      2 * MultilinPoly.domDegree dom q + (domIndices dom S).card +
        (h.map (MultilinPoly.domDegree dom)).getD 0 := by
  rfl

@[simp] theorem size_mk [DecidableEq V] (w : ℝ) (q : MultilinPoly V) (S : Finset V)
    (β : V → Bool) (h : Option (MultilinPoly V)) :
    (SosSummand.mk w q S β h).size = q.monomialCount + (indicator S β).monomialCount := by
  rfl

theorem size_eq_add [DecidableEq V] (s : SosSummand V) :
    s.size = s.q.monomialCount + (indicator s.boxDom s.boxAssign).monomialCount := by
  rfl

theorem eval_toPoly_nonneg [DecidableEq V] (s : SosSummand V) (hw : 0 ≤ s.weight)
    (α : V → Bool) (hI : ∀ h, s.ineq = some h → 0 ≤ eval α h) :
    0 ≤ eval α s.toPoly := by
  rw [toPoly, map_smul, smul_eq_mul, map_mul, map_mul, map_pow]
  refine mul_nonneg hw (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
  · rw [eval_indicator]
    split_ifs <;> norm_num
  · cases hineq : s.ineq with
    | none => simp
    | some h => exact hI h hineq

theorem q_monomialCount_add_one_le_size [DecidableEq V] (s : SosSummand V) :
    s.q.monomialCount + 1 ≤ s.size :=
  Nat.add_le_add_left (one_le_monomialCount_indicator s.boxDom s.boxAssign) _

theorem degree_toPoly_le [DecidableEq V] (s : SosSummand V) :
    MultilinPoly.degree s.toPoly ≤ s.degree := by
  rw [toPoly, degree]
  refine (degree_smul_le _ _).trans ((degree_mul_le _ _).trans ?_)
  refine Nat.add_le_add ((degree_mul_le _ _).trans ?_) ?_
  · refine Nat.add_le_add ?_ (degree_indicator_le _ _)
    rw [sq]
    exact (degree_mul_le _ _).trans (by omega)
  · cases s.ineq <;> simp

end SosSummand

/-- The set of clause inequality polynomials `{S(C) - 1 | C ∈ φ}` encoding a CNF formula `φ`. -/
@[expose] def cnfIneqPolys {V : Type*} [DecidableEq V] (φ : CNF V) : Set (MultilinPoly V) :=
  {h | ∃ c ∈ φ, clauseIneqPoly c = h}

/-- A sound multilinear sums-of-squares derivation of `target ≥ 0` from polynomial equations
`f = 0` (`f ∈ E`) and polynomial inequalities `h ≥ 0` (`h ∈ I`), corresponding to Definition 2.2
(`def:sums-of-squares`) with square factors tracked explicitly. -/
structure SosDerivation {V : Type*} [DecidableEq V]
    (E I : Set (MultilinPoly V)) (target : MultilinPoly V) where
  /-- Equation terms `(g, f)` representing `g * f` with `f ∈ E`. -/
  eqTerms : List (MultilinPoly V × MultilinPoly V)
  /-- Positive square/box-indicator summands. -/
  summands : List (SosSummand V)
  /-- Every equation term uses an equation from `E`. -/
  eqTerm_mem : ∀ t ∈ eqTerms, t.2 ∈ E
  /-- Every summand has a nonnegative weight. -/
  weight_nonneg : ∀ s ∈ summands, 0 ≤ s.weight
  /-- Every optional inequality factor of a summand belongs to `I`. -/
  ineq_mem : ∀ s ∈ summands, ∀ h, s.ineq = some h → h ∈ I
  /-- The multilinear polynomial identity certifying `target ≥ 0`. -/
  eq : (eqTerms.map fun t ↦ t.1 * t.2).sum + (summands.map SosSummand.toPoly).sum = target

/-- A sums-of-squares refutation of `E = 0, I ≥ 0` is a derivation of `-1 ≥ 0`. -/
abbrev SosRefutation {V : Type*} [DecidableEq V] (E I : Set (MultilinPoly V)) : Type _ :=
  SosDerivation E I (-1)

namespace SosDerivation

variable {V D : Type*} [DecidableEq V] {E I : Set (MultilinPoly V)} {p : MultilinPoly V}

/-- The degree of an SOS derivation. -/
noncomputable def degree (r : SosDerivation E I p) : ℕ :=
  max
    (r.eqTerms.foldr (fun t acc ↦ max (MultilinPoly.degree (t.1 * t.2)) acc) 0)
    (r.summands.foldr (fun s acc ↦ max s.degree acc) 0)

/-- The domain-degree of an SOS derivation with respect to `dom : V → Option D`. -/
noncomputable def domDegree [DecidableEq D] (dom : V → Option D) (r : SosDerivation E I p) : ℕ :=
  max
    (r.eqTerms.foldr (fun t acc ↦ max (MultilinPoly.domDegree dom (t.1 * t.2)) acc) 0)
    (r.summands.foldr (fun s acc ↦ max (s.domDegree dom) acc) 0)

/-- The monomial size of an SOS derivation. -/
@[expose] noncomputable def size (r : SosDerivation E I p) : ℕ :=
  (r.eqTerms.map fun t ↦ (t.1 * t.2).monomialCount).sum +
    (r.summands.map SosSummand.size).sum

theorem size_eq_sum (r : SosDerivation E I p) :
    r.size = (r.eqTerms.map fun t ↦ (t.1 * t.2).monomialCount).sum +
      (r.summands.map SosSummand.size).sum := by
  rfl

theorem summands_size_le_size (r : SosDerivation E I p) :
    (r.summands.map SosSummand.size).sum ≤ r.size :=
  Nat.le_add_left _ _

/-- Predicate asserting that every summand uses no nontrivial box-indicator (`boxDom = ∅`),
i.e. a pure sums-of-squares derivation without Sherali-Adams products. -/
@[expose] def IsPureSos (r : SosDerivation E I p) : Prop :=
  ∀ s ∈ r.summands, s.boxDom = ∅

private theorem foldr_max_le_iff {α : Type*} (f : α → ℕ) (l : List α) (d : ℕ) :
    l.foldr (fun x acc ↦ max (f x) acc) 0 ≤ d ↔ ∀ x ∈ l, f x ≤ d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem degree_le_iff (r : SosDerivation E I p) (d : ℕ) :
    r.degree ≤ d ↔
      (∀ t ∈ r.eqTerms, MultilinPoly.degree (t.1 * t.2) ≤ d) ∧
      (∀ s ∈ r.summands, s.degree ≤ d) := by
  rw [degree, max_le_iff, foldr_max_le_iff, foldr_max_le_iff]

theorem domDegree_le_iff [DecidableEq D] (dom : V → Option D) (r : SosDerivation E I p) (d : ℕ) :
    r.domDegree dom ≤ d ↔
      (∀ t ∈ r.eqTerms, MultilinPoly.domDegree dom (t.1 * t.2) ≤ d) ∧
      (∀ s ∈ r.summands, s.domDegree dom ≤ d) := by
  rw [domDegree, max_le_iff, foldr_max_le_iff, foldr_max_le_iff]

/-- Soundness of SOS derivations: if `α` satisfies `E = 0` and `I ≥ 0`, then `eval α p ≥ 0`. -/
theorem eval_nonneg (r : SosDerivation E I p) (α : V → Bool)
    (hE : ∀ f ∈ E, eval α f = 0) (hI : ∀ h ∈ I, 0 ≤ eval α h) :
    0 ≤ eval α p := by
  rw [← r.eq, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have heq0 : (r.eqTerms.map (⇑(eval α) ∘ fun t ↦ t.1 * t.2)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply, map_mul, hE t.2 (r.eqTerm_mem t ht), mul_zero]
  rw [heq0, zero_add]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  exact s.eval_toPoly_nonneg (r.weight_nonneg s hs) α fun h hh ↦ hI h (r.ineq_mem s hs h hh)

end SosDerivation

/-- **Soundness of SOS refutations**: a system with an SOS refutation has no Boolean solution. -/
theorem SosRefutation.not_exists_eval {V : Type*} [DecidableEq V]
    {E I : Set (MultilinPoly V)} (r : SosRefutation E I) :
    ¬ ∃ α : V → Bool, (∀ f ∈ E, eval α f = 0) ∧ (∀ h ∈ I, 0 ≤ eval α h) := by
  rintro ⟨α, hE, hI⟩
  have h := r.eval_nonneg α hE hI
  rw [map_neg, map_one] at h
  linarith

/-- Predicate: `E = 0, I ≥ 0` has an SOS refutation of degree at most `d`. -/
@[expose] def SosRefutableInDegree {V : Type*} [DecidableEq V]
    (E I : Set (MultilinPoly V)) (d : ℕ) : Prop :=
  ∃ r : SosRefutation E I, r.degree ≤ d

theorem sosRefutableInDegree_iff {V : Type*} [DecidableEq V]
    {E I : Set (MultilinPoly V)} {d : ℕ} :
    SosRefutableInDegree E I d ↔ ∃ r : SosRefutation E I, r.degree ≤ d :=
  Iff.rfl

/-- Predicate: `E = 0, I ≥ 0` has an SOS refutation of domain-degree at most `d`. -/
@[expose] def SosRefutableInDomDegree {V D : Type*} [DecidableEq V] [DecidableEq D]
    (dom : V → Option D) (E I : Set (MultilinPoly V)) (d : ℕ) : Prop :=
  ∃ r : SosRefutation E I, r.domDegree dom ≤ d

theorem sosRefutableInDomDegree_iff {V D : Type*} [DecidableEq V] [DecidableEq D]
    {dom : V → Option D} {E I : Set (MultilinPoly V)} {d : ℕ} :
    SosRefutableInDomDegree dom E I d ↔ ∃ r : SosRefutation E I, r.domDegree dom ≤ d :=
  Iff.rfl

/-- Predicate: `E = 0, I ≥ 0` has an SOS refutation of monomial size at most `S`. -/
@[expose] def SosRefutableInSize {V : Type*} [DecidableEq V]
    (E I : Set (MultilinPoly V)) (S : ℕ) : Prop :=
  ∃ r : SosRefutation E I, r.size ≤ S

/-- Multilinearization embeds any standard `Cslib.Logic.PL.SOS.Refutation` over `ℝ` into a
multilinear `SosRefutation` of at most the same degree (Remark 2.3, `rem:sos-multilinearity`). -/
noncomputable def SosRefutation.ofCslibSos {V : Type*} [DecidableEq V]
    {F : List (MvPolynomial V ℝ)} {d : ℕ} (r : SOS.Refutation F d) :
    SosRefutation {f | ∃ g ∈ F, multilinHom g = f} ∅ where
  eqTerms := (List.finRange F.length).map fun i ↦
    (multilinHom (r.mult i), multilinHom (F.get i))
  summands := r.squares.map fun p ↦ ⟨p.1, multilinHom p.2, ∅, fun _ ↦ false, none⟩
  eqTerm_mem := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
    exact ⟨F.get i, List.get_mem F i, rfl⟩
  weight_nonneg := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    exact r.weight_nonneg p hp
  ineq_mem := by
    intro s hs h hh
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
    simp at hh
  eq := by
    have h := congrArg (multilinHom (V := V)) r.eq
    rw [map_add, map_sum, map_list_sum, List.map_map, map_neg, map_one] at h
    rw [← h]
    congr 1
    · rw [List.map_map, Fin.sum_univ_def]
      refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
      simp [Function.comp_apply, map_mul]
    · rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
      simp [SosSummand.toPoly, Function.comp_apply, map_mul, map_pow, Algebra.smul_def]

theorem SosRefutation.degree_ofCslibSos_le {V : Type*} [DecidableEq V]
    {F : List (MvPolynomial V ℝ)} {d : ℕ} (r : SOS.Refutation F d) :
    (SosRefutation.ofCslibSos r).degree ≤ d := by
  rw [SosDerivation.degree_le_iff]
  constructor
  · intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
    rw [← map_mul]
    exact (degree_multilinHom_le _).trans (r.totalDegree_mul_le i)
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    simp only [SosSummand.degree, Finset.card_empty, add_zero, Option.map_none,
      Option.getD_none]
    exact (Nat.mul_le_mul_left 2 (degree_multilinHom_le p.2)).trans
      (r.two_mul_totalDegree_le p hp)

/-! ### Formalization Note Counterexamples for Literal Multilinear Definition 2.2 -/

/-- Literal transcription of Definition 2.2 (`def:sums-of-squares`, lines 3681-3743) in the
multilinear ring, where `uⱼ = ∑ qⱼ,ₗ²` is collapsed in `MultilinPoly V` and degree/size are
measured solely on `gⱼ fⱼ`, `uⱼ hⱼ`, and `u₀`. As witnessed by the counterexamples below,
measuring degree and size only after multilinear squaring makes every unsatisfiable `w`-CNF or
3-XOR formula refutable in degree `w` and linear size. -/
structure LiteralMultilinSosRefutation {V : Type*} [DecidableEq V]
    (E I : Set (MultilinPoly V)) where
  /-- Equation terms `(gⱼ, fⱼ)` with `fⱼ ∈ E`. -/
  eqTerms : List (MultilinPoly V × MultilinPoly V)
  /-- Inequality terms `(uⱼ, hⱼ)` with `hⱼ ∈ I` and `uⱼ` a sum of squares in `MultilinPoly V`. -/
  ineqTerms : List (MultilinPoly V × MultilinPoly V)
  /-- Free sum of squares `u₀` in `MultilinPoly V`. -/
  u0 : MultilinPoly V
  /-- Every equation belongs to `E`. -/
  eqTerm_mem : ∀ t ∈ eqTerms, t.2 ∈ E
  /-- Every inequality belongs to `I`. -/
  ineqTerm_mem : ∀ t ∈ ineqTerms, t.2 ∈ I
  /-- Each inequality multiplier is a sum of squares in `MultilinPoly V`. -/
  ineqTerm_sos : ∀ t ∈ ineqTerms, ∃ qs : List (MultilinPoly V), t.1 = (qs.map (· ^ 2)).sum
  /-- `u₀` is a sum of squares in `MultilinPoly V`. -/
  u0_sos : ∃ qs : List (MultilinPoly V), u0 = (qs.map (· ^ 2)).sum
  /-- The refutation identity `∑ gⱼ fⱼ + ∑ uⱼ hⱼ + u₀ = -1`. -/
  eq : (eqTerms.map fun t ↦ t.1 * t.2).sum + (ineqTerms.map fun t ↦ t.1 * t.2).sum + u0 = -1

/-- Literal Definition 2.2 degree: max degree of `gⱼ fⱼ`, `uⱼ hⱼ`, and `u₀`. -/
noncomputable def LiteralMultilinSosRefutation.degree {V : Type*} [DecidableEq V]
    {E I : Set (MultilinPoly V)} (r : LiteralMultilinSosRefutation E I) : ℕ :=
  max (max
    (r.eqTerms.foldr (fun t acc ↦ max (MultilinPoly.degree (t.1 * t.2)) acc) 0)
    (r.ineqTerms.foldr (fun t acc ↦ max (MultilinPoly.degree (t.1 * t.2)) acc) 0))
    r.u0.degree

/-- Literal Definition 2.2 size: total monomial count of `gⱼ fⱼ`, `uⱼ hⱼ`, and `u₀`. -/
noncomputable def LiteralMultilinSosRefutation.size {V : Type*} [DecidableEq V]
    {E I : Set (MultilinPoly V)} (r : LiteralMultilinSosRefutation E I) : ℕ :=
  (r.eqTerms.map fun t ↦ (t.1 * t.2).monomialCount).sum +
    (r.ineqTerms.map fun t ↦ (t.1 * t.2).monomialCount).sum +
    r.u0.monomialCount

/-- **Counterexample to literal multilinear Definition 2.2 on indicator equations (e.g. 3-XOR)**:
Every unsatisfiable finite list `E` of `{0, 1}`-valued multilinear polynomials of degree `≤ d`
admits a literal multilinear SOS refutation of degree `≤ d` and size `≤ 2 ∑ |f| + 1`. -/
theorem literal_multilin_sos_of_unsat_indicators {V : Type*} [DecidableEq V] [Finite V]
    (E : List (MultilinPoly V)) (d : ℕ)
    (h01 : ∀ f ∈ E, ∀ α : V → Bool, eval α f = 0 ∨ eval α f = 1)
    (hdeg : ∀ f ∈ E, MultilinPoly.degree f ≤ d)
    (hunsat : ∀ α : V → Bool, ∃ f ∈ E, eval α f = 1) :
    ∃ r : LiteralMultilinSosRefutation {f | f ∈ E} ∅,
      r.degree ≤ d ∧ r.size ≤ 2 * (E.map monomialCount).sum + 1 := by
  have hu0_nonneg : ∀ α : V → Bool, 0 ≤ eval α (E.sum - 1) := by
    intro α
    rw [map_sub, map_one, map_list_sum, sub_nonneg]
    obtain ⟨f, hfE, hf1⟩ := hunsat α
    have hnonneg : ∀ x ∈ E.map (eval α), (0 : ℝ) ≤ x := by
      intro x hx
      obtain ⟨g, hgE, rfl⟩ := List.mem_map.1 hx
      rcases h01 g hgE α with h0 | h1 <;> linarith
    have hle : eval α f ≤ (E.map (eval α)).sum :=
      List.single_le_sum hnonneg (eval α f) (List.mem_map_of_mem hfE)
    linarith
  obtain ⟨q, hq, -⟩ := multilinear_representation_unique (fun α : V → Bool ↦
    Real.sqrt (eval α (E.sum - 1)))
  have hqsq : q ^ 2 = E.sum - 1 := by
    apply ext_eval
    intro α
    rw [map_pow, hq α, Real.sq_sqrt (hu0_nonneg α)]
  refine ⟨{
    eqTerms := E.map fun f ↦ (-1, f)
    ineqTerms := []
    u0 := E.sum - 1
    eqTerm_mem := fun t ht ↦ by obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht; exact hf
    ineqTerm_mem := by simp
    ineqTerm_sos := by simp
    u0_sos := ⟨[q], by simp [hqsq]⟩
    eq := by
      rw [List.map_map, List.map_nil, List.sum_nil, add_zero]
      have hneg : ∀ L : List (MultilinPoly V),
          (L.map ((fun t : MultilinPoly V × MultilinPoly V ↦ t.1 * t.2) ∘
            fun f ↦ (-1, f))).sum = -L.sum := fun L ↦ by
        induction L with
        | nil => simp
        | cons a l ih => simp [ih]; ring
      rw [hneg E]
      ring }, ?_, ?_⟩
  · have hsum_deg : MultilinPoly.degree E.sum ≤ d := by
      clear hu0_nonneg q hq hqsq hunsat h01
      induction E with
      | nil => simp
      | cons a l ih =>
        rw [List.sum_cons]
        exact (degree_add_le _ _).trans
          (max_le (hdeg a List.mem_cons_self) (ih fun f hf ↦ hdeg f (List.mem_cons_of_mem a hf)))
    have hfold : (E.map fun f ↦ (-1, f)).foldr
        (fun t acc ↦ max (MultilinPoly.degree (t.1 * t.2)) acc) 0 ≤ d := by
      rw [SosDerivation.foldr_max_le_iff]
      intro t ht
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht
      simpa using hdeg f hf
    simp only [LiteralMultilinSosRefutation.degree, List.foldr_nil]
    exact max_le (max_le hfold (Nat.zero_le _))
      ((degree_sub_le _ _).trans (max_le hsum_deg (by simp)))
  · have hsum_mc : monomialCount E.sum ≤ (E.map monomialCount).sum := by
      clear hu0_nonneg q hq hqsq hunsat h01 hdeg
      induction E with
      | nil => simp
      | cons a l ih =>
        rw [List.sum_cons, List.map_cons, List.sum_cons]
        exact (monomialCount_add_le _ _).trans (Nat.add_le_add_left ih _)
    have h1 : monomialCount (1 : MultilinPoly V) ≤ 1 := by
      rw [one_eq_monomial]; exact monomialCount_monomial_le ∅ 1
    have hu0_mc : monomialCount (E.sum - 1) ≤ (E.map monomialCount).sum + 1 :=
      (monomialCount_sub_le _ _).trans (Nat.add_le_add hsum_mc h1)
    have heq_mc : ((E.map fun f ↦ (-1, f)).map fun t ↦ (t.1 * t.2).monomialCount).sum =
        (E.map monomialCount).sum := by
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun f _ ↦ by simp [Function.comp_apply])
    simp only [LiteralMultilinSosRefutation.size, List.map_nil, List.sum_nil, add_zero, heq_mc]
    omega

/-! ### Clause Falsification Indicators and Resolution with Weakening -/

/-- The variable set of a clause `c`. -/
@[expose] def clauseVars {V : Type*} [DecidableEq V] (c : Clause V) : Finset V :=
  c.toFinset.image Prod.fst

/-- A clause is tautological if it contains both `(v, true)` and `(v, false)` for some `v`. -/
@[expose] def clauseIsTaut {V : Type*} (c : Clause V) : Prop :=
  ∃ v, (v, true) ∈ c ∧ (v, false) ∈ c

instance instDecidableClauseIsTaut {V : Type*} [DecidableEq V] (c : Clause V) :
    Decidable (clauseIsTaut c) :=
  decidable_of_iff (∃ l ∈ c, l.2 = true ∧ (l.1, false) ∈ c) <| by
    constructor
    · rintro ⟨⟨v, b⟩, h1, rfl, h2⟩; exact ⟨v, h1, h2⟩
    · rintro ⟨v, h1, h2⟩; exact ⟨(v, true), h1, rfl, h2⟩

/-- The falsification assignment of a clause `c`: sets `v` to `true` when `(v, false) ∈ c`. -/
@[expose] def clauseFalsifyAssign {V : Type*} [DecidableEq V] (c : Clause V) (v : V) : Bool :=
  decide ((v, false) ∈ c)

theorem clauseFalsifyAssign_eq_decide {V : Type*} [DecidableEq V] (c : Clause V) (v : V) :
    clauseFalsifyAssign c v = decide ((v, false) ∈ c) := by
  rfl

/-- The indicator polynomial `δ_{¬C}` evaluating to `1` iff `C` is falsified by `α` (`0` if `C` is
tautological). -/
noncomputable def clauseFalsifyPoly {V : Type*} [DecidableEq V] (c : Clause V) : MultilinPoly V :=
  if clauseIsTaut c then 0 else indicator (clauseVars c) (clauseFalsifyAssign c)

theorem clauseFalsifyPoly_of_isTaut {V : Type*} [DecidableEq V] {c : Clause V}
    (h : clauseIsTaut c) : clauseFalsifyPoly c = 0 := by
  simp [clauseFalsifyPoly, h]

theorem clauseFalsifyPoly_of_not_isTaut {V : Type*} [DecidableEq V] {c : Clause V}
    (h : ¬ clauseIsTaut c) :
    clauseFalsifyPoly c = indicator (clauseVars c) (clauseFalsifyAssign c) := by
  simp [clauseFalsifyPoly, h]

theorem eval_clauseFalsifyPoly {V : Type*} [DecidableEq V] (α : V → Bool) (c : Clause V) :
    eval α (clauseFalsifyPoly c) = if c.eval α = false then 1 else 0 := by
  classical
  by_cases htaut : clauseIsTaut c
  · rw [clauseFalsifyPoly_of_isTaut htaut, map_zero]
    obtain ⟨v, ht, hf⟩ := htaut
    have htrue : c.eval α = true := (Clause.eval_eq_true_iff α c).2 <| by
      cases hv : α v
      · exact ⟨(v, false), hf, hv⟩
      · exact ⟨(v, true), ht, hv⟩
    simp [htrue]
  · rw [clauseFalsifyPoly_of_not_isTaut htaut, eval_indicator]
    by_cases hfalse : c.eval α = false
    · have hall : ∀ v ∈ clauseVars c, α v = clauseFalsifyAssign c v := by
        intro v hv
        obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.1 hv
        have hmem : (u, b) ∈ c := List.mem_toFinset.1 hub
        have hne : α u ≠ b := fun heq ↦ by
          have ht : c.eval α = true := (Clause.eval_eq_true_iff α c).2 ⟨(u, b), hmem, heq⟩
          rw [ht] at hfalse; exact Bool.noConfusion hfalse
        cases b with
        | true =>
          have hnf : (u, false) ∉ c := fun hf ↦ htaut ⟨u, hmem, hf⟩
          cases hu : α u <;> simp_all [clauseFalsifyAssign]
        | false =>
          cases hu : α u <;> simp_all [clauseFalsifyAssign]
      simpa [hfalse] using hall
    · have htrue : c.eval α = true := by cases h : c.eval α <;> simp_all
      obtain ⟨⟨v, b⟩, hmem, hα⟩ := (Clause.eval_eq_true_iff α c).1 htrue
      have hnot : ¬ ∀ u ∈ clauseVars c, α u = clauseFalsifyAssign c u := by
        intro hall
        have hv := hall v (Finset.mem_image.2 ⟨(v, b), List.mem_toFinset.2 hmem, rfl⟩)
        cases b with
        | true =>
          have hnf : (v, false) ∉ c := fun hf ↦ htaut ⟨v, hmem, hf⟩
          simp [clauseFalsifyAssign, hnf, hα] at hv
        | false =>
          simp [clauseFalsifyAssign, hmem, hα] at hv
      simp [hfalse, hnot]

@[simp] theorem clauseFalsifyPoly_nil {V : Type*} [DecidableEq V] :
    clauseFalsifyPoly ([] : Clause V) = 1 := by
  apply ext_eval_of_arbitrary
  intro α
  rw [eval_clauseFalsifyPoly, Clause.eval_nil]
  simp

theorem clauseFalsifyPoly_mul_clauseIneqPoly {V : Type*} [DecidableEq V] (c : Clause V) :
    clauseFalsifyPoly c * clauseIneqPoly c = -clauseFalsifyPoly c := by
  apply ext_eval_of_arbitrary
  intro α
  rw [map_mul, map_neg, eval_clauseFalsifyPoly]
  split_ifs with hfalse
  · rw [one_mul, eval_clauseIneqPoly]
    have h0 : (c.toFinset.filter fun l ↦ α l.1 = l.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl heq
      have ht : c.eval α = true :=
        (Clause.eval_eq_true_iff α c).2 ⟨l, List.mem_toFinset.1 hl, heq⟩
      rw [ht] at hfalse
      exact Bool.noConfusion hfalse
    simp [h0]
  · simp

theorem card_clauseVars_le_width {V : Type*} [DecidableEq V] (c : Clause V) :
    (clauseVars c).card ≤ c.width :=
  Finset.card_image_le

/-- **Counterexample to literal multilinear Definition 2.2 on CNF formulas**:
Every unsatisfiable CNF formula `φ` of clause width `≤ w` admits a literal multilinear SOS
refutation of degree `≤ w` and size `≤ 2 * 2^w * φ.length + 1`. -/
theorem literal_multilin_sos_of_unsat_cnf {V : Type*} [DecidableEq V] [Finite V]
    (φ : CNF V) (w : ℕ) (hw : ∀ c ∈ φ, c.width ≤ w) (hunsat : ¬ φ.Satisfiable) :
    ∃ r : LiteralMultilinSosRefutation ∅ (cnfIneqPolys φ),
      r.degree ≤ w ∧ r.size ≤ 2 * 2 ^ w * φ.length + 1 := by
  have hnonneg : ∀ α : V → Bool, 0 ≤ eval α ((φ.map clauseFalsifyPoly).sum - 1) := by
    intro α
    rw [map_sub, map_one, map_list_sum, List.map_map, sub_nonneg]
    have hnot : φ.eval α ≠ true := fun h ↦ hunsat ⟨α, h⟩
    have hfalse : ∃ c ∈ φ, c.eval α = false := by
      by_contra hall
      push Not at hall
      exact hnot ((CNF.eval_eq_true_iff α φ).2 fun c hc ↦ by
        cases h : c.eval α <;> simp_all)
    obtain ⟨c, hcφ, hcf⟩ := hfalse
    have hmem : (1 : ℝ) ∈ φ.map (⇑(eval α) ∘ clauseFalsifyPoly) :=
      List.mem_map.2 ⟨c, hcφ, by simp [eval_clauseFalsifyPoly, hcf]⟩
    refine List.single_le_sum (fun x hx ↦ ?_) 1 hmem
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp_apply, eval_clauseFalsifyPoly]
    split_ifs <;> norm_num
  obtain ⟨q, hq, -⟩ := multilinear_representation_unique
    (fun α : V → Bool ↦ Real.sqrt (eval α ((φ.map clauseFalsifyPoly).sum - 1)))
  have hqsq : q ^ 2 = (φ.map clauseFalsifyPoly).sum - 1 :=
    ext_eval fun α ↦ by rw [map_pow, hq α, Real.sq_sqrt (hnonneg α)]
  have hcf_sq : ∀ c : Clause V, clauseFalsifyPoly c ^ 2 = clauseFalsifyPoly c := fun c ↦
    pow_eq_self_of_eval_zero_or_one (fun α ↦ by
      rw [eval_clauseFalsifyPoly]; split_ifs <;> simp) (by omega)
  have hcf_deg : ∀ c ∈ φ, MultilinPoly.degree (clauseFalsifyPoly c) ≤ w := fun c hc ↦ by
    classical
    unfold clauseFalsifyPoly
    split_ifs
    · simp
    · exact (degree_indicator_le _ _).trans ((card_clauseVars_le_width c).trans (hw c hc))
  have hcf_mc : ∀ c ∈ φ, monomialCount (clauseFalsifyPoly c) ≤ 2 ^ w := fun c hc ↦ by
    classical
    unfold clauseFalsifyPoly
    split_ifs
    · simp
    · exact (monomialCount_indicator_le _ _).trans
        (Nat.pow_le_pow_right (by omega) ((card_clauseVars_le_width c).trans (hw c hc)))
  refine ⟨{
    eqTerms := []
    ineqTerms := φ.map fun c ↦ (clauseFalsifyPoly c, clauseIneqPoly c)
    u0 := (φ.map clauseFalsifyPoly).sum - 1
    eqTerm_mem := by simp
    ineqTerm_mem := fun t ht ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      exact ⟨c, hc, rfl⟩
    ineqTerm_sos := fun t ht ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 ht
      exact ⟨[clauseFalsifyPoly c], by simp [hcf_sq c]⟩
    u0_sos := ⟨[q], by simp [hqsq]⟩
    eq := by
      rw [List.map_nil, List.sum_nil, zero_add, List.map_map]
      have hneg : ∀ L : CNF V,
          (L.map ((fun t : MultilinPoly V × MultilinPoly V ↦ t.1 * t.2) ∘
            fun c ↦ (clauseFalsifyPoly c, clauseIneqPoly c))).sum =
            -(L.map clauseFalsifyPoly).sum := fun L ↦ by
        induction L with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply,
            clauseFalsifyPoly_mul_clauseIneqPoly, ih]
          ring
      rw [hneg φ]
      ring }, ?_, ?_⟩
  · have hfold : (φ.map fun c ↦ (clauseFalsifyPoly c, clauseIneqPoly c)).foldr
        (fun t acc ↦ max (MultilinPoly.degree (t.1 * t.2)) acc) 0 ≤ w := by
      rw [SosDerivation.foldr_max_le_iff]
      intro t ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      rw [clauseFalsifyPoly_mul_clauseIneqPoly, degree_neg]
      exact hcf_deg c hc
    have hsum_deg : MultilinPoly.degree (φ.map clauseFalsifyPoly).sum ≤ w := by
      clear hnonneg q hq hqsq hunsat hw hcf_mc hfold
      induction φ with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons]
        exact (degree_add_le _ _).trans
          (max_le (hcf_deg a List.mem_cons_self)
            (ih fun c hc ↦ hcf_deg c (List.mem_cons_of_mem a hc)))
    simp only [LiteralMultilinSosRefutation.degree, List.foldr_nil]
    exact max_le (max_le (Nat.zero_le _) hfold)
      ((degree_sub_le _ _).trans (max_le hsum_deg (by simp)))
  · have hsum_mc : monomialCount (φ.map clauseFalsifyPoly).sum ≤ 2 ^ w * φ.length := by
      clear hnonneg q hq hqsq hunsat hw hcf_deg
      induction φ with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        exact (monomialCount_add_le _ _).trans
          (by have := ih fun c hc ↦ hcf_mc c (List.mem_cons_of_mem a hc)
              have := hcf_mc a List.mem_cons_self; omega)
    have hineq_mc : ((φ.map fun c ↦ (clauseFalsifyPoly c, clauseIneqPoly c)).map
        fun t ↦ (t.1 * t.2).monomialCount).sum ≤ 2 ^ w * φ.length := by
      clear hnonneg q hq hqsq hunsat hw hcf_deg hsum_mc
      induction φ with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, clauseFalsifyPoly_mul_clauseIneqPoly,
          monomialCount_neg, List.length_cons, Nat.mul_succ]
        have := ih fun c hc ↦ hcf_mc c (List.mem_cons_of_mem a hc)
        have := hcf_mc a List.mem_cons_self
        omega
    have h1 : monomialCount (1 : MultilinPoly V) ≤ 1 := by
      rw [one_eq_monomial]; exact monomialCount_monomial_le ∅ 1
    have hu0_mc : monomialCount ((φ.map clauseFalsifyPoly).sum - 1) ≤ 2 ^ w * φ.length + 1 :=
      (monomialCount_sub_le _ _).trans (Nat.add_le_add hsum_mc h1)
    simp only [LiteralMultilinSosRefutation.size, List.map_nil, List.sum_nil, zero_add]
    linarith

end Papers.arxiv_1504_01656
