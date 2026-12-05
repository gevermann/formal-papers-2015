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

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_1504_01656.Resolution
public import Papers.arxiv_1504_01656.SosProof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique CNF Formulas and Block Polynomial Encodings

This module formalizes the `k`-clique CNF encoding (Definition 3.1, `def:cliqueformula`), its
brute-force resolution upper bound (Proposition 3.2, `stm:cliqueupperbound`), and the `k`-partite
block polynomial encoding (Definition 3.3, `def:blockformula`) from Section 3 of Massimo Lauria
and Jakob Nordström, *Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`).

## Main definitions

* `Papers.arxiv_1504_01656.CliqueVar`, `cliqueDom`, `cliqueFormula`: the `k`-clique CNF formula
  encoding `G` on `N` vertices (Definition 3.1, `def:cliqueformula`).
* `Papers.arxiv_1504_01656.blockEqPoly`, `blockEqs`, `blockIneqs`, `blockDom`: the polynomial
  encoding of `k`-clique on `k`-partite graphs (Definition 3.3, `def:blockformula`).

## Main results

* `Papers.arxiv_1504_01656.clique_resolution_upper_bound`: brute-force resolution refutation of
  `cliqueFormula k N G` in size `≤ 16 * N ^ k + 11` and width `k + 1` (Proposition 3.2,
  `stm:cliqueupperbound`).
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Helper Combinators for `SosDerivation` -/

namespace SosDerivation

variable {V W D : Type*} [DecidableEq V] {E I E' I' : Set (MultilinPoly V)}

/-- Transport an SOS derivation along an equality of target polynomials. -/
noncomputable def cast {p q : MultilinPoly V} (r : SosDerivation E I p) (h : p = q) :
    SosDerivation E I q := h ▸ r

theorem degree_cast {p q : MultilinPoly V} (r : SosDerivation E I p) (h : p = q) :
    (r.cast h).degree = r.degree := by
  subst h; rfl

theorem domDegree_cast [DecidableEq D] (dom : V → Option D) {p q : MultilinPoly V}
    (r : SosDerivation E I p) (h : p = q) :
    (r.cast h).domDegree dom = r.domDegree dom := by
  subst h; rfl

/-- The trivial zero derivation `0 ≥ 0`. -/
noncomputable def zero (E I : Set (MultilinPoly V)) : SosDerivation E I 0 where
  eqTerms := []
  summands := []
  eqTerm_mem := by simp
  weight_nonneg := by simp
  ineq_mem := by simp
  eq := by simp

theorem degree_zero (E I : Set (MultilinPoly V)) : (zero E I).degree = 0 :=
  Nat.eq_zero_of_le_zero ((degree_le_iff _ 0).2 ⟨by simp [zero], by simp [zero]⟩)

theorem domDegree_zero [DecidableEq D] (dom : V → Option D) (E I : Set (MultilinPoly V)) :
    (zero E I).domDegree dom = 0 :=
  Nat.eq_zero_of_le_zero ((domDegree_le_iff dom _ 0).2 ⟨by simp [zero], by simp [zero]⟩)

/-- Sum of two SOS derivations. -/
noncomputable def add {p q : MultilinPoly V}
    (r₁ : SosDerivation E I p) (r₂ : SosDerivation E I q) : SosDerivation E I (p + q) where
  eqTerms := r₁.eqTerms ++ r₂.eqTerms
  summands := r₁.summands ++ r₂.summands
  eqTerm_mem := fun t ht ↦ by
    rcases List.mem_append.1 ht with h | h
    · exact r₁.eqTerm_mem t h
    · exact r₂.eqTerm_mem t h
  weight_nonneg := fun s hs ↦ by
    rcases List.mem_append.1 hs with h | h
    · exact r₁.weight_nonneg s h
    · exact r₂.weight_nonneg s h
  ineq_mem := fun s hs h hh ↦ by
    rcases List.mem_append.1 hs with h' | h'
    · exact r₁.ineq_mem s h' h hh
    · exact r₂.ineq_mem s h' h hh
  eq := by
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    calc (r₁.eqTerms.map fun t ↦ t.1 * t.2).sum + (r₂.eqTerms.map fun t ↦ t.1 * t.2).sum +
          ((r₁.summands.map SosSummand.toPoly).sum + (r₂.summands.map SosSummand.toPoly).sum)
        = ((r₁.eqTerms.map fun t ↦ t.1 * t.2).sum + (r₁.summands.map SosSummand.toPoly).sum) +
          ((r₂.eqTerms.map fun t ↦ t.1 * t.2).sum + (r₂.summands.map SosSummand.toPoly).sum) := by
          abel
      _ = p + q := by rw [r₁.eq, r₂.eq]

theorem degree_add_le {p q : MultilinPoly V}
    (r₁ : SosDerivation E I p) (r₂ : SosDerivation E I q) {d : ℕ}
    (h₁ : r₁.degree ≤ d) (h₂ : r₂.degree ≤ d) :
    (r₁.add r₂).degree ≤ d := by
  rw [degree_le_iff] at h₁ h₂ ⊢
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rcases List.mem_append.1 ht with h | h
    · exact h₁.1 t h
    · exact h₂.1 t h
  · rcases List.mem_append.1 hs with h | h
    · exact h₁.2 s h
    · exact h₂.2 s h

theorem domDegree_add_le [DecidableEq D] (dom : V → Option D) {p q : MultilinPoly V}
    (r₁ : SosDerivation E I p) (r₂ : SosDerivation E I q) {d : ℕ}
    (h₁ : r₁.domDegree dom ≤ d) (h₂ : r₂.domDegree dom ≤ d) :
    (r₁.add r₂).domDegree dom ≤ d := by
  rw [domDegree_le_iff] at h₁ h₂ ⊢
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · rcases List.mem_append.1 ht with h | h
    · exact h₁.1 t h
    · exact h₂.1 t h
  · rcases List.mem_append.1 hs with h | h
    · exact h₁.2 s h
    · exact h₂.2 s h

/-- Monotonicity of SOS derivations under enlarging the equation/inequality sets. -/
noncomputable def mono {p : MultilinPoly V} (r : SosDerivation E I p)
    (hE : E ⊆ E') (hI : I ⊆ I') : SosDerivation E' I' p where
  eqTerms := r.eqTerms
  summands := r.summands
  eqTerm_mem := fun t ht ↦ hE (r.eqTerm_mem t ht)
  weight_nonneg := r.weight_nonneg
  ineq_mem := fun s hs h hh ↦ hI (r.ineq_mem s hs h hh)
  eq := r.eq

theorem degree_mono_le {p : MultilinPoly V} (r : SosDerivation E I p)
    (hE : E ⊆ E') (hI : I ⊆ I') : (r.mono hE hI).degree ≤ r.degree :=
  (degree_le_iff (r.mono hE hI) r.degree).2 ((degree_le_iff r r.degree).1 le_rfl)

theorem domDegree_mono_le [DecidableEq D] (dom : V → Option D) {p : MultilinPoly V}
    (r : SosDerivation E I p) (hE : E ⊆ E') (hI : I ⊆ I') :
    (r.mono hE hI).domDegree dom ≤ r.domDegree dom :=
  (domDegree_le_iff dom (r.mono hE hI) (r.domDegree dom)).2
    ((domDegree_le_iff dom r (r.domDegree dom)).1 le_rfl)

/-- Single equation-term derivation `g * f ≥ 0` for `f ∈ E`. -/
noncomputable def ofEqTerm (g f : MultilinPoly V) (hf : f ∈ E) :
    SosDerivation E I (g * f) where
  eqTerms := [(g, f)]
  summands := []
  eqTerm_mem := fun t ht ↦ by simp only [List.mem_singleton] at ht; subst ht; exact hf
  weight_nonneg := by simp
  ineq_mem := by simp
  eq := by simp

theorem degree_ofEqTerm_le (g f : MultilinPoly V) (hf : f ∈ E) {d : ℕ}
    (hd : MultilinPoly.degree (g * f) ≤ d) :
    (ofEqTerm (I := I) g f hf).degree ≤ d := by
  rw [degree_le_iff]
  exact ⟨fun t ht ↦ by simp only [ofEqTerm, List.mem_singleton] at ht; subst ht; exact hd,
    by simp [ofEqTerm]⟩

theorem domDegree_ofEqTerm_le [DecidableEq D] (dom : V → Option D) (g f : MultilinPoly V)
    (hf : f ∈ E) {d : ℕ} (hd : MultilinPoly.domDegree dom (g * f) ≤ d) :
    (ofEqTerm (I := I) g f hf).domDegree dom ≤ d := by
  rw [domDegree_le_iff]
  exact ⟨fun t ht ↦ by simp only [ofEqTerm, List.mem_singleton] at ht; subst ht; exact hd,
    by simp [ofEqTerm]⟩

/-- Single summand derivation `s.toPoly ≥ 0`. -/
noncomputable def ofSummand (s : SosSummand V) (hw : 0 ≤ s.weight)
    (hi : ∀ h, s.ineq = some h → h ∈ I) : SosDerivation E I s.toPoly where
  eqTerms := []
  summands := [s]
  eqTerm_mem := by simp
  weight_nonneg := fun s' hs' ↦ by simp only [List.mem_singleton] at hs'; subst hs'; exact hw
  ineq_mem := fun s' hs' h hh ↦ by simp only [List.mem_singleton] at hs'; subst hs'; exact hi h hh
  eq := by simp

theorem degree_ofSummand_le (s : SosSummand V) (hw : 0 ≤ s.weight)
    (hi : ∀ h, s.ineq = some h → h ∈ I) {d : ℕ} (hd : s.degree ≤ d) :
    (ofSummand (E := E) s hw hi).degree ≤ d := by
  rw [degree_le_iff]
  exact ⟨by simp [ofSummand],
    fun s' hs' ↦ by simp only [ofSummand, List.mem_singleton] at hs'; subst hs'; exact hd⟩

theorem domDegree_ofSummand_le [DecidableEq D] (dom : V → Option D) (s : SosSummand V)
    (hw : 0 ≤ s.weight) (hi : ∀ h, s.ineq = some h → h ∈ I) {d : ℕ}
    (hd : s.domDegree dom ≤ d) :
    (ofSummand (E := E) s hw hi).domDegree dom ≤ d := by
  rw [domDegree_le_iff]
  exact ⟨by simp [ofSummand],
    fun s' hs' ↦ by simp only [ofSummand, List.mem_singleton] at hs'; subst hs'; exact hd⟩

/-- Existence of a degree-`≤ d` derivation of a list sum from derivations of its elements. -/
theorem exists_list_sum_degree {ι : Type*} (L : List ι) (f : ι → MultilinPoly V) (d : ℕ)
    (h : ∀ x ∈ L, ∃ r : SosDerivation E I (f x), r.degree ≤ d) :
    ∃ r : SosDerivation E I (L.map f).sum, r.degree ≤ d := by
  induction L with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact ⟨zero E I, by rw [degree_zero]; exact Nat.zero_le d⟩
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨r₁, hr₁⟩ := h a List.mem_cons_self
    obtain ⟨r₂, hr₂⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    exact ⟨r₁.add r₂, degree_add_le r₁ r₂ hr₁ hr₂⟩

/-- Existence of a domain-degree-`≤ d` derivation of a list sum from derivations of its elements. -/
theorem exists_list_sum_domDegree [DecidableEq D] (dom : V → Option D) {ι : Type*} (L : List ι)
    (f : ι → MultilinPoly V) (d : ℕ)
    (h : ∀ x ∈ L, ∃ r : SosDerivation E I (f x), r.domDegree dom ≤ d) :
    ∃ r : SosDerivation E I (L.map f).sum, r.domDegree dom ≤ d := by
  induction L with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact ⟨zero E I, by rw [domDegree_zero]; exact Nat.zero_le d⟩
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨r₁, hr₁⟩ := h a List.mem_cons_self
    obtain ⟨r₂, hr₂⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    exact ⟨r₁.add r₂, domDegree_add_le dom r₁ r₂ hr₁ hr₂⟩

/-- Existence of a degree-`≤ d` derivation of a finset sum from derivations of its terms. -/
theorem exists_finset_sum_degree {ι : Type*} (s : Finset ι) (f : ι → MultilinPoly V) (d : ℕ)
    (h : ∀ x ∈ s, ∃ r : SosDerivation E I (f x), r.degree ≤ d) :
    ∃ r : SosDerivation E I (∑ x ∈ s, f x), r.degree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨zero E I, by rw [degree_zero]; exact Nat.zero_le d⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨r₁, hr₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨r₂, hr₂⟩ := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    exact ⟨r₁.add r₂, degree_add_le r₁ r₂ hr₁ hr₂⟩

/-- Existence of a domain-degree-`≤ d` derivation of a finset sum from derivations of its terms. -/
theorem exists_finset_sum_domDegree [DecidableEq D] (dom : V → Option D) {ι : Type*}
    (s : Finset ι) (f : ι → MultilinPoly V) (d : ℕ)
    (h : ∀ x ∈ s, ∃ r : SosDerivation E I (f x), r.domDegree dom ≤ d) :
    ∃ r : SosDerivation E I (∑ x ∈ s, f x), r.domDegree dom ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨zero E I, by rw [domDegree_zero]; exact Nat.zero_le d⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨r₁, hr₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨r₂, hr₂⟩ := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    exact ⟨r₁.add r₂, domDegree_add_le dom r₁ r₂ hr₁ hr₂⟩

/-- Relabeling an SOS refutation along a variable equivalence preserves domain-degree. -/
theorem relabel_equiv_domDegree [DecidableEq W] [DecidableEq D] (e : V ≃ W)
    (domV : V → Option D) (domW : W → Option D) (hdom : ∀ v, domW (e v) = domV v)
    {EV IV : Set (MultilinPoly V)} {EW IW : Set (MultilinPoly W)}
    (hE : ∀ f ∈ EV, relabel e f ∈ EW) (hI : ∀ h ∈ IV, relabel e h ∈ IW)
    {d : ℕ} (hr : SosRefutableInDomDegree domV EV IV d) :
    SosRefutableInDomDegree domW EW IW d := by
  obtain ⟨r, hr_deg⟩ := hr
  rw [domDegree_le_iff] at hr_deg
  have hdom_img : ∀ s : Finset V, domIndices domW (s.image e) = domIndices domV s := fun s ↦ by
    ext x
    simp only [mem_domIndices, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, hw⟩
      exact ⟨v, hv, (hdom v).symm.trans hw⟩
    · rintro ⟨v, hv, hxv⟩
      exact ⟨e v, ⟨v, hv, rfl⟩, (hdom v).trans hxv⟩
  have hrel_deg : ∀ p : MultilinPoly V,
      MultilinPoly.domDegree domW (relabel e p) ≤ MultilinPoly.domDegree domV p := fun p ↦ by
    conv_lhs => rw [as_sum p, map_sum]
    refine domDegree_sum_le domW _ _ fun m hm ↦ ?_
    rw [relabel_monomial]
    refine (domDegree_monomial_le domW _ _).trans ?_
    rw [hdom_img]
    exact le_domDegree_of_mem_support domV hm
  have hrel_ind : ∀ (s : Finset V) (β : V → Bool),
      relabel e (indicator s β) = indicator (s.image e) (fun w ↦ β (e.symm w)) := fun s β ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha' : e a ∉ s.image e := fun h ↦ by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.1 h
        exact ha (e.injective hveq ▸ hv)
      rw [indicator_insert ha, map_mul, Finset.image_insert, indicator_insert ha', ih]
      congr 1
      cases hβ : β a <;> simp [litPoly_true, litPoly_false, hβ]
  let r' : SosRefutation EW IW :=
    { eqTerms := r.eqTerms.map fun t ↦ (relabel e t.1, relabel e t.2)
      summands := r.summands.map fun s ↦
        ⟨s.weight, relabel e s.q, s.boxDom.image e, fun w ↦ s.boxAssign (e.symm w),
          s.ineq.map (relabel e)⟩
      eqTerm_mem := fun t ht ↦ by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
        exact hE t₀.2 (r.eqTerm_mem t₀ ht₀)
      weight_nonneg := fun s hs ↦ by
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
        exact r.weight_nonneg s₀ hs₀
      ineq_mem := fun s hs h hh ↦ by
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
        cases hineq : s₀.ineq with
        | none => simp [hineq] at hh
        | some h₀ =>
          simp only [hineq, Option.map_some, Option.some.injEq] at hh
          subst hh
          exact hI h₀ (r.ineq_mem s₀ hs₀ h₀ hineq)
      eq := by
        have h := congrArg (relabel e) r.eq
        rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg, map_one] at h
        rw [← h, List.map_map, List.map_map]
        congr 1
        · congr 1
          refine List.map_congr_left fun t _ ↦ ?_
          simp only [Function.comp_apply, map_mul]
        · congr 1
          refine List.map_congr_left fun s _ ↦ ?_
          simp only [Function.comp_apply, SosSummand.toPoly_eq,
            map_smul, map_mul, map_pow, hrel_ind]
          cases s.ineq <;> simp }
  refine ⟨r', (domDegree_le_iff domW r' d).2 ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
    rw [← map_mul]
    exact (hrel_deg _).trans (hr_deg.1 t₀ ht₀)
  · intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
    rw [SosSummand.domDegree_mk, hdom_img]
    have hq := hrel_deg s₀.q
    have hineq : ((s₀.ineq.map (relabel e)).map (MultilinPoly.domDegree domW)).getD 0 ≤
        (s₀.ineq.map (MultilinPoly.domDegree domV)).getD 0 := by
      cases s₀.ineq with
      | none => simp
      | some h₀ => simpa using hrel_deg h₀
    have hsd := hr_deg.2 s₀ hs₀
    rw [SosSummand.domDegree_eq] at hsd
    omega

end SosDerivation

/-! ### Definition 3.1: The `k`-Clique CNF Formula -/

/-- Variables of the `k`-clique CNF formula `Clique(k, G)` over a graph on `N` vertices
(Definition 3.1, `def:cliqueformula`):
* `x i v`: vertex `v` is chosen as the `i`-th vertex of the clique;
* `z i j`: extension variable for the 3-CNF encoding of `⋁_{v} x_{i, v}`. -/
inductive CliqueVar (k N : ℕ) : Type where
  | x (i : Fin k) (v : Fin N)
  | z (i : Fin k) (j : Fin (N + 1))
  deriving DecidableEq

/-- Equivalence between `CliqueVar k N` and `(Fin k × Fin N) ⊕ (Fin k × Fin (N + 1))`. -/
@[expose] def CliqueVar.equivSum (k N : ℕ) :
    CliqueVar k N ≃ (Fin k × Fin N) ⊕ (Fin k × Fin (N + 1)) where
  toFun
    | .x i v => Sum.inl (i, v)
    | .z i j => Sum.inr (i, j)
  invFun
    | Sum.inl (i, v) => .x i v
    | Sum.inr (i, j) => .z i j
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance CliqueVar.instFintype (k N : ℕ) : Fintype (CliqueVar k N) :=
  Fintype.ofEquiv _ (CliqueVar.equivSum k N).symm

theorem CliqueVar.card_eq (k N : ℕ) : Fintype.card (CliqueVar k N) = k * (2 * N + 1) := by
  rw [Fintype.card_congr (CliqueVar.equivSum k N), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- The domain index `i ∈ Fin k` mentioned by a variable of `Clique(k, G)`. -/
@[expose] def cliqueDom {k N : ℕ} : CliqueVar k N → Option (Fin k)
  | .x i _ => some i
  | .z i _ => some i

@[simp] theorem cliqueDom_x {k N : ℕ} (i : Fin k) (v : Fin N) :
    cliqueDom (CliqueVar.x i v) = some i := rfl

@[simp] theorem cliqueDom_z {k N : ℕ} (i : Fin k) (j : Fin (N + 1)) :
    cliqueDom (CliqueVar.z i j) = some i := rfl

/-- Non-edge clauses `(3.1a)`: `¬x_{i, u} ∨ ¬x_{i', v}` for `i ≠ i'` and `¬ G.Adj u v`. -/
@[expose] def cliqueEdgeClauses (k N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    CNF (CliqueVar k N) :=
  (List.finRange k).flatMap fun i ↦
    (List.finRange k).flatMap fun i' ↦
      if i ≠ i' then
        (List.finRange N).flatMap fun u ↦
          (List.finRange N).flatMap fun v ↦
            if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]]
            else []
      else []

/-- Functional clauses `(3.1b)`: `¬x_{i, u} ∨ ¬x_{i, v}` for `u ≠ v`. -/
@[expose] def cliqueFuncClauses (k N : ℕ) : CNF (CliqueVar k N) :=
  (List.finRange k).flatMap fun i ↦
    (List.finRange N).flatMap fun u ↦
      (List.finRange N).flatMap fun v ↦
        if u ≠ v then [[(CliqueVar.x i u, false), (CliqueVar.x i v, false)]] else []

/-- Initial extension clauses `(3.1c)`: `z_{i, 0}` for `i ∈ Fin k`. -/
@[expose] def cliqueZ0Clauses (k N : ℕ) : CNF (CliqueVar k N) :=
  (List.finRange k).map fun i ↦ [(CliqueVar.z i 0, true)]

/-- Extension step clauses `(3.1d)`: `¬z_{i, j} ∨ x_{i, j} ∨ z_{i, j + 1}`. -/
@[expose] def cliqueStepClauses (k N : ℕ) : CNF (CliqueVar k N) :=
  (List.finRange k).flatMap fun i ↦
    (List.finRange N).map fun j ↦
      [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true), (CliqueVar.z i j.succ, true)]

/-- Final extension clauses `(3.1e)`: `¬z_{i, N}` for `i ∈ Fin k`. -/
@[expose] def cliqueZLastClauses (k N : ℕ) : CNF (CliqueVar k N) :=
  (List.finRange k).map fun i ↦ [(CliqueVar.z i (Fin.last N), false)]

/-- **Definition 3.1 (`def:cliqueformula`)**: The `k`-clique 3-CNF formula `Clique(k, G)` over a
graph `G : SimpleGraph (Fin N)` with vertex enumeration `0, ..., N - 1`. -/
@[expose] def cliqueFormula (k N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    CNF (CliqueVar k N) :=
  cliqueEdgeClauses k N G ++ cliqueFuncClauses k N ++
    cliqueZ0Clauses k N ++ cliqueStepClauses k N ++ cliqueZLastClauses k N

theorem mem_cliqueEdgeClauses_iff {k N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {c : Clause (CliqueVar k N)} :
    c ∈ cliqueEdgeClauses k N G ↔
      ∃ (i i' : Fin k) (u v : Fin N), i ≠ i' ∧ ¬ G.Adj u v ∧
        c = [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)] := by
  unfold cliqueEdgeClauses
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, i', h⟩
    by_cases hii' : i = i'
    · simp [hii'] at h
    · simp only [ne_eq, hii', not_false_eq_true, ↓reduceIte, List.mem_flatMap,
        List.mem_finRange, true_and] at h
      obtain ⟨u, v, huv⟩ := h
      by_cases hadj : G.Adj u v
      · simp [hadj] at huv
      · simp only [hadj, not_false_eq_true, ↓reduceIte, List.mem_singleton] at huv
        exact ⟨i, i', u, v, hii', hadj, huv⟩
  · rintro ⟨i, i', u, v, hii', hadj, rfl⟩
    refine ⟨i, i', ?_⟩
    simp only [ne_eq, hii', not_false_eq_true, ↓reduceIte, List.mem_flatMap,
      List.mem_finRange, true_and]
    exact ⟨u, v, by simp [hadj]⟩

theorem mem_cliqueFuncClauses_iff {k N : ℕ} {c : Clause (CliqueVar k N)} :
    c ∈ cliqueFuncClauses k N ↔
      ∃ (i : Fin k) (u v : Fin N), u ≠ v ∧
        c = [(CliqueVar.x i u, false), (CliqueVar.x i v, false)] := by
  unfold cliqueFuncClauses
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, u, v, h⟩
    by_cases huv : u = v
    · simp [huv] at h
    · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte, List.mem_singleton] at h
      exact ⟨i, u, v, huv, h⟩
  · rintro ⟨i, u, v, huv, rfl⟩
    exact ⟨i, u, v, by simp [huv]⟩

theorem mem_cliqueFormula_edge {k N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {i i' : Fin k} {u v : Fin N} (hii' : i ≠ i') (hadj : ¬ G.Adj u v) :
    [(CliqueVar.x i u, false), (CliqueVar.x i' v, false)] ∈ cliqueFormula k N G := by
  unfold cliqueFormula
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (mem_cliqueEdgeClauses_iff.2
    ⟨i, i', u, v, hii', hadj, rfl⟩))))

theorem mem_cliqueFormula_z0 {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin k) : [(CliqueVar.z i 0, true)] ∈ cliqueFormula k N G := by
  unfold cliqueFormula cliqueZ0Clauses
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_cliqueFormula_step {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin k) (j : Fin N) :
    [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
      (CliqueVar.z i j.succ, true)] ∈ cliqueFormula k N G := by
  unfold cliqueFormula cliqueStepClauses
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem mem_cliqueFormula_zLast {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin k) : [(CliqueVar.z i (Fin.last N), false)] ∈ cliqueFormula k N G := by
  unfold cliqueFormula cliqueZLastClauses
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr ⟨i, rfl⟩

theorem mem_cliqueFormula_func {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i : Fin k} {u v : Fin N} (huv : u ≠ v) :
    [(CliqueVar.x i u, false), (CliqueVar.x i v, false)] ∈ cliqueFormula k N G := by
  unfold cliqueFormula
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (mem_cliqueFuncClauses_iff.2 ⟨i, u, v, huv, rfl⟩))))

/-- Characterization of clause membership in `cliqueFormula k N G`. -/
theorem mem_cliqueFormula_iff {k N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {c : Clause (CliqueVar k N)} :
    c ∈ cliqueFormula k N G ↔
      c ∈ cliqueEdgeClauses k N G ∨
      c ∈ cliqueFuncClauses k N ∨
      (∃ i : Fin k, c = [(CliqueVar.z i 0, true)]) ∨
      (∃ (i : Fin k) (j : Fin N),
        c = [(CliqueVar.z i j.castSucc, false), (CliqueVar.x i j, true),
          (CliqueVar.z i j.succ, true)]) ∨
      (∃ i : Fin k, c = [(CliqueVar.z i (Fin.last N), false)]) := by
  unfold cliqueFormula cliqueZ0Clauses cliqueStepClauses cliqueZLastClauses
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and,
    eq_comm, or_assoc]

/-- Every clause of `cliqueFormula k N G` has width at most `3` (it is a 3-CNF). -/
theorem cliqueFormula_width_le_three {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {c : Clause (CliqueVar k N)} (hc : c ∈ cliqueFormula k N G) :
    c.width ≤ 3 := by
  unfold cliqueFormula at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h1 | h2) | h3) | h4) | h5
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, _, _, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h3
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, h4'⟩ := List.mem_flatMap.1 h4
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h4'
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h5
    exact (List.toFinset_card_le _).trans (by simp)

/-- Every clause of `cliqueFormula k N G` mentions at most `2` domain indices in `Fin k`. -/
theorem cliqueFormula_domWidth_le_two {k N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {c : Clause (CliqueVar k N)} (hc : c ∈ cliqueFormula k N G) :
    (domIndices cliqueDom (c.map Prod.fst).toFinset).card ≤ 2 := by
  unfold cliqueFormula at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h1 | h2) | h3) | h4) | h5
  · obtain ⟨i, i', u, v, _, _, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    have hsub : domIndices cliqueDom ([(CliqueVar.x i u, false),
        (CliqueVar.x i' v, false)].map Prod.fst).toFinset ⊆ {i, i'} := by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := (mem_domIndices cliqueDom _ x).1 hx
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl <;> simp [cliqueDom] at hwx <;> simp [hwx]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · obtain ⟨i, u, v, _, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    have hsub : domIndices cliqueDom ([(CliqueVar.x i u, false),
        (CliqueVar.x i v, false)].map Prod.fst).toFinset ⊆ {i} := by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := (mem_domIndices cliqueDom _ x).1 hx
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl <;> simp [cliqueDom] at hwx <;> simp [hwx]
    exact (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h3
    have hsub : domIndices cliqueDom
        (([(CliqueVar.z i (0 : Fin (N + 1)), true)] :
          Clause (CliqueVar k N)).map Prod.fst).toFinset ⊆ {i} := by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := (mem_domIndices cliqueDom _ x).1 hx
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      subst hw; simp [cliqueDom] at hwx; simp [hwx]
    exact (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨i, _, h4'⟩ := List.mem_flatMap.1 h4
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h4'
    have hsub : domIndices cliqueDom ([(CliqueVar.z i j.castSucc, false),
        (CliqueVar.x i j, true), (CliqueVar.z i j.succ, true)].map Prod.fst).toFinset ⊆ {i} := by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := (mem_domIndices cliqueDom _ x).1 hx
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp [cliqueDom] at hwx <;> simp [hwx]
    exact (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h5
    have hsub : domIndices cliqueDom
        ([(CliqueVar.z i (Fin.last N), false)].map Prod.fst).toFinset ⊆ {i} := by
      intro x hx
      obtain ⟨w, hw, hwx⟩ := (mem_domIndices cliqueDom _ x).1 hx
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      subst hw; simp [cliqueDom] at hwx; simp [hwx]
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Number of ordered non-adjacent pairs `(u, v)` in a graph `G : SimpleGraph (Fin N)`. -/
@[expose] def nonAdjPairCount {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N ↦ ¬ G.Adj p.1 p.2).card

theorem nonAdjPairCount_eq_card {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    nonAdjPairCount G = (Finset.univ.filter fun p : Fin N × Fin N ↦ ¬ G.Adj p.1 p.2).card := by
  rfl

private theorem length_cliqueEdgeClauses (k N : ℕ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    (cliqueEdgeClauses k N G).length ≤ k * k * nonAdjPairCount G := by
  have hpair : ∀ (i i' : Fin k),
      ((List.finRange N).flatMap fun u ↦
        (List.finRange N).flatMap fun v ↦
          if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]]
          else []).length = nonAdjPairCount G := fun i i' ↦ by
    rw [List.length_flatMap]
    have hsum : ((List.finRange N).map fun u ↦
        ((List.finRange N).flatMap fun v ↦
          if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]]
          else []).length).sum =
        ∑ u : Fin N, ∑ v : Fin N, if ¬ G.Adj u v then 1 else 0 := by
      rw [Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun u _ ↦ ?_
      rw [List.length_flatMap, Fin.sum_univ_def]
      congr 1
      refine List.map_congr_left fun v _ ↦ ?_
      by_cases h : G.Adj u v <;> simp [h]
    rw [hsum, ← Fintype.sum_prod_type', Finset.sum_boole, Nat.cast_id]
    rfl
  unfold cliqueEdgeClauses
  rw [List.length_flatMap]
  have hsum_le : ∀ (L : List (Fin k)),
      (L.map fun i ↦ ((List.finRange k).flatMap fun i' ↦
        if i ≠ i' then
          (List.finRange N).flatMap fun u ↦
            (List.finRange N).flatMap fun v ↦
              if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]]
              else []
        else []).length).sum ≤ L.length * (k * nonAdjPairCount G) := fun L ↦ by
    induction L with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 : ((List.finRange k).flatMap fun i' ↦
          if i ≠ i' then
            (List.finRange N).flatMap fun u ↦
              (List.finRange N).flatMap fun v ↦
                if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]]
                else []
          else []).length ≤ k * nonAdjPairCount G := by
        rw [List.length_flatMap]
        have h2 : ∀ (M : List (Fin k)),
            (M.map fun i' ↦ (if i ≠ i' then
              (List.finRange N).flatMap fun u ↦
                (List.finRange N).flatMap fun v ↦
                  if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x i' v, false)]]
                  else []
            else []).length).sum ≤ M.length * nonAdjPairCount G := fun M ↦ by
          induction M with
          | nil => simp
          | cons j m ihm =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have hhead : (if i ≠ j then
                (List.finRange N).flatMap fun u ↦
                  (List.finRange N).flatMap fun v ↦
                    if ¬ G.Adj u v then [[(CliqueVar.x i u, false), (CliqueVar.x j v, false)]]
                    else []
              else []).length ≤ nonAdjPairCount G := by
              by_cases hij : i = j
              · simp [hij]
              · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, hpair i j, le_refl]
            omega
        simpa using h2 (List.finRange k)
      omega
  simpa [mul_assoc] using hsum_le (List.finRange k)

/-- Clause-count upper bound for `cliqueFormula k N G`. -/
theorem cliqueFormula_length_le (k N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (cliqueFormula k N G).length ≤
      k * k * nonAdjPairCount G + k * N * N + k * (N + 2) := by
  have hfunc : (cliqueFuncClauses k N).length ≤ k * N * N := by
    unfold cliqueFuncClauses
    rw [List.length_flatMap]
    have h1 : ∀ (L : List (Fin k)),
        (L.map fun i ↦ ((List.finRange N).flatMap fun u ↦
          (List.finRange N).flatMap fun v ↦
            if u ≠ v then [[(CliqueVar.x i u, false), (CliqueVar.x i v, false)]]
            else []).length).sum ≤ L.length * (N * N) := fun L ↦ by
      induction L with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h2 : ∀ (M : List (Fin N)),
            (M.map fun u ↦ ((List.finRange N).flatMap fun v ↦
              if u ≠ v then [[(CliqueVar.x i u, false), (CliqueVar.x i v, false)]]
              else []).length).sum ≤ M.length * N := fun M ↦ by
          induction M with
          | nil => simp
          | cons u m ihm =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h3 : ∀ (R : List (Fin N)),
                (R.map fun v ↦ (if u ≠ v then
                  [[(CliqueVar.x i u, false), (CliqueVar.x i v, false)]] else []).length).sum ≤
                  R.length := fun R ↦ by
              induction R with
              | nil => simp
              | cons v r ihr =>
                rw [List.map_cons, List.sum_cons, List.length_cons]
                have hhead : (if u ≠ v then
                    [[(CliqueVar.x i u, false), (CliqueVar.x i v, false)]] else []).length ≤ 1 := by
                  by_cases huv : u = v <;> simp [huv]
                omega
            have h3' := h3 (List.finRange N)
            rw [List.length_flatMap]
            simp only [List.length_finRange] at h3'
            omega
        have h2' := h2 (List.finRange N)
        rw [List.length_flatMap]
        simp only [List.length_finRange] at h2'
        omega
    simpa [mul_assoc] using h1 (List.finRange k)
  have hz0 : (cliqueZ0Clauses k N).length = k := by simp [cliqueZ0Clauses]
  have hstep : (cliqueStepClauses k N).length = k * N := by
    simp [cliqueStepClauses, List.length_flatMap]
  have hzL : (cliqueZLastClauses k N).length = k := by simp [cliqueZLastClauses]
  have hedge := length_cliqueEdgeClauses k N G
  unfold cliqueFormula
  simp only [List.length_append, hz0, hstep, hzL]
  linarith

/-! ### Proposition 3.2: Brute-Force Resolution Upper Bound for `Clique(k, G)` -/

/-- Characterizing `G.CliqueFree k` via vertex tuples `Fin k → Fin N`. -/
theorem cliqueFree_iff_forall_tuple {k N : ℕ} (G : SimpleGraph (Fin N)) :
    G.CliqueFree k ↔ ∀ t : Fin k → Fin N, ∃ i j : Fin k, i ≠ j ∧ ¬ G.Adj (t i) (t j) := by
  constructor
  · intro hcf t
    by_contra hall
    push Not at hall
    have hinj : Function.Injective t := by
      intro i j hij
      by_contra hne
      have hadj := hall i j hne
      rw [hij] at hadj
      exact G.loopless.irrefl (t j) hadj
    have hcard : (Finset.univ.image t).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine hcf (Finset.univ.image t) ⟨?_, hcard⟩
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
    exact hall i j (fun hij ↦ huv (hij ▸ rfl))
  · intro h s ⟨hclique, hcard⟩
    let e : Fin k ≃ ↥s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    obtain ⟨i, j, hij, hnot⟩ := h (fun r ↦ (e r).1)
    have hne : (e i).1 ≠ (e j).1 := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact hnot (hclique (e i).2 (e j).2 hne)

/-- **Proposition 3.2 (`stm:cliqueupperbound`)**: If `G : SimpleGraph (Fin N)` has no `k`-clique
(`k ≥ 1`), then `cliqueFormula k N G` has a resolution refutation of width at most `k + 1` and
size at most `16 * N ^ k + 11` (which is `O(N ^ k)`). -/
theorem clique_resolution_upper_bound {k N : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hcf : G.CliqueFree k) :
    ResRefutableInSizeWidth (cliqueFormula k N G) (16 * N ^ k + 11) (k + 1) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  cases N with
  | zero =>
    let c1 : Clause (CliqueVar k 0) := [(CliqueVar.z i₀ 0, true)]
    let c2 : Clause (CliqueVar k 0) := [(CliqueVar.z i₀ 0, false)]
    have hres : Clause.resolvent c1 c2 (CliqueVar.z i₀ 0) = [] := by
      simp [Clause.resolvent, c1, c2]
    have hbase : ResProof (cliqueFormula k 0 G) [c2, c1] := by
      refine ResProof.mem (ResProof.mem ResProof.nil (mem_cliqueFormula_z0 G i₀)) ?_
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      simpa [c2, hlast] using mem_cliqueFormula_zLast G i₀
    let ls : List (Clause (CliqueVar k 0)) := [] :: [c2, c1]
    have hproof : ResProof (cliqueFormula k 0 G) ls := by
      dsimp only [ls]
      rw [← hres]
      exact ResProof.resolvent (CliqueVar.z i₀ 0) hbase
        (by simp [c1]) (by simp [c2]) (by simp [c1]) (by simp [c2])
    refine ⟨ls, hproof, by simp [ls], by simp [ls], ?_⟩
    intro c hc
    simp only [ls, c1, c2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      exact (List.toFinset_card_le _).trans (by simp)
  | succ N' =>
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      have h1 := (cliqueFree_iff_forall_tuple G).1 hcf (fun _ ↦ 0)
      obtain ⟨i, j, hij, _⟩ := h1
      exact hij (Subsingleton.elim i j)
    cases N' with
    | zero =>
      let i₁ : Fin k := ⟨1, by omega⟩
      have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
      have hnotadj : ¬ G.Adj (0 : Fin 1) 0 := G.loopless.irrefl 0
      let ax01 : Clause (CliqueVar k 1) := [(CliqueVar.x i₀ 0, false), (CliqueVar.x i₁ 0, false)]
      let deriveX : Fin k → List (Clause (CliqueVar k 1)) := fun i ↦
        [ [(CliqueVar.x i 0, true)],
          [(CliqueVar.x i 0, true), (CliqueVar.z i (Fin.last 1), true)],
          [(CliqueVar.z i (Fin.last 1), false)],
          [(CliqueVar.z i (0 : Fin 1).castSucc, false), (CliqueVar.x i 0, true),
            (CliqueVar.z i (0 : Fin 1).succ, true)],
          [(CliqueVar.z i 0, true)] ]
      have hderiveX : ∀ i : Fin k, ResProof (cliqueFormula k 1 G) (deriveX i) := fun i ↦ by
        let cz0 : Clause (CliqueVar k 1) := [(CliqueVar.z i 0, true)]
        let cstep : Clause (CliqueVar k 1) :=
          [(CliqueVar.z i (0 : Fin 1).castSucc, false), (CliqueVar.x i 0, true),
            (CliqueVar.z i (0 : Fin 1).succ, true)]
        let cz1 : Clause (CliqueVar k 1) := [(CliqueVar.z i (Fin.last 1), false)]
        let cmid : Clause (CliqueVar k 1) :=
          [(CliqueVar.x i 0, true), (CliqueVar.z i (Fin.last 1), true)]
        have hbase : ResProof (cliqueFormula k 1 G) [cz1, cstep, cz0] :=
          ResProof.mem (ResProof.mem (ResProof.mem ResProof.nil (mem_cliqueFormula_z0 G i))
            (mem_cliqueFormula_step G i 0)) (mem_cliqueFormula_zLast G i)
        have hres1 : Clause.resolvent cz0 cstep (CliqueVar.z i 0) = cmid := by
          have h0 : ((0 : Fin 1).castSucc : Fin 2) = 0 := rfl
          have h1 : ((0 : Fin 1).succ : Fin 2) = Fin.last 1 := rfl
          simp [Clause.resolvent, cz0, cstep, cmid, h0, h1]
        have hstep1 : ResProof (cliqueFormula k 1 G) (cmid :: [cz1, cstep, cz0]) := by
          rw [← hres1]
          exact ResProof.resolvent (CliqueVar.z i 0) hbase
            (by simp) (by simp) (by simp [cz0]) (by simp [cstep])
        have hres2 : Clause.resolvent cmid cz1 (CliqueVar.z i (Fin.last 1)) =
            [(CliqueVar.x i 0, true)] := by
          simp [Clause.resolvent, cmid, cz1]
        dsimp only [deriveX]
        change ResProof (cliqueFormula k 1 G)
          ([(CliqueVar.x i 0, true)] :: cmid :: [cz1, cstep, cz0])
        rw [← hres2]
        exact ResProof.resolvent (CliqueVar.z i (Fin.last 1)) hstep1
          (by simp) (by simp) (by simp [cmid]) (by simp [cz1])
      let lsBase := ax01 :: (deriveX i₀ ++ deriveX i₁)
      have hBase : ResProof (cliqueFormula k 1 G) lsBase :=
        ResProof.mem (ResProof.append (hderiveX i₀) (hderiveX i₁))
          (mem_cliqueFormula_edge hi01 hnotadj)
      have hresA : Clause.resolvent [(CliqueVar.x i₀ (0 : Fin 1), true)] ax01
          (CliqueVar.x i₀ (0 : Fin 1)) = [(CliqueVar.x i₁ (0 : Fin 1), false)] := by
        simp [Clause.resolvent, ax01, hi01.symm]
      have hstepA : ResProof (cliqueFormula k 1 G)
          ([(CliqueVar.x i₁ (0 : Fin 1), false)] :: lsBase) := by
        rw [← hresA]
        exact ResProof.resolvent (CliqueVar.x i₀ (0 : Fin 1)) hBase
          (by simp [lsBase, deriveX]) (by simp [lsBase]) (by simp) (by simp [ax01])
      have hresB : Clause.resolvent [(CliqueVar.x i₁ (0 : Fin 1), true)]
          [(CliqueVar.x i₁ (0 : Fin 1), false)] (CliqueVar.x i₁ (0 : Fin 1)) = [] := by
        simp [Clause.resolvent]
      let ls : List (Clause (CliqueVar k 1)) :=
        [] :: [(CliqueVar.x i₁ (0 : Fin 1), false)] :: lsBase
      have hls : ResProof (cliqueFormula k 1 G) ls := by
        dsimp only [ls]
        rw [← hresB]
        exact ResProof.resolvent (CliqueVar.x i₁ (0 : Fin 1)) hstepA
          (by simp [lsBase, deriveX]) List.mem_cons_self (by simp) (by simp)
      refine ⟨ls, hls, by simp [ls], ?_, ?_⟩
      · simp only [ls, lsBase, deriveX, List.length_cons, List.length_append, List.length_nil]
        have h1pow : (0 + 1 : ℕ) ^ k = 1 := one_pow k
        rw [h1pow]; omega
      · intro c hc
        simp only [ls, lsBase, deriveX, ax01, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hc
        rcases hc with rfl | rfl | rfl |
            (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;>
          exact (List.toFinset_card_le _).trans
            (by simp only [List.length_cons, List.length_nil]; omega)
    | succ M =>
      let N := M + 2
      have hN2 : 2 ≤ N := by omega
      obtain ⟨lsBF, hBF_proof, hBF_nil, hBF_len, hBF_w⟩ :=
        bruteforce_resolution_refutation_ge_two k (fun _ ↦ N) (fun _ ↦ hN2)
      let f : BruteforceVar k (fun _ ↦ N) → CliqueVar k N
        | .x i j => .x i j
        | .y i j => .z i j
      have hf_inj : Function.Injective f := by
        intro a b h
        cases a <;> cases b <;> cases h <;> rfl
      have htuple_deriv : ∀ t : Fin k → Fin N,
          ∃ ls : List (Clause (CliqueVar k N)),
            ResProof (cliqueFormula k N G) ls ∧
            ((List.finRange k).map fun i ↦ (CliqueVar.x i (t i), false)) ∈ ls ∧
            ls.length ≤ 2 ∧ ∀ c ∈ ls, c.width ≤ k + 1 := fun t ↦ by
        obtain ⟨i, j, hij, hnot⟩ := (cliqueFree_iff_forall_tuple G).1 hcf t
        let cAx : Clause (CliqueVar k N) :=
          [(CliqueVar.x i (t i), false), (CliqueVar.x j (t j), false)]
        let cT : Clause (CliqueVar k N) :=
          (List.finRange k).map fun r ↦ (CliqueVar.x r (t r), false)
        have hsub : ∀ l ∈ cAx, l ∈ cT := by
          intro l hl
          simp only [cAx, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
          · exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
        refine ⟨[cT, cAx], ResProof.weaken
            (ResProof.mem ResProof.nil (mem_cliqueFormula_edge hij hnot))
            List.mem_cons_self hsub, List.mem_cons_self, by simp, ?_⟩
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact (List.toFinset_card_le _).trans (by simp [cT])
        · exact (List.toFinset_card_le _).trans (by simp [cAx]; omega)
      choose g hg_proof hg_mem hg_len hg_w using htuple_deriv
      let allTuples : List (Fin k → Fin N) := (Finset.univ : Finset (Fin k → Fin N)).toList
      let lsTuples : List (Clause (CliqueVar k N)) := allTuples.flatMap g
      have hTuples_proof : ResProof (cliqueFormula k N G) lsTuples :=
        ResProof.flatMap fun t _ ↦ hg_proof t
      have hTuples_len : lsTuples.length ≤ 2 * N ^ k := by
        rw [List.length_flatMap]
        have hsum : ∀ (L : List (Fin k → Fin N)),
            (L.map fun t ↦ (g t).length).sum ≤ L.length * 2 := fun L ↦ by
          induction L with
          | nil => simp
          | cons t l ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hg_len t
            omega
        have hlen : allTuples.length = N ^ k := by
          simp [allTuples, Fintype.card_pi, Fintype.card_fin]
        have h1 := hsum allTuples
        rw [hlen] at h1
        omega
      have hTuples_w : ∀ c ∈ lsTuples, c.width ≤ k + 1 := by
        intro c hc
        obtain ⟨t, _, hct⟩ := List.mem_flatMap.1 hc
        exact hg_w t c hct
      let lsBF' : List (Clause (CliqueVar k N)) := lsBF.map (Clause.relabel f)
      have hBF'_proof : ResProof (cliqueFormula k N G ++ lsTuples) lsBF' := by
        have hrel := hBF_proof.relabel hf_inj
        refine hrel.mono fun c hc ↦ ?_
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        rw [mem_bruteforceFormula_iff] at hc₀
        rcases hc₀ with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨t, rfl⟩
        · exact List.mem_append_left _ (by
            simpa [Clause.relabel, f] using mem_cliqueFormula_z0 G i)
        · exact List.mem_append_left _ (by
            simpa [Clause.relabel, f] using mem_cliqueFormula_step G i j)
        · exact List.mem_append_left _ (by
            simpa [Clause.relabel, f] using mem_cliqueFormula_zLast G i)
        · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ?_, ?_⟩)
          · simp [allTuples]
          · simpa [Clause.relabel, List.map_map, Function.comp_def, f] using hg_mem t
      have hcomb : ResProof (cliqueFormula k N G) (lsBF' ++ lsTuples) := by
        have hgen : ∀ {ks}, ResProof (cliqueFormula k N G ++ lsTuples) ks →
            ResProof (cliqueFormula k N G) (ks ++ lsTuples) := by
          intro ks hks
          induction hks with
          | nil => exact hTuples_proof
          | mem _ hax ih =>
            rcases List.mem_append.1 hax with hφ | hT
            · exact ResProof.mem ih hφ
            · exact ResProof.weaken ih (List.mem_append_right _ hT) fun _ hl ↦ hl
          | weaken _ hm hsub ih =>
            exact ResProof.weaken ih (List.mem_append_left lsTuples hm) hsub
          | resolvent v _ h1 h2 hp hn ih =>
            exact ResProof.resolvent v ih (List.mem_append_left lsTuples h1)
              (List.mem_append_left lsTuples h2) hp hn
        exact hgen hBF'_proof
      refine ⟨lsBF' ++ lsTuples, hcomb, ?_, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨[], hBF_nil, rfl⟩)
      · rw [List.length_append, List.length_map]
        have hprod : (∏ _i : Fin k, N) = (M + 1 + 1) ^ k := by simp [N]
        have hNpow : N ^ k = (M + 1 + 1) ^ k := rfl
        rw [hprod] at hBF_len
        rw [hNpow] at hTuples_len
        omega
      · intro c hc
        rcases List.mem_append.1 hc with h1 | h2
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
          have hw0 : c₀.width ≤ k + 1 := by
            have := hBF_w c₀ hc₀
            omega
          have hfin : (c₀.relabel f).toFinset = c₀.toFinset.image (Prod.map f id) := by
            ext ⟨v, b⟩; simp [Clause.relabel]
          calc (c₀.relabel f).width = (c₀.toFinset.image (Prod.map f id)).card := by
                rw [Clause.width, hfin]
            _ ≤ c₀.toFinset.card := Finset.card_image_le
            _ ≤ k + 1 := hw0
        · exact hTuples_w c h2

/-! ### Definition 3.3: Block Polynomial Encoding of `k`-Clique on `k`-Partite Graphs -/

/-- The block-sum equation polynomial `∑_{v ∈ Vᵢ} xᵥ - 1` (Definition 3.3, `(3.2a)`). -/
@[expose] noncomputable def blockEqPoly {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (part : V → Fin k) (i : Fin k) : MultilinPoly V :=
  (∑ v ∈ Finset.univ.filter fun v ↦ part v = i, var v) - 1

theorem blockEqPoly_eq_sub {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (part : V → Fin k) (i : Fin k) :
    blockEqPoly part i = (∑ v ∈ Finset.univ.filter fun v ↦ part v = i, var v) - 1 := by
  rfl

/-- The polynomial equations `∑_{v ∈ Vᵢ} xᵥ - 1 = 0` for `i ∈ Fin k` (Definition 3.3, `(3.2a)`). -/
@[expose] def blockEqs {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (part : V → Fin k) : Set (MultilinPoly V) :=
  {f | ∃ i : Fin k, blockEqPoly part i = f}

/-- The polynomial inequalities `1 - xᵤ - xᵥ ≥ 0` for non-edges between distinct blocks
(Definition 3.3, `(3.2b)`). -/
@[expose] def blockIneqs {V : Type*} [DecidableEq V] {k : ℕ}
    (part : V → Fin k) (G : SimpleGraph V) : Set (MultilinPoly V) :=
  {h | ∃ u v : V, part u ≠ part v ∧ ¬ G.Adj u v ∧ (1 - var u - var v) = h}

/-- The domain index `part v ∈ Fin k` of a vertex variable in `Block(k, G)`. -/
@[expose] def blockDom {V : Type*} {k : ℕ} (part : V → Fin k) (v : V) : Option (Fin k) :=
  some (part v)

theorem blockDom_eq_some {V : Type*} {k : ℕ} (part : V → Fin k) (v : V) :
    blockDom part v = some (part v) := by
  rfl

theorem domIndices_blockDom {V : Type*} {k : ℕ} (part : V → Fin k) (S : Finset V) :
    domIndices (blockDom part) S = S.image part := by
  ext r
  rw [mem_domIndices, Finset.mem_image]
  simp [blockDom]


end Papers.arxiv_1504_01656
