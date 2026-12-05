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

public import Papers.arxiv_1504_01656.CliqueFormula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Formulas, Threshold Encodings, and Relativization

This module formalizes the first part of Section 4 (`sec:size-lower-bound-relativization`) of
Massimo Lauria and Jakob Nordström, *Tight Size-Degree Bounds for Sums-of-Squares Proofs*
(`arXiv:1504.01656`): symmetric CNF formulas, the pigeonhole and clique symmetry examples, the
threshold-`k` 3-CNF formula `THR_k`, relativization of symmetric formulas, and the relativized
resolution upper bound.

## Main definitions

* `Papers.arxiv_1504_01656.IsSymmetricCNF`, `subformulaOn`: symmetric CNF formulas over
  domain-indexed variables `D × Aux` (Definition 4.1, `def:symmetric_formulas`).
* `Papers.arxiv_1504_01656.phpFormula`: pigeonhole principle CNF (Example 4.2, `ex:php`).
* `Papers.arxiv_1504_01656.cliqueFormulaPair`: `Clique(k, G)` over pair variables
  `Fin k × (Fin N ⊕ Fin (N + 1))`.
* `Papers.arxiv_1504_01656.ThresholdVar`, `thresholdFormula`: the 3-CNF cardinality constraint
  `THR_k(g₁, ..., gₘ)` (Definition 4.4, `def:threshold_formula`).
* `Papers.arxiv_1504_01656.RelVar`, `relDom`, `relativize`: the `k`-relativization of a
  symmetric formula `F[m]` (Definition 4.6, `def:relativization`).

## Main results

* `Papers.arxiv_1504_01656.phpFormula_isSymmetric` (Example 4.2, `ex:php`).
* `Papers.arxiv_1504_01656.cliqueFormulaPair_isSymmetric` (Observation 4.3).
* `Papers.arxiv_1504_01656.thresholdFormula_length_le`, `thresholdFormula_eval_witness`, and
  `thresholdFormula_resolution_refutation` (Observation 4.5, `obs:thrupperbound`).
* `Papers.arxiv_1504_01656.relativized_resolution_upper_bound` (Proposition 4.7,
  `stm:relupperbound`).
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib.Logic.PL Finset MultilinPoly

/-! ### Definition 4.1: Symmetric CNF Formulas -/

/-- The domain indices `i ∈ D` mentioned by a clause over variables `D × Aux`. -/
@[expose] def clauseDomIndices {D Aux : Type*} [DecidableEq D] (c : Clause (D × Aux)) : Finset D :=
  (c.map fun l ↦ l.1.1).toFinset

@[simp] theorem clauseDomIndices_nil {D Aux : Type*} [DecidableEq D] :
    clauseDomIndices ([] : Clause (D × Aux)) = ∅ := by
  simp [clauseDomIndices]

@[simp] theorem clauseDomIndices_cons {D Aux : Type*} [DecidableEq D]
    (l : Literal (D × Aux)) (c : Clause (D × Aux)) :
    clauseDomIndices (l :: c) = insert l.1.1 (clauseDomIndices c) := by
  simp [clauseDomIndices]

/-- The subformula `F_S` of `φ` consisting of clauses mentioning exactly the domain indices `S`
(Equation `(4.1)`). -/
@[expose] def subformulaOn {D Aux : Type*} [DecidableEq D]
    (φ : CNF (D × Aux)) (S : Finset D) : CNF (D × Aux) :=
  φ.filter fun c ↦ decide (clauseDomIndices c = S)

/-- **Definition 4.1 (`def:symmetric_formulas`)**: A CNF formula `φ` over domain-indexed variables
`D × Aux` is symmetric with respect to `D` if it is invariant (as a set of clauses, treating each
clause as a set of literals) under every permutation `π : Equiv.Perm D`. -/
@[expose] def IsSymmetricCNF {D Aux : Type*} [DecidableEq D] [DecidableEq Aux]
    (φ : CNF (D × Aux)) : Prop :=
  ∀ (π : Equiv.Perm D) (c : Clause (D × Aux)), c ∈ φ →
    ∃ c' ∈ φ, c'.toFinset = (c.relabel (Prod.map π id)).toFinset

/-! ### Example 4.2: Pigeonhole Principle -/

/-- **Example 4.2 (`ex:php`)**: The pigeonhole principle CNF over pigeons `D` and holes `Fin n`. -/
@[expose] noncomputable def phpFormula (D : Type*) [Fintype D] [DecidableEq D] (n : ℕ) :
    CNF (D × Fin n) :=
  ((Finset.univ : Finset D).toList.map fun i ↦
      (List.finRange n).map fun j ↦ ((i, j), true)) ++
  ((Finset.univ : Finset D).toList.flatMap fun i ↦
    (Finset.univ : Finset D).toList.flatMap fun i' ↦
      if i ≠ i' then
        (List.finRange n).map fun j ↦ [((i, j), false), ((i', j), false)]
      else [])

/-- **Example 4.2 (`ex:php`)**: The pigeonhole principle formula is symmetric with respect to the
set of pigeons `D`. -/
theorem phpFormula_isSymmetric (D : Type*) [Fintype D] [DecidableEq D] (n : ℕ) :
    IsSymmetricCNF (phpFormula D n) := by
  intro π c hc
  unfold phpFormula at hc
  rcases List.mem_append.1 hc with h1 | h2
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h1
    refine ⟨(List.finRange n).map fun j ↦ ((π i, j), true), ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨π i, by simp, rfl⟩)
    · simp [Clause.relabel, List.map_map, Function.comp_def]
  · obtain ⟨i, _, h2'⟩ := List.mem_flatMap.1 h2
    obtain ⟨i', _, h2''⟩ := List.mem_flatMap.1 h2'
    by_cases hii' : i = i'
    · simp [hii'] at h2''
    · simp only [ne_eq, hii', not_false_eq_true, ↓reduceIte, List.mem_map,
        List.mem_finRange, true_and] at h2''
      obtain ⟨j, rfl⟩ := h2''
      have hπne : π i ≠ π i' := fun h ↦ hii' (π.injective h)
      refine ⟨[((π i, j), false), ((π i', j), false)], ?_, ?_⟩
      · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨π i, by simp,
          List.mem_flatMap.2 ⟨π i', by simp, ?_⟩⟩)
        simp only [ne_eq, hπne, not_false_eq_true, ↓reduceIte, List.mem_map,
          List.mem_finRange, true_and]
        exact ⟨j, rfl⟩
      · simp [Clause.relabel]

/-! ### Observation 4.3: Symmetry of `Clique(k, G)` -/

/-- Canonical equivalence packaging `CliqueVar k N` as domain-indexed pairs
`Fin k × (Fin N ⊕ Fin (N + 1))`. -/
@[expose] def cliqueVarEquivPair (k N : ℕ) :
    CliqueVar k N ≃ Fin k × (Fin N ⊕ Fin (N + 1)) where
  toFun
    | .x i v => (i, Sum.inl v)
    | .z i j => (i, Sum.inr j)
  invFun
    | (i, Sum.inl v) => .x i v
    | (i, Sum.inr j) => .z i j
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨_, _ | _⟩ <;> rfl

@[simp] theorem cliqueVarEquivPair_x (k N : ℕ) (i : Fin k) (v : Fin N) :
    cliqueVarEquivPair k N (.x i v) = (i, Sum.inl v) := rfl

@[simp] theorem cliqueVarEquivPair_z (k N : ℕ) (i : Fin k) (j : Fin (N + 1)) :
    cliqueVarEquivPair k N (.z i j) = (i, Sum.inr j) := rfl

/-- The `k`-clique CNF formula expressed over domain-indexed pair variables
`Fin k × (Fin N ⊕ Fin (N + 1))`. -/
@[expose] def cliqueFormulaPair (k N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    CNF (Fin k × (Fin N ⊕ Fin (N + 1))) :=
  (cliqueFormula k N G).relabel (cliqueVarEquivPair k N)

theorem cliqueFormulaPair_length (k N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (cliqueFormulaPair k N G).length = (cliqueFormula k N G).length := by
  simp [cliqueFormulaPair, CNF.relabel]

/-- **Observation 4.3**: `Clique(k, G)` is symmetric with respect to the domain `Fin k`. -/
theorem cliqueFormulaPair_isSymmetric (k N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    IsSymmetricCNF (cliqueFormulaPair k N G) := by
  intro π c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  have hcomp : (c₀.relabel (cliqueVarEquivPair k N)).relabel (Prod.map π id) =
      c₀.relabel (Prod.map π id ∘ cliqueVarEquivPair k N) := by
    simp [Clause.relabel, List.map_map, Function.comp_def]
  rw [hcomp]
  rw [mem_cliqueFormula_iff] at hc₀
  rcases hc₀ with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, i', u, v, hii', hadj, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    have hπ : π i ≠ π i' := fun h ↦ hii' (π.injective h)
    refine ⟨Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x (π i) u, false), (CliqueVar.x (π i') v, false)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_edge hπ hadj, rfl⟩, ?_⟩
    simp [Clause.relabel, cliqueVarEquivPair]
  · obtain ⟨i, u, v, huv, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    refine ⟨Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.x (π i) u, false), (CliqueVar.x (π i) v, false)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_func G huv, rfl⟩, ?_⟩
    simp [Clause.relabel, cliqueVarEquivPair]
  · refine ⟨Clause.relabel (cliqueVarEquivPair k N) [(CliqueVar.z (π i) 0, true)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_z0 G (π i), rfl⟩, ?_⟩
    simp [Clause.relabel, cliqueVarEquivPair]
  · refine ⟨Clause.relabel (cliqueVarEquivPair k N)
        [(CliqueVar.z (π i) j.castSucc, false), (CliqueVar.x (π i) j, true),
          (CliqueVar.z (π i) j.succ, true)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_step G (π i) j, rfl⟩, ?_⟩
    simp [Clause.relabel, cliqueVarEquivPair]
  · refine ⟨Clause.relabel (cliqueVarEquivPair k N) [(CliqueVar.z (π i) (Fin.last N), false)],
      List.mem_map.2 ⟨_, mem_cliqueFormula_zLast G (π i), rfl⟩, ?_⟩
    simp [Clause.relabel, cliqueVarEquivPair]

/-- For any injection `ι : Fin k ↪ Fin m`, `cliqueFormulaPair m N G` contains an exact copy of
`cliqueFormulaPair k N G` along `Prod.map ι id`. -/
theorem cliqueFormulaPair_copy_mem {k m N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ι : Fin k ↪ Fin m) {c : Clause (Fin k × (Fin N ⊕ Fin (N + 1)))}
    (hc : c ∈ cliqueFormulaPair k N G) :
    c.relabel (Prod.map ι id) ∈ cliqueFormulaPair m N G := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  have hcomp : (c₀.relabel (cliqueVarEquivPair k N)).relabel (Prod.map ι id) =
      c₀.relabel (Prod.map ι id ∘ cliqueVarEquivPair k N) := by
    simp [Clause.relabel, List.map_map, Function.comp_def]
  rw [hcomp]
  rw [mem_cliqueFormula_iff] at hc₀
  rcases hc₀ with h1 | h2 | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i, i', u, v, hii', hadj, rfl⟩ := mem_cliqueEdgeClauses_iff.1 h1
    have hι : ι i ≠ ι i' := fun h ↦ hii' (ι.injective h)
    exact List.mem_map.2 ⟨_, mem_cliqueFormula_edge hι hadj, by
      simp [Clause.relabel, cliqueVarEquivPair]⟩
  · obtain ⟨i, u, v, huv, rfl⟩ := mem_cliqueFuncClauses_iff.1 h2
    exact List.mem_map.2 ⟨[(CliqueVar.x (ι i) u, false), (CliqueVar.x (ι i) v, false)],
      mem_cliqueFormula_func G huv, by simp [Clause.relabel, cliqueVarEquivPair]⟩
  · exact List.mem_map.2 ⟨_, mem_cliqueFormula_z0 G (ι i), by
      simp [Clause.relabel, cliqueVarEquivPair]⟩
  · exact List.mem_map.2 ⟨_, mem_cliqueFormula_step G (ι i) j, by
      simp [Clause.relabel, cliqueVarEquivPair]⟩
  · exact List.mem_map.2 ⟨_, mem_cliqueFormula_zLast G (ι i), by
      simp [Clause.relabel, cliqueVarEquivPair]⟩

/-! ### Definition 4.4 and Observation 4.5: The Threshold-`k` Formula `THR_k` -/

/-- Variables of the threshold-`k` formula `THR_k(g₁, ..., gₘ)` (Definition 4.4,
`def:threshold_formula`):
* `guard i`: guard variable `gᵢ` (`i ∈ Fin m`);
* `mapVar ℓ i`: mapping variable `v_{ℓ, i}` (`ℓ ∈ Fin k`, `i ∈ Fin m`);
* `extVar ℓ j`: extension variable `y_{ℓ, j}` (`ℓ ∈ Fin k`, `0 ≤ j ≤ m`). -/
inductive ThresholdVar (k m : ℕ) : Type where
  | guard (i : Fin m)
  | mapVar (ℓ : Fin k) (i : Fin m)
  | extVar (ℓ : Fin k) (j : Fin (m + 1))
  deriving DecidableEq

/-- Equivalence packaging `ThresholdVar k m` as a finite sum of products. -/
@[expose] def ThresholdVar.equivSum (k m : ℕ) :
    ThresholdVar k m ≃ Fin m ⊕ (Fin k × Fin m) ⊕ (Fin k × Fin (m + 1)) where
  toFun
    | .guard i => Sum.inl i
    | .mapVar ℓ i => Sum.inr (Sum.inl (ℓ, i))
    | .extVar ℓ j => Sum.inr (Sum.inr (ℓ, j))
  invFun
    | Sum.inl i => .guard i
    | Sum.inr (Sum.inl (ℓ, i)) => .mapVar ℓ i
    | Sum.inr (Sum.inr (ℓ, j)) => .extVar ℓ j
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance ThresholdVar.instFintype (k m : ℕ) : Fintype (ThresholdVar k m) :=
  Fintype.ofEquiv _ (ThresholdVar.equivSum k m).symm

theorem ThresholdVar.card_eq (k m : ℕ) :
    Fintype.card (ThresholdVar k m) = m + k * (2 * m + 1) := by
  rw [Fintype.card_congr (ThresholdVar.equivSum k m), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- **Definition 4.4 (`def:threshold_formula`)**: The 3-CNF threshold-`k` formula
`THR_k(g₁, ..., gₘ)` enforcing `∑ᵢ gᵢ ≥ k`. -/
@[expose] def thresholdFormula (k m : ℕ) : CNF (ThresholdVar k m) :=
  ((List.finRange k).map fun ℓ ↦ [(ThresholdVar.extVar ℓ 0, true)]) ++
  ((List.finRange k).flatMap fun ℓ ↦
    (List.finRange m).map fun i ↦
      [(ThresholdVar.extVar ℓ i.castSucc, false), (ThresholdVar.mapVar ℓ i, true),
        (ThresholdVar.extVar ℓ i.succ, true)]) ++
  ((List.finRange k).map fun ℓ ↦ [(ThresholdVar.extVar ℓ (Fin.last m), false)]) ++
  ((List.finRange k).flatMap fun ℓ ↦
    (List.finRange k).flatMap fun ℓ' ↦
      if ℓ ≠ ℓ' then
        (List.finRange m).map fun i ↦
          [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.mapVar ℓ' i, false)]
      else []) ++
  ((List.finRange k).flatMap fun ℓ ↦
    (List.finRange m).map fun i ↦
      [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.guard i, true)])

theorem mem_thresholdFormula_y0 {k m : ℕ} (ℓ : Fin k) :
    [(ThresholdVar.extVar ℓ 0, true)] ∈ thresholdFormula k m := by
  unfold thresholdFormula
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ℓ, rfl⟩)))

theorem mem_thresholdFormula_step {k m : ℕ} (ℓ : Fin k) (i : Fin m) :
    [(ThresholdVar.extVar ℓ i.castSucc, false), (ThresholdVar.mapVar ℓ i, true),
      (ThresholdVar.extVar ℓ i.succ, true)] ∈ thresholdFormula k m := by
  unfold thresholdFormula
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ℓ, i, rfl⟩)))

theorem mem_thresholdFormula_yLast {k m : ℕ} (ℓ : Fin k) :
    [(ThresholdVar.extVar ℓ (Fin.last m), false)] ∈ thresholdFormula k m := by
  unfold thresholdFormula
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨ℓ, rfl⟩))

theorem mem_thresholdFormula_inj {k m : ℕ} {ℓ ℓ' : Fin k} (h : ℓ ≠ ℓ') (i : Fin m) :
    [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.mapVar ℓ' i, false)] ∈
      thresholdFormula k m := by
  unfold thresholdFormula
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl (Or.inr ⟨ℓ, ℓ', ?_⟩)
  simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, rfl⟩

theorem mem_thresholdFormula_count {k m : ℕ} (ℓ : Fin k) (i : Fin m) :
    [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.guard i, true)] ∈ thresholdFormula k m := by
  unfold thresholdFormula
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr ⟨ℓ, i, rfl⟩

/-- Every clause of `thresholdFormula k m` has width at most `3` (it is a 3-CNF). -/
theorem thresholdFormula_width_le_three {k m : ℕ} {c : Clause (ThresholdVar k m)}
    (hc : c ∈ thresholdFormula k m) : c.width ≤ 3 := by
  unfold thresholdFormula at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h1 | h2) | h3) | h4) | h5
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, h2'⟩ := List.mem_flatMap.1 h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2'
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h3
    exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨ℓ, _, h4'⟩ := List.mem_flatMap.1 h4
    obtain ⟨ℓ', _, h4''⟩ := List.mem_flatMap.1 h4'
    by_cases hne : ℓ = ℓ'
    · simp [hne] at h4''
    · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, List.mem_map,
        List.mem_finRange, true_and] at h4''
      obtain ⟨_, rfl⟩ := h4''
      exact (List.toFinset_card_le _).trans (by simp)
  · obtain ⟨_, _, h5'⟩ := List.mem_flatMap.1 h5
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h5'
    exact (List.toFinset_card_le _).trans (by simp)

/-- **Observation 4.5 (item 1, `obs:thrupperbound`)**: `thresholdFormula k m` has clause count at
most `k * k * m + 2 * k * m + 2 * k` (polynomial in `k` and `m`). -/
theorem thresholdFormula_length_le (k m : ℕ) :
    (thresholdFormula k m).length ≤ k * k * m + 2 * k * m + 2 * k := by
  have hinj : ((List.finRange k).flatMap fun ℓ ↦
      (List.finRange k).flatMap fun ℓ' ↦
        if ℓ ≠ ℓ' then
          (List.finRange m).map fun i ↦
            [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.mapVar ℓ' i, false)]
        else []).length ≤ k * k * m := by
    rw [List.length_flatMap]
    have h1 : ∀ (L : List (Fin k)),
        (L.map fun ℓ ↦ ((List.finRange k).flatMap fun ℓ' ↦
          if ℓ ≠ ℓ' then
            (List.finRange m).map fun i ↦
              [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.mapVar ℓ' i, false)]
          else []).length).sum ≤ L.length * (k * m) := fun L ↦ by
      induction L with
      | nil => simp
      | cons ℓ l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h2 : ∀ (M : List (Fin k)),
            (M.map fun ℓ' ↦ (if ℓ ≠ ℓ' then
              (List.finRange m).map fun i ↦
                [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.mapVar ℓ' i, false)]
            else []).length).sum ≤ M.length * m := fun M ↦ by
          induction M with
          | nil => simp
          | cons ℓ' r ihr =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have hhead : (if ℓ ≠ ℓ' then
                (List.finRange m).map fun i ↦
                  [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.mapVar ℓ' i, false)]
              else []).length ≤ m := by
              by_cases h : ℓ = ℓ' <;> simp [h]
            omega
        have h2' := h2 (List.finRange k)
        rw [List.length_flatMap]
        simp only [List.length_finRange] at h2'
        omega
    simpa [mul_assoc] using h1 (List.finRange k)
  unfold thresholdFormula
  simp only [List.length_append]
  have hlen1 : ((List.finRange k).map fun ℓ ↦
      [(ThresholdVar.extVar (m := m) ℓ 0, true)]).length = k := by
    simp
  have hlen2 : ((List.finRange k).flatMap fun ℓ ↦ (List.finRange m).map fun j ↦
      [(ThresholdVar.extVar ℓ j.castSucc, false), (ThresholdVar.mapVar ℓ j, true),
        (ThresholdVar.extVar ℓ j.succ, true)]).length = k * m := by
    simp [List.length_flatMap]
  have hlen3 : ((List.finRange k).map fun ℓ ↦
      [(ThresholdVar.extVar ℓ (Fin.last m), false)]).length = k := by
    simp
  have hlen4 : ((List.finRange k).flatMap fun ℓ ↦ (List.finRange m).map fun i ↦
      [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.guard i, true)]).length = k * m := by
    simp [List.length_flatMap]
  rw [hlen1, hlen2, hlen3, hlen4]
  nlinarith

/-- Canonical satisfying extension of `THR_k` given an injective choice `f : Fin k ↪ Fin m` into
the set of true guard variables `γ : Fin m → Bool`. -/
@[expose] def thresholdWitness {k m : ℕ} (γ : Fin m → Bool) (f : Fin k ↪ Fin m) :
    ThresholdVar k m → Bool
  | .guard i => γ i
  | .mapVar ℓ i => decide (f ℓ = i)
  | .extVar ℓ j => decide (j.1 ≤ (f ℓ).1)

@[simp] theorem thresholdWitness_guard {k m : ℕ} (γ : Fin m → Bool) (f : Fin k ↪ Fin m)
    (i : Fin m) : thresholdWitness γ f (.guard i) = γ i := rfl

/-- **Observation 4.5 (item 2, `obs:thrupperbound`)**: Whenever `γ : Fin m → Bool` sets at least
`k` guard variables to `true`, `thresholdFormula k m` is satisfied by an extension agreeing with
`γ` on every guard variable. -/
theorem thresholdFormula_eval_witness {k m : ℕ} (γ : Fin m → Bool) (f : Fin k ↪ Fin m)
    (hf : ∀ ℓ : Fin k, γ (f ℓ) = true) :
    CNF.eval (thresholdWitness γ f) (thresholdFormula k m) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  unfold thresholdFormula at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h1 | h2) | h3) | h4) | h5
  · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.1 h1
    simp [thresholdWitness]
  · obtain ⟨ℓ, _, h2'⟩ := List.mem_flatMap.1 h2
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 h2'
    rw [Clause.eval_eq_true_iff]
    by_cases hlt : i.1 < (f ℓ).1
    · exact ⟨(ThresholdVar.extVar ℓ i.succ, true),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        by simp [thresholdWitness]; omega⟩
    · by_cases heq : f ℓ = i
      · exact ⟨(ThresholdVar.mapVar ℓ i, true),
          List.mem_cons_of_mem _ List.mem_cons_self, by simp [thresholdWitness, heq]⟩
      · have hgt : (f ℓ).1 < i.1 := by
          have : (f ℓ).1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
          omega
        exact ⟨(ThresholdVar.extVar ℓ i.castSucc, false), List.mem_cons_self,
          by simp [thresholdWitness]; omega⟩
  · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.1 h3
    simp only [Clause.eval_cons, Literal.eval, thresholdWitness, Fin.val_last,
      Clause.eval_nil, Bool.or_false]
    have hlt : ¬ m ≤ (f ℓ).1 := not_le.2 (f ℓ).2
    simp [hlt]
  · obtain ⟨ℓ, _, h4'⟩ := List.mem_flatMap.1 h4
    obtain ⟨ℓ', _, h4''⟩ := List.mem_flatMap.1 h4'
    by_cases hne : ℓ = ℓ'
    · simp [hne] at h4''
    · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, List.mem_map,
        List.mem_finRange, true_and] at h4''
      obtain ⟨i, rfl⟩ := h4''
      rw [Clause.eval_eq_true_iff]
      by_cases h1 : f ℓ = i
      · have h2 : f ℓ' ≠ i := fun h ↦ hne (f.injective (h1.trans h.symm))
        exact ⟨(ThresholdVar.mapVar ℓ' i, false),
          List.mem_cons_of_mem _ List.mem_cons_self, by simp [thresholdWitness, h2]⟩
      · exact ⟨(ThresholdVar.mapVar ℓ i, false), List.mem_cons_self,
          by simp [thresholdWitness, h1]⟩
  · obtain ⟨ℓ, _, h5'⟩ := List.mem_flatMap.1 h5
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 h5'
    rw [Clause.eval_eq_true_iff]
    by_cases heq : f ℓ = i
    · exact ⟨(ThresholdVar.guard i, true), List.mem_cons_of_mem _ List.mem_cons_self,
        by simp [thresholdWitness, ← heq, hf ℓ]⟩
    · exact ⟨(ThresholdVar.mapVar ℓ i, false), List.mem_cons_self,
        by simp [thresholdWitness, heq]⟩

/-- Existence form of Observation 4.5 (item 2): any guard assignment `γ` with at least `k` ones
admits an extension satisfying `thresholdFormula k m`. -/
theorem thresholdFormula_satisfiable_of_card_ge {k m : ℕ} (γ : Fin m → Bool)
    (hcard : k ≤ (Finset.univ.filter fun i : Fin m ↦ γ i = true).card) :
    ∃ α : ThresholdVar k m → Bool,
      (∀ i : Fin m, α (.guard i) = γ i) ∧ CNF.eval α (thresholdFormula k m) = true := by
  let S := Finset.univ.filter fun i : Fin m ↦ γ i = true
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let f : Fin k ↪ Fin m :=
    ⟨fun ℓ ↦ (e ℓ).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  refine ⟨thresholdWitness γ f, fun _ ↦ rfl, thresholdFormula_eval_witness γ f fun ℓ ↦ ?_⟩
  exact (Finset.mem_filter.1 (hTS (e ℓ).2)).2

/-- The clause `⋁_{i ∈ D} ¬gᵢ` forbidding all guards in `D` from being simultaneously true. -/
@[expose] noncomputable def guardNegClause {k m : ℕ} (D : Finset (Fin m)) :
    Clause (ThresholdVar k m) :=
  D.toList.map fun i ↦ (ThresholdVar.guard i, false)

/-- All `k`-subset guard-negation clauses `{⋁_{i ∈ D} ¬gᵢ | D ⊆ Fin m, |D| = k}`. -/
@[expose] noncomputable def allGuardNegClauses (k m : ℕ) : CNF (ThresholdVar k m) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin m))).toList.map guardNegClause

/-- Helper: resolving an injective tuple's guard clause `⋁_{i ∈ img t} ¬gᵢ` sequentially against
`¬v_{ℓ, t ℓ} ∨ g_{t ℓ}` derives `⋁_{ℓ ∈ Fin k} ¬v_{ℓ, t ℓ}` in at most `3k + 2` lines and width
at most `max 2 (k + 1)`. -/
private theorem derive_mapVar_tuple_of_inj {k m : ℕ} (φ : CNF (ThresholdVar k m))
    (hcount : ∀ ℓ i, [(ThresholdVar.mapVar ℓ i, false), (ThresholdVar.guard i, true)] ∈ φ)
    (t : Fin k → Fin m) (ht : Function.Injective t)
    (hguard : guardNegClause (k := k) (Finset.univ.image t) ∈ φ) :
    ∃ ls : List (Clause (ThresholdVar k m)),
      ResProof φ ls ∧
      ((List.finRange k).map fun ℓ ↦ (ThresholdVar.mapVar ℓ (t ℓ), false)) ∈ ls ∧
      ls.length ≤ 3 * k + 2 ∧ ∀ c ∈ ls, c.width ≤ max 2 (k + 1) := by
  let stepC : ℕ → Clause (ThresholdVar k m) := fun r ↦
    ((List.finRange k).filter fun ℓ ↦ decide (ℓ.1 < r)).map (fun ℓ ↦
      (ThresholdVar.mapVar ℓ (t ℓ), false)) ++
    ((List.finRange k).filter fun ℓ ↦ decide (r ≤ ℓ.1)).map (fun ℓ ↦
      (ThresholdVar.guard (t ℓ), false))
  have hstepC_w : ∀ r, (stepC r).width ≤ k := fun r ↦ by
    calc (stepC r).width ≤ (stepC r).length := List.toFinset_card_le _
      _ = ((List.finRange k).filter fun ℓ ↦ decide (ℓ.1 < r)).length +
            ((List.finRange k).filter fun ℓ ↦ decide (r ≤ ℓ.1)).length := by
          simp [stepC]
      _ = (List.finRange k).length := by
          have hcomp : ∀ (L : List (Fin k)),
              (L.filter fun ℓ ↦ decide (ℓ.1 < r)).length +
              (L.filter fun ℓ ↦ decide (r ≤ ℓ.1)).length = L.length := fun L ↦ by
            induction L with
            | nil => simp
            | cons a l ih =>
              rw [List.filter_cons, List.filter_cons]
              by_cases h : a.1 < r
              · have hge : ¬ r ≤ a.1 := by omega
                simp [h, hge]; omega
              · have hge : r ≤ a.1 := by omega
                simp [h, hge]; omega
          exact hcomp (List.finRange k)
      _ = k := List.length_finRange
  have hbase : ∃ ls, ResProof φ ls ∧ stepC 0 ∈ ls ∧ ls.length ≤ 2 ∧
      ∀ c ∈ ls, c.width ≤ max 2 (k + 1) := by
    let gC := guardNegClause (k := k) (Finset.univ.image t)
    have hsub : ∀ l ∈ gC, l ∈ stepC 0 := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hi)
      exact List.mem_append_right _ (List.mem_map.2
        ⟨ℓ, List.mem_filter.2 ⟨List.mem_finRange ℓ, by simp⟩, rfl⟩)
    refine ⟨[stepC 0, gC], ResProof.weaken (ResProof.mem ResProof.nil hguard)
      List.mem_cons_self hsub, List.mem_cons_self, by simp, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact (hstepC_w 0).trans (by omega)
    · calc gC.width ≤ gC.length := List.toFinset_card_le _
        _ = (Finset.univ.image t).card := by simp [gC, guardNegClause]
        _ ≤ k := (Finset.card_image_le).trans (by simp)
        _ ≤ max 2 (k + 1) := by omega
  have hrec : ∀ r ≤ k, ∃ ls, ResProof φ ls ∧ stepC r ∈ ls ∧ ls.length ≤ 3 * r + 2 ∧
      ∀ c ∈ ls, c.width ≤ max 2 (k + 1) := by
    intro r
    induction r with
    | zero => intro _; exact hbase
    | succ r ih =>
      intro hr
      obtain ⟨ls, hls, hmem, hlen, hw⟩ := ih (by omega)
      let ℓ₀ : Fin k := ⟨r, hr⟩
      let ax : Clause (ThresholdVar k m) :=
        [(ThresholdVar.mapVar ℓ₀ (t ℓ₀), false), (ThresholdVar.guard (t ℓ₀), true)]
      have hres_eq : (Clause.resolvent ax (stepC r) (ThresholdVar.guard (t ℓ₀))).toFinset =
          (stepC (r + 1)).toFinset := by
        ext l
        simp only [List.mem_toFinset, Clause.mem_resolvent, ax, stepC, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro (⟨rfl | rfl, hne⟩ | ⟨⟨ℓ, hlt, rfl⟩ | ⟨ℓ, hge, rfl⟩, hne⟩)
          · exact Or.inl ⟨ℓ₀, by simp [ℓ₀], rfl⟩
          · exact absurd rfl hne
          · exact Or.inl ⟨ℓ, by omega, rfl⟩
          · have hℓne : ℓ ≠ ℓ₀ := fun h ↦ hne (by subst h; rfl)
            have hgt : r + 1 ≤ ℓ.1 := by
              have : ℓ.1 ≠ r := fun h ↦ hℓne (Fin.ext h)
              omega
            exact Or.inr ⟨ℓ, hgt, rfl⟩
        · rintro (⟨ℓ, hlt, rfl⟩ | ⟨ℓ, hge, rfl⟩)
          · by_cases heq : ℓ = ℓ₀
            · subst heq; exact Or.inl ⟨Or.inl rfl, by simp⟩
            · have hlt' : ℓ.1 < r := by
                have : ℓ.1 ≠ r := fun h ↦ heq (Fin.ext h)
                omega
              exact Or.inr ⟨Or.inl ⟨ℓ, hlt', rfl⟩, by simp⟩
          · have hne : t ℓ ≠ t ℓ₀ := fun h ↦ by
              have := ht h
              have : ℓ.1 = r := congrArg Fin.val this
              omega
            exact Or.inr ⟨Or.inr ⟨ℓ, by omega, rfl⟩, fun h ↦ hne (by
              have h1 := congrArg Prod.fst h
              injection h1)⟩
      have hls1 : ResProof φ (ax :: ls) := ResProof.mem hls (hcount ℓ₀ (t ℓ₀))
      have hmem_ax : (ThresholdVar.guard (t ℓ₀), true) ∈ ax := by simp [ax]
      have hmem_sr : (ThresholdVar.guard (t ℓ₀), false) ∈ stepC r :=
        List.mem_append_right _ (List.mem_map.2 ⟨ℓ₀,
          List.mem_filter.2 ⟨List.mem_finRange ℓ₀, by simp [ℓ₀]⟩, rfl⟩)
      let resC := Clause.resolvent ax (stepC r) (ThresholdVar.guard (t ℓ₀))
      have hls2 : ResProof φ (resC :: ax :: ls) :=
        ResProof.resolvent (ThresholdVar.guard (t ℓ₀)) hls1
          List.mem_cons_self (List.mem_cons_of_mem ax hmem) hmem_ax hmem_sr
      have hsub_to : ∀ l ∈ resC, l ∈ stepC (r + 1) := fun l hl ↦
        List.mem_toFinset.1 (hres_eq ▸ List.mem_toFinset.2 hl)
      refine ⟨stepC (r + 1) :: resC :: ax :: ls,
        ResProof.weaken hls2 List.mem_cons_self hsub_to, List.mem_cons_self, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | rfl | hrest
        · exact (hstepC_w (r + 1)).trans (by omega)
        · rw [Clause.width, hres_eq]; exact (hstepC_w (r + 1)).trans (by omega)
        · exact (List.toFinset_card_le _).trans (by simp [ax])
        · exact hw c hrest
  obtain ⟨ls, hls, hmem, hlen, hw⟩ := hrec k le_rfl
  have hstepk : stepC k = (List.finRange k).map fun ℓ ↦ (ThresholdVar.mapVar ℓ (t ℓ), false) := by
    have hf2 : ((List.finRange k).filter fun ℓ ↦ decide (k ≤ ℓ.1)) = [] :=
      List.filter_eq_nil_iff.2 fun ℓ _ ↦ by simp [not_le.2 ℓ.2]
    have hf1 : ((List.finRange k).filter fun ℓ ↦ decide (ℓ.1 < k)) = List.finRange k :=
      List.filter_eq_self.2 fun ℓ _ ↦ decide_eq_true ℓ.2
    simp only [stepC, hf1, hf2, List.map_nil, List.append_nil]
  exact ⟨ls, hls, hstepk ▸ hmem, hlen, hw⟩

/-- **Observation 4.5 (item 3, `obs:thrupperbound`)**: For `k ≥ 1` and `m ≥ 1`, adding all
`k`-subset guard-negation clauses to `thresholdFormula k m` yields a resolution refutation of
width at most `max 3 (k + 1)` and size at most `(12 * k + 3) * m ^ k`. -/
theorem thresholdFormula_resolution_refutation {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ResRefutableInSizeWidth (thresholdFormula k m ++ allGuardNegClauses k m)
      ((12 * k + 3) * m ^ k) (max 3 (k + 1)) := by
  let φ := thresholdFormula k m ++ allGuardNegClauses k m
  have htuple : ∀ t : Fin k → Fin m,
      ∃ ls : List (Clause (ThresholdVar k m)),
        ResProof φ ls ∧
        ((List.finRange k).map fun ℓ ↦ (ThresholdVar.mapVar ℓ (t ℓ), false)) ∈ ls ∧
        ls.length ≤ 3 * k + 2 ∧ ∀ c ∈ ls, c.width ≤ max 3 (k + 1) := fun t ↦ by
    by_cases ht : Function.Injective t
    · have hcard : (Finset.univ.image t).card = k := by
        rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
      have hguard : guardNegClause (k := k) (Finset.univ.image t) ∈ φ :=
        List.mem_append_right _ (List.mem_map.2 ⟨Finset.univ.image t,
          Finset.mem_toList.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩), rfl⟩)
      obtain ⟨ls, hls, hmem, hlen, hw⟩ := derive_mapVar_tuple_of_inj φ
        (fun ℓ i ↦ List.mem_append_left _ (mem_thresholdFormula_count ℓ i)) t ht hguard
      exact ⟨ls, hls, hmem, hlen, fun c hc ↦ (hw c hc).trans (by omega)⟩
    · unfold Function.Injective at ht
      push Not at ht
      obtain ⟨ℓ₁, ℓ₂, heq, hne⟩ := ht
      let cAx : Clause (ThresholdVar k m) :=
        [(ThresholdVar.mapVar ℓ₁ (t ℓ₁), false), (ThresholdVar.mapVar ℓ₂ (t ℓ₂), false)]
      let cT : Clause (ThresholdVar k m) :=
        (List.finRange k).map fun ℓ ↦ (ThresholdVar.mapVar ℓ (t ℓ), false)
      have hax : cAx ∈ φ := List.mem_append_left _ (by
        simpa [cAx, heq] using mem_thresholdFormula_inj (m := m) hne (t ℓ₂))
      have hsub : ∀ l ∈ cAx, l ∈ cT := by
        intro l hl
        simp only [cAx, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact List.mem_map.2 ⟨ℓ₁, List.mem_finRange ℓ₁, rfl⟩
        · exact List.mem_map.2 ⟨ℓ₂, List.mem_finRange ℓ₂, rfl⟩
      refine ⟨[cT, cAx], ResProof.weaken (ResProof.mem ResProof.nil hax) List.mem_cons_self hsub,
        List.mem_cons_self, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact (List.toFinset_card_le _).trans (by
          simp only [cT, List.length_map, List.length_finRange]; omega)
      · exact (List.toFinset_card_le _).trans (by
          simp only [cAx, List.length_cons, List.length_nil]; omega)
  choose g hg_proof hg_mem hg_len hg_w using htuple
  let allTuples : List (Fin k → Fin m) := (Finset.univ : Finset (Fin k → Fin m)).toList
  let lsTuples : List (Clause (ThresholdVar k m)) := allTuples.flatMap g
  have hTuples_proof : ResProof φ lsTuples := ResProof.flatMap fun t _ ↦ hg_proof t
  have hTuples_len : lsTuples.length ≤ (3 * k + 2) * m ^ k := by
    rw [List.length_flatMap]
    have hsum : ∀ (L : List (Fin k → Fin m)),
        (L.map fun t ↦ (g t).length).sum ≤ L.length * (3 * k + 2) := fun L ↦ by
      induction L with
      | nil => simp
      | cons t l ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hg_len t
        omega
    have hlen : allTuples.length = m ^ k := by
      simp [allTuples, Fintype.card_pi, Fintype.card_fin]
    have h1 := hsum allTuples
    rw [hlen] at h1
    nlinarith
  have hTuples_w : ∀ c ∈ lsTuples, c.width ≤ max 3 (k + 1) := by
    intro c hc
    obtain ⟨t, _, hct⟩ := List.mem_flatMap.1 hc
    exact hg_w t c hct
  obtain ⟨lsBF, hBF_proof, hBF_nil, hBF_len, hBF_w⟩ :=
    bruteforce_resolution_refutation k (fun _ ↦ m) (fun _ ↦ hm)
  let f : BruteforceVar k (fun _ ↦ m) → ThresholdVar k m
    | .x ℓ i => .mapVar ℓ i
    | .y ℓ j => .extVar ℓ j
  have hf_inj : Function.Injective f := by
    intro a b h; cases a <;> cases b <;> cases h <;> rfl
  let lsBF' : List (Clause (ThresholdVar k m)) := lsBF.map (Clause.relabel f)
  have hBF'_proof : ResProof (φ ++ lsTuples) lsBF' := by
    refine (hBF_proof.relabel hf_inj).mono fun c hc ↦ ?_
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [mem_bruteforceFormula_iff] at hc₀
    rcases hc₀ with ⟨ℓ, rfl⟩ | ⟨ℓ, i, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨t, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (by
        simpa [Clause.relabel, f] using mem_thresholdFormula_y0 (m := m) ℓ))
    · exact List.mem_append_left _ (List.mem_append_left _ (by
        simpa [Clause.relabel, f] using mem_thresholdFormula_step ℓ i))
    · exact List.mem_append_left _ (List.mem_append_left _ (by
        simpa [Clause.relabel, f] using mem_thresholdFormula_yLast (m := m) ℓ))
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨t, by simp [allTuples], ?_⟩)
      simpa [Clause.relabel, List.map_map, Function.comp_def, f] using hg_mem t
  have hcomb : ResProof φ (lsBF' ++ lsTuples) := by
    have hgen : ∀ {ks}, ResProof (φ ++ lsTuples) ks → ResProof φ (ks ++ lsTuples) := by
      intro ks hks
      induction hks with
      | nil => exact hTuples_proof
      | mem _ hax ih =>
        rcases List.mem_append.1 hax with hφ | hT
        · exact ResProof.mem ih hφ
        · exact ResProof.weaken ih (List.mem_append_right _ hT) fun _ hl ↦ hl
      | weaken _ hm' hsub ih =>
        exact ResProof.weaken ih (List.mem_append_left lsTuples hm') hsub
      | resolvent v _ h1 h2 hp hn ih =>
        exact ResProof.resolvent v ih (List.mem_append_left lsTuples h1)
          (List.mem_append_left lsTuples h2) hp hn
    exact hgen hBF'_proof
  refine ⟨lsBF' ++ lsTuples, hcomb,
    List.mem_append_left _ (List.mem_map.2 ⟨[], hBF_nil, rfl⟩), ?_, ?_⟩
  · rw [List.length_append, List.length_map]
    have hprod : (∏ _i : Fin k, m) = m ^ k := by simp
    rw [hprod] at hBF_len
    nlinarith
  · intro c hc
    rcases List.mem_append.1 hc with h1 | h2
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
      have hfin : (c₀.relabel f).toFinset = c₀.toFinset.image (Prod.map f id) := by
        ext ⟨v, b⟩; simp [Clause.relabel]
      calc (c₀.relabel f).width = (c₀.toFinset.image (Prod.map f id)).card := by
            rw [Clause.width, hfin]
        _ ≤ c₀.toFinset.card := Finset.card_image_le
        _ ≤ max 3 (k + 1) := hBF_w c₀ hc₀
    · exact hTuples_w c h2

/-! ### Definition 4.6 and Proposition 4.7: Relativization and Resolution Upper Bound -/

/-- Variables of the `k`-relativization of a symmetric formula over `Fin m × Aux`
(Definition 4.6, `def:relativization`):
* `thr v`: threshold variables `gᵢ, v_{ℓ, i}, y_{ℓ, j}` of `THR_k(g₁, ..., gₘ)`;
* `base i a`: base formula variables indexed by `i ∈ Fin m` and `a : Aux`. -/
inductive RelVar (k m : ℕ) (Aux : Type*) : Type _ where
  | thr (v : ThresholdVar k m)
  | base (i : Fin m) (a : Aux)
  deriving DecidableEq

/-- Equivalence packaging `RelVar k m Aux` as `ThresholdVar k m ⊕ (Fin m × Aux)`. -/
@[expose] def RelVar.equivSum (k m : ℕ) (Aux : Type*) :
    RelVar k m Aux ≃ ThresholdVar k m ⊕ (Fin m × Aux) where
  toFun
    | .thr v => Sum.inl v
    | .base i a => Sum.inr (i, a)
  invFun
    | Sum.inl v => .thr v
    | Sum.inr (i, a) => .base i a
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | ⟨_, _⟩ <;> rfl

instance RelVar.instFintype (k m : ℕ) (Aux : Type*) [Fintype Aux] : Fintype (RelVar k m Aux) :=
  Fintype.ofEquiv _ (RelVar.equivSum k m Aux).symm

theorem RelVar.card_eq (k m : ℕ) (Aux : Type*) [Fintype Aux] :
    Fintype.card (RelVar k m Aux) = m + k * (2 * m + 1) + m * Fintype.card Aux := by
  rw [Fintype.card_congr (RelVar.equivSum k m Aux), Fintype.card_sum, ThresholdVar.card_eq,
    Fintype.card_prod, Fintype.card_fin]

/-- The domain index `i ∈ Fin m` mentioned by a variable of the relativized formula (`none` for
threshold/guard variables, `some i` for base variables `(i, a)`). -/
@[expose] def relDom {k m : ℕ} {Aux : Type*} : RelVar k m Aux → Option (Fin m)
  | .thr _ => none
  | .base i _ => some i

@[simp] theorem relDom_thr {k m : ℕ} {Aux : Type*} (u : ThresholdVar k m) :
    relDom (RelVar.thr (Aux := Aux) u) = none := rfl

@[simp] theorem relDom_base {k m : ℕ} {Aux : Type*} (i : Fin m) (a : Aux) :
    relDom (RelVar.base (k := k) i a) = some i := rfl

/-- Guarded version of a base clause `c ∈ F[m]`: prepends `¬gᵢ` for every domain index `i`
mentioned by `c`. -/
@[expose] noncomputable def guardClause {k m : ℕ} {Aux : Type*} (c : Clause (Fin m × Aux)) :
    Clause (RelVar k m Aux) :=
  ((clauseDomIndices c).toList.map fun i ↦ (RelVar.thr (.guard i), false)) ++
    c.relabel (fun v ↦ RelVar.base v.1 v.2)

theorem guardClause_eq_append {k m : ℕ} {Aux : Type*} (c : Clause (Fin m × Aux)) :
    guardClause (k := k) c =
      ((clauseDomIndices c).toList.map fun i ↦ (RelVar.thr (.guard i), false)) ++
        c.relabel (fun v ↦ RelVar.base v.1 v.2) := by
  rfl

/-- **Definition 4.6 (`def:relativization`)**: The `k`-relativization of a CNF formula
`φ : CNF (Fin m × Aux)` over domain `Fin m`. -/
@[expose] noncomputable def relativize (k m : ℕ) {Aux : Type*} (φ : CNF (Fin m × Aux)) :
    CNF (RelVar k m Aux) :=
  (thresholdFormula k m).relabel RelVar.thr ++ φ.map (guardClause (k := k))

theorem mem_relativize_iff {k m : ℕ} {Aux : Type*} {φ : CNF (Fin m × Aux)}
    {c : Clause (RelVar k m Aux)} :
    c ∈ relativize k m φ ↔
      c ∈ (thresholdFormula k m).relabel RelVar.thr ∨ c ∈ φ.map (guardClause (k := k)) := by
  unfold relativize
  exact List.mem_append

theorem relativize_length_le (k m : ℕ) {Aux : Type*} (φ : CNF (Fin m × Aux)) :
    (relativize k m φ).length ≤ k * k * m + 2 * k * m + 2 * k + φ.length := by
  unfold relativize CNF.relabel
  rw [List.length_append, List.length_map, List.length_map]
  have := thresholdFormula_length_le k m
  omega

/-- Every clause of `relativize k m φ` has width at most `max 3 (w_c + w_dom)` when every clause
of `φ` has width `≤ w_c` and mentions at most `w_dom` domain indices. -/
theorem relativize_width_le {k m w_c w_dom : ℕ} {Aux : Type*} [DecidableEq Aux]
    {φ : CNF (Fin m × Aux)}
    (hwc : ∀ c ∈ φ, c.width ≤ w_c)
    (hwd : ∀ c ∈ φ, (clauseDomIndices c).card ≤ w_dom)
    {c : Clause (RelVar k m Aux)} (hc : c ∈ relativize k m φ) :
    c.width ≤ max 3 (w_c + w_dom) := by
  unfold relativize at hc
  rcases List.mem_append.1 hc with h1 | h2
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
    have hfin : (c₀.relabel (RelVar.thr (Aux := Aux))).toFinset =
        c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Aux)) id) := by
      ext ⟨v, b⟩; simp [Clause.relabel]
    calc (c₀.relabel (RelVar.thr (Aux := Aux))).width
        = (c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Aux)) id)).card := by
            rw [Clause.width, hfin]
      _ ≤ c₀.toFinset.card := Finset.card_image_le
      _ ≤ 3 := thresholdFormula_width_le_three hc₀
      _ ≤ max 3 (w_c + w_dom) := le_max_left _ _
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h2
    unfold guardClause Clause.width
    rw [List.toFinset_append]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (((clauseDomIndices c₀).toList.map fun i ↦
        (RelVar.thr (k := k) (Aux := Aux) (.guard i), false)).toFinset).card ≤ w_dom :=
      (List.toFinset_card_le _).trans (by simp [hwd c₀ hc₀])
    have hfin : (c₀.relabel (fun v ↦ RelVar.base (k := k) v.1 v.2)).toFinset =
        c₀.toFinset.image (Prod.map (fun v ↦ RelVar.base (k := k) v.1 v.2) id) := by
      ext ⟨v, b⟩; simp [Clause.relabel]
    have h2 : (c₀.relabel (fun v ↦ RelVar.base (k := k) v.1 v.2)).toFinset.card ≤ w_c := by
      rw [hfin]
      exact Finset.card_image_le.trans (hwc c₀ hc₀)
    omega

/-- **Proposition 4.7 (`stm:relupperbound`)**: If `φ_m` contains a copy of `φ_k` on every
`k`-subset `D ⊆ Fin m`, and `φ_k` has a resolution refutation of size `S` and width `w`, then
`relativize k m φ_m` has a resolution refutation of size at most
`(S + 1) * m.choose k + (12 * k + 3) * m ^ k` and width at most `max (w + k) (max 3 (k + 1))`
(which equals `w + k` whenever `w ≥ 2` and `k ≥ 1`). -/
theorem relativized_resolution_upper_bound {k m S w : ℕ} {Aux : Type*} [DecidableEq Aux]
    (hk : 1 ≤ k) (hm : 1 ≤ m)
    {φ_k : CNF (Fin k × Aux)} {φ_m : CNF (Fin m × Aux)}
    (hcopy : ∀ (ι : Fin k ↪ Fin m), ∀ c ∈ φ_k, c.relabel (Prod.map ι id) ∈ φ_m)
    (href : ResRefutableInSizeWidth φ_k S w) :
    ResRefutableInSizeWidth (relativize k m φ_m)
      ((S + 1) * m.choose k + (12 * k + 3) * m ^ k) (max (w + k) (max 3 (k + 1))) := by
  obtain ⟨ls₀, hls₀_proof, hls₀_nil, hls₀_len, hls₀_w⟩ := href
  have hguard_deriv : ∀ D ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
      ∃ ls : List (Clause (RelVar k m Aux)),
        ResProof (relativize k m φ_m) ls ∧
        (guardNegClause (k := k) D).relabel RelVar.thr ∈ ls ∧
        ls.length ≤ S + 1 ∧ ∀ c ∈ ls, c.width ≤ w + k := by
    intro D hD
    have hDcard : D.card = k := (Finset.mem_powersetCard.1 hD).2
    let eD : Fin k ≃ ↥D := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hDcard])).symm
    let ι : Fin k ↪ Fin m := ⟨fun r ↦ (eD r).1, fun a b h ↦ eD.injective (Subtype.ext h)⟩
    let emb : Fin k × Aux → RelVar k m Aux := fun v ↦ RelVar.base (ι v.1) v.2
    have hemb_inj : Function.Injective emb := by
      intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
      injection h with h1 h2
      exact Prod.ext (ι.injective h1) h2
    let ρ : RelVar k m Aux → Option Bool
      | .thr (.guard i) => if i ∈ D then some true else none
      | _ => none
    let A : Clause (RelVar k m Aux) := (guardNegClause (k := k) D).relabel RelVar.thr
    have hA : ∀ l : Literal (RelVar k m Aux), l ∈ A ↔ ∃ b, ρ l.1 = some b ∧ l.2 = !b := by
      intro ⟨v, b⟩
      simp only [A, guardNegClause, Clause.relabel, List.map_map, Function.comp_def, List.mem_map,
        Finset.mem_toList]
      constructor
      · rintro ⟨i, hi, hpair⟩
        cases hpair
        exact ⟨true, by simp [ρ, hi], rfl⟩
      · rintro ⟨b', hρ, rfl⟩
        cases v with
        | base _ _ => simp [ρ] at hρ
        | thr tv =>
          cases tv with
          | guard i =>
            by_cases hi : i ∈ D
            · simp only [ρ, hi, ↓reduceIte, Option.some.injEq] at hρ
              subst hρ
              exact ⟨i, hi, rfl⟩
            · simp [ρ, hi] at hρ
          | mapVar _ _ => simp [ρ] at hρ
          | extVar _ _ => simp [ρ] at hρ
    let domV : Finset (RelVar k m Aux) := D.image fun i ↦ RelVar.thr (.guard i)
    have hdomV_card : domV.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl), hDcard]
    have hAw : A.width ≤ domV.card := by
      rw [hdomV_card]
      exact (List.toFinset_card_le _).trans (by simp [A, guardNegClause, Clause.relabel, hDcard])
    let ls' : List (Clause (RelVar k m Aux)) := ls₀.map (Clause.relabel emb)
    have hls'_proof : ResProof ((relativize k m φ_m).restrictBy ρ) ls' := by
      refine (hls₀_proof.relabel hemb_inj).mono fun c hc ↦ ?_
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      let c₁ : Clause (Fin m × Aux) := c₀.relabel (Prod.map ι id)
      have hc₁ : c₁ ∈ φ_m := hcopy ι c₀ hc₀
      have hguard_mem : guardClause (k := k) c₁ ∈ relativize k m φ_m :=
        List.mem_append_right _ (List.mem_map.2 ⟨c₁, hc₁, rfl⟩)
      have hdom_sub : clauseDomIndices c₁ ⊆ D := by
        intro i hi
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
        obtain ⟨⟨⟨r, a⟩, b⟩, _, rfl⟩ := List.mem_map.1 hl
        exact (eD r).2
      have hnsat : ∀ l ∈ guardClause (k := k) c₁, ρ l.1 ≠ some l.2 := by
        intro l hl
        rcases List.mem_append.1 hl with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
          have hiD : i ∈ D := hdom_sub (Finset.mem_toList.1 hi)
          simp [ρ, hiD]
        · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h2
          simp [ρ]
      have hfilt : (guardClause (k := k) c₁).filter (fun l ↦ decide (ρ l.1 = none)) =
          c₀.relabel emb := by
        unfold guardClause
        rw [List.filter_append]
        have hleft : (((clauseDomIndices c₁).toList.map fun i ↦
            (RelVar.thr (.guard i), false)).filter fun l ↦ decide (ρ l.1 = none)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro l hl
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
          have hiD : i ∈ D := hdom_sub (Finset.mem_toList.1 hi)
          simp [ρ, hiD]
        have hright : ((c₁.relabel (fun v ↦ RelVar.base v.1 v.2)).filter
            fun l ↦ decide (ρ l.1 = none)) = c₀.relabel emb := by
          have hall : ∀ l ∈ c₁.relabel (fun v ↦ RelVar.base v.1 v.2),
              decide (ρ l.1 = none) = true := by
            intro l hl
            obtain ⟨v, _, rfl⟩ := List.mem_map.1 hl
            simp [ρ]
          rw [List.filter_eq_self.2 hall]
          simp [c₁, Clause.relabel, List.map_map, Function.comp_def, emb]
        rw [hleft, hright, List.nil_append]
      exact CNF.mem_restrictBy.2 ⟨guardClause (k := k) c₁, hguard_mem, hnsat, hfilt⟩
    have hls'_w : ∀ c ∈ ls', c.width ≤ w := by
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      have hfin : (c₀.relabel emb).toFinset = c₀.toFinset.image (Prod.map emb id) := by
        ext ⟨v, b⟩; simp [Clause.relabel]
      calc (c₀.relabel emb).width
          = (c₀.toFinset.image (Prod.map emb id)).card := by rw [Clause.width, hfin]
        _ ≤ c₀.toFinset.card := Finset.card_image_le
        _ ≤ w := hls₀_w c₀ hc₀
    obtain ⟨ls, hls_p, hls_A, hls_len, hls_w⟩ :=
      resolution_proof_weakening (dom := domV) hA hAw hls'_proof
        (List.mem_map.2 ⟨[], hls₀_nil, rfl⟩) (by simpa [ls'] using hls₀_len) hls'_w
    simp only [Clause.relabel, List.map_nil, List.append_nil] at hls_A
    rw [hdomV_card] at hls_w
    exact ⟨ls, hls_p, hls_A, hls_len, hls_w⟩
  choose g hg_proof hg_mem hg_len hg_w using hguard_deriv
  let allD : List (Finset (Fin m)) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin m))).toList
  let lsGuards : List (Clause (RelVar k m Aux)) :=
    allD.attach.flatMap fun D ↦ g D.1 (Finset.mem_toList.1 D.2)
  have hGuards_proof : ResProof (relativize k m φ_m) lsGuards :=
    ResProof.flatMap fun D _ ↦ hg_proof D.1 (Finset.mem_toList.1 D.2)
  have hGuards_len : lsGuards.length ≤ (S + 1) * m.choose k := by
    rw [List.length_flatMap]
    have hsum : ∀ (L : List { D // D ∈ allD }),
        (L.map fun D ↦ (g D.1 (Finset.mem_toList.1 D.2)).length).sum ≤ L.length * (S + 1) :=
      fun L ↦ by
        induction L with
        | nil => simp
        | cons D l ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hg_len D.1 (Finset.mem_toList.1 D.2)
          omega
    have hlen : allD.attach.length = m.choose k := by
      simp [allD, Finset.card_powersetCard]
    have h1 := hsum allD.attach
    rw [hlen] at h1
    nlinarith
  have hGuards_w : ∀ c ∈ lsGuards, c.width ≤ w + k := by
    intro c hc
    obtain ⟨D, _, hcD⟩ := List.mem_flatMap.1 hc
    exact hg_w D.1 (Finset.mem_toList.1 D.2) c hcD
  obtain ⟨lsThr, hThr_proof, hThr_nil, hThr_len, hThr_w⟩ :=
    thresholdFormula_resolution_refutation hk hm
  have hthr_inj : Function.Injective (RelVar.thr (k := k) (m := m) (Aux := Aux)) := by
    intro a b h; cases h; rfl
  let lsThr' : List (Clause (RelVar k m Aux)) := lsThr.map (Clause.relabel RelVar.thr)
  have hThr'_proof : ResProof (relativize k m φ_m ++ lsGuards) lsThr' := by
    refine (hThr_proof.relabel hthr_inj).mono fun c hc ↦ ?_
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rcases List.mem_append.1 hc₀ with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨c₀, h1, rfl⟩))
    · obtain ⟨D, hD, rfl⟩ := List.mem_map.1 h2
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨D, hD⟩, List.mem_attach _ _, ?_⟩)
      exact hg_mem D (Finset.mem_toList.1 hD)
  have hcomb : ResProof (relativize k m φ_m) (lsThr' ++ lsGuards) := by
    have hgen : ∀ {ks}, ResProof (relativize k m φ_m ++ lsGuards) ks →
        ResProof (relativize k m φ_m) (ks ++ lsGuards) := by
      intro ks hks
      induction hks with
      | nil => exact hGuards_proof
      | mem _ hax ih =>
        rcases List.mem_append.1 hax with hφ | hG
        · exact ResProof.mem ih hφ
        · exact ResProof.weaken ih (List.mem_append_right _ hG) fun _ hl ↦ hl
      | weaken _ hm' hsub ih =>
        exact ResProof.weaken ih (List.mem_append_left lsGuards hm') hsub
      | resolvent v _ h1 h2 hp hn ih =>
        exact ResProof.resolvent v ih (List.mem_append_left lsGuards h1)
          (List.mem_append_left lsGuards h2) hp hn
    exact hgen hThr'_proof
  refine ⟨lsThr' ++ lsGuards, hcomb,
    List.mem_append_left _ (List.mem_map.2 ⟨[], hThr_nil, rfl⟩), ?_, ?_⟩
  · rw [List.length_append, List.length_map]
    omega
  · intro c hc
    rcases List.mem_append.1 hc with h1 | h2
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 h1
      have hfin : (c₀.relabel (RelVar.thr (Aux := Aux))).toFinset =
          c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Aux)) id) := by
        ext ⟨v, b⟩; simp [Clause.relabel]
      calc (c₀.relabel (RelVar.thr (Aux := Aux))).width
          = (c₀.toFinset.image (Prod.map (RelVar.thr (Aux := Aux)) id)).card := by
              rw [Clause.width, hfin]
        _ ≤ c₀.toFinset.card := Finset.card_image_le
        _ ≤ max 3 (k + 1) := hThr_w c₀ hc₀
        _ ≤ max (w + k) (max 3 (k + 1)) := le_max_right _ _
    · exact (hGuards_w c h2).trans (le_max_left _ _)

end Papers.arxiv_1504_01656
