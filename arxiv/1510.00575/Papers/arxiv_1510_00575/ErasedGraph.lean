module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Deprez, Mario V. Wüthrich,
   "Construction of Directed Assortative Configuration Graphs", arXiv:1510.00575v2,
   https://arxiv.org/abs/1510.00575v2. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1510_00575.Model
public import Papers.arxiv_1510_00575.CopulaAssortativity
public import Papers.arxiv_1510_00575.Algorithm
public import Papers.arxiv_1510_00575.Acceptance
public import Papers.arxiv_1510_00575.Errata
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erased Configuration Graph: Permutation Counting and Step 4 Expectation Bounds

This module formalizes exact permutation slot-counting identities and the conditional expectation
bounds for self-loops and excess parallel edges in the Step 4 configuration pairing of
*Construction of Directed Assortative Configuration Graphs* (`arXiv:1510.00575v2` by Philippe Deprez
and Mario V. Wüthrich):

1. **Exact permutation slot-counting**: single-slot and two-slot counting identities and uniform
   probabilities on `Equiv.Perm (Fin n)` (`card_filter_perm_apply_mem`,
   `uniformPMF_perm_measureReal_apply_mem`, `card_filter_perm_apply_pair_mem`,
   `uniformPMF_perm_measureReal_apply_pair_mem`).
2. **Lemma 5.1 Step 4 conditional bounds (`Final.tex:1280–1388`)**:
   uniform upper bounds on the conditional expectations of `selfLoopCount` and `multipleEdgeCount`
   in `step4MultiDigraph` given an accepted Step 1 configuration `(nc, ec)` in $A_N$
   (`step4_cond_expected_selfLoop_le`, `step4_cond_expected_multipleEdge_le`).

## Main declarations

- `card_filter_perm_apply_mem`, `uniformPMF_perm_measureReal_apply_mem`,
  `card_filter_perm_apply_pair_mem`, `uniformPMF_perm_measureReal_apply_pair_mem`
- `step4_cond_expected_selfLoop_le`, `step4_cond_expected_multipleEdge_le`

## Source correspondence

- `Final.tex`:
  - Section 5, Lemma 5.1 (lines 1280–1388): conditional expectation bounds for
    self-loops and multiple edges in the Step 4 random stub pairing (using the positive-support
    denominator `erratum1SupportMin` from `Errata.lean` and bounding Step 2 artificial edges
    outside `erratum1Support` separately via `card_edges_outside_erratum1Support_le`).
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_1510_00575

section PermutationCounting

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

local instance instDiscreteMeasurableSpacePerm (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

private lemma card_filter_perm_apply_zero_eq {m : ℕ} (y₀ : Fin (m + 1)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π 0 = y₀).card = m ! := by
  refine (Finset.card_equiv (t := Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦
      p.1 = y₀) Equiv.Perm.decomposeFin fun π ↦ ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply π]
    rw [Equiv.Perm.decomposeFin_symm_apply_zero]
  · have hprod : (Finset.univ.filter fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦ p.1 = y₀) =
        ({y₀} : Finset (Fin (m + 1))) ×ˢ Finset.univ := by
      ext ⟨x, e⟩; simp [eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]

private lemma card_filter_perm_apply_eq {m : ℕ} (x₀ y₀ : Fin (m + 1)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π x₀ = y₀).card = m ! := by
  let e : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
    Equiv.mulRight (Equiv.swap 0 x₀)
  refine (Finset.card_equiv (t := Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
      π' 0 = y₀) e fun π ↦ ?_).trans (card_filter_perm_apply_zero_eq y₀)
  simp [e]

/-- Exact single-slot permutation count: the number of permutations in `Equiv.Perm (Fin n)`
mapping `x₀` into `S` is `S.card * (n - 1)!` when `0 < n`. -/
theorem card_filter_perm_apply_mem {n : ℕ} (hn : 0 < n)
    (x₀ : Fin n) (S : Finset (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π x₀ ∈ S).card = S.card * (n - 1)! := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have heq : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π x₀ ∈ S) =
      S.biUnion fun y₀ ↦ Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦ π x₀ = y₀ := by
    ext π; simp
  rw [heq, Finset.card_biUnion]
  · simp [card_filter_perm_apply_eq]
  · intro y₁ _ y₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro π h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

private lemma sum_uniformPMF_perm_apply_mem {n : ℕ} (hn : 0 < n)
    (x₀ : Fin n) (S : Finset (Fin n)) :
    (∑ π : Equiv.Perm (Fin n),
      (uniformPMF (Equiv.Perm (Fin n)) π).toReal *
        if π x₀ ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) / (n : ℝ) := by
  classical
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp only [uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, nsmul_eq_mul, card_filter_perm_apply_mem hn x₀ S, Fintype.card_perm,
    Fintype.card_fin]
  have hfac : n ! = n * (n - 1)! := (Nat.mul_factorial_pred hn.ne').symm
  rw [hfac]
  push_cast
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfacR : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hnR, hfacR]

/-- Uniform single-slot permutation probability: under `uniformPMF (Equiv.Perm (Fin n))`, the
probability that `π x₀ ∈ S` is `S.card / n` when `0 < n`. -/
theorem uniformPMF_perm_measureReal_apply_mem {n : ℕ}
    (hn : 0 < n) (x₀ : Fin n) (S : Finset (Fin n)) :
    (uniformPMF (Equiv.Perm (Fin n))).toMeasure.real
        {π : Equiv.Perm (Fin n) | π x₀ ∈ S} = (S.card : ℝ) / (n : ℝ) := by
  classical
  rw [pmf_measureReal_eq_sum, Finset.sum_filter]
  have hcongr : (∑ π : Equiv.Perm (Fin n),
      if π ∈ {π : Equiv.Perm (Fin n) | π x₀ ∈ S} then
        (uniformPMF (Equiv.Perm (Fin n)) π).toReal
      else 0) =
      ∑ π : Equiv.Perm (Fin n),
        (uniformPMF (Equiv.Perm (Fin n)) π).toReal * if π x₀ ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun π _ ↦ by
      by_cases hπ : π x₀ ∈ S <;> simp [hπ]
  rw [hcongr, sum_uniformPMF_perm_apply_mem hn x₀ S]

private lemma card_filter_perm_apply_zero_one_eq {m : ℕ} :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 2)) ↦ π 0 = 0 ∧ π 1 = 1).card = m ! := by
  refine (Finset.card_equiv
    (t := Finset.univ.filter fun p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ↦
      p.1 = 0 ∧ p.2 0 = 0) Equiv.Perm.decomposeFin fun π ↦ ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply π]
    rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one]
    constructor
    · rintro ⟨h0, h1⟩
      rw [h0, Equiv.swap_self, Equiv.refl_apply, ← Fin.succ_zero_eq_one] at h1
      exact ⟨h0, Fin.succ_injective _ h1⟩
    · rintro ⟨h0, he0⟩
      rw [h0, he0, Equiv.swap_self, Equiv.refl_apply, Fin.succ_zero_eq_one]
      exact ⟨rfl, rfl⟩
  · have hprod : (Finset.univ.filter fun p : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ↦
        p.1 = 0 ∧ p.2 0 = 0) =
        ({(0 : Fin (m + 2))} ×ˢ
          Finset.univ.filter fun e : Equiv.Perm (Fin (m + 1)) ↦ e 0 = 0) := by
      ext ⟨p, e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
    rw [hprod, Finset.card_product, Finset.card_singleton, one_mul,
      card_filter_perm_apply_zero_eq]

private lemma exists_perm_zero_one_eq {m : ℕ} {x₁ x₂ : Fin (m + 2)} (hx : x₁ ≠ x₂) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = x₁ ∧ σ 1 = x₂ := by
  let σ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 x₁
  let σ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 (σ₁.symm x₂)
  refine ⟨σ₁ * σ₂, ?_, ?_⟩
  · have hne : σ₁.symm x₂ ≠ 0 := by
      intro h0
      have : x₂ = σ₁ 0 := (Equiv.symm_apply_eq σ₁).mp h0
      rw [Equiv.swap_apply_left] at this
      exact hx this.symm
    have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
    simp only [σ₁, σ₂, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h01 hne.symm, Equiv.swap_apply_left]
  · simp [σ₁, σ₂]

private lemma card_filter_perm_apply_pair_eq {m : ℕ}
    {x₁ x₂ y₁ y₂ : Fin (m + 2)} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 2)) ↦ π x₁ = y₁ ∧ π x₂ = y₂).card = m ! := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one_eq hx
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_zero_one_eq hy
  let e : Equiv.Perm (Fin (m + 2)) ≃ Equiv.Perm (Fin (m + 2)) :=
    (Equiv.mulLeft τ.symm).trans (Equiv.mulRight σ)
  refine (Finset.card_equiv (t := Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 2)) ↦
      π' 0 = 0 ∧ π' 1 = 1) e fun π ↦ ?_).trans card_filter_perm_apply_zero_one_eq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.trans_apply,
    Equiv.coe_mulLeft, Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply,
    hσ0, hσ1, Equiv.symm_apply_eq]
  rw [hτ0, hτ1]

/-- Exact two-slot permutation count: for distinct `x₁ ≠ x₂` and `2 ≤ n`, the number of
permutations in `Equiv.Perm (Fin n)` mapping both `x₁` and `x₂` into `S` is
`S.card * (S.card - 1) * (n - 2)!`. -/
theorem card_filter_perm_apply_pair_mem {n : ℕ} (hn : 2 ≤ n)
    {x₁ x₂ : Fin n} (hx : x₁ ≠ x₂) (S : Finset (Fin n)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π x₁ ∈ S ∧ π x₂ ∈ S).card =
      S.card * (S.card - 1) * (n - 2)! := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have heq : (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 2)) ↦ π x₁ ∈ S ∧ π x₂ ∈ S) =
      S.offDiag.biUnion fun p ↦
        Finset.univ.filter fun π : Equiv.Perm (Fin (m + 2)) ↦ π x₁ = p.1 ∧ π x₂ = p.2 := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_offDiag]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(π x₁, π x₂), ⟨h₁, h₂, fun h ↦ hx (π.injective h)⟩, rfl, rfl⟩
    · rintro ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂, _⟩, rfl, rfl⟩
      exact ⟨hy₁, hy₂⟩
  rw [heq, Finset.card_biUnion]
  · have hcongr : ∑ p ∈ S.offDiag,
        (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 2)) ↦ π x₁ = p.1 ∧ π x₂ = p.2).card =
        ∑ _p ∈ S.offDiag, m ! :=
      Finset.sum_congr rfl fun p hp ↦
        card_filter_perm_apply_pair_eq hx (Finset.mem_offDiag.mp hp).2.2
    rw [hcongr, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
    have hcard : S.card * S.card - S.card = S.card * (S.card - 1) := by
      rcases S.card with _ | c
      · simp
      · have h1 : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
          calc (c + 1) * (c + 1) - (c + 1) = ((c + 1) * c + (c + 1)) - (c + 1) := by ring
            _ = (c + 1) * c := Nat.add_sub_cancel _ _
        simpa using h1
    rw [hcard]
    rfl
  · intro p₁ _ p₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro π h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))

private lemma sum_uniformPMF_perm_apply_pair_mem {n : ℕ} (hn : 2 ≤ n)
    {x₁ x₂ : Fin n} (hx : x₁ ≠ x₂) (S : Finset (Fin n)) :
    (∑ π : Equiv.Perm (Fin n),
      (uniformPMF (Equiv.Perm (Fin n)) π).toReal *
        if π x₁ ∈ S ∧ π x₂ ∈ S then (1 : ℝ) else 0) =
      ((S.card : ℝ) * ((S.card : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp only [uniformPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, nsmul_eq_mul, card_filter_perm_apply_pair_mem hn hx S, Fintype.card_perm,
    Fintype.card_fin]
  have hn1 : 1 ≤ n := by omega
  have hfac1 : n ! = n * (n - 1)! := (Nat.mul_factorial_pred (by omega)).symm
  have hfac2 : (n - 1)! = (n - 1) * (n - 2)! := (Nat.mul_factorial_pred (by omega)).symm
  rw [hfac1, hfac2]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  · push_cast [Nat.cast_sub hn1, Nat.cast_sub hpos]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1R : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    have hfacR : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hnR, hn1R, hfacR]

/-- Uniform two-slot permutation probability: for distinct `x₁ ≠ x₂` and `2 ≤ n`, under
`uniformPMF (Equiv.Perm (Fin n))`, the probability that `π x₁ ∈ S ∧ π x₂ ∈ S` is
`(S.card * (S.card - 1)) / (n * (n - 1))`. -/
theorem uniformPMF_perm_measureReal_apply_pair_mem {n : ℕ}
    (hn : 2 ≤ n) {x₁ x₂ : Fin n} (hx : x₁ ≠ x₂) (S : Finset (Fin n)) :
    (uniformPMF (Equiv.Perm (Fin n))).toMeasure.real
        {π : Equiv.Perm (Fin n) | π x₁ ∈ S ∧ π x₂ ∈ S} =
      ((S.card : ℝ) * ((S.card : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  rw [pmf_measureReal_eq_sum, Finset.sum_filter]
  have hcongr : (∑ π : Equiv.Perm (Fin n),
      if π ∈ {π : Equiv.Perm (Fin n) | π x₁ ∈ S ∧ π x₂ ∈ S} then
        (uniformPMF (Equiv.Perm (Fin n)) π).toReal
      else 0) =
      ∑ π : Equiv.Perm (Fin n),
        (uniformPMF (Equiv.Perm (Fin n)) π).toReal *
          if π x₁ ∈ S ∧ π x₂ ∈ S then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun π _ ↦ by
      by_cases hπ : π x₁ ∈ S ∧ π x₂ ∈ S <;> simp [hπ]
  rw [hcongr, sum_uniformPMF_perm_apply_pair_mem hn hx S]

private lemma sum_prodPMF_coord_indicator {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (i : I) (g : α i → ℝ) :
    (∑ x : ∀ j, α j, (ProbabilityTheory.prodPMF μ x).toReal * g (x i)) =
      ∑ a : α i, (μ i a).toReal * g a := by
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := α) i]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ xo : ProbabilityTheory.OtherTypes α i,
      (ProbabilityTheory.prodPMF μ (ProbabilityTheory.extendProfile i a xo)).toReal *
        g (ProbabilityTheory.extendProfile i a xo i) =
      (μ i a).toReal * g a *
        (ProbabilityTheory.prodPMF (fun j : {j : I // j ≠ i} ↦ μ j.1) xo).toReal := fun xo ↦ by
    rw [ProbabilityTheory.extendProfile_self, ProbabilityTheory.toReal_prodPMF_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ProbabilityTheory.extendProfile_self]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        (μ j (ProbabilityTheory.extendProfile i a xo j)).toReal) =
        (ProbabilityTheory.prodPMF (fun j : {j : I // j ≠ i} ↦ μ j.1) xo).toReal := by
      rw [ProbabilityTheory.toReal_prodPMF_apply,
        Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [ProbabilityTheory.extendProfile_ne j.2]
    rw [hrest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (ProbabilityTheory.prodPMF fun j : {j : I // j ≠ i} ↦ μ j.1).sum_toReal_eq_one, mul_one]

end PermutationCounting

section ExpectedLoopsAndMultiEdges

private lemma step4MultiDigraph_src {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j)))
    (e : Fin (step2EdgeCount edgeChoices)) :
    (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
      let k := (step2EdgeType hJ hK edgeChoices e).1
      pairedVertex (step3OutDeg δ N nodeChoices edgeChoices) (step2OutCount edgeChoices)
        (hAcc.step3OutDeg_stub_balance hN) k
        (σ k (pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK edgeChoices e').1)
          (step2OutCount edgeChoices) (card_filter_step2EdgeType_fst hJ hK edgeChoices) e)) :=
  rfl

private lemma step4MultiDigraph_tgt {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nodeChoices : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {edgeChoices : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nodeChoices edgeChoices)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount edgeChoices k)))
    (τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount edgeChoices j)))
    (e : Fin (step2EdgeCount edgeChoices)) :
    (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e =
      let j := (step2EdgeType hJ hK edgeChoices e).2
      pairedVertex (step3InDeg δ N nodeChoices edgeChoices) (step2InCount edgeChoices)
        (hAcc.step3InDeg_stub_balance hN) j
        (τ j (pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK edgeChoices e').2)
          (step2InCount edgeChoices) (card_filter_step2EdgeType_snd hJ hK edgeChoices) e)) :=
  rfl

private noncomputable def step3InClass {J K : ℕ}
    (δ : ℝ) (N : ℕ) {M : ℕ}
    (nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1))
    (ec : Fin M → Fin K × Fin J) (j : Fin J) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun v : Fin N ↦ step3InDeg δ N nc ec v = j.val + 1

private lemma card_step3InClass_ge_nInMinus {J K : ℕ}
    {δ : ℝ} {N M : ℕ}
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (j : Fin J) :
    nInMinus nc j ≤ (step3InClass δ N nc ec j).card := by
  classical
  have hN' := NPrime_le J K δ N
  refine Finset.card_le_card_of_injOn (fun v : Fin (NPrime J K δ N) ↦ Fin.castLE hN' v)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ Fin.castLE_injective hN' h)
  have hv' : (nc ⟨(Fin.castLE hN' v).val, v.isLt⟩).1 = j.succ :=
    (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
  simp only [step3InClass, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [step3InDeg_lt nc ec v.isLt, hv', Fin.val_succ]

private lemma card_step3InClass_ge_supportMin {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N M : ℕ}
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec)
    {j : Fin J} (hj : j ∈ erratum1Support P) (hpos : 1 ≤ (step3InClass δ N nc ec j).card) :
    max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) ≤
      ((step3InClass δ N nc ec j).card : ℝ) := by
  refine max_le (by exact_mod_cast hpos) ?_
  have hmin : erratum1SupportMin P δ N (erratum1Support_nonempty hPQ) ≤
      inMarginalP P j.succ * (NPrime J K δ N : ℝ) - inMarginalP P j.succ * (N : ℝ) ^ δ / 2 :=
    Finset.inf'_le _ hj
  have hn : (nInMinus nc j : ℝ) ≤ ((step3InClass δ N nc ec j).card : ℝ) :=
    Nat.cast_le.mpr (card_step3InClass_ge_nInMinus j)
  linarith [hAcc.nInMinus_ge j]

private lemma step2InCount_eq_zero_of_inMarginalP_eq_zero {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec)
    {j : Fin J} (hj0 : inMarginalP P j.succ = 0) (hjval : j.val ≠ 0) :
    step2InCount ec j = 0 := by
  have he := (hAcc.2 j).2
  rw [hj0, zero_mul, sub_zero, zero_mul, zero_div, abs_nonpos_iff, Nat.cast_eq_zero] at he
  rw [step2InCount_def]
  simp [he, hjval]

private lemma card_edges_outside_erratum1Support_le {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ}
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec) :
    (Finset.univ.filter fun e : Fin (step2EdgeCount ec) ↦
      (step2EdgeType hJ hK ec e).2 ∉ erratum1Support P).card ≤ K ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun e : Fin (step2EdgeCount ec) ↦
      (step2EdgeType hJ hK ec e).2 ∉ erratum1Support P) ⊆
      Finset.univ.filter fun e : Fin (step2EdgeCount ec) ↦
        (step2EdgeType hJ hK ec e).2 = ⟨0, hJ⟩ := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_erratum1Support_iff,
      not_lt] at he ⊢
    have hj0 : inMarginalP P (step2EdgeType hJ hK ec e).2.succ = 0 :=
      le_antisymm he (inMarginalP_nonneg P _)
    by_contra hne
    have hjval : (step2EdgeType hJ hK ec e).2.val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
    have hcnt0 := step2InCount_eq_zero_of_inMarginalP_eq_zero hAcc hj0 hjval
    have hmem : e ∈ Finset.univ.filter fun e' ↦
        (step2EdgeType hJ hK ec e').2 = (step2EdgeType hJ hK ec e).2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hpos : 0 < step2InCount ec (step2EdgeType hJ hK ec e).2 := by
      rw [← card_filter_step2EdgeType_snd hJ hK ec]
      exact Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  by_cases hp0 : inMarginalP P (⟨0, hJ⟩ : Fin J).succ = 0
  · refine (Finset.card_le_card hsub).trans ?_
    rw [card_filter_step2EdgeType_snd hJ hK ec]
    have he0 := (hAcc.2 ⟨0, hJ⟩).2
    rw [hp0, zero_mul, sub_zero, zero_mul, zero_div, abs_nonpos_iff, Nat.cast_eq_zero] at he0
    rw [step2InCount_def]
    simp only [zero_add, one_mul, he0, ↓reduceIte]
    exact remOutTotal_le ec
  · have hppos : 0 < inMarginalP P (⟨0, hJ⟩ : Fin J).succ :=
      lt_of_le_of_ne (inMarginalP_nonneg P _) (Ne.symm hp0)
    have hcard0 : (Finset.univ.filter fun e : Fin (step2EdgeCount ec) ↦
        (step2EdgeType hJ hK ec e).2 ∉ erratum1Support P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ he
      have he0' :=
        Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
      rw [mem_erratum1Support_iff, he0'.2] at he
      exact he hppos
    omega

private lemma step2EdgeCount_le_mul {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec) :
    step2EdgeCount ec ≤ N * K := by
  let G := step4MultiDigraph hJ hK hN hAcc (fun _ ↦ 1) (fun _ ↦ 1)
  have hcard : step2EdgeCount ec = G.edgeCount := (Fintype.card_fin _).symm
  rw [hcard, ← G.sum_outDegree_eq_edgeCount]
  calc
    ∑ v : Fin N, G.outDegree v ≤ ∑ _v : Fin N, K :=
      Finset.sum_le_sum fun v _ ↦ by
        rw [step4MultiDigraph_outDegree]
        exact step3OutDeg_le δ N nc ec v
    _ = N * K := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma step4_cond_prob_selfLoop_le {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec)
    (e : Fin (step2EdgeCount ec)) :
    (∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
      ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
        (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
          if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0) ≤
      if (step2EdgeType hJ hK ec e).2 ∈ erratum1Support P then
        1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
      else 1 := by
  classical
  let j := (step2EdgeType hJ hK ec e).2
  let xIn := pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK ec e').2)
    (step2InCount ec) (card_filter_step2EdgeType_snd hJ hK ec) e
  have hinner : ∀ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
      (∑ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
        (inPairingPMF ec τ).toReal *
          if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0) ≤
      if j ∈ erratum1Support P then
        1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
      else 1 := by
    intro σ
    let v := (step4MultiDigraph hJ hK hN hAcc σ (fun _ ↦ 1)).src e
    let S := Finset.univ.filter fun y : Fin (step2InCount ec j) ↦
      pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
        (hAcc.step3InDeg_stub_balance hN) j y = v
    have heq_ind : ∀ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
        (if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0) =
        if τ j xIn ∈ S then (1 : ℝ) else 0 := fun τ ↦ by
      congr 1
      rw [step4MultiDigraph_src, step4MultiDigraph_tgt]
      dsimp only [S, v]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [step4MultiDigraph_src]
      dsimp only
      exact propext eq_comm
    simp_rw [heq_ind]
    change (∑ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
      (ProbabilityTheory.prodPMF
        (fun j' ↦ uniformPMF (Equiv.Perm (Fin (step2InCount ec j')))) τ).toReal *
        if τ j xIn ∈ S then (1 : ℝ) else 0) ≤ _
    rw [sum_prodPMF_coord_indicator
      (fun j' ↦ uniformPMF (Equiv.Perm (Fin (step2InCount ec j')))) j
      (fun π ↦ if π xIn ∈ S then (1 : ℝ) else 0)]
    by_cases hv : step3InDeg δ N nc ec v = j.val + 1
    · have hScard : S.card = j.val + 1 := by
        simpa [S, hv] using card_filter_pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
          (hAcc.step3InDeg_stub_balance hN) j v
      have hvMem : v ∈ step3InClass δ N nc ec j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hVpos : 1 ≤ (step3InClass δ N nc ec j).card := Finset.card_pos.mpr ⟨v, hvMem⟩
      have hbal : (j.val + 1) * (step3InClass δ N nc ec j).card = step2InCount ec j :=
        hAcc.step3InDeg_stub_balance hN j
      have hcnt_pos : 0 < step2InCount ec j := by
        rw [← hbal]; exact Nat.mul_pos (Nat.succ_pos _) hVpos
      rw [sum_uniformPMF_perm_apply_mem hcnt_pos xIn S, hScard, ← hbal]
      push_cast
      have hj_ne : ((j.val : ℝ) + 1) ≠ 0 := by positivity
      have hdiv :
          ((j.val : ℝ) + 1) /
            (((j.val : ℝ) + 1) * ((step3InClass δ N nc ec j).card : ℝ)) =
          1 / ((step3InClass δ N nc ec j).card : ℝ) := by
        field_simp [hj_ne]
      rw [hdiv]
      split_ifs with hj_supp
      · exact one_div_le_one_div_of_le (by positivity)
          (card_step3InClass_ge_supportMin hPQ hAcc hj_supp hVpos)
      · exact div_le_one_of_le₀ (by exact_mod_cast hVpos) (Nat.cast_nonneg _)
    · have hScard : S.card = 0 := by
        simpa [S, hv] using card_filter_pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
          (hAcc.step3InDeg_stub_balance hN) j v
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
      have hzero : (∑ π : Equiv.Perm (Fin (step2InCount ec j)),
          (uniformPMF (Equiv.Perm (Fin (step2InCount ec j))) π).toReal *
            if π xIn ∈ S then (1 : ℝ) else 0) = 0 := by
        simp [hSempty]
      rw [hzero]
      split_ifs <;> positivity
  calc
    (∑ σ, ∑ τ, (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
        if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0)
        = ∑ σ, (outPairingPMF ec σ).toReal *
            (∑ τ, (inPairingPMF ec τ).toReal *
              if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
                  (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ σ, (outPairingPMF ec σ).toReal *
          (if j ∈ erratum1Support P then
            1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
          else 1) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hinner σ) ENNReal.toReal_nonneg
    _ = if j ∈ erratum1Support P then
          1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
        else 1 := by
          rw [← Finset.sum_mul, (outPairingPMF ec).sum_toReal_eq_one, one_mul]

/-- Conditional expectation bound on the number of self-loops in `step4MultiDigraph` given an
accepted Step 1 configuration `(nc, ec)` in $A_N$. -/
theorem step4_cond_expected_selfLoop_le {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec) :
    (∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
      ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
        (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
          ((step4MultiDigraph hJ hK hN hAcc σ τ).selfLoopCount : ℝ)) ≤
      (K : ℝ) ^ 2 +
        (N : ℝ) * (K : ℝ) / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) := by
  classical
  have hcast : ∀ σ τ, ((step4MultiDigraph hJ hK hN hAcc σ τ).selfLoopCount : ℝ) =
      ∑ e : Fin (step2EdgeCount ec),
        if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0 := fun σ τ ↦ by
    rw [MultiDigraph.selfLoopCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]
  have hcomm3 :
      (∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
        ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
          ∑ e : Fin (step2EdgeCount ec),
            (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
              if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
                  (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0) =
      ∑ e : Fin (step2EdgeCount ec),
        ∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
          ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
            (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
              if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
                  (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0 := by
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  rw [hcomm3]
  have hswap : ∀ e : Fin (step2EdgeCount ec),
      (∑ σ, ∑ τ, (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
        if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0) ≤
      if (step2EdgeType hJ hK ec e).2 ∈ erratum1Support P then
        1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
      else 1 := fun e ↦ step4_cond_prob_selfLoop_le hJ hK hPQ hN hAcc e
  calc
    ∑ e : Fin (step2EdgeCount ec),
        ∑ σ, ∑ τ, (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
          if (step4MultiDigraph hJ hK hN hAcc σ τ).src e =
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e then (1 : ℝ) else 0
    _ ≤ ∑ e : Fin (step2EdgeCount ec),
          if (step2EdgeType hJ hK ec e).2 ∈ erratum1Support P then
            1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
          else 1 :=
          Finset.sum_le_sum fun e _ ↦ hswap e
    _ = ((Finset.univ.filter fun e : Fin (step2EdgeCount ec) ↦
          (step2EdgeType hJ hK ec e).2 ∈ erratum1Support P).card : ℝ) *
          (1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))) +
          ((Finset.univ.filter fun e : Fin (step2EdgeCount ec) ↦
            (step2EdgeType hJ hK ec e).2 ∉ erratum1Support P).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            mul_one, add_comm]
    _ ≤ ((N * K : ℕ) : ℝ) *
          (1 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))) +
          ((K ^ 2 : ℕ) : ℝ) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr
              ((Finset.card_filter_le _ _).trans (by
                simpa using step2EdgeCount_le_mul hJ hK hN hAcc))
          · exact Nat.cast_le.mpr (card_edges_outside_erratum1Support_le hJ hK hAcc)
    _ = (K : ℝ) ^ 2 +
          (N : ℝ) * (K : ℝ) / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) := by
          push_cast; ring

private lemma step4_cond_prob_same_tgt_le {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec)
    (σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)))
    {e₁ e₂ : Fin (step2EdgeCount ec)} (hne : e₁ ≠ e₂)
    (hj_eq : (step2EdgeType hJ hK ec e₁).2 = (step2EdgeType hJ hK ec e₂).2) :
    (∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
      (inPairingPMF ec τ).toReal *
        if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0) ≤
      if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
        2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
      else 2 := by
  classical
  let j := (step2EdgeType hJ hK ec e₁).2
  let W := step3InClass δ N nc ec j
  let x₁ := pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK ec e').2)
    (step2InCount ec) (card_filter_step2EdgeType_snd hJ hK ec) e₁
  let x₂ := Fin.cast (congrArg (step2InCount ec) hj_eq.symm)
    (pairedEdgeIdx (fun e' ↦ (step2EdgeType hJ hK ec e').2)
      (step2InCount ec) (card_filter_step2EdgeType_snd hJ hK ec) e₂)
  have hx_ne : x₁ ≠ x₂ :=
    pairedEdgeIdx_ne_of_ne (fun e' ↦ (step2EdgeType hJ hK ec e').2)
      (step2InCount ec) (card_filter_step2EdgeType_snd hJ hK ec) hne j rfl hj_eq.symm
  have hpoint : ∀ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
      (if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
          (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
        (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
          (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0) ≤
      ∑ w ∈ W, if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ = w ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ = w then (1 : ℝ) else 0 := by
    intro τ
    split_ifs with hcond
    · have hw : (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ ∈ W := by
        simp only [W, step3InClass, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [step4MultiDigraph_tgt]
        exact pairedVertex_deg _ _ _ _ _
      refine (Finset.single_le_sum (fun w _ ↦ by split_ifs <;> positivity) hw).trans' ?_
      simp [hcond.1]
    · exact Finset.sum_nonneg fun w _ ↦ by split_ifs <;> positivity
  have hw_bound : ∀ w ∈ W,
      (∑ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
        (inPairingPMF ec τ).toReal *
          if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ = w ∧
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ = w then (1 : ℝ) else 0) ≤
      2 / (W.card : ℝ) ^ 2 := by
    intro w hw
    let S := Finset.univ.filter fun y : Fin (step2InCount ec j) ↦
      pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
        (hAcc.step3InDeg_stub_balance hN) j y = w
    have hw_deg : step3InDeg δ N nc ec w = j.val + 1 := (Finset.mem_filter.mp hw).2
    have hScard : S.card = j.val + 1 := by
      simpa [S, hw_deg] using card_filter_pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
        (hAcc.step3InDeg_stub_balance hN) j w
    have heq_ind : ∀ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
        (if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ = w ∧
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ = w then (1 : ℝ) else 0) =
        if τ j x₁ ∈ S ∧ τ j x₂ ∈ S then (1 : ℝ) else 0 := by
      intro τ
      congr 1
      have hgen : ∀ (j' : Fin J) (hj' : j' = j) (y : Fin (step2InCount ec j')),
          pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
            (hAcc.step3InDeg_stub_balance hN) j' (τ j' y) =
          pairedVertex (step3InDeg δ N nc ec) (step2InCount ec)
            (hAcc.step3InDeg_stub_balance hN) j
            (τ j (Fin.cast (congrArg (step2InCount ec) hj') y)) := by
        rintro j' rfl y; rfl
      rw [step4MultiDigraph_tgt, step4MultiDigraph_tgt]
      dsimp only
      rw [hgen _ hj_eq.symm _]
      simp [S, x₁, x₂, j]
    simp_rw [heq_ind]
    change (∑ τ : ∀ j' : Fin J, Equiv.Perm (Fin (step2InCount ec j')),
      (ProbabilityTheory.prodPMF
        (fun j' ↦ uniformPMF (Equiv.Perm (Fin (step2InCount ec j')))) τ).toReal *
        if τ j x₁ ∈ S ∧ τ j x₂ ∈ S then (1 : ℝ) else 0) ≤ _
    rw [sum_prodPMF_coord_indicator
      (fun j' ↦ uniformPMF (Equiv.Perm (Fin (step2InCount ec j')))) j
      (fun π ↦ if π x₁ ∈ S ∧ π x₂ ∈ S then (1 : ℝ) else 0)]
    by_cases hj2 : 2 ≤ j.val + 1
    · have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hw⟩
      have hbal : (j.val + 1) * W.card = step2InCount ec j :=
        hAcc.step3InDeg_stub_balance hN j
      have hcnt2 : 2 ≤ step2InCount ec j := by
        rw [← hbal]; nlinarith
      rw [sum_uniformPMF_perm_apply_pair_mem hcnt2 hx_ne S, hScard, ← hbal]
      push_cast
      have hd_ge2 : (2 : ℝ) ≤ (j.val : ℝ) + 1 := by exact_mod_cast hj2
      have hw_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWpos
      set dR : ℝ := (j.val : ℝ) + 1
      set wR : ℝ := (W.card : ℝ)
      have hm_ge2 : (2 : ℝ) ≤ dR * wR := by nlinarith
      have hnum : dR * (dR - 1) ≤ dR ^ 2 := by nlinarith
      have hden : (dR * wR) ^ 2 ≤ 2 * (dR * wR * (dR * wR - 1)) := by nlinarith
      have hden_pos : 0 < dR * wR * (dR * wR - 1) := by nlinarith
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      calc
        dR * (dR - 1) * wR ^ 2 ≤ dR ^ 2 * wR ^ 2 :=
          mul_le_mul_of_nonneg_right hnum (sq_nonneg wR)
        _ = (dR * wR) ^ 2 := by ring
        _ ≤ 2 * (dR * wR * (dR * wR - 1)) := hden
    · have hj0 : j.val = 0 := by omega
      have hS1 : S.card = 1 := by omega
      have hzero : (∑ π : Equiv.Perm (Fin (step2InCount ec j)),
          (uniformPMF (Equiv.Perm (Fin (step2InCount ec j))) π).toReal *
            if π x₁ ∈ S ∧ π x₂ ∈ S then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun π _ ↦ ?_
        have hnot : ¬ (π x₁ ∈ S ∧ π x₂ ∈ S) := by
          rintro ⟨h1, h2⟩
          have heq_y : π x₁ = π x₂ := Finset.card_le_one.mp hS1.le _ h1 _ h2
          exact hx_ne (π.injective heq_y)
        simp [hnot]
      rw [hzero]
      positivity
  have hWpos : 1 ≤ W.card := by
    by_cases hneW : W.Nonempty
    · exact Finset.card_pos.mpr hneW
    · rw [Finset.not_nonempty_iff_eq_empty] at hneW
      have hbal := hAcc.step3InDeg_stub_balance hN j
      change (j.val + 1) * W.card = step2InCount ec j at hbal
      rw [hneW, Finset.card_empty, mul_zero] at hbal
      have hmem : e₁ ∈ Finset.univ.filter fun e' ↦ (step2EdgeType hJ hK ec e').2 = j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hpos : 0 < step2InCount ec j := by
        rw [← card_filter_step2EdgeType_snd hJ hK ec]
        exact Finset.card_pos.mpr ⟨e₁, hmem⟩
      omega
  calc
    (∑ τ, (inPairingPMF ec τ).toReal *
        if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0)
        ≤ ∑ τ, (inPairingPMF ec τ).toReal *
            ∑ w ∈ W, if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ = w ∧
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ = w then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hpoint τ) ENNReal.toReal_nonneg
    _ = ∑ w ∈ W, ∑ τ, (inPairingPMF ec τ).toReal *
          if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ = w ∧
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ = w then (1 : ℝ) else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _w ∈ W, 2 / (W.card : ℝ) ^ 2 := Finset.sum_le_sum hw_bound
    _ = 2 / (W.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hWR : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hWR]
    _ ≤ if j ∈ erratum1Support P then
          2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
        else 2 := by
          split_ifs with hj_supp
          · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (card_step3InClass_ge_supportMin hPQ hAcc hj_supp hWpos)
          · have hW1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWpos
            rw [div_le_iff₀ (by positivity)]
            linarith

/-- Conditional expectation bound on the number of excess parallel edges in `step4MultiDigraph`
given an accepted Step 1 configuration `(nc, ec)` in $A_N$. -/
theorem step4_cond_expected_multipleEdge_le {J K : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} {N M : ℕ} (hN : ValidGraphSize J K δ N)
    {nc : Fin (NPrime J K δ N) → Fin (J + 1) × Fin (K + 1)}
    {ec : Fin M → Fin K × Fin J} (hAcc : IsAccepted P δ N nc ec) :
    (∑ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
      ∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
        (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
          ((step4MultiDigraph hJ hK hN hAcc σ τ).multipleEdgeCount : ℝ)) ≤
      2 * (K : ℝ) ^ 3 +
        2 * (N : ℝ) * (K : ℝ) ^ 2 /
          max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) := by
  classical
  let E_all := step2EdgeCount ec
  have hmult_le : ∀ σ τ,
      ((step4MultiDigraph hJ hK hN hAcc σ τ).multipleEdgeCount : ℝ) ≤
      ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
        if (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ =
            (step4MultiDigraph hJ hK hN hAcc σ τ).src e₂ ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0 := by
    intro σ τ
    let G := step4MultiDigraph hJ hK hN hAcc σ τ
    have hnat : G.multipleEdgeCount ≤
        ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
          if G.src e₁ = G.src e₂ ∧ G.tgt e₁ = G.tgt e₂ ∧ G.src e₁ ≠ G.tgt e₁ then 1 else 0 := by
      have hterm : ∀ u : Fin N, ∀ v ∈ Finset.univ.filter (· ≠ u),
          G.multiplicity u v - 1 ≤
            ((Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v).offDiag).card := by
        intro u v _
        have hm_eq : (Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v).card =
            G.multiplicity u v := by
          rw [MultiDigraph.multiplicity_def]
          refine Finset.card_bij (fun (e : Fin E_all) _ ↦ (e : G.Edge))
            (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ _ _ h ↦ h)
            (fun e he ↦ ⟨(e : Fin E_all),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
        rw [Finset.offDiag_card, hm_eq]
        set m := G.multiplicity u v
        rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hm
        · simp [← h0]
        · rw [← Nat.mul_sub_one]
          simpa using Nat.mul_le_mul_right (m - 1) hm
      have hsum_uv : G.multipleEdgeCount ≤
          ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (· ≠ u),
            ((Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v).offDiag).card :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ hterm u v hv
      have hbi : ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (· ≠ u),
            ((Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v).offDiag).card =
          ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
            if G.src e₁ = G.src e₂ ∧ G.tgt e₁ = G.tgt e₂ ∧ G.src e₁ ≠ G.tgt e₁ then 1 else 0 := by
        have h1 : ∀ u : Fin N, ∀ v ∈ Finset.univ.filter (· ≠ u),
            ((Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v).offDiag).card =
            ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
              if G.src e₁ = u ∧ G.tgt e₁ = v ∧ G.src e₂ = u ∧ G.tgt e₂ = v then 1 else 0 := by
          intro u v _
          set s := Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v
          have hoff : s.offDiag.card = ∑ e₁ ∈ s, (s.erase e₁).card := by
            rw [Finset.offDiag_card,
              Finset.sum_congr rfl fun e₁ he₁ ↦ Finset.card_erase_of_mem he₁,
              Finset.sum_const, smul_eq_mul]
            rcases hc : s.card with _ | c
            · simp
            · have h1 : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
                calc (c + 1) * (c + 1) - (c + 1) = ((c + 1) * c + (c + 1)) - (c + 1) := by ring
                  _ = (c + 1) * c := Nat.add_sub_cancel _ _
              simpa using h1
          have hsum_s : ∑ e₁ ∈ s, (s.erase e₁).card =
              ∑ e₁ : Fin E_all, if e₁ ∈ s then (s.erase e₁).card else 0 := by
            rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
          rw [hoff, hsum_s]
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          have herase : s.erase e₁ = (Finset.univ.erase e₁).filter (· ∈ s) := by
            ext e₂; simp [and_comm]
          by_cases he₁ : e₁ ∈ s
          · simp only [he₁, ↓reduceIte, herase, Finset.card_filter]
            have he₁' : G.src e₁ = u ∧ G.tgt e₁ = v := (Finset.mem_filter.mp he₁).2
            refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
            by_cases he₂ : e₂ ∈ s
            · have he₂' : G.src e₂ = u ∧ G.tgt e₂ = v := (Finset.mem_filter.mp he₂).2
              simp [he₂, he₁', he₂']
            · have he₂' : ¬ (G.src e₂ = u ∧ G.tgt e₂ = v) := by simpa [s] using he₂
              simp [he₂, he₂']
          · simp only [he₁, ↓reduceIte]
            have he₁' : ¬ (G.src e₁ = u ∧ G.tgt e₁ = v) := by simpa [s] using he₁
            refine (Finset.sum_eq_zero fun e₂ _ ↦ ?_).symm
            exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ he₁'
        calc
          ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (· ≠ u),
              ((Finset.univ.filter fun e : Fin E_all ↦ G.src e = u ∧ G.tgt e = v).offDiag).card
              = ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (· ≠ u),
                  ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
                    if G.src e₁ = u ∧ G.tgt e₁ = v ∧ G.src e₂ = u ∧ G.tgt e₂ = v then 1 else 0 :=
                Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ h1 u v hv
          _ = ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
                ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (· ≠ u),
                  if G.src e₁ = u ∧ G.tgt e₁ = v ∧ G.src e₂ = u ∧ G.tgt e₂ = v then 1 else 0 := by
                simp_rw [Finset.sum_comm (s := Finset.univ.filter (· ≠ _)) (t := Finset.univ)]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
                simp_rw [Finset.sum_comm (s := Finset.univ.filter (· ≠ _))
                  (t := Finset.univ.erase e₁)]
                rw [Finset.sum_comm]
          _ = ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
                if G.src e₁ = G.src e₂ ∧ G.tgt e₁ = G.tgt e₂ ∧ G.src e₁ ≠ G.tgt e₁
                then 1 else 0 := by
                refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
                by_cases hcond :
                    G.src e₁ = G.src e₂ ∧ G.tgt e₁ = G.tgt e₂ ∧ G.src e₁ ≠ G.tgt e₁
                · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
                    Finset.sum_eq_single (G.src e₁)]
                  · rw [Finset.sum_eq_single (G.tgt e₁)]
                    · exact ite_eq_left_iff.mpr fun hn ↦
                        absurd ⟨rfl, rfl, hcond.1.symm, hcond.2.1.symm⟩ hn
                    · intro v _ hne
                      exact ite_eq_right_iff.mpr fun h ↦
                        absurd (h.2.2.2.symm.trans hcond.2.1.symm) hne
                    · intro hmem
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
                      exact absurd hmem.symm hcond.2.2
                  · intro u _ hne
                    refine Finset.sum_eq_zero fun v _ ↦ ?_
                    exact ite_eq_right_iff.mpr fun h ↦
                      absurd (h.2.2.1.symm.trans hcond.1.symm) hne
                  · intro hmem; exact absurd (Finset.mem_univ _) hmem
                · simp only [hcond, ↓reduceIte]
                  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
                  have hvne : v ≠ u := (Finset.mem_filter.mp hv).2
                  split_ifs with h
                  · exact (hcond ⟨h.1.trans h.2.2.1.symm, h.2.1.trans h.2.2.2.symm,
                      h.1 ▸ h.2.1 ▸ hvne.symm⟩).elim
                  · rfl
      exact hsum_uv.trans_eq hbi
    exact_mod_cast hnat
  have hinner_σ : ∀ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
      (∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
        (inPairingPMF ec τ).toReal *
          ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
            if (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ =
                (step4MultiDigraph hJ hK hN hAcc σ τ).src e₂ ∧
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
                (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
              (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
                (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0) ≤
      ∑ e₁ : Fin E_all, (K : ℝ) *
        (if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
          2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
        else 2) := by
    intro σ
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e₁ _ ↦ ?_
    rw [Finset.sum_comm]
    let G₀ := step4MultiDigraph hJ hK hN hAcc σ (fun _ ↦ 1)
    let u := G₀.src e₁
    let S_out := (Finset.univ.erase e₁).filter fun e₂ : Fin E_all ↦
      G₀.src e₂ = u ∧ (step2EdgeType hJ hK ec e₁).2 = (step2EdgeType hJ hK ec e₂).2
    have hS_out_card : S_out.card ≤ K := by
      have hsub : S_out ⊆ Finset.univ.filter fun e₂ : Fin E_all ↦ G₀.src e₂ = u := by
        intro e₂ he₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₂).2.1⟩
      have hout_eq : (Finset.univ.filter fun e₂ : Fin E_all ↦ G₀.src e₂ = u).card =
          G₀.outDegree u := by
        rw [MultiDigraph.outDegree_def]
        refine Finset.card_bij (fun (e : Fin E_all) _ ↦ (e : G₀.Edge))
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h ↦ h)
          (fun e he ↦ ⟨(e : Fin E_all),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
      refine (Finset.card_le_card hsub).trans ?_
      rw [hout_eq]
      dsimp only [G₀]
      rw [step4MultiDigraph_outDegree]
      exact step3OutDeg_le δ N nc ec u
    have hsum_e₂ : (∑ e₂ ∈ Finset.univ.erase e₁, ∑ τ, (inPairingPMF ec τ).toReal *
        if (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ =
            (step4MultiDigraph hJ hK hN hAcc σ τ).src e₂ ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
          (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
            (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0) =
        ∑ e₂ ∈ S_out, ∑ τ, (inPairingPMF ec τ).toReal *
          (if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
            (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      by_cases he₂ : G₀.src e₂ = u ∧
          (step2EdgeType hJ hK ec e₁).2 = (step2EdgeType hJ hK ec e₂).2
      · simp only [he₂, and_self, ↓reduceIte]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        have hsrc1 : (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ = u := rfl
        have hsrc2 : (step4MultiDigraph hJ hK hN hAcc σ τ).src e₂ = u := he₂.1
        simp [hsrc1, hsrc2]
      · simp only [he₂, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        have hsrc1 : (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ = u := rfl
        have hsrc2 : (step4MultiDigraph hJ hK hN hAcc σ τ).src e₂ = G₀.src e₂ := rfl
        split_ifs with hcond
        · exfalso
          refine he₂ ⟨hsrc2.symm.trans (hcond.1.symm.trans hsrc1), ?_⟩
          have hd1 := step4MultiDigraph_edgeType hJ hK hN hAcc σ τ e₁
          have hd2 := step4MultiDigraph_edgeType hJ hK hN hAcc σ τ e₂
          have htgt_deg : (step4MultiDigraph hJ hK hN hAcc σ τ).inDegree
              ((step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁) =
              (step4MultiDigraph hJ hK hN hAcc σ τ).inDegree
              ((step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂) := congrArg _ hcond.2.1
          have h1 := (Prod.mk.inj hd1).2
          have h2 := (Prod.mk.inj hd2).2
          exact Fin.ext (by omega)
        · simp
    rw [hsum_e₂]
    calc
      (∑ e₂ ∈ S_out, ∑ τ, (inPairingPMF ec τ).toReal *
          if (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
            (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
              (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0)
          ≤ ∑ _e₂ ∈ S_out,
              if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
                2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
              else 2 := by
            refine Finset.sum_le_sum fun e₂ he₂ ↦ ?_
            have he₂' := Finset.mem_filter.mp he₂
            exact step4_cond_prob_same_tgt_le hJ hK hPQ hN hAcc σ
              (Finset.ne_of_mem_erase he₂'.1).symm he₂'.2.2
      _ = (S_out.card : ℝ) *
            if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
              2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
            else 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) *
            if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
              2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
            else 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_out_card)
              (by split_ifs <;> positivity)
  calc
    (∑ σ, ∑ τ, (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal *
        ((step4MultiDigraph hJ hK hN hAcc σ τ).multipleEdgeCount : ℝ))
        ≤ ∑ σ, (outPairingPMF ec σ).toReal *
            (∑ τ, (inPairingPMF ec τ).toReal *
              ∑ e₁ : Fin E_all, ∑ e₂ ∈ Finset.univ.erase e₁,
                if (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ =
                    (step4MultiDigraph hJ hK hN hAcc σ τ).src e₂ ∧
                  (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ =
                    (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₂ ∧
                  (step4MultiDigraph hJ hK hN hAcc σ τ).src e₁ ≠
                    (step4MultiDigraph hJ hK hN hAcc σ τ).tgt e₁ then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hmult_le σ τ) (by positivity)
    _ ≤ ∑ σ, (outPairingPMF ec σ).toReal *
          ∑ e₁ : Fin E_all, (K : ℝ) *
            (if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
              2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
            else 2) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hinner_σ σ) ENNReal.toReal_nonneg
    _ = ∑ e₁ : Fin E_all, (K : ℝ) *
          (if (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P then
            2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))
          else 2) := by
          rw [← Finset.sum_mul, (outPairingPMF ec).sum_toReal_eq_one, one_mul]
    _ = (K : ℝ) *
          (((Finset.univ.filter fun e₁ : Fin E_all ↦
              (step2EdgeType hJ hK ec e₁).2 ∈ erratum1Support P).card : ℝ) *
              (2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))) +
            ((Finset.univ.filter fun e₁ : Fin E_all ↦
              (step2EdgeType hJ hK ec e₁).2 ∉ erratum1Support P).card : ℝ) * 2) := by
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, add_comm]
    _ ≤ (K : ℝ) *
          (((N * K : ℕ) : ℝ) *
              (2 / max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ))) +
            ((K ^ 2 : ℕ) : ℝ) * 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg K)
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Nat.cast_le.mpr
              ((Finset.card_filter_le _ _).trans (by
                simpa [E_all] using step2EdgeCount_le_mul hJ hK hN hAcc))
          · refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact Nat.cast_le.mpr (card_edges_outside_erratum1Support_le hJ hK hAcc)
    _ = 2 * (K : ℝ) ^ 3 +
          2 * (N : ℝ) * (K : ℝ) ^ 2 /
            max 1 (erratum1SupportMin P δ N (erratum1Support_nonempty hPQ)) := by
          push_cast; ring

end ExpectedLoopsAndMultiEdges

end Papers.arxiv_1510_00575
