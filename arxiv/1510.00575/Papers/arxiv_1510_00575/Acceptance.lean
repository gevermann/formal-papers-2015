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

public import Papers.arxiv_1510_00575.Algorithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Binomial Chebyshev Bounds and Acceptance Set Probability

This module formalizes the finite-sample concentration bounds and the asymptotic Step 1
acceptance probability from Section 3 of *Construction of Directed Assortative Configuration
Graphs* (`arXiv:1510.00575v2` by Philippe Deprez and Mario V. Wüthrich):

1. **Finite i.i.d. binomial moments and Chebyshev inequality**: exact first moment and second
   central moment of event counts on `ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ)`, together
   with the finite Chebyshev tail bound and the degenerate zero-probability identity.
2. **Asymptotic acceptance probability**: `algoSampleAt`, `algoMeasureAt`, eventual graph-size
   validity `eventually_validGraphSize`, and convergence `tendsto_prob_isAccepted` of the Step 1
   acceptance event $A_N$ to probability $1$ (and of $A_N^c$ to $0$) for $\delta \in (1/2, 1)$.

## Main declarations

- `prodPMF_integral_card_filter_mem`, `prodPMF_integral_sq_card_filter_mem_sub`,
  `prodPMF_measureReal_gt_card_filter_mem_le`, `prodPMF_measureReal_pos_card_filter_mem_of_eq_zero`
- `algoSampleAt`, `algoMeasureAt`, `eventually_validGraphSize`,
  `tendsto_prob_not_isAccepted`, `tendsto_prob_isAccepted`

## Source correspondence

- `Final.tex`:
  - Section 3, Lemma 3.1: `algoSampleAt`, `algoMeasureAt`,
    `tendsto_prob_not_isAccepted`, `tendsto_prob_isAccepted`.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1510_00575

section FiniteBinomialChebyshev

lemma pmf_measureReal_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ν : PMF Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    ν.toMeasure.real s = ∑ x ∈ Finset.univ.filter (· ∈ s), (ν x).toReal := by
  rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ s <;> simp [hx, ν.apply_ne_top x],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

lemma pmf_integral_eq_sum {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ν : PMF Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂ν.toMeasure = ∑ x : Ω, (ν x).toReal * f x := by
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.Measure.real, ν.toMeasure_apply_singleton x (measurableSet_singleton x),
    smul_eq_mul]

lemma toReal_prodPMF_extendProfile {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α] (μ : PMF α) (i : I) (a : α) (xo : {j : I // j ≠ i} → α) :
    (ProbabilityTheory.prodPMF (fun _ : I ↦ μ) (ProbabilityTheory.extendProfile i a xo)).toReal =
      (μ a).toReal * (ProbabilityTheory.prodPMF (fun _ : {j : I // j ≠ i} ↦ μ) xo).toReal := by
  simp only [ProbabilityTheory.toReal_prodPMF_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ProbabilityTheory.extendProfile_self]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [ProbabilityTheory.extendProfile_ne j.2]

lemma sum_prodPMF_indicator {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α] [DecidableEq α] (μ : PMF α) (S : Finset α) (i : I) :
    (∑ x : I → α,
      (ProbabilityTheory.prodPMF (fun _ : I ↦ μ) x).toReal *
        (if x i ∈ S then (1 : ℝ) else 0)) =
      ∑ a ∈ S, (μ a).toReal := by
  let Θ : I → Type _ := fun _ ↦ α
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) i]
  have hterm : ∀ a : α,
      (∑ xo : ProbabilityTheory.OtherTypes Θ i,
        (ProbabilityTheory.prodPMF (fun _ : I ↦ μ)
          (ProbabilityTheory.extendProfile i a xo)).toReal *
          (if ProbabilityTheory.extendProfile i a xo i ∈ S then (1 : ℝ) else 0)) =
        (μ a).toReal * (if a ∈ S then (1 : ℝ) else 0) := fun a ↦ by
    simp_rw [ProbabilityTheory.extendProfile_self, toReal_prodPMF_extendProfile]
    have hsum1 : ∑ xo : {j : I // j ≠ i} → α,
        (ProbabilityTheory.prodPMF (fun _ : {j : I // j ≠ i} ↦ μ) xo).toReal = 1 :=
      (ProbabilityTheory.prodPMF fun _ : {j : I // j ≠ i} ↦ μ).sum_toReal_eq_one
    calc
      ∑ xo : {j : I // j ≠ i} → α,
          (μ a).toReal * (ProbabilityTheory.prodPMF (fun _ : {j : I // j ≠ i} ↦ μ) xo).toReal *
            (if a ∈ S then (1 : ℝ) else 0)
          = (μ a).toReal * (if a ∈ S then (1 : ℝ) else 0) *
              ∑ xo : {j : I // j ≠ i} → α,
                (ProbabilityTheory.prodPMF (fun _ : {j : I // j ≠ i} ↦ μ) xo).toReal := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (μ a).toReal * (if a ∈ S then (1 : ℝ) else 0) := by rw [hsum1, mul_one]
  simp_rw [hterm, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

lemma sum_prodPMF_indicator_mul {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) (S : Finset α) (m : ℕ) {i j : Fin m} (hij : j ≠ i) :
    (∑ x : Fin m → α,
      (ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ) x).toReal *
        ((if x i ∈ S then (1 : ℝ) else 0) * (if x j ∈ S then (1 : ℝ) else 0))) =
      (∑ a ∈ S, (μ a).toReal) ^ 2 := by
  let Θ : Fin m → Type _ := fun _ ↦ α
  let j' : {l : Fin m // l ≠ i} := ⟨j, hij⟩
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := Θ) i]
  have hinner : ∀ a : α,
      (∑ xo : ProbabilityTheory.OtherTypes Θ i,
        (ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ)
          (ProbabilityTheory.extendProfile i a xo)).toReal *
          ((if ProbabilityTheory.extendProfile i a xo i ∈ S then (1 : ℝ) else 0) *
            (if ProbabilityTheory.extendProfile i a xo j ∈ S then (1 : ℝ) else 0))) =
        (μ a).toReal * (if a ∈ S then (1 : ℝ) else 0) * (∑ b ∈ S, (μ b).toReal) := fun a ↦ by
    have h2 : ∀ xo : ProbabilityTheory.OtherTypes Θ i,
        (ProbabilityTheory.extendProfile i a xo j ∈ S) ↔ (xo j' ∈ S) := fun xo ↦ by
      rw [ProbabilityTheory.extendProfile_ne hij]
    simp_rw [ProbabilityTheory.extendProfile_self, toReal_prodPMF_extendProfile, h2]
    calc
      ∑ xo : {l : Fin m // l ≠ i} → α,
          (μ a).toReal *
            (ProbabilityTheory.prodPMF (fun _ : {l : Fin m // l ≠ i} ↦ μ) xo).toReal *
            ((if a ∈ S then (1 : ℝ) else 0) * (if xo j' ∈ S then (1 : ℝ) else 0))
          = (μ a).toReal * (if a ∈ S then (1 : ℝ) else 0) *
              ∑ xo : {l : Fin m // l ≠ i} → α,
                (ProbabilityTheory.prodPMF (fun _ : {l : Fin m // l ≠ i} ↦ μ) xo).toReal *
                  (if xo j' ∈ S then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (μ a).toReal * (if a ∈ S then (1 : ℝ) else 0) * (∑ b ∈ S, (μ b).toReal) := by
            rw [sum_prodPMF_indicator μ S j']
  simp_rw [hinner, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hsum : (∑ a ∈ Finset.univ.filter (· ∈ S), (μ a).toReal) = ∑ a ∈ S, (μ a).toReal :=
    Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
  rw [hsum, sq]

lemma sum_prodPMF_card_filter_mem {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) (S : Finset α) (m : ℕ) :
    (∑ x : Fin m → α,
      (ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ) x).toReal *
        ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ)) =
      (m : ℝ) * ∑ a ∈ S, (μ a).toReal := by
  have hcard : ∀ x : Fin m → α,
      ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) =
        ∑ i : Fin m, if x i ∈ S then (1 : ℝ) else 0 := fun x ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_prodPMF_indicator μ S]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]

lemma sum_prodPMF_sq_card_filter_mem_sub {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) (S : Finset α) (m : ℕ) :
    (∑ x : Fin m → α,
      (ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ) x).toReal *
        (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) -
          (m : ℝ) * ∑ a ∈ S, (μ a).toReal) ^ 2) =
      (m : ℝ) * (∑ a ∈ S, (μ a).toReal) * (1 - ∑ a ∈ S, (μ a).toReal) := by
  set p := ∑ a ∈ S, (μ a).toReal
  set ν := ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ)
  have hcard : ∀ x : Fin m → α,
      ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) =
        ∑ i : Fin m, if x i ∈ S then (1 : ℝ) else 0 := fun x ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hsq :
      (∑ x : Fin m → α,
        (ν x).toReal * (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) ^ 2)) =
        (m : ℝ) * (p + ((m : ℝ) - 1) * p ^ 2) := by
    simp_rw [hcard, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin m,
        (∑ x : Fin m → α, ∑ j : Fin m,
          (ν x).toReal * ((if x i ∈ S then (1 : ℝ) else 0) * (if x j ∈ S then (1 : ℝ) else 0))) =
          p + ((m : ℝ) - 1) * p ^ 2 := fun i ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin m,
          (∑ x : Fin m → α,
            (ν x).toReal *
              ((if x i ∈ S then (1 : ℝ) else 0) * (if x j ∈ S then (1 : ℝ) else 0))) =
            if j = i then p else p ^ 2 := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          have hid : ∀ x : Fin m → α,
              (if x j ∈ S then (1 : ℝ) else 0) * (if x j ∈ S then (1 : ℝ) else 0) =
                if x j ∈ S then (1 : ℝ) else 0 := fun x ↦ by split_ifs <;> ring
          simp_rw [hid]
          simp only [↓reduceIte]
          exact sum_prodPMF_indicator μ S j
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]
          exact sum_prodPMF_indicator_mul μ S m hji
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have herase : ∑ j ∈ Finset.univ.erase i, (if j = i then p else p ^ 2) =
          ((m : ℝ) - 1) * p ^ 2 := by
        have hcongr : ∑ j ∈ Finset.univ.erase i, (if j = i then p else p ^ 2) =
            ∑ _j ∈ Finset.univ.erase i, p ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr (fun h ↦ (Finset.ne_of_mem_erase hj h).elim)
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one]
      rw [herase]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← sq]
  calc
    ∑ x : Fin m → α,
        (ν x).toReal * (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p) ^ 2
        = (∑ x : Fin m → α, (ν x).toReal *
            ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) ^ 2) -
          2 * ((m : ℝ) * p) * (∑ x : Fin m → α, (ν x).toReal *
            ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ)) +
          ((m : ℝ) * p) ^ 2 * ∑ x : Fin m → α, (ν x).toReal := by
          have hterm1 :
              2 * ((m : ℝ) * p) * (∑ x : Fin m → α, (ν x).toReal *
                ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ)) =
              ∑ x : Fin m → α, 2 * ((m : ℝ) * p) * ((ν x).toReal *
                ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ)) :=
            Finset.mul_sum _ _ _
          have hterm2 :
              ((m : ℝ) * p) ^ 2 * ∑ x : Fin m → α, (ν x).toReal =
              ∑ x : Fin m → α, ((m : ℝ) * p) ^ 2 * (ν x).toReal :=
            Finset.mul_sum _ _ _
          rw [hterm1, hterm2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (m : ℝ) * (p + ((m : ℝ) - 1) * p ^ 2) - 2 * ((m : ℝ) * p) * ((m : ℝ) * p) +
          ((m : ℝ) * p) ^ 2 * 1 := by
          rw [hsq, sum_prodPMF_card_filter_mem μ S m, ν.sum_toReal_eq_one]
    _ = (m : ℝ) * p * (1 - p) := by ring

/-- Exact first moment of the event-count random variable on `m` i.i.d. draws from `μ`. -/
theorem prodPMF_integral_card_filter_mem {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : PMF α) (S : Finset α) (m : ℕ) :
    ∫ x : Fin m → α, ((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ)
      ∂(ProbabilityTheory.prodPMF fun _ : Fin m ↦ μ).toMeasure =
      (m : ℝ) * ∑ a ∈ S, (μ a).toReal := by
  rw [pmf_integral_eq_sum]
  exact sum_prodPMF_card_filter_mem μ S m

/-- Exact second central moment (variance) of the event-count random variable on `m` i.i.d.
draws from `μ`. -/
theorem prodPMF_integral_sq_card_filter_mem_sub {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : PMF α) (S : Finset α) (m : ℕ) :
    ∫ x : Fin m → α,
      (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) -
        (m : ℝ) * ∑ a ∈ S, (μ a).toReal) ^ 2
      ∂(ProbabilityTheory.prodPMF fun _ : Fin m ↦ μ).toMeasure =
      (m : ℝ) * (∑ a ∈ S, (μ a).toReal) * (1 - ∑ a ∈ S, (μ a).toReal) := by
  rw [pmf_integral_eq_sum]
  exact sum_prodPMF_sq_card_filter_mem_sub μ S m

/-- Finite i.i.d. binomial Chebyshev tail bound on `ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ)`
for any deviation threshold `0 < ε`. -/
theorem prodPMF_measureReal_gt_card_filter_mem_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : PMF α) (S : Finset α) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (ProbabilityTheory.prodPMF fun _ : Fin m ↦ μ).toMeasure.real
        {x : Fin m → α | ε < |((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) -
          (m : ℝ) * ∑ a ∈ S, (μ a).toReal|} ≤
      (m : ℝ) * (∑ a ∈ S, (μ a).toReal) * (1 - ∑ a ∈ S, (μ a).toReal) / ε ^ 2 := by
  classical
  set p := ∑ a ∈ S, (μ a).toReal
  set ν := ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ)
  rw [pmf_measureReal_eq_sum, le_div_iff₀ (sq_pos_of_pos hε),
    ← sum_prodPMF_sq_card_filter_mem_sub μ S m, Finset.sum_mul]
  calc
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → α ↦
        ε < |((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p|),
        (ν x).toReal * ε ^ 2
        ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → α ↦
            ε < |((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p|),
            (ν x).toReal *
              (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hlt : ε < |((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p| :=
            (Finset.mem_filter.mp hx).2
          have hsq : ε ^ 2 ≤
              (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p) ^ 2 := by
            nlinarith [abs_nonneg (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) -
              (m : ℝ) * p), sq_abs (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) -
              (m : ℝ) * p)]
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    _ ≤ ∑ x : Fin m → α,
          (ν x).toReal *
            (((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - (m : ℝ) * p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Degenerate zero-probability case: when `∑ a ∈ S, (μ a).toReal = 0`, the event count is `0`
almost surely under `ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ)`. -/
theorem prodPMF_measureReal_pos_card_filter_mem_of_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : PMF α) (S : Finset α) (m : ℕ)
    (hp : ∑ a ∈ S, (μ a).toReal = 0) :
    (ProbabilityTheory.prodPMF fun _ : Fin m ↦ μ).toMeasure.real
        {x : Fin m → α |
          0 < |((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - 0|} = 0 := by
  classical
  have ha0 : ∀ a ∈ S, μ a = 0 := fun a ha ↦ by
    have hreal : (μ a).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hp a ha
    by_contra hne
    have hpos : 0 < (μ a).toReal := ENNReal.toReal_pos hne (μ.apply_ne_top a)
    linarith
  rw [pmf_measureReal_eq_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hpos : 0 < |((Finset.univ.filter fun i : Fin m ↦ x i ∈ S).card : ℝ) - 0| :=
    (Finset.mem_filter.mp hx).2
  rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pos, Finset.card_pos] at hpos
  rcases hpos with ⟨i, hi⟩
  have hprod0 : ProbabilityTheory.prodPMF (fun _ : Fin m ↦ μ) x = 0 := by
    rw [ProbabilityTheory.prodPMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ha0 (x i) (Finset.mem_filter.mp hi).2)
  simp [hprod0]

end FiniteBinomialChebyshev

section AcceptanceSetLimit

/-- Sample space `AlgoSample` specialized to graph size `N`, sample size `NPrime J K δ N`, and
Step 1 generated edge count `genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)`. -/
noncomputable abbrev algoSampleAt (J K : ℕ) (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (δ : ℝ) (N : ℕ) : Type :=
  AlgoSample J K (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))

/-- Joint probability measure `algoMeasure` specialized to graph size `N`. -/
noncomputable def algoMeasureAt (J K : ℕ) (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (δ : ℝ) (N : ℕ) :
    MeasureTheory.Measure (algoSampleAt J K P δ N) :=
  algoMeasure P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N))

/-- Unfolding formula for `algoMeasureAt`. -/
lemma algoMeasureAt_def (J K : ℕ) (P : PMF (Fin (J + 1) × Fin (K + 1)))
    (Q : PMF (Fin K × Fin J)) (δ : ℝ) (N : ℕ) :
    algoMeasureAt J K P Q δ N =
      algoMeasure P Q (NPrime J K δ N) (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N)) :=
  rfl

instance instIsProbabilityMeasureAlgoMeasureAt (J K : ℕ)
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J)) (δ : ℝ) (N : ℕ) :
    MeasureTheory.IsProbabilityMeasure (algoMeasureAt J K P Q δ N) :=
  isProbabilityMeasure_algoMeasure P Q _ _

lemma algoMeasure_real_nodeChoices {J K N' M : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J))
    (Φ : (Fin N' → Fin (J + 1) × Fin (K + 1)) → Prop) :
    (algoMeasure P Q N' M).real {ω | Φ ω.nodeChoices} =
      (ProbabilityTheory.prodPMF fun _ : Fin N' ↦ P).toMeasure.real {nc | Φ nc} := by
  classical
  rw [algoMeasure_def, pmf_measureReal_eq_sum, pmf_measureReal_eq_sum]
  have hsum1 : ∀ (α : Type) [Fintype α] (p : PMF α), ∑ x : α, (p x).toReal = 1 :=
    fun α _ p ↦ p.sum_toReal_eq_one
  refine (Finset.sum_bij
    (t := Finset.univ.filter fun p : Σ s : Step1State J K N' M, PairingState s.2 ↦ Φ p.1.1)
    (g := fun p ↦ (algoPMF P Q N' M ((algoSampleEquiv J K N' M).symm p)).toReal)
    (fun ω _ ↦ algoSampleEquiv J K N' M ω)
    (fun _ hω ↦ by simpa using hω)
    (fun _ _ _ _ h ↦ (algoSampleEquiv J K N' M).injective h)
    (fun p hp ↦ ⟨(algoSampleEquiv J K N' M).symm p, by simpa using hp,
      (algoSampleEquiv J K N' M).apply_symm_apply p⟩)
    (fun _ _ ↦ rfl)).trans ?_
  rw [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
  have hinner : ∀ (nc : Fin N' → Fin (J + 1) × Fin (K + 1)) (ec : Fin M → Fin K × Fin J),
      (∑ ps : PairingState ec,
        if Φ nc then
          (algoPMF P Q N' M ((algoSampleEquiv J K N' M).symm ⟨(nc, ec), ps⟩)).toReal
        else 0) =
        if Φ nc then
          (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ P) nc).toReal *
            (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal
        else 0 := fun nc ec ↦ by
    by_cases hΦ : Φ nc
    · simp only [hΦ, ↓reduceIte, algoPMF_apply, algoSampleEquiv_symm_apply,
        ENNReal.toReal_mul, ProbabilityTheory.toReal_prodPMF_apply, Fintype.sum_prod_type]
      have hτ : ∀ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
          (∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
            (∏ v : Fin N', P (nc v)).toReal * (∏ e : Fin M, Q (ec e)).toReal *
              (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal) =
            (∏ v : Fin N', P (nc v)).toReal * (∏ e : Fin M, Q (ec e)).toReal *
              (outPairingPMF ec σ).toReal := fun σ ↦ by
        rw [← Finset.mul_sum, hsum1, mul_one]
      rw [Finset.sum_congr rfl fun σ _ ↦ hτ σ, ← Finset.mul_sum, hsum1, mul_one,
        ENNReal.toReal_prod, ENNReal.toReal_prod]
    · split_ifs
      exact Finset.sum_const_zero
  simp_rw [hinner]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun nc _ ↦ ?_
  by_cases hΦ : Φ nc
  · simp only [Set.mem_ofPred_eq, hΦ, ↓reduceIte, ← Finset.mul_sum, hsum1, mul_one]
  · simp only [Set.mem_ofPred_eq, hΦ, ↓reduceIte, Finset.sum_const_zero]

lemma algoMeasure_real_edgeChoices {J K N' M : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J))
    (Ψ : (Fin M → Fin K × Fin J) → Prop) :
    (algoMeasure P Q N' M).real {ω | Ψ ω.edgeChoices} =
      (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).toMeasure.real {ec | Ψ ec} := by
  classical
  rw [algoMeasure_def, pmf_measureReal_eq_sum, pmf_measureReal_eq_sum]
  have hsum1 : ∀ (α : Type) [Fintype α] (p : PMF α), ∑ x : α, (p x).toReal = 1 :=
    fun α _ p ↦ p.sum_toReal_eq_one
  refine (Finset.sum_bij
    (t := Finset.univ.filter fun p : Σ s : Step1State J K N' M, PairingState s.2 ↦ Ψ p.1.2)
    (g := fun p ↦ (algoPMF P Q N' M ((algoSampleEquiv J K N' M).symm p)).toReal)
    (fun ω _ ↦ algoSampleEquiv J K N' M ω)
    (fun _ hω ↦ by simpa using hω)
    (fun _ _ _ _ h ↦ (algoSampleEquiv J K N' M).injective h)
    (fun p hp ↦ ⟨(algoSampleEquiv J K N' M).symm p, by simpa using hp,
      (algoSampleEquiv J K N' M).apply_symm_apply p⟩)
    (fun _ _ ↦ rfl)).trans ?_
  rw [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ (ec : Fin M → Fin K × Fin J) (nc : Fin N' → Fin (J + 1) × Fin (K + 1)),
      (∑ ps : PairingState ec,
        if Ψ ec then
          (algoPMF P Q N' M ((algoSampleEquiv J K N' M).symm ⟨(nc, ec), ps⟩)).toReal
        else 0) =
        if Ψ ec then
          (ProbabilityTheory.prodPMF (fun _ : Fin N' ↦ P) nc).toReal *
            (ProbabilityTheory.prodPMF (fun _ : Fin M ↦ Q) ec).toReal
        else 0 := fun ec nc ↦ by
    by_cases hΨ : Ψ ec
    · simp only [hΨ, ↓reduceIte, algoPMF_apply, algoSampleEquiv_symm_apply,
        ENNReal.toReal_mul, ProbabilityTheory.toReal_prodPMF_apply, Fintype.sum_prod_type]
      have hτ : ∀ σ : ∀ k : Fin K, Equiv.Perm (Fin (step2OutCount ec k)),
          (∑ τ : ∀ j : Fin J, Equiv.Perm (Fin (step2InCount ec j)),
            (∏ v : Fin N', P (nc v)).toReal * (∏ e : Fin M, Q (ec e)).toReal *
              (outPairingPMF ec σ).toReal * (inPairingPMF ec τ).toReal) =
            (∏ v : Fin N', P (nc v)).toReal * (∏ e : Fin M, Q (ec e)).toReal *
              (outPairingPMF ec σ).toReal := fun σ ↦ by
        rw [← Finset.mul_sum, hsum1, mul_one]
      rw [Finset.sum_congr rfl fun σ _ ↦ hτ σ, ← Finset.mul_sum, hsum1, mul_one,
        ENNReal.toReal_prod, ENNReal.toReal_prod]
    · split_ifs
      exact Finset.sum_const_zero
  simp_rw [hinner]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ec _ ↦ ?_
  by_cases hΨ : Ψ ec
  · simp only [Set.mem_ofPred_eq, hΨ, ↓reduceIte, ← Finset.sum_mul, hsum1, one_mul]
  · simp only [Set.mem_ofPred_eq, hΨ, ↓reduceIte, Finset.sum_const_zero]

lemma tendsto_natCast_rpow_neg_atTop {y : ℝ} (hy : 0 < y) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-y)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop

lemma tendsto_fin_sum {n : ℕ} {f : Fin n → ℕ → ℝ}
    (hf : ∀ i : Fin n, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i : Fin n, f i N) atTop (nhds 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    simpa using (hf 0).add (ih fun i ↦ hf i.succ)

lemma rpow_neg_one_sub_mul_self {x : ℝ} (hx : 0 < x) (δ : ℝ) :
    x ^ (-(1 - δ)) * x = x ^ δ := by
  calc
    x ^ (-(1 - δ)) * x = x ^ (-(1 - δ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (-(1 - δ) + 1) := (Real.rpow_add hx _ _).symm
    _ = x ^ δ := by ring_nf

private lemma rpow_neg_one_mul_self {x : ℝ} (hx : 0 < x) : x ^ (-(1 : ℝ)) * x = 1 := by
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hx.ne']

lemma self_div_rpow_sq {x : ℝ} (hx : 0 < x) (δ : ℝ) :
    x / ((x ^ δ) ^ 2) = x ^ (-(2 * δ - 1)) := by
  have hrpow : (x ^ δ) ^ 2 = x ^ (2 * δ) := by
    rw [← Real.rpow_natCast (x ^ δ) 2, ← Real.rpow_mul hx.le]; ring_nf
  rw [hrpow]
  calc
    x / x ^ (2 * δ) = x ^ (1 : ℝ) / x ^ (2 * δ) := by rw [Real.rpow_one]
    _ = x ^ (1 - 2 * δ) := (Real.rpow_sub hx _ _).symm
    _ = x ^ (-(2 * δ - 1)) := by ring_nf

/-- For any `δ < 1`, the graph size `N` eventually satisfies `ValidGraphSize J K δ N`. -/
theorem eventually_validGraphSize (J K : ℕ) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ N in atTop, ValidGraphSize J K δ N := by
  have hy : 0 < 1 - δ := by linarith
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) ^ (-(1 - δ)) +
      (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * (N : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_natCast_rpow_neg_atTop hy).const_mul 2).add
      ((tendsto_natCast_rpow_neg_atTop zero_lt_one).const_mul (2 + (max (J ^ 2) (K ^ 2) : ℝ)))
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * (N : ℝ) ^ (-(1 - δ)) + (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * (N : ℝ) ^ (-(1 : ℝ)) < 1 :=
    (tendsto_order.mp hlim).2 1 zero_lt_one
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hlt hN1
  rw [validGraphSize_iff]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : (Nat.ceil ((N : ℝ) ^ δ) : ℝ) < (N : ℝ) ^ δ + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) δ)
  have hmul : 2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) + (max (J ^ 2) (K ^ 2) : ℝ) < (N : ℝ) := by
    calc
      2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) + (max (J ^ 2) (K ^ 2) : ℝ)
          < 2 * ((N : ℝ) ^ δ + 1) + (max (J ^ 2) (K ^ 2) : ℝ) := by linarith
      _ = 2 * ((N : ℝ) ^ (-(1 - δ)) * (N : ℝ)) +
            (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ)) := by
          rw [rpow_neg_one_sub_mul_self hNpos δ, rpow_neg_one_mul_self hNpos]; ring
      _ = (2 * (N : ℝ) ^ (-(1 - δ)) +
            (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * (N : ℝ) ^ (-(1 : ℝ))) * (N : ℝ) := by ring
      _ < 1 * (N : ℝ) := mul_lt_mul_of_pos_right hlt hNpos
      _ = (N : ℝ) := one_mul _
  exact_mod_cast hmul

lemma tendsto_sub_NPrime_div_natCast (J K : ℕ) {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun N : ℕ ↦ ((N - NPrime J K δ N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have hy : 0 < 1 - δ := by linarith
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) ^ (-(1 - δ)) +
      (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * (N : ℝ) ^ (-(1 : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_natCast_rpow_neg_atTop hy).const_mul 2).add
      ((tendsto_natCast_rpow_neg_atTop zero_lt_one).const_mul (2 + (max (J ^ 2) (K ^ 2) : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_validGraphSize J K hδ, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : (Nat.ceil ((N : ℝ) ^ δ) : ℝ) ≤ (N : ℝ) ^ δ + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) δ)).le
  rw [sub_NPrime_eq hN, div_le_iff₀ hNpos]
  push_cast
  calc
    2 * (Nat.ceil ((N : ℝ) ^ δ) : ℝ) + (max (J ^ 2) (K ^ 2) : ℝ)
        ≤ 2 * ((N : ℝ) ^ δ + 1) + (max (J ^ 2) (K ^ 2) : ℝ) := by linarith
    _ = 2 * ((N : ℝ) ^ (-(1 - δ)) * (N : ℝ)) +
          (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * ((N : ℝ) ^ (-(1 : ℝ)) * (N : ℝ)) := by
        rw [rpow_neg_one_sub_mul_self hNpos δ, rpow_neg_one_mul_self hNpos]; ring
    _ = (2 * (N : ℝ) ^ (-(1 - δ)) +
          (2 + (max (J ^ 2) (K ^ 2) : ℝ)) * (N : ℝ) ^ (-(1 : ℝ))) * (N : ℝ) := by ring

lemma tendsto_genEdgeCount_atTop {J K : ℕ} {P : PMF (Fin (J + 1) × Fin (K + 1))}
    {Q : PMF (Fin K × Fin J)} (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun N : ℕ ↦
      (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ)) atTop atTop := by
  have hz : 0 < meanOutDegree P := hPQ.meanOutDegree_pos
  have hhalf : ∀ᶠ N : ℕ in atTop, (N : ℝ) / 2 ≤ (NDoublePrime J K δ N : ℝ) := by
    have hev := (tendsto_order.mp (tendsto_sub_NPrime_div_natCast J K hδ)).2 (1 / 2) (by norm_num)
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hNpos] at hlt
    have hsub : ((N - NPrime J K δ N : ℕ) : ℝ) = (N : ℝ) - (NPrime J K δ N : ℝ) :=
      Nat.cast_sub (NPrime_le J K δ N)
    have hnd : (NPrime J K δ N : ℝ) ≤ (NDoublePrime J K δ N : ℝ) := by
      rw [NDoublePrime_def, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ((N : ℝ) ^ δ))]
    linarith
  refine Filter.tendsto_atTop_mono' atTop ?_
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < meanOutDegree P / 2))
  filter_upwards [hhalf] with N hN
  calc
    (N : ℝ) * (meanOutDegree P / 2) = meanOutDegree P * ((N : ℝ) / 2) := by ring
    _ ≤ meanOutDegree P * (NDoublePrime J K δ N : ℝ) := mul_le_mul_of_nonneg_left hN hz.le
    _ ≤ (genEdgeCount (meanOutDegree P) (NDoublePrime J K δ N) : ℝ) := le_genEdgeCount _ _

private lemma tendsto_prob_nodeCount_bad {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (S : Finset (Fin (J + 1) × Fin (K + 1))) (p : ℝ)
    (hpS : ∑ a ∈ S, (P a).toReal = p) (hp_nonneg : 0 ≤ p) (hp_le1 : p ≤ 1) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | p * (N : ℝ) ^ δ / 2 <
          |((Finset.univ.filter fun v : Fin (NPrime J K δ N) ↦ ω.nodeChoices v ∈ S).card : ℝ) -
            p * (NPrime J K δ N : ℝ)|})
      atTop (nhds 0) := by
  classical
  have hrew : ∀ N : ℕ, (algoMeasureAt J K P Q δ N).real
      {ω | p * (N : ℝ) ^ δ / 2 <
        |((Finset.univ.filter fun v : Fin (NPrime J K δ N) ↦ ω.nodeChoices v ∈ S).card : ℝ) -
          p * (NPrime J K δ N : ℝ)|} =
      (ProbabilityTheory.prodPMF fun _ : Fin (NPrime J K δ N) ↦ P).toMeasure.real
        {nc | p * (N : ℝ) ^ δ / 2 <
          |((Finset.univ.filter fun v ↦ nc v ∈ S).card : ℝ) -
            (NPrime J K δ N : ℝ) * ∑ a ∈ S, (P a).toReal|} := fun N ↦ by
    rw [algoMeasureAt_def, algoMeasure_real_nodeChoices P Q
      (fun nc ↦ p * (N : ℝ) ^ δ / 2 <
        |((Finset.univ.filter fun v ↦ nc v ∈ S).card : ℝ) - p * (NPrime J K δ N : ℝ)|)]
    congr 1; ext nc
    simp only [Set.mem_ofPred_eq, hpS]; ring_nf
  simp_rw [hrew]
  rcases eq_or_lt_of_le hp_nonneg with hp0 | hppos
  · have hp0' : ∑ a ∈ S, (P a).toReal = 0 := hpS.trans hp0.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    symm
    rw [← hp0, hp0', zero_mul, zero_div, mul_zero]
    exact prodPMF_measureReal_pos_card_filter_mem_of_eq_zero P S (NPrime J K δ N) hp0'
  · have hy : 0 < 2 * δ - 1 := by linarith [hδ.1]
    have hlim : Tendsto (fun N : ℕ ↦ (4 / p ^ 2) * (N : ℝ) ^ (-(2 * δ - 1))) atTop (nhds 0) := by
      simpa using (tendsto_natCast_rpow_neg_atTop hy).const_mul (4 / p ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε : 0 < p * (N : ℝ) ^ δ / 2 := by positivity
    calc
      (ProbabilityTheory.prodPMF fun _ : Fin (NPrime J K δ N) ↦ P).toMeasure.real
          {nc | p * (N : ℝ) ^ δ / 2 <
            |((Finset.univ.filter fun v ↦ nc v ∈ S).card : ℝ) -
              (NPrime J K δ N : ℝ) * ∑ a ∈ S, (P a).toReal|}
          ≤ (NPrime J K δ N : ℝ) * (∑ a ∈ S, (P a).toReal) * (1 - ∑ a ∈ S, (P a).toReal) /
              (p * (N : ℝ) ^ δ / 2) ^ 2 :=
            prodPMF_measureReal_gt_card_filter_mem_le P S (NPrime J K δ N) hε
      _ = (NPrime J K δ N : ℝ) * p * (1 - p) / (p * (N : ℝ) ^ δ / 2) ^ 2 := by rw [hpS]
      _ ≤ (N : ℝ) * 1 * 1 / (p * (N : ℝ) ^ δ / 2) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have hN'le : (NPrime J K δ N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (NPrime_le J K δ N)
            have hpp0 : 0 ≤ p * (1 - p) := mul_nonneg hp_nonneg (sub_nonneg.mpr hp_le1)
            have hpp1 : p * (1 - p) ≤ 1 := by nlinarith
            nlinarith
      _ = (4 / p ^ 2) * (N : ℝ) ^ (-(2 * δ - 1)) := by
            have hdiv := self_div_rpow_sq hNpos δ
            calc
              (N : ℝ) * 1 * 1 / (p * (N : ℝ) ^ δ / 2) ^ 2
                  = (4 / p ^ 2) * ((N : ℝ) / ((N : ℝ) ^ δ) ^ 2) := by field_simp; norm_num
              _ = (4 / p ^ 2) * (N : ℝ) ^ (-(2 * δ - 1)) := by rw [hdiv]

private lemma tendsto_prob_edgeCeil_bad {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (T : Finset (Fin K × Fin J)) (d : ℕ) (p q : ℝ)
    (hqT : ∑ b ∈ T, (Q b).toReal = q) (hp_nonneg : 0 ≤ p)
    (hq_nonneg : 0 ≤ q) (hq_le1 : q ≤ 1)
    (hq_eq : q = ((d : ℝ) + 1) * p / meanOutDegree P) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | p * (N : ℝ) ^ δ / 2 <
          |(Nat.ceil (((Finset.univ.filter fun e ↦ ω.edgeChoices e ∈ T).card : ℝ) /
              ((d : ℝ) + 1)) : ℝ) - p * (NDoublePrime J K δ N : ℝ)|})
      atTop (nhds 0) := by
  classical
  set z := meanOutDegree P
  set dd : ℝ := (d : ℝ) + 1
  have hz : 0 < z := hPQ.meanOutDegree_pos
  have hdd : 0 < dd := by positivity
  rcases eq_or_lt_of_le hp_nonneg with hp0 | hppos
  · have hq0 : ∑ b ∈ T, (Q b).toReal = 0 := by rw [hqT, hq_eq, ← hp0]; simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    symm
    rw [algoMeasureAt_def, algoMeasure_real_edgeChoices P Q
      (fun ec ↦ p * (N : ℝ) ^ δ / 2 <
        |(Nat.ceil (((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) / dd) : ℝ) -
          p * (NDoublePrime J K δ N : ℝ)|)]
    have hsub : {ec : Fin (genEdgeCount z (NDoublePrime J K δ N)) → Fin K × Fin J |
        p * (N : ℝ) ^ δ / 2 <
          |(Nat.ceil (((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) / dd) : ℝ) -
            p * (NDoublePrime J K δ N : ℝ)|} ⊆
        {ec | 0 < |((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) - 0|} := fun ec hec ↦ by
      simp only [Set.mem_ofPred_eq, ← hp0, zero_mul, sub_zero] at hec ⊢
      rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pos]
      by_contra! hle0
      have hcard0 : (Finset.univ.filter fun e ↦ ec e ∈ T).card = 0 := Nat.le_zero.mp hle0
      simp [hcard0] at hec
    exact le_antisymm
      ((MeasureTheory.measureReal_mono hsub).trans_eq
        (prodPMF_measureReal_pos_card_filter_mem_of_eq_zero Q T _ hq0))
      MeasureTheory.measureReal_nonneg
  · have hC0 : ∀ᶠ N : ℕ in atTop, 1 + p / z ≤ p * (N : ℝ) ^ δ / 4 := by
      have hδpos : 0 < δ := by linarith [hδ.1]
      have hlim : Tendsto (fun N : ℕ ↦ p * (N : ℝ) ^ δ / 4) atTop atTop := by
        have h1 := ((tendsto_rpow_atTop hδpos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity : 0 < p / 4)
        exact h1.congr fun N ↦ by dsimp [Function.comp]; ring
      exact Filter.tendsto_atTop.mp hlim (1 + p / z)
    have hy : 0 < 2 * δ - 1 := by linarith [hδ.1]
    let C : ℝ := 16 * (z + 1) / (dd * p) ^ 2
    have hlim : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-(2 * δ - 1))) atTop (nhds 0) := by
      simpa using (tendsto_natCast_rpow_neg_atTop hy).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hC0, eventually_validGraphSize J K hδ.2, Filter.eventually_ge_atTop 1]
      with N hC hN hN1
    rw [algoMeasureAt_def, algoMeasure_real_edgeChoices P Q
      (fun ec ↦ p * (N : ℝ) ^ δ / 2 <
        |(Nat.ceil (((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) / dd) : ℝ) -
          p * (NDoublePrime J K δ N : ℝ)|)]
    set M := genEdgeCount z (NDoublePrime J K δ N)
    have hsub : {ec : Fin M → Fin K × Fin J |
        p * (N : ℝ) ^ δ / 2 <
          |(Nat.ceil (((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) / dd) : ℝ) -
            p * (NDoublePrime J K δ N : ℝ)|} ⊆
        {ec : Fin M → Fin K × Fin J | dd * p * (N : ℝ) ^ δ / 4 <
          |((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) -
            (M : ℝ) * ∑ b ∈ T, (Q b).toReal|} := fun ec hec ↦ by
      simp only [Set.mem_ofPred_eq] at hec ⊢
      set rawR : ℝ := ((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ)
      have hceil_e : (Nat.ceil (rawR / dd) : ℝ) < rawR / dd + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hceil_e_ge : rawR / dd ≤ (Nat.ceil (rawR / dd) : ℝ) := Nat.le_ceil _
      have hceil_M : (M : ℝ) < z * (NDoublePrime J K δ N : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hceil_M_ge : z * (NDoublePrime J K δ N : ℝ) ≤ (M : ℝ) :=
        le_genEdgeCount z (NDoublePrime J K δ N)
      have hqM : q * (M : ℝ) = dd * (p / z * (M : ℝ)) := by rw [hq_eq]; ring
      rw [hqT]
      have habs : |(Nat.ceil (rawR / dd) : ℝ) - p * (NDoublePrime J K δ N : ℝ)| ≤
          1 + |rawR - q * (M : ℝ)| / dd + p / z := by
        have hpz : 0 ≤ p / z := by positivity
        have hqm_lb : p * (NDoublePrime J K δ N : ℝ) ≤ q * (M : ℝ) / dd := by
          rw [hqM, mul_div_cancel_left₀ _ hdd.ne']
          calc
            p * (NDoublePrime J K δ N : ℝ) = p / z * (z * (NDoublePrime J K δ N : ℝ)) := by
              field_simp
            _ ≤ p / z * (M : ℝ) := mul_le_mul_of_nonneg_left hceil_M_ge (by positivity)
        have hqm_ub : q * (M : ℝ) / dd ≤ p * (NDoublePrime J K δ N : ℝ) + p / z := by
          rw [hqM, mul_div_cancel_left₀ _ hdd.ne']
          calc
            p / z * (M : ℝ) ≤ p / z * (z * (NDoublePrime J K δ N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hceil_M.le hpz
            _ = p * (NDoublePrime J K δ N : ℝ) + p / z := by field_simp
        rw [abs_le]
        have h1 : (Nat.ceil (rawR / dd) : ℝ) - p * (NDoublePrime J K δ N : ℝ) ≤
            1 + |rawR - q * (M : ℝ)| / dd + p / z := by
          have hd2 : rawR / dd - q * (M : ℝ) / dd ≤ |rawR - q * (M : ℝ)| / dd := by
            rw [← sub_div]
            exact div_le_div_of_nonneg_right (le_abs_self _) hdd.le
          calc
            (Nat.ceil (rawR / dd) : ℝ) - p * (NDoublePrime J K δ N : ℝ)
                ≤ (rawR / dd + 1) - p * (NDoublePrime J K δ N : ℝ) := sub_le_sub_right hceil_e.le _
            _ = 1 + (rawR / dd - p * (NDoublePrime J K δ N : ℝ)) := by ring
            _ ≤ 1 + (rawR / dd - q * (M : ℝ) / dd + p / z) := by linarith
            _ ≤ 1 + |rawR - q * (M : ℝ)| / dd + p / z := by linarith
        have h2 : -(1 + |rawR - q * (M : ℝ)| / dd + p / z) ≤
            (Nat.ceil (rawR / dd) : ℝ) - p * (NDoublePrime J K δ N : ℝ) := by
          have hd2 : -(|rawR - q * (M : ℝ)| / dd) ≤ rawR / dd - q * (M : ℝ) / dd := by
            rw [← sub_div, ← neg_div]
            exact div_le_div_of_nonneg_right (neg_abs_le _) hdd.le
          calc
            -(1 + |rawR - q * (M : ℝ)| / dd + p / z)
                ≤ -(|rawR - q * (M : ℝ)| / dd) - p / z := by linarith
            _ ≤ (rawR / dd - q * (M : ℝ) / dd) - p / z := sub_le_sub_right hd2 _
            _ ≤ rawR / dd - p * (NDoublePrime J K δ N : ℝ) := by linarith
            _ ≤ (Nat.ceil (rawR / dd) : ℝ) - p * (NDoublePrime J K δ N : ℝ) :=
                sub_le_sub_right hceil_e_ge _
        exact ⟨h2, h1⟩
      have hgt : p * (N : ℝ) ^ δ / 4 < |rawR - q * (M : ℝ)| / dd := by linarith
      rw [lt_div_iff₀ hdd, mul_comm q (M : ℝ)] at hgt
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε : 0 < dd * p * (N : ℝ) ^ δ / 4 := by positivity
    calc
      (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).toMeasure.real
          {ec | p * (N : ℝ) ^ δ / 2 <
            |(Nat.ceil (((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) / dd) : ℝ) -
              p * (NDoublePrime J K δ N : ℝ)|}
          ≤ (ProbabilityTheory.prodPMF fun _ : Fin M ↦ Q).toMeasure.real
              {ec | dd * p * (N : ℝ) ^ δ / 4 <
                |((Finset.univ.filter fun e ↦ ec e ∈ T).card : ℝ) -
                  (M : ℝ) * ∑ b ∈ T, (Q b).toReal|} :=
            MeasureTheory.measureReal_mono hsub
      _ ≤ (M : ℝ) * (∑ b ∈ T, (Q b).toReal) * (1 - ∑ b ∈ T, (Q b).toReal) /
            (dd * p * (N : ℝ) ^ δ / 4) ^ 2 :=
            prodPMF_measureReal_gt_card_filter_mem_le Q T M hε
      _ = (M : ℝ) * q * (1 - q) / (dd * p * (N : ℝ) ^ δ / 4) ^ 2 := by rw [hqT]
      _ ≤ ((z + 1) * (N : ℝ)) * 1 * 1 / (dd * p * (N : ℝ) ^ δ / 4) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have hM_ub : (M : ℝ) ≤ (z + 1) * (N : ℝ) := by
              have h1 : (M : ℝ) ≤ z * (NDoublePrime J K δ N : ℝ) + 1 :=
                (Nat.ceil_lt_add_one (by positivity)).le
              have h2 : (NDoublePrime J K δ N : ℝ) ≤ (N : ℝ) :=
                Nat.cast_le.mpr (NDoublePrime_le_of_valid hN)
              have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
              nlinarith
            have hqq0 : 0 ≤ q * (1 - q) := mul_nonneg hq_nonneg (sub_nonneg.mpr hq_le1)
            have hqq1 : q * (1 - q) ≤ 1 := by nlinarith
            nlinarith
      _ = C * (N : ℝ) ^ (-(2 * δ - 1)) := by
            have hdiv := self_div_rpow_sq hNpos δ
            calc
              (z + 1) * (N : ℝ) * 1 * 1 / (dd * p * (N : ℝ) ^ δ / 4) ^ 2
                  = C * ((N : ℝ) / ((N : ℝ) ^ δ) ^ 2) := by
                      dsimp [C]; field_simp; norm_num
              _ = C * (N : ℝ) ^ (-(2 * δ - 1)) := by rw [hdiv]

private lemma tendsto_prob_nOutPlus_bad {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) (k : Fin K) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | outMarginalP P k.succ * (N : ℝ) ^ δ / 2 <
          |(nOutPlus ω.nodeChoices k : ℝ) - outMarginalP P k.succ * (NPrime J K δ N : ℝ)|})
      atTop (nhds 0) := by
  let S : Finset (Fin (J + 1) × Fin (K + 1)) := Finset.univ.filter fun x ↦ x.2 = k.succ
  have hpS : ∑ a ∈ S, (P a).toReal = outMarginalP P k.succ := by
    rw [outMarginalP_eq_sum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ k' : Fin (K + 1), ∑ j : Fin (J + 1), (if k' = k.succ then (P (j, k')).toReal else 0)
          = ∑ k' : Fin (K + 1), if k' = k.succ then ∑ j : Fin (J + 1), (P (j, k')).toReal else 0 :=
            Finset.sum_congr rfl fun k' _ ↦ by by_cases hk' : k' = k.succ <;> simp [hk']
      _ = ∑ j : Fin (J + 1), (P (j, k.succ)).toReal := by simp
  have h := tendsto_prob_nodeCount_bad P Q hδ S (outMarginalP P k.succ) hpS
    (outMarginalP_nonneg P k.succ) (outMarginalP_le_one P k.succ)
  refine h.congr fun N ↦ ?_
  congr 1; ext ω; simp [nOutPlus_def, S]

private lemma tendsto_prob_nInMinus_bad {J K : ℕ}
    (P : PMF (Fin (J + 1) × Fin (K + 1))) (Q : PMF (Fin K × Fin J))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) (j : Fin J) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | inMarginalP P j.succ * (N : ℝ) ^ δ / 2 <
          |(nInMinus ω.nodeChoices j : ℝ) - inMarginalP P j.succ * (NPrime J K δ N : ℝ)|})
      atTop (nhds 0) := by
  let S : Finset (Fin (J + 1) × Fin (K + 1)) := Finset.univ.filter fun x ↦ x.1 = j.succ
  have hpS : ∑ a ∈ S, (P a).toReal = inMarginalP P j.succ := by
    rw [inMarginalP_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
    calc
      ∑ j' : Fin (J + 1), ∑ k : Fin (K + 1), (if j' = j.succ then (P (j', k)).toReal else 0)
          = ∑ j' : Fin (J + 1), if j' = j.succ then ∑ k : Fin (K + 1), (P (j', k)).toReal else 0 :=
            Finset.sum_congr rfl fun j' _ ↦ by by_cases hj' : j' = j.succ <;> simp [hj']
      _ = ∑ k : Fin (K + 1), (P (j.succ, k)).toReal := by simp
  have h := tendsto_prob_nodeCount_bad P Q hδ S (inMarginalP P j.succ) hpS
    (inMarginalP_nonneg P j.succ) (inMarginalP_le_one P j.succ)
  refine h.congr fun N ↦ ?_
  congr 1; ext ω; simp [nInMinus_def, S]

private lemma tendsto_prob_eOutPlus_bad {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) (k : Fin K) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | outMarginalP P k.succ * (N : ℝ) ^ δ / 2 <
          |(eOutPlus ω.edgeChoices k : ℝ) - outMarginalP P k.succ * (NDoublePrime J K δ N : ℝ)|})
      atTop (nhds 0) := by
  let T : Finset (Fin K × Fin J) := Finset.univ.filter fun y ↦ y.1 = k
  have hqT : ∑ b ∈ T, (Q b).toReal = outMarginalQ Q k := by
    rw [outMarginalQ_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
    calc
      ∑ k' : Fin K, ∑ j : Fin J, (if k' = k then (Q (k', j)).toReal else 0)
          = ∑ k' : Fin K, if k' = k then ∑ j : Fin J, (Q (k', j)).toReal else 0 :=
            Finset.sum_congr rfl fun k' _ ↦ by by_cases hk' : k' = k <;> simp [hk']
      _ = ∑ j : Fin J, (Q (k, j)).toReal := by simp
  have h := tendsto_prob_edgeCeil_bad hPQ hδ T k.val (outMarginalP P k.succ) (outMarginalQ Q k)
    hqT (outMarginalP_nonneg P k.succ) (outMarginalQ_nonneg Q k) (outMarginalQ_le_one Q k)
    (hPQ.satisfiesC1 k)
  refine h.congr fun N ↦ ?_
  congr 1; ext ω
  simp [eOutPlus_eq_ceil, edgeOutRaw_def, T]

private lemma tendsto_prob_eInMinus_bad {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) (j : Fin J) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | inMarginalP P j.succ * (N : ℝ) ^ δ / 2 <
          |(eInMinus ω.edgeChoices j : ℝ) - inMarginalP P j.succ * (NDoublePrime J K δ N : ℝ)|})
      atTop (nhds 0) := by
  let T : Finset (Fin K × Fin J) := Finset.univ.filter fun y ↦ y.2 = j
  have hqT : ∑ b ∈ T, (Q b).toReal = inMarginalQ Q j := by
    rw [inMarginalQ_eq_sum, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ j' : Fin J, ∑ k : Fin K, (if j' = j then (Q (k, j')).toReal else 0)
          = ∑ j' : Fin J, if j' = j then ∑ k : Fin K, (Q (k, j')).toReal else 0 :=
            Finset.sum_congr rfl fun j' _ ↦ by by_cases hj' : j' = j <;> simp [hj']
      _ = ∑ k : Fin K, (Q (k, j)).toReal := by simp
  have h := tendsto_prob_edgeCeil_bad hPQ hδ T j.val (inMarginalP P j.succ) (inMarginalQ Q j)
    hqT (inMarginalP_nonneg P j.succ) (inMarginalQ_nonneg Q j) (inMarginalQ_le_one Q j)
    (hPQ.satisfiesC2 j)
  refine h.congr fun N ↦ ?_
  congr 1; ext ω
  simp [eInMinus_eq_ceil, edgeInRaw_def, T]

/-- The rejection probability $\mathbb{P}[A_N^c]$ converges to $0$ as $N \to \infty$ for any
consistent pair `(P, Q)` and $\delta \in (1/2, 1)$. -/
theorem tendsto_prob_not_isAccepted {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices})
      atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ ↦
      ∑ k : Fin K, ((algoMeasureAt J K P Q δ N).real
        {ω | outMarginalP P k.succ * (N : ℝ) ^ δ / 2 <
          |(nOutPlus ω.nodeChoices k : ℝ) - outMarginalP P k.succ * (NPrime J K δ N : ℝ)|} +
        (algoMeasureAt J K P Q δ N).real
        {ω | outMarginalP P k.succ * (N : ℝ) ^ δ / 2 <
          |(eOutPlus ω.edgeChoices k : ℝ) - outMarginalP P k.succ * (NDoublePrime J K δ N : ℝ)|}))
      atTop (nhds 0) :=
    tendsto_fin_sum fun k ↦ by
      simpa using (tendsto_prob_nOutPlus_bad P Q hδ k).add (tendsto_prob_eOutPlus_bad hPQ hδ k)
  have h2 : Tendsto (fun N : ℕ ↦
      ∑ j : Fin J, ((algoMeasureAt J K P Q δ N).real
        {ω | inMarginalP P j.succ * (N : ℝ) ^ δ / 2 <
          |(nInMinus ω.nodeChoices j : ℝ) - inMarginalP P j.succ * (NPrime J K δ N : ℝ)|} +
        (algoMeasureAt J K P Q δ N).real
        {ω | inMarginalP P j.succ * (N : ℝ) ^ δ / 2 <
          |(eInMinus ω.edgeChoices j : ℝ) - inMarginalP P j.succ * (NDoublePrime J K δ N : ℝ)|}))
      atTop (nhds 0) :=
    tendsto_fin_sum fun j ↦ by
      simpa using (tendsto_prob_nInMinus_bad P Q hδ j).add (tendsto_prob_eInMinus_bad hPQ hδ j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h1.add h2)
    (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
    (Eventually.of_forall fun N ↦ ?_)
  set μ := algoMeasureAt J K P Q δ N
  let E1 : Fin K → Set (algoSampleAt J K P δ N) := fun k ↦
    {ω | outMarginalP P k.succ * (N : ℝ) ^ δ / 2 <
      |(nOutPlus ω.nodeChoices k : ℝ) - outMarginalP P k.succ * (NPrime J K δ N : ℝ)|}
  let E2 : Fin K → Set (algoSampleAt J K P δ N) := fun k ↦
    {ω | outMarginalP P k.succ * (N : ℝ) ^ δ / 2 <
      |(eOutPlus ω.edgeChoices k : ℝ) - outMarginalP P k.succ * (NDoublePrime J K δ N : ℝ)|}
  let F1 : Fin J → Set (algoSampleAt J K P δ N) := fun j ↦
    {ω | inMarginalP P j.succ * (N : ℝ) ^ δ / 2 <
      |(nInMinus ω.nodeChoices j : ℝ) - inMarginalP P j.succ * (NPrime J K δ N : ℝ)|}
  let F2 : Fin J → Set (algoSampleAt J K P δ N) := fun j ↦
    {ω | inMarginalP P j.succ * (N : ℝ) ^ δ / 2 <
      |(eInMinus ω.edgeChoices j : ℝ) - inMarginalP P j.succ * (NDoublePrime J K δ N : ℝ)|}
  let U1 := ⋃ k ∈ (Finset.univ : Finset (Fin K)), E1 k ∪ E2 k
  let U2 := ⋃ j ∈ (Finset.univ : Finset (Fin J)), F1 j ∪ F2 j
  have hcov : {ω : algoSampleAt J K P δ N | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} ⊆
      U1 ∪ U2 := by
    intro ω hω
    rw [Set.mem_ofPred_eq, isAccepted_iff, not_and_or] at hω
    rcases hω with hk | hj
    · push Not at hk
      rcases hk with ⟨k, hk⟩
      refine Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_univ k) ?_)
      by_cases h1k : ω ∈ E1 k
      · exact Set.mem_union_left _ h1k
      · exact Set.mem_union_right _ (hk (not_lt.mp h1k))
    · push Not at hj
      rcases hj with ⟨j, hj⟩
      refine Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_univ j) ?_)
      by_cases h1j : ω ∈ F1 j
      · exact Set.mem_union_left _ h1j
      · exact Set.mem_union_right _ (hj (not_lt.mp h1j))
  calc
    μ.real {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices}
        ≤ μ.real (U1 ∪ U2) := MeasureTheory.measureReal_mono hcov
    _ ≤ μ.real U1 + μ.real U2 := MeasureTheory.measureReal_union_le _ _
    _ ≤ (∑ k : Fin K, μ.real (E1 k ∪ E2 k)) + (∑ j : Fin J, μ.real (F1 j ∪ F2 j)) :=
          add_le_add (MeasureTheory.measureReal_biUnion_finset_le _ _)
            (MeasureTheory.measureReal_biUnion_finset_le _ _)
    _ ≤ (∑ k : Fin K, (μ.real (E1 k) + μ.real (E2 k))) +
          (∑ j : Fin J, (μ.real (F1 j) + μ.real (F2 j))) :=
          add_le_add
            (Finset.sum_le_sum fun k _ ↦ MeasureTheory.measureReal_union_le _ _)
            (Finset.sum_le_sum fun j _ ↦ MeasureTheory.measureReal_union_le _ _)

/-- The acceptance probability $\mathbb{P}[A_N]$ converges to $1$ as $N \to \infty$ for any
consistent pair `(P, Q)` and $\delta \in (1/2, 1)$. -/
theorem tendsto_prob_isAccepted {J K : ℕ}
    {P : PMF (Fin (J + 1) × Fin (K + 1))} {Q : PMF (Fin K × Fin J)}
    (hPQ : IsConsistentDegreeDist P Q) {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ (algoMeasureAt J K P Q δ N).real
        {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices})
      atTop (nhds 1) := by
  have hcomp : ∀ N : ℕ, (algoMeasureAt J K P Q δ N).real
      {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices} =
      1 - (algoMeasureAt J K P Q δ N).real
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} := fun N ↦ by
    have hprob := MeasureTheory.prob_compl_eq_one_sub (μ := algoMeasureAt J K P Q δ N)
      (s := {ω | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}) MeasurableSet.of_discrete
    have hset : {ω : algoSampleAt J K P δ N | IsAccepted P δ N ω.nodeChoices ω.edgeChoices}ᶜ =
        {ω | ¬ IsAccepted P δ N ω.nodeChoices ω.edgeChoices} := rfl
    have hreal := congrArg ENNReal.toReal hprob
    rw [ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, hset] at hreal
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    linarith
  simp_rw [hcomp]
  simpa using tendsto_const_nhds.sub (tendsto_prob_not_isAccepted hPQ hδ)

end AcceptanceSetLimit

end Papers.arxiv_1510_00575
