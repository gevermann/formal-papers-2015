module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Measure-and-Conquer Foundation for Bounded-4 Minimum Set Cover

This module builds the measure-and-conquer potential function, exact rational branching
inequalities, normalized set-system invariant, and primitive set-system operations supporting our
self-contained proof (under standard Lean axioms) of Theorem `rooij` (van Rooij–Bodlaender 2011)
as cited in Section 5.1 of Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An
Improved MaxSAT Algorithm* (`arXiv:1503.02920`).

## Main definitions

* `Papers.arxiv_1503_02920.elemWeight`, `setWeight`, `elemFreq`, `scMeasure`, `scBase`:
  integer-scaled (×100) element weights `[0, 0, 17, 46, 57, 60]` (`≤ 60`), set weights
  `[0, 0, 37, 74, 90]` (`≤ 90`), measure `scMeasure S ≤ 60|U| + 90|C|`, and per-unit base
  `scBase = 394 / 393` (`scBase ^ 100 < 1.29`).
* `Papers.arxiv_1503_02920.NormalizedSC`, `normalizeSC`: duplicate-free bounded-4 set-system
  invariant and polynomial-time normalization.
* `Papers.arxiv_1503_02920.IsSetCover`, `scDropSet`, `scTakeSet`, `scDropElem`,
  `scMergeFreq2`: list-level set cover predicate and elementary transformations.

## Main results

* `Papers.arxiv_1503_02920.scBase_pow_scMeasure_le`:
  `scBase ^ (scMeasure S) ≤ 1.29 ^ (0.6 * |U| + 0.9 * |C|)`.
* `Papers.arxiv_1503_02920.sc_pareto_lt_one`, `sc_branch_bound`: exact verification that all
  23 Pareto-minimal branching drop pairs satisfy `scBase⁻¹ ^ d₁ + scBase⁻¹ ^ d₂ < 1`.
* `Papers.arxiv_1503_02920.optCoverSize_le_iff_exists_list`: index-free bridge to
  `Cslib.Complexity.SetSystem.optCoverSize`.
* `Papers.arxiv_1503_02920.scDropSet_measure`, `scTakeSet_measure`, `scDropElem_measure`,
  `scMergeFreq2_optCoverSize`, `scMergeFreq2_measure_lt`: exact optimality and measure-drop
  lemmas for every primitive operation.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Complexity

/-! ### Measure-and-conquer weights and potential function -/

/-- Integer-scaled (×100) element weight `v(f) ∈ {0, 0, 17, 46, 57, 60}` capped at `60`. -/
@[expose] def elemWeight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 17
  | 3 => 46
  | 4 => 57
  | _ => 60

/-- Integer-scaled (×100) set weight `w(s) ∈ {0, 0, 37, 74, 90}` capped at `90`. -/
@[expose] def setWeight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 37
  | 3 => 74
  | _ => 90

theorem elemWeight_le_60 (f : ℕ) : elemWeight f ≤ 60 := by
  match f with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [elemWeight]

theorem setWeight_le_90 (s : ℕ) : setWeight s ≤ 90 := by
  match s with
  | 0 | 1 | 2 | 3 | _ + 4 => simp [setWeight]

theorem elemWeight_mono {a b : ℕ} (h : a ≤ b) : elemWeight a ≤ elemWeight b := by
  match a, b with
  | 0, _ => exact Nat.zero_le _
  | 1, _ => exact Nat.zero_le _
  | 2, 0 | 2, 1 => omega
  | 2, 2 | 2, 3 | 2, 4 | 2, _ + 5 => simp [elemWeight]
  | 3, 0 | 3, 1 | 3, 2 => omega
  | 3, 3 | 3, 4 | 3, _ + 5 => simp [elemWeight]
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 => omega
  | 4, 4 | 4, _ + 5 => simp [elemWeight]
  | _ + 5, 0 | _ + 5, 1 | _ + 5, 2 | _ + 5, 3 | _ + 5, 4 => omega
  | _ + 5, _ + 5 => exact le_rfl

theorem setWeight_mono {a b : ℕ} (h : a ≤ b) : setWeight a ≤ setWeight b := by
  match a, b with
  | 0, _ => exact Nat.zero_le _
  | 1, _ => exact Nat.zero_le _
  | 2, 0 | 2, 1 => omega
  | 2, 2 | 2, 3 | 2, _ + 4 => simp [setWeight]
  | 3, 0 | 3, 1 | 3, 2 => omega
  | 3, 3 | 3, _ + 4 => simp [setWeight]
  | _ + 4, 0 | _ + 4, 1 | _ + 4, 2 | _ + 4, 3 => omega
  | _ + 4, _ + 4 => exact le_rfl

/-- Element frequency: number of sets in `S.sets` containing `e`. -/
@[expose] def elemFreq (S : SetSystem) (e : ℕ) : ℕ :=
  S.sets.countP (fun A => decide (e ∈ A))

/-- Scaled (×100) measure-and-conquer potential `μ(S) = ∑ v(freq(e)) + ∑ w(|A|)`. -/
@[expose] def scMeasure (S : SetSystem) : ℕ :=
  (S.ground.map (fun e => elemWeight (elemFreq S e))).sum +
  (S.sets.map (fun A => setWeight A.length)).sum

private theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ M * l.length := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have : M * (r.length + 1) = M + M * r.length := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    omega

theorem scMeasure_le (S : SetSystem) :
    scMeasure S ≤ 60 * S.ground.length + 90 * S.sets.length := by
  unfold scMeasure
  have h1 := list_sum_map_le S.ground (fun e => elemWeight (elemFreq S e)) 60
    fun _ _ => elemWeight_le_60 _
  have h2 := list_sum_map_le S.sets (fun A => setWeight A.length) 90
    fun _ _ => setWeight_le_90 _
  omega

/-- Per-unit branching base `394 / 393` (satisfying `(394 / 393) ^ 100 < 1.29`). -/
@[expose] noncomputable def scBase : ℝ := 394 / 393

theorem scBase_gt_one : (1 : ℝ) < scBase := by unfold scBase; norm_num

theorem scBase_pos : (0 : ℝ) < scBase := by unfold scBase; norm_num

private theorem scBase_pow_100_lt : scBase ^ 100 < (129 / 100 : ℝ) := by
  unfold scBase
  have h5 : ((394 / 393 : ℝ) ^ 5) ≤ (101279 / 100000 : ℝ) := by norm_num
  have h25 : ((394 / 393 : ℝ) ^ 25) ≤ (106561 / 100000 : ℝ) := by
    calc (394 / 393 : ℝ) ^ 25 = ((394 / 393 : ℝ) ^ 5) ^ 5 := by norm_num
      _ ≤ (101279 / 100000 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h5 5
      _ ≤ 106561 / 100000 := by norm_num
  calc (394 / 393 : ℝ) ^ 100 = ((394 / 393 : ℝ) ^ 25) ^ 4 := by norm_num
    _ ≤ (106561 / 100000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h25 4
    _ < 129 / 100 := by norm_num

/-- Bridge from integer potential `scMeasure S` to the real bound `1.29 ^ (0.6|U| + 0.9|C|)`. -/
theorem scBase_pow_scMeasure_le (S : SetSystem) :
    scBase ^ (scMeasure S) ≤
      (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * S.ground.length + (9 / 10 : ℝ) * S.sets.length) := by
  have hmu : (scMeasure S : ℝ) ≤ 100 * ((3 / 5 : ℝ) * S.ground.length +
      (9 / 10 : ℝ) * S.sets.length) := by
    have h := scMeasure_le S
    have hR : (scMeasure S : ℝ) ≤ (60 * S.ground.length + 90 * S.sets.length : ℕ) := by
      exact_mod_cast h
    push_cast at hR
    linarith
  have h1 : scBase ^ (scMeasure S) = (scBase ^ (100 : ℝ)) ^ ((scMeasure S : ℝ) / 100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul scBase_pos.le]
    congr 1; ring
  have h2 : scBase ^ (100 : ℝ) ≤ (129 / 100 : ℝ) := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact scBase_pow_100_lt.le
  rw [h1]
  have hnonneg : 0 ≤ (scMeasure S : ℝ) / 100 := by positivity
  calc (scBase ^ (100 : ℝ)) ^ ((scMeasure S : ℝ) / 100)
      ≤ (129 / 100 : ℝ) ^ ((scMeasure S : ℝ) / 100) :=
        Real.rpow_le_rpow (Real.rpow_nonneg scBase_pos.le _) h2 hnonneg
    _ ≤ (129 / 100 : ℝ) ^ ((3 / 5 : ℝ) * S.ground.length + (9 / 10 : ℝ) * S.sets.length) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### Exact rational verification of all 23 Pareto-minimal branching inequalities -/

/-- Chained rational upper bound on `(393 / 394) ^ n` with exponents `≤ 6` for fast arithmetic. -/
@[expose] def scPowUB (n : ℕ) : ℚ :=
  (7757 / 10000 : ℚ) ^ (n / 100) *
  (95047 / 100000 : ℚ) ^ ((n % 100) / 20) *
  (49369 / 50000 : ℚ) ^ ((n % 20) / 5) *
  (393 / 394 : ℚ) ^ (n % 5)

theorem inv_scBase_pow_le_scPowUB (n : ℕ) : scBase⁻¹ ^ n ≤ (scPowUB n : ℝ) := by
  have hinv : scBase⁻¹ = (393 / 394 : ℝ) := by unfold scBase; norm_num
  have h5 : (393 / 394 : ℝ) ^ 5 ≤ 49369 / 50000 := by norm_num
  have h20 : (393 / 394 : ℝ) ^ 20 ≤ 95047 / 100000 := by
    calc (393 / 394 : ℝ) ^ 20 = ((393 / 394 : ℝ) ^ 5) ^ 4 := by norm_num
      _ ≤ (49369 / 50000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h5 4
      _ ≤ 95047 / 100000 := by norm_num
  have h100 : (393 / 394 : ℝ) ^ 100 ≤ 7757 / 10000 := by
    calc (393 / 394 : ℝ) ^ 100 = ((393 / 394 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (95047 / 100000 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h20 5
      _ ≤ 7757 / 10000 := by norm_num
  have hdecomp : n = 100 * (n / 100) + 20 * ((n % 100) / 20) + 5 * ((n % 20) / 5) + n % 5 := by
    omega
  rw [hinv]
  unfold scPowUB
  push_cast
  conv_lhs => rw [hdecomp]
  rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  gcongr

/-- The 30 Pareto-minimal `(d₁, d₂)` drop pairs covering all bounded-4 Set Cover branch cases. -/
@[expose] def scParetoPairs : List (ℕ × ℕ) :=
  [(222, 454), (236, 347), (273, 327), (282, 282), (302, 265),
   (350, 247), (368, 223), (402, 206), (416, 205), (429, 188),
   (434, 161), (482, 143), (510, 134), (529, 126), (530, 125),
   (545, 123), (548, 118), (564, 115), (567, 110), (578, 107),
   (586, 102), (602,  99), (618,  96), (634,  93), (650,  90),
   (695,  88), (698,  83), (735,  80), (772,  77), (809,  74)]

private theorem scParetoPairs_ok :
    ∀ p ∈ scParetoPairs, scPowUB p.1 + scPowUB p.2 < 1 := by
  intro p hp
  simp only [scParetoPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [scPowUB]

/-- Any pair `(d₁, d₂)` dominating one of the 30 Pareto pairs satisfies
`scBase⁻¹ ^ d₁ + scBase⁻¹ ^ d₂ < 1`. -/
theorem sc_pareto_lt_one {d₁ d₂ : ℕ}
    (h : scParetoPairs.any (fun p => decide (p.1 ≤ d₁ ∧ p.2 ≤ d₂)) = true) :
    scBase⁻¹ ^ d₁ + scBase⁻¹ ^ d₂ < 1 := by
  obtain ⟨p, hp, hle⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at hle
  have hinv_le1 : scBase⁻¹ ≤ 1 := by unfold scBase; norm_num
  have hinv_nn : (0 : ℝ) ≤ scBase⁻¹ := by unfold scBase; norm_num
  have h1 : scBase⁻¹ ^ d₁ ≤ scBase⁻¹ ^ p.1 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle.1
  have h2 : scBase⁻¹ ^ d₂ ≤ scBase⁻¹ ^ p.2 := pow_le_pow_of_le_one hinv_nn hinv_le1 hle.2
  have hu1 := inv_scBase_pow_le_scPowUB p.1
  have hu2 := inv_scBase_pow_le_scPowUB p.2
  have hlt : (scPowUB p.1 + scPowUB p.2 : ℝ) < 1 := by
    exact_mod_cast scParetoPairs_ok p hp
  linarith

/-- Helper predicate checking whether `(d₁, d₂)` dominates a Pareto pair. -/
@[expose] def scPairCovered (d₁ d₂ : ℕ) : Bool :=
  scParetoPairs.any (fun p => decide (p.1 ≤ d₁ ∧ p.2 ≤ d₂))

/-- Base drop in Branch 1 (`take S`) for a max-size set `S` of size `s ∈ {3, 4}` with composition
`(r2_two, r2_big, r3, r4, r5, r6)` (`r5`: freq `= 5`, `r6`: freq `≥ 6`). -/
@[expose] def scBaseD1 (s r2_two r2_big r3 r4 r5 r6 : ℕ) : ℕ :=
  let dwm := if s = 3 then 37 else 16
  let r2 := r2_two + r2_big
  setWeight s + r2 * 17 + r3 * 46 + r4 * 57 + (r5 + r6) * 60 +
    (2 * r3 + 3 * r4 + 4 * r5 + 5 * r6) * dwm + r2_big * dwm + r2_two * 37

/-- Base drop in Branch 2 (`discard S` + force all `r₂` distinct partner sets). -/
@[expose] def scBaseD2 (s r2_two r2_big r3 r4 r5 : ℕ) : ℕ :=
  let r2 := r2_two + r2_big
  setWeight s + r2 * 17 + r3 * 29 + r4 * 11 + r5 * 3 + r2_big * 74 + r2_two * 37

/-- Finite decidable checker verifying that every valid Set Cover branching configuration
dominates one of the 30 Pareto pairs. -/
@[expose] def checkAllSCCases : Bool :=
  ([3, 4] : List ℕ).all fun s =>
    let dwm := if s = 3 then 37 else 16
    (List.range (s + 1)).all fun r2_two =>
      (List.range (s - r2_two + 1)).all fun r2_big =>
        let r2 := r2_two + r2_big
        (List.range (s - r2 + 1)).all fun r3 =>
          (List.range (s - r2 - r3 + 1)).all fun r4 =>
            (List.range (s - r2 - r3 - r4 + 1)).all fun r5 =>
              let r6 := s - r2 - r3 - r4 - r5
              let r_ge3 := r3 + r4 + r5 + r6
              let d1 := scBaseD1 s r2_two r2_big r3 r4 r5 r6
              let d2 := scBaseD2 s r2_two r2_big r3 r4 r5
              if r2_two = 0 then scPairCovered d1 d2
              else
                -- Case 1: some u ∈ U₂ has freq(u) ≥ 3 (f ∈ {3, 4, 5}, plus f ≥ 6)
                ((List.range r2_two).all fun c0 =>
                  let c := c0 + 1
                  ([3, 4, 5].all fun f =>
                    if f < c then true
                    else
                      let ex1 := elemWeight f - elemWeight (f - c)
                      let ex2 := elemWeight f + (f - c - r2_big) * dwm
                      scPairCovered (d1 + ex1) (d2 + ex2)) &&
                  scPairCovered d1 (d2 + 60 + (6 - c - r2_big) * dwm)) &&
                -- Case 2: all u ∈ U₂ have freq(u) = 2
                (if r_ge3 = 0 ∧ r2_big = 0 then
                   scPairCovered (d1 + 74) (d2 + 17 + dwm)
                 else if r_ge3 = 0 ∧ r2_big = 1 ∧ r2_two = s - 1 then
                   scPairCovered (d1 + 74) (d2 + 17 + dwm)
                 else if r_ge3 = 0 ∧ 2 ≤ r2_big then
                   scPairCovered (d1 + (74 - dwm)) (d2 + 17)
                 else
                   scPairCovered d1 (d2 + 17 + dwm) &&
                   (if 1 ≤ r2_big then scPairCovered d1 (d2 + 17) else true))

theorem checkAllSCCases_eq_true : checkAllSCCases = true := by decide

theorem sc_branch_no_two {s r2_big r3 r4 r5 r6 : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_big + r3 + r4 + r5 + r6 = s) :
    scBase⁻¹ ^ scBaseD1 s 0 r2_big r3 r4 r5 r6 + scBase⁻¹ ^ scBaseD2 s 0 r2_big r3 r4 r5 < 1 := by
  have hall := checkAllSCCases_eq_true
  unfold checkAllSCCases at hall
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hall
  have h1 := hall s hs 0 (by omega) r2_big (by omega) r3 (by omega) r4 (by omega) r5 (by omega)
  have hr6 : s - (0 + r2_big) - r3 - r4 - r5 = r6 := by omega
  simp only [hr6, ↓reduceIte] at h1
  exact sc_pareto_lt_one h1

private theorem checkAllSCCases_at {s r2_two r2_big r3 r4 r5 r6 : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two + r2_big + r3 + r4 + r5 + r6 = s) :
    (let dwm := if s = 3 then 37 else 16
     let r_ge3 := r3 + r4 + r5 + r6
     let d1 := scBaseD1 s r2_two r2_big r3 r4 r5 r6
     let d2 := scBaseD2 s r2_two r2_big r3 r4 r5
     if r2_two = 0 then scPairCovered d1 d2
     else
       ((List.range r2_two).all fun c0 =>
         let c := c0 + 1
         ([3, 4, 5].all fun f =>
           if f < c then true
           else
             let ex1 := elemWeight f - elemWeight (f - c)
             let ex2 := elemWeight f + (f - c - r2_big) * dwm
             scPairCovered (d1 + ex1) (d2 + ex2)) &&
         scPairCovered d1 (d2 + 60 + (6 - c - r2_big) * dwm)) &&
       (if r_ge3 = 0 ∧ r2_big = 0 then
          scPairCovered (d1 + 74) (d2 + 17 + dwm)
        else if r_ge3 = 0 ∧ r2_big = 1 ∧ r2_two = s - 1 then
          scPairCovered (d1 + 74) (d2 + 17 + dwm)
        else if r_ge3 = 0 ∧ 2 ≤ r2_big then
          scPairCovered (d1 + (74 - dwm)) (d2 + 17)
        else
          scPairCovered d1 (d2 + 17 + dwm) &&
          (if 1 ≤ r2_big then scPairCovered d1 (d2 + 17) else true))) = true := by
  have hall := checkAllSCCases_eq_true
  unfold checkAllSCCases at hall
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hall
  have h1 := hall s hs r2_two (by omega) r2_big (by omega) r3 (by omega) r4 (by omega) r5 (by omega)
  have hr6 : s - (r2_two + r2_big) - r3 - r4 - r5 = r6 := by omega
  simpa only [hr6] using h1

theorem sc_branch_case1_le5 {s r2_two r2_big r3 r4 r5 r6 c f : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two + r2_big + r3 + r4 + r5 + r6 = s)
    (htwo : 0 < r2_two) (hc1 : 1 ≤ c) (hc2 : c ≤ r2_two) (hf : f = 3 ∨ f = 4 ∨ f = 5)
    (hcf : c ≤ f) :
    let dwm := if s = 3 then 37 else 16
    let ex1 := elemWeight f - elemWeight (f - c)
    let ex2 := elemWeight f + (f - c - r2_big) * dwm
    scBase⁻¹ ^ (scBaseD1 s r2_two r2_big r3 r4 r5 r6 + ex1) +
      scBase⁻¹ ^ (scBaseD2 s r2_two r2_big r3 r4 r5 + ex2) < 1 := by
  have h1 := checkAllSCCases_at hs hsum
  have hne0 : r2_two ≠ 0 := by omega
  simp only [hne0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h1
  have h2 := (h1.1 (c - 1) (by omega)).1 f hf
  have hce : c - 1 + 1 = c := by omega
  have hnotlt : ¬ f < c := by omega
  simp only [hce, hnotlt, ↓reduceIte] at h2
  exact sc_pareto_lt_one h2

theorem sc_branch_case1_ge6 {s r2_two r2_big r3 r4 r5 r6 c : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two + r2_big + r3 + r4 + r5 + r6 = s)
    (htwo : 0 < r2_two) (hc1 : 1 ≤ c) (hc2 : c ≤ r2_two) :
    let dwm := if s = 3 then 37 else 16
    scBase⁻¹ ^ (scBaseD1 s r2_two r2_big r3 r4 r5 r6) +
      scBase⁻¹ ^ (scBaseD2 s r2_two r2_big r3 r4 r5 + 60 + (6 - c - r2_big) * dwm) < 1 := by
  have h1 := checkAllSCCases_at hs hsum
  have hne0 : r2_two ≠ 0 := by omega
  simp only [hne0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
  have h2 := (h1.1 (c - 1) (by omega)).2
  have hce : c - 1 + 1 = c := by omega
  rw [hce] at h2
  simpa [Nat.add_assoc] using sc_pareto_lt_one h2

theorem sc_branch_case2_rge3_zero_big0 {s r2_two : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two = s) :
    let dwm := if s = 3 then 37 else 16
    scBase⁻¹ ^ (74 + scBaseD1 s r2_two 0 0 0 0 0) +
      scBase⁻¹ ^ (scBaseD2 s r2_two 0 0 0 0 + 17 + dwm) < 1 := by
  rcases hs with rfl | rfl <;> subst hsum <;> exact sc_pareto_lt_one (by decide)

theorem sc_branch_case2_rge3_zero_big1 {s r2_two : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two + 1 = s) :
    let dwm := if s = 3 then 37 else 16
    scBase⁻¹ ^ (74 + scBaseD1 s r2_two 1 0 0 0 0) +
      scBase⁻¹ ^ (scBaseD2 s r2_two 1 0 0 0 + 17 + dwm) < 1 := by
  rcases hs with rfl | rfl
  · have hr : r2_two = 2 := by omega
    subst hr
    exact sc_pareto_lt_one (by decide)
  · have hr : r2_two = 3 := by omega
    subst hr
    exact sc_pareto_lt_one (by decide)

theorem sc_branch_case2_rge3_zero_big2 {s r2_two r2_big : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two + r2_big = s) (htwo : 0 < r2_two) (hbig : 2 ≤ r2_big) :
    let dwm := if s = 3 then 37 else 16
    scBase⁻¹ ^ (scBaseD1 s r2_two r2_big 0 0 0 0 + (74 - dwm)) +
      scBase⁻¹ ^ (scBaseD2 s r2_two r2_big 0 0 0 + 17) < 1 := by
  rcases hs with rfl | rfl
  · have : (r2_two = 1 ∧ r2_big = 2) := by omega
    rcases this with ⟨rfl, rfl⟩
    exact sc_pareto_lt_one (by decide)
  · have : (r2_two = 1 ∧ r2_big = 3) ∨ (r2_two = 2 ∧ r2_big = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact sc_pareto_lt_one (by decide)

theorem sc_branch_case2_rge3_pos {s r2_two r2_big r3 r4 r5 r6 : ℕ}
    (hs : s = 3 ∨ s = 4) (hsum : r2_two + r2_big + r3 + r4 + r5 + r6 = s)
    (htwo : 0 < r2_two) (hge3 : 0 < r3 + r4 + r5 + r6) :
    let dwm := if s = 3 then 37 else 16
    scBase⁻¹ ^ (scBaseD1 s r2_two r2_big r3 r4 r5 r6) +
      scBase⁻¹ ^ (scBaseD2 s r2_two r2_big r3 r4 r5 + 17 + dwm) < 1 ∧
    (1 ≤ r2_big →
      scBase⁻¹ ^ (scBaseD1 s r2_two r2_big r3 r4 r5 r6) +
        scBase⁻¹ ^ (scBaseD2 s r2_two r2_big r3 r4 r5 + 17) < 1) := by
  have h1 := checkAllSCCases_at hs hsum
  have hne0 : r2_two ≠ 0 := by omega
  have hne_ge3 : r3 + r4 + r5 + r6 ≠ 0 := by omega
  simp only [hne0, hne_ge3, ↓reduceIte, Bool.and_eq_true, false_and] at h1
  refine ⟨sc_pareto_lt_one h1.2.1, fun hbig => ?_⟩
  have h2 := h1.2.2
  simp only [hbig, ↓reduceIte] at h2
  exact sc_pareto_lt_one h2

/-! ### Index-free list-level Set Cover bridge -/

/-- List-level set cover predicate: every chosen set belongs to `S.sets` and every ground element
belongs to some chosen set. -/
@[expose] def IsSetCover (S : SetSystem) (sub : List (List ℕ)) : Prop :=
  (∀ A ∈ sub, A ∈ S.sets) ∧ ∀ u ∈ S.ground, ∃ A ∈ sub, u ∈ A

theorem coverable_iff_exists_list (S : SetSystem) :
    S.Coverable ↔ ∃ sub : List (List ℕ), IsSetCover S sub := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C.toList.map (fun i => S.sets[i]), ?_, ?_⟩
    · intro A hA
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact List.getElem_mem i.isLt
    · intro u hu
      obtain ⟨i, hiC, hui⟩ := hC u hu
      exact ⟨S.sets[i], List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiC, rfl⟩, hui⟩
  · rintro ⟨sub, hsub, hcov⟩
    classical
    have hidx : ∀ A : List ℕ, A ∈ S.sets → ∃ i : Fin S.sets.length, S.sets[i] = A := fun A hA => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA
      exact ⟨⟨k, hk⟩, rfl⟩
    let pick : List ℕ → Option (Fin S.sets.length) := fun A =>
      if h : A ∈ S.sets then some (hidx A h).choose else none
    let C : Finset (Fin S.sets.length) := (sub.filterMap pick).toFinset
    refine ⟨C, fun u hu => ?_⟩
    obtain ⟨A, hAsub, huA⟩ := hcov u hu
    have hAS : A ∈ S.sets := hsub A hAsub
    let i := (hidx A hAS).choose
    have hi_eq : S.sets[i] = A := (hidx A hAS).choose_spec
    refine ⟨i, List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨A, hAsub, by simp [pick, hAS, i]⟩), ?_⟩
    rwa [hi_eq]

theorem optCoverSize_le_iff_exists_list (S : SetSystem) (k : ℕ) :
    (S.Coverable ∧ S.optCoverSize ≤ k) ↔
      ∃ sub : List (List ℕ), IsSetCover S sub ∧ sub.length ≤ k := by
  constructor
  · rintro ⟨hcov, hle⟩
    obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hcov
    refine ⟨C.toList.map (fun i => S.sets[i]), ⟨?_, ?_⟩, ?_⟩
    · intro A hA
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
      exact List.getElem_mem i.isLt
    · intro u hu
      obtain ⟨i, hiC, hui⟩ := hC u hu
      exact ⟨S.sets[i], List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiC, rfl⟩, hui⟩
    · rw [List.length_map, Finset.length_toList, hcard]; exact hle
  · rintro ⟨sub, ⟨hsub, hcov⟩, hlen⟩
    classical
    have hidx : ∀ A : List ℕ, A ∈ S.sets → ∃ i : Fin S.sets.length, S.sets[i] = A := fun A hA => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hA
      exact ⟨⟨j, hj⟩, rfl⟩
    let pick : List ℕ → Option (Fin S.sets.length) := fun A =>
      if h : A ∈ S.sets then some (hidx A h).choose else none
    let C : Finset (Fin S.sets.length) := (sub.filterMap pick).toFinset
    have hC : S.IsCover C := fun u hu => by
      obtain ⟨A, hAsub, huA⟩ := hcov u hu
      have hAS : A ∈ S.sets := hsub A hAsub
      let i := (hidx A hAS).choose
      have hi_eq : S.sets[i] = A := (hidx A hAS).choose_spec
      refine ⟨i, List.mem_toFinset.mpr
        (List.mem_filterMap.mpr ⟨A, hAsub, by simp [pick, hAS, i]⟩), ?_⟩
      rwa [hi_eq]
    have hcard : C.card ≤ k :=
      ((List.toFinset_card_le _).trans (List.length_filterMap_le pick sub)).trans hlen
    exact ⟨⟨C, hC⟩, (SetSystem.optCoverSize_le hC).trans hcard⟩

/-- Exact equality of optimal cover size (or uncoverability) expressed via `Option ℕ`. -/
@[expose] noncomputable def scOpt (S : SetSystem) : Option ℕ := by
  classical exact if S.Coverable then some S.optCoverSize else none

theorem scOpt_eq_some_iff {S : SetSystem} {k : ℕ} :
    scOpt S = some k ↔ S.Coverable ∧ S.optCoverSize = k := by
  classical
  unfold scOpt
  by_cases h : S.Coverable <;> simp [h]

theorem scOpt_eq_none_iff {S : SetSystem} : scOpt S = none ↔ ¬ S.Coverable := by
  classical
  unfold scOpt
  by_cases h : S.Coverable <;> simp [h]

/-- Two set systems have equal `scOpt` (up to an additive shift `d`) iff covers match up to `d`. -/
theorem scOpt_eq_map_add {S T : SetSystem} {d : ℕ}
    (hfwd : ∀ sub, IsSetCover S sub → ∃ sub', IsSetCover T sub' ∧ sub'.length + d ≤ sub.length)
    (hbwd : ∀ sub', IsSetCover T sub' → ∃ sub, IsSetCover S sub ∧ sub.length ≤ sub'.length + d) :
    scOpt S = (scOpt T).map (· + d) := by
  classical
  by_cases hT : T.Coverable
  · obtain ⟨subT, hsubT⟩ := (coverable_iff_exists_list T).mp hT
    obtain ⟨subS, hsubS, _⟩ := hbwd subT hsubT
    have hS : S.Coverable := (coverable_iff_exists_list S).mpr ⟨subS, hsubS⟩
    rw [scOpt_eq_some_iff.mpr ⟨hS, rfl⟩, scOpt_eq_some_iff.mpr ⟨hT, rfl⟩, Option.map_some]
    congr 1
    apply le_antisymm
    · obtain ⟨sub', hsub', hlen'⟩ :=
        (optCoverSize_le_iff_exists_list T T.optCoverSize).mp ⟨hT, le_rfl⟩
      obtain ⟨sub, hsub, hlen⟩ := hbwd sub' hsub'
      exact ((optCoverSize_le_iff_exists_list S (T.optCoverSize + d)).mpr
        ⟨sub, hsub, hlen.trans (by omega)⟩).2
    · obtain ⟨sub, hsub, hlen⟩ :=
        (optCoverSize_le_iff_exists_list S S.optCoverSize).mp ⟨hS, le_rfl⟩
      obtain ⟨sub', hsub', hlen'⟩ := hfwd sub hsub
      have hle' := ((optCoverSize_le_iff_exists_list T sub'.length).mpr ⟨sub', hsub', le_rfl⟩).2
      omega
  · have hS : ¬ S.Coverable := fun hSc => by
      obtain ⟨sub, hsub⟩ := (coverable_iff_exists_list S).mp hSc
      obtain ⟨sub', hsub', _⟩ := hfwd sub hsub
      exact hT ((coverable_iff_exists_list T).mpr ⟨sub', hsub'⟩)
    rw [scOpt_eq_none_iff.mpr hS, scOpt_eq_none_iff.mpr hT, Option.map_none]

/-! ### Normalized bounded-4 set systems and `normalizeSC` -/

/-- Normalized bounded-4 set system invariant: duplicate-free ground set, and every candidate set
is duplicate-free, of size `≤ 4`, and contained in `S.ground`. -/
@[expose] def NormalizedSC (S : SetSystem) : Prop :=
  S.ground.Nodup ∧ ∀ A ∈ S.sets, A.Nodup ∧ A.length ≤ 4 ∧ ∀ e ∈ A, e ∈ S.ground

/-- Maximum element label in `S.ground` (or `0` when empty). -/
@[expose] def scMaxElem (S : SetSystem) : ℕ :=
  S.ground.foldl max 0

theorem le_foldl_max (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a r ih => exact (le_max_left init a).trans (ih (max init a))

theorem mem_le_foldl_max {l : List ℕ} {init x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a r ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hr
    · exact (le_max_right init x).trans (le_foldl_max r (max init x))
    · exact ih hr

theorem le_scMaxElem {S : SetSystem} {e : ℕ} (he : e ∈ S.ground) : e ≤ scMaxElem S :=
  mem_le_foldl_max he

theorem scMaxElem_add_one_not_mem (S : SetSystem) : scMaxElem S + 1 ∉ S.ground := fun hm => by
  have := le_scMaxElem hm; omega

theorem foldl_max_le {l : List ℕ} {init M : ℕ} (hi : init ≤ M) (hl : ∀ x ∈ l, x ≤ M) :
    l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hi
  | cons a r ih =>
    exact ih (max_le hi (hl a List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)

/-- Normalize any bounded-4 `SetSystem` by deduplicating `ground` and intersecting/deduplicating
each set with `ground`. -/
@[expose] def normalizeSC (S : SetSystem) : SetSystem :=
  ⟨S.ground.eraseDups, S.sets.map (fun A => (A.filter (fun e => decide (e ∈ S.ground))).eraseDups)⟩

theorem normalizeSC_normalized {S : SetSystem} (h4 : ∀ A ∈ S.sets, A.length ≤ 4) :
    NormalizedSC (normalizeSC S) := by
  refine ⟨List.nodup_eraseDups _, fun A hA => ?_⟩
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  refine ⟨List.nodup_eraseDups _, ?_, fun e he => ?_⟩
  · exact ((List.Sublist.length_le (List.eraseDups_sublist _)).trans
      (List.length_filter_le _ _)).trans (h4 B hB)
  · have hf := List.mem_eraseDups.mp he
    exact List.mem_eraseDups.mpr (decide_eq_true_eq.mp (List.mem_filter.mp hf).2)

theorem normalizeSC_opt (S : SetSystem) : scOpt (normalizeSC S) = scOpt S := by
  have h := scOpt_eq_map_add (S := normalizeSC S) (T := S) (d := 0) ?_ ?_
  · simpa using h
  · intro sub ⟨hsub, hcov⟩
    classical
    let pick : List ℕ → List ℕ := fun A =>
      (S.sets.find? (fun B =>
        decide ((B.filter (fun e => decide (e ∈ S.ground))).eraseDups = A))).getD []
    refine ⟨sub.map pick, ⟨fun B hB => ?_, fun u hu => ?_⟩, by simp⟩
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      obtain ⟨B₀, hB₀, hEq⟩ := List.mem_map.mp (hsub A hA)
      cases hf : S.sets.find? (fun B =>
          decide ((B.filter (fun e => decide (e ∈ S.ground))).eraseDups = A)) with
      | none =>
        have := List.find?_eq_none.mp hf B₀ hB₀
        simp [hEq] at this
      | some B₁ =>
        simp only [pick, hf, Option.getD_some]
        exact List.mem_of_find?_eq_some hf
    · obtain ⟨A, hA, huA⟩ := hcov u (List.mem_eraseDups.mpr hu)
      obtain ⟨B₀, hB₀, hEq⟩ := List.mem_map.mp (hsub A hA)
      cases hf : S.sets.find? (fun B =>
          decide ((B.filter (fun e => decide (e ∈ S.ground))).eraseDups = A)) with
      | none =>
        have := List.find?_eq_none.mp hf B₀ hB₀
        simp [hEq] at this
      | some B₁ =>
        have hB1 : (B₁.filter (fun e => decide (e ∈ S.ground))).eraseDups = A := by
          have hs := List.find?_some hf; simp only [decide_eq_true_eq] at hs; exact hs
        refine ⟨pick A, List.mem_map.mpr ⟨A, hA, rfl⟩, ?_⟩
        simp only [pick, hf, Option.getD_some]
        rw [← hB1] at huA
        exact List.mem_of_mem_filter (List.mem_eraseDups.mp huA)
  · intro sub ⟨hsub, hcov⟩
    refine ⟨sub.map (fun B => (B.filter (fun e => decide (e ∈ S.ground))).eraseDups),
      ⟨fun A hA => ?_, fun u hu => ?_⟩, by simp⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
      exact List.mem_map.mpr ⟨B, hsub B hB, rfl⟩
    · have hu' : u ∈ S.ground := List.mem_eraseDups.mp hu
      obtain ⟨B, hB, huB⟩ := hcov u hu'
      refine ⟨(B.filter (fun e => decide (e ∈ S.ground))).eraseDups,
        List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨huB, decide_eq_true hu'⟩)

theorem normalizeSC_bounds (S : SetSystem) :
    (normalizeSC S).ground.length ≤ S.ground.length ∧
    (normalizeSC S).sets.length = S.sets.length ∧
    scMaxElem (normalizeSC S) ≤ scMaxElem S := by
  refine ⟨List.Sublist.length_le (List.eraseDups_sublist _), by simp [normalizeSC], ?_⟩
  exact foldl_max_le (Nat.zero_le _) fun e he => le_scMaxElem (List.mem_eraseDups.mp he)

/-! ### Primitive SetSystem operations: `scDropSet`, `scTakeSet`, `scDropElem`, `scMergeFreq2` -/

/-- Delete one copy of set `A` from `S.sets` (keeping `S.ground`). -/
@[expose] def scDropSet (S : SetSystem) (A : List ℕ) : SetSystem :=
  ⟨S.ground, S.sets.erase A⟩

/-- Select set `A`: remove `A` from `S.sets`, remove all elements of `A` from `S.ground` and from
every remaining set. -/
@[expose] def scTakeSet (S : SetSystem) (A : List ℕ) : SetSystem :=
  ⟨S.ground.filter (fun e => decide (e ∉ A)),
   (S.sets.erase A).map (fun B => B.filter (fun e => decide (e ∉ A)))⟩

/-- Delete element `e` from `S.ground` and from every set in `S.sets`. -/
@[expose] def scDropElem (S : SetSystem) (e : ℕ) : SetSystem :=
  ⟨S.ground.filter (· ≠ e), S.sets.map (fun B => B.filter (· ≠ e))⟩

/-- SC-R4 merge: given a frequency-2 element `u` whose two sets are size-2 sets `A₁ = [u, a]` and
`A₂ = [u, b]`, delete `u, a, b` and `A₁, A₂`, introduce fresh element `z = scMaxElem S + 1`,
replace `{a, b}` by `z` in every remaining set, and add the size-1 set `[z]`. -/
@[expose] def scMergeFreq2 (S : SetSystem) (u a b : ℕ) (A₁ A₂ : List ℕ) : SetSystem :=
  let z := scMaxElem S + 1
  let rem := (S.sets.erase A₁).erase A₂
  let repl : List ℕ → List ℕ := fun B =>
    let B' := B.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))
    if a ∈ B ∨ b ∈ B then z :: B' else B'
  ⟨z :: S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)),
   [z] :: rem.map repl⟩

theorem scDropSet_normalized {S : SetSystem} (hS : NormalizedSC S) (A : List ℕ) :
    NormalizedSC (scDropSet S A) :=
  ⟨hS.1, fun B hB => hS.2 B (List.mem_of_mem_erase hB)⟩

theorem scTakeSet_normalized {S : SetSystem} (hS : NormalizedSC S) (A : List ℕ) :
    NormalizedSC (scTakeSet S A) := by
  refine ⟨hS.1.filter _, fun B hB => ?_⟩
  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
  obtain ⟨hnd, hlen, hsub⟩ := hS.2 B₀ (List.mem_of_mem_erase hB₀)
  refine ⟨hnd.filter _, (List.length_filter_le _ _).trans hlen, fun e he => ?_⟩
  have h1 := List.mem_filter.mp he
  exact List.mem_filter.mpr ⟨hsub e h1.1, h1.2⟩

theorem scDropElem_normalized {S : SetSystem} (hS : NormalizedSC S) (e : ℕ) :
    NormalizedSC (scDropElem S e) := by
  refine ⟨hS.1.filter _, fun B hB => ?_⟩
  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
  obtain ⟨hnd, hlen, hsub⟩ := hS.2 B₀ hB₀
  refine ⟨hnd.filter _, (List.length_filter_le _ _).trans hlen, fun x hx => ?_⟩
  have h1 := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨hsub x h1.1, h1.2⟩

theorem scMergeFreq2_normalized {S : SetSystem} (hS : NormalizedSC S)
    {u a b : ℕ} {A₁ A₂ : List ℕ} :
    NormalizedSC (scMergeFreq2 S u a b A₁ A₂) := by
  set z := scMaxElem S + 1
  have hz_not : z ∉ S.ground := scMaxElem_add_one_not_mem S
  refine ⟨List.nodup_cons.mpr ⟨fun hm => hz_not (List.mem_of_mem_filter hm), hS.1.filter _⟩,
    fun B hB => ?_⟩
  simp only [scMergeFreq2, List.mem_cons, List.mem_map] at hB
  rcases hB with rfl | ⟨B₀, hB₀, rfl⟩
  · exact ⟨List.nodup_singleton _, by simp, fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact List.mem_cons_self⟩
  · obtain ⟨hnd, hlen, hsub⟩ :=
      hS.2 B₀ (List.mem_of_mem_erase (List.mem_of_mem_erase hB₀))
    by_cases hab : a ∈ B₀ ∨ b ∈ B₀
    · simp only [hab, ↓reduceIte]
      have hlt : (B₀.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).length < B₀.length := by
        rcases hab with ha | hb
        · exact List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
        · exact List.length_filter_lt_length_iff_exists.mpr ⟨b, hb, by simp⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => hz_not (hsub z (List.mem_of_mem_filter hm)),
        hnd.filter _⟩, by simp only [List.length_cons]; omega, fun e he => ?_⟩
      simp only [List.mem_cons] at he
      rcases he with rfl | he'
      · exact List.mem_cons_self
      · have hf := List.mem_filter.mp he'
        exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hsub e hf.1, hf.2⟩)
    · simp only [hab, ↓reduceIte]
      refine ⟨hnd.filter _, (List.length_filter_le _ _).trans hlen, fun e he => ?_⟩
      have hf := List.mem_filter.mp he
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hsub e hf.1, hf.2⟩)

/-! ### Measure drop lemmas for primitive operations -/

theorem elemFreq_perm_sets {U : List ℕ} {C₁ C₂ : List (List ℕ)} (hp : C₁.Perm C₂) (e : ℕ) :
    elemFreq ⟨U, C₁⟩ e = elemFreq ⟨U, C₂⟩ e :=
  hp.countP_eq _

theorem scMeasure_perm_sets {U : List ℕ} {C₁ C₂ : List (List ℕ)} (hp : C₁.Perm C₂) :
    scMeasure ⟨U, C₁⟩ = scMeasure ⟨U, C₂⟩ := by
  unfold scMeasure
  congr 1
  · congr 1; apply List.map_congr_left; intro e _; rw [elemFreq_perm_sets hp e]
  · exact (hp.map _).sum_eq

private theorem sum_map_add_sub {α : Type*} (l : List α) (f g : α → ℕ)
    (hle : ∀ x ∈ l, g x ≤ f x) :
    (l.map g).sum + (l.map (fun x => f x - g x)).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a List.mem_cons_self
    have h2 := ih fun x hx => hle x (List.mem_cons_of_mem _ hx)
    omega

theorem scDropSet_measure {S : SetSystem} {A : List ℕ} (hA : A ∈ S.sets) :
    scMeasure (scDropSet S A) + setWeight A.length +
      (S.ground.map (fun e => elemWeight (elemFreq S e) -
        elemWeight (elemFreq (scDropSet S A) e))).sum = scMeasure S := by
  have hp : S.sets.Perm (A :: S.sets.erase A) := List.perm_cons_erase hA
  have hfreq_le : ∀ e ∈ S.ground, elemFreq (scDropSet S A) e ≤ elemFreq S e := fun e _ => by
    unfold elemFreq scDropSet
    dsimp only
    rw [hp.countP_eq, List.countP_cons]; split_ifs <;> omega
  have h1 := sum_map_add_sub S.ground (fun e => elemWeight (elemFreq S e))
    (fun e => elemWeight (elemFreq (scDropSet S A) e))
    fun e he => elemWeight_mono (hfreq_le e he)
  have h2 : (S.sets.map (fun B => setWeight B.length)).sum =
      setWeight A.length + ((S.sets.erase A).map (fun B => setWeight B.length)).sum := by
    rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]
  have hsc : scMeasure (scDropSet S A) =
      (S.ground.map (fun e => elemWeight (elemFreq (scDropSet S A) e))).sum +
      ((S.sets.erase A).map (fun B => setWeight B.length)).sum := rfl
  unfold scMeasure at hsc ⊢
  omega

theorem scDropSet_measure_le (S : SetSystem) (A : List ℕ) :
    scMeasure (scDropSet S A) ≤ scMeasure S := by
  by_cases hA : A ∈ S.sets
  · have := scDropSet_measure hA; omega
  · simp [scDropSet, List.erase_of_not_mem hA]

private theorem list_sum_filter_split {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons] <;> omega

theorem scDropElem_measure {S : SetSystem} {e : ℕ} (he : e ∈ S.ground) :
    scMeasure (scDropElem S e) + elemWeight (elemFreq S e) ≤ scMeasure S := by
  have hfreq_eq : ∀ x ∈ S.ground.filter (· ≠ e),
      elemFreq (scDropElem S e) x = elemFreq S x := fun x hx => by
    have hne : x ≠ e := by simpa using (List.mem_filter.mp hx).2
    unfold elemFreq scDropElem
    dsimp only
    rw [List.countP_map]
    congr 1; funext B
    exact decide_eq_decide.mpr ⟨fun h => (List.mem_filter.mp h).1,
      fun h => List.mem_filter.mpr ⟨h, decide_eq_true hne⟩⟩
  have hU_split := list_sum_filter_split S.ground (fun x => decide (x ≠ e))
    (fun x => elemWeight (elemFreq S x))
  have hU_e : elemWeight (elemFreq S e) ≤
      ((S.ground.filter (fun x => !decide (x ≠ e))).map
        (fun x => elemWeight (elemFreq S x))).sum := by
    have hmem : e ∈ S.ground.filter (fun x => !decide (x ≠ e)) :=
      List.mem_filter.mpr ⟨he, by simp⟩
    have hp := List.perm_cons_erase hmem
    rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]; omega
  have hU_rem : ((S.ground.filter (· ≠ e)).map
      (fun x => elemWeight (elemFreq (scDropElem S e) x))).sum =
      ((S.ground.filter (· ≠ e)).map (fun x => elemWeight (elemFreq S x))).sum := by
    congr 1; exact List.map_congr_left fun x hx => by rw [hfreq_eq x hx]
  have hC_le : ((S.sets.map (fun B => B.filter (· ≠ e))).map (fun B => setWeight B.length)).sum ≤
      (S.sets.map (fun B => setWeight B.length)).sum := by
    induction S.sets with
    | nil => simp
    | cons B r ih =>
      simp only [List.map_cons, List.sum_cons]
      have := setWeight_mono (List.length_filter_le (· ≠ e) B)
      omega
  have hsc : scMeasure (scDropElem S e) =
      ((S.ground.filter (· ≠ e)).map (fun x => elemWeight (elemFreq (scDropElem S e) x))).sum +
      ((S.sets.map (fun B => B.filter (· ≠ e))).map (fun B => setWeight B.length)).sum := rfl
  unfold scMeasure at hsc ⊢
  omega

theorem scTakeSet_measure {S : SetSystem} {A : List ℕ} (hA : A ∈ S.sets) :
    scMeasure (scTakeSet S A) + setWeight A.length +
      ((S.ground.filter (fun e => decide (e ∈ A))).map (fun e => elemWeight (elemFreq S e))).sum +
      ((S.sets.erase A).map (fun B => setWeight B.length -
        setWeight (B.filter (fun e => decide (e ∉ A))).length)).sum ≤ scMeasure S := by
  have hp : S.sets.Perm (A :: S.sets.erase A) := List.perm_cons_erase hA
  have hfreq_le : ∀ x ∈ S.ground.filter (fun e => decide (e ∉ A)),
      elemFreq (scTakeSet S A) x ≤ elemFreq S x := fun x hx => by
    have hxn : x ∉ A := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    unfold elemFreq scTakeSet
    dsimp only
    rw [List.countP_map, hp.countP_eq, List.countP_cons]
    have hmap : (S.sets.erase A).countP
        ((fun B => decide (x ∈ B)) ∘ fun B => B.filter (fun e => decide (e ∉ A))) =
        (S.sets.erase A).countP (fun B => decide (x ∈ B)) := by
      congr 1; funext B
      exact decide_eq_decide.mpr ⟨fun h => (List.mem_filter.mp h).1,
        fun h => List.mem_filter.mpr ⟨h, decide_eq_true hxn⟩⟩
    rw [hmap]; split_ifs <;> omega
  have hU_split := list_sum_filter_split S.ground (fun e => decide (e ∉ A))
    (fun e => elemWeight (elemFreq S e))
  have hU_not : (S.ground.filter (fun e => !decide (e ∉ A))) =
      S.ground.filter (fun e => decide (e ∈ A)) := by
    congr 1; funext e; by_cases h : e ∈ A <;> simp [h]
  rw [hU_not] at hU_split
  have hU_rem : ((S.ground.filter (fun e => decide (e ∉ A))).map
      (fun e => elemWeight (elemFreq (scTakeSet S A) e))).sum ≤
      ((S.ground.filter (fun e => decide (e ∉ A))).map
        (fun e => elemWeight (elemFreq S e))).sum := by
    have := sum_map_add_sub (S.ground.filter (fun e => decide (e ∉ A)))
      (fun e => elemWeight (elemFreq S e))
      (fun e => elemWeight (elemFreq (scTakeSet S A) e))
      fun x hx => elemWeight_mono (hfreq_le x hx)
    omega
  have hC_sub := sum_map_add_sub (S.sets.erase A) (fun B => setWeight B.length)
    (fun B => setWeight (B.filter (fun e => decide (e ∉ A))).length)
    fun B _ => setWeight_mono (List.length_filter_le _ B)
  have hC_perm : (S.sets.map (fun B => setWeight B.length)).sum =
      setWeight A.length + ((S.sets.erase A).map (fun B => setWeight B.length)).sum := by
    rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons]
  have hC_map : (((S.sets.erase A).map (fun B => B.filter (fun e => decide (e ∉ A)))).map
      (fun B => setWeight B.length)).sum =
      ((S.sets.erase A).map
        (fun B => setWeight (B.filter (fun e => decide (e ∉ A))).length)).sum := by
    rw [List.map_map]; rfl
  have hsc : scMeasure (scTakeSet S A) =
      ((S.ground.filter (fun e => decide (e ∉ A))).map
        (fun e => elemWeight (elemFreq (scTakeSet S A) e))).sum +
      (((S.sets.erase A).map (fun B => B.filter (fun e => decide (e ∉ A)))).map
        (fun B => setWeight B.length)).sum := rfl
  unfold scMeasure at hsc ⊢
  rw [hC_map] at hsc
  omega

theorem scTakeSet_measure_le {S : SetSystem} {A : List ℕ} (hA : A ∈ S.sets) :
    scMeasure (scTakeSet S A) ≤ scMeasure S := by
  have := scTakeSet_measure hA; omega

/-- Measure strictly drops under SC-R4 (`scMergeFreq2`) by at least `14`: two size-2 sets
(`2 * 37 = 74`) are deleted while the single new element `z` adds at most `60`. -/
theorem scMergeFreq2_measure_lt {S : SetSystem}
    {u a b : ℕ} {A₁ A₂ : List ℕ} (hA₁ : A₁ ∈ S.sets) (hA₂ : A₂ ∈ S.sets.erase A₁)
    (hlen1 : A₁.length = 2) (hlen2 : A₂.length = 2) :
    scMeasure (scMergeFreq2 S u a b A₁ A₂) + 14 ≤ scMeasure S := by
  set T := scMergeFreq2 S u a b A₁ A₂
  set z := scMaxElem S + 1
  set rem := (S.sets.erase A₁).erase A₂
  set repl : List ℕ → List ℕ := fun B =>
    let B' := B.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))
    if a ∈ B ∨ b ∈ B then z :: B' else B'
  have hp1 : S.sets.Perm (A₁ :: S.sets.erase A₁) := List.perm_cons_erase hA₁
  have hp2 : (S.sets.erase A₁).Perm (A₂ :: rem) := List.perm_cons_erase hA₂
  have hp : S.sets.Perm (A₁ :: A₂ :: rem) := hp1.trans (hp2.cons A₁)
  -- Element weights: every surviving element x ∉ {u, a, b} has freq_T(x) ≤ freq_S(x)
  have hfreq_le : ∀ x ∈ S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)),
      elemFreq T x ≤ elemFreq S x := fun x hx => by
    have hxp := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    have hx_ne_z : x ≠ z := fun e => by
      have hm := List.mem_of_mem_filter hx
      rw [e] at hm
      exact scMaxElem_add_one_not_mem S hm
    have hcount_rem : rem.countP (fun B => decide (x ∈ repl B)) =
        rem.countP (fun B => decide (x ∈ B)) := by
      congr 1; funext B
      simp only [repl]
      by_cases hab : a ∈ B ∨ b ∈ B
      · simp only [hab, ↓reduceIte]
        exact decide_eq_decide.mpr ⟨fun h => by
          rcases List.mem_cons.mp h with rfl | hf
          · exact absurd rfl hx_ne_z
          · exact (List.mem_filter.mp hf).1,
          fun h => List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, decide_eq_true hxp⟩)⟩
      · simp only [hab, ↓reduceIte]
        exact decide_eq_decide.mpr ⟨fun h => (List.mem_filter.mp h).1,
          fun h => List.mem_filter.mpr ⟨h, decide_eq_true hxp⟩⟩
    have hT_eq : elemFreq T x = rem.countP (fun B => decide (x ∈ repl B)) := by
      have hT_sets : T.sets = [z] :: rem.map repl := rfl
      unfold elemFreq
      rw [hT_sets, List.countP_cons, List.countP_map]
      have hne : decide (x ∈ [z]) = false :=
        decide_eq_false (by simp only [List.mem_singleton]; exact hx_ne_z)
      rw [hne]; rfl
    rw [hT_eq, hcount_rem]
    unfold elemFreq
    rw [hp.countP_eq, List.countP_cons, List.countP_cons]
    split_ifs <;> omega
  have hU_rem : ((S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).map
      (fun x => elemWeight (elemFreq T x))).sum ≤
      (S.ground.map (fun x => elemWeight (elemFreq S x))).sum := by
    have h1 : ((S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).map
        (fun x => elemWeight (elemFreq T x))).sum ≤
        ((S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).map
          (fun x => elemWeight (elemFreq S x))).sum := by
      have := sum_map_add_sub (S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)))
        (fun x => elemWeight (elemFreq S x)) (fun x => elemWeight (elemFreq T x))
        fun x hx => elemWeight_mono (hfreq_le x hx)
      omega
    have h2 := list_sum_filter_split S.ground (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))
      (fun x => elemWeight (elemFreq S x))
    omega
  -- Set weights: [z] has weight 0, every B ∈ rem has (repl B).length ≤ B.length, A₁,A₂ drop 74!
  have hrepl_le : ∀ B ∈ rem, (repl B).length ≤ B.length := fun B _ => by
    simp only [repl]
    by_cases hab : a ∈ B ∨ b ∈ B
    · simp only [hab, ↓reduceIte, List.length_cons]
      have hlt : (B.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).length < B.length := by
        rcases hab with ha | hb
        · exact List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
        · exact List.length_filter_lt_length_iff_exists.mpr ⟨b, hb, by simp⟩
      omega
    · simp only [hab, ↓reduceIte]; exact List.length_filter_le _ B
  have hC_rem : ((rem.map repl).map (fun B => setWeight B.length)).sum ≤
      (rem.map (fun B => setWeight B.length)).sum := by
    have haux : ∀ l : List (List ℕ), (∀ B ∈ l, (repl B).length ≤ B.length) →
        ((l.map repl).map (fun B => setWeight B.length)).sum ≤
          (l.map (fun B => setWeight B.length)).sum := fun l => by
      induction l with
      | nil => intro _; simp
      | cons B r ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        have h1 := setWeight_mono (h B List.mem_cons_self)
        have h2 := ih fun X hX => h X (List.mem_cons_of_mem _ hX)
        omega
    exact haux rem hrepl_le
  have hC_perm : (S.sets.map (fun B => setWeight B.length)).sum =
      74 + (rem.map (fun B => setWeight B.length)).sum := by
    rw [(hp.map _).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      hlen1, hlen2]
    change 37 + (37 + _) = 74 + _
    omega
  have hz_w : elemWeight (elemFreq T z) ≤ 60 := elemWeight_le_60 _
  have hT_m : scMeasure T = elemWeight (elemFreq T z) +
      ((S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))).map
        (fun x => elemWeight (elemFreq T x))).sum +
      ((rem.map repl).map (fun B => setWeight B.length)).sum := by
    have hTg : T.ground = z :: S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)) := rfl
    have hTs : T.sets = [z] :: rem.map repl := rfl
    unfold scMeasure
    rw [hTg, hTs, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.length_singleton]
    change _ + _ + (0 + _) = _
    omega
  unfold scMeasure at hT_m ⊢
  omega

/-- Exact optimality preservation under SC-R4 (`scMergeFreq2`):
`scOpt S = (scOpt T).map (· + 1)`. -/
theorem scMergeFreq2_opt {S : SetSystem} (hS : NormalizedSC S)
    {u a b : ℕ} {A₁ A₂ : List ℕ} (hA₁ : A₁ ∈ S.sets) (hA₂ : A₂ ∈ S.sets.erase A₁)
    (hu_g : u ∈ S.ground) (ha_g : a ∈ S.ground) (hb_g : b ∈ S.ground)
    (hA1_eq : A₁.Perm [u, a]) (hA2_eq : A₂.Perm [u, b])
    (hu_ne_a : u ≠ a) (hu_ne_b : u ≠ b) (ha_ne_b : a ≠ b)
    (hu_only : ∀ B ∈ (S.sets.erase A₁).erase A₂, u ∉ B) :
    scOpt S = (scOpt (scMergeFreq2 S u a b A₁ A₂)).map (· + 1) := by
  set T := scMergeFreq2 S u a b A₁ A₂
  set z := scMaxElem S + 1
  set rem := (S.sets.erase A₁).erase A₂
  set repl : List ℕ → List ℕ := fun B =>
    let B' := B.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))
    if a ∈ B ∨ b ∈ B then z :: B' else B'
  have hp : S.sets.Perm (A₁ :: A₂ :: rem) :=
    (List.perm_cons_erase hA₁).trans ((List.perm_cons_erase hA₂).cons A₁)
  have hA₂S : A₂ ∈ S.sets := List.mem_of_mem_erase hA₂
  have hA1_mem : ∀ x, x ∈ A₁ ↔ x = u ∨ x = a := fun x => by
    rw [hA1_eq.mem_iff]; simp
  have hA2_mem : ∀ x, x ∈ A₂ ↔ x = u ∨ x = b := fun x => by
    rw [hA2_eq.mem_iff]; simp
  have hz_not : z ∉ S.ground := scMaxElem_add_one_not_mem S
  apply scOpt_eq_map_add
  · -- Forward: cover `sub` of `S` → cover `sub'` of `T` with `sub'.length + 1 ≤ sub.length`
    intro sub ⟨hsub, hcov⟩
    have hrem_mem : ∀ B ∈ sub, B ≠ A₁ → B ≠ A₂ → B ∈ rem := fun B hB h1 h2 => by
      have hm := hp.subset (hsub B hB); simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hr
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hr
    let rest := sub.filter (fun B => decide (B ≠ A₁ ∧ B ≠ A₂))
    have hrest_rem : ∀ B ∈ rest, B ∈ rem := fun B hB => by
      have hf := List.mem_filter.mp hB
      have hp' := decide_eq_true_eq.mp hf.2
      exact hrem_mem B hf.1 hp'.1 hp'.2
    have hrest_cov_other : ∀ e ∈ S.ground, e ≠ u → e ≠ a → e ≠ b →
        ∃ B ∈ rest, e ∈ B := fun e he heu hea heb => by
      obtain ⟨B, hBsub, heB⟩ := hcov e he
      have h1 : B ≠ A₁ := fun h => by
        rw [h, hA1_mem] at heB; rcases heB with rfl | rfl <;> contradiction
      have h2 : B ≠ A₂ := fun h => by
        rw [h, hA2_mem] at heB; rcases heB with rfl | rfl <;> contradiction
      exact ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true ⟨h1, h2⟩⟩, heB⟩
    have h1or2 : A₁ ∈ sub ∨ A₂ ∈ sub := by
      obtain ⟨B, hBsub, huB⟩ := hcov u hu_g
      by_cases h1 : B = A₁
      · exact Or.inl (h1 ▸ hBsub)
      · by_cases h2 : B = A₂
        · exact Or.inr (h2 ▸ hBsub)
        · exact absurd huB (hu_only B (hrem_mem B hBsub h1 h2))
    have hmap_other : ∀ e ∈ S.ground.filter (fun x => decide (x ≠ u ∧ x ≠ a ∧ x ≠ b)),
        ∃ X ∈ rest.map repl, e ∈ X := fun e he => by
      have hf := List.mem_filter.mp he
      have hp' := decide_eq_true_eq.mp hf.2
      obtain ⟨B, hB, heB⟩ := hrest_cov_other e hf.1 hp'.1 hp'.2.1 hp'.2.2
      refine ⟨repl B, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      simp only [repl]
      split_ifs
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨heB, decide_eq_true hp'⟩)
      · exact List.mem_filter.mpr ⟨heB, decide_eq_true hp'⟩
    by_cases hboth : A₁ ∈ sub ∧ A₂ ∈ sub
    · -- Both A₁ and A₂ in sub: take `[z] :: rest.map repl`!
      have hne12 : A₁ ≠ A₂ := fun h => by
        have := (hA1_mem b).mp (h ▸ (hA2_mem b).mpr (Or.inr rfl))
        rcases this with h' | h'
        · exact hu_ne_b h'.symm
        · exact ha_ne_b h'.symm
      have hlen : rest.length + 2 ≤ sub.length := by
        have hp1 := List.perm_cons_erase hboth.1
        have hA2_e : A₂ ∈ sub.erase A₁ := (List.mem_erase_of_ne hne12.symm).mpr hboth.2
        have hp2 := hp1.trans ((List.perm_cons_erase hA2_e).cons A₁)
        have hfl := (hp2.filter (fun B => decide (B ≠ A₁ ∧ B ≠ A₂))).length_eq
        rw [List.filter_cons, List.filter_cons] at hfl
        have hf1 : decide (A₁ ≠ A₁ ∧ A₁ ≠ A₂) = false := by simp
        have hf2 : decide (A₂ ≠ A₁ ∧ A₂ ≠ A₂) = false := by simp
        rw [hf1, hf2] at hfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hfl
        have hle := List.length_filter_le (fun B => decide (B ≠ A₁ ∧ B ≠ A₂))
          ((sub.erase A₁).erase A₂)
        have hpl := hp2.length_eq; simp only [List.length_cons] at hpl
        change rest.length = _ at hfl; omega
      refine ⟨[z] :: rest.map repl, ⟨?_, ?_⟩,
        by simp only [List.length_cons, List.length_map]; omega⟩
      · intro X hX
        simp only [List.mem_cons, List.mem_map] at hX
        rcases hX with rfl | ⟨B, hB, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B, hrest_rem B hB, rfl⟩)
      · intro e he
        simp only [T, scMergeFreq2, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨[z], List.mem_cons_self, List.mem_cons_self⟩
        · obtain ⟨X, hX, heX⟩ := hmap_other e he'
          exact ⟨X, List.mem_cons_of_mem _ hX, heX⟩
    · -- Exactly one of A₁, A₂ in sub: take `rest.map repl`!
      have hlen : rest.length + 1 ≤ sub.length := by
        rcases h1or2 with h1 | h2
        · have hp1 := List.perm_cons_erase h1
          have hfl := (hp1.filter (fun B => decide (B ≠ A₁ ∧ B ≠ A₂))).length_eq
          rw [List.filter_cons] at hfl
          have hf1 : decide (A₁ ≠ A₁ ∧ A₁ ≠ A₂) = false := by simp
          rw [hf1] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
          have hle := List.length_filter_le (fun B => decide (B ≠ A₁ ∧ B ≠ A₂)) (sub.erase A₁)
          have hpl := hp1.length_eq; simp only [List.length_cons] at hpl
          change rest.length = _ at hfl; omega
        · have hp1 := List.perm_cons_erase h2
          have hfl := (hp1.filter (fun B => decide (B ≠ A₁ ∧ B ≠ A₂))).length_eq
          rw [List.filter_cons] at hfl
          have hf2 : decide (A₂ ≠ A₁ ∧ A₂ ≠ A₂) = false := by simp
          rw [hf2] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
          have hle := List.length_filter_le (fun B => decide (B ≠ A₁ ∧ B ≠ A₂)) (sub.erase A₂)
          have hpl := hp1.length_eq; simp only [List.length_cons] at hpl
          change rest.length = _ at hfl; omega
      have hz_cov : ∃ B ∈ rest, a ∈ B ∨ b ∈ B := by
        rcases h1or2 with h1 | h2
        · have hnot2 : A₂ ∉ sub := fun h2 => hboth ⟨h1, h2⟩
          obtain ⟨B, hBsub, hbB⟩ := hcov b hb_g
          have hne1 : B ≠ A₁ := fun h => by
            rw [h, hA1_mem] at hbB; rcases hbB with h' | h'
            · exact hu_ne_b h'.symm
            · exact ha_ne_b h'.symm
          have hne2 : B ≠ A₂ := fun h => hnot2 (h ▸ hBsub)
          exact ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true ⟨hne1, hne2⟩⟩, Or.inr hbB⟩
        · have hnot1 : A₁ ∉ sub := fun h1 => hboth ⟨h1, h2⟩
          obtain ⟨B, hBsub, haB⟩ := hcov a ha_g
          have hne1 : B ≠ A₁ := fun h => hnot1 (h ▸ hBsub)
          have hne2 : B ≠ A₂ := fun h => by
            rw [h, hA2_mem] at haB; rcases haB with h' | h'
            · exact hu_ne_a h'.symm
            · exact ha_ne_b h'
          exact ⟨B, List.mem_filter.mpr ⟨hBsub, decide_eq_true ⟨hne1, hne2⟩⟩, Or.inl haB⟩
      refine ⟨rest.map repl, ⟨fun X hX => ?_, fun e he => ?_⟩,
        by simp only [List.length_map]; omega⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hX
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨B, hrest_rem B hB, rfl⟩)
      · simp only [T, scMergeFreq2, List.mem_cons] at he
        rcases he with rfl | he'
        · obtain ⟨B, hB, hab⟩ := hz_cov
          refine ⟨repl B, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
          simp only [repl, hab, ↓reduceIte]
          exact List.mem_cons_self
        · exact hmap_other e he'
  · -- Backward: cover `sub'` of `T` → cover `sub` of `S` with `sub.length ≤ sub'.length + 1`
    intro sub' ⟨hsub', hcov'⟩
    classical
    let rest' := sub'.filter (· ≠ [z])
    have hrest'_map : ∀ X ∈ rest', ∃ B ∈ rem, repl B = X := fun X hX => by
      have hf := List.mem_filter.mp hX
      have hm := hsub' X hf.1
      simp only [T, scMergeFreq2, List.mem_cons, List.mem_map] at hm
      rcases hm with hEq | ⟨B, hB, rfl⟩
      · exact absurd hEq (by simpa using hf.2)
      · exact ⟨B, hB, rfl⟩
    let lift : List ℕ → List ℕ := fun X =>
      if h : ∃ B ∈ rem, repl B = X then h.choose else []
    have hlift_spec : ∀ X ∈ rest', lift X ∈ rem ∧ repl (lift X) = X := fun X hX => by
      have hex := hrest'_map X hX
      simp only [lift, hex, ↓reduceDIte]
      exact hex.choose_spec
    let lifted := rest'.map lift
    have hlifted_S : ∀ B ∈ lifted, B ∈ S.sets := fun B hB => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
      exact List.mem_of_mem_erase (List.mem_of_mem_erase (hlift_spec X hX).1)
    have hlifted_other : ∀ e ∈ S.ground, e ≠ u → e ≠ a → e ≠ b → ∃ B ∈ lifted, e ∈ B :=
      fun e he heu hea heb => by
        have heT : e ∈ T.ground := List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨he, decide_eq_true ⟨heu, hea, heb⟩⟩)
        obtain ⟨X, hX, heX⟩ := hcov' e heT
        have hX_ne : X ≠ [z] := fun h => by
          rw [h, List.mem_singleton] at heX; exact hz_not (heX ▸ he)
        have hXr : X ∈ rest' := List.mem_filter.mpr ⟨hX, by simp [hX_ne]⟩
        obtain ⟨_, hrepl⟩ := hlift_spec X hXr
        refine ⟨lift X, List.mem_map.mpr ⟨X, hXr, rfl⟩, ?_⟩
        rw [← hrepl] at heX
        simp only [repl] at heX
        split_ifs at heX with hab
        · simp only [List.mem_cons] at heX
          rcases heX with hze | he'
          · exact absurd (hze ▸ he) hz_not
          · exact List.mem_of_mem_filter he'
        · exact List.mem_of_mem_filter heX
    by_cases hz_in : [z] ∈ sub'
    · -- `[z] ∈ sub'`: use `A₁ :: A₂ :: lifted`!
      have hlen : rest'.length + 1 ≤ sub'.length := by
        have hp1 := List.perm_cons_erase hz_in
        have hfl := (hp1.filter (· ≠ [z])).length_eq
        rw [List.filter_cons] at hfl
        have hf : decide ([z] ≠ [z]) = false := by simp
        rw [hf] at hfl; simp only [Bool.false_eq_true, ↓reduceIte] at hfl
        have hle := List.length_filter_le (· ≠ [z]) (sub'.erase [z])
        have hpl := hp1.length_eq; simp only [List.length_cons] at hpl
        change rest'.length = _ at hfl; omega
      refine ⟨A₁ :: A₂ :: lifted, ⟨fun B hB => ?_, fun e he => ?_⟩,
        by simp only [List.length_cons, lifted, List.length_map]; omega⟩
      · simp only [List.mem_cons] at hB
        rcases hB with rfl | rfl | hr
        · exact hA₁
        · exact hA₂S
        · exact hlifted_S B hr
      · by_cases heu : e = u
        · exact ⟨A₁, List.mem_cons_self, (hA1_mem e).mpr (Or.inl heu)⟩
        · by_cases hea : e = a
          · exact ⟨A₁, List.mem_cons_self, (hA1_mem e).mpr (Or.inr hea)⟩
          · by_cases heb : e = b
            · exact ⟨A₂, List.mem_cons_of_mem _ List.mem_cons_self, (hA2_mem e).mpr (Or.inr heb)⟩
            · obtain ⟨B, hB, heB⟩ := hlifted_other e he heu hea heb
              exact ⟨B, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB), heB⟩
    · -- `[z] ∉ sub'`: some X ∈ rest' covers z, so lift X covers a or b!
      obtain ⟨X, hX, hzX⟩ := hcov' z List.mem_cons_self
      have hX_ne : X ≠ [z] := fun h => hz_in (h ▸ hX)
      have hXr : X ∈ rest' := List.mem_filter.mpr ⟨hX, decide_eq_true hX_ne⟩
      obtain ⟨hBrem, hrepl⟩ := hlift_spec X hXr
      have hab : a ∈ lift X ∨ b ∈ lift X := by
        by_contra hnot
        rw [← hrepl] at hzX
        simp only [repl, hnot, ↓reduceIte] at hzX
        exact hz_not ((hS.2 (lift X) (List.mem_of_mem_erase (List.mem_of_mem_erase hBrem))).2.2
          z (List.mem_of_mem_filter hzX))
      have hlen : lifted.length ≤ sub'.length := by
        rw [show lifted.length = rest'.length from List.length_map _]
        exact List.length_filter_le (· ≠ [z]) sub'
      rcases hab with haB | hbB
      · refine ⟨A₂ :: lifted, ⟨fun B hB => ?_, fun e he => ?_⟩,
          by simp only [List.length_cons]; omega⟩
        · simp only [List.mem_cons] at hB
          rcases hB with rfl | hr
          · exact hA₂S
          · exact hlifted_S B hr
        · by_cases heu : e = u
          · exact ⟨A₂, List.mem_cons_self, (hA2_mem e).mpr (Or.inl heu)⟩
          · by_cases heb : e = b
            · exact ⟨A₂, List.mem_cons_self, (hA2_mem e).mpr (Or.inr heb)⟩
            · by_cases hea : e = a
              · exact ⟨lift X, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨X, hXr, rfl⟩), hea ▸ haB⟩
              · obtain ⟨B, hB, heB⟩ := hlifted_other e he heu hea heb
                exact ⟨B, List.mem_cons_of_mem _ hB, heB⟩
      · refine ⟨A₁ :: lifted, ⟨fun B hB => ?_, fun e he => ?_⟩,
          by simp only [List.length_cons]; omega⟩
        · simp only [List.mem_cons] at hB
          rcases hB with rfl | hr
          · exact hA₁
          · exact hlifted_S B hr
        · by_cases heu : e = u
          · exact ⟨A₁, List.mem_cons_self, (hA1_mem e).mpr (Or.inl heu)⟩
          · by_cases hea : e = a
            · exact ⟨A₁, List.mem_cons_self, (hA1_mem e).mpr (Or.inr hea)⟩
            · by_cases heb : e = b
              · exact ⟨lift X, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨X, hXr, rfl⟩), heb ▸ hbB⟩
              · obtain ⟨B, hB, heB⟩ := hlifted_other e he heu hea heb
                exact ⟨B, List.mem_cons_of_mem _ hB, heB⟩

/-! ### Semantic characterization and equation API lemmas -/

theorem elemWeight_zero : elemWeight 0 = 0 := rfl
theorem elemWeight_one : elemWeight 1 = 0 := rfl
theorem elemWeight_two : elemWeight 2 = 17 := rfl
theorem elemWeight_three : elemWeight 3 = 46 := rfl
theorem elemWeight_four : elemWeight 4 = 57 := rfl
theorem elemWeight_of_ge_five {f : ℕ} (hf : 5 ≤ f) : elemWeight f = 60 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf; rfl

theorem setWeight_zero : setWeight 0 = 0 := rfl
theorem setWeight_one : setWeight 1 = 0 := rfl
theorem setWeight_two : setWeight 2 = 37 := rfl
theorem setWeight_three : setWeight 3 = 74 := rfl
theorem setWeight_of_ge_four {s : ℕ} (hs : 4 ≤ s) : setWeight s = 90 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl

theorem elemFreq_eq_countP (S : SetSystem) (e : ℕ) :
    elemFreq S e = S.sets.countP (fun A => decide (e ∈ A)) := rfl

theorem scMeasure_eq_sum (S : SetSystem) :
    scMeasure S =
      (S.ground.map (fun e => elemWeight (elemFreq S e))).sum +
      (S.sets.map (fun A => setWeight A.length)).sum := rfl

theorem scMeasure_empty : scMeasure ⟨[], []⟩ = 0 := rfl

theorem scBase_eq_rat : scBase = 394 / 393 := rfl

theorem scBaseD1_eq (s r2_two r2_big r3 r4 r5 r6 : ℕ) :
    scBaseD1 s r2_two r2_big r3 r4 r5 r6 =
      let dwm := if s = 3 then 37 else 16
      let r2 := r2_two + r2_big
      setWeight s + r2 * 17 + r3 * 46 + r4 * 57 + (r5 + r6) * 60 +
        (2 * r3 + 3 * r4 + 4 * r5 + 5 * r6) * dwm + r2_big * dwm + r2_two * 37 := rfl

theorem scBaseD2_eq (s r2_two r2_big r3 r4 r5 : ℕ) :
    scBaseD2 s r2_two r2_big r3 r4 r5 =
      let r2 := r2_two + r2_big
      setWeight s + r2 * 17 + r3 * 29 + r4 * 11 + r5 * 3 + r2_big * 74 + r2_two * 37 := rfl

theorem normalizedSC_iff (S : SetSystem) :
    NormalizedSC S ↔
      S.ground.Nodup ∧ ∀ A ∈ S.sets, A.Nodup ∧ A.length ≤ 4 ∧ ∀ e ∈ A, e ∈ S.ground := Iff.rfl

theorem scMaxElem_eq_foldl (S : SetSystem) :
    scMaxElem S = S.ground.foldl max 0 := rfl

theorem scDropSet_ground (S : SetSystem) (A : List ℕ) : (scDropSet S A).ground = S.ground := rfl
theorem scDropSet_sets (S : SetSystem) (A : List ℕ) : (scDropSet S A).sets = S.sets.erase A := rfl

theorem scTakeSet_ground (S : SetSystem) (A : List ℕ) :
    (scTakeSet S A).ground = S.ground.filter (fun e => decide (e ∉ A)) := rfl

theorem scTakeSet_sets (S : SetSystem) (A : List ℕ) :
    (scTakeSet S A).sets = (S.sets.erase A).map (fun B => B.filter (fun e => decide (e ∉ A))) := rfl

theorem scDropElem_ground (S : SetSystem) (e : ℕ) :
    (scDropElem S e).ground = S.ground.filter (· ≠ e) := rfl

theorem scDropElem_sets (S : SetSystem) (e : ℕ) :
    (scDropElem S e).sets = S.sets.map (fun B => B.filter (· ≠ e)) := rfl

theorem scMergeFreq2_ground (S : SetSystem) (u a b : ℕ) (A₁ A₂ : List ℕ) :
    (scMergeFreq2 S u a b A₁ A₂).ground =
      (scMaxElem S + 1) :: S.ground.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b)) := rfl

theorem scMergeFreq2_sets (S : SetSystem) (u a b : ℕ) (A₁ A₂ : List ℕ) :
    (scMergeFreq2 S u a b A₁ A₂).sets =
      [scMaxElem S + 1] :: ((S.sets.erase A₁).erase A₂).map (fun B =>
        let B' := B.filter (fun e => decide (e ≠ u ∧ e ≠ a ∧ e ≠ b))
        if a ∈ B ∨ b ∈ B then (scMaxElem S + 1) :: B' else B') := rfl


theorem scBase_inv_le_one : scBase⁻¹ ≤ 1 := by unfold scBase; norm_num
theorem scBase_inv_nonneg : (0 : ℝ) ≤ scBase⁻¹ := by unfold scBase; norm_num

end Papers.arxiv_1503_02920
