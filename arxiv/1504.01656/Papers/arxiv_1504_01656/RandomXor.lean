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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1504_01656.XorParityBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random 3-XOR Expansion and Schoenebeck Theorem (`thm:3XOR`)

This module proves Theorem 3.6 (`thm:3XOR`, Schoenebeck 2008) and the existence of hard 3-XOR
formulas with bounded cubic variable-degree sum from Section 3 of Massimo Lauria and Jakob
Nordström, *Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`), under
standard Lean axioms.

## Main results

* `Papers.arxiv_1504_01656.card_exists_satCount_gt_le`: at most `6n` constraints are
  simultaneously satisfiable with probability `≥ 1 - (512/729)^n`.
* `Papers.arxiv_1504_01656.exists_card_not_expander_le`: random 3-XOR formulas are
  `(7/4)`-vertex expanders up to linear size with probability `≥ 1 - ε`.
* `Papers.arxiv_1504_01656.sum_varDegree_cube_le`: linear cubic variable-degree moment bound.
* `Papers.arxiv_1504_01656.schoenebeck_random_three_xor`: Theorem 3.6 (`thm:3XOR`).
* `Papers.arxiv_1504_01656.exists_hard_three_xor`: existence of hard 3-XOR formulas.
-/

public section

namespace Papers.arxiv_1504_01656

open Cslib Cslib.Logic.PL Finset MultilinPoly

/-! ### Part 3: Elementary Binomial & Counting Bounds for Random 3-XOR -/

section ProbabilisticBounds

private theorem sum_half_pow (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem exists_pow_lt {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ n : ℕ, a ^ n < ε := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · exact ⟨1, by simpa using hε⟩
  · let δ : ℝ := (1 - a) / a
    have hδ : 0 < δ := div_pos (by linarith) ha_pos
    have hinv : 1 + δ = 1 / a := by dsimp only [δ]; field_simp; ring
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        have hnn : (0 : ℝ) ≤ (k : ℝ) * δ * δ := by positivity
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε * δ))
    refine ⟨n, ?_⟩
    have h1 : 1 / ε < (1 + δ) ^ n := by
      have hgt : 1 / ε < (n : ℝ) * δ := by
        rw [div_lt_iff₀ (by positivity)] at hn
        rw [div_lt_iff₀ hε]
        linarith
      linarith [hbern n]
    have ha_pow_pos : 0 < a ^ n := by positivity
    simp only [hinv, one_div, inv_pow] at h1
    exact (inv_lt_inv₀ hε ha_pow_pos).1 h1

private theorem two_pow_pred_le_factorial (j : ℕ) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.factorial_succ, mul_comm]
      have h1 : 2 ^ m ≤ (m + 1).factorial := by simpa using ih
      have h2 : 2 ≤ m + 2 := by omega
      exact Nat.mul_le_mul h2 h1

private theorem pow_le_three_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      set n := m + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hstep : ((n + 1 : ℕ) : ℝ) ^ n ≤ 3 * (n : ℝ) ^ n := by
        have hdiv : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
          have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = (1 / (n : ℝ)) + 1 := by
            push_cast; field_simp; ring
          rw [h1, add_pow]
          have hterm : ∀ j ∈ Finset.range (n + 1),
              (1 / (n : ℝ)) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) ≤
                if j = 0 then 1 else (1 / 2 : ℝ) ^ (j - 1) := by
            intro j _
            rw [one_pow, mul_one]
            split_ifs with hj
            · subst hj; simp
            · have hch : (n.choose j : ℝ) * (j.factorial : ℝ) ≤ (n : ℝ) ^ j := by
                exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n j ▸
                  Nat.descFactorial_le_pow n j :
                  j.factorial * n.choose j ≤ n ^ j).trans_eq' (mul_comm _ _)
              have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
              have hpow_pos : (0 : ℝ) < (n : ℝ) ^ j := by positivity
              have h2j : (2 : ℝ) ^ (j - 1) ≤ (j.factorial : ℝ) := by
                exact_mod_cast two_pow_pred_le_factorial j
              calc (1 / (n : ℝ)) ^ j * (n.choose j : ℝ)
                  = (n.choose j : ℝ) / (n : ℝ) ^ j := by rw [one_div, inv_pow, inv_mul_eq_div]
                _ ≤ 1 / (j.factorial : ℝ) := by
                    rw [div_le_div_iff₀ hpow_pos hfac_pos, one_mul]; exact hch
                _ ≤ 1 / (2 : ℝ) ^ (j - 1) := by
                    gcongr
                _ = (1 / 2 : ℝ) ^ (j - 1) := by rw [one_div, one_div, inv_pow]
          calc ∑ j ∈ Finset.range (n + 1),
                  (1 / (n : ℝ)) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ)
              ≤ ∑ j ∈ Finset.range (n + 1), if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1) :=
                Finset.sum_le_sum hterm
            _ = 1 + ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
                rw [Finset.sum_range_succ']
                simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  Nat.add_sub_cancel, add_comm]
            _ ≤ 3 := by
                rw [sum_half_pow]
                have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
                linarith
        rw [div_pow, div_le_iff₀ (by positivity)] at hdiv
        exact hdiv
      rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      calc ((n + 1 : ℕ) : ℝ) ^ n * ((n + 1 : ℕ) : ℝ)
          ≤ (3 * (n : ℝ) ^ n) * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hstep hnonneg
        _ ≤ (3 * ((3 : ℝ) ^ n * (n.factorial : ℝ))) * ((n + 1 : ℕ) : ℝ) := by
            gcongr
        _ = (3 : ℝ) ^ n * 3 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by ring

private theorem choose_le_three_mul_div_pow (m r : ℕ) (hr : 1 ≤ r) :
    (m.choose r : ℝ) ≤ (3 * (m : ℝ) / (r : ℝ)) ^ r := by
  have h1 : (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m r ▸
      Nat.descFactorial_le_pow m r : r.factorial * m.choose r ≤ m ^ r).trans_eq' (mul_comm _ _)
  have h2 := pow_le_three_pow_mul_factorial r
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  rw [mul_div_assoc, mul_pow, div_pow]
  calc (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) :=
        (le_div_iff₀ hfac_pos).2 h1
    _ ≤ (3 : ℝ) ^ r * ((m : ℝ) ^ r / (r : ℝ) ^ r) := by
        rw [mul_div_assoc', le_div_iff₀ hr_pos, div_mul_eq_mul_div, div_le_iff₀ hfac_pos]
        calc (m : ℝ) ^ r * (r : ℝ) ^ r
            ≤ (m : ℝ) ^ r * ((3 : ℝ) ^ r * (r.factorial : ℝ)) := by gcongr
          _ = (3 : ℝ) ^ r * (m : ℝ) ^ r * (r.factorial : ℝ) := by ring

/-- **Bound 1 (Unsatisfiability / max-SAT ≤ 6n)**: the fraction of 3-XOR formulas on `n` variables
with `8n` constraints admitting an assignment satisfying `> 6n` constraints is at most
`(512 / 729) ^ n`. -/
theorem card_exists_satCount_gt_le (n : ℕ) (hn : 3 ≤ n) :
    ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ∃ α : Fin n → Bool, 6 * n < φ.satCount α).card : ℝ) ≤
      (512 / 729 : ℝ) ^ n * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
  have hNc_pos : 0 < Fintype.card (ThreeXorConstraint n) := by
    rw [ThreeXorConstraint.card_eq]
    have : 1 ≤ n - 2 := by omega
    have : 1 ≤ n - 1 := by omega
    positivity
  have hfixed : ∀ α : Fin n → Bool,
      ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦ 6 * n < φ.satCount α).card : ℝ) *
        (3 : ℝ) ^ (6 * n) ≤
        (2 : ℝ) ^ (8 * n) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    intro α
    let w : ThreeXorConstraint n → ℝ := fun c ↦ if c.eval α = true then 3 else 1
    have hprod_eq : ∀ φ : ThreeXorFormula n (8 * n),
        ∏ i : Fin (8 * n), w (φ i) = (3 : ℝ) ^ (φ.satCount α) := fun φ ↦ by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ (φ i).eval α = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ (φ i).eval α = true), w (φ i) =
          (3 : ℝ) ^ (φ.satCount α) := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ (3 : ℝ)) fun i hi ↦ by
          simp [w, (Finset.mem_filter.1 hi).2]]
        rw [Finset.prod_const]; rfl
      have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ (φ i).eval α = true), w (φ i) = 1 := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ by
          simp [w, (Finset.mem_filter.1 hi).2]]
        simp
      rw [h1, h2, mul_one]
    have hsum_all : ∑ φ : ThreeXorFormula n (8 * n), (3 : ℝ) ^ (φ.satCount α) =
        (2 : ℝ) ^ (8 * n) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
      simp_rw [← hprod_eq]
      rw [← Fintype.prod_sum (fun (_ : Fin (8 * n)) c ↦ w c)]
      have hsingle : ∑ c : ThreeXorConstraint n, w c =
          2 * (Fintype.card (ThreeXorConstraint n) : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ c.eval α = true)]
        have ha : ∑ c ∈ Finset.univ.filter (fun c ↦ c.eval α = true), w c =
            3 * ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = true).card : ℝ) := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ (3 : ℝ)) fun c hc ↦ by
              simp [w, (Finset.mem_filter.1 hc).2],
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hb : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ c.eval α = true), w c =
            ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ ¬ c.eval α = true).card : ℝ) := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun c hc ↦ by
              simp [w, (Finset.mem_filter.1 hc).2],
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have htot : (Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = true).card +
            (Finset.univ.filter fun c : ThreeXorConstraint n ↦ ¬ c.eval α = true).card =
            Fintype.card (ThreeXorConstraint n) := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1),
            Finset.filter_union_filter_not_eq, Finset.card_univ]
        have hhalf := ThreeXorConstraint.card_eval_true α
        rw [ha, hb]
        have h1 : (2 : ℝ) *
            ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = true).card : ℝ) =
            (Fintype.card (ThreeXorConstraint n) : ℝ) := by exact_mod_cast hhalf
        have h2 : ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.eval α = true).card : ℝ) +
            ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ ¬ c.eval α = true).card : ℝ) =
            (Fintype.card (ThreeXorConstraint n) : ℝ) := by
          exact_mod_cast htot
        linarith
      simp_rw [hsingle]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
            6 * n < φ.satCount α).card : ℝ) * (3 : ℝ) ^ (6 * n)
        = ∑ _φ ∈ Finset.univ.filter (fun φ : ThreeXorFormula n (8 * n) ↦ 6 * n < φ.satCount α),
            (3 : ℝ) ^ (6 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ φ ∈ Finset.univ.filter (fun φ : ThreeXorFormula n (8 * n) ↦ 6 * n < φ.satCount α),
            (3 : ℝ) ^ (φ.satCount α) := by
          refine Finset.sum_le_sum fun φ hφ ↦ ?_
          have hlt : 6 * n ≤ φ.satCount α := le_of_lt (Finset.mem_filter.1 hφ).2
          exact pow_le_pow_right₀ (by norm_num) hlt
      _ ≤ ∑ φ : ThreeXorFormula n (8 * n), (3 : ℝ) ^ (φ.satCount α) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (2 : ℝ) ^ (8 * n) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := hsum_all
  have hunion : (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ∃ α : Fin n → Bool, 6 * n < φ.satCount α).card ≤
      ∑ α : Fin n → Bool,
        (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦ 6 * n < φ.satCount α).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro φ hφ
    obtain ⟨α, hα⟩ := (Finset.mem_filter.1 hφ).2
    exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, Finset.mem_filter.2 ⟨Finset.mem_univ φ, hα⟩⟩
  have hpow3 : (0 : ℝ) < (3 : ℝ) ^ (6 * n) := by positivity
  rw [← mul_le_mul_iff_left₀ hpow3]
  calc ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
          ∃ α : Fin n → Bool, 6 * n < φ.satCount α).card : ℝ) * (3 : ℝ) ^ (6 * n)
      ≤ (∑ α : Fin n → Bool,
          ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
            6 * n < φ.satCount α).card : ℝ)) * (3 : ℝ) ^ (6 * n) := by
        gcongr; exact_mod_cast hunion
    _ = ∑ α : Fin n → Bool,
          ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
            6 * n < φ.satCount α).card : ℝ) * (3 : ℝ) ^ (6 * n) := Finset.sum_mul ..
    _ ≤ ∑ _α : Fin n → Bool,
          (2 : ℝ) ^ (8 * n) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) :=
        Finset.sum_le_sum fun α _ ↦ hfixed α
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ (8 * n) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have : Fintype.card Bool = 2 := rfl
        rw [this, Nat.cast_pow, Nat.cast_ofNat]
    _ = (512 / 729 : ℝ) ^ n * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) *
          (3 : ℝ) ^ (6 * n) := by
        rw [div_pow, show (512 : ℝ) = 2 ^ 9 by norm_num, show (729 : ℝ) = 3 ^ 6 by norm_num,
          ← pow_mul, ← pow_mul]
        field_simp
        rw [← pow_add]
        congr 2
        omega

/-- Explicit expansion denominator constant `32 * 378 ^ 4`. -/
@[expose] def xorExpDenom : ℕ := 32 * 378 ^ 4

/-- Explicit Schoenebeck degree constant `c_xor = 1 / (1024 * 378 ^ 4) ∈ (0, 1)`. -/
@[expose] noncomputable def xorDegreeConst : ℝ := 1 / (1024 * 378 ^ 4 : ℝ)

theorem xorDegreeConst_pos : 0 < xorDegreeConst := by
  unfold xorDegreeConst; positivity

theorem xorDegreeConst_lt_one : xorDegreeConst < 1 := by
  unfold xorDegreeConst; norm_num

private theorem card_all_vars_subset {n m : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ((Finset.univ.filter fun φ : ThreeXorFormula n m ↦ ∀ i ∈ S, (φ i).vars ⊆ T).card : ℝ) *
      (Fintype.card (ThreeXorConstraint n) : ℝ) ^ S.card =
      ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.vars ⊆ T).card : ℝ) ^ S.card *
        (Fintype.card (ThreeXorFormula n m) : ℝ) := by
  let A := Finset.univ.filter fun c : ThreeXorConstraint n ↦ c.vars ⊆ T
  have hcount : (Finset.univ.filter fun φ : ThreeXorFormula n m ↦ ∀ i ∈ S, (φ i).vars ⊆ T).card =
      A.card ^ S.card * Fintype.card (ThreeXorConstraint n) ^ (m - S.card) := by
    let G : Fin m → Finset (ThreeXorConstraint n) := fun i ↦ if i ∈ S then A else Finset.univ
    have heq : (Finset.univ.filter fun φ : ThreeXorFormula n m ↦ ∀ i ∈ S, (φ i).vars ⊆ T) =
        Fintype.piFinset G := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G]
      constructor
      · intro h i
        split_ifs with hi
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hi⟩
        · exact Finset.mem_univ _
      · intro h i hi
        have := h i
        simp only [hi, ↓reduceIte, A, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
    rw [heq, Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S), (G i).card = A.card ^ S.card := by
      have hfs : Finset.univ.filter (· ∈ S) = S := by ext i; simp
      rw [hfs, Finset.prod_congr rfl (g := fun _ ↦ A.card) fun i hi ↦ by simp [G, hi],
        Finset.prod_const]
    have h2 : ∏ i ∈ Finset.univ.filter (· ∉ S), (G i).card =
        Fintype.card (ThreeXorConstraint n) ^ (m - S.card) := by
      have hfc : (Finset.univ.filter (· ∉ S)).card = m - S.card := by
        have htot : (Finset.univ.filter (· ∈ S)).card + (Finset.univ.filter (· ∉ S)).card = m := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1),
            Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
        have hfs : Finset.univ.filter (· ∈ S) = S := by ext i; simp
        rw [hfs] at htot
        omega
      rw [Finset.prod_congr rfl (g := fun _ ↦ Fintype.card (ThreeXorConstraint n)) fun i hi ↦ by
        simp [G, (Finset.mem_filter.1 hi).2], Finset.prod_const, hfc]
    rw [h1, h2]
  rw [hcount, Fintype.card_fun, Fintype.card_fin]
  have hle : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  push_cast
  calc (A.card : ℝ) ^ S.card * (Fintype.card (ThreeXorConstraint n) : ℝ) ^ (m - S.card) *
        (Fintype.card (ThreeXorConstraint n) : ℝ) ^ S.card
      = (A.card : ℝ) ^ S.card *
          ((Fintype.card (ThreeXorConstraint n) : ℝ) ^ (m - S.card) *
            (Fintype.card (ThreeXorConstraint n) : ℝ) ^ S.card) := by ring
    _ = (A.card : ℝ) ^ S.card * (Fintype.card (ThreeXorConstraint n) : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hle]

private theorem bad_k_bound {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hks : k ≤ n / xorExpDenom) :
    let t := (7 * k - 1) / 4
    ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ∃ S : Finset (Fin (8 * n)), S.card = k ∧ (φ.varsOf S).card ≤ t).card : ℝ) ≤
      ((378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - t)) *
        (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
  intro t
  have h4t : 4 * t ≤ 7 * k - 1 := Nat.mul_div_le (7 * k - 1) 4
  have ht3 : 3 ≤ t := by omega
  have ht2k : t ≤ 2 * k := by omega
  have htn : t ≤ n := by
    have : k * xorExpDenom ≤ n := (Nat.mul_le_mul_right _ hks).trans (Nat.div_mul_le_self _ _)
    unfold xorExpDenom at this
    omega
  have hNc_pos : (0 : ℝ) < (Fintype.card (ThreeXorConstraint n) : ℝ) := by
    rw [ThreeXorConstraint.card_eq]
    have : 1 ≤ n - 2 := by omega
    have : 1 ≤ n - 1 := by omega
    positivity
  have hratio : ((t * (t - 1) * (t - 2) * 2 : ℕ) : ℝ) /
      (Fintype.card (ThreeXorConstraint n) : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ 3 := by
    rw [ThreeXorConstraint.card_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : ((t - 1 : ℕ) : ℝ) * (n : ℝ) ≤ (t : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have : (t - 1) * n ≤ t * (n - 1) := by
        zify [show 1 ≤ t by omega, show 1 ≤ n by omega]; nlinarith
      exact_mod_cast this
    have h2 : ((t - 2 : ℕ) : ℝ) * (n : ℝ) ≤ (t : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      have : (t - 2) * n ≤ t * (n - 2) := by
        zify [show 2 ≤ t by omega, show 2 ≤ n by omega]; nlinarith
      exact_mod_cast this
    rw [div_pow, div_le_div_iff₀ (by
      have : 1 ≤ n - 2 := by omega
      have : 1 ≤ n - 1 := by omega
      positivity) (by positivity)]
    push_cast
    have hmul : ((t - 1 : ℕ) : ℝ) * ((t - 2 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ)) ≤
        ((t : ℝ) * (t : ℝ)) * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
      calc ((t - 1 : ℕ) : ℝ) * ((t - 2 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ))
          = (((t - 1 : ℕ) : ℝ) * (n : ℝ)) * (((t - 2 : ℕ) : ℝ) * (n : ℝ)) := by ring
        _ ≤ ((t : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((t : ℝ) * ((n - 2 : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((t : ℝ) * (t : ℝ)) * (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by ring
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (show (0 : ℝ) ≤ 2 * (t : ℝ) * (n : ℝ) by positivity)
    linarith
  have hsingle : ∀ (S : Finset (Fin (8 * n))) (T : Finset (Fin n)),
      S.card = k → T.card = t →
      ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
          ∀ i ∈ S, (φ i).vars ⊆ T).card : ℝ) ≤
        ((t : ℝ) / (n : ℝ)) ^ (3 * k) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    intro S T hSk hTt
    have heq := card_all_vars_subset S T
    rw [hSk, ThreeXorConstraint.card_subset_vars, hTt] at heq
    have hpow_pos : (0 : ℝ) < (Fintype.card (ThreeXorConstraint n) : ℝ) ^ k := by positivity
    rw [← mul_le_mul_iff_left₀ hpow_pos, heq]
    calc ((t * (t - 1) * (t - 2) * 2 : ℕ) : ℝ) ^ k *
          (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ)
        = (((t * (t - 1) * (t - 2) * 2 : ℕ) : ℝ) /
            (Fintype.card (ThreeXorConstraint n) : ℝ)) ^ k *
            ((Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) *
              (Fintype.card (ThreeXorConstraint n) : ℝ) ^ k) := by
          rw [div_pow]; field_simp
      _ ≤ (((t : ℝ) / (n : ℝ)) ^ 3) ^ k *
            ((Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) *
              (Fintype.card (ThreeXorConstraint n) : ℝ) ^ k) := by gcongr
      _ = ((t : ℝ) / (n : ℝ)) ^ (3 * k) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) *
            (Fintype.card (ThreeXorConstraint n) : ℝ) ^ k := by rw [← pow_mul]; ring
  let Sk := Finset.powersetCard k (Finset.univ : Finset (Fin (8 * n)))
  let Tt := Finset.powersetCard t (Finset.univ : Finset (Fin n))
  have hunion : (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ∃ S : Finset (Fin (8 * n)), S.card = k ∧ (φ.varsOf S).card ≤ t).card ≤
      ∑ S ∈ Sk, ∑ T ∈ Tt,
        (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦ ∀ i ∈ S, (φ i).vars ⊆ T).card := by
    have hsub : (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
          ∃ S : Finset (Fin (8 * n)), S.card = k ∧ (φ.varsOf S).card ≤ t) ⊆
        Sk.biUnion fun S ↦ Tt.biUnion fun T ↦
          Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦ ∀ i ∈ S, (φ i).vars ⊆ T := by
      intro φ hφ
      obtain ⟨S, hSk, hle⟩ := (Finset.mem_filter.1 hφ).2
      obtain ⟨T, hST, hTt⟩ :=
        Finset.exists_superset_card_eq hle (by rw [Fintype.card_fin]; exact htn)
      refine Finset.mem_biUnion.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hSk⟩,
        Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ T, hTt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ φ, fun i hi ↦
            (Finset.subset_biUnion_of_mem _ hi).trans hST⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun S _ ↦ Finset.card_biUnion_le
  have hsum_le : ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ∃ S : Finset (Fin (8 * n)), S.card = k ∧ (φ.varsOf S).card ≤ t).card : ℝ) ≤
      ((8 * n).choose k : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * k) *
        (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    calc ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
            ∃ S : Finset (Fin (8 * n)), S.card = k ∧ (φ.varsOf S).card ≤ t).card : ℝ)
        ≤ ∑ S ∈ Sk, ∑ T ∈ Tt,
            ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
              ∀ i ∈ S, (φ i).vars ⊆ T).card : ℝ) := by exact_mod_cast hunion
      _ ≤ ∑ _S ∈ Sk, ∑ _T ∈ Tt,
            (((t : ℝ) / (n : ℝ)) ^ (3 * k) *
              (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ)) := by
          refine Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦
            hsingle S T (Finset.mem_powersetCard.1 hS).2 (Finset.mem_powersetCard.1 hT).2
      _ = ((8 * n).choose k : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * k) *
            (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Sk, Tt, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
          ring
  refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hc1 := choose_le_three_mul_div_pow (8 * n) k (by omega)
  have hc2 := choose_le_three_mul_div_pow n t (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpow_split : ((t : ℝ) / (n : ℝ)) ^ (3 * k) =
      ((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ k * ((t : ℝ) / (n : ℝ)) ^ (2 * k - t) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h3t : (3 : ℝ) ^ t ≤ (9 : ℝ) ^ k := by
    calc (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) ht2k
      _ = (9 : ℝ) ^ k := by rw [pow_mul]; norm_num
  have h24t : (24 * (t : ℝ) / (k : ℝ)) ^ k ≤ (42 : ℝ) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_iff₀ hk_pos]
    have : 4 * t ≤ 7 * k := by omega
    have : (4 : ℝ) * (t : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast this
    linarith
  have htdiv : ((t : ℝ) / (n : ℝ)) ^ (2 * k - t) ≤ (2 * (k : ℝ) / (n : ℝ)) ^ (2 * k - t) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (t : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast ht2k
    gcongr
  calc ((8 * n).choose k : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * k)
      ≤ (3 * ((8 * n : ℕ) : ℝ) / (k : ℝ)) ^ k * (3 * (n : ℝ) / (t : ℝ)) ^ t *
          ((t : ℝ) / (n : ℝ)) ^ (3 * k) := by gcongr
    _ = ((3 * ((8 * n : ℕ) : ℝ) / (k : ℝ)) * ((t : ℝ) / (n : ℝ))) ^ k *
          ((3 * (n : ℝ) / (t : ℝ)) * ((t : ℝ) / (n : ℝ))) ^ t *
          ((t : ℝ) / (n : ℝ)) ^ (2 * k - t) := by
        rw [hpow_split, mul_pow, mul_pow]; ring
    _ = (24 * (t : ℝ) / (k : ℝ)) ^ k * (3 : ℝ) ^ t * ((t : ℝ) / (n : ℝ)) ^ (2 * k - t) := by
        congr 2
        · congr 1; push_cast; field_simp; ring
        · congr 1; field_simp
    _ ≤ (42 : ℝ) ^ k * (9 : ℝ) ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ (2 * k - t) := by gcongr
    _ = (378 : ℝ) ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ (2 * k - t) := by rw [← mul_pow]; norm_num

/-- **Bound 2 (Random 3-hypergraph vertex expansion)**: for every `ε > 0`, there exists `n₀` such
that for all `n ≥ n₀`, the fraction of 3-XOR formulas on `n` variables with `8n` constraints that
fail to be `(7/4)`-vertex expanders up to size `n / xorExpDenom` is at most `ε`. -/
theorem exists_card_not_expander_le (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
          ¬ φ.IsVertexExpander (n / xorExpDenom)).card : ℝ) ≤
        ε * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt (show 0 < ε / 2 by positivity)
    (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  let K : ℕ := max 2 (K₀ + 1)
  have hK_tail : (1 / 2 : ℝ) ^ (K - 1) < ε / 2 := by
    have hle : K₀ ≤ K - 1 := by omega
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle).trans_lt hK₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((K : ℝ) * ((378 : ℝ) ^ K * (2 * (K : ℝ))) / (ε / 2))
  refine ⟨max 3 N₁, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 N₁) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s := n / xorExpDenom
  have hcov : (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ¬ φ.IsVertexExpander s) ⊆
      (Finset.Icc 2 s).biUnion fun k ↦
        Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
          ∃ S : Finset (Fin (8 * n)), S.card = k ∧ (φ.varsOf S).card ≤ (7 * k - 1) / 4 := by
    intro φ hφ
    have hnot := (Finset.mem_filter.1 hφ).2
    rw [ThreeXorFormula.isVertexExpander_iff] at hnot
    push Not at hnot
    obtain ⟨S, h1, hs, hlt⟩ := hnot
    have hk2 : 2 ≤ S.card := by
      by_contra hlt2
      have hcard1 : S.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard1
      have hv : (φ.varsOf {i}).card = 3 := by
        rw [ThreeXorFormula.varsOf_eq_biUnion, Finset.singleton_biUnion, (φ i).card_vars]
      rw [hv, Finset.card_singleton] at hlt
      omega
    refine Finset.mem_biUnion.2 ⟨S.card, Finset.mem_Icc.2 ⟨hk2, hs⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ φ, S, rfl, by omega⟩⟩
  have hunion : ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
        ¬ φ.IsVertexExpander s).card : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 s,
        (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4)) *
        (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    calc ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
            ¬ φ.IsVertexExpander s).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 2 s,
            ((Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
              ∃ S : Finset (Fin (8 * n)),
                S.card = k ∧ (φ.varsOf S).card ≤ (7 * k - 1) / 4).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 2 s,
            ((378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4)) *
              (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) :=
          Finset.sum_le_sum fun k hk ↦
            bad_k_bound (by omega) (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
      _ = _ := (Finset.sum_mul ..).symm
  refine hunion.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hterm_small : ∀ k ∈ Finset.Icc 2 s, k < K →
      (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4) ≤
        (378 : ℝ) ^ K * (2 * (K : ℝ)) / (n : ℝ) := by
    intro k hk hkK
    have hk2 := (Finset.mem_Icc.1 hk).1
    have hks := (Finset.mem_Icc.1 hk).2
    have h2kn_le : 2 * (k : ℝ) / (n : ℝ) ≤ 1 := by
      have : k * xorExpDenom ≤ n := (Nat.mul_le_mul_right _ hks).trans (Nat.div_mul_le_self _ _)
      unfold xorExpDenom at this
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : 2 * k ≤ n)
    have hexp_ge1 : 1 ≤ 2 * k - (7 * k - 1) / 4 := by
      have : 4 * ((7 * k - 1) / 4) ≤ 7 * k - 1 := Nat.mul_div_le _ _
      omega
    calc (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4)
        ≤ (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ 1 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) h2kn_le hexp_ge1) (by positivity)
      _ = (378 : ℝ) ^ k * (2 * (k : ℝ)) / (n : ℝ) := by rw [pow_one]; ring
      _ ≤ (378 : ℝ) ^ K * (2 * (K : ℝ)) / (n : ℝ) := by
          have h1 : (378 : ℝ) ^ k ≤ (378 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (le_of_lt hkK)
          have h2 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hkK
          gcongr
  have hterm_large : ∀ k ∈ Finset.Icc 2 s, K ≤ k →
      (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4) ≤
        (1 / 2 : ℝ) ^ k := by
    intro k hk _
    have hk2 := (Finset.mem_Icc.1 hk).1
    have hks := (Finset.mem_Icc.1 hk).2
    have h4exp : k ≤ 4 * (2 * k - (7 * k - 1) / 4) := by
      have : 4 * ((7 * k - 1) / 4) ≤ 7 * k - 1 := Nat.mul_div_le _ _
      omega
    have h2kn_le : 2 * (k : ℝ) / (n : ℝ) ≤ 1 / (16 * 378 ^ 4 : ℝ) := by
      have hmul : k * xorExpDenom ≤ n :=
        (Nat.mul_le_mul_right _ hks).trans (Nat.div_mul_le_self _ _)
      unfold xorExpDenom at hmul
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : k * (32 * 378 ^ 4) ≤ n := hmul
      have hcast : (k : ℝ) * (32 * 378 ^ 4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have h2kn_le1 : 2 * (k : ℝ) / (n : ℝ) ≤ 1 := h2kn_le.trans (by norm_num)
    have hpow4 : ((378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4)) ^ 4 ≤
        ((1 / 2 : ℝ) ^ k) ^ 4 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      calc (378 : ℝ) ^ (k * 4) * ((2 * (k : ℝ)) / (n : ℝ)) ^ ((2 * k - (7 * k - 1) / 4) * 4)
          ≤ (378 : ℝ) ^ (k * 4) * ((2 * (k : ℝ)) / (n : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by positivity) h2kn_le1 (by omega)) (by positivity)
        _ ≤ (378 : ℝ) ^ (4 * k) * (1 / (16 * 378 ^ 4 : ℝ)) ^ k := by
            rw [mul_comm k 4]; gcongr
        _ = (378 ^ 4 * (1 / (16 * 378 ^ 4 : ℝ))) ^ k := by rw [pow_mul, ← mul_pow]
        _ = (1 / 16 : ℝ) ^ k := by congr 1; norm_num
        _ = (1 / 2 : ℝ) ^ (k * 4) := by rw [mul_comm k 4, pow_mul]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 s) (· < K)]
  have hsmall : ∑ k ∈ (Finset.Icc 2 s).filter (· < K),
      (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4) ≤ ε / 2 := by
    have hcard_lt : ((Finset.Icc 2 s).filter (· < K)).card ≤ K := by
      have hsub : (Finset.Icc 2 s).filter (· < K) ⊆ Finset.range K := fun k hk ↦
        Finset.mem_range.2 (Finset.mem_filter.1 hk).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
    calc ∑ k ∈ (Finset.Icc 2 s).filter (· < K),
            (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4)
        ≤ ∑ _k ∈ (Finset.Icc 2 s).filter (· < K), ((378 : ℝ) ^ K * (2 * (K : ℝ)) / (n : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦
            hterm_small k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2
      _ = (((Finset.Icc 2 s).filter (· < K)).card : ℝ) *
            ((378 : ℝ) ^ K * (2 * (K : ℝ)) / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((378 : ℝ) ^ K * (2 * (K : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt) (by positivity)
      _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right 3 N₁) hn)
          have hgt : (K : ℝ) * ((378 : ℝ) ^ K * (2 * (K : ℝ))) < (ε / 2) * (N₁ : ℝ) := by
            rw [div_lt_iff₀ (by positivity)] at hN₁; linarith
          nlinarith
  have hlarge : ∑ k ∈ (Finset.Icc 2 s).filter (fun k ↦ ¬ k < K),
      (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4) ≤ ε / 2 := by
    have hsub : (Finset.Icc 2 s).filter (fun k ↦ ¬ k < K) ⊆ Finset.Ico K (s + 1) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_Ico.2 ⟨by omega, Nat.lt_succ_of_le (Finset.mem_Icc.1 hk1).2⟩
    calc ∑ k ∈ (Finset.Icc 2 s).filter (fun k ↦ ¬ k < K),
            (378 : ℝ) ^ k * ((2 * (k : ℝ)) / (n : ℝ)) ^ (2 * k - (7 * k - 1) / 4)
        ≤ ∑ k ∈ (Finset.Icc 2 s).filter (fun k ↦ ¬ k < K), (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk ↦
            hterm_large k (Finset.mem_filter.1 hk).1 (by have := (Finset.mem_filter.1 hk).2; omega)
      _ ≤ ∑ k ∈ Finset.Ico K (s + 1), (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ (1 / 2 : ℝ) ^ (K - 1) := by
          by_cases hKs : K ≤ s + 1
          · have hsum_Ico : ∑ k ∈ Finset.Ico K (s + 1), (1 / 2 : ℝ) ^ k =
                (1 / 2 : ℝ) ^ K * ∑ j ∈ Finset.range (s + 1 - K), (1 / 2 : ℝ) ^ j := by
              rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ pow_add (1 / 2 : ℝ) K j
            rw [hsum_Ico, sum_half_pow]
            have hK1 : (1 / 2 : ℝ) ^ K * 2 = (1 / 2 : ℝ) ^ (K - 1) := by
              have hKpos : K = (K - 1) + 1 := by omega
              conv_lhs => rw [hKpos, pow_succ]
              ring
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1 - K) := by positivity
            calc (1 / 2 : ℝ) ^ K * (2 * (1 - (1 / 2 : ℝ) ^ (s + 1 - K)))
                = (1 / 2 : ℝ) ^ K * 2 * (1 - (1 / 2 : ℝ) ^ (s + 1 - K)) := by ring
              _ ≤ (1 / 2 : ℝ) ^ K * 2 * 1 := by gcongr; linarith
              _ = (1 / 2 : ℝ) ^ (K - 1) := by rw [mul_one, hK1]
          · have hempty : Finset.Ico K (s + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]
            positivity
      _ ≤ ε / 2 := le_of_lt hK_tail
  linarith

/-- **Bound 3 (Cubic variable-degree moment)**: for `n ≥ 3`, the average over all random 3-XOR
formulas `φ` with `8n` constraints of `∑_v (d_v(φ))^3` is at most `15576 * n`. -/
theorem sum_varDegree_cube_le (n : ℕ) (hn : 3 ≤ n) :
    ∑ φ : ThreeXorFormula n (8 * n), ∑ v : Fin n, ((φ.varDegree v : ℝ) ^ 3) ≤
      15576 * (n : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
  have hNc_pos : (0 : ℝ) < (Fintype.card (ThreeXorConstraint n) : ℝ) := by
    rw [ThreeXorConstraint.card_eq]
    have : 1 ≤ n - 2 := by omega
    have : 1 ≤ n - 1 := by omega
    positivity
  have hprob_v : ∀ v : Fin n,
      ((Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∈ c.vars).card : ℝ) * (n : ℝ) =
        3 * (Fintype.card (ThreeXorConstraint n) : ℝ) := fun v ↦ by
    rw [ThreeXorConstraint.card_mem_vars, ThreeXorConstraint.card_eq]
    push_cast
    ring
  have hsingle_v : ∀ v : Fin n,
      ∑ φ : ThreeXorFormula n (8 * n), ((φ.varDegree v : ℝ) ^ 3) ≤
        15576 * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    intro v
    let I : ThreeXorConstraint n → ℝ := fun c ↦ if v ∈ c.vars then 1 else 0
    have hdeg_eq : ∀ φ : ThreeXorFormula n (8 * n),
        (φ.varDegree v : ℝ) = ∑ i : Fin (8 * n), I (φ i) := fun φ ↦ by
      simp [ThreeXorFormula.varDegree_eq_card, I, Finset.sum_boole]
    have hcube : ∀ φ : ThreeXorFormula n (8 * n),
        (φ.varDegree v : ℝ) ^ 3 =
          ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
            I (φ i) * I (φ j) * I (φ l) := fun φ ↦ by
      rw [hdeg_eq, pow_three, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hcube]
    have htriple : ∀ i j l : Fin (8 * n),
        ∑ φ : ThreeXorFormula n (8 * n), I (φ i) * I (φ j) * I (φ l) =
          ((3 : ℝ) / (n : ℝ)) ^ (({i, j, l} : Finset (Fin (8 * n))).card) *
            (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
      intro i j l
      let S : Finset (Fin (8 * n)) := {i, j, l}
      have hprod_I : ∀ φ : ThreeXorFormula n (8 * n),
          I (φ i) * I (φ j) * I (φ l) =
            if ∀ r ∈ S, v ∈ (φ r).vars then 1 else 0 := fun φ ↦ by
        simp only [S, I, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        by_cases hi : v ∈ (φ i).vars <;> by_cases hj : v ∈ (φ j).vars <;>
          by_cases hl : v ∈ (φ l).vars <;> simp [hi, hj, hl]
      simp_rw [hprod_I, Finset.sum_boole]
      let A := Finset.univ.filter fun c : ThreeXorConstraint n ↦ v ∈ c.vars
      let G : Fin (8 * n) → Finset (ThreeXorConstraint n) :=
        fun r ↦ if r ∈ S then A else Finset.univ
      have hfilt : (Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
            ∀ r ∈ S, v ∈ (φ r).vars) = Fintype.piFinset G := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G]
        constructor
        · intro h r
          split_ifs with hr
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h r hr⟩
          · exact Finset.mem_univ _
        · intro h r hr
          have := h r
          simp only [hr, ↓reduceIte, A, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
      have hcard_pi : (Fintype.piFinset G).card =
          A.card ^ S.card * Fintype.card (ThreeXorConstraint n) ^ (8 * n - S.card) := by
        rw [Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
        have h1 : ∏ r ∈ Finset.univ.filter (· ∈ S), (G r).card = A.card ^ S.card := by
          have hfs : Finset.univ.filter (· ∈ S) = S := by ext r; simp
          rw [hfs, Finset.prod_congr rfl (g := fun _ ↦ A.card) fun r hr ↦ by simp [G, hr],
            Finset.prod_const]
        have h2 : ∏ r ∈ Finset.univ.filter (· ∉ S), (G r).card =
            Fintype.card (ThreeXorConstraint n) ^ (8 * n - S.card) := by
          have hfc : (Finset.univ.filter (· ∉ S)).card = 8 * n - S.card := by
            have htot : (Finset.univ.filter (· ∈ S)).card + (Finset.univ.filter (· ∉ S)).card =
                8 * n := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1),
                Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
            have hfs : Finset.univ.filter (· ∈ S) = S := by ext r; simp
            rw [hfs] at htot
            omega
          rw [Finset.prod_congr rfl (g := fun _ ↦ Fintype.card (ThreeXorConstraint n)) fun r hr ↦ by
            simp [G, (Finset.mem_filter.1 hr).2], Finset.prod_const, hfc]
        rw [h1, h2]
      rw [hfilt, hcard_pi, Fintype.card_fun, Fintype.card_fin]
      have hSle : S.card ≤ 8 * n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin (8 * n))
      have hA_eq : (A.card : ℝ) =
          (3 : ℝ) / (n : ℝ) * (Fintype.card (ThreeXorConstraint n) : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hp := hprob_v v
        dsimp only [A]
        field_simp
        linarith
      push_cast
      rw [hA_eq, mul_pow]
      calc ((3 : ℝ) / (n : ℝ)) ^ S.card * (Fintype.card (ThreeXorConstraint n) : ℝ) ^ S.card *
            (Fintype.card (ThreeXorConstraint n) : ℝ) ^ (8 * n - S.card)
          = ((3 : ℝ) / (n : ℝ)) ^ S.card *
              ((Fintype.card (ThreeXorConstraint n) : ℝ) ^ S.card *
                (Fintype.card (ThreeXorConstraint n) : ℝ) ^ (8 * n - S.card)) := by ring
        _ = ((3 : ℝ) / (n : ℝ)) ^ S.card *
              (Fintype.card (ThreeXorConstraint n) : ℝ) ^ (8 * n) := by
            rw [← pow_add, Nat.add_sub_of_le hSle]
    -- Sum `htriple` over all `(i, j, l)` by splitting on `|{i, j, l}| ∈ {1, 2, 3}`:
    have hsum_triples : ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
        ((3 : ℝ) / (n : ℝ)) ^ (({i, j, l} : Finset (Fin (8 * n))).card) ≤ 15576 := by
      have hsplit : ∀ i j l : Fin (8 * n),
          ((3 : ℝ) / (n : ℝ)) ^ (({i, j, l} : Finset (Fin (8 * n))).card) ≤
            (if i = j ∧ j = l then (3 : ℝ) / (n : ℝ) else 0) +
            (if i = j ∨ i = l ∨ j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
            ((3 : ℝ) / (n : ℝ)) ^ 3 := fun i j l ↦ by
        have hpos : (0 : ℝ) ≤ (3 : ℝ) / (n : ℝ) := by positivity
        have hsq : (0 : ℝ) ≤ ((3 : ℝ) / (n : ℝ)) ^ 2 := by positivity
        have hcb : (0 : ℝ) ≤ ((3 : ℝ) / (n : ℝ)) ^ 3 := by positivity
        by_cases hij : i = j
        · subst hij
          by_cases hjl : i = l
          · subst hjl
            simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton,
              pow_one, true_and, ↓reduceIte, true_or]
            linarith
          · have hcard2 : ({i, i, l} : Finset (Fin (8 * n))).card = 2 := by
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_self i {l}),
                Finset.card_pair hjl]
            simp only [hcard2, hjl, and_false, ↓reduceIte, true_or, zero_add]
            linarith
        · by_cases hil : i = l
          · subst hil
            have hcard2 : ({i, j, i} : Finset (Fin (8 * n))).card = 2 := by
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self i)),
                Finset.card_pair (Ne.symm hij)]
            simp only [hcard2, hij, false_and, ↓reduceIte, true_or, or_true, zero_add]
            linarith
          · by_cases hjl : j = l
            · subst hjl
              have hcard2 : ({i, j, j} : Finset (Fin (8 * n))).card = 2 := by
                rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self j),
                  Finset.card_pair hij]
              simp only [hcard2, hij, false_and, ↓reduceIte, or_true, zero_add]
              linarith
            · have hcard3 : ({i, j, l} : Finset (Fin (8 * n))).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
                  Finset.card_pair hjl]
              simp only [hcard3, hij, hil, hjl, and_false, or_self, ↓reduceIte, zero_add]
              rfl
      calc ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
              ((3 : ℝ) / (n : ℝ)) ^ (({i, j, l} : Finset (Fin (8 * n))).card)
          ≤ ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
              ((if i = j ∧ j = l then (3 : ℝ) / (n : ℝ) else 0) +
                (if i = j ∨ i = l ∨ j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
                ((3 : ℝ) / (n : ℝ)) ^ 3) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              Finset.sum_le_sum fun l _ ↦ hsplit i j l
        _ = (∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
              if i = j ∧ j = l then (3 : ℝ) / (n : ℝ) else 0) +
            (∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
              if i = j ∨ i = l ∨ j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
            (∑ _i : Fin (8 * n), ∑ _j : Fin (8 * n), ∑ _l : Fin (8 * n),
              ((3 : ℝ) / (n : ℝ)) ^ 3) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ 24 + 1728 + 13824 := by
            have h1 : ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
                (if i = j ∧ j = l then (3 : ℝ) / (n : ℝ) else 0) = 24 := by
              have hinner : ∀ i : Fin (8 * n),
                  ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
                    (if i = j ∧ j = l then (3 : ℝ) / (n : ℝ) else 0) = (3 : ℝ) / (n : ℝ) := by
                intro i
                rw [Finset.sum_eq_single i]
                · rw [Finset.sum_eq_single i]
                  · simp
                  · intro l _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ i) h
                · intro j _ hne
                  exact Finset.sum_eq_zero fun l _ ↦ by simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ i) h
              simp_rw [hinner]
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
              have hn_ne : (n : ℝ) ≠ 0 := by positivity
              push_cast; field_simp; ring
            have h2 : ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
                (if i = j ∨ i = l ∨ j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) ≤ 1728 := by
              have hle : ∀ i j l : Fin (8 * n),
                  (if i = j ∨ i = l ∨ j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) ≤
                    (if i = j then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
                    (if i = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
                    (if j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) := fun i j l ↦ by
                have hnn : (0 : ℝ) ≤ ((3 : ℝ) / (n : ℝ)) ^ 2 := by positivity
                split_ifs at * <;> first | linarith | tauto
              have ha : ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ _l : Fin (8 * n),
                  (if i = j then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) = 576 := by
                simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
                have hinner : ∀ i : Fin (8 * n),
                    ∑ j : Fin (8 * n),
                      ((8 * n : ℕ) : ℝ) * (if i = j then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) =
                      ((8 * n : ℕ) : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ 2 := fun i ↦ by
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro j _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ i) h
                simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
                have hn_ne : (n : ℝ) ≠ 0 := by positivity
                push_cast; field_simp; ring
              have hb : ∑ i : Fin (8 * n), ∑ _j : Fin (8 * n), ∑ l : Fin (8 * n),
                  (if i = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) = 576 := by
                have hinner : ∀ i : Fin (8 * n),
                    ∑ l : Fin (8 * n), (if i = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) =
                      ((3 : ℝ) / (n : ℝ)) ^ 2 := fun i ↦ by
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro l _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ i) h
                simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
                have hn_ne : (n : ℝ) ≠ 0 := by positivity
                push_cast; field_simp; ring
              have hc : ∑ _i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
                  (if j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) = 576 := by
                have hinner : ∀ j : Fin (8 * n),
                    ∑ l : Fin (8 * n), (if j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) =
                      ((3 : ℝ) / (n : ℝ)) ^ 2 := fun j ↦ by
                  rw [Finset.sum_eq_single j]
                  · simp
                  · intro l _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ j) h
                simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
                have hn_ne : (n : ℝ) ≠ 0 := by positivity
                push_cast; field_simp; ring
              calc ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
                    (if i = j ∨ i = l ∨ j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0)
                  ≤ ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
                      ((if i = j then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
                        (if i = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0) +
                        (if j = l then ((3 : ℝ) / (n : ℝ)) ^ 2 else 0)) :=
                    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                      Finset.sum_le_sum fun l _ ↦ hle i j l
                _ = 576 + 576 + 576 := by simp only [Finset.sum_add_distrib, ha, hb, hc]
                _ = 1728 := by norm_num
            have h3 : ∑ _i : Fin (8 * n), ∑ _j : Fin (8 * n), ∑ _l : Fin (8 * n),
                ((3 : ℝ) / (n : ℝ)) ^ 3 = 13824 := by
              simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
              have hn_ne : (n : ℝ) ≠ 0 := by positivity
              push_cast; field_simp; ring
            linarith
        _ = 15576 := by norm_num
    have hrew : ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
        ∑ φ : ThreeXorFormula n (8 * n), I (φ i) * I (φ j) * I (φ l) =
        (∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
          ((3 : ℝ) / (n : ℝ)) ^ (({i, j, l} : Finset (Fin (8 * n))).card)) *
          (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
      simp_rw [htriple, ← Finset.sum_mul]
    have hcomm : ∑ φ : ThreeXorFormula n (8 * n), ∑ x : Fin (8 * n), ∑ y : Fin (8 * n),
          ∑ z : Fin (8 * n), I (φ x) * I (φ y) * I (φ z) =
        ∑ x : Fin (8 * n), ∑ y : Fin (8 * n), ∑ z : Fin (8 * n),
          ∑ φ : ThreeXorFormula n (8 * n), I (φ x) * I (φ y) * I (φ z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
    calc ∑ φ : ThreeXorFormula n (8 * n), ∑ i : Fin (8 * n),
          ∑ j : Fin (8 * n), ∑ l : Fin (8 * n), I (φ i) * I (φ j) * I (φ l)
        = ∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
            ∑ φ : ThreeXorFormula n (8 * n), I (φ i) * I (φ j) * I (φ l) := hcomm
      _ = (∑ i : Fin (8 * n), ∑ j : Fin (8 * n), ∑ l : Fin (8 * n),
            ((3 : ℝ) / (n : ℝ)) ^ (({i, j, l} : Finset (Fin (8 * n))).card)) *
            (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := hrew
      _ ≤ 15576 * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by gcongr
  rw [Finset.sum_comm]
  calc ∑ v : Fin n, ∑ φ : ThreeXorFormula n (8 * n), (φ.varDegree v : ℝ) ^ 3
      ≤ ∑ _v : Fin n, 15576 * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ hsingle_v v
    _ = 15576 * (n : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring

end ProbabilisticBounds

/-! ### Theorem 3.6 (`thm:3XOR`, Schoenebeck) and Existence of Hard 3-XOR Formulas -/

/-- **Theorem 3.6 (`thm:3XOR`, Schoenebeck 2008)**: There exists `c ∈ (0, 1)` (`xorDegreeConst`)
such that for every `ε > 0`, there exists `n₀ ∈ ℕ` such that for every `n ≥ n₀`, with uniform
probability at least `1 - ε`, a random 3-XOR formula `φ` on `n` variables with `8n` constraints
satisfies:
1. At most `6n` parity constraints of `φ` can be simultaneously satisfied;
2. Every multilinear sums-of-squares refutation of `φ.eqSet` requires degree strictly greater than
   `c * n` (i.e., `¬ SosRefutableInDegree φ.eqSet ∅ d` for all `d ≤ c * n`). -/
theorem schoenebeck_random_three_xor :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        (1 - ε) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) ≤
          (({φ : ThreeXorFormula n (8 * n) |
            (∀ α : Fin n → Bool, φ.satCount α ≤ 6 * n) ∧
            (∀ d : ℕ, (d : ℝ) ≤ c * (n : ℝ) → ¬ SosRefutableInDegree φ.eqSet ∅ d)}.ncard) : ℝ) := by
  classical
  refine ⟨xorDegreeConst, xorDegreeConst_pos, xorDegreeConst_lt_one, fun ε hε ↦ ?_⟩
  obtain ⟨N_sat, hN_sat⟩ := exists_pow_lt (show 0 < ε / 2 by positivity)
    (by norm_num) (show (512 / 729 : ℝ) < 1 by norm_num)
  obtain ⟨N_exp, hN_exp⟩ := exists_card_not_expander_le (ε / 2) (by positivity)
  refine ⟨max (max 3 (2048 * 378 ^ 4)) (max N_sat N_exp), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left 3 _) (le_max_left _ _)) hn
  have hn_big : 2048 * 378 ^ 4 ≤ n := le_trans (le_trans (le_max_right 3 _) (le_max_left _ _)) hn
  have hn_sat : N_sat ≤ n := le_trans (le_trans (le_max_left N_sat _) (le_max_right _ _)) hn
  have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_right N_sat _) (le_max_right _ _)) hn
  let B₁ := Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
    ∃ α : Fin n → Bool, 6 * n < φ.satCount α
  let B₂ := Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
    ¬ φ.IsVertexExpander (n / xorExpDenom)
  let G := Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
    (∀ α : Fin n → Bool, φ.satCount α ≤ 6 * n) ∧
    (∀ d : ℕ, (d : ℝ) ≤ xorDegreeConst * (n : ℝ) → ¬ SosRefutableInDegree φ.eqSet ∅ d)
  have hcompl : Finset.univ ⊆ G ∪ (B₁ ∪ B₂) := by
    intro φ _
    by_cases h1 : φ ∈ B₁
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    · by_cases h2 : φ ∈ B₂
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ φ, ?_, ?_⟩)
        · intro α
          by_contra hlt
          exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ φ, α, by omega⟩)
        · intro d hd
          have hexp : φ.IsVertexExpander (n / xorExpDenom) := by
            by_contra hne
            exact h2 (Finset.mem_filter.2 ⟨Finset.mem_univ φ, hne⟩)
          have h2d1 : 2 * d + 1 ≤ (n / xorExpDenom) / 4 := by
            unfold xorDegreeConst at hd
            have hdn : (d : ℝ) * (1024 * 378 ^ 4 : ℝ) ≤ (n : ℝ) := by
              rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hd
              exact hd
            have hdn' : d * (1024 * 378 ^ 4) ≤ n := by exact_mod_cast hdn
            unfold xorExpDenom
            have hdiv : (n / (32 * 378 ^ 4)) / 4 = n / (128 * 378 ^ 4) := by
              rw [Nat.div_div_eq_div_mul]; ring_nf
            rw [hdiv]
            have : (2 * d + 1) * (128 * 378 ^ 4) ≤ n := by nlinarith
            exact (Nat.le_div_iff_mul_le (by positivity)).2 this
          have hnot_der := not_derives_of_isVertexExpander hexp
          exact not_sosRefutableInDegree_of_not_derives φ fun hder ↦
            hnot_der (hder.mono h2d1)
  have hcard_le : (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) ≤
      (G.card : ℝ) + (B₁.card : ℝ) + (B₂.card : ℝ) := by
    have h1 : Fintype.card (ThreeXorFormula n (8 * n)) ≤ G.card + (B₁.card + B₂.card) := by
      calc Fintype.card (ThreeXorFormula n (8 * n))
          = (Finset.univ : Finset (ThreeXorFormula n (8 * n))).card := (Finset.card_univ).symm
        _ ≤ (G ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hcompl
        _ ≤ G.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
        _ ≤ G.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have h2 : (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) ≤
        (G.card : ℝ) + ((B₁.card : ℝ) + (B₂.card : ℝ)) := by exact_mod_cast h1
    linarith
  have hB₁ : (B₁.card : ℝ) ≤ (ε / 2) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    have h1 := card_exists_satCount_gt_le n hn3
    have h2 : (512 / 729 : ℝ) ^ n ≤ ε / 2 :=
      le_of_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_sat).trans_lt hN_sat)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hB₂ : (B₂.card : ℝ) ≤ (ε / 2) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    convert hN_exp n hn_exp using 2
  have hncard : ({φ : ThreeXorFormula n (8 * n) |
      (∀ α : Fin n → Bool, φ.satCount α ≤ 6 * n) ∧
      (∀ d : ℕ, (d : ℝ) ≤ xorDegreeConst * (n : ℝ) →
        ¬ SosRefutableInDegree φ.eqSet ∅ d)}).ncard = G.card := by
    rw [← Set.ncard_coe_finset G]
    congr 1
    ext φ
    simp [G]
  rw [hncard]
  linarith

/-- **Existence of hard 3-XOR formulas with bounded cubic variable-degree sum**: there exists `n₀`
such that for every `n ≥ n₀`, there exists a 3-XOR formula `φ` on `n` variables with `8n`
constraints that:
1. has at most `6n` simultaneously satisfiable constraints (hence is unsatisfiable);
2. admits no multilinear SOS refutation of degree `≤ xorDegreeConst * n`;
3. has cubic variable-degree sum `∑_v (d_v(φ))^3 ≤ 62304 * n`. -/
theorem exists_hard_three_xor :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∃ φ : ThreeXorFormula n (8 * n),
        (∀ α : Fin n → Bool, φ.satCount α ≤ 6 * n) ∧
        (∀ d : ℕ, (d : ℝ) ≤ xorDegreeConst * (n : ℝ) → ¬ SosRefutableInDegree φ.eqSet ∅ d) ∧
        (∑ v : Fin n, (φ.varDegree v) ^ 3) ≤ 62304 * n := by
  classical
  obtain ⟨N_sat, hN_sat⟩ := exists_pow_lt (show (0 : ℝ) < 1 / 8 by norm_num)
    (by norm_num) (show (512 / 729 : ℝ) < 1 by norm_num)
  obtain ⟨N_exp, hN_exp⟩ := exists_card_not_expander_le (1 / 8) (by norm_num)
  refine ⟨max (max 3 (2048 * 378 ^ 4)) (max N_sat N_exp),
    le_trans (le_max_left 3 _) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left 3 _) (le_max_left _ _)) hn
  have hn_big : 2048 * 378 ^ 4 ≤ n := le_trans (le_trans (le_max_right 3 _) (le_max_left _ _)) hn
  have hn_sat : N_sat ≤ n := le_trans (le_trans (le_max_left N_sat _) (le_max_right _ _)) hn
  have hn_exp : N_exp ≤ n := le_trans (le_trans (le_max_right N_sat _) (le_max_right _ _)) hn
  have htot_pos : (0 : ℝ) < (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, ThreeXorConstraint.card_eq]
    have : 1 ≤ n - 2 := by omega
    have : 1 ≤ n - 1 := by omega
    positivity
  let B₁ := Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
    ∃ α : Fin n → Bool, 6 * n < φ.satCount α
  let B₂ := Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
    ¬ φ.IsVertexExpander (n / xorExpDenom)
  let B₃ := Finset.univ.filter fun φ : ThreeXorFormula n (8 * n) ↦
    62304 * n < ∑ v : Fin n, (φ.varDegree v) ^ 3
  have hB₁ : (B₁.card : ℝ) ≤ (1 / 8 : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) :=
    (card_exists_satCount_gt_le n hn3).trans (mul_le_mul_of_nonneg_right
      (le_of_lt ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_sat).trans_lt hN_sat))
      (by positivity))
  have hB₂ : (B₂.card : ℝ) ≤ (1 / 8 : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    convert hN_exp n hn_exp using 2
  have hB₃ : (B₃.card : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    have hmarkov : (B₃.card : ℝ) * (62304 * (n : ℝ)) ≤
        15576 * (n : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
      calc (B₃.card : ℝ) * (62304 * (n : ℝ))
          = ∑ _φ ∈ B₃, (62304 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ φ ∈ B₃, ∑ v : Fin n, ((φ.varDegree v : ℝ) ^ 3) := by
            refine Finset.sum_le_sum fun φ hφ ↦ ?_
            have hlt : 62304 * n < ∑ v : Fin n, (φ.varDegree v) ^ 3 := (Finset.mem_filter.1 hφ).2
            have hcast : (62304 * (n : ℝ)) ≤ ∑ v : Fin n, ((φ.varDegree v : ℝ) ^ 3) := by
              exact_mod_cast le_of_lt hlt
            exact hcast
        _ ≤ ∑ φ : ThreeXorFormula n (8 * n), ∑ v : Fin n, ((φ.varDegree v : ℝ) ^ 3) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
        _ ≤ 15576 * (n : ℝ) * (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) :=
            sum_varDegree_cube_le n hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  have hlt_univ : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) < (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) := by
    have h1 : (B₁ ∪ B₂ ∪ B₃).card ≤ B₁.card + B₂.card + B₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hne : (Finset.univ \ (B₁ ∪ B₂ ∪ B₃)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (ThreeXorFormula n (8 * n))) ⊆ B₁ ∪ B₂ ∪ B₃ :=
      Finset.sdiff_eq_empty_iff_subset.1 hempty
    have hle : (Fintype.card (ThreeXorFormula n (8 * n)) : ℝ) ≤ ((B₁ ∪ B₂ ∪ B₃).card : ℝ) := by
      exact_mod_cast (Finset.card_univ (α := ThreeXorFormula n (8 * n))).symm.le.trans
        (Finset.card_le_card hsub)
    linarith
  obtain ⟨φ, hφ⟩ := hne
  have hnot := (Finset.mem_sdiff.1 hφ).2
  simp only [Finset.mem_union, not_or] at hnot
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro α
    by_contra hlt
    exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ φ, α, by omega⟩)
  · intro d hd
    have hexp : φ.IsVertexExpander (n / xorExpDenom) := by
      by_contra hne'
      exact h2 (Finset.mem_filter.2 ⟨Finset.mem_univ φ, hne'⟩)
    have h2d1 : 2 * d + 1 ≤ (n / xorExpDenom) / 4 := by
      unfold xorDegreeConst at hd
      have hdn : (d : ℝ) * (1024 * 378 ^ 4 : ℝ) ≤ (n : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hd
        exact hd
      have hdn' : d * (1024 * 378 ^ 4) ≤ n := by exact_mod_cast hdn
      unfold xorExpDenom
      have hdiv : (n / (32 * 378 ^ 4)) / 4 = n / (128 * 378 ^ 4) := by
        rw [Nat.div_div_eq_div_mul]; ring_nf
      rw [hdiv]
      have : (2 * d + 1) * (128 * 378 ^ 4) ≤ n := by nlinarith
      exact (Nat.le_div_iff_mul_le (by positivity)).2 this
    exact not_sosRefutableInDegree_of_not_derives φ fun hder ↦
      (not_derives_of_isVertexExpander hexp) (hder.mono h2d1)
  · by_contra hlt
    exact h3 (Finset.mem_filter.2 ⟨Finset.mem_univ φ, by omega⟩)

end Papers.arxiv_1504_01656
