module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José de Jesús Hernández Serda, "On the
   classificaction of irrational numbers", arXiv:1506.00144 (v2),
   https://arxiv.org/abs/1506.00144v2. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_1506_00144.Defs

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Continued Fraction Expansion and Diophantine Properties of Euler's Constant `e`

This module formalizes the continued fraction expansion of Euler's constant
`e = [2; 1, 2, 1, 1, 4, 1, 1, 6, 1, 1, 8, ...]` following H. Cohn's elementary integration-by-parts
proof (*A Short Proof of the Simple Continued Fraction Expansion of e*, Amer. Math. Monthly 113,
2006), together with the arithmetic and Lyapunov-exponent properties of `e` used in
`arXiv:1506.00144` (*On the classification of irrational numbers*, by José de Jesús Hernández
Serda), under standard Lean axioms.

## Main declarations

- `eulerCFSeq`: the partial-quotient sequence `[2; 1, 2, 1, 1, 4, 1, 1, 6, ...]` of `e`.
- `cfDigit_fract_exp_one`: `GenContFract.cfDigit (Int.fract (Real.exp 1)) n = eulerCFSeq n` for
  `n ≥ 1`.
- `exp_one_eq_infEvalInt`: `Real.exp 1 = GenContFract.infEvalInt 2 eulerCFSeq`.
- `irrational_exp_one`: irrationality of `Real.exp 1`, deduced from its infinite continued
  fraction expansion.
- `partialQuotient_exp_one`: `(Real.exp 1).partialQuotient k = eulerCFSeq (k + 1)`.
- `exp_one_not_isBoundedType`: `Real.exp 1` is not of bounded type.
- `exp_one_mem_diophantineAll`: `Real.exp 1 ∈ diophantineAll` (`e ∈ D(+)`).
- `prod_two_mul_le_den_convergent_exp_one`: factorial lower bound
  `∏ j ∈ Finset.range (k + 1), 2 * (j + 1) ≤ ((Real.exp 1).convergent (3 * k + 2)).den`.
- `limsup_two_div_mul_log_den_exp_one`: divergence `limsup (2 / n) * log q_n = ⊤`.
- `den_convergent_exp_one_one`, `partialQuotient_exp_one_one`: explicit values `q_1 = 1` and
  `a_2 = 2`.

## Source correspondence (`arXiv:1506.00144v2`)

- `main.tex:88`: Euler's constant `e` belongs to `D(+)`.
- `main.tex:174-177`: Continued fraction expansion of `e`, `e ∈ D(+)`, and `e` not of bounded type.
- `main.tex:178-185`: Subsequence lower bound along `n = 3k + 2` and divergence
  `limsup_{n → ∞} (2 / n) log q_n = ∞`.
-/

namespace Papers.arxiv_1506_00144

open Filter Set
open scoped ENNReal

public section

/-! ### 1. Partial-Quotient Sequence of Euler's Constant -/

/-- The continued fraction partial-quotient sequence of Euler's constant `e`:
`a₀ = 2`, `a_{3k+1} = 1`, `a_{3k+2} = 2(k + 1)`, and `a_{3k+3} = 1`. -/
def eulerCFSeq (n : ℕ) : ℕ :=
  if n = 0 then 2 else if n % 3 = 2 then 2 * (n / 3 + 1) else 1

/-- Definitional unfolding of `eulerCFSeq`. -/
theorem eulerCFSeq_def (n : ℕ) :
    eulerCFSeq n = if n = 0 then 2 else if n % 3 = 2 then 2 * (n / 3 + 1) else 1 := by
  rfl

/-- Leading integer term `eulerCFSeq 0 = 2`. -/
@[simp]
theorem eulerCFSeq_zero : eulerCFSeq 0 = 2 := by
  rfl

/-- Value `eulerCFSeq (3 * k + 1) = 1`. -/
@[simp]
theorem eulerCFSeq_three_mul_add_one (k : ℕ) : eulerCFSeq (3 * k + 1) = 1 := by
  rw [eulerCFSeq_def]
  have h1 : 3 * k + 1 ≠ 0 := by omega
  have h2 : (3 * k + 1) % 3 ≠ 2 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]

/-- Value `eulerCFSeq (3 * k + 2) = 2 * (k + 1)`. -/
@[simp]
theorem eulerCFSeq_three_mul_add_two (k : ℕ) : eulerCFSeq (3 * k + 2) = 2 * (k + 1) := by
  rw [eulerCFSeq_def]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
  rw [show (3 * k + 2) / 3 = k by omega]

/-- Value `eulerCFSeq (3 * k + 3) = 1`. -/
@[simp]
theorem eulerCFSeq_three_mul_add_three (k : ℕ) : eulerCFSeq (3 * k + 3) = 1 := by
  rw [eulerCFSeq_def]
  have h1 : 3 * k + 3 ≠ 0 := by omega
  have h2 : (3 * k + 3) % 3 ≠ 2 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]

/-- Every entry of `eulerCFSeq` is at least `1`. -/
theorem one_le_eulerCFSeq (n : ℕ) : 1 ≤ eulerCFSeq n := by
  rw [eulerCFSeq_def]
  split_ifs <;> omega

/-- Linear upper bound `eulerCFSeq n ≤ n` for `n ≥ 1`. -/
theorem eulerCFSeq_le_self {n : ℕ} (hn : 1 ≤ n) : eulerCFSeq n ≤ n := by
  rw [eulerCFSeq_def]
  split_ifs <;> omega

/-- Linear upper bound `eulerCFSeq (n + 1) ≤ n + 1` for all `n : ℕ`. -/
theorem eulerCFSeq_succ_le (n : ℕ) : eulerCFSeq (n + 1) ≤ n + 1 :=
  eulerCFSeq_le_self (Nat.succ_pos n)

/-! ### 2. Cohn's Elementary Integrals and Three-Step Recurrence -/

private noncomputable def eulerIntA (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.exp x

private noncomputable def eulerIntB (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n * Real.exp x

private noncomputable def eulerIntC (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ (n + 1) * Real.exp x

private theorem continuous_pow_one_sub_mul_exp (p q : ℕ) :
    Continuous fun x : ℝ ↦ x ^ p * (1 - x) ^ q * Real.exp x := by
  fun_prop

private theorem integral_pow_one_sub_mul_exp_pos (p q : ℕ) :
    0 < ∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q * Real.exp x := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_pow_one_sub_mul_exp p q).intervalIntegrable 0 1) ?_ zero_lt_one
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  positivity

private theorem eulerIntA_pos (n : ℕ) : 0 < eulerIntA n := by
  rw [eulerIntA]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact mul_pos (one_div_pos.mpr hfac) (integral_pow_one_sub_mul_exp_pos n n)

private theorem eulerIntB_pos (n : ℕ) : 0 < eulerIntB n := by
  rw [eulerIntB]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact mul_pos (one_div_pos.mpr hfac) (integral_pow_one_sub_mul_exp_pos (n + 1) n)

private theorem eulerIntC_pos (n : ℕ) : 0 < eulerIntC n := by
  rw [eulerIntC]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact mul_pos (one_div_pos.mpr hfac) (integral_pow_one_sub_mul_exp_pos n (n + 1))

private theorem eulerIntA_zero : eulerIntA 0 = Real.exp 1 - 1 := by
  simp [eulerIntA, integral_exp]

private theorem eulerIntB_zero : eulerIntB 0 = 1 := by
  rw [eulerIntB]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t) (x ^ 1 * (1 - x) ^ 0 * Real.exp x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    convert h1.mul h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 1 * (1 - x) ^ 0 * Real.exp x)
      MeasureTheory.volume 0 1 :=
    (continuous_pow_one_sub_mul_exp 1 0).intervalIntegrable 0 1
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Nat.factorial_zero, Nat.cast_one, one_div, inv_one, one_mul, zero_add]
  rw [hval]
  norm_num

private theorem eulerIntA_eq_add (n : ℕ) : eulerIntA n = eulerIntB n + eulerIntC n := by
  rw [eulerIntA, eulerIntB, eulerIntC, ← mul_add, ← intervalIntegral.integral_add
    ((continuous_pow_one_sub_mul_exp (n + 1) n).intervalIntegrable 0 1)
    ((continuous_pow_one_sub_mul_exp n (n + 1)).intervalIntegrable 0 1)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

private theorem eulerIntC_zero : eulerIntC 0 = Real.exp 1 - 2 := by
  linarith [eulerIntA_eq_add 0, eulerIntA_zero, eulerIntB_zero]

private theorem hasDerivAt_pow_mul_one_sub_pow (p q : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (p + 1) * (1 - t) ^ (q + 1))
      (((p + 1 : ℝ) * x ^ p * (1 - x) ^ (q + 1)) -
        ((q + 1 : ℝ) * x ^ (p + 1) * (1 - x) ^ q)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * x ^ p) x := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (p + 1) x
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg).const_add (1 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (q + 1))
      (((q + 1 : ℕ) : ℝ) * (1 - x) ^ q * (-1)) x := by
    simpa [Function.comp_def, Nat.add_sub_cancel] using (hasDerivAt_pow (q + 1) (1 - x)).comp x h2
  convert h1.mul h3 using 1
  push_cast
  ring

private theorem integral_pow_one_sub_ibp (p q : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ (q + 1) * Real.exp x =
      (q + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q * Real.exp x) -
      (p + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ (q + 1) * Real.exp x) := by
  let u : ℝ → ℝ := fun x ↦ x ^ (p + 1) * (1 - x) ^ (q + 1)
  let u' : ℝ → ℝ := fun x ↦
    (p + 1 : ℝ) * x ^ p * (1 - x) ^ (q + 1) - (q + 1 : ℝ) * x ^ (p + 1) * (1 - x) ^ q
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x :=
    fun x _ ↦ hasDerivAt_pow_mul_one_sub_pow p q x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Real.exp (Real.exp x) x :=
    fun x _ ↦ Real.hasDerivAt_exp x
  have hu' : IntervalIntegrable u' MeasureTheory.volume 0 1 := by
    have hc : Continuous u' := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hv' : IntervalIntegrable Real.exp MeasureTheory.volume 0 1 :=
    Real.continuous_exp.intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  rw [hu1, hu0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have h1 : IntervalIntegrable
      (fun x : ℝ ↦ (p + 1 : ℝ) * (x ^ p * (1 - x) ^ (q + 1) * Real.exp x))
      MeasureTheory.volume 0 1 :=
    ((continuous_pow_one_sub_mul_exp p (q + 1)).const_mul _).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ (q + 1 : ℝ) * (x ^ (p + 1) * (1 - x) ^ q * Real.exp x))
      MeasureTheory.volume 0 1 :=
    ((continuous_pow_one_sub_mul_exp (p + 1) q).const_mul _).intervalIntegrable 0 1
  have hsplit : ∫ x in (0 : ℝ)..1, u' x * Real.exp x =
      (p + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ (q + 1) * Real.exp x) -
      (q + 1 : ℝ) * (∫ x in (0 : ℝ)..1, x ^ (p + 1) * (1 - x) ^ q * Real.exp x) := by
    have hcongr : ∫ x in (0 : ℝ)..1, u' x * Real.exp x =
        ∫ x in (0 : ℝ)..1,
          ((p + 1 : ℝ) * (x ^ p * (1 - x) ^ (q + 1) * Real.exp x) -
           (q + 1 : ℝ) * (x ^ (p + 1) * (1 - x) ^ q * Real.exp x)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [u']
      ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

private theorem eulerIntB_eq_add (n : ℕ) : eulerIntB n = eulerIntC n + eulerIntA (n + 1) := by
  have hibp := integral_pow_one_sub_ibp n n
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eulerIntA, eulerIntB, eulerIntC, hfac, hibp]
  field_simp [hfac_ne, hn1_ne]
  ring

private theorem eulerIntC_eq_mul_add (n : ℕ) :
    eulerIntC n = (2 * (n + 1 : ℝ)) * eulerIntA (n + 1) + eulerIntB (n + 1) := by
  have hibp := integral_pow_one_sub_ibp (n + 1) n
  have hred :
      ∫ x in (0 : ℝ)..1, x ^ (n + 2) * (1 - x) ^ n * Real.exp x =
        (∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n * Real.exp x) -
        (∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ (n + 1) * Real.exp x) := by
    rw [← intervalIntegral.integral_sub
      ((continuous_pow_one_sub_mul_exp (n + 1) n).intervalIntegrable 0 1)
      ((continuous_pow_one_sub_mul_exp (n + 1) (n + 1)).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hB1 : eulerIntB (n + 1) = eulerIntB n - (2 * (n : ℝ) + 3) * eulerIntA (n + 1) := by
    rw [eulerIntB, eulerIntB, eulerIntA, hfac]
    have hibp' : ∫ x in (0 : ℝ)..1, x ^ (n + 2) * (1 - x) ^ (n + 1) * Real.exp x =
        ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n * Real.exp x) -
        (2 * (n : ℝ) + 3) * (∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ (n + 1) * Real.exp x) := by
      rw [hred] at hibp
      push_cast at hibp
      linarith
    rw [show n + 1 + 1 = n + 2 by omega, hibp']
    field_simp [hfac_ne, hn1_ne]
  linarith [eulerIntB_eq_add n]

/-! ### 3. Unified Remainder Sequence and Gauss-Map Orbit of `Int.fract (Real.exp 1)` -/

private noncomputable def eulerRem (m : ℕ) : ℝ :=
  match m % 3 with
  | 0 => eulerIntB (m / 3)
  | 1 => eulerIntC (m / 3)
  | _ => eulerIntA (m / 3 + 1)

private theorem eulerRem_zero : eulerRem 0 = 1 := by
  simp [eulerRem, eulerIntB_zero]

private theorem eulerRem_one : eulerRem 1 = Real.exp 1 - 2 := by
  simp [eulerRem, eulerIntC_zero]

private theorem eulerRem_three_mul (k : ℕ) : eulerRem (3 * k) = eulerIntB k := by
  simp [eulerRem]

private theorem eulerRem_three_mul_add_one (k : ℕ) : eulerRem (3 * k + 1) = eulerIntC k := by
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  have h2 : (3 * k + 1) / 3 = k := by omega
  simp [eulerRem, h1, h2]

private theorem eulerRem_three_mul_add_two (k : ℕ) :
    eulerRem (3 * k + 2) = eulerIntA (k + 1) := by
  have h1 : (3 * k + 2) % 3 = 2 := by omega
  have h2 : (3 * k + 2) / 3 = k := by omega
  simp [eulerRem, h1, h2]

private theorem eulerRem_pos (m : ℕ) : 0 < eulerRem m := by
  unfold eulerRem
  split
  · exact eulerIntB_pos _
  · exact eulerIntC_pos _
  · exact eulerIntA_pos _

private theorem eulerRem_rec (m : ℕ) :
    eulerRem m = (eulerCFSeq (m + 1) : ℝ) * eulerRem (m + 1) + eulerRem (m + 2) := by
  obtain ⟨k, rfl | rfl | rfl⟩ :
      ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 :=
    ⟨m / 3, by omega⟩
  · rw [eulerRem_three_mul, eulerRem_three_mul_add_one, eulerRem_three_mul_add_two,
      eulerCFSeq_three_mul_add_one]
    simp [eulerIntB_eq_add]
  · rw [eulerRem_three_mul_add_one, show 3 * k + 1 + 1 = 3 * k + 2 by omega,
      show 3 * k + 1 + 2 = 3 * (k + 1) by omega, eulerRem_three_mul_add_two,
      eulerRem_three_mul, eulerCFSeq_three_mul_add_two]
    push_cast
    exact eulerIntC_eq_mul_add k
  · rw [eulerRem_three_mul_add_two, show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
      show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by omega, eulerRem_three_mul,
      eulerRem_three_mul_add_one, show 3 * (k + 1) = 3 * k + 3 by omega,
      eulerCFSeq_three_mul_add_three]
    simp [eulerIntA_eq_add]

private theorem eulerRem_ratio_pos (m : ℕ) : 0 < eulerRem (m + 1) / eulerRem m :=
  div_pos (eulerRem_pos (m + 1)) (eulerRem_pos m)

private theorem eulerRem_ratio_lt_one (m : ℕ) : eulerRem (m + 1) / eulerRem m < 1 := by
  rw [div_lt_one (eulerRem_pos m), eulerRem_rec m]
  have ha : (1 : ℝ) ≤ (eulerCFSeq (m + 1) : ℝ) := by exact_mod_cast one_le_eulerCFSeq (m + 1)
  have hr1 : 0 < eulerRem (m + 1) := eulerRem_pos (m + 1)
  have hr2 : 0 < eulerRem (m + 2) := eulerRem_pos (m + 2)
  nlinarith

private theorem eulerRem_ratio_eq_gaussBranch (m : ℕ) :
    eulerRem (m + 1) / eulerRem m =
      GenContFract.gaussBranch ((eulerCFSeq (m + 1) : ℤ) : ℝ)
        (eulerRem (m + 2) / eulerRem (m + 1)) := by
  rw [GenContFract.gaussBranch_eq_inv, Int.cast_natCast]
  have h1 : eulerRem (m + 1) ≠ 0 := (eulerRem_pos (m + 1)).ne'
  have hrec := eulerRem_rec m
  rw [hrec]
  field_simp [h1]

private theorem fract_exp_one : Int.fract (Real.exp 1) = Real.exp 1 - 2 := by
  have hfl : ⌊Real.exp 1⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨Real.exp_one_gt_two.le, Real.exp_one_lt_three⟩
  rw [Int.fract, hfl]
  norm_num

private theorem iterate_gaussMap_fract_exp_one (m : ℕ) :
    GenContFract.gaussMap^[m] (Int.fract (Real.exp 1)) = eulerRem (m + 1) / eulerRem m := by
  induction m with
  | zero =>
    simp [fract_exp_one, eulerRem_zero, eulerRem_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, eulerRem_ratio_eq_gaussBranch m]
    exact GenContFract.gaussMap_gaussBranch (eulerCFSeq (m + 1) : ℤ)
      (eulerRem_ratio_pos (m + 1)).le (eulerRem_ratio_lt_one (m + 1))

private theorem gaussDigit_iterate_fract_exp_one (m : ℕ) :
    GenContFract.gaussDigit (GenContFract.gaussMap^[m] (Int.fract (Real.exp 1))) =
      (eulerCFSeq (m + 1) : ℤ) := by
  rw [iterate_gaussMap_fract_exp_one m, eulerRem_ratio_eq_gaussBranch m]
  exact GenContFract.gaussDigit_gaussBranch (eulerCFSeq (m + 1) : ℤ)
    (eulerRem_ratio_pos (m + 1)).le (eulerRem_ratio_lt_one (m + 1))

/-! ### 4. Continued Fraction Expansion, Irrationality, and Partial Quotients of `e` -/

/-- Every continued-fraction digit of `Int.fract (Real.exp 1)` matches `eulerCFSeq`. -/
theorem cfDigit_fract_exp_one {n : ℕ} (hn : 1 ≤ n) :
    GenContFract.cfDigit (Int.fract (Real.exp 1)) n = eulerCFSeq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [GenContFract.cfDigit_succ, gaussDigit_iterate_fract_exp_one k, Int.toNat_natCast]

/-- Exact infinite simple continued fraction evaluation of Euler's constant:
`Real.exp 1 = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...]`. -/
theorem exp_one_eq_infEvalInt : Real.exp 1 = GenContFract.infEvalInt 2 eulerCFSeq := by
  have hx : Int.fract (Real.exp 1) ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hd : ∀ n, 1 ≤ n → 1 ≤ GenContFract.cfDigit (Int.fract (Real.exp 1)) n := fun n hn ↦ by
    rw [cfDigit_fract_exp_one hn]
    exact one_le_eulerCFSeq n
  have hfract := GenContFract.eq_infEvalInt_of_one_le_cfDigit hx hd
  have hsame :
      GenContFract.infEvalInt 0 (GenContFract.cfDigit (Int.fract (Real.exp 1))) =
        GenContFract.infEvalInt 0 eulerCFSeq := by
    rw [GenContFract.infEvalInt_def, GenContFract.infEvalInt_def]
    congr 1
    ext n
    rw [GenContFract.finEvalInt_def, GenContFract.finEvalInt_def]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    exact cfDigit_fract_exp_one (Nat.succ_pos i)
  rw [GenContFract.infEvalInt_eq_add 2 (fun i _ ↦ one_le_eulerCFSeq i), ← hsame, ← hfract,
    fract_exp_one]
  norm_num

/-- Euler's constant `e` is irrational. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rw [exp_one_eq_infEvalInt]
  exact GenContFract.irrational_infEvalInt 2 (fun i _ ↦ one_le_eulerCFSeq i)

/-- The `k`-th partial quotient `(Real.exp 1).partialQuotient k` equals `eulerCFSeq (k + 1)`. -/
theorem partialQuotient_exp_one (k : ℕ) :
    (Real.exp 1).partialQuotient k = eulerCFSeq (k + 1) := by
  have hcast : (((Real.exp 1).partialQuotient k : ℕ) : ℝ) = (eulerCFSeq (k + 1) : ℝ) := by
    rw [Real.cast_partialQuotient_of_not_terminatedAt (irrational_exp_one.not_of_terminatedAt k),
      GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate irrational_exp_one k,
      gaussDigit_iterate_fract_exp_one k]
    simp
  exact_mod_cast hcast

/-- Explicit partial quotient `a₂(e) = 2` (0-indexed `(Real.exp 1).partialQuotient 1 = 2`). -/
theorem partialQuotient_exp_one_one : (Real.exp 1).partialQuotient 1 = 2 := by
  rw [partialQuotient_exp_one 1]
  exact eulerCFSeq_three_mul_add_two 0

/-- Explicit first convergent denominator `q₁(e) = 1`. -/
theorem den_convergent_exp_one_one : ((Real.exp 1).convergent 1).den = 1 := by
  have hd : (((Real.exp 1).convergent 1).den : ℝ) = (GenContFract.of (Real.exp 1)).dens 1 :=
    Real.den_convergent (Real.exp 1) 1
  have hpart : (GenContFract.of (Real.exp 1)).partDens.get? 0 = some (1 : ℝ) := by
    rw [GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate irrational_exp_one 0,
      gaussDigit_iterate_fract_exp_one 0, eulerCFSeq_three_mul_add_one 0]
    simp
  obtain ⟨gp, hgp, hgb⟩ := GenContFract.exists_s_b_of_partDen hpart
  have hga : gp.a = 1 := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hgp)
  have h0 : (GenContFract.of (Real.exp 1)).s.get? 0 = some ⟨1, 1⟩ := by
    cases gp
    simp only at hga hgb
    subst hga hgb
    exact hgp
  have hdens1 : (GenContFract.of (Real.exp 1)).dens 1 = 1 := GenContFract.first_den_eq h0
  rw [hdens1] at hd
  exact_mod_cast hd

/-! ### 5. Unbounded Partial Quotients, `e ∈ D(+)`, and Divergent Upper Lyapunov Exponent -/

/-- Euler's constant `e` is not of bounded type. -/
theorem exp_one_not_isBoundedType : ¬ IsBoundedType (Real.exp 1) := by
  rw [isBoundedType_iff]
  rintro ⟨_, M, hM⟩
  have h := hM (3 * M + 1)
  rw [partialQuotient_exp_one (3 * M + 1), show 3 * M + 1 + 1 = 3 * M + 2 by omega,
    eulerCFSeq_three_mul_add_two M] at h
  omega

private theorem two_pow_half_le_fib_succ : ∀ k : ℕ, 2 ^ (k / 2) ≤ Nat.fib (k + 1)
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := two_pow_half_le_fib_succ k
    have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (Nat.le_succ _)
    have hrec : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hpow : 2 ^ ((k + 2) / 2) = 2 * 2 ^ (k / 2) := by
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ, mul_comm]
    rw [show k + 2 + 1 = k + 3 by omega, hpow, hrec]
    omega

private theorem log_add_two_div_log_den_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      Real.log ((k : ℝ) + 2) / Real.log (((Real.exp 1).convergent k).den : ℝ) ≤ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ : ℝ := ε * Real.log 2 / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((|Real.log δ| + 6 * δ) / (3 * δ))
  filter_upwards [eventually_ge_atTop (max N 2)] with k hk
  have hkN : N ≤ k := (le_max_left N 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right N 2).trans hk
  have hfib : 2 ^ (k / 2) ≤ ((Real.exp 1).convergent k).den :=
    (two_pow_half_le_fib_succ k).trans (Real.fib_succ_le_den_convergent irrational_exp_one k)
  have hq_ge : (2 : ℝ) ^ (k / 2) ≤ (((Real.exp 1).convergent k).den : ℝ) := by
    exact_mod_cast hfib
  have hlog_ge : ((k / 2 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log (((Real.exp 1).convergent k).den : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k / 2) := by positivity
    calc ((k / 2 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (k / 2)) :=
          (Real.log_pow 2 (k / 2)).symm
      _ ≤ Real.log (((Real.exp 1).convergent k).den : ℝ) :=
          Real.log_le_log hpow_pos hq_ge
  have hk_half_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k / 2)
  have hlogq_pos : 0 < Real.log (((Real.exp 1).convergent k).den : ℝ) :=
    lt_of_lt_of_le (mul_pos hk_half_pos hlog2) hlog_ge
  rw [div_le_iff₀ hlogq_pos]
  have hk_half_ge : ((k : ℝ) - 1) / 2 ≤ ((k / 2 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k / 2) + 1 := by omega
    have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hlog_ub : Real.log ((k : ℝ) + 2) ≤ δ * ((k : ℝ) + 2) - 1 - Real.log δ := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hmul : Real.log (δ * ((k : ℝ) + 2)) = Real.log δ + Real.log ((k : ℝ) + 2) :=
      Real.log_mul hδ.ne' hk2_pos.ne'
    have hle := Real.log_le_sub_one_of_pos (mul_pos hδ hk2_pos)
    linarith
  have hNk : (|Real.log δ| + 6 * δ) / (3 * δ) < (k : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hkN)
  have h3δ : |Real.log δ| + 6 * δ < 3 * δ * (k : ℝ) := by
    have := (div_lt_iff₀ (show (0 : ℝ) < 3 * δ by positivity)).mp hNk
    linarith
  have habs : -Real.log δ ≤ |Real.log δ| := neg_le_abs (Real.log δ)
  have hεq : 4 * δ * ((k : ℝ) - 1) ≤ ε * Real.log (((Real.exp 1).convergent k).den : ℝ) := by
    have h1 : 4 * δ * ((k : ℝ) - 1) ≤ ε * (((k / 2 : ℕ) : ℝ) * Real.log 2) := by
      have : 4 * δ * ((k : ℝ) - 1) = ε * ((((k : ℝ) - 1) / 2) * Real.log 2) := by
        dsimp only [δ]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk_half_ge hlog2.le) hε.le
    exact h1.trans (mul_le_mul_of_nonneg_left hlog_ge hε.le)
  linarith

/-- Euler's constant `e` belongs to `D(+) = ⋂_{γ > 0} D(γ)`. -/
theorem exp_one_mem_diophantineAll : Real.exp 1 ∈ diophantineAll := by
  rw [mem_diophantineAll_iff]
  intro γ hγ
  rw [mem_diophantineClassOf_iff_diophantineType]
  refine TauCeti.diophantineType_of_irrationalityExponent_lt irrational_exp_one ?_
  rw [TauCeti.irrationalityExponent_eq_one_add_limsup irrational_exp_one]
  have hlim :
      limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (((Real.exp 1).convergent (k + 1)).den : ℝ) /
          Real.log (((Real.exp 1).convergent k).den : ℝ))) atTop ≤
        ENNReal.ofReal (1 + γ / 2) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 2, log_add_two_div_log_den_eventually_le (half_pos hγ)]
      with k hk2 hratio
    apply ENNReal.ofReal_le_ofReal
    have hq_succ : ((Real.exp 1).convergent (k + 1)).den ≤
        (k + 2) * ((Real.exp 1).convergent k).den := by
      have h1 := irrational_exp_one.den_convergent_succ_le_partialQuotient_add_one_mul k
      have h2 : (Real.exp 1).partialQuotient k + 1 ≤ k + 2 := by
        rw [partialQuotient_exp_one k]
        exact Nat.add_le_add_right (eulerCFSeq_succ_le k) 1
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hq_ge2 : (2 : ℝ) ≤ (((Real.exp 1).convergent k).den : ℝ) := by
      have hfib : 2 ^ (k / 2) ≤ ((Real.exp 1).convergent k).den :=
        (two_pow_half_le_fib_succ k).trans (Real.fib_succ_le_den_convergent irrational_exp_one k)
      have hpow : 2 ≤ 2 ^ (k / 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hpow.trans hfib
    have hlogq_pos : 0 < Real.log (((Real.exp 1).convergent k).den : ℝ) :=
      Real.log_pos (by linarith)
    have hq_pos : (0 : ℝ) < (((Real.exp 1).convergent k).den : ℝ) := by linarith
    have hq_succ_pos : (0 : ℝ) < (((Real.exp 1).convergent (k + 1)).den : ℝ) :=
      Nat.cast_pos.mpr ((Real.exp 1).convergent (k + 1)).den_pos
    have hlog_succ :
        Real.log (((Real.exp 1).convergent (k + 1)).den : ℝ) ≤
          Real.log ((k : ℝ) + 2) + Real.log (((Real.exp 1).convergent k).den : ℝ) := by
      have hcast : (((Real.exp 1).convergent (k + 1)).den : ℝ) ≤
          ((k : ℝ) + 2) * (((Real.exp 1).convergent k).den : ℝ) := by
        exact_mod_cast hq_succ
      calc Real.log (((Real.exp 1).convergent (k + 1)).den : ℝ)
          ≤ Real.log (((k : ℝ) + 2) * (((Real.exp 1).convergent k).den : ℝ)) :=
            Real.log_le_log hq_succ_pos hcast
        _ = Real.log ((k : ℝ) + 2) + Real.log (((Real.exp 1).convergent k).den : ℝ) :=
            Real.log_mul (by positivity) hq_pos.ne'
    have hdiv :
        Real.log (((Real.exp 1).convergent (k + 1)).den : ℝ) /
          Real.log (((Real.exp 1).convergent k).den : ℝ) ≤
        Real.log ((k : ℝ) + 2) / Real.log (((Real.exp 1).convergent k).den : ℝ) + 1 := by
      rw [div_le_iff₀ hlogq_pos]
      have : (Real.log ((k : ℝ) + 2) / Real.log (((Real.exp 1).convergent k).den : ℝ) + 1) *
          Real.log (((Real.exp 1).convergent k).den : ℝ) =
          Real.log ((k : ℝ) + 2) + Real.log (((Real.exp 1).convergent k).den : ℝ) := by
        field_simp [hlogq_pos.ne']
      linarith
    linarith
  have hsum : (1 : ℝ≥0∞) + ENNReal.ofReal (1 + γ / 2) = ENNReal.ofReal (2 + γ / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
    ring_nf
  calc (1 : ℝ≥0∞) + limsup (fun k : ℕ ↦ ENNReal.ofReal
          (Real.log (((Real.exp 1).convergent (k + 1)).den : ℝ) /
            Real.log (((Real.exp 1).convergent k).den : ℝ))) atTop
      ≤ (1 : ℝ≥0∞) + ENNReal.ofReal (1 + γ / 2) := by
          rw [add_comm (1 : ℝ≥0∞), add_comm (1 : ℝ≥0∞)]
          exact add_le_add_left hlim 1
    _ = ENNReal.ofReal (2 + γ / 2) := hsum
    _ < ENNReal.ofReal (2 + γ) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-- Factorial lower bound on the convergent denominators of `e` along `n = 3k + 2`:
`∏_{j=0}^k 2(j + 1) ≤ q_{3k+2}(e)`. -/
theorem prod_two_mul_le_den_convergent_exp_one (k : ℕ) :
    (∏ j ∈ Finset.range (k + 1), 2 * (j + 1)) ≤ ((Real.exp 1).convergent (3 * k + 2)).den := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.prod_range_one, mul_zero, zero_add]
    have h1 := irrational_exp_one.partialQuotient_mul_den_convergent_le 1
    rw [partialQuotient_exp_one_one] at h1
    have hq1 : 1 ≤ ((Real.exp 1).convergent 1).den := ((Real.exp 1).convergent 1).den_pos
    exact (by omega : 2 ≤ 2 * ((Real.exp 1).convergent 1).den).trans h1
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hmono : ((Real.exp 1).convergent (3 * k + 2)).den ≤
        ((Real.exp 1).convergent (3 * k + 4)).den :=
      Real.monotone_den_convergent (Real.exp 1) (by omega)
    have hstep := irrational_exp_one.partialQuotient_mul_den_convergent_le (3 * k + 4)
    rw [partialQuotient_exp_one (3 * k + 4),
      show 3 * k + 4 + 1 = 3 * (k + 1) + 2 by omega,
      eulerCFSeq_three_mul_add_two (k + 1)] at hstep
    have hmul :
        (∏ j ∈ Finset.range (k + 1), 2 * (j + 1)) * (2 * (k + 1 + 1)) ≤
          (2 * (k + 1 + 1)) * ((Real.exp 1).convergent (3 * k + 4)).den := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (ih.trans hmono)
    exact hmul.trans (by simpa [show 3 * (k + 1) + 2 = 3 * k + 4 + 1 by omega] using hstep)

/-- Divergence of the upper exponential growth rate of convergent denominators of `e`:
`limsup_{n → ∞} (2 / n) log q_n(e) = ⊤`. -/
theorem limsup_two_div_mul_log_den_exp_one :
    limsup
      (fun n : ℕ ↦
        ((((2 : ℝ) / n) * Real.log (((Real.exp 1).convergent n).den : ℝ)) : EReal))
      atTop = ⊤ := by
  set u : ℕ → EReal := fun n ↦
    ((((2 : ℝ) / n) * Real.log (((Real.exp 1).convergent n).den : ℝ)) : EReal)
  have hforall : ∀ M : ℝ, (M : EReal) ≤ limsup u atTop := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    set C : ℝ := max M 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hMC : M ≤ C := le_max_left M 1
    set B : ℕ := Nat.ceil (Real.exp (4 * C)) + 1
    have hB_pos : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
    have hB_real : Real.exp (4 * C) ≤ (B : ℝ) := by
      have hceil : Real.exp (4 * C) ≤ (Nat.ceil (Real.exp (4 * C)) : ℝ) := Nat.le_ceil _
      have hsucc : (Nat.ceil (Real.exp (4 * C)) : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith
      exact hceil.trans hsucc
    have hlogB : 4 * C ≤ Real.log (B : ℝ) := by
      calc 4 * C = Real.log (Real.exp (4 * C)) := (Real.log_exp (4 * C)).symm
        _ ≤ Real.log (B : ℝ) := Real.log_le_log (Real.exp_pos _) hB_real
    set k : ℕ := max N (2 * B)
    have hkN : N ≤ k := le_max_left N (2 * B)
    have hkB : 2 * B ≤ k := le_max_right N (2 * B)
    refine ⟨3 * k + 2, by omega, ?_⟩
    dsimp only [u]
    have hcoe :
        (((((2 : ℝ) / ((3 * k + 2 : ℕ) : ℝ)) *
          Real.log (((Real.exp 1).convergent (3 * k + 2)).den : ℝ)) : ℝ) : EReal) =
        (((2 : ℝ) : EReal) / ((3 * k + 2 : ℕ) : EReal)) *
          (Real.log (((Real.exp 1).convergent (3 * k + 2)).den : ℝ) : EReal) := by
      rw [EReal.coe_mul, EReal.coe_div, EReal.coe_natCast]
    rw [← hcoe, EReal.coe_le_coe_iff]
    have hpow_le_prod : B ^ (k + 1 - B) ≤ ∏ j ∈ Finset.range (k + 1), 2 * (j + 1) := by
      have hsub : Finset.Ico B (k + 1) ⊆ Finset.range (k + 1) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_range.mpr hj.2
      calc B ^ (k + 1 - B)
          = ∏ _j ∈ Finset.Ico B (k + 1), B := by
              rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ ∏ j ∈ Finset.Ico B (k + 1), 2 * (j + 1) := by
              refine Finset.prod_le_prod fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              omega
        _ ≤ ∏ j ∈ Finset.range (k + 1), 2 * (j + 1) := by
              refine Finset.prod_le_prod_of_subset_of_one_le hsub fun j _ _ ↦ by omega
    have hpow_le_den : B ^ (k + 1 - B) ≤ ((Real.exp 1).convergent (3 * k + 2)).den :=
      hpow_le_prod.trans (prod_two_mul_le_den_convergent_exp_one k)
    have hlog_le :
        ((k + 1 - B : ℕ) : ℝ) * Real.log (B : ℝ) ≤
          Real.log (((Real.exp 1).convergent (3 * k + 2)).den : ℝ) := by
      have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hcast : ((B : ℝ) ^ (k + 1 - B)) ≤
          (((Real.exp 1).convergent (3 * k + 2)).den : ℝ) := by
        exact_mod_cast hpow_le_den
      calc ((k + 1 - B : ℕ) : ℝ) * Real.log (B : ℝ)
          = Real.log ((B : ℝ) ^ (k + 1 - B)) := (Real.log_pow (B : ℝ) (k + 1 - B)).symm
        _ ≤ Real.log (((Real.exp 1).convergent (3 * k + 2)).den : ℝ) :=
            Real.log_le_log (pow_pos hB_posR _) hcast
    have h3k_pos : (0 : ℝ) < ((3 * k + 2 : ℕ) : ℝ) := by positivity
    have hlin : ((3 * k + 2 : ℕ) : ℝ) ≤ 8 * ((k + 1 - B : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * k + 2 ≤ 8 * (k + 1 - B))
    have hstep1 : C ≤ (2 / ((3 * k + 2 : ℕ) : ℝ)) * (((k + 1 - B : ℕ) : ℝ) * (4 * C)) := by
      rw [le_iff_lt_or_eq] at hlin
      have : (2 / ((3 * k + 2 : ℕ) : ℝ)) * (((k + 1 - B : ℕ) : ℝ) * (4 * C)) =
          (8 * ((k + 1 - B : ℕ) : ℝ) / ((3 * k + 2 : ℕ) : ℝ)) * C := by
        ring
      rw [this]
      have hone : (1 : ℝ) ≤ 8 * ((k + 1 - B : ℕ) : ℝ) / ((3 * k + 2 : ℕ) : ℝ) := by
        rw [one_le_div h3k_pos]
        exact hlin.elim le_of_lt le_of_eq
      nlinarith
    have hstep2 :
        (2 / ((3 * k + 2 : ℕ) : ℝ)) * (((k + 1 - B : ℕ) : ℝ) * (4 * C)) ≤
          (2 / ((3 * k + 2 : ℕ) : ℝ)) *
            Real.log (((Real.exp 1).convergent (3 * k + 2)).den : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg _)).trans hlog_le
    exact hMC.trans (hstep1.trans hstep2)
  rcases eq_or_ne (limsup u atTop) ⊤ with htop | hne
  · exact htop
  · exfalso
    cases hval : limsup u atTop with
    | bot =>
      have h0 := hforall 0
      rw [hval] at h0
      exact not_le_of_gt (EReal.bot_lt_coe 0) h0
    | top => exact hne hval
    | coe r =>
      have hr := hforall (r + 1)
      rw [hval, EReal.coe_le_coe_iff] at hr
      linarith

end

end Papers.arxiv_1506_00144
