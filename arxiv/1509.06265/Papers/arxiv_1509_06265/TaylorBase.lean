module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarmen Keshishzadeh, Jan Friso Groote,
   "Exact Real Arithmetic with Perturbation Analysis and Proof of Correctness",
   arXiv:1509.06265v1, https://arxiv.org/abs/1509.06265. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1509_06265.Algebraic
public import Papers.arxiv_1509_06265.Defs
public import Papers.arxiv_1509_06265.UsefulFacts

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-Interval Taylor Approximations for Sine and Cosine

This module formalizes the Taylor remainder bounds and the base-interval (`-1 < m / n < 1`)
approximation theorems for `sin` (Theorem 7.1) and `cos` (Theorem 7.2).

## Main declarations

- `Papers.arxiv_1509_06265.abs_sin_sub_taylorSin_le`,
  `Papers.arxiv_1509_06265.abs_cos_sub_taylorCos_le`: Lagrange-style Taylor remainder bounds
  around `0` for `sin` and `cos`.
- `Papers.arxiv_1509_06265.relApprox_base_sin`, `Papers.arxiv_1509_06265.thm_base_sin`:
  Theorem 7.1 (`transcendental_func_taylor.tex:35-140`).
- `Papers.arxiv_1509_06265.relApprox_base_cos`, `Papers.arxiv_1509_06265.thm_base_cos`:
  Theorem 7.2 (`transcendental_func_taylor.tex:151-251`).

## Source correspondence

Corresponds to `arXiv:1509.06265v1`:
- `transcendental_func_taylor.tex:22-259` (Section 7.1, Theorem 7.1, Theorem 7.2)

## Formalization notes

None in this module. Natural-number precision hypotheses ensure output precisions lie in `ℕ` per
Definition 1.
-/

public section

namespace Papers.arxiv_1509_06265

/-! ### Taylor remainder bounds for `sin` and `cos` -/

private lemma abs_le_pow_div_factorial_of_hasDerivAt_pos {g g' : ℝ → ℝ} {n : ℕ}
    (hg0 : g 0 = 0) (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hbound : ∀ t : ℝ, |g' t| ≤ |t| ^ n / (n.factorial : ℝ)) {x : ℝ} (hx : 0 < x) :
    |g x| ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hpow_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ))
        (t ^ n / (n.factorial : ℝ)) t := by
    intro t
    have h1 := (hasDerivAt_pow (n + 1) t).div_const ((n + 1).factorial : ℝ)
    convert h1 using 1
    rw [Nat.factorial_succ]
    push_cast
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hnf]
  have h1_nonneg : 0 ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) - g x := by
    let h₁ : ℝ → ℝ := fun t ↦ t ^ (n + 1) / ((n + 1).factorial : ℝ) - g t
    have hd : ∀ t : ℝ, HasDerivAt h₁ (t ^ n / (n.factorial : ℝ) - g' t) t :=
      fun t ↦ (hpow_deriv t).sub (hderiv t)
    have hcont : ContinuousOn h₁ (Set.Icc 0 x) :=
      fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc0, _⟩, hc⟩ := exists_hasDerivAt_eq_slope h₁
      (fun t ↦ t ^ n / (n.factorial : ℝ) - g' t) hx hcont (fun t _ ↦ hd t)
    have hh0 : h₁ 0 = 0 := by simp [h₁, hg0]
    rw [hh0, sub_zero, sub_zero] at hc
    have hge : 0 ≤ c ^ n / (n.factorial : ℝ) - g' c := by
      have hb := hbound c
      rw [abs_of_pos hc0] at hb
      linarith [(abs_le.mp hb).2]
    have hslope : 0 ≤ h₁ x / x := hc ▸ hge
    exact (div_nonneg_iff.mp hslope).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have h2_nonneg : 0 ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) + g x := by
    let h₂ : ℝ → ℝ := fun t ↦ t ^ (n + 1) / ((n + 1).factorial : ℝ) + g t
    have hd : ∀ t : ℝ, HasDerivAt h₂ (t ^ n / (n.factorial : ℝ) + g' t) t :=
      fun t ↦ (hpow_deriv t).add (hderiv t)
    have hcont : ContinuousOn h₂ (Set.Icc 0 x) :=
      fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hc0, _⟩, hc⟩ := exists_hasDerivAt_eq_slope h₂
      (fun t ↦ t ^ n / (n.factorial : ℝ) + g' t) hx hcont (fun t _ ↦ hd t)
    have hh0 : h₂ 0 = 0 := by simp [h₂, hg0]
    rw [hh0, sub_zero, sub_zero] at hc
    have hge : 0 ≤ c ^ n / (n.factorial : ℝ) + g' c := by
      have hb := hbound c
      rw [abs_of_pos hc0] at hb
      linarith [(abs_le.mp hb).1]
    have hslope : 0 ≤ h₂ x / x := hc ▸ hge
    exact (div_nonneg_iff.mp hslope).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_le_pow_div_factorial_of_hasDerivAt {g g' : ℝ → ℝ} {n : ℕ}
    (hg0 : g 0 = 0) (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hbound : ∀ t : ℝ, |g' t| ≤ |t| ^ n / (n.factorial : ℝ)) (x : ℝ) :
    |g x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hneg_pos : 0 < -x := neg_pos.mpr hneg
    have hderiv_neg : ∀ t : ℝ, HasDerivAt (fun s ↦ g (-s)) (-g' (-t)) t := by
      intro t
      have hcomp := (hderiv (-t)).comp t (hasDerivAt_neg' t)
      simpa [Function.comp_def] using hcomp
    have hbound_neg : ∀ t : ℝ, |-g' (-t)| ≤ |t| ^ n / (n.factorial : ℝ) := by
      intro t
      rw [abs_neg]
      simpa [abs_neg] using hbound (-t)
    have h := abs_le_pow_div_factorial_of_hasDerivAt_pos (g := fun s ↦ g (-s))
      (by simpa using hg0) hderiv_neg hbound_neg hneg_pos
    simpa [abs_of_neg hneg] using h
  · simp [hg0]
  · simpa [abs_of_pos hpos] using
      abs_le_pow_div_factorial_of_hasDerivAt_pos hg0 hderiv hbound hpos

private lemma hasDerivAt_taylorSin (N : ℕ) (x : ℝ) :
    HasDerivAt (taylorSin 0 N) (taylorCos 0 N x) x := by
  have heq : taylorSin 0 N = fun t ↦
      ∑ i ∈ Finset.Icc 0 N, (-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * t ^ (2 * i + 1) := by
    ext t; exact taylorSin_def 0 N t
  rw [heq, taylorCos_def]
  have hterm : ∀ i ∈ Finset.Icc 0 N,
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * t ^ (2 * i + 1))
        ((-1 : ℝ) ^ i / ((2 * i).factorial : ℝ) * x ^ (2 * i)) x := by
    intro i _
    have hd := (hasDerivAt_pow (2 * i + 1) x).const_mul
      ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ))
    convert hd using 1
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * i).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_taylorCos_succ (N : ℕ) (x : ℝ) :
    HasDerivAt (taylorCos 0 (N + 1)) (-taylorSin 0 N x) x := by
  have heq : taylorCos 0 (N + 1) = fun t ↦
      1 + ∑ i ∈ Finset.Icc 0 N,
        (-1 : ℝ) ^ (i + 1) / ((2 * i + 2).factorial : ℝ) * t ^ (2 * i + 2) := by
    ext t
    rw [taylorCos_def]
    have hsplit : Finset.Icc 0 (N + 1) = insert 0 (Finset.Icc 1 (N + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have h1 : i - 1 + 1 = i := by omega
      have h2 : 2 * (i - 1) + 2 = 2 * i := by omega
      rw [h1, h2]
  rw [heq, taylorSin_def, ← Finset.sum_neg_distrib]
  have hterm : ∀ i ∈ Finset.Icc 0 N,
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ (i + 1) / ((2 * i + 2).factorial : ℝ) * t ^ (2 * i + 2))
        (-((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * x ^ (2 * i + 1))) x := by
    intro i _
    have hd := (hasDerivAt_pow (2 * i + 2) x).const_mul
      ((-1 : ℝ) ^ (i + 1) / ((2 * i + 2).factorial : ℝ))
    convert hd using 1
    rw [pow_succ, Nat.factorial_succ (2 * i + 1)]
    push_cast
    field_simp
    ring
  have hsum := (hasDerivAt_const x (1 : ℝ)).fun_add (HasDerivAt.fun_sum hterm)
  simpa using hsum

private lemma taylorSin_zero (N : ℕ) : taylorSin 0 N 0 = 0 := by
  rw [taylorSin_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [zero_pow (by omega), mul_zero]

private lemma taylorCos_zero (N : ℕ) : taylorCos 0 N 0 = 1 := by
  rw [taylorCos_def]
  have hmem : (0 : ℕ) ∈ Finset.Icc 0 N := by simp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow (by omega), mul_zero]
  · intro h; exact absurd hmem h

private lemma taylor_rem_sin_cos : ∀ N : ℕ,
    (∀ x : ℝ, |Real.cos x - taylorCos 0 N x| ≤ |x| ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ)) ∧
    (∀ x : ℝ, |Real.sin x - taylorSin 0 N x| ≤ |x| ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ))
  | 0 => by
    have hcos : ∀ x : ℝ, |Real.cos x - taylorCos 0 0 x| ≤ |x| ^ 1 / ((1 : ℕ).factorial : ℝ) := by
      intro x
      have htc : taylorCos 0 0 = fun _ ↦ (1 : ℝ) := by
        ext t; rw [taylorCos_def]; simp
      have hg0 : Real.cos 0 - taylorCos 0 0 0 = 0 := by simp [taylorCos_zero]
      have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cos s - taylorCos 0 0 s) (-Real.sin t) t := by
        intro t
        rw [htc]
        simpa using (Real.hasDerivAt_cos t).fun_sub (hasDerivAt_const t (1 : ℝ))
      have hb : ∀ t : ℝ, |-Real.sin t| ≤ |t| ^ 0 / ((0 : ℕ).factorial : ℝ) := by
        intro t
        simp [Real.abs_sin_le_one]
      exact abs_le_pow_div_factorial_of_hasDerivAt hg0 hd hb x
    refine ⟨hcos, fun x ↦ ?_⟩
    have hg0 : Real.sin 0 - taylorSin 0 0 0 = 0 := by simp [taylorSin_zero]
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin s - taylorSin 0 0 s)
        (Real.cos t - taylorCos 0 0 t) t :=
      fun t ↦ (Real.hasDerivAt_sin t).sub (hasDerivAt_taylorSin 0 t)
    exact abs_le_pow_div_factorial_of_hasDerivAt hg0 hd hcos x
  | N + 1 => by
    have ⟨_, hsin_prev⟩ := taylor_rem_sin_cos N
    have hcos : ∀ x : ℝ, |Real.cos x - taylorCos 0 (N + 1) x| ≤
        |x| ^ (2 * (N + 1) + 1) / ((2 * (N + 1) + 1).factorial : ℝ) := by
      intro x
      have hg0 : Real.cos 0 - taylorCos 0 (N + 1) 0 = 0 := by simp [taylorCos_zero]
      have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cos s - taylorCos 0 (N + 1) s)
          (-(Real.sin t - taylorSin 0 N t)) t := by
        intro t
        have := (Real.hasDerivAt_cos t).sub (hasDerivAt_taylorCos_succ N t)
        convert this using 1
        ring
      have hb : ∀ t : ℝ, |-(Real.sin t - taylorSin 0 N t)| ≤
          |t| ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) := by
        intro t
        rw [abs_neg]
        exact hsin_prev t
      simpa [show 2 * (N + 1) + 1 = 2 * N + 2 + 1 by omega] using
        abs_le_pow_div_factorial_of_hasDerivAt hg0 hd hb x
    refine ⟨hcos, fun x ↦ ?_⟩
    have hg0 : Real.sin 0 - taylorSin 0 (N + 1) 0 = 0 := by simp [taylorSin_zero]
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin s - taylorSin 0 (N + 1) s)
        (Real.cos t - taylorCos 0 (N + 1) t) t :=
      fun t ↦ (Real.hasDerivAt_sin t).sub (hasDerivAt_taylorSin (N + 1) t)
    simpa [show 2 * (N + 1) + 2 = 2 * (N + 1) + 1 + 1 by omega] using
      abs_le_pow_div_factorial_of_hasDerivAt hg0 hd hcos x

/-- Taylor remainder bound around `0` for `sin`:
`|sin(x) - taylorSin 0 N x| ≤ |x|^(2N + 2) / (2N + 2)!`. -/
theorem abs_sin_sub_taylorSin_le (N : ℕ) (x : ℝ) :
    |Real.sin x - taylorSin 0 N x| ≤ |x| ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) :=
  (taylor_rem_sin_cos N).2 x

/-- Taylor remainder bound around `0` for `cos`:
`|cos(x) - taylorCos 0 N x| ≤ |x|^(2N + 1) / (2N + 1)!`. -/
theorem abs_cos_sub_taylorCos_le (N : ℕ) (x : ℝ) :
    |Real.cos x - taylorCos 0 N x| ≤ |x| ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) :=
  (taylor_rem_sin_cos N).1 x

/-! ### Pairing identities for odd `N = 2k + 1` -/

private lemma taylorSin_pair (k : ℕ) (y : ℝ) :
    taylorSin 0 (2 * k + 1) y =
      ∑ i ∈ Finset.range (k + 1),
        (y ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
          (1 - y ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)))) := by
  induction k with
  | zero =>
    rw [taylorSin_def, Finset.sum_range_one]
    have h01 : Finset.Icc 0 1 = {0, 1} := by decide
    rw [h01, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [taylorSin_def, taylorSin_def]
    have hsplit : Finset.Icc 0 (2 * (k + 1) + 1) =
        insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 0 (2 * k + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hterm : (-1 : ℝ) ^ (2 * k + 2) / ((2 * (2 * k + 2) + 1).factorial : ℝ) *
          y ^ (2 * (2 * k + 2) + 1) +
        (-1 : ℝ) ^ (2 * k + 3) / ((2 * (2 * k + 3) + 1).factorial : ℝ) *
          y ^ (2 * (2 * k + 3) + 1) =
        y ^ (4 * (k + 1) + 1) / ((4 * (k + 1) + 1).factorial : ℝ) *
          (1 - y ^ 2 / (((4 * (k + 1) + 2 : ℕ) : ℝ) * ((4 * (k + 1) + 3 : ℕ) : ℝ))) := by
      have heven : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega]; simp [pow_mul]
      have hodd : (-1 : ℝ) ^ (2 * k + 3) = -1 := by
        rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]; simp [pow_succ, pow_mul]
      have hidx1 : 2 * (2 * k + 2) + 1 = 4 * (k + 1) + 1 := by omega
      have hidx2 : 2 * (2 * k + 3) + 1 = 4 * (k + 1) + 3 := by omega
      rw [heven, hodd, hidx1, hidx2]
      have hfac : ((4 * (k + 1) + 3).factorial : ℝ) =
          ((4 * (k + 1) + 3 : ℕ) : ℝ) * ((4 * (k + 1) + 2 : ℕ) : ℝ) *
            ((4 * (k + 1) + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (4 * (k + 1) + 2), Nat.factorial_succ (4 * (k + 1) + 1)]
        push_cast; ring
      have hpow : y ^ (4 * (k + 1) + 3) = y ^ (4 * (k + 1) + 1) * y ^ 2 := by rw [← pow_add]
      have hf : ((4 * (k + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((4 * (k + 1) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : ((4 * (k + 1) + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac, hpow]
      field_simp [hf, h2, h3]
      ring
    linarith

private lemma taylorCos_pair (k : ℕ) (y : ℝ) :
    taylorCos 0 (2 * k + 1) y =
      ∑ i ∈ Finset.range (k + 1),
        (y ^ (4 * i) / ((4 * i).factorial : ℝ) *
          (1 - y ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ)))) := by
  induction k with
  | zero =>
    rw [taylorCos_def, Finset.sum_range_one]
    have h01 : Finset.Icc 0 1 = {0, 1} := by decide
    rw [h01, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [taylorCos_def, taylorCos_def]
    have hsplit : Finset.Icc 0 (2 * (k + 1) + 1) =
        insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 0 (2 * k + 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hterm : (-1 : ℝ) ^ (2 * k + 2) / ((2 * (2 * k + 2)).factorial : ℝ) *
          y ^ (2 * (2 * k + 2)) +
        (-1 : ℝ) ^ (2 * k + 3) / ((2 * (2 * k + 3)).factorial : ℝ) *
          y ^ (2 * (2 * k + 3)) =
        y ^ (4 * (k + 1)) / ((4 * (k + 1)).factorial : ℝ) *
          (1 - y ^ 2 / (((4 * (k + 1) + 1 : ℕ) : ℝ) * ((4 * (k + 1) + 2 : ℕ) : ℝ))) := by
      have heven : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega]; simp [pow_mul]
      have hodd : (-1 : ℝ) ^ (2 * k + 3) = -1 := by
        rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]; simp [pow_succ, pow_mul]
      have hidx1 : 2 * (2 * k + 2) = 4 * (k + 1) := by omega
      have hidx2 : 2 * (2 * k + 3) = 4 * (k + 1) + 2 := by omega
      rw [heven, hodd, hidx1, hidx2]
      have hfac : ((4 * (k + 1) + 2).factorial : ℝ) =
          ((4 * (k + 1) + 2 : ℕ) : ℝ) * ((4 * (k + 1) + 1 : ℕ) : ℝ) *
            ((4 * (k + 1)).factorial : ℝ) := by
        rw [Nat.factorial_succ (4 * (k + 1) + 1), Nat.factorial_succ (4 * (k + 1))]
        push_cast; ring
      have hpow : y ^ (4 * (k + 1) + 2) = y ^ (4 * (k + 1)) * y ^ 2 := by rw [← pow_add]
      have hf : ((4 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      have h1 : ((4 * (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((4 * (k + 1) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac, hpow]
      field_simp [hf, h1, h2]
      ring
    linarith

private lemma real_le_pow_two_ceil_logb {r : ℝ} (hr : 1 ≤ r) :
    r ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 r) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.logb 2 r ≤ (Nat.ceil (Real.logb 2 r) : ℝ) := Nat.le_ceil _
  rw [Real.logb, div_le_iff₀ hlog2] at hle
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
  exact hexp

private lemma nat_ceil_logb_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.ceil (Real.logb 2 (a : ℝ)) ≤ Nat.ceil (Real.logb 2 (b : ℝ)) := by
  refine Nat.ceil_mono ?_
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hab)

/-! ### Base-interval Sine (Theorem 7.1) -/

/-- Real-valued base-interval sine approximation (Theorem 7.1). -/
theorem relApprox_base_sin {x q : ℝ} {p N : ℕ}
    (hx : RelApprox x q p) (hlo : -1 < q) (hhi : q < 1) (hN_odd : Odd N)
    (hN : (2 : ℝ) ^ p <
      (5 / 6 : ℝ) * (((2 * N + 2).factorial : ℝ) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N)))
    (hp : 2 * Nat.ceil (Real.logb 2 ((2 * N - 1 : ℕ) : ℝ)) + 3 ≤ p) :
    RelApprox (Real.sin x) (taylorSin 0 N q)
      (p - 2 * Nat.ceil (Real.logb 2 ((2 * N - 1 : ℕ) : ℝ)) - 3) := by
  obtain ⟨k, rfl⟩ := hN_odd
  -- Show `1 ≤ k`, i.e., `N = 2k + 1 ≥ 3`
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hp3 : 3 ≤ p := by omega
    have h2p : (8 : ℝ) ≤ (2 : ℝ) ^ p := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp3
    norm_num [Nat.factorial] at hN
    linarith
  set L := Nat.ceil (Real.logb 2 ((2 * (2 * k + 1) - 1 : ℕ) : ℝ))
  have h2N1_eq : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL_le1 : L ≤ 1 := by omega
    have hbound : ((4 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [← h2N1_eq]
      exact real_le_pow_two_ceil_logb (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * k + 1) - 1))
    have hpow : (2 : ℝ) ^ L ≤ 2 := by
      calc (2 : ℝ) ^ L ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hL_le1
        _ = 2 := pow_one 2
    have h5 : (5 : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 4 * k + 1)
    linarith
  have hq_ne : q ≠ 0 := hx.ne_zero
  have hq_abs_pos : 0 < |q| := abs_pos.mpr hq_ne
  have hq_abs_lt1 : |q| < 1 := abs_lt.mpr ⟨hlo, hhi⟩
  have hq_sq_lt1 : q ^ 2 < 1 := by nlinarith [abs_lt.mp hq_abs_lt1]
  have hpair_pos : ∀ i : ℕ, 0 < 1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)) := by
    intro i
    have hden : (6 : ℝ) ≤ ((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have : q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have htay_abs_ge : |q| * (1 - q ^ 2 / 6) ≤ |taylorSin 0 (2 * k + 1) q| := by
    rw [taylorSin_pair]
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
    · have hterm_neg : ∀ i ∈ Finset.range (k + 1),
          q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
            (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))) < 0 := by
        intro i _
        have hp_neg : q ^ (4 * i + 1) < 0 := Odd.pow_neg ⟨2 * i, by ring⟩ hq_neg
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hp_neg (by positivity)) (hpair_pos i)
      have hsum_neg : ∑ i ∈ Finset.range (k + 1),
          q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
            (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))) < 0 := by
        have hpos_neg : 0 < ∑ i ∈ Finset.range (k + 1),
            -(q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
              (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)))) :=
          Finset.sum_pos (fun i hi ↦ neg_pos.mpr (hterm_neg i hi))
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        rw [Finset.sum_neg_distrib] at hpos_neg
        linarith
      rw [abs_of_neg hsum_neg, abs_of_neg hq_neg, ← Finset.sum_neg_distrib]
      have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i ↦ -(q ^ (4 * i + 1) /
          ((4 * i + 1).factorial : ℝ) *
          (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)))))
        (fun i hi ↦ neg_nonneg.mpr (hterm_neg i hi).le) h0mem
      calc -q * (1 - q ^ 2 / 6)
          = -(q ^ (4 * 0 + 1) / ((4 * 0 + 1).factorial : ℝ) *
              (1 - q ^ 2 / (((4 * 0 + 2 : ℕ) : ℝ) * ((4 * 0 + 3 : ℕ) : ℝ)))) := by
            norm_num [Nat.factorial]
        _ ≤ _ := hle
    · have hterm_pos : ∀ i ∈ Finset.range (k + 1),
          0 < q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
            (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))) := by
        intro i _
        exact mul_pos (div_pos (pow_pos hq_pos _) (by positivity)) (hpair_pos i)
      have hsum_pos : 0 < ∑ i ∈ Finset.range (k + 1),
          q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
            (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))) :=
        Finset.sum_pos hterm_pos ⟨0, Finset.mem_range.mpr (by omega)⟩
      rw [abs_of_pos hsum_pos, abs_of_pos hq_pos]
      have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i ↦ q ^ (4 * i + 1) /
          ((4 * i + 1).factorial : ℝ) *
          (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))))
        (fun i hi ↦ (hterm_pos i hi).le) h0mem
      calc q * (1 - q ^ 2 / 6)
          = q ^ (4 * 0 + 1) / ((4 * 0 + 1).factorial : ℝ) *
              (1 - q ^ 2 / (((4 * 0 + 2 : ℕ) : ℝ) * ((4 * 0 + 3 : ℕ) : ℝ))) := by
            norm_num [Nat.factorial]
        _ ≤ _ := hle
  have htay_ne : taylorSin 0 (2 * k + 1) q ≠ 0 := by
    have hpos : 0 < |q| * (1 - q ^ 2 / 6) := mul_pos hq_abs_pos (by linarith)
    exact abs_pos.mp (lt_of_lt_of_le hpos htay_abs_ge)
  -- Apply triangle inequality with `p_out = p - 2 * L - 3`
  have hp_succ : p - 2 * L - 3 + 1 = p - 2 * L - 2 := by omega
  apply RelApprox.of_triangle (z := taylorSin 0 (2 * k + 1) x) htay_ne
  · -- Part 1: truncation error `|sin x - taylorSin 0 (2k+1) x| < |...| / 2^(p-2L-2)`
    rw [hp_succ]
    have hx_abs : |x| < 2 * |q| := by
      have htri : |x| ≤ |x - q| + |q| := by
        simpa [sub_add_cancel] using abs_add_le (x - q) q
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      have h2 : |q| / (2 : ℝ) ^ p ≤ |q| := div_le_self hq_abs_pos.le h1
      linarith [hx.abs_sub_lt]
    have hrem := abs_sin_sub_taylorSin_le (2 * k + 1) x
    have hx_pow : |x| ^ (2 * (2 * k + 1) + 2) ≤ (2 * |q|) ^ (2 * (2 * k + 1) + 2) :=
      pow_le_pow_left₀ (abs_nonneg x) hx_abs.le _
    have hq_pow_le : |q| ^ (2 * (2 * k + 1) + 2) ≤ |q| ^ 3 := by
      have hge3 : 3 ≤ 2 * (2 * k + 1) + 2 := by omega
      exact pow_le_pow_of_le_one (abs_nonneg q) hq_abs_lt1.le hge3
    have h2L_ge : ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L) := by
      have h1 : ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L :=
        real_le_pow_two_ceil_logb (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * k + 1) - 1))
      have h2 : ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rwa [← pow_mul, mul_comm L 2] at h2
    have hpow_split : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2 * L - 2) * (2 : ℝ) ^ (2 * L) * 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, ← pow_add, show p - 2 * L - 2 + 2 * L + 2 = p by omega]
    have hfac_pos : (0 : ℝ) < ((2 * (2 * k + 1) + 2).factorial : ℝ) := by positivity
    have h2N1_pos : (0 : ℝ) < ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * (2 * k + 1) - 1)
      positivity
    have hN_rew : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * (2 * k + 1)) <
        (5 / 6 : ℝ) * (((2 * (2 * k + 1) + 2).factorial : ℝ) *
          ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2) := by
      have h1 : (2 : ℝ) ^ p <
          ((5 / 6 : ℝ) * (((2 * (2 * k + 1) + 2).factorial : ℝ) *
            ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2)) / (2 : ℝ) ^ (2 * (2 * k + 1)) := by
        simpa [mul_div_assoc] using hN
      exact (lt_div_iff₀ (by positivity)).mp h1
    have hstep1 : (2 * |q|) ^ (2 * (2 * k + 1) + 2) / ((2 * (2 * k + 1) + 2).factorial : ℝ) <
        (|q| * (1 - q ^ 2 / 6)) / (2 : ℝ) ^ (p - 2 * L - 2) := by
      rw [div_lt_div_iff₀ hfac_pos (by positivity)]
      have hmul : (2 * |q|) ^ (2 * (2 * k + 1) + 2) =
          4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ (2 * (2 * k + 1) + 2) := by
        rw [mul_pow, pow_add (2 : ℝ) (2 * (2 * k + 1)) 2]
        ring
      rw [hmul]
      have h1 : 4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ (2 * (2 * k + 1) + 2) *
          (2 : ℝ) ^ (p - 2 * L - 2) ≤
          4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ 3 * (2 : ℝ) ^ (p - 2 * L - 2) := by
        have : 0 ≤ 4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2) := by positivity
        nlinarith
      have hq3_lt : |q| ^ 3 < |q| := by
        have : |q| ^ 2 < 1 := by nlinarith
        nlinarith
      have h56 : (5 / 6 : ℝ) < 1 - q ^ 2 / 6 := by linarith
      have hmain : 4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2) <
          (5 / 6 : ℝ) * ((2 * (2 * k + 1) + 2).factorial : ℝ) := by
        have hmul2L : (4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
            (2 : ℝ) ^ (2 * L) = (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * (2 * k + 1)) := by
          rw [hpow_split]; ring
        have hlt2 : (4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
            ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2 <
            (5 / 6 : ℝ) * ((2 * (2 * k + 1) + 2).factorial : ℝ) *
              ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2 := by
          calc (4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
                ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2
              ≤ (4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
                (2 : ℝ) ^ (2 * L) :=
                mul_le_mul_of_nonneg_left h2L_ge (by positivity)
            _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * (2 * k + 1)) := hmul2L
            _ < (5 / 6 : ℝ) * (((2 * (2 * k + 1) + 2).factorial : ℝ) *
                  ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2) := hN_rew
            _ = (5 / 6 : ℝ) * ((2 * (2 * k + 1) + 2).factorial : ℝ) *
                  ((2 * (2 * k + 1) - 1 : ℕ) : ℝ) ^ 2 := by ring
        exact lt_of_mul_lt_mul_right hlt2 h2N1_pos.le
      have h2 : 4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ 3 * (2 : ℝ) ^ (p - 2 * L - 2) <
          (|q| * (1 - q ^ 2 / 6)) * ((2 * (2 * k + 1) + 2).factorial : ℝ) := by
        have hA : 0 < 4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2) := by positivity
        calc 4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ 3 * (2 : ℝ) ^ (p - 2 * L - 2)
            = (4 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) * |q| ^ 3 := by ring
          _ < ((5 / 6 : ℝ) * ((2 * (2 * k + 1) + 2).factorial : ℝ)) * |q| :=
              mul_lt_mul'' hmain hq3_lt hA.le (by positivity)
          _ < ((1 - q ^ 2 / 6) * ((2 * (2 * k + 1) + 2).factorial : ℝ)) * |q| :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h56 hfac_pos) hq_abs_pos
          _ = (|q| * (1 - q ^ 2 / 6)) * ((2 * (2 * k + 1) + 2).factorial : ℝ) := by ring
      linarith
    calc |Real.sin x - taylorSin 0 (2 * k + 1) x|
        ≤ |x| ^ (2 * (2 * k + 1) + 2) / ((2 * (2 * k + 1) + 2).factorial : ℝ) := hrem
      _ ≤ (2 * |q|) ^ (2 * (2 * k + 1) + 2) / ((2 * (2 * k + 1) + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hx_pow hfac_pos.le
      _ < (|q| * (1 - q ^ 2 / 6)) / (2 : ℝ) ^ (p - 2 * L - 2) := hstep1
      _ ≤ |taylorSin 0 (2 * k + 1) q| / (2 : ℝ) ^ (p - 2 * L - 2) :=
          div_le_div_of_nonneg_right htay_abs_ge (by positivity)
  · -- Part 2: evaluation error `|taylorSin 0 (2k+1) x - taylorSin 0 (2k+1) q| < |...| / 2^(p-2L-2)`
    rw [hp_succ]
    have hx2 : RelApprox (x ^ 2) (q ^ 2) (p - 2) := by
      simpa [sq] using relApprox_mul (by omega : 2 ≤ p) hx hx
    have hterm_approx : ∀ i ∈ Finset.range (k + 1),
        RelApprox
          (x ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
            (1 - x ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))))
          (q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ) *
            (1 - q ^ 2 / (((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ))))
          (p - 2 * L - 2) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      set d : ℝ := ((4 * i + 2 : ℕ) : ℝ) * ((4 * i + 3 : ℕ) : ℝ)
      have hd6 : (6 : ℝ) ≤ d := by
        simp only [d]; push_cast; nlinarith
      have hd_pos : 0 < d := by linarith
      have hterm_q2 : RelApprox (-(x ^ 2 / d)) (-(q ^ 2 / d)) (p - 2) :=
        (hx2.div_const hd_pos.ne').neg
      have hdiff_prec : addDiffPrecision 1 (-(q ^ 2 / d)) ≤ ((1 : ℕ) : ℝ) := by
        have hq2d_pos : 0 < q ^ 2 / d := div_pos (sq_pos_of_ne_zero hq_ne) hd_pos
        have hq2d_lt : q ^ 2 / d < 1 / 6 := by
          rw [div_lt_div_iff₀ hd_pos (by norm_num)]
          nlinarith
        have hne1 : |(1 : ℝ)| ≠ |-(q ^ 2 / d)| := by
          rw [abs_one, abs_neg, abs_of_pos hq2d_pos]; linarith
        have hmax1 : 0 < max |(1 : ℝ)| |-(q ^ 2 / d)| := lt_max_of_lt_left (by norm_num)
        rw [addDiffPrecision_eq_logb_add_div_sub hmax1 hne1, abs_one, abs_neg,
          abs_of_pos hq2d_pos, abs_of_pos (by linarith : 0 < 1 - q ^ 2 / d)]
        have hrat : (1 + q ^ 2 / d) / (1 - q ^ 2 / d) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        rw [Nat.cast_one, Real.logb, div_le_iff₀ hlog2, one_mul]
        exact Real.log_le_log (div_pos (by linarith) (by linarith)) hrat
      have hbracket : RelApprox (1 - x ^ 2 / d) (1 - q ^ 2 / d) (p - 3) := by
        have h := relApprox_add_diff_sign (p := p - 2) (i := 1)
          (by rw [one_mul]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hq_ne) hd_pos))
          (by
            rw [abs_one, abs_neg, abs_of_pos (div_pos (sq_pos_of_ne_zero hq_ne) hd_pos)]
            have : q ^ 2 / d < 1 := by rw [div_lt_one hd_pos]; linarith
            linarith)
          (by omega) hdiff_prec (relApprox_self one_ne_zero (p - 2)) hterm_q2
        have hsub : p - 2 - 1 = p - 3 := by omega
        simpa [sub_eq_add_neg, hsub] using h
      have hpow_le : Nat.ceil (Real.logb 2 ((4 * i + 1 : ℕ) : ℝ)) ≤ L := by
        rw [show L = Nat.ceil (Real.logb 2 ((4 * k + 1 : ℕ) : ℝ)) by rw [← h2N1_eq]]
        exact nat_ceil_logb_mono (by omega) (by omega)
      have hpow_x : RelApprox (x ^ (4 * i + 1)) (q ^ (4 * i + 1)) (p - 2 * L) :=
        (relApprox_pow (by omega : 1 ≤ 4 * i + 1) (by omega) hx).mono (by omega)
      have hpow_div : RelApprox (x ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ))
          (q ^ (4 * i + 1) / ((4 * i + 1).factorial : ℝ)) (p - 2 * L) :=
        hpow_x.div_const (by positivity)
      have hbr_weak : RelApprox (1 - x ^ 2 / d) (1 - q ^ 2 / d) (p - 2 * L) :=
        hbracket.mono (by omega)
      exact relApprox_mul (by omega : 2 ≤ p - 2 * L) hpow_div hbr_weak
    rw [taylorSin_pair, taylorSin_pair]
    have hne_range : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
    · exact (relApprox_finset_sum_of_neg hne_range (fun i _ ↦ by
        have hp_neg : q ^ (4 * i + 1) < 0 := Odd.pow_neg ⟨2 * i, by ring⟩ hq_neg
        exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hp_neg (by positivity))
          (hpair_pos i)) hterm_approx).abs_sub_lt
    · exact (relApprox_finset_sum_of_pos hne_range (fun i _ ↦
        mul_pos (div_pos (pow_pos hq_pos _) (by positivity)) (hpair_pos i)) hterm_approx).abs_sub_lt

/-- Theorem 7.1: base-interval Taylor approximation of `sin(x)` for `-1 < m / n < 1`
and odd `N` with `(5/6) * ((2N + 2)! * (2N - 1)^2 / 2^(2N)) > 2^p`. -/
theorem thm_base_sin {x : ℝ} {m n : ℤ} {p N : ℕ}
    (hx : Represents x m n p)
    (hlo : -1 < (m : ℝ) / n) (hhi : (m : ℝ) / n < 1)
    (hN_odd : Odd N)
    (hN : (2 : ℝ) ^ p <
      (5 / 6 : ℝ) * (((2 * N + 2).factorial : ℝ) * ((2 * N - 1 : ℕ) : ℝ) ^ 2 /
        (2 : ℝ) ^ (2 * N)))
    (hp : 2 * Nat.ceil (Real.logb 2 ((2 * N - 1 : ℕ) : ℝ)) + 3 ≤ p) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = taylorSin 0 N ((m : ℝ) / n) ∧
      Represents (Real.sin x) m' n'
        (p - 2 * Nat.ceil (Real.logb 2 ((2 * N - 1 : ℕ) : ℝ)) - 3) := by
  have hrel := relApprox_base_sin hx.relApprox hlo hhi hN_odd hN hp
  let r : ℚ := taylorSinRat 0 N ((m : ℚ) / n)
  have hr : (r : ℝ) = taylorSin 0 N ((m : ℝ) / n) := by
    simp [r]
  rw [← hr] at hrel
  obtain ⟨m', n', hdiv, hrep⟩ := hrel.exists_represents_of_rat
  exact ⟨m', n', by rw [hdiv, hr], hrep⟩

/-! ### Base-interval Cosine (Theorem 7.2) -/

/-- Real-valued base-interval cosine approximation (Theorem 7.2). -/
theorem relApprox_base_cos {x q : ℝ} {p N : ℕ}
    (hx : RelApprox x q p) (hlo : -1 < q) (hhi : q < 1) (hN_odd : Odd N)
    (hN : (2 : ℝ) ^ p <
      (((2 * N + 1).factorial : ℝ) * ((2 * N - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N)))
    (hp : 2 * Nat.ceil (Real.logb 2 ((2 * N - 2 : ℕ) : ℝ)) + 3 ≤ p) :
    RelApprox (Real.cos x) (taylorCos 0 N q)
      (p - 2 * Nat.ceil (Real.logb 2 ((2 * N - 2 : ℕ) : ℝ)) - 3) := by
  obtain ⟨k, rfl⟩ := hN_odd
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hpow : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    norm_num [Nat.factorial] at hN
    linarith
  set L := Nat.ceil (Real.logb 2 ((2 * (2 * k + 1) - 2 : ℕ) : ℝ))
  have h2N2_eq : 2 * (2 * k + 1) - 2 = 4 * k := by omega
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL_le1 : L ≤ 1 := by omega
    have hbound : ((4 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
      rw [← h2N2_eq]
      exact real_le_pow_two_ceil_logb (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * k + 1) - 2))
    have hpow : (2 : ℝ) ^ L ≤ 2 := by
      calc (2 : ℝ) ^ L ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hL_le1
        _ = 2 := pow_one 2
    have h4 : (4 : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 4 * k)
    linarith
  have hq_ne : q ≠ 0 := hx.ne_zero
  have hq_abs_lt1 : |q| < 1 := abs_lt.mpr ⟨hlo, hhi⟩
  have hq_sq_lt1 : q ^ 2 < 1 := by nlinarith [abs_lt.mp hq_abs_lt1]
  have hpair_pos : ∀ i : ℕ, 0 < 1 - q ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ)) := by
    intro i
    have hden : (2 : ℝ) ≤ ((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have : q ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hq_pow4_pos : ∀ i : ℕ, 0 < q ^ (4 * i) := by
    intro i
    have : q ^ (4 * i) = (q ^ 2) ^ (2 * i) := by rw [← pow_mul]; ring_nf
    rw [this]
    have : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
    positivity
  have htay_pos : 1 - q ^ 2 / 2 ≤ taylorCos 0 (2 * k + 1) q := by
    rw [taylorCos_pair]
    have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i ↦ q ^ (4 * i) / ((4 * i).factorial : ℝ) *
        (1 - q ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ))))
      (fun i _ ↦ (mul_pos (div_pos (hq_pow4_pos i) (by positivity)) (hpair_pos i)).le) h0mem
    simpa [Nat.factorial] using hle
  have htay_gt : 0 < taylorCos 0 (2 * k + 1) q := by linarith
  have hp_succ : p - 2 * L - 3 + 1 = p - 2 * L - 2 := by omega
  apply RelApprox.of_triangle (z := taylorCos 0 (2 * k + 1) x) htay_gt.ne'
  · -- Part 1: truncation error `|cos x - taylorCos 0 (2k+1) x| < |...| / 2^(p-2L-2)`
    rw [hp_succ, abs_of_pos htay_gt]
    have hx_abs : |x| < 2 * |q| := by
      have htri : |x| ≤ |x - q| + |q| := by
        simpa [sub_add_cancel] using abs_add_le (x - q) q
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      have h2 : |q| / (2 : ℝ) ^ p ≤ |q| := div_le_self (abs_nonneg q) h1
      linarith [hx.abs_sub_lt]
    have hrem := abs_cos_sub_taylorCos_le (2 * k + 1) x
    have hx_pow : |x| ^ (2 * (2 * k + 1) + 1) ≤ (2 * |q|) ^ (2 * (2 * k + 1) + 1) :=
      pow_le_pow_left₀ (abs_nonneg x) hx_abs.le _
    have hq_pow_le : |q| ^ (2 * (2 * k + 1) + 1) ≤ q ^ 2 := by
      have hge2 : 2 ≤ 2 * (2 * k + 1) + 1 := by omega
      have h := pow_le_pow_of_le_one (abs_nonneg q) hq_abs_lt1.le hge2
      simpa [sq_abs] using h
    have h2L_ge : ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L) := by
      have h1 : ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L :=
        real_le_pow_two_ceil_logb (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * k + 1) - 2))
      have h2 : ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rwa [← pow_mul, mul_comm L 2] at h2
    have hpow_split : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2 * L - 2) * (2 : ℝ) ^ (2 * L) * 4 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_add, ← pow_add, show p - 2 * L - 2 + 2 * L + 2 = p by omega]
    have hfac_pos : (0 : ℝ) < ((2 * (2 * k + 1) + 1).factorial : ℝ) := by positivity
    have h2N2_pos : (0 : ℝ) < ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * (2 * k + 1) - 2)
      positivity
    have hN_rew : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * (2 * k + 1)) <
        ((2 * (2 * k + 1) + 1).factorial : ℝ) * ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp hN
    have hstep1 : (2 * |q|) ^ (2 * (2 * k + 1) + 1) / ((2 * (2 * k + 1) + 1).factorial : ℝ) <
        (1 - q ^ 2 / 2) / (2 : ℝ) ^ (p - 2 * L - 2) := by
      rw [div_lt_div_iff₀ hfac_pos (by positivity)]
      have hmul : (2 * |q|) ^ (2 * (2 * k + 1) + 1) =
          2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ (2 * (2 * k + 1) + 1) := by
        rw [mul_pow, pow_succ]
        ring
      rw [hmul]
      have hmain : 2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2) <
          (1 / 2 : ℝ) * ((2 * (2 * k + 1) + 1).factorial : ℝ) := by
        have hmul2L : (2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
            (2 : ℝ) ^ (2 * L) = (1 / 2 : ℝ) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * (2 * k + 1))) := by
          rw [hpow_split]; ring
        have hlt2 : (2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
            ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 <
            (1 / 2 : ℝ) * ((2 * (2 * k + 1) + 1).factorial : ℝ) *
              ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 := by
          calc (2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
                ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2
              ≤ (2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2)) *
                (2 : ℝ) ^ (2 * L) :=
                mul_le_mul_of_nonneg_left h2L_ge (by positivity)
            _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * (2 * k + 1))) := hmul2L
            _ < (1 / 2 : ℝ) * (((2 * (2 * k + 1) + 1).factorial : ℝ) *
                  ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2) := by linarith
            _ = (1 / 2 : ℝ) * ((2 * (2 * k + 1) + 1).factorial : ℝ) *
                  ((2 * (2 * k + 1) - 2 : ℕ) : ℝ) ^ 2 := by ring
        exact lt_of_mul_lt_mul_right hlt2 h2N2_pos.le
      have h1 : 2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * |q| ^ (2 * (2 * k + 1) + 1) *
          (2 : ℝ) ^ (p - 2 * L - 2) ≤
          2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * q ^ 2 * (2 : ℝ) ^ (p - 2 * L - 2) := by
        have : 0 ≤ 2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2) := by positivity
        nlinarith
      have hhalf : (1 / 2 : ℝ) < 1 - q ^ 2 / 2 := by linarith
      have hA : 0 < 2 * (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (p - 2 * L - 2) := by positivity
      have hB : 0 < (1 / 2 : ℝ) * ((2 * (2 * k + 1) + 1).factorial : ℝ) := by positivity
      nlinarith
    calc |Real.cos x - taylorCos 0 (2 * k + 1) x|
        ≤ |x| ^ (2 * (2 * k + 1) + 1) / ((2 * (2 * k + 1) + 1).factorial : ℝ) := hrem
      _ ≤ (2 * |q|) ^ (2 * (2 * k + 1) + 1) / ((2 * (2 * k + 1) + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right hx_pow hfac_pos.le
      _ < (1 - q ^ 2 / 2) / (2 : ℝ) ^ (p - 2 * L - 2) := hstep1
      _ ≤ taylorCos 0 (2 * k + 1) q / (2 : ℝ) ^ (p - 2 * L - 2) :=
          div_le_div_of_nonneg_right htay_pos (by positivity)
  · -- Part 2: evaluation error `|taylorCos 0 (2k+1) x - taylorCos 0 (2k+1) q| < |...| / 2^(p-2L-2)`
    rw [hp_succ]
    have hx2 : RelApprox (x ^ 2) (q ^ 2) (p - 2) := by
      simpa [sq] using relApprox_mul (by omega : 2 ≤ p) hx hx
    have hterm_approx : ∀ i ∈ Finset.range (k + 1),
        RelApprox
          (x ^ (4 * i) / ((4 * i).factorial : ℝ) *
            (1 - x ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ))))
          (q ^ (4 * i) / ((4 * i).factorial : ℝ) *
            (1 - q ^ 2 / (((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ))))
          (p - 2 * L - 2) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      set d : ℝ := ((4 * i + 1 : ℕ) : ℝ) * ((4 * i + 2 : ℕ) : ℝ)
      have hd2 : (2 : ℝ) ≤ d := by
        simp only [d]; push_cast; nlinarith
      have hd_pos : 0 < d := by linarith
      have hterm_q2 : RelApprox (-(x ^ 2 / d)) (-(q ^ 2 / d)) (p - 2) :=
        (hx2.div_const hd_pos.ne').neg
      have hdiff_prec : addDiffPrecision 1 (-(q ^ 2 / d)) ≤ ((2 : ℕ) : ℝ) := by
        have hq2d_pos : 0 < q ^ 2 / d := div_pos (sq_pos_of_ne_zero hq_ne) hd_pos
        have hq2d_lt : q ^ 2 / d < 1 / 2 := by
          rw [div_lt_div_iff₀ hd_pos (by norm_num)]
          nlinarith
        have hne1 : |(1 : ℝ)| ≠ |-(q ^ 2 / d)| := by
          rw [abs_one, abs_neg, abs_of_pos hq2d_pos]; linarith
        have hmax1 : 0 < max |(1 : ℝ)| |-(q ^ 2 / d)| := lt_max_of_lt_left (by norm_num)
        rw [addDiffPrecision_eq_logb_add_div_sub hmax1 hne1, abs_one, abs_neg,
          abs_of_pos hq2d_pos, abs_of_pos (by linarith : 0 < 1 - q ^ 2 / d)]
        have hrat : (1 + q ^ 2 / d) / (1 - q ^ 2 / d) ≤ 4 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        rw [Nat.cast_ofNat, Real.logb, div_le_iff₀ hlog2]
        have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]
          norm_num
        rw [h4]
        exact Real.log_le_log (div_pos (by linarith) (by linarith)) hrat
      have hbracket : RelApprox (1 - x ^ 2 / d) (1 - q ^ 2 / d) (p - 4) := by
        have h := relApprox_add_diff_sign (p := p - 2) (i := 2)
          (by rw [one_mul]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hq_ne) hd_pos))
          (by
            rw [abs_one, abs_neg, abs_of_pos (div_pos (sq_pos_of_ne_zero hq_ne) hd_pos)]
            have : q ^ 2 / d < 1 := by rw [div_lt_one hd_pos]; linarith
            linarith)
          (by omega) hdiff_prec (relApprox_self one_ne_zero (p - 2)) hterm_q2
        have hsub : p - 2 - 2 = p - 4 := by omega
        simpa [sub_eq_add_neg, hsub] using h
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simpa [d, Nat.factorial] using hbracket.mono (by omega : p - 2 * L - 2 ≤ p - 4)
      · have hpow_le : Nat.ceil (Real.logb 2 ((4 * i : ℕ) : ℝ)) ≤ L := by
          rw [show L = Nat.ceil (Real.logb 2 ((4 * k : ℕ) : ℝ)) by rw [← h2N2_eq]]
          exact nat_ceil_logb_mono (by omega) (by omega)
        have hpow_x : RelApprox (x ^ (4 * i)) (q ^ (4 * i)) (p - 2 * L) :=
          (relApprox_pow (by omega : 1 ≤ 4 * i) (by omega) hx).mono (by omega)
        have hpow_div : RelApprox (x ^ (4 * i) / ((4 * i).factorial : ℝ))
            (q ^ (4 * i) / ((4 * i).factorial : ℝ)) (p - 2 * L) :=
          hpow_x.div_const (by positivity)
        have hbr_weak : RelApprox (1 - x ^ 2 / d) (1 - q ^ 2 / d) (p - 2 * L) :=
          hbracket.mono (by omega)
        exact relApprox_mul (by omega : 2 ≤ p - 2 * L) hpow_div hbr_weak
    rw [taylorCos_pair, taylorCos_pair]
    have hne_range : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact (relApprox_finset_sum_of_pos hne_range
      (fun i _ ↦ mul_pos (div_pos (hq_pow4_pos i) (by positivity)) (hpair_pos i))
      hterm_approx).abs_sub_lt

/-- Theorem 7.2: base-interval Taylor approximation of `cos(x)` for `-1 < m / n < 1`
and odd `N` with `((2N + 1)! * (2N - 2)^2 / 2^(2N)) > 2^p`. -/
theorem thm_base_cos {x : ℝ} {m n : ℤ} {p N : ℕ}
    (hx : Represents x m n p)
    (hlo : -1 < (m : ℝ) / n) (hhi : (m : ℝ) / n < 1)
    (hN_odd : Odd N)
    (hN : (2 : ℝ) ^ p <
      (((2 * N + 1).factorial : ℝ) * ((2 * N - 2 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * N)))
    (hp : 2 * Nat.ceil (Real.logb 2 ((2 * N - 2 : ℕ) : ℝ)) + 3 ≤ p) :
    ∃ m' n' : ℤ,
      (m' : ℝ) / n' = taylorCos 0 N ((m : ℝ) / n) ∧
      Represents (Real.cos x) m' n'
        (p - 2 * Nat.ceil (Real.logb 2 ((2 * N - 2 : ℕ) : ℝ)) - 3) := by
  have hrel := relApprox_base_cos hx.relApprox hlo hhi hN_odd hN hp
  let r : ℚ := taylorCosRat 0 N ((m : ℚ) / n)
  have hr : (r : ℝ) = taylorCos 0 N ((m : ℝ) / n) := by
    simp [r]
  rw [← hr] at hrel
  obtain ⟨m', n', hdiv, hrep⟩ := hrel.exists_represents_of_rat
  exact ⟨m', n', by rw [hdiv, hr], hrep⟩

end Papers.arxiv_1509_06265
