module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Vijay Gupta, "Approximation
   by Complex Baskakov-Szasz-Durrmeyer Operators in Compact Disks", arXiv:1506.07010v1,
   https://arxiv.org/abs/1506.07010, DOI: https://doi.org/10.4208/ata.2015.v31.n2.9. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_07010.DiskNorm
public import Papers.arxiv_1506_07010.Moments
public import Papers.arxiv_1506_07010.UpperBounds

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quantitative Voronovskaja Theorem for Complex Baskakov–Szász–Durrmeyer Operators

This module formalizes the quantitative Voronovskaja asymptotic estimate for the complex
Baskakov–Szász–Durrmeyer operator $L_n^*(f)$ on compact disks $\overline{\mathbb{D}}_r$ from
Sorin G. Gal and Vijay Gupta, *"Approximation by Complex Baskakov-Szász-Durrmeyer Operators in
Compact Disks"* (`arXiv:1506.07010v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_07010.voronovskajaBConst`: the polynomial growth factor $B_{k,r}$.
- `Papers.arxiv_1506_07010.voronovskajaConst`: the quantitative Voronovskaja constant
  $C_{r,A,M}(f)$ (depending on $r$, $A$, and $M$).
- `Papers.arxiv_1506_07010.summable_voronovskajaSeries`,
  `Papers.arxiv_1506_07010.voronovskajaConst_pos`: convergence and positivity of the constant.
- `Papers.arxiv_1506_07010.diskNorm_voronovskajaErrorPoly_le`: closed-disk supremum estimate
  $\|E_{n,k}\|_r \le \frac{(k-1)(r+1)^k}{n^2} B_{k,r}$ for $2 \le k \le n + 1$.
- `Papers.arxiv_1506_07010.iteratedDeriv_two_eq_tsum_taylorCoeff`: power-series expansion of
  the second derivative $f''(z)$ on $\mathbb{D}_R$.
- `Papers.arxiv_1506_07010.voronovskaja_bound_of_four_le`,
  `Papers.arxiv_1506_07010.diskNorm_voronovskaja_le`,
  `Papers.arxiv_1506_07010.theorem_2`: the quantitative $O(n^{-2})$ Voronovskaja estimate
  (Theorem 2).

## Source correspondence

- Section 3, Theorem 2: all declarations in this module.
-/

public section

namespace Papers.arxiv_1506_07010

open Complex Filter Metric Polynomial Set Topology

/-! ### Voronovskaja Constants, Summability, and Positivity -/

/-- The polynomial growth factor
$B_{k,r} = (k-1)^2(k-2)r^2 + 2(k-1)(k-2)(2k-3)(r+1) + (r+1)(r+2)(k+1)!$
appearing in the Voronovskaja error estimate. -/
noncomputable def voronovskajaBConst (k : ℕ) (r : ℝ) : ℝ :=
  (((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) * r ^ 2 +
    ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) * (r + 1) +
    (r + 1) * (r + 2) * ((k + 1).factorial : ℝ)

/-- Unfolding lemma for `voronovskajaBConst`. -/
theorem voronovskajaBConst_def (k : ℕ) (r : ℝ) :
    voronovskajaBConst k r =
      (((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) * r ^ 2 +
        ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) * (r + 1) +
        (r + 1) * (r + 2) * ((k + 1).factorial : ℝ) := by
  rfl

/-- The quantitative Voronovskaja constant
$M \sum_{k=2}^\infty \frac{k-1}{k!} [A(r+1)]^k B_{k,r}
+ \frac{4M(r+2)}{r \ln^2(1/(Ar))} \left(\frac{1}{(1-Ar)^2} + \frac{4}{1-Ar}\right)$. -/
noncomputable def voronovskajaConst (r A M : ℝ) : ℝ :=
  M * (∑' k : ℕ, if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
      voronovskajaBConst k r) else 0) +
    4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
      (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r))

/-- Unfolding lemma for `voronovskajaConst`. -/
theorem voronovskajaConst_def (r A M : ℝ) :
    voronovskajaConst r A M =
      M * (∑' k : ℕ, if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
          voronovskajaBConst k r) else 0) +
        4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
          (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r)) := by
  rfl

private lemma voronovskajaBConst_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ voronovskajaBConst k r := by
  rw [voronovskajaBConst_def]
  positivity

private lemma voronovskajaBConst_pos {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 < voronovskajaBConst k r := by
  rw [voronovskajaBConst_def]
  have h1 : 0 ≤ (((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) * r ^ 2 := by positivity
  have h2 : 0 ≤ ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) * (r + 1) := by positivity
  have h3 : 0 < (r + 1) * (r + 2) * ((k + 1).factorial : ℝ) := by
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    positivity
  linarith

private lemma voronovskajaBConst_mono {r : ℝ} (hr : 0 ≤ r) {j k : ℕ} (hjk : j ≤ k) :
    voronovskajaBConst j r ≤ voronovskajaBConst k r := by
  have hstep : ∀ m : ℕ, voronovskajaBConst m r ≤ voronovskajaBConst (m + 1) r := fun m ↦ by
    rw [voronovskajaBConst_def, voronovskajaBConst_def]
    have hm1 : m - 1 ≤ m + 1 - 1 := by omega
    have hm2 : m - 2 ≤ m + 1 - 2 := by omega
    have hm3 : 2 * m - 3 ≤ 2 * (m + 1) - 3 := by omega
    have hfac : (m + 1).factorial ≤ (m + 2).factorial := Nat.factorial_le (by omega)
    have h1 : ((m - 1) ^ 2 * (m - 2) : ℕ) ≤ (m + 1 - 1) ^ 2 * (m + 1 - 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm1 2) hm2
    have h2 : 2 * (m - 1) * (m - 2) * (2 * m - 3) ≤
        2 * (m + 1 - 1) * (m + 1 - 2) * (2 * (m + 1) - 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm1) hm2) hm3
    gcongr
  exact monotone_nat_of_le_succ hstep hjk

/-- Summability of the power-series part defining `voronovskajaConst` when
$0 \le r$, $0 \le A$, and $A(r + 1) < 1$. -/
theorem summable_voronovskajaSeries {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hAr1 : A * (r + 1) < 1) :
    Summable (fun k : ℕ ↦
      if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
        voronovskajaBConst k r) else 0) := by
  set u : ℝ := A * (r + 1)
  have hu0 : 0 ≤ u := by positivity
  have hu_norm : ‖u‖ < 1 := by rwa [Real.norm_of_nonneg hu0]
  set C : ℝ := r ^ 2 + 4 * (r + 1) + 2 * (r + 1) * (r + 2)
  have hmaj : Summable (fun k : ℕ ↦ C * ((k : ℝ) ^ 4 * u ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 4 hu_norm).mul_left C
  refine hmaj.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · split_ifs with hk
    · have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hB := voronovskajaBConst_nonneg hr k
      positivity
    · exact le_rfl
  · split_ifs with hk
    · have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hkf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
      have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by linarith
      have hk_inv : 1 / (k.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hkf1 hkf_pos.le
      have hk1_le : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have ht1_nat : (k - 1) ^ 2 * (k - 2) ≤ k ^ 3 := by
        have h1 : k - 1 ≤ k := Nat.sub_le k 1
        have h2 : k - 2 ≤ k := Nat.sub_le k 2
        calc (k - 1) ^ 2 * (k - 2)
          _ ≤ k ^ 2 * k := Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
          _ = k ^ 3 := by ring
      have ht2_nat : 2 * (k - 1) * (k - 2) * (2 * k - 3) ≤ 4 * k ^ 3 := by
        have h1 : k - 1 ≤ k := Nat.sub_le k 1
        have h2 : k - 2 ≤ k := Nat.sub_le k 2
        have h3 : 2 * k - 3 ≤ 2 * k := Nat.sub_le (2 * k) 3
        calc 2 * (k - 1) * (k - 2) * (2 * k - 3)
          _ ≤ 2 * k * k * (2 * k) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2) h3
          _ = 4 * k ^ 3 := by ring
      have ht1 : ((k : ℝ) - 1) / (k.factorial : ℝ) *
          ((((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) * r ^ 2) ≤ r ^ 2 * (k : ℝ) ^ 4 := by
        have hnat1 : (((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
          exact_mod_cast ht1_nat
        calc ((k : ℝ) - 1) / (k.factorial : ℝ) *
              ((((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) * r ^ 2)
          _ = (1 / (k.factorial : ℝ)) *
                ((((k : ℝ) - 1) * (((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ)) * r ^ 2) := by ring
          _ ≤ 1 * (((k : ℝ) * (k : ℝ) ^ 3) * r ^ 2) := by
              have hmul : ((k : ℝ) - 1) * (((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) ≤
                  (k : ℝ) * (k : ℝ) ^ 3 :=
                mul_le_mul hk1_le hnat1 (Nat.cast_nonneg _) (by positivity)
              gcongr
          _ = r ^ 2 * (k : ℝ) ^ 4 := by ring
      have ht2 : ((k : ℝ) - 1) / (k.factorial : ℝ) *
          (((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) * (r + 1)) ≤
            4 * (r + 1) * (k : ℝ) ^ 4 := by
        have hnat2 : (((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ)) ≤ 4 * (k : ℝ) ^ 3 := by
          exact_mod_cast ht2_nat
        calc ((k : ℝ) - 1) / (k.factorial : ℝ) *
              (((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) * (r + 1))
          _ = (1 / (k.factorial : ℝ)) *
                ((((k : ℝ) - 1) *
                  ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ)) * (r + 1)) := by ring
          _ ≤ 1 * (((k : ℝ) * (4 * (k : ℝ) ^ 3)) * (r + 1)) := by
              have hmul : ((k : ℝ) - 1) * ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) ≤
                  (k : ℝ) * (4 * (k : ℝ) ^ 3) :=
                mul_le_mul hk1_le hnat2 (Nat.cast_nonneg _) (by positivity)
              gcongr
          _ = 4 * (r + 1) * (k : ℝ) ^ 4 := by ring
      have ht3 : ((k : ℝ) - 1) / (k.factorial : ℝ) *
          ((r + 1) * (r + 2) * ((k + 1).factorial : ℝ)) ≤
            2 * (r + 1) * (r + 2) * (k : ℝ) ^ 4 := by
        have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        have hk_2k : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
        have heq : ((k : ℝ) - 1) / (k.factorial : ℝ) *
            ((r + 1) * (r + 2) * ((k + 1).factorial : ℝ)) =
            (r + 1) * (r + 2) * (((k : ℝ) - 1) * ((k : ℝ) + 1)) := by
          rw [hfac_succ]; field_simp [hkf_pos.ne']
        rw [heq]
        have hprod : ((k : ℝ) - 1) * ((k : ℝ) + 1) ≤ (k : ℝ) * (2 * (k : ℝ)) :=
          mul_le_mul hk1_le hk_2k (by positivity) (by positivity)
        have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hprod4 : ((k : ℝ) - 1) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 4 :=
          hprod.trans (by nlinarith)
        calc (r + 1) * (r + 2) * (((k : ℝ) - 1) * ((k : ℝ) + 1))
          _ ≤ (r + 1) * (r + 2) * (2 * (k : ℝ) ^ 4) := by gcongr
          _ = 2 * (r + 1) * (r + 2) * (k : ℝ) ^ 4 := by ring
      have hB_le : ((k : ℝ) - 1) / (k.factorial : ℝ) * voronovskajaBConst k r ≤
          C * (k : ℝ) ^ 4 := by
        rw [voronovskajaBConst_def, mul_add, mul_add]
        dsimp only [C]
        linarith
      calc ((k : ℝ) - 1) / (k.factorial : ℝ) * u ^ k * voronovskajaBConst k r
        _ = (((k : ℝ) - 1) / (k.factorial : ℝ) * voronovskajaBConst k r) * u ^ k := by ring
        _ ≤ (C * (k : ℝ) ^ 4) * u ^ k := by gcongr
        _ = C * ((k : ℝ) ^ 4 * u ^ k) := by ring
    · positivity

/-- Strict positivity of `voronovskajaConst r A M` when `0 < M`, `1 ≤ r`, `0 < A`,
and `A * (r + 1) < 1`. -/
theorem voronovskajaConst_pos {r A M : ℝ} (hM : 0 < M) (hr : 1 ≤ r) (hA : 0 < A)
    (hAr1 : A * (r + 1) < 1) : 0 < voronovskajaConst r A M := by
  have hr0 : 0 ≤ r := by linarith
  have hsum := summable_voronovskajaSeries hr0 hA.le hAr1
  have hsum_pos : 0 < ∑' k : ℕ, if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) *
      (A * (r + 1)) ^ k * voronovskajaBConst k r) else 0 := by
    refine hsum.tsum_pos (fun k ↦ ?_) 2 ?_
    · split_ifs with hk
      · have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hB := voronovskajaBConst_nonneg hr0 k
        positivity
      · exact le_rfl
    · simp only [Std.le_refl, ↓reduceIte, Nat.cast_ofNat]
      have hB2 := voronovskajaBConst_pos hr0 2
      have hAr1_pos : 0 < A * (r + 1) := by positivity
      positivity
  have h1Ar : 0 < 1 - A * r := by nlinarith
  have htail_nn : 0 ≤ 4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
      (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r)) := by
    positivity
  rw [voronovskajaConst_def]
  have hfirst_pos : 0 < M * ∑' k : ℕ, if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) *
      (A * (r + 1)) ^ k * voronovskajaBConst k r) else 0 := mul_pos hM hsum_pos
  linarith

/-! ### Closed-Disk Bound for the Voronovskaja Remainder Polynomial $E_{n,k}$ -/

private lemma nat_mul_factorial_add_le_succ_factorial {k : ℕ} (hk : 2 ≤ k) :
    (k - 1) * (k.factorial + (k - 1) * (k - 2)) ≤ (k + 1).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  cases m with
  | zero => decide
  | succ m =>
    have h1 : (m + 2) ≤ 2 * (m + 3) * m.factorial := by
      have hm : 1 ≤ m.factorial := Nat.factorial_pos m
      nlinarith
    have h2 : (m + 2) * (m + 2) * (m + 1) ≤
        2 * (m + 3) * m.factorial * (m + 2) * (m + 1) := by
      gcongr
    have hfac3 : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1) * m.factorial := by
      rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      ring
    have hfac4 : (m + 4).factorial = (m + 4) * (m + 3).factorial := Nat.factorial_succ (m + 3)
    have hsub1 : m + 1 + 2 - 1 = m + 2 := by omega
    have hsub2 : m + 1 + 2 - 2 = m + 1 := by omega
    have hmul : (m + 2) * ((m + 2) * (m + 1)) ≤ 2 * (m + 3).factorial := by
      rw [hfac3]
      calc (m + 2) * ((m + 2) * (m + 1))
        _ = (m + 2) * (m + 2) * (m + 1) := by ring
        _ ≤ 2 * (m + 3) * m.factorial * (m + 2) * (m + 1) := h2
        _ = 2 * ((m + 3) * (m + 2) * (m + 1) * m.factorial) := by ring
    rw [hsub1, hsub2, show m + 1 + 2 = m + 3 by omega, show m + 3 + 1 = m + 4 by omega, hfac4]
    calc (m + 2) * ((m + 3).factorial + (m + 2) * (m + 1))
      _ = (m + 2) * (m + 3).factorial + (m + 2) * ((m + 2) * (m + 1)) := by ring
      _ ≤ (m + 2) * (m + 3).factorial + 2 * (m + 3).factorial := Nat.add_le_add_left hmul _
      _ = (m + 4) * (m + 3).factorial := by ring

private lemma diskNorm_voronovskajaErrorPoly_aux {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 4 ≤ n)
    (m : ℕ) :
    diskNorm r (fun z ↦ (voronovskajaErrorPoly n m).eval z) ≤
      (r + 2) * r ^ (m - 1) / (n : ℝ) * (((m + 1).factorial : ℝ) + ((m * (m - 1) : ℕ) : ℝ)) := by
  have hr0 : 0 ≤ r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine diskNorm_le_of_forall_mem (by positivity) fun z hz ↦ ?_
  have hmom := (norm_le_diskNorm (momentDiffPoly n m).continuous.continuousOn hz).trans
    (diskNorm_momentDiffPoly_le hr hn m)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [voronovskajaErrorPoly_eval, ← momentDiffPoly_eval]
  have hz2 : ‖z + 2‖ ≤ r + 2 := by
    calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le z 2
      _ = ‖z‖ + 2 := by norm_num
      _ ≤ r + 2 := by linarith
  have hpow : ‖z ^ (m - 1)‖ ≤ r ^ (m - 1) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hz (m - 1)
  have hcoef : ‖(((m * (m - 1) : ℕ) : ℂ) / (2 * (n : ℂ)))‖ ≤
      ((m * (m - 1) : ℕ) : ℝ) / (n : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_ofNat]
    have hnn : (0 : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact div_le_div_of_nonneg_left hnn hn_pos hle
  have htail : ‖(((m * (m - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (m - 1)‖ ≤
      (r + 2) * r ^ (m - 1) / (n : ℝ) * ((m * (m - 1) : ℕ) : ℝ) := by
    rw [norm_mul, norm_mul]
    calc ‖(((m * (m - 1) : ℕ) : ℂ) / (2 * (n : ℂ)))‖ * ‖z + 2‖ * ‖z ^ (m - 1)‖
      _ ≤ (((m * (m - 1) : ℕ) : ℝ) / (n : ℝ)) * (r + 2) * r ^ (m - 1) := by gcongr
      _ = (r + 2) * r ^ (m - 1) / (n : ℝ) * ((m * (m - 1) : ℕ) : ℝ) := by ring
  calc ‖(momentDiffPoly n m).eval z -
        (((m * (m - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (m - 1)‖
    _ ≤ ‖(momentDiffPoly n m).eval z‖ +
          ‖(((m * (m - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (m - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (r + 2) * ((m + 1).factorial : ℝ) / (n : ℝ) * r ^ (m - 1) +
          (r + 2) * r ^ (m - 1) / (n : ℝ) * ((m * (m - 1) : ℕ) : ℝ) := add_le_add hmom htail
    _ = (r + 2) * r ^ (m - 1) / (n : ℝ) * (((m + 1).factorial : ℝ) + ((m * (m - 1) : ℕ) : ℝ)) :=
        by ring

private lemma norm_voronovskajaRemPoly_le {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖(voronovskajaRemPoly n k).eval z‖ ≤
      r ^ (k - 2) / (n : ℝ) ^ 2 *
        ((((k - 1) ^ 2 * (k - 2) : ℕ) : ℝ) * r ^ 2 +
          ((2 * (k - 1) * (k - 2) * (2 * k - 3) : ℕ) : ℝ) * (r + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [voronovskajaRemPoly_eval]
  set c1 : ℕ := (k - 1) ^ 2 * (k - 2)
  set c2 : ℕ := 2 * (k - 1) * (k - 2) * (2 * k - 3)
  have hcoeff : ‖(1 / (2 * (n : ℂ) ^ 2))‖ ≤ 1 / (n : ℝ) ^ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hle : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) hle
  have hpow : ‖z ^ (k - 2)‖ ≤ r ^ (k - 2) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hz (k - 2)
  have hquad : ‖(c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c2 : ℂ)‖ ≤
      (c1 : ℝ) * r ^ 2 + (c2 : ℝ) * (r + 1) := by
    calc ‖(c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c2 : ℂ)‖
      _ ≤ ‖(c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z‖ + ‖(c2 : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖(c1 : ℂ) * z ^ 2‖ + ‖(c2 : ℂ) * z‖) + ‖(c2 : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = (c1 : ℝ) * ‖z‖ ^ 2 + (c2 : ℝ) * ‖z‖ + (c2 : ℝ) := by
          simp only [norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ (c1 : ℝ) * r ^ 2 + (c2 : ℝ) * r + (c2 : ℝ) := by gcongr
      _ = (c1 : ℝ) * r ^ 2 + (c2 : ℝ) * (r + 1) := by ring
  rw [norm_mul, norm_mul]
  calc ‖(1 / (2 * (n : ℂ) ^ 2))‖ * ‖z ^ (k - 2)‖ * ‖(c1 : ℂ) * z ^ 2 + (c2 : ℂ) * z + (c2 : ℂ)‖
    _ ≤ (1 / (n : ℝ) ^ 2) * r ^ (k - 2) * ((c1 : ℝ) * r ^ 2 + (c2 : ℝ) * (r + 1)) := by gcongr
    _ = r ^ (k - 2) / (n : ℝ) ^ 2 * ((c1 : ℝ) * r ^ 2 + (c2 : ℝ) * (r + 1)) := by ring

private lemma diskNorm_voronovskajaErrorPoly_succ_le {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 4 ≤ n)
    {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    diskNorm r (fun z ↦ (voronovskajaErrorPoly n (m + 1)).eval z) ≤
      (r + 1) * diskNorm r (fun z ↦ (voronovskajaErrorPoly n m).eval z) +
        r ^ (m - 1) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 1) r := by
  have hr_pos : 0 < r := by linarith
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEm_nn : 0 ≤ diskNorm r (fun z ↦ (voronovskajaErrorPoly n m).eval z) :=
    diskNorm_nonneg r _
  have hBm_nn : 0 ≤ voronovskajaBConst (m + 1) r := voronovskajaBConst_nonneg hr_pos.le (m + 1)
  have hbern : diskNorm r (fun z ↦ (voronovskajaErrorPoly n m).derivative.eval z) ≤
      (m : ℝ) / r * diskNorm r (fun z ↦ (voronovskajaErrorPoly n m).eval z) :=
    diskNorm_derivative_le_of_natDegree_le (natDegree_voronovskajaErrorPoly_le hn1 m) hr_pos
  have haux := diskNorm_voronovskajaErrorPoly_aux hr hn m
  have hfac_bound : ((m : ℝ) * (((m + 1).factorial : ℝ) + ((m * (m - 1) : ℕ) : ℝ))) ≤
      ((m + 2).factorial : ℝ) := by
    have hnat := nat_mul_factorial_add_le_succ_factorial (k := m + 1) (by omega)
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega] at hnat
    exact_mod_cast hnat
  refine diskNorm_le_of_forall_mem (by positivity) fun z hz ↦ ?_
  have hz_norm : ‖z‖ ≤ r := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
  rw [voronovskajaErrorPoly_eval_succ hn1 hm z]
  have h1z : ‖1 + z‖ ≤ r + 1 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
      _ = 1 + ‖z‖ := by norm_num
      _ ≤ r + 1 := by linarith
  have hnz : ‖((n : ℂ) * z + (m : ℂ)) / (n : ℂ)‖ ≤ r + 1 := by
    rw [norm_div, Complex.norm_natCast]
    have htri : ‖(n : ℂ) * z + (m : ℂ)‖ ≤ (n : ℝ) * r + (m : ℝ) := by
      calc ‖(n : ℂ) * z + (m : ℂ)‖ ≤ ‖(n : ℂ) * z‖ + ‖(m : ℂ)‖ := norm_add_le _ _
        _ = (n : ℝ) * ‖z‖ + (m : ℝ) := by simp
        _ ≤ (n : ℝ) * r + (m : ℝ) := by gcongr
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    calc ‖(n : ℂ) * z + (m : ℂ)‖ / (n : ℝ)
      _ ≤ ((n : ℝ) * r + (m : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right htri hn_pos.le
      _ ≤ ((n : ℝ) * r + (n : ℝ)) / (n : ℝ) := by gcongr
      _ = r + 1 := by field_simp [hn_pos.ne']
  have ht1 : ‖z * (1 + z) / (n : ℂ) * (voronovskajaErrorPoly n m).derivative.eval z‖ ≤
      r ^ (m - 1) / (n : ℝ) ^ 2 * ((r + 1) * (r + 2) * ((m + 2).factorial : ℝ)) := by
    have hd_le := (norm_le_diskNorm
      (voronovskajaErrorPoly n m).derivative.continuous.continuousOn hz).trans hbern
    have hd_le2 : ‖(voronovskajaErrorPoly n m).derivative.eval z‖ ≤
        (m : ℝ) / r * ((r + 2) * r ^ (m - 1) / (n : ℝ) *
          (((m + 1).factorial : ℝ) + ((m * (m - 1) : ℕ) : ℝ))) :=
      hd_le.trans (mul_le_mul_of_nonneg_left haux (by positivity))
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
    calc ‖z‖ * ‖1 + z‖ / (n : ℝ) * ‖(voronovskajaErrorPoly n m).derivative.eval z‖
      _ ≤ r * (r + 1) / (n : ℝ) * ((m : ℝ) / r * ((r + 2) * r ^ (m - 1) / (n : ℝ) *
            (((m + 1).factorial : ℝ) + ((m * (m - 1) : ℕ) : ℝ)))) := by gcongr
      _ = r ^ (m - 1) / (n : ℝ) ^ 2 * ((r + 1) * (r + 2) *
            ((m : ℝ) * (((m + 1).factorial : ℝ) + ((m * (m - 1) : ℕ) : ℝ)))) := by
          field_simp [hr_pos.ne', hn_pos.ne']
      _ ≤ r ^ (m - 1) / (n : ℝ) ^ 2 * ((r + 1) * (r + 2) * ((m + 2).factorial : ℝ)) := by
          gcongr
  have ht2 : ‖((n : ℂ) * z + (m : ℂ)) / (n : ℂ) * (voronovskajaErrorPoly n m).eval z‖ ≤
      (r + 1) * diskNorm r (fun w ↦ (voronovskajaErrorPoly n m).eval w) := by
    rw [norm_mul]
    have hv_le := norm_le_diskNorm (voronovskajaErrorPoly n m).continuous.continuousOn hz
    exact mul_le_mul hnz hv_le (norm_nonneg _) (by positivity)
  have ht3 := norm_voronovskajaRemPoly_le hr_pos.le hn1 (m + 1) hz
  rw [show m + 1 - 2 = m - 1 by omega] at ht3
  have ht3' : ‖(voronovskajaRemPoly n (m + 1)).eval z‖ ≤
      r ^ (m - 1) / (n : ℝ) ^ 2 *
        ((((m + 1 - 1) ^ 2 * (m + 1 - 2) : ℕ) : ℝ) * r ^ 2 +
          ((2 * (m + 1 - 1) * (m + 1 - 2) * (2 * (m + 1) - 3) : ℕ) : ℝ) * (r + 1)) := by
    simpa [Nat.add_sub_cancel] using ht3
  calc ‖z * (1 + z) / (n : ℂ) * (voronovskajaErrorPoly n m).derivative.eval z +
        ((n : ℂ) * z + (m : ℂ)) / (n : ℂ) * (voronovskajaErrorPoly n m).eval z +
        (voronovskajaRemPoly n (m + 1)).eval z‖
    _ ≤ ‖z * (1 + z) / (n : ℂ) * (voronovskajaErrorPoly n m).derivative.eval z +
          ((n : ℂ) * z + (m : ℂ)) / (n : ℂ) * (voronovskajaErrorPoly n m).eval z‖ +
        ‖(voronovskajaRemPoly n (m + 1)).eval z‖ := norm_add_le _ _
    _ ≤ ‖z * (1 + z) / (n : ℂ) * (voronovskajaErrorPoly n m).derivative.eval z‖ +
          ‖((n : ℂ) * z + (m : ℂ)) / (n : ℂ) * (voronovskajaErrorPoly n m).eval z‖ +
        ‖(voronovskajaRemPoly n (m + 1)).eval z‖ := by gcongr; exact norm_add_le _ _
    _ ≤ r ^ (m - 1) / (n : ℝ) ^ 2 * ((r + 1) * (r + 2) * ((m + 2).factorial : ℝ)) +
          (r + 1) * diskNorm r (fun w ↦ (voronovskajaErrorPoly n m).eval w) +
        r ^ (m - 1) / (n : ℝ) ^ 2 *
          ((((m + 1 - 1) ^ 2 * (m + 1 - 2) : ℕ) : ℝ) * r ^ 2 +
            ((2 * (m + 1 - 1) * (m + 1 - 2) * (2 * (m + 1) - 3) : ℕ) : ℝ) * (r + 1)) := by
        gcongr
    _ = (r + 1) * diskNorm r (fun w ↦ (voronovskajaErrorPoly n m).eval w) +
          r ^ (m - 1) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 1) r := by
        rw [voronovskajaBConst_def]
        ring

/-- For $r \ge 1$, $n \ge 4$, and $2 \le k \le n + 1$, the Voronovskaja remainder polynomial
satisfies $\|E_{n,k}\|_r \le \frac{(k-1)(r+1)^k}{n^2} B_{k,r}$. -/
theorem diskNorm_voronovskajaErrorPoly_le {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 4 ≤ n)
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) :
    diskNorm r (fun z ↦ (voronovskajaErrorPoly n k).eval z) ≤
      ((k - 1 : ℝ) * (r + 1) ^ k / (n : ℝ) ^ 2) * voronovskajaBConst k r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    have hrec := diskNorm_voronovskajaErrorPoly_succ_le hr hn (m := 1) le_rfl (by omega)
    have hE1 : diskNorm r (fun z ↦ (voronovskajaErrorPoly n 1).eval z) = 0 := by
      rw [show (fun z ↦ (voronovskajaErrorPoly n 1).eval z) = 0 from funext fun z ↦ by
        simp [voronovskajaErrorPoly_one]]
      exact le_antisymm (diskNorm_le_of_forall_mem le_rfl fun _ _ ↦ by simp) (diskNorm_nonneg r _)
    rw [hE1, mul_zero, zero_add, Nat.sub_self, pow_zero] at hrec
    have h1_le : (1 : ℝ) ≤ (r + 1) ^ 2 := by nlinarith
    have hB2 : 0 ≤ voronovskajaBConst 2 r := voronovskajaBConst_nonneg (by linarith) 2
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
    calc diskNorm r (fun z ↦ (voronovskajaErrorPoly n 2).eval z)
      _ ≤ 1 / (n : ℝ) ^ 2 * voronovskajaBConst 2 r := hrec
      _ ≤ ((r + 1) ^ 2 / (n : ℝ) ^ 2) * voronovskajaBConst 2 r := by gcongr
      _ = (((0 + 2 : ℕ) : ℝ) - 1) * (r + 1) ^ (0 + 2) / (n : ℝ) ^ 2 *
            voronovskajaBConst (0 + 2) r := by norm_num
  | succ m ih =>
    have ih' := ih (by omega) (by omega)
    have hrec := diskNorm_voronovskajaErrorPoly_succ_le hr hn (m := m + 2) (by omega) (by omega)
    have hr0 : 0 ≤ r := by linarith
    have hB_mono : voronovskajaBConst (m + 2) r ≤ voronovskajaBConst (m + 3) r :=
      voronovskajaBConst_mono hr0 (by omega)
    have hB3_nn : 0 ≤ voronovskajaBConst (m + 3) r := voronovskajaBConst_nonneg hr0 (m + 3)
    have hr_pow : r ^ (m + 1) ≤ (r + 1) ^ (m + 3) := by
      have h1 : r ^ (m + 1) ≤ (r + 1) ^ (m + 1) := pow_le_pow_left₀ hr0 (by linarith) (m + 1)
      have h2 : (r + 1) ^ (m + 1) ≤ (r + 1) ^ (m + 3) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact h1.trans h2
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
    have h1 : (r + 1) * diskNorm r (fun z ↦ (voronovskajaErrorPoly n (m + 2)).eval z) ≤
        ((m : ℝ) + 2 - 1) * (r + 1) ^ (m + 3) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 3) r := by
      calc (r + 1) * diskNorm r (fun z ↦ (voronovskajaErrorPoly n (m + 2)).eval z)
        _ ≤ (r + 1) * ((((m + 2 : ℕ) : ℝ) - 1) * (r + 1) ^ (m + 2) / (n : ℝ) ^ 2 *
              voronovskajaBConst (m + 2) r) := by gcongr
        _ = (((m : ℝ) + 2 - 1) * (r + 1) ^ (m + 3) / (n : ℝ) ^ 2) *
              voronovskajaBConst (m + 2) r := by rw [pow_succ (r + 1) (m + 2)]; push_cast; ring
        _ ≤ ((m : ℝ) + 2 - 1) * (r + 1) ^ (m + 3) / (n : ℝ) ^ 2 *
              voronovskajaBConst (m + 3) r := by
            have hm1_nn : (0 : ℝ) ≤ (m : ℝ) + 2 - 1 := by linarith
            exact mul_le_mul_of_nonneg_left hB_mono (by positivity)
    have h2 : r ^ (m + 2 - 1) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 3) r ≤
        (r + 1) ^ (m + 3) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 3) r := by
      rw [show m + 2 - 1 = m + 1 by omega]
      gcongr
    calc diskNorm r (fun z ↦ (voronovskajaErrorPoly n (m + 1 + 2)).eval z)
      _ ≤ (r + 1) * diskNorm r (fun z ↦ (voronovskajaErrorPoly n (m + 2)).eval z) +
            r ^ (m + 2 - 1) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 3) r := hrec
      _ ≤ ((m : ℝ) + 2 - 1) * (r + 1) ^ (m + 3) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 3) r +
            (r + 1) ^ (m + 3) / (n : ℝ) ^ 2 * voronovskajaBConst (m + 3) r := add_le_add h1 h2
      _ = (((m + 1 + 2 : ℕ) : ℝ) - 1) * (r + 1) ^ (m + 1 + 2) / (n : ℝ) ^ 2 *
            voronovskajaBConst (m + 1 + 2) r := by push_cast; ring

/-! ### Taylor Expansion of the Second Derivative and Tail Estimates -/

private lemma differentiableOn_iteratedDeriv_ball {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) R)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_ball hf k).deriv Metric.isOpen_ball

private lemma iteratedDeriv_add_eq (k m : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv (k + m) f = iteratedDeriv k (iteratedDeriv m f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma hasSum_iteratedDeriv_two_taylorCoeff {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum
      (fun k : ℕ ↦ if 2 ≤ k then taylorCoeff f k * (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) else 0)
      (iteratedDeriv 2 f z) := by
  have hs := Complex.hasSum_taylorSeries_on_ball (differentiableOn_iteratedDeriv_ball hf 2) hz
  let g : ℕ → ℂ := fun k ↦
    if 2 ≤ k then taylorCoeff f k * (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) else 0
  have hterm : ∀ m : ℕ,
      (m.factorial : ℂ)⁻¹ • (z - 0) ^ m • iteratedDeriv m (iteratedDeriv 2 f) 0 = g (m + 2) := by
    intro m
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac : ((m + 2).factorial : ℂ) = ((m : ℂ) + 2) * ((m : ℂ) + 1) *
        (m.factorial : ℂ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul]
      push_cast; ring
    dsimp only [g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ m + 2) h),
      taylorCoeff_def, ← iteratedDeriv_add_eq m 2 f, sub_zero, smul_eq_mul, smul_eq_mul,
      show m + 2 - 2 = m by omega, hfac]
    push_cast
    field_simp [hm1, hm2, hmf]
    ring
  have hs_shift : HasSum (fun m : ℕ ↦ g (m + 2)) (iteratedDeriv 2 f z) := by
    convert hs using 1
    ext m
    exact (hterm m).symm
  have hsum_pair : iteratedDeriv 2 f z + ∑ i ∈ Finset.range 2, g i = iteratedDeriv 2 f z := by
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by simp [g]
    simp [Finset.sum_range_succ, hg0, hg1]
  rw [← hsum_pair]
  exact (hasSum_nat_add_iff (f := g) 2).mp hs_shift

/-- Power-series representation of the second derivative $f''(z)$ on `Metric.ball 0 R`. -/
theorem iteratedDeriv_two_eq_tsum_taylorCoeff {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    iteratedDeriv 2 f z =
      ∑' k : ℕ, if 2 ≤ k then taylorCoeff f k * (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) else 0 :=
  (hasSum_iteratedDeriv_two_taylorCoeff hf hz).tsum_eq.symm

private lemma summable_taylor_pow {M A r : ℝ} {f : ℂ → ℂ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 0 ≤ r) (hrA : r * A < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Summable (fun k : ℕ ↦ taylorCoeff f k * z ^ k) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg (taylorCoeff f 0)).trans (hc 0)
  have hrA0 : 0 ≤ r * A := mul_nonneg hr hA.le
  refine (summable_geometric_of_lt_one hrA0 hrA).mul_left M |>.of_norm_bounded fun k ↦ ?_
  have hkf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hkf_inv : 1 / (k.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hkf1 (by linarith)
  rw [norm_mul, norm_pow]
  calc ‖taylorCoeff f k‖ * ‖z‖ ^ k
    _ ≤ (M * A ^ k / (k.factorial : ℝ)) * r ^ k :=
        mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg z) hz k)
          (pow_nonneg (norm_nonneg z) k) (by positivity)
    _ = M * (1 / (k.factorial : ℝ)) * (r * A) ^ k := by rw [mul_pow]; ring
    _ ≤ M * 1 * (r * A) ^ k := by gcongr
    _ = M * (r * A) ^ k := by ring

private lemma voronovskaja_sub_eq_tsum_errorPoly {R M A r : ℝ} {f : ℂ → ℂ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r + 1 < 1 / A) {n : ℕ} (hn : 4 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Summable (fun k : ℕ ↦ taylorCoeff f k * (voronovskajaErrorPoly n k).eval z) ∧
      starOperator n f z - f z - z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z =
        ∑' k : ℕ, taylorCoeff f k * (voronovskajaErrorPoly n k).eval z := by
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have hr_lt : r < 1 / A := by linarith
  have hrA_lt : r * A < 1 := (lt_div_iff₀ hA_pos).mp hr_lt
  have h1AR : 1 / A < R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_lt_iff₀ hA_pos]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball (lt_trans hr_lt h1AR) hz
  have hs1 := summable_starOperator hA_pos hc hr hr_lt hn hz
  have hs2 := summable_taylor_pow hA_pos hc (by linarith) hrA_lt hz
  have hs3_base := (hasSum_iteratedDeriv_two_taylorCoeff hf hzR).summable
  have hs3 : Summable (fun k : ℕ ↦
      taylorCoeff f k * ((((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1))) := by
    have heq : (fun k : ℕ ↦ z * (z + 2) / (2 * (n : ℂ)) *
        (if 2 ≤ k then taylorCoeff f k * (k : ℂ) * ((k : ℂ) - 1) * z ^ (k - 2) else 0)) =
        fun k : ℕ ↦
          taylorCoeff f k * ((((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) *
            (z + 2) * z ^ (k - 1)) := by
      ext k
      split_ifs with hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ']
        push_cast
        ring
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    rw [← heq]
    exact hs3_base.mul_left _
  have hsub_eq : starOperator n f z - f z -
      z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z =
      ∑' k : ℕ, taylorCoeff f k * (voronovskajaErrorPoly n k).eval z := by
    have htaylor : ∑' k : ℕ, taylorCoeff f k * z ^ k = f z := by
      simpa [taylorCoeff_def] using Complex.taylorSeries_eq_on_ball' hzR hf
    have hd2 : z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z =
        ∑' k : ℕ, taylorCoeff f k *
          ((((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1)) := by
      rw [iteratedDeriv_two_eq_tsum_taylorCoeff hf hzR, ← tsum_mul_left]
      congr 1 with k
      split_ifs with hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ']
        push_cast; ring
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    rw [starOperator_def, ← htaylor, hd2, ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3]
    congr 1 with k
    rw [voronovskajaErrorPoly_eval]
    ring
  refine ⟨?_, hsub_eq⟩
  have hfun_eq : (fun k : ℕ ↦ taylorCoeff f k * (voronovskajaErrorPoly n k).eval z) =
      fun k : ℕ ↦
        (taylorCoeff f k * (momentPoly n k).eval z - taylorCoeff f k * z ^ k) -
          taylorCoeff f k *
            ((((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1)) := by
    ext k; rw [voronovskajaErrorPoly_eval]; ring
  rw [hfun_eq]
  exact (hs1.sub hs2).sub hs3

private lemma tsum_nat_mul_pow_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' j : ℕ, (j : ℝ) * ρ ^ j) = ρ / (1 - ρ) ^ 2 := by
  have hρ_norm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  have hs1 : Summable (fun j : ℕ ↦ (j : ℝ) * ρ ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρ_norm
  have hs0 : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ0 hρ1
  have hshift : (∑' j : ℕ, (j : ℝ) * ρ ^ j) =
      ρ * (∑' j : ℕ, (j : ℝ) * ρ ^ j) + ρ * (∑' j : ℕ, ρ ^ j) := by
    calc ∑' j : ℕ, (j : ℝ) * ρ ^ j
      _ = ((0 : ℕ) : ℝ) * ρ ^ 0 + ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * ρ ^ (j + 1) :=
          hs1.tsum_eq_zero_add
      _ = ∑' j : ℕ, (ρ * ((j : ℝ) * ρ ^ j) + ρ * ρ ^ j) := by
          rw [Nat.cast_zero, zero_mul, zero_add]
          congr 1 with j
          rw [pow_succ']
          push_cast; ring
      _ = ρ * (∑' j : ℕ, (j : ℝ) * ρ ^ j) + ρ * (∑' j : ℕ, ρ ^ j) := by
          rw [(hs1.mul_left ρ).tsum_add (hs0.mul_left ρ), tsum_mul_left, tsum_mul_left]
  rw [tsum_geometric_of_lt_one hρ0 hρ1] at hshift
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  field_simp [h1ρ] at hshift ⊢
  linarith

private lemma pow_le_two_div_sq_mul_log_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ρ ^ n ≤ 2 / ((n : ℝ) ^ 2 * (Real.log (1 / ρ)) ^ 2) := by
  have h1ρ : 1 < 1 / ρ := one_lt_one_div hρ0 hρ1
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos h1ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (n : ℝ) * Real.log (1 / ρ)
  have hx_pos : 0 < x := mul_pos hn_pos hlog
  have hexp_ge := Real.sum_le_exp_of_nonneg hx_pos.le 3
  have hx2_le : x ^ 2 / 2 ≤ Real.exp x := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, div_one] at hexp_ge
    linarith
  have hexp_eq : Real.exp x = (ρ ^ n)⁻¹ := by
    dsimp only [x]
    rw [Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hρ0), one_div, inv_pow]
  rw [hexp_eq] at hx2_le
  have hρn_pos : 0 < ρ ^ n := pow_pos hρ0 n
  have hmul : x ^ 2 * ρ ^ n ≤ 2 := by
    calc x ^ 2 * ρ ^ n
      _ = 2 * (x ^ 2 / 2 * ρ ^ n) := by ring
      _ ≤ 2 * ((ρ ^ n)⁻¹ * ρ ^ n) := by gcongr
      _ = 2 := by rw [inv_mul_cancel₀ hρn_pos.ne', mul_one]
  rw [le_div_iff₀ (by positivity)]
  calc ρ ^ n * ((n : ℝ) ^ 2 * (Real.log (1 / ρ)) ^ 2)
    _ = x ^ 2 * ρ ^ n := by dsimp only [x]; ring
    _ ≤ 2 := hmul

private lemma nat_mul_pred_le_succ_factorial (k : ℕ) : k * (k - 1) ≤ (k + 1).factorial := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      have hfac : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1).factorial := by
        rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1)]
        ring
      have hkf : 1 ≤ (k + 1).factorial := Nat.factorial_pos (k + 1)
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 + 1 = k + 3 by omega, hfac]
      nlinarith

/-! ### Main Voronovskaja Bounds and Theorem 2 -/

/-- Quantitative Voronovskaja bound for $n \ge 4$:
$\left|L_n^*(f)(z) - f(z) - \frac{z(z+2)}{2n} f''(z)\right| \le \frac{C_{r,A,M}(f)}{n^2}$. -/
theorem voronovskaja_bound_of_four_le {R M A r : ℝ} {f : ℂ → ℂ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r + 1 < 1 / A) {n : ℕ} (hn : 4 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖starOperator n f z - f z - z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z‖ ≤
      voronovskajaConst r A M / (n : ℝ) ^ 2 := by
  have hR1 : 1 < R := by linarith
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have hr_pos : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAr1 : A * (r + 1) < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hA_pos).mp hrA
  set ρ : ℝ := A * r
  have hρ_pos : 0 < ρ := mul_pos hA_pos hr_pos
  have hρ1 : ρ < 1 := by dsimp only [ρ]; nlinarith
  obtain ⟨hs_err, herr_eq⟩ := voronovskaja_sub_eq_tsum_errorPoly hR1 hf hA hc hr hrA hn hz
  rw [herr_eq, ← hs_err.sum_add_tsum_nat_add (n + 2)]
  have hhead_le : ‖∑ k ∈ Finset.range (n + 2),
      taylorCoeff f k * (voronovskajaErrorPoly n k).eval z‖ ≤
      M * (∑' k : ℕ, if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
        voronovskajaBConst k r) else 0) / (n : ℝ) ^ 2 := by
    let ghead : ℕ → ℝ := fun k ↦
      if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
        voronovskajaBConst k r) else 0
    have hterm_head : ∀ k ∈ Finset.range (n + 2),
        ‖taylorCoeff f k * (voronovskajaErrorPoly n k).eval z‖ ≤
          M * ghead k / (n : ℝ) ^ 2 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      by_cases hk2 : 2 ≤ k
      · have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hEnk :=
          (norm_le_diskNorm (voronovskajaErrorPoly n k).continuous.continuousOn hz).trans
            (diskNorm_voronovskajaErrorPoly_le hr hn hk2 (by omega))
        rw [norm_mul]
        dsimp only [ghead]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h)]
        calc ‖taylorCoeff f k‖ * ‖(voronovskajaErrorPoly n k).eval z‖
          _ ≤ (M * A ^ k / (k.factorial : ℝ)) *
                (((k - 1 : ℝ) * (r + 1) ^ k / (n : ℝ) ^ 2) * voronovskajaBConst k r) :=
              mul_le_mul (hc k) hEnk (norm_nonneg _) (by positivity)
          _ = M * ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
                voronovskajaBConst k r) / (n : ℝ) ^ 2 := by
              rw [mul_pow]; field_simp [hkf_pos.ne', hn_pos.ne']
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp [ghead, voronovskajaErrorPoly_zero]
        · simp [ghead, voronovskajaErrorPoly_one]
    have hsum_ser : Summable ghead := summable_voronovskajaSeries hr_pos.le hA_pos.le hAr1
    have hg_nn : ∀ k : ℕ, 0 ≤ ghead k := fun k ↦ by
      dsimp only [ghead]
      split_ifs with hk2
      · have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have hB := voronovskajaBConst_nonneg hr_pos.le k
        positivity
      · exact le_rfl
    calc ‖∑ k ∈ Finset.range (n + 2), taylorCoeff f k * (voronovskajaErrorPoly n k).eval z‖
      _ ≤ ∑ k ∈ Finset.range (n + 2),
            ‖taylorCoeff f k * (voronovskajaErrorPoly n k).eval z‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 2), M * ghead k / (n : ℝ) ^ 2 := Finset.sum_le_sum hterm_head
      _ = M * (∑ k ∈ Finset.range (n + 2), ghead k) / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ M * (∑' k : ℕ, ghead k) / (n : ℝ) ^ 2 := by
          gcongr
          exact hsum_ser.sum_le_tsum (Finset.range (n + 2)) (fun k _ ↦ hg_nn k)
  let tailMaj : ℕ → ℝ := fun j ↦
    2 * M * (r + 2) / ((n : ℝ) * r) * (((j + (n + 2) + 1 : ℕ) : ℝ) * ρ ^ (j + (n + 2)))
  have hsum_tailMaj : Summable tailMaj := by
    have hs_pow : Summable (fun j : ℕ ↦ (j : ℝ) * ρ ^ j) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rwa [Real.norm_of_nonneg hρ_pos.le])
    have hs_geom : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ_pos.le hρ1
    have hcomb := (hs_pow.add (hs_geom.mul_left ((n : ℝ) + 3))).mul_left
      (2 * M * (r + 2) / ((n : ℝ) * r) * ρ ^ (n + 2))
    convert hcomb using 1
    ext j
    dsimp only [tailMaj]
    rw [pow_add]
    push_cast
    ring
  have hterm_tail : ∀ j : ℕ,
      ‖taylorCoeff f (j + (n + 2)) * (voronovskajaErrorPoly n (j + (n + 2))).eval z‖ ≤
        tailMaj j := fun j ↦ by
    set k := j + (n + 2)
    have hk2 : 2 ≤ k := by omega
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hrk : r ^ (k - 1) = r ^ k / r := by
      rw [eq_div_iff hr_pos.ne']
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hdiff := (norm_le_diskNorm (momentDiffPoly n k).continuous.continuousOn hz).trans
      (diskNorm_momentDiffPoly_le hr hn k)
    have hz_norm : ‖z‖ ≤ r := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    have hz2 : ‖z + 2‖ ≤ r + 2 := by
      calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le z 2
        _ = ‖z‖ + 2 := by norm_num
        _ ≤ r + 2 := by linarith
    have hzpow : ‖z ^ (k - 1)‖ ≤ r ^ (k - 1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hz_norm (k - 1)
    have hrem : ‖(((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1)‖ ≤
        (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := by
      have hfac_cmp : ((k * (k - 1) : ℕ) : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast nat_mul_pred_le_succ_factorial k
      have h12 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (by linarith)
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
        Complex.norm_natCast]
      calc ((k * (k - 1) : ℕ) : ℝ) / (2 * (n : ℝ)) * ‖z + 2‖ * ‖z ^ (k - 1)‖
        _ ≤ ((k + 1).factorial : ℝ) * (1 / (2 * (n : ℝ))) * (r + 2) * r ^ (k - 1) := by
            rw [div_eq_mul_one_div ((k * (k - 1) : ℕ) : ℝ)]
            gcongr
        _ ≤ ((k + 1).factorial : ℝ) * (1 / (n : ℝ)) * (r + 2) * r ^ (k - 1) := by gcongr
        _ = (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := by ring
    have hEk : ‖(voronovskajaErrorPoly n k).eval z‖ ≤
        2 * (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := by
      rw [voronovskajaErrorPoly_eval, ← momentDiffPoly_eval]
      calc ‖(momentDiffPoly n k).eval z -
            (((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1)‖
        _ ≤ ‖(momentDiffPoly n k).eval z‖ +
              ‖(((k * (k - 1) : ℕ) : ℂ) / (2 * (n : ℂ))) * (z + 2) * z ^ (k - 1)‖ :=
            norm_sub_le _ _
        _ ≤ (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) +
              (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := add_le_add hdiff hrem
        _ = 2 * (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := by ring
    rw [norm_mul]
    calc ‖taylorCoeff f k‖ * ‖(voronovskajaErrorPoly n k).eval z‖
      _ ≤ (M * A ^ k / (k.factorial : ℝ)) *
            (2 * (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1)) :=
          mul_le_mul (hc k) hEk (norm_nonneg _) (by positivity)
      _ = 2 * M * (r + 2) / ((n : ℝ) * r) * (((k + 1 : ℕ) : ℝ) * ρ ^ k) := by
          dsimp only [ρ]
          rw [hfac_succ, hrk, mul_pow]
          push_cast
          field_simp [hkf_pos.ne', hn_pos.ne', hr_pos.ne']
      _ = tailMaj j := by rfl
  have hs_tail : Summable (fun j : ℕ ↦
      taylorCoeff f (j + (n + 2)) * (voronovskajaErrorPoly n (j + (n + 2))).eval z) :=
    hsum_tailMaj.of_norm_bounded hterm_tail
  have hs_tail_norm : Summable (fun j : ℕ ↦
      ‖taylorCoeff f (j + (n + 2)) * (voronovskajaErrorPoly n (j + (n + 2))).eval z‖) :=
    hsum_tailMaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail
  have htsum_tailMaj : (∑' j : ℕ, tailMaj j) =
      2 * M * (r + 2) / ((n : ℝ) * r) *
        (ρ ^ (n + 3) / (1 - ρ) ^ 2 + ρ ^ (n + 2) * ((n : ℝ) + 3) / (1 - ρ)) := by
    have hs_pow : Summable (fun j : ℕ ↦ (j : ℝ) * ρ ^ j) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rwa [Real.norm_of_nonneg hρ_pos.le])
    have hs_geom : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_lt_one hρ_pos.le hρ1
    have hsplit : (fun j : ℕ ↦ tailMaj j) = fun j : ℕ ↦
        (2 * M * (r + 2) / ((n : ℝ) * r) * ρ ^ (n + 2)) *
          ((j : ℝ) * ρ ^ j + ((n : ℝ) + 3) * ρ ^ j) := by
      ext j; dsimp only [tailMaj]; rw [pow_add]; push_cast; ring
    rw [hsplit, tsum_mul_left, hs_pow.tsum_add (hs_geom.mul_left ((n : ℝ) + 3)),
      tsum_mul_left, tsum_nat_mul_pow_eq hρ_pos.le hρ1, tsum_geometric_of_lt_one hρ_pos.le hρ1]
    have h1ρ : 1 - ρ ≠ 0 := by linarith
    field_simp [h1ρ]
    ring
  have htail_le : ‖∑' j : ℕ,
      taylorCoeff f (j + (n + 2)) * (voronovskajaErrorPoly n (j + (n + 2))).eval z‖ ≤
      4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
        (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r)) / (n : ℝ) ^ 2 := by
    have hnorm_sum := (norm_tsum_le_tsum_norm hs_tail_norm).trans
      (hs_tail_norm.tsum_le_tsum hterm_tail hsum_tailMaj)
    rw [htsum_tailMaj] at hnorm_sum
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    have hρn_bound := pow_le_two_div_sq_mul_log_sq hρ_pos hρ1 (by omega : 1 ≤ n)
    have hρn2 : ρ ^ (n + 2) ≤ ρ ^ n := pow_le_pow_of_le_one hρ_pos.le hρ1.le (by omega)
    have hρn3 : ρ ^ (n + 3) ≤ ρ ^ n := pow_le_pow_of_le_one hρ_pos.le hρ1.le (by omega)
    have hinv_n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      hn_pos.le
    have hn3_le : ((n : ℝ) + 3) / (n : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hn_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have htermA : 1 / (n : ℝ) * ρ ^ (n + 3) / (1 - ρ) ^ 2 ≤ ρ ^ n / (1 - ρ) ^ 2 := by
      have h1 : 1 / (n : ℝ) * ρ ^ (n + 3) ≤ 1 * ρ ^ n :=
        mul_le_mul hinv_n hρn3 (by positivity) zero_le_one
      rw [one_mul] at h1
      exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
    have htermB : ((n : ℝ) + 3) / (n : ℝ) * ρ ^ (n + 2) / (1 - ρ) ≤
        4 * ρ ^ n / (1 - ρ) := by
      have h1 : ((n : ℝ) + 3) / (n : ℝ) * ρ ^ (n + 2) ≤ 4 * ρ ^ n :=
        mul_le_mul hn3_le hρn2 (by positivity) (by norm_num)
      exact div_le_div_of_nonneg_right h1 h1ρ_pos.le
    have hfactor : 2 * M * (r + 2) / ((n : ℝ) * r) *
        (ρ ^ (n + 3) / (1 - ρ) ^ 2 + ρ ^ (n + 2) * ((n : ℝ) + 3) / (1 - ρ)) =
        2 * M * (r + 2) / r *
          (1 / (n : ℝ) * ρ ^ (n + 3) / (1 - ρ) ^ 2 +
            ((n : ℝ) + 3) / (n : ℝ) * ρ ^ (n + 2) / (1 - ρ)) := by
      field_simp [hn_pos.ne', hr_pos.ne', h1ρ_pos.ne']
    have hsum_bound : 2 * M * (r + 2) / r *
          (1 / (n : ℝ) * ρ ^ (n + 3) / (1 - ρ) ^ 2 +
            ((n : ℝ) + 3) / (n : ℝ) * ρ ^ (n + 2) / (1 - ρ)) ≤
        2 * M * (r + 2) / r * (ρ ^ n * (1 / (1 - ρ) ^ 2 + 4 / (1 - ρ))) := by
      have hsum' : 1 / (n : ℝ) * ρ ^ (n + 3) / (1 - ρ) ^ 2 +
            ((n : ℝ) + 3) / (n : ℝ) * ρ ^ (n + 2) / (1 - ρ) ≤
          ρ ^ n * (1 / (1 - ρ) ^ 2 + 4 / (1 - ρ)) := by
        calc 1 / (n : ℝ) * ρ ^ (n + 3) / (1 - ρ) ^ 2 +
              ((n : ℝ) + 3) / (n : ℝ) * ρ ^ (n + 2) / (1 - ρ)
          _ ≤ ρ ^ n / (1 - ρ) ^ 2 + 4 * ρ ^ n / (1 - ρ) := add_le_add htermA htermB
          _ = ρ ^ n * (1 / (1 - ρ) ^ 2 + 4 / (1 - ρ)) := by ring
      exact mul_le_mul_of_nonneg_left hsum' (by positivity)
    have hfinal : 2 * M * (r + 2) / r * (ρ ^ n * (1 / (1 - ρ) ^ 2 + 4 / (1 - ρ))) ≤
        4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
          (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r)) / (n : ℝ) ^ 2 := by
      calc 2 * M * (r + 2) / r * (ρ ^ n * (1 / (1 - ρ) ^ 2 + 4 / (1 - ρ)))
        _ ≤ 2 * M * (r + 2) / r * ((2 / ((n : ℝ) ^ 2 * (Real.log (1 / ρ)) ^ 2)) *
              (1 / (1 - ρ) ^ 2 + 4 / (1 - ρ))) := by gcongr
        _ = 4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
              (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r)) / (n : ℝ) ^ 2 := by
            dsimp only [ρ]; ring
    exact hnorm_sum.trans (hfactor ▸ hsum_bound.trans hfinal)
  calc ‖∑ k ∈ Finset.range (n + 2), taylorCoeff f k * (voronovskajaErrorPoly n k).eval z +
        ∑' j : ℕ, taylorCoeff f (j + (n + 2)) * (voronovskajaErrorPoly n (j + (n + 2))).eval z‖
    _ ≤ ‖∑ k ∈ Finset.range (n + 2), taylorCoeff f k * (voronovskajaErrorPoly n k).eval z‖ +
          ‖∑' j : ℕ,
            taylorCoeff f (j + (n + 2)) * (voronovskajaErrorPoly n (j + (n + 2))).eval z‖ :=
        norm_add_le _ _
    _ ≤ M * (∑' k : ℕ, if 2 ≤ k then ((k - 1 : ℝ) / (k.factorial : ℝ) * (A * (r + 1)) ^ k *
            voronovskajaBConst k r) else 0) / (n : ℝ) ^ 2 +
          4 * M * (r + 2) / r / (Real.log (1 / (A * r))) ^ 2 *
            (1 / (1 - A * r) ^ 2 + 4 / (1 - A * r)) / (n : ℝ) ^ 2 :=
        add_le_add hhead_le htail_le
    _ = voronovskajaConst r A M / (n : ℝ) ^ 2 := by
        rw [voronovskajaConst_def]; ring

/-- Closed-disk supremum Voronovskaja bound
$\|L_n^*(f) - f - \frac{e_1(e_1+2)}{2n} f''\|_r \le \frac{C_{r,A,M}(f)}{n^2}$
for $1 \le r < r + 1 < 1/A$ and $n \ge 4$. -/
theorem diskNorm_voronovskaja_le {R M A r : ℝ} {f : ℂ → ℂ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r + 1 < 1 / A) {n : ℕ} (hn : 4 ≤ n) :
    diskNorm r (fun z ↦ starOperator n f z - f z - z * (z + 2) / (2 * (n : ℂ)) *
        iteratedDeriv 2 f z) ≤
      voronovskajaConst r A M / (n : ℝ) ^ 2 := by
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr (by linarith)) hA.1
  have hAr1 : A * (r + 1) < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hA_pos).mp hrA
  exact diskNorm_le_of_forall_mem
    (div_nonneg (voronovskajaConst_pos hM hr hA_pos hAr1).le (sq_nonneg (n : ℝ)))
    fun _ hz ↦ voronovskaja_bound_of_four_le hR hf hM hA hc hr hrA hn hz

/-- **Theorem 2**: for $f$ analytic on $\mathbb{D}_R$ ($2 < R$) with Taylor coefficients
$|c_k| \le M A^k / k!$ ($M > 0$, $1/R < A < 1$), if $1 \le r < r + 1 < 1/A$, $|z| \le r$, and
$n > r + 2$, then
$\left|L_n^*(f)(z) - f(z) - \frac{z(z+2)}{2n} f''(z)\right| \le \frac{C_{r,A,M}(f)}{n^2}$. -/
theorem theorem_2 {R M A r : ℝ} {f : ℂ → ℂ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r + 1 < 1 / A) {n : ℕ} (hn : r + 2 < (n : ℝ))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖starOperator n f z - f z - z * (z + 2) / (2 * (n : ℂ)) * iteratedDeriv 2 f z‖ ≤
      voronovskajaConst r A M / (n : ℝ) ^ 2 := by
  have hn4 : 4 ≤ n := by
    have h3 : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h3
  exact voronovskaja_bound_of_four_le hR hf hM hA hc hr hrA hn4 hz

end Papers.arxiv_1506_07010
