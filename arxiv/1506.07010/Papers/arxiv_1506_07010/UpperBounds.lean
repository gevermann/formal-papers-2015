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

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Upper Bounds for Complex Baskakov–Szász–Durrmeyer Operators

This module formalizes the complex Baskakov–Szász–Durrmeyer operator
$L_n^*(f)(z) = \sum_{k=0}^\infty c_k T_{n,k}(z)$ for functions analytic on $\mathbb{D}_R$ with
exponential-type Taylor coefficient bounds $|c_k| \le M A^k / k!$, and proves quantitative
uniform and simultaneous approximation estimates on compact disks from Sorin G. Gal and
Vijay Gupta, *"Approximation by Complex Baskakov-Szász-Durrmeyer Operators in Compact Disks"*
(`arXiv:1506.07010v1`).

## Main declarations

- `Papers.arxiv_1506_07010.taylorCoeff`: the $k$-th Taylor coefficient $c_k = f^{(k)}(0) / k!$.
- `Papers.arxiv_1506_07010.norm_le_exp_of_taylorCoeff_bound`: exponential growth bound
  $\|f(z)\| \le M e^{A \|z\|}$ from $|c_k| \le M A^k / k!$.
- `Papers.arxiv_1506_07010.starOperator`,
  `Papers.arxiv_1506_07010.starOperator_eq_tsum_rawOperator`: the complex
  Baskakov–Szász–Durrmeyer operator $L_n^*(f)(z) = \sum_{k=0}^\infty c_k T_{n,k}(z)$.
- `Papers.arxiv_1506_07010.upperBoundConst`,
  `Papers.arxiv_1506_07010.summable_upperBoundConst`: the quantitative error constant
  $C_{r,A,M}$.
- `Papers.arxiv_1506_07010.diskNorm_momentDiffPoly_le`: induction bound
  $\|T_{n,k} - e_k\|_r \le \frac{(r+2)(k+1)!}{n} r^{k-1}$.
- `Papers.arxiv_1506_07010.summable_starOperator`,
  `Papers.arxiv_1506_07010.differentiableOn_starOperator`: convergence and analyticity of
  $L_n^*(f)$ on $\mathbb{D}_{1/A}$.
- `Papers.arxiv_1506_07010.starOperator_poly_deg_le_one`: preservation of affine functions.
- `Papers.arxiv_1506_07010.theorem_1_i`, `Papers.arxiv_1506_07010.diskNorm_starOperator_sub_le`,
  `Papers.arxiv_1506_07010.theorem_1_ii`: uniform and $p$-th derivative error bounds on
  $\overline{\mathbb{D}}_r$.

## Source correspondence

- Section 1 (`main.tex`, line 66): `taylorCoeff`, `starOperator`,
  `starOperator_eq_tsum_rawOperator`.
- Section 3, Theorem 1 (`main.tex`, lines 99–176): `norm_le_exp_of_taylorCoeff_bound`,
  `upperBoundConst`, `summable_upperBoundConst`, `diskNorm_momentDiffPoly_le`,
  `summable_starOperator`, `differentiableOn_starOperator`, `theorem_1_i`,
  `diskNorm_starOperator_sub_le`, `theorem_1_ii`.
-/

public section

namespace Papers.arxiv_1506_07010

open Complex Filter Metric Polynomial Set Topology

/-! ### Taylor Coefficients and Exponential-Growth Bound -/

/-- The $k$-th Taylor coefficient $c_k = f^{(k)}(0) / k!$ of a complex function `f` at `0`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

/-- Unfolding lemma for `taylorCoeff`. -/
theorem taylorCoeff_def (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeff f k = (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 := by
  rfl

/-- If `f` is complex differentiable on `Metric.ball 0 R` and its Taylor coefficients at
`0` satisfy `‖taylorCoeff f k‖ ≤ M * A ^ k / k!`, then `‖f z‖ ≤ M * Real.exp (A * ‖z‖)` on
`Metric.ball 0 R`. -/
theorem norm_le_exp_of_taylorCoeff_bound {R M A : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ‖f z‖ ≤ M * Real.exp (A * ‖z‖) := by
  have htaylor : ∑' k : ℕ, taylorCoeff f k * z ^ k = f z := by
    simpa [taylorCoeff_def] using Complex.taylorSeries_eq_on_ball' hz hf
  have hmaj_eq : (fun k : ℕ ↦ M * ((A * ‖z‖) ^ k / (k.factorial : ℝ))) =
      fun k : ℕ ↦ M * A ^ k / (k.factorial : ℝ) * ‖z‖ ^ k := by
    ext k; rw [mul_pow]; ring
  have hsum_maj : Summable (fun k : ℕ ↦ M * A ^ k / (k.factorial : ℝ) * ‖z‖ ^ k) :=
    hmaj_eq ▸ (Real.summable_pow_div_factorial (A * ‖z‖)).mul_left M
  have hterm_le : ∀ k : ℕ, ‖taylorCoeff f k * z ^ k‖ ≤
      M * A ^ k / (k.factorial : ℝ) * ‖z‖ ^ k := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (norm_nonneg z) k)
  have hsum_norm : Summable (fun k : ℕ ↦ ‖taylorCoeff f k * z ^ k‖) :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hexp : M * Real.exp (A * ‖z‖) =
      ∑' k : ℕ, M * A ^ k / (k.factorial : ℝ) * ‖z‖ ^ k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left, hmaj_eq]
  rw [← htaylor, hexp]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_maj)

/-! ### Operator Definition and Quantitative Error Constant -/

/-- The complex Baskakov–Szász–Durrmeyer operator
$L_n^*(f)(z) = \sum_{k=0}^\infty c_k T_{n,k}(z)$. -/
noncomputable def starOperator (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).eval z

/-- Unfolding lemma for `starOperator`. -/
theorem starOperator_def (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    starOperator n f z = ∑' k : ℕ, taylorCoeff f k * (momentPoly n k).eval z := by
  rfl

/-- The quantitative constant $C_{r,A,M} = \frac{M(r+2)}{r} \sum_{k=2}^\infty (k+1)(r A)^k$. -/
noncomputable def upperBoundConst (r A M : ℝ) : ℝ :=
  M * (r + 2) / r * ∑' k : ℕ, if 2 ≤ k then ((k + 1 : ℝ) * (r * A) ^ k) else 0

/-- Unfolding lemma for `upperBoundConst`. -/
theorem upperBoundConst_def (r A M : ℝ) :
    upperBoundConst r A M =
      M * (r + 2) / r * ∑' k : ℕ, if 2 ≤ k then ((k + 1 : ℝ) * (r * A) ^ k) else 0 := by
  rfl

private lemma summable_nat_add_one_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * u ^ k) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [hk0]
  · have hshift : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfac : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * u) atTop (𝓝 u) := by
      have hrew : (fun k : ℕ ↦ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * u) =
          fun k : ℕ ↦ (1 + ((k : ℝ) + 1)⁻¹) * u := by
        ext k; have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring
      rw [hrew]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hshift).mul_const u
    refine summable_of_ratio_norm_eventually_le (r := (u + 1) / 2) (by linarith) ?_
    filter_upwards [hfac.eventually_le_const (by linarith : u < (u + 1) / 2)] with k hk
    have hnn : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) * u ^ m := fun m ↦ by positivity
    rw [Real.norm_of_nonneg (hnn (k + 1)), Real.norm_of_nonneg (hnn k)]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hratio : ((↑(k + 1) : ℝ) + 1) * u ^ (k + 1) =
        ((((k : ℝ) + 2) / ((k : ℝ) + 1)) * u) * (((k : ℝ) + 1) * u ^ k) := by
      rw [pow_succ]; push_cast; field_simp [hk1]; ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right hk (hnn k)

private lemma summable_ite_two_le_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable (fun k : ℕ ↦ if 2 ≤ k then ((k + 1 : ℝ) * u ^ k) else 0) :=
  (summable_nat_add_one_mul_pow hu0 hu1).of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- Summability of the tail series defining `upperBoundConst`. -/
theorem summable_upperBoundConst {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hrA : r * A < 1) :
    Summable (fun k : ℕ ↦ if 2 ≤ k then ((k + 1 : ℝ) * (r * A) ^ k) else 0) :=
  summable_ite_two_le_mul_pow (mul_nonneg hr hA) hrA

/-- Positivity of `upperBoundConst r A M` when `0 < M`, `1 ≤ r`, `0 < A`, and `r * A < 1`. -/
theorem upperBoundConst_pos {r A M : ℝ} (hM : 0 < M) (hr : 1 ≤ r) (hA : 0 < A) (hrA : r * A < 1) :
    0 < upperBoundConst r A M := by
  have hr_pos : 0 < r := by linarith
  have hsum_pos : 0 < ∑' k : ℕ, if 2 ≤ k then ((k + 1 : ℝ) * (r * A) ^ k) else 0 :=
    (summable_upperBoundConst hr_pos.le hA.le hrA).tsum_pos
      (fun k ↦ by split_ifs <;> positivity) 2
      (by simp only [Std.le_refl, ↓reduceIte, Nat.cast_ofNat]; positivity)
  exact mul_pos (by positivity) hsum_pos

/-! ### Polynomial Moment Difference Estimate -/

private lemma diskNorm_zero_fun (r : ℝ) : diskNorm r (0 : ℂ → ℂ) = 0 :=
  le_antisymm (diskNorm_le_of_forall_mem le_rfl fun _ _ ↦ by simp) (diskNorm_nonneg r _)

/-- Closed-disk supremum bound
$\|T_{n,k} - e_k\|_r \le \frac{(r+2)(k+1)!}{n} r^{k-1}$ for $r \ge 1$ and $n \ge 4$. -/
theorem diskNorm_momentDiffPoly_le {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    diskNorm r (fun z ↦ (momentDiffPoly n k).eval z) ≤
      (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := by
  have hr_pos : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 ≤ n := by omega
  cases k with
  | zero =>
    rw [show (fun z ↦ (momentDiffPoly n 0).eval z) = 0 from funext fun _ ↦ by
      simp [momentDiffPoly_zero], diskNorm_zero_fun]
    positivity
  | succ m =>
    induction m with
    | zero =>
      rw [show (fun z ↦ (momentDiffPoly n 1).eval z) = 0 from funext fun _ ↦ by
        simp [momentDiffPoly_one], diskNorm_zero_fun]
      positivity
    | succ m ih =>
      set k := m + 1
      have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      set Dk := diskNorm r (fun z ↦ (momentDiffPoly n k).eval z)
      have hDk_nn : 0 ≤ Dk := diskNorm_nonneg r _
      have hbern : diskNorm r (fun z ↦ (momentDiffPoly n k).derivative.eval z) ≤
          (k : ℝ) / r * Dk :=
        diskNorm_derivative_le_of_natDegree_le (natDegree_momentDiffPoly_le hn1 k) hr_pos
      have hrec : diskNorm r (fun z ↦ (momentDiffPoly n (k + 1)).eval z) ≤
          (r + (r + 2) * (k : ℝ) / (n : ℝ)) * Dk +
            (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k := by
        refine diskNorm_le_of_forall_mem (by positivity) fun z hz ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [momentDiffPoly_eval_succ hn1 k z]
        have h1z : ‖1 + z‖ ≤ 1 + r := by
          calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
            _ ≤ 1 + r := by simp [hz]
        have h2z : ‖2 + z‖ ≤ r + 2 := by
          calc ‖2 + z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
            _ = 2 + ‖z‖ := by norm_num
            _ ≤ r + 2 := by linarith
        have hnz : ‖((n : ℂ) * z + (k : ℂ)) / (n : ℂ)‖ ≤ r + (k : ℝ) / (n : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
          have htri : ‖(n : ℂ) * z + (k : ℂ)‖ ≤ (n : ℝ) * r + (k : ℝ) := by
            calc ‖(n : ℂ) * z + (k : ℂ)‖ ≤ ‖(n : ℂ) * z‖ + ‖(k : ℂ)‖ := norm_add_le _ _
              _ = (n : ℝ) * ‖z‖ + (k : ℝ) := by simp
              _ ≤ (n : ℝ) * r + (k : ℝ) := by gcongr
          calc ‖(n : ℂ) * z + (k : ℂ)‖ / (n : ℝ)
            _ ≤ ((n : ℝ) * r + (k : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right htri hn_pos.le
            _ = r + (k : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
        have ht1 : ‖z * (1 + z) / (n : ℂ) * (momentDiffPoly n k).derivative.eval z‖ ≤
            ((1 + r) * (k : ℝ) / (n : ℝ)) * Dk := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
          have hd_le := (norm_le_diskNorm
            (momentDiffPoly n k).derivative.continuous.continuousOn
            (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz))).trans hbern
          calc ‖z‖ * ‖1 + z‖ / (n : ℝ) * ‖(momentDiffPoly n k).derivative.eval z‖
            _ ≤ r * (1 + r) / (n : ℝ) * ((k : ℝ) / r * Dk) := by gcongr
            _ = ((1 + r) * (k : ℝ) / (n : ℝ)) * Dk := by field_simp [hr_pos.ne', hn_pos.ne']
        have ht2 : ‖((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (momentDiffPoly n k).eval z‖ ≤
            (r + (k : ℝ) / (n : ℝ)) * Dk := by
          rw [norm_mul]
          have hv_le := norm_le_diskNorm (momentDiffPoly n k).continuous.continuousOn
            (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz))
          exact mul_le_mul hnz hv_le (norm_nonneg _) (by positivity)
        have ht3 : ‖(k : ℂ) / (n : ℂ) * z ^ k * (2 + z)‖ ≤
            (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k := by
          rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
          calc (k : ℝ) / (n : ℝ) * ‖z‖ ^ k * ‖2 + z‖
            _ ≤ (k : ℝ) / (n : ℝ) * r ^ k * (r + 2) := by gcongr
            _ = (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k := by ring
        calc ‖z * (1 + z) / (n : ℂ) * (momentDiffPoly n k).derivative.eval z +
              ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (momentDiffPoly n k).eval z +
              (k : ℂ) / (n : ℂ) * z ^ k * (2 + z)‖
          _ ≤ ‖z * (1 + z) / (n : ℂ) * (momentDiffPoly n k).derivative.eval z +
                ((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (momentDiffPoly n k).eval z‖ +
              ‖(k : ℂ) / (n : ℂ) * z ^ k * (2 + z)‖ := norm_add_le _ _
          _ ≤ ‖z * (1 + z) / (n : ℂ) * (momentDiffPoly n k).derivative.eval z‖ +
                ‖((n : ℂ) * z + (k : ℂ)) / (n : ℂ) * (momentDiffPoly n k).eval z‖ +
              ‖(k : ℂ) / (n : ℂ) * z ^ k * (2 + z)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ((1 + r) * (k : ℝ) / (n : ℝ)) * Dk + (r + (k : ℝ) / (n : ℝ)) * Dk +
              (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k := by gcongr
          _ = (r + (r + 2) * (k : ℝ) / (n : ℝ)) * Dk +
              (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k := by ring
      have hstep1 : (r + (r + 2) * (k : ℝ) / (n : ℝ)) * Dk +
            (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k ≤
          (r + (r + 2) * (k : ℝ) / (n : ℝ)) *
            ((r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1)) +
            (r + 2) * (k : ℝ) / (n : ℝ) * r ^ k := by gcongr
      have hstep := hrec.trans hstep1
      have hrk : r ^ k = r ^ (k - 1) * r := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [Nat.add_sub_cancel k 1, hrk]
      have hr2_le : (r + 2) / (n : ℝ) ≤ r := by
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [div_le_iff₀ hn_pos]; nlinarith
      have hfac_ge : (k : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast (Nat.le_succ k).trans (Nat.self_le_factorial (k + 1))
      have hpoly_ineq :
          (r + (r + 2) * (k : ℝ) / (n : ℝ)) * ((k + 1).factorial : ℝ) + r * (k : ℝ) ≤
            ((k + 2).factorial : ℝ) * r := by
        have h1 : r + (r + 2) * (k : ℝ) / (n : ℝ) ≤ r * ((k : ℝ) + 1) := by
          have : (r + 2) * (k : ℝ) / (n : ℝ) = ((r + 2) / (n : ℝ)) * (k : ℝ) := by ring
          rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hfac2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast; ring
        rw [hfac2]; nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1).factorial]
      calc diskNorm r (fun z ↦ (momentDiffPoly n (k + 1)).eval z)
        _ ≤ (r + (r + 2) * (k : ℝ) / (n : ℝ)) *
              ((r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1)) +
              (r + 2) * (k : ℝ) / (n : ℝ) * (r ^ (k - 1) * r) := hstep
        _ = ((r + 2) / (n : ℝ) * r ^ (k - 1)) *
              ((r + (r + 2) * (k : ℝ) / (n : ℝ)) * ((k + 1).factorial : ℝ) + r * (k : ℝ)) := by
            ring
        _ ≤ ((r + 2) / (n : ℝ) * r ^ (k - 1)) * (((k + 2).factorial : ℝ) * r) :=
            mul_le_mul_of_nonneg_left hpoly_ineq (by positivity)
        _ = (r + 2) * ((k + 2).factorial : ℝ) / (n : ℝ) * (r ^ (k - 1) * r) := by ring

/-! ### Convergence, Analyticity, and Affine Reproduction -/

private noncomputable def starMajorant (M r A : ℝ) (k : ℕ) : ℝ :=
  M * ((r + 2) * ((k : ℝ) + 1) + 1) * (r * A) ^ k

private lemma summable_starMajorant {M r A : ℝ} (hr : 1 ≤ r) (hA : 0 < A) (hrA : r * A < 1) :
    Summable (starMajorant M r A) := by
  have hrA0 : 0 ≤ r * A := by positivity
  have hs1 := (summable_nat_add_one_mul_pow hrA0 hrA).mul_left (M * (r + 2))
  have hs2 := (summable_geometric_of_lt_one hrA0 hrA).mul_left M
  convert hs1.add hs2 using 1
  ext k; dsimp only [starMajorant]; ring

private lemma norm_starOperator_term_le {M A r : ℝ} {f : ℂ → ℂ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) {n : ℕ} (hn : 4 ≤ n) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) (k : ℕ) :
    ‖taylorCoeff f k * (momentPoly n k).eval z‖ ≤ starMajorant M r A k := by
  have hr_pos : 0 < r := by linarith
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hdiff_pt : ‖(momentDiffPoly n k).eval z‖ ≤
      (r + 2) * ((k + 1).factorial : ℝ) * r ^ k := by
    have h1 := (norm_le_diskNorm (momentDiffPoly n k).continuous.continuousOn
      (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz))).trans
      (diskNorm_momentDiffPoly_le hr hn k)
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hdiv : (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) ≤
        (r + 2) * ((k + 1).factorial : ℝ) := div_le_self (by positivity) hn1
    have hpow : r ^ (k - 1) ≤ r ^ k := pow_le_pow_right₀ hr (Nat.sub_le k 1)
    calc ‖(momentDiffPoly n k).eval z‖
      _ ≤ (r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1) := h1
      _ ≤ (r + 2) * ((k + 1).factorial : ℝ) * r ^ k := by gcongr
  have hmom_pt : ‖(momentPoly n k).eval z‖ ≤
      ((r + 2) * ((k + 1).factorial : ℝ) + 1) * r ^ k := by
    have heq : (momentPoly n k).eval z = (momentDiffPoly n k).eval z + z ^ k := by
      rw [momentDiffPoly_eval]; ring
    rw [heq]
    calc ‖(momentDiffPoly n k).eval z + z ^ k‖
      _ ≤ ‖(momentDiffPoly n k).eval z‖ + ‖z ^ k‖ := norm_add_le _ _
      _ ≤ (r + 2) * ((k + 1).factorial : ℝ) * r ^ k + r ^ k := by rw [norm_pow]; gcongr
      _ = ((r + 2) * ((k + 1).factorial : ℝ) + 1) * r ^ k := by ring
  have hfac_div : ((r + 2) * ((k + 1).factorial : ℝ) + 1) / (k.factorial : ℝ) ≤
      (r + 2) * ((k : ℝ) + 1) + 1 := by
    have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have h1_le : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    rw [add_div, mul_div_assoc, hfac_succ, mul_div_cancel_right₀ _ hkf_pos.ne']
    have : 1 / (k.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ h1_le hkf_pos.le
    linarith
  have hM_nn : 0 ≤ M := by
    have h0 := (norm_nonneg (taylorCoeff f 0)).trans (hc 0)
    simpa using h0
  rw [norm_mul]
  calc ‖taylorCoeff f k‖ * ‖(momentPoly n k).eval z‖
    _ ≤ (M * A ^ k / (k.factorial : ℝ)) *
          (((r + 2) * ((k + 1).factorial : ℝ) + 1) * r ^ k) :=
        mul_le_mul (hc k) hmom_pt (norm_nonneg _) (by positivity)
    _ = M * (((r + 2) * ((k + 1).factorial : ℝ) + 1) / (k.factorial : ℝ)) * (r * A) ^ k := by
        rw [mul_pow]; ring
    _ ≤ M * ((r + 2) * ((k : ℝ) + 1) + 1) * (r * A) ^ k := by gcongr

/-- For `r ∈ [1, 1 / A)` and `n ≥ 4`, the series defining `starOperator n f z` is summable on
`Metric.closedBall 0 r`. -/
theorem summable_starOperator {M A r : ℝ} {f : ℂ → ℂ} (hA : 0 < A)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r < 1 / A) {n : ℕ} (hn : 4 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Summable (fun k : ℕ ↦ taylorCoeff f k * (momentPoly n k).eval z) :=
  (summable_starMajorant hr hA ((lt_div_iff₀ hA).mp hrA)).of_norm_bounded
    (norm_starOperator_term_le hA hc hr hn hz)

/-- On the open half-plane $\mathrm{Re}(z) > -1/2$, `starOperator n f z` equals
$\sum_{k=0}^\infty c_k L_n(e_k)(z)$ for every $n \ge 1$. -/
theorem starOperator_eq_tsum_rawOperator {n : ℕ} (hn : 1 ≤ n) (f : ℂ → ℂ) {z : ℂ}
    (hz : -(1 / 2 : ℝ) < z.re) :
    starOperator n f z =
      ∑' k : ℕ, taylorCoeff f k * rawOperator n (fun t : ℝ ↦ (t : ℂ) ^ k) z := by
  rw [starOperator_def]
  congr 1 with k
  rw [rawOperator_monomial_eq_momentPoly hn k hz]

/-- For `n ≥ 4`, `starOperator n f` is complex differentiable on `Metric.ball 0 (1 / A)`. -/
theorem differentiableOn_starOperator {M A : ℝ} {f : ℂ → ℂ} (hA0 : 0 < A) (hA1 : A < 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    {n : ℕ} (hn : 4 ≤ n) :
    DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) (1 / A)) := by
  have h1A_gt : 1 < 1 / A := (one_lt_div hA0).mpr hA1
  intro z₀ hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀
  set r : ℝ := max 1 ((‖z₀‖ + 1 / A) / 2)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrA : r < 1 / A := max_lt h1A_gt (by linarith)
  have hrA_lt : r * A < 1 := (lt_div_iff₀ hA0).mp hrA
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hdiff_r : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) r) :=
    differentiableOn_tsum_of_summable_norm (summable_starMajorant hr1 hA0 hrA_lt)
      (fun k ↦ ((differentiable_const _).mul (momentPoly n k).differentiable).differentiableOn)
      Metric.isOpen_ball
      fun k z hz ↦ norm_starOperator_term_le hA0 hc hr1 hn
        (Metric.ball_subset_closedBall hz) k
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

/-- When `f` agrees on `Metric.ball 0 R` (`1 < R`) with a polynomial `P` of degree at most `1`,
`starOperator n f z = P.eval z` for every `z : ℂ`. -/
theorem starOperator_eq_eval_of_eqOn_poly_deg_le_one {R : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    {P : Polynomial ℂ} (hP : P.natDegree ≤ 1)
    (hfP : ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) (n : ℕ) (z : ℂ) :
    starOperator n f z = P.eval z := by
  have heq_nhds : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ P.eval w := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by linarith : 0 < R)] with w hw
    exact hfP w hw
  have htaylor_eq : ∀ k : ℕ, taylorCoeff f k = taylorCoeff (fun w ↦ P.eval w) k := fun k ↦ by
    simp only [taylorCoeff_def, heq_nhds.iteratedDeriv_eq k]
  have hd : ∀ k : ℕ, iteratedDeriv k (fun w ↦ P.eval w) = fun w ↦ (derivative^[k] P).eval w := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      ext w; exact ((derivative^[m] P).hasDerivAt w).deriv
  have hcoeff_zero : ∀ k : ℕ, 2 ≤ k → taylorCoeff f k = 0 := fun k hk ↦ by
    rw [htaylor_eq k, taylorCoeff_def, hd k, Polynomial.iterate_derivative_eq_zero (by omega)]
    simp
  have hd1 : iteratedDeriv 1 (fun w ↦ P.eval w) 0 = P.derivative.eval 0 := by
    rw [iteratedDeriv_one]; exact (P.hasDerivAt 0).deriv
  rw [starOperator_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp only [Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, htaylor_eq, taylorCoeff_def, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, one_mul, momentPoly_zero, eval_one, mul_one, Nat.factorial_one, hd1,
      momentPoly_one n, eval_X]
    have hP_sum := P.as_sum_range' 2 (Nat.lt_succ_of_le hP)
    have hP0 : P.eval 0 = P.coeff 0 := by
      conv_lhs => rw [hP_sum]
      simp [Finset.sum_range_succ]
    have hP1 : P.derivative.eval 0 = P.coeff 1 := by
      conv_lhs => rw [hP_sum]
      simp [Finset.sum_range_succ]
    conv_rhs => rw [hP_sum]
    simp [Finset.sum_range_succ, hP0, hP1, mul_comm]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hcoeff_zero k (by omega), zero_mul]

/-- The operator `starOperator n` reproduces functions agreeing with a polynomial of degree at
most `1` on `Metric.ball 0 R` (`1 < R`) at every point of `Metric.ball 0 R`. -/
theorem starOperator_poly_deg_le_one {R : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    {P : Polynomial ℂ} (hP : P.natDegree ≤ 1)
    (hfP : ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    starOperator n f z = f z := by
  rw [starOperator_eq_eval_of_eqOn_poly_deg_le_one hR hP hfP n z, hfP z hz]

/-! ### Uniform and Simultaneous Quantitative Upper Bounds (Theorem 1) -/

private lemma starOperator_sub_norm_le {R M A r : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r < 1 / A) {n : ℕ} (hn : 4 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖starOperator n f z - f z‖ ≤ upperBoundConst r A M / (n : ℝ) := by
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have hr_pos : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrA_lt : r * A < 1 := (lt_div_iff₀ hA_pos).mp hrA
  have h1AR : 1 / A < R := by
    have hAR : 1 < A * R := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_lt_iff₀ hA_pos]; linarith
  have hzR : z ∈ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball (lt_trans hrA h1AR) hz
  have hsum_star := summable_starOperator hA_pos hc hr hrA hn hz
  have htaylor : ∑' k : ℕ, taylorCoeff f k * z ^ k = f z := by
    simpa [taylorCoeff_def] using Complex.taylorSeries_eq_on_ball' hzR hf
  have hsum_f : Summable (fun k : ℕ ↦ taylorCoeff f k * z ^ k) := by
    refine (summable_starMajorant (M := M) hr hA_pos hrA_lt).of_norm_bounded fun k ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hM0 : 0 ≤ M := hM.le
    have hkf : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    have h1_le : (1 : ℝ) ≤ (r + 2) * ((k : ℝ) + 1) + 1 := by
      have : 0 ≤ (r + 2) * ((k : ℝ) + 1) := by positivity
      linarith
    rw [norm_mul, norm_pow]
    calc ‖taylorCoeff f k‖ * ‖z‖ ^ k
      _ ≤ (M * A ^ k / (k.factorial : ℝ)) * r ^ k :=
          mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg _) hz k) (pow_nonneg (norm_nonneg _) k)
            (mul_nonneg (mul_nonneg hM0 (pow_nonneg hA_pos.le k))
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
      _ = M * (1 / (k.factorial : ℝ)) * (r * A) ^ k := by rw [mul_pow]; ring
      _ ≤ M * ((r + 2) * ((k : ℝ) + 1) + 1) * (r * A) ^ k := by
          have : 1 / (k.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hkf (Nat.cast_nonneg _)
          gcongr; linarith
  have hdiff_eq : starOperator n f z - f z =
      ∑' k : ℕ, taylorCoeff f k * (momentDiffPoly n k).eval z := by
    rw [starOperator_def, ← htaylor, ← hsum_star.tsum_sub hsum_f]
    congr 1 with k; rw [momentDiffPoly_eval]; ring
  let maj : ℕ → ℝ := fun k ↦
    if 2 ≤ k then (M * (r + 2) / r * ((k + 1 : ℝ) * (r * A) ^ k)) / (n : ℝ) else 0
  have hterm_le : ∀ k : ℕ, ‖taylorCoeff f k * (momentDiffPoly n k).eval z‖ ≤ maj k := fun k ↦ by
    dsimp only [maj]
    split_ifs with hk2
    · have hk1 : 1 ≤ k := by omega
      have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hdiff_norm := (norm_le_diskNorm (momentDiffPoly n k).continuous.continuousOn hz).trans
        (diskNorm_momentDiffPoly_le hr hn k)
      have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      have hrk : r ^ (k - 1) = r ^ k / r := by
        rw [eq_div_iff hr_pos.ne']; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [norm_mul]
      calc ‖taylorCoeff f k‖ * ‖(momentDiffPoly n k).eval z‖
        _ ≤ (M * A ^ k / (k.factorial : ℝ)) *
              ((r + 2) * ((k + 1).factorial : ℝ) / (n : ℝ) * r ^ (k - 1)) :=
            mul_le_mul (hc k) hdiff_norm (norm_nonneg _) (by positivity)
        _ = (M * (r + 2) / r * ((k + 1 : ℝ) * (r * A) ^ k)) / (n : ℝ) := by
            rw [hfac_succ, hrk, mul_pow]; field_simp [hkf_pos.ne', hr_pos.ne', hn_pos.ne']
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [momentDiffPoly_zero]
      · simp [momentDiffPoly_one]
  have hsum_maj : Summable maj := by
    have hbase := (summable_ite_two_le_mul_pow (mul_nonneg hr_pos.le hA_pos.le) hrA_lt).mul_left
      (M * (r + 2) / r) |>.div_const (n : ℝ)
    convert hbase using 1; ext k; dsimp only [maj]; split_ifs <;> ring
  have hsum_norm : Summable (fun k : ℕ ↦ ‖taylorCoeff f k * (momentDiffPoly n k).eval z‖) :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [hdiff_eq]
  calc ‖∑' k : ℕ, taylorCoeff f k * (momentDiffPoly n k).eval z‖
    _ ≤ ∑' k : ℕ, ‖taylorCoeff f k * (momentDiffPoly n k).eval z‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, maj k := hsum_norm.tsum_le_tsum hterm_le hsum_maj
    _ = upperBoundConst r A M / (n : ℝ) := by
        rw [upperBoundConst_def, ← tsum_mul_left, ← tsum_div_const]
        congr 1 with k; dsimp only [maj]; split_ifs <;> ring

/-- **Theorem 1(i)**: for $1 \le r < 1/A$, $|z| \le r$, and $n > r + 2$, the series
$L_n^*(f)(z)$ converges and satisfies $|L_n^*(f)(z) - f(z)| \le C_{r,A,M} / n$. -/
theorem theorem_1_i {R M A r : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r < 1 / A) {n : ℕ} (hn : r + 2 < (n : ℝ))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Summable (fun k : ℕ ↦ taylorCoeff f k * (momentPoly n k).eval z) ∧
      ‖starOperator n f z - f z‖ ≤ upperBoundConst r A M / (n : ℝ) := by
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr (by linarith)) hA.1
  have hn4 : 4 ≤ n := by
    have : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨summable_starOperator hA_pos hc hr hrA hn4 hz,
    starOperator_sub_norm_le hR hf hM hA hc hr hrA hn4 hz⟩

/-- Closed-disk supremum bound $\|L_n^*(f) - f\|_r \le C_{r,A,M} / n$ for $n \ge 4$. -/
theorem diskNorm_starOperator_sub_le {R M A r : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrA : r < 1 / A) {n : ℕ} (hn : 4 ≤ n) :
    diskNorm r (fun z ↦ starOperator n f z - f z) ≤ upperBoundConst r A M / (n : ℝ) := by
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr (by linarith)) hA.1
  have hrA_lt : r * A < 1 := (lt_div_iff₀ hA_pos).mp hrA
  exact diskNorm_le_of_forall_mem
    (div_nonneg (upperBoundConst_pos hM hr hA_pos hrA_lt).le (Nat.cast_nonneg n))
    fun _ hz ↦ starOperator_sub_norm_le hR hf hM hA hc hr hrA hn hz

private lemma differentiableOn_iteratedDeriv_openBall {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) R)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_openBall hf k).deriv Metric.isOpen_ball

/-- **Theorem 1(ii)**: for $1 \le r < r_1 < 1/A$, $|z| \le r$, $n > r + 2$, and $p \in \mathbb{N}$,
$\|[L_n^*(f)]^{(p)}(z) - f^{(p)}(z)\| \le \frac{p!\,r_1\,C_{r_1,A,M}}{n (r_1 - r)^{p+1}}$. -/
theorem theorem_1_ii {R M A r r₁ : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hM : 0 < M) (hA : A ∈ Set.Ioo (1 / R) 1)
    (hc : ∀ k : ℕ, ‖taylorCoeff f k‖ ≤ M * A ^ k / (k.factorial : ℝ))
    (hr : 1 ≤ r) (hrr₁ : r < r₁) (hr₁A : r₁ < 1 / A) {n : ℕ} (hn : r + 2 < (n : ℝ))
    (p : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z‖ ≤
      (p.factorial : ℝ) * r₁ * upperBoundConst r₁ A M / ((n : ℝ) * (r₁ - r) ^ (p + 1)) := by
  have hR_pos : 0 < R := by linarith
  have hA_pos : 0 < A := lt_trans (one_div_pos.mpr hR_pos) hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn4 : 4 ≤ n := by
    have : (3 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have h1AR : 1 / A ≤ R := by
    have := (div_lt_iff₀ hR_pos).mp hA.1
    rw [div_le_iff₀ hA_pos]; linarith
  have hdiff_star : DifferentiableOn ℂ (starOperator n f) (Metric.ball (0 : ℂ) (1 / A)) :=
    differentiableOn_starOperator hA_pos hA.2 hc hn4
  have hdiff_f : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (1 / A)) :=
    hf.mono (Metric.ball_subset_ball h1AR)
  have hdiff_sub : DifferentiableOn ℂ (fun w ↦ starOperator n f w - f w)
      (Metric.ball (0 : ℂ) (1 / A)) :=
    hdiff_star.sub hdiff_f
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / A) :=
    Metric.closedBall_subset_ball (lt_trans hrr₁ hr₁A) hz
  have hderiv_sub : iteratedDeriv p (fun w ↦ starOperator n f w - f w) z =
      iteratedDeriv p (starOperator n f) z - iteratedDeriv p f z :=
    iteratedDeriv_sub
      ((hdiff_star.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball))
      ((hdiff_f.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hz_ball))
  have hcont_deriv : ContinuousOn (iteratedDeriv p (fun w ↦ starOperator n f w - f w))
      (Metric.closedBall (0 : ℂ) r) :=
    (differentiableOn_iteratedDeriv_openBall hdiff_sub p).continuousOn.mono
      (Metric.closedBall_subset_ball (lt_trans hrr₁ hr₁A))
  have hcauchy := (norm_le_diskNorm hcont_deriv hz).trans
    (diskNorm_iteratedDeriv_le p (by linarith) hrr₁ hr₁A hdiff_sub)
  have hsub_r1 := diskNorm_starOperator_sub_le hR hf hM hA hc (by linarith) hr₁A hn4
  have hr1_pos : 0 < r₁ := by linarith
  have hpos_den : 0 < r₁ - r := sub_pos.mpr hrr₁
  rw [← hderiv_sub]
  calc ‖iteratedDeriv p (fun w ↦ starOperator n f w - f w) z‖
    _ ≤ (p.factorial : ℝ) * r₁ / (r₁ - r) ^ (p + 1) *
          diskNorm r₁ (fun w ↦ starOperator n f w - f w) := hcauchy
    _ ≤ (p.factorial : ℝ) * r₁ / (r₁ - r) ^ (p + 1) * (upperBoundConst r₁ A M / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsub_r1
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr1_pos.le) (pow_nonneg hpos_den.le _))
    _ = (p.factorial : ℝ) * r₁ * upperBoundConst r₁ A M / ((n : ℝ) * (r₁ - r) ^ (p + 1)) := by
        rw [pow_succ]; field_simp [hn_pos.ne', hpos_den.ne']

end Papers.arxiv_1506_07010
