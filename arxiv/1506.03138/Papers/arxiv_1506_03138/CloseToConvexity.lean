module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiful R. Mondal, Al Dhuain Mohammed,
   "Inclusion of generalized Bessel functions in the Janowski class", arXiv:1506.03138 (v1),
   https://arxiv.org/abs/1506.03138. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1506_03138.JanowskiInclusion

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Half-Plane Inclusions, McCarty Bounds, and Close-to-Convexity of Generalized Bessel Functions

This module formalizes the consequences, derivative inclusions, and close-to-convexity results from
Section 2 of Saiful R. Mondal and Al Dhuain Mohammed, *Inclusion of generalized Bessel functions in
the Janowski class* (`arXiv:1506.03138v1`), under standard Lean axioms: half-plane specializations
for $u_{p,b,c}$, normalized spherical and modified spherical Bessel functions $j_p$ and $i_p$,
McCarty distortion bounds for $i_p$, Janowski Carathéodory inclusion for
$(-4\kappa / c) u'_{p,b,c}$, close-to-convexity of order $(c + 1) / c$ for
$(-4\kappa / c)(u_{p,b,c}(z) - 1)$, counterexamples and repaired statements for the Section 2
discrepancies, and non-degenerate interior witnesses.

## Main declarations

- **Half-plane corollaries, spherical Bessel functions, and McCarty bounds**:
  `re_generalizedBesselU_gt_div_of_nonpos`, `re_generalizedBesselU_gt_one_half`,
  `exists_counterexample_cor_janw_cc_3`, `sphericalBesselNormJ`, `sphericalBesselNormJ_def`,
  `sphericalBesselNormJ_apply`, `modifiedSphericalBesselNormI`, `modifiedSphericalBesselNormI_def`,
  `modifiedSphericalBesselNormI_apply`, `re_sphericalBesselNormJ_gt_one_half`,
  `re_modifiedSphericalBesselNormI_gt_one_half`, `deriv_modifiedSphericalBesselNormI_zero`,
  `modifiedSphericalBesselNormI_norm_le`, `modifiedSphericalBesselNormI_re_ge`,
  `modifiedSphericalBesselNormI_norm_deriv_le`,
  `exists_counterexample_cor_modifiedSphericalBessel_re`.
- **Derivative inclusions, close-to-convexity, and interior witnesses**:
  `neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le`,
  `exists_counterexample_thm_janw_cc_3`,
  `neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_gt`,
  `closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one`,
  `closeToConvexOfOrder_neg_four_mul_div_sub_one`,
  `re_neg_four_mul_div_deriv_generalizedBesselU_gt_one_half`,
  `witness_thm_janw_cc_3`, `witness_thm_janw_cc_4`, `witness_cor_closeToConvex_id`.

## Source correspondence

In `2015-saad-1.tex` (`arXiv:1506.03138v1`, Section 2):
- Lines 239–252 (Corollary 2.1): `re_generalizedBesselU_gt_div_of_nonpos`.
- Lines 275–303 (Corollary 2.2): `re_generalizedBesselU_gt_one_half`,
  `exists_counterexample_cor_janw_cc_3`.
- Lines 305–314 (Corollary 2.3; $j_p$, $i_p$, McCarty bounds): `sphericalBesselNormJ`,
  `modifiedSphericalBesselNormI`, `re_sphericalBesselNormJ_gt_one_half`,
  `re_modifiedSphericalBesselNormI_gt_one_half`, `deriv_modifiedSphericalBesselNormI_zero`,
  `modifiedSphericalBesselNormI_norm_le`, `modifiedSphericalBesselNormI_re_ge`,
  `modifiedSphericalBesselNormI_norm_deriv_le`,
  `exists_counterexample_cor_modifiedSphericalBessel_re`.
- Lines 395–420 (Theorem 2.3):
  `neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le`,
  `exists_counterexample_thm_janw_cc_3`.
- Lines 421–467 (Theorem 2.4, Corollaries 2.4–2.5):
  `neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_gt`,
  `closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one`,
  `closeToConvexOfOrder_neg_four_mul_div_sub_one`,
  `re_neg_four_mul_div_deriv_generalizedBesselU_gt_one_half`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full context on the Section 2 discrepancies:
1. **Corollary 2.2 (lines 275–284)**: For $c \le 0$, $\kappa \ge 1$ fails at
   $(p, b, c, z) = (-1/2, 2, -8, -1/2)$ (`exists_counterexample_cor_janw_cc_3`); amended to
   $\kappa \ge 1 + |c|/2$ (`re_generalizedBesselU_gt_one_half`).
2. **Corollary 2.3 (Eq. (20), line 311)**: Numerator $p + 6 + |z|$ fails at $(p, z) = (-1/2, 1/4)$
   (`exists_counterexample_cor_modifiedSphericalBessel_re`); amended to $4p + 6 + |z|$
   (`modifiedSphericalBesselNormI_re_ge`).
3. **Theorem 2.3 (lines 410–413)**: Omitted factor $c$ in the first term inside the square fails
   at $(p, b, c, A, B, z) = (5, 2, 24, 1/10, -1, 49/50)$ (`exists_counterexample_thm_janw_cc_3`);
   amended by restoring $c$.
4. **Notation notes**: Theorem 2.4 (line 422) prints $a \neq 0$ for $c \neq 0$; lines 436/441 lie
   in a vacuous branch; Corollary 2.4 (line 448) is guarded by `c < -1` to exclude the pole at
   $c = -1$.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_1506_03138

section HalfPlaneAndMcCarty

private lemma besselKappa_ne_neg_nat_of_pos {p b : ℂ} {κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hκ_pos : 0 < κ) :
    ∀ k : ℕ, besselKappa p b ≠ -(k : ℂ) := by
  rw [hκ]; intro k hk
  have hre := congrArg Complex.re hk
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ascPochhammer_eval_pos {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval κ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_complex_norm_ge_one {κ : ℝ} (hκ : 1 ≤ κ) (k : ℕ) :
    1 ≤ ‖(ascPochhammer ℂ k).eval (κ : ℂ)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, norm_mul]
    have hre : 1 ≤ ((κ : ℂ) + (k : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [hre.trans (Complex.re_le_norm _), norm_nonneg ((ascPochhammer ℂ k).eval (κ : ℂ))]

private lemma re_generalizedBesselU_ofReal_le_sum_range {p b c x : ℝ} (hκ : 0 < p + (b + 1) / 2)
    (hcx : 0 < c * x) (N : ℕ) (hN_odd : Odd N)
    (hN_step : c * x / 4 ≤ (N + 1 : ℝ) * (p + (b + 1) / 2 + N)) :
    (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re ≤
      ∑ k ∈ Finset.range N,
        (-c * x / 4) ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval (p + (b + 1) / 2)) := by
  set κ : ℝ := p + (b + 1) / 2
  set r : ℝ := c * x / 4
  have hr_pos : 0 < r := by positivity
  let f : ℕ → ℝ := fun k ↦ (-r) ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval κ)
  have hsum : HasSum f (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re := by
    simpa [f, r, κ, neg_div, neg_mul] using hasSum_generalizedBesselU_ofReal_re hκ c x
  have hsplit := hsum.summable.sum_add_tsum_nat_add N
  rw [hsum.tsum_eq] at hsplit
  have hs_shift : Summable (fun k ↦ f (k + N)) := (summable_nat_add_iff N).mpr hsum.summable
  have hs_even : Summable (fun m ↦ f (2 * m + N)) :=
    hs_shift.comp_injective (mul_right_injective₀ two_ne_zero)
  have hs_odd : Summable (fun m ↦ f (2 * m + 1 + N)) :=
    hs_shift.comp_injective (fun _ _ h ↦ by omega)
  have hpair : ∀ m : ℕ, f (2 * m + N) + f (2 * m + 1 + N) ≤ 0 := fun m ↦ by
    set k : ℕ := 2 * m + N
    have hP_pos : 0 < (k ! : ℝ) * (ascPochhammer ℝ k).eval κ :=
      mul_pos (Nat.cast_pos.mpr k.factorial_pos) (ascPochhammer_eval_pos hκ k)
    have hfk_neg : f k ≤ 0 := by
      rw [show f k = -(r ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval κ)) by
        dsimp [f]; rw [((even_two_mul m).add_odd hN_odd).neg_pow, neg_div]]
      exact neg_nonpos.mpr (div_nonneg (pow_nonneg hr_pos.le k) hP_pos.le)
    have hstep_pos : 0 < ((k + 1 : ℕ) : ℝ) * (κ + k) :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hfk1 : f (k + 1) = -r / (((k + 1 : ℕ) : ℝ) * (κ + k)) * f k := by
      dsimp only [f]; rw [pow_succ, Nat.factorial_succ, ascPochhammer_succ_eval]
      push_cast; field_simp [hP_pos.ne', hstep_pos.ne']
    change f k + f (2 * m + 1 + N) ≤ 0
    rw [show 2 * m + 1 + N = k + 1 by omega, hfk1,
      show f k + -r / (((k + 1 : ℕ) : ℝ) * (κ + k)) * f k =
        (1 - r / (((k + 1 : ℕ) : ℝ) * (κ + k))) * f k by ring]
    have hle_step : r ≤ ((k + 1 : ℕ) : ℝ) * (κ + k) := hN_step.trans
      (mul_le_mul (by exact_mod_cast Nat.succ_le_succ (show N ≤ k by omega))
        (by linarith [show (N : ℝ) ≤ k by exact_mod_cast (show N ≤ k by omega)])
        (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hstep_pos).mpr hle_step))
      hfk_neg
  have htail : ∑' k, f (k + N) ≤ 0 := by
    rw [← (tsum_even_add_odd (f := fun k ↦ f (k + N)) hs_even hs_odd), ← hs_even.tsum_add hs_odd]
    exact tsum_nonpos hpair
  have hsum_eq : ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range N,
      (-c * x / 4) ^ k / ((k ! : ℝ) * (ascPochhammer ℝ k).eval (p + (b + 1) / 2)) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp [f, r, κ]; ring
  linarith

private lemma re_generalizedBesselU_gt_one_half_of_norm_c_le_one {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hκ_ge : 1 ≤ κ) (hc : |c| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (generalizedBesselU p b (c : ℂ) z).re := by
  have hκ_pos : 0 < κ := by linarith
  let g : ℕ → ℂ := fun k ↦
    ((-1 : ℂ) ^ k * (c : ℂ) ^ k / (4 ^ k * (ascPochhammer ℂ k).eval (besselKappa p b))) *
      (z ^ k / (k ! : ℂ))
  have hsum := hasSum_generalizedBesselU (besselKappa_ne_neg_nat_of_pos hκ hκ_pos) (c : ℂ) z
  change HasSum g (generalizedBesselU p b (c : ℂ) z) at hsum
  have hsplit := hsum.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hsum.tsum_eq] at hsplit
  have hsub : generalizedBesselU p b (c : ℂ) z - 1 = ∑' k : ℕ, g (k + 1) := by
    rw [← show g 0 = 1 by simp [g]]; exact (eq_sub_of_add_eq' hsplit).symm
  have hs_shift : Summable (fun k : ℕ ↦ g (k + 1)) := (summable_nat_add_iff 1).mpr hsum.summable
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)
  have hle_term : ∀ k : ℕ, ‖g (k + 1)‖ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by
    have hpoch : 1 ≤ ‖(ascPochhammer ℂ (k + 1)).eval (besselKappa p b)‖ := by
      rw [hκ]; exact ascPochhammer_complex_norm_ge_one hκ_ge (k + 1)
    have hpos_poch : 0 < ‖(ascPochhammer ℂ (k + 1)).eval (besselKappa p b)‖ :=
      lt_of_lt_of_le zero_lt_one hpoch
    have hfac_pos : (0 : ℝ) < ((k + 1)! : ℝ) := by exact_mod_cast (k + 1).factorial_pos
    dsimp only [g]
    rw [norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast,
      show ‖(4 : ℂ) ^ (k + 1) * (ascPochhammer ℂ (k + 1)).eval (besselKappa p b)‖ =
        (4 : ℝ) ^ (k + 1) * ‖(ascPochhammer ℂ (k + 1)).eval (besselKappa p b)‖ by
        rw [norm_mul, norm_pow, Complex.norm_ofNat], div_mul_div_comm, div_le_iff₀ (by positivity)]
    have hcz : |c| ^ (k + 1) * ‖z‖ ^ (k + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg c) hc) (by positivity)).trans
        (by simpa using pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
    have hden : (4 : ℝ) ^ (k + 1) ≤
        4 ^ (k + 1) * ‖(ascPochhammer ℂ (k + 1)).eval (besselKappa p b)‖ * ((k + 1)! : ℝ) :=
      (le_mul_of_one_le_right (by positivity) hpoch).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (k + 1).factorial_pos))
    calc |c| ^ (k + 1) * ‖z‖ ^ (k + 1) ≤ 1 := hcz
      _ = (1 / 4 : ℝ) ^ (k + 1) * 4 ^ (k + 1) := by rw [← mul_pow]; norm_num
      _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k * 4 ^ (k + 1) := by rw [pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hnorm_le : ‖generalizedBesselU p b (c : ℂ) z - 1‖ ≤ 1 / 3 := by
    rw [hsub]
    calc ‖∑' k : ℕ, g (k + 1)‖ ≤ ∑' k : ℕ, ‖g (k + 1)‖ := norm_tsum_le_tsum_norm hs_shift.norm
      _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := hs_shift.norm.tsum_le_tsum hle_term hgeom
      _ = 1 / 3 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have h1 := Complex.re_le_norm (1 - generalizedBesselU p b (c : ℂ) z)
  rw [norm_sub_rev] at h1
  have hre : 1 - (generalizedBesselU p b (c : ℂ) z).re ≤ 1 / 3 := by
    simpa [Complex.sub_re, Complex.one_re] using h1.trans hnorm_le
  linarith

/-- **Half-plane inclusion for $u_{p,b,c}$ when $c \le 0$ and $2 + c^2 \le 2\kappa$**:
for complex parameters $p, b \in \mathbb{C}$ and real parameters $c, \kappa \in \mathbb{R}$ with
$\kappa = p + (b + 1) / 2$, $\mathrm{Re}\, u_{p,b,c}(z) > c / (c - 1)$ on `Metric.ball 0 1`. -/
theorem re_generalizedBesselU_gt_div_of_nonpos {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hc : c ≤ 0) (hκ_ge : 2 + c ^ 2 ≤ 2 * κ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c / (c - 1) < (generalizedBesselU p b (c : ℂ) z).re := by
  by_cases hcsq : 1 / 2 ≤ c ^ 2
  · have hc1_neg : c - 1 < 0 := by linarith
    have hc1_ne : c - 1 ≠ 0 := hc1_neg.ne
    have h1c_pos : 0 < 1 - c := by linarith
    have hκ1_nn : 0 ≤ κ - 1 := by linarith [sq_nonneg c]
    let A : ℝ := -(c + 1) / (c - 1)
    have hA_gt : -1 < A := by dsimp only [A]; rw [lt_div_iff_of_neg hc1_neg]; linarith
    have hA_le : A ≤ 1 := by dsimp only [A]; rw [div_le_iff_of_neg hc1_neg]; linarith
    have hsqrt_le : -1 ≤ 3 - 2 * Real.sqrt 2 := by
      have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
    have hAm1 : A + (-1 : ℝ) = -2 * c / (c - 1) := by dsimp only [A]; field_simp [hc1_ne]; ring
    have hAp1 : A - (-1 : ℝ) = -2 / (c - 1) := by dsimp only [A]; field_simp [hc1_ne]; ring
    have hguard : (1 / 2 : ℝ) * (A - (-1)) * (1 - (-1)) * c ^ 2 ≤
        |2 * (κ - 1) * (1 - (-1)) * (A + (-1)) * c +
          (1 + (-1 : ℝ)) ^ 2 * (1 + A) * c| := by
      rw [hAm1, hAp1]
      have hdiv : 0 ≤ -2 * c / (c - 1) * c := by
        rw [show -2 * c / (c - 1) * c = 2 * c ^ 2 / (1 - c) by
          field_simp [hc1_ne, h1c_pos.ne']; ring]
        exact div_nonneg (by positivity) h1c_pos.le
      have hnn : 0 ≤ 2 * (κ - 1) * (1 - (-1 : ℝ)) * (-2 * c / (c - 1)) * c := by
        nlinarith [show 0 ≤ 2 * (κ - 1) * (1 - (-1 : ℝ)) by linarith]
      rw [show (1 + (-1 : ℝ)) ^ 2 * (1 + A) * c = 0 by ring, add_zero, abs_of_nonneg hnn,
        show 2 * (κ - 1) * (1 - (-1 : ℝ)) * (-2 * c / (c - 1)) * c =
          8 * (κ - 1) * c ^ 2 / (1 - c) by field_simp [hc1_ne, h1c_pos.ne']; ring,
        show (1 / 2 : ℝ) * (-2 / (c - 1)) * (1 - (-1)) * c ^ 2 = 2 * c ^ 2 / (1 - c) by
          field_simp [hc1_ne, h1c_pos.ne']; ring, div_le_div_iff_of_pos_right h1c_pos]
      nlinarith [sq_nonneg c]
    have hineq : ((1 - A ^ 2) * (1 - (-1 : ℝ) ^ 2) / (16 * (A - (-1)) ^ 2)) * c ^ 2 ≤
        (κ - 1) ^ 2 + (κ - 1) * (1 + (-1 : ℝ)) / (1 - (-1)) -
          |((κ - 1) * (A + (-1)) / (2 * (A - (-1)))) * c +
            ((1 + (-1 : ℝ)) ^ 2 * (1 + A) / (4 * (1 - (-1)) * (A - (-1)))) * c| := by
      rw [hAm1, hAp1, show ((κ - 1) * (-2 * c / (c - 1)) / (2 * (-2 / (c - 1)))) * c +
          ((1 + (-1 : ℝ)) ^ 2 * (1 + A) / (4 * (1 - (-1)) * (-2 / (c - 1)))) * c =
          (κ - 1) * c ^ 2 / 2 by field_simp [hc1_ne]; ring,
        abs_of_nonneg (by positivity)]
      norm_num; nlinarith [sq_nonneg c]
    have hmem := generalizedBesselU_mem_janowskiCaratheodory_of_le' hκ le_rfl hsqrt_le hA_gt hA_le
      (by norm_num; linarith [sq_nonneg c]) (Or.inl ⟨hguard, hineq⟩)
    have hre := ((re_gt_of_isJanowskiCaratheodory_neg_one hA_gt hA_le).mp hmem).2.2 z hz
    rw [show (1 - A) / 2 = c / (c - 1) by dsimp only [A]; field_simp [hc1_ne]; ring] at hre
    exact hre
  · have hc_abs : |c| ≤ 1 := by nlinarith [sq_abs c, abs_nonneg c]
    have hdiv_le : c / (c - 1) ≤ 1 / 2 := by
      have := (abs_le.mp hc_abs).1; rw [div_le_iff_of_neg (by linarith)]; linarith
    exact hdiv_le.trans_lt
      (re_generalizedBesselU_gt_one_half_of_norm_c_le_one hκ (by linarith [sq_nonneg c]) hc_abs hz)

/-- **Repaired half-plane inclusion for $u_{p,b,c}$**: for complex parameters $p, b \in \mathbb{C}$
and real parameters $c, \kappa \in \mathbb{R}$ with $\kappa = p + (b + 1) / 2 \ge 1 + |c| / 2$,
$\mathrm{Re}\, u_{p,b,c}(z) > 1 / 2$ on `Metric.ball 0 1`. -/
theorem re_generalizedBesselU_gt_one_half {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hκ_ge : 1 + |c| / 2 ≤ κ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (generalizedBesselU p b (c : ℂ) z).re := by
  have hsqrt_le : -1 ≤ 3 - 2 * Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
  have hguard : (1 / 2 : ℝ) * ((0 : ℝ) - (-1)) * (1 - (-1)) * c ^ 2 ≤
      |2 * (κ - 1) * (1 - (-1)) * ((0 : ℝ) + (-1)) * c +
        (1 + (-1 : ℝ)) ^ 2 * (1 + 0) * c| := by
    rw [show (1 + (-1 : ℝ)) ^ 2 * (1 + 0) * c = 0 by ring, add_zero,
      show 2 * (κ - 1) * (1 - (-1 : ℝ)) * ((0 : ℝ) + (-1)) * c =
        -(4 * (κ - 1)) * c by ring,
      abs_mul, abs_neg, abs_of_nonneg (by linarith [abs_nonneg c]),
      show (1 / 2 : ℝ) * ((0 : ℝ) - (-1)) * (1 - (-1)) * c ^ 2 = |c| ^ 2 by rw [sq_abs]; ring]
    nlinarith [abs_nonneg c]
  have hineq : ((1 - (0 : ℝ) ^ 2) * (1 - (-1 : ℝ) ^ 2) / (16 * ((0 : ℝ) - (-1)) ^ 2)) * c ^ 2 ≤
      (κ - 1) ^ 2 + (κ - 1) * (1 + (-1 : ℝ)) / (1 - (-1)) -
        |((κ - 1) * ((0 : ℝ) + (-1)) / (2 * ((0 : ℝ) - (-1)))) * c +
          ((1 + (-1 : ℝ)) ^ 2 * (1 + 0) / (4 * (1 - (-1)) * ((0 : ℝ) - (-1)))) * c| := by
    rw [show ((κ - 1) * ((0 : ℝ) + (-1)) / (2 * ((0 : ℝ) - (-1)))) * c +
        ((1 + (-1 : ℝ)) ^ 2 * (1 + 0) / (4 * (1 - (-1)) * ((0 : ℝ) - (-1)))) * c =
        -((κ - 1) / 2) * c by ring,
      abs_mul, abs_neg, abs_of_nonneg (by linarith [abs_nonneg c])]
    norm_num; nlinarith [abs_nonneg c]
  have hmem := generalizedBesselU_mem_janowskiCaratheodory_of_le' (A := 0) (B := -1) hκ
    le_rfl hsqrt_le (by norm_num) (by norm_num)
    (by norm_num; linarith [abs_nonneg c]) (Or.inl ⟨hguard, hineq⟩)
  have hre := ((re_gt_of_isJanowskiCaratheodory_neg_one (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) ≤ 1)).mp hmem).2.2 z hz
  norm_num at hre; exact hre

/-- **Counterexample to the unadjusted `c ≤ 0` half-plane bound under `1 ≤ κ` alone**: for
`p = -1/2`, `b = 2` (`κ = 1`), and `c = -8`, at `z = -1/2 ∈ Metric.ball 0 1` one has
`(generalizedBesselU p b c z).re ≤ 1/4 < 1/2`. -/
theorem exists_counterexample_cor_janw_cc_3 :
    ∃ p b c : ℝ, c ≤ 0 ∧ 1 ≤ p + (b + 1) / 2 ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1, (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z).re < 1 / 2 := by
  refine ⟨-1 / 2, 2, -8, by norm_num, by norm_num, (-1 / 2 : ℝ), by norm_num, ?_⟩
  have hle := re_generalizedBesselU_ofReal_le_sum_range (p := -1 / 2) (b := 2) (c := -8)
    (x := -1 / 2) (by norm_num) (by norm_num) 3 (by decide) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ascPochhammer_zero, ascPochhammer_succ_eval, Polynomial.eval_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two] at hle
  norm_num at hle ⊢; linarith

/-- Normalized spherical Bessel function $j_p(z) = u_{p,2,1}(z)$. -/
noncomputable def sphericalBesselNormJ (p z : ℂ) : ℂ := generalizedBesselU p 2 1 z

/-- Definitional formula for `sphericalBesselNormJ` as a function `ℂ → ℂ`. -/
theorem sphericalBesselNormJ_def (p : ℂ) :
    sphericalBesselNormJ p = generalizedBesselU p 2 1 := by ext z; rw [sphericalBesselNormJ]

/-- Pointwise evaluation formula for `sphericalBesselNormJ`. -/
@[simp, grind =] theorem sphericalBesselNormJ_apply (p z : ℂ) :
    sphericalBesselNormJ p z = generalizedBesselU p 2 1 z := by rw [sphericalBesselNormJ]

/-- Normalized modified spherical Bessel function $i_p(z) = u_{p,2,-1}(z)$. -/
noncomputable def modifiedSphericalBesselNormI (p z : ℂ) : ℂ := generalizedBesselU p 2 (-1) z

/-- Definitional formula for `modifiedSphericalBesselNormI` as a function `ℂ → ℂ`. -/
theorem modifiedSphericalBesselNormI_def (p : ℂ) :
    modifiedSphericalBesselNormI p = generalizedBesselU p 2 (-1) := by
  ext z; rw [modifiedSphericalBesselNormI]

/-- Pointwise evaluation formula for `modifiedSphericalBesselNormI`. -/
@[simp, grind =] theorem modifiedSphericalBesselNormI_apply (p z : ℂ) :
    modifiedSphericalBesselNormI p z = generalizedBesselU p 2 (-1) z := by
  rw [modifiedSphericalBesselNormI]

/-- For `0 ≤ p` and `z ∈ Metric.ball (0 : ℂ) 1`, `1 / 2 < (sphericalBesselNormJ (p : ℂ) z).re`. -/
theorem re_sphericalBesselNormJ_gt_one_half {p : ℝ} (hp : 0 ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (1 / 2 : ℝ) < (sphericalBesselNormJ (p : ℂ) z).re := by
  have hκ : besselKappa (p : ℂ) (2 : ℂ) = ((p + 3 / 2 : ℝ) : ℂ) := by
    rw [besselKappa_apply]; push_cast; ring
  simpa [sphericalBesselNormJ_apply] using
    re_generalizedBesselU_gt_one_half (c := 1) hκ (by norm_num; linarith) hz

/-- For `-1 / 2 ≤ p` and `z ∈ Metric.ball (0 : ℂ) 1`,
`1 / 2 < (modifiedSphericalBesselNormI (p : ℂ) z).re`. -/
theorem re_modifiedSphericalBesselNormI_gt_one_half {p : ℝ} (hp : -1 / 2 ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (modifiedSphericalBesselNormI (p : ℂ) z).re := by
  have hκ : besselKappa (p : ℂ) (2 : ℂ) = ((p + 3 / 2 : ℝ) : ℂ) := by
    rw [besselKappa_apply]; push_cast; ring
  simpa [modifiedSphericalBesselNormI_apply] using
    re_generalizedBesselU_gt_one_half_of_norm_c_le_one (c := -1) hκ (by linarith) (by norm_num) hz

/-- Derivative at the origin of `modifiedSphericalBesselNormI`: for `-1 / 2 ≤ p`,
`deriv (modifiedSphericalBesselNormI (p : ℂ)) 0 = 1 / (4 * (p : ℂ) + 6)`. -/
theorem deriv_modifiedSphericalBesselNormI_zero {p : ℝ} (hp : -1 / 2 ≤ p) :
    deriv (modifiedSphericalBesselNormI (p : ℂ)) 0 = 1 / (4 * (p : ℂ) + 6) := by
  have hκ : besselKappa (p : ℂ) (2 : ℂ) = ((p + 3 / 2 : ℝ) : ℂ) := by
    rw [besselKappa_apply]; push_cast; ring
  rw [modifiedSphericalBesselNormI_def,
    deriv_generalizedBesselU_zero (besselKappa_ne_neg_nat_of_pos hκ (by linarith)) (-1), hκ]
  push_cast; ring

private lemma mccarty_bounds {P : ℂ → ℂ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1)) (hP0 : P 0 = 1)
    (hP'0 : deriv P 0 = (a : ℂ)) (hP_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 2 : ℝ) < (P z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖P z‖ ≤ (1 + a * ‖z‖) / (1 - ‖z‖ ^ 2) ∧
      (1 + a * ‖z‖) / (1 + 2 * a * ‖z‖ + ‖z‖ ^ 2) ≤ (P z).re ∧
      ‖deriv P z‖ ≤ ((2 * (P z).re - 1) / (1 - ‖z‖ ^ 2)) *
        ((a * ‖z‖ ^ 2 + 2 * ‖z‖ + a) / (‖z‖ ^ 2 + 2 * a * ‖z‖ + 1)) := by
  have hP_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, P w ≠ 0 := fun w hw h0 ↦ by
    have := hP_re w hw; rw [h0, Complex.zero_re] at this; linarith
  let q₀ : ℂ → ℂ := fun w ↦ (P w)⁻¹ - 1
  have hq₀_diff : DifferentiableOn ℂ q₀ (Metric.ball 0 1) :=
    (hP_diff.inv hP_ne).sub (differentiableOn_const 1)
  have hq₀0 : q₀ 0 = 0 := by simp [q₀, hP0]
  have hq₀_schwarz : Complex.IsSchwarzMap q₀ := Complex.isSchwarzMap_iff.mpr ⟨hq₀_diff,
    fun w hw ↦ mem_ball_zero_iff.mpr
      (Complex.re_gt_half_iff_norm_inv_sub_one_lt_one.mp (hP_re w hw)).2, hq₀0⟩
  have hderiv_q₀0 : deriv q₀ 0 = -(a : ℂ) := by
    have hP_at : HasDerivAt P (a : ℂ) 0 := by
      rw [← hP'0]
      exact (hP_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hq_at : HasDerivAt q₀ (-(a : ℂ) / (P 0) ^ 2) 0 :=
      (hP_at.inv (by rw [hP0]; exact one_ne_zero)).sub_const 1
    simpa [hP0] using hq_at.deriv
  let phi : ℂ → ℂ := dslope q₀ 0
  have hφ_diff : DifferentiableOn ℂ phi (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hq₀_diff
  have hφ0 : phi 0 = -(a : ℂ) := by dsimp only [phi]; rw [dslope_same, hderiv_q₀0]
  have hφ_lt_one : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖phi w‖ < 1 := fun w hw ↦ by
    have hle := hq₀_schwarz.norm_dslope_le_one hw
    by_contra hlt; push Not at hlt
    have heq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hφ_diff hw
      (fun ξ hξ ↦ (hq₀_schwarz.norm_dslope_le_one hξ).trans hlt) (mem_ball_self one_pos)
    change ‖phi 0‖ = ‖phi w‖ at heq
    rw [hφ0, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le] at heq; linarith
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hφ_diff
    (fun w hw ↦ mem_ball_zero_iff.mpr (hφ_lt_one w hw)) hz (mem_ball_self one_pos)
  rw [TauCeti.pseudoHyperbolicExpr_zero_right, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    hφ0, map_neg, Complex.conj_ofReal] at hsp
  have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have h1aφ : 1 + (a : ℂ) * phi z ≠ 0 := by
    have hlt : ‖-(a : ℂ) * phi z‖ < 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      exact (mul_le_of_le_one_right ha0.le (hφ_lt_one z hz).le).trans_lt ha1
    simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  set u : ℂ := (phi z - -(a : ℂ)) / (1 - -(a : ℂ) * phi z)
  have hu_norm : ‖u‖ ≤ ‖z‖ := by simpa [u, norm_div] using hsp
  have h1au : 1 - (a : ℂ) * u ≠ 0 := by
    have hlt : ‖(a : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      exact (mul_le_of_le_one_right ha0.le (hu_norm.trans hr_lt.le)).trans_lt ha1
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hφ_eq_u : phi z = (u - (a : ℂ)) / (1 - (a : ℂ) * u) := by
    have hu_mul : u * (1 + (a : ℂ) * phi z) = phi z + (a : ℂ) := by
      dsimp only [u]; rw [show (phi z - -(a : ℂ)) / (1 - -(a : ℂ) * phi z) =
        (phi z + (a : ℂ)) / (1 + (a : ℂ) * phi z) by simp [sub_eq_add_neg],
        div_mul_cancel₀ _ h1aφ]
    exact eq_div_of_mul_eq h1au (by linear_combination -hu_mul)
  have h1r2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hφ_bound : ‖phi z‖ ≤ (‖z‖ + a) / (1 + a * ‖z‖) := by
    have hns_ineq : (1 + a * ‖z‖) ^ 2 * Complex.normSq (u - (a : ℂ)) ≤
        (‖z‖ + a) ^ 2 * Complex.normSq (1 - (a : ℂ) * u) := by
      have hid : (‖z‖ + a) ^ 2 * Complex.normSq (1 - (a : ℂ) * u) -
          (1 + a * ‖z‖) ^ 2 * Complex.normSq (u - (a : ℂ)) =
          (1 - a ^ 2) * (2 * a * (1 - ‖z‖ ^ 2) * (‖z‖ + u.re) +
            (1 + a ^ 2 + 2 * a * ‖z‖) * (‖z‖ ^ 2 - Complex.normSq u)) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
        ring
      have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
      have hre_lb : 0 ≤ ‖z‖ + u.re := by
        have := (abs_le.mp ((Complex.abs_re_le_norm u).trans hu_norm)).1; linarith
      have hns_lb : 0 ≤ ‖z‖ ^ 2 - Complex.normSq u := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
      have hprod : 0 ≤ (1 - a ^ 2) * (2 * a * (1 - ‖z‖ ^ 2) * (‖z‖ + u.re) +
          (1 + a ^ 2 + 2 * a * ‖z‖) * (‖z‖ ^ 2 - Complex.normSq u)) :=
        mul_nonneg h1a2 (add_nonneg (mul_nonneg (by positivity) hre_lb)
          (mul_nonneg (by positivity) hns_lb))
      linarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns_ineq
    have hsq : ‖phi z‖ ^ 2 ≤ ((‖z‖ + a) / (1 + a * ‖z‖)) ^ 2 := by
      rw [hφ_eq_u, norm_div, div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr h1au)) (by positivity)]
      linarith
    nlinarith [norm_nonneg (phi z),
      div_nonneg (by positivity : 0 ≤ ‖z‖ + a) (by positivity : 0 ≤ 1 + a * ‖z‖)]
  have hq₀_eq_mul : ∀ w : ℂ, q₀ w = w * phi w := fun w ↦ by
    have h := sub_smul_dslope q₀ 0 w; rw [sub_zero, smul_eq_mul, hq₀0, sub_zero] at h; exact h.symm
  let ρ : ℝ := ‖z‖ * (‖z‖ + a) / (1 + a * ‖z‖)
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; rw [div_lt_one (by positivity)]; nlinarith
  have hq₀_bound : ‖q₀ z‖ ≤ ρ := by
    rw [hq₀_eq_mul z, norm_mul, show ρ = ‖z‖ * ((‖z‖ + a) / (1 + a * ‖z‖)) by dsimp [ρ]; ring]
    exact mul_le_mul_of_nonneg_left hφ_bound hr_nn
  have h1q_ne : 1 + q₀ z ≠ 0 := fun h0 ↦ by
    have : ‖q₀ z‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith [hq₀_bound.trans_lt hρ_lt]
  have hP_inv : P z = (1 + q₀ z)⁻¹ := by dsimp only [q₀]; rw [add_sub_cancel, inv_inv]
  have h1q_lb : (1 - ‖z‖ ^ 2) / (1 + a * ‖z‖) ≤ ‖1 + q₀ z‖ := by
    rw [show (1 - ‖z‖ ^ 2) / (1 + a * ‖z‖) = 1 - ρ by
      dsimp only [ρ]; field_simp [show 1 + a * ‖z‖ ≠ 0 by positivity]; ring]
    have htri := norm_sub_le (1 + q₀ z) (q₀ z)
    rw [add_sub_cancel_right, norm_one] at htri; linarith
  have hbound1 : ‖P z‖ ≤ (1 + a * ‖z‖) / (1 - ‖z‖ ^ 2) := by
    rw [hP_inv, norm_inv,
      show (1 + a * ‖z‖) / (1 - ‖z‖ ^ 2) = ((1 - ‖z‖ ^ 2) / (1 + a * ‖z‖))⁻¹ by field_simp]
    exact inv_anti₀ (div_pos h1r2_pos (by positivity)) h1q_lb
  have hbound2 : (1 + a * ‖z‖) / (1 + 2 * a * ‖z‖ + ‖z‖ ^ 2) ≤ (P z).re := by
    rw [hP_inv, Complex.inv_re, show (1 + a * ‖z‖) / (1 + 2 * a * ‖z‖ + ‖z‖ ^ 2) = (1 + ρ)⁻¹ by
        dsimp only [ρ]; field_simp [show 1 + a * ‖z‖ ≠ 0 by positivity]; ring,
      le_div_iff₀ (Complex.normSq_pos.mpr h1q_ne), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have hid : (1 + (q₀ z).re) * (1 + ρ) - Complex.normSq (1 + q₀ z) =
        (ρ - ‖q₀ z‖) * (1 + ‖q₀ z‖) + (1 - ρ) * (‖q₀ z‖ - (q₀ z).re) := by
      rw [show (ρ - ‖q₀ z‖) * (1 + ‖q₀ z‖) + (1 - ρ) * (‖q₀ z‖ - (q₀ z).re) =
          ρ + ρ * (q₀ z).re - (q₀ z).re - ‖q₀ z‖ ^ 2 by ring, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, zero_add]; ring
    have hnonneg : 0 ≤ (ρ - ‖q₀ z‖) * (1 + ‖q₀ z‖) + (1 - ρ) * (‖q₀ z‖ - (q₀ z).re) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hq₀_bound) (by positivity))
        (mul_nonneg (sub_nonneg.mpr hρ_lt.le) (sub_nonneg.mpr (Complex.re_le_norm _)))
    rw [show (1 + q₀ z).re = 1 + (q₀ z).re by simp]; linarith
  have hq'_at : HasDerivAt q₀ (phi z + z * deriv phi z) z := by
    have hev : q₀ =ᶠ[𝓝 z] fun w ↦ w * phi w := Eventually.of_forall hq₀_eq_mul
    simpa using (((hasDerivAt_id' z).fun_mul
      ((hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).congr_of_eventuallyEq hev)
  have hP_deriv : deriv P z = -(phi z + z * deriv phi z) / (1 + q₀ z) ^ 2 := by
    have hev : P =ᶠ[𝓝 z] fun w ↦ (1 + q₀ w)⁻¹ := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hz) fun w _ ↦ by dsimp only [q₀]; rw [add_sub_cancel, inv_inv]
    exact (((hq'_at.const_add 1).inv h1q_ne).congr_of_eventuallyEq hev).deriv
  have h2re_sub : 2 * (P z).re - 1 = (1 - ‖q₀ z‖ ^ 2) / ‖1 + q₀ z‖ ^ 2 := by
    rw [hP_inv, Complex.inv_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      show (1 + q₀ z).re = 1 + (q₀ z).re by simp]
    have hns_1q : Complex.normSq (1 + q₀ z) = 1 + 2 * (q₀ z).re + Complex.normSq (q₀ z) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, zero_add]; ring
    field_simp [(Complex.normSq_pos.mpr h1q_ne).ne']; linarith
  have h1phi2_pos : 0 < 1 - ‖phi z‖ ^ 2 := by nlinarith [norm_nonneg (phi z), hφ_lt_one z hz]
  have hsp_deriv : ‖deriv phi z‖ ≤ (1 - ‖phi z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    have h := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff
      (fun w hw ↦ mem_ball_zero_iff.mpr (hφ_lt_one w hw)) hz
    rw [div_le_div_iff₀ h1phi2_pos h1r2_pos, one_mul] at h; rwa [le_div_iff₀ h1r2_pos]
  have h1rφ_pos : 0 < 1 - ‖z‖ * ‖phi z‖ := by
    linarith [mul_le_mul_of_nonneg_left (hφ_lt_one z hz).le hr_nn]
  have hq'_le : ‖phi z + z * deriv phi z‖ / (1 - ‖q₀ z‖ ^ 2) ≤
      (a * ‖z‖ ^ 2 + 2 * ‖z‖ + a) / ((1 - ‖z‖ ^ 2) * (‖z‖ ^ 2 + 2 * a * ‖z‖ + 1)) := by
    have hnum_le : ‖phi z + z * deriv phi z‖ ≤
        ((‖phi z‖ + ‖z‖) * (1 - ‖z‖ * ‖phi z‖)) / (1 - ‖z‖ ^ 2) := by
      have hmul : ‖z * deriv phi z‖ ≤ ‖z‖ * ((1 - ‖phi z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hsp_deriv hr_nn
      have htri : ‖phi z + z * deriv phi z‖ ≤ ‖phi z‖ + ‖z‖ * ((1 - ‖phi z‖ ^ 2) / (1 - ‖z‖ ^ 2)) :=
        by linarith [norm_add_le (phi z) (z * deriv phi z), hmul]
      refine htri.trans_eq ?_; field_simp [h1r2_pos.ne']; ring
    have hstep1 : ‖phi z + z * deriv phi z‖ / (1 - ‖q₀ z‖ ^ 2) ≤
        (‖phi z‖ + ‖z‖) / ((1 - ‖z‖ ^ 2) * (1 + ‖z‖ * ‖phi z‖)) := by
      rw [show 1 - ‖q₀ z‖ ^ 2 = (1 - ‖z‖ * ‖phi z‖) * (1 + ‖z‖ * ‖phi z‖) by
        rw [hq₀_eq_mul z, norm_mul]; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ‖phi z + z * deriv phi z‖ * ((1 - ‖z‖ ^ 2) * (1 + ‖z‖ * ‖phi z‖))
          ≤ (((‖phi z‖ + ‖z‖) * (1 - ‖z‖ * ‖phi z‖)) / (1 - ‖z‖ ^ 2)) *
              ((1 - ‖z‖ ^ 2) * (1 + ‖z‖ * ‖phi z‖)) :=
            mul_le_mul_of_nonneg_right hnum_le (by positivity)
        _ = (‖phi z‖ + ‖z‖) * ((1 - ‖z‖ * ‖phi z‖) * (1 + ‖z‖ * ‖phi z‖)) := by
            field_simp [h1r2_pos.ne']
    refine hstep1.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff_pos : 0 ≤ (1 - ‖z‖ ^ 2) ^ 2 * ((‖z‖ + a) - ‖phi z‖ * (1 + a * ‖z‖)) :=
      mul_nonneg (sq_nonneg _)
        (by linarith [(le_div_iff₀ (by positivity : 0 < 1 + a * ‖z‖)).mp hφ_bound])
    nlinarith [show (a * ‖z‖ ^ 2 + 2 * ‖z‖ + a) * ((1 - ‖z‖ ^ 2) * (1 + ‖z‖ * ‖phi z‖)) -
        (‖phi z‖ + ‖z‖) * ((1 - ‖z‖ ^ 2) * (‖z‖ ^ 2 + 2 * a * ‖z‖ + 1)) =
        (1 - ‖z‖ ^ 2) ^ 2 * ((‖z‖ + a) - ‖phi z‖ * (1 + a * ‖z‖)) by ring]
  have hbound3 : ‖deriv P z‖ ≤ ((2 * (P z).re - 1) / (1 - ‖z‖ ^ 2)) *
      ((a * ‖z‖ ^ 2 + 2 * ‖z‖ + a) / (‖z‖ ^ 2 + 2 * a * ‖z‖ + 1)) := by
    have h1q0_pos : 0 < 1 - ‖q₀ z‖ ^ 2 := by
      nlinarith [hq₀_bound.trans_lt hρ_lt, norm_nonneg (q₀ z)]
    have h1q_ns_pos : 0 < ‖1 + q₀ z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1q_ne)
    rw [hP_deriv, norm_div, norm_neg, norm_pow, h2re_sub]
    calc ‖phi z + z * deriv phi z‖ / ‖1 + q₀ z‖ ^ 2
        = (‖phi z + z * deriv phi z‖ / (1 - ‖q₀ z‖ ^ 2)) *
            ((1 - ‖q₀ z‖ ^ 2) / ‖1 + q₀ z‖ ^ 2) := by field_simp [h1q0_pos.ne', h1q_ns_pos.ne']
      _ ≤ ((a * ‖z‖ ^ 2 + 2 * ‖z‖ + a) / ((1 - ‖z‖ ^ 2) * (‖z‖ ^ 2 + 2 * a * ‖z‖ + 1))) *
          ((1 - ‖q₀ z‖ ^ 2) / ‖1 + q₀ z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hq'_le (div_nonneg h1q0_pos.le h1q_ns_pos.le)
      _ = (((1 - ‖q₀ z‖ ^ 2) / ‖1 + q₀ z‖ ^ 2) / (1 - ‖z‖ ^ 2)) *
          ((a * ‖z‖ ^ 2 + 2 * ‖z‖ + a) / (‖z‖ ^ 2 + 2 * a * ‖z‖ + 1)) := by
          rw [div_div, div_mul_div_comm, div_mul_div_comm]; ring
  exact ⟨hbound1, hbound2, hbound3⟩

private lemma modifiedSphericalBesselNormI_mccarty {p : ℝ} (hp : -1 / 2 ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let I := modifiedSphericalBesselNormI (p : ℂ)
    ‖I z‖ ≤ (4 * p + 6 + ‖z‖) / (2 * (2 * p + 3) * (1 - ‖z‖ ^ 2)) ∧
      (4 * p + 6 + ‖z‖) / (4 * p + 6 + 2 * ‖z‖ + 2 * (2 * p + 3) * ‖z‖ ^ 2) ≤ (I z).re ∧
      ‖deriv I z‖ ≤ ((2 * (I z).re - 1) / (2 * (1 - ‖z‖ ^ 2))) *
        ((‖z‖ ^ 2 + 4 * (2 * p + 3) * ‖z‖ + 1) / ((2 * p + 3) * ‖z‖ ^ 2 + ‖z‖ + (2 * p + 3))) := by
  have hp3 : 0 < 2 * p + 3 := by linarith
  have hκ : besselKappa (p : ℂ) (2 : ℂ) = ((p + 3 / 2 : ℝ) : ℂ) := by
    rw [besselKappa_apply]; push_cast; ring
  have hI0 : modifiedSphericalBesselNormI (p : ℂ) 0 = 1 := by
    rw [modifiedSphericalBesselNormI_apply]
    exact generalizedBesselU_zero (besselKappa_ne_neg_nat_of_pos hκ (by linarith)) (-1)
  have hI'0 : deriv (modifiedSphericalBesselNormI (p : ℂ)) 0 =
      ((1 / (2 * (2 * p + 3)) : ℝ) : ℂ) := by
    rw [deriv_modifiedSphericalBesselNormI_zero hp]; push_cast; ring
  have hmb := mccarty_bounds (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    (by rw [modifiedSphericalBesselNormI_def]; exact differentiableOn_generalizedBesselU _ _ _ _)
    hI0 hI'0 (fun w hw ↦ re_modifiedSphericalBesselNormI_gt_one_half hp hw) hz
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have h1 : (1 + (1 / (2 * (2 * p + 3))) * ‖z‖) / (1 - ‖z‖ ^ 2) =
      (4 * p + 6 + ‖z‖) / (2 * (2 * p + 3) * (1 - ‖z‖ ^ 2)) := by field_simp [hp3.ne', h1z]; ring
  have h2 : (1 + (1 / (2 * (2 * p + 3))) * ‖z‖) /
      (1 + 2 * (1 / (2 * (2 * p + 3))) * ‖z‖ + ‖z‖ ^ 2) =
      (4 * p + 6 + ‖z‖) / (4 * p + 6 + 2 * ‖z‖ + 2 * (2 * p + 3) * ‖z‖ ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by nlinarith [norm_nonneg z])]; field_simp [hp3.ne']; ring
  have h3 : ((2 * (modifiedSphericalBesselNormI (p : ℂ) z).re - 1) / (1 - ‖z‖ ^ 2)) *
      (((1 / (2 * (2 * p + 3))) * ‖z‖ ^ 2 + 2 * ‖z‖ + (1 / (2 * (2 * p + 3)))) /
        (‖z‖ ^ 2 + 2 * (1 / (2 * (2 * p + 3))) * ‖z‖ + 1)) =
      ((2 * (modifiedSphericalBesselNormI (p : ℂ) z).re - 1) / (2 * (1 - ‖z‖ ^ 2))) *
        ((‖z‖ ^ 2 + 4 * (2 * p + 3) * ‖z‖ + 1) / ((2 * p + 3) * ‖z‖ ^ 2 + ‖z‖ + (2 * p + 3))) := by
    rw [← mul_div_mul_comm, ← mul_div_mul_comm,
      div_eq_div_iff (mul_ne_zero h1z (by positivity)) (mul_ne_zero (by positivity)
        (by nlinarith [norm_nonneg z]))]; field_simp [hp3.ne']; ring
  rw [h1, h2, h3] at hmb; exact hmb

/-- McCarty modulus upper bound for `modifiedSphericalBesselNormI`:
`‖i_p(z)‖ ≤ (4p + 6 + |z|) / (2(2p + 3)(1 - |z|^2))` for `p ≥ -1/2`. -/
theorem modifiedSphericalBesselNormI_norm_le {p : ℝ} (hp : -1 / 2 ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖modifiedSphericalBesselNormI (p : ℂ) z‖ ≤
      (4 * p + 6 + ‖z‖) / (2 * (2 * p + 3) * (1 - ‖z‖ ^ 2)) :=
  (modifiedSphericalBesselNormI_mccarty hp hz).1

/-- Repaired McCarty real-part lower bound for `modifiedSphericalBesselNormI`:
`Re i_p(z) ≥ (4p + 6 + |z|) / (4p + 6 + 2|z| + 2(2p + 3)|z|^2)` for `p ≥ -1/2`. -/
theorem modifiedSphericalBesselNormI_re_ge {p : ℝ} (hp : -1 / 2 ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (4 * p + 6 + ‖z‖) / (4 * p + 6 + 2 * ‖z‖ + 2 * (2 * p + 3) * ‖z‖ ^ 2) ≤
      (modifiedSphericalBesselNormI (p : ℂ) z).re :=
  (modifiedSphericalBesselNormI_mccarty hp hz).2.1

/-- McCarty derivative modulus upper bound for `modifiedSphericalBesselNormI`:
`‖i'_p(z)‖ ≤ ((2 Re i_p(z) - 1)/(2(1 - |z|^2)))` times
`((|z|^2 + 4(2p + 3)|z| + 1)/((2p + 3)|z|^2 + |z| + 2p + 3))`. -/
theorem modifiedSphericalBesselNormI_norm_deriv_le {p : ℝ} (hp : -1 / 2 ≤ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (modifiedSphericalBesselNormI (p : ℂ)) z‖ ≤
      ((2 * (modifiedSphericalBesselNormI (p : ℂ) z).re - 1) / (2 * (1 - ‖z‖ ^ 2))) *
        ((‖z‖ ^ 2 + 4 * (2 * p + 3) * ‖z‖ + 1) /
          ((2 * p + 3) * ‖z‖ ^ 2 + ‖z‖ + (2 * p + 3))) :=
  (modifiedSphericalBesselNormI_mccarty hp hz).2.2

/-- **Counterexample to the printed McCarty lower bound for `Re i_p` on the punctured unit disc**:
at `p = -1 / 2` and `z = 1 / 4 ≠ 0`,
`(modifiedSphericalBesselNormI p z).re ≤ ‖modifiedSphericalBesselNormI p z‖ ≤ 17 / 15 < 23 / 19 =
(p + 6 + ‖z‖) / (4p + 6 + 2‖z‖ + 2(2p + 3)‖z‖^2)`. -/
theorem exists_counterexample_cor_modifiedSphericalBessel_re :
    ∃ p : ℝ, -1 / 2 ≤ p ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 ∧
      (modifiedSphericalBesselNormI (p : ℂ) z).re <
        (p + 6 + ‖z‖) / (4 * p + 6 + 2 * ‖z‖ + 2 * (2 * p + 3) * ‖z‖ ^ 2) := by
  have hz : ((1 / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by norm_num
  refine ⟨-1 / 2, le_rfl, ((1 / 4 : ℝ) : ℂ), hz, by norm_num, ?_⟩
  have hz_norm : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by norm_num
  calc (modifiedSphericalBesselNormI ((-1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)).re
      ≤ ‖modifiedSphericalBesselNormI ((-1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)‖ :=
        Complex.re_le_norm _
    _ ≤ (4 * (-1 / 2) + 6 + ‖((1 / 4 : ℝ) : ℂ)‖) /
          (2 * (2 * (-1 / 2) + 3) * (1 - ‖((1 / 4 : ℝ) : ℂ)‖ ^ 2)) :=
        modifiedSphericalBesselNormI_norm_le (p := -1 / 2) le_rfl hz
    _ < (-1 / 2 + 6 + ‖((1 / 4 : ℝ) : ℂ)‖) /
          (4 * (-1 / 2) + 6 + 2 * ‖((1 / 4 : ℝ) : ℂ)‖ +
            2 * (2 * (-1 / 2) + 3) * ‖((1 / 4 : ℝ) : ℂ)‖ ^ 2) := by
        rw [hz_norm]; norm_num

end HalfPlaneAndMcCarty

section DerivativeInclusionsAndCloseToConvexity

private lemma pos_of_deriv_le_branch {A B c κ : ℝ} (hB_ge : -1 ≤ B) (hBA : B < A) (hc : c ≠ 0)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ)
    (hbranch :
      (|2 * κ * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| ≥
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        κ ^ 2 + κ * (1 + B) / (1 - B) -
          |(κ * (A + B) / (2 * (A - B))) * c +
            ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|2 * κ * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| <
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        (κ * (A + B) / (2 * (A - B)) * c +
          (1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B)) * c) ^ 2 ≤
          (c ^ 2 / 4) * (κ ^ 2 + κ * (1 + B) / (1 - B) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))) : 0 < κ := by
  by_cases hB1 : B = -1
  · subst hB1; by_contra hle
    have hκ0 : κ = 0 := le_antisymm (by linarith) ((le_max_left _ _).trans h0)
    rcases hbranch with ⟨hg, _⟩ | ⟨_, hineq⟩
    · simp only [hκ0, zero_mul, mul_zero, add_neg_cancel, zero_add] at hg; norm_num at hg
      nlinarith [mul_pos (by linarith : 0 < 1 + A) (sq_pos_of_ne_zero hc)]
    · simp only [hκ0, zero_mul, mul_zero, add_neg_cancel, zero_div] at hineq; norm_num at hineq
      rw [show (1 + A) ^ 2 / (16 * (A + 1) ^ 2) = 1 / 16 by
        rw [show A + 1 = 1 + A by ring]; field_simp [show 1 + A ≠ 0 by linarith]] at hineq
      have hc4 : 0 < c ^ 4 := by positivity
      nlinarith [show c ^ 2 * -(1 / 16 * c ^ 2) = -(c ^ 4) / 16 by ring]
  · have h1B_pos : 0 < 1 + B := lt_of_le_of_ne (by linarith) (fun h ↦ hB1 (by linarith))
    have hpos : 0 < ((1 + B) * (1 + A) / (4 * (A - B))) * |c| :=
      mul_pos (div_pos (mul_pos h1B_pos (by linarith)) (by linarith)) (abs_pos.mpr hc)
    linarith [(le_max_right _ _).trans h0]

private lemma neg_four_mul_div_deriv_generalizedBesselU_eq {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hκ_pos : 0 < κ) (hc : c ≠ 0) :
    (fun z ↦ (-4 * (κ : ℂ) / (c : ℂ)) * deriv (generalizedBesselU p b (c : ℂ)) z) =
      generalizedBesselU (p + 1) b (c : ℂ) := by
  ext z
  have hκ_ne : besselKappa p b ≠ 0 := by rw [hκ]; exact_mod_cast hκ_pos.ne'
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hrec := four_mul_besselKappa_mul_deriv_generalizedBesselU_of_ne_zero hκ_ne (c : ℂ) z
  rw [hκ] at hrec
  rw [div_mul_eq_mul_div, div_eq_iff hc_ne]
  calc -4 * (κ : ℂ) * deriv (generalizedBesselU p b (c : ℂ)) z
      = -(4 * (κ : ℂ) * deriv (generalizedBesselU p b (c : ℂ)) z) := by ring
    _ = -(-(c : ℂ) * generalizedBesselU (p + 1) b (c : ℂ) z) := by rw [hrec]
    _ = generalizedBesselU (p + 1) b (c : ℂ) z * (c : ℂ) := by ring

/-- **Repaired Janowski Carathéodory inclusion for `(-4κ/c) u'_{p,b,c}` when
`-1 ≤ B ≤ 3 - 2√2`** (restoring the factor `c` in the first term inside the square of the second
branch, for arbitrary complex parameters $p, b \in \mathbb{C}$ with $\kappa = p + (b + 1) / 2$). -/
theorem neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le
    {p b : ℂ} {c κ A B : ℝ} (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hB_le : B ≤ 3 - 2 * Real.sqrt 2) (hBA : B < A) (hA : A ≤ 1) (hc : c ≠ 0)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ)
    (hbranch :
      (|2 * κ * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| ≥
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        κ ^ 2 + κ * (1 + B) / (1 - B) -
          |(κ * (A + B) / (2 * (A - B))) * c +
            ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|2 * κ * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| <
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        (κ * (A + B) / (2 * (A - B)) * c +
          (1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B)) * c) ^ 2 ≤
          (c ^ 2 / 4) * (κ ^ 2 + κ * (1 + B) / (1 - B) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))) :
    IsJanowskiCaratheodory A B
      (fun z ↦ (-4 * (κ : ℂ) / (c : ℂ)) * deriv (generalizedBesselU p b (c : ℂ)) z) := by
  rw [neg_four_mul_div_deriv_generalizedBesselU_eq hκ
    (pos_of_deriv_le_branch hB_ge hBA hc h0 hbranch) hc]
  refine generalizedBesselU_mem_janowskiCaratheodory_of_le' (p := p + 1) (b := b) (c := c)
    (κ := κ + 1) (by rw [besselKappa_add_one, hκ]; push_cast; rfl) hB_ge hB_le hBA hA ?_ ?_
  · simpa [add_sub_cancel_right] using h0
  · simpa [add_sub_cancel_right] using hbranch

/-- **Counterexample to the unscaled-first-term formula in the second derivative-inclusion branch**:
with `A = 1/10`, `B = -1`, `c = 24`, `p = 5`, `b = 2` (`κ = 13/2`), all printed hypotheses
(omitting `c` in the first term of the left square) hold, while at `z = 49/50 ∈ Metric.ball 0 1`
one has `Re ((-4κ/c) u'_{p,b,c}(z)) < 9/20 = (1 - A)/2`, so `(-4κ/c) u'_{p,b,c} ∉ P[A, B]`. -/
theorem exists_counterexample_thm_janw_cc_3 :
    ∃ p b c A B : ℝ, -1 ≤ B ∧ B ≤ 3 - 2 * Real.sqrt 2 ∧ B < A ∧ A ≤ 1 ∧ c ≠ 0 ∧
      max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ p + (b + 1) / 2 ∧
      |2 * (p + (b + 1) / 2) * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| <
        (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
      ((p + (b + 1) / 2) * ((A + B) / (2 * (A - B))) +
        ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c) ^ 2 ≤
        (c ^ 2 / 4) * ((p + (b + 1) / 2) ^ 2 + (p + (b + 1) / 2) * (1 + B) / (1 - B) -
          ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z ≠ 1 + (A : ℂ)) ∧
      ¬ IsJanowskiCaratheodory A B
        (fun z ↦ (-4 * ((p + (b + 1) / 2 : ℝ) : ℂ) / (c : ℂ)) *
          deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z) := by
  refine ⟨5, 2, 24, 1 / 10, -1, le_rfl, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ _ h0 ↦ by norm_num at h0, fun hmem ↦ ?_⟩
  · have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
  have hre := ((re_gt_of_isJanowskiCaratheodory_neg_one (by norm_num : (-1 : ℝ) < 1 / 10)
    (by norm_num)).mp hmem).2.2 ((49 / 50 : ℝ) : ℂ) (by norm_num)
  have hκ5 : besselKappa ((5 : ℝ) : ℂ) ((2 : ℝ) : ℂ) = ((5 + (2 + 1) / 2 : ℝ) : ℂ) :=
    besselKappa_ofReal 5 2
  rw [congrFun (neg_four_mul_div_deriv_generalizedBesselU_eq (c := 24) hκ5 (by norm_num)
    (by norm_num)) ((49 / 50 : ℝ) : ℂ)] at hre
  rw [show ((5 : ℝ) : ℂ) + 1 = ((6 : ℝ) : ℂ) by norm_num] at hre
  have hle := re_generalizedBesselU_ofReal_le_sum_range (p := 6) (b := 2) (c := 24) (x := 49 / 50)
    (by norm_num) (by norm_num) 5 (by decide) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ascPochhammer_zero, ascPochhammer_succ_eval, Polynomial.eval_one, Nat.factorial_zero,
    Nat.factorial_succ] at hle
  norm_num at hre hle; linarith

/-- **Janowski Carathéodory inclusion for `(-4κ/c) u'_{p,b,c}` when `3 - 2√2 < B < A ≤ 1`**
(for arbitrary complex parameters $p, b \in \mathbb{C}$ with $\kappa = p + (b + 1) / 2$; the second
branch of the disjunction is retained for structural symmetry and is empty under the standing
parameter bounds). -/
theorem neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_gt
    {p b : ℂ} {c κ A B : ℝ} (hκ : besselKappa p b = (κ : ℂ))
    (hB_gt : 3 - 2 * Real.sqrt 2 < B) (hBA : B < A) (hA : A ≤ 1) (hc : c ≠ 0)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ)
    (hbranch :
      (|κ * (1 + B) ^ 3 * (A + B) * c + 8 * B * (1 - B ^ 2) * (1 + A) * c| ≥
          (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
        κ ^ 2 + 16 * κ * (B * (1 - B) / (1 + B) ^ 3) -
          |(κ * (A + B) / (2 * (A - B))) * c +
            (4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|2 * κ * (1 + B) ^ 3 * (A + B) * c + 8 * B * (1 - B ^ 2) * (1 + A) * c| <
          (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
        (κ * (A + B) / (2 * (A - B)) * c +
          4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B))) ^ 2 ≤
          (c ^ 2 / 4) * (κ ^ 2 + 16 * κ * (B * (1 - B) / (1 + B) ^ 3) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))) :
    IsJanowskiCaratheodory A B
      (fun z ↦ (-4 * (κ : ℂ) / (c : ℂ)) * deriv (generalizedBesselU p b (c : ℂ)) z) := by
  have hsqrt_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
  have hB_pos : 0 < B := hsqrt_pos.trans hB_gt
  have h1B_pos : 0 < 1 + B := by linarith
  have h1A_pos : 0 < 1 + A := by linarith
  have hAB_pos : 0 < A - B := by linarith
  have hApB_pos : 0 < A + B := by linarith
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hκ_pos : 0 < κ := by
    have hpos : 0 < ((1 + B) * (1 + A) / (4 * (A - B))) * |c| := by positivity
    linarith [(le_max_right _ _).trans h0]
  rcases hbranch with ⟨h1, h2⟩ | ⟨h1, _⟩
  · rw [neg_four_mul_div_deriv_generalizedBesselU_eq hκ hκ_pos hc]
    refine generalizedBesselU_mem_janowskiCaratheodory_of_ge' (p := p + 1) (b := b) (c := c)
      (κ := κ + 1) (by rw [besselKappa_add_one, hκ]; push_cast; rfl) hB_gt.le hBA hA ?_ ?_
    · simpa [add_sub_cancel_right] using h0
    · exact Or.inl ⟨by simpa [add_sub_cancel_right] using h1,
        by simpa [add_sub_cancel_right] using h2⟩
  · exfalso
    have hκ_c := (le_max_right _ _).trans h0
    have h1B2_pos : 0 < 1 - B ^ 2 := by nlinarith
    have hcoef_pos : 0 < 2 * κ * (1 + B) ^ 3 * (A + B) +
        8 * B * (1 - B ^ 2) * (1 + A) := by positivity
    have habs : |2 * κ * (1 + B) ^ 3 * (A + B) * c +
        8 * B * (1 - B ^ 2) * (1 + A) * c| =
        (2 * κ * (1 + B) ^ 3 * (A + B) +
          8 * B * (1 - B ^ 2) * (1 + A)) * |c| := by
      rw [← add_mul, abs_mul, abs_of_pos hcoef_pos]
    have hstep1 : (A - B) ^ 2 ≤ (1 + B) * (1 + A) * (A + B) := by
      have : A - B < 1 := by linarith
      nlinarith
    have hstep2 : (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ≤
        2 * (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) * (1 + B) ^ 3 * (A + B) * |c| := by
      rw [show (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 =
          (|c| ^ 2 * (1 + B) ^ 3 / (4 * (A - B))) * (A - B) ^ 2 by
          rw [sq_abs]; field_simp [hAB_pos.ne'],
        show 2 * (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) * (1 + B) ^ 3 * (A + B) * |c| =
          2 * ((|c| ^ 2 * (1 + B) ^ 3 / (4 * (A - B))) * ((1 + B) * (1 + A) * (A + B))) by ring]
      have hmul1 := mul_le_mul_of_nonneg_left hstep1
        (by positivity : 0 ≤ |c| ^ 2 * (1 + B) ^ 3 / (4 * (A - B)))
      have hmid_nn : 0 ≤ (|c| ^ 2 * (1 + B) ^ 3 / (4 * (A - B))) *
          ((1 + B) * (1 + A) * (A + B)) := by positivity
      linarith
    have hstep3 :
        2 * (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) * (1 + B) ^ 3 * (A + B) * |c| ≤
        2 * κ * (1 + B) ^ 3 * (A + B) * |c| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_c two_pos.le)
          (by positivity)) hApB_pos.le) hc_abs.le
    have htail_nn : 0 ≤ 8 * B * (1 - B ^ 2) * (1 + A) * |c| := by positivity
    linarith

/-- **Close-to-convexity of order `(c + 1)/c` with respect to `id`**: for complex parameters
$p, b \in \mathbb{C}$ and real parameters $c, \kappa \in \mathbb{R}$ with
$\kappa = p + (b + 1) / 2$, when `c < -1` and `κ ≥ max (c * (c + 1) / 2) (c / (2 * (c + 1)))`, the
normalized function `z ↦ (-4κ / c) * (u_{p,b,c}(z) - 1)` is close-to-convex of order `(c + 1) / c`
with respect to `id`. -/
theorem closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hc : c < -1)
    (hκ_ge : max (c * (c + 1) / 2) (c / (2 * (c + 1))) ≤ κ) :
    IsCloseToConvexOfOrderWith ((c + 1) / c) id
      (fun z ↦ (-4 * (κ : ℂ) / (c : ℂ)) * (generalizedBesselU p b (c : ℂ) z - 1)) := by
  have hc1_neg : c + 1 < 0 := by linarith
  have hc_ne : c ≠ 0 := by linarith
  have hκ_pos : 0 < κ := by
    have : 0 < c * (c + 1) / 2 := div_pos (mul_pos_of_neg_of_neg (by linarith) hc1_neg) two_pos
    linarith [(le_max_left _ _).trans hκ_ge]
  let A : ℝ := -(c + 2) / c
  have hA_gt : -1 < A := by dsimp only [A]; rw [lt_div_iff_of_neg (by linarith)]; linarith
  have hA_le : A ≤ 1 := by dsimp only [A]; rw [div_le_iff_of_neg (by linarith)]; linarith
  have hsqrt_le : -1 ≤ 3 - 2 * Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
  have hAm1 : A + (-1 : ℝ) = -2 * (c + 1) / c := by dsimp only [A]; field_simp [hc_ne]; ring
  have hAp1 : A - (-1 : ℝ) = -2 / c := by dsimp only [A]; field_simp [hc_ne]; ring
  have hguard : (1 / 2 : ℝ) * (A - (-1)) * (1 - (-1)) * c ^ 2 ≤
      |2 * κ * (1 - (-1)) * (A + (-1)) * c +
        (1 + (-1 : ℝ)) ^ 2 * (1 + A) * c| := by
    rw [hAm1, hAp1, show (1 + (-1 : ℝ)) ^ 2 * (1 + A) * c = 0 by ring, add_zero,
      show 2 * κ * (1 - (-1 : ℝ)) * (-2 * (c + 1) / c) * c =
        8 * κ * (-(c + 1)) by field_simp [hc_ne]; ring,
      abs_of_nonneg (by nlinarith),
      show (1 / 2 : ℝ) * (-2 / c) * (1 - (-1)) * c ^ 2 = -2 * c by field_simp [hc_ne]; ring]
    have hmul :=
      (div_le_iff_of_neg (by linarith : 2 * (c + 1) < 0)).mp ((le_max_right _ _).trans hκ_ge)
    linarith
  have hineq : ((1 - A ^ 2) * (1 - (-1 : ℝ) ^ 2) / (16 * (A - (-1)) ^ 2)) * c ^ 2 ≤
      κ ^ 2 + κ * (1 + (-1 : ℝ)) / (1 - (-1)) -
        |(κ * (A + (-1)) / (2 * (A - (-1)))) * c +
          ((1 + (-1 : ℝ)) ^ 2 * (1 + A) / (4 * (1 - (-1)) * (A - (-1)))) * c| := by
    rw [hAm1, hAp1, show (κ * (-2 * (c + 1) / c) / (2 * (-2 / c))) * c +
        ((1 + (-1 : ℝ)) ^ 2 * (1 + A) / (4 * (1 - (-1)) * (-2 / c))) * c =
        κ * (c * (c + 1) / 2) by field_simp [hc_ne]; ring,
      abs_of_nonneg (mul_nonneg hκ_pos.le
        (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hc1_neg.le) two_pos.le))]
    have hge1 := (le_max_left (c * (c + 1) / 2) (c / (2 * (c + 1)))).trans hκ_ge
    norm_num; nlinarith
  have hmem := neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le hκ
    le_rfl hsqrt_le hA_gt hA_le hc_ne (by norm_num; exact hκ_pos.le) (Or.inl ⟨hguard, hineq⟩)
  have hre := ((re_gt_of_isJanowskiCaratheodory_neg_one hA_gt hA_le).mp hmem).2.2
  rw [show (1 - A) / 2 = (c + 1) / c by dsimp only [A]; field_simp [hc_ne]; ring] at hre
  refine isCloseToConvexOfOrderWith_id_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
  · have hnorm := isNormalizedAnalytic_neg_four_mul_div_mul_sub_one
      (by exact_mod_cast hc_ne : (c : ℂ) ≠ 0) (besselKappa_ne_neg_nat_of_pos hκ hκ_pos)
    rwa [hκ] at hnorm
  · have hd := (((hasDerivAt_generalizedBesselU p b (c : ℂ) z).sub_const 1).const_mul
      (-4 * (κ : ℂ) / (c : ℂ))).deriv
    rw [← (hasDerivAt_generalizedBesselU p b (c : ℂ) z).deriv] at hd
    rw [hd]; exact hre z hz

/-- Forgetful close-to-convexity corollary for `z ↦ (-4κ / c) * (u_{p,b,c}(z) - 1)` of order
`(c + 1) / c`. -/
theorem closeToConvexOfOrder_neg_four_mul_div_sub_one {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hc : c < -1)
    (hκ_ge : max (c * (c + 1) / 2) (c / (2 * (c + 1))) ≤ κ) :
    IsCloseToConvexOfOrder ((c + 1) / c)
      (fun z ↦ (-4 * (κ : ℂ) / (c : ℂ)) * (generalizedBesselU p b (c : ℂ) z - 1)) :=
  (closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one hκ hc hκ_ge).isCloseToConvexOfOrder

/-- **Half-plane inclusion for `(-4κ/c) u'_{p,b,c}`**: for complex parameters $p, b \in \mathbb{C}$
and real parameters $c, \kappa \in \mathbb{R}$ with $\kappa = p + (b + 1) / 2$, when `c ≠ 0` and
`|c| / 2 ≤ κ`, `Re ((-4κ / c) u'_{p,b,c}(z)) > 1 / 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem re_neg_four_mul_div_deriv_generalizedBesselU_gt_one_half {p b : ℂ} {c κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (hc : c ≠ 0) (hκ_ge : |c| / 2 ≤ κ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < ((-4 * (κ : ℂ) / (c : ℂ)) * deriv (generalizedBesselU p b (c : ℂ)) z).re := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le (div_pos (abs_pos.mpr hc) two_pos) hκ_ge
  rw [congrFun (neg_four_mul_div_deriv_generalizedBesselU_eq hκ hκ_pos hc) z]
  refine re_generalizedBesselU_gt_one_half (p := p + 1) (b := b) (c := c) (κ := κ + 1)
    (by rw [besselKappa_add_one, hκ]; push_cast; rfl) (by linarith) hz

end DerivativeInclusionsAndCloseToConvexity

section Witnesses

private lemma sqrt2_witness_bounds :
    -1 / 2 ≤ 3 - 2 * Real.sqrt 2 ∧ 3 - 2 * Real.sqrt 2 < 1 / 2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

/-- Non-degenerate interior intended-domain witness for
`neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le` (`p = 3/2 + I`,
`b = 2 - 2*I`, `κ = 3`, `c = 1`, `A = 1/2`, `B = -1/2`). -/
theorem witness_thm_janw_cc_3 :
    IsJanowskiCaratheodory (1 / 2) (-1 / 2)
      (fun z ↦ (-4 * ((3 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) *
        deriv (generalizedBesselU (3 / 2 + Complex.I) (2 - 2 * Complex.I) ((1 : ℝ) : ℂ)) z) :=
  neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_le (κ := 3)
    (by rw [besselKappa_apply]; push_cast; ring) (by norm_num) sqrt2_witness_bounds.1
    (by norm_num) (by norm_num) one_ne_zero (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)

/-- Non-degenerate interior intended-domain witness for
`neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_gt` (`p = 33/2 + I`,
`b = 2 - 2*I`, `κ = 18`, `c = 1`, `A = 3/4`, `B = 1/2`). -/
theorem witness_thm_janw_cc_4 :
    IsJanowskiCaratheodory (3 / 4) (1 / 2)
      (fun z ↦ (-4 * ((18 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) *
        deriv (generalizedBesselU (33 / 2 + Complex.I) (2 - 2 * Complex.I) ((1 : ℝ) : ℂ)) z) :=
  neg_four_mul_div_deriv_generalizedBesselU_mem_janowskiCaratheodory_of_gt (κ := 18)
    (by rw [besselKappa_apply]; push_cast; ring) sqrt2_witness_bounds.2 (by norm_num)
    (by norm_num) one_ne_zero (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Non-degenerate interior intended-domain witness for
`closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one` of order `1/2` (`p = 1/2 + I`,
`b = 2 - 2*I`, `κ = 2`, `c = -2`). -/
theorem witness_cor_closeToConvex_id :
    IsCloseToConvexOfOrderWith (1 / 2) id
      (fun z ↦ (-4 * ((2 : ℝ) : ℂ) / ((-2 : ℝ) : ℂ)) *
        (generalizedBesselU (1 / 2 + Complex.I) (2 - 2 * Complex.I) ((-2 : ℝ) : ℂ) z - 1)) := by
  simpa [show ((-2 : ℝ) + 1) / (-2 : ℝ) = 1 / 2 by norm_num] using
    closeToConvexOfOrderWith_id_neg_four_mul_div_sub_one
      (p := 1 / 2 + Complex.I) (b := 2 - 2 * Complex.I) (c := -2) (κ := 2)
      (by rw [besselKappa_apply]; push_cast; ring) (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_1506_03138
