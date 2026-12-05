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

public import Papers.arxiv_1506_03138.Preliminaries

/-!
# Janowski Carathéodory Inclusion of Generalized Bessel Functions

This module formalizes the main Janowski Carathéodory inclusion theorems from Section 2 of
Saiful R. Mondal and Al Dhuain Mohammed, *Inclusion of generalized Bessel functions in the
Janowski class* (`arXiv:1506.03138v1`), under standard Lean axioms. For complex parameters
$p, b \in \mathbb{C}$ and real parameters $c, \kappa, A, B \in \mathbb{R}$ with
$\kappa = p + (b + 1) / 2$, it establishes sufficient conditions for
$u_{p,b,c} \in \mathcal{P}[A, B]$ across both regimes $-1 \le B \le 3 - 2\sqrt{2}$ and
$3 - 2\sqrt{2} \le B < A \le 1$, in both the source's conditional formulation (assuming
$(1 + B) u_{p,b,c}(z) \neq 1 + A$ on $\mathbb{D}$) and an unconditional formulation that discharges
pole exclusion via the second-order Jack lemma, together with non-degenerate interior witnesses.

## Main declarations

- **Janowski Carathéodory inclusion for $-1 \le B \le 3 - 2\sqrt{2}$**:
  `generalizedBesselU_mem_janowskiCaratheodory_of_le`,
  `generalizedBesselU_mem_janowskiCaratheodory_of_le'`.
- **Janowski Carathéodory inclusion for $3 - 2\sqrt{2} \le B < A \le 1$**:
  `generalizedBesselU_mem_janowskiCaratheodory_of_ge`,
  `generalizedBesselU_mem_janowskiCaratheodory_of_ge'`.
- **Non-degenerate interior intended-domain witnesses**:
  `witness_thm_janw_cc_branch1`, `witness_thm_janw_cc_branch2`, `witness_thm_janw_cc_2`.

## Source correspondence

In `2015-saad-1.tex` (`arXiv:1506.03138v1`, Section 2):
- Lines 90–235 (Theorem 2.1): `generalizedBesselU_mem_janowskiCaratheodory_of_le`,
  `generalizedBesselU_mem_janowskiCaratheodory_of_le'`.
- Lines 316–393 (Theorem 2.2): `generalizedBesselU_mem_janowskiCaratheodory_of_ge`,
  `generalizedBesselU_mem_janowskiCaratheodory_of_ge'`.

## Formalization notes

Minor typographical slips in the source proofs (printing $u_p(z)$ for $u'_p(z)$ on line 124,
and $(c - 1)$ and $a^2$ for $(\kappa - 1)$ and $c^2 / 16$ in the display for $r_1$ on line 387)
do not affect the theorem statements formalized in this module.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_1506_03138

section CayleyODEAndPoleExclusion

private noncomputable def cayleyPsi (A B c κ r s t z : ℂ) : ℂ :=
  t - (2 * (1 + B) / ((1 - B) + (1 + B) * r)) * s ^ 2 + κ * s +
    (((1 - B) + (1 + B) * r) * ((1 - A) + (1 + A) * r) / (8 * (A - B))) * c * z

private noncomputable def besselCayley (p b c A B : ℝ) (w : ℂ) : ℂ :=
  -(((1 - (A : ℂ)) - (1 - (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w) /
    ((1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w))

private lemma differentiableOn_besselCayley {p b c A B : ℝ} {S : Set ℂ}
    (h : ∀ w ∈ S,
      (1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w ≠ 0) :
    DifferentiableOn ℂ (besselCayley p b c A B) S :=
  (((differentiableOn_const _).sub
    ((differentiableOn_const _).mul (differentiableOn_generalizedBesselU _ _ _ _))).div
    ((differentiableOn_const _).sub
      ((differentiableOn_const _).mul (differentiableOn_generalizedBesselU _ _ _ _))) h).neg

private lemma besselKappa_ofReal_ne_neg_nat {p b : ℝ} (hκ : 0 < p + (b + 1) / 2) :
    ∀ k : ℕ, besselKappa (p : ℂ) (b : ℂ) ≠ -(k : ℂ) := by
  rw [besselKappa_ofReal]; intro k hk
  have hre := congrArg Complex.re hk
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma one_sub_mul_pos {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    0 < 1 - A * B := by
  linarith [mul_nonneg (show 0 ≤ 1 - A by linarith) (show 0 ≤ 1 + B by linarith),
    mul_pos (show 0 < 1 + A by linarith) (show 0 < 1 - B by linarith)]

private lemma re_cayleyPsi_eq {A B c κ : ℝ} (hBA : B < A) (ρ σ μ ν : ℝ) (z : ℂ) :
    (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) (κ : ℂ) (Complex.I * (ρ : ℂ)) (σ : ℂ)
      ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re =
      μ - 2 * (1 - B ^ 2) * σ ^ 2 / ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) + κ * σ -
        ρ * (1 - A * B) * c * z.im / (4 * (A - B)) +
        ((1 - B) * (1 - A) - (1 + B) * (1 + A) * ρ ^ 2) * c * z.re / (8 * (A - B)) := by
  let D : ℂ := ((1 - B : ℝ) : ℂ) + (((1 + B) * ρ : ℝ) : ℂ) * Complex.I
  have hD_eq : (1 - (B : ℂ)) + (1 + (B : ℂ)) * (Complex.I * (ρ : ℂ)) = D := by
    dsimp [D]; push_cast; ring
  have hD_ns : Complex.normSq D = (1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2 := by
    simp [D, Complex.normSq_apply]; ring
  have hdiv_re : ((2 * (1 + (B : ℂ)) / D) * (σ : ℂ) ^ 2).re =
      2 * (1 - B ^ 2) * σ ^ 2 / ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) := by
    rw [show (2 * (1 + (B : ℂ)) / D) * (σ : ℂ) ^ 2 =
        (((2 * (1 + B) * σ ^ 2 : ℝ) : ℂ) / D) by push_cast; ring, Complex.div_re, hD_ns]
    simp only [D, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hmul_eq : (((1 - (B : ℂ)) + (1 + (B : ℂ)) * (Complex.I * (ρ : ℂ))) *
      ((1 - (A : ℂ)) + (1 + (A : ℂ)) * (Complex.I * (ρ : ℂ))) / (8 * ((A : ℂ) - (B : ℂ)))) *
      (c : ℂ) * z =
      (((((1 - B) * (1 - A) - (1 + B) * (1 + A) * ρ ^ 2 : ℝ) : ℂ) +
        ((2 * (1 - A * B) * ρ : ℝ) : ℂ) * Complex.I) *
        (((c * z.re : ℝ) : ℂ) + ((c * z.im : ℝ) : ℂ) * Complex.I)) /
        ((8 * (A - B) : ℝ) : ℂ) := by
    conv_lhs => rw [show z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I by simp]
    push_cast
    linear_combination (((1 + (B : ℂ)) * (1 + (A : ℂ)) * (ρ : ℂ) ^ 2 *
      ((c : ℂ) * (z.re : ℂ) + (c : ℂ) * (z.im : ℂ) * Complex.I)) /
      (8 * ((A : ℂ) - (B : ℂ)))) * Complex.I_sq
  have hlast_re : ((((1 - (B : ℂ)) + (1 + (B : ℂ)) * (Complex.I * (ρ : ℂ))) *
      ((1 - (A : ℂ)) + (1 + (A : ℂ)) * (Complex.I * (ρ : ℂ))) / (8 * ((A : ℂ) - (B : ℂ)))) *
      (c : ℂ) * z).re =
      ((1 - B) * (1 - A) - (1 + B) * (1 + A) * ρ ^ 2) * c * z.re / (8 * (A - B)) -
        ρ * (1 - A * B) * c * z.im / (4 * (A - B)) := by
    rw [hmul_eq, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [show 8 * (A - B) ≠ 0 by linarith]; ring
  rw [cayleyPsi, Complex.add_re, Complex.add_re, Complex.sub_re, hlast_re, hD_eq, hdiv_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re]
  ring

private lemma quad_nonneg_of_abs_le_one {m n r x : ℝ} (hm : 0 < m) (hx : |x| ≤ 1)
    (hbranch : (2 * m ≤ |n| ∧ 0 ≤ m + r - |n|) ∨ (|n| < 2 * m ∧ n ^ 2 ≤ 4 * m * r)) :
    0 ≤ m * x ^ 2 + n * x + r := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  rcases hbranch with ⟨h1, h2⟩ | ⟨_, h2⟩
  · by_cases hn : 0 ≤ n
    · rw [abs_of_nonneg hn] at h1 h2
      nlinarith [mul_nonneg (show 0 ≤ x + 1 by linarith) (show 0 ≤ m * (x - 1) + n by nlinarith)]
    · push Not at hn; rw [abs_of_neg hn] at h1 h2
      nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ -n - m * (1 + x) by nlinarith)]
  · have h4m : 0 ≤ 4 * m * (m * x ^ 2 + n * x + r) := by
      rw [show 4 * m * (m * x ^ 2 + n * x + r) = (2 * m * x + n) ^ 2 + (4 * m * r - n ^ 2) by ring]
      linarith [sq_nonneg (2 * m * x + n)]
    nlinarith

private lemma re_cayleyPsi_lt_zero {A B c κ K : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hc : c ≠ 0)
    (hK_bound : ∀ ρ : ℝ,
      K * ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) ≤ (1 - B ^ 2) * (1 + ρ ^ 2) ^ 2 / 2)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1) (hκ_gt : 1 < κ)
    (hbranch :
      let m := c ^ 2 / 16
      let n := ((κ - 1) * (A + B) / (2 * (A - B)) + K * (1 + B) * (1 + A) / (2 * (A - B))) * c
      let r := (κ - 1) ^ 2 + 2 * K * (κ - 1) - ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2
      (2 * m ≤ |n| ∧ 0 ≤ m + r - |n|) ∨ (|n| < 2 * m ∧ n ^ 2 ≤ 4 * m * r))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ρ σ μ ν : ℝ}
    (hσ : σ ≤ -(1 + ρ ^ 2) / 2) (hσμ : σ + μ ≤ 0) :
    (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) (κ : ℂ) (Complex.I * (ρ : ℂ)) (σ : ℂ)
      ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re < 0 := by
  have h1B : 0 < 1 - B := by linarith
  have hAB : 0 < A - B := by linarith
  have h1A : 0 < 1 + A := by linarith
  have h1B2 : 0 ≤ 1 - B ^ 2 := by nlinarith
  have hden_pos : 0 < (1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2 := by nlinarith [sq_nonneg ((1 + B) * ρ)]
  have hσ_sq : (1 + ρ ^ 2) ^ 2 / 4 ≤ σ ^ 2 := by
    have hneg : (1 + ρ ^ 2) / 2 ≤ -σ := by linarith
    nlinarith [sq_nonneg (1 + ρ ^ 2)]
  have hK_step : K ≤ 2 * (1 - B ^ 2) * σ ^ 2 / ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) := by
    rw [le_div_iff₀ hden_pos]; exact (hK_bound ρ).trans (by nlinarith)
  have hκ_step : μ + κ * σ ≤ -(1 / 2) * (κ - 1) * (1 + ρ ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left hσ ((le_max_left _ _).trans h0)
    linarith
  let p₁ : ℝ := -(1 / 2) * (κ - 1) - (1 + B) * (1 + A) * c * z.re / (8 * (A - B))
  let q₁ : ℝ := -(1 - A * B) * c * z.im / (4 * (A - B))
  let r₁ : ℝ := -(1 / 2) * (κ - 1) + (1 - B) * (1 - A) * c * z.re / (8 * (A - B)) - K
  have hQ_ub : (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) (κ : ℂ) (Complex.I * (ρ : ℂ)) (σ : ℂ)
      ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re ≤ p₁ * ρ ^ 2 + q₁ * ρ + r₁ := by
    rw [re_cayleyPsi_eq hBA ρ σ μ ν z]
    have hid : p₁ * ρ ^ 2 + q₁ * ρ + r₁ -
        (μ - 2 * (1 - B ^ 2) * σ ^ 2 / ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) + κ * σ -
          ρ * (1 - A * B) * c * z.im / (4 * (A - B)) +
          ((1 - B) * (1 - A) - (1 + B) * (1 + A) * ρ ^ 2) * c * z.re / (8 * (A - B))) =
        (-(1 / 2) * (κ - 1) * (1 + ρ ^ 2) - (μ + κ * σ)) +
          (2 * (1 - B ^ 2) * σ ^ 2 / ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) - K) := by
      dsimp only [p₁, q₁, r₁]; ring
    linarith only [hid, hK_step, hκ_step]
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hxy_lt : z.re ^ 2 + z.im ^ 2 < 1 := by
    rw [show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    nlinarith only [norm_nonneg z, hz_norm]
  have hx_abs_lt : |z.re| < 1 := by
    have hre2 : z.re ^ 2 < 1 := by linarith only [sq_nonneg z.im, hxy_lt]
    nlinarith only [sq_abs z.re, abs_nonneg z.re, hre2]
  have hp₁_neg : p₁ < 0 := by
    dsimp only [p₁]
    by_cases hB1 : B = -1
    · subst hB1; norm_num; linarith only [hκ_gt]
    · have h1B_pos : 0 < 1 + B := lt_of_le_of_ne (by linarith) (fun h ↦ hB1 (by linarith))
      have hle_abs : -((1 + B) * (1 + A) * c * z.re / (8 * (A - B))) ≤
          ((1 + B) * (1 + A) / (8 * (A - B))) * |c| * |z.re| := by
        have h := neg_le_abs ((1 + B) * (1 + A) * c * z.re / (8 * (A - B)))
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos h1B_pos, abs_of_pos h1A,
          abs_of_pos (show 0 < 8 * (A - B) by linarith)] at h
        have hEq : (1 + B) * (1 + A) * |c| * |z.re| / (8 * (A - B)) =
            (1 + B) * (1 + A) / (8 * (A - B)) * |c| * |z.re| := by ring
        linarith only [h, hEq]
      have hstrict : ((1 + B) * (1 + A) / (8 * (A - B))) * |c| * |z.re| <
          ((1 + B) * (1 + A) / (8 * (A - B))) * |c| :=
        mul_lt_of_lt_one_right (mul_pos (by positivity) (abs_pos.mpr hc)) hx_abs_lt
      have h0_half : ((1 + B) * (1 + A) / (8 * (A - B))) * |c| ≤ (1 / 2) * (κ - 1) := by
        have h4 := (le_max_right 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0
        have hhalf : (1 + B) * (1 + A) / (8 * (A - B)) * |c| =
            (1 / 2) * ((1 + B) * (1 + A) / (4 * (A - B)) * |c|) := by field_simp [hAB.ne']; ring
        linarith only [h4, hhalf]
      linarith only [hle_abs, hstrict, h0_half]
  have hR_nonneg := quad_nonneg_of_abs_le_one (x := z.re)
    (div_pos (sq_pos_of_ne_zero hc) (by norm_num)) hx_abs_lt.le hbranch
  have hdisc_alg : 4 * p₁ * r₁ - ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2 * (1 - z.re ^ 2) =
      (c ^ 2 / 16) * z.re ^ 2 +
        (((κ - 1) * (A + B) / (2 * (A - B)) + K * (1 + B) * (1 + A) / (2 * (A - B))) * c) * z.re +
        ((κ - 1) ^ 2 + 2 * K * (κ - 1) - ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) := by
    dsimp only [p₁, r₁]; field_simp [hAB.ne']; ring
  have h1AB_pos : 0 < 1 - A * B := one_sub_mul_pos hB hBA hA
  have hq₁_strict : q₁ ^ 2 < ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2 * (1 - z.re ^ 2) := by
    rw [show q₁ ^ 2 = ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2 * z.im ^ 2 by
      dsimp only [q₁]; field_simp [hAB.ne']; ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hxy_lt]) (by positivity)
  have h4pr_gt : q₁ ^ 2 < 4 * p₁ * r₁ := by linarith only [hR_nonneg, hdisc_alg, hq₁_strict]
  have hmul_pos : 0 < 4 * p₁ * (p₁ * ρ ^ 2 + q₁ * ρ + r₁) := by
    rw [show 4 * p₁ * (p₁ * ρ ^ 2 + q₁ * ρ + r₁) =
      (2 * p₁ * ρ + q₁) ^ 2 + (4 * p₁ * r₁ - q₁ ^ 2) by ring]
    linarith only [sq_nonneg (2 * p₁ * ρ + q₁), h4pr_gt]
  exact hQ_ub.trans_lt (by nlinarith only [hp₁_neg, hmul_pos])

private lemma cayleyPsi_eq_zero_of_ode {A B c κ z u₀ du₀ d2u₀ q₀ dq₀ d2q₀ : ℂ}
    (hAB : A - B ≠ 0) (hD : (1 - B) + (1 + B) * q₀ ≠ 0)
    (hu : u₀ = ((1 - A) + (1 + A) * q₀) / ((1 - B) + (1 + B) * q₀))
    (hdu : du₀ = 2 * (A - B) * dq₀ / ((1 - B) + (1 + B) * q₀) ^ 2)
    (hd2u : d2u₀ = (2 * (A - B) * d2q₀ - 2 * (1 + B) * ((1 - B) + (1 + B) * q₀) * dq₀ * du₀) /
      ((1 - B) + (1 + B) * q₀) ^ 2)
    (hode : 4 * z ^ 2 * d2u₀ + 4 * κ * z * du₀ + c * z * u₀ = 0) :
    cayleyPsi A B c κ q₀ (z * dq₀) (z ^ 2 * d2q₀) z = 0 := by
  dsimp only [cayleyPsi]; rw [hd2u, hdu, hu] at hode; field_simp [hD, hAB] at hode ⊢
  linear_combination hode

private lemma generalizedBesselU_ode_cayley {p b c A B : ℝ} (hBA : B < A) {z : ℂ}
    (h_ne : (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z ≠ 1 + (A : ℂ)) :
    cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) ((p + (b + 1) / 2 : ℝ) : ℂ) (besselCayley p b c A B z)
      (z * deriv (besselCayley p b c A B) z) (z ^ 2 * deriv (deriv (besselCayley p b c A B)) z)
      z = 0 := by
  let q := besselCayley p b c A B
  have hAB_ne : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hBA.ne')
  have hden_cont :
      Continuous (fun w ↦ (1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU p b c w) :=
    continuous_const.sub (continuous_const.mul
      (differentiable_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)).continuous)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hden_cont) z
    (fun h0 ↦ h_ne (sub_eq_zero.mp h0).symm)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball z ε) :=
    differentiableOn_besselCayley fun _ hw ↦ hε_ball hw
  let D : ℂ → ℂ := fun w ↦ (1 - (B : ℂ)) + (1 + (B : ℂ)) * q w
  let N : ℂ → ℂ := fun w ↦ (1 - (A : ℂ)) + (1 + (A : ℂ)) * q w
  have hq_mul : ∀ w ∈ Metric.ball z ε,
      q w * ((1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU p b c w) =
        -((1 - (A : ℂ)) - (1 - (B : ℂ)) * generalizedBesselU p b c w) := fun w hw ↦ by
    dsimp only [q, besselCayley]; rw [neg_mul, div_mul_cancel₀ _ (hε_ball hw)]
  have hD_ne : D z ≠ 0 := fun hD0 ↦ by
    have h0 : D z * ((1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU p b c z) =
        2 * ((A : ℂ) - (B : ℂ)) := by
      dsimp only [D]; linear_combination (1 + (B : ℂ)) * hq_mul z (mem_ball_self hε_pos)
    rw [hD0, zero_mul] at h0; exact mul_ne_zero two_ne_zero hAB_ne h0.symm
  have huD_on : ∀ w ∈ Metric.ball z ε, generalizedBesselU p b c w * D w = N w := fun w hw ↦ by
    have hmul : (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w * D w - N w) *
        ((1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU p b c w) = 0 := by
      dsimp only [D, N]
      linear_combination (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w * (1 + (B : ℂ)) -
        (1 + (A : ℂ))) * hq_mul w hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hε_ball hw))
  have hD_at : ∀ w ∈ Metric.ball z ε, HasDerivAt D ((1 + (B : ℂ)) * deriv q w) w := fun w hw ↦
    (((hq_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul
      (1 + (B : ℂ))).const_add (1 - (B : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdu_on : ∀ w ∈ Metric.ball z ε,
      deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) w * D w ^ 2 =
        2 * ((A : ℂ) - (B : ℂ)) * deriv q w := fun w hw ↦ by
    have huw := ((differentiable_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) w).hasDerivAt
    have hNw := (((hq_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul
      (1 + (A : ℂ))).const_add (1 - (A : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hev : (fun t ↦ generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) t * D t) =ᶠ[𝓝 w] N :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) huD_on
    have hEq := (huw.fun_mul (hD_at w hw)).deriv.symm.trans (hev.deriv_eq.trans hNw.deriv)
    linear_combination D w * hEq - (1 + (B : ℂ)) * deriv q w * (huD_on w hw)
  have hd2u_z : deriv (deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ))) z * D z ^ 2 +
      2 * (1 + (B : ℂ)) * D z * deriv q z * deriv (generalizedBesselU p b c) z =
      2 * ((A : ℂ) - (B : ℂ)) * deriv (deriv q) z := by
    have hdu_at := (((differentiableOn_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) Set.univ).deriv
      isOpen_univ).differentiableAt (isOpen_univ.mem_nhds (mem_univ z))).hasDerivAt
    have hD2_at : HasDerivAt (fun w ↦ D w ^ 2) (2 * D z * ((1 + (B : ℂ)) * deriv q z)) z := by
      simpa [mul_assoc] using (hD_at z (mem_ball_self hε_pos)).fun_pow 2
    have hq'_at := ((hq_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hε_pos))).hasDerivAt
    have hev : (fun w ↦ deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) w * D w ^ 2) =ᶠ[𝓝 z]
        fun w ↦ 2 * ((A : ℂ) - (B : ℂ)) * deriv q w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε_pos)) hdu_on
    linear_combination (hdu_at.fun_mul hD2_at).deriv.symm.trans
      (hev.deriv_eq.trans (hq'_at.const_mul (2 * ((A : ℂ) - (B : ℂ)))).deriv)
  have hode := generalizedBesselU_ode (p : ℂ) (b : ℂ) (c : ℂ) z
  rw [besselKappa_ofReal] at hode
  have hz0 : z ∈ Metric.ball z ε := mem_ball_self hε_pos
  exact cayleyPsi_eq_zero_of_ode hAB_ne hD_ne (eq_div_of_mul_eq hD_ne (huD_on z hz0))
    (eq_div_of_mul_eq (pow_ne_zero 2 hD_ne) (hdu_on z hz0))
    (eq_div_of_mul_eq (pow_ne_zero 2 hD_ne) (by linear_combination hd2u_z)) hode

private lemma re_cayley_pos_on_ball {p b c A B R : ℝ} (hBA : B < A) (hκ_pos : 0 < p + (b + 1) / 2)
    (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (h_ne : ∀ w ∈ Metric.ball (0 : ℂ) R,
      (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w ≠ 1 + (A : ℂ))
    (hPsi : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ρ σ μ ν : ℝ,
      σ + μ ≤ 0 → σ ≤ -(1 + ρ ^ 2) / 2 →
      (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) ((p + (b + 1) / 2 : ℝ) : ℂ)
        (Complex.I * (ρ : ℂ)) (σ : ℂ) ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re < 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) R, 0 < (besselCayley p b c A B w).re := by
  intro w hw
  have hu0 : generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) 0 = 1 :=
    generalizedBesselU_zero (besselKappa_ofReal_ne_neg_nat hκ_pos) (c : ℂ)
  have hAB_ne : (A : ℂ) - (B : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hBA.ne')
  let q := besselCayley p b c A B
  let r : ℝ := max (1 / 2) ((‖w‖ / R + 1) / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hw_norm : ‖w‖ < R := mem_ball_zero_iff.mp hw
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith [(div_lt_one hR_pos).mpr hw_norm])
  let s : ℝ := R * r
  have hs_pos : 0 < s := mul_pos hR_pos hr_pos
  have hs_lt : s < R := by nlinarith
  let qs : ℂ → ℂ := fun z ↦ q ((s : ℂ) * z)
  have hmaps : MapsTo (fun z : ℂ ↦ (s : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 R) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact (mul_lt_of_lt_one_right hs_pos (mem_ball_zero_iff.mp hz)).trans hs_lt
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 R) :=
    differentiableOn_besselCayley fun z hz h0 ↦ h_ne z hz (sub_eq_zero.mp h0).symm
  have hqs_diff : DifferentiableOn ℂ qs (Metric.ball 0 1) :=
    hq_diff.comp ((differentiableOn_const (s : ℂ)).mul differentiableOn_id) hmaps
  have hqs0 : qs 0 = 1 := by
    dsimp only [qs, q, besselCayley]; rw [mul_zero, hu0, mul_one, mul_one, ← neg_div]
    rw [show (1 + (A : ℂ)) - (1 + (B : ℂ)) = (A : ℂ) - (B : ℂ) by ring,
      show -((1 - (A : ℂ)) - (1 - (B : ℂ))) = (A : ℂ) - (B : ℂ) by ring, div_self hAB_ne]
  have hqs_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (qs z).re := by
    refine miller_mocanu_second_order (Ω := {(0 : ℂ)})
      (Ψ := fun r s' t z ↦
        cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) ((p + (b + 1) / 2 : ℝ) : ℂ) r s' t ((s : ℂ) * z))
      (fun z hz ρ σ μ ν hσμ hσ hmem ↦ ?_) hqs_diff hqs0 (fun z hz ↦ ?_)
    · have hlt := hPsi ((s : ℂ) * z) (ball_subset_ball hR_le (hmaps hz)) ρ σ μ ν hσμ hσ
      rw [Set.mem_singleton_iff.mp hmem, Complex.zero_re] at hlt; exact lt_irrefl 0 hlt
    · rw [Set.mem_singleton_iff]
      have hsz : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) R := hmaps hz
      have hq_d1 : ∀ v ∈ Metric.ball (0 : ℂ) 1, deriv qs v = (s : ℂ) * deriv q ((s : ℂ) * v) :=
        fun v hv ↦ by
          have hqv := (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hmaps hv))).hasDerivAt
          exact ((hqv.comp v (by simpa using (hasDerivAt_id' v).const_mul (s : ℂ))).congr_deriv
            (mul_comm _ _)).deriv
      have hd2z : z ^ 2 * deriv (deriv qs) z =
          ((s : ℂ) * z) ^ 2 * deriv (deriv q) ((s : ℂ) * z) := by
        have hq'v := ((hq_diff.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hsz)).hasDerivAt
        have hcomp : HasDerivAt (fun v : ℂ ↦ (s : ℂ) * deriv q ((s : ℂ) * v))
            ((s : ℂ) * (deriv (deriv q) ((s : ℂ) * z) * (s : ℂ))) z :=
          ((hq'v.comp z (by simpa using (hasDerivAt_id' z).const_mul (s : ℂ))).const_mul
            (s : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        have heq : deriv qs =ᶠ[𝓝 z] fun v ↦ (s : ℂ) * deriv q ((s : ℂ) * v) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hq_d1
        rw [heq.deriv_eq, hcomp.deriv]; ring
      rw [show z * deriv qs z = ((s : ℂ) * z) * deriv q ((s : ℂ) * z) by rw [hq_d1 z hz]; ring,
        hd2z]
      exact generalizedBesselU_ode_cayley hBA (h_ne _ hsz)
  let z' : ℂ := ((s⁻¹ : ℝ) : ℂ) * w
  have hz'_mem : z' ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_lt_one₀ hs_pos]
    have h1 : ‖w‖ < R * ((‖w‖ / R + 1) / 2) := by
      calc ‖w‖ = R * (‖w‖ / R) := by field_simp [hR_pos.ne']
        _ < R * ((‖w‖ / R + 1) / 2) :=
            mul_lt_mul_of_pos_left (by linarith [(div_lt_one hR_pos).mpr hw_norm]) hR_pos
    exact h1.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hR_pos.le)
  have hsz'_eq : (s : ℂ) * z' = w := by
    dsimp only [z']; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne']; simp
  simpa [qs, q, hsz'_eq] using hqs_re z' hz'_mem

private lemma generalizedBesselU_mem_janowskiCaratheodory_of_cayleyPsi
    {p b c A B : ℝ} (hBA : B < A) (hκ_pos : 0 < p + (b + 1) / 2)
    (h_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z ≠ 1 + (A : ℂ))
    (hPsi : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ρ σ μ ν : ℝ,
      σ + μ ≤ 0 → σ ≤ -(1 + ρ ^ 2) / 2 →
      (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) ((p + (b + 1) / 2 : ℝ) : ℂ)
        (Complex.I * (ρ : ℂ)) (σ : ℂ) ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re < 0) :
    IsJanowskiCaratheodory A B (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) :=
  isJanowskiCaratheodory_of_re_cayley_pos hBA.ne' (differentiableOn_generalizedBesselU _ _ _ _)
    (generalizedBesselU_zero (besselKappa_ofReal_ne_neg_nat hκ_pos) (c : ℂ))
    (fun z hz h0 ↦ h_ne z hz (sub_eq_zero.mp h0).symm)
    (re_cayley_pos_on_ball hBA hκ_pos one_pos le_rfl h_ne hPsi)

private lemma pole_exclusion_arith {A B c κ r₀ k W_re z₀_re : ℝ}
    (h1B_pos : 0 < 1 + B) (h1B_sub : 0 < 1 - B) (hAB_pos : 0 < A - B) (h1A_pos : 0 < 1 + A)
    (hk1 : 1 ≤ k) (hκ_bound : (1 + B) * (1 + A) * |c| ≤ 4 * (A - B) * (κ - 1))
    (hr₀_lt : r₀ < 1) (hz₀_abs : |z₀_re| ≤ r₀) (hW_lb : k * (k - 1) ≤ W_re)
    (hre0 : 0 = 4 * (A - B) * (1 + B) * W_re - 8 * B * (A - B) * k ^ 2 +
      4 * κ * (A - B) * (1 + B) * k + (1 + B) ^ 2 * (1 + A) * c * z₀_re) : False := by
  have hlb_W : 4 * (A - B) * (1 + B) * (k * (k - 1)) ≤ 4 * (A - B) * (1 + B) * W_re :=
    mul_le_mul_of_nonneg_left hW_lb (by positivity)
  have hcz_abs : |c * z₀_re| ≤ |c| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (hz₀_abs.trans hr₀_lt.le)
  have hc_bound : -(1 + B) ^ 2 * (1 + A) * |c| ≤ (1 + B) ^ 2 * (1 + A) * c * z₀_re := by
    have h1 : -|c| ≤ c * z₀_re := (abs_le.mp hcz_abs).1
    nlinarith [mul_nonneg (sq_nonneg (1 + B)) h1A_pos.le]
  have hk_term : (1 + B) ^ 2 * (1 + A) * |c| ≤ 4 * (A - B) * (1 + B) * (κ - 1) * k := by
    have hκ1 : 0 ≤ κ - 1 := by nlinarith [abs_nonneg c, mul_nonneg h1B_pos.le h1A_pos.le]
    have hnn : 0 ≤ 4 * (A - B) * (1 + B) * (κ - 1) := by positivity
    nlinarith
  have hpos_sq : 0 < 4 * (A - B) * (1 - B) * k ^ 2 := by positivity
  linarith

private lemma exists_radius_ball_ne_zero {f : ℂ → ℂ} (hf : Continuous f) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀1 : r₀ < 1) (hcb : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, f z ≠ 0) :
    ∃ R : ℝ, r₀ < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, f z ≠ 0 := by
  obtain ⟨δ, hδ_pos, hthick⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_thickening_subset_open
    (isOpen_ball.inter (hf.isOpen_preimage _ isOpen_ne))
    fun z hz ↦ ⟨closedBall_subset_ball hr₀1 hz, hcb z hz⟩
  refine ⟨min ((r₀ + 1) / 2) (r₀ + δ), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun z hz ↦ ?_⟩
  have hzr : ‖z‖ < r₀ + δ := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  by_cases hle : ‖z‖ ≤ r₀
  · exact hcb z (mem_closedBall_zero_iff.mpr hle)
  · have hz_pos : 0 < ‖z‖ := hr₀.trans (lt_of_not_ge hle)
    let w : ℂ := ((r₀ / ‖z‖ : ℝ) : ℂ) * z
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr₀.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    have hdist : dist z w < δ := by
      rw [dist_eq_norm, show z - w = ((1 - r₀ / ‖z‖ : ℝ) : ℂ) * z by dsimp [w]; push_cast; ring,
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hz_pos).mpr (lt_of_not_ge hle).le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
      linarith
    exact (hthick (mem_thickening_iff.mpr ⟨w, hw_cb, hdist⟩)).2

private lemma one_add_mul_generalizedBesselU_ne_one_add_of_cayleyPsi
    {p b c A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ (p + (b + 1) / 2) - 1)
    (hPsi : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ρ σ μ ν : ℝ,
      σ + μ ≤ 0 → σ ≤ -(1 + ρ ^ 2) / 2 →
      (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) ((p + (b + 1) / 2 : ℝ) : ℂ)
        (Complex.I * (ρ : ℂ)) (σ : ℂ) ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re < 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z ≠ 1 + (A : ℂ) := by
  by_cases hB1 : B = -1
  · intro z _ hcontra
    rw [hB1, Complex.ofReal_neg, Complex.ofReal_one, add_neg_cancel, zero_mul] at hcontra
    exact (by exact_mod_cast (by linarith : (0 : ℝ) < 1 + A).ne' : 1 + (A : ℂ) ≠ 0) hcontra.symm
  have h1B_pos : 0 < 1 + B := lt_of_le_of_ne (by linarith) (fun h ↦ hB1 (by linarith))
  have h1B_sub : 0 < 1 - B := by linarith
  have hAB_pos : 0 < A - B := by linarith
  have hAB_ne : (A : ℂ) - (B : ℂ) ≠ 0 := by exact_mod_cast hAB_pos.ne'
  have hκ_pos : 0 < p + (b + 1) / 2 := by
    linarith [(le_max_left 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0]
  have hu0 : generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) 0 = 1 :=
    generalizedBesselU_zero (besselKappa_ofReal_ne_neg_nat hκ_pos) (c : ℂ)
  have hu_cont : Continuous (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) :=
    (differentiable_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)).continuous
  intro z₁ hz₁ h_eq₁
  let K : Set ℂ := Metric.closedBall (0 : ℂ) ‖z₁‖ ∩
    {z : ℂ | (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z = 1 + (A : ℂ)}
  obtain ⟨z₀, hz₀_K, hz₀_min⟩ :=
    ((isCompact_closedBall (0 : ℂ) ‖z₁‖).inter_right
      (isClosed_singleton.preimage (continuous_const.mul hu_cont))).exists_isMinOn
      ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, h_eq₁⟩ continuous_norm.continuousOn
  let r₀ : ℝ := ‖z₀‖
  have h0_not_K : (0 : ℂ) ∉ K := fun ⟨_, h⟩ ↦ by
    change (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) 0 = 1 + (A : ℂ) at h
    rw [hu0, mul_one] at h; exact hAB_ne (by linear_combination -h)
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr fun h ↦ h0_not_K (h ▸ hz₀_K)
  have hr₀_lt : r₀ < 1 :=
    (mem_closedBall_zero_iff.mp hz₀_K.1).trans_lt (mem_ball_zero_iff.mp hz₁)
  have hball_ne : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      (1 + (B : ℂ)) * generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w ≠ 1 + (A : ℂ) :=
    fun w hw hweq ↦ by
      have hmin : r₀ ≤ ‖w‖ := hz₀_min ⟨mem_closedBall_zero_iff.mpr
        ((mem_ball_zero_iff.mp hw).le.trans (mem_closedBall_zero_iff.mp hz₀_K.1)), hweq⟩
      linarith [mem_ball_zero_iff.mp hw]
  have hq_re_ball := re_cayley_pos_on_ball hBA hκ_pos hr₀_pos hr₀_lt.le hball_ne hPsi
  let q := besselCayley p b c A B
  have hnorm_ball : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      ‖generalizedBesselU p b c w - 1‖ ≤ ‖(A : ℂ) - (B : ℂ) * generalizedBesselU p b c w‖ := by
    intro w hw
    have hq_pos : 0 < (q w).re := hq_re_ball w hw
    have hden_w : (1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU p b c w ≠ 0 :=
      fun h0 ↦ hball_ne w hw (sub_eq_zero.mp h0).symm
    have hns_lt : ‖q w - 1‖ ^ 2 < ‖q w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith [show Complex.normSq (q w + 1) - Complex.normSq (q w - 1) = 4 * (q w).re by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
          Complex.add_im, Complex.sub_im, Complex.one_im]; ring]
    have hnorm_lt : ‖q w - 1‖ < ‖q w + 1‖ := by
      nlinarith [norm_nonneg (q w - 1), norm_nonneg (q w + 1)]
    have hq_mul : q w * ((1 + (A : ℂ)) - (1 + (B : ℂ)) * generalizedBesselU p b c w) =
        -((1 - (A : ℂ)) - (1 - (B : ℂ)) * generalizedBesselU p b c w) := by
      dsimp only [q, besselCayley]; rw [neg_mul, div_mul_cancel₀ _ hden_w]
    rw [eq_div_of_mul_eq hden_w (by linear_combination hq_mul :
        (q w - 1) * _ = 2 * (generalizedBesselU p b c w - 1)),
      eq_div_of_mul_eq hden_w (by linear_combination hq_mul :
        (q w + 1) * _ = 2 * ((A : ℂ) - (B : ℂ) * generalizedBesselU p b c w)),
      norm_div, norm_div, norm_mul, norm_mul,
      div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hden_w),
      mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < ‖(2 : ℂ)‖)] at hnorm_lt
    exact hnorm_lt.le
  have hnorm_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀,
      ‖generalizedBesselU p b c z - 1‖ ≤ ‖(A : ℂ) - (B : ℂ) * generalizedBesselU p b c z‖ := by
    intro z hz
    have hcL : Continuous (fun t : ℝ ↦ ‖generalizedBesselU p b c ((t : ℂ) * z) - 1‖) :=
      ((hu_cont.comp (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm
    have hcR : Continuous
        (fun t : ℝ ↦ ‖(A : ℂ) - (B : ℂ) * generalizedBesselU p b c ((t : ℂ) * z)‖) :=
      (continuous_const.sub (continuous_const.mul
        (hu_cont.comp (Complex.continuous_ofReal.mul continuous_const)))).norm
    have hlimL : Tendsto (fun t : ℝ ↦ ‖generalizedBesselU p b c ((t : ℂ) * z) - 1‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖generalizedBesselU p b c z - 1‖) := by
      simpa using (hcL.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun t : ℝ ↦ ‖(A : ℂ) - (B : ℂ) * generalizedBesselU p b c ((t : ℂ) * z)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖(A : ℂ) - (B : ℂ) * generalizedBesselU p b c z‖) := by
      simpa using (hcR.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    refine hnorm_ball ((t : ℂ) * z) ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hzr : ‖z‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz
    nlinarith [ht.1, ht.2, hr₀_pos, norm_nonneg z, hzr]
  have hden_ω_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀,
      (A : ℂ) - (B : ℂ) * generalizedBesselU p b c z ≠ 0 := fun z hz h0 ↦ by
    have hle := hnorm_cb z hz; rw [h0, norm_zero] at hle
    have hu1 : generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) z = 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    rw [hu1, mul_one] at h0; exact hAB_ne h0
  obtain ⟨R, hr₀R, _, hden_R⟩ := exists_radius_ball_ne_zero
    (continuous_const.sub (continuous_const.mul hu_cont)) hr₀_pos hr₀_lt hden_ω_cb
  let ω : ℂ → ℂ := fun z ↦
    (generalizedBesselU p b c z - 1) / ((A : ℂ) - (B : ℂ) * generalizedBesselU p b c z)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    ((differentiableOn_generalizedBesselU _ _ _ _).sub (differentiableOn_const 1)).div
      ((differentiableOn_const _).sub
        ((differentiableOn_const _).mul (differentiableOn_generalizedBesselU _ _ _ _))) hden_R
  have hz₀_eq : (1 + (B : ℂ)) * generalizedBesselU p b c z₀ = 1 + (A : ℂ) := hz₀_K.2
  have hωz₀ : ω z₀ = 1 := by
    dsimp only [ω]; rw [div_eq_iff (hden_ω_cb z₀ (mem_closedBall_zero_iff.mpr le_rfl)), one_mul]
    linear_combination hz₀_eq
  have hω_max : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r₀) z₀ := fun z hz ↦ by
    change ‖ω z‖ ≤ ‖ω z₀‖; rw [hωz₀, norm_one]; dsimp only [ω]; rw [norm_div]
    exact div_le_one_of_le₀ (hnorm_cb z hz) (norm_nonneg _)
  obtain ⟨k, hk1, hk_eq, hk2⟩ := jacks_lemma_second_order hr₀_pos hr₀R hω_diff
    (by simp [ω, hu0]) rfl hω_max (by rw [hωz₀]; exact one_ne_zero)
  rw [hωz₀, div_one] at hk_eq hk2
  have hrel_on : ∀ z ∈ Metric.ball (0 : ℂ) R,
      generalizedBesselU p b c z * (1 + (B : ℂ) * ω z) = 1 + (A : ℂ) * ω z := fun z hz ↦ by
    have hω_mul : ω z * ((A : ℂ) - (B : ℂ) * generalizedBesselU p b c z) =
        generalizedBesselU p b c z - 1 := by dsimp only [ω]; exact div_mul_cancel₀ _ (hden_R z hz)
    linear_combination -hω_mul
  have hdu_on : ∀ z ∈ Metric.ball (0 : ℂ) R,
      deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z * (1 + (B : ℂ) * ω z) +
        (B : ℂ) * generalizedBesselU p b c z * deriv ω z = (A : ℂ) * deriv ω z := fun z hz ↦ by
    have huz := ((differentiable_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z).hasDerivAt
    have hωz := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hev : (fun w ↦ generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) w * (1 + (B : ℂ) * ω w)) =ᶠ[𝓝 z]
        fun w ↦ 1 + (A : ℂ) * ω w := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hrel_on
    linear_combination (huz.fun_mul ((hωz.const_mul (B : ℂ)).const_add 1)).deriv.symm.trans
      (hev.deriv_eq.trans ((hωz.const_mul (A : ℂ)).const_add 1).deriv)
  have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; exact hr₀R
  have hd2u_z₀ : deriv (deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ))) z₀ * (1 + (B : ℂ)) +
      2 * (B : ℂ) * deriv (generalizedBesselU p b c) z₀ * deriv ω z₀ +
      (B : ℂ) * generalizedBesselU p b c z₀ * deriv (deriv ω) z₀ =
      (A : ℂ) * deriv (deriv ω) z₀ := by
    have huz := ((differentiable_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z₀).hasDerivAt
    have hduz := (((differentiableOn_generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ) Set.univ).deriv
      isOpen_univ).differentiableAt (isOpen_univ.mem_nhds (mem_univ z₀))).hasDerivAt
    have hωz := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt
    have hω'z := ((hω_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt
    have hev : (fun w ↦ deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) w *
        (1 + (B : ℂ) * ω w) + (B : ℂ) * generalizedBesselU p b c w * deriv ω w) =ᶠ[𝓝 z₀]
        fun w ↦ (A : ℂ) * deriv ω w := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_R) hdu_on
    have hEq := ((hduz.fun_mul ((hωz.const_mul (B : ℂ)).const_add 1)).fun_add
      ((huz.const_mul (B : ℂ)).fun_mul hω'z)).deriv.symm.trans
      (hev.deriv_eq.trans (hω'z.const_mul (A : ℂ)).deriv)
    rw [hωz₀, mul_one] at hEq; linear_combination hEq
  have hdu_z₀ : deriv (generalizedBesselU (p : ℂ) (b : ℂ) (c : ℂ)) z₀ * (1 + (B : ℂ)) =
      ((A : ℂ) - (B : ℂ) * generalizedBesselU p b c z₀) * deriv ω z₀ := by
    have h1 := hdu_on z₀ hz₀_R; rw [hωz₀, mul_one] at h1; linear_combination h1
  have hode := generalizedBesselU_ode (p : ℂ) (b : ℂ) (c : ℂ) z₀
  rw [besselKappa_ofReal] at hode
  let W : ℂ := z₀ ^ 2 * deriv (deriv ω) z₀
  have h2 : (1 + (B : ℂ)) ^ 2 * (z₀ * deriv (generalizedBesselU p b c) z₀) =
      ((A : ℂ) - (B : ℂ)) * (k : ℂ) := by
    have hk' : z₀ * deriv ω z₀ = (k : ℂ) := hk_eq
    linear_combination (1 + (B : ℂ)) * z₀ * hdu_z₀ -
      (B : ℂ) * (z₀ * deriv ω z₀) * hz₀_eq + ((A : ℂ) - (B : ℂ)) * hk'
  have h3 : (1 + (B : ℂ)) ^ 3 * (z₀ ^ 2 * deriv (deriv (generalizedBesselU p b c)) z₀) =
      ((A : ℂ) - (B : ℂ)) * (1 + (B : ℂ)) * W -
        2 * (B : ℂ) * ((A : ℂ) - (B : ℂ)) * (k : ℂ) ^ 2 := by
    have hk' : z₀ * deriv ω z₀ = (k : ℂ) := hk_eq
    dsimp only [W]
    linear_combination (1 + (B : ℂ)) ^ 2 * z₀ ^ 2 * hd2u_z₀ -
      (1 + (B : ℂ)) * (B : ℂ) * W * hz₀_eq - 2 * (B : ℂ) * (z₀ * deriv ω z₀) * h2 -
      2 * (B : ℂ) * ((A : ℂ) - (B : ℂ)) * (k : ℂ) * hk'
  have hcomb : (0 : ℂ) =
      ((4 * (A - B) * (1 + B) : ℝ) : ℂ) * W - ((8 * B * (A - B) * k ^ 2 : ℝ) : ℂ) +
      ((4 * (p + (b + 1) / 2) * (A - B) * (1 + B) * k : ℝ) : ℂ) +
      (((1 + B) ^ 2 * (1 + A) * c : ℝ) : ℂ) * z₀ := by
    push_cast at hode ⊢
    linear_combination -(1 + (B : ℂ)) ^ 3 * hode + 4 * h3 +
      4 * ((p : ℂ) + ((b : ℂ) + 1) / 2) * (1 + (B : ℂ)) * h2 +
      (1 + (B : ℂ)) ^ 2 * (c : ℂ) * z₀ * hz₀_eq
  have hre0 := congrArg Complex.re hcomb
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re] at hre0
  have hκ_bound : (1 + B) * (1 + A) * |c| ≤ 4 * (A - B) * ((p + (b + 1) / 2) - 1) := by
    have h4 := (le_max_right 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4; linarith
  exact pole_exclusion_arith h1B_pos h1B_sub hAB_pos (by linarith) hk1 hκ_bound hr₀_lt
    (Complex.abs_re_le_norm z₀) hk2 hre0

private lemma generalizedBesselU_mem_janowskiCaratheodory_zero {p b : ℝ}
    (hκ_pos : 0 < p + (b + 1) / 2) (A B : ℝ) :
    IsJanowskiCaratheodory A B (generalizedBesselU (p : ℂ) (b : ℂ) (0 : ℝ)) := by
  have hu_eq : ∀ z : ℂ, generalizedBesselU (p : ℂ) (b : ℂ) (0 : ℝ) z = 1 := fun z ↦ by
    rw [Complex.ofReal_zero, generalizedBesselU_def,
      show -(0 : ℂ) * z / 4 = -(0 : ℂ) * (0 : ℂ) / 4 by ring, ← generalizedBesselU_def,
      generalizedBesselU_zero (besselKappa_ofReal_ne_neg_nat hκ_pos) 0]
  rw [isJanowskiCaratheodory_iff, Complex.isSubordinate_iff]
  exact ⟨differentiableOn_generalizedBesselU _ _ _ _, hu_eq 0, fun _ ↦ 0, Complex.isSchwarzMap_zero,
    fun z _ ↦ by rw [hu_eq z, Function.comp_apply, janowskiMoebius_zero]⟩

end CayleyODEAndPoleExclusion

section InclusionTheorems

private lemma generalizedBesselU_eq_of_besselKappa_eq {p b : ℂ} {κ : ℝ}
    (hκ : besselKappa p b = (κ : ℂ)) (w : ℂ) :
    generalizedBesselU p b w = generalizedBesselU (κ : ℂ) ((-1 : ℝ) : ℂ) w := by
  have hk : besselKappa (κ : ℂ) ((-1 : ℝ) : ℂ) = (κ : ℂ) := by
    rw [besselKappa_apply]; push_cast; ring
  ext z
  simp only [generalizedBesselU_def, hκ, hk]

private def janwLeBranch (A B c κ₁ : ℝ) : Prop :=
  (|2 * κ₁ * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| ≥
      (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
    κ₁ ^ 2 + κ₁ * (1 + B) / (1 - B) -
      |(κ₁ * (A + B) / (2 * (A - B))) * c +
        ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c| ≥
      ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
  (|2 * κ₁ * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| <
      (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
    (κ₁ * (A + B) / (2 * (A - B)) * c +
      (1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B)) * c) ^ 2 ≤
      (c ^ 2 / 4) * (κ₁ ^ 2 + κ₁ * (1 + B) / (1 - B) -
        ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))

private def janwGeBranch (A B c κ₁ : ℝ) : Prop :=
  (|κ₁ * (1 + B) ^ 3 * (A + B) * c + 8 * B * (1 - B ^ 2) * (1 + A) * c| ≥
      (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
    κ₁ ^ 2 + 16 * κ₁ * (B * (1 - B) / (1 + B) ^ 3) -
      |(κ₁ * (A + B) / (2 * (A - B))) * c +
        (4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B))) * c| ≥
      ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
  (|(κ₁ * (A + B) * (1 + B) ^ 3 + 8 * B * (1 - B ^ 2) * (1 + A)) * c| <
      (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
    (κ₁ * (A + B) / (2 * (A - B)) * c +
      4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B)) * c) ^ 2 ≤
      (c ^ 2 / 4) * (κ₁ ^ 2 + 16 * κ₁ * (B * (1 - B) / (1 + B) ^ 3) -
        ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))

private lemma pos_of_janwLeBranch {A B c κ₁ : ℝ} (hB_ge : -1 ≤ B) (hBA : B < A) (hc : c ≠ 0)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ₁)
    (hbranch : janwLeBranch A B c κ₁) : 0 < κ₁ := by
  by_cases hB1 : B = -1
  · subst hB1; by_contra hle
    have hκ0 : κ₁ = 0 := le_antisymm (by linarith) ((le_max_left _ _).trans h0)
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

private lemma regime_le_bound {B : ℝ} (hB_ge : -1 ≤ B) (hB_le : B ≤ 3 - 2 * Real.sqrt 2)
    (hB_lt1 : B < 1) (ρ : ℝ) :
    ((1 + B) / (2 * (1 - B))) * ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) ≤
      (1 - B ^ 2) * (1 + ρ ^ 2) ^ 2 / 2 := by
  have h1B_pos : 0 < 1 - B := by linarith
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hquad : 0 ≤ B ^ 2 - 6 * B + 1 := by
    have hsq : 8 ≤ (3 - B) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hpoly : 0 ≤ (1 + B) * ρ ^ 2 * ((1 - B) ^ 2 * ρ ^ 2 + (B ^ 2 - 6 * B + 1)) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg ρ))
      (by nlinarith [sq_nonneg (1 - B), sq_nonneg ρ])
  have hid : (1 - B) * ((1 - B ^ 2) * (1 + ρ ^ 2) ^ 2 / 2 -
      ((1 + B) / (2 * (1 - B))) * ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2)) =
      (1 / 2) * ((1 + B) * ρ ^ 2 * ((1 - B) ^ 2 * ρ ^ 2 + (B ^ 2 - 6 * B + 1))) := by
    field_simp [h1B_pos.ne']; ring
  nlinarith

private lemma regime_ge_bound {B : ℝ} (hB_ge : 3 - 2 * Real.sqrt 2 ≤ B) (hB_lt1 : B < 1) (ρ : ℝ) :
    (8 * B * (1 - B) / (1 + B) ^ 3) * ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2) ≤
      (1 - B ^ 2) * (1 + ρ ^ 2) ^ 2 / 2 := by
  have hsqrt_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
  have h1B_pos : 0 < 1 + B := by linarith
  have hid : 2 * (1 + B) ^ 3 * ((1 - B ^ 2) * (1 + ρ ^ 2) ^ 2 / 2 -
      (8 * B * (1 - B) / (1 + B) ^ 3) * ((1 - B) ^ 2 + (1 + B) ^ 2 * ρ ^ 2)) =
      (1 - B) * ((1 + B) ^ 2 * ρ ^ 2 + (B ^ 2 - 6 * B + 1)) ^ 2 := by
    field_simp [h1B_pos.ne']; ring
  have hpos_den : 0 < 2 * (1 + B) ^ 3 := by positivity
  nlinarith [mul_nonneg (show 0 ≤ 1 - B by linarith)
    (sq_nonneg ((1 + B) ^ 2 * ρ ^ 2 + (B ^ 2 - 6 * B + 1)))]

private lemma psi_lt_zero_of_le {A B c κ : ℝ} (hB_ge : -1 ≤ B) (hB_le : B ≤ 3 - 2 * Real.sqrt 2)
    (hBA : B < A) (hA : A ≤ 1) (hc : c ≠ 0)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1)
    (hbranch : janwLeBranch A B c (κ - 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ρ σ μ ν : ℝ}
    (hσ : σ ≤ -(1 + ρ ^ 2) / 2) (hσμ : σ + μ ≤ 0) :
    (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) (κ : ℂ) (Complex.I * (ρ : ℂ)) (σ : ℂ)
      ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re < 0 := by
  have h1B : 0 < 1 - B := by linarith
  have hAB : 0 < A - B := by linarith
  have hκ_gt : 1 < κ := by linarith [pos_of_janwLeBranch hB_ge hBA hc h0 hbranch]
  let n : ℝ := ((κ - 1) * (A + B) / (2 * (A - B)) +
    ((1 + B) / (2 * (1 - B))) * (1 + B) * (1 + A) / (2 * (A - B))) * c
  have hn_eq : n = ((κ - 1) * (A + B) / (2 * (A - B))) * c +
      ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c := by
    dsimp only [n]; field_simp [h1B.ne', hAB.ne']; ring
  have hfac_pos : 0 < 4 * (1 - B) * (A - B) := by positivity
  have hg_eq : 2 * (κ - 1) * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c =
      4 * (1 - B) * (A - B) * n := by rw [hn_eq]; field_simp [h1B.ne', hAB.ne']; ring
  have h2m_eq : (1 / 2) * (A - B) * (1 - B) * c ^ 2 =
      4 * (1 - B) * (A - B) * (2 * (c ^ 2 / 16)) := by ring
  have hbranch' :
      let m := c ^ 2 / 16
      let r := (κ - 1) ^ 2 + 2 * ((1 + B) / (2 * (1 - B))) * (κ - 1) -
        ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2
      (2 * m ≤ |n| ∧ 0 ≤ m + r - |n|) ∨ (|n| < 2 * m ∧ n ^ 2 ≤ 4 * m * r) := by
    rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [hg_eq, h2m_eq, abs_mul, abs_of_pos hfac_pos] at h1
      refine ⟨(mul_le_mul_iff_right₀ hfac_pos).mp h1, ?_⟩
      rw [show c ^ 2 / 16 + ((κ - 1) ^ 2 + 2 * ((1 + B) / (2 * (1 - B))) * (κ - 1) -
          ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) - |n| =
          (κ - 1) ^ 2 + (κ - 1) * (1 + B) / (1 - B) - |n| -
            ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2 by
        field_simp [h1B.ne', hAB.ne']; ring, hn_eq]; linarith
    · right; rw [hg_eq, h2m_eq, abs_mul, abs_of_pos hfac_pos] at h1
      refine ⟨(mul_lt_mul_iff_right₀ hfac_pos).mp h1, ?_⟩
      rw [show 4 * (c ^ 2 / 16) * ((κ - 1) ^ 2 + 2 * ((1 + B) / (2 * (1 - B))) * (κ - 1) -
          ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) =
          (c ^ 2 / 4) * ((κ - 1) ^ 2 + (κ - 1) * (1 + B) / (1 - B) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) by
        field_simp [h1B.ne']; ring, hn_eq]; exact h2
  exact re_cayleyPsi_lt_zero hB_ge hBA hA hc (regime_le_bound hB_ge hB_le (by linarith)) h0 hκ_gt
    hbranch' hz hσ hσμ

private lemma psi_lt_zero_of_ge {A B c κ : ℝ} (hB_ge : 3 - 2 * Real.sqrt 2 ≤ B)
    (hBA : B < A) (hA : A ≤ 1) (hc : c ≠ 0)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1)
    (hbranch : janwGeBranch A B c (κ - 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ρ σ μ ν : ℝ}
    (hσ : σ ≤ -(1 + ρ ^ 2) / 2) (hσμ : σ + μ ≤ 0) :
    (cayleyPsi (A : ℂ) (B : ℂ) (c : ℂ) (κ : ℂ) (Complex.I * (ρ : ℂ)) (σ : ℂ)
      ((μ : ℂ) + Complex.I * (ν : ℂ)) z).re < 0 := by
  have hsqrt_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
  have h1B_pos : 0 < 1 + B := by linarith
  have hAB : 0 < A - B := by linarith
  have h1A : 0 < 1 + A := by linarith
  let K : ℝ := 8 * B * (1 - B) / (1 + B) ^ 3
  have hκ_gt : 1 < κ := by
    have hpos : 0 < ((1 + B) * (1 + A) / (4 * (A - B))) * |c| :=
      mul_pos (by positivity) (abs_pos.mpr hc)
    linarith [(le_max_right _ _).trans h0]
  let n : ℝ := ((κ - 1) * (A + B) / (2 * (A - B)) + K * (1 + B) * (1 + A) / (2 * (A - B))) * c
  have hn_eq : n = ((κ - 1) * (A + B) / (2 * (A - B))) * c +
      (4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B))) * c := by
    dsimp only [n, K]; field_simp [h1B_pos.ne', hAB.ne']; ring
  have hfac_pos : 0 < 2 * (1 + B) ^ 3 * (A - B) := by positivity
  have hg1_eq : (κ - 1) * (1 + B) ^ 3 * (A + B) * c + 8 * B * (1 - B ^ 2) * (1 + A) * c =
      2 * (1 + B) ^ 3 * (A - B) * n := by rw [hn_eq]; field_simp [h1B_pos.ne', hAB.ne']; ring
  have hg2_eq : ((κ - 1) * (A + B) * (1 + B) ^ 3 + 8 * B * (1 - B ^ 2) * (1 + A)) * c =
      2 * (1 + B) ^ 3 * (A - B) * n := by rw [hn_eq]; field_simp [h1B_pos.ne', hAB.ne']; ring
  have h2m_eq : (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 =
      2 * (1 + B) ^ 3 * (A - B) * (2 * (c ^ 2 / 16)) := by ring
  have h2K_eq : 2 * K * (κ - 1) = 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) := by
    dsimp only [K]; ring
  have hbranch' :
      let m := c ^ 2 / 16
      let r := (κ - 1) ^ 2 + 2 * K * (κ - 1) - ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2
      (2 * m ≤ |n| ∧ 0 ≤ m + r - |n|) ∨ (|n| < 2 * m ∧ n ^ 2 ≤ 4 * m * r) := by
    rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [hg1_eq, h2m_eq, abs_mul, abs_of_pos hfac_pos] at h1
      refine ⟨(mul_le_mul_iff_right₀ hfac_pos).mp h1, ?_⟩
      rw [show c ^ 2 / 16 + ((κ - 1) ^ 2 + 2 * K * (κ - 1) -
          ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) - |n| =
          (κ - 1) ^ 2 + 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) - |n| -
            ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2 by
        rw [h2K_eq]; field_simp [hAB.ne']; ring, hn_eq]; linarith
    · right; rw [hg2_eq, h2m_eq, abs_mul, abs_of_pos hfac_pos] at h1
      refine ⟨(mul_lt_mul_iff_right₀ hfac_pos).mp h1, ?_⟩
      rw [show 4 * (c ^ 2 / 16) * ((κ - 1) ^ 2 + 2 * K * (κ - 1) -
          ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) =
          (c ^ 2 / 4) * ((κ - 1) ^ 2 + 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2) by rw [h2K_eq]; ring, hn_eq]
      exact h2
  exact re_cayleyPsi_lt_zero (by linarith) hBA hA hc
    (regime_ge_bound hB_ge (by linarith)) h0 hκ_gt hbranch' hz hσ hσμ

/-- **Janowski Carathéodory inclusion for $u_{p,b,c}$ when $-1 \le B \le 3 - 2\sqrt{2}$**:
for complex parameters $p, b \in \mathbb{C}$ and real parameters $c, \kappa, A, B \in \mathbb{R}$
with $\kappa = p + (b + 1) / 2$, under the parameter inequalities and explicit boundary
nonvanishing hypothesis $(1 + B) u_{p,b,c}(z) \neq 1 + A$ on `Metric.ball 0 1`, the function
$u_{p,b,c}$ belongs to `IsJanowskiCaratheodory A B`. -/
theorem generalizedBesselU_mem_janowskiCaratheodory_of_le
    {p b : ℂ} {c κ A B : ℝ} (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hB_le : B ≤ 3 - 2 * Real.sqrt 2) (hBA : B < A) (hA : A ≤ 1)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1)
    (hbranch :
      (|2 * (κ - 1) * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| ≥
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        (κ - 1) ^ 2 + (κ - 1) * (1 + B) / (1 - B) -
          |((κ - 1) * (A + B) / (2 * (A - B))) * c +
            ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|2 * (κ - 1) * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| <
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        ((κ - 1) * (A + B) / (2 * (A - B)) * c +
          (1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B)) * c) ^ 2 ≤
          (c ^ 2 / 4) * ((κ - 1) ^ 2 + (κ - 1) * (1 + B) / (1 - B) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2)))
    (h_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + (B : ℂ)) * generalizedBesselU p b (c : ℂ) z ≠ 1 + (A : ℂ)) :
    IsJanowskiCaratheodory A B (generalizedBesselU p b (c : ℂ)) := by
  have hu_eq := generalizedBesselU_eq_of_besselKappa_eq hκ (c : ℂ)
  rw [hu_eq] at h_ne ⊢
  have hκ0 : κ + (-1 + 1) / 2 = κ := by ring
  have hκ_pos : 0 < κ + (-1 + 1) / 2 := by
    linarith [(le_max_left 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0]
  by_cases hc : c = 0
  · subst hc; exact generalizedBesselU_mem_janowskiCaratheodory_zero hκ_pos A B
  · exact generalizedBesselU_mem_janowskiCaratheodory_of_cayleyPsi hBA hκ_pos h_ne
      fun z hz ρ σ μ ν hσμ hσ ↦ by
        rw [hκ0]
        exact psi_lt_zero_of_le hB_ge hB_le hBA hA hc h0 hbranch hz hσ hσμ

/-- **Unconditional Janowski Carathéodory inclusion for $u_{p,b,c}$ when
$-1 \le B \le 3 - 2\sqrt{2}$**: derives $(1 + B) u_{p,b,c}(z) \neq 1 + A$ on `Metric.ball 0 1`
automatically via the second-order Jack lemma. -/
theorem generalizedBesselU_mem_janowskiCaratheodory_of_le'
    {p b : ℂ} {c κ A B : ℝ} (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : -1 ≤ B) (hB_le : B ≤ 3 - 2 * Real.sqrt 2) (hBA : B < A) (hA : A ≤ 1)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1)
    (hbranch :
      (|2 * (κ - 1) * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| ≥
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        (κ - 1) ^ 2 + (κ - 1) * (1 + B) / (1 - B) -
          |((κ - 1) * (A + B) / (2 * (A - B))) * c +
            ((1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|2 * (κ - 1) * (1 - B) * (A + B) * c + (1 + B) ^ 2 * (1 + A) * c| <
          (1 / 2) * (A - B) * (1 - B) * c ^ 2 ∧
        ((κ - 1) * (A + B) / (2 * (A - B)) * c +
          (1 + B) ^ 2 * (1 + A) / (4 * (1 - B) * (A - B)) * c) ^ 2 ≤
          (c ^ 2 / 4) * ((κ - 1) ^ 2 + (κ - 1) * (1 + B) / (1 - B) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))) :
    IsJanowskiCaratheodory A B (generalizedBesselU p b (c : ℂ)) := by
  have hu_eq := generalizedBesselU_eq_of_besselKappa_eq hκ (c : ℂ)
  have hκ0 : κ + (-1 + 1) / 2 = κ := by ring
  have hκ_pos : 0 < κ + (-1 + 1) / 2 := by
    linarith [(le_max_left 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0]
  by_cases hc : c = 0
  · subst hc; rw [hu_eq]; exact generalizedBesselU_mem_janowskiCaratheodory_zero hκ_pos A B
  · refine generalizedBesselU_mem_janowskiCaratheodory_of_le hκ hB_ge hB_le hBA hA h0 hbranch ?_
    rw [hu_eq]
    exact one_add_mul_generalizedBesselU_ne_one_add_of_cayleyPsi hB_ge hBA hA (by rwa [hκ0])
      fun z hz ρ σ μ ν hσμ hσ ↦ by
        rw [hκ0]
        exact psi_lt_zero_of_le hB_ge hB_le hBA hA hc h0 hbranch hz hσ hσμ

/-- **Janowski Carathéodory inclusion for $u_{p,b,c}$ when $3 - 2\sqrt{2} \le B < A \le 1$**:
for complex parameters $p, b \in \mathbb{C}$ and real parameters $c, \kappa, A, B \in \mathbb{R}$
with $\kappa = p + (b + 1) / 2$, under the parameter inequalities and explicit boundary
nonvanishing hypothesis $(1 + B) u_{p,b,c}(z) \neq 1 + A$ on `Metric.ball 0 1`, the function
$u_{p,b,c}$ belongs to `IsJanowskiCaratheodory A B`. -/
theorem generalizedBesselU_mem_janowskiCaratheodory_of_ge
    {p b : ℂ} {c κ A B : ℝ} (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : 3 - 2 * Real.sqrt 2 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1)
    (hbranch :
      (|(κ - 1) * (1 + B) ^ 3 * (A + B) * c + 8 * B * (1 - B ^ 2) * (1 + A) * c| ≥
          (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
        (κ - 1) ^ 2 + 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) -
          |((κ - 1) * (A + B) / (2 * (A - B))) * c +
            (4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|((κ - 1) * (A + B) * (1 + B) ^ 3 + 8 * B * (1 - B ^ 2) * (1 + A)) * c| <
          (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
        ((κ - 1) * (A + B) / (2 * (A - B)) * c +
          4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B)) * c) ^ 2 ≤
          (c ^ 2 / 4) * ((κ - 1) ^ 2 + 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2)))
    (h_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + (B : ℂ)) * generalizedBesselU p b (c : ℂ) z ≠ 1 + (A : ℂ)) :
    IsJanowskiCaratheodory A B (generalizedBesselU p b (c : ℂ)) := by
  have hu_eq := generalizedBesselU_eq_of_besselKappa_eq hκ (c : ℂ)
  rw [hu_eq] at h_ne ⊢
  have hκ0 : κ + (-1 + 1) / 2 = κ := by ring
  have hκ_pos : 0 < κ + (-1 + 1) / 2 := by
    linarith [(le_max_left 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0]
  by_cases hc : c = 0
  · subst hc; exact generalizedBesselU_mem_janowskiCaratheodory_zero hκ_pos A B
  · exact generalizedBesselU_mem_janowskiCaratheodory_of_cayleyPsi hBA hκ_pos h_ne
      fun z hz ρ σ μ ν hσμ hσ ↦ by
        rw [hκ0]
        exact psi_lt_zero_of_ge hB_ge hBA hA hc h0 hbranch hz hσ hσμ

/-- **Unconditional Janowski Carathéodory inclusion for $u_{p,b,c}$ when
$3 - 2\sqrt{2} \le B < A \le 1$**: derives $(1 + B) u_{p,b,c}(z) \neq 1 + A$ on `Metric.ball 0 1`
automatically via the second-order Jack lemma. -/
theorem generalizedBesselU_mem_janowskiCaratheodory_of_ge'
    {p b : ℂ} {c κ A B : ℝ} (hκ : besselKappa p b = (κ : ℂ))
    (hB_ge : 3 - 2 * Real.sqrt 2 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (h0 : max 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|) ≤ κ - 1)
    (hbranch :
      (|(κ - 1) * (1 + B) ^ 3 * (A + B) * c + 8 * B * (1 - B ^ 2) * (1 + A) * c| ≥
          (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
        (κ - 1) ^ 2 + 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) -
          |((κ - 1) * (A + B) / (2 * (A - B))) * c +
            (4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B))) * c| ≥
          ((1 - A ^ 2) * (1 - B ^ 2) / (16 * (A - B) ^ 2)) * c ^ 2) ∨
      (|((κ - 1) * (A + B) * (1 + B) ^ 3 + 8 * B * (1 - B ^ 2) * (1 + A)) * c| <
          (c ^ 2 / 4) * (A - B) * (1 + B) ^ 3 ∧
        ((κ - 1) * (A + B) / (2 * (A - B)) * c +
          4 * B * (1 - B ^ 2) * (1 + A) / ((1 + B) ^ 3 * (A - B)) * c) ^ 2 ≤
          (c ^ 2 / 4) * ((κ - 1) ^ 2 + 16 * (κ - 1) * (B * (1 - B) / (1 + B) ^ 3) -
            ((1 - A * B) ^ 2 / (16 * (A - B) ^ 2)) * c ^ 2))) :
    IsJanowskiCaratheodory A B (generalizedBesselU p b (c : ℂ)) := by
  have hu_eq := generalizedBesselU_eq_of_besselKappa_eq hκ (c : ℂ)
  have hκ0 : κ + (-1 + 1) / 2 = κ := by ring
  have hκ_pos : 0 < κ + (-1 + 1) / 2 := by
    linarith [(le_max_left 0 (((1 + B) * (1 + A) / (4 * (A - B))) * |c|)).trans h0]
  by_cases hc : c = 0
  · subst hc; rw [hu_eq]; exact generalizedBesselU_mem_janowskiCaratheodory_zero hκ_pos A B
  · have hsqrt_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
      have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
    refine generalizedBesselU_mem_janowskiCaratheodory_of_ge hκ hB_ge hBA hA h0 hbranch ?_
    rw [hu_eq]
    exact one_add_mul_generalizedBesselU_ne_one_add_of_cayleyPsi (by linarith) hBA hA (by rwa [hκ0])
      fun z hz ρ σ μ ν hσμ hσ ↦ by
        rw [hκ0]
        exact psi_lt_zero_of_ge hB_ge hBA hA hc h0 hbranch hz hσ hσμ

end InclusionTheorems

section Witnesses

private lemma sqrt2_inclusion_bounds :
    -1 / 2 ≤ 3 - 2 * Real.sqrt 2 ∧ 3 - 2 * Real.sqrt 2 ≤ 1 / 2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

/-- Non-degenerate interior intended-domain witness for the first branch of
`generalizedBesselU_mem_janowskiCaratheodory_of_le'` (`p = 5/2 + I`, `b = 2 - 2*I`, `κ = 4`,
`c = 1`, `A = 3/4`, `B = -1/2`, satisfying `1 + B ≠ 0`, `1 - A ≠ 0`, `A + B ≠ 0`, and `c ≠ 0`). -/
theorem witness_thm_janw_cc_branch1 :
    IsJanowskiCaratheodory (3 / 4) (-1 / 2)
      (generalizedBesselU (5 / 2 + Complex.I) (2 - 2 * Complex.I) ((1 : ℝ) : ℂ)) :=
  generalizedBesselU_mem_janowskiCaratheodory_of_le' (κ := 4)
    (by rw [besselKappa_apply]; push_cast; ring)
    (by norm_num) sqrt2_inclusion_bounds.1 (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Non-degenerate interior intended-domain witness for the second branch of
`generalizedBesselU_mem_janowskiCaratheodory_of_le'` (`p = -1/12 + I`, `b = 2 - 2*I`, `κ = 17/12`,
`c = 1`, `A = 1/4`, `B = -1/2`, satisfying `1 + B ≠ 0`, `1 - A ≠ 0`, `A + B ≠ 0`, and `c ≠ 0`). -/
theorem witness_thm_janw_cc_branch2 :
    IsJanowskiCaratheodory (1 / 4) (-1 / 2)
      (generalizedBesselU (-1 / 12 + Complex.I) (2 - 2 * Complex.I) ((1 : ℝ) : ℂ)) :=
  generalizedBesselU_mem_janowskiCaratheodory_of_le' (κ := 17 / 12)
    (by rw [besselKappa_apply]; push_cast; ring)
    (by norm_num) sqrt2_inclusion_bounds.1 (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩)

/-- Non-degenerate interior intended-domain witness for
`generalizedBesselU_mem_janowskiCaratheodory_of_ge'` (`p = 35/2 + I`, `b = 2 - 2*I`, `κ = 19`,
`c = 1`, `A = 3/4`, `B = 1/2`, satisfying `1 + B ≠ 0`, `1 - A ≠ 0`, `A + B ≠ 0`, and `c ≠ 0`). -/
theorem witness_thm_janw_cc_2 :
    IsJanowskiCaratheodory (3 / 4) (1 / 2)
      (generalizedBesselU (35 / 2 + Complex.I) (2 - 2 * Complex.I) ((1 : ℝ) : ℂ)) :=
  generalizedBesselU_mem_janowskiCaratheodory_of_ge' (κ := 19)
    (by rw [besselKappa_apply]; push_cast; ring)
    sqrt2_inclusion_bounds.2 (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩)

end Witnesses

end Papers.arxiv_1506_03138
