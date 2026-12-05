module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insu Han, Dmitry Malioutov, Jinwoo Shin,
   "Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions",
   arXiv:1503.06394 (v1), https://arxiv.org/abs/1503.06394. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Papers.arxiv_1503_06394.Defs

import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chebyshev Approximation Error Bounds for Log-Determinant Estimation

This module formalizes Section 4.1 and Lemma 9 of Section 4.2 of Han, Malioutov, and Shin
(`arXiv:1503.06394v1`):

* `thm_ckn`: uniform Chebyshev interpolation error bound `4 M / ((K - 1) K ^ n)` on `[-1, 1]`
  for functions analytic and bounded by `M` on `Complex.bernsteinEllipse K`
  (Theorem 6, Section 4.1).
* `bernsteinRateK_gt_one`, `bernsteinSemiMajor_bernsteinRateK`,
  `abs_log_one_sub_sub_logOneSubChebyshevPoly_le`: Bernstein ellipse parameter `K > 1`,
  semi-major axis `(1 - δ)⁻¹`, and uniform polynomial approximation error
  `20 log(2(δ⁻¹ - 1)) / ((K - 1) K ^ n)` for `y ↦ log(1 - y)` on `[δ, 1 - δ]`
  (Section 4.1).
* `thm_dckn`: spectral trace error bound
  `|log det B - tr(p_n(I - B))| ≤ 20 d log(2(δ⁻¹ - 1)) / ((K - 1) K ^ n)` for positive
  definite `B` with spectrum in `[δ, 1 - δ]` (Lemma 7, Section 4.1).
* `lmm_neg`, `lmm_neg_strict`, `neg_aeval_logOneSubChebyshevPoly_posDef`: negativity of the
  rescaled Chebyshev polynomial on `[δ, 1 - δ]` and positive definiteness of `-p_n(I - B)`
  (Lemma 9, Section 4.2).
-/

public section

open scoped Matrix Polynomial BigOperators

namespace Papers.arxiv_1503_06394

/-! ### 1. General Bernstein-Ellipse Chebyshev Interpolation Bound (Theorem 6) -/

private lemma continuousOn_of_differentiableOn_bernsteinEllipse {K : ℝ} (hK : 1 < K)
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse K))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ)) :
    ContinuousOn f (Set.Icc (-1 : ℝ) 1) := by
  have hsub : Set.MapsTo Complex.ofReal (Set.Icc (-1 : ℝ) 1) (Complex.bernsteinEllipse K) :=
    fun x hx ↦ Complex.ofReal_Icc_subset_bernsteinEllipse hK ⟨x, hx, rfl⟩
  have hcomp : ContinuousOn (fun x : ℝ ↦ (F (x : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn hsub)
  refine hcomp.congr fun x hx ↦ ?_
  dsimp only
  rw [hF_ext x hx, Complex.ofReal_re]

private lemma chebyshevZeroProjector_apply_eq_eval_chebyshevApproxPoly {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (n : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    Polynomial.Chebyshev.chebyshevZeroProjector n ⟨fun t ↦ f t.1, hf.domRestrict⟩ x =
      (chebyshevApproxPoly f n).eval x.1 := by
  rw [Polynomial.Chebyshev.chebyshevZeroProjector_def, Lagrange.nodalProjector_def,
    Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  congr 1
  exact (chebyshevApproxPoly_eq_lagrangeInterpolate f n).symm

/-- **Chebyshev approximation error on Bernstein ellipses** (Theorem 6, Section 4.1):
if `f : ℝ → ℝ` extends to a function `F : ℂ → ℂ` complex differentiable on
`Complex.bernsteinEllipse K` (`1 < K`) with `‖F w‖ ≤ M`, then for every `n : ℕ` and
`x ∈ Set.Icc (-1 : ℝ) 1`,
`|f x - (chebyshevApproxPoly f n).eval x| ≤ 4 * M / ((K - 1) * K ^ n)`. -/
theorem thm_ckn {K M : ℝ} (hK : 1 < K) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse K))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse K, ‖F w‖ ≤ M) (n : ℕ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - (chebyshevApproxPoly f n).eval x| ≤ 4 * M / ((K - 1) * K ^ n) := by
  have hf_cont := continuousOn_of_differentiableOn_bernsteinEllipse hK hF_diff hF_ext
  let fC : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf_cont.domRestrict⟩
  have hnorm := Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le
    hK fC hF_diff (fun x ↦ hF_ext x.1 x.2) hF_bound n
  have hK0 : K ≠ 0 := (zero_lt_one.trans hK).ne'
  have hK1 : K - 1 ≠ 0 := sub_ne_zero.mpr hK.ne'
  have hrhs : 4 * M * K ^ (-(n : ℤ)) / (K - 1) = 4 * M / ((K - 1) * K ^ n) := by
    rw [zpow_neg, zpow_natCast]
    field_simp
  intro x hx
  have hpt := ContinuousMap.norm_coe_le_norm
    (fC - Polynomial.Chebyshev.chebyshevZeroProjector n fC) ⟨x, hx⟩
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
    chebyshevZeroProjector_apply_eq_eval_chebyshevApproxPoly hf_cont n ⟨x, hx⟩] at hpt
  exact hpt.trans (hrhs ▸ hnorm)

/-! ### 2. Bernstein Ellipse Properties and Approximation of `log (1 - y)` -/

/-- For `δ ∈ (0, 1 / 2)`, the Bernstein ellipse parameter
`K = (√(2 - δ) + √δ) / (√(2 - δ) - √δ)` satisfies `1 < K`. -/
theorem bernsteinRateK_gt_one {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    1 < bernsteinRateK δ := by
  have hδ0 : 0 < δ := hδ.1
  have hδhalf : δ < 1 / 2 := hδ.2
  have hs2 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hlt : Real.sqrt δ < Real.sqrt (2 - δ) := Real.sqrt_lt_sqrt hδ0.le (by linarith)
  rw [bernsteinRateK_def, one_lt_div (by linarith)]
  linarith

/-- For `δ ∈ (0, 1 / 2)`, the Bernstein ellipse of parameter `K = bernsteinRateK δ` has
semi-major axis `(K + K⁻¹) / 2 = (1 - δ)⁻¹`. -/
theorem bernsteinSemiMajor_bernsteinRateK {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Complex.bernsteinSemiMajor (bernsteinRateK δ) = (1 - δ)⁻¹ := by
  have hδ0 : 0 < δ := hδ.1
  have hδhalf : δ < 1 / 2 := hδ.2
  set s₁ : ℝ := Real.sqrt (2 - δ)
  set s₂ : ℝ := Real.sqrt δ
  have hs₁_sq : s₁ ^ 2 = 2 - δ := Real.sq_sqrt (by linarith)
  have hs₂_sq : s₂ ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hδ0
  have hs_lt : s₂ < s₁ := Real.sqrt_lt_sqrt hδ0.le (by linarith)
  have hsub_ne : s₁ - s₂ ≠ 0 := by linarith
  have hadd_ne : s₁ + s₂ ≠ 0 := by linarith
  have h1δ_ne : 1 - δ ≠ 0 := by linarith
  rw [Complex.bernsteinSemiMajor_def, bernsteinRateK_def]
  change ((s₁ + s₂) / (s₁ - s₂) + ((s₁ + s₂) / (s₁ - s₂))⁻¹) / 2 = (1 - δ)⁻¹
  rw [inv_div, div_add_div _ _ hsub_ne hadd_ne]
  have hnum : (s₁ + s₂) * (s₁ + s₂) + (s₁ - s₂) * (s₁ - s₂) = 4 := by linarith
  have hden : (s₁ - s₂) * (s₁ + s₂) = 2 * (1 - δ) := by linarith
  rw [hnum, hden]
  field_simp
  norm_num

private lemma abs_re_lt_bernsteinSemiMajor_of_mem_bernsteinEllipse {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse K) :
    |z.re| < Complex.bernsteinSemiMajor K := by
  have hmem := (Complex.mem_bernsteinEllipse_iff hK).mp hz
  have ha_pos : 0 < Complex.bernsteinSemiMajor K :=
    Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hK)
  have hsq : (z.re / Complex.bernsteinSemiMajor K) ^ 2 < 1 := by
    nlinarith [sq_nonneg (z.im / Complex.bernsteinSemiMinor K)]
  have habs : |z.re / Complex.bernsteinSemiMajor K| < 1 :=
    abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  rwa [abs_div, abs_of_pos ha_pos, div_lt_one ha_pos] at habs

private lemma norm_lt_bernsteinSemiMajor_of_mem_bernsteinEllipse {K : ℝ} (hK : 1 < K) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse K) :
    ‖z‖ < Complex.bernsteinSemiMajor K := by
  have hmem := (Complex.mem_bernsteinEllipse_iff hK).mp hz
  have hK0 : 0 < K := zero_lt_one.trans hK
  have ha_pos : 0 < Complex.bernsteinSemiMajor K := Complex.bernsteinSemiMajor_pos hK0
  have hb_pos : 0 < Complex.bernsteinSemiMinor K := Complex.bernsteinSemiMinor_pos hK
  have hb_le_ha : Complex.bernsteinSemiMinor K ≤ Complex.bernsteinSemiMajor K := by
    rw [Complex.bernsteinSemiMinor_def, Complex.bernsteinSemiMajor_def]
    linarith [inv_pos.mpr hK0]
  have ha2 : 0 < Complex.bernsteinSemiMajor K ^ 2 := sq_pos_of_pos ha_pos
  have hb2 : 0 < Complex.bernsteinSemiMinor K ^ 2 := sq_pos_of_pos hb_pos
  have hnsq : z.re ^ 2 + z.im ^ 2 < Complex.bernsteinSemiMajor K ^ 2 := by
    rw [div_pow, div_pow] at hmem
    have him_le : z.im ^ 2 / Complex.bernsteinSemiMajor K ^ 2 ≤
        z.im ^ 2 / Complex.bernsteinSemiMinor K ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg z.im) hb2
        (pow_le_pow_left₀ hb_pos.le hb_le_ha 2)
    have hsum_lt : (z.re ^ 2 + z.im ^ 2) / Complex.bernsteinSemiMajor K ^ 2 < 1 := by
      rw [add_div]
      linarith
    exact (div_lt_one ha2).mp hsum_lt
  rw [Complex.norm_def, Complex.normSq_apply]
  have hnn : 0 ≤ z.re * z.re + z.im * z.im :=
    add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)
  calc Real.sqrt (z.re * z.re + z.im * z.im)
      < Real.sqrt (Complex.bernsteinSemiMajor K ^ 2) :=
        Real.sqrt_lt_sqrt hnn (by linarith)
    _ = Complex.bernsteinSemiMajor K := Real.sqrt_sq ha_pos.le

private lemma two_lt_inv_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (2 : ℝ) < δ⁻¹ := by
  rw [lt_inv_comm₀ (show (0 : ℝ) < 2 by norm_num) hδ.1]
  linarith [hδ.2]

private lemma log_two_mul_inv_sub_one_ge_half {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (0.693 : ℝ) ≤ Real.log (2 * (δ⁻¹ - 1)) := by
  have h2lt : (2 : ℝ) < δ⁻¹ := two_lt_inv_of_mem_Ioo hδ
  have hgt2 : (2 : ℝ) < 2 * (δ⁻¹ - 1) := by linarith
  have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hlog2.trans (Real.log_le_log (by norm_num) hgt2.le)

private lemma norm_complex_log_le_five_mul {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {w : ℂ}
    (hw_low : (2 * (δ⁻¹ - 1))⁻¹ ≤ ‖w‖) (hw_high : ‖w‖ ≤ 2 * (δ⁻¹ - 1)) :
    ‖Complex.log w‖ ≤ 5 * Real.log (2 * (δ⁻¹ - 1)) := by
  set L : ℝ := Real.log (2 * (δ⁻¹ - 1))
  have hL_ge : (0.693 : ℝ) ≤ L := log_two_mul_inv_sub_one_ge_half hδ
  have hL_pos : 0 < L := by linarith
  have h2lt : (2 : ℝ) < δ⁻¹ := two_lt_inv_of_mem_Ioo hδ
  have hsub_pos : 0 < δ⁻¹ - 1 := by linarith
  have hinv_pos : 0 < (2 * (δ⁻¹ - 1))⁻¹ := by positivity
  have hw_pos : 0 < ‖w‖ := hinv_pos.trans_le hw_low
  have hre_ge : -L ≤ (Complex.log w).re := by
    rw [Complex.log_re, ← Real.log_inv]
    exact Real.log_le_log hinv_pos hw_low
  have hre_le : (Complex.log w).re ≤ L := by
    rw [Complex.log_re]
    exact Real.log_le_log hw_pos hw_high
  have hre_sq : (Complex.log w).re ^ 2 ≤ L ^ 2 := by nlinarith
  have him_abs : |(Complex.log w).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi w
  have him_sq : (Complex.log w).im ^ 2 ≤ (3.15 : ℝ) ^ 2 := by
    have hpi1 : -(3.15 : ℝ) ≤ (Complex.log w).im := by
      have := (abs_le.mp him_abs).1
      linarith [Real.pi_lt_d2]
    have hpi2 : (Complex.log w).im ≤ 3.15 := by
      have := (abs_le.mp him_abs).2
      linarith [Real.pi_lt_d2]
    nlinarith
  have hsum_sq : (Complex.log w).re ^ 2 + (Complex.log w).im ^ 2 ≤ (5 * L) ^ 2 := by
    nlinarith
  rw [Complex.norm_def, Complex.normSq_apply]
  calc Real.sqrt ((Complex.log w).re * (Complex.log w).re +
          (Complex.log w).im * (Complex.log w).im)
      ≤ Real.sqrt ((5 * L) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 5 * L := Real.sqrt_sq (by linarith)

/-- Uniform Chebyshev approximation error on `[δ, 1 - δ]` for `y ↦ log (1 - y)` (Section 4.1):
for `δ ∈ (0, 1 / 2)`, `n : ℕ`, and `y ∈ Set.Icc δ (1 - δ)`,
`|Real.log (1 - y) - (logOneSubChebyshevPoly δ n).eval y| ≤
20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n)`. -/
theorem abs_log_one_sub_sub_logOneSubChebyshevPoly_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (n : ℕ) {y : ℝ} (hy : y ∈ Set.Icc δ (1 - δ)) :
    |Real.log (1 - y) - (logOneSubChebyshevPoly δ n).eval y| ≤
      20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) := by
  have hK : 1 < bernsteinRateK δ := bernsteinRateK_gt_one hδ
  have ha_eq : Complex.bernsteinSemiMajor (bernsteinRateK δ) = (1 - δ)⁻¹ :=
    bernsteinSemiMajor_bernsteinRateK hδ
  have hδ0 : 0 < δ := hδ.1
  have hδhalf : δ < 1 / 2 := hδ.2
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h12δ_pos : 0 < 1 - 2 * δ := by linarith
  let W : ℂ → ℂ := fun z ↦ 1 - (((1 - 2 * δ : ℝ) : ℂ) * z + 1) / 2
  let F : ℂ → ℂ := fun z ↦ Complex.log (W z)
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - affineToInterval δ x)
  have hW_re : ∀ z : ℂ, (W z).re = (1 - (1 - 2 * δ) * z.re) / 2 := fun z ↦ by
    simp only [W, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hW_re_pos : ∀ z ∈ Complex.bernsteinEllipse (bernsteinRateK δ),
      δ / (2 * (1 - δ)) < (W z).re := by
    intro z hz
    have hre_lt : z.re < (1 - δ)⁻¹ :=
      (abs_lt.mp (ha_eq ▸ abs_re_lt_bernsteinSemiMajor_of_mem_bernsteinEllipse hK hz)).2
    have hnum : δ / (1 - δ) < 1 - (1 - 2 * δ) * z.re := by
      have hmul : (1 - 2 * δ) * z.re < (1 - 2 * δ) * (1 - δ)⁻¹ :=
        mul_lt_mul_of_pos_left hre_lt h12δ_pos
      have hid : 1 - (1 - 2 * δ) * (1 - δ)⁻¹ = δ / (1 - δ) := by
        have : 1 - δ ≠ 0 := h1δ_pos.ne'
        field_simp
        ring
      linarith
    rw [hW_re, mul_comm 2 (1 - δ), ← div_div]
    exact div_lt_div_of_pos_right hnum two_pos
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse (bernsteinRateK δ)) := by
    intro z hz
    have hW_diff : DifferentiableAt ℂ W z :=
      ((((differentiableAt_id.const_mul (((1 - 2 * δ : ℝ) : ℂ))).add_const 1).div_const
        2).const_sub 1)
    have hW_slit : W z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl ((div_pos hδ0 (by linarith)).trans (hW_re_pos z hz)))
    exact (hW_diff.clog hW_slit).differentiableWithinAt
  have hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ) := by
    intro x hx
    have hWx : W (x : ℂ) = ((1 - affineToInterval δ x : ℝ) : ℂ) := by
      simp only [W, affineToInterval_def]
      push_cast
      ring
    have hpos : 0 ≤ 1 - affineToInterval δ x := by
      rw [affineToInterval_def]
      nlinarith [hx.1, hx.2]
    simp only [F, f, hWx, Complex.ofReal_log hpos]
  have hF_bound : ∀ z ∈ Complex.bernsteinEllipse (bernsteinRateK δ),
      ‖F z‖ ≤ 5 * Real.log (2 * (δ⁻¹ - 1)) := by
    intro z hz
    have hre_gt := hW_re_pos z hz
    have hlow_eq : (2 * (δ⁻¹ - 1))⁻¹ = δ / (2 * (1 - δ)) := by
      have : δ ≠ 0 := hδ0.ne'
      have : 1 - δ ≠ 0 := h1δ_pos.ne'
      field_simp
    have hw_low : (2 * (δ⁻¹ - 1))⁻¹ ≤ ‖W z‖ := by
      rw [hlow_eq]
      exact hre_gt.le.trans (Complex.re_le_norm (W z))
    have hz_norm : ‖z‖ < (1 - δ)⁻¹ :=
      ha_eq ▸ norm_lt_bernsteinSemiMajor_of_mem_bernsteinEllipse hK hz
    have hW_eq : W z = (1 - ((1 - 2 * δ : ℝ) : ℂ) * z) / 2 := by
      simp only [W]
      ring
    have hw_upper1 : ‖W z‖ ≤ (2 - 3 * δ) / (2 * (1 - δ)) := by
      rw [hW_eq, norm_div, Complex.norm_ofNat]
      have htri : ‖1 - ((1 - 2 * δ : ℝ) : ℂ) * z‖ ≤ 1 + (1 - 2 * δ) * (1 - δ)⁻¹ := by
        calc ‖1 - ((1 - 2 * δ : ℝ) : ℂ) * z‖
            ≤ ‖(1 : ℂ)‖ + ‖((1 - 2 * δ : ℝ) : ℂ) * z‖ := norm_sub_le _ _
          _ = 1 + (1 - 2 * δ) * ‖z‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h12δ_pos.le]
          _ ≤ 1 + (1 - 2 * δ) * (1 - δ)⁻¹ := by gcongr
      have hid : (1 + (1 - 2 * δ) * (1 - δ)⁻¹) / 2 = (2 - 3 * δ) / (2 * (1 - δ)) := by
        have : 1 - δ ≠ 0 := h1δ_pos.ne'
        field_simp
        ring
      linarith
    have hw_upper2 : (2 - 3 * δ) / (2 * (1 - δ)) ≤ 2 * (δ⁻¹ - 1) := by
      have hlt1 : (2 - 3 * δ) / (2 * (1 - δ)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have h2lt : (2 : ℝ) < δ⁻¹ := two_lt_inv_of_mem_Ioo hδ
      linarith
    exact norm_complex_log_le_five_mul hδ hw_low (hw_upper1.trans hw_upper2)
  have hx_mem : intervalToAffine δ y ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [intervalToAffine_def, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ h12δ_pos]
      linarith [hy.1]
    · rw [div_le_iff₀ h12δ_pos]
      linarith [hy.2]
  have hckn := thm_ckn hK hF_diff hF_ext hF_bound n (intervalToAffine δ y) hx_mem
  have hfy : f (intervalToAffine δ y) = Real.log (1 - y) := by
    simp only [f, affineToInterval_intervalToAffine (by linarith : δ ≠ 1 / 2)]
  rw [eval_logOneSubChebyshevPoly, ← hfy]
  have hconst : 4 * (5 * Real.log (2 * (δ⁻¹ - 1))) = 20 * Real.log (2 * (δ⁻¹ - 1)) := by ring
  rwa [hconst] at hckn

/-! ### 3. Spectral Trace Approximation Error (Lemma 7) -/

private lemma aeval_diagonal {d : ℕ} (v : Fin d → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal v) p = Matrix.diagonal (fun i ↦ p.eval (v i)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, Polynomial.eval_add]
    ext i j
    by_cases h : i = j <;> simp [h]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.diagonal_pow]
    ext i j
    by_cases h : i = j <;> simp [h, mul_comm]

private lemma aeval_starAlgEquiv {A : Type*} [Ring A] [Star A] [Algebra ℝ A]
    (φ : A ≃⋆ₐ[ℝ] A) (x : A) (p : ℝ[X]) :
    Polynomial.aeval (φ x) p = φ (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, map_smul, map_mul,
      map_pow, map_one]

private lemma trace_aeval_one_sub_posDef {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (p : ℝ[X]) :
    (Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B) p).trace =
      ∑ i : Fin d, p.eval (1 - hB.1.eigenvalues i) := by
  let U := hB.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
  have hB_diag : B = φ (Matrix.diagonal hB.1.eigenvalues) := by
    simpa [φ, U] using hB.1.spectral_theorem
  have h1B : (1 : Matrix (Fin d) (Fin d) ℝ) - B =
      φ (Matrix.diagonal (fun i : Fin d ↦ 1 - hB.1.eigenvalues i)) := by
    have hdiag_sub : (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal hB.1.eigenvalues =
        Matrix.diagonal (fun i : Fin d ↦ 1 - hB.1.eigenvalues i) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    calc (1 : Matrix (Fin d) (Fin d) ℝ) - B
        = φ 1 - φ (Matrix.diagonal hB.1.eigenvalues) := by rw [map_one, ← hB_diag]
      _ = φ ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal hB.1.eigenvalues) :=
          (map_sub φ _ _).symm
      _ = φ (Matrix.diagonal (fun i : Fin d ↦ 1 - hB.1.eigenvalues i)) := by rw [hdiag_sub]
  have haeval : Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B) p =
      φ (Matrix.diagonal (fun i : Fin d ↦ p.eval (1 - hB.1.eigenvalues i))) := by
    rw [h1B, aeval_starAlgEquiv, aeval_diagonal]
  rw [haeval]
  have htrace_φ : ∀ X : Matrix (Fin d) (Fin d) ℝ, (φ X).trace = X.trace := fun X ↦ by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul]
  rw [htrace_φ, Matrix.trace_diagonal]

/-- **Spectral trace approximation error** (Lemma 7, Section 4.1): for
`δ ∈ (0, 1 / 2)` and a real symmetric positive definite matrix `B ∈ ℝ^{d × d}` with all
eigenvalues in `[δ, 1 - δ]`,
`|Real.log B.det - (Polynomial.aeval (1 - B) (logOneSubChebyshevPoly δ n)).trace| ≤
20 * d * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n)`. -/
theorem thm_dckn {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (heig : ∀ i : Fin d, hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ)) (n : ℕ) :
    |Real.log B.det -
        (Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B)
          (logOneSubChebyshevPoly δ n)).trace| ≤
      20 * (d : ℝ) * Real.log (2 * (δ⁻¹ - 1)) /
        ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) := by
  have hdet : B.det = ∏ i : Fin d, hB.1.eigenvalues i := by
    simpa using hB.1.det_eq_prod_eigenvalues
  have hlog_det : Real.log B.det = ∑ i : Fin d, Real.log (hB.1.eigenvalues i) := by
    rw [hdet]
    refine Real.log_prod fun i _ ↦ ?_
    linarith [hδ.1, (heig i).1]
  rw [hlog_det, trace_aeval_one_sub_posDef hB, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin d, (Real.log (hB.1.eigenvalues i) -
          (logOneSubChebyshevPoly δ n).eval (1 - hB.1.eigenvalues i))|
      ≤ ∑ i : Fin d, |Real.log (hB.1.eigenvalues i) -
          (logOneSubChebyshevPoly δ n).eval (1 - hB.1.eigenvalues i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, 20 * Real.log (2 * (δ⁻¹ - 1)) /
          ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hy : 1 - hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ) :=
          ⟨by linarith [(heig i).2], by linarith [(heig i).1]⟩
        have hsub : 1 - (1 - hB.1.eigenvalues i) = hB.1.eigenvalues i := by ring
        simpa [hsub] using abs_log_one_sub_sub_logOneSubChebyshevPoly_le hδ n hy
    _ = 20 * (d : ℝ) * Real.log (2 * (δ⁻¹ - 1)) /
          ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 4. Negativity of `logOneSubChebyshevPoly` and Definiteness of `p_n(I - B)` (Lemma 9) -/

/-- **Non-positivity of the rescaled Chebyshev polynomial** (Lemma 9, Section 4.2):
if `20 * log(2(δ⁻¹ - 1)) / ((K - 1) K ^ n) ≤ log(1 / (1 - δ))`, then
`(logOneSubChebyshevPoly δ n).eval y ≤ 0` for all `y ∈ [δ, 1 - δ]`. -/
theorem lmm_neg {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {n : ℕ}
    (hn : 20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) ≤
      Real.log (1 / (1 - δ))) :
    ∀ y ∈ Set.Icc δ (1 - δ), (logOneSubChebyshevPoly δ n).eval y ≤ 0 := by
  intro y hy
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have h1y_pos : 0 < 1 - y := by linarith [hδ.1, hy.2]
  have herr := (abs_le.mp (abs_log_one_sub_sub_logOneSubChebyshevPoly_le hδ n hy)).1
  have hlog_le : Real.log (1 - y) ≤ Real.log (1 - δ) :=
    Real.log_le_log h1y_pos (by linarith [hy.1])
  have hlog_inv : Real.log (1 / (1 - δ)) = -Real.log (1 - δ) := by
    rw [one_div, Real.log_inv]
  linarith

/-- **Strict negativity of the rescaled Chebyshev polynomial** (strict form of Lemma 9,
Section 4.2): if
`20 * log(2(δ⁻¹ - 1)) / ((K - 1) K ^ n) < log(1 / (1 - δ))`, then
`(logOneSubChebyshevPoly δ n).eval y < 0` for all `y ∈ [δ, 1 - δ]`. -/
theorem lmm_neg_strict {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {n : ℕ}
    (hn : 20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) <
      Real.log (1 / (1 - δ))) :
    ∀ y ∈ Set.Icc δ (1 - δ), (logOneSubChebyshevPoly δ n).eval y < 0 := by
  intro y hy
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have h1y_pos : 0 < 1 - y := by linarith [hδ.1, hy.2]
  have herr := (abs_le.mp (abs_log_one_sub_sub_logOneSubChebyshevPoly_le hδ n hy)).1
  have hlog_le : Real.log (1 - y) ≤ Real.log (1 - δ) :=
    Real.log_le_log h1y_pos (by linarith [hy.1])
  have hlog_inv : Real.log (1 / (1 - δ)) = -Real.log (1 - δ) := by
    rw [one_div, Real.log_inv]
  linarith

/-- Under the strict degree threshold of Lemma 9 (Section 4.2), the matrix
`-p_n(I - B) = -(Polynomial.aeval (1 - B) (logOneSubChebyshevPoly δ n))` is positive definite
whenever `B` is positive definite with eigenvalues in `[δ, 1 - δ]`. -/
theorem neg_aeval_logOneSubChebyshevPoly_posDef {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (heig : ∀ i : Fin d, hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ)) {n : ℕ}
    (hn : 20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) <
      Real.log (1 / (1 - δ))) :
    (-(Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B)
      (logOneSubChebyshevPoly δ n))).PosDef := by
  let U := hB.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
  let w : Fin d → ℝ := fun i ↦ -(logOneSubChebyshevPoly δ n).eval (1 - hB.1.eigenvalues i)
  have hw_pos : ∀ i : Fin d, 0 < w i := fun i ↦ by
    have hy : 1 - hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ) :=
      ⟨by linarith [(heig i).2], by linarith [(heig i).1]⟩
    exact neg_pos.mpr (lmm_neg_strict hδ hn _ hy)
  have hB_diag : B = φ (Matrix.diagonal hB.1.eigenvalues) := by
    simpa [φ, U] using hB.1.spectral_theorem
  have h1B : (1 : Matrix (Fin d) (Fin d) ℝ) - B =
      φ (Matrix.diagonal (fun i : Fin d ↦ 1 - hB.1.eigenvalues i)) := by
    have hdiag_sub : (1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal hB.1.eigenvalues =
        Matrix.diagonal (fun i : Fin d ↦ 1 - hB.1.eigenvalues i) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    calc (1 : Matrix (Fin d) (Fin d) ℝ) - B
        = φ 1 - φ (Matrix.diagonal hB.1.eigenvalues) := by rw [map_one, ← hB_diag]
      _ = φ ((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal hB.1.eigenvalues) :=
          (map_sub φ _ _).symm
      _ = φ (Matrix.diagonal (fun i : Fin d ↦ 1 - hB.1.eigenvalues i)) := by rw [hdiag_sub]
  have hneg_aeval : -(Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B)
      (logOneSubChebyshevPoly δ n)) = φ (Matrix.diagonal w) := by
    rw [h1B, aeval_starAlgEquiv, aeval_diagonal, ← map_neg]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [w, h]
  rw [hneg_aeval]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change star (φ (Matrix.diagonal w)) = φ (Matrix.diagonal w)
    rw [← map_star]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.star_apply]
    · simp [Matrix.star_apply, h, Ne.symm h]
  · intro x hx
    rw [star_trivial, Unitary.conjStarAlgAut_apply,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hstar_eq : (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = star (U : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      simp [Matrix.star_apply]
    have hdot : dotProduct x ((U : Matrix (Fin d) (Fin d) ℝ) *ᵥ
        (Matrix.diagonal w *ᵥ ((star (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x))) =
        dotProduct ((star (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x)
          (Matrix.diagonal w *ᵥ ((star (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hstar_eq]
    rw [hdot]
    set z : Fin d → ℝ := (star (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx
      calc x = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((U : Matrix (Fin d) (Fin d) ℝ) * star (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x := by
            rw [U.2.2]
        _ = (U : Matrix (Fin d) (Fin d) ℝ) *ᵥ z := (Matrix.mulVec_mulVec x _ _).symm
        _ = 0 := by rw [hz0, Matrix.mulVec_zero]
    have hquad : dotProduct z (Matrix.diagonal w *ᵥ z) = ∑ i : Fin d, w i * z i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw_pos i₀) (sq_pos_of_ne_zero hi₀)⟩

end Papers.arxiv_1503_06394

end
