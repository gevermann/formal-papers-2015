module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Gittenberger, Zbigniew
   Gołębiewski, "On the number of lambda terms with prescribed size of their De Bruijn
   representation", arXiv:1509.06139 (v1), https://arxiv.org/abs/1509.06139. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaDomain

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hankel Keyhole Contour Lower Bound on Slit Discs

This module establishes a reusable Hankel keyhole contour lower bound (`hankel_keyhole_re_coeff_ge`)
for functions `E : ℂ → ℂ` holomorphic on a slit disc `{u : ℂ | ‖u‖ < R₀ ∧ ¬ (1 ≤ u.re ∧ u.im = 0)}`
and conjugate-symmetric (`E (conj u) = conj (E u)`), using
`Combinatorics.Analytic.deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral` and dominated
convergence as the wedge angle shrinks to `0`.

## Main declarations

- `Papers.arxiv_1509_06139.slitDisc`: slit open disc `ball 0 R₀ \ [1, R₀)`.
- `Papers.arxiv_1509_06139.hankel_keyhole_re_coeff_ge`: for `1 ≤ n` and `1 < 1 + δ < R₁ < R₀`,
  if `(E_cut r).im ≥ c_branch * √(r - 1)` on `(1, R₁)` and `‖E u‖ ≤ M_circ` on `‖u‖ = R₁`, then
  `(iteratedDeriv n E 0 / n!).re ≥ (c_branch * √δ / π) * ((1+δ)^{-n} - R₁^{-n})/n - M_circ/R₁^n`.

## Source correspondence

- Used in `TailAnalytic` to verify `HasNonnegCoeffs (L_∞ - K_{13}^{(13,13)})` for `natWeights`
  and `binWeights` (Section 6, `arXiv:1509.06139v1`).
-/

public section

open Filter MeasureTheory Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-- Open disc `ball 0 R₀` slit along `[1, R₀)`. -/
@[expose]
def slitDisc (R₀ : ℝ) : Set ℂ :=
  {u : ℂ | ‖u‖ < R₀ ∧ ¬ (1 ≤ u.re ∧ u.im = 0)}

theorem deltaDomain_subset_slitDisc {φ R₀ : ℝ} (hφ0 : 0 < φ) :
    Combinatorics.Analytic.deltaDomain φ R₀ ⊆ slitDisc R₀ := by
  intro u hu
  rw [Combinatorics.Analytic.mem_deltaDomain_iff] at hu
  refine ⟨hu.1, fun ⟨hre, him⟩ ↦ ?_⟩
  have hne : u ≠ 1 := hu.2.1
  have h1lt : 1 < u.re := by
    refine lt_of_le_of_ne hre fun h ↦ hne ?_
    apply Complex.ext <;> simp [h, him]
  have harg : Complex.arg (u - 1) = 0 := by
    have hsub : u - 1 = ((u.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hsub, Complex.arg_ofReal_of_nonneg (by linarith)]
  have hlt := hu.2.2
  rw [harg, abs_zero] at hlt
  linarith

private noncomputable def wedgePart (θ₁ : ℝ) : Fin 5 → ℝ :=
  ![-Real.pi, -θ₁, 0, θ₁, Real.pi]

private noncomputable def wedgeRad (R₁ θ₁ θ : ℝ) : ℝ :=
  if |θ| < θ₁ then (3 / 4 : ℝ) + ((R₁ - 3 / 4) / θ₁) * |θ| else R₁

private noncomputable def wedgeSlope (R₁ θ₁ : ℝ) : Fin 4 → ℝ :=
  ![0, -((R₁ - 3 / 4) / θ₁), (R₁ - 3 / 4) / θ₁, 0]

private lemma wedgePart_mono {θ₁ : ℝ} (hθ0 : 0 < θ₁) (hθπ : θ₁ < Real.pi / 4) :
    Monotone (wedgePart θ₁) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [wedgePart] at hij ⊢ <;> linarith [Real.pi_pos]

private lemma wedgeRad_bounds {R₁ θ₁ θ : ℝ} (hR₁ : 1 < R₁) (hθ0 : 0 < θ₁) :
    (3 / 4 : ℝ) ≤ wedgeRad R₁ θ₁ θ ∧ wedgeRad R₁ θ₁ θ ≤ R₁ := by
  dsimp only [wedgeRad]
  split_ifs with h
  · have hslope : 0 < (R₁ - 3 / 4) / θ₁ := div_pos (by linarith) hθ0
    have ha0 : 0 ≤ |θ| := abs_nonneg θ
    constructor
    · nlinarith
    · have h1 : ((R₁ - 3 / 4) / θ₁) * |θ| ≤ ((R₁ - 3 / 4) / θ₁) * θ₁ :=
        mul_le_mul_of_nonneg_left h.le hslope.le
      rw [div_mul_cancel₀ _ hθ0.ne'] at h1
      linarith
  · exact ⟨by linarith, le_rfl⟩

private lemma wedgeRad_neg {R₁ θ₁ θ : ℝ} : wedgeRad R₁ θ₁ (-θ) = wedgeRad R₁ θ₁ θ := by
  simp [wedgeRad, abs_neg]

private lemma wedgeRad_per {R₁ θ₁ : ℝ} :
    wedgeRad R₁ θ₁ (-Real.pi) = wedgeRad R₁ θ₁ Real.pi := by
  rw [wedgeRad_neg]

private lemma wedgeRad_affine {R₁ θ₁ : ℝ} (hθ0 : 0 < θ₁) (hθπ : θ₁ < Real.pi / 4) :
    ∀ j : Fin 4, ∀ θ ∈ Set.Icc (wedgePart θ₁ j.castSucc) (wedgePart θ₁ j.succ),
      wedgeRad R₁ θ₁ θ =
        wedgeRad R₁ θ₁ (wedgePart θ₁ j.castSucc) +
          wedgeSlope R₁ θ₁ j * (θ - wedgePart θ₁ j.castSucc) := by
  intro j θ hθ
  have hpi : θ₁ < Real.pi := hθπ.trans (by linarith [Real.pi_pos])
  fin_cases j
  · change θ ∈ Set.Icc (-Real.pi) (-θ₁) at hθ
    change wedgeRad R₁ θ₁ θ = wedgeRad R₁ θ₁ (-Real.pi) + 0 * (θ - -Real.pi)
    have hnot1 : ¬ |θ| < θ₁ := by
      rw [abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.2]
    have hnot2 : ¬ |-Real.pi| < θ₁ := by
      rw [abs_neg, abs_of_pos Real.pi_pos]; linarith
    simp only [wedgeRad, hnot1, ↓reduceIte, hnot2, zero_mul, add_zero]
  · change θ ∈ Set.Icc (-θ₁) 0 at hθ
    change wedgeRad R₁ θ₁ θ =
      wedgeRad R₁ θ₁ (-θ₁) + (-((R₁ - 3 / 4) / θ₁)) * (θ - -θ₁)
    have hnot0 : ¬ |-θ₁| < θ₁ := by
      rw [abs_neg, abs_of_pos hθ0]; exact lt_irrefl _
    simp only [wedgeRad, hnot0, ↓reduceIte]
    rcases eq_or_lt_of_le hθ.1 with heq | hgt
    · rw [← heq]
      simp only [abs_neg, abs_of_pos hθ0, lt_irrefl, ↓reduceIte]; ring
    · have hlt : -θ < θ₁ := by linarith
      simp only [abs_of_nonpos hθ.2, hlt, ↓reduceIte]
      field_simp [hθ0.ne']; ring
  · change θ ∈ Set.Icc 0 θ₁ at hθ
    change wedgeRad R₁ θ₁ θ = wedgeRad R₁ θ₁ 0 + ((R₁ - 3 / 4) / θ₁) * (θ - 0)
    have h0lt : |(0 : ℝ)| < θ₁ := by simpa using hθ0
    simp only [wedgeRad, h0lt, ↓reduceIte]
    rcases eq_or_lt_of_le hθ.2 with heq | hlt
    · rw [heq]
      have hnot : ¬ |θ₁| < θ₁ := by rw [abs_of_pos hθ0]; exact lt_irrefl _
      simp only [hnot, ↓reduceIte]; field_simp [hθ0.ne']; ring
    · have hlt' : θ < θ₁ := hlt
      simp only [abs_of_nonneg hθ.1, hlt', ↓reduceIte]
      ring
  · change θ ∈ Set.Icc θ₁ Real.pi at hθ
    change wedgeRad R₁ θ₁ θ = wedgeRad R₁ θ₁ θ₁ + 0 * (θ - θ₁)
    have hnot1 : ¬ |θ| < θ₁ := by
      rw [abs_of_nonneg (hθ0.le.trans hθ.1)]; linarith [hθ.1]
    have hnot2 : ¬ |θ₁| < θ₁ := by rw [abs_of_pos hθ0]; exact lt_irrefl _
    simp only [wedgeRad, hnot1, ↓reduceIte, hnot2, zero_mul, add_zero]

private lemma exists_phi_wedgeRad_mem_deltaDomain {R₀ R₁ θ₁ : ℝ}
    (hR₁ : 1 < R₁) (hR₁₀ : R₁ < R₀) (hθ0 : 0 < θ₁) (hθπ : θ₁ < Real.pi / 4) :
    ∃ φ : ℝ, 0 < φ ∧ φ < Real.pi / 2 ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        0 < wedgeRad R₁ θ₁ θ ∧
          (wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈
            Combinatorics.Analytic.deltaDomain φ R₀ := by
  let c₁ : ℝ := (R₁ - 3 / 4) / θ₁
  have hc₁ : 0 < c₁ := div_pos (by linarith) hθ0
  have hsin_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  let K_tan : ℝ := max (c₁ * Real.pi / (2 * (3 / 4 : ℝ))) ((R₁ - 1) / (R₁ * Real.sin θ₁))
  have hK_pos : 0 < K_tan :=
    lt_max_of_lt_left (div_pos (mul_pos hc₁ Real.pi_pos) (by norm_num))
  let C_rat : ℝ := 1 / Real.sqrt (1 + 1 / K_tan ^ 2)
  have h1_lt_sq : 1 < 1 + 1 / K_tan ^ 2 := by
    have : 0 < 1 / K_tan ^ 2 := one_div_pos.mpr (sq_pos_of_pos hK_pos)
    linarith
  have hC_pos : 0 < C_rat := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hC_lt1 : C_rat < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by linarith)), Real.lt_sqrt (by norm_num)]
    linarith
  have hcos_lim : Tendsto Real.cos (𝓝 (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨δ, hδ, hδ_cos⟩ := Metric.eventually_nhds_iff.mp
    (hcos_lim.eventually (Ioi_mem_nhds hC_lt1))
  let φ : ℝ := min (δ / 2) (Real.pi / 4)
  have hφ0 : 0 < φ := lt_min (half_pos hδ) (by positivity)
  have hφπ : φ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hφ_dist : dist φ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hφ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hC_lt_cos : C_rat < Real.cos φ := hδ_cos hφ_dist
  have hφπ' : φ < Real.pi := hφπ.trans (half_lt_self Real.pi_pos)
  refine ⟨φ, hφ0, hφπ, fun θ hθ ↦ ?_⟩
  have hbd := wedgeRad_bounds hR₁ hθ0 (θ := θ)
  have hr_pos : 0 < wedgeRad R₁ θ₁ θ := by linarith
  refine ⟨hr_pos, ?_⟩
  rw [Combinatorics.Analytic.mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0.le hφπ']
  let u : ℂ := (wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = wedgeRad R₁ θ₁ θ := by
    simp [u, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨hu_norm.symm ▸ hbd.2.trans_lt hR₁₀, ?_⟩
  have hcos_pos : 0 < Real.cos φ := hC_pos.trans hC_lt_cos
  have hu_re : (u - 1).re = wedgeRad R₁ θ₁ θ * Real.cos θ - 1 := by
    simp [u, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hu_im : (u - 1).im = wedgeRad R₁ θ₁ θ * Real.sin θ := by
    simp [u, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hu_ne1 : u ≠ 1 := by
    intro heq
    have hre1 : wedgeRad R₁ θ₁ θ * Real.cos θ = 1 := by
      have := congrArg Complex.re heq
      simpa [u, Complex.exp_ofReal_mul_I_re] using this
    have him1 : wedgeRad R₁ θ₁ θ * Real.sin θ = 0 := by
      have := congrArg Complex.im heq
      simpa [u, Complex.exp_ofReal_mul_I_im] using this
    rcases mul_eq_zero.mp him1 with hr0 | hsin0
    · linarith
    · have hθ_cases : θ = 0 ∨ θ = Real.pi ∨ θ = -Real.pi := by
        rw [Real.sin_eq_zero_iff] at hsin0
        rcases hsin0 with ⟨k, hk⟩
        have hk_gt : (-2 : ℝ) < k := by
          have : (-Real.pi : ℝ) ≤ (k : ℝ) * Real.pi := hk.symm ▸ hθ.1
          nlinarith [Real.pi_pos]
        have hk_lt : (k : ℝ) < 2 := by
          have : (k : ℝ) * Real.pi ≤ Real.pi := hk.symm ▸ hθ.2
          nlinarith [Real.pi_pos]
        have h1 : -1 ≤ k := by
          by_contra h
          push Not at h
          have : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
          linarith
        have h2 : k ≤ 1 := by
          by_contra h
          push Not at h
          have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
          linarith
        have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk_int with rfl | rfl | rfl
        · right; right; simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hk; linarith
        · left; simp only [Int.cast_zero, zero_mul] at hk; linarith
        · right; left; simp only [Int.cast_one, one_mul] at hk; linarith
      rcases hθ_cases with rfl | rfl | rfl
      · simp only [wedgeRad, abs_zero, hθ0, ↓reduceIte, Real.cos_zero, mul_one] at hre1
        linarith
      · simp only [wedgeRad, abs_of_pos Real.pi_pos, Real.cos_pi, mul_neg, mul_one] at hre1
        split_ifs at hre1 <;> linarith [Real.pi_pos]
      · simp only [wedgeRad, abs_neg, abs_of_pos Real.pi_pos, Real.cos_neg, Real.cos_pi,
          mul_neg, mul_one] at hre1
        split_ifs at hre1 <;> linarith [Real.pi_pos]
  have hnorm_pos : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne1)
  rcases le_or_gt (u - 1).re 0 with hre_le | hre_pos
  · exact hre_le.trans_lt (mul_pos hcos_pos hnorm_pos)
  · have hcosθ_pos : 0 < Real.cos θ := by
      have h1 : 1 < wedgeRad R₁ θ₁ θ * Real.cos θ := by linarith
      nlinarith
    have hθ_lt_pi2 : |θ| < Real.pi / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hcos_le : Real.cos θ ≤ 0 := by
        rw [← Real.cos_abs]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hge
          ((abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).trans (by linarith [Real.pi_pos]))
      linarith
    have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hθ.2)]
      · have hneg : Real.sin θ = -Real.sin (-θ) := by rw [Real.sin_neg, neg_neg]
        rw [hneg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_pos.mpr h0).le
            (by linarith [hθ.1])), abs_of_neg h0]
    have htan_bd : (u - 1).re ≤ K_tan * |(u - 1).im| := by
      by_cases hθ_abs : |θ| < θ₁
      · have hθ_ne : θ ≠ 0 := by
          rintro rfl
          simp only [wedgeRad, abs_zero, hθ0, ↓reduceIte, Real.cos_zero, mul_one] at hu_re
          linarith
        have habs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
        have hsin_lb : 2 / Real.pi * |θ| ≤ |Real.sin θ| := by
          rw [hsin_abs]
          exact Real.mul_le_sin (abs_nonneg θ) hθ_lt_pi2.le
        have him_lb : (3 / 4 : ℝ) * (2 / Real.pi * |θ|) ≤ |(u - 1).im| := by
          rw [hu_im, abs_mul, abs_of_pos hr_pos]
          exact mul_le_mul hbd.1 hsin_lb (by positivity) (by positivity)
        have hre_ub : (u - 1).re ≤ c₁ * |θ| := by
          have hr_eq : wedgeRad R₁ θ₁ θ = 3 / 4 + c₁ * |θ| := by
            simp [wedgeRad, hθ_abs, c₁]
          have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
          have : wedgeRad R₁ θ₁ θ * Real.cos θ - 1 ≤ wedgeRad R₁ θ₁ θ - 1 := by nlinarith
          rw [hu_re]
          linarith
        have hK1 : c₁ * Real.pi / (2 * (3 / 4 : ℝ)) ≤ K_tan := le_max_left _ _
        have h1 : c₁ * |θ| ≤ (c₁ * Real.pi / (2 * (3 / 4 : ℝ))) * |(u - 1).im| := by
          calc c₁ * |θ|
              = (c₁ * Real.pi / (2 * (3 / 4 : ℝ))) * ((3 / 4 : ℝ) * (2 / Real.pi * |θ|)) := by
                field_simp [Real.pi_ne_zero]
            _ ≤ (c₁ * Real.pi / (2 * (3 / 4 : ℝ))) * |(u - 1).im| :=
                mul_le_mul_of_nonneg_left him_lb (by positivity)
        exact hre_ub.trans (h1.trans (mul_le_mul_of_nonneg_right hK1 (abs_nonneg _)))
      · have hr_eq : wedgeRad R₁ θ₁ θ = R₁ := by simp [wedgeRad, hθ_abs]
        have hsin_lb : Real.sin θ₁ ≤ |Real.sin θ| := by
          rw [hsin_abs]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hθ_lt_pi2.le⟩ (not_lt.mp hθ_abs)
        have him_lb : R₁ * Real.sin θ₁ ≤ |(u - 1).im| := by
          rw [hu_im, hr_eq, abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul_of_nonneg_left hsin_lb (by linarith)
        have hre_ub : (u - 1).re ≤ R₁ - 1 := by
          rw [hu_re, hr_eq]
          have : Real.cos θ ≤ 1 := Real.cos_le_one θ
          nlinarith
        have hK2 : (R₁ - 1) / (R₁ * Real.sin θ₁) ≤ K_tan := le_max_right _ _
        have h1 : R₁ - 1 ≤ ((R₁ - 1) / (R₁ * Real.sin θ₁)) * |(u - 1).im| := by
          calc R₁ - 1 = ((R₁ - 1) / (R₁ * Real.sin θ₁)) * (R₁ * Real.sin θ₁) := by
                field_simp [(mul_pos (by linarith : 0 < R₁) hsin_pos).ne']
            _ ≤ ((R₁ - 1) / (R₁ * Real.sin θ₁)) * |(u - 1).im| :=
                mul_le_mul_of_nonneg_left him_lb (div_nonneg (by linarith) (by positivity))
        exact hre_ub.trans (h1.trans (mul_le_mul_of_nonneg_right hK2 (abs_nonneg _)))
    have hnorm_sq : ‖u - 1‖ ^ 2 = (u - 1).re ^ 2 + (u - 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_sq : (u - 1).re ^ 2 / K_tan ^ 2 ≤ (u - 1).im ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
      have h1 : (u - 1).re ^ 2 ≤ (K_tan * |(u - 1).im|) ^ 2 :=
        pow_le_pow_left₀ hre_pos.le htan_bd 2
      rw [mul_pow, sq_abs] at h1
      calc (u - 1).re ^ 2 ≤ K_tan ^ 2 * (u - 1).im ^ 2 := h1
        _ = (u - 1).im ^ 2 * K_tan ^ 2 := mul_comm _ _
    have hsq_le : (u - 1).re ^ 2 * (1 + 1 / K_tan ^ 2) ≤ ‖u - 1‖ ^ 2 := by
      calc (u - 1).re ^ 2 * (1 + 1 / K_tan ^ 2)
          = (u - 1).re ^ 2 + (u - 1).re ^ 2 / K_tan ^ 2 := by ring
        _ ≤ (u - 1).re ^ 2 + (u - 1).im ^ 2 := by linarith
        _ = ‖u - 1‖ ^ 2 := hnorm_sq.symm
    have hmul_le : (u - 1).re * Real.sqrt (1 + 1 / K_tan ^ 2) ≤ ‖u - 1‖ := by
      rw [← Real.sqrt_sq hre_pos.le, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    have hC_le : (u - 1).re ≤ C_rat * ‖u - 1‖ := by
      dsimp only [C_rat]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      exact hmul_le
    exact hC_le.trans_lt (mul_lt_mul_of_pos_right hC_lt_cos hnorm_pos)

private lemma polar_step_real_lower {R₀ R₁ : ℝ} (hR₁ : 1 < R₁) (hR₁₀ : R₁ < R₀)
    {E : ℂ → ℂ} (hE_diff : DifferentiableOn ℂ E (slitDisc R₀))
    (hE_conj : ∀ u : ℂ, ‖u‖ < R₀ → ¬ (1 ≤ u.re ∧ u.im = 0) →
      E (starRingEnd ℂ u) = starRingEnd ℂ (E u))
    {M_circ : ℝ} (hM_circ : 0 ≤ M_circ)
    (hE_circ : ∀ u : ℂ, ‖u‖ = R₁ → u ≠ (R₁ : ℂ) → ‖E u‖ ≤ M_circ)
    (n : ℕ) {θ₁ : ℝ} (hθ0 : 0 < θ₁) (hθπ : θ₁ < Real.pi / 4) :
    let c₁ := (R₁ - 3 / 4) / θ₁
    let g₂ : ℝ → ℂ := fun θ ↦
      (E ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        (((c₁ : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..θ₁, (g₂ θ).im) - M_circ / R₁ ^ n ≤
      (iteratedDeriv n E 0 / (n.factorial : ℂ)).re := by
  intro c₁ g₂
  obtain ⟨φ, hφ0, hφπ, hmem⟩ := exists_phi_wedgeRad_mem_deltaDomain hR₁ hR₁₀ hθ0 hθπ
  have hE_delta : DifferentiableOn ℂ E (Combinatorics.Analytic.deltaDomain φ R₀) :=
    hE_diff.mono (deltaDomain_subset_slitDisc hφ0)
  have hR₀ : 1 < R₀ := hR₁.trans hR₁₀
  have hϑ_mono := wedgePart_mono hθ0 hθπ
  have hcauchy := Combinatorics.Analytic.deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral
    hφ0 hφπ hR₀ hE_delta n hϑ_mono (by simp [wedgePart]) (by simp [wedgePart])
    wedgeRad_per hmem (wedgeRad_affine hθ0 hθπ)
  rw [Fin.sum_univ_four] at hcauchy
  let integrand : Fin 4 → ℝ → ℂ := fun j θ ↦
    (E ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
      (((wedgeSlope R₁ θ₁ j : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) *
        Complex.exp ((θ : ℂ) * Complex.I))
  let I₀ := ∫ θ in (wedgePart θ₁ 0)..(wedgePart θ₁ 1), integrand 0 θ
  let I₁ := ∫ θ in (wedgePart θ₁ 1)..(wedgePart θ₁ 2), integrand 1 θ
  let I₂ := ∫ θ in (wedgePart θ₁ 2)..(wedgePart θ₁ 3), integrand 2 θ
  let I₃ := ∫ θ in (wedgePart θ₁ 3)..(wedgePart θ₁ 4), integrand 3 θ
  have hcauchy' : iteratedDeriv n E 0 / (n.factorial : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₃) + (2 * Real.pi * Complex.I)⁻¹ * (I₁ + I₂) := by
    rw [hcauchy]
    dsimp only [I₀, I₁, I₂, I₃, integrand]
    change (2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₁ + I₂ + I₃) =
      (2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₃) + (2 * Real.pi * Complex.I)⁻¹ * (I₁ + I₂)
    ring
  have hΔ_sub := deltaDomain_subset_slitDisc (R₀ := R₀) hφ0
  have hcont_arc : ∀ {a b : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi →
      ContinuousOn (fun θ : ℝ ↦ (wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        (Set.Icc a b) →
      IntervalIntegrable (fun θ : ℝ ↦
        E ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))
        volume a b := by
    intro a b ha hab hb hmap
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hmaps : Set.MapsTo (fun θ : ℝ ↦ (wedgeRad R₁ θ₁ θ : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc a b) (slitDisc R₀) := fun θ hθ ↦
      hΔ_sub (hmem θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩).2
    have hE_cont := hE_diff.continuousOn.comp hmap hmaps
    have hnz : ∀ θ ∈ Set.Icc a b,
        ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 :=
      fun θ hθ ↦ pow_ne_zero _ (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (hmem θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩).1.ne')
        (Complex.exp_ne_zero _))
    exact hE_cont.div (hmap.pow _) hnz
  have harc_bd : ∀ θ : ℝ, -Real.pi ≤ θ → θ ≤ Real.pi → θ₁ ≤ |θ| →
      ‖E ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) *
          ((0 + Complex.I * (R₁ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M_circ / R₁ ^ n := by
    intro θ hθ1 hθ2 hθ_abs
    let u : ℂ := (R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = R₁ := by
      simp [u, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ R₁),
        Complex.norm_exp_ofReal_mul_I]
    have hu_ne : u ≠ (R₁ : ℂ) := by
      intro heq
      have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) = 1 :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith : R₁ ≠ 0))
          (by simpa [u] using heq)
      rw [Complex.exp_eq_one_iff] at hexp1
      rcases hexp1 with ⟨k, hk⟩
      have hk_eq : (θ : ℝ) = k * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h1 : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) := by
          calc (θ : ℂ) = (θ : ℂ) * Complex.I / Complex.I := by field_simp [hI]
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) / Complex.I := by rw [hk]
            _ = (k : ℂ) * (2 * Real.pi) := by field_simp [hI]
        exact Complex.ofReal_inj.mp (by exact_mod_cast h1)
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Int.cast_zero, zero_mul] at hk_eq
        rw [hk_eq, abs_zero] at hθ_abs; linarith
      · have habs : 2 * Real.pi ≤ |θ| := by
          rw [hk_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          nlinarith [Real.pi_pos]
        have h1 : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ1, hθ2⟩
        linarith [Real.pi_pos]
    have hE_u : ‖E u‖ ≤ M_circ := hE_circ u hu_norm hu_ne
    have hnorm_fac : ‖((0 + Complex.I * (R₁ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖ = R₁ := by
      rw [zero_add, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ R₁), Complex.norm_exp_ofReal_mul_I, mul_one]
    change ‖(E u / u ^ (n + 1)) *
        ((0 + Complex.I * (R₁ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M_circ / R₁ ^ n
    rw [norm_mul, norm_div, norm_pow, hu_norm, hnorm_fac]
    calc ‖E u‖ / R₁ ^ (n + 1) * R₁
        = ‖E u‖ / R₁ ^ n := by rw [pow_succ]; field_simp [(by linarith : 0 < R₁).ne']
      _ ≤ M_circ / R₁ ^ n := div_le_div_of_nonneg_right hE_u (pow_nonneg (by linarith) n)
  have hI₀_norm : ‖I₀‖ ≤ (Real.pi - θ₁) * (M_circ / R₁ ^ n) := by
    have ha_le : wedgePart θ₁ 0 ≤ wedgePart θ₁ 1 := hϑ_mono (by decide : (0 : Fin 5) ≤ 1)
    have hcongr : I₀ = ∫ θ in (-Real.pi)..(-θ₁),
        (E ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          ((0 + Complex.I * (R₁ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le ha_le] at hθ
      have hnot : ¬ |θ| < θ₁ := by
        dsimp [wedgePart] at hθ
        rw [abs_of_nonpos (by linarith [hθ.2])]
        linarith [hθ.2]
      simp [integrand, wedgeRad, wedgeSlope, hnot]
    rw [hcongr]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -Real.pi) (b := -θ₁) (C := M_circ / R₁ ^ n) fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ -θ₁)] at hθ
        exact harc_bd θ hθ.1.le (by linarith [hθ.2])
          (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
    have habs : |-θ₁ - -Real.pi| = Real.pi - θ₁ := by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [Real.pi_pos])]
      ring
    rw [habs, mul_comm (M_circ / R₁ ^ n)] at hbd
    exact hbd
  have hI₃_norm : ‖I₃‖ ≤ (Real.pi - θ₁) * (M_circ / R₁ ^ n) := by
    have ha_le : wedgePart θ₁ 3 ≤ wedgePart θ₁ 4 := hϑ_mono (by decide : (3 : Fin 5) ≤ 4)
    have hcongr : I₃ = ∫ θ in θ₁..Real.pi,
        (E ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          ((0 + Complex.I * (R₁ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le ha_le] at hθ
      have hnot : ¬ |θ| < θ₁ := by
        dsimp [wedgePart] at hθ
        rw [abs_of_nonneg (hθ0.le.trans hθ.1)]
        linarith [hθ.1]
      simp [integrand, wedgeRad, wedgeSlope, hnot]
    rw [hcongr]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := θ₁) (b := Real.pi) (C := M_circ / R₁ ^ n) fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : θ₁ ≤ Real.pi)] at hθ
        exact harc_bd θ (by linarith [hθ.1]) hθ.2
          (by rw [abs_of_nonneg (hθ0.le.trans hθ.1.le)]; exact hθ.1.le)
    rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - θ₁),
      mul_comm (M_circ / R₁ ^ n)] at hbd
    exact hbd
  have houter_re : -(M_circ / R₁ ^ n) ≤ ((2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₃)).re := by
    have hle1 : -‖(2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₃)‖ ≤
        ((2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₃)).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have hnorm : ‖(2 * Real.pi * Complex.I)⁻¹ * (I₀ + I₃)‖ ≤ M_circ / R₁ ^ n := by
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hsum : ‖I₀ + I₃‖ ≤ 2 * (Real.pi * (M_circ / R₁ ^ n)) := by
        have h1 : ‖I₀ + I₃‖ ≤ ‖I₀‖ + ‖I₃‖ := norm_add_le _ _
        have h2 : (Real.pi - θ₁) * (M_circ / R₁ ^ n) ≤ Real.pi * (M_circ / R₁ ^ n) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hM_circ (pow_nonneg (by linarith) n))
        linarith
      calc (2 * Real.pi)⁻¹ * ‖I₀ + I₃‖
          ≤ (2 * Real.pi)⁻¹ * (2 * (Real.pi * (M_circ / R₁ ^ n))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M_circ / R₁ ^ n := by field_simp [Real.pi_ne_zero]
    linarith
  have hrad_on_Icc : Set.EqOn (wedgeRad R₁ θ₁) (fun θ ↦ 3 / 4 + c₁ * θ) (Set.Icc 0 θ₁) := by
    intro θ hθ
    have h := wedgeRad_affine (R₁ := R₁) hθ0 hθπ 2 θ (by simpa [wedgePart] using hθ)
    simpa [wedgePart, wedgeRad, hθ0, wedgeSlope, c₁] using h
  have hI₂_int : IntervalIntegrable g₂ volume 0 θ₁ := by
    have hmap : ContinuousOn (fun θ : ℝ ↦ (wedgeRad R₁ θ₁ θ : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc 0 θ₁) := by
      have hrad_c : ContinuousOn (fun θ : ℝ ↦ wedgeRad R₁ θ₁ θ) (Set.Icc 0 θ₁) :=
        (by fun_prop : ContinuousOn (fun θ : ℝ ↦ 3 / 4 + c₁ * θ) (Set.Icc 0 θ₁)).congr
          hrad_on_Icc
      exact (Complex.continuous_ofReal.comp_continuousOn hrad_c).mul (by fun_prop)
    have h1 := hcont_arc (by linarith [Real.pi_pos]) hθ0.le
      (hθπ.le.trans (by linarith [Real.pi_pos])) hmap
    have hrad_c : ContinuousOn (fun θ : ℝ ↦ ((c₁ : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) *
        Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc 0 θ₁) := by
      have hrc := Complex.continuous_ofReal.comp_continuousOn
        ((by fun_prop : ContinuousOn (fun θ : ℝ ↦ 3 / 4 + c₁ * θ) (Set.Icc 0 θ₁)).congr
          hrad_on_Icc)
      exact ((continuousOn_const.add (continuousOn_const.mul hrc)).mul (by fun_prop))
    have hmul := h1.mul_continuousOn (by rw [Set.uIcc_of_le hθ0.le]; exact hrad_c)
    exact hmul.congr (fun θ _ ↦ rfl)
  have hI₁_eq_conj : I₁.im = I₂.im := by
    have him_eq : ∀ θ ∈ Set.Icc (0 : ℝ) θ₁, integrand 1 (-θ) = -starRingEnd ℂ (g₂ θ) := by
      intro θ hθ
      let u : ℂ := (wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hu_mem : u ∈ slitDisc R₀ :=
        hΔ_sub (hmem θ ⟨by linarith [Real.pi_pos, hθ.1],
          hθ.2.trans (hθπ.le.trans (by linarith [Real.pi_pos]))⟩).2
      have hu_conj : (wedgeRad R₁ θ₁ (-θ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          starRingEnd ℂ u := by
        rw [wedgeRad_neg]
        dsimp only [u]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2
        simp [Complex.conj_ofReal]
      have hE_c : E (starRingEnd ℂ u) = starRingEnd ℂ (E u) := hE_conj u hu_mem.1 hu_mem.2
      have hsl_c : (wedgeSlope R₁ θ₁ 1 : ℂ) + Complex.I * (wedgeRad R₁ θ₁ (-θ) : ℂ) =
          -starRingEnd ℂ ((c₁ : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) := by
        have hsl : (wedgeSlope R₁ θ₁ 1 : ℂ) = -(c₁ : ℂ) := by simp [wedgeSlope, c₁]
        rw [hsl, wedgeRad_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      have hexp_c : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      dsimp only [integrand, g₂]
      rw [hu_conj, hE_c, hsl_c, hexp_c]
      have hneg_conj : (-starRingEnd ℂ ((c₁ : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) *
          starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I))) =
          -starRingEnd ℂ (((c₁ : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) *
            Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [map_mul]; ring
      rw [hneg_conj]
      dsimp only [u]
      simp only [← map_pow, ← map_div₀, ← map_mul, mul_neg]
    have hI₁_neg : I₁ = ∫ θ in (0 : ℝ)..θ₁, integrand 1 (-θ) := by
      dsimp only [I₁, wedgePart]
      simp [intervalIntegral.integral_comp_neg]
    have hg₁_int : IntervalIntegrable (fun θ ↦ integrand 1 (-θ)) volume 0 θ₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hθ0.le]
      have hrad_neg_c : ContinuousOn (fun θ : ℝ ↦ wedgeRad R₁ θ₁ (-θ)) (Set.Icc 0 θ₁) := by
        have heq : Set.EqOn (fun θ ↦ wedgeRad R₁ θ₁ (-θ)) (fun θ ↦ 3 / 4 + c₁ * θ)
            (Set.Icc 0 θ₁) := fun θ hθ ↦ by dsimp only; rw [wedgeRad_neg]; exact hrad_on_Icc hθ
        exact (by fun_prop : ContinuousOn (fun θ : ℝ ↦ 3 / 4 + c₁ * θ) (Set.Icc 0 θ₁)).congr heq
      have hmap : ContinuousOn (fun θ : ℝ ↦ (wedgeRad R₁ θ₁ (-θ) : ℂ) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) (Set.Icc 0 θ₁) :=
        (Complex.continuous_ofReal.comp_continuousOn hrad_neg_c).mul (by fun_prop)
      have hmaps : Set.MapsTo (fun θ : ℝ ↦ (wedgeRad R₁ θ₁ (-θ) : ℂ) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) (Set.Icc 0 θ₁) (slitDisc R₀) :=
        fun θ hθ ↦ hΔ_sub (hmem (-θ) ⟨by linarith [Real.pi_pos, hθ.2],
          by linarith [Real.pi_pos, hθ.1]⟩).2
      have hE_c := hE_diff.continuousOn.comp hmap hmaps
      have hnz : ∀ θ ∈ Set.Icc (0 : ℝ) θ₁,
          ((wedgeRad R₁ θ₁ (-θ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1) ≠ 0 :=
        fun θ hθ ↦ pow_ne_zero _ (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (hmem (-θ) ⟨by linarith [Real.pi_pos, hθ.2],
            by linarith [Real.pi_pos, hθ.1]⟩).1.ne')
          (Complex.exp_ne_zero _))
      have hsl_c : ContinuousOn (fun θ : ℝ ↦ ((wedgeSlope R₁ θ₁ 1 : ℂ) +
          Complex.I * (wedgeRad R₁ θ₁ (-θ) : ℂ)) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
          (Set.Icc 0 θ₁) :=
        ((continuousOn_const.add (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn hrad_neg_c))).mul (by fun_prop))
      exact (hE_c.div (hmap.pow _) hnz).mul hsl_c
    have h1 : I₁.im = ∫ θ in (0 : ℝ)..θ₁, (integrand 1 (-θ)).im := by
      rw [hI₁_neg]
      exact (intervalIntegral.intervalIntegral_im (𝕜 := ℂ) hg₁_int).symm
    have h2 : I₂.im = ∫ θ in (0 : ℝ)..θ₁, (g₂ θ).im := by
      have hI₂' : I₂ = ∫ θ in (0 : ℝ)..θ₁, g₂ θ := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [integrand, g₂, wedgeSlope, c₁]
      rw [hI₂']
      exact (intervalIntegral.intervalIntegral_im (𝕜 := ℂ) hI₂_int).symm
    rw [h1, h2]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hθ0.le] at hθ
    rw [him_eq θ hθ, Complex.neg_im, Complex.conj_im, neg_neg]
  have hinner_re : ((2 * Real.pi * Complex.I)⁻¹ * (I₁ + I₂)).re =
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..θ₁, (g₂ θ).im) := by
    have h2 : (2 * Real.pi * Complex.I : ℂ)⁻¹ = -Complex.I / (2 * Real.pi) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]; simp [Complex.I_sq]
    have hre_neg : (-Complex.I * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (I₁ + I₂)).re =
        (I₁ + I₂).im / (2 * Real.pi) := by
      rw [show -Complex.I * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (I₁ + I₂) =
          (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (-Complex.I * (I₁ + I₂)) by ring,
        Complex.re_ofReal_mul, neg_mul, Complex.neg_re, Complex.I_mul_re]
      ring
    have hcast : (2 * Real.pi * Complex.I : ℂ)⁻¹ * (I₁ + I₂) =
        -Complex.I * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (I₁ + I₂) := by
      rw [h2, div_eq_mul_inv]
      push_cast
      ring
    rw [hcast, hre_neg, Complex.add_im, hI₁_eq_conj]
    have hI₂_im : I₂.im = ∫ θ in (0 : ℝ)..θ₁, (g₂ θ).im := by
      have hI₂' : I₂ = ∫ θ in (0 : ℝ)..θ₁, g₂ θ := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp [integrand, g₂, wedgeSlope, c₁]
      rw [hI₂']
      exact (intervalIntegral.intervalIntegral_im (𝕜 := ℂ) hI₂_int).symm
    rw [hI₂_im]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hcauchy', Complex.add_re, hinner_re]
  linarith

/-- Main Hankel keyhole contour lower bound on `slitDisc R₀` (`1 < 1 + δ < R₁ < R₀`, `1 ≤ n`). -/
theorem hankel_keyhole_re_coeff_ge {R₀ R₁ δ : ℝ} (hR₁ : 1 < R₁) (hR₁₀ : R₁ < R₀)
    (hδ0 : 0 < δ) (hδ1 : 1 + δ < R₁)
    {E : ℂ → ℂ} {E_cut : ℝ → ℂ} (hE_diff : DifferentiableOn ℂ E (slitDisc R₀))
    (hE_conj : ∀ u : ℂ, ‖u‖ < R₀ → ¬ (1 ≤ u.re ∧ u.im = 0) →
      E (starRingEnd ℂ u) = starRingEnd ℂ (E u))
    (hE_cut_lim : ∀ r ∈ Set.Ioo (1 : ℝ) R₁,
      Tendsto (fun θ : ℝ ↦ E ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (E_cut r)))
    {c_branch M_bd M_circ : ℝ} (hc_nn : 0 ≤ c_branch) (hM_bd : 0 ≤ M_bd) (hM_circ : 0 ≤ M_circ)
    (hE_cut_lb : ∀ r ∈ Set.Ioo (1 : ℝ) R₁, c_branch * Real.sqrt (r - 1) ≤ (E_cut r).im)
    (hE_bd : ∀ u : ℂ, ‖u‖ ≤ R₁ → ¬ (1 ≤ u.re ∧ u.im = 0) → ‖E u‖ ≤ M_bd)
    (hE_circ : ∀ u : ℂ, ‖u‖ = R₁ → u ≠ (R₁ : ℂ) → ‖E u‖ ≤ M_circ)
    {n : ℕ} (hn : 1 ≤ n) :
    (c_branch * Real.sqrt δ / Real.pi) *
        (((1 + δ) ^ (-(n : ℤ)) - R₁ ^ (-(n : ℤ))) / (n : ℝ)) - M_circ / R₁ ^ n ≤
      (iteratedDeriv n E 0 / (n.factorial : ℂ)).re := by
  let a : ℝ := 3 / 4
  have hab : a ≤ R₁ := by dsimp [a]; linarith
  let θ_seq : ℕ → ℝ := fun k ↦ (Real.pi / 8) / ((k : ℝ) + 1)
  have hθ_pos : ∀ k : ℕ, 0 < θ_seq k := fun k ↦ div_pos (by positivity) (by positivity)
  have hθ_lt : ∀ k : ℕ, θ_seq k < Real.pi / 4 := fun k ↦ by
    dsimp [θ_seq]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : Real.pi / 8 / ((k : ℝ) + 1) ≤ Real.pi / 8 := div_le_self (by positivity) hk
    linarith [Real.pi_pos]
  have hθ_lim : Tendsto θ_seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let θ_fun : ℕ → ℝ → ℝ := fun k r ↦ θ_seq k * (r - a) / (R₁ - a)
  let u_fun : ℕ → ℝ → ℂ := fun k r ↦ (r : ℂ) * Complex.exp ((θ_fun k r : ℂ) * Complex.I)
  let F : ℕ → ℝ → ℝ := fun k r ↦
    ((E (u_fun k r) / (u_fun k r) ^ (n + 1)) *
      (((1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))) *
        Complex.exp ((θ_fun k r : ℂ) * Complex.I))).im
  let g_lim : ℝ → ℝ := fun r ↦ if r ≤ 1 then 0 else (E_cut r).im / r ^ (n + 1)
  have hRa_pos : 0 < R₁ - a := by dsimp [a]; linarith
  have hstep_re : ∀ k : ℕ,
      (1 / Real.pi) * (∫ r in Set.Ioc a R₁, F k r) - M_circ / R₁ ^ n ≤
        (iteratedDeriv n E 0 / (n.factorial : ℂ)).re := fun k ↦ by
    let θ₁ := θ_seq k
    let c₁ := (R₁ - a) / θ₁
    have hc₁_pos : 0 < c₁ := div_pos hRa_pos (hθ_pos k)
    let g₂ : ℝ → ℂ := fun θ ↦
      (E ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        ((wedgeRad R₁ θ₁ θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        (((c₁ : ℂ) + Complex.I * (wedgeRad R₁ θ₁ θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))
    have hlow := polar_step_real_lower hR₁ hR₁₀ hE_diff hE_conj hM_circ hE_circ n
      (hθ_pos k) (hθ_lt k)
    have hcomp : ∫ θ in (0 : ℝ)..θ₁, (g₂ θ).im = ∫ r in Set.Ioc a R₁, F k r := by
      let h_r : ℝ → ℝ := fun r ↦
        ((E ((r : ℂ) * Complex.exp ((θ_fun k r : ℂ) * Complex.I)) /
          ((r : ℂ) * Complex.exp ((θ_fun k r : ℂ) * Complex.I)) ^ (n + 1)) *
          (((1 : ℂ) + Complex.I * (((r / c₁ : ℝ) : ℂ))) *
            Complex.exp ((θ_fun k r : ℂ) * Complex.I))).im
      have h_mul : c₁ * ∫ θ in (0 : ℝ)..θ₁, h_r (a + c₁ * θ) =
          ∫ r in a..R₁, h_r r := by
        have h1 := intervalIntegral.mul_integral_comp_mul_add (f := h_r) c₁ a (a := 0) (b := θ₁)
        have hleft : c₁ * 0 + a = a := by ring
        have hright : c₁ * θ₁ + a = R₁ := by
          dsimp [c₁]; rw [div_mul_cancel₀ _ (hθ_pos k).ne']; ring
        rw [hleft, hright] at h1
        simpa [add_comm a (c₁ * _)] using h1
      have heq_θ : ∫ θ in (0 : ℝ)..θ₁, (g₂ θ).im =
          c₁ * ∫ θ in (0 : ℝ)..θ₁, h_r (a + c₁ * θ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (hθ_pos k).le] at hθ
        have hrad_eq : wedgeRad R₁ θ₁ θ = a + c₁ * θ := by
          have h := wedgeRad_affine (R₁ := R₁) (hθ_pos k) (hθ_lt k) 2 θ
            (by simpa [wedgePart] using hθ)
          have h0lt : 0 < θ_seq k := hθ_pos k
          simpa [wedgePart, wedgeRad, h0lt, wedgeSlope, c₁, a, θ₁] using h
        have hθ_eq : θ_fun k (a + c₁ * θ) = θ := by
          dsimp [θ_fun, c₁]
          have hth : θ₁ ≠ 0 := (hθ_pos k).ne'
          field_simp [hRa_pos.ne', hth]
          ring
        have hfac : (c₁ : ℂ) + Complex.I * (a + c₁ * θ : ℝ) =
            (c₁ : ℂ) * ((1 : ℂ) + Complex.I * (((a + c₁ * θ) / c₁ : ℝ) : ℂ)) := by
          push_cast; field_simp [hc₁_pos.ne']
        dsimp only [g₂, h_r]
        rw [hrad_eq, hθ_eq]
        have hmul : (E (((a + c₁ * θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            (((a + c₁ * θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
            (((c₁ : ℂ) + Complex.I * ((a + c₁ * θ : ℝ) : ℂ)) *
              Complex.exp ((θ : ℂ) * Complex.I)) =
            (c₁ : ℂ) * (E (((a + c₁ * θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
              (((a + c₁ * θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) *
              (((1 : ℂ) + Complex.I * (((a + c₁ * θ) / c₁ : ℝ) : ℂ)) *
                Complex.exp ((θ : ℂ) * Complex.I))) := by
          rw [hfac]; ring
        rw [hmul, Complex.im_ofReal_mul]
      rw [heq_θ, h_mul, intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      have hrc : r / c₁ = θ_seq k * r / (R₁ - a) := by
        dsimp [c₁, θ₁]; field_simp [(hθ_pos k).ne', hRa_pos.ne']
      dsimp only [h_r, F, u_fun]
      rw [hrc]
    rw [← hcomp]
    exact hlow
  let μ : Measure ℝ := volume.restrict (Set.Ioc a R₁)
  have hu_mem : ∀ k : ℕ, ∀ r ∈ Set.Icc a R₁, u_fun k r ∈ slitDisc R₀ ∧ ‖u_fun k r‖ ≤ R₁ := by
    intro k r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [a]; norm_num) hr.1
    have hu_norm : ‖u_fun k r‖ = r := by
      simp [u_fun, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I]
    refine ⟨⟨hu_norm.symm ▸ hr.2.trans_lt hR₁₀, fun ⟨hre, him⟩ ↦ ?_⟩, hu_norm.symm ▸ hr.2⟩
    have hθ_nn : 0 ≤ θ_fun k r :=
      div_nonneg (mul_nonneg (hθ_pos k).le (sub_nonneg.mpr hr.1)) hRa_pos.le
    have hθ_le : θ_fun k r ≤ θ_seq k := by
      dsimp [θ_fun]
      have hdiv : (r - a) / (R₁ - a) ≤ 1 := (div_le_one hRa_pos).mpr (by linarith [hr.2])
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (hθ_pos k).le hdiv
    have him' : r * Real.sin (θ_fun k r) = 0 := by
      simpa [u_fun, Complex.exp_ofReal_mul_I_im] using him
    have hsin0 : Real.sin (θ_fun k r) = 0 := (mul_eq_zero.mp him').resolve_left hr_pos.ne'
    have hθ0 : θ_fun k r = 0 := by
      by_contra hnz
      have hgt : 0 < θ_fun k r := lt_of_le_of_ne hθ_nn (Ne.symm hnz)
      have hlt : θ_fun k r < Real.pi :=
        hθ_le.trans_lt ((hθ_lt k).trans (by linarith [Real.pi_pos]))
      exact (Real.sin_pos_of_pos_of_lt_pi hgt hlt).ne' hsin0
    have hr_eq_a : r = a := by
      have hmul : θ_seq k * (r - a) = 0 := by
        have := congrArg (· * (R₁ - a)) hθ0
        dsimp [θ_fun] at this
        rw [div_mul_cancel₀ _ hRa_pos.ne', zero_mul] at this
        exact this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hθ_pos k).ne')
    simp only [u_fun, hθ0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_re] at hre
    rw [hr_eq_a] at hre
    dsimp only [a] at hre
    linarith
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := by
    intro k
    have hmap : ContinuousOn (u_fun k) (Set.Icc a R₁) := by
      dsimp only [u_fun, θ_fun]
      fun_prop
    have hmaps : Set.MapsTo (u_fun k) (Set.Icc a R₁) (slitDisc R₀) :=
      fun r hr ↦ (hu_mem k r hr).1
    have hE_c : ContinuousOn (fun r ↦ E (u_fun k r)) (Set.Icc a R₁) :=
      hE_diff.continuousOn.comp hmap hmaps
    have hnz : ∀ r ∈ Set.Icc a R₁, (u_fun k r) ^ (n + 1) ≠ 0 := fun r hr ↦ by
      apply pow_ne_zero
      intro h0
      have : ‖u_fun k r‖ = 0 := by rw [h0, norm_zero]
      have hnorm : ‖u_fun k r‖ = r := by
        have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [a]; norm_num) hr.1
        simp [u_fun, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I]
      linarith [hr.1, show (0 : ℝ) < a by dsimp [a]; norm_num]
    have hdiv_c : ContinuousOn (fun r ↦ E (u_fun k r) / (u_fun k r) ^ (n + 1)) (Set.Icc a R₁) :=
      hE_c.div (hmap.pow _) hnz
    have hfac_c : ContinuousOn (fun r ↦
        ((1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))) *
          Complex.exp ((θ_fun k r : ℂ) * Complex.I)) (Set.Icc a R₁) := by
      dsimp only [θ_fun]; fun_prop
    have hcont : ContinuousOn (F k) (Set.Icc a R₁) :=
      Complex.continuous_im.comp_continuousOn (hdiv_c.mul hfac_c)
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let B : ℝ := M_bd * (1 + (Real.pi / 4) * R₁ / (R₁ - a)) / a ^ (n + 1)
  have hB_nn : 0 ≤ B := by dsimp [B, a]; positivity
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := by simp)
  have h_bound : ∀ k : ℕ, ∀ᵐ r ∂μ, ‖F k r‖ ≤ B := by
    intro k
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr_ioc ↦ ?_
    have hr := Set.Ioc_subset_Icc_self hr_ioc
    have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [a]; norm_num) hr.1
    have hum := hu_mem k r hr
    have hu_norm : ‖u_fun k r‖ = r := by
      simp [u_fun, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I]
    have hEu : ‖E (u_fun k r)‖ ≤ M_bd := hE_bd (u_fun k r) hum.2 hum.1.2
    have hfac_norm : ‖(1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))‖ ≤
        1 + (Real.pi / 4) * R₁ / (R₁ - a) := by
      calc ‖(1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))‖ := norm_add_le _ _
        _ = 1 + |θ_seq k * r / (R₁ - a)| := by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = 1 + θ_seq k * r / (R₁ - a) := by
            rw [abs_of_nonneg (div_nonneg (mul_nonneg (hθ_pos k).le hr_pos.le) hRa_pos.le)]
        _ ≤ 1 + (Real.pi / 4) * R₁ / (R₁ - a) := by
            gcongr
            · exact (hθ_lt k).le
            · exact hr.2
    have hF_norm : ‖F k r‖ ≤ ‖(E (u_fun k r) / (u_fun k r) ^ (n + 1)) *
        (((1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))) *
          Complex.exp ((θ_fun k r : ℂ) * Complex.I))‖ := Complex.abs_im_le_norm _
    refine hF_norm.trans ?_
    rw [norm_mul, norm_div, norm_pow, hu_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc (‖E (u_fun k r)‖ / r ^ (n + 1)) *
          ‖(1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))‖
        ≤ (M_bd / r ^ (n + 1)) * (1 + (Real.pi / 4) * R₁ / (R₁ - a)) := by
          gcongr
      _ ≤ (M_bd / a ^ (n + 1)) * (1 + (Real.pi / 4) * R₁ / (R₁ - a)) := by
          gcongr
          exact hr.1
      _ = B := by dsimp [B]; ring
  have h_ae_ioc : ∀ᵐ r ∂μ, r ∈ Set.Ioc a R₁ ∧ r ≠ 1 ∧ r ≠ R₁ := by
    have hne1 : ∀ᵐ r ∂volume, r ≠ (1 : ℝ) := by rw [ae_iff]; simp
    have hneR₁ : ∀ᵐ r ∂volume, r ≠ R₁ := by rw [ae_iff]; simp
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne1, hneR₁] with r hr1 hrR₁ hrmem
    exact ⟨hrmem, hr1, hrR₁⟩
  have h_lim : ∀ᵐ r ∂μ, Tendsto (fun k ↦ F k r) atTop (𝓝 (g_lim r)) := by
    filter_upwards [h_ae_ioc] with r ⟨hr_ioc, hr_ne1, hr_neR₁⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [a]; norm_num) hr_ioc.1.le
    have hr_ltR₁ : r < R₁ := lt_of_le_of_ne hr_ioc.2 hr_neR₁
    have hθ_r_lim : Tendsto (fun k ↦ θ_fun k r) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ θ_seq k * (r - a) / (R₁ - a)) atTop
          (𝓝 (0 * (r - a) / (R₁ - a))) :=
        (hθ_lim.mul_const _).div_const _
      simpa [θ_fun] using h1
    have hu_r_lim : Tendsto (fun k ↦ u_fun k r) atTop (𝓝 (r : ℂ)) := by
      have hexp : Tendsto (fun k ↦ Complex.exp ((θ_fun k r : ℂ) * Complex.I)) atTop (𝓝 1) := by
        have ht : Tendsto (fun k ↦ (θ_fun k r : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hθ_r_lim).mul_const
            Complex.I
        rw [← Complex.exp_zero]
        exact (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp ht
      simpa [u_fun] using tendsto_const_nhds.mul hexp
    have hfac_lim : Tendsto (fun k ↦
        ((1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))) *
          Complex.exp ((θ_fun k r : ℂ) * Complex.I)) atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun k ↦ θ_seq k * r / (R₁ - a)) atTop (𝓝 0) := by
        simpa using (hθ_lim.mul_const r).div_const (R₁ - a)
      have h2 : Tendsto (fun k ↦ (1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ)))
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h1))
      have hexp : Tendsto (fun k ↦ Complex.exp ((θ_fun k r : ℂ) * Complex.I)) atTop (𝓝 1) := by
        have ht : Tendsto (fun k ↦ (θ_fun k r : ℂ) * Complex.I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hθ_r_lim).mul_const
            Complex.I
        rw [← Complex.exp_zero]
        exact (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp ht
      simpa using h2.mul hexp
    have hpow_ne : (r : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hpow_lim : Tendsto (fun k ↦ (u_fun k r) ^ (n + 1)) atTop (𝓝 ((r : ℂ) ^ (n + 1))) :=
      hu_r_lim.pow _
    rcases lt_or_gt_of_ne hr_ne1 with hr_lt1 | hr_gt1
    · have hE_cont : ContinuousAt E (r : ℂ) := by
        refine hE_diff.continuousOn.continuousAt ?_
        rw [Metric.mem_nhds_iff]
        refine ⟨1 - r, sub_pos.mpr hr_lt1, fun z hz ↦ ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre_lt : z.re < 1 := by
          have h1 : z.re - r ≤ ‖z - (r : ℂ)‖ := by
            simpa [Complex.sub_re] using Complex.re_le_norm (z - (r : ℂ))
          linarith
        have hnorm_lt : ‖z‖ < R₀ := by
          calc ‖z‖ = ‖(z - (r : ℂ)) + (r : ℂ)‖ := by ring_nf
            _ ≤ ‖z - (r : ℂ)‖ + ‖(r : ℂ)‖ := norm_add_le _ _
            _ = ‖z - (r : ℂ)‖ + r := by
                simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
            _ < (1 - r) + r := by linarith
            _ = 1 := by ring
            _ < R₀ := hR₁.trans hR₁₀
        exact ⟨hnorm_lt, fun ⟨hre1, _⟩ ↦ by linarith⟩
      have hE_lim : Tendsto (fun k ↦ E (u_fun k r)) atTop (𝓝 (E (r : ℂ))) :=
        hE_cont.tendsto.comp hu_r_lim
      have hE_im0 : (E (r : ℂ)).im = 0 := by
        have hc := hE_conj (r : ℂ)
          (by simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using
            hr_lt1.trans (hR₁.trans hR₁₀))
          (fun ⟨hre1, _⟩ ↦ by simp at hre1; linarith)
        have hcr : starRingEnd ℂ (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        rw [hcr] at hc
        have him : (E (r : ℂ)).im = (starRingEnd ℂ (E (r : ℂ))).im := congrArg Complex.im hc
        simp only [Complex.conj_im] at him
        linarith
      have hlim_c : Tendsto (fun k ↦ (E (u_fun k r) / (u_fun k r) ^ (n + 1)) *
          (((1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))) *
            Complex.exp ((θ_fun k r : ℂ) * Complex.I))) atTop
          (𝓝 ((E (r : ℂ) / (r : ℂ) ^ (n + 1)) * 1)) :=
        (hE_lim.div hpow_lim hpow_ne).mul hfac_lim
      have hlim_im : Tendsto (fun k ↦ F k r) atTop
          (𝓝 (((E (r : ℂ) / (r : ℂ) ^ (n + 1)) * 1).im)) :=
        Complex.continuous_im.continuousAt.tendsto.comp hlim_c
      have hval : ((E (r : ℂ) / (r : ℂ) ^ (n + 1)) * 1).im = g_lim r := by
        have hpow_r : ((r : ℂ) ^ (n + 1)) = ((r ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
        rw [mul_one, hpow_r, Complex.div_ofReal_im, hE_im0, zero_div]
        simp [g_lim, hr_lt1.le]
      rwa [hval] at hlim_im
    · have hθ_gt0 : ∀ k : ℕ, 0 < θ_fun k r := fun k ↦
        div_pos (mul_pos (hθ_pos k) (by dsimp [a]; linarith)) hRa_pos
      have hθ_nhds : Tendsto (fun k ↦ θ_fun k r) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hθ_r_lim, Eventually.of_forall hθ_gt0⟩
      have hE_lim : Tendsto (fun k ↦ E (u_fun k r)) atTop (𝓝 (E_cut r)) :=
        (hE_cut_lim r ⟨hr_gt1, hr_ltR₁⟩).comp hθ_nhds
      have hlim_c : Tendsto (fun k ↦ (E (u_fun k r) / (u_fun k r) ^ (n + 1)) *
          (((1 : ℂ) + Complex.I * (((θ_seq k * r / (R₁ - a) : ℝ) : ℂ))) *
            Complex.exp ((θ_fun k r : ℂ) * Complex.I))) atTop
          (𝓝 ((E_cut r / (r : ℂ) ^ (n + 1)) * 1)) :=
        (hE_lim.div hpow_lim hpow_ne).mul hfac_lim
      have hlim_im : Tendsto (fun k ↦ F k r) atTop
          (𝓝 (((E_cut r / (r : ℂ) ^ (n + 1)) * 1).im)) :=
        Complex.continuous_im.continuousAt.tendsto.comp hlim_c
      have hval : ((E_cut r / (r : ℂ) ^ (n + 1)) * 1).im = g_lim r := by
        have hpow_r : ((r : ℂ) ^ (n + 1)) = ((r ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
        rw [mul_one, hpow_r, Complex.div_ofReal_im]
        simp [g_lim, not_le_of_gt hr_gt1]
      rwa [hval] at hlim_im
  have h_dom : Tendsto (fun k ↦ ∫ r in Set.Ioc a R₁, F k r) atTop
      (𝓝 (∫ r in Set.Ioc a R₁, g_lim r)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_meas hB_int h_bound h_lim
  have h_lim_le : (1 / Real.pi) * (∫ r in Set.Ioc a R₁, g_lim r) - M_circ / R₁ ^ n ≤
      (iteratedDeriv n E 0 / (n.factorial : ℂ)).re :=
    le_of_tendsto (((tendsto_const_nhds.mul h_dom).sub tendsto_const_nhds))
      (Eventually.of_forall hstep_re)
  let g' : ℝ → ℝ := fun r ↦ if 1 < r ∧ r < R₁ then (E_cut r).im / r ^ (n + 1) else 0
  have hg_ae : g_lim =ᵐ[μ] g' := by
    filter_upwards [h_ae_ioc] with r ⟨hr_ioc, hr_ne1, hr_neR₁⟩
    dsimp only [g_lim, g']
    by_cases hle : r ≤ 1
    · have hnot : ¬ (1 < r ∧ r < R₁) := fun h ↦ by linarith [h.1]
      simp [hle, hnot]
    · have hgt : 1 < r := lt_of_not_ge hle
      have hr_lt : r < R₁ := lt_of_le_of_ne hr_ioc.2 hr_neR₁
      simp [hle, hgt, hr_lt]
  have hg'_meas : AEStronglyMeasurable g' μ :=
    (aestronglyMeasurable_of_tendsto_ae _ hF_meas h_lim).congr hg_ae
  have h_bound_lim : ∀ᵐ r ∂μ, ‖g_lim r‖ ≤ B := by
    have hall : ∀ᵐ r ∂μ, (∀ k : ℕ, ‖F k r‖ ≤ B) ∧
        Tendsto (fun k ↦ F k r) atTop (𝓝 (g_lim r)) :=
      (ae_all_iff.mpr h_bound).and h_lim
    filter_upwards [hall] with r ⟨hb, hl⟩
    exact le_of_tendsto hl.norm (Eventually.of_forall hb)
  have hg'_int : Integrable g' μ :=
    hB_int.mono' hg'_meas (h_bound_lim.congr (by filter_upwards [hg_ae] with r hr; simp [hr]))
  have hg'_nn : ∀ r : ℝ, 0 ≤ g' r := fun r ↦ by
    dsimp only [g']
    split_ifs with hr
    · have him : c_branch * Real.sqrt (r - 1) ≤ (E_cut r).im := hE_cut_lb r hr
      have hc0 : 0 ≤ c_branch * Real.sqrt (r - 1) := mul_nonneg hc_nn (Real.sqrt_nonneg _)
      exact div_nonneg (hc0.trans him) (pow_nonneg (by linarith [hr.1]) _)
    · exact le_rfl
  have h_eq_int : ∫ r in Set.Ioc a R₁, g_lim r = ∫ r in Set.Ioc a R₁, g' r :=
    integral_congr_ae hg_ae
  have h_sub_le : ∫ r in Set.Ioc (1 + δ) R₁, g' r ≤ ∫ r in Set.Ioc a R₁, g' r := by
    refine setIntegral_mono_set hg'_int (ae_of_all _ hg'_nn) ?_
    exact (Set.Ioc_subset_Ioc_left (by dsimp [a]; linarith [hδ0])).eventuallySubset
  let lb : ℝ → ℝ := fun r ↦ (c_branch * Real.sqrt δ) * r ^ (-(n + 1 : ℤ))
  have hlb_cont : ContinuousOn lb (Set.Icc (1 + δ) R₁) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.zpow₀ continuousOn_id _ fun r hr ↦ Or.inl ?_
    simp only [id_eq]; linarith [hr.1, hδ0]
  have hlb_int : IntegrableOn lb (Set.Ioc (1 + δ) R₁) volume :=
    hlb_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_lb_le_g' : ∫ r in Set.Ioc (1 + δ) R₁, lb r ≤ ∫ r in Set.Ioc (1 + δ) R₁, g' r := by
    refine setIntegral_mono_ae_restrict hlb_int
      (IntegrableOn.mono_set hg'_int
        (Set.Ioc_subset_Ioc_left (by dsimp [a]; linarith [hδ0]))) ?_
    have hneR₁ : ∀ᵐ r ∂volume, r ≠ R₁ := by rw [ae_iff]; simp
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hneR₁] with r hr_ne hr_ioc
    have hr_oo : r ∈ Set.Ioo (1 : ℝ) R₁ :=
      ⟨by linarith [hr_ioc.1], lt_of_le_of_ne hr_ioc.2 hr_ne⟩
    have hr_pos : 0 < r := by linarith [hr_oo.1]
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt (r - 1) :=
      Real.sqrt_le_sqrt (by linarith [hr_ioc.1])
    have him : c_branch * Real.sqrt δ ≤ (E_cut r).im :=
      (mul_le_mul_of_nonneg_left hsqrt_le hc_nn).trans (hE_cut_lb r hr_oo)
    have hpow_eq : r ^ (-(n + 1 : ℤ)) = (r ^ (n + 1))⁻¹ := by
      rw [zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) from by push_cast; rfl, zpow_natCast]
    dsimp only [lb, g']
    simp only [hr_oo.1, hr_oo.2, and_self, ↓reduceIte, hpow_eq, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right him (pow_nonneg hr_pos.le _)
  have hlb_val : ∫ r in Set.Ioc (1 + δ) R₁, lb r =
      (c_branch * Real.sqrt δ) * (((1 + δ) ^ (-(n : ℤ)) - R₁ ^ (-(n : ℤ))) / (n : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hδ1.le]
    have hmul : ∫ r in (1 + δ)..R₁, lb r =
        (c_branch * Real.sqrt δ) * ∫ r in (1 + δ)..R₁, r ^ (-(n + 1 : ℤ)) := by
      simp only [lb, intervalIntegral.integral_const_mul]
    rw [hmul, _root_.integral_zpow (Or.inr ⟨by omega, ?_⟩)]
    · have hexp : -(n + 1 : ℤ) + 1 = -(n : ℤ) := by ring
      have hcast : ((-(n + 1 : ℤ) : ℤ) : ℝ) + 1 = -(n : ℝ) := by push_cast; ring
      rw [hexp, hcast]
      congr 1
      ring
    · rw [Set.uIcc_of_le hδ1.le]
      rintro ⟨h0, _⟩
      linarith
  have h_tot : (c_branch * Real.sqrt δ) *
      (((1 + δ) ^ (-(n : ℤ)) - R₁ ^ (-(n : ℤ))) / (n : ℝ)) ≤ ∫ r in Set.Ioc a R₁, g_lim r := by
    rw [h_eq_int, ← hlb_val]
    exact h_lb_le_g'.trans h_sub_le
  have hpi : (0 : ℝ) ≤ 1 / Real.pi := by positivity
  calc (c_branch * Real.sqrt δ / Real.pi) *
        (((1 + δ) ^ (-(n : ℤ)) - R₁ ^ (-(n : ℤ))) / (n : ℝ)) - M_circ / R₁ ^ n
      = (1 / Real.pi) * ((c_branch * Real.sqrt δ) *
          (((1 + δ) ^ (-(n : ℤ)) - R₁ ^ (-(n : ℤ))) / (n : ℝ))) - M_circ / R₁ ^ n := by ring
    _ ≤ (1 / Real.pi) * (∫ r in Set.Ioc a R₁, g_lim r) - M_circ / R₁ ^ n := by gcongr
    _ ≤ (iteratedDeriv n E 0 / (n.factorial : ℂ)).re := h_lim_le

end Papers.arxiv_1509_06139
