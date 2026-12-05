module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaxiang Li, Manzi Huang, Xiantao Wang, and Qingshan Zhou, "On the subinvariance of uniform domains
in metric spaces", arXiv:1501.07375, https://arxiv.org/abs/1501.07375. Original paper copyright
(c) 2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections
5-6). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1501_07375.FqcToLocalQs
public import Papers.arxiv_1501_07375.CurvePartition

/-!
# Section 4.2 Cigar Partition Claims (`arXiv:1501.07375`)

Explicit Section 4.2 constants, curve/quasisymmetry helpers, and Claims `z_01`, `zz_01`, `zz_02`
from Section 4.2 (`\label{sec-5}`, `main.tex:1092-1290`) of Y. Li, M. Huang, X. Wang, and
Q. Zhou, *On the subinvariance of uniform domains in metric spaces* (`arXiv:1501.07375`).

## Main declarations

- **Constants**: `fqcQ`, `fqcM`, `fqcC`, `fqcNu`, `fqcH`, `fqcMu`, `fqcLambda2`, `fqcLambda1`.
- **Cigar claims**: `z_01`, `zz_01`, `zz_02`.

## Source correspondence

Read against `main.tex`:

- Section 4.2 constants (`main.tex:1092-1290`): `fqcQ`, `fqcM`, `fqcC`, `fqcNu`, `fqcH`, `fqcMu`,
  `fqcLambda2` (including the missing `c` factor and `128` coefficient in the third term),
  `fqcLambda1` (with exponent `32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * lam2`).
- `\label{z-01}`, `\label{zz-02}` (`main.tex:1143-1290`): `z_01`, `zz_01`,
  `zz_02` (with the corrected `32 * c * (fqcC φ + 1)` exponent in part (2)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1501_07375

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Cigar Constants and Elementary Bounds -/

section Constants

/-- Local quasisymmetry radius factor `q(c) = 1 / (48 * c^4)`. -/
@[expose] noncomputable def fqcQ (c : ℝ) : ℝ := 1 / (48 * c ^ 4)

lemma fqcQ_def (c : ℝ) : fqcQ c = 1 / (48 * c ^ 4) := rfl

/-- Coarse quasihyperbolic multiplicative constant `M(φ) = max 1 (2 * φ 1)`. -/
@[expose] noncomputable def fqcM (φ : ℝ → ℝ) : ℝ := max 1 (2 * φ 1)

lemma fqcM_def (φ : ℝ → ℝ) : fqcM φ = max 1 (2 * φ 1) := rfl

/-- Coarse quasihyperbolic additive constant `C(φ) = φ 1`. -/
@[expose] noncomputable def fqcC (φ : ℝ → ℝ) : ℝ := φ 1

lemma fqcC_def (φ : ℝ → ℝ) : fqcC φ = φ 1 := rfl

/-- Solid-curve multiplicative parameter `ν(φ)` from `ll_001`. -/
@[expose] noncomputable def fqcNu (φ : ℝ → ℝ) : ℝ :=
  4 * (fqcC φ + 1) * fqcM φ * (fqcM φ + 1) / (2 * fqcC φ + 1)

lemma fqcNu_def (φ : ℝ → ℝ) :
    fqcNu φ = 4 * (fqcC φ + 1) * fqcM φ * (fqcM φ + 1) / (2 * fqcC φ + 1) := rfl

/-- Solid-curve step parameter `h(φ)` from `ll_001`. -/
@[expose] noncomputable def fqcH (φ : ℝ → ℝ) : ℝ := (2 * fqcM φ + 1) * fqcC φ + 2 * fqcM φ

lemma fqcH_def (φ : ℝ → ℝ) : fqcH φ = (2 * fqcM φ + 1) * fqcC φ + 2 * fqcM φ := rfl

/-- Solid-curve inner diameter constant `μ(b₂, φ)` from `ll_15`. -/
@[expose] noncomputable def fqcMu (b₂ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  solidInnerConst b₂ (fqcNu φ) (fqcH φ)

lemma fqcMu_def (b₂ : ℝ) (φ : ℝ → ℝ) :
    fqcMu b₂ φ = solidInnerConst b₂ (fqcNu φ) (fqcH φ) := rfl

/-- Frontier-ratio constant `λ₂(c, b₁, b₂, φ)` used in Claims `z_01`, `zz_01`, and `zz_02`. -/
@[expose] noncomputable def fqcLambda2 (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  max
    (max (3 * c * fqcMu b₂ φ / distortionInv φ (fqcQ c / (21 * c * Real.exp 1)))
      (12 * c * (fqcC φ + 1) * fqcMu b₂ φ / fqcQ c))
    (max (128 * c * b₁ ^ 2 * b₂ ^ 2 * (fqcC φ + 1) * fqcM φ ^ 2)
      (2 * (1 + fqcMu b₂ φ) /
        distortionInv (hwzEta c φ) ((1 / 3) * distortionInv (hwzEta c φ) (1 / fqcMu b₂ φ))))

lemma fqcLambda2_def (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) : fqcLambda2 c b₁ b₂ φ =
    max (max (3 * c * fqcMu b₂ φ / distortionInv φ (fqcQ c / (21 * c * Real.exp 1)))
        (12 * c * (fqcC φ + 1) * fqcMu b₂ φ / fqcQ c))
      (max (128 * c * b₁ ^ 2 * b₂ ^ 2 * (fqcC φ + 1) * fqcM φ ^ 2)
        (2 * (1 + fqcMu b₂ φ) / distortionInv (hwzEta c φ)
          ((1 / 3) * distortionInv (hwzEta c φ) (1 / fqcMu b₂ φ)))) := rfl

/-- Cigar threshold constant `λ₁(c, b₁, b₂, φ)`. -/
@[expose] noncomputable def fqcLambda1 (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  fqcLambda2 c b₁ b₂ φ ^ 2 * (1 + fqcLambda2 c b₁ b₂ φ ^ 4) ^
    (32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ)

lemma fqcLambda1_def (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) : fqcLambda1 c b₁ b₂ φ =
    fqcLambda2 c b₁ b₂ φ ^ 2 * (1 + fqcLambda2 c b₁ b₂ φ ^ 4) ^
      (32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ) := rfl

lemma fqcQ_pos {c : ℝ} (hc : 1 ≤ c) : 0 < fqcQ c := by rw [fqcQ_def]; positivity

lemma fqcQ_le_div {c : ℝ} (hc : 1 ≤ c) : fqcQ c ≤ 1 / c := by
  rw [fqcQ_def]; have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hc3 : 1 ≤ 48 * c ^ 3 := by nlinarith only [one_le_pow₀ hc (n := 3)]
  refine div_le_div_of_nonneg_left zero_le_one hc0 ?_
  calc c = 1 * c := (one_mul c).symm
    _ ≤ (48 * c ^ 3) * c := mul_le_mul_of_nonneg_right hc3 hc0.le
    _ = 48 * c ^ 4 := by ring

lemma fqcQ_le_one_div_48 {c : ℝ} (hc : 1 ≤ c) : fqcQ c ≤ 1 / 48 := by
  rw [fqcQ_def]
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by nlinarith only [one_le_pow₀ hc (n := 4)])

lemma fqcQ_lt_one {c : ℝ} (hc : 1 ≤ c) : fqcQ c < 1 :=
  (fqcQ_le_one_div_48 hc).trans_lt (by norm_num)

lemma one_le_fqcM (φ : ℝ → ℝ) : 1 ≤ fqcM φ := by rw [fqcM_def]; exact le_max_left _ _
lemma fqcC_nonneg {φ : ℝ → ℝ} (hφ : IsDistortionHomeo φ) : 0 ≤ fqcC φ := by
  rw [fqcC_def]; exact hφ.1.nonneg zero_le_one
lemma one_le_fqcMu (b₂ : ℝ) (φ : ℝ → ℝ) : 1 ≤ fqcMu b₂ φ := by
  rw [fqcMu_def]; exact one_le_solidInnerConst b₂ (fqcNu φ) (fqcH φ)

lemma one_two_eight_mul_le_fqcLambda2 (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    128 * c * b₁ ^ 2 * b₂ ^ 2 * (fqcC φ + 1) * fqcM φ ^ 2 ≤ fqcLambda2 c b₁ b₂ φ := by
  rw [fqcLambda2_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)

private lemma three_c_mu_div_le_fqcLambda2 (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    3 * c * fqcMu b₂ φ / distortionInv φ (fqcQ c / (21 * c * Real.exp 1)) ≤
      fqcLambda2 c b₁ b₂ φ := by
  rw [fqcLambda2_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)

private lemma twelve_c_mu_div_le_fqcLambda2 (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    12 * c * (fqcC φ + 1) * fqcMu b₂ φ / fqcQ c ≤ fqcLambda2 c b₁ b₂ φ := by
  rw [fqcLambda2_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)

private lemma two_one_add_mu_div_le_fqcLambda2 (c b₁ b₂ : ℝ) (φ : ℝ → ℝ) :
    2 * (1 + fqcMu b₂ φ) / distortionInv (hwzEta c φ)
        ((1 / 3) * distortionInv (hwzEta c φ) (1 / fqcMu b₂ φ)) ≤
      fqcLambda2 c b₁ b₂ φ := by
  rw [fqcLambda2_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma one_two_eight_le_fqcLambda2 {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) : 128 ≤ fqcLambda2 c b₁ b₂ φ := by
  have hC := fqcC_nonneg hφ; have hM := one_le_fqcM φ
  have hprod : 1 ≤ c * b₁ ^ 2 * b₂ ^ 2 * (fqcC φ + 1) * fqcM φ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb₁)) (one_le_pow₀ hb₂))
      (by linarith only [hC])) (one_le_pow₀ hM)
  exact (by linarith only [hprod] :
    128 ≤ 128 * c * b₁ ^ 2 * b₂ ^ 2 * (fqcC φ + 1) * fqcM φ ^ 2).trans
    (one_two_eight_mul_le_fqcLambda2 c b₁ b₂ φ)

lemma fqcExp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := by
    linarith only [Real.add_one_lt_exp (by norm_num : (-(1 / 6 : ℝ)) ≠ 0)]
  have h6 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 6 ≠ 0)
  rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h6
  exact ((lt_inv_comm₀ (by positivity) (Real.exp_pos 1)).mp h6).trans (by norm_num)

private lemma fqcLambda1_E_ge {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    128 ≤ 32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ := by
  have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hφ
  have hC := fqcC_nonneg hφ; have hM := one_le_fqcM φ
  have hprod : 1 ≤ c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc (by linarith only [hC])) (one_le_pow₀ hb₁))
      (one_le_pow₀ hb₂)) (one_le_pow₀ hM)
  nlinarith only [hlam2, hprod]

lemma fqcLambda2_sq_le_fqcLambda1 {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    fqcLambda2 c b₁ b₂ φ ^ 2 ≤ fqcLambda1 c b₁ b₂ φ := by
  rw [fqcLambda1_def]
  have hE := fqcLambda1_E_ge hc hb₁ hb₂ hφ; have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hφ
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
    (by nlinarith only [pow_nonneg (by linarith only [hlam2] : 0 ≤ fqcLambda2 c b₁ b₂ φ) 4])
    (by linarith only [hE]))

lemma two_mul_fqcLambda2_sq_le_fqcLambda1 {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    2 * fqcLambda2 c b₁ b₂ φ ^ 2 ≤ fqcLambda1 c b₁ b₂ φ := by
  rw [fqcLambda1_def]; have hE := fqcLambda1_E_ge hc hb₁ hb₂ hφ
  have hpow4 : 1 ≤ fqcLambda2 c b₁ b₂ φ ^ 4 :=
    one_le_pow₀ (by linarith only [one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hφ])
  have hrpow : (2 : ℝ) ≤ (1 + fqcLambda2 c b₁ b₂ φ ^ 4) ^
      (32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ) := by
    have hexp := Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hpow4] : (1 : ℝ) ≤ 1 + fqcLambda2 c b₁ b₂ φ ^ 4)
      (by linarith only [hE] : (1 : ℝ) ≤
        32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ)
    rw [Real.rpow_one] at hexp
    exact (by linarith only [hpow4] : (2 : ℝ) ≤ 1 + fqcLambda2 c b₁ b₂ φ ^ 4).trans hexp
  exact (mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)).trans_eq' (mul_comm _ _)

lemma one_two_eight_sq_le_fqcLambda1 {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) : 16384 ≤ fqcLambda1 c b₁ b₂ φ := by
  have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hφ
  nlinarith only [hlam2, fqcLambda2_sq_le_fqcLambda1 hc hb₁ hb₂ hφ]

private lemma z_01_log_lambda1_gt {c b₁ b₂ : ℝ} {φ : ℝ → ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hφ : IsDistortionHomeo φ) :
    Real.log (1 + fqcLambda2 c b₁ b₂ φ) <
      (Real.log (1 + fqcLambda1 c b₁ b₂ φ / 2) - 1 - fqcC φ) / (4 * b₂ ^ 2 * fqcM φ) := by
  set lam2 := fqcLambda2 c b₁ b₂ φ; set lam1 := fqcLambda1 c b₁ b₂ φ
  set C := fqcC φ; set M := fqcM φ
  set E := 32 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2
  have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hφ
  have hC := fqcC_nonneg hφ; have hM := one_le_fqcM φ
  have hb₁2 : 1 ≤ b₁ ^ 2 := one_le_pow₀ hb₁; have hb₂2 : 1 ≤ b₂ ^ 2 := one_le_pow₀ hb₂
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have h4 : (2 : ℝ) ≤ lam2 ^ 4 :=
    (by norm_num : (2 : ℝ) ≤ 128 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hlam2 4)
  have hbase_gt_exp : Real.exp 1 < 1 + lam2 ^ 4 :=
    fqcExp_one_lt_three.trans_le (by linarith only [h4])
  have hbase_ge1 : (1 : ℝ) ≤ 1 + lam2 ^ 4 := by
    linarith only [hbase_gt_exp, Real.add_one_le_exp (1 : ℝ)]
  have hexp_lt : Real.exp (1 + C) < (1 + lam2 ^ 4) ^ (1 + C) := by
    rw [show Real.exp (1 + C) = (Real.exp 1) ^ (1 + C) by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]]
    exact Real.rpow_lt_rpow (Real.exp_pos 1).le hbase_gt_exp (by linarith only [hC])
  have hlam14 : lam2 ≤ lam2 ^ 4 :=
    le_self_pow₀ (by linarith only [hlam2] : 1 ≤ lam2) (by norm_num : 4 ≠ 0)
  have hrpow_lam : (1 + lam2) ^ (4 * b₂ ^ 2 * M) ≤ (1 + lam2 ^ 4) ^ (4 * b₂ ^ 2 * M) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hlam14]) (by positivity)
  have hcbM : 1 ≤ c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hb₁2) hb₂2) hM2
  have hE_ge : (1 + C) + 4 * b₂ ^ 2 * M ≤ E := by
    have hsub1 : 1 ≤ c * (C + 1) * b₁ ^ 2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc (by linarith only [hC])) hb₁2
    have h1 : 4 * b₂ ^ 2 * M ≤ 4 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith only [hM] : M ≤ M ^ 2)
        (by positivity : 0 ≤ 4 * b₂ ^ 2),
        le_mul_of_one_le_right (by positivity : 0 ≤ 4 * b₂ ^ 2 * M ^ 2) hsub1]
    have h3 : 1 + C ≤ (C + 1) * (c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2) := by
      simpa only [add_comm 1 C] using le_mul_of_one_le_right (by linarith only [hC]) hcbM
    change (1 + C) + 4 * b₂ ^ 2 * M ≤ 32 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2
    nlinarith only [h1, h3, hlam2, hC, hcbM]
  have hprod_lt : Real.exp (1 + C) * (1 + lam2) ^ (4 * b₂ ^ 2 * M) < 1 + lam1 / 2 := by
    have hlam1_eq : (lam2 ^ 2 / 2) * (1 + lam2 ^ 4) ^ E = lam1 / 2 := by
      change (fqcLambda2 c b₁ b₂ φ ^ 2 / 2) * (1 + fqcLambda2 c b₁ b₂ φ ^ 4) ^
        (32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ) =
          fqcLambda1 c b₁ b₂ φ / 2
      rw [fqcLambda1_def]; ring
    calc Real.exp (1 + C) * (1 + lam2) ^ (4 * b₂ ^ 2 * M)
        < (1 + lam2 ^ 4) ^ (1 + C) * (1 + lam2) ^ (4 * b₂ ^ 2 * M) :=
          mul_lt_mul_of_pos_right hexp_lt (Real.rpow_pos_of_pos (by linarith only [hlam2]) _)
      _ ≤ (1 + lam2 ^ 4) ^ (1 + C) * (1 + lam2 ^ 4) ^ (4 * b₂ ^ 2 * M) :=
          mul_le_mul_of_nonneg_left hrpow_lam (Real.rpow_nonneg (by positivity) _)
      _ = (1 + lam2 ^ 4) ^ ((1 + C) + 4 * b₂ ^ 2 * M) :=
          (Real.rpow_add (by linarith only [hbase_ge1]) _ _).symm
      _ ≤ (1 + lam2 ^ 4) ^ E := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hE_ge
      _ ≤ (lam2 ^ 2 / 2) * (1 + lam2 ^ 4) ^ E :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (by nlinarith only [hlam2])
      _ = lam1 / 2 := hlam1_eq
      _ < 1 + lam1 / 2 := lt_one_add _
  have hlog_lt := Real.log_lt_log (by positivity) hprod_lt
  rw [Real.log_mul (Real.exp_pos _).ne'
      (Real.rpow_pos_of_pos (by linarith only [hlam2]) _).ne',
    Real.log_exp, Real.log_rpow (by linarith only [hlam2])] at hlog_lt
  exact (lt_div_iff₀ (by positivity : 0 < 4 * b₂ ^ 2 * M)).mpr (by linarith only [hlog_lt])

end Constants

/-! ### 2. Curve Helpers, Local Quasisymmetry Wrappers, and Lower Length Bound -/

section CurveAndQsHelpers

private lemma fqc_log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1x : 0 < 1 + x := by linarith only [hx]
  have hsq : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith only [Real.sq_sqrt hx, Real.sqrt_nonneg x])
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1x)
  calc Real.log (1 + x) = Real.log ((Real.sqrt (1 + x)) ^ 2) := by rw [Real.sq_sqrt h1x.le]
    _ = 2 * Real.log (Real.sqrt (1 + x)) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * Real.sqrt x := by linarith only [hlog, hsq]

lemma homeo_coe_eq_of_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Set X} {G' : Set Y} (f : G ≃ₜ G') {x : X} (hx : x ∈ G) {y : Y} (hy : y ∈ G')
    (heq : x = (f.symm ⟨y, hy⟩ : X)) : (f ⟨x, hx⟩ : Y) = y := by
  have h : (⟨x, hx⟩ : G) = f.symm ⟨y, hy⟩ := Subtype.ext heq; rw [h, f.apply_symm_apply]

lemma fqc_eVariationOn_same_zero {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (a : ℝ) :
    (eVariationOn (affineSubcurve γ a a) (Icc 0 1)).toReal = 0 := by
  rw [affineSubcurve_same, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self _,
    ENNReal.toReal_zero]

lemma toReal_eVariationOn_affineSubcurve_mono {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} (hγ : IsRectifiableCurve γ) {a c d b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (eVariationOn (affineSubcurve γ c d) (Icc 0 1)).toReal ≤
      (eVariationOn (affineSubcurve γ a b) (Icc 0 1)).toReal := by
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hac, (hcd.trans hdb).trans hb.2⟩
  have hd01 : d ∈ Icc (0 : ℝ) 1 := ⟨(ha.1.trans hac).trans hcd, hdb.trans hb.2⟩
  rw [toReal_eVariationOn_affineSubcurve hγ hc01 hd01 hcd,
    toReal_eVariationOn_affineSubcurve hγ ha hb (hac.trans (hcd.trans hdb))]
  exact sub_le_sub (hγ.monotoneOn_variationOnFromTo hd01 hb hdb)
    (hγ.monotoneOn_variationOnFromTo ha hc01 hac)

lemma toReal_eVariationOn_rev_right {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {t : ℝ} :
    (eVariationOn (affineSubcurve (affineSubcurve γ 1 0) (1 - t) 1) (Icc 0 1)).toReal =
      (eVariationOn (affineSubcurve γ 0 t) (Icc 0 1)).toReal := by
  have heq : affineSubcurve (affineSubcurve γ 1 0) (1 - t) 1 =
      affineSubcurve (affineSubcurve γ 0 t) 1 0 := by
    ext u; simp only [affineSubcurve_apply, AffineMap.lineMap_apply_ring']; congr 1; ring
  rw [heq, eVariationOn_affineSubcurve_eq, uIcc_comm 1 0, uIcc_of_le zero_le_one]

lemma isProperDomain_of_subset {X : Type*} [TopologicalSpace X] {G D : Set X}
    (hG : IsProperDomain G) (hDG : D ⊆ G) (hD_dom : IsDomain D) : IsProperDomain D :=
  ⟨hD_dom, fun huniv ↦ hG.ne_univ (univ_subset_iff.mp (huniv ▸ hDG))⟩

lemma isCoarselyQH_restrictHomeo {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) :
    IsCoarselyQH (fqcM φ) (fqcC φ) (restrictHomeo f hDG) ∧
      IsCoarselyQH (fqcM φ) (fqcC φ) (restrictHomeo f hDG).symm := by
  have hfcqh := isFullyCoarselyQH_of_isFreelyQuasiconformal hqX hqY hG hG' hf
  have hfsymm_cqh := isFullyCoarselyQH_of_isFreelyQuasiconformal hqY hqX hG' hG (hf.symm hG.isOpen)
  have hfwd : IsCoarselyQH (fqcM φ) (fqcC φ) (restrictHomeo f hDG) := by
    rw [fqcM_def, fqcC_def]; exact hfcqh.2.2 D hDG hD_dom
  have hbwd_raw := hfsymm_cqh.2.2 (homeoImage f D) (homeoImage_subset f D)
    (isDomain_homeoImage f hG'.isOpen hDG hD_dom)
  rw [← fqcM_def φ, ← fqcC_def φ] at hbwd_raw
  have himg_eq : homeoImage f.symm (homeoImage f D) = D := homeoImage_symm_homeoImage f hDG
  refine ⟨hfwd, isCoarselyQH_iff.mpr ⟨hbwd_raw.1, hbwd_raw.2.1, fun x' y' ↦ ?_⟩⟩
  have hxy := hbwd_raw.2.2 ⟨x'.1, x'.2⟩ ⟨y'.1, y'.2⟩
  rwa [restrictHomeo_coe_apply, restrictHomeo_coe_apply, himg_eq] at hxy

lemma qhDist_symm_le_of_fqc {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f) (x' y' : G') :
    qhDist G (f.symm x' : X) (f.symm y' : X) ≤ fqcM φ * qhDist G' (x' : Y) (y' : Y) + fqcC φ := by
  have hc := (isCoarselyQH_restrictHomeo hqY hqX hG' hG (hf.symm hG.isOpen)
    Subset.rfl hG'.isDomain).1
  simpa only [restrictHomeo_coe_apply, homeoImage_eq_self] using (hc.2.2 x' y').2

lemma isSolidCurve_preimage_of_isShortCurve {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c ε : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y') (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X)) :
    IsSolidCurve D (fqcNu φ) (fqcH φ) γ := by
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hsol := ll_001 (isProperDomain_homeoImage f hG' hDG hD_dom)
    (isCoarselyQH_restrictHomeo hqX hqY hG hG' hf hDG hD_dom).2 hγ' hε1
  rw [← fqcNu_def, ← fqcH_def] at hsol
  refine hsol.congr fun t ht ↦ ?_
  rw [homeoMapCurve_apply _ hγ'.2.1.mapsTo ht, restrictHomeo_symm_coe_apply]
  exact (hγ_eq t ht).symm

lemma local_qs_fwd_ball_any {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f) {c₀ : X} (hc₀ : c₀ ∈ G) :
    ball c₀ (fqcQ c * frontierDist G c₀) ⊆ G ∧
      ∀ {u a b : X}, u ∈ ball c₀ (fqcQ c * frontierDist G c₀) →
        a ∈ ball c₀ (fqcQ c * frontierDist G c₀) → b ∈ ball c₀ (fqcQ c * frontierDist G c₀) →
        (huG : u ∈ G) → (haG : a ∈ G) → (hbG : b ∈ G) →
        u ≠ b → ∀ t : ℝ, 0 < t → dist u a ≤ t * dist u b →
        dist (f ⟨u, huG⟩ : Y) (f ⟨a, haG⟩ : Y) ≤
          hwzEta c φ t * dist (f ⟨u, huG⟩ : Y) (f ⟨b, hbG⟩ : Y) := by
  have : Nonempty X := ⟨c₀⟩; have : ConnectedSpace X := hqX.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hsub : ball c₀ (fqcQ c * frontierDist G c₀) ⊆ G :=
    ball_div_subset_of_isQuasiconvexSpace hqX hG hc₀
      ((mul_le_mul_of_nonneg_right (fqcQ_le_div hc) (frontierDist_nonneg G c₀)).trans_eq (by ring))
  have hqs := isQuasisymmetricWith_ball_of_isFreelyQuasiconformal hqX hqY hG hG' hf ⟨c₀, hc₀⟩
    (by rw [← fqcQ_def]; exact hsub)
  refine ⟨hsub, fun {u a b} hu ha hb _ _ _ hub t ht0 hdist ↦ ?_⟩
  exact hqs.2.2 ⟨u, by rw [fqcQ_def] at hu; exact hu⟩
    ⟨a, by rw [fqcQ_def] at ha; exact ha⟩ ⟨b, by rw [fqcQ_def] at hb; exact hb⟩
    t ht0 (fun h ↦ hub (congrArg Subtype.val h)) hdist

lemma local_qs_bwd_ball_any {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c : ℝ} {φ : ℝ → ℝ} (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f) {c'₀ : Y} (hc'₀ : c'₀ ∈ G') :
    ball c'₀ (fqcQ c * frontierDist G' c'₀) ⊆ G' ∧
      ∀ {u' a' b' : Y}, u' ∈ ball c'₀ (fqcQ c * frontierDist G' c'₀) →
        a' ∈ ball c'₀ (fqcQ c * frontierDist G' c'₀) →
        b' ∈ ball c'₀ (fqcQ c * frontierDist G' c'₀) →
        (hu'G' : u' ∈ G') → (ha'G' : a' ∈ G') → (hb'G' : b' ∈ G') →
        u' ≠ b' → ∀ t : ℝ, 0 < t → dist u' a' ≤ t * dist u' b' →
        dist (f.symm ⟨u', hu'G'⟩ : X) (f.symm ⟨a', ha'G'⟩ : X) ≤
          hwzEta c φ t * dist (f.symm ⟨u', hu'G'⟩ : X) (f.symm ⟨b', hb'G'⟩ : X) :=
  local_qs_fwd_ball_any hqY hqX hG' hG (hf.symm hG.isOpen) hc'₀

private lemma qhLength_affineSubcurve_ge_div_two_mul {Y : Type*} [MetricSpace Y]
    [ConnectedSpace Y] {D' : Set Y} (hD' : IsProperDomain D') {γ' : ℝ → Y}
    {x' y' : Y} (hγ' : IsRectifiableCurveIn D' γ' x' y') {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hup : ∀ s ∈ Icc a b, frontierDist D' (γ' s) ≤ 2 * δ₀) :
    (eVariationOn (affineSubcurve γ' a b) (Icc 0 1)).toReal / (2 * δ₀) ≤
      (qhLength D' (affineSubcurve γ' a b)).toReal := by
  have hsub := hγ'.subcurve ha hb; have hrect := hsub.toIsRectifiableCurve
  set L := (eVariationOn (affineSubcurve γ' a b) (Icc 0 1)).toReal
  have hle : ENNReal.ofReal (L / (2 * δ₀)) ≤ qhLength D' (affineSubcurve γ' a b) := by
    rw [qhLength_def, hrect.curveELIntegral_eq]
    have hpw : ∀ s ∈ Icc (0 : ℝ) L, ENNReal.ofReal (2 * δ₀)⁻¹ ≤
        qhDensity D' (naturalParameterization (affineSubcurve γ' a b) (Icc 0 1) 0 s) := by
      intro s _
      obtain ⟨u, hu, rfl⟩ :
          s ∈ variationOnFromTo (affineSubcurve γ' a b) (Icc 0 1) 0 '' Icc 0 1 := by
        rwa [hrect.image_variationOnFromTo_Icc]
      rw [hrect.naturalParameterization_variationOnFromTo hu, qhDensity_def]
      have hu_mem : AffineMap.lineMap a b u ∈ Icc a b := by
        rw [AffineMap.lineMap_apply_ring']
        exact ⟨by nlinarith only [hu.1, hu.2, hab], by nlinarith only [hu.1, hu.2, hab]⟩
      exact ENNReal.ofReal_le_ofReal
        (inv_anti₀ (frontierDist_pos_of_isProperDomain hD' (hsub.mapsTo hu)) (hup _ hu_mem))
    calc ENNReal.ofReal (L / (2 * δ₀)) = ENNReal.ofReal ((2 * δ₀)⁻¹ * L) := by rw [div_eq_inv_mul]
      _ = ∫⁻ _ in Icc (0 : ℝ) L, ENNReal.ofReal (2 * δ₀)⁻¹ := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc hpw
  exact (ENNReal.ofReal_le_iff_le_toReal (qhLength_ne_top hD' hsub)).mp hle

end CurveAndQsHelpers

/-! ### 3. Cigar Verification: Claims `z_01`, `zz_01`, `zz_02`, and `fqc_cigar_condition` -/

section CigarCondition

private lemma z_01_bwd_gap {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hb₁ : 1 ≤ b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    (hγ_maps : MapsTo γ (Icc 0 1) D)
    {t_z0 t_x0 : ℝ} (ht_z0 : t_z0 ∈ Icc (0 : ℝ) 1) (ht_x0 : t_x0 ∈ Icc (0 : ℝ) t_z0)
    (hnew_eq6 : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ t_z0 →
      dist (γ s) (γ t) ≤ fqcMu b₂ φ * frontierDist D (γ t))
    (hx0_len : (eVariationOn (affineSubcurve γ' 0 t_x0) (Icc 0 1)).toReal =
      fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t_x0))
    (hx0_first : ∀ t ∈ Ico (0 : ℝ) t_x0,
      (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal <
        fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t))
    (hfri2_x0 : ∀ s ∈ Icc (0 : ℝ) t_x0,
      dist (γ' s) (γ' t_x0) < (fqcQ c / (10 * c)) * frontierDist G' (γ' t_x0)) :
    ∃ t_x3 ∈ Icc (0 : ℝ) t_x0, t_x3 < t_x0 ∧
      dist (γ' t_x0) (γ' t_x3) <
        (3 / distortionInv (hwzEta c φ) (1 / fqcMu b₂ φ)) *
          frontierDist (homeoImage f D) (γ' t_x3) ∧
      (fqcLambda2 c b₁ b₂ φ / (1 + fqcMu b₂ φ)) * frontierDist D (γ t_x3) <
        dist (γ t_x3) (γ t_x0) := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  set D' := homeoImage f D; set q := fqcQ c; set η := hwzEta c φ; set M := fqcM φ
  set C := fqcC φ; set μ := fqcMu b₂ φ; set lam2 := fqcLambda2 c b₁ b₂ φ
  set lam1 := fqcLambda1 c b₁ b₂ φ
  have hη_fun := isDistortionFun_hwzEta hc hf.1; have hq_pos := fqcQ_pos hc
  have hμ := one_le_fqcMu b₂ φ; have hM := one_le_fqcM φ
  have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hf.1
  have hlam1_ge := one_two_eight_sq_le_fqcLambda1 hc hb₁ hb₂ hf.1
  have hlam1_pos : 0 < lam1 := by linarith only [hlam1_ge]
  have ht_x0_01 : t_x0 ∈ Icc (0 : ℝ) 1 := ⟨ht_x0.1, ht_x0.2.trans ht_z0.2⟩
  set x₀ := γ t_x0; set x'₀ := γ' t_x0
  have hx₀_D := hγ_maps ht_x0_01; have hx'₀_D' := hγ'.2.1.mapsTo ht_x0_01
  have hx'₀_G' := homeoImage_subset f D hx'₀_D'
  have hδG'_x0 := frontierDist_pos_of_isProperDomain hG' hx'₀_G'
  have hδD'_x0 := frontierDist_pos_of_isProperDomain hD'_prop hx'₀_D'
  have hL₀_pos : 0 < (eVariationOn (affineSubcurve γ' 0 t_x0) (Icc 0 1)).toReal := by
    rw [hx0_len]; exact mul_pos hlam1_pos hδD'_x0
  obtain ⟨t_x3, ht_x3, hlen_03, hlen_30⟩ :=
    exists_param_eVariationOn_eq hγ'.2.1.toIsRectifiableCurve ⟨le_rfl, zero_le_one⟩ ht_x0_01
      ht_x0.1 (half_pos hL₀_pos).le (half_le_self hL₀_pos.le)
  have ht_x3_lt : t_x3 < t_x0 := by
    by_contra! hge; rw [le_antisymm ht_x3.2 hge, fqc_eVariationOn_same_zero] at hlen_30
    linarith only [hL₀_pos, hlen_30]
  have ht_x3_01 : t_x3 ∈ Icc (0 : ℝ) 1 := ⟨ht_x3.1, ht_x3.2.trans ht_x0_01.2⟩
  set x₃ := γ t_x3; set x'₃ := γ' t_x3
  have hx₃_D := hγ_maps ht_x3_01; have hx'₃_D' := hγ'.2.1.mapsTo ht_x3_01
  have hx'₃_G' := homeoImage_subset f D hx'₃_D'
  have hδD'_x3 := frontierDist_pos_of_isProperDomain hD'_prop hx'₃_D'
  have hδD_x3 := frontierDist_pos_of_isProperDomain hD_prop hx₃_D
  have hδ0_lt_2δ3 : frontierDist D' x'₀ < 2 * frontierDist D' x'₃ :=
    (mul_lt_mul_iff_right₀ hlam1_pos).mp
      (by linarith only [hx0_first t_x3 ⟨ht_x3.1, ht_x3_lt⟩, hlen_03, hx0_len])
  obtain ⟨x'₂, hx'₂_fr, hx'₂_dist⟩ := exists_mem_frontier_dist_lt hD'_prop hx'₀_D'
    (by norm_num : (1 : ℝ) < 3 / 2)
  have heq_lwz7 : dist x'₂ x'₀ < 3 * frontierDist D' x'₃ := by
    rw [dist_comm]; linarith only [hx'₂_dist, hδ0_lt_2δ3]
  have hkD'_03_gt : Real.log (1 + lam1 / 2) - 1 ≤ qhDist D' x'₀ x'₃ := by
    have hsub := hγ'.subcurve hqY hD'_prop ht_x3_01 ht_x0_01 ht_x3.2
    have hlen_real : (qhLength D' (affineSubcurve γ' t_x3 t_x0)).toReal ≤ qhDist D' x'₃ x'₀ + ε :=
      ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg D' _ _) hε0.le) hsub.2.2
    have hlog_real : Real.log (1 + (eVariationOn (affineSubcurve γ' t_x3 t_x0) (Icc 0 1)).toReal /
        min (frontierDist D' x'₃) (frontierDist D' x'₀)) ≤ qhDist D' x'₃ x'₀ + ε :=
      ((ENNReal.ofReal_le_iff_le_toReal (qhLength_ne_top hD'_prop hsub.2.1)).mp
        (log_one_add_length_div_le_qhLength hD'_prop hsub.2.1)).trans hlen_real
    have hdiv_ge : lam1 / 2 ≤ (eVariationOn (affineSubcurve γ' t_x3 t_x0) (Icc 0 1)).toReal /
        min (frontierDist D' x'₃) (frontierDist D' x'₀) := by
      have hx0' : (eVariationOn (affineSubcurve γ' 0 t_x0) (Icc 0 1)).toReal =
          lam1 * frontierDist D' x'₀ := hx0_len
      rw [show (eVariationOn (affineSubcurve γ' t_x3 t_x0) (Icc 0 1)).toReal =
          (lam1 / 2) * frontierDist D' x'₀ by linarith only [hlen_30, hx0'],
        le_div_iff₀ (lt_min hδD'_x3 hδD'_x0)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    rw [qhDist_comm] at hlog_real
    linarith only [Real.log_le_log (by positivity) (add_le_add_right hdiv_ge 1), hlog_real, hε1]
  have hkD'_03_gt1 : 1 < qhDist D' x'₀ x'₃ := by
    have he2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h9 : Real.exp 2 < 9 := by nlinarith only [he2, fqcExp_one_lt_three, Real.exp_pos 1]
    linarith only [(Real.lt_log_iff_exp_lt (by positivity)).mpr
      (by linarith only [h9, hlam1_ge] : Real.exp 2 < 1 + lam1 / 2), hkD'_03_gt]
  have hd'_03_gt : frontierDist D' x'₀ / (3 * c) < dist x'₀ x'₃ := by
    by_contra! hle
    have hmul : 3 * c * (dist x'₀ x'₃ / frontierDist D' x'₀) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one hδD'_x0).mpr (((le_div_iff₀ (by positivity : 0 < 3 * c)).mp hle).trans_eq'
        (mul_comm _ _))
    linarith only [hkD'_03_gt1, (ll_11_le hqY hD'_prop hx'₀_D' hx'₃_D' (Or.inl hle)).2, hmul]
  have hx'₂_ball : x'₂ ∈ ball x'₀ (q * frontierDist G' x'₀) := by
    rw [mem_ball]
    have h2 : frontierDist D' x'₀ < 3 * c * dist x'₀ x'₃ :=
      ((div_lt_iff₀ (by positivity : 0 < 3 * c)).mp hd'_03_gt).trans_eq (by ring)
    have h3 : dist x'₀ x'₃ < (q / (10 * c)) * frontierDist G' x'₀ := by
      rw [dist_comm]; exact hfri2_x0 t_x3 ht_x3
    calc dist x'₂ x'₀ < (3 / 2 : ℝ) * frontierDist D' x'₀ := by rwa [dist_comm]
      _ < (3 / 2) * (3 * c * ((q / (10 * c)) * frontierDist G' x'₀)) :=
          mul_lt_mul_of_pos_left (h2.trans (mul_lt_mul_of_pos_left h3 (by positivity)))
            (by norm_num)
      _ = (9 / 20 : ℝ) * (q * frontierDist G' x'₀) := by field_simp; ring
      _ < q * frontierDist G' x'₀ := by nlinarith only [hq_pos, hδG'_x0]
  have hx'₃_ball : x'₃ ∈ ball x'₀ (q * frontierDist G' x'₀) :=
    (hfri2_x0 t_x3 ht_x3).trans (mul_lt_mul_of_pos_right
      (div_lt_self hq_pos (by linarith only [hc] : 1 < 10 * c)) hδG'_x0)
  have hqs_bwd := local_qs_bwd_ball_any hqX hqY hG hG' hf hx'₀_G'
  have hx'₂_G' := hqs_bwd.1 hx'₂_ball; set x₂ := (f.symm ⟨x'₂, hx'₂_G'⟩ : X)
  have hx₂_fr_G := (frontier_homeoImage_inter f hG.isOpen hG'.isOpen D hx'₂_G').mp
    ⟨hx'₂_fr, hx'₂_G'⟩
  have hx'₂_ne : x'₀ ≠ x'₂ := fun heq ↦ by
    rw [frontier, hD'_prop.isOpen.interior_eq] at hx'₂_fr; exact hx'₂_fr.2 (heq ▸ hx'₀_D')
  have hx'₃_ne : x'₀ ≠ x'₃ := fun heq ↦ by
    have h0 : frontierDist D' x'₀ / (3 * c) < 0 := by simpa only [heq, dist_self] using hd'_03_gt
    linarith only [div_pos hδD'_x0 (by positivity : 0 < 3 * c), h0]
  have hx₂_ne : x₀ ≠ x₂ := fun heq ↦ by
    have hfr : x₀ ∈ frontier D := heq ▸ hx₂_fr_G.1
    rw [frontier, hD_prop.isOpen.interior_eq] at hfr; exact hfr.2 hx₀_D
  have hx₃_ne : x₀ ≠ x₃ := fun heq ↦ hx'₃_ne <| by
    have h0 := homeo_coe_eq_of_symm f (hDG hx₀_D) hx'₀_G' (hγ_eq t_x0 ht_x0_01)
    have h3 := homeo_coe_eq_of_symm f (hDG hx₃_D) hx'₃_G' (hγ_eq t_x3 ht_x3_01)
    dsimp only [x'₀, x'₃]; rw [← h0, ← h3]; exact congrArg (fun p : G ↦ (f p : Y)) (Subtype.ext heq)
  have hx₃_x₀_le : dist x₃ x₀ ≤ μ * dist x₂ x₀ := by
    have h2 : frontierDist D x₀ ≤ dist x₀ x₂ := frontierDist_le_dist_of_mem_frontier hx₂_fr_G.1
    rw [dist_comm x₀ x₂] at h2
    exact (hnew_eq6 t_x3 t_x0 ht_x3.1 ht_x3.2 ht_x0.2).trans
      (mul_le_mul_of_nonneg_left h2 (by linarith only [hμ]))
  have hqs_x0_23 : dist x₀ x₂ ≤ η (dist x'₀ x'₂ / dist x'₀ x'₃) * dist x₀ x₃ := by
    have h1 := hqs_bwd.2 (mem_ball_self (mul_pos hq_pos hδG'_x0)) hx'₂_ball hx'₃_ball
      hx'₀_G' hx'₂_G' hx'₃_G' hx'₃_ne (dist x'₀ x'₂ / dist x'₀ x'₃)
      (div_pos (dist_pos.mpr hx'₂_ne) (dist_pos.mpr hx'₃_ne))
      (by rw [div_mul_cancel₀ _ (dist_pos.mpr hx'₃_ne).ne'])
    rwa [← hγ_eq t_x0 ht_x0_01, ← hγ_eq t_x3 ht_x3_01] at h1
  have hz_071 : dist x'₀ x'₃ < (3 / distortionInv η (1 / μ)) * frontierDist D' x'₃ := by
    have hdi_pos := distortionInv_pos hη_fun (by positivity : 0 < 1 / μ)
    have hinv_le : 1 / μ ≤ η (dist x'₀ x'₂ / dist x'₀ x'₃) := by
      have hd02_pos : 0 < dist x₀ x₂ := dist_pos.mpr hx₂_ne
      rw [div_le_iff₀ (by linarith only [hμ] : 0 < μ)]
      calc 1 = dist x₀ x₂ / dist x₀ x₂ := (div_self hd02_pos.ne').symm
        _ ≤ (η (dist x'₀ x'₂ / dist x'₀ x'₃) * (μ * dist x₀ x₂)) / dist x₀ x₂ :=
            div_le_div_of_nonneg_right (hqs_x0_23.trans (mul_le_mul_of_nonneg_left
              (by rw [dist_comm x₀ x₃, dist_comm x₀ x₂]; exact hx₃_x₀_le)
              (hη_fun.nonneg (by positivity)))) hd02_pos.le
        _ = η (dist x'₀ x'₂ / dist x'₀ x'₃) * μ := by field_simp [hd02_pos.ne']
    have hmul : dist x'₀ x'₃ ≤ dist x'₂ x'₀ / distortionInv η (1 / μ) := by
      rw [le_div_iff₀ hdi_pos, mul_comm, ← le_div_iff₀ (dist_pos.mpr hx'₃_ne), dist_comm x'₂ x'₀]
      exact (distortionInv_le_iff hη_fun (div_nonneg dist_nonneg dist_nonneg)
        (by positivity)).mpr hinv_le
    exact (hmul.trans_lt (div_lt_div_of_pos_right heq_lwz7 hdi_pos)).trans_eq (by ring)
  have heq_ll2 : (lam2 / (1 + μ)) * frontierDist D x₃ < dist x₃ x₀ := by
    have hlog_lam2 := z_01_log_lambda1_gt hc hb₁ hb₂ hf.1
    change Real.log (1 + lam2) <
      (Real.log (1 + lam1 / 2) - 1 - C) / (4 * b₂ ^ 2 * M) at hlog_lam2
    have hk_cqh : qhDist D' x'₀ x'₃ ≤ M * qhDist D x₀ x₃ + C := by
      have h1 := ((isCoarselyQH_restrictHomeo hqX hqY hG hG' hf hDG hD_dom).1.2.2
        ⟨x₀, hx₀_D⟩ ⟨x₃, hx₃_D⟩).2
      rwa [restrictHomeo_coe_apply, restrictHomeo_coe_apply,
        homeo_coe_eq_of_symm f (hDG hx₀_D) hx'₀_G' (hγ_eq t_x0 ht_x0_01),
        homeo_coe_eq_of_symm f (hDG hx₃_D) hx'₃_G' (hγ_eq t_x3 ht_x3_01)] at h1
    have hkD_ge : (Real.log (1 + lam1 / 2) - 1 - C) / M ≤ qhDist D x₃ x₀ := by
      rw [qhDist_comm D x₃ x₀, div_le_iff₀ (by linarith only [hM])]
      linarith only [hkD'_03_gt, hk_cqh]
    have hlog_dist : Real.log (1 + lam2) <
        Real.log (1 + dist x₃ x₀ / min (frontierDist D x₃) (frontierDist D x₀)) := by
      have h1 : Real.log (1 + lam2) < qhDist D x₃ x₀ / (4 * b₂ ^ 2) := by
        refine hlog_lam2.trans_le ?_
        rw [show (Real.log (1 + lam1 / 2) - 1 - C) / (4 * b₂ ^ 2 * M) =
            ((Real.log (1 + lam1 / 2) - 1 - C) / M) / (4 * b₂ ^ 2) by ring]
        exact div_le_div_of_nonneg_right hkD_ge (by positivity)
      exact h1.trans_le ((div_le_iff₀ (by positivity : 0 < 4 * b₂ ^ 2)).mpr
        (by linarith only [BHK_lem hD_prop hD_unif hx₃_D hx₀_D]))
    have hmin_pos := lt_min hδD_x3 (frontierDist_pos_of_isProperDomain hD_prop hx₀_D)
    have hdist_min : lam2 * min (frontierDist D x₃) (frontierDist D x₀) < dist x₃ x₀ :=
      (lt_div_iff₀ hmin_pos).mp (by
        linarith only [(Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_dist])
    have hmin_ge : frontierDist D x₃ / (1 + μ) ≤ min (frontierDist D x₃) (frontierDist D x₀) :=
      le_min (div_le_self hδD_x3.le (by linarith only [hμ]))
        ((div_le_iff₀ (by linarith only [hμ] : 0 < 1 + μ)).mpr (by
          linarith only [(le_abs_self _).trans (abs_frontierDist_sub_le D x₃ x₀),
            hnew_eq6 t_x3 t_x0 ht_x3.1 ht_x3.2 ht_x0.2]))
    exact ((mul_le_mul_of_nonneg_left hmin_ge (by linarith only [hlam2])).trans_lt
      hdist_min).trans_eq' (by ring)
  exact ⟨t_x3, ht_x3, ht_x3_lt, hz_071, heq_ll2⟩

/-- Claim `\label{z-01}` (`main.tex:1143-1220`): along the subarc `γ[x₀, z₀]` after the first
hitting point `x₀` where `len(γ'[x', x'₀]) = λ₁ δ_{D'}(x'₀)`, `δ_G(z) ≤ λ₂ δ_D(z)`. -/
theorem z_01 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hb₁ : 1 ≤ b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    {t_z0 t_x0 : ℝ} (ht_z0 : t_z0 ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist D (γ t) ≤ frontierDist D (γ t_z0))
    (ht_x0 : t_x0 ∈ Icc (0 : ℝ) t_z0)
    (hx0_len : (eVariationOn (affineSubcurve γ' 0 t_x0) (Icc 0 1)).toReal =
      fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t_x0))
    (hx0_first : ∀ t ∈ Ico (0 : ℝ) t_x0,
      (eVariationOn (affineSubcurve γ' 0 t) (Icc 0 1)).toReal <
        fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t)) :
    ∀ t ∈ Icc t_x0 t_z0, frontierDist G (γ t) ≤ fqcLambda2 c b₁ b₂ φ * frontierDist D (γ t) := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hγ_solid := isSolidCurve_preimage_of_isShortCurve hqX hqY hG hG' hf hDG hD_dom hγ'
    hε1 hγ_eq
  have hll15 := (ll_15_part1 hD_prop hD_unif hγ_solid ht_z0 hmax).1
  have hnew_eq6 : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ t_z0 →
      dist (γ s) (γ t) ≤ fqcMu b₂ φ * frontierDist D (γ t) := fun s t hs0 hst htz ↦ by
    have hcomp := (isCompact_Icc.image_of_continuousOn ((isSolidCurve_iff.mp hγ_solid).2.2.1.mono
      (Icc_subset_Icc_right (htz.trans ht_z0.2)))).isBounded
    exact (dist_le_diam_of_mem hcomp ⟨s, ⟨hs0, hst⟩, rfl⟩
      ⟨t, ⟨hs0.trans hst, le_rfl⟩, rfl⟩).trans ((hll15 t ⟨hs0.trans hst, htz⟩).trans_eq
        (by rw [← fqcMu_def]))
  have hγ_maps := (isSolidCurve_iff.mp hγ_solid).2.2.2.1
  set D' := homeoImage f D; set q := fqcQ c; set η := hwzEta c φ; set C := fqcC φ
  set μ := fqcMu b₂ φ; set lam2 := fqcLambda2 c b₁ b₂ φ
  have hη_fun := isDistortionFun_hwzEta hc hf.1
  have hq_pos := fqcQ_pos hc; have hq_le_48 := fqcQ_le_one_div_48 hc
  have hC := fqcC_nonneg hf.1; have hμ := one_le_fqcMu b₂ φ
  have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hf.1
  have hf_solid := hf.isSolidMap hG.isDomain
  have hf_val : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), (f ⟨γ t, hDG (hγ_maps ht)⟩ : Y) = γ' t :=
    fun t ht ↦ homeo_coe_eq_of_symm f _ _ (hγ_eq t ht)
  intro t_x1 ht_x1
  by_contra! hgt_lam2
  have ht_x1_01 : t_x1 ∈ Icc (0 : ℝ) 1 := ⟨ht_x0.1.trans ht_x1.1, ht_x1.2.trans ht_z0.2⟩
  have ht_x0_01 : t_x0 ∈ Icc (0 : ℝ) 1 := ⟨ht_x0.1, ht_x0.2.trans ht_z0.2⟩
  set x₁ := γ t_x1; set x'₁ := γ' t_x1; set x₀ := γ t_x0; set x'₀ := γ' t_x0
  have hx₁_G := hDG (hγ_maps ht_x1_01); have hx₀_G := hDG (hγ_maps ht_x0_01)
  have hx'₁_G' := homeoImage_subset f D (hγ'.2.1.mapsTo ht_x1_01)
  have hδG_x1 := frontierDist_pos_of_isProperDomain hG hx₁_G
  have hδG'_x1 := frontierDist_pos_of_isProperDomain hG' hx'₁_G'
  have hfri1 : ∀ s ∈ Icc (0 : ℝ) t_x1, dist (γ s) x₁ ≤ (μ / lam2) * frontierDist G x₁ :=
    fun s hs ↦ by
      have h2 : frontierDist D x₁ < frontierDist G x₁ / lam2 :=
        (lt_div_iff₀ (by linarith only [hlam2])).mpr ((mul_comm _ _).trans_lt hgt_lam2)
      exact (hnew_eq6 s t_x1 hs.1 hs.2 ht_x1.2).trans
        ((mul_le_mul_of_nonneg_left h2.le (by linarith only [hμ])).trans_eq (by ring))
  have hfri2_x1 : ∀ s ∈ Icc (0 : ℝ) t_x1,
      dist (γ' s) x'₁ ≤ (q / (21 * c)) * frontierDist G' x'₁ := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht_x1_01.2⟩
    have hz_G := hDG (hγ_maps hs01)
    have hdi_pos := distortionInv_pos hf.1.1 (by positivity : 0 < q / (21 * c * Real.exp 1))
    have hmu_div : 3 * c * (μ / lam2) ≤ distortionInv φ (q / (21 * c * Real.exp 1)) := by
      have hdiv := three_c_mu_div_le_fqcLambda2 c b₁ b₂ φ
      change 3 * c * μ / distortionInv φ (q / (21 * c * Real.exp 1)) ≤ lam2 at hdiv
      rw [div_le_iff₀ hdi_pos] at hdiv
      exact ((by ring : 3 * c * (μ / lam2) = (3 * c * μ) / lam2) ▸
        (div_le_iff₀ (by linarith only [hlam2])).mpr (hdiv.trans_eq (mul_comm _ _)))
    have hq_exp_le1 : q / (21 * c * Real.exp 1) ≤ 1 := by
      have hden : 1 ≤ 21 * c * Real.exp 1 := by nlinarith only [hc, Real.add_one_le_exp (1 : ℝ)]
      exact div_le_one_of_le₀ ((hq_le_48.trans (by norm_num)).trans hden) (by positivity)
    have hdist_le : dist x₁ (γ s) ≤ frontierDist G x₁ / (3 * c) := by
      have h1 := hfri1 s hs; rw [dist_comm] at h1
      have h3c_le := hmu_div.trans ((distortionInv_le_self_of_isDistortionHomeo hf.1
        (by positivity)).trans hq_exp_le1)
      have hmul_le : μ / lam2 ≤ 1 / (3 * c) :=
        (le_div_iff₀ (by positivity : 0 < 3 * c)).mpr (by linarith only [h3c_le])
      exact h1.trans ((mul_le_mul_of_nonneg_right hmul_le hδG_x1.le).trans_eq (by ring))
    have hkG : qhDist G x₁ (γ s) ≤ distortionInv φ (q / (21 * c * Real.exp 1)) := by
      have hll := (ll_11_le hqX hG hx₁_G hz_G (Or.inl hdist_le)).2
      have hdiv_le : dist x₁ (γ s) / frontierDist G x₁ ≤ μ / lam2 :=
        (div_le_iff₀ hδG_x1).mpr (by rw [dist_comm]; exact hfri1 s hs)
      exact hll.trans ((mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans hmu_div)
    have hkG' : qhDist G' x'₁ (γ' s) ≤ q / (21 * c * Real.exp 1) := by
      have hsol := hf_solid.1.2 ⟨x₁, hx₁_G⟩ ⟨γ s, hz_G⟩
      rw [hf_val t_x1 ht_x1_01, hf_val s hs01] at hsol
      have hmono := hf.1.1.2.1.monotoneOn (qhDist_nonneg G x₁ (γ s))
        (distortionInv_nonneg φ _) hkG
      rw [apply_distortionInv hf.1.1 (by positivity)] at hmono; exact hsol.trans hmono
    have hd' := dist_le_exp_qhDist_sub_one_mul hG' (qhEDist_ne_top_of_isQuasiconvexSpace hqY hG'
      hx'₁_G' (homeoImage_subset f D (hγ'.2.1.mapsTo hs01)))
    have hexp := exp_sub_one_le_exp_one_mul (qhDist_nonneg G' x'₁ (γ' s)) (hkG'.trans hq_exp_le1)
    have hmul : Real.exp 1 * qhDist G' x'₁ (γ' s) ≤ q / (21 * c) :=
      (mul_le_mul_of_nonneg_left hkG' (Real.exp_pos 1).le).trans_eq
        (by field_simp [(Real.exp_pos 1).ne'])
    rw [dist_comm] at hd'
    exact hd'.trans (mul_le_mul_of_nonneg_right (hexp.trans hmul) hδG'_x1.le)
  have hδ_x0_x1 : (20 / 21 : ℝ) * frontierDist G' x'₁ < frontierDist G' x'₀ := by
    have hd01 := hfri2_x1 t_x0 ⟨ht_x0.1, ht_x1.1⟩; rw [dist_comm] at hd01
    have hq_small : q / (21 * c) < 1 / 21 := by
      have h1 : q / (21 * c) ≤ (1 / 48) / 21 :=
        div_le_div₀ (by positivity) hq_le_48 (by norm_num) (by linarith only [hc])
      linarith only [h1]
    linarith only [(le_abs_self _).trans (abs_frontierDist_sub_le G' x'₁ x'₀), hd01,
      mul_lt_mul_of_pos_right hq_small hδG'_x1]
  have hfri2_x0 : ∀ s ∈ Icc (0 : ℝ) t_x1,
      dist (γ' s) x'₀ < (q / (10 * c)) * frontierDist G' x'₀ := fun s hs ↦ by
    have h2 := hfri2_x1 t_x0 ⟨ht_x0.1, ht_x1.1⟩; rw [dist_comm x'₀ x'₁] at h2
    have hsum : dist (γ' s) x'₀ ≤ (2 * q / (21 * c)) * frontierDist G' x'₁ :=
      ((dist_triangle (γ' s) x'₁ x'₀).trans (add_le_add (hfri2_x1 s hs) h2)).trans_eq (by ring)
    exact hsum.trans_lt ((mul_lt_mul_of_pos_left
      (by linarith only [hδ_x0_x1] : frontierDist G' x'₁ < (21 / 20 : ℝ) * frontierDist G' x'₀)
      (by positivity)).trans_eq (by ring))
  obtain ⟨t_x3, ht_x3, _, hz_071, heq_ll2⟩ := z_01_bwd_gap hqX hqY hG hG' hb₁ hf hDG
    hD_dom hD_unif hγ' hε0 hε1 hγ_eq hγ_maps ht_z0 ht_x0 hnew_eq6 hx0_len hx0_first
    fun s hs ↦ hfri2_x0 s ⟨hs.1, hs.2.trans ht_x1.1⟩
  have ht_x3_01 : t_x3 ∈ Icc (0 : ℝ) 1 := ⟨ht_x3.1, ht_x3.2.trans ht_x0_01.2⟩
  set x₃ := γ t_x3; set x'₃ := γ' t_x3
  have hx₃_D := hγ_maps ht_x3_01; have hx₃_G := hDG hx₃_D
  obtain ⟨x₄, hx₄_fr, hx₄_dist⟩ := exists_mem_frontier_dist_lt hD_prop hx₃_D
    (by norm_num : (1 : ℝ) < 2)
  have hqs_fwd := local_qs_fwd_ball_any hqX hqY hG hG' hf hx₁_G
  have h12 : 12 * μ / q ≤ lam2 := by
    have h1 : 1 ≤ c * (C + 1) := one_le_mul_of_one_le_of_one_le hc (by linarith only [hC])
    exact (div_le_div_of_nonneg_right (by nlinarith only [h1, hμ]) hq_pos.le).trans
      (twelve_c_mu_div_le_fqcLambda2 c b₁ b₂ φ)
  have h5_12 : (2 + 3 * μ) / lam2 < q / 2 := by
    have h1 : (2 + 3 * μ) / lam2 ≤ (5 * μ) / (12 * μ / q) :=
      div_le_div₀ (by positivity) (by linarith only [hμ]) (by positivity) h12
    have h2 : (5 * μ) / (12 * μ / q) = (5 / 12 : ℝ) * q := by
      field_simp [(by linarith only [hμ] : μ ≠ 0)]
    linarith only [h1, h2, hq_pos]
  have hx₄_ball : x₄ ∈ ball x₁ (q * frontierDist G x₁) := by
    rw [mem_ball]
    have h31 := hnew_eq6 t_x3 t_x1 ht_x3.1 (ht_x3.2.trans ht_x1.1) ht_x1.2
    have hδ3_le : frontierDist D x₃ ≤ (1 + μ) * frontierDist D x₁ := by
      linarith only [(le_abs_self _).trans (abs_frontierDist_sub_le D x₃ x₁), h31]
    have hδD_x1 : frontierDist D x₁ < frontierDist G x₁ / lam2 :=
      (lt_div_iff₀ (by linarith only [hlam2])).mpr ((mul_comm _ _).trans_lt hgt_lam2)
    have htri := dist_triangle x₄ x₃ x₁; rw [dist_comm x₄ x₃] at htri
    calc dist x₄ x₁ ≤ dist x₃ x₄ + dist x₃ x₁ := htri
      _ < (2 + 3 * μ) * frontierDist D x₁ := by nlinarith only [hx₄_dist, h31, hδ3_le, hμ]
      _ < ((2 + 3 * μ) / lam2) * frontierDist G x₁ :=
          (mul_lt_mul_of_pos_left hδD_x1 (by positivity)).trans_eq (by ring)
      _ < q * frontierDist G x₁ :=
          (mul_lt_mul_of_pos_right h5_12 hδG_x1).trans (by nlinarith only [hq_pos, hδG_x1])
  have hμ_div_q : μ / lam2 < q := by
    have h1 : μ / lam2 ≤ μ / (12 * μ / q) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h12
    have h2 : μ / (12 * μ / q) = q / 12 := by field_simp [(by linarith only [hμ] : μ ≠ 0)]
    linarith only [h1, h2, hq_pos]
  have hx₀_ball : x₀ ∈ ball x₁ (q * frontierDist G x₁) :=
    (hfri1 t_x0 ⟨ht_x0.1, ht_x1.1⟩).trans_lt (mul_lt_mul_of_pos_right hμ_div_q hδG_x1)
  have hx₃_ball : x₃ ∈ ball x₁ (q * frontierDist G x₁) :=
    (hfri1 t_x3 ⟨ht_x3.1, ht_x3.2.trans ht_x1.1⟩).trans_lt
      (mul_lt_mul_of_pos_right hμ_div_q hδG_x1)
  have hx₄_G := hqs_fwd.1 hx₄_ball; set x'₄ := (f ⟨x₄, hx₄_G⟩ : Y)
  have hx'₄_fr : x'₄ ∈ frontier D' ∩ G' :=
    (frontier_homeoImage_inter f hG.isOpen hG'.isOpen D (f ⟨x₄, hx₄_G⟩).2).mpr
      (by simpa only [f.symm_apply_apply] using ⟨hx₄_fr, hx₄_G⟩)
  have hx₃_ne : x₃ ≠ x₀ := fun heq ↦ by
    have h1 := heq_ll2; rw [heq, dist_self] at h1
    change lam2 / (1 + μ) * frontierDist D x₀ < 0 at h1
    exact h1.not_ge (mul_nonneg (div_nonneg (by linarith only [hlam2]) (by linarith only [hμ]))
      (frontierDist_nonneg _ _))
  have hx'₃_ne : x'₃ ≠ x'₀ := fun heq ↦ hx₃_ne <| by
    have h1 : (f ⟨x₃, hx₃_G⟩ : Y) = (f ⟨x₀, hx₀_G⟩ : Y) := by
      rw [hf_val t_x3 ht_x3_01, hf_val t_x0 ht_x0_01]; exact heq
    exact congrArg Subtype.val (f.injective (Subtype.ext h1))
  have hratio_x3 : dist x₃ x₄ ≤ (2 * (1 + μ) / lam2) * dist x₃ x₀ := by
    have heq : 2 * frontierDist D x₃ =
        (2 * (1 + μ) / lam2) * ((lam2 / (1 + μ)) * frontierDist D x₃) := by
      field_simp [(by linarith only [hμ] : 1 + μ ≠ 0), (by linarith only [hlam2] : lam2 ≠ 0)]
    linarith only [hx₄_dist, mul_lt_mul_of_pos_left heq_ll2
      (by positivity : 0 < 2 * (1 + μ) / lam2), heq]
  have hqs_340 : dist x'₃ x'₄ ≤ η (2 * (1 + μ) / lam2) * dist x'₃ x'₀ := by
    have h1 := hqs_fwd.2 hx₃_ball hx₄_ball hx₀_ball hx₃_G hx₄_G hx₀_G hx₃_ne
      (2 * (1 + μ) / lam2) (by positivity) hratio_x3
    rwa [hf_val t_x3 ht_x3_01, hf_val t_x0 ht_x0_01] at h1
  have hdi_inv_pos := distortionInv_pos hη_fun (by positivity : 0 < 1 / μ)
  have hlower : (1 / 3 : ℝ) * distortionInv η (1 / μ) * dist x'₃ x'₀ < dist x'₃ x'₄ := by
    rw [dist_comm x'₃ x'₀]
    have hlt := mul_lt_mul_of_pos_left hz_071
      (by positivity : 0 < (1 / 3 : ℝ) * distortionInv η (1 / μ))
    have hdi_ne : distortionInv η (1 / μ) ≠ 0 := hdi_inv_pos.ne'
    have heq : (1 / 3 : ℝ) * distortionInv η (1 / μ) *
        ((3 / distortionInv η (1 / μ)) * frontierDist D' x'₃) = frontierDist D' x'₃ := by
      field_simp [hdi_ne]
    change (1 / 3 : ℝ) * distortionInv η (1 / μ) * dist x'₀ x'₃ <
      (1 / 3 : ℝ) * distortionInv η (1 / μ) *
        ((3 / distortionInv η (1 / μ)) * frontierDist D' x'₃) at hlt
    linarith only [hlt, heq, frontierDist_le_dist_of_mem_frontier (x := x'₃) hx'₄_fr.1]
  have heta_gt := lt_of_mul_lt_mul_right (hlower.trans_le hqs_340) (dist_pos.mpr hx'₃_ne).le
  have hdiv_le : 2 * (1 + μ) / lam2 ≤ distortionInv η ((1 / 3) * distortionInv η (1 / μ)) := by
    have h2 := two_one_add_mu_div_le_fqcLambda2 c b₁ b₂ φ
    change 2 * (1 + μ) / distortionInv η ((1 / 3) * distortionInv η (1 / μ)) ≤ lam2 at h2
    rw [div_le_iff₀ (distortionInv_pos hη_fun (by positivity))] at h2
    exact (div_le_iff₀ (by linarith only [hlam2] : 0 < lam2)).mpr (by linarith only [h2])
  linarith only [heta_gt,
    (le_distortionInv_iff hη_fun (by positivity) (by positivity)).mp hdiv_le]

/-- Claim `\label{zz-01}` (`main.tex:1228-1229`): symmetric bound along `γ[y₀, z₀]` via curve
reversal and `z_01`. -/
theorem zz_01 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hb₁ : 1 ≤ b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y')
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    {t_z0 t_y0 : ℝ} (ht_z0 : t_z0 ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, frontierDist D (γ t) ≤ frontierDist D (γ t_z0))
    (ht_y0 : t_y0 ∈ Icc t_z0 (1 : ℝ))
    (hy0_len : (eVariationOn (affineSubcurve γ' t_y0 1) (Icc 0 1)).toReal =
      fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t_y0))
    (hy0_first : ∀ t ∈ Ioc t_y0 (1 : ℝ),
      (eVariationOn (affineSubcurve γ' t 1) (Icc 0 1)).toReal <
        fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ' t)) :
    ∀ t ∈ Icc t_z0 t_y0, frontierDist G (γ t) ≤ fqcLambda2 c b₁ b₂ φ * frontierDist D (γ t) := by
  let γ'_rev := affineSubcurve γ' 1 0; let γ_rev := affineSubcurve γ 1 0
  have hγ'_rev : IsShortCurve (homeoImage f D) ε γ'_rev y' x' := isShortCurve_symm hγ'
  have hγ_rev_eq : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      γ_rev s = (f.symm ⟨γ'_rev s, homeoImage_subset f D (hγ'_rev.2.1.mapsTo hs)⟩ : X) := by
    intro s hs; simp only [γ_rev, γ'_rev, affineSubcurve_one_zero]
    exact hγ_eq (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have hmax_rev : ∀ s ∈ Icc (0 : ℝ) 1,
      frontierDist D (γ_rev s) ≤ frontierDist D (γ_rev (1 - t_z0)) := fun s hs ↦ by
    simp only [γ_rev, affineSubcurve_one_zero, sub_sub_cancel]
    exact hmax (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have hlen_rev : (eVariationOn (affineSubcurve γ'_rev 0 (1 - t_y0)) (Icc 0 1)).toReal =
      fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ'_rev (1 - t_y0)) := by
    rw [toReal_eVariationOn_rev_left ⟨ht_z0.1.trans ht_y0.1, ht_y0.2⟩]
    simpa only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel] using hy0_len
  have hfirst_rev : ∀ s ∈ Ico (0 : ℝ) (1 - t_y0),
      (eVariationOn (affineSubcurve γ'_rev 0 s) (Icc 0 1)).toReal <
        fqcLambda1 c b₁ b₂ φ * frontierDist (homeoImage f D) (γ'_rev s) := fun s hs ↦ by
    have h1s_mem : 1 - s ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hs.2, ht_z0.1, ht_y0.1], by linarith only [hs.1]⟩
    rw [show s = 1 - (1 - s) by ring, toReal_eVariationOn_rev_left h1s_mem]
    simpa only [γ'_rev, affineSubcurve_one_zero, sub_sub_cancel] using
      hy0_first (1 - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have hz01 := z_01 hqX hqY hG hG' hb₁ hf hDG hD_dom hD_unif hγ'_rev hε0 hε1 hγ_rev_eq
    ⟨by linarith only [ht_z0.2], by linarith only [ht_z0.1]⟩ hmax_rev
    ⟨by linarith only [ht_y0.2], by linarith only [ht_y0.1]⟩ hlen_rev hfirst_rev
  intro t ht
  simpa only [γ_rev, affineSubcurve_one_zero, sub_sub_cancel] using
    hz01 (1 - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩

private lemma zz_02_partition {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
    {D' : Set Y} (hD'_prop : IsProperDomain D')
    {x' y' : Y} {γ' : ℝ → Y} (hγ'_in : IsRectifiableCurveIn D' γ' x' y')
    {t_a t_u : ℝ} (ht_a : t_a ∈ Icc (0 : ℝ) 1) (ht_u : t_u ∈ Icc (0 : ℝ) 1) (hau : t_a ≤ t_u)
    (hmax_u : ∀ t ∈ Icc t_a t_u, frontierDist D' (γ' t) ≤ frontierDist D' (γ' t_u)) :
    ∃ (k : ℕ) (tp : ℕ → ℝ),
      tp 0 = t_a ∧ tp (k + 1) = t_u ∧ MonotoneOn tp (Icc 0 (k + 1)) ∧
      (∀ i ≤ k + 1, tp i ∈ Icc t_a t_u) ∧
      (∀ i ≤ k, frontierDist D' (γ' (tp i)) = (2 : ℝ) ^ i * frontierDist D' (γ' t_a)) ∧
      (∀ i ≤ k, ∀ t ∈ Icc (tp i) (tp (i + 1)),
        frontierDist D' (γ' t) ≤ 2 * frontierDist D' (γ' (tp i))) := by
  have hδ_a_pos := frontierDist_pos_of_isProperDomain hD'_prop (hγ'_in.mapsTo ht_a)
  set δa := frontierDist D' (γ' t_a); set δu := frontierDist D' (γ' t_u); set n : ℕ := ⌊δu / δa⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr ((one_le_div hδ_a_pos).mpr (hmax_u t_a ⟨le_rfl, hau⟩))
  set k : ℕ := Nat.log 2 n
  have hk_low : (2 : ℝ) ^ k * δa ≤ δu := (le_div_iff₀ hδ_a_pos).mp
    ((by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne' : (2 : ℝ) ^ k ≤ (n : ℝ)).trans
      (Nat.floor_le (div_nonneg (frontierDist_nonneg _ _) hδ_a_pos.le)))
  have hk_high : δu < (2 : ℝ) ^ (k + 1) * δa := (div_lt_iff₀ hδ_a_pos).mp
    ((Nat.lt_floor_add_one (δu / δa)).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n))
  let S : ℕ → Set ℝ := fun i ↦ {t ∈ Icc t_a t_u | (2 : ℝ) ^ i * δa ≤ frontierDist D' (γ' t)}
  let tp : ℕ → ℝ := fun i ↦ if i = 0 then t_a else if i ≤ k then sInf (S i) else t_u
  have htp_0 : tp 0 = t_a := by simp [tp]
  have htp_k1 : tp (k + 1) = t_u := by simp [tp]
  have hS_bdd : ∀ i : ℕ, BddBelow (S i) := fun _ ↦ ⟨t_a, fun _ h ↦ h.1.1⟩
  have hS_ne : ∀ i : ℕ, i ≤ k → (S i).Nonempty := fun i hik ↦ ⟨t_u, ⟨hau, le_rfl⟩,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hik)
      hδ_a_pos.le).trans hk_low⟩
  have htp_hit : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      tp i ∈ Icc t_a t_u ∧ frontierDist D' (γ' (tp i)) = (2 : ℝ) ^ i * δa ∧
        ∀ t ∈ Ico t_a (tp i), frontierDist D' (γ' t) < (2 : ℝ) ^ i * δa := fun i hi hik ↦ by
    have htp_eq : tp i = sInf (S i) := by dsimp [tp]; simp only [Nat.ne_of_gt hi, ↓reduceIte, hik]
    have hcont : ContinuousOn (fun t ↦ frontierDist D' (γ' t) - (2 : ℝ) ^ i * δa) (Icc t_a t_u) :=
      ((continuous_frontierDist D').continuousOn.comp
        (hγ'_in.1.continuousOn.mono (Icc_subset_Icc ht_a.1 ht_u.2))
        fun _ _ ↦ mem_univ _).sub continuousOn_const
    have h2i_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
    have hge_u : 0 ≤ frontierDist D' (γ' t_u) - (2 : ℝ) ^ i * δa := by
      have h2pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hik
      linarith only [(mul_le_mul_of_nonneg_right h2pow hδ_a_pos.le).trans hk_low]
    obtain ⟨t₁, ht₁_mem, _, _, ht₁_eq, ht₁_lt, _⟩ := exists_first_hitting_zero hcont
      (by nlinarith only [h2i_ge2, hδ_a_pos] : frontierDist D' (γ' t_a) - (2 : ℝ) ^ i * δa < 0)
      ⟨hau, le_rfl⟩ hge_u
    have hsInf_eq : sInf (S i) = t₁ := le_antisymm
      (csInf_le (hS_bdd i) ⟨ht₁_mem, by linarith only [ht₁_eq]⟩)
      (le_csInf (hS_ne i hik) fun t ht ↦ by
        by_contra! hlt_t; linarith only [ht₁_lt t ⟨ht.1.1, hlt_t⟩, ht.2])
    rw [htp_eq, hsInf_eq]
    exact ⟨ht₁_mem, by linarith only [ht₁_eq], fun t ht ↦ by linarith only [ht₁_lt t ht]⟩
  have htp_mem : ∀ i ≤ k + 1, tp i ∈ Icc t_a t_u := fun i hik ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [htp_0]; exact ⟨le_rfl, hau⟩
    · rcases hik.eq_or_lt with rfl | hik_lt
      · rw [htp_k1]; exact ⟨hau, le_rfl⟩
      · exact (htp_hit i hi (Nat.lt_succ_iff.mp hik_lt)).1
  have htp_step_le : ∀ i ≤ k, tp i ≤ tp (i + 1) := fun i hik ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [htp_0]; exact (htp_mem 1 (Nat.add_le_add_right hik 1)).1
    · rcases hik.eq_or_lt with hik_eq | hik_lt
      · rw [hik_eq, htp_k1]; exact (htp_mem k (Nat.le_succ k)).2
      · have h1 : tp i = sInf (S i) := by dsimp [tp]; simp only [Nat.ne_of_gt hi, ↓reduceIte, hik]
        have h2 : tp (i + 1) = sInf (S (i + 1)) := by
          dsimp [tp]; simp only [↓reduceIte, show i + 1 ≤ k from hik_lt]
        rw [h1, h2]
        refine csInf_le_csInf (hS_bdd i) (hS_ne (i + 1) hik_lt) fun t ht ↦ ⟨ht.1, ?_⟩
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (Nat.le_succ i)) hδ_a_pos.le).trans ht.2
  have htp_mono : MonotoneOn tp (Icc 0 (k + 1)) := fun i hi j hj hij ↦ by
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (ih ⟨Nat.zero_le j, (Nat.le_succ j).trans hj.2⟩
          (Nat.lt_succ_iff.mp hlt)).trans (htp_step_le j (Nat.lt_succ_iff.mp hj.2))
  have htp_val : ∀ i ≤ k, frontierDist D' (γ' (tp i)) = (2 : ℝ) ^ i * δa := fun i hik ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [htp_0, pow_zero, one_mul]
    · exact (htp_hit i hi hik).2.1
  refine ⟨k, tp, htp_0, htp_k1, htp_mono, htp_mem, htp_val, fun i hik t ht ↦ ?_⟩
  rw [htp_val i hik]
  rcases hik.eq_or_lt with hik_eq | hik_lt
  · have h1 := hmax_u t ⟨(htp_mem i (Nat.le_succ_of_le hik)).1.trans ht.1,
      ht.2.trans (htp_mem (i + 1) (Nat.add_le_add_right hik 1)).2⟩
    rw [pow_succ'] at hk_high; rw [hik_eq]; linarith only [h1, hk_high]
  · have hhit := htp_hit (i + 1) (Nat.succ_pos i) hik_lt
    rcases ht.2.eq_or_lt with rfl | hlt_t
    · rw [hhit.2.1, pow_succ']; linarith only
    · have hlt := hhit.2.2 t ⟨(htp_mem i (Nat.le_succ_of_le hik)).1.trans ht.1, hlt_t⟩
      rw [pow_succ'] at hlt; linarith only [hlt]

private lemma zz_02_part1_arith {c b₁ b₂ C M lam2 u : ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hC : 0 ≤ C) (hM : 1 ≤ M) (hlam2 : 128 ≤ lam2)
    (h128 : 128 * c * b₁ ^ 2 * b₂ ^ 2 * (C + 1) * M ^ 2 ≤ lam2) (hu_gt : lam2 ^ 4 < u)
    (hbound : u / 2 ≤ 16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 * Real.log (1 + u) +
      4 * b₂ ^ 2 * C * M * lam2 + C + 1) : False := by
  have hu_pos : 0 < u := lt_trans (by positivity) hu_gt
  have hlam2_pos : 0 < lam2 := by linarith only [hlam2]
  have h16_le : 16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 ≤ lam2 / 8 := by
    have hC1 : 16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 ≤ 16 * c * b₁ ^ 2 * b₂ ^ 2 * (C + 1) * M ^ 2 :=
      by nlinarith only [show 0 ≤ c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 by positivity, hC]
    linarith only [hC1, h128]
  have hsqrt_gt : lam2 ^ 2 < Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ lam2 ^ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [hu_gt])
  have hlog_term : 16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 * Real.log (1 + u) < u / 4 := by
    have h1 := mul_le_mul (by linarith only [mul_le_mul_of_nonneg_right h16_le hlam2_pos.le] :
        16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 ≤ lam2 ^ 2 / 8)
      (fqc_log_one_add_le_two_sqrt hu_pos.le) (Real.log_nonneg (by linarith only [hu_pos]))
      (by positivity)
    have h2 : (lam2 ^ 2 / 8) * (2 * Real.sqrt u) < (Real.sqrt u / 8) * (2 * Real.sqrt u) :=
      mul_lt_mul_of_pos_right (by linarith only [hsqrt_gt]) (by positivity)
    have h3 : (Real.sqrt u / 8) * (2 * Real.sqrt u) = u / 4 := by
      calc (Real.sqrt u / 8) * (2 * Real.sqrt u) = (Real.sqrt u * Real.sqrt u) / 4 := by ring
        _ = u / 4 := by rw [Real.mul_self_sqrt hu_pos.le]
    linarith only [h1, h2, h3]
  have hsub1 : 4 * b₂ ^ 2 * (C + 1) * M ≤ lam2 / 32 := by
    have hsub : 1 ≤ c * b₁ ^ 2 * M :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb₁)) hM
    have h1 : 4 * b₂ ^ 2 * (C + 1) * M ≤ 4 * c * b₁ ^ 2 * b₂ ^ 2 * (C + 1) * M ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 4 * b₂ ^ 2 * (C + 1) * M)]
    linarith only [h1, h128]
  have hsub2 : 4 * b₂ ^ 2 * C * M ≤ lam2 / 32 := by
    nlinarith only [hsub1, show 0 ≤ 4 * b₂ ^ 2 * M by positivity]
  have hC1_le : C + 1 ≤ lam2 / 128 := by
    have hcbM : 1 ≤ c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb₁))
        (one_le_pow₀ hb₂)) (one_le_pow₀ hM)
    have h1 : C + 1 ≤ c * b₁ ^ 2 * b₂ ^ 2 * (C + 1) * M ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hcbM (by linarith only [hC] : 0 ≤ C + 1)]
    linarith only [h1, h128]
  have hlam2_4 : 4 * b₂ ^ 2 * C * M * lam2 + C + 1 ≤ lam2 ^ 2 / 32 + lam2 / 128 := by
    linarith only [mul_le_mul_of_nonneg_right hsub2 hlam2_pos.le, hC1_le]
  have h4 : 128 ^ 2 * lam2 ^ 2 ≤ lam2 ^ 4 :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [hlam2] : (128 : ℝ) ^ 2 ≤ lam2 ^ 2)
      (sq_nonneg _)).trans_eq (by ring)
  have hterm2 : 4 * b₂ ^ 2 * C * M * lam2 + C + 1 < u / 4 := by
    nlinarith only [hlam2_4, h4, hlam2, hu_gt]
  linarith only [hbound, hlog_term, hterm2]

private lemma zz_02_part2_arith {c b₁ b₂ C M lam2 : ℝ} (hc : 1 ≤ c) (hb₁ : 1 ≤ b₁)
    (hb₂ : 1 ≤ b₂) (hC : 0 ≤ C) (hM : 1 ≤ M) (hlam2 : 128 ≤ lam2) :
    16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 * Real.log (1 + lam2 ^ 4) +
      4 * b₂ ^ 2 * C * M * lam2 + C + 1 <
    (32 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2) * Real.log (1 + lam2 ^ 4) := by
  have hlam2_pos : 0 < lam2 := by linarith only [hlam2]
  have h4 : (2 : ℝ) ≤ lam2 ^ 4 :=
    (by norm_num : (2 : ℝ) ≤ 128 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hlam2 4)
  have hlog_gt1 : 1 < Real.log (1 + lam2 ^ 4) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr
      (fqcExp_one_lt_three.trans_le (by linarith only [h4]))
  have hcbM : 1 ≤ c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb₁))
      (one_le_pow₀ hb₂)) (one_le_pow₀ hM)
  have h1 : 16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 * Real.log (1 + lam2 ^ 4) ≤
      16 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 * Real.log (1 + lam2 ^ 4) := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2)
      (by linarith only [hlog_gt1] : 0 ≤ Real.log (1 + lam2 ^ 4)), hC]
  have hsub : 1 ≤ c * b₁ ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hb₁)) hM
  have h2 : 4 * b₂ ^ 2 * C * M * lam2 ≤ 4 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsub
      (by positivity : 0 ≤ 4 * b₂ ^ 2 * (C + 1) * M * lam2),
      show 0 ≤ 4 * b₂ ^ 2 * M * lam2 by positivity]
  have h3' : C + 1 ≤ c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hcbM
      (by linarith only [hlam2])) (by linarith only [hC] : 0 ≤ C + 1)]
  have h4' : 4 * b₂ ^ 2 * C * M * lam2 + C + 1 <
      16 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 * Real.log (1 + lam2 ^ 4) := by
    nlinarith only [h2, h3', hlog_gt1,
      show 0 < c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 by positivity]
  linarith only [h1, h4']

/-- Claim `\label{zz-02}` (`main.tex:1252-1289`): dyadic frontier-distance partition of
`γ'[t_a, t_u]` whenever `t_u` maximizes `δ_{D'}` on `[t_a, t_u]` and `δ_G ≤ λ₂ δ_D` along
`γ[t_a, t_u]`. -/
theorem zz_02 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {c b₁ b₂ ε : ℝ} {φ : ℝ → ℝ}
    (hqX : IsQuasiconvexSpace X c) (hqY : IsQuasiconvexSpace Y c)
    {G : Set X} {G' : Set Y} (hG : IsProperDomain G) (hG' : IsProperDomain G')
    (hunifG' : IsFrontierUniformDomain G' b₁) {f : G ≃ₜ G'} (hf : IsFreelyQuasiconformal φ f)
    {D : Set X} (hDG : D ⊆ G) (hD_dom : IsDomain D) (hD_unif : IsFrontierUniformDomain D b₂)
    {x' y' : Y} {γ' : ℝ → Y} (hγ' : IsShortCurve (homeoImage f D) ε γ' x' y') (hε1 : ε ≤ 1)
    {γ : ℝ → X} (hγ_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = (f.symm ⟨γ' t, homeoImage_subset f D (hγ'.2.1.mapsTo ht)⟩ : X))
    {t_a t_u : ℝ} (ht_a : t_a ∈ Icc (0 : ℝ) 1) (ht_u : t_u ∈ Icc (0 : ℝ) 1) (hau : t_a ≤ t_u)
    (hmax_u : ∀ t ∈ Icc t_a t_u,
      frontierDist (homeoImage f D) (γ' t) ≤ frontierDist (homeoImage f D) (γ' t_u))
    (hmid : ∀ t ∈ Icc t_a t_u,
      frontierDist G (γ t) ≤ fqcLambda2 c b₁ b₂ φ * frontierDist D (γ t)) :
    ∃ (k : ℕ) (tp : ℕ → ℝ),
      tp 0 = t_a ∧ tp (k + 1) = t_u ∧ MonotoneOn tp (Icc 0 (k + 1)) ∧
      (∀ i ≤ k, frontierDist (homeoImage f D) (γ' (tp i)) =
        (2 : ℝ) ^ i * frontierDist (homeoImage f D) (γ' t_a)) ∧
      (∀ i ≤ k, (eVariationOn (affineSubcurve γ' (tp i) (tp (i + 1))) (Icc 0 1)).toReal ≤
        fqcLambda2 c b₁ b₂ φ ^ 4 * frontierDist (homeoImage f D) (γ' (tp i))) ∧
      (∀ i ≤ k, ∀ t ∈ Icc (tp i) (tp (i + 1)),
        frontierDist (homeoImage f D) (γ' (tp i)) <
          (1 + fqcLambda2 c b₁ b₂ φ ^ 4) ^
            (32 * c * (fqcC φ + 1) * b₁ ^ 2 * b₂ ^ 2 * fqcM φ ^ 2 * fqcLambda2 c b₁ b₂ φ) *
            frontierDist (homeoImage f D) (γ' t)) := by
  have : Nonempty X := ⟨(hG.nonempty).some⟩; have : ConnectedSpace X := hqX.connectedSpace
  have : Nonempty Y := ⟨x'⟩; have : ConnectedSpace Y := hqY.connectedSpace
  have hc : 1 ≤ c := (isQuasiconvexSpace_iff.mp hqX).1
  have hb₁ : 1 ≤ b₁ := hunifG'.1; have hb₂ : 1 ≤ b₂ := hD_unif.1
  have hD_prop := isProperDomain_of_subset hG hDG hD_dom
  have hD'_prop := isProperDomain_homeoImage f hG' hDG hD_dom
  set D' := homeoImage f D; set M := fqcM φ; set C := fqcC φ; set lam2 := fqcLambda2 c b₁ b₂ φ
  have hC := fqcC_nonneg hf.1; have hM := one_le_fqcM φ
  have hlam2 := one_two_eight_le_fqcLambda2 hc hb₁ hb₂ hf.1
  have hlam2_pos : 0 < lam2 := by linarith only [hlam2]
  have hfcqh := (isCoarselyQH_restrictHomeo hqX hqY hG hG' hf hDG hD_dom).1
  obtain ⟨k, tp, htp_0, htp_k1, htp_mono, htp_mem, htp_val, htp_upper⟩ :=
    zz_02_partition hD'_prop hγ'.2.1 ht_a ht_u hau hmax_u
  have htp_01 : ∀ i ≤ k + 1, tp i ∈ Icc (0 : ℝ) 1 := fun i hik ↦
    ⟨ht_a.1.trans (htp_mem i hik).1, (htp_mem i hik).2.trans ht_u.2⟩
  have hqh : ∀ i ≤ k,
      (qhLength D' (affineSubcurve γ' (tp i) (tp (i + 1)))).toReal ≤
        16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2 *
          Real.log (1 + (eVariationOn (affineSubcurve γ' (tp i) (tp (i + 1))) (Icc 0 1)).toReal /
            frontierDist D' (γ' (tp i))) +
        4 * b₂ ^ 2 * C * M * lam2 + C + 1 := fun i hik ↦ by
    set a := tp i; set b := tp (i + 1)
    have ha_mem := htp_mem i (Nat.le_succ_of_le hik)
    have hb_mem := htp_mem (i + 1) (Nat.add_le_add_right hik 1)
    have ha01 := htp_01 i (Nat.le_succ_of_le hik); have hb01 := htp_01 (i + 1) (by omega)
    have hab := htp_mono (a := i) ⟨Nat.zero_le _, by omega⟩ (b := i + 1)
      ⟨Nat.zero_le _, by omega⟩ (Nat.le_succ i)
    have hδD'_ab : frontierDist D' (γ' a) ≤ frontierDist D' (γ' b) := by
      rcases hik.eq_or_lt with hik_eq | hik_lt
      · change frontierDist D' (γ' (tp i)) ≤ frontierDist D' (γ' (tp (i + 1)))
        rw [hik_eq, htp_k1]; exact hmax_u (tp k) (hik_eq ▸ ha_mem)
      · change frontierDist D' (γ' (tp i)) ≤ frontierDist D' (γ' (tp (i + 1)))
        rw [htp_val i hik, htp_val (i + 1) hik_lt, pow_succ']
        have hpos := frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ht_a)
        linarith only [show 0 ≤ (2 : ℝ) ^ i * frontierDist D' (γ' t_a) by positivity]
    have hsub := hγ'.subcurve hqY hD'_prop ha01 hb01 hab
    have hlen_real : (qhLength D' (affineSubcurve γ' a b)).toReal ≤ qhDist D' (γ' a) (γ' b) + 1 :=
      (ENNReal.toReal_le_of_le_ofReal (add_nonneg (qhDist_nonneg D' _ _) hγ'.1) hsub.2.2).trans
        (by linarith only [hε1])
    set va := γ a; set vb := γ b
    have hva_D : va ∈ D := by
      simpa only [← hγ_eq a ha01] using symm_mem_of_mem_homeoImage f ⟨γ' a, hγ'.2.1.mapsTo ha01⟩
    have hvb_D : vb ∈ D := by
      simpa only [← hγ_eq b hb01] using symm_mem_of_mem_homeoImage f ⟨γ' b, hγ'.2.1.mapsTo hb01⟩
    have hva_G := hDG hva_D; have hvb_G := hDG hvb_D
    have hv'a_D' := hγ'.2.1.mapsTo ha01; have hv'b_D' := hγ'.2.1.mapsTo hb01
    have hv'a_G' := homeoImage_subset f D hv'a_D'; have hv'b_G' := homeoImage_subset f D hv'b_D'
    have hcqh_D : qhDist D' (γ' a) (γ' b) ≤ M * qhDist D va vb + C := by
      have h1 := (hfcqh.2.2 ⟨va, hva_D⟩ ⟨vb, hvb_D⟩).2
      rwa [restrictHomeo_coe_apply, restrictHomeo_coe_apply,
        homeo_coe_eq_of_symm f hva_G hv'a_G' (hγ_eq a ha01),
        homeo_coe_eq_of_symm f hvb_G hv'b_G' (hγ_eq b hb01)] at h1
    have hδD_pos := lt_min (frontierDist_pos_of_isProperDomain hD_prop hva_D)
      (frontierDist_pos_of_isProperDomain hD_prop hvb_D)
    have hδG_pos := lt_min (frontierDist_pos_of_isProperDomain hG hva_G)
      (frontierDist_pos_of_isProperDomain hG hvb_G)
    have hratio_G : dist va vb / min (frontierDist D va) (frontierDist D vb) ≤
        lam2 * (dist va vb / min (frontierDist G va) (frontierDist G vb)) := by
      have hmin_G_D := (min_le_min (hmid a ha_mem) (hmid b hb_mem)).trans_eq
        (mul_min_of_nonneg _ _ hlam2_pos.le).symm
      have h1 := mul_le_mul_of_nonneg_left hmin_G_D
        (div_nonneg (dist_nonneg (x := va) (y := vb)) hδG_pos.le)
      rw [div_mul_cancel₀ _ hδG_pos.ne'] at h1
      exact (div_le_iff₀ hδD_pos).mpr (h1.trans_eq (by ring))
    have hlog_G : Real.log (1 + dist va vb / min (frontierDist D va) (frontierDist D vb)) ≤
        lam2 * qhDist G va vb :=
      ((Real.log_le_log (by positivity) (add_le_add_right hratio_G 1)).trans
        (log_one_add_mul_le (by linarith only [hlam2] : 1 ≤ lam2)
          (div_nonneg (dist_nonneg (x := va) (y := vb)) hδG_pos.le))).trans
        (mul_le_mul_of_nonneg_left (log_one_add_dist_div_le_qhDist hG
          (qhEDist_ne_top_of_isQuasiconvexSpace hqX hG hva_G hvb_G)) hlam2_pos.le)
    have hcqh_G : qhDist G va vb ≤ M * qhDist G' (γ' a) (γ' b) + C := by
      simpa only [← hγ_eq a ha01, ← hγ_eq b hb01] using
        qhDist_symm_le_of_fqc hqX hqY hG hG' hf ⟨γ' a, hv'a_G'⟩ ⟨γ' b, hv'b_G'⟩
    have hδD'_le_cG' : frontierDist D' (γ' a) ≤
        c * min (frontierDist G' (γ' a)) (frontierDist G' (γ' b)) := by
      have hmin_c := (min_le_min
        (frontierDist_le_mul_of_subset hqY hG' hD'_prop.isDomain (homeoImage_subset f D) hv'a_D')
        (frontierDist_le_mul_of_subset hqY hG' hD'_prop.isDomain
          (homeoImage_subset f D) hv'b_D')).trans_eq
        (mul_min_of_nonneg _ _ (by linarith only [hc] : 0 ≤ c)).symm
      rwa [min_eq_left hδD'_ab] at hmin_c
    have hδG'_min_pos := lt_min (frontierDist_pos_of_isProperDomain hG' hv'a_G')
      (frontierDist_pos_of_isProperDomain hG' hv'b_G')
    have hδD'_a_pos := frontierDist_pos_of_isProperDomain hD'_prop hv'a_D'
    set L := (eVariationOn (affineSubcurve γ' a b) (Icc 0 1)).toReal
    have hratio_G' : dist (γ' a) (γ' b) / min (frontierDist G' (γ' a)) (frontierDist G' (γ' b)) ≤
        c * (L / frontierDist D' (γ' a)) := by
      calc _ ≤ L / min (frontierDist G' (γ' a)) (frontierDist G' (γ' b)) :=
            div_le_div_of_nonneg_right (dist_le_toReal_eVariationOn_affineSubcurve
              hγ'.2.1.toIsRectifiableCurve ha01 hb01) hδG'_min_pos.le
        _ ≤ L / (frontierDist D' (γ' a) / c) := div_le_div_of_nonneg_left ENNReal.toReal_nonneg
            (div_pos hδD'_a_pos (by linarith only [hc]))
            ((div_le_iff₀ (by linarith only [hc] : 0 < c)).mpr (by linarith only [hδD'_le_cG']))
        _ = c * (L / frontierDist D' (γ' a)) := by
            rw [div_div_eq_mul_div, mul_comm L c, mul_div_assoc]
    have hlog_G' := (Real.log_le_log (by positivity) (add_le_add_right hratio_G' 1)).trans
      (log_one_add_mul_le hc (div_nonneg ENNReal.toReal_nonneg hδD'_a_pos.le))
    have hk_G' := (BHK_lem hG' hunifG' hv'a_G' hv'b_G').trans
      (mul_le_mul_of_nonneg_left hlog_G' (by positivity : 0 ≤ 4 * b₁ ^ 2))
    have hk_G : qhDist G va vb ≤
        4 * c * b₁ ^ 2 * M * Real.log (1 + L / frontierDist D' (γ' a)) + C := by
      linarith only [hcqh_G, mul_le_mul_of_nonneg_left hk_G' (by linarith only [hM] : 0 ≤ M)]
    have hk_D : qhDist D va vb ≤
        16 * c * b₁ ^ 2 * b₂ ^ 2 * M * lam2 * Real.log (1 + L / frontierDist D' (γ' a)) +
          4 * b₂ ^ 2 * C * lam2 := by
      linarith only [BHK_lem hD_prop hD_unif hva_D hvb_D, mul_le_mul_of_nonneg_left
        (hlog_G.trans (mul_le_mul_of_nonneg_left hk_G hlam2_pos.le))
        (by positivity : 0 ≤ 4 * b₂ ^ 2)]
    linarith only [hlen_real, hcqh_D,
      mul_le_mul_of_nonneg_left hk_D (by linarith only [hM] : 0 ≤ M)]
  have hpart1 : ∀ i ≤ k, (eVariationOn (affineSubcurve γ' (tp i) (tp (i + 1))) (Icc 0 1)).toReal ≤
      lam2 ^ 4 * frontierDist D' (γ' (tp i)) := fun i hik ↦ by
    by_contra! hgt
    have ha01 := htp_01 i (Nat.le_succ_of_le hik); have hb01 := htp_01 (i + 1) (by omega)
    have hab := htp_mono (a := i) ⟨Nat.zero_le _, by omega⟩ (b := i + 1)
      ⟨Nat.zero_le _, by omega⟩ (Nat.le_succ i)
    have hδ_pos := frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ha01)
    set L := (eVariationOn (affineSubcurve γ' (tp i) (tp (i + 1))) (Icc 0 1)).toReal
    have hlow := qhLength_affineSubcurve_ge_div_two_mul hD'_prop hγ'.2.1 ha01 hb01 hab hδ_pos
      (htp_upper i hik)
    exact zz_02_part1_arith hc hb₁ hb₂ hC hM hlam2 (one_two_eight_mul_le_fqcLambda2 c b₁ b₂ φ)
      ((lt_div_iff₀ hδ_pos).mpr hgt) ((by ring : (L / frontierDist D' (γ' (tp i))) / 2 =
        L / (2 * frontierDist D' (γ' (tp i)))).symm ▸ hlow |>.trans (hqh i hik))
  refine ⟨k, tp, htp_0, htp_k1, htp_mono, htp_val, hpart1, fun i hik t ht ↦ ?_⟩
  have ha01 := htp_01 i (Nat.le_succ_of_le hik); have hb01 := htp_01 (i + 1) (by omega)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha01.1.trans ht.1, ht.2.trans hb01.2⟩
  have hδi_pos := frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ha01)
  have hδt_pos := frontierDist_pos_of_isProperDomain hD'_prop (hγ'.2.1.mapsTo ht01)
  have hlog_dist : Real.log (frontierDist D' (γ' (tp i)) / frontierDist D' (γ' t)) ≤
      qhDist D' (γ' (tp i)) (γ' t) := by
    rw [Real.log_div hδi_pos.ne' hδt_pos.ne']
    exact (le_abs_self _).trans (abs_log_frontierDist_sub_le_qhDist hD'_prop
      (qhEDist_ne_top_of_isQuasiconvexSpace hqY hD'_prop (hγ'.2.1.mapsTo ha01)
        (hγ'.2.1.mapsTo ht01)))
  have hk_le_len : qhDist D' (γ' (tp i)) (γ' t) ≤
      (qhLength D' (affineSubcurve γ' (tp i) (tp (i + 1)))).toReal := by
    have hadd := qhLength_affineSubcurve_add D' hγ'.2.1.toIsRectifiableCurve ha01 ht01 hb01
      ht.1 ht.2
    have hmono : qhLength D' (affineSubcurve γ' (tp i) t) ≤
        qhLength D' (affineSubcurve γ' (tp i) (tp (i + 1))) := by rw [hadd]; exact le_self_add
    exact (qhDist_le_qhLength_subcurve hD'_prop hγ'.2.1 ha01 ht01).trans
      (ENNReal.toReal_mono (qhLength_ne_top hD'_prop (hγ'.2.1.subcurve ha01 hb01)) hmono)
  have hlog_L : Real.log (1 + (eVariationOn (affineSubcurve γ' (tp i) (tp (i + 1)))
      (Icc 0 1)).toReal / frontierDist D' (γ' (tp i))) ≤ Real.log (1 + lam2 ^ 4) :=
    Real.log_le_log (by positivity) (add_le_add_right ((div_le_iff₀ hδi_pos).mpr (hpart1 i hik)) 1)
  have hlog_strict : Real.log (frontierDist D' (γ' (tp i)) / frontierDist D' (γ' t)) <
      (32 * c * (C + 1) * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2) * Real.log (1 + lam2 ^ 4) := by
    linarith only [hlog_dist, hk_le_len, hqh i hik, mul_le_mul_of_nonneg_left hlog_L
      (by positivity : 0 ≤ 16 * c * b₁ ^ 2 * b₂ ^ 2 * M ^ 2 * lam2),
      zz_02_part2_arith hc hb₁ hb₂ hC hM hlam2]
  have hexp_lt := Real.exp_lt_exp.mpr hlog_strict
  rw [Real.exp_log (div_pos hδi_pos hδt_pos), mul_comm _ (Real.log _),
    ← Real.rpow_def_of_pos (by positivity : 0 < 1 + lam2 ^ 4)] at hexp_lt
  exact ((div_lt_iff₀ hδt_pos).mp hexp_lt).trans_eq (by ring)

end CigarCondition

end Papers.arxiv_1501_07375
