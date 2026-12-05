module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ting-ting Feng, Gang Wu, and Yimin Wei,
"Inexact Shift-and-Invert Arnoldi for Toeplitz Matrix Exponential", arXiv:1503.04886 (v1),
https://arxiv.org/abs/1503.04886. Original paper copyright (c) 2015 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1503_04886.Defs
public import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Stability Analysis of the Gohberg--Semencul Formula and GSF Condition Number

Formalization of Section 3.1 (together with the Gohberg--Semencul inverse formula from Section 2)
of Feng, Wu, and Wei (`arXiv:1503.04886v1`):

1. **Exact Gohberg--Semencul reconstruction of Toeplitz inverses**: for any invertible real
   `n × n` Toeplitz matrix `T` (`n ≥ 1`) with boundary solves `T x = e₀`, `T y = e_{n-1}` and
   `x 0 ≠ 0`, `T⁻¹ = gsfInv x y` (`Papers.arxiv_1503_04886.toeplitz_inv_eq_gsfInv`).
2. **1-norm Gohberg--Semencul perturbation bounds**: dimension-independent absolute
   (`‖T⁻¹ - T̃⁻¹‖₁`) and relative (`‖T⁻¹ - T̃⁻¹‖₁ / ‖T⁻¹‖₁`) error bounds in terms of `|2 / x 0|`,
   `ε`, `ε̃`, and `min {‖x‖₁, ‖y‖₁}`, plus the relative bound via the 1-norm GSF condition number
   `gsfCondNumber T x y`.
3. **Classical and effective 1-norm condition-number identities**: `1 ≤ ‖T‖₁ ‖x‖₁`,
   `1 ≤ ‖T‖₁ ‖y‖₁`, `‖x‖₁ ≤ ‖T⁻¹‖₁`, `‖y‖₁ ≤ ‖T⁻¹‖₁`, and the exact factorization
   `l1CondNumber T = effCondNumberI T y * effCondNumberII T y`.
4. **∞-norm and spectral 2-norm Gohberg--Semencul perturbation bounds**: dimension-independent
   `‖T⁻¹ - T̃⁻¹‖∞` and `‖T⁻¹ - T̃⁻¹‖₂` bounds, plus the `O(√n)` relative 2-norm bound
   `‖T⁻¹ - T̃⁻¹‖₂ / ‖T⁻¹‖₂ ≤ |2 √n / x 0| [ε + (ε + (1 + ε) ε̃)(1 + ε)] min {‖x‖₁, ‖y‖₁}`.

## Main declarations

- `Papers.arxiv_1503_04886.toeplitz_inv_eq_gsfInv`.
- `Papers.arxiv_1503_04886.l1Norm_le_maxColL1Norm_inv_of_mulVec_single`,
  `Papers.arxiv_1503_04886.one_le_maxColL1Norm_mul_l1Norm_of_mulVec_single`,
  `Papers.arxiv_1503_04886.l1Norm_pos_of_head_ne_zero`,
  `Papers.arxiv_1503_04886.l1Norm_pos_of_mulVec_single`,
  `Papers.arxiv_1503_04886.nonneg_of_l1Norm_div_le`.
- `Papers.arxiv_1503_04886.maxColL1Norm_inv_sub_gsfInv_le`,
  `Papers.arxiv_1503_04886.maxColL1Norm_inv_sub_gsfInv_div_le`,
  `Papers.arxiv_1503_04886.gsf_stability_l1`.
- `Papers.arxiv_1503_04886.maxColL1Norm_inv_sub_gsfInv_div_le_gsfCondNumber`,
  `Papers.arxiv_1503_04886.l1CondNumber_eq_effCondNumberI_mul_effCondNumberII`.
- `Papers.arxiv_1503_04886.maxRowL1Norm_inv_sub_gsfInv_le`,
  `Papers.arxiv_1503_04886.l2_opNorm_inv_sub_gsfInv_le`,
  `Papers.arxiv_1503_04886.l2_opNorm_inv_sub_gsfInv_div_le`,
  `Papers.arxiv_1503_04886.gsf_stability_l2`.

## Source correspondence

Corresponds to `arXiv:1503.04886v1`, Sections 2 & 3.1:
- Eqs. (2.3)–(2.4): `toeplitz_inv_eq_gsfInv`.
- Theorem 3.1 / Eqs. (3.2)–(3.4):
  `maxColL1Norm_inv_sub_gsfInv_le`, `maxColL1Norm_inv_sub_gsfInv_div_le`, `gsf_stability_l1`.
- Corollary 3.1 / Eq. (3.12): `maxColL1Norm_inv_sub_gsfInv_div_le_gsfCondNumber`.
- Definition 3.1 / Eqs. (3.13)–(3.14):
  `effCondNumberI_ge_one`, `l1CondNumber_eq_effCondNumberI_mul_effCondNumberII`.
- Theorem 3.2 / Eqs. (3.15)–(3.16) and Eq. (3.18):
  `maxRowL1Norm_inv_sub_gsfInv_le`, `l2_opNorm_inv_sub_gsfInv_le`,
  `l2_opNorm_inv_sub_gsfInv_div_le`, `gsf_stability_l2`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_1503_04886

/-! ### 1. Exact GSF Reconstruction and Boundary-Vector Norm Estimates -/

section BoundaryNorms

private lemma l1Norm_eq_sum_norm {n : ℕ} (v : Fin n → ℝ) : l1Norm v = ∑ i : Fin n, ‖v i‖ := by
  rw [l1Norm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ (Real.norm_eq_abs _).symm

private lemma l1Norm_single_one {n : ℕ} (k : Fin n) : l1Norm (Pi.single k (1 : ℝ)) = 1 := by
  rw [l1Norm_def, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [Pi.single_eq_of_ne hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Exact Gohberg--Semencul reconstruction of the inverse of an invertible `n × n` real Toeplitz
matrix `T` (`n ≥ 1`) from boundary linear systems `T *ᵥ x = e₀` and `T *ᵥ y = e_{n-1}` when
`x 0 ≠ 0`. -/
theorem toeplitz_inv_eq_gsfInv {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1) (hx0 : x 0 ≠ 0) :
    T⁻¹ = gsfInv x y :=
  hT.inv_eq_gsfInv hU hx hy hx0

/-- If `T` is invertible and `T *ᵥ v = e_k`, then `l1Norm v ≤ maxColL1Norm T⁻¹`. -/
theorem l1Norm_le_maxColL1Norm_inv_of_mulVec_single {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUnit T) {v : Fin n → ℝ} {k : Fin n} (hv : T *ᵥ v = Pi.single k 1) :
    l1Norm v ≤ maxColL1Norm T⁻¹ := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  let e : Fin n → ℝ := Pi.single k 1
  have hv_eq : v = T⁻¹ *ᵥ e := by
    calc v = (T⁻¹ * T) *ᵥ v := by rw [nonsing_inv_mul T hdet, one_mulVec]
      _ = T⁻¹ *ᵥ e := by rw [← mulVec_mulVec, hv]
  calc l1Norm v
      = ∑ i : Fin n, ‖(T⁻¹ *ᵥ e) i‖ := by rw [hv_eq, l1Norm_eq_sum_norm]
    _ ≤ maxColL1Norm T⁻¹ * ∑ j : Fin n, ‖e j‖ :=
        sum_norm_mulVec_le_maxColL1Norm_mul T⁻¹ e
    _ = maxColL1Norm T⁻¹ * l1Norm e := by rw [l1Norm_eq_sum_norm]
    _ = maxColL1Norm T⁻¹ := by rw [l1Norm_single_one, mul_one]

/-- If `T *ᵥ v = e_k`, then `1 ≤ maxColL1Norm T * l1Norm v` (`‖T‖₁ ‖v‖₁ ≥ ‖T v‖₁ = 1`). -/
theorem one_le_maxColL1Norm_mul_l1Norm_of_mulVec_single {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} {k : Fin n} (hv : T *ᵥ v = Pi.single k 1) :
    1 ≤ maxColL1Norm T * l1Norm v := by
  calc (1 : ℝ)
      = l1Norm (Pi.single k (1 : ℝ)) := (l1Norm_single_one k).symm
    _ = ∑ i : Fin n, ‖(T *ᵥ v) i‖ := by rw [hv, l1Norm_eq_sum_norm]
    _ ≤ maxColL1Norm T * ∑ j : Fin n, ‖v j‖ := sum_norm_mulVec_le_maxColL1Norm_mul T v
    _ = maxColL1Norm T * l1Norm v := by rw [l1Norm_eq_sum_norm]

/-- For an invertible matrix `T` on a nonempty `Fin n`, `0 < maxColL1Norm T⁻¹`. -/
theorem maxColL1Norm_inv_pos {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit T) :
    0 < maxColL1Norm T⁻¹ := by
  have h1 : 1 ≤ T.l1CondNumber := one_le_l1CondNumber hU
  rw [l1CondNumber_def] at h1
  by_contra hle
  push Not at hle
  have h0 : maxColL1Norm T⁻¹ = 0 := le_antisymm hle (maxColL1Norm_nonneg T⁻¹)
  rw [h0, mul_zero] at h1
  linarith

/-- If `x : Fin n → ℝ` (`n ≥ 1`) has `x 0 ≠ 0`, then `0 < l1Norm x`. -/
theorem l1Norm_pos_of_head_ne_zero {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx0 : x 0 ≠ 0) :
    0 < l1Norm x :=
  lt_of_lt_of_le (abs_pos.mpr hx0) (by
    rw [l1Norm_def]
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ 0))

/-- If `T *ᵥ y = e_k`, then `0 < l1Norm y`. -/
theorem l1Norm_pos_of_mulVec_single {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} {k : Fin n} (hy : T *ᵥ y = Pi.single k 1) : 0 < l1Norm y := by
  have h1 := one_le_maxColL1Norm_mul_l1Norm_of_mulVec_single hy
  by_contra hle
  push Not at hle
  have hy0 : l1Norm y = 0 := le_antisymm hle (l1Norm_nonneg y)
  rw [hy0, mul_zero] at h1
  linarith

/-- If `x 0 ≠ 0` (`n ≥ 1`) and `l1Norm (xTilde - x) / l1Norm x ≤ ε`, then `0 ≤ ε`. -/
theorem nonneg_of_l1Norm_div_le {n : ℕ} [NeZero n] {x xTilde : Fin n → ℝ} {ε : ℝ}
    (hx0 : x 0 ≠ 0) (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε) : 0 ≤ ε :=
  (div_nonneg (l1Norm_nonneg _) (l1Norm_pos_of_head_ne_zero hx0).le).trans hx_err

end BoundaryNorms

/-! ### 2. 1-Norm GSF Stability, Relative Error Corollary, and Condition-Number Factorization -/

section L1Stability

private lemma gsf_error_factor_nonneg {ε : ℝ} (hε : 0 ≤ ε) (ξ₀ ξTilde₀ : ℝ) :
    0 ≤ |2 / ξ₀| *
      (ε + (ε + (1 + ε) * (|(1 / ξ₀) - (1 / ξTilde₀)| / |1 / ξ₀|)) * (1 + ε)) := by
  have hrel : 0 ≤ |(1 / ξ₀) - (1 / ξTilde₀)| / |1 / ξ₀| := div_nonneg (abs_nonneg _) (abs_nonneg _)
  positivity

private lemma gsf_hypotheses_to_sums {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    {x y xTilde yTilde : Fin n → ℝ} (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    ((∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖) ∧
      ((∑ i : Fin n, ‖yTilde i - y i‖) ≤ ε * ∑ i : Fin n, ‖y i‖) ∧
      ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ ≤ (|(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|) * ‖(x 0)⁻¹‖ := by
  have hx_pos : 0 < l1Norm x := l1Norm_pos_of_head_ne_zero hx0
  have hy_pos : 0 < l1Norm y := l1Norm_pos_of_mulVec_single hy
  have hx_sum : (∑ i : Fin n, ‖xTilde i - x i‖) ≤ ε * ∑ i : Fin n, ‖x i‖ := by
    have hmul := (div_le_iff₀ hx_pos).mp hx_err
    simpa only [l1Norm_eq_sum_norm, Pi.sub_apply] using hmul
  have hy_sum : (∑ i : Fin n, ‖yTilde i - y i‖) ≤ ε * ∑ i : Fin n, ‖y i‖ := by
    have hmul := (div_le_iff₀ hy_pos).mp hy_err
    simpa only [l1Norm_eq_sum_norm, Pi.sub_apply] using hmul
  have hxiPos : 0 < ‖(x 0)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hx0)
  have hxiErr :
      ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ ≤ (|(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|) * ‖(x 0)⁻¹‖ := by
    have heq :
        (|(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|) * ‖(x 0)⁻¹‖ = ‖(x 0)⁻¹ - (xTilde 0)⁻¹‖ := by
      simp only [one_div]
      exact div_mul_cancel₀ _ hxiPos.ne'
    exact heq.ge
  exact ⟨hx_sum, hy_sum, hxiErr⟩

/-- **1-norm absolute Gohberg--Semencul perturbation bound**: if `T` is an invertible `n × n`
real Toeplitz matrix (`n ≥ 1`), `T x = e₀`, `T y = e_{n-1}`, `x 0 ≠ 0`, and
`‖x̃ - x‖₁ / ‖x‖₁ ≤ ε`, `‖ỹ - y‖₁ / ‖y‖₁ ≤ ε` (extending cleanly to `ε = 0` and `x̃ 0 = 0` via
`0⁻¹ = 0`), then `T⁻¹ - gsfInv x̃ ỹ` satisfies
`‖T⁻¹ - T̃⁻¹‖₁ ≤ |2 / x 0| * [ε + (ε + (1 + ε) ε̃)(1 + ε)] * ‖x‖₁ * ‖y‖₁` where
`ε̃ = |1 / x 0 - 1 / x̃ 0| / |1 / x 0|`. -/
theorem maxColL1Norm_inv_sub_gsfInv_le {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) ≤
      |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := by
  intro εTilde
  rw [toeplitz_inv_eq_gsfInv hT hU hx hy hx0]
  obtain ⟨hx_sum, hy_sum, hxiErr⟩ := gsf_hypotheses_to_sums hy hx0 hx_err hy_err
  have hmain := maxColL1Norm_gsfInv_sub_gsfInv_le hx0 hx_sum hy_sum hxiErr
  have h2x0 : |2 / x 0| = 2 * ‖(x 0)⁻¹‖ := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs]
  simpa only [h2x0, l1Norm_eq_sum_norm] using hmain

/-- **1-norm relative Gohberg--Semencul perturbation bound**: under the hypotheses of
`maxColL1Norm_inv_sub_gsfInv_le`,
`‖T⁻¹ - T̃⁻¹‖₁ / ‖T⁻¹‖₁ ≤ |2 / x 0| * [ε + (ε + (1 + ε) ε̃)(1 + ε)] * min (‖x‖₁) (‖y‖₁)`. -/
theorem maxColL1Norm_inv_sub_gsfInv_div_le {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) / maxColL1Norm T⁻¹ ≤
      |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * min (l1Norm x) (l1Norm y) := by
  intro εTilde
  have hε : 0 ≤ ε := nonneg_of_l1Norm_div_le hx0 hx_err
  have habs := maxColL1Norm_inv_sub_gsfInv_le hT hU hx hy hx0 hx_err hy_err
  have hTinv_pos : 0 < maxColL1Norm T⁻¹ := maxColL1Norm_inv_pos hU
  have hx_le : l1Norm x ≤ maxColL1Norm T⁻¹ := l1Norm_le_maxColL1Norm_inv_of_mulVec_single hU hx
  have hy_le : l1Norm y ≤ maxColL1Norm T⁻¹ := l1Norm_le_maxColL1Norm_inv_of_mulVec_single hU hy
  have hC : 0 ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) :=
    gsf_error_factor_nonneg hε (x 0) (xTilde 0)
  have hnx : 0 ≤ l1Norm x := l1Norm_nonneg x
  have hny : 0 ≤ l1Norm y := l1Norm_nonneg y
  rw [div_le_iff₀ hTinv_pos]
  rcases min_cases (l1Norm x) (l1Norm y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    calc maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde)
        ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := habs
      _ ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * maxColL1Norm T⁻¹ :=
          mul_le_mul_of_nonneg_left hy_le (mul_nonneg hC hnx)
  · rw [hmin]
    calc maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde)
        ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := habs
      _ = |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm y * l1Norm x := by ring
      _ ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm y * maxColL1Norm T⁻¹ :=
          mul_le_mul_of_nonneg_left hx_le (mul_nonneg hC hny)

/-- Combined 1-norm absolute and relative Gohberg--Semencul stability bounds. -/
theorem gsf_stability_l1 {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) ≤
        |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y ∧
      maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) / maxColL1Norm T⁻¹ ≤
        |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * min (l1Norm x) (l1Norm y) :=
  ⟨maxColL1Norm_inv_sub_gsfInv_le hT hU hx hy hx0 hx_err hy_err,
    maxColL1Norm_inv_sub_gsfInv_div_le hT hU hx hy hx0 hx_err hy_err⟩

/-- **1-norm relative Gohberg--Semencul error bound via GSF condition number**:
`‖T⁻¹ - T̃⁻¹‖₁ / ‖T⁻¹‖₁ ≤ gsfCondNumber T x y * 2 [ε + (ε + (1 + ε) ε̃)(1 + ε)]`. -/
theorem maxColL1Norm_inv_sub_gsfInv_div_le_gsfCondNumber {n : ℕ} [NeZero n]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsToeplitz) (hU : IsUnit T)
    {x y xTilde yTilde : Fin n → ℝ} (hx : T *ᵥ x = Pi.single 0 1)
    (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) / maxColL1Norm T⁻¹ ≤
      gsfCondNumber T x y * (2 * (ε + (ε + (1 + ε) * εTilde) * (1 + ε))) := by
  intro εTilde
  have hε : 0 ≤ ε := nonneg_of_l1Norm_div_le hx0 hx_err
  have hrel := maxColL1Norm_inv_sub_gsfInv_div_le hT hU hx hy hx0 hx_err hy_err
  have hTy : 1 ≤ maxColL1Norm T * l1Norm y := one_le_maxColL1Norm_mul_l1Norm_of_mulVec_single hy
  have hmin : min (l1Norm x) (l1Norm y) ≤ l1Norm x := min_le_left _ _
  have hnx : 0 ≤ l1Norm x := l1Norm_nonneg x
  have hC : 0 ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) :=
    gsf_error_factor_nonneg hε (x 0) (xTilde 0)
  have h2div : |2 / x 0| = 2 / |x 0| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfactor : 0 ≤ (2 / |x 0|) * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x := by
    rw [← h2div]; exact mul_nonneg hC hnx
  calc maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) / maxColL1Norm T⁻¹
      ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * min (l1Norm x) (l1Norm y) := hrel
    _ ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x :=
        mul_le_mul_of_nonneg_left hmin hC
    _ = 1 * ((2 / |x 0|) * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x) := by
        rw [h2div, one_mul]
    _ ≤ (maxColL1Norm T * l1Norm y) *
          ((2 / |x 0|) * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x) :=
        mul_le_mul_of_nonneg_right hTy hfactor
    _ = ((maxColL1Norm T * l1Norm y * l1Norm x) / |x 0|) *
          (2 * (ε + (ε + (1 + ε) * εTilde) * (1 + ε))) := by ring
    _ = gsfCondNumber T x y * (2 * (ε + (ε + (1 + ε) * εTilde) * (1 + ε))) := by
        rw [gsfCondNumber_eq_mul_div]

/-- When `T y = e_{n-1}`, the first effective condition number satisfies
`1 ≤ effCondNumberI T y`. -/
theorem effCondNumberI_ge_one {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1) : 1 ≤ effCondNumberI T y := by
  rw [effCondNumberI_def]
  exact one_le_maxColL1Norm_mul_l1Norm_of_mulVec_single hy

/-- Exact factorization of the classical 1-norm condition number into the product of the two
effective condition numbers: `l1CondNumber T = effCondNumberI T y * effCondNumberII T y` whenever
`T *ᵥ y = e_{n-1}`. -/
theorem l1CondNumber_eq_effCondNumberI_mul_effCondNumberII {n : ℕ} [NeZero n]
    {T : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1) :
    T.l1CondNumber = effCondNumberI T y * effCondNumberII T y := by
  have hy_ne : l1Norm y ≠ 0 := (l1Norm_pos_of_mulVec_single hy).ne'
  rw [l1CondNumber_def, effCondNumberI_def, effCondNumberII_def]
  field_simp [hy_ne]

end L1Stability

/-! ### 3. ∞-Norm and Spectral 2-Norm GSF Stability -/

section L2AndLInftyStability

/-- **∞-norm absolute Gohberg--Semencul perturbation bound**:
`‖T⁻¹ - T̃⁻¹‖∞ ≤ |2 / x 0| * [ε + (ε + (1 + ε) ε̃)(1 + ε)] * ‖x‖₁ * ‖y‖₁`. -/
theorem maxRowL1Norm_inv_sub_gsfInv_le {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    maxRowL1Norm (T⁻¹ - gsfInv xTilde yTilde) ≤
      |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := by
  intro εTilde
  rw [toeplitz_inv_eq_gsfInv hT hU hx hy hx0]
  obtain ⟨hx_sum, hy_sum, hxiErr⟩ := gsf_hypotheses_to_sums hy hx0 hx_err hy_err
  have hmain := maxRowL1Norm_gsfInv_sub_gsfInv_le hx0 hx_sum hy_sum hxiErr
  have h2x0 : |2 / x 0| = 2 * ‖(x 0)⁻¹‖ := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.norm_eq_abs]
  simpa only [h2x0, l1Norm_eq_sum_norm] using hmain

section SpectralNorm

open scoped Matrix.Norms.L2Operator

private lemma l1Norm_le_sqrt_mul_l2_opNorm_inv_of_mulVec_single {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit T) {v : Fin n → ℝ} {k : Fin n}
    (hv : T *ᵥ v = Pi.single k 1) :
    l1Norm v ≤ Real.sqrt n * ‖T⁻¹‖ := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  have hv_eq : v = T⁻¹ *ᵥ Pi.single k 1 := by
    calc v = (T⁻¹ * T) *ᵥ v := by rw [nonsing_inv_mul T hdet, one_mulVec]
      _ = T⁻¹ *ᵥ Pi.single k 1 := by rw [← mulVec_mulVec, hv]
  let vLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
  have hvLp_eq : vLp = T⁻¹.toEuclideanLin ek := by
    apply WithLp.ofLp_injective 2
    simp [vLp, ek, hv_eq, toLpLin_apply, EuclideanSpace.single]
  have hek_norm : ‖ek‖ = 1 := by simp [ek]
  have hvLp_le : ‖vLp‖ ≤ ‖T⁻¹‖ := by
    calc ‖vLp‖ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (T⁻¹ *ᵥ ek.ofLp)‖ := by
          rw [hvLp_eq]; rfl
      _ ≤ ‖T⁻¹‖ * ‖ek‖ := T⁻¹.l2_opNorm_mulVec ek
      _ = ‖T⁻¹‖ := by rw [hek_norm, mul_one]
  calc l1Norm v
      = ∑ i : Fin n, ‖vLp i‖ := l1Norm_eq_sum_norm v
    _ ≤ Real.sqrt (Fintype.card (Fin n)) * ‖vLp‖ := PiLp.sum_norm_le_sqrt_card_mul_norm vLp
    _ = Real.sqrt n * ‖vLp‖ := by rw [Fintype.card_fin]
    _ ≤ Real.sqrt n * ‖T⁻¹‖ := mul_le_mul_of_nonneg_left hvLp_le (Real.sqrt_nonneg n)

private lemma l2_opNorm_inv_pos {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit T) :
    0 < ‖T⁻¹‖ := by
  have hdet : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hU
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hne : T⁻¹ *ᵥ e0.ofLp ≠ 0 := by
    intro h0
    have h1 : (T * T⁻¹) *ᵥ e0.ofLp = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    rw [mul_nonsing_inv T hdet, one_mulVec] at h1
    have h00 := congr_fun h1 0
    simp [e0, EuclideanSpace.single] at h00
  have hpos : 0 < ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (T⁻¹ *ᵥ e0.ofLp)‖ := by
    rw [norm_pos_iff]
    intro hzero
    exact hne (congrArg (WithLp.ofLp (p := 2)) hzero)
  have hmul := T⁻¹.l2_opNorm_mulVec e0
  have he0 : ‖e0‖ = 1 := by simp [e0]
  rw [he0, mul_one] at hmul
  exact lt_of_lt_of_le hpos hmul

/-- **Spectral 2-norm absolute Gohberg--Semencul perturbation bound**:
`‖T⁻¹ - T̃⁻¹‖₂ ≤ |2 / x 0| * [ε + (ε + (1 + ε) ε̃)(1 + ε)] * ‖x‖₁ * ‖y‖₁`. -/
theorem l2_opNorm_inv_sub_gsfInv_le {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    ‖T⁻¹ - gsfInv xTilde yTilde‖ ≤
      |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := by
  intro εTilde
  have h1 := maxColL1Norm_inv_sub_gsfInv_le hT hU hx hy hx0 hx_err hy_err
  have hinf := maxRowL1Norm_inv_sub_gsfInv_le hT hU hx hy hx0 hx_err hy_err
  have hschur := l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 (T⁻¹ - gsfInv xTilde yTilde)
  set B : ℝ := |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y
  have hB : 0 ≤ B := (maxColL1Norm_nonneg _).trans h1
  have hmul :
      maxRowL1Norm (T⁻¹ - gsfInv xTilde yTilde) * maxColL1Norm (T⁻¹ - gsfInv xTilde yTilde) ≤
        B * B :=
    mul_le_mul hinf h1 (maxColL1Norm_nonneg _) hB
  exact hschur.trans ((Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_mul_self hB))

/-- **Spectral 2-norm relative Gohberg--Semencul perturbation bound**:
`‖T⁻¹ - T̃⁻¹‖₂ / ‖T⁻¹‖₂ ≤ |2 √n / x 0| * [ε + (ε + (1 + ε) ε̃)(1 + ε)] * min (‖x‖₁) (‖y‖₁)`. -/
theorem l2_opNorm_inv_sub_gsfInv_div_le {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    ‖T⁻¹ - gsfInv xTilde yTilde‖ / ‖T⁻¹‖ ≤
      |(2 * Real.sqrt n) / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
        min (l1Norm x) (l1Norm y) := by
  intro εTilde
  have hε : 0 ≤ ε := nonneg_of_l1Norm_div_le hx0 hx_err
  have habs := l2_opNorm_inv_sub_gsfInv_le hT hU hx hy hx0 hx_err hy_err
  have hTinv_pos : 0 < ‖T⁻¹‖ := l2_opNorm_inv_pos hU
  have hx_le : l1Norm x ≤ Real.sqrt n * ‖T⁻¹‖ :=
    l1Norm_le_sqrt_mul_l2_opNorm_inv_of_mulVec_single hU hx
  have hy_le : l1Norm y ≤ Real.sqrt n * ‖T⁻¹‖ :=
    l1Norm_le_sqrt_mul_l2_opNorm_inv_of_mulVec_single hU hy
  have hC : 0 ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) :=
    gsf_error_factor_nonneg hε (x 0) (xTilde 0)
  have hnx : 0 ≤ l1Norm x := l1Norm_nonneg x
  have hny : 0 ≤ l1Norm y := l1Norm_nonneg y
  have habs_sqrt : |(2 * Real.sqrt n) / x 0| = |2 / x 0| * Real.sqrt n := by
    rw [mul_div_right_comm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
  rw [div_le_iff₀ hTinv_pos, habs_sqrt]
  rcases min_cases (l1Norm x) (l1Norm y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    calc ‖T⁻¹ - gsfInv xTilde yTilde‖
        ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := habs
      _ ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x *
            (Real.sqrt n * ‖T⁻¹‖) := mul_le_mul_of_nonneg_left hy_le (mul_nonneg hC hnx)
      _ = |2 / x 0| * Real.sqrt n * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * ‖T⁻¹‖ := by
          ring
  · rw [hmin]
    calc ‖T⁻¹ - gsfInv xTilde yTilde‖
        ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y := habs
      _ = |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm y * l1Norm x := by ring
      _ ≤ |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm y *
            (Real.sqrt n * ‖T⁻¹‖) := mul_le_mul_of_nonneg_left hx_le (mul_nonneg hC hny)
      _ = |2 / x 0| * Real.sqrt n * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm y * ‖T⁻¹‖ := by
          ring

/-- Combined spectral 2-norm absolute and relative Gohberg--Semencul stability bounds. -/
theorem gsf_stability_l2 {n : ℕ} [NeZero n] {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsToeplitz) (hU : IsUnit T) {x y xTilde yTilde : Fin n → ℝ}
    (hx : T *ᵥ x = Pi.single 0 1) (hy : T *ᵥ y = Pi.single (0 : Fin n).rev 1)
    {ε : ℝ} (hx0 : x 0 ≠ 0)
    (hx_err : l1Norm (xTilde - x) / l1Norm x ≤ ε)
    (hy_err : l1Norm (yTilde - y) / l1Norm y ≤ ε) :
    let εTilde := |(1 / x 0) - (1 / xTilde 0)| / |1 / x 0|
    ‖T⁻¹ - gsfInv xTilde yTilde‖ ≤
        |2 / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) * l1Norm x * l1Norm y ∧
      ‖T⁻¹ - gsfInv xTilde yTilde‖ / ‖T⁻¹‖ ≤
        |(2 * Real.sqrt n) / x 0| * (ε + (ε + (1 + ε) * εTilde) * (1 + ε)) *
          min (l1Norm x) (l1Norm y) :=
  ⟨l2_opNorm_inv_sub_gsfInv_le hT hU hx hy hx0 hx_err hy_err,
    l2_opNorm_inv_sub_gsfInv_div_le hT hU hx hy hx0 hx_err hy_err⟩

end SpectralNorm

end L2AndLInftyStability

end Papers.arxiv_1503_04886
