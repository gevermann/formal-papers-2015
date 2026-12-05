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

public import Papers.arxiv_1509_06139.IntervalBounds
public import Papers.arxiv_1509_06139.BinDP
public import Papers.arxiv_1509_06139.TailAnalytic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Natural Counting Model (`a = b = c = d = 1`, Section 6.1)

This module formalizes all numerical and asymptotic results for natural counting (`natWeights`)
in Section 6.1 (`arxiv_ver.tex:766-861`):

1. **Dominant singularity and `L_∞` asymptotics (`rho_natWeights_mem`, `natWeights_aInf_bInf_eq`,
   `natWeights_rho_aInf_bInf_approx`)**: certifies `ρ ≈ 0.2955977...`, `a_∞ = (1 - ρ)/(2ρ)`,
   `b_∞ = (ρ - 1)⁻¹ √((1 + ρ + ρ² - ρ³)/(2ρ)) ≈ -2.15093...`, and `[z^n] L_∞` leading constant
   `≈ 0.606767...`.
2. **Table 1 (`natWeights_table1`)**: certifies every entry `c_0^{(h)}`, `d_0^{(h)}`,
   `c_0^{(h,h)}`, `d_0^{(h,h)}` for `1 ≤ h ≤ 15` within `10⁻⁶`, and verifies the sign switch
   `cUnder < 0` for `1 ≤ h ≤ 7` vs `0 < cUnder` for `8 ≤ h ≤ 15`.
3. **Lemma 6 (`lemma_6_nat_exact`, `lemma_6_nat`)**: certifies both the exact
   `h = H = 15` bounds (`0.00488456...`, `0.18032431...`) and the conservative paper constants
   `0.00404525`, `0.18086721`.
4. **Tail positivity and Lemma 7 (`natWeights_tail_coeff_nonneg_13`, `lemma_7_nat`)**:
   proves `HasNonnegCoeffs (lInfSeries natWeights - kUpperLowerSeries natWeights 13 13 13)` via
   `BinDP` (`n < 14`) and `TailAnalytic` (`14 ≤ n`), and certifies
   `0.07790995266 < \underline{\underline{C}}^{(nat)} < 0.07790995267` and
   `0.07790998228 < \overline{\overline{C}}^{(nat)} < 0.07790998229`.
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Certified `ρ`, `a_∞`, and `b_∞` for `natWeights` -/

/-- Certified 60-bit dyadic enclosure for `rho natWeights` (`≈ 0.295597742522...`). -/
@[expose]
def rhoNatIv : DInt := ⟨340800994066949323, 340800994066949324⟩

theorem rhoNatIv_def : rhoNatIv = ⟨340800994066949323, 340800994066949324⟩ := rfl

theorem rho_natWeights_mem : rhoNatIv.Mem (rho natWeights) := by
  refine rho_mem_of_charPoly_signs natWeights (by norm_num) (by norm_num)
    (by rw [dScale_def]; norm_num) ?_ ?_
  · rw [charPoly_def, dScale_def]
    simp only [natWeights_a, natWeights_b, natWeights_c, natWeights_d]
    norm_num
  · rw [charPoly_def, dScale_def]
    simp only [natWeights_a, natWeights_b, natWeights_c, natWeights_d]
    norm_num

theorem natWeights_rho_charPoly_eq :
    (rho natWeights) ^ 3 + (rho natWeights) ^ 2 + 3 * (rho natWeights) - 1 = 0 := by
  have h := charPoly_rho natWeights
  rw [charPoly_def] at h
  simp only [natWeights_a, natWeights_b, natWeights_c, natWeights_d] at h
  change (1 - (rho natWeights) ^ 1) * (1 - (rho natWeights) ^ 1) ^ 2 -
    4 * (rho natWeights) ^ (1 + 1) = 0 at h
  rw [pow_one] at h
  linear_combination -h

/-- Exact algebraic formulas (`arxiv_ver.tex:786-787`) for `aInf natWeights` and `bInf natWeights`.
Note that `arxiv_ver.tex:787` prints `≈ 2.15093...` omitting the minus sign while its formula
`1 / (ρ - 1) √(...)` is strictly negative (`≈ -2.15093...`). -/
theorem natWeights_aInf_bInf_eq :
    aInf natWeights = (1 - rho natWeights) / (2 * rho natWeights) ∧
      bInf natWeights = (1 / (rho natWeights - 1)) *
        Real.sqrt ((1 + rho natWeights + (rho natWeights) ^ 2 - (rho natWeights) ^ 3) /
          (2 * rho natWeights)) := by
  let r := rho natWeights
  have hr0 : 0 < r := rho_pos natWeights
  have hr1 : r < 1 := rho_lt_one natWeights
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hcp := natWeights_rho_charPoly_eq
  change r ^ 3 + r ^ 2 + 3 * r - 1 = 0 at hcp
  constructor
  · rw [aInf_def, natWeights_c, natWeights_d, pow_one]
  · rw [bInf_def, deriv_charPolyC_rho_eq, Complex.ofReal_re]
    simp only [natWeights_a, natWeights_b, natWeights_c, natWeights_d, pow_one, pow_zero,
      Nat.sub_self, Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, mul_one]
    dsimp only [r] at hcp ⊢
    change -Real.sqrt (-(rho natWeights *
        (-1 * (1 - rho natWeights) ^ 2 - 2 * (1 - rho natWeights) * (1 - rho natWeights) -
          4 * 2 * rho natWeights)) / (1 - rho natWeights)) / (2 * rho natWeights) =
      1 / (rho natWeights - 1) * Real.sqrt ((1 + rho natWeights + rho natWeights ^ 2 -
        rho natWeights ^ 3) / (2 * rho natWeights))
    have hrad : -(rho natWeights *
        (-1 * (1 - rho natWeights) ^ 2 - 2 * (1 - rho natWeights) * (1 - rho natWeights) -
          4 * 2 * rho natWeights)) / (1 - rho natWeights) =
        (2 * rho natWeights) * (1 + rho natWeights + rho natWeights ^ 2 - rho natWeights ^ 3) /
          (1 - rho natWeights) ^ 2 := by
      have hnum : -(rho natWeights *
          (-1 * (1 - rho natWeights) ^ 2 - 2 * (1 - rho natWeights) * (1 - rho natWeights) -
            4 * 2 * rho natWeights)) * (1 - rho natWeights) =
          (2 * rho natWeights) *
            (1 + rho natWeights + rho natWeights ^ 2 - rho natWeights ^ 3) := by
        linear_combination -rho natWeights * hcp
      rw [div_eq_div_iff h1r.ne' (pow_ne_zero 2 h1r.ne')]
      linear_combination (1 - rho natWeights) * hnum
    have hpos_arg : 0 ≤ (1 + rho natWeights + rho natWeights ^ 2 - rho natWeights ^ 3) /
        (2 * rho natWeights) := by
      have hn : 0 < 1 + rho natWeights + rho natWeights ^ 2 - rho natWeights ^ 3 := by
        have h1 : rho natWeights ^ 3 < rho natWeights ^ 2 := by nlinarith [sq_pos_of_pos hr0]
        linarith
      exact div_nonneg hn.le (by positivity)
    have hsq_eq : -(rho natWeights *
        (-1 * (1 - rho natWeights) ^ 2 - 2 * (1 - rho natWeights) * (1 - rho natWeights) -
          4 * 2 * rho natWeights)) / (1 - rho natWeights) =
        (2 * rho natWeights / (1 - rho natWeights)) ^ 2 *
          ((1 + rho natWeights + rho natWeights ^ 2 - rho natWeights ^ 3) /
            (2 * rho natWeights)) := by
      rw [hrad]
      field_simp [hr0.ne', h1r.ne']
    rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (by positivity) h1r.le)]
    have hρ0 : rho natWeights ≠ 0 := hr0.ne'
    have h1ρ : 1 - rho natWeights ≠ 0 := h1r.ne'
    rw [show rho natWeights - 1 = -(1 - rho natWeights) by ring]
    field_simp [hρ0, h1ρ]
    ring

/-! ### Interval Helper Predicates and Boundedness Lemmas -/

private def checkBoundsDInt (loNum hiNum : ℤ) (den : ℕ) (iv : DInt) : Bool :=
  ((DInt.ofFrac loNum den).hi ≤ iv.lo) && (iv.hi ≤ (DInt.ofFrac hiNum den).lo)

private lemma dint_ge_ofFrac {iv : DInt} {x : ℝ} (hmem : iv.Mem x) {num : ℤ} {den : ℕ}
    (hden : 0 < den) (hle : (DInt.ofFrac num den).hi ≤ iv.lo) :
    (num : ℝ) / (den : ℝ) ≤ x := by
  have hof := DInt.ofFrac_mem num hden
  rw [DInt.mem_iff] at hof hmem
  have hs : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
  have hmid : ((DInt.ofFrac num den).hi : ℝ) / (dScale : ℝ) ≤ (iv.lo : ℝ) / (dScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hs.le
  exact hof.2.trans (hmid.trans hmem.1)

private lemma dint_le_ofFrac {iv : DInt} {x : ℝ} (hmem : iv.Mem x) {num : ℤ} {den : ℕ}
    (hden : 0 < den) (hle : iv.hi ≤ (DInt.ofFrac num den).lo) :
    x ≤ (num : ℝ) / (den : ℝ) := by
  have hof := DInt.ofFrac_mem num hden
  rw [DInt.mem_iff] at hof hmem
  have hs : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
  have hmid : (iv.hi : ℝ) / (dScale : ℝ) ≤ ((DInt.ofFrac num den).lo : ℝ) / (dScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hs.le
  exact hmem.2.trans (hmid.trans hof.1)

private lemma mem_bounds_of_checkBoundsDInt {iv : DInt} {x : ℝ} (hmem : iv.Mem x)
    {loNum hiNum : ℤ} {den : ℕ} (hden : 0 < den)
    (hchk : checkBoundsDInt loNum hiNum den iv = true) :
    (loNum : ℝ) / (den : ℝ) ≤ x ∧ x ≤ (hiNum : ℝ) / (den : ℝ) := by
  dsimp only [checkBoundsDInt] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨dint_ge_ofFrac hmem hden hchk.1, dint_le_ofFrac hmem hden hchk.2⟩

private lemma evalModelDInt_of_check (a b c d : ℕ) (rhoIv piIv : DInt) (h H M : ℕ)
    (p : ModelResult → Bool)
    (hk : (match evalModelDInt a b c d rhoIv piIv h H M with
           | some res => p res
           | none => false) = true) :
    ∃ res, evalModelDInt a b c d rhoIv piIv h H M = some res ∧ p res = true := by
  cases he : evalModelDInt a b c d rhoIv piIv h H M with
  | none => simp [he] at hk
  | some res => exact ⟨res, rfl, by simpa [he] using hk⟩

private lemma lCount_div_ref_isBoundedUnder_le_nat (w : SizeWeights) [IsAdmissible w]
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (lCount w m n : ℝ) / (c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
  let c₀ : ℝ := -bInf w / (2 * √Real.pi)
  have hc₀_pos : 0 < c₀ := div_pos (neg_pos.mpr (bInf_neg w)) (by positivity)
  have hnz : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero hc₀_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ (lInfCount w n : ℝ) / (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp (lInfCount_asymp w)
  refine ⟨2 * c₀ / c, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_ge_atTop 1] with n hn2 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfac_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (inv_pos.mpr (pow_pos (rho_pos w) _))
  have hle_inf : (lCount w m n : ℝ) ≤ (lInfCount w n : ℝ) := by
    simpa [coeff_lSeries, coeff_lInfSeries] using coeff_lSeries_le_lInf w m n
  have hinf_bd : (lInfCount w n : ℝ) ≤
      2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    have hden_pos : 0 < c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
      rw [mul_assoc]; exact mul_pos hc₀_pos hfac_pos
    exact (div_le_iff₀ hden_pos).mp (le_of_lt hn2)
  have hc_den_pos : 0 < c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
    rw [mul_assoc]; exact mul_pos hc hfac_pos
  refine (div_le_iff₀ hc_den_pos).mpr ?_
  calc (lCount w m n : ℝ) ≤ 2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) :=
        hle_inf.trans hinf_bd
    _ = 2 * c₀ / c * (c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
        field_simp [hc.ne']

private lemma lCount_div_ref_isBoundedUnder_ge_nat (w : SizeWeights) [IsAdmissible w]
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (lCount w m n : ℝ) / (c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
  refine ⟨0, Filter.eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < c * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
    mul_pos (mul_pos hc (Real.rpow_pos_of_pos hn_pos _)) (inv_pos.mpr (pow_pos (rho_pos w) _))
  exact div_nonneg (Nat.cast_nonneg _) hden_pos.le

private lemma liminf_scale_mono {w : SizeWeights} [IsAdmissible w] {m : ℕ} {c₁ c₂ : ℝ}
    (hc2 : 0 < c₂) (hle : c₂ ≤ c₁)
    (h1 : 1 ≤ atTop.liminf
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))) :
    1 ≤ atTop.liminf
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
  have hc1 : 0 < c₁ := hc2.trans_le hle
  have hf_le : (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (Real.rpow_pos_of_pos hn_pos _) (inv_pos.mpr (pow_pos (rho_pos w) _))
    have hden2 : 0 < c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
      rw [mul_assoc]; exact mul_pos hc2 hfac_pos
    have hden_le : c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≤
        c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hfac_pos.le
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden2 hden_le
  exact h1.trans (Filter.liminf_le_liminf hf_le
    (lCount_div_ref_isBoundedUnder_ge_nat w m hc1)
    (lCount_div_ref_isBoundedUnder_le_nat w m hc2).isCoboundedUnder_ge)

private lemma limsup_scale_mono {w : SizeWeights} [IsAdmissible w] {m : ℕ} {c₁ c₂ : ℝ}
    (hc1 : 0 < c₁) (hle : c₁ ≤ c₂)
    (h1 : atTop.limsup
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ 1) :
    atTop.limsup
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ 1 := by
  have hc2 : 0 < c₂ := hc1.trans_le hle
  have hf_le : (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (Real.rpow_pos_of_pos hn_pos _) (inv_pos.mpr (pow_pos (rho_pos w) _))
    have hden1 : 0 < c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
      rw [mul_assoc]; exact mul_pos hc1 hfac_pos
    have hden_le : c₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≤
        c₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hfac_pos.le
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden1 hden_le
  exact (Filter.limsup_le_limsup hf_le
    (lCount_div_ref_isBoundedUnder_ge_nat w m hc2).isCoboundedUnder_le
    (lCount_div_ref_isBoundedUnder_le_nat w m hc1)).trans h1

/-! ### Table 1 and Lemma 6 (`natWeights`) -/

/-- Certified entries from Table 1 (`1 ≤ h ≤ 15`) for `natWeights`, scaled by
`10 ^ 6`: `(h, round(c_0^{(h)}), round(d_0^{(h)}), round(c_0^{(h,h)}), round(d_0^{(h,h)}))`. -/
@[expose]
def natTable1Data : List (ℕ × ℤ × ℤ × ℤ × ℤ) :=
  [ (1,  855448, -1153959, 1086200, -3803686),
    (2,  898032, -1313246,  979519, -2581823),
    (3,  917305, -1397536,  958215, -2324953),
    (4,  927248, -1444672,  950295, -2236290),
    (5,  932849, -1472308,  946185, -2192353),
    (6,  936128, -1488826,  943824, -2167379),
    (7,  938055, -1498647,  942443, -2152790),
    (8,  939174, -1504385,  941643, -2144335),
    (9,  939813, -1507673,  941187, -2139511),
    (10, 940172, -1509525,  940931, -2136799),
    (11, 940372, -1510556,  940788, -2135291),
    (12, 940482, -1511125,  940710, -2134460),
    (13, 940543, -1511438,  940667, -2134004),
    (14, 940576, -1511608,  940643, -2133755),
    (15, 940594, -1511701,  940630, -2133619) ]

theorem natTable1Data_def : natTable1Data =
    [ (1,  855448, -1153959, 1086200, -3803686),
      (2,  898032, -1313246,  979519, -2581823),
      (3,  917305, -1397536,  958215, -2324953),
      (4,  927248, -1444672,  950295, -2236290),
      (5,  932849, -1472308,  946185, -2192353),
      (6,  936128, -1488826,  943824, -2167379),
      (7,  938055, -1498647,  942443, -2152790),
      (8,  939174, -1504385,  941643, -2144335),
      (9,  939813, -1507673,  941187, -2139511),
      (10, 940172, -1509525,  940931, -2136799),
      (11, 940372, -1510556,  940788, -2135291),
      (12, 940482, -1511125,  940710, -2134460),
      (13, 940543, -1511438,  940667, -2134004),
      (14, 940576, -1511608,  940643, -2133755),
      (15, 940594, -1511701,  940630, -2133619) ] := rfl

private def checkNatTableRow (row : ℕ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (h, cB, dB, cUL, dUL) := row
  match evalModelDInt 1 1 1 1 rhoNatIv piDInt h h 0 with
  | none => false
  | some res =>
    let okTable :=
      checkBoundsDInt (cB - 1) (cB + 1) 1000000 (res.cB.getD 0 (DInt.ofNat 0)) &&
      checkBoundsDInt (dB - 1) (dB + 1) 1000000 (res.dB.getD 0 (DInt.ofNat 0)) &&
      checkBoundsDInt (cUL - 1) (cUL + 1) 1000000 (res.cUL.getD 0 (DInt.ofNat 0)) &&
      checkBoundsDInt (dUL - 1) (dUL + 1) 1000000 (res.dUL.getD 0 (DInt.ofNat 0)) &&
      checkBoundsDInt 1191481 1191499 1000000 res.aInf &&
      checkBoundsDInt (-2150935) (-2150934) 1000000 res.bInf
    let okSign := if h ≤ 7 then decide (res.cUnder0.hi < 0) else decide (0 < res.cUnder0.lo)
    let ok15 := if h = 15 then
        checkBoundsDInt 4884551 4884579 1000000000 res.cUnder0 &&
        checkBoundsDInt 180324301 180324329 1000000000 res.cUpper0
      else true
    okTable && okSign && ok15

private lemma natTable1_all_ok : natTable1Data.all checkNatTableRow = true := by decide +kernel

private lemma natTableRow_sound {row : ℕ × ℤ × ℤ × ℤ × ℤ} (hmem : row ∈ natTable1Data) :
    let (h, cB, dB, cUL, dUL) := row
    |cBounded natWeights h 0 - (cB : ℝ) / 1000000| ≤ 1 / 1000000 ∧
    |dBounded natWeights h 0 - (dB : ℝ) / 1000000| ≤ 1 / 1000000 ∧
    |cUpperLower natWeights h h 0 - (cUL : ℝ) / 1000000| ≤ 1 / 1000000 ∧
    |dUpperLower natWeights h h 0 - (dUL : ℝ) / 1000000| ≤ 1 / 1000000 ∧
    |aInf natWeights - 1.19149| < 1e-5 ∧
    |bInf natWeights - (-2.1509345)| < 1e-6 ∧
    (h ≤ 7 → cUnder natWeights h h 0 < 0) ∧
    (8 ≤ h → 0 < cUnder natWeights h h 0) ∧
    (h = 15 → 0.00488455 < cUnder natWeights 15 15 0 ∧
      cUnder natWeights 15 15 0 < 0.00488458 ∧
      0.18032430 < cUpper natWeights 15 0 ∧
      cUpper natWeights 15 0 < 0.18032433) := by
  rcases row with ⟨h, cB, dB, cUL, dUL⟩
  have hrow := List.all_eq_true.mp natTable1_all_ok (h, cB, dB, cUL, dUL) hmem
  dsimp only [checkNatTableRow] at hrow
  cases he : evalModelDInt 1 1 1 1 rhoNatIv piDInt h h 0 with
  | none => rw [he] at hrow; simp at hrow
  | some res =>
    rw [he] at hrow
    simp only [Bool.and_eq_true] at hrow
    rcases hrow with ⟨⟨⟨⟨⟨⟨⟨hcB, hdB⟩, hcUL⟩, hdUL⟩, ha⟩, hb⟩, hsign⟩, h15⟩
    have he' : evalModelDInt natWeights.a natWeights.b natWeights.c natWeights.d
        rhoNatIv piDInt h h 0 = some res := by
      rw [natWeights_a, natWeights_b, natWeights_c, natWeights_d]
      exact he
    have hs := evalModelDInt_sound natWeights rho_natWeights_mem piDInt_mem res he'
    obtain ⟨ha_mem, hb_mem, hlist, _, _, _, _, _, _, hU0_mem, hL0_mem⟩ := hs
    obtain ⟨hcB_mem, _, hcUL_mem, _⟩ := hlist 0 (Nat.zero_le 0)
    obtain ⟨_, hdB_mem, _, hdUL_mem⟩ := hlist 0 (Nat.zero_le 0)
    have h10_pos : (0 : ℕ) < 1000000 := by norm_num
    have hcB_b := mem_bounds_of_checkBoundsDInt hcB_mem h10_pos hcB
    have hdB_b := mem_bounds_of_checkBoundsDInt hdB_mem h10_pos hdB
    have hcUL_b := mem_bounds_of_checkBoundsDInt hcUL_mem h10_pos hcUL
    have hdUL_b := mem_bounds_of_checkBoundsDInt hdUL_mem h10_pos hdUL
    have ha_b := mem_bounds_of_checkBoundsDInt ha_mem h10_pos ha
    have hb_b := mem_bounds_of_checkBoundsDInt hb_mem h10_pos hb
    refine ⟨abs_le.mpr ⟨by push_cast at hcB_b ⊢; linarith, by push_cast at hcB_b ⊢; linarith⟩,
      abs_le.mpr ⟨by push_cast at hdB_b ⊢; linarith, by push_cast at hdB_b ⊢; linarith⟩,
      abs_le.mpr ⟨by push_cast at hcUL_b ⊢; linarith, by push_cast at hcUL_b ⊢; linarith⟩,
      abs_le.mpr ⟨by push_cast at hdUL_b ⊢; linarith, by push_cast at hdUL_b ⊢; linarith⟩,
      abs_lt.mpr ⟨by norm_num at ha_b ⊢; linarith, by norm_num at ha_b ⊢; linarith⟩,
      abs_lt.mpr ⟨by norm_num at hb_b ⊢; linarith, by norm_num at hb_b ⊢; linarith⟩,
      fun hle7 ↦ ?_, fun hge8 ↦ ?_, fun heq15 ↦ ?_⟩
    · simp only [hle7, ↓reduceIte, decide_eq_true_eq] at hsign
      rw [DInt.mem_iff] at hL0_mem
      have hs_pos : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
      have hhi_neg : (res.cUnder0.hi : ℝ) / (dScale : ℝ) < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hsign) hs_pos
      linarith
    · have hnot : ¬ h ≤ 7 := by omega
      simp only [hnot, ↓reduceIte, decide_eq_true_eq] at hsign
      rw [DInt.mem_iff] at hL0_mem
      have hs_pos : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
      have hlo_pos : 0 < (res.cUnder0.lo : ℝ) / (dScale : ℝ) :=
        div_pos (Int.cast_pos.mpr hsign) hs_pos
      linarith
    · subst heq15
      simp only [↓reduceIte, Bool.and_eq_true] at h15
      have h9_pos : (0 : ℕ) < 1000000000 := by norm_num
      have hL_b := mem_bounds_of_checkBoundsDInt hL0_mem h9_pos h15.1
      have hU_b := mem_bounds_of_checkBoundsDInt hU0_mem h9_pos h15.2
      norm_num at hL_b hU_b
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Numerical approximations (`arxiv_ver.tex:775, 783, 786-791`) for `natWeights`:
`ρ ≈ 0.295598`, `ρ⁻¹ ≈ 3.38298`, `a_∞ ≈ 1.19149`, `b_∞ ≈ -2.15093`, and
`-b_∞ / (2 √π) ≈ 0.606767`. -/
theorem natWeights_rho_aInf_bInf_approx :
    |rho natWeights - 0.295598| < 1e-6 ∧
    |(rho natWeights)⁻¹ - 3.38298| < 1e-5 ∧
    |aInf natWeights - 1.19149| < 1e-5 ∧
    |bInf natWeights - (-2.15093)| < 1e-5 ∧
    |-bInf natWeights / (2 * Real.sqrt Real.pi) - 0.606767| < 1e-6 := by
  have hmem := rho_natWeights_mem
  rw [DInt.mem_iff, rhoNatIv_def, dScale_def] at hmem
  norm_num at hmem
  have hrow1 := natTableRow_sound (by decide : (1, 855448, -1153959, 1086200, -3803686) ∈
    natTable1Data)
  have ha := hrow1.2.2.2.2.1
  have hb := hrow1.2.2.2.2.2.1
  have hinv_lo : 3.382975 < (rho natWeights)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (rho_pos natWeights)]
    linarith
  have hinv_hi : (rho natWeights)⁻¹ < 3.382976 := by
    rw [inv_lt_comm₀ (rho_pos natWeights) (by norm_num)]
    linarith
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by have := Real.pi_lt_d20; linarith
  have hsqpi_lo : (1.77245385 : ℝ) < Real.sqrt Real.pi :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hsqpi_hi : Real.sqrt Real.pi < (1.77245386 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; linarith)
  have hb_abs := abs_lt.mp hb
  have hc_lo : (0.6067661 : ℝ) < -bInf natWeights / (2 * Real.sqrt Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hc_hi : -bInf natWeights / (2 * Real.sqrt Real.pi) < (0.6067679 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, ha,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Certified verification of Table 1 (`arxiv_ver.tex:793-815, 830-833`) for
`1 ≤ h ≤ 15`: every entry matches within `10⁻⁶`, `cUnder natWeights h h 0 < 0` for
`1 ≤ h ≤ 7`, and `0 < cUnder natWeights h h 0` for `8 ≤ h ≤ 15`. -/
theorem natWeights_table1 :
    ∀ row ∈ natTable1Data,
      |cBounded natWeights row.1 0 - (row.2.1 : ℝ) / 1000000| ≤ 1 / 1000000 ∧
      |dBounded natWeights row.1 0 - (row.2.2.1 : ℝ) / 1000000| ≤ 1 / 1000000 ∧
      |cUpperLower natWeights row.1 row.1 0 - (row.2.2.2.1 : ℝ) / 1000000| ≤ 1 / 1000000 ∧
      |dUpperLower natWeights row.1 row.1 0 - (row.2.2.2.2 : ℝ) / 1000000| ≤ 1 / 1000000 ∧
      (row.1 ≤ 7 → cUnder natWeights row.1 row.1 0 < 0) ∧
      (8 ≤ row.1 → 0 < cUnder natWeights row.1 row.1 0) := by
  intro row hmem
  have h := natTableRow_sound hmem
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Exact `h = H = 15` form of Lemma 6 (`arxiv_ver.tex:768-778, 828-834`):
`0.00488455 < cUnder natWeights 15 15 0 < 0.00488458` and
`0.18032430 < cUpper natWeights 15 0 < 0.18032433`. -/
theorem lemma_6_nat_exact :
    0.00488455 < cUnder natWeights 15 15 0 ∧ cUnder natWeights 15 15 0 < 0.00488458 ∧
      0.18032430 < cUpper natWeights 15 0 ∧ cUpper natWeights 15 0 < 0.18032433 ∧
      1 ≤ atTop.liminf
          (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
            (cUnder natWeights 15 15 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((rho natWeights) ^ n)⁻¹)) ∧
        atTop.limsup
          (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
            (cUpper natWeights 15 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((rho natWeights) ^ n)⁻¹)) ≤ 1 := by
  have h15 := natTableRow_sound
    (by decide : (15, 940594, -1511701, 940630, -2133619) ∈ natTable1Data)
  have hpos := h15.2.2.2.2.2.2.2.1 (by norm_num)
  have hbd := h15.2.2.2.2.2.2.2.2 rfl
  refine ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2, ?_, lCount_limsup_le_cUpper natWeights 15 0⟩
  exact lCount_liminf_ge_cUnder natWeights ((cUnder_pos_iff natWeights 15 15 0).mp hpos)

/-- Lemma 6 (`arxiv_ver.tex:768-778`): conservative asymptotic bounds for closed
natural-counting lambda terms using the paper's numerical constants `0.00404525` and
`0.18086721`. -/
theorem lemma_6_nat :
    1 ≤ atTop.liminf
        (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
          ((0.00404525 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho natWeights) ^ n)⁻¹)) ∧
      atTop.limsup
        (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
          ((0.18086721 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho natWeights) ^ n)⁻¹)) ≤ 1 := by
  obtain ⟨hlo, _, _, hhi, hliminf, hlimsup⟩ := lemma_6_nat_exact
  refine ⟨?_, ?_⟩
  · exact liminf_scale_mono (by norm_num) (by linarith) hliminf
  · exact limsup_scale_mono (cUpper_pos natWeights 15 0) (by linarith) hlimsup

/-! ### Tail Positivity and Lemma 7 (`M = h = H = 13`, `natWeights`) -/

private def qrNatD : List DInt :=
  [DInt.ofNat 1, (rhoNatIv.pow 2).add (rhoNatIv.pow 3), rhoNatIv.pow 3]

private noncomputable def qrNatR : List ℝ :=
  [1, (rho natWeights) ^ 2 + (rho natWeights) ^ 3, (rho natWeights) ^ 3]

private lemma qrNat_mem : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qrNatD qrNatR := by
  refine List.Forall₂.cons (by simpa using DInt.ofNat_mem 1) ?_
  refine List.Forall₂.cons
    (DInt.add_mem (DInt.pow_mem rho_natWeights_mem 2) (DInt.pow_mem rho_natWeights_mem 3)) ?_
  exact List.Forall₂.cons (DInt.pow_mem rho_natWeights_mem 3) List.Forall₂.nil

private lemma qrNat_polyC (u : ℂ) :
    (1 - u) * evalCPoly qrNatR u = charPolyC natWeights ((rho natWeights : ℂ) * u) := by
  let r : ℂ := (rho natWeights : ℂ)
  have hr : r ^ 3 + r ^ 2 + 3 * r - 1 = 0 := by
    have h := congrArg (algebraMap ℝ ℂ) natWeights_rho_charPoly_eq
    simpa [r] using h
  have heval : evalCPoly qrNatR u =
      ((1 : ℝ) : ℂ) + u * ((((rho natWeights) ^ 2 + (rho natWeights) ^ 3 : ℝ) : ℂ) +
        u * (((rho natWeights) ^ 3 : ℝ) : ℂ) + u * 0) := by
    have h1 : evalCPoly qrNatR u =
        ((1 : ℝ) : ℂ) + u * ((((rho natWeights) ^ 2 + (rho natWeights) ^ 3 : ℝ) : ℂ) +
          u * ((((rho natWeights) ^ 3 : ℝ) : ℂ) + u * 0)) := rfl
    rw [h1]; ring
  rw [charPolyC_def, natWeights_a, natWeights_b, natWeights_c, natWeights_d, heval]
  push_cast
  dsimp only [r] at hr
  linear_combination u * hr

private lemma hankel_nat_ok :
    hankelCheck piDInt 2 1 1 10 5 4 10 1 14 = true := by decide +kernel

private lemma cut_nat_ok :
    checkCut1D 1 1 1 1 13 rhoNatIv qrNatD 2 1 5 4 4 = true := by decide +kernel

private lemma quad_nat_ok :
    checkQuadTree 1 1 1 13 rhoNatIv qrNatD
      (DInt.ofFrac 21 10).sq.hi
      (DInt.ofFrac 2 1).sq.lo
      (DInt.ofFrac 2 1).sq.hi
      (DInt.ofFrac 10 1).sq.lo
      (DInt.ofFrac 10 1).sq.lo
      6 (upperHalfBox 21 10) = true := by decide +kernel

/-- Tail nonnegativity `HasNonnegCoeffs (L_∞ - K_{13}^{(13,13)})` for `natWeights`: combines
`natWeights_tail_coeff_nonneg_lt` (`n < 14`) and `slitModel_coeff_nonneg_ge` (`14 ≤ n`). -/
theorem natWeights_tail_coeff_nonneg_13 :
    HasNonnegCoeffs (lInfSeries natWeights - kUpperLowerSeries natWeights 13 13 13) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  rcases lt_or_ge n 14 with hn | hn
  · exact natWeights_tail_coeff_nonneg_lt hn
  · have hR0_rho : rho natWeights * ((21 : ℝ) / 10) < 1 := by
      have hmem := rho_natWeights_mem
      rw [DInt.mem_iff, rhoNatIv_def, dScale_def] at hmem
      norm_num at hmem
      linarith
    have hquad' : checkQuadTree natWeights.a natWeights.b natWeights.c 13 rhoNatIv qrNatD
        (DInt.ofFrac 21 (10 : ℤ).toNat).sq.hi
        (DInt.ofFrac 2 (1 : ℤ).toNat).sq.lo
        (DInt.ofFrac 2 (1 : ℤ).toNat).sq.hi
        (DInt.ofFrac 10 (1 : ℤ).toNat).sq.lo
        (DInt.ofFrac 10 (1 : ℤ).toNat).sq.lo
        6 (upperHalfBox 21 10) = true := by
      rw [natWeights_a, natWeights_b, natWeights_c,
        show (10 : ℤ).toNat = 10 from rfl, show (1 : ℤ).toNat = 1 from rfl]
      exact quad_nat_ok
    have hcut' : checkCut1D natWeights.a natWeights.b natWeights.c natWeights.d 13
        rhoNatIv qrNatD 2 1 5 4 4 = true := by
      rw [natWeights_a, natWeights_b, natWeights_c, natWeights_d]
      exact cut_nat_ok
    exact slitModel_coeff_nonneg_ge natWeights (h := 13) (H := 13) (M := 13) (le_refl 13)
      rho_natWeights_mem piDInt_mem qrNat_mem qrNat_polyC
      (R0Num := 21) (R0Den := 10) (R1Num := 2) (R1Den := 1)
      (deltaNum := 1) (deltaDen := 10) (mBdNum := 10) (mBdDen := 1)
      (mCircNum := 10) (mCircDen := 1) (cBranchNum := 5) (cBranchDen := 4)
      (depth := 6) (Ncut := 4) (N0 := 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0_rho
      hquad' hcut' hankel_nat_ok n hn

private def checkNat13 (res : ModelResult) : Bool :=
  checkBoundsDInt 77909952661 77909952669 1000000000000 res.cImpUnder &&
  checkBoundsDInt 77909982281 77909982289 1000000000000 res.cImpBar &&
  decide (res.bInf.hi < (res.dUL.getD 13 (DInt.ofNat 0)).lo)

private lemma nat13_ok :
    (match evalModelDInt 1 1 1 1 rhoNatIv piDInt 13 13 13 with
     | some res => checkNat13 res
     | none => false) = true := by decide +kernel

/-- Lemma 7 (`arxiv_ver.tex:841-851`): improved asymptotic bounds for closed
natural-counting lambda terms using `M = h = H = 13`, certifying
`0.07790995266 < \underline{\underline{C}}^{(nat)} < 0.07790995267` and
`0.07790998228 < \overline{\overline{C}}^{(nat)} < 0.07790998229`. -/
theorem lemma_7_nat :
    0.07790995266 < cImpUnder natWeights 13 13 13 0 ∧
      cImpUnder natWeights 13 13 13 0 < 0.07790995267 ∧
      0.07790998228 < cImpBar natWeights 13 13 0 ∧
      cImpBar natWeights 13 13 0 < 0.07790998229 ∧
      1 ≤ atTop.liminf
          (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
            (cImpUnder natWeights 13 13 13 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((rho natWeights) ^ n)⁻¹)) ∧
        atTop.limsup
          (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
            (cImpBar natWeights 13 13 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((rho natWeights) ^ n)⁻¹)) ≤ 1 := by
  obtain ⟨res, heval, hchk⟩ := evalModelDInt_of_check 1 1 1 1 rhoNatIv piDInt 13 13 13
    checkNat13 nat13_ok
  dsimp only [checkNat13] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hcU, hcB⟩, hbd⟩
  have heval' : evalModelDInt natWeights.a natWeights.b natWeights.c natWeights.d
      rhoNatIv piDInt 13 13 13 = some res := by
    rw [natWeights_a, natWeights_b, natWeights_c, natWeights_d]
    exact heval
  have hs := evalModelDInt_sound natWeights rho_natWeights_mem piDInt_mem res heval'
  obtain ⟨_, hb_mem, hlist, _, _, hcBar_mem, _, _, hcUnd_mem, _, _⟩ := hs
  have hdUL13_mem := (hlist 13 (le_refl 13)).2.2.2
  have h12_pos : (0 : ℕ) < 1000000000000 := by norm_num
  have hcU_b := mem_bounds_of_checkBoundsDInt hcUnd_mem h12_pos hcU
  have hcB_b := mem_bounds_of_checkBoundsDInt hcBar_mem h12_pos hcB
  norm_num at hcU_b hcB_b
  have hpos_d : bInf natWeights < dUpperLower natWeights 13 13 13 := by
    rw [DInt.mem_iff] at hb_mem hdUL13_mem
    have hs_pos : (0 : ℝ) < (dScale : ℝ) := by rw [dScale_def]; norm_num
    have hlt : (res.bInf.hi : ℝ) / (dScale : ℝ) <
        ((res.dUL.getD 13 (DInt.ofNat 0)).lo : ℝ) / (dScale : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hbd) hs_pos
    linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    lCount_liminf_ge_cImpUnder natWeights natWeights_tail_coeff_nonneg_13 hpos_d (Nat.zero_le 13),
    lCount_limsup_le_cImpBar natWeights 13 13 (Nat.zero_le 13)⟩

end Papers.arxiv_1509_06139
