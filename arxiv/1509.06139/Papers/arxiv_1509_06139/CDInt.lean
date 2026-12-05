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

public import Papers.arxiv_1509_06139.KeyholeContour
public import Papers.arxiv_1509_06139.DInt

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex Dyadic Interval Arithmetic (`CDInt`) and Algebraic Square Roots

This module extends outward-rounded dyadic interval arithmetic `DInt` (`2 ^ 60`) to complex
intervals `CDInt` and proves soundness of algebraic complex square roots and Horner polynomial
evaluation for Hankel keyhole tail-positivity certificates:

1. **Real interval refinements (`DInt.sq`, `DInt.inter`, `DInt.clampNonneg`)**: tight squaring,
   interval intersection, and nonnegativity clamping.
2. **Algebraic complex square-root formulas**: `cpow_half_eq_of_re_pos` (right half-plane) and
   `cpow_half_eq_of_im_nonpos` (lower half-plane slit domain), avoiding branch-cut jumps.
3. **Complex interval arithmetic `CDInt`**: `add`, `sub`, `neg`, `mul`, `pow`, `normSq`,
   `optInv`, `optDiv`, `optSqrtRePos`, `optSqrtOneSubTop`, and Horner polynomials.

## Source correspondence

- Interval arithmetic infrastructure for tail positivity in Section 6
  (`arxiv_ver.tex:763-882`).
-/

public section

open Complex

namespace Papers.arxiv_1509_06139

private lemma dScale_pos_nat : 0 < dScale := by
  rw [dScale_def]; norm_num

private lemma dScale_pos_real : (0 : ℝ) < (dScale : ℝ) := by
  exact_mod_cast dScale_pos_nat

private lemma fdivZ_le_real (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((fdivZ a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbz : (b : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hb.ne'
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hle : (b : ℤ) * fdivZ a b ≤ a := by
    change (b : ℤ) * (a / (b : ℤ)) ≤ a
    have hid := Int.mul_ediv_add_emod a (b : ℤ)
    have hmod := Int.emod_nonneg a hbz
    omega
  rw [le_div_iff₀ hbr]
  have hle_r : (b : ℝ) * (fdivZ a b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  linarith

private lemma real_le_cdivZ (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdivZ a b : ℤ) : ℝ) := by
  have h := fdivZ_le_real (-a) hb
  have hc : ((cdivZ a b : ℤ) : ℝ) = -((fdivZ (-a) b : ℤ) : ℝ) := by
    change ((-((-a) / (b : ℤ)) : ℤ) : ℝ) = -((( (-a) / (b : ℤ) : ℤ) : ℝ))
    push_cast; ring
  rw [hc]
  push_cast at h
  rw [neg_div] at h
  linarith

/-! ### Real Interval Refinements (`sq`, `inter`, `clampNonneg`) -/

/-- Tight outward-rounded interval squaring `x ^ 2` for `x ∈ A`
(exact `0` lower bound across `0`). -/
@[expose]
def DInt.sq (A : DInt) : DInt :=
  if 0 ≤ A.lo then ⟨fdivZ (A.lo * A.lo) dScale, cdivZ (A.hi * A.hi) dScale⟩
  else if A.hi ≤ 0 then ⟨fdivZ (A.hi * A.hi) dScale, cdivZ (A.lo * A.lo) dScale⟩
  else ⟨0, cdivZ (max (A.lo * A.lo) (A.hi * A.hi)) dScale⟩

theorem DInt.sq_mem {A : DInt} {x : ℝ} (hx : A.Mem x) : A.sq.Mem (x ^ 2) := by
  rw [DInt.mem_iff] at hx ⊢
  have hs := dScale_pos_real
  have hs_nn : 0 ≤ (dScale : ℝ) := hs.le
  have hcast : ∀ u : ℤ, ((u * u : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) =
      ((u : ℝ) / (dScale : ℝ)) ^ 2 := fun u ↦ by
    push_cast; rw [_root_.sq, div_mul_div_comm]
  by_cases h1 : 0 ≤ A.lo
  · have hlo_nn : 0 ≤ (A.lo : ℝ) / dScale := div_nonneg (by exact_mod_cast h1) hs_nn
    have hsq_lo : ((A.lo : ℝ) / dScale) ^ 2 ≤ x ^ 2 := by
      rw [_root_.sq, _root_.sq]; exact mul_le_mul hx.1 hx.1 hlo_nn (hlo_nn.trans hx.1)
    have hsq_hi : x ^ 2 ≤ ((A.hi : ℝ) / dScale) ^ 2 := by
      rw [_root_.sq, _root_.sq]
      exact mul_le_mul hx.2 hx.2 (hlo_nn.trans hx.1) ((hlo_nn.trans hx.1).trans hx.2)
    have hsq_eq : A.sq = ⟨fdivZ (A.lo * A.lo) dScale, cdivZ (A.hi * A.hi) dScale⟩ := by
      simp [DInt.sq, h1]
    rw [hsq_eq]
    constructor
    · have hf := div_le_div_of_nonneg_right (fdivZ_le_real (A.lo * A.lo) dScale_pos_nat) hs_nn
      rw [div_div, hcast] at hf
      exact hf.trans hsq_lo
    · have hc := div_le_div_of_nonneg_right (real_le_cdivZ (A.hi * A.hi) dScale_pos_nat) hs_nn
      rw [div_div, hcast] at hc
      exact hsq_hi.trans hc
  · by_cases h2 : A.hi ≤ 0
    · have hhi_np : (A.hi : ℝ) / dScale ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (Int.cast_nonpos.mpr h2) hs_nn
      have hx_np : x ≤ 0 := hx.2.trans hhi_np
      have hsq_lo : ((A.hi : ℝ) / dScale) ^ 2 ≤ x ^ 2 := by nlinarith [hx.2, hhi_np, hx_np]
      have hsq_hi : x ^ 2 ≤ ((A.lo : ℝ) / dScale) ^ 2 := by nlinarith [hx.1, hx_np]
      have hsq_eq : A.sq = ⟨fdivZ (A.hi * A.hi) dScale, cdivZ (A.lo * A.lo) dScale⟩ := by
        simp [DInt.sq, h1, h2]
      rw [hsq_eq]
      constructor
      · have hf := div_le_div_of_nonneg_right (fdivZ_le_real (A.hi * A.hi) dScale_pos_nat) hs_nn
        rw [div_div, hcast] at hf
        exact hf.trans hsq_lo
      · have hc := div_le_div_of_nonneg_right (real_le_cdivZ (A.lo * A.lo) dScale_pos_nat) hs_nn
        rw [div_div, hcast] at hc
        exact hsq_hi.trans hc
    · have hsq_eq : A.sq = ⟨0, cdivZ (max (A.lo * A.lo) (A.hi * A.hi)) dScale⟩ := by
        simp [DInt.sq, h1, h2]
      rw [hsq_eq]
      constructor
      · simp only [Int.cast_zero, zero_div, sq_nonneg]
      · have hmax : x ^ 2 ≤ ((max (A.lo * A.lo) (A.hi * A.hi) : ℤ) : ℝ) /
            ((dScale : ℝ) * (dScale : ℝ)) := by
          rcases le_total 0 x with hx0 | hx0
          · have h1' : x ^ 2 ≤ ((A.hi : ℝ) / dScale) ^ 2 := by
              rw [_root_.sq, _root_.sq]; exact mul_le_mul hx.2 hx.2 hx0 (hx0.trans hx.2)
            rw [← hcast A.hi] at h1'
            have hle : ((A.hi * A.hi : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) ≤
                ((max (A.lo * A.lo) (A.hi * A.hi) : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by positivity)
            exact h1'.trans hle
          · have h1' : x ^ 2 ≤ ((A.lo : ℝ) / dScale) ^ 2 := by nlinarith [hx.1, hx0]
            rw [← hcast A.lo] at h1'
            have hle : ((A.lo * A.lo : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) ≤
                ((max (A.lo * A.lo) (A.hi * A.hi) : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) :=
              div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
            exact h1'.trans hle
        have hc := div_le_div_of_nonneg_right
          (real_le_cdivZ (max (A.lo * A.lo) (A.hi * A.hi)) dScale_pos_nat) hs_nn
        rw [div_div] at hc
        exact hmax.trans hc

/-- Interval intersection `⟨max A.lo B.lo, min A.hi B.hi⟩`. -/
@[expose]
def DInt.inter (A B : DInt) : DInt :=
  ⟨max A.lo B.lo, min A.hi B.hi⟩

theorem DInt.inter_mem {A B : DInt} {x : ℝ} (hA : A.Mem x) (hB : B.Mem x) :
    (A.inter B).Mem x := by
  rw [DInt.mem_iff] at hA hB ⊢
  change ((max A.lo B.lo : ℤ) : ℝ) / (dScale : ℝ) ≤ x ∧
    x ≤ ((min A.hi B.hi : ℤ) : ℝ) / (dScale : ℝ)
  constructor
  · rcases le_total A.lo B.lo with h | h
    · rw [max_eq_right h]; exact hB.1
    · rw [max_eq_left h]; exact hA.1
  · rcases le_total A.hi B.hi with h | h
    · rw [min_eq_left h]; exact hA.2
    · rw [min_eq_right h]; exact hB.2

/-- Clamp an interval enclosing a known nonnegative real value below at `0`. -/
@[expose]
def DInt.clampNonneg (A : DInt) : DInt :=
  ⟨max 0 A.lo, max 0 A.hi⟩

theorem DInt.clampNonneg_mem {A : DInt} {x : ℝ} (hA : A.Mem x) (hx : 0 ≤ x) :
    A.clampNonneg.Mem x := by
  rw [DInt.mem_iff] at hA ⊢
  change ((max 0 A.lo : ℤ) : ℝ) / (dScale : ℝ) ≤ x ∧
    x ≤ ((max 0 A.hi : ℤ) : ℝ) / (dScale : ℝ)
  constructor
  · rcases le_total 0 A.lo with h | h
    · rw [max_eq_right h]; exact hA.1
    · rw [max_eq_left h]; simpa using hx
  · rcases le_total 0 A.hi with h | h
    · rw [max_eq_right h]; exact hA.2
    · rw [max_eq_left h]
      have hhi0 : (A.hi : ℝ) / (dScale : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h) dScale_pos_real.le
      have : x = 0 := le_antisymm (hA.2.trans hhi0) hx
      simp [this]

/-! ### Algebraic Complex Square-Root Formulas -/

private lemma eq_of_sq_eq_of_re_pos {z₁ z₂ : ℂ} (hsq : z₁ ^ 2 = z₂ ^ 2)
    (hz1 : 0 < z₁.re) (hz2 : 0 < z₂.re) : z₁ = z₂ := by
  have hmul : (z₁ - z₂) * (z₁ + z₂) = 0 := by linear_combination hsq
  have hne : z₁ + z₂ ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

/-- Algebraic principal square root formula on the open right half-plane `0 < w.re`. -/
theorem cpow_half_eq_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w ^ (1 / 2 : ℂ) =
      ⟨Real.sqrt ((‖w‖ + w.re) / 2), w.im / (2 * Real.sqrt ((‖w‖ + w.re) / 2))⟩ := by
  let x : ℝ := (‖w‖ + w.re) / 2
  have hw_le : ‖w‖ ≥ |w.re| := Complex.abs_re_le_norm w
  have hx_pos : 0 < x := by
    dsimp only [x]
    have : 0 ≤ ‖w‖ - w.re := by linarith [abs_le.mp hw_le]
    linarith
  let sx : ℝ := Real.sqrt x
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr hx_pos
  let z₀ : ℂ := ⟨sx, w.im / (2 * sx)⟩
  have hcp_sq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    simpa [sq] using (Complex.cpow_nat_mul w 2 (1 / 2 : ℂ)).symm
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz₀_sq : z₀ ^ 2 = w := by
    have hsx_sq : sx ^ 2 = x := Real.sq_sqrt hx_pos.le
    apply Complex.ext
    · rw [sq, Complex.mul_re]
      dsimp only [z₀]
      have hre : sx * sx - w.im / (2 * sx) * (w.im / (2 * sx)) = w.re := by
        have h4 : 4 * sx ^ 2 = 2 * (‖w‖ + w.re) := by rw [hsx_sq]; dsimp only [x]; ring
        have hwim : w.im ^ 2 = (‖w‖ - w.re) * (‖w‖ + w.re) := by linear_combination -hnorm_sq
        field_simp [hsx_pos.ne']
        have hsx4 : sx ^ 4 = x ^ 2 := by rw [show sx ^ 4 = (sx ^ 2) ^ 2 by ring, hsx_sq]
        have hcalc : sx ^ 4 * 2 ^ 2 - w.im ^ 2 = sx ^ 2 * 2 ^ 2 * w.re := by
          rw [hsx4, hsx_sq, hwim]
          dsimp only [x]
          ring
        exact hcalc
      exact hre
    · rw [sq, Complex.mul_im]
      dsimp only [z₀]
      field_simp [hsx_pos.ne']
      ring
  have hcp_re : 0 < (w ^ (1 / 2 : ℂ)).re := re_cpow_half_pos_of_mem_slitPlane (Or.inl hw)
  exact eq_of_sq_eq_of_re_pos (hcp_sq.trans hz₀_sq.symm) hcp_re hsx_pos

/-- Algebraic principal square root formula on `Complex.slitPlane ∩ {w | w.im ≤ 0}`. -/
theorem cpow_half_eq_of_im_nonpos {w : ℂ} (hw : w ∈ Complex.slitPlane) (him : w.im ≤ 0) :
    w ^ (1 / 2 : ℂ) =
      ⟨Real.sqrt ((‖w‖ + w.re) / 2), -Real.sqrt ((‖w‖ - w.re) / 2)⟩ := by
  have hw_le : ‖w‖ ≥ |w.re| := Complex.abs_re_le_norm w
  have hx_nn : 0 ≤ (‖w‖ + w.re) / 2 := by
    have : -‖w‖ ≤ w.re := (abs_le.mp hw_le).1
    linarith
  have hy_nn : 0 ≤ (‖w‖ - w.re) / 2 := by
    have : w.re ≤ ‖w‖ := (abs_le.mp hw_le).2
    linarith
  have hx_pos : 0 < (‖w‖ + w.re) / 2 := by
    rcases lt_or_eq_of_le him with him_lt | him0
    · have hnorm_gt : |w.re| < ‖w‖ := by
        have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
          have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          nlinarith [sq_pos_of_neg him_lt]
        have h1 : |w.re| ^ 2 < ‖w‖ ^ 2 := by simpa [sq_abs] using hsq
        nlinarith [abs_nonneg w.re, norm_nonneg w]
      have : -‖w‖ < w.re := (abs_lt.mp hnorm_gt).1
      linarith
    · have hre_pos : 0 < w.re :=
        (Complex.mem_slitPlane_iff.mp hw).resolve_right (not_not.mpr him0)
      have : ‖w‖ = w.re := by
        have hsq : ‖w‖ ^ 2 = w.re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him0]; ring
        nlinarith [norm_nonneg w, hre_pos]
      linarith
  let sx : ℝ := Real.sqrt ((‖w‖ + w.re) / 2)
  let sy : ℝ := Real.sqrt ((‖w‖ - w.re) / 2)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr hx_pos
  let z₀ : ℂ := ⟨sx, -sy⟩
  have hcp_sq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    simpa [sq] using (Complex.cpow_nat_mul w 2 (1 / 2 : ℂ)).symm
  have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz₀_sq : z₀ ^ 2 = w := by
    have hsx_sq : sx ^ 2 = (‖w‖ + w.re) / 2 := Real.sq_sqrt hx_nn
    have hsy_sq : sy ^ 2 = (‖w‖ - w.re) / 2 := Real.sq_sqrt hy_nn
    have hmul_sq : (2 * sx * sy) ^ 2 = (-w.im) ^ 2 := by
      calc (2 * sx * sy) ^ 2 = 4 * sx ^ 2 * sy ^ 2 := by ring
        _ = 4 * ((‖w‖ + w.re) / 2) * ((‖w‖ - w.re) / 2) := by rw [hsx_sq, hsy_sq]
        _ = ‖w‖ ^ 2 - w.re ^ 2 := by ring
        _ = (-w.im) ^ 2 := by linarith
    have hprod_eq : 2 * sx * sy = -w.im := by
      have h1 : 0 ≤ 2 * sx * sy := mul_nonneg (mul_nonneg (by norm_num) hsx_pos.le)
        (Real.sqrt_nonneg _)
      have h2 : 0 ≤ -w.im := neg_nonneg.mpr him
      nlinarith
    apply Complex.ext
    · rw [sq, Complex.mul_re]
      dsimp only [z₀]
      calc sx * sx - -sy * -sy = sx ^ 2 - sy ^ 2 := by ring
        _ = (‖w‖ + w.re) / 2 - (‖w‖ - w.re) / 2 := by rw [hsx_sq, hsy_sq]
        _ = w.re := by ring
    · rw [sq, Complex.mul_im]
      dsimp only [z₀]
      linarith
  have hcp_re : 0 < (w ^ (1 / 2 : ℂ)).re := re_cpow_half_pos_of_mem_slitPlane hw
  exact eq_of_sq_eq_of_re_pos (hcp_sq.trans hz₀_sq.symm) hcp_re hsx_pos

/-! ### Complex Dyadic Interval Arithmetic `CDInt` -/

/-- Real interval reciprocal wrapper to avoid `CDInt.optInv` shadowing. -/
abbrev dOptInv := optInv
/-- Real interval division wrapper to avoid `CDInt.optDiv` shadowing. -/
abbrev dOptDiv := optDiv

private lemma dOptInv_mem {B I : DInt} {y : ℝ} (h : dOptInv B = some I) (hy : B.Mem y) :
    0 < y ∧ I.Mem y⁻¹ := optInv_mem h hy

private lemma dOptDiv_mem {A B I : DInt} {x y : ℝ} (h : dOptDiv A B = some I)
    (hx : A.Mem x) (hy : B.Mem y) : 0 < y ∧ I.Mem (x / y) := optDiv_mem h hx hy

/-- Complex rectangular box `[re.lo / 2^60, re.hi / 2^60] × [im.lo / 2^60, im.hi / 2^60]`. -/
@[ext]
structure CDInt where
  /-- Real coordinate interval. -/
  re : DInt
  /-- Imaginary coordinate interval. -/
  im : DInt
  deriving DecidableEq

/-- Membership of `z : ℂ` inside a complex dyadic rectangle `Z`. -/
def CDInt.Mem (z : ℂ) (Z : CDInt) : Prop :=
  Z.re.Mem z.re ∧ Z.im.Mem z.im

theorem CDInt.mem_iff {z : ℂ} {Z : CDInt} :
    Z.Mem z ↔ Z.re.Mem z.re ∧ Z.im.Mem z.im := Iff.rfl

/-- Embed a real interval into `CDInt`. -/
@[expose]
def CDInt.ofReal (I : DInt) : CDInt := ⟨I, DInt.ofNat 0⟩

/-- Natural-number complex constant interval. -/
@[expose]
def CDInt.ofNat (n : ℕ) : CDInt := ⟨DInt.ofNat n, DInt.ofNat 0⟩

/-- Complex interval addition. -/
@[expose]
def CDInt.add (Z W : CDInt) : CDInt := ⟨Z.re.add W.re, Z.im.add W.im⟩

/-- Complex interval subtraction. -/
@[expose]
def CDInt.sub (Z W : CDInt) : CDInt := ⟨Z.re.sub W.re, Z.im.sub W.im⟩

/-- Complex interval negation. -/
@[expose]
def CDInt.neg (Z : CDInt) : CDInt := ⟨Z.re.neg, Z.im.neg⟩

/-- Complex interval multiplication. -/
@[expose]
def CDInt.mul (Z W : CDInt) : CDInt :=
  ⟨(Z.re.mul W.re).sub (Z.im.mul W.im), (Z.re.mul W.im).add (Z.im.mul W.re)⟩

/-- Natural-number power of a complex interval. -/
@[expose]
def CDInt.pow (Z : CDInt) : ℕ → CDInt
  | 0 => CDInt.ofNat 1
  | n + 1 => Z.mul (Z.pow n)

/-- Outward-rounded enclosure for `‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2`. -/
@[expose]
def CDInt.normSq (Z : CDInt) : DInt :=
  Z.re.sq.add Z.im.sq

/-- Checked complex reciprocal `1 / W` (requires `0 < W.normSq.lo`). -/
@[expose]
def CDInt.optInv (W : CDInt) : Option CDInt :=
  (dOptInv W.normSq).map fun inv ↦ ⟨W.re.mul inv, W.im.neg.mul inv⟩

/-- Checked complex division `Z / W`. -/
@[expose]
def CDInt.optDiv (Z W : CDInt) : Option CDInt :=
  (W.optInv).map (Z.mul ·)

/-- Checked right-half-plane complex square root `√W` (`0 < W.re.lo`). -/
@[expose]
def CDInt.optSqrtRePos (W : CDInt) : Option CDInt :=
  if 0 < W.re.lo then do
    let r ← fastOptSqrt W.normSq
    let reSq ← dOptDiv (r.add W.re) (DInt.ofNat 2)
    if 0 < reSq.lo then do
      let re ← fastOptSqrt reSq
      let im ← dOptDiv W.im ((DInt.ofNat 2).mul re)
      pure ⟨re, im⟩
    else none
  else none

/-- Cross-tightening step for `Re/Im((1 - u)^{1/2})` using `2 * sx * sy = u.im`. -/
@[expose]
def tightenSqrtStep (uIm : DInt) (sx sy : DInt) : DInt × DInt :=
  let two := DInt.ofNat 2
  let sy' := match dOptDiv uIm (two.mul sx) with | some t => sy.inter t | none => sy
  let sx' := match dOptDiv uIm (two.mul sy') with | some t => sx.inter t | none => sx
  (sx', sy')

/-- Tightened enclosure for `(1 - u) ^ (1/2 : ℂ)` when `0 ≤ u.im` and
`1 - u ∈ Complex.slitPlane`. -/
@[expose]
def CDInt.optSqrtOneSubTop (U : CDInt) : Option CDInt := do
  let two := DInt.ofNat 2
  let wRe := (DInt.ofNat 1).sub U.re
  let wIm := U.im.neg
  let r ← fastOptSqrt (wRe.sq.add wIm.sq)
  let xp := (r.add wRe).clampNonneg
  let xm := (r.sub wRe).clampNonneg
  let sx0 ← fastOptSqrt (← dOptDiv xp two)
  let sy0 ← fastOptSqrt (← dOptDiv xm two)
  let (sx1, sy1) := tightenSqrtStep U.im sx0 sy0
  let (sx2, sy2) := tightenSqrtStep U.im sx1 sy1
  pure ⟨sx2, sy2.neg⟩

theorem CDInt.ofReal_mem {I : DInt} {x : ℝ} (hx : I.Mem x) : (CDInt.ofReal I).Mem (x : ℂ) := by
  rw [CDInt.mem_iff]
  change I.Mem (x : ℂ).re ∧ (DInt.ofNat 0).Mem (x : ℂ).im
  exact ⟨by simpa using hx, by simpa using DInt.ofNat_mem 0⟩

theorem CDInt.ofNat_mem (n : ℕ) : (CDInt.ofNat n).Mem (n : ℂ) := by
  simpa [CDInt.ofNat, CDInt.ofReal] using CDInt.ofReal_mem (DInt.ofNat_mem n)

theorem CDInt.add_mem {Z W : CDInt} {z w : ℂ} (hz : Z.Mem z) (hw : W.Mem w) :
    (Z.add W).Mem (z + w) := by
  rw [CDInt.mem_iff] at hz hw ⊢
  change (Z.re.add W.re).Mem (z + w).re ∧ (Z.im.add W.im).Mem (z + w).im
  exact ⟨by simpa using DInt.add_mem hz.1 hw.1, by simpa using DInt.add_mem hz.2 hw.2⟩

theorem CDInt.sub_mem {Z W : CDInt} {z w : ℂ} (hz : Z.Mem z) (hw : W.Mem w) :
    (Z.sub W).Mem (z - w) := by
  rw [CDInt.mem_iff] at hz hw ⊢
  change (Z.re.sub W.re).Mem (z - w).re ∧ (Z.im.sub W.im).Mem (z - w).im
  exact ⟨by simpa using DInt.sub_mem hz.1 hw.1, by simpa using DInt.sub_mem hz.2 hw.2⟩

theorem CDInt.neg_mem {Z : CDInt} {z : ℂ} (hz : Z.Mem z) : Z.neg.Mem (-z) := by
  rw [CDInt.mem_iff] at hz ⊢
  change Z.re.neg.Mem (-z).re ∧ Z.im.neg.Mem (-z).im
  exact ⟨by simpa using DInt.neg_mem hz.1, by simpa using DInt.neg_mem hz.2⟩

theorem CDInt.mul_mem {Z W : CDInt} {z w : ℂ} (hz : Z.Mem z) (hw : W.Mem w) :
    (Z.mul W).Mem (z * w) := by
  rw [CDInt.mem_iff] at hz hw ⊢
  change ((Z.re.mul W.re).sub (Z.im.mul W.im)).Mem (z * w).re ∧
    ((Z.re.mul W.im).add (Z.im.mul W.re)).Mem (z * w).im
  exact ⟨by
      simpa [Complex.mul_re] using
        DInt.sub_mem (DInt.mul_mem hz.1 hw.1) (DInt.mul_mem hz.2 hw.2),
    by
      simpa [Complex.mul_im] using
        DInt.add_mem (DInt.mul_mem hz.1 hw.2) (DInt.mul_mem hz.2 hw.1)⟩

theorem CDInt.pow_mem {Z : CDInt} {z : ℂ} (hz : Z.Mem z) (n : ℕ) : (Z.pow n).Mem (z ^ n) := by
  induction n with
  | zero => simpa [CDInt.pow] using CDInt.ofNat_mem 1
  | succ n ih => rw [pow_succ', CDInt.pow]; exact CDInt.mul_mem hz ih

theorem CDInt.normSq_mem {Z : CDInt} {z : ℂ} (hz : Z.Mem z) : Z.normSq.Mem (‖z‖ ^ 2) := by
  rw [CDInt.mem_iff] at hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq]
  exact DInt.add_mem (DInt.sq_mem hz.1) (DInt.sq_mem hz.2)

theorem CDInt.optInv_mem {W I : CDInt} {w : ℂ} (heq : W.optInv = some I) (hw : W.Mem w) :
    w ≠ 0 ∧ I.Mem w⁻¹ := by
  dsimp only [CDInt.optInv] at heq
  cases hinv : dOptInv W.normSq with
  | none => rw [hinv] at heq; simp at heq
  | some inv =>
    rw [hinv] at heq
    have hI : I = ⟨W.re.mul inv, W.im.neg.mul inv⟩ := Option.some.inj (by simpa using heq.symm)
    obtain ⟨hn2_pos, hinv_mem⟩ := dOptInv_mem hinv (CDInt.normSq_mem hw)
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hn2_pos
    refine ⟨hw_ne, hI ▸ ?_⟩
    have hinv_eq : w⁻¹ = ⟨w.re * (‖w‖ ^ 2)⁻¹, (-w.im) * (‖w‖ ^ 2)⁻¹⟩ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mul_comm]
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.conj_re, mul_comm]
      · rw [Complex.im_ofReal_mul, Complex.conj_im, mul_comm]
    rw [hinv_eq, CDInt.mem_iff]
    rw [CDInt.mem_iff] at hw
    exact ⟨DInt.mul_mem hw.1 hinv_mem, DInt.mul_mem (DInt.neg_mem hw.2) hinv_mem⟩

theorem CDInt.optDiv_mem {Z W I : CDInt} {z w : ℂ} (heq : Z.optDiv W = some I)
    (hz : Z.Mem z) (hw : W.Mem w) : w ≠ 0 ∧ I.Mem (z / w) := by
  dsimp only [CDInt.optDiv] at heq
  cases hinv : W.optInv with
  | none => rw [hinv] at heq; simp at heq
  | some Winv =>
    rw [hinv] at heq
    have hI : I = Z.mul Winv := Option.some.inj (by simpa using heq.symm)
    obtain ⟨hw_ne, hWinv⟩ := CDInt.optInv_mem hinv hw
    refine ⟨hw_ne, hI ▸ ?_⟩
    rw [div_eq_mul_inv]
    exact CDInt.mul_mem hz hWinv

theorem CDInt.optSqrtRePos_mem {W S : CDInt} {w : ℂ}
    (heq : W.optSqrtRePos = some S) (hw : W.Mem w) :
    0 < w.re ∧ S.Mem (w ^ (1 / 2 : ℂ)) := by
  rw [CDInt.mem_iff] at hw
  have hw_re := hw.1
  rw [DInt.mem_iff] at hw_re
  dsimp only [CDInt.optSqrtRePos] at heq
  split_ifs at heq with hlo
  have hre_pos : 0 < w.re := lt_of_lt_of_le
    (div_pos (Int.cast_pos.mpr hlo) dScale_pos_real) hw_re.1
  dsimp only [Bind.bind, Option.bind] at heq
  cases hr : fastOptSqrt W.normSq with
  | none => rw [hr] at heq; simp at heq
  | some r =>
    rw [hr] at heq; dsimp only at heq
    cases hsq : dOptDiv (r.add W.re) (DInt.ofNat 2) with
    | none => rw [hsq] at heq; simp at heq
    | some reSq =>
      rw [hsq] at heq; dsimp only at heq
      split_ifs at heq with hreSq_lo
      cases hre : fastOptSqrt reSq with
      | none => rw [hre] at heq; simp at heq
      | some re =>
        rw [hre] at heq; dsimp only at heq
        cases him : dOptDiv W.im ((DInt.ofNat 2).mul re) with
        | none => rw [him] at heq; simp at heq
        | some im =>
          rw [him] at heq
          have hS : S = ⟨re, im⟩ := Option.some.inj (by simpa using heq.symm)
          have hr_mem : r.Mem ‖w‖ := by
            have := (fastOptSqrt_mem hr (CDInt.normSq_mem (CDInt.mem_iff.mpr hw))).2
            rwa [Real.sqrt_sq (norm_nonneg w)] at this
          have h2_mem : (DInt.ofNat 2).Mem (2 : ℝ) := by simpa using DInt.ofNat_mem 2
          have hreSq_mem : reSq.Mem ((‖w‖ + w.re) / 2) :=
            (dOptDiv_mem hsq (DInt.add_mem hr_mem hw.1) h2_mem).2
          have hre_mem : re.Mem (Real.sqrt ((‖w‖ + w.re) / 2)) :=
            (fastOptSqrt_mem hre hreSq_mem).2
          have him_mem : im.Mem (w.im / (2 * Real.sqrt ((‖w‖ + w.re) / 2))) :=
            (dOptDiv_mem him hw.2 (DInt.mul_mem h2_mem hre_mem)).2
          refine ⟨hre_pos, hS ▸ ?_⟩
          rw [cpow_half_eq_of_re_pos hre_pos, CDInt.mem_iff]
          exact ⟨hre_mem, him_mem⟩

private lemma tightenSqrtStep_mem {uIm sx sy : DInt} {im sRe sIm : ℝ}
    (huIm : uIm.Mem im) (hsx : sx.Mem sRe) (hsy : sy.Mem sIm)
    (hprod : 2 * sRe * sIm = im) :
    (tightenSqrtStep uIm sx sy).1.Mem sRe ∧ (tightenSqrtStep uIm sx sy).2.Mem sIm := by
  dsimp only [tightenSqrtStep]
  have h2_mem : (DInt.ofNat 2).Mem (2 : ℝ) := by simpa using DInt.ofNat_mem 2
  have hsy' : (match dOptDiv uIm ((DInt.ofNat 2).mul sx) with
      | some t => sy.inter t | none => sy).Mem sIm := by
    cases h : dOptDiv uIm ((DInt.ofNat 2).mul sx) with
    | none => exact hsy
    | some t =>
      obtain ⟨hpos, ht⟩ := optDiv_mem h huIm (DInt.mul_mem h2_mem hsx)
      have heq : im / (2 * sRe) = sIm := by
        rw [← hprod, mul_div_cancel_left₀ _ hpos.ne']
      exact DInt.inter_mem hsy (heq ▸ ht)
  have hsx' : (match dOptDiv uIm ((DInt.ofNat 2).mul (match dOptDiv uIm ((DInt.ofNat 2).mul sx) with
      | some t => sy.inter t | none => sy)) with
      | some t => sx.inter t | none => sx).Mem sRe := by
    cases h : dOptDiv uIm ((DInt.ofNat 2).mul (match dOptDiv uIm ((DInt.ofNat 2).mul sx) with
        | some t => sy.inter t | none => sy)) with
    | none => exact hsx
    | some t =>
      obtain ⟨hpos, ht⟩ := optDiv_mem h huIm (DInt.mul_mem h2_mem hsy')
      have hsIm_ne : sIm ≠ 0 := by linarith
      have heq : im / (2 * sIm) = sRe := by
        rw [← hprod, show 2 * sRe * sIm / (2 * sIm) = sRe by field_simp [hsIm_ne]]
      exact DInt.inter_mem hsx (heq ▸ ht)
  exact ⟨hsx', hsy'⟩

theorem CDInt.optSqrtOneSubTop_mem {U S : CDInt} {u : ℂ}
    (heq : U.optSqrtOneSubTop = some S) (hu : U.Mem u)
    (him : 0 ≤ u.im) (hslit : 1 - u ∈ Complex.slitPlane) :
    S.Mem ((1 - u) ^ (1 / 2 : ℂ)) := by
  rw [CDInt.mem_iff] at hu
  dsimp only [CDInt.optSqrtOneSubTop, Bind.bind, Option.bind] at heq
  let two := DInt.ofNat 2
  let wRe := (DInt.ofNat 1).sub U.re
  let wIm := U.im.neg
  have h1_mem : (DInt.ofNat 1).Mem (1 : ℝ) := by simpa using DInt.ofNat_mem 1
  have h2_mem : two.Mem (2 : ℝ) := by simpa [two] using DInt.ofNat_mem 2
  have hw_mem : (CDInt.mk wRe wIm).Mem (1 - u) := by
    rw [CDInt.mem_iff]
    exact ⟨by simpa using DInt.sub_mem h1_mem hu.1, by simpa using DInt.neg_mem hu.2⟩
  cases hr : fastOptSqrt (wRe.sq.add wIm.sq) with
  | none => rw [hr] at heq; simp at heq
  | some r =>
    rw [hr] at heq; dsimp only at heq
    cases hxp : dOptDiv ((r.add wRe).clampNonneg) two with
    | none => rw [hxp] at heq; simp at heq
    | some xpDiv =>
      rw [hxp] at heq; dsimp only at heq
      cases hsx0 : fastOptSqrt xpDiv with
      | none => rw [hsx0] at heq; simp at heq
      | some sx0 =>
        rw [hsx0] at heq; dsimp only at heq
        cases hxm : dOptDiv ((r.sub wRe).clampNonneg) two with
        | none => rw [hxm] at heq; simp at heq
        | some xmDiv =>
          rw [hxm] at heq; dsimp only at heq
          cases hsy0 : fastOptSqrt xmDiv with
          | none => rw [hsy0] at heq; simp at heq
          | some sy0 =>
            rw [hsy0] at heq
            have hS : S = ⟨(tightenSqrtStep U.im (tightenSqrtStep U.im sx0 sy0).1
                (tightenSqrtStep U.im sx0 sy0).2).1,
              (tightenSqrtStep U.im (tightenSqrtStep U.im sx0 sy0).1
                (tightenSqrtStep U.im sx0 sy0).2).2.neg⟩ :=
              Option.some.inj (by simpa using heq.symm)
            have hr_mem : r.Mem ‖1 - u‖ := by
              have := (fastOptSqrt_mem hr (CDInt.normSq_mem hw_mem)).2
              rwa [Real.sqrt_sq (norm_nonneg _)] at this
            have hw_le := Complex.abs_re_le_norm (1 - u)
            have hxp_nn : 0 ≤ ‖1 - u‖ + (1 - u).re := by linarith [(abs_le.mp hw_le).1]
            have hxm_nn : 0 ≤ ‖1 - u‖ - (1 - u).re := by linarith [(abs_le.mp hw_le).2]
            rw [CDInt.mem_iff] at hw_mem
            have hxp_mem : (r.add wRe).clampNonneg.Mem (‖1 - u‖ + (1 - u).re) :=
              DInt.clampNonneg_mem (DInt.add_mem hr_mem hw_mem.1) hxp_nn
            have hxm_mem : (r.sub wRe).clampNonneg.Mem (‖1 - u‖ - (1 - u).re) :=
              DInt.clampNonneg_mem (DInt.sub_mem hr_mem hw_mem.1) hxm_nn
            have hsx0_mem : sx0.Mem (Real.sqrt ((‖1 - u‖ + (1 - u).re) / 2)) :=
              (fastOptSqrt_mem hsx0 (dOptDiv_mem hxp hxp_mem h2_mem).2).2
            have hsy0_mem : sy0.Mem (Real.sqrt ((‖1 - u‖ - (1 - u).re) / 2)) :=
              (fastOptSqrt_mem hsy0 (dOptDiv_mem hxm hxm_mem h2_mem).2).2
            have him_np : (1 - u).im ≤ 0 := by simp [him]
            have hcp := cpow_half_eq_of_im_nonpos hslit him_np
            have hsq : ((1 - u) ^ (1 / 2 : ℂ)) ^ 2 = 1 - u := by
              simpa [sq] using (Complex.cpow_nat_mul (1 - u) 2 (1 / 2 : ℂ)).symm
            have hprod : 2 * Real.sqrt ((‖1 - u‖ + (1 - u).re) / 2) *
                Real.sqrt ((‖1 - u‖ - (1 - u).re) / 2) = u.im := by
              have him_sq := congrArg Complex.im hsq
              rw [hcp, sq, Complex.mul_im] at him_sq
              simp only [Complex.sub_im, Complex.one_im, zero_sub] at him_sq
              linarith
            have ht1 := tightenSqrtStep_mem hu.2 hsx0_mem hsy0_mem hprod
            have ht2 := tightenSqrtStep_mem hu.2 ht1.1 ht1.2 hprod
            rw [hS, hcp, CDInt.mem_iff]
            exact ⟨ht2.1, by simpa using DInt.neg_mem ht2.2⟩

/-! ### Horner Polynomial Evaluation -/

/-- Horner real polynomial evaluation `∑ i, qs[i] * r ^ i`. -/
@[expose]
def evalRPoly (qs : List ℝ) (r : ℝ) : ℝ :=
  qs.foldr (fun q acc ↦ q + r * acc) 0

/-- Horner `DInt` polynomial evaluation. -/
@[expose]
def evalDPoly (qs : List DInt) (r : DInt) : DInt :=
  qs.foldr (fun q acc ↦ q.add (r.mul acc)) (DInt.ofNat 0)

/-- Horner complex polynomial evaluation `∑ i, (qs[i] : ℂ) * u ^ i`. -/
@[expose]
def evalCPoly (qs : List ℝ) (u : ℂ) : ℂ :=
  qs.foldr (fun q acc ↦ (q : ℂ) + u * acc) 0

/-- Horner `CDInt` complex polynomial evaluation with real `DInt` coefficients. -/
@[expose]
def evalCDPoly (qs : List DInt) (u : CDInt) : CDInt :=
  qs.foldr (fun q acc ↦ (CDInt.ofReal q).add (u.mul acc)) (CDInt.ofNat 0)

theorem evalDPoly_mem {qs : List DInt} {qr : List ℝ}
    (hqs : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qs qr)
    {rIv : DInt} {r : ℝ} (hr : rIv.Mem r) :
    (evalDPoly qs rIv).Mem (evalRPoly qr r) := by
  induction hqs with
  | nil => simpa [evalDPoly, evalRPoly] using DInt.ofNat_mem 0
  | cons hq _ ih =>
    simp only [evalDPoly, evalRPoly, List.foldr_cons]
    exact DInt.add_mem hq (DInt.mul_mem hr ih)

theorem evalCDPoly_mem {qs : List DInt} {qr : List ℝ}
    (hqs : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qs qr)
    {uIv : CDInt} {u : ℂ} (hu : uIv.Mem u) :
    (evalCDPoly qs uIv).Mem (evalCPoly qr u) := by
  induction hqs with
  | nil => simpa [evalCDPoly, evalCPoly] using CDInt.ofNat_mem 0
  | cons hq _ ih =>
    simp only [evalCDPoly, evalCPoly, List.foldr_cons]
    exact CDInt.add_mem (CDInt.ofReal_mem hq) (CDInt.mul_mem hu ih)

theorem evalCPoly_ofReal (qs : List ℝ) (r : ℝ) :
    evalCPoly qs (r : ℂ) = (evalRPoly qs r : ℂ) := by
  induction qs with
  | nil => simp [evalCPoly, evalRPoly]
  | cons q qs ih =>
    change (q : ℂ) + (r : ℂ) * evalCPoly qs (r : ℂ) = ((q + r * evalRPoly qs r : ℝ) : ℂ)
    rw [ih]; push_cast; rfl

theorem evalCPoly_conj (qs : List ℝ) (u : ℂ) :
    evalCPoly qs (starRingEnd ℂ u) = starRingEnd ℂ (evalCPoly qs u) := by
  induction qs with
  | nil => simp [evalCPoly]
  | cons q qs ih =>
    change (q : ℂ) + starRingEnd ℂ u * evalCPoly qs (starRingEnd ℂ u) =
      starRingEnd ℂ ((q : ℂ) + u * evalCPoly qs u)
    rw [ih, map_add, map_mul, Complex.conj_ofReal]

theorem differentiable_evalCPoly (qs : List ℝ) : Differentiable ℂ (evalCPoly qs) := by
  induction qs with
  | nil =>
    have h0 : evalCPoly [] = fun _ : ℂ ↦ (0 : ℂ) := rfl
    rw [h0]
    exact differentiable_const (0 : ℂ)
  | cons q qs ih =>
    have h1 : evalCPoly (q :: qs) = fun u : ℂ ↦ (q : ℂ) + u * evalCPoly qs u := rfl
    rw [h1]
    exact (differentiable_const (q : ℂ)).add (differentiable_id.mul ih)

end Papers.arxiv_1509_06139
