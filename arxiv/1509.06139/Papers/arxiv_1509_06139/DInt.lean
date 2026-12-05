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

public import Papers.arxiv_1509_06139.ImprovedBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certified Dyadic Interval Arithmetic (`2 ^ 60`) and Algebraic Recurrences

This module provides outward-rounded dyadic interval arithmetic (`DInt` at scale `2 ^ 60`) and
algebraic square-root recurrences needed for certified numerical bounds in Section 6
of Gittenberger and Gołębiewski (`arXiv:1509.06139v1`):

1. **Dyadic intervals `DInt`**: outward-rounded `add`, `sub`, `neg`, `mul`, `pow`, `optInv`,
   `optDiv`, `optSqrt`, and kernel-fast `fastOptSqrt` (`sqrtBitLoop`), `piDInt` from
   `Real.pi_gt_d20` and `Real.pi_lt_d20`, and `rho_mem_of_charPoly_signs`.
2. **Closed-form recurrences at `ρ`**: `lBounded_evalAt_rho_hh` and `lBounded_evalAt_rho_lt`.
3. **Iterated interval evaluators**: `sumIcoLen`, `prodIcoLen`, `rhoPowsList`, `optRangeList`,
   `evalLBoundedAux`, and `impRun` together with their membership specifications.

## Source correspondence

- Foundation for numerical evaluation of Table 1, Lemma 6,
  Lemma 7, and Lemma 8 (`arxiv_ver.tex:763-882`).
-/

public section

open PowerSeries Complex

namespace Papers.arxiv_1509_06139

/-! ### Fixed-Point Dyadic Interval Arithmetic (`2 ^ 60`) -/

/-- Dyadic denominator `2 ^ 60` for outward-rounded certified interval arithmetic. -/
@[expose]
def dScale : ℕ := 2 ^ 60

/-- Closed interval `[lo / 2^60, hi / 2^60]` represented by integer endpoints. -/
@[ext]
structure DInt where
  /-- Lower numerator (scaled by `2 ^ 60`). -/
  lo : ℤ
  /-- Upper numerator (scaled by `2 ^ 60`). -/
  hi : ℤ
  deriving DecidableEq

/-- Real membership `x ∈ [I.lo / 2^60, I.hi / 2^60]`. -/
def DInt.Mem (x : ℝ) (I : DInt) : Prop :=
  (I.lo : ℝ) / (dScale : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (dScale : ℝ)

theorem DInt.mem_iff {x : ℝ} {I : DInt} :
    I.Mem x ↔ (I.lo : ℝ) / (dScale : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (dScale : ℝ) := Iff.rfl

theorem dScale_def : dScale = 2 ^ 60 := rfl

private lemma dScale_pos_nat : 0 < dScale := by norm_num [dScale]

private lemma dScale_pos_real : (0 : ℝ) < (dScale : ℝ) := by
  exact_mod_cast dScale_pos_nat

/-- Floor division `⌊a / b⌋` for `b > 0`. -/
@[expose]
def fdivZ (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
@[expose]
def cdivZ (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

private lemma fdivZ_le_real (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((fdivZ a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbz : (b : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hb.ne'
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hid : (b : ℤ) * (a / (b : ℤ)) + a % (b : ℤ) = a := Int.mul_ediv_add_emod a (b : ℤ)
  have hmod : 0 ≤ a % (b : ℤ) := Int.emod_nonneg a hbz
  have hle : (b : ℤ) * fdivZ a b ≤ a := by dsimp [fdivZ]; omega
  rw [le_div_iff₀ hbr]
  have hle_r : (b : ℝ) * (fdivZ a b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
  linarith

private lemma real_le_cdivZ (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdivZ a b : ℤ) : ℝ) := by
  have h := fdivZ_le_real (-a) hb
  have hc : ((cdivZ a b : ℤ) : ℝ) = -((fdivZ (-a) b : ℤ) : ℝ) := by
    dsimp [cdivZ, fdivZ]; push_cast; ring
  rw [hc]
  push_cast at h
  rw [neg_div] at h
  linarith

/-- Integer interval `[n, n]`. -/
@[expose]
def DInt.ofNat (n : ℕ) : DInt :=
  ⟨(n : ℤ) * (dScale : ℤ), (n : ℤ) * (dScale : ℤ)⟩

/-- Rational fraction enclosure `num / den`. -/
@[expose]
def DInt.ofFrac (num : ℤ) (den : ℕ) : DInt :=
  ⟨fdivZ (num * (dScale : ℤ)) den, cdivZ (num * (dScale : ℤ)) den⟩

/-- Interval addition. -/
@[expose]
def DInt.add (A B : DInt) : DInt := ⟨A.lo + B.lo, A.hi + B.hi⟩

/-- Interval subtraction. -/
@[expose]
def DInt.sub (A B : DInt) : DInt := ⟨A.lo - B.hi, A.hi - B.lo⟩

/-- Interval negation. -/
@[expose]
def DInt.neg (A : DInt) : DInt := ⟨-A.hi, -A.lo⟩

/-- Interval multiplication with outward rounding. -/
@[expose]
def DInt.mul (A B : DInt) : DInt :=
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  ⟨fdivZ (min (min p1 p2) (min p3 p4)) dScale,
   cdivZ (max (max p1 p2) (max p3 p4)) dScale⟩

/-- Natural-number power of an interval. -/
@[expose]
def DInt.pow (A : DInt) : ℕ → DInt
  | 0 => DInt.ofNat 1
  | n + 1 => A.mul (A.pow n)

/-- Checked positive reciprocal `1 / B`. -/
@[expose]
def optInv (B : DInt) : Option DInt :=
  if 0 < B.lo ∧ B.lo ≤ B.hi then
    some ⟨fdivZ ((dScale : ℤ) * (dScale : ℤ)) B.hi.toNat,
          cdivZ ((dScale : ℤ) * (dScale : ℤ)) B.lo.toNat⟩
  else none

/-- Checked positive division `A / B`. -/
@[expose]
def optDiv (A B : DInt) : Option DInt :=
  (optInv B).map (A.mul ·)

/-- Checked nonnegative square root `√A`. -/
@[expose]
def optSqrt (A : DInt) : Option DInt :=
  if 0 ≤ A.lo ∧ A.lo ≤ A.hi then
    some ⟨(Nat.sqrt (A.lo.toNat * dScale) : ℤ),
          (Nat.sqrt (A.hi.toNat * dScale) + 1 : ℤ)⟩
  else none

theorem DInt.ofNat_mem (n : ℕ) : (DInt.ofNat n).Mem (n : ℝ) := by
  have hs : (dScale : ℝ) ≠ 0 := dScale_pos_real.ne'
  dsimp [DInt.Mem, DInt.ofNat]
  push_cast
  constructor <;> · rw [mul_div_cancel_right₀ _ hs]

theorem DInt.ofFrac_mem (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (DInt.ofFrac num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hs := dScale_pos_real
  have hd : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  dsimp [DInt.Mem, DInt.ofFrac]
  constructor
  · rw [div_le_div_iff₀ hs hd]
    have h := fdivZ_le_real (num * (dScale : ℤ)) hden
    have h1 := (le_div_iff₀ hd).mp h
    push_cast at h1
    linarith
  · rw [div_le_div_iff₀ hd hs]
    have h := real_le_cdivZ (num * (dScale : ℤ)) hden
    have h1 := (div_le_iff₀ hd).mp h
    push_cast at h1
    linarith

theorem DInt.add_mem {A B : DInt} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.add B).Mem (x + y) := by
  dsimp [DInt.Mem, DInt.add] at hx hy ⊢
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem DInt.sub_mem {A B : DInt} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.sub B).Mem (x - y) := by
  dsimp [DInt.Mem, DInt.sub] at hx hy ⊢
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem DInt.neg_mem {A : DInt} {x : ℝ} (hx : A.Mem x) :
    A.neg.Mem (-x) := by
  dsimp [DInt.Mem, DInt.neg] at hx ⊢
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private lemma mul_mem_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : ∀ t : ℝ, min (t * c) (t * d) ≤ t * y ∧ t * y ≤ max (t * c) (t * d) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ht),
             (mul_le_mul_of_nonneg_left hy.2 ht).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ht),
             (mul_le_mul_of_nonpos_left hy.1 ht).trans (le_max_left _ _)⟩
  rcases le_total 0 y with hy0 | hy0
  · refine ⟨?_, ?_⟩
    · exact ((min_le_left _ _).trans (h1 a).1).trans (mul_le_mul_of_nonneg_right hx.1 hy0)
    · exact (mul_le_mul_of_nonneg_right hx.2 hy0).trans ((h1 b).2.trans (le_max_right _ _))
  · refine ⟨?_, ?_⟩
    · exact ((min_le_right _ _).trans (h1 b).1).trans (mul_le_mul_of_nonpos_right hx.2 hy0)
    · exact (mul_le_mul_of_nonpos_right hx.1 hy0).trans ((h1 a).2.trans (le_max_left _ _))

theorem DInt.mul_mem {A B : DInt} {x y : ℝ} (hx : A.Mem x) (hy : B.Mem y) :
    (A.mul B).Mem (x * y) := by
  have hs := dScale_pos_real
  have hs_nn : 0 ≤ (dScale : ℝ) := hs.le
  have hs2_nn : 0 ≤ (dScale : ℝ) * (dScale : ℝ) := mul_nonneg hs_nn hs_nn
  have hm := mul_mem_bounds hx hy
  dsimp [DInt.Mem, DInt.mul]
  let p1 := A.lo * B.lo
  let p2 := A.lo * B.hi
  let p3 := A.hi * B.lo
  let p4 := A.hi * B.hi
  let m := min (min p1 p2) (min p3 p4)
  let M := max (max p1 p2) (max p3 p4)
  have hcast : ∀ u v : ℤ, ((u * v : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) =
      ((u : ℝ) / (dScale : ℝ)) * ((v : ℝ) / (dScale : ℝ)) := fun u v ↦ by
    push_cast; rw [div_mul_div_comm]
  have hm_le : ((m : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) ≤
      min (min ((A.lo : ℝ) / dScale * ((B.lo : ℝ) / dScale))
               ((A.lo : ℝ) / dScale * ((B.hi : ℝ) / dScale)))
          (min ((A.hi : ℝ) / dScale * ((B.lo : ℝ) / dScale))
               ((A.hi : ℝ) / dScale * ((B.hi : ℝ) / dScale))) := by
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)) hs2_nn
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)) hs2_nn
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)) hs2_nn
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)) hs2_nn
  have hM_ge : max (max ((A.lo : ℝ) / dScale * ((B.lo : ℝ) / dScale))
               ((A.lo : ℝ) / dScale * ((B.hi : ℝ) / dScale)))
          (max ((A.hi : ℝ) / dScale * ((B.lo : ℝ) / dScale))
               ((A.hi : ℝ) / dScale * ((B.hi : ℝ) / dScale))) ≤
      ((M : ℤ) : ℝ) / ((dScale : ℝ) * (dScale : ℝ)) := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)) hs2_nn
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)) hs2_nn
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)) hs2_nn
    · rw [← hcast]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)) hs2_nn
  constructor
  · have hf := div_le_div_of_nonneg_right (fdivZ_le_real m dScale_pos_nat) hs_nn
    rw [div_div] at hf
    exact hf.trans (hm_le.trans hm.1)
  · have hc := div_le_div_of_nonneg_right (real_le_cdivZ M dScale_pos_nat) hs_nn
    rw [div_div] at hc
    exact (hm.2.trans hM_ge).trans hc

theorem DInt.pow_mem {A : DInt} {x : ℝ} (hx : A.Mem x) (n : ℕ) :
    (A.pow n).Mem (x ^ n) := by
  induction n with
  | zero => simpa [DInt.pow] using DInt.ofNat_mem 1
  | succ n ih =>
    rw [pow_succ', DInt.pow]
    exact DInt.mul_mem hx ih

theorem optInv_mem {B I : DInt} {y : ℝ} (heq : optInv B = some I) (hy : B.Mem y) :
    0 < y ∧ I.Mem y⁻¹ := by
  dsimp only [optInv] at heq
  split_ifs at heq with hpos
  have hI : I = ⟨fdivZ ((dScale : ℤ) * (dScale : ℤ)) B.hi.toNat,
      cdivZ ((dScale : ℤ) * (dScale : ℤ)) B.lo.toNat⟩ := Option.some.inj heq.symm
  have hs := dScale_pos_real
  have hlo_pos : (0 : ℝ) < (B.lo : ℝ) := Int.cast_pos.mpr hpos.1
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hlo_pos hs) hy.1
  have hlo_nat : 0 < B.lo.toNat := by omega
  have hhi_nat : 0 < B.hi.toNat := by omega
  have hlo_cast : ((B.lo.toNat : ℕ) : ℝ) = (B.lo : ℝ) := by
    have : (B.lo.toNat : ℤ) = B.lo := by omega
    exact_mod_cast this
  have hhi_cast : ((B.hi.toNat : ℕ) : ℝ) = (B.hi : ℝ) := by
    have : (B.hi.toNat : ℤ) = B.hi := by omega
    exact_mod_cast this
  refine ⟨hy_pos, ?_⟩
  rw [hI]
  dsimp [DInt.Mem]
  constructor
  · have hf := div_le_div_of_nonneg_right
      (fdivZ_le_real ((dScale : ℤ) * (dScale : ℤ)) hhi_nat) hs.le
    rw [hhi_cast] at hf
    have hhi_pos : (0 : ℝ) < (B.hi : ℝ) := by exact_mod_cast (by omega : 0 < B.hi)
    have h1 : (dScale : ℝ) / (B.hi : ℝ) ≤ y⁻¹ := by
      rw [← inv_div]
      exact inv_anti₀ hy_pos hy.2
    have h2 : (((dScale : ℤ) * (dScale : ℤ) : ℤ) : ℝ) / (B.hi : ℝ) / (dScale : ℝ) =
        (dScale : ℝ) / (B.hi : ℝ) := by
      push_cast; field_simp [hs.ne', hhi_pos.ne']
    exact hf.trans (h2 ▸ h1)
  · have hc := div_le_div_of_nonneg_right
      (real_le_cdivZ ((dScale : ℤ) * (dScale : ℤ)) hlo_nat) hs.le
    rw [hlo_cast] at hc
    have h1 : y⁻¹ ≤ (dScale : ℝ) / (B.lo : ℝ) := by
      rw [← inv_div]
      exact inv_anti₀ (div_pos hlo_pos hs) hy.1
    have h2 : (((dScale : ℤ) * (dScale : ℤ) : ℤ) : ℝ) / (B.lo : ℝ) / (dScale : ℝ) =
        (dScale : ℝ) / (B.lo : ℝ) := by
      push_cast; field_simp [hs.ne', hlo_pos.ne']
    exact (h1.trans h2.symm.le).trans hc

theorem optDiv_mem {A B I : DInt} {x y : ℝ} (heq : optDiv A B = some I)
    (hx : A.Mem x) (hy : B.Mem y) : 0 < y ∧ I.Mem (x / y) := by
  dsimp only [optDiv] at heq
  cases hinv : optInv B with
  | none => rw [hinv] at heq; simp at heq
  | some Binv =>
    rw [hinv] at heq
    have hI : I = A.mul Binv := Option.some.inj (by simpa using heq.symm)
    obtain ⟨hy0, hBinv⟩ := optInv_mem hinv hy
    refine ⟨hy0, hI ▸ ?_⟩
    rw [div_eq_mul_inv]
    exact DInt.mul_mem hx hBinv

theorem optSqrt_mem {A I : DInt} {x : ℝ} (heq : optSqrt A = some I) (hx : A.Mem x) :
    0 ≤ x ∧ I.Mem (Real.sqrt x) := by
  dsimp only [optSqrt] at heq
  split_ifs at heq with hnn
  have hI : I = ⟨(Nat.sqrt (A.lo.toNat * dScale) : ℤ),
      (Nat.sqrt (A.hi.toNat * dScale) + 1 : ℤ)⟩ := Option.some.inj heq.symm
  have hs := dScale_pos_real
  have hlo_nn : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hnn.1
  have hx_nn : 0 ≤ x := (div_nonneg hlo_nn hs.le).trans hx.1
  have hlo_cast : ((A.lo.toNat : ℕ) : ℝ) = (A.lo : ℝ) := by
    have : (A.lo.toNat : ℤ) = A.lo := by omega
    exact_mod_cast this
  have hhi_cast : ((A.hi.toNat : ℕ) : ℝ) = (A.hi : ℝ) := by
    have : (A.hi.toNat : ℤ) = A.hi := by omega
    exact_mod_cast this
  refine ⟨hx_nn, ?_⟩
  rw [hI]
  dsimp [DInt.Mem]
  push_cast
  constructor
  · have hnat : Nat.sqrt (A.lo.toNat * dScale) * Nat.sqrt (A.lo.toNat * dScale) ≤
        A.lo.toNat * dScale := Nat.sqrt_le _
    have hr : ((Nat.sqrt (A.lo.toNat * dScale) : ℕ) : ℝ) ^ 2 ≤ (A.lo : ℝ) * (dScale : ℝ) := by
      rw [sq, ← hlo_cast]
      exact_mod_cast hnat
    have hsq : (((Nat.sqrt (A.lo.toNat * dScale) : ℕ) : ℝ) / (dScale : ℝ)) ^ 2 ≤ x := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]
      have h1 : (A.lo : ℝ) * (dScale : ℝ) ≤ x * (dScale : ℝ) ^ 2 := by
        have hx1 := (div_le_iff₀ hs).mp hx.1
        nlinarith [hs]
      exact hr.trans h1
    exact Real.le_sqrt_of_sq_le hsq
  · have hnat : A.hi.toNat * dScale <
        (Nat.sqrt (A.hi.toNat * dScale) + 1) * (Nat.sqrt (A.hi.toNat * dScale) + 1) :=
      Nat.lt_succ_sqrt _
    have hr : (A.hi : ℝ) * (dScale : ℝ) <
        (((Nat.sqrt (A.hi.toNat * dScale) : ℕ) : ℝ) + 1) ^ 2 := by
      rw [sq, ← hhi_cast]
      exact_mod_cast hnat
    have hsq : x < ((((Nat.sqrt (A.hi.toNat * dScale) : ℕ) : ℝ) + 1) / (dScale : ℝ)) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hs)]
      have h2 : x * (dScale : ℝ) ^ 2 ≤ (A.hi : ℝ) * (dScale : ℝ) := by
        have hx2 := (le_div_iff₀ hs).mp hx.2
        nlinarith [hs]
      exact h2.trans_lt hr
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq.le⟩)

/-- Structurally recursive `b`-bit binary search step for integer square root `⌊√n⌋`. -/
@[expose]
def sqrtBitLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc =>
    let cand := acc + Nat.shiftLeft 1 b
    if cand * cand ≤ n then sqrtBitLoop n b cand else sqrtBitLoop n b acc

private lemma sqrtBitLoop_spec (n b acc : ℕ)
    (hlo : acc * acc ≤ n) (hhi : n < (acc + 2 ^ b) * (acc + 2 ^ b)) :
    sqrtBitLoop n b acc * sqrtBitLoop n b acc ≤ n ∧
      n < (sqrtBitLoop n b acc + 1) * (sqrtBitLoop n b acc + 1) := by
  induction b generalizing acc with
  | zero => simpa [sqrtBitLoop] using ⟨hlo, hhi⟩
  | succ b ih =>
    dsimp only [sqrtBitLoop]
    have hsh : Nat.shiftLeft 1 b = 2 ^ b := by simp [Nat.shiftLeft_eq]
    rw [hsh]
    split_ifs with hle
    · refine ih (acc + 2 ^ b) hle ?_
      rwa [add_assoc, ← two_mul, ← pow_succ']
    · exact ih acc hlo (lt_of_not_ge hle)

/-- Kernel-fast structurally recursive square root interval `√A` (using `66`-bit binary search
for `nHi < 2 ^ 132`, avoiding well-founded `Nat.sqrt` reduction overhead in `decide`). -/
@[expose]
def fastOptSqrt (A : DInt) : Option DInt :=
  if 0 ≤ A.lo ∧ A.lo ≤ A.hi then
    let nLo := A.lo.toNat * dScale
    let nHi := A.hi.toNat * dScale
    if nHi < 2 ^ 132 then
      some ⟨(sqrtBitLoop nLo 66 0 : ℤ), (sqrtBitLoop nHi 66 0 + 1 : ℤ)⟩
    else none
  else none

theorem fastOptSqrt_mem {A I : DInt} {x : ℝ} (heq : fastOptSqrt A = some I) (hx : A.Mem x) :
    0 ≤ x ∧ I.Mem (Real.sqrt x) := by
  rw [DInt.mem_iff] at hx ⊢
  dsimp only [fastOptSqrt] at heq
  split_ifs at heq with hnn hlt
  have hI : I = ⟨(sqrtBitLoop (A.lo.toNat * dScale) 66 0 : ℤ),
      (sqrtBitLoop (A.hi.toNat * dScale) 66 0 + 1 : ℤ)⟩ := Option.some.inj heq.symm
  have hs := dScale_pos_real
  have hlo_nn : (0 : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hnn.1
  have hx_nn : 0 ≤ x := (div_nonneg hlo_nn hs.le).trans hx.1
  have hlo_cast : ((A.lo.toNat : ℕ) : ℝ) = (A.lo : ℝ) := by
    have : (A.lo.toNat : ℤ) = A.lo := by omega
    exact_mod_cast this
  have hhi_cast : ((A.hi.toNat : ℕ) : ℝ) = (A.hi : ℝ) := by
    have : (A.hi.toNat : ℤ) = A.hi := by omega
    exact_mod_cast this
  have hlo_lt : A.lo.toNat * dScale < 2 ^ 132 := by
    have hnat : A.lo.toNat ≤ A.hi.toNat := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right dScale hnat) hlt
  have hspec_lo := sqrtBitLoop_spec (A.lo.toNat * dScale) 66 0 (Nat.zero_le _) (by
    simpa using hlo_lt)
  have hspec_hi := sqrtBitLoop_spec (A.hi.toNat * dScale) 66 0 (Nat.zero_le _) (by
    simpa using hlt)
  refine ⟨hx_nn, ?_⟩
  rw [hI]
  push_cast
  constructor
  · have hr : ((sqrtBitLoop (A.lo.toNat * dScale) 66 0 : ℕ) : ℝ) ^ 2 ≤
        (A.lo : ℝ) * (dScale : ℝ) := by
      rw [sq, ← hlo_cast]
      exact_mod_cast hspec_lo.1
    have hsq : (((sqrtBitLoop (A.lo.toNat * dScale) 66 0 : ℕ) : ℝ) / (dScale : ℝ)) ^ 2 ≤ x := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]
      have hx1 := (div_le_iff₀ hs).mp hx.1
      nlinarith [hs]
    exact Real.le_sqrt_of_sq_le hsq
  · have hr : (A.hi : ℝ) * (dScale : ℝ) <
        (((sqrtBitLoop (A.hi.toNat * dScale) 66 0 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [sq, ← hhi_cast]
      exact_mod_cast hspec_hi.2
    have hsq : x <
        ((((sqrtBitLoop (A.hi.toNat * dScale) 66 0 : ℕ) : ℝ) + 1) / (dScale : ℝ)) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hs)]
      have hx2 := (le_div_iff₀ hs).mp hx.2
      nlinarith [hs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq.le⟩

/-- Certified enclosure for `Real.pi` from `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
@[expose]
def piDInt : DInt :=
  DInt.mk
    (fdivZ (314159265358979323846 * (dScale : ℤ)) (10 ^ 20))
    (cdivZ (314159265358979323847 * (dScale : ℤ)) (10 ^ 20))

theorem piDInt_mem : piDInt.Mem Real.pi := by
  have hs := dScale_pos_real
  have h10 : (0 : ℕ) < 10 ^ 20 := by positivity
  have h10r : (0 : ℝ) < ((10 ^ 20 : ℕ) : ℝ) := Nat.cast_pos.mpr h10
  have hgt : ((314159265358979323846 : ℤ) : ℝ) / ((10 ^ 20 : ℕ) : ℝ) < Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    exact this
  have hlt : Real.pi < ((314159265358979323847 : ℤ) : ℝ) / ((10 ^ 20 : ℕ) : ℝ) := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    exact this
  have hlo := (DInt.ofFrac_mem 314159265358979323846 h10).1
  have hhi := (DInt.ofFrac_mem 314159265358979323847 h10).2
  dsimp [DInt.Mem, piDInt] at hlo hhi ⊢
  exact ⟨hlo.trans hgt.le, hlt.le.trans hhi⟩

/-- Certifies `rho w ∈ DInt.mk lo hi` by checking `charPoly w` has opposite signs at `lo / 2^60`
and `hi / 2^60`. -/
theorem rho_mem_of_charPoly_signs (w : SizeWeights) [IsAdmissible w] {lo hi : ℤ}
    (hlo0 : 0 < lo) (hlo_hi : lo ≤ hi) (hhi1 : hi < (dScale : ℤ))
    (hpos : 0 < charPoly w ((lo : ℝ) / (dScale : ℝ)))
    (hneg : charPoly w ((hi : ℝ) / (dScale : ℝ)) < 0) :
    (DInt.mk lo hi).Mem (rho w) := by
  have hs := dScale_pos_real
  have hlo_r : 0 < (lo : ℝ) / (dScale : ℝ) := div_pos (Int.cast_pos.mpr hlo0) hs
  have hhi_r : (hi : ℝ) / (dScale : ℝ) < 1 := by
    rw [div_lt_one hs]
    exact_mod_cast hhi1
  have hhi0 : 0 ≤ (hi : ℝ) / (dScale : ℝ) :=
    div_nonneg (by exact_mod_cast (hlo0.le.trans hlo_hi)) hs.le
  have hlo1 : (lo : ℝ) / (dScale : ℝ) ≤ 1 := by
    have hle_lh : (lo : ℝ) / (dScale : ℝ) ≤ (hi : ℝ) / (dScale : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hlo_hi) hs.le
    exact (hle_lh.trans_lt hhi_r).le
  have hle : (lo : ℝ) / (dScale : ℝ) ≤ rho w := by
    by_contra hlt
    rw [not_le] at hlt
    have := charPoly_neg_of_rho_lt hlt hlo1
    linarith
  have hge : rho w ≤ (hi : ℝ) / (dScale : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    have := charPoly_pos_of_lt_rho hhi0 hlt
    linarith
  exact ⟨hle, hge⟩

/-! ### Closed-Form Square-Root Equations for `L_m^{(h)}(ρ)` -/

private lemma lBounded_evalAt_rho_eq (w : SizeWeights) [IsAdmissible w] (h m : ℕ) :
    (lBoundedSeries w h m).evalAt (rho w) =
      (∑ j ∈ Finset.range (min m h), (rho w) ^ (w.a + w.b * j)) +
        (rho w) ^ w.c * (lBoundedSeries w h (min (m + 1) h)).evalAt (rho w) +
        (rho w) ^ w.d * ((lBoundedSeries w h m).evalAt (rho w)) ^ 2 := by
  have hz : ‖(rho w : ℂ)‖ < rhoBounded w h := by
    rw [Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
    exact rho_lt_rhoBounded_any w h
  have heq := lBoundedSeries_evalAt_eq w h m hz
  rw [evalAt_varBoundedSeries, evalAt_complex_ofReal, evalAt_complex_ofReal] at heq
  apply Complex.ofReal_inj.mp
  push_cast
  exact_mod_cast heq

theorem lBounded_evalAt_rho_hh (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ) :
    0 ≤ (1 - (rho w) ^ w.c) ^ 2 -
        4 * (rho w) ^ w.d * (∑ j ∈ Finset.range h, (rho w) ^ (w.a + w.b * j)) ∧
      (lBoundedSeries w h h).evalAt (rho w) =
        ((1 - (rho w) ^ w.c) -
          Real.sqrt ((1 - (rho w) ^ w.c) ^ 2 -
            4 * (rho w) ^ w.d * (∑ j ∈ Finset.range h, (rho w) ^ (w.a + w.b * j)))) /
          (2 * (rho w) ^ w.d) := by
  let L := (lBoundedSeries w h h).evalAt (rho w)
  let V := ∑ j ∈ Finset.range h, (rho w) ^ (w.a + w.b * j)
  have heq := lBounded_evalAt_rho_eq w h h
  simp only [min_self, show min (h + 1) h = h by omega] at heq
  have hlt_a := lBoundedSeries_evalAt_rho_lt_aInf w h h
  have hrd : 0 < (rho w) ^ w.d := pow_pos (rho_pos w) w.d
  have h1c_pos : 0 < 1 - (rho w) ^ w.c - 2 * (rho w) ^ w.d * L := by
    have h2 : 2 * (rho w) ^ w.d * aInf w = 1 - (rho w) ^ w.c := two_mul_rho_d_aInf w
    nlinarith
  have hsq : (1 - (rho w) ^ w.c - 2 * (rho w) ^ w.d * L) ^ 2 =
      (1 - (rho w) ^ w.c) ^ 2 - 4 * (rho w) ^ w.d * V := by
    have hV : V = L - (rho w) ^ w.c * L - (rho w) ^ w.d * L ^ 2 := by linarith [heq]
    rw [hV]; ring
  refine ⟨hsq ▸ sq_nonneg _, ?_⟩
  have hsqrt : Real.sqrt ((1 - (rho w) ^ w.c) ^ 2 - 4 * (rho w) ^ w.d * V) =
      1 - (rho w) ^ w.c - 2 * (rho w) ^ w.d * L := by
    rw [← hsq, Real.sqrt_sq h1c_pos.le]
  rw [hsqrt]
  field_simp [hrd.ne']
  ring

theorem lBounded_evalAt_rho_lt (w : SizeWeights) [hw : IsAdmissible w] {h m : ℕ} (hm : m < h) :
    0 ≤ 1 - 4 * (rho w) ^ w.d *
        ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
          (rho w) ^ w.c * (lBoundedSeries w h (m + 1)).evalAt (rho w)) ∧
      (lBoundedSeries w h m).evalAt (rho w) =
        (1 - Real.sqrt (1 - 4 * (rho w) ^ w.d *
            ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
              (rho w) ^ w.c * (lBoundedSeries w h (m + 1)).evalAt (rho w)))) /
          (2 * (rho w) ^ w.d) := by
  let L := (lBoundedSeries w h m).evalAt (rho w)
  let Lnext := (lBoundedSeries w h (m + 1)).evalAt (rho w)
  let rhs := (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * Lnext
  have heq := lBounded_evalAt_rho_eq w h m
  rw [min_eq_left hm.le, min_eq_left (Nat.succ_le_of_lt hm), Nat.succ_eq_add_one] at heq
  have hlt_a := lBoundedSeries_evalAt_rho_lt_aInf w h m
  have hrd : 0 < (rho w) ^ w.d := pow_pos (rho_pos w) w.d
  have hrc : 0 < (rho w) ^ w.c := pow_pos (rho_pos w) w.c
  have h1_pos : 0 < 1 - 2 * (rho w) ^ w.d * L := by
    have h2 : 2 * (rho w) ^ w.d * aInf w = 1 - (rho w) ^ w.c := two_mul_rho_d_aInf w
    nlinarith
  have hsq : (1 - 2 * (rho w) ^ w.d * L) ^ 2 = 1 - 4 * (rho w) ^ w.d * rhs := by
    have hrhs : rhs = L - (rho w) ^ w.d * L ^ 2 := by dsimp [rhs, L, Lnext]; linarith [heq]
    rw [hrhs]; ring
  refine ⟨hsq ▸ sq_nonneg _, ?_⟩
  have hsqrt : Real.sqrt (1 - 4 * (rho w) ^ w.d * rhs) = 1 - 2 * (rho w) ^ w.d * L := by
    rw [← hsq, Real.sqrt_sq h1_pos.le]
  rw [hsqrt]
  field_simp [hrd.ne']
  ring

/-! ### Iterated Interval Helpers for Sums, Products, Powers, and Recurrences -/

/-- Interval enclosure for `∑ i ∈ Finset.Ico m (m + k), f i`. -/
@[expose]
def sumIcoLen (m k : ℕ) (f : ℕ → DInt) : DInt :=
  match k with
  | 0 => DInt.ofNat 0
  | k + 1 => (f m).add (sumIcoLen (m + 1) k f)

/-- Interval enclosure for `∏ i ∈ Finset.Ico m (m + k), f i`. -/
@[expose]
def prodIcoLen (m k : ℕ) (f : ℕ → DInt) : DInt :=
  match k with
  | 0 => DInt.ofNat 1
  | k + 1 => (f m).mul (prodIcoLen (m + 1) k f)

theorem sumIcoLen_mem {m k : ℕ} {f : ℕ → DInt} {g : ℕ → ℝ}
    (hf : ∀ i : ℕ, m ≤ i → i < m + k → (f i).Mem (g i)) :
    (sumIcoLen m k f).Mem (∑ i ∈ Finset.Ico m (m + k), g i) := by
  induction k generalizing m with
  | zero => simpa [sumIcoLen] using DInt.ofNat_mem 0
  | succ k ih =>
    rw [sumIcoLen, Finset.sum_eq_sum_Ico_succ_bot (by omega : m < m + (k + 1))]
    refine DInt.add_mem (hf m (le_refl m) (by omega)) ?_
    rw [show m + (k + 1) = (m + 1) + k by omega]
    exact ih (m := m + 1) fun i hi1 hi2 ↦ hf i (by omega) (by omega)

theorem prodIcoLen_mem {m k : ℕ} {f : ℕ → DInt} {g : ℕ → ℝ}
    (hf : ∀ i : ℕ, m ≤ i → i < m + k → (f i).Mem (g i)) :
    (prodIcoLen m k f).Mem (∏ i ∈ Finset.Ico m (m + k), g i) := by
  induction k generalizing m with
  | zero => simpa [prodIcoLen] using DInt.ofNat_mem 1
  | succ k ih =>
    rw [prodIcoLen, Finset.prod_eq_prod_Ico_succ_bot (by omega : m < m + (k + 1))]
    refine DInt.mul_mem (hf m (le_refl m) (by omega)) ?_
    rw [show m + (k + 1) = (m + 1) + k by omega]
    exact ih (m := m + 1) fun i hi1 hi2 ↦ hf i (by omega) (by omega)

/-- Precomputed list of dyadic enclosures `[I^0, I^1, ..., I^(n-1)]`. -/
@[expose]
def rhoPowsList (rhoIv : DInt) (n : ℕ) : List DInt :=
  match n with
  | 0 => []
  | k + 1 =>
    let rest := rhoPowsList rhoIv k
    rest ++ [match rest.getLast? with | none => DInt.ofNat 1 | some prev => rhoIv.mul prev]

private lemma rhoPowsList_length (rhoIv : DInt) (n : ℕ) : (rhoPowsList rhoIv n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rhoPowsList, ih]

theorem rhoPowsList_getD_mem {rhoIv : DInt} {r : ℝ} (hr : rhoIv.Mem r) :
    ∀ {n k : ℕ}, k < n → ((rhoPowsList rhoIv n).getD k (DInt.ofNat 0)).Mem (r ^ k) := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have hlen : (rhoPowsList rhoIv n).length = n := rhoPowsList_length rhoIv n
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | hkn
    · dsimp only [rhoPowsList]
      have hget : ((rhoPowsList rhoIv n ++
          [match (rhoPowsList rhoIv n).getLast? with
           | none => DInt.ofNat 1 | some prev => rhoIv.mul prev]).getD k (DInt.ofNat 0)) =
          (rhoPowsList rhoIv n).getD k (DInt.ofNat 0) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
      rw [hget]
      exact ih hlt
    · subst hkn
      dsimp only [rhoPowsList]
      have hget : ((rhoPowsList rhoIv k ++
          [match (rhoPowsList rhoIv k).getLast? with
           | none => DInt.ofNat 1 | some prev => rhoIv.mul prev]).getD k (DInt.ofNat 0)) =
          match (rhoPowsList rhoIv k).getLast? with
          | none => DInt.ofNat 1 | some prev => rhoIv.mul prev := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [hget]
      cases k with
      | zero =>
        simp only [rhoPowsList, List.getLast?_nil, pow_zero]
        simpa [Nat.cast_one] using DInt.ofNat_mem 1
      | succ m =>
        have hlen' : (rhoPowsList rhoIv (m + 1)).length = m + 1 := rhoPowsList_length _ _
        have hlt' : m < (rhoPowsList rhoIv (m + 1)).length := by omega
        have hlast : (rhoPowsList rhoIv (m + 1)).getLast? =
            some ((rhoPowsList rhoIv (m + 1)).getD m (DInt.ofNat 0)) := by
          rw [List.getLast?_eq_getElem?, hlen', Nat.add_sub_cancel,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
          rfl
        rw [hlast, pow_succ']
        exact DInt.mul_mem hr (ih (Nat.lt_succ_self m))

/-- Backward recurrence step computing `L_m^{(h)}(ρ)` from `L_{m+1}^{(h)}(ρ)`. -/
@[expose]
def evalLBoundedStep (a b c d : ℕ) (pows : ℕ → DInt) (m : ℕ) (lNext : DInt) :
    Option DInt := do
  let twoRd := (DInt.ofNat 2).mul (pows d)
  let fourRd := (DInt.ofNat 4).mul (pows d)
  let one := DInt.ofNat 1
  let vm := sumIcoLen 0 m fun j ↦ pows (a + b * j)
  let rhs := vm.add ((pows c).mul lNext)
  let sq ← fastOptSqrt (one.sub (fourRd.mul rhs))
  optDiv (one.sub sq) twoRd

/-- Backward interval evaluation of `L_0^{(h)}(ρ), ..., L_m^{(h)}(ρ)` from `L_m^{(h)}(ρ)`. -/
@[expose]
def evalLBoundedAux (a b c d : ℕ) (pows : ℕ → DInt) :
    ℕ → DInt → Option (List DInt)
  | 0, l0 => pure [l0]
  | m + 1, lNext => do
    let lm ← evalLBoundedStep a b c d pows m lNext
    let rest ← evalLBoundedAux a b c d pows m lm
    pure (rest ++ [lNext])

/-- Evaluates an `Option DInt` function across `0, ..., n - 1` into a list. -/
@[expose]
def optRangeList : ℕ → (ℕ → Option DInt) → Option (List DInt)
  | 0, _ => some []
  | n + 1, f => do
    let rest ← optRangeList n f
    let x ← f n
    pure (rest ++ [x])

theorem optRangeList_spec {n : ℕ} {f : ℕ → Option DInt} {xs : List DInt}
    (h : optRangeList n f = some xs) :
    xs.length = n ∧ ∀ i : ℕ, i < n → ∃ x, f i = some x ∧ xs.getD i (DInt.ofNat 0) = x := by
  induction n generalizing xs with
  | zero =>
    simp only [optRangeList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    dsimp only [optRangeList, Bind.bind, Option.bind] at h
    cases hr : optRangeList n f with
    | none => rw [hr] at h; simp at h
    | some rest =>
      rw [hr] at h
      dsimp only at h
      cases hx : f n with
      | none => rw [hx] at h; simp at h
      | some x =>
        rw [hx] at h
        have hxs : xs = rest ++ [x] := Option.some.inj (by simpa using h.symm)
        obtain ⟨hlen, hrest⟩ := ih hr
        subst hxs
        refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
        · obtain ⟨y, hy, hget⟩ := hrest i hlt
          refine ⟨y, hy, ?_⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          simpa [List.getD_eq_getElem?_getD] using hget
        · refine ⟨x, hx, ?_⟩
          simp [List.getD_eq_getElem?_getD, hlen]

theorem evalLBoundedAux_spec (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ)
    (pows : ℕ → DInt) (hpows : ∀ k ≤ w.a + w.b * h + w.c + w.d + 2, (pows k).Mem ((rho w) ^ k))
    {m : ℕ} (hm : m ≤ h) {lm : DInt}
    (hlm : lm.Mem ((lBoundedSeries w h m).evalAt (rho w))) {xs : List DInt}
    (haux : evalLBoundedAux w.a w.b w.c w.d pows m lm = some xs) :
    xs.length = m + 1 ∧
      ∀ i ≤ m, (xs.getD i (DInt.ofNat 0)).Mem ((lBoundedSeries w h i).evalAt (rho w)) := by
  induction m generalizing lm xs with
  | zero =>
    simp only [evalLBoundedAux, pure, Option.some.injEq] at haux
    subst haux
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using hlm
  | succ m ih =>
    dsimp only [evalLBoundedAux, Bind.bind, Option.bind] at haux
    cases hs : evalLBoundedStep w.a w.b w.c w.d pows m lm with
    | none => rw [hs] at haux; simp at haux
    | some lprev =>
      rw [hs] at haux
      dsimp only at haux
      cases hr : evalLBoundedAux w.a w.b w.c w.d pows m lprev with
      | none => rw [hr] at haux; simp at haux
      | some rest =>
        rw [hr] at haux
        have hxs : xs = rest ++ [lm] := Option.some.inj (by simpa using haux.symm)
        have hm_lt : m < h := by omega
        have hlprev : lprev.Mem ((lBoundedSeries w h m).evalAt (rho w)) := by
          dsimp only [evalLBoundedStep, Bind.bind, Option.bind] at hs
          let vm := sumIcoLen 0 m fun j ↦ pows (w.a + w.b * j)
          let rhs := vm.add ((pows w.c).mul lm)
          let disc := (DInt.ofNat 1).sub (((DInt.ofNat 4).mul (pows w.d)).mul rhs)
          have hs' : Option.bind (fastOptSqrt disc)
              (fun sq ↦ optDiv ((DInt.ofNat 1).sub sq) ((DInt.ofNat 2).mul (pows w.d))) =
              some lprev := hs
          cases hsq : fastOptSqrt disc with
          | none => rw [hsq] at hs'; simp at hs'
          | some sq =>
            rw [hsq] at hs'
            simp only [Option.bind_some] at hs'
            have hvm : vm.Mem (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) := by
              have h1 := sumIcoLen_mem (m := 0) (k := m)
                (f := fun j ↦ pows (w.a + w.b * j)) (g := fun j ↦ (rho w) ^ (w.a + w.b * j))
                fun i _ hi2 ↦ hpows _ (by
                  have := Nat.mul_le_mul_left w.b (by omega : i ≤ h); omega)
              simpa using h1
            have hrhs : rhs.Mem ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
                (rho w) ^ w.c * (lBoundedSeries w h (m + 1)).evalAt (rho w)) :=
              DInt.add_mem hvm (DInt.mul_mem (hpows w.c (by omega)) hlm)
            have h1_mem : (DInt.ofNat 1).Mem (1 : ℝ) := by simpa using DInt.ofNat_mem 1
            have h2_mem : (DInt.ofNat 2).Mem (2 : ℝ) := by simpa using DInt.ofNat_mem 2
            have h4_mem : (DInt.ofNat 4).Mem (4 : ℝ) := by simpa using DInt.ofNat_mem 4
            have hdisc : disc.Mem (1 - 4 * (rho w) ^ w.d *
                ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
                  (rho w) ^ w.c * (lBoundedSeries w h (m + 1)).evalAt (rho w))) :=
              DInt.sub_mem h1_mem (DInt.mul_mem (DInt.mul_mem h4_mem (hpows w.d (by omega))) hrhs)
            have hsq_mem := (fastOptSqrt_mem hsq hdisc).2
            have hdiv := optDiv_mem hs'
              (DInt.sub_mem h1_mem hsq_mem)
              (DInt.mul_mem h2_mem (hpows w.d (by omega)))
            rw [(lBounded_evalAt_rho_lt w hm_lt).2]
            exact hdiv.2
        obtain ⟨hlen, hrest⟩ := ih hm_lt.le hlprev hr
        subst hxs
        refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le hi with hlt | rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
          simpa [List.getD_eq_getElem?_getD] using hrest i (Nat.lt_succ_iff.mp hlt)
        · simpa [List.getD_eq_getElem?_getD, hlen] using hlm

/-- Backward interval evaluation of Section 5 improved Puiseux recurrences `(c_m, d_m)` for
`k` steps down from `M`. -/
@[expose]
def impRun (a b c d : ℕ) (pows : ℕ → DInt) (M : ℕ) (cM dM : DInt) :
    ℕ → Option (DInt × DInt)
  | 0 => pure (cM, dM)
  | k + 1 => do
    let (cNext, dNext) ← impRun a b c d pows M cM dM k
    let m := M - (k + 1)
    let vm := sumIcoLen 0 m fun j ↦ pows (a + b * j)
    let ga := vm.add ((pows c).mul cNext)
    let sq ← fastOptSqrt ((DInt.ofNat 1).sub (((DInt.ofNat 4).mul (pows d)).mul ga))
    let cm ← optDiv ((DInt.ofNat 1).sub sq) ((DInt.ofNat 2).mul (pows d))
    let dm ← optDiv ((pows c).mul dNext) sq
    pure (cm, dm)

theorem impRun_spec (w : SizeWeights) [hw : IsAdmissible w] (M : ℕ)
    (pows : ℕ → DInt) (hpows : ∀ k ≤ w.a + w.b * M + w.c + w.d + 2, (pows k).Mem ((rho w) ^ k))
    (cRec dRec : ℕ → ℝ)
    (hcStep : ∀ m < M, cRec m = (1 - Real.sqrt (1 - 4 * (rho w) ^ w.d *
        ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * cRec (m + 1)))) /
      (2 * (rho w) ^ w.d))
    (hdStep : ∀ m < M, dRec m = (rho w) ^ w.c * dRec (m + 1) /
      Real.sqrt (1 - 4 * (rho w) ^ w.d *
        ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) + (rho w) ^ w.c * cRec (m + 1))))
    {cM dM : DInt} (hcM : cM.Mem (cRec M)) (hdM : dM.Mem (dRec M)) :
    ∀ k ≤ M, ∀ p : DInt × DInt,
      impRun w.a w.b w.c w.d pows M cM dM k = some p →
        p.1.Mem (cRec (M - k)) ∧ p.2.Mem (dRec (M - k)) := by
  intro k
  induction k with
  | zero =>
    intro _ p hp
    simp only [impRun, pure, Option.some.injEq] at hp
    subst hp; simpa using ⟨hcM, hdM⟩
  | succ k ih =>
    intro hk p hp
    dsimp only [impRun, Bind.bind, Option.bind] at hp
    cases hnext : impRun w.a w.b w.c w.d pows M cM dM k with
    | none => rw [hnext] at hp; simp at hp
    | some q =>
      rw [hnext] at hp
      dsimp only at hp
      obtain ⟨hcN, hdN⟩ := ih (by omega) q hnext
      have hm_lt : M - (k + 1) < M := by omega
      have hsucc : M - k = (M - (k + 1)) + 1 := by omega
      rw [hsucc] at hcN hdN
      let m := M - (k + 1)
      let vm := sumIcoLen 0 m fun j ↦ pows (w.a + w.b * j)
      let ga := vm.add ((pows w.c).mul q.1)
      let disc := (DInt.ofNat 1).sub (((DInt.ofNat 4).mul (pows w.d)).mul ga)
      have hp' : Option.bind (fastOptSqrt disc) (fun sq ↦
          Option.bind (optDiv ((DInt.ofNat 1).sub sq) ((DInt.ofNat 2).mul (pows w.d)))
            (fun cm ↦ Option.bind (optDiv ((pows w.c).mul q.2) sq)
              (fun dm ↦ pure (cm, dm)))) = some p := hp
      cases hsq : fastOptSqrt disc with
      | none => rw [hsq] at hp'; simp at hp'
      | some sq =>
        rw [hsq] at hp'
        simp only [Option.bind_some] at hp'
        have hvm : vm.Mem (∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) := by
          have h1 := sumIcoLen_mem (m := 0) (k := m)
            (f := fun j ↦ pows (w.a + w.b * j)) (g := fun j ↦ (rho w) ^ (w.a + w.b * j))
            fun i _ hi2 ↦ hpows _ (by
              have := Nat.mul_le_mul_left w.b (by omega : i ≤ M); omega)
          simpa using h1
        have hga : ga.Mem ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
            (rho w) ^ w.c * cRec (m + 1)) :=
          DInt.add_mem hvm (DInt.mul_mem (hpows w.c (by omega)) hcN)
        have h1_mem : (DInt.ofNat 1).Mem (1 : ℝ) := by simpa using DInt.ofNat_mem 1
        have h2_mem : (DInt.ofNat 2).Mem (2 : ℝ) := by simpa using DInt.ofNat_mem 2
        have h4_mem : (DInt.ofNat 4).Mem (4 : ℝ) := by simpa using DInt.ofNat_mem 4
        have hdisc : disc.Mem (1 - 4 * (rho w) ^ w.d *
            ((∑ j ∈ Finset.range m, (rho w) ^ (w.a + w.b * j)) +
              (rho w) ^ w.c * cRec (m + 1))) :=
          DInt.sub_mem h1_mem
            (DInt.mul_mem (DInt.mul_mem h4_mem (hpows w.d (by omega))) hga)
        have hsq_mem := (fastOptSqrt_mem hsq hdisc).2
        cases hcm : optDiv ((DInt.ofNat 1).sub sq) ((DInt.ofNat 2).mul (pows w.d)) with
        | none => rw [hcm] at hp'; simp at hp'
        | some cm =>
          rw [hcm] at hp'
          simp only [Option.bind_some] at hp'
          cases hdm : optDiv ((pows w.c).mul q.2) sq with
          | none => rw [hdm] at hp'; simp at hp'
          | some dm =>
            rw [hdm] at hp'
            have hp_eq : p = (cm, dm) := Option.some.inj (by simpa using hp'.symm)
            subst hp_eq
            have hcm_mem := (optDiv_mem hcm (DInt.sub_mem h1_mem hsq_mem)
              (DInt.mul_mem h2_mem (hpows w.d (by omega)))).2
            have hdm_mem := (optDiv_mem hdm
              (DInt.mul_mem (hpows w.c (by omega)) hdN) hsq_mem).2
            refine ⟨?_, ?_⟩
            · dsimp only [m] at hcm_mem; rw [hcStep m hm_lt]; exact hcm_mem
            · dsimp only [m] at hdm_mem; rw [hdStep m hm_lt]; exact hdm_mem

end Papers.arxiv_1509_06139
