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
public import Papers.arxiv_1509_06139.CDInt

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Slit-Disc Rationalized Model, Quadtree, and Cut Verifiers

This module defines the rationalized slit-disc extension `slitModelFun`, its branch-cut limit
`slitModelCutFun`, and the certified 2D quadtree (`checkQuadTree`) and 1D cut (`checkCut1D`)
verifiers used in `TailAnalytic` (Section 6, `arXiv:1509.06139v1`).
-/

public section

open Filter MeasureTheory PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

private lemma dScale_pos_nat : 0 < dScale := by rw [dScale_def]; norm_num

private lemma dScale_pos_real : (0 : ℝ) < (dScale : ℝ) := by exact_mod_cast dScale_pos_nat

/-! ### Slit-Disc Model Functions and Cut Imaginary Part -/

/-- Auxiliary factored polynomial quotient `Q(u) / (1 - (ρ u)^b)`. -/
noncomputable def slitModelP (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) : ℂ :=
  evalCPoly qs u / (1 - ((rho w : ℂ) * u) ^ w.b)

/-- Real restriction of `slitModelP` along the branch cut `(1, R₁)`. -/
noncomputable def slitModelPR (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (r : ℝ) : ℝ :=
  evalRPoly qs r / (1 - (rho w * r) ^ w.b)

/-- First rationalized denominator `1 - (ρ u)^c + (1 - u)^{1/2} P(u)^{1/2}`. -/
noncomputable def slitModelDenom1 (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) : ℂ :=
  1 - ((rho w : ℂ) * u) ^ w.c + (1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qs u) ^ (1 / 2 : ℂ)

/-- Second rationalized denominator `(ρ u)^c (1 - (ρ u)^b) + (1 - u)^{1/2} P(u)^{1/2}`. -/
noncomputable def slitModelDenom2 (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) : ℂ :=
  ((rho w : ℂ) * u) ^ w.c * (1 - ((rho w : ℂ) * u) ^ w.b) +
    (1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qs u) ^ (1 / 2 : ℂ)

/-- Holomorphic slit-disc extension of `(L_∞ - K_M^{(h,H)})(ρ u)` for `H ≤ M`. -/
noncomputable def slitModelFun (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (M : ℕ)
    (u : ℂ) : ℂ :=
  let z := (rho w : ℂ) * u
  (2 * z ^ w.a) / ((1 - z ^ w.b) * slitModelDenom1 w qs u) -
    z ^ (w.a + w.b * M) / ((1 - z ^ w.b) * slitModelDenom2 w qs u)

/-- Upper-edge branch-cut limit `lim_{θ → 0+} slitModelFun (r e^{iθ})` for `r > 1`. -/
noncomputable def slitModelCutFun (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (M : ℕ)
    (r : ℝ) : ℂ :=
  let z : ℂ := ((rho w * r : ℝ) : ℂ)
  let sp : ℂ := -Complex.I * ((Real.sqrt (r - 1) * Real.sqrt (slitModelPR w qs r) : ℝ) : ℂ)
  (2 * z ^ w.a) / ((1 - z ^ w.b) * (1 - z ^ w.c + sp)) -
    z ^ (w.a + w.b * M) / ((1 - z ^ w.b) * (z ^ w.c * (1 - z ^ w.b) + sp))

theorem slitModelP_def (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) :
    slitModelP w qs u = evalCPoly qs u / (1 - ((rho w : ℂ) * u) ^ w.b) := by rfl

theorem slitModelPR_def (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (r : ℝ) :
    slitModelPR w qs r = evalRPoly qs r / (1 - (rho w * r) ^ w.b) := by rfl

theorem slitModelDenom1_def (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) :
    slitModelDenom1 w qs u =
      1 - ((rho w : ℂ) * u) ^ w.c + (1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qs u) ^ (1 / 2 : ℂ) :=
  by rfl

theorem slitModelDenom2_def (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) :
    slitModelDenom2 w qs u =
      ((rho w : ℂ) * u) ^ w.c * (1 - ((rho w : ℂ) * u) ^ w.b) +
        (1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qs u) ^ (1 / 2 : ℂ) := by rfl

theorem slitModelFun_def (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (M : ℕ) (u : ℂ) :
    slitModelFun w qs M u =
      (2 * ((rho w : ℂ) * u) ^ w.a) /
          ((1 - ((rho w : ℂ) * u) ^ w.b) * slitModelDenom1 w qs u) -
        ((rho w : ℂ) * u) ^ (w.a + w.b * M) /
          ((1 - ((rho w : ℂ) * u) ^ w.b) * slitModelDenom2 w qs u) := by rfl

theorem slitModelCutFun_def (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (M : ℕ) (r : ℝ) :
    slitModelCutFun w qs M r =
      (2 * ((rho w * r : ℝ) : ℂ) ^ w.a) /
          ((1 - ((rho w * r : ℝ) : ℂ) ^ w.b) *
            (1 - ((rho w * r : ℝ) : ℂ) ^ w.c +
              -Complex.I * ((Real.sqrt (r - 1) * Real.sqrt (slitModelPR w qs r) : ℝ) : ℂ))) -
        ((rho w * r : ℝ) : ℂ) ^ (w.a + w.b * M) /
          ((1 - ((rho w * r : ℝ) : ℂ) ^ w.b) *
            (((rho w * r : ℝ) : ℂ) ^ w.c * (1 - ((rho w * r : ℝ) : ℂ) ^ w.b) +
              -Complex.I * ((Real.sqrt (r - 1) * Real.sqrt (slitModelPR w qs r) : ℝ) : ℂ))) := by
  rfl

theorem one_sub_mem_slitPlane_of_not_cut {u : ℂ} (h : ¬ (1 ≤ u.re ∧ u.im = 0)) :
    1 - u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : u.im = 0
  · left
    have hlt : u.re < 1 := lt_of_not_ge fun hre ↦ h ⟨hre, him⟩
    simp only [Complex.sub_re, Complex.one_re]; linarith
  · right
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]
    exact him

theorem slitModelP_conj (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (u : ℂ) :
    slitModelP w qs (starRingEnd ℂ u) = starRingEnd ℂ (slitModelP w qs u) := by
  simp only [slitModelP, evalCPoly_conj, map_div₀, map_sub, map_one, map_pow, map_mul,
    Complex.conj_ofReal]

theorem slitModelP_ofReal (w : SizeWeights) [IsAdmissible w] (qs : List ℝ) (r : ℝ) :
    slitModelP w qs (r : ℂ) = (slitModelPR w qs r : ℂ) := by
  simp only [slitModelP, slitModelPR, evalCPoly_ofReal]
  push_cast; rfl

theorem slitModelCutFun_im (w : SizeWeights) [hw : IsAdmissible w] (qs : List ℝ) (M : ℕ)
    (hpoly : ∀ r : ℝ, (1 - r) * evalRPoly qs r = charPoly w (rho w * r))
    {r : ℝ} (hr1 : 1 < r) (hz1 : rho w * r < 1) (hP : 0 < slitModelPR w qs r) :
    (slitModelCutFun w qs M r).im =
      Real.sqrt (r - 1) * (Real.sqrt (slitModelPR w qs r) *
        (1 / (2 * (rho w * r) ^ w.d) -
          (rho w * r) ^ (w.a + w.b * M) /
            ((1 - (rho w * r) ^ w.b) *
              ((rho w * r) ^ (2 * w.c) * (1 - (rho w * r) ^ w.b) ^ 2 +
                (r - 1) * slitModelPR w qs r)))) := by
  let z : ℝ := rho w * r
  let P : ℝ := slitModelPR w qs r
  let s : ℝ := Real.sqrt (r - 1)
  let p : ℝ := Real.sqrt P
  let t : ℝ := s * p
  have hz_pos : 0 < z := mul_pos (rho_pos w) (by linarith)
  have h1b_pos : 0 < 1 - z ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hz_pos.le hz1 (Nat.ne_of_gt hw.succ_pos))
  have h1c_pos : 0 < 1 - z ^ w.c :=
    sub_pos.mpr (pow_lt_one₀ hz_pos.le hz1 (Nat.ne_of_gt hw.abs_pos))
  have ht2_eq : t ^ 2 = (r - 1) * P := by
    dsimp only [t, s, p]
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hP.le]
  have hsum_sq : (1 - z ^ w.c) ^ 2 + t ^ 2 = 4 * z ^ (w.a + w.d) / (1 - z ^ w.b) := by
    have hP_eq : (r - 1) * P = -charPoly w z / (1 - z ^ w.b) := by
      have hp := hpoly r
      dsimp only [P, slitModelPR, z]
      rw [mul_div_assoc', show (r - 1) * evalRPoly qs r = -((1 - r) * evalRPoly qs r) by ring,
        hp]
    rw [ht2_eq, hP_eq, charPoly_def]
    field_simp [h1b_pos.ne']
    ring
  have hd1_pos : 0 < (1 - z ^ w.c) ^ 2 + t ^ 2 := by positivity
  have hd2_pos : 0 < z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 + (r - 1) * P := by
    have h1 : 0 < z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 := by positivity
    have h2 : 0 ≤ (r - 1) * P := mul_nonneg (by linarith) hP.le
    linarith
  have hd2_eq : (z ^ w.c * (1 - z ^ w.b)) ^ 2 + t ^ 2 =
      z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 + (r - 1) * P := by
    rw [ht2_eq, mul_pow, ← pow_mul, mul_comm w.c 2]
  have hterm1 : (((2 * z ^ w.a : ℝ) : ℂ) /
        (((1 - z ^ w.b : ℝ) : ℂ) * (((1 - z ^ w.c : ℝ) : ℂ) - Complex.I * (t : ℂ)))).im =
      t / (2 * z ^ w.d) := by
    let α : ℝ := 1 - z ^ w.c
    let den : ℂ := ((1 - z ^ w.b : ℝ) : ℂ) * ((α : ℂ) - Complex.I * (t : ℂ))
    have hden_ne : den ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr h1b_pos.ne') fun h0 ↦ ?_
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, Complex.zero_re] at hre
      linarith [h1c_pos]
    have hmul_den : den * ((α : ℂ) + Complex.I * (t : ℂ)) =
        (((4 * z ^ (w.a + w.d) : ℝ) : ℂ)) := by
      have hid : ((α : ℂ) - Complex.I * (t : ℂ)) * ((α : ℂ) + Complex.I * (t : ℂ)) =
          ((α ^ 2 + t ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -t ^ 2 * Complex.I_sq
      calc den * ((α : ℂ) + Complex.I * (t : ℂ))
          = ((1 - z ^ w.b : ℝ) : ℂ) *
              (((α : ℂ) - Complex.I * (t : ℂ)) * ((α : ℂ) + Complex.I * (t : ℂ))) := by
              dsimp only [den]; ring
        _ = ((1 - z ^ w.b : ℝ) : ℂ) * ((α ^ 2 + t ^ 2 : ℝ) : ℂ) := by rw [hid]
        _ = ((1 - z ^ w.b) * (α ^ 2 + t ^ 2) : ℝ) := by push_cast; rfl
        _ = (((4 * z ^ (w.a + w.d) : ℝ) : ℂ)) := by
              dsimp only [α]; rw [hsum_sq, mul_div_cancel₀ _ h1b_pos.ne']
    have h4_ne : (4 * z ^ (w.a + w.d) : ℝ) ≠ 0 := by positivity
    have hdiv : ((2 * z ^ w.a : ℝ) : ℂ) / den =
        ((2 * z ^ w.a : ℝ) : ℂ) * ((α : ℂ) + Complex.I * (t : ℂ)) /
          (((4 * z ^ (w.a + w.d) : ℝ) : ℂ)) := by
      rw [← hmul_den, mul_div_mul_right _ _ (by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, Complex.zero_re]
          at this
        dsimp only [α] at this; linarith [h1c_pos])]
    rw [hdiv, Complex.div_ofReal_im]
    have him : (((2 * z ^ w.a : ℝ) : ℂ) * ((α : ℂ) + Complex.I * (t : ℂ))).im =
        2 * z ^ w.a * t := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.I_re, Complex.I_im, one_mul]
      ring
    rw [him, pow_add]
    field_simp [hz_pos.ne']
    ring
  have hterm2 : (((z ^ (w.a + w.b * M) : ℝ) : ℂ) /
        (((1 - z ^ w.b : ℝ) : ℂ) * (((z ^ w.c * (1 - z ^ w.b) : ℝ) : ℂ) -
          Complex.I * (t : ℂ)))).im =
      z ^ (w.a + w.b * M) * t /
        ((1 - z ^ w.b) * (z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 + (r - 1) * P)) := by
    let β : ℝ := z ^ w.c * (1 - z ^ w.b)
    have hβ_pos : 0 < β := mul_pos (pow_pos hz_pos w.c) h1b_pos
    let den : ℂ := ((1 - z ^ w.b : ℝ) : ℂ) * ((β : ℂ) - Complex.I * (t : ℂ))
    have hden_ne : den ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr h1b_pos.ne') fun h0 ↦ ?_
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, Complex.zero_re] at hre
      linarith [hβ_pos]
    have hmul_den : den * ((β : ℂ) + Complex.I * (t : ℂ)) =
        (((1 - z ^ w.b) * (z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 + (r - 1) * P) : ℝ) : ℂ) := by
      have hid : ((β : ℂ) - Complex.I * (t : ℂ)) * ((β : ℂ) + Complex.I * (t : ℂ)) =
          ((β ^ 2 + t ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -t ^ 2 * Complex.I_sq
      calc den * ((β : ℂ) + Complex.I * (t : ℂ))
          = ((1 - z ^ w.b : ℝ) : ℂ) *
              (((β : ℂ) - Complex.I * (t : ℂ)) * ((β : ℂ) + Complex.I * (t : ℂ))) := by
              dsimp only [den]; ring
        _ = ((1 - z ^ w.b : ℝ) : ℂ) * ((β ^ 2 + t ^ 2 : ℝ) : ℂ) := by rw [hid]
        _ = (((1 - z ^ w.b) * (β ^ 2 + t ^ 2) : ℝ) : ℂ) := by push_cast; rfl
        _ = (((1 - z ^ w.b) * (z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 + (r - 1) * P) : ℝ) : ℂ) := by
              dsimp only [β]; rw [hd2_eq]
    have hdiv : ((z ^ (w.a + w.b * M) : ℝ) : ℂ) / den =
        ((z ^ (w.a + w.b * M) : ℝ) : ℂ) * ((β : ℂ) + Complex.I * (t : ℂ)) /
          (((1 - z ^ w.b) * (z ^ (2 * w.c) * (1 - z ^ w.b) ^ 2 + (r - 1) * P) : ℝ) : ℂ) := by
      rw [← hmul_den, mul_div_mul_right _ _ (by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, Complex.zero_re]
          at this
        linarith [hβ_pos])]
    rw [hdiv, Complex.div_ofReal_im]
    have him : (((z ^ (w.a + w.b * M) : ℝ) : ℂ) * ((β : ℂ) + Complex.I * (t : ℂ))).im =
        z ^ (w.a + w.b * M) * t := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.I_re, Complex.I_im, one_mul]
      ring
    rw [him]
  have hcut_eq : slitModelCutFun w qs M r =
      ((2 * z ^ w.a : ℝ) : ℂ) /
        (((1 - z ^ w.b : ℝ) : ℂ) * (((1 - z ^ w.c : ℝ) : ℂ) - Complex.I * (t : ℂ))) -
      ((z ^ (w.a + w.b * M) : ℝ) : ℂ) /
        (((1 - z ^ w.b : ℝ) : ℂ) * (((z ^ w.c * (1 - z ^ w.b) : ℝ) : ℂ) -
          Complex.I * (t : ℂ))) := by
    dsimp only [slitModelCutFun, z, P, t, s, p]
    push_cast
    simp only [sub_eq_add_neg, neg_mul]
  rw [hcut_eq, Complex.sub_im, hterm1, hterm2]
  dsimp only [t, s, p, P, z]
  ring

/-! ### 2D Quadtree Certification (`evalModelBox`, `checkQuadTree`) -/

/-- Evaluates `(slitModelFun w qs M u, slitModelP w qs u)` across a box `u` with `0 ≤ u.im`. -/
@[expose]
def evalModelBox (a b c M : ℕ) (rhoIv : DInt) (qs : List DInt) (u : CDInt) :
    Option (CDInt × CDInt) := do
  let one := CDInt.ofNat 1
  let two := CDInt.ofNat 2
  let z := (CDInt.ofReal rhoIv).mul u
  let zb := z.pow b
  let zc := z.pow c
  let za := z.pow a
  let zTail := z.pow (a + b * M)
  let oneSubZb := one.sub zb
  let oneSubZc := one.sub zc
  let P ← (evalCDPoly qs u).optDiv oneSubZb
  let pSq ← P.optSqrtRePos
  let s ← u.optSqrtOneSubTop
  let sp := s.mul pSq
  let d1 := oneSubZc.add sp
  let d2 := (zc.mul oneSubZb).add sp
  let L ← (two.mul za).optDiv (oneSubZb.mul d1)
  let K ← zTail.optDiv (oneSubZb.mul d2)
  pure (L.sub K, P)

private lemma evalModelBox_spec (w : SizeWeights) [IsAdmissible w] (M : ℕ)
    {rhoIv : DInt} (hrho : rhoIv.Mem (rho w))
    {qs : List DInt} {qr : List ℝ} (hqs : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qs qr)
    {uBox eBox pBox : CDInt} {u : ℂ}
    (heq : evalModelBox w.a w.b w.c M rhoIv qs uBox = some (eBox, pBox))
    (hu : uBox.Mem u) (him : 0 ≤ u.im) (hnot : ¬ (1 ≤ u.re ∧ u.im = 0)) :
    0 < (slitModelP w qr u).re ∧ slitModelDenom1 w qr u ≠ 0 ∧ slitModelDenom2 w qr u ≠ 0 ∧
      eBox.Mem (slitModelFun w qr M u) := by
  dsimp only [evalModelBox, Bind.bind, Option.bind] at heq
  let one := CDInt.ofNat 1
  let two := CDInt.ofNat 2
  let zBox := (CDInt.ofReal rhoIv).mul uBox
  let zbBox := zBox.pow w.b
  let zcBox := zBox.pow w.c
  let zaBox := zBox.pow w.a
  let zTailBox := zBox.pow (w.a + w.b * M)
  let oneSubZbBox := one.sub zbBox
  let oneSubZcBox := one.sub zcBox
  have hz : zBox.Mem ((rho w : ℂ) * u) := CDInt.mul_mem (CDInt.ofReal_mem hrho) hu
  have h1 : one.Mem (1 : ℂ) := by simpa [one] using CDInt.ofNat_mem 1
  have h2 : two.Mem (2 : ℂ) := by simpa [two] using CDInt.ofNat_mem 2
  have hzb : zbBox.Mem (((rho w : ℂ) * u) ^ w.b) := CDInt.pow_mem hz w.b
  have hzc : zcBox.Mem (((rho w : ℂ) * u) ^ w.c) := CDInt.pow_mem hz w.c
  have hza : zaBox.Mem (((rho w : ℂ) * u) ^ w.a) := CDInt.pow_mem hz w.a
  have hzTail : zTailBox.Mem (((rho w : ℂ) * u) ^ (w.a + w.b * M)) :=
    CDInt.pow_mem hz (w.a + w.b * M)
  have h1b : oneSubZbBox.Mem (1 - ((rho w : ℂ) * u) ^ w.b) := CDInt.sub_mem h1 hzb
  have h1c : oneSubZcBox.Mem (1 - ((rho w : ℂ) * u) ^ w.c) := CDInt.sub_mem h1 hzc
  have hQ : (evalCDPoly qs uBox).Mem (evalCPoly qr u) := evalCDPoly_mem hqs hu
  cases hP : (evalCDPoly qs uBox).optDiv oneSubZbBox with
  | none => rw [hP] at heq; simp at heq
  | some P =>
    rw [hP] at heq; dsimp only at heq
    have hP_mem : P.Mem (slitModelP w qr u) := (CDInt.optDiv_mem hP hQ h1b).2
    cases hpSq : P.optSqrtRePos with
    | none => rw [hpSq] at heq; simp at heq
    | some pSq =>
      rw [hpSq] at heq; dsimp only at heq
      obtain ⟨hPre, hpSq_mem⟩ := CDInt.optSqrtRePos_mem hpSq hP_mem
      cases hs : uBox.optSqrtOneSubTop with
      | none => rw [hs] at heq; simp at heq
      | some s =>
        rw [hs] at heq; dsimp only at heq
        have hslit : 1 - u ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_not_cut hnot
        have hs_mem := CDInt.optSqrtOneSubTop_mem hs hu him hslit
        have hsp_mem : (s.mul pSq).Mem
            ((1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qr u) ^ (1 / 2 : ℂ)) :=
          CDInt.mul_mem hs_mem hpSq_mem
        have hd1_mem : (oneSubZcBox.add (s.mul pSq)).Mem (slitModelDenom1 w qr u) :=
          CDInt.add_mem h1c hsp_mem
        have hd2_mem : ((zcBox.mul oneSubZbBox).add (s.mul pSq)).Mem (slitModelDenom2 w qr u) :=
          CDInt.add_mem (CDInt.mul_mem hzc h1b) hsp_mem
        cases hL : (two.mul zaBox).optDiv (oneSubZbBox.mul (oneSubZcBox.add (s.mul pSq))) with
        | none => rw [hL] at heq; simp at heq
        | some L =>
          rw [hL] at heq; dsimp only at heq
          obtain ⟨hd1_prod_ne, hL_mem⟩ :=
            CDInt.optDiv_mem hL (CDInt.mul_mem h2 hza) (CDInt.mul_mem h1b hd1_mem)
          cases hK : zTailBox.optDiv
              (oneSubZbBox.mul ((zcBox.mul oneSubZbBox).add (s.mul pSq))) with
          | none => rw [hK] at heq; simp at heq
          | some K =>
            rw [hK] at heq
            have hres : eBox = L.sub K := by
              have hpair : (eBox, pBox) = (L.sub K, P) := Option.some.inj (by simpa using heq.symm)
              exact congrArg Prod.fst hpair
            obtain ⟨hd2_prod_ne, hK_mem⟩ :=
              CDInt.optDiv_mem hK hzTail (CDInt.mul_mem h1b hd2_mem)
            have hd1_ne : slitModelDenom1 w qr u ≠ 0 := (mul_ne_zero_iff.mp hd1_prod_ne).2
            have hd2_ne : slitModelDenom2 w qr u ≠ 0 := (mul_ne_zero_iff.mp hd2_prod_ne).2
            refine ⟨hPre, hd1_ne, hd2_ne, hres ▸ CDInt.sub_mem hL_mem hK_mem⟩

/-- Recursive 2D quadtree verifier checking `P.re > 0`, nonzero denominators, `‖E u‖ ≤ M_bd`,
and `‖E u‖ ≤ M_circ` on `‖u‖ = R₁` for all boxes intersecting `{u | ‖u‖ ≤ R₀ ∧ 0 ≤ u.im}`. -/
@[expose]
def checkQuadTree (a b c M : ℕ) (rhoIv : DInt) (qs : List DInt)
    (R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor : ℤ) : ℕ → CDInt → Bool
  | depth, u =>
    let n2 := u.normSq
    if R0SqCeil < n2.lo then true
    else
      let ok := match evalModelBox a b c M rhoIv qs u with
        | some (E, _) =>
          let en2 := E.normSq
          let needBd := n2.lo ≤ R1SqCeil
          let needCirc := n2.lo ≤ R1SqCeil ∧ R1SqFloor ≤ n2.hi
          (!needBd || en2.hi ≤ MBdSqFloor) && (!needCirc || en2.hi ≤ MCircSqFloor)
        | none => false
      if ok then true
      else match depth with
        | 0 => false
        | depth' + 1 =>
          let mx := (u.re.lo + u.re.hi) / 2
          let my := (u.im.lo + u.im.hi) / 2
          checkQuadTree a b c M rhoIv qs R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor
            depth' ⟨⟨u.re.lo, mx⟩, ⟨u.im.lo, my⟩⟩ &&
          checkQuadTree a b c M rhoIv qs R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor
            depth' ⟨⟨u.re.lo, mx⟩, ⟨my, u.im.hi⟩⟩ &&
          checkQuadTree a b c M rhoIv qs R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor
            depth' ⟨⟨mx, u.re.hi⟩, ⟨u.im.lo, my⟩⟩ &&
          checkQuadTree a b c M rhoIv qs R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor
            depth' ⟨⟨mx, u.re.hi⟩, ⟨my, u.im.hi⟩⟩

private lemma split_box_mem {U : CDInt} {u : ℂ} (hu : U.Mem u) :
    let mx := (U.re.lo + U.re.hi) / 2
    let my := (U.im.lo + U.im.hi) / 2
    (CDInt.mk ⟨U.re.lo, mx⟩ ⟨U.im.lo, my⟩).Mem u ∨
    (CDInt.mk ⟨U.re.lo, mx⟩ ⟨my, U.im.hi⟩).Mem u ∨
    (CDInt.mk ⟨mx, U.re.hi⟩ ⟨U.im.lo, my⟩).Mem u ∨
    (CDInt.mk ⟨mx, U.re.hi⟩ ⟨my, U.im.hi⟩).Mem u := by
  intro mx my
  simp only [CDInt.mem_iff, DInt.mem_iff] at hu ⊢
  rcases hu with ⟨hre, him⟩
  rcases le_total u.re ((mx : ℝ) / (dScale : ℝ)) with hx1 | hx2 <;>
    rcases le_total u.im ((my : ℝ) / (dScale : ℝ)) with hy1 | hy2
  · left; exact ⟨⟨hre.1, hx1⟩, ⟨him.1, hy1⟩⟩
  · right; left; exact ⟨⟨hre.1, hx1⟩, ⟨hy2, him.2⟩⟩
  · right; right; left; exact ⟨⟨hx2, hre.2⟩, ⟨him.1, hy1⟩⟩
  · right; right; right; exact ⟨⟨hx2, hre.2⟩, ⟨hy2, him.2⟩⟩

theorem checkQuadTree_sound (w : SizeWeights) [IsAdmissible w] (M : ℕ)
    {rhoIv : DInt} (hrho : rhoIv.Mem (rho w))
    {qs : List DInt} {qr : List ℝ} (hqs : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qs qr)
    {R₀ R₁ M_bd M_circ : ℝ} (hMbd : 0 ≤ M_bd) (hMcirc : 0 ≤ M_circ)
    {R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor : ℤ}
    (hR0Ceil : R₀ ^ 2 ≤ (R0SqCeil : ℝ) / (dScale : ℝ))
    (hR1Floor : (R1SqFloor : ℝ) / (dScale : ℝ) ≤ R₁ ^ 2)
    (hR1Ceil : R₁ ^ 2 ≤ (R1SqCeil : ℝ) / (dScale : ℝ))
    (hMBdFloor : (MBdSqFloor : ℝ) / (dScale : ℝ) ≤ M_bd ^ 2)
    (hMCircFloor : (MCircSqFloor : ℝ) / (dScale : ℝ) ≤ M_circ ^ 2)
    {depth : ℕ} {U : CDInt}
    (hcheck : checkQuadTree w.a w.b w.c M rhoIv qs
      R0SqCeil R1SqFloor R1SqCeil MBdSqFloor MCircSqFloor depth U = true) :
    ∀ u : ℂ, U.Mem u → ‖u‖ ≤ R₀ → 0 ≤ u.im → ¬ (1 ≤ u.re ∧ u.im = 0) →
      0 < (slitModelP w qr u).re ∧ slitModelDenom1 w qr u ≠ 0 ∧ slitModelDenom2 w qr u ≠ 0 ∧
        (‖u‖ ≤ R₁ → ‖slitModelFun w qr M u‖ ≤ M_bd) ∧
        (‖u‖ = R₁ → ‖slitModelFun w qr M u‖ ≤ M_circ) := by
  induction depth generalizing U with
  | zero =>
    intro u hu hu_R0 hu_im hu_not
    dsimp only [checkQuadTree] at hcheck
    have hs := dScale_pos_real
    have hn2 := CDInt.normSq_mem hu
    rw [DInt.mem_iff] at hn2
    have hnot_prune : ¬ R0SqCeil < U.normSq.lo := by
      intro hlt
      have h1 : (R0SqCeil : ℝ) / (dScale : ℝ) < (U.normSq.lo : ℝ) / (dScale : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) hs
      have h2 : ‖u‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg u]
      linarith
    simp only [hnot_prune, ↓reduceIte] at hcheck
    cases hev : evalModelBox w.a w.b w.c M rhoIv qs U with
    | none => simp [hev] at hcheck
    | some p =>
      simp only [hev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, not_le, not_and] at hcheck
      obtain ⟨hPre, hd1, hd2, he_mem⟩ := evalModelBox_spec w M hrho hqs hev hu hu_im hu_not
      have hen2 := CDInt.normSq_mem he_mem
      rw [DInt.mem_iff] at hen2
      split_ifs at hcheck with hok
      · refine ⟨hPre, hd1, hd2, fun hR1 ↦ ?_, fun hR1 ↦ ?_⟩
        · have hn_le : U.normSq.lo ≤ R1SqCeil := by
            have hsq : ‖u‖ ^ 2 ≤ R₁ ^ 2 := by nlinarith [norm_nonneg u]
            have hdiv : (U.normSq.lo : ℝ) / (dScale : ℝ) ≤ (R1SqCeil : ℝ) / (dScale : ℝ) :=
              hn2.1.trans (hsq.trans hR1Ceil)
            have hle_r : (U.normSq.lo : ℝ) ≤ (R1SqCeil : ℝ) :=
              (div_le_div_iff_of_pos_right hs).mp hdiv
            exact_mod_cast hle_r
          have hbd := hok.1.resolve_left (not_lt.mpr hn_le)
          have hsq_le : ‖slitModelFun w qr M u‖ ^ 2 ≤ M_bd ^ 2 := by
            have hle_r : (p.1.normSq.hi : ℝ) / (dScale : ℝ) ≤ (MBdSqFloor : ℝ) / (dScale : ℝ) :=
              div_le_div_of_nonneg_right (Int.cast_le.mpr hbd) hs.le
            exact hen2.2.trans (hle_r.trans hMBdFloor)
          nlinarith [norm_nonneg (slitModelFun w qr M u), hMbd]
        · have hn_le : U.normSq.lo ≤ R1SqCeil := by
            have hsq : ‖u‖ ^ 2 ≤ R₁ ^ 2 := by rw [hR1]
            have hdiv : (U.normSq.lo : ℝ) / (dScale : ℝ) ≤ (R1SqCeil : ℝ) / (dScale : ℝ) :=
              hn2.1.trans (hsq.trans hR1Ceil)
            exact_mod_cast (div_le_div_iff_of_pos_right hs).mp hdiv
          have hn_ge : R1SqFloor ≤ U.normSq.hi := by
            have hsq : R₁ ^ 2 ≤ ‖u‖ ^ 2 := by rw [hR1]
            have hdiv : (R1SqFloor : ℝ) / (dScale : ℝ) ≤ (U.normSq.hi : ℝ) / (dScale : ℝ) :=
              hR1Floor.trans (hsq.trans hn2.2)
            exact_mod_cast (div_le_div_iff_of_pos_right hs).mp hdiv
          have hcirc := hok.2.resolve_left fun hnot ↦ (hnot hn_le).not_ge hn_ge
          have hsq_le : ‖slitModelFun w qr M u‖ ^ 2 ≤ M_circ ^ 2 := by
            have hle_r : (p.1.normSq.hi : ℝ) / (dScale : ℝ) ≤
                (MCircSqFloor : ℝ) / (dScale : ℝ) :=
              div_le_div_of_nonneg_right (Int.cast_le.mpr hcirc) hs.le
            exact hen2.2.trans (hle_r.trans hMCircFloor)
          nlinarith [norm_nonneg (slitModelFun w qr M u), hMcirc]
  | succ depth ih =>
    intro u hu hu_R0 hu_im hu_not
    dsimp only [checkQuadTree] at hcheck
    have hs := dScale_pos_real
    have hn2 := CDInt.normSq_mem hu
    rw [DInt.mem_iff] at hn2
    have hnot_prune : ¬ R0SqCeil < U.normSq.lo := by
      intro hlt
      have h1 : (R0SqCeil : ℝ) / (dScale : ℝ) < (U.normSq.lo : ℝ) / (dScale : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) hs
      have h2 : ‖u‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg u]
      linarith
    simp only [hnot_prune, ↓reduceIte] at hcheck
    split_ifs at hcheck with hok
    · cases hev : evalModelBox w.a w.b w.c M rhoIv qs U with
      | none => simp [hev] at hok
      | some p =>
        simp only [hev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq, not_le, not_and] at hok
        obtain ⟨hPre, hd1, hd2, he_mem⟩ := evalModelBox_spec w M hrho hqs hev hu hu_im hu_not
        have hen2 := CDInt.normSq_mem he_mem
        rw [DInt.mem_iff] at hen2
        refine ⟨hPre, hd1, hd2, fun hR1 ↦ ?_, fun hR1 ↦ ?_⟩
        · have hn_le : U.normSq.lo ≤ R1SqCeil := by
            have hsq : ‖u‖ ^ 2 ≤ R₁ ^ 2 := by nlinarith [norm_nonneg u]
            exact_mod_cast (div_le_div_iff_of_pos_right hs).mp (hn2.1.trans (hsq.trans hR1Ceil))
          have hbd := hok.1.resolve_left (not_lt.mpr hn_le)
          have hsq_le : ‖slitModelFun w qr M u‖ ^ 2 ≤ M_bd ^ 2 := by
            have hle_r : (p.1.normSq.hi : ℝ) / (dScale : ℝ) ≤ (MBdSqFloor : ℝ) / (dScale : ℝ) :=
              div_le_div_of_nonneg_right (Int.cast_le.mpr hbd) hs.le
            exact hen2.2.trans (hle_r.trans hMBdFloor)
          nlinarith [norm_nonneg (slitModelFun w qr M u), hMbd]
        · have hn_le : U.normSq.lo ≤ R1SqCeil := by
            have hsq : ‖u‖ ^ 2 ≤ R₁ ^ 2 := by rw [hR1]
            exact_mod_cast (div_le_div_iff_of_pos_right hs).mp (hn2.1.trans (hsq.trans hR1Ceil))
          have hn_ge : R1SqFloor ≤ U.normSq.hi := by
            have hsq : R₁ ^ 2 ≤ ‖u‖ ^ 2 := by rw [hR1]
            exact_mod_cast (div_le_div_iff_of_pos_right hs).mp (hR1Floor.trans (hsq.trans hn2.2))
          have hcirc := hok.2.resolve_left fun hnot ↦ (hnot hn_le).not_ge hn_ge
          have hsq_le : ‖slitModelFun w qr M u‖ ^ 2 ≤ M_circ ^ 2 := by
            have hle_r : (p.1.normSq.hi : ℝ) / (dScale : ℝ) ≤
                (MCircSqFloor : ℝ) / (dScale : ℝ) :=
              div_le_div_of_nonneg_right (Int.cast_le.mpr hcirc) hs.le
            exact hen2.2.trans (hle_r.trans hMCircFloor)
          nlinarith [norm_nonneg (slitModelFun w qr M u), hMcirc]
    · simp only [Bool.and_eq_true] at hcheck
      rcases split_box_mem hu with h1 | h2 | h3 | h4
      · exact ih hcheck.1.1.1 u h1 hu_R0 hu_im hu_not
      · exact ih hcheck.1.1.2 u h2 hu_R0 hu_im hu_not
      · exact ih hcheck.1.2 u h3 hu_R0 hu_im hu_not
      · exact ih hcheck.2 u h4 hu_R0 hu_im hu_not

/-! ### 1D Branch-Cut Verifier (`checkCut1D`) -/

/-- Recursive subinterval check for `checkCut1D`. -/
@[expose]
def checkCut1DGo (a b c d M : ℕ) (rhoIv : DInt) (qs : List DInt)
    (R1Num R1Den : ℤ) (N : ℕ) (one two cb : DInt) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let i := N - (k + 1)
    let den := N * R1Den.toNat
    let r : DInt :=
      ⟨fdivZ (((N : ℤ) * R1Den + (i : ℤ) * (R1Num - R1Den)) * (dScale : ℤ)) den,
       cdivZ (((N : ℤ) * R1Den + ((i + 1 : ℕ) : ℤ) * (R1Num - R1Den)) * (dScale : ℤ)) den⟩
    let z := rhoIv.mul r
    let zb := z.pow b
    let zd := z.pow d
    let z2c := z.pow (2 * c)
    let zTail := z.pow (a + b * M)
    let oneSubZb := one.sub zb
    let Q := evalDPoly qs r
    let ok := match optDiv Q oneSubZb with
      | none => false
      | some P =>
        match fastOptSqrt P with
        | none => false
        | some sqP =>
          let rSub1 := r.sub one
          let denomInner := (z2c.mul oneSubZb.sq).add (rSub1.mul P)
          let denom2 := oneSubZb.mul denomInner
          match optDiv one (two.mul zd), optDiv zTail denom2 with
          | some t1, some t2 =>
            let g := sqP.mul (t1.sub t2)
            cb.hi ≤ g.lo
          | _, _ => false
    ok && checkCut1DGo a b c d M rhoIv qs R1Num R1Den N one two cb k

/-- Subdivides `[1, R1Num / R1Den]` into `N` intervals and verifies `P(r) > 0` and
`(slitModelCutFun w qs M r).im / √(r - 1) ≥ cBranchNum / cBranchDen`. -/
@[expose]
def checkCut1D (a b c d M : ℕ) (rhoIv : DInt) (qs : List DInt)
    (R1Num R1Den cBranchNum cBranchDen : ℤ) (N : ℕ) : Bool :=
  let one := DInt.ofNat 1
  let two := DInt.ofNat 2
  let cb := DInt.ofFrac cBranchNum cBranchDen.toNat
  checkCut1DGo a b c d M rhoIv qs R1Num R1Den N one two cb N

private lemma checkCut1D_go_mem {a b c d M : ℕ} {rhoIv : DInt} {qs : List DInt}
    {R1Num R1Den cBranchNum cBranchDen : ℤ} {N : ℕ}
    (hgo : checkCut1DGo a b c d M rhoIv qs R1Num R1Den N
      (DInt.ofNat 1) (DInt.ofNat 2) (DInt.ofFrac cBranchNum cBranchDen.toNat) N = true) :
    ∀ i : ℕ, i < N →
      let den := N * R1Den.toNat
      let r : DInt :=
        ⟨fdivZ (((N : ℤ) * R1Den + (i : ℤ) * (R1Num - R1Den)) * (dScale : ℤ)) den,
         cdivZ (((N : ℤ) * R1Den + ((i + 1 : ℕ) : ℤ) * (R1Num - R1Den)) * (dScale : ℤ)) den⟩
      let one := DInt.ofNat 1
      let two := DInt.ofNat 2
      let z := rhoIv.mul r
      let oneSubZb := one.sub (z.pow b)
      ∃ P sqP t1 t2 : DInt,
        optDiv (evalDPoly qs r) oneSubZb = some P ∧
        fastOptSqrt P = some sqP ∧
        optDiv one (two.mul (z.pow d)) = some t1 ∧
        optDiv (z.pow (a + b * M))
          (oneSubZb.mul (((z.pow (2 * c)).mul oneSubZb.sq).add ((r.sub one).mul P))) = some t2 ∧
        (DInt.ofFrac cBranchNum cBranchDen.toNat).hi ≤ (sqP.mul (t1.sub t2)).lo := by
  let rec aux : ∀ k : ℕ, k ≤ N →
      checkCut1DGo a b c d M rhoIv qs R1Num R1Den N
        (DInt.ofNat 1) (DInt.ofNat 2) (DInt.ofFrac cBranchNum cBranchDen.toNat) k = true →
      ∀ i : ℕ, N - k ≤ i → i < N →
        let den := N * R1Den.toNat
        let r : DInt :=
          ⟨fdivZ (((N : ℤ) * R1Den + (i : ℤ) * (R1Num - R1Den)) * (dScale : ℤ)) den,
           cdivZ (((N : ℤ) * R1Den + ((i + 1 : ℕ) : ℤ) * (R1Num - R1Den)) * (dScale : ℤ)) den⟩
        let one := DInt.ofNat 1
        let two := DInt.ofNat 2
        let z := rhoIv.mul r
        let oneSubZb := one.sub (z.pow b)
        ∃ P sqP t1 t2 : DInt,
          optDiv (evalDPoly qs r) oneSubZb = some P ∧
          fastOptSqrt P = some sqP ∧
          optDiv one (two.mul (z.pow d)) = some t1 ∧
          optDiv (z.pow (a + b * M))
            (oneSubZb.mul (((z.pow (2 * c)).mul oneSubZb.sq).add ((r.sub one).mul P))) = some t2 ∧
          (DInt.ofFrac cBranchNum cBranchDen.toNat).hi ≤ (sqP.mul (t1.sub t2)).lo := by
    intro k hk htrue i hi1 hi2
    cases k with
    | zero => omega
    | succ k =>
      simp only [checkCut1DGo, Bool.and_eq_true] at htrue
      rcases eq_or_lt_of_le hi1 with rfl | hgt
      · have h1 := htrue.1
        split at h1
        · simp at h1
        · next P hP =>
          split at h1
          · simp at h1
          · next sqP hsq =>
            split at h1
            · next t1 t2 ht1 ht2 =>
              simp only [decide_eq_true_eq] at h1
              exact ⟨P, sqP, t1, t2, hP, hsq, ht1, ht2, h1⟩
            · simp at h1
      · exact aux k (by omega) htrue.2 i (by omega) hi2
  intro i hi
  exact aux N (le_refl N) hgo i (by omega) hi

theorem checkCut1D_sound (w : SizeWeights) [hw : IsAdmissible w] (M : ℕ)
    {rhoIv : DInt} (hrho : rhoIv.Mem (rho w))
    {qs : List DInt} {qr : List ℝ} (hqs : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qs qr)
    (hpoly : ∀ r : ℝ, (1 - r) * evalRPoly qr r = charPoly w (rho w * r))
    {R1Num R1Den cBranchNum cBranchDen : ℤ} {N : ℕ}
    (hR1Den : 0 < R1Den) (hR1Gt : R1Den < R1Num) (hcDen : 0 < cBranchDen) (hN : 0 < N)
    (hR1_rho : rho w * ((R1Num : ℝ) / (R1Den : ℝ)) < 1)
    (hcheck : checkCut1D w.a w.b w.c w.d M rhoIv qs R1Num R1Den cBranchNum cBranchDen N = true) :
    ∀ r ∈ Set.Ioo (1 : ℝ) ((R1Num : ℝ) / (R1Den : ℝ)),
      0 < slitModelPR w qr r ∧
        ((cBranchNum : ℝ) / (cBranchDen : ℝ)) * Real.sqrt (r - 1) ≤
          (slitModelCutFun w qr M r).im := by
  intro r hr
  let R₁ : ℝ := (R1Num : ℝ) / (R1Den : ℝ)
  have hR1_gt : (1 : ℝ) < R₁ := by
    rw [one_lt_div (Int.cast_pos.mpr hR1Den)]
    exact_mod_cast hR1Gt
  have hr_lt1 : rho w * r < 1 := by
    have : rho w * r < rho w * R₁ := mul_lt_mul_of_pos_left hr.2 (rho_pos w)
    exact this.trans hR1_rho
  let t : ℝ := (N : ℝ) * (R1Den : ℝ) * (r - 1) / ((R1Num : ℝ) - (R1Den : ℝ))
  have ht_pos : 0 < t := by
    have hnum : 0 < (R1Num : ℝ) - (R1Den : ℝ) := by
      have : (R1Den : ℝ) < (R1Num : ℝ) := Int.cast_lt.mpr hR1Gt
      linarith
    have h1 : 0 < (N : ℝ) * (R1Den : ℝ) * (r - 1) := by
      have hr1 : 0 < r - 1 := by linarith [hr.1]
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hDr : (0 : ℝ) < R1Den := Int.cast_pos.mpr hR1Den
      positivity
    exact div_pos h1 hnum
  have ht_lt : t < N := by
    have hnum : 0 < (R1Num : ℝ) - (R1Den : ℝ) := by
      have : (R1Den : ℝ) < (R1Num : ℝ) := Int.cast_lt.mpr hR1Gt
      linarith
    have h1 : r - 1 < ((R1Num : ℝ) - (R1Den : ℝ)) / (R1Den : ℝ) := by
      have hr2 : r < (R1Num : ℝ) / (R1Den : ℝ) := hr.2
      rw [sub_div, div_self (Int.cast_ne_zero.mpr hR1Den.ne')]
      linarith
    dsimp only [t]
    rw [div_lt_iff₀ hnum]
    have hmul : (R1Den : ℝ) * (r - 1) < (R1Num : ℝ) - (R1Den : ℝ) :=
      (lt_div_iff₀' (Int.cast_pos.mpr hR1Den)).mp h1
    nlinarith [show (0 : ℝ) < N from Nat.cast_pos.mpr hN]
  let i : ℕ := Nat.floor t
  have hi_lt : i < N := Nat.floor_lt ht_pos.le |>.mpr ht_lt
  have hi_le : (i : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have ht_le : t < ((i + 1 : ℕ) : ℝ) := by
    dsimp only [i]; push_cast; exact Nat.lt_floor_add_one t
  let den : ℕ := N * R1Den.toNat
  have hden_pos : 0 < den := Nat.mul_pos hN (by omega)
  have hden_cast : (den : ℝ) = (N : ℝ) * (R1Den : ℝ) := by
    have h1 : (R1Den.toNat : ℤ) = R1Den := by omega
    dsimp only [den]; push_cast; rw [show (R1Den.toNat : ℝ) = (R1Den : ℝ) by exact_mod_cast h1]
  let nLo : ℤ := (N : ℤ) * R1Den + (i : ℤ) * (R1Num - R1Den)
  let nHi : ℤ := (N : ℤ) * R1Den + ((i + 1 : ℕ) : ℤ) * (R1Num - R1Den)
  let rBox : DInt := ⟨fdivZ (nLo * (dScale : ℤ)) den, cdivZ (nHi * (dScale : ℤ)) den⟩
  have hr_mem : rBox.Mem r := by
    rw [DInt.mem_iff]
    have hlo_real : (nLo : ℝ) / (den : ℝ) ≤ r := by
      rw [hden_cast, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hN) (Int.cast_pos.mpr hR1Den))]
      dsimp only [nLo]; push_cast
      have hnum : 0 < (R1Num : ℝ) - (R1Den : ℝ) := by
        have : (R1Den : ℝ) < (R1Num : ℝ) := Int.cast_lt.mpr hR1Gt; linarith
      have hi_t := (le_div_iff₀ hnum).mp hi_le
      linarith
    have hhi_real : r ≤ (nHi : ℝ) / (den : ℝ) := by
      rw [hden_cast, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hN) (Int.cast_pos.mpr hR1Den))]
      dsimp only [nHi]; push_cast
      have hnum : 0 < (R1Num : ℝ) - (R1Den : ℝ) := by
        have : (R1Den : ℝ) < (R1Num : ℝ) := Int.cast_lt.mpr hR1Gt; linarith
      have ht_i := (div_lt_iff₀ hnum).mp ht_lt
      have ht_i' : (N : ℝ) * (R1Den : ℝ) * (r - 1) ≤
          ((i : ℝ) + 1) * ((R1Num : ℝ) - (R1Den : ℝ)) := by
        have := (div_lt_iff₀ hnum).mp ht_le
        push_cast at this; linarith
      linarith
    have hf := (DInt.ofFrac_mem nLo hden_pos)
    have hc := (DInt.ofFrac_mem nHi hden_pos)
    rw [DInt.mem_iff] at hf hc
    exact ⟨hf.1.trans hlo_real, hhi_real.trans hc.2⟩
  dsimp only [checkCut1D] at hcheck
  obtain ⟨P, sqP, t1, t2, hP_opt, hsqP_opt, ht1_opt, ht2_opt, hcb⟩ :=
    checkCut1D_go_mem hcheck i hi_lt
  have h1_mem : (DInt.ofNat 1).Mem (1 : ℝ) := by simpa using DInt.ofNat_mem 1
  have h2_mem : (DInt.ofNat 2).Mem (2 : ℝ) := by simpa using DInt.ofNat_mem 2
  have hz_mem := DInt.mul_mem hrho hr_mem
  have h1b_mem := DInt.sub_mem h1_mem (DInt.pow_mem hz_mem w.b)
  have hQ_mem := evalDPoly_mem hqs hr_mem
  obtain ⟨h1b_pos, hP_mem⟩ := optDiv_mem hP_opt hQ_mem h1b_mem
  obtain ⟨hP_nn, hsqP_mem⟩ := fastOptSqrt_mem hsqP_opt hP_mem
  have hrho_r_gt : rho w < rho w * r := lt_mul_of_one_lt_right (rho_pos w) hr.1
  have hcp_neg : charPoly w (rho w * r) < 0 := charPoly_neg_of_rho_lt hrho_r_gt hr_lt1.le
  have hQ_pos : 0 < evalRPoly qr r := by
    have hp := hpoly r
    have hr1 := hr.1
    nlinarith
  have hP_pos : 0 < slitModelPR w qr r := div_pos hQ_pos h1b_pos
  have hzd_mem := DInt.pow_mem hz_mem w.d
  have hz2c_mem := DInt.pow_mem hz_mem (2 * w.c)
  have hzTail_mem := DInt.pow_mem hz_mem (w.a + w.b * M)
  have ht1_mem := (optDiv_mem ht1_opt h1_mem (DInt.mul_mem h2_mem hzd_mem)).2
  have hdenInner_mem := DInt.add_mem (DInt.mul_mem hz2c_mem (DInt.sq_mem h1b_mem))
    (DInt.mul_mem (DInt.sub_mem hr_mem h1_mem) hP_mem)
  have ht2_mem := (optDiv_mem ht2_opt hzTail_mem (DInt.mul_mem h1b_mem hdenInner_mem)).2
  have hg_mem := DInt.mul_mem hsqP_mem (DInt.sub_mem ht1_mem ht2_mem)
  rw [DInt.mem_iff] at hg_mem
  have hcDen_pos : 0 < cBranchDen.toNat := by omega
  have hcDen_cast : (cBranchDen.toNat : ℝ) = (cBranchDen : ℝ) := by
    exact_mod_cast (by omega : (cBranchDen.toNat : ℤ) = cBranchDen)
  have hcb_mem := DInt.ofFrac_mem cBranchNum hcDen_pos
  rw [DInt.mem_iff, hcDen_cast] at hcb_mem
  have hcb_le : ((DInt.ofFrac cBranchNum cBranchDen.toNat).hi : ℝ) / (dScale : ℝ) ≤
      ((sqP.mul (t1.sub t2)).lo : ℝ) / (dScale : ℝ) :=
    div_le_div_of_nonneg_right (Int.cast_le.mpr hcb) dScale_pos_real.le
  have hcut_fac : (cBranchNum : ℝ) / (cBranchDen : ℝ) ≤
      Real.sqrt (slitModelPR w qr r) *
        (1 / (2 * (rho w * r) ^ w.d) -
          (rho w * r) ^ (w.a + w.b * M) /
            ((1 - (rho w * r) ^ w.b) *
              ((rho w * r) ^ (2 * w.c) * (1 - (rho w * r) ^ w.b) ^ 2 +
                (r - 1) * slitModelPR w qr r))) :=
    hcb_mem.2.trans (hcb_le.trans hg_mem.1)
  refine ⟨hP_pos, ?_⟩
  rw [slitModelCutFun_im w qr M hpoly hr.1 hr_lt1 hP_pos, mul_comm (Real.sqrt (r - 1))]
  exact mul_le_mul_of_nonneg_right hcut_fac (Real.sqrt_nonneg _)


end Papers.arxiv_1509_06139
