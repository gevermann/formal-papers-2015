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

public import Papers.arxiv_1509_06139.BoundingSeries
public import Papers.arxiv_1509_06139.Puiseux

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Characteristic Polynomial, Dominant Singularity `ρ`, and Daffodil Strict Dominance

This module sets up the analytic ingredients around the characteristic singularity `rho w` from
Section 2 of `arXiv:1509.06139v1`:

1. **Characteristic polynomial `charPoly` / `charPolyC` and `rho w`**: strict decrease on `[0, 1]`,
   unique root `rho w ∈ (0, 1)`, sign on `[0, 1]`, and strict negativity of `deriv (charPolyC w)`
   at `rho w`.
2. **Geometric series and Daffodil dominance**: `invOneSubPow`, `varSeries_onOpenDisc`,
   `evalAt_varSeries`, `charRatioSeries`, and `one_sub_evalAt_charRatioSeries_re_pos` showing
   `Re(1 - F(z)) > 0` on `closedBall 0 (rho w) \ {rho w}`.
3. **Expansion constants and ball differentiability**: `aInf w > 0`, `bInf w < 0`, and
   `differentiableOn_evalAt_ball`.

## Source correspondence

- Characteristic polynomial `f(z) = (1 - z^b)(1 - z^c)^2 - 4 z^{a+d}`, unique root `ρ ∈ (0, 1)`,
  derivative at `ρ`, `a_∞ > 0`, and `b_∞ < 0` (Proposition 1,
  `arxiv_ver.tex:208-225`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Open-Disc Evaluation Helpers -/

theorem onOpenDisc_evalAt_sub {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A]
    [IsBoundedSMul R A] [CompleteSpace A] {R₀ : ℝ} {f g : R⟦X⟧} {b : A}
    (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) (hb : ‖b‖ < R₀) :
    (f - g).evalAt b = f.evalAt b - g.evalAt b := by
  have h1 : f - g = f + (-1 : R) • g := by rw [sub_eq_add_neg, neg_one_smul]
  rw [h1, OnOpenDisc.evalAt_add hf (hg.smul (-1)) hb, OnOpenDisc.evalAt_smul hg (-1) hb,
    neg_one_smul, sub_eq_add_neg]

theorem onOpenDisc_evalAt_pow {R A : Type*} [NormedCommRing R] [NormedRing A] [Algebra R A]
    [IsBoundedSMul R A] [CompleteSpace A] {R₀ : ℝ} {f : R⟦X⟧} {b : A}
    (hf : f.OnOpenDisc R₀) (n : ℕ) (hb : ‖b‖ < R₀) :
    (f ^ n).evalAt b = f.evalAt b ^ n := by
  induction n with
  | zero => simp [evalAt_one]
  | succ n ih =>
    rw [pow_succ, OnOpenDisc.evalAt_mul (hf.pow n) hf hb, ih, pow_succ]

/-! ### Characteristic Polynomial `charPoly` and Unique Dominant Singularity `ρ` -/

/-- The characteristic polynomial `f(z) = (1 - z^b)(1 - z^c)^2 - 4 z^{a+d}`
(`arxiv_ver.tex:209`). -/
@[expose]
def charPoly (w : SizeWeights) (x : ℝ) : ℝ :=
  (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 - 4 * x ^ (w.a + w.d)

/-- Complex version of the characteristic polynomial `charPoly`. -/
@[expose]
def charPolyC (w : SizeWeights) (z : ℂ) : ℂ :=
  (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d)

theorem charPoly_def (w : SizeWeights) (x : ℝ) :
    charPoly w x = (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 - 4 * x ^ (w.a + w.d) := rfl

theorem charPolyC_def (w : SizeWeights) (z : ℂ) :
    charPolyC w z = (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d) := rfl

@[simp] theorem charPolyC_ofReal (w : SizeWeights) (x : ℝ) :
    charPolyC w (x : ℂ) = (charPoly w x : ℂ) := by
  simp only [charPolyC_def, charPoly_def]; push_cast; rfl

theorem charPoly_zero (w : SizeWeights) [hw : IsAdmissible w] : charPoly w 0 = 1 := by
  have hb : w.b ≠ 0 := Nat.ne_of_gt hw.succ_pos
  have hc : w.c ≠ 0 := Nat.ne_of_gt hw.abs_pos
  have had : w.a + w.d ≠ 0 := Nat.ne_of_gt hw.add_pos
  rw [charPoly_def, zero_pow hb, zero_pow hc, zero_pow had]
  norm_num

theorem charPoly_one (w : SizeWeights) : charPoly w 1 = -4 := by
  simp [charPoly_def]

theorem continuous_charPoly (w : SizeWeights) : Continuous (charPoly w) := by
  unfold charPoly; fun_prop

theorem strictAntiOn_charPoly (w : SizeWeights) [hw : IsAdmissible w] :
    StrictAntiOn (charPoly w) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1
  have hy1 : y ≤ 1 := hy.2
  have hb : 0 < w.b := hw.succ_pos
  have hc : 0 < w.c := hw.abs_pos
  have had : 0 < w.a + w.d := hw.add_pos
  have hxb_lt : x ^ w.b < y ^ w.b := pow_lt_pow_left₀ hxy hx0 hb.ne'
  have hxc_lt : x ^ w.c < y ^ w.c := pow_lt_pow_left₀ hxy hx0 hc.ne'
  have hyb_nn : 0 ≤ 1 - y ^ w.b := sub_nonneg.mpr (pow_le_one₀ (hx0.trans hxy.le) hy1)
  have hyc_nn : 0 ≤ 1 - y ^ w.c := sub_nonneg.mpr (pow_le_one₀ (hx0.trans hxy.le) hy1)
  have hxc_pos : 0 < 1 - x ^ w.c := sub_pos.mpr (pow_lt_one₀ hx0 (hxy.trans_le hy1) hc.ne')
  have h1 : (1 - y ^ w.b) * (1 - y ^ w.c) ^ 2 < (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 := by
    have hsq : (1 - y ^ w.c) ^ 2 < (1 - x ^ w.c) ^ 2 := by
      have : 1 - y ^ w.c < 1 - x ^ w.c := by linarith
      nlinarith [hyc_nn, hxc_pos]
    have h1b : 1 - y ^ w.b < 1 - x ^ w.b := by linarith
    calc (1 - y ^ w.b) * (1 - y ^ w.c) ^ 2
        ≤ (1 - x ^ w.b) * (1 - y ^ w.c) ^ 2 := mul_le_mul_of_nonneg_right h1b.le (sq_nonneg _)
      _ < (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 :=
          mul_lt_mul_of_pos_left hsq (by linarith [hyb_nn, h1b])
  have h2 : 4 * x ^ (w.a + w.d) < 4 * y ^ (w.a + w.d) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx0 had.ne') (by norm_num)
  dsimp only [charPoly]; linarith

private lemma existsUnique_root_charPoly (w : SizeWeights) [IsAdmissible w] :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo (0 : ℝ) 1 ∧ charPoly w ρ = 0 := by
  have hiv := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_charPoly w).continuousOn
  have h0_mem_iv : (0 : ℝ) ∈ Set.Icc (charPoly w 1) (charPoly w 0) := by
    rw [charPoly_zero, charPoly_one]; constructor <;> norm_num
  obtain ⟨ρ, hρ_Icc, hρ_eq⟩ := hiv h0_mem_iv
  have hρ_pos : 0 < ρ := by
    rcases eq_or_lt_of_le hρ_Icc.1 with rfl | hlt
    · exfalso; rw [charPoly_zero] at hρ_eq; norm_num at hρ_eq
    · exact hlt
  have hρ_lt1 : ρ < 1 := by
    rcases eq_or_lt_of_le hρ_Icc.2 with rfl | hlt
    · exfalso; rw [charPoly_one] at hρ_eq; norm_num at hρ_eq
    · exact hlt
  refine ⟨ρ, ⟨⟨hρ_pos, hρ_lt1⟩, hρ_eq⟩, ?_⟩
  rintro ρ' ⟨hρ'_Ioo, hρ'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictAntiOn_charPoly w ⟨hρ'_Ioo.1.le, hρ'_Ioo.2.le⟩ hρ_Icc hlt).ne
      (hρ_eq.trans hρ'_eq.symm)
  · exact (strictAntiOn_charPoly w hρ_Icc ⟨hρ'_Ioo.1.le, hρ'_Ioo.2.le⟩ hgt).ne
      (hρ'_eq.trans hρ_eq.symm)

/-- The dominant singularity `ρ ∈ (0, 1)` of `L_∞(z)` (Proposition 1), defined as
the unique root of `charPoly w` in `(0, 1)`. -/
noncomputable def rho (w : SizeWeights) [IsAdmissible w] : ℝ :=
  Classical.choose (existsUnique_root_charPoly w).exists

theorem rho_pos (w : SizeWeights) [IsAdmissible w] : 0 < rho w :=
  (Classical.choose_spec (existsUnique_root_charPoly w).exists).1.1

theorem rho_lt_one (w : SizeWeights) [IsAdmissible w] : rho w < 1 :=
  (Classical.choose_spec (existsUnique_root_charPoly w).exists).1.2

theorem charPoly_rho (w : SizeWeights) [IsAdmissible w] : charPoly w (rho w) = 0 :=
  (Classical.choose_spec (existsUnique_root_charPoly w).exists).2

theorem rho_eq_of_mem_Ioo {w : SizeWeights} [IsAdmissible w] {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hfx : charPoly w x = 0) : x = rho w :=
  (existsUnique_root_charPoly w).unique ⟨hx, hfx⟩ ⟨⟨rho_pos w, rho_lt_one w⟩, charPoly_rho w⟩

theorem charPoly_pos_of_lt_rho {w : SizeWeights} [IsAdmissible w] {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < rho w) : 0 < charPoly w x := by
  rw [← charPoly_rho w]
  exact strictAntiOn_charPoly w ⟨hx0, (hx.trans (rho_lt_one w)).le⟩
    ⟨(rho_pos w).le, (rho_lt_one w).le⟩ hx

theorem charPoly_neg_of_rho_lt {w : SizeWeights} [IsAdmissible w] {x : ℝ}
    (hx : rho w < x) (hx1 : x ≤ 1) : charPoly w x < 0 := by
  rw [← charPoly_rho w]
  exact strictAntiOn_charPoly w ⟨(rho_pos w).le, (rho_lt_one w).le⟩
    ⟨(rho_pos w).le.trans hx.le, hx1⟩ hx

/-- Formula for the complex derivative of `charPolyC w` at `rho w` as a real number. -/
theorem deriv_charPolyC_rho_eq (w : SizeWeights) [IsAdmissible w] :
    deriv (charPolyC w) (rho w : ℂ) =
      ((-(w.b : ℝ) * (rho w) ^ (w.b - 1) * (1 - (rho w) ^ w.c) ^ 2 -
        2 * (w.c : ℝ) * (rho w) ^ (w.c - 1) * (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) -
        4 * ((w.a + w.d : ℕ) : ℝ) * (rho w) ^ (w.a + w.d - 1) : ℝ) : ℂ) := by
  let p : ℂ := (rho w : ℂ)
  have hd1 : HasDerivAt (fun z : ℂ ↦ 1 - z ^ w.b) (-(w.b : ℂ) * p ^ (w.b - 1)) p := by
    have := (hasDerivAt_pow w.b p).const_sub (1 : ℂ)
    simpa [mul_comm] using this
  have hd2 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ w.c) ^ 2)
      (2 * (1 - p ^ w.c) * (-(w.c : ℂ) * p ^ (w.c - 1))) p := by
    have hc1 := ((hasDerivAt_pow w.c p).const_sub (1 : ℂ)).pow 2
    have hc2 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ w.c) ^ 2)
        (2 * (1 - p ^ w.c) * (-(w.c : ℂ) * p ^ (w.c - 1))) p := by
      convert hc1 using 1; ring
    exact hc2
  have hd3 : HasDerivAt (fun z : ℂ ↦ 4 * z ^ (w.a + w.d))
      (4 * (((w.a + w.d : ℕ) : ℂ) * p ^ (w.a + w.d - 1))) p :=
    (hasDerivAt_pow (w.a + w.d) p).const_mul 4
  have hfn : (fun z : ℂ ↦ (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d)) =
      charPolyC w := funext fun _ ↦ rfl
  have htot : HasDerivAt (charPolyC w)
      ((-(w.b : ℂ) * p ^ (w.b - 1)) * (1 - p ^ w.c) ^ 2 +
        (1 - p ^ w.b) * (2 * (1 - p ^ w.c) * (-(w.c : ℂ) * p ^ (w.c - 1))) -
        4 * (((w.a + w.d : ℕ) : ℂ) * p ^ (w.a + w.d - 1))) p := by
    rw [← hfn]
    exact (hd1.mul hd2).sub hd3
  rw [htot.deriv]
  push_cast [p]; ring

theorem deriv_charPolyC_rho_neg (w : SizeWeights) [hw : IsAdmissible w] :
    (deriv (charPolyC w) (rho w : ℂ)).re < 0 := by
  rw [deriv_charPolyC_rho_eq, Complex.ofReal_re]
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hb : (0 : ℝ) < w.b := Nat.cast_pos.mpr hw.succ_pos
  have hc : (0 : ℝ) < w.c := Nat.cast_pos.mpr hw.abs_pos
  have had : (0 : ℝ) < (w.a + w.d : ℕ) := Nat.cast_pos.mpr hw.add_pos
  have h1 : 0 < 1 - (rho w) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))
  have h2 : 0 < 1 - (rho w) ^ w.c :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.abs_pos))
  have ht1 : 0 ≤ (w.b : ℝ) * (rho w) ^ (w.b - 1) * (1 - (rho w) ^ w.c) ^ 2 := by positivity
  have ht2 : 0 ≤ 2 * (w.c : ℝ) * (rho w) ^ (w.c - 1) * (1 - (rho w) ^ w.b) *
      (1 - (rho w) ^ w.c) := by positivity
  have ht3 : 0 < 4 * ((w.a + w.d : ℕ) : ℝ) * (rho w) ^ (w.a + w.d - 1) := by positivity
  linarith

/-! ### Geometric Series Helpers and Daffodil Strict Dominance -/

/-- Auxiliary geometric-progression inverse series `(1 - X^k)⁻¹`. -/
noncomputable def invOneSubPow (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if k ∣ n then 1 else 0

theorem coeff_invOneSubPow (k n : ℕ) :
    coeff n (invOneSubPow k) = if k ∣ n then 1 else 0 := by
  rw [invOneSubPow, coeff_mk]

instance instHasNonnegCoeffsInvOneSubPow (k : ℕ) : HasNonnegCoeffs (invOneSubPow k) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_invOneSubPow]; split_ifs <;> norm_num

theorem invOneSubPow_onOpenDisc (k : ℕ) : (invOneSubPow k).OnOpenDisc 1 := by
  refine onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coeff_invOneSubPow]; split_ifs <;> norm_num

theorem one_sub_X_pow_mul_invOneSubPow {k : ℕ} (hk : 0 < k) :
    (1 - (X : PowerSeries ℝ) ^ k) * invOneSubPow k = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [coeff_invOneSubPow]
  rcases eq_or_ne n 0 with rfl | hn
  · have hnk : ¬ k ≤ 0 := by omega
    simp [hnk]
  · by_cases hkn : k ≤ n
    · have hdvd : k ∣ (n - k) ↔ k ∣ n := by
        conv_rhs => rw [show n = (n - k) + k by omega]
        rw [Nat.dvd_add_self_right]
      simp only [hkn, ↓reduceIte, hdvd, hn]; split_ifs <;> ring
    · have hndvd : ¬ k ∣ n := fun h ↦ by
        rcases h with ⟨q, hq⟩
        rcases q with _ | q
        · simp only [mul_zero] at hq; exact hn hq
        · have : k * (q + 1) ≥ k := Nat.le_mul_of_pos_right k (Nat.succ_pos q)
          omega
      simp [hkn, hndvd, hn]

theorem varSeries_onOpenDisc (w : SizeWeights) [IsAdmissible w] : (varSeries w).OnOpenDisc 1 := by
  refine onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coeff_varSeries]
  by_cases h : w.a ≤ n ∧ w.b ∣ (n - w.a) <;> simp [h]

theorem evalAt_varSeries (w : SizeWeights) [hw : IsAdmissible w] {z : ℂ} (hz : ‖z‖ < 1) :
    (varSeries w).evalAt z = z ^ w.a / (1 - z ^ w.b) := by
  have hb : 1 - z ^ w.b ≠ 0 := fun h0 ↦ by
    have h1 : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.succ_pos)]
  have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (one_sub_X_pow_mul_varSeries w)
  have hsub : ((1 - (X : PowerSeries ℝ) ^ w.b) : PowerSeries ℝ).OnOpenDisc 1 :=
    onOpenDisc_one.sub (onOpenDisc_X.pow w.b)
  rw [OnOpenDisc.evalAt_mul hsub (varSeries_onOpenDisc w) hz,
    onOpenDisc_evalAt_sub onOpenDisc_one (onOpenDisc_X.pow w.b) hz, evalAt_one,
    onOpenDisc_evalAt_pow onOpenDisc_X w.b hz,
    onOpenDisc_evalAt_pow onOpenDisc_X w.a hz, evalAt_X] at h1
  rw [eq_div_iff hb]; linear_combination h1

/-- Auxiliary power series `F(z) = 4 z^{a+d} / ((1 - z^b)(1 - z^c)^2)` governing the discriminant
`(1 - z^c)^2 (1 - F(z))` of Equation (2). -/
noncomputable def charRatioSeries (w : SizeWeights) : PowerSeries ℝ :=
  (4 : ℝ) • ((X : PowerSeries ℝ) ^ (w.a + w.d) * invOneSubPow w.b * invOneSubPow w.c ^ 2)

instance instHasNonnegCoeffsCharRatio (w : SizeWeights) :
    HasNonnegCoeffs (charRatioSeries w) := by
  unfold charRatioSeries
  exact HasNonnegCoeffs.smul (by norm_num) inferInstance

theorem charRatioSeries_onOpenDisc (w : SizeWeights) : (charRatioSeries w).OnOpenDisc 1 := by
  unfold charRatioSeries
  exact ((onOpenDisc_X.pow _).mul (invOneSubPow_onOpenDisc w.b) |>.mul
    ((invOneSubPow_onOpenDisc w.c).pow 2)).smul 4

theorem evalAt_charRatioSeries (w : SizeWeights) [hw : IsAdmissible w] {z : ℂ} (hz : ‖z‖ < 1) :
    (charRatioSeries w).evalAt z =
      4 * z ^ (w.a + w.d) / ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2) := by
  have hb : 1 - z ^ w.b ≠ 0 := fun h0 ↦ by
    have : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.succ_pos)]
  have hc : 1 - z ^ w.c ≠ 0 := fun h0 ↦ by
    have : ‖z‖ ^ w.c = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz (Nat.ne_of_gt hw.abs_pos)]
  have hmul_b : (1 - z ^ w.b) * (invOneSubPow w.b).evalAt z = 1 := by
    have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z)
      (one_sub_X_pow_mul_invOneSubPow hw.succ_pos)
    have hsub : ((1 - (X : PowerSeries ℝ) ^ w.b) : PowerSeries ℝ).OnOpenDisc 1 :=
      onOpenDisc_one.sub (onOpenDisc_X.pow w.b)
    rw [OnOpenDisc.evalAt_mul hsub (invOneSubPow_onOpenDisc w.b) hz,
      onOpenDisc_evalAt_sub onOpenDisc_one (onOpenDisc_X.pow w.b) hz, evalAt_one,
      onOpenDisc_evalAt_pow onOpenDisc_X w.b hz, evalAt_X] at h1
    simpa [evalAt_one] using h1
  have hmul_c : (1 - z ^ w.c) * (invOneSubPow w.c).evalAt z = 1 := by
    have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z)
      (one_sub_X_pow_mul_invOneSubPow hw.abs_pos)
    have hsub : ((1 - (X : PowerSeries ℝ) ^ w.c) : PowerSeries ℝ).OnOpenDisc 1 :=
      onOpenDisc_one.sub (onOpenDisc_X.pow w.c)
    rw [OnOpenDisc.evalAt_mul hsub (invOneSubPow_onOpenDisc w.c) hz,
      onOpenDisc_evalAt_sub onOpenDisc_one (onOpenDisc_X.pow w.c) hz, evalAt_one,
      onOpenDisc_evalAt_pow onOpenDisc_X w.c hz, evalAt_X] at h1
    simpa [evalAt_one] using h1
  have hinv_b := eq_inv_of_mul_eq_one_right hmul_b
  have hinv_c := eq_inv_of_mul_eq_one_right hmul_c
  unfold charRatioSeries
  rw [OnOpenDisc.evalAt_smul
      (((onOpenDisc_X.pow _).mul (invOneSubPow_onOpenDisc w.b)).mul
        ((invOneSubPow_onOpenDisc w.c).pow 2)) 4 hz,
    OnOpenDisc.evalAt_mul ((onOpenDisc_X.pow _).mul (invOneSubPow_onOpenDisc w.b))
      ((invOneSubPow_onOpenDisc w.c).pow 2) hz,
    OnOpenDisc.evalAt_mul (onOpenDisc_X.pow _) (invOneSubPow_onOpenDisc w.b) hz,
    onOpenDisc_evalAt_pow onOpenDisc_X (w.a + w.d) hz,
    onOpenDisc_evalAt_pow (invOneSubPow_onOpenDisc w.c) 2 hz, evalAt_X, hinv_b, hinv_c]
  simp only [Complex.real_smul, Complex.ofReal_ofNat]
  field_simp [hb, hc]

theorem evalAt_charRatioSeries_rho (w : SizeWeights) [hw : IsAdmissible w] :
    (charRatioSeries w).evalAt (rho w) = 1 := by
  have hz : ‖(rho w : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]; exact rho_lt_one w
  have hc := evalAt_charRatioSeries w hz
  rw [evalAt_complex_ofReal] at hc
  have hcp := charPoly_rho w
  rw [charPoly_def] at hcp
  have h1b : (1 - (rho w : ℂ) ^ w.b) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr
      (pow_lt_one₀ (rho_pos w).le (rho_lt_one w) (Nat.ne_of_gt hw.succ_pos))).ne'
  have h1c : (1 - (rho w : ℂ) ^ w.c) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr
      (pow_lt_one₀ (rho_pos w).le (rho_lt_one w) (Nat.ne_of_gt hw.abs_pos))).ne'
  have hc' : (((charRatioSeries w).evalAt (rho w) : ℝ) : ℂ) = (1 : ℂ) := by
    rw [hc, div_eq_one_iff_eq (mul_ne_zero h1b (pow_ne_zero 2 h1c))]
    exact_mod_cast (sub_eq_zero.mp hcp).symm
  exact Complex.ofReal_inj.mp hc'

private lemma coeff_charRatioSeries_pos (w : SizeWeights) :
    0 < coeff (w.a + w.d) (charRatioSeries w) ∧
      0 < coeff (w.a + w.d + w.b) (charRatioSeries w) ∧
      0 < coeff (w.a + w.d + w.c) (charRatioSeries w) := by
  have h0c2 : coeff 0 (invOneSubPow w.c ^ 2) = 1 := by
    rw [sq, coeff_mul]; simp [coeff_invOneSubPow]
  have hb_ge : 1 ≤ coeff w.b (invOneSubPow w.b * invOneSubPow w.c ^ 2) := by
    let g : ℕ × ℕ → ℝ := fun ij ↦ coeff ij.1 (invOneSubPow w.b) * coeff ij.2 (invOneSubPow w.c ^ 2)
    have hmem : (w.b, 0) ∈ Finset.antidiagonal w.b := Finset.mem_antidiagonal.mpr (add_zero w.b)
    have hle := Finset.single_le_sum (f := g)
      (fun ij _ ↦ mul_nonneg (coeff_nonneg _ ij.1) (coeff_nonneg _ ij.2)) hmem
    have hval : g (w.b, 0) = 1 := by dsimp [g]; rw [coeff_invOneSubPow]; simp [h0c2]
    rw [coeff_mul]; linarith
  have hc_ge : 1 ≤ coeff w.c (invOneSubPow w.b * invOneSubPow w.c ^ 2) := by
    have hcc : 1 ≤ coeff w.c (invOneSubPow w.c ^ 2) := by
      let g : ℕ × ℕ → ℝ := fun ij ↦ coeff ij.1 (invOneSubPow w.c) * coeff ij.2 (invOneSubPow w.c)
      have hmem : (w.c, 0) ∈ Finset.antidiagonal w.c := Finset.mem_antidiagonal.mpr (add_zero w.c)
      have hle := Finset.single_le_sum (f := g)
        (fun ij _ ↦ mul_nonneg (coeff_nonneg _ ij.1) (coeff_nonneg _ ij.2)) hmem
      have hval : g (w.c, 0) = 1 := by dsimp [g]; simp [coeff_invOneSubPow]
      rw [sq, coeff_mul]; linarith
    let g : ℕ × ℕ → ℝ := fun ij ↦ coeff ij.1 (invOneSubPow w.b) * coeff ij.2 (invOneSubPow w.c ^ 2)
    have hmem : (0, w.c) ∈ Finset.antidiagonal w.c := Finset.mem_antidiagonal.mpr (zero_add w.c)
    have hle := Finset.single_le_sum (f := g)
      (fun ij _ ↦ mul_nonneg (coeff_nonneg _ ij.1) (coeff_nonneg _ ij.2)) hmem
    have h0b : coeff 0 (invOneSubPow w.b) = 1 := by simp [coeff_invOneSubPow]
    have hval : g (0, w.c) = coeff w.c (invOneSubPow w.c ^ 2) := by dsimp [g]; rw [h0b, one_mul]
    rw [coeff_mul]; linarith
  have hcoeff : ∀ k : ℕ, coeff (w.a + w.d + k) (charRatioSeries w) =
      4 * coeff k (invOneSubPow w.b * invOneSubPow w.c ^ 2) := fun k ↦ by
    unfold charRatioSeries
    rw [coeff_smul, smul_eq_mul, mul_assoc, coeff_X_pow_mul']
    split_ifs with h
    · rw [Nat.add_sub_cancel_left]
    · omega
  refine ⟨?_, ?_, ?_⟩
  · have := hcoeff 0; rw [add_zero] at this
    rw [this, coeff_mul]
    simp [coeff_invOneSubPow, h0c2]
  · rw [hcoeff w.b]; linarith
  · rw [hcoeff w.c]; linarith

private lemma unit_eq_one_of_pow_gcd_eq_one {w : SizeWeights} [hw : IsAdmissible w] {u : ℂ}
    (hb : u ^ w.b = 1) (hc : u ^ w.c = 1) (had : u ^ (w.a + w.d) = 1) : u = 1 := by
  have hbc : u ^ Nat.gcd w.c (w.a + w.d) = 1 :=
    (pow_gcd_eq_one (a := u)).mpr ⟨hc, had⟩
  have hall : u ^ Nat.gcd w.b (Nat.gcd w.c (w.a + w.d)) = 1 :=
    (pow_gcd_eq_one (a := u)).mpr ⟨hb, hbc⟩
  simpa [hw.gcd_eq_one] using hall

/-- Daffodil strict positivity of `Re(1 - F(z))` on `closedBall 0 (rho w) \ {rho w}`. -/
theorem one_sub_evalAt_charRatioSeries_re_pos (w : SizeWeights) [hw : IsAdmissible w]
    {z : ℂ} (hz_norm : ‖z‖ ≤ rho w) (hz_ne : z ≠ (rho w : ℂ)) :
    0 < (1 - (charRatioSeries w).evalAt z).re := by
  have hF_disc := charRatioSeries_onOpenDisc w
  have hr1 := rho_lt_one w
  have hr0 := rho_pos w
  have hpos := coeff_charRatioSeries_pos w
  rcases eq_or_lt_of_le hz_norm with heq | hlt
  · have hz_lt1 : ‖z‖ < 1 := heq.symm ▸ hr1
    have hz0 : 0 < ‖z‖ := heq ▸ hr0
    by_cases hpow_b : z ^ w.b / (‖z‖ : ℂ) ^ w.b = 1
    · by_cases hpow_c : z ^ w.c / (‖z‖ : ℂ) ^ w.c = 1
      · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
        let u : ℂ := z / (‖z‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by simp [u, hz0.ne']
        have hub : u ^ w.b = 1 := by simpa [u, div_pow] using hpow_b
        have huc : u ^ w.c = 1 := by simpa [u, div_pow] using hpow_c
        have huad_ne : u ^ (w.a + w.d) ≠ 1 := fun had ↦ hz_ne <| by
          have hu1 := unit_eq_one_of_pow_gcd_eq_one hub huc had
          have hzx : z = (‖z‖ : ℂ) := by
            simpa [u, div_mul_cancel₀ _ hnorm_ne] using congrArg (· * (‖z‖ : ℂ)) hu1
          rw [hzx, heq]
        have hzb : z ^ w.b = (rho w : ℂ) ^ w.b := by
          have h1 := congrArg (· * (‖z‖ : ℂ) ^ w.b) hpow_b
          rw [div_mul_cancel₀ _ (pow_ne_zero _ hnorm_ne), one_mul] at h1
          simpa [heq] using h1
        have hzc : z ^ w.c = (rho w : ℂ) ^ w.c := by
          have h1 := congrArg (· * (‖z‖ : ℂ) ^ w.c) hpow_c
          rw [div_mul_cancel₀ _ (pow_ne_zero _ hnorm_ne), one_mul] at h1
          simpa [heq] using h1
        have hFz : (charRatioSeries w).evalAt z = u ^ (w.a + w.d) := by
          rw [evalAt_charRatioSeries w hz_lt1, hzb, hzc]
          have hcp : (1 - (rho w : ℂ) ^ w.b) * (1 - (rho w : ℂ) ^ w.c) ^ 2 =
              4 * (rho w : ℂ) ^ (w.a + w.d) := by
            exact_mod_cast (sub_eq_zero.mp (charPoly_rho w))
          have hz_eq : z = u * (rho w : ℂ) := by
            simp [u, heq, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
          rw [hcp, hz_eq, mul_pow]
          field_simp [Complex.ofReal_ne_zero.mpr hr0.ne']
        rw [hFz]
        have huad_norm : ‖u ^ (w.a + w.d)‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
        have hre_lt : (u ^ (w.a + w.d)).re < 1 := by
          by_contra hge
          push Not at hge
          have hsq := Complex.normSq_eq_norm_sq (u ^ (w.a + w.d))
          rw [huad_norm, one_pow, Complex.normSq_apply] at hsq
          have him0 : (u ^ (w.a + w.d)).im = 0 := by
            nlinarith [sq_nonneg (u ^ (w.a + w.d)).im]
          have hre1 : (u ^ (w.a + w.d)).re = 1 := by nlinarith
          exact huad_ne (Complex.ext hre1 him0)
        simpa using sub_pos.mpr hre_lt
      · have hne : z ^ (w.a + w.d) / (‖z‖ : ℂ) ^ (w.a + w.d) ≠
            z ^ (w.a + w.d + w.c) / (‖z‖ : ℂ) ^ (w.a + w.d + w.c) := fun heq' ↦ by
          apply hpow_c
          have h0 : z ^ (w.a + w.d) / (‖z‖ : ℂ) ^ (w.a + w.d) ≠ 0 :=
            div_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hz0))
              (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz0.ne'))
          apply mul_left_cancel₀ h0
          rw [mul_one, ← mul_div_mul_comm, ← pow_add, ← pow_add, heq']
        have hlt_F := norm_evalAt_complex_lt_of_unit_pow_ne hF_disc hz0 hz_lt1 hpos.1 hpos.2.2 hne
        rw [heq, evalAt_charRatioSeries_rho] at hlt_F
        have hre_le := Complex.re_le_norm ((charRatioSeries w).evalAt z)
        simp only [Complex.sub_re, Complex.one_re]; linarith
    · have hne : z ^ (w.a + w.d) / (‖z‖ : ℂ) ^ (w.a + w.d) ≠
          z ^ (w.a + w.d + w.b) / (‖z‖ : ℂ) ^ (w.a + w.d + w.b) := fun heq' ↦ by
        apply hpow_b
        have h0 : z ^ (w.a + w.d) / (‖z‖ : ℂ) ^ (w.a + w.d) ≠ 0 :=
          div_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hz0))
            (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz0.ne'))
        apply mul_left_cancel₀ h0
        rw [mul_one, ← mul_div_mul_comm, ← pow_add, ← pow_add, heq']
      have hlt_F := norm_evalAt_complex_lt_of_unit_pow_ne hF_disc hz0 hz_lt1 hpos.1 hpos.2.1 hne
      rw [heq, evalAt_charRatioSeries_rho] at hlt_F
      have hre_le := Complex.re_le_norm ((charRatioSeries w).evalAt z)
      simp only [Complex.sub_re, Complex.one_re]; linarith
  · have hle_F := norm_evalAt_complex_le hF_disc (hlt.trans hr1)
    have hlt_eval : (charRatioSeries w).evalAt ‖z‖ < (charRatioSeries w).evalAt (rho w) := by
      have had := hw.add_pos
      have hs : HasSum (fun n ↦ coeff n (charRatioSeries w) • ‖z‖ ^ n)
          ((charRatioSeries w).evalAt ‖z‖) :=
        hF_disc.hasSum_evalAt (by rw [Real.norm_of_nonneg (norm_nonneg z)]; exact hlt.trans hr1)
      have hsρ : HasSum (fun n ↦ coeff n (charRatioSeries w) • (rho w) ^ n)
          ((charRatioSeries w).evalAt (rho w)) :=
        hF_disc.hasSum_evalAt (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
      have hle_all : ∀ n, coeff n (charRatioSeries w) • ‖z‖ ^ n ≤
          coeff n (charRatioSeries w) • (rho w) ^ n := fun n ↦
        smul_le_smul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hlt.le n) (coeff_nonneg _ n)
      have hlt_at : coeff (w.a + w.d) (charRatioSeries w) • ‖z‖ ^ (w.a + w.d) <
          coeff (w.a + w.d) (charRatioSeries w) • (rho w) ^ (w.a + w.d) :=
        smul_lt_smul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg z) (Nat.ne_of_gt had)) hpos.1
      rw [evalAt_def, evalAt_def]
      exact Summable.tsum_lt_tsum hle_all hlt_at hs.summable hsρ.summable
    rw [evalAt_charRatioSeries_rho] at hlt_eval
    have hre_le := Complex.re_le_norm ((charRatioSeries w).evalAt z)
    simp only [Complex.sub_re, Complex.one_re]; linarith

/-! ### Expansion Constants and Open-Ball Holomorphy -/

/-- Constant term `a_∞ = L_∞(ρ) = (1 - ρ^c) / (2 ρ^d) > 0` (`arxiv_ver.tex:214, 223`). -/
noncomputable def aInf (w : SizeWeights) [IsAdmissible w] : ℝ :=
  (1 - (rho w) ^ w.c) / (2 * (rho w) ^ w.d)

theorem aInf_def (w : SizeWeights) [IsAdmissible w] :
    aInf w = (1 - (rho w) ^ w.c) / (2 * (rho w) ^ w.d) := by rfl

theorem aInf_pos (w : SizeWeights) [hw : IsAdmissible w] : 0 < aInf w := by
  unfold aInf
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hnum : 0 < 1 - (rho w) ^ w.c :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.abs_pos))
  positivity

/-- Leading square-root coefficient `b_∞ < 0` (`arxiv_ver.tex:214, 224`):
`b_∞ = -√(-ρ charPoly'(ρ) / (1 - ρ^b)) / (2 ρ^d)`. -/
noncomputable def bInf (w : SizeWeights) [IsAdmissible w] : ℝ :=
  -Real.sqrt (-(rho w * (deriv (charPolyC w) (rho w : ℂ)).re) / (1 - (rho w) ^ w.b)) /
    (2 * (rho w) ^ w.d)

theorem bInf_def (w : SizeWeights) [IsAdmissible w] :
    bInf w = -Real.sqrt (-(rho w * (deriv (charPolyC w) (rho w : ℂ)).re) / (1 - (rho w) ^ w.b)) /
      (2 * (rho w) ^ w.d) := by rfl

theorem bInf_neg (w : SizeWeights) [hw : IsAdmissible w] : bInf w < 0 := by
  unfold bInf
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hd_neg := deriv_charPolyC_rho_neg w
  have h1b : 0 < 1 - (rho w) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))
  have hsqrt : 0 < Real.sqrt
      (-(rho w * (deriv (charPolyC w) (rho w : ℂ)).re) / (1 - (rho w) ^ w.b)) :=
    Real.sqrt_pos.mpr (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hr0 hd_neg)) h1b)
  have hden : 0 < 2 * (rho w) ^ w.d := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsqrt) hden

theorem differentiableOn_evalAt_ball {f : ℝ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hrad : ENNReal.ofReal r ≤ f.radius) :
    DifferentiableOn ℂ (fun z : ℂ ↦ f.evalAt z) (Metric.ball 0 r) := by
  let fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  let F : ℂ → ℂ := fc.evalAt
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hfc_rad : f.radius = p.radius := by
    rw [← radius_map (algebraMap ℝ ℂ) (fun x ↦ Complex.norm_real x) (f := f)]
    exact radius_eq_radius_ofScalars ℂ fc
  have hpos : 0 < p.radius := (ENNReal.ofReal_pos.mpr hr).trans_le (hrad.trans_eq hfc_rad)
  have hfps : HasFPowerSeriesOnBall F p 0 p.radius := by
    have hsum : F = p.sum := funext fun z ↦ evalAt_eq_ofScalarsSum fc z
    exact hsum ▸ p.hasFPowerSeriesOnBall hpos
  have han : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r) :=
    (Metric.eball_ofReal (x := (0 : ℂ)) (ε := r) ▸
      hfps.analyticOnNhd.mono (Metric.eball_subset_eball (hrad.trans_eq hfc_rad)))
  refine han.differentiableOn.congr fun z _ ↦ ?_
  exact (evalAt_map_algebraMap f z).symm

end Papers.arxiv_1509_06139
