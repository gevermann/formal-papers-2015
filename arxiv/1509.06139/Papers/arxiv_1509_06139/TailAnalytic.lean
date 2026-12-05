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

public import Papers.arxiv_1509_06139.SlitModel

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Slit-Disc Analytic Continuation, Hankel Induction, and Tail Positivity Bridge

This module bridges `SlitModel` and `KeyholeContour` to certify tail nonnegativity
`HasNonnegCoeffs (lInfSeries w - kUpperLowerSeries w h H M)` (`arXiv:1509.06139v1`):

1. **Analytic continuation properties**: conjugate symmetry (`slitModelFun_conj`), holomorphy
   on `slitDisc R₀` (`differentiableOn_slitModelFun`), cut limit (`tendsto_slitModelFun_cut`), and
   agreement with `L_∞(ρ u) - K_M^{(h,H)}(ρ u)` on `ball 0 1` (`slitModelFun_eqOn_ball`).
2. **Hankel induction verifier (`hankelCheck`, `hankelCheck_sound`)** and unified theorem
   `slitModel_coeff_nonneg_ge`.
-/

public section

open Filter MeasureTheory PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

private lemma dScale_pos_nat : 0 < dScale := by rw [dScale_def]; norm_num

private lemma dScale_pos_real : (0 : ℝ) < (dScale : ℝ) := by exact_mod_cast dScale_pos_nat

/-! ### Conjugate Symmetry, Holomorphy, Cut Limit, and Series Agreement -/

private lemma conj_cpow_half_of_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (starRingEnd ℂ z) ^ (1 / 2 : ℂ) = starRingEnd ℂ (z ^ (1 / 2 : ℂ)) := by
  have hz' : starRingEnd ℂ z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    simpa [Complex.conj_re, Complex.conj_im] using hz
  have h1 : ((starRingEnd ℂ z) ^ (1 / 2 : ℂ)) ^ 2 = starRingEnd ℂ z := by
    simpa [_root_.sq] using (Complex.cpow_nat_mul (starRingEnd ℂ z) 2 (1 / 2 : ℂ)).symm
  have h2 : (starRingEnd ℂ (z ^ (1 / 2 : ℂ))) ^ 2 = starRingEnd ℂ z := by
    rw [← map_pow, show (z ^ (1 / 2 : ℂ)) ^ 2 = z by
      simpa [_root_.sq] using (Complex.cpow_nat_mul z 2 (1 / 2 : ℂ)).symm]
  have hr1 : 0 < ((starRingEnd ℂ z) ^ (1 / 2 : ℂ)).re := re_cpow_half_pos_of_mem_slitPlane hz'
  have hr2 : 0 < (starRingEnd ℂ (z ^ (1 / 2 : ℂ))).re := by
    rw [Complex.conj_re]
    exact re_cpow_half_pos_of_mem_slitPlane hz
  have hmul : ((starRingEnd ℂ z) ^ (1 / 2 : ℂ) - starRingEnd ℂ (z ^ (1 / 2 : ℂ))) *
      ((starRingEnd ℂ z) ^ (1 / 2 : ℂ) + starRingEnd ℂ (z ^ (1 / 2 : ℂ))) = 0 := by
    linear_combination h1 - h2
  have hne : (starRingEnd ℂ z) ^ (1 / 2 : ℂ) + starRingEnd ℂ (z ^ (1 / 2 : ℂ)) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

private lemma slitModelDenom1_conj (w : SizeWeights) [IsAdmissible w] (qr : List ℝ) {u : ℂ}
    (hnot : ¬ (1 ≤ u.re ∧ u.im = 0)) (hPre : 0 < (slitModelP w qr u).re) :
    slitModelDenom1 w qr (starRingEnd ℂ u) = starRingEnd ℂ (slitModelDenom1 w qr u) := by
  rw [slitModelDenom1_def, slitModelDenom1_def]
  have h1u : 1 - starRingEnd ℂ u = starRingEnd ℂ (1 - u) := by simp
  rw [h1u, conj_cpow_half_of_slit (one_sub_mem_slitPlane_of_not_cut hnot), slitModelP_conj,
    conj_cpow_half_of_slit (Or.inl hPre)]
  simp only [map_add, map_sub, map_one, map_pow, map_mul, Complex.conj_ofReal]

private lemma slitModelDenom2_conj (w : SizeWeights) [IsAdmissible w] (qr : List ℝ) {u : ℂ}
    (hnot : ¬ (1 ≤ u.re ∧ u.im = 0)) (hPre : 0 < (slitModelP w qr u).re) :
    slitModelDenom2 w qr (starRingEnd ℂ u) = starRingEnd ℂ (slitModelDenom2 w qr u) := by
  rw [slitModelDenom2_def, slitModelDenom2_def]
  have h1u : 1 - starRingEnd ℂ u = starRingEnd ℂ (1 - u) := by simp
  rw [h1u, conj_cpow_half_of_slit (one_sub_mem_slitPlane_of_not_cut hnot), slitModelP_conj,
    conj_cpow_half_of_slit (Or.inl hPre)]
  simp only [map_add, map_sub, map_one, map_pow, map_mul, Complex.conj_ofReal]

private lemma slitModelFun_conj (w : SizeWeights) [IsAdmissible w] (qr : List ℝ) (M : ℕ) {u : ℂ}
    (hnot : ¬ (1 ≤ u.re ∧ u.im = 0)) (hPre : 0 < (slitModelP w qr u).re) :
    slitModelFun w qr M (starRingEnd ℂ u) = starRingEnd ℂ (slitModelFun w qr M u) := by
  rw [slitModelFun_def, slitModelFun_def]
  rw [slitModelDenom1_conj w qr hnot hPre, slitModelDenom2_conj w qr hnot hPre]
  simp only [map_sub, map_div₀, map_mul, map_pow, map_one, map_ofNat, Complex.conj_ofReal]

private lemma differentiableOn_slitModelFun (w : SizeWeights) [hw : IsAdmissible w]
    (qr : List ℝ) (M : ℕ) {R₀ : ℝ} (hR0_rho : rho w * R₀ ≤ 1)
    (hP_re : ∀ u ∈ slitDisc R₀, 0 < (slitModelP w qr u).re)
    (hd1_ne : ∀ u ∈ slitDisc R₀, slitModelDenom1 w qr u ≠ 0)
    (hd2_ne : ∀ u ∈ slitDisc R₀, slitModelDenom2 w qr u ≠ 0) :
    DifferentiableOn ℂ (slitModelFun w qr M) (slitDisc R₀) := by
  intro u hu
  have hz_lt1 : ‖(rho w : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
    have := mul_lt_mul_of_pos_left hu.1 (rho_pos w)
    exact this.trans_le hR0_rho
  have h1b_ne : 1 - ((rho w : ℂ) * u) ^ w.b ≠ 0 := fun h0 ↦ by
    have hpow : ‖(rho w : ℂ) * u‖ ^ w.b = 1 := by
      rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg _) hz_lt1 (Nat.ne_of_gt hw.succ_pos)]
  have hPoly_at : DifferentiableAt ℂ (evalCPoly qr) u := (differentiable_evalCPoly qr) u
  have hz_at : DifferentiableAt ℂ (fun v : ℂ ↦ (rho w : ℂ) * v) u :=
    differentiableAt_const _ |>.mul differentiableAt_id
  have h1b_at : DifferentiableAt ℂ (fun v : ℂ ↦ 1 - ((rho w : ℂ) * v) ^ w.b) u :=
    (differentiableAt_const (1 : ℂ)).sub (hz_at.pow w.b)
  have hP_at : DifferentiableAt ℂ (slitModelP w qr) u := by
    rw [show slitModelP w qr = fun v : ℂ ↦ evalCPoly qr v / (1 - ((rho w : ℂ) * v) ^ w.b)
      from funext (slitModelP_def w qr)]
    exact hPoly_at.div h1b_at h1b_ne
  have hs1_at : DifferentiableAt ℂ (fun v : ℂ ↦ (1 - v) ^ (1 / 2 : ℂ)) u :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
      (one_sub_mem_slitPlane_of_not_cut hu.2)
  have hs2_at : DifferentiableAt ℂ (fun v : ℂ ↦ (slitModelP w qr v) ^ (1 / 2 : ℂ)) u :=
    hP_at.cpow_const (Or.inl (hP_re u hu))
  have hd1_at : DifferentiableAt ℂ (slitModelDenom1 w qr) u := by
    rw [show slitModelDenom1 w qr = fun v : ℂ ↦
        1 - ((rho w : ℂ) * v) ^ w.c + (1 - v) ^ (1 / 2 : ℂ) * (slitModelP w qr v) ^ (1 / 2 : ℂ)
      from funext (slitModelDenom1_def w qr)]
    exact ((differentiableAt_const (1 : ℂ)).sub (hz_at.pow w.c)).add (hs1_at.mul hs2_at)
  have hd2_at : DifferentiableAt ℂ (slitModelDenom2 w qr) u := by
    rw [show slitModelDenom2 w qr = fun v : ℂ ↦
        ((rho w : ℂ) * v) ^ w.c * (1 - ((rho w : ℂ) * v) ^ w.b) +
          (1 - v) ^ (1 / 2 : ℂ) * (slitModelP w qr v) ^ (1 / 2 : ℂ)
      from funext (slitModelDenom2_def w qr)]
    exact ((hz_at.pow w.c).mul h1b_at).add (hs1_at.mul hs2_at)
  have hterm1 : DifferentiableAt ℂ (fun v : ℂ ↦
      (2 * ((rho w : ℂ) * v) ^ w.a) /
        ((1 - ((rho w : ℂ) * v) ^ w.b) * slitModelDenom1 w qr v)) u :=
    ((differentiableAt_const (2 : ℂ)).mul (hz_at.pow w.a)).div (h1b_at.mul hd1_at)
      (mul_ne_zero h1b_ne (hd1_ne u hu))
  have hterm2 : DifferentiableAt ℂ (fun v : ℂ ↦
      ((rho w : ℂ) * v) ^ (w.a + w.b * M) /
        ((1 - ((rho w : ℂ) * v) ^ w.b) * slitModelDenom2 w qr v)) u :=
    (hz_at.pow (w.a + w.b * M)).div (h1b_at.mul hd2_at)
      (mul_ne_zero h1b_ne (hd2_ne u hu))
  rw [show slitModelFun w qr M = fun v : ℂ ↦
      (2 * ((rho w : ℂ) * v) ^ w.a) /
          ((1 - ((rho w : ℂ) * v) ^ w.b) * slitModelDenom1 w qr v) -
        ((rho w : ℂ) * v) ^ (w.a + w.b * M) /
          ((1 - ((rho w : ℂ) * v) ^ w.b) * slitModelDenom2 w qr v)
    from funext (slitModelFun_def w qr M)]
  exact (hterm1.sub hterm2).differentiableWithinAt

private lemma tendsto_slitModelFun_cut (w : SizeWeights) [hw : IsAdmissible w]
    (qr : List ℝ) (M : ℕ) {r : ℝ} (hr1 : 1 < r) (hz1 : rho w * r < 1)
    (hP_pos : 0 < slitModelPR w qr r) :
    Tendsto (fun θ : ℝ ↦ slitModelFun w qr M ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (slitModelCutFun w qr M r)) := by
  let u : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hu_cont : Continuous u := continuous_const.mul (by fun_prop)
  have hu0 : u 0 = (r : ℂ) := by simp [u]
  have hu_lim : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (r : ℂ)) := hu0 ▸ hu_cont.continuousAt.tendsto
  have hu_lim_gt : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (r : ℂ)) := hu_lim.mono_left nhdsWithin_le_nhds
  have hz_pos : 0 < rho w * r := mul_pos (rho_pos w) (by linarith)
  have h1b_pos : 0 < 1 - (rho w * r) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hz_pos.le hz1 (Nat.ne_of_gt hw.succ_pos))
  have h1c_pos : 0 < 1 - (rho w * r) ^ w.c :=
    sub_pos.mpr (pow_lt_one₀ hz_pos.le hz1 (Nat.ne_of_gt hw.abs_pos))
  have h1b_ne : 1 - ((rho w : ℂ) * (r : ℂ)) ^ w.b ≠ 0 := by
    exact_mod_cast h1b_pos.ne'
  have hz_at_r : DifferentiableAt ℂ (fun v : ℂ ↦ (rho w : ℂ) * v) (r : ℂ) :=
    differentiableAt_const _ |>.mul differentiableAt_id
  have hP_diff_r : DifferentiableAt ℂ (slitModelP w qr) (r : ℂ) := by
    rw [show slitModelP w qr = fun v : ℂ ↦ evalCPoly qr v / (1 - ((rho w : ℂ) * v) ^ w.b)
      from funext (slitModelP_def w qr)]
    exact ((differentiable_evalCPoly qr) (r : ℂ)).div
      ((differentiableAt_const (1 : ℂ)).sub (hz_at_r.pow w.b)) h1b_ne
  have hP_slit : slitModelP w qr (r : ℂ) ∈ Complex.slitPlane := by
    rw [slitModelP_ofReal]; exact Or.inl hP_pos
  have hpSq_cont : ContinuousAt (fun v : ℂ ↦ (slitModelP w qr v) ^ (1 / 2 : ℂ)) (r : ℂ) :=
    (hP_diff_r.cpow_const hP_slit).continuousAt
  have hpSq_val : (slitModelP w qr (r : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (slitModelPR w qr r) : ℝ) : ℂ) := by
    rw [slitModelP_ofReal, Real.sqrt_eq_rpow, Complex.ofReal_cpow hP_pos.le (1 / 2 : ℝ)]
    norm_num
  have hpSq_lim : Tendsto (fun θ ↦ (slitModelP w qr (u θ)) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.sqrt (slitModelPR w qr r) : ℝ) : ℂ)) :=
    (hpSq_val ▸ hpSq_cont.tendsto).comp hu_lim_gt
  let g_alg : ℝ → ℂ := fun θ ↦
    ⟨Real.sqrt ((‖1 - u θ‖ + (1 - u θ).re) / 2),
     -Real.sqrt ((‖1 - u θ‖ - (1 - u θ).re) / 2)⟩
  have hg_cont : Continuous g_alg := by
    have hre_c : Continuous fun θ : ℝ ↦ Real.sqrt ((‖1 - u θ‖ + (1 - u θ).re) / 2) := by
      fun_prop
    have him_c : Continuous fun θ : ℝ ↦ -Real.sqrt ((‖1 - u θ‖ - (1 - u θ).re) / 2) := by
      fun_prop
    have hsum : Continuous fun θ : ℝ ↦
        (Real.sqrt ((‖1 - u θ‖ + (1 - u θ).re) / 2) : ℂ) +
          ((-Real.sqrt ((‖1 - u θ‖ - (1 - u θ).re) / 2) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp hre_c).add
        ((Complex.continuous_ofReal.comp him_c).mul continuous_const)
    refine hsum.congr fun θ ↦ ?_
    apply Complex.ext <;> simp [g_alg]
  have hg_0 : g_alg 0 = -Complex.I * ((Real.sqrt (r - 1) : ℝ) : ℂ) := by
    have hnorm : ‖1 - u 0‖ = r - 1 := by
      rw [hu0, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonpos (by linarith)]
      ring
    have hre : (1 - u 0).re = 1 - r := by simp [hu0]
    apply Complex.ext
    · simp [g_alg, hnorm, hre]
    · dsimp only [g_alg]
      rw [hnorm, hre, show (r - 1 - (1 - r)) / 2 = r - 1 by ring]
      simp
  have hs_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (1 - u θ) ^ (1 / 2 : ℂ) = g_alg θ := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have him_neg : (1 - u θ).im < 0 := by
      have : (1 - u θ).im = -(r * Real.sin θ) := by
        simp [u, Complex.exp_ofReal_mul_I_im]
      rw [this]; nlinarith
    exact cpow_half_eq_of_im_nonpos (Complex.mem_slitPlane_iff.mpr (Or.inr him_neg.ne))
      him_neg.le
  have hs_lim : Tendsto (fun θ ↦ (1 - u θ) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (-Complex.I * ((Real.sqrt (r - 1) : ℝ) : ℂ))) := by
    refine (hg_0 ▸ (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact hs_ev.mono fun θ h ↦ h.symm
  have hsp_lim : Tendsto
      (fun θ ↦ (1 - u θ) ^ (1 / 2 : ℂ) * (slitModelP w qr (u θ)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-Complex.I * ((Real.sqrt (r - 1) * Real.sqrt (slitModelPR w qr r) : ℝ) : ℂ))) := by
    have hm := hs_lim.mul hpSq_lim
    have heq : (-Complex.I * ((Real.sqrt (r - 1) : ℝ) : ℂ)) *
          ((Real.sqrt (slitModelPR w qr r) : ℝ) : ℂ) =
        -Complex.I * ((Real.sqrt (r - 1) * Real.sqrt (slitModelPR w qr r) : ℝ) : ℂ) := by
      push_cast; ring
    exact heq ▸ hm
  let z0 : ℂ := ((rho w * r : ℝ) : ℂ)
  let sp0 : ℂ := -Complex.I * ((Real.sqrt (r - 1) * Real.sqrt (slitModelPR w qr r) : ℝ) : ℂ)
  have hz_lim : Tendsto (fun θ ↦ (rho w : ℂ) * u θ) (𝓝[>] (0 : ℝ)) (𝓝 z0) := by
    have h1 := (tendsto_const_nhds (x := (rho w : ℂ))).mul hu_lim_gt
    have heq : (rho w : ℂ) * (r : ℂ) = z0 := by push_cast [z0]; rfl
    exact heq ▸ h1
  have h1b_lim : Tendsto (fun θ ↦ 1 - ((rho w : ℂ) * u θ) ^ w.b) (𝓝[>] (0 : ℝ))
      (𝓝 (1 - z0 ^ w.b)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub (hz_lim.pow w.b)
  have hd1_lim : Tendsto (fun θ ↦ slitModelDenom1 w qr (u θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (1 - z0 ^ w.c + sp0)) := by
    simp only [slitModelDenom1_def]
    exact ((tendsto_const_nhds (x := (1 : ℂ))).sub (hz_lim.pow w.c)).add hsp_lim
  have hd2_lim : Tendsto (fun θ ↦ slitModelDenom2 w qr (u θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (z0 ^ w.c * (1 - z0 ^ w.b) + sp0)) := by
    simp only [slitModelDenom2_def]
    exact ((hz_lim.pow w.c).mul h1b_lim).add hsp_lim
  have h1b_z0 : 1 - z0 ^ w.b ≠ 0 := by dsimp [z0]; push_cast; exact_mod_cast h1b_pos.ne'
  have hd1_z0 : 1 - z0 ^ w.c + sp0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have hsp_re : sp0.re = 0 := by simp [sp0]
    have hz_re : (1 - z0 ^ w.c).re = 1 - (rho w * r) ^ w.c := by
      dsimp only [z0]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [Complex.add_re, hsp_re, hz_re, add_zero, Complex.zero_re] at hre
    linarith
  have hd2_z0 : z0 ^ w.c * (1 - z0 ^ w.b) + sp0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have hsp_re : sp0.re = 0 := by simp [sp0]
    have hz_re : (z0 ^ w.c * (1 - z0 ^ w.b)).re =
        (rho w * r) ^ w.c * (1 - (rho w * r) ^ w.b) := by
      dsimp only [z0]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos : 0 < (rho w * r) ^ w.c * (1 - (rho w * r) ^ w.b) :=
      mul_pos (pow_pos hz_pos _) h1b_pos
    rw [Complex.add_re, hsp_re, hz_re, add_zero, Complex.zero_re] at hre
    linarith
  have ht1 := (((tendsto_const_nhds (x := (2 : ℂ))).mul (hz_lim.pow w.a)).div
    (h1b_lim.mul hd1_lim) (mul_ne_zero h1b_z0 hd1_z0))
  have ht2 := ((hz_lim.pow (w.a + w.b * M)).div (h1b_lim.mul hd2_lim)
    (mul_ne_zero h1b_z0 hd2_z0))
  have hsub := ht1.sub ht2
  dsimp only [u, z0, sp0] at hsub
  simpa only [slitModelFun_def, slitModelCutFun_def, Pi.div_apply] using hsub

private lemma slitModelFun_eqOn_ball (w : SizeWeights) [hw : IsAdmissible w]
    (qr : List ℝ) {h H M : ℕ} (hHM : H ≤ M)
    (hpolyC : ∀ u : ℂ, (1 - u) * evalCPoly qr u = charPolyC w ((rho w : ℂ) * u))
    {R₀ : ℝ} (hR0_ge : 1 ≤ R₀)
    (hP_re : ∀ u ∈ slitDisc R₀, 0 < (slitModelP w qr u).re)
    (hd1_ne : ∀ u ∈ slitDisc R₀, slitModelDenom1 w qr u ≠ 0)
    (hd2_ne : ∀ u ∈ slitDisc R₀, slitModelDenom2 w qr u ≠ 0) :
    Set.EqOn (slitModelFun w qr M)
      (fun u : ℂ ↦ (lInfSeries w - kUpperLowerSeries w h H M).evalAt ((rho w : ℂ) * u))
      (Metric.ball 0 1) := by
  let B := Metric.ball (0 : ℂ) 1
  have hB_sub_slit : B ⊆ slitDisc R₀ := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hu
    refine ⟨hu.trans_le hR0_ge, fun ⟨hre, _⟩ ↦ ?_⟩
    have := (Complex.abs_re_le_norm u).trans_lt hu
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  let g : ℂ → ℂ := fun u ↦
    1 - ((rho w : ℂ) * u) ^ w.c -
      2 * ((rho w : ℂ) * u) ^ w.d * (lInfSeries w).evalAt ((rho w : ℂ) * u)
  let s : ℂ → ℂ := fun u ↦ (1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qr u) ^ (1 / 2 : ℂ)
  have h1b_ne : ∀ u ∈ B, 1 - ((rho w : ℂ) * u) ^ w.b ≠ 0 := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hz1 : ‖(rho w : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
      have := mul_lt_mul'' (rho_lt_one w) hu (rho_pos w).le (norm_nonneg u)
      linarith
    intro h0
    have hpow : ‖(rho w : ℂ) * u‖ ^ w.b = 1 := by
      rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg _) hz1 (Nat.ne_of_gt hw.succ_pos)]
  have hs_ne : ∀ u ∈ B, s u ≠ 0 := fun u hu ↦ by
    have hslit := hB_sub_slit hu
    have h1 : (1 - u) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero
        (one_sub_mem_slitPlane_of_not_cut hslit.2))]
      exact Complex.exp_ne_zero _
    have h2 : (slitModelP w qr u) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (Or.inl (hP_re u hslit)))]
      exact Complex.exp_ne_zero _
    exact mul_ne_zero h1 h2
  have hs_sq : ∀ u ∈ B, s u ^ 2 = (1 - u) * slitModelP w qr u := fun u _ ↦ by
    have hc1 : ((1 - u) ^ (1 / 2 : ℂ)) ^ 2 = 1 - u := by
      simpa [_root_.sq] using (Complex.cpow_nat_mul (1 - u) 2 (1 / 2 : ℂ)).symm
    have hc2 : ((slitModelP w qr u) ^ (1 / 2 : ℂ)) ^ 2 = slitModelP w qr u := by
      simpa [_root_.sq] using (Complex.cpow_nat_mul (slitModelP w qr u) 2 (1 / 2 : ℂ)).symm
    dsimp only [s]
    calc ((1 - u) ^ (1 / 2 : ℂ) * (slitModelP w qr u) ^ (1 / 2 : ℂ)) ^ 2
        = ((1 - u) ^ (1 / 2 : ℂ)) ^ 2 * ((slitModelP w qr u) ^ (1 / 2 : ℂ)) ^ 2 := by ring
      _ = (1 - u) * slitModelP w qr u := by rw [hc1, hc2]
  have hg_sq : ∀ u ∈ B, g u ^ 2 = s u ^ 2 := fun u hu ↦ by
    have hzρ : ‖(rho w : ℂ) * u‖ < rho w := by
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
      exact mul_lt_of_lt_one_right (rho_pos w) hu
    let z : ℂ := (rho w : ℂ) * u
    let L : ℂ := (lInfSeries w).evalAt z
    have heq := lInfSeries_evalAt_eq w hzρ
    have hdiff : z ^ w.a + z ^ w.c * L * (1 - z ^ w.b) +
        z ^ w.d * L ^ 2 * (1 - z ^ w.b) - L * (1 - z ^ w.b) = 0 := by
      have h0 : z ^ w.a / (1 - z ^ w.b) + z ^ w.c * L + z ^ w.d * L ^ 2 - L = 0 := by
        linear_combination -heq
      have hmul := congrArg (· * (1 - z ^ w.b)) h0
      rw [zero_mul, sub_mul, add_mul, add_mul, div_mul_cancel₀ _ (h1b_ne u hu)] at hmul
      exact hmul
    rw [hs_sq u hu]
    dsimp only [g]
    rw [slitModelP_def]
    rw [mul_div_assoc', hpolyC u, charPolyC_def]
    change (1 - z ^ w.c - 2 * z ^ w.d * L) ^ 2 =
      ((1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * z ^ (w.a + w.d)) / (1 - z ^ w.b)
    rw [eq_div_iff (h1b_ne u hu), pow_add]
    calc (1 - z ^ w.c - 2 * z ^ w.d * L) ^ 2 * (1 - z ^ w.b)
        = (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * (z ^ w.a * z ^ w.d) +
            4 * z ^ w.d * (z ^ w.a + z ^ w.c * L * (1 - z ^ w.b) +
              z ^ w.d * L ^ 2 * (1 - z ^ w.b) - L * (1 - z ^ w.b)) := by ring
      _ = (1 - z ^ w.b) * (1 - z ^ w.c) ^ 2 - 4 * (z ^ w.a * z ^ w.d) := by
            rw [hdiff, mul_zero, add_zero]
  have hg_0 : g 0 = s 0 := by
    have hL0 : ((rho w : ℂ) * 0) ^ w.d * (lInfSeries w).evalAt ((rho w : ℂ) * 0) = 0 := by
      rw [mul_zero]
      rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
      · have ha : 0 < w.a := by have := hw.add_pos; omega
        have hc0 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha
        have hs0 := (lInfSeries_onOpenDisc_rho w).hasSum_evalAt (b := (0 : ℂ))
          (by simpa using rho_pos w)
        have hev0 : (lInfSeries w).evalAt (0 : ℂ) = 0 := by
          rw [← hs0.tsum_eq, tsum_eq_single 0]
          · simp [hc0]
          · intro n hn; simp [zero_pow hn]
        simp [hd0, hev0]
      · simp [zero_pow hdpos.ne']
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      have hL0' : (0 : ℂ) ^ w.d * (lInfSeries w).evalAt 0 = 0 := by
        simpa only [mul_zero] using hL0
      simp only [mul_zero, zero_pow (Nat.ne_of_gt hw.abs_pos), sub_zero]
      rw [mul_assoc, hL0', mul_zero, sub_zero]
    have hP0 : slitModelP w qr 0 = 1 := by
      have h0 : evalCPoly qr 0 = 1 := by
        have hp := hpolyC 0
        rw [sub_zero, one_mul, mul_zero, charPolyC_def, zero_pow (Nat.ne_of_gt hw.succ_pos),
          zero_pow (Nat.ne_of_gt hw.abs_pos), zero_pow (Nat.ne_of_gt hw.add_pos)] at hp
        simpa using hp
      rw [slitModelP_def, h0]
      simp [zero_pow (Nat.ne_of_gt hw.succ_pos)]
    have hs0 : s 0 = 1 := by simp [s, hP0]
    exact hg0.trans hs0.symm
  have hg_cont : ContinuousOn g B := by
    have hL_diff : DifferentiableOn ℂ (fun u ↦ (lInfSeries w).evalAt ((rho w : ℂ) * u)) B := by
      have hb := differentiableOn_evalAt_ball (rho_pos w) (rho_le_radius_lInfSeries w)
      exact hb.comp (differentiableOn_const _ |>.mul differentiableOn_id) fun u hu ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hu ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
        exact mul_lt_of_lt_one_right (rho_pos w) hu
    exact (((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const _ |>.mul differentiableOn_id).pow w.c)).sub
      (((differentiableOn_const 2).mul
        ((differentiableOn_const _ |>.mul differentiableOn_id).pow w.d)).mul hL_diff)).continuousOn
  have hs_cont : ContinuousOn s B := by
    refine ContinuousOn.mul ?_ ?_
    · exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
        fun u hu ↦ one_sub_mem_slitPlane_of_not_cut (hB_sub_slit hu).2).continuousOn
    · have hP_diff : DifferentiableOn ℂ (slitModelP w qr) B := fun u hu ↦ by
        rw [show slitModelP w qr = fun v : ℂ ↦ evalCPoly qr v / (1 - ((rho w : ℂ) * v) ^ w.b)
          from funext (slitModelP_def w qr)]
        have h1 : DifferentiableAt ℂ (evalCPoly qr) u := (differentiable_evalCPoly qr) u
        have h2 : DifferentiableAt ℂ (fun v : ℂ ↦ 1 - ((rho w : ℂ) * v) ^ w.b) u :=
          (differentiableAt_const (1 : ℂ)).sub
            ((differentiableAt_const _ |>.mul differentiableAt_id).pow w.b)
        exact (h1.div h2 (h1b_ne u hu)).differentiableWithinAt
      exact (hP_diff.cpow_const fun u hu ↦ Or.inl (hP_re u (hB_sub_slit hu))).continuousOn
  let S₁ : Set ℂ := {u | g u - s u = 0}
  let S₂ : Set ℂ := {u | g u + s u = 0}
  have hB_pre : IsPreconnected B := (convex_ball (0 : ℂ) 1).isPreconnected
  have hB_sub : B ⊆ S₁ ∪ S₂ := fun u hu ↦ by
    have : (g u - s u) * (g u + s u) = 0 := by linear_combination hg_sq u hu
    exact mul_eq_zero.mp this
  have hS₁_closed : IsClosed (Subtype.val ⁻¹' S₁ : Set B) :=
    isClosed_eq ((hg_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).sub
      (hs_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)) continuous_const
  have hS₂_closed : IsClosed (Subtype.val ⁻¹' S₂ : Set B) :=
    isClosed_eq ((hg_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).add
      (hs_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)) continuous_const
  have hpre_sub : IsPreconnected (Set.univ : Set B) :=
    (Subtype.preconnectedSpace hB_pre).isPreconnected_univ
  have hdisj_pair : (Subtype.val ⁻¹' S₁ : Set B) ∩ (Subtype.val ⁻¹' S₂) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    have h1' : g x.1 - s x.1 = 0 := h1
    have h2' : g x.1 + s x.1 = 0 := h2
    have hs0 : s x.1 = 0 := mul_left_cancel₀ two_ne_zero (by linear_combination h2' - h1')
    exact hs_ne x.1 x.2 hs0
  have hcov_or := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp hpre_sub
    (Subtype.val ⁻¹' S₁) (Subtype.val ⁻¹' S₂) hS₁_closed hS₂_closed (fun x _ ↦ hB_sub x.2)
    (Set.disjoint_iff_inter_eq_empty.mpr hdisj_pair)
  have hg_eq_s : ∀ u ∈ B, g u = s u := by
    rcases hcov_or with h1 | h2
    · intro u hu; exact sub_eq_zero.mp (h1 (Set.mem_univ (⟨u, hu⟩ : B)))
    · exfalso
      have h0_mem : (⟨0, Metric.mem_ball_self zero_lt_one⟩ : B) ∈
          (Subtype.val ⁻¹' S₁ : Set B) ∩ (Subtype.val ⁻¹' S₂) :=
        ⟨sub_eq_zero.mpr hg_0, h2 (Set.mem_univ _)⟩
      rw [hdisj_pair] at h0_mem
      exact h0_mem
  intro u hu
  have hu_norm : ‖u‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hu
  have hz_norm : ‖(rho w : ℂ) * u‖ < rho w := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
    exact mul_lt_of_lt_one_right (rho_pos w) hu_norm
  let z : ℂ := (rho w : ℂ) * u
  let L : ℂ := (lInfSeries w).evalAt z
  let K : ℂ := (kUpperLowerSeries w h H M).evalAt z
  have hgs := hg_eq_s u hu
  have hu_slit := hB_sub_slit hu
  have h1b_z : 1 - z ^ w.b ≠ 0 := h1b_ne u hu
  have hd1_z : slitModelDenom1 w qr u ≠ 0 := hd1_ne u hu_slit
  have hd2_z : slitModelDenom2 w qr u ≠ 0 := hd2_ne u hu_slit
  have hL_alg : L * ((1 - z ^ w.b) * slitModelDenom1 w qr u) = 2 * z ^ w.a := by
    have heq := lInfSeries_evalAt_eq w hz_norm
    have hL_quad : (1 - z ^ w.c) * L - z ^ w.d * L ^ 2 = z ^ w.a / (1 - z ^ w.b) := by
      dsimp only [z, L]
      linear_combination heq
    have hs_val : s u = 1 - z ^ w.c - 2 * z ^ w.d * L := hgs.symm
    have hden1 : slitModelDenom1 w qr u = 2 * (1 - z ^ w.c) - 2 * z ^ w.d * L := by
      rw [slitModelDenom1_def]
      change 1 - z ^ w.c + s u = 2 * (1 - z ^ w.c) - 2 * z ^ w.d * L
      rw [hs_val]; ring
    rw [hden1]
    calc L * ((1 - z ^ w.b) * (2 * (1 - z ^ w.c) - 2 * z ^ w.d * L))
        = 2 * (1 - z ^ w.b) * ((1 - z ^ w.c) * L - z ^ w.d * L ^ 2) := by ring
      _ = 2 * (1 - z ^ w.b) * (z ^ w.a / (1 - z ^ w.b)) := by rw [hL_quad]
      _ = 2 * z ^ w.a := by field_simp [h1b_z]
  have hK_alg : K * ((1 - z ^ w.b) * slitModelDenom2 w qr u) = z ^ (w.a + w.b * M) := by
    have hev := congrArg (fun p : PowerSeries ℝ ↦ p.evalAt z) (kUpperLowerSeries_tail_eq w h hHM)
    have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
    have h1 : (1 - (X : PowerSeries ℝ) ^ w.b).OnOpenDisc (rho w) := onOpenDisc_one.sub (hX.pow w.b)
    have hmul2 : 2 * (X : PowerSeries ℝ) ^ w.d * lInfSeries w =
        (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * lInfSeries w) := by
      rw [smul_eq_C_mul, map_ofNat]; ring
    have h2 : (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
        (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * lInfSeries w)).OnOpenDisc (rho w) :=
      (onOpenDisc_one.sub (hX.pow (w.b + w.c))).sub
        (((hX.pow w.d).mul (lInfSeries_onOpenDisc_rho w)).smul 2)
    rw [hmul2] at hev
    rw [OnOpenDisc.evalAt_mul (h1.mul h2) (kUpperLowerSeries_onOpenDisc_rho w h H M) hz_norm,
      OnOpenDisc.evalAt_mul h1 h2 hz_norm,
      onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow w.b) hz_norm,
      onOpenDisc_evalAt_sub (onOpenDisc_one.sub (hX.pow (w.b + w.c)))
        (((hX.pow w.d).mul (lInfSeries_onOpenDisc_rho w)).smul 2) hz_norm,
      onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow (w.b + w.c)) hz_norm,
      OnOpenDisc.evalAt_smul ((hX.pow w.d).mul (lInfSeries_onOpenDisc_rho w)) 2 hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.d) (lInfSeries_onOpenDisc_rho w) hz_norm,
      evalAt_one, Complex.real_smul, Complex.ofReal_ofNat,
      onOpenDisc_evalAt_pow hX w.b hz_norm, onOpenDisc_evalAt_pow hX (w.b + w.c) hz_norm,
      onOpenDisc_evalAt_pow hX w.d hz_norm, onOpenDisc_evalAt_pow hX (w.a + w.b * M) hz_norm,
      evalAt_X] at hev
    have hev' : (1 - z ^ w.b) * (1 - z ^ (w.b + w.c) - 2 * z ^ w.d * L) * K =
        z ^ (w.a + w.b * M) := by
      dsimp only [z, L, K]
      linear_combination hev
    have hs_val : s u = 1 - z ^ w.c - 2 * z ^ w.d * L := hgs.symm
    have hden2 : slitModelDenom2 w qr u = 1 - z ^ (w.b + w.c) - 2 * z ^ w.d * L := by
      rw [slitModelDenom2_def]
      change z ^ w.c * (1 - z ^ w.b) + s u = 1 - z ^ (w.b + w.c) - 2 * z ^ w.d * L
      rw [hs_val, pow_add]; ring
    rw [hden2]
    linear_combination hev'
  have hL_eq : L = (2 * z ^ w.a) / ((1 - z ^ w.b) * slitModelDenom1 w qr u) :=
    (eq_div_iff (mul_ne_zero h1b_z hd1_z)).mpr hL_alg
  have hK_eq : K = z ^ (w.a + w.b * M) / ((1 - z ^ w.b) * slitModelDenom2 w qr u) :=
    (eq_div_iff (mul_ne_zero h1b_z hd2_z)).mpr hK_alg
  have hev_sub : (lInfSeries w - kUpperLowerSeries w h H M).evalAt ((rho w : ℂ) * u) = L - K :=
    onOpenDisc_evalAt_sub (lInfSeries_onOpenDisc_rho w)
      (kUpperLowerSeries_onOpenDisc_rho w h H M) hz_norm
  dsimp only
  rw [hev_sub, slitModelFun_def, hL_eq, hK_eq]

/-! ### Hankel Induction Verifier (`hankelCheck`) and Unified Bridge -/

/-- Certified dyadic verifier for the Hankel induction base `n = N₀` and step `(q - 1) N₀ ≥ 1`,
guaranteeing `0 ≤ (c_branch √δ / π) ((1 + δ)^{-n} - R₁^{-n}) / n - M_circ / R₁^n` for all
`n ≥ N₀`. -/
@[expose]
def hankelCheck (piIv : DInt) (R1Num R1Den deltaNum deltaDen cBranchNum cBranchDen
    mCircNum mCircDen : ℤ) (N0 : ℕ) : Bool :=
  let one := DInt.ofNat 1
  let r1 := DInt.ofFrac R1Num R1Den.toNat
  let delta := DInt.ofFrac deltaNum deltaDen.toNat
  let cb := DInt.ofFrac cBranchNum cBranchDen.toNat
  let mc := DInt.ofFrac mCircNum mCircDen.toNat
  let onePlusDelta := one.add delta
  match optDiv r1 onePlusDelta, fastOptSqrt delta with
  | some q, some sqDelta =>
    let qMinusOne := q.sub one
    let qStep := qMinusOne.mul (DInt.ofNat N0)
    match optDiv (cb.mul sqDelta) piIv with
    | some cPref =>
      let lhs := mc.mul (DInt.ofNat N0)
      let rhs := cPref.mul ((q.pow N0).sub one)
      (0 < deltaNum) && (0 < deltaDen) && (0 < R1Den) && (0 < cBranchDen) &&
        (0 < mCircDen) && (0 ≤ mCircNum) && (0 ≤ cBranchNum) &&
        (one.hi ≤ qStep.lo) && (lhs.hi ≤ rhs.lo)
    | none => false
  | _, _ => false

theorem hankelCheck_sound {piIv : DInt} (hpi : piIv.Mem Real.pi)
    {R1Num R1Den deltaNum deltaDen cBranchNum cBranchDen mCircNum mCircDen : ℤ} {N0 : ℕ}
    (hcheck : hankelCheck piIv R1Num R1Den deltaNum deltaDen
      cBranchNum cBranchDen mCircNum mCircDen N0 = true) :
    let R₁ : ℝ := (R1Num : ℝ) / (R1Den : ℝ)
    let δ : ℝ := (deltaNum : ℝ) / (deltaDen : ℝ)
    let c_branch : ℝ := (cBranchNum : ℝ) / (cBranchDen : ℝ)
    let M_circ : ℝ := (mCircNum : ℝ) / (mCircDen : ℝ)
    1 ≤ N0 ∧ 1 + δ < R₁ ∧ 0 < δ ∧ 0 ≤ c_branch ∧ 0 ≤ M_circ ∧
      ∀ n : ℕ, N0 ≤ n →
        0 ≤ (c_branch * Real.sqrt δ / Real.pi) *
            (((1 + δ) ^ (-(n : ℤ)) - R₁ ^ (-(n : ℤ))) / (n : ℝ)) - M_circ / R₁ ^ n := by
  intro R₁ δ c_branch M_circ
  dsimp only [hankelCheck] at hcheck
  cases hq : optDiv (DInt.ofFrac R1Num R1Den.toNat) ((DInt.ofNat 1).add
      (DInt.ofFrac deltaNum deltaDen.toNat)) with
  | none => simp [hq] at hcheck
  | some q =>
    cases hsq : fastOptSqrt (DInt.ofFrac deltaNum deltaDen.toNat) with
    | none => simp [hq, hsq] at hcheck
    | some sqDelta =>
      cases hcp : optDiv ((DInt.ofFrac cBranchNum cBranchDen.toNat).mul sqDelta) piIv with
      | none => simp [hq, hsq, hcp] at hcheck
      | some cPref =>
        simp only [hq, hsq, hcp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
        rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨hδN, hδD⟩, hR1D⟩, hcD⟩, hmD⟩, hmN⟩, hcN⟩, hstep⟩, hbase⟩
        have hδD_pos : 0 < deltaDen.toNat := by omega
        have hR1D_pos : 0 < R1Den.toNat := by omega
        have hcD_pos : 0 < cBranchDen.toNat := by omega
        have hmD_pos : 0 < mCircDen.toNat := by omega
        have hδD_cast : (deltaDen.toNat : ℝ) = (deltaDen : ℝ) := by
          exact_mod_cast (by omega : (deltaDen.toNat : ℤ) = deltaDen)
        have hR1D_cast : (R1Den.toNat : ℝ) = (R1Den : ℝ) := by
          exact_mod_cast (by omega : (R1Den.toNat : ℤ) = R1Den)
        have hcD_cast : (cBranchDen.toNat : ℝ) = (cBranchDen : ℝ) := by
          exact_mod_cast (by omega : (cBranchDen.toNat : ℤ) = cBranchDen)
        have hmD_cast : (mCircDen.toNat : ℝ) = (mCircDen : ℝ) := by
          exact_mod_cast (by omega : (mCircDen.toNat : ℤ) = mCircDen)
        have hr1_mem : (DInt.ofFrac R1Num R1Den.toNat).Mem R₁ := by
          simpa [R₁, hR1D_cast] using DInt.ofFrac_mem R1Num hR1D_pos
        have hδ_mem : (DInt.ofFrac deltaNum deltaDen.toNat).Mem δ := by
          simpa [δ, hδD_cast] using DInt.ofFrac_mem deltaNum hδD_pos
        have hcb_mem : (DInt.ofFrac cBranchNum cBranchDen.toNat).Mem c_branch := by
          simpa [c_branch, hcD_cast] using DInt.ofFrac_mem cBranchNum hcD_pos
        have hmc_mem : (DInt.ofFrac mCircNum mCircDen.toNat).Mem M_circ := by
          simpa [M_circ, hmD_cast] using DInt.ofFrac_mem mCircNum hmD_pos
        have h1_mem : (DInt.ofNat 1).Mem (1 : ℝ) := by simpa using DInt.ofNat_mem 1
        obtain ⟨h1δ_pos, hq_mem⟩ := optDiv_mem hq hr1_mem (DInt.add_mem h1_mem hδ_mem)
        obtain ⟨_, hsq_mem⟩ := fastOptSqrt_mem hsq hδ_mem
        obtain ⟨_, hcPref_mem⟩ := optDiv_mem hcp (DInt.mul_mem hcb_mem hsq_mem) hpi
        have hN0_mem := DInt.ofNat_mem N0
        have hstep_mem := DInt.mul_mem (DInt.sub_mem hq_mem h1_mem) hN0_mem
        have hlhs_mem := DInt.mul_mem hmc_mem hN0_mem
        have hrhs_mem := DInt.mul_mem hcPref_mem (DInt.sub_mem (DInt.pow_mem hq_mem N0) h1_mem)
        rw [DInt.mem_iff] at hstep_mem hlhs_mem hrhs_mem h1_mem
        have hs := dScale_pos_real
        have hstep_real : 1 ≤ (R₁ / (1 + δ) - 1) * (N0 : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((DInt.ofNat 1).hi : ℝ) / (dScale : ℝ) := h1_mem.2
          have h2 : ((DInt.ofNat 1).hi : ℝ) / (dScale : ℝ) ≤
              (((q.sub (DInt.ofNat 1)).mul (DInt.ofNat N0)).lo : ℝ) / (dScale : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hstep) hs.le
          exact h1.trans (h2.trans hstep_mem.1)
        have hbase_real : M_circ * (N0 : ℝ) ≤
            (c_branch * Real.sqrt δ / Real.pi) * ((R₁ / (1 + δ)) ^ N0 - 1) := by
          have h2 : ((DInt.ofFrac mCircNum mCircDen.toNat).mul (DInt.ofNat N0)).hi / (dScale : ℝ) ≤
              ((cPref.mul ((q.pow N0).sub (DInt.ofNat 1))).lo : ℝ) / (dScale : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hbase) hs.le
          exact hlhs_mem.2.trans (h2.trans hrhs_mem.1)
        have hN0_ge1 : 1 ≤ N0 := by
          by_contra h0
          have hN00 : N0 = 0 := by omega
          rw [hN00, Nat.cast_zero, mul_zero] at hstep_real
          linarith
        have hδ_pos : 0 < δ :=
          div_pos (Int.cast_pos.mpr hδN) (Int.cast_pos.mpr hδD)
        have hcb_nn : 0 ≤ c_branch :=
          div_nonneg (by exact_mod_cast hcN) (Int.cast_pos.mpr hcD).le
        have hmc_nn : 0 ≤ M_circ :=
          div_nonneg (by exact_mod_cast hmN) (Int.cast_pos.mpr hmD).le
        have hq_gt1 : 1 < R₁ / (1 + δ) := by
          have hN0_pos : (0 : ℝ) < (N0 : ℝ) := Nat.cast_pos.mpr hN0_ge1
          have hsub_pos : 0 < R₁ / (1 + δ) - 1 := by nlinarith
          linarith
        have hR1_gt : 1 + δ < R₁ := (one_lt_div h1δ_pos).mp hq_gt1
        refine ⟨hN0_ge1, hR1_gt, hδ_pos, hcb_nn, hmc_nn, fun n hn ↦ ?_⟩
        let qR : ℝ := R₁ / (1 + δ)
        let C : ℝ := c_branch * Real.sqrt δ / Real.pi
        have hC_nn : 0 ≤ C := by positivity
        have hind : ∀ k : ℕ, M_circ * ((N0 + k : ℕ) : ℝ) ≤ C * (qR ^ (N0 + k) - 1) := by
          intro k
          induction k with
          | zero => simpa [C, qR] using hbase_real
          | succ k ih =>
            have hq1_nn : 0 ≤ qR - 1 := sub_nonneg.mpr hq_gt1.le
            have hstep_k : 1 ≤ (qR - 1) * ((N0 + k : ℕ) : ℝ) := by
              have hle : (N0 : ℝ) ≤ ((N0 + k : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_right N0 k
              exact hstep_real.trans (mul_le_mul_of_nonneg_left hle hq1_nn)
            have h1 : M_circ ≤ (qR - 1) * (M_circ * ((N0 + k : ℕ) : ℝ)) := by
              calc M_circ = 1 * M_circ := (one_mul _).symm
                _ ≤ ((qR - 1) * ((N0 + k : ℕ) : ℝ)) * M_circ :=
                    mul_le_mul_of_nonneg_right hstep_k hmc_nn
                _ = (qR - 1) * (M_circ * ((N0 + k : ℕ) : ℝ)) := by ring
            have h2 : (qR - 1) * (M_circ * ((N0 + k : ℕ) : ℝ)) ≤
                (qR - 1) * (C * (qR ^ (N0 + k) - 1)) :=
              mul_le_mul_of_nonneg_left ih hq1_nn
            have h3 : (qR - 1) * C ≥ 0 := mul_nonneg hq1_nn hC_nn
            have hid : C * (qR ^ (N0 + (k + 1)) - 1) =
                C * (qR ^ (N0 + k) - 1) + (qR - 1) * (C * (qR ^ (N0 + k) - 1)) +
                  (qR - 1) * C := by
              rw [show N0 + (k + 1) = (N0 + k) + 1 by omega, pow_succ']; ring
            have hcast : ((N0 + (k + 1) : ℕ) : ℝ) = ((N0 + k : ℕ) : ℝ) + 1 := by
              push_cast; ring
            rw [hid, hcast]
            nlinarith
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        have hmain := hind k
        have hn_pos : (0 : ℝ) < ((N0 + k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N0 + k)
        have hR1_pos : 0 < R₁ := by linarith
        have hden_pos : 0 < ((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k) :=
          mul_pos hn_pos (pow_pos hR1_pos _)
        have hdiv : M_circ / R₁ ^ (N0 + k) ≤
            C * ((qR ^ (N0 + k) - 1) / (((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k))) := by
          have h1 := div_le_div_of_nonneg_right hmain hden_pos.le
          have hl : M_circ * ((N0 + k : ℕ) : ℝ) / (((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k)) =
              M_circ / R₁ ^ (N0 + k) := by
            field_simp [hn_pos.ne', (pow_pos hR1_pos _).ne']
          have hr : C * (qR ^ (N0 + k) - 1) / (((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k)) =
              C * ((qR ^ (N0 + k) - 1) / (((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k))) := by ring
          rw [← hl, ← hr]
          exact h1
        have hpow_eq : (qR ^ (N0 + k) - 1) / (((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k)) =
            ((1 + δ) ^ (-((N0 + k : ℕ) : ℤ)) - R₁ ^ (-((N0 + k : ℕ) : ℤ))) /
              ((N0 + k : ℕ) : ℝ) := by
          have h1 : qR ^ (N0 + k) / R₁ ^ (N0 + k) = (1 + δ) ^ (-((N0 + k : ℕ) : ℤ)) := by
            dsimp only [qR]
            rw [div_pow, zpow_neg, zpow_natCast]
            field_simp [h1δ_pos.ne', (pow_pos hR1_pos _).ne']
          have h2 : (1 : ℝ) / R₁ ^ (N0 + k) = R₁ ^ (-((N0 + k : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, one_div]
          calc (qR ^ (N0 + k) - 1) / (((N0 + k : ℕ) : ℝ) * R₁ ^ (N0 + k))
              = (qR ^ (N0 + k) / R₁ ^ (N0 + k) - 1 / R₁ ^ (N0 + k)) / ((N0 + k : ℕ) : ℝ) := by
                  field_simp [hn_pos.ne', (pow_pos hR1_pos _).ne']
            _ = ((1 + δ) ^ (-((N0 + k : ℕ) : ℤ)) - R₁ ^ (-((N0 + k : ℕ) : ℤ))) /
                  ((N0 + k : ℕ) : ℝ) := by rw [h1, h2]
        rw [hpow_eq] at hdiv
        dsimp only [C] at hdiv
        linarith

/-- Symmetric upper half-disc bounding box `[-⌈R₀⌉, ⌈R₀⌉] × [0, ⌈R₀⌉]`. -/
@[expose]
def upperHalfBox (R0Num R0Den : ℤ) : CDInt :=
  let b := (DInt.ofFrac R0Num R0Den.toNat).hi
  ⟨⟨-b, b⟩, ⟨0, b⟩⟩

theorem mem_upperHalfBox {R0Num R0Den : ℤ} (hR0Den : 0 < R0Den) {u : ℂ}
    (hu_norm : ‖u‖ ≤ (R0Num : ℝ) / (R0Den : ℝ)) (hu_im : 0 ≤ u.im) :
    (upperHalfBox R0Num R0Den).Mem u := by
  have hden_pos : 0 < R0Den.toNat := by omega
  have hden_cast : (R0Den.toNat : ℝ) = (R0Den : ℝ) := by
    exact_mod_cast (by omega : (R0Den.toNat : ℤ) = R0Den)
  have hmem := DInt.ofFrac_mem R0Num hden_pos
  rw [DInt.mem_iff, hden_cast] at hmem
  let b := (DInt.ofFrac R0Num R0Den.toNat).hi
  have hR0_le : (R0Num : ℝ) / (R0Den : ℝ) ≤ (b : ℝ) / (dScale : ℝ) := hmem.2
  have hre_abs : |u.re| ≤ (b : ℝ) / (dScale : ℝ) :=
    (Complex.abs_re_le_norm u).trans (hu_norm.trans hR0_le)
  have him_abs : |u.im| ≤ (b : ℝ) / (dScale : ℝ) :=
    (Complex.abs_im_le_norm u).trans (hu_norm.trans hR0_le)
  rw [CDInt.mem_iff]
  change (⟨-b, b⟩ : DInt).Mem u.re ∧ (⟨0, b⟩ : DInt).Mem u.im
  rw [DInt.mem_iff, DInt.mem_iff]
  have hre_bnd := abs_le.mp hre_abs
  have him_bnd := abs_le.mp him_abs
  refine ⟨⟨?_, hre_bnd.2⟩, ⟨?_, him_bnd.2⟩⟩
  · push_cast; rw [neg_div]; exact hre_bnd.1
  · simp [hu_im]

/-- Unified tail-positivity certificate theorem: given verified `checkQuadTree`, `checkCut1D`,
and `hankelCheck` certificates for a rationalized model `(qs, qr)` of `charPoly w (ρ u) / (1 - u)`
and `H ≤ M`, concludes `0 ≤ coeff n (lInfSeries w - kUpperLowerSeries w h H M)` for all
`N0 ≤ n`. -/
theorem slitModel_coeff_nonneg_ge (w : SizeWeights) [hw : IsAdmissible w] {h H M : ℕ}
    (hHM : H ≤ M) {rhoIv piIv : DInt} (hrho : rhoIv.Mem (rho w)) (hpi : piIv.Mem Real.pi)
    {qs : List DInt} {qr : List ℝ} (hqs : List.Forall₂ (fun qI qr_i ↦ qI.Mem qr_i) qs qr)
    (hpolyC : ∀ u : ℂ, (1 - u) * evalCPoly qr u = charPolyC w ((rho w : ℂ) * u))
    {R0Num R0Den R1Num R1Den deltaNum deltaDen mBdNum mBdDen mCircNum mCircDen
      cBranchNum cBranchDen : ℤ} {depth Ncut N0 : ℕ}
    (hR0Den : 0 < R0Den) (hR1Den : 0 < R1Den) (hmBdDen : 0 < mBdDen)
    (hmCircDen : 0 < mCircDen) (hcDen : 0 < cBranchDen)
    (hmBd0 : 0 ≤ mBdNum) (hNcut : 0 < Ncut)
    (hR1_lt_R0 : (R1Num : ℝ) / (R1Den : ℝ) < (R0Num : ℝ) / (R0Den : ℝ))
    (hR0_rho : rho w * ((R0Num : ℝ) / (R0Den : ℝ)) < 1)
    (hquad : checkQuadTree w.a w.b w.c M rhoIv qs
      (DInt.ofFrac R0Num R0Den.toNat).sq.hi
      (DInt.ofFrac R1Num R1Den.toNat).sq.lo
      (DInt.ofFrac R1Num R1Den.toNat).sq.hi
      (DInt.ofFrac mBdNum mBdDen.toNat).sq.lo
      (DInt.ofFrac mCircNum mCircDen.toNat).sq.lo
      depth (upperHalfBox R0Num R0Den) = true)
    (hcut : checkCut1D w.a w.b w.c w.d M rhoIv qs R1Num R1Den cBranchNum cBranchDen Ncut = true)
    (hhankel : hankelCheck piIv R1Num R1Den deltaNum deltaDen cBranchNum cBranchDen
      mCircNum mCircDen N0 = true) :
    ∀ n : ℕ, N0 ≤ n → 0 ≤ coeff n (lInfSeries w - kUpperLowerSeries w h H M) := by
  let R₀ : ℝ := (R0Num : ℝ) / (R0Den : ℝ)
  let R₁ : ℝ := (R1Num : ℝ) / (R1Den : ℝ)
  let δ : ℝ := (deltaNum : ℝ) / (deltaDen : ℝ)
  let c_branch : ℝ := (cBranchNum : ℝ) / (cBranchDen : ℝ)
  let M_bd : ℝ := (mBdNum : ℝ) / (mBdDen : ℝ)
  let M_circ : ℝ := (mCircNum : ℝ) / (mCircDen : ℝ)
  obtain ⟨hN0_ge1, hδ1, hδ0, hc_nn, hM_circ, hhankel_ge⟩ := hankelCheck_sound hpi hhankel
  have hR1 : 1 < R₁ := by linarith [hδ0, hδ1]
  have hR1₀ : R₁ < R₀ := hR1_lt_R0
  have hR0_gt1 : 1 < R₀ := hR1.trans hR1₀
  have hR1_rho : rho w * R₁ < 1 :=
    (mul_lt_mul_of_pos_left hR1₀ (rho_pos w)).trans hR0_rho
  have hM_bd : 0 ≤ M_bd :=
    div_nonneg (by exact_mod_cast hmBd0) (Int.cast_pos.mpr hmBdDen).le
  have hR1_gt_int : R1Den < R1Num := by
    have h1 : (1 : ℝ) < (R1Num : ℝ) / (R1Den : ℝ) := hR1
    have h2 : (R1Den : ℝ) < (R1Num : ℝ) := (one_lt_div (Int.cast_pos.mpr hR1Den)).mp h1
    exact_mod_cast h2
  have hR0_mem : (DInt.ofFrac R0Num R0Den.toNat).Mem R₀ := by
    have hcast : (R0Den.toNat : ℝ) = (R0Den : ℝ) := by
      exact_mod_cast (by omega : (R0Den.toNat : ℤ) = R0Den)
    simpa [R₀, hcast] using DInt.ofFrac_mem R0Num (by omega : 0 < R0Den.toNat)
  have hR1_mem : (DInt.ofFrac R1Num R1Den.toNat).Mem R₁ := by
    have hcast : (R1Den.toNat : ℝ) = (R1Den : ℝ) := by
      exact_mod_cast (by omega : (R1Den.toNat : ℤ) = R1Den)
    simpa [R₁, hcast] using DInt.ofFrac_mem R1Num (by omega : 0 < R1Den.toNat)
  have hMBd_mem : (DInt.ofFrac mBdNum mBdDen.toNat).Mem M_bd := by
    have hcast : (mBdDen.toNat : ℝ) = (mBdDen : ℝ) := by
      exact_mod_cast (by omega : (mBdDen.toNat : ℤ) = mBdDen)
    simpa [M_bd, hcast] using DInt.ofFrac_mem mBdNum (by omega : 0 < mBdDen.toNat)
  have hMCirc_mem : (DInt.ofFrac mCircNum mCircDen.toNat).Mem M_circ := by
    have hcast : (mCircDen.toNat : ℝ) = (mCircDen : ℝ) := by
      exact_mod_cast (by omega : (mCircDen.toNat : ℤ) = mCircDen)
    simpa [M_circ, hcast] using DInt.ofFrac_mem mCircNum (by omega : 0 < mCircDen.toNat)
  have hR0Ceil : R₀ ^ 2 ≤ ((DInt.ofFrac R0Num R0Den.toNat).sq.hi : ℝ) / (dScale : ℝ) := by
    have hsq := DInt.sq_mem hR0_mem; rw [DInt.mem_iff] at hsq; exact hsq.2
  have hR1Floor : ((DInt.ofFrac R1Num R1Den.toNat).sq.lo : ℝ) / (dScale : ℝ) ≤ R₁ ^ 2 := by
    have hsq := DInt.sq_mem hR1_mem; rw [DInt.mem_iff] at hsq; exact hsq.1
  have hR1Ceil : R₁ ^ 2 ≤ ((DInt.ofFrac R1Num R1Den.toNat).sq.hi : ℝ) / (dScale : ℝ) := by
    have hsq := DInt.sq_mem hR1_mem; rw [DInt.mem_iff] at hsq; exact hsq.2
  have hMBdFloor : ((DInt.ofFrac mBdNum mBdDen.toNat).sq.lo : ℝ) / (dScale : ℝ) ≤ M_bd ^ 2 := by
    have hsq := DInt.sq_mem hMBd_mem; rw [DInt.mem_iff] at hsq; exact hsq.1
  have hMCircFloor :
      ((DInt.ofFrac mCircNum mCircDen.toNat).sq.lo : ℝ) / (dScale : ℝ) ≤ M_circ ^ 2 := by
    have hsq := DInt.sq_mem hMCirc_mem; rw [DInt.mem_iff] at hsq; exact hsq.1
  have hquad_top := checkQuadTree_sound w M hrho hqs hM_bd hM_circ
    hR0Ceil hR1Floor hR1Ceil hMBdFloor hMCircFloor hquad
  have hquad_all : ∀ u : ℂ, ‖u‖ ≤ R₀ → ¬ (1 ≤ u.re ∧ u.im = 0) →
      0 < (slitModelP w qr u).re ∧ slitModelDenom1 w qr u ≠ 0 ∧ slitModelDenom2 w qr u ≠ 0 ∧
        (‖u‖ ≤ R₁ → ‖slitModelFun w qr M u‖ ≤ M_bd) ∧
        (‖u‖ = R₁ → ‖slitModelFun w qr M u‖ ≤ M_circ) := by
    intro u hu_norm hu_not
    rcases le_or_gt 0 u.im with hu_im | hu_im
    · exact hquad_top u (mem_upperHalfBox hR0Den hu_norm hu_im) hu_norm hu_im hu_not
    · let v : ℂ := starRingEnd ℂ u
      have hv_norm : ‖v‖ ≤ R₀ := by simpa [v, Complex.norm_conj] using hu_norm
      have hv_im : 0 ≤ v.im := by
        have : v.im = -u.im := by simp [v, Complex.conj_im]
        linarith
      have hv_not : ¬ (1 ≤ v.re ∧ v.im = 0) := fun ⟨_, him0⟩ ↦ by
        have : v.im = -u.im := by simp [v, Complex.conj_im]
        linarith
      obtain ⟨hv_Pre, hv_d1, hv_d2, hv_bd, hv_circ⟩ :=
        hquad_top v (mem_upperHalfBox hR0Den hv_norm hv_im) hv_norm hv_im hv_not
      have hu_Pre : 0 < (slitModelP w qr u).re := by
        have hc : slitModelP w qr v = starRingEnd ℂ (slitModelP w qr u) :=
          slitModelP_conj w qr u
        have hre : (slitModelP w qr u).re = (slitModelP w qr v).re := by
          rw [hc, Complex.conj_re]
        exact hre ▸ hv_Pre
      have hd1_c : slitModelDenom1 w qr v = starRingEnd ℂ (slitModelDenom1 w qr u) :=
        slitModelDenom1_conj w qr hu_not hu_Pre
      have hd2_c : slitModelDenom2 w qr v = starRingEnd ℂ (slitModelDenom2 w qr u) :=
        slitModelDenom2_conj w qr hu_not hu_Pre
      have hE_c : slitModelFun w qr M v = starRingEnd ℂ (slitModelFun w qr M u) :=
        slitModelFun_conj w qr M hu_not hu_Pre
      refine ⟨hu_Pre, fun h0 ↦ hv_d1 (by rw [hd1_c, h0, map_zero]),
        fun h0 ↦ hv_d2 (by rw [hd2_c, h0, map_zero]), fun hR1' ↦ ?_, fun hR1' ↦ ?_⟩
      · have := hv_bd (by simpa [v, Complex.norm_conj] using hR1')
        rwa [hE_c, Complex.norm_conj] at this
      · have := hv_circ (by simpa [v, Complex.norm_conj] using hR1')
        rwa [hE_c, Complex.norm_conj] at this
  have hP_re : ∀ u ∈ slitDisc R₀, 0 < (slitModelP w qr u).re :=
    fun u hu ↦ (hquad_all u hu.1.le hu.2).1
  have hd1_ne : ∀ u ∈ slitDisc R₀, slitModelDenom1 w qr u ≠ 0 :=
    fun u hu ↦ (hquad_all u hu.1.le hu.2).2.1
  have hd2_ne : ∀ u ∈ slitDisc R₀, slitModelDenom2 w qr u ≠ 0 :=
    fun u hu ↦ (hquad_all u hu.1.le hu.2).2.2.1
  have hE_diff : DifferentiableOn ℂ (slitModelFun w qr M) (slitDisc R₀) :=
    differentiableOn_slitModelFun w qr M hR0_rho.le hP_re hd1_ne hd2_ne
  have hE_conj : ∀ u : ℂ, ‖u‖ < R₀ → ¬ (1 ≤ u.re ∧ u.im = 0) →
      slitModelFun w qr M (starRingEnd ℂ u) = starRingEnd ℂ (slitModelFun w qr M u) :=
    fun u hu hnot ↦ slitModelFun_conj w qr M hnot (hP_re u ⟨hu, hnot⟩)
  have hpoly : ∀ r : ℝ, (1 - r) * evalRPoly qr r = charPoly w (rho w * r) := by
    intro r
    have hc := hpolyC (r : ℂ)
    rw [evalCPoly_ofReal, ← Complex.ofReal_mul, charPolyC_ofReal] at hc
    exact Complex.ofReal_inj.mp (by push_cast at hc ⊢; exact hc)
  have hcut_spec := checkCut1D_sound w M hrho hqs hpoly hR1Den hR1_gt_int hcDen hNcut hR1_rho hcut
  have hE_cut_lim : ∀ r ∈ Set.Ioo (1 : ℝ) R₁,
      Tendsto (fun θ : ℝ ↦ slitModelFun w qr M ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (slitModelCutFun w qr M r)) := fun r hr ↦ by
    have hz1 : rho w * r < 1 := (mul_lt_mul_of_pos_left hr.2 (rho_pos w)).trans hR1_rho
    exact tendsto_slitModelFun_cut w qr M hr.1 hz1 (hcut_spec r hr).1
  have hE_cut_lb : ∀ r ∈ Set.Ioo (1 : ℝ) R₁,
      c_branch * Real.sqrt (r - 1) ≤ (slitModelCutFun w qr M r).im :=
    fun r hr ↦ (hcut_spec r hr).2
  have hE_bd : ∀ u : ℂ, ‖u‖ ≤ R₁ → ¬ (1 ≤ u.re ∧ u.im = 0) →
      ‖slitModelFun w qr M u‖ ≤ M_bd := fun u hu hnot ↦
    (hquad_all u (hu.trans hR1₀.le) hnot).2.2.2.1 hu
  have hE_circ : ∀ u : ℂ, ‖u‖ = R₁ → u ≠ (R₁ : ℂ) →
      ‖slitModelFun w qr M u‖ ≤ M_circ := fun u hu hne ↦ by
    have hnot : ¬ (1 ≤ u.re ∧ u.im = 0) := fun ⟨hre, him⟩ ↦ by
      have hnorm_re : ‖u‖ = u.re := by
        have h1 : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [him])
        conv_lhs => rw [h1]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hre_eq : u.re = R₁ := hnorm_re ▸ hu
      exact hne (Complex.ext hre_eq him)
    exact (hquad_all u (hu ▸ hR1₀.le) hnot).2.2.2.2 hu
  have heq_ball : Set.EqOn (slitModelFun w qr M)
      (fun u : ℂ ↦ (lInfSeries w - kUpperLowerSeries w h H M).evalAt ((rho w : ℂ) * u))
      (Metric.ball 0 1) :=
    slitModelFun_eqOn_ball w qr hHM hpolyC hR0_gt1.le hP_re hd1_ne hd2_ne
  let S : PowerSeries ℝ := lInfSeries w - kUpperLowerSeries w h H M
  have hS_disc : S.OnOpenDisc (rho w) :=
    (lInfSeries_onOpenDisc_rho w).sub (kUpperLowerSeries_onOpenDisc_rho w h H M)
  let c_scal : ℕ → ℂ := fun n ↦ ((coeff n S * (rho w) ^ n : ℝ) : ℂ)
  have hsum_ball : ∀ y ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c_scal n * y ^ n) (slitModelFun w qr M y) := by
    intro y hy
    have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hzy : ‖(rho w : ℂ) * y‖ < rho w := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rho_pos w).le]
      exact mul_lt_of_lt_one_right (rho_pos w) hy_norm
    have hs := hS_disc.hasSum_evalAt hzy
    have heq_y : S.evalAt ((rho w : ℂ) * y) = slitModelFun w qr M y := (heq_ball hy).symm
    rw [heq_y] at hs
    refine hs.congr_fun fun n ↦ ?_
    dsimp only [c_scal]
    rw [Complex.real_smul, mul_pow]
    push_cast; ring
  have hfps : HasFPowerSeriesOnBall (slitModelFun w qr M) (.ofScalars ℂ c_scal) 0
      (ENNReal.ofReal (1 / 2 : ℝ)) := by
    refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
      ENNReal.ofReal_pos.mpr (by norm_num), fun {y} hy ↦ ?_⟩
    · have hr'_lt : (r' : ℝ) < 1 / 2 := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hr'
        exact hr'
      have hs := hsum_ball ((r' : ℝ) : ℂ) (by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg r'.2] using hr'_lt.trans (by norm_num : (1 / 2 : ℝ) < 1))
      have hbd := tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
      let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦
          ‖c_scal n * ((r' : ℝ) : ℂ) ^ n‖)
      refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hnorm_eq : ‖c_scal n‖ * (r' : ℝ) ^ n = ‖c_scal n * ((r' : ℝ) : ℂ) ^ n‖ := by
        rw [norm_mul, norm_pow]; simp
      rw [hnorm_eq]
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c_scal k * ((r' : ℝ) : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this.le.trans (le_max_left _ _)
    · have hy_lt : ‖y‖ < 1 / 2 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
          ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hy
        exact hy
      have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 :=
        Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hy_lt.trans (by norm_num))
      simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        hsum_ball y hy_ball
  intro n hn
  have hn1 : 1 ≤ n := hN0_ge1.trans hn
  have hderiv : c_scal n = iteratedDeriv n (slitModelFun w qr M) 0 / (n.factorial : ℂ) := by
    have h1 := hfps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at h1
    rw [← h1, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  have hre : coeff n S * (rho w) ^ n =
      (iteratedDeriv n (slitModelFun w qr M) 0 / (n.factorial : ℂ)).re := by
    have hder_re := congrArg Complex.re hderiv
    simpa [c_scal, ← Complex.ofReal_pow] using hder_re
  have hkey := hankel_keyhole_re_coeff_ge hR1 hR1₀ hδ0 hδ1 hE_diff hE_conj hE_cut_lim
    hc_nn hM_bd hM_circ hE_cut_lb hE_bd hE_circ hn1
  have hpos_ge := (hhankel_ge n hn).trans hkey
  rw [← hre] at hpos_ge
  exact nonneg_of_mul_nonneg_left hpos_ge (pow_pos (rho_pos w) n)

end Papers.arxiv_1509_06139
