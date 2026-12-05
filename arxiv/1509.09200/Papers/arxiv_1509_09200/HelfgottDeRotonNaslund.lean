module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_1509_09200.LargeSpectrumBohr
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Helfgott–De Roton and Naslund Bounded Approximation Lemmas

Formalizes Sections 3 and 4 of Sean Prendiville's *Four variants of the Fourier-analytic
transference principle* (`arXiv:1509.09200v1`), proved in Lean with standard Lean axioms strictly
inside `namespace Papers.arxiv_1509_09200`:

1. Helfgott–De Roton's $L^2$-bounded approximation lemma (`helfgottDeRotonBoundedApprox` and its
   support-localized refinement `helfgottDeRotonBoundedApprox_support`), replacing Green's
   double-convolution $L^\infty$ bound with a single Bohr convolution $g = f * \sigma$ when
   `ν` satisfies a two-point correlation estimate and $L^2$-boundedness of level `θ`.
2. Naslund's $L^k$-bounded approximation lemma (`naslundBoundedApprox`), bounding the $L^k$ norm
   of $g = f * \sigma$ for $k \le \tfrac{1}{2}\sqrt{\log(\theta^{-1})}$ via $k$-point correlation,
   $L^\infty$-boundedness of level `θ`, and a tuple-image-cardinality decomposition.

## Main declarations

- `Papers.arxiv_1509_09200.helfgottDeRotonBoundedApprox_support`
- `Papers.arxiv_1509_09200.helfgottDeRotonBoundedApprox`
- `Papers.arxiv_1509_09200.naslundBoundedApprox`

## Source correspondence

`BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- Section 3 (`\label{helfgottderoton}`, lines 410–463): `helfgottDeRotonBoundedApprox_support`,
  `helfgottDeRotonBoundedApprox` (Theorem 3.1)
- Section 4 (`\label{naslund}`, lines 529–589): `naslundBoundedApprox` (Theorem 4.1)
-/

public section

namespace Papers.arxiv_1509_09200

open Finset
open scoped BigOperators Pointwise

/-! ### Shared Bohr-Set Support, Convolution, and Parameter Bounds -/

private lemma bohrSet_subset_Icc {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ}
    (hε1 : ε ≤ 1) : bohrSet N S ε ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  intro m hm
  rcases mem_bohrSet_iff_abs.mp hm with ⟨hm_lo, hm_hi, _⟩
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (by nlinarith : -((N : ℝ)) ≤ (m : ℝ)),
    by exact_mod_cast (by nlinarith : (m : ℝ) ≤ (N : ℝ))⟩

private lemma intConv_bohrAvg_support_Icc {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ}
    (hε1 : ε ≤ 1) {h : ℤ → ℝ} (hh_supp : ∀ n ∉ Int.intervalIcc N, h n = 0) :
    ∀ n ∉ Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)),
      Int.intConv h (bohrAvg N S ε) n = 0 := by
  intro n hn; by_contra hne
  rcases Finset.mem_add.mp (Int.support_intConv_subset hh_supp (bohrAvg_support N S ε) hne) with
    ⟨a, ha, b, hb, rfl⟩
  have ha_b := Int.mem_intervalIcc.mp ha
  have hb_b := Finset.mem_Icc.mp (bohrSet_subset_Icc hε1 hb)
  exact hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma intConv_bohrAvg_eq {N : ℕ} (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ)
    (h : ℤ → ℝ) (n : ℤ) :
    Int.intConv h (bohrAvg N S ε) n =
      (#(bohrSet N S ε) : ℝ)⁻¹ * ∑ m ∈ bohrSet N S ε, h (n + m) := by
  rw [Int.intConv_def, ← (Equiv.addLeft n).tsum_eq]
  have hterm : (fun m : ℤ ↦ h ((Equiv.addLeft n) m) * bohrAvg N S ε (n - (Equiv.addLeft n) m)) =
      fun m : ℤ ↦
        if m ∈ bohrSet N S ε then h (n + m) * (#(bohrSet N S ε) : ℝ)⁻¹ else 0 := by
    ext m; change h (n + m) * bohrAvg N S ε (n - (n + m)) = _
    rw [sub_add_cancel_left]; simp only [bohrAvg_apply, neg_mem_bohrSet_iff]; split_ifs <;> simp
  rw [hterm,
    tsum_eq_sum (s := bohrSet N S ε) (fun m hm ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hm),
    Finset.sum_congr rfl (fun m hm ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hm hnot),
    ← Finset.sum_mul, mul_comm]

private lemma intConv_bohrAvg_mono {N : ℕ} (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ)
    {f ν : ℤ → ℝ} (hfν : ∀ n, f n ≤ ν n) (n : ℤ) :
    Int.intConv f (bohrAvg N S ε) n ≤ Int.intConv ν (bohrAvg N S ε) n := by
  rw [intConv_bohrAvg_eq, intConv_bohrAvg_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hfν (n + m)) (by positivity)

private lemma prod_shift_eq_zero_of_not_mem_Icc {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))}
    {ε : ℝ} (hε1 : ε ≤ 1) {ν : ℤ → ℝ} (hν_supp : ∀ n ∉ Int.intervalIcc N, ν n = 0)
    {l : ℕ} (hl : 1 ≤ l) (m : Fin l → ℤ) (hmB : ∀ j, m j ∈ bohrSet N S ε) {n : ℤ}
    (hn : n ∉ Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ))) :
    (∏ j : Fin l, ν (n + m j)) = 0 := by
  let j₀ : Fin l := ⟨0, hl⟩
  have hm_b := Finset.mem_Icc.mp (bohrSet_subset_Icc hε1 (hmB j₀))
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) (hν_supp _ ?_)
  rw [Int.mem_intervalIcc]; intro ⟨h1, h2⟩; exact hn (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma rpow_bohr_ge_rpow_half {C_A p θ : ℝ} (hC_A : 0 < C_A) (hp : 0 < p)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : 2 * C_A * (2 : ℝ) ^ (p + 2) < Real.log θ⁻¹) :
    let ε : ℝ := (2 * C_A / Real.log θ⁻¹) ^ (1 / (p + 2))
    0 < ε ∧ ε ≤ 1 / 2 ∧ θ ^ (1 / 2 : ℝ) ≤ ε ^ (C_A * ε ^ (-p - 1)) := by
  intro ε
  have hL_pos : 0 < Real.log θ⁻¹ := Real.log_pos ((one_lt_inv₀ hθ0).mpr hθ1)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos (by positivity) hL_pos) _
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (p + 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hdiv_le : 2 * C_A / Real.log θ⁻¹ ≤ (1 / 2 : ℝ) ^ (p + 2) := by
    have h1 : 2 * C_A / Real.log θ⁻¹ ≤ ((2 : ℝ) ^ (p + 2))⁻¹ :=
      (div_le_iff₀ hL_pos).mpr (by
        calc 2 * C_A = ((2 : ℝ) ^ (p + 2))⁻¹ * (2 * C_A * (2 : ℝ) ^ (p + 2)) := by
              rw [mul_comm (2 * C_A), ← mul_assoc, inv_mul_cancel₀ h2p_pos.ne', one_mul]
          _ ≤ ((2 : ℝ) ^ (p + 2))⁻¹ * Real.log θ⁻¹ := by gcongr)
    simpa only [one_div, Real.inv_rpow zero_le_two] using h1
  have hε_le : ε ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ 1 / (p + 2))).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith), Real.rpow_one]
  refine ⟨hε_pos, hε_le, ?_⟩
  rw [Real.rpow_def_of_pos hθ0, Real.rpow_def_of_pos hε_pos, Real.exp_le_exp]
  have hlog_inv : Real.log ε⁻¹ ≤ ε⁻¹ :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hε_pos)).trans (by linarith)
  have hprod_exp : ε⁻¹ * ε ^ (-p - 1) = ε ^ (-(p + 2)) := by
    rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε_pos]; congr 1; ring
  have hε_pow : ε ^ (-(p + 2)) = Real.log θ⁻¹ / (2 * C_A) := by
    dsimp [ε]; rw [← Real.rpow_mul (by positivity)]
    have hexp : (1 / (p + 2)) * -(p + 2) = (-1 : ℝ) := by
      have hp2 : p + 2 ≠ 0 := by linarith
      field_simp
    rw [hexp, Real.rpow_neg_one, inv_div]
  have hmain : Real.log ε⁻¹ * (C_A * ε ^ (-p - 1)) ≤ Real.log θ⁻¹ * (1 / 2) := by
    calc Real.log ε⁻¹ * (C_A * ε ^ (-p - 1))
        ≤ ε⁻¹ * (C_A * ε ^ (-p - 1)) := mul_le_mul_of_nonneg_right hlog_inv (by positivity)
      _ = C_A * (ε⁻¹ * ε ^ (-p - 1)) := by ring
      _ = C_A * (Real.log θ⁻¹ / (2 * C_A)) := by rw [hprod_exp, hε_pow]
      _ = Real.log θ⁻¹ * (1 / 2) := by have hCne : C_A ≠ 0 := hC_A.ne'; field_simp
  rw [Real.log_inv] at hmain; rw [← neg_le_neg_iff]
  calc -(Real.log ε * (C_A * ε ^ (-p - 1))) = (-Real.log ε) * (C_A * ε ^ (-p - 1)) := by ring
    _ ≤ Real.log θ⁻¹ * (1 / 2) := hmain
    _ = -(Real.log θ * (1 / 2)) := by rw [Real.log_inv]; ring

private lemma realFourierSupNorm_le_of_log_le {C_A p θ : ℝ} (hC_A : 0 < C_A) (hp : 0 < p)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hL : Real.log θ⁻¹ ≤ 2 * C_A * (2 : ℝ) ^ (p + 2))
    {N : ℕ} {ν f : ℤ → ℝ} (hν : Int.IsMajorant N ν) (hf0 : ∀ n, 0 ≤ f n)
    (hfν : ∀ n, f n ≤ ν n) :
    Int.realFourierSupNorm (f - 0) ≤
      (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) *
        (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
  have hL_pos : 0 < Real.log θ⁻¹ := Real.log_pos ((one_lt_inv₀ hθ0).mpr hθ1)
  let L₀ : ℝ := 2 * C_A * (2 : ℝ) ^ (p + 2)
  have hL₀_pos : 0 < L₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos zero_lt_two _)
  have hν_m := Int.isMajorant_iff.mp hν
  have hf_supp : ∀ n ∉ Int.intervalIcc N, f n = 0 := fun n hn ↦
    le_antisymm ((hfν n).trans (hν_m.2.1 n hn).le) (hf0 n)
  have hf_sum : Summable f := Int.summable_of_support_subset_finset (S := Int.intervalIcc N)
    fun n hn ↦ Classical.not_not.mp fun hnot ↦ hn (hf_supp n hnot)
  have hnorm_le : Int.realFourierSupNorm (f - 0) ≤ 2 * (N : ℝ) := by
    rw [sub_zero, Int.realFourierSupNorm_eq_tsum hf_supp hf0]
    exact (hf_sum.tsum_le_tsum hfν hν.summable).trans hν_m.2.2.2
  have hrpow_le : L₀ ^ (-(1 / (p + 2))) ≤ (Real.log θ⁻¹) ^ (-(1 / (p + 2))) :=
    Real.rpow_le_rpow_of_nonpos hL_pos hL (neg_nonpos.mpr (by positivity))
  have hL₀_pow : L₀ ^ (1 / (p + 2)) = 2 * (2 * C_A) ^ (1 / (p + 2)) := by
    dsimp [L₀]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      mul_one_div_cancel (by linarith), Real.rpow_one, mul_comm]
  have hconst :
      (2 : ℝ) ≤ (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) * L₀ ^ (-(1 / (p + 2))) := by
    rw [Real.rpow_neg hL₀_pos.le, hL₀_pow]
    have hca_pos : 0 < (2 * C_A) ^ (1 / (p + 2)) := Real.rpow_pos_of_pos (by positivity) _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    calc (2 : ℝ) = 4 * (2 * C_A) ^ (1 / (p + 2)) * (2 * (2 * C_A) ^ (1 / (p + 2)))⁻¹ := by
          field_simp; ring
      _ ≤ (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) *
            (2 * (2 * C_A) ^ (1 / (p + 2)))⁻¹ := by gcongr; linarith
  calc Int.realFourierSupNorm (f - 0) ≤ 2 * (N : ℝ) := hnorm_le
    _ ≤ ((4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) * L₀ ^ (-(1 / (p + 2)))) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg N)
    _ ≤ (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) *
          (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
        have hfac_nn : 0 ≤ (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) := by positivity
        gcongr

private lemma realFourierSupNorm_sub_conv_bohr_rpow_le {C_A p θ : ℝ} (hC_A : 0 < C_A)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {N : ℕ} {ν f : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) :
    let ε := (2 * C_A / Real.log θ⁻¹) ^ (1 / (p + 2))
    let S := largeSpectrum f (ε * ∑' n : ℤ, ν n)
    Int.realFourierSupNorm (f - Int.intConv f (bohrAvg N S ε)) ≤
      (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) *
        (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
  intro ε S
  have hL_pos : 0 < Real.log θ⁻¹ := Real.log_pos ((one_lt_inv₀ hθ0).mpr hθ1)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos (by positivity) hL_pos) _
  have hε_eq : ε = (2 * C_A) ^ (1 / (p + 2)) * (Real.log θ⁻¹) ^ (-(1 / (p + 2))) := by
    dsimp [ε]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hL_pos.le),
      Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le]
  calc Int.realFourierSupNorm (f - Int.intConv f (bohrAvg N S ε))
      ≤ (2 * ε + 2 * Real.pi * ε) * ∑' n : ℤ, ν n :=
        realFourierSupNorm_sub_conv_bohr_le hν hf0 hfν hε_pos.le hε_pos.le
    _ ≤ (2 * ε + 2 * Real.pi * ε) * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Int.isMajorant_iff.mp hν).2.2.2 (by positivity)
    _ = (4 + 4 * Real.pi) * ε * (N : ℝ) := by ring
    _ = (4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)) *
          (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by rw [hε_eq]; ring

/-! ### Section 3: Helfgott–De Roton's $L^2$-Bounded Approximation Lemma (Theorem 3.1) -/

private lemma tsum_sq_intConv_nu_le {N : ℕ} {ν : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    {C_corr θ : ℝ} (hcorr : Int.HasTwoPointCorrelation N ν C_corr)
    (hL2 : Int.HasL2Boundedness N ν θ) {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : θ * (N : ℝ) ≤ #(bohrSet N S ε)) :
    ∑' n : ℤ, (Int.intConv ν (bohrAvg N S ε) n) ^ 2 ≤ (1 + C_corr) * (N : ℝ) := by
  let I : Finset ℤ := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ))
  let B : Finset ℤ := bohrSet N S ε
  let σ : ℤ → ℝ := bohrAvg N S ε
  have hν_m := Int.isMajorant_iff.mp hν
  have hcorr_m := Int.hasTwoPointCorrelation_iff.mp hcorr
  have hL2_m := Int.hasL2Boundedness_iff.mp hL2
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_bohrSet_pos N S hε0)
  have hC_nn : 0 ≤ C_corr * (N : ℝ) :=
    (tsum_nonneg fun n ↦ mul_nonneg (hν_m.1 n) (hν_m.1 (n + 1))).trans (hcorr_m 1 one_ne_zero)
  have hconv_supp : ∀ n ∉ I, (Int.intConv ν σ n) ^ 2 = 0 := fun n hn ↦ by
    rw [intConv_bohrAvg_support_Icc hε1 hν_m.2.1 n hn, sq, mul_zero]
  rw [tsum_eq_sum hconv_supp]
  have hexp : ∀ n : ℤ, (Int.intConv ν σ n) ^ 2 =
      ((#B : ℝ)⁻¹) ^ 2 * ∑ m₁ ∈ B, ∑ m₂ ∈ B, ν (n + m₁) * ν (n + m₂) := fun n ↦ by
    rw [intConv_bohrAvg_eq S ε ν n, mul_pow]; congr 1
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rfl
  simp_rw [hexp]; rw [← Finset.mul_sum]
  have hswap : ∑ n ∈ I, ∑ m₁ ∈ B, ∑ m₂ ∈ B, ν (n + m₁) * ν (n + m₂) =
      ∑ m₁ ∈ B, ∑ m₂ ∈ B, ∑ n ∈ I, ν (n + m₁) * ν (n + m₂) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hpair : ∀ m₁ ∈ B, ∀ m₂ ∈ B, ∑ n ∈ I, ν (n + m₁) * ν (n + m₂) ≤
      (if m₁ = m₂ then θ * (N : ℝ) ^ 2 else 0) + C_corr * (N : ℝ) := by
    intro m₁ hm₁ m₂ hm₂
    have hnot : ∀ n ∉ I, ν (n + m₁) * ν (n + m₂) = 0 := fun n hn ↦ by
      let tup : Fin 2 → ℤ := fun i ↦ if (i : ℕ) = 0 then m₁ else m₂
      have hmB : ∀ j : Fin 2, tup j ∈ B := fun j ↦ by fin_cases j <;> simp [tup, hm₁, hm₂]
      simpa [Fin.prod_univ_two, tup] using
        prod_shift_eq_zero_of_not_mem_Icc hε1 hν_m.2.1 (by norm_num : 1 ≤ 2) tup hmB hn
    have hts : (∑' n : ℤ, ν (n + m₁) * ν (n + m₂)) = ∑ n ∈ I, ν (n + m₁) * ν (n + m₂) :=
      tsum_eq_sum hnot
    rw [← hts]
    let g : ℤ → ℝ := fun k ↦ ν k * ν (k + (m₂ - m₁))
    have hshift : (∑' n : ℤ, ν (n + m₁) * ν (n + m₂)) = ∑' k : ℤ, g k := by
      rw [← (Equiv.addRight m₁).tsum_eq g]; congr 1 with n
      change ν (n + m₁) * ν (n + m₂) = ν (n + m₁) * ν (n + m₁ + (m₂ - m₁))
      rw [show n + m₁ + (m₂ - m₁) = n + m₂ by ring]
    rw [hshift]
    by_cases heq : m₁ = m₂
    · subst heq
      have hsq : ∑' k : ℤ, ν k * ν (k + (m₁ - m₁)) = ∑' k : ℤ, ν k ^ 2 := by
        congr 1 with k; rw [sub_self, add_zero, sq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsq]
      exact le_add_of_le_of_nonneg hL2_m hC_nn
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), zero_add]
      exact hcorr_m (m₂ - m₁) (sub_ne_zero.mpr (Ne.symm heq))
  have hdouble : ∑ m₁ ∈ B, ∑ m₂ ∈ B, ∑ n ∈ I, ν (n + m₁) * ν (n + m₂) ≤
      (#B : ℝ) * (θ * (N : ℝ) ^ 2) + (#B : ℝ) ^ 2 * (C_corr * (N : ℝ)) := by
    calc ∑ m₁ ∈ B, ∑ m₂ ∈ B, ∑ n ∈ I, ν (n + m₁) * ν (n + m₂)
        ≤ ∑ m₁ ∈ B, ∑ m₂ ∈ B,
            ((if m₁ = m₂ then θ * (N : ℝ) ^ 2 else 0) + C_corr * (N : ℝ)) :=
          Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ hm₂ ↦ hpair m₁ hm₁ m₂ hm₂
      _ = (∑ m₁ ∈ B, ∑ m₂ ∈ B, if m₁ = m₂ then θ * (N : ℝ) ^ 2 else 0) +
            ∑ m₁ ∈ B, ∑ _m₂ ∈ B, C_corr * (N : ℝ) := by simp_rw [Finset.sum_add_distrib]
      _ = (#B : ℝ) * (θ * (N : ℝ) ^ 2) + (#B : ℝ) ^ 2 * (C_corr * (N : ℝ)) := by
          congr 1
          · have hdiag : ∀ m₁ ∈ B,
                (∑ m₂ ∈ B, if m₁ = m₂ then θ * (N : ℝ) ^ 2 else 0) = θ * (N : ℝ) ^ 2 :=
              fun m₁ hm₁ ↦ by rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hm₁ h)]
            rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
          · simp only [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  have hdiv_le : θ * (N : ℝ) / (#B : ℝ) ≤ 1 := (div_le_one hB_pos).mpr hB
  calc ((#B : ℝ)⁻¹) ^ 2 * ∑ m₁ ∈ B, ∑ m₂ ∈ B, ∑ n ∈ I, ν (n + m₁) * ν (n + m₂)
      ≤ ((#B : ℝ)⁻¹) ^ 2 * ((#B : ℝ) * (θ * (N : ℝ) ^ 2) + (#B : ℝ) ^ 2 * (C_corr * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = (θ * (N : ℝ) / (#B : ℝ)) * (N : ℝ) + C_corr * (N : ℝ) := by
        have hBne : (#B : ℝ) ≠ 0 := hB_pos.ne'; field_simp
    _ ≤ 1 * (N : ℝ) + C_corr * (N : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg N)) le_rfl
    _ = (1 + C_corr) * (N : ℝ) := by ring

/-- **Theorem 3.1** (`\label{helfgottderoton}`), support-localized form: if `ν` is a majorant on
`[N]` (`1 ≤ N`) satisfying a restriction estimate at exponent `p > 0`, a two-point correlation
estimate with constant `C_corr`, and `L²`-boundedness of level `θ ∈ (0, 1)`, then every
`0 ≤ f ≤ ν` admits a nonnegative approximant `g` supported in `[1 - N, 2N]` with
`∑' n, g(n)^2 ≤ (1 + C_corr) N` and `‖\hat{f} - \hat{g}‖_∞ ≤ C_F log(θ⁻¹)^{-1/(p+2)} N`. -/
theorem helfgottDeRotonBoundedApprox_support {p C_R : ℝ} (hp : 0 < p) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {ν : ℤ → ℝ}, Int.IsMajorant N ν →
        ∀ {C_corr θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) 1 →
        Int.HasRestrictionEstimate N ν p C_R →
        Int.HasTwoPointCorrelation N ν C_corr →
        Int.HasL2Boundedness N ν θ →
        ∀ {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ ν n) →
        ∃ g : ℤ → ℝ,
          (∀ n, 0 ≤ g n) ∧
          (∀ n ∉ Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)), g n = 0) ∧
          (∑' n : ℤ, g n ^ 2) ≤ (1 + C_corr) * (N : ℝ) ∧
          Int.realFourierSupNorm (f - g) ≤
            C_F * (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
  obtain ⟨C_A, hC_A, hbohr⟩ := card_bohrSet_ge (C_R := C_R) hp
  refine ⟨(4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)), by positivity, ?_⟩
  intro N hN ν hν C_corr θ ⟨hθ0, hθ1⟩ hR hcorr hL2 f hf0 hfν
  have hν_m := Int.isMajorant_iff.mp hν
  have hC_nn : 0 ≤ C_corr * (N : ℝ) :=
    (tsum_nonneg fun n ↦ mul_nonneg (hν_m.1 n) (hν_m.1 (n + 1))).trans
      (Int.hasTwoPointCorrelation_iff.mp hcorr 1 one_ne_zero)
  by_cases hL : 2 * C_A * (2 : ℝ) ^ (p + 2) < Real.log θ⁻¹
  · obtain ⟨hε_pos, hε_le, hθ_rpow⟩ := rpow_bohr_ge_rpow_half hC_A hp hθ0 hθ1 hL
    let ε : ℝ := (2 * C_A / Real.log θ⁻¹) ^ (1 / (p + 2))
    let S : Set (_root_.AddCircle (1 : ℝ)) := largeSpectrum f (ε * ∑' n : ℤ, ν n)
    let g : ℤ → ℝ := Int.intConv f (bohrAvg N S ε)
    have hf_supp : ∀ n ∉ Int.intervalIcc N, f n = 0 := fun n hn ↦
      le_antisymm ((hfν n).trans (hν_m.2.1 n hn).le) (hf0 n)
    have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ Int.intConv_nonneg hf0 (bohrAvg_nonneg N S ε) n
    have hg_supp : ∀ n ∉ Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)), g n = 0 :=
      intConv_bohrAvg_support_Icc (hε_le.trans (by norm_num)) hf_supp
    have hθ_le_half : θ ≤ θ ^ (1 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hB_ge : θ * (N : ℝ) ≤ #(bohrSet N S ε) := by
      calc θ * (N : ℝ) ≤ θ ^ (1 / 2 : ℝ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hθ_le_half (Nat.cast_nonneg N)
        _ ≤ ε ^ (C_A * ε ^ (-p - 1)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hθ_rpow (Nat.cast_nonneg N)
        _ ≤ #(bohrSet N S ε) :=
            hbohr hN hν hR hf0 hfν hε_pos (hε_le.trans (by norm_num)) hε_pos hε_le
    have hL2_g : ∑' n : ℤ, g n ^ 2 ≤ (1 + C_corr) * (N : ℝ) := by
      have hg_le_nu : ∀ n : ℤ, g n ^ 2 ≤ (Int.intConv ν (bohrAvg N S ε) n) ^ 2 := fun n ↦ by
        have h1 : g n ≤ Int.intConv ν (bohrAvg N S ε) n := intConv_bohrAvg_mono S ε hfν n
        nlinarith [hg_nn n]
      have hν_supp := intConv_bohrAvg_support_Icc (S := S) (hε_le.trans (by norm_num)) hν_m.2.1
      have hg_sq_sum : Summable (fun n : ℤ ↦ g n ^ 2) :=
        summable_of_ne_finset_zero (s := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)))
          fun n hn ↦ by rw [hg_supp n hn, sq, mul_zero]
      have hν_sq_sum : Summable (fun n : ℤ ↦ (Int.intConv ν (bohrAvg N S ε) n) ^ 2) :=
        summable_of_ne_finset_zero (s := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)))
          fun n hn ↦ by rw [hν_supp n hn, sq, mul_zero]
      exact (hg_sq_sum.tsum_le_tsum hg_le_nu hν_sq_sum).trans
        (tsum_sq_intConv_nu_le hν hcorr hL2 hε_pos.le (hε_le.trans (by norm_num)) hB_ge)
    exact ⟨g, hg_nn, hg_supp, hL2_g,
      realFourierSupNorm_sub_conv_bohr_rpow_le hC_A hθ0 hθ1 hν hf0 hfν⟩
  · push Not at hL
    refine ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, ?_,
      realFourierSupNorm_le_of_log_le hC_A hp hθ0 hθ1 hL hν hf0 hfν⟩
    simpa using (by linarith [Nat.cast_nonneg (α := ℝ) N] : 0 ≤ (1 + C_corr) * (N : ℝ))

/-- **Theorem 3.1** (`\label{helfgottderoton}`): Helfgott–De Roton's $L^2$-bounded approximation
lemma. If `ν` is a majorant on `[N]` (`1 ≤ N`) satisfying a restriction estimate at exponent
`p > 0`, a two-point correlation estimate with constant `C_corr`, and `L²`-boundedness of level
`θ ∈ (0, 1)`, then every `0 ≤ f ≤ ν` admits a nonnegative approximant `g` with
`∑' n, g(n)^2 ≤ (1 + C_corr) N` and `‖\hat{f} - \hat{g}‖_∞ ≤ C_F log(θ⁻¹)^{-1/(p+2)} N`. -/
theorem helfgottDeRotonBoundedApprox {p C_R : ℝ} (hp : 0 < p) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {ν : ℤ → ℝ}, Int.IsMajorant N ν →
        ∀ {C_corr θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) 1 →
        Int.HasRestrictionEstimate N ν p C_R →
        Int.HasTwoPointCorrelation N ν C_corr →
        Int.HasL2Boundedness N ν θ →
        ∀ {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ ν n) →
        ∃ g : ℤ → ℝ,
          (∀ n, 0 ≤ g n) ∧
          (∑' n : ℤ, g n ^ 2) ≤ (1 + C_corr) * (N : ℝ) ∧
          Int.realFourierSupNorm (f - g) ≤
            C_F * (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
  obtain ⟨C_F, hC_F, hmain⟩ := helfgottDeRotonBoundedApprox_support (C_R := C_R) hp
  refine ⟨C_F, hC_F, fun {N} hN {ν} hν {C_corr θ} hθ hR hcorr hL2 {f} hf0 hfν ↦ ?_⟩
  obtain ⟨g, hg0, _, hgL2, hgf⟩ := hmain hN hν hθ hR hcorr hL2 hf0 hfν
  exact ⟨g, hg0, hgL2, hgf⟩

/-! ### Section 4: Naslund's $L^k$-Bounded Approximation Lemma (Theorem 4.1) -/

private lemma two_mul_k_mul_k_pow_le_rpow {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hk_bound : (k : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log θ⁻¹)) :
    2 * (k : ℝ) * (k : ℝ) ^ k ≤ θ ^ (-(1 / 4 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
      (Real.log_exp 1)
  have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_pos
  have hL_nn : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ0).mpr hθ1.le)
  have hk_sq : (k : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * Real.log θ⁻¹ := by
    have hmul := mul_self_le_mul_self (Nat.cast_nonneg k) hk_bound
    calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq (k : ℝ)
      _ ≤ ((1 / 2 : ℝ) * Real.sqrt (Real.log θ⁻¹)) *
            ((1 / 2 : ℝ) * Real.sqrt (Real.log θ⁻¹)) := hmul
      _ = (1 / 4 : ℝ) * (Real.sqrt (Real.log θ⁻¹)) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * Real.log θ⁻¹ := by rw [Real.sq_sqrt hL_nn]
  have hlog_bound : Real.log (2 * (k : ℝ) * (k : ℝ) ^ k) ≤ (1 / 4 : ℝ) * Real.log θ⁻¹ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hk_pos.ne',
      Real.log_pow]
    have hmul : ((k : ℝ) + 1) * Real.log (k : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlogk (by linarith)
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (by positivity)] at hexp_le
  refine hexp_le.trans_eq ?_
  rw [Real.rpow_def_of_pos hθ0, Real.log_inv]; ring_nf

private lemma nat_choose_le_pow (n l : ℕ) : n.choose l ≤ n ^ l := by
  calc n.choose l ≤ l.factorial * n.choose l :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos l)
    _ = n.descFactorial l := (Nat.descFactorial_eq_factorial_mul_choose n l).symm
    _ ≤ n ^ l := Nat.descFactorial_le_pow n l

private lemma tsum_prod_tuple_le {N k : ℕ} {ν : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    {C_corr θ : ℝ} (hcorr : Int.HasMultiPointCorrelation N ν k C_corr)
    (hinf : Int.HasLInfBoundedness N ν θ) {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ}
    (hε1 : ε ≤ 1) (b : Fin k → bohrSet N S ε) :
    let T := Finset.univ.image (fun i : Fin k ↦ (b i).1)
    1 ≤ #T → #T ≤ k →
      ∑' n : ℤ, (∏ i : Fin k, ν (n + (b i).1)) ≤
        (θ * (N : ℝ)) ^ (k - #T) * (C_corr * (N : ℝ)) := by
  intro T hl1 hlk
  have hν_m := Int.isMajorant_iff.mp hν
  have hcorr_m := Int.hasMultiPointCorrelation_iff.mp hcorr
  have hinf_m := Int.hasLInfBoundedness_iff.mp hinf
  let l : ℕ := #T
  let e : Fin l ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let m : Fin l → ℤ := fun j ↦ (e j).1
  have hm_inj : Function.Injective m := Subtype.val_injective.comp e.injective
  have hmB : ∀ j : Fin l, m j ∈ bohrSet N S ε := fun j ↦ by
    rcases Finset.mem_image.mp (e j).2 with ⟨i, _, hi⟩; dsimp [m]; exact hi ▸ (b i).2
  let f_idx : Fin k → Fin l := fun i ↦
    e.symm ⟨(b i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hf_surj : Function.Surjective f_idx := fun j ↦ by
    rcases Finset.mem_image.mp (e j).2 with ⟨i, _, hi⟩
    refine ⟨i, ?_⟩; dsimp [f_idx]
    rw [show (⟨(b i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : T) = e j from
      Subtype.ext hi, Equiv.symm_apply_apply]
  let s : Fin l → Fin k := Function.surjInv hf_surj
  have hs_right : ∀ j : Fin l, f_idx (s j) = j := Function.surjInv_eq hf_surj
  have hs_inj : Function.Injective s := fun j₁ j₂ h ↦ by
    have := congr_arg f_idx h; rwa [hs_right j₁, hs_right j₂] at this
  let K : Finset (Fin k) := Finset.univ.image s
  have hKc_card : #(Kᶜ) = k - l := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hs_inj,
      Finset.card_fin]
  have hpoint : ∀ n : ℤ,
      (∏ i : Fin k, ν (n + (b i).1)) ≤
        (θ * (N : ℝ)) ^ (k - l) * (∏ j : Fin l, ν (n + m j)) := by
    intro n
    have hsplit := (Finset.prod_mul_prod_compl K fun i ↦ ν (n + (b i).1)).symm
    have hfirst : (∏ i ∈ K, ν (n + (b i).1)) = ∏ j : Fin l, ν (n + m j) := by
      rw [Finset.prod_image (fun x _ y _ h ↦ hs_inj h)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have heq : (⟨(b (s j)).1, Finset.mem_image_of_mem _ (Finset.mem_univ (s j))⟩ : T) =
          e (f_idx (s j)) := (Equiv.apply_symm_apply e _).symm
      rw [hs_right j] at heq; rw [congr_arg Subtype.val heq]
    have hsecond : ∏ i ∈ Kᶜ, ν (n + (b i).1) ≤ (θ * (N : ℝ)) ^ (k - l) := by
      calc ∏ i ∈ Kᶜ, ν (n + (b i).1)
          ≤ ∏ _i ∈ Kᶜ, (θ * (N : ℝ)) :=
            Finset.prod_le_prod₀ (fun i _ ↦ hν_m.1 _) fun i _ ↦ hinf_m _
        _ = (θ * (N : ℝ)) ^ #(Kᶜ) := Finset.prod_const _
        _ = (θ * (N : ℝ)) ^ (k - l) := by rw [hKc_card]
    rw [hsplit, hfirst, mul_comm ((θ * (N : ℝ)) ^ (k - l))]
    exact mul_le_mul_of_nonneg_left hsecond (Finset.prod_nonneg fun _ _ ↦ hν_m.1 _)
  let I : Finset ℤ := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ))
  have hlhs_sum : Summable (fun n : ℤ ↦ ∏ i : Fin k, ν (n + (b i).1)) :=
    summable_of_ne_finset_zero (s := I) fun n hn ↦
      prod_shift_eq_zero_of_not_mem_Icc hε1 hν_m.2.1 (hl1.trans hlk) (fun i ↦ (b i).1)
        (fun i ↦ (b i).2) hn
  have hrhs_sum : Summable (fun n : ℤ ↦ (θ * (N : ℝ)) ^ (k - l) * ∏ j : Fin l, ν (n + m j)) :=
    summable_of_ne_finset_zero (s := I) fun n hn ↦ by
      rw [prod_shift_eq_zero_of_not_mem_Icc hε1 hν_m.2.1 hl1 m hmB hn, mul_zero]
  have hθN_nn : 0 ≤ θ * (N : ℝ) := (hν_m.1 0).trans (hinf_m 0)
  calc ∑' n : ℤ, (∏ i : Fin k, ν (n + (b i).1))
      ≤ ∑' n : ℤ, (θ * (N : ℝ)) ^ (k - l) * (∏ j : Fin l, ν (n + m j)) :=
        hlhs_sum.tsum_le_tsum hpoint hrhs_sum
    _ = (θ * (N : ℝ)) ^ (k - l) * ∑' n : ℤ, (∏ j : Fin l, ν (n + m j)) := tsum_mul_left
    _ ≤ (θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hcorr_m l hl1 hlk m hm_inj) (pow_nonneg hθN_nn _)

private lemma tsum_pow_intConv_nu_le {N k : ℕ} (hk : 1 ≤ k) {ν : ℤ → ℝ}
    (hν : Int.IsMajorant N ν) {C_corr θ : ℝ} (hC_corr : 0 ≤ C_corr)
    (hcorr : Int.HasMultiPointCorrelation N ν k C_corr)
    (hinf : Int.HasLInfBoundedness N ν θ) {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hB : 2 * (k : ℝ) * (k : ℝ) ^ k * (θ * (N : ℝ)) ≤ #(bohrSet N S ε)) :
    ∑' n : ℤ, (Int.intConv ν (bohrAvg N S ε) n) ^ k ≤ 2 * C_corr * (N : ℝ) := by
  classical
  have hν_m := Int.isMajorant_iff.mp hν
  have hcorr_m := Int.hasMultiPointCorrelation_iff.mp hcorr
  have hinf_m := Int.hasLInfBoundedness_iff.mp hinf
  let I : Finset ℤ := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ))
  let B : Finset ℤ := bohrSet N S ε
  let σ : ℤ → ℝ := bohrAvg N S ε
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_bohrSet_pos N S hε0)
  have hCN_nn : 0 ≤ C_corr * (N : ℝ) := mul_nonneg hC_corr (Nat.cast_nonneg N)
  have hθN_nn : 0 ≤ θ * (N : ℝ) := (hν_m.1 0).trans (hinf_m 0)
  have hconv_supp : ∀ n ∉ I, (Int.intConv ν σ n) ^ k = 0 := fun n hn ↦ by
    rw [intConv_bohrAvg_support_Icc hε1 hν_m.2.1 n hn, zero_pow (by omega)]
  rw [tsum_eq_sum hconv_supp]
  let Φ : (Fin k → B) → ℝ := fun b ↦ ∑' n : ℤ, ∏ i : Fin k, ν (n + (b i).1)
  have hexp : ∑ n ∈ I, (Int.intConv ν σ n) ^ k =
      ((#B : ℝ)⁻¹) ^ k * ∑ b : Fin k → B, Φ b := by
    have h1 : ∀ n : ℤ, (Int.intConv ν σ n) ^ k =
        ((#B : ℝ)⁻¹) ^ k * ∑ b : Fin k → B, ∏ i : Fin k, ν (n + (b i).1) := fun n ↦ by
      rw [intConv_bohrAvg_eq S ε ν n, mul_pow, ← Finset.sum_coe_sort B fun m ↦ ν (n + m),
        Fintype.sum_pow]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_comm (s := I)]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact (tsum_eq_sum (s := I) fun n hn ↦
      prod_shift_eq_zero_of_not_mem_Icc hε1 hν_m.2.1 hk (fun i ↦ (b i).1)
        (fun i ↦ (b i).2) hn).symm
  rw [hexp]
  let Inj : Finset (Fin k → B) := Finset.univ.filter fun b ↦ Function.Injective b
  let NonInj : Finset (Fin k → B) := Finset.univ.filter fun b ↦ ¬ Function.Injective b
  have hsplit : ∑ b : Fin k → B, Φ b = (∑ b ∈ Inj, Φ b) + ∑ b ∈ NonInj, Φ b :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin k → B ↦ Function.Injective b)
      Φ).symm
  have hinj_le : ((#B : ℝ)⁻¹) ^ k * ∑ b ∈ Inj, Φ b ≤ C_corr * (N : ℝ) := by
    have hterm : ∀ b ∈ Inj, Φ b ≤ C_corr * (N : ℝ) := fun b hb ↦
      hcorr_m k hk (le_refl k) (fun i ↦ (b i).1)
        (Subtype.val_injective.comp (Finset.mem_filter.mp hb).2)
    have hcard : (#Inj : ℝ) ≤ (#B : ℝ) ^ k := by
      have hle : #Inj ≤ Fintype.card (Fin k → B) := Finset.card_filter_le _ _
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
      exact_mod_cast hle
    calc ((#B : ℝ)⁻¹) ^ k * ∑ b ∈ Inj, Φ b
        ≤ ((#B : ℝ)⁻¹) ^ k * ∑ _b ∈ Inj, (C_corr * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = ((#B : ℝ)⁻¹) ^ k * ((#Inj : ℝ) * (C_corr * (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((#B : ℝ)⁻¹) ^ k * ((#B : ℝ) ^ k * (C_corr * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hCN_nn) (by positivity)
      _ = C_corr * (N : ℝ) := by
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hB_pos.ne'), one_mul]
  let T_of : (Fin k → B) → Finset ℤ := fun b ↦ Finset.univ.image fun i : Fin k ↦ (b i).1
  have hT_mem : ∀ b ∈ NonInj, #(T_of b) ∈ Finset.Ico 1 k := by
    intro b hb
    have hnot : ¬ Function.Injective b := (Finset.mem_filter.mp hb).2
    have h1 : 1 ≤ #(T_of b) := Finset.card_pos.mpr
      ⟨(b ⟨0, hk⟩).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hlt : #(T_of b) < k := by
      rw [Function.Injective] at hnot; push Not at hnot
      rcases hnot with ⟨i, j, hij_eq, hij_ne⟩
      have hsub : T_of b ⊆ (Finset.univ.erase j).image fun t : Fin k ↦ (b t).1 := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        by_cases htj : t = j
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ i⟩,
            by rw [htj, hij_eq]⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htj, Finset.mem_univ t⟩, rfl⟩
      calc #(T_of b) ≤ #((Finset.univ.erase j).image fun t : Fin k ↦ (b t).1) :=
            Finset.card_le_card hsub
        _ ≤ #(Finset.univ.erase j) := Finset.card_image_le
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        _ < k := by omega
    exact Finset.mem_Ico.mpr ⟨h1, hlt⟩
  have hnoninj_le : ((#B : ℝ)⁻¹) ^ k * ∑ b ∈ NonInj, Φ b ≤ C_corr * (N : ℝ) := by
    have hpoint : ∑ b ∈ NonInj, Φ b ≤
        ∑ b ∈ NonInj, (θ * (N : ℝ)) ^ (k - #(T_of b)) * (C_corr * (N : ℝ)) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hmem := Finset.mem_Ico.mp (hT_mem b hb)
      exact tsum_prod_tuple_le hν hcorr hinf hε1 b hmem.1 hmem.2.le
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := NonInj) (t := Finset.Ico 1 k) (g := fun b ↦ #(T_of b))
      (fun b hb ↦ hT_mem b hb) (fun b ↦ (θ * (N : ℝ)) ^ (k - #(T_of b)) * (C_corr * (N : ℝ)))
    have hcard_Fl : ∀ l ∈ Finset.Ico 1 k,
        (#(NonInj.filter fun b ↦ #(T_of b) = l) : ℝ) ≤ (#B : ℝ) ^ l * (k : ℝ) ^ k := by
      intro l hl
      let F_l := NonInj.filter fun b ↦ #(T_of b) = l
      have hmaps : ∀ b ∈ F_l, T_of b ∈ B.powersetCard l := fun b hb ↦ by
        refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_filter.mp hb).2⟩
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (b i).2
      have hT_card : ∀ T ∈ B.powersetCard l, #(F_l.filter fun b ↦ T_of b = T) ≤ k ^ k := by
        intro T hT
        let val : (Fin k → B) → (Fin k → ℤ) := fun b i ↦ (b i).1
        have hle1 : #(F_l.filter fun b ↦ T_of b = T) ≤ #(Fintype.piFinset fun _ : Fin k ↦ T) :=
          Finset.card_le_card_of_injOn val
            (fun b hb ↦ Fintype.mem_piFinset.mpr fun i ↦ by
              rw [← (Finset.mem_filter.mp hb).2]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
            (fun b₁ _ b₂ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i))
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
          (Finset.mem_powersetCard.mp hT).2] at hle1
        exact hle1.trans (Nat.pow_le_pow_left (Finset.mem_Ico.mp hl).2.le k)
      have hsum_nat : #F_l ≤ (#B).choose l * k ^ k := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        calc ∑ T ∈ B.powersetCard l, #(F_l.filter fun b ↦ T_of b = T)
            ≤ ∑ _T ∈ B.powersetCard l, k ^ k := Finset.sum_le_sum hT_card
          _ = (#B).choose l * k ^ k := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
      exact_mod_cast hsum_nat.trans (Nat.mul_le_mul_right _ (nat_choose_le_pow (#B) l))
    let r : ℝ := θ * (N : ℝ) / (#B : ℝ)
    have hr_nn : 0 ≤ r := div_nonneg hθN_nn hB_pos.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdenom_ge : 1 ≤ 2 * (k : ℝ) * (k : ℝ) ^ k := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [one_le_pow₀ hk1 (n := k)]
    have hr_le : r ≤ (2 * (k : ℝ) * (k : ℝ) ^ k)⁻¹ := by
      rw [inv_eq_one_div]
      refine (div_le_div_iff₀ hB_pos (by positivity)).mpr ?_
      rw [one_mul, mul_comm]; exact hB
    have hr_le_one : r ≤ 1 := hr_le.trans (inv_le_one_of_one_le₀ hdenom_ge)
    have hIco_term : ∀ l ∈ Finset.Ico 1 k,
        ((#B : ℝ)⁻¹) ^ k *
            ((#(NonInj.filter fun b ↦ #(T_of b) = l) : ℝ) *
              ((θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ)))) ≤
          (2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ)) := by
      intro l hl
      have hk_split : k = (k - l) + l := (Nat.sub_add_cancel (Finset.mem_Ico.mp hl).2.le).symm
      have hpow_cancel : ((#B : ℝ)⁻¹) ^ k * (#B : ℝ) ^ l = ((#B : ℝ)⁻¹) ^ (k - l) := by
        conv_lhs =>
          rw [hk_split, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hB_pos.ne', one_pow, mul_one]
      have hr_pow : r ^ (k - l) ≤ (2 * (k : ℝ) * (k : ℝ) ^ k)⁻¹ :=
        ((pow_le_pow_of_le_one hr_nn hr_le_one
          (by have := (Finset.mem_Ico.mp hl).2; omega)).trans_eq (pow_one r)).trans hr_le
      have hBinv_nn : 0 ≤ ((#B : ℝ)⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hB_pos.le) k
      have hprod_nn : 0 ≤ (θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ)) :=
        mul_nonneg (pow_nonneg hθN_nn _) hCN_nn
      calc ((#B : ℝ)⁻¹) ^ k *
            ((#(NonInj.filter fun b ↦ #(T_of b) = l) : ℝ) *
              ((θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ))))
          ≤ ((#B : ℝ)⁻¹) ^ k * (((#B : ℝ) ^ l * (k : ℝ) ^ k) *
              ((θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcard_Fl l hl) hprod_nn)
              hBinv_nn
        _ = (k : ℝ) ^ k * ((((#B : ℝ)⁻¹) ^ k * (#B : ℝ) ^ l) * (θ * (N : ℝ)) ^ (k - l)) *
              (C_corr * (N : ℝ)) := by ring
        _ = (k : ℝ) ^ k * r ^ (k - l) * (C_corr * (N : ℝ)) := by
            rw [hpow_cancel, ← mul_pow]; dsimp [r]; rw [div_eq_inv_mul]
        _ ≤ (k : ℝ) ^ k * (2 * (k : ℝ) * (k : ℝ) ^ k)⁻¹ * (C_corr * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_pow (pow_nonneg hk_pos.le k)) hCN_nn
        _ = (2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ)) := by
            have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp
    have hsum_Ico : ∑ l ∈ Finset.Ico 1 k, (2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ)) ≤
        C_corr * (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hcard_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hterm_nn : 0 ≤ (2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ)) :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) hCN_nn
      calc ((k - 1 : ℕ) : ℝ) * ((2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ)))
          ≤ (k : ℝ) * ((2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le hterm_nn
        _ = (1 / 2 : ℝ) * (C_corr * (N : ℝ)) := by
            have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp
        _ ≤ 1 * (C_corr * (N : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hCN_nn
        _ = C_corr * (N : ℝ) := one_mul _
    calc ((#B : ℝ)⁻¹) ^ k * ∑ b ∈ NonInj, Φ b
        ≤ ((#B : ℝ)⁻¹) ^ k * ∑ l ∈ Finset.Ico 1 k,
            ∑ _b ∈ NonInj.filter fun b ↦ #(T_of b) = l,
              (θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (hpoint.trans_eq ?_)
            (pow_nonneg (inv_nonneg.mpr hB_pos.le) k)
          rw [← hfib]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
          rw [(Finset.mem_filter.mp hb).2]
      _ = ∑ l ∈ Finset.Ico 1 k, ((#B : ℝ)⁻¹) ^ k *
            ((#(NonInj.filter fun b ↦ #(T_of b) = l) : ℝ) *
              ((θ * (N : ℝ)) ^ (k - l) * (C_corr * (N : ℝ)))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _l ∈ Finset.Ico 1 k, (2 * (k : ℝ))⁻¹ * (C_corr * (N : ℝ)) :=
          Finset.sum_le_sum hIco_term
      _ ≤ C_corr * (N : ℝ) := hsum_Ico
  calc ((#B : ℝ)⁻¹) ^ k * ∑ b : Fin k → B, Φ b
      = ((#B : ℝ)⁻¹) ^ k * ∑ b ∈ Inj, Φ b + ((#B : ℝ)⁻¹) ^ k * ∑ b ∈ NonInj, Φ b := by
        rw [hsplit, mul_add]
    _ ≤ C_corr * (N : ℝ) + C_corr * (N : ℝ) := add_le_add hinj_le hnoninj_le
    _ = 2 * C_corr * (N : ℝ) := by ring

/-- **Theorem 4.1** (`\label{naslund}`): Naslund's $L^k$-bounded approximation lemma. If `ν` is
a majorant on `[N]` (`1 ≤ N`) satisfying a restriction estimate at exponent `p > 0`, a
`k`-point correlation estimate (`1 ≤ k`) with constant `C_corr`, and `L^∞`-boundedness of level
`θ ∈ (0, 1)` with `k ≤ (1 / 2) √(log(θ⁻¹))`, then every `0 ≤ f ≤ ν` admits a nonnegative
approximant `g` with `∑' n, g(n)^k ≤ 2 C_corr N` and
`‖\hat{f} - \hat{g}‖_∞ ≤ C_F log(θ⁻¹)^{-1/(p+2)} N`. -/
theorem naslundBoundedApprox {p C_R : ℝ} (hp : 0 < p) :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ {N k : ℕ}, 1 ≤ N → 1 ≤ k → ∀ {ν : ℤ → ℝ}, Int.IsMajorant N ν →
        ∀ {C_corr θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) 1 →
        Int.HasRestrictionEstimate N ν p C_R →
        Int.HasMultiPointCorrelation N ν k C_corr →
        Int.HasLInfBoundedness N ν θ →
        (k : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log θ⁻¹) →
        ∀ {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ ν n) →
        ∃ g : ℤ → ℝ,
          (∀ n, 0 ≤ g n) ∧
          (∑' n : ℤ, g n ^ k) ≤ 2 * C_corr * (N : ℝ) ∧
          Int.realFourierSupNorm (f - g) ≤
            C_F * (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
  obtain ⟨C_A, hC_A, hbohr⟩ := card_bohrSet_ge (C_R := C_R) hp
  refine ⟨(4 + 4 * Real.pi) * (2 * C_A) ^ (1 / (p + 2)), by positivity, ?_⟩
  intro N k hN hk ν hν C_corr θ ⟨hθ0, hθ1⟩ hR hcorr hinf hk_bound f hf0 hfν
  have hν_m := Int.isMajorant_iff.mp hν
  have hC_pos_mul : 0 < C_corr * (N : ℝ) := by
    have h1 := (Int.hasMultiPointCorrelation_iff.mp hcorr) 1 (le_refl 1) hk (fun _ ↦ 0)
      (fun i j _ ↦ Subsingleton.elim i j)
    have hsum_eq : (∑' n : ℤ, ∏ _i : Fin 1, ν (n + 0)) = ∑' n : ℤ, ν n := by
      congr 1 with n; simp
    rw [hsum_eq] at h1
    exact (hν.tsum_pos hN).trans_le h1
  have hC_corr : 0 ≤ C_corr :=
    nonneg_of_mul_nonneg_left hC_pos_mul.le (Nat.cast_pos.mpr hN)
  by_cases hL : 2 * C_A * (2 : ℝ) ^ (p + 2) < Real.log θ⁻¹
  · obtain ⟨hε_pos, hε_le, hθ_rpow⟩ := rpow_bohr_ge_rpow_half hC_A hp hθ0 hθ1 hL
    let ε : ℝ := (2 * C_A / Real.log θ⁻¹) ^ (1 / (p + 2))
    let S : Set (_root_.AddCircle (1 : ℝ)) := largeSpectrum f (ε * ∑' n : ℤ, ν n)
    let g : ℤ → ℝ := Int.intConv f (bohrAvg N S ε)
    have hf_supp : ∀ n ∉ Int.intervalIcc N, f n = 0 := fun n hn ↦
      le_antisymm ((hfν n).trans (hν_m.2.1 n hn).le) (hf0 n)
    have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ Int.intConv_nonneg hf0 (bohrAvg_nonneg N S ε) n
    have hg_supp := intConv_bohrAvg_support_Icc (S := S) (hε_le.trans (by norm_num)) hf_supp
    have hν_supp := intConv_bohrAvg_support_Icc (S := S) (hε_le.trans (by norm_num)) hν_m.2.1
    have hθ_34 : θ ^ (-(1 / 4 : ℝ)) * (θ * (N : ℝ)) = θ ^ (3 / 4 : ℝ) * (N : ℝ) := by
      rw [← mul_assoc]; congr 1
      calc θ ^ (-(1 / 4 : ℝ)) * θ = θ ^ (-(1 / 4 : ℝ)) * θ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = θ ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add hθ0 _ _).symm
        _ = θ ^ (3 / 4 : ℝ) := by norm_num
    have hB_ge : 2 * (k : ℝ) * (k : ℝ) ^ k * (θ * (N : ℝ)) ≤ #(bohrSet N S ε) := by
      calc 2 * (k : ℝ) * (k : ℝ) ^ k * (θ * (N : ℝ))
          ≤ θ ^ (-(1 / 4 : ℝ)) * (θ * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (two_mul_k_mul_k_pow_le_rpow hk hθ0 hθ1 hk_bound)
              (mul_nonneg hθ0.le (Nat.cast_nonneg N))
        _ = θ ^ (3 / 4 : ℝ) * (N : ℝ) := hθ_34
        _ ≤ θ ^ (1 / 2 : ℝ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4))
              (Nat.cast_nonneg N)
        _ ≤ ε ^ (C_A * ε ^ (-p - 1)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hθ_rpow (Nat.cast_nonneg N)
        _ ≤ #(bohrSet N S ε) :=
            hbohr hN hν hR hf0 hfν hε_pos (hε_le.trans (by norm_num)) hε_pos hε_le
    have hLk_g : ∑' n : ℤ, g n ^ k ≤ 2 * C_corr * (N : ℝ) := by
      have hg_le_nu : ∀ n : ℤ, g n ^ k ≤ (Int.intConv ν (bohrAvg N S ε) n) ^ k := fun n ↦
        pow_le_pow_left₀ (hg_nn n) (intConv_bohrAvg_mono S ε hfν n) k
      have hg_pow_sum : Summable (fun n : ℤ ↦ g n ^ k) :=
        summable_of_ne_finset_zero (s := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)))
          fun n hn ↦ by dsimp [g]; rw [hg_supp n hn, zero_pow (by omega)]
      have hν_pow_sum : Summable (fun n : ℤ ↦ (Int.intConv ν (bohrAvg N S ε) n) ^ k) :=
        summable_of_ne_finset_zero (s := Finset.Icc (1 - (N : ℤ)) (2 * (N : ℤ)))
          fun n hn ↦ by rw [hν_supp n hn, zero_pow (by omega)]
      exact (hg_pow_sum.tsum_le_tsum hg_le_nu hν_pow_sum).trans
        (tsum_pow_intConv_nu_le hk hν hC_corr hcorr hinf hε_pos.le
          (hε_le.trans (by norm_num)) hB_ge)
    exact ⟨g, hg_nn, hLk_g,
      realFourierSupNorm_sub_conv_bohr_rpow_le hC_A hθ0 hθ1 hν hf0 hfν⟩
  · push Not at hL
    refine ⟨0, fun _ ↦ le_rfl, ?_,
      realFourierSupNorm_le_of_log_le hC_A hp hθ0 hθ1 hL hν hf0 hfν⟩
    simp only [Pi.zero_apply, zero_pow (by omega : k ≠ 0), tsum_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hC_corr) (Nat.cast_nonneg N)

end Papers.arxiv_1509_09200
