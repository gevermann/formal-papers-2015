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

public import Papers.arxiv_1509_06139.LowerBound

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Lemma 5, Corollary 3, and Main Asymptotic Bounds (Theorem 1)

This module completes Section 4 and establishes the main theorem
Theorem 1 of Gittenberger and Gołębiewski (`arXiv:1509.06139v1`):

1. **Repaired Lemma 5 (`kUpperLowerFun_hasHalfExp`)** and **counterexample to the
   literal formula (`lemma_5_literal_false`)**: derives the Puiseux expansion of
   `kUpperLowerFun` on `rescaledDeltaDomain (rho w) (lInfPhi w) (kUpperLowerRadius w h H)`, and
   refutes the paper's literal `(1 - ρ^d)` remainder formula on `binWeights` (`h = H = 1, m = 0`).
2. **Repaired Corollary 3 (`lCount_liminf_ge_cUnder`)** and **counterexample to the
   unconditional claim (`corollary_3_literal_false`)**: proves the lower asymptotic bound whenever
   `bInf w < dUpperLower w h H m` (equivalently `0 < cUnder w h H m`), and refutes the
   unconditional claim on `natWeights` (`h = H = 1, m = 0`).
3. **Theorem 1 (`lCount_lower_upper_asymp`)**: proves existence of positive constants
   `C₁, C₂ > 0` bracketing `[z^n] L_m(z)` between `C₁ n^{-3/2} ρ^{-n}` and `C₂ n^{-3/2} ρ^{-n}`
   for every admissible weight `w` and every `m : ℕ`.

## Source correspondence

- Lemma 5, Corollary 3 (`arxiv_ver.tex:661-704`, Appendix
  `arxiv_ver.tex:890-934`), and Theorem 1 (`arxiv_ver.tex:257-266`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

private lemma dotD_div_dotC (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    dotD w h i / dotC w h i =
      (rho w) ^ w.d * (2 * bInf w - dBounded w h i) * dotC w h i := by
  have hden : 1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i) ≠ 0 :=
    (denomUpperLower_rho_pos w h i).ne'
  rw [dotD_def, dotC_def]
  field_simp [hden]

/-- Repaired Lemma 5 (`arxiv_ver.tex:661-688`, Appendix `arxiv_ver.tex:890-934`):
analytic continuation `kUpperLowerFun w h H m` admits the square-root Puiseux expansion
`cUpperLower w h H m + dUpperLower w h H m (1 - z/ρ)^{1/2} + O(|1 - z/ρ|)` on
`rescaledDeltaDomain (rho w) (lInfPhi w) (kUpperLowerRadius w h H)`. -/
theorem kUpperLowerFun_hasHalfExp (w : SizeWeights) [hw : IsAdmissible w] (h H m : ℕ) :
    HasHalfExp (rho w) (lInfPhi w) (kUpperLowerRadius w h H) (kUpperLowerFun w h H m)
      (cUpperLower w h H m) (dUpperLower w h H m) := by
  let R := kUpperLowerRadius w h H
  have hR1 : 1 < R := one_lt_kUpperLowerRadius w h H
  have hR_le_kb : R ≤ kBoundedRadius w h := kUpperLowerRadius_le_kBoundedRadius w h H
  have hR_le_inf : R ≤ lInfRadius w := kUpperLowerRadius_le_lInfRadius w h H
  have hR_le_one : rho w * R ≤ 1 := (rho_mul_kUpperLowerRadius_lt_one w h H).le
  have hρ := rho_pos w
  have hφ0 := (lInfPhi_pos w).le
  have hb := hw.succ_pos
  have hlInf : HasHalfExp (rho w) (lInfPhi w) R (lInfFun w) (aInf w) (bInf w) :=
    (lInfFun_hasHalfExp w).mono le_rfl hR_le_inf
  have hkb : ∀ i : ℕ, HasHalfExp (rho w) (lInfPhi w) R (kBoundedFun w h i)
      (cBounded w h i) (dBounded w h i) :=
    fun i ↦ (kBoundedFun_hasHalfExp w h i).mono le_rfl hR_le_kb
  have hinv_denom : ∀ i ∈ Finset.range H, HasHalfExp (rho w) (lInfPhi w) R
      (fun z : ℂ ↦ (denomUpperLower w h i z)⁻¹) (dotC w h i) (dotD w h i) := fun i hi ↦ by
    have hiH : i < H := Finset.mem_range.mp hi
    have hdiff_2lk : HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ 2 * lInfFun w z - kBoundedFun w h i z)
        (2 * aInf w - cBounded w h i) (2 * bInf w - dBounded w h i) := by
      have h2l := hlInf.const_mul 2
      have hsub := h2l.sub (hkb i)
      simpa only [Complex.ofReal_ofNat] using hsub
    have hf : HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ z ^ w.d * (2 * lInfFun w z - kBoundedFun w h i z))
        ((rho w) ^ w.d * (2 * aInf w - cBounded w h i))
        ((rho w) ^ w.d * (2 * bInf w - dBounded w h i)) := by
      have h1 := (hasHalfExp_pow hρ hR1 w.d).mul hρ hφ0 hdiff_2lk
      simpa only [zero_mul, add_zero] using h1
    have hne_pt : (rho w) ^ w.d * (2 * aInf w - cBounded w h i) ≠ 1 := by
      linarith [denomUpperLower_rho_pos w h i]
    have hne_dom : ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        (1 : ℂ) - z ^ w.d * (2 * lInfFun w z - kBoundedFun w h i z) ≠ 0 := fun z hz ↦ by
      simpa only [denomUpperLower_def] using denomUpperLower_ne_zero w h H hiH hz
    have hinv := hf.inv_sub hρ hφ0 1 hne_pt hne_dom
    have hfun : (fun z : ℂ ↦ (denomUpperLower w h i z)⁻¹) =
        fun z : ℂ ↦ ((1 : ℂ) - z ^ w.d * (2 * lInfFun w z - kBoundedFun w h i z))⁻¹ := by
      ext z; rw [denomUpperLower_def]
    have hc_eq : (1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i))⁻¹ = dotC w h i :=
      (dotC_def w h i).symm
    have hd_eq : (rho w) ^ w.d * (2 * bInf w - dBounded w h i) /
        (1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i)) ^ 2 = dotD w h i :=
      (dotD_def w h i).symm
    rw [hfun, ← hc_eq, ← hd_eq]
    exact hinv
  let tDenUL := 1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w
  have htDen_pos : 0 < tDenUL := denomTailUpperLower_rho_pos w
  have hinv_tail : HasHalfExp (rho w) (lInfPhi w) R
      (fun z : ℂ ↦ (denomTailUpperLower w z)⁻¹) tDenUL⁻¹
      (2 * (rho w) ^ w.d * bInf w / tDenUL ^ 2) := by
    have hf : HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z)
        ((rho w) ^ (w.b + w.c) + 2 * (rho w) ^ w.d * aInf w) (2 * (rho w) ^ w.d * bInf w) := by
      have h2l : HasHalfExp (rho w) (lInfPhi w) R (fun z : ℂ ↦ (2 : ℂ) * lInfFun w z)
          (2 * aInf w) (2 * bInf w) := by
        simpa only [Complex.ofReal_ofNat] using hlInf.const_mul 2
      have hmul := (hasHalfExp_pow hρ hR1 w.d).mul hρ hφ0 h2l
      have h1 := (hasHalfExp_pow hρ hR1 (w.b + w.c)).add hmul
      have hfun1 : (fun z : ℂ ↦ z ^ (w.b + w.c) + z ^ w.d * ((2 : ℂ) * lInfFun w z)) =
          fun z : ℂ ↦ z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z := by
        ext z; ring
      have ha1 : (rho w) ^ (w.b + w.c) + (rho w) ^ w.d * (2 * aInf w) =
          (rho w) ^ (w.b + w.c) + 2 * (rho w) ^ w.d * aInf w := by ring
      have hb1 : 0 + ((rho w) ^ w.d * (2 * bInf w) + 0 * (2 * aInf w)) =
          2 * (rho w) ^ w.d * bInf w := by ring
      rw [hfun1, ha1, hb1] at h1
      exact h1
    have hne_pt : (rho w) ^ (w.b + w.c) + 2 * (rho w) ^ w.d * aInf w ≠ 1 := by
      linarith [htDen_pos]
    have hne_dom : ∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        (1 : ℂ) - (z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z) ≠ 0 := fun z hz ↦ by
      have h0 := denomTailUpperLower_ne_zero w h H hz
      rw [denomTailUpperLower_def] at h0
      simpa only [sub_add_eq_sub_sub]
    have hinv := hf.inv_sub hρ hφ0 1 hne_pt hne_dom
    have hfun : (fun z : ℂ ↦ (denomTailUpperLower w z)⁻¹) =
        fun z : ℂ ↦ ((1 : ℂ) - (z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z))⁻¹ := by
      ext z; rw [denomTailUpperLower_def]; ring_nf
    have hc_eq : (1 - ((rho w) ^ (w.b + w.c) + 2 * (rho w) ^ w.d * aInf w)) = tDenUL := by
      dsimp only [tDenUL]; ring
    rw [hfun, ← hc_eq]
    exact hinv
  have h1b_pos : 0 < 1 - (rho w) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hρ.le (rho_lt_one w) (Nat.ne_of_gt hb))
  by_cases hm : H ≤ m
  · have hmul := (hasHalfExp_pow_div_one_sub hρ hR1 hb hR_le_one (w.a + w.b * m)).mul hρ hφ0
      hinv_tail
    have hfun : kUpperLowerFun w h H m =
        fun z : ℂ ↦ (z ^ (w.a + w.b * m) / (1 - z ^ w.b)) * (denomTailUpperLower w z)⁻¹ := by
      ext z
      simp only [kUpperLowerFun_def, hm, ↓reduceIte]
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    have hc_eq : (rho w) ^ (w.a + w.b * m) / (1 - (rho w) ^ w.b) * tDenUL⁻¹ =
        cUpperLower w h H m := by
      simp only [cUpperLower_def, hm, ↓reduceIte]
      dsimp only [tDenUL]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hd_eq : (rho w) ^ (w.a + w.b * m) / (1 - (rho w) ^ w.b) *
        (2 * (rho w) ^ w.d * bInf w / tDenUL ^ 2) + 0 * tDenUL⁻¹ = dUpperLower w h H m := by
      have hpow : (rho w) ^ (w.a + w.b * m + w.d) =
          (rho w) ^ (w.a + w.b * m) * (rho w) ^ w.d := pow_add _ _ _
      simp only [dUpperLower_def, hm, ↓reduceIte, zero_mul, add_zero, hpow]
      dsimp only [tDenUL]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun, ← hc_eq, ← hd_eq]
    exact hmul
  · have hterm : ∀ j ∈ Finset.Ico m H, HasHalfExp (rho w) (lInfPhi w) R
        (fun z : ℂ ↦ z ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, (denomUpperLower w h i z)⁻¹)
        ((rho w) ^ (w.b * j + w.c * (j - m)) * ∏ i ∈ Finset.Icc m j, dotC w h i)
        ((rho w) ^ (w.b * j + w.c * (j - m)) *
          ((∑ i ∈ Finset.Icc m j, dotD w h i / dotC w h i) *
            ∏ k ∈ Finset.Icc m j, dotC w h k)) := fun j hj ↦ by
      have hjH : j < H := (Finset.mem_Ico.mp hj).2
      have hprod := HasHalfExp.prod hρ hφ0 (Finset.Icc m j)
        (fun i hi ↦ hinv_denom i (Finset.mem_range.mpr ((Finset.mem_Icc.mp hi).2.trans_lt hjH)))
        (fun i _ ↦ (dotC_pos w h i).ne')
      have hmul := (hasHalfExp_pow hρ hR1 (w.b * j + w.c * (j - m))).mul hρ hφ0 hprod
      simpa only [zero_mul, add_zero] using hmul
    have hsum := HasHalfExp.sum (Finset.Ico m H) hterm
    have hfirst := (hasHalfExp_pow_div_one_sub hρ hR1 hb hR_le_one w.a).mul hρ hφ0 hsum
    have hprod_rem := HasHalfExp.prod hρ hφ0 (Finset.Ico m H)
      (fun i hi ↦ hinv_denom i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))
      (fun i _ ↦ (dotC_pos w h i).ne')
    have hrem_pref := (hasHalfExp_pow_div_one_sub hρ hR1 hb hR_le_one
      (w.a + w.b * H + w.c * (H - m))).mul hρ hφ0 hinv_tail
    have hrem := hrem_pref.mul hρ hφ0 hprod_rem
    have hadd := hfirst.add hrem
    have hfun : kUpperLowerFun w h H m = fun z : ℂ ↦
        (z ^ w.a / (1 - z ^ w.b)) *
          (∑ j ∈ Finset.Ico m H, z ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, (denomUpperLower w h i z)⁻¹) +
        ((z ^ (w.a + w.b * H + w.c * (H - m)) / (1 - z ^ w.b)) *
          (denomTailUpperLower w z)⁻¹) *
          ∏ i ∈ Finset.Ico m H, (denomUpperLower w h i z)⁻¹ := by
      ext z
      simp only [kUpperLowerFun_def, hm, ↓reduceIte]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have hc_eq : (rho w) ^ w.a / (1 - (rho w) ^ w.b) *
          (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, dotC w h i) +
        ((rho w) ^ (w.a + w.b * H + w.c * (H - m)) / (1 - (rho w) ^ w.b) * tDenUL⁻¹) *
          ∏ i ∈ Finset.Ico m H, dotC w h i = cUpperLower w h H m := by
      simp only [cUpperLower_def, hm, ↓reduceIte, remCUpperLower_def]
      dsimp only [tDenUL]
      have h1b_ne : 1 - (rho w) ^ w.b ≠ 0 := h1b_pos.ne'
      have ht_ne : 1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w ≠ 0 := htDen_pos.ne'
      field_simp [h1b_ne, ht_ne]
    have hd_rem : ((rho w) ^ (w.a + w.b * H + w.c * (H - m)) / (1 - (rho w) ^ w.b) * tDenUL⁻¹) *
          ((∑ i ∈ Finset.Ico m H, dotD w h i / dotC w h i) *
            ∏ i ∈ Finset.Ico m H, dotC w h i) +
        ((rho w) ^ (w.a + w.b * H + w.c * (H - m)) / (1 - (rho w) ^ w.b) *
          (2 * (rho w) ^ w.d * bInf w / tDenUL ^ 2) + 0 * tDenUL⁻¹) *
          ∏ i ∈ Finset.Ico m H, dotC w h i = remDUpperLower w h H m := by
      have hsum_td : ∑ i ∈ Finset.Ico m H, dotD w h i / dotC w h i =
          (rho w) ^ w.d * ∑ i ∈ Finset.Ico m H, (2 * bInf w - dBounded w h i) * dotC w h i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotD_div_dotC w h i]; ring
      have hpow : (rho w) ^ (w.a + w.b * H + w.c * (H - m) + w.d) =
          (rho w) ^ (w.a + w.b * H + w.c * (H - m)) * (rho w) ^ w.d := pow_add _ _ _
      rw [hsum_td, remDUpperLower_def, hpow]
      dsimp only [tDenUL]
      have h1b_ne : 1 - (rho w) ^ w.b ≠ 0 := h1b_pos.ne'
      have ht_ne : 1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w ≠ 0 := htDen_pos.ne'
      field_simp [h1b_ne, ht_ne]
      ring
    have hd_eq : ((rho w) ^ w.a / (1 - (rho w) ^ w.b) *
          (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ((∑ i ∈ Finset.Icc m j, dotD w h i / dotC w h i) *
              ∏ k ∈ Finset.Icc m j, dotC w h k)) +
          0 * ∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
            ∏ i ∈ Finset.Icc m j, dotC w h i) +
        (((rho w) ^ (w.a + w.b * H + w.c * (H - m)) / (1 - (rho w) ^ w.b) * tDenUL⁻¹) *
          ((∑ i ∈ Finset.Ico m H, dotD w h i / dotC w h i) *
            ∏ i ∈ Finset.Ico m H, dotC w h i) +
          ((rho w) ^ (w.a + w.b * H + w.c * (H - m)) / (1 - (rho w) ^ w.b) *
            (2 * (rho w) ^ w.d * bInf w / tDenUL ^ 2) + 0 * tDenUL⁻¹) *
            ∏ i ∈ Finset.Ico m H, dotC w h i) = dUpperLower w h H m := by
      rw [hd_rem]
      simp only [dUpperLower_def, hm, ↓reduceIte, zero_mul, add_zero]
    rw [hfun, ← hc_eq, ← hd_eq]
    exact hadd

theorem cUpperLower_pos (w : SizeWeights) [hw : IsAdmissible w] (h H m : ℕ) :
    0 < cUpperLower w h H m := by
  have hρ := rho_pos w
  have h1b : 0 < 1 - (rho w) ^ w.b :=
    sub_pos.mpr (pow_lt_one₀ hρ.le (rho_lt_one w) (Nat.ne_of_gt hw.succ_pos))
  have ht := denomTailUpperLower_rho_pos w
  by_cases hm : H ≤ m
  · simp only [cUpperLower_def, hm, ↓reduceIte]; positivity
  · simp only [cUpperLower_def, hm, ↓reduceIte, remCUpperLower_def]
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
        ∏ i ∈ Finset.Icc m j, dotC w h i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hρ.le _)
        (Finset.prod_nonneg fun i _ ↦ (dotC_pos w h i).le)
    have hprod : 0 < ∏ i ∈ Finset.Ico m H, dotC w h i :=
      Finset.prod_pos fun i _ ↦ dotC_pos w h i
    have hfirst : 0 ≤ (rho w) ^ w.a / (1 - (rho w) ^ w.b) *
        ∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, dotC w h i :=
      mul_nonneg (div_nonneg (pow_nonneg hρ.le _) h1b.le) hsum
    have hrem : 0 < (rho w) ^ (w.a + w.b * H + w.c * (H - m)) /
        ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
        ∏ i ∈ Finset.Ico m H, dotC w h i := by positivity
    linarith

/-! ### Counterexample for Literal Lemma 5 on `binWeights` -/

/-- Literal remainder constant in `arxiv_ver.tex:682` with the erroneous `(1 - ρ^d)` factor. -/
noncomputable def remCUpperLowerLit (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  (rho w) ^ (w.a + w.b * H + w.c * (H - m)) /
      ((1 - (rho w) ^ w.d) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
    ∏ i ∈ Finset.Ico m H, dotC w h i

/-- Literal constant term `c_m^{(h,H)}` in Lemma 5 (`arxiv_ver.tex:668-683`) for
`m < H`. -/
noncomputable def cUpperLowerLit (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
      (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
        ∏ i ∈ Finset.Icc m j, dotC w h i) +
    remCUpperLowerLit w h H m

/-- Counterexample refuting the literal Lemma 5 formula (`arxiv_ver.tex:661-688`)
on `binWeights` (`h = H = 1, m = 0`): the erroneous `(1 - ρ^d)` denominator makes the literal
constant term strictly smaller than the true value of `K_0^{(1,1)}(ρ)` (`b = 1 < d = 2`), so no
analytic continuation on a rescaled `Δ`-domain agreeing with `K_0^{(1,1)}(z)` on `ball 0 ρ` can
realize `cUpperLowerLit binWeights 1 1 0`. -/
theorem lemma_5_literal_false :
    cUpperLowerLit binWeights 1 1 0 < cUpperLower binWeights 1 1 0 ∧
      ∀ (f : ℂ → ℂ),
        Set.EqOn f (fun z : ℂ ↦ (kUpperLowerSeries binWeights 1 1 0).evalAt z)
          (Metric.ball 0 (rho binWeights)) →
        ∀ (φ R d' : ℝ), 0 ≤ φ → φ < Real.pi / 2 → 1 < R →
          ¬ HasHalfExp (rho binWeights) φ R f (cUpperLowerLit binWeights 1 1 0) d' := by
  have hρ := rho_pos binWeights
  have hρ1 := rho_lt_one binWeights
  have hρ2_lt : (rho binWeights) ^ 2 < rho binWeights := by nlinarith
  have h1b_pos : 0 < 1 - (rho binWeights) ^ binWeights.b := by simp; linarith
  have h1d_gt : 1 - (rho binWeights) ^ binWeights.b < 1 - (rho binWeights) ^ binWeights.d := by
    simp; linarith
  have ht := denomTailUpperLower_rho_pos binWeights
  have hprod_pos : 0 < ∏ i ∈ Finset.Ico 0 1, dotC binWeights 1 i :=
    Finset.prod_pos fun i _ ↦ dotC_pos binWeights 1 i
  have hnum_pos : 0 < (rho binWeights) ^
      (binWeights.a + binWeights.b * 1 + binWeights.c * (1 - 0)) := by positivity
  have hrem_lt : remCUpperLowerLit binWeights 1 1 0 < remCUpperLower binWeights 1 1 0 := by
    rw [remCUpperLowerLit, remCUpperLower_def]
    refine mul_lt_mul_of_pos_right ?_ hprod_pos
    refine div_lt_div_of_pos_left hnum_pos (mul_pos h1b_pos ht) ?_
    exact mul_lt_mul_of_pos_right h1d_gt ht
  have hc_lt : cUpperLowerLit binWeights 1 1 0 < cUpperLower binWeights 1 1 0 := by
    have hnot : ¬ (1 : ℕ) ≤ 0 := by omega
    simp only [cUpperLowerLit, cUpperLower_def, hnot, ↓reduceIte]
    linarith
  refine ⟨hc_lt, fun f hf_ball φ R d' hφ0 hφπ hR1 hf ↦ ?_⟩
  have hconst := (kUpperLowerFun_hasHalfExp binWeights 1 1 0).const_eq_of_eqOn_ball hρ
    (lInfPhi_pos binWeights).le (lInfPhi_lt_pi_div_two binWeights)
    (one_lt_kUpperLowerRadius binWeights 1 1).le hφ0 hφπ hR1.le hf
    ((kUpperLowerFun_eqOn_ball binWeights 1 1 0).trans hf_ball.symm)
  linarith

/-! ### Repaired Corollary 3 and Counterexample to the Unconditional Claim -/

/-- Asymptotic lower-bound constant `\underline{C} = (b_∞ - d_m^{(h,H)}) / Γ(-1/2)` in
Corollary 3 (`arxiv_ver.tex:700-701`). -/
noncomputable def cUnder (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  (bInf w - dUpperLower w h H m) / Real.Gamma (-(1 / 2 : ℝ))

theorem cUnder_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    cUnder w h H m = (bInf w - dUpperLower w h H m) / Real.Gamma (-(1 / 2 : ℝ)) := by rfl

theorem cUnder_eq (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    cUnder w h H m = (dUpperLower w h H m - bInf w) / (2 * √Real.pi) := by
  rw [cUnder_def, gamma_neg_one_half]; ring

theorem cUnder_pos_iff (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    0 < cUnder w h H m ↔ bInf w < dUpperLower w h H m := by
  rw [cUnder_eq]
  have hden : 0 < 2 * √Real.pi := by positivity
  constructor
  · intro hc
    have h1 := mul_pos hc hden
    rw [div_mul_cancel₀ _ hden.ne'] at h1
    linarith
  · intro hlt
    exact div_pos (sub_pos.mpr hlt) hden

private lemma lCount_div_ref_isBoundedUnder_le (w : SizeWeights) [IsAdmissible w]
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
  have hinf_bd : (lInfCount w n : ℝ) ≤ 2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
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

/-- Repaired Corollary 3 (`arxiv_ver.tex:695-704`): whenever
`bInf w < dUpperLower w h H m` (equivalently `0 < cUnder w h H m`),
`1 ≤ liminf_{n → ∞} [z^n] L_m(z) / (cUnder n^{-3/2} ρ^{-n})`. -/
theorem lCount_liminf_ge_cUnder (w : SizeWeights) [IsAdmissible w] {h H m : ℕ}
    (hpos : bInf w < dUpperLower w h H m) :
    1 ≤ atTop.liminf
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
  have hc_pos : 0 < cUnder w h H m := (cUnder_pos_iff w h H m).mpr hpos
  let R := kUpperLowerRadius w h H
  let f : ℂ → ℂ := fun z ↦ lInfFun w z - kUpperLowerFun w h H m z
  let S : PowerSeries ℝ := lInfSeries w - kUpperLowerSeries w h H m
  have hf_exp : HasHalfExp (rho w) (lInfPhi w) R f (aInf w - cUpperLower w h H m)
      (bInf w - dUpperLower w h H m) :=
    ((lInfFun_hasHalfExp w).mono le_rfl (kUpperLowerRadius_le_lInfRadius w h H)).sub
      (kUpperLowerFun_hasHalfExp w h H m)
  have hne : bInf w - dUpperLower w h H m ≠ 0 := sub_ne_zero.mpr hpos.ne
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ ↦ ((coeff (R := ℝ) n S : ℝ) : ℂ) * z ^ n) (f z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (rho_pos w)] with z hz
    have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsum := ((lInfSeries_onOpenDisc_rho w).sub
      (kUpperLowerSeries_onOpenDisc_rho w h H m)).hasSum_evalAt hz_norm
    have hfeq : f z = S.evalAt z := by
      dsimp only [f, S]
      rw [onOpenDisc_evalAt_sub (lInfSeries_onOpenDisc_rho w)
        (kUpperLowerSeries_onOpenDisc_rho w h H m) hz_norm,
        lInfFun_eqOn_ball w hz, kUpperLowerFun_eqOn_ball w h H m hz]
    rw [hfeq]
    simpa only [Complex.real_smul] using hsum
  have heqv := hf_exp.isEquivalent_coeff (lInfPhi_pos w) (lInfPhi_lt_pi_div_two w)
    (one_lt_kUpperLowerRadius w h H) (rho_pos w) hne hc
  have heqv' : (fun n : ℕ ↦ coeff n S) ~[atTop]
      (fun n : ℕ ↦ cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) := by
    refine heqv.congr_right (Eventually.of_forall fun n ↦ ?_)
    rw [cUnder_eq]; ring
  have hnz : ∀ᶠ n : ℕ in atTop,
      cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero hc_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos (rho_pos w) _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ coeff n S / (cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heqv'
  have hle : (fun n : ℕ ↦ coeff n S /
        (cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ (lCount w m n : ℝ) /
        (cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < cUnder w h H m * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hadd : coeff n (lSeries w m) + coeff n (kSeries w m) = coeff n (lInfSeries w) := by
      rw [← map_add, lSeries_add_kSeries]
    dsimp only [S]
    rw [map_sub, ← hadd, coeff_lSeries]
    linarith [coeff_kSeries_le_kUpperLowerSeries w h H m n]
  have hcob := (lCount_div_ref_isBoundedUnder_le w m hc_pos).isCoboundedUnder_ge
  exact hratio.liminf_eq.symm.trans_le
    (Filter.liminf_le_liminf hle hratio.isBoundedUnder_ge hcob)

/-- Counterexample refuting the unconditional Corollary 3
(`arxiv_ver.tex:695-704`) on `natWeights` (`h = H = 1, m = 0`): `d_0^{(1,1)} < b_∞`, so
`cUnder natWeights 1 1 0 < 0` and the ratio `liminf` is nonpositive (`≤ 0 < 1`). -/
theorem corollary_3_literal_false :
    dUpperLower natWeights 1 1 0 < bInf natWeights ∧ cUnder natWeights 1 1 0 < 0 ∧
      atTop.liminf (fun n : ℕ ↦ (lCount natWeights 0 n : ℝ) /
        (cUnder natWeights 1 1 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho natWeights) ^ n)⁻¹)) ≤ 0 := by
  let ρ : ℝ := rho natWeights
  have hρ0 : 0 < ρ := rho_pos natWeights
  have hρ1 : ρ < 1 := rho_lt_one natWeights
  have hcp_lo : 0 < charPoly natWeights (1 / 4 : ℝ) := by
    rw [charPoly_def]; norm_num
  have hcp_hi : charPoly natWeights (1 / 3 : ℝ) < 0 := by
    rw [charPoly_def]; norm_num
  have hlo : (1 / 4 : ℝ) < ρ := by
    rcases lt_trichotomy (1 / 4 : ℝ) ρ with h | h | h
    · exact h
    · exfalso; have h0 := charPoly_rho natWeights; change charPoly natWeights ρ = 0 at h0
      rw [← h] at h0; linarith
    · exfalso; exact (charPoly_neg_of_rho_lt h (by norm_num)).not_gt hcp_lo
  have hhi : ρ < (1 / 3 : ℝ) := by
    rcases lt_trichotomy ρ (1 / 3 : ℝ) with h | h | h
    · exact h
    · exfalso; have h0 := charPoly_rho natWeights; change charPoly natWeights ρ = 0 at h0
      rw [h] at h0; linarith
    · exfalso; exact not_lt_of_gt (charPoly_pos_of_lt_rho (by norm_num) h) hcp_hi
  have hcp : (1 - ρ) ^ 3 = 4 * ρ ^ 2 := by
    have h0 := charPoly_rho natWeights
    simp only [charPoly_def, natWeights_a, natWeights_b, natWeights_c, natWeights_d] at h0
    change (1 - ρ ^ 1) * (1 - ρ ^ 1) ^ 2 - 4 * ρ ^ (1 + 1) = 0 at h0
    rw [pow_one] at h0
    linear_combination h0
  have ha : 2 * ρ * aInf natWeights = 1 - ρ := by
    have h0 := two_mul_rho_d_aInf natWeights
    simp only [natWeights_c, natWeights_d, pow_one] at h0
    exact h0
  let c0 := cBounded natWeights 1 0
  let d0 := dBounded natWeights 1 0
  have hc0_pos : 0 < c0 := cBounded_pos natWeights 1 0
  have hc0_lt : c0 < aInf natWeights := cBounded_lt_aInf natWeights 1 0
  have hd0_gt : bInf natWeights < d0 := bInf_lt_dBounded natWeights 1 0
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1c0_pos : 0 < 1 + c0 := by linarith
  have hden1 : 1 - ρ * (2 * aInf natWeights - c0) = ρ * (1 + c0) := by
    calc 1 - ρ * (2 * aInf natWeights - c0) = 1 - (2 * ρ * aInf natWeights) + ρ * c0 := by ring
      _ = 1 - (1 - ρ) + ρ * c0 := by rw [ha]
      _ = ρ * (1 + c0) := by ring
  have hden2 : 1 - ρ ^ (natWeights.b + natWeights.c) - 2 * ρ ^ natWeights.d * aInf natWeights =
      ρ * (1 - ρ) := by
    simp only [natWeights_b, natWeights_c, natWeights_d, pow_one]
    calc 1 - ρ ^ 2 - 2 * ρ * aInf natWeights = 1 - ρ ^ 2 - (1 - ρ) := by rw [ha]
      _ = ρ * (1 - ρ) := by ring
  have hd_eq : dUpperLower natWeights 1 1 0 =
      bInf natWeights / (2 * ρ * (1 + c0)) +
        (2 * bInf natWeights - d0) / ((1 - ρ) ^ 2 * (1 + c0) ^ 2) := by
    have hnot : ¬ (1 : ℕ) ≤ 0 := by omega
    have hico : Finset.Ico 0 1 = {0} := by ext j; simp
    have hicc : Finset.Icc 0 0 = {0} := by ext j; simp
    simp only [dUpperLower_def, remDUpperLower_def, hnot, ↓reduceIte,
      hico, hicc, Finset.sum_singleton, Finset.prod_singleton, natWeights_a, natWeights_b,
      natWeights_c, natWeights_d]
    rw [dotD_div_dotC, dotC_def]
    simp only [natWeights_d]
    change (ρ ^ 1 / (1 - ρ ^ 1)) * (ρ ^ (1 * 0 + 1 * (0 - 0)) *
        ((ρ ^ 1 * (2 * bInf natWeights - d0) *
          (1 - ρ ^ 1 * (2 * aInf natWeights - c0))⁻¹) *
          (1 - ρ ^ 1 * (2 * aInf natWeights - c0))⁻¹)) +
      ρ ^ (1 + 1 * 1 + 1 * (1 - 0) + 1) /
        ((1 - ρ ^ 1) * (1 - ρ ^ (1 + 1) - 2 * ρ ^ 1 * aInf natWeights)) *
        (1 - ρ ^ 1 * (2 * aInf natWeights - c0))⁻¹ *
        (2 * bInf natWeights / (1 - ρ ^ (1 + 1) - 2 * ρ ^ 1 * aInf natWeights) +
          (2 * bInf natWeights - d0) * (1 - ρ ^ 1 * (2 * aInf natWeights - c0))⁻¹) =
      bInf natWeights / (2 * ρ * (1 + c0)) +
        (2 * bInf natWeights - d0) / ((1 - ρ) ^ 2 * (1 + c0) ^ 2)
    have hden2' : 1 - ρ ^ (1 + 1) - 2 * ρ * aInf natWeights = ρ * (1 - ρ) := by
      simpa using hden2
    rw [pow_one, hden1, hden2']
    field_simp [hρ0.ne', h1ρ_pos.ne', h1c0_pos.ne']
    linear_combination -ρ ^ 2 * bInf natWeights * (1 + c0) * hcp
  have h1 : 2 * ρ * (1 + c0) < 4 / 3 := by
    have hc0_sum : 2 * ρ * (1 + c0) < 2 * ρ * (1 + aInf natWeights) := by nlinarith
    have hsum_eq : 2 * ρ * (1 + aInf natWeights) = 1 + ρ := by
      calc 2 * ρ * (1 + aInf natWeights) = 2 * ρ + 2 * ρ * aInf natWeights := by ring
        _ = 2 * ρ + (1 - ρ) := by rw [ha]
        _ = 1 + ρ := by ring
    linarith
  have h2 : (1 - ρ) * (1 + c0) < 2 := by
    have hmul : (1 - ρ) * (1 + c0) < (1 - ρ) * (1 + aInf natWeights) :=
      mul_lt_mul_of_pos_left (by linarith) h1ρ_pos
    have h2ρ_prod : 2 * ρ * ((1 - ρ) * (1 + aInf natWeights)) = 1 - ρ ^ 2 := by
      calc 2 * ρ * ((1 - ρ) * (1 + aInf natWeights))
          = (1 - ρ) * (2 * ρ + 2 * ρ * aInf natWeights) := by ring
        _ = (1 - ρ) * (2 * ρ + (1 - ρ)) := by rw [ha]
        _ = 1 - ρ ^ 2 := by ring
    have hlt1 : 1 - ρ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hρ0]
    have hlt_4 : 2 * ρ * ((1 - ρ) * (1 + c0)) < 1 := by
      have h1' : 2 * ρ * ((1 - ρ) * (1 + c0)) < 2 * ρ * ((1 - ρ) * (1 + aInf natWeights)) :=
        mul_lt_mul_of_pos_left hmul (by positivity)
      linarith
    nlinarith
  have hb_neg : bInf natWeights < 0 := bInf_neg natWeights
  have h2bd_neg : 2 * bInf natWeights - d0 < bInf natWeights := by linarith
  have ht1 : bInf natWeights / (2 * ρ * (1 + c0)) < (3 / 4 : ℝ) * bInf natWeights := by
    have hpos1 : 0 < 2 * ρ * (1 + c0) := by positivity
    rw [div_lt_iff₀ hpos1]
    nlinarith
  have ht2 : (2 * bInf natWeights - d0) / ((1 - ρ) ^ 2 * (1 + c0) ^ 2) <
      (1 / 4 : ℝ) * bInf natWeights := by
    have hsq_pos : 0 < (1 - ρ) ^ 2 * (1 + c0) ^ 2 := by positivity
    have hsq_lt : (1 - ρ) ^ 2 * (1 + c0) ^ 2 < 4 := by
      have h0 : 0 < (1 - ρ) * (1 + c0) := mul_pos h1ρ_pos h1c0_pos
      nlinarith
    rw [div_lt_iff₀ hsq_pos]
    nlinarith
  have hd_lt_b : dUpperLower natWeights 1 1 0 < bInf natWeights := by rw [hd_eq]; linarith
  have hc_neg : cUnder natWeights 1 1 0 < 0 := by
    rw [cUnder_eq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hd_lt_b) (by positivity)
  refine ⟨hd_lt_b, hc_neg, ?_⟩
  let u : ℕ → ℝ := fun n ↦ (lCount natWeights 0 n : ℝ) /
    (cUnder natWeights 1 1 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹)
  have hu_le : ∀ᶠ n : ℕ in atTop, u n ≤ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden_neg : cUnder natWeights 1 1 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹ < 0 := by
      have h1 : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹ :=
        mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) (inv_pos.mpr (pow_pos hρ0 _))
      rw [mul_assoc]
      exact mul_neg_of_neg_of_pos hc_neg h1
    exact div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hden_neg.le
  let c₀ : ℝ := -bInf natWeights / (2 * √Real.pi)
  have hc₀_pos : 0 < c₀ := div_pos (neg_pos.mpr hb_neg) (by positivity)
  have hnz : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ mul_ne_zero
      (mul_ne_zero hc₀_pos.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne')
      (inv_pos.mpr (pow_pos hρ0 _)).ne'
  have hratio : Tendsto
      (fun n : ℕ ↦ (lInfCount natWeights n : ℝ) /
        (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp (lInfCount_asymp natWeights)
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u := by
    have h_ev : ∀ᶠ n : ℕ in atTop, 2 * c₀ / cUnder natWeights 1 1 0 ≤ u n := by
      filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        eventually_ge_atTop 1] with n hn2 hn1
      have hden_pos : 0 < c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹ :=
        mul_pos (mul_pos hc₀_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _))
          (inv_pos.mpr (pow_pos hρ0 _))
      have hle_inf : (lCount natWeights 0 n : ℝ) ≤ (lInfCount natWeights n : ℝ) := by
        simpa [coeff_lSeries, coeff_lInfSeries] using coeff_lSeries_le_lInf natWeights 0 n
      have hinf_bd : (lInfCount natWeights n : ℝ) ≤
          2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := (div_le_iff₀ hden_pos).mp hn2.le
      have hcden_neg : cUnder natWeights 1 1 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹ < 0 := by
        have h1 : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹ :=
          mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _) (inv_pos.mpr (pow_pos hρ0 _))
        rw [mul_assoc]
        exact mul_neg_of_neg_of_pos hc_neg h1
      refine (le_div_iff_of_neg hcden_neg).mpr ?_
      calc (lCount natWeights 0 n : ℝ) ≤
            2 * (c₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := hle_inf.trans hinf_bd
        _ = 2 * c₀ / cUnder natWeights 1 1 0 *
              (cUnder natWeights 1 1 0 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (ρ ^ n)⁻¹) := by
            field_simp [hc_neg.ne]
    exact ⟨_, h_ev⟩
  refine Filter.liminf_le_of_le hbdd_ge fun b hb ↦ ?_
  obtain ⟨n, hbn, hn0⟩ := (hb.and hu_le).exists
  exact hbn.trans hn0

/-! ### Main Theorem (Theorem 1) -/

private lemma tendsto_dUpperLower_diag (w : SizeWeights) [hw : IsAdmissible w] :
    Tendsto (fun M : ℕ ↦ dUpperLower w 1 M M) atTop (𝓝 0) := by
  let c₀ : ℝ := 2 * bInf w * (rho w) ^ (w.a + w.d) /
    ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) ^ 2)
  have hfun : (fun M : ℕ ↦ dUpperLower w 1 M M) = fun M : ℕ ↦ c₀ * ((rho w) ^ w.b) ^ M := by
    ext M
    simp only [dUpperLower_def, le_refl, ↓reduceIte, c₀]
    rw [show w.a + w.b * M + w.d = (w.a + w.d) + w.b * M by ring, pow_add, pow_mul]
    ring
  rw [hfun]
  have hr : (rho w) ^ w.b < 1 :=
    pow_lt_one₀ (rho_pos w).le (rho_lt_one w) (Nat.ne_of_gt hw.succ_pos)
  have hr0 : 0 ≤ (rho w) ^ w.b := pow_nonneg (rho_pos w).le w.b
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul c₀

/-- Theorem 1 (`arxiv_ver.tex:257-266`): for every admissible weight `w` and every
`m : ℕ`, there exist positive constants `C₁, C₂ > 0` such that
`1 ≤ liminf_{n → ∞} [z^n] L_m(z) / (C₁ n^{-3/2} ρ^{-n})` and
`limsup_{n → ∞} [z^n] L_m(z) / (C₂ n^{-3/2} ρ^{-n}) ≤ 1`. -/
theorem lCount_lower_upper_asymp (w : SizeWeights) [IsAdmissible w] (m : ℕ) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      1 ≤ atTop.liminf
          (fun n : ℕ ↦ (lCount w m n : ℝ) /
            (C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ∧
        atTop.limsup
          (fun n : ℕ ↦ (lCount w m n : ℝ) /
            (C₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)) ≤ 1 := by
  have hb_neg : bInf w < 0 := bInf_neg w
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_dUpperLower_diag w)
    ((-bInf w) / 2) (by linarith)
  let N : ℕ := max m M₀
  have hMN : m ≤ N := le_max_left m M₀
  have hN_dist := hM₀ N (le_max_right m M₀)
  have hb_lt_dN : bInf w < dUpperLower w 1 N N := by
    rw [Real.dist_eq, sub_zero, abs_lt] at hN_dist
    linarith [hN_dist.1]
  have hcN_pos : 0 < cUnder w 1 N N := (cUnder_pos_iff w 1 N N).mpr hb_lt_dN
  let k : ℕ := w.c * (N - m)
  let C₁ : ℝ := cUnder w 1 N N * (rho w) ^ k
  have hC₁_pos : 0 < C₁ := mul_pos hcN_pos (pow_pos (rho_pos w) k)
  let C₂ : ℝ := cUpper w 1 m
  have hC₂_pos : 0 < C₂ := cUpper_pos w 1 m
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, ?_, lCount_limsup_le_cUpper w 1 m⟩
  let u : ℕ → ℝ := fun n ↦ (lCount w N n : ℝ) /
    (cUnder w 1 N N * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)
  let v : ℕ → ℝ := fun n ↦ (lCount w m n : ℝ) /
    (C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹)
  have hu_ge1 : 1 ≤ atTop.liminf u := lCount_liminf_ge_cUnder w hb_lt_dN
  have hu_bdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hden_pos : 0 < cUnder w 1 N N * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
        mul_pos (mul_pos hcN_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))
          (inv_pos.mpr (pow_pos (rho_pos w) _))
      exact div_nonneg (Nat.cast_nonneg _) hden_pos.le⟩
  have hv_cob : IsCoboundedUnder (· ≥ ·) atTop v :=
    (lCount_div_ref_isBoundedUnder_le w m hC₁_pos).isCoboundedUnder_ge
  by_contra hlt
  rw [not_le] at hlt
  let a : ℝ := (atTop.liminf v + 1) / 2
  have ha : a < 1 := by dsimp only [a]; linarith
  have hau : ∀ᶠ n : ℕ in atTop, a < u n :=
    Filter.eventually_lt_of_lt_liminf (ha.trans_le hu_ge1) hu_bdd_ge
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hau
  have hav : ∀ᶠ n : ℕ in atTop, a ≤ v n := by
    refine eventually_atTop.mpr ⟨M₁ + k + 1, fun n hn ↦ ?_⟩
    have hn_ge1 : 1 ≤ n - k := by omega
    have hau_nk : a < u (n - k) := hM₁ (n - k) (by omega)
    have hcoeff : (lCount w N (n - k) : ℝ) ≤ (lCount w m n : ℝ) := by
      have hsh := coeff_lSeries_add_le_shift w m (N - m) (n - k)
      have hm_eq : m + (N - m) = N := Nat.add_sub_cancel' hMN
      have hn_eq : n - k + w.c * (N - m) = n := by dsimp only [k]; omega
      rw [hm_eq, hn_eq, coeff_lSeries, coeff_lSeries] at hsh
      exact hsh
    have hden_le : C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ ≤
        cUnder w 1 N N * ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (n - k))⁻¹ := by
      have hpow_n : ((rho w) ^ n)⁻¹ = ((rho w) ^ k)⁻¹ * ((rho w) ^ (n - k))⁻¹ := by
        have hadd : k + (n - k) = n := by omega
        conv_lhs => rw [← hadd, pow_add, mul_inv]
      have hrpow_le : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn_ge1) (by exact_mod_cast Nat.sub_le n k)
          (by norm_num)
      have hc_eq : C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ =
          cUnder w 1 N N * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (n - k))⁻¹ := by
        dsimp only [C₁]; rw [hpow_n]; field_simp [(pow_pos (rho_pos w) k).ne']
      rw [hc_eq]
      have hinv_nn : 0 ≤ ((rho w) ^ (n - k))⁻¹ := inv_nonneg.mpr (pow_nonneg (rho_pos w).le _)
      gcongr
    have hden1_pos : 0 < C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹ :=
      mul_pos (mul_pos hC₁_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 1 ≤ n)) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    have hden2_pos : 0 < cUnder w 1 N N * ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
        ((rho w) ^ (n - k))⁻¹ :=
      mul_pos (mul_pos hcN_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn_ge1) _))
        (inv_pos.mpr (pow_pos (rho_pos w) _))
    have huv : u (n - k) ≤ v n := by
      dsimp only [u, v]
      calc (lCount w N (n - k) : ℝ) /
            (cUnder w 1 N N * ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (n - k))⁻¹)
          ≤ (lCount w m n : ℝ) /
              (cUnder w 1 N N * ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ (n - k))⁻¹) :=
            div_le_div_of_nonneg_right hcoeff hden2_pos.le
        _ ≤ (lCount w m n : ℝ) / (C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((rho w) ^ n)⁻¹) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden1_pos hden_le
    exact hau_nk.le.trans huv
  have hale := Filter.le_liminf_of_le hv_cob hav
  dsimp only [a] at hale
  linarith

end Papers.arxiv_1509_06139

