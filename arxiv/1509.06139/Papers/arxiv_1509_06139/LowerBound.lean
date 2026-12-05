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

public import Papers.arxiv_1509_06139.UpperBound

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Lower Bound Series `K_m^{(h,H)}(z)`, Radius of Convergence, and Continuation

This module formalizes the power-series and analytic-continuation foundations of Section 4
of Gittenberger and Gołębiewski (`arXiv:1509.06139v1`):

1. **Tail shift and open-disc convergence**: `kUpperLowerSeries_succ_eq`,
   `kUpperLowerSeries_tail_eq`, `rho_le_radius_kUpperLowerSeries`, and
   `kUpperLowerSeries_onOpenDisc_rho`.
2. **Repaired analytic continuation `kUpperLowerFun`**: defines the denominator functions
   `denomUpperLower` and `denomTailUpperLower`, the Puiseux coefficients `dotC`, `dotD`,
   `remCUpperLower`, `remDUpperLower`, `cUpperLower`, and `dUpperLower` (replacing the erroneous
   `(1 - z^d)` remainder factor in Equation (14) and Lemma 5 with `(1 - z^b)` and
   handling `H ≤ m`), establishes the shrunk `Δ`-domain `kUpperLowerRadius`, and proves ball
   agreement `kUpperLowerFun_eqOn_ball`.

## Source correspondence

- Equations (13)–(14) (`arxiv_ver.tex:628-659`) and the denominator-positivity bounds
  used in the Appendix proof of Lemma 5 (`arxiv_ver.tex:890-934`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

/-! ### Tail Shift and Radius of Convergence of `K_m^{(h,H)}` -/

/-- For `H ≤ m`, `K_{m+1}^{(h,H)}(z) = z^{w.b} K_m^{(h,H)}(z)`. -/
theorem kUpperLowerSeries_succ_eq (w : SizeWeights) [hw : IsAdmissible w] (h : ℕ)
    {H m : ℕ} (hm : H ≤ m) :
    kUpperLowerSeries w h H (m + 1) = (X : PowerSeries ℝ) ^ w.b * kUpperLowerSeries w h H m := by
  refine tailSeries_succ_eq_of_ge w (kUpperLowerSeries w h H)
    (fun k ↦ lInfSeries w + lUpperLowerSeries w h H k) H ?_ ?_ ?_ m hm
  · intro k hk
    rw [lUpperLowerSeries_eq_of_le w hk, lUpperLowerSeries_eq_of_le w (le_refl H)]
  · rw [lUpperLowerSeries_eq_of_le w (le_refl H), coeff_X_pow_mul']
    split_ifs with hd
    · have ha : 0 < w.a := by have := hw.add_pos; omega
      have h1 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha
      simp only [Nat.zero_sub, map_add, h1, add_zero]
    · rfl
  · intro k
    have hk := kUpperLowerSeries_eq w h H k
    linear_combination hk

/-- Closed-form polynomial-series equation for `K_m^{(h,H)}` when `H ≤ m`. -/
theorem kUpperLowerSeries_tail_eq (w : SizeWeights) [IsAdmissible w] (h : ℕ) {H m : ℕ}
    (hm : H ≤ m) :
    (1 - (X : PowerSeries ℝ) ^ w.b) *
        (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) - 2 * (X : PowerSeries ℝ) ^ w.d * lInfSeries w) *
        kUpperLowerSeries w h H m =
      (X : PowerSeries ℝ) ^ (w.a + w.b * m) := by
  have hk := kUpperLowerSeries_eq w h H m
  rw [kUpperLowerSeries_succ_eq w h hm, lUpperLowerSeries_eq_of_le w hm] at hk
  have h1 : (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
        2 * (X : PowerSeries ℝ) ^ w.d * lInfSeries w) *
      kUpperLowerSeries w h H m = varTailSeries w m := by
    rw [pow_add]
    linear_combination hk
  calc (1 - (X : PowerSeries ℝ) ^ w.b) *
        (1 - (X : PowerSeries ℝ) ^ (w.b + w.c) - 2 * (X : PowerSeries ℝ) ^ w.d * lInfSeries w) *
        kUpperLowerSeries w h H m
      = (1 - (X : PowerSeries ℝ) ^ w.b) *
          ((1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
              2 * (X : PowerSeries ℝ) ^ w.d * lInfSeries w) *
            kUpperLowerSeries w h H m) := by ring
    _ = (1 - (X : PowerSeries ℝ) ^ w.b) * varTailSeries w m := by rw [h1]
    _ = (X : PowerSeries ℝ) ^ (w.a + w.b * m) := one_sub_X_pow_mul_varTailSeries w m

private lemma sum_range_antidiag_eq (f : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, ∑ ij ∈ Finset.antidiagonal k, f ij.1 ij.2 =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), f i j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ M, show M + 1 - M = 1 by omega,
      Finset.sum_range_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
      Finset.sum_range_succ _ M, Nat.sub_self]
    calc (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), f i j) +
          ((∑ x ∈ Finset.range M, f x (M - x)) + f M 0)
        = ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), f i j) +
            ∑ x ∈ Finset.range M, f x (M - x)) + f M 0 := by ring
      _ = (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M + 1 - i), f i j) + f M 0 := by
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiM : i < M := Finset.mem_range.mp hi
            rw [show M + 1 - i = (M - i) + 1 by omega, Finset.sum_range_succ]

private lemma sum_range_mul_le_of_coeff_zero {A B : PowerSeries ℝ}
    [HasNonnegCoeffs A] [HasNonnegCoeffs B] (hB0 : coeff 0 B = 0)
    {x : ℝ} (hx0 : 0 ≤ x) (hsB : Summable (fun n : ℕ ↦ coeff n B * x ^ n)) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), coeff n (A * B) * x ^ n ≤
      (∑ i ∈ Finset.range N, coeff i A * x ^ i) * B.evalAt x := by
  let f : ℕ → ℕ → ℝ := fun i j ↦ (coeff i A * x ^ i) * (coeff j B * x ^ j)
  have hf_nn : ∀ i j, 0 ≤ f i j := fun i j ↦
    mul_nonneg (mul_nonneg (coeff_nonneg A i) (pow_nonneg hx0 i))
      (mul_nonneg (coeff_nonneg B j) (pow_nonneg hx0 j))
  have hterm : ∀ n ∈ Finset.range (N + 1),
      coeff n (A * B) * x ^ n = ∑ ij ∈ Finset.antidiagonal n, f ij.1 ij.2 := fun n _ ↦ by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hij
    dsimp only [f]
    rw [← hadd, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, sum_range_antidiag_eq, Finset.sum_range_succ _ N,
    show N + 1 - N = 1 by omega, Finset.sum_range_one]
  have hfN0 : f N 0 = 0 := by dsimp only [f]; rw [hB0, zero_mul, mul_zero]
  rw [hfN0, add_zero]
  have hsub : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1 - i), f i j) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), f i j :=
    Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ hf_nn _ _
  have hprod : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), f i j) =
      (∑ i ∈ Finset.range N, coeff i A * x ^ i) *
        (∑ j ∈ Finset.range (N + 1), coeff j B * x ^ j) := by
    dsimp only [f]; rw [Finset.sum_mul_sum]
  have hsumB : ∑ j ∈ Finset.range (N + 1), coeff j B * x ^ j ≤ B.evalAt x := by
    rw [evalAt_def]
    exact Summable.sum_le_tsum (Finset.range (N + 1))
      (fun j _ ↦ mul_nonneg (coeff_nonneg B j) (pow_nonneg hx0 j))
      (by simpa only [smul_eq_mul] using hsB)
  have hS_nn : 0 ≤ ∑ i ∈ Finset.range N, coeff i A * x ^ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (coeff_nonneg A i) (pow_nonneg hx0 i)
  exact hsub.trans (hprod ▸ mul_le_mul_of_nonneg_left hsumB hS_nn)

private lemma sum_range_X_pow_mul_le {A : PowerSeries ℝ} [HasNonnegCoeffs A]
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), coeff n ((X : PowerSeries ℝ) ^ k * A) * x ^ n ≤
      x ^ k * ∑ i ∈ Finset.range N, coeff i A * x ^ i := by
  let term : ℕ → ℝ := fun i ↦ x ^ k * (coeff i A * x ^ i)
  calc ∑ n ∈ Finset.range (N + 1), coeff n ((X : PowerSeries ℝ) ^ k * A) * x ^ n
      = ∑ n ∈ Finset.range (N + 1), if k ≤ n then term (n - k) else 0 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [coeff_X_pow_mul']
        split_ifs with hkn
        · dsimp only [term]
          have hpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
          rw [hpow]; ring
        · ring
    _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ k ≤ n), term (n - k) :=
        (Finset.sum_filter (fun n ↦ k ≤ n) (fun n ↦ term (n - k))).symm
    _ = ∑ i ∈ ((Finset.range (N + 1)).filter (fun n ↦ k ≤ n)).image (fun n ↦ n - k), term i :=
        (Finset.sum_image (f := term) (g := fun n ↦ n - k) fun n₁ hn₁ n₂ hn₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          dsimp only at heq; omega).symm
    _ ≤ ∑ i ∈ Finset.range N, term i :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
          rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
          have hn1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
          have hn2 := (Finset.mem_filter.mp hn).2
          exact Finset.mem_range.mpr (by omega))
          fun i _ _ ↦ mul_nonneg (pow_nonneg hx0 k)
            (mul_nonneg (coeff_nonneg A i) (pow_nonneg hx0 i))
    _ = x ^ k * ∑ i ∈ Finset.range N, coeff i A * x ^ i := by
        dsimp only [term]; rw [← Finset.mul_sum]

private lemma summable_kUpperLower_of_lt_rho (w : SizeWeights) [hw : IsAdmissible w] (h H : ℕ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxρ : x < rho w) (m : ℕ) :
    Summable (fun n : ℕ ↦ coeff n (kUpperLowerSeries w h H m) * x ^ n) := by
  have hx1 : x < 1 := hxρ.trans (rho_lt_one w)
  have hs_inf : Summable (fun n : ℕ ↦ coeff n (lInfSeries w) * x ^ n) := by
    refine (lInfSeries_summable_rho w).of_nonneg_of_le
      (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxρ.le n) (coeff_nonneg _ n))
  have hlInf_nn : 0 ≤ (lInfSeries w).evalAt x := by
    rw [evalAt_def]
    exact tsum_nonneg fun n ↦ smul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)
  have hlInf_le : (lInfSeries w).evalAt x ≤ aInf w := by
    rw [← lInfSeries_evalAt_rho w, evalAt_def, evalAt_def]
    exact Summable.tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxρ.le n) (coeff_nonneg _ n))
      (by simpa only [smul_eq_mul] using hs_inf)
      (by simpa only [smul_eq_mul] using lInfSeries_summable_rho w)
  have hvar_sum : ∀ k : ℕ, Summable (fun n : ℕ ↦ coeff n (varTailSeries w k) * x ^ n) :=
    fun k ↦ by
      have h1 := ((varTailSeries_onOpenDisc w k).hasSum_evalAt (b := x)
        (by rw [Real.norm_of_nonneg hx0]; exact hx1)).summable
      simpa only [smul_eq_mul] using h1
  have hq_inf : 2 * x ^ w.d * (lInfSeries w).evalAt x < 1 := by
    have h2 : 2 * (rho w) ^ w.d * aInf w = 1 - (rho w) ^ w.c := by
      rw [aInf_def]; field_simp [(pow_pos (rho_pos w) w.d).ne']
    have hpow : x ^ w.d ≤ (rho w) ^ w.d := pow_le_pow_left₀ hx0 hxρ.le w.d
    have h1c : 0 < (rho w) ^ w.c := pow_pos (rho_pos w) w.c
    have hmul : 2 * x ^ w.d * (lInfSeries w).evalAt x ≤ 2 * (rho w) ^ w.d * aInf w := by
      have hρd_nn : 0 ≤ (rho w) ^ w.d := pow_nonneg (rho_pos w).le w.d
      gcongr
    linarith
  let B₀ : PowerSeries ℝ := (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * lInfSeries w)
  have hB0_nn : HasNonnegCoeffs B₀ := by
    rw [hasNonnegCoeffs_iff]; intro n; dsimp only [B₀]; simp only [coeff_smul, smul_eq_mul]
    exact mul_nonneg (by norm_num) (coeff_nonneg _ n)
  have hsXd : Summable (fun n : ℕ ↦ coeff n ((X : PowerSeries ℝ) ^ w.d * lInfSeries w) * x ^ n) :=
    by
      have h1 := (((onOpenDisc_X (R := ℝ)).pow w.d).mul
        (lInfSeries_onOpenDisc_rho w)).hasSum_evalAt (b := x)
        (by rw [Real.norm_of_nonneg hx0]; exact hxρ)
      simpa only [smul_eq_mul] using h1.summable
  have hsB₀ : Summable (fun n : ℕ ↦ coeff n B₀ * x ^ n) := by
    simpa only [B₀, coeff_smul, smul_eq_mul, mul_assoc] using hsXd.mul_left 2
  have hB₀_eval : B₀.evalAt x = 2 * x ^ w.d * (lInfSeries w).evalAt x := by
    have hdisc_xd : ((X : PowerSeries ℝ) ^ w.d).OnOpenDisc (rho w) := onOpenDisc_X.pow w.d
    have h1 := ((hdisc_xd.mul (lInfSeries_onOpenDisc_rho w)).hasSum_evalAt (b := x)
      (by rw [Real.norm_of_nonneg hx0]; exact hxρ))
    rw [OnOpenDisc.evalAt_mul hdisc_xd (lInfSeries_onOpenDisc_rho w)
      (by rw [Real.norm_of_nonneg hx0]; exact hxρ),
      onOpenDisc_evalAt_pow onOpenDisc_X w.d (by rw [Real.norm_of_nonneg hx0]; exact hxρ),
      evalAt_X] at h1
    have hts : ∑' n : ℕ, coeff n ((X : PowerSeries ℝ) ^ w.d * lInfSeries w) * x ^ n =
        x ^ w.d * (lInfSeries w).evalAt x := by
      simpa only [smul_eq_mul] using h1.tsum_eq
    rw [evalAt_def]
    have hsum : ∑' n : ℕ, coeff n B₀ * x ^ n =
        2 * ∑' n : ℕ, coeff n ((X : PowerSeries ℝ) ^ w.d * lInfSeries w) * x ^ n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [B₀]; rw [coeff_smul, smul_eq_mul]; ring
    simpa only [smul_eq_mul] using hsum.trans (by rw [hts]; ring)
  have hs_H : Summable (fun n : ℕ ↦ coeff n (kUpperLowerSeries w h H H) * x ^ n) := by
    have hB0 : coeff 0 B₀ = 0 := by
      dsimp only [B₀]; rw [coeff_smul, smul_eq_mul, coeff_X_pow_mul']
      split_ifs with hd
      · have ha : 0 < w.a := by have := hw.add_pos; omega
        rw [Nat.zero_sub, coeff_zero_lInfSeries_of_a_pos ha, mul_zero]
      · simp
    let q : ℝ := x ^ (w.b + w.c) + B₀.evalAt x
    have hq_lt1 : q < 1 := by
      dsimp only [q]; rw [hB₀_eval]
      have h2 : 2 * (rho w) ^ w.d * aInf w = 1 - (rho w) ^ w.c := by
        rw [aInf_def]; field_simp [(pow_pos (rho_pos w) w.d).ne']
      have hbc : x ^ (w.b + w.c) < (rho w) ^ w.c := by
        have h1 : x ^ (w.b + w.c) ≤ (rho w) ^ (w.b + w.c) :=
          pow_le_pow_left₀ hx0 hxρ.le _
        have h2' : (rho w) ^ (w.b + w.c) < (rho w) ^ w.c := by
          rw [pow_add]
          exact mul_lt_of_lt_one_left (pow_pos (rho_pos w) w.c)
            (pow_lt_one₀ (rho_pos w).le (rho_lt_one w) (Nat.ne_of_gt hw.succ_pos))
        exact h1.trans_lt h2'
      have hxd : x ^ w.d ≤ (rho w) ^ w.d := pow_le_pow_left₀ hx0 hxρ.le w.d
      have hmul : 2 * x ^ w.d * (lInfSeries w).evalAt x ≤ 2 * (rho w) ^ w.d * aInf w := by
        have hρd_nn : 0 ≤ (rho w) ^ w.d := pow_nonneg (rho_pos w).le w.d
        gcongr
      linarith
    have hvar_nn : 0 ≤ (varTailSeries w H).evalAt x := by
      rw [evalAt_def]
      exact tsum_nonneg fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    let M₀ : ℝ := (varTailSeries w H).evalAt x / (1 - q)
    have hM₀_nn : 0 ≤ M₀ := div_nonneg hvar_nn h1q_pos.le
    have hbd : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, coeff n (kUpperLowerSeries w h H H) * x ^ n ≤ M₀ := by
      intro N
      induction N with
      | zero => simp [hM₀_nn]
      | succ N ih =>
        have heq_ps : kUpperLowerSeries w h H H =
            varTailSeries w H + (X : PowerSeries ℝ) ^ (w.b + w.c) * kUpperLowerSeries w h H H +
              kUpperLowerSeries w h H H * B₀ := by
          have hk := kUpperLowerSeries_eq w h H H
          rw [kUpperLowerSeries_succ_eq w h (le_refl H), lUpperLowerSeries_eq_of_le w (le_refl H)]
            at hk
          dsimp only [B₀]
          rw [pow_add, smul_eq_C_mul, map_ofNat]
          linear_combination hk
        have h1 : ∑ n ∈ Finset.range (N + 1), coeff n (varTailSeries w H) * x ^ n ≤
            (varTailSeries w H).evalAt x := by
          rw [evalAt_def]
          exact Summable.sum_le_tsum (Finset.range (N + 1))
            (fun n _ ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n))
            (by simpa only [smul_eq_mul] using hvar_sum H)
        have h2 : ∑ n ∈ Finset.range (N + 1),
              coeff n ((X : PowerSeries ℝ) ^ (w.b + w.c) * kUpperLowerSeries w h H H) * x ^ n ≤
            x ^ (w.b + w.c) *
              ∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H H) * x ^ i :=
          sum_range_X_pow_mul_le (by have := hw.succ_pos; have := hw.abs_pos; omega) hx0 N
        have h3 : ∑ n ∈ Finset.range (N + 1),
              coeff n (kUpperLowerSeries w h H H * B₀) * x ^ n ≤
            (∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H H) * x ^ i) * B₀.evalAt x :=
          sum_range_mul_le_of_coeff_zero hB0 hx0 hsB₀ N
        have hsum_eq : ∑ n ∈ Finset.range (N + 1), coeff n (kUpperLowerSeries w h H H) * x ^ n =
            (∑ n ∈ Finset.range (N + 1), coeff n (varTailSeries w H) * x ^ n) +
            (∑ n ∈ Finset.range (N + 1),
              coeff n ((X : PowerSeries ℝ) ^ (w.b + w.c) * kUpperLowerSeries w h H H) * x ^ n) +
            (∑ n ∈ Finset.range (N + 1), coeff n (kUpperLowerSeries w h H H * B₀) * x ^ n) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hn := congrArg (coeff n) heq_ps
          rw [map_add, map_add] at hn; rw [hn]; ring
        have hq_nn : 0 ≤ q := by
          dsimp only [q]; rw [hB₀_eval]; exact add_nonneg (pow_nonneg hx0 _) (by positivity)
        have hqm : q * ∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H H) * x ^ i ≤
            q * M₀ := mul_le_mul_of_nonneg_left ih hq_nn
        have hid : (varTailSeries w H).evalAt x + q * M₀ = M₀ := by
          dsimp only [M₀]; field_simp [h1q_pos.ne']; ring
        linarith
    exact summable_of_sum_range_le
      (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)) hbd
  rcases le_or_gt H m with hHm | hmH
  · have hshift : ∀ d : ℕ, ∀ k : ℕ, k = H + d →
        Summable (fun n : ℕ ↦ coeff n (kUpperLowerSeries w h H k) * x ^ n) := fun d ↦ by
      induction d with
      | zero => intro k hk; subst hk; simpa using hs_H
      | succ d ih =>
        intro k hk
        have ihd := ih (H + d) rfl
        have hk_eq : k = (H + d) + 1 := by omega
        rw [hk_eq, kUpperLowerSeries_succ_eq w h (by omega)]
        refine summable_of_sum_range_le
          (c := x ^ w.b * ∑' i : ℕ, coeff i (kUpperLowerSeries w h H (H + d)) * x ^ i)
          (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)) fun N ↦ ?_
        have h1 : ∑ n ∈ Finset.range (N + 1),
              coeff n ((X : PowerSeries ℝ) ^ w.b * kUpperLowerSeries w h H (H + d)) * x ^ n ≤
            x ^ w.b * ∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H (H + d)) * x ^ i :=
          sum_range_X_pow_mul_le hw.succ_pos hx0 N
        have h0 : 0 ≤ coeff N ((X : PowerSeries ℝ) ^ w.b * kUpperLowerSeries w h H (H + d)) *
            x ^ N := mul_nonneg (coeff_nonneg _ N) (pow_nonneg hx0 N)
        have h2 : ∑ n ∈ Finset.range N,
              coeff n ((X : PowerSeries ℝ) ^ w.b * kUpperLowerSeries w h H (H + d)) * x ^ n ≤
            ∑ n ∈ Finset.range (N + 1),
              coeff n ((X : PowerSeries ℝ) ^ w.b * kUpperLowerSeries w h H (H + d)) * x ^ n := by
          rw [Finset.sum_range_succ]; linarith
        have h3 : ∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H (H + d)) * x ^ i ≤
            ∑' i : ℕ, coeff i (kUpperLowerSeries w h H (H + d)) * x ^ i :=
          Summable.sum_le_tsum (Finset.range N)
            (fun i _ ↦ mul_nonneg (coeff_nonneg _ i) (pow_nonneg hx0 i)) ihd
        exact (h2.trans h1).trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hx0 w.b))
    exact hshift (m - H) m (by omega)
  · have hdown : ∀ d : ℕ, ∀ k : ℕ, k + d = H →
        Summable (fun n : ℕ ↦ coeff n (kUpperLowerSeries w h H k) * x ^ n) := fun d ↦ by
      induction d with
      | zero => intro k hk; simp only [add_zero] at hk; subst hk; exact hs_H
      | succ d ih =>
        intro k hk
        have ih1 : Summable (fun n : ℕ ↦ coeff n (kUpperLowerSeries w h H (k + 1)) * x ^ n) :=
          ih (k + 1) (by omega)
        let B : PowerSeries ℝ :=
          (X : PowerSeries ℝ) ^ w.d * (lInfSeries w + lUpperLowerSeries w h H k)
        have hB_nn : HasNonnegCoeffs B := by
          rw [hasNonnegCoeffs_iff]; intro n; dsimp only [B]; rw [coeff_X_pow_mul']
          split_ifs
          · rw [map_add]; exact add_nonneg (coeff_nonneg _ _) (coeff_nonneg _ _)
          · exact le_rfl
        have hB0 : coeff 0 B = 0 := by
          dsimp only [B]; rw [coeff_X_pow_mul']
          split_ifs with hd
          · have ha : 0 < w.a := by have := hw.add_pos; omega
            have h1 := coeff_zero_lInfSeries_of_a_pos ha
            have h2 : coeff 0 (lUpperLowerSeries w h H k) = 0 := by
              have := coeff_lUpperLowerSeries_le_lInf w h H k 0
              have := coeff_nonneg (lUpperLowerSeries w h H k) 0
              linarith
            rw [Nat.zero_sub, map_add, h1, h2, add_zero]
          · rfl
        have hB_le_B0 : ∀ n : ℕ, coeff n B ≤ coeff n B₀ := fun n ↦ by
          dsimp only [B, B₀]
          rw [coeff_smul, smul_eq_mul, coeff_X_pow_mul', coeff_X_pow_mul']
          split_ifs
          · rw [map_add]
            linarith [coeff_lUpperLowerSeries_le_lInf w h H k (n - w.d)]
          · norm_num
        have hsB : Summable (fun n : ℕ ↦ coeff n B * x ^ n) :=
          hsB₀.of_nonneg_of_le (fun n ↦ mul_nonneg (coeff_nonneg B n) (pow_nonneg hx0 n))
            (fun n ↦ mul_le_mul_of_nonneg_right (hB_le_B0 n) (pow_nonneg hx0 n))
        have hB_lt1 : B.evalAt x < 1 := by
          have hle : B.evalAt x ≤ B₀.evalAt x := by
            rw [evalAt_def, evalAt_def]
            exact Summable.tsum_le_tsum
              (fun n ↦ mul_le_mul_of_nonneg_right (hB_le_B0 n) (pow_nonneg hx0 n))
              (by simpa only [smul_eq_mul] using hsB)
              (by simpa only [smul_eq_mul] using hsB₀)
          linarith [hB₀_eval]
        have hB_nn_ev : 0 ≤ B.evalAt x := by
          rw [evalAt_def]
          exact tsum_nonneg fun n ↦ smul_nonneg (coeff_nonneg B n) (pow_nonneg hx0 n)
        have hvar_nn : 0 ≤ (varTailSeries w k).evalAt x := by
          rw [evalAt_def]
          exact tsum_nonneg fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)
        have hk1_nn : 0 ≤ (kUpperLowerSeries w h H (k + 1)).evalAt x := by
          rw [evalAt_def]
          exact tsum_nonneg fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)
        have h1B_pos : 0 < 1 - B.evalAt x := sub_pos.mpr hB_lt1
        let C₀ : ℝ :=
          (varTailSeries w k).evalAt x + x ^ w.c * (kUpperLowerSeries w h H (k + 1)).evalAt x
        let M₁ : ℝ := C₀ / (1 - B.evalAt x)
        have hC₀_nn : 0 ≤ C₀ := add_nonneg hvar_nn (mul_nonneg (pow_nonneg hx0 _) hk1_nn)
        have hM₁_nn : 0 ≤ M₁ := div_nonneg hC₀_nn h1B_pos.le
        have hbd : ∀ N : ℕ,
            ∑ n ∈ Finset.range N, coeff n (kUpperLowerSeries w h H k) * x ^ n ≤ M₁ := by
          intro N
          induction N with
          | zero => simp [hM₁_nn]
          | succ N ihN =>
            have heq_ps : kUpperLowerSeries w h H k =
                varTailSeries w k + (X : PowerSeries ℝ) ^ w.c * kUpperLowerSeries w h H (k + 1) +
                  kUpperLowerSeries w h H k * B := by
              have hkeq := kUpperLowerSeries_eq w h H k
              dsimp only [B]
              linear_combination hkeq
            have h1 : ∑ n ∈ Finset.range (N + 1), coeff n (varTailSeries w k) * x ^ n ≤
                (varTailSeries w k).evalAt x := by
              rw [evalAt_def]
              exact Summable.sum_le_tsum (Finset.range (N + 1))
                (fun n _ ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n))
                (by simpa only [smul_eq_mul] using hvar_sum k)
            have h2 : ∑ n ∈ Finset.range (N + 1),
                  coeff n ((X : PowerSeries ℝ) ^ w.c * kUpperLowerSeries w h H (k + 1)) * x ^ n ≤
                x ^ w.c * (kUpperLowerSeries w h H (k + 1)).evalAt x := by
              have h2a := sum_range_X_pow_mul_le (A := kUpperLowerSeries w h H (k + 1))
                hw.abs_pos hx0 N
              have h2b : ∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H (k + 1)) * x ^ i ≤
                  (kUpperLowerSeries w h H (k + 1)).evalAt x := by
                rw [evalAt_def]
                exact Summable.sum_le_tsum (Finset.range N)
                  (fun i _ ↦ mul_nonneg (coeff_nonneg _ i) (pow_nonneg hx0 i))
                  (by simpa only [smul_eq_mul] using ih1)
              exact h2a.trans (mul_le_mul_of_nonneg_left h2b (pow_nonneg hx0 w.c))
            have h3 : ∑ n ∈ Finset.range (N + 1),
                  coeff n (kUpperLowerSeries w h H k * B) * x ^ n ≤
                (∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H k) * x ^ i) *
                  B.evalAt x :=
              sum_range_mul_le_of_coeff_zero hB0 hx0 hsB N
            have hsum_eq : ∑ n ∈ Finset.range (N + 1), coeff n (kUpperLowerSeries w h H k) * x ^ n =
                (∑ n ∈ Finset.range (N + 1), coeff n (varTailSeries w k) * x ^ n) +
                (∑ n ∈ Finset.range (N + 1),
                  coeff n ((X : PowerSeries ℝ) ^ w.c * kUpperLowerSeries w h H (k + 1)) *
                    x ^ n) +
                (∑ n ∈ Finset.range (N + 1), coeff n (kUpperLowerSeries w h H k * B) * x ^ n) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              have hn := congrArg (coeff n) heq_ps
              rw [map_add, map_add] at hn; rw [hn]; ring
            have hbm : (∑ i ∈ Finset.range N, coeff i (kUpperLowerSeries w h H k) * x ^ i) *
                  B.evalAt x ≤ M₁ * B.evalAt x :=
              mul_le_mul_of_nonneg_right ihN hB_nn_ev
            have hid : C₀ + M₁ * B.evalAt x = M₁ := by
              dsimp only [M₁]; field_simp [h1B_pos.ne']; ring
            linarith
        exact summable_of_sum_range_le
          (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx0 n)) hbd
    exact hdown (H - m) m (by omega)

theorem rho_le_radius_kUpperLowerSeries (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    ENNReal.ofReal (rho w) ≤ (kUpperLowerSeries w h H m).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (rho_pos w).le]
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr_lt : (r : ℝ) < rho w := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hr
    exact hr
  have hs := summable_kUpperLower_of_lt_rho w h H r.2 hr_lt m
  refine le_radius_of_bound (∑' k : ℕ, coeff k (kUpperLowerSeries w h H m) * (r : ℝ) ^ k) fun n ↦ ?_
  rw [Real.norm_of_nonneg (coeff_nonneg _ n)]
  exact hs.le_tsum n fun k _ ↦ mul_nonneg (coeff_nonneg _ k) (pow_nonneg r.2 k)

theorem kUpperLowerSeries_onOpenDisc_rho (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    (kUpperLowerSeries w h H m).OnOpenDisc (rho w) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hrr
  exact isRestricted_of_lt_radius <| by
    rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hr0.le, ← ENNReal.ofReal_eq_coe_nnreal hr0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (rho_pos w)).mpr hrr).trans_le
      (rho_le_radius_kUpperLowerSeries w h H m)

/-! ### Repaired Lemma 5: Analytic Continuation and Puiseux Expansion of `K_m^{(h,H)}` -/

/-- Step denominator `1 - z^d (2 L_∞(z) - K_i^{(h)}(z))` in Equation (14). -/
noncomputable def denomUpperLower (w : SizeWeights) [IsAdmissible w] (h i : ℕ) (z : ℂ) : ℂ :=
  1 - z ^ w.d * (2 * lInfFun w z - kBoundedFun w h i z)

/-- Tail denominator `1 - z^{b+c} - 2 z^d L_∞(z)` in Lemma 5. -/
noncomputable def denomTailUpperLower (w : SizeWeights) [IsAdmissible w] (z : ℂ) : ℂ :=
  1 - z ^ (w.b + w.c) - 2 * z ^ w.d * lInfFun w z

theorem denomUpperLower_def (w : SizeWeights) [IsAdmissible w] (h i : ℕ) (z : ℂ) :
    denomUpperLower w h i z = 1 - z ^ w.d * (2 * lInfFun w z - kBoundedFun w h i z) := by rfl

theorem denomTailUpperLower_def (w : SizeWeights) [IsAdmissible w] (z : ℂ) :
    denomTailUpperLower w z = 1 - z ^ (w.b + w.c) - 2 * z ^ w.d * lInfFun w z := by rfl

/-- Repaired analytic continuation of `K_m^{(h,H)}(z)` (Equation (14) with `(1 - z^b)` in the
remainder and `H ≤ m` branch, `arxiv_ver.tex:647-659`). -/
noncomputable def kUpperLowerFun (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) (z : ℂ) : ℂ :=
  if H ≤ m then
    z ^ (w.a + w.b * m) / ((1 - z ^ w.b) * denomTailUpperLower w z)
  else
    (z ^ w.a / (1 - z ^ w.b)) *
        (∑ j ∈ Finset.Ico m H, z ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, (denomUpperLower w h i z)⁻¹) +
      (z ^ (w.a + w.b * H + w.c * (H - m)) / ((1 - z ^ w.b) * denomTailUpperLower w z)) *
        (∏ i ∈ Finset.Ico m H, (denomUpperLower w h i z)⁻¹)

/-- Constant `\dot{c}_i` in Lemma 5 (`arxiv_ver.tex:910`). -/
noncomputable def dotC (w : SizeWeights) [IsAdmissible w] (h i : ℕ) : ℝ :=
  (1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i))⁻¹

/-- Square-root coefficient `\dot{d}_i` in Lemma 5 (`arxiv_ver.tex:910`). -/
noncomputable def dotD (w : SizeWeights) [IsAdmissible w] (h i : ℕ) : ℝ :=
  (rho w) ^ w.d * (2 * bInf w - dBounded w h i) /
    (1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i)) ^ 2

/-- Repaired remainder constant `R_{c_m^{(h,H)}}` (`(1 - ρ^b)` instead of `(1 - ρ^d)`,
`arxiv_ver.tex:682`). -/
noncomputable def remCUpperLower (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  (rho w) ^ (w.a + w.b * H + w.c * (H - m)) /
      ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
    ∏ i ∈ Finset.Ico m H, dotC w h i

/-- Repaired remainder square-root coefficient `R_{d_m^{(h,H)}}` (`(1 - ρ^b)` instead of
`(1 - ρ^d)`, `arxiv_ver.tex:684-687`). -/
noncomputable def remDUpperLower (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  (rho w) ^ (w.a + w.b * H + w.c * (H - m) + w.d) /
      ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
    (∏ i ∈ Finset.Ico m H, dotC w h i) *
    (2 * bInf w / (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) +
      ∑ i ∈ Finset.Ico m H, (2 * bInf w - dBounded w h i) * dotC w h i)

/-- Repaired constant term `c_m^{(h,H)}` of `K_m^{(h,H)}(z)` at `ρ` (Lemma 5,
`arxiv_ver.tex:668-683`). -/
noncomputable def cUpperLower (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  if H ≤ m then
    (rho w) ^ (w.a + w.b * m) /
      ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w))
  else
    ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
        (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
          ∏ i ∈ Finset.Icc m j, dotC w h i) +
      remCUpperLower w h H m

/-- Repaired square-root coefficient `d_m^{(h,H)}` of `K_m^{(h,H)}(z)` at `ρ` (Lemma 5,
`arxiv_ver.tex:675-688`). -/
noncomputable def dUpperLower (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) : ℝ :=
  if H ≤ m then
    2 * bInf w * (rho w) ^ (w.a + w.b * m + w.d) /
      ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) ^ 2)
  else
    ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
        (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
          ((∑ i ∈ Finset.Icc m j, dotD w h i / dotC w h i) *
            ∏ k ∈ Finset.Icc m j, dotC w h k)) +
      remDUpperLower w h H m

theorem kUpperLowerFun_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) (z : ℂ) :
    kUpperLowerFun w h H m z =
      if H ≤ m then
        z ^ (w.a + w.b * m) / ((1 - z ^ w.b) * denomTailUpperLower w z)
      else
        (z ^ w.a / (1 - z ^ w.b)) *
            (∑ j ∈ Finset.Ico m H, z ^ (w.b * j + w.c * (j - m)) *
              ∏ i ∈ Finset.Icc m j, (denomUpperLower w h i z)⁻¹) +
          (z ^ (w.a + w.b * H + w.c * (H - m)) / ((1 - z ^ w.b) * denomTailUpperLower w z)) *
            (∏ i ∈ Finset.Ico m H, (denomUpperLower w h i z)⁻¹) := by rfl

theorem dotC_def (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    dotC w h i = (1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i))⁻¹ := by rfl

theorem dotD_def (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    dotD w h i = (rho w) ^ w.d * (2 * bInf w - dBounded w h i) /
      (1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i)) ^ 2 := by rfl

theorem remCUpperLower_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    remCUpperLower w h H m = (rho w) ^ (w.a + w.b * H + w.c * (H - m)) /
        ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
      ∏ i ∈ Finset.Ico m H, dotC w h i := by rfl

theorem remDUpperLower_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    remDUpperLower w h H m = (rho w) ^ (w.a + w.b * H + w.c * (H - m) + w.d) /
        ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w)) *
      (∏ i ∈ Finset.Ico m H, dotC w h i) *
      (2 * bInf w / (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) +
        ∑ i ∈ Finset.Ico m H, (2 * bInf w - dBounded w h i) * dotC w h i) := by rfl

theorem cUpperLower_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    cUpperLower w h H m =
      if H ≤ m then
        (rho w) ^ (w.a + w.b * m) /
          ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w))
      else
        ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
            (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
              ∏ i ∈ Finset.Icc m j, dotC w h i) +
          remCUpperLower w h H m := by rfl

theorem dUpperLower_def (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) :
    dUpperLower w h H m =
      if H ≤ m then
        2 * bInf w * (rho w) ^ (w.a + w.b * m + w.d) /
          ((1 - (rho w) ^ w.b) * (1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w) ^ 2)
      else
        ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) *
            (∑ j ∈ Finset.Ico m H, (rho w) ^ (w.b * j + w.c * (j - m)) *
              ((∑ i ∈ Finset.Icc m j, dotD w h i / dotC w h i) *
                ∏ k ∈ Finset.Icc m j, dotC w h k)) +
          remDUpperLower w h H m := by rfl

theorem two_mul_rho_d_aInf (w : SizeWeights) [IsAdmissible w] :
    2 * (rho w) ^ w.d * aInf w = 1 - (rho w) ^ w.c := by
  rw [aInf_def]; field_simp [(pow_pos (rho_pos w) w.d).ne']

theorem denomUpperLower_rho_pos (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    0 < 1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h i) := by
  have hc := cBounded_pos w h i
  have hrd : 0 < (rho w) ^ w.d := pow_pos (rho_pos w) w.d
  have hrc : 0 < (rho w) ^ w.c := pow_pos (rho_pos w) w.c
  have h2 := two_mul_rho_d_aInf w
  nlinarith

theorem dotC_pos (w : SizeWeights) [IsAdmissible w] (h i : ℕ) : 0 < dotC w h i :=
  inv_pos.mpr (denomUpperLower_rho_pos w h i)

theorem denomTailUpperLower_rho_pos (w : SizeWeights) [hw : IsAdmissible w] :
    0 < 1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w := by
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hbc : (rho w) ^ (w.b + w.c) < (rho w) ^ w.c := by
    rw [pow_add]
    exact mul_lt_of_lt_one_left (pow_pos hr0 w.c)
      (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))
  have h2 := two_mul_rho_d_aInf w
  linarith

private lemma kBoundedFun_eqOn_closedBall_sdiff (w : SizeWeights) [IsAdmissible w] (h i : ℕ) :
    Set.EqOn (kBoundedFun w h i) (fun z : ℂ ↦ (kBoundedSeries w h i).evalAt z)
      (Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)}) := by
  rintro z ⟨hz_cb, hz_ne⟩
  have hΔ_mem : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h) := by
    rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]
    refine Combinatorics.Analytic.closedBall_sdiff_one_subset_deltaDomain
      (lInfPhi_lt_pi_div_two w) (one_lt_kBoundedRadius w h) ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (rho_pos w).le, div_le_one (rho_pos w)]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    · intro heq
      apply hz_ne
      have hρ_ne : (rho w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rho_pos w).ne'
      simpa [div_eq_one_iff_eq hρ_ne] using heq
  have hΔ_open : IsOpen (Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kBoundedRadius w h)) :=
    Combinatorics.Analytic.isOpen_rescaledDeltaDomain (lInfPhi_pos w).le
      ((lInfPhi_lt_pi_div_two w).trans (half_lt_self Real.pi_pos))
  have hcont_fun : ContinuousAt (kBoundedFun w h i) z :=
    (kBoundedFun_hasHalfExp w h i).diff.continuousOn.continuousAt (hΔ_open.mem_nhds hΔ_mem)
  have hcont_ser : ContinuousWithinAt (fun u : ℂ ↦ (kBoundedSeries w h i).evalAt u)
      (Metric.closedBall (0 : ℂ) (rho w)) z :=
    continuousOn_evalAt_closedBall_of_summable (kBoundedSeries_summable_rho w h i) z hz_cb
  let u : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z
  have hu_tend : Tendsto u atTop (𝓝 z) := by
    have ht : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hct : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z) atTop
        (𝓝 ((1 : ℂ) * z)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using ht)).mul_const z
    simpa [u, one_mul] using hct
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) (rho w) := fun n ↦ by
    have hz_le : ‖z‖ ≤ rho w := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hc_pos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn2.le
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
      linarith
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos]
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hz_pos
    · rw [← h0, mul_zero]; exact rho_pos w
    · calc (1 - 1 / ((n : ℝ) + 2)) * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hc_lt hz_pos
        _ = ‖z‖ := one_mul _
        _ ≤ rho w := hz_le
  have hu_cb : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : ℂ) (rho w) :=
    fun n ↦ Metric.ball_subset_closedBall (hu_ball n)
  have heq_u : (fun n : ℕ ↦ kBoundedFun w h i (u n)) =
      fun n ↦ (kBoundedSeries w h i).evalAt (u n) :=
    funext fun n ↦ kBoundedFun_eqOn_ball w h i (hu_ball n)
  have ht1 : Tendsto (fun n : ℕ ↦ kBoundedFun w h i (u n)) atTop (𝓝 (kBoundedFun w h i z)) :=
    hcont_fun.tendsto.comp hu_tend
  have ht2 : Tendsto (fun n : ℕ ↦ (kBoundedSeries w h i).evalAt (u n)) atTop
      (𝓝 ((kBoundedSeries w h i).evalAt z)) :=
    hcont_ser.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_cb⟩)
  rw [← heq_u] at ht2
  exact tendsto_nhds_unique ht1 ht2

private lemma exists_kUpperLowerRadius (w : SizeWeights) [hw : IsAdmissible w] (h H : ℕ) :
    ∃ R : ℝ, 1 < R ∧ R ≤ kBoundedRadius w h ∧ rho w * R < 1 ∧
      (∀ z ∈ Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R,
        (∀ i : ℕ, i < H → 0 < (denomUpperLower w h i z).re) ∧
          0 < (denomTailUpperLower w z).re) := by
  let g : Fin (H + 1) → ℂ → ℂ := fun k z ↦
    if hk : k.1 < H then denomUpperLower w h k.1 z else denomTailUpperLower w z
  let R₀ := kBoundedRadius w h
  let Δ₀ := Combinatorics.Analytic.rescaledDeltaDomain (rho w : ℂ) (lInfPhi w) R₀
  have hR₀1 : 1 < R₀ := one_lt_kBoundedRadius w h
  have hR₀_inf : R₀ ≤ lInfRadius w := kBoundedRadius_le_lInfRadius w h
  have hdiff_lInf : DifferentiableOn ℂ (lInfFun w) (Δ₀ ∩ Metric.ball 0 1) :=
    (lInfFun_hasHalfExp w).diff.mono (Set.inter_subset_left.trans
      (Combinatorics.Analytic.rescaledDeltaDomain_mono le_rfl hR₀_inf))
  have hdiff_kb : ∀ i : ℕ, DifferentiableOn ℂ (kBoundedFun w h i) (Δ₀ ∩ Metric.ball 0 1) :=
    fun i ↦ (kBoundedFun_hasHalfExp w h i).diff.mono Set.inter_subset_left
  have hg_cont : ∀ k : Fin (H + 1), ContinuousOn (g k) (Δ₀ ∩ Metric.ball 0 1) := fun k ↦ by
    dsimp only [g]
    split_ifs with hk
    · exact ((differentiableOn_const 1 |>.sub ((differentiableOn_id.pow w.d).mul
        ((differentiableOn_const 2 |>.mul hdiff_lInf).sub (hdiff_kb k.1))))).continuousOn
    · exact (((differentiableOn_const 1 |>.sub (differentiableOn_id.pow (w.b + w.c))).sub
        ((differentiableOn_const 2 |>.mul (differentiableOn_id.pow w.d)).mul
          hdiff_lInf))).continuousOn
  have hg_cb : ∀ k : Fin (H + 1),
      ∀ z ∈ Metric.closedBall (0 : ℂ) (rho w) \ {(rho w : ℂ)}, 0 < (g k z).re := by
    intro k z hz
    have hz_norm : ‖z‖ ≤ rho w := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hlInf_eq : lInfFun w z = (lInfSeries w).evalAt z := lInfFun_eqOn_closedBall_sdiff w hz
    have hnorm_inf : ‖lInfFun w z‖ ≤ aInf w := by
      rw [hlInf_eq, ← lInfSeries_evalAt_rho w]
      exact norm_evalAt_le_of_summable (lInfSeries_summable_rho w) hz_norm
    dsimp only [g]
    split_ifs with hk
    · let S : PowerSeries ℝ := (2 : ℝ) • lInfSeries w - kBoundedSeries w h k.1
      have hS_nn : HasNonnegCoeffs S := by
        rw [hasNonnegCoeffs_iff]; intro n
        dsimp only [S]; rw [map_sub, coeff_smul, smul_eq_mul]
        linarith [coeff_kBoundedSeries_le_lInf w h k.1 n, coeff_nonneg (lInfSeries w) n]
      have hS_sum : Summable (fun n : ℕ ↦ coeff n S * (rho w) ^ n) := by
        have hs1 := (lInfSeries_summable_rho w).mul_left 2
        have hs2 := kBoundedSeries_summable_rho w h k.1
        have hfun : (fun n : ℕ ↦ coeff n S * (rho w) ^ n) =
            fun n ↦ 2 * (coeff n (lInfSeries w) * (rho w) ^ n) -
              coeff n (kBoundedSeries w h k.1) * (rho w) ^ n := by
          ext n; dsimp only [S]; rw [map_sub, coeff_smul, smul_eq_mul]; ring
        rw [hfun]; exact hs1.sub hs2
      have hs_c : ∀ (f : PowerSeries ℝ) [HasNonnegCoeffs f],
          Summable (fun n : ℕ ↦ coeff n f * (rho w) ^ n) → ∀ y : ℂ, ‖y‖ ≤ rho w →
          Summable (fun n : ℕ ↦ ((coeff (R := ℝ) n f : ℝ) • y ^ n)) := fun f _ hs y hy ↦ by
        refine Summable.of_norm_bounded (g := fun n : ℕ ↦ coeff n f * (rho w) ^ n) hs fun n ↦ ?_
        rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg f n),
          norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy n) (coeff_nonneg f n)
      have hS_eval : ∀ y : ℂ, ‖y‖ ≤ rho w →
          S.evalAt y = 2 * (lInfSeries w).evalAt y - (kBoundedSeries w h k.1).evalAt y :=
        fun y hy ↦ by
          have hs1 := hs_c (lInfSeries w) (lInfSeries_summable_rho w) y hy
          have hs2 := hs_c (kBoundedSeries w h k.1) (kBoundedSeries_summable_rho w h k.1) y hy
          rw [evalAt_def, evalAt_def, evalAt_def]
          have hsub : (fun n : ℕ ↦ (coeff (R := ℝ) n S : ℝ) • y ^ n) =
              fun n ↦ (2 : ℂ) * ((coeff (R := ℝ) n (lInfSeries w) : ℝ) • y ^ n) -
                ((coeff (R := ℝ) n (kBoundedSeries w h k.1) : ℝ) • y ^ n) := by
            ext n; dsimp only [S]
            rw [map_sub, coeff_smul, smul_eq_mul, Complex.real_smul, Complex.real_smul,
              Complex.real_smul]
            push_cast; ring
          rw [hsub, Summable.tsum_sub (hs1.mul_left (2 : ℂ)) hs2, tsum_mul_left]
      have hS_eval_z : S.evalAt z = 2 * lInfFun w z - kBoundedFun w h k.1 z := by
        rw [hS_eval z hz_norm, hlInf_eq, kBoundedFun_eqOn_closedBall_sdiff w h k.1 hz]
      have hS_eval_rho : S.evalAt (rho w) = 2 * aInf w - cBounded w h k.1 := by
        have hc := hS_eval (rho w : ℂ) (by simp [Complex.norm_real,
          Real.norm_of_nonneg (rho_pos w).le])
        rw [evalAt_complex_ofReal, evalAt_complex_ofReal, evalAt_complex_ofReal,
          lInfSeries_evalAt_rho w, ← cBounded_eq_evalAt_rho w h k.1] at hc
        exact Complex.ofReal_inj.mp (by exact_mod_cast hc)
      have hnorm_S : ‖2 * lInfFun w z - kBoundedFun w h k.1 z‖ ≤ 2 * aInf w - cBounded w h k.1 :=
        by
          rw [← hS_eval_z, ← hS_eval_rho]
          exact norm_evalAt_le_of_summable hS_sum hz_norm
      rw [denomUpperLower_def]
      have hle : (z ^ w.d * (2 * lInfFun w z - kBoundedFun w h k.1 z)).re ≤
          ‖z ^ w.d * (2 * lInfFun w z - kBoundedFun w h k.1 z)‖ := Complex.re_le_norm _
      have hbd : ‖z ^ w.d * (2 * lInfFun w z - kBoundedFun w h k.1 z)‖ < 1 := by
        rw [norm_mul, norm_pow]
        have h1 : ‖z‖ ^ w.d ≤ (rho w) ^ w.d := pow_le_pow_left₀ (norm_nonneg z) hz_norm w.d
        have hmul : ‖z‖ ^ w.d * ‖2 * lInfFun w z - kBoundedFun w h k.1 z‖ ≤
            (rho w) ^ w.d * (2 * aInf w - cBounded w h k.1) :=
          mul_le_mul h1 hnorm_S (norm_nonneg _) (pow_nonneg (rho_pos w).le w.d)
        linarith [denomUpperLower_rho_pos w h k.1]
      simp only [Complex.sub_re, Complex.one_re]; linarith
    · rw [denomTailUpperLower_def]
      have hle : (z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z).re ≤
          ‖z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z‖ := Complex.re_le_norm _
      have hbd : ‖z ^ (w.b + w.c) + 2 * z ^ w.d * lInfFun w z‖ < 1 := by
        have h1 : ‖z ^ (w.b + w.c)‖ ≤ (rho w) ^ (w.b + w.c) := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz_norm _
        have h2 : ‖2 * z ^ w.d * lInfFun w z‖ ≤ 2 * (rho w) ^ w.d * aInf w := by
          rw [norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have hpow : ‖z‖ ^ w.d ≤ (rho w) ^ w.d := pow_le_pow_left₀ (norm_nonneg z) hz_norm w.d
          have h2p : 0 ≤ 2 * ‖z‖ ^ w.d := by positivity
          have h2a : 0 ≤ aInf w := (aInf_pos w).le
          calc 2 * ‖z‖ ^ w.d * ‖lInfFun w z‖ ≤ 2 * ‖z‖ ^ w.d * aInf w :=
                mul_le_mul_of_nonneg_left hnorm_inf h2p
            _ ≤ 2 * (rho w) ^ w.d * aInf w := by
                have h2c : 0 ≤ (2 : ℝ) := by norm_num
                gcongr
        have htri := norm_add_le (z ^ (w.b + w.c)) (2 * z ^ w.d * lInfFun w z)
        linarith [denomTailUpperLower_rho_pos w]
      rw [Complex.add_re] at hle
      simp only [Complex.sub_re, Complex.one_re] at hle ⊢
      linarith
  have hg_lim : ∀ k : Fin (H + 1), ∃ c : ℝ, 0 < c ∧
      Tendsto (g k) (𝓝[Δ₀] (rho w : ℂ)) (𝓝 (c : ℂ)) := fun k ↦ by
    have hlInf_lim : Tendsto (lInfFun w) (𝓝[Δ₀] (rho w : ℂ)) (𝓝 (aInf w : ℂ)) :=
      ((lInfFun_hasHalfExp w).mono le_rfl hR₀_inf).tendsto_nhdsWithin_rho (rho_pos w)
        (lInfPhi_pos w).le
    have hpow_lim : ∀ n : ℕ, Tendsto (fun z : ℂ ↦ z ^ n) (𝓝[Δ₀] (rho w : ℂ))
        (𝓝 (((rho w) ^ n : ℝ) : ℂ)) := fun n ↦ by
      simpa using ((continuous_pow n).continuousAt (x := (rho w : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    dsimp only [g]
    split_ifs with hk
    · have hkb_lim : Tendsto (kBoundedFun w h k.1) (𝓝[Δ₀] (rho w : ℂ))
          (𝓝 (cBounded w h k.1 : ℂ)) :=
        (kBoundedFun_hasHalfExp w h k.1).tendsto_nhdsWithin_rho (rho_pos w) (lInfPhi_pos w).le
      refine ⟨1 - (rho w) ^ w.d * (2 * aInf w - cBounded w h k.1),
        denomUpperLower_rho_pos w h k.1, ?_⟩
      have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((hpow_lim w.d).mul (((tendsto_const_nhds (x := (2 : ℂ))).mul hlInf_lim).sub hkb_lim))
      push_cast
      simpa [denomUpperLower_def] using ht
    · refine ⟨1 - (rho w) ^ (w.b + w.c) - 2 * (rho w) ^ w.d * aInf w,
        denomTailUpperLower_rho_pos w, ?_⟩
      have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hpow_lim (w.b + w.c))).sub
        (((tendsto_const_nhds (x := (2 : ℂ))).mul (hpow_lim w.d)).mul hlInf_lim)
      push_cast
      simpa [denomTailUpperLower_def, mul_assoc] using ht
  obtain ⟨R, hR1, hR_le, hρR_lt1, hpos⟩ :=
    exists_rescaledDeltaDomain_re_pos_on w hR₀1 (rho_lt_one w) g hg_cont hg_cb hg_lim
  refine ⟨R, hR1, hR_le, hρR_lt1, fun z hz ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · simpa [g, hi] using hpos z hz ⟨i, by omega⟩
  · have hnot : ¬ H < H := Nat.lt_irrefl H
    simpa [g, hnot] using hpos z hz ⟨H, Nat.lt_succ_self H⟩

/-- Chosen shrunk `Δ`-domain radius `R_{h,H} > 1` on which all denominators for `K_m^{(h,H)}`
have strictly positive real part. -/
noncomputable def kUpperLowerRadius (w : SizeWeights) [IsAdmissible w] (h H : ℕ) : ℝ :=
  Classical.choose (exists_kUpperLowerRadius w h H)

theorem one_lt_kUpperLowerRadius (w : SizeWeights) [IsAdmissible w] (h H : ℕ) :
    1 < kUpperLowerRadius w h H :=
  (Classical.choose_spec (exists_kUpperLowerRadius w h H)).1

theorem kUpperLowerRadius_le_kBoundedRadius (w : SizeWeights) [IsAdmissible w] (h H : ℕ) :
    kUpperLowerRadius w h H ≤ kBoundedRadius w h :=
  (Classical.choose_spec (exists_kUpperLowerRadius w h H)).2.1

theorem kUpperLowerRadius_le_lInfRadius (w : SizeWeights) [IsAdmissible w] (h H : ℕ) :
    kUpperLowerRadius w h H ≤ lInfRadius w :=
  (kUpperLowerRadius_le_kBoundedRadius w h H).trans (kBoundedRadius_le_lInfRadius w h)

theorem rho_mul_kUpperLowerRadius_lt_one (w : SizeWeights) [IsAdmissible w] (h H : ℕ) :
    rho w * kUpperLowerRadius w h H < 1 :=
  (Classical.choose_spec (exists_kUpperLowerRadius w h H)).2.2.1

theorem denomUpperLower_re_pos (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {i : ℕ}
    (hi : i < H) {z : ℂ} (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kUpperLowerRadius w h H)) :
    0 < (denomUpperLower w h i z).re :=
  ((Classical.choose_spec (exists_kUpperLowerRadius w h H)).2.2.2 z hz).1 i hi

theorem denomTailUpperLower_re_pos (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kUpperLowerRadius w h H)) :
    0 < (denomTailUpperLower w z).re :=
  ((Classical.choose_spec (exists_kUpperLowerRadius w h H)).2.2.2 z hz).2

theorem denomUpperLower_ne_zero (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {i : ℕ}
    (hi : i < H) {z : ℂ} (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kUpperLowerRadius w h H)) :
    denomUpperLower w h i z ≠ 0 := fun h0 ↦ by
  have := denomUpperLower_re_pos w h H hi hz
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

theorem denomTailUpperLower_ne_zero (w : SizeWeights) [IsAdmissible w] (h H : ℕ) {z : ℂ}
    (hz : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kUpperLowerRadius w h H)) :
    denomTailUpperLower w z ≠ 0 := fun h0 ↦ by
  have := denomTailUpperLower_re_pos w h H hz
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

private lemma kUpperLowerFun_eq_step (w : SizeWeights) [IsAdmissible w] (h H m : ℕ) {z : ℂ}
    (h1b : 1 - z ^ w.b ≠ 0) (hd : ∀ i : ℕ, i < H → denomUpperLower w h i z ≠ 0)
    (ht : denomTailUpperLower w z ≠ 0) (hmH : m < H) :
    denomUpperLower w h m z * kUpperLowerFun w h H m z =
      z ^ (w.a + w.b * m) / (1 - z ^ w.b) + z ^ w.c * kUpperLowerFun w h H (m + 1) z := by
  have hm : ¬ H ≤ m := Nat.not_le_of_lt hmH
  by_cases hm1 : H ≤ m + 1
  · have heq_H : H = m + 1 := by omega
    subst heq_H
    have hdm := hd m (Nat.lt_succ_self m)
    have hico : Finset.Ico m (m + 1) = {m} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have hicc : Finset.Icc m m = {m} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    simp only [kUpperLowerFun, hm, hm1, ↓reduceIte, hico, Finset.sum_singleton,
      hicc, Finset.prod_singleton, Nat.sub_self, mul_zero, add_zero, Nat.add_sub_cancel_left,
      mul_one]
    rw [show w.a + w.b * (m + 1) = (w.a + w.b * m) + w.b by rw [Nat.mul_succ]; ring, pow_add,
      pow_add, pow_add]
    field_simp [h1b, ht, hdm]
  · have hm1_lt : m + 1 < H := Nat.lt_of_not_ge hm1
    have hdm := hd m hmH
    have hsum_split : ∑ j ∈ Finset.Ico m H, z ^ (w.b * j + w.c * (j - m)) *
        ∏ i ∈ Finset.Icc m j, (denomUpperLower w h i z)⁻¹ =
        z ^ (w.b * m) * (denomUpperLower w h m z)⁻¹ +
          z ^ w.c * (denomUpperLower w h m z)⁻¹ *
            ∑ j ∈ Finset.Ico (m + 1) H, z ^ (w.b * j + w.c * (j - (m + 1))) *
              ∏ i ∈ Finset.Icc (m + 1) j, (denomUpperLower w h i z)⁻¹ := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hmH]
      have hfirst : z ^ (w.b * m + w.c * (m - m)) *
          ∏ i ∈ Finset.Icc m m, (denomUpperLower w h i z)⁻¹ =
          z ^ (w.b * m) * (denomUpperLower w h m z)⁻¹ := by simp
      rw [hfirst, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmj : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hpow : z ^ (w.b * j + w.c * (j - m)) =
          z ^ w.c * z ^ (w.b * j + w.c * (j - (m + 1))) := by
        rw [show w.b * j + w.c * (j - m) = w.c + (w.b * j + w.c * (j - (m + 1))) by
          rw [show j - m = (j - (m + 1)) + 1 by omega, Nat.mul_succ]; ring, pow_add]
      have hprod : ∏ i ∈ Finset.Icc m j, (denomUpperLower w h i z)⁻¹ =
          (denomUpperLower w h m z)⁻¹ *
            ∏ i ∈ Finset.Icc (m + 1) j, (denomUpperLower w h i z)⁻¹ := by
        have hicc_eq : Finset.Icc m j = insert m (Finset.Icc (m + 1) j) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hicc_eq, Finset.prod_insert (by simp)]
      rw [hpow, hprod]; ring
    have hprod_split : ∏ i ∈ Finset.Ico m H, (denomUpperLower w h i z)⁻¹ =
        (denomUpperLower w h m z)⁻¹ *
          ∏ i ∈ Finset.Ico (m + 1) H, (denomUpperLower w h i z)⁻¹ :=
      Finset.prod_eq_prod_Ico_succ_bot hmH _
    have hpow_rem : z ^ (w.a + w.b * H + w.c * (H - m)) =
        z ^ w.c * z ^ (w.a + w.b * H + w.c * (H - (m + 1))) := by
      rw [show H - m = (H - (m + 1)) + 1 by omega, Nat.mul_succ,
        show w.a + w.b * H + (w.c * (H - (m + 1)) + w.c) =
          w.c + (w.a + w.b * H + w.c * (H - (m + 1))) by ring, pow_add]
    simp only [kUpperLowerFun, hm, hm1, ↓reduceIte]
    rw [hsum_split, hprod_split, hpow_rem, pow_add]
    field_simp [h1b, ht, hdm]
    ring

/-- Analytic continuation agreement: `kUpperLowerFun w h H m z` equals
`(kUpperLowerSeries w h H m).evalAt z` on `ball 0 (rho w)`. -/
theorem kUpperLowerFun_eqOn_ball (w : SizeWeights) [hw : IsAdmissible w] (h H m : ℕ) :
    Set.EqOn (kUpperLowerFun w h H m) (fun z : ℂ ↦ (kUpperLowerSeries w h H m).evalAt z)
      (Metric.ball (0 : ℂ) (rho w)) := by
  intro z hz
  have hz_norm : ‖z‖ < rho w := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz_lt1 : ‖z‖ < 1 := hz_norm.trans (rho_lt_one w)
  have h1b : 1 - z ^ w.b ≠ 0 := fun h0 ↦ by
    have : ‖z‖ ^ w.b = 1 := by rw [← norm_pow, sub_eq_zero.mp h0 |>.symm, norm_one]
    linarith [pow_lt_one₀ (norm_nonneg z) hz_lt1 (Nat.ne_of_gt hw.succ_pos)]
  have hz_Δ : z ∈ Combinatorics.Analytic.rescaledDeltaDomain
      (rho w : ℂ) (lInfPhi w) (kUpperLowerRadius w h H) :=
    ball_subset_rescaledDeltaDomain (rho_pos w) (lInfPhi_lt_pi_div_two w)
      (one_lt_kUpperLowerRadius w h H).le hz
  have hd : ∀ i : ℕ, i < H → denomUpperLower w h i z ≠ 0 :=
    fun i hi ↦ denomUpperLower_ne_zero w h H hi hz_Δ
  have ht : denomTailUpperLower w z ≠ 0 := denomTailUpperLower_ne_zero w h H hz_Δ
  have hlInf_at : (lInfSeries w).evalAt z = lInfFun w z := (lInfFun_eqOn_ball w hz).symm
  have h_ge : ∀ k : ℕ, H ≤ k →
      kUpperLowerFun w h H k z = (kUpperLowerSeries w h H k).evalAt z := fun k hk ↦ by
    have hdisc_k := kUpperLowerSeries_onOpenDisc_rho w h H k
    have hdisc_inf := lInfSeries_onOpenDisc_rho w
    have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
    have h1 : ((1 - (X : PowerSeries ℝ) ^ w.b) : PowerSeries ℝ).OnOpenDisc (rho w) :=
      onOpenDisc_one.sub (hX.pow w.b)
    have h2 : ((1 - (X : PowerSeries ℝ) ^ (w.b + w.c) -
        (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * lInfSeries w)) :
        PowerSeries ℝ).OnOpenDisc (rho w) :=
      (onOpenDisc_one.sub (hX.pow (w.b + w.c))).sub (((hX.pow w.d).mul hdisc_inf).smul 2)
    have htail := kUpperLowerSeries_tail_eq w h hk
    have h2_rw : (2 : PowerSeries ℝ) * (X : PowerSeries ℝ) ^ w.d * lInfSeries w =
        (2 : ℝ) • ((X : PowerSeries ℝ) ^ w.d * lInfSeries w) := by
      rw [smul_eq_C_mul, map_ofNat]; ring
    rw [h2_rw] at htail
    have hev := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) htail
    rw [OnOpenDisc.evalAt_mul (h1.mul h2) hdisc_k hz_norm,
      OnOpenDisc.evalAt_mul h1 h2 hz_norm,
      onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow w.b) hz_norm, evalAt_one,
      onOpenDisc_evalAt_pow hX w.b hz_norm,
      onOpenDisc_evalAt_sub (onOpenDisc_one.sub (hX.pow (w.b + w.c)))
        (((hX.pow w.d).mul hdisc_inf).smul 2) hz_norm,
      onOpenDisc_evalAt_sub onOpenDisc_one (hX.pow (w.b + w.c)) hz_norm, evalAt_one,
      onOpenDisc_evalAt_pow hX (w.b + w.c) hz_norm,
      OnOpenDisc.evalAt_smul ((hX.pow w.d).mul hdisc_inf) 2 hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.d) hdisc_inf hz_norm,
      onOpenDisc_evalAt_pow hX w.d hz_norm,
      onOpenDisc_evalAt_pow hX (w.a + w.b * k) hz_norm, evalAt_X, hlInf_at] at hev
    simp only [Complex.real_smul, Complex.ofReal_ofNat] at hev
    have hden_eq : (1 - z ^ (w.b + w.c) - 2 * (z ^ w.d * lInfFun w z)) =
        denomTailUpperLower w z := by rw [denomTailUpperLower_def]; ring
    rw [hden_eq] at hev
    simp only [kUpperLowerFun, hk, ↓reduceIte]
    rw [div_eq_iff (mul_ne_zero h1b ht)]
    linear_combination -hev
  have hstep_ser : ∀ k : ℕ, k < H →
      denomUpperLower w h k z * (kUpperLowerSeries w h H k).evalAt z =
        z ^ (w.a + w.b * k) / (1 - z ^ w.b) +
          z ^ w.c * (kUpperLowerSeries w h H (k + 1)).evalAt z := fun k hk ↦ by
    have hdisc_k := kUpperLowerSeries_onOpenDisc_rho w h H k
    have hdisc_k1 := kUpperLowerSeries_onOpenDisc_rho w h H (k + 1)
    have hdisc_inf := lInfSeries_onOpenDisc_rho w
    have hdisc_kb := (kBoundedSeries_onOpenDisc_rho w h k).mono le_rfl
    have hdisc_ul : (lUpperLowerSeries w h H k).OnOpenDisc (rho w) := by
      rw [lUpperLowerSeries_eq_of_lt w hk]
      exact hdisc_inf.sub hdisc_kb
    have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
    have hvar : (varTailSeries w k).OnOpenDisc (rho w) :=
      (varTailSeries_onOpenDisc w k).mono (rho_lt_one w).le
    have hev := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (kUpperLowerSeries_eq w h H k)
    rw [OnOpenDisc.evalAt_add ((hvar.add ((hX.pow w.c).mul hdisc_k1)).add
          (((hX.pow w.d).mul hdisc_k).mul hdisc_inf))
        (((hX.pow w.d).mul hdisc_k).mul hdisc_ul) hz_norm,
      OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hdisc_k1))
        (((hX.pow w.d).mul hdisc_k).mul hdisc_inf) hz_norm,
      OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hdisc_k1) hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.c) hdisc_k1 hz_norm,
      OnOpenDisc.evalAt_mul ((hX.pow w.d).mul hdisc_k) hdisc_inf hz_norm,
      OnOpenDisc.evalAt_mul ((hX.pow w.d).mul hdisc_k) hdisc_ul hz_norm,
      OnOpenDisc.evalAt_mul (hX.pow w.d) hdisc_k hz_norm,
      onOpenDisc_evalAt_pow hX w.c hz_norm, onOpenDisc_evalAt_pow hX w.d hz_norm, evalAt_X,
      evalAt_varTailSeries w k hz_lt1, hlInf_at] at hev
    have hul_at : (lUpperLowerSeries w h H k).evalAt z =
        lInfFun w z - kBoundedFun w h k z := by
      rw [lUpperLowerSeries_eq_of_lt w hk, onOpenDisc_evalAt_sub hdisc_inf hdisc_kb hz_norm,
        hlInf_at, kBoundedFun_eqOn_ball w h k hz]
    rw [hul_at] at hev
    rw [denomUpperLower_def]
    linear_combination hev
  by_cases hm : H ≤ m
  · exact h_ge m hm
  · have hdown : ∀ d : ℕ, ∀ k : ℕ, k + d = H →
        kUpperLowerFun w h H k z = (kUpperLowerSeries w h H k).evalAt z := fun d ↦ by
      induction d with
      | zero => intro k hk; simp only [add_zero] at hk; subst hk; exact h_ge k (le_refl k)
      | succ d ih =>
        intro k hk
        have ih1 := ih (k + 1) (by omega)
        have hkH : k < H := by omega
        have hf := kUpperLowerFun_eq_step w h H k h1b hd ht hkH
        have hs := hstep_ser k hkH
        rw [ih1] at hf
        exact mul_left_cancel₀ (hd k hkH) (hf.trans hs.symm)
    exact hdown (H - m) m (by omega)

end Papers.arxiv_1509_06139


