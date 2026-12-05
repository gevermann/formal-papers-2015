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

public import Papers.arxiv_1509_06139.CharPoly

import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Open-Disc Convergence and Radius of `L_∞(z)`

This module establishes the convergence of `lInfSeries w` up to `rho w`:

1. **Partial sum bound at `ρ`**: `lInfSeries_partial_sum_le_aInf`, `lInfSeries_summable_rho`, and
   `lInfSeries_evalAt_rho_le_aInf`.
2. **Open-disc properties**: `rho_le_radius_lInfSeries`, `lInfSeries_onOpenDisc_rho`, and the
   analytic functional equation `lInfSeries_evalAt_eq` on `ball 0 (rho w)`.
3. **Boundary value and exact radius**: `lInfSeries_evalAt_rho` (`L_∞(ρ) = aInf w`) and
   `lInfSeries_radius` (`(lInfSeries w).radius = ENNReal.ofReal (rho w)`).

## Source correspondence

- Equation (2) analytic solution and convergence radius `ρ` (`arxiv_ver.tex:198-225`).
-/

public section

open Filter Asymptotics PowerSeries Complex
open scoped Topology

namespace Papers.arxiv_1509_06139

private lemma sum_range_antidiagonal_eq (f : ℕ → ℕ → ℝ) (M : ℕ) :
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

private lemma lInfSeries_partial_sum_le_aInf (w : SizeWeights) [hw : IsAdmissible w] (N : ℕ) :
    ∑ n ∈ Finset.range N, coeff n (lInfSeries w) * (rho w) ^ n ≤ aInf w := by
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have hvar_sum : HasSum (fun n : ℕ ↦ coeff n (varSeries w) * (rho w) ^ n)
      ((rho w) ^ w.a / (1 - (rho w) ^ w.b)) := by
    have h1 := (varSeries_onOpenDisc w).hasSum_evalAt (b := rho w)
      (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
    have hz : ‖(rho w : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
    have hev := evalAt_varSeries w hz
    rw [evalAt_complex_ofReal] at hev
    have hreal : (varSeries w).evalAt (rho w) = (rho w) ^ w.a / (1 - (rho w) ^ w.b) :=
      Complex.ofReal_inj.mp (by exact_mod_cast hev)
    simpa [smul_eq_mul, hreal] using h1
  have hcp := charPoly_rho w
  rw [charPoly_def] at hcp
  have h1b_ne : 1 - (rho w) ^ w.b ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))).ne'
  have hqd : (rho w) ^ w.a / (1 - (rho w) ^ w.b) +
      (rho w) ^ w.c * aInf w + (rho w) ^ w.d * (aInf w) ^ 2 = aInf w := by
    have h4 : 4 * (rho w) ^ (w.a + w.d) = (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) ^ 2 := by
      linarith
    have hvar_eq : (rho w) ^ w.a / (1 - (rho w) ^ w.b) =
        (1 - (rho w) ^ w.c) ^ 2 / (4 * (rho w) ^ w.d) := by
      rw [div_eq_div_iff h1b_ne (by positivity)]
      calc (rho w) ^ w.a * (4 * (rho w) ^ w.d) = 4 * (rho w) ^ (w.a + w.d) := by
            rw [pow_add]; ring
        _ = (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) ^ 2 := h4
        _ = (1 - (rho w) ^ w.c) ^ 2 * (1 - (rho w) ^ w.b) := mul_comm _ _
    rw [hvar_eq, aInf_def]
    field_simp [(pow_pos hr0 w.d).ne']
    ring
  induction N with
  | zero => simp [(aInf_pos w).le]
  | succ N ih =>
    let S := ∑ n ∈ Finset.range N, coeff n (lInfSeries w) * (rho w) ^ n
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg hr0.le n)
    have h1 : ∑ n ∈ Finset.range (N + 1), coeff n (varSeries w) * (rho w) ^ n ≤
        (rho w) ^ w.a / (1 - (rho w) ^ w.b) :=
      (Summable.sum_le_tsum (Finset.range (N + 1)) (fun k _ ↦
        mul_nonneg (coeff_nonneg _ k) (pow_nonneg hr0.le k)) hvar_sum.summable).trans_eq
        hvar_sum.tsum_eq
    have h2 : ∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.c * lInfSeries w) * (rho w) ^ n ≤
        (rho w) ^ w.c * S := by
      have hc_pos : 0 < w.c := hw.abs_pos
      let term : ℕ → ℝ := fun k ↦ (rho w) ^ w.c * (coeff k (lInfSeries w) * (rho w) ^ k)
      calc ∑ n ∈ Finset.range (N + 1),
              coeff n ((X : PowerSeries ℝ) ^ w.c * lInfSeries w) * (rho w) ^ n
          = ∑ n ∈ Finset.range (N + 1), if w.c ≤ n then term (n - w.c) else 0 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [coeff_X_pow_mul']
            split_ifs with hle
            · dsimp only [term]
              have hpow : (rho w) ^ n = (rho w) ^ w.c * (rho w) ^ (n - w.c) := by
                rw [← pow_add, Nat.add_sub_cancel' hle]
              rw [hpow]; ring
            · ring
        _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ w.c ≤ n), term (n - w.c) :=
            (Finset.sum_filter (fun n ↦ w.c ≤ n) (fun n ↦ term (n - w.c))).symm
        _ = ∑ k ∈ ((Finset.range (N + 1)).filter (fun n ↦ w.c ≤ n)).image (fun n ↦ n - w.c),
              term k :=
            (Finset.sum_image (f := term) (g := fun n ↦ n - w.c) fun n₁ hn₁ n₂ hn₂ heq ↦ by
              have h1 := (Finset.mem_filter.mp hn₁).2
              have h2 := (Finset.mem_filter.mp hn₂).2
              dsimp only at heq
              omega).symm
        _ ≤ ∑ k ∈ Finset.range N, term k :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
              rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
              have hn1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
              have hn2 := (Finset.mem_filter.mp hn).2
              exact Finset.mem_range.mpr (by omega))
              fun k _ _ ↦ mul_nonneg (pow_nonneg hr0.le w.c)
                (mul_nonneg (coeff_nonneg _ k) (pow_nonneg hr0.le k))
        _ = (rho w) ^ w.c * S := by dsimp only [term]; rw [← Finset.mul_sum]
    have h3 : ∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w) ^ 2) * (rho w) ^ n ≤
        (rho w) ^ w.d * S ^ 2 := by
      let f : ℕ → ℕ → ℝ := fun i j ↦
        (coeff i (lInfSeries w) * (rho w) ^ i) * (coeff j (lInfSeries w) * (rho w) ^ j)
      have hf_nn : ∀ i j, 0 ≤ f i j := fun i j ↦
        mul_nonneg (mul_nonneg (coeff_nonneg _ i) (pow_nonneg hr0.le i))
          (mul_nonneg (coeff_nonneg _ j) (pow_nonneg hr0.le j))
      have hterm : ∀ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w) ^ 2) * (rho w) ^ n =
            (rho w) ^ w.d * (if w.d ≤ n then
              ∑ ij ∈ Finset.antidiagonal (n - w.d), f ij.1 ij.2 else 0) := by
        intro n _
        rw [coeff_X_pow_mul']
        split_ifs with hdn
        · rw [sq, coeff_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hadd := Finset.mem_antidiagonal.mp hij
          dsimp only [f]
          rw [show n = w.d + (ij.1 + ij.2) by omega, pow_add, pow_add]; ring
        · ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le w.d)
      have hsplit : (∑ n ∈ Finset.range (N + 1),
          if w.d ≤ n then ∑ ij ∈ Finset.antidiagonal (n - w.d), f ij.1 ij.2 else 0) =
          ∑ k ∈ Finset.range (N + 1 - w.d), ∑ ij ∈ Finset.antidiagonal k, f ij.1 ij.2 := by
        by_cases hdN : w.d ≤ N
        · rw [show N + 1 - w.d = (N + 1) - w.d by omega, ← Finset.sum_filter]
          refine Finset.sum_bij (fun n _ ↦ n - w.d)
            (fun n hn ↦ Finset.mem_range.mpr (by
              have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
              have := (Finset.mem_filter.mp hn).2; omega))
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by
              have := (Finset.mem_filter.mp hn₁).2
              have := (Finset.mem_filter.mp hn₂).2; omega)
            (fun k hk ↦ ⟨k + w.d, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
                Nat.le_add_left _ _⟩, Nat.add_sub_cancel k w.d⟩)
            (fun _ _ ↦ rfl)
        · have h0 : N + 1 - w.d = 0 := by omega
          rw [h0, Finset.range_zero, Finset.sum_empty]
          exact Finset.sum_eq_zero fun n hn ↦ by
            split_ifs
            · have := Finset.mem_range.mp hn; omega
            · rfl
      rw [hsplit, sum_range_antidiagonal_eq, show S ^ 2 =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j by
        dsimp only [S]; rw [sq, Finset.sum_mul_sum]]
      rcases Nat.eq_zero_or_pos w.d with hd0 | hdpos
      · have ha : 0 < w.a := by have := hw.add_pos; omega
        have hc0 : coeff 0 (lInfSeries w) = 0 := coeff_zero_lInfSeries_of_a_pos ha
        have hf0l : ∀ j, f 0 j = 0 := fun j ↦ by
          dsimp only [f]; rw [hc0, zero_mul, zero_mul]
        have hf0r : ∀ i, f i 0 = 0 := fun i ↦ by
          dsimp only [f]; rw [hc0, zero_mul, mul_zero]
        rw [hd0, Nat.sub_zero, Finset.sum_range_succ _ N, show N + 1 - N = 1 by omega,
          Finset.sum_range_one, hf0r N, add_zero]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rcases eq_or_ne i 0 with rfl | hi0
        · simp only [hf0l, Finset.sum_const_zero, le_refl]
        · have hiN : i < N := Finset.mem_range.mp hi
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ hf_nn _ _
      · have hsub1 : (∑ i ∈ Finset.range (N + 1 - w.d),
            ∑ j ∈ Finset.range (N + 1 - w.d - i), f i j) ≤
            ∑ i ∈ Finset.range (N + 1 - w.d), ∑ j ∈ Finset.range N, f i j :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ hf_nn _ _
        have hsub2 : (∑ i ∈ Finset.range (N + 1 - w.d), ∑ j ∈ Finset.range N, f i j) ≤
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
        exact hsub1.trans hsub2
    have hsum_eq : ∑ n ∈ Finset.range (N + 1), coeff n (lInfSeries w) * (rho w) ^ n =
        (∑ n ∈ Finset.range (N + 1), coeff n (varSeries w) * (rho w) ^ n) +
        (∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.c * lInfSeries w) * (rho w) ^ n) +
        (∑ n ∈ Finset.range (N + 1),
          coeff n ((X : PowerSeries ℝ) ^ w.d * (lInfSeries w) ^ 2) * (rho w) ^ n) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have heq := congrArg (coeff n) (lInfSeries_eq w)
      rw [map_add, map_add] at heq
      rw [heq]; ring
    have hmono : (rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * S +
        (rho w) ^ w.d * S ^ 2 ≤ aInf w := by
      rw [← hqd]
      have hsq : S ^ 2 ≤ (aInf w) ^ 2 := pow_le_pow_left₀ hS_nn ih 2
      gcongr
    linarith

theorem lInfSeries_summable_rho (w : SizeWeights) [IsAdmissible w] :
    Summable (fun n : ℕ ↦ coeff n (lInfSeries w) * (rho w) ^ n) :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (coeff_nonneg _ n) (pow_nonneg (rho_pos w).le n))
    (lInfSeries_partial_sum_le_aInf w)

theorem lInfSeries_evalAt_rho_le_aInf (w : SizeWeights) [IsAdmissible w] :
    (lInfSeries w).evalAt (rho w) ≤ aInf w := by
  rw [evalAt_def]
  exact Summable.tsum_le_of_sum_range_le (lInfSeries_summable_rho w)
    (lInfSeries_partial_sum_le_aInf w)

theorem rho_le_radius_lInfSeries (w : SizeWeights) [IsAdmissible w] :
    ENNReal.ofReal (rho w) ≤ (lInfSeries w).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (rho_pos w).le]
  refine le_radius_of_bound (aInf w) (r := ⟨rho w, (rho_pos w).le⟩) fun n ↦ ?_
  rw [Real.norm_of_nonneg (coeff_nonneg _ n)]
  have h1 := (lInfSeries_summable_rho w).le_tsum n fun m _ ↦
    mul_nonneg (coeff_nonneg _ m) (pow_nonneg (rho_pos w).le m)
  exact h1.trans (by simpa [evalAt_def] using lInfSeries_evalAt_rho_le_aInf w)

theorem lInfSeries_onOpenDisc_rho (w : SizeWeights) [IsAdmissible w] :
    (lInfSeries w).OnOpenDisc (rho w) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hrr
  exact isRestricted_of_lt_radius <| by
    rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hr0.le, ← ENNReal.ofReal_eq_coe_nnreal hr0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (rho_pos w)).mpr hrr).trans_le
      (rho_le_radius_lInfSeries w)

theorem lInfSeries_evalAt_eq (w : SizeWeights) [hw : IsAdmissible w] {z : ℂ} (hz : ‖z‖ < rho w) :
    (lInfSeries w).evalAt z =
      z ^ w.a / (1 - z ^ w.b) + z ^ w.c * (lInfSeries w).evalAt z +
        z ^ w.d * ((lInfSeries w).evalAt z) ^ 2 := by
  have hdisc := lInfSeries_onOpenDisc_rho w
  have hz1 : ‖z‖ < 1 := hz.trans (rho_lt_one w)
  have hvar : (varSeries w).OnOpenDisc (rho w) := (varSeries_onOpenDisc w).mono (rho_lt_one w).le
  have hX : (X : PowerSeries ℝ).OnOpenDisc (rho w) := onOpenDisc_X
  have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt z) (lInfSeries_eq w)
  rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hdisc)) ((hX.pow w.d).mul (hdisc.pow 2)) hz,
    OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hdisc) hz,
    OnOpenDisc.evalAt_mul (hX.pow w.c) hdisc hz,
    OnOpenDisc.evalAt_mul (hX.pow w.d) (hdisc.pow 2) hz,
    onOpenDisc_evalAt_pow hX w.c hz, onOpenDisc_evalAt_pow hX w.d hz,
    onOpenDisc_evalAt_pow hdisc 2 hz, evalAt_X, evalAt_varSeries w hz1] at h1
  exact h1

theorem lInfSeries_evalAt_rho (w : SizeWeights) [hw : IsAdmissible w] :
    (lInfSeries w).evalAt (rho w) = aInf w := by
  have hr0 := rho_pos w
  have hr1 := rho_lt_one w
  have ht : Tendsto (fun x : ℝ ↦ (lInfSeries w).evalAt x) (𝓝[<] (rho w))
      (𝓝 ((lInfSeries w).evalAt (rho w))) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ∑' n, coeff n (lInfSeries w) * x ^ n)
        (Set.Icc 0 (rho w)) := by
      refine continuousOn_tsum (fun n ↦ by fun_prop) (lInfSeries_summable_rho w) fun n x hx ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (coeff_nonneg _ n) (pow_nonneg hx.1 n))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (coeff_nonneg _ n)
    have hmem : Set.Icc (0 : ℝ) (rho w) ∈ 𝓝[<] (rho w) := Icc_mem_nhdsLT hr0
    have ht1 := (hcont.continuousWithinAt ⟨hr0.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr hmem)
    simpa only [evalAt_def, smul_eq_mul] using ht1
  have hqd_eval : ∀ᶠ x in 𝓝[<] (rho w),
      (lInfSeries w).evalAt x =
        x ^ w.a / (1 - x ^ w.b) + x ^ w.c * (lInfSeries w).evalAt x +
          x ^ w.d * ((lInfSeries w).evalAt x) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT hr0] with x hx
    have hxc : ‖(x : ℂ)‖ < rho w := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
    have heq := lInfSeries_evalAt_eq w hxc
    rw [evalAt_complex_ofReal] at heq
    exact Complex.ofReal_inj.mp (by exact_mod_cast heq)
  have h1b_ne : 1 - (rho w) ^ w.b ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.ne_of_gt hw.succ_pos))).ne'
  have hrhs : Tendsto (fun x : ℝ ↦ x ^ w.a / (1 - x ^ w.b) + x ^ w.c * (lInfSeries w).evalAt x +
      x ^ w.d * ((lInfSeries w).evalAt x) ^ 2) (𝓝[<] (rho w))
      (𝓝 ((rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * (lInfSeries w).evalAt (rho w) +
        (rho w) ^ w.d * ((lInfSeries w).evalAt (rho w)) ^ 2)) := by
    have hpol : ContinuousAt (fun x : ℝ ↦ x ^ w.a / (1 - x ^ w.b)) (rho w) :=
      (continuousAt_id.pow w.a).div (continuousAt_const.sub (continuousAt_id.pow w.b)) h1b_ne
    exact ((hpol.tendsto.mono_left nhdsWithin_le_nhds).add
      ((continuousAt_id.pow w.c).tendsto.mono_left nhdsWithin_le_nhds |>.mul ht)).add
      ((continuousAt_id.pow w.d).tendsto.mono_left nhdsWithin_le_nhds |>.mul (ht.pow 2))
  have h_eq : (lInfSeries w).evalAt (rho w) =
      (rho w) ^ w.a / (1 - (rho w) ^ w.b) + (rho w) ^ w.c * (lInfSeries w).evalAt (rho w) +
        (rho w) ^ w.d * ((lInfSeries w).evalAt (rho w)) ^ 2 :=
    tendsto_nhds_unique (ht.congr' hqd_eval) hrhs
  have hcp := charPoly_rho w
  rw [charPoly_def] at hcp
  have hvar_eq : (rho w) ^ w.a / (1 - (rho w) ^ w.b) =
      (1 - (rho w) ^ w.c) ^ 2 / (4 * (rho w) ^ w.d) := by
    rw [div_eq_div_iff h1b_ne (by positivity)]
    have h4 : 4 * (rho w) ^ (w.a + w.d) = (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) ^ 2 := by
      linarith
    calc (rho w) ^ w.a * (4 * (rho w) ^ w.d) = 4 * (rho w) ^ (w.a + w.d) := by
          rw [pow_add]; ring
      _ = (1 - (rho w) ^ w.b) * (1 - (rho w) ^ w.c) ^ 2 := h4
      _ = (1 - (rho w) ^ w.c) ^ 2 * (1 - (rho w) ^ w.b) := mul_comm _ _
  have hsq : ((lInfSeries w).evalAt (rho w) - aInf w) ^ 2 = 0 := by
    have h1 : (rho w) ^ w.d * ((lInfSeries w).evalAt (rho w) - aInf w) ^ 2 = 0 := by
      rw [aInf_def]
      have hdiff : (rho w) ^ w.a / (1 - (rho w) ^ w.b) +
          (rho w) ^ w.c * (lInfSeries w).evalAt (rho w) +
          (rho w) ^ w.d * ((lInfSeries w).evalAt (rho w)) ^ 2 -
          (lInfSeries w).evalAt (rho w) = 0 := by linarith
      rw [hvar_eq] at hdiff
      field_simp [(pow_pos hr0 w.d).ne'] at hdiff ⊢
      linarith
    exact (mul_eq_zero.mp h1).resolve_left (pow_pos hr0 w.d).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem lInfSeries_radius (w : SizeWeights) [hw : IsAdmissible w] :
    (lInfSeries w).radius = ENNReal.ofReal (rho w) := by
  refine le_antisymm ?_ (rho_le_radius_lInfSeries w)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hρr, hr1, hr_rad⟩ :
      ∃ r : ℝ, rho w < r ∧ r < 1 ∧ ENNReal.ofReal r < (lInfSeries w).radius := by
    have hmin : ENNReal.ofReal (rho w) < min (ENNReal.ofReal 1) (lInfSeries w).radius :=
      lt_min ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (rho_lt_one w)) hlt
    obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hmin
    have hlt_min := lt_min_iff.mp hq2
    refine ⟨(q : ℝ), ?_, ?_, ?_⟩
    · rw [ENNReal.ofReal_eq_coe_nnreal (rho_pos w).le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
        at hq1
      exact hq1
    · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt_min
      exact hlt_min.1
    · rw [ENNReal.ofReal_coe_nnreal]; exact hlt_min.2
  have hdisc_r : (lInfSeries w).OnOpenDisc r := by
    rw [PowerSeries.onOpenDisc_iff]
    intro s hs0 hsr
    exact isRestricted_of_lt_radius <| by
      rw [eNorm_eq_nnNorm, Real.nnNorm_of_nonneg hs0.le, ← ENNReal.ofReal_eq_coe_nnreal hs0.le]
      exact ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsr)).mpr hsr).trans hr_rad
  obtain ⟨x, hxρ, hxr⟩ := exists_between hρr
  have hx0 : 0 < x := (rho_pos w).trans hxρ
  have hx1 : x < 1 := hxr.trans hr1
  have hxc : ‖(x : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hxr
  have hxc1 : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
  have hvar : (varSeries w).OnOpenDisc r := (varSeries_onOpenDisc w).mono hr1.le
  have hX : (X : PowerSeries ℝ).OnOpenDisc r := onOpenDisc_X
  have h1 := congrArg (fun f : PowerSeries ℝ ↦ f.evalAt (x : ℂ)) (lInfSeries_eq w)
  rw [OnOpenDisc.evalAt_add (hvar.add ((hX.pow w.c).mul hdisc_r))
      ((hX.pow w.d).mul (hdisc_r.pow 2)) hxc,
    OnOpenDisc.evalAt_add hvar ((hX.pow w.c).mul hdisc_r) hxc,
    OnOpenDisc.evalAt_mul (hX.pow w.c) hdisc_r hxc,
    OnOpenDisc.evalAt_mul (hX.pow w.d) (hdisc_r.pow 2) hxc,
    onOpenDisc_evalAt_pow hX w.c hxc, onOpenDisc_evalAt_pow hX w.d hxc,
    onOpenDisc_evalAt_pow hdisc_r 2 hxc, evalAt_X, evalAt_varSeries w hxc1] at h1
  rw [evalAt_complex_ofReal] at h1
  have hreal : (lInfSeries w).evalAt x =
      x ^ w.a / (1 - x ^ w.b) + x ^ w.c * (lInfSeries w).evalAt x +
        x ^ w.d * ((lInfSeries w).evalAt x) ^ 2 :=
    Complex.ofReal_inj.mp (by exact_mod_cast h1)
  have h1b : 0 < 1 - x ^ w.b := sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (Nat.ne_of_gt hw.succ_pos))
  have hsq : (1 - x ^ w.c - 2 * x ^ w.d * (lInfSeries w).evalAt x) ^ 2 =
      charPoly w x / (1 - x ^ w.b) := by
    rw [charPoly_def, pow_add, eq_div_iff h1b.ne']
    have hdiff : x ^ w.a / (1 - x ^ w.b) + x ^ w.c * (lInfSeries w).evalAt x +
        x ^ w.d * ((lInfSeries w).evalAt x) ^ 2 - (lInfSeries w).evalAt x = 0 := by linarith
    have hdiff' : x ^ w.a + x ^ w.c * (lInfSeries w).evalAt x * (1 - x ^ w.b) +
        x ^ w.d * ((lInfSeries w).evalAt x) ^ 2 * (1 - x ^ w.b) -
        (lInfSeries w).evalAt x * (1 - x ^ w.b) = 0 := by
      have hmul := congrArg (· * (1 - x ^ w.b)) hdiff
      rw [zero_mul, sub_mul, add_mul, add_mul, div_mul_cancel₀ _ h1b.ne'] at hmul
      exact hmul
    calc (1 - x ^ w.c - 2 * x ^ w.d * (lInfSeries w).evalAt x) ^ 2 * (1 - x ^ w.b)
        = (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 - 4 * (x ^ w.a * x ^ w.d) +
            4 * x ^ w.d * (x ^ w.a + x ^ w.c * (lInfSeries w).evalAt x * (1 - x ^ w.b) +
              x ^ w.d * ((lInfSeries w).evalAt x) ^ 2 * (1 - x ^ w.b) -
              (lInfSeries w).evalAt x * (1 - x ^ w.b)) := by ring
      _ = (1 - x ^ w.b) * (1 - x ^ w.c) ^ 2 - 4 * (x ^ w.a * x ^ w.d) := by
            rw [hdiff', mul_zero, add_zero]
  have hneg := div_neg_of_neg_of_pos (charPoly_neg_of_rho_lt hxρ hx1.le) h1b
  linarith [sq_nonneg (1 - x ^ w.c - 2 * x ^ w.d * (lInfSeries w).evalAt x)]

end Papers.arxiv_1509_06139
