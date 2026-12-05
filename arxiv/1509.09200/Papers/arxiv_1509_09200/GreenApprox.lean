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
# Green's $L^\infty$-Bounded Approximation Lemma (Section 2)

Formalizes Section 2 (Theorem 2.1, `\label{Green1}`) of Sean Prendiville's
*Four variants of the Fourier-analytic transference principle* (`arXiv:1509.09200v1`),
proved in Lean with standard Lean axioms strictly inside `namespace Papers.arxiv_1509_09200`:

- `Papers.arxiv_1509_09200.greenBoundedApprox`: given any `0 ≤ f ≤ ν` where `ν` is a
  quantitative majorant on `[N]` (`1 ≤ N`) having Fourier decay of level `θ ∈ (0, 1)` and a
  restriction estimate at exponent `p > 0` with constant `C_R`, there exists `0 ≤ g ≤ K 1_{[N]}`
  satisfying `‖\hat{f} - \hat{g}‖_∞ ≤ C (log θ⁻¹)^(-1/(p+2)) N`.

The proof convolves `f` twice with the normalized Bohr average `σ = bohrAvg N S ε` over the large
spectrum `S = largeSpectrum f (ε ‖ν‖₁)`, truncates `g₀ = (f * σ) * σ` to `[N]`, controls the
pointwise upper bound by Fourier inversion, Fourier decay, and Parseval's identity, and controls
the `[N]`-truncation tail via shifted discrete Fejér tent kernels.

## Main declarations

- `Papers.arxiv_1509_09200.greenBoundedApprox`

## Source correspondence

`BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- Section 2 (`\label{Green1}`, lines 281–378): `greenBoundedApprox` (Theorem 2.1)
-/

public section

namespace Papers.arxiv_1509_09200

open Finset
open scoped BigOperators Pointwise

/-! ### Auxiliary Convolution and Pointwise Bounds -/

private lemma support_intConv_of {f₁ f₂ : ℤ → ℝ} {S₁ S₂ : Finset ℤ}
    (hf₁ : ∀ m ∉ S₁, f₁ m = 0) (hf₂ : ∀ m ∉ S₂, f₂ m = 0) :
    ∀ m ∉ S₁ + S₂, Int.intConv f₁ f₂ m = 0 := fun _ hm ↦ by
  by_contra hne; exact hm (Int.support_intConv_subset hf₁ hf₂ hne)

private lemma intConv_comm (f₁ f₂ : ℤ → ℝ) (n : ℤ) :
    Int.intConv f₁ f₂ n = Int.intConv f₂ f₁ n := by
  rw [Int.intConv_def, Int.intConv_def, ← (Equiv.subLeft n).tsum_eq]
  congr 1 with k
  change f₁ (n - k) * f₂ (n - (n - k)) = f₂ k * f₁ (n - k)
  rw [sub_sub_cancel, mul_comm]

private lemma intConv_add_left {f₁ f₂ : ℤ → ℝ} {S : Finset ℤ}
    (hf₁ : ∀ m ∉ S, f₁ m = 0) (hf₂ : ∀ m ∉ S, f₂ m = 0) (g : ℤ → ℝ) (n : ℤ) :
    Int.intConv (f₁ + f₂) g n = Int.intConv f₁ g n + Int.intConv f₂ g n := by
  have hsum : ∀ m ∉ S, (f₁ + f₂) m = 0 := fun m hm ↦ by simp [hf₁ m hm, hf₂ m hm]
  rw [Int.intConv_eq_sum hsum, Int.intConv_eq_sum hf₁, Int.intConv_eq_sum hf₂,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ add_mul (f₁ m) (f₂ m) (g (n - m))

private lemma intConv_le_intConv_left {f₁ f₂ : ℤ → ℝ} {S : Finset ℤ}
    (hf₁ : ∀ m ∉ S, f₁ m = 0) (hf₂ : ∀ m ∉ S, f₂ m = 0) (hle : ∀ m, f₁ m ≤ f₂ m)
    {g : ℤ → ℝ} (hg : ∀ m, 0 ≤ g m) (n : ℤ) :
    Int.intConv f₁ g n ≤ Int.intConv f₂ g n := by
  rw [Int.intConv_eq_sum hf₁, Int.intConv_eq_sum hf₂]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hle m) (hg (n - m))

private lemma intConv_le_one_of_le_one {a σ : ℤ → ℝ} {B : Finset ℤ}
    (ha : ∀ m, a m ≤ 1) (hσ_supp : ∀ m ∉ B, σ m = 0) (hσ_nn : ∀ m, 0 ≤ σ m)
    (hσ_sum : (∑' m : ℤ, σ m) = 1) (n : ℤ) :
    Int.intConv a σ n ≤ 1 := by
  rw [intConv_comm, Int.intConv_eq_sum hσ_supp]
  calc ∑ m ∈ B, σ m * a (n - m)
      ≤ ∑ m ∈ B, σ m * 1 :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (ha (n - m)) (hσ_nn m)
    _ = ∑' m : ℤ, σ m := by simp [tsum_eq_sum hσ_supp]
    _ = 1 := hσ_sum

private lemma abs_intConv_le_integral {a b : ℤ → ℝ} {S_a S_b : Finset ℤ}
    (ha : ∀ m ∉ S_a, a m = 0) (hb : ∀ m ∉ S_b, b m = 0) {g : _root_.AddCircle (1 : ℝ) → ℝ}
    (hg_cont : Continuous g)
    (hg : ∀ α, ‖Int.realFourierTransform a α * Int.realFourierTransform b α‖ ≤ g α) (n : ℤ) :
    |Int.intConv a b n| ≤
      ∫ α : _root_.AddCircle (1 : ℝ), g α ∂_root_.AddCircle.haarAddCircle := by
  have hab := support_intConv_of ha hb
  let F : _root_.AddCircle (1 : ℝ) → ℂ := fun α ↦
    Int.realFourierTransform (Int.intConv a b) α * fourier (T := (1 : ℝ)) (-n) α
  have hinv : ((Int.intConv a b n : ℝ) : ℂ) =
      ∫ α : _root_.AddCircle (1 : ℝ), F α ∂_root_.AddCircle.haarAddCircle :=
    (Int.integral_realFourierTransform_mul_fourier_neg hab n).symm
  have hF_norm : ∀ α, ‖F α‖ ≤ g α := fun α ↦ by
    have hF_eq : ‖F α‖ = ‖Int.realFourierTransform a α * Int.realFourierTransform b α‖ := by
      calc ‖F α‖
          = ‖Int.realFourierTransform (Int.intConv a b) α‖ *
              ‖fourier (T := (1 : ℝ)) (-n) α‖ := norm_mul _ _
        _ = ‖Int.realFourierTransform a α * Int.realFourierTransform b α‖ * 1 := by
            rw [Int.realFourierTransform_intConv ha hb α, fourier_apply, Circle.norm_coe]
        _ = ‖Int.realFourierTransform a α * Int.realFourierTransform b α‖ := mul_one _
    exact hF_eq.le.trans (hg α)
  have hF_int : MeasureTheory.Integrable (fun α ↦ ‖F α‖) _root_.AddCircle.haarAddCircle :=
    ((Int.continuous_realFourierTransform hab).mul
      (fourier (T := (1 : ℝ)) (-n)).continuous).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hg_int : MeasureTheory.Integrable g _root_.AddCircle.haarAddCircle :=
    hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc |Int.intConv a b n|
      = ‖((Int.intConv a b n : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∫ α : _root_.AddCircle (1 : ℝ), F α ∂_root_.AddCircle.haarAddCircle‖ := by rw [hinv]
    _ ≤ ∫ α : _root_.AddCircle (1 : ℝ), ‖F α‖ ∂_root_.AddCircle.haarAddCircle :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α : _root_.AddCircle (1 : ℝ), g α ∂_root_.AddCircle.haarAddCircle :=
        MeasureTheory.integral_mono hF_int hg_int hF_norm

private lemma abs_intConv_intConv_le {d σ : ℤ → ℝ} {S_d B : Finset ℤ}
    (hd : ∀ m ∉ S_d, d m = 0) (hσ : ∀ m ∉ B, σ m = 0) {R : ℝ}
    (hd_norm : Int.realFourierSupNorm d ≤ R) (n : ℤ) :
    |Int.intConv (Int.intConv d σ) σ n| ≤ R * ∑' m : ℤ, σ m ^ 2 := by
  have hd1 := support_intConv_of hd hσ
  have hcont : Continuous fun α : _root_.AddCircle (1 : ℝ) ↦
      R * ‖Int.realFourierTransform σ α‖ ^ 2 :=
    continuous_const.mul ((Int.continuous_realFourierTransform hσ).norm.pow 2)
  have hbound := abs_intConv_le_integral hd1 hσ hcont
    (fun α ↦ by
      rw [Int.realFourierTransform_intConv hd hσ α, mul_assoc, ← sq, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        ((Int.norm_realFourierTransform_le_realFourierSupNorm d α).trans hd_norm) (sq_nonneg _))
    n
  rw [MeasureTheory.integral_const_mul, Int.integral_norm_realFourierTransform_sq hσ] at hbound
  exact hbound

private lemma conv_conv_bohr_nonneg_and_le_majorant {N : ℕ} {ν f : ℤ → ℝ}
    (hν : Int.IsMajorant N ν) (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) (ε : ℝ) (n : ℤ) :
    let S := largeSpectrum f (ε * ∑' m : ℤ, ν m)
    let σ := bohrAvg N S ε
    0 ≤ Int.intConv (Int.intConv f σ) σ n ∧
      Int.intConv (Int.intConv f σ) σ n ≤ Int.intConv (Int.intConv ν σ) σ n := by
  intro S σ
  have hν_supp : ∀ m ∉ Int.intervalIcc N, ν m = 0 := (Int.isMajorant_iff.mp hν).2.1
  have hf_supp : ∀ m ∉ Int.intervalIcc N, f m = 0 := fun m hm ↦
    le_antisymm ((hfν m).trans (hν_supp m hm).le) (hf0 m)
  have hσ_supp := bohrAvg_support N S ε
  have hσ_nn := bohrAvg_nonneg N S ε
  refine ⟨Int.intConv_nonneg (fun m ↦ Int.intConv_nonneg hf0 hσ_nn m) hσ_nn n, ?_⟩
  refine intConv_le_intConv_left (support_intConv_of hf_supp hσ_supp)
    (support_intConv_of hν_supp hσ_supp) ?_ hσ_nn n
  exact fun m ↦ intConv_le_intConv_left hf_supp hν_supp hfν hσ_nn m

private lemma conv_conv_bohr_majorant_decomp {N : ℕ} {ν : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) (n : ℤ) :
    let σ := bohrAvg N S ε
    Int.intConv (Int.intConv ν σ) σ n =
      Int.intConv (Int.intConv (Int.intervalIndicator N) σ) σ n +
        Int.intConv (Int.intConv (ν - Int.intervalIndicator N) σ) σ n := by
  intro σ
  have h1_supp : ∀ m ∉ Int.intervalIcc N, Int.intervalIndicator N m = 0 :=
    fun _ ↦ Int.intervalIndicator_of_notMem
  have hν_supp : ∀ m ∉ Int.intervalIcc N, ν m = 0 := (Int.isMajorant_iff.mp hν).2.1
  have hdiff_supp : ∀ m ∉ Int.intervalIcc N, (ν - Int.intervalIndicator N) m = 0 :=
    fun m hm ↦ by simp [hν_supp m hm, h1_supp m hm]
  have hdecomp : ν = Int.intervalIndicator N + (ν - Int.intervalIndicator N) := by ext m; simp
  have hσ_supp := bohrAvg_support N S ε
  have hinner : Int.intConv ν σ =
      Int.intConv (Int.intervalIndicator N) σ + Int.intConv (ν - Int.intervalIndicator N) σ := by
    ext m; conv_lhs => rw [hdecomp]
    exact intConv_add_left h1_supp hdiff_supp σ m
  rw [hinner]
  exact intConv_add_left (support_intConv_of h1_supp hσ_supp)
    (support_intConv_of hdiff_supp hσ_supp) σ n

private lemma conv_conv_bohr_le_two {N : ℕ} {ν f : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) {θ ε : ℝ}
    (hdec : Int.HasFourierDecay N ν θ) (hε : 0 ≤ ε)
    (hcard : θ * (N : ℝ) ≤ #(bohrSet N (largeSpectrum f (ε * ∑' m : ℤ, ν m)) ε)) (n : ℤ) :
    let S := largeSpectrum f (ε * ∑' m : ℤ, ν m)
    let σ := bohrAvg N S ε
    Int.intConv (Int.intConv f σ) σ n ≤ 2 := by
  intro S σ
  have hle := (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).2
  rw [conv_conv_bohr_majorant_decomp hν S ε n] at hle
  have hσ_supp := bohrAvg_support N S ε
  have hσ_nn := bohrAvg_nonneg N S ε
  have hσ_sum := tsum_bohrAvg N S hε
  have h1σ_le : ∀ m, Int.intConv (Int.intervalIndicator N) σ m ≤ 1 := fun m ↦
    intConv_le_one_of_le_one (Int.intervalIndicator_le_one N) hσ_supp hσ_nn hσ_sum m
  have h1σσ_le : Int.intConv (Int.intConv (Int.intervalIndicator N) σ) σ n ≤ 1 :=
    intConv_le_one_of_le_one h1σ_le hσ_supp hσ_nn hσ_sum n
  have h1_supp : ∀ m ∉ Int.intervalIcc N, Int.intervalIndicator N m = 0 :=
    fun _ ↦ Int.intervalIndicator_of_notMem
  have hν_supp : ∀ m ∉ Int.intervalIcc N, ν m = 0 := (Int.isMajorant_iff.mp hν).2.1
  have hdiff_supp : ∀ m ∉ Int.intervalIcc N, (ν - Int.intervalIndicator N) m = 0 :=
    fun m hm ↦ by simp [hν_supp m hm, h1_supp m hm]
  have hB_pos : (0 : ℝ) < #(bohrSet N S ε) := Nat.cast_pos.mpr (card_bohrSet_pos N S hε)
  have hσ_l2 : ∑' m : ℤ, σ m ^ 2 = (#(bohrSet N S ε) : ℝ)⁻¹ := by
    rw [tsum_eq_sum (s := bohrSet N S ε) fun m hm ↦ sq_eq_zero_iff.mpr (hσ_supp m hm)]
    calc ∑ m ∈ bohrSet N S ε, σ m ^ 2
        = ∑ _m ∈ bohrSet N S ε, ((#(bohrSet N S ε) : ℝ)⁻¹) ^ 2 :=
          Finset.sum_congr rfl fun m hm ↦ by simp [σ, bohrAvg_apply, hm]
      _ = (#(bohrSet N S ε) : ℝ) * ((#(bohrSet N S ε) : ℝ)⁻¹) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (#(bohrSet N S ε) : ℝ)⁻¹ := by field_simp
  have hd_abs := abs_intConv_intConv_le hdiff_supp hσ_supp (Int.hasFourierDecay_iff.mp hdec) n
  rw [hσ_l2] at hd_abs
  have hd_le : Int.intConv (Int.intConv (ν - Int.intervalIndicator N) σ) σ n ≤ 1 :=
    (le_abs_self _).trans (hd_abs.trans ((mul_inv_le_iff₀ hB_pos).mpr (by simpa using hcard)))
  linarith

/-! ### Discrete Fejér Tent Kernel and Truncation Tail Bound -/

private noncomputable def fejerIndPos (M : ℕ) (n : ℤ) : ℝ :=
  if n ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)) then 1 else 0

private noncomputable def fejerIndNeg (M : ℕ) (n : ℤ) : ℝ :=
  if n ∈ Finset.Icc (-(4 * (M : ℤ))) 0 then 1 else 0

private noncomputable def fejerTent (M : ℕ) : ℤ → ℝ :=
  ((2 * (M : ℝ) + 1)⁻¹) • Int.intConv (fejerIndPos M) (fejerIndNeg M)

private lemma fejerIndPos_support (M : ℕ) :
    ∀ n ∉ Finset.Icc (0 : ℤ) (4 * (M : ℤ)), fejerIndPos M n = 0 := fun _ hn ↦ by
  simp [fejerIndPos, hn]

private lemma fejerIndNeg_support (M : ℕ) :
    ∀ n ∉ Finset.Icc (-(4 * (M : ℤ))) 0, fejerIndNeg M n = 0 := fun _ hn ↦ by
  simp [fejerIndNeg, hn]

private lemma fejerTent_nonneg (M : ℕ) (n : ℤ) : 0 ≤ fejerTent M n :=
  mul_nonneg (by positivity) (Int.intConv_nonneg
    (fun k ↦ by dsimp [fejerIndPos]; split_ifs <;> norm_num)
    (fun k ↦ by dsimp [fejerIndNeg]; split_ifs <;> norm_num) n)

private lemma fejerTent_support (M : ℕ) :
    ∀ n ∉ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)), fejerTent M n = 0 := by
  intro n hn
  have hsub : n ∉ Finset.Icc (0 : ℤ) (4 * (M : ℤ)) + Finset.Icc (-(4 * (M : ℤ))) 0 := by
    intro hmem; rcases Finset.mem_add.mp hmem with ⟨a, ha, b, hb, rfl⟩
    simp only [Finset.mem_Icc] at ha hb hn; omega
  rw [fejerTent, Pi.smul_apply, smul_eq_mul,
    support_intConv_of (fejerIndPos_support M) (fejerIndNeg_support M) n hsub, mul_zero]

private lemma fejerTent_neg (M : ℕ) (n : ℤ) : fejerTent M (-n) = fejerTent M n := by
  simp only [fejerTent, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Int.intConv_def, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply]
  have hterm : (fun k : ℤ ↦ fejerIndPos M (-k) * fejerIndNeg M (-n - -k)) =
      fun k : ℤ ↦ fejerIndNeg M k * fejerIndPos M (n - k) := by
    ext k
    have h1 : fejerIndPos M (-k) = fejerIndNeg M k := by
      simp only [fejerIndPos, fejerIndNeg, Finset.mem_Icc]
      split_ifs <;> first | rfl | omega
    have h2 : fejerIndNeg M (-n - -k) = fejerIndPos M (n - k) := by
      simp only [fejerIndPos, fejerIndNeg, Finset.mem_Icc]
      split_ifs <;> first | rfl | omega
    rw [h1, h2]
  rw [hterm, ← Int.intConv_def, intConv_comm]

private lemma one_le_fejerTent (M : ℕ) {n : ℤ}
    (hn : n ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ))) : 1 ≤ fejerTent M n := by
  simp only [Finset.mem_Icc] at hn
  let a : ℤ := max 0 n
  let sub : Finset ℤ := Finset.Icc a (a + 2 * (M : ℤ))
  have hsub_pos : sub ⊆ Finset.Icc (0 : ℤ) (4 * (M : ℤ)) := fun k hk ↦ by
    simp only [sub, Finset.mem_Icc, a] at hk ⊢; omega
  have hsub_neg : ∀ k ∈ sub, n - k ∈ Finset.Icc (-(4 * (M : ℤ))) 0 := fun k hk ↦ by
    simp only [sub, Finset.mem_Icc, a] at hk ⊢; omega
  have hconv_ge : (2 * (M : ℝ) + 1) ≤ Int.intConv (fejerIndPos M) (fejerIndNeg M) n := by
    rw [Int.intConv_eq_sum (fejerIndPos_support M)]
    calc (2 * (M : ℝ) + 1)
        = ∑ _k ∈ sub, (1 : ℝ) := by
          rw [Finset.sum_const, _root_.Int.card_Icc]
          have hcard : (a + 2 * (M : ℤ) + 1 - a).toNat = 2 * M + 1 := by omega
          rw [hcard, nsmul_eq_mul, mul_one]; push_cast; ring
      _ = ∑ k ∈ sub, fejerIndPos M k * fejerIndNeg M (n - k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [fejerIndPos, fejerIndNeg, hsub_pos hk, hsub_neg k hk]
      _ ≤ ∑ k ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)), fejerIndPos M k * fejerIndNeg M (n - k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pos fun k _ _ ↦ by
            dsimp [fejerIndPos, fejerIndNeg]; split_ifs <;> norm_num
  have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  rw [fejerTent, Pi.smul_apply, smul_eq_mul]
  exact (le_inv_mul_iff₀ hden_pos).mpr (by simpa only [mul_one] using hconv_ge)

private lemma tsum_fejerTent_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' n : ℤ, fejerTent M n) ≤ 9 * (M : ℝ) := by
  have hpos_sum : (∑' n : ℤ, fejerIndPos M n) = 4 * (M : ℝ) + 1 := by
    rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) (4 * (M : ℤ))) (fejerIndPos_support M)]
    have hsum : ∑ n ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)), fejerIndPos M n =
        ∑ _n ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)), (1 : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [fejerIndPos, hn]
    rw [hsum, Finset.sum_const, _root_.Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : (4 * (M : ℤ) + 1 - 0).toNat = 4 * M + 1 := by omega
    rw [hcard]; push_cast; ring
  have hneg_sum : (∑' n : ℤ, fejerIndNeg M n) = 4 * (M : ℝ) + 1 := by
    rw [tsum_eq_sum (s := Finset.Icc (-(4 * (M : ℤ))) 0) (fejerIndNeg_support M)]
    have hsum : ∑ n ∈ Finset.Icc (-(4 * (M : ℤ))) 0, fejerIndNeg M n =
        ∑ _n ∈ Finset.Icc (-(4 * (M : ℤ))) 0, (1 : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [fejerIndNeg, hn]
    rw [hsum, Finset.sum_const, _root_.Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : (0 + 1 - -(4 * (M : ℤ))).toNat = 4 * M + 1 := by omega
    rw [hcard]; push_cast; ring
  have hconv_sum : (∑' n : ℤ, Int.intConv (fejerIndPos M) (fejerIndNeg M) n) =
      (4 * (M : ℝ) + 1) ^ 2 := by
    rw [Int.tsum_intConv (fejerIndPos_support M) (fejerIndNeg_support M), hpos_sum, hneg_sum, sq]
  have htsum : (∑' n : ℤ, fejerTent M n) =
      (2 * (M : ℝ) + 1)⁻¹ * (4 * (M : ℝ) + 1) ^ 2 := by
    simp only [fejerTent, Pi.smul_apply, smul_eq_mul, tsum_mul_left, hconv_sum]
  rw [htsum]
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  exact (inv_mul_le_iff₀ hden).mpr (by nlinarith)

private lemma realFourierTransform_fejerIndNeg_eq_conj (M : ℕ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform (fejerIndNeg M) α =
      starRingEnd ℂ (Int.realFourierTransform (fejerIndPos M) α) := by
  rw [Int.realFourierTransform_eq_sum (fejerIndNeg_support M) α,
    Int.realFourierTransform_eq_sum (fejerIndPos_support M) α, map_sum]
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj; exact ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩
  · intro k hk
    have hkn : (-k) ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)) := by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    simp only [fejerIndNeg, fejerIndPos, hk, hkn, ↓reduceIte, Complex.ofReal_one, one_mul]
    rw [fourier_neg, starRingEnd_self_apply]

private lemma integral_norm_realFourierTransform_fejerTent_le (M : ℕ) :
    ∫ α : _root_.AddCircle (1 : ℝ),
      ‖Int.realFourierTransform (fejerTent M) α‖ ∂_root_.AddCircle.haarAddCircle ≤ 2 := by
  have hnorm_eq :
      (fun α : _root_.AddCircle (1 : ℝ) ↦ ‖Int.realFourierTransform (fejerTent M) α‖) =
      fun α ↦ (2 * (M : ℝ) + 1)⁻¹ * ‖Int.realFourierTransform (fejerIndPos M) α‖ ^ 2 := by
    ext α
    rw [fejerTent, Int.realFourierTransform_smul,
      Int.realFourierTransform_intConv (fejerIndPos_support M) (fejerIndNeg_support M) α,
      realFourierTransform_fejerIndNeg_eq_conj, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm_eq, MeasureTheory.integral_const_mul,
    Int.integral_norm_realFourierTransform_sq (fejerIndPos_support M)]
  have hsq_sum : (∑' n : ℤ, fejerIndPos M n ^ 2) = 4 * (M : ℝ) + 1 := by
    rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) (4 * (M : ℤ))) fun n hn ↦ by
      rw [fejerIndPos_support M n hn, zero_pow two_ne_zero]]
    have hsum : ∑ n ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)), fejerIndPos M n ^ 2 =
        ∑ _n ∈ Finset.Icc (0 : ℤ) (4 * (M : ℤ)), (1 : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ by simp [fejerIndPos, hn]
    rw [hsum, Finset.sum_const, _root_.Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : (4 * (M : ℤ) + 1 - 0).toNat = 4 * M + 1 := by omega
    rw [hcard]; push_cast; ring
  rw [hsq_sum]
  have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  exact (inv_mul_le_iff₀ hden).mpr (by linarith)

private lemma abs_tsum_fejerTent_shift_mul_le {h : ℤ → ℝ} {S_h : Finset ℤ}
    (hh : ∀ m ∉ S_h, h m = 0) (M : ℕ) (t : ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hh_norm : Int.realFourierSupNorm h ≤ R) :
    |∑' n : ℤ, fejerTent M (n - t) * h n| ≤ 2 * R := by
  have htsum_eq : (∑' n : ℤ, fejerTent M (n - t) * h n) = Int.intConv h (fejerTent M) t := by
    rw [Int.intConv_def]; congr 1 with n; rw [mul_comm, ← fejerTent_neg M (n - t), neg_sub]
  rw [htsum_eq]
  have hcont : Continuous fun α : _root_.AddCircle (1 : ℝ) ↦
      R * ‖Int.realFourierTransform (fejerTent M) α‖ :=
    continuous_const.mul (Int.continuous_realFourierTransform (fejerTent_support M)).norm
  have hbound := abs_intConv_le_integral hh (fejerTent_support M) hcont
    (fun α ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((Int.norm_realFourierTransform_le_realFourierSupNorm h α).trans hh_norm) (norm_nonneg _))
    t
  rw [MeasureTheory.integral_const_mul] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left
    (integral_norm_realFourierTransform_fejerTent_le M) hR).trans_eq (mul_comm R 2))

private lemma realFourierSupNorm_conv_conv_bohr_sub_trunc_le {N : ℕ} {ν f : ℤ → ℝ}
    (hν : Int.IsMajorant N ν) (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) {θ ε : ℝ}
    (hθ0 : 0 ≤ θ) (hdec : Int.HasFourierDecay N ν θ) (hε : 0 ≤ ε) :
    let S := largeSpectrum f (ε * ∑' m : ℤ, ν m)
    let σ := bohrAvg N S ε
    let g₀ := Int.intConv (Int.intConv f σ) σ
    let g := fun n : ℤ ↦ if n ∈ Int.intervalIcc N then g₀ n else 0
    Int.realFourierSupNorm (g₀ - g) ≤ 18 * ε * (N : ℝ) + 4 * θ * (N : ℝ) := by
  intro S σ g₀ g
  have hν_supp : ∀ m ∉ Int.intervalIcc N, ν m = 0 := (Int.isMajorant_iff.mp hν).2.1
  have hf_supp : ∀ m ∉ Int.intervalIcc N, f m = 0 := fun m hm ↦
    le_antisymm ((hfν m).trans (hν_supp m hm).le) (hf0 m)
  have hσ_supp := bohrAvg_support N S ε
  have hg₀_supp := support_intConv_of (support_intConv_of hf_supp hσ_supp) hσ_supp
  by_cases hfl : ⌊ε * (N : ℝ)⌋ = 0
  · have hB_eq : bohrSet N S ε = {0} := by
      ext m; rw [mem_bohrSet_iff, hfl]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ by simp; omega,
        fun hm ↦ by rw [Finset.mem_singleton] at hm; subst hm; exact ⟨le_rfl, le_rfl, fun _ _ ↦ by
          simpa using hε⟩⟩
    have hσ_eq : σ = fun m : ℤ ↦ if m = 0 then 1 else 0 := by
      ext m; simp [σ, bohrAvg_apply, hB_eq]
    have hconv_id : ∀ h : ℤ → ℝ, Int.intConv h σ = h := fun h ↦ by
      ext m
      rw [intConv_comm, Int.intConv_eq_sum (S₁ := {0})
        (fun k hk ↦ by simp [hσ_eq, Finset.mem_singleton.not.mp hk])]
      simp [hσ_eq]
    have hg₀_eq : g₀ = f := by dsimp [g₀]; rw [hconv_id f, hconv_id f]
    have hg_eq : g = f := by
      ext m; dsimp [g]; rw [hg₀_eq]
      split_ifs with hm
      · rfl
      · exact (hf_supp m hm).symm
    rw [show g₀ - g = 0 by rw [hg₀_eq, hg_eq, sub_self], Int.realFourierSupNorm_zero]
    positivity
  · have hεN_nn : 0 ≤ ε * (N : ℝ) := mul_nonneg hε (Nat.cast_nonneg N)
    let M : ℕ := ⌊ε * (N : ℝ)⌋₊
    have hM_int : (M : ℤ) = ⌊ε * (N : ℝ)⌋ := _root_.Int.natCast_floor_eq_floor hεN_nn
    have hM_pos : 1 ≤ M := by
      have hfl_nn : 0 ≤ ⌊ε * (N : ℝ)⌋ := _root_.Int.floor_nonneg.mpr hεN_nn
      omega
    have hM_real : (M : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le hεN_nn
    have hB_sub : bohrSet N S ε ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun m hm ↦ by
      rw [mem_bohrSet_iff] at hm; rw [Finset.mem_Icc, hM_int]; exact ⟨hm.1, hm.2.1⟩
    have hg₀_box : ∀ m ∉ Finset.Icc (1 - 2 * (M : ℤ)) ((N : ℤ) + 2 * (M : ℤ)), g₀ m = 0 := by
      intro m hm; by_contra hne
      have hmem : m ∈ (Int.intervalIcc N + bohrSet N S ε) + bohrSet N S ε := by
        by_contra hnot; exact hne (hg₀_supp m hnot)
      rcases Finset.mem_add.mp hmem with ⟨u, hu, b₂, hb₂, rfl⟩
      rcases Finset.mem_add.mp hu with ⟨x, hx, b₁, hb₁, rfl⟩
      have hx' := Int.mem_intervalIcc.mp hx
      have hb₁' := Finset.mem_Icc.mp (hB_sub hb₁)
      have hb₂' := Finset.mem_Icc.mp (hB_sub hb₂)
      exact hm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    let W : ℤ → ℝ := fun n ↦ fejerTent M n + fejerTent M (n - ((N : ℤ) + 1))
    have hW_nn : ∀ n, 0 ≤ W n := fun n ↦ add_nonneg (fejerTent_nonneg M n) (fejerTent_nonneg M _)
    have hW_supp : ∀ n ∉ Finset.Icc (-(4 * (M : ℤ))) ((N : ℤ) + 1 + 4 * (M : ℤ)), W n = 0 := by
      intro n hn
      have h1 : n ∉ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)) := fun hm ↦ by
        simp only [Finset.mem_Icc] at hm hn; omega
      have h2 : n - ((N : ℤ) + 1) ∉ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)) := fun hm ↦ by
        simp only [Finset.mem_Icc] at hm hn; omega
      simp [W, fejerTent_support M _ h1, fejerTent_support M _ h2]
    let H := Int.intConv (Int.intConv ν σ) σ
    let h₁ := Int.intConv (Int.intConv (Int.intervalIndicator N) σ) σ
    let h₂ := Int.intConv (Int.intConv (ν - Int.intervalIndicator N) σ) σ
    have h1_supp : ∀ m ∉ Int.intervalIcc N, Int.intervalIndicator N m = 0 :=
      fun _ ↦ Int.intervalIndicator_of_notMem
    have hdiff_supp : ∀ m ∉ Int.intervalIcc N, (ν - Int.intervalIndicator N) m = 0 :=
      fun m hm ↦ by simp [hν_supp m hm, h1_supp m hm]
    have h₂_supp := support_intConv_of (support_intConv_of hdiff_supp hσ_supp) hσ_supp
    have h_nn : ∀ n, 0 ≤ H n := fun n ↦
      (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).1.trans
        (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).2
    have hpt : ∀ n : ℤ, g₀ n - g n ≤ W n * H n := fun n ↦ by
      by_cases hnI : n ∈ Int.intervalIcc N
      · rw [show g₀ n - g n = 0 by
          dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hnI h, sub_self]]
        exact mul_nonneg (hW_nn n) (h_nn n)
      · have hg₀_nn := (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).1
        have hg₀_le := (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).2
        rw [show g₀ n - g n = g₀ n by
          dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnI, sub_zero]]
        by_cases hnbox : n ∈ Finset.Icc (1 - 2 * (M : ℤ)) ((N : ℤ) + 2 * (M : ℤ))
        · have hW_ge1 : 1 ≤ W n := by
            rw [Int.mem_intervalIcc] at hnI; rw [Finset.mem_Icc] at hnbox
            by_cases hn0 : n ≤ 0
            · have hmem : n ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              linarith [one_le_fejerTent M hmem, fejerTent_nonneg M (n - ((N : ℤ) + 1))]
            · have hmem : n - ((N : ℤ) + 1) ∈ Finset.Icc (-(2 * (M : ℤ))) (2 * (M : ℤ)) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              linarith [one_le_fejerTent M hmem, fejerTent_nonneg M n]
          calc g₀ n ≤ 1 * g₀ n := by linarith
            _ ≤ W n * g₀ n := mul_le_mul_of_nonneg_right hW_ge1 hg₀_nn
            _ ≤ W n * H n := mul_le_mul_of_nonneg_left hg₀_le (hW_nn n)
        · rw [hg₀_box n hnbox]; exact mul_nonneg (hW_nn n) (h_nn n)
    have hdiff_nn : ∀ n : ℤ, 0 ≤ g₀ n - g n := fun n ↦ by
      dsimp [g]; split_ifs
      · simp
      · simpa using (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).1
    have hdiff_sum : Summable (g₀ - g) :=
      summable_of_ne_finset_zero (s := (Int.intervalIcc N + bohrSet N S ε) + bohrSet N S ε)
        fun n hn ↦ by dsimp [g]; split_ifs <;> [simp; simpa using hg₀_supp n hn]
    let SW := Finset.Icc (-(4 * (M : ℤ))) ((N : ℤ) + 1 + 4 * (M : ℤ))
    have hWH_sum : Summable (fun n ↦ W n * H n) :=
      summable_of_ne_finset_zero (s := SW) fun n hn ↦ by simp [hW_supp n hn]
    have hWh1_sum : Summable (fun n ↦ W n * h₁ n) :=
      summable_of_ne_finset_zero (s := SW) fun n hn ↦ by simp [hW_supp n hn]
    have hWh2_sum : Summable (fun n ↦ W n * h₂ n) :=
      summable_of_ne_finset_zero (s := SW) fun n hn ↦ by simp [hW_supp n hn]
    have hW_sum : Summable W := summable_of_ne_finset_zero (s := SW) hW_supp
    have hWh1_le : ∑' n : ℤ, W n * h₁ n ≤ 18 * ε * (N : ℝ) := by
      have h1σ_le : ∀ m, Int.intConv (Int.intervalIndicator N) σ m ≤ 1 := fun m ↦
        intConv_le_one_of_le_one (Int.intervalIndicator_le_one N) hσ_supp
          (bohrAvg_nonneg N S ε) (tsum_bohrAvg N S hε) m
      have h1_le1 : ∀ n, h₁ n ≤ 1 := fun n ↦
        intConv_le_one_of_le_one h1σ_le hσ_supp (bohrAvg_nonneg N S ε) (tsum_bohrAvg N S hε) n
      have hF0 : Summable (fejerTent M) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)))
          (fejerTent_support M)
      have hFt : Summable (fun n : ℤ ↦ fejerTent M (n - ((N : ℤ) + 1))) :=
        (Equiv.subRight ((N : ℤ) + 1)).summable_iff.mpr hF0
      have hshift : (∑' n : ℤ, fejerTent M (n - ((N : ℤ) + 1))) = ∑' n : ℤ, fejerTent M n :=
        (Equiv.subRight ((N : ℤ) + 1)).tsum_eq (fejerTent M)
      calc ∑' n : ℤ, W n * h₁ n
          ≤ ∑' n : ℤ, W n := hWh1_sum.tsum_le_tsum
            (fun n ↦ mul_le_of_le_one_right (hW_nn n) (h1_le1 n)) hW_sum
        _ = 2 * ∑' n : ℤ, fejerTent M n := by rw [hF0.tsum_add hFt, hshift]; ring
        _ ≤ 2 * (9 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (tsum_fejerTent_le hM_pos) (by positivity)
        _ ≤ 18 * ε * (N : ℝ) := by linarith
    have hWh2_le : ∑' n : ℤ, W n * h₂ n ≤ 4 * θ * (N : ℝ) := by
      have h2_norm : Int.realFourierSupNorm h₂ ≤ θ * (N : ℝ) := by
        rw [Int.realFourierSupNorm_le_iff]; intro α
        dsimp [h₂]
        rw [Int.realFourierTransform_intConv (support_intConv_of hdiff_supp hσ_supp) hσ_supp α,
          Int.realFourierTransform_intConv hdiff_supp hσ_supp α, norm_mul, norm_mul]
        have hd_le := (Int.norm_realFourierTransform_le_realFourierSupNorm _ α).trans
          (Int.hasFourierDecay_iff.mp hdec)
        have hσ_le : ‖Int.realFourierTransform σ α‖ ≤ 1 :=
          (Int.norm_realFourierTransform_le_realFourierSupNorm σ α).trans
            (realFourierSupNorm_bohrAvg_le_one N S ε)
        calc ‖Int.realFourierTransform (ν - Int.intervalIndicator N) α‖ *
              ‖Int.realFourierTransform σ α‖ * ‖Int.realFourierTransform σ α‖
            ≤ (θ * (N : ℝ)) * 1 * 1 :=
              mul_le_mul (mul_le_mul hd_le hσ_le (norm_nonneg _)
                (mul_nonneg hθ0 (Nat.cast_nonneg N))) hσ_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg hθ0 (Nat.cast_nonneg N)) zero_le_one)
          _ = θ * (N : ℝ) := by ring
      have hF0h : Summable (fun n : ℤ ↦ fejerTent M n * h₂ n) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)))
          fun n hn ↦ by simp [fejerTent_support M n hn]
      have hFth : Summable (fun n : ℤ ↦ fejerTent M (n - ((N : ℤ) + 1)) * h₂ n) :=
        summable_of_ne_finset_zero (s := SW) fun n hn ↦ by
          have hnot : n - ((N : ℤ) + 1) ∉ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)) :=
            fun hm ↦ by simp only [Finset.mem_Icc, SW] at hm hn; omega
          simp [fejerTent_support M _ hnot]
      have hsplit2 : ∑' n : ℤ, W n * h₂ n =
          (∑' n : ℤ, fejerTent M n * h₂ n) +
            ∑' n : ℤ, fejerTent M (n - ((N : ℤ) + 1)) * h₂ n := by
        simpa only [W, add_mul] using hF0h.tsum_add hFth
      have hb0 := (le_abs_self _).trans
        (abs_tsum_fejerTent_shift_mul_le h₂_supp M 0 (mul_nonneg hθ0 (Nat.cast_nonneg N)) h2_norm)
      have hbt := (le_abs_self _).trans
        (abs_tsum_fejerTent_shift_mul_le h₂_supp M ((N : ℤ) + 1)
          (mul_nonneg hθ0 (Nat.cast_nonneg N)) h2_norm)
      simp only [sub_zero] at hb0
      rw [hsplit2]; linarith
    have hH_split : ∀ n : ℤ, W n * H n = W n * h₁ n + W n * h₂ n := fun n ↦ by
      dsimp [H, h₁, h₂]; rw [conv_conv_bohr_majorant_decomp hν S ε n, mul_add]
    calc Int.realFourierSupNorm (g₀ - g)
        ≤ ∑' n : ℤ, |(g₀ - g) n| := Int.realFourierSupNorm_le_tsum_abs hdiff_sum
      _ = ∑' n : ℤ, (g₀ - g) n := by congr 1 with n; exact abs_of_nonneg (hdiff_nn n)
      _ ≤ ∑' n : ℤ, W n * H n := hdiff_sum.tsum_le_tsum hpt hWH_sum
      _ = (∑' n : ℤ, W n * h₁ n) + ∑' n : ℤ, W n * h₂ n := by
          simp_rw [hH_split]; exact hWh1_sum.tsum_add hWh2_sum
      _ ≤ 18 * ε * (N : ℝ) + 4 * θ * (N : ℝ) := add_le_add hWh1_le hWh2_le

/-! ### Main Theorem (Theorem 2.1) -/

/-- **Theorem 2.1** (`\label{Green1}`): Green's $L^\infty$-bounded approximation lemma. Given
`p > 0` and `C_R : ℝ`, there exist constants `C, K > 0` depending only on `p` and `C_R` such that
for any `1 ≤ N`, quantitative majorant `ν` on `[N]` with Fourier decay of level `θ ∈ (0, 1)` and
a restriction estimate at exponent `p` with constant `C_R`, and any `0 ≤ f ≤ ν`, there exists
`0 ≤ g ≤ K 1_{[N]}` satisfying `‖\hat{f} - \hat{g}‖_∞ ≤ C (log θ⁻¹)^(-1/(p+2)) N`. -/
theorem greenBoundedApprox {p C_R : ℝ} (hp : 0 < p) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {ν : ℤ → ℝ}, Int.IsMajorant N ν →
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) 1 →
      Int.HasFourierDecay N ν θ → Int.HasRestrictionEstimate N ν p C_R →
      ∀ {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ ν n) →
      ∃ g : ℤ → ℝ, (∀ n, 0 ≤ g n) ∧ (∀ n, g n ≤ K * Int.intervalIndicator N n) ∧
        Int.realFourierSupNorm (f - g) ≤ C * (Real.log θ⁻¹) ^ (-(1 / (p + 2))) * (N : ℝ) := by
  obtain ⟨C_A, hCA_pos, hbohr⟩ := card_bohrSet_ge (C_R := C_R) hp
  let A : ℝ := 2 * C_A
  let L₀ : ℝ := max 1 (A * (2 : ℝ) ^ (p + 2))
  let θ₀ : ℝ := Real.exp (-L₀)
  let C : ℝ := max ((22 + 8 * Real.pi) * A ^ (1 / (p + 2)) + 4) (2 * L₀ ^ (1 / (p + 2)))
  have hA_pos : 0 < A := by positivity
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left 1 _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  have hC_pos : 0 < C :=
    (mul_pos two_pos (Real.rpow_pos_of_pos hL₀_pos _)).trans_le (le_max_right _ _)
  refine ⟨C, 2, hC_pos, two_pos, ?_⟩
  intro N hN ν hν θ hθ hdec hR f hf0 hfν
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  let L : ℝ := Real.log θ⁻¹
  have hL_pos : 0 < L := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hθ.1, hθ.2⟩)
  have hν_supp : ∀ m ∉ Int.intervalIcc N, ν m = 0 := (Int.isMajorant_iff.mp hν).2.1
  have hf_supp : ∀ m ∉ Int.intervalIcc N, f m = 0 := fun m hm ↦
    le_antisymm ((hfν m).trans (hν_supp m hm).le) (hf0 m)
  have hf_sum : Summable f := summable_of_ne_finset_zero hf_supp
  by_cases hreg : θ < θ₀
  · have hL_gt_L₀ : L₀ < L := by
      have hlt : Real.exp L₀ < θ⁻¹ := by
        simpa [θ₀, Real.exp_neg] using (inv_lt_inv₀ (Real.exp_pos (-L₀)) hθ.1).mpr hreg
      rw [← Real.log_exp L₀]
      exact Real.log_lt_log (Real.exp_pos L₀) hlt
    have hL_ge1 : 1 ≤ L := hL₀_ge1.trans hL_gt_L₀.le
    have hL_ge_A : A * (2 : ℝ) ^ (p + 2) ≤ L := (le_max_right 1 _).trans hL_gt_L₀.le
    let ε : ℝ := (A / L) ^ (1 / (p + 2))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos hA_pos hL_pos) _
    have hε_le_half : ε ≤ 1 / 2 := by
      have hdiv : A / L ≤ (1 / 2 : ℝ) ^ (p + 2) := by
        rw [one_div, Real.inv_rpow zero_le_two, div_le_iff₀ hL_pos,
          le_inv_mul_iff₀ (Real.rpow_pos_of_pos zero_lt_two _), mul_comm]
        exact hL_ge_A
      calc ε = (A / L) ^ (1 / (p + 2)) := rfl
        _ ≤ ((1 / 2 : ℝ) ^ (p + 2)) ^ (1 / (p + 2)) :=
            Real.rpow_le_rpow (div_nonneg hA_pos.le hL_pos.le) hdiv (by positivity)
        _ = 1 / 2 := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by linarith), Real.rpow_one]
    have hε_le_one : ε ≤ 1 := hε_le_half.trans (by norm_num)
    have hpow_eps : ε ^ (p + 2) = A / L := by
      dsimp [ε]
      rw [← Real.rpow_mul (div_nonneg hA_pos.le hL_pos.le), one_div_mul_cancel (by linarith),
        Real.rpow_one]
    have hθ_le_pow : θ ≤ ε ^ (C_A * ε ^ (-p - 1)) := by
      have hexp_mul : ε ^ (-p - 1) * ε⁻¹ = L / A := by
        calc ε ^ (-p - 1) * ε⁻¹
            = ε ^ (-p - 1) * ε ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
          _ = ε ^ (-(p + 2)) := by rw [← Real.rpow_add hε_pos]; ring_nf
          _ = (ε ^ (p + 2))⁻¹ := Real.rpow_neg hε_pos.le _
          _ = L / A := by rw [hpow_eps, inv_div]
      have hlog_le : Real.log ε⁻¹ ≤ ε⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hε_pos)).trans (by linarith)
      have hbound : C_A * ε ^ (-p - 1) * Real.log ε⁻¹ ≤ L := by
        calc C_A * ε ^ (-p - 1) * Real.log ε⁻¹
            ≤ C_A * ε ^ (-p - 1) * ε⁻¹ :=
              mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hCA_pos.le (by positivity))
          _ = C_A * (L / A) := by rw [mul_assoc, hexp_mul]
          _ = (1 / 2) * L := by dsimp [A]; field_simp
          _ ≤ L := by linarith
      have hθ_eq : θ = Real.exp (-L) := by
        rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hθ.1), inv_inv]
      rw [hθ_eq, Real.rpow_def_of_pos hε_pos, show Real.log ε * (C_A * ε ^ (-p - 1)) =
        -(C_A * ε ^ (-p - 1) * Real.log ε⁻¹) by rw [Real.log_inv]; ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hbound)
    let S := largeSpectrum f (ε * ∑' m : ℤ, ν m)
    let σ := bohrAvg N S ε
    let g₀ := Int.intConv (Int.intConv f σ) σ
    let g : ℤ → ℝ := fun n ↦ if n ∈ Int.intervalIcc N then g₀ n else 0
    have hcard : θ * (N : ℝ) ≤ #(bohrSet N S ε) :=
      (mul_le_mul_of_nonneg_right hθ_le_pow hN0).trans
        (hbohr hN hν hR hf0 hfν hε_pos hε_le_one hε_pos hε_le_half)
    have hg₀_nn : ∀ n, 0 ≤ g₀ n := fun n ↦
      (conv_conv_bohr_nonneg_and_le_majorant hν hf0 hfν ε n).1
    have hg₀_le2 : ∀ n, g₀ n ≤ 2 := fun n ↦
      conv_conv_bohr_le_two hν hf0 hfν hdec hε_pos.le hcard n
    have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
      dsimp [g]; split_ifs <;> [exact hg₀_nn n; exact le_rfl]
    have hg_le : ∀ n, g n ≤ 2 * Int.intervalIndicator N n := fun n ↦ by
      dsimp [g]; split_ifs with hn
      · simpa [Int.intervalIndicator_of_mem hn] using hg₀_le2 n
      · simp [Int.intervalIndicator_of_notMem hn]
    have hmain_err : Int.realFourierSupNorm (f - g₀) ≤ (4 + 8 * Real.pi) * ε * (N : ℝ) := by
      have h1 := realFourierSupNorm_sub_conv_conv_bohr_le hν hf0 hfν hε_pos.le hε_pos.le
      have hν_le : ∑' m : ℤ, ν m ≤ 2 * (N : ℝ) := (Int.isMajorant_iff.mp hν).2.2.2
      calc Int.realFourierSupNorm (f - g₀)
          ≤ (2 * ε + 4 * Real.pi * ε) * ∑' m : ℤ, ν m := h1
        _ ≤ (2 * ε + 4 * Real.pi * ε) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hν_le (by positivity)
        _ = (4 + 8 * Real.pi) * ε * (N : ℝ) := by ring
    have htrunc_err : Int.realFourierSupNorm (g₀ - g) ≤ 18 * ε * (N : ℝ) + 4 * θ * (N : ℝ) :=
      realFourierSupNorm_conv_conv_bohr_sub_trunc_le hν hf0 hfν hθ.1.le hdec hε_pos.le
    have hg₀_sum : Summable g₀ := summable_of_ne_finset_zero
      (support_intConv_of (support_intConv_of hf_supp (bohrAvg_support N S ε))
        (bohrAvg_support N S ε))
    have hg_sum : Summable g := summable_of_ne_finset_zero (s := Int.intervalIcc N)
      fun m hm ↦ by dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have htri : Int.realFourierSupNorm (f - g) ≤
        Int.realFourierSupNorm (f - g₀) + Int.realFourierSupNorm (g₀ - g) := by
      rw [show f - g = (f - g₀) + (g₀ - g) by ext n; simp]
      exact Int.realFourierSupNorm_add_le (hf_sum.sub hg₀_sum) (hg₀_sum.sub hg_sum)
    have hε_eq : ε = A ^ (1 / (p + 2)) * L ^ (-(1 / (p + 2))) := by
      dsimp [ε]
      rw [div_eq_mul_inv, Real.mul_rpow hA_pos.le (inv_pos.mpr hL_pos).le,
        Real.inv_rpow hL_pos.le, Real.rpow_neg hL_pos.le]
    have hθ_le_L : θ ≤ L ^ (-(1 / (p + 2))) := by
      have hexp_ge : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      have h1 : θ ≤ L⁻¹ := by
        rw [show θ = (Real.exp L)⁻¹ by rw [Real.exp_log (inv_pos.mpr hθ.1), inv_inv]]
        exact inv_anti₀ hL_pos hexp_ge
      have h2 : L⁻¹ ≤ L ^ (-(1 / (p + 2))) := by
        rw [← Real.rpow_neg_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by
          have : 1 / (p + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          linarith)
      exact h1.trans h2
    have hC_ge1 : (22 + 8 * Real.pi) * A ^ (1 / (p + 2)) + 4 ≤ C := le_max_left _ _
    refine ⟨g, hg_nn, hg_le, ?_⟩
    calc Int.realFourierSupNorm (f - g)
        ≤ Int.realFourierSupNorm (f - g₀) + Int.realFourierSupNorm (g₀ - g) := htri
      _ ≤ (4 + 8 * Real.pi) * ε * (N : ℝ) + (18 * ε * (N : ℝ) + 4 * θ * (N : ℝ)) :=
          add_le_add hmain_err htrunc_err
      _ = ((22 + 8 * Real.pi) * ε + 4 * θ) * (N : ℝ) := by ring
      _ ≤ ((22 + 8 * Real.pi) * (A ^ (1 / (p + 2)) * L ^ (-(1 / (p + 2)))) +
            4 * L ^ (-(1 / (p + 2)))) * (N : ℝ) := by rw [hε_eq]; gcongr
      _ = ((22 + 8 * Real.pi) * A ^ (1 / (p + 2)) + 4) * L ^ (-(1 / (p + 2))) * (N : ℝ) := by
          ring
      _ ≤ C * L ^ (-(1 / (p + 2))) * (N : ℝ) := by gcongr
  · push Not at hreg
    have hL_le_L₀ : L ≤ L₀ := by
      have hinv : θ⁻¹ ≤ Real.exp L₀ := by
        simpa [θ₀, Real.exp_neg] using inv_anti₀ (Real.exp_pos (-L₀)) hreg
      calc L = Real.log θ⁻¹ := rfl
        _ ≤ Real.log (Real.exp L₀) := Real.log_le_log (inv_pos.mpr hθ.1) hinv
        _ = L₀ := Real.log_exp L₀
    have hone_le : 1 ≤ L₀ ^ (1 / (p + 2)) * L ^ (-(1 / (p + 2))) := by
      have hpow : L ^ (1 / (p + 2)) ≤ L₀ ^ (1 / (p + 2)) :=
        Real.rpow_le_rpow hL_pos.le hL_le_L₀ (by positivity)
      calc (1 : ℝ) = L ^ (1 / (p + 2)) * L ^ (-(1 / (p + 2))) := by
            rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ L₀ ^ (1 / (p + 2)) * L ^ (-(1 / (p + 2))) := by gcongr
    have hf_norm : Int.realFourierSupNorm (f - 0) ≤ 2 * (N : ℝ) := by
      rw [sub_zero]
      calc Int.realFourierSupNorm f
          ≤ ∑' m : ℤ, |f m| := Int.realFourierSupNorm_le_tsum_abs hf_sum
        _ = ∑' m : ℤ, f m := by congr 1 with m; exact abs_of_nonneg (hf0 m)
        _ ≤ ∑' m : ℤ, ν m := hf_sum.tsum_le_tsum hfν hν.summable
        _ ≤ 2 * (N : ℝ) := (Int.isMajorant_iff.mp hν).2.2.2
    have hC_ge2 : 2 * L₀ ^ (1 / (p + 2)) ≤ C := le_max_right _ _
    refine ⟨0, fun _ ↦ le_rfl, fun n ↦ by
      simp [mul_nonneg zero_le_two (Int.intervalIndicator_nonneg N n)], ?_⟩
    calc Int.realFourierSupNorm (f - 0)
        ≤ 2 * (N : ℝ) := hf_norm
      _ = 2 * 1 * (N : ℝ) := by ring
      _ ≤ 2 * (L₀ ^ (1 / (p + 2)) * L ^ (-(1 / (p + 2)))) * (N : ℝ) := by gcongr
      _ = (2 * L₀ ^ (1 / (p + 2))) * L ^ (-(1 / (p + 2))) * (N : ℝ) := by ring
      _ ≤ C * L ^ (-(1 / (p + 2))) * (N : ℝ) := by gcongr

end Papers.arxiv_1509_09200
