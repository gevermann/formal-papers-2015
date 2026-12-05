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

public import Papers.arxiv_1509_09200.Majorant
public import PaperLib.Combinatorics.Additive.IntFourier
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Large Spectrum, Bohr Sets, and Fourier Approximation

Formalizes Appendix A (Lemmas A.1–A.2) and the shared Bohr-set convolution Fourier approximation
lemmas for Sean Prendiville's *Four variants of the Fourier-analytic transference principle*
(`arXiv:1509.09200v1`), proved in Lean with standard Lean axioms strictly inside
`namespace Papers.arxiv_1509_09200`:

1. Large spectrum `largeSpectrum f t` on `_root_.AddCircle (1 : ℝ)` and the restriction-estimate
   Markov measure bound `haarAddCircle_real_largeSpectrum_le` (Lemma A.1).
2. Symmetric integer Bohr sets `bohrSet N S ε` and the covering-plus-pigeonhole cardinality lower
   bound `card_bohrSet_ge` (Lemma A.2).
3. Normalized Bohr averages `bohrAvg N S ε` and uniform Fourier approximation estimates for
   single convolution `f * σ` and double convolution `(f * σ) * σ`.

## Main declarations

- `Papers.arxiv_1509_09200.largeSpectrum`,
  `Papers.arxiv_1509_09200.haarAddCircle_real_largeSpectrum_le`
- `Papers.arxiv_1509_09200.bohrSet`,
  `Papers.arxiv_1509_09200.card_bohrSet_ge`
- `Papers.arxiv_1509_09200.bohrAvg`,
  `Papers.arxiv_1509_09200.norm_realFourierTransform_bohrAvg_sub_one_le`,
  `Papers.arxiv_1509_09200.realFourierSupNorm_sub_conv_bohr_le`,
  `Papers.arxiv_1509_09200.realFourierSupNorm_sub_conv_conv_bohr_le`

## Source correspondence

`BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- Appendix A (`\label{restrictionmeasure}`, lines 784–806): `largeSpectrum`,
  `haarAddCircle_real_largeSpectrum_le` (Lemma A.1)
- Appendix A (`\label{bohr set lower bound}`, lines 808–856): `bohrSet`, `card_bohrSet_ge`
  (Lemma A.2)
- Sections 2–4 (`\label{green approx sec}` lines 291–335, `\label{HDR approx sec}` lines 431–440,
  `\label{naslund section}` line 555): `bohrAvg`, `norm_realFourierTransform_bohrAvg_sub_one_le`,
  `realFourierSupNorm_sub_conv_bohr_le`, `realFourierSupNorm_sub_conv_conv_bohr_le`
-/

public section

namespace Papers.arxiv_1509_09200

open Finset
open scoped BigOperators Pointwise

/-! ### Large Spectrum and Restriction Measure Bound (Lemma A.1) -/

/-- The `t`-large Fourier spectrum of `f : ℤ → ℝ` on `_root_.AddCircle (1 : ℝ)`:
`{α | t ≤ ‖\hat{f}(α)‖}`. -/
noncomputable def largeSpectrum (f : ℤ → ℝ) (t : ℝ) : Set (_root_.AddCircle (1 : ℝ)) :=
  {α | t ≤ ‖Int.realFourierTransform f α‖}

theorem largeSpectrum_def (f : ℤ → ℝ) (t : ℝ) :
    largeSpectrum f t = {α : _root_.AddCircle (1 : ℝ) | t ≤ ‖Int.realFourierTransform f α‖} := by
  rfl

@[simp, grind =] theorem mem_largeSpectrum_iff {f : ℤ → ℝ} {t : ℝ}
    {α : _root_.AddCircle (1 : ℝ)} :
    α ∈ largeSpectrum f t ↔ t ≤ ‖Int.realFourierTransform f α‖ := by exact Iff.rfl

private lemma support_subset_intervalIcc_of_le {N : ℕ} {ν f : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) :
    ∀ n ∉ Int.intervalIcc N, f n = 0 := fun n hn ↦
  le_antisymm ((hfν n).trans ((Int.isMajorant_iff.mp hν).2.1 n hn).le) (hf0 n)

/-- For finitely supported `f : ℤ → ℝ`, `largeSpectrum f t` is closed in `_root_.AddCircle (1 : ℝ)`.
-/
theorem isClosed_largeSpectrum {f : ℤ → ℝ} {S : Finset ℤ} (hf : ∀ n ∉ S, f n = 0) (t : ℝ) :
    IsClosed (largeSpectrum f t) := by
  rw [largeSpectrum_def]
  exact isClosed_le continuous_const (Int.continuous_realFourierTransform hf).norm

/-- For finitely supported `f : ℤ → ℝ`, `largeSpectrum f t` is measurable. -/
theorem measurableSet_largeSpectrum {f : ℤ → ℝ} {S : Finset ℤ} (hf : ∀ n ∉ S, f n = 0) (t : ℝ) :
    MeasurableSet (largeSpectrum f t) :=
  (isClosed_largeSpectrum hf t).measurableSet

/-- **Lemma A.1** (`\label{restrictionmeasure}`): if `ν` is a majorant on `[N]` (`1 ≤ N`)
satisfying a restriction estimate at exponent `p > 0` with constant `C_R`, and `0 ≤ f ≤ ν`, then
for every `η > 0`, `haarAddCircle (largeSpectrum f (η ‖ν‖₁)) ≤ C_R η^(-p) N⁻¹`. -/
theorem haarAddCircle_real_largeSpectrum_le {N : ℕ} (hN : 1 ≤ N) {ν : ℤ → ℝ}
    (hν : Int.IsMajorant N ν) {p C_R : ℝ} (hp : 0 < p)
    (hR : Int.HasRestrictionEstimate N ν p C_R) {f : ℤ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hfν : ∀ n, f n ≤ ν n) {η : ℝ} (hη : 0 < η) :
    _root_.AddCircle.haarAddCircle.real (largeSpectrum f (η * ∑' n : ℤ, ν n)) ≤
      C_R * η ^ (-p) * (N : ℝ)⁻¹ := by
  have hf_supp := support_subset_intervalIcc_of_le hν hf0 hfν
  have hM_pos : 0 < ∑' n : ℤ, ν n := hν.tsum_pos hN
  let t : ℝ := η * ∑' n : ℤ, ν n
  have ht_pos : 0 < t := mul_pos hη hM_pos
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  let g : _root_.AddCircle (1 : ℝ) → ℝ := fun α ↦ ‖Int.realFourierTransform f α‖ ^ p
  have hg_cont : Continuous g :=
    (Int.continuous_realFourierTransform hf_supp).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hg_int : MeasureTheory.Integrable g _root_.AddCircle.haarAddCircle :=
    hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsub : largeSpectrum f t ⊆ {α : _root_.AddCircle (1 : ℝ) | t ^ p ≤ g α} := fun α hα ↦
    Real.rpow_le_rpow ht_pos.le (mem_largeSpectrum_iff.mp hα) hp.le
  have hmarkov : t ^ p * _root_.AddCircle.haarAddCircle.real (largeSpectrum f t) ≤
      ∫ α : _root_.AddCircle (1 : ℝ), g α ∂_root_.AddCircle.haarAddCircle :=
    (mul_le_mul_of_nonneg_left
      (MeasureTheory.measureReal_mono hsub
        (MeasureTheory.measure_ne_top _root_.AddCircle.haarAddCircle _)) htp_pos.le).trans
      (MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun α ↦ Real.rpow_nonneg (norm_nonneg _) p) hg_int (t ^ p))
  have hφ_le : ∀ n : ℤ, ‖(f n : ℂ)‖ ≤ ν n := fun n ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 n)]; exact hfν n
  have hint_le : ∫ α : _root_.AddCircle (1 : ℝ), g α ∂_root_.AddCircle.haarAddCircle ≤
      C_R * (∑' n : ℤ, ν n) ^ p * (N : ℝ)⁻¹ := by
    simpa only [g, Int.realFourierTransform_def] using
      (Int.hasRestrictionEstimate_iff.mp hR) (fun n ↦ (f n : ℂ)) hφ_le
  have hcomb : (η ^ p * (∑' n : ℤ, ν n) ^ p) *
      _root_.AddCircle.haarAddCircle.real (largeSpectrum f t) ≤
      C_R * (∑' n : ℤ, ν n) ^ p * (N : ℝ)⁻¹ :=
    (Real.mul_rpow hη.le hM_pos.le) ▸ hmarkov.trans hint_le
  have hMp_pos : 0 < (∑' n : ℤ, ν n) ^ p := Real.rpow_pos_of_pos hM_pos p
  have hdiv := (le_div_iff₀' (mul_pos (Real.rpow_pos_of_pos hη p) hMp_pos)).mpr hcomb
  refine hdiv.trans_eq ?_
  rw [Real.rpow_neg hη.le]
  have hMp_ne : (∑' n : ℤ, ν n) ^ p ≠ 0 := hMp_pos.ne'
  field_simp

/-! ### Symmetric Integer Bohr Sets and Pigeonhole Lower Bound (Lemma A.2) -/

/-- Centered symmetric Bohr set on `_root_.AddCircle (1 : ℝ)` at scale `N` with frequency set `S`
and width `ε`: `{n ∈ [-ε N, ε N] | ∀ α ∈ S, ‖n • α‖ ≤ ε}`. -/
noncomputable def bohrSet (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) : Finset ℤ :=
  @Finset.filter ℤ (fun n : ℤ ↦ ∀ α ∈ S, ‖n • α‖ ≤ ε) (Classical.decPred _)
    (Finset.Icc (-⌊ε * (N : ℝ)⌋) ⌊ε * (N : ℝ)⌋)

theorem bohrSet_def (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) :
    bohrSet N S ε =
      @Finset.filter ℤ (fun n : ℤ ↦ ∀ α ∈ S, ‖n • α‖ ≤ ε) (Classical.decPred _)
        (Finset.Icc (-⌊ε * (N : ℝ)⌋) ⌊ε * (N : ℝ)⌋) := by
  rfl

@[simp, grind =] theorem mem_bohrSet_iff {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))}
    {ε : ℝ} {n : ℤ} :
    n ∈ bohrSet N S ε ↔
      -⌊ε * (N : ℝ)⌋ ≤ n ∧ n ≤ ⌊ε * (N : ℝ)⌋ ∧ ∀ α ∈ S, ‖n • α‖ ≤ ε := by
  simp only [bohrSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Real-interval characterization of membership in `bohrSet N S ε`. -/
theorem mem_bohrSet_iff_abs {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ} {n : ℤ} :
    n ∈ bohrSet N S ε ↔
      -(ε * (N : ℝ)) ≤ (n : ℝ) ∧ (n : ℝ) ≤ ε * (N : ℝ) ∧ ∀ α ∈ S, ‖n • α‖ ≤ ε := by
  rw [mem_bohrSet_iff]
  have h1 : -⌊ε * (N : ℝ)⌋ ≤ n ↔ -(ε * (N : ℝ)) ≤ (n : ℝ) := by
    calc -⌊ε * (N : ℝ)⌋ ≤ n ↔ -n ≤ ⌊ε * (N : ℝ)⌋ := neg_le
      _ ↔ ((-n : ℤ) : ℝ) ≤ ε * (N : ℝ) := _root_.Int.le_floor
      _ ↔ -(ε * (N : ℝ)) ≤ (n : ℝ) := by rw [_root_.Int.cast_neg, neg_le]
  rw [h1, _root_.Int.le_floor]

/-- Zero belongs to `bohrSet N S ε` whenever `0 ≤ ε`. -/
theorem zero_mem_bohrSet (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) {ε : ℝ}
    (hε : 0 ≤ ε) : (0 : ℤ) ∈ bohrSet N S ε := by
  rw [mem_bohrSet_iff_abs]
  have h0 : (0 : ℝ) ≤ ε * (N : ℝ) := mul_nonneg hε (Nat.cast_nonneg N)
  exact ⟨by simpa using neg_nonpos.mpr h0, by simpa using h0, fun α _ ↦ by simpa using hε⟩

/-- Symmetry `-n ∈ bohrSet N S ε ↔ n ∈ bohrSet N S ε`. -/
theorem neg_mem_bohrSet_iff {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ} {n : ℤ} :
    -n ∈ bohrSet N S ε ↔ n ∈ bohrSet N S ε := by
  simp only [mem_bohrSet_iff, neg_zsmul, norm_neg]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, h3⟩⟩

/-- Nonemptiness of `bohrSet N S ε` when `0 ≤ ε`. -/
theorem bohrSet_nonempty (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) {ε : ℝ}
    (hε : 0 ≤ ε) : (bohrSet N S ε).Nonempty := ⟨0, zero_mem_bohrSet N S hε⟩

/-- Positivity of `#(bohrSet N S ε)` when `0 ≤ ε`. -/
theorem card_bohrSet_pos (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) {ε : ℝ}
    (hε : 0 ≤ ε) : 0 < #(bohrSet N S ε) := (bohrSet_nonempty N S hε).card_pos

private noncomputable def binIco (M k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))

private lemma binIco_subset_Ico {M k : ℕ} (hM : 0 < M) (hk : k < M) :
    binIco M k ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hMR.le) hx.1,
    hx.2.trans_le ((div_le_one hMR).mpr hk1)⟩

private lemma mem_binIco_floor {M : ℕ} (hM : 0 < M) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ⌊y * (M : ℝ)⌋₊ < M ∧ y ∈ binIco M ⌊y * (M : ℝ)⌋₊ := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlt : ⌊y * (M : ℝ)⌋₊ < M :=
    (Nat.floor_lt (mul_nonneg hy0 hMR.le)).mpr (by simpa using mul_lt_mul_of_pos_right hy1 hMR)
  have hle : (⌊y * (M : ℝ)⌋₊ : ℝ) ≤ y * (M : ℝ) := Nat.floor_le (mul_nonneg hy0 hMR.le)
  have hlt1 : y * (M : ℝ) < ((⌊y * (M : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one (y * (M : ℝ))
  exact ⟨hlt, ⟨(div_le_iff₀ hMR).mpr hle, (lt_div_iff₀ hMR).mpr hlt1⟩⟩

private lemma pairwiseDisjoint_binIco (M : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (binIco M) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  by_cases hMR : (M : ℝ) = 0
  · simp [binIco, hMR] at hx₁
  · have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg M) (Ne.symm hMR)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have hle := div_le_div_of_nonneg_right hk hMpos.le
      linarith [hx₁.2, hx₂.1]
    · have hk : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have hle := div_le_div_of_nonneg_right hk hMpos.le
      linarith [hx₁.1, hx₂.2]

private lemma norm_sub_le_of_mem_binIco {M k : ℕ} (hM : 0 < M) {x y : ℝ}
    (hx : x ∈ binIco M k) (hy : y ∈ binIco M k) :
    ‖(x : _root_.AddCircle (1 : ℝ)) - (y : _root_.AddCircle (1 : ℝ))‖ ≤ (M : ℝ)⁻¹ := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsub_eq : (x : _root_.AddCircle (1 : ℝ)) - (y : _root_.AddCircle (1 : ℝ)) =
      ((x - y : ℝ) : _root_.AddCircle (1 : ℝ)) := by rfl
  rw [hsub_eq, UnitAddCircle.norm_eq, ← Real.distInt_def]
  refine (Real.distInt_le_abs_sub_int (x - y) 0).trans ?_
  rw [_root_.Int.cast_zero, sub_zero, abs_le]
  have hlen : ((k + 1 : ℕ) : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ := by
    push_cast; field_simp; ring
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma realFourierTransform_diff_le_of_norm_sub {N : ℕ} {ν f : ℤ → ℝ}
    (hν : Int.IsMajorant N ν) (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n)
    {η : ℝ} (hη : 0 < η) {α β : _root_.AddCircle (1 : ℝ)}
    (hdist : ‖α - β‖ ≤ η / (4 * Real.pi * (N : ℝ))) (hN : 1 ≤ N) :
    ‖Int.realFourierTransform f α - Int.realFourierTransform f β‖ ≤
      (η / 2) * ∑' n : ℤ, ν n := by
  have hf_supp := support_subset_intervalIcc_of_le hν hf0 hfν
  have hν_supp : ∀ n ∉ Int.intervalIcc N, ν n = 0 := (Int.isMajorant_iff.mp hν).2.1
  rw [Int.realFourierTransform_eq_sum hf_supp α, Int.realFourierTransform_eq_sum hf_supp β,
    ← Finset.sum_sub_distrib]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc ‖∑ n ∈ Int.intervalIcc N,
          ((f n : ℂ) * fourier (T := (1 : ℝ)) n α -
            (f n : ℂ) * fourier (T := (1 : ℝ)) n β)‖
      ≤ ∑ n ∈ Int.intervalIcc N,
          ‖(f n : ℂ) * (fourier (T := (1 : ℝ)) n α - fourier (T := (1 : ℝ)) n β)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by rw [mul_sub])
    _ ≤ ∑ n ∈ Int.intervalIcc N, ν n * (η / 2) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 n)]
        have hn_bounds := Int.mem_intervalIcc.mp hn
        have hn_abs : |(n : ℝ)| ≤ (N : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ n) : (0 : ℝ) ≤ (n : ℝ))]
          exact_mod_cast hn_bounds.2
        have hfour : ‖fourier (T := (1 : ℝ)) n α - fourier (T := (1 : ℝ)) n β‖ ≤ η / 2 := by
          calc ‖fourier (T := (1 : ℝ)) n α - fourier (T := (1 : ℝ)) n β‖
              ≤ 2 * Real.pi * |(n : ℝ)| * ‖α - β‖ := AddCircle.norm_fourier_sub_fourier_le n α β
            _ ≤ 2 * Real.pi * (N : ℝ) * (η / (4 * Real.pi * (N : ℝ))) := by gcongr
            _ = η / 2 := by
                have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
                have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
                field_simp; ring
        exact mul_le_mul (hfν n) hfour (norm_nonneg _) ((hf0 n).trans (hfν n))
    _ = (η / 2) * ∑' n : ℤ, ν n := by
        rw [← Finset.sum_mul, mul_comm, tsum_eq_sum (s := Int.intervalIcc N) hν_supp]

private lemma haarAddCircle_real_preimage_biUnion_binIco {M : ℕ} (hM : 0 < M)
    (K : Finset ℕ) (hKM : ∀ k ∈ K, k < M) :
    _root_.AddCircle.haarAddCircle.real
        ((fun θ : _root_.AddCircle (1 : ℝ) ↦
          (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)) ⁻¹' ⋃ k ∈ K, binIco M k) =
      (#K : ℝ) / (M : ℝ) := by
  let φ : _root_.AddCircle (1 : ℝ) → ℝ := fun θ ↦ (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  let U : Set ℝ := ⋃ k ∈ K, binIco M k
  have hφ_meas : Measurable φ :=
    measurable_subtype_coe.comp (_root_.AddCircle.measurableEquivIco 1 0).measurable
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion K fun _ _ ↦ measurableSet_Ico
  have hU_sub : U ⊆ Set.Ico (0 : ℝ) (0 + 1) := by
    rintro x hx; simp only [U, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨k, hk, hxk⟩
    simpa only [zero_add] using binIco_subset_Ico hM (hKM k hk) hxk
  have hhaar : (_root_.AddCircle.haarAddCircle : MeasureTheory.Measure (_root_.AddCircle (1 : ℝ))) =
      MeasureTheory.volume := by
    rw [_root_.AddCircle.haarAddCircle_eq_smul_volume, ENNReal.ofReal_one, inv_one, one_smul]
  have hmeas_eq : _root_.AddCircle.haarAddCircle (φ ⁻¹' U) =
      (#K : ENNReal) * ENNReal.ofReal (M : ℝ)⁻¹ := by
    rw [hhaar, ← MeasureTheory.Measure.map_apply hφ_meas hU_meas,
      _root_.AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0,
      MeasureTheory.Measure.restrict_apply hU_meas, Set.inter_eq_left.mpr hU_sub,
      MeasureTheory.measure_biUnion_finset (fun _ _ _ _ hne ↦
        pairwiseDisjoint_binIco M trivial trivial hne) fun _ _ ↦ measurableSet_Ico]
    have hvol : ∀ k : ℕ, MeasureTheory.volume (binIco M k) = ENNReal.ofReal (M : ℝ)⁻¹ := fun k ↦ by
      rw [binIco, Real.volume_Ico]; congr 1
      have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
      push_cast; field_simp; ring
    simp_rw [hvol, Finset.sum_const, nsmul_eq_mul]
  rw [MeasureTheory.measureReal_def, hmeas_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg M)), div_eq_mul_inv]

private lemma inv_rpow_le_bohr_factor {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (r : ℕ) :
    (2 / ε) * (max (1 : ℝ) (⌈1 / (ε / 2)⌉₊ : ℝ)) ^ r ≤ ε ^ (-(2 + 3 * (r : ℝ))) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := by simpa using one_div_le_one_div_of_le hε0 hε1
  have h4 : (4 : ℝ) ≤ (ε⁻¹) ^ 2 := by nlinarith
  have h12 : 1 / (ε / 2) = 2 / ε := by ring
  have h2ε : (4 : ℝ) ≤ 2 / ε := by rw [div_eq_mul_inv]; nlinarith
  have hceil_ge : (1 : ℝ) ≤ (⌈2 / ε⌉₊ : ℝ) := by
    exact_mod_cast Nat.one_le_ceil_iff.mpr (by linarith)
  have hmax_eq : max (1 : ℝ) (⌈1 / (ε / 2)⌉₊ : ℝ) = (⌈2 / ε⌉₊ : ℝ) := by
    rw [h12, max_eq_right hceil_ge]
  have hceil_le : (⌈2 / ε⌉₊ : ℝ) ≤ (ε⁻¹) ^ 3 := by
    have hlt : (⌈2 / ε⌉₊ : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hle1 : 2 / ε + 1 ≤ 4 * ε⁻¹ := by rw [div_eq_mul_inv]; linarith
    have hle2 : 4 * ε⁻¹ ≤ (ε⁻¹) ^ 3 :=
      (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
    exact hlt.le.trans (hle1.trans hle2)
  have h2ε_le : 2 / ε ≤ (ε⁻¹) ^ 2 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hinv2 (by positivity)).trans_eq (sq ε⁻¹).symm
  calc (2 / ε) * (max (1 : ℝ) (⌈1 / (ε / 2)⌉₊ : ℝ)) ^ r
      = (2 / ε) * ((⌈2 / ε⌉₊ : ℝ) ^ r) := by rw [hmax_eq]
    _ ≤ (ε⁻¹) ^ 2 * ((ε⁻¹) ^ 3) ^ r := by gcongr
    _ = (ε⁻¹) ^ (2 + 3 * r) := by rw [← pow_mul, ← pow_add]
    _ = ε ^ (-(2 + 3 * (r : ℝ))) := by
        rw [Real.rpow_neg hε0.le, inv_pow, ← Real.rpow_natCast ε (2 + 3 * r)]; push_cast; rfl

/-- **Lemma A.2** (`\label{bohr set lower bound}`): for every `p > 0` and `C_R : ℝ`, there is a
constant `C > 0` such that whenever `ν` is a majorant on `[N]` (`1 ≤ N`) satisfying a restriction
estimate at exponent `p` with constant `C_R`, `0 ≤ f ≤ ν`, `0 < η ≤ 1`, and `0 < ε ≤ 1 / 2`,
the Bohr set `bohrSet N (largeSpectrum f (η ‖ν‖₁)) ε` has size at least `ε ^ (C η^(-p - 1)) N`.
-/
theorem card_bohrSet_ge {p C_R : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {ν : ℤ → ℝ}, Int.IsMajorant N ν →
        Int.HasRestrictionEstimate N ν p C_R →
        ∀ {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ ν n) →
        ∀ {η ε : ℝ}, 0 < η → η ≤ 1 → 0 < ε → ε ≤ 1 / 2 →
          ε ^ (C * η ^ (-p - 1)) * (N : ℝ) ≤
            #(bohrSet N (largeSpectrum f (η * ∑' n : ℤ, ν n)) ε) := by
  classical
  let C : ℝ := 2 + 51 * max C_R 1 * (2 : ℝ) ^ p
  have hC_pos : 0 < C := by
    have hmax : (0 : ℝ) < max C_R 1 := lt_of_lt_of_le zero_lt_one (le_max_right C_R 1)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {N} hN {ν} hν hR {f} hf0 hfν {η ε} hη hη1 hε hε1 ↦ ?_⟩
  let S : Set (_root_.AddCircle (1 : ℝ)) := largeSpectrum f (η * ∑' n : ℤ, ν n)
  let M : ℕ := ⌈4 * Real.pi * (N : ℝ) / η⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_inv : (M : ℝ)⁻¹ ≤ η / (4 * Real.pi * (N : ℝ)) :=
    ((inv_le_inv₀ hMR_pos (by positivity)).mpr (Nat.le_ceil _)).trans_eq (by field_simp)
  let φ : _root_.AddCircle (1 : ℝ) → ℝ := fun θ ↦ (_root_.AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  have hφ_mem : ∀ θ : _root_.AddCircle (1 : ℝ), 0 ≤ φ θ ∧ φ θ < 1 := fun θ ↦
    Set.mem_Ico.mp (by simpa [φ] using (_root_.AddCircle.equivIco (1 : ℝ) 0 θ).2)
  have hφ_coe : ∀ θ : _root_.AddCircle (1 : ℝ), (φ θ : _root_.AddCircle (1 : ℝ)) = θ :=
    fun θ ↦ _root_.AddCircle.coe_equivIco (y := θ)
  let K : Finset ℕ := (Finset.range M).filter fun k ↦ ∃ α ∈ S, φ α ∈ binIco M k
  let x : ℕ → ℝ := fun k ↦
    if h : ∃ α ∈ S, φ α ∈ binIco M k then φ (Classical.choose h) else 0
  have hK_lt : ∀ k ∈ K, k < M := fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hU_sub : φ ⁻¹' (⋃ k ∈ K, binIco M k) ⊆
      largeSpectrum f ((η / 2) * ∑' n : ℤ, ν n) := by
    intro α hα; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hα
    rcases hα with ⟨k, hk, hαk⟩
    have hex : ∃ α' ∈ S, φ α' ∈ binIco M k := (Finset.mem_filter.mp hk).2
    let αk : _root_.AddCircle (1 : ℝ) := Classical.choose hex
    have hdist : ‖α - αk‖ ≤ η / (4 * Real.pi * (N : ℝ)) := by
      have hnorm : ‖α - αk‖ ≤ (M : ℝ)⁻¹ := by
        rw [← hφ_coe α, ← hφ_coe αk]
        exact norm_sub_le_of_mem_binIco hM_pos hαk (Classical.choose_spec hex).2
      exact hnorm.trans hM_inv
    have hdiff := realFourierTransform_diff_le_of_norm_sub hν hf0 hfν hη hdist hN
    have hspec : η * ∑' n : ℤ, ν n ≤ ‖Int.realFourierTransform f αk‖ :=
      (mem_largeSpectrum_iff).mp (Classical.choose_spec hex).1
    have htri : ‖Int.realFourierTransform f αk‖ ≤
        ‖Int.realFourierTransform f α‖ +
          ‖Int.realFourierTransform f α - Int.realFourierTransform f αk‖ := by
      simpa using norm_sub_le (Int.realFourierTransform f α)
        (Int.realFourierTransform f α - Int.realFourierTransform f αk)
    rw [mem_largeSpectrum_iff]; linarith
  have hK_meas : (#K : ℝ) / (M : ℝ) ≤ C_R * (η / 2) ^ (-p) * (N : ℝ)⁻¹ := by
    rw [← haarAddCircle_real_preimage_biUnion_binIco hM_pos K hK_lt]
    exact (MeasureTheory.measureReal_mono hU_sub
      (MeasureTheory.measure_ne_top _root_.AddCircle.haarAddCircle _)).trans
      (haarAddCircle_real_largeSpectrum_le hN hν hp hR hf0 hfν (by positivity))
  have hK_card : (#K : ℝ) ≤ (17 * max C_R 1 * (2 : ℝ) ^ p) * η ^ (-p - 1) := by
    have hle1 : (#K : ℝ) ≤ max C_R 1 * (η / 2) ^ (-p) * (N : ℝ)⁻¹ * (M : ℝ) := by
      have h1 := (div_le_iff₀ hMR_pos).mp hK_meas
      have hfac : 0 ≤ (η / 2) ^ (-p) * (N : ℝ)⁻¹ * (M : ℝ) := by positivity
      calc (#K : ℝ) ≤ C_R * ((η / 2) ^ (-p) * (N : ℝ)⁻¹ * (M : ℝ)) := by linarith
        _ ≤ max C_R 1 * ((η / 2) ^ (-p) * (N : ℝ)⁻¹ * (M : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left C_R 1) hfac
        _ = max C_R 1 * (η / 2) ^ (-p) * (N : ℝ)⁻¹ * (M : ℝ) := by ring
    have hM_upper : (M : ℝ) ≤ 17 * (N : ℝ) * η⁻¹ := by
      have hceil : (M : ℝ) ≤ 4 * Real.pi * (N : ℝ) / η + 1 :=
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.pi * (N : ℝ) / η)).le
      have h1le := one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast hN : (1 : ℝ) ≤ N) ((one_le_inv₀ hη).mpr hη1)
      have hpi : 4 * Real.pi + 1 ≤ 17 := by linarith [Real.pi_le_four]
      calc (M : ℝ) ≤ 4 * Real.pi * ((N : ℝ) * η⁻¹) + 1 := by
            simpa [div_eq_mul_inv, mul_assoc] using hceil
        _ ≤ 4 * Real.pi * ((N : ℝ) * η⁻¹) + 1 * ((N : ℝ) * η⁻¹) := by linarith
        _ = (4 * Real.pi + 1) * ((N : ℝ) * η⁻¹) := by ring
        _ ≤ 17 * (N : ℝ) * η⁻¹ := by nlinarith [mul_pos hNpos (inv_pos.mpr hη)]
    have hη2 : (η / 2) ^ (-p) = (2 : ℝ) ^ p * η ^ (-p) := by
      rw [div_eq_mul_inv, Real.mul_rpow hη.le (by positivity), Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, mul_comm]
    have hη_exp : η ^ (-p) * η⁻¹ = η ^ (-p - 1) := by
      rw [← Real.rpow_neg_one η, ← Real.rpow_add hη, sub_eq_add_neg]
    calc (#K : ℝ) ≤ max C_R 1 * (η / 2) ^ (-p) * (N : ℝ)⁻¹ * (M : ℝ) := hle1
      _ ≤ max C_R 1 * ((2 : ℝ) ^ p * η ^ (-p)) * (N : ℝ)⁻¹ * (17 * (N : ℝ) * η⁻¹) := by
          rw [hη2]; gcongr
      _ = (17 * max C_R 1 * (2 : ℝ) ^ p) * ((N : ℝ)⁻¹ * (N : ℝ)) * (η ^ (-p) * η⁻¹) := by ring
      _ = (17 * max C_R 1 * (2 : ℝ) ^ p) * η ^ (-p - 1) := by
          rw [inv_mul_cancel₀ hNpos.ne', mul_one, hη_exp]
  let Γ : Finset ℝ := K.image x
  have hΓ_le : (#Γ : ℝ) ≤ (#K : ℝ) := by exact_mod_cast Finset.card_image_le
  let W : ℕ := ⌊(ε / 2) * (N : ℝ)⌋₊
  have hsub_bohr : _root_.Int.bohrFinset (W : ℤ) Γ (ε / 2) ⊆ bohrSet N S ε := by
    intro n hn; rw [_root_.Int.mem_bohrFinset_iff] at hn
    rcases hn with ⟨hn1, hn2, hΓn⟩
    have hn_abs_R : |(n : ℝ)| ≤ (ε / 2) * (N : ℝ) := by
      have h1 : -(W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : -(W : ℤ) ≤ n)
      have h2 : (n : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : n ≤ (W : ℤ))
      exact (abs_le.mpr ⟨h1, h2⟩).trans (Nat.floor_le (by positivity))
    rw [mem_bohrSet_iff_abs]
    refine ⟨by linarith [(abs_le.mp hn_abs_R).1, mul_nonneg hε.le hNpos.le],
      by linarith [(abs_le.mp hn_abs_R).2, mul_nonneg hε.le hNpos.le], fun α hα ↦ ?_⟩
    obtain ⟨hk_lt, hα_bin⟩ := mem_binIco_floor hM_pos (hφ_mem α).1 (hφ_mem α).2
    have hex : ∃ α' ∈ S, φ α' ∈ binIco M ⌊φ α * (M : ℝ)⌋₊ := ⟨α, hα, hα_bin⟩
    let γ : ℝ := x ⌊φ α * (M : ℝ)⌋₊
    have hγ_mem : γ ∈ Γ :=
      Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hex⟩)
    have hγ_bin : γ ∈ binIco M ⌊φ α * (M : ℝ)⌋₊ := by
      have hγ_eq : γ = φ (Classical.choose hex) := by simp [γ, x, hex]
      exact hγ_eq ▸ (Classical.choose_spec hex).2
    let αk : _root_.AddCircle (1 : ℝ) := (γ : _root_.AddCircle (1 : ℝ))
    have hdiff_norm : ‖α - αk‖ ≤ (M : ℝ)⁻¹ := by
      rw [← hφ_coe α]; exact norm_sub_le_of_mem_binIco hM_pos hα_bin hγ_bin
    have h1 : ‖n • (α - αk)‖ ≤ ε / 2 := by
      calc ‖n • (α - αk)‖ ≤ |(n : ℝ)| * ‖α - αk‖ := AddCircle.norm_zsmul_le n (α - αk)
        _ ≤ ((ε / 2) * (N : ℝ)) * (η / (4 * Real.pi * (N : ℝ))) :=
            mul_le_mul hn_abs_R (hdiff_norm.trans hM_inv) (norm_nonneg _) (by positivity)
        _ = (ε / 2) * (η / (4 * Real.pi)) := by
            have hNne : (N : ℝ) ≠ 0 := hNpos.ne'; field_simp
        _ ≤ (ε / 2) * 1 := by
            gcongr
            exact div_le_one_of_le₀ (hη1.trans (by linarith [Real.two_le_pi])) (by positivity)
        _ = ε / 2 := mul_one _
    have h2 : ‖n • αk‖ ≤ ε / 2 := by
      have hcoe : n • αk = ((γ * (n : ℝ) : ℝ) : _root_.AddCircle (1 : ℝ)) := by
        dsimp [αk]; rw [← _root_.AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm]
      rw [hcoe, UnitAddCircle.norm_eq, ← Real.distInt_def]; exact hΓn γ hγ_mem
    calc ‖n • α‖ = ‖n • (α - αk) + n • αk‖ := by rw [← smul_add, sub_add_cancel]
      _ ≤ ‖n • (α - αk)‖ + ‖n • αk‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  have hpig := _root_.Int.card_bohrFinset_ge_pigeonhole W Γ (by positivity : 0 < ε / 2)
  have hW_gt : (ε / 2) * (N : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one ((ε / 2) * (N : ℝ))).le
  have hcard_bohr : ((_root_.Int.bohrFinset (W : ℤ) Γ (ε / 2)).card : ℝ) ≤ #(bohrSet N S ε) := by
    exact_mod_cast Finset.card_le_card hsub_bohr
  have hN_le : (N : ℝ) ≤ ε ^ (-(2 + 3 * (#Γ : ℝ))) * #(bohrSet N S ε) := by
    have h1 : (ε / 2) * (N : ℝ) ≤ (max 1 ⌈1 / (ε / 2)⌉₊ : ℝ) ^ #Γ * #(bohrSet N S ε) :=
      hW_gt.trans (hpig.trans (mul_le_mul_of_nonneg_left hcard_bohr (by positivity)))
    have h2 : (N : ℝ) ≤ (2 / ε) * (max 1 ⌈1 / (ε / 2)⌉₊ : ℝ) ^ #Γ * #(bohrSet N S ε) := by
      have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / ε)
      have hcancel : (2 / ε) * ((ε / 2) * (N : ℝ)) = (N : ℝ) := by field_simp
      rw [hcancel] at h1'; exact h1'.trans_eq (by ring)
    exact h2.trans (mul_le_mul_of_nonneg_right (inv_rpow_le_bohr_factor hε hε1 #Γ)
      (Nat.cast_nonneg _))
  have hpow_le : ε ^ (2 + 3 * (#Γ : ℝ)) * (N : ℝ) ≤ #(bohrSet N S ε) := by
    have hmul :=
      mul_le_mul_of_nonneg_left hN_le (Real.rpow_pos_of_pos hε (2 + 3 * (#Γ : ℝ))).le
    have hcancel : ε ^ (2 + 3 * (#Γ : ℝ)) * ε ^ (-(2 + 3 * (#Γ : ℝ))) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hη_ge1 : 1 ≤ η ^ (-p - 1) := by
    rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hη.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hη (p + 1))).mpr
      (Real.rpow_le_one hη.le hη1 (by positivity))
  have hΓle : (#Γ : ℝ) ≤ (17 * max C_R 1 * (2 : ℝ) ^ p) * η ^ (-p - 1) := hΓ_le.trans hK_card
  have hexp_bound : 2 + 3 * (#Γ : ℝ) ≤ C * η ^ (-p - 1) := by
    calc 2 + 3 * (#Γ : ℝ)
        ≤ 2 * η ^ (-p - 1) + 3 * ((17 * max C_R 1 * (2 : ℝ) ^ p) * η ^ (-p - 1)) := by linarith
      _ = C * η ^ (-p - 1) := by dsimp [C]; ring
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hε (hε1.trans (by norm_num)) hexp_bound)
    hNpos.le).trans hpow_le

/-! ### Bohr Convolution Averaging and Uniform Fourier Approximation -/

/-- Normalized uniform probability measure on `bohrSet N S ε`, equal to `|B|⁻¹ 1_B`. -/
noncomputable def bohrAvg (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) : ℤ → ℝ :=
  ((#(bohrSet N S ε) : ℝ)⁻¹) • fun n ↦ if n ∈ bohrSet N S ε then 1 else 0

theorem bohrAvg_def (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) :
    bohrAvg N S ε =
      ((#(bohrSet N S ε) : ℝ)⁻¹) • fun n ↦ if n ∈ bohrSet N S ε then 1 else 0 := by rfl

@[simp, grind =] theorem bohrAvg_apply (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ)))
    (ε : ℝ) (n : ℤ) :
    bohrAvg N S ε n = if n ∈ bohrSet N S ε then (#(bohrSet N S ε) : ℝ)⁻¹ else 0 := by
  simp [bohrAvg_def]

/-- Pointwise nonnegativity of `bohrAvg`. -/
theorem bohrAvg_nonneg (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) (n : ℤ) :
    0 ≤ bohrAvg N S ε n := by rw [bohrAvg_apply]; split_ifs <;> positivity

/-- Support containment: `bohrAvg N S ε` vanishes outside `bohrSet N S ε`. -/
theorem bohrAvg_support (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) (ε : ℝ) :
    ∀ n ∉ bohrSet N S ε, bohrAvg N S ε n = 0 := fun n hn ↦ by simp [hn]

private lemma sum_bohrAvg_eq_one_of_nonempty {N : ℕ} {S : Set (_root_.AddCircle (1 : ℝ))}
    {ε : ℝ} (hne : (bohrSet N S ε).Nonempty) :
    (∑' n : ℤ, bohrAvg N S ε n) = 1 := by
  have hpos : (0 : ℝ) < (#(bohrSet N S ε) : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [tsum_eq_sum (s := bohrSet N S ε) (bohrAvg_support N S ε)]
  calc ∑ n ∈ bohrSet N S ε, bohrAvg N S ε n
      = ∑ _n ∈ bohrSet N S ε, (#(bohrSet N S ε) : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    _ = (#(bohrSet N S ε) : ℝ) * (#(bohrSet N S ε) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- Total `ℓ¹` mass `∑' n, bohrAvg N S ε n = 1` whenever `0 ≤ ε`. -/
theorem tsum_bohrAvg (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ))) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑' n : ℤ, bohrAvg N S ε n) = 1 :=
  sum_bohrAvg_eq_one_of_nonempty (bohrSet_nonempty N S hε)

/-- Uniform Fourier norm bound `‖\widehat{bohrAvg}‖_∞ ≤ 1` for all `N, S, ε`. -/
theorem realFourierSupNorm_bohrAvg_le_one (N : ℕ) (S : Set (_root_.AddCircle (1 : ℝ)))
    (ε : ℝ) : Int.realFourierSupNorm (bohrAvg N S ε) ≤ 1 := by
  rw [Int.realFourierSupNorm_eq_tsum (bohrAvg_support N S ε) (bohrAvg_nonneg N S ε)]
  by_cases hne : (bohrSet N S ε).Nonempty
  · exact (sum_bohrAvg_eq_one_of_nonempty hne).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [tsum_eq_sum (s := bohrSet N S ε) (bohrAvg_support N S ε), hne, Finset.sum_empty]
    norm_num

/-- For `0 ≤ ε` and any frequency `α ∈ S`, `‖\widehat{bohrAvg}(α) - 1‖ ≤ 2π ε`. -/
theorem norm_realFourierTransform_bohrAvg_sub_one_le {N : ℕ}
    {S : Set (_root_.AddCircle (1 : ℝ))} {ε : ℝ} (hε : 0 ≤ ε)
    {α : _root_.AddCircle (1 : ℝ)} (hα : α ∈ S) :
    ‖Int.realFourierTransform (bohrAvg N S ε) α - 1‖ ≤ 2 * Real.pi * ε := by
  have hpos : (0 : ℝ) < (#(bohrSet N S ε) : ℝ) := Nat.cast_pos.mpr (card_bohrSet_pos N S hε)
  have hone : (1 : ℂ) = ∑ _n ∈ bohrSet N S ε, ((#(bohrSet N S ε) : ℝ)⁻¹ : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; exact_mod_cast (mul_inv_cancel₀ hpos.ne').symm
  rw [Int.realFourierTransform_eq_sum (bohrAvg_support N S ε) α]
  have hsum_eq : ∑ n ∈ bohrSet N S ε, (bohrAvg N S ε n : ℂ) * fourier (T := (1 : ℝ)) n α =
      ∑ n ∈ bohrSet N S ε, ((#(bohrSet N S ε) : ℝ)⁻¹ : ℂ) * fourier (T := (1 : ℝ)) n α :=
    Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  rw [hsum_eq]; conv_lhs => rw [hone, ← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ bohrSet N S ε,
          (((#(bohrSet N S ε) : ℝ)⁻¹ : ℂ) * fourier (T := (1 : ℝ)) n α -
            ((#(bohrSet N S ε) : ℝ)⁻¹ : ℂ))‖
      ≤ ∑ n ∈ bohrSet N S ε,
          ‖((#(bohrSet N S ε) : ℝ)⁻¹ : ℂ) * (fourier (T := (1 : ℝ)) n α - 1)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by rw [mul_sub_one])
    _ ≤ ∑ _n ∈ bohrSet N S ε, (#(bohrSet N S ε) : ℝ)⁻¹ * (2 * Real.pi * ε) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (AddCircle.norm_fourier_sub_one_le n α).trans
          (mul_le_mul_of_nonneg_left ((mem_bohrSet_iff.mp hn).2.2 α hα) (by positivity))
    _ = 2 * Real.pi * ε := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma norm_realFourierTransform_le_tsum_majorant {N : ℕ} {ν f : ℤ → ℝ}
    (hν : Int.IsMajorant N ν) (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n)
    (α : _root_.AddCircle (1 : ℝ)) :
    ‖Int.realFourierTransform f α‖ ≤ ∑' n : ℤ, ν n := by
  have hf_supp := support_subset_intervalIcc_of_le hν hf0 hfν
  have hν_supp : ∀ n ∉ Int.intervalIcc N, ν n = 0 := (Int.isMajorant_iff.mp hν).2.1
  rw [Int.realFourierTransform_eq_sum hf_supp α, tsum_eq_sum (s := Int.intervalIcc N) hν_supp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf0 n)]
  exact hfν n

private lemma norm_mul_one_sub_fourier_bohrAvg_le {N : ℕ} {ν f : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (k : ℕ) (hk : k = 1 ∨ k = 2) (α : _root_.AddCircle (1 : ℝ)) :
    let S := largeSpectrum f (η * ∑' n : ℤ, ν n)
    ‖Int.realFourierTransform f α‖ *
        ‖1 - Int.realFourierTransform (bohrAvg N S ε) α ^ k‖ ≤
      (2 * η + 2 * (k : ℝ) * Real.pi * ε) * ∑' n : ℤ, ν n := by
  intro S
  have hM_nn : 0 ≤ ∑' n : ℤ, ν n := tsum_nonneg (Int.isMajorant_iff.mp hν).1
  have hσ_le : ‖Int.realFourierTransform (bohrAvg N S ε) α‖ ≤ 1 :=
    (Int.norm_realFourierTransform_le_realFourierSupNorm _ α).trans
      (realFourierSupNorm_bohrAvg_le_one N S ε)
  by_cases hα : α ∈ S
  · have h2 : ‖1 - Int.realFourierTransform (bohrAvg N S ε) α‖ ≤ 2 * Real.pi * ε := by
      rw [norm_sub_rev]; exact norm_realFourierTransform_bohrAvg_sub_one_le hε hα
    have hdiff_le :
        ‖1 - Int.realFourierTransform (bohrAvg N S ε) α ^ k‖ ≤ 2 * (k : ℝ) * Real.pi * ε := by
      rcases hk with rfl | rfl
      · simpa using h2
      · have h1 : ‖1 + Int.realFourierTransform (bohrAvg N S ε) α‖ ≤ 2 :=
          (norm_add_le _ _).trans (by rw [norm_one]; linarith)
        have hfac : 1 - Int.realFourierTransform (bohrAvg N S ε) α ^ 2 =
            (1 + Int.realFourierTransform (bohrAvg N S ε) α) *
              (1 - Int.realFourierTransform (bohrAvg N S ε) α) := by ring
        rw [hfac, norm_mul]
        calc _ ≤ 2 * (2 * Real.pi * ε) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 2 * ((2 : ℕ) : ℝ) * Real.pi * ε := by norm_num; ring
    have hf_le := norm_realFourierTransform_le_tsum_majorant hν hf0 hfν α
    calc ‖Int.realFourierTransform f α‖ *
            ‖1 - Int.realFourierTransform (bohrAvg N S ε) α ^ k‖
        ≤ (∑' n : ℤ, ν n) * (2 * (k : ℝ) * Real.pi * ε) :=
          mul_le_mul hf_le hdiff_le (norm_nonneg _) hM_nn
      _ ≤ (2 * η + 2 * (k : ℝ) * Real.pi * ε) * ∑' n : ℤ, ν n := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hM_nn
  · have hf_lt : ‖Int.realFourierTransform f α‖ ≤ η * ∑' n : ℤ, ν n := by
      rw [mem_largeSpectrum_iff, not_le] at hα; exact hα.le
    have h1 : ‖1 - Int.realFourierTransform (bohrAvg N S ε) α ^ k‖ ≤ 2 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖Int.realFourierTransform (bohrAvg N S ε) α‖ ^ k := by
            simpa [norm_pow] using
              norm_sub_le (1 : ℂ) (Int.realFourierTransform (bohrAvg N S ε) α ^ k)
        _ ≤ 1 + 1 ^ k := by rw [norm_one]; gcongr
        _ = 2 := by norm_num
    calc ‖Int.realFourierTransform f α‖ *
            ‖1 - Int.realFourierTransform (bohrAvg N S ε) α ^ k‖
        ≤ (η * ∑' n : ℤ, ν n) * 2 := mul_le_mul hf_lt h1 (norm_nonneg _) (mul_nonneg hη hM_nn)
      _ = (2 * η) * ∑' n : ℤ, ν n := by ring
      _ ≤ (2 * η + 2 * (k : ℝ) * Real.pi * ε) * ∑' n : ℤ, ν n := by
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          have hpi : 0 ≤ 2 * (k : ℝ) * Real.pi * ε := mul_nonneg (by positivity) hε
          linarith

/-- Shared single-convolution Fourier approximation bound (used in Sections 3 and 4): for
`0 ≤ f ≤ ν` with `Int.IsMajorant N ν`, `0 ≤ η`, `0 ≤ ε`, and `S = largeSpectrum f (η ‖ν‖₁)`,
`‖\hat{f} - \widehat{f * σ}‖_∞ ≤ (2 η + 2π ε) ‖ν‖₁`. -/
theorem realFourierSupNorm_sub_conv_bohr_le {N : ℕ} {ν : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    {f : ℤ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) {η ε : ℝ} (hη : 0 ≤ η)
    (hε : 0 ≤ ε) :
    let S := largeSpectrum f (η * ∑' n : ℤ, ν n)
    Int.realFourierSupNorm (f - Int.intConv f (bohrAvg N S ε)) ≤
      (2 * η + 2 * Real.pi * ε) * ∑' n : ℤ, ν n := by
  intro S
  have hf_supp := support_subset_intervalIcc_of_le hν hf0 hfν
  have hσ_supp := bohrAvg_support N S ε
  have hf_sum : Summable f := Int.summable_of_support_subset_finset (S := Int.intervalIcc N)
    fun n hn ↦ Classical.not_not.mp fun hnot ↦ hn (hf_supp n hnot)
  have hconv_sum : Summable (Int.intConv f (bohrAvg N S ε)) :=
    Int.summable_of_support_subset_finset (Int.support_intConv_subset hf_supp hσ_supp)
  rw [Int.realFourierSupNorm_le_iff]; intro α
  rw [Int.realFourierTransform_sub hf_sum hconv_sum α,
    Int.realFourierTransform_intConv hf_supp hσ_supp α, ← pow_one (Int.realFourierTransform _ α),
    ← mul_one_sub, norm_mul]
  simpa using norm_mul_one_sub_fourier_bohrAvg_le hν hf0 hfν hη hε 1 (Or.inl rfl) α

/-- Shared double-convolution Fourier approximation bound (used in Section 2): for `0 ≤ f ≤ ν`
with `Int.IsMajorant N ν`, `0 ≤ η`, `0 ≤ ε`, and `S = largeSpectrum f (η ‖ν‖₁)`,
`‖\hat{f} - \widehat{(f * σ) * σ}‖_∞ ≤ (2 η + 4π ε) ‖ν‖₁`. -/
theorem realFourierSupNorm_sub_conv_conv_bohr_le {N : ℕ} {ν : ℤ → ℝ} (hν : Int.IsMajorant N ν)
    {f : ℤ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfν : ∀ n, f n ≤ ν n) {η ε : ℝ} (hη : 0 ≤ η)
    (hε : 0 ≤ ε) :
    let S := largeSpectrum f (η * ∑' n : ℤ, ν n)
    Int.realFourierSupNorm (f - Int.intConv (Int.intConv f (bohrAvg N S ε)) (bohrAvg N S ε)) ≤
      (2 * η + 4 * Real.pi * ε) * ∑' n : ℤ, ν n := by
  intro S
  have hf_supp := support_subset_intervalIcc_of_le hν hf0 hfν
  have hσ_supp := bohrAvg_support N S ε
  have hconv1_supp : ∀ n ∉ Int.intervalIcc N + bohrSet N S ε,
      Int.intConv f (bohrAvg N S ε) n = 0 := fun n hn ↦ by
    by_contra hne; exact hn (Int.support_intConv_subset hf_supp hσ_supp hne)
  have hf_sum : Summable f := Int.summable_of_support_subset_finset (S := Int.intervalIcc N)
    fun n hn ↦ Classical.not_not.mp fun hnot ↦ hn (hf_supp n hnot)
  have hconv2_sum : Summable (Int.intConv (Int.intConv f (bohrAvg N S ε)) (bohrAvg N S ε)) :=
    Int.summable_of_support_subset_finset (Int.support_intConv_subset hconv1_supp hσ_supp)
  rw [Int.realFourierSupNorm_le_iff]; intro α
  rw [Int.realFourierTransform_sub hf_sum hconv2_sum α,
    Int.realFourierTransform_intConv hconv1_supp hσ_supp α,
    Int.realFourierTransform_intConv hf_supp hσ_supp α, mul_assoc, ← sq, ← mul_one_sub, norm_mul]
  have h := norm_mul_one_sub_fourier_bohrAvg_le hν hf0 hfν hη hε 2 (Or.inr rfl) α
  dsimp only at h
  refine h.trans_eq ?_
  norm_num

end Papers.arxiv_1509_09200
