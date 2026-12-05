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

public import Papers.arxiv_1509_09200.Fourier

/-!
# Majorant, Decay, Restriction, and Correlation Hypotheses

Formalizes the standing majorant hypotheses from Sections 1–4 of Sean Prendiville's
*Four variants of the Fourier-analytic transference principle* (`arXiv:1509.09200v1`),
strictly inside `namespace Papers.arxiv_1509_09200`: asymptotic and single-scale majorants
(`Int.IsMajorantSeq`, `Int.IsMajorant`), Fourier decay (`Int.HasFourierDecay`), restriction
estimates (`Int.HasRestrictionEstimate`), two-point and $k$-point correlation estimates
(`Int.HasTwoPointCorrelation`, `Int.HasMultiPointCorrelation`), and $L^2$/$L^\infty$-boundedness
(`Int.HasL2Boundedness`, `Int.HasLInfBoundedness`), together with interval-indicator witnesses.

## Main declarations

- `Papers.arxiv_1509_09200.Int.IsMajorantSeq`,
  `Papers.arxiv_1509_09200.Int.IsMajorant`,
  `Papers.arxiv_1509_09200.Int.IsMajorantSeq.eventually_isMajorant`,
  `Papers.arxiv_1509_09200.Int.isMajorant_intervalIndicator`
- `Papers.arxiv_1509_09200.Int.HasFourierDecay`,
  `Papers.arxiv_1509_09200.Int.HasFourierDecay.abs_tsum_sub_le`,
  `Papers.arxiv_1509_09200.Int.HasFourierDecay.isMajorant`
- `Papers.arxiv_1509_09200.Int.HasRestrictionEstimate`,
  `Papers.arxiv_1509_09200.Int.hasRestrictionEstimate_intervalIndicator_two`
- `Papers.arxiv_1509_09200.Int.HasTwoPointCorrelation`,
  `Papers.arxiv_1509_09200.Int.hasTwoPointCorrelation_intervalIndicator`,
  `Papers.arxiv_1509_09200.Int.HasL2Boundedness`
- `Papers.arxiv_1509_09200.Int.HasMultiPointCorrelation`,
  `Papers.arxiv_1509_09200.Int.hasTwoPointCorrelation_of_hasMultiPointCorrelation`,
  `Papers.arxiv_1509_09200.Int.hasMultiPointCorrelation_intervalIndicator`,
  `Papers.arxiv_1509_09200.Int.HasLInfBoundedness`,
  `Papers.arxiv_1509_09200.Int.HasLInfBoundedness.hasL2Boundedness`

## Source correspondence

`BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- `\label{L1 assumption}` (Definition 1.1, eq. (1.9), lines 125–130): `Int.IsMajorantSeq`,
  `Int.IsMajorant`, `Int.IsMajorantSeq.eventually_isMajorant`, `Int.isMajorant_intervalIndicator`
- `\label{green approx sec}` (Definitions 2.1–2.2, lines 262–277): `Int.HasFourierDecay`,
  `Int.HasFourierDecay.abs_tsum_sub_le`, `Int.HasFourierDecay.isMajorant`,
  `Int.HasRestrictionEstimate`, `Int.hasRestrictionEstimate_intervalIndicator_two`
- `\label{HDR approx sec}` (`\label{two point correlation}` and `\label{L2 level}`, Definitions
  3.1–3.2, lines 394–409): `Int.HasTwoPointCorrelation`,
  `Int.hasTwoPointCorrelation_intervalIndicator`, `Int.HasL2Boundedness`
- `\label{naslund section}` (`\label{many point correlation}`, Definitions 4.2–4.3, lines 513–526):
  `Int.HasMultiPointCorrelation`, `Int.hasTwoPointCorrelation_of_hasMultiPointCorrelation`,
  `Int.hasMultiPointCorrelation_intervalIndicator`, `Int.HasLInfBoundedness`,
  `Int.HasLInfBoundedness.hasL2Boundedness`
-/

public section

namespace Papers.arxiv_1509_09200

namespace Int

/-- Asymptotic majorant sequence `ν_N : ℤ → ℝ` supported on `S_N ⊆ [N]` with
`∑' n, ν_N(n) = (1 + o(1)) N` as `N → ∞`. -/
def IsMajorantSeq (S : ℕ → Finset ℤ) (ν : ℕ → ℤ → ℝ) : Prop :=
  (∀ N, S N ⊆ Int.intervalIcc N) ∧ (∀ N n, 0 ≤ ν N n) ∧ (∀ N n, n ∉ S N → ν N n = 0) ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun N : ℕ ↦ (∑' n : ℤ, ν N n) - (N : ℝ)) (fun N : ℕ ↦ (N : ℝ))

theorem isMajorantSeq_def (S : ℕ → Finset ℤ) (ν : ℕ → ℤ → ℝ) :
    Int.IsMajorantSeq S ν =
      ((∀ N, S N ⊆ Int.intervalIcc N) ∧ (∀ N n, 0 ≤ ν N n) ∧ (∀ N n, n ∉ S N → ν N n = 0) ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun N : ℕ ↦ (∑' n : ℤ, ν N n) - (N : ℝ)) (fun N : ℕ ↦ (N : ℝ))) := by rfl

@[simp, grind =] theorem isMajorantSeq_iff {S : ℕ → Finset ℤ} {ν : ℕ → ℤ → ℝ} :
    Int.IsMajorantSeq S ν ↔
      (∀ N, S N ⊆ Int.intervalIcc N) ∧ (∀ N n, 0 ≤ ν N n) ∧ (∀ N n, n ∉ S N → ν N n = 0) ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun N : ℕ ↦ (∑' n : ℤ, ν N n) - (N : ℝ)) (fun N : ℕ ↦ (N : ℝ)) := by exact Iff.rfl

/-- Quantitative single-scale majorant on `[N]`: a nonnegative function `ν : ℤ → ℝ` supported in
`Int.intervalIcc N` satisfying `(1 / 2) N ≤ ∑' n, ν(n) ≤ 2 N`. -/
def IsMajorant (N : ℕ) (ν : ℤ → ℝ) : Prop :=
  (∀ n, 0 ≤ ν n) ∧ (∀ n, n ∉ Int.intervalIcc N → ν n = 0) ∧
    (1 / 2 : ℝ) * (N : ℝ) ≤ ∑' n : ℤ, ν n ∧ ∑' n : ℤ, ν n ≤ 2 * (N : ℝ)

theorem isMajorant_def (N : ℕ) (ν : ℤ → ℝ) :
    Int.IsMajorant N ν =
      ((∀ n, 0 ≤ ν n) ∧ (∀ n, n ∉ Int.intervalIcc N → ν n = 0) ∧
        (1 / 2 : ℝ) * (N : ℝ) ≤ ∑' n : ℤ, ν n ∧ ∑' n : ℤ, ν n ≤ 2 * (N : ℝ)) := by rfl

@[simp, grind =] theorem isMajorant_iff {N : ℕ} {ν : ℤ → ℝ} :
    Int.IsMajorant N ν ↔
      (∀ n, 0 ≤ ν n) ∧ (∀ n, n ∉ Int.intervalIcc N → ν n = 0) ∧
        (1 / 2 : ℝ) * (N : ℝ) ≤ ∑' n : ℤ, ν n ∧ ∑' n : ℤ, ν n ≤ 2 * (N : ℝ) := by exact Iff.rfl

/-- Every single-scale majorant on `[N]` with `1 ≤ N` has strictly positive `ℓ¹` mass. -/
theorem IsMajorant.tsum_pos {N : ℕ} {ν : ℤ → ℝ} (h : Int.IsMajorant N ν) (hN : 1 ≤ N) :
    0 < ∑' n : ℤ, ν n :=
  (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))).trans_le h.2.2.1

/-- Every single-scale majorant on `[N]` is summable. -/
theorem IsMajorant.summable {N : ℕ} {ν : ℤ → ℝ} (h : Int.IsMajorant N ν) : Summable ν :=
  summable_of_ne_finset_zero (s := Int.intervalIcc N) h.2.1

/-- Every asymptotic majorant sequence `Int.IsMajorantSeq S ν` eventually satisfies the
quantitative single-scale majorant condition `Int.IsMajorant N (ν N)`. -/
theorem IsMajorantSeq.eventually_isMajorant {S : ℕ → Finset ℤ} {ν : ℕ → ℤ → ℝ}
    (h : Int.IsMajorantSeq S ν) : ∀ᶠ N in Filter.atTop, Int.IsMajorant N (ν N) := by
  rcases h with ⟨hS, hnonneg, hsupp, ho⟩
  filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1 / 2)] with N hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  simp only [Real.norm_eq_abs, abs_of_nonneg hN0] at hN
  rcases abs_sub_le_iff.mp hN with ⟨hupper, hlower⟩
  exact ⟨hnonneg N, fun n hn ↦ hsupp N n fun hm ↦ hn (hS N hm), by linarith, by linarith⟩

/-- The interval indicator `Int.intervalIndicator N` is a quantitative majorant on `[N]`. -/
theorem isMajorant_intervalIndicator (N : ℕ) : Int.IsMajorant N (Int.intervalIndicator N) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨intervalIndicator_nonneg N, fun _ ↦ intervalIndicator_of_notMem, ?_, ?_⟩ <;>
    rw [tsum_intervalIndicator] <;> linarith

/-- Fourier decay of level `θ` on `[N]`: `‖\hat{ν} - \hat{1}_{[N]}‖_∞ ≤ θ N`. -/
def HasFourierDecay (N : ℕ) (ν : ℤ → ℝ) (θ : ℝ) : Prop :=
  Int.realFourierSupNorm (ν - Int.intervalIndicator N) ≤ θ * (N : ℝ)

theorem hasFourierDecay_def (N : ℕ) (ν : ℤ → ℝ) (θ : ℝ) :
    Int.HasFourierDecay N ν θ =
      (Int.realFourierSupNorm (ν - Int.intervalIndicator N) ≤ θ * (N : ℝ)) := by rfl

@[simp, grind =] theorem hasFourierDecay_iff {N : ℕ} {ν : ℤ → ℝ} {θ : ℝ} :
    Int.HasFourierDecay N ν θ ↔
      Int.realFourierSupNorm (ν - Int.intervalIndicator N) ≤ θ * (N : ℝ) := by exact Iff.rfl

/-- If a finitely supported function `ν` has Fourier decay of level `θ`, then its `ℓ¹` sum
satisfies `|(∑' n, ν n) - N| ≤ θ N`. -/
theorem HasFourierDecay.abs_tsum_sub_le {N : ℕ} {ν : ℤ → ℝ} {θ : ℝ}
    (h : Int.HasFourierDecay N ν θ) {S : Finset ℤ} (hS : ∀ n ∉ S, ν n = 0) :
    |(∑' n : ℤ, ν n) - (N : ℝ)| ≤ θ * (N : ℝ) := by
  calc |(∑' n : ℤ, ν n) - (N : ℝ)|
      = |(∑' n : ℤ, ν n) - (∑' n : ℤ, Int.intervalIndicator N n)| := by rw [tsum_intervalIndicator]
    _ ≤ Int.realFourierSupNorm (Int.intervalIndicator N - ν) :=
          abs_tsum_sub_tsum_le_realFourierSupNorm (fun _ ↦ intervalIndicator_of_notMem) hS
    _ = Int.realFourierSupNorm (ν - Int.intervalIndicator N) := realFourierSupNorm_sub_comm _ _
    _ ≤ θ * (N : ℝ) := h

/-- Any nonnegative function `ν` supported on `Int.intervalIcc N` with Fourier decay of level
`θ ≤ 1 / 2` satisfies `Int.IsMajorant N ν`. -/
theorem HasFourierDecay.isMajorant {N : ℕ} {ν : ℤ → ℝ} {θ : ℝ}
    (h : Int.HasFourierDecay N ν θ) (hθ : θ ≤ 1 / 2)
    (hν_nonneg : ∀ n, 0 ≤ ν n) (hν_supp : ∀ n, n ∉ Int.intervalIcc N → ν n = 0) :
    Int.IsMajorant N ν := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have habs : |(∑' n : ℤ, ν n) - (N : ℝ)| ≤ (1 / 2 : ℝ) * (N : ℝ) :=
    (h.abs_tsum_sub_le hν_supp).trans (mul_le_mul_of_nonneg_right hθ hN0)
  rcases abs_sub_le_iff.mp habs with ⟨hupper, hlower⟩
  exact ⟨hν_nonneg, hν_supp, by linarith, by linarith⟩

/-- Restriction estimate at exponent `p` with constant `C_R` on `[N]`: for every complex sequence
`φ : ℤ → ℂ` majorized pointwise by `‖φ n‖ ≤ ν n`,
`∫ α, ‖\hat{φ}(α)‖^p dα ≤ C_R (∑' n, ν n)^p N⁻¹`. -/
def HasRestrictionEstimate (N : ℕ) (ν : ℤ → ℝ) (p C_R : ℝ) : Prop :=
  ∀ φ : ℤ → ℂ, (∀ n : ℤ, ‖φ n‖ ≤ ν n) →
    ∫ α : _root_.AddCircle (1 : ℝ),
      ‖Int.fourierTransform φ α‖ ^ p ∂_root_.AddCircle.haarAddCircle ≤
      C_R * (∑' n : ℤ, ν n) ^ p * (N : ℝ)⁻¹

theorem hasRestrictionEstimate_def (N : ℕ) (ν : ℤ → ℝ) (p C_R : ℝ) :
    Int.HasRestrictionEstimate N ν p C_R =
      (∀ φ : ℤ → ℂ, (∀ n : ℤ, ‖φ n‖ ≤ ν n) →
        ∫ α : _root_.AddCircle (1 : ℝ),
          ‖Int.fourierTransform φ α‖ ^ p ∂_root_.AddCircle.haarAddCircle ≤
          C_R * (∑' n : ℤ, ν n) ^ p * (N : ℝ)⁻¹) := by rfl

@[simp, grind =] theorem hasRestrictionEstimate_iff {N : ℕ} {ν : ℤ → ℝ} {p C_R : ℝ} :
    Int.HasRestrictionEstimate N ν p C_R ↔
      ∀ φ : ℤ → ℂ, (∀ n : ℤ, ‖φ n‖ ≤ ν n) →
        ∫ α : _root_.AddCircle (1 : ℝ),
          ‖Int.fourierTransform φ α‖ ^ p ∂_root_.AddCircle.haarAddCircle ≤
          C_R * (∑' n : ℤ, ν n) ^ p * (N : ℝ)⁻¹ := by exact Iff.rfl

/-- For `1 ≤ N`, the interval indicator `Int.intervalIndicator N` satisfies the restriction
estimate at exponent `p = 2` with constant `C_R = 1` via Parseval's identity. -/
theorem hasRestrictionEstimate_intervalIndicator_two {N : ℕ} (hN : 1 ≤ N) :
    Int.HasRestrictionEstimate N (Int.intervalIndicator N) 2 1 := by
  intro φ hφ
  have hsupp : ∀ n ∉ Int.intervalIcc N, φ n = 0 := fun n hn ↦
    norm_le_zero_iff.mp ((hφ n).trans (intervalIndicator_of_notMem hn).le)
  have hrpow : (fun α : _root_.AddCircle (1 : ℝ) ↦ ‖Int.fourierTransform φ α‖ ^ (2 : ℝ)) =
      fun α ↦ ‖Int.fourierTransform φ α‖ ^ (2 : ℕ) := funext fun _ ↦ Real.rpow_two _
  rw [hrpow, integral_norm_fourierTransform_sq hsupp,
    tsum_eq_sum (s := Int.intervalIcc N) fun n hn ↦ by simp [hsupp n hn],
    tsum_intervalIndicator, Real.rpow_two]
  have hsum_le : ∑ n ∈ Int.intervalIcc N, ‖φ n‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ n ∈ Int.intervalIcc N, ‖φ n‖ ^ 2
        ≤ ∑ _n ∈ Int.intervalIcc N, (1 : ℝ) := Finset.sum_le_sum fun n hn ↦ by
            have hle1 : ‖φ n‖ ≤ 1 := (hφ n).trans (intervalIndicator_of_mem hn).le
            nlinarith [norm_nonneg (φ n)]
      _ = (N : ℝ) := by rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_one]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [one_mul, sq, mul_assoc, mul_inv_cancel₀ hNne, mul_one]

/-- Two-point correlation estimate on `[N]` with constant `C_corr`: for every nonzero shift
`m ≠ 0`, `∑' n, ν(n) ν(n + m) ≤ C_corr N`. -/
def HasTwoPointCorrelation (N : ℕ) (ν : ℤ → ℝ) (C_corr : ℝ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∑' n : ℤ, ν n * ν (n + m) ≤ C_corr * (N : ℝ)

theorem hasTwoPointCorrelation_def (N : ℕ) (ν : ℤ → ℝ) (C_corr : ℝ) :
    Int.HasTwoPointCorrelation N ν C_corr =
      (∀ m : ℤ, m ≠ 0 → ∑' n : ℤ, ν n * ν (n + m) ≤ C_corr * (N : ℝ)) := by rfl

@[simp, grind =] theorem hasTwoPointCorrelation_iff {N : ℕ} {ν : ℤ → ℝ} {C_corr : ℝ} :
    Int.HasTwoPointCorrelation N ν C_corr ↔
      ∀ m : ℤ, m ≠ 0 → ∑' n : ℤ, ν n * ν (n + m) ≤ C_corr * (N : ℝ) := by exact Iff.rfl

/-- `L²`-boundedness of level `θ` on `[N]`: `∑' n, ν(n)^2 ≤ θ N^2`. -/
def HasL2Boundedness (N : ℕ) (ν : ℤ → ℝ) (θ : ℝ) : Prop :=
  ∑' n : ℤ, ν n ^ 2 ≤ θ * (N : ℝ) ^ 2

theorem hasL2Boundedness_def (N : ℕ) (ν : ℤ → ℝ) (θ : ℝ) :
    Int.HasL2Boundedness N ν θ = (∑' n : ℤ, ν n ^ 2 ≤ θ * (N : ℝ) ^ 2) := by rfl

@[simp, grind =] theorem hasL2Boundedness_iff {N : ℕ} {ν : ℤ → ℝ} {θ : ℝ} :
    Int.HasL2Boundedness N ν θ ↔ ∑' n : ℤ, ν n ^ 2 ≤ θ * (N : ℝ) ^ 2 := by exact Iff.rfl

/-- Multi-point (`k`-point) correlation estimate on `[N]` with constant `C_corr`: for every
`1 ≤ l ≤ k` and every injective tuple `m : Fin l → ℤ`, `∑' n, ∏ i, ν(n + m i) ≤ C_corr N`. -/
def HasMultiPointCorrelation (N : ℕ) (ν : ℤ → ℝ) (k : ℕ) (C_corr : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ m : Fin l → ℤ, Function.Injective m →
    ∑' n : ℤ, (∏ i : Fin l, ν (n + m i)) ≤ C_corr * (N : ℝ)

theorem hasMultiPointCorrelation_def (N : ℕ) (ν : ℤ → ℝ) (k : ℕ) (C_corr : ℝ) :
    Int.HasMultiPointCorrelation N ν k C_corr =
      (∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ m : Fin l → ℤ, Function.Injective m →
        ∑' n : ℤ, (∏ i : Fin l, ν (n + m i)) ≤ C_corr * (N : ℝ)) := by rfl

@[simp, grind =] theorem hasMultiPointCorrelation_iff {N : ℕ} {ν : ℤ → ℝ} {k : ℕ} {C_corr : ℝ} :
    Int.HasMultiPointCorrelation N ν k C_corr ↔
      ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ m : Fin l → ℤ, Function.Injective m →
        ∑' n : ℤ, (∏ i : Fin l, ν (n + m i)) ≤ C_corr * (N : ℝ) := by exact Iff.rfl

/-- For `2 ≤ k`, any function satisfying the `k`-point correlation estimate also satisfies the
two-point correlation estimate with the same constant `C_corr`. -/
theorem hasTwoPointCorrelation_of_hasMultiPointCorrelation {N : ℕ} {ν : ℤ → ℝ} {k : ℕ}
    {C_corr : ℝ} (hk : 2 ≤ k) (h : Int.HasMultiPointCorrelation N ν k C_corr) :
    Int.HasTwoPointCorrelation N ν C_corr := by
  intro m hm
  let tup : Fin 2 → ℤ := fun i ↦ if (i : ℕ) = 0 then 0 else m
  have hinj : Function.Injective tup := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij.symm hm |
      exact absurd hij hm
  simpa only [Fin.prod_univ_two, tup, Fin.val_zero, ↓reduceIte, add_zero, Fin.val_one,
    one_ne_zero] using h 2 (by omega) hk tup hinj

/-- The interval indicator `Int.intervalIndicator N` satisfies the `k`-point correlation estimate
with constant `C_corr = 1` for every `N, k : ℕ`. -/
theorem hasMultiPointCorrelation_intervalIndicator (N k : ℕ) :
    Int.HasMultiPointCorrelation N (Int.intervalIndicator N) k 1 := by
  intro l hl _ m _
  let i₀ : Fin l := ⟨0, hl⟩
  let S : Finset ℤ := (Int.intervalIcc N).map ⟨fun t ↦ t - m i₀, sub_left_injective⟩
  have hsupp : ∀ n ∉ S, (∏ i : Fin l, Int.intervalIndicator N (n + m i)) = 0 := by
    intro n hn
    have hnot : n + m i₀ ∉ Int.intervalIcc N := fun hmem ↦
      hn (Finset.mem_map.mpr ⟨n + m i₀, hmem, by simp⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (intervalIndicator_of_notMem hnot)
  rw [tsum_eq_sum hsupp, one_mul]
  calc ∑ n ∈ S, (∏ i : Fin l, Int.intervalIndicator N (n + m i))
      ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦
          Finset.prod_le_one₀ (fun i _ ↦ intervalIndicator_nonneg N _)
            fun i _ ↦ intervalIndicator_le_one N _
    _ = (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_map, card_intervalIcc, nsmul_eq_mul, mul_one]

/-- The interval indicator `Int.intervalIndicator N` satisfies the two-point correlation estimate
with constant `C_corr = 1`. -/
theorem hasTwoPointCorrelation_intervalIndicator (N : ℕ) :
    Int.HasTwoPointCorrelation N (Int.intervalIndicator N) 1 :=
  hasTwoPointCorrelation_of_hasMultiPointCorrelation (by norm_num : 2 ≤ 2)
    (hasMultiPointCorrelation_intervalIndicator N 2)

/-- `L^\infty`-boundedness of level `θ` on `[N]`: `ν(n) ≤ θ N` for all `n : ℤ`. -/
def HasLInfBoundedness (N : ℕ) (ν : ℤ → ℝ) (θ : ℝ) : Prop := ∀ n : ℤ, ν n ≤ θ * (N : ℝ)

theorem hasLInfBoundedness_def (N : ℕ) (ν : ℤ → ℝ) (θ : ℝ) :
    Int.HasLInfBoundedness N ν θ = (∀ n : ℤ, ν n ≤ θ * (N : ℝ)) := by rfl

@[simp, grind =] theorem hasLInfBoundedness_iff {N : ℕ} {ν : ℤ → ℝ} {θ : ℝ} :
    Int.HasLInfBoundedness N ν θ ↔ ∀ n : ℤ, ν n ≤ θ * (N : ℝ) := by exact Iff.rfl

/-- Bridge from `L^\infty`-boundedness of level `θ` and `ℓ¹` bound `∑' n, ν(n) ≤ M N` to
`L²`-boundedness of level `M θ` for nonnegative summable `ν`. -/
theorem HasLInfBoundedness.hasL2Boundedness {N : ℕ} {ν : ℤ → ℝ} {θ M : ℝ}
    (h : Int.HasLInfBoundedness N ν θ) (hν_nonneg : ∀ n, 0 ≤ ν n)
    (hν_summable : Summable ν) (hν_sum : ∑' n : ℤ, ν n ≤ M * (N : ℝ)) :
    Int.HasL2Boundedness N ν (M * θ) := by
  rw [hasL2Boundedness_iff]
  have hθN_nonneg : 0 ≤ θ * (N : ℝ) := (hν_nonneg 0).trans (h 0)
  have hpoint : ∀ n : ℤ, ν n ^ 2 ≤ (θ * (N : ℝ)) * ν n := fun n ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (h n) (hν_nonneg n)
  have hsq_sum : Summable (fun n : ℤ ↦ ν n ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ sq_nonneg (ν n)) hpoint (hν_summable.mul_left _)
  calc ∑' n : ℤ, ν n ^ 2
      ≤ ∑' n : ℤ, (θ * (N : ℝ)) * ν n := hsq_sum.tsum_le_tsum hpoint (hν_summable.mul_left _)
    _ = (θ * (N : ℝ)) * ∑' n : ℤ, ν n := tsum_mul_left
    _ ≤ (θ * (N : ℝ)) * (M * (N : ℝ)) := mul_le_mul_of_nonneg_left hν_sum hθN_nonneg
    _ = M * θ * (N : ℝ) ^ 2 := by ring

end Int

end Papers.arxiv_1509_09200
