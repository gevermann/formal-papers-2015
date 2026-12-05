module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Hill.Periodic
public import Papers.arxiv_1504_06547.FourierDecay
public import Papers.arxiv_1504_06547.PotentialRegularity
import PaperLib.Analysis.ODE.Hill.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.DenselyOrdered
import Papers.arxiv_1504_06547.EigenfunctionFourier
import Papers.arxiv_1504_06547.SeriesAsymptotics
import Papers.arxiv_1504_06547.SpectralDefs

/-!
# Ambarzumyan-Type Inverse Theorems for the Hill Operator

This module formalizes the proof of the main inverse theorem of Alp Arslan Kıraç, *Some inverse
problems associated with Hill operator* (`arXiv:1504.06547v1`, public domain), under standard
Lean axioms:

1. **Spectral localization**: when all sufficiently large even `(n π)²` lie in the periodic
   spectrum (or odd `(n π)²` in the anti-periodic spectrum), `(K π)²` eventually equals either the
   lower or upper eigenvalue `hillPairEigLower q K` or `hillPairEigUpper q K`.
2. **One-step mean-zero deduction (`c₀ = 0`)**: using `l_n = o(n⁻²)` and the one-step iteration
   estimate ((2.42), (2.43), (2.44)), any potential satisfying the
   asymptotic spectral inclusion has zero mean `c₀ = ∫₀¹ q = 0`.
3. **Second-order eigenvalue asymptotics and Ambarzumyan theorems**: using the repaired `+` sign
   in the `a₁` expansion ((2.45), (2.46)), both `hillPairEigLower q K` and
   `hillPairEigUpper q K` satisfy
   `λ_K = (K π)² + (2π K)⁻² ∫₀¹ q² + o(K⁻²)`,
   forcing `∫₀¹ q² = 0` and hence `q = 0` a.e. under both periodic and anti-periodic spectral
   inclusions.
4. **Non-vacuity and erratum verification**: joint satisfaction of both parts on `q = 0`,
   non-trivial satisfaction of `l_n = o(n⁻²)` and failure of spectral inclusion on
   `q(x) = 2 cos(2π x)`, and a compiling counterexample to the printed `-` sign in
   (2.46).

## Main declarations

* `Papers.arxiv_1504_06547.eventually_sq_pi_eq_hillPeriodicEig`,
  `Papers.arxiv_1504_06547.eventually_sq_pi_eq_hillAntiperiodicEig`.
* `Papers.arxiv_1504_06547.eventually_abs_eig_sub_c0_le_log_div`,
  `Papers.arxiv_1504_06547.isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength`.
* `Papers.arxiv_1504_06547.main0_periodic`, `Papers.arxiv_1504_06547.main0_antiperiodic`,
  `Papers.arxiv_1504_06547.main0`.
* `Papers.arxiv_1504_06547.main0_nonvacuity_zero`,
  `Papers.arxiv_1504_06547.not_isLittleO_pairEig_printed_neg_sign_sssson`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1504.06547v1`, Theorem 1.2, Eqs.
(2.41), (2.42), (2.43), (2.44),
(2.45), (2.46), unnumbered anti-periodic BCs (main.tex:517)).

## Implementation notes

In (2.45) and (2.46) (`main.tex` lines 495–496 and 510 of
`arXiv:1504.06547v1`), the sign error inherited from Lemma 2.2 flips the
`K⁻²` coefficient of `∫₀¹ q²` in the eigenvalue asymptotic: the true expansion proved in
`isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength` is
`(K π)² + (2π K)⁻² ∫₀¹ q² + o(K⁻²)`, and `not_isLittleO_pairEig_printed_neg_sign_sssson`
refutes the printed `-` sign on `q(x) = 2 cos(2π x)`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace Papers.arxiv_1504_06547

/-! ### 1. Asymptotic Localization of Unperturbed Eigenvalues `(n π)²` -/

private lemma exists_nat_threshold_gap (c : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧ |c| + 2 < 4 * (M : ℝ) * Real.pi ^ 2 := by
  let M : ℕ := Nat.ceil ((|c| + 2) / (4 * Real.pi ^ 2)) + 1
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hM_ge : (|c| + 2) / (4 * Real.pi ^ 2) < (M : ℝ) := by
    have hceil : (|c| + 2) / (4 * Real.pi ^ 2) ≤
        (Nat.ceil ((|c| + 2) / (4 * Real.pi ^ 2)) : ℝ) := Nat.le_ceil _
    have hM_eq : (M : ℝ) = (Nat.ceil ((|c| + 2) / (4 * Real.pi ^ 2)) : ℝ) + 1 := by simp [M]
    linarith
  refine ⟨M, by omega, ?_⟩
  calc |c| + 2 = ((|c| + 2) / (4 * Real.pi ^ 2)) * (4 * Real.pi ^ 2) := by field_simp
    _ < (M : ℝ) * (4 * Real.pi ^ 2) := mul_lt_mul_of_pos_right hM_ge (by positivity)
    _ = 4 * (M : ℝ) * Real.pi ^ 2 := by ring

private lemma sq_pi_gap_ge {M a b : ℕ} (s : ℕ) (hs : 1 ≤ s) (hMa : M ≤ a) (hab : a < b) :
    4 * (M : ℝ) * Real.pi ^ 2 ≤
      (((2 * b + s : ℕ) : ℝ) * Real.pi) ^ 2 - (((2 * a + s : ℕ) : ℝ) * Real.pi) ^ 2 := by
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have h1 : (M : ℝ) ≤ (a : ℝ) := by exact_mod_cast hMa
  have h2 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hfac : 4 * (M : ℝ) ≤ (2 * (b : ℝ) + s) ^ 2 - (2 * (a : ℝ) + s) ^ 2 := by
    have heq : (2 * (b : ℝ) + s) ^ 2 - (2 * (a : ℝ) + s) ^ 2 =
        4 * ((b : ℝ) - a) * ((b : ℝ) + a + s) := by ring
    rw [heq]
    have hb1 : 1 ≤ (b : ℝ) - a := by linarith
    have hb2 : (M : ℝ) ≤ (b : ℝ) + a + s := by linarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hfac hpi2.le
  push_cast
  linarith

private lemma eventually_sq_pi_eq_of_eig_pair {eig : ℕ → ℝ} {c : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hmono : Monotone eig)
    (he0 : Tendsto (fun m : ℕ ↦ eig (2 * m) - (((2 * m + s : ℕ) : ℝ) * Real.pi) ^ 2 - c)
      atTop (𝓝 0))
    (he1 : Tendsto (fun m : ℕ ↦ eig (2 * m + 1) - (((2 * m + s : ℕ) : ℝ) * Real.pi) ^ 2 - c)
      atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (((2 * m + s : ℕ) : ℝ) * Real.pi) ^ 2 = eig r →
      r = 2 * m ∨ r = 2 * m + 1 := by
  have hbd0 : ∀ᶠ m : ℕ in atTop,
      |eig (2 * m) - (((2 * m + s : ℕ) : ℝ) * Real.pi) ^ 2 - c| ≤ 1 :=
    (Metric.tendsto_nhds.1 he0 1 one_pos).mono fun _ h ↦ by
      simpa [dist_zero_right, Real.norm_eq_abs] using h.le
  have hbd1 : ∀ᶠ m : ℕ in atTop,
      |eig (2 * m + 1) - (((2 * m + s : ℕ) : ℝ) * Real.pi) ^ 2 - c| ≤ 1 :=
    (Metric.tendsto_nhds.1 he1 1 one_pos).mono fun _ h ↦ by
      simpa [dist_zero_right, Real.norm_eq_abs] using h.le
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 hbd0
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 hbd1
  obtain ⟨M₃, _, hM_gap⟩ := exists_nat_threshold_gap c
  let M : ℕ := max (max M₁ M₂) M₃
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hM_bound : |c| + 2 < 4 * (M : ℝ) * Real.pi ^ 2 := by
    have : (M₃ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
    nlinarith
  refine eventually_atTop.2 ⟨M + 1, fun m hm r hr ↦ ?_⟩
  have hbranch : ∀ j : ℕ, j ≤ 1 →
      (∀ b : ℕ, M ≤ b → |eig (2 * b + j) - (((2 * b + s : ℕ) : ℝ) * Real.pi) ^ 2 - c| ≤ 1) →
      ∀ k : ℕ, r = 2 * k + j → k = m := by
    intro j _ hMj k hk_eq
    subst hk_eq
    by_cases hkM : k < M
    · have hle : eig (2 * k + j) ≤ eig (2 * M + j) := hmono (by omega)
      have hbd := (abs_le.mp (hMj M le_rfl)).2
      have hgap := sq_pi_gap_ge (M := M) (a := M) (b := m) s hs le_rfl (by omega)
      exfalso; linarith [le_abs_self c]
    · have hkM' : M ≤ k := by omega
      have hbd := abs_le.mp (hMj k hkM')
      by_cases hkm : k < m
      · have hgap := sq_pi_gap_ge (M := M) (a := k) (b := m) s hs hkM' hkm
        exfalso; linarith [le_abs_self c]
      · by_cases hmk : m < k
        · have hgap := sq_pi_gap_ge (M := M) (a := m) (b := k) s hs (by omega) hmk
          exfalso; linarith [neg_abs_le c]
        · omega
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · left
    have hk := hbranch 0 zero_le_one
      (fun b hb ↦ by simpa using hM₁ b (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb))
      k rfl
    omega
  · right
    have hk := hbranch 1 le_rfl
      (fun b hb ↦ hM₂ b (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb))
      k rfl
    omega

/-- If all sufficiently large even `(n π)²` belong to the periodic Hill spectrum, then for all
sufficiently large `m`, `((2m + 2) π)²` equals either `λ_{2m+1}` or `λ_{2m+2}`. -/
theorem eventually_sq_pi_eq_hillPeriodicEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {n₀ : ℕ}
    (hspec : ∀ n : ℕ, Even n → n₀ < n →
      ODE.IsPeriodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) :
    ∀ᶠ m : ℕ in atTop,
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 = ODE.hillPeriodicEig q (2 * m + 1) ∨
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 = ODE.hillPeriodicEig q (2 * m + 2) := by
  let eig : ℕ → ℝ := fun r ↦ ODE.hillPeriodicEig q (r + 1)
  have hmono : Monotone eig := fun a b hab ↦ ODE.monotone_hillPeriodicEig hq (by omega)
  let c : ℝ := ∫ t in (0 : ℝ)..1, q t
  have he0 : Tendsto (fun m : ℕ ↦ eig (2 * m) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 - c)
      atTop (𝓝 0) :=
    (ODE.tendsto_hillPeriodicEig_odd_sub_atTop hq).congr fun m ↦ by simp only [eig, c]; ring
  have he1 : Tendsto (fun m : ℕ ↦ eig (2 * m + 1) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 - c)
      atTop (𝓝 0) :=
    (ODE.tendsto_hillPeriodicEig_even_sub_atTop hq).congr fun m ↦ by
      simp only [eig, c, show 2 * m + 1 + 1 = 2 * m + 2 by omega]; ring
  have hloc := eventually_sq_pi_eq_of_eig_pair (s := 2) (by omega) hmono he0 he1
  have hgt0 :
      ∀ᶠ m : ℕ in atTop, ODE.hillPeriodicEig q 0 < (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    have hlim : Tendsto (fun m : ℕ ↦ (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ) * Real.pi) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩)).atTop_mul_const
          Real.pi_pos)
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    exact hlim.eventually_gt_atTop (ODE.hillPeriodicEig q 0)
  filter_upwards [hloc, hgt0, eventually_ge_atTop (n₀ / 2 + 1)] with m hm h0 hm_n0
  have hmem : ODE.IsPeriodicHillEigenvalue q ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2) :=
    hspec (2 * m + 2) ⟨m + 1, by ring⟩ (by omega)
  obtain ⟨r, hr⟩ := (ODE.isPeriodicHillEigenvalue_iff_exists_hillPeriodicEig hq _).mp hmem
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · linarith
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    rcases hm r' hr with h1 | h2
    · left; simpa [eig, h1] using hr
    · right; simpa [eig, h2, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using hr

/-- If all sufficiently large odd `(n π)²` belong to the anti-periodic Hill spectrum, then for all
sufficiently large `m`, `((2m + 1) π)²` equals either `μ_{2m}` or `μ_{2m+1}`. -/
theorem eventually_sq_pi_eq_hillAntiperiodicEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {n₀ : ℕ}
    (hspec : ∀ n : ℕ, Odd n → n₀ < n →
      ODE.IsAntiperiodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) :
    ∀ᶠ m : ℕ in atTop,
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = ODE.hillAntiperiodicEig q (2 * m) ∨
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 = ODE.hillAntiperiodicEig q (2 * m + 1) := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, q t
  have he0 : Tendsto (fun m : ℕ ↦
      ODE.hillAntiperiodicEig q (2 * m) - (((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 - c)
      atTop (𝓝 0) :=
    (ODE.tendsto_hillAntiperiodicEig_even_sub_atTop hq).congr fun m ↦ by simp only [c]; ring
  have he1 : Tendsto (fun m : ℕ ↦
      ODE.hillAntiperiodicEig q (2 * m + 1) - (((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 - c)
      atTop (𝓝 0) :=
    (ODE.tendsto_hillAntiperiodicEig_odd_sub_atTop hq).congr fun m ↦ by simp only [c]; ring
  have hloc := eventually_sq_pi_eq_of_eig_pair (s := 1) le_rfl
    (ODE.monotone_hillAntiperiodicEig hq) he0 he1
  filter_upwards [hloc, eventually_ge_atTop (n₀ / 2 + 1)] with m hm hm_n0
  have hmem : ODE.IsAntiperiodicHillEigenvalue q ((((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2) :=
    hspec (2 * m + 1) ⟨m, rfl⟩ (by omega)
  obtain ⟨r, hr⟩ := (ODE.isAntiperiodicHillEigenvalue_iff_exists_hillAntiperiodicEig hq _).mp hmem
  rcases hm r hr with rfl | rfl
  · left; exact hr
  · right; exact hr

/-! ### 2. One-Step `c₀` Estimate and Second-Order Asymptotics -/

private lemma eventually_nonresonant_conds (q : ℝ → ℝ) {lam : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlam : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ C) :
    ∀ᶠ K : ℕ in atTop, 2 ≤ K ∧ (∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) →
        (Real.pi ^ 2 / 2) * |(k : ℝ) * ((K : ℝ) - k)| ≤ |hillModeShift (lam K) K k|) ∧
      (∫ x in (0 : ℝ)..1, |q x|) * (8 * (Real.log K + 1) / ((Real.pi ^ 2 / 2) * K)) ≤ 1 / 2 := by
  have hlog : Tendsto (fun K : ℕ ↦ (Real.log K + 1) / (K : ℝ)) atTop (𝓝 0) :=
    (by
      simpa [add_div] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).add
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero) :
      Tendsto (fun x : ℝ ↦ (Real.log x + 1) / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun K : ℕ ↦ (∫ x in (0 : ℝ)..1, |q x|) *
      (8 * (Real.log K + 1) / ((Real.pi ^ 2 / 2) * K))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hlog.const_mul
      ((∫ x in (0 : ℝ)..1, |q x|) * 8 / (Real.pi ^ 2 / 2))).congr fun K ↦ by ring
  have hle : ∀ᶠ K : ℕ in atTop, (∫ x in (0 : ℝ)..1, |q x|) *
      (8 * (Real.log K + 1) / ((Real.pi ^ 2 / 2) * K)) ≤ 1 / 2 := by
    refine (Metric.tendsto_nhds.1 hsmall (1 / 2) (by norm_num)).mono fun K hK ↦ ?_
    rw [dist_zero_right, Real.norm_eq_abs] at hK
    exact (le_abs_self _).trans hK.le
  filter_upwards [eventually_ge_atTop 2, eventually_nonresonant_hillModeShift hC hlam,
    hle] with K hK2 hΛ hs
  exact ⟨hK2, hΛ, hs⟩

private lemma eventually_abs_sub_sq_pi_le {lam : ℕ → ℝ} {Q₀ : ℝ}
    (hlim : Tendsto (fun K : ℕ ↦ lam K - (((K : ℝ) * Real.pi) ^ 2 + Q₀)) atTop (𝓝 0)) :
    ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ |Q₀| + 1 :=
  (Metric.tendsto_nhds.1 hlim 1 one_pos).mono fun K hK ↦ by
    rw [dist_zero_right, Real.norm_eq_abs] at hK
    exact (by ring_nf : |lam K - ((K : ℝ) * Real.pi) ^ 2| =
      |(lam K - (((K : ℝ) * Real.pi) ^ 2 + Q₀)) + Q₀|).trans_le ((abs_add_le _ _).trans
      (by linarith))

private lemma eventually_rem_sq_le (q : ℝ → ℝ) : ∀ᶠ K : ℕ in atTop,
    (16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / (Real.pi ^ 2 / 2) ^ 2) / (K : ℝ) ^ 2 ≤ 1 / 32 := by
  let A : ℝ := 16 * (4 * ∫ t in (0 : ℝ)..1, |q t|) ^ 2 / (Real.pi ^ 2 / 2) ^ 2
  have hlim : Tendsto (fun K : ℕ ↦ A / (K : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine (Metric.tendsto_nhds.1 hlim (1 / 32) (by norm_num)).mono fun K hK ↦ ?_
  rw [dist_zero_right, Real.norm_eq_abs] at hK
  exact (le_abs_self _).trans hK.le

/-- One-step `O(log K / K)` eigenvalue approximation around `(K π)² + c₀` whenever `l_n = o(n⁻²)`
((2.42), (2.43), (2.44)). -/
theorem eventually_abs_eig_sub_c0_le_log_div {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    {lam : ℕ → ℝ}
    (hlim : Tendsto (fun K : ℕ ↦ lam K - (((K : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t))
      atTop (𝓝 0))
    (hex : ∀ K : ℕ, 1 ≤ K → ∃ Ψ Ψ' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (lam K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' ∧
        ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      |lam K - (((K : ℝ) * Real.pi) ^ 2 + ∫ t in (0 : ℝ)..1, q t)| ≤
        C * (Real.log K + 1) / K := by
  let Q₀ : ℝ := ∫ t in (0 : ℝ)..1, q t
  let C₁ : ℝ := 64 * (∫ t in (0 : ℝ)..1, |q t|) ^ 2 / Real.pi ^ 2
  have hc0_eq : hillFourierCoeff q 0 = (Q₀ : ℂ) := by
    rw [hillFourierCoeff_zero_eq_integral, intervalIntegral.integral_ofReal]
  have hcK : ∀ᶠ K : ℕ in atTop, ‖hillFourierCoeff q (K : ℤ)‖ ≤ (Real.log K + 1) / K := by
    have hco := isLittleO_hillFourierCoeff_of_isLittleO_hillGapLength hper hq hl
    filter_upwards [Asymptotics.isLittleO_iff.1 hco one_pos, eventually_ge_atTop 1] with K hK hK1
    rw [one_mul, Real.norm_of_nonneg (by positivity)] at hK
    have hK_r : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
    have hlog : 0 ≤ Real.log K := Real.log_nonneg hK_r
    have hinv2 : ((K : ℝ) ^ 2)⁻¹ ≤ (Real.log K + 1) / K := by
      rw [← one_div ((K : ℝ) ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hK.trans hinv2
  let C : ℝ := 2 * (C₁ + 1) + 1
  refine ⟨C, by positivity, ?_⟩
  have hbd := eventually_abs_sub_sq_pi_le hlim
  filter_upwards [eventually_nonresonant_conds q (by positivity : 0 ≤ |Q₀| + 1) hbd,
    eventually_rem_sq_le q, hcK] with K ⟨hK2, hΛ, hsmall⟩ hrem hck
  obtain ⟨Ψ, Ψ', hΨ, hnorm⟩ := hex K (by omega)
  have hna := abs_norm_sq_hillProj_sub_one_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
  have hpar := norm_sq_hillProj_add_tsum hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
  have hts0 : 0 ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
      ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hu_le : ‖hillProjPos Ψ K‖ ≤ 1 := by
    nlinarith [norm_nonneg (hillProjPos Ψ K), sq_nonneg ‖hillProjNeg Ψ K‖]
  have hv_le : ‖hillProjNeg Ψ K‖ ≤ 1 := by
    nlinarith [norm_nonneg (hillProjNeg Ψ K), sq_nonneg ‖hillProjPos Ψ K‖]
  have hhalf : 1 / 2 ≤ ‖hillProjPos Ψ K‖ ∨ 1 / 2 ≤ ‖hillProjNeg Ψ K‖ := by
    by_contra hlt; push Not at hlt
    nlinarith [(abs_le.mp hna).1, norm_nonneg (hillProjPos Ψ K), norm_nonneg (hillProjNeg Ψ K)]
  have hp := norm_oneStep_pos_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
  have hn := norm_oneStep_neg_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
  rw [hc0_eq, ← Complex.ofReal_sub] at hp hn
  have hcneg : ‖hillFourierCoeff q (-(K : ℤ))‖ ≤ (Real.log K + 1) / K := by
    rw [norm_hillFourierCoeff_neg]; exact hck
  have hdiv : (32 * (∫ t in (0 : ℝ)..1, |q t|) ^ 2 / (Real.pi ^ 2 / 2)) *
      (Real.log K + 1) / K = C₁ * (Real.log K + 1) / K := by
    simp only [C₁]; ring
  rw [hdiv] at hp hn
  have hdiff : |(lam K - (((K : ℝ) * Real.pi) ^ 2 + Q₀))| ≤
      2 * (C₁ * (Real.log K + 1) / K + (Real.log K + 1) / K) := by
    have hid_eq : lam K - (((K : ℝ) * Real.pi) ^ 2 + Q₀) = hillModeShift (lam K) K 0 - Q₀ := by
      rw [hillModeShift_zero]; ring
    rw [hid_eq]
    rcases hhalf with hu | hv
    · have h1 : |hillModeShift (lam K) K 0 - Q₀| * ‖hillProjPos Ψ K‖ ≤
          ‖((hillModeShift (lam K) K 0 - Q₀ : ℝ) : ℂ) * hillProjPos Ψ K -
            hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ +
          ‖hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ := by
        have ht := norm_add_le
          (((hillModeShift (lam K) K 0 - Q₀ : ℝ) : ℂ) * hillProjPos Ψ K -
            hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K)
          (hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K)
        rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
        exact ht
      have h2 : ‖hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤ (Real.log K + 1) / K := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hv_le).trans hck
      have h3 : (1 / 2) * |hillModeShift (lam K) K 0 - Q₀| ≤
          |hillModeShift (lam K) K 0 - Q₀| * ‖hillProjPos Ψ K‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      linarith
    · have h1 : |hillModeShift (lam K) K 0 - Q₀| * ‖hillProjNeg Ψ K‖ ≤
          ‖((hillModeShift (lam K) K 0 - Q₀ : ℝ) : ℂ) * hillProjNeg Ψ K -
            hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K‖ +
          ‖hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K‖ := by
        have ht := norm_add_le
          (((hillModeShift (lam K) K 0 - Q₀ : ℝ) : ℂ) * hillProjNeg Ψ K -
            hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K)
          (hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K)
        rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
        exact ht
      have h2 : ‖hillFourierCoeff q (-(K : ℤ)) * hillProjPos Ψ K‖ ≤ (Real.log K + 1) / K := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hu_le).trans hcneg
      have h3 : (1 / 2) * |hillModeShift (lam K) K 0 - Q₀| ≤
          |hillModeShift (lam K) K 0 - Q₀| * ‖hillProjNeg Ψ K‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      linarith
  have hC_ge : 2 * (C₁ * (Real.log K + 1) / K + (Real.log K + 1) / K) ≤
      C * (Real.log K + 1) / K := by
    have hK_r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hlog_nn : 0 ≤ (Real.log K + 1) / K :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) zero_le_one) (by linarith)
    calc 2 * (C₁ * (Real.log K + 1) / K + (Real.log K + 1) / K)
        = (2 * (C₁ + 1)) * ((Real.log K + 1) / K) := by ring
      _ ≤ C * ((Real.log K + 1) / K) := by gcongr; simp only [C]; linarith
      _ = C * (Real.log K + 1) / K := by ring
  exact hdiff.trans hC_ge

private lemma integral_eq_zero_of_hc0 {q : ℝ → ℝ} (hc0 : hillFourierCoeff q 0 = 0) :
    ∫ t in (0 : ℝ)..1, q t = 0 := by
  have h0 := hillFourierCoeff_zero_eq_integral q
  rw [hc0, intervalIntegral.integral_ofReal] at h0
  exact Complex.ofReal_eq_zero.mp h0.symm

private lemma hc0_of_eig_subseq {q : ℝ → ℝ} (hper : Function.Periodic q 1)
    (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    (hsub : ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
      (((K : ℝ) * Real.pi) ^ 2 = hillPairEigLower q K ∨
        ((K : ℝ) * Real.pi) ^ 2 = hillPairEigUpper q K)) :
    hillFourierCoeff q 0 = 0 := by
  let Q₀ : ℝ := ∫ t in (0 : ℝ)..1, q t
  obtain ⟨CL, _, hCL⟩ := eventually_abs_eig_sub_c0_le_log_div hper hq hl
    (tendsto_hillPairEigLower_sub_atTop hq)
    (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigLower hq hK)
  obtain ⟨CU, _, hCU⟩ := eventually_abs_eig_sub_c0_le_log_div hper hq hl
    (tendsto_hillPairEigUpper_sub_atTop hq)
    (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigUpper hq hK)
  have hlog : Tendsto (fun K : ℕ ↦ max CL CU * (Real.log K + 1) / (K : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.log x + 1) / x) atTop (𝓝 0) := by
      simpa [add_div] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).add
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero)
    simpa only [mul_zero] using ((h1.comp tendsto_natCast_atTop_atTop).const_mul
      (max CL CU)).congr fun K ↦ by simp only [Function.comp_apply]; ring
  have hQ0 : Q₀ = 0 := by
    by_contra hnz
    have hpos : 0 < |Q₀| := abs_pos.mpr hnz
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hCL.and hCU)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlog (|Q₀| / 2) (by linarith))
    obtain ⟨K, hKN, hKeq⟩ := hsub (max (max N₁ N₂) 1)
    have hKr : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hKN)
    have hlog_nn : 0 ≤ (Real.log K + 1) / K :=
      div_nonneg (add_nonneg (Real.log_nonneg hKr) zero_le_one) (by linarith)
    have hK1 : max CL CU * (Real.log K + 1) / K < |Q₀| / 2 := by
      have h2 := hN₂ K (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hKN))
      rw [dist_zero_right, Real.norm_of_nonneg] at h2
      · exact h2
      · exact div_nonneg (mul_nonneg (le_trans (by positivity) (le_max_left _ _))
          (add_nonneg (Real.log_nonneg hKr) zero_le_one)) (by linarith)
    obtain ⟨hL, hU⟩ := hN₁ K (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hKN))
    rcases hKeq with heq | heq
    · rw [← heq] at hL
      have habs : |Q₀| ≤ CL * (Real.log K + 1) / K := by
        simpa [sub_add_cancel_left, abs_neg] using hL
      have : CL * (Real.log K + 1) / K ≤ max CL CU * (Real.log K + 1) / K := by
        calc CL * (Real.log K + 1) / K = CL * ((Real.log K + 1) / K) := by ring
          _ ≤ max CL CU * ((Real.log K + 1) / K) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
          _ = max CL CU * (Real.log K + 1) / K := by ring
      linarith
    · rw [← heq] at hU
      have habs : |Q₀| ≤ CU * (Real.log K + 1) / K := by
        simpa [sub_add_cancel_left, abs_neg] using hU
      have : CU * (Real.log K + 1) / K ≤ max CL CU * (Real.log K + 1) / K := by
        calc CU * (Real.log K + 1) / K = CU * ((Real.log K + 1) / K) := by ring
          _ ≤ max CL CU * ((Real.log K + 1) / K) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn
          _ = max CL CU * (Real.log K + 1) / K := by ring
      linarith
  rw [hillFourierCoeff_zero_eq_integral, intervalIntegral.integral_ofReal]
  change (Q₀ : ℂ) = 0
  rw [hQ0, Complex.ofReal_zero]

/-- Second-order eigenvalue asymptotic (2.46) (with repaired `+` sign): when
`l_n = o(n⁻²)` and `c₀ = 0`, any asymptotic branch `lam K` with normalized twisted eigenpairs
satisfies `lam K = (K π)² + (2π K)⁻² ∫₀¹ q² + o(K⁻²)` as `K → ∞`. -/
theorem isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    (hc0 : hillFourierCoeff q 0 = 0) {lam : ℕ → ℝ}
    (hlim : Tendsto (fun K : ℕ ↦ lam K - ((K : ℝ) * Real.pi) ^ 2) atTop (𝓝 0))
    (hex : ∀ K : ℕ, 1 ≤ K → ∃ Ψ Ψ' : ℝ → ℂ,
      ODE.IsTwistedHillEigenpair q (lam K : ℂ) ((-1 : ℂ) ^ K) Ψ Ψ' ∧
        ∫ x in (0 : ℝ)..1, ‖Ψ x‖ ^ 2 = 1) :
    (fun K : ℕ ↦ lam K -
      (((K : ℝ) * Real.pi) ^ 2 + (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * K) ^ 2))
      =o[atTop] (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
  have hac := exists_ac_periodic_of_isBigO_hillGapLength hper hq hl.isBigO
  obtain ⟨ε, hεnn, hεo, hiter⟩ := isLittleO_reduced_iteration_of_ae_ac hac hc0 hlim
  have hcK := isLittleO_hillFourierCoeff_of_isLittleO_hillGapLength hper hq hl
  have hbd : ∀ᶠ K : ℕ in atTop, |lam K - ((K : ℝ) * Real.pi) ^ 2| ≤ 1 :=
    (Metric.tendsto_nhds.1 hlim 1 one_pos).mono fun _ hK ↦ by
      simpa [dist_zero_right, Real.norm_eq_abs] using hK.le
  have hd_o : (fun K : ℕ ↦ hillModeShift (lam K) K 0 -
      (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
        hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    have hle : ∀ᶠ K : ℕ in atTop, ‖hillModeShift (lam K) K 0 -
        (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
          hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re‖ ≤
        2 * (ε K + ‖hillFourierCoeff q (K : ℤ)‖) := by
      filter_upwards [eventually_nonresonant_conds q zero_le_one hbd, eventually_rem_sq_le q,
        hiter] with K ⟨hK2, hΛ, hsmall⟩ hrem hK
      obtain ⟨Ψ, Ψ', hΨ, hnorm⟩ := hex K (by omega)
      obtain ⟨hu, hv⟩ := hK Ψ Ψ' hΨ hnorm
      have hpar := norm_sq_hillProj_add_tsum hΨ.isHillSolOn.continuousOn (by omega : 1 ≤ K) hnorm
      have hts0 : 0 ≤ ∑' k : {k : ℤ // k ≠ 0 ∧ k ≠ (K : ℤ)},
          ‖hillInner Ψ (ODE.hillHalfMode ((K : ℤ) - 2 * k.1))‖ ^ 2 :=
        tsum_nonneg fun _ ↦ sq_nonneg _
      have hu_le : ‖hillProjPos Ψ K‖ ≤ 1 := by
        nlinarith [norm_nonneg (hillProjPos Ψ K), sq_nonneg ‖hillProjNeg Ψ K‖]
      have hv_le : ‖hillProjNeg Ψ K‖ ≤ 1 := by
        nlinarith [norm_nonneg (hillProjNeg Ψ K), sq_nonneg ‖hillProjPos Ψ K‖]
      have hna := abs_norm_sq_hillProj_sub_one_le hq hΨ hnorm hK2 (by positivity) hΛ hsmall
      have hhalf : 1 / 2 ≤ ‖hillProjPos Ψ K‖ ∨ 1 / 2 ≤ ‖hillProjNeg Ψ K‖ := by
        by_contra hlt; push Not at hlt
        nlinarith [(abs_le.mp hna).1, norm_nonneg (hillProjPos Ψ K), norm_nonneg (hillProjNeg Ψ K)]
      set d : ℝ := hillModeShift (lam K) K 0 -
        (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K +
          hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re
      rcases hhalf with h | h
      · have h1 : |d| * ‖hillProjPos Ψ K‖ ≤
            ‖(d : ℂ) * hillProjPos Ψ K - hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ +
            ‖hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ := by
          have ht := norm_add_le
            ((d : ℂ) * hillProjPos Ψ K - hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K)
            (hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K)
          rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
          exact ht
        have h2 : ‖hillFourierCoeff q (K : ℤ) * hillProjNeg Ψ K‖ ≤
            ‖hillFourierCoeff q (K : ℤ)‖ := by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hv_le
        have h3 : (1 / 2) * |d| ≤ |d| * ‖hillProjPos Ψ K‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
        rw [Real.norm_eq_abs]; linarith
      · have h1 : |d| * ‖hillProjNeg Ψ K‖ ≤
            ‖(d : ℂ) * hillProjNeg Ψ K -
              star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ +
            ‖star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ := by
          have ht := norm_add_le
            ((d : ℂ) * hillProjNeg Ψ K -
              star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K)
            (star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K)
          rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
          exact ht
        have h2 : ‖star (hillFourierCoeff q (K : ℤ)) * hillProjPos Ψ K‖ ≤
            ‖hillFourierCoeff q (K : ℤ)‖ := by
          rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) hu_le
        have h3 : (1 / 2) * |d| ≤ |d| * ‖hillProjNeg Ψ K‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
        rw [Real.norm_eq_abs]; linarith
    exact (Asymptotics.IsBigO.of_bound 2 (hle.mono fun K hK ↦ by
      have hn : 0 ≤ ε K + ‖hillFourierCoeff q (K : ℤ)‖ := add_nonneg (hεnn K) (norm_nonneg _)
      rwa [Real.norm_of_nonneg hn])).trans_isLittleO (hεo.add hcK.norm_left)
  have hlim_unp : Tendsto (fun K : ℕ ↦ ((K : ℝ) * Real.pi) ^ 2 - ((K : ℝ) * Real.pi) ^ 2)
      atTop (𝓝 0) := by simp
  have ha1 := isLittleO_hillSeriesA1_of_ae_ac hac hc0 hlim_unp
  have ha2 := isLittleO_hillSeriesA2_of_ae_ac hac hc0 hlim_unp
  have ha1_re : (fun K : ℕ ↦ (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K).re -
      (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * K) ^ 2) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun K ↦ ?_)).trans_isLittleO ha1
    rw [one_mul, Real.norm_eq_abs]
    have hre : ((hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K -
        ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2).re) =
        (hillSeriesA1 q (((K : ℝ) * Real.pi) ^ 2) K).re -
          (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * K) ^ 2 := by
      have hcast : ((∫ x in (0 : ℝ)..1, q x ^ 2 : ℝ) : ℂ) / (2 * (π : ℂ) * (K : ℂ)) ^ 2 =
          (((∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * K) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.sub_re, Complex.ofReal_re]
    rw [← hre]
    exact Complex.abs_re_le_norm _
  have ha2_re : (fun K : ℕ ↦ (hillSeriesA2 q (((K : ℝ) * Real.pi) ^ 2) K).re) =o[atTop]
      (fun K : ℕ ↦ ((K : ℝ) ^ 2)⁻¹) := by
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun K ↦ ?_)).trans_isLittleO ha2
    rw [one_mul, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  exact ((hd_o.add ha1_re).add ha2_re).congr_left fun K ↦ by
    rw [hillModeShift_zero, Complex.add_re]; ring

private lemma ae_eq_zero_of_isLittleO_hillGapLength_of_subseq {q : ℝ → ℝ}
    (hper : Function.Periodic q 1) (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    (hsub : ∀ N : ℕ, ∃ K : ℕ, N ≤ K ∧
      (((K : ℝ) * Real.pi) ^ 2 = hillPairEigLower q K ∨
        ((K : ℝ) * Real.pi) ^ 2 = hillPairEigUpper q K)) :
    q =ᵐ[volume] 0 := by
  have hc0 := hc0_of_eig_subseq hper hq hl hsub
  have hmean := integral_eq_zero_of_hc0 hc0
  have hlimL : Tendsto (fun K : ℕ ↦ hillPairEigLower q K - ((K : ℝ) * Real.pi) ^ 2)
      atTop (𝓝 0) := by simpa [hmean] using tendsto_hillPairEigLower_sub_atTop hq
  have hlimU : Tendsto (fun K : ℕ ↦ hillPairEigUpper q K - ((K : ℝ) * Real.pi) ^ 2)
      atTop (𝓝 0) := by simpa [hmean] using tendsto_hillPairEigUpper_sub_atTop hq
  have hoL := isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength hper hq hl hc0 hlimL
    (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigLower hq hK)
  have hoU := isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength hper hq hl hc0 hlimU
    (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigUpper hq hK)
  let I : ℝ := ∫ x in (0 : ℝ)..1, q x ^ 2
  have hI_zero : I = 0 := by
    by_contra hnz
    have hInn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hIpos : 0 < I := lt_of_le_of_ne hInn (Ne.symm hnz)
    let ε : ℝ := I / (8 * Real.pi ^ 2)
    have hε : 0 < ε := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Asymptotics.isLittleO_iff.1 hoL hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Asymptotics.isLittleO_iff.1 hoU hε)
    obtain ⟨K, hKN, hKeq⟩ := hsub (max (max N₁ N₂) 1)
    have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hKN
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    have hnormK : ‖((K : ℝ) ^ 2)⁻¹‖ = ((K : ℝ) ^ 2)⁻¹ := Real.norm_of_nonneg (by positivity)
    have hcontra : I / (4 * Real.pi ^ 2) * ((K : ℝ) ^ 2)⁻¹ ≤ ε * ((K : ℝ) ^ 2)⁻¹ := by
      have heq_sub : I / (2 * Real.pi * K) ^ 2 = I / (4 * Real.pi ^ 2) * ((K : ℝ) ^ 2)⁻¹ := by
        ring
      rw [← heq_sub]
      rcases hKeq with heq | heq
      · have h1 := hN₁ K (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hKN))
        rw [← heq, sub_add_cancel_left, norm_neg, hnormK, Real.norm_of_nonneg (by positivity)] at h1
        exact h1
      · have h1 := hN₂ K (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hKN))
        rw [← heq, sub_add_cancel_left, norm_neg, hnormK, Real.norm_of_nonneg (by positivity)] at h1
        exact h1
    have hle' : I / (4 * Real.pi ^ 2) ≤ ε := le_of_mul_le_mul_right hcontra (by positivity)
    simp only [ε] at hle'
    rw [show I / (8 * Real.pi ^ 2) = (I / (4 * Real.pi ^ 2)) / 2 by ring] at hle'
    have : 0 < I / (4 * Real.pi ^ 2) := by positivity
    linarith
  obtain ⟨qReg, hperReg, hacReg, hae⟩ :=
    exists_ac_periodic_of_isBigO_hillGapLength hper hq hl.isBigO
  have hIreg : ∫ x in (0 : ℝ)..1, qReg x ^ 2 = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..1, qReg x ^ 2 = ∫ x in (0 : ℝ)..1, q x ^ 2 :=
      intervalIntegral.integral_congr_ae (hae.mono fun _ hx _ ↦ by rw [hx])
    exact hcongr.trans hI_zero
  have hqReg_Icc : ∀ x ∈ Icc (0 : ℝ) 1, qReg x = 0 := by
    have hcont : ContinuousOn (fun x ↦ qReg x ^ 2) (Icc 0 1) := by
      have h0 : ContinuousOn qReg (Icc 0 1) :=
        uIcc_of_le (zero_le_one (α := ℝ)) ▸ hacReg.continuousOn
      exact h0.pow 2
    have hae0 : (fun x ↦ qReg x ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hcont).intervalIntegrable).mp hIreg
    have hae_oo : (fun x ↦ qReg x ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) hae0
    have heq_oo : EqOn (fun x ↦ qReg x ^ 2) 0 (Ioo (0 : ℝ) 1) :=
      Measure.eqOn_of_ae_eq hae_oo (hcont.mono Ioo_subset_Icc_self) continuousOn_const
        (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
    intro x hx
    have hxcl : x ∈ closure (Ioo (0 : ℝ) 1) :=
      (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm ▸ hx
    have : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
    have ht : Tendsto (fun t ↦ qReg t ^ 2) (𝓝[Ioo (0 : ℝ) 1] x) (𝓝 (qReg x ^ 2)) :=
      (hcont x hx).mono Ioo_subset_Icc_self
    have h0x : qReg x ^ 2 = 0 := tendsto_nhds_unique ht
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ ht' ↦ (heq_oo ht').symm))
    exact sq_eq_zero_iff.mp h0x
  have hqReg_all : ∀ x : ℝ, qReg x = 0 := fun x ↦ by
    have hmem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hp := hperReg.int_mul ⌊x⌋ (Int.fract x)
    rw [mul_one, Int.fract_add_floor] at hp
    rw [hp, hqReg_Icc (Int.fract x) hmem]
  exact hae.symm.trans (ae_of_all _ hqReg_all)

/-! ### 3. Main Ambarzumyan-Type Theorems (Theorem 1.2) -/

/-- **Main Theorem (i)**: if `l_n = o(n⁻²)` and `{(n π)² : n even, n > n₀}` is contained in the
periodic spectrum of the Hill operator, then `q = 0` a.e. -/
theorem main0_periodic {q : ℝ → ℝ} (hper : Function.Periodic q 1)
    (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    {n₀ : ℕ}
    (hspec : ∀ n : ℕ, Even n → n₀ < n →
      ODE.IsPeriodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) :
    q =ᵐ[volume] 0 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_sq_pi_eq_hillPeriodicEig hq hspec)
  refine ae_eq_zero_of_isLittleO_hillGapLength_of_subseq hper hq hl fun N ↦ ?_
  let m : ℕ := max M N
  refine ⟨2 * m + 2, by omega, ?_⟩
  simpa only [hillPairEigLower_even, hillPairEigUpper_even] using hM m (le_max_left _ _)

/-- **Main Theorem (ii)**: if `l_n = o(n⁻²)` and `{(n π)² : n odd, n > n₀}` is contained in the
anti-periodic spectrum of the Hill operator, then `q = 0` a.e. -/
theorem main0_antiperiodic {q : ℝ → ℝ} (hper : Function.Periodic q 1)
    (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹))
    {n₀ : ℕ}
    (hspec : ∀ n : ℕ, Odd n → n₀ < n →
      ODE.IsAntiperiodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) :
    q =ᵐ[volume] 0 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_sq_pi_eq_hillAntiperiodicEig hq hspec)
  refine ae_eq_zero_of_isLittleO_hillGapLength_of_subseq hper hq hl fun N ↦ ?_
  let m : ℕ := max M N
  refine ⟨2 * m + 1, by omega, ?_⟩
  simpa only [hillPairEigLower_odd, hillPairEigUpper_odd] using hM m (le_max_left _ _)

/-- Combined statement of the periodic and anti-periodic Ambarzumyan-type inverse theorems. -/
theorem main0 {q : ℝ → ℝ} (hper : Function.Periodic q 1)
    (hq : IntervalIntegrable q volume 0 1)
    (hl : ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)) {n₀ : ℕ} :
    ((∀ n : ℕ, Even n → n₀ < n →
        ODE.IsPeriodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) →
      q =ᵐ[volume] 0) ∧
    ((∀ n : ℕ, Odd n → n₀ < n →
        ODE.IsAntiperiodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) →
      q =ᵐ[volume] 0) :=
  ⟨main0_periodic hper hq hl, main0_antiperiodic hper hq hl⟩

/-! ### 4. Joint Non-Vacuity and Counterexample to Printed Sign in (2.46) -/

/-- Joint non-vacuity witness: the zero potential `q = 0` satisfies all standing hypotheses,
`l_n = o(n⁻²)`, and both the periodic and anti-periodic spectral inclusions for `n₀ = 0`. -/
theorem main0_nonvacuity_zero :
    let q : ℝ → ℝ := 0
    Function.Periodic q 1 ∧ IntervalIntegrable q volume 0 1 ∧
      ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      (∀ n : ℕ, Even n → 0 < n →
        ODE.IsPeriodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) ∧
      (∀ n : ℕ, Odd n → 0 < n →
        ODE.IsAntiperiodicHillEigenvalue q (((n : ℝ) * Real.pi) ^ 2)) := by
  refine ⟨fun _ ↦ rfl, intervalIntegrable_const, ?_, ?_, ?_⟩
  · exact (Asymptotics.isLittleO_zero (E' := ℝ) (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop).congr_left
      fun n ↦ (ODE.hillGapLength_zero_potential n).symm
  · intro n ⟨k, hk⟩ _
    rw [show n = 2 * k by omega]
    simpa [Int.cast_natCast, mul_assoc] using
      ODE.isPeriodicHillEigenvalue_zero_two_mul_pi_sq (k : ℤ)
  · intro n ⟨m, hm⟩ _
    rw [hm]
    have he := ODE.isAntiperiodicHillEigenvalue_hillAntiperiodicEig (q := 0)
      intervalIntegrable_const (2 * m)
    rw [ODE.hillAntiperiodicEig_zero_even m] at he
    simpa [Nat.cast_add, Nat.cast_mul] using he

/-- Counterexample showing the printed `-` sign in (2.46) fails on `q(x) = 2 cos(2π x)`,
whereas the corrected `+` sign holds. -/
theorem not_isLittleO_pairEig_printed_neg_sign_sssson :
    let q : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
    ¬ ((fun m : ℕ ↦ ODE.hillPeriodicEig q (2 * m + 1) -
        ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 -
          (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * (2 * m + 2)) ^ 2))
        =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) := by
  dsimp only
  set q : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
  obtain ⟨hper, hac, hc0, hsq, -⟩ := not_lemmaa12_printed_neg_sign
  have hq : IntervalIntegrable q volume 0 1 := hac.continuousOn.intervalIntegrable
  obtain ⟨_, _, _, hl⟩ := show Function.Periodic q 1 ∧ IntervalIntegrable q volume 0 1 ∧
      ¬ (q =ᵐ[volume] 0) ∧ ODE.hillGapLength q =o[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) from
    isLittleO_hillGapLength_two_mul_cos
  have hmean := integral_eq_zero_of_hc0 hc0
  have hoL := isLittleO_pairEig_secondOrder_of_isLittleO_hillGapLength hper hq hl hc0
    (by
      simpa [show (∫ t in (0 : ℝ)..1, q t) = 0 from hmean] using
        tendsto_hillPairEigLower_sub_atTop hq)
    (fun K hK ↦ exists_normalized_twisted_eigenpair_hillPairEigLower hq hK)
  have hoL_even : (fun m : ℕ ↦ ODE.hillPeriodicEig q (2 * m + 1) -
      ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 +
        (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * (2 * m + 2)) ^ 2))
      =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    have hcomp := hoL.comp_tendsto
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop)
    have heq : (fun m : ℕ ↦ ((2 * (m : ℝ) + 2) ^ 2)⁻¹) =O[atTop]
        (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      have hm_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by nlinarith)
    refine (hcomp.trans_isBigO (heq.congr_left fun m ↦ by simp)).congr_left fun m ↦ ?_
    dsimp only [Function.comp_apply, q]
    simp only [hillPairEigLower_even, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  intro hbad
  have hdiff := (hbad.sub hoL_even).norm_left
  have hbd : (fun m : ℕ ↦ (2 * (∫ x in (0 : ℝ)..1, q x ^ 2) /
      (2 * Real.pi * (2 * m + 2)) ^ 2 : ℝ)) =o[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    refine hdiff.congr_left fun m ↦ ?_
    have heq : (ODE.hillPeriodicEig q (2 * m + 1) -
        ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 -
          (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * (2 * m + 2)) ^ 2)) -
        (ODE.hillPeriodicEig q (2 * m + 1) -
          ((((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 +
            (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * (2 * m + 2)) ^ 2)) =
        2 * (∫ x in (0 : ℝ)..1, q x ^ 2) / (2 * Real.pi * (2 * m + 2)) ^ 2 := by ring
    rw [heq, Real.norm_of_nonneg (by rw [hsq]; positivity)]
  have heps := Asymptotics.isLittleO_iff.1 hbd
    (by positivity : (0 : ℝ) < 1 / (32 * Real.pi ^ 2))
  obtain ⟨m, hm⟩ := (heps.and (eventually_ge_atTop 2)).exists
  have hm1 : 2 ≤ m := hm.2
  have hm_le := hm.1
  rw [hsq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm_le
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hle_m : ((m : ℝ) ^ 2)⁻¹ ≤ 9 * ((2 * (m : ℝ) + 2) ^ 2)⁻¹ := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [← one_div ((m : ℝ) ^ 2), ← one_div ((2 * (m : ℝ) + 2) ^ 2), mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have heq_lhs : 2 * 2 / (2 * Real.pi * (2 * m + 2)) ^ 2 =
      (1 / Real.pi ^ 2) * ((2 * (m : ℝ) + 2) ^ 2)⁻¹ := by field_simp
  rw [heq_lhs] at hm_le
  have : (1 / Real.pi ^ 2) * ((2 * (m : ℝ) + 2) ^ 2)⁻¹ ≤
      (1 / (32 * Real.pi ^ 2)) * 9 * ((2 * (m : ℝ) + 2) ^ 2)⁻¹ := by
    calc (1 / Real.pi ^ 2) * ((2 * (m : ℝ) + 2) ^ 2)⁻¹ ≤
          (1 / (32 * Real.pi ^ 2)) * ((m : ℝ) ^ 2)⁻¹ := hm_le
      _ ≤ (1 / (32 * Real.pi ^ 2)) * (9 * ((2 * (m : ℝ) + 2) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hle_m (by positivity)
      _ = (1 / (32 * Real.pi ^ 2)) * 9 * ((2 * (m : ℝ) + 2) ^ 2)⁻¹ := by ring
  have hmul := le_of_mul_le_mul_right this (by positivity : 0 < ((2 * (m : ℝ) + 2) ^ 2)⁻¹)
  have hmul' : 1 / Real.pi ^ 2 ≤ (9 / 32) * (1 / Real.pi ^ 2) :=
    hmul.trans_eq (by ring)
  have hpos : 0 < 1 / Real.pi ^ 2 := by positivity
  linarith

end Papers.arxiv_1504_06547

end
