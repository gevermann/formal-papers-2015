module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1504_06547.HarmonicSums

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Iteration Algebra, Remainder Bounds, and Dichotomy Estimates for Hill Operators

Multilinear series estimates, reindexing identities, and finite-index dichotomy bounds for the
Fourier–eigenfunction iteration method in Alp Arslan Kıraç, *Some inverse problems associated with
Hill operator* (`arXiv:1504.06547v1`, public domain), proved under standard Lean axioms:

1. **Triple-sum remainder (`R₂`, `R'₂`) and double-sum (`b₂`, `b'₂`) bounds**:
   * `norm_tsum_triple_remainder_le`, `norm_tsum_triple_remainder_three_mul_le`, and
     `norm_tsum_triple_remainder_neg_le`.
   * Tail-sensitive bounds `norm_tsum_double_b2_le` and `norm_tsum_double_b2_neg_le`.
2. **Series reindexing identities**:
   `tsum_a1_eq_a1'`, `tsum_a1_eq_a1'_of_even`, `tsum_a1_symm_pos`, `tsum_a2_eq_a2'_general`,
   `tsum_a2_eq_a2'`, `sq_pi_sub_shift_sq_pi`, `tsum_a2_reindexed`,
   `summable_a2_pieces_of_summable_sq`, and `tsum_a2_partial_fraction_split` (`S₁ + S₂ + S₃ + S₄`).
3. **Unified finite-index eigenvalue/Fourier contradiction bounds**:
   * `doubleEigenvalue_coeff_bound`: non-simple eigenvalue (`Λ₁ = Λ₂`) bound `‖c‖ ≤ 2 * ε_u`.
   * `eigenpair_spectral_branch`, `simpleEigenvalue_dichotomy`, and
     `simpleEigenvalue_coeff_bound`: simple eigenvalue dichotomy yielding the unconditional bound
     `‖c‖ ≤ max (32 * (ε_u + ε_v)) ((d₂ - d₁) / 2 + 4 * (ε_u + ε_v))`.

## Main declarations

* `Papers.arxiv_1504_06547.norm_tsum_triple_remainder_le`,
  `Papers.arxiv_1504_06547.norm_tsum_triple_remainder_three_mul_le`,
  `Papers.arxiv_1504_06547.norm_tsum_triple_remainder_neg_le`,
  `Papers.arxiv_1504_06547.norm_tsum_double_b2_le`,
  `Papers.arxiv_1504_06547.norm_tsum_double_b2_neg_le`.
* `Papers.arxiv_1504_06547.tsum_a1_eq_a1'`,
  `Papers.arxiv_1504_06547.tsum_a1_eq_a1'_of_even`,
  `Papers.arxiv_1504_06547.tsum_a1_symm_pos`,
  `Papers.arxiv_1504_06547.tsum_a2_eq_a2'_general`,
  `Papers.arxiv_1504_06547.tsum_a2_eq_a2'`,
  `Papers.arxiv_1504_06547.sq_pi_sub_shift_sq_pi`,
  `Papers.arxiv_1504_06547.tsum_a2_reindexed`,
  `Papers.arxiv_1504_06547.summable_a2_pieces_of_summable_sq`,
  `Papers.arxiv_1504_06547.tsum_a2_partial_fraction_split`.
* `Papers.arxiv_1504_06547.doubleEigenvalue_coeff_bound`,
  `Papers.arxiv_1504_06547.eigenpair_spectral_branch`,
  `Papers.arxiv_1504_06547.simpleEigenvalue_dichotomy`,
  `Papers.arxiv_1504_06547.simpleEigenvalue_coeff_bound`.

## Source correspondence

* `main.tex` (`arXiv:1504.06547v1`):
  * Eqs. (2.6)–(2.10), (2.11), and (2.12) — Section 2
    iteration series identities and triple-sum remainder estimates.
  * Eq. (2.22) — tail-sensitive `b₂` and `b'₂` estimates in Proof of Theorem 1.1.
  * Eqs. `(mk)`–`(orteigen)` and `(fark1)`–`(fark2)` — double-eigenvalue and simple-eigenvalue
    dichotomy estimates.
  * Eqs. (2.38), (2.39), and display `main.tex:385` — reindexing of `a₁`
    and `a₂` and partial-fraction splitting into `S₁ + S₂ + S₃ + S₄` in Lemma 2.2.

## Implementation notes

Note that at `main.tex:385`, replacing the
sum over `m₁ ≠ 0, K` by twice the sum over `m₁ > 0, m₁ ≠ K` isolates the `m₁ = -K` term, which
is kept explicit in `Papers.arxiv_1504_06547.tsum_a1_symm_pos`.
-/

@[expose] public section

noncomputable section

open Complex Real
open scoped BigOperators

namespace Papers.arxiv_1504_06547

/-! ### 1. Triple-Sum Remainder `R₂`, `R'₂` and Double-Sum `b₂`, `b'₂` Bounds -/

private lemma tsum_pair_prod_eq_sq {α : Type*} {g : α → ℝ} (hg : Summable g)
    (hg0 : ∀ a, 0 ≤ g a) :
    Summable (fun q : α × α ↦ g q.1 * g q.2) ∧
      ∑' q : α × α, g q.1 * g q.2 = (∑' a : α, g a) ^ 2 := by
  have hgn : Summable (fun a ↦ ‖g a‖) :=
    hg.congr fun a ↦ (Real.norm_of_nonneg (hg0 a)).symm
  refine ⟨summable_mul_of_summable_norm hgn hgn, ?_⟩
  rw [← tsum_mul_tsum_of_summable_norm hgn hgn, sq]

private lemma tsum_triple_prod_eq_cube {α : Type*} {g : α → ℝ} (hg : Summable g)
    (hg0 : ∀ a, 0 ≤ g a) :
    Summable (fun q : α × α × α ↦ g q.1 * g q.2.1 * g q.2.2) ∧
      ∑' q : α × α × α, g q.1 * g q.2.1 * g q.2.2 = (∑' a : α, g a) ^ 3 := by
  have hgn : Summable (fun a ↦ ‖g a‖) :=
    hg.congr fun a ↦ (Real.norm_of_nonneg (hg0 a)).symm
  obtain ⟨hp2, hts2⟩ := tsum_pair_prod_eq_sq hg hg0
  have hp2n : Summable (fun q : α × α ↦ ‖g q.1 * g q.2‖) :=
    hp2.congr fun q ↦ (Real.norm_of_nonneg (mul_nonneg (hg0 q.1) (hg0 q.2))).symm
  refine ⟨(summable_mul_of_summable_norm hgn hp2n).congr fun q ↦ by ring, ?_⟩
  calc ∑' q : α × α × α, g q.1 * g q.2.1 * g q.2.2
      = ∑' q : α × α × α, g q.1 * (g q.2.1 * g q.2.2) := tsum_congr fun q ↦ by ring
    _ = (∑' a : α, g a) * (∑' p : α × α, g p.1 * g p.2) :=
        (tsum_mul_tsum_of_summable_norm hgn hp2n).symm
    _ = (∑' a : α, g a) * (∑' a : α, g a) ^ 2 := by rw [hts2]
    _ = (∑' a : α, g a) ^ 3 := by ring

/-- Triple-sum remainder bound `R₂` for general weight bound `B` and denominator lower bound `d`. -/
theorem norm_tsum_triple_remainder_le (K : ℕ) (hK : 2 ≤ K) (c w Λ : ℤ → ℂ)
    {M B d : ℝ} (hd : 0 < d) (hc : ∀ k : ℤ, ‖c k‖ ≤ M) (hw : ∀ k : ℤ, ‖w k‖ ≤ B)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ ‖Λ k‖) :
    Summable (fun p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)} ↦
      c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
        (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))) ∧
    ‖∑' p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)},
      c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
        (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))‖ ≤
      B * ((M / d) * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
        (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ^ 3 := by
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hc 0)
  have hB : 0 ≤ B := (norm_nonneg (w 0)).trans (hw 0)
  let e := forbidTwoTripleEquiv (K : ℤ)
  let g : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} → ℝ :=
    fun m ↦ (M / d) * (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹
  have hg_sum : Summable g := (summable_inv_abs_mul_sub K hK).mul_left (M / d)
  obtain ⟨h3, hts3⟩ := tsum_triple_prod_eq_cube hg_sum fun _ ↦ by positivity
  let majorant : {p : ℤ × ℤ × ℤ //
      p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
      p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)} → ℝ :=
    fun p ↦ B * (g (e p).1 * g (e p).2.1 * g (e p).2.2)
  have h3_has : HasSum
      (fun q : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} × {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ×
          {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ g q.1 * g q.2.1 * g q.2.2)
      ((∑' m, g m) ^ 3) := by
    rw [← hts3]; exact h3.hasSum
  have hmaj_has : HasSum majorant (B * (∑' m, g m) ^ 3) :=
    ((e.hasSum_iff).mpr h3_has).mul_left B
  have hmaj_sum : Summable majorant := hmaj_has.summable
  have hdom : ∀ p, ‖c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
      (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))‖ ≤ majorant p := by
    intro p
    have h1 := inv_norm_lambda_le K hd Λ hΛ (e p).1
    have h2 := inv_norm_lambda_le K hd Λ hΛ (e p).2.1
    have h3' := inv_norm_lambda_le K hd Λ hΛ (e p).2.2
    have hnum : ‖c p.1.1‖ * ‖c p.1.2.1‖ * ‖c p.1.2.2‖ * ‖w (p.1.1 + p.1.2.1 + p.1.2.2)‖ ≤
        M * M * M * B := by
      refine mul_le_mul (mul_le_mul (mul_le_mul (hc _) (hc _) (norm_nonneg _) hM) (hc _)
        (norm_nonneg _) (mul_nonneg hM hM)) (hw _) (norm_nonneg _) (by positivity)
    have hden12 : (‖Λ p.1.1‖)⁻¹ * (‖Λ (p.1.1 + p.1.2.1)‖)⁻¹ ≤
        (d⁻¹ * (|((e p).1 : ℝ) * ((K : ℝ) - (e p).1)|)⁻¹) *
          (d⁻¹ * (|((e p).2.1 : ℝ) * ((K : ℝ) - (e p).2.1)|)⁻¹) :=
      mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    have hden : (‖Λ p.1.1‖)⁻¹ * (‖Λ (p.1.1 + p.1.2.1)‖)⁻¹ *
          (‖Λ (p.1.1 + p.1.2.1 + p.1.2.2)‖)⁻¹ ≤
        (d⁻¹ * (|((e p).1 : ℝ) * ((K : ℝ) - (e p).1)|)⁻¹) *
          (d⁻¹ * (|((e p).2.1 : ℝ) * ((K : ℝ) - (e p).2.1)|)⁻¹) *
          (d⁻¹ * (|((e p).2.2 : ℝ) * ((K : ℝ) - (e p).2.2)|)⁻¹) :=
      mul_le_mul hden12 h3' (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, div_eq_mul_inv,
      mul_inv, mul_inv]
    calc ‖c p.1.1‖ * ‖c p.1.2.1‖ * ‖c p.1.2.2‖ * ‖w (p.1.1 + p.1.2.1 + p.1.2.2)‖ *
          ((‖Λ p.1.1‖)⁻¹ * (‖Λ (p.1.1 + p.1.2.1)‖)⁻¹ * (‖Λ (p.1.1 + p.1.2.1 + p.1.2.2)‖)⁻¹)
        ≤ (M * M * M * B) *
            ((d⁻¹ * (|((e p).1 : ℝ) * ((K : ℝ) - (e p).1)|)⁻¹) *
             (d⁻¹ * (|((e p).2.1 : ℝ) * ((K : ℝ) - (e p).2.1)|)⁻¹) *
             (d⁻¹ * (|((e p).2.2 : ℝ) * ((K : ℝ) - (e p).2.2)|)⁻¹)) :=
          mul_le_mul hnum hden (by positivity) (by positivity)
      _ = majorant p := by
          dsimp only [majorant, g, e]
          simp only [forbidTwoTripleEquiv_apply, div_eq_mul_inv]
          ring
  have hs := Summable.of_norm_bounded hmaj_sum hdom
  refine ⟨hs, ?_⟩
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hmaj_sum
  have hg_eq : ∑' m, g m =
      (M / d) * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ :=
    ((summable_inv_abs_mul_sub K hK).hasSum.mul_left (M / d)).tsum_eq
  have hstep1 := norm_tsum_le_tsum_norm hnorm_sum
  have hstep2 := hnorm_sum.tsum_le_tsum hdom hmaj_sum
  rw [hmaj_has.tsum_eq, hg_eq] at hstep2
  exact hstep1.trans hstep2

/-- Exact `3 * M * (M * sum_inv)^3` specialization of `norm_tsum_triple_remainder_le` with `d = 1`
and the explicit `(8 * (Real.log K + 1) / K)^3` estimate. -/
theorem norm_tsum_triple_remainder_three_mul_le (K : ℕ) (hK : 2 ≤ K) (c w Λ : ℤ → ℂ)
    {M : ℝ} (hc : ∀ k : ℤ, ‖c k‖ ≤ M) (hw : ∀ k : ℤ, ‖w k‖ ≤ 3 * M)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → |(k : ℝ) * ((K : ℝ) - k)| ≤ ‖Λ k‖) :
    ‖∑' p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)},
      c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
        (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))‖ ≤
      3 * M * (M * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
        (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ^ 3 ∧
    ‖∑' p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)},
      c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
        (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))‖ ≤
      3 * M * (M * (8 * (Real.log K + 1) / K)) ^ 3 := by
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hc 0)
  have hmain := (norm_tsum_triple_remainder_le K hK c w Λ zero_lt_one hc hw
    (fun k hk0 hkK ↦ by simpa using hΛ k hk0 hkK)).2
  simp only [div_one] at hmain
  refine ⟨hmain, hmain.trans ?_⟩
  have hinv := tsum_inv_abs_mul_sub_le K hK
  gcongr

/-- `-K` variant of the triple-sum remainder bound (`R'₂`). -/
theorem norm_tsum_triple_remainder_neg_le (K : ℕ) (hK : 2 ≤ K) (c w Λ : ℤ → ℂ)
    {M B d : ℝ} (hd : 0 < d) (hc : ∀ k : ℤ, ‖c k‖ ≤ M) (hw : ∀ k : ℤ, ‖w k‖ ≤ B)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ -(K : ℤ) → d * |(k : ℝ) * ((K : ℝ) + k)| ≤ ‖Λ k‖) :
    ‖∑' p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ -(K : ℤ) ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)},
      c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
        (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))‖ ≤
      B * ((M / d) * (8 * (Real.log K + 1) / K)) ^ 3 := by
  let e : {p : ℤ × ℤ × ℤ //
      p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ -(K : ℤ) ∧
      p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)} ≃
    {p : ℤ × ℤ × ℤ //
      p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
      p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)} :=
    { toFun := fun p ↦ ⟨(-p.1.1, -p.1.2.1, -p.1.2.2),
        neg_ne_zero.mpr p.2.1, fun h ↦ p.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.2.2.2 (by dsimp at h; omega)⟩
      invFun := fun p ↦ ⟨(-p.1.1, -p.1.2.1, -p.1.2.2),
        neg_ne_zero.mpr p.2.1, fun h ↦ p.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.2.2.2 (by dsimp at h; omega)⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (neg_neg _) (Prod.ext (neg_neg _) (neg_neg _)))
      right_inv := fun p ↦ Subtype.ext (Prod.ext (neg_neg _) (Prod.ext (neg_neg _) (neg_neg _))) }
  rw [← e.symm.tsum_eq]
  have hmain := (norm_tsum_triple_remainder_le K hK (fun k ↦ c (-k)) (fun k ↦ w (-k))
    (fun k ↦ Λ (-k)) hd (fun k ↦ hc (-k)) (fun k ↦ hw (-k)) fun k hk0 hkK ↦ by
      have h := hΛ (-k) (neg_ne_zero.mpr hk0) (fun h' ↦ hkK (by omega))
      have hmul : ((-k : ℤ) : ℝ) * ((K : ℝ) + (-k : ℤ)) = -((k : ℝ) * ((K : ℝ) - k)) := by
        push_cast; ring
      rwa [hmul, abs_neg] at h).2
  have heq : ∀ p : {p : ℤ × ℤ × ℤ //
      p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ (K : ℤ) ∧
      p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ (K : ℤ)},
      (fun p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ -(K : ℤ) ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ -(K : ℤ)} ↦
        c p.1.1 * c p.1.2.1 * c p.1.2.2 * w (p.1.1 + p.1.2.1 + p.1.2.2) /
          (Λ p.1.1 * Λ (p.1.1 + p.1.2.1) * Λ (p.1.1 + p.1.2.1 + p.1.2.2))) (e.symm p) =
      c (-p.1.1) * c (-p.1.2.1) * c (-p.1.2.2) * w (-(p.1.1 + p.1.2.1 + p.1.2.2)) /
        (Λ (-p.1.1) * Λ (-(p.1.1 + p.1.2.1)) * Λ (-(p.1.1 + p.1.2.1 + p.1.2.2))) := fun p ↦ by
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [show -p.1.1 + -p.1.2.1 = -(p.1.1 + p.1.2.1) by ring,
      show -(p.1.1 + p.1.2.1) + -p.1.2.2 = -(p.1.1 + p.1.2.1 + p.1.2.2) by ring]
  rw [tsum_congr heq]
  refine hmain.trans ?_
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hc 0)
  have hB : 0 ≤ B := (norm_nonneg (w 0)).trans (hw 0)
  have hinv := tsum_inv_abs_mul_sub_le K hK
  gcongr

private lemma norm_triple_pigeonhole (K : ℕ) (c : ℤ → ℂ) {M δ : ℝ}
    (hcM : ∀ k : ℤ, ‖c k‖ ≤ M) (hcδ : ∀ k : ℤ, (K : ℝ) / 3 ≤ |(k : ℝ)| → ‖c k‖ ≤ δ)
    (m₁ m₂ m₃ : ℤ) (hsum : |m₁ + m₂ + m₃| = (K : ℤ)) :
    ‖c m₁‖ * ‖c m₂‖ * ‖c m₃‖ ≤ M ^ 2 * δ := by
  have htri : (K : ℝ) ≤ |(m₁ : ℝ)| + |(m₂ : ℝ)| + |(m₃ : ℝ)| := by
    have h1 : (K : ℝ) = |((m₁ + m₂ + m₃ : ℤ) : ℝ)| := by exact_mod_cast hsum.symm
    have h2 : |((m₁ + m₂ + m₃ : ℤ) : ℝ)| = |(m₁ : ℝ) + m₂ + m₃| := by push_cast; rfl
    linarith [abs_add_le ((m₁ : ℝ) + m₂) m₃, abs_add_le (m₁ : ℝ) m₂]
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hcM 0)
  by_cases h1 : (K : ℝ) / 3 ≤ |(m₁ : ℝ)|
  · have hb1 := mul_le_mul (hcδ m₁ h1) (hcM m₂) (norm_nonneg _) ((norm_nonneg _).trans (hcδ m₁ h1))
    calc ‖c m₁‖ * ‖c m₂‖ * ‖c m₃‖
        ≤ (δ * M) * M := mul_le_mul hb1 (hcM m₃) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hcδ m₁ h1)) hM)
      _ = M ^ 2 * δ := by ring
  · by_cases h2 : (K : ℝ) / 3 ≤ |(m₂ : ℝ)|
    · have hb1 := mul_le_mul (hcM m₁) (hcδ m₂ h2) (norm_nonneg _) hM
      calc ‖c m₁‖ * ‖c m₂‖ * ‖c m₃‖
          ≤ (M * δ) * M := mul_le_mul hb1 (hcM m₃) (norm_nonneg _)
            (mul_nonneg hM ((norm_nonneg _).trans (hcδ m₂ h2)))
        _ = M ^ 2 * δ := by ring
    · have h3 : (K : ℝ) / 3 ≤ |(m₃ : ℝ)| := by linarith
      have hb1 := mul_le_mul (hcM m₁) (hcM m₂) (norm_nonneg _) hM
      calc ‖c m₁‖ * ‖c m₂‖ * ‖c m₃‖
          ≤ (M * M) * δ := mul_le_mul hb1 (hcδ m₃ h3) (norm_nonneg _) (mul_nonneg hM hM)
        _ = M ^ 2 * δ := by ring

/-- Tail-sensitive double-sum bound for `b₂`:
if `∀ k, ‖c k‖ ≤ M` and `∀ k, K / 3 ≤ |k| → ‖c k‖ ≤ δ`, then `‖b₂‖ ≤ M^2 * δ * (sum_inv / d)^2`. -/
theorem norm_tsum_double_b2_le (K : ℕ) (hK : 2 ≤ K) (c Λ : ℤ → ℂ) {M δ d : ℝ}
    (hd : 0 < d) (hcM : ∀ k : ℤ, ‖c k‖ ≤ M)
    (hcδ : ∀ k : ℤ, (K : ℝ) / 3 ≤ |(k : ℝ)| → ‖c k‖ ≤ δ)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ ‖Λ k‖) :
    Summable (fun p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧
        p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)} ↦
      c p.1.1 * c p.1.2 * c ((K : ℤ) - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2))) ∧
    ‖∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧
        p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
      c p.1.1 * c p.1.2 * c ((K : ℤ) - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2))‖ ≤
      M ^ 2 * δ * ((1 / d) * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
        (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ^ 2 ∧
    ‖∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧
        p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
      c p.1.1 * c p.1.2 * c ((K : ℤ) - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2))‖ ≤
      M ^ 2 * δ * ((8 / d) * (Real.log K + 1) / K) ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg (c 0)).trans (hcM 0)
  have hδ : 0 ≤ δ := (norm_nonneg (c K)).trans (hcδ K (by
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    linarith [show (0 : ℝ) ≤ K by positivity]))
  let e := forbidTwoPairEquiv (K : ℤ)
  let g : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} → ℝ :=
    fun m ↦ (1 / d) * (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹
  have hg_sum : Summable g := (summable_inv_abs_mul_sub K hK).mul_left (1 / d)
  obtain ⟨h2, hts2⟩ := tsum_pair_prod_eq_sq hg_sum fun _ ↦ by positivity
  let majorant : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧
      p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)} → ℝ :=
    fun p ↦ M ^ 2 * δ * (g (e p).1 * g (e p).2)
  have h2_has : HasSum (fun q : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} × {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      g q.1 * g q.2) ((∑' m, g m) ^ 2) := by
    rw [← hts2]; exact h2.hasSum
  have hmaj_has : HasSum majorant (M ^ 2 * δ * (∑' m, g m) ^ 2) :=
    ((e.hasSum_iff).mpr h2_has).mul_left (M ^ 2 * δ)
  have hmaj_sum : Summable majorant := hmaj_has.summable
  have hdom : ∀ p, ‖c p.1.1 * c p.1.2 * c ((K : ℤ) - p.1.1 - p.1.2) /
      (Λ p.1.1 * Λ (p.1.1 + p.1.2))‖ ≤ majorant p := by
    intro p
    have hnum := norm_triple_pigeonhole K c hcM hcδ p.1.1 p.1.2 ((K : ℤ) - p.1.1 - p.1.2)
      (by rw [show p.1.1 + p.1.2 + ((K : ℤ) - p.1.1 - p.1.2) = (K : ℤ) by ring,
            abs_of_nonneg (Int.natCast_nonneg K)])
    have h1 : (‖Λ p.1.1‖)⁻¹ ≤ g (e p).1 := by
      have hi := inv_norm_lambda_le K hd Λ hΛ (e p).1
      dsimp only [g]
      rw [one_div]
      exact le_of_eq_of_le (congrArg (fun x : ℤ ↦ (‖Λ x‖)⁻¹)
        (forbidTwoPairEquiv_apply (K : ℤ) p).1.symm) hi
    have h2' : (‖Λ (p.1.1 + p.1.2)‖)⁻¹ ≤ g (e p).2 := by
      have hi := inv_norm_lambda_le K hd Λ hΛ (e p).2
      dsimp only [g]
      rw [one_div]
      exact le_of_eq_of_le (congrArg (fun x : ℤ ↦ (‖Λ x‖)⁻¹)
        (forbidTwoPairEquiv_apply (K : ℤ) p).2.symm) hi
    have hden : (‖Λ p.1.1‖)⁻¹ * (‖Λ (p.1.1 + p.1.2)‖)⁻¹ ≤ g (e p).1 * g (e p).2 :=
      mul_le_mul h1 h2' (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    rw [norm_div, norm_mul, norm_mul, norm_mul, div_eq_mul_inv, mul_inv]
    calc ‖c p.1.1‖ * ‖c p.1.2‖ * ‖c ((K : ℤ) - p.1.1 - p.1.2)‖ *
          ((‖Λ p.1.1‖)⁻¹ * (‖Λ (p.1.1 + p.1.2)‖)⁻¹)
        ≤ (M ^ 2 * δ) * (g (e p).1 * g (e p).2) :=
          mul_le_mul hnum hden (by positivity) (by positivity)
      _ = majorant p := rfl
  have hs := Summable.of_norm_bounded hmaj_sum hdom
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hmaj_sum
  have hg_eq : ∑' m, g m =
      (1 / d) * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ :=
    ((summable_inv_abs_mul_sub K hK).hasSum.mul_left (1 / d)).tsum_eq
  have hbound : ‖∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧
        p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
      c p.1.1 * c p.1.2 * c ((K : ℤ) - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2))‖ ≤
      M ^ 2 * δ * ((1 / d) * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
        (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ^ 2 := by
    have hstep1 := norm_tsum_le_tsum_norm hnorm_sum
    have hstep2 := hnorm_sum.tsum_le_tsum hdom hmaj_sum
    rw [hmaj_has.tsum_eq, hg_eq] at hstep2
    exact hstep1.trans hstep2
  refine ⟨hs, hbound, hbound.trans ?_⟩
  have hinv := tsum_inv_abs_mul_sub_le K hK
  have hlog : (1 / d) * (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ≤ (8 / d) * (Real.log K + 1) / K := by
    calc (1 / d) * (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
            (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹)
        ≤ (1 / d) * (8 * (Real.log K + 1) / K) := by gcongr
      _ = (8 / d) * (Real.log K + 1) / K := by ring
  gcongr

/-- `-K` variant of the tail-sensitive double-sum bound (`b'₂`). -/
theorem norm_tsum_double_b2_neg_le (K : ℕ) (hK : 2 ≤ K) (c Λ : ℤ → ℂ) {M δ d : ℝ}
    (hd : 0 < d) (hcM : ∀ k : ℤ, ‖c k‖ ≤ M)
    (hcδ : ∀ k : ℤ, (K : ℝ) / 3 ≤ |(k : ℝ)| → ‖c k‖ ≤ δ)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ -(K : ℤ) → d * |(k : ℝ) * ((K : ℝ) + k)| ≤ ‖Λ k‖) :
    ‖∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧
        p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)},
      c p.1.1 * c p.1.2 * c (-(K : ℤ) - p.1.1 - p.1.2) / (Λ p.1.1 * Λ (p.1.1 + p.1.2))‖ ≤
      M ^ 2 * δ * ((8 / d) * (Real.log K + 1) / K) ^ 2 := by
  let e : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)} ≃
      {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)} :=
    { toFun := fun p ↦ ⟨(-p.1.1, -p.1.2), neg_ne_zero.mpr p.2.1,
        fun h ↦ p.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.2 (by dsimp at h; omega)⟩
      invFun := fun p ↦ ⟨(-p.1.1, -p.1.2), neg_ne_zero.mpr p.2.1,
        fun h ↦ p.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.1 (by dsimp at h; omega),
        fun h ↦ p.2.2.2.2 (by dsimp at h; omega)⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))
      right_inv := fun p ↦ Subtype.ext (Prod.ext (neg_neg _) (neg_neg _)) }
  rw [← e.symm.tsum_eq]
  have hmain := (norm_tsum_double_b2_le K hK (fun k ↦ c (-k)) (fun k ↦ Λ (-k)) hd
    (fun k ↦ hcM (-k)) (fun k hk ↦ hcδ (-k) (by simpa using hk)) fun k hk0 hkK ↦ by
      have h := hΛ (-k) (neg_ne_zero.mpr hk0) (fun h' ↦ hkK (by omega))
      have hmul : ((-k : ℤ) : ℝ) * ((K : ℝ) + (-k : ℤ)) = -((k : ℝ) * ((K : ℝ) - k)) := by
        push_cast; ring
      rwa [hmul, abs_neg] at h).2.2
  have heq : ∀ p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ (K : ℤ) ∧
      p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ (K : ℤ)},
      (fun p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -(K : ℤ) ∧
          p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -(K : ℤ)} ↦
        c p.1.1 * c p.1.2 * c (-(K : ℤ) - p.1.1 - p.1.2) /
          (Λ p.1.1 * Λ (p.1.1 + p.1.2))) (e.symm p) =
      c (-p.1.1) * c (-p.1.2) * c (-((K : ℤ) - p.1.1 - p.1.2)) /
        (Λ (-p.1.1) * Λ (-(p.1.1 + p.1.2))) := fun p ↦ by
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [show -(K : ℤ) - -p.1.1 - -p.1.2 = -((K : ℤ) - p.1.1 - p.1.2) by ring,
      show -p.1.1 + -p.1.2 = -(p.1.1 + p.1.2) by ring]
  rwa [tsum_congr heq]

/-! ### 2. Series Reindexing Equalities (`a_i = a'_i` and `S₁ + S₂ + S₃ + S₄`) -/

/-- Exact reindexing identity `a₁ = a'₁` via `m₁ ↦ -m₁` (Eq. `(214)`–`(217)`). -/
theorem tsum_a1_eq_a1' (K : ℤ) (lam : ℂ) (f : ℤ → ℂ) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K},
      f m.1 / (lam - ((K : ℂ) - 2 * m.1) ^ 2 * (Real.pi : ℂ) ^ 2) =
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ -K},
      f (-m.1) / (lam - ((K : ℂ) + 2 * m.1) ^ 2 * (Real.pi : ℂ) ^ 2) := by
  rw [← (forbidTwoNegEquiv K).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [forbidTwoNegEquiv_apply, Int.cast_neg, neg_neg]
  ring_nf

/-- Symmetry specialization `a₁ = a'₁` when `f (-m) = f m` (e.g. `f m = c m * c (-m)`). -/
theorem tsum_a1_eq_a1'_of_even (K : ℤ) (lam : ℂ) (f : ℤ → ℂ) (hf : ∀ m : ℤ, f (-m) = f m) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K},
      f m.1 / (lam - ((K : ℂ) - 2 * m.1) ^ 2 * (Real.pi : ℂ) ^ 2) =
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ -K},
      f m.1 / (lam - ((K : ℂ) + 2 * m.1) ^ 2 * (Real.pi : ℂ) ^ 2) := by
  rw [tsum_a1_eq_a1']; exact tsum_congr fun m ↦ by rw [hf]

/-- Exact symmetrized positive-index identity for `∑_{m ≠ 0, K} f m / (m * (K - m))` (Eq. `(385)`
with the `m = -K` term isolated explicitly). -/
theorem tsum_a1_symm_pos (K : ℕ) (hK : 2 ≤ K) (f : ℤ → ℂ) (hf : ∀ m : ℤ, f (-m) = f m)
    (hs : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      f m.1 / ((m.1 : ℂ) * ((K : ℂ) - m.1)))) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, f m.1 / ((m.1 : ℂ) * ((K : ℂ) - m.1)) =
      -(f K / (2 * (K : ℂ) ^ 2)) +
        2 * ∑' n : {n : ℕ // 0 < n ∧ n ≠ K},
          f n.1 / (((K : ℂ) + n.1) * ((K : ℂ) - n.1)) := by
  let e : Unit ⊕ ({n : ℕ // 0 < n ∧ n ≠ K} ⊕ {n : ℕ // 0 < n ∧ n ≠ K}) ≃
      {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} :=
    { toFun := fun
        | .inl () => ⟨-(K : ℤ), by omega, by omega⟩
        | .inr (.inl n) => ⟨(n.1 : ℤ), by omega, by omega⟩
        | .inr (.inr n) => ⟨-(n.1 : ℤ), by omega, by omega⟩
      invFun := fun m ↦
        if hmK : m.1 = -(K : ℤ) then .inl ()
        else if hm0 : 0 < m.1 then .inr (.inl ⟨m.1.natAbs, by omega, by omega⟩)
        else .inr (.inr ⟨m.1.natAbs, by omega, by omega⟩)
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | (m | m)
        · dsimp; rw [dite_eq_left rfl]
        · dsimp; have hm0 : 0 < m.1 := m.2.1; have hmK : m.1 ≠ K := m.2.2
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        · dsimp; have hm0 : 0 < m.1 := m.2.1; have hmK : m.1 ≠ K := m.2.2
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (by dsimp; omega))
      right_inv := fun m ↦ by
        ext; rcases m with ⟨m, hm0, hmK⟩; dsimp
        split_ifs <;> dsimp <;> omega }
  let g : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} → ℂ := fun m ↦ f m.1 / ((m.1 : ℂ) * ((K : ℂ) - m.1))
  have hs_e : Summable (fun x ↦ g (e x)) := e.summable_iff.mpr hs
  have hs_pair : Summable (fun x ↦ g (e (.inr x))) := hs_e.comp_injective Sum.inr_injective
  have hs_pos : Summable (fun n : {n : ℕ // 0 < n ∧ n ≠ K} ↦ g (e (.inr (.inl n)))) :=
    hs_pair.comp_injective Sum.inl_injective
  have hs_neg : Summable (fun n : {n : ℕ // 0 < n ∧ n ≠ K} ↦ g (e (.inr (.inr n)))) :=
    hs_pair.comp_injective Sum.inr_injective
  let h : {n : ℕ // 0 < n ∧ n ≠ K} → ℂ := fun n ↦ f n.1 / (((K : ℂ) + n.1) * ((K : ℂ) - n.1))
  have hpt : ∀ n : {n : ℕ // 0 < n ∧ n ≠ K},
      g (e (.inr (.inl n))) + g (e (.inr (.inr n))) = 2 * h n := fun n ↦ by
    simp only [g, h, e, Equiv.coe_fn_mk, Int.cast_natCast, Int.cast_neg, hf, sub_neg_eq_add]
    have hn0 : (n.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hKn : (K : ℂ) - n.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast n.2.2.symm)
    have hKpn : (K : ℂ) + n.1 ≠ 0 := by
      have : (0 : ℝ) < (K : ℝ) + n.1 := by positivity
      exact_mod_cast this.ne'
    field_simp; ring
  have hsum_add : Summable h := by
    have h2s : Summable (fun n ↦ 2 * h n) := (hs_pos.add hs_neg).congr hpt
    simpa only [inv_mul_cancel_left₀ (two_ne_zero (α := ℂ))] using h2s.mul_left (2⁻¹ : ℂ)
  have h_inr_has : HasSum (fun x ↦ g (e (.inr x)))
      ((∑' n : {n : ℕ // 0 < n ∧ n ≠ K}, g (e (.inr (.inl n)))) +
        ∑' n : {n : ℕ // 0 < n ∧ n ≠ K}, g (e (.inr (.inr n)))) :=
    HasSum.sum (f := fun x ↦ g (e (.inr x))) hs_pos.hasSum hs_neg.hasSum
  have h_unit_has : HasSum ((fun x ↦ g (e x)) ∘ Sum.inl) (g (e (.inl ()))) := by
    have h1 : HasSum ((fun x ↦ g (e x)) ∘ Sum.inl) (∑ _ : Unit, g (e (.inl ()))) :=
      hasSum_fintype _
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h1
  have h_e_has : HasSum (fun x ↦ g (e x))
      (g (e (.inl ())) + ((∑' n, g (e (.inr (.inl n)))) + ∑' n, g (e (.inr (.inr n))))) :=
    HasSum.sum (f := fun x ↦ g (e x)) h_unit_has h_inr_has
  have h_tsum := ((e.hasSum_iff (f := g)).mp h_e_has).tsum_eq
  have hunit : g (e (.inl ())) = -(f K / (2 * (K : ℂ) ^ 2)) := by
    simp only [g, e, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_natCast, hf, sub_neg_eq_add]
    have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hadd_eq : (∑' n, g (e (.inr (.inl n)))) + ∑' n, g (e (.inr (.inr n))) = 2 * ∑' n, h n := by
    have hhas : HasSum (fun n ↦ 2 * h n) (2 * ∑' n, h n) := hsum_add.hasSum.mul_left 2
    exact ((hs_pos.hasSum.add hs_neg.hasSum).congr_fun fun n ↦ (hpt n).symm).tsum_eq.symm.trans
      hhas.tsum_eq
  change ∑' m, g m = _
  rw [h_tsum, hunit, hadd_eq]

/-- General `a₂ = a'₂` double-sum reindexing via `(m₁, m₂) ↦ (-m₁ - m₂, m₂)`. -/
theorem tsum_a2_eq_a2'_general (K : ℤ) (c D : ℤ → ℂ) :
    ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K},
      c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) /
        (D (K - 2 * p.1.1) * D (K - 2 * (p.1.1 + p.1.2))) =
    ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -K},
      c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) /
        (D (K + 2 * p.1.1) * D (K + 2 * (p.1.1 + p.1.2))) := by
  rw [← (forbidTwoPairSwapEquiv K).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [forbidTwoPairSwapEquiv_apply]
  rw [show -(-p.1.1 - p.1.2) - p.1.2 = p.1.1 by ring,
    show K + 2 * (-p.1.1 - p.1.2) = K - 2 * (p.1.1 + p.1.2) by ring,
    show K + 2 * (-p.1.1 - p.1.2 + p.1.2) = K - 2 * p.1.1 by ring]
  ring_nf

/-- Exact `a₂ = a'₂` identity for `D j = lam - j^2 * π^2` (Eq. `(214)`–`(217)`). -/
theorem tsum_a2_eq_a2' (K : ℤ) (lam : ℂ) (c : ℤ → ℂ) :
    ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K},
      c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) /
        ((lam - ((K : ℂ) - 2 * p.1.1) ^ 2 * (Real.pi : ℂ) ^ 2) *
          (lam - ((K : ℂ) - 2 * (p.1.1 + p.1.2)) ^ 2 * (Real.pi : ℂ) ^ 2)) =
    ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -K},
      c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) /
        ((lam - ((K : ℂ) + 2 * p.1.1) ^ 2 * (Real.pi : ℂ) ^ 2) *
          (lam - ((K : ℂ) + 2 * (p.1.1 + p.1.2)) ^ 2 * (Real.pi : ℂ) ^ 2)) := by
  simpa using tsum_a2_eq_a2'_general K c (fun j ↦ lam - (j : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2)

/-- Exact algebraic factorization `(K π)^2 - ((K - 2 k) π)^2 = 4 π^2 k (K - k)`. -/
theorem sq_pi_sub_shift_sq_pi (K k : ℤ) :
    ((K : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 - ((K : ℂ) - 2 * k) ^ 2 * (Real.pi : ℂ) ^ 2) =
      4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) * ((K : ℂ) - k) := by
  ring

/-- Reindexing `a₂` from `(m₁, m₂)` to `(k₁, k₂) = (m₁, m₁ + m₂)` (Eq. `(430)`). -/
theorem tsum_a2_reindexed (K : ℤ) (c : ℤ → ℂ) :
    ∑' p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K},
      c p.1.1 * c p.1.2 * c (-p.1.1 - p.1.2) /
        (((p.1.1 : ℂ) * ((K : ℂ) - p.1.1)) *
          (((p.1.1 + p.1.2 : ℤ) : ℂ) * ((K : ℂ) - ((p.1.1 + p.1.2 : ℤ) : ℂ)))) =
    ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) /
        (((q.1.1 : ℂ) * ((K : ℂ) - q.1.1)) * ((q.2.1 : ℂ) * ((K : ℂ) - q.2.1))) := by
  rw [← (forbidTwoPairEquiv K).symm.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  simp only [forbidTwoPairEquiv_symm_apply]
  rw [show q.1.1 + (q.2.1 - q.1.1) = q.2.1 by ring,
    show -q.1.1 - (q.2.1 - q.1.1) = -q.2.1 by ring]

private lemma exists_norm_bound_of_summable_sq {c : ℤ → ℂ}
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, ‖c k‖ ≤ M := by
  refine ⟨1 + ∑' k : ℤ, ‖c k‖ ^ 2, ?_, fun k ↦ ?_⟩
  · exact add_nonneg zero_le_one ((sq_nonneg ‖c 0‖).trans (hc.le_tsum 0 fun _ _ ↦ sq_nonneg _))
  · have hle : ‖c k‖ ^ 2 ≤ ∑' j : ℤ, ‖c j‖ ^ 2 := hc.le_tsum k fun _ _ ↦ sq_nonneg _
    have hsq : ‖c k‖ ≤ 1 + ‖c k‖ ^ 2 := by nlinarith [sq_nonneg (‖c k‖ - 1)]
    linarith

private lemma summable_inv_sq_forbidTwo (K : ℤ) :
    Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ((k.1 : ℝ) ^ 2)⁻¹) := by
  let i : {k : ℤ // k ≠ 0 ∧ k ≠ K} → {m : ℤ // m ≠ 0} := fun k ↦ ⟨k.1, k.2.1⟩
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact (summable_inv_sq_nonzero_int.comp_injective hi).congr fun _ ↦ rfl

private lemma summable_inv_sub_sq_forbidTwo (K : ℤ) :
    Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ (((K : ℝ) - k.1) ^ 2)⁻¹) := by
  let i : {k : ℤ // k ≠ 0 ∧ k ≠ K} → {m : ℤ // m ≠ 0} :=
    fun k ↦ ⟨K - k.1, sub_ne_zero.mpr k.2.2.symm⟩
  have hi : Function.Injective i := fun a b h ↦ by
    have hv : K - a.1 = K - b.1 := Subtype.mk.inj h
    exact Subtype.ext (by omega)
  have hs := summable_inv_sq_nonzero_int.comp_injective hi
  exact hs.congr fun k ↦ by
    change (((K - k.1 : ℤ) : ℝ) ^ 2)⁻¹ = (((K : ℝ) - k.1) ^ 2)⁻¹
    rw [Int.cast_sub]

private lemma summable_norm_div_abs_of_summable_sq {K : ℤ}
    (d : {k : ℤ // k ≠ 0 ∧ k ≠ K} → ℝ) (g : ℤ → ℂ)
    (hd : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ (d k ^ 2)⁻¹))
    (hg : Summable (fun k : ℤ ↦ ‖g k‖ ^ 2)) :
    Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖g k.1‖ / |d k|) := by
  have hg_sub : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖g k.1‖ ^ 2) :=
    hg.comp_injective Subtype.val_injective
  have hmaj : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖g k.1‖ ^ 2 + (d k ^ 2)⁻¹) :=
    hg_sub.add hd
  refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)) ?_ hmaj
  intro k
  have h2 : 0 ≤ (‖g k.1‖ - |d k|⁻¹) ^ 2 := sq_nonneg _
  have hsq : |d k|⁻¹ ^ 2 = (d k ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
  rw [div_eq_mul_inv]
  nlinarith

private lemma summable_a2_piece_of_factors {K : ℤ} {c : ℤ → ℂ} {M : ℝ}
    (hcM : ∀ k : ℤ, ‖c k‖ ≤ M)
    (d₁ d₂ : {k : ℤ // k ≠ 0 ∧ k ≠ K} → ℂ)
    (hf₁ : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖c k.1‖ / ‖d₁ k‖))
    (hf₂ : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖c (-k.1)‖ / ‖d₂ k‖)) :
    Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / (d₁ q.1 * d₂ q.2)) := by
  let f₁ : {k : ℤ // k ≠ 0 ∧ k ≠ K} → ℝ := fun k ↦ ‖c k.1‖ / ‖d₁ k‖
  let f₂ : {k : ℤ // k ≠ 0 ∧ k ≠ K} → ℝ := fun k ↦ ‖c (-k.1)‖ / ‖d₂ k‖
  have h10 : ∀ k, 0 ≤ f₁ k := fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have h20 : ∀ k, 0 ≤ f₂ k := fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmul : Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      M * (f₁ q.1 * f₂ q.2)) :=
    (hf₁.mul_of_nonneg hf₂ h10 h20).mul_left M
  refine Summable.of_norm_bounded hmul fun q ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  have hnum : ‖c q.1.1‖ * ‖c (q.2.1 - q.1.1)‖ * ‖c (-q.2.1)‖ ≤
      M * (‖c q.1.1‖ * ‖c (-q.2.1)‖) := by
    have h1 := mul_le_mul_of_nonneg_left (hcM (q.2.1 - q.1.1)) (norm_nonneg (c q.1.1))
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (c (-q.2.1)))
    linarith
  exact (div_le_div_of_nonneg_right hnum (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by dsimp only [f₁, f₂]; ring)

/-- Summability of the four partial-fraction pieces `S₁, S₂, S₃, S₄` from `∑ ‖c k‖^2 < ∞`. -/
theorem summable_a2_pieces_of_summable_sq (K : ℤ) (c : ℤ → ℂ)
    (hc : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2)) :
    Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ))) ∧
    Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))) ∧
    Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1))) ∧
    Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1))) := by
  obtain ⟨M, hcM⟩ := exists_norm_bound_of_summable_sq hc
  have hc_neg : Summable (fun k : ℤ ↦ ‖c (-k)‖ ^ 2) := (Equiv.neg ℤ).summable_iff.mpr hc
  have hinv_k := summable_inv_sq_forbidTwo K
  have hinv_Kk := summable_inv_sub_sq_forbidTwo K
  have hnorm_k : ∀ k : ℤ, ‖(k : ℂ)‖ = |(k : ℝ)| := Complex.norm_intCast
  have hnorm_Kk : ∀ k : ℤ, ‖(K : ℂ) - k‖ = |(K : ℝ) - k| := fun k ↦ by
    rw [← Int.cast_sub, Complex.norm_intCast, Int.cast_sub]
  let dk : {k : ℤ // k ≠ 0 ∧ k ≠ K} → ℂ := fun k ↦ (k.1 : ℂ)
  let dKk : {k : ℤ // k ≠ 0 ∧ k ≠ K} → ℂ := fun k ↦ (K : ℂ) - k.1
  have h_c_k : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖c k.1‖ / ‖dk k‖) :=
    (summable_norm_div_abs_of_summable_sq (fun k ↦ (k.1 : ℝ)) c hinv_k hc).congr
      fun k ↦ by dsimp only [dk]; rw [hnorm_k]
  have h_c_Kk : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖c k.1‖ / ‖dKk k‖) :=
    (summable_norm_div_abs_of_summable_sq (fun k ↦ (K : ℝ) - k.1) c hinv_Kk hc).congr
      fun k ↦ by dsimp only [dKk]; rw [hnorm_Kk]
  have h_nc_k : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖c (-k.1)‖ / ‖dk k‖) :=
    (summable_norm_div_abs_of_summable_sq (fun k ↦ (k.1 : ℝ)) (fun k ↦ c (-k)) hinv_k
      hc_neg).congr fun k ↦ by dsimp only [dk]; rw [hnorm_k]
  have h_nc_Kk : Summable (fun k : {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦ ‖c (-k.1)‖ / ‖dKk k‖) :=
    (summable_norm_div_abs_of_summable_sq (fun k ↦ (K : ℝ) - k.1) (fun k ↦ c (-k)) hinv_Kk
      hc_neg).congr fun k ↦ by dsimp only [dKk]; rw [hnorm_Kk]
  have h1 := summable_a2_piece_of_factors hcM.2 dk dk h_c_k h_nc_k
  have h2' := summable_a2_piece_of_factors hcM.2 dKk dk h_c_Kk h_nc_k
  have h3 := summable_a2_piece_of_factors hcM.2 dk dKk h_c_k h_nc_Kk
  have h4 := summable_a2_piece_of_factors hcM.2 dKk dKk h_c_Kk h_nc_Kk
  refine ⟨h1, ?_, h3, h4⟩
  exact h2'.congr fun q ↦ by dsimp only [dk, dKk]; rw [mul_comm ((K : ℂ) - q.1.1)]

/-- Partial-fraction decomposition of reindexed `a₂` into `K⁻² * (S₁ + S₂ + S₃ + S₄)`
(Eq. `(435)`–`(439)`). -/
theorem tsum_a2_partial_fraction_split (K : ℤ) (hK : K ≠ 0) (c : ℤ → ℂ)
    (hS₁ : Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ))))
    (hS₂ : Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))))
    (hS₃ : Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1))))
    (hS₄ : Summable (fun q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K} ↦
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1)))) :
    ∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) /
        (((q.1.1 : ℂ) * ((K : ℂ) - q.1.1)) * ((q.2.1 : ℂ) * ((K : ℂ) - q.2.1))) =
    ((K : ℂ) ^ 2)⁻¹ *
      ((∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
        c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ))) +
       (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
        c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))) +
       (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
        c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1))) +
       (∑' q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
        c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) /
          (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1)))) := by
  have hsum :=
    (((hS₁.hasSum.add hS₂.hasSum).add hS₃.hasSum).add hS₄.hasSum).mul_left ((K : ℂ) ^ 2)⁻¹
  have hpt : ∀ q : {k : ℤ // k ≠ 0 ∧ k ≠ K} × {k : ℤ // k ≠ 0 ∧ k ≠ K},
      ((K : ℂ) ^ 2)⁻¹ *
        ((c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * (q.2.1 : ℂ)) +
          c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.2.1 : ℂ) * ((K : ℂ) - q.1.1))) +
          c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / ((q.1.1 : ℂ) * ((K : ℂ) - q.2.1)) +
          c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) / (((K : ℂ) - q.1.1) * ((K : ℂ) - q.2.1))) =
      c q.1.1 * c (q.2.1 - q.1.1) * c (-q.2.1) /
        (((q.1.1 : ℂ) * ((K : ℂ) - q.1.1)) * ((q.2.1 : ℂ) * ((K : ℂ) - q.2.1))) := fun q ↦ by
    have hKC : (K : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hK
    have hq1 : (q.1.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr q.1.2.1
    have hq2 : (q.2.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr q.2.2.1
    have hKq1 : (K : ℂ) - q.1.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast q.1.2.2.symm)
    have hKq2 : (K : ℂ) - q.2.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast q.2.2.2.symm)
    field_simp; ring
  exact (hsum.congr_fun fun q ↦ (hpt q).symm).tsum_eq

/-! ### 3. Unified Finite-Index Eigenvalue/Fourier Contradiction Bounds -/

/-- Double-eigenvalue (`Λ₁ = Λ₂`, non-simplicity) bound: if every normalized linear combination
`(u, v) = α (u₁, v₁) + β (u₂, v₂)` satisfies `1 - ε_n ≤ ‖u‖^2 + ‖v‖^2` with `ε_n ≤ 1/4`,
`‖d u - c v‖ ≤ ε_u`, and `‖d v - star c u‖ ≤ ε_v`, then `‖c‖ ≤ 2 * ε_u ∧ ‖c‖ ≤ 2 * ε_v`. -/
theorem doubleEigenvalue_coeff_bound {u₁ v₁ u₂ v₂ c : ℂ} {d ε_u ε_v ε_n : ℝ}
    (hεn : ε_n ≤ 1 / 4)
    (hlin : ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      let u := α * u₁ + β * u₂
      let v := α * v₁ + β * v₂
      1 - ε_n ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧
      ‖(d : ℂ) * u - c * v‖ ≤ ε_u ∧
      ‖(d : ℂ) * v - star c * u‖ ≤ ε_v) :
    ‖c‖ ≤ 2 * ε_u ∧ ‖c‖ ≤ 2 * ε_v := by
  have exists_zero_comb : ∀ a₁ a₂ : ℂ, ∃ α β : ℂ,
      ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ α * a₁ + β * a₂ = 0 := by
    intro a₁ a₂
    by_cases h0 : a₁ = 0 ∧ a₂ = 0
    · exact ⟨1, 0, by simp, by simp [h0.1, h0.2]⟩
    · have hr2 : 0 < ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : ‖a₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖a₂‖]
        have h2 : ‖a₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖a₂‖]
        exact h0 ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
      let r : ℝ := Real.sqrt (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hr2
      refine ⟨a₂ / (r : ℂ), -a₁ / (r : ℂ), ?_, by ring⟩
      rw [norm_div, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_pow, div_pow, ← add_div, Real.sq_sqrt hr2.le, add_comm, div_self hr2.ne']
  obtain ⟨α, β, hnorm, hu0⟩ := exists_zero_comb u₁ u₂
  obtain ⟨hlow, hcu, _⟩ := hlin α β hnorm
  have hv2 : (1 / 2 : ℝ) ^ 2 < ‖α * v₁ + β * v₂‖ ^ 2 := by
    have : ‖α * u₁ + β * u₂‖ ^ 2 = 0 := by simp [hu0]
    linarith
  have hv : 1 / 2 < ‖α * v₁ + β * v₂‖ := by nlinarith [norm_nonneg (α * v₁ + β * v₂)]
  have hc1 : ‖c‖ ≤ 2 * ε_u := by
    have hmul : ‖c‖ * (1 / 2) ≤ ‖c‖ * ‖α * v₁ + β * v₂‖ :=
      mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
    have heq : ‖c‖ * ‖α * v₁ + β * v₂‖ =
        ‖(d : ℂ) * (α * u₁ + β * u₂) - c * (α * v₁ + β * v₂)‖ := by simp [hu0]
    linarith
  obtain ⟨α', β', hnorm', hv0⟩ := exists_zero_comb v₁ v₂
  obtain ⟨hlow', _, hcv⟩ := hlin α' β' hnorm'
  have hu2 : (1 / 2 : ℝ) ^ 2 < ‖α' * u₁ + β' * u₂‖ ^ 2 := by
    have : ‖α' * v₁ + β' * v₂‖ ^ 2 = 0 := by simp [hv0]
    linarith
  have hu : 1 / 2 < ‖α' * u₁ + β' * u₂‖ := by nlinarith [norm_nonneg (α' * u₁ + β' * u₂)]
  have hc2 : ‖c‖ ≤ 2 * ε_v := by
    have hmul : ‖c‖ * (1 / 2) ≤ ‖star c‖ * ‖α' * u₁ + β' * u₂‖ := by
      rw [norm_star]; exact mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
    have heq : ‖star c‖ * ‖α' * u₁ + β' * u₂‖ =
        ‖(d : ℂ) * (α' * v₁ + β' * v₂) - star c * (α' * u₁ + β' * u₂)‖ := by simp [hv0]
    linarith
  exact ⟨hc1, hc2⟩

private lemma spectral_sq_diff_of_gt {u v c : ℂ} {d ε_u ε_v : ℝ}
    (hsum_high : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 5 / 4) (hu : ‖(d : ℂ) * u - c * v‖ ≤ ε_u)
    (hv : ‖(d : ℂ) * v - star c * u‖ ≤ ε_v) (hc : 16 * (ε_u + ε_v) < ‖c‖)
    (hu_big : 3 / 5 < ‖u‖) :
    |d ^ 2 - ‖c‖ ^ 2| ≤ 4 * ‖c‖ * (ε_u + ε_v) := by
  have hεu : 0 ≤ ε_u := (norm_nonneg _).trans hu
  have hεv : 0 ≤ ε_v := (norm_nonneg _).trans hv
  let r_u := (d : ℂ) * u - c * v
  let r_v := (d : ℂ) * v - star c * u
  have hid_u : ((d ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * u = (d : ℂ) * r_u + c * r_v := by
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj c
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    calc ((d : ℂ) ^ 2 - (‖c‖ : ℂ) ^ 2) * u
        = (d : ℂ) ^ 2 * u - (c * star c) * u := by rw [hcc]; push_cast; ring
      _ = (d : ℂ) * ((d : ℂ) * u - c * v) + c * ((d : ℂ) * v - star c * u) := by ring
  have hv_lt : ‖v‖ < 1 := by
    have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    nlinarith [norm_nonneg v]
  have hd_bd : |d| ≤ 2 * ‖c‖ := by
    have h1 : |d| * ‖u‖ ≤ ‖c‖ * ‖v‖ + ε_u := by
      have heq : ‖(d : ℂ) * u‖ = ‖c * v + r_u‖ := congrArg norm (by dsimp [r_u]; ring)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at heq
      linarith [norm_add_le (c * v) r_u, show ‖c * v‖ = ‖c‖ * ‖v‖ from norm_mul c v]
    have h2 : (3 / 5 : ℝ) * |d| ≤ |d| * ‖u‖ := by
      calc (3 / 5 : ℝ) * |d| = |d| * (3 / 5) := by ring
        _ ≤ |d| * ‖u‖ := mul_le_mul_of_nonneg_left hu_big.le (abs_nonneg d)
    have h3 : ‖c‖ * ‖v‖ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hv_lt.le (norm_nonneg c)
    linarith
  have hnorm : |d ^ 2 - ‖c‖ ^ 2| * ‖u‖ ≤ |d| * ε_u + ‖c‖ * ε_v := by
    have h := congrArg norm hid_u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    have hr : ‖(d : ℂ) * r_u + c * r_v‖ ≤ |d| * ε_u + ‖c‖ * ε_v := by
      calc ‖(d : ℂ) * r_u + c * r_v‖
          ≤ ‖(d : ℂ) * r_u‖ + ‖c * r_v‖ := norm_add_le _ _
        _ = |d| * ‖r_u‖ + ‖c‖ * ‖r_v‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
        _ ≤ |d| * ε_u + ‖c‖ * ε_v := by gcongr
    linarith
  have h1 : |d ^ 2 - ‖c‖ ^ 2| * (3 / 5) ≤ |d ^ 2 - ‖c‖ ^ 2| * ‖u‖ :=
    mul_le_mul_of_nonneg_left hu_big.le (abs_nonneg _)
  have h2 : |d| * ε_u + ‖c‖ * ε_v ≤ 2 * (‖c‖ * (ε_u + ε_v)) := by
    have ha : |d| * ε_u ≤ 2 * ‖c‖ * ε_u := mul_le_mul_of_nonneg_right hd_bd hεu
    have hb : ‖c‖ * ε_v ≤ 2 * ‖c‖ * ε_v := by nlinarith [norm_nonneg c]
    linarith
  have h3 : 0 ≤ ‖c‖ * (ε_u + ε_v) := by positivity
  linarith

private lemma abs_d_le_of_branch {d c_norm ε : ℝ} (hc0 : 0 ≤ c_norm)
    (hb : |d - c_norm| ≤ 4 * ε ∨ |d + c_norm| ≤ 4 * ε) : |d| ≤ c_norm + 4 * ε := by
  rcases hb with h | h
  · calc |d| = |c_norm + (d - c_norm)| := by ring_nf
      _ ≤ |c_norm| + |d - c_norm| := abs_add_le _ _
      _ ≤ c_norm + 4 * ε := by rw [abs_of_nonneg hc0]; linarith
  · calc |d| = |-c_norm + (d + c_norm)| := by ring_nf
      _ ≤ |-c_norm| + |d + c_norm| := abs_add_le _ _
      _ ≤ c_norm + 4 * ε := by rw [abs_neg, abs_of_nonneg hc0]; linarith

private lemma lower_of_other_gt {u v c : ℂ} {d ε_u ε_v : ℝ}
    (hv : ‖(d : ℂ) * v - star c * u‖ ≤ ε_v) (hd_up : |d| ≤ ‖c‖ + 4 * (ε_u + ε_v))
    (hu_big : 3 / 5 < ‖u‖) :
    (3 / 5 : ℝ) * ‖c‖ - ε_v ≤ (‖c‖ + 4 * (ε_u + ε_v)) * ‖v‖ := by
  have h1 : ‖c‖ * ‖u‖ ≤ |d| * ‖v‖ + ε_v := by
    have heq : ‖star c * u‖ = ‖(d : ℂ) * v - ((d : ℂ) * v - star c * u)‖ :=
      congrArg norm (by ring)
    rw [norm_mul, norm_star] at heq
    have hsub := norm_sub_le ((d : ℂ) * v) ((d : ℂ) * v - star c * u)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hsub
    linarith
  have ha : (3 / 5 : ℝ) * ‖c‖ ≤ ‖c‖ * ‖u‖ := by nlinarith [norm_nonneg c]
  have hb : |d| * ‖v‖ ≤ (‖c‖ + 4 * (ε_u + ε_v)) * ‖v‖ := by gcongr
  linarith

/-- Single-eigenpair spectral branch estimate: if `|‖u‖^2 + ‖v‖^2 - 1| ≤ ε_n ≤ 1/4`,
`‖d u - c v‖ ≤ ε_u`, `‖d v - star c u‖ ≤ ε_v`, and `16 * (ε_u + ε_v) < ‖c‖`, then
`d` lies within `4 * (ε_u + ε_v)` of `±‖c‖` and `1/3 ≤ ‖u‖ ∧ 1/3 ≤ ‖v‖`. -/
theorem eigenpair_spectral_branch {u v c : ℂ} {d ε_u ε_v ε_n : ℝ}
    (hn : |‖u‖ ^ 2 + ‖v‖ ^ 2 - 1| ≤ ε_n)
    (hu : ‖(d : ℂ) * u - c * v‖ ≤ ε_u)
    (hv : ‖(d : ℂ) * v - star c * u‖ ≤ ε_v)
    (hεn : ε_n ≤ 1 / 4)
    (hc : 16 * (ε_u + ε_v) < ‖c‖) :
    (|d - ‖c‖| ≤ 4 * (ε_u + ε_v) ∨ |d + ‖c‖| ≤ 4 * (ε_u + ε_v)) ∧
    1 / 3 ≤ ‖u‖ ∧ 1 / 3 ≤ ‖v‖ := by
  have hεu : 0 ≤ ε_u := (norm_nonneg _).trans hu
  have hεv : 0 ≤ ε_v := (norm_nonneg _).trans hv
  have hcpos : 0 < ‖c‖ := by linarith
  have hsum_low : 3 / 4 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith [abs_le.mp hn]
  have hsum_high : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 5 / 4 := by linarith [abs_le.mp hn]
  have hbig : 3 / 5 < ‖u‖ ∨ 3 / 5 < ‖v‖ := by
    by_contra hle; push Not at hle; nlinarith [norm_nonneg u, norm_nonneg v]
  have hsq_diff : |d ^ 2 - ‖c‖ ^ 2| ≤ 4 * ‖c‖ * (ε_u + ε_v) := by
    rcases hbig with hu_big | hv_big
    · exact spectral_sq_diff_of_gt hsum_high hu hv hc hu_big
    · have h1 := spectral_sq_diff_of_gt (c := star c) (by linarith) hv (by simpa using hu)
        (by simpa [norm_star, add_comm] using hc) hv_big
      simpa [norm_star, add_comm] using h1
  have hbranch : |d - ‖c‖| ≤ 4 * (ε_u + ε_v) ∨ |d + ‖c‖| ≤ 4 * (ε_u + ε_v) := by
    have hprod : |d - ‖c‖| * |d + ‖c‖| = |d ^ 2 - ‖c‖ ^ 2| := by
      rw [← abs_mul]; congr 1; ring
    by_cases hd0 : 0 ≤ d
    · left
      have hge : ‖c‖ ≤ |d + ‖c‖| := by rw [abs_of_nonneg (by linarith)]; linarith
      have hmul : |d - ‖c‖| * ‖c‖ ≤ 4 * (ε_u + ε_v) * ‖c‖ := by
        calc |d - ‖c‖| * ‖c‖ ≤ |d - ‖c‖| * |d + ‖c‖| :=
              mul_le_mul_of_nonneg_left hge (abs_nonneg _)
          _ = |d ^ 2 - ‖c‖ ^ 2| := hprod
          _ ≤ 4 * (ε_u + ε_v) * ‖c‖ := by linarith
      exact le_of_mul_le_mul_right hmul hcpos
    · right
      have hge : ‖c‖ ≤ |d - ‖c‖| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hmul : |d + ‖c‖| * ‖c‖ ≤ 4 * (ε_u + ε_v) * ‖c‖ := by
        calc |d + ‖c‖| * ‖c‖ ≤ |d + ‖c‖| * |d - ‖c‖| :=
              mul_le_mul_of_nonneg_left hge (abs_nonneg _)
          _ = |d - ‖c‖| * |d + ‖c‖| := mul_comm _ _
          _ = |d ^ 2 - ‖c‖ ^ 2| := hprod
          _ ≤ 4 * (ε_u + ε_v) * ‖c‖ := by linarith
      exact le_of_mul_le_mul_right hmul hcpos
  have hd_upper := abs_d_le_of_branch (norm_nonneg c) hbranch
  refine ⟨hbranch, ?_⟩
  rcases hbig with hu_big | hv_big
  · refine ⟨by linarith, ?_⟩
    have hlow := lower_of_other_gt hv hd_upper hu_big
    nlinarith
  · refine ⟨?_, by linarith⟩
    have hlow := lower_of_other_gt (c := star c) (by simpa using hu)
      (by simpa [norm_star, add_comm] using hd_upper) hv_big
    simp only [norm_star, add_comm ε_v ε_u] at hlow
    nlinarith

/-- Simple-eigenvalue dichotomy: under `ε_n ≤ 1/4`, `ε_o ≤ 1/32`, `d₁ ≤ d₂`, and
`32 * (ε_u + ε_v) < ‖c‖`, both `d₁, d₂` lie within `4 * (ε_u + ε_v)` of `±‖c‖` with opposite
signs (`d₁ ≈ -‖c‖`, `d₂ ≈ +‖c‖`), `1/2 ≤ ‖u_j‖, ‖v_j‖`, and
`2 * ‖c‖ - 8 * (ε_u + ε_v) ≤ d₂ - d₁`. -/
theorem simpleEigenvalue_dichotomy {u₁ v₁ u₂ v₂ c : ℂ} {d₁ d₂ ε_u ε_v ε_n ε_o : ℝ}
    (hn₁ : |‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 - 1| ≤ ε_n)
    (hn₂ : |‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 - 1| ≤ ε_n)
    (hu₁ : ‖(d₁ : ℂ) * u₁ - c * v₁‖ ≤ ε_u)
    (hv₁ : ‖(d₁ : ℂ) * v₁ - star c * u₁‖ ≤ ε_v)
    (hu₂ : ‖(d₂ : ℂ) * u₂ - c * v₂‖ ≤ ε_u)
    (hv₂ : ‖(d₂ : ℂ) * v₂ - star c * u₂‖ ≤ ε_v)
    (ho : ‖u₂ * v₁ + u₁ * v₂‖ ≤ ε_o)
    (hεn : ε_n ≤ 1 / 4)
    (hεo : ε_o ≤ 1 / 32)
    (hd : d₁ ≤ d₂)
    (hc : 32 * (ε_u + ε_v) < ‖c‖) :
    (|d₁ - ‖c‖| ≤ 4 * (ε_u + ε_v) ∨ |d₁ + ‖c‖| ≤ 4 * (ε_u + ε_v)) ∧
    (|d₂ - ‖c‖| ≤ 4 * (ε_u + ε_v) ∨ |d₂ + ‖c‖| ≤ 4 * (ε_u + ε_v)) ∧
    (1 / 2 ≤ ‖u₁‖ ∧ 1 / 2 ≤ ‖v₁‖ ∧ 1 / 2 ≤ ‖u₂‖ ∧ 1 / 2 ≤ ‖v₂‖) ∧
    2 * ‖c‖ - 8 * (ε_u + ε_v) ≤ d₂ - d₁ := by
  have hεu : 0 ≤ ε_u := (norm_nonneg _).trans hu₁
  have hεv : 0 ≤ ε_v := (norm_nonneg _).trans hv₁
  have hc16 : 16 * (ε_u + ε_v) < ‖c‖ := by linarith
  obtain ⟨hb1, _, _⟩ := eigenpair_spectral_branch hn₁ hu₁ hv₁ hεn hc16
  obtain ⟨hb2, _, _⟩ := eigenpair_spectral_branch hn₂ hu₂ hv₂ hεn hc16
  have hhalf_of_pair : ∀ {u v : ℂ} {d : ℝ},
      |‖u‖ ^ 2 + ‖v‖ ^ 2 - 1| ≤ ε_n →
      ‖(d : ℂ) * u - c * v‖ ≤ ε_u →
      ‖(d : ℂ) * v - star c * u‖ ≤ ε_v →
      (|d - ‖c‖| ≤ 4 * (ε_u + ε_v) ∨ |d + ‖c‖| ≤ 4 * (ε_u + ε_v)) →
      1 / 2 ≤ ‖u‖ ∧ 1 / 2 ≤ ‖v‖ := by
    intro u v d hn hu hv hb
    have hsum_low : 3 / 4 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by linarith [abs_le.mp hn]
    have hd_up := abs_d_le_of_branch (norm_nonneg c) hb
    have hbig : 3 / 5 < ‖u‖ ∨ 3 / 5 < ‖v‖ := by
      by_contra hle; push Not at hle; nlinarith [norm_nonneg u, norm_nonneg v]
    rcases hbig with hu_big | hv_big
    · refine ⟨by linarith, ?_⟩
      have hlow := lower_of_other_gt hv hd_up hu_big
      nlinarith
    · refine ⟨?_, by linarith⟩
      have hlow := lower_of_other_gt (c := star c) (by simpa using hu)
        (by simpa [norm_star, add_comm] using hd_up) hv_big
      simp only [norm_star, add_comm ε_v ε_u] at hlow
      nlinarith
  obtain ⟨hu1_half, hv1_half⟩ := hhalf_of_pair hn₁ hu₁ hv₁ hb1
  obtain ⟨hu2_half, hv2_half⟩ := hhalf_of_pair hn₂ hu₂ hv₂ hb2
  have hnorm_uv_le : ∀ {u v : ℂ}, |‖u‖ ^ 2 + ‖v‖ ^ 2 - 1| ≤ ε_n → ‖u‖ ≤ 9 / 8 ∧ ‖v‖ ≤ 9 / 8 := by
    intro u v hn
    have hup : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 5 / 4 := by linarith [abs_le.mp hn]
    have hu2 : ‖u‖ ^ 2 ≤ 5 / 4 := by linarith [sq_nonneg ‖v‖]
    have hv2 : ‖v‖ ^ 2 ≤ 5 / 4 := by linarith [sq_nonneg ‖u‖]
    constructor <;> nlinarith [norm_nonneg u, norm_nonneg v]
  obtain ⟨hu1_up, hv1_up⟩ := hnorm_uv_le hn₁
  obtain ⟨hu2_up, hv2_up⟩ := hnorm_uv_le hn₂
  have same_sign_absurd : ∀ s : ℝ, |s| = 1 →
      |d₁ - s * ‖c‖| ≤ 4 * (ε_u + ε_v) → |d₂ - s * ‖c‖| ≤ 4 * (ε_u + ε_v) → False := by
    intro s hs hd1s hd2s
    let r₁ := (d₁ : ℂ) * u₁ - c * v₁
    let r₂ := (d₂ : ℂ) * u₂ - c * v₂
    have hid : ((s * ‖c‖ : ℝ) : ℂ) * (u₂ * v₁ - u₁ * v₂) =
        (((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁) + r₂ * v₁ -
        (((s * ‖c‖ - d₁ : ℝ) : ℂ)) * (u₁ * v₂) - r₁ * v₂ := by
      push_cast; simp only [r₁, r₂]; ring
    have hnorm_id := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul,
      abs_of_nonneg (norm_nonneg c)] at hnorm_id
    have hdiff_le : ‖c‖ * ‖u₂ * v₁ - u₁ * v₂‖ ≤ 13 * (ε_u + ε_v) := by
      have h1 : ‖(((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁)‖ ≤
          4 * (ε_u + ε_v) * ((9 / 8) * (9 / 8)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_mul]; gcongr
      have h2 : ‖(((s * ‖c‖ - d₁ : ℝ) : ℂ)) * (u₁ * v₂)‖ ≤
          4 * (ε_u + ε_v) * ((9 / 8) * (9 / 8)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_mul]; gcongr
      have h3 : ‖r₂ * v₁‖ ≤ ε_u * (9 / 8) := by rw [norm_mul]; gcongr
      have h4 : ‖r₁ * v₂‖ ≤ ε_u * (9 / 8) := by rw [norm_mul]; gcongr
      have htri : ‖(((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁) + r₂ * v₁ -
            (((s * ‖c‖ - d₁ : ℝ) : ℂ)) * (u₁ * v₂) - r₁ * v₂‖ ≤
          ‖(((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁)‖ + ‖r₂ * v₁‖ +
            ‖(((s * ‖c‖ - d₁ : ℝ) : ℂ)) * (u₁ * v₂)‖ + ‖r₁ * v₂‖ := by
        have t1 := norm_sub_le ((((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁) + r₂ * v₁ -
            (((s * ‖c‖ - d₁ : ℝ) : ℂ)) * (u₁ * v₂)) (r₁ * v₂)
        have t2 := norm_sub_le ((((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁) + r₂ * v₁)
            ((((s * ‖c‖ - d₁ : ℝ) : ℂ)) * (u₁ * v₂))
        have t3 := norm_add_le ((((s * ‖c‖ - d₂ : ℝ) : ℂ)) * (u₂ * v₁)) (r₂ * v₁)
        linarith
      linarith
    have hdiff_lt : ‖u₂ * v₁ - u₁ * v₂‖ < 13 / 32 := by
      have hc0 : 0 < ‖c‖ := by linarith
      have h1 : ‖c‖ * ‖u₂ * v₁ - u₁ * v₂‖ < ‖c‖ * (13 / 32) := by linarith
      exact (mul_lt_mul_iff_right₀ hc0).mp h1
    have hlow : 1 / 2 ≤ 2 * ‖u₂ * v₁‖ := by
      have h1 : (1 / 4 : ℝ) ≤ ‖u₂‖ * ‖v₁‖ := by
        calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
          _ ≤ ‖u₂‖ * ‖v₁‖ := mul_le_mul hu2_half hv1_half (by norm_num) (by norm_num)
      rw [norm_mul]; linarith
    have hup : 2 * ‖u₂ * v₁‖ < 1 / 2 := by
      have hsum2 : (2 : ℂ) * (u₂ * v₁) = (u₂ * v₁ + u₁ * v₂) + (u₂ * v₁ - u₁ * v₂) := by ring
      have hnorm2 := congrArg norm hsum2
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm2
      have htri := norm_add_le (u₂ * v₁ + u₁ * v₂) (u₂ * v₁ - u₁ * v₂)
      linarith
    linarith
  have hgap : 2 * ‖c‖ - 8 * (ε_u + ε_v) ≤ d₂ - d₁ := by
    rcases hb1 with h1p | h1m <;> rcases hb2 with h2p | h2m
    · exact False.elim (same_sign_absurd 1 (by norm_num) (by simpa using h1p) (by simpa using h2p))
    · exfalso
      have hle1 : ‖c‖ - 4 * (ε_u + ε_v) ≤ d₁ := by linarith [(abs_le.mp h1p).1]
      have hle2 : d₂ ≤ -‖c‖ + 4 * (ε_u + ε_v) := by linarith [(abs_le.mp h2m).2]
      linarith
    · have hle1 : d₁ ≤ -‖c‖ + 4 * (ε_u + ε_v) := by linarith [(abs_le.mp h1m).2]
      have hle2 : ‖c‖ - 4 * (ε_u + ε_v) ≤ d₂ := by linarith [(abs_le.mp h2p).1]
      linarith
    · exact False.elim (same_sign_absurd (-1) (by norm_num)
        (by simpa [sub_eq_add_neg] using h1m) (by simpa [sub_eq_add_neg] using h2m))
  exact ⟨hb1, hb2, ⟨hu1_half, hv1_half, hu2_half, hv2_half⟩, hgap⟩

/-- Unified unconditional simple-eigenvalue Fourier coefficient bound: under `ε_n ≤ 1/4`,
`ε_o ≤ 1/32`, and `d₁ ≤ d₂`, one always has
`‖c‖ ≤ max (32 * (ε_u + ε_v)) ((d₂ - d₁) / 2 + 4 * (ε_u + ε_v))`. -/
theorem simpleEigenvalue_coeff_bound {u₁ v₁ u₂ v₂ c : ℂ} {d₁ d₂ ε_u ε_v ε_n ε_o : ℝ}
    (hn₁ : |‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 - 1| ≤ ε_n)
    (hn₂ : |‖u₂‖ ^ 2 + ‖v₂‖ ^ 2 - 1| ≤ ε_n)
    (hu₁ : ‖(d₁ : ℂ) * u₁ - c * v₁‖ ≤ ε_u)
    (hv₁ : ‖(d₁ : ℂ) * v₁ - star c * u₁‖ ≤ ε_v)
    (hu₂ : ‖(d₂ : ℂ) * u₂ - c * v₂‖ ≤ ε_u)
    (hv₂ : ‖(d₂ : ℂ) * v₂ - star c * u₂‖ ≤ ε_v)
    (ho : ‖u₂ * v₁ + u₁ * v₂‖ ≤ ε_o)
    (hεn : ε_n ≤ 1 / 4)
    (hεo : ε_o ≤ 1 / 32)
    (hd : d₁ ≤ d₂) :
    ‖c‖ ≤ max (32 * (ε_u + ε_v)) ((d₂ - d₁) / 2 + 4 * (ε_u + ε_v)) := by
  by_cases hc : ‖c‖ ≤ 32 * (ε_u + ε_v)
  · exact hc.trans (le_max_left _ _)
  · push Not at hc
    have hgap := (simpleEigenvalue_dichotomy hn₁ hn₂ hu₁ hv₁ hu₂ hv₂ ho hεn hεo hd hc).2.2.2
    have hhalf : ‖c‖ ≤ (d₂ - d₁) / 2 + 4 * (ε_u + ε_v) := by linarith
    exact hhalf.trans (le_max_right _ _)

end Papers.arxiv_1504_06547

end
