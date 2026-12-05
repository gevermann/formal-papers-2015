module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry V. Dolgy, Dae San Kim, Taekyun Kim,
   "Some identities of symmetry for q-Euler polynomials under the symmetric group of degree n
   arising from fermionic p-adic q-integrals on Z_p", arXiv:1504.05801 (v1),
   https://arxiv.org/abs/1504.05801v1. Original paper copyright (c) 2015 Dmitry V. Dolgy,
   Dae San Kim, Taekyun Kim, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_05801.BracketExpansion

/-!
# Integral-Measure and Moment-Exponent Counterexamples for `arXiv:1504.05801v1`

This module provides compiling $3$-adic counterexamples on $\mathbb{C}_3$ (`ℂ_[3]`) at `q = 4`
(satisfying all standing hypotheses of `main.tex`: $p = 3 \ne 2$,
$\lVert 1 - 4 \rVert = 3^{-1} < r_3$, odd positive integer weights $w_i$, and analytic convergence
disc conditions) for the fermionic-measure and moment-exponent discrepancies in Theorem 2.1,
Equation (2.7), and Equation (2.8) of `main.tex` recorded in `README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1504_05801.thm1_bosonic_measure_counterexample`: counterexample showing the
  literal bosonic measure $\mathrm{d}\mu_{q^{W_\sigma}}(y)$ in Theorem 2.1 (`main.tex`
  line 221) breaks $S_n$-symmetry at $n = 2$, $w = (1, 3)$, $x = 0$, $q = 4 \in \mathbb{C}_3$.
* `Papers.arxiv_1504_05801.eq14_inv_measure_counterexample`: counterexample showing
  $\mathrm{d}\mu_{q^{-W}}(y)$ instead of $\mathrm{d}\mu_{-q^W}(y)$ in Equation (2.7)
  (`main.tex` line 285) fails at $n = 2$, $w = (1, 3)$, $m = 1$, $x = 0$, $q = 4 \in \mathbb{C}_3$.
* `Papers.arxiv_1504_05801.eq15_exponent_counterexample`: counterexample showing exponent $n$
  instead of $m$ in the LHS integral of Equation (2.8) (`main.tex` line 311) fails at $n = 2$,
  $m = 0$, $w = (1, 3)$, $x = 0$, $q = 4 \in \mathbb{C}_3$.

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`), lines 221, 285, and 311.

## Formalization notes

All counterexamples in this module document the display discrepancies noted in `README.md`
under `## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_1504_05801

open Filter Topology Padic PadicInt QAnalogue
open scoped PowerSeries

section Helpers

private lemma norm_three_cx : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact
  (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
    (by simpa using Padic.norm_p (p := 3))

private lemma norm_one_sub_four_cx : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
  rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, norm_three_cx]
  exact inv_lt_expRadius (p := 3) (by decide)


private lemma norm_four_sub_one_cx : ‖(4 : ℂ_[3]) - 1‖ = (3 : ℝ)⁻¹ := by
  rw [show (4 : ℂ_[3]) - 1 = (3 : ℂ_[3]) by norm_num, norm_three_cx]


private lemma norm_four_sub_one_lt_one_cx : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
  rw [norm_four_sub_one_cx]; norm_num


private lemma norm_two_cx : ‖(2 : ℂ_[3])‖ = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact
  PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)

private lemma norm_zero_mul_one_sub_four_cx :
    ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
  simpa using expRadius_pos (p := 3)


private lemma norm_natCast_three_eq_one_cx {m : ℕ} (hm : ¬ 3 ∣ m) : ‖(m : ℂ_[3])‖ = 1 := by
  have hr : ‖((m % 3 : ℕ) : ℂ_[3])‖ = 1 := by
    have hr' : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr' with h | h <;> rw [h] <;> simp [norm_two_cx]
  have hlt : ‖(3 : ℂ_[3]) * ((m / 3 : ℕ) : ℂ_[3])‖ < ‖((m % 3 : ℕ) : ℂ_[3])‖ := by
    rw [hr, norm_mul, norm_three_cx]
    exact (mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] (m / 3))).trans_lt (by norm_num)
  rw [show (m : ℂ_[3]) = ((m % 3 : ℕ) : ℂ_[3]) + (3 : ℂ_[3]) * ((m / 3 : ℕ) : ℂ_[3]) by
      exact_mod_cast (by omega : m = m % 3 + 3 * (m / 3)),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hr]


private lemma expRadius_three_sq : expRadius 3 ^ 2 = (3 : ℝ)⁻¹ := by
  rw [expRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num


private lemma prefixBox_fin2_one (w : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2))
    (hidx : w (permInitIdx (by decide : 1 ≤ 2) σ 0) = 1) :
    prefixBox (by decide : 1 ≤ 2) w σ = {![0]} := by
  ext k
  simp only [prefixBox_def, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro hk; ext i; have hi0 : i = 0 := Fin.ext (by omega)
    rw [hi0]; have h0 := hk 0; rw [hidx] at h0; exact Nat.lt_one_iff.mp h0
  · rintro rfl i; have hi0 : i = 0 := Fin.ext (by omega); rw [hi0, hidx]; decide


end Helpers

/-! ### 1. Discrepancies in Theorem 2.1, Equation (2.7), and Equation (2.8) -/

private lemma thm1_hc1 (w : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) (k : Fin (2 - 1) → ℕ) :
    ContDiffOne (fun y : ℤ_[3] ↦
      Padic.qBracket (4 : ℂ_[3]) (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have heq : (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
        (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y)) =
      fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
        (((w (permLastIdx (by decide : 1 ≤ 2) σ) *
          prefixWeightSum (by decide : 1 ≤ 2) w σ k : ℕ) : ℂ_[3]) +
          (prefixWeightProd (by decide : 1 ≤ 2) w σ : ℂ_[3]) *
            algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) := by
    ext y; rw [permLinearArg_def, mul_zero, add_zero, add_comm]
  rw [heq]
  exact Padic.contDiffOne_qBracket_affine (p := 3) norm_one_sub_four_cx
    ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] _)).trans_lt norm_one_sub_four_cx)
    (IsUltrametricDist.norm_natCast_le_one ℂ_[3] _)

private lemma thm1_norm_hc1 (w : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) (k : Fin (2 - 1) → ℕ) :
    ‖(thm1_hc1 w σ k).toContinuousMap‖ ≤ 1 := by
  have hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 := by
    simpa using Padic.expRadius_pos (p := 3)
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun y ↦ ?_
  rw [ContDiffOne.coe_toContinuousMap,
    Padic.norm_qBracket_eq norm_one_sub_four_cx
      (norm_permLinearArg_mul_one_sub_lt (by decide : 1 ≤ 2) w σ k norm_one_sub_four_cx hx y)]
  simpa only [norm_zero, max_eq_left zero_le_one] using
    norm_permLinearArg_le (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y


private noncomputable def thm1Expr (w : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) (m : ℕ) : ℂ_[3] :=
  (QAnalogue.qInt ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ) 2)⁻¹ *
    ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
      (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
        (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) σ) *
          prefixWeightSum (by decide : 1 ≤ 2) w σ k) *
        qVolkenbornIntegral 3
          ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ)
          (fun y : ℤ_[3] ↦
            Padic.qBracket (4 : ℂ_[3])
              (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m)


private lemma thm1_bounded (w : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ m : ℕ, ‖thm1Expr w σ m * (m.factorial : ℂ_[3])⁻¹‖ * Padic.expRadius 3 ^ m ≤ C := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w σ
  have hqW := Padic.norm_one_sub_pow_lt_expRadius norm_one_sub_four_cx W
  have hbd_k : ∀ k : Fin (2 - 1) → ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ m : ℕ,
      ‖qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
          (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
            (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m) *
          (m.factorial : ℂ_[3])⁻¹‖ * Padic.expRadius 3 ^ m ≤ Ck := fun k ↦ by
    have hM : max 1 ‖(thm1_hc1 w σ k).toContinuousMap‖ * Padic.expRadius 3 ≤ Padic.expRadius 3 := by
      rw [max_eq_left (thm1_norm_hc1 w σ k), one_mul]
    simpa only [PowerSeries.isBoundedPadic_iff, PowerSeries.coeff_mk] using
      (thm1_hc1 w σ k).isBoundedPadic_qVolkenbornIntegral_pow hqW Padic.expRadius_pos.le hM
  choose Ck hCk0 hCk using hbd_k
  let c0 : ℂ_[3] := (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)⁻¹
  let ck : (Fin (2 - 1) → ℕ) → ℂ_[3] := fun k ↦
    (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
      (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) σ) *
        prefixWeightSum (by decide : 1 ≤ 2) w σ k)
  let C : ℝ := ‖c0‖ * ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ, ‖ck k‖ * Ck k
  refine ⟨C, mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hCk0 k)), fun m ↦ ?_⟩
  have hsum_bd : ‖∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
        ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
          (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
            (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m) *
          (m.factorial : ℂ_[3])⁻¹‖ * Padic.expRadius 3 ^ m ≤
      ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ, ‖ck k‖ * Ck k := by
    calc _ ≤ (∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ, ‖ck k‖ *
            ‖qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W) _ * (m.factorial : ℂ_[3])⁻¹‖) *
            Padic.expRadius 3 ^ m :=
          mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ by rw [mul_assoc, norm_mul]))
            (pow_nonneg Padic.expRadius_pos.le _)
      _ = ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
            ‖ck k‖ * (‖qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W) _ * (m.factorial : ℂ_[3])⁻¹‖ *
              Padic.expRadius 3 ^ m) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hCk k m) (norm_nonneg _)
  have hfact : thm1Expr w σ m * (m.factorial : ℂ_[3])⁻¹ =
      c0 * ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
        ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
          (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
            (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m) *
          (m.factorial : ℂ_[3])⁻¹ := by
    simp only [thm1Expr, c0, ck, mul_assoc, Finset.sum_mul]
    exact congrArg (c0 * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hfact, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)

private lemma thm1_eq_tsum (w : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)) (t : ℂ_[3])
    (ht : max 1 ‖(0 : ℂ_[3])‖ * ‖t‖ < Padic.expRadius 3) :
    (QAnalogue.qInt ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ) 2)⁻¹ *
        ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
          (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
            (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) σ) *
              prefixWeightSum (by decide : 1 ≤ 2) w σ k) *
            qVolkenbornIntegral 3
              ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ)
              (fun y : ℤ_[3] ↦ Padic.exp (Padic.qBracket (4 : ℂ_[3])
                (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) * t)) =
      ∑' m : ℕ, (thm1Expr w σ m * (m.factorial : ℂ_[3])⁻¹) * t ^ m := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w σ
  have hqW := Padic.norm_one_sub_pow_lt_expRadius norm_one_sub_four_cx W
  let ck : (Fin (2 - 1) → ℕ) → ℂ_[3] := fun k ↦
    (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
      (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) σ) *
        prefixWeightSum (by decide : 1 ≤ 2) w σ k)
  have ht_lt : ∀ k : Fin (2 - 1) → ℕ,
      max 1 ‖(thm1_hc1 w σ k).toContinuousMap‖ * ‖t‖ < Padic.expRadius 3 := fun k ↦
    (mul_le_mul_of_nonneg_right (by
      rw [norm_zero, max_eq_left zero_le_one, max_eq_left (thm1_norm_hc1 w σ k)])
      (norm_nonneg t)).trans_lt ht
  have hterm_s : ∀ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
      Summable (fun m : ℕ ↦
        ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
          (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
            (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m) *
          (t ^ m / (m.factorial : ℂ_[3]))) := fun k _ ↦ by
    obtain ⟨_, hs, _⟩ := (thm1_hc1 w σ k).qVolkenbornIntegral_exp_mul_eq_tsum hqW (ht_lt k)
    simpa only [mul_assoc] using hs.mul_left (ck k)
  have hbox : ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
      ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
        (fun y : ℤ_[3] ↦ Padic.exp (Padic.qBracket (4 : ℂ_[3])
          (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) * t)) =
      ∑' m : ℕ, ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
        ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
          (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
            (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m) *
          (t ^ m / (m.factorial : ℂ_[3])) := by
    rw [Summable.tsum_finsetSum (s := prefixBox (by decide : 1 ≤ 2) w σ) hterm_s]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨_, hs, heq⟩ := (thm1_hc1 w σ k).qVolkenbornIntegral_exp_mul_eq_tsum hqW (ht_lt k)
    rw [heq, ← hs.tsum_mul_left (ck k)]; exact tsum_congr fun m ↦ by ring
  have hbox_s : Summable (fun m : ℕ ↦ ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
      ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)
        (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
          (permLinearArg (by decide : 1 ≤ 2) w σ k (0 : ℂ_[3]) y) ^ m) *
        (t ^ m / (m.factorial : ℂ_[3]))) :=
    (hasSum_sum fun k hk ↦ (hterm_s k hk).hasSum).summable
  change (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)⁻¹ *
      ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ,
        ck k * qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W) _ = _
  rw [hbox, ← hbox_s.tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [thm1Expr, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [ck]; rw [div_eq_mul_inv]; ring

private lemma thm1_eval_swap_k (a : ℕ) :
    qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ 3)
        (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
          (permLinearArg (by decide : 1 ≤ 2) ![1, 3] (Equiv.swap 0 1) ![a] (0 : ℂ_[3]) y) ^ 1) =
      QAnalogue.qInt (4 : ℂ_[3]) 3 *
        Padic.qBernoulliPoly ((4 : ℂ_[3]) ^ 3) 1 ((a : ℂ_[3]) / 3) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set w : Fin 2 → ℕ := ![1, 3]
  set σ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hq := norm_one_sub_four_cx
  have hhw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hW2 : prefixWeightProd (by decide : 1 ≤ 2) w σ₂ = 3 := by
    rw [prefixWeightProd_def, Fin.prod_univ_one, permInitIdx_def]; decide
  have hlast2 : w (permLastIdx (by decide : 1 ≤ 2) σ₂) = 1 := by
    rw [permLastIdx_def]; decide
  have harg_pt : ∀ y : ℤ_[3], Padic.qBracket (4 : ℂ_[3])
      (permLinearArg (by decide : 1 ≤ 2) w σ₂ ![a] (0 : ℂ_[3]) y) ^ 1 =
      QAnalogue.qInt (4 : ℂ_[3]) 3 *
        Padic.qBracket ((4 : ℂ_[3]) ^ 3)
          (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (a : ℂ_[3]) / 3) := fun y ↦ by
    have hw0 : w (permInitIdx (by decide : 1 ≤ 2) σ₂ 0) = 3 := by
      rw [permInitIdx_def]; decide
    rw [pow_one, qBracket_permLinearArg hq (by decide : 1 ≤ 2) hhw σ₂ ![a] (0 : ℂ_[3]) y,
      hW2, permShiftedArg_def, Fin.sum_univ_one, mul_zero, zero_add, hlast2, hw0]
    simp only [Nat.cast_one, one_mul, Matrix.cons_val_zero, Nat.cast_ofNat]
  have harg_lt : ‖(a : ℂ_[3]) / 3‖ * ‖(1 : ℂ_[3]) - (4 : ℂ_[3]) ^ 3‖ < Padic.expRadius 3 := by
    rw [Padic.norm_one_sub_pow_eq hq 3, norm_div, show ((3 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) by norm_num]
    have h3ne : ‖(3 : ℂ_[3])‖ ≠ 0 := by rw [norm_three_cx]; norm_num
    rw [show ‖(a : ℂ_[3])‖ / ‖(3 : ℂ_[3])‖ * (‖(3 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖) =
      ‖(a : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ by field_simp [h3ne]]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] a)).trans_lt hq
  have hq3 := Padic.norm_one_sub_pow_lt_expRadius hq 3
  have hc1_sh : ContDiffOne (fun y : ℤ_[3] ↦ Padic.qBracket ((4 : ℂ_[3]) ^ 3)
      (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (a : ℂ_[3]) / 3)) := by
    rw [show (fun y : ℤ_[3] ↦ Padic.qBracket ((4 : ℂ_[3]) ^ 3)
          (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (a : ℂ_[3]) / 3)) =
        fun y : ℤ_[3] ↦ Padic.qBracket ((4 : ℂ_[3]) ^ 3)
          ((a : ℂ_[3]) / 3 + (1 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) from
      funext fun y ↦ by rw [one_mul, add_comm]]
    exact Padic.contDiffOne_qBracket_affine (p := 3) (c := 1) hq3 harg_lt (by simp)
  rw [qVolkenbornIntegral_congr harg_pt, qVolkenbornIntegral_const_mul hq3 _ hc1_sh]
  congr 1; simpa only [pow_one] using qVolkenbornIntegral_qBracket_coe_add_pow hq3 harg_lt 1

/-- Counterexample to Theorem 2.1 (`main.tex` line 221), where the integral uses the bosonic
measure $\mathrm{d}\mu_{q^{W_\sigma}}(y)$ instead of the fermionic measure
$\mathrm{d}\mu_{-q^{W_\sigma}}(y)$: at $n = 2$, $w = (1, 3)$, $x = 0$, $q = 4 \in \mathbb{C}_3$,
comparing the $t^1$ coefficients of the two sides at $\sigma_1 = 1$ and
$\sigma_2 = \mathrm{swap}\,0\,1$ yields $-1 / 25 \ne -121 / 4225$. -/
theorem thm1_bosonic_measure_counterexample :
    ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 ∧
      ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 ∧
      let w : Fin 2 → ℕ := ![1, 3]
      let σ₁ : Equiv.Perm (Fin 2) := 1
      let σ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      ¬ ∀ t : ℂ_[3], max 1 ‖(0 : ℂ_[3])‖ * ‖t‖ < Padic.expRadius 3 →
        (QAnalogue.qInt ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ₁) 2)⁻¹ *
            ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ₁,
              (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
                (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) σ₁) *
                  prefixWeightSum (by decide : 1 ≤ 2) w σ₁ k) *
                qVolkenbornIntegral 3
                  ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ₁)
                  (fun y : ℤ_[3] ↦
                    Padic.exp (Padic.qBracket (4 : ℂ_[3])
                      (permLinearArg (by decide : 1 ≤ 2) w σ₁ k (0 : ℂ_[3]) y) * t)) =
          (QAnalogue.qInt ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ₂) 2)⁻¹ *
            ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w σ₂,
              (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
                (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) σ₂) *
                  prefixWeightSum (by decide : 1 ≤ 2) w σ₂ k) *
                qVolkenbornIntegral 3
                  ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w σ₂)
                  (fun y : ℤ_[3] ↦
                    Padic.exp (Padic.qBracket (4 : ℂ_[3])
                      (permLinearArg (by decide : 1 ≤ 2) w σ₂ k (0 : ℂ_[3]) y) * t)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨norm_one_sub_four_cx, norm_zero_mul_one_sub_four_cx, ?_⟩; dsimp only
  set w : Fin 2 → ℕ := ![1, 3]
  set σ₁ : Equiv.Perm (Fin 2) := 1
  set σ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  intro hsymm
  let s : ℕ → ℂ_[3] := fun k ↦ algebraMap ℚ_[3] ℂ_[3] ((3 : ℚ_[3]) ^ k)
  have hsn : ∀ k : ℕ, ‖s k‖ = (3 : ℝ)⁻¹ ^ k := fun k ↦ by
    simp only [s, norm_algebraMap', norm_pow]
    rw [show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 3)]
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp_rw [hsn]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hs_ne : ∀ k : ℕ, s k ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp (by rw [hsn]; exact pow_ne_zero k (by norm_num))
  have hev : ∀ᶠ m in atTop,
      ∑' k : ℕ, (thm1Expr w σ₁ k * (k.factorial : ℂ_[3])⁻¹) * s m ^ k =
        ∑' k : ℕ, (thm1Expr w σ₂ k * (k.factorial : ℂ_[3])⁻¹) * s m ^ k := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually
      (Iio_mem_nhds (Padic.expRadius_pos (p := 3)))] with m hm
    have htm : max 1 ‖(0 : ℂ_[3])‖ * ‖s m‖ < Padic.expRadius 3 := by
      simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using hm
    rw [← thm1_eq_tsum w σ₁ (s m) htm, ← thm1_eq_tsum w σ₂ (s m) htm]
    exact hsymm (s m) htm
  have hcoeff1 := PowerSeries.coeff_eq_of_tsum_eq_eventually Padic.expRadius_pos
    (thm1_bounded w σ₁) (thm1_bounded w σ₂) hs0 hs_ne hev 1
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, mul_one] at hcoeff1
  have he1 : thm1Expr w σ₁ 1 = (-1 / 25 : ℂ_[3]) := by
    have hW1 : prefixWeightProd (by decide : 1 ≤ 2) w σ₁ = 1 := by
      rw [prefixWeightProd_def, Fin.prod_univ_one, permInitIdx_def]; rfl
    have hlast1 : w (permLastIdx (by decide : 1 ≤ 2) σ₁) = 3 := by
      rw [permLastIdx_def]; rfl
    have hidx1 : w (permInitIdx (by decide : 1 ≤ 2) σ₁ 0) = 1 := by
      rw [permInitIdx_def]; rfl
    have hbox1 := prefixBox_fin2_one w σ₁ hidx1
    have hS0 : prefixWeightSum (by decide : 1 ≤ 2) w σ₁ ![0] = 0 := by
      rw [prefixWeightSum_def, Fin.sum_univ_one, prefixHatProd_def]; simp
    have harg1 : ∀ y : ℤ_[3], Padic.qBracket (4 : ℂ_[3])
          (permLinearArg (by decide : 1 ≤ 2) w σ₁ ![0] (0 : ℂ_[3]) y) ^ 1 =
        Padic.qBracket (4 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) ^ 1 := fun y ↦ by
      rw [permLinearArg_def, hW1, hlast1, hS0, mul_zero, add_zero, Nat.cast_zero, add_zero,
        Nat.cast_one, one_mul]
    dsimp only [thm1Expr]
    rw [hbox1, Finset.sum_singleton, hW1, pow_one, hlast1, hS0, mul_zero, pow_zero, mul_one,
      show ∑ i : Fin (2 - 1), (![0] : Fin 1 → ℕ) i = 0 by simp, pow_zero, one_mul,
      qVolkenbornIntegral_congr harg1,
      qVolkenbornIntegral_qBracket_pow norm_one_sub_four_cx 1,
      Padic.qBernoulli_one_right (by norm_num : (1 : ℂ_[3]) + 4 ≠ 0)]
    norm_num [QAnalogue.qInt_def, Finset.sum_range_succ]
  have he2 : thm1Expr w σ₂ 1 = (-121 / 4225 : ℂ_[3]) := by
    have hW2 : prefixWeightProd (by decide : 1 ≤ 2) w σ₂ = 3 := by
      rw [prefixWeightProd_def, Fin.prod_univ_one, permInitIdx_def]; decide
    have hlast2 : w (permLastIdx (by decide : 1 ≤ 2) σ₂) = 1 := by
      rw [permLastIdx_def]; decide
    have hidx2 : w (permInitIdx (by decide : 1 ≤ 2) σ₂ 0) = 3 := by
      rw [permInitIdx_def]; decide
    have hbox2 : prefixBox (by decide : 1 ≤ 2) w σ₂ = {![0], ![1], ![2]} := by
      ext k
      simp only [prefixBox_def, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk; have h0 : k 0 < 3 := hidx2 ▸ hk 0
        interval_cases hv : k 0 <;> [left; (right; left); (right; right)] <;>
          (ext i; fin_cases i; exact hv)
      · rintro (rfl | rfl | rfl) i <;>
          (have hi0 : i = 0 := Fin.ext (by omega); rw [hi0, hidx2]; decide)
    have hm1 : (![0] : Fin 1 → ℕ) ∉ ({![1], ![2]} : Finset (Fin 1 → ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ absurd (congrFun h 0) (by decide), fun h ↦ absurd (congrFun h 0) (by decide)⟩
    have hm2 : (![1] : Fin 1 → ℕ) ∉ ({![2]} : Finset (Fin 1 → ℕ)) :=
      Finset.notMem_singleton.mpr fun h ↦ absurd (congrFun h 0) (by decide)
    have hB_deg1 : ∀ a : ℕ,
        Padic.qBernoulliPoly ((4 : ℂ_[3]) ^ 3) 1 ((a : ℂ_[3]) / 3) =
          QAnalogue.qInt (4 : ℂ_[3]) a / QAnalogue.qInt (4 : ℂ_[3]) 3 -
            (4 : ℂ_[3]) ^ a / (1 + (4 : ℂ_[3]) ^ 3) := fun a ↦ by
      have hq := norm_one_sub_four_cx
      have hne := Padic.qInt_ne_zero_of_norm_one_sub_lt_expRadius hq (by decide : 1 ≤ 3)
      have hqpow_div : Padic.qPow ((4 : ℂ_[3]) ^ 3) ((a : ℂ_[3]) / 3) = (4 : ℂ_[3]) ^ a := by
        rw [Padic.qPow_pow_left hq 3, show ((3 : ℕ) : ℂ_[3]) * ((a : ℂ_[3]) / 3) =
            (a : ℂ_[3]) by push_cast; ring, Padic.qPow_natCast hq a]
      have hbr_div : Padic.qBracket ((4 : ℂ_[3]) ^ 3) ((a : ℂ_[3]) / 3) =
          QAnalogue.qInt (4 : ℂ_[3]) a / QAnalogue.qInt (4 : ℂ_[3]) 3 := by
        refine mul_left_cancel₀ hne ?_
        rw [← Padic.qBracket_natCast_mul hq 3 ((a : ℂ_[3]) / 3),
          show ((3 : ℕ) : ℂ_[3]) * ((a : ℂ_[3]) / 3) = (a : ℂ_[3]) by push_cast; ring,
          Padic.qBracket_natCast hq a, mul_div_cancel₀ _ hne]
      rw [Padic.qBernoulliPoly_one_deg (by norm_num : (1 : ℂ_[3]) + (4 : ℂ_[3]) ^ 3 ≠ 0),
        hqpow_div, hbr_div]
    have hS_a : ∀ a : ℕ, prefixWeightSum (by decide : 1 ≤ 2) w σ₂ ![a] = a :=
      fun a ↦ by
        rw [prefixWeightSum_def, Fin.sum_univ_one, prefixHatProd_def]; simp
    dsimp only [thm1Expr]
    rw [hW2, hlast2, hbox2, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
    simp only [hS_a 0, hS_a 1, hS_a 2]
    dsimp only [w, σ₂]
    rw [thm1_eval_swap_k 0, thm1_eval_swap_k 1, thm1_eval_swap_k 2, hB_deg1 0, hB_deg1 1,
      hB_deg1 2]
    norm_num [QAnalogue.qInt_def, Finset.sum_range_succ]
  rw [he1, he2] at hcoeff1; norm_num at hcoeff1

private lemma eq14_volkenborn_inv_diff_le
    (hqinv : ‖(1 : ℂ_[3]) - (4 : ℂ_[3])⁻¹‖ < Padic.expRadius 3) :
    ‖volkenbornIntegral
        (fun y : ℤ_[3] ↦ Padic.qPow (4 : ℂ_[3])⁻¹ (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]))) - 1‖ ≤
      (3 : ℝ)⁻¹ ^ 2 / Padic.expRadius 3 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [volkenbornIntegral_qPow_eq hqinv,
    ite_eq_right (by norm_num : (4 : ℂ_[3])⁻¹ ≠ 1), Padic.qLog_def]
  set t : ℂ_[3] := (4 : ℂ_[3])⁻¹ - 1
  have ht_norm : ‖t‖ = (3 : ℝ)⁻¹ := by
    rw [norm_inv_sub_one_eq norm_four_sub_one_lt_one_cx, norm_four_sub_one_cx]
  have ht_lt : ‖(1 : ℂ_[3]) * t‖ < 1 := by rw [one_mul, ht_norm]; norm_num
  have hs := (Padic.hasSum_degLog (p := 3) ht_lt).summable.sum_add_tsum_nat_add 3
  rw [← Padic.degLog_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hs
  simp only [pow_zero, zero_add, pow_one, one_mul, Nat.cast_one, div_one, neg_mul,
    neg_one_sq] at hs
  have ht_ne : t ≠ 0 := by norm_num [t]
  have hsplit_eq : Padic.degLog (1 : ℂ_[3]) t / t - 1 = (-t ^ 2 / 2 + t ^ 3 / 3) / t +
      (∑' k : ℕ, (-1 : ℂ_[3]) ^ (k + 3) * t ^ (k + 4) / ((k + 4 : ℕ) : ℂ_[3])) / t := by
    rw [← hs]; field_simp [ht_ne]; norm_num [Nat.cast_ofNat]; ring
  have hrem_norm :
      ‖∑' k : ℕ, (-1 : ℂ_[3]) ^ (k + 3) * t ^ (k + 4) / ((k + 4 : ℕ) : ℂ_[3])‖ ≤
        (3 : ℝ)⁻¹ ^ 4 / Padic.expRadius 3 ^ 3 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (div_nonneg (by positivity) (pow_nonneg Padic.expRadius_pos.le _)) fun k ↦ ?_
    have hleg := Padic.norm_inv_natCast_mul_expRadius_pow_le_one (p := 3) (K := ℂ_[3]) (k + 3)
    have hpow_le : ((3 : ℝ)⁻¹ / Padic.expRadius 3) ^ (k + 3) ≤
        ((3 : ℝ)⁻¹ / Padic.expRadius 3) ^ 3 :=
      pow_le_pow_of_le_one (div_nonneg (by norm_num) Padic.expRadius_pos.le)
        ((div_le_one Padic.expRadius_pos).mpr (Padic.inv_lt_expRadius (p := 3) (by decide)).le)
        (by omega)
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, ht_norm, show k + 4 = k + 3 + 1 by omega,
      show (3 : ℝ)⁻¹ ^ (k + 3 + 1) * ‖(((k + 3 + 1 : ℕ) : ℂ_[3])⁻¹)‖ =
        (3 : ℝ)⁻¹ * (‖(((k + 3 + 1 : ℕ) : ℂ_[3])⁻¹)‖ * Padic.expRadius 3 ^ (k + 3)) *
          ((3 : ℝ)⁻¹ / Padic.expRadius 3) ^ (k + 3) by
        rw [pow_succ', div_pow]; field_simp [(Padic.expRadius_pos (p := 3)).ne']]
    calc _ ≤ (3 : ℝ)⁻¹ * 1 * ((3 : ℝ)⁻¹ / Padic.expRadius 3) ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hleg (by norm_num)) hpow_le
          (pow_nonneg (div_nonneg (by norm_num) Padic.expRadius_pos.le) (k + 3)) (by norm_num)
      _ = (3 : ℝ)⁻¹ ^ 4 / Padic.expRadius 3 ^ 3 := by rw [div_pow]; ring
  have h12_norm : ‖(-t ^ 2 / 2 + t ^ 3 / 3) / t‖ = (3 : ℝ)⁻¹ ^ 2 := by
    have hval : (-t ^ 2 / 2 + t ^ 3 / 3) / t = (9 : ℂ_[3]) / 16 := by
      dsimp only [t]; field_simp; norm_num
    rw [hval, norm_div, show (9 : ℂ_[3]) = (3 : ℂ_[3]) ^ 2 by norm_num, norm_pow,
      norm_three_cx, show (16 : ℂ_[3]) = ((16 : ℕ) : ℂ_[3]) by norm_num,
      norm_natCast_three_eq_one_cx (m := 16) (by decide), div_one]
  have hrem_div : ‖(∑' k : ℕ, (-1 : ℂ_[3]) ^ (k + 3) * t ^ (k + 4) / ((k + 4 : ℕ) : ℂ_[3])) /
      t‖ ≤ (3 : ℝ)⁻¹ ^ 2 / Padic.expRadius 3 := by
    rw [norm_div, ht_norm]
    refine (div_le_div_of_nonneg_right hrem_norm (by positivity)).trans_eq ?_
    rw [show Padic.expRadius 3 ^ 3 = Padic.expRadius 3 ^ 2 * Padic.expRadius 3 by ring,
      expRadius_three_sq]; field_simp [Padic.expRadius_pos.ne']
  rw [hsplit_eq]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h12_norm.le.trans
    (le_div_self (by positivity) Padic.expRadius_pos (Padic.expRadius_lt_one (p := 3)).le))
    hrem_div)

/-- Counterexample to Equation (2.7) (`main.tex` line 285), which prints
$\mathrm{d}\mu_{q^{-W}}(y)$ instead of $\mathrm{d}\mu_{-q^W}(y)$ on the LHS: at $n = 2$, $m = 1$,
$w = (1, 3)$, $\sigma = 1$, $k = (0)$, $x = 0$, $q = 4 \in \mathbb{C}_3$, the literal LHS bosonic
$q$-Volkenborn integral with parameter $q^{-W} = 4^{-1}$ has $3$-adic norm $< 1$, whereas the RHS
equals $\mathcal{E}_{1, 4}(0) = -4 / 17$ of $3$-adic norm $1$. -/
theorem eq14_inv_measure_counterexample :
    ∃ (hq : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3)
      (hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3),
      let w : Fin 2 → ℕ := ![1, 3]
      let W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
      qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ W)⁻¹
          (fun y : ℤ_[3] ↦ permShiftedBracketMap 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2)
            (w := w) (fun i ↦ by fin_cases i <;> decide) 1 ![0] (0 : ℂ_[3]) hx y ^ 1) ≠
        ∑ l ∈ Finset.range (1 + 1),
          ((1 : ℕ).choose l : ℂ_[3]) *
            (QAnalogue.qInt (4 : ℂ_[3]) (w (permLastIdx (by decide : 1 ≤ 2) 1)) /
                QAnalogue.qInt (4 : ℂ_[3]) W) ^ (1 - l) *
              QAnalogue.qInt ((4 : ℂ_[3]) ^ w (permLastIdx (by decide : 1 ≤ 2) 1))
                (prefixWeightSum (by decide : 1 ≤ 2) w 1 ![0]) ^ (1 - l) *
              (4 : ℂ_[3]) ^ (l * w (permLastIdx (by decide : 1 ≤ 2) 1) *
                prefixWeightSum (by decide : 1 ≤ 2) w 1 ![0]) *
              Padic.qEulerPoly ((4 : ℂ_[3]) ^ W) l
                ((w (permLastIdx (by decide : 1 ≤ 2) 1) : ℂ_[3]) * (0 : ℂ_[3])) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨norm_one_sub_four_cx, norm_zero_mul_one_sub_four_cx, ?_⟩; dsimp only
  set w : Fin 2 → ℕ := ![1, 3]
  set V : ℂ_[3] := volkenbornIntegral
    (fun y : ℤ_[3] ↦ Padic.qPow (4 : ℂ_[3])⁻¹ (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])))
  have hW : prefixWeightProd (by decide : 1 ≤ 2) w 1 = 1 := by
    rw [prefixWeightProd_def, Fin.prod_univ_one]; rfl
  have hS : prefixWeightSum (by decide : 1 ≤ 2) w 1 ![0] = 0 := by
    rw [prefixWeightSum_def, Fin.sum_univ_one, prefixHatProd_def]; simp
  have hrhs :
      ∑ l ∈ Finset.range (1 + 1),
          ((1 : ℕ).choose l : ℂ_[3]) *
            (QAnalogue.qInt (4 : ℂ_[3]) (w (permLastIdx (by decide : 1 ≤ 2) 1)) /
                QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 2) w 1)) ^
                (1 - l) *
              QAnalogue.qInt ((4 : ℂ_[3]) ^ w (permLastIdx (by decide : 1 ≤ 2) 1))
                (prefixWeightSum (by decide : 1 ≤ 2) w 1 ![0]) ^ (1 - l) *
              (4 : ℂ_[3]) ^ (l * w (permLastIdx (by decide : 1 ≤ 2) 1) *
                prefixWeightSum (by decide : 1 ≤ 2) w 1 ![0]) *
              Padic.qEulerPoly ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w 1) l
                ((w (permLastIdx (by decide : 1 ≤ 2) 1) : ℂ_[3]) * (0 : ℂ_[3])) =
        (-4 / 17 : ℂ_[3]) := by
    rw [hW, hS, pow_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
      QAnalogue.qInt_zero, pow_one, mul_zero, pow_zero, one_mul, zero_mul,
      Padic.qEulerPoly_zero_arg, Nat.sub_self, zero_add]
    rw [Padic.qEuler_one_right (by norm_num : (1 : ℂ_[3]) + 4 ^ 2 ≠ 0)]; norm_num
  have hqinv : ‖(1 : ℂ_[3]) - (4 : ℂ_[3])⁻¹‖ < Padic.expRadius 3 := by
    rw [norm_sub_rev, norm_inv_sub_one_eq norm_four_sub_one_lt_one_cx,
      norm_four_sub_one_cx]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  have hlhs_eq :
      qVolkenbornIntegral 3 ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w 1)⁻¹
          (fun y : ℤ_[3] ↦ permShiftedBracketMap 3 (4 : ℂ_[3]) norm_one_sub_four_cx
            (by decide : 1 ≤ 2) (w := w) (fun i ↦ by fin_cases i <;> decide) 1 ![0] (0 : ℂ_[3])
            norm_zero_mul_one_sub_four_cx y ^ 1) =
        (-3 : ℂ_[3])⁻¹ * (1 - V⁻¹) := by
    have hpt : (fun y : ℤ_[3] ↦ permShiftedBracketMap 3 (4 : ℂ_[3]) norm_one_sub_four_cx
          (by decide : 1 ≤ 2) (w := w) (fun i ↦ by fin_cases i <;> decide) 1 ![0] (0 : ℂ_[3])
          norm_zero_mul_one_sub_four_cx y ^ 1) =
        fun y : ℤ_[3] ↦ (-3 : ℂ_[3])⁻¹ * (1 - padicQPow 3 (4 : ℂ_[3])
          norm_four_sub_one_lt_one_cx y) := by
      ext y
      rw [pow_one, permShiftedBracketMap_apply, hW, pow_one, permShiftedArg_def,
        Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, Nat.cast_zero, zero_div, mul_zero, add_zero]
      rw [Padic.qBracket_of_ne_one (by norm_num : (4 : ℂ_[3]) ≠ 1),
        Padic.qPow_eq_padicQPow norm_one_sub_four_cx y, div_eq_inv_mul]
      norm_num
    have hc1_p : ContDiffOne (fun y : ℤ_[3] ↦
        padicQPow 3 (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y) := by
      rw [show (fun y : ℤ_[3] ↦ padicQPow 3 (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y) =
          fun y : ℤ_[3] ↦ Padic.qPow (4 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) from
        funext fun y ↦ (Padic.qPow_eq_padicQPow norm_one_sub_four_cx y).symm]
      simpa only [zero_add, one_mul] using Padic.contDiffOne_qPow_affine (p := 3) (z := 0)
        (c := 1) norm_one_sub_four_cx (by simp [Padic.expRadius_pos]) (by simp)
    have hW1 : ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w 1)⁻¹ =
        (4 : ℂ_[3])⁻¹ := by rw [hW, pow_one]
    have hqsub : qVolkenbornIntegral 3 (4 : ℂ_[3])⁻¹
          (fun y : ℤ_[3] ↦ (-3 : ℂ_[3])⁻¹ * (1 - padicQPow 3 (4 : ℂ_[3])
            norm_four_sub_one_lt_one_cx y)) =
        (-3 : ℂ_[3])⁻¹ * qVolkenbornIntegral 3 (4 : ℂ_[3])⁻¹
          (fun y : ℤ_[3] ↦ (1 : ℂ_[3]) - padicQPow 3 (4 : ℂ_[3])
            norm_four_sub_one_lt_one_cx y) :=
      qVolkenbornIntegral_const_mul hqinv (-3 : ℂ_[3])⁻¹ ((ContDiffOne.const 1).sub hc1_p)
    have hc_neg : ContDiffOne (fun y : ℤ_[3] ↦ (-1 : ℂ_[3]) *
        padicQPow 3 (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y) :=
      (ContDiffOne.const (-1)).mul hc1_p
    rw [hpt, hW1, hqsub,
      qVolkenbornIntegral_congr (fun y ↦ show (1 : ℂ_[3]) -
        padicQPow 3 (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y =
        (1 : ℂ_[3]) + (-1 : ℂ_[3]) *
          padicQPow 3 (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y by ring),
      qVolkenbornIntegral_add hqinv (ContDiffOne.const 1) hc_neg,
      qVolkenbornIntegral_const hqinv 1,
      qVolkenbornIntegral_const_mul hqinv (-1 : ℂ_[3]) hc1_p, neg_one_mul, ← sub_eq_add_neg]
    congr 2; rw [qVolkenbornIntegral_def]
    have hmul1 : ∀ y : ℤ_[3], padicQPow 3 (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y *
        Padic.qPow (4 : ℂ_[3])⁻¹ (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) = 1 := fun y ↦ by
      rw [Padic.qPow_eq_padicQPow hqinv y,
        padicQPow_inv (p := 3) (u := (4 : ℂ_[3])) norm_four_sub_one_lt_one_cx y,
        mul_inv_cancel₀
          (padicQPow_ne_zero (p := 3) (4 : ℂ_[3]) norm_four_sub_one_lt_one_cx y)]
    rw [volkenbornIntegral_congr hmul1, volkenbornIntegral_const, one_div]
  have hvolk_norm : ‖V‖ = 1 := norm_volkenbornIntegral_qPow_eq_one hqinv
  have hvolk_diff : ‖V - 1‖ ≤ (3 : ℝ)⁻¹ ^ 2 / Padic.expRadius 3 :=
    eq14_volkenborn_inv_diff_le hqinv
  have hlhs_lt : ‖(-3 : ℂ_[3])⁻¹ * (1 - V⁻¹)‖ < 1 := by
    have hv_ne : V ≠ 0 := norm_ne_zero_iff.mp (by rw [hvolk_norm]; exact one_ne_zero)
    rw [show (-3 : ℂ_[3])⁻¹ * (1 - V⁻¹) = (V - 1) / ((-3 : ℂ_[3]) * V) by field_simp [hv_ne],
      norm_div, norm_mul, norm_neg, norm_three_cx, hvolk_norm, mul_one]
    refine (div_le_div_of_nonneg_right hvolk_diff (by positivity)).trans_lt ?_
    rw [show (3 : ℝ)⁻¹ ^ 2 / Padic.expRadius 3 / (3 : ℝ)⁻¹ = (3 : ℝ)⁻¹ / Padic.expRadius 3 by
      field_simp [Padic.expRadius_pos.ne']]
    exact (div_lt_one Padic.expRadius_pos).mpr (Padic.inv_lt_expRadius (p := 3) (by decide))
  have hrhs_norm : ‖(-4 / 17 : ℂ_[3])‖ = 1 := by
    rw [norm_div, norm_neg, show (4 : ℂ_[3]) = ((4 : ℕ) : ℂ_[3]) by norm_num,
      show (17 : ℂ_[3]) = ((17 : ℕ) : ℂ_[3]) by norm_num,
      norm_natCast_three_eq_one_cx (m := 4) (by decide),
      norm_natCast_three_eq_one_cx (m := 17) (by decide), div_one]
  intro heq; rw [hlhs_eq, hrhs] at heq
  have hn := congrArg (‖·‖) heq; rw [hrhs_norm] at hn; linarith

/-- Counterexample to Equation (2.8) (`main.tex` line 311), whose LHS integral raises the bracket
to exponent $n$ instead of $m$: at $n = 2$, $m = 0$, $w = (1, 3)$, $\sigma = 1$, $x = 0$,
$q = 4 \in \mathbb{C}_3$, the literal LHS equals $12 / 1105$ whereas the RHS equals $1 / 5$. -/
theorem eq15_exponent_counterexample :
    ∃ (hq : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3)
      (hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3),
      let w : Fin 2 → ℕ := ![1, 3]
      let W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
      (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)⁻¹ * QAnalogue.qInt (4 : ℂ_[3]) W ^ 0 *
          ∑ k ∈ prefixBox (by decide : 1 ≤ 2) w 1,
            (-1 : ℂ_[3]) ^ (∑ i : Fin (2 - 1), k i) *
              (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 2) 1) *
                prefixWeightSum (by decide : 1 ≤ 2) w 1 k) *
              fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W)
                (by
                  rw [norm_sub_rev]
                  exact (Padic.norm_one_sub_pow_lt_expRadius hq W).trans Padic.expRadius_lt_one)
                (permShiftedBracketMap 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) (w := w)
                  (fun i ↦ by fin_cases i <;> decide) 1 k (0 : ℂ_[3]) hx ^ 2) ≠
        permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 2) w 1 0 (0 : ℂ_[3]) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨norm_one_sub_four_cx, norm_zero_mul_one_sub_four_cx, ?_⟩; dsimp only
  set w : Fin 2 → ℕ := ![1, 3]
  have hW : prefixWeightProd (by decide : 1 ≤ 2) w 1 = 1 := by
    rw [prefixWeightProd_def, Fin.prod_univ_one]; rfl
  have hidx : w (permInitIdx (by decide : 1 ≤ 2) 1 0) = 1 := by
    rw [permInitIdx_def]; rfl
  have hbox := prefixBox_fin2_one w 1 hidx
  have hint2 : fermionicQIntegral 3 (by decide)
      ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 2) w 1)
      (by
        rw [norm_sub_rev]
        exact (Padic.norm_one_sub_pow_lt_expRadius norm_one_sub_four_cx _).trans
          Padic.expRadius_lt_one)
      (permShiftedBracketMap 3 (4 : ℂ_[3]) norm_one_sub_four_cx (by decide : 1 ≤ 2)
        (w := w) (fun i ↦ by fin_cases i <;> decide) 1 ![0] (0 : ℂ_[3])
        norm_zero_mul_one_sub_four_cx ^ 2) =
      Padic.qEuler (4 : ℂ_[3]) 2 := by
    rw [fermionicQIntegral_permShiftedBracket_pow 3 (by decide) (4 : ℂ_[3])
      norm_one_sub_four_cx (by decide : 1 ≤ 2) (fun i ↦ by fin_cases i <;> decide) 1 ![0]
      (0 : ℂ_[3]) norm_zero_mul_one_sub_four_cx 2, hW, pow_one,
      permShiftedArg_def, Fin.sum_univ_one]
    simp
  have hE2 : Padic.qEuler (4 : ℂ_[3]) 2 = (12 / 221 : ℂ_[3]) := by
    have hE1 : Padic.qEuler (4 : ℂ_[3]) 1 = (-4 / 17 : ℂ_[3]) := by
      rw [Padic.qEuler_one_right (by norm_num : (1 : ℂ_[3]) + 4 ^ 2 ≠ 0)]; norm_num
    have hE2_def := Padic.qEuler_def (4 : ℂ_[3]) 2
    dsimp only at hE2_def
    rw [hE2_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      pow_zero, mul_one, pow_one, Padic.qEuler_zero, hE1]
    norm_num
  have hS0 : prefixWeightSum (by decide : 1 ≤ 2) w 1 ![0] = 0 := by
    rw [prefixWeightSum_def, Fin.sum_univ_one, prefixHatProd_def]; simp
  have hrhs : permPowerSumEulerSum (4 : ℂ_[3]) (by decide : 1 ≤ 2) w 1 0 (0 : ℂ_[3]) =
      (1 / 5 : ℂ_[3]) := by
    rw [permPowerSumEulerSum_def, hW, pow_one, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
      Padic.qEulerPoly_zero_deg, permSymmetricAltQPowerSum_eq, hbox, Finset.sum_singleton,
      hS0]
    norm_num [QAnalogue.qInt_def, Finset.sum_range_succ]
  rw [hbox, Finset.sum_singleton, hint2, hE2, hrhs, hW, pow_one, hS0]
  simp only [mul_zero, pow_zero]
  norm_num [QAnalogue.qInt_def, Finset.sum_range_succ]

end Papers.arxiv_1504_05801
