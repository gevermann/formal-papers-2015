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
# Bracket-Index and Polynomial-Symmetry Display Counterexamples for `arXiv:1504.05801v1`

This module provides compiling $3$-adic counterexamples on $\mathbb{C}_3$ (`ℂ_[3]`) at `q = 4`
(satisfying all standing hypotheses of `main.tex`: $p = 3 \ne 2$,
$\lVert 1 - 4 \rVert = 3^{-1} < r_3$, odd positive integer weights $w_i$, and analytic convergence
disc conditions) for the display discrepancies in Equation (2.3) and Theorem 2.2 of `main.tex`
recorded in `README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1504_05801.eq10_rhs_ne_lhs_counterexample`,
  `Papers.arxiv_1504_05801.eq10_prod_index_counterexample`: counterexamples to the extraneous
  factor $t$ and misprinted product index $\prod_{i \ne j}^{n-1} w_j$ in Equation (2.3)
  (`main.tex` lines 227–232).
* `Papers.arxiv_1504_05801.thm2_upper_limit_counterexample`: counterexample showing the upper
  summation limit $m - 1$ instead of $n - 1$ in Theorem 2.2 (`main.tex` line 266) breaks
  $S_n$-symmetry.

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`), lines 227–232 and 266.

## Formalization notes

All counterexamples in this module document the display discrepancies noted in `README.md`
under `## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_1504_05801

open Filter Topology Padic PadicInt QAnalogue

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


private lemma norm_four_pow_sub_one_le_cx (k : ℕ) : ‖(4 : ℂ_[3]) ^ k - 1‖ ≤ (3 : ℝ)⁻¹ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa only [zpow_natCast, norm_four_sub_one_cx] using
    PadicInt.norm_zpow_sub_one_le norm_four_sub_one_lt_one_cx (k : ℤ)

private lemma norm_qInt_four_eq_cx (m : ℕ) : ‖QAnalogue.qInt (4 : ℂ_[3]) m‖ = ‖(m : ℂ_[3])‖ := by
  rw [← qBracket_natCast norm_one_sub_four_cx m]
  exact norm_qBracket_eq norm_one_sub_four_cx
    ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] m)).trans_lt norm_one_sub_four_cx)


private lemma norm_qInt_four_pow_sub_natCast_le_cx (d k : ℕ) :
    ‖QAnalogue.qInt ((4 : ℂ_[3]) ^ d) k - (k : ℂ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
  rw [QAnalogue.qInt_def,
    show (k : ℂ_[3]) = ∑ _i ∈ Finset.range k, (1 : ℂ_[3]) by simp,
    ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun i _ ↦ by rw [← pow_mul]; exact norm_four_pow_sub_one_le_cx (d * i)


private lemma odd_weights_357 : ∀ i : Fin 3, Odd ((![3, 5, 7] : Fin 3 → ℕ) i) := by
  intro i; fin_cases i <;> decide


private lemma norm_one_add_pow_eq_one_cx (W M : ℕ) (hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1) :
    ‖(1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ M‖ = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa only [zpow_natCast] using PadicInt.norm_one_add_zpow_eq_one (p := 3) (by decide) hW1 M

private lemma one_add_pow_ne_zero_cx (W M : ℕ) (hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1) :
    (1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ M ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero (p := 3) (by decide) hW1 M

private lemma norm_qEulerPoly_one_sub_le_cx (W d : ℕ) (hqW : ‖(1 : ℂ_[3]) - (4 : ℂ_[3]) ^ W‖ <
    expRadius 3) :
    ‖qEulerPoly ((4 : ℂ_[3]) ^ W) 1 (d : ℂ_[3]) - ((d : ℂ_[3]) - 1 / 2)‖ ≤ (3 : ℝ)⁻¹ := by
  have hqW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := by rw [norm_sub_rev]; exact hqW.trans expRadius_lt_one
  have hden := one_add_pow_ne_zero_cx W 2 hqW1
  have hden_norm := norm_one_add_pow_eq_one_cx W 2 hqW1
  rw [qEulerPoly_one_deg hden, qBracket_natCast hqW d, qPow_natCast hqW d,
    show (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) d -
        (4 : ℂ_[3]) ^ W * ((4 : ℂ_[3]) ^ W) ^ d / (1 + ((4 : ℂ_[3]) ^ W) ^ 2)) -
        ((d : ℂ_[3]) - 1 / 2) =
      (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) d - (d : ℂ_[3])) +
        ((1 - ((4 : ℂ_[3]) ^ W) ^ (d + 1)) + (((4 : ℂ_[3]) ^ W) ^ 2 - 1) +
          (-(((4 : ℂ_[3]) ^ W) ^ (d + 1) - 1))) / (2 * (1 + ((4 : ℂ_[3]) ^ W) ^ 2)) by
      field_simp [hden]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (norm_qInt_four_pow_sub_natCast_le_cx W d) ?_)
  rw [norm_div, norm_mul, norm_two_cx, hden_norm, mul_one, div_one]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [norm_sub_rev, ← pow_mul]; exact norm_four_pow_sub_one_le_cx (W * (d + 1))
  · rw [← pow_mul]; exact norm_four_pow_sub_one_le_cx (W * 2)
  · rw [norm_neg, ← pow_mul]; exact norm_four_pow_sub_one_le_cx (W * (d + 1))


end Helpers

/-! ### 1. Discrepancies in Equation (2.3) and Theorem 2.2 -/

private lemma eq10_rhs_eval :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let k : Fin 2 → ℕ := ![1, 0]
    QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 3) w 1) *
        qBracket ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w 1)
          (permShiftedArg (by decide : 1 ≤ 3) w 1 k (0 : ℂ_[3])) =
      QAnalogue.qInt (4 : ℂ_[3]) 35 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set w : Fin 3 → ℕ := ![3, 5, 7]
  set k : Fin 2 → ℕ := ![1, 0]
  have hhw : ∀ i : Fin 3, 0 < w i := fun i ↦ (odd_weights_357 i).pos
  have h0 : permShiftedArg (by decide : 1 ≤ 3) w 1 k (0 : ℂ_[3]) =
      algebraMap ℚ_[3] ℂ_[3] ((0 : ℤ_[3]) : ℚ_[3]) +
        permShiftedArg (by decide : 1 ≤ 3) w 1 k (0 : ℂ_[3]) := by simp
  rw [h0, ← qBracket_permLinearArg norm_one_sub_four_cx (by decide : 1 ≤ 3) hhw 1 k (0 : ℂ_[3])
      (0 : ℤ_[3]), permLinearArg_def]
  have hS : prefixWeightSum (by decide : 1 ≤ 3) w 1 k = 5 := by
    rw [prefixWeightSum_def, Fin.sum_univ_two, prefixHatProd_def,
      prefixHatProd_def]
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide]
    simp [w, k, permInitIdx_def]
  have hlast : w (permLastIdx (by decide : 1 ≤ 3) 1) = 7 := by
    rw [permLastIdx_def]; rfl
  rw [PadicInt.coe_zero, map_zero, mul_zero, zero_add, mul_zero, zero_add, hlast, hS,
    qBracket_natCast norm_one_sub_four_cx (7 * 5)]

private lemma eq10_sum_21 :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let k : Fin 2 → ℕ := ![1, 0]
    w 2 * ∑ j : Fin 2, (∏ _i ∈ Finset.univ.erase j, w ⟨j.1, by omega⟩) * k j = 21 := by
  dsimp only
  rw [Fin.sum_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  simp


/-- Counterexample to the literal display Equation (2.3) (`main.tex` lines 227–232), which
multiplies the left-hand bracket by an extraneous factor $t$ and prints $\prod_{i \ne j}^{n-1} w_j$
in place of $\prod_{i \ne j}^{n-1} w_i$: at $n = 3$, $w = (3, 5, 7)$, $k = (1, 0)$, $x = 0$,
$y = 0$, $t = 3$, $q = 4 \in \mathbb{C}_3$, the literal LHS has $3$-adic norm $3^{-2}$ whereas the
RHS has norm $1$. -/
theorem eq10_rhs_ne_lhs_counterexample :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let k : Fin 2 → ℕ := ![1, 0]
    qBracket (4 : ℂ_[3])
        (((∏ j : Fin 2, w ⟨j.1, by omega⟩ : ℕ) : ℂ_[3]) * (0 : ℂ_[3]) +
          ((∏ j : Fin 3, w j : ℕ) : ℂ_[3]) * (0 : ℂ_[3]) +
          ((w 2 * ∑ j : Fin 2, (∏ _i ∈ Finset.univ.erase j, w ⟨j.1, by omega⟩) * k j : ℕ) :
            ℂ_[3])) * (3 : ℂ_[3]) ≠
      QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 3) w 1) *
        qBracket ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w 1)
          ((0 : ℂ_[3]) + permShiftedArg (by decide : 1 ≤ 3) w 1 k (0 : ℂ_[3])) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set w : Fin 3 → ℕ := ![3, 5, 7]
  set k : Fin 2 → ℕ := ![1, 0]
  have hL_arg :
      ((∏ j : Fin 2, w ⟨j.1, by omega⟩ : ℕ) : ℂ_[3]) * (0 : ℂ_[3]) +
        ((∏ j : Fin 3, w j : ℕ) : ℂ_[3]) * (0 : ℂ_[3]) +
        ((w 2 * ∑ j : Fin 2, (∏ _i ∈ Finset.univ.erase j, w ⟨j.1, by omega⟩) * k j : ℕ) :
          ℂ_[3]) = ((21 : ℕ) : ℂ_[3]) := by
    simp only [mul_zero, add_zero, zero_add]; exact_mod_cast eq10_sum_21
  intro heq
  have hnorm_eq := congrArg (‖·‖) heq
  rw [hL_arg, zero_add, eq10_rhs_eval, qBracket_natCast norm_one_sub_four_cx 21, norm_mul,
    norm_qInt_four_eq_cx 21, norm_qInt_four_eq_cx 35, norm_three_cx,
    show ((21 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) * ((7 : ℕ) : ℂ_[3]) by norm_num,
    norm_mul, norm_three_cx, norm_natCast_three_eq_one_cx (by decide : ¬ 3 ∣ 7), mul_one,
    norm_natCast_three_eq_one_cx (by decide : ¬ 3 ∣ 35)] at hnorm_eq
  norm_num at hnorm_eq

/-- Pure indexing counterexample to the misprinted leave-one-out product
$\prod_{i \ne j}^{n-1} w_j$ vs $\prod_{i \ne j}^{n-1} w_i$ in Equation (2.3)
(`main.tex` lines 229–230), independent of the extraneous factor $t$: at $n = 3$, $w = (3, 5, 7)$,
$k = (1, 0)$, $x = 0$, $y = 0$, $q = 4 \in \mathbb{C}_3$, the left bracket has norm $3^{-1}$ whereas
the right-hand side has norm $1$. -/
theorem eq10_prod_index_counterexample :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let k : Fin 2 → ℕ := ![1, 0]
    qBracket (4 : ℂ_[3])
        ((w 2 * ∑ j : Fin 2, (∏ _i ∈ Finset.univ.erase j, w ⟨j.1, by omega⟩) * k j : ℕ) :
          ℂ_[3]) ≠
      QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 3) w 1) *
        qBracket ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w 1)
          (permShiftedArg (by decide : 1 ≤ 3) w 1 k (0 : ℂ_[3])) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  intro heq
  have hnorm_eq := congrArg (‖·‖) heq
  rw [eq10_sum_21, eq10_rhs_eval, qBracket_natCast norm_one_sub_four_cx 21,
    norm_qInt_four_eq_cx 21, norm_qInt_four_eq_cx 35,
    show ((21 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) * ((7 : ℕ) : ℂ_[3]) by norm_num, norm_mul,
    norm_three_cx, norm_natCast_three_eq_one_cx (by decide : ¬ 3 ∣ 7), mul_one,
    norm_natCast_three_eq_one_cx (by decide : ¬ 3 ∣ 35)] at hnorm_eq
  norm_num at hnorm_eq

private noncomputable def thm2Expr (w : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : ℂ_[3] :=
  (QAnalogue.qInt ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w σ) 2)⁻¹ *
    QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 3) w σ) ^ 1 *
    ∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
      (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
        (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 3) σ) *
          prefixWeightSum (by decide : 1 ≤ 3) w σ k) *
        qEulerPoly ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w σ) 1
          ((w (permLastIdx (by decide : 1 ≤ 3) σ) : ℂ_[3]) * (1 : ℂ_[3]) +
            (w (permLastIdx (by decide : 1 ≤ 3) σ) : ℂ_[3]) *
              ∑ j : Fin (1 - 1), (k ⟨j.1, by omega⟩ : ℂ_[3]) /
                (w (permInitIdx (by decide : 1 ≤ 3) σ ⟨j.1, by omega⟩) : ℂ_[3]))


private lemma thm2_norm_expr {w : Fin 3 → ℕ} (hw : ∀ i, Odd (w i)) (σ : Equiv.Perm (Fin 3))
    (hd_norm : ‖((w (permLastIdx (by decide : 1 ≤ 3) σ) : ℂ_[3]) - 1 / 2)‖ = 1) :
    ‖thm2Expr w σ‖ =
      ‖QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 3) w σ)‖ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 3) w σ
  set d : ℕ := w (permLastIdx (by decide : 1 ≤ 3) σ)
  have hqW : ‖(1 : ℂ_[3]) - (4 : ℂ_[3]) ^ W‖ < expRadius 3 :=
    norm_one_sub_pow_lt_expRadius norm_one_sub_four_cx W
  have hqW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := by rw [norm_sub_rev]; exact hqW.trans expRadius_lt_one
  have h2_norm : ‖(QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)⁻¹‖ = 1 := by
    rw [norm_inv, QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one, show (1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W = 1 + ((4 : ℂ_[3]) ^ W) ^ 1 by rw [pow_one],
      norm_one_add_pow_eq_one_cx W 1 hqW1, inv_one]
  have hE_diff := norm_qEulerPoly_one_sub_le_cx W d hqW
  have hE_norm : ‖qEulerPoly ((4 : ℂ_[3]) ^ W) 1 (d : ℂ_[3])‖ = 1 := by
    have hlt : ‖qEulerPoly ((4 : ℂ_[3]) ^ W) 1 (d : ℂ_[3]) - ((d : ℂ_[3]) - 1 / 2)‖ <
        ‖(d : ℂ_[3]) - 1 / 2‖ := by rw [hd_norm]; exact hE_diff.trans_lt (by norm_num)
    rw [show qEulerPoly ((4 : ℂ_[3]) ^ W) 1 (d : ℂ_[3]) = ((d : ℂ_[3]) - 1 / 2) +
        (qEulerPoly ((4 : ℂ_[3]) ^ W) 1 (d : ℂ_[3]) - ((d : ℂ_[3]) - 1 / 2)) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne.symm, max_eq_left hlt.le, hd_norm]
  have halt_sum : ∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
      (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) = 1 := by
    have hprod : ∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
          (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) =
        ∏ i : Fin (3 - 1), ∑ a ∈ Finset.range (w (permInitIdx (by decide : 1 ≤ 3) σ i)),
          (-1 : ℂ_[3]) ^ a := by
      rw [prefixBox_def, ← sum_piFinset_prod_eq_prod_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.prod_pow_eq_pow_sum]
    have hodd_row : ∀ i : Fin (3 - 1),
        ∑ a ∈ Finset.range (w (permInitIdx (by decide : 1 ≤ 3) σ i)),
          (-1 : ℂ_[3]) ^ a = 1 := fun i ↦ by
      obtain ⟨r, hr⟩ := hw (permInitIdx (by decide : 1 ≤ 3) σ i)
      rw [hr]; clear hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]; simp [pow_add]
    rw [hprod]; exact Finset.prod_eq_one fun i _ ↦ hodd_row i
  have hdiff_sum : ‖(∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
        (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
          (4 : ℂ_[3]) ^ (d * prefixWeightSum (by decide : 1 ≤ 3) w σ k)) - 1‖ ≤
      (3 : ℝ)⁻¹ := by
    nth_rw 2 [← halt_sum]; rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
    rw [← mul_sub_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_four_pow_sub_one_le_cx _
  have hsum_norm : ‖∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
      (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
        (4 : ℂ_[3]) ^ (d * prefixWeightSum (by decide : 1 ≤ 3) w σ k)‖ = 1 := by
    have hlt : ‖(∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
        (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
          (4 : ℂ_[3]) ^ (d * prefixWeightSum (by decide : 1 ≤ 3) w σ k)) - 1‖ <
        ‖(1 : ℂ_[3])‖ := by rw [norm_one]; exact hdiff_sum.trans_lt (by norm_num)
    rw [← add_sub_cancel (1 : ℂ_[3]) (∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
          (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
            (4 : ℂ_[3]) ^ (d * prefixWeightSum (by decide : 1 ≤ 3) w σ k)),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne.symm, max_eq_left hlt.le, norm_one]
  have hfactor : ∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
        (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
          (4 : ℂ_[3]) ^ (d * prefixWeightSum (by decide : 1 ≤ 3) w σ k) *
          qEulerPoly ((4 : ℂ_[3]) ^ W) 1
            ((d : ℂ_[3]) * (1 : ℂ_[3]) + (d : ℂ_[3]) * ∑ j : Fin (1 - 1),
              (k ⟨j.1, by omega⟩ : ℂ_[3]) /
                (w (permInitIdx (by decide : 1 ≤ 3) σ
                  ⟨j.1, by omega⟩) : ℂ_[3])) =
      (∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
        (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
          (4 : ℂ_[3]) ^ (d * prefixWeightSum (by decide : 1 ≤ 3) w σ k)) *
        qEulerPoly ((4 : ℂ_[3]) ^ W) 1 (d : ℂ_[3]) := by
    have harg : ∀ k : Fin (3 - 1) → ℕ, (d : ℂ_[3]) * (1 : ℂ_[3]) +
        (d : ℂ_[3]) * ∑ j : Fin (1 - 1), (k ⟨j.1, by omega⟩ : ℂ_[3]) /
          (w (permInitIdx (by decide : 1 ≤ 3) σ ⟨j.1, by omega⟩) : ℂ_[3]) =
        (d : ℂ_[3]) := fun _ ↦ by simp
    simp_rw [harg]
    rw [← Finset.sum_mul]
  rw [thm2Expr, pow_one, mul_right_comm, hfactor, norm_mul, norm_mul, norm_mul, h2_norm, hsum_norm,
    hE_norm, one_mul, one_mul, one_mul]

/-- Counterexample to Theorem 2.2 (`main.tex` line 266), which prints upper limit $m - 1$
instead of $n - 1$ inside the argument of $\mathcal{E}_{m, q^{W_\sigma}}$: at $n = 3$, $m = 1$,
$w = (3, 5, 7)$, $x = 1$, $q = 4 \in \mathbb{C}_3$, comparing $\sigma_1 = 1$ ($W_1 = 15$) and
$\sigma_2 = \mathrm{swap}\,0\,2$ ($W_2 = 35$) gives $3$-adic norms $3^{-1} \ne 1$. -/
theorem thm2_upper_limit_counterexample :
    let w : Fin 3 → ℕ := ![3, 5, 7]
    let σ₁ : Equiv.Perm (Fin 3) := 1
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let f : Equiv.Perm (Fin 3) → ℂ_[3] := fun σ ↦
      (QAnalogue.qInt ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w σ) 2)⁻¹ *
        QAnalogue.qInt (4 : ℂ_[3]) (prefixWeightProd (by decide : 1 ≤ 3) w σ) ^ 1 *
        ∑ k ∈ prefixBox (by decide : 1 ≤ 3) w σ,
          (-1 : ℂ_[3]) ^ (∑ i : Fin (3 - 1), k i) *
            (4 : ℂ_[3]) ^ (w (permLastIdx (by decide : 1 ≤ 3) σ) *
              prefixWeightSum (by decide : 1 ≤ 3) w σ k) *
            qEulerPoly ((4 : ℂ_[3]) ^ prefixWeightProd (by decide : 1 ≤ 3) w σ) 1
              ((w (permLastIdx (by decide : 1 ≤ 3) σ) : ℂ_[3]) * (1 : ℂ_[3]) +
                (w (permLastIdx (by decide : 1 ≤ 3) σ) : ℂ_[3]) *
                  ∑ j : Fin (1 - 1), (k ⟨j.1, by omega⟩ : ℂ_[3]) /
                    (w (permInitIdx (by decide : 1 ≤ 3) σ
                      ⟨j.1, by omega⟩) : ℂ_[3]))
    f σ₁ ≠ f σ₂ := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set w : Fin 3 → ℕ := ![3, 5, 7]
  set σ₁ : Equiv.Perm (Fin 3) := 1
  set σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hd1 : w (permLastIdx (by decide : 1 ≤ 3) σ₁) = 7 := by
    rw [permLastIdx_def]; rfl
  have hd2 : w (permLastIdx (by decide : 1 ≤ 3) σ₂) = 3 := by
    rw [permLastIdx_def]; decide
  have hd1_norm : ‖((w (permLastIdx (by decide : 1 ≤ 3) σ₁) : ℂ_[3]) - 1 / 2)‖ = 1 := by
    rw [hd1, show ((7 : ℕ) : ℂ_[3]) - 1 / 2 = ((13 : ℕ) : ℂ_[3]) / 2 by norm_num, norm_div,
      norm_two_cx, norm_natCast_three_eq_one_cx (m := 13) (by decide), div_one]
  have hd2_norm : ‖((w (permLastIdx (by decide : 1 ≤ 3) σ₂) : ℂ_[3]) - 1 / 2)‖ = 1 := by
    rw [hd2, show ((3 : ℕ) : ℂ_[3]) - 1 / 2 = ((5 : ℕ) : ℂ_[3]) / 2 by norm_num, norm_div,
      norm_two_cx, norm_natCast_three_eq_one_cx (m := 5) (by decide), div_one]
  have hW1 : prefixWeightProd (by decide : 1 ≤ 3) w σ₁ = 15 := by
    rw [prefixWeightProd_def, Fin.prod_univ_two, permInitIdx_def]; rfl
  have hW2 : prefixWeightProd (by decide : 1 ≤ 3) w σ₂ = 35 := by
    rw [prefixWeightProd_def, Fin.prod_univ_two, permInitIdx_def]; decide
  have hnorm1 : ‖thm2Expr w σ₁‖ = (3 : ℝ)⁻¹ := by
    rw [thm2_norm_expr odd_weights_357 σ₁ hd1_norm, hW1, norm_qInt_four_eq_cx 15,
      show ((15 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) * ((5 : ℕ) : ℂ_[3]) by norm_num, norm_mul,
      norm_three_cx, norm_natCast_three_eq_one_cx (m := 5) (by decide), mul_one]
  have hnorm2 : ‖thm2Expr w σ₂‖ = 1 := by
    rw [thm2_norm_expr odd_weights_357 σ₂ hd2_norm, hW2, norm_qInt_four_eq_cx 35,
      norm_natCast_three_eq_one_cx (m := 35) (by decide)]
  change thm2Expr w σ₁ ≠ thm2Expr w σ₂
  intro heq
  have hn := congrArg (‖·‖) heq
  rw [hnorm1, hnorm2] at hn
  norm_num at hn

end Papers.arxiv_1504_05801
