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

public import Papers.arxiv_1504_05801.IntegralSymmetry

/-!
# Section 1 and Equation (2.1) Source Display Counterexamples for `arXiv:1504.05801v1`

This module provides compiling $3$-adic counterexamples on $\mathbb{C}_3$ (`ℂ_[3]`) at `q = 4`
(satisfying all standing hypotheses of `main.tex`: $p = 3 \ne 2$,
$\lVert 1 - 4 \rVert = 3^{-1} < r_3$, odd positive integer weights $w_i$, and analytic convergence
disc conditions) for the Section 1 and Equation (2.1) display discrepancies in `main.tex` recorded
in `README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1504_05801.eq4_omitted_pow_counterexample`: counterexample to the literal RHS
  of Equation (1.4) (`main.tex` line 122), which omits $q^l$, on $n = 2$, $q = 4 \in \mathbb{C}_3$,
  $f \equiv 1$.
* `Papers.arxiv_1504_05801.eq6_volkenborn_measure_counterexample`: counterexample to the
  intermediate bosonic $\mathrm{d}\mu_q(y)$ integral in Equation (1.6) (`main.tex` line 136) at
  $n = 1$, $x = 0$, $q = 4 \in \mathbb{C}_3$.
* `Papers.arxiv_1504_05801.eq8_bosonic_norm_counterexample`: divergence counterexample to the
  normalizing factor $[p^N]_{q^W}^{-1}$ in the second line of Equation (2.1) (`main.tex`
  line 171).
* `Papers.arxiv_1504_05801.eq8_upper_limit_counterexample`: counterexample to the upper index
  $n$ instead of $n - 1$ in the double-sum limit of Equation (2.1) (`main.tex` lines 177–180).

## Source correspondence

- `main.tex` (`arXiv:1504.05801v1`), lines 122, 136, 171, and 177–180.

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


private lemma norm_one_sub_four_cx_eq : ‖(1 : ℂ_[3]) - 4‖ = (3 : ℝ)⁻¹ := by
  rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, norm_three_cx]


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


private lemma norm_four_pow_sub_one_lt_one_cx (W : ℕ) :
    ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := by
  rw [norm_sub_rev]
  exact (norm_one_sub_pow_lt_expRadius norm_one_sub_four_cx W).trans expRadius_lt_one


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


private lemma norm_qInt_four_eq_cx (m : ℕ) : ‖QAnalogue.qInt (4 : ℂ_[3]) m‖ = ‖(m : ℂ_[3])‖ := by
  rw [← qBracket_natCast norm_one_sub_four_cx m]
  exact norm_qBracket_eq norm_one_sub_four_cx
    ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] m)).trans_lt norm_one_sub_four_cx)


private lemma expRadius_three_sq : expRadius 3 ^ 2 = (3 : ℝ)⁻¹ := by
  rw [expRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num


private lemma norm_exp_sub_one_sub_self_le_sq_cx {z : ℂ_[3]} (hz : ‖z‖ ≤ (3 : ℝ)⁻¹) :
    ‖exp z - 1 - z‖ ≤ (3 : ℝ)⁻¹ ^ 2 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlt : ‖z‖ < expRadius 3 := hz.trans_lt (inv_lt_expRadius (p := 3) (by decide))
  have hs := (summable_exp_term (p := 3) hlt).sum_add_tsum_nat_add 4
  rw [← exp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hs
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    Nat.factorial_one, pow_one, one_mul] at hs
  rw [show exp z - 1 - z =
      ((2 : ℂ_[3])⁻¹ * z ^ 2 + ((3 : ℕ).factorial : ℂ_[3])⁻¹ * z ^ 3) +
        ∑' k : ℕ, (((k + 4).factorial : ℂ_[3])⁻¹ * z ^ (k + 4)) by linear_combination -hs]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · have h6 : ‖((3 : ℕ).factorial : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
      rw [show ((3 : ℕ).factorial : ℂ_[3]) = (2 : ℂ_[3]) * (3 : ℂ_[3]) by norm_num,
        norm_mul, norm_two_cx, norm_three_cx, one_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_inv, norm_two_cx, inv_one, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg z) hz 2
    · rw [norm_mul, norm_inv, h6, norm_pow]
      calc ((3 : ℝ)⁻¹)⁻¹ * ‖z‖ ^ 3 ≤ ((3 : ℝ)⁻¹)⁻¹ * (3 : ℝ)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 3) (by positivity)
        _ = (3 : ℝ)⁻¹ ^ 2 := by ring
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ ?_
    have hleg := norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := 3) (K := ℂ_[3]) (k + 4)
    have hfac : ‖((k + 4).factorial : ℂ_[3])⁻¹‖ ≤ (expRadius 3 ^ (k + 4))⁻¹ := by
      have hexp_pos : (0 : ℝ) < expRadius 3 ^ (k + 4) := pow_pos expRadius_pos _
      rw [← mul_le_mul_iff_right₀ hexp_pos, mul_inv_cancel₀ hexp_pos.ne', mul_comm]
      exact hleg
    have hq_le : (3 : ℝ)⁻¹ / expRadius 3 ≤ 1 :=
      (div_le_one expRadius_pos).mpr (inv_lt_expRadius (p := 3) (by decide)).le
    have hpow4 : ((3 : ℝ)⁻¹ / expRadius 3) ^ 4 = (3 : ℝ)⁻¹ ^ 2 := by
      rw [div_pow, show (expRadius 3) ^ 4 = (expRadius 3 ^ 2) ^ 2 by ring, expRadius_three_sq]; ring
    rw [norm_mul, norm_pow]
    calc ‖((k + 4).factorial : ℂ_[3])⁻¹‖ * ‖z‖ ^ (k + 4)
        ≤ (expRadius 3 ^ (k + 4))⁻¹ * (3 : ℝ)⁻¹ ^ (k + 4) :=
          mul_le_mul hfac (pow_le_pow_left₀ (norm_nonneg z) hz _) (pow_nonneg (norm_nonneg z) _)
            (inv_nonneg.mpr (pow_nonneg expRadius_pos.le _))
      _ = ((3 : ℝ)⁻¹ / expRadius 3) ^ (k + 4) := by rw [div_pow]; ring
      _ ≤ ((3 : ℝ)⁻¹ / expRadius 3) ^ 4 :=
          pow_le_pow_of_le_one (div_nonneg (by positivity) expRadius_pos.le) hq_le (by omega)
      _ = (3 : ℝ)⁻¹ ^ 2 := hpow4

private lemma norm_one_add_pow_eq_one_cx (W M : ℕ) (hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1) :
    ‖(1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ M‖ = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa only [zpow_natCast] using PadicInt.norm_one_add_zpow_eq_one (p := 3) (by decide) hW1 M

private lemma one_add_pow_ne_zero_cx (W M : ℕ) (hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1) :
    (1 : ℂ_[3]) + ((4 : ℂ_[3]) ^ W) ^ M ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero (p := 3) (by decide) hW1 M

private lemma sum_range_mul_split_cx {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ ξ ∈ Finset.range (m * n), g ξ =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]


end Helpers

/-! ### 1. Discrepancies in Section 1 (Equations (1.4), (1.6)) and Equation (2.1) -/

/-- Counterexample to Equation (1.4) (`main.tex` line 122), whose literal RHS omits the factor
$q^l$ inside the sum over $0 \le l \le n - 1$: at $n = 2$, $q = 4 \in \mathbb{C}_3$, and
$f \equiv 1$, the LHS evaluates to $15$ whereas the literal RHS evaluates to $0$. -/
theorem eq4_omitted_pow_counterexample :
    ∃ (hq : ‖(4 : ℂ_[3]) - 1‖ < 1),
      let f : C(ℤ_[3], ℂ_[3]) := ContinuousMap.const ℤ_[3] 1
      (4 : ℂ_[3]) ^ 2 • fermionicQIntegral 3 (by decide) 4 hq
          (f.comp ⟨fun x ↦ x + 2, by fun_prop⟩) +
        (-1 : ℂ_[3]) ^ (2 - 1) • fermionicQIntegral 3 (by decide) 4 hq f ≠
      QAnalogue.qInt (4 : ℂ_[3]) 2 •
        ∑ l ∈ Finset.range 2, (-1 : ℂ_[3]) ^ (2 - 1 - l) • f (l : ℤ_[3]) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨norm_four_sub_one_lt_one_cx, ?_⟩
  dsimp only
  have hcomp : (ContinuousMap.const ℤ_[3] (1 : ℂ_[3])).comp ⟨fun x ↦ x + 2, by fun_prop⟩ =
      ContinuousMap.const ℤ_[3] 1 := ContinuousMap.ext fun _ ↦ rfl
  rw [hcomp, fermionicQIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [QAnalogue.qInt_def, Finset.sum_range_succ]

/-- Counterexample to Equation (1.6) (`main.tex` line 136), which writes the bosonic integral
$\mathrm{d}\mu_q(y)$ instead of $\mathrm{d}\mu_{-q}(y)$: at $n = 1$, $x = 0$,
$q = 4 \in \mathbb{C}_3$, the true polynomial value $\mathcal{E}_{1, 4}(0) = -4 / 17$ differs
from the literal RHS $\int_{\mathbb{Z}_3} [y]_4\,\mathrm{d}\mu_4(y) = \beta_{1, 4} = -1 / 5$. -/
theorem eq6_volkenborn_measure_counterexample :
    ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 ∧
      qEulerPoly (4 : ℂ_[3]) 1 0 ≠
        ∑ l ∈ Finset.range (1 + 1),
          ((1 : ℕ).choose l : ℂ_[3]) * qPow (4 : ℂ_[3]) ((l : ℂ_[3]) * 0) *
            PadicInt.qVolkenbornIntegral 3 (4 : ℂ_[3])
              (fun y : ℤ_[3] ↦ qBracket (4 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) ^ l) *
            qBracket (4 : ℂ_[3]) 0 ^ (1 - l) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨norm_one_sub_four_cx, ?_⟩
  rw [qEulerPoly_zero_arg, qEuler_one_right (by norm_num : (1 : ℂ_[3]) + 4 ^ 2 ≠ 0),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, qPow_zero_right, pow_zero,
    one_mul, mul_one, qBracket_zero_right, Nat.sub_zero, pow_one, zero_pow (by decide : 1 ≠ 0),
    mul_zero, zero_add, Nat.sub_self]
  have h1 : PadicInt.qVolkenbornIntegral 3 (4 : ℂ_[3])
      (fun y : ℤ_[3] ↦ qBracket (4 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]))) =
      qBernoulli (4 : ℂ_[3]) 1 := by
    simpa only [pow_one] using PadicInt.qVolkenbornIntegral_qBracket_pow norm_one_sub_four_cx 1
  rw [h1, qBernoulli_one_right (by norm_num : (1 : ℂ_[3]) + 4 ≠ 0)]
  norm_num

/-- Divergence counterexample to the second line of Equation (2.1) (`main.tex` line 171), where the
normalizing factor prints $[p^N]_{q^W}^{-1}$ instead of $[p^N]_{-q^W}^{-1}$: at $n = 2$,
$w = (3, 5)$, $\sigma = 1$, $k = (0)$, $x = 0$, $t = 0$, $q = 4 \in \mathbb{C}_3$, the true integral
is $1$ whereas the $N$-th partial sum has $3$-adic norm $3^N$ and diverges. -/
theorem eq8_bosonic_norm_counterexample :
    ∃ (hq : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3)
      (hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3)
      (ht : max 1 ‖(0 : ℂ_[3])‖ * ‖(0 : ℂ_[3])‖ < Padic.expRadius 3),
      let w : Fin 2 → ℕ := ![3, 5]
      let W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
      ¬ Tendsto (fun N : ℕ ↦
          (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) (3 ^ N))⁻¹ *
            ∑ y ∈ Finset.range (3 ^ N),
              (-((4 : ℂ_[3]) ^ W)) ^ y *
                permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht
                  (y : ℤ_[3]))
        atTop
        (𝓝 (fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W)
          (by
            rw [norm_sub_rev]
            exact (Padic.norm_one_sub_pow_lt_expRadius hq W).trans Padic.expRadius_lt_one)
          (permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht))) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 := norm_one_sub_four_cx
  have hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 :=
    norm_zero_mul_one_sub_four_cx
  have ht : max 1 ‖(0 : ℂ_[3])‖ * ‖(0 : ℂ_[3])‖ < Padic.expRadius 3 := by
    simpa using Padic.expRadius_pos
  refine ⟨hq, hx, ht, ?_⟩; dsimp only
  set w : Fin 2 → ℕ := ![3, 5]
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
  have hW_eq : W = 3 := by
    rw [show W = prefixWeightProd (by decide : 1 ≤ 2) w 1 from rfl,
      prefixWeightProd_def, Fin.prod_univ_one]; rfl
  have hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := norm_four_pow_sub_one_lt_one_cx W
  have hint_one : fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1
      (permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht) = 1 := by
    rw [show permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht =
        ContinuousMap.const ℤ_[3] (1 : ℂ_[3]) from
      ContinuousMap.ext fun y ↦ by simp [permExpGenIntegrand_apply], fermionicQIntegral_const]
  change ¬ Tendsto _ atTop (𝓝 (fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1
    (permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht)))
  rw [hint_one]
  intro hlim
  have hnorm_lim := hlim.norm; rw [norm_one] at hnorm_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm_lim 1 zero_lt_one
  set N := N₀ + 1
  have hN := hN₀ N (by omega)
  have hsum_norm : ‖(QAnalogue.qInt ((4 : ℂ_[3]) ^ W) (3 ^ N))⁻¹ *
      ∑ y ∈ Finset.range (3 ^ N), (-((4 : ℂ_[3]) ^ W)) ^ y *
        permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht
          (y : ℤ_[3])‖ = (3 : ℝ) ^ N := by
    have hodd : Odd (3 ^ N) := (by decide : Odd 3).pow
    have h1q : (1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W ≠ 0 := by
      simpa only [pow_one] using one_add_pow_ne_zero_cx W 1 hW1
    have h1sub : (1 : ℂ_[3]) - (4 : ℂ_[3]) ^ W ≠ 0 := by rw [hW_eq]; norm_num
    have hval : (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) (3 ^ N))⁻¹ *
        ∑ y ∈ Finset.range (3 ^ N), (-((4 : ℂ_[3]) ^ W)) ^ y *
          permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht
            (y : ℤ_[3]) =
        (((1 - (4 : ℂ_[3]) ^ W) / (1 - ((4 : ℂ_[3]) ^ W) ^ (3 ^ N))) *
          ((1 + ((4 : ℂ_[3]) ^ W) ^ (3 ^ N)) / (1 + (4 : ℂ_[3]) ^ W))) := by
      have hsum_neg : ∑ y ∈ Finset.range (3 ^ N), (-((4 : ℂ_[3]) ^ W)) ^ y * (1 : ℂ_[3]) =
          (1 + ((4 : ℂ_[3]) ^ W) ^ (3 ^ N)) / (1 + (4 : ℂ_[3]) ^ W) := by
        simp only [mul_one]
        rw [eq_div_iff h1q, mul_comm,
          show (1 + (4 : ℂ_[3]) ^ W) * ∑ y ∈ Finset.range (3 ^ N), (-((4 : ℂ_[3]) ^ W)) ^ y =
            ∑ y ∈ Finset.range (3 ^ N),
              ((-((4 : ℂ_[3]) ^ W)) ^ y - (-((4 : ℂ_[3]) ^ W)) ^ (y + 1)) from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [pow_succ']; ring,
          Finset.sum_range_sub' _ (3 ^ N), pow_zero, hodd.neg_pow, sub_neg_eq_add]
      have hqinv : (QAnalogue.qInt ((4 : ℂ_[3]) ^ W) (3 ^ N))⁻¹ =
          (1 - (4 : ℂ_[3]) ^ W) / (1 - ((4 : ℂ_[3]) ^ W) ^ (3 ^ N)) := by
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff h1sub, mul_comm]
        exact QAnalogue.one_sub_mul_qInt _ _
      simp_rw [fun y : ℕ ↦ (by simp [permExpGenIntegrand_apply] :
        permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 ![0] 0 hx 0 ht
          (y : ℤ_[3]) = 1)]
      rw [hsum_neg, hqinv]
    have hnorm_num : ‖(1 : ℂ_[3]) - (4 : ℂ_[3]) ^ W‖ = (3 : ℝ)⁻¹ ^ 2 := by
      rw [Padic.norm_one_sub_pow_eq hq W, hW_eq, show ((3 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) by norm_num,
        norm_three_cx, norm_one_sub_four_cx_eq]; ring
    have hnorm_den : ‖(1 : ℂ_[3]) - ((4 : ℂ_[3]) ^ W) ^ (3 ^ N)‖ = (3 : ℝ)⁻¹ ^ (N + 2) := by
      rw [← pow_mul, Padic.norm_one_sub_pow_eq hq (W * 3 ^ N), hW_eq,
        show ((3 * 3 ^ N : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) ^ (N + 1) by push_cast; ring,
        norm_pow, norm_three_cx, norm_one_sub_four_cx_eq]; ring
    rw [hval, norm_mul, norm_div, norm_div, hnorm_num, hnorm_den,
      norm_one_add_pow_eq_one_cx W (3 ^ N) hW1,
      show ‖(1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W‖ = 1 by
        simpa only [pow_one] using norm_one_add_pow_eq_one_cx W 1 hW1,
      div_one, mul_one, div_eq_iff (pow_ne_zero _ (by norm_num)),
      show (3 : ℝ)⁻¹ ^ (N + 2) = (3 : ℝ)⁻¹ ^ N * (3 : ℝ)⁻¹ ^ 2 by rw [pow_add],
      show (3 : ℝ) ^ N * ((3 : ℝ)⁻¹ ^ N * (3 : ℝ)⁻¹ ^ 2) =
        ((3 : ℝ) * (3 : ℝ)⁻¹) ^ N * (3 : ℝ)⁻¹ ^ 2 by rw [← mul_assoc, ← mul_pow]]
    norm_num
  rw [hsum_norm, Real.dist_eq] at hN
  have hge3 : (3 : ℝ) ≤ (3 : ℝ) ^ N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ N)
  linarith [(abs_lt.mp hN).2]

private lemma norm_qBracket_three_add_cx (a b : ℕ) (y : ℤ_[3]) :
    ‖Padic.qBracket (4 : ℂ_[3]) ((a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) +
      (b : ℂ_[3]))‖ ≤ 1 := by
  have harg : ‖(a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (b : ℂ_[3])‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] b))
    rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one y)).trans
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] a)
  rw [Padic.norm_qBracket_eq norm_one_sub_four_cx
    ((mul_le_of_le_one_left (norm_nonneg _) harg).trans_lt norm_one_sub_four_cx)]
  exact harg


private lemma continuous_qBracket_three_add_cx (a b : ℕ) :
    Continuous (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
      ((a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (b : ℂ_[3]))) := by
  rw [show (fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
        ((a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (b : ℂ_[3]))) =
      fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
        ((b : ℂ_[3]) + (a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) by
      ext y; rw [add_comm]]
  exact (Padic.contDiffOne_qBracket_affine (p := 3) norm_one_sub_four_cx
    ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[3] b)).trans_lt norm_one_sub_four_cx)
    (IsUltrametricDist.norm_natCast_le_one ℂ_[3] a)).continuous


private lemma continuous_exp_qBracket_three_add_cx (a b : ℕ) :
    Continuous (fun y : ℤ_[3] ↦ Padic.exp (Padic.qBracket (4 : ℂ_[3])
      ((a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (b : ℂ_[3])) * (3 : ℂ_[3]))) := by
  have hr3 : (3 : ℝ)⁻¹ / Padic.expRadius 3 < 1 :=
    (div_lt_one Padic.expRadius_pos).mpr (Padic.inv_lt_expRadius (p := 3) (by decide))
  simp_rw [Padic.exp_def]
  refine continuous_tsum
    (fun m ↦ continuous_const.mul
      (((continuous_qBracket_three_add_cx a b).mul continuous_const).pow m))
    (summable_geometric_of_lt_one (div_nonneg (by norm_num) Padic.expRadius_pos.le) hr3)
    fun m y ↦ ?_
  have hfac := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := 3) (K := ℂ_[3]) m
  have hbm : ‖Padic.qBracket (4 : ℂ_[3])
      ((a : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (b : ℂ_[3])) * (3 : ℂ_[3])‖ ≤
      (3 : ℝ)⁻¹ := by
    rw [norm_mul, norm_three_cx]
    exact mul_le_of_le_one_left (by positivity) (norm_qBracket_three_add_cx a b y)
  rw [norm_mul, norm_pow]
  calc ‖((m.factorial : ℂ_[3])⁻¹)‖ * ‖Padic.qBracket (4 : ℂ_[3]) _ * (3 : ℂ_[3])‖ ^ m
      ≤ ‖((m.factorial : ℂ_[3])⁻¹)‖ * (3 : ℝ)⁻¹ ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbm m) (norm_nonneg _)
    _ = (‖((m.factorial : ℂ_[3])⁻¹)‖ * Padic.expRadius 3 ^ m) *
          ((3 : ℝ)⁻¹ / Padic.expRadius 3) ^ m := by
        rw [div_pow]; field_simp [(Padic.expRadius_pos (p := 3)).ne']
    _ ≤ ((3 : ℝ)⁻¹ / Padic.expRadius 3) ^ m :=
        mul_le_of_le_one_left (pow_nonneg (div_nonneg (by positivity) Padic.expRadius_pos.le) m)
          hfac


private lemma eq8_upper_limit_rhs_tendsto :
    let w : Fin 2 → ℕ := ![3, 5]
    let W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
    let k : Fin 2 → ℕ := ![1, 0]
    let gR : C(ℤ_[3], ℂ_[3]) := ⟨fun y : ℤ_[3] ↦ Padic.exp (Padic.qBracket (4 : ℂ_[3])
        ((3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (25 : ℂ_[3])) * (3 : ℂ_[3])),
      continuous_exp_qBracket_three_add_cx 3 25⟩
    Tendsto (fun N : ℕ ↦
        (1 / 2 : ℂ_[3]) * QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2 *
          ∑ m ∈ Finset.range (w (permLastIdx (by decide : 1 ≤ 2) 1)),
            ∑ y ∈ Finset.range (3 ^ N),
              Padic.exp (Padic.qBracket (4 : ℂ_[3])
                  (((W : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (((m + 5 * y : ℕ) : ℤ_[3]) : ℚ_[3])) +
                    ((fullWeightProd w : ℂ_[3]) * 0) +
                    ((w (permLastIdx (by decide : 1 ≤ 2) 1) *
                      fullWeightSum w k : ℕ) : ℂ_[3])) * (3 : ℂ_[3])) *
                (-1 : ℂ_[3]) ^ (m + y) * (4 : ℂ_[3]) ^ (W * (m + 5 * y)))
      atTop
      (𝓝 (fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W)
        (norm_four_pow_sub_one_lt_one_cx W) gR)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set w : Fin 2 → ℕ := ![3, 5]
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
  set k : Fin 2 → ℕ := ![1, 0]
  set gR : C(ℤ_[3], ℂ_[3]) := ⟨fun y : ℤ_[3] ↦ Padic.exp (Padic.qBracket (4 : ℂ_[3])
      ((3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (25 : ℂ_[3])) * (3 : ℂ_[3])),
    continuous_exp_qBracket_three_add_cx 3 25⟩
  have hW : W = 3 := by
    rw [show W = prefixWeightProd (by decide : 1 ≤ 2) w 1 from rfl,
      prefixWeightProd_def, Fin.prod_univ_one]; rfl
  have hd : w (permLastIdx (by decide : 1 ≤ 2) 1) = 5 := by
    rw [permLastIdx_def]; rfl
  have hfullS : fullWeightSum w k = 5 := by
    rw [fullWeightSum_def, Fin.sum_univ_two, fullHatProd_def,
      fullHatProd_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide]
    simp [k, w]
  have hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := norm_four_pow_sub_one_lt_one_cx W
  have hodd5 : Odd 5 := by decide
  have hlimR :=
    (tendsto_unnormalized_fermionicQSum_mul_odd (p := 3) (by decide) hW1 hodd5 gR).const_mul
      ((1 / 2 : ℂ_[3]) * QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2)
  have h2ne : (2 : ℂ_[3]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_cx]; exact one_ne_zero)
  have h1qW : (1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W ≠ 0 := by
    simpa only [pow_one] using one_add_pow_ne_zero_cx W 1 hW1
  have hcoeff : ((1 / 2 : ℂ_[3]) * QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2) *
      (2 / (1 + (4 : ℂ_[3]) ^ W)) = 1 := by
    rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    field_simp [h2ne, h1qW]
  rw [smul_eq_mul, ← mul_assoc, hcoeff, one_mul] at hlimR
  refine hlimR.congr fun N ↦ ?_
  congr 1; rw [hd, sum_range_mul_split_cx _ 5 (3 ^ N)]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, neg_eq_neg_one_mul ((4 : ℂ_[3]) ^ W), mul_pow, pow_add,
    pow_mul (-1 : ℂ_[3]) 5 y, hodd5.neg_one_pow, ← pow_add, ← pow_mul]
  have hbr : ((W : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (((m + 5 * y : ℕ) : ℤ_[3]) : ℚ_[3])) +
      ((fullWeightProd w : ℂ_[3]) * 0) +
      ((5 * fullWeightSum w k : ℕ) : ℂ_[3]) =
      (3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (((m + 5 * y : ℕ) : ℤ_[3]) : ℚ_[3]) +
        (25 : ℂ_[3]) := by
    rw [show (W : ℂ_[3]) = (3 : ℂ_[3]) by rw [hW]; norm_num, mul_zero, add_zero, hfullS]
    norm_num
  rw [hbr]; dsimp only [gR, ContinuousMap.coe_mk]; ring

/-- Counterexample to the double-sum line of Equation (2.1) (`main.tex` lines 177–180), where
the exponent sum runs up to $n$ instead of $n - 1$: at $n = 2$, $w = (3, 5)$, $\sigma = 1$,
extended tuple $k = (1, 0)$ (restricting to $k_{\mathrm{init}} = (1)$), $x = 0$, $t = 3$, and
$q = 4 \in \mathbb{C}_3$, the literal double sum converges to a value differing from the LHS
integral by ultrametric norm $3^{-1}$. -/
theorem eq8_upper_limit_counterexample :
    ∃ (hq : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3)
      (hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3)
      (ht : max 1 ‖(0 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < Padic.expRadius 3),
      let w : Fin 2 → ℕ := ![3, 5]
      let W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
      let k : Fin 2 → ℕ := ![1, 0]
      let k₀ : Fin (2 - 1) → ℕ := fun j ↦ k ⟨j.1, by omega⟩
      ¬ Tendsto (fun N : ℕ ↦
          (1 / 2 : ℂ_[3]) * QAnalogue.qInt ((4 : ℂ_[3]) ^ W) 2 *
            ∑ m ∈ Finset.range (w (permLastIdx (by decide : 1 ≤ 2) 1)),
              ∑ y ∈ Finset.range (3 ^ N),
                Padic.exp (Padic.qBracket (4 : ℂ_[3])
                    (((W : ℂ_[3]) *
                        algebraMap ℚ_[3] ℂ_[3] (((m + 5 * y : ℕ) : ℤ_[3]) : ℚ_[3])) +
                      ((fullWeightProd w : ℂ_[3]) * 0) +
                      ((w (permLastIdx (by decide : 1 ≤ 2) 1) *
                        fullWeightSum w k : ℕ) : ℂ_[3])) * (3 : ℂ_[3])) *
                  (-1 : ℂ_[3]) ^ (m + y) * (4 : ℂ_[3]) ^ (W * (m + 5 * y)))
        atTop
        (𝓝 (fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W)
          (by
            rw [norm_sub_rev]
            exact (Padic.norm_one_sub_pow_lt_expRadius hq W).trans Padic.expRadius_lt_one)
          (permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 k₀ 0 hx
            (3 : ℂ_[3]) ht))) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 := norm_one_sub_four_cx
  have hx : ‖(0 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 :=
    norm_zero_mul_one_sub_four_cx
  have ht : max 1 ‖(0 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < Padic.expRadius 3 := by
    rw [norm_zero, max_eq_left zero_le_one, one_mul, norm_three_cx]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  refine ⟨hq, hx, ht, ?_⟩; dsimp only
  set w : Fin 2 → ℕ := ![3, 5]
  set W : ℕ := prefixWeightProd (by decide : 1 ≤ 2) w 1
  set d : ℕ := w (permLastIdx (by decide : 1 ≤ 2) 1)
  set k : Fin 2 → ℕ := ![1, 0]
  set k₀ : Fin (2 - 1) → ℕ := fun j ↦ k ⟨j.1, by omega⟩
  have hW : W = 3 := by
    rw [show W = prefixWeightProd (by decide : 1 ≤ 2) w 1 from rfl,
      prefixWeightProd_def, Fin.prod_univ_one]; rfl
  have hd : d = 5 := by
    rw [show d = w (permLastIdx (by decide : 1 ≤ 2) 1) from rfl,
      permLastIdx_def]; rfl
  have hS0 : prefixWeightSum (by decide : 1 ≤ 2) w 1 k₀ = 1 := by
    rw [prefixWeightSum_def, Fin.sum_univ_one, prefixHatProd_def]; simp [k₀, k]
  have hW1 : ‖(4 : ℂ_[3]) ^ W - 1‖ < 1 := norm_four_pow_sub_one_lt_one_cx W
  let gR : C(ℤ_[3], ℂ_[3]) := ⟨fun y : ℤ_[3] ↦ Padic.exp (Padic.qBracket (4 : ℂ_[3])
      ((3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (25 : ℂ_[3])) * (3 : ℂ_[3])),
    continuous_exp_qBracket_three_add_cx 3 25⟩
  have hcongrR := eq8_upper_limit_rhs_tendsto
  intro hlimL
  have heq : fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 gR =
      fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1
        (permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 k₀ 0 hx (3 : ℂ_[3]) ht) :=
    tendsto_nhds_unique hcongrR hlimL
  let gL : C(ℤ_[3], ℂ_[3]) :=
    permExpGenIntegrand 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 k₀ 0 hx (3 : ℂ_[3]) ht
  let BL : C(ℤ_[3], ℂ_[3]) := permBracketMap 3 (4 : ℂ_[3]) hq (by decide : 1 ≤ 2) w 1 k₀ 0 hx
  let BR : C(ℤ_[3], ℂ_[3]) := ⟨fun y : ℤ_[3] ↦ Padic.qBracket (4 : ℂ_[3])
      ((3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (25 : ℂ_[3])),
    continuous_qBracket_three_add_cx 3 25⟩
  have hBL_norm : ∀ y : ℤ_[3], ‖BL y * (3 : ℂ_[3])‖ ≤ (3 : ℝ)⁻¹ := fun y ↦ by
    rw [norm_mul, norm_three_cx]
    exact mul_le_of_le_one_left (by positivity) ((BL.norm_coe_le_norm y).trans (by
      simpa only [norm_zero, max_eq_left zero_le_one] using
        norm_permBracketMap_le hq (by decide : 1 ≤ 2) w 1 k₀ hx))
  have hBR_norm : ∀ y : ℤ_[3], ‖BR y * (3 : ℂ_[3])‖ ≤ (3 : ℝ)⁻¹ := fun y ↦ by
    rw [norm_mul, norm_three_cx]
    exact mul_le_of_le_one_left (by positivity) (norm_qBracket_three_add_cx 3 25 y)
  let rem : C(ℤ_[3], ℂ_[3]) := (gR - gL) - (3 : ℂ_[3]) • (BR - BL)
  have hrem_norm : ‖rem‖ ≤ (3 : ℝ)⁻¹ ^ 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
    have hre : rem y = (Padic.exp (BR y * (3 : ℂ_[3])) - 1 - BR y * (3 : ℂ_[3])) -
        (Padic.exp (BL y * (3 : ℂ_[3])) - 1 - BL y * (3 : ℂ_[3])) := by
      simp only [rem, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, gR, gL, BR,
        BL, ContinuousMap.coe_mk, permExpGenIntegrand_apply, permBracketMap_apply]; ring
    rw [hre, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (norm_exp_sub_one_sub_self_le_sq_cx (hBR_norm y))
      (by rw [norm_neg]; exact norm_exp_sub_one_sub_self_le_sq_cx (hBL_norm y)))
  have hrem_int_norm : ‖fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 rem‖ ≤
      (3 : ℝ)⁻¹ ^ 2 :=
    (norm_fermionicQIntegral_le (p := 3) (by decide) hW1 rem).trans hrem_norm
  have hlin_int : fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 (BR - BL) =
      (4 : ℂ_[3]) ^ 5 * QAnalogue.qInt (4 : ℂ_[3]) 20 *
        fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1
          (padicQPow 3 ((4 : ℂ_[3]) ^ 3) (norm_four_pow_sub_one_lt_one_cx 3)) := by
    have hdiff_pt : BR - BL = ((4 : ℂ_[3]) ^ 5 * QAnalogue.qInt (4 : ℂ_[3]) 20) •
        padicQPow 3 ((4 : ℂ_[3]) ^ 3) (norm_four_pow_sub_one_lt_one_cx 3) := by
      ext y
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, BR, BL,
        ContinuousMap.coe_mk, permBracketMap_apply]
      have hargL : permLinearArg (by decide : 1 ≤ 2) w 1 k₀ 0 y =
          (3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (5 : ℂ_[3]) := by
        rw [permLinearArg_def, Nat.cast_mul, hS0, mul_zero, add_zero,
          show (W : ℂ_[3]) = (3 : ℂ_[3]) by rw [hW]; norm_num,
          show (d : ℂ_[3]) = (5 : ℂ_[3]) by rw [hd]; norm_num]; ring
      have hy3 : ‖(3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])‖ ≤ 1 := by
        rw [norm_mul, norm_algebraMap', PadicInt.norm_coe]
        exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one y)).trans
          (IsUltrametricDist.norm_natCast_le_one ℂ_[3] 3)
      have hy_arg : ‖(3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (5 : ℂ_[3])‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy3
          (IsUltrametricDist.norm_natCast_le_one ℂ_[3] 5))
      have hq3_eq : Padic.qPow (4 : ℂ_[3]) ((3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) =
          padicQPow 3 ((4 : ℂ_[3]) ^ 3) (norm_four_pow_sub_one_lt_one_cx 3) y := by
        have hmul : Padic.qPow (4 : ℂ_[3]) (((3 : ℕ) : ℂ_[3]) *
              algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) =
            Padic.qPow ((4 : ℂ_[3]) ^ 3) (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) :=
          (Padic.qPow_pow_left hq 3 (algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]))).symm
        rw [show ((3 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) by norm_num] at hmul; rw [hmul]
        exact Padic.qPow_eq_padicQPow (Padic.norm_one_sub_pow_lt_expRadius hq 3) y
      have h25 : (3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (25 : ℂ_[3]) =
          ((3 : ℂ_[3]) * algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]) + (5 : ℂ_[3])) +
            ((20 : ℕ) : ℂ_[3]) := by norm_num; ring
      rw [hargL, h25,
        Padic.qBracket_add hq ((mul_le_of_le_one_left (norm_nonneg _) hy_arg).trans_lt hq)
          ((mul_le_of_le_one_left (norm_nonneg _)
            (IsUltrametricDist.norm_natCast_le_one ℂ_[3] 20)).trans_lt hq),
        add_sub_cancel_left, Padic.qBracket_natCast hq 20,
        show (5 : ℂ_[3]) = ((5 : ℕ) : ℂ_[3]) by norm_num,
        Padic.qPow_add hq ((mul_le_of_le_one_left (norm_nonneg _) hy3).trans_lt hq)
          ((mul_le_of_le_one_left (norm_nonneg _)
            (IsUltrametricDist.norm_natCast_le_one ℂ_[3] 5)).trans_lt hq),
        Padic.qPow_natCast hq 5, hq3_eq]
      ring
    rw [hdiff_pt, map_smul, smul_eq_mul]
  have hpow_int : fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1
      (padicQPow 3 ((4 : ℂ_[3]) ^ 3) (norm_four_pow_sub_one_lt_one_cx 3)) =
      (1 + (4 : ℂ_[3]) ^ W) / (1 + (4 : ℂ_[3]) ^ W * (4 : ℂ_[3]) ^ 3) := by
    simpa using fermionicQIntegral_padicQPow (p := 3) (by decide) hW1
      (norm_four_pow_sub_one_lt_one_cx 3)
  have hlin_norm : ‖(3 : ℂ_[3]) *
      fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 (BR - BL)‖ = (3 : ℝ)⁻¹ := by
    have hqpow_norm : ‖(4 : ℂ_[3]) ^ 5‖ = 1 := by
      rw [norm_pow, norm_eq_one_of_norm_sub_one_lt_one norm_four_sub_one_lt_one_cx, one_pow]
    have h20_norm : ‖QAnalogue.qInt (4 : ℂ_[3]) 20‖ = 1 := by
      rw [norm_qInt_four_eq_cx 20, norm_natCast_three_eq_one_cx (by decide)]
    have hnum_norm : ‖(1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W‖ = 1 := by
      simpa only [pow_one] using norm_one_add_pow_eq_one_cx W 1 hW1
    have hden_norm : ‖(1 : ℂ_[3]) + (4 : ℂ_[3]) ^ W * (4 : ℂ_[3]) ^ 3‖ = 1 := by
      rw [show (4 : ℂ_[3]) ^ W * (4 : ℂ_[3]) ^ 3 = ((4 : ℂ_[3]) ^ W) ^ 2 by rw [hW]; ring]
      exact norm_one_add_pow_eq_one_cx W 2 hW1
    rw [hlin_int, hpow_int, norm_mul, norm_mul, norm_mul, norm_div, norm_three_cx,
      hqpow_norm, h20_norm, hnum_norm, hden_norm, div_one, mul_one, mul_one, mul_one]
  have hzero : fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 rem +
      (3 : ℂ_[3]) * fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 (BR - BL) = 0 := by
    change fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1
        ((gR - gL) - (3 : ℂ_[3]) • (BR - BL)) +
      (3 : ℂ_[3]) * fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 (BR - BL) = 0
    rw [map_sub, map_smul, smul_eq_mul, map_sub, heq, sub_self, zero_sub, neg_add_cancel]
  have hcontra : (3 : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ ^ 2 := by
    calc (3 : ℝ)⁻¹ =
          ‖(3 : ℂ_[3]) * fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 (BR - BL)‖ :=
          hlin_norm.symm
      _ = ‖fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ W) hW1 rem‖ := by
          rw [eq_neg_of_add_eq_zero_right hzero, norm_neg]
      _ ≤ (3 : ℝ)⁻¹ ^ 2 := hrem_int_norm
  norm_num at hcontra

end Papers.arxiv_1504_05801
