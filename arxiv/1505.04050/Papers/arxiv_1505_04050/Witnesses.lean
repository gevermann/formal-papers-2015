module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaé Ulrich Gaba, "$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces",
arXiv:1505.04050v1 (2015-05-15), https://arxiv.org/abs/1505.04050, Sohag J. Math. 2(2), 51-55.
Original paper copyright (c) 2015 Yaé Ulrich Gaba, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1505_04050.FixedPoint

import Mathlib.Tactic

/-!
# Intended-Domain Witnesses and Separation Examples (`arXiv:1505.04050v1`)

This module formalizes Remark 1.2 item 3 and concrete intended-domain joint non-vacuity witnesses
for every fixed point theorem in Section 2 of Yaé Ulrich Gaba, *$(C_\alpha, C_\beta)$-admissible
functions in quasi-pseudometric type spaces* (`arXiv:1505.04050v1`, 2015-05-15; Sohag J. Math.
2(2), 51–55):

1. **Axiom `(D3)` characterization (Remark 1.2, item 3)**: replacing reflexivity $D(x, x) = 0$ by
   $D(x, y) = 0 \iff x = y$ yields a $T_0$-quasi-pseudometric type directly.
2. **Infinite strictly asymmetric $K = 2$ carrier on $\mathbb{R}$ (`asymTwoScaleDist`)**:
   scaling `Metric.asymmetricLinearWeakMetric` by $2$ above threshold $1$ produces an infinite,
   strictly asymmetric $K = 2$ $T_0$-quasi-pseudometric type failing $K = 1$, which is
   $\tau_D$-Hausdorff, $\tau_{D^{-1}}$-Hausdorff, left $K$-complete, right $K$-complete (conjugate
   sense), and bicomplete.
3. **Joint non-vacuity witnesses for all Section 2 fixed point theorems**:
   - A continuous self-map `witnessContMap` that fails global contractivity, paired with both
     non-constant asymmetric weights (`witnessAsymAlpha`, `witnessAsymBeta`) and symmetric weights
     (`witnessSymAlpha`, `witnessSymBeta`), jointly satisfying and directly invoking Theorem 2.6,
     Corollary 2.8, Corollary 2.9, and Remark 2.11.
   - A discontinuous non-contractive self-map `witnessDiscontMap`, jointly satisfying and directly
     invoking Theorem 2.12, Corollary 2.14, Corollary 2.15, Corollary 2.16, and both alignments
     of Theorem 2.17.
   - A non-constant self-map `witnessGabaMap` on the finite three-point $K = 2$ space
     `GabaThreePoint` (`gabaExDist`, Example 1.3), jointly satisfying and directly invoking
     Theorem 2.6.

## Main declarations

- `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_of_d3`: direct $T_0$-quasi-pseudometric type
  from property `(D3)`.
- `Papers.arxiv_1505_04050.asymTwoScaleDist`, `Papers.arxiv_1505_04050.asymTwoScaleDist_def`,
  `Papers.arxiv_1505_04050.asymTwoScaleDist_apply`,
  `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_two_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.not_isQuasiPseudometricType_one_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.not_symm_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_dual_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.isWeakComplete_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.isRightKCompleteInv_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.isBicomplete_asymTwoScaleDist`: infinite, strictly asymmetric $K = 2$
  carrier on $\mathbb{R}$ failing $K = 1$.
- `Papers.arxiv_1505_04050.witnessContMap`,
  `Papers.arxiv_1505_04050.not_global_contraction_witnessContMap`,
  `Papers.arxiv_1505_04050.witnessAsymAlpha`, `Papers.arxiv_1505_04050.witnessAsymBeta`,
  `Papers.arxiv_1505_04050.witnessSymAlpha`, `Papers.arxiv_1505_04050.witnessSymBeta`,
  `Papers.arxiv_1505_04050.asymTwoScaleDist_div_six_le`,
  `Papers.arxiv_1505_04050.witness_thm2_6_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_cor2_8_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_cor2_9_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_rem2_11_asymTwoScaleDist`: continuous non-contractive
  witnesses.
- `Papers.arxiv_1505_04050.witnessDiscontMap`,
  `Papers.arxiv_1505_04050.not_isDSequentiallyContinuous_witnessDiscontMap`,
  `Papers.arxiv_1505_04050.witness_thm2_12_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_cor2_14_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_cor2_15_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_cor2_16_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_thm2_17_left_asymTwoScaleDist`,
  `Papers.arxiv_1505_04050.witness_thm2_17_right_asymTwoScaleDist`: discontinuous witnesses.
- `Papers.arxiv_1505_04050.witnessGabaMap`, `Papers.arxiv_1505_04050.witnessGabaAlpha`,
  `Papers.arxiv_1505_04050.witness_gabaThreePoint_thm2_6`: finite three-point witness on
  `GabaThreePoint`.

## Source correspondence

- `main.tex` (compiled Section 2 numbering includes `Proof.` environments sharing the `dfn`
  counter after Theorem 2.6):
  - **Remark 1.2, item 3** (lines 67–71): `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_of_d3`.
  - **Example 1.3** (lines 77–84) and **Theorem 2.6** (lines 217–231):
    `Papers.arxiv_1505_04050.witness_gabaThreePoint_thm2_6`.
  - **Theorem 2.6** (lines 217–231):
    `Papers.arxiv_1505_04050.witness_thm2_6_asymTwoScaleDist`.
  - **Corollary 2.8** (lines 256–270):
    `Papers.arxiv_1505_04050.witness_cor2_8_asymTwoScaleDist`.
  - **Corollary 2.9** (lines 276–290):
    `Papers.arxiv_1505_04050.witness_cor2_9_asymTwoScaleDist`.
  - **Remark 2.11** (lines 297–299):
    `Papers.arxiv_1505_04050.witness_rem2_11_asymTwoScaleDist`.
  - **Theorem 2.12** (lines 310–324):
    `Papers.arxiv_1505_04050.witness_thm2_12_asymTwoScaleDist`.
  - **Corollary 2.14** (lines 342–356):
    `Papers.arxiv_1505_04050.witness_cor2_14_asymTwoScaleDist`.
  - **Corollary 2.15** (lines 359–373):
    `Papers.arxiv_1505_04050.witness_cor2_15_asymTwoScaleDist`.
  - **Corollary 2.16** (lines 377–390):
    `Papers.arxiv_1505_04050.witness_cor2_16_asymTwoScaleDist`.
  - **Theorem 2.17** (lines 403–417):
    `Papers.arxiv_1505_04050.witness_thm2_17_left_asymTwoScaleDist`,
    `Papers.arxiv_1505_04050.witness_thm2_17_right_asymTwoScaleDist`.
-/

public section

namespace Papers.arxiv_1505_04050

open PaperLib
open QuasiUniformity

/-! ### Direct $T_0$-Quasi-Pseudometric Type from Property `(D3)` -/

section PropertyD3

/-- Replacing reflexivity $D(x, x) = 0$ by the stronger separation axiom $D(x, y) = 0 \iff x = y$
in the quasi-pseudometric type axioms yields a $T_0$-quasi-pseudometric type directly. -/
theorem isT0QuasiPseudometricType_of_d3 {X : Type*} {K : ℝ} {D : X → X → ℝ}
    (hK : 0 < K) (hnn : ∀ x y : X, 0 ≤ D x y)
    (hd3 : ∀ x y : X, D x y = 0 ↔ x = y)
    (hchain : ∀ x y : X, ∀ zs : List X, D x y ≤ K * chainSum D x zs y) :
    IsT0QuasiPseudometricType K D :=
  IsT0QuasiPseudometricType.of_eq_zero_iff
    (isQuasiPseudometricType_iff.mpr
      ⟨hK, isPremetric_iff.mpr ⟨hnn, fun x ↦ (hd3 x x).mpr rfl⟩, hchain⟩)
    hd3

end PropertyD3

/-! ### Infinite Strictly Asymmetric $K = 2$ Carrier on $\mathbb{R}$ -/

section AsymTwoScaleDist

/-- Two-scale asymmetric distance on $\mathbb{R}$ obtained from
`Metric.asymmetricLinearWeakMetric` by keeping values $\le 1$ unchanged and doubling values $> 1$,
giving a strictly asymmetric $K = 2$ $T_0$-quasi-pseudometric type failing $K = 1$. -/
@[expose] noncomputable def asymTwoScaleDist (x y : ℝ) : ℝ :=
  if Metric.asymmetricLinearWeakMetric x y ≤ 1 then
    Metric.asymmetricLinearWeakMetric x y
  else
    2 * Metric.asymmetricLinearWeakMetric x y

/-- Definitional unfolding of `Papers.arxiv_1505_04050.asymTwoScaleDist`. -/
lemma asymTwoScaleDist_def (x y : ℝ) :
    asymTwoScaleDist x y =
      if Metric.asymmetricLinearWeakMetric x y ≤ 1 then
        Metric.asymmetricLinearWeakMetric x y
      else
        2 * Metric.asymmetricLinearWeakMetric x y := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.asymTwoScaleDist`. -/
@[simp, grind =]
lemma asymTwoScaleDist_apply (x y : ℝ) :
    asymTwoScaleDist x y =
      if Metric.asymmetricLinearWeakMetric x y ≤ 1 then
        Metric.asymmetricLinearWeakMetric x y
      else
        2 * Metric.asymmetricLinearWeakMetric x y := rfl

private lemma asymLinear_nonneg (x y : ℝ) : 0 ≤ Metric.asymmetricLinearWeakMetric x y :=
  Metric.isWeakMetric_asymmetricLinearWeakMetric.nonneg x y

private lemma asymLinear_le_asymTwoScaleDist (x y : ℝ) :
    Metric.asymmetricLinearWeakMetric x y ≤ asymTwoScaleDist x y := by
  rw [asymTwoScaleDist_apply]
  split_ifs
  · exact le_rfl
  · linarith [asymLinear_nonneg x y]

private lemma asymTwoScaleDist_le_two_mul_asymLinear (x y : ℝ) :
    asymTwoScaleDist x y ≤ 2 * Metric.asymmetricLinearWeakMetric x y := by
  rw [asymTwoScaleDist_apply]
  split_ifs
  · linarith [asymLinear_nonneg x y]
  · exact le_rfl

private lemma asymTwoScaleDist_nonneg (x y : ℝ) : 0 ≤ asymTwoScaleDist x y :=
  (asymLinear_nonneg x y).trans (asymLinear_le_asymTwoScaleDist x y)

private lemma asymTwoScaleDist_eq_zero_iff (x y : ℝ) :
    asymTwoScaleDist x y = 0 ↔ x = y := by
  constructor
  · intro h0
    have hle : Metric.asymmetricLinearWeakMetric x y ≤ 0 :=
      (asymLinear_le_asymTwoScaleDist x y).trans_eq h0
    exact Metric.isWeakMetric_asymmetricLinearWeakMetric.eq_of_eq_zero
      (le_antisymm hle (asymLinear_nonneg x y))
  · rintro rfl
    have h0 : Metric.asymmetricLinearWeakMetric x x = 0 :=
      Metric.isWeakMetric_asymmetricLinearWeakMetric.self x
    rw [asymTwoScaleDist_apply, h0]
    split_ifs <;> norm_num

private lemma asymTwoScaleDist_dual_le_four_mul (x y : ℝ) :
    asymTwoScaleDist y x ≤ 4 * asymTwoScaleDist x y := by
  have h1 : asymTwoScaleDist y x ≤ 2 * Metric.asymmetricLinearWeakMetric y x :=
    asymTwoScaleDist_le_two_mul_asymLinear y x
  have h2 : Metric.asymmetricLinearWeakMetric y x ≤ 2 * Metric.asymmetricLinearWeakMetric x y := by
    simp only [Metric.asymmetricLinearWeakMetric_apply]
    have ha : 0 ≤ max (y - x) 0 := le_max_right _ _
    have hb : 0 ≤ max (x - y) 0 := le_max_right _ _
    linarith
  have h3 : Metric.asymmetricLinearWeakMetric x y ≤ asymTwoScaleDist x y :=
    asymLinear_le_asymTwoScaleDist x y
  linarith

private lemma dist_le_asymTwoScaleDist (x y : ℝ) : dist x y ≤ asymTwoScaleDist x y := by
  have hdist : dist x y ≤ Metric.asymmetricLinearWeakMetric x y := by
    rw [Real.dist_eq, Metric.asymmetricLinearWeakMetric_apply]
    have ha : 0 ≤ max (y - x) 0 := le_max_right _ _
    have hb : 0 ≤ max (x - y) 0 := le_max_right _ _
    rw [abs_le]
    constructor
    · linarith [le_max_left (y - x) (0 : ℝ)]
    · linarith [le_max_left (x - y) (0 : ℝ)]
  exact hdist.trans (asymLinear_le_asymTwoScaleDist x y)

private lemma asymTwoScaleDist_le_four_mul_dist (x y : ℝ) :
    asymTwoScaleDist x y ≤ 4 * dist x y := by
  have h1 : asymTwoScaleDist x y ≤ 2 * Metric.asymmetricLinearWeakMetric x y :=
    asymTwoScaleDist_le_two_mul_asymLinear x y
  have h2 : Metric.asymmetricLinearWeakMetric x y ≤ 2 * dist x y := by
    rw [Real.dist_eq, Metric.asymmetricLinearWeakMetric_apply]
    have hsum : max (y - x) 0 + max (x - y) 0 = |x - y| := by
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy), max_eq_left (sub_nonneg.mpr hxy),
          max_eq_right (sub_nonpos.mpr hxy)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_right (sub_nonpos.mpr hyx),
          max_eq_left (sub_nonneg.mpr hyx)]
        ring
    linarith [le_max_right (y - x) (0 : ℝ)]
  linarith

/-- `Papers.arxiv_1505_04050.asymTwoScaleDist` is a $T_0$-quasi-pseudometric type on $\mathbb{R}$
with constant $K = 2$. -/
theorem isT0QuasiPseudometricType_two_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist := by
  refine isT0QuasiPseudometricType_of_d3 (by norm_num) asymTwoScaleDist_nonneg
    asymTwoScaleDist_eq_zero_iff fun x y zs ↦ ?_
  have hupper := asymTwoScaleDist_le_two_mul_asymLinear x y
  have hchain : Metric.asymmetricLinearWeakMetric x y ≤
      chainSum Metric.asymmetricLinearWeakMetric x zs y := by
    simpa only [one_mul] using
      isT0QuasiPseudometricType_one_asymmetricLinearWeakMetric.chain_le x y zs
  have hsum := chainSum_le_of_le asymLinear_le_asymTwoScaleDist x zs y
  linarith

/-- `Papers.arxiv_1505_04050.asymTwoScaleDist` fails the $K = 1$ quasi-pseudometric type
inequality on the chain $0 \to 1 \to 2$. -/
theorem not_isQuasiPseudometricType_one_asymTwoScaleDist :
    ¬ IsQuasiPseudometricType 1 asymTwoScaleDist := by
  intro h
  have htri := h.triangle 0 2 1
  simp only [asymTwoScaleDist_apply, Metric.asymmetricLinearWeakMetric_apply] at htri
  norm_num at htri

/-- `Papers.arxiv_1505_04050.asymTwoScaleDist` is strictly asymmetric. -/
theorem not_symm_asymTwoScaleDist :
    ¬ ∀ x y : ℝ, asymTwoScaleDist x y = asymTwoScaleDist y x := by
  intro h
  have h01 := h 0 1
  simp only [asymTwoScaleDist_apply, Metric.asymmetricLinearWeakMetric_apply] at h01
  norm_num at h01

/-- The forward topology `Metric.weakMetricTopology asymTwoScaleDist` on $\mathbb{R}$ is
Hausdorff (`T2Space`). -/
theorem t2Space_weakMetricTopology_asymTwoScaleDist :
    @T2Space ℝ (Metric.weakMetricTopology asymTwoScaleDist) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have heq :=
    hD.weakMetricTopology_symmetrizeDist_eq_of_dual_le_mul asymTwoScaleDist_dual_le_four_mul
  have ht2 := hD.t2Space_weakMetricTopology_symmetrizeDist
  rwa [heq] at ht2

/-- The dual forward topology `Metric.weakMetricTopology (dualPremetric asymTwoScaleDist)` on
$\mathbb{R}$ is Hausdorff (`T2Space`). -/
theorem t2Space_weakMetricTopology_dual_asymTwoScaleDist :
    @T2Space ℝ (Metric.weakMetricTopology (dualPremetric asymTwoScaleDist)) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist.dualPremetric
  have heq := hD.weakMetricTopology_symmetrizeDist_eq_of_dual_le_mul fun x y ↦ by
    simpa only [dualPremetric_apply] using asymTwoScaleDist_dual_le_four_mul y x
  have ht2 := hD.t2Space_weakMetricTopology_symmetrizeDist
  rwa [heq] at ht2

/-- `Papers.arxiv_1505_04050.asymTwoScaleDist` is left $K$-complete (`Metric.IsWeakComplete`). -/
theorem isWeakComplete_asymTwoScaleDist : Metric.IsWeakComplete asymTwoScaleDist := by
  rw [Metric.isWeakComplete_iff]
  intro u hu
  have hu0 : Metric.IsWeakCauchy Metric.asymmetricLinearWeakMetric u :=
    hu.of_le_mul (C := 1) asymTwoScaleDist_nonneg fun x y ↦ by
      simpa only [one_mul] using asymLinear_le_asymTwoScaleDist x y
  obtain ⟨x, hx⟩ := (Metric.isWeakComplete_iff.mp
    Metric.isWeakComplete_asymmetricLinearWeakMetric) u hu0
  refine ⟨x, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ asymTwoScaleDist_nonneg x (u n))
    (fun n ↦ asymTwoScaleDist_le_two_mul_asymLinear x (u n))⟩
  simpa only [mul_zero] using hx.const_mul (2 : ℝ)

/-- `Papers.arxiv_1505_04050.asymTwoScaleDist` is bicomplete (`QuasiUniformity.IsBicomplete`). -/
theorem isBicomplete_asymTwoScaleDist : IsBicomplete asymTwoScaleDist :=
  (isT0QuasiPseudometricType_two_asymTwoScaleDist.isWeakComplete_iff_isBicomplete_of_dual_le_mul
    asymTwoScaleDist_dual_le_four_mul).mp isWeakComplete_asymTwoScaleDist

/-- `Papers.arxiv_1505_04050.asymTwoScaleDist` is right $K$-complete in the conjugate sense
(`Papers.arxiv_1505_04050.IsRightKCompleteInv`). -/
theorem isRightKCompleteInv_asymTwoScaleDist : IsRightKCompleteInv asymTwoScaleDist := by
  rw [isRightKCompleteInv_iff]
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist.dualPremetric
  have hiff := hD.isWeakComplete_iff_isBicomplete_of_dual_le_mul fun x y ↦ by
    simpa only [dualPremetric_apply] using asymTwoScaleDist_dual_le_four_mul y x
  exact hiff.mpr (isBicomplete_dualPremetric_iff.mpr isBicomplete_asymTwoScaleDist)

end AsymTwoScaleDist

/-! ### Convergence Bridges and Shared Admissibility Helpers -/

section WitnessHelpers

private lemma dConverges_asymTwoScaleDist_iff_tendsto {u : ℕ → ℝ} {x : ℝ} :
    DConverges asymTwoScaleDist u x ↔ Filter.Tendsto u Filter.atTop (nhds x) := by
  rw [dConverges_iff, tendsto_iff_dist_tendsto_zero (f := u) (a := x)]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ dist_nonneg) (fun n ↦ by rw [dist_comm]; exact dist_le_asymTwoScaleDist x (u n)),
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul (4 : ℝ))
      (fun n ↦ asymTwoScaleDist_nonneg x (u n))
      (fun n ↦ by rw [dist_comm]; exact asymTwoScaleDist_le_four_mul_dist x (u n))⟩

private lemma dConverges_dual_asymTwoScaleDist_iff_tendsto {u : ℕ → ℝ} {x : ℝ} :
    DConverges (dualPremetric asymTwoScaleDist) u x ↔
      Filter.Tendsto u Filter.atTop (nhds x) := by
  rw [dConverges_dualPremetric_iff, tendsto_iff_dist_tendsto_zero (f := u) (a := x)]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ dist_nonneg) (fun n ↦ dist_le_asymTwoScaleDist (u n) x),
    fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ asymTwoScaleDist_nonneg (u n) x)
      (fun n ↦ asymTwoScaleDist_le_four_mul_dist (u n) x)⟩
  simpa only [mul_zero] using h.const_mul (4 : ℝ)

private lemma dConverges_symm_asymTwoScaleDist_iff_tendsto {u : ℕ → ℝ} {x : ℝ} :
    DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x ↔
      Filter.Tendsto u Filter.atTop (nhds x) := by
  rw [isT0QuasiPseudometricType_two_asymTwoScaleDist.isPremetric.dConverges_symmetrizeDist_iff,
    dConverges_asymTwoScaleDist_iff_tendsto, dConverges_dual_asymTwoScaleDist_iff_tendsto,
    and_self]

private lemma nonneg_of_tendsto_from {u : ℕ → ℝ} {x : ℝ} (N : ℕ) (hN : ∀ n ≥ N, 0 ≤ u n)
    (hu : Filter.Tendsto u Filter.atTop (nhds x)) : 0 ≤ x :=
  isClosed_Ici.mem_of_tendsto hu (Filter.eventually_atTop.mpr ⟨N, hN⟩)

/-- Continuous piecewise-linear self-map on $\mathbb{R}$ that contracts by $1/6$ on $[0, \infty)$
and expands by $2$ on $(-\infty, 0)$, failing global contractivity. -/
@[expose] noncomputable def witnessContMap (x : ℝ) : ℝ :=
  if 0 ≤ x then x / 6 else 2 * x

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessContMap`. -/
lemma witnessContMap_def (x : ℝ) :
    witnessContMap x = if 0 ≤ x then x / 6 else 2 * x := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessContMap`. -/
@[simp, grind =]
lemma witnessContMap_apply (x : ℝ) :
    witnessContMap x = if 0 ≤ x then x / 6 else 2 * x := rfl

/-- Discontinuous self-map on $\mathbb{R}$ that contracts by $1/6$ on $[0, \infty)$ and shifts
by $-1$ on $(-\infty, 0)$, failing sequential continuity at $0$. -/
@[expose] noncomputable def witnessDiscontMap (x : ℝ) : ℝ :=
  if 0 ≤ x then x / 6 else x - 1

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessDiscontMap`. -/
lemma witnessDiscontMap_def (x : ℝ) :
    witnessDiscontMap x = if 0 ≤ x then x / 6 else x - 1 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessDiscontMap`. -/
@[simp, grind =]
lemma witnessDiscontMap_apply (x : ℝ) :
    witnessDiscontMap x = if 0 ≤ x then x / 6 else x - 1 := rfl

/-- Asymmetric upper weight function $\alpha$ taking values $2$ on $\{0 \le y \le x\}$, $1$ on
$\{0 \le x < y\}$, and $0$ off $[0, \infty)^2$. -/
@[expose] noncomputable def witnessAsymAlpha (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then (if y ≤ x then 2 else 1) else 0

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessAsymAlpha`. -/
lemma witnessAsymAlpha_def (x y : ℝ) :
    witnessAsymAlpha x y =
      if 0 ≤ x ∧ 0 ≤ y then (if y ≤ x then 2 else 1) else 0 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessAsymAlpha`. -/
@[simp, grind =]
lemma witnessAsymAlpha_apply (x y : ℝ) :
    witnessAsymAlpha x y =
      if 0 ≤ x ∧ 0 ≤ y then (if y ≤ x then 2 else 1) else 0 := rfl

/-- Asymmetric lower weight function $\beta$ taking values $1/3$ on $\{0 \le y \le x\}$, $1/4$ on
$\{0 \le x < y\}$, and $1$ off $[0, \infty)^2$. -/
@[expose] noncomputable def witnessAsymBeta (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then (if y ≤ x then 1 / 3 else 1 / 4) else 1

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessAsymBeta`. -/
lemma witnessAsymBeta_def (x y : ℝ) :
    witnessAsymBeta x y =
      if 0 ≤ x ∧ 0 ≤ y then (if y ≤ x then 1 / 3 else 1 / 4) else 1 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessAsymBeta`. -/
@[simp, grind =]
lemma witnessAsymBeta_apply (x y : ℝ) :
    witnessAsymBeta x y =
      if 0 ≤ x ∧ 0 ≤ y then (if y ≤ x then 1 / 3 else 1 / 4) else 1 := rfl

/-- Symmetric upper weight function $\alpha$ taking value $1$ on $[0, \infty)^2$ and $0$
elsewhere. -/
@[expose] noncomputable def witnessSymAlpha (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessSymAlpha`. -/
lemma witnessSymAlpha_def (x y : ℝ) :
    witnessSymAlpha x y = if 0 ≤ x ∧ 0 ≤ y then 1 else 0 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessSymAlpha`. -/
@[simp, grind =]
lemma witnessSymAlpha_apply (x y : ℝ) :
    witnessSymAlpha x y = if 0 ≤ x ∧ 0 ≤ y then 1 else 0 := rfl

/-- Symmetric lower weight function $\beta$ taking value $1/6$ on $[0, \infty)^2$ and $1$
elsewhere. -/
@[expose] noncomputable def witnessSymBeta (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then 1 / 6 else 1

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessSymBeta`. -/
lemma witnessSymBeta_def (x y : ℝ) :
    witnessSymBeta x y = if 0 ≤ x ∧ 0 ≤ y then 1 / 6 else 1 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessSymBeta`. -/
@[simp, grind =]
lemma witnessSymBeta_apply (x y : ℝ) :
    witnessSymBeta x y = if 0 ≤ x ∧ 0 ≤ y then 1 / 6 else 1 := rfl

/-- Scaling by $1/6$ contracts `Papers.arxiv_1505_04050.asymTwoScaleDist` by at most $1/6$. -/
theorem asymTwoScaleDist_div_six_le (x y : ℝ) :
    asymTwoScaleDist (x / 6) (y / 6) ≤ (1 / 6) * asymTwoScaleDist x y := by
  have hlin : Metric.asymmetricLinearWeakMetric (x / 6) (y / 6) =
      (1 / 6) * Metric.asymmetricLinearWeakMetric x y := by
    simp only [Metric.asymmetricLinearWeakMetric_apply]
    have hmax1 : max (y / 6 - x / 6) 0 = (1 / 6) * max (y - x) 0 := by
      have heq : y / 6 - x / 6 = (1 / 6) * (y - x) := by ring
      rw [heq, ← mul_zero (1 / 6 : ℝ), ← mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    have hmax2 : max (x / 6 - y / 6) 0 = (1 / 6) * max (x - y) 0 := by
      have heq : x / 6 - y / 6 = (1 / 6) * (x - y) := by ring
      rw [heq, ← mul_zero (1 / 6 : ℝ), ← mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    rw [hmax1, hmax2]
    ring
  rw [asymTwoScaleDist_apply, asymTwoScaleDist_apply, hlin]
  have hnn := asymLinear_nonneg x y
  split_ifs with h1 h2
  · exact le_rfl
  · linarith
  · exfalso
    exact h1 (by linarith)
  · ring_nf
    exact le_rfl

private lemma isCAlphaBetaAdmissible_asym_of_nonneg_eq {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → f x = x / 6) :
    IsCAlphaBetaAdmissible 2 f witnessAsymAlpha witnessAsymBeta 1 (1 / 3) := by
  rw [isCAlphaBetaAdmissible_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ ?_,
    fun x y hxy ↦ ?_, by norm_num, by norm_num⟩
  · simp only [witnessAsymAlpha_apply]
    split_ifs <;> norm_num
  · simp only [witnessAsymBeta_apply]
    split_ifs <;> norm_num
  · simp only [witnessAsymAlpha_apply] at hxy ⊢
    by_cases h : 0 ≤ x ∧ 0 ≤ y
    · have hfx : 0 ≤ f x := by rw [hf x h.1]; linarith
      have hfy : 0 ≤ f y := by rw [hf y h.2]; linarith
      simp only [hfx, hfy, and_self, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h, ↓reduceIte] at hxy
      norm_num at hxy
  · simp only [witnessAsymBeta_apply] at hxy ⊢
    by_cases h : 0 ≤ x ∧ 0 ≤ y
    · have hfx : 0 ≤ f x := by rw [hf x h.1]; linarith
      have hfy : 0 ≤ f y := by rw [hf y h.2]; linarith
      simp only [hfx, hfy, and_self, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h, ↓reduceIte] at hxy
      norm_num at hxy

private lemma isCAlphaBetaAdmissible_sym_of_nonneg_eq {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → f x = x / 6) :
    IsCAlphaBetaAdmissible 2 f witnessSymAlpha witnessSymBeta 1 (1 / 3) := by
  rw [isCAlphaBetaAdmissible_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ ?_,
    fun x y hxy ↦ ?_, by norm_num, by norm_num⟩
  · simp only [witnessSymAlpha_apply]
    split_ifs <;> norm_num
  · simp only [witnessSymBeta_apply]
    split_ifs <;> norm_num
  · simp only [witnessSymAlpha_apply] at hxy ⊢
    split_ifs at hxy with h
    · have hfx : 0 ≤ f x := by rw [hf x h.1]; linarith
      have hfy : 0 ≤ f y := by rw [hf y h.2]; linarith
      simp [hfx, hfy]
    · norm_num at hxy
  · simp only [witnessSymBeta_apply] at hxy ⊢
    split_ifs at hxy with h
    · have hfx : 0 ≤ f x := by rw [hf x h.1]; linarith
      have hfy : 0 ≤ f y := by rw [hf y h.2]; linarith
      simp only [hfx, hfy, and_self, ↓reduceIte]
      norm_num
    · norm_num at hxy

private lemma contraction_asym_of_nonneg_eq {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → f x = x / 6) (x y : ℝ) :
    witnessAsymAlpha x y * asymTwoScaleDist (f x) (f y) ≤
      witnessAsymBeta x y * asymTwoScaleDist x y := by
  simp only [witnessAsymAlpha_apply, witnessAsymBeta_apply]
  split_ifs with h hyx
  · rw [hf x h.1, hf y h.2]
    linarith [asymTwoScaleDist_div_six_le x y]
  · rw [hf x h.1, hf y h.2]
    linarith [asymTwoScaleDist_div_six_le x y, asymTwoScaleDist_nonneg x y]
  · simp only [zero_mul, one_mul]
    exact asymTwoScaleDist_nonneg x y

private lemma contraction_sym_of_nonneg_eq {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → f x = x / 6) (x y : ℝ) :
    witnessSymAlpha x y * asymTwoScaleDist (f x) (f y) ≤
      witnessSymBeta x y * asymTwoScaleDist x y := by
  simp only [witnessSymAlpha_apply, witnessSymBeta_apply]
  split_ifs with h
  · rw [hf x h.1, hf y h.2, one_mul]
    exact asymTwoScaleDist_div_six_le x y
  · simp only [zero_mul, one_mul]
    exact asymTwoScaleDist_nonneg x y

private lemma symm_contraction_asym_of_nonneg_eq {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → f x = x / 6) (x y : ℝ) :
    witnessAsymAlpha x y * Metric.symmetrizeDist asymTwoScaleDist (f x) (f y) ≤
      witnessAsymBeta x y * Metric.symmetrizeDist asymTwoScaleDist x y := by
  simp only [witnessAsymAlpha_apply, witnessAsymBeta_apply, Metric.symmetrizeDist_apply]
  split_ifs with h hyx
  · rw [hf x h.1, hf y h.2]
    have h1 := asymTwoScaleDist_div_six_le x y
    have h2 := asymTwoScaleDist_div_six_le y x
    have hmax : max (asymTwoScaleDist (x / 6) (y / 6)) (asymTwoScaleDist (y / 6) (x / 6)) ≤
        (1 / 6) * max (asymTwoScaleDist x y) (asymTwoScaleDist y x) :=
      max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
        (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    linarith
  · rw [hf x h.1, hf y h.2]
    have h1 := asymTwoScaleDist_div_six_le x y
    have h2 := asymTwoScaleDist_div_six_le y x
    have hnn : 0 ≤ max (asymTwoScaleDist x y) (asymTwoScaleDist y x) :=
      (asymTwoScaleDist_nonneg x y).trans (le_max_left _ _)
    have hmax : max (asymTwoScaleDist (x / 6) (y / 6)) (asymTwoScaleDist (y / 6) (x / 6)) ≤
        (1 / 6) * max (asymTwoScaleDist x y) (asymTwoScaleDist y x) :=
      max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
        (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    linarith
  · simp only [zero_mul, one_mul]
    exact (asymTwoScaleDist_nonneg x y).trans (le_max_left _ _)

private lemma nonneg_of_asym_pair {x y : ℝ} (h : 1 ≤ witnessAsymAlpha x y) :
    0 ≤ x ∧ 0 ≤ y := by
  simp only [witnessAsymAlpha_apply] at h
  by_cases hxy : 0 ≤ x ∧ 0 ≤ y
  · exact hxy
  · simp only [hxy, ↓reduceIte] at h
    norm_num at h

private lemma nonneg_of_sym_pair {x y : ℝ} (h : 1 ≤ witnessSymAlpha x y) :
    0 ≤ x ∧ 0 ≤ y := by
  simp only [witnessSymAlpha_apply] at h
  by_cases hxy : 0 ≤ x ∧ 0 ≤ y
  · exact hxy
  · simp only [hxy, ↓reduceIte] at h
    norm_num at h

private lemma asym_pair_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ witnessAsymAlpha x y ∧ witnessAsymBeta x y ≤ 1 / 3 := by
  simp only [witnessAsymAlpha_apply, witnessAsymBeta_apply, hx, hy, and_self, ↓reduceIte]
  split_ifs <;> norm_num

private lemma sym_pair_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ witnessSymAlpha x y ∧ witnessSymBeta x y ≤ 1 / 3 := by
  simp only [witnessSymAlpha_apply, witnessSymBeta_apply, hx, hy, and_self, ↓reduceIte]
  norm_num

private lemma witnessSymAlpha_symm (a b : ℝ) : witnessSymAlpha a b = witnessSymAlpha b a := by
  simp only [witnessSymAlpha_apply, and_comm]

private lemma witnessSymBeta_symm (a b : ℝ) : witnessSymBeta a b = witnessSymBeta b a := by
  simp only [witnessSymBeta_apply, and_comm]

end WitnessHelpers

/-! ### Continuous Non-Contractive Fixed Point Witnesses -/

section ContinuousWitnesses

private lemma witnessContMap_nonneg_eq (x : ℝ) (hx : 0 ≤ x) : witnessContMap x = x / 6 := by
  simp [witnessContMap_apply, hx]

/-- `Papers.arxiv_1505_04050.witnessContMap` is not a global contraction for
`Papers.arxiv_1505_04050.asymTwoScaleDist`. -/
theorem not_global_contraction_witnessContMap :
    ∃ x y : ℝ, asymTwoScaleDist x y <
      asymTwoScaleDist (witnessContMap x) (witnessContMap y) := by
  refine ⟨-1, -2, ?_⟩
  simp only [witnessContMap_apply, asymTwoScaleDist_apply, Metric.asymmetricLinearWeakMetric_apply]
  norm_num

private lemma continuous_witnessContMap : Continuous witnessContMap := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hdiff : |witnessContMap y - witnessContMap x| ≤ 2 * |y - x| := by
    simp only [witnessContMap_apply]
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy0 | hy0
    · simp only [hx, hy0, ↓reduceIte]
      rw [show y / 6 - x / 6 = (1 / 6) * (y - x) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      linarith [abs_nonneg (y - x)]
    · simp only [hx, not_le.mpr hy0, ↓reduceIte]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [not_le.mpr hx, hy0, ↓reduceIte]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp only [not_le.mpr hx, not_le.mpr hy0, ↓reduceIte]
      rw [show 2 * y - 2 * x = 2 * (y - x) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma isDSequentiallyContinuous_witnessContMap :
    IsDSequentiallyContinuous asymTwoScaleDist asymTwoScaleDist witnessContMap := by
  rw [isDSequentiallyContinuous_iff]
  intro u x hu
  rw [dConverges_asymTwoScaleDist_iff_tendsto] at hu ⊢
  exact (continuous_witnessContMap.tendsto x).comp hu

private lemma isDInvSequentiallyContinuous_witnessContMap :
    IsDSequentiallyContinuous (dualPremetric asymTwoScaleDist) (dualPremetric asymTwoScaleDist)
      witnessContMap := by
  rw [isDSequentiallyContinuous_iff]
  intro u x hu
  rw [dConverges_dual_asymTwoScaleDist_iff_tendsto] at hu ⊢
  exact (continuous_witnessContMap.tendsto x).comp hu

private lemma isDsSequentiallyContinuous_witnessContMap :
    IsDSequentiallyContinuous (Metric.symmetrizeDist asymTwoScaleDist)
      (Metric.symmetrizeDist asymTwoScaleDist) witnessContMap := by
  rw [isDSequentiallyContinuous_iff]
  intro u x hu
  rw [dConverges_symm_asymTwoScaleDist_iff_tendsto] at hu ⊢
  exact (continuous_witnessContMap.tendsto x).comp hu

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for
`Papers.arxiv_1505_04050.exists_fixedPt_of_isDSequentiallyContinuous` with non-constant asymmetric
weights. -/
theorem witness_thm2_6_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      @T2Space ℝ (Metric.weakMetricTopology asymTwoScaleDist) ∧
      Metric.IsWeakComplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessContMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y * asymTwoScaleDist (witnessContMap x) (witnessContMap y) ≤
        witnessAsymBeta x y * asymTwoScaleDist x y) ∧
      IsDSequentiallyContinuous asymTwoScaleDist asymTwoScaleDist witnessContMap ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessContMap x₀) ∧
        witnessAsymBeta x₀ (witnessContMap x₀) ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessContMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hT2 := t2Space_weakMetricTopology_asymTwoScaleDist
  have hcomp := isWeakComplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcontr := contraction_asym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcont := isDSequentiallyContinuous_witnessContMap
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessContMap x₀) ∧
      witnessAsymBeta x₀ (witnessContMap x₀) ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessContMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  exact ⟨hD, hT2, hcomp, hadm, hcontr, hcont, hinit,
    exists_fixedPt_of_isDSequentiallyContinuous hD hT2 hcomp hadm hcontr hcont hinit⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for
`Papers.arxiv_1505_04050.exists_fixedPt_of_isDInvSequentiallyContinuous` with non-constant
asymmetric weights. -/
theorem witness_cor2_8_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      @T2Space ℝ (Metric.weakMetricTopology (dualPremetric asymTwoScaleDist)) ∧
      IsRightKCompleteInv asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessContMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y * asymTwoScaleDist (witnessContMap x) (witnessContMap y) ≤
        witnessAsymBeta x y * asymTwoScaleDist x y) ∧
      IsDSequentiallyContinuous (dualPremetric asymTwoScaleDist) (dualPremetric asymTwoScaleDist)
        witnessContMap ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha (witnessContMap x₀) x₀ ∧
        witnessAsymBeta (witnessContMap x₀) x₀ ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessContMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hT2 := t2Space_weakMetricTopology_dual_asymTwoScaleDist
  have hcomp := isRightKCompleteInv_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcontr := contraction_asym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcont := isDInvSequentiallyContinuous_witnessContMap
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha (witnessContMap x₀) x₀ ∧
      witnessAsymBeta (witnessContMap x₀) x₀ ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessContMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  exact ⟨hD, hT2, hcomp, hadm, hcontr, hcont, hinit,
    exists_fixedPt_of_isDInvSequentiallyContinuous hD hT2 hcomp hadm hcontr hcont hinit⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symm` with
symmetric weights. -/
theorem witness_cor2_9_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      IsBicomplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessContMap witnessSymAlpha witnessSymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessSymAlpha x y * asymTwoScaleDist (witnessContMap x) (witnessContMap y) ≤
        witnessSymBeta x y * asymTwoScaleDist x y) ∧
      IsDSequentiallyContinuous (Metric.symmetrizeDist asymTwoScaleDist)
        (Metric.symmetrizeDist asymTwoScaleDist) witnessContMap ∧
      (∃ x₀ : ℝ, 1 ≤ witnessSymAlpha x₀ (witnessContMap x₀) ∧
        witnessSymBeta x₀ (witnessContMap x₀) ≤ 1 / 3) ∧
      (∀ a b : ℝ, witnessSymAlpha a b = witnessSymAlpha b a) ∧
      (∀ a b : ℝ, witnessSymBeta a b = witnessSymBeta b a) ∧
      (∃ x : ℝ, witnessContMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hcomp := isBicomplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_sym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcontr := contraction_sym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcont := isDsSequentiallyContinuous_witnessContMap
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessSymAlpha x₀ (witnessContMap x₀) ∧
      witnessSymBeta x₀ (witnessContMap x₀) ≤ 1 / 3 :=
    ⟨1, by simp only [witnessContMap_apply]; norm_num [witnessSymAlpha_apply, witnessSymBeta_apply]⟩
  exact ⟨hD, hcomp, hadm, hcontr, hcont, hinit, witnessSymAlpha_symm, witnessSymBeta_symm,
    exists_fixedPt_of_bicomplete_symm hD hcomp hadm hcontr hcont hinit
      witnessSymAlpha_symm witnessSymBeta_symm⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_both_dirs`
with non-constant asymmetric weights. -/
theorem witness_rem2_11_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      IsBicomplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessContMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y * asymTwoScaleDist (witnessContMap x) (witnessContMap y) ≤
        witnessAsymBeta x y * asymTwoScaleDist x y) ∧
      IsDSequentiallyContinuous (Metric.symmetrizeDist asymTwoScaleDist)
        (Metric.symmetrizeDist asymTwoScaleDist) witnessContMap ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessContMap x₀) ∧
        1 ≤ witnessAsymAlpha (witnessContMap x₀) x₀ ∧
        witnessAsymBeta x₀ (witnessContMap x₀) ≤ 1 / 3 ∧
        witnessAsymBeta (witnessContMap x₀) x₀ ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessContMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hcomp := isBicomplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcontr := contraction_asym_of_nonneg_eq witnessContMap_nonneg_eq
  have hcont := isDsSequentiallyContinuous_witnessContMap
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessContMap x₀) ∧
      1 ≤ witnessAsymAlpha (witnessContMap x₀) x₀ ∧
      witnessAsymBeta x₀ (witnessContMap x₀) ≤ 1 / 3 ∧
      witnessAsymBeta (witnessContMap x₀) x₀ ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessContMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  exact ⟨hD, hcomp, hadm, hcontr, hcont, hinit,
    exists_fixedPt_of_bicomplete_both_dirs hD hcomp hadm hcontr hcont hinit⟩

end ContinuousWitnesses

/-! ### Discontinuous Fixed Point Witnesses via Subsequence Admissibility -/

section DiscontinuousWitnesses

private lemma witnessDiscontMap_nonneg_eq (x : ℝ) (hx : 0 ≤ x) :
    witnessDiscontMap x = x / 6 := by
  simp [witnessDiscontMap_apply, hx]

/-- `Papers.arxiv_1505_04050.witnessDiscontMap` is not sequentially continuous with respect to
`Papers.arxiv_1505_04050.asymTwoScaleDist`, witnessed by $u_n = -1 / (n + 1) \to 0$. -/
theorem not_isDSequentiallyContinuous_witnessDiscontMap :
    ¬ IsDSequentiallyContinuous asymTwoScaleDist asymTwoScaleDist witnessDiscontMap := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ -1 / ((n : ℝ) + 1)
  have hu_conv : DConverges asymTwoScaleDist u 0 := by
    rw [dConverges_asymTwoScaleDist_iff_tendsto]
    have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hnat
    simpa only [u, neg_div, neg_zero] using hdiv.neg
  have hfu := hcont hu_conv
  rw [dConverges_iff] at hfu
  have hge2 : ∀ n : ℕ, 2 ≤ asymTwoScaleDist (witnessDiscontMap 0) (witnessDiscontMap (u n)) := by
    intro n
    have hun : u n < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hfw0 : witnessDiscontMap 0 = 0 := by simp [witnessDiscontMap_apply]
    have hfwu : witnessDiscontMap (u n) = u n - 1 := by
      simp [witnessDiscontMap_apply, not_le.mpr hun]
    rw [hfw0, hfwu]
    have hlin : 2 ≤ Metric.asymmetricLinearWeakMetric 0 (u n - 1) := by
      rw [Metric.asymmetricLinearWeakMetric_apply]
      have h1 : 0 ≤ max (u n - 1 - 0) 0 := le_max_right _ _
      have h2 : 1 ≤ max (0 - (u n - 1)) 0 := le_trans (by linarith) (le_max_left _ _)
      linarith
    exact hlin.trans (asymLinear_le_asymTwoScaleDist 0 (u n - 1))
  have hlim := ge_of_tendsto hfu (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hge2 n⟩)
  linarith

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible` with
the discontinuous map `witnessDiscontMap` and non-constant asymmetric weights. -/
theorem witness_thm2_12_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      @T2Space ℝ (Metric.weakMetricTopology asymTwoScaleDist) ∧
      Metric.IsWeakComplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessDiscontMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y *
        asymTwoScaleDist (witnessDiscontMap x) (witnessDiscontMap y) ≤
          witnessAsymBeta x y * asymTwoScaleDist x y) ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessDiscontMap x₀) ∧
        witnessAsymBeta x₀ (witnessDiscontMap x₀) ≤ 1 / 3) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n ≥ 1, 1 ≤ witnessAsymAlpha (u n) (u (n + 1)) ∧
          witnessAsymBeta (u n) (u (n + 1)) ≤ 1 / 3) →
        DConverges asymTwoScaleDist u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ witnessAsymAlpha x (u (φ k)) ∧
            witnessAsymBeta x (u (φ k)) ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessDiscontMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hT2 := t2Space_weakMetricTopology_asymTwoScaleDist
  have hcomp := isWeakComplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hcontr := contraction_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessDiscontMap x₀) ∧
      witnessAsymBeta x₀ (witnessDiscontMap x₀) ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessDiscontMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  have hsub : ∀ (u : ℕ → ℝ) (x : ℝ),
      (∀ n ≥ 1, 1 ≤ witnessAsymAlpha (u n) (u (n + 1)) ∧
        witnessAsymBeta (u n) (u (n + 1)) ≤ 1 / 3) →
      DConverges asymTwoScaleDist u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k : ℕ, 1 ≤ witnessAsymAlpha x (u (φ k)) ∧ witnessAsymBeta x (u (φ k)) ≤ 1 / 3 := by
    intro u x hu hconv
    have hun : ∀ n ≥ 1, 0 ≤ u n := fun n hn ↦ (nonneg_of_asym_pair (hu n hn).1).1
    have hx : 0 ≤ x :=
      nonneg_of_tendsto_from 1 hun (dConverges_asymTwoScaleDist_iff_tendsto.mp hconv)
    exact ⟨fun k ↦ k + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1,
      fun k ↦ asym_pair_of_nonneg hx (hun (k + 1) (Nat.le_add_left 1 k))⟩
  exact ⟨hD, hT2, hcomp, hadm, hcontr, hinit, hsub,
    exists_fixedPt_of_subseq_admissible hD hT2 hcomp hadm hcontr hinit hsub⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible_dual`
with the discontinuous map `witnessDiscontMap` and non-constant asymmetric weights. -/
theorem witness_cor2_14_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      @T2Space ℝ (Metric.weakMetricTopology (dualPremetric asymTwoScaleDist)) ∧
      IsRightKCompleteInv asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessDiscontMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y *
        asymTwoScaleDist (witnessDiscontMap x) (witnessDiscontMap y) ≤
          witnessAsymBeta x y * asymTwoScaleDist x y) ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha (witnessDiscontMap x₀) x₀ ∧
        witnessAsymBeta (witnessDiscontMap x₀) x₀ ≤ 1 / 3) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n ≥ 1, 1 ≤ witnessAsymAlpha (u (n + 1)) (u n) ∧
          witnessAsymBeta (u (n + 1)) (u n) ≤ 1 / 3) →
        DConverges (dualPremetric asymTwoScaleDist) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ witnessAsymAlpha (u (φ k)) x ∧
            witnessAsymBeta (u (φ k)) x ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessDiscontMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hT2 := t2Space_weakMetricTopology_dual_asymTwoScaleDist
  have hcomp := isRightKCompleteInv_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hcontr := contraction_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha (witnessDiscontMap x₀) x₀ ∧
      witnessAsymBeta (witnessDiscontMap x₀) x₀ ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessDiscontMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  have hsub : ∀ (u : ℕ → ℝ) (x : ℝ),
      (∀ n ≥ 1, 1 ≤ witnessAsymAlpha (u (n + 1)) (u n) ∧
        witnessAsymBeta (u (n + 1)) (u n) ≤ 1 / 3) →
      DConverges (dualPremetric asymTwoScaleDist) u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k : ℕ, 1 ≤ witnessAsymAlpha (u (φ k)) x ∧ witnessAsymBeta (u (φ k)) x ≤ 1 / 3 := by
    intro u x hu hconv
    have hun : ∀ n ≥ 1, 0 ≤ u n := fun n hn ↦ (nonneg_of_asym_pair (hu n hn).1).2
    have hx : 0 ≤ x :=
      nonneg_of_tendsto_from 1 hun (dConverges_dual_asymTwoScaleDist_iff_tendsto.mp hconv)
    exact ⟨fun k ↦ k + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1,
      fun k ↦ asym_pair_of_nonneg (hun (k + 1) (Nat.le_add_left 1 k)) hx⟩
  exact ⟨hD, hT2, hcomp, hadm, hcontr, hinit, hsub,
    exists_fixedPt_of_subseq_admissible_dual hD hT2 hcomp hadm hcontr hinit hsub⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_symm`
with the discontinuous map `witnessDiscontMap` and symmetric weights. -/
theorem witness_cor2_15_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      IsBicomplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessDiscontMap witnessSymAlpha witnessSymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessSymAlpha x y *
        asymTwoScaleDist (witnessDiscontMap x) (witnessDiscontMap y) ≤
          witnessSymBeta x y * asymTwoScaleDist x y) ∧
      (∃ x₀ : ℝ, 1 ≤ witnessSymAlpha x₀ (witnessDiscontMap x₀) ∧
        witnessSymBeta x₀ (witnessDiscontMap x₀) ≤ 1 / 3) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n : ℕ, 1 ≤ witnessSymAlpha (u n) (u (n + 1)) ∧
          witnessSymBeta (u n) (u (n + 1)) ≤ 1 / 3) →
        DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ witnessSymAlpha x (u (φ k)) ∧
            witnessSymBeta x (u (φ k)) ≤ 1 / 3) ∧
      (∀ a b : ℝ, witnessSymAlpha a b = witnessSymAlpha b a) ∧
      (∀ a b : ℝ, witnessSymBeta a b = witnessSymBeta b a) ∧
      (∃ x : ℝ, witnessDiscontMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hcomp := isBicomplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_sym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hcontr := contraction_sym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessSymAlpha x₀ (witnessDiscontMap x₀) ∧
      witnessSymBeta x₀ (witnessDiscontMap x₀) ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessDiscontMap_apply]
      norm_num [witnessSymAlpha_apply, witnessSymBeta_apply]⟩
  have hsub : ∀ (u : ℕ → ℝ) (x : ℝ),
      (∀ n : ℕ, 1 ≤ witnessSymAlpha (u n) (u (n + 1)) ∧
        witnessSymBeta (u n) (u (n + 1)) ≤ 1 / 3) →
      DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k : ℕ, 1 ≤ witnessSymAlpha x (u (φ k)) ∧ witnessSymBeta x (u (φ k)) ≤ 1 / 3 := by
    intro u x hu hconv
    have hun : ∀ n : ℕ, 0 ≤ u n := fun n ↦ (nonneg_of_sym_pair (hu n).1).1
    have hx : 0 ≤ x := nonneg_of_tendsto_from 0 (fun n _ ↦ hun n)
      (dConverges_symm_asymTwoScaleDist_iff_tendsto.mp hconv)
    exact ⟨id, strictMono_id, fun k ↦ sym_pair_of_nonneg hx (hun k)⟩
  exact ⟨hD, hcomp, hadm, hcontr, hinit, hsub, witnessSymAlpha_symm, witnessSymBeta_symm,
    exists_fixedPt_of_bicomplete_subseq_symm hD hcomp hadm hcontr hinit hsub
      witnessSymAlpha_symm witnessSymBeta_symm⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for
`Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_both_dirs` with the discontinuous map
`witnessDiscontMap` and non-constant asymmetric weights. -/
theorem witness_cor2_16_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      IsBicomplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessDiscontMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y *
        asymTwoScaleDist (witnessDiscontMap x) (witnessDiscontMap y) ≤
          witnessAsymBeta x y * asymTwoScaleDist x y) ∧
      (∃ x₀ : ℝ, 1 ≤ min (witnessAsymAlpha (witnessDiscontMap x₀) x₀)
          (witnessAsymAlpha x₀ (witnessDiscontMap x₀)) ∧
        max (witnessAsymBeta (witnessDiscontMap x₀) x₀)
          (witnessAsymBeta x₀ (witnessDiscontMap x₀)) ≤ 1 / 3) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n : ℕ, 1 ≤ min (witnessAsymAlpha (u (n + 1)) (u n))
            (witnessAsymAlpha (u n) (u (n + 1))) ∧
          max (witnessAsymBeta (u (n + 1)) (u n))
            (witnessAsymBeta (u n) (u (n + 1))) ≤ 1 / 3) →
        DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ min (witnessAsymAlpha x (u (φ k))) (witnessAsymAlpha (u (φ k)) x) ∧
            max (witnessAsymBeta x (u (φ k))) (witnessAsymBeta (u (φ k)) x) ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessDiscontMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hcomp := isBicomplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hcontr := contraction_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hinit : ∃ x₀ : ℝ, 1 ≤ min (witnessAsymAlpha (witnessDiscontMap x₀) x₀)
        (witnessAsymAlpha x₀ (witnessDiscontMap x₀)) ∧
      max (witnessAsymBeta (witnessDiscontMap x₀) x₀)
        (witnessAsymBeta x₀ (witnessDiscontMap x₀)) ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessDiscontMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  have hsub : ∀ (u : ℕ → ℝ) (x : ℝ),
      (∀ n : ℕ, 1 ≤ min (witnessAsymAlpha (u (n + 1)) (u n))
          (witnessAsymAlpha (u n) (u (n + 1))) ∧
        max (witnessAsymBeta (u (n + 1)) (u n))
          (witnessAsymBeta (u n) (u (n + 1))) ≤ 1 / 3) →
      DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k : ℕ, 1 ≤ min (witnessAsymAlpha x (u (φ k))) (witnessAsymAlpha (u (φ k)) x) ∧
          max (witnessAsymBeta x (u (φ k))) (witnessAsymBeta (u (φ k)) x) ≤ 1 / 3 := by
    intro u x hu hconv
    have hun : ∀ n : ℕ, 0 ≤ u n := fun n ↦
      (nonneg_of_asym_pair ((hu n).1.trans (min_le_right _ _))).1
    have hx : 0 ≤ x := nonneg_of_tendsto_from 0 (fun n _ ↦ hun n)
      (dConverges_symm_asymTwoScaleDist_iff_tendsto.mp hconv)
    refine ⟨id, strictMono_id, fun k ↦ ?_⟩
    have h1 := asym_pair_of_nonneg hx (hun k)
    have h2 := asym_pair_of_nonneg (hun k) hx
    exact ⟨le_min h1.1 h2.1, max_le h1.2 h2.2⟩
  exact ⟨hD, hcomp, hadm, hcontr, hinit, hsub,
    exists_fixedPt_of_bicomplete_subseq_both_dirs hD hcomp hadm hcontr hinit hsub⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for
`Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_left` with the
discontinuous map `witnessDiscontMap` and non-constant asymmetric weights. -/
theorem witness_thm2_17_left_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      IsBicomplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessDiscontMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y *
        Metric.symmetrizeDist asymTwoScaleDist (witnessDiscontMap x) (witnessDiscontMap y) ≤
          witnessAsymBeta x y * Metric.symmetrizeDist asymTwoScaleDist x y) ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessDiscontMap x₀) ∧
        witnessAsymBeta x₀ (witnessDiscontMap x₀) ≤ 1 / 3) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n : ℕ, 1 ≤ witnessAsymAlpha (u n) (u (n + 1)) ∧
          witnessAsymBeta (u n) (u (n + 1)) ≤ 1 / 3) →
        DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
        ∀ n : ℕ, 1 ≤ witnessAsymAlpha (u n) x ∧ witnessAsymBeta (u n) x ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessDiscontMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hcomp := isBicomplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hcontr := symm_contraction_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha x₀ (witnessDiscontMap x₀) ∧
      witnessAsymBeta x₀ (witnessDiscontMap x₀) ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessDiscontMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  have hsub : ∀ (u : ℕ → ℝ) (x : ℝ),
      (∀ n : ℕ, 1 ≤ witnessAsymAlpha (u n) (u (n + 1)) ∧
        witnessAsymBeta (u n) (u (n + 1)) ≤ 1 / 3) →
      DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
      ∀ n : ℕ, 1 ≤ witnessAsymAlpha (u n) x ∧ witnessAsymBeta (u n) x ≤ 1 / 3 := by
    intro u x hu hconv n
    have hun : ∀ m : ℕ, 0 ≤ u m := fun m ↦ (nonneg_of_asym_pair (hu m).1).1
    have hx : 0 ≤ x := nonneg_of_tendsto_from 0 (fun m _ ↦ hun m)
      (dConverges_symm_asymTwoScaleDist_iff_tendsto.mp hconv)
    exact asym_pair_of_nonneg (hun n) hx
  exact ⟨hD, hcomp, hadm, hcontr, hinit, hsub,
    exists_fixedPt_of_bicomplete_symmetrize_contraction_left hD hcomp hadm hcontr hinit hsub⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on
`(ℝ, asymTwoScaleDist, 2)` for
`Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_right` with the
discontinuous map `witnessDiscontMap` and non-constant asymmetric weights. -/
theorem witness_thm2_17_right_asymTwoScaleDist :
    IsT0QuasiPseudometricType 2 asymTwoScaleDist ∧
      IsBicomplete asymTwoScaleDist ∧
      IsCAlphaBetaAdmissible 2 witnessDiscontMap witnessAsymAlpha witnessAsymBeta 1 (1 / 3) ∧
      (∀ x y : ℝ, witnessAsymAlpha x y *
        Metric.symmetrizeDist asymTwoScaleDist (witnessDiscontMap x) (witnessDiscontMap y) ≤
          witnessAsymBeta x y * Metric.symmetrizeDist asymTwoScaleDist x y) ∧
      (∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha (witnessDiscontMap x₀) x₀ ∧
        witnessAsymBeta (witnessDiscontMap x₀) x₀ ≤ 1 / 3) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n : ℕ, 1 ≤ witnessAsymAlpha (u (n + 1)) (u n) ∧
          witnessAsymBeta (u (n + 1)) (u n) ≤ 1 / 3) →
        DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
        ∀ n : ℕ, 1 ≤ witnessAsymAlpha (u n) x ∧ witnessAsymBeta (u n) x ≤ 1 / 3) ∧
      (∃ x : ℝ, witnessDiscontMap x = x) := by
  have hD := isT0QuasiPseudometricType_two_asymTwoScaleDist
  have hcomp := isBicomplete_asymTwoScaleDist
  have hadm := isCAlphaBetaAdmissible_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hcontr := symm_contraction_asym_of_nonneg_eq witnessDiscontMap_nonneg_eq
  have hinit : ∃ x₀ : ℝ, 1 ≤ witnessAsymAlpha (witnessDiscontMap x₀) x₀ ∧
      witnessAsymBeta (witnessDiscontMap x₀) x₀ ≤ 1 / 3 :=
    ⟨1, by
      simp only [witnessDiscontMap_apply]
      norm_num [witnessAsymAlpha_apply, witnessAsymBeta_apply]⟩
  have hsub : ∀ (u : ℕ → ℝ) (x : ℝ),
      (∀ n : ℕ, 1 ≤ witnessAsymAlpha (u (n + 1)) (u n) ∧
        witnessAsymBeta (u (n + 1)) (u n) ≤ 1 / 3) →
      DConverges (Metric.symmetrizeDist asymTwoScaleDist) u x →
      ∀ n : ℕ, 1 ≤ witnessAsymAlpha (u n) x ∧ witnessAsymBeta (u n) x ≤ 1 / 3 := by
    intro u x hu hconv n
    have hun : ∀ m : ℕ, 0 ≤ u m := fun m ↦ (nonneg_of_asym_pair (hu m).1).2
    have hx : 0 ≤ x := nonneg_of_tendsto_from 0 (fun m _ ↦ hun m)
      (dConverges_symm_asymTwoScaleDist_iff_tendsto.mp hconv)
    exact asym_pair_of_nonneg (hun n) hx
  exact ⟨hD, hcomp, hadm, hcontr, hinit, hsub,
    exists_fixedPt_of_bicomplete_symmetrize_contraction_right hD hcomp hadm hcontr hinit hsub⟩

end DiscontinuousWitnesses

/-! ### Finite Three-Point Fixed Point Witness (`GabaThreePoint`) -/

section GabaThreePointWitness

/-- Non-constant self-map on `Papers.arxiv_1505_04050.GabaThreePoint` sending `a ↦ c`, `b ↦ b`,
and `c ↦ b`. -/
@[expose] def witnessGabaMap (x : GabaThreePoint) : GabaThreePoint :=
  match x with
  | .a => .c
  | .b => .b
  | .c => .b

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessGabaMap`. -/
lemma witnessGabaMap_def (x : GabaThreePoint) :
    witnessGabaMap x =
      match x with
      | .a => .c
      | .b => .b
      | .c => .b := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessGabaMap`. -/
@[simp, grind =]
lemma witnessGabaMap_apply (x : GabaThreePoint) :
    witnessGabaMap x =
      match x with
      | .a => .c
      | .b => .b
      | .c => .b := rfl

/-- Upper weight function on `Papers.arxiv_1505_04050.GabaThreePoint` equal to $1$ at `(c, b)` and
`(b, b)` and $0$ elsewhere. -/
@[expose] def witnessGabaAlpha (x y : GabaThreePoint) : ℝ :=
  match x, y with
  | .c, .b => 1
  | .b, .b => 1
  | _, _ => 0

/-- Definitional unfolding of `Papers.arxiv_1505_04050.witnessGabaAlpha`. -/
lemma witnessGabaAlpha_def (x y : GabaThreePoint) :
    witnessGabaAlpha x y =
      match x, y with
      | .c, .b => 1
      | .b, .b => 1
      | _, _ => 0 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.witnessGabaAlpha`. -/
@[simp, grind =]
lemma witnessGabaAlpha_apply (x y : GabaThreePoint) :
    witnessGabaAlpha x y =
      match x, y with
      | .c, .b => 1
      | .b, .b => 1
      | _, _ => 0 := rfl

private lemma one_fifth_le_gabaExDist_of_ne {x y : GabaThreePoint} (hxy : x ≠ y) :
    1 / 5 ≤ gabaExDist x y := by
  cases x <;> cases y <;> simp_all [gabaExDist_apply] <;> norm_num

private lemma dConverges_gabaExDist_iff {u : ℕ → GabaThreePoint} {x : GabaThreePoint} :
    DConverges gabaExDist u x ↔ ∃ N : ℕ, ∀ n ≥ N, u n = x := by
  rw [isT0QuasiPseudometricType_two_gabaExDist.isPremetric.dConverges_iff_eps]
  refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := h (1 / 5) (by norm_num)
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    linarith [hN n hn, one_fifth_le_gabaExDist_of_ne (Ne.symm hne)]
  · rw [hN n hn, isT0QuasiPseudometricType_two_gabaExDist.self x]
    exact hε

private lemma t2Space_weakMetricTopology_gabaExDist :
    @T2Space GabaThreePoint (Metric.weakMetricTopology gabaExDist) := by
  have ht2 :=
    isT0QuasiPseudometricType_two_gabaExDist.isQuasiPseudometricType.t2Space_weakMetricTopology_iff
  rw [ht2]
  intro u p q hp hq
  obtain ⟨N₁, hN₁⟩ := dConverges_gabaExDist_iff.mp hp
  obtain ⟨N₂, hN₂⟩ := dConverges_gabaExDist_iff.mp hq
  exact (hN₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (hN₂ (max N₁ N₂) (le_max_right _ _))

private lemma isWeakComplete_gabaExDist : Metric.IsWeakComplete gabaExDist := by
  rw [Metric.isWeakComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := (Metric.isWeakCauchy_iff.mp hu) (1 / 5) (by norm_num)
  refine ⟨u N, dConverges_iff.mp (dConverges_gabaExDist_iff.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
  by_contra hne
  linarith [hN le_rfl hn, one_fifth_le_gabaExDist_of_ne (Ne.symm hne)]

private lemma isDSequentiallyContinuous_witnessGabaMap :
    IsDSequentiallyContinuous gabaExDist gabaExDist witnessGabaMap := by
  rw [isDSequentiallyContinuous_iff]
  intro u x hu
  obtain ⟨N, hN⟩ := dConverges_gabaExDist_iff.mp hu
  exact dConverges_gabaExDist_iff.mpr ⟨N, fun n hn ↦ congrArg witnessGabaMap (hN n hn)⟩

/-- Joint intended-domain non-vacuity and direct invocation witness on the three-point asymmetric
$K = 2$ space `(GabaThreePoint, gabaExDist, 2)` for
`Papers.arxiv_1505_04050.exists_fixedPt_of_isDSequentiallyContinuous` with non-constant self-map
`witnessGabaMap`, `witnessGabaAlpha`, constant $\beta = 1/3$, and seed `.c`. -/
theorem witness_gabaThreePoint_thm2_6 :
    witnessGabaMap .a ≠ witnessGabaMap .b ∧
      IsT0QuasiPseudometricType 2 gabaExDist ∧
      @T2Space GabaThreePoint (Metric.weakMetricTopology gabaExDist) ∧
      Metric.IsWeakComplete gabaExDist ∧
      IsCAlphaBetaAdmissible 2 witnessGabaMap witnessGabaAlpha (fun _ _ ↦ 1 / 3) 1 (1 / 3) ∧
      (∀ x y : GabaThreePoint, witnessGabaAlpha x y *
        gabaExDist (witnessGabaMap x) (witnessGabaMap y) ≤ (1 / 3 : ℝ) * gabaExDist x y) ∧
      IsDSequentiallyContinuous gabaExDist gabaExDist witnessGabaMap ∧
      (1 ≤ witnessGabaAlpha .c (witnessGabaMap .c) ∧ (1 / 3 : ℝ) ≤ 1 / 3) ∧
      (∃ x : GabaThreePoint, witnessGabaMap x = x) := by
  have hne : witnessGabaMap .a ≠ witnessGabaMap .b := by
    simp [witnessGabaMap_apply]
  have hD := isT0QuasiPseudometricType_two_gabaExDist
  have hT2 := t2Space_weakMetricTopology_gabaExDist
  have hcomp := isWeakComplete_gabaExDist
  have hadm : IsCAlphaBetaAdmissible 2 witnessGabaMap witnessGabaAlpha
      (fun _ _ ↦ 1 / 3) 1 (1 / 3) := by
    rw [isCAlphaBetaAdmissible_iff]
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_, fun _ _ ↦ by norm_num,
      fun x y h ↦ ?_, fun _ _ h ↦ h, by norm_num, by norm_num⟩
    · cases x <;> cases y <;> norm_num [witnessGabaAlpha_apply]
    · cases x <;> cases y <;> simp only [witnessGabaAlpha_apply, witnessGabaMap_apply] at h ⊢ <;>
        linarith
  have hcontr : ∀ x y : GabaThreePoint, witnessGabaAlpha x y *
      gabaExDist (witnessGabaMap x) (witnessGabaMap y) ≤ (1 / 3 : ℝ) * gabaExDist x y := by
    intro x y
    cases x <;> cases y <;>
      norm_num [witnessGabaAlpha_apply, witnessGabaMap_apply, gabaExDist_apply]
  have hcont := isDSequentiallyContinuous_witnessGabaMap
  have hseed : 1 ≤ witnessGabaAlpha .c (witnessGabaMap .c) ∧ (1 / 3 : ℝ) ≤ 1 / 3 := by
    norm_num [witnessGabaMap_apply, witnessGabaAlpha_apply]
  exact ⟨hne, hD, hT2, hcomp, hadm, hcontr, hcont, hseed,
    exists_fixedPt_of_isDSequentiallyContinuous hD hT2 hcomp hadm hcontr hcont ⟨.c, hseed⟩⟩

end GabaThreePointWitness

end Papers.arxiv_1505_04050
