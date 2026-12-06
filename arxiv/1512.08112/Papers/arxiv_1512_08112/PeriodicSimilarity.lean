module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Wen Deng, Ji-Qing Han, "Ramanujan
   subspace pursuit for signal periodic decomposition", arXiv:1512.08112 (v1),
   https://arxiv.org/abs/1512.08112. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1512_08112.Defs
public import Papers.arxiv_1512_08112.FastPursuit
public import Papers.arxiv_1512_08112.OrthogonalDecomp
public import Papers.arxiv_1512_08112.Pursuit

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Periodic Energy Spectrum, Periodic Similarity, and Signal Recovery Examples

This module formalizes Section 5.3 and the synthetic three-period cosine signal of Section 6.1
of Shi-Wen Deng and Ji-Qing Han, *Ramanujan subspace pursuit for signal periodic decomposition*
(`arXiv:1512.08112v1`), proved under standard Lean axioms, together with non-degenerate
intended-domain witnesses for RSP and FRSP.

## Main declarations

* `periodicEnergySpectrum`, `periodicEnergyDistHist`, `periodicEnergyHist`: periodic energy
  spectrum (PES) `‖comp q‖ ^ 2`, squared-energy distribution `h_E(x)`, and root-energy periodic
  histogram `h_x`.
* `hellingerHistogramDist`, `periodicHellingerDist`,
  `hellingerHistogramDist_periodicEnergyDistHist_eq_periodicHellingerDist`: Hellinger distance
  on histograms and exact equivalence `D(h_E(x), h_E(y)) = (1 / 2) * ‖h_x - h_y‖ ^ 2` across
  nonzero signals of possibly distinct lengths.
* `periodicCosineHellingerDist`, `periodicSimilarity`,
  `periodicSimilarity_eq_inner_div_norm_mul_of_norm_eq`,
  `periodicCosineHellingerDist_mem_Icc_of_norm_eq`,
  `periodicCosineHellingerDist_periodicEnergyHist_mem_Icc_of_norm_eq`,
  `periodicCosineHellingerDist_gt_one_of_unequal_norms`: cosine Hellinger distance, periodic
  similarity, `[0, 1]` bounds under equal positive histogram norms, and genuine signal-level FRSP
  counterexample with unequal truncated histogram norms.
* `intendedDomain_frsp_lcm_witness`, `intendedDomain_rsp_witness`: non-degenerate multi-period
  witnesses for FRSP (`Q = 4, N = 12`) and RSP (`Q = 4, N = 6, 4 ∤ 6`).
* `cosSignal`, `cosSignal_mem_ramanujanSubspace`, `threePeriodSignal`, `threePeriodSignal_mem_sup`,
  `threePeriodSignal_ne_zero`, `starProjection_threePeriodSignal_of_dvd`: discrete cosine signals,
  Ramanujan subspace membership, and exact divisor-subspace recovery of the synthetic
  three-period signal of length `N = 3060`.

## Source correspondence (`arXiv:1512.08112v1`, `script_RSP.tex`)

* Section 5.3, Equations (55)–(62) (`script_RSP.tex:1430-1495`): `periodicEnergySpectrum`,
  `periodicEnergyDistHist`, `periodicEnergyHist`, `hellingerHistogramDist`,
  `periodicHellingerDist`, `hellingerHistogramDist_periodicEnergyDistHist_eq_periodicHellingerDist`,
  `periodicCosineHellingerDist`, `periodicSimilarity`,
  `periodicCosineHellingerDist_mem_Icc_of_norm_eq`.
* Section 6.1, Equation (63) (`script_RSP.tex:1533-1537`): `cosSignal`,
  `cosSignal_mem_ramanujanSubspace`, `threePeriodSignal`, `threePeriodSignal_mem_sup`,
  `threePeriodSignal_ne_zero`, `starProjection_threePeriodSignal_of_dvd`.

## Formalization notes

* In Section 5.3, Equations (61)–(62) (`script_RSP.tex:1485-1495`), `D_cos(x, y) ∈ [0, 1]` and
  `S(x, y) ∈ [0, 1]` hold when `‖h_x‖ = ‖h_y‖ > 0` (proved in
  `periodicCosineHellingerDist_mem_Icc_of_norm_eq`), whereas for truncated `K`-iteration FRSP
  histograms with unequal norms `‖h_x‖ ≠ ‖h_y‖`,
  `periodicCosineHellingerDist_gt_one_of_unequal_norms` constructs genuine length-`4` signals
  whose `1`-step FRSP histograms yield `D_cos = 5 / 3 > 1` and `S = -2 / 3 < 0`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1512_08112

open scoped InnerProductSpace

/-! ### Periodic energy spectrum, Hellinger distances, and periodic similarity -/

/-- Equation (55) (`script_RSP.tex:1430-1432`): periodic energy spectrum
`PES(q) = ‖comp q‖ ^ 2` of a period-indexed decomposition `comp`. -/
noncomputable def periodicEnergySpectrum {N : ℕ}
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) (q : ℕ) : ℝ :=
  ‖comp q‖ ^ 2

/-- Unapplied definition lemma for `periodicEnergySpectrum`. -/
theorem periodicEnergySpectrum_def {N : ℕ} :
    periodicEnergySpectrum (N := N) = fun comp q ↦ ‖comp q‖ ^ 2 := by
  rfl

/-- Evaluation formula for `periodicEnergySpectrum`. -/
@[simp]
theorem periodicEnergySpectrum_apply {N : ℕ}
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) (q : ℕ) :
    periodicEnergySpectrum comp q = ‖comp q‖ ^ 2 := by
  rfl

/-- Normalized squared-energy distribution vector `h_E(x) ∈ ℝ^Q` with entries
`‖comp (q + 1)‖ ^ 2 / ‖x‖ ^ 2` for periods `1 ≤ q + 1 ≤ Q`. -/
noncomputable def periodicEnergyDistHist {N : ℕ} (Q : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 fun q : Fin Q ↦ ‖comp (q.1 + 1)‖ ^ 2 / ‖x‖ ^ 2

/-- Unapplied definition lemma for `periodicEnergyDistHist`. -/
theorem periodicEnergyDistHist_def {N : ℕ} (Q : ℕ) :
    periodicEnergyDistHist (N := N) Q = fun x comp ↦
      WithLp.toLp 2 fun q : Fin Q ↦ ‖comp (q.1 + 1)‖ ^ 2 / ‖x‖ ^ 2 := by
  rfl

/-- Coordinate formula for `periodicEnergyDistHist`. -/
@[simp]
theorem periodicEnergyDistHist_apply {N : ℕ} (Q : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) (q : Fin Q) :
    periodicEnergyDistHist Q x comp q = ‖comp (q.1 + 1)‖ ^ 2 / ‖x‖ ^ 2 := by
  rfl

/-- Equation (59) (`script_RSP.tex:1477-1479`): periodic energy histogram `h_x ∈ ℝ^Q` with `q`-th
entry `‖comp (q + 1)‖ / ‖x‖` for periods `1, ..., Q`. -/
noncomputable def periodicEnergyHist {N : ℕ} (Q : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin Q) :=
  WithLp.toLp 2 fun q : Fin Q ↦ ‖comp (q.1 + 1)‖ / ‖x‖

/-- Unapplied definition lemma for `periodicEnergyHist`. -/
theorem periodicEnergyHist_def {N : ℕ} (Q : ℕ) :
    periodicEnergyHist (N := N) Q = fun x comp ↦
      WithLp.toLp 2 fun q : Fin Q ↦ ‖comp (q.1 + 1)‖ / ‖x‖ := by
  rfl

/-- Coordinate formula for `periodicEnergyHist`. -/
@[simp]
theorem periodicEnergyHist_apply {N : ℕ} (Q : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) (q : Fin Q) :
    periodicEnergyHist Q x comp q = ‖comp (q.1 + 1)‖ / ‖x‖ := by
  rfl

/-- Every coordinate of `periodicEnergyHist` is non-negative. -/
theorem periodicEnergyHist_nonneg {N : ℕ} (Q : ℕ) (x : EuclideanSpace ℝ (Fin N))
    (comp : ℕ → EuclideanSpace ℝ (Fin N)) (q : Fin Q) :
    0 ≤ periodicEnergyHist Q x comp q := by
  rw [periodicEnergyHist_apply]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Squared Hellinger distance `(1 / 2) * ∑ i, (√(hA i) - √(hB i)) ^ 2` between two histograms. -/
noncomputable def hellingerHistogramDist {n : ℕ}
    (hA hB : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (Real.sqrt (hA i) - Real.sqrt (hB i)) ^ 2

/-- Unapplied definition lemma for `hellingerHistogramDist`. -/
theorem hellingerHistogramDist_def {n : ℕ} :
    hellingerHistogramDist (n := n) = fun hA hB ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, (Real.sqrt (hA i) - Real.sqrt (hB i)) ^ 2 := by
  rfl

/-- Evaluation formula for `hellingerHistogramDist`. -/
theorem hellingerHistogramDist_apply {n : ℕ}
    (hA hB : EuclideanSpace ℝ (Fin n)) :
    hellingerHistogramDist hA hB =
      (1 / 2 : ℝ) * ∑ i : Fin n, (Real.sqrt (hA i) - Real.sqrt (hB i)) ^ 2 := by
  rfl

/-- Non-negativity of `hellingerHistogramDist`. -/
theorem hellingerHistogramDist_nonneg {n : ℕ}
    (hA hB : EuclideanSpace ℝ (Fin n)) :
    0 ≤ hellingerHistogramDist hA hB := by
  rw [hellingerHistogramDist_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of `hellingerHistogramDist`. -/
theorem hellingerHistogramDist_comm {n : ℕ}
    (hA hB : EuclideanSpace ℝ (Fin n)) :
    hellingerHistogramDist hA hB = hellingerHistogramDist hB hA := by
  rw [hellingerHistogramDist_apply, hellingerHistogramDist_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `hellingerHistogramDist` vanishes on identical histograms. -/
@[simp]
theorem hellingerHistogramDist_self {n : ℕ}
    (hA : EuclideanSpace ℝ (Fin n)) :
    hellingerHistogramDist hA hA = 0 := by
  simp [hellingerHistogramDist_apply]

/-- Periodic Hellinger distance `(1 / 2) * ‖hx - hy‖ ^ 2` on root-energy histograms
`hx, hy ∈ ℝ^Q`. -/
noncomputable def periodicHellingerDist {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) : ℝ :=
  (1 / 2 : ℝ) * ‖hx - hy‖ ^ 2

/-- Unapplied definition lemma for `periodicHellingerDist`. -/
theorem periodicHellingerDist_def {Q : ℕ} :
    periodicHellingerDist (Q := Q) = fun hx hy ↦ (1 / 2 : ℝ) * ‖hx - hy‖ ^ 2 := by
  rfl

/-- Evaluation formula for `periodicHellingerDist`. -/
theorem periodicHellingerDist_apply {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    periodicHellingerDist hx hy = (1 / 2 : ℝ) * ‖hx - hy‖ ^ 2 := by
  rfl

/-- Equivalence between the histogram Hellinger distance on squared-energy distributions
`periodicEnergyDistHist` and the Euclidean formula `periodicHellingerDist` on root-energy
histograms `periodicEnergyHist` across nonzero signals of possibly distinct lengths `N₁, N₂`. -/
theorem hellingerHistogramDist_periodicEnergyDistHist_eq_periodicHellingerDist
    {N₁ N₂ : ℕ} (Q : ℕ) {x : EuclideanSpace ℝ (Fin N₁)} (hx : x ≠ 0)
    (compX : ℕ → EuclideanSpace ℝ (Fin N₁)) {y : EuclideanSpace ℝ (Fin N₂)} (hy : y ≠ 0)
    (compY : ℕ → EuclideanSpace ℝ (Fin N₂)) :
    hellingerHistogramDist (periodicEnergyDistHist Q x compX)
        (periodicEnergyDistHist Q y compY) =
      periodicHellingerDist (periodicEnergyHist Q x compX)
        (periodicEnergyHist Q y compY) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [hellingerHistogramDist_apply, periodicHellingerDist_apply, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [periodicEnergyDistHist_apply, PiLp.sub_apply, periodicEnergyHist_apply,
    Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hxpos.le,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hypos.le]

/-- Non-negativity of `periodicHellingerDist`. -/
theorem periodicHellingerDist_nonneg {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    0 ≤ periodicHellingerDist hx hy := by
  rw [periodicHellingerDist_apply]
  positivity

/-- Symmetry of `periodicHellingerDist`. -/
theorem periodicHellingerDist_comm {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    periodicHellingerDist hx hy = periodicHellingerDist hy hx := by
  rw [periodicHellingerDist_apply, periodicHellingerDist_apply, norm_sub_rev]

/-- `periodicHellingerDist` vanishes on identical histograms. -/
@[simp]
theorem periodicHellingerDist_self {Q : ℕ}
    (hx : EuclideanSpace ℝ (Fin Q)) :
    periodicHellingerDist hx hx = 0 := by
  simp [periodicHellingerDist_apply]

/-- Cosine Hellinger distance `(1 / 2) * ‖hx - hy‖ ^ 2 / (‖hx‖ * ‖hy‖)`. -/
noncomputable def periodicCosineHellingerDist {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) : ℝ :=
  (1 / 2 : ℝ) * ‖hx - hy‖ ^ 2 / (‖hx‖ * ‖hy‖)

/-- Unapplied definition lemma for `periodicCosineHellingerDist`. -/
theorem periodicCosineHellingerDist_def {Q : ℕ} :
    periodicCosineHellingerDist (Q := Q) = fun hx hy ↦
      (1 / 2 : ℝ) * ‖hx - hy‖ ^ 2 / (‖hx‖ * ‖hy‖) := by
  rfl

/-- Evaluation formula for `periodicCosineHellingerDist`. -/
theorem periodicCosineHellingerDist_apply {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    periodicCosineHellingerDist hx hy =
      (1 / 2 : ℝ) * ‖hx - hy‖ ^ 2 / (‖hx‖ * ‖hy‖) := by
  rfl

/-- Non-negativity of `periodicCosineHellingerDist`. -/
theorem periodicCosineHellingerDist_nonneg {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    0 ≤ periodicCosineHellingerDist hx hy := by
  rw [periodicCosineHellingerDist_apply]
  positivity

/-- Symmetry of `periodicCosineHellingerDist`. -/
theorem periodicCosineHellingerDist_comm {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    periodicCosineHellingerDist hx hy = periodicCosineHellingerDist hy hx := by
  rw [periodicCosineHellingerDist_apply, periodicCosineHellingerDist_apply, norm_sub_rev,
    mul_comm ‖hx‖ ‖hy‖]

/-- `periodicCosineHellingerDist` vanishes on identical nonzero histograms. -/
theorem periodicCosineHellingerDist_self {Q : ℕ}
    {hx : EuclideanSpace ℝ (Fin Q)} (hhx : hx ≠ 0) :
    periodicCosineHellingerDist hx hx = 0 := by
  have hpos : 0 < ‖hx‖ * ‖hx‖ := mul_pos (norm_pos_iff.mpr hhx) (norm_pos_iff.mpr hhx)
  rw [periodicCosineHellingerDist_apply, sub_self, norm_zero]
  field_simp [hpos.ne']
  ring

/-- Equation (62) (`script_RSP.tex:1491-1494`): periodic similarity
`S(hx, hy) = 1 - periodicCosineHellingerDist hx hy`. -/
noncomputable def periodicSimilarity {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) : ℝ :=
  1 - periodicCosineHellingerDist hx hy

/-- Unapplied definition lemma for `periodicSimilarity`. -/
theorem periodicSimilarity_def {Q : ℕ} :
    periodicSimilarity (Q := Q) = fun hx hy ↦ 1 - periodicCosineHellingerDist hx hy := by
  rfl

/-- Evaluation formula for `periodicSimilarity`. -/
theorem periodicSimilarity_apply {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    periodicSimilarity hx hy = 1 - periodicCosineHellingerDist hx hy := by
  rfl

/-- Symmetry of `periodicSimilarity`. -/
theorem periodicSimilarity_comm {Q : ℕ}
    (hx hy : EuclideanSpace ℝ (Fin Q)) :
    periodicSimilarity hx hy = periodicSimilarity hy hx := by
  rw [periodicSimilarity_apply, periodicSimilarity_apply, periodicCosineHellingerDist_comm]

/-- Self-similarity equals `1` for any nonzero histogram. -/
theorem periodicSimilarity_self {Q : ℕ}
    {hx : EuclideanSpace ℝ (Fin Q)} (hhx : hx ≠ 0) :
    periodicSimilarity hx hx = 1 := by
  rw [periodicSimilarity_apply, periodicCosineHellingerDist_self hhx, sub_zero]

/-- When `‖hx‖ = ‖hy‖` and `0 < ‖hx‖`, `periodicSimilarity hx hy` equals the normalized inner
product `⟪hx, hy⟫ / (‖hx‖ * ‖hy‖)`. -/
theorem periodicSimilarity_eq_inner_div_norm_mul_of_norm_eq {Q : ℕ}
    {hx hy : EuclideanSpace ℝ (Fin Q)} (hnorm : ‖hx‖ = ‖hy‖) (hpos : 0 < ‖hx‖) :
    periodicSimilarity hx hy = ⟪hx, hy⟫_ℝ / (‖hx‖ * ‖hy‖) := by
  have hne : ‖hx‖ ≠ 0 := hpos.ne'
  rw [periodicSimilarity_apply, periodicCosineHellingerDist_apply, norm_sub_sq_real, ← hnorm]
  field_simp [hne]
  ring

/-- When two non-negative histograms `hx, hy` have equal positive norm (`‖hx‖ = ‖hy‖` and
`0 < ‖hx‖`, in particular for unit-norm histograms), both `periodicCosineHellingerDist hx hy` and
`periodicSimilarity hx hy` lie in `Set.Icc 0 1`. -/
theorem periodicCosineHellingerDist_mem_Icc_of_norm_eq {Q : ℕ}
    {hx hy : EuclideanSpace ℝ (Fin Q)} (hhx : ∀ i, 0 ≤ hx i) (hhy : ∀ i, 0 ≤ hy i)
    (hnorm : ‖hx‖ = ‖hy‖) (hpos : 0 < ‖hx‖) :
    periodicCosineHellingerDist hx hy ∈ Set.Icc 0 1 ∧
      periodicSimilarity hx hy ∈ Set.Icc 0 1 := by
  have hinner_nonneg : 0 ≤ ⟪hx, hy⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg (hhy i) (hhx i)
  have hprod_pos : 0 < ‖hx‖ * ‖hy‖ := by
    rw [← hnorm]
    exact mul_pos hpos hpos
  have hsim_eq := periodicSimilarity_eq_inner_div_norm_mul_of_norm_eq hnorm hpos
  have hsim_nonneg : 0 ≤ periodicSimilarity hx hy := by
    rw [hsim_eq]
    exact div_nonneg hinner_nonneg hprod_pos.le
  have hcos_nonneg : 0 ≤ periodicCosineHellingerDist hx hy :=
    periodicCosineHellingerDist_nonneg hx hy
  have hcos_le_one : periodicCosineHellingerDist hx hy ≤ 1 := by
    rw [periodicSimilarity_apply] at hsim_nonneg
    linarith
  have hsim_le_one : periodicSimilarity hx hy ≤ 1 := by
    rw [periodicSimilarity_apply]
    linarith
  exact ⟨⟨hcos_nonneg, hcos_le_one⟩, ⟨hsim_nonneg, hsim_le_one⟩⟩

/-- Specialization to `periodicEnergyHist`: whenever two periodic energy histograms have equal
positive norm, their cosine Hellinger distance and periodic similarity both lie in `Set.Icc 0 1`.
-/
theorem periodicCosineHellingerDist_periodicEnergyHist_mem_Icc_of_norm_eq
    {N₁ N₂ : ℕ} (Q : ℕ) (x : EuclideanSpace ℝ (Fin N₁))
    (compX : ℕ → EuclideanSpace ℝ (Fin N₁)) (y : EuclideanSpace ℝ (Fin N₂))
    (compY : ℕ → EuclideanSpace ℝ (Fin N₂))
    (hnorm : ‖periodicEnergyHist Q x compX‖ = ‖periodicEnergyHist Q y compY‖)
    (hpos : 0 < ‖periodicEnergyHist Q x compX‖) :
    periodicCosineHellingerDist (periodicEnergyHist Q x compX)
        (periodicEnergyHist Q y compY) ∈ Set.Icc 0 1 ∧
      periodicSimilarity (periodicEnergyHist Q x compX)
        (periodicEnergyHist Q y compY) ∈ Set.Icc 0 1 :=
  periodicCosineHellingerDist_mem_Icc_of_norm_eq
    (periodicEnergyHist_nonneg Q x compX) (periodicEnergyHist_nonneg Q y compY) hnorm hpos

private lemma ramanujanSubspace_congr_aux {a b N : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) (r : EuclideanSpace ℝ (Fin N)) :
    (ramanujanSubspace a N).starProjection r = (ramanujanSubspace b N).starProjection r := by
  subst hab
  rfl

/-- Genuine signal-level counterexample through `frspPeriodComponent` and `periodicEnergyHist`:
for length-`4` signals `x = (1, 1, 1, 1)` and `y = (5, -1, -3, -1)` at `Q = 2`, `K = 1`
(where `1, 2 ∣ 4`, so FRSP and RSP coincide), `periodicEnergyHist 2 x (frspPeriodComponent 2 1 x) =
(1, 0)` and `periodicEnergyHist 2 y (frspPeriodComponent 2 1 y) = (0, 1 / 3)`, yielding
`periodicCosineHellingerDist hx hy = 5 / 3 > 1` and `periodicSimilarity hx hy = -2 / 3 < 0`. -/
theorem periodicCosineHellingerDist_gt_one_of_unequal_norms :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![5, -1, -3, -1]
    let hx := periodicEnergyHist 2 x (frspPeriodComponent 2 1 x)
    let hy := periodicEnergyHist 2 y (frspPeriodComponent 2 1 y)
    x ≠ 0 ∧ y ≠ 0 ∧
      hx = WithLp.toLp 2 ![1, 0] ∧
      hy = WithLp.toLp 2 ![0, 1 / 3] ∧
      ‖hx‖ = 1 ∧ ‖hy‖ = 1 / 3 ∧
      periodicCosineHellingerDist hx hy = 5 / 3 ∧
      1 < periodicCosineHellingerDist hx hy ∧
      periodicSimilarity hx hy = -2 / 3 ∧
      periodicSimilarity hx hy < 0 := by
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![5, -1, -3, -1]
  let hx := periodicEnergyHist 2 x (frspPeriodComponent 2 1 x)
  let hy := periodicEnergyHist 2 y (frspPeriodComponent 2 1 y)
  have hx_ne : x ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h0
    simp [x] at h
  have hy_ne : y ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) h0
    simp [y] at h
  have hdvd : ∀ q ∈ Finset.Icc 1 2, q ∣ 4 := fun q hq ↦ by
    have h12 : q = 1 ∨ q = 2 := by
      have := Finset.mem_Icc.mp hq
      omega
    rcases h12 with rfl | rfl <;> decide
  have hx_S1 : x ∈ ramanujanSubspace 1 4 := by
    rw [ramanujanSubspace_eq_periodicSubspace_one, mem_periodicSubspace_iff, isPeriodicSignal_iff]
    refine ⟨by omega, fun i hi hi1 ↦ ?_⟩
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi012 with rfl | rfl | rfl <;> norm_num [x]
  have hx_proj1 : (ramanujanSubspace 1 4).starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr hx_S1
  have hx_proj2 : (ramanujanSubspace 2 4).starProjection x = 0 := by
    have horth := isOrtho_ramanujanSubspace_of_dvd_ne (by decide : 2 ∣ 4)
      (by decide : 2 ∣ 2) (by decide : 1 ∣ 2) (by decide : 2 ≠ 1)
    exact (Submodule.starProjection_apply_eq_zero_iff (ramanujanSubspace 2 4)).mpr
      (horth.symm hx_S1)
  have hfrsp_x0 : frspPeriod 2 x 0 = 1 := by
    have hstep := (frsp_eq_rsp_of_lcm_dvd (by omega : 1 ≤ 4) hdvd x 0).1
    rw [hstep, rspPeriod_apply, rspResidual_zero]
    have hmem : rspSelectPeriod 2 x ∈ Finset.Icc 1 2 := rspSelectPeriod_mem 2 x
    have hopt2 := periodicityMetric_le_rspSelectPeriod 2 x 1 (by decide)
    rcases (by have := Finset.mem_Icc.mp hmem; omega :
        rspSelectPeriod 2 x = 1 ∨ rspSelectPeriod 2 x = 2) with heq | heq
    · exact heq
    · rw [ramanujanSubspace_congr_aux heq x, heq, hx_proj2, periodicityMetric_zero_signal,
        hx_proj1, periodicityMetric_eq_of_dvd (by decide : 1 ∣ 4) hx_S1] at hopt2
      have hxnorm : ‖x‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [x]
        norm_num
      linarith
  have hfrsp_x_comp0 : frspComponent 2 x 0 = x := by
    rw [frspComponent_apply, frspResidual_zero,
      ramanujanSubspace_congr_aux hfrsp_x0 x, hx_proj1]
  have hx_norm : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [x]
      norm_num
    nlinarith [norm_nonneg x]
  have hfc_x1 : frspPeriodComponent 2 1 x 1 = x := by
    rw [frspPeriodComponent_apply, Finset.range_one, Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd hfrsp_x0 h), Finset.sum_singleton, hfrsp_x_comp0]
  have hfc_x2 : frspPeriodComponent 2 1 x 2 = 0 := by
    rw [frspPeriodComponent_apply, Finset.range_one, Finset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ by rw [hfrsp_x0] at h; exact absurd h (by decide)),
      Finset.sum_empty]
  have hx_eq : hx = WithLp.toLp 2 ![1, 0] := by
    ext i
    fin_cases i
    · simp only [hx, periodicEnergyHist_apply, zero_add, hfc_x1, hx_norm,
        div_self (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    · simp only [hx, periodicEnergyHist_apply, Nat.reduceAdd, hfc_x2, norm_zero, zero_div]
      norm_num
  let w2 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 1, -1]
  have hw2_mem : w2 ∈ ramanujanSubspace 2 4 := by
    rw [mem_ramanujanSubspace_iff]
    refine ⟨WithLp.toLp 2 ![1, -1], ?_, ?_⟩
    · rw [ramanujanSubspaceBase_def]
      refine ⟨WithLp.toLp 2 ![1 / 2, -1 / 2], ?_⟩
      ext i
      have hc2 : ∀ n : ℤ, ZMod.intRamanujanSum 2 n = if (2 : ℤ) ∣ n then 1 else -1 := by
        intro n
        simpa using intRamanujanSum_prime Nat.prime_two n
      fin_cases i <;>
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hc2] <;>
        norm_num
    · ext i
      fin_cases i <;> simp [periodicExtend_apply, w2]
  have hy_proj1 : (ramanujanSubspace 1 4).starProjection y = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro z hz
    rw [ramanujanSubspace_eq_periodicSubspace_one, mem_periodicSubspace_iff,
      isPeriodicSignal_iff] at hz
    have hz_const : ∀ i : Fin 4, z i = z 0 := by
      intro i
      fin_cases i
      · rfl
      · exact hz.2 0 (by omega) (by omega)
      · exact (hz.2 1 (by omega) (by omega)).trans (hz.2 0 (by omega) (by omega))
      · exact (hz.2 2 (by omega) (by omega)).trans
          ((hz.2 1 (by omega) (by omega)).trans (hz.2 0 (by omega) (by omega)))
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, hz_const]
    have hy_sum : y 0 + y 1 + y 2 + y 3 = 0 := by simp [y]; norm_num
    linear_combination (z 0) * hy_sum
  have hy_proj2 : (ramanujanSubspace 2 4).starProjection y = w2 := by
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw2_mem fun z hz ↦ by
      rw [mem_ramanujanSubspace_iff] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      have hv_sum := sum_eq_zero_of_mem_ramanujanSubspaceBase (by omega : 1 < 2) hv
      rw [Fin.sum_univ_two] at hv_sum
      have hv1 : v 1 = -v 0 := by linarith
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, periodicExtend_apply, w2, y]
      norm_num [hv1]
  have hfrsp_y0 : frspPeriod 2 y 0 = 2 := by
    have hstep := (frsp_eq_rsp_of_lcm_dvd (by omega : 1 ≤ 4) hdvd y 0).1
    rw [hstep, rspPeriod_apply, rspResidual_zero]
    have hmem : rspSelectPeriod 2 y ∈ Finset.Icc 1 2 := rspSelectPeriod_mem 2 y
    have hopt2 := periodicityMetric_le_rspSelectPeriod 2 y 2 (by decide)
    rcases (by have := Finset.mem_Icc.mp hmem; omega :
        rspSelectPeriod 2 y = 1 ∨ rspSelectPeriod 2 y = 2) with heq | heq
    · rw [ramanujanSubspace_congr_aux heq y, heq, hy_proj1, periodicityMetric_zero_signal,
        hy_proj2, periodicityMetric_eq_of_dvd (by decide : 2 ∣ 4) hw2_mem] at hopt2
      have hw2_sq : ‖w2‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [w2]
        norm_num
      linarith
    · exact heq
  have hfrsp_y_comp0 : frspComponent 2 y 0 = w2 := by
    rw [frspComponent_apply, frspResidual_zero,
      ramanujanSubspace_congr_aux hfrsp_y0 y, hy_proj2]
  have hy_norm : ‖y‖ = 6 := by
    have hsq : ‖y‖ ^ 2 = 36 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [y]
      norm_num
    nlinarith [norm_nonneg y]
  have hw2_norm : ‖w2‖ = 2 := by
    have hsq : ‖w2‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [w2]
      norm_num
    nlinarith [norm_nonneg w2]
  have hfc_y1 : frspPeriodComponent 2 1 y 1 = 0 := by
    rw [frspPeriodComponent_apply, Finset.range_one, Finset.filter_singleton,
      ite_eq_right_iff.mpr (fun h ↦ by rw [hfrsp_y0] at h; exact absurd h (by decide)),
      Finset.sum_empty]
  have hfc_y2 : frspPeriodComponent 2 1 y 2 = w2 := by
    rw [frspPeriodComponent_apply, Finset.range_one, Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd hfrsp_y0 h), Finset.sum_singleton, hfrsp_y_comp0]
  have hy_eq : hy = WithLp.toLp 2 ![0, 1 / 3] := by
    ext i
    fin_cases i
    · simp only [hy, periodicEnergyHist_apply, zero_add, hfc_y1, norm_zero, zero_div]
      norm_num
    · simp only [hy, periodicEnergyHist_apply, Nat.reduceAdd, hfc_y2, hw2_norm, hy_norm]
      norm_num
  have hx_hnorm : ‖hx‖ = 1 := by
    rw [hx_eq]
    have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))]
  have hy_hnorm : ‖hy‖ = 1 / 3 := by
    rw [hy_eq]
    have hsq : ‖WithLp.toLp 2 (![0, 1 / 3] : Fin 2 → ℝ)‖ ^ 2 = 1 / 9 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (![0, 1 / 3] : Fin 2 → ℝ))]
  have hdiff_sq : ‖hx - hy‖ ^ 2 = 10 / 9 := by
    rw [hx_eq, hy_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    norm_num
  have hcos : periodicCosineHellingerDist hx hy = 5 / 3 := by
    rw [periodicCosineHellingerDist_apply, hdiff_sq, hx_hnorm, hy_hnorm]
    norm_num
  have hsim : periodicSimilarity hx hy = -2 / 3 := by
    rw [periodicSimilarity_apply, hcos]
    norm_num
  exact ⟨hx_ne, hy_ne, hx_eq, hy_eq, hx_hnorm, hy_hnorm, hcos, by linarith, hsim, by linarith⟩

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate divisor-regime witness for Fast Ramanujan Subspace Pursuit (`Q = 4`, `N = 12`,
where every `q ∈ Finset.Icc 1 4` divides `12`, while `12 > totientSum 4 = 6`): a mixed signal
`x ∈ ramanujanSubspace 3 12 ⊔ ramanujanSubspace 4 12` satisfies exact FRSP–RSP equivalence,
finite-step projection reconstruction, and unconditional vector and energy `HasSum` identities. -/
theorem intendedDomain_frsp_lcm_witness :
    let x : EuclideanSpace ℝ (Fin 12) :=
      periodicExtend 3 12 (WithLp.toLp 2 ![1, -1, 0]) +
        periodicExtend 4 12 (WithLp.toLp 2 ![1, 0, -1, 0])
    (∀ q ∈ Finset.Icc 1 4, q ∣ 12) ∧
      totientSum 4 < 12 ∧
      x ≠ 0 ∧
      x ∈ ⨆ q : Finset.Icc 1 4, ramanujanSubspace q.1 12 ∧
      HasSum (frspComponent 4 x) x ∧
      HasSum (fun k ↦ ‖frspComponent 4 x k‖ ^ 2) (‖x‖ ^ 2) := by
  let v₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let u₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 3, -1 / 3, 0]
  let v₄ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, -1, 0]
  let u₄ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 0, 0, 0]
  let x : EuclideanSpace ℝ (Fin 12) := periodicExtend 3 12 v₃ + periodicExtend 4 12 v₄
  have hc3 : ∀ n : ℤ, ZMod.intRamanujanSum 3 n = if (3 : ℤ) ∣ n then 2 else -1 :=
    fun n ↦ by simpa using intRamanujanSum_prime Nat.prime_three n
  have hc4 : ∀ n : ℤ, ZMod.intRamanujanSum 4 n =
      if ¬ (2 : ℤ) ∣ n then 0 else if ¬ (4 : ℤ) ∣ n then -2 else 2 :=
    fun n ↦ by simpa using intRamanujanSum_prime_pow Nat.prime_two (by omega : 1 ≤ 2) n
  have hv₃ : v₃ ∈ ramanujanSubspaceBase 3 := by
    rw [ramanujanSubspaceBase_def]
    refine ⟨u₃, ?_⟩
    ext i
    fin_cases i <;>
      simp [v₃, u₃, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, ramanujanMatrix_apply, hc3] <;>
      norm_num
  have hv₄ : v₄ ∈ ramanujanSubspaceBase 4 := by
    rw [ramanujanSubspaceBase_def]
    refine ⟨u₄, ?_⟩
    ext i
    fin_cases i <;>
      simp [v₄, u₄, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, ramanujanMatrix_apply, hc4]
  have hx_mem : x ∈ ⨆ q : Finset.Icc 1 4, ramanujanSubspace q.1 12 := by
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_iSup_of_mem ⟨3, by decide⟩
        (mem_ramanujanSubspace_iff.mpr ⟨v₃, hv₃, rfl⟩)
    · exact Submodule.mem_iSup_of_mem ⟨4, by decide⟩
        (mem_ramanujanSubspace_iff.mpr ⟨v₄, hv₄, rfl⟩)
  have hx_ne : x ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 12) ↦ z 0) h0
    simp [x, v₃, v₄, periodicExtend_apply] at h
  have hdvd : ∀ q ∈ Finset.Icc 1 4, q ∣ 12 := by decide
  have htot : totientSum 4 < 12 := by
    rw [totientSum_apply]
    decide
  exact ⟨hdvd, htot, hx_ne, hx_mem,
    frsp_hasSum_of_mem_iSup_of_lcm_dvd (by omega : 1 ≤ 12) hdvd hx_mem,
    frsp_energy_hasSum_of_mem_iSup_of_lcm_dvd (by omega : 1 ≤ 12) hdvd hx_mem⟩

/-- Concrete non-degenerate multi-period witness for Ramanujan Subspace Pursuit at signal length
`N = 6` and maximum period `Q = 4`, where `totientSum 4 = 6`, `4 ∤ 6` (so non-divisor periods are
genuinely active), and `x = (2, -1, -1, 1, 0, 0)` mixes nonzero components from
`ramanujanSubspace 3 6` and `ramanujanSubspace 4 6` while admitting unconditional RSP signal and
energy decompositions. -/
theorem intendedDomain_rsp_witness :
    let x : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![2, -1, -1, 1, 0, 0]
    totientSum 4 = 6 ∧
      ¬ (4 ∣ 6) ∧
      x ≠ 0 ∧
      ¬ IsPeriodicSignal 3 x ∧
      ¬ IsPeriodicSignal 4 x ∧
      x ∈ ramanujanSubspace 3 6 ⊔ ramanujanSubspace 4 6 ∧
      HasSum (rspComponent 4 x) x ∧
      HasSum (fun k ↦ ‖rspComponent 4 x k‖ ^ 2) (‖x‖ ^ 2) := by
  let x : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![2, -1, -1, 1, 0, 0]
  let v₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let u₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 3, -1 / 3, 0]
  let v₄ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, -1, 0]
  let u₄ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, 0, 0, 0]
  have htot : totientSum 4 = 6 := by
    rw [totientSum_apply]
    decide
  have hPhi : 6 ≤ totientSum 4 := by omega
  have hx_ne : x ≠ 0 := by
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 0) h0
    simp [x] at h
  have hnot3 : ¬ IsPeriodicSignal 3 x := by
    rw [isPeriodicSignal_iff]
    rintro ⟨_, hper⟩
    have h := hper 0 (by omega) (by omega)
    simp [x] at h
  have hnot4 : ¬ IsPeriodicSignal 4 x := by
    rw [isPeriodicSignal_iff]
    rintro ⟨_, hper⟩
    have h := hper 0 (by omega) (by omega)
    simp [x] at h
  have hc3 : ∀ n : ℤ, ZMod.intRamanujanSum 3 n = if (3 : ℤ) ∣ n then 2 else -1 :=
    fun n ↦ by simpa using intRamanujanSum_prime Nat.prime_three n
  have hc4 : ∀ n : ℤ, ZMod.intRamanujanSum 4 n =
      if ¬ (2 : ℤ) ∣ n then 0 else if ¬ (4 : ℤ) ∣ n then -2 else 2 :=
    fun n ↦ by simpa using intRamanujanSum_prime_pow Nat.prime_two (by omega : 1 ≤ 2) n
  have hv₃ : v₃ ∈ ramanujanSubspaceBase 3 := by
    rw [ramanujanSubspaceBase_def]
    refine ⟨u₃, ?_⟩
    ext i
    fin_cases i <;>
      simp [v₃, u₃, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, ramanujanMatrix_apply, hc3] <;>
      norm_num
  have hv₄ : v₄ ∈ ramanujanSubspaceBase 4 := by
    rw [ramanujanSubspaceBase_def]
    refine ⟨u₄, ?_⟩
    ext i
    fin_cases i <;>
      simp [v₄, u₄, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, ramanujanMatrix_apply, hc4]
  have hx₃_mem : periodicExtend 3 6 v₃ ∈ ramanujanSubspace 3 6 :=
    mem_ramanujanSubspace_iff.mpr ⟨v₃, hv₃, rfl⟩
  have hx₄_mem : periodicExtend 4 6 v₄ ∈ ramanujanSubspace 4 6 :=
    mem_ramanujanSubspace_iff.mpr ⟨v₄, hv₄, rfl⟩
  have hx_sum : x = periodicExtend 3 6 v₃ + periodicExtend 4 6 v₄ := by
    ext i
    (fin_cases i <;> simp [x, v₃, v₄, periodicExtend_apply]); norm_num
  have hx_sup : x ∈ ramanujanSubspace 3 6 ⊔ ramanujanSubspace 4 6 := by
    rw [hx_sum]
    exact Submodule.add_mem_sup hx₃_mem hx₄_mem
  exact ⟨htot, by decide, hx_ne, hnot3, hnot4, hx_sup,
    rsp_hasSum hPhi x, rsp_energy_hasSum hPhi x⟩

/-! ### Three-period synthetic evaluation signal -/

/-- Pure discrete cosine signal of period `q` and length `N`, with `n`-th sample
`cos (2 * π * n / q)`. -/
noncomputable def cosSignal (q N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦ Real.cos (2 * Real.pi * (n.1 : ℝ) / (q : ℝ))

/-- Unapplied definition lemma for `cosSignal`. -/
theorem cosSignal_def (q N : ℕ) :
    cosSignal q N = WithLp.toLp 2 fun n : Fin N ↦
      Real.cos (2 * Real.pi * (n.1 : ℝ) / (q : ℝ)) := by
  rfl

/-- Coordinate formula for `cosSignal`. -/
@[simp]
theorem cosSignal_apply (q N : ℕ) (n : Fin N) :
    cosSignal q N n = Real.cos (2 * Real.pi * (n.1 : ℝ) / (q : ℝ)) := by
  rfl

private lemma stdAddChar_natCast_re (q : ℕ) [NeZero q] (m : ℕ) :
    (ZMod.stdAddChar (m : ZMod q)).re = Real.cos (2 * Real.pi * (m : ℝ) / (q : ℝ)) := by
  have hz : (m : ZMod q) = ((m : ℤ) : ZMod q) := by simp
  rw [hz, ZMod.stdAddChar_coe]
  have hexp :
      (2 : ℂ) * ↑Real.pi * Complex.I * ↑(m : ℤ) / ↑q =
        (((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma sum_intRamanujanSum_mul_stdAddChar_nat (q : ℕ) [NeZero q] (i : ℕ) :
    ∑ j : Fin q,
        (ZMod.intRamanujanSum q ((i : ℤ) - (j.1 : ℤ)) : ℂ) * ZMod.stdAddChar (j.1 : ZMod q) =
      (q : ℂ) * ZMod.stdAddChar (i : ZMod q) := by
  have hbij :
      ∑ j : Fin q,
          (ZMod.intRamanujanSum q ((i : ℤ) - (j.1 : ℤ)) : ℂ) * ZMod.stdAddChar (j.1 : ZMod q) =
        ∑ z : ZMod q, ZMod.ramanujanSum q ((i : ZMod q) - z) * ZMod.stdAddChar z := by
    refine Fintype.sum_bijective (fun j : Fin q ↦ (j.1 : ZMod q))
      ⟨fun a b hab ↦ Fin.ext (by
          have h1 := congrArg ZMod.val hab
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, ZMod.val_natCast,
            Nat.mod_eq_of_lt b.2] at h1),
       fun z ↦ ⟨⟨z.val, ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩⟩ _ _ fun j ↦ ?_
    rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum q]
    push_cast
    rfl
  rw [hbij]
  have hexpand : ∀ z : ZMod q,
      ZMod.ramanujanSum q ((i : ZMod q) - z) * ZMod.stdAddChar z =
        ∑ v : (ZMod q)ˣ,
          ZMod.stdAddChar ((i : ZMod q) * (v : ZMod q)) *
            ZMod.stdAddChar (z * ((1 : ZMod q) - (v : ZMod q))) := by
    intro z
    rw [ZMod.ramanujanSum_eq_sum_units, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm, Finset.sum_eq_single (1 : (ZMod q)ˣ)]
  · simp [AddChar.map_zero_eq_one, mul_comm]
  · intro v _ hv1
    rw [← Finset.mul_sum]
    have hsub : (1 : ZMod q) - (v : ZMod q) ≠ 0 := by
      refine sub_ne_zero.mpr fun h1 ↦ hv1 ?_
      ext
      exact h1.symm
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
      ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    simp
  · exact fun h1 ↦ absurd (Finset.mem_univ _) h1

/-- Every discrete cosine signal `cosSignal q N` (`q ≥ 1`) belongs to `ramanujanSubspace q N`. -/
theorem cosSignal_mem_ramanujanSubspace (q N : ℕ) [NeZero q] :
    cosSignal q N ∈ ramanujanSubspace q N := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [mem_ramanujanSubspace_iff]
  refine ⟨cosSignal q q, ?_, ?_⟩
  · rw [ramanujanSubspaceBase_eq_range_proj q]
    refine ⟨cosSignal q q, ?_⟩
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      ramanujanProjMatrix_apply, ramanujanMatrix_apply_int, cosSignal_apply]
    have hre := congrArg Complex.re (sum_intRamanujanSum_mul_stdAddChar_nat q i.1)
    simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
      sub_zero, Complex.natCast_re, Complex.natCast_im, stdAddChar_natCast_re] at hre
    have hdiv :
        (∑ x : Fin q,
            (ZMod.intRamanujanSum q ((i.1 : ℤ) - (x.1 : ℤ)) : ℝ) / (q : ℝ) *
              Real.cos (2 * Real.pi * (x.1 : ℝ) / (q : ℝ))) =
          (1 / (q : ℝ)) *
            ∑ x : Fin q,
              (ZMod.intRamanujanSum q ((i.1 : ℤ) - (x.1 : ℤ)) : ℝ) *
                Real.cos (2 * Real.pi * (x.1 : ℝ) / (q : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hdiv, hre]
    field_simp [hq0]
  · ext n
    rw [periodicExtend_apply, cosSignal_apply, cosSignal_apply,
      ← stdAddChar_natCast_re q (n.1 % q), ← stdAddChar_natCast_re q n.1, ZMod.natCast_mod]

/-- Section 6.1, Equation (63) (`script_RSP.tex:1533-1537`): synthetic three-period evaluation
signal of length `N = 3060` with periods `17`, `36`, and `45`:
`x[n] = cos(2π n / 17) + cos(2π n / 36) + cos(2π n / 45)`. -/
noncomputable def threePeriodSignal : EuclideanSpace ℝ (Fin 3060) :=
  cosSignal 17 3060 + cosSignal 36 3060 + cosSignal 45 3060

/-- Unapplied definition lemma for `threePeriodSignal`. -/
theorem threePeriodSignal_def :
    threePeriodSignal = cosSignal 17 3060 + cosSignal 36 3060 + cosSignal 45 3060 := by
  rfl

/-- Sample evaluation formula for `threePeriodSignal`. -/
@[simp]
theorem threePeriodSignal_apply (n : Fin 3060) :
    threePeriodSignal n =
      Real.cos (2 * Real.pi * (n.1 : ℝ) / 17) +
        Real.cos (2 * Real.pi * (n.1 : ℝ) / 36) +
        Real.cos (2 * Real.pi * (n.1 : ℝ) / 45) := by
  simp [threePeriodSignal_def]

/-- `threePeriodSignal` lies in the sum of the Ramanujan subspaces for periods `17`, `36`, and
`45`. -/
theorem threePeriodSignal_mem_sup :
    threePeriodSignal ∈
      ramanujanSubspace 17 3060 ⊔ ramanujanSubspace 36 3060 ⊔ ramanujanSubspace 45 3060 := by
  rw [threePeriodSignal_def]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup
      (cosSignal_mem_ramanujanSubspace 17 3060)
      (cosSignal_mem_ramanujanSubspace 36 3060))
    (cosSignal_mem_ramanujanSubspace 45 3060)

/-- `threePeriodSignal` is nonzero (`threePeriodSignal 0 = 3`). -/
theorem threePeriodSignal_ne_zero : threePeriodSignal ≠ 0 := by
  intro h0
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3060) ↦ z 0) h0
  simp [threePeriodSignal_apply] at h
  norm_num at h

/-- Exact divisor-subspace recovery for `threePeriodSignal`: for every divisor `d ∣ 3060`, the
orthogonal projection onto `ramanujanSubspace d 3060` recovers `cosSignal 17 3060` at `d = 17`,
`cosSignal 36 3060` at `d = 36`, `cosSignal 45 3060` at `d = 45`, and `0` at every other divisor.
-/
theorem starProjection_threePeriodSignal_of_dvd {d : ℕ} [NeZero d] (hd : d ∣ 3060) :
    (ramanujanSubspace d 3060).starProjection threePeriodSignal =
      if d = 17 then cosSignal 17 3060
      else if d = 36 then cosSignal 36 3060
      else if d = 45 then cosSignal 45 3060
      else 0 := by
  have hproj_eq_zero : ∀ {q : ℕ} [NeZero q], q ∣ 3060 → d ≠ q →
      ∀ {u : EuclideanSpace ℝ (Fin 3060)}, u ∈ ramanujanSubspace q 3060 →
        (ramanujanSubspace d 3060).starProjection u = 0 := by
    intro q _ hq hdq u hu
    have hcomp := Submodule.starProjection_comp_starProjection_eq_zero_iff.mpr
      (isOrtho_ramanujanSubspace_of_dvd_ne (dvd_refl 3060) hd hq hdq)
    rw [← Submodule.starProjection_eq_self_iff.mpr hu]
    exact DFunLike.congr_fun hcomp u
  have h17_mem : cosSignal 17 3060 ∈ ramanujanSubspace 17 3060 :=
    cosSignal_mem_ramanujanSubspace 17 3060
  have h36_mem : cosSignal 36 3060 ∈ ramanujanSubspace 36 3060 :=
    cosSignal_mem_ramanujanSubspace 36 3060
  have h45_mem : cosSignal 45 3060 ∈ ramanujanSubspace 45 3060 :=
    cosSignal_mem_ramanujanSubspace 45 3060
  have hd17 : 17 ∣ 3060 := by decide
  have hd36 : 36 ∣ 3060 := by decide
  have hd45 : 45 ∣ 3060 := by decide
  rw [threePeriodSignal_def, map_add, map_add]
  by_cases h17 : d = 17
  · subst d
    simp only [↓reduceIte, Submodule.starProjection_eq_self_iff.mpr h17_mem,
      hproj_eq_zero hd36 (by decide) h36_mem, hproj_eq_zero hd45 (by decide) h45_mem, add_zero]
  · simp only [h17, ↓reduceIte]
    by_cases h36 : d = 36
    · subst d
      simp only [↓reduceIte, hproj_eq_zero hd17 (by decide) h17_mem,
        Submodule.starProjection_eq_self_iff.mpr h36_mem,
        hproj_eq_zero hd45 (by decide) h45_mem, zero_add, add_zero]
    · simp only [h36, ↓reduceIte]
      by_cases h45 : d = 45
      · subst d
        simp only [↓reduceIte, hproj_eq_zero hd17 (by decide) h17_mem,
          hproj_eq_zero hd36 (by decide) h36_mem,
          Submodule.starProjection_eq_self_iff.mpr h45_mem, zero_add]
      · simp only [h45, ↓reduceIte, hproj_eq_zero hd17 h17 h17_mem,
          hproj_eq_zero hd36 h36 h36_mem, hproj_eq_zero hd45 h45 h45_mem, add_zero]

end Papers.arxiv_1512_08112
