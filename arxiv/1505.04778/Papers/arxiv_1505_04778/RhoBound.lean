/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Iguchi, Dustin G. Mixon, Jesse
   Peterson, Soledad Villar, "On the tightness of an SDP relaxation of k-means",
   arXiv:1505.04778 (v1), https://arxiv.org/abs/1505.04778. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
module

public import Papers.arxiv_1505_04778.Defs
public import Papers.arxiv_1505_04778.Certificate
public import Papers.arxiv_1505_04778.Concentration

/-!
# Margin Normalization Bound and Literal-Claim Counterexamples (Section 4, Lemmas 12 & 14)

Formalization of Lemma 14: the repaired high-probability lower bound
on `\rho_{(a,b)}`, its `2 n^2 \Delta` consequence used in Theorem 2, a formal counterexample
refuting the printed inequality `2 n^2 \Delta_{ab}^2 - C n^2 \epsilon`, and a sharpness
counterexample for Lemma 12 when `0 < \Delta < 1`, from
Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, and Soledad Villar,
*On the tightness of an SDP relaxation of $k$-means* (`arXiv:1505.04778v1`), proved under
standard Lean axioms.

## Main declarations

- `bound_on_rho_repaired`: uniform high-probability lower bound
  `\rho_{(a,b)} \ge n^2 (\Delta_{ab}^2 - \Delta^2 + 2\Delta) - C n^2 \varepsilon` with `C`
  independent of `\varepsilon`.
- `bound_on_rho_two_mul_minDist`: deduced uniform lower bound
  `\rho_{(a,b)} \ge 2 n^2 \Delta - C n^2 \varepsilon`.
- `lemma_bound_on_rho_literal_false_counterexample`: probability-1 counterexample refuting the
  printed statement `\rho_{(a,b)} \ge 2 n^2 \Delta_{ab}^2 - C n^2 \varepsilon` for all `n \ge 1`
  even under the separation condition of Theorem 2.
- `lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one`: high-probability sharpness
  counterexample for Lemma 12 showing that without `1 \le \Delta`,
  the literal lower bound `z \ge n \Delta (\Delta - 2) + C n \varepsilon` with `C` independent of
  `\varepsilon > 0` fails with probability tending to `1`.

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Lemma 12:
    `lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one`.
  - Lemma 14 (`\label{lemma.bound on rho}`, Eq. (28)): `bound_on_rho_repaired`,
    `bound_on_rho_two_mul_minDist`, `lemma_bound_on_rho_literal_false_counterexample`.

## Formalization notes

- In Lemma 12 (`\label{lemma.bound on rhs}`, `arXiv:1505.04778v1`, lines 709–721), minimizing
  `t \mapsto t^2 - 2t` over pairwise center distances `t = \Delta_{ab} \ge \Delta` at `t = \Delta`
  requires `1 \le \Delta`; `lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one` witnesses
  that the uniform bound fails with probability tending to `1` for a configuration with
  `0 < \Delta < 1`.
- In Lemma 14 (`\label{lemma.bound on rho}`, `arXiv:1505.04778v1`, lines 847–859), substituting the
  upper bound on `z` into Eq. (28) (`\rho_{(a,b)} = 1^\top M^{(a,b)} 1 - n z`) combines
  `n^2 \Delta_{ab}^2` with `-n^2 (\Delta^2 - 2\Delta)` to give
  `n^2 (\Delta_{ab}^2 - \Delta^2 + 2\Delta) \ge 2 n^2 \Delta` rather than the printed
  `2 n^2 \Delta_{ab}^2`; `bound_on_rho_repaired` proves the corrected inequality,
  `bound_on_rho_two_mul_minDist` deduces the `2 n^2 \Delta` bound used in Theorem 2, and
  `lemma_bound_on_rho_literal_false_counterexample` refutes the printed bound.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_1505_04778

/-! ### 1. Probability and Block-Slack Helpers -/

section Helpers

private lemma prob_measureReal_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (_hP : IsProbabilityMeasure P) {A B : Set Ω} (h : A ⊆ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (by simp) (measure_mono h)

private lemma prob_measureReal_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (_hP : IsProbabilityMeasure P) (A B : Set Ω) : P.real (A ∪ B) ≤ P.real A + P.real B := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (by simp) (by simp)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (measure_union_le A B)

private lemma exp_tail_add {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ∃ a > 0, ∃ b > 0, ∀ n : ℕ,
      a₁ * Real.exp (-b₁ * (n : ℝ)) + a₂ * Real.exp (-b₂ * (n : ℝ)) ≤
        a * Real.exp (-b * (n : ℝ)) := by
  refine ⟨a₁ + a₂, add_pos ha₁ ha₂, min b₁ b₂, lt_min hb₁ hb₂, fun n ↦ ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : Real.exp (-b₁ * (n : ℝ)) ≤ Real.exp (-min b₁ b₂ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left b₁ b₂])
  have h2 : Real.exp (-b₂ * (n : ℝ)) ≤ Real.exp (-min b₁ b₂ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right b₁ b₂])
  nlinarith

private lemma ae_ball_norm_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k m n : ℕ} {D : Measure (EuclideanSpace ℝ (Fin m))}
    {r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hr : IsStochasticBallSample P D r) :
    ∀ᵐ ω ∂P, ∀ (a : Fin k) (i : Fin n), ‖r a i ω‖ ≤ 1 := by
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨_, hD, hmeas, hmap, _⟩
  have hae_D := (isStochasticBallLaw_def D).mp hD |>.2.1
  have hae_ai (p : Fin k × Fin n) : ∀ᵐ ω ∂P, ‖r p.1 p.2 ω‖ ≤ 1 := by
    rw [← hmap p.1 p.2] at hae_D
    exact ae_of_ae_map (hmeas p.1 p.2).aemeasurable hae_D
  filter_upwards [ae_all_iff.mpr hae_ai] with ω hω a i using hω (a, i)

private lemma certificateRho_eq_sum_sub_mul_certificateZ {k n : ℕ} (hn : 1 ≤ n)
    (Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ)
    (a b : Fin k) :
    certificateRho Dmat a b =
      (onesVec (Fin n) ⬝ᵥ (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n))) -
        (n : ℝ) * certificateZ Dmat := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : ((n : ℝ) + (n : ℝ)) / (2 * (n : ℝ)) = 1 := by field_simp [hn_ne]; ring
  rw [certificateRho_def]
  simp only [dotProduct, certificateVec_apply, onesVec_apply, mul_one, one_mul, hratio,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma blockSlackMatrix_sum_eq_half_sum_diffs {k n : ℕ} (hn : 1 ≤ n)
    {Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ} (hD : Dmat.IsSymm)
    (a b : Fin k) :
    onesVec (Fin n) ⬝ᵥ (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)) =
      (1 / 2 : ℝ) * ((onesVec (Fin n) ⬝ᵥ (blockOf Dmat a b *ᵥ onesVec (Fin n))) -
        (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n)))) +
      (1 / 2 : ℝ) * ((onesVec (Fin n) ⬝ᵥ (blockOf Dmat b a *ᵥ onesVec (Fin n))) -
        (onesVec (Fin n) ⬝ᵥ (blockOf Dmat b b *ᵥ onesVec (Fin n)))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsym_sum :
      onesVec (Fin n) ⬝ᵥ (blockOf Dmat a b *ᵥ onesVec (Fin n)) =
        onesVec (Fin n) ⬝ᵥ (blockOf Dmat b a *ᵥ onesVec (Fin n)) := by
    simp only [dotProduct, Matrix.mulVec, blockOf_apply, onesVec_apply, mul_one, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact hD.apply ⟨b, j⟩ ⟨a, i⟩
  simp only [dotProduct, Matrix.mulVec, blockOf_apply, blockSlackMatrix_apply, onesVec_apply,
    mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, blockOf_apply, onesVec_apply, mul_one, one_mul] at hsym_sum
  rw [← hsym_sum]
  field_simp [hn_ne]
  ring

private lemma blockSlackMatrix_row_sum_eq {k n : ℕ} (hn : 1 ≤ n)
    (Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ)
    (a b : Fin k) (i : Fin n) :
    (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)) i =
      ((blockOf Dmat a b *ᵥ onesVec (Fin n)) i -
        (blockOf Dmat a a *ᵥ onesVec (Fin n)) i) +
      (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n))) -
        (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat b b *ᵥ onesVec (Fin n)))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mulVec, dotProduct, blockOf_apply, blockSlackMatrix_apply, onesVec_apply,
    mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]
  ring

private lemma certificateZ_le_row_sum {k n : ℕ} (hn : 1 ≤ n)
    (Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ)
    {c d : Fin k} (hcd : c ≠ d) (i : Fin n) :
    certificateZ Dmat ≤ (blockOf (blockSlackMatrix Dmat) c d *ᵥ onesVec (Fin n)) i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : 2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 := by field_simp [hn_ne]; ring
  rw [certificateZ_def]
  dsimp only
  let S := Finset.univ.filter fun p : Σ _a : Fin k, Σ _b : Fin k, Fin n ↦ p.1 ≠ p.2.1
  have hmem : (⟨c, d, i⟩ : Σ _a : Fin k, Σ _b : Fin k, Fin n) ∈ S := by simp [S, hcd]
  have hS : S.Nonempty := ⟨⟨c, d, i⟩, hmem⟩
  split_ifs with h
  · calc S.inf' h (fun p ↦
          (2 * (n : ℝ) / ((n : ℝ) + (n : ℝ))) *
            (blockOf (blockSlackMatrix Dmat) p.1 p.2.1 *ᵥ onesVec (Fin n)) p.2.2)
        ≤ (2 * (n : ℝ) / ((n : ℝ) + (n : ℝ))) *
            (blockOf (blockSlackMatrix Dmat) c d *ᵥ onesVec (Fin n)) i :=
          Finset.inf'_le _ hmem
      _ = (blockOf (blockSlackMatrix Dmat) c d *ᵥ onesVec (Fin n)) i := by rw [hratio, one_mul]
  · exact (h hS).elim

private lemma exists_minCenterDist_pair {k m : ℕ} (hk : 2 ≤ k)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) :
    ∃ c d : Fin k, c ≠ d ∧ ‖γ c - γ d‖ = minCenterDist γ := by
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs, Fin.ext_iff]⟩
  obtain ⟨p, hp, hmin⟩ :=
    Finset.exists_mem_eq_inf' hpairs_ne (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖)
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  rw [minCenterDist_def]
  dsimp only
  split_ifs with h
  · exact hmin.symm
  · exact (h hpairs_ne).elim

end Helpers

/-! ### 2. Repaired Margin Bounds (Lemma 14) -/

section RepairedLemma14

/-- Repaired uniform high-probability lower bound on `\rho_{(a,b)}` under the stochastic ball
model (Lemma 14): `\rho_{(a,b)} \ge n^2 (\Delta_{ab}^2 - \Delta^2 + 2\Delta) - C n^2 \varepsilon`
with `C` independent of `\varepsilon`. -/
theorem bound_on_rho_repaired {k m : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (hΔ : 0 < minCenterDist γ)
    {a b : Fin k} (hab : a ≠ b) :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
        IsStochasticBallSample P D r →
        P.real {ω |
          certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b <
            (n : ℝ) ^ 2 * (‖γ a - γ b‖ ^ 2 - minCenterDist γ ^ 2 + 2 * minCenterDist γ) -
              C * (n : ℝ) ^ 2 * ε} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  let _ := hab
  let C : ℝ := 17 + 3 * ‖γ a - γ b‖ + minCenterDist γ
  refine ⟨C, fun {ε} hε ↦ ?_⟩
  obtain ⟨c, d, hcd, hΔ_cd⟩ := exists_minCenterDist_pair hk γ
  let mid_cd : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • (γ c + γ d)
  let u : EuclideanSpace ℝ (Fin m) := γ c - mid_cd
  have hu_half : u = (1 / 2 : ℝ) • (γ c - γ d) := by dsimp [u, mid_cd]; module
  have hu_norm : ‖u‖ = minCenterDist γ / 2 := by
    rw [hu_half, norm_smul, Real.norm_of_nonneg (by positivity), hΔ_cd]; ring
  have hu_ne : u ≠ 0 := by
    rw [← norm_pos_iff, hu_norm]; positivity
  obtain ⟨p₀, hp₀_pos, hp₀_le⟩ :=
    exists_prob_inner_le_neg_sub_of_isStochasticBallLaw hm hD hu_ne (ε := ε / 4) (by positivity)
  obtain ⟨c₁_10a, hc₁_10a, c₂_10a, hc₂_10a, havg_ab⟩ :=
    difference_of_average_distances_bound hm hD γ a b hε
  obtain ⟨c₁_10b, hc₁_10b, c₂_10b, hc₂_10b, havg_ba⟩ :=
    difference_of_average_distances_bound hm hD γ b a hε
  obtain ⟨c₁_8, hc₁_8, c₂_8, hc₂_8, hrem_cd⟩ :=
    difference_of_distances_remainder_bound hm hD γ c d hε
  obtain ⟨c₁_9c, hc₁_9c, c₂_9c, hc₂_9c, hwin_c⟩ :=
    within_cluster_distances_bound hm hD γ c hε
  obtain ⟨c₁_9d, hc₁_9d, c₂_9d, hc₂_9d, hwin_d⟩ :=
    within_cluster_distances_bound hm hD γ d hε
  obtain ⟨c₁_12, hc₁_12, c₂_12, hc₂_12, ht12⟩ :=
    exp_tail_add hc₁_10a hc₂_10a hc₁_10b hc₂_10b
  obtain ⟨c₁_34, hc₁_34, c₂_34, hc₂_34, ht34⟩ :=
    exp_tail_add hc₁_8 hc₂_8 hc₁_9c hc₂_9c
  obtain ⟨c₁_1234, hc₁_1234, c₂_1234, hc₂_1234, ht1234⟩ :=
    exp_tail_add hc₁_12 hc₂_12 hc₁_34 hc₂_34
  obtain ⟨c₁_5, hc₁_5, c₂_5, hc₂_5, ht5⟩ :=
    exp_tail_add hc₁_1234 hc₂_1234 hc₁_9d hc₂_9d
  obtain ⟨c₁, hc₁, c₂, hc₂, ht_all⟩ :=
    exp_tail_add hc₁_5 hc₂_5 zero_lt_one hp₀_pos
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn Ω _ P r hr ↦ ?_⟩
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, hmap_r, hindep_r⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ := ∫ y, ‖y‖ ^ 2 ∂D
  let E₁ := {ω | (onesVec (Fin n) ⬝ᵥ
    (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a b *ᵥ onesVec (Fin n))) -
    (onesVec (Fin n) ⬝ᵥ
    (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) <
    (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 - (6 + 3 * ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε}
  let E₂ := {ω | (onesVec (Fin n) ⬝ᵥ
    (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) b a *ᵥ onesVec (Fin n))) -
    (onesVec (Fin n) ⬝ᵥ
    (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) b b *ᵥ onesVec (Fin n))) <
    (n : ℝ) ^ 2 * ‖γ b - γ a‖ ^ 2 - (6 + 3 * ‖γ b - γ a‖) * (n : ℝ) ^ 2 * ε}
  let E₃ := {ω | ∃ i : Fin n, (6 + ‖γ c - γ d‖) * (n : ℝ) * ε <
    |diffDistRemainder γ r c d ω i|}
  let E₄ := {ω | 4 * (n : ℝ) * ε <
    |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) c c *ᵥ onesVec (Fin n))) -
      2 * (n : ℝ) * μ|}
  let E₅ := {ω | 4 * (n : ℝ) * ε <
    |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) d d *ᵥ onesVec (Fin n))) -
      2 * (n : ℝ) * μ|}
  let E₆ := {ω | ∀ i : Fin n, -‖u‖ + ε / 4 < ⟪r c i ω, u⟫_ℝ}
  have hsub : {ω |
      certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b <
        (n : ℝ) ^ 2 * (‖γ a - γ b‖ ^ 2 - minCenterDist γ ^ 2 + 2 * minCenterDist γ) -
          C * (n : ℝ) ^ 2 * ε} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ := by
    intro ω hω
    by_cases hω1 : ω ∈ E₁; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hω1))))
    by_cases hω2 : ω ∈ E₂; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hω2))))
    by_cases hω3 : ω ∈ E₃; · exact Or.inl (Or.inl (Or.inl (Or.inr hω3)))
    by_cases hω4 : ω ∈ E₄; · exact Or.inl (Or.inl (Or.inr hω4))
    by_cases hω5 : ω ∈ E₅; · exact Or.inl (Or.inr hω5)
    by_cases hω6 : ω ∈ E₆; · exact Or.inr hω6
    exfalso
    simp only [E₁, E₂, E₃, E₄, E₅, E₆, Set.mem_ofPred_eq, not_lt, not_exists,
      not_forall] at hω1 hω2 hω3 hω4 hω5 hω6 hω
    obtain ⟨i₀, hi₀⟩ := hω6
    let Dmat := sqDistMatrix (stochasticBallPoint γ r ω)
    rw [certificateRho_eq_sum_sub_mul_certificateZ hn Dmat a b,
      blockSlackMatrix_sum_eq_half_sum_diffs hn (sqDistMatrix_isSymm _) a b] at hω
    have hnorm_symm : ‖γ b - γ a‖ = ‖γ a - γ b‖ := norm_sub_rev _ _
    rw [hnorm_symm] at hω2
    have hfirst :
        (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 - (6 + 3 * ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε ≤
          (1 / 2 : ℝ) * ((onesVec (Fin n) ⬝ᵥ (blockOf Dmat a b *ᵥ onesVec (Fin n))) -
            (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n)))) +
          (1 / 2 : ℝ) * ((onesVec (Fin n) ⬝ᵥ (blockOf Dmat b a *ᵥ onesVec (Fin n))) -
            (onesVec (Fin n) ⬝ᵥ (blockOf Dmat b b *ᵥ onesVec (Fin n)))) := by
      linarith
    have hz_row := blockSlackMatrix_row_sum_eq hn Dmat c d i₀
    have hdiff_i0 := difference_of_distances_eq hn γ r c d ω i₀
    dsimp only at hdiff_i0
    rw [hΔ_cd] at hdiff_i0 hω3
    have hrem_i0 : diffDistRemainder γ r c d ω i₀ ≤ (6 + minCenterDist γ) * (n : ℝ) * ε :=
      (abs_le.mp (hω3 i₀)).2
    have hcd_hi : (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat c c *ᵥ onesVec (Fin n))) -
        2 * (n : ℝ) * μ ≤ 4 * (n : ℝ) * ε := (abs_le.mp hω4).2
    have hdd_lo : -(4 * (n : ℝ) * ε) ≤
        (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat d d *ᵥ onesVec (Fin n))) -
          2 * (n : ℝ) * μ := (abs_le.mp hω5).1
    have hinner_i0 : 4 * (n : ℝ) * ⟪r c i₀ ω, u⟫_ℝ ≤
        -2 * (n : ℝ) * minCenterDist γ + (n : ℝ) * ε := by
      rw [hu_norm] at hi₀
      have h1 : ⟪r c i₀ ω, u⟫_ℝ ≤ -(minCenterDist γ / 2) + ε / 4 := hi₀
      nlinarith
    have hz_le : certificateZ Dmat ≤
        (n : ℝ) * (minCenterDist γ ^ 2 - 2 * minCenterDist γ) +
          (11 + minCenterDist γ) * (n : ℝ) * ε := by
      have h1 := certificateZ_le_row_sum hn Dmat hcd i₀
      rw [hz_row, hdiff_i0] at h1
      dsimp [u, mid_cd] at hinner_i0
      linarith
    have hnz_le : (n : ℝ) * certificateZ Dmat ≤
        (n : ℝ) ^ 2 * (minCenterDist γ ^ 2 - 2 * minCenterDist γ) +
          (11 + minCenterDist γ) * (n : ℝ) ^ 2 * ε := by
      have hmul := mul_le_mul_of_nonneg_left hz_le hn_pos.le
      linarith [show (n : ℝ) * ((n : ℝ) * (minCenterDist γ ^ 2 - 2 * minCenterDist γ) +
          (11 + minCenterDist γ) * (n : ℝ) * ε) =
        (n : ℝ) ^ 2 * (minCenterDist γ ^ 2 - 2 * minCenterDist γ) +
          (11 + minCenterDist γ) * (n : ℝ) ^ 2 * ε by ring]
    dsimp [C] at hω
    linarith
  have hE6 : P.real E₆ ≤ 1 * Real.exp (-p₀ * (n : ℝ)) := by
    let S_bad : Set (EuclideanSpace ℝ (Fin m)) := {y | -‖u‖ + ε / 4 < ⟪y, u⟫_ℝ}
    have hS_meas : MeasurableSet S_bad :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
    have hE6_eq : E₆ = ⋂ i : Fin n, r c i ⁻¹' S_bad := by
      ext ω; simp [E₆, S_bad]
    have hindep_c : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ r c i) P :=
      hindep_r.precomp (g := fun i : Fin n ↦ (c, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hprod : P.real E₆ = ∏ i : Fin n, P.real (r c i ⁻¹' S_bad) := by
      rw [hE6_eq]
      simp only [Measure.real]
      have h_inter := hindep_c.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ hS_meas)
      simp only [Finset.mem_univ, Set.iInter_true] at h_inter
      rw [h_inter, ENNReal.toReal_prod]
    have hsingle (i : Fin n) : P.real (r c i ⁻¹' S_bad) ≤ 1 - p₀ := by
      have hmap_eq : P.real (r c i ⁻¹' S_bad) = D.real S_bad := by
        simp only [Measure.real]
        rw [← Measure.map_apply (hmeas_r c i) hS_meas, hmap_r c i]
      rw [hmap_eq]
      have hcompl : S_badᶜ = {y : EuclideanSpace ℝ (Fin m) | ⟪y, u⟫_ℝ ≤ -‖u‖ + ε / 4} := by
        ext y; simp [S_bad]
      have hprob_D : IsProbabilityMeasure D := ((isStochasticBallLaw_def D).mp hD).1
      have hadd : D.real S_bad + D.real S_badᶜ = 1 := by
        simpa [Measure.real] using probReal_add_probReal_compl hS_meas
      rw [hcompl] at hadd
      linarith
    have hp₀_le1 : p₀ ≤ 1 := by
      have hprob_D : IsProbabilityMeasure D := ((isStochasticBallLaw_def D).mp hD).1
      exact hp₀_le.trans
        ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real]))
    have hfactor : 1 - p₀ ≤ Real.exp (-p₀) := by
      linarith [Real.add_one_le_exp (-p₀)]
    rw [hprod, one_mul]
    calc ∏ i : Fin n, P.real (r c i ⁻¹' S_bad)
        ≤ ∏ _ : Fin n, (1 - p₀) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ hsingle i)
      _ = (1 - p₀) ^ n := by simp
      _ ≤ (Real.exp (-p₀)) ^ n := pow_le_pow_left₀ (by linarith) hfactor n
      _ = Real.exp (-p₀ * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hunion : P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) ≤
      ((P.real E₁ + P.real E₂) + (P.real E₃ + P.real E₄)) + P.real E₅ + P.real E₆ := by
    have u1 := prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) E₆
    have u2 := prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅
    have u3 := prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃) E₄
    have u4 := prob_measureReal_union_le hP (E₁ ∪ E₂) E₃
    have u5 := prob_measureReal_union_le hP E₁ E₂
    linarith
  calc P.real {ω |
        certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b <
          (n : ℝ) ^ 2 * (‖γ a - γ b‖ ^ 2 - minCenterDist γ ^ 2 + 2 * minCenterDist γ) -
            C * (n : ℝ) ^ 2 * ε}
      ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) := prob_measureReal_mono hP hsub
    _ ≤ ((P.real E₁ + P.real E₂) + (P.real E₃ + P.real E₄)) + P.real E₅ + P.real E₆ := hunion
    _ ≤ (c₁_12 * Real.exp (-c₂_12 * (n : ℝ)) + c₁_34 * Real.exp (-c₂_34 * (n : ℝ))) +
          c₁_9d * Real.exp (-c₂_9d * (n : ℝ)) + 1 * Real.exp (-p₀ * (n : ℝ)) := by
        have h12 := add_le_add (havg_ab n hn P r hr) (havg_ba n hn P r hr)
        have h34 := add_le_add (hrem_cd n hn P r hr) (hwin_c n hn P r hr)
        linarith [ht12 n, ht34 n, hwin_d n hn P r hr, hE6]
    _ ≤ c₁_1234 * Real.exp (-c₂_1234 * (n : ℝ)) +
          c₁_9d * Real.exp (-c₂_9d * (n : ℝ)) + 1 * Real.exp (-p₀ * (n : ℝ)) := by
        linarith [ht1234 n]
    _ ≤ c₁_5 * Real.exp (-c₂_5 * (n : ℝ)) + 1 * Real.exp (-p₀ * (n : ℝ)) := by
        gcongr; exact ht5 n
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := ht_all n

/-- Uniform high-probability lower bound `\rho_{(a,b)} \ge 2 n^2 \Delta - C n^2 \varepsilon`
deduced from `bound_on_rho_repaired` via `\Delta \le \Delta_{ab}`. -/
theorem bound_on_rho_two_mul_minDist {k m : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (hΔ : 0 < minCenterDist γ)
    {a b : Fin k} (hab : a ≠ b) :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
        IsStochasticBallSample P D r →
        P.real {ω |
          certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b <
            2 * (n : ℝ) ^ 2 * minCenterDist γ - C * (n : ℝ) ^ 2 * ε} ≤
          c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  obtain ⟨C, hrep⟩ := bound_on_rho_repaired hm hk hD γ hΔ hab
  refine ⟨C, fun {ε} hε ↦ ?_⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ := hrep hε
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn Ω _ P r hr ↦ ?_⟩
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hΔ_le : minCenterDist γ ≤ ‖γ a - γ b‖ := by
    rw [minCenterDist_def]
    dsimp only
    let S := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
    have hp : (a, b) ∈ S := by simp [S, hab]
    split_ifs with h
    · exact Finset.inf'_le (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp
    · exact (h ⟨(a, b), hp⟩).elim
  have hsub : {ω |
      certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b <
        2 * (n : ℝ) ^ 2 * minCenterDist γ - C * (n : ℝ) ^ 2 * ε} ⊆
      {ω |
        certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b <
          (n : ℝ) ^ 2 * (‖γ a - γ b‖ ^ 2 - minCenterDist γ ^ 2 + 2 * minCenterDist γ) -
            C * (n : ℝ) ^ 2 * ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq : minCenterDist γ ^ 2 ≤ ‖γ a - γ b‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hΔ.le, abs_of_nonneg (norm_nonneg _)])
    have hn_sq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  exact (prob_measureReal_mono hP hsub).trans (hbound n hn P r hr)

end RepairedLemma14

/-! ### 3. Literal-Claim Counterexamples -/

section Counterexample

private def rademacher1DLaw : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ((1 / 2 : ENNReal) • Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) +
    ((1 / 2 : ENNReal) • Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))))

private lemma isStochasticBallLaw_rademacher1DLaw :
    IsStochasticBallLaw rademacher1DLaw := by
  let ePos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let eNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
  have hePos_norm : ‖ePos‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [ePos]
  have heNeg_norm : ‖eNeg‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [eNeg]
  rw [isStochasticBallLaw_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    simp [rademacher1DLaw, ENNReal.inv_two_add_inv_two]
  · rw [ae_iff]
    simp [rademacher1DLaw, ePos, eNeg, hePos_norm, heNeg_norm]
  · intro U
    have horth : (U.1 0 0) ^ 2 = 1 := by
      have h00 := congrFun (congrFun U.2.1 0) 0
      simpa [Matrix.mul_apply, sq] using h00
    have hcases : U.1 0 0 = 1 ∨ U.1 0 0 = -1 := by
      have hfac : (U.1 0 0 - 1) * (U.1 0 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases hcases with h1 | hm1
    · have hid :
          (Matrix.toEuclideanLin U.1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
            id := by
        ext x i; fin_cases i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, h1]
      rw [hid, Measure.map_id]
    · have hneg : (Matrix.toEuclideanLin U.1 :
          EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = fun x ↦ -x := by
        ext x i; fin_cases i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hm1]
      have hneg_pos : (-ePos : EuclideanSpace ℝ (Fin 1)) = eNeg := by
        ext i; simp [ePos, eNeg]
      have hneg_neg : (-eNeg : EuclideanSpace ℝ (Fin 1)) = ePos := by
        ext i; simp [ePos, eNeg]
      rw [hneg]
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply measurable_neg hS]
      simp only [rademacher1DLaw, add_apply, smul_apply,
        Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (measurable_neg hS), smul_eq_mul]
      have hmem1 : (Neg.neg ⁻¹' S).indicator (1 : EuclideanSpace ℝ (Fin 1) → ENNReal) ePos =
          S.indicator 1 eNeg := by
        classical
        rw [Set.indicator_apply, Set.indicator_apply]
        simp only [Set.mem_preimage, hneg_pos, Pi.one_apply]
      have hmem2 : (Neg.neg ⁻¹' S).indicator (1 : EuclideanSpace ℝ (Fin 1) → ENNReal) eNeg =
          S.indicator 1 ePos := by
        classical
        rw [Set.indicator_apply, Set.indicator_apply]
        simp only [Set.mem_preimage, hneg_neg, Pi.one_apply]
      change 1 / 2 * (Neg.neg ⁻¹' S).indicator 1 ePos +
          1 / 2 * (Neg.neg ⁻¹' S).indicator 1 eNeg =
        1 / 2 * S.indicator 1 ePos + 1 / 2 * S.indicator 1 eNeg
      rw [hmem1, hmem2]
      exact add_comm _ _
  · intro ε hε
    have hmem_pos : ePos ∈ {r : EuclideanSpace ℝ (Fin 1) | 1 - ε ≤ ‖r‖} := by
      simp [hePos_norm, hε.le]
    have hmem_neg : eNeg ∈ {r : EuclideanSpace ℝ (Fin 1) | 1 - ε ≤ ‖r‖} := by
      simp [heNeg_norm, hε.le]
    rw [Measure.real, rademacher1DLaw]
    simp only [add_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
    rw [Set.indicator_of_mem hmem_pos, Set.indicator_of_mem hmem_neg]
    norm_num [ENNReal.inv_two_add_inv_two]

/-- Counterexample showing that the literal lower bound `2 n^2 \Delta_{ab}^2 - C n^2 \varepsilon`
claimed in Lemma 14 fails with probability `1` for every `n \ge 1`, even on a configuration
satisfying the Theorem 2 separation hypothesis
(`\Delta = 7 > 6 = 2 + (k^2 / m) \mathrm{Cond}(\gamma)`). -/
theorem lemma_bound_on_rho_literal_false_counterexample :
    ∃ (k m : ℕ) (D : Measure (EuclideanSpace ℝ (Fin m)))
      (γ : Fin k → EuclideanSpace ℝ (Fin m)) (a b : Fin k),
      1 ≤ m ∧ 2 ≤ k ∧ a ≠ b ∧ IsStochasticBallLaw D ∧ 0 < minCenterDist γ ∧
      2 + ((k : ℝ) ^ 2 / (m : ℝ)) * centerCond γ < minCenterDist γ ∧
      ∀ C : ℝ, ∃ ε > 0, ∀ n ≥ 1, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
        IsStochasticBallSample P D r ∧
        P.real {ω |
          2 * (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 - C * (n : ℝ) ^ 2 * ε ≤
            certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) a b} = 0 := by
  let γ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun a ↦
    if a = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 1 ↦ (7 : ℝ))
  have hdist01 : ‖γ 0 - γ 1‖ = 7 := by
    rw [EuclideanSpace.norm_eq]
    simp [γ]
  have hmin_eq : minCenterDist γ = 7 := by
    rw [minCenterDist_def]
    dsimp only
    let S := Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2
    have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    split_ifs with h
    · refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ ‖γ p.1 - γ p.2‖)
          (by simp [S] : (0, 1) ∈ S)).trans_eq hdist01
      · rw [Finset.le_inf'_iff]
        intro p hp
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp_all [S, norm_sub_rev]
    · exact (h hS).elim
  have hmax_eq : maxCenterDist γ = 7 := by
    rw [maxCenterDist_def]
    dsimp only
    let S := Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2
    have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    split_ifs with h
    · refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro p hp
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp_all [S, norm_sub_rev]
      · exact hdist01.ge.trans (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖γ p.1 - γ p.2‖)
          (by simp [S] : (0, 1) ∈ S))
    · exact (h hS).elim
  have hsep : 2 + (((2 : ℕ) : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) * centerCond γ < minCenterDist γ := by
    rw [centerCond_def, hmin_eq, hmax_eq]
    norm_num
  refine ⟨2, 1, rademacher1DLaw, γ, 0, 1, le_rfl, le_rfl, by decide,
    isStochasticBallLaw_rademacher1DLaw, by rw [hmin_eq]; positivity, hsep, ?_⟩
  intro C
  refine ⟨1 / (|C| + 1), by positivity, fun n hn ↦ ?_⟩
  let Ω := (Fin 2 × Fin n) → EuclideanSpace ℝ (Fin 1)
  let P : Measure Ω := Measure.pi (fun _ : Fin 2 × Fin n ↦ rademacher1DLaw)
  let r : Fin 2 → Fin n → Ω → EuclideanSpace ℝ (Fin 1) := fun a i ω ↦ ω (a, i)
  have hprob_D : IsProbabilityMeasure rademacher1DLaw :=
    ((isStochasticBallLaw_def _).mp isStochasticBallLaw_rademacher1DLaw).1
  have hr : IsStochasticBallSample P rademacher1DLaw r := by
    rw [isStochasticBallSample_def]
    refine ⟨inferInstance, isStochasticBallLaw_rademacher1DLaw,
      fun a i ↦ measurable_pi_apply (a, i),
      fun a i ↦ (measurePreserving_eval (fun _ : Fin 2 × Fin n ↦ rademacher1DLaw) (a, i)).map_eq,
      ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id⟩
  refine ⟨Ω, inferInstance, P, r, hr, ?_⟩
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P _ r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnull : P.real {ω |
      2 * (n : ℝ) ^ 2 * ‖γ 0 - γ 1‖ ^ 2 - C * (n : ℝ) ^ 2 * (1 / (|C| + 1)) ≤
        certificateRho (sqDistMatrix (stochasticBallPoint γ r ω)) 0 1} ≤
      P.real {ω | ¬ ∀ (a : Fin 2) (i : Fin n), ‖r a i ω‖ ≤ 1} := by
    refine prob_measureReal_mono hP fun ω hω ↦ ?_
    by_contra hall
    simp only [Set.mem_ofPred_eq] at hω hall
    push Not at hall
    let x := stochasticBallPoint γ r ω
    let Dmat := sqDistMatrix x
    have hx0 (i : Fin n) : |(x ⟨0, i⟩).ofLp 0| ≤ 1 := by
      have hi := hall 0 i
      rw [EuclideanSpace.norm_eq] at hi
      simpa [x, stochasticBallPoint_apply, γ, Real.sqrt_sq_eq_abs] using hi
    have hx1 (j : Fin n) : 6 ≤ (x ⟨1, j⟩).ofLp 0 ∧ (x ⟨1, j⟩).ofLp 0 ≤ 8 := by
      have hj := hall 1 j
      rw [EuclideanSpace.norm_eq] at hj
      have habs : |(r 1 j ω).ofLp 0| ≤ 1 := by
        simpa [Real.sqrt_sq_eq_abs] using hj
      have hcoord : (x ⟨1, j⟩).ofLp 0 = (r 1 j ω).ofLp 0 + 7 := by
        simp [x, stochasticBallPoint_apply, γ]
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      constructor <;> linarith
    have hdiag_entry (a : Fin 2) (i j : Fin n) : Dmat ⟨a, i⟩ ⟨a, j⟩ ≤ 4 := by
      simp only [Dmat, sqDistMatrix_apply, EuclideanSpace.norm_sq_eq, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Finset.sum_singleton]
      fin_cases a
      · change ((x ⟨0, i⟩).ofLp 0 - (x ⟨0, j⟩).ofLp 0) ^ 2 ≤ 4
        rcases abs_le.mp (hx0 i) with ⟨hi1, hi2⟩
        rcases abs_le.mp (hx0 j) with ⟨hj1, hj2⟩
        nlinarith
      · change ((x ⟨1, i⟩).ofLp 0 - (x ⟨1, j⟩).ofLp 0) ^ 2 ≤ 4
        rcases hx1 i with ⟨hi1, hi2⟩
        rcases hx1 j with ⟨hj1, hj2⟩
        nlinarith
    have hdiag_row_le (a : Fin 2) (i : Fin n) :
        (blockOf Dmat a a *ᵥ onesVec (Fin n)) i ≤ 4 * (n : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply, mul_one]
      calc ∑ j : Fin n, Dmat ⟨a, i⟩ ⟨a, j⟩
          ≤ ∑ _ : Fin n, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ hdiag_entry a i j
        _ = 4 * (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hdiag_sum_nonneg (a : Fin 2) :
        0 ≤ onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n)) := by
      simp only [dotProduct, Matrix.mulVec, blockOf_apply, Dmat, sqDistMatrix_apply,
        onesVec_apply, mul_one, one_mul]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdiag_sum_le (a : Fin 2) :
        onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n)) ≤ 4 * (n : ℝ) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, blockOf_apply, onesVec_apply, mul_one, one_mul]
      calc ∑ i : Fin n, ∑ j : Fin n, Dmat ⟨a, i⟩ ⟨a, j⟩
          ≤ ∑ _ : Fin n, ∑ _ : Fin n, (4 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hdiag_entry a i j
        _ = 4 * (n : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hD01_entry (i j : Fin n) : 25 ≤ Dmat ⟨0, i⟩ ⟨1, j⟩ ∧ Dmat ⟨0, i⟩ ⟨1, j⟩ ≤ 81 := by
      simp only [Dmat, sqDistMatrix_apply, EuclideanSpace.norm_sq_eq, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Finset.sum_singleton]
      rcases abs_le.mp (hx0 i) with ⟨hi1, hi2⟩
      rcases hx1 j with ⟨hj1, hj2⟩
      constructor <;> nlinarith
    have hD01_sum_le :
        onesVec (Fin n) ⬝ᵥ (blockOf Dmat 0 1 *ᵥ onesVec (Fin n)) ≤ 81 * (n : ℝ) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, blockOf_apply, onesVec_apply, mul_one, one_mul]
      calc ∑ i : Fin n, ∑ j : Fin n, Dmat ⟨0, i⟩ ⟨1, j⟩
          ≤ ∑ _ : Fin n, ∑ _ : Fin n, (81 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hD01_entry i j).2
        _ = 81 * (n : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hz_ge : 19 * (n : ℝ) ≤ certificateZ Dmat := by
      rw [certificateZ_def]
      dsimp only
      let S := Finset.univ.filter fun p : Σ _a : Fin 2, Σ _b : Fin 2, Fin n ↦ p.1 ≠ p.2.1
      have hS : S.Nonempty := ⟨⟨0, 1, ⟨0, hn⟩⟩, by simp [S]⟩
      have hratio : 2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 := by field_simp [hn_ne]; ring
      split_ifs with h
      · rw [Finset.le_inf'_iff]
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hratio, one_mul]
        rcases p with ⟨pa, pb, pi⟩
        dsimp only at hp ⊢
        rw [blockSlackMatrix_row_sum_eq hn Dmat pa pb pi]
        have hrow_ge : 25 * (n : ℝ) ≤ (blockOf Dmat pa pb *ᵥ onesVec (Fin n)) pi := by
          simp only [Matrix.mulVec, dotProduct, blockOf_apply, onesVec_apply, mul_one]
          calc 25 * (n : ℝ)
              = ∑ _ : Fin n, (25 : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ ∑ j : Fin n, Dmat ⟨pa, pi⟩ ⟨pb, j⟩ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h01 := (hD01_entry pi j).1
                have h10 : 25 ≤ Dmat ⟨1, pi⟩ ⟨0, j⟩ := by
                  dsimp [Dmat]
                  rw [sqDistMatrix_apply, norm_sub_rev, ← sqDistMatrix_apply]
                  exact (hD01_entry j pi).1
                fin_cases pa <;> fin_cases pb <;> simp_all
        have hrow_aa := hdiag_row_le pa pi
        have hsum_aa := hdiag_sum_nonneg pa
        have hsum_bb := hdiag_sum_le pb
        have hpart2 :
            -(2 * (n : ℝ)) ≤ (1 / 2 : ℝ) *
              ((n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat pa pa *ᵥ onesVec (Fin n))) -
                (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat pb pb *ᵥ onesVec (Fin n)))) := by
          have hbb_inv :
              (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat pb pb *ᵥ onesVec (Fin n))) ≤
                4 * (n : ℝ) := by
            have hm1 := mul_le_mul_of_nonneg_left hsum_bb (inv_nonneg.mpr hn_pos.le)
            have hm2 : (n : ℝ)⁻¹ * (4 * (n : ℝ) ^ 2) = 4 * (n : ℝ) := by field_simp [hn_ne]
            linarith
          have haa_inv :
              0 ≤ (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat pa pa *ᵥ onesVec (Fin n))) :=
            mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_aa
          linarith
        linarith
      · exact (h hS).elim
    have hrho_le : certificateRho Dmat 0 1 ≤ 62 * (n : ℝ) ^ 2 := by
      rw [certificateRho_eq_sum_sub_mul_certificateZ hn Dmat 0 1]
      have hsum_eq := blockSlackMatrix_sum_eq_half_sum_diffs hn (sqDistMatrix_isSymm x) 0 1
      have hD10_sum_le :
          onesVec (Fin n) ⬝ᵥ (blockOf Dmat 1 0 *ᵥ onesVec (Fin n)) ≤ 81 * (n : ℝ) ^ 2 := by
        have hsym :
            onesVec (Fin n) ⬝ᵥ (blockOf Dmat 1 0 *ᵥ onesVec (Fin n)) =
              onesVec (Fin n) ⬝ᵥ (blockOf Dmat 0 1 *ᵥ onesVec (Fin n)) := by
          simp only [dotProduct, Matrix.mulVec, blockOf_apply, onesVec_apply, mul_one, one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          exact (sqDistMatrix_isSymm x).apply ⟨0, j⟩ ⟨1, i⟩
        rw [hsym]; exact hD01_sum_le
      have hM01 :
          onesVec (Fin n) ⬝ᵥ (blockOf (blockSlackMatrix Dmat) 0 1 *ᵥ onesVec (Fin n)) ≤
            81 * (n : ℝ) ^ 2 := by
        have ha0 := hdiag_sum_nonneg 0
        have ha1 := hdiag_sum_nonneg 1
        linarith
      nlinarith
    have hC_bound : C * (1 / (|C| + 1)) ≤ 1 := by
      have hpos : 0 < |C| + 1 := by positivity
      rw [mul_one_div, div_le_one hpos]
      linarith [le_abs_self C]
    rw [hdist01] at hω
    have hlower : 97 * (n : ℝ) ^ 2 ≤
        2 * (n : ℝ) ^ 2 * 7 ^ 2 - C * (n : ℝ) ^ 2 * (1 / (|C| + 1)) := by
      have : C * (n : ℝ) ^ 2 * (1 / (|C| + 1)) = (n : ℝ) ^ 2 * (C * (1 / (|C| + 1))) := by ring
      nlinarith [sq_nonneg (n : ℝ)]
    dsimp only [Dmat, x] at hrho_le
    linarith [sq_pos_of_pos hn_pos]
  have hN_zero : P.real {ω | ¬ ∀ (a : Fin 2) (i : Fin n), ‖r a i ω‖ ≤ 1} = 0 := by
    rw [Measure.real, ae_iff.mp (ae_ball_norm_le_one hr), ENNReal.toReal_zero]
  exact le_antisymm (hnull.trans_eq hN_zero) measureReal_nonneg

private lemma prob_forall_inner_gt_le {k m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin m))}
    {r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hr : IsStochasticBallSample P D r) (c : Fin k)
    {u : EuclideanSpace ℝ (Fin m)} {t p₀ : ℝ}
    (hp₀_le : p₀ ≤ D.real {y | ⟪y, u⟫_ℝ ≤ t}) :
    P.real {ω | ∀ i : Fin n, t < ⟪r c i ω, u⟫_ℝ} ≤ 1 * Real.exp (-p₀ * (n : ℝ)) := by
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨_, hD, hmeas_r, hmap_r, hindep_r⟩
  let S_bad : Set (EuclideanSpace ℝ (Fin m)) := {y | t < ⟪y, u⟫_ℝ}
  have hS_meas : MeasurableSet S_bad :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have hE_eq : {ω | ∀ i : Fin n, t < ⟪r c i ω, u⟫_ℝ} = ⋂ i : Fin n, r c i ⁻¹' S_bad := by
    ext ω; simp [S_bad]
  have hindep_c : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ r c i) P :=
    hindep_r.precomp (g := fun i : Fin n ↦ (c, i)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hprod :
      P.real {ω | ∀ i : Fin n, t < ⟪r c i ω, u⟫_ℝ} =
        ∏ i : Fin n, P.real (r c i ⁻¹' S_bad) := by
    rw [hE_eq]
    simp only [Measure.real]
    have h_inter := hindep_c.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ hS_meas)
    simp only [Finset.mem_univ, Set.iInter_true] at h_inter
    rw [h_inter, ENNReal.toReal_prod]
  have hsingle (i : Fin n) : P.real (r c i ⁻¹' S_bad) ≤ 1 - p₀ := by
    have hmap_eq : P.real (r c i ⁻¹' S_bad) = D.real S_bad := by
      simp only [Measure.real]
      rw [← Measure.map_apply (hmeas_r c i) hS_meas, hmap_r c i]
    rw [hmap_eq]
    have hcompl : S_badᶜ = {y : EuclideanSpace ℝ (Fin m) | ⟪y, u⟫_ℝ ≤ t} := by
      ext y; simp [S_bad]
    have hprob_D : IsProbabilityMeasure D := ((isStochasticBallLaw_def D).mp hD).1
    have hadd : D.real S_bad + D.real S_badᶜ = 1 := by
      simpa [Measure.real] using probReal_add_probReal_compl hS_meas
    rw [hcompl] at hadd
    linarith
  have hp₀_le1 : p₀ ≤ 1 := by
    have hprob_D : IsProbabilityMeasure D := ((isStochasticBallLaw_def D).mp hD).1
    exact hp₀_le.trans
      ((measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real]))
  have hfactor : 1 - p₀ ≤ Real.exp (-p₀) := by
    linarith [Real.add_one_le_exp (-p₀)]
  rw [hprod, one_mul]
  calc ∏ i : Fin n, P.real (r c i ⁻¹' S_bad)
      ≤ ∏ _ : Fin n, (1 - p₀) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ hsingle i)
    _ = (1 - p₀) ^ n := by simp
    _ ≤ (Real.exp (-p₀)) ^ n := pow_le_pow_left₀ (by linarith) hfactor n
    _ = Real.exp (-p₀ * (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- Sharpness counterexample for Lemma 12: without the
monotonicity threshold `1 ≤ \Delta` (even for distinct ball centers with `0 < \Delta < 1`),
the literal lower bound `certificateZ ≥ n \Delta (\Delta - 2) + C n \varepsilon` with `C`
independent of `\varepsilon > 0` fails with probability tending to `1`. -/
theorem lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one :
    ∃ (k m : ℕ) (D : Measure (EuclideanSpace ℝ (Fin m)))
      (γ : Fin k → EuclideanSpace ℝ (Fin m)),
      1 ≤ m ∧ 2 ≤ k ∧ IsStochasticBallLaw D ∧ 0 < minCenterDist γ ∧ minCenterDist γ < 1 ∧
      ∀ C : ℝ, ∃ ε > 0, ∀ c₁ > 0, ∀ c₂ > 0, ∃ n ≥ 1,
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
          IsStochasticBallSample P D r ∧
          c₁ * Real.exp (-c₂ * (n : ℝ)) <
            P.real {ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) <
              (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε} := by
  let γ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun a ↦
    if a = 0 then 0
    else if a = 1 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ))
    else WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hdist01 : ‖γ 0 - γ 1‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq]
    simp [γ]
  have hdist12 : ‖γ 1 - γ 2‖ = 3 / 4 := by
    rw [EuclideanSpace.norm_eq]
    simpa [γ, Real.sqrt_sq_eq_abs] using (by norm_num : |(1 / 4 : ℝ) - 1| = 3 / 4)
  have hdist02 : ‖γ 0 - γ 2‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [γ]
  have hmin_eq : minCenterDist γ = 1 / 4 := by
    rw [minCenterDist_def]
    dsimp only
    let S := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 ≠ p.2
    have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    split_ifs with h
    · refine le_antisymm ?_ ?_
      · exact (Finset.inf'_le (fun p : Fin 3 × Fin 3 ↦ ‖γ p.1 - γ p.2‖)
          (by simp [S] : (0, 1) ∈ S)).trans_eq hdist01
      · rw [Finset.le_inf'_iff]
        intro p hp
        rcases p with ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
            not_true_eq_false] at hp ⊢
        · rw [hdist01]
        · rw [hdist02]; norm_num
        · rw [norm_sub_rev, hdist01]
        · rw [hdist12]; norm_num
        · rw [norm_sub_rev, hdist02]; norm_num
        · rw [norm_sub_rev, hdist12]; norm_num
    · exact (h hS).elim
  let mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (γ 0 + γ 2)
  let u : EuclideanSpace ℝ (Fin 1) := γ 0 - mid
  have hu_half : u = (1 / 2 : ℝ) • (γ 0 - γ 2) := by dsimp [u, mid]; module
  have hu_norm : ‖u‖ = 1 / 2 := by
    rw [hu_half, norm_smul, Real.norm_of_nonneg (by positivity), hdist02]; ring
  have hu_ne : u ≠ 0 := by
    rw [← norm_pos_iff, hu_norm]; norm_num
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨p₀, hp₀_pos, hp₀_le⟩ :=
    exists_prob_inner_le_neg_sub_of_isStochasticBallLaw (hm := le_rfl)
      isStochasticBallLaw_rademacher1DLaw hu_ne hδ
  obtain ⟨c₁_rem, hc₁_rem, c₂_rem, hc₂_rem, hrem⟩ :=
    difference_of_distances_remainder_bound (hm := le_rfl)
      isStochasticBallLaw_rademacher1DLaw γ 0 2 hδ
  obtain ⟨c₁_w0, hc₁_w0, c₂_w0, hc₂_w0, hwin0⟩ :=
    within_cluster_distances_bound (hm := le_rfl) isStochasticBallLaw_rademacher1DLaw γ 0 hδ
  obtain ⟨c₁_w2, hc₁_w2, c₂_w2, hc₂_w2, hwin2⟩ :=
    within_cluster_distances_bound (hm := le_rfl) isStochasticBallLaw_rademacher1DLaw γ 2 hδ
  obtain ⟨c₁_12, hc₁_12, c₂_12, hc₂_12, ht12⟩ :=
    exp_tail_add hc₁_rem hc₂_rem hc₁_w0 hc₂_w0
  obtain ⟨c₁_34, hc₁_34, c₂_34, hc₂_34, ht34⟩ :=
    exp_tail_add hc₁_w2 hc₂_w2 zero_lt_one hp₀_pos
  obtain ⟨c₁', hc₁', c₂', hc₂', ht_all⟩ :=
    exp_tail_add hc₁_12 hc₂_12 hc₁_34 hc₂_34
  refine ⟨3, 1, rademacher1DLaw, γ, le_rfl, by omega, isStochasticBallLaw_rademacher1DLaw,
    by rw [hmin_eq]; norm_num, by rw [hmin_eq]; norm_num, ?_⟩
  intro C
  let ε : ℝ := 1 / (8 * (|C| + 1))
  refine ⟨ε, by positivity, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  let n : ℕ := Nat.ceil (max (2 * c₁ / c₂) (2 * c₁' / c₂')) + 1
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Ω := (Fin 3 × Fin n) → EuclideanSpace ℝ (Fin 1)
  let P : Measure Ω := Measure.pi (fun _ : Fin 3 × Fin n ↦ rademacher1DLaw)
  let r : Fin 3 → Fin n → Ω → EuclideanSpace ℝ (Fin 1) := fun a i ω ↦ ω (a, i)
  have hprob_D : IsProbabilityMeasure rademacher1DLaw :=
    ((isStochasticBallLaw_def _).mp isStochasticBallLaw_rademacher1DLaw).1
  have hr : IsStochasticBallSample P rademacher1DLaw r := by
    rw [isStochasticBallSample_def]
    refine ⟨inferInstance, isStochasticBallLaw_rademacher1DLaw,
      fun a i ↦ measurable_pi_apply (a, i),
      fun a i ↦ (measurePreserving_eval (fun _ : Fin 3 × Fin n ↦ rademacher1DLaw) (a, i)).map_eq,
      ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id⟩
  refine ⟨n, hn, Ω, inferInstance, P, r, hr, ?_⟩
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P _ r).mp hr).1
  let μ : ℝ := ∫ y, ‖y‖ ^ 2 ∂rademacher1DLaw
  let E₁ : Set Ω := {ω | ∃ i : Fin n, (6 + ‖γ 0 - γ 2‖) * (n : ℝ) * (1 / 100 : ℝ) <
    |diffDistRemainder γ r 0 2 ω i|}
  let E₂ : Set Ω := {ω | 4 * (n : ℝ) * (1 / 100 : ℝ) <
    |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) 0 0 *ᵥ onesVec (Fin n))) -
      2 * (n : ℝ) * μ|}
  let E₃ : Set Ω := {ω | 4 * (n : ℝ) * (1 / 100 : ℝ) <
    |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) 2 2 *ᵥ onesVec (Fin n))) -
      2 * (n : ℝ) * μ|}
  let E₄ : Set Ω := {ω | ∀ i : Fin n, -‖u‖ + (1 / 100 : ℝ) < ⟪r 0 i ω, u⟫_ℝ}
  let E_target : Set Ω := {ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) <
    (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε}
  have hCε : -(1 / 8 : ℝ) ≤ C * ε := by
    have hden : 0 < 8 * (|C| + 1) := by positivity
    have hlo : -(|C| + 1) ≤ C := by linarith [neg_abs_le C]
    have hmul : -(1 / 8 : ℝ) * (8 * (|C| + 1)) ≤ C := by linarith
    dsimp only [ε]
    rw [mul_one_div, le_div_iff₀ hden]
    exact hmul
  have hcover : (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ∪ E_target = Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true, Set.mem_union]
    by_cases h1 : ω ∈ E₁; · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    by_cases h2 : ω ∈ E₂; · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    by_cases h3 : ω ∈ E₃; · exact Or.inl (Or.inl (Or.inr h3))
    by_cases h4 : ω ∈ E₄; · exact Or.inl (Or.inr h4)
    right
    simp only [E₁, E₂, E₃, E₄, E_target, Set.mem_ofPred_eq, not_lt, not_exists,
      not_forall] at h1 h2 h3 h4 ⊢
    obtain ⟨i₀, hi₀⟩ := h4
    let Dmat := sqDistMatrix (stochasticBallPoint γ r ω)
    have hz_le := certificateZ_le_row_sum hn Dmat (by decide : (0 : Fin 3) ≠ 2) i₀
    rw [blockSlackMatrix_row_sum_eq hn Dmat 0 2 i₀] at hz_le
    have hdiff := difference_of_distances_eq hn γ r 0 2 ω i₀
    dsimp only at hdiff
    rw [hdist02] at hdiff h1
    have hrem_i0 : diffDistRemainder γ r 0 2 ω i₀ ≤ 7 / 100 * (n : ℝ) := by
      have hle := (abs_le.mp (h1 i₀)).2
      linarith
    have hw0_hi : (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat 0 0 *ᵥ onesVec (Fin n))) -
        2 * (n : ℝ) * μ ≤ 4 / 100 * (n : ℝ) := by
      have hle := (abs_le.mp h2).2
      linarith
    have hw2_lo : -(4 / 100 * (n : ℝ)) ≤
        (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat 2 2 *ᵥ onesVec (Fin n))) -
          2 * (n : ℝ) * μ := by
      have hle := (abs_le.mp h3).1
      linarith
    have hinner : 4 * (n : ℝ) * ⟪r 0 i₀ ω, u⟫_ℝ ≤ -(196 / 100 : ℝ) * (n : ℝ) := by
      rw [hu_norm] at hi₀
      nlinarith
    have hz_upper : certificateZ Dmat ≤ -(17 / 20 : ℝ) * (n : ℝ) := by
      rw [hdiff] at hz_le
      dsimp [u, mid] at hinner
      linarith
    have hrhs_lower : -(9 / 16 : ℝ) * (n : ℝ) ≤
        (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε := by
      rw [hmin_eq]
      have h1 : (n : ℝ) * (1 / 4 : ℝ) * ((1 / 4 : ℝ) - 2) + C * (n : ℝ) * ε =
          (n : ℝ) * (-(7 / 16 : ℝ) + C * ε) := by ring
      rw [h1]
      nlinarith
    dsimp only [Dmat] at hz_upper
    linarith
  have hbad : P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤ c₁' * Real.exp (-c₂' * (n : ℝ)) := by
    have hunion : P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤
        (P.real E₁ + P.real E₂) + (P.real E₃ + P.real E₄) := by
      have u1 := prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃) E₄
      have u2 := prob_measureReal_union_le hP (E₁ ∪ E₂) E₃
      have u3 := prob_measureReal_union_le hP E₁ E₂
      linarith
    have hE4 : P.real E₄ ≤ 1 * Real.exp (-p₀ * (n : ℝ)) :=
      prob_forall_inner_gt_le hr 0 hp₀_le
    calc P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄)
        ≤ (P.real E₁ + P.real E₂) + (P.real E₃ + P.real E₄) := hunion
      _ ≤ c₁_12 * Real.exp (-c₂_12 * (n : ℝ)) + c₁_34 * Real.exp (-c₂_34 * (n : ℝ)) := by
          have h12 := add_le_add (hrem n hn P r hr) (hwin0 n hn P r hr)
          have h34 := add_le_add (hwin2 n hn P r hr) hE4
          linarith [ht12 n, ht34 n]
      _ ≤ c₁' * Real.exp (-c₂' * (n : ℝ)) := ht_all n
  have hsum_ge_one : 1 ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) + P.real E_target := by
    have huniv : P.real Set.univ = 1 := by simp [Measure.real]
    rw [← huniv, ← hcover]
    exact prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E_target
  have hn_gt1 : 2 * c₁ / c₂ < (n : ℝ) := by
    have hle : 2 * c₁ / c₂ ≤ (Nat.ceil (max (2 * c₁ / c₂) (2 * c₁' / c₂')) : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have hn_cast : (n : ℝ) = (Nat.ceil (max (2 * c₁ / c₂) (2 * c₁' / c₂')) : ℝ) + 1 := by
      simp [n]
    linarith
  have hn_gt2 : 2 * c₁' / c₂' < (n : ℝ) := by
    have hle : 2 * c₁' / c₂' ≤ (Nat.ceil (max (2 * c₁ / c₂) (2 * c₁' / c₂')) : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    have hn_cast : (n : ℝ) = (Nat.ceil (max (2 * c₁ / c₂) (2 * c₁' / c₂')) : ℝ) + 1 := by
      simp [n]
    linarith
  have hsmall1 : c₁ * Real.exp (-c₂ * (n : ℝ)) < 1 / 2 := by
    have hmul_c₂ : 2 * c₁ < c₂ * (n : ℝ) := by
      have := (div_lt_iff₀ hc₂).mp hn_gt1
      linarith
    have hexp : 2 * c₁ < Real.exp (c₂ * (n : ℝ)) := by
      linarith [Real.add_one_le_exp (c₂ * (n : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-c₂ * (n : ℝ)))
    have hcancel : Real.exp (c₂ * (n : ℝ)) * Real.exp (-c₂ * (n : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  have hsmall2 : c₁' * Real.exp (-c₂' * (n : ℝ)) < 1 / 2 := by
    have hmul_c₂' : 2 * c₁' < c₂' * (n : ℝ) := by
      have := (div_lt_iff₀ hc₂').mp hn_gt2
      linarith
    have hexp : 2 * c₁' < Real.exp (c₂' * (n : ℝ)) := by
      linarith [Real.add_one_le_exp (c₂' * (n : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-c₂' * (n : ℝ)))
    have hcancel : Real.exp (c₂' * (n : ℝ)) * Real.exp (-c₂' * (n : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  linarith

end Counterexample

end Papers.arxiv_1505_04778
