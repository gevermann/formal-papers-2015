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
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Bounds for the Stochastic Ball Model (Section 4)

Formalization of the rotational symmetry moment identities and finite-sample concentration
inequalities (Lemmas 8–12) for the $(\mathcal{D}, \gamma, n)$-stochastic ball model from
Section 4 of Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, and Soledad Villar,
*On the tightness of an SDP relaxation of $k$-means* (`arXiv:1505.04778v1`), proved under
standard Lean axioms.

## Main declarations

- **Rotational symmetry & moments**: `integral_eq_zero_of_isStochasticBallLaw`,
  `integral_inner_eq_zero`, `integral_inner_sq_eq`,
  `exists_prob_inner_le_neg_sub_of_isStochasticBallLaw`.
- **Empirical concentration (Lemma 8)**: `clusterSampleMean`, `concentration_empirical_center`,
  `concentration_empirical_centroid`, `concentration_empirical_radius_sq`,
  `concentration_empirical_midpoint_sq`.
- **Distance & certificate concentration (Lemmas 9–12)**: `diffDistRemainder`,
  `difference_of_distances_eq`, `difference_of_distances_remainder_bound`,
  `within_cluster_distances_bound`, `difference_of_average_distances_bound`, `bound_on_rhs`.

## Source correspondence

- `clustering_2015_05_16.tex` (Section 4):
  - Lemma 8 (Eqs. (17)–(19), `\eqref{eq.empirical center}`, `\eqref{eq.empirical average radius}`,
    `\eqref{eq.empirical average distance from midpoint}`): `concentration_empirical_center`,
    `concentration_empirical_centroid`, `concentration_empirical_radius_sq`,
    `concentration_empirical_midpoint_sq`.
  - Lemma 9: `difference_of_distances_eq`,
    `difference_of_distances_remainder_bound`.
  - Lemma 10: `within_cluster_distances_bound`.
  - Lemma 11:
    `difference_of_average_distances_bound`.
  - Lemma 12: `bound_on_rhs`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_1505_04778

/-! ### 1. Rotation-Invariance Moment and Symmetry Properties -/

section BallLawSymmetry

private lemma prob_measureReal_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {A B : Set Ω} (h : A ⊆ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (by simp) (measure_mono h)

private lemma prob_measureReal_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (A B : Set Ω) : P.real (A ∪ B) ≤ P.real A + P.real B := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (by simp) (by simp)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (measure_union_le A B)

private def negOrthMatrix (m : ℕ) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨(-1 : Matrix (Fin m) (Fin m) ℝ), by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩

private lemma toEuclideanLin_negOrthMatrix {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (negOrthMatrix m).1 x = -x := by
  ext i; simp [negOrthMatrix, Matrix.toEuclideanLin]

private lemma map_neg_eq_self_of_isStochasticBallLaw {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D) :
    D.map (fun r : EuclideanSpace ℝ (Fin m) ↦ -r) = D := by
  have hinv := (isStochasticBallLaw_def D).mp hD |>.2.2.1 (negOrthMatrix m)
  have hfun : (⇑(Matrix.toEuclideanLin (negOrthMatrix m).1) :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = fun r ↦ -r :=
    funext toEuclideanLin_negOrthMatrix
  rwa [hfun] at hinv

private lemma integrable_id_of_isStochasticBallLaw {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D) :
    Integrable (fun r : EuclideanSpace ℝ (Fin m) ↦ r) D := by
  rcases (isStochasticBallLaw_def D).mp hD with ⟨_, hball, _, _⟩
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hball] with r hr using hr

private lemma integrable_inner_sq_of_isStochasticBallLaw {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (v : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun r : EuclideanSpace ℝ (Fin m) ↦ ⟪r, v⟫_ℝ ^ 2) D := by
  rcases (isStochasticBallLaw_def D).mp hD with ⟨_, hball, _, _⟩
  refine Integrable.of_bound (by fun_prop) (‖v‖ ^ 2) ?_
  filter_upwards [hball] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : |⟪r, v⟫_ℝ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm r v).trans (mul_le_of_le_one_left (norm_nonneg v) hr)
  nlinarith [abs_nonneg ⟪r, v⟫_ℝ, sq_abs ⟪r, v⟫_ℝ]

private lemma inner_toEuclideanLin_orthogonal {m : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin U.1 x, Matrix.toEuclideanLin U.1 y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have horth : U.1ᵀ * U.1 = 1 := U.2.1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  calc ∑ i : Fin m, (∑ k : Fin m, U.1 i k * y.ofLp k) * (∑ j : Fin m, U.1 i j * x.ofLp j)
      = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          (U.1ᵀ j i * U.1 i k) * (y.ofLp k * x.ofLp j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.transpose_apply]; ring
    _ = ∑ j : Fin m, ∑ k : Fin m, (∑ i : Fin m, U.1ᵀ j i * U.1 i k) * (y.ofLp k * x.ofLp j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin m, ∑ k : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) j k * (y.ofLp k * x.ofLp j) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hentry : (U.1ᵀ * U.1) j k = (1 : Matrix (Fin m) (Fin m) ℝ) j k :=
          congrFun (congrFun horth j) k
        rw [← hentry, Matrix.mul_apply]
    _ = ∑ j : Fin m, y.ofLp j * x.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply]

private lemma norm_toEuclideanLin_orthogonal {m : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ‖Matrix.toEuclideanLin U.1 x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin U.1 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact inner_toEuclideanLin_orthogonal U x x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_orthogonalGroup_toEuclideanLin_eq {m : ℕ} (hm : 1 ≤ m)
    {u w : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ, Matrix.toEuclideanLin U.1 u = w := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by simp
  have horth_u : Orthonormal ℝ (({i₀} : Set (Fin m)).domRestrict fun _ : Fin m ↦ u) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)
    subst hab; simp [hu]
  have horth_w : Orthonormal ℝ (({i₀} : Set (Fin m)).domRestrict fun _ : Fin m ↦ w) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)
    subst hab; simp [hw]
  obtain ⟨bu, hbu⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth_u
  obtain ⟨bw, hbw⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth_w
  let e : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let U₁ : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨e.toBasis.toMatrix bu.toBasis, e.toMatrix_orthonormalBasis_mem_orthogonal bu⟩
  let U₂ : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨e.toBasis.toMatrix bw.toBasis, e.toMatrix_orthonormalBasis_mem_orthogonal bw⟩
  have hU₁ : Matrix.toEuclideanLin U₁.1 (e i₀) = u := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    change Matrix.toLin e.toBasis e.toBasis (e.toBasis.toMatrix bu.toBasis) (e.toBasis i₀) = u
    rw [Matrix.toLin_self]
    exact (Module.Basis.sum_repr e.toBasis (bu i₀)).trans (hbu i₀ (Set.mem_singleton i₀))
  have hU₂ : Matrix.toEuclideanLin U₂.1 (e i₀) = w := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    change Matrix.toLin e.toBasis e.toBasis (e.toBasis.toMatrix bw.toBasis) (e.toBasis i₀) = w
    rw [Matrix.toLin_self]
    exact (Module.Basis.sum_repr e.toBasis (bw i₀)).trans (hbw i₀ (Set.mem_singleton i₀))
  refine ⟨U₂ * U₁⁻¹, ?_⟩
  have hval : (U₂ * U₁⁻¹).1 = U₂.1 * U₁⁻¹.1 := rfl
  have hmul : Matrix.toEuclideanLin (U₂.1 * U₁⁻¹.1) u =
      Matrix.toEuclideanLin U₂.1 (Matrix.toEuclideanLin U₁⁻¹.1 u) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    change Matrix.toLin e.toBasis e.toBasis (U₂.1 * U₁⁻¹.1) u =
      Matrix.toLin e.toBasis e.toBasis U₂.1 (Matrix.toLin e.toBasis e.toBasis U₁⁻¹.1 u)
    rw [Matrix.toLin_mul e.toBasis e.toBasis e.toBasis, LinearMap.comp_apply]
  have hinv_val : U₁⁻¹.1 * U₁.1 = (1 : Matrix (Fin m) (Fin m) ℝ) :=
    congrArg Subtype.val (inv_mul_cancel U₁)
  have hinv : Matrix.toEuclideanLin U₁⁻¹.1 u = e i₀ := by
    calc Matrix.toEuclideanLin U₁⁻¹.1 u
        = Matrix.toEuclideanLin U₁⁻¹.1 (Matrix.toEuclideanLin U₁.1 (e i₀)) := by rw [hU₁]
      _ = Matrix.toEuclideanLin (U₁⁻¹.1 * U₁.1) (e i₀) := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
            Matrix.toLin_mul (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin m) ℝ).toBasis, LinearMap.comp_apply]
      _ = Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) (e i₀) := by rw [hinv_val]
      _ = e i₀ := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
  rw [hval, hmul, hinv, hU₂]

/-- Under an admissible ball distribution `D`, the mean vector `∫ r, r ∂D` is zero. -/
theorem integral_eq_zero_of_isStochasticBallLaw {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D) :
    ∫ r, r ∂D = 0 := by
  have hneg : ∫ r, r ∂(D.map (fun r : EuclideanSpace ℝ (Fin m) ↦ -r)) = ∫ r, -r ∂D :=
    integral_map measurable_neg.aemeasurable continuous_id.aestronglyMeasurable
  have hmap : ∫ r, r ∂D = -(∫ r, r ∂D) := by
    conv_lhs => rw [← map_neg_eq_self_of_isStochasticBallLaw hD]
    rw [hneg, integral_neg]
  have htwo : (2 : ℝ) • (∫ r, r ∂D) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hmap
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Under an admissible ball distribution `D`, every linear projection `⟪r, v⟫_ℝ` has zero
expectation. -/
theorem integral_inner_eq_zero {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∫ r, ⟪r, v⟫_ℝ ∂D = 0 := by
  have hint := integrable_id_of_isStochasticBallLaw hD
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint
  have hmean := integral_eq_zero_of_isStochasticBallLaw hD
  have hinner : (fun r : EuclideanSpace ℝ (Fin m) ↦ ⟪r, v⟫_ℝ) = fun r ↦ innerSL ℝ v r := by
    ext r; exact real_inner_comm v r
  rw [hinner, hcomm, hmean, map_zero]

/-- Under an admissible ball distribution `D` on `ℝ^m` (`1 ≤ m`), the second directional moment
equals `((∫ r, ‖r‖ ^ 2 ∂D) / m) * ‖v‖ ^ 2`. -/
theorem integral_inner_sq_eq {m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∫ r, ⟪r, v⟫_ℝ ^ 2 ∂D = ((∫ r, ‖r‖ ^ 2 ∂D) / (m : ℝ)) * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hvnorm]
  have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hvnorm]
  have hcoord (j : Fin m) :
      ∫ r, ⟪r, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ ^ 2 ∂D = ∫ r, ⟪r, w⟫_ℝ ^ 2 ∂D := by
    have hej : ‖EuclideanSpace.basisFun (Fin m) ℝ j‖ = 1 :=
      (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 j
    obtain ⟨U, hU⟩ := exists_orthogonalGroup_toEuclideanLin_eq hm hw hej
    have hinvD := (isStochasticBallLaw_def D).mp hD |>.2.2.1 U
    have hmeas : Measurable (Matrix.toEuclideanLin U.1) :=
      (Matrix.toEuclideanLin U.1).continuous_of_finiteDimensional.measurable
    conv_lhs => rw [← hinvD]
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [← hU, inner_toEuclideanLin_orthogonal]
  have hsum_int : (m : ℝ) * ∫ r, ⟪r, w⟫_ℝ ^ 2 ∂D = ∫ r, ‖r‖ ^ 2 ∂D := by
    have hsum1 : ∑ j : Fin m, ∫ r, ⟪r, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ ^ 2 ∂D =
        (m : ℝ) * ∫ r, ⟪r, w⟫_ℝ ^ 2 ∂D := by
      rw [Finset.sum_congr rfl fun j _ ↦ hcoord j]; simp
    have hint_finset (s : Finset (Fin m)) :
        Integrable (fun r ↦ ∑ j ∈ s, ⟪r, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ ^ 2) D := by
      refine Finset.induction_on s (by simp) fun a s has ih ↦ ?_
      simp_rw [Finset.sum_insert has]
      exact (integrable_inner_sq_of_isStochasticBallLaw hD _).add ih
    have hint_sum : ∑ j : Fin m, ∫ r, ⟪r, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ ^ 2 ∂D =
        ∫ r, ∑ j : Fin m, ⟪r, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ ^ 2 ∂D := by
      refine Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp) fun a s has ih ↦ ?_
      rw [Finset.sum_insert has, ih,
        ← integral_add (integrable_inner_sq_of_isStochasticBallLaw hD _) (hint_finset s)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only; rw [Finset.sum_insert has]
    rw [← hsum1, hint_sum]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    have hpt (j : Fin m) : ⟪r, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ = r.ofLp j := by
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    simp_rw [hpt]
    exact (EuclideanSpace.real_norm_sq_eq r).symm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_int : ∫ r, ⟪r, w⟫_ℝ ^ 2 ∂D = (∫ r, ‖r‖ ^ 2 ∂D) / (m : ℝ) := by
    field_simp [hm_ne]; linarith
  have hscale : ∫ r, ⟪r, v⟫_ℝ ^ 2 ∂D = ‖v‖ ^ 2 * ∫ r, ⟪r, w⟫_ℝ ^ 2 ∂D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    have hinner : ⟪r, v⟫_ℝ = ‖v‖ * ⟪r, w⟫_ℝ := by
      conv_lhs => rw [hv_eq]; exact inner_smul_right r w ‖v‖
    rw [hinner]; ring
  rw [hscale, hw_int, mul_comm]

/-- For any nonzero direction `u` and `ε > 0`, an admissible ball distribution `D` assigns strictly
positive probability to `{r | ⟪r, u⟫_ℝ ≤ -‖u‖ + ε}`. -/
theorem exists_prob_inner_le_neg_sub_of_isStochasticBallLaw {m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ D.real {r | ⟪r, u⟫_ℝ ≤ -‖u‖ + ε} := by
  rcases (isStochasticBallLaw_def D).mp hD with ⟨hprob, hball, horth, hshell⟩
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let δ : ℝ := min (1 / 2) (ε / (2 * ‖u‖))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (2 * ‖u‖) := min_le_right _ _
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  obtain ⟨T, hTcov⟩ := hS_comp.elim_finite_subcover
    (fun y : S ↦ Metric.ball (y : EuclideanSpace ℝ (Fin m)) (δ / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩)
  let A : Set (EuclideanSpace ℝ (Fin m)) := {r | 1 - δ / 2 ≤ ‖r‖ ∧ ‖r‖ ≤ 1}
  have hA_pos : 0 < D.real A := by
    have hshell_pos : 0 < D.real {r | 1 - δ / 2 ≤ ‖r‖} := hshell (δ / 2) (by positivity)
    have hsub : {r : EuclideanSpace ℝ (Fin m) | 1 - δ / 2 ≤ ‖r‖} ⊆ A ∪ {r | ¬ ‖r‖ ≤ 1} := by
      intro r hr
      by_cases hr1 : ‖r‖ ≤ 1
      · exact Or.inl ⟨hr, hr1⟩
      · exact Or.inr hr1
    have hnull : D.real {r : EuclideanSpace ℝ (Fin m) | ¬ ‖r‖ ≤ 1} = 0 := by
      rw [Measure.real, ae_iff.mp hball, ENNReal.toReal_zero]
    have hmono := (prob_measureReal_mono hprob hsub).trans (prob_measureReal_union_le hprob _ _)
    linarith
  have hA_cov : A ⊆ ⋃ y ∈ T, Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ := by
    intro r ⟨hr_lo, hr_hi⟩
    have hr_pos : 0 < ‖r‖ := by linarith
    have hr_ne : ‖r‖ ≠ 0 := hr_pos.ne'
    let rhat : EuclideanSpace ℝ (Fin m) := ‖r‖⁻¹ • r
    have hrhat_norm : ‖rhat‖ = 1 := by simp [rhat, norm_smul, inv_mul_cancel₀ hr_ne]
    have hrhat_mem : rhat ∈ S := by simp [S, hrhat_norm]
    have hrhat_cov := hTcov hrhat_mem
    simp only [Set.mem_iUnion, exists_prop] at hrhat_cov
    obtain ⟨y, hyT, hry⟩ := hrhat_cov
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨y, hyT, ?_⟩
    have hr_rhat : dist r rhat ≤ δ / 2 := by
      rw [dist_eq_norm]
      have hdiff : r - rhat = (1 - ‖r‖⁻¹) • r := by simp [rhat, sub_smul]
      have hnonpos : 1 - ‖r‖⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hr_pos).mpr hr_hi)
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos hnonpos]
      have hmul : -(1 - ‖r‖⁻¹) * ‖r‖ = 1 - ‖r‖ := by
        rw [neg_sub, sub_mul, inv_mul_cancel₀ hr_ne, one_mul]
      linarith
    rw [Metric.mem_ball] at hry ⊢
    exact (dist_triangle r rhat (y : EuclideanSpace ℝ (Fin m))).trans_lt (by linarith)
  have hfinset_union (F : Finset S) :
      D.real (⋃ y ∈ F, Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ) ≤
        ∑ y ∈ F, D.real (Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ) := by
    classical
    refine Finset.induction_on F (by simp) fun a s has ih ↦ ?_
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (prob_measureReal_union_le hprob _ _).trans (add_le_add_right ih _)
  have hsum_pos : 0 < ∑ y ∈ T, D.real (Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ) := by
    have hle : D.real A ≤ ∑ y ∈ T, D.real (Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ) :=
      (prob_measureReal_mono hprob hA_cov).trans (hfinset_union T)
    linarith
  obtain ⟨y, _, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hy_pos : 0 < D.real (Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ) :=
    lt_of_le_of_ne measureReal_nonneg hy_ne.symm
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin m))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  let w : EuclideanSpace ℝ (Fin m) := -(‖u‖⁻¹ • u)
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hunorm.ne']
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_toEuclideanLin_eq hm hw_norm hy_norm
  have hball_w_pos : 0 < D.real (Metric.ball w δ) := by
    have hpre : (Matrix.toEuclideanLin U.1) ⁻¹'
        (Metric.ball (y : EuclideanSpace ℝ (Fin m)) δ) = Metric.ball w δ := by
      ext r
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← hU, ← map_sub,
        norm_toEuclideanLin_orthogonal]
    have hmeas : Measurable (Matrix.toEuclideanLin U.1) :=
      (Matrix.toEuclideanLin U.1).continuous_of_finiteDimensional.measurable
    rw [← hpre]
    simp only [Measure.real]
    rw [← Measure.map_apply hmeas Metric.isOpen_ball.measurableSet, horth U]
    exact hy_pos
  refine ⟨D.real (Metric.ball w δ), hball_w_pos, prob_measureReal_mono hprob fun r hr ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hr
  simp only [Set.mem_ofPred_eq]
  have hwu : ⟪w, u⟫_ℝ = -‖u‖ := by
    simp only [w, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    field_simp [hunorm.ne']
  have hrw : ⟪r - w, u⟫_ℝ ≤ ε := by
    calc ⟪r - w, u⟫_ℝ ≤ ‖r - w‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ δ * ‖u‖ := mul_le_mul_of_nonneg_right hr.le hunorm.le
      _ ≤ (ε / (2 * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right hδ_eps hunorm.le
      _ = ε / 2 := by field_simp [hunorm.ne']
      _ ≤ ε := by linarith
  have hdecomp : ⟪r, u⟫_ℝ = ⟪w, u⟫_ℝ + ⟪r - w, u⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  linarith

end BallLawSymmetry

/-! ### 2. Empirical Concentration Inequalities (Lemma 8) -/

section Lemma8

/-- Sample mean `n⁻¹ • ∑ i, r a i ω` of noise vectors in cluster `a`. -/
def clusterSampleMean {Ω : Type*} {k m n : ℕ}
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) (a : Fin k) :
    EuclideanSpace ℝ (Fin m) :=
  ((n : ℝ))⁻¹ • ∑ i : Fin n, r a i ω

theorem clusterSampleMean_def {Ω : Type*} {k m n : ℕ}
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) :
    clusterSampleMean r = fun ω a ↦ ((n : ℝ))⁻¹ • ∑ i : Fin n, r a i ω := by
  unfold clusterSampleMean; rfl

@[simp]
theorem clusterSampleMean_apply {Ω : Type*} {k m n : ℕ}
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) (a : Fin k) :
    clusterSampleMean r ω a = ((n : ℝ))⁻¹ • ∑ i : Fin n, r a i ω := by
  unfold clusterSampleMean; rfl

private def clusterIndexFinset (k n : ℕ) (a : Fin k) : Finset (Σ _ : Fin k, Fin n) :=
  Finset.univ.map ⟨fun i : Fin n ↦ (⟨a, i⟩ : Σ _ : Fin k, Fin n),
    fun _ _ h ↦ by cases h; rfl⟩

private lemma clusterCentroid_stochasticBallPoint {Ω : Type*} {k m n : ℕ} (hn : 1 ≤ n)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) (a : Fin k) :
    clusterCentroid (stochasticBallPoint γ r ω) (clusterIndexFinset k n a) =
      clusterSampleMean r ω a + γ a := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [clusterCentroid_def]
  have hcard : (clusterIndexFinset k n a).card = n := by simp [clusterIndexFinset]
  have hsum : ∑ p ∈ clusterIndexFinset k n a, stochasticBallPoint γ r ω p =
      (∑ i : Fin n, r a i ω) + (n : ℝ) • γ a := by
    rw [clusterIndexFinset, Finset.sum_map]
    change ∑ i : Fin n, stochasticBallPoint γ r ω ⟨a, i⟩ = _
    simp only [stochasticBallPoint_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hcard, hsum, smul_add, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  rfl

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

private lemma ofLp_sum_eq {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
  classical
  refine Finset.induction_on s (by simp) fun a s has ih ↦ ?_
  rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]

private lemma hoeffding_two_sided_bound {k m n : ℕ} (hn : 1 ≤ n)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB_pos : 0 < B)
    (hbnd : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ 1 → f y ∈ Set.Icc (0 : ℝ) B)
    {ε : ℝ} (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (a : Fin k)
    (hr : IsStochasticBallSample P D r) :
    P.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (r a i ω) - ∫ y, f y ∂D|} ≤
      2 * Real.exp (-(2 * ε ^ 2 / B ^ 2) * (n : ℝ)) := by
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, hmap_r, hindep_r⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ : ℝ := ∫ y, f y ∂D
  let thresh : ℝ := (n : ℝ) * ε
  have hthresh_nonneg : 0 ≤ thresh := by positivity
  have hsub : {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (r a i ω) - μ|} ⊆
      {ω | thresh ≤ ∑ i : Fin n, (f (r a i ω) - μ)} ∪
        {ω | thresh ≤ ∑ i : Fin n, -(f (r a i ω) - μ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have hsum_eq : ∑ i : Fin n, (f (r a i ω) - μ) =
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, f (r a i ω) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_ne]
    have habs : thresh ≤ |∑ i : Fin n, (f (r a i ω) - μ)| := by
      rw [hsum_eq, abs_mul, abs_of_nonneg hn_pos.le]
      exact mul_le_mul_of_nonneg_left hω hn_pos.le
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using hneg)
  let cparam : NNReal := ⟨B ^ 2 / 4, by positivity⟩
  have hcparam_coe : (cparam : ℝ) = B ^ 2 / 4 := rfl
  have hsubG (i : Fin n) :
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ f (r a i ω) - μ) cparam P := by
    have hmeas_i : AEMeasurable (fun ω ↦ f (r a i ω)) P :=
      (hf_meas.comp (hmeas_r a i)).aemeasurable
    have hbnd_i : ∀ᵐ ω ∂P, f (r a i ω) ∈ Set.Icc (0 : ℝ) B := by
      have hae_D : ∀ᵐ y ∂D, ‖y‖ ≤ 1 := ((isStochasticBallLaw_def D).mp hD).2.1
      rw [← hmap_r a i] at hae_D
      filter_upwards [ae_of_ae_map (hmeas_r a i).aemeasurable hae_D] with ω hω using hbnd _ hω
    have hmean_i : P[fun ω ↦ f (r a i ω)] = μ := by
      change ∫ ω, f (r a i ω) ∂P = μ
      rw [← integral_map (hmeas_r a i).aemeasurable hf_meas.aestronglyMeasurable, hmap_r a i]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas_i hbnd_i
    rw [hmean_i] at hsg
    have hc : ((‖B - (0 : ℝ)‖₊ / 2) ^ 2 : NNReal) = cparam := by
      ext
      rw [hcparam_coe]
      simp only [sub_zero, coe_nnNorm, Real.norm_of_nonneg hB_pos.le, NNReal.coe_pow,
        NNReal.coe_div, NNReal.coe_ofNat]
      ring
    rwa [hc] at hsg
  have hindep_a : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ r a i) P :=
    hindep_r.precomp (g := fun i : Fin n ↦ (a, i)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hindep_f : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ fun ω ↦ f (r a i ω) - μ) P :=
    hindep_a.comp (fun _ ↦ fun y ↦ f y - μ) (fun _ ↦ hf_meas.sub_const μ)
  have hindep_neg : ProbabilityTheory.iIndepFun
      (fun i : Fin n ↦ fun ω ↦ -(f (r a i ω) - μ)) P :=
    hindep_a.comp (fun _ ↦ fun y ↦ -(f y - μ)) (fun _ ↦ (hf_meas.sub_const μ).neg)
  have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_f (s := Finset.univ) (fun i _ ↦ hsubG i) hthresh_nonneg
  have h2 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_neg (s := Finset.univ) (fun i _ ↦ (hsubG i).neg) hthresh_nonneg
  have hexp_eq : -thresh ^ 2 / (2 * ((∑ _ : Fin n, cparam : NNReal) : ℝ)) =
      -(2 * ε ^ 2 / B ^ 2) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, hcparam_coe]
    dsimp [thresh]
    field_simp [hn_ne, hB_pos.ne']
    ring
  rw [hexp_eq] at h1 h2
  calc P.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, f (r a i ω) - μ|}
      ≤ P.real ({ω | thresh ≤ ∑ i : Fin n, (f (r a i ω) - μ)} ∪
          {ω | thresh ≤ ∑ i : Fin n, -(f (r a i ω) - μ)}) := prob_measureReal_mono hP hsub
    _ ≤ P.real {ω | thresh ≤ ∑ i : Fin n, (f (r a i ω) - μ)} +
          P.real {ω | thresh ≤ ∑ i : Fin n, -(f (r a i ω) - μ)} :=
        prob_measureReal_union_le hP _ _
    _ ≤ Real.exp (-(2 * ε ^ 2 / B ^ 2) * (n : ℝ)) +
          Real.exp (-(2 * ε ^ 2 / B ^ 2) * (n : ℝ)) := add_le_add h1 h2
    _ = 2 * Real.exp (-(2 * ε ^ 2 / B ^ 2) * (n : ℝ)) := by ring

/-- Concentration of the empirical cluster noise mean `clusterSampleMean r ω a` around `0`
(Lemma 8, Eq. (17)). -/
theorem concentration_empirical_center {k m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (a : Fin k),
      IsStochasticBallSample P D r →
      P.real {ω | ε ≤ ‖clusterSampleMean r ω a‖} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨2 * (m : ℝ), by positivity, ε ^ 2 / (2 * (m : ℝ)), by positivity, ?_⟩
  intro n hn Ω _ P r a hr
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, hmap_r, hindep_r⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let thresh : ℝ := (n : ℝ) * (ε / Real.sqrt (m : ℝ))
  have hthresh_nonneg : 0 ≤ thresh := by positivity
  have hsub : {ω | ε ≤ ‖clusterSampleMean r ω a‖} ⊆
      ⋃ j : Fin m, ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
        {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hsq : ε ^ 2 ≤ ‖clusterSampleMean r ω a‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hε.le, abs_of_nonneg (norm_nonneg _)])
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    have hex_j : ∃ j : Fin m, ε ^ 2 / (m : ℝ) ≤ (clusterSampleMean r ω a).ofLp j ^ 2 := by
      by_contra hall; push Not at hall
      have hlt : ∑ j : Fin m, (clusterSampleMean r ω a).ofLp j ^ 2 <
          ∑ _ : Fin m, ε ^ 2 / (m : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hm_ne] at hlt
      linarith
    obtain ⟨j, hj⟩ := hex_j
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨j, ?_⟩
    have hj_abs : ε / Real.sqrt (m : ℝ) ≤ |(clusterSampleMean r ω a).ofLp j| := by
      have hsq_eq : (ε / Real.sqrt (m : ℝ)) ^ 2 = ε ^ 2 / (m : ℝ) := by
        rw [div_pow, Real.sq_sqrt hm_pos.le]
      rw [← hsq_eq] at hj
      have habs := sq_le_sq.mp hj
      rwa [abs_of_nonneg (by positivity)] at habs
    have hcoord_eq : (clusterSampleMean r ω a).ofLp j =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (r a i ω).ofLp j := by
      rw [clusterSampleMean_apply, PiLp.smul_apply, smul_eq_mul, ofLp_sum_eq]
    rw [hcoord_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hj_abs
    have hmul : thresh ≤ |∑ i : Fin n, (r a i ω).ofLp j| := by
      dsimp [thresh]
      have h1 := mul_le_mul_of_nonneg_left hj_abs hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at h1
    rcases le_abs.mp hmul with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using hneg)
  have hcoord_bound (j : Fin m) :
      P.real {ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ≤
        Real.exp (-(ε ^ 2 / (2 * (m : ℝ))) * (n : ℝ)) ∧
      P.real {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j} ≤
        Real.exp (-(ε ^ 2 / (2 * (m : ℝ))) * (n : ℝ)) := by
    let proj : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ y.ofLp j
    have hproj_meas : Measurable proj := (PiLp.continuous_apply 2 _ j).measurable
    have hindep_a : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ r a i) P :=
      hindep_r.precomp (g := fun i : Fin n ↦ (a, i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hsubG (i : Fin n) :
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ (r a i ω).ofLp j) 1 P := by
      have hmeas_i : AEMeasurable (fun ω ↦ (r a i ω).ofLp j) P :=
        (hproj_meas.comp (hmeas_r a i)).aemeasurable
      have hbnd_i : ∀ᵐ ω ∂P, (r a i ω).ofLp j ∈ Set.Icc (-1 : ℝ) 1 := by
        filter_upwards [ae_ball_norm_le_one hr] with ω hω
        rw [Set.mem_Icc, ← abs_le]
        exact (PiLp.norm_apply_le (r a i ω) j).trans (hω a i)
      have hmean_i : P[fun ω ↦ (r a i ω).ofLp j] = 0 := by
        change ∫ ω, proj (r a i ω) ∂P = 0
        rw [← integral_map (hmeas_r a i).aemeasurable hproj_meas.aestronglyMeasurable,
          hmap_r a i]
        have hinner : proj = fun y : EuclideanSpace ℝ (Fin m) ↦
            ⟪y, EuclideanSpace.basisFun (Fin m) ℝ j⟫_ℝ := by
          ext y; rw [real_inner_comm, EuclideanSpace.basisFun_inner]
        rw [hinner]
        exact integral_inner_eq_zero hD _
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        hmeas_i hbnd_i hmean_i
      have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : NNReal) = 1 := by ext; norm_num
      rwa [hc] at hsg
    have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hindep_a.comp (fun _ ↦ proj) (fun _ ↦ hproj_meas))
      (s := Finset.univ) (fun i _ ↦ hsubG i) hthresh_nonneg
    have h2 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hindep_a.comp (fun _ ↦ fun y ↦ -proj y) (fun _ ↦ hproj_meas.neg))
      (s := Finset.univ) (fun i _ ↦ (hsubG i).neg) hthresh_nonneg
    have hexp_eq : -thresh ^ 2 / (2 * ((∑ _ : Fin n, (1 : NNReal) : NNReal) : ℝ)) =
        -(ε ^ 2 / (2 * (m : ℝ))) * (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_natCast, mul_one]
      dsimp [thresh]
      rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hn_ne, hm_ne]
    rw [hexp_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hfinset_j (F : Finset (Fin m)) :
      P.real (⋃ j ∈ F, ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
        {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j})) ≤
        ∑ j ∈ F, P.real ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
          {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j}) := by
    classical
    refine Finset.induction_on F (by simp) fun b s hbs ih ↦ ?_
    rw [Finset.set_biUnion_insert, Finset.sum_insert hbs]
    exact (prob_measureReal_union_le hP _ _).trans (add_le_add_right ih _)
  have hunion_eq :
      (⋃ j : Fin m, ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
        {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j})) =
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
        {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j})) := by simp
  calc P.real {ω | ε ≤ ‖clusterSampleMean r ω a‖}
      ≤ P.real (⋃ j : Fin m, ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
          {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j})) := prob_measureReal_mono hP hsub
    _ ≤ ∑ j : Fin m, P.real ({ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} ∪
          {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j}) := by
        rw [hunion_eq]; exact hfinset_j Finset.univ
    _ ≤ ∑ j : Fin m, (P.real {ω | thresh ≤ ∑ i : Fin n, (r a i ω).ofLp j} +
          P.real {ω | thresh ≤ ∑ i : Fin n, -(r a i ω).ofLp j}) :=
        Finset.sum_le_sum fun j _ ↦ prob_measureReal_union_le hP _ _
    _ ≤ ∑ _ : Fin m, (Real.exp (-(ε ^ 2 / (2 * (m : ℝ))) * (n : ℝ)) +
          Real.exp (-(ε ^ 2 / (2 * (m : ℝ))) * (n : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ add_le_add (hcoord_bound j).1 (hcoord_bound j).2
    _ = 2 * (m : ℝ) * Real.exp (-(ε ^ 2 / (2 * (m : ℝ))) * (n : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Concentration of the empirical cluster centroid `c_a` around `γ_a` (Lemma 8, Eq. (17)). -/
theorem concentration_empirical_centroid {k m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (a : Fin k),
      IsStochasticBallSample P D r →
      P.real {ω | ε ≤ ‖clusterCentroid (stochasticBallPoint γ r ω)
        (Finset.univ.map ⟨fun i : Fin n ↦ (⟨a, i⟩ : Σ _ : Fin k, Fin n),
          fun _ _ h ↦ by cases h; rfl⟩) - γ a‖} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ := concentration_empirical_center (k := k) hm hD hε
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn Ω _ P r a hr ↦ ?_⟩
  have hset : {ω | ε ≤ ‖clusterCentroid (stochasticBallPoint γ r ω)
      (Finset.univ.map ⟨fun i : Fin n ↦ (⟨a, i⟩ : Σ _ : Fin k, Fin n),
        fun _ _ h ↦ by cases h; rfl⟩) - γ a‖} =
      {ω | ε ≤ ‖clusterSampleMean r ω a‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hcent := clusterCentroid_stochasticBallPoint hn γ r ω a
    change ε ≤ ‖clusterCentroid (stochasticBallPoint γ r ω)
      (clusterIndexFinset k n a) - γ a‖ ↔ _
    rw [hcent, add_sub_cancel_right]
  rw [hset]
  exact hbound n hn P r a hr

/-- Concentration of the empirical average squared radius `n⁻¹ ∑ i, ‖r_{a,i}‖^2` around
`𝔼 ‖r‖^2` (Lemma 8, Eq. (18)). -/
theorem concentration_empirical_radius_sq {k m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (a : Fin k),
      IsStochasticBallSample P D r →
      P.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ‖r a i ω‖ ^ 2 - ∫ y, ‖y‖ ^ 2 ∂D|} ≤
        c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  refine ⟨2, by positivity, 2 * ε ^ 2 / 1 ^ 2, by positivity, fun n hn Ω _ P r a hr ↦ ?_⟩
  exact hoeffding_two_sided_bound hn hD (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin m) ↦
    ‖y‖ ^ 2) zero_lt_one (fun y hy ↦ ⟨sq_nonneg _, by nlinarith [norm_nonneg y]⟩) hε P r a hr

/-- Concentration of the empirical average squared distance from the midpoint `O_{ab}`
(Lemma 8, Eq. (19)). -/
theorem concentration_empirical_midpoint_sq {k m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (a b : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      let mid := (1 / 2 : ℝ) • (γ a + γ b)
      P.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ‖(r a i ω + γ a) - mid‖ ^ 2 -
        ∫ y, ‖y + γ a - mid‖ ^ 2 ∂D|} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  let mid := (1 / 2 : ℝ) • (γ a + γ b)
  let B : ℝ := (1 + ‖γ a - γ b‖ / 2) ^ 2
  have hB_pos : 0 < B := by
    have h1 : 1 ≤ 1 + ‖γ a - γ b‖ / 2 := by linarith [norm_nonneg (γ a - γ b)]
    dsimp [B]; positivity
  refine ⟨2, by positivity, 2 * ε ^ 2 / B ^ 2, by positivity, fun n hn Ω _ P r hr ↦ ?_⟩
  refine hoeffding_two_sided_bound hn hD
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y + γ a - mid‖ ^ 2)
    hB_pos (fun y hy ↦ ⟨sq_nonneg _, ?_⟩) hε P r a hr
  have hshift : y + γ a - mid = y + (1 / 2 : ℝ) • (γ a - γ b) := by dsimp [mid]; module
  have hnorm_le : ‖y + γ a - mid‖ ≤ 1 + ‖γ a - γ b‖ / 2 := by
    calc ‖y + γ a - mid‖
        = ‖y + (1 / 2 : ℝ) • (γ a - γ b)‖ := by rw [hshift]
      _ ≤ ‖y‖ + ‖(1 / 2 : ℝ) • (γ a - γ b)‖ := norm_add_le _ _
      _ = ‖y‖ + ‖γ a - γ b‖ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ 1 + ‖γ a - γ b‖ / 2 := add_le_add_left hy _
  dsimp [B]
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])

end Lemma8

/-! ### 3. Difference of Inter-Cluster and Intra-Cluster Distances (Lemma 9) -/

section Lemma9

/-- Remainder term `q_i` in the distance difference decomposition
`D^{(a,b)} 1 - D^{(a,a)} 1 = 4 n p + q` (Lemma 9). -/
def diffDistRemainder {Ω : Type*} {k m n : ℕ}
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (a b : Fin k) (ω : Ω) (i : Fin n) : ℝ :=
  let x := stochasticBallPoint γ r ω
  let mid := (1 / 2 : ℝ) • (γ a + γ b)
  2 * (n : ℝ) * ⟪x ⟨a, i⟩ - mid,
    (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)⟫_ℝ +
    (∑ j : Fin n, ‖x ⟨b, j⟩ - mid‖ ^ 2 - ∑ j : Fin n, ‖x ⟨a, j⟩ - mid‖ ^ 2)

theorem diffDistRemainder_def {Ω : Type*} {k m n : ℕ}
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (a b : Fin k) (ω : Ω) (i : Fin n) :
    diffDistRemainder γ r a b ω i =
      let x := stochasticBallPoint γ r ω
      let mid := (1 / 2 : ℝ) • (γ a + γ b)
      2 * (n : ℝ) * ⟪x ⟨a, i⟩ - mid,
        (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)⟫_ℝ +
        (∑ j : Fin n, ‖x ⟨b, j⟩ - mid‖ ^ 2 - ∑ j : Fin n, ‖x ⟨a, j⟩ - mid‖ ^ 2) := by
  unfold diffDistRemainder; rfl

private lemma sum_sub_midpoint_eq {Ω : Type*} {k m n : ℕ} (hn : 1 ≤ n)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (ω : Ω) (a : Fin k) (mid : EuclideanSpace ℝ (Fin m)) :
    ∑ j : Fin n, (stochasticBallPoint γ r ω ⟨a, j⟩ - mid) =
      (n : ℝ) • (clusterSampleMean r ω a + γ a - mid) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [stochasticBallPoint_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, clusterSampleMean_apply,
    smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- Exact algebraic decomposition of `(D^{(a,b)} 1 - D^{(a,a)} 1)_i` (Lemma 9). -/
theorem difference_of_distances_eq {Ω : Type*} {k m n : ℕ} (hn : 1 ≤ n)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (a b : Fin k) (ω : Ω) (i : Fin n) :
    let x := stochasticBallPoint γ r ω
    let Dmat := sqDistMatrix x
    let mid := (1 / 2 : ℝ) • (γ a + γ b)
    let Δab := ‖γ a - γ b‖
    (blockOf Dmat a b *ᵥ onesVec (Fin n)) i - (blockOf Dmat a a *ᵥ onesVec (Fin n)) i =
      4 * (n : ℝ) * (⟪r a i ω, γ a - mid⟫_ℝ + Δab ^ 2 / 4) +
        diffDistRemainder γ r a b ω i := by
  dsimp only
  rw [diffDistRemainder_def]
  dsimp only
  set x := stochasticBallPoint γ r ω
  set mid := (1 / 2 : ℝ) • (γ a + γ b)
  set Δab := ‖γ a - γ b‖
  have hrow (c : Fin k) :
      (blockOf (sqDistMatrix x) a c *ᵥ onesVec (Fin n)) i =
        (n : ℝ) * ‖x ⟨a, i⟩ - mid‖ ^ 2 -
          2 * ⟪x ⟨a, i⟩ - mid, ∑ j : Fin n, (x ⟨c, j⟩ - mid)⟫_ℝ +
          ∑ j : Fin n, ‖x ⟨c, j⟩ - mid‖ ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, blockOf_apply, sqDistMatrix_apply, onesVec_apply, mul_one]
    have hsq (j : Fin n) :
        ‖x ⟨a, i⟩ - x ⟨c, j⟩‖ ^ 2 =
          ‖x ⟨a, i⟩ - mid‖ ^ 2 - 2 * ⟪x ⟨a, i⟩ - mid, x ⟨c, j⟩ - mid⟫_ℝ +
            ‖x ⟨c, j⟩ - mid‖ ^ 2 := by
      have hsub : x ⟨a, i⟩ - x ⟨c, j⟩ = (x ⟨a, i⟩ - mid) - (x ⟨c, j⟩ - mid) := by abel
      rw [hsub, norm_sub_sq_real]
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
  rw [hrow b, hrow a, sum_sub_midpoint_eq hn γ r ω a mid, sum_sub_midpoint_eq hn γ r ω b mid]
  have hdiff_inner :
      ((n : ℝ) * ‖x ⟨a, i⟩ - mid‖ ^ 2 -
          2 * ⟪x ⟨a, i⟩ - mid, (n : ℝ) • (clusterSampleMean r ω b + γ b - mid)⟫_ℝ +
          ∑ j : Fin n, ‖x ⟨b, j⟩ - mid‖ ^ 2) -
        ((n : ℝ) * ‖x ⟨a, i⟩ - mid‖ ^ 2 -
          2 * ⟪x ⟨a, i⟩ - mid, (n : ℝ) • (clusterSampleMean r ω a + γ a - mid)⟫_ℝ +
          ∑ j : Fin n, ‖x ⟨a, j⟩ - mid‖ ^ 2) =
      2 * (n : ℝ) * ⟪x ⟨a, i⟩ - mid,
          (clusterSampleMean r ω a + γ a) - (clusterSampleMean r ω b + γ b)⟫_ℝ +
        (∑ j : Fin n, ‖x ⟨b, j⟩ - mid‖ ^ 2 - ∑ j : Fin n, ‖x ⟨a, j⟩ - mid‖ ^ 2) := by
    have hsub_mid :
        (clusterSampleMean r ω a + γ a - mid) - (clusterSampleMean r ω b + γ b - mid) =
        (clusterSampleMean r ω a + γ a) - (clusterSampleMean r ω b + γ b) := by abel
    rw [← hsub_mid, inner_sub_right, inner_smul_right, inner_smul_right]
    ring
  rw [hdiff_inner]
  have hsplit :
      ⟪x ⟨a, i⟩ - mid, (clusterSampleMean r ω a + γ a) - (clusterSampleMean r ω b + γ b)⟫_ℝ =
        ⟪x ⟨a, i⟩ - mid, γ a - γ b⟫_ℝ +
        ⟪x ⟨a, i⟩ - mid,
          (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  rw [hsplit]
  have hmain :
      2 * (n : ℝ) * ⟪x ⟨a, i⟩ - mid, γ a - γ b⟫_ℝ =
        4 * (n : ℝ) * (⟪r a i ω, γ a - mid⟫_ℝ + Δab ^ 2 / 4) := by
    have hx_decomp : x ⟨a, i⟩ - mid = r a i ω + (γ a - mid) := by
      simp [x, stochasticBallPoint_apply, add_sub_assoc]
    have hγ_double : γ a - γ b = (2 : ℝ) • (γ a - mid) := by dsimp [mid]; module
    have hγ_half : γ a - mid = (1 / 2 : ℝ) • (γ a - γ b) := by dsimp [mid]; module
    have hnorm_sq : ‖γ a - mid‖ ^ 2 = Δab ^ 2 / 4 := by
      rw [hγ_half, norm_smul, Real.norm_of_nonneg (by positivity)]
      dsimp [Δab]; ring
    rw [hx_decomp, hγ_double, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq,
      hnorm_sq]
    ring
  linarith

private lemma integral_midpoint_sq_symm {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (u v : EuclideanSpace ℝ (Fin m)) :
    let mid := (1 / 2 : ℝ) • (u + v)
    ∫ y, ‖y + u - mid‖ ^ 2 ∂D = ∫ y, ‖y + v - mid‖ ^ 2 ∂D := by
  dsimp only
  let mid := (1 / 2 : ℝ) • (u + v)
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y + u - mid‖ ^ 2) :=
    (((continuous_id.add continuous_const).sub continuous_const).norm.pow 2).measurable
  conv_lhs => rw [← map_neg_eq_self_of_isStochasticBallLaw hD]
  rw [integral_map measurable_neg.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hvec : -y + u - mid = -(y + v - mid) := by dsimp [mid]; module
  rw [hvec, norm_neg]

/-- High-probability uniform bound `|q_i| ≤ (6 + ‖γ_a - γ_b‖) n ε` on the remainder vector
in Lemma 9. -/
theorem difference_of_distances_remainder_bound {k m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (a b : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      P.real {ω | ∃ i : Fin n, (6 + ‖γ a - γ b‖) * (n : ℝ) * ε <
        |diffDistRemainder γ r a b ω i|} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨c₁_c, hc₁_c, c₂_c, hc₂_c, hconc_c⟩ := concentration_empirical_center (k := k) hm hD hε2
  obtain ⟨c₁_m1, hc₁_m1, c₂_m1, hc₂_m1, hconc_m1⟩ :=
    concentration_empirical_midpoint_sq hD γ a b hε2
  obtain ⟨c₁_m2, hc₁_m2, c₂_m2, hc₂_m2, hconc_m2⟩ :=
    concentration_empirical_midpoint_sq hD γ b a hε2
  obtain ⟨c₁_12, hc₁_12, c₂_12, hc₂_12, htail_12⟩ :=
    exp_tail_add (add_pos hc₁_c hc₁_c) hc₂_c hc₁_m1 hc₂_m1
  obtain ⟨c₁, hc₁, c₂, hc₂, htail_all⟩ :=
    exp_tail_add hc₁_12 hc₂_12 hc₁_m2 hc₂_m2
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro n hn Ω _ P r hr
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let mid := (1 / 2 : ℝ) • (γ a + γ b)
  let μ := ∫ y, ‖y + γ a - mid‖ ^ 2 ∂D
  have hμ_symm : ∫ y, ‖y + γ b - mid‖ ^ 2 ∂D = μ :=
    (integral_midpoint_sq_symm hD (γ a) (γ b)).symm
  let E₁ := {ω | ε / 2 ≤ ‖clusterSampleMean r ω a‖}
  let E₂ := {ω | ε / 2 ≤ ‖clusterSampleMean r ω b‖}
  let E₃ := {ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r a j ω + γ a) - mid‖ ^ 2 - μ|}
  let E₄ := {ω | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r b j ω + γ b) - mid‖ ^ 2 - μ|}
  let N := {ω | ¬ ∀ i : Fin n, ‖r a i ω‖ ≤ 1}
  have hN_null : P.real N = 0 := by
    have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖r a i ω‖ ≤ 1 := by
      filter_upwards [ae_ball_norm_le_one hr] with ω hω i using hω a i
    rw [Measure.real, ae_iff.mp hae_all, ENNReal.toReal_zero]
  have hsub : {ω | ∃ i : Fin n, (6 + ‖γ a - γ b‖) * (n : ℝ) * ε <
      |diffDistRemainder γ r a b ω i|} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ N := by
    intro ω ⟨i, hi⟩
    by_cases hωN : ω ∈ N; · exact Or.inr hωN
    by_cases hω1 : ω ∈ E₁; · exact Or.inl (Or.inl (Or.inl (Or.inl hω1)))
    by_cases hω2 : ω ∈ E₂; · exact Or.inl (Or.inl (Or.inl (Or.inr hω2)))
    by_cases hω3 : ω ∈ E₃; · exact Or.inl (Or.inl (Or.inr hω3))
    by_cases hω4 : ω ∈ E₄; · exact Or.inl (Or.inr hω4)
    exfalso
    simp only [N, E₁, E₂, E₃, E₄, Set.mem_ofPred_eq, not_not, not_le] at hωN hω1 hω2 hω3 hω4
    rw [diffDistRemainder_def] at hi
    dsimp only at hi
    have hx_norm : ‖stochasticBallPoint γ r ω ⟨a, i⟩ - mid‖ ≤ 1 + ‖γ a - γ b‖ / 2 := by
      have hdecomp : stochasticBallPoint γ r ω ⟨a, i⟩ - mid =
          r a i ω + (1 / 2 : ℝ) • (γ a - γ b) := by
        simp only [stochasticBallPoint_apply, mid]; module
      calc ‖stochasticBallPoint γ r ω ⟨a, i⟩ - mid‖
          = ‖r a i ω + (1 / 2 : ℝ) • (γ a - γ b)‖ := by rw [hdecomp]
        _ ≤ ‖r a i ω‖ + ‖(1 / 2 : ℝ) • (γ a - γ b)‖ := norm_add_le _ _
        _ = ‖r a i ω‖ + ‖γ a - γ b‖ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
        _ ≤ 1 + ‖γ a - γ b‖ / 2 := add_le_add_left (hωN i) _
    have hmean_diff :
        ‖(clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)‖ ≤ ε := by
      have hsub_v :
          (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b) =
          clusterSampleMean r ω a - clusterSampleMean r ω b := by abel
      rw [hsub_v]
      calc ‖clusterSampleMean r ω a - clusterSampleMean r ω b‖
          ≤ ‖clusterSampleMean r ω a‖ + ‖clusterSampleMean r ω b‖ := norm_sub_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hω1.le hω2.le
        _ = ε := add_halves ε
    have hterm1 :
        |2 * (n : ℝ) * ⟪stochasticBallPoint γ r ω ⟨a, i⟩ - mid,
          (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)⟫_ℝ| ≤
          (2 + ‖γ a - γ b‖) * (n : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * (n : ℝ) * |⟪stochasticBallPoint γ r ω ⟨a, i⟩ - mid,
            (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)⟫_ℝ|
          ≤ 2 * (n : ℝ) * (‖stochasticBallPoint γ r ω ⟨a, i⟩ - mid‖ *
              ‖(clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) -
                (γ a - γ b)‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ 2 * (n : ℝ) * ((1 + ‖γ a - γ b‖ / 2) * ε) := by gcongr
        _ = (2 + ‖γ a - γ b‖) * (n : ℝ) * ε := by ring
    have hterm2 :
        |∑ j : Fin n, ‖stochasticBallPoint γ r ω ⟨b, j⟩ - mid‖ ^ 2 -
          ∑ j : Fin n, ‖stochasticBallPoint γ r ω ⟨a, j⟩ - mid‖ ^ 2| ≤ 2 * (n : ℝ) * ε := by
      have hrew :
          ∑ j : Fin n, ‖stochasticBallPoint γ r ω ⟨b, j⟩ - mid‖ ^ 2 -
            ∑ j : Fin n, ‖stochasticBallPoint γ r ω ⟨a, j⟩ - mid‖ ^ 2 =
          (n : ℝ) * (((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r b j ω + γ b) - mid‖ ^ 2 - μ) -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r a j ω + γ a) - mid‖ ^ 2 - μ)) := by
        simp only [stochasticBallPoint_apply]; field_simp [hn_ne]; ring
      rw [hrew, abs_mul, abs_of_nonneg hn_pos.le]
      have habs2 :
          |((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r b j ω + γ b) - mid‖ ^ 2 - μ) -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r a j ω + γ a) - mid‖ ^ 2 - μ)| ≤ ε := by
        calc |((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r b j ω + γ b) - mid‖ ^ 2 - μ) -
              ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r a j ω + γ a) - mid‖ ^ 2 - μ)|
            ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r b j ω + γ b) - mid‖ ^ 2 - μ| +
              |(n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r a j ω + γ a) - mid‖ ^ 2 - μ| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hω4.le hω3.le
          _ = ε := add_halves ε
      calc (n : ℝ) * |((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r b j ω + γ b) - mid‖ ^ 2 - μ) -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖(r a j ω + γ a) - mid‖ ^ 2 - μ)|
          ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_left habs2 hn_pos.le
        _ ≤ 2 * (n : ℝ) * ε := by nlinarith
    have htri := abs_add_le
      (2 * (n : ℝ) * ⟪stochasticBallPoint γ r ω ⟨a, i⟩ - mid,
        (clusterSampleMean r ω a + γ a - (clusterSampleMean r ω b + γ b)) - (γ a - γ b)⟫_ℝ)
      (∑ j : Fin n, ‖stochasticBallPoint γ r ω ⟨b, j⟩ - mid‖ ^ 2 -
        ∑ j : Fin n, ‖stochasticBallPoint γ r ω ⟨a, j⟩ - mid‖ ^ 2)
    have hnonneg_extra : 0 ≤ 4 * (n : ℝ) * ε := by positivity
    linarith
  have hE1 : P.real E₁ ≤ c₁_c * Real.exp (-c₂_c * (n : ℝ)) := hconc_c n hn P r a hr
  have hE2 : P.real E₂ ≤ c₁_c * Real.exp (-c₂_c * (n : ℝ)) := hconc_c n hn P r b hr
  have hE3 : P.real E₃ ≤ c₁_m1 * Real.exp (-c₂_m1 * (n : ℝ)) := hconc_m1 n hn P r hr
  have hE4 : P.real E₄ ≤ c₁_m2 * Real.exp (-c₂_m2 * (n : ℝ)) := by
    have h4 := hconc_m2 n hn P r hr
    dsimp only at h4
    have hmid_ba : (1 / 2 : ℝ) • (γ b + γ a) = mid := by dsimp [mid]; rw [add_comm]
    rwa [hmid_ba, hμ_symm] at h4
  have hunion : P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ N) ≤
      P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ + P.real N := by
    have u1 := prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃ ∪ E₄) N
    have u2 := prob_measureReal_union_le hP (E₁ ∪ E₂ ∪ E₃) E₄
    have u3 := prob_measureReal_union_le hP (E₁ ∪ E₂) E₃
    have u4 := prob_measureReal_union_le hP E₁ E₂
    linarith
  calc P.real {ω | ∃ i : Fin n, (6 + ‖γ a - γ b‖) * (n : ℝ) * ε <
        |diffDistRemainder γ r a b ω i|}
      ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ N) := prob_measureReal_mono hP hsub
    _ ≤ P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ + P.real N := hunion
    _ ≤ ((c₁_c + c₁_c) * Real.exp (-c₂_c * (n : ℝ)) +
          c₁_m1 * Real.exp (-c₂_m1 * (n : ℝ))) +
          c₁_m2 * Real.exp (-c₂_m2 * (n : ℝ)) := by rw [hN_null, add_zero]; linarith
    _ ≤ c₁_12 * Real.exp (-c₂_12 * (n : ℝ)) + c₁_m2 * Real.exp (-c₂_m2 * (n : ℝ)) :=
        add_le_add_left (htail_12 n) _
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := htail_all n

end Lemma9

/-! ### 4. Within-Cluster Sums, Average Differences, and Dual `z` Bound (Lemmas 10–12) -/

section Lemmas10To12

private lemma within_cluster_sum_eq {Ω : Type*} {k m n : ℕ} (hn : 1 ≤ n)
    (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (a : Fin k) (ω : Ω) :
    (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) =
      (∑ i : Fin n, ‖r a i ω‖ ^ 2) -
        2 * (∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ) +
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖r a j ω‖ ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow (i : Fin n) :
      (n : ℝ)⁻¹ * (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n)) i =
        ‖r a i ω‖ ^ 2 - 2 * ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ +
          (n : ℝ)⁻¹ * ∑ j : Fin n, ‖r a j ω‖ ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, blockOf_apply, sqDistMatrix_apply,
      stochasticBallPoint_apply, onesVec_apply, mul_one, add_sub_add_right_eq_sub]
    have hsq (j : Fin n) :
        ‖r a i ω - r a j ω‖ ^ 2 =
          ‖r a i ω‖ ^ 2 - 2 * ⟪r a i ω, r a j ω⟫_ℝ + ‖r a j ω‖ ^ 2 := by
      rw [norm_sub_sq_real]
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    rw [clusterSampleMean_apply, inner_smul_right]
    field_simp [hn_ne]
  simp only [dotProduct, onesVec_apply, one_mul]
  conv_lhs => rw [Finset.mul_sum]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

/-- Concentration of the normalized within-cluster sum of squared distances
`n⁻¹ 1ᵀ D^{(a,a)} 1` around `2 n 𝔼 ‖r‖^2` (Lemma 10). -/
theorem within_cluster_distances_bound {k m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (a : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      P.real {ω | 4 * (n : ℝ) * ε <
        |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
          (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) -
          2 * (n : ℝ) * ∫ y, ‖y‖ ^ 2 ∂D|} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  obtain ⟨c₁_r, hc₁_r, c₂_r, hc₂_r, hconc_r⟩ := concentration_empirical_radius_sq (k := k) hD hε
  obtain ⟨c₁_c, hc₁_c, c₂_c, hc₂_c, hconc_c⟩ := concentration_empirical_center (k := k) hm hD hε
  obtain ⟨c₁, hc₁, c₂, hc₂, htail⟩ := exp_tail_add hc₁_r hc₂_r hc₁_c hc₂_c
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro n hn Ω _ P r hr
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ := ∫ y, ‖y‖ ^ 2 ∂D
  let E₁ := {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ‖r a i ω‖ ^ 2 - μ|}
  let E₂ := {ω | ε ≤ ‖clusterSampleMean r ω a‖}
  let N := {ω | ¬ ∀ i : Fin n, ‖r a i ω‖ ≤ 1}
  have hN_null : P.real N = 0 := by
    have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖r a i ω‖ ≤ 1 := by
      filter_upwards [ae_ball_norm_le_one hr] with ω hω i using hω a i
    rw [Measure.real, ae_iff.mp hae_all, ENNReal.toReal_zero]
  have hsub : {ω | 4 * (n : ℝ) * ε <
      |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
        (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) -
        2 * (n : ℝ) * μ|} ⊆ E₁ ∪ E₂ ∪ N := by
    intro ω hω
    by_cases hωN : ω ∈ N; · exact Or.inr hωN
    by_cases hω1 : ω ∈ E₁; · exact Or.inl (Or.inl hω1)
    by_cases hω2 : ω ∈ E₂; · exact Or.inl (Or.inr hω2)
    exfalso
    simp only [N, E₁, E₂, Set.mem_ofPred_eq, not_not, not_le] at hωN hω1 hω2 hω
    rw [within_cluster_sum_eq hn γ r a ω] at hω
    have hdecomp :
        ((∑ i : Fin n, ‖r a i ω‖ ^ 2) -
            2 * (∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ) +
            (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖r a j ω‖ ^ 2)) -
          2 * (n : ℝ) * μ =
        ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖r a i ω‖ ^ 2 - μ) +
            (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖r a j ω‖ ^ 2 - μ)) -
          2 * (∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ) := by
      field_simp [hn_ne]; ring
    rw [hdecomp] at hω
    have h1 : |(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖r a i ω‖ ^ 2 - μ)| ≤ (n : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg hn_pos.le]
      exact mul_le_mul_of_nonneg_left hω1.le hn_pos.le
    have h2 : |2 * (∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ)| ≤ 2 * (n : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_le : |∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ| ≤ (n : ℝ) * ε := by
        calc |∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ|
            ≤ ∑ i : Fin n, |⟪r a i ω, clusterSampleMean r ω a⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ‖r a i ω‖ * ‖clusterSampleMean r ω a‖ :=
              Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _
          _ ≤ ∑ _ : Fin n, 1 * ε :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul (hωN i) hω2.le (norm_nonneg _) zero_le_one
          _ = (n : ℝ) * ε := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      linarith
    have htri1 := abs_sub
      ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖r a i ω‖ ^ 2 - μ) +
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖r a j ω‖ ^ 2 - μ))
      (2 * (∑ i : Fin n, ⟪r a i ω, clusterSampleMean r ω a⟫_ℝ))
    have htri2 := abs_add_le
      ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖r a i ω‖ ^ 2 - μ))
      ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖r a j ω‖ ^ 2 - μ))
    linarith
  have hE1 : P.real E₁ ≤ c₁_r * Real.exp (-c₂_r * (n : ℝ)) := hconc_r n hn P r a hr
  have hE2 : P.real E₂ ≤ c₁_c * Real.exp (-c₂_c * (n : ℝ)) := hconc_c n hn P r a hr
  have hunion : P.real (E₁ ∪ E₂ ∪ N) ≤ P.real E₁ + P.real E₂ + P.real N := by
    have u1 := prob_measureReal_union_le hP (E₁ ∪ E₂) N
    have u2 := prob_measureReal_union_le hP E₁ E₂
    linarith
  calc P.real {ω | 4 * (n : ℝ) * ε <
        |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
          (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) -
          2 * (n : ℝ) * μ|}
      ≤ P.real (E₁ ∪ E₂ ∪ N) := prob_measureReal_mono hP hsub
    _ ≤ P.real E₁ + P.real E₂ + P.real N := hunion
    _ ≤ c₁_r * Real.exp (-c₂_r * (n : ℝ)) + c₁_c * Real.exp (-c₂_c * (n : ℝ)) := by
        rw [hN_null, add_zero]; linarith
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := htail n

/-- High-probability lower bound
`1ᵀ D^{(a,b)} 1 - 1ᵀ D^{(a,a)} 1 ≥ n^2 Δ_{ab}^2 - (6 + 3 Δ_{ab}) n^2 ε` (Lemma 11). -/
theorem difference_of_average_distances_bound {k m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (a b : Fin k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      P.real {ω | (onesVec (Fin n) ⬝ᵥ
        (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a b *ᵥ onesVec (Fin n))) -
        (onesVec (Fin n) ⬝ᵥ
        (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) <
        (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 - (6 + 3 * ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε} ≤
        c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨c₁_8, hc₁_8, c₂_8, hc₂_8, hrem⟩ :=
    difference_of_distances_remainder_bound hm hD γ a b hε
  obtain ⟨c₁_c, hc₁_c, c₂_c, hc₂_c, hconc_c⟩ :=
    concentration_empirical_center (k := k) hm hD hε2
  obtain ⟨c₁, hc₁, c₂, hc₂, htail⟩ := exp_tail_add hc₁_8 hc₂_8 hc₁_c hc₂_c
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro n hn Ω _ P r hr
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let E₁ := {ω | ∃ i : Fin n, (6 + ‖γ a - γ b‖) * (n : ℝ) * ε <
    |diffDistRemainder γ r a b ω i|}
  let E₂ := {ω | ε / 2 ≤ ‖clusterSampleMean r ω a‖}
  have hsub : {ω | (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a b *ᵥ onesVec (Fin n))) -
      (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) <
      (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 - (6 + 3 * ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_cases hω1 : ω ∈ E₁; · exact Or.inl hω1
    by_cases hω2 : ω ∈ E₂; · exact Or.inr hω2
    exfalso
    simp only [E₁, E₂, Set.mem_ofPred_eq, not_exists, not_lt, not_le] at hω1 hω2 hω
    let mid := (1 / 2 : ℝ) • (γ a + γ b)
    have hsum_diff :
        (onesVec (Fin n) ⬝ᵥ
          (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a b *ᵥ onesVec (Fin n))) -
        (onesVec (Fin n) ⬝ᵥ
          (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) =
        4 * (n : ℝ) ^ 2 * ⟪clusterSampleMean r ω a, γ a - mid⟫_ℝ +
          (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 + ∑ i : Fin n, diffDistRemainder γ r a b ω i := by
      simp only [dotProduct, onesVec_apply, one_mul, ← Finset.sum_sub_distrib]
      have hterm (i : Fin n) := difference_of_distances_eq hn γ r a b ω i
      dsimp only at hterm
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← sum_inner,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        clusterSampleMean_apply, inner_smul_left, starRingEnd_apply, star_trivial]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]; ring
    rw [hsum_diff] at hω
    have hmid_norm : ‖γ a - mid‖ = ‖γ a - γ b‖ / 2 := by
      have hhalf : γ a - mid = (1 / 2 : ℝ) • (γ a - γ b) := by dsimp [mid]; module
      rw [hhalf, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
    have hinner_bnd :
        |4 * (n : ℝ) ^ 2 * ⟪clusterSampleMean r ω a, γ a - mid⟫_ℝ| ≤
          ‖γ a - γ b‖ * (n : ℝ) ^ 2 * ε := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 4 * (n : ℝ) ^ 2 * |⟪clusterSampleMean r ω a, γ a - mid⟫_ℝ|
          ≤ 4 * (n : ℝ) ^ 2 * (‖clusterSampleMean r ω a‖ * ‖γ a - mid‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ 4 * (n : ℝ) ^ 2 * ((ε / 2) * (‖γ a - γ b‖ / 2)) := by rw [hmid_norm]; gcongr
        _ = ‖γ a - γ b‖ * (n : ℝ) ^ 2 * ε := by ring
    have hrem_bnd :
        |∑ i : Fin n, diffDistRemainder γ r a b ω i| ≤ (6 + ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε := by
      calc |∑ i : Fin n, diffDistRemainder γ r a b ω i|
          ≤ ∑ i : Fin n, |diffDistRemainder γ r a b ω i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)), (6 + ‖γ a - γ b‖) * (n : ℝ) * ε :=
            Finset.sum_le_sum fun i _ ↦ hω1 i
        _ = (6 + ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h1 := (abs_le.mp hinner_bnd).1
    have h2 := (abs_le.mp hrem_bnd).1
    have hextra : 0 ≤ 2 * ‖γ a - γ b‖ * (n : ℝ) ^ 2 * ε := by positivity
    linarith
  calc P.real {ω | (onesVec (Fin n) ⬝ᵥ
        (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a b *ᵥ onesVec (Fin n))) -
        (onesVec (Fin n) ⬝ᵥ
        (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) <
        (n : ℝ) ^ 2 * ‖γ a - γ b‖ ^ 2 - (6 + 3 * ‖γ a - γ b‖) * (n : ℝ) ^ 2 * ε}
      ≤ P.real (E₁ ∪ E₂) := prob_measureReal_mono hP hsub
    _ ≤ P.real E₁ + P.real E₂ := prob_measureReal_union_le hP _ _
    _ ≤ c₁_8 * Real.exp (-c₂_8 * (n : ℝ)) + c₁_c * Real.exp (-c₂_c * (n : ℝ)) :=
        add_le_add (hrem n hn P r hr) (hconc_c n hn P r a hr)
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := htail n

private lemma blockSlackMatrix_row_sum_eq {k n : ℕ} (hn : 1 ≤ n)
    (Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ)
    (a b : Fin k) (i : Fin n) :
    (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)) i =
      ((blockOf Dmat a b *ᵥ onesVec (Fin n)) i - (blockOf Dmat a a *ᵥ onesVec (Fin n)) i) +
        (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n))) -
          (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat b b *ᵥ onesVec (Fin n)))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mulVec, dotProduct, blockOf_apply, blockSlackMatrix_apply, onesVec_apply,
    mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]; ring

private lemma le_certificateZ_of_forall_row_sum {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ) (B : ℝ)
    (hB : ∀ a b : Fin k, a ≠ b → ∀ i : Fin n,
      B ≤ (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)) i) :
    B ≤ certificateZ Dmat := by
  rw [certificateZ_def]
  dsimp only
  let S := Finset.univ.filter fun p : Σ _a : Fin k, Σ _b : Fin k, Fin n ↦ p.1 ≠ p.2.1
  have hS : S.Nonempty :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩, by simp [S, Fin.ext_iff]⟩
  split_ifs with h
  · rw [Finset.le_inf'_iff]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hratio : 2 * (n : ℝ) / ((n : ℝ) + (n : ℝ)) = 1 := by field_simp [hn_ne]; ring
    rw [hratio, one_mul]
    exact hB p.1 p.2.1 hp p.2.2
  · exact (h hS).elim

/-- Uniform high-probability lower bound on the dual certificate variable `z` (Lemma 12),
with constant `C = C(\gamma)` independent of `\varepsilon > 0`, under the sharp monotonicity
condition `1 ≤ \Delta` (satisfied whenever the balls are disjoint, `\Delta > 2`; see
`lemma_bound_on_rhs_literal_false_of_minCenterDist_lt_one` for failure when `0 < \Delta < 1`). -/
theorem bound_on_rhs {k m : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) (hΔ : 1 ≤ minCenterDist γ) :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
        IsStochasticBallSample P D r →
        P.real {ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) <
          (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε} ≤
          c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  let C : ℝ := -(10 + maxCenterDist γ)
  refine ⟨C, fun {ε} hε ↦ ?_⟩
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs, Fin.ext_iff]⟩
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  choose c₁_8 hc₁_8 c₂_8 hc₂_8 hbound_8 using
    fun p : Fin k × Fin k ↦ difference_of_distances_remainder_bound hm hD γ p.1 p.2 hε
  choose c₁_9 hc₁_9 c₂_9 hc₂_9 hbound_9 using
    fun a : Fin k ↦ within_cluster_distances_bound hm hD γ a hε
  let c₁ : ℝ := 1 + (∑ p ∈ pairs, c₁_8 p) + (∑ a : Fin k, c₁_9 a)
  have hc₁ : 0 < c₁ := by
    have hs8 : 0 ≤ ∑ p ∈ pairs, c₁_8 p := Finset.sum_nonneg fun p _ ↦ (hc₁_8 p).le
    have hs9 : 0 ≤ ∑ a : Fin k, c₁_9 a := Finset.sum_nonneg fun a _ ↦ (hc₁_9 a).le
    dsimp [c₁]; linarith
  let c₂ : ℝ := min (pairs.inf' hpairs_ne c₂_8) (Finset.univ.inf' huniv_ne c₂_9)
  have hc₂ : 0 < c₂ := lt_min
    ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hc₂_8 p)
    ((Finset.lt_inf'_iff _).mpr fun a _ ↦ hc₂_9 a)
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  intro n hn Ω _ P r hr
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ := ∫ y, ‖y‖ ^ 2 ∂D
  let E₈ (p : Fin k × Fin k) := {ω | ∃ i : Fin n, (6 + ‖γ p.1 - γ p.2‖) * (n : ℝ) * ε <
    |diffDistRemainder γ r p.1 p.2 ω i|}
  let E₉ (a : Fin k) := {ω | 4 * (n : ℝ) * ε <
    |(n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ
      (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) -
      2 * (n : ℝ) * μ|}
  let N := {ω | ¬ ∀ (a : Fin k) (i : Fin n), ‖r a i ω‖ ≤ 1}
  have hN_null : P.real N = 0 := by
    rw [Measure.real, ae_iff.mp (ae_ball_norm_le_one hr), ENNReal.toReal_zero]
  have hsub : {ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) <
      (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε} ⊆
      (⋃ p ∈ pairs, E₈ p) ∪ (⋃ a : Fin k, E₉ a) ∪ N := by
    intro ω hω
    by_cases hωN : ω ∈ N; · exact Or.inr hωN
    by_cases hω8 : ∃ p ∈ pairs, ω ∈ E₈ p
    · obtain ⟨p, hp, hωp⟩ := hω8; exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨p, hp, hωp⟩))
    by_cases hω9 : ∃ a : Fin k, ω ∈ E₉ a
    · obtain ⟨a, ha⟩ := hω9; exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, ha⟩))
    exfalso
    simp only [N, E₈, E₉, Set.mem_ofPred_eq, not_not, not_exists, not_and, not_lt] at hωN hω8 hω9 hω
    have hcert : (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε ≤
        certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) := by
      refine le_certificateZ_of_forall_row_sum hk hn _ _ fun a b hab i ↦ ?_
      have hp_mem : (a, b) ∈ pairs := by simp [pairs, hab]
      have hrem_i := hω8 (a, b) hp_mem i
      have hwa := hω9 a
      have hwb := hω9 b
      let Dmat := sqDistMatrix (stochasticBallPoint γ r ω)
      let mid := (1 / 2 : ℝ) • (γ a + γ b)
      let Δab := ‖γ a - γ b‖
      rw [blockSlackMatrix_row_sum_eq hn Dmat a b i]
      have hdiff_i := difference_of_distances_eq hn γ r a b ω i
      dsimp only at hdiff_i
      have hinner_ge : -(Δab / 2) ≤ ⟪r a i ω, γ a - mid⟫_ℝ := by
        have hmid_norm : ‖γ a - mid‖ = Δab / 2 := by
          have hhalf : γ a - mid = (1 / 2 : ℝ) • (γ a - γ b) := by dsimp [mid]; module
          rw [hhalf, norm_smul, Real.norm_of_nonneg (by positivity)]; dsimp [Δab]; ring
        have hcs : |⟪r a i ω, γ a - mid⟫_ℝ| ≤ Δab / 2 := by
          calc |⟪r a i ω, γ a - mid⟫_ℝ|
              ≤ ‖r a i ω‖ * ‖γ a - mid‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (Δab / 2) := by
                rw [hmid_norm]; exact mul_le_mul (hωN a i) le_rfl (by positivity) zero_le_one
            _ = Δab / 2 := one_mul _
        exact (abs_le.mp hcs).1
      have hpart1 :
          (n : ℝ) * Δab * (Δab - 2) - (6 + Δab) * (n : ℝ) * ε ≤
            (blockOf Dmat a b *ᵥ onesVec (Fin n)) i -
              (blockOf Dmat a a *ᵥ onesVec (Fin n)) i := by
        rw [hdiff_i]
        have h1 := (abs_le.mp hrem_i).1
        have h2 : (n : ℝ) * Δab * (Δab - 2) ≤
            4 * (n : ℝ) * (⟪r a i ω, γ a - mid⟫_ℝ + Δab ^ 2 / 4) := by nlinarith
        linarith
      have hpart2 :
          -(4 * (n : ℝ) * ε) ≤
            (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n))) -
              (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat b b *ᵥ onesVec (Fin n)))) := by
        have ha_lo := (abs_le.mp hwa).1
        have hb_hi := (abs_le.mp hwb).2
        linarith
      have hΔ_lo : minCenterDist γ ≤ Δab := by
        rw [minCenterDist_def]; dsimp only
        split_ifs with h
        · exact Finset.inf'_le (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp_mem
        · exact (h hpairs_ne).elim
      have hΔ_hi : Δab ≤ maxCenterDist γ := by
        rw [maxCenterDist_def]; dsimp only
        split_ifs with h
        · exact Finset.le_sup' (fun p : Fin k × Fin k ↦ ‖γ p.1 - γ p.2‖) hp_mem
        · exact (h hpairs_ne).elim
      have hC_bound :
          (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε ≤
            (n : ℝ) * Δab * (Δab - 2) - (10 + Δab) * (n : ℝ) * ε := by
        have hquad : minCenterDist γ * (minCenterDist γ - 2) ≤ Δab * (Δab - 2) := by nlinarith
        have h1' : (n : ℝ) * (minCenterDist γ * (minCenterDist γ - 2)) ≤
            (n : ℝ) * (Δab * (Δab - 2)) := mul_le_mul_of_nonneg_left hquad hn_pos.le
        have h2' : C * (n : ℝ) * ε ≤ -(10 + Δab) * (n : ℝ) * ε := by
          dsimp [C]; nlinarith [mul_pos hn_pos hε]
        linarith
      linarith
    linarith
  have hfinset_pairs (F : Finset (Fin k × Fin k)) :
      P.real (⋃ p ∈ F, E₈ p) ≤ ∑ p ∈ F, P.real (E₈ p) := by
    classical
    refine Finset.induction_on F (by simp) fun q s hqs ih ↦ ?_
    rw [Finset.set_biUnion_insert, Finset.sum_insert hqs]
    exact (prob_measureReal_union_le hP _ _).trans (add_le_add_right ih _)
  have hfinset_k (F : Finset (Fin k)) :
      P.real (⋃ a ∈ F, E₉ a) ≤ ∑ a ∈ F, P.real (E₉ a) := by
    classical
    refine Finset.induction_on F (by simp) fun b s hbs ih ↦ ?_
    rw [Finset.set_biUnion_insert, Finset.sum_insert hbs]
    exact (prob_measureReal_union_le hP _ _).trans (add_le_add_right ih _)
  have hsum8 :
      P.real (⋃ p ∈ pairs, E₈ p) ≤ (∑ p ∈ pairs, c₁_8 p) * Real.exp (-c₂ * (n : ℝ)) := by
    calc P.real (⋃ p ∈ pairs, E₈ p)
        ≤ ∑ p ∈ pairs, P.real (E₈ p) := hfinset_pairs pairs
      _ ≤ ∑ p ∈ pairs, c₁_8 p * Real.exp (-c₂_8 p * (n : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ hbound_8 p n hn P r hr
      _ ≤ ∑ p ∈ pairs, c₁_8 p * Real.exp (-c₂ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (hc₁_8 p).le
          have hc2_le : c₂ ≤ c₂_8 p := (min_le_left _ _).trans (Finset.inf'_le c₂_8 hp)
          nlinarith
      _ = (∑ p ∈ pairs, c₁_8 p) * Real.exp (-c₂ * (n : ℝ)) := (Finset.sum_mul _ _ _).symm
  have hsum9 :
      P.real (⋃ a : Fin k, E₉ a) ≤ (∑ a : Fin k, c₁_9 a) * Real.exp (-c₂ * (n : ℝ)) := by
    have huniv9 : (⋃ a : Fin k, E₉ a) = ⋃ a ∈ (Finset.univ : Finset (Fin k)), E₉ a := by simp
    calc P.real (⋃ a : Fin k, E₉ a)
        ≤ ∑ a : Fin k, P.real (E₉ a) := by rw [huniv9]; exact hfinset_k Finset.univ
      _ ≤ ∑ a : Fin k, c₁_9 a * Real.exp (-c₂_9 a * (n : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ hbound_9 a n hn P r hr
      _ ≤ ∑ a : Fin k, c₁_9 a * Real.exp (-c₂ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (hc₁_9 a).le
          have hc2_le : c₂ ≤ c₂_9 a :=
            (min_le_right _ _).trans (Finset.inf'_le c₂_9 (Finset.mem_univ a))
          nlinarith
      _ = (∑ a : Fin k, c₁_9 a) * Real.exp (-c₂ * (n : ℝ)) := (Finset.sum_mul _ _ _).symm
  have hunion : P.real ((⋃ p ∈ pairs, E₈ p) ∪ (⋃ a : Fin k, E₉ a) ∪ N) ≤
      P.real (⋃ p ∈ pairs, E₈ p) + P.real (⋃ a : Fin k, E₉ a) + P.real N := by
    have u1 := prob_measureReal_union_le hP ((⋃ p ∈ pairs, E₈ p) ∪ (⋃ a : Fin k, E₉ a)) N
    have u2 := prob_measureReal_union_le hP (⋃ p ∈ pairs, E₈ p) (⋃ a : Fin k, E₉ a)
    linarith
  have hexp_pos : 0 < Real.exp (-c₂ * (n : ℝ)) := Real.exp_pos _
  calc P.real {ω | certificateZ (sqDistMatrix (stochasticBallPoint γ r ω)) <
        (n : ℝ) * minCenterDist γ * (minCenterDist γ - 2) + C * (n : ℝ) * ε}
      ≤ P.real ((⋃ p ∈ pairs, E₈ p) ∪ (⋃ a : Fin k, E₉ a) ∪ N) := prob_measureReal_mono hP hsub
    _ ≤ P.real (⋃ p ∈ pairs, E₈ p) + P.real (⋃ a : Fin k, E₉ a) + P.real N := hunion
    _ ≤ ((∑ p ∈ pairs, c₁_8 p) + (∑ a : Fin k, c₁_9 a)) * Real.exp (-c₂ * (n : ℝ)) := by
        rw [hN_null, add_zero]; linarith
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by dsimp [c₁]; nlinarith

end Lemmas10To12

end Papers.arxiv_1505_04778
