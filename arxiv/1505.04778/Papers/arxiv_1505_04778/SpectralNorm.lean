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
public import Papers.arxiv_1505_04778.NumeratorBound

/-!
# Spectral Norm Concentration for `\Psi` (Section 4, Vershynin Theorem 5.41 & Lemma 15)

Formalization of Vershynin's Theorem 5.41 for isotropic bounded rotation-invariant ball
distributions and Lemma 15 from Section 4 of
Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, and Soledad Villar,
*On the tightness of an SDP relaxation of $k$-means* (`arXiv:1505.04778v1`), proved under
standard Lean axioms.

## Main declarations

- `sampleRadiusMatrix`, `sampleRadiusMatrix_apply`: `m × (k n)` noise column matrix `R`.
- `vershynin_thm_5_41_isotropic_ball`: spectral-norm concentration
  `‖R‖ ≤ (1 + ε) √(𝔼‖r‖²) √(k n / m)` proved via spherical `ε`-net and Hoeffding bounds.
- `bound_on_spectral_norm_of_psi`: high-probability spectral-norm bound on `\Psi` (Lemma 15).

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Lemma 15 and Vershynin Theorem 5.41:
    `sampleRadiusMatrix`, `sampleRadiusMatrix_apply`, `vershynin_thm_5_41_isotropic_ball`,
    `bound_on_spectral_norm_of_psi`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ProbabilityTheory

namespace Papers.arxiv_1505_04778

/-! ### 1. Probability and Matrix Hoeffding Helpers -/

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

private lemma hoeffding_upper_prod_bound {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf_meas : Measurable f)
    (hbnd : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ 1 → f y ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m))
    (hr : IsStochasticBallSample P D r) :
    P.real {ω | (k * n : ℝ) * (∫ y, f y ∂D + δ) < ∑ q : Fin k × Fin n, f (r q.1 q.2 ω)} ≤
      Real.exp (-(2 * δ ^ 2 * (k : ℝ)) * (n : ℝ)) := by
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, hmap_r, hindep_r⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ := ∫ y, f y ∂D
  let thresh : ℝ := (k * n : ℝ) * δ
  have hthresh_nonneg : 0 ≤ thresh := by positivity
  have hsub : {ω | (k * n : ℝ) * (μ + δ) < ∑ q : Fin k × Fin n, f (r q.1 q.2 ω)} ⊆
      {ω | thresh ≤ ∑ q : Fin k × Fin n, (f (r q.1 q.2 ω) - μ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul] at hω ⊢
    dsimp [thresh]
    linarith
  let cparam : NNReal := ⟨1 / 4, by positivity⟩
  have hcparam_coe : (cparam : ℝ) = 1 / 4 := rfl
  have hsubG (q : Fin k × Fin n) :
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ f (r q.1 q.2 ω) - μ) cparam P := by
    have hmeas_q : AEMeasurable (fun ω ↦ f (r q.1 q.2 ω)) P :=
      (hf_meas.comp (hmeas_r q.1 q.2)).aemeasurable
    have hbnd_q : ∀ᵐ ω ∂P, f (r q.1 q.2 ω) ∈ Set.Icc (0 : ℝ) 1 := by
      have hae_D : ∀ᵐ y ∂D, ‖y‖ ≤ 1 := ((isStochasticBallLaw_def D).mp hD).2.1
      rw [← hmap_r q.1 q.2] at hae_D
      filter_upwards [ae_of_ae_map (hmeas_r q.1 q.2).aemeasurable hae_D] with ω hω using hbnd _ hω
    have hmean_q : P[fun ω ↦ f (r q.1 q.2 ω)] = μ := by
      change ∫ ω, f (r q.1 q.2 ω) ∂P = μ
      rw [← integral_map (hmeas_r q.1 q.2).aemeasurable hf_meas.aestronglyMeasurable,
        hmap_r q.1 q.2]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hmeas_q hbnd_q
    rw [hmean_q] at hsg
    have hc : ((‖(1 : ℝ) - (0 : ℝ)‖₊ / 2) ^ 2 : NNReal) = cparam := by
      ext
      rw [hcparam_coe]
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      ring
    rwa [hc] at hsg
  have hindep_f :
      ProbabilityTheory.iIndepFun (fun q : Fin k × Fin n ↦ fun ω ↦ f (r q.1 q.2 ω) - μ) P :=
    hindep_r.comp (fun _ ↦ fun y ↦ f y - μ) (fun _ ↦ hf_meas.sub_const μ)
  have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_f (s := Finset.univ) (fun q _ ↦ hsubG q) hthresh_nonneg
  have hexp_eq : -thresh ^ 2 / (2 * ((∑ _ : Fin k × Fin n, cparam : NNReal) : ℝ)) =
      -(2 * δ ^ 2 * (k : ℝ)) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hcparam_coe]
    dsimp [thresh]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hk_ne, hn_ne]
    ring
  rw [hexp_eq] at h1
  exact (prob_measureReal_mono hP hsub).trans h1

end Helpers

/-! ### 2. Vershynin Theorem 5.41 and Spectral Norm of `\Psi` (Lemma 15) -/

section Lemma15

/-- Sample noise matrix `R \in \mathbb{R}^{m \times kn}` whose `(a, i)`-th column is
`r_{a,i}(\omega)`. -/
def sampleRadiusMatrix {Ω : Type*} {k m n : ℕ}
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    Matrix (Fin m) (Σ _ : Fin k, Fin n) ℝ :=
  fun coord p ↦ (r p.1 p.2 ω).ofLp coord

theorem sampleRadiusMatrix_apply {Ω : Type*} {k m n : ℕ}
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω)
    (coord : Fin m) (p : Σ _ : Fin k, Fin n) :
    sampleRadiusMatrix r ω coord p = (r p.1 p.2 ω).ofLp coord := by
  unfold sampleRadiusMatrix; rfl

private lemma exists_sphere_alpha_net (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ net : Finset (EuclideanSpace ℝ (Fin m)),
      (∀ y ∈ net, ‖y‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ = 1 → ∃ y ∈ net, ‖x - y‖ ≤ α := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  obtain ⟨T, hTcov⟩ := hS_comp.elim_finite_subcover
    (fun y : S ↦ Metric.ball (y : EuclideanSpace ℝ (Fin m)) α)
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hα⟩)
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
    exact mem_sphere_zero_iff_norm.mp z.2
  · intro x hx
    have hxS : x ∈ S := by simp [S, hx]
    have hcov := hTcov hxS
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨z, hzT, hxz⟩ := hcov
    refine ⟨z.1, Finset.mem_image_of_mem _ hzT, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxz
    exact hxz.le

private lemma l2_opNorm_le_of_transpose_net {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin m) ι ℝ) {α B : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (_hB : 0 ≤ B)
    (net : Finset (EuclideanSpace ℝ (Fin m)))
    (hnet : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ = 1 → ∃ y ∈ net, ‖x - y‖ ≤ α)
    (hnet_bnd : ∀ y ∈ net, ‖WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp)‖ ≤ B) :
    (1 - α) * ‖A‖ ≤ B := by
  have _h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hAT_norm : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.l2_opNorm_conjTranspose A
  have hAT_le : ‖Aᵀ‖ ≤ (B + ‖Aᵀ‖ * α) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      let xhat : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x
      have hxhat_norm : ‖xhat‖ = 1 := by simp [xhat, norm_smul, inv_mul_cancel₀ hx_ne]
      have hx_eq : x = ‖x‖ • xhat := by simp [xhat, smul_smul, mul_inv_cancel₀ hx_ne]
      obtain ⟨y, hy_mem, hxy⟩ := hnet xhat hxhat_norm
      have hsplit : WithLp.toLp 2 (Aᵀ *ᵥ xhat.ofLp) =
          WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) + WithLp.toLp 2 (Aᵀ *ᵥ (xhat - y).ofLp) := by
        ext p
        change (Aᵀ *ᵥ xhat.ofLp) p = (Aᵀ *ᵥ y.ofLp) p + (Aᵀ *ᵥ (xhat - y).ofLp) p
        have hxhat_decomp : xhat.ofLp = y.ofLp + (xhat - y).ofLp := by
          ext i; simp
        rw [hxhat_decomp, Matrix.mulVec_add, Pi.add_apply]
      have hxhat_bnd : ‖WithLp.toLp 2 (Aᵀ *ᵥ xhat.ofLp)‖ ≤ B + ‖Aᵀ‖ * α := by
        rw [hsplit]
        calc ‖WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) + WithLp.toLp 2 (Aᵀ *ᵥ (xhat - y).ofLp)‖
            ≤ ‖WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp)‖ + ‖WithLp.toLp 2 (Aᵀ *ᵥ (xhat - y).ofLp)‖ :=
              norm_add_le _ _
          _ ≤ B + ‖Aᵀ‖ * ‖xhat - y‖ :=
              add_le_add (hnet_bnd y hy_mem) (Matrix.l2_opNorm_mulVec Aᵀ (xhat - y))
          _ ≤ B + ‖Aᵀ‖ * α := by
              gcongr
      have hscale : WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp) = ‖x‖ • WithLp.toLp 2 (Aᵀ *ᵥ xhat.ofLp) := by
        ext p
        change (Aᵀ *ᵥ x.ofLp) p = ‖x‖ * (Aᵀ *ᵥ xhat.ofLp) p
        have h1 : x.ofLp = ‖x‖ • xhat.ofLp := by
          conv_lhs => rw [hx_eq]
          rfl
        rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      change ‖WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)‖ ≤ (B + ‖Aᵀ‖ * α) * ‖x‖
      rw [hscale, norm_smul, Real.norm_of_nonneg hx_pos.le]
      calc ‖x‖ * ‖WithLp.toLp 2 (Aᵀ *ᵥ xhat.ofLp)‖
          ≤ ‖x‖ * (B + ‖Aᵀ‖ * α) := mul_le_mul_of_nonneg_left hxhat_bnd hx_pos.le
        _ = (B + ‖Aᵀ‖ * α) * ‖x‖ := mul_comm _ _
  rw [← hAT_norm]
  linarith

/-- Spectral norm concentration for random matrices with independent isotropic bounded
rotation-invariant columns (Vershynin Theorem 5.41 specialized to admissible ball laws). -/
theorem vershynin_thm_5_41_isotropic_ball {k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      P.real {ω | (1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) * Real.sqrt ((k * n : ℝ) / (m : ℝ)) <
        ‖sampleRadiusMatrix r ω‖} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  let σ2 : ℝ := ∫ y, ‖y‖ ^ 2 ∂D
  have hσ2_nonneg : 0 ≤ σ2 := integral_norm_sq_nonneg D
  rcases eq_or_lt_of_le hσ2_nonneg with hσ2_zero | hσ2_pos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun n hn Ω _ P r hr ↦ ?_⟩
    rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, hmap_r, _⟩
    have hae_D : ∀ᵐ y ∂D, y = 0 := by
      have _hprob_D : IsProbabilityMeasure D := ((isStochasticBallLaw_def D).mp hD).1
      have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2) D := by
        refine Integrable.of_bound (by fun_prop) 1 ?_
        filter_upwards [((isStochasticBallLaw_def D).mp hD).2.1] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg y]
      have h0 : ∀ᵐ y ∂D, ‖y‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint_sq).mp hσ2_zero.symm
      filter_upwards [h0] with y hy
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
    have hae_P : ∀ᵐ ω ∂P, ∀ (a : Fin k) (i : Fin n), r a i ω = 0 := by
      have hae_ai (p : Fin k × Fin n) : ∀ᵐ ω ∂P, r p.1 p.2 ω = 0 := by
        rw [← hmap_r p.1 p.2] at hae_D
        exact ae_of_ae_map (hmeas_r p.1 p.2).aemeasurable hae_D
      filter_upwards [ae_all_iff.mpr hae_ai] with ω hω a i using hω (a, i)
    have hsub : {ω | (1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ)) <
        ‖sampleRadiusMatrix r ω‖} ⊆ {ω | ¬ ∀ (a : Fin k) (i : Fin n), r a i ω = 0} := by
      intro ω hω hall
      simp only [Set.mem_ofPred_eq, ← hσ2_zero, Real.sqrt_zero, mul_zero, zero_mul] at hω
      have hR0 : sampleRadiusMatrix r ω = 0 := by
        ext coord p; simp [sampleRadiusMatrix_apply, hall p.1 p.2]
      rw [hR0, norm_zero] at hω
      exact lt_irrefl 0 hω
    have hnull : P.real {ω | ¬ ∀ (a : Fin k) (i : Fin n), r a i ω = 0} = 0 := by
      rw [Measure.real, ae_iff.mp hae_P, ENNReal.toReal_zero]
    exact (prob_measureReal_mono hP hsub).trans (hnull.le.trans (by positivity))
  · let α : ℝ := min (1 / 2 : ℝ) (ε / (2 * (1 + ε)))
    have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
    have hα_half : α ≤ 1 / 2 := min_le_left _ _
    have hα_lt1 : α < 1 := by linarith
    have _hα_eps : α ≤ ε / (2 * (1 + ε)) := min_le_right _ _
    obtain ⟨net, hnet_norm, hnet_cov⟩ := exists_sphere_alpha_net m hα_pos
    let η : ℝ := ε / 2
    have hη_pos : 0 < η := half_pos hε
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let δ : ℝ := η * (σ2 / (m : ℝ))
    have hδ_pos : 0 < δ := by positivity
    let c₂ : ℝ := 2 * δ ^ 2 * (k : ℝ)
    have hc₂_pos : 0 < c₂ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [c₂]; positivity
    refine ⟨(net.card : ℝ) + 1, by positivity, c₂, hc₂_pos, fun n hn Ω _ P r hr ↦ ?_⟩
    have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let thresh : ℝ := (1 + η) * (k * n : ℝ) * (σ2 / (m : ℝ))
    let E (y : EuclideanSpace ℝ (Fin m)) : Set Ω :=
      {ω | thresh < ∑ q : Fin k × Fin n, ⟪r q.1 q.2 ω, y⟫_ℝ ^ 2}
    have hsub : {ω | (1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ)) <
        ‖sampleRadiusMatrix r ω‖} ⊆ ⋃ y ∈ net, E y := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      let B : ℝ := (1 - α) * ((1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ)))
      have hB_nonneg : 0 ≤ B := by
        have : 0 < 1 - α := sub_pos.mpr hα_lt1
        dsimp [B]; positivity
      have hex_y : ∃ y ∈ net, B < ‖WithLp.toLp 2 ((sampleRadiusMatrix r ω)ᵀ *ᵥ y.ofLp)‖ := by
        by_contra hall
        push Not at hall
        have hnet_le := l2_opNorm_le_of_transpose_net (sampleRadiusMatrix r ω)
          hα_pos hα_lt1 hB_nonneg net hnet_cov hall
        have h1α : 0 < 1 - α := sub_pos.mpr hα_lt1
        dsimp [B] at hnet_le
        have hlt : (1 - α) * ((1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ))) <
            (1 - α) * ‖sampleRadiusMatrix r ω‖ :=
          mul_lt_mul_of_pos_left hω h1α
        linarith
      obtain ⟨y, hy_net, hy_gt⟩ := hex_y
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨y, hy_net, ?_⟩
      simp only [E, Set.mem_ofPred_eq]
      have hcol_sq :
          ‖WithLp.toLp 2 ((sampleRadiusMatrix r ω)ᵀ *ᵥ y.ofLp)‖ ^ 2 =
            ∑ q : Fin k × Fin n, ⟪r q.1 q.2 ω, y⟫_ℝ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have hprod_sum :
            ∑ p : Σ _ : Fin k, Fin n, ((sampleRadiusMatrix r ω)ᵀ *ᵥ y.ofLp) p ^ 2 =
              ∑ q : Fin k × Fin n, ((sampleRadiusMatrix r ω)ᵀ *ᵥ y.ofLp) ⟨q.1, q.2⟩ ^ 2 := by
          rw [Fintype.sum_sigma, Fintype.sum_prod_type]
        rw [hprod_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hinner : ((sampleRadiusMatrix r ω)ᵀ *ᵥ y.ofLp) ⟨q.1, q.2⟩ = ⟪r q.1 q.2 ω, y⟫_ℝ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sampleRadiusMatrix_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun coord _ ↦ mul_comm _ _
        rw [hinner]
      have hB_sq : thresh ≤ B ^ 2 := by
        have hprod_ge : 1 + η ≤ (1 - α) * (1 + ε) := by
          have h1 : 1 - α ≥ 1 - ε / (2 * (1 + ε)) := by linarith
          have h2 : (1 - ε / (2 * (1 + ε))) * (1 + ε) = 1 + ε / 2 := by
            have : (1 + ε) ≠ 0 := by positivity
            field_simp [this]; ring
          dsimp [η]
          nlinarith
        have hprod_sq : 1 + η ≤ ((1 - α) * (1 + ε)) ^ 2 := by nlinarith
        dsimp [B, thresh]
        calc (1 + η) * (k * n : ℝ) * (σ2 / (m : ℝ))
            ≤ ((1 - α) * (1 + ε)) ^ 2 * (k * n : ℝ) * (σ2 / (m : ℝ)) := by gcongr
          _ = ((1 - α) * (1 + ε)) ^ 2 * (Real.sqrt σ2 ^ 2) *
                (Real.sqrt ((k * n : ℝ) / (m : ℝ)) ^ 2) := by
              rw [Real.sq_sqrt hσ2_nonneg, Real.sq_sqrt (by positivity)]; ring
          _ = ((1 - α) * ((1 + ε) * Real.sqrt σ2 *
                Real.sqrt ((k * n : ℝ) / (m : ℝ)))) ^ 2 := by ring
      have hgt_sq : B ^ 2 < ‖WithLp.toLp 2 ((sampleRadiusMatrix r ω)ᵀ *ᵥ y.ofLp)‖ ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg hB_nonneg, abs_of_nonneg (norm_nonneg _)])
      linarith
    have hy_bound (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ net) :
        P.real (E y) ≤ Real.exp (-c₂ * (n : ℝ)) := by
      have hynorm : ‖y‖ = 1 := hnet_norm y hy
      have hmean : ∫ z, ⟪z, y⟫_ℝ ^ 2 ∂D = σ2 / (m : ℝ) := by
        rw [integral_inner_sq_eq hm hD y, hynorm]; dsimp [σ2]; ring
      have hbnd : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ≤ 1 → ⟪z, y⟫_ℝ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
        intro z hz
        refine ⟨sq_nonneg _, ?_⟩
        have hcs : |⟪z, y⟫_ℝ| ≤ 1 := by
          calc |⟪z, y⟫_ℝ| ≤ ‖z‖ * ‖y‖ := abs_real_inner_le_norm z y
            _ ≤ 1 * 1 := by rw [hynorm]; exact mul_le_mul hz le_rfl zero_le_one zero_le_one
            _ = 1 := one_mul 1
        nlinarith [abs_nonneg ⟪z, y⟫_ℝ, sq_abs ⟪z, y⟫_ℝ]
      have hE_eq : E y = {ω | (k * n : ℝ) * (∫ z, ⟪z, y⟫_ℝ ^ 2 ∂D + δ) <
          ∑ q : Fin k × Fin n, ⟪r q.1 q.2 ω, y⟫_ℝ ^ 2} := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, hmean]
        dsimp [thresh, δ]
        constructor <;> intro h <;> linarith
      rw [hE_eq]
      exact hoeffding_upper_prod_bound hk hn hD (by fun_prop) hbnd hδ_pos P r hr
    have hfinset_net (F : Finset (EuclideanSpace ℝ (Fin m))) :
        P.real (⋃ y ∈ F, E y) ≤ ∑ y ∈ F, P.real (E y) := by
      classical
      refine Finset.induction_on F (by simp) fun y s hys ih ↦ ?_
      rw [Finset.set_biUnion_insert, Finset.sum_insert hys]
      exact (prob_measureReal_union_le hP _ _).trans (add_le_add_right ih _)
    calc P.real {ω | (1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ)) <
          ‖sampleRadiusMatrix r ω‖}
        ≤ P.real (⋃ y ∈ net, E y) := prob_measureReal_mono hP hsub
      _ ≤ ∑ y ∈ net, P.real (E y) := hfinset_net net
      _ ≤ ∑ _ ∈ net, Real.exp (-c₂ * (n : ℝ)) :=
          Finset.sum_le_sum fun y hy ↦ hy_bound y hy
      _ = (net.card : ℝ) * Real.exp (-c₂ * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((net.card : ℝ) + 1) * Real.exp (-c₂ * (n : ℝ)) := by
          nlinarith [Real.exp_pos (-c₂ * (n : ℝ))]

private lemma centeredPointMatrix_sub_sampleRadiusMatrix_opNorm_le {Ω : Type*} {k m n : ℕ}
    (hn : 1 ≤ n) (γ : Fin k → EuclideanSpace ℝ (Fin m))
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    ‖centeredPointMatrix (stochasticBallPoint γ r ω) - sampleRadiusMatrix r ω‖ ≤
      Real.sqrt ((n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x := stochasticBallPoint γ r ω
  let M : Matrix (Fin m) (Σ _ : Fin k, Fin n) ℝ := centeredPointMatrix x - sampleRadiusMatrix r ω
  have hM_entry (coord : Fin m) (p : Σ _ : Fin k, Fin n) :
      M coord p = -(clusterSampleMean r ω p.1).ofLp coord := by
    have hcent : clusterCentroid (fun i : Fin n ↦ x ⟨p.1, i⟩) Finset.univ =
        clusterSampleMean r ω p.1 + γ p.1 := by
      rw [clusterCentroid_def, Finset.card_univ, Fintype.card_fin, clusterSampleMean_apply]
      have hsum : ∑ i : Fin n, x ⟨p.1, i⟩ = (∑ i : Fin n, r p.1 i ω) + (n : ℝ) • γ p.1 := by
        simp [x, stochasticBallPoint_apply, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    simp only [M, Matrix.sub_apply, centeredPointMatrix_apply, sampleRadiusMatrix_apply, hcent]
    have hvec : x p - (clusterSampleMean r ω p.1 + γ p.1) =
        r p.1 p.2 ω - clusterSampleMean r ω p.1 := by
      simp only [x, stochasticBallPoint_apply]; abel
    rw [hvec, PiLp.sub_apply]
    ring
  change ‖M‖ ≤ _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  let w_out : EuclideanSpace ℝ (Fin m) :=
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) v
  have hw_eq :
      w_out = ∑ a : Fin k, (-(∑ i : Fin n, v.ofLp ⟨a, i⟩)) • clusterSampleMean r ω a := by
    ext coord
    change (M *ᵥ v.ofLp) coord = _
    simp only [Matrix.mulVec, dotProduct, hM_entry, Fintype.sum_sigma]
    have hsum_coord :
        (∑ a : Fin k, (-(∑ i : Fin n, v.ofLp ⟨a, i⟩)) • clusterSampleMean r ω a).ofLp coord =
          ∑ a : Fin k, (-(∑ i : Fin n, v.ofLp ⟨a, i⟩)) * (clusterSampleMean r ω a).ofLp coord := by
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ih]
    rw [hsum_coord]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hw_norm :
      ‖w_out‖ ≤ ∑ a : Fin k, |∑ i : Fin n, v.ofLp ⟨a, i⟩| * ‖clusterSampleMean r ω a‖ := by
    rw [hw_eq]
    calc ‖∑ a : Fin k, (-(∑ i : Fin n, v.ofLp ⟨a, i⟩)) • clusterSampleMean r ω a‖
        ≤ ∑ a : Fin k, ‖(-(∑ i : Fin n, v.ofLp ⟨a, i⟩)) • clusterSampleMean r ω a‖ :=
          norm_sum_le _ _
      _ = ∑ a : Fin k, |∑ i : Fin n, v.ofLp ⟨a, i⟩| * ‖clusterSampleMean r ω a‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_neg]
  have hinner_sq (a : Fin k) :
      (∑ i : Fin n, v.ofLp ⟨a, i⟩) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, v.ofLp ⟨a, i⟩ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ v.ofLp ⟨a, i⟩)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hcs
  have hcs_outer :
      (∑ a : Fin k, |∑ i : Fin n, v.ofLp ⟨a, i⟩| * ‖clusterSampleMean r ω a‖) ^ 2 ≤
        (∑ a : Fin k, (∑ i : Fin n, v.ofLp ⟨a, i⟩) ^ 2) *
          (∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) := by
    simpa [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun a : Fin k ↦ |∑ i : Fin n, v.ofLp ⟨a, i⟩|)
        (fun a : Fin k ↦ ‖clusterSampleMean r ω a‖)
  have hv_sq : ∑ a : Fin k, ∑ i : Fin n, v.ofLp ⟨a, i⟩ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    simp only [Real.norm_eq_abs, sq_abs]
  have hw_sq :
      ‖w_out‖ ^ 2 ≤
        (Real.sqrt ((n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) * ‖v‖) ^ 2 := by
    calc ‖w_out‖ ^ 2
        ≤ (∑ a : Fin k, |∑ i : Fin n, v.ofLp ⟨a, i⟩| * ‖clusterSampleMean r ω a‖) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)])
      _ ≤ (∑ a : Fin k, (∑ i : Fin n, v.ofLp ⟨a, i⟩) ^ 2) *
            (∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) := hcs_outer
      _ ≤ (∑ a : Fin k, (n : ℝ) * ∑ i : Fin n, v.ofLp ⟨a, i⟩ ^ 2) *
            (∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) := by
          gcongr with a _
          exact hinner_sq a
      _ = ((n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) * ‖v‖ ^ 2 := by
          rw [← Finset.mul_sum, hv_sq]; ring
      _ = (Real.sqrt ((n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have habs := sq_le_sq.mp hw_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs

/-- High-probability spectral-norm upper bound on the centered sample matrix `\Psi`
under the stochastic ball model (Lemma 15). -/
theorem bound_on_spectral_norm_of_psi {k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
      IsStochasticBallSample P D r →
      P.real {ω |
        ((1 + ε) * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂D) / Real.sqrt (m : ℝ) + ε) *
          Real.sqrt ((k * n : ℝ)) <
          ‖centeredPointMatrix (stochasticBallPoint γ r ω)‖} ≤
        c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  let _ := γ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c₁_v, hc₁_v, c₂_v, hc₂_v, hversh⟩ := vershynin_thm_5_41_isotropic_ball hm hk hD hε
  obtain ⟨c₁_c, hc₁_c, c₂_c, hc₂_c, hconc⟩ :=
    concentration_empirical_center (k := k) hm hD (ε := ε / Real.sqrt (k : ℝ)) (by positivity)
  obtain ⟨c₁, hc₁, c₂, hc₂, htail⟩ :=
    exp_tail_add hc₁_v hc₂_v (mul_pos hk_pos hc₁_c) hc₂_c
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn Ω _ P r hr ↦ ?_⟩
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let σ2 : ℝ := ∫ y, ‖y‖ ^ 2 ∂D
  let E₁ := {ω | (1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ)) <
    ‖sampleRadiusMatrix r ω‖}
  let E₂ (a : Fin k) := {ω | ε / Real.sqrt (k : ℝ) ≤ ‖clusterSampleMean r ω a‖}
  have hsub : {ω |
      ((1 + ε) * Real.sqrt σ2 / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ)) <
        ‖centeredPointMatrix (stochasticBallPoint γ r ω)‖} ⊆
      E₁ ∪ ⋃ a : Fin k, E₂ a := by
    intro ω hω
    by_cases hω1 : ω ∈ E₁; · exact Or.inl hω1
    by_cases hω2 : ∃ a : Fin k, ω ∈ E₂ a
    · obtain ⟨a, ha⟩ := hω2; exact Or.inr (Set.mem_iUnion.mpr ⟨a, ha⟩)
    exfalso
    simp only [E₁, E₂, Set.mem_ofPred_eq, not_lt, not_exists, not_le] at hω1 hω2 hω
    have htri : ‖centeredPointMatrix (stochasticBallPoint γ r ω)‖ ≤
        ‖sampleRadiusMatrix r ω‖ +
          ‖centeredPointMatrix (stochasticBallPoint γ r ω) - sampleRadiusMatrix r ω‖ := by
      simpa using norm_add_le (sampleRadiusMatrix r ω)
        (centeredPointMatrix (stochasticBallPoint γ r ω) - sampleRadiusMatrix r ω)
    have hsum_sq : ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2 ≤ ε ^ 2 := by
      calc ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2
          ≤ ∑ _ : Fin k, (ε / Real.sqrt (k : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact (hω2 a).le)
        _ = (k : ℝ) * (ε / Real.sqrt (k : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε ^ 2 := by
            rw [div_pow, Real.sq_sqrt hk_pos.le]
            field_simp [hk_pos.ne']
    have hdiff_le :
        ‖centeredPointMatrix (stochasticBallPoint γ r ω) - sampleRadiusMatrix r ω‖ ≤
          ε * Real.sqrt ((k * n : ℝ)) := by
      have h1 := centeredPointMatrix_sub_sampleRadiusMatrix_opNorm_le hn γ r ω
      have h2 : (n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2 ≤
          (ε * Real.sqrt ((k * n : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc (n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2
            ≤ (n : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_left hsum_sq hn_pos.le
          _ ≤ (n : ℝ) * ε ^ 2 * (k : ℝ) :=
              le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk)
          _ = ε ^ 2 * ((k * n : ℝ)) := by ring
      have h3 : Real.sqrt ((n : ℝ) * ∑ a : Fin k, ‖clusterSampleMean r ω a‖ ^ 2) ≤
          ε * Real.sqrt ((k * n : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ε * Real.sqrt ((k * n : ℝ)))]
        exact Real.sqrt_le_sqrt h2
      exact h1.trans h3
    have hsqrt_div :
        (1 + ε) * Real.sqrt σ2 * Real.sqrt ((k * n : ℝ) / (m : ℝ)) =
          ((1 + ε) * Real.sqrt σ2 / Real.sqrt (m : ℝ)) * Real.sqrt ((k * n : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      ring
    linarith
  have hfinset_k (F : Finset (Fin k)) :
      P.real (⋃ a ∈ F, E₂ a) ≤ ∑ a ∈ F, P.real (E₂ a) := by
    classical
    refine Finset.induction_on F (by simp) fun a s has ih ↦ ?_
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (prob_measureReal_union_le hP _ _).trans (add_le_add_right ih _)
  have hunion_eq : (⋃ a : Fin k, E₂ a) = ⋃ a ∈ (Finset.univ : Finset (Fin k)), E₂ a := by simp
  have hsum_E2 :
      P.real (⋃ a : Fin k, E₂ a) ≤ ((k : ℝ) * c₁_c) * Real.exp (-c₂_c * (n : ℝ)) := by
    calc P.real (⋃ a : Fin k, E₂ a)
        ≤ ∑ a : Fin k, P.real (E₂ a) := by rw [hunion_eq]; exact hfinset_k Finset.univ
      _ ≤ ∑ _ : Fin k, c₁_c * Real.exp (-c₂_c * (n : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ hconc n hn P r a hr
      _ = ((k : ℝ) * c₁_c) * Real.exp (-c₂_c * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc P.real {ω |
        ((1 + ε) * Real.sqrt σ2 / Real.sqrt (m : ℝ) + ε) * Real.sqrt ((k * n : ℝ)) <
          ‖centeredPointMatrix (stochasticBallPoint γ r ω)‖}
      ≤ P.real (E₁ ∪ ⋃ a : Fin k, E₂ a) := prob_measureReal_mono hP hsub
    _ ≤ P.real E₁ + P.real (⋃ a : Fin k, E₂ a) := prob_measureReal_union_le hP _ _
    _ ≤ c₁_v * Real.exp (-c₂_v * (n : ℝ)) + ((k : ℝ) * c₁_c) * Real.exp (-c₂_c * (n : ℝ)) :=
        add_le_add (hversh n hn P r hr) hsum_E2
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := htail n

end Lemma15

end Papers.arxiv_1505_04778
