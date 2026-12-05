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
# Dual Certificate Numerator Bound (Section 4, Lemma 13)

Formalization of Lemma 13 from Section 4 of
Takayuki Iguchi, Dustin G. Mixon, Jesse Peterson, and Soledad Villar,
*On the tightness of an SDP relaxation of $k$-means* (`arXiv:1505.04778v1`), proved under
standard Lean axioms.

## Main declarations

- `integral_norm_sq_nonneg`, `integral_norm_sq_le_one`: second-moment bounds `0 ≤ 𝔼‖r‖² ≤ 1` for
  admissible ball distributions.
- `bound_on_numerator`: uniform high-probability upper bound
  `‖P_{1^\perp} M^{(a,b)} 1‖^2 ≤ 4 n^3 Δ_{ab}^2 / m + C n^3 ε` with `C = C(γ a, γ b)`
  independent of `ε ∈ (0, 1]`.

## Source correspondence

- `clustering_2015_05_16.tex`:
  - Lemma 13: `bound_on_numerator`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ProbabilityTheory

namespace Papers.arxiv_1505_04778

/-! ### 1. Probability, Second-Moment, and Hoeffding Helpers -/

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

/-- Nonnegativity `0 ≤ ∫ y, ‖y‖ ^ 2 ∂D` of the second moment. -/
theorem integral_norm_sq_nonneg {m : ℕ}
    (D : Measure (EuclideanSpace ℝ (Fin m))) :
    0 ≤ ∫ y, ‖y‖ ^ 2 ∂D :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `∫ y, ‖y‖ ^ 2 ∂D ≤ 1` for an admissible ball distribution `D`. -/
theorem integral_norm_sq_le_one {m : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D) :
    ∫ y, ‖y‖ ^ 2 ∂D ≤ 1 := by
  rcases (isStochasticBallLaw_def D).mp hD with ⟨hprob, hball, _, _⟩
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2) D := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hball] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg y]
  calc ∫ y, ‖y‖ ^ 2 ∂D
      ≤ ∫ _ : EuclideanSpace ℝ (Fin m), (1 : ℝ) ∂D := by
        refine integral_mono_ae hint (integrable_const 1) ?_
        filter_upwards [hball] with y hy
        nlinarith [norm_nonneg y]
    _ = 1 := by simp

private lemma hoeffding_upper_cluster_bound {k m n : ℕ} (hn : 1 ≤ n)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB_pos : 0 < B)
    (hbnd : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ 1 → f y ∈ Set.Icc (0 : ℝ) B)
    {ε : ℝ} (hε : 0 < ε)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)) (a : Fin k)
    (hr : IsStochasticBallSample P D r) :
    P.real {ω | (n : ℝ) * (∫ y, f y ∂D) + (n : ℝ) * ε < ∑ i : Fin n, f (r a i ω)} ≤
      Real.exp (-(2 * ε ^ 2 / B ^ 2) * (n : ℝ)) := by
  rcases (isStochasticBallSample_def P D r).mp hr with ⟨hP, _, hmeas_r, hmap_r, hindep_r⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ : ℝ := ∫ y, f y ∂D
  let thresh : ℝ := (n : ℝ) * ε
  have hthresh_nonneg : 0 ≤ thresh := by positivity
  have hsub : {ω | (n : ℝ) * μ + (n : ℝ) * ε < ∑ i : Fin n, f (r a i ω)} ⊆
      {ω | thresh ≤ ∑ i : Fin n, (f (r a i ω) - μ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hω ⊢
    dsimp [thresh]
    linarith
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
  have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep_f (s := Finset.univ) (fun i _ ↦ hsubG i) hthresh_nonneg
  have hexp_eq : -thresh ^ 2 / (2 * ((∑ _ : Fin n, cparam : NNReal) : ℝ)) =
      -(2 * ε ^ 2 / B ^ 2) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, hcparam_coe]
    dsimp [thresh]
    field_simp [hn_ne, hB_pos.ne']
    ring
  rw [hexp_eq] at h1
  exact (prob_measureReal_mono hP hsub).trans h1

end Helpers

/-! ### 2. Upper Bound on the Dual Certificate Numerator (Lemma 13) -/

section Lemma13

private lemma projOrthOnes_mulVec_ones {d : ℕ} (hd : 1 ≤ d) :
    projOrthOnes d *ᵥ onesVec (Fin d) = 0 := by
  ext i
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Matrix.mulVec, dotProduct, projOrthOnes_apply, onesVec_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pi.zero_apply]
  rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ (1 : ℝ))]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hd0]
  ring

private lemma projOrthOnes_mulVec_blockSlackMatrix_eq {k n : ℕ} (hn : 1 ≤ n)
    (Dmat : Matrix (Σ _ : Fin k, Fin n) (Σ _ : Fin k, Fin n) ℝ)
    (a b : Fin k) :
    projOrthOnes n *ᵥ (blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n)) =
      projOrthOnes n *ᵥ (fun i : Fin n ↦
        (blockOf Dmat a b *ᵥ onesVec (Fin n)) i - (blockOf Dmat a a *ᵥ onesVec (Fin n)) i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c0 : ℝ := (1 / 2 : ℝ) *
    ((n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n))) -
      (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ (blockOf Dmat b b *ᵥ onesVec (Fin n))))
  have hvec : blockOf (blockSlackMatrix Dmat) a b *ᵥ onesVec (Fin n) =
      (fun i : Fin n ↦
        (blockOf Dmat a b *ᵥ onesVec (Fin n)) i - (blockOf Dmat a a *ᵥ onesVec (Fin n)) i) +
        c0 • onesVec (Fin n) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, blockOf_apply, blockSlackMatrix_apply, onesVec_apply,
      mul_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c0, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hn_ne]
    ring
  rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, projOrthOnes_mulVec_ones hn, smul_zero,
    add_zero]

private lemma norm_sq_projOrthOnes_mulVec_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 (projOrthOnes n *ᵥ w)‖ ^ 2 =
      ‖WithLp.toLp 2 w‖ ^ 2 - (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ w) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s : ℝ := ∑ i : Fin n, w i
  have hs_dot : onesVec (Fin n) ⬝ᵥ w = s := by simp [dotProduct, onesVec_apply, s]
  have hcoord (i : Fin n) : (projOrthOnes n *ᵥ w) i = w i - (n : ℝ)⁻¹ * s := by
    simp only [Matrix.mulVec, dotProduct, projOrthOnes_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, s]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hs_dot]
  simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [hcoord]
  have hsq (i : Fin n) :
      (w i - (n : ℝ)⁻¹ * s) ^ 2 =
        w i ^ 2 - 2 * ((n : ℝ)⁻¹ * s) * w i + ((n : ℝ)⁻¹ * s) ^ 2 := by ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ i : Fin n, w i ^ 2) - 2 * ((n : ℝ)⁻¹ * s) * s + (n : ℝ) * ((n : ℝ)⁻¹ * s) ^ 2 = _
  field_simp [hn_ne]
  ring

private lemma sq_ge_of_linear_lower_bound {n : ℝ} (hn : 0 < n) {u v s : ℝ}
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hs : n ^ 2 * (u - v) ≤ s) :
    n ^ 3 * (u ^ 2 - 2 * u * v) ≤ n⁻¹ * s ^ 2 := by
  have hn_ne : n ≠ 0 := hn.ne'
  by_cases huv : 0 ≤ u - v
  · have hpos : 0 ≤ n ^ 2 * (u - v) := by positivity
    have hsq : (n ^ 2 * (u - v)) ^ 2 ≤ s ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hpos, abs_of_nonneg (hpos.trans hs)])
    have hv4 : 0 ≤ n ^ 4 * v ^ 2 := by positivity
    have h1 : n ^ 4 * (u ^ 2 - 2 * u * v) ≤ s ^ 2 := by
      linarith [show (n ^ 2 * (u - v)) ^ 2 = n ^ 4 * (u ^ 2 - 2 * u * v) + n ^ 4 * v ^ 2 by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le)
    have hid : n⁻¹ * (n ^ 4 * (u ^ 2 - 2 * u * v)) = n ^ 3 * (u ^ 2 - 2 * u * v) := by
      field_simp [hn_ne]
    linarith
  · push Not at huv
    have hneg : u ^ 2 - 2 * u * v ≤ 0 := by nlinarith
    have h1 : n ^ 3 * (u ^ 2 - 2 * u * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    have h2 : 0 ≤ n⁻¹ * s ^ 2 := by positivity
    linarith

private lemma second_moment_proj_shift_le {m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    ∫ y, (⟪y, v⟫_ℝ + c) ^ 2 ∂D ≤ ((∫ y, ‖y‖ ^ 2 ∂D) / (m : ℝ)) * ‖v‖ ^ 2 + c ^ 2 := by
  rcases (isStochasticBallLaw_def D).mp hD with ⟨_, hball, _, _⟩
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪y, v⟫_ℝ ^ 2) D := by
    refine Integrable.of_bound (by fun_prop) (‖v‖ ^ 2) ?_
    filter_upwards [hball] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : |⟪y, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm y v).trans (mul_le_of_le_one_left (norm_nonneg v) hy)
    nlinarith [abs_nonneg ⟪y, v⟫_ℝ, sq_abs ⟪y, v⟫_ℝ]
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ 2 * c * ⟪y, v⟫_ℝ) D := by
    refine Integrable.of_bound (by fun_prop) (2 * |c| * ‖v‖) ?_
    filter_upwards [hball] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hle : |⟪y, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm y v).trans (mul_le_of_le_one_left (norm_nonneg v) hy)
    nlinarith [abs_nonneg c]
  have hexp :
      (fun y : EuclideanSpace ℝ (Fin m) ↦ (⟪y, v⟫_ℝ + c) ^ 2) =
        fun y ↦ (⟪y, v⟫_ℝ ^ 2 + 2 * c * ⟪y, v⟫_ℝ) + c ^ 2 := by
    ext y; ring
  have hadd1 := integral_add (hint1.add hint2) (integrable_const (c ^ 2))
  have hadd2 := integral_add hint1 hint2
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hexp, hadd1, hadd2, integral_const_mul, integral_inner_sq_eq hm hD v,
    integral_inner_eq_zero hD v]
  simp

/-- Uniform high-probability upper bound on the squared dual-certificate numerator
`‖P_{1^\perp} M^{(a,b)} 1‖^2` under the stochastic ball model (Lemma 13), with `C = C(γ a, γ b)`
independent of `ε ∈ (0, 1]`. -/
theorem bound_on_numerator {k m : ℕ} (hm : 1 ≤ m)
    {D : Measure (EuclideanSpace ℝ (Fin m))} (hD : IsStochasticBallLaw D)
    (γ : Fin k → EuclideanSpace ℝ (Fin m)) {a b : Fin k} (hab : a ≠ b) :
    ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 1, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (r : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin m)),
        IsStochasticBallSample P D r →
        P.real {ω |
          4 * (n : ℝ) ^ 3 * ‖γ a - γ b‖ ^ 2 / (m : ℝ) + C * (n : ℝ) ^ 3 * ε <
            ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
              (blockOf (blockSlackMatrix (sqDistMatrix (stochasticBallPoint γ r ω))) a b *ᵥ
                onesVec (Fin n)))‖ ^ 2} ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := by
  let _ := hab
  let Δab : ℝ := ‖γ a - γ b‖
  have hΔab_nn : 0 ≤ Δab := norm_nonneg _
  let K : ℝ := Δab / 2 + Δab ^ 2 / 4 + 1
  let C : ℝ := 16 + 8 * K * (6 + Δab) + (6 + Δab) ^ 2 + 2 * Δab ^ 2 * (6 + 3 * Δab)
  refine ⟨C, fun {ε} hε0 hε1 ↦ ?_⟩
  let mid : EuclideanSpace ℝ (Fin m) := (1 / 2 : ℝ) • (γ a + γ b)
  let fp : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ (⟪y, γ a - mid⟫_ℝ + Δab ^ 2 / 4) ^ 2
  let Bp : ℝ := K ^ 2
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [sq_nonneg Δab]
  have hK_nn : 0 ≤ K := zero_le_one.trans hK_ge1
  have hBp_pos : 0 < Bp := by dsimp [Bp]; positivity
  have hmid_norm : ‖γ a - mid‖ = Δab / 2 := by
    have hhalf : γ a - mid = (1 / 2 : ℝ) • (γ a - γ b) := by dsimp [mid]; module
    rw [hhalf, norm_smul, Real.norm_of_nonneg (by positivity)]; dsimp [Δab]; ring
  have hfp_bnd : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ 1 → fp y ∈ Set.Icc (0 : ℝ) Bp := by
    intro y hy
    refine ⟨sq_nonneg _, ?_⟩
    have hcs : |⟪y, γ a - mid⟫_ℝ| ≤ Δab / 2 := by
      calc |⟪y, γ a - mid⟫_ℝ| ≤ ‖y‖ * ‖γ a - mid‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (Δab / 2) := by
            rw [hmid_norm]; exact mul_le_mul hy le_rfl (by positivity) zero_le_one
        _ = Δab / 2 := one_mul _
    have habs2 : |Δab ^ 2 / 4| = Δab ^ 2 / 4 := abs_of_nonneg (by positivity)
    have habs : |⟪y, γ a - mid⟫_ℝ + Δab ^ 2 / 4| ≤ K := by
      calc |⟪y, γ a - mid⟫_ℝ + Δab ^ 2 / 4| ≤ |⟪y, γ a - mid⟫_ℝ| + |Δab ^ 2 / 4| := abs_add_le _ _
        _ ≤ Δab / 2 + Δab ^ 2 / 4 := by rw [habs2]; linarith
        _ ≤ K := by dsimp [K]; linarith
    dsimp [fp, Bp]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hK_nn])
  obtain ⟨c₁_8, hc₁_8, c₂_8, hc₂_8, hrem⟩ :=
    difference_of_distances_remainder_bound hm hD γ a b hε0
  obtain ⟨c₁_10, hc₁_10, c₂_10, hc₂_10, havg⟩ :=
    difference_of_average_distances_bound hm hD γ a b hε0
  obtain ⟨c₁_12, hc₁_12, c₂_12, hc₂_12, htail_12⟩ := exp_tail_add hc₁_8 hc₂_8 hc₁_10 hc₂_10
  obtain ⟨c₁, hc₁, c₂, hc₂, htail_all⟩ :=
    exp_tail_add hc₁_12 hc₂_12 zero_lt_one (by positivity : 0 < 2 * ε ^ 2 / Bp ^ 2)
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn Ω _ P r hr ↦ ?_⟩
  have hP : IsProbabilityMeasure P := ((isStochasticBallSample_def P D r).mp hr).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let μp : ℝ := ∫ y, fp y ∂D
  let E₁ := {ω | ∃ i : Fin n, (6 + Δab) * (n : ℝ) * ε < |diffDistRemainder γ r a b ω i|}
  let E₂ := {ω | (onesVec (Fin n) ⬝ᵥ
    (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a b *ᵥ onesVec (Fin n))) -
    (onesVec (Fin n) ⬝ᵥ
    (blockOf (sqDistMatrix (stochasticBallPoint γ r ω)) a a *ᵥ onesVec (Fin n))) <
    (n : ℝ) ^ 2 * Δab ^ 2 - (6 + 3 * Δab) * (n : ℝ) ^ 2 * ε}
  let E₃ := {ω | (n : ℝ) * μp + (n : ℝ) * ε < ∑ i : Fin n, fp (r a i ω)}
  have hsub : {ω |
      4 * (n : ℝ) ^ 3 * Δab ^ 2 / (m : ℝ) + C * (n : ℝ) ^ 3 * ε <
        ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
          (blockOf (blockSlackMatrix (sqDistMatrix (stochasticBallPoint γ r ω))) a b *ᵥ
            onesVec (Fin n)))‖ ^ 2} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro ω hω
    by_cases hω1 : ω ∈ E₁; · exact Or.inl (Or.inl hω1)
    by_cases hω2 : ω ∈ E₂; · exact Or.inl (Or.inr hω2)
    by_cases hω3 : ω ∈ E₃; · exact Or.inr hω3
    exfalso
    simp only [E₁, E₂, E₃, Set.mem_ofPred_eq, not_exists, not_lt] at hω1 hω2 hω3 hω
    let Dmat := sqDistMatrix (stochasticBallPoint γ r ω)
    let w : Fin n → ℝ := fun i ↦
      (blockOf Dmat a b *ᵥ onesVec (Fin n)) i - (blockOf Dmat a a *ᵥ onesVec (Fin n)) i
    rw [projOrthOnes_mulVec_blockSlackMatrix_eq hn Dmat a b,
      norm_sq_projOrthOnes_mulVec_eq hn w] at hω
    let pvec : Fin n → ℝ := fun i ↦ ⟪r a i ω, γ a - mid⟫_ℝ + Δab ^ 2 / 4
    let qvec : Fin n → ℝ := fun i ↦ diffDistRemainder γ r a b ω i
    have hw_eq : WithLp.toLp 2 w =
        (4 * (n : ℝ)) • WithLp.toLp 2 pvec + WithLp.toLp 2 qvec := by
      ext i
      change w i = 4 * (n : ℝ) * pvec i + qvec i
      have hd := difference_of_distances_eq hn γ r a b ω i
      dsimp only at hd
      exact hd
    have hμp_le : μp ≤ Δab ^ 2 / (4 * (m : ℝ)) + Δab ^ 4 / 16 := by
      have h1 := second_moment_proj_shift_le hm hD (γ a - mid) (Δab ^ 2 / 4)
      have h2 : ‖γ a - mid‖ ^ 2 = Δab ^ 2 / 4 := by rw [hmid_norm]; ring
      rw [h2] at h1
      have h4 : (∫ y, ‖y‖ ^ 2 ∂D) / (m : ℝ) * (Δab ^ 2 / 4) ≤ (1 / (m : ℝ)) * (Δab ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (integral_norm_sq_le_one hD) hm_pos.le) (by positivity)
      have h5 : (1 / (m : ℝ)) * (Δab ^ 2 / 4) + (Δab ^ 2 / 4) ^ 2 =
          Δab ^ 2 / (4 * (m : ℝ)) + Δab ^ 4 / 16 := by ring
      change ∫ y, (⟪y, γ a - mid⟫_ℝ + Δab ^ 2 / 4) ^ 2 ∂D ≤ _
      linarith
    have hp_sq : ‖WithLp.toLp 2 pvec‖ ^ 2 ≤
        (n : ℝ) * (Δab ^ 2 / (4 * (m : ℝ)) + Δab ^ 4 / 16 + ε) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      change ∑ i : Fin n, fp (r a i ω) ≤ _
      nlinarith
    have hp_norm_le : ‖WithLp.toLp 2 pvec‖ ≤ Real.sqrt (n : ℝ) * K := by
      have h1 : Δab ^ 2 / (4 * (m : ℝ)) + Δab ^ 4 / 16 + ε ≤ K ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h4m : (4 : ℝ) ≤ 4 * (m : ℝ) := by linarith
        have hdiv : Δab ^ 2 / (4 * (m : ℝ)) ≤ Δab ^ 2 / 4 :=
          div_le_div_of_nonneg_left (sq_nonneg Δab) zero_lt_four h4m
        have hK_sq : K ^ 2 = Δab ^ 2 / 4 + Δab ^ 4 / 16 + 1 + Δab ^ 3 / 4 + Δab + Δab ^ 2 / 2 := by
          dsimp [K]; ring
        have hnn : 0 ≤ Δab ^ 3 / 4 + Δab + Δab ^ 2 / 2 := by positivity
        linarith
      have h2 : ‖WithLp.toLp 2 pvec‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * K) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
        exact hp_sq.trans (mul_le_mul_of_nonneg_left h1 hn_pos.le)
      have habs := sq_le_sq.mp h2
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK_nn)] at
        habs
    have hq_norm_le : ‖WithLp.toLp 2 qvec‖ ≤ (n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε := by
      have hq_sq : ‖WithLp.toLp 2 qvec‖ ^ 2 ≤
          ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have hbound_nn : 0 ≤ (6 + Δab) * (n : ℝ) * ε := by positivity
        calc ∑ i : Fin n, qvec i ^ 2
            ≤ ∑ _ : Fin n, ((6 + Δab) * (n : ℝ) * ε) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
              have habs_i : |qvec i| ≤ |(6 + Δab) * (n : ℝ) * ε| := by
                rw [abs_of_nonneg hbound_nn]
                exact hω1 i
              exact habs_i
          _ = (n : ℝ) * ((6 + Δab) * (n : ℝ) * ε) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 := by
              calc (n : ℝ) * ((6 + Δab) * (n : ℝ) * ε) ^ 2
                  = Real.sqrt (n : ℝ) ^ 2 * ((6 + Δab) * (n : ℝ) * ε) ^ 2 := by
                    rw [Real.sq_sqrt hn_pos.le]
                _ = ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 := by ring
      have habs := sq_le_sq.mp hq_sq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
    have hv_norm : ‖WithLp.toLp 2 w‖ ≤
        4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖ + (n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε := by
      rw [hw_eq]
      calc ‖(4 * (n : ℝ)) • WithLp.toLp 2 pvec + WithLp.toLp 2 qvec‖
          ≤ ‖(4 * (n : ℝ)) • WithLp.toLp 2 pvec‖ + ‖WithLp.toLp 2 qvec‖ := norm_add_le _ _
        _ = 4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖ + ‖WithLp.toLp 2 qvec‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖ + (n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε :=
            add_le_add_right hq_norm_le _
    have hv_sq : ‖WithLp.toLp 2 w‖ ^ 2 ≤
        4 * (n : ℝ) ^ 3 * Δab ^ 2 / (m : ℝ) + (n : ℝ) ^ 3 * Δab ^ 4 +
          (16 + 8 * K * (6 + Δab) + (6 + Δab) ^ 2) * (n : ℝ) ^ 3 * ε := by
      have hv_sq1 : ‖WithLp.toLp 2 w‖ ^ 2 ≤
          (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖ + (n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
      have hterm_p : (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖) ^ 2 ≤
          4 * (n : ℝ) ^ 3 * Δab ^ 2 / (m : ℝ) + (n : ℝ) ^ 3 * Δab ^ 4 + 16 * (n : ℝ) ^ 3 * ε := by
        have hmul := mul_le_mul_of_nonneg_left hp_sq (by positivity : 0 ≤ 16 * (n : ℝ) ^ 2)
        linarith [show (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖) ^ 2 =
            16 * (n : ℝ) ^ 2 * ‖WithLp.toLp 2 pvec‖ ^ 2 by ring,
          show 16 * (n : ℝ) ^ 2 * ((n : ℝ) * (Δab ^ 2 / (4 * (m : ℝ)) + Δab ^ 4 / 16 + ε)) =
            4 * (n : ℝ) ^ 3 * Δab ^ 2 / (m : ℝ) + (n : ℝ) ^ 3 * Δab ^ 4 + 16 * (n : ℝ) ^ 3 * ε by
            ring]
      have hterm_cross :
          2 * (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖) *
              ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ≤
            8 * K * (6 + Δab) * (n : ℝ) ^ 3 * ε := by
        have hfac : 0 ≤ 2 * (4 * (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hp_norm_le hfac
        have hid :
            2 * (4 * (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) *
              (Real.sqrt (n : ℝ) * K) = 8 * K * (6 + Δab) * (n : ℝ) ^ 3 * ε := by
          calc 2 * (4 * (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) *
                (Real.sqrt (n : ℝ) * K)
              = 8 * K * (6 + Δab) * (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) ^ 2) * ε := by ring
            _ = 8 * K * (6 + Δab) * (n : ℝ) ^ 3 * ε := by rw [Real.sq_sqrt hn_pos.le]; ring
        linarith [show 2 * (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖) *
            ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) =
          2 * (4 * (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) *
            ‖WithLp.toLp 2 pvec‖ by ring]
      have hterm_q :
          ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 ≤ (6 + Δab) ^ 2 * (n : ℝ) ^ 3 * ε := by
        have heps_sq : ε ^ 2 ≤ ε := by nlinarith
        have hfac : 0 ≤ (6 + Δab) ^ 2 * (n : ℝ) ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_left heps_sq hfac
        have hid : ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 =
            (6 + Δab) ^ 2 * (n : ℝ) ^ 3 * ε ^ 2 := by
          calc ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2
              = (6 + Δab) ^ 2 * (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) ^ 2) * ε ^ 2 := by ring
            _ = (6 + Δab) ^ 2 * (n : ℝ) ^ 3 * ε ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; ring
        linarith
      have hexp_sq :
          (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖ + (n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 =
            (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖) ^ 2 +
              2 * (4 * (n : ℝ) * ‖WithLp.toLp 2 pvec‖) *
                ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) +
              ((n : ℝ) * Real.sqrt (n : ℝ) * (6 + Δab) * ε) ^ 2 := by ring
      have hsum_coeff :
          (16 + 8 * K * (6 + Δab) + (6 + Δab) ^ 2) * (n : ℝ) ^ 3 * ε =
            16 * (n : ℝ) ^ 3 * ε + 8 * K * (6 + Δab) * (n : ℝ) ^ 3 * ε +
              (6 + Δab) ^ 2 * (n : ℝ) ^ 3 * ε := by ring
      linarith
    have hdot_eq : onesVec (Fin n) ⬝ᵥ w =
        (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a b *ᵥ onesVec (Fin n))) -
          (onesVec (Fin n) ⬝ᵥ (blockOf Dmat a a *ᵥ onesVec (Fin n))) := by
      simp [dotProduct, onesVec_apply, w, Finset.sum_sub_distrib]
    have hdot_sq :
        (n : ℝ) ^ 3 * (Δab ^ 4 - 2 * Δab ^ 2 * (6 + 3 * Δab) * ε) ≤
          (n : ℝ)⁻¹ * (onesVec (Fin n) ⬝ᵥ w) ^ 2 := by
      have hlin : (n : ℝ) ^ 2 * (Δab ^ 2 - (6 + 3 * Δab) * ε) ≤ onesVec (Fin n) ⬝ᵥ w := by
        rw [hdot_eq]; linarith
      have hsq_bnd := sq_ge_of_linear_lower_bound hn_pos (sq_nonneg Δab) (by positivity) hlin
      linarith [show (Δab ^ 2) ^ 2 - 2 * Δab ^ 2 * ((6 + 3 * Δab) * ε) =
        Δab ^ 4 - 2 * Δab ^ 2 * (6 + 3 * Δab) * ε by ring]
    have hC_expand :
        C * (n : ℝ) ^ 3 * ε =
          (16 + 8 * K * (6 + Δab) + (6 + Δab) ^ 2) * (n : ℝ) ^ 3 * ε +
            (n : ℝ) ^ 3 * (2 * Δab ^ 2 * (6 + 3 * Δab) * ε) := by
      dsimp [C]; ring
    linarith
  have hunion : P.real (E₁ ∪ E₂ ∪ E₃) ≤ P.real E₁ + P.real E₂ + P.real E₃ := by
    have u1 := prob_measureReal_union_le hP (E₁ ∪ E₂) E₃
    have u2 := prob_measureReal_union_le hP E₁ E₂
    linarith
  have hE3 : P.real E₃ ≤ 1 * Real.exp (-(2 * ε ^ 2 / Bp ^ 2) * (n : ℝ)) := by
    rw [one_mul]
    exact hoeffding_upper_cluster_bound hn hD (by fun_prop) hBp_pos hfp_bnd hε0 P r a hr
  calc P.real {ω |
        4 * (n : ℝ) ^ 3 * Δab ^ 2 / (m : ℝ) + C * (n : ℝ) ^ 3 * ε <
          ‖WithLp.toLp 2 (projOrthOnes n *ᵥ
            (blockOf (blockSlackMatrix (sqDistMatrix (stochasticBallPoint γ r ω))) a b *ᵥ
              onesVec (Fin n)))‖ ^ 2}
      ≤ P.real (E₁ ∪ E₂ ∪ E₃) := prob_measureReal_mono hP hsub
    _ ≤ P.real E₁ + P.real E₂ + P.real E₃ := hunion
    _ ≤ (c₁_8 * Real.exp (-c₂_8 * (n : ℝ)) + c₁_10 * Real.exp (-c₂_10 * (n : ℝ))) +
          1 * Real.exp (-(2 * ε ^ 2 / Bp ^ 2) * (n : ℝ)) := by
        linarith [hrem n hn P r hr, havg n hn P r hr, hE3]
    _ ≤ c₁_12 * Real.exp (-c₂_12 * (n : ℝ)) +
          1 * Real.exp (-(2 * ε ^ 2 / Bp ^ 2) * (n : ℝ)) := by
        linarith [htail_12 n]
    _ ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := htail_all n

end Lemma13

end Papers.arxiv_1505_04778
