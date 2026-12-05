module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insu Han, Dmitry Malioutov, Jinwoo Shin,
   "Large-scale Log-determinant Computation through Stochastic Chebyshev Expansions",
   arXiv:1503.06394 (v1), https://arxiv.org/abs/1503.06394. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1503_06394.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Rademacher Hutchinson Trace Estimation Tail Bounds

Finite-sample relative-error tail and sample-complexity bounds for Hutchinson's stochastic trace
estimator `ProbabilityTheory.hutchinsonSampleEst` with Rademacher probing vectors on positive
definite and negative definite real symmetric matrices (Theorem 8, Section 4.2, of Han,
Malioutov, and Shin, `arXiv:1503.06394v1`, citing Roosta-Khorasani and Ascher 2015).

## Main declarations

* `measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le`: non-asymptotic exponential tail bound
  `2 * exp (-m * min ((ε₀ - log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6))` for `ε₀ > 0`.
* `thm_trace_of_le_half`: sample-complexity bound `m ≥ 6 * ε₀⁻¹ ^ 2 * log (2 / ζ₀)` on
  `ε₀ ∈ (0, 1 / 2]` (used at `ε₀ = ε / 3` in the log-determinant sample-complexity proofs).
* `thm_trace`: full-range sample-complexity bound `m ≥ 8 * ε₀⁻¹ ^ 2 * log (2 / ζ₀)` on
  `ε₀ ∈ (0, 1)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Matrix BigOperators

namespace Papers.arxiv_1503_06394

/-! ### 1. Spectral Decomposition of Quadratic Forms and Frobenius Bounds -/

private lemma matrix_apply_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i j : Fin d) :
    A i j = ∑ k : Fin d,
      hA.eigenvalues k * (hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k) j := by
  have hspec := congr_fun (congr_fun hA.spectral_theorem i) j
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.star_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply] at hspec
  rw [hspec]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma quadForm_eq_sum_eigenvalues_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (z : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j =
      ∑ k : Fin d, hA.eigenvalues k * (∑ i : Fin d, (hA.eigenvectorBasis k) i * z i) ^ 2 := by
  calc ∑ i : Fin d, ∑ j : Fin d, A i j * z i * z j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          hA.eigenvalues k * ((hA.eigenvectorBasis k) i * z i) *
            ((hA.eigenvectorBasis k) j * z j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [matrix_apply_eq_sum_eigenvalues hA i j, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          hA.eigenvalues k * ((hA.eigenvectorBasis k) i * z i) *
            ((hA.eigenvectorBasis k) j * z j) := by
        have h1 : ∀ i : Fin d,
            ∑ j : Fin d, ∑ k : Fin d,
              hA.eigenvalues k * ((hA.eigenvectorBasis k) i * z i) *
                ((hA.eigenvectorBasis k) j * z j) =
            ∑ k : Fin d, ∑ j : Fin d,
              hA.eigenvalues k * ((hA.eigenvectorBasis k) i * z i) *
                ((hA.eigenvectorBasis k) j * z j) := fun _ ↦ Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
    _ = ∑ k : Fin d, hA.eigenvalues k * (∑ i : Fin d, (hA.eigenvectorBasis k) i * z i) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        calc ∑ i : Fin d,
              (hA.eigenvectorBasis k) i * (z i * ∑ j : Fin d, (hA.eigenvectorBasis k) j * z j)
            = ∑ i : Fin d, ((hA.eigenvectorBasis k) i * z i) *
                ∑ j : Fin d, (hA.eigenvectorBasis k) j * z j :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i : Fin d, (hA.eigenvectorBasis k) i * z i) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma sum_eigenvectorBasis_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (k : Fin d) :
    ∑ i : Fin d, ((hA.eigenvectorBasis k) i) ^ 2 = 1 := by
  have hnorm : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at hnorm
  simpa only [Real.norm_eq_abs, sq_abs] using hnorm

private lemma sum_sq_entries_eq_sum_eigenvalues_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 = ∑ k : Fin d, hA.eigenvalues k ^ 2 := by
  have horth : ∀ k k' : Fin d,
      ∑ i : Fin d, (hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k') i =
        if k = k' then 1 else 0 := by
    intro k k'
    have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal k k'
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm] using h
  calc ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ k' : Fin d,
          hA.eigenvalues k * hA.eigenvalues k' *
            ((hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k') i) *
            ((hA.eigenvectorBasis k) j * (hA.eigenvectorBasis k') j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq, matrix_apply_eq_sum_eigenvalues hA i j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
    _ = ∑ k : Fin d, ∑ k' : Fin d,
          hA.eigenvalues k * hA.eigenvalues k' *
            (∑ i : Fin d, (hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k') i) *
            (∑ j : Fin d, (hA.eigenvectorBasis k) j * (hA.eigenvectorBasis k') j) := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin d, hA.eigenvalues k ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm : ∀ k' : Fin d,
            hA.eigenvalues k * hA.eigenvalues k' *
              (∑ i : Fin d, (hA.eigenvectorBasis k) i * (hA.eigenvectorBasis k') i) *
              (∑ j : Fin d, (hA.eigenvectorBasis k) j * (hA.eigenvectorBasis k') j) =
            if k = k' then hA.eigenvalues k ^ 2 else 0 := by
          intro k'; rw [horth k k']
          by_cases hkk' : k = k'
          · subst hkk'; simp [sq]
          · simp [hkk']
        simp_rw [hterm]; simp

private lemma sum_sq_offDiagPart_le_trace_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    ∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j ^ 2 ≤ A.trace ^ 2 := by
  have hH : A.IsHermitian := hA.1
  calc ∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := Matrix.sum_sq_offDiagPart_le A
    _ = ∑ k : Fin d, hH.eigenvalues k ^ 2 := sum_sq_entries_eq_sum_eigenvalues_sq hH
    _ ≤ (∑ k : Fin d, hH.eigenvalues k) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ (hA.eigenvalues_pos k).le
    _ = A.trace ^ 2 := by
        rw [hH.trace_eq_sum_eigenvalues]
        simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma posDef_trace_pos {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    0 < A.trace := by
  rw [hA.1.trace_eq_sum_eigenvalues]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Finset.sum_pos (fun k _ ↦ hA.eigenvalues_pos k) Finset.univ_nonempty

private lemma aemeasurable_hutchinsonEst {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (A : Matrix (Fin d) (Fin d) ℝ) {ε : Fin d → Ω → ℝ}
    (hε : ∀ i, AEMeasurable (ε i) P) :
    AEMeasurable (ProbabilityTheory.hutchinsonEst A ε) P := by
  have heq : ProbabilityTheory.hutchinsonEst A ε =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * ε i ω * ε j ω :=
    funext fun ω ↦ by rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      ((hε i).const_mul (A i j)).mul (hε j)

private lemma hutchinsonEst_nonneg_of_posDef {d : ℕ} {Ω : Type*}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (z : Fin d → Ω → ℝ) (ω : Ω) :
    0 ≤ ProbabilityTheory.hutchinsonEst A z ω := by
  rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def,
    quadForm_eq_sum_eigenvalues_sq hA.1]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.eigenvalues_pos k).le (sq_nonneg _)

/-! ### 2. Single-Sample Rademacher MGF and Second-Moment Bounds -/

private lemma hasSubgaussianMGF_linear_rademacher {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {ε : Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ i, ProbabilityTheory.HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {u : Fin d → ℝ} (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ∑ i : Fin d, u i * ε i ω) 1 P := by
  have hind_mul : ProbabilityTheory.iIndepFun (fun i ω ↦ u i * ε i ω) P :=
    hindep.comp (fun i x ↦ u i * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hind_mul
    (c := fun i ↦ ⟨u i ^ 2, sq_nonneg (u i)⟩ * 1) (s := Finset.univ) fun i _ ↦
      (ProbabilityTheory.hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hε i)).const_mul (u i)
  have hc : (∑ i : Fin d, (⟨u i ^ 2, sq_nonneg (u i)⟩ * (1 : ℝ≥0))) = 1 := by
    ext
    calc ((∑ i : Fin d, (⟨u i ^ 2, sq_nonneg (u i)⟩ * (1 : ℝ≥0)) : ℝ≥0) : ℝ)
        = ∑ i : Fin d, u i ^ 2 * 1 := by rw [NNReal.coe_sum]; rfl
      _ = 1 := by simp only [mul_one]; exact hu
  rwa [hc] at hsum

private lemma integrable_and_integral_exp_mul_sq_of_hasSubgaussianMGF_one {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : ProbabilityTheory.HasSubgaussianMGF W 1 P)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) :
    MeasureTheory.Integrable (fun ω ↦ Real.exp (s * W ω ^ 2)) P ∧
      ∫ ω, Real.exp (s * W ω ^ 2) ∂P ≤ (1 - 2 * s) ^ (-(1 / 2 : ℝ)) := by
  set γ : MeasureTheory.Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp (s * W ω ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * W ω)) ∂γ := by
    have hmgf := congr_fun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := 1))
      (√(2 * s) * W ω)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * s)] at hmgf
    rw [show s * W ω ^ 2 = 2 * s * W ω ^ 2 / 2 by ring, ← hmgf, ProbabilityTheory.mgf,
      ofReal_integral_eq_lintegral_ofReal (ProbabilityTheory.integrable_exp_mul_gaussianReal _)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lintegral_congr fun _ ↦ by congr 2; ring
  have hm : AEMeasurable (fun ω ↦ Real.exp (s * W ω ^ 2)) P :=
    ((hW.aemeasurable.pow_const 2).const_mul s).exp
  have hswap : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω ^ 2)) ∂P =
      ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * W ω)) ∂P ∂γ :=
    (lintegral_congr hlin).trans (lintegral_lintegral_swap
      (((measurable_const.mul measurable_snd).aemeasurable.mul
        (hW.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).exp).ennreal_ofReal)
  have hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω ^ 2)) ∂P ≤
      ENNReal.ofReal ((1 - 2 * s) ^ (-(1 / 2 : ℝ))) := by
    rw [hswap]
    calc ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((√(2 * s) * g) * W ω)) ∂P ∂γ
        ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (s * g ^ 2)) ∂γ := lintegral_mono fun g ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hW.integrable_exp_mul (√(2 * s) * g))
            (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ((hW.mgf_le (√(2 * s) * g)).trans_eq ?_)
          congr 1; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]
          simp only [NNReal.coe_one, one_mul]; ring
      _ = ENNReal.ofReal ((1 - 2 * s) ^ (-(1 / 2 : ℝ))) := by
          have hint_g : MeasureTheory.Integrable (fun g : ℝ ↦ Real.exp (1 * (s * g ^ 2))) γ :=
            (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff s 1).mpr (by linarith)
          rw [← ofReal_integral_eq_lintegral_ofReal (by simpa [one_mul] using hint_g)
            (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          congr 1
          have hmgf_g := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := s) (t := 1) (by linarith)
          rw [ProbabilityTheory.mgf] at hmgf_g; simpa [one_mul, neg_div] using hmgf_g
  have hint : MeasureTheory.Integrable (fun ω ↦ Real.exp (s * W ω ^ 2)) P :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact hbound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by linarith) _)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]

private lemma integrable_and_mgf_hutchinsonEst_posDef {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {ε : Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ i, ProbabilityTheory.HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) :
    MeasureTheory.Integrable
      (fun ω ↦ Real.exp ((s / A.trace) * ProbabilityTheory.hutchinsonEst A ε ω)) P ∧
      ProbabilityTheory.mgf (ProbabilityTheory.hutchinsonEst A ε) P (s / A.trace) ≤
        (1 - 2 * s) ^ (-(1 / 2 : ℝ)) := by
  have hH : A.IsHermitian := hA.1
  have htr_pos : 0 < A.trace := posDef_trace_pos hd hA
  have htr_eq : ∑ k : Fin d, hH.eigenvalues k = A.trace := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues.symm
  set w : Fin d → ℝ := fun k ↦ hH.eigenvalues k / A.trace
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w k := fun k _ ↦
    div_nonneg (hA.eigenvalues_pos k).le htr_pos.le
  have hw_sum : ∑ k : Fin d, w k = 1 := by
    simp only [w, ← Finset.sum_div, htr_eq, div_self htr_pos.ne']
  have hk_bound (k : Fin d) := integrable_and_integral_exp_mul_sq_of_hasSubgaussianMGF_one
    (hasSubgaussianMGF_linear_rademacher hindep hε (sum_eigenvectorBasis_sq hH k)) hs0 hs1
  have hpt (ω : Ω) :
      Real.exp ((s / A.trace) * ProbabilityTheory.hutchinsonEst A ε ω) ≤
        ∑ k : Fin d, w k * Real.exp (s * (∑ i : Fin d, (hH.eigenvectorBasis k) i * ε i ω) ^ 2) := by
    have hconv := convexOn_exp.map_sum_le hw_nonneg hw_sum
      (p := fun k ↦ s * (∑ i : Fin d, (hH.eigenvectorBasis k) i * ε i ω) ^ 2)
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    refine Eq.trans_le ?_ hconv
    congr 1
    rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def,
      quadForm_eq_sum_eigenvalues_sq hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [w]; ring
  have hmeas_est : AEMeasurable (ProbabilityTheory.hutchinsonEst A ε) P :=
    aemeasurable_hutchinsonEst A fun i ↦ (hε i).aemeasurable
  have hint_rhs : MeasureTheory.Integrable
      (fun ω ↦ ∑ k : Fin d,
        w k * Real.exp (s * (∑ i : Fin d, (hH.eigenvectorBasis k) i * ε i ω) ^ 2)) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hk_bound k).1.const_mul (w k)
  have hint_lhs : MeasureTheory.Integrable
      (fun ω ↦ Real.exp ((s / A.trace) * ProbabilityTheory.hutchinsonEst A ε ω)) P :=
    Integrable.mono' hint_rhs ((hmeas_est.const_mul _).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  refine ⟨hint_lhs, ?_⟩
  rw [ProbabilityTheory.mgf]
  calc ∫ ω, Real.exp ((s / A.trace) * ProbabilityTheory.hutchinsonEst A ε ω) ∂P
      ≤ ∫ ω, ∑ k : Fin d,
          w k * Real.exp (s * (∑ i : Fin d, (hH.eigenvectorBasis k) i * ε i ω) ^ 2) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ∑ k : Fin d, w k *
          ∫ ω, Real.exp (s * (∑ i : Fin d, (hH.eigenvectorBasis k) i * ε i ω) ^ 2) ∂P := by
        rw [integral_finsetSum Finset.univ fun k _ ↦ (hk_bound k).1.const_mul (w k)]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ ≤ ∑ k : Fin d, w k * (1 - 2 * s) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hk_bound k).2 (hw_nonneg k (Finset.mem_univ k))
    _ = (1 - 2 * s) ^ (-(1 / 2 : ℝ)) := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun y ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y)
  have hderiv : ∀ y : ℝ, HasDerivAt f (-1 + y + Real.exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z + z ^ 2 / 2) (-1 + y) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y :=
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) ?_
    intro y _; rw [(hderiv y).deriv]; linarith [Real.add_one_le_exp (-y)]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at h0; norm_num at h0; linarith

private lemma integrable_and_mgf_neg_hutchinsonEst_posDef {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {ε : Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ i, ProbabilityTheory.HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.Integrable
      (fun ω ↦ Real.exp ((-t) * ProbabilityTheory.hutchinsonEst A ε ω)) P ∧
      ProbabilityTheory.mgf (ProbabilityTheory.hutchinsonEst A ε) P (-t) ≤
        Real.exp (-t * A.trace + 3 * t ^ 2 * A.trace ^ 2 / 2) := by
  have hmeas_est : AEMeasurable (ProbabilityTheory.hutchinsonEst A ε) P :=
    aemeasurable_hutchinsonEst A fun i ↦ (hε i).aemeasurable
  have hint_exp : MeasureTheory.Integrable
      (fun ω ↦ Real.exp ((-t) * ProbabilityTheory.hutchinsonEst A ε ω)) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hmeas_est.const_mul (-t)).exp.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
            (hutchinsonEst_nonneg_of_posDef hA ε ω)))
  have hae_rad := ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε i).map_eq
  have hbound_est : ∀ᵐ ω ∂P,
      ‖ProbabilityTheory.hutchinsonEst A ε ω‖ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| := by
    filter_upwards [hae_rad] with ω hω
    have habs (i : Fin d) : |ε i ω| = 1 := by rcases hω i with h | h <;> simp [h]
    rw [Real.norm_eq_abs, ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp [abs_mul, habs]
  have hmem2 : MeasureTheory.MemLp (ProbabilityTheory.hutchinsonEst A ε) 2 P :=
    MemLp.of_bound hmeas_est.aestronglyMeasurable _ hbound_est
  have hint1 : MeasureTheory.Integrable (ProbabilityTheory.hutchinsonEst A ε) P :=
    hmem2.integrable one_le_two
  have hint2 : MeasureTheory.Integrable
      (fun ω ↦ ProbabilityTheory.hutchinsonEst A ε ω ^ 2) P :=
    hmem2.integrable_sq
  have hmean : ∫ ω, ProbabilityTheory.hutchinsonEst A ε ω ∂P = A.trace :=
    ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher A hindep hε
  have hvar : ProbabilityTheory.variance (ProbabilityTheory.hutchinsonEst A ε) P =
      2 * ∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j ^ 2 :=
    ProbabilityTheory.variance_hutchinsonEst_rademacher hA.1.isSymm hindep hε
  have hsq_int : ∫ ω, ProbabilityTheory.hutchinsonEst A ε ω ^ 2 ∂P ≤ 3 * A.trace ^ 2 := by
    have hv := ProbabilityTheory.variance_eq_sub hmem2
    simp only [Pi.pow_apply] at hv; rw [hvar, hmean] at hv
    linarith [sum_sq_offDiagPart_le_trace_sq hA]
  have hpt (ω : Ω) :
      Real.exp ((-t) * ProbabilityTheory.hutchinsonEst A ε ω) ≤
        1 - t * ProbabilityTheory.hutchinsonEst A ε ω +
          t ^ 2 / 2 * ProbabilityTheory.hutchinsonEst A ε ω ^ 2 := by
    have hle := exp_neg_le_one_sub_add_sq_div_two
      (mul_nonneg ht (hutchinsonEst_nonneg_of_posDef hA ε ω))
    convert hle using 1 <;> ring
  have hint_1t : MeasureTheory.Integrable
      (fun ω ↦ 1 - t * ProbabilityTheory.hutchinsonEst A ε ω) P :=
    (integrable_const (1 : ℝ)).sub (hint1.const_mul t)
  have hint_rhs : MeasureTheory.Integrable
      (fun ω ↦ 1 - t * ProbabilityTheory.hutchinsonEst A ε ω +
        t ^ 2 / 2 * ProbabilityTheory.hutchinsonEst A ε ω ^ 2) P :=
    hint_1t.add (hint2.const_mul (t ^ 2 / 2))
  refine ⟨hint_exp, ?_⟩
  rw [ProbabilityTheory.mgf]
  calc ∫ ω, Real.exp ((-t) * ProbabilityTheory.hutchinsonEst A ε ω) ∂P
      ≤ ∫ ω, (1 - t * ProbabilityTheory.hutchinsonEst A ε ω +
          t ^ 2 / 2 * ProbabilityTheory.hutchinsonEst A ε ω ^ 2) ∂P :=
        integral_mono hint_exp hint_rhs hpt
    _ = 1 - t * A.trace + t ^ 2 / 2 * ∫ ω, ProbabilityTheory.hutchinsonEst A ε ω ^ 2 ∂P := by
        rw [integral_add hint_1t (hint2.const_mul (t ^ 2 / 2)),
          integral_sub (integrable_const (1 : ℝ)) (hint1.const_mul t),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hmean]
    _ ≤ 1 + (-t * A.trace + 3 * t ^ 2 * A.trace ^ 2 / 2) := by nlinarith [sq_nonneg t]
    _ ≤ Real.exp (-t * A.trace + 3 * t ^ 2 * A.trace ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-t * A.trace + 3 * t ^ 2 * A.trace ^ 2 / 2)]

/-! ### 3. Block Independence and Multi-Sample Exponential Tail Bounds -/

private lemma iIndepFun_hutchinsonEst {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (A : Matrix (Fin d) (Fin d) ℝ)
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (Z q i) P) :
    ProbabilityTheory.iIndepFun (fun q ↦ ProbabilityTheory.hutchinsonEst A (Z q)) P := by
  have : MeasureTheory.IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hblocks : ProbabilityTheory.iIndepFun (fun q ω i ↦ Z q i ω) P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun q ↦ AEMeasurable.of_eval fun i ↦ hmeas q i)]
    let e : (Fin m × Fin d → ℝ) ≃ᵐ (Fin m → Fin d → ℝ) :=
      ⟨Equiv.curry (Fin m) (Fin d) ℝ,
        measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (q, i),
        measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
    have he_map :
        (Measure.pi fun q : Fin m ↦ Measure.pi fun i : Fin d ↦ P.map (Z q i)).map e.symm =
          Measure.pi fun p : Fin m × Fin d ↦ P.map (Z p.1 p.2) := by
      have (q : Fin m) (i : Fin d) : MeasureTheory.IsProbabilityMeasure (P.map (Z q i)) :=
        ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas q i) .univ,
              Set.preimage_univ, measure_univ]⟩
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply e.symm.measurable (.univ_pi hs),
        show e.symm ⁻¹' (Set.univ.pi s) =
          Set.univ.pi fun q : Fin m ↦ Set.univ.pi fun i : Fin d ↦ s (q, i) by
            ext f; simp [e, Equiv.curry, Set.mem_pi], Measure.pi_pi]
      simp_rw [Measure.pi_pi]
      exact (Fintype.prod_prod_type fun p : Fin m × Fin d ↦ P.map (Z p.1 p.2) (s p)).symm
    rw [show P.map (fun ω q i ↦ Z q i ω) =
          (P.map (fun (ω : Ω) (p : Fin m × Fin d) ↦ Z p.1 p.2 ω)).map e by
          rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
            (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
      show P.map (fun (ω : Ω) (p : Fin m × Fin d) ↦ Z p.1 p.2 ω) =
          Measure.pi fun p ↦ P.map (Z p.1 p.2) from
          hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2,
      ← he_map, Measure.map_map e.measurable e.symm.measurable]
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext q
    exact ((hindep.precomp (g := fun i ↦ (q, i))
      (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun i ↦ hmeas q i).symm
  have hest_eq : (fun q ↦ ProbabilityTheory.hutchinsonEst A (Z q)) =
      fun q ω ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * Z q i ω * Z q j ω :=
    funext fun q ↦ funext fun ω ↦ by
      rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  rw [hest_eq]
  exact hblocks.comp (fun _ x ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j)
    (fun _ ↦ by fun_prop)

private lemma integrable_and_mgf_hutchinsonSampleEst_le_pow {d m : ℕ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (A : Matrix (Fin d) (Fin d) ℝ)
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P)
    {c B : ℝ} (hB : 0 ≤ B)
    (hsingle : ∀ q : Fin m,
      MeasureTheory.Integrable
        (fun ω ↦ Real.exp (c * ProbabilityTheory.hutchinsonEst A (Z q) ω)) P ∧
        ProbabilityTheory.mgf (ProbabilityTheory.hutchinsonEst A (Z q)) P c ≤ B) :
    MeasureTheory.Integrable
      (fun ω ↦ Real.exp (((m : ℝ) * c) * ProbabilityTheory.hutchinsonSampleEst A m Z ω)) P ∧
      ProbabilityTheory.mgf (ProbabilityTheory.hutchinsonSampleEst A m Z) P ((m : ℝ) * c) ≤
        B ^ m := by
  have hindY := iIndepFun_hutchinsonEst A hindep fun q i ↦ (hZ q i).aemeasurable
  have hmeasY (q : Fin m) : AEMeasurable (ProbabilityTheory.hutchinsonEst A (Z q)) P :=
    aemeasurable_hutchinsonEst A fun i ↦ (hZ q i).aemeasurable
  have hint_sum : MeasureTheory.Integrable
      (fun ω ↦ Real.exp (c * (∑ q : Fin m, ProbabilityTheory.hutchinsonEst A (Z q)) ω)) P := by
    suffices ∀ S : Finset (Fin m), MeasureTheory.Integrable
        (fun ω ↦ Real.exp (c * (∑ q ∈ S, ProbabilityTheory.hutchinsonEst A (Z q)) ω)) P from
      this Finset.univ
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [Finset.sum_insert hq]
      exact ((hindY.indepFun_finsetSum_of_notMem₀ hmeasY hq).symm).integrable_exp_mul_add
        (hsingle q).1 ih
  have hmgf_sum := hindY.mgf_sum₀ (t := c) hmeasY Finset.univ
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hscale_eq : (fun ω ↦ ((m : ℝ) * c) * ProbabilityTheory.hutchinsonSampleEst A m Z ω) =
      fun ω ↦ c * (∑ q : Fin m, ProbabilityTheory.hutchinsonEst A (Z q)) ω := by
    funext ω; rw [ProbabilityTheory.hutchinsonSampleEst_def, Finset.sum_apply]; field_simp [hmr]
  refine ⟨hint_sum.congr (.of_forall fun ω ↦ by dsimp; rw [← congr_fun hscale_eq ω]), ?_⟩
  have hexp_eq :
      (fun ω ↦ Real.exp (((m : ℝ) * c) * ProbabilityTheory.hutchinsonSampleEst A m Z ω)) =
        fun ω ↦ Real.exp (c * (∑ q : Fin m, ProbabilityTheory.hutchinsonEst A (Z q)) ω) :=
    congr_arg (fun f ω ↦ Real.exp (f ω)) hscale_eq
  rw [ProbabilityTheory.mgf, hexp_eq]
  change ProbabilityTheory.mgf (∑ q : Fin m, ProbabilityTheory.hutchinsonEst A (Z q)) P c ≤ B ^ m
  rw [hmgf_sum]
  suffices ∀ S : Finset (Fin m),
      ∏ q ∈ S, ProbabilityTheory.mgf (ProbabilityTheory.hutchinsonEst A (Z q)) P c ≤ B ^ S.card by
    simpa using this Finset.univ
  intro S; induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ']
    exact mul_le_mul (hsingle q).2 ih
      (Finset.prod_nonneg fun _ _ ↦ ProbabilityTheory.mgf_nonneg) hB

private lemma upper_tail_posDef {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    P.real {ω | (1 + ε₀) * A.trace ≤ ProbabilityTheory.hutchinsonSampleEst A m Z ω} ≤
      Real.exp (-(m : ℝ) * (ε₀ - Real.log (1 + ε₀)) / 2) := by
  have htr_pos : 0 < A.trace := posDef_trace_pos hd hA
  set s : ℝ := ε₀ / (2 * (1 + ε₀))
  have hs0 : 0 ≤ s := by positivity
  have hs1 : 2 * s < 1 := by
    have h2s : 2 * s = ε₀ / (1 + ε₀) := by
      dsimp [s]; field_simp [show (1 + ε₀ : ℝ) ≠ 0 by positivity]
    rw [h2s, div_lt_one (by positivity : (0 : ℝ) < 1 + ε₀)]; linarith
  have hmgf := integrable_and_mgf_hutchinsonSampleEst_le_pow hm A hindep hZ (c := s / A.trace)
    (B := (1 - 2 * s) ^ (-(1 / 2 : ℝ))) (Real.rpow_nonneg (by linarith) _) fun q ↦
      integrable_and_mgf_hutchinsonEst_posDef hd hA
        (hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2))
        (hZ q) hs0 hs1
  refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf ((1 + ε₀) * A.trace)
    (by positivity) hmgf.1).trans ?_
  refine (mul_le_mul_of_nonneg_left hmgf.2 (Real.exp_pos _).le).trans_eq ?_
  have h1s : 1 - 2 * s = (1 + ε₀)⁻¹ := by
    dsimp [s]; field_simp [show (1 + ε₀ : ℝ) ≠ 0 by positivity]; ring
  have hrpow : (1 - 2 * s) ^ (-(1 / 2 : ℝ)) = Real.exp (Real.log (1 + ε₀) / 2) := by
    rw [h1s, Real.rpow_def_of_pos (inv_pos.mpr (by positivity)), Real.log_inv]; congr 1; ring
  rw [hrpow, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
  have hts : -((m : ℝ) * (s / A.trace)) * ((1 + ε₀) * A.trace) = -(m : ℝ) * (ε₀ / 2) := by
    dsimp [s]; field_simp [htr_pos.ne', show (1 + ε₀ : ℝ) ≠ 0 by positivity]
  rw [hts]; ring

private lemma lower_tail_posDef {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    P.real {ω | ProbabilityTheory.hutchinsonSampleEst A m Z ω ≤ (1 - ε₀) * A.trace} ≤
      Real.exp (-(m : ℝ) * ε₀ ^ 2 / 6) := by
  have htr_pos : 0 < A.trace := posDef_trace_pos hd hA
  set s : ℝ := ε₀ / (3 * A.trace)
  have hmgf := integrable_and_mgf_hutchinsonSampleEst_le_pow hm A hindep hZ (c := -s)
    (B := Real.exp (-s * A.trace + 3 * s ^ 2 * A.trace ^ 2 / 2)) (Real.exp_pos _).le fun q ↦
      integrable_and_mgf_neg_hutchinsonEst_posDef hA
        (hindep.precomp (g := fun i ↦ (q, i)) (fun _ _ h ↦ (Prod.mk.inj h).2))
        (hZ q) (by positivity)
  have hneg : (m : ℝ) * (-s) = -((m : ℝ) * s) := by ring
  rw [hneg] at hmgf
  refine (ProbabilityTheory.measure_le_le_exp_mul_mgf ((1 - ε₀) * A.trace)
    (neg_nonpos.mpr (by positivity)) hmgf.1).trans ?_
  refine (mul_le_mul_of_nonneg_left hmgf.2 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
  dsimp [s]; field_simp [htr_pos.ne']; ring

/-- Non-asymptotic exponential tail bound for the multi-sample Rademacher Hutchinson estimator on
positive or negative definite symmetric matrices (`ε₀ > 0`, `0 < m`). -/
theorem measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le {d m : ℕ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef ∨ (-A).PosDef)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    P.real {ω | ε₀ * |A.trace| < |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace|} ≤
      2 * Real.exp (-(m : ℝ) * min ((ε₀ - Real.log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp :
        {ω | ε₀ * |(0 : Matrix (Fin 0) (Fin 0) ℝ).trace| <
          |ProbabilityTheory.hutchinsonSampleEst (0 : Matrix (Fin 0) (Fin 0) ℝ) m Z ω -
            (0 : Matrix (Fin 0) (Fin 0) ℝ).trace|} = ∅ := by ext ω; simp
    have hA0 : A = 0 := by ext i; exact Fin.elim0 i
    subst hA0; rw [hemp, measureReal_empty]; positivity
  suffices hpos : ∀ {B : Matrix (Fin d) (Fin d) ℝ}, B.PosDef →
      P.real {ω | ε₀ * |B.trace| < |ProbabilityTheory.hutchinsonSampleEst B m Z ω - B.trace|} ≤
        2 * Real.exp (-(m : ℝ) * min ((ε₀ - Real.log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6)) by
    rcases hA with hA | hnegA
    · exact hpos hA
    · have heq_set :
          {ω | ε₀ * |A.trace| < |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace|} =
            {ω | ε₀ * |(-A).trace| <
              |ProbabilityTheory.hutchinsonSampleEst (-A) m Z ω - (-A).trace|} := by
        ext ω
        have hest : ProbabilityTheory.hutchinsonSampleEst (-A) m Z ω =
            -ProbabilityTheory.hutchinsonSampleEst A m Z ω := by
          simp [ProbabilityTheory.hutchinsonSampleEst_def, ProbabilityTheory.hutchinsonEst_def,
            ProbabilityTheory.quadForm_def, Finset.mul_sum]
        simp only [Set.mem_ofPred_eq, hest, Matrix.trace_neg, abs_neg,
          show -ProbabilityTheory.hutchinsonSampleEst A m Z ω - -A.trace =
            -(ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace) by ring]
      rw [heq_set]; exact hpos hnegA
  intro B hB
  have htr_pos : 0 < B.trace := posDef_trace_pos hd hB
  have hsub :
      {ω | ε₀ * |B.trace| < |ProbabilityTheory.hutchinsonSampleEst B m Z ω - B.trace|} ⊆
        {ω | (1 + ε₀) * B.trace ≤ ProbabilityTheory.hutchinsonSampleEst B m Z ω} ∪
          {ω | ProbabilityTheory.hutchinsonSampleEst B m Z ω ≤ (1 - ε₀) * B.trace} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_of_pos htr_pos, lt_abs] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with hgt | hlt
    · left; linarith
    · right; linarith
  have h1 := upper_tail_posDef hd hm hB hε₀ hindep hZ
  have h2 := lower_tail_posDef hd hm hB hε₀ hindep hZ
  set r := min ((ε₀ - Real.log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6)
  have hr1 : -(m : ℝ) * ((ε₀ - Real.log (1 + ε₀)) / 2) ≤ -(m : ℝ) * r := by
    nlinarith [min_le_left ((ε₀ - Real.log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6),
      show (0 : ℝ) < m by positivity]
  have hr2 : -(m : ℝ) * (ε₀ ^ 2 / 6) ≤ -(m : ℝ) * r := by
    nlinarith [min_le_right ((ε₀ - Real.log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6),
      show (0 : ℝ) < m by positivity]
  calc P.real {ω | ε₀ * |B.trace| < |ProbabilityTheory.hutchinsonSampleEst B m Z ω - B.trace|}
      ≤ P.real ({ω | (1 + ε₀) * B.trace ≤ ProbabilityTheory.hutchinsonSampleEst B m Z ω} ∪
          {ω | ProbabilityTheory.hutchinsonSampleEst B m Z ω ≤ (1 - ε₀) * B.trace}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (1 + ε₀) * B.trace ≤ ProbabilityTheory.hutchinsonSampleEst B m Z ω} +
          P.real {ω | ProbabilityTheory.hutchinsonSampleEst B m Z ω ≤ (1 - ε₀) * B.trace} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * (ε₀ - Real.log (1 + ε₀)) / 2) +
          Real.exp (-(m : ℝ) * ε₀ ^ 2 / 6) := add_le_add h1 h2
    _ ≤ Real.exp (-(m : ℝ) * r) + Real.exp (-(m : ℝ) * r) :=
        add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    _ = 2 * Real.exp (-(m : ℝ) * r) := by ring

/-! ### 4. Logarithm Inequalities and Sample Complexity Bounds (Theorem 8) -/

private lemma log_one_add_le_sub_sq_div {x b : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + b)) := by
  have hb0 : 0 ≤ b := hx0.trans hxb
  let f : ℝ → ℝ := fun y ↦ y - y ^ 2 / (2 * (1 + b)) - Real.log (1 + y)
  have hderiv : ∀ y : ℝ, y ≠ -1 → HasDerivAt f (1 - y / (1 + b) - (1 + y)⁻¹) y := by
    intro y hy1
    have hy1' : 1 + y ≠ 0 := by intro h; apply hy1; linarith
    have h1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / (2 * (1 + b))) (1 - y / (1 + b)) y :=
      ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 2).div_const (2 * (1 + b)))).congr_deriv
        (by dsimp; field_simp [show (1 + b : ℝ) ≠ 0 by positivity])
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) ((1 + y)⁻¹ * 1) y := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hy1').comp y ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y))
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun y hy ↦ (hderiv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy ↦ by
        have hy' : y ∈ Set.Ioo (0 : ℝ) b := by rwa [interior_Icc] at hy
        exact (hderiv y (by linarith [hy'.1])).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y ∈ Set.Ioo (0 : ℝ) b := by rwa [interior_Icc] at hy
    rw [(hderiv y (by linarith [hy'.1])).deriv]
    have hy1 : 0 < 1 + y := by linarith [hy'.1]
    have hnum : 0 ≤ y * (b - y) / ((1 + b) * (1 + y)) :=
      div_nonneg (mul_nonneg hy'.1.le (by linarith [hy'.2])) (by positivity)
    have heq : 1 - y / (1 + b) - (1 + y)⁻¹ = y * (b - y) / ((1 + b) * (1 + y)) := by
      field_simp [hy1.ne', show (1 + b : ℝ) ≠ 0 by positivity]; ring
    linarith
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hb0⟩ ⟨hx0, hxb⟩ hx0
  dsimp [f] at h0; norm_num at h0; linarith

private lemma thm_trace_of_const {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef ∨ (-A).PosDef)
    {ε₀ ζ₀ c : ℝ} (hc : 0 < c) (hε₀ : 0 < ε₀) (hζ₀ : ζ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ε₀ ^ 2 / c ≤ min ((ε₀ - Real.log (1 + ε₀)) / 2) (ε₀ ^ 2 / 6))
    (hm : c * ε₀⁻¹ ^ 2 * Real.log (2 / ζ₀) ≤ (m : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ₀ ≤ P.real {ω | |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace| ≤
      ε₀ * |A.trace|} := by
  have hlog_pos : 0 < Real.log (2 / ζ₀) :=
    Real.log_pos ((one_lt_div hζ₀.1).mpr (by linarith [hζ₀.2]))
  have hm_pos : 0 < m := by
    exact_mod_cast (show (0 : ℝ) < m by
      have : 0 < c * ε₀⁻¹ ^ 2 * Real.log (2 / ζ₀) := by positivity
      linarith)
  have hexp_le : 2 * Real.exp (-(m : ℝ) * (ε₀ ^ 2 / c)) ≤ ζ₀ := by
    have h1 : Real.log (2 / ζ₀) ≤ (m : ℝ) * (ε₀ ^ 2 / c) := by
      have hmul := mul_le_mul_of_nonneg_right hm (div_nonneg (sq_nonneg ε₀) hc.le)
      have heq : c * ε₀⁻¹ ^ 2 * Real.log (2 / ζ₀) * (ε₀ ^ 2 / c) = Real.log (2 / ζ₀) := by
        field_simp [hε₀.ne', hc.ne']
      linarith
    have h2 : Real.exp (-(m : ℝ) * (ε₀ ^ 2 / c)) ≤ ζ₀ / 2 := by
      rw [show -(m : ℝ) * (ε₀ ^ 2 / c) = -((m : ℝ) * (ε₀ ^ 2 / c)) by ring, Real.exp_neg,
        ← inv_div (2 : ℝ) ζ₀]
      exact inv_anti₀ (div_pos two_pos hζ₀.1)
        ((Real.exp_log (div_pos two_pos hζ₀.1)).symm.trans_le (Real.exp_le_exp.mpr h1))
    linarith
  set S : Set Ω :=
    {ω | |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace| ≤ ε₀ * |A.trace|}
  have huniv : P.real Set.univ ≤ P.real S + P.real Sᶜ := by
    rw [← Set.union_compl_self S]; exact measureReal_union_le S Sᶜ
  have htail : P.real Sᶜ ≤ ζ₀ := by
    have hcompl :
        Sᶜ = {ω | ε₀ * |A.trace| < |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace|} := by
      ext ω; simp [S, not_le]
    rw [hcompl]
    refine (measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le hm_pos hA hε₀ hindep hZ).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two).trans hexp_le
    nlinarith [show (0 : ℝ) < m by positivity]
  rw [probReal_univ] at huniv; linarith

/-- **Hutchinson Trace Sample Complexity on `(0, 1 / 2]` with Exact Constant `6`**
(Theorem 8, Section 4.2, of `arXiv:1503.06394v1` in the regime `ε₀ ∈ (0, 1 / 2]`,
which covers `ε₀ = ε / 3` used in the log-determinant complexity theorems). -/
theorem thm_trace_of_le_half {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef ∨ (-A).PosDef)
    {ε₀ ζ₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hζ₀ : ζ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : 6 * ε₀⁻¹ ^ 2 * Real.log (2 / ζ₀) ≤ (m : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ₀ ≤ P.real {ω | |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace| ≤
      ε₀ * |A.trace|} := by
  have hlog := log_one_add_le_sub_sq_div hε₀.1.le hε₀.2
  norm_num at hlog
  exact thm_trace_of_const hA (by norm_num) hε₀.1 hζ₀
    (le_min (by linarith) le_rfl) hm hindep hZ

/-- **Full-Range Hutchinson Trace Sample Complexity** (Theorem 8, Section 4.2, of
`arXiv:1503.06394v1` on `ε₀ ∈ (0, 1)` with uniform constant `8`). -/
theorem thm_trace {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef ∨ (-A).PosDef)
    {ε₀ ζ₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (hζ₀ : ζ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : 8 * ε₀⁻¹ ^ 2 * Real.log (2 / ζ₀) ≤ (m : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ₀ ≤ P.real {ω | |ProbabilityTheory.hutchinsonSampleEst A m Z ω - A.trace| ≤
      ε₀ * |A.trace|} := by
  have hlog := log_one_add_le_sub_sq_div hε₀.1.le hε₀.2.le
  norm_num at hlog
  exact thm_trace_of_const hA (by norm_num) hε₀.1 hζ₀
    (le_min (by linarith) (by nlinarith [sq_nonneg ε₀])) hm hindep hZ

end Papers.arxiv_1503_06394
