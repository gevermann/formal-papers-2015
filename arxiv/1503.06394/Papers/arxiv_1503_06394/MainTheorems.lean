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

public import Papers.arxiv_1503_06394.ChebyshevBounds
public import Papers.arxiv_1503_06394.HutchinsonTrace
public import Papers.arxiv_1503_06394.SpanningTrees

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Approximation Guarantees and Spanning-Tree Corollaries

Formalizes the main theorems and corollaries of Han, Malioutov, and Shin (`arXiv:1503.06394v1`):

* `thm_main1` (Theorem 1, Section 3.1 & Section 4.3): multiplicative `ε`-approximation
  guarantee for Algorithm 1 on positive definite matrices `B` with spectrum in `[δ, 1 - δ]`.
* `thm_main2` (Theorem 2, Section 3.2): additive `ε d`-approximation guarantee for
  Algorithm 2 on non-singular matrices `C` with singular values in `[σ_min, σ_max]`.
* `cor1` (Corollary 3, Section 3.2 & Appendix A): multiplicative `ε`-approximation when
  `σ_max < 1`.
* `cor2` (Corollary 4, Section 3.2 & Appendix B): multiplicative `ε`-approximation when
  `σ_min > 1`.
* `cor_tree_of_isAcyclic` and `cor_tree` (Corollary 5, Section 3.3 & Appendix C):
  multiplicative `ε`-approximation for counting spanning trees `τ(G)` of a graph `G` with a
  universal vertex `i^*`, both in the acyclic base case (with the paper's `(Δ_avg - 1) / 4`
  factor) and in the general graph case (with the `(Δ_avg - 1) / (4 (Δ_max - 1))` factor).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_1503_06394

/-! ### 1. Theorem 1: Positive Definite Matrices (Section 3.1) -/

private lemma bernsteinRateK_sub_one_inv {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (bernsteinRateK δ - 1)⁻¹ = (Real.sqrt (2 / δ - 1) - 1) / 2 := by
  have hδ0 : 0 < δ := hδ.1
  have hδhalf : δ < 1 / 2 := hδ.2
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hlt : Real.sqrt δ < Real.sqrt (2 - δ) := Real.sqrt_lt_sqrt hδ0.le (by linarith)
  have hden_ne : Real.sqrt (2 - δ) - Real.sqrt δ ≠ 0 := by linarith
  have hk1 : bernsteinRateK δ - 1 = 2 * Real.sqrt δ / (Real.sqrt (2 - δ) - Real.sqrt δ) := by
    rw [bernsteinRateK_def, div_sub_one hden_ne]
    congr 1
    ring
  have hsqrt_div : Real.sqrt (2 - δ) = Real.sqrt δ * Real.sqrt (2 / δ - 1) := by
    rw [← Real.sqrt_mul hδ0.le]
    congr 1
    field_simp [hδ0.ne']
  rw [hk1, inv_div, hsqrt_div]
  have h2δ : (2 : ℝ) * Real.sqrt δ ≠ 0 := mul_ne_zero two_ne_zero hsδ.ne'
  field_simp [h2δ, hsδ.ne']

private lemma degree_bound_implies_chebyshev_error_le {δ ε : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) {n : ℕ}
    (hn : Real.log ((20 / ε) * (Real.sqrt (2 / δ - 1) - 1) *
      (Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ)))) /
      Real.log ((Real.sqrt (2 - δ) + Real.sqrt δ) / (Real.sqrt (2 - δ) - Real.sqrt δ)) ≤
      (n : ℝ)) :
    20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) ≤
      (ε / 2) * Real.log (1 / (1 - δ)) := by
  have hδ0 : 0 < δ := hδ.1
  have hδhalf : δ < 1 / 2 := hδ.2
  have hK_gt : 1 < bernsteinRateK δ := bernsteinRateK_gt_one hδ
  have hK_pos : 0 < bernsteinRateK δ := zero_lt_one.trans hK_gt
  have hK1_pos : 0 < bernsteinRateK δ - 1 := sub_pos.mpr hK_gt
  have hlogK_pos : 0 < Real.log (bernsteinRateK δ) := Real.log_pos hK_gt
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hinv_gt : 1 < 1 / (1 - δ) := (one_lt_div h1δ_pos).mpr (by linarith)
  have hlog1δ_pos : 0 < Real.log (1 / (1 - δ)) := Real.log_pos hinv_gt
  have h2δ_gt : 2 < 2 * (1 / δ - 1) := by
    have : 2 < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
    linarith
  have hlog2δ_pos : 0 < Real.log (2 * (1 / δ - 1)) := Real.log_pos (by linarith)
  have hsqrt_gt : 1 < Real.sqrt (2 / δ - 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 / δ - 1) := Real.sqrt_lt_sqrt zero_le_one (by
          have : 2 < 2 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
          linarith)
  set A : ℝ := (20 / ε) * (Real.sqrt (2 / δ - 1) - 1) *
    (Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ)))
  have hA_pos : 0 < A := by
    have h1 : 0 < 20 / ε := by positivity
    have h2 : 0 < Real.sqrt (2 / δ - 1) - 1 := sub_pos.mpr hsqrt_gt
    have h3 : 0 < Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ)) :=
      div_pos hlog2δ_pos hlog1δ_pos
    exact mul_pos (mul_pos h1 h2) h3
  have hn' : Real.log A / Real.log (bernsteinRateK δ) ≤ (n : ℝ) := by
    simpa [A, bernsteinRateK_def] using hn
  have hlogA_le : Real.log A ≤ (n : ℝ) * Real.log (bernsteinRateK δ) :=
    (div_le_iff₀ hlogK_pos).mp hn'
  have hA_le_Kn : A ≤ bernsteinRateK δ ^ n := by
    calc A = Real.exp (Real.log A) := (Real.exp_log hA_pos).symm
      _ ≤ Real.exp ((n : ℝ) * Real.log (bernsteinRateK δ)) := Real.exp_le_exp.mpr hlogA_le
      _ = bernsteinRateK δ ^ n := by
          rw [mul_comm, ← Real.rpow_def_of_pos hK_pos, Real.rpow_natCast]
  have hA_eq : A = (2 / ε) * (20 * Real.log (2 * (δ⁻¹ - 1)) /
      ((bernsteinRateK δ - 1) * Real.log (1 / (1 - δ)))) := by
    have hinv_eq : (bernsteinRateK δ - 1)⁻¹ = (Real.sqrt (2 / δ - 1) - 1) / 2 :=
      bernsteinRateK_sub_one_inv hδ
    have hsqrt_sub : Real.sqrt (2 / δ - 1) - 1 = 2 * (bernsteinRateK δ - 1)⁻¹ := by linarith
    have hδ_inv : 1 / δ = δ⁻¹ := one_div δ
    dsimp [A]
    rw [hsqrt_sub, hδ_inv]
    field_simp [hε.ne', hlog1δ_pos.ne', hK1_pos.ne']
  rw [hA_eq] at hA_le_Kn
  have hKn_pos : 0 < bernsteinRateK δ ^ n := pow_pos hK_pos n
  have hmul := mul_le_mul_of_nonneg_left hA_le_Kn
    (show 0 ≤ (ε / 2) * Real.log (1 / (1 - δ)) / bernsteinRateK δ ^ n by positivity)
  have hlhs : ((ε / 2) * Real.log (1 / (1 - δ)) / bernsteinRateK δ ^ n) *
      ((2 / ε) * (20 * Real.log (2 * (δ⁻¹ - 1)) /
        ((bernsteinRateK δ - 1) * Real.log (1 / (1 - δ))))) =
      20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) := by
    field_simp [hε.ne', hlog1δ_pos.ne', hK1_pos.ne', hKn_pos.ne']
  have hrhs : ((ε / 2) * Real.log (1 / (1 - δ)) / bernsteinRateK δ ^ n) * bernsteinRateK δ ^ n =
      (ε / 2) * Real.log (1 / (1 - δ)) := by
    field_simp [hKn_pos.ne']
  linarith

private lemma d_mul_log_inv_one_sub_le_abs_log_det {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (heig : ∀ i : Fin d, hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ)) :
    (d : ℝ) * Real.log (1 / (1 - δ)) ≤ |Real.log B.det| := by
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have hdet_eq : B.det = ∏ i : Fin d, hB.1.eigenvalues i := by
    simpa using hB.1.det_eq_prod_eigenvalues
  have hlog_det : Real.log B.det = ∑ i : Fin d, Real.log (hB.1.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ ↦ (hB.eigenvalues_pos i).ne']
  have hterm : ∀ i : Fin d, Real.log (1 / (1 - δ)) ≤ -Real.log (hB.1.eigenvalues i) := by
    intro i
    rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log (hB.eigenvalues_pos i) (heig i).2)
  have hsum : (d : ℝ) * Real.log (1 / (1 - δ)) ≤ -Real.log B.det := by
    rw [hlog_det, ← Finset.sum_neg_distrib]
    calc (d : ℝ) * Real.log (1 / (1 - δ))
        = ∑ _ : Fin d, Real.log (1 / (1 - δ)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ i : Fin d, -Real.log (hB.1.eigenvalues i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  exact hsum.trans (neg_le_abs _)

/-- **Theorem 1** (Section 3.1): given `ε, ζ ∈ (0, 1)`, a positive definite
matrix `B ∈ ℝ^{d × d}` with eigenvalues in `[δ, 1 - δ]` (`δ ∈ (0, 1 / 2)`), sample count
`m ≥ 54 ε⁻² log(2 / ζ)`, and polynomial degree `n` meeting the Bernstein threshold, Algorithm 1
outputs `Γ` satisfying `Pr[|log det B - Γ| ≤ ε |log det B|] ≥ 1 - ζ`. -/
theorem thm_main1 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (heig : ∀ i : Fin d, hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ))
    {ε ζ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : 54 * ε ^ (-2 : ℤ) * Real.log (2 / ζ) ≤ (m : ℝ))
    (hn : Real.log ((20 / ε) * (Real.sqrt (2 / δ - 1) - 1) *
      (Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ)))) /
      Real.log ((Real.sqrt (2 - δ) + Real.sqrt δ) / (Real.sqrt (2 - δ) - Real.sqrt δ)) ≤
      (n : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ ≤ P.real {ω | |Real.log B.det - alg1Estimate B δ m n (fun q i ↦ Z q i ω)| ≤
      ε * |Real.log B.det|} := by
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ.2]
  have hlog1δ_pos : 0 < Real.log (1 / (1 - δ)) :=
    Real.log_pos ((one_lt_div h1δ_pos).mpr (by linarith [hδ.1]))
  have herr_scalar := degree_bound_implies_chebyshev_error_le hδ hε.1 hn
  have herr_strict :
      20 * Real.log (2 * (δ⁻¹ - 1)) / ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) <
        Real.log (1 / (1 - δ)) := by
    nlinarith [hε.2]
  let P_mat : Matrix (Fin d) (Fin d) ℝ :=
    Polynomial.aeval ((1 : Matrix (Fin d) (Fin d) ℝ) - B) (logOneSubChebyshevPoly δ n)
  have hP_neg_pd : (-P_mat).PosDef :=
    neg_aeval_logOneSubChebyshevPoly_posDef hδ hB heig herr_strict
  have htrace_m :
      6 * (ε / 3)⁻¹ ^ 2 * Real.log (2 / ζ) ≤ (m : ℝ) := by
    have hconst : 6 * (ε / 3)⁻¹ ^ 2 * Real.log (2 / ζ) =
        54 * ε ^ (-2 : ℤ) * Real.log (2 / ζ) := by
      rw [zpow_neg]
      field_simp [hε.1.ne']
      ring
    linarith
  have hconc := thm_trace_of_le_half (Or.inr hP_neg_pd)
    ⟨by linarith [hε.1], by linarith [hε.2]⟩ hζ htrace_m hindep hZ
  have hdckn : |Real.log B.det - P_mat.trace| ≤ (ε / 2) * |Real.log B.det| := by
    calc |Real.log B.det - P_mat.trace|
        ≤ 20 * (d : ℝ) * Real.log (2 * (δ⁻¹ - 1)) /
            ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n) :=
          thm_dckn hδ hB heig n
      _ = (d : ℝ) * (20 * Real.log (2 * (δ⁻¹ - 1)) /
            ((bernsteinRateK δ - 1) * bernsteinRateK δ ^ n)) := by ring
      _ ≤ (d : ℝ) * ((ε / 2) * Real.log (1 / (1 - δ))) :=
          mul_le_mul_of_nonneg_left herr_scalar (Nat.cast_nonneg d)
      _ = (ε / 2) * ((d : ℝ) * Real.log (1 / (1 - δ))) := by ring
      _ ≤ (ε / 2) * |Real.log B.det| :=
          mul_le_mul_of_nonneg_left (d_mul_log_inv_one_sub_le_abs_log_det hB hδ heig)
            (by linarith [hε.1])
  have htr_le : |P_mat.trace| ≤ (3 / 2) * |Real.log B.det| := by
    have htri : |P_mat.trace| - |Real.log B.det| ≤ |Real.log B.det - P_mat.trace| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub P_mat.trace (Real.log B.det)
    nlinarith [abs_nonneg (Real.log B.det), hε.2]
  refine hconc.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [alg1Estimate_eq_hutchinsonSampleEst]
  have hest_eq :
      ProbabilityTheory.hutchinsonSampleEst P_mat m (fun q i (_ : Unit) ↦ Z q i ω) () =
        ProbabilityTheory.hutchinsonSampleEst P_mat m Z ω := by
    simp only [ProbabilityTheory.hutchinsonSampleEst_def, ProbabilityTheory.hutchinsonEst_def,
      ProbabilityTheory.quadForm_def]
  rw [hest_eq]
  have h1 : |P_mat.trace - ProbabilityTheory.hutchinsonSampleEst P_mat m Z ω| ≤
      (ε / 2) * |Real.log B.det| := by
    rw [abs_sub_comm]
    calc |ProbabilityTheory.hutchinsonSampleEst P_mat m Z ω - P_mat.trace|
        ≤ (ε / 3) * |P_mat.trace| := hω
      _ ≤ (ε / 3) * ((3 / 2) * |Real.log B.det|) :=
          mul_le_mul_of_nonneg_left htr_le (by linarith [hε.1])
      _ = (ε / 2) * |Real.log B.det| := by ring
  calc |Real.log B.det - ProbabilityTheory.hutchinsonSampleEst P_mat m Z ω|
      = |(Real.log B.det - P_mat.trace) +
          (P_mat.trace - ProbabilityTheory.hutchinsonSampleEst P_mat m Z ω)| := by ring_nf
    _ ≤ |Real.log B.det - P_mat.trace| +
          |P_mat.trace - ProbabilityTheory.hutchinsonSampleEst P_mat m Z ω| := abs_add_le _ _
    _ ≤ (ε / 2) * |Real.log B.det| + (ε / 2) * |Real.log B.det| := add_le_add hdckn h1
    _ = ε * |Real.log B.det| := by ring

/-! ### 2. Theorem 2: General Non-Singular Matrices (Section 3.2) -/

private lemma transpose_mul_self_quadForm_eq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    let hCTC := Matrix.isHermitian_conjTranspose_mul_self C
    let y : Fin d → ℝ := star hCTC.eigenvectorUnitary.1 *ᵥ x
    dotProduct y y = dotProduct x x ∧
      dotProduct x ((Cᵀ * C) *ᵥ x) = ∑ k : Fin d, hCTC.eigenvalues k * y k ^ 2 := by
  intro hCTC y
  let U := hCTC.eigenvectorUnitary
  have hy_norm : dotProduct y y = dotProduct x x := by
    dsimp [y, U]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec]
    have hUU : U.1 * star U.1 = 1 := Unitary.coe_mul_star_self U
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hUU
    rw [hUU, Matrix.one_mulVec]
  have hspec : Cᵀ * C = U.1 * Matrix.diagonal hCTC.eigenvalues * star U.1 := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hCTC.spectral_theorem
  have hquad : dotProduct x ((Cᵀ * C) *ᵥ x) = ∑ k : Fin d, hCTC.eigenvalues k * y k ^ 2 := by
    have hUstar : star U.1 = U.1ᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have h1 : dotProduct x ((Cᵀ * C) *ᵥ x) =
        dotProduct x ((U.1 * Matrix.diagonal hCTC.eigenvalues * star U.1) *ᵥ x) := by
      rw [hspec]
    rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hUstar, ← Matrix.mulVec_mulVec]
    change dotProduct y (Matrix.diagonal hCTC.eigenvalues *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  exact ⟨hy_norm, hquad⟩

private lemma transpose_mul_self_posDef {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {σMin : ℝ} (hσMin : 0 < σMin)
    (heig : ∀ i : Fin d, σMin ^ 2 ≤ (Matrix.isHermitian_conjTranspose_mul_self C).eigenvalues i) :
    (Cᵀ * C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self C, fun x hx ↦ ?_⟩
  rw [star_trivial]
  obtain ⟨hy_norm, hquad⟩ := transpose_mul_self_quadForm_eq C x
  rw [hquad]
  have hx_pos : 0 < dotProduct x x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    simpa [dotProduct, sq] using
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let y : Fin d → ℝ :=
    star (Matrix.isHermitian_conjTranspose_mul_self C).eigenvectorUnitary.1 *ᵥ x
  have hy_pos : 0 < ∑ k : Fin d, y k ^ 2 := by
    simpa [y, dotProduct, sq] using hx_pos.trans_eq hy_norm.symm
  calc (0 : ℝ) < σMin ^ 2 * ∑ k : Fin d, y k ^ 2 := mul_pos (sq_pos_of_pos hσMin) hy_pos
    _ = ∑ k : Fin d, σMin ^ 2 * y k ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin d, (Matrix.isHermitian_conjTranspose_mul_self C).eigenvalues k * y k ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (heig k) (sq_nonneg _)

private lemma posDef_normalized_transpose_mul_self {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {σMin σMax : ℝ} (hσMin : 0 < σMin) (hσMax : σMin < σMax)
    (heig : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self C).eigenvalues i ∈ Set.Icc (σMin ^ 2) (σMax ^ 2)) :
    let B : Matrix (Fin d) (Fin d) ℝ := (σMin ^ 2 + σMax ^ 2)⁻¹ • (Cᵀ * C)
    let δ : ℝ := σMin ^ 2 / (σMin ^ 2 + σMax ^ 2)
    B.PosDef ∧ δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      ∀ (hB : B.PosDef) (i : Fin d), hB.1.eigenvalues i ∈ Set.Icc δ (1 - δ) := by
  intro B δ
  have hS : 0 < σMin ^ 2 + σMax ^ 2 := by positivity
  have hδ0 : 0 < δ := div_pos (sq_pos_of_pos hσMin) hS
  have hδhalf : δ < 1 / 2 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ hS (by norm_num)]
    nlinarith [sq_pos_of_pos hσMin]
  let hCTC := Matrix.isHermitian_conjTranspose_mul_self C
  have hCTC_pd : (Cᵀ * C).PosDef := transpose_mul_self_posDef hσMin fun i ↦ (heig i).1
  have hB_pd : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      simp only [B, Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
      congr 1
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hCTC.eq i) j
    · rw [star_trivial]
      dsimp [B]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hCTC_pd).2 hx
      rw [star_trivial] at hpos
      exact mul_pos (inv_pos.mpr hS) hpos
  refine ⟨hB_pd, ⟨hδ0, hδhalf⟩, fun hB i ↦ ?_⟩
  let v := hB.1.eigenvectorBasis i
  let x : Fin d → ℝ := ⇑v
  have heig_eq : hB.1.eigenvalues i = dotProduct x (B *ᵥ x) := by
    simpa [x, v] using hB.1.eigenvalues_eq i
  have hdotB : dotProduct x (B *ᵥ x) = (σMin ^ 2 + σMax ^ 2)⁻¹ * dotProduct x ((Cᵀ * C) *ᵥ x) := by
    simp [B, Matrix.smul_mulVec, dotProduct_smul]
  have hx_norm : dotProduct x x = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [hB.1.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [x, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  obtain ⟨hy_dot, hquadCTC⟩ := transpose_mul_self_quadForm_eq C x
  let y : Fin d → ℝ := star hCTC.eigenvectorUnitary.1 *ᵥ x
  have hy_norm : ∑ k : Fin d, y k ^ 2 = 1 := by
    simpa [y, dotProduct, sq] using hy_dot.trans hx_norm
  have hlow : σMin ^ 2 ≤ dotProduct x ((Cᵀ * C) *ᵥ x) := by
    rw [hquadCTC]
    calc σMin ^ 2 = ∑ k : Fin d, σMin ^ 2 * y k ^ 2 := by
          rw [← Finset.mul_sum, hy_norm, mul_one]
      _ ≤ ∑ k : Fin d, hCTC.eigenvalues k * y k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (heig k).1 (sq_nonneg _)
  have hhigh : dotProduct x ((Cᵀ * C) *ᵥ x) ≤ σMax ^ 2 := by
    rw [hquadCTC]
    calc ∑ k : Fin d, hCTC.eigenvalues k * y k ^ 2
        ≤ ∑ k : Fin d, σMax ^ 2 * y k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (heig k).2 (sq_nonneg _)
      _ = σMax ^ 2 := by rw [← Finset.mul_sum, hy_norm, mul_one]
  rw [heig_eq, hdotB]
  refine ⟨?_, ?_⟩
  · dsimp [δ]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hS.le)
  · have h1δ : 1 - δ = σMax ^ 2 * (σMin ^ 2 + σMax ^ 2)⁻¹ := by
      dsimp [δ]
      field_simp [hS.ne']
      ring
    rw [h1δ, mul_comm (σMax ^ 2)]
    exact mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hS.le)

private lemma degreeComplexityN_ge_main1 {σMin σMax ε : ℝ}
    (hσMin : 0 < σMin) (hσMax : σMin < σMax) (hε : 0 < ε)
    (hε_lt : ε < (1 / 2) * Real.log (1 + (σMax / σMin) ^ 2)) :
    let κ : ℝ := σMax / σMin
    let δ : ℝ := σMin ^ 2 / (σMin ^ 2 + σMax ^ 2)
    let ε₁ : ℝ := 2 * ε / Real.log (1 + κ ^ 2)
    Real.log ((20 / ε₁) * (Real.sqrt (2 / δ - 1) - 1) *
      (Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ)))) /
      Real.log ((Real.sqrt (2 - δ) + Real.sqrt δ) / (Real.sqrt (2 - δ) - Real.sqrt δ)) ≤
      degreeComplexityN ε κ := by
  intro κ δ ε₁
  have hκ_gt : 1 < κ := (one_lt_div hσMin).mpr hσMax
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt
  have h1κ_pos : 0 < 1 + κ ^ 2 := by positivity
  have hlog1κ_pos : 0 < Real.log (1 + κ ^ 2) := Real.log_pos (by nlinarith)
  have hδ_eq : δ = (1 + κ ^ 2)⁻¹ := by
    dsimp [δ, κ]
    field_simp [hσMin.ne']
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    rw [hδ_eq, one_div]
    exact ⟨inv_pos.mpr h1κ_pos, inv_strictAnti₀ (by norm_num) (by nlinarith)⟩
  have h2δ1 : 2 / δ - 1 = 2 * κ ^ 2 + 1 := by
    rw [hδ_eq, div_inv_eq_mul]; ring
  have h2δ2 : 2 * (1 / δ - 1) = 2 * κ ^ 2 := by
    rw [hδ_eq, one_div, inv_inv]; ring
  have h1δ_inv : 1 / (1 - δ) = 1 + κ ^ (-2 : ℤ) := by
    rw [hδ_eq, zpow_neg]
    field_simp [h1κ_pos.ne', hκ_pos.ne']
    ring
  have hden_eq :
      (Real.sqrt (2 - δ) + Real.sqrt δ) / (Real.sqrt (2 - δ) - Real.sqrt δ) =
        (Real.sqrt (2 * κ ^ 2 + 1) + 1) / (Real.sqrt (2 * κ ^ 2 + 1) - 1) := by
    have hs1 : Real.sqrt (2 - δ) = Real.sqrt (2 * κ ^ 2 + 1) / Real.sqrt (1 + κ ^ 2) := by
      rw [← Real.sqrt_div (by positivity), hδ_eq]
      congr 1
      field_simp [h1κ_pos.ne']
      ring
    have hs2 : Real.sqrt δ = 1 / Real.sqrt (1 + κ ^ 2) := by
      rw [hδ_eq, Real.sqrt_inv, one_div]
    have hsqrt_ne : Real.sqrt (1 + κ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1κ_pos).ne'
    rw [hs1, hs2]
    field_simp [hsqrt_ne]
  have hden_gt : 1 < (Real.sqrt (2 * κ ^ 2 + 1) + 1) / (Real.sqrt (2 * κ ^ 2 + 1) - 1) := by
    rw [← hden_eq]
    exact bernsteinRateK_gt_one hδ_mem
  have hlog_den_pos :
      0 < Real.log ((Real.sqrt (2 * κ ^ 2 + 1) + 1) / (Real.sqrt (2 * κ ^ 2 + 1) - 1)) :=
    Real.log_pos hden_gt
  have hsqrt_gt : 1 < Real.sqrt (2 * κ ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * κ ^ 2 + 1) :=
          Real.sqrt_lt_sqrt zero_le_one (by have := sq_pos_of_pos hκ_pos; linarith)
  have hlog2κ_pos : 0 < Real.log (2 * κ ^ 2) := Real.log_pos (by nlinarith)
  have hlogκ2_pos : 0 < Real.log (1 + κ ^ (-2 : ℤ)) := by
    rw [zpow_neg]
    have hinv : 0 < (κ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hκ_pos)
    calc (0 : ℝ) = Real.log 1 := Real.log_one.symm
      _ < Real.log (1 + (κ ^ 2)⁻¹) := Real.log_lt_log zero_lt_one (by linarith)
  have hnum_le :
      (20 / ε₁) * (Real.sqrt (2 / δ - 1) - 1) *
        (Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ))) ≤
      (20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
        (Real.log (1 + κ ^ 2) * Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ))) := by
    rw [h2δ1, h2δ2, h1δ_inv]
    have h20 : 20 / ε₁ = (20 / ε) * (Real.log (1 + κ ^ 2) / 2) := by
      dsimp [ε₁]
      field_simp [hε.ne', hlog1κ_pos.ne']
    rw [h20]
    have hfactor : Real.log (1 + κ ^ 2) / 2 ≤ Real.log (1 + κ ^ 2) := by linarith
    have hrest_nonneg : 0 ≤ (20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
        (Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ))) := by
      have : 0 < Real.sqrt (2 * κ ^ 2 + 1) - 1 := sub_pos.mpr hsqrt_gt
      positivity
    calc (20 / ε) * (Real.log (1 + κ ^ 2) / 2) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
          (Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ)))
        = (Real.log (1 + κ ^ 2) / 2) * ((20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
            (Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ)))) := by ring
      _ ≤ Real.log (1 + κ ^ 2) * ((20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
            (Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ)))) :=
          mul_le_mul_of_nonneg_right hfactor hrest_nonneg
      _ = (20 / ε) * (Real.sqrt (2 * κ ^ 2 + 1) - 1) *
            (Real.log (1 + κ ^ 2) * Real.log (2 * κ ^ 2) / Real.log (1 + κ ^ (-2 : ℤ))) := by ring
  have hnum_pos :
      0 < (20 / ε₁) * (Real.sqrt (2 / δ - 1) - 1) *
        (Real.log (2 * (1 / δ - 1)) / Real.log (1 / (1 - δ))) := by
    rw [h2δ1, h2δ2, h1δ_inv]
    have hε₁_pos : 0 < ε₁ := div_pos (mul_pos two_pos hε) hlog1κ_pos
    have : 0 < Real.sqrt (2 * κ ^ 2 + 1) - 1 := sub_pos.mpr hsqrt_gt
    positivity
  rw [degreeComplexityN_def, hden_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hnum_pos hnum_le) hlog_den_pos.le

/-- **Theorem 2** (Section 3.2): given `0 < ε < (1 / 2) log (1 + (σ_max / σ_min)²)`,
`ζ ∈ (0, 1)`, and a non-singular matrix `C ∈ ℝ^{d × d}` whose singular values lie in
`[σ_min, σ_max]` (`0 < σ_min < σ_max`), if `m ≥ ℳ(ε, σ_max / σ_min, ζ)` and
`n ≥ 𝒩(ε, σ_max / σ_min)`, then Algorithm 2 outputs `Γ` satisfying
`Pr[|log |det C| - Γ| ≤ ε d] ≥ 1 - ζ`. -/
theorem thm_main2 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {C : Matrix (Fin d) (Fin d) ℝ} {σMin σMax : ℝ}
    (hσMin : 0 < σMin) (hσMax : σMin < σMax)
    (heig : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self C).eigenvalues i ∈ Set.Icc (σMin ^ 2) (σMax ^ 2))
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hε_lt : ε < (1 / 2) * Real.log (1 + (σMax / σMin) ^ 2))
    (hm : sampleComplexityM ε (σMax / σMin) ζ ≤ (m : ℝ))
    (hn : degreeComplexityN ε (σMax / σMin) ≤ (n : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ ≤ P.real {ω | |Real.log (abs C.det) -
      alg2Estimate C σMin σMax m n (fun q i ↦ Z q i ω)| ≤ ε * (d : ℝ)} := by
  let B : Matrix (Fin d) (Fin d) ℝ := (σMin ^ 2 + σMax ^ 2)⁻¹ • (Cᵀ * C)
  let δ : ℝ := σMin ^ 2 / (σMin ^ 2 + σMax ^ 2)
  let κ : ℝ := σMax / σMin
  let ε₁ : ℝ := 2 * ε / Real.log (1 + κ ^ 2)
  obtain ⟨hB, hδ, heigB⟩ := posDef_normalized_transpose_mul_self hσMin hσMax heig
  have hκ_gt : 1 < κ := (one_lt_div hσMin).mpr hσMax
  have hlog1κ_pos : 0 < Real.log (1 + κ ^ 2) := Real.log_pos (by nlinarith)
  have hε₁_mem : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (mul_pos two_pos hε) hlog1κ_pos, ?_⟩
    rw [div_lt_one hlog1κ_pos]
    linarith
  have hm₁ : 54 * ε₁ ^ (-2 : ℤ) * Real.log (2 / ζ) ≤ (m : ℝ) := by
    have hlogζ_pos : 0 < Real.log (2 / ζ) :=
      Real.log_pos ((one_lt_div hζ.1).mpr (by linarith [hζ.2]))
    have h54 : 54 * ε₁ ^ (-2 : ℤ) * Real.log (2 / ζ) =
        (54 / 4) / ε ^ 2 * (Real.log (1 + κ ^ 2)) ^ 2 * Real.log (2 / ζ) := by
      dsimp [ε₁]
      rw [zpow_neg]
      field_simp [hε.ne', hlog1κ_pos.ne']
      ring
    rw [h54]
    refine le_trans ?_ hm
    rw [sampleComplexityM_def]
    have hcoeff : (54 / 4 : ℝ) / ε ^ 2 ≤ 14 / ε ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) hlogζ_pos.le
  have hn₁ := (degreeComplexityN_ge_main1 hσMin hσMax hε hε_lt).trans hn
  have hmain1 := thm_main1 hB hδ (heigB hB) hε₁_mem hζ hm₁ hn₁ hindep hZ
  have hS : 0 < σMin ^ 2 + σMax ^ 2 := by positivity
  have hC_det_ne : C.det ≠ 0 := by
    intro h0
    have hB0 : B.det = 0 := by
      simp [B, h0]
    linarith [hB.det_pos]
  have hB_det : B.det = (σMin ^ 2 + σMax ^ 2)⁻¹ ^ d * C.det ^ 2 := by
    simp [B, Fintype.card_fin, sq]
  have hlog_rel : 2 * Real.log |C.det| =
      Real.log B.det + (d : ℝ) * Real.log (σMin ^ 2 + σMax ^ 2) := by
    have habs_pos : 0 < |C.det| := abs_pos.mpr hC_det_ne
    rw [hB_det, Real.log_mul (pow_ne_zero d (inv_ne_zero hS.ne')) (pow_ne_zero 2 hC_det_ne),
      Real.log_pow, Real.log_inv, Real.log_pow, ← Real.log_abs C.det]
    push_cast
    ring
  have hlogB_bound : |Real.log B.det| ≤ (d : ℝ) * Real.log (1 + κ ^ 2) := by
    have hdet_eq : B.det = ∏ i : Fin d, hB.1.eigenvalues i := hB.1.det_eq_prod_eigenvalues
    have hlog_det : Real.log B.det = ∑ i : Fin d, Real.log (hB.1.eigenvalues i) := by
      rw [hdet_eq, Real.log_prod fun i _ ↦ (hB.eigenvalues_pos i).ne']
    have hδ_eq : δ = (1 + κ ^ 2)⁻¹ := by
      dsimp [δ, κ]
      field_simp [hσMin.ne']
    have hterm : ∀ i : Fin d, |Real.log (hB.1.eigenvalues i)| ≤ Real.log (1 + κ ^ 2) := by
      intro i
      have h1 : (1 + κ ^ 2)⁻¹ ≤ hB.1.eigenvalues i := hδ_eq ▸ (heigB hB i).1
      have h2 : hB.1.eigenvalues i ≤ 1 := by
        have := (heigB hB i).2
        linarith [hδ.1]
      rw [abs_of_nonpos (Real.log_nonpos (hB.eigenvalues_pos i).le h2)]
      calc -Real.log (hB.1.eigenvalues i)
          ≤ -Real.log ((1 + κ ^ 2)⁻¹) :=
            neg_le_neg (Real.log_le_log (inv_pos.mpr (by positivity)) h1)
        _ = Real.log (1 + κ ^ 2) := by rw [Real.log_inv, neg_neg]
    calc |Real.log B.det|
        ≤ ∑ i : Fin d, |Real.log (hB.1.eigenvalues i)| := by
          rw [hlog_det]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, Real.log (1 + κ ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d : ℝ) * Real.log (1 + κ ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine hmain1.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [alg2Estimate_def]
  dsimp only
  have hdiff : Real.log |C.det| -
      (alg1Estimate B δ m n (fun q i ↦ Z q i ω) +
        (d : ℝ) * Real.log (σMin ^ 2 + σMax ^ 2)) / 2 =
      (1 / 2) * (Real.log B.det - alg1Estimate B δ m n (fun q i ↦ Z q i ω)) := by
    linarith [hlog_rel]
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |Real.log B.det - alg1Estimate B δ m n (fun q i ↦ Z q i ω)|
      ≤ (1 / 2) * (ε₁ * |Real.log B.det|) :=
        mul_le_mul_of_nonneg_left hω (by norm_num)
    _ ≤ (1 / 2) * (ε₁ * ((d : ℝ) * Real.log (1 + κ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogB_bound hε₁_mem.1.le) (by norm_num)
    _ = ε * (d : ℝ) := by
        dsimp [ε₁]
        field_simp [hlog1κ_pos.ne']

/-! ### 3. Multiplicative Corollaries 3 & 4 (Section 3.2) -/

/-- **Corollary 3** (Section 3.2 & Appendix A): when all singular values of `C` lie in
`[σ_min, σ_max]` with `0 < σ_min < σ_max < 1`, Algorithm 2 with `ε₀ = ε log (1 / σ_max)` achieves
a multiplicative `ε`-approximation `Pr[|log |det C| - Γ| ≤ ε |log |det C||] ≥ 1 - ζ`. -/
theorem cor1 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {C : Matrix (Fin d) (Fin d) ℝ} {σMin σMax : ℝ}
    (hσMin : 0 < σMin) (hσMax : σMin < σMax) (hσMax_lt : σMax < 1)
    (heig : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self C).eigenvalues i ∈ Set.Icc (σMin ^ 2) (σMax ^ 2))
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hε_lt : ε * Real.log (1 / σMax) < (1 / 2) * Real.log (1 + (σMax / σMin) ^ 2))
    (hm : sampleComplexityM (ε * Real.log (1 / σMax)) (σMax / σMin) ζ ≤ (m : ℝ))
    (hn : degreeComplexityN (ε * Real.log (1 / σMax)) (σMax / σMin) ≤ (n : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ ≤ P.real {ω | |Real.log (abs C.det) -
      alg2Estimate C σMin σMax m n (fun q i ↦ Z q i ω)| ≤ ε * |Real.log (abs C.det)|} := by
  have hlogσ_pos : 0 < Real.log (1 / σMax) :=
    Real.log_pos ((one_lt_div (hσMin.trans hσMax)).mpr hσMax_lt)
  have hmain2 := thm_main2 hσMin hσMax heig (mul_pos hε hlogσ_pos) hζ hε_lt hm hn hindep hZ
  let hCTC := Matrix.isHermitian_conjTranspose_mul_self C
  have hCTC_pd : (Cᵀ * C).PosDef := transpose_mul_self_posDef hσMin fun i ↦ (heig i).1
  have hC_det_ne : C.det ≠ 0 := by
    intro h0
    have : (Cᵀ * C).det = 0 := by simp [h0]
    linarith [hCTC_pd.det_pos]
  have hdet_eq : (Cᵀ * C).det = ∏ i : Fin d, hCTC.eigenvalues i := by
    simpa using hCTC.det_eq_prod_eigenvalues
  have hlog_CTC : Real.log (Cᵀ * C).det = 2 * Real.log |C.det| := by
    have habs_pos : 0 < |C.det| := abs_pos.mpr hC_det_ne
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.log_pow, ← Real.log_abs]
    push_cast; ring
  have hlog_sum : Real.log (Cᵀ * C).det = ∑ i : Fin d, Real.log (hCTC.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ ↦ ne_of_gt (by simpa using hCTC_pd.eigenvalues_pos i)]
  have hbound : (d : ℝ) * Real.log (1 / σMax) ≤ |Real.log (abs C.det)| := by
    have hterm : ∀ i : Fin d, 2 * Real.log (1 / σMax) ≤ -Real.log (hCTC.eigenvalues i) := by
      intro i
      rw [one_div, Real.log_inv, mul_neg, ← Nat.cast_ofNat (n := 2), ← Real.log_pow]
      exact neg_le_neg (Real.log_le_log (hCTC_pd.eigenvalues_pos i) (heig i).2)
    have hsum : 2 * ((d : ℝ) * Real.log (1 / σMax)) ≤ -(2 * Real.log (abs C.det)) := by
      rw [← hlog_CTC, hlog_sum, ← Finset.sum_neg_distrib]
      calc 2 * ((d : ℝ) * Real.log (1 / σMax))
          = ∑ _ : Fin d, 2 * Real.log (1 / σMax) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ∑ i : Fin d, -Real.log (hCTC.eigenvalues i) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
    linarith [neg_le_abs (Real.log (abs C.det))]
  refine hmain2.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc |Real.log (abs C.det) - alg2Estimate C σMin σMax m n (fun q i ↦ Z q i ω)|
      ≤ ε * Real.log (1 / σMax) * (d : ℝ) := hω
    _ = ε * ((d : ℝ) * Real.log (1 / σMax)) := by ring
    _ ≤ ε * |Real.log (abs C.det)| := mul_le_mul_of_nonneg_left hbound hε.le

/-- **Corollary 4** (Section 3.2 & Appendix B): when all singular values of `C` lie in
`[σ_min, σ_max]` with `1 < σ_min < σ_max`, Algorithm 2 with `ε₀ = ε log σ_min` achieves a
multiplicative `ε`-approximation `Pr[|log |det C| - Γ| ≤ ε |log |det C||] ≥ 1 - ζ`. -/
theorem cor2 {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {C : Matrix (Fin d) (Fin d) ℝ} {σMin σMax : ℝ}
    (hσMin : 1 < σMin) (hσMax : σMin < σMax)
    (heig : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self C).eigenvalues i ∈ Set.Icc (σMin ^ 2) (σMax ^ 2))
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hε_lt : ε * Real.log σMin < (1 / 2) * Real.log (1 + (σMax / σMin) ^ 2))
    (hm : sampleComplexityM (ε * Real.log σMin) (σMax / σMin) ζ ≤ (m : ℝ))
    (hn : degreeComplexityN (ε * Real.log σMin) (σMax / σMin) ≤ (n : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    1 - ζ ≤ P.real {ω | |Real.log (abs C.det) -
      alg2Estimate C σMin σMax m n (fun q i ↦ Z q i ω)| ≤ ε * |Real.log (abs C.det)|} := by
  have hσMin_pos : 0 < σMin := zero_lt_one.trans hσMin
  have hlogσ_pos : 0 < Real.log σMin := Real.log_pos hσMin
  have hmain2 := thm_main2 hσMin_pos hσMax heig (mul_pos hε hlogσ_pos) hζ hε_lt hm hn hindep hZ
  let hCTC := Matrix.isHermitian_conjTranspose_mul_self C
  have hCTC_pd : (Cᵀ * C).PosDef := transpose_mul_self_posDef hσMin_pos fun i ↦ (heig i).1
  have hC_det_ne : C.det ≠ 0 := by
    intro h0
    have : (Cᵀ * C).det = 0 := by simp [h0]
    linarith [hCTC_pd.det_pos]
  have hdet_eq : (Cᵀ * C).det = ∏ i : Fin d, hCTC.eigenvalues i := by
    simpa using hCTC.det_eq_prod_eigenvalues
  have hlog_CTC : Real.log (Cᵀ * C).det = 2 * Real.log |C.det| := by
    have habs_pos : 0 < |C.det| := abs_pos.mpr hC_det_ne
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.log_pow, ← Real.log_abs]
    push_cast; ring
  have hlog_sum : Real.log (Cᵀ * C).det = ∑ i : Fin d, Real.log (hCTC.eigenvalues i) := by
    rw [hdet_eq, Real.log_prod fun i _ ↦ ne_of_gt (by simpa using hCTC_pd.eigenvalues_pos i)]
  have hbound : (d : ℝ) * Real.log σMin ≤ |Real.log (abs C.det)| := by
    have hterm : ∀ i : Fin d, 2 * Real.log σMin ≤ Real.log (hCTC.eigenvalues i) := by
      intro i
      rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow]
      exact Real.log_le_log (sq_pos_of_pos hσMin_pos) (heig i).1
    have hsum : 2 * ((d : ℝ) * Real.log σMin) ≤ 2 * Real.log (abs C.det) := by
      rw [← hlog_CTC, hlog_sum]
      calc 2 * ((d : ℝ) * Real.log σMin)
          = ∑ _ : Fin d, 2 * Real.log σMin := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ∑ i : Fin d, Real.log (hCTC.eigenvalues i) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
    linarith [le_abs_self (Real.log (abs C.det))]
  refine hmain2.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc |Real.log (abs C.det) - alg2Estimate C σMin σMax m n (fun q i ↦ Z q i ω)|
      ≤ ε * Real.log σMin * (d : ℝ) := hω
    _ = ε * ((d : ℝ) * Real.log σMin) := by ring
    _ ≤ ε * |Real.log (abs C.det)| := mul_le_mul_of_nonneg_left hbound hε.le

/-! ### 4. Application to Counting Spanning Trees (Corollary 5, Section 3.3) -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma eigenvalues_groundedLapMatrix_transpose_mul_self_mem_Icc {d Δ_max : ℕ}
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj]
    (hdeg : ∀ u : Fin d, G'.degree u ≤ Δ_max - 1) (hΔ : 2 ≤ Δ_max) (i : Fin d) :
    let L := SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues i ∈
      Set.Icc (1 : ℝ) ((2 * (Δ_max : ℝ) - 1) ^ 2) := by
  intro L
  have hL : L.PosDef := groundedLapMatrix_one_posDef G'
  let hLh : L.IsHermitian := hL.1
  have hsymm : Lᵀ = L :=
    (SimpleGraph.isSymm_groundedLapMatrix G' (fun _ _ ↦ rfl) (fun _ ↦ (1 : ℝ))).eq
  let hLTL := Matrix.isHermitian_conjTranspose_mul_self L
  let v := hLTL.eigenvectorBasis i
  let x : Fin d → ℝ := ⇑v
  have heig_eq : hLTL.eigenvalues i = dotProduct x ((Lᵀ * L) *ᵥ x) := by
    simpa [x, v, hLTL] using hLTL.eigenvalues_eq i
  have hx_norm : dotProduct x x = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [hLTL.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [x, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  let U := hLh.eigenvectorUnitary
  let y : Fin d → ℝ := star U.1 *ᵥ x
  have hy_norm : ∑ k : Fin d, y k ^ 2 = 1 := by
    have h1 : dotProduct y y = dotProduct x x := by
      dsimp [y]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec]
      have hUU : U.1 * star U.1 = 1 := Unitary.coe_mul_star_self U
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hUU
      rw [hUU, Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1.trans hx_norm
  have hquad_sq : dotProduct x ((Lᵀ * L) *ᵥ x) = ∑ k : Fin d, hLh.eigenvalues k ^ 2 * y k ^ 2 := by
    have hspec : L = U.1 * Matrix.diagonal hLh.eigenvalues * star U.1 := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hLh.spectral_theorem
    have hUU : star U.1 * U.1 = 1 := Unitary.coe_star_mul_self U
    have hLTL_spec : Lᵀ * L = U.1 * Matrix.diagonal (fun k ↦ hLh.eigenvalues k ^ 2) * star U.1 := by
      calc Lᵀ * L = L * L := by rw [hsymm]
        _ = U.1 * Matrix.diagonal hLh.eigenvalues * (star U.1 * U.1) *
              Matrix.diagonal hLh.eigenvalues * star U.1 := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = U.1 * (Matrix.diagonal hLh.eigenvalues * Matrix.diagonal hLh.eigenvalues) *
              star U.1 := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = U.1 * Matrix.diagonal (fun k ↦ hLh.eigenvalues k ^ 2) * star U.1 := by
            congr 2
            ext a b
            by_cases hab : a = b <;> simp [hab, sq]
    rw [hLTL_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec]
    change dotProduct y (Matrix.diagonal (fun k ↦ hLh.eigenvalues k ^ 2) *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heig_eq, hquad_sq]
  have heigL := fun k ↦ eigenvalues_groundedLapMatrix_one_mem_Icc G' hdeg (by omega) k
  have hΔ_ge : (1 : ℝ) ≤ 2 * (Δ_max : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast hΔ
    linarith
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = ∑ k : Fin d, 1 * y k ^ 2 := by rw [← Finset.mul_sum, hy_norm, mul_one]
      _ ≤ ∑ k : Fin d, hLh.eigenvalues k ^ 2 * y k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (by nlinarith [(heigL k).1]) (sq_nonneg _)
  · calc ∑ k : Fin d, hLh.eigenvalues k ^ 2 * y k ^ 2
        ≤ ∑ k : Fin d, (2 * (Δ_max : ℝ) - 1) ^ 2 * y k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (by nlinarith [(heigL k).1, (heigL k).2]) (sq_nonneg _)
      _ = (2 * (Δ_max : ℝ) - 1) ^ 2 := by rw [← Finset.mul_sum, hy_norm, mul_one]

private lemma edgeFinsetClassical_card_eq_of_avg_deg {d : ℕ}
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj] {Δ_avg : ℝ}
    (havg : (d : ℝ) * Δ_avg = ∑ u : Fin d, (1 + (G'.degree u : ℝ))) :
    (G'.edgeFinsetClassical.card : ℝ) = (d : ℝ) * (Δ_avg - 1) / 2 := by
  have hhand : ∑ u : Fin d, G'.degree u = 2 * G'.edgeFinsetClassical.card := by
    rw [SimpleGraph.edgeFinsetClassical_eq_edgeFinset, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hsum : ∑ u : Fin d, (1 + (G'.degree u : ℝ)) =
      (d : ℝ) + 2 * (G'.edgeFinsetClassical.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Nat.cast_sum, hhand, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- **Corollary 5 (acyclic base case)** (Section 3.3 & Appendix C): for a simple graph
`G = SimpleGraph.coneGraph G'` whose base graph `G'` on `Fin d` is acyclic (`G'.IsAcyclic`) with
maximum degree `≤ Δ_max - 1` (`2 ≤ Δ_max`) and average degree `Δ_avg > 1` in `G`, running
Algorithm 2 on the grounded Laplacian `L_*` with the paper's exact parameters
`ε₀ = ε (Δ_avg - 1) / 4` and `κ = 2 Δ_max - 1` estimates `log τ(G)` within relative error `ε`
with probability at least `1 - ζ`. -/
theorem cor_tree_of_isAcyclic {d m n Δ_max : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj] (hacyc : G'.IsAcyclic)
    (hΔ : 2 ≤ Δ_max) (hdeg : ∀ u : Fin d, G'.degree u ≤ Δ_max - 1)
    {Δ_avg ε ζ : ℝ} (hΔ_avg : 1 < Δ_avg)
    (havg : (d : ℝ) * Δ_avg = ∑ u : Fin d, (1 + (G'.degree u : ℝ)))
    (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hε_cond : ε * (Δ_avg - 1) / 4 < (1 / 2) * Real.log (1 + (2 * (Δ_max : ℝ) - 1) ^ 2))
    (hm : sampleComplexityM (ε * (Δ_avg - 1) / 4) (2 * (Δ_max : ℝ) - 1) ζ ≤ (m : ℝ))
    (hn : degreeComplexityN (ε * (Δ_avg - 1) / 4) (2 * (Δ_max : ℝ) - 1) ≤ (n : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    let L := SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    let τ : ℕ := Fintype.card (SimpleGraph.coneGraph G').SpanningTree
    1 - ζ ≤ P.real {ω | |Real.log (τ : ℝ) -
      alg2Estimate L 1 (2 * (Δ_max : ℝ) - 1) m n (fun q i ↦ Z q i ω)| ≤
        ε * Real.log (τ : ℝ)} := by
  intro L τ
  have hσMax_gt : (1 : ℝ) < 2 * (Δ_max : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast hΔ
    linarith
  have heig : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues i ∈
        Set.Icc (1 : ℝ) ((2 * (Δ_max : ℝ) - 1) ^ 2) :=
    eigenvalues_groundedLapMatrix_transpose_mul_self_mem_Icc G' hdeg hΔ
  have heig' : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues i ∈
        Set.Icc ((1 : ℝ) ^ 2) ((2 * (Δ_max : ℝ) - 1) ^ 2) := by
    simpa [one_pow] using heig
  have hκ_eq : (2 * (Δ_max : ℝ) - 1) / 1 = 2 * (Δ_max : ℝ) - 1 := div_one _
  have hε0_pos : 0 < ε * (Δ_avg - 1) / 4 := by
    have : 0 < Δ_avg - 1 := sub_pos.mpr hΔ_avg
    positivity
  have hmain2 := thm_main2 zero_lt_one hσMax_gt heig' hε0_pos hζ
    (by rwa [hκ_eq]) (by rwa [hκ_eq]) (by rwa [hκ_eq]) hindep hZ
  have hτ_ge_nat : 2 ^ G'.edgeFinsetClassical.card ≤ τ :=
    two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic hacyc
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by
    have h1 : 1 ≤ 2 ^ G'.edgeFinsetClassical.card := Nat.one_le_two_pow
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1.trans hτ_ge_nat)
  have hτ_ge_real : (2 : ℝ) ^ G'.edgeFinsetClassical.card ≤ (τ : ℝ) := by
    exact_mod_cast hτ_ge_nat
  have hlogτ_nonneg : 0 ≤ Real.log (τ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (τ : ℝ) := by
      have : 1 ≤ τ := le_trans Nat.one_le_two_pow hτ_ge_nat
      exact_mod_cast this
    exact Real.log_nonneg h1
  have hlogτ_ge : (d : ℝ) * (Δ_avg - 1) / 4 ≤ Real.log (τ : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [CharP.cast_eq_zero, zero_mul, zero_div]
      exact hlogτ_nonneg
    · have h1 : (G'.edgeFinsetClassical.card : ℝ) * Real.log 2 ≤ Real.log (τ : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hτ_ge_real
      have h2 := edgeFinsetClassical_card_eq_of_avg_deg G' havg
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have : 0 < Δ_avg - 1 := sub_pos.mpr hΔ_avg
      have h3 : 0 < (d : ℝ) * (Δ_avg - 1) / 2 := by positivity
      nlinarith [half_lt_log_two]
  have hdet_eq : Real.log |L.det| = Real.log (τ : ℝ) := by
    have hL_det : L.det = (τ : ℝ) := det_groundedLapMatrix_one_eq_card_spanningTree G'
    rw [hL_det, abs_of_pos hτ_pos]
  refine hmain2.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← hdet_eq]
  calc |Real.log |L.det| - alg2Estimate L 1 (2 * (Δ_max : ℝ) - 1) m n (fun q i ↦ Z q i ω)|
      ≤ ε * (Δ_avg - 1) / 4 * (d : ℝ) := hω
    _ = ε * ((d : ℝ) * (Δ_avg - 1) / 4) := by ring
    _ ≤ ε * Real.log (τ : ℝ) := mul_le_mul_of_nonneg_left hlogτ_ge hε.le
    _ = ε * Real.log |L.det| := by rw [hdet_eq]

/-- **Corollary 5 (general graph repair)** (Section 3.3 & Appendix C): for an arbitrary
simple graph `G = SimpleGraph.coneGraph G'` on `Fin d` with maximum degree `≤ Δ_max - 1`
(`2 ≤ Δ_max`) and average degree `Δ_avg > 1` in `G`, running Algorithm 2 on `L_*` with
`ε₀ = ε (Δ_avg - 1) / (4 (Δ_max - 1))` unconditionally estimates `log τ(G)` within relative error
`ε` with probability at least `1 - ζ`. -/
theorem cor_tree {d m n Δ_max : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (G' : SimpleGraph (Fin d)) [DecidableRel G'.Adj]
    (hΔ : 2 ≤ Δ_max) (hdeg : ∀ u : Fin d, G'.degree u ≤ Δ_max - 1)
    {Δ_avg ε ζ : ℝ} (hΔ_avg : 1 < Δ_avg)
    (havg : (d : ℝ) * Δ_avg = ∑ u : Fin d, (1 + (G'.degree u : ℝ)))
    (hε : 0 < ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) 1)
    (hε_cond : ε * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)) <
      (1 / 2) * Real.log (1 + (2 * (Δ_max : ℝ) - 1) ^ 2))
    (hm : sampleComplexityM (ε * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)))
      (2 * (Δ_max : ℝ) - 1) ζ ≤ (m : ℝ))
    (hn : degreeComplexityN (ε * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)))
      (2 * (Δ_max : ℝ) - 1) ≤ (n : ℝ))
    {Z : Fin m → Fin d → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q i, ProbabilityTheory.HasLaw (Z q i) TauCeti.Probability.rademacherMeasure P) :
    let L := SimpleGraph.groundedLapMatrix G' (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    let τ : ℕ := Fintype.card (SimpleGraph.coneGraph G').SpanningTree
    1 - ζ ≤ P.real {ω | |Real.log (τ : ℝ) -
      alg2Estimate L 1 (2 * (Δ_max : ℝ) - 1) m n (fun q i ↦ Z q i ω)| ≤
        ε * Real.log (τ : ℝ)} := by
  intro L τ
  have hσMax_gt : (1 : ℝ) < 2 * (Δ_max : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast hΔ
    linarith
  have hΔ'_pos : (0 : ℝ) < (Δ_max : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast hΔ
    linarith
  have heig' : ∀ i : Fin d,
      (Matrix.isHermitian_conjTranspose_mul_self L).eigenvalues i ∈
        Set.Icc ((1 : ℝ) ^ 2) ((2 * (Δ_max : ℝ) - 1) ^ 2) := by
    simpa [one_pow] using eigenvalues_groundedLapMatrix_transpose_mul_self_mem_Icc G' hdeg hΔ
  have hκ_eq : (2 * (Δ_max : ℝ) - 1) / 1 = 2 * (Δ_max : ℝ) - 1 := div_one _
  have hε0_pos : 0 < ε * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)) := by
    have : 0 < Δ_avg - 1 := sub_pos.mpr hΔ_avg
    positivity
  have hmain2 := thm_main2 zero_lt_one hσMax_gt heig' hε0_pos hζ
    (by rwa [hκ_eq]) (by rwa [hκ_eq]) (by rwa [hκ_eq]) hindep hZ
  obtain ⟨⟨F, hFG, hFacyc, hedge_bound⟩, _⟩ :=
    two_pow_edgeFinset_card_div_le_card_spanningTree_coneGraph G' hdeg (by omega)
  have hmono_tree : Fintype.card (SimpleGraph.coneGraph F).SpanningTree ≤ τ := by
    let ι : (SimpleGraph.coneGraph F).SpanningTree → (SimpleGraph.coneGraph G').SpanningTree :=
      fun T ↦ ⟨T.toSimpleGraph, T.le.trans (SimpleGraph.coneGraph_mono hFG), T.isTree⟩
    exact Fintype.card_le_of_injective ι fun T₁ T₂ h ↦
      SimpleGraph.SpanningTree.ext
        (congrArg (fun T : (SimpleGraph.coneGraph G').SpanningTree ↦ T.toSimpleGraph) h)
  have hτ_ge_nat : 2 ^ F.edgeFinsetClassical.card ≤ τ :=
    (two_pow_edgeFinset_card_le_card_spanningTree_coneGraph_of_isAcyclic hFacyc).trans hmono_tree
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by
    have h1 : 1 ≤ 2 ^ F.edgeFinsetClassical.card := Nat.one_le_two_pow
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1.trans hτ_ge_nat)
  have hτ_ge_real : (2 : ℝ) ^ F.edgeFinsetClassical.card ≤ (τ : ℝ) := by
    exact_mod_cast hτ_ge_nat
  have hlogτ_nonneg : 0 ≤ Real.log (τ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (τ : ℝ) := by
      have : 1 ≤ τ := le_trans Nat.one_le_two_pow hτ_ge_nat
      exact_mod_cast this
    exact Real.log_nonneg h1
  have hlogτ_ge : (d : ℝ) * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)) ≤ Real.log (τ : ℝ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [CharP.cast_eq_zero, zero_mul, zero_div]
      exact hlogτ_nonneg
    · have h1 : (F.edgeFinsetClassical.card : ℝ) * Real.log 2 ≤ Real.log (τ : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hτ_ge_real
      have h2 : (G'.edgeFinsetClassical.card : ℝ) ≤
          ((Δ_max : ℝ) - 1) * (F.edgeFinsetClassical.card : ℝ) := by
        have hcast : ((G'.edgeFinsetClassical.card : ℕ) : ℝ) ≤
            (((Δ_max - 1) * F.edgeFinsetClassical.card : ℕ) : ℝ) := Nat.cast_le.mpr hedge_bound
        rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
      have h3 : (d : ℝ) * (Δ_avg - 1) / (2 * ((Δ_max : ℝ) - 1)) ≤
          (F.edgeFinsetClassical.card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h4 := edgeFinsetClassical_card_eq_of_avg_deg G' havg
        linarith
      have h6 : (d : ℝ) * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)) ≤
          (F.edgeFinsetClassical.card : ℝ) * Real.log 2 := by
        calc (d : ℝ) * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1))
            = ((d : ℝ) * (Δ_avg - 1) / (2 * ((Δ_max : ℝ) - 1))) * (1 / 2) := by
                field_simp [hΔ'_pos.ne']; ring
          _ ≤ (F.edgeFinsetClassical.card : ℝ) * Real.log 2 :=
              mul_le_mul h3 half_lt_log_two.le (by norm_num) (Nat.cast_nonneg _)
      exact h6.trans h1
  have hdet_eq : Real.log |L.det| = Real.log (τ : ℝ) := by
    have hL_det : L.det = (τ : ℝ) := det_groundedLapMatrix_one_eq_card_spanningTree G'
    rw [hL_det, abs_of_pos hτ_pos]
  refine hmain2.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← hdet_eq]
  calc |Real.log |L.det| - alg2Estimate L 1 (2 * (Δ_max : ℝ) - 1) m n (fun q i ↦ Z q i ω)|
      ≤ ε * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1)) * (d : ℝ) := hω
    _ = ε * ((d : ℝ) * (Δ_avg - 1) / (4 * ((Δ_max : ℝ) - 1))) := by ring
    _ ≤ ε * Real.log (τ : ℝ) := mul_le_mul_of_nonneg_left hlogτ_ge hε.le
    _ = ε * Real.log |L.det| := by rw [hdet_eq]

end Papers.arxiv_1503_06394

end
