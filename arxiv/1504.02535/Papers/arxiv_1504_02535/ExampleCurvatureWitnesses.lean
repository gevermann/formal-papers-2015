module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Indranil Roy, Haradhan
   Kundu, "On super generalized recurrent manifolds", arXiv:1504.02535 (v1),
   https://arxiv.org/abs/1504.02535. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1504_02535.ExampleProperties

/-!
# Example 1 Curvature `T-SGK_4` Witnesses and Formalization Notes #5/#6 (`arXiv:1504.02535v1`)

Formalization of the `C-`, `W-`, `K-`, and `P-SGK_4` properties of Example 1
(`example1Domain`, `example1Metric`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the counterexamples for Formalization Notes #5 (`main.tex:253`) and
#6 (`main.tex:470`):

- `example1_conformal_concircular_conharmonic_SGK`: `C-SGK_4`, `W-SGK_4`, and `K-SGK_4` via
  Theorem 3.7(i)–(iii).
- `example1_not_isConformalSGK_same_forms`, `example1_not_isConharmonicSGK_same_forms`, and
  `example1_conformal_conharmonic_different_forms`: no `SGK_4` tuple simultaneously witnesses
  `C-SGK_4` or `K-SGK_4`.
- `example1_isConcircularSGK_same_forms_iff`, `example1_concircular_same_forms_witness`
  (Formalization Note #6 witness at `example1ThetaW`), and
  `example1_not_isConcircularSGK_same_forms_zero`.
- `example1_isProjectiveSGK_unique_associated_forms` and
  `example1_projective_tensorSGKLocus_eq_univ` (Formalization Note #5 witness: globally proper
  `P-SGK_4` with a unique `4`-tuple of associated `1`-forms).
-/

public section

namespace Papers.arxiv_1504_02535

open Manifold TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

section Example1CurvatureWitnesses

local notation "eD" => example1Domain
local notation "gEx" => example1Metric
local notation "cv" => coordVec example1Domain

private theorem ex_hdim4 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
  rw [finrank_euclideanSpace_fin]; norm_num

private theorem sf_sub_apply (α β : SmoothForm (𝓡 4) eD ℝ 1) (x : eD)
    (v : Fin 1 → TangentSpace (𝓡 4) x) : (α - β).1 x v = α.1 x v - β.1 x v := rfl

private theorem sf_smul_apply (k : ℝ) (α : SmoothForm (𝓡 4) eD ℝ 1) (x : eD)
    (v : Fin 1 → TangentSpace (𝓡 4) x) : (k • α).1 x v = k * α.1 x v := rfl

/-- Example 1 satisfies `C-SGK_4`, `W-SGK_4`, and `K-SGK_4` (`main.tex:470`). -/
theorem example1_conformal_concircular_conharmonic_SGK
    (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    let π₁ := example1Pi Θ₁
    let Φ₁ := example1Phi Θ₁
    let Ψ₁ := example1Psi Θ₁
    let n : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
    IsTensorSGKWith example1Metric (conformalCurvature example1Metric) π₁ Φ₁
      (Ψ₁ - ((n - 2)⁻¹ : ℝ) • (example1RicciPi - π₁))
      (Θ₁ - ((n - 2)⁻¹ : ℝ) • example1RicciPhi + ((2 * (n - 1) * (n - 2))⁻¹ : ℝ) •
        (smulOneForm (scalarCurv example1Metric) (contMDiff_scalarCurv example1Metric)
          (example1RicciPi - π₁) + n • example1RicciPhi)) ∧
    IsTensorSGKWith example1Metric (concircularCurvature example1Metric) π₁ Φ₁ Ψ₁
      (Θ₁ - ((2 * n * (n - 1))⁻¹ : ℝ) •
        (smulOneForm (scalarCurv example1Metric) (contMDiff_scalarCurv example1Metric)
          (example1RicciPi - π₁) + n • example1RicciPhi)) ∧
    IsTensorSGKWith example1Metric (conharmonicCurvature example1Metric) π₁ Φ₁
      (Ψ₁ - ((n - 2)⁻¹ : ℝ) • (example1RicciPi - π₁))
      (Θ₁ - ((n - 2)⁻¹ : ℝ) • example1RicciPhi) :=
  ⟨isTensorSGKWith_conformalCurvature_of_isRicciGeneralizedRecurrentWith gEx ex_hdim4
      example1_isRicciGeneralizedRecurrentWith (example1_isSGKWith Θ₁),
    isTensorSGKWith_concircularCurvature_of_isRicciGeneralizedRecurrentWith gEx ex_hdim4
      example1_isRicciGeneralizedRecurrentWith (example1_isSGKWith Θ₁),
    isTensorSGKWith_conharmonicCurvature_of_isRicciGeneralizedRecurrentWith gEx ex_hdim4
      example1_isRicciGeneralizedRecurrentWith (example1_isSGKWith Θ₁)⟩

/-- On Example 1, no `SGK_4` tuple `(Π, Φ, Ψ, Θ)` can simultaneously witness `C-SGK_4`,
confirming the `C-SGK_4` part of `main.tex:470` (*"but of different 1-forms"*). -/
theorem example1_not_isConformalSGK_same_forms
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1}
    (h : IsSGKWith example1Metric π₁ Φ₁ Ψ₁ Θ₁) :
    ¬ IsTensorSGKWith example1Metric (conformalCurvature example1Metric) π₁ Φ₁ Ψ₁ Θ₁ :=
  fun hC ↦ example1_not_isRicciRecurrent π₁
    ((isTensorSGKWith_conformalCurvature_iff_isRicciRecurrentWith gEx ex_hdim4 h).mp hC)

/-- On Example 1, no `SGK_4` tuple `(Π, Φ, Ψ, Θ)` can simultaneously witness `K-SGK_4`,
confirming the `K-SGK_4` part of `main.tex:470` (*"but of different 1-forms"*). -/
theorem example1_not_isConharmonicSGK_same_forms
    {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1}
    (h : IsSGKWith example1Metric π₁ Φ₁ Ψ₁ Θ₁) :
    ¬ IsTensorSGKWith example1Metric (conharmonicCurvature example1Metric) π₁ Φ₁ Ψ₁ Θ₁ :=
  fun hK ↦ example1_not_isRicciRecurrent π₁
    ((isTensorSGKWith_conharmonicCurvature_iff_isRicciRecurrentWith gEx ex_hdim4 h).mp hK)

/-- For every `Θ₁`, the `C-SGK_4` and `K-SGK_4` associated `4`-tuples from
`example1_conformal_concircular_conharmonic_SGK` differ from
`(example1Pi Θ₁, example1Phi Θ₁, example1Psi Θ₁, Θ₁)` (`main.tex:470`). -/
theorem example1_conformal_conharmonic_different_forms
    (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    let π₁ := example1Pi Θ₁
    let Φ₁ := example1Phi Θ₁
    let Ψ₁ := example1Psi Θ₁
    let n : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
    (π₁, Φ₁, Ψ₁ - ((n - 2)⁻¹ : ℝ) • (example1RicciPi - π₁),
      Θ₁ - ((n - 2)⁻¹ : ℝ) • example1RicciPhi + ((2 * (n - 1) * (n - 2))⁻¹ : ℝ) •
        (smulOneForm (scalarCurv example1Metric) (contMDiff_scalarCurv example1Metric)
          (example1RicciPi - π₁) + n • example1RicciPhi)) ≠ (π₁, Φ₁, Ψ₁, Θ₁) ∧
    (π₁, Φ₁, Ψ₁ - ((n - 2)⁻¹ : ℝ) • (example1RicciPi - π₁),
      Θ₁ - ((n - 2)⁻¹ : ℝ) • example1RicciPhi) ≠ (π₁, Φ₁, Ψ₁, Θ₁) := by
  have ⟨hC, _, hK⟩ := example1_conformal_concircular_conharmonic_SGK Θ₁
  refine ⟨fun heq ↦ example1_not_isConformalSGK_same_forms (example1_isSGKWith Θ₁) ?_,
    fun heq ↦ example1_not_isConharmonicSGK_same_forms (example1_isSGKWith Θ₁) ?_⟩
  · have hΨ := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have h1 := (Prod.mk.inj hΨ).1; have h2 := (Prod.mk.inj hΨ).2
    rwa [h1, h2] at hC
  · have hΨ := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have h1 := (Prod.mk.inj hΨ).1; have h2 := (Prod.mk.inj hΨ).2
    rwa [h1, h2] at hK

/-- Special smooth `1`-form `Θ_W = (1 / 2) \overline{Φ}` on Example 1 with
`Π(Θ_W) = κ⁻¹ dκ`. -/
def example1ThetaW : SmoothForm (𝓡 4) example1Domain ℝ 1 :=
  (2⁻¹ : ℝ) • example1RicciPhi

/-- Definitional unfolding lemma for `example1ThetaW`. -/
theorem example1ThetaW_def : example1ThetaW = (2⁻¹ : ℝ) • example1RicciPhi := by rfl

/-- On Example 1, `dκ = κ Π(example1ThetaW)`. -/
theorem scalarDiffForm_scalarCurv_example1 :
    scalarDiffForm (scalarCurv example1Metric) (contMDiff_scalarCurv example1Metric) =
      smulOneForm (scalarCurv example1Metric) (contMDiff_scalarCurv example1Metric)
        (example1Pi example1ThetaW) := by
  refine oneForm_ext_coordVec eD fun x i ↦ ?_
  rw [scalarDiffForm_apply, smulOneForm_apply,
    mvfderiv_scalarCurv_of_rec gEx example1_isRicciGeneralizedRecurrentWith x (cv i x)]
  have hn4 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
  have hs01 : x.1 0 + x.1 1 ≠ 0 :=
    (add_pos (example1Domain_coord_pos x 0) (example1Domain_coord_pos x 1)).ne'
  have hs23 : x.1 2 + x.1 3 ≠ 0 :=
    (add_pos (example1Domain_coord_pos x 2) (example1Domain_coord_pos x 3)).ne'
  have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
  have hq : x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3) +
      (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2 ≠ 0 := by
    have h0 := example1Domain_coord_pos x 0; have h1 := example1Domain_coord_pos x 1
    have h2 := example1Domain_coord_pos x 2; have h3 := example1Domain_coord_pos x 3
    positivity
  have hthW (k : Fin 4) : example1ThetaW.1 x ![cv k x] = 2⁻¹ * example1RicciPhiCoord k x := by
    rw [example1ThetaW_def, sf_smul_apply, example1RicciPhi_apply_coordVec]
  rw [hn4, scalarCurv_example1, example1RicciPi_apply_coordVec, example1RicciPhi_apply_coordVec,
    example1Pi_apply_coordVec]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (simp only [example1RicciPiCoord_def, example1RicciPhiCoord_def, example1PiCoord_def, hthW];
      field_simp [hx 0, hx 1, hx 2, hx 3, hs01, hs23, hed, hq];
      simp only [example1Denom_def];
      ring)

/-- Exact characterization of when Example 1 satisfies `W-SGK_4` with its `SGK_4` tuple:
`W-SGK_4` holds with `(example1Pi Θ₁, example1Phi Θ₁, example1Psi Θ₁, Θ₁)` iff
`Θ₁ = example1ThetaW`. -/
theorem example1_isConcircularSGK_same_forms_iff
    (Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1) :
    IsTensorSGKWith example1Metric (concircularCurvature example1Metric)
      (example1Pi Θ₁) (example1Phi Θ₁) (example1Psi Θ₁) Θ₁ ↔ Θ₁ = example1ThetaW := by
  rw [isTensorSGKWith_concircularCurvature_iff gEx ex_hdim4 (example1_isSGKWith Θ₁),
    scalarDiffForm_scalarCurv_example1]
  refine ⟨fun heq ↦ oneForm_ext_coordVec eD fun x i ↦ ?_, fun h ↦ by rw [h]⟩
  have h0 := example1Domain_coord_pos x 0; have h1 := example1Domain_coord_pos x 1
  have h2 := example1Domain_coord_pos x 2; have h3 := example1Domain_coord_pos x 3
  have hκ : scalarCurv gEx x ≠ 0 := by rw [scalarCurv_example1]; positivity
  have hmul := congrArg (fun (α : SmoothForm (𝓡 4) eD ℝ 1) ↦ α.1 x ![cv i x]) heq
  simp only [smulOneForm_apply] at hmul
  have hpi := mul_left_cancel₀ hκ hmul.symm
  rw [example1Pi_apply_coordVec, example1Pi_apply_coordVec, example1PiCoord_def,
    example1PiCoord_def] at hpi
  have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
  have hdPi : (x.1 0 + x.1 1) * (x.1 2 + x.1 3) * (x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3) +
      (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2) ≠ 0 := by positivity
  have hcoeff : (-8 : ℝ) * example1Denom x.1 ^ 2 / ((x.1 0 + x.1 1) * (x.1 2 + x.1 3) *
      (x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3) +
        (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hed)) hdPi
  refine mul_left_cancel₀ hcoeff (sub_eq_zero.mp ?_)
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (dsimp only at hpi; field_simp [hdPi] at hpi ⊢; linear_combination hpi)

/-- **Erratum #6 witness (`main.tex:470`)**: setting `Θ_W = (2⁻¹ : ℝ) • example1RicciPhi`
yields an `SGK_4` `4`-tuple on Example 1 that simultaneously satisfies `W-SGK_4` with the **same**
`1`-forms, disproving the `W-SGK_4` claim in `main.tex:470`. -/
theorem example1_concircular_same_forms_witness :
    let ΘW := example1ThetaW
    IsSGKWith example1Metric (example1Pi ΘW) (example1Phi ΘW) (example1Psi ΘW) ΘW ∧
    IsTensorSGKWith example1Metric (concircularCurvature example1Metric)
      (example1Pi ΘW) (example1Phi ΘW) (example1Psi ΘW) ΘW :=
  ⟨example1_isSGKWith example1ThetaW,
    (example1_isConcircularSGK_same_forms_iff example1ThetaW).mpr rfl⟩

/-- For `Θ₁ = 0`, Example 1 does not satisfy `W-SGK_4` with the same `4`-tuple of associated
`1`-forms (`main.tex:470`). -/
theorem example1_not_isConcircularSGK_same_forms_zero :
    ¬ IsTensorSGKWith example1Metric (concircularCurvature example1Metric)
        (example1Pi 0) (example1Phi 0) (example1Psi 0) 0 := by
  rw [example1_isConcircularSGK_same_forms_iff]
  intro h0
  have hv := congrArg (fun (α : SmoothForm (𝓡 4) eD ℝ 1) ↦ α.1 example1Witness
    ![cv 0 example1Witness]) h0
  rw [example1ThetaW_def, sf_smul_apply, example1RicciPhi_apply_coordVec,
    example1RicciPhiCoord_def] at hv
  change (0 : ℝ) = _ at hv
  simp only [example1Denom_def, example1Witness_val] at hv
  norm_num at hv

/-- For any `Θ₁ ≠ example1ThetaW`, Example 1 does not satisfy `W-SGK_4` with the same
`4`-tuple `(example1Pi Θ₁, example1Phi Θ₁, example1Psi Θ₁, Θ₁)`. -/
theorem example1_not_isConcircularSGK_same_forms_of_ne
    {Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1} (hne : Θ₁ ≠ example1ThetaW) :
    ¬ IsTensorSGKWith example1Metric (concircularCurvature example1Metric)
        (example1Pi Θ₁) (example1Phi Θ₁) (example1Psi Θ₁) Θ₁ :=
  mt (example1_isConcircularSGK_same_forms_iff Θ₁).mp hne

private theorem example1_projective_kn_pointwise_indep (x : eD) (a b c d : ℝ)
    (h : ∀ v : Fin 4 → TangentSpace (𝓡 4) x,
      a * evalCovTensor0 (projectiveCurvature gEx x) v +
        b * evalCovTensor0 (kulkarniNomizuTensor0 (ricciField gEx) (ricciField gEx) x) v +
        c * evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (ricciField gEx) x) v +
        d * evalCovTensor0 (kulkarniNomizuTensor0 (metricField gEx) (metricField gEx) x) v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hx (k : Fin 4) := (example1Domain_coord_pos x k).ne'
  have h0 := example1Domain_coord_pos x 0; have h1 := example1Domain_coord_pos x 1
  have h2 := example1Domain_coord_pos x 2; have h3 := example1Domain_coord_pos x 3
  have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
  have hn4 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hP0202 : evalCovTensor0 (projectiveCurvature gEx x) ![cv 0 x, cv 2 x, cv 0 x, cv 2 x] =
      3⁻¹ * ((x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1) * x.1 3) := by
    rw [projectiveCurvature_def, Pi.sub_apply, Pi.smul_apply, evalCovTensor0_sub,
      evalCovTensor0_smul, evalCovTensor0_riemannField_example1, evalCovTensor0_wedgeTensor04]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [evalCovTensor0_ricciField_example1, evalCovTensor0_ricciField_example1,
      example1Metric_apply_coordVec, example1Metric_apply_coordVec, hn4]
    simp only [example1Weights_apply]; norm_num
  have hP0220 : evalCovTensor0 (projectiveCurvature gEx x) ![cv 0 x, cv 2 x, cv 2 x, cv 0 x] =
      -3⁻¹ * ((x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3) * x.1 1) := by
    rw [projectiveCurvature_def, Pi.sub_apply, Pi.smul_apply, evalCovTensor0_sub,
      evalCovTensor0_smul, evalCovTensor0_riemannField_example1, evalCovTensor0_wedgeTensor04]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [evalCovTensor0_ricciField_example1, evalCovTensor0_ricciField_example1,
      example1Metric_apply_coordVec, example1Metric_apply_coordVec, hn4]
    simp only [example1Weights_apply]; norm_num
  have ha : a = 0 := by
    have he1 := h ![cv 0 x, cv 2 x, cv 0 x, cv 2 x]
    have he2 := h ![cv 0 x, cv 2 x, cv 2 x, cv 0 x]
    rw [hP0202, evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1] at he1
    rw [hP0220, evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1] at he2
    simp only [example1Weights_apply] at he1 he2
    norm_num at he1 he2
    have hsum : a * (-example1Denom x.1 /
        (12 * x.1 0 ^ 2 * x.1 1 * x.1 2 ^ 2 * x.1 3)) = 0 := by
      have h' : a * (3⁻¹ * ((x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1) * x.1 3) +
          -3⁻¹ * ((x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3) * x.1 1)) = 0 := by
        linear_combination he1 + he2
      rw [← h']; congr 1
      field_simp [hx 0, hx 1, hx 2, hx 3]; simp only [example1Denom_def]; ring
    have hdnz : -example1Denom x.1 / (12 * x.1 0 ^ 2 * x.1 1 * x.1 2 ^ 2 * x.1 3) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hed) (by positivity)
    exact (mul_eq_zero.mp hsum).resolve_right hdnz
  subst ha
  let α : ℝ := (x.1 0 + x.1 1) / (4 * x.1 0 ^ 2 * x.1 1 ^ 2)
  let β : ℝ := (x.1 2 + x.1 3) / (4 * x.1 2 ^ 2 * x.1 3 ^ 2)
  have hq1 : b * α ^ 2 + c * α + d = 0 := by
    have he := h ![cv 0 x, cv 1 x, cv 0 x, cv 1 x]
    rw [zero_mul, zero_add, evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1] at he
    simp only [example1Weights_apply] at he; norm_num at he
    have hnz : (-2 : ℝ) * x.1 0 * x.1 1 ≠ 0 := by positivity
    refine (mul_eq_zero.mp ?_).resolve_left hnz
    rw [← he]; dsimp only [α]; field_simp [hx 0, hx 1]; ring
  have hq2 : b * β ^ 2 + c * β + d = 0 := by
    have he := h ![cv 2 x, cv 3 x, cv 2 x, cv 3 x]
    rw [zero_mul, zero_add, evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1] at he
    simp only [example1Weights_apply] at he; norm_num at he
    have hnz : (-2 : ℝ) * x.1 2 * x.1 3 ≠ 0 := by positivity
    refine (mul_eq_zero.mp ?_).resolve_left hnz
    rw [← he]; dsimp only [β]; field_simp [hx 2, hx 3]; ring
  have hq3 : 2 * b * α * β + c * (α + β) + 2 * d = 0 := by
    have he := h ![cv 0 x, cv 2 x, cv 0 x, cv 2 x]
    rw [zero_mul, zero_add, evalCovTensor0_kulkarniNomizu_ricci_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_ricci_example1,
      evalCovTensor0_kulkarniNomizu_metric_metric_example1] at he
    simp only [example1Weights_apply] at he; norm_num at he
    have hnz : (-1 : ℝ) * x.1 1 * x.1 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hx 1)) (hx 3)
    refine (mul_eq_zero.mp ?_).resolve_left hnz
    rw [← he]; dsimp only [α, β]; field_simp [hx 0, hx 1, hx 2, hx 3]; ring
  have hdiff : α - β ≠ 0 := by
    have heq : α - β = -example1Denom x.1 / (4 * x.1 0 ^ 2 * x.1 1 ^ 2 *
        x.1 2 ^ 2 * x.1 3 ^ 2) := by
      dsimp only [α, β]; field_simp [hx 0, hx 1, hx 2, hx 3]; simp only [example1Denom_def]; ring
    rw [heq]; exact div_ne_zero (neg_ne_zero.mpr hed) (by positivity)
  have hb : b = 0 := (mul_eq_zero.mp (by linear_combination hq1 + hq2 - hq3 :
    b * (α - β) ^ 2 = 0)).resolve_right (pow_ne_zero 2 hdiff)
  subst hb
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination hq1 - hq2 :
    c * (α - β) = 0)).resolve_right hdiff
  subst hc
  have hd : d = 0 := by linear_combination hq1
  exact ⟨rfl, rfl, rfl, hd⟩

/-- **Erratum #5 witness (`main.tex:253`)**: Example 1 (connected, `n = 4 ≥ 3`, proper `RT_4`)
satisfies `P-SGK_4` with a **unique** `4`-tuple of associated `1`-forms, disproving the `P-SGK_n`
non-uniqueness claim in `main.tex:253`. -/
theorem example1_isProjectiveSGK_unique_associated_forms :
    ∃ (π₀ Φ₀ Ψ₀ Θ₀ : SmoothForm (𝓡 4) example1Domain ℝ 1),
      IsTensorSGKWith example1Metric (projectiveCurvature example1Metric) π₀ Φ₀ Ψ₀ Θ₀ ∧
      ∀ (π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm (𝓡 4) example1Domain ℝ 1),
        IsTensorSGKWith example1Metric (projectiveCurvature example1Metric) π₁ Φ₁ Ψ₁ Θ₁ →
          (π₁, Φ₁, Ψ₁, Θ₁) = (π₀, Φ₀, Ψ₀, Θ₀) := by
  let n : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
  let π₀ := example1RicciPi
  let Φ₀ := example1Phi example1ThetaSp
  let Ψ₀ := example1Psi example1ThetaSp
  let Θ₀ := example1ThetaSp - ((2 * (n - 1))⁻¹ : ℝ) • example1RicciPhi
  have hP0 : IsTensorSGKWith gEx (projectiveCurvature gEx) π₀ Φ₀ Ψ₀ Θ₀ := by
    simpa only [π₀, Φ₀, Ψ₀, Θ₀, example1Pi_thetaSp] using
      isTensorSGKWith_projectiveCurvature_of_isRicciGeneralizedRecurrentWith gEx ex_hdim4
        example1_isRicciGeneralizedRecurrentWith (example1_isSGKWith example1ThetaSp)
        example1Pi_thetaSp
  refine ⟨π₀, Φ₀, Ψ₀, Θ₀, hP0, fun π₁ Φ₁ Ψ₁ Θ₁ hP1 ↦ ?_⟩
  have hsub (x : eD) (i : Fin 4) :
      (π₁ - π₀).1 x ![cv i x] = 0 ∧ (Φ₁ - Φ₀).1 x ![cv i x] = 0 ∧
        (Ψ₁ - Ψ₀).1 x ![cv i x] = 0 ∧ (Θ₁ - Θ₀).1 x ![cv i x] = 0 := by
    refine example1_projective_kn_pointwise_indep x _ _ _ _ fun v ↦ ?_
    rw [isTensorSGKWith_def] at hP0 hP1
    have e0 := congrArg (fun T ↦ evalCovTensor0 (T x) (Fin.snoc v (cv i x))) hP0
    have e1 := congrArg (fun T ↦ evalCovTensor0 (T x) (Fin.snoc v (cv i x))) hP1
    simp only [Pi.add_apply, evalCovTensor0_add, evalCovTensor0_oneFormTensorProd,
      Fin.snoc_last, Fin.init_snoc] at e0 e1
    simp only [sf_sub_apply]
    linear_combination e0 - e1
  have heq_form {α β : SmoothForm (𝓡 4) eD ℝ 1}
      (h : ∀ (x : eD) (i : Fin 4), (α - β).1 x ![cv i x] = 0) : α = β :=
    oneForm_ext_coordVec eD fun x i ↦ sub_eq_zero.mp (h x i)
  have hπ := heq_form fun x i ↦ (hsub x i).1
  have hΦ := heq_form fun x i ↦ (hsub x i).2.1
  have hΨ := heq_form fun x i ↦ (hsub x i).2.2.1
  have hΘ := heq_form fun x i ↦ (hsub x i).2.2.2
  simp only [hπ, hΦ, hΨ, hΘ]

/-- Example 1 is globally proper `P-SGK_4` (`tensorSGKLocus = Set.univ`), confirming that the
`P-SGK_n` uniqueness counterexample satisfies Definition 2.3's non-degeneracy locus everywhere. -/
theorem example1_projective_tensorSGKLocus_eq_univ :
    tensorSGKLocus example1Metric (projectiveCurvature example1Metric) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [mem_tensorSGKLocus]
  intro ξ ζ θ hzero
  let n : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))
  let π₀ := example1RicciPi
  let Φ₀ := example1Phi example1ThetaSp
  let Ψ₀ := example1Psi example1ThetaSp
  let Θ₀ := example1ThetaSp - ((2 * (n - 1))⁻¹ : ℝ) • example1RicciPhi
  have hP0 : IsTensorSGKWith gEx (projectiveCurvature gEx) π₀ Φ₀ Ψ₀ Θ₀ := by
    simpa only [π₀, Φ₀, Ψ₀, Θ₀, example1Pi_thetaSp] using
      isTensorSGKWith_projectiveCurvature_of_isRicciGeneralizedRecurrentWith gEx ex_hdim4
        example1_isRicciGeneralizedRecurrentWith (example1_isSGKWith example1ThetaSp)
        example1Pi_thetaSp
  rw [isTensorSGKWith_def] at hP0
  have hind := example1_projective_kn_pointwise_indep x ((π₀ - ξ).1 x ![cv 0 x])
    ((Φ₀ - ζ).1 x ![cv 0 x]) ((Ψ₀ - θ).1 x ![cv 0 x]) (Θ₀.1 x ![cv 0 x]) fun v ↦ ?_
  · have hΘ0 := hind.2.2.2
    have hn4 : n = 4 := by dsimp [n]; rw [finrank_euclideanSpace_fin]; norm_num
    have hx0 := (example1Domain_coord_pos x 0).ne'
    have h0 := example1Domain_coord_pos x 0; have h1 := example1Domain_coord_pos x 1
    have h2 := example1Domain_coord_pos x 2; have h3 := example1Domain_coord_pos x 3
    have hed : example1Denom x.1 ≠ 0 := example1Denom_ne_zero x
    let a : ℝ := x.1 0 ^ 2 * x.1 1 ^ 2 * (x.1 2 + x.1 3)
    let b : ℝ := (x.1 0 + x.1 1) * x.1 2 ^ 2 * x.1 3 ^ 2
    have hval : Θ₀.1 x ![cv 0 x] = -((x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3) *
        (a ^ 2 + a * b + b ^ 2)) / (12 * x.1 0 * example1Denom x.1 ^ 3) := by
      dsimp only [Θ₀]
      rw [sf_sub_apply, sf_smul_apply, hn4, example1ThetaSp_apply_coordVec,
        example1RicciPhi_apply_coordVec, example1ThetaSpCoord_def, example1RicciPhiCoord_def]
      dsimp only [a, b]
      field_simp [hx0, hed]
      simp only [example1Denom_def]
      ring
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    have hnz : -((x.1 0 + 2 * x.1 1) * (x.1 2 + x.1 3) * (a ^ 2 + a * b + b ^ 2)) /
        (12 * x.1 0 * example1Denom x.1 ^ 3) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (by positivity))
        (mul_ne_zero (mul_ne_zero (by norm_num) hx0) (pow_ne_zero 3 hed))
    exact hnz (hval.symm.trans hΘ0)
  · have e0 := congrArg (fun T ↦ evalCovTensor0 (T x) (Fin.snoc v (cv 0 x))) hP0
    have ez := congrArg (fun T ↦ evalCovTensor0 T (Fin.snoc v (cv 0 x))) hzero
    simp only [Pi.add_apply, evalCovTensor0_sub, evalCovTensor0_add,
      evalCovTensor0_oneFormTensorProd, evalCovTensor0_zero, Fin.snoc_last, Fin.init_snoc]
      at e0 ez
    simp only [sf_sub_apply]
    linear_combination ez - e0

end Example1CurvatureWitnesses

end

end Papers.arxiv_1504_02535
