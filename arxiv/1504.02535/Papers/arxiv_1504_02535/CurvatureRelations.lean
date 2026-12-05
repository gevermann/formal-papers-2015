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


public import Papers.arxiv_1504_02535.ProperEin2

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Proper Roter Type, Curvature `T-SGK_n`, and Corollary 3.1

Formalization of Section 3 (`main.tex:320–360`) of `arXiv:1504.02535v1`, covering proper
Roter type `Ein(2)` reduction, Theorem 3.6, Theorem 3.7 (with repaired `(iv)` denominator
`2(n - 1)`), Theorem 3.8, and Corollary 3.1, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1504_02535

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "ev₀" => evalCovTensor0
local notation "KN" => kulkarniNomizuTensor0
local notation "TP" => oneFormTensorProd
local notation "TS" => TangentSpace I
local notation "TF0" => TensorField0 I M
local notation "SmF1" => SmoothForm I M ℝ 1
local notation "SmT" => IsSmoothTensorField0
local notation "Met" => ContMDiffNondegenerateMetric (I := I) (M := M)
local notation "CMD" => ContMDiff I 𝓘(ℝ, ℝ) ∞
local notation "secEx" => FiberBundle.exists_contMDiff_section_eq I E ∞
local notation "RicF" => ricciField
local notation "MetF" => metricField
local notation "RiemF" => riemannField
local notation "RSqF" => ricciSqField
local notation "cov₀" => covTensor0
local notation "cdF" => covDerivField
local notation "sCurv" => scalarCurv

private theorem vec1_0 {α : Type*} (a : α) : ![a] 0 = a := rfl
private theorem vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private theorem vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private theorem upd2_0 {α : Type*} (a b z : α) : Function.update ![a, b] 0 z = ![z, b] :=
  funext fun i ↦ by fin_cases i <;> rfl
private theorem upd2_1 {α : Type*} (a b z : α) : Function.update ![a, b] 1 z = ![a, z] :=
  funext fun i ↦ by fin_cases i <;> rfl
private theorem sf_add {p : ℕ} (α β : SmoothForm I M ℝ p) (x : M) (v : Fin p → TS x) :
    (α + β).1 x v = α.1 x v + β.1 x v := rfl
private theorem sf_sub {p : ℕ} (α β : SmoothForm I M ℝ p) (x : M) (v : Fin p → TS x) :
    (α - β).1 x v = α.1 x v - β.1 x v := rfl
private theorem sf_smul {p : ℕ} (c : ℝ) (α : SmoothForm I M ℝ p) (x : M) (v : Fin p → TS x) :
    (c • α).1 x v = c * α.1 x v := rfl
private theorem sf_zero {p : ℕ} (x : M) (v : Fin p → TS x) :
    (0 : SmoothForm I M ℝ p).1 x v = 0 := rfl
private theorem evAdd {k : ℕ} {x : M} (S T : CovTensor0 I M k x) (v : Fin k → TS x) :
    ev₀ (S + T) v = ev₀ S v + ev₀ T v := evalCovTensor0_add S T v
private theorem evSub {k : ℕ} {x : M} (S T : CovTensor0 I M k x) (v : Fin k → TS x) :
    ev₀ (S - T) v = ev₀ S v - ev₀ T v := evalCovTensor0_sub S T v
private theorem evSmul {k : ℕ} {x : M} (c : ℝ) (S : CovTensor0 I M k x) (v : Fin k → TS x) :
    ev₀ (c • S) v = c * ev₀ S v := evalCovTensor0_smul c S v
private theorem evZero (k : ℕ) (x : M) (v : Fin k → TS x) :
    ev₀ (0 : CovTensor0 I M k x) v = 0 := evalCovTensor0_zero k x v
private theorem evTP (π₁ : SmF1) {k : ℕ} (T : TF0 k) (x : M) (v : Fin (k + 1) → TS x) :
    ev₀ (TP π₁ T x) v = π₁.1 x ![v (Fin.last k)] * ev₀ (T x) (Fin.init v) :=
  evalCovTensor0_oneFormTensorProd π₁ T x v
private theorem smoothForm_one_ext {α β : SmF1}
    (h : ∀ (x : M) (X : TS x), α.1 x ![X] = β.1 x ![X]) : α = β := by
  ext x v; rw [show v = ![v 0] from by ext i; fin_cases i; rfl, h x (v 0)]
private theorem smMet [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (MetF g) :=
  isSmoothTensorField0_metricField g
private theorem smRic [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (RicF g) :=
  isSmoothTensorField0_ricciField g
private theorem smRiem [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (RiemF g) :=
  isSmoothTensorField0_riemannField g
private theorem smRSq [FiniteDimensional ℝ E] [T2Space M] (g : Met) : SmT (RSqF g) :=
  isSmoothTensorField0_ricciSqField g
private theorem cmdK [FiniteDimensional ℝ E] [T2Space M] (g : Met) : CMD (sCurv g) :=
  contMDiff_scalarCurv g

/-! ### 3. Proper Roter Type, Curvature `T-SGK_n`, and Corollary 3.1 (`main.tex:320–360`) -/

section Section3Theorems

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Every proper Roter type manifold (`R = N₁ g∧g + N₂ g∧S + N₃ S∧S`, `N₃ ≠ 0`) satisfies a
proper `Ein(2)` condition (`main.tex:325`). -/
theorem isProperEin2_of_isProperRoterTypeWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {N₁ N₂ N₃ : M → ℝ} (h : IsProperRoterTypeWith g N₁ N₂ N₃) : IsProperEin2 g := by
  rw [isProperRoterTypeWith_def, isRoterTypeWith_def] at h
  rcases h with ⟨⟨hN₁, hN₂, hN₃, hR⟩, hN₃nz⟩; let n : ℝ := Module.finrank ℝ E
  have hc := congrArg (contractTensor04 g) hR
  rw [contractTensor04_riemannField, contractTensor04_add, contractTensor04_add,
    contractTensor04_smul, contractTensor04_smul, contractTensor04_smul,
    contractTensor04_metric_wedge_metric, contractTensor04_metric_wedge_ricci,
    contractTensor04_ricci_wedge_ricci] at hc
  rw [isProperEin2_def]
  refine ⟨fun x ↦ 2 * N₃ x, fun x ↦ 1 - (n - 2) * N₂ x - 2 * sCurv g x * N₃ x,
    fun x ↦ -(2 * (n - 1) * N₁ x + sCurv g x * N₂ x), ?_⟩
  rw [isProperEin2With_def, isEin2With_def]
  refine ⟨⟨contMDiff_const.mul hN₃,
      (contMDiff_const.sub (contMDiff_const.mul hN₂)).sub ((contMDiff_const.mul (cmdK g)).mul hN₃),
      ((contMDiff_const.mul hN₁).add ((cmdK g).mul hN₂)).neg, tensorField0_ext fun x v ↦ ?_⟩,
    fun x ↦ mul_ne_zero two_ne_zero (hN₃nz x)⟩
  have hx := congrArg (fun T ↦ ev₀ (T x) v) hc
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, evAdd, evSub, evSmul,
    evZero, Pi.zero_apply] at hx ⊢; linear_combination hx
private theorem eval_covKN_metric_ricci_of_rec (g : Met) {piBar phiBar : SmF1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) (x : M) (Z : TS x) (v : Fin 4 → TS x) :
    ev₀ (cov₀ g 4 (KN (MetF g) (RicF g)) x Z) v =
      piBar.1 x ![Z] * ev₀ (KN (MetF g) (RicF g) x) v +
        phiBar.1 x ![Z] * ev₀ (KN (MetF g) (MetF g) x) v := by
  rw [covTensor0_kulkarniNomizuTensor0 g (smMet g) (smRic g) x Z v, covTensor0_metricField]
  simp only [kulkarniNomizu_apply, bilinFormOfTensor02_apply, evZero,
    evalCovTensor0_kulkarniNomizuTensor0, eval_covRicci_of_rec g h x Z]; ring
private theorem eval_covKN_ricci_self_of_rec (g : Met) {piBar phiBar : SmF1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) (x : M) (Z : TS x) (v : Fin 4 → TS x) :
    ev₀ (cov₀ g 4 (KN (RicF g) (RicF g)) x Z) v =
      2 * piBar.1 x ![Z] * ev₀ (KN (RicF g) (RicF g) x) v +
        2 * phiBar.1 x ![Z] * ev₀ (KN (MetF g) (RicF g) x) v := by
  rw [covTensor0_kulkarniNomizuTensor0 g (smRic g) (smRic g) x Z v]
  simp only [kulkarniNomizu_apply, bilinFormOfTensor02_apply, eval_covRicci_of_rec g h x Z,
    evalCovTensor0_kulkarniNomizuTensor0]; ring
private theorem eval_covTensor0_wedgeTensor04 (g : Met) {A : TF0 2} (hA : SmT A)
    (x : M) (Z : TS x) (v : Fin 4 → TS x) :
    ev₀ (cov₀ g 4 (wedgeTensor04 g A) x Z) v =
      ev₀ (cov₀ g 2 A x Z) ![v 1, v 2] * g x (v 0) (v 3) -
        ev₀ (cov₀ g 2 A x Z) ![v 0, v 2] * g x (v 1) (v 3) := by
  have hw := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc v Z)) (covDerivField_wedgeTensor04 g hA)
  rw [evCD, Fin.snoc_last, Fin.init_snoc, evalCovTensor0_wedgeHigherField] at hw
  have h0 : (Fin.snoc v Z : Fin 5 → TS x) 0 = v 0 := rfl
  have h1 : (Fin.snoc v Z : Fin 5 → TS x) 1 = v 1 := rfl
  have h2 : (Fin.snoc v Z : Fin 5 → TS x) 2 = v 2 := rfl
  have h3 : (Fin.snoc v Z : Fin 5 → TS x) 3 = v 3 := rfl
  have hc (r s : Fin 4) : (Fin.cons (v r) (Fin.cons (v s) fun j : Fin 1 ↦
      (Fin.snoc v Z : Fin 5 → TS x) ⟨j.1 + 4, by omega⟩) : Fin 3 → TS x) =
      Fin.snoc ![v r, v s] Z := by ext i; fin_cases i <;> rfl
  simpa only [h0, h1, h2, h3, hc, evCD, Fin.snoc_last, Fin.init_snoc] using hw
private theorem eval_covWedge_ricci_of_rec (g : Met) {piBar phiBar : SmF1}
    (h : IsRicciGeneralizedRecurrentWith g piBar phiBar) (x : M) (Z : TS x) (v : Fin 4 → TS x) :
    ev₀ (cov₀ g 4 (wedgeTensor04 g (RicF g)) x Z) v =
      piBar.1 x ![Z] * ev₀ (wedgeTensor04 g (RicF g) x) v +
        (2⁻¹ : ℝ) * phiBar.1 x ![Z] * ev₀ (KN (MetF g) (MetF g) x) v := by
  rw [eval_covTensor0_wedgeTensor04 g (smRic g) x Z v, eval_covRicci_of_rec g h x Z,
    eval_covRicci_of_rec g h x Z, evalCovTensor0_wedgeTensor04,
    evalCovTensor0_kulkarniNomizuTensor0]
  simp only [evalCovTensor0_metricField, vec2_0, vec2_1]; ring

/-- Theorem 3.6 (`main.tex:320–326`): on a connected boundaryless proper Roter
type manifold, super generalized recurrency (`SGK_n`) and Ricci generalized recurrency (`S-GK_n`)
are equivalent. -/
theorem isSGK_iff_isRicciGeneralizedRecurrent_of_isProperRoterTypeWith
    [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {N₁ N₂ N₃ : M → ℝ} (h : IsProperRoterTypeWith g N₁ N₂ N₃) :
    (∃ π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1, IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) ↔
      (∃ piBar phiBar : SmoothForm I M ℝ 1, IsRicciGeneralizedRecurrentWith g piBar phiBar) := by
  refine ⟨fun ⟨_, _, _, _, hs⟩ ↦ (isRicciGeneralizedRecurrent_iff_of_isSGKWith g hs).mpr
    (Or.inr (isProperEin2_of_isProperRoterTypeWith g h)), fun ⟨piBar, phiBar, hrec⟩ ↦ ?_⟩
  rw [isProperRoterTypeWith_def, isRoterTypeWith_def] at h; rcases h with ⟨⟨hN₁, hN₂, hN₃, hR⟩, _⟩
  have hMM := (smMet g).kulkarniNomizuTensor0 (smMet g)
  have hMS := (smMet g).kulkarniNomizuTensor0 (smRic g)
  have hSS := (smRic g).kulkarniNomizuTensor0 (smRic g)
  refine ⟨0, scalarDiffForm N₃ hN₃ + smulOneForm (fun x ↦ 2 * N₃ x) (contMDiff_const.mul hN₃) piBar,
    scalarDiffForm N₂ hN₂ + smulOneForm N₂ hN₂ piBar +
      smulOneForm (fun x ↦ 2 * N₃ x) (contMDiff_const.mul hN₃) phiBar,
    scalarDiffForm N₁ hN₁ + smulOneForm N₂ hN₂ phiBar, ?_⟩
  rw [isSGKWith_def, isTensorSGKWith_def]; refine tensorField0_ext fun x w ↦ ?_
  rw [evCD, hR, evCovAdd g ((hMM.smul hN₁).add (hMS.smul hN₂)) (hSS.smul hN₃),
    evCovAdd g (hMM.smul hN₁) (hMS.smul hN₂), evCovSmul g hN₁ hMM, evCovSmul g hN₂ hMS,
    evCovSmul g hN₃ hSS, covTensor0_kulkarniNomizu_metric_metric,
    eval_covKN_metric_ricci_of_rec g hrec, eval_covKN_ricci_self_of_rec g hrec]
  simp only [Pi.add_apply, Pi.smul_apply', evAdd, evSmul, evTP, sf_add, sf_zero,
    scalarDiffForm_apply, smulOneForm_apply]; ring

/-- Theorem 3.7(i) (`main.tex:328–330`): for `n ≥ 3`, an `S-GK_n` (`(π̄, Φ̄)`) and
`SGK_n` (`(Π, Φ, Ψ, Θ)`) manifold is `C-SGK_n`. -/
theorem isTensorSGKWith_conformalCurvature_of_isRicciGeneralizedRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hdim : 3 ≤ Module.finrank ℝ E) {piBar phiBar π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hrec : IsRicciGeneralizedRecurrentWith g piBar phiBar) (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    let n : ℝ := Module.finrank ℝ E
    IsTensorSGKWith g (conformalCurvature g) π₁ Φ₁
      (Ψ₁ - ((n - 2)⁻¹ : ℝ) • (piBar - π₁))
      (Θ₁ - ((n - 2)⁻¹ : ℝ) • phiBar + ((2 * (n - 1) * (n - 2))⁻¹ : ℝ) •
        (smulOneForm (scalarCurv g) (contMDiff_scalarCurv g) (piBar - π₁) + n • phiBar)) := by
  rw [isTensorSGKWith_def]; refine tensorField0_ext fun x w ↦ ?_
  have hMS := (smMet g).kulkarniNomizuTensor0 (smRic g)
  have hMM := (smMet g).kulkarniNomizuTensor0 (smMet g)
  have hf : CMD (fun x ↦ sCurv g x / (2 * ((Module.finrank ℝ E : ℝ) - 1) *
      ((Module.finrank ℝ E : ℝ) - 2))) := (cmdK g).div_const _
  rw [conformalCurvature_def, evCD, evCovAdd g ((smRiem g).sub (hMS.const_smul _)) (hMM.smul hf),
    evCovSub g (smRiem g) (hMS.const_smul _), evCovConstSmul g _ hMS, evCovSmul g hf hMM,
    covTensor0_kulkarniNomizu_metric_metric, mul_zero, add_zero,
    mvfderiv_scalarCurv_div g (2 * ((Module.finrank ℝ E : ℝ) - 1) *
      ((Module.finrank ℝ E : ℝ) - 2)),
    mvfderiv_scalarCurv_of_rec g hrec, eval_covRiem_of_isSGK g h,
    eval_covKN_metric_ricci_of_rec g hrec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, evAdd, evSub, evSmul, evTP,
    sf_add, sf_sub, sf_smul, smulOneForm_apply]; ring

/-- Theorem 3.7(ii) (`main.tex:328, 331`): for `n ≥ 3`, an `S-GK_n` and `SGK_n`
manifold is `W-SGK_n`. -/
theorem isTensorSGKWith_concircularCurvature_of_isRicciGeneralizedRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hdim : 3 ≤ Module.finrank ℝ E) {piBar phiBar π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hrec : IsRicciGeneralizedRecurrentWith g piBar phiBar) (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    let n : ℝ := Module.finrank ℝ E
    IsTensorSGKWith g (concircularCurvature g) π₁ Φ₁ Ψ₁
      (Θ₁ - ((2 * n * (n - 1))⁻¹ : ℝ) •
        (smulOneForm (scalarCurv g) (contMDiff_scalarCurv g) (piBar - π₁) + n • phiBar)) := by
  rw [isTensorSGKWith_def]; refine tensorField0_ext fun x w ↦ ?_
  have hMM := (smMet g).kulkarniNomizuTensor0 (smMet g)
  have hf : CMD (fun x ↦ sCurv g x / (2 * (Module.finrank ℝ E : ℝ) *
      ((Module.finrank ℝ E : ℝ) - 1))) := (cmdK g).div_const _
  rw [concircularCurvature_def, evCD, evCovSub g (smRiem g) (hMM.smul hf), evCovSmul g hf hMM,
    covTensor0_kulkarniNomizu_metric_metric, mul_zero, add_zero,
    mvfderiv_scalarCurv_div g (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)),
    mvfderiv_scalarCurv_of_rec g hrec, eval_covRiem_of_isSGK g h]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', evAdd, evSub, evSmul, evTP, sf_add,
    sf_sub, sf_smul, smulOneForm_apply]; ring

/-- Theorem 3.7(iii) (`main.tex:328, 332`): for `n ≥ 3`, an `S-GK_n` and `SGK_n`
manifold is `K-SGK_n`. -/
theorem isTensorSGKWith_conharmonicCurvature_of_isRicciGeneralizedRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hdim : 3 ≤ Module.finrank ℝ E) {piBar phiBar π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hrec : IsRicciGeneralizedRecurrentWith g piBar phiBar) (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    let n : ℝ := Module.finrank ℝ E
    IsTensorSGKWith g (conharmonicCurvature g) π₁ Φ₁
      (Ψ₁ - ((n - 2)⁻¹ : ℝ) • (piBar - π₁)) (Θ₁ - ((n - 2)⁻¹ : ℝ) • phiBar) := by
  rw [isTensorSGKWith_def]; refine tensorField0_ext fun x w ↦ ?_
  have hMS := (smMet g).kulkarniNomizuTensor0 (smRic g)
  rw [conharmonicCurvature_def, evCD, evCovSub g (smRiem g) (hMS.const_smul _),
    evCovConstSmul g _ hMS, eval_covRiem_of_isSGK g h, eval_covKN_metric_ricci_of_rec g hrec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, evAdd, evSub, evSmul, evTP, sf_sub,
    sf_smul]; ring

/-- Theorem 3.7(iv) (`main.tex:328, 333`): for `n ≥ 3`, an `S-GK_n` and `SGK_n`
manifold with `Π = π̄` is `P-SGK_n` with `g ∧ g`-form `Θ - (2(n - 1))⁻¹ Φ̄` (repaired denominator
`2(n - 1)` from `∧_g = (1/2) (g ∧ g)`). -/
theorem isTensorSGKWith_projectiveCurvature_of_isRicciGeneralizedRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hdim : 3 ≤ Module.finrank ℝ E) {piBar phiBar π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hrec : IsRicciGeneralizedRecurrentWith g piBar phiBar) (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁)
    (hpi : π₁ = piBar) :
    let n : ℝ := Module.finrank ℝ E
    IsTensorSGKWith g (projectiveCurvature g) π₁ Φ₁ Ψ₁
      (Θ₁ - ((2 * (n - 1))⁻¹ : ℝ) • phiBar) := by
  subst hpi; rw [isTensorSGKWith_def]; refine tensorField0_ext fun x w ↦ ?_
  have hWS := (smRic g).wedgeTensor04 g
  rw [projectiveCurvature_def, evCD, evCovSub g (smRiem g) (hWS.const_smul _),
    evCovConstSmul g _ hWS, eval_covRiem_of_isSGK g h, eval_covWedge_ricci_of_rec g hrec]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, evAdd, evSub, evSmul, evTP, sf_sub,
    sf_smul, mul_inv_rev]; ring

/-- Theorem 3.8 (`main.tex:339–343`), assuming `SGK_n`: `T - R` is recurrent
with `Π` if and only if `M` is `T-SGK_n` with `(Π, Φ, Ψ, Θ)`. -/
theorem isTensorRecurrentWith_sub_riemannField_iff_of_isSGKWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {T : TensorField0 I M 4}
    (hT : IsSmoothTensorField0 T) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    IsTensorRecurrentWith g (T - riemannField g) π₁ ↔ IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁ := by
  have hpt (x : M) (w : Fin 5 → TS x) : ev₀ (cdF g (T - RiemF g) x) w - ev₀ (TP π₁ (T - RiemF g)
      x) w = ev₀ (cdF g T x) w - ev₀ ((TP π₁ T + TP Φ₁ (KN (RicF g) (RicF g)) +
      TP Ψ₁ (KN (MetF g) (RicF g)) + TP Θ₁ (KN (MetF g) (MetF g))) x) w := by
    rw [evCD, evCD, evCovSub g hT (smRiem g), eval_covRiem_of_isSGK g h, evTP]
    simp only [Pi.sub_apply, Pi.add_apply, evSub, evAdd, evTP]; ring
  rw [isTensorRecurrentWith_def, isTensorSGKWith_def]
  refine ⟨fun hsub ↦ tensorField0_ext fun x w ↦ ?_, fun htsgk ↦ tensorField0_ext fun x w ↦ ?_⟩
  · have hx := congrArg (fun S ↦ ev₀ (S x) w) hsub
    linarith [hpt x w, hx]
  · have hx := congrArg (fun S ↦ ev₀ (S x) w) htsgk
    linarith [hpt x w, hx]

/-- Theorem 3.8 (`main.tex:339–343`), assuming `T - R` is `Π`-recurrent:
`T-SGK_n` and `SGK_n` with `(Π, Φ, Ψ, Θ)` are equivalent. -/
theorem isTensorSGKWith_iff_isSGKWith_of_sub_recurrent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {T : TensorField0 I M 4}
    (hT : IsSmoothTensorField0 T) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hsub : IsTensorRecurrentWith g (T - riemannField g) π₁) :
    IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁ ↔ IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁ := by
  rw [isTensorRecurrentWith_def] at hsub
  have hs (x : M) (w : Fin 5 → TS x) : ev₀ (cdF g T x) w - ev₀ (cdF g (RiemF g) x) w =
      ev₀ (TP π₁ T x) w - ev₀ (TP π₁ (RiemF g) x) w := by
    have hx := congrArg (fun S ↦ ev₀ (S x) w) hsub
    rw [evCD, evCovSub g hT (smRiem g), evTP, Pi.sub_apply, evSub] at hx
    simp only [evCD, evTP]; linarith
  rw [isTensorSGKWith_def, isSGKWith_def, isTensorSGKWith_def]
  refine ⟨fun heq ↦ tensorField0_ext fun x w ↦ ?_, fun heq ↦ tensorField0_ext fun x w ↦ ?_⟩ <;>
    (have ht := congrArg (fun S ↦ ev₀ (S x) w) heq
     simp only [Pi.add_apply, evAdd] at ht ⊢; linarith [hs x w, ht])

/-- Theorem 3.8 (`main.tex:339–343`), `(ii) → (i)`: if both `SGK_n` and `T-SGK_n`
hold with `(Π, Φ, Ψ, Θ)`, then `T - R` is recurrent with `Π`. -/
theorem isTensorRecurrentWith_sub_riemannField_of_isSGKWith_of_isTensorSGKWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {T : TensorField0 I M 4}
    (hT : IsSmoothTensorField0 T) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (hR : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (hTsgk : IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁) :
    IsTensorRecurrentWith g (T - riemannField g) π₁ :=
  (isTensorRecurrentWith_sub_riemannField_iff_of_isSGKWith g hT hR).mpr hTsgk

section
omit [FiniteDimensional ℝ E] [T2Space M]
private def sliceAt3 (D : TF0 3) (x : M) (Z : TS x) : TF0 2 := fun y ↦
  @dite _ (y = x) (Classical.propDecidable _)
    (fun hy ↦ hy.symm ▸ covTensor0SuccSuccCLM (D x) Z) (fun _ ↦ 0)
private theorem sliceAt3_self (D : TF0 3) (x : M) (Z : TS x) (u : Fin 2 → TS x) :
    ev₀ (sliceAt3 D x Z x) u = ev₀ (D x) (Fin.snoc u Z) := by
  rw [sliceAt3, dite_eq_left rfl, evalCovTensor0_succ_succ (D x) (Fin.snoc u Z),
    Fin.snoc_last, Fin.init_snoc]
private theorem sliceAt3_ne (D : TF0 3) {x y : M} (hy : y ≠ x) (Z : TS x) :
    sliceAt3 D x Z y = 0 := by rw [sliceAt3, dite_eq_right hy]
private theorem sliceAt3_pair (D : TF0 3) (x : M) (Z : TS x) (w : Fin 4 → TS x) (r s : Fin 4) :
    ev₀ (sliceAt3 D x Z x) ![w r, w s] = ev₀ (D x)
      (Fin.cons ((Fin.snoc w Z : Fin 5 → TS x) ⟨r.1, by omega⟩)
        (Fin.cons ((Fin.snoc w Z : Fin 5 → TS x) ⟨s.1, by omega⟩)
          fun j : Fin 1 ↦ (Fin.snoc w Z : Fin 5 → TS x) ⟨j.1 + 4, by omega⟩)) := by
  rw [sliceAt3_self]; congr 1; ext i; fin_cases i
  · exact (Fin.snoc_castSucc (α := fun _ ↦ TS x) Z w r).symm
  · exact (Fin.snoc_castSucc (α := fun _ ↦ TS x) Z w s).symm
  · exact (Fin.snoc_last (α := fun _ ↦ TS x) Z w).symm
end

private theorem evalCovTensor0_covTensor0_symm (g : Met) {A : TF0 2} (hA : SmT A)
    (hAsymm : ∀ (x : M) (X Y : TS x), ev₀ (A x) ![X, Y] = ev₀ (A x) ![Y, X])
    (x : M) (Z X Y : TS x) : ev₀ (cov₀ g 2 A x Z) ![X, Y] = ev₀ (cov₀ g 2 A x Z) ![Y, X] := by
  obtain ⟨VX, hVX, rfl⟩ := secEx X; obtain ⟨VY, hVY, rfl⟩ := secEx Y
  have h1 := covTensor0_pair_eval g hA hVX hVY x Z; have h2 := covTensor0_pair_eval g hA hVY hVX x Z
  rw [show (fun y ↦ ev₀ (A y) ![VX y, VY y]) = fun y ↦ ev₀ (A y) ![VY y, VX y] from
    funext fun y ↦ hAsymm y _ _, h2] at h1
  rw [hAsymm x (g.leviCivitaConnection VX x Z) (VY x),
    hAsymm x (VX x) (g.leviCivitaConnection VY x Z)] at h1; linarith
private theorem covDeriv_sub_oneForm_symm (g : Met) {A : TF0 2} (hA : SmT A) (π₁ : SmF1)
    (hAsymm : ∀ (x : M) (X Y : TS x), ev₀ (A x) ![X, Y] = ev₀ (A x) ![Y, X])
    (x : M) (X Y Z : TS x) :
    ev₀ ((cdF g A - TP π₁ A) x) ![X, Y, Z] = ev₀ ((cdF g A - TP π₁ A) x) ![Y, X, Z] := by
  simp only [Pi.sub_apply, evSub, evCD, evTP]
  rw [show ![X, Y, Z] (Fin.last 2) = Z from rfl, show ![Y, X, Z] (Fin.last 2) = Z from rfl,
    show Fin.init ![X, Y, Z] = ![X, Y] from by ext i; fin_cases i <;> rfl,
    show Fin.init ![Y, X, Z] = ![Y, X] from by ext i; fin_cases i <;> rfl,
    evalCovTensor0_covTensor0_symm g hA hAsymm x Z X Y, hAsymm x X Y]
section
omit [T2Space M]
private theorem eq_zero_of_kulkarniNomizuHigher_metricField_eq_zero (g : Met)
    (hdim : 3 ≤ Module.finrank ℝ E) {D : TF0 3} (hkn : kulkarniNomizuHigher (MetF g) D = 0)
    (hDsymm : ∀ (x : M) (X Y Z : TS x), ev₀ (D x) ![X, Y, Z] = ev₀ (D x) ![Y, X, Z]) :
    D = 0 := tensorField0_ext fun x v ↦ by
  rw [Pi.zero_apply, evZero]; let Z := v 2; let A := sliceAt3 D x Z
  have hAsymm (y : M) (X Y : TS y) : ev₀ (A y) ![X, Y] = ev₀ (A y) ![Y, X] := by
    by_cases hy : y = x
    · revert X Y; rw [hy]; intro X Y; simp only [A, sliceAt3_self]
      rw [show Fin.snoc ![X, Y] Z = ![X, Y, Z] from by ext i; fin_cases i <;> rfl,
        show Fin.snoc ![Y, X] Z = ![Y, X, Z] from by ext i; fin_cases i <;> rfl]
      exact hDsymm x X Y Z
    · simp only [A, sliceAt3_ne D hy Z, evZero]
  have hA0 := (kulkarniNomizuTensor0_metricField_eq_zero_iff g hdim hAsymm).mp
    (tensorField0_ext fun y w ↦ by
      rw [Pi.zero_apply, evZero]; by_cases hy : y = x
      · revert w; rw [hy]; intro w
        have hz := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc w Z)) hkn
        rw [Pi.zero_apply, evZero, evalCovTensor0_kulkarniNomizuHigher] at hz
        rw [evalCovTensor0_kulkarniNomizuTensor0, sliceAt3_pair D x Z w 0 3,
          sliceAt3_pair D x Z w 1 2, sliceAt3_pair D x Z w 0 2, sliceAt3_pair D x Z w 1 3]
        exact hz
      · simp only [evalCovTensor0_kulkarniNomizuTensor0, A, sliceAt3_ne D hy Z, evZero]; ring)
  simpa only [A, sliceAt3_self, Pi.zero_apply, evZero,
    show Fin.snoc ![v 0, v 1] Z = v from by ext i; fin_cases i <;> rfl] using
    congrArg (fun T ↦ ev₀ (T x) ![v 0, v 1]) hA0
private theorem eq_zero_of_wedgeHigherField_eq_zero (g : Met) (hdim : 2 ≤ Module.finrank ℝ E)
    {D : TF0 3} (hw : wedgeHigherField g D = 0) : D = 0 := tensorField0_ext fun x v ↦ by
  rw [Pi.zero_apply, evZero]; let Z := v 2; let A := sliceAt3 D x Z
  have hA0 := (wedgeTensor04_eq_zero_iff g hdim A).mp (tensorField0_ext fun y w ↦ by
    rw [Pi.zero_apply, evZero]; by_cases hy : y = x
    · revert w; rw [hy]; intro w
      have hz := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc w Z)) hw
      rw [Pi.zero_apply, evZero, evalCovTensor0_wedgeHigherField] at hz
      rw [evalCovTensor0_wedgeTensor04, sliceAt3_pair D x Z w 1 2, sliceAt3_pair D x Z w 0 2]
      exact hz
    · simp only [evalCovTensor0_wedgeTensor04, A, sliceAt3_ne D hy Z, evZero]; ring)
  simpa only [A, sliceAt3_self, Pi.zero_apply, evZero,
    show Fin.snoc ![v 0, v 1] Z = v from by ext i; fin_cases i <;> rfl] using
    congrArg (fun T ↦ ev₀ (T x) ![v 0, v 1]) hA0
end
omit [T2Space M] in
private theorem sub_oneForm_cons_eval (B : TF0 2) (π₁ : SmF1) (g : Met) (x : M) (w : Fin 5 → TS x)
    (r s : Fin 5) : ev₀ ((cdF g B - TP π₁ B) x) (Fin.cons (w r) (Fin.cons (w s)
      fun j : Fin 1 ↦ w ⟨j.1 + 4, by omega⟩)) =
      ev₀ (cov₀ g 2 B x (w (Fin.last 4))) ![w r, w s] -
        π₁.1 x ![w (Fin.last 4)] * ev₀ (B x) ![w r, w s] := by
  rw [Pi.sub_apply, evSub, evCD, evTP]
  have hi : Fin.init (Fin.cons (w r) (Fin.cons (w s)
      fun j : Fin 1 ↦ w ⟨j.1 + 4, by omega⟩) : Fin 3 → TS x) = ![w r, w s] := by
    ext i; fin_cases i <;> rfl
  rw [hi]; rfl
private theorem covDeriv_sub_oneForm_eq_zero_of_kulkarniNomizu (g : Met)
    (hdim : 3 ≤ Module.finrank ℝ E) {T : TF0 4} (hT : SmT T) {B : TF0 2} (hB : SmT B)
    (hBs : ∀ (x : M) (X Y : TS x), ev₀ (B x) ![X, Y] = ev₀ (B x) ![Y, X])
    {π₁ Φ₁ Ψ₁ Θ₁ : SmF1} (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) (hTsgk : IsTensorSGKWith g T π₁ Φ₁ Ψ₁ Θ₁)
    {c : ℝ} (hc : c ≠ 0) (hTR : T - RiemF g = c • KN (MetF g) B) : cdF g B - TP π₁ B = 0 := by
  have hs := (isTensorRecurrentWith_sub_riemannField_iff_of_isSGKWith g hT h).mpr hTsgk
  rw [isTensorRecurrentWith_def] at hs
  refine eq_zero_of_kulkarniNomizuHigher_metricField_eq_zero g hdim (tensorField0_ext fun x w ↦ ?_)
    (covDeriv_sub_oneForm_symm g hB π₁ hBs)
  rw [Pi.zero_apply, evZero, evalCovTensor0_kulkarniNomizuHigher]
  have hx := congrArg (fun S ↦ ev₀ (S x) w) hs
  rw [hTR, evCD, evCovConstSmul g c ((smMet g).kulkarniNomizuTensor0 hB),
    covTensor0_kulkarniNomizuTensor0 g (smMet g) hB, covTensor0_metricField, evTP, Pi.smul_apply,
    evSmul, evalCovTensor0_kulkarniNomizuTensor0] at hx
  have hk0 : kulkarniNomizu (bilinFormOfTensor02 (0 : CovTensor0 I M 2 x))
      (bilinFormOfTensor02 (B x)) (Fin.init w 0) (Fin.init w 1) (Fin.init w 2) (Fin.init w 3) =
      0 := by simp [kulkarniNomizu_apply]
  have hi0 : Fin.init w 0 = w 0 := rfl; have hi1 : Fin.init w 1 = w 1 := rfl
  have hi2 : Fin.init w 2 = w 2 := rfl; have hi3 : Fin.init w 3 = w 3 := rfl
  rw [hk0, zero_add, kulkarniNomizu_apply, hi0, hi1, hi2, hi3] at hx
  simp only [bilinFormOfTensor02_apply] at hx
  rw [sub_oneForm_cons_eval B π₁ g x w 1 2, sub_oneForm_cons_eval B π₁ g x w 0 3,
    sub_oneForm_cons_eval B π₁ g x w 1 3, sub_oneForm_cons_eval B π₁ g x w 0 2]
  refine (mul_eq_zero.mp ?_).resolve_left hc; linear_combination hx
private theorem isRicciGeneralizedRecurrent_zero_of_ricciRecurrent (g : Met) {π₁ : SmF1}
    (hS : IsRicciRecurrentWith g π₁) : IsRicciGeneralizedRecurrentWith g π₁ 0 := by
  rw [isRicciRecurrentWith_def, isTensorRecurrentWith_def] at hS
  rw [isRicciGeneralizedRecurrentWith_def, isTensorGeneralizedRecurrentWith_def,
    oneFormTensorProd_zero_left, add_zero]; exact hS

/-- Corollary 3.1(i) (`main.tex:347–349, 354–356`): for `n ≥ 3`, an `SGK_n`
manifold with `(Π, Φ, Ψ, Θ)` is `C-SGK_n` with the same `(Π, Φ, Ψ, Θ)` iff it is Ricci recurrent
with `Π`. -/
theorem isTensorSGKWith_conformalCurvature_iff_isRicciRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    IsTensorSGKWith g (conformalCurvature g) π₁ Φ₁ Ψ₁ Θ₁ ↔ IsRicciRecurrentWith g π₁ := by
  refine ⟨fun hC ↦ ?_, fun hS ↦ ?_⟩
  · let n : ℝ := Module.finrank ℝ E; have h3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim
    have hn1 : n - 1 ≠ 0 := by linarith
    have hn2 : n - 2 ≠ 0 := by linarith
    let f : M → ℝ := fun x ↦ sCurv g x / (2 * (n - 1)); have hf : CMD f := (cmdK g).div_const _
    let B : TF0 2 := RicF g - f • MetF g; have hB : SmT B := (smRic g).sub ((smMet g).smul hf)
    have hBsymm (x : M) (X Y : TS x) : ev₀ (B x) ![X, Y] = ev₀ (B x) ![Y, X] := by
      simp only [B, Pi.sub_apply, Pi.smul_apply', evSub, evSmul]
      rw [evalCovTensor0_ricciField_swap g x X Y, evalCovTensor0_metricField_swap g x X Y]
    have hCR : conformalCurvature g - RiemF g = (-((n - 2)⁻¹ : ℝ)) • KN (MetF g) B := by
      rw [conformalCurvature_def]; refine tensorField0_ext fun _ _ ↦ ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.smul_apply, evSub, evAdd, evSmul,
        evalCovTensor0_kulkarniNomizuTensor0, B, f, div_eq_mul_inv, mul_inv_rev]
      dsimp only [n]; ring
    have hD0 := covDeriv_sub_oneForm_eq_zero_of_kulkarniNomizu g hdim
      (isSmoothTensorField0_conformalCurvature g) hB hBsymm h hC (neg_ne_zero.mpr (inv_ne_zero hn2))
      hCR
    let ω₁ : SmF1 := scalarDiffForm (sCurv g) (cmdK g) - smulOneForm (sCurv g) (cmdK g) π₁
    have hSdiff (x : M) (Z : TS x) (u : Fin 2 → TS x) : ev₀ (cov₀ g 2 (RicF g) x Z) u -
        π₁.1 x ![Z] * ev₀ (RicF g x) u = ((2 * (n - 1))⁻¹ * ω₁.1 x ![Z]) * ev₀ (MetF g x) u := by
      have hx := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc u Z)) hD0
      rw [Pi.sub_apply, evSub, evCD, evTP, Fin.snoc_last, Fin.init_snoc, Pi.zero_apply, evZero]
        at hx
      rw [show B = RicF g - f • MetF g from rfl, evCovSub g (smRic g) ((smMet g).smul hf),
        evCovSmul g hf (smMet g), covTensor0_metricField, evZero, mul_zero, add_zero, Pi.sub_apply,
        Pi.smul_apply', evSub, evSmul, mvfderiv_scalarCurv_div g (2 * (n - 1)) x Z] at hx
      simp only [ω₁, sf_sub, scalarDiffForm_apply, smulOneForm_apply]; dsimp only [f] at hx
      linear_combination hx
    have hω0 (x : M) (Z : TS x) : ω₁.1 x ![Z] = 0 := by
      have hbil : bilinFormOfTensor02 (cov₀ g 2 (RicF g) x Z) - (π₁.1 x ![Z]) •
          bilinFormOfTensor02 (RicF g x) =
          ((2 * (n - 1))⁻¹ * ω₁.1 x ![Z]) • bilinFormOfTensor02 (MetF g x) := by
        ext X Y; simp only [LinearMap.BilinForm.sub_apply, LinearMap.smul_apply,
          bilinFormOfTensor02_apply, smul_eq_mul]; exact hSdiff x Z ![X, Y]
      have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbil
      rw [metricTrace_sub, metricTrace_smul, metricTrace_smul, ← traceTensor02_apply,
        traceTensor02_ricciField, ← traceTensor02_apply, traceTensor02_metricField,
        ← mvfderiv_traceTensor02_eq g (smRic g) x Z, traceTensor02_ricciField] at htr
      have hωeq : ω₁.1 x ![Z] = (2 * (n - 1))⁻¹ * ω₁.1 x ![Z] * n := by
        dsimp only [ω₁, n] at *; rw [sf_sub, scalarDiffForm_apply, smulOneForm_apply] at htr ⊢
        linarith [htr]
      have hid : (n - 2) / (2 * (n - 1)) * ω₁.1 x ![Z] =
          ω₁.1 x ![Z] - (2 * (n - 1))⁻¹ * ω₁.1 x ![Z] * n := by field_simp; ring
      exact (mul_eq_zero.mp (by rw [hid, ← hωeq, sub_self])).resolve_left
        (div_ne_zero hn2 (by linarith))
    rw [isRicciRecurrentWith_def, isTensorRecurrentWith_def]; refine tensorField0_ext fun x v ↦ ?_
    have hs := hSdiff x (v (Fin.last 2)) (Fin.init v)
    rw [hω0, mul_zero, zero_mul, sub_eq_zero] at hs; simpa only [evCD, evTP] using hs
  · have h0 : smulOneForm (sCurv g) (cmdK g) (0 : SmF1) = 0 :=
      smoothForm_one_ext fun x X ↦ by rw [smulOneForm_apply, sf_zero, mul_zero]
    simpa only [sub_self, smul_zero, sub_zero, h0, add_zero] using
      isTensorSGKWith_conformalCurvature_of_isRicciGeneralizedRecurrentWith g hdim
        (isRicciGeneralizedRecurrent_zero_of_ricciRecurrent g hS) h

/-- Corollary 3.1(ii) (`main.tex:347, 350, 357`): for `n ≥ 3`, an `SGK_n`
manifold with `(Π, Φ, Ψ, Θ)` is `P-SGK_n` with `(Π, Φ, Ψ, Θ)` iff it is Ricci recurrent with
`Π`. -/
theorem isTensorSGKWith_projectiveCurvature_iff_isRicciRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    IsTensorSGKWith g (projectiveCurvature g) π₁ Φ₁ Ψ₁ Θ₁ ↔ IsRicciRecurrentWith g π₁ := by
  refine ⟨fun hP ↦ ?_, fun hS ↦ ?_⟩
  · have hsub := (isTensorRecurrentWith_sub_riemannField_iff_of_isSGKWith g
      (isSmoothTensorField0_projectiveCurvature g) h).mpr hP
    rw [isTensorRecurrentWith_def] at hsub
    let n : ℝ := Module.finrank ℝ E; have h3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim
    have hPR : projectiveCurvature g - RiemF g = (-((n - 1)⁻¹ : ℝ)) • wedgeTensor04 g (RicF g) := by
      rw [projectiveCurvature_def]; refine tensorField0_ext fun _ _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, evSub, evSmul]; dsimp only [n]; ring
    have hw : wedgeHigherField g (cdF g (RicF g) - TP π₁ (RicF g)) = 0 :=
      tensorField0_ext fun x w ↦ by
        rw [Pi.zero_apply, evZero, evalCovTensor0_wedgeHigherField]
        have hx := congrArg (fun T ↦ ev₀ (T x) w) hsub
        rw [hPR, evCD, evCovConstSmul g _ ((smRic g).wedgeTensor04 g),
          eval_covTensor0_wedgeTensor04 g (smRic g), evTP, Pi.smul_apply, evSmul,
          evalCovTensor0_wedgeTensor04] at hx
        have hi0 : Fin.init w 0 = w 0 := rfl; have hi1 : Fin.init w 1 = w 1 := rfl
        have hi2 : Fin.init w 2 = w 2 := rfl; have hi3 : Fin.init w 3 = w 3 := rfl
        rw [hi0, hi1, hi2, hi3] at hx
        rw [sub_oneForm_cons_eval (RicF g) π₁ g x w 1 2,
          sub_oneForm_cons_eval (RicF g) π₁ g x w 0 2]
        have hne : -((n - 1)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by linarith))
        refine (mul_eq_zero.mp (?_ : -((n - 1)⁻¹ : ℝ) * _ = 0)).resolve_left hne
        linear_combination hx
    rw [isRicciRecurrentWith_def, isTensorRecurrentWith_def]
    exact sub_eq_zero.mp (eq_zero_of_wedgeHigherField_eq_zero g (by omega) hw)
  · simpa only [smul_zero, sub_zero] using
      isTensorSGKWith_projectiveCurvature_of_isRicciGeneralizedRecurrentWith g hdim
        (isRicciGeneralizedRecurrent_zero_of_ricciRecurrent g hS) h rfl

/-- Corollary 3.1(iii) (`main.tex:347, 351, 358`): for `n ≥ 3`, an `SGK_n`
manifold with `(Π, Φ, Ψ, Θ)` is `W-SGK_n` with `(Π, Φ, Ψ, Θ)` iff `dκ = κ Π`. -/
theorem isTensorSGKWith_concircularCurvature_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    IsTensorSGKWith g (concircularCurvature g) π₁ Φ₁ Ψ₁ Θ₁ ↔
      scalarDiffForm (scalarCurv g) (contMDiff_scalarCurv g) =
        smulOneForm (scalarCurv g) (contMDiff_scalarCurv g) π₁ := by
  rw [← isTensorRecurrentWith_sub_riemannField_iff_of_isSGKWith g
    (isSmoothTensorField0_concircularCurvature g) h]
  let n : ℝ := Module.finrank ℝ E; have h3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim
  let c : ℝ := 2 * n * (n - 1); let f : M → ℝ := fun x ↦ sCurv g x / c
  have hf : CMD f := (cmdK g).div_const c; have hMM := (smMet g).kulkarniNomizuTensor0 (smMet g)
  have hWR : concircularCurvature g - RiemF g = -(f • KN (MetF g) (MetF g)) := by
    rw [concircularCurvature_def]; refine tensorField0_ext fun _ _ ↦ ?_
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply', evSub, evalCovTensor0_neg, evSmul, f, c]
    dsimp only [n]; ring
  have hc_pos : 0 < c := mul_pos (mul_pos zero_lt_two (by linarith)) (by linarith)
  have hrec_iff : IsTensorRecurrentWith g (concircularCurvature g - RiemF g) π₁ ↔
      ∀ (x : M) (Z : TS x) (v : Fin 4 → TS x),
        mvfderiv I f x Z * ev₀ (KN (MetF g) (MetF g) x) v =
          f x * π₁.1 x ![Z] * ev₀ (KN (MetF g) (MetF g) x) v := by
    rw [isTensorRecurrentWith_def]
    refine ⟨fun heq x Z v ↦ ?_, fun hall ↦ tensorField0_ext fun x w ↦ ?_⟩
    · have hx := congrArg (fun T ↦ ev₀ (T x) (Fin.snoc v Z)) heq
      rw [hWR, evCD, evCovNeg g (hMM.smul hf), evCovSmul g hf hMM,
        covTensor0_kulkarniNomizu_metric_metric, mul_zero, add_zero, evTP, Fin.snoc_last,
        Fin.init_snoc, Pi.neg_apply, evalCovTensor0_neg, Pi.smul_apply', evSmul] at hx
      linarith
    · rw [hWR, evCD, evCovNeg g (hMM.smul hf), evCovSmul g hf hMM,
        covTensor0_kulkarniNomizu_metric_metric, mul_zero, add_zero, evTP, Pi.neg_apply,
        evalCovTensor0_neg, Pi.smul_apply', evSmul]
      linarith [hall x (w (Fin.last 4)) (Fin.init w)]
  rw [hrec_iff]; refine ⟨fun heq ↦ ?_, fun heq x Z v ↦ ?_⟩
  · have hgg_nz (x : M) : ∃ v : Fin 4 → TS x, ev₀ (KN (MetF g) (MetF g) x) v ≠ 0 := by
      by_contra hcon; push Not at hcon
      have hc := congrArg (fun T ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (bilinFormOfTensor02 (T x))) (contractTensor04_metric_wedge_metric g)
      have hct0 : contractTensor04 g (KN (MetF g) (MetF g)) x = 0 := covTensor0_ext fun u ↦ by
        rw [evalCovTensor0_contractTensor04_eq_sum_dualBasis g _ x (Module.finBasis ℝ _), evZero]
        exact Finset.sum_eq_zero fun _ _ ↦ hcon _
      rw [hct0, show bilinFormOfTensor02 (0 : CovTensor0 I M 2 x) = 0 from by ext X Y; simp,
        metricTrace_zero, show bilinFormOfTensor02 (((2 * (n - 1)) • MetF g) x) =
          (2 * (n - 1)) • bilinFormOfTensor02 (MetF g x) from by ext X Y; simp,
        metricTrace_smul, ← traceTensor02_apply, traceTensor02_metricField] at hc
      exact absurd hc.symm (ne_of_gt (mul_pos (mul_pos zero_lt_two (by linarith)) (by linarith)))
    refine smoothForm_one_ext fun x Z ↦ ?_; obtain ⟨w, hw⟩ := hgg_nz x
    have hx := heq x Z w; rw [← sub_eq_zero, ← sub_mul] at hx
    have hcoeff := (mul_eq_zero.mp hx).resolve_right hw
    rw [mvfderiv_scalarCurv_div g c x Z, show f x = sCurv g x * c⁻¹ from div_eq_mul_inv _ _]
      at hcoeff
    have h0 := (mul_eq_zero.mp (by linarith [hcoeff] :
      c⁻¹ * (mvfderiv I (sCurv g) x Z - sCurv g x * π₁.1 x ![Z]) = 0)).resolve_left
      (inv_ne_zero hc_pos.ne')
    simp only [scalarDiffForm_apply, smulOneForm_apply]; linarith
  · have hκ := congrArg (fun (α : SmF1) ↦ α.1 x ![Z]) heq
    simp only [scalarDiffForm_apply, smulOneForm_apply] at hκ
    rw [mvfderiv_scalarCurv_div g c x Z, hκ]; dsimp only [f]; ring

/-- Corollary 3.1(iv) (`main.tex:347, 352, 358`): for `n ≥ 3`, an `SGK_n`
manifold with `(Π, Φ, Ψ, Θ)` is `K-SGK_n` with `(Π, Φ, Ψ, Θ)` iff it is Ricci recurrent with
`Π`. -/
theorem isTensorSGKWith_conharmonicCurvature_iff_isRicciRecurrentWith
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : 3 ≤ Module.finrank ℝ E) {π₁ Φ₁ Ψ₁ Θ₁ : SmoothForm I M ℝ 1}
    (h : IsSGKWith g π₁ Φ₁ Ψ₁ Θ₁) :
    IsTensorSGKWith g (conharmonicCurvature g) π₁ Φ₁ Ψ₁ Θ₁ ↔ IsRicciRecurrentWith g π₁ := by
  refine ⟨fun hK ↦ ?_, fun hS ↦ ?_⟩
  · let n : ℝ := Module.finrank ℝ E; have h3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hdim
    have hKR : conharmonicCurvature g - RiemF g = (-((n - 2)⁻¹ : ℝ)) • KN (MetF g) (RicF g) := by
      rw [conharmonicCurvature_def]; refine tensorField0_ext fun _ _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, evSub, evSmul]; dsimp only [n]; ring
    rw [isRicciRecurrentWith_def, isTensorRecurrentWith_def]
    exact sub_eq_zero.mp (covDeriv_sub_oneForm_eq_zero_of_kulkarniNomizu g hdim
      (isSmoothTensorField0_conharmonicCurvature g) (smRic g) (evalCovTensor0_ricciField_swap g)
      h hK (neg_ne_zero.mpr (inv_ne_zero (by linarith))) hKR)
  · simpa only [sub_self, smul_zero, sub_zero] using
      isTensorSGKWith_conharmonicCurvature_of_isRicciGeneralizedRecurrentWith g hdim
        (isRicciGeneralizedRecurrent_zero_of_ricciRecurrent g hS) h

end Section3Theorems

end

end Papers.arxiv_1504_02535
