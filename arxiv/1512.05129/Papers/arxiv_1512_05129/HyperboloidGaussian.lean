module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Q. An, D. V. Cuong, N. T. M. Duyen,
   D. T. Hieu, T. L. Nam, "On entire $f$-maximal graphs in the Lorentzian product $\Bbb
   G^n\times\Bbb R_1$", arXiv:1512.05129, https://arxiv.org/abs/1512.05129. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_1512_05129.LorentzianCalibration
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Upper Hyperboloids $H_r^+$, Gaussian Probability Volume, and Hyperplane Classification

Formalizes the upper hyperboloids $H_r^+ \subset \mathbb{R}^{n+1}_1$ (viewed both as Lorentzian
spheres $\{p : \langle p, p \rangle = -r^2, t > 0\}$ and as spacelike graphs
$g_r(x) = \sqrt{\|x\|^2 + r^2}$), the normalized Gaussian $f$-volume of $\mathbb{G}^n$
($\mathrm{Vol}_f(\mathbb{G}^n) = 1$), the limit $\lim_{r \to \infty} \mathrm{Vol}_f(H_r^+) = 1$,
Gaussian boundary sphere decay $e^{-R^2/2} \sqrt{R^2 + r^2} \mathrm{Vol}(S^{n-1}_R) \to 0$, and
the hyperplane vs. constant characterization needed for Theorem 4 (`IsHorizontalHyperplane` vs.
`IsSpacelikeAffineHyperplane`, and a tilted non-$f$-maximal spacelike hyperplane witness).

## Main declarations

- `hyperboloidHeight`, `upperHyperboloid`, `mem_upperHyperboloid_iff_eq_graphImmersion`.
- `fVolumeGraph_gaussSpace_eq_one`, `fVolumeGraph_gaussProduct_le_one`,
  `fVolumeGraph_hyperboloid_eq`, `tendsto_fVolumeGraph_hyperboloid_atTop`.
- `tendsto_gaussBoundary_decay` (sphere boundary decay from the proof of Lemma 2).
- `IsHorizontalHyperplane`, `IsSpacelikeAffineHyperplane`,
  `tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal` (counterexample for the literal
  wording of Theorem 4 regarding non-horizontal spacelike hyperplanes).

## Source correspondence

- `BP_in_Lorentzian__product_revise2.tex`:
  - Section 3, p. 5 (lines 192–194): $H_r^+$ definition (`upperHyperboloid`, `hyperboloidHeight`,
    `mem_upperHyperboloid_iff_eq_graphImmersion`).
  - Section 3, p. 6 (lines 221–232): boundary sphere decay in Lemma 2
    (`tendsto_gaussBoundary_decay`).
  - Section 3, p. 6 (lines 238–254): $\mathrm{Vol}_f(\mathbb{G}^n) = 1$,
    $\lim_{r \to \infty} \mathrm{Vol}_f(H_r^+) = 1$, and hyperplane wording in Theorem 4.

## Formalization notes

- Section 3, Theorem 4 (line 239) paraphrases "$u$ is constant" as "i.e., $\Sigma$ is a spacelike
  hyperplane". In $\mathbb{G}^n \times \mathbb{R}_1$, tilted spacelike affine hyperplanes
  $u(x) = \langle a, x\rangle + c$ with $0 < \|a\| < 1$ have gradient bounded away from $1$ yet
  are not $f$-maximal (`tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal`).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1512_05129

section UpperHyperboloid
variable {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- Height function $g_r(x) = \sqrt{\|x\|^2 + r^2}$ defining the upper hyperboloid $H_r^+$. -/
noncomputable def hyperboloidHeight : ℝ := √(‖x‖ ^ 2 + r ^ 2)
/-- Unfolding identity for `hyperboloidHeight`. -/
theorem hyperboloidHeight_def :
    hyperboloidHeight r = fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2 + r ^ 2) := by rfl
/-- Pointwise evaluation of `hyperboloidHeight`. -/
@[simp, grind =] theorem hyperboloidHeight_apply :
    hyperboloidHeight r x = √(‖x‖ ^ 2 + r ^ 2) := by rfl

/-- Upper hyperboloid $H_r^+ = \{(x, t) \in \mathbb{R}^{n+1}_1 : \langle (x,t),(x,t)\rangle =
-r^2,\; t > 0\}$. -/
def upperHyperboloid : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {p | lorentzInner p p = -(r ^ 2) ∧ 0 < timeCoord p}
/-- Unfolding identity for `upperHyperboloid`. -/
theorem upperHyperboloid_def : upperHyperboloid (n := n) r =
    {p | lorentzInner p p = -(r ^ 2) ∧ 0 < timeCoord p} := by rfl

/-- Membership characterization: for $r > 0$, $p \in H_r^+$ iff $p$ lies on the graph of
`hyperboloidHeight r`. -/
theorem mem_upperHyperboloid_iff_eq_graphImmersion {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    p ∈ upperHyperboloid (n := n) r ↔ p = TauCeti.graphImmersion (hyperboloidHeight r)
      (spatialProj p) := by
  rw [upperHyperboloid_def, mem_ofPred_eq, ← mkSpacetime_eq_graphImmersion,
    hyperboloidHeight_apply]
  constructor
  · rintro ⟨hsq, ht⟩
    have hsq' : ‖spatialProj p‖ ^ 2 - timeCoord p * timeCoord p = -(r ^ 2) := by
      have hp := hsq
      rw [← mkSpacetime_spatialProj_timeCoord p, lorentzInner_mkSpacetime,
        real_inner_self_eq_norm_sq] at hp
      exact hp
    have htsq : timeCoord p ^ 2 = ‖spatialProj p‖ ^ 2 + r ^ 2 := by linarith
    have ht_eq : timeCoord p = √(‖spatialProj p‖ ^ 2 + r ^ 2) := by
      rw [← htsq, Real.sqrt_sq ht.le]
    conv_lhs => rw [← mkSpacetime_spatialProj_timeCoord p, ht_eq]
  · intro heq
    have ht_eq : timeCoord p = √(‖spatialProj p‖ ^ 2 + r ^ 2) := by
      have h := congrArg timeCoord heq
      simpa using h
    have hpos : 0 < ‖spatialProj p‖ ^ 2 + r ^ 2 := by positivity
    have hsq_p : lorentzInner p p = -(r ^ 2) := by
      conv_lhs => rw [← mkSpacetime_spatialProj_timeCoord p]
      rw [lorentzInner_mkSpacetime, real_inner_self_eq_norm_sq, ht_eq, ← sq,
        Real.sq_sqrt hpos.le]
      ring
    exact ⟨hsq_p, ht_eq ▸ Real.sqrt_pos.mpr hpos⟩

/-- Smoothness of `hyperboloidHeight r` for $r > 0$. -/
theorem contDiff_hyperboloidHeight {r : ℝ} (hr : 0 < r) {k : WithTop ℕ∞} :
    ContDiff ℝ k (hyperboloidHeight (n := n) r) := by
  have heq : hyperboloidHeight (n := n) r = fun y ↦ √(⟪y, y⟫_ℝ + r ^ 2) := by
    ext y; rw [hyperboloidHeight_apply, real_inner_self_eq_norm_sq]
  rw [heq]
  refine ((contDiff_id.inner ℝ contDiff_id).add contDiff_const).sqrt fun y ↦ ?_
  rw [real_inner_self_eq_norm_sq]
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hr.ne')).ne'

/-- Gradient formula $\nabla g_r(x) = \frac{1}{\sqrt{\|x\|^2 + r^2}} x$ for $r > 0$. -/
theorem gradient_hyperboloidHeight {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (hyperboloidHeight r) x = (√(‖x‖ ^ 2 + r ^ 2))⁻¹ • x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + r ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + r ^ 2) =
        fun y ↦ ⟪y, y⟫_ℝ + r ^ 2 := by
      ext y; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    refine (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).add
      (hasFDerivAt_const (r ^ 2) x)).congr_fderiv ?_
    ext v; simp [real_inner_comm, two_mul]
  have hpos : 0 < ‖x‖ ^ 2 + r ^ 2 := by positivity
  have hrad := hnorm.sqrt hpos.ne'
  refine ext_inner_right ℝ fun v ↦ ?_
  have hfn : hyperboloidHeight (n := n) r = fun y ↦ √(‖y‖ ^ 2 + r ^ 2) := rfl
  rw [hfn, inner_gradient_left, hrad.fderiv, _root_.smul_apply, _root_.smul_apply,
    innerSL_apply_apply, real_inner_smul_left]
  simp only [smul_eq_mul]; ring

/-- Explicit volume factor $\sqrt{1 - \|\nabla g_r(x)\|^2} = \frac{r}{\sqrt{\|x\|^2 + r^2}}$
for the upper hyperboloid $H_r^+$ ($r > 0$). -/
theorem lorentzGraphFactor_hyperboloidHeight {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    lorentzGraphFactor (hyperboloidHeight r) x = r / √(‖x‖ ^ 2 + r ^ 2) := by
  have hpos : 0 < ‖x‖ ^ 2 + r ^ 2 := by positivity
  have hspos : 0 < √(‖x‖ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr hpos
  rw [lorentzGraphFactor_apply, gradient_hyperboloidHeight hr, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hspos, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  have hcalc : 1 - (‖x‖ ^ 2 + r ^ 2)⁻¹ * ‖x‖ ^ 2 = r ^ 2 / (‖x‖ ^ 2 + r ^ 2) := by
    field_simp [hpos.ne']; ring
  rw [hcalc, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]

/-- For every $r > 0$, `hyperboloidHeight r` defines an entire spacelike graph in
$\mathbb{R}^{n+1}_1$. -/
theorem isSpacelikeGraph_hyperboloidHeight {r : ℝ} (hr : 0 < r) :
    IsSpacelikeGraph (hyperboloidHeight (n := n) r) := by
  rw [isSpacelikeGraph_iff]
  intro x
  have hpos : 0 < ‖x‖ ^ 2 + r ^ 2 := by positivity
  have hspos : 0 < √(‖x‖ ^ 2 + r ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm_sq : ‖∇ (hyperboloidHeight r) x‖ ^ 2 = ‖x‖ ^ 2 / (‖x‖ ^ 2 + r ^ 2) := by
    rw [gradient_hyperboloidHeight hr, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hspos,
      mul_pow, inv_pow, Real.sq_sqrt hpos.le]
    ring
  have hlt : ‖∇ (hyperboloidHeight r) x‖ ^ 2 < 1 := by
    rw [hnorm_sq, div_lt_one hpos]
    linarith [sq_pos_iff.mpr hr.ne']
  nlinarith [norm_nonneg (∇ (hyperboloidHeight r) x)]

end UpperHyperboloid

section GaussianVolumeAndLimit
variable {n : ℕ}

/-- Probability density normalization of Gauss space: $\mathrm{Vol}_f(\mathbb{G}^n) =
\int_{\mathbb{R}^n} e^{-f(x)}\,dx = 1$. -/
theorem fVolumeGraph_gaussSpace_eq_one :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-gaussSpacePotential x) = 1 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gaussSpacePotential x)) =
      fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
    funext exp_neg_gaussSpacePotential_eq_rpow_mul
  have hstd := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n)
  have hprob : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) Set.univ = 1 :=
    measure_univ
  rw [hstd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) :=
    measurable_const.mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)).measurable
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := fun x ↦ by positivity
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) = 1 := by
    simpa [Fintype.card_fin] using hprob
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hnonneg _)]
    rw [hlint]
    exact ENNReal.one_lt_top
  rw [heq]
  have hofReal : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n),
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg hnonneg) zero_le_one).mp hofReal

/-- Integrability of $e^{-f(x)}$ on $\mathbb{R}^n$. -/
theorem integrable_exp_neg_gaussSpacePotential :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gaussSpacePotential x)) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gaussSpacePotential x)) =
      fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) :=
    funext exp_neg_gaussSpacePotential_eq_rpow_mul
  have hstd := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n)
  have hprob : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) Set.univ = 1 :=
    measure_univ
  rw [hstd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := fun x ↦ by positivity
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) = 1 := by
    simpa [Fintype.card_fin] using hprob
  rw [heq]
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (hnonneg _)]
  rw [hlint]
  exact ENNReal.one_lt_top

/-- For any graph $u$ in $\mathbb{G}^n \times \mathbb{R}_1$ whose weighted volume integrand is
a.e. strongly measurable, $\mathrm{Vol}_f(\Sigma_u) \le \mathrm{Vol}_f(\mathbb{G}^n) = 1$. -/
theorem fVolumeGraph_gaussProduct_le_one {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_meas : AEStronglyMeasurable (fun x ↦ Real.exp (-gaussSpacePotential x) *
      lorentzGraphFactor u x) volume) :
    fVolumeGraph gaussProductPotential u ≤ 1 := by
  rw [fVolumeGraph_def, ← fVolumeGraph_gaussSpace_eq_one (n := n)]
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) * lorentzGraphFactor u x ≤
        Real.exp (-gaussSpacePotential x) := by
    rw [gaussProductPotential_apply, spatialProj_graphImmersion]
    exact mul_le_of_le_one_right (exp_neg_gaussSpacePotential_pos x).le
      (lorentzGraphFactor_le_one u x)
  have hint_lhs : Integrable (fun x ↦
      Real.exp (-gaussProductPotential (TauCeti.graphImmersion u x)) *
        lorentzGraphFactor u x) volume := by
    refine integrable_exp_neg_gaussSpacePotential.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · simpa [gaussProductPotential_apply, spatialProj_graphImmersion] using hu_meas
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (lorentzGraphFactor_nonneg u x))]
      exact hpt x
  exact integral_mono hint_lhs integrable_exp_neg_gaussSpacePotential hpt

/-- Explicit integral formula for the Gaussian $f$-volume of $H_r^+$:
$\mathrm{Vol}_f(H_r^+) = \int_{\mathbb{R}^n} e^{-f(x)} \sqrt{\frac{r^2}{\|x\|^2 + r^2}}\,dx$. -/
theorem fVolumeGraph_hyperboloid_eq {r : ℝ} (hr : 0 < r) :
    fVolumeGraph gaussProductPotential (hyperboloidHeight (n := n) r) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Real.exp (-gaussSpacePotential x) * (r / √(‖x‖ ^ 2 + r ^ 2)) := by
  rw [fVolumeGraph_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gaussProductPotential_apply, spatialProj_graphImmersion,
    lorentzGraphFactor_hyperboloidHeight hr]

/-- Integrability of the hyperboloid $f$-volume integrand for $r > 0$. -/
theorem integrable_fVolumeGraph_hyperboloid {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gaussSpacePotential x) * (r / √(‖x‖ ^ 2 + r ^ 2))) volume := by
  refine integrable_exp_neg_gaussSpacePotential.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · have hpos : ∀ y : EuclideanSpace ℝ (Fin n), √(‖y‖ ^ 2 + r ^ 2) ≠ 0 :=
      fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcont_f : Continuous (gaussSpacePotential (n := n)) :=
      (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous
    exact ((Real.continuous_exp.comp hcont_f.neg).mul (continuous_const.div
      ((continuous_norm.pow 2).add continuous_const).sqrt hpos)).aestronglyMeasurable
  · have hle : r / √(‖x‖ ^ 2 + r ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      have : r = √(r ^ 2) := (Real.sqrt_sq hr.le).symm
      conv_lhs => rw [this]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg hr.le (Real.sqrt_nonneg _)))]
    exact mul_le_of_le_one_right (exp_neg_gaussSpacePotential_pos x).le hle

/-- **Limit of the hyperboloid $f$-volume**:
$\lim_{r \to +\infty} \mathrm{Vol}_f(H_r^+) = 1$. -/
theorem tendsto_fVolumeGraph_hyperboloid_atTop :
    Tendsto (fun r : ℝ ↦ fVolumeGraph gaussProductPotential (hyperboloidHeight (n := n) r))
      atTop (𝓝 1) := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun r x ↦
    Real.exp (-gaussProductPotential (TauCeti.graphImmersion (hyperboloidHeight r) x)) *
      lorentzGraphFactor (hyperboloidHeight r) x
  have hF_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (F r) volume := by
    refine eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    have hcont : Continuous (F r) := by
      have heq : F r = fun x ↦ Real.exp (-gaussSpacePotential x) * (r / √(‖x‖ ^ 2 + r ^ 2)) := by
        ext x
        dsimp only [F]
        rw [gaussProductPotential_apply, spatialProj_graphImmersion,
          lorentzGraphFactor_hyperboloidHeight hrpos]
      rw [heq]
      have hpos : ∀ y : EuclideanSpace ℝ (Fin n), √(‖y‖ ^ 2 + r ^ 2) ≠ 0 :=
        fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      have hcont_f : Continuous (gaussSpacePotential (n := n)) :=
        (contDiff_gaussSpacePotential (n := n) (k := 0)).continuous
      exact (Real.continuous_exp.comp hcont_f.neg).mul
        (continuous_const.div ((continuous_norm.pow 2).add continuous_const).sqrt hpos)
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᶠ r in atTop, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖F r x‖ ≤ Real.exp (-gaussSpacePotential x) := by
    refine eventually_atTop.2 ⟨1, fun r _ ↦ ae_of_all _ fun x ↦ ?_⟩
    have hnn : 0 ≤ F r x := by
      simp only [F, gaussProductPotential_apply, spatialProj_graphImmersion]
      exact mul_nonneg (Real.exp_pos _).le (lorentzGraphFactor_nonneg _ x)
    rw [Real.norm_of_nonneg hnn]
    simp only [F, gaussProductPotential_apply, spatialProj_graphImmersion]
    exact mul_le_of_le_one_right (exp_neg_gaussSpacePotential_pos x).le
      (lorentzGraphFactor_le_one _ x)
  have hlim : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun r ↦ F r x) atTop (𝓝 (Real.exp (-gaussSpacePotential x))) := by
    refine ae_of_all _ fun x ↦ ?_
    have hev : (fun r ↦ F r x) =ᶠ[atTop]
        fun r ↦ Real.exp (-gaussSpacePotential x) * (r / √(‖x‖ ^ 2 + r ^ 2)) := by
      refine eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩
      dsimp only [F]
      rw [gaussProductPotential_apply, spatialProj_graphImmersion,
        lorentzGraphFactor_hyperboloidHeight (zero_lt_one.trans_le hr)]
    refine Tendsto.congr' hev.symm ?_
    have hdiv_lim : Tendsto (fun r : ℝ ↦ r / √(‖x‖ ^ 2 + r ^ 2)) atTop (𝓝 1) := by
      have hev1 : (fun r : ℝ ↦ r / √(‖x‖ ^ 2 + r ^ 2)) =ᶠ[atTop]
          fun r : ℝ ↦ (√(1 + (‖x‖ / r) ^ 2))⁻¹ := by
        refine eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩
        dsimp only
        have hr0 : 0 < r := zero_lt_one.trans_le hr
        have hsq : ‖x‖ ^ 2 + r ^ 2 = r ^ 2 * (1 + (‖x‖ / r) ^ 2) := by
          field_simp [hr0.ne']; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le,
          div_mul_cancel_left₀ hr0.ne', inv_eq_one_div]
      refine Tendsto.congr' hev1.symm ?_
      have h0 : Tendsto (fun r : ℝ ↦ ‖x‖ / r) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 : Tendsto (fun r : ℝ ↦ 1 + (‖x‖ / r) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
        tendsto_const_nhds.add (h0.pow 2)
      have h2 : Tendsto (fun r : ℝ ↦ (√(1 + (‖x‖ / r) ^ 2))⁻¹) atTop (𝓝 (√(1 + 0 ^ 2))⁻¹) :=
        ((Real.continuous_sqrt.tendsto _).comp h1).inv₀ (by norm_num)
      simpa using h2
    simpa using tendsto_const_nhds.mul hdiv_lim
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ Real.exp (-gaussSpacePotential x)) hF_meas hbound
    integrable_exp_neg_gaussSpacePotential hlim
  simpa [F, fVolumeGraph_def, fVolumeGraph_gaussSpace_eq_one] using hdom

end GaussianVolumeAndLimit

section BoundaryDecay
variable {n : ℕ}

/-- **Gaussian sphere boundary decay**: for any constants $C, r \in \mathbb{R}$,
$C \cdot e^{-R^2 / 2} \sqrt{R^2 + r^2} \cdot \mu_H^{n-1}(S^{n-1}_R) \to 0$ as $R \to +\infty$.
In dimension $n = 0$ this is exact (the sphere is empty for $R > 0$), and for $n \ge 1$ the
polynomial factor $R^n$ is absorbed by $e^{-R^2/2}$. -/
theorem tendsto_gaussBoundary_decay (n : ℕ) (C r : ℝ) :
    Tendsto (fun R : ℝ ↦
      C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
        (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) atTop (𝓝 0) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hev : (fun R : ℝ ↦ C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
        (μHE[0 - 1] (sphere (0 : EuclideanSpace ℝ (Fin 0)) R)).toReal) =ᶠ[atTop] fun _ ↦ 0 := by
      refine eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩
      have hne : sphere (0 : EuclideanSpace ℝ (Fin 0)) R = ∅ := by
        ext x; simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
        have hx : x = 0 := Subsingleton.elim _ _
        subst hx; rw [norm_zero]; linarith
      dsimp only
      rw [hne, measure_empty, ENNReal.toReal_zero, mul_zero]
    exact tendsto_const_nhds.congr' hev.symm
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hn
    let S₀ : ℝ := (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    have hev : (fun R : ℝ ↦
        C * Real.exp (-R ^ 2 / 2) * √(R ^ 2 + r ^ 2) *
          (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) =ᶠ[atTop]
        fun R : ℝ ↦ (C * S₀) * (R ^ n * Real.exp (-R ^ 2 / 2)) * √(1 + (r / R) ^ 2) := by
      refine eventually_atTop.2 ⟨1, fun R hR ↦ ?_⟩
      dsimp only
      have hRpos : 0 < R := zero_lt_one.trans_le hR
      have hsph := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin n)) hRpos
      rw [finrank_euclideanSpace_fin] at hsph
      have hS0 : S₀ = (↑n * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
        have hsph1 := TauCeti.euclideanHausdorffMeasure_sphere
          (0 : EuclideanSpace ℝ (Fin n)) one_pos
        rw [finrank_euclideanSpace_fin] at hsph1
        simp [S₀, hsph1]
      have htoReal : (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) R)).toReal =
          R ^ (n - 1) * S₀ := by
        rw [hsph, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hRpos.le, ← hS0,
          mul_comm]
      have hsqrt : √(R ^ 2 + r ^ 2) = R * √(1 + (r / R) ^ 2) := by
        have hsq : R ^ 2 + r ^ 2 = R ^ 2 * (1 + (r / R) ^ 2) := by
          field_simp [hRpos.ne']
        rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hRpos.le]
      have hpow : R * R ^ (n - 1) = R ^ n := by
        calc R * R ^ (n - 1) = R ^ (n - 1) * R := mul_comm _ _
          _ = R ^ (n - 1 + 1) := (pow_succ R (n - 1)).symm
          _ = R ^ n := by rw [Nat.sub_add_cancel hn]
      rw [htoReal, hsqrt]
      calc C * Real.exp (-R ^ 2 / 2) * (R * √(1 + (r / R) ^ 2)) * (R ^ (n - 1) * S₀)
          = (C * S₀) * ((R * R ^ (n - 1)) * Real.exp (-R ^ 2 / 2)) * √(1 + (r / R) ^ 2) := by
            ring
        _ = (C * S₀) * (R ^ n * Real.exp (-R ^ 2 / 2)) * √(1 + (r / R) ^ 2) := by rw [hpow]
    refine Tendsto.congr' hev.symm ?_
    have hpoly_exp : Tendsto (fun R : ℝ ↦ R ^ n * Real.exp (-R ^ 2 / 2)) atTop (𝓝 0) := by
      have hev_le : ∀ᶠ R : ℝ in atTop,
          ‖R ^ n * Real.exp (-R ^ 2 / 2)‖ ≤ (2 : ℝ) ^ n * ((R / 2) ^ (2 * n) *
            Real.exp (-(R / 2))) := by
        refine eventually_atTop.2 ⟨4, fun R hR ↦ ?_⟩
        have hR0 : 0 ≤ R := by linarith
        have hR1 : 1 ≤ R / 2 := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hR0 n) (Real.exp_pos _).le)]
        have hpow_le : R ^ n ≤ (2 : ℝ) ^ n * (R / 2) ^ (2 * n) := by
          have h1 : R ^ n = (2 : ℝ) ^ n * (R / 2) ^ n := by
            rw [← mul_pow]; ring_nf
          rw [h1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (by positivity)
        have hexp_le : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-(R / 2)) := by
          gcongr; nlinarith
        calc R ^ n * Real.exp (-R ^ 2 / 2)
            ≤ ((2 : ℝ) ^ n * (R / 2) ^ (2 * n)) * Real.exp (-(R / 2)) :=
              mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
          _ = (2 : ℝ) ^ n * ((R / 2) ^ (2 * n) * Real.exp (-(R / 2))) := by ring
      have ht_half : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
        tendsto_id.atTop_div_const zero_lt_two
      have ht_exp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n)).comp ht_half
      have ht_const := (tendsto_const_nhds (x := (2 : ℝ) ^ n)).mul ht_exp
      rw [mul_zero] at ht_const
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht_const (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_le)
    have hsqrt_lim : Tendsto (fun R : ℝ ↦ √(1 + (r / R) ^ 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun R : ℝ ↦ r / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 : Tendsto (fun R : ℝ ↦ 1 + (r / R) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
        tendsto_const_nhds.add (h0.pow 2)
      have h2 : Tendsto (fun R : ℝ ↦ √(1 + (r / R) ^ 2)) atTop (𝓝 √(1 + 0 ^ 2)) :=
        (Real.continuous_sqrt.tendsto _).comp h1
      simpa using h2
    have hprod := ((tendsto_const_nhds (x := C * S₀)).mul hpoly_exp).mul hsqrt_lim
    simpa using hprod

end BoundaryDecay

section HyperplanesAndCounterexample
variable {n : ℕ}

/-- A graph over $\mathbb{R}^n$ is a **horizontal hyperplane**
(a slice $\mathbb{G}^n \times \{t_0\}$) when its height function $u$ is constant. -/
def IsHorizontalHyperplane (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c
/-- Unfolding identity for `IsHorizontalHyperplane`. -/
theorem isHorizontalHyperplane_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHorizontalHyperplane u = (∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c) := by rfl
/-- Equivalence unfolding `IsHorizontalHyperplane`. -/
@[simp, grind =] theorem isHorizontalHyperplane_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHorizontalHyperplane u ↔ ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = c := by rfl

/-- A graph over $\mathbb{R}^n$ is a **spacelike affine hyperplane** when
$u(x) = \langle a, x\rangle + c$ with $\|a\| < 1$. -/
def IsSpacelikeAffineHyperplane (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖a‖ < 1 ∧ ∀ x, u x = ⟪a, x⟫_ℝ + c
/-- Unfolding identity for `IsSpacelikeAffineHyperplane`. -/
theorem isSpacelikeAffineHyperplane_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSpacelikeAffineHyperplane u =
      (∃ (a : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖a‖ < 1 ∧ ∀ x, u x = ⟪a, x⟫_ℝ + c) := by rfl
/-- Equivalence unfolding `IsSpacelikeAffineHyperplane`. -/
@[simp, grind =] theorem isSpacelikeAffineHyperplane_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSpacelikeAffineHyperplane u ↔
      ∃ (a : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖a‖ < 1 ∧ ∀ x, u x = ⟪a, x⟫_ℝ + c := by rfl

/-- Every horizontal hyperplane is a spacelike affine hyperplane (with $a = 0$). -/
theorem IsHorizontalHyperplane.isSpacelikeAffineHyperplane {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHorizontalHyperplane u) : IsSpacelikeAffineHyperplane u := by
  rcases hu with ⟨c, hc⟩
  exact ⟨0, c, by simp, fun x ↦ by simp [hc x]⟩

/-- For $n > 0$, the tilted linear function $u(x) = \frac{1}{2} x_1$ is $C^\infty$ smooth, defines
a spacelike affine hyperplane with constant gradient norm $\frac{1}{2} < 1$ bounded away from $1$,
is non-horizontal, and is **not** $f$-maximal in $\mathbb{G}^n \times \mathbb{R}_1$. -/
theorem tiltedHyperplane_isSpacelike_hasGradBounded_not_fMaximal (hn : 0 < n) :
    let a : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • EuclideanSpace.single ⟨0, hn⟩ 1
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪a, x⟫_ℝ
    ContDiff ℝ (⊤ : ℕ∞) u ∧
    IsSpacelikeAffineHyperplane u ∧
    HasGradBoundedAwayFromOne u ∧
    (¬ IsHorizontalHyperplane u) ∧
    (¬ IsFMaximalGraph gaussProductPotential u) := by
  intro a u
  have hu_eq : u = ⇑(innerSL ℝ a) := funext fun y ↦ (innerSL_apply_apply ℝ a y).symm
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := by rw [hu_eq]; exact (innerSL ℝ a).contDiff
  have ha_norm : ‖a‖ = 1 / 2 := by
    simp [a, norm_smul]
  have ha_lt : ‖a‖ < 1 := by linarith
  have hgrad (x : EuclideanSpace ℝ (Fin n)) : ∇ u x = a := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hu_eq, (innerSL ℝ a).hasFDerivAt.fderiv, innerSL_apply_apply]
  refine ⟨hu_cd, ⟨a, 0, ha_lt, fun x ↦ by simp [u]⟩,
    hasGradBoundedAwayFromOne_iff.mpr ⟨1 / 2, by norm_num, fun x ↦ ?_⟩, ?_, ?_⟩
  · rw [hgrad x, ha_norm]
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (EuclideanSpace.single ⟨0, hn⟩ 1)
    simp only [u, inner_zero_right] at h0
    have hu1 : u (EuclideanSpace.single ⟨0, hn⟩ 1) = 1 / 2 := by
      simp [u, a, real_inner_smul_left, EuclideanSpace.inner_single_left]
    rw [hu1] at h1
    linarith
  · intro hmax
    rcases isFMaximalGraph_gaussProduct_iff.mp hmax with ⟨_, hpde⟩
    have hflux_const : lorentzGraphFlux u = fun _ ↦ (lorentzGraphFactor u 0)⁻¹ • a := by
      ext y i
      simp only [lorentzGraphFlux_def, lorentzGraphFactor_apply, hgrad]
    have hdiv0 : euclideanDiv (lorentzGraphFlux u) (EuclideanSpace.single ⟨0, hn⟩ 1) = 0 := by
      rw [hflux_const, euclideanDiv_def]
      simp [fderiv_const_apply]
    have h1 := hpde (EuclideanSpace.single ⟨0, hn⟩ 1)
    rw [hdiv0, hflux_const, real_inner_smul_right] at h1
    have ha1 : ⟪EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), a⟫_ℝ = 1 / 2 := by
      dsimp only [a]
      rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
      simp
    rw [ha1] at h1
    have hfac_pos : 0 < lorentzGraphFactor u 0 :=
      lorentzGraphFactor_pos (by rw [hgrad]; exact ha_lt)
    have hne : (lorentzGraphFactor u 0)⁻¹ * (1 / 2 : ℝ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hfac_pos.ne') (by norm_num)
    exact hne (by linarith)

end HyperplanesAndCounterexample

end Papers.arxiv_1512_05129
