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

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Papers.arxiv_1512_05129.FMaximalGraph
public import TauCeti.Analysis.InnerProductSpace.Orientation

import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Coordinates

/-!
# Lorentzian Calibration Form, Lemma 1, and Gradient Boundedness

Formalizes the vertically extended normal field, the Minkowski volume $(n+1)$-form $dV$,
the Lorentzian calibration $n$-form $w = i_N dV$, Lemma 1 (closedness $d(e^{-f} w) = 0$ and
calibration inequality $|w(X_1, \dots, X_n)| \ge 1$ with equality iff tangent to $\Sigma$), the
pullback identity on graphs, and Remark 3 (`HasGradBoundedAwayFromOne`).

## Main declarations

- `extendedTimelikeNormal`, `minkowskiOrientation`, `minkowskiVolumeForm`, `calibrationForm`,
  `weightedCalibrationForm`.
- `IsLorentzOrthonormalSpacelike`, `IsTangentToGraphAt`, `isTangentToGraphAt_iff_mem_range_fderiv`.
- `extDeriv_weightedCalibrationForm_eq_zero`,
  `extDeriv_weightedCalibrationForm_gaussProduct_eq_zero` (Lemma 1(1)).
- `sq_minkowskiVolumeForm_cons_of_isLorentzOrthonormalSpacelike`,
  `one_le_abs_calibrationForm_apply`, `abs_calibrationForm_apply_eq_one_iff_tangent` (Lemma 1(2)).
- `calibrationForm_pullback_graph`, `calibrationForm_pullback_self`,
  `lorentzGraphFactor_le_calibrationPullback`.
- `HasGradBoundedAwayFromOne`, `hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle`.

## Source correspondence

- `BP_in_Lorentzian__product_revise2.tex`:
  - Section 3, p. 5 (lines 160–189): Lemma 1:
    `extDeriv_weightedCalibrationForm_eq_zero`,
    `extDeriv_weightedCalibrationForm_gaussProduct_eq_zero`,
    `one_le_abs_calibrationForm_apply`, `abs_calibrationForm_apply_eq_one_iff_tangent`.
  - Section 3, Remark 3 (line 200): `HasGradBoundedAwayFromOne`,
    `hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle`.

## Formalization notes

- Section 3, Remark 3 (line 200) writes $\langle N, \mathbf{e}_{n+1}\rangle =
  (1 - |\nabla u|^2)^{-1/2}$; because $\langle \mathbf{e}_{n+1}, \mathbf{e}_{n+1}\rangle = -1$,
  $\langle N, \mathbf{e}_{n+1}\rangle = -(1 - |\nabla u|^2)^{-1/2}$, while the equivalence with
  boundedness of the hyperbolic angle function $\theta$ holds unchanged
  (`hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle`).
-/

public section

open ContinuousAlternatingMap Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators ContDiff Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_1512_05129

section CalibrationForms
variable {n : ℕ}

/-- Vertical translation extension of the future-directed unit timelike normal field
$N(x, t) = N_u(x)$ along the $t$-axis in $\mathbb{R}^{n+1}_1$. -/
noncomputable def extendedTimelikeNormal (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  graphTimelikeNormal u (spatialProj p)
/-- Unfolding identity for `extendedTimelikeNormal`. -/
theorem extendedTimelikeNormal_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    extendedTimelikeNormal u p = graphTimelikeNormal u (spatialProj p) := by rfl
/-- Spatial projection of `extendedTimelikeNormal u p` equals
`lorentzGraphFlux u (spatialProj p)`. -/
@[simp, grind =] theorem spatialProj_extendedTimelikeNormal (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    spatialProj (extendedTimelikeNormal u p) = lorentzGraphFlux u (spatialProj p) := by
  simp [extendedTimelikeNormal]
/-- Time coordinate of `extendedTimelikeNormal u p`. -/
theorem timeCoord_extendedTimelikeNormal (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    timeCoord (extendedTimelikeNormal u p) = (lorentzGraphFactor u (spatialProj p))⁻¹ := by
  simp [extendedTimelikeNormal]
/-- `extendedTimelikeNormal u` is $C^1$ at $p$ when $u$ is $C^2$ at `spatialProj p` and
spacelike. -/
theorem contDiffAt_extendedTimelikeNormal {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiffAt ℝ 2 u (spatialProj p))
    (hp : ‖∇ u (spatialProj p)‖ < 1) : ContDiffAt ℝ 1 (extendedTimelikeNormal u) p :=
  (contDiffAt_graphTimelikeNormal hu hp).comp p spatialProj.contDiff.contDiffAt

/-- Standard orientation of $\mathbb{R}^{n+1}$ induced by `EuclideanSpace.basisFun`. -/
noncomputable def minkowskiOrientation :
    Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
/-- Unfolding identity for `minkowskiOrientation`. -/
theorem minkowskiOrientation_def : (minkowskiOrientation (n := n)) =
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := by rfl

/-- Fact instance witnessing $\dim \mathbb{R}^{n+1} = n + 1$. -/
theorem minkowskiFinrankFact (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Standard ambient volume $(n+1)$-form $dV$ on $\mathbb{R}^{n+1}_1$. -/
noncomputable def minkowskiVolumeForm :
    EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  @Orientation.volumeFormL _ _ _ (n + 1) (minkowskiFinrankFact n) minkowskiOrientation
/-- Unfolding identity for `minkowskiVolumeForm`. -/
theorem minkowskiVolumeForm_def :
    (minkowskiVolumeForm (n := n)) =
      @Orientation.volumeFormL _ _ _ (n + 1) (minkowskiFinrankFact n) minkowskiOrientation := by
  rfl
/-- Evaluation of `minkowskiVolumeForm` equals `minkowskiOrientation.volumeForm`. -/
@[simp, grind =] theorem minkowskiVolumeForm_apply
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiVolumeForm v =
      @Orientation.volumeForm _ _ _ (n + 1) (minkowskiFinrankFact n) minkowskiOrientation v :=
  @Orientation.volumeFormL_apply _ _ _ (n + 1) (minkowskiFinrankFact n) minkowskiOrientation v
/-- `minkowskiVolumeForm` evaluates to $1$ on the standard basis. -/
theorem minkowskiVolumeForm_basisFun :
    minkowskiVolumeForm (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) = 1 :=
  @Orientation.volumeFormL_apply_orthonormal _ _ _ (n + 1) (minkowskiFinrankFact n)
    minkowskiOrientation (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) rfl

/-- Lorentzian calibration $n$-form $w = i_N dV$ defined by contracting $N(p)$ into the first
slot of $dV$. -/
noncomputable def calibrationForm (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.curryLeft (minkowskiVolumeForm (n := n)) (extendedTimelikeNormal u p)
/-- Unfolding identity for `calibrationForm`. -/
theorem calibrationForm_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    calibrationForm u p =
      ContinuousAlternatingMap.curryLeft (minkowskiVolumeForm (n := n))
        (extendedTimelikeNormal u p) := by rfl
/-- Evaluation of `calibrationForm u p` on $v_1, \dots, v_n$ equals
$dV(N(p), v_1, \dots, v_n)$. -/
@[simp, grind =] theorem calibrationForm_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (v : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    calibrationForm u p v =
      minkowskiVolumeForm (Fin.cons (extendedTimelikeNormal u p) v) := by
  exact ContinuousAlternatingMap.curryLeft_apply_apply (minkowskiVolumeForm (n := n))
    (extendedTimelikeNormal u p) v

/-- Weighted calibration $n$-form $e^{-f(p)} w(p)$ on $\mathbb{R}^{n+1}_1$. -/
noncomputable def weightedCalibrationForm (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
  Real.exp (-f p) • calibrationForm u p
/-- Unfolding identity for `weightedCalibrationForm`. -/
theorem weightedCalibrationForm_def (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    weightedCalibrationForm f u p = Real.exp (-f p) • calibrationForm u p := by rfl
/-- Evaluation of `weightedCalibrationForm` at $v$. -/
@[simp, grind =] theorem weightedCalibrationForm_apply (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    weightedCalibrationForm f u p v = Real.exp (-f p) * calibrationForm u p v := by
  rfl

/-- An $n$-tuple of vectors in $\mathbb{R}^{n+1}_1$ is Lorentz-orthonormal spacelike when
$\langle X_i, X_j\rangle = \delta_{ij}$. -/
def IsLorentzOrthonormalSpacelike (X : Fin n → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ i j : Fin n, lorentzInner (X i) (X j) = if i = j then 1 else 0
/-- Unfolding identity for `IsLorentzOrthonormalSpacelike`. -/
theorem isLorentzOrthonormalSpacelike_def (X : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    IsLorentzOrthonormalSpacelike X =
      (∀ i j : Fin n, lorentzInner (X i) (X j) = if i = j then 1 else 0) := by rfl
/-- Equivalence unfolding `IsLorentzOrthonormalSpacelike`. -/
@[simp, grind =] theorem isLorentzOrthonormalSpacelike_iff
    {X : Fin n → EuclideanSpace ℝ (Fin (n + 1))} :
    IsLorentzOrthonormalSpacelike X ↔
      ∀ i j : Fin n, lorentzInner (X i) (X j) = if i = j then 1 else 0 := by rfl

/-- A list of $n$ vectors at $p$ lies in the tangent space of the graph $\Sigma$ of $u$ if each
$X_i$ is Lorentz-orthogonal to $N(p)$. -/
def IsTangentToGraphAt (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (X : Fin n → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ i : Fin n, lorentzInner (X i) (extendedTimelikeNormal u p) = 0
/-- Unfolding identity for `IsTangentToGraphAt`. -/
theorem isTangentToGraphAt_def (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (X : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    IsTangentToGraphAt u p X =
      (∀ i : Fin n, lorentzInner (X i) (extendedTimelikeNormal u p) = 0) := by rfl
/-- Equivalence unfolding `IsTangentToGraphAt`. -/
@[simp, grind =] theorem isTangentToGraphAt_iff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {X : Fin n → EuclideanSpace ℝ (Fin (n + 1))} :
    IsTangentToGraphAt u p X ↔
      ∀ i : Fin n, lorentzInner (X i) (extendedTimelikeNormal u p) = 0 := by rfl

/-- When $u$ is differentiable and spacelike at `spatialProj p`, `IsTangentToGraphAt u p X` holds
iff every $X_i$ lies in the tangent pushforward image of $DX_u(\mathrm{spatialProj}\; p)$. -/
theorem isTangentToGraphAt_iff_mem_range_fderiv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hu : DifferentiableAt ℝ u (spatialProj p))
    (hp : ‖∇ u (spatialProj p)‖ < 1) {X : Fin n → EuclideanSpace ℝ (Fin (n + 1))} :
    IsTangentToGraphAt u p X ↔
      ∀ i : Fin n, ∃ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (TauCeti.graphImmersion u) (spatialProj p) v = X i := by
  refine ⟨fun h i ↦ ⟨spatialProj (X i), ?_⟩, fun h i ↦ ?_⟩
  · have hi := h i
    rw [lorentzInner_comm, extendedTimelikeNormal_def, graphTimelikeNormal_def,
      lorentzInner_smul_left] at hi
    have hinv : (lorentzGraphFactor u (spatialProj p))⁻¹ ≠ 0 :=
      inv_ne_zero (lorentzGraphFactor_ne_zero hp)
    have h0 : lorentzInner (mkSpacetime (∇ u (spatialProj p)) 1) (X i) = 0 :=
      (mul_eq_zero.mp hi).resolve_left hinv
    rw [← mkSpacetime_spatialProj_timeCoord (X i), lorentzInner_mkSpacetime, one_mul,
      sub_eq_zero, inner_gradient_left] at h0
    rw [fderiv_graphImmersion_eq_mkSpacetime hu, h0, mkSpacetime_spatialProj_timeCoord]
  · rcases h i with ⟨v, hv⟩
    rw [← hv, lorentzInner_comm, extendedTimelikeNormal_def]
    exact lorentzInner_graphTimelikeNormal_fderiv_graphImmersion hu v

section Lemma1Part1
/-! ### Lemma 1(1): Closedness $d(e^{-f} w) = 0$ -/

private theorem basisFun_eq_sum_repr (z : EuclideanSpace ℝ (Fin (n + 1))) :
    z = ∑ j : Fin (n + 1), z j • EuclideanSpace.basisFun (Fin (n + 1)) ℝ j := by
  ext k
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

private theorem signed_minkowskiVolumeForm_cons_removeNth_basisFun
    (i : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    (-1 : ℝ) ^ (i : ℕ) *
        minkowskiVolumeForm (Fin.cons z (i.removeNth (EuclideanSpace.basisFun (Fin (n + 1)) ℝ))) =
      z i := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hcons_eval (w : EuclideanSpace ℝ (Fin (n + 1))) :
      minkowskiVolumeForm (Fin.cons w (i.removeNth e)) = (-1 : ℝ) ^ (i : ℕ) * w i := by
    have heval (j : Fin (n + 1)) :
        minkowskiVolumeForm (Fin.cons (e j) (i.removeNth e)) =
          if j = i then (-1 : ℝ) ^ (i : ℕ) else 0 := by
      by_cases hji : j = i
      · subst hji
        have hins := (minkowskiVolumeForm (n := n)).toAlternatingMap.neg_one_pow_smul_map_insertNth
          j (e j) (j.removeNth e)
        rw [Fin.insertNth_removeNth] at hins
        have hperm : (-1 : ℝ) ^ (j : ℕ) * minkowskiVolumeForm e =
            minkowskiVolumeForm (Fin.cons (e j) (j.removeNth e)) := by
          simpa [Matrix.vecCons, smul_eq_mul] using hins
        rw [minkowskiVolumeForm_basisFun, mul_one] at hperm
        simp [hperm]
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
        have hzero : minkowskiVolumeForm (Fin.cons (e j) (i.removeNth e)) = 0 :=
          minkowskiVolumeForm.map_eq_zero_of_eq (Fin.cons (e j) (i.removeNth e))
            (i := 0) (j := k.succ) (by simp [Fin.removeNth, hk]) (Fin.succ_ne_zero k).symm
        simp [hji, hzero]
    have hw : w = ∑ j : Fin (n + 1), w j • e j := basisFun_eq_sum_repr w
    let base : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      Fin.cons (0 : EuclideanSpace ℝ (Fin (n + 1))) (i.removeNth (⇑e))
    have hupd : Function.update base 0 (∑ j : Fin (n + 1), w j • e j) =
        Fin.cons w (i.removeNth (⇑e)) := by
      ext k; refine Fin.cases ?_ (fun l ↦ rfl) k
      simp [base, ← hw]
    rw [← hupd]
    change (minkowskiVolumeForm (n := n)).toAlternatingMap
      (Function.update base 0 (∑ j : Fin (n + 1), w j • e j)) = _
    rw [(minkowskiVolumeForm (n := n)).toAlternatingMap.map_update_sum]
    calc (∑ j : Fin (n + 1),
            (minkowskiVolumeForm (n := n)).toAlternatingMap (Function.update base 0 (w j • e j)))
        = ∑ j : Fin (n + 1), w j * minkowskiVolumeForm (Fin.cons (e j) (i.removeNth e)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hupd_j : Function.update base 0 (w j • e j) =
              Function.update (Fin.cons (e j) (i.removeNth (⇑e))) 0 (w j • e j) := by
            ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
          rw [hupd_j]
          exact ((minkowskiVolumeForm (n := n)).toAlternatingMap.map_update_smul
            (Fin.cons (e j) (i.removeNth (⇑e))) 0 (w j) (e j)).trans (by
              simp [smul_eq_mul, Fin.update_cons_zero])
      _ = ∑ j : Fin (n + 1), if j = i then (-1 : ℝ) ^ (i : ℕ) * w i else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [heval j]; split_ifs with hji
          · subst hji; ring
          · simp
      _ = (-1 : ℝ) ^ (i : ℕ) * w i := by simp
  rw [hcons_eval z]
  have hsq : ((-1 : ℝ) ^ (i : ℕ)) * ((-1 : ℝ) ^ (i : ℕ)) = 1 := by rw [← mul_pow]; norm_num
  linear_combination z i * hsq

private theorem fderiv_weightedCalibrationForm_signedRemoveNth_basisFun
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hf : DifferentiableAt ℝ f p)
    (hu : ContDiffAt ℝ 2 u (spatialProj p)) (hp : ‖∇ u (spatialProj p)‖ < 1) :
    extDeriv (weightedCalibrationForm f u) p (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) =
      Real.exp (-f p) * (euclideanDiv (lorentzGraphFlux u) (spatialProj p) -
        lorentzInner (lorentzGrad f p) (extendedTimelikeNormal u p)) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hN : DifferentiableAt ℝ (extendedTimelikeNormal u) p :=
    (contDiffAt_extendedTimelikeNormal hu hp).differentiableAt (by simp)
  have hcal : DifferentiableAt ℝ (calibrationForm u) p :=
    (ContinuousAlternatingMap.curryLeft (minkowskiVolumeForm (n := n))).differentiableAt.comp p hN
  have hexp : DifferentiableAt ℝ (fun q ↦ Real.exp (-f q)) p := hf.neg.exp
  have hwcal : DifferentiableAt ℝ (weightedCalibrationForm f u) p := hexp.smul hcal
  have hsum := hwcal.differentiableWithinAt.sum_fderivWithin_signedRemoveNth
    uniqueDiffWithinAt_univ e
  rw [fderivWithin_univ, extDerivWithin_univ] at hsum
  rw [← hsum]
  have hcoeff (i : Fin (n + 1)) :
      (fun q ↦ (signedRemoveNth e ∘ weightedCalibrationForm f u) q i) =
        fun q ↦ Real.exp (-f q) * extendedTimelikeNormal u q i := by
    ext q
    simp only [Function.comp_apply, signedRemoveNth_apply, weightedCalibrationForm_apply,
      calibrationForm_apply, smul_eq_mul, e]
    rw [mul_left_comm, signed_minkowskiVolumeForm_cons_removeNth_basisFun]
  have hterm (i : Fin (n + 1)) :
      fderiv ℝ (signedRemoveNth e ∘ weightedCalibrationForm f u) p (e i) i =
        fderiv ℝ (fun q ↦ Real.exp (-f q) * extendedTimelikeNormal u q i) p (e i) := by
    have hcomp_d : DifferentiableAt ℝ (signedRemoveNth e ∘ weightedCalibrationForm f u) p :=
      (signedRemoveNth e).differentiableAt.comp p hwcal
    let pr : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hpr : HasFDerivAt (fun q ↦ (signedRemoveNth e ∘ weightedCalibrationForm f u) q i)
        (pr.comp (fderiv ℝ (signedRemoveNth e ∘ weightedCalibrationForm f u) p)) p :=
      pr.hasFDerivAt.comp p hcomp_d.hasFDerivAt
    have hev : (fun q ↦ (signedRemoveNth e ∘ weightedCalibrationForm f u) q i) =
        fun q ↦ Real.exp (-f q) * extendedTimelikeNormal u q i := hcoeff i
    rw [hev] at hpr
    exact (DFunLike.congr_fun hpr.fderiv (e i)).symm
  simp_rw [hterm]
  have hexp_fd : HasFDerivAt (fun q ↦ Real.exp (-f q))
      ((-Real.exp (-f p)) • fderiv ℝ f p) p := by
    refine ((Real.hasDerivAt_exp (-f p)).comp_hasFDerivAt p hf.hasFDerivAt.neg).congr_fderiv ?_
    ext z; simp [smul_eq_mul]
  have hNi_fd (i : Fin (n + 1)) : HasFDerivAt (fun q ↦ extendedTimelikeNormal u q i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).comp
        (fderiv ℝ (extendedTimelikeNormal u) p)) p :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt.comp p
      hN.hasFDerivAt
  have hprod (i : Fin (n + 1)) :
      fderiv ℝ (fun q ↦ Real.exp (-f q) * extendedTimelikeNormal u q i) p (e i) =
        Real.exp (-f p) * (-fderiv ℝ f p (e i) * extendedTimelikeNormal u p i +
          fderiv ℝ (extendedTimelikeNormal u) p (e i) i) := by
    rw [(hexp_fd.fun_mul (hNi_fd i)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hf_sum : (∑ i : Fin (n + 1), -fderiv ℝ f p (e i) * extendedTimelikeNormal u p i) =
      -lorentzInner (lorentzGrad f p) (extendedTimelikeNormal u p) := by
    rw [lorentzInner_lorentzGrad hf]
    have hx : extendedTimelikeNormal u p = ∑ i : Fin (n + 1), extendedTimelikeNormal u p i • e i :=
      basisFun_eq_sum_repr _
    calc (∑ i : Fin (n + 1), -fderiv ℝ f p (e i) * extendedTimelikeNormal u p i)
        = -(∑ i : Fin (n + 1), extendedTimelikeNormal u p i * fderiv ℝ f p (e i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = -(fderiv ℝ f p (∑ i : Fin (n + 1), extendedTimelikeNormal u p i • e i)) := by
          rw [_root_.map_sum]
          simp only [_root_.map_smul, smul_eq_mul]
      _ = -fderiv ℝ f p (extendedTimelikeNormal u p) := by rw [← hx]
  have hN_div : (∑ i : Fin (n + 1), fderiv ℝ (extendedTimelikeNormal u) p (e i) i) =
      euclideanDiv (lorentzGraphFlux u) (spatialProj p) := by
    have hdiff_N := (contDiffAt_graphTimelikeNormal hu hp).differentiableAt (by simp)
    have hcomp : HasFDerivAt (extendedTimelikeNormal u)
        ((fderiv ℝ (graphTimelikeNormal u) (spatialProj p)).comp spatialProj) p :=
      hdiff_N.hasFDerivAt.comp p spatialProj.hasFDerivAt
    have hlast : fderiv ℝ (extendedTimelikeNormal u) p (e (Fin.last n)) (Fin.last n) = 0 := by
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hsp : spatialProj (e (Fin.last n)) = 0 := by
        ext j; simp [e, EuclideanSpace.basisFun_apply, Fin.castSucc_ne_last]
      rw [hsp, _root_.map_zero, PiLp.zero_apply]
    rw [Fin.sum_univ_castSucc, hlast, add_zero, euclideanDiv_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hej : spatialProj (e j.castSucc) = EuclideanSpace.single j 1 := by
      ext k; simp [e, EuclideanSpace.basisFun_apply, Fin.castSucc_inj]
    have hsp_flux : (fun y ↦ lorentzGraphFlux u y j) =
        fun y ↦ graphTimelikeNormal u y j.castSucc := by ext y; simp
    have hflux_j : HasFDerivAt (fun y ↦ graphTimelikeNormal u y j.castSucc)
        ((EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).comp
          (fderiv ℝ (graphTimelikeNormal u) (spatialProj p))) (spatialProj p) :=
      (EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt.comp
        (spatialProj p) hdiff_N.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hej, hsp_flux, hflux_j.fderiv]
    rfl
  linarith

/-- For a $C^2$ spacelike graph $u$ over $\mathbb{R}^n$ satisfying the pointwise $f$-maximal
equation at $p$ for a differentiable potential $f : \mathbb{R}^{n+1}_1 \to \mathbb{R}$, the
weighted calibration $n$-form $e^{-f} w$ is closed at $p$: $d(e^{-f} w)(p) = 0$. -/
theorem extDeriv_weightedCalibrationForm_eq_zero {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : DifferentiableAt ℝ f p) (hu : ContDiffAt ℝ 2 u (spatialProj p))
    (hp : ‖∇ u (spatialProj p)‖ < 1)
    (hmax : euclideanDiv (lorentzGraphFlux u) (spatialProj p) -
      lorentzInner (lorentzGrad f p) (extendedTimelikeNormal u p) = 0) :
    extDeriv (weightedCalibrationForm f u) p = 0 := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have hval : extDeriv (weightedCalibrationForm f u) p b = 0 := by
    change extDeriv (weightedCalibrationForm f u) p (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) = 0
    rw [fderiv_weightedCalibrationForm_signedRemoveNth_basisFun hf hu hp, hmax, mul_zero]
  ext v
  rw [ContinuousAlternatingMap.apply_eq_det_mul _ b, hval, mul_zero]
  rfl

/-- If $u$ is a $C^2$ entire $f$-maximal graph in $\mathbb{G}^n \times \mathbb{R}_1$, then the
weighted calibration $n$-form $e^{-f} w$ satisfies $d(e^{-f} w) = 0$ everywhere on
$\mathbb{R}^{n+1}_1$. -/
theorem extDeriv_weightedCalibrationForm_gaussProduct_eq_zero {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hmax : IsFMaximalGraph gaussProductPotential u)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    extDeriv (weightedCalibrationForm gaussProductPotential u) p = 0 := by
  rcases isFMaximalGraph_gaussProduct_iff.mp hmax with ⟨hsp, hpde⟩
  refine extDeriv_weightedCalibrationForm_eq_zero
    (contDiff_gaussProductPotential.differentiable one_ne_zero p) hu.contDiffAt
    ((isSpacelikeGraph_iff.mp hsp) _) ?_
  rw [lorentzGrad_gaussProductPotential, extendedTimelikeNormal_def,
    graphTimelikeNormal_eq_mkSpacetime, lorentzInner_mkSpacetime, zero_mul, sub_zero,
    hpde (spatialProj p), sub_self]

end Lemma1Part1

section Lemma1Part2
/-! ### Calibration inequality $|w(X_1, \dots, X_n)| \ge 1$ and equality case -/

/-- Key Lorentzian Gram identity: for any $n$-tuple of Lorentz-orthonormal spacelike vectors
$X_1, \dots, X_n$ and any unit timelike vector $N$ ($\langle N, N\rangle = -1$),
$dV(N, X_1, \dots, X_n)^2 = 1 + \sum_{i=1}^n \langle N, X_i\rangle^2$. -/
theorem sq_minkowskiVolumeForm_cons_of_isLorentzOrthonormalSpacelike
    {N : EuclideanSpace ℝ (Fin (n + 1))} (hN : lorentzInner N N = -1)
    {X : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (hX : IsLorentzOrthonormalSpacelike X) :
    minkowskiVolumeForm (Fin.cons N X) ^ 2 = 1 + ∑ i : Fin n, lorentzInner N (X i) ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    minkowskiFinrankFact n
  let V : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := Fin.cons N X
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun a b ↦ V b a
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) (-1))
  have hdet_B : |B.det| = |minkowskiVolumeForm V| := by
    have hvol : minkowskiVolumeForm V = e.toBasis.det V := by
      rw [minkowskiVolumeForm_apply, minkowskiOrientation.volumeForm_robust e rfl]
    have hB_eq : B = e.toBasis.toMatrix V := by
      ext a b; simp [B, e, Module.Basis.toMatrix_apply]
    rw [hvol, Module.Basis.det_apply, hB_eq]
  have hS_det : S.det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp
  have hL_eq : (Matrix.of fun a b ↦ lorentzInner (V a) (V b)) = Bᵀ * S * B := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      S, B, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one, mul_neg, neg_mul]
    rw [lorentzInner_eq_sum]; ring
  have hdet_L :
      (Matrix.of fun a b ↦ lorentzInner (V a) (V b)).det = -(minkowskiVolumeForm V ^ 2) := by
    rw [hL_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hS_det]
    have hsq : B.det ^ 2 = minkowskiVolumeForm V ^ 2 := by
      rw [← sq_abs B.det, hdet_B, sq_abs]
    linarith
  let Lblk : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ (-1 : ℝ))
      (Matrix.replicateRow Unit fun j ↦ lorentzInner N (X j))
      (Matrix.replicateCol Unit fun i ↦ lorentzInner N (X i))
      (1 : Matrix (Fin n) (Fin n) ℝ)
  have hdet_Lblk : Lblk.det = -(1 + ∑ i : Fin n, lorentzInner N (X i) ^ 2) := by
    have : Invertible (1 : Matrix (Fin n) (Fin n) ℝ) := invertibleOne
    rw [Matrix.det_fromBlocks_one₂₂]
    have h1 : (Matrix.of (fun (_ _ : Unit) ↦ (-1 : ℝ)) -
        Matrix.replicateRow Unit (fun j ↦ lorentzInner N (X j)) *
          Matrix.replicateCol Unit (fun i ↦ lorentzInner N (X i))).det =
        -(1 + ∑ i : Fin n, lorentzInner N (X i) ^ 2) := by
      rw [Matrix.det_unique, Matrix.sub_apply, Matrix.of_apply,
        Matrix.replicateRow_mul_replicateCol_apply, dotProduct]
      simp_rw [← sq]; ring
    exact h1
  let eSum : Fin (n + 1) ≃ Unit ⊕ Fin n :=
    { toFun := Fin.cases (Sum.inl ()) Sum.inr
      invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun k ↦ by refine Fin.cases rfl (fun _ ↦ rfl) k
      right_inv := fun s ↦ by rcases s with ⟨⟩ | i <;> rfl }
  have hsubmat : (Matrix.of fun a b ↦ lorentzInner (V a) (V b)) =
      Lblk.submatrix eSum eSum := by
    ext a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [V, Lblk, eSum, hN]
    · simp [V, Lblk, eSum]
    · simp [V, Lblk, eSum, lorentzInner_comm]
    · simp [V, Lblk, eSum, hX i j, Matrix.one_apply]
  have hdet_eq : (Matrix.of fun a b ↦ lorentzInner (V a) (V b)).det = Lblk.det := by
    rw [hsubmat, Matrix.det_submatrix_equiv_self]
  linarith

/-- Lorentzian calibration inequality: for any Lorentz-orthonormal spacelike $n$-tuple
$X_1, \dots, X_n$ at $p$, $|w(X_1, \dots, X_n)| \ge 1$ whenever $\|\nabla u(\pi(p))\| < 1$. -/
theorem one_le_abs_calibrationForm_apply {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖∇ u (spatialProj p)‖ < 1)
    {X : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (hX : IsLorentzOrthonormalSpacelike X) :
    1 ≤ |calibrationForm u p X| := by
  have hsq : calibrationForm u p X ^ 2 =
      1 + ∑ i : Fin n, lorentzInner (extendedTimelikeNormal u p) (X i) ^ 2 := by
    rw [calibrationForm_apply]
    exact sq_minkowskiVolumeForm_cons_of_isLorentzOrthonormalSpacelike
      (lorentzInner_graphTimelikeNormal_self hp) hX
  have h1 : 1 ≤ |calibrationForm u p X| ^ 2 := by
    rw [sq_abs, hsq]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (lorentzInner (extendedTimelikeNormal u p) (X i))]
  nlinarith [abs_nonneg (calibrationForm u p X)]

/-- Equality $|w(X_1, \dots, X_n)| = 1$ holds for a Lorentz-orthonormal spacelike $n$-tuple
$X_1, \dots, X_n$ at $p$ if and only if each $X_i$ is tangent to $\Sigma$ at $p$
(i.e., $\langle X_i, N(p)\rangle = 0$). -/
theorem abs_calibrationForm_apply_eq_one_iff_tangent {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖∇ u (spatialProj p)‖ < 1)
    {X : Fin n → EuclideanSpace ℝ (Fin (n + 1))} (hX : IsLorentzOrthonormalSpacelike X) :
    |calibrationForm u p X| = 1 ↔ IsTangentToGraphAt u p X := by
  have hsq : calibrationForm u p X ^ 2 =
      1 + ∑ i : Fin n, lorentzInner (extendedTimelikeNormal u p) (X i) ^ 2 := by
    rw [calibrationForm_apply]
    exact sq_minkowskiVolumeForm_cons_of_isLorentzOrthonormalSpacelike
      (lorentzInner_graphTimelikeNormal_self hp) hX
  refine ⟨fun heq i ↦ ?_, fun htan ↦ ?_⟩
  · have hsum0 : ∑ j : Fin n, lorentzInner (extendedTimelikeNormal u p) (X j) ^ 2 = 0 := by
      have hsq1 : calibrationForm u p X ^ 2 = 1 := by
        rw [← sq_abs, heq, one_pow]
      linarith
    have hi0 : lorentzInner (extendedTimelikeNormal u p) (X i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    rw [lorentzInner_comm]
    exact sq_eq_zero_iff.mp hi0
  · have hsum0 : ∑ j : Fin n, lorentzInner (extendedTimelikeNormal u p) (X j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [lorentzInner_comm, htan j, zero_pow two_ne_zero]
    rw [hsum0, add_zero] at hsq
    have hsq_abs : |calibrationForm u p X| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq, one_pow]
    nlinarith [abs_nonneg (calibrationForm u p X)]

end Lemma1Part2

section PullbackAndRemark3
/-! ### Pullback on graphs and Remark 3 (`HasGradBoundedAwayFromOne`) -/

/-- Pullback of the calibration $n$-form $w = i_{N_u} dV$ along a graph $X_v(x) = (x, v(x))$
differentiable at $x \in \mathbb{R}^n$, evaluated on the coordinate frame
$\partial_1 X_v, \dots, \partial_n X_v$:
$w_{u}(X_v(x))(DX_v(x)\mathbf{e}_1, \dots, DX_v(x)\mathbf{e}_n) =
(-1)^n \frac{1 - \langle \nabla u(x), \nabla v(x)\rangle}{\sqrt{1 - \|\nabla u(x)\|^2}}$. -/
theorem calibrationForm_pullback_graph (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hv : DifferentiableAt ℝ v x) :
    calibrationForm u (TauCeti.graphImmersion v x)
        (fun j ↦ fderiv ℝ (TauCeti.graphImmersion v) x (EuclideanSpace.single j 1)) =
      (-1 : ℝ) ^ n * ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    minkowskiFinrankFact n
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have heq_V :
      Fin.cons (extendedTimelikeNormal u (TauCeti.graphImmersion v x))
          (fun j ↦ fderiv ℝ (TauCeti.graphImmersion v) x (EuclideanSpace.single j 1)) =
        Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin (n + 1))) (graphTimelikeNormal u x)
          (fun j ↦ e j.castSucc + (∇ v x) j • e (Fin.last n)) := by
    ext k a
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [extendedTimelikeNormal]
    · rw [Fin.cons_succ, Fin.cons_succ, fderiv_graphImmersion_eq_mkSpacetime hv,
        ← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp only [e, EuclideanSpace.basisFun_apply]
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> simp [PiLp.add_apply, PiLp.smul_apply]
  rw [calibrationForm_apply, heq_V, minkowskiVolumeForm_apply,
    minkowskiOrientation.volumeForm_robust b rfl]
  let V : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.cons (graphTimelikeNormal u x)
      (fun j ↦ e j.castSucc + (∇ v x) j • e (Fin.last n))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r c ↦ V c r
  have hdet : b.toBasis.det V = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [hdet]
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦
      if r = Fin.last n then
        Fin.lastCases 1 (fun i ↦ -(∇ v x i)) c
      else if r = c then 1 else 0
  have hE_tri : ∀ r c : Fin (n + 1), r < c → E r c = 0 := by
    intro r c hrc
    dsimp [E]
    split_ifs with hr hrc'
    · exact absurd (hr ▸ Fin.le_last c) (not_le.mpr hrc)
    · exact absurd hrc' hrc.ne
    · rfl
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [E, Fin.castSucc_ne_last]
  have hEM_row_cast (i : Fin n) (c : Fin (n + 1)) : (E * M) i.castSucc c = M i.castSucc c := by
    rw [Matrix.mul_apply]
    have hEi (k : Fin (n + 1)) : E i.castSucc k = if i.castSucc = k then 1 else 0 := by
      simp [E, i.castSucc_ne_last]
    simp_rw [hEi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    simp
  have hEM_last_succ (j : Fin n) : (E * M) (Fin.last n) j.succ = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin n, E (Fin.last n) i.castSucc * M i.castSucc j.succ) = -(∇ v x j) := by
      have hterm (i : Fin n) :
          E (Fin.last n) i.castSucc * M i.castSucc j.succ = if i = j then -(∇ v x j) else 0 := by
        have hMij : M i.castSucc j.succ = if i = j then 1 else 0 := by
          simp only [M, V, Matrix.of_apply, Fin.cons_succ, PiLp.add_apply, PiLp.smul_apply,
            e, EuclideanSpace.basisFun_apply, smul_eq_mul]
          simp [Fin.castSucc_ne_last, eq_comm]
        have hEi : E (Fin.last n) i.castSucc = -(∇ v x i) := by simp [E]
        rw [hEi, hMij]
        split_ifs with hij <;> simp [hij]
      simp_rw [hterm]; simp
    have h2 : E (Fin.last n) (Fin.last n) * M (Fin.last n) j.succ = ∇ v x j := by
      simp [E, M, V, e, EuclideanSpace.basisFun_apply, Fin.castSucc_ne_last]
    linarith
  have hEM_last_zero :
      (E * M) (Fin.last n) 0 = (1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin n, E (Fin.last n) i.castSucc * M i.castSucc 0) =
        -(⟪∇ u x, ∇ v x⟫_ℝ / lorentzGraphFactor u x) := by
      rw [PiLp.inner_apply, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hE : E (Fin.last n) i.castSucc = -(∇ v x i) := by simp [E]
      have hM : M i.castSucc 0 = (lorentzGraphFactor u x)⁻¹ * (∇ u x i) := by
        simp [M, V, graphTimelikeNormal_def, PiLp.smul_apply, smul_eq_mul]
      rw [hE, hM, RCLike.inner_apply, conj_trivial]; ring
    have h2 : E (Fin.last n) (Fin.last n) * M (Fin.last n) 0 = (lorentzGraphFactor u x)⁻¹ := by
      simp [E, M, V, graphTimelikeNormal_def, PiLp.smul_apply]
    rw [h1, h2]; ring
  have hM_eq : M.det = (E * M).det := by rw [Matrix.det_mul, hE_det, one_mul]
  rw [hM_eq, Matrix.det_succ_row (E * M) (Fin.last n), Fin.sum_univ_succ]
  have htail : (∑ j : Fin n, (-1 : ℝ) ^ (Fin.last n + j.succ : ℕ) *
      (E * M) (Fin.last n) j.succ *
      ((E * M).submatrix (Fin.last n).succAbove j.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hEM_last_succ j]; ring
  rw [htail, add_zero]
  have hminor : (E * M).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, hEM_row_cast i j.succ]
    simp [M, V, e, EuclideanSpace.basisFun_apply, Fin.castSucc_ne_last, Matrix.one_apply]
  rw [hminor, Matrix.det_one, mul_one, Fin.val_last, Fin.val_zero, add_zero, hEM_last_zero]

/-- On the graph $\Sigma$ of $u$ itself ($v = u$), the pullback calibration $n$-form equals
$(-1)^n \sqrt{1 - \|\nabla u(x)\|^2}$ whenever $\|\nabla u(x)\| < 1$. -/
theorem calibrationForm_pullback_self {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hx : ‖∇ u x‖ < 1) :
    calibrationForm u (TauCeti.graphImmersion u x)
        (fun j ↦ fderiv ℝ (TauCeti.graphImmersion u) x (EuclideanSpace.single j 1)) =
      (-1 : ℝ) ^ n * lorentzGraphFactor u x := by
  rw [calibrationForm_pullback_graph u u x hu, real_inner_self_eq_norm_sq,
    ← sq_lorentzGraphFactor hx]
  have hpos : 0 < lorentzGraphFactor u x := lorentzGraphFactor_pos hx
  rw [sq, mul_div_cancel_right₀ _ hpos.ne']

/-- Pointwise calibration comparison at $x \in \mathbb{R}^n$: whenever $\|\nabla u(x)\| < 1$ and
$\|\nabla v(x)\| < 1$,
$\sqrt{1 - \|\nabla v(x)\|^2} \le \frac{1 - \langle \nabla u(x), \nabla v(x)\rangle}
{\sqrt{1 - \|\nabla u(x)\|^2}}$. -/
theorem lorentzGraphFactor_le_calibrationPullback {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ‖∇ u x‖ < 1) (hv : ‖∇ v x‖ < 1) :
    lorentzGraphFactor v x ≤ (1 - ⟪∇ u x, ∇ v x⟫_ℝ) / lorentzGraphFactor u x := by
  have hu_pos : 0 < lorentzGraphFactor u x := lorentzGraphFactor_pos hu
  have hv_pos : 0 < lorentzGraphFactor v x := lorentzGraphFactor_pos hv
  rw [le_div_iff₀ hu_pos]
  have h1 : ‖∇ u x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (∇ u x)]
  have h2 : ‖∇ v x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (∇ v x)]
  have hcs : |⟪∇ u x, ∇ v x⟫_ℝ| ≤ ‖∇ u x‖ * ‖∇ v x‖ := abs_real_inner_le_norm _ _
  have hprod : ⟪∇ u x, ∇ v x⟫_ℝ < 1 := by
    have hmul := mul_lt_mul'' hu hv (norm_nonneg _) (norm_nonneg _)
    exact (le_abs_self _).trans_lt (hcs.trans_lt (by simpa using hmul))
  have hsq_u : lorentzGraphFactor u x ^ 2 = 1 - ‖∇ u x‖ ^ 2 := sq_lorentzGraphFactor hu
  have hsq_v : lorentzGraphFactor v x ^ 2 = 1 - ‖∇ v x‖ ^ 2 := sq_lorentzGraphFactor hv
  have hcs_sq : ⟪∇ u x, ∇ v x⟫_ℝ ^ 2 ≤ ‖∇ u x‖ ^ 2 * ‖∇ v x‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa [sq_abs, mul_pow] using this
  have hgram : lorentzGraphFactor v x ^ 2 * lorentzGraphFactor u x ^ 2 ≤
      (1 - ⟪∇ u x, ∇ v x⟫_ℝ) ^ 2 := by
    rw [hsq_u, hsq_v]
    by_cases ha : ‖∇ u x‖ = 0
    · have hu0 : ∇ u x = 0 := norm_eq_zero.mp ha
      simp only [hu0, inner_zero_left, sub_zero, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_one]
      linarith [sq_nonneg ‖∇ v x‖]
    · have ha_pos : 0 < ‖∇ u x‖ ^ 2 :=
        pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)) 2
      have hmul_nonneg : 0 ≤ ‖∇ u x‖ ^ 2 *
          ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) ^ 2 - (1 - ‖∇ v x‖ ^ 2) * (1 - ‖∇ u x‖ ^ 2)) := by
        have hid : ‖∇ u x‖ ^ 2 *
              ((1 - ⟪∇ u x, ∇ v x⟫_ℝ) ^ 2 - (1 - ‖∇ v x‖ ^ 2) * (1 - ‖∇ u x‖ ^ 2)) =
            (‖∇ u x‖ ^ 2 - ⟪∇ u x, ∇ v x⟫_ℝ) ^ 2 +
              (1 - ‖∇ u x‖ ^ 2) * (‖∇ u x‖ ^ 2 * ‖∇ v x‖ ^ 2 - ⟪∇ u x, ∇ v x⟫_ℝ ^ 2) := by ring
        rw [hid]
        nlinarith [sq_nonneg (‖∇ u x‖ ^ 2 - ⟪∇ u x, ∇ v x⟫_ℝ)]
      have hdiff_nonneg :
          0 ≤ (1 - ⟪∇ u x, ∇ v x⟫_ℝ) ^ 2 - (1 - ‖∇ v x‖ ^ 2) * (1 - ‖∇ u x‖ ^ 2) :=
        nonneg_of_mul_nonneg_right hmul_nonneg ha_pos
      linarith
  nlinarith [mul_nonneg hv_pos.le hu_pos.le]

/-- Uniform gradient bound strictly below $1$: $\|\nabla u\|$ is bounded away from $1$ on
$\mathbb{R}^n$, i.e., there exists $\delta < 1$ with $\|\nabla u(x)\| \le \delta$ for all $x$. -/
def HasGradBoundedAwayFromOne (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ δ : ℝ, δ < 1 ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖∇ u x‖ ≤ δ
/-- Unfolding identity for `HasGradBoundedAwayFromOne`. -/
theorem hasGradBoundedAwayFromOne_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasGradBoundedAwayFromOne u = (∃ δ : ℝ, δ < 1 ∧ ∀ x, ‖∇ u x‖ ≤ δ) := by rfl
/-- Equivalence unfolding `HasGradBoundedAwayFromOne`. -/
@[simp, grind =] theorem hasGradBoundedAwayFromOne_iff {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasGradBoundedAwayFromOne u ↔ ∃ δ : ℝ, δ < 1 ∧ ∀ x, ‖∇ u x‖ ≤ δ := by rfl

/-- Every function satisfying `HasGradBoundedAwayFromOne u` defines an entire spacelike graph. -/
theorem HasGradBoundedAwayFromOne.isSpacelikeGraph {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasGradBoundedAwayFromOne u) : IsSpacelikeGraph u := by
  rcases hu with ⟨δ, hδ, hle⟩
  exact isSpacelikeGraph_iff.mpr fun x ↦ (hle x).trans_lt hδ

/-- $\|\nabla u\|$ is bounded away from $1$ on $\mathbb{R}^n$ if and only if $u$ defines an entire
spacelike graph whose hyperbolic angle function $\theta(x)$ is bounded above on $\mathbb{R}^n$. -/
theorem hasGradBoundedAwayFromOne_iff_bddAbove_hyperbolicAngle
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasGradBoundedAwayFromOne u ↔
      IsSpacelikeGraph u ∧ BddAbove (Set.range (graphHyperbolicAngle u)) := by
  refine ⟨fun ⟨δ, hδ, hle⟩ ↦ ?_, fun ⟨hsp, M, hM⟩ ↦ ?_⟩
  · have hsp : ∀ x, ‖∇ u x‖ < 1 := fun x ↦ (hle x).trans_lt hδ
    let δ₀ := max δ 0
    have hδ₀_nonneg : 0 ≤ δ₀ := le_max_right _ _
    have hδ₀_lt : δ₀ < 1 := max_lt hδ one_pos
    have hfac_pos : 0 < √(1 - δ₀ ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      have : δ₀ ^ 2 < 1 := by nlinarith
      linarith
    refine ⟨isSpacelikeGraph_iff.mpr hsp, Real.arcosh ((√(1 - δ₀ ^ 2))⁻¹), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx_le : ‖∇ u x‖ ≤ δ₀ := (hle x).trans (le_max_left _ _)
    have hx_sq : ‖∇ u x‖ ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    have hfac_le : √(1 - δ₀ ^ 2) ≤ lorentzGraphFactor u x := by
      rw [lorentzGraphFactor_apply]; exact Real.sqrt_le_sqrt (by linarith)
    have hinv_le : (lorentzGraphFactor u x)⁻¹ ≤ (√(1 - δ₀ ^ 2))⁻¹ :=
      inv_anti₀ hfac_pos hfac_le
    rw [graphHyperbolicAngle_apply, hyperbolicAngle_def,
      lorentzInner_graphTimelikeNormal_timelikeUnit, lorentzNorm_graphTimelikeNormal (hsp x),
      lorentzNorm_timelikeUnit, mul_one, neg_neg, div_one]
    exact (Real.arcosh_le_arcosh (inv_pos.mpr (lorentzGraphFactor_pos (hsp x)))
      (inv_pos.mpr hfac_pos)).mpr hinv_le
  · have hsp' := isSpacelikeGraph_iff.mp hsp
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (EuclideanSpace ℝ (Fin n)))
      exact (graphHyperbolicAngle_nonneg (hsp' x)).trans (hM ⟨x, rfl⟩)
    let C := Real.cosh M
    have hC : 1 ≤ C := Real.one_le_cosh M
    let δ := √(1 - C⁻¹ ^ 2)
    have hC_pos : 0 < C := Real.cosh_pos M
    have hδ_lt : δ < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith [inv_pos.mpr hC_pos]
    refine ⟨δ, hδ_lt, fun x ↦ ?_⟩
    have hθ_le : graphHyperbolicAngle u x ≤ M := hM ⟨x, rfl⟩
    have hcosh_le : (lorentzGraphFactor u x)⁻¹ ≤ C := by
      rw [← cosh_graphHyperbolicAngle (hsp' x)]
      exact Real.cosh_le_cosh.mpr
        (by rw [abs_of_nonneg (graphHyperbolicAngle_nonneg (hsp' x)), abs_of_nonneg hM_nonneg]
            exact hθ_le)
    have hfac_ge : C⁻¹ ≤ lorentzGraphFactor u x := by
      rw [inv_le_comm₀ hC_pos (lorentzGraphFactor_pos (hsp' x))]; exact hcosh_le
    have hsq_ge : C⁻¹ ^ 2 ≤ 1 - ‖∇ u x‖ ^ 2 := by
      rw [← sq_lorentzGraphFactor (hsp' x)]
      exact pow_le_pow_left₀ (inv_pos.mpr hC_pos).le hfac_ge 2
    have hnorm_sq : ‖∇ u x‖ ^ 2 ≤ 1 - C⁻¹ ^ 2 := by linarith
    rw [← Real.sqrt_sq (norm_nonneg (∇ u x))]
    exact Real.sqrt_le_sqrt hnorm_sq

end PullbackAndRemark3

end CalibrationForms

end Papers.arxiv_1512_05129
