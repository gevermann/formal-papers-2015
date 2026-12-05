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

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lorentz–Minkowski Space $\mathbb{R}^{n+1}_1 = \mathbb{R}^n \times \mathbb{R}_1$

Linear algebra, spacetime coordinates, causal character, Lorentzian norm, reverse Cauchy–Schwarz,
and hyperbolic angle in Lorentz–Minkowski space $\mathbb{R}^{n+1}_1$.

## Main declarations

- `spatialProj`, `timeCoord`, `mkSpacetime`, `timelikeUnit`, `spatialIncl`, `lorentzInner`,
  `lorentzBilin`, `lorentzInnerCLM`, `HasFDerivAt.lorentzInner`.
- `IsSpacelikeVec`, `IsLightlikeVec`, `IsTimelikeVec`, `IsLorentzOrthogonal`, `lorentzNorm`,
  `InSameTimelikeCone`, `IsFutureDirectedTimelike`, `hyperbolicAngle`.
- `abs_lorentzInner_ge_of_isTimelikeVec`, `abs_lorentzInner_eq_iff_proportional`,
  `existsUnique_hyperbolicAngle`.

## Source correspondence

- `BP_in_Lorentzian__product_revise2.tex`: Section 2, pp. 2–3 (lines 81–94).
-/

@[expose] public section

open Filter Function InnerProductSpace Set
open scoped BigOperators ContDiff RealInnerProductSpace

namespace Papers.arxiv_1512_05129

section LorentzMinkowski
variable {n : ℕ}

/-- Spatial projection $\mathbb{R}^{n+1}_1 \to \mathbb{R}^n$ onto the first $n$ coordinates. -/
noncomputable def spatialProj : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 (fun i ↦ p i.castSucc)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
/-- Unfolding identity for `spatialProj` at `p`. -/
theorem spatialProj_def (p : EuclideanSpace ℝ (Fin (n + 1))) :
    spatialProj p = WithLp.toLp 2 (fun i ↦ p i.castSucc) := by rfl
/-- Coordinate evaluation of `spatialProj`. -/
@[simp, grind =] theorem spatialProj_apply (p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    spatialProj p i = p i.castSucc := by rfl

/-- Time coordinate projection $\mathbb{R}^{n+1}_1 \to \mathbb{R}$ onto `Fin.last n`. -/
noncomputable def timeCoord : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last n)
/-- Unfolding identity for `timeCoord`. -/
theorem timeCoord_def : (timeCoord (n := n)) = EuclideanSpace.proj (Fin.last n) := by rfl
/-- Pointwise evaluation of `timeCoord`. -/
@[simp, grind =] theorem timeCoord_apply (p : EuclideanSpace ℝ (Fin (n + 1))) :
    timeCoord p = p (Fin.last n) := by rfl

/-- Spacetime pair constructor `(x, t) ↦ (x₁, …, xₙ, t)`. -/
def mkSpacetime (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)
/-- Unfolding identity for `mkSpacetime`. -/
theorem mkSpacetime_def (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    mkSpacetime x t = WithLp.toLp 2 (Fin.snoc x.ofLp t) := by rfl
/-- Spatial coordinate `i.castSucc` of `mkSpacetime x t`. -/
@[simp, grind =] theorem mkSpacetime_castSucc (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    mkSpacetime x t i.castSucc = x i := by simp [mkSpacetime]
/-- Time coordinate `Fin.last n` of `mkSpacetime x t`. -/
@[simp, grind =] theorem mkSpacetime_last (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    mkSpacetime x t (Fin.last n) = t := by simp [mkSpacetime]
/-- Spatial projection of `mkSpacetime x t` recovers `x`. -/
@[simp, grind =] theorem spatialProj_mkSpacetime (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialProj (mkSpacetime x t) = x := by ext i; simp
/-- Time coordinate of `mkSpacetime x t` recovers `t`. -/
theorem timeCoord_mkSpacetime (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timeCoord (mkSpacetime x t) = t := by simp
/-- Reassembling `(spatialProj p, timeCoord p)` via `mkSpacetime` recovers `p`. -/
theorem mkSpacetime_spatialProj_timeCoord (p : EuclideanSpace ℝ (Fin (n + 1))) :
    mkSpacetime (spatialProj p) (timeCoord p) = p := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
/-- Additivity of `mkSpacetime` in both components. -/
theorem mkSpacetime_add (x y : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    mkSpacetime (x + y) (s + t) = mkSpacetime x s + mkSpacetime y t := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
/-- Scalar multiplication compatibility of `mkSpacetime`. -/
theorem mkSpacetime_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    mkSpacetime (c • x) (c * t) = c • mkSpacetime x t := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp

/-- Extensionality of spacetime vectors via `spatialProj` and `timeCoord`. -/
theorem spacetime_ext {p q : EuclideanSpace ℝ (Fin (n + 1))}
    (hs : spatialProj p = spatialProj q) (ht : timeCoord p = timeCoord q) : p = q := by
  rw [← mkSpacetime_spatialProj_timeCoord p, ← mkSpacetime_spatialProj_timeCoord q, hs, ht]
/-- `mkSpacetime 0 0` is the zero vector in $\mathbb{R}^{n+1}_1$. -/
@[simp, grind =] theorem mkSpacetime_zero : mkSpacetime (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp

/-- Standard future-pointing unit timelike coordinate vector $\mathbf{e}_{n+1}$. -/
noncomputable def timelikeUnit : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) 1
/-- Unfolding identity for `timelikeUnit`. -/
theorem timelikeUnit_def : (timelikeUnit (n := n)) = EuclideanSpace.single (Fin.last n) 1 := by rfl
/-- Spatial coordinates of `timelikeUnit` vanish. -/
@[simp, grind =] theorem timelikeUnit_castSucc (i : Fin n) :
    (timelikeUnit : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc = 0 := by
  simp [timelikeUnit, Fin.castSucc_ne_last]
/-- Last coordinate of `timelikeUnit` equals `1`. -/
@[simp, grind =] theorem timelikeUnit_last :
    (timelikeUnit : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 1 := by simp [timelikeUnit]
/-- Spatial projection of `timelikeUnit` is `0`. -/
@[simp, grind =] theorem spatialProj_timelikeUnit : spatialProj (timelikeUnit (n := n)) = 0 := by
  ext i; simp
/-- Time coordinate of `timelikeUnit` is `1`. -/
theorem timeCoord_timelikeUnit : timeCoord (timelikeUnit (n := n)) = 1 := by simp

/-- Continuous linear inclusion `x ↦ (x, 0)` of $\mathbb{R}^n$ into $\mathbb{R}^{n+1}_1$. -/
noncomputable def spatialIncl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkSpacetime x 0
      map_add' := fun x y ↦ by rw [← mkSpacetime_add, add_zero]
      map_smul' := fun c x ↦ by simp [← mkSpacetime_smul] }
/-- Unfolding identity for `spatialIncl`. -/
theorem spatialIncl_def (x : EuclideanSpace ℝ (Fin n)) : spatialIncl x = mkSpacetime x 0 := by rfl
/-- Pointwise evaluation of `spatialIncl` as `mkSpacetime x 0`. -/
@[simp, grind =] theorem spatialIncl_apply (x : EuclideanSpace ℝ (Fin n)) :
    spatialIncl x = mkSpacetime x 0 := by rfl
/-- Decomposition `mkSpacetime x t = spatialIncl x + t • timelikeUnit`. -/
theorem mkSpacetime_eq_spatialIncl_add_smul (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    mkSpacetime x t = spatialIncl x + t • timelikeUnit := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp

/-- Fréchet derivative of `spatialProj` at `p`. -/
theorem hasFDerivAt_spatialProj (p : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt spatialProj (spatialProj (n := n)) p := spatialProj.hasFDerivAt
/-- Fréchet derivative of `timeCoord` at `p`. -/
theorem hasFDerivAt_timeCoord (p : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt timeCoord (timeCoord (n := n)) p := timeCoord.hasFDerivAt
/-- Fréchet derivative rule for `y ↦ mkSpacetime (g y) (h y)`. -/
theorem hasFDerivAt_mkSpacetime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin n)} {h : E → ℝ}
    {dg : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {dh : E →L[ℝ] ℝ} {z : E}
    (hg : HasFDerivAt g dg z) (hh : HasFDerivAt h dh z) :
    HasFDerivAt (fun y ↦ mkSpacetime (g y) (h y))
      (spatialIncl.comp dg + dh.smulRight timelikeUnit) z := by
  rw [funext fun y ↦ mkSpacetime_eq_spatialIncl_add_smul (g y) (h y)]
  exact (spatialIncl.hasFDerivAt.comp z hg).fun_add (hh.smul_const timelikeUnit)
/-- Pointwise smoothness of `y ↦ mkSpacetime (g y) (h y)`. -/
theorem contDiffAt_mkSpacetime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {g : E → EuclideanSpace ℝ (Fin n)} {h : E → ℝ} {z : E}
    (hg : ContDiffAt ℝ k g z) (hh : ContDiffAt ℝ k h z) :
    ContDiffAt ℝ k (fun y ↦ mkSpacetime (g y) (h y)) z := by
  rw [funext fun y ↦ mkSpacetime_eq_spatialIncl_add_smul (g y) (h y)]
  exact (spatialIncl.contDiff.contDiffAt.comp z hg).add (hh.smul contDiffAt_const)
/-- Global smoothness of `y ↦ mkSpacetime (g y) (h y)`. -/
theorem contDiff_mkSpacetime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {g : E → EuclideanSpace ℝ (Fin n)} {h : E → ℝ}
    (hg : ContDiff ℝ k g) (hh : ContDiff ℝ k h) :
    ContDiff ℝ k (fun y ↦ mkSpacetime (g y) (h y)) := by
  rw [funext fun y ↦ mkSpacetime_eq_spatialIncl_add_smul (g y) (h y)]
  exact (spatialIncl.contDiff.comp hg).add (hh.smul contDiff_const)

/-- Lorentz–Minkowski scalar product $\langle x, y\rangle = \langle x_S, y_S\rangle - x_T y_T$. -/
noncomputable def lorentzInner (x y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ⟪spatialProj x, spatialProj y⟫_ℝ - timeCoord x * timeCoord y
/-- Unfolding identity for `lorentzInner`. -/
theorem lorentzInner_def (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x y = ⟪spatialProj x, spatialProj y⟫_ℝ - timeCoord x * timeCoord y := by rfl
/-- Symmetry of `lorentzInner`. -/
theorem lorentzInner_comm (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x y = lorentzInner y x := by
  rw [lorentzInner_def, lorentzInner_def, real_inner_comm, mul_comm]
/-- Left zero law for `lorentzInner`. -/
@[simp, grind =] theorem lorentzInner_zero_left (y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner 0 y = 0 := by simp [lorentzInner]
/-- Right zero law for `lorentzInner`. -/
@[simp, grind =] theorem lorentzInner_zero_right (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x 0 = 0 := by simp [lorentzInner]
/-- Left additivity of `lorentzInner`. -/
theorem lorentzInner_add_left (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner (x + y) z = lorentzInner x z + lorentzInner y z := by
  simp only [lorentzInner_def, map_add, inner_add_left]; ring
/-- Right additivity of `lorentzInner`. -/
theorem lorentzInner_add_right (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x (y + z) = lorentzInner x y + lorentzInner x z := by
  simp only [lorentzInner_def, map_add, inner_add_right]; ring
/-- Left negation law for `lorentzInner`. -/
@[simp, grind =] theorem lorentzInner_neg_left (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner (-x) y = -lorentzInner x y := by
  simp only [lorentzInner_def, map_neg, inner_neg_left]; ring
/-- Right negation law for `lorentzInner`. -/
@[simp, grind =] theorem lorentzInner_neg_right (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x (-y) = -lorentzInner x y := by
  simp only [lorentzInner_def, map_neg, inner_neg_right]; ring
/-- Left subtraction law for `lorentzInner`. -/
theorem lorentzInner_sub_left (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner (x - y) z = lorentzInner x z - lorentzInner y z := by
  rw [sub_eq_add_neg, lorentzInner_add_left, lorentzInner_neg_left, sub_eq_add_neg]
/-- Right subtraction law for `lorentzInner`. -/
theorem lorentzInner_sub_right (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x (y - z) = lorentzInner x y - lorentzInner x z := by
  rw [sub_eq_add_neg, lorentzInner_add_right, lorentzInner_neg_right, sub_eq_add_neg]
/-- Left scalar linearity of `lorentzInner`. -/
theorem lorentzInner_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner (c • x) y = c * lorentzInner x y := by
  simp only [lorentzInner_def, map_smul, real_inner_smul_left, smul_eq_mul]; ring
/-- Right scalar linearity of `lorentzInner`. -/
theorem lorentzInner_smul_right (c : ℝ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x (c • y) = c * lorentzInner x y := by
  simp only [lorentzInner_def, map_smul, real_inner_smul_right, smul_eq_mul]; ring
/-- Pairing with `timelikeUnit` on the right extracts `-timeCoord x`. -/
@[simp, grind =] theorem lorentzInner_timelikeUnit_right (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x timelikeUnit = -timeCoord x := by simp [lorentzInner]
/-- Pairing with `timelikeUnit` on the left extracts `-timeCoord x`. -/
@[simp, grind =] theorem lorentzInner_timelikeUnit_left (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner timelikeUnit x = -timeCoord x := by simp [lorentzInner]
/-- Self-pairing formula `lorentzInner x x = ‖spatialProj x‖ ^ 2 - timeCoord x ^ 2`. -/
theorem lorentzInner_self (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInner x x = ‖spatialProj x‖ ^ 2 - timeCoord x ^ 2 := by
  rw [lorentzInner_def, real_inner_self_eq_norm_sq]; ring
/-- Explicit coordinate sum expansion of `lorentzInner`. -/
theorem lorentzInner_eq_sum (x y : EuclideanSpace ℝ (Fin (n + 1))) : lorentzInner x y =
    (∑ i : Fin n, x i.castSucc * y i.castSucc) - x (Fin.last n) * y (Fin.last n) := by
  rw [lorentzInner_def, PiLp.inner_apply, timeCoord_apply, timeCoord_apply]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm])
/-- Identification of `lorentzInner` with `PseudoEuclidean.signedInner` of index `1`. -/
theorem lorentzInner_eq_signedInner (x y : EuclideanSpace ℝ (Fin (n + 1))) : lorentzInner x y =
    PseudoEuclidean.signedInner (PseudoEuclidean.pseudoEuclideanSign (n + 1) 1) x.ofLp y.ofLp := by
  rw [PseudoEuclidean.signedInner_apply, Fin.sum_univ_castSucc, lorentzInner_eq_sum]
  have hcast (i : Fin n) : PseudoEuclidean.pseudoEuclideanSign (n + 1) 1 i.castSucc = 1 := by
    simp [PseudoEuclidean.pseudoEuclideanSign_apply, i.isLt]
  have hlast : PseudoEuclidean.pseudoEuclideanSign (n + 1) 1 (Fin.last n) = -1 := by
    simp [PseudoEuclidean.pseudoEuclideanSign_apply]
  simp_rw [hcast, hlast, one_mul]; ring

/-- Evaluation of `lorentzInner` on `mkSpacetime` pairs. -/
@[simp, grind =] theorem lorentzInner_mkSpacetime (x y : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    lorentzInner (mkSpacetime x s) (mkSpacetime y t) = ⟪x, y⟫_ℝ - s * t := by simp [lorentzInner]
/-- Self-pairing of `timelikeUnit` equals `-1`. -/
theorem lorentzInner_timelikeUnit_self :
    lorentzInner (timelikeUnit (n := n)) timelikeUnit = -1 := by simp

/-- Lorentz–Minkowski scalar product packaged as an `ℝ`-bilinear form on $\mathbb{R}^{n+1}_1$. -/
noncomputable def lorentzBilin : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  LinearMap.mk₂ ℝ lorentzInner lorentzInner_add_left lorentzInner_smul_left
    lorentzInner_add_right lorentzInner_smul_right
/-- Unfolding identity for `lorentzBilin`. -/
theorem lorentzBilin_def : (lorentzBilin (n := n)) =
    LinearMap.mk₂ ℝ lorentzInner lorentzInner_add_left lorentzInner_smul_left
      lorentzInner_add_right lorentzInner_smul_right := by rfl
/-- Evaluation of `lorentzBilin` equals `lorentzInner`. -/
@[simp, grind =] theorem lorentzBilin_apply (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzBilin x y = lorentzInner x y := by rfl
/-- Symmetry of `lorentzBilin`. -/
theorem isSymm_lorentzBilin : (lorentzBilin (n := n)).IsSymm := ⟨fun x y ↦ lorentzInner_comm x y⟩

/-- Nondegeneracy of `lorentzInner`: `∀ y, lorentzInner x y = 0` holds iff `x = 0`. -/
theorem lorentzInner_eq_zero_forall_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    (∀ y, lorentzInner x y = 0) ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx y ↦ by simp [hx]⟩
  have htest := h (mkSpacetime (spatialProj x) (-timeCoord x))
  rw [lorentzInner_def, spatialProj_mkSpacetime, timeCoord_mkSpacetime,
    real_inner_self_eq_norm_sq] at htest
  have hs : ‖spatialProj x‖ ^ 2 = 0 := by nlinarith [sq_nonneg (timeCoord x)]
  have ht : timeCoord x = 0 := by nlinarith [sq_nonneg ‖spatialProj x‖]
  exact spacetime_ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hs)) ht

/-- Continuous linear functional `y ↦ lorentzInner x y` on $\mathbb{R}^{n+1}_1$. -/
noncomputable def lorentzInnerCLM (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  (innerSL ℝ (spatialProj x)).comp spatialProj - timeCoord x • timeCoord
/-- Unfolding identity for `lorentzInnerCLM`. -/
theorem lorentzInnerCLM_def (x : EuclideanSpace ℝ (Fin (n + 1))) : lorentzInnerCLM x =
    (innerSL ℝ (spatialProj x)).comp spatialProj - timeCoord x • timeCoord := by rfl
/-- Evaluation of `lorentzInnerCLM x` at `y` gives `lorentzInner x y`. -/
@[simp, grind =] theorem lorentzInnerCLM_apply (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzInnerCLM x y = lorentzInner x y := by simp [lorentzInnerCLM, lorentzInner]

/-- Fréchet derivative product rule for `y ↦ lorentzInner (f y) (g y)`. -/
theorem HasFDerivAt.lorentzInner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin (n + 1))}
    {df dg : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {z : E}
    (hf : HasFDerivAt f df z) (hg : HasFDerivAt g dg z) :
    HasFDerivAt (fun y ↦ lorentzInner (f y) (g y))
      ((lorentzInnerCLM (g z)).comp df + (lorentzInnerCLM (f z)).comp dg) z := by
  have hs := (spatialProj.hasFDerivAt.comp z hf).inner ℝ (spatialProj.hasFDerivAt.comp z hg)
  have ht := (timeCoord.hasFDerivAt.comp z hf).fun_mul (timeCoord.hasFDerivAt.comp z hg)
  refine (hs.fun_sub ht).congr_fderiv ?_; ext v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, lorentzInnerCLM_apply, lorentzInner_def,
    Function.comp_apply, smul_eq_mul]
  rw [real_inner_comm (spatialProj (df v))]; ring

/-! ### Causal character, Lorentzian norm, reverse Cauchy–Schwarz, and hyperbolic angle -/

section CausalDefs
/-- A vector $x \in \mathbb{R}^{n+1}_1$ is spacelike if $\langle x, x\rangle > 0$. -/
def IsSpacelikeVec (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop := 0 < lorentzInner x x
/-- Unfolding identity for `IsSpacelikeVec`. -/
theorem isSpacelikeVec_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsSpacelikeVec x = (0 < lorentzInner x x) := by rfl
/-- A vector $x \in \mathbb{R}^{n+1}_1$ is lightlike if $x \neq 0$ and $\langle x, x\rangle = 0$. -/
def IsLightlikeVec (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop := x ≠ 0 ∧ lorentzInner x x = 0
/-- Unfolding identity for `IsLightlikeVec`. -/
theorem isLightlikeVec_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsLightlikeVec x = (x ≠ 0 ∧ lorentzInner x x = 0) := by rfl
/-- A vector $x \in \mathbb{R}^{n+1}_1$ is timelike if $\langle x, x\rangle < 0$. -/
def IsTimelikeVec (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop := lorentzInner x x < 0
/-- Unfolding identity for `IsTimelikeVec`. -/
theorem isTimelikeVec_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsTimelikeVec x = (lorentzInner x x < 0) := by rfl
/-- Two vectors in $\mathbb{R}^{n+1}_1$ are Lorentzian orthogonal if $\langle x, y\rangle = 0$. -/
def IsLorentzOrthogonal (x y : EuclideanSpace ℝ (Fin (n + 1))) : Prop := lorentzInner x y = 0
/-- Unfolding identity for `IsLorentzOrthogonal`. -/
theorem isLorentzOrthogonal_def (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    IsLorentzOrthogonal x y = (lorentzInner x y = 0) := by rfl
/-- Lorentzian norm $\|x\| = \sqrt{|\langle x, x\rangle|}$ of $x \in \mathbb{R}^{n+1}_1$. -/
noncomputable def lorentzNorm (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := √(|lorentzInner x x|)
/-- Unfolding identity for `lorentzNorm`. -/
theorem lorentzNorm_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzNorm x = √(|lorentzInner x x|) := by rfl
/-- Nonnegativity of `lorentzNorm`. -/
theorem lorentzNorm_nonneg (x : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ lorentzNorm x :=
  Real.sqrt_nonneg _
/-- `lorentzNorm` is invariant under negation. -/
@[simp, grind =] theorem lorentzNorm_neg (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lorentzNorm (-x) = lorentzNorm x := by simp [lorentzNorm]
/-- Two timelike vectors lie in the same timelike cone when $\langle x, y\rangle < 0$. -/
def InSameTimelikeCone (x y : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  IsTimelikeVec x ∧ IsTimelikeVec y ∧ lorentzInner x y < 0
/-- Unfolding identity for `InSameTimelikeCone`. -/
theorem inSameTimelikeCone_def (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    InSameTimelikeCone x y = (IsTimelikeVec x ∧ IsTimelikeVec y ∧ lorentzInner x y < 0) := by rfl
/-- A timelike vector $x$ is future-directed if $x$ and $\mathbf{e}_{n+1}$ lie in the same cone. -/
def IsFutureDirectedTimelike (x : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  InSameTimelikeCone x timelikeUnit
/-- Unfolding identity for `IsFutureDirectedTimelike`. -/
theorem isFutureDirectedTimelike_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsFutureDirectedTimelike x = InSameTimelikeCone x timelikeUnit := by rfl
/-- Hyperbolic angle $\varphi = \mathrm{arcosh}(-\langle x, y\rangle / (\|x\| \|y\|))$. -/
noncomputable def hyperbolicAngle (x y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.arcosh (-lorentzInner x y / (lorentzNorm x * lorentzNorm y))
/-- Unfolding identity for `hyperbolicAngle`. -/
theorem hyperbolicAngle_def (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicAngle x y = Real.arcosh (-lorentzInner x y / (lorentzNorm x * lorentzNorm y)) := by
  rfl
/-- Symmetry of `hyperbolicAngle`. -/
theorem hyperbolicAngle_comm (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicAngle x y = hyperbolicAngle y x := by
  rw [hyperbolicAngle_def, hyperbolicAngle_def, lorentzInner_comm, mul_comm (lorentzNorm x)]
end CausalDefs

/-- Equivalence unfolding `IsSpacelikeVec`. -/
@[simp, grind =] theorem isSpacelikeVec_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    IsSpacelikeVec x ↔ 0 < lorentzInner x x := by rfl
/-- Equivalence unfolding `IsLightlikeVec`. -/
@[simp, grind =] theorem isLightlikeVec_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    IsLightlikeVec x ↔ x ≠ 0 ∧ lorentzInner x x = 0 := by rfl
/-- Equivalence unfolding `IsTimelikeVec`. -/
@[simp, grind =] theorem isTimelikeVec_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    IsTimelikeVec x ↔ lorentzInner x x < 0 := by rfl
/-- Equivalence unfolding `IsLorentzOrthogonal`. -/
@[simp, grind =] theorem isLorentzOrthogonal_iff {x y : EuclideanSpace ℝ (Fin (n + 1))} :
    IsLorentzOrthogonal x y ↔ lorentzInner x y = 0 := by rfl
/-- Equivalence unfolding `InSameTimelikeCone`. -/
@[simp, grind =] theorem inSameTimelikeCone_iff {x y : EuclideanSpace ℝ (Fin (n + 1))} :
    InSameTimelikeCone x y ↔ IsTimelikeVec x ∧ IsTimelikeVec y ∧ lorentzInner x y < 0 := by rfl
/-- Characterization of future-directed timelike vectors by $x$ timelike and $x_{n+1} > 0$. -/
@[simp, grind =] theorem isFutureDirectedTimelike_iff {x : EuclideanSpace ℝ (Fin (n + 1))} :
    IsFutureDirectedTimelike x ↔ IsTimelikeVec x ∧ 0 < timeCoord x := by
  simp [isFutureDirectedTimelike_def]

/-- `timelikeUnit` is a timelike vector. -/
theorem isTimelikeVec_timelikeUnit : IsTimelikeVec (timelikeUnit (n := n)) := by simp
/-- `lorentzNorm` of zero is zero. -/
@[simp, grind =] theorem lorentzNorm_zero :
    lorentzNorm (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by simp [lorentzNorm]
/-- `timelikeUnit` has unit Lorentzian norm. -/
@[simp, grind =] theorem lorentzNorm_timelikeUnit : lorentzNorm (timelikeUnit (n := n)) = 1 := by
  simp [lorentzNorm]
/-- `timelikeUnit` is future-directed timelike. -/
theorem isFutureDirectedTimelike_timelikeUnit :
    IsFutureDirectedTimelike (timelikeUnit (n := n)) := by simp

section TimelikeTheorems
variable {x y : EuclideanSpace ℝ (Fin (n + 1))}
/-- Every spacelike vector is nonzero. -/
theorem IsSpacelikeVec.ne_zero (hx : IsSpacelikeVec x) : x ≠ 0 := by rintro rfl; simp at hx
/-- Every lightlike vector is nonzero. -/
theorem IsLightlikeVec.ne_zero (hx : IsLightlikeVec x) : x ≠ 0 := hx.1
/-- Every timelike vector is nonzero. -/
theorem IsTimelikeVec.ne_zero (hx : IsTimelikeVec x) : x ≠ 0 := by rintro rfl; simp at hx
/-- Every timelike vector has strictly nonzero time coordinate. -/
theorem IsTimelikeVec.timeCoord_ne_zero (hx : IsTimelikeVec x) : timeCoord x ≠ 0 := by
  intro ht; rw [isTimelikeVec_iff, lorentzInner_self, ht] at hx
  nlinarith [sq_nonneg ‖spatialProj x‖]
/-- Symmetry of Lorentzian orthogonality. -/
theorem IsLorentzOrthogonal.symm (h : IsLorentzOrthogonal x y) : IsLorentzOrthogonal y x := by
  rwa [isLorentzOrthogonal_iff, lorentzInner_comm]
/-- On spacelike vectors, `lorentzNorm x = √(lorentzInner x x)`. -/
theorem lorentzNorm_of_isSpacelikeVec (hx : IsSpacelikeVec x) :
    lorentzNorm x = √(lorentzInner x x) := by rw [lorentzNorm_def, abs_of_pos hx]
/-- On timelike vectors, `lorentzNorm x = √(-lorentzInner x x)`. -/
theorem lorentzNorm_of_isTimelikeVec (hx : IsTimelikeVec x) :
    lorentzNorm x = √(-lorentzInner x x) := by rw [lorentzNorm_def, abs_of_neg hx]
/-- Strict positivity of `lorentzNorm` on timelike vectors. -/
theorem IsTimelikeVec.lorentzNorm_pos (hx : IsTimelikeVec x) : 0 < lorentzNorm x := by
  rw [lorentzNorm_of_isTimelikeVec hx]; exact Real.sqrt_pos.mpr (neg_pos.mpr hx)
/-- Symmetry of `InSameTimelikeCone`. -/
theorem InSameTimelikeCone.symm (h : InSameTimelikeCone x y) : InSameTimelikeCone y x :=
  ⟨h.2.1, h.1, lorentzInner_comm y x ▸ h.2.2⟩

/-- Any two future-directed timelike vectors lie in the same timelike cone. -/
theorem inSameTimelikeCone_of_isFutureDirectedTimelike
    (hx : IsFutureDirectedTimelike x) (hy : IsFutureDirectedTimelike y) :
    InSameTimelikeCone x y := by
  rcases isFutureDirectedTimelike_iff.mp hx with ⟨htx, _⟩
  rcases isFutureDirectedTimelike_iff.mp hy with ⟨hty, _⟩
  refine ⟨htx, hty, ?_⟩
  have hnx : ‖spatialProj x‖ < timeCoord x := by
    have : ‖spatialProj x‖ ^ 2 < timeCoord x ^ 2 := by
      have h := htx; rw [isTimelikeVec_iff, lorentzInner_self] at h; linarith
    nlinarith [norm_nonneg (spatialProj x)]
  have hny : ‖spatialProj y‖ < timeCoord y := by
    have : ‖spatialProj y‖ ^ 2 < timeCoord y ^ 2 := by
      have h := hty; rw [isTimelikeVec_iff, lorentzInner_self] at h; linarith
    nlinarith [norm_nonneg (spatialProj y)]
  have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm (spatialProj x) (spatialProj y))
  have hmul := mul_lt_mul'' hnx hny (norm_nonneg _) (norm_nonneg _)
  rw [lorentzInner_def]; linarith

private theorem lorentz_discriminant_identity (hy : timeCoord y ≠ 0) :
    lorentzInner x y ^ 2 - (-lorentzInner x x) * (-lorentzInner y y) =
      (-lorentzInner y y) * ‖spatialProj (x - (timeCoord x / timeCoord y) • y)‖ ^ 2 +
        ((-lorentzInner y y) * (timeCoord x / timeCoord y) + lorentzInner x y) ^ 2 := by
  set c := timeCoord x / timeCoord y
  have htc : timeCoord (x - c • y) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, c]; exact sub_eq_zero.mpr (div_mul_cancel₀ _ hy).symm
  have hw : ‖spatialProj (x - c • y)‖ ^ 2 =
      lorentzInner x x - 2 * c * lorentzInner x y + c ^ 2 * lorentzInner y y := by
    have h1 := lorentzInner_self (x - c • y); rw [htc, zero_pow two_ne_zero, sub_zero] at h1
    rw [← h1, lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right,
      lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_comm y x]; ring
  rw [hw]; ring

/-- **Reverse Cauchy–Schwarz inequality** for timelike vectors in $\mathbb{R}^{n+1}_1$. -/
theorem abs_lorentzInner_ge_of_isTimelikeVec (hx : IsTimelikeVec x) (hy : IsTimelikeVec y) :
    √(-lorentzInner x x) * √(-lorentzInner y y) ≤ |lorentzInner x y| := by
  have hxpos : 0 < -lorentzInner x x := neg_pos.mpr hx
  have hypos : 0 < -lorentzInner y y := neg_pos.mpr hy
  have hdisc := lorentz_discriminant_identity (x := x) hy.timeCoord_ne_zero
  have hsq : (-lorentzInner x x) * (-lorentzInner y y) ≤ |lorentzInner x y| ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg ‖spatialProj (x - (timeCoord x / timeCoord y) • y)‖,
      sq_nonneg ((-lorentzInner y y) * (timeCoord x / timeCoord y) + lorentzInner x y)]
  rw [← Real.sqrt_mul hxpos.le, ← Real.sqrt_sq (abs_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Reverse Cauchy–Schwarz inequality stated in terms of `lorentzNorm`. -/
theorem lorentzNorm_mul_le_abs_lorentzInner (hx : IsTimelikeVec x) (hy : IsTimelikeVec y) :
    lorentzNorm x * lorentzNorm y ≤ |lorentzInner x y| := by
  rw [lorentzNorm_of_isTimelikeVec hx, lorentzNorm_of_isTimelikeVec hy]
  exact abs_lorentzInner_ge_of_isTimelikeVec hx hy

/-- **Equality case of Lorentzian reverse Cauchy–Schwarz**: equality holds iff $x$ and $y$ are
proportional. -/
theorem abs_lorentzInner_eq_iff_proportional (hx : IsTimelikeVec x) (hy : IsTimelikeVec y) :
    |lorentzInner x y| = √(-lorentzInner x x) * √(-lorentzInner y y) ↔ ∃ c : ℝ, x = c • y := by
  have hxpos : 0 < -lorentzInner x x := neg_pos.mpr hx
  have hypos : 0 < -lorentzInner y y := neg_pos.mpr hy
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hsq : lorentzInner x y ^ 2 = (-lorentzInner x x) * (-lorentzInner y y) := by
      have h1 := congrArg (· ^ 2) heq
      simpa only [sq_abs, mul_pow, Real.sq_sqrt hxpos.le, Real.sq_sqrt hypos.le] using h1
    have hdisc := lorentz_discriminant_identity (x := x) hy.timeCoord_ne_zero
    rw [hsq, sub_self] at hdisc; set c := timeCoord x / timeCoord y
    have hsp_sq : ‖spatialProj (x - c • y)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖spatialProj (x - c • y)‖,
        sq_nonneg ((-lorentzInner y y) * c + lorentzInner x y)]
    have hsp : spatialProj (x - c • y) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsp_sq)
    have htc : timeCoord (x - c • y) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, c]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hy.timeCoord_ne_zero).symm
    exact ⟨c, sub_eq_zero.mp (spacetime_ext (by simpa using hsp) (by simpa using htc))⟩
  · rintro ⟨c, rfl⟩
    rw [lorentzInner_smul_left, lorentzInner_smul_left, lorentzInner_smul_right, abs_mul,
      abs_of_neg hy, show -(c * (c * lorentzInner y y)) = c ^ 2 * (-lorentzInner y y) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, mul_assoc, ← Real.sqrt_mul hypos.le,
      Real.sqrt_mul_self hypos.le]

private theorem one_le_neg_lorentzInner_div (h : InSameTimelikeCone x y) :
    1 ≤ -lorentzInner x y / (lorentzNorm x * lorentzNorm y) := by
  rcases h with ⟨hx, hy, hxy⟩
  rw [one_le_div (mul_pos hx.lorentzNorm_pos hy.lorentzNorm_pos), ← abs_of_neg hxy]
  exact lorentzNorm_mul_le_abs_lorentzInner hx hy
/-- Nonnegativity of `hyperbolicAngle x y` when $x, y$ lie in the same timelike cone. -/
theorem hyperbolicAngle_nonneg (h : InSameTimelikeCone x y) : 0 ≤ hyperbolicAngle x y :=
  Real.arcosh_nonneg (one_le_neg_lorentzInner_div h)
/-- Evaluation of $\cosh(\mathrm{hyperbolicAngle}\; x\; y)$ for $x, y$ in the same timelike cone. -/
theorem cosh_hyperbolicAngle (h : InSameTimelikeCone x y) :
    Real.cosh (hyperbolicAngle x y) = -lorentzInner x y / (lorentzNorm x * lorentzNorm y) :=
  Real.cosh_arcosh (one_le_neg_lorentzInner_div h)
/-- Identity $\langle x, y\rangle = -\|x\| \|y\| \cosh\varphi$ for `hyperbolicAngle x y`. -/
theorem lorentzInner_eq_neg_mul_cosh_hyperbolicAngle (h : InSameTimelikeCone x y) :
    lorentzInner x y = -lorentzNorm x * lorentzNorm y * Real.cosh (hyperbolicAngle x y) := by
  have hx0 := h.1.lorentzNorm_pos.ne'; have hy0 := h.2.1.lorentzNorm_pos.ne'
  rw [cosh_hyperbolicAngle h]; field_simp [hx0, hy0]
/-- **Existence and uniqueness of the hyperbolic angle** for vectors in the same timelike cone. -/
theorem existsUnique_hyperbolicAngle (h : InSameTimelikeCone x y) :
    ∃! φ : ℝ, 0 ≤ φ ∧ lorentzInner x y = -lorentzNorm x * lorentzNorm y * Real.cosh φ := by
  refine ⟨hyperbolicAngle x y,
    ⟨hyperbolicAngle_nonneg h, lorentzInner_eq_neg_mul_cosh_hyperbolicAngle h⟩, ?_⟩
  rintro φ ⟨hφ, heq⟩
  have hx0 := h.1.lorentzNorm_pos.ne'; have hy0 := h.2.1.lorentzNorm_pos.ne'
  have hcosh : Real.cosh φ = -lorentzInner x y / (lorentzNorm x * lorentzNorm y) := by
    rw [heq]; field_simp [hx0, hy0]
  rw [hyperbolicAngle_def, ← hcosh, Real.arcosh_cosh hφ]
end TimelikeTheorems

end LorentzMinkowski

end Papers.arxiv_1512_05129
