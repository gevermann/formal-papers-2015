module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_02762.GrassmannianCurves
public import Papers.arxiv_1510_02762.PiconeAndPositivity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# One-Dimensional Higher-Order Variational Geometry, Eswaran Identities, and Jacobi Curves

Formalizes §3.1–3.2 of `arXiv:1510.02762v1` (lines 370–539):
- 1D Jacobi differential operator `jacobiOpOneDim` (Eq. (3.2)) and solution predicate
  `IsJacobiSolOneDimOn`, together with its equivalence `isJacobiSolOneDimOn_iff_isJacobiSolOn`
  to the canonical `oneDimQuadraticLagrangian` in `QuadraticLagrangian k 1`.
- 1D sub-Wronskian `subWronskianOneDim`, determinant `subWronskianDetOneDim` (Eq. (3.4)),
  conjugate-point predicates `IsConjugateOneDim` and `IsConjugatePointOneDim` (Definition 3.1),
  their equivalence with `IsConjugateToLeft` / `IsConjugatePoint`, and Eswaran's positivity
  theorem `positivity_dim1` (Theorem 3.2).
- Eswaran--Eastham identities (Theorem 3.3, Eq. (3.5)): augmented Wronskian
  `wronskianAugOneDim`, explicit rational remainder `eswaranRemainderOneDim`, and
  `eswaran_identity` giving both the total-derivative decomposition and vanishing of `R(tStar)`.
- Projective and gauge invariance (`subWronskianDetOneDim_linear_comb` and
  `subWronskianDetOneDim_smul_fun`).
- 1D Jacobi curves (§3.2): base frame `oneDimBaseFrame`, base curve `oneDimBaseCurve`,
  divisible-Grassmannian fanning property `isFanningDivisible_oneDimBaseFrame`
  (Proposition 3.4), prolonged Jacobi frame `oneDimJacobiFrame` and curve
  `oneDimJacobiCurve` (Definition 3.5), vertical subspace `verticalSubspaceOneDim`, geometric
  positivity criterion `positivity_dim1_of_jacobiCurve_disjoint` (Theorem 3.6), rank-one theorem
  `grassmannCurveRank_oneDimJacobiCurve_eq_one` (Proposition 3.7), and existence of a
  `2k`-element fundamental system `exists_symplectic_fundamental_jacobi_oneDim`.

## Source correspondence (`main.tex`)

- §3 (Eq. (3.2), L383–392): `jacobiOpOneDim`, `IsJacobiSolOneDimOn`,
  `isJacobiSolOneDimOn_iff_isJacobiSolOn`.
- §3.1 (Definition 3.1, Theorem 3.2, Eqs. (3.3)–(3.4), L394–419): `subWronskianOneDim`,
  `subWronskianDetOneDim`, `IsConjugateOneDim`, `IsConjugatePointOneDim`,
  `isConjugateOneDim_iff_isConjugateToLeft`, `isConjugateOneDim_iff_isConjugatePoint`,
  `positivity_dim1`.
- §3.1 (Theorem 3.3, Eq. (3.5), L421–449): `wronskianAugOneDim`, `eswaranRemainderOneDim`,
  `eswaranRemainderOneDim_eq_zero_of_vanish`, `eswaran_identity`.
- §3.2 (L467–478): `subWronskianDetOneDim_linear_comb`, `subWronskianDetOneDim_smul_fun`.
- §3.2 (Proposition 3.4, Definition 3.5, Theorem 3.6, Proposition 3.7, L480–535):
  `oneDimBaseFrame`, `oneDimBaseCurve`, `isFanningDivisible_oneDimBaseFrame`, `oneDimJacobiFrame`,
  `oneDimJacobiCurve`, `verticalSubspaceOneDim`, `verticalSubspaceOneDim_eq_jacobiCurve_left`,
  `positivity_dim1_of_jacobiCurve_disjoint`, `grassmannCurveRank_oneDimJacobiCurve_eq_one`,
  `exists_symplectic_fundamental_jacobi_oneDim`.

## Formalization notes

- L506 writes `\dot{\sigma}_1` in the `(k, 2)` entry (last row of the first `k`-row block) of
  `\mathcal{A}(t)` instead of `\dot{\sigma}_k`; `oneDimJacobiFrame` uses
  `iteratedDerivWithin j.1 (σ i) (Set.Icc a b) t` for all `i`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1510_02762

section Helpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def constFin1CLE : ℝ ≃L[ℝ] (Fin 1 → ℝ) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_id
  continuous_invFun := continuous_apply 0

private lemma contDiffOn_constFin1_iff {m : ℕ∞ω} {h : ℝ → ℝ} {s : Set ℝ} :
    ContDiffOn ℝ m (fun τ (_ : Fin 1) ↦ h τ) s ↔ ContDiffOn ℝ m h s :=
  ⟨fun hh ↦ constFin1CLE.symm.contDiff.comp_contDiffOn hh,
   fun hh ↦ constFin1CLE.contDiff.comp_contDiffOn hh⟩

private lemma derivWithin_constFin1 (g : ℝ → ℝ) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {t : ℝ} (ht : t ∈ s) :
    derivWithin (fun τ (_ : Fin 1) ↦ g τ) s t = fun _ ↦ derivWithin g s t := by
  have hcomp : (fun τ (_ : Fin 1) ↦ g τ) = constFin1CLE ∘ g := rfl
  simp only [derivWithin, hcomp, constFin1CLE.comp_fderivWithin (hs t ht)]
  ext i; rfl

private lemma iteratedDerivWithin_constFin1 (h : ℝ → ℝ) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (j : ℕ) {t : ℝ} (ht : t ∈ s) :
    iteratedDerivWithin j (fun τ (_ : Fin 1) ↦ h τ) s t =
      fun _ ↦ iteratedDerivWithin j h s t := by
  induction j generalizing t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ j ih =>
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hcongr : Set.EqOn (iteratedDerivWithin j (fun τ (_ : Fin 1) ↦ h τ) s)
          (fun τ _ ↦ iteratedDerivWithin j h s τ) s := fun τ hτ ↦ ih hτ
      rw [derivWithin_congr hcongr (ih ht)]
      exact derivWithin_constFin1 (iteratedDerivWithin j h s) hs ht

private lemma linearIndependent_constFin1_iff {ι : Type*} (a b : ℝ) (σ : ι → ℝ → ℝ) :
    LinearIndependent ℝ (fun i (τ : Set.Icc a b) (_ : Fin 1) ↦ σ i τ.1) ↔
      LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1) := by
  constructor
  · intro h; rw [linearIndependent_iff'] at h ⊢; intro s c hc i hi
    exact h s c (funext fun τ ↦ funext fun _ ↦
      by simpa [Finset.sum_apply] using congrFun hc τ) i hi
  · intro h; rw [linearIndependent_iff'] at h ⊢; intro s c hc i hi
    exact h s c (funext fun τ ↦
      by simpa [Finset.sum_apply] using congrFun (congrFun hc τ) 0) i hi

private lemma iteratedDerivWithin_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m r : ℕ) (f : ℝ → E) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin r f s) s x = iteratedDerivWithin (m + r) f s x := by
  rw [iteratedDerivWithin_eq_iterate, show iteratedDerivWithin r f s =
      (fun g : ℝ → E ↦ derivWithin g s)^[r] f from funext fun _ ↦ iteratedDerivWithin_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDerivWithin_eq_iterate]

private lemma contDiffOn_iteratedDerivWithin_of_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m r : ℕ} {f : ℝ → E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ (m + r : ℕ) f s) : ContDiffOn ℝ m (iteratedDerivWithin r f s) s := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs] at hf ⊢
  have hiter : ∀ j, iteratedDerivWithin j (iteratedDerivWithin r f s) s =
      iteratedDerivWithin (j + r) f s :=
    fun j ↦ funext (iteratedDerivWithin_iteratedDerivWithin j r f s)
  exact ⟨fun j _ ↦ by simpa only [hiter j] using hf.1 (j + r) (by omega),
    fun j _ ↦ by simpa only [hiter j] using hf.2 (j + r) (by omega)⟩

private lemma hasDerivWithinAt_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) {r : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin r f (Set.Icc a b))
      (iteratedDerivWithin (r + 1) f (Set.Icc a b) t) (Set.Icc a b) t := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (iteratedDerivWithin r f (Set.Icc a b)) (Set.Icc a b) :=
    contDiffOn_iteratedDerivWithin_of_add (uniqueDiffOn_Icc hab)
      (by simpa only [Nat.add_comm 1 r] using hf)
  simpa only [iteratedDerivWithin_succ] using
    ((h1 t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

private lemma iteratedDerivWithin_pi_apply {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b)
    {m : ℕ} {f : ℝ → ι → ℝ} (hf : ∀ i, ContDiffOn ℝ m (fun τ ↦ f τ i) (Set.Icc a b))
    {r : ℕ} (hr : r ≤ m) {t : ℝ} (ht : t ∈ Set.Icc a b) (i : ι) :
    iteratedDerivWithin r f (Set.Icc a b) t i =
      iteratedDerivWithin r (fun τ ↦ f τ i) (Set.Icc a b) t := by
  induction r generalizing t i with
  | zero => simp [iteratedDerivWithin_zero]
  | succ r ih =>
      have hcongr : Set.EqOn (iteratedDerivWithin r f (Set.Icc a b))
          (fun τ j ↦ iteratedDerivWithin r (fun s ↦ f s j) (Set.Icc a b) τ) (Set.Icc a b) :=
        fun τ hτ ↦ funext fun j ↦ ih (by omega) hτ j
      have hdiff : ∀ j, DifferentiableWithinAt ℝ
          (iteratedDerivWithin r (fun s ↦ f s j) (Set.Icc a b)) (Set.Icc a b) t := fun j ↦
        (hasDerivWithinAt_iteratedDerivWithin hab
          ((hf j).of_le (Nat.cast_le.2 hr)) ht).differentiableWithinAt
      rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr ht),
        derivWithin_pi hdiff, iteratedDerivWithin_succ]

private noncomputable def evalMatCLM {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix p q ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma eq_sum_single {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A

private lemma hasDerivWithinAt_matrix_iff {p q : Type*} [Fintype p] [Fintype q]
    {X : ℝ → Matrix p q ℝ} {X' : Matrix p q ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' s t ↔ ∀ i j, HasDerivWithinAt (fun τ ↦ X τ i j) (X' i j) s t := by
  classical
  refine ⟨fun h i j ↦ (evalMatCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ)) = X from
    funext fun τ ↦ (eq_sum_single (X τ)).symm, ← eq_sum_single X'] at hd

end Helpers

section JacobiOperatorOneDim

/-- Scalar `2k`-th order Jacobi differential operator
`∑_{j=0}^k (-1)^j (d/dt)^j (P_j(t) h^(j)(t))` along `h` on `[a, b]`. -/
noncomputable def jacobiOpOneDim (k : ℕ) (a b : ℝ) (P : Fin (k + 1) → ℝ → ℝ)
    (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 *
    iteratedDerivWithin j.1 (fun τ ↦ P j τ * iteratedDerivWithin j.1 h (Set.Icc a b) τ)
      (Set.Icc a b) t

/-- Unfolded formula for `jacobiOpOneDim`. -/
lemma jacobiOpOneDim_def (k : ℕ) (a b : ℝ) (P : Fin (k + 1) → ℝ → ℝ)
    (h : ℝ → ℝ) (t : ℝ) :
    jacobiOpOneDim k a b P h t = ∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 *
      iteratedDerivWithin j.1 (fun τ ↦ P j τ * iteratedDerivWithin j.1 h (Set.Icc a b) τ)
        (Set.Icc a b) t := by rfl

/-- Solution predicate for the scalar `2k`-th order Jacobi equation on `[a, b]`. -/
def IsJacobiSolOneDimOn (k : ℕ) (a b : ℝ) (P : Fin (k + 1) → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (2 * k) h (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, jacobiOpOneDim k a b P h t = 0

/-- Unfolded definition of `IsJacobiSolOneDimOn`. -/
lemma isJacobiSolOneDimOn_def (k : ℕ) (a b : ℝ) (P : Fin (k + 1) → ℝ → ℝ) (h : ℝ → ℝ) :
    IsJacobiSolOneDimOn k a b P h ↔
      ContDiffOn ℝ (2 * k) h (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, jacobiOpOneDim k a b P h t = 0 :=
  Iff.rfl

/-- Characterization of `IsJacobiSolOneDimOn`. -/
@[simp]
lemma isJacobiSolOneDimOn_iff (k : ℕ) (a b : ℝ) (P : Fin (k + 1) → ℝ → ℝ) (h : ℝ → ℝ) :
    IsJacobiSolOneDimOn k a b P h ↔
      ContDiffOn ℝ (2 * k) h (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, jacobiOpOneDim k a b P h t = 0 :=
  Iff.rfl

/-- Compatibility between `(oneDimQuadraticLagrangian ...).jacobiOp` and `jacobiOpOneDim`. -/
lemma oneDimQuadraticLagrangian_jacobiOp {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ (2 * k) h (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).jacobiOp
        (fun τ _ ↦ h τ) t 0 = 2 * jacobiOpOneDim k a b P h t := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  rw [L₁.jacobiOp_def, ha, hb, Finset.sum_apply, jacobiOpOneDim_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : Set.EqOn (L₁.partialQ (fun τ _ ↦ h τ) j)
      (fun τ _ ↦ 2 * (P j τ * iteratedDerivWithin j.1 h (Set.Icc a b) τ)) (Set.Icc a b) := by
    intro τ hτ; ext c; fin_cases c
    rw [L₁.partialQ_def, ha, hb, iteratedDerivWithin_constFin1 h hs j.1 hτ]
    simp only [L₁, oneDimQuadraticLagrangian_diagCoeff, oneDimQuadraticLagrangian_offCoeff,
      Pi.add_apply]
    split_ifs <;> simp [Matrix.mulVec, dotProduct] <;> ring
  have hsm_h : ContDiffOn ℝ j.1 (iteratedDerivWithin j.1 h (Set.Icc a b)) (Set.Icc a b) :=
    contDiffOn_iteratedDerivWithin_of_add hs (hh.of_le (by norm_cast; have := j.2; omega))
  have hsm_P : ContDiffOn ℝ j.1 (P j) (Set.Icc a b) :=
    (hP_smooth j).of_le (WithTop.coe_le_coe.2 le_top)
  have hsm_prod : ContDiffWithinAt ℝ j.1
      (fun τ ↦ P j τ * iteratedDerivWithin j.1 h (Set.Icc a b) τ) (Set.Icc a b) t :=
    (hsm_P.mul hsm_h) t ht
  rw [Pi.smul_apply, iteratedDerivWithin_congr heq ht,
    iteratedDerivWithin_constFin1 _ hs j.1 ht,
    show (fun τ ↦ 2 * (P j τ * iteratedDerivWithin j.1 h (Set.Icc a b) τ)) =
      (2 : ℝ) • (fun τ ↦ P j τ * iteratedDerivWithin j.1 h (Set.Icc a b) τ) from rfl,
    iteratedDerivWithin_const_smul ht hs (2 : ℝ) hsm_prod, smul_eq_mul, smul_eq_mul]
  ring

/-- Equivalence between `IsJacobiSolOneDimOn` and `QuadraticLagrangian.IsJacobiSolOn` for
`oneDimQuadraticLagrangian`. -/
theorem isJacobiSolOneDimOn_iff_isJacobiSolOn {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) (h : ℝ → ℝ) :
    IsJacobiSolOneDimOn k a b P h ↔
      (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).IsJacobiSolOn (fun τ _ ↦ h τ) := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  rw [isJacobiSolOneDimOn_iff, L₁.isJacobiSolOn_iff, ha, hb, contDiffOn_constFin1_iff]
  refine and_congr_right fun hh ↦ forall₂_congr fun t ht ↦ ?_
  have hj := oneDimQuadraticLagrangian_jacobiOp a b hab hk P hP_smooth hP_pos hh ht
  constructor
  · intro h0; ext c; fin_cases c; change L₁.jacobiOp (fun τ _ ↦ h τ) t 0 = 0; rw [hj, h0, mul_zero]
  · intro h0; have h0' := congrFun h0 0; change L₁.jacobiOp (fun τ _ ↦ h τ) t 0 = 0 at h0'
    rw [hj] at h0'; linarith

/-- `C^∞` regularity bootstrapping for 1D Jacobi solutions on `[a, b]`. -/
theorem IsJacobiSolOneDimOn.contDiffOn_infty {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    {h : ℝ → ℝ} (hsol : IsJacobiSolOneDimOn k a b P h) : ContDiffOn ℝ ∞ h (Set.Icc a b) := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have hsm := ((isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos h).1
    hsol).contDiffOn_infty L₁
  rwa [ha, hb, contDiffOn_constFin1_iff] at hsm

/-- Jet-uniqueness for 1D Jacobi solutions: if the `(2k - 1)`-jet vanishes at a point
`t₀ ∈ [a, b]`, then `h ≡ 0` on `[a, b]`. -/
theorem IsJacobiSolOneDimOn.eq_zero_of_jet_at {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    {h : ℝ → ℝ} (hsol : IsJacobiSolOneDimOn k a b P h) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hjet : ∀ m < 2 * k, iteratedDerivWithin m h (Set.Icc a b) t₀ = 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : h t = 0 := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have hsol' := (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos h).1 hsol
  have hjet' : ∀ m < 2 * k, iteratedDerivWithin m (fun τ (_ : Fin 1) ↦ h τ) (Set.Icc L₁.a L₁.b) t₀ =
      0 := fun m hm ↦ by
    rw [ha, hb, iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) m ht₀, hjet m hm]; rfl
  exact congrFun (hsol'.eq_zero_of_jet_at L₁ (by rwa [ha, hb]) hjet' (by rwa [ha, hb])) 0

end JacobiOperatorOneDim

section SubWronskianAndPositivityDim1

/-- Sub-Wronskian matrix `((σ_i)^(p)(t))` of order `k` along `[a, b]`. -/
noncomputable def subWronskianOneDim (k : ℕ) (a b : ℝ) {ι : Type*} (σ : ι → ℝ → ℝ)
    (t : ℝ) : Matrix (Fin k) ι ℝ :=
  Matrix.of fun p i ↦ iteratedDerivWithin p.1 (σ i) (Set.Icc a b) t

/-- Unfolded formula for `subWronskianOneDim`. -/
lemma subWronskianOneDim_def (k : ℕ) (a b : ℝ) {ι : Type*} (σ : ι → ℝ → ℝ) (t : ℝ) :
    subWronskianOneDim k a b σ t =
      Matrix.of fun p i ↦ iteratedDerivWithin p.1 (σ i) (Set.Icc a b) t := by rfl

/-- Entrywise evaluation of `subWronskianOneDim`. -/
@[simp]
lemma subWronskianOneDim_apply (k : ℕ) (a b : ℝ) {ι : Type*} (σ : ι → ℝ → ℝ) (t : ℝ)
    (p : Fin k) (i : ι) :
    subWronskianOneDim k a b σ t p i = iteratedDerivWithin p.1 (σ i) (Set.Icc a b) t := by rfl

/-- Sub-Wronskian determinant `W[σ₁, ..., σ_k](t)` in dimension one. -/
noncomputable def subWronskianDetOneDim (k : ℕ) (a b : ℝ) (σ : Fin k → ℝ → ℝ) (t : ℝ) : ℝ :=
  (subWronskianOneDim k a b σ t).det

/-- Unfolded formula for `subWronskianDetOneDim`. -/
lemma subWronskianDetOneDim_def (k : ℕ) (a b : ℝ) (σ : Fin k → ℝ → ℝ) (t : ℝ) :
    subWronskianDetOneDim k a b σ t = (subWronskianOneDim k a b σ t).det := by rfl

/-- A point `tStar ∈ (a, b]` is conjugate to `a` with respect to `σ` if `W[σ](tStar) = 0`. -/
def IsConjugateOneDim (a b : ℝ) (k : ℕ) (σ : Fin k → ℝ → ℝ) (tStar : ℝ) : Prop :=
  tStar ∈ Set.Ioc a b ∧ subWronskianDetOneDim k a b σ tStar = 0

/-- Unfolded definition of `IsConjugateOneDim`. -/
lemma isConjugateOneDim_def (a b : ℝ) (k : ℕ) (σ : Fin k → ℝ → ℝ) (tStar : ℝ) :
    IsConjugateOneDim a b k σ tStar ↔
      tStar ∈ Set.Ioc a b ∧ subWronskianDetOneDim k a b σ tStar = 0 := Iff.rfl

/-- Characterization of `IsConjugateOneDim`. -/
@[simp]
lemma isConjugateOneDim_iff (a b : ℝ) (k : ℕ) (σ : Fin k → ℝ → ℝ) (tStar : ℝ) :
    IsConjugateOneDim a b k σ tStar ↔
      tStar ∈ Set.Ioc a b ∧ subWronskianDetOneDim k a b σ tStar = 0 := Iff.rfl

/-- Intrinsic conjugate-point predicate in 1D: existence of a nontrivial Jacobi solution
vanishing up to order `k - 1` at `a` and `tStar`. -/
def IsConjugatePointOneDim (a b : ℝ) (k : ℕ) (P : Fin (k + 1) → ℝ → ℝ) (tStar : ℝ) : Prop :=
  tStar ∈ Set.Ioc a b ∧ ∃ h : ℝ → ℝ, IsJacobiSolOneDimOn k a b P h ∧
    (∃ t ∈ Set.Icc a b, h t ≠ 0) ∧
    (∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0) ∧
    (∀ j < k, iteratedDerivWithin j h (Set.Icc a b) tStar = 0)

/-- Unfolded definition of `IsConjugatePointOneDim`. -/
lemma isConjugatePointOneDim_def (a b : ℝ) (k : ℕ) (P : Fin (k + 1) → ℝ → ℝ) (tStar : ℝ) :
    IsConjugatePointOneDim a b k P tStar ↔
      tStar ∈ Set.Ioc a b ∧ ∃ h : ℝ → ℝ, IsJacobiSolOneDimOn k a b P h ∧
        (∃ t ∈ Set.Icc a b, h t ≠ 0) ∧
        (∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0) ∧
        (∀ j < k, iteratedDerivWithin j h (Set.Icc a b) tStar = 0) := Iff.rfl

/-- Characterization of `IsConjugatePointOneDim`. -/
@[simp]
lemma isConjugatePointOneDim_iff (a b : ℝ) (k : ℕ) (P : Fin (k + 1) → ℝ → ℝ) (tStar : ℝ) :
    IsConjugatePointOneDim a b k P tStar ↔
      tStar ∈ Set.Ioc a b ∧ ∃ h : ℝ → ℝ, IsJacobiSolOneDimOn k a b P h ∧
        (∃ t ∈ Set.Icc a b, h t ≠ 0) ∧
        (∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0) ∧
        (∀ j < k, iteratedDerivWithin j h (Set.Icc a b) tStar = 0) := Iff.rfl

private lemma legendreYMatrix_eq_reindex_subWronskianOneDim {k : ℕ} (a b : ℝ) (hab : a < b)
    (hk : 1 ≤ k) (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).legendreYMatrix
        (fun q τ _ ↦ σ q.1 τ) t =
      Matrix.reindex (Equiv.prodUnique (Fin k) (Fin 1)).symm
        (Equiv.prodUnique (Fin k) (Fin 1)).symm (subWronskianOneDim k a b σ t) := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  ext ⟨p, c⟩ ⟨q, d⟩; fin_cases c; fin_cases d
  change L₁.legendreYMatrix (fun q τ _ ↦ σ q.1 τ) t (p, 0) (q, 0) =
    (Matrix.reindex (Equiv.prodUnique (Fin k) (Fin 1)).symm
      (Equiv.prodUnique (Fin k) (Fin 1)).symm (subWronskianOneDim k a b σ t)) (p, 0) (q, 0)
  rw [L₁.legendreYMatrix_apply, L₁.legendreY_apply, ha, hb,
    iteratedDerivWithin_constFin1 (σ q) (uniqueDiffOn_Icc hab) p.1 ht]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodUnique_apply,
    subWronskianOneDim_apply]

/-- Equality between `subWronskianDetOneDim` and `L₁.subWronskian` at `t ∈ [a, b]`. -/
theorem subWronskianDetOneDim_eq_subWronskian {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    subWronskianDetOneDim k a b σ t =
      (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).subWronskian
        (fun i τ _ ↦ σ (finCongr (mul_one k) i) τ) t := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have hcomp : (fun i τ (_ : Fin 1) ↦ σ (finCongr (mul_one k) i) τ) ∘ finProdFinEquiv =
      fun q τ (_ : Fin 1) ↦ σ q.1 τ := by
    ext ⟨q, d⟩ τ c; fin_cases d; simp [finProdFinEquiv]
  rw [L₁.subWronskian_eq_det_legendreYMatrix, hcomp,
    legendreYMatrix_eq_reindex_subWronskianOneDim a b hab hk P hP_smooth hP_pos σ ht,
    Matrix.det_reindex_self, subWronskianDetOneDim_def]

/-- Equivalence between `IsConjugateOneDim` and `L₁.IsConjugateToLeft`. -/
theorem isConjugateOneDim_iff_isConjugateToLeft {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) (tStar : ℝ) :
    IsConjugateOneDim a b k σ tStar ↔
      (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).IsConjugateToLeft
        (fun i τ _ ↦ σ (finCongr (mul_one k) i) τ) tStar := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  rw [isConjugateOneDim_iff, L₁.isConjugateToLeft_iff, ha, hb]
  refine and_congr_right fun ht ↦ ?_
  rw [subWronskianDetOneDim_eq_subWronskian a b hab hk P hP_smooth hP_pos σ
    (Set.Ioc_subset_Icc_self ht)]

/-- Equivalence between `IsConjugatePointOneDim` and `L₁.IsConjugatePoint`. -/
theorem isConjugatePointOneDim_iff_isConjugatePoint {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) (tStar : ℝ) :
    IsConjugatePointOneDim a b k P tStar ↔
      (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).IsConjugatePoint tStar := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have haIcc := Set.left_mem_Icc.mpr hab.le
  have hs := uniqueDiffOn_Icc hab
  rw [isConjugatePointOneDim_iff, L₁.isConjugatePoint_iff, ha, hb]
  refine and_congr_right fun htStar ↦ ?_
  have htIcc := Set.Ioc_subset_Icc_self htStar
  constructor
  · rintro ⟨h, hsol, ⟨t₀, ht₀, hne⟩, hvan_a, hvan_t⟩
    refine ⟨fun τ _ ↦ h τ,
      (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos h).1 hsol,
      ⟨t₀, ht₀, fun h0 ↦ hne (congrFun h0 0)⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [iteratedDerivWithin_constFin1 h hs j haIcc, hvan_a j hj]; rfl
    · rw [iteratedDerivWithin_constFin1 h hs j htIcc, hvan_t j hj]; rfl
  · rintro ⟨g, hsol, ⟨t₀, ht₀, hne⟩, hvan_a, hvan_t⟩
    refine ⟨fun τ ↦ g τ 0,
      (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos _).2 ?_,
      ⟨t₀, ht₀, fun h0 ↦ hne (funext fun c ↦ by fin_cases c; exact h0)⟩,
      fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hg_eq : (fun τ (_ : Fin 1) ↦ g τ 0) = g :=
        funext fun τ ↦ funext fun c ↦ by fin_cases c; rfl
      rwa [hg_eq]
    · have hg_eq : (fun τ (_ : Fin 1) ↦ g τ 0) = g :=
        funext fun τ ↦ funext fun c ↦ by fin_cases c; rfl
      have hja := congrFun (hvan_a j hj) 0
      rwa [← hg_eq, iteratedDerivWithin_constFin1 (fun τ ↦ g τ 0) hs j haIcc] at hja
    · have hg_eq : (fun τ (_ : Fin 1) ↦ g τ 0) = g :=
        funext fun τ ↦ funext fun c ↦ by fin_cases c; rfl
      have hjt := congrFun (hvan_t j hj) 0
      rwa [← hg_eq, iteratedDerivWithin_constFin1 (fun τ ↦ g τ 0) hs j htIcc] at hjt

/-- Equivalence between `IsConjugateOneDim` and `L₁.IsConjugatePoint` for a linearly independent
`k`-tuple of Jacobi solutions vanishing up to order `k - 1` at `a`. -/
theorem isConjugateOneDim_iff_isConjugatePoint {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hvan : ∀ i, ∀ j < k, iteratedDerivWithin j (σ i) (Set.Icc a b) a = 0)
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1)) (tStar : ℝ) :
    IsConjugateOneDim a b k σ tStar ↔
      (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).IsConjugatePoint tStar := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  let e : Fin (k * 1) ≃ Fin k := finCongr (mul_one k)
  let σ' : Fin (k * 1) → ℝ → Fin 1 → ℝ := fun i τ _ ↦ σ (e i) τ
  have hsol' : ∀ i, L₁.IsJacobiSolOn (σ' i) := fun i ↦
    (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos _).1 (hsol (e i))
  have hvan' : ∀ i, ∀ j < k, iteratedDerivWithin j (σ' i) (Set.Icc L₁.a L₁.b) L₁.a = 0 :=
    fun i j hj ↦ by
      rw [ha, hb, iteratedDerivWithin_constFin1 _ (uniqueDiffOn_Icc hab) j
        (Set.left_mem_Icc.mpr hab.le), hvan (e i) j hj]; rfl
  have hlin' : LinearIndependent ℝ (fun i (τ : Set.Icc L₁.a L₁.b) ↦ σ' i τ.1) := by
    rw [ha, hb, linearIndependent_constFin1_iff]
    exact hlin.comp e e.injective
  rw [isConjugateOneDim_iff_isConjugateToLeft a b hab hk P hP_smooth hP_pos σ tStar]
  exact L₁.isConjugateToLeft_iff_isConjugatePoint σ' hsol' hvan' hlin' tStar

/-- Nonvanishing of `subWronskianDetOneDim k a b σ t₀` at a single point `t₀ ∈ [a, b]` implies
linear independence of `σ` on `[a, b]`. -/
lemma linearIndependent_of_subWronskianDetOneDim_ne_zero {k : ℕ} (a b : ℝ) (hab : a < b)
    (σ : Fin k → ℝ → ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (hW : subWronskianDetOneDim k a b σ t₀ ≠ 0)
    (hsm : ∀ i, ContDiffOn ℝ (k - 1 : ℕ) (σ i) (Set.Icc a b)) :
    LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have heq : Set.EqOn (fun τ ↦ ∑ i : Fin k, c i • σ i τ) 0 (Set.Icc a b) := fun τ hτ ↦ by
    simpa [Finset.sum_apply] using congrFun hc ⟨τ, hτ⟩
  have hmv : subWronskianOneDim k a b σ t₀ *ᵥ c = 0 := by
    ext p
    have h0 : iteratedDerivWithin p.1 (fun τ ↦ ∑ i : Fin k, c i • σ i τ) (Set.Icc a b) t₀ = 0 := by
      rw [iteratedDerivWithin_congr heq ht₀]; simp
    have hl : iteratedDerivWithin p.1 (fun τ ↦ ∑ i : Fin k, c i • σ i τ) (Set.Icc a b) t₀ =
        ∑ i : Fin k, c i * iteratedDerivWithin p.1 (σ i) (Set.Icc a b) t₀ := by
      have hp_sm : ∀ i : Fin k, ContDiffOn ℝ p.1 (fun τ ↦ c i • σ i τ) (Set.Icc a b) := fun i ↦
        ((hsm i).of_le (Nat.cast_le.2 (by have := p.2; omega))).const_smul (c i)
      rw [iteratedDerivWithin_fun_sum ht₀ (uniqueDiffOn_Icc hab) fun i _ ↦ (hp_sm i) t₀ ht₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp_le : (p.1 : ℕ∞ω) ≤ (k - 1 : ℕ) := Nat.cast_le.2 (by have := p.2; omega)
      rw [show (fun τ ↦ c i • σ i τ) = c i • σ i from rfl,
        iteratedDerivWithin_const_smul ht₀ (uniqueDiffOn_Icc hab) (c i)
          (((hsm i).of_le hp_le) t₀ ht₀), smul_eq_mul]
    rw [hl] at h0; simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
  have hunit : IsUnit (subWronskianOneDim k a b σ t₀) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hW)
  exact congrFun (Matrix.mulVec_injective_of_isUnit hunit (hmv.trans (Matrix.mulVec_zero _).symm))

/-- **Theorem 3.2 (Eswaran)**: if there are no conjugate points to `a` on
`(a, b]`, then the 1D quadratic functional `∫_a^b ∑_{l=0}^k P_l(t) (h^(l)(t))² dt` is positive
definite on `C^k([a, b])` functions with vanishing `(k - 1)`-jet at `a` and `b`. -/
theorem positivity_dim1 {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hvan : ∀ i, ∀ j < k, iteratedDerivWithin j (σ i) (Set.Icc a b) a = 0)
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    (hconj : ¬ ∃ tStar, IsConjugateOneDim a b k σ tStar)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b))
    (hvan_h : IsVanishingJetOnOneDim k a b h) :
    0 ≤ (∫ t in a..b, ∑ l : Fin (k + 1),
        P l t * (iteratedDerivWithin l.1 h (Set.Icc a b) t) ^ 2) ∧
      ((∫ t in a..b, ∑ l : Fin (k + 1),
          P l t * (iteratedDerivWithin l.1 h (Set.Icc a b) t) ^ 2) = 0 →
        ∀ t ∈ Set.Icc a b, h t = 0) := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have hconj' : ¬ ∃ tStar, L₁.IsConjugatePoint tStar := fun ⟨tStar, ht⟩ ↦
    hconj ⟨tStar, (isConjugateOneDim_iff_isConjugatePoint a b hab hk P hP_smooth hP_pos
      σ hsol hvan hlin tStar).2 ht⟩
  have hpos := L₁.positivity_any_dimension hconj' (g := fun τ _ ↦ h τ)
    (by rwa [ha, hb, contDiffOn_constFin1_iff])
    (by rwa [ha, hb, isVanishingJetOn_constFin1_iff k hab h])
  rw [quadFunctional_oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos h] at hpos
  refine ⟨hpos.1, fun h0 t ht ↦ ?_⟩
  exact congrFun (hpos.2 h0 t (by rwa [ha, hb])) 0

end SubWronskianAndPositivityDim1

section EswaranIdentities

/-- Augmented `(k + 1) × (k + 1)` Wronskian determinant `W[h, σ₁, ..., σ_k](t)`. -/
noncomputable def wronskianAugOneDim (k : ℕ) (a b : ℝ) (h : ℝ → ℝ)
    (σ : Fin k → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Matrix.of fun (p i : Fin (k + 1)) ↦
    iteratedDerivWithin p.1 (Fin.cons (α := fun _ ↦ ℝ → ℝ) h σ i) (Set.Icc a b) t).det

/-- Unfolded formula for `wronskianAugOneDim`. -/
lemma wronskianAugOneDim_def (k : ℕ) (a b : ℝ) (h : ℝ → ℝ) (σ : Fin k → ℝ → ℝ) (t : ℝ) :
    wronskianAugOneDim k a b h σ t = (Matrix.of fun (p i : Fin (k + 1)) ↦
      iteratedDerivWithin p.1 (Fin.cons (α := fun _ ↦ ℝ → ℝ) h σ i) (Set.Icc a b) t).det := by
  rfl

/-- Explicit rational remainder `R(t) = (1 / 2) * ŷ(t)ᵀ (Z(t) Y(t)⁻¹) ŷ(t)` in the
Eswaran--Eastham identity (Theorem 3.3, Eq. (3.5)). -/
noncomputable def eswaranRemainderOneDim {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  let σ' : (Fin k × Fin 1) → ℝ → Fin 1 → ℝ := fun q τ _ ↦ σ q.1 τ
  (1 / 2 : ℝ) *
    (L₁.zeroingY (fun τ _ ↦ h τ) t ⬝ᵥ
      ((L₁.legendreZMatrix σ' t * (L₁.legendreYMatrix σ' t)⁻¹) *ᵥ
        L₁.zeroingY (fun τ _ ↦ h τ) t))

/-- Unfolded formula for `eswaranRemainderOneDim`. -/
lemma eswaranRemainderOneDim_def {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) (h : ℝ → ℝ) (t : ℝ) :
    eswaranRemainderOneDim a b hab hk P hP_smooth hP_pos σ h t =
      let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
      let σ' : (Fin k × Fin 1) → ℝ → Fin 1 → ℝ := fun q τ _ ↦ σ q.1 τ
      (1 / 2 : ℝ) *
        (L₁.zeroingY (fun τ _ ↦ h τ) t ⬝ᵥ
          ((L₁.legendreZMatrix σ' t * (L₁.legendreYMatrix σ' t)⁻¹) *ᵥ
            L₁.zeroingY (fun τ _ ↦ h τ) t)) := by rfl

/-- Vanishing of the Eswaran remainder `R(tStar)` whenever `h^(i)(tStar) = 0` for `i < k`. -/
theorem eswaranRemainderOneDim_eq_zero_of_vanish {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) {h : ℝ → ℝ} {tStar : ℝ} (htStar : tStar ∈ Set.Icc a b)
    (hvan : ∀ i < k, iteratedDerivWithin i h (Set.Icc a b) tStar = 0) :
    eswaranRemainderOneDim a b hab hk P hP_smooth hP_pos σ h tStar = 0 := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have hy0 : L₁.zeroingY (fun τ _ ↦ h τ) tStar = 0 := by
    ext ⟨p, c⟩; fin_cases c
    rw [L₁.zeroingY_apply, ha, hb,
      iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) p.1 htStar, hvan p.1 p.2]; rfl
  rw [eswaranRemainderOneDim_def]
  change (1 / 2 : ℝ) * (L₁.zeroingY (fun τ _ ↦ h τ) tStar ⬝ᵥ _) = 0
  rw [hy0, zero_dotProduct, mul_zero]

private lemma reindex_prodUnique_inv {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (hW : IsUnit W.det) :
    (Matrix.reindex (Equiv.prodUnique (Fin k) (Fin 1)).symm
        (Equiv.prodUnique (Fin k) (Fin 1)).symm W)⁻¹ =
      Matrix.reindex (Equiv.prodUnique (Fin k) (Fin 1)).symm
        (Equiv.prodUnique (Fin k) (Fin 1)).symm W⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext ⟨p, c⟩ ⟨q, d⟩; fin_cases c; fin_cases d
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.prodUnique_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
  exact congrFun (congrFun (Matrix.mul_nonsing_inv W hW) p) q

private lemma augWronskian_elim_eq {k : ℕ} (a b : ℝ) (h : ℝ → ℝ) (σ : Fin k → ℝ → ℝ) (t : ℝ)
    (hW : IsUnit (subWronskianOneDim k a b σ t).det) :
    let W := subWronskianOneDim k a b σ t
    let v : Fin k → ℝ := W⁻¹ *ᵥ (fun p : Fin k ↦ iteratedDerivWithin p.1 h (Set.Icc a b) t)
    let q : ℝ := iteratedDerivWithin k h (Set.Icc a b) t -
      ∑ j : Fin k, iteratedDerivWithin k (σ j) (Set.Icc a b) t * v j
    wronskianAugOneDim k a b h σ t = (-1 : ℝ) ^ k * q * W.det := by
  intro W v q
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun p i ↦
      iteratedDerivWithin p.1 (Fin.cons (α := fun _ ↦ ℝ → ℝ) h σ i) (Set.Icc a b) t
  let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun r s ↦ if r = s then 1 else if s = 0 then Fin.cases 0 (fun j ↦ -v j) r else 0
  have hE_lt : E.IsLowerTriangular := fun {r s} hrs ↦ by
    have hrs' : r < s := OrderDual.ofDual_lt_ofDual.1 hrs
    have hne : r ≠ s := hrs'.ne
    have hs0 : s ≠ 0 := Fin.ne_zero_of_lt hrs'
    simp [E, hne, hs0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_lt]
    exact Finset.prod_eq_one fun r _ ↦ by simp [E]
  have hME_col0 : ∀ p : Fin (k + 1), (M * E) p 0 =
      iteratedDerivWithin p.1 h (Set.Icc a b) t -
        ∑ j : Fin k, iteratedDerivWithin p.1 (σ j) (Set.Icc a b) t * v j := fun p ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [M, E, Matrix.of_apply, ↓reduceIte, Fin.cons_zero, mul_one]
    have hrest : ∑ j : Fin k,
          iteratedDerivWithin p.1 (Fin.cons (α := fun _ ↦ ℝ → ℝ) h σ j.succ) (Set.Icc a b) t *
            (if j.succ = 0 then 1 else Fin.cases 0 (fun j ↦ -v j) j.succ) =
        -(∑ j : Fin k, iteratedDerivWithin p.1 (σ j) (Set.Icc a b) t * v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.succ_ne_zero, Fin.cons_succ]
    rw [hrest, sub_eq_add_neg]
  have hME_top : ∀ p' : Fin k, (M * E) p'.castSucc 0 = 0 := fun p' ↦ by
    rw [hME_col0 p'.castSucc, Fin.val_castSucc]
    have hWv : W *ᵥ v = fun p : Fin k ↦ iteratedDerivWithin p.1 h (Set.Icc a b) t := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW, Matrix.one_mulVec]
    have hp' := congrFun hWv p'
    simp only [Matrix.mulVec, dotProduct, W, subWronskianOneDim_apply] at hp'
    exact sub_eq_zero.2 hp'.symm
  have hME_sub : (M * E).submatrix (Fin.last k).succAbove Fin.succ = W := by
    ext p' j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_apply, M, E,
      Matrix.of_apply]
    rw [Finset.sum_eq_single j.succ (fun r _ hr ↦ by
      simp [show r ≠ j.succ from hr, Fin.succ_ne_zero]) (by simp)]
    simp [Fin.cons_succ, W]
  calc wronskianAugOneDim k a b h σ t = M.det := rfl
    _ = (M * E).det := by rw [Matrix.det_mul, hE_det, mul_one]
    _ = ∑ p : Fin (k + 1), (-1 : ℝ) ^ p.1 * (M * E) p 0 *
          ((M * E).submatrix p.succAbove Fin.succ).det := Matrix.det_succ_column_zero (M * E)
    _ = (-1 : ℝ) ^ k * q * W.det := by
        rw [Fin.sum_univ_castSucc]
        have hsum0 : ∑ p' : Fin k, (-1 : ℝ) ^ (p'.castSucc).1 * (M * E) p'.castSucc 0 *
            ((M * E).submatrix p'.castSucc.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun p' _ ↦ by rw [hME_top p', mul_zero, zero_mul]
        rw [hsum0, zero_add, hME_sub, Fin.val_last, hME_col0 (Fin.last k)]
        rfl

/-- **Theorem 3.3 (Eswaran--Eastham)**: if `σ₁, ..., σ_k` solve the
1D Jacobi equation, vanish up to order `k - 1` at `a`, and have nonvanishing sub-Wronskian
`W[σ₁, ..., σ_k](t) ≠ 0` on `(a, b)`, then for every `h ∈ C^k([a, b])`:
1. `dR/dt = ∑_{l=0}^k P_l (h^(l))^2 - P_k (W[h, σ₁, ..., σ_k] / W[σ₁, ..., σ_k])^2` on `(a, b)`;
2. `R(tStar) = 0` whenever `h^(i)(tStar) = 0` for all `i < k`. -/
theorem eswaran_identity {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin k → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hvan : ∀ i, ∀ j < k, iteratedDerivWithin j (σ i) (Set.Icc a b) a = 0)
    (hW : ∀ t ∈ Set.Ioo a b, subWronskianDetOneDim k a b σ t ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b)) :
    (∀ t ∈ Set.Ioo a b,
      HasDerivWithinAt (eswaranRemainderOneDim a b hab hk P hP_smooth hP_pos σ h)
        ((∑ l : Fin (k + 1), P l t * (iteratedDerivWithin l.1 h (Set.Icc a b) t) ^ 2) -
          P ⟨k, Nat.lt_succ_self k⟩ t *
            (wronskianAugOneDim k a b h σ t / subWronskianDetOneDim k a b σ t) ^ 2)
        (Set.Ioo a b) t) ∧
    (∀ tStar ∈ Set.Icc a b, (∀ i < k, iteratedDerivWithin i h (Set.Icc a b) tStar = 0) →
      eswaranRemainderOneDim a b hab hk P hP_smooth hP_pos σ h tStar = 0) := by
  refine ⟨fun t ht ↦ ?_, fun tStar htStar hvan_t ↦
    eswaranRemainderOneDim_eq_zero_of_vanish a b hab hk P hP_smooth hP_pos σ htStar hvan_t⟩
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  have htIcc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  have hs := uniqueDiffOn_Icc hab
  let σ' : (Fin k × Fin 1) → ℝ → Fin 1 → ℝ := fun q τ _ ↦ σ q.1 τ
  let g : ℝ → Fin 1 → ℝ := fun τ _ ↦ h τ
  have hsol' : ∀ q, L₁.IsJacobiSolOn (σ' q) := fun q ↦
    (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos _).1 (hsol q.1)
  have hvan' : ∀ q, ∀ j < k, iteratedDerivWithin j (σ' q) (Set.Icc L₁.a L₁.b) L₁.a = 0 :=
    fun q j hj ↦ by
      rw [ha, hb, iteratedDerivWithin_constFin1 (σ q.1) hs j (Set.left_mem_Icc.mpr hab.le),
        hvan q.1 j hj]; rfl
  have hg : ContDiffOn ℝ k g (Set.Icc L₁.a L₁.b) := by
    rwa [ha, hb, contDiffOn_constFin1_iff]
  have hWt : subWronskianDetOneDim k a b σ t ≠ 0 := hW t ht
  have hW_unit : IsUnit (subWronskianOneDim k a b σ t).det := isUnit_iff_ne_zero.2 hWt
  have hY_unit : IsUnit (L₁.legendreYMatrix σ' t) := by
    rw [legendreYMatrix_eq_reindex_subWronskianOneDim a b hab hk P hP_smooth hP_pos σ htIcc,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact hW_unit
  have hpic := (L₁.generalizedPiconeIdentity_legendre_zeroing σ' hsol' hvan' hg ht
    (by rw [ha, hb]; exact Set.Ioo_subset_Icc_self) hY_unit).const_mul (1 / 2 : ℝ)
  refine hpic.congr_deriv ?_
  have hquad : L₁.zeroingZ g t ⬝ᵥ (L₁.matB t *ᵥ L₁.zeroingZ g t) +
      L₁.zeroingY g t ⬝ᵥ (L₁.matC t *ᵥ L₁.zeroingY g t) =
      2 * ∑ l : Fin (k + 1), P l t * (iteratedDerivWithin l.1 h (Set.Icc a b) t) ^ 2 := by
    rw [L₁.zeroingTransform_quad_eq_two_mul g (by rwa [ha, hb]), L₁.integrand_def, ha, hb]
    have hoff : ∀ i : Fin k, iteratedDerivWithin i.1 g (Set.Icc a b) t ⬝ᵥ
        (L₁.offCoeff i t *ᵥ iteratedDerivWithin (i.1 + 1) g (Set.Icc a b) t) = 0 := fun i ↦ by
      simp [L₁, oneDimQuadraticLagrangian_offCoeff, dotProduct, Matrix.mulVec]
    simp_rw [hoff, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    have hdiag : ∀ i : Fin (k + 1), iteratedDerivWithin i.1 g (Set.Icc a b) t ⬝ᵥ
          (L₁.diagCoeff i t *ᵥ iteratedDerivWithin i.1 g (Set.Icc a b) t) =
        2 * (P i t * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) := fun i ↦ by
      rw [iteratedDerivWithin_constFin1 h hs i.1 htIcc]
      simp [L₁, oneDimQuadraticLagrangian_diagCoeff, dotProduct, Matrix.mulVec]; ring
    simp_rw [hdiag, ← Finset.mul_sum]; ring
  let W := subWronskianOneDim k a b σ t
  let v : Fin k → ℝ := W⁻¹ *ᵥ (fun p : Fin k ↦ iteratedDerivWithin p.1 h (Set.Icc a b) t)
  let q : ℝ := iteratedDerivWithin k h (Set.Icc a b) t -
    ∑ j : Fin k, iteratedDerivWithin k (σ j) (Set.Icc a b) t * v j
  let p₀ : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let Pk : ℝ := P ⟨k, Nat.lt_succ_self k⟩ t
  have hPk_pos : 0 < Pk := hP_pos t htIcc
  have hdiag_inv : (L₁.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (2 * Pk)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [L₁, oneDimQuadraticLagrangian_diagCoeff, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, Pk]
    exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero hPk_pos.ne')
  have hpartial_g : L₁.partialQ g ⟨k, Nat.lt_succ_self k⟩ t 0 =
      2 * Pk * iteratedDerivWithin k h (Set.Icc a b) t := by
    rw [L₁.partialQ_last, ha, hb, iteratedDerivWithin_constFin1 h hs k htIcc]
    simp [L₁, oneDimQuadraticLagrangian_diagCoeff, oneDimQuadraticLagrangian_offCoeff, Pk,
      Matrix.mulVec, dotProduct]
  have hpartial_σ : ∀ j : Fin k, L₁.partialQ (σ' (j, 0)) ⟨k, Nat.lt_succ_self k⟩ t 0 =
      2 * Pk * iteratedDerivWithin k (σ j) (Set.Icc a b) t := fun j ↦ by
    rw [L₁.partialQ_last, ha, hb, iteratedDerivWithin_constFin1 (σ j) hs k htIcc]
    simp [L₁, oneDimQuadraticLagrangian_diagCoeff, oneDimQuadraticLagrangian_offCoeff, Pk,
      Matrix.mulVec, dotProduct]
  have hYinv_y : ∀ j : Fin k,
      ((L₁.legendreYMatrix σ' t)⁻¹ *ᵥ L₁.zeroingY g t) (j, 0) = v j := fun j ↦ by
    rw [legendreYMatrix_eq_reindex_subWronskianOneDim a b hab hk P hP_smooth hP_pos σ htIcc,
      reindex_prodUnique_inv W hW_unit]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodUnique_apply, L₁.zeroingY_apply,
      ha, hb]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show g = fun τ _ ↦ h τ from rfl, iteratedDerivWithin_constFin1 h hs p.1 htIcc]
  have hw_top : (L₁.zeroingZ g t - (L₁.legendreZMatrix σ' t * (L₁.legendreYMatrix σ' t)⁻¹) *ᵥ
      L₁.zeroingY g t) (p₀, 0) = 2 * Pk * q := by
    rw [Pi.sub_apply, L₁.zeroingZ_apply,
      ite_eq_left_iff.mpr (fun hne ↦ absurd (rfl : p₀.1 = k - 1) hne),
      hpartial_g, ← Matrix.mulVec_mulVec]
    have hZ_row : ((L₁.legendreZMatrix σ' t) *ᵥ
          ((L₁.legendreYMatrix σ' t)⁻¹ *ᵥ L₁.zeroingY g t)) (p₀, 0) =
        2 * Pk * ∑ j : Fin k, iteratedDerivWithin k (σ j) (Set.Icc a b) t * v j := by
      change ∑ r : Fin k × Fin 1, L₁.legendreZMatrix σ' t (p₀, 0) r *
        ((L₁.legendreYMatrix σ' t)⁻¹ *ᵥ L₁.zeroingY g t) r = _
      rw [Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        L₁.legendreZMatrix_apply]
      have hterm : ∀ j : Fin k, L₁.legendreZ (σ' (j, 0)) t (p₀, 0) *
            ((L₁.legendreYMatrix σ' t)⁻¹ *ᵥ L₁.zeroingY g t) (j, 0) =
          (2 * Pk) * (iteratedDerivWithin k (σ j) (Set.Icc a b) t * v j) := fun j ↦ by
        have hzl := congrFun (L₁.legendreZ_last (σ' (j, 0)) t) 0
        change L₁.legendreZ (σ' (j, 0)) t (p₀, 0) =
          L₁.partialQ (σ' (j, 0)) ⟨k, Nat.lt_succ_self k⟩ t 0 at hzl
        rw [hzl, hpartial_σ j, hYinv_y j]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hZ_row]; dsimp only [q]; ring
  have hB_term : (L₁.zeroingZ g t - (L₁.legendreZMatrix σ' t * (L₁.legendreYMatrix σ' t)⁻¹) *ᵥ
        L₁.zeroingY g t) ⬝ᵥ (L₁.matB t *ᵥ (L₁.zeroingZ g t -
          (L₁.legendreZMatrix σ' t * (L₁.legendreYMatrix σ' t)⁻¹) *ᵥ L₁.zeroingY g t)) =
      2 * Pk * q ^ 2 := by
    rw [L₁.matB_dotProduct_mulVec, hdiag_inv]
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.of_apply]
    change _ * ((2 * Pk)⁻¹ * _) = 2 * Pk * q ^ 2
    rw [hw_top]
    have hne : (2 * Pk) ≠ 0 := mul_ne_zero two_ne_zero hPk_pos.ne'
    field_simp [hne]
  have haug := augWronskian_elim_eq a b h σ t hW_unit
  have hWt' : W.det ≠ 0 := hWt
  have hquot : (wronskianAugOneDim k a b h σ t / subWronskianDetOneDim k a b σ t) ^ 2 = q ^ 2 := by
    rw [subWronskianDetOneDim_def]
    change (wronskianAugOneDim k a b h σ t / W.det) ^ 2 = q ^ 2
    rw [haug, mul_div_cancel_right₀ _ hWt', mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    dsimp only [q, v, W]; simp
  rw [hquad, hB_term, hquot]; dsimp only [Pk]; ring

end EswaranIdentities

section ProjectiveAndGaugeInvariance

/-- **Projective linear-combination invariance**: replacing `σ` by `η_i = ∑_j a_{ji} σ_j`
multiplies the sub-Wronskian matrix on the right by `A` and scales its determinant by `A.det`. -/
theorem subWronskianOneDim_linear_comb {k : ℕ} (a b : ℝ) (hab : a < b)
    (A : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ → ℝ)
    (hσ : ∀ j, ContDiffOn ℝ (k - 1 : ℕ) (σ j) (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    subWronskianOneDim k a b (fun i τ ↦ ∑ j : Fin k, A j i * σ j τ) t =
      subWronskianOneDim k a b σ t * A := by
  ext p i; rw [subWronskianOneDim_apply, Matrix.mul_apply]
  have hsm : ∀ j : Fin k, ContDiffOn ℝ p.1 (fun τ ↦ A j i * σ j τ) (Set.Icc a b) := fun j ↦
    ((hσ j).of_le (Nat.cast_le.2 (by have := p.2; omega))).const_smul (A j i)
  rw [iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Icc hab) fun j _ ↦ (hsm j) t ht]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun τ ↦ A j i * σ j τ) = A j i • σ j from rfl,
    iteratedDerivWithin_const_smul ht (uniqueDiffOn_Icc hab) (A j i)
      (((hσ j).of_le (Nat.cast_le.2 (by have := p.2; omega))) t ht),
    smul_eq_mul, subWronskianOneDim_apply, mul_comm]

/-- **Projective linear-combination determinant invariance**:
`W[∑_j A_{ji} σ_j](t) = det(A) * W[σ](t)`. -/
theorem subWronskianDetOneDim_linear_comb {k : ℕ} (a b : ℝ) (hab : a < b)
    (A : Matrix (Fin k) (Fin k) ℝ) (σ : Fin k → ℝ → ℝ)
    (hσ : ∀ j, ContDiffOn ℝ (k - 1 : ℕ) (σ j) (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    subWronskianDetOneDim k a b (fun i τ ↦ ∑ j : Fin k, A j i * σ j τ) t =
      A.det * subWronskianDetOneDim k a b σ t := by
  rw [subWronskianDetOneDim_def, subWronskianOneDim_linear_comb a b hab A σ hσ ht,
    Matrix.det_mul, mul_comm, subWronskianDetOneDim_def]

/-- **Gauge invariance under scalar rescaling (`φ * σ_i`)**:
`W[φ * σ₁, ..., φ * σ_k](t) = (φ t)^k * W[σ₁, ..., σ_k](t)`. -/
theorem subWronskianDetOneDim_smul_fun {k : ℕ} (a b : ℝ) (hab : a < b)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ (k - 1 : ℕ) φ (Set.Icc a b))
    (σ : Fin k → ℝ → ℝ) (hσ : ∀ i, ContDiffOn ℝ (k - 1 : ℕ) (σ i) (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    subWronskianDetOneDim k a b (fun i τ ↦ φ τ * σ i τ) t =
      (φ t) ^ k * subWronskianDetOneDim k a b σ t := by
  let L_mat : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun p m ↦
    if m.1 ≤ p.1 then (p.1.choose m.1 : ℝ) * iteratedDerivWithin (p.1 - m.1) φ (Set.Icc a b) t
    else 0
  have hL_lt : L_mat.IsLowerTriangular := fun {p m} hpm ↦ by
    have hpm' : ¬ m.1 ≤ p.1 := Nat.not_le_of_lt (OrderDual.ofDual_lt_ofDual.1 hpm)
    dsimp only [L_mat, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hpm'
  have hL_det : L_mat.det = (φ t) ^ k := by
    rw [Matrix.det_of_isLowerTriangular L_mat hL_lt]
    have hdiag : ∀ p : Fin k, L_mat p p = φ t := fun p ↦ by
      simp [L_mat, Nat.choose_self, iteratedDerivWithin_zero]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmat : subWronskianOneDim k a b (fun i τ ↦ φ τ * σ i τ) t =
      L_mat * subWronskianOneDim k a b σ t := by
    ext p i; rw [subWronskianOneDim_apply, Matrix.mul_apply]
    have hcomm : (fun τ ↦ φ τ * σ i τ) = σ i * φ := funext fun τ ↦ mul_comm _ _
    have hsm_σ : ContDiffWithinAt ℝ p.1 (σ i) (Set.Icc a b) t :=
      ((hσ i).of_le (Nat.cast_le.2 (by have := p.2; omega))) t ht
    have hsm_φ : ContDiffWithinAt ℝ p.1 φ (Set.Icc a b) t :=
      (hφ.of_le (Nat.cast_le.2 (by have := p.2; omega))) t ht
    rw [hcomm, iteratedDerivWithin_mul ht (uniqueDiffOn_Icc hab) hsm_σ hsm_φ]
    symm
    calc ∑ m : Fin k, L_mat p m * subWronskianOneDim k a b σ t m i
        = ∑ m : Fin k, if m.1 ≤ p.1 then
            (p.1.choose m.1 : ℝ) * iteratedDerivWithin m.1 (σ i) (Set.Icc a b) t *
              iteratedDerivWithin (p.1 - m.1) φ (Set.Icc a b) t
          else 0 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m.1 ≤ p.1
            · simp only [L_mat, Matrix.of_apply, hm, ↓reduceIte, subWronskianOneDim_apply]; ring
            · dsimp only [L_mat, Matrix.of_apply]
              rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle hm), zero_mul,
                ite_eq_right_iff.mpr (fun hle ↦ absurd hle hm)]
      _ = ∑ m ∈ Finset.range (p.1 + 1), (p.1.choose m : ℝ) *
            iteratedDerivWithin m (σ i) (Set.Icc a b) t *
              iteratedDerivWithin (p.1 - m) φ (Set.Icc a b) t := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun (m : Fin k) _ ↦ m.1)
              (fun m hm ↦ Finset.mem_range.2 (by have := (Finset.mem_filter.1 hm).2; omega))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.1 hm; have := p.2; omega⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  show (⟨m, by have := Finset.mem_range.1 hm; have := p.2; omega⟩ : Fin k).1 ≤
                      p.1 from by
                    dsimp; have := Finset.mem_range.1 hm; omega⟩, rfl⟩)
              (fun _ _ ↦ rfl)
  rw [subWronskianDetOneDim_def, hmat, Matrix.det_mul, hL_det, subWronskianDetOneDim_def]

/-- Conjugate points are preserved under rescaling `σ_i ↦ φ * σ_i` by a nowhere-vanishing `φ`. -/
theorem isConjugateOneDim_smul_fun {k : ℕ} (a b : ℝ) (hab : a < b)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ (k - 1 : ℕ) φ (Set.Icc a b))
    (hφ_ne : ∀ t ∈ Set.Ioc a b, φ t ≠ 0)
    (σ : Fin k → ℝ → ℝ) (hσ : ∀ i, ContDiffOn ℝ (k - 1 : ℕ) (σ i) (Set.Icc a b)) (tStar : ℝ) :
    IsConjugateOneDim a b k (fun i τ ↦ φ τ * σ i τ) tStar ↔ IsConjugateOneDim a b k σ tStar := by
  rw [isConjugateOneDim_iff, isConjugateOneDim_iff]
  refine and_congr_right fun ht ↦ ?_
  rw [subWronskianDetOneDim_smul_fun a b hab φ hφ σ hσ (Set.Ioc_subset_Icc_self ht)]
  simp [pow_ne_zero k (hφ_ne tStar ht)]

end ProjectiveAndGaugeInvariance

section JacobiCurvesOneDim

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Base moving frame `𝒞(t) = (σ_1(t), ..., σ_{2k}(t))ᵀ` (`2k × 1` matrix) of a fundamental
system `σ` in `ℝ^{2k}` (Proposition 3.4). -/
def oneDimBaseFrame {m : ℕ} (σ : Fin m → ℝ → ℝ) (t : ℝ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ σ i t

/-- Unfolded formula for `oneDimBaseFrame`. -/
lemma oneDimBaseFrame_def {m : ℕ} (σ : Fin m → ℝ → ℝ) (t : ℝ) :
    oneDimBaseFrame σ t = Matrix.of fun i _ ↦ σ i t := by rfl

/-- Entrywise evaluation of `oneDimBaseFrame`. -/
@[simp]
lemma oneDimBaseFrame_apply {m : ℕ} (σ : Fin m → ℝ → ℝ) (t : ℝ) (i : Fin m) (j : Fin 1) :
    oneDimBaseFrame σ t i j = σ i t := by rfl

/-- **Proposition 3.4**: for any `2k` linearly independent Jacobi solutions `σ`,
the projective base frame `oneDimBaseFrame σ` is fanning in the divisible Grassmannian on
`[a, b]` (`IsFanningDivisible ... (Set.Icc a b) (2 * k) t` for all `t ∈ [a, b]`). -/
theorem isFanningDivisible_oneDimBaseFrame {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    IsFanningDivisible (oneDimBaseFrame σ) (Set.Icc a b) (2 * k) t := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  let e : (Fin k × Fin 1) ⊕ (Fin k × Fin 1) ≃ Fin (2 * k) :=
    (Equiv.sumCongr (Equiv.prodUnique (Fin k) (Fin 1)) (Equiv.prodUnique (Fin k) (Fin 1))).trans
      (finSumFinEquiv.trans (finCongr (two_mul k).symm))
  let σ'' : Fin (2 * k) → ℝ → Fin 1 → ℝ := fun i τ _ ↦ σ i τ
  have hsol'' : ∀ i, L₁.IsJacobiSolOn (σ'' i) := fun i ↦
    (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos _).1 (hsol i)
  have hlin'' : LinearIndependent ℝ (fun i (τ : Set.Icc L₁.a L₁.b) ↦ σ'' i τ.1) := by
    rwa [ha, hb, linearIndependent_constFin1_iff]
  have hunit := L₁.isUnit_jetFrameMatrix_of_linearIndependent e σ'' hsol'' hlin''
    (by rwa [ha, hb])
  have hsm : ∀ i, ContDiffOn ℝ (2 * k - 1 : ℕ) (σ i) (Set.Icc a b) := fun i ↦
    ((hsol i).contDiffOn_infty a b hab hk P hP_smooth hP_pos).of_le
      (WithTop.coe_le_coe.2 le_top)
  let M := (L₁.jetFrameMatrix σ'' t).reindex (Equiv.refl _) e.symm
  have hunit_reidx : IsUnit (M.reindex e e) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
    exact hunit
  have hunit_T : IsUnit (M.reindex e e)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hunit_reidx
  rw [isFanningDivisible_iff_isUnit_reindex (mul_one (2 * k)).symm]
  convert hunit_T using 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_apply, Equiv.refl_symm,
    jetProlongMatrix_apply, Matrix.transpose_apply, M, L₁.jetFrameMatrix_def, Matrix.of_apply]
  have hpi := iteratedDerivWithin_pi_apply (m := 2 * k - 1) (r := j.1) hab
    (f := fun s ↦ (oneDimBaseFrame σ s).col 0) hsm (by have := j.2; omega) ht i
  have hj_eq : ((finProdFinEquiv.trans (finCongr (mul_one (2 * k)))).symm j).1.1 = j.1 := by
    simp [finProdFinEquiv]
  have hj0 : ((finProdFinEquiv.trans (finCongr (mul_one (2 * k)))).symm j).2 = 0 :=
    Subsingleton.elim _ _
  rw [hj_eq, hj0, hpi]
  simp only [Matrix.col_apply, oneDimBaseFrame_apply]
  rcases hq : e.symm j with ⟨p, c⟩ | ⟨r, c⟩ <;> fin_cases c
  · have hp : p.1 = j.1 := by
      have hj' := congrArg e hq; rw [Equiv.apply_symm_apply] at hj'
      have := congrArg Fin.val hj'
      simpa [e, finSumFinEquiv] using this.symm
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply, Fin.zero_eta, Fin.isValue, L₁.hJet_def,
      ha, hb, Sum.elim_inl, hp, σ'']
    rw [iteratedDerivWithin_constFin1 (σ i) (uniqueDiffOn_Icc hab) j.1 ht]
  · have hr : k + r.1 = j.1 := by
      have hj' := congrArg e hq; rw [Equiv.apply_symm_apply] at hj'
      have := congrArg Fin.val hj'
      simpa [e, finSumFinEquiv, Nat.add_comm] using this.symm
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply, Fin.zero_eta, Fin.isValue, L₁.hJet_def,
      ha, hb, Sum.elim_inr, hr, σ'']
    rw [iteratedDerivWithin_constFin1 (σ i) (uniqueDiffOn_Icc hab) j.1 ht]

/-- Column linear independence of `oneDimBaseFrame σ t` at every `t ∈ [a, b]`. -/
theorem oneDimBaseFrame_linearIndependent {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    LinearIndependent ℝ (oneDimBaseFrame σ t).col := by
  have hfan := isFanningDivisible_oneDimBaseFrame a b hab hk P hP_smooth hP_pos σ hsol hlin ht
  let emb : Fin 1 → Fin (2 * k) × Fin 1 := fun c ↦ (⟨0, by omega⟩, c)
  have hemb : Function.Injective emb := fun c₁ c₂ _ ↦ Subsingleton.elim c₁ c₂
  have hcomp : (oneDimBaseFrame σ t).col =
      (jetProlongMatrix (oneDimBaseFrame σ) (Set.Icc a b) (2 * k) t).col ∘ emb := by
    ext c i; simp [emb, iteratedDerivWithin_zero]
  rw [hcomp]; exact ((isFanningDivisible_iff _ _ _ _).1 hfan).comp emb hemb

/-- Base curve `p(t) = [𝒞(t)]` in `Grassmannian ℝ 1 (Fin (2 * k) → ℝ)`. -/
noncomputable def oneDimBaseCurve (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1)) (t : ℝ) :
    Grassmannian ℝ 1 (Fin (2 * k) → ℝ) :=
  frameGrassmann (oneDimBaseFrame σ (Set.projIcc a b hab.le t))
    (oneDimBaseFrame_linearIndependent a b hab hk P hP_smooth hP_pos σ hsol hlin
      (Set.projIcc a b hab.le t).2)

/-- Unfolded formula for `oneDimBaseCurve`. -/
lemma oneDimBaseCurve_def (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1)) (t : ℝ) :
    oneDimBaseCurve a b hab hk P hP_smooth hP_pos σ hsol hlin t =
      frameGrassmann (oneDimBaseFrame σ (Set.projIcc a b hab.le t))
        (oneDimBaseFrame_linearIndependent a b hab hk P hP_smooth hP_pos σ hsol hlin
          (Set.projIcc a b hab.le t).2) := by rfl

/-- Submodule of `oneDimBaseCurve` on `[a, b]`. -/
@[simp]
lemma oneDimBaseCurve_submodule (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (oneDimBaseCurve a b hab hk P hP_smooth hP_pos σ hsol hlin t).submodule =
      colSpanSubmodule (oneDimBaseFrame σ t) := by
  simp only [oneDimBaseCurve_def, frameGrassmann_submodule, Set.projIcc_of_mem hab.le ht]

/-- Prolonged `2k × k` Jacobi frame `𝒜(t) = (σ_i^(j)(t))` (`0 ≤ i < 2k`, `0 ≤ j < k`), fixing
the L506 source typo (`\dot{\sigma}_1` in row `k`, column `1`). -/
noncomputable def oneDimJacobiFrame (k : ℕ) (a b : ℝ) (σ : Fin (2 * k) → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (2 * k)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ iteratedDerivWithin j.1 (σ i) (Set.Icc a b) t

/-- Unfolded formula for `oneDimJacobiFrame`. -/
lemma oneDimJacobiFrame_def (k : ℕ) (a b : ℝ) (σ : Fin (2 * k) → ℝ → ℝ) (t : ℝ) :
    oneDimJacobiFrame k a b σ t =
      Matrix.of fun i j ↦ iteratedDerivWithin j.1 (σ i) (Set.Icc a b) t := by rfl

/-- Entrywise evaluation of `oneDimJacobiFrame`. -/
@[simp]
lemma oneDimJacobiFrame_apply (k : ℕ) (a b : ℝ) (σ : Fin (2 * k) → ℝ → ℝ) (t : ℝ)
    (i : Fin (2 * k)) (j : Fin k) :
    oneDimJacobiFrame k a b σ t i j = iteratedDerivWithin j.1 (σ i) (Set.Icc a b) t := by rfl

/-- Column linear independence of `oneDimJacobiFrame` at every `t ∈ [a, b]`. -/
theorem oneDimJacobiFrame_linearIndependent {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    LinearIndependent ℝ (oneDimJacobiFrame k a b σ t).col := by
  have hfan := isFanningDivisible_oneDimBaseFrame a b hab hk P hP_smooth hP_pos σ hsol hlin ht
  have hsm : ∀ i, ContDiffOn ℝ (2 * k - 1 : ℕ) (σ i) (Set.Icc a b) := fun i ↦
    ((hsol i).contDiffOn_infty a b hab hk P hP_smooth hP_pos).of_le
      (WithTop.coe_le_coe.2 le_top)
  let emb : Fin k → Fin (2 * k) × Fin 1 := fun j ↦ (⟨j.1, by have := j.2; omega⟩, 0)
  have hemb : Function.Injective emb := fun j₁ j₂ h ↦
    Fin.ext (congrArg (fun x : Fin (2 * k) × Fin 1 ↦ x.1.1) h)
  have hcomp : (oneDimJacobiFrame k a b σ t).col =
      (jetProlongMatrix (oneDimBaseFrame σ) (Set.Icc a b) (2 * k) t).col ∘ emb := by
    ext j i
    have hpi := iteratedDerivWithin_pi_apply (m := 2 * k - 1) (r := j.1) hab
      (f := fun s ↦ (oneDimBaseFrame σ s).col 0) hsm (by have := j.2; omega) ht i
    simp only [Function.comp_apply, Matrix.col_apply, emb, oneDimJacobiFrame_apply,
      jetProlongMatrix_apply]
    rw [hpi]; simp only [Matrix.col_apply, oneDimBaseFrame_apply]
  rw [hcomp]; exact ((isFanningDivisible_iff _ _ _ _).1 hfan).comp emb hemb

/-- The 1D **Jacobi curve** `ℓ(t)` in `Grassmannian ℝ k (Fin (2 * k) → ℝ)` spanned by the
columns of `oneDimJacobiFrame k a b σ t` (Definition L512). -/
noncomputable def oneDimJacobiCurve (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1)) (t : ℝ) :
    Grassmannian ℝ k (Fin (2 * k) → ℝ) :=
  frameGrassmann (oneDimJacobiFrame k a b σ (Set.projIcc a b hab.le t))
    (oneDimJacobiFrame_linearIndependent a b hab hk P hP_smooth hP_pos σ hsol hlin
      (Set.projIcc a b hab.le t).2)

/-- Unfolded formula for `oneDimJacobiCurve`. -/
lemma oneDimJacobiCurve_def (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1)) (t : ℝ) :
    oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin t =
      frameGrassmann (oneDimJacobiFrame k a b σ (Set.projIcc a b hab.le t))
        (oneDimJacobiFrame_linearIndependent a b hab hk P hP_smooth hP_pos σ hsol hlin
          (Set.projIcc a b hab.le t).2) := by rfl

/-- Submodule of `oneDimJacobiCurve` on `[a, b]`. -/
@[simp]
lemma oneDimJacobiCurve_submodule (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin t).submodule =
      colSpanSubmodule (oneDimJacobiFrame k a b σ t) := by
  simp only [oneDimJacobiCurve_def, frameGrassmann_submodule, Set.projIcc_of_mem hab.le ht]

/-- Vertical subspace `𝒱 ⊂ ℝ^{2k}` consisting of vectors with vanishing first `k` coordinates. -/
def verticalSubspaceOneDim (k : ℕ) : Submodule ℝ (Fin (2 * k) → ℝ) where
  carrier := { v | ∀ i : Fin k, v ⟨i.1, by omega⟩ = 0 }
  zero_mem' _ := rfl
  add_mem' hv hw i := by simp [hv i, hw i]
  smul_mem' c _ hv i := by simp [hv i]

/-- Unfolded characterization of `verticalSubspaceOneDim`. -/
lemma verticalSubspaceOneDim_def (k : ℕ) :
    verticalSubspaceOneDim k =
      { carrier := { v | ∀ i : Fin k, v ⟨i.1, by omega⟩ = 0 }
        zero_mem' := fun _ ↦ rfl
        add_mem' := fun hv hw i ↦ by simp [hv i, hw i]
        smul_mem' := fun c _ hv i ↦ by simp [hv i] } := by rfl

/-- Membership characterization for `verticalSubspaceOneDim`. -/
@[simp]
lemma mem_verticalSubspaceOneDim_iff (k : ℕ) (v : Fin (2 * k) → ℝ) :
    v ∈ verticalSubspaceOneDim k ↔ ∀ i : Fin k, v ⟨i.1, by omega⟩ = 0 := Iff.rfl

private lemma finrank_verticalSubspaceOneDim (k : ℕ) :
    Module.finrank ℝ (verticalSubspaceOneDim k) = k := by
  let e : verticalSubspaceOneDim k ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v i ↦ v.1 ⟨k + i.1, by omega⟩
      invFun := fun w ↦ ⟨fun r ↦ if hr : r.1 < k then 0 else w ⟨r.1 - k, by omega⟩, by
        intro i; simp [i.2]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        ext r; by_cases hr : r.1 < k
        · simp [hr, (mem_verticalSubspaceOneDim_iff k v.1).1 v.2 ⟨r.1, hr⟩]
        · simp only [hr, ↓reduceDIte]
          exact congrArg v.1 (Fin.ext (by dsimp; have := r.2; omega))
      right_inv := fun w ↦ by ext i; simp [show ¬ k + i.1 < k by omega] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- `𝒱 = ℓ(a)` when the first `k` solutions `σ₁, ..., σ_k` vanish to order `k - 1` at `a`. -/
theorem verticalSubspaceOneDim_eq_jacobiCurve_left (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hvan : ∀ i : Fin k, ∀ j < k, iteratedDerivWithin j (σ ⟨i.1, by omega⟩) (Set.Icc a b) a = 0)
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1)) :
    verticalSubspaceOneDim k =
      (oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin a).submodule := by
  have ha := Set.left_mem_Icc.mpr hab.le
  rw [oneDimJacobiCurve_submodule a b hab hk P hP_smooth hP_pos σ hsol hlin ha]
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [colSpanSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, mem_verticalSubspaceOneDim_iff]; intro i
    exact hvan i j.1 j.2
  · rw [← oneDimJacobiCurve_submodule a b hab hk P hP_smooth hP_pos σ hsol hlin ha,
      (oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin a).finrank_submodule,
      finrank_verticalSubspaceOneDim]

/-- **Theorem (L519–521)**: if `ℓ(tStar) ∩ 𝒱 = {0}` for all `tStar ∈ (a, b]`, then the
1D quadratic functional is positive definite. -/
theorem positivity_dim1_of_jacobiCurve_disjoint (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hvan : ∀ i : Fin k, ∀ j < k, iteratedDerivWithin j (σ ⟨i.1, by omega⟩) (Set.Icc a b) a = 0)
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    (hdisj : ∀ tStar ∈ Set.Ioc a b,
      (oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin tStar).submodule ⊓
        verticalSubspaceOneDim k = ⊥)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b))
    (hvan_h : IsVanishingJetOnOneDim k a b h) :
    0 ≤ (∫ t in a..b, ∑ l : Fin (k + 1),
        P l t * (iteratedDerivWithin l.1 h (Set.Icc a b) t) ^ 2) ∧
      ((∫ t in a..b, ∑ l : Fin (k + 1),
          P l t * (iteratedDerivWithin l.1 h (Set.Icc a b) t) ^ 2) = 0 →
        ∀ t ∈ Set.Icc a b, h t = 0) := by
  let σ₁ : Fin k → ℝ → ℝ := fun i ↦ σ ⟨i.1, by omega⟩
  have hsol₁ : ∀ i, IsJacobiSolOneDimOn k a b P (σ₁ i) := fun i ↦ hsol ⟨i.1, by omega⟩
  have hlin₁ : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ₁ i τ.1) :=
    hlin.comp (fun i : Fin k ↦ ⟨i.1, by omega⟩) fun i₁ i₂ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)
  have hconj : ¬ ∃ tStar, IsConjugateOneDim a b k σ₁ tStar := by
    rintro ⟨tStar, htStar, hW0⟩
    have htIcc := Set.Ioc_subset_Icc_self htStar
    have hnot : ¬ IsUnit (subWronskianOneDim k a b σ₁ tStar)ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero, not_not]
      exact hW0
    rw [← Matrix.mulVec_injective_iff_isUnit] at hnot
    dsimp only [Function.Injective] at hnot; push Not at hnot
    obtain ⟨c₁, c₂, hmc, hcne⟩ := hnot
    let c := c₁ - c₂
    have hc0 : c ≠ 0 := sub_ne_zero.2 hcne
    have hWc : (subWronskianOneDim k a b σ₁ tStar)ᵀ *ᵥ c = 0 := by
      dsimp only [c]; rw [Matrix.mulVec_sub, hmc, sub_self]
    let v : Fin (2 * k) → ℝ := oneDimJacobiFrame k a b σ tStar *ᵥ c
    have hv_ne : v ≠ 0 := fun hv0 ↦ hc0 (funext (Fintype.linearIndependent_iff.1
      (oneDimJacobiFrame_linearIndependent a b hab hk P hP_smooth hP_pos σ hsol hlin htIcc) c
      (by ext i; simpa [v, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
        congrFun hv0 i)))
    have hv_mem : v ∈
        (oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin tStar).submodule ⊓
          verticalSubspaceOneDim k := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · rw [oneDimJacobiCurve_submodule a b hab hk P hP_smooth hP_pos σ hsol hlin htIcc,
          mem_colSpanSubmodule_iff]
        exact ⟨c, rfl⟩
      · rw [mem_verticalSubspaceOneDim_iff]; intro i
        simpa [v, Matrix.mulVec, dotProduct, oneDimJacobiFrame_apply, subWronskianOneDim_apply,
          σ₁] using congrFun hWc i
    rw [hdisj tStar htStar, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  exact positivity_dim1 a b hab hk P hP_smooth hP_pos σ₁ hsol₁ hvan hlin₁ hconj hh hvan_h

/-- **Proposition (L526–535)**: the 1D Jacobi curve `ℓ(t)` has Grassmannian rank `1` at every
`t ∈ [a, b]`. -/
theorem grassmannCurveRank_oneDimJacobiCurve_eq_one (a b : ℝ) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t)
    (σ : Fin (2 * k) → ℝ → ℝ) (hsol : ∀ i, IsJacobiSolOneDimOn k a b P (σ i))
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    grassmannCurveRank (oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin)
      (Set.Icc a b) t = 1 := by
  let 𝒜 := oneDimJacobiFrame k a b σ
  let 𝒜' : Matrix (Fin (2 * k)) (Fin k) ℝ :=
    Matrix.of fun i j ↦ iteratedDerivWithin (j.1 + 1) (σ i) (Set.Icc a b) t
  have h𝒜_deriv : HasDerivWithinAt 𝒜 𝒜' (Set.Icc a b) t := by
    rw [hasDerivWithinAt_matrix_iff]; intro i j
    have hsm := (hsol i).contDiffOn_infty a b hab hk P hP_smooth hP_pos
    exact hasDerivWithinAt_iteratedDerivWithin hab (hsm.of_le (WithTop.coe_le_coe.2 le_top)) ht
  have hadd := rank_frameGrassmann_add_eq (𝒜 := 𝒜)
    (ℓ := oneDimJacobiCurve a b hab hk P hP_smooth hP_pos σ hsol hlin)
    ht (uniqueDiffOn_Icc hab t ht)
    (fun s hs ↦ oneDimJacobiCurve_submodule a b hab hk P hP_smooth hP_pos σ hsol hlin hs)
    (fun s hs ↦ oneDimJacobiFrame_linearIndependent a b hab hk P hP_smooth hP_pos σ hsol hlin hs)
    h𝒜_deriv
  let B : Matrix (Fin (2 * k)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i m ↦ iteratedDerivWithin m.1 (σ i) (Set.Icc a b) t
  have hfan := isFanningDivisible_oneDimBaseFrame a b hab hk P hP_smooth hP_pos σ hsol hlin ht
  have hsm : ∀ i, ContDiffOn ℝ (2 * k - 1 : ℕ) (σ i) (Set.Icc a b) := fun i ↦
    ((hsol i).contDiffOn_infty a b hab hk P hP_smooth hP_pos).of_le
      (WithTop.coe_le_coe.2 le_top)
  let emb : Fin (k + 1) → Fin (2 * k) × Fin 1 := fun m ↦ (⟨m.1, by have := m.2; omega⟩, 0)
  have hemb : Function.Injective emb := fun m₁ m₂ h ↦
    Fin.ext (congrArg (fun x : Fin (2 * k) × Fin 1 ↦ x.1.1) h)
  have hB_col : B.col =
      (jetProlongMatrix (oneDimBaseFrame σ) (Set.Icc a b) (2 * k) t).col ∘ emb := by
    ext m i
    have hpi := iteratedDerivWithin_pi_apply (m := 2 * k - 1) (r := m.1) hab
      (f := fun s ↦ (oneDimBaseFrame σ s).col 0) hsm (by have := m.2; omega) ht i
    simp only [Function.comp_apply, Matrix.col_apply, B, Matrix.of_apply, emb,
      jetProlongMatrix_apply]
    rw [hpi]; simp only [Matrix.col_apply, oneDimBaseFrame_apply]
  have hB_lin : LinearIndependent ℝ B.col := by
    rw [hB_col]; exact ((isFanningDivisible_iff _ _ _ _).1 hfan).comp emb hemb
  have hB_rank : B.rank = k + 1 := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective B).2 (Matrix.mulVec_injective_iff.2 hB_lin),
      Fintype.card_fin]
  have hrange : Set.range (Matrix.fromCols (𝒜 t) 𝒜').col = Set.range B.col := by
    ext v; constructor
    · rintro ⟨j | j, rfl⟩
      · exact ⟨j.castSucc, by ext i; simp [𝒜, B]⟩
      · exact ⟨j.succ, by ext i; simp [𝒜', B]⟩
    · rintro ⟨m, rfl⟩
      induction m using Fin.cases with
      | zero => exact ⟨Sum.inl ⟨0, hk⟩, by ext i; simp [𝒜, B]⟩
      | succ j => exact ⟨Sum.inr j, by ext i; simp [𝒜', B]⟩
  have hrank_eq : (Matrix.fromCols (𝒜 t) 𝒜').rank = B.rank := by
    rw [rank_eq_finrank_colSpanSubmodule, rank_eq_finrank_colSpanSubmodule,
      colSpanSubmodule_eq_span, colSpanSubmodule_eq_span, hrange]
  rw [hrank_eq, hB_rank] at hadd; omega

/-- Existence of a `2k`-element fundamental system `σ` of 1D Jacobi solutions on `[a, b]` whose
first `k` solutions vanish up to order `k - 1` at `a`. -/
theorem exists_symplectic_fundamental_jacobi_oneDim {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) :
    ∃ σ : Fin (2 * k) → ℝ → ℝ,
      (∀ i, IsJacobiSolOneDimOn k a b P (σ i)) ∧
      (∀ i : Fin k, ∀ j < k, iteratedDerivWithin j (σ ⟨i.1, by omega⟩) (Set.Icc a b) a = 0) ∧
      LinearIndependent ℝ (fun i (τ : Set.Icc a b) ↦ σ i τ.1) := by
  let L₁ := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L₁.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L₁.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  obtain ⟨H, Φ, hJac, hSm, _, hSp, _, hLeg, hVan⟩ := L₁.exists_symplectic_fundamental_jacobi
  have haIcc : L₁.a ∈ Set.Icc L₁.a L₁.b := Set.left_mem_Icc.mpr L₁.hab.le
  have hΦ_unit : IsUnit (Φ L₁.a) := by
    rw [Matrix.isUnit_iff_isUnit_det, SymplecticGroup.det_eq_one (hSp L₁.a)]; exact isUnit_one
  have hΦ_eq : Φ L₁.a = L₁.legendreMatrix L₁.a * L₁.jetFrameMatrix H L₁.a := by
    ext i q
    have hcol := congrFun (L₁.legendreTransform_eq_legendreMatrix_mulVec
      ((hSm q).of_le (WithTop.coe_le_coe.2 le_top)) haIcc) i
    rw [← hLeg L₁.a haIcc q] at hcol
    simpa [L₁.jetFrameMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol
  have hcol_jet : LinearIndependent ℝ (L₁.jetFrameMatrix H L₁.a).col := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmv : L₁.jetFrameMatrix H L₁.a *ᵥ c = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hc i
    have hmvΦ : Φ L₁.a *ᵥ c = 0 := by rw [hΦ_eq, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
    exact congrFun
      (Matrix.mulVec_injective_of_isUnit hΦ_unit (hmvΦ.trans (Matrix.mulVec_zero _).symm))
  have hlin_H := (L₁.linearIndependent_jetFrameMatrix_col_iff_on H hJac haIcc).1 hcol_jet
  let e : (Fin k × Fin 1) ⊕ (Fin k × Fin 1) ≃ Fin (2 * k) :=
    (Equiv.sumCongr (Equiv.prodUnique (Fin k) (Fin 1)) (Equiv.prodUnique (Fin k) (Fin 1))).trans
      (finSumFinEquiv.trans (finCongr (two_mul k).symm))
  let σ : Fin (2 * k) → ℝ → ℝ := fun i τ ↦ H (e.symm i) τ 0
  refine ⟨σ, fun i ↦ ?_, fun i j hj ↦ ?_, ?_⟩
  · have hEq : (fun τ (_ : Fin 1) ↦ σ i τ) = H (e.symm i) :=
      funext fun τ ↦ funext fun c ↦ by fin_cases c; rfl
    exact (isJacobiSolOneDimOn_iff_isJacobiSolOn a b hab hk P hP_smooth hP_pos (σ i)).2
      (hEq ▸ hJac (e.symm i))
  · have he_inl : e.symm ⟨i.1, by omega⟩ = Sum.inl (i, 0) :=
      e.symm_apply_eq.2 (Fin.ext (by simp [e, finSumFinEquiv]))
    have hσ_eq : σ ⟨i.1, by omega⟩ = fun τ ↦ H (Sum.inl (i, 0)) τ 0 := by
      ext τ; simp [σ, he_inl]
    have h0 := congrFun (hVan (i, 0) j hj) 0
    have hEq : (fun τ (_ : Fin 1) ↦ H (Sum.inl (i, 0)) τ 0) = H (Sum.inl (i, 0)) :=
      funext fun τ ↦ funext fun c ↦ by fin_cases c; rfl
    rw [ha, hb, ← hEq, iteratedDerivWithin_constFin1 _ (uniqueDiffOn_Icc hab) j
      (Set.left_mem_Icc.mpr hab.le)] at h0
    rwa [hσ_eq]
  · rw [← linearIndependent_constFin1_iff a b σ]
    have hEq : (fun i (τ : Set.Icc a b) (_ : Fin 1) ↦ σ i τ.1) =
        fun i (τ : Set.Icc a b) ↦ H (e.symm i) τ.1 :=
      funext fun i ↦ funext fun τ ↦ funext fun c ↦ by fin_cases c; rfl
    rw [hEq]
    have hlin_H' : LinearIndependent ℝ (fun q (τ : Set.Icc a b) ↦ H q τ.1) := by
      rwa [← ha, ← hb]
    exact hlin_H'.comp e.symm e.symm.injective

end JacobiCurvesOneDim

end Papers.arxiv_1510_02762
