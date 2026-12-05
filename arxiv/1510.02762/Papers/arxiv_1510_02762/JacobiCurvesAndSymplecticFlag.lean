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
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Jacobi Curves, Non-Fanning Rank, and Symplectic Flags

Formalizes §4.2–4.3 of `arXiv:1510.02762v1` (lines 823–978):
- **§4.2 Generalized Fanning & Higher-Order Jacobi Curve**: `jacobiBaseFrame` (Eq. (4.5)),
  `isFanningDivisible_jacobiBaseFrame` (Theorem 4.7), `jacobiCurveBase`,
  `jacobiCurve` (Definition 4.8, Eq. (4.6)), `verticalSubspace`,
  `verticalSubspace_eq_jacobiCurve_left`, `positivity_of_jacobiCurve_disjoint` (Theorem 4.9), and
  `grassmannCurveRank_jacobiCurve_eq` (Theorem 4.10, proving rank `n` and non-fanning for
  `1 < k` and `0 < n`).
- **§4.3 Canonical Symplectic Form & Symplectic Flag Theorem**: `canonSymplecticForm` pulled back
  from `TauCeti.stdSymplecticForm`, `legendreFrameMatrix_mem_symplecticGroup_of_at_left`, the
  vanishing symplectic jet pairings Eqs. (4.9)–(4.10), the repaired Symplectic Flag Theorem
  `sympFrameFlag_of_symplectic` (Theorem 4.11), and existential realization `exists_sympFrameFlag`
  via `exists_symplectic_fundamental_jacobi`.
- **Counterexample**: `sympFrame_counterexample_without_symplectic_ic` and
  `not_sympFrameFlag_without_symplectic_ic`, showing that unamended Theorem 4.11 fails
  for `k = 2, n = 1, L(h) = (1/2) ∫₀¹ (h'')²` and `h = ![t²/2, t³/6, 1, t]` without the
  symplectic initial condition of L948.

## Source correspondence (`main.tex`)

- §4.2 (Theorem 4.7, Definition 4.8, Theorems 4.9–4.10, L826–882): `jacobiBaseFrame`,
  `isFanningDivisible_jacobiBaseFrame`, `jacobiCurveBase`, `jacobiCurve`, `verticalSubspace`,
  `verticalSubspace_eq_jacobiCurve_left`, `positivity_of_jacobiCurve_disjoint`,
  `grassmannCurveRank_jacobiCurve_eq`.
- §4.3 (Theorem 4.11, Eqs. (4.7)–(4.10), L883–978): `canonSymplecticForm`,
  `legendreFrameMatrix_mem_symplecticGroup_of_at_left`, `symplectic_jet_pairing_eq_zero_lower`,
  `symplectic_jet_pairing_eq_zero_upper`, `orthogonal_jacobiFlagSubmodule_eq`,
  `sympFrameFlag_of_symplectic`, `exists_sympFrameFlag`.

## Formalization notes

- L856 writes `\mathcal{V}_{kn}^{2kn} \subset \mathbb{R}^{2k}` instead of `\mathbb{R}^{2kn}`;
  `verticalSubspace k n` lives in the ambient `2kn`-dimensional space.
- Theorem 4.11 (L890) omits the symplectic initial condition `Φ(a) ∈ Sp(2kn, ℝ)` (in particular
  `Φ(a)ᵀ = -J`, L948) from its statement; `sympFrameFlag_of_symplectic` repairs the theorem and
  `sympFrame_counterexample_without_symplectic_ic` witnesses failure without that hypothesis.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1510_02762

section Helpers

private noncomputable def evalMatCLM {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix p q ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma eq_sum_single {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A

private lemma hasDerivWithinAt_matrix_iff {p q : Type*} [Finite p] [Finite q]
    {X : ℝ → Matrix p q ℝ} {X' : Matrix p q ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' s t ↔ ∀ i j, HasDerivWithinAt (fun τ ↦ X τ i j) (X' i j) s t := by
  classical
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  refine ⟨fun h i j ↦ (evalMatCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun τ ↦ ∑ i, ∑ j, X τ i j • Matrix.single i j (1 : ℝ)) = X from
    funext fun τ ↦ (eq_sum_single (X τ)).symm, ← eq_sum_single X'] at hd

private lemma iteratedDerivWithin_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m r : ℕ) (f : ℝ → E) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin r f s) s x = iteratedDerivWithin (m + r) f s x := by
  have h1 : iteratedDerivWithin r f s = (fun g : ℝ → E ↦ derivWithin g s)^[r] f :=
    funext fun y ↦ iteratedDerivWithin_eq_iterate
  rw [iteratedDerivWithin_eq_iterate, h1, ← Function.iterate_add_apply,
    ← iteratedDerivWithin_eq_iterate]

private lemma contDiffOn_iteratedDerivWithin_of_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m r : ℕ} {f : ℝ → E} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ (m + r : ℕ) f s) : ContDiffOn ℝ m (iteratedDerivWithin r f s) s := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs] at hf ⊢
  have hiter : ∀ j, iteratedDerivWithin j (iteratedDerivWithin r f s) s =
      iteratedDerivWithin (j + r) f s := fun j ↦
    funext (iteratedDerivWithin_iteratedDerivWithin j r f s)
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

private lemma iteratedDerivWithin_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {a b : ℝ} (hab : a < b)
    (m : ℕ) {f : ℝ → E} (hf : ContDiffOn ℝ (m : ℕ) f (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin m (fun τ ↦ L (f τ)) (Set.Icc a b) t =
      L (iteratedDerivWithin m f (Set.Icc a b) t) := by
  induction m generalizing t with
  | zero => simp only [iteratedDerivWithin_zero]
  | succ m ih =>
      have hfm : ContDiffOn ℝ (m : ℕ) f (Set.Icc a b) :=
        hf.of_le (Nat.cast_le.mpr (Nat.le_succ m))
      have heq : Set.EqOn (iteratedDerivWithin m (fun τ ↦ L (f τ)) (Set.Icc a b))
          (fun τ ↦ L (iteratedDerivWithin m f (Set.Icc a b) τ)) (Set.Icc a b) :=
        fun τ hτ ↦ ih hfm hτ
      have hd : HasDerivWithinAt (fun τ ↦ L (iteratedDerivWithin m f (Set.Icc a b) τ))
          (L (iteratedDerivWithin (m + 1) f (Set.Icc a b) t)) (Set.Icc a b) t :=
        L.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_iteratedDerivWithin hab hf ht)
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht),
        hd.derivWithin (uniqueDiffOn_Icc hab t ht), iteratedDerivWithin_succ]

private lemma isUnit_smul_of_ne_zero {p : Type*} [Fintype p] [DecidableEq p]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix p p ℝ} (hA : IsUnit A) : IsUnit (c • A) := by
  refine ⟨⟨c • A, c⁻¹ • (hA.unit.inv : Matrix p p ℝ), ?_, ?_⟩, rfl⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hA.unit.mul_inv
  · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact hA.unit.inv_mul

private lemma colSpanSubmodule_reindex_right {m ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix m ι₁ ℝ) (e : ι₁ ≃ ι₂) :
    colSpanSubmodule (A.reindex (Equiv.refl m) e) = colSpanSubmodule A := by
  rw [colSpanSubmodule_eq_span, colSpanSubmodule_eq_span]
  congr 1; ext v
  simp only [Set.mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, ?_⟩⟩
  rw [← hi]; ext r; simp

private lemma grassmannCurveRank_mapEquiv {r : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (ℓ : ℝ → Grassmannian ℝ r V) {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hU : UniqueDiffWithinAt ℝ I t) :
    grassmannCurveRank (fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv) I t =
      grassmannCurveRank ℓ I t ∧
    (IsDifferentiableGrassmannCurve (fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv) I t ↔
      IsDifferentiableGrassmannCurve ℓ I t) := by
  let conj : (V →L[ℝ] V) →L[ℝ] (W →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ W V W e.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ W V V).flip e.symm.toContinuousLinearMap)
  let conjInv : (W →L[ℝ] W) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ V W V e.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ V W W).flip e.toContinuousLinearMap)
  have hadapt : ∀ ρ, IsAdaptedProjCurve ℓ ρ I →
      IsAdaptedProjCurve (fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv) (fun s ↦ conj (ρ s)) I :=
    fun ρ hρ ↦ (isAdaptedProjCurve_iff _ _ _).2 fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]; ext w
      have hw := congrArg (fun f : V →L[ℝ] V ↦ f (e.symm w)) (hρ.isIdempotentElem hs).eq
      change (ρ s) ((ρ s) (e.symm w)) = (ρ s) (e.symm w) at hw
      change e (ρ s (e.symm (e (ρ s (e.symm w))))) = e (ρ s (e.symm w))
      rw [e.symm_apply_apply, hw]
    · rw [Grassmannian.mapEquiv_submodule, ← hρ.range_eq hs]
      ext w; simp only [LinearMap.mem_range, Submodule.mem_map]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨ρ s (e.symm x), ⟨e.symm x, rfl⟩, hx⟩, fun ⟨v, ⟨u, hu⟩, hv⟩ ↦ ?_⟩
      change (ρ s) u = v at hu
      refine ⟨e u, ?_⟩
      change e (ρ s (e.symm (e u))) = w
      rw [e.symm_apply_apply, hu]
      exact hv
  have hadaptInv : ∀ ρ,
      IsAdaptedProjCurve (fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv) ρ I →
      IsAdaptedProjCurve ℓ (fun s ↦ conjInv (ρ s)) I :=
    fun ρ hρ ↦ (isAdaptedProjCurve_iff _ _ _).2 fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]; ext v
      have hv := congrArg (fun f : W →L[ℝ] W ↦ f (e v)) (hρ.isIdempotentElem hs).eq
      change (ρ s) ((ρ s) (e v)) = (ρ s) (e v) at hv
      change e.symm (ρ s (e (e.symm (ρ s (e v))))) = e.symm (ρ s (e v))
      rw [e.apply_symm_apply, hv]
    · ext v
      have hrg : LinearMap.range (ρ s : W →ₗ[ℝ] W) =
          (ℓ s).submodule.map e.toLinearEquiv.toLinearMap := by
        simpa [Grassmannian.mapEquiv_submodule] using hρ.range_eq hs
      simp only [LinearMap.mem_range]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hv ↦ ⟨v, ?_⟩⟩
      · have hmem : ρ s (e x) ∈ (ℓ s).submodule.map e.toLinearEquiv.toLinearMap :=
          hrg ▸ ⟨e x, rfl⟩
        rcases hmem with ⟨u, hu, hu2⟩
        have hu2' : e u = (ρ s) (e x) := hu2
        change e.symm ((ρ s) (e x)) = v at hx
        rw [← hu2', e.symm_apply_apply] at hx; exact hx ▸ hu
      · have hmem : e v ∈ LinearMap.range (ρ s : W →ₗ[ℝ] W) := hrg ▸ ⟨v, hv, rfl⟩
        rcases hmem with ⟨w, hw⟩
        have hfix := congrArg (fun f : W →L[ℝ] W ↦ f w) (hρ.isIdempotentElem hs).eq
        change (ρ s) ((ρ s) w) = (ρ s) w at hfix
        change (ρ s) w = e v at hw
        rw [hw] at hfix
        change e.symm ((ρ s) (e v)) = v
        rw [hfix, e.symm_apply_apply]
  have hdiff : IsDifferentiableGrassmannCurve (fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv) I t ↔
      IsDifferentiableGrassmannCurve ℓ I t := by
    rw [isDifferentiableGrassmannCurve_iff, isDifferentiableGrassmannCurve_iff]
    exact ⟨fun ⟨ρ, hρ, hd⟩ ↦ ⟨fun s ↦ conjInv (ρ s), hadaptInv ρ hρ,
        conjInv.differentiableAt.comp_differentiableWithinAt t hd⟩,
      fun ⟨ρ, hρ, hd⟩ ↦ ⟨fun s ↦ conj (ρ s), hadapt ρ hρ,
        conj.differentiableAt.comp_differentiableWithinAt t hd⟩⟩
  refine ⟨?_, hdiff⟩
  by_cases hd : IsDifferentiableGrassmannCurve ℓ I t
  · rcases (isDifferentiableGrassmannCurve_iff _ _ _).1 hd with ⟨ρ, hρ, hρd⟩
    let ℓW := fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv
    let D : V →L[ℝ] V := derivWithin ρ I t
    have hρWd := conj.hasFDerivAt.comp_hasDerivWithinAt t hρd.hasDerivWithinAt
    rw [grassmannCurveRank_eq_finrank_comp_proj ht hU (hadapt ρ hρ) hρWd,
      grassmannCurveRank_eq_finrank_comp_proj ht hU hρ hρd.hasDerivWithinAt]
    have hrg : LinearMap.range
          ((conj D : W →L[ℝ] W).toLinearMap.comp (ℓW t).submodule.subtype) =
        (LinearMap.range (D.toLinearMap.comp (ℓ t).submodule.subtype)).map
          e.toLinearEquiv.toLinearMap := by
      rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype,
        Submodule.range_subtype]
      change ((ℓ t).submodule.map e.toLinearEquiv.toLinearMap).map
            (conj D : W →L[ℝ] W).toLinearMap =
        ((ℓ t).submodule.map D.toLinearMap).map e.toLinearEquiv.toLinearMap
      rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1; ext v; simp [conj]
    rw [hrg, LinearEquiv.finrank_map_eq]
  · have hdW : ¬ IsDifferentiableGrassmannCurve
        (fun s ↦ (ℓ s).mapEquiv e.toLinearEquiv) I t := fun h ↦ hd (hdiff.1 h)
    rw [grassmannCurveRank_def, grassmannCurveRank_def,
      grassmannCurveDeriv_of_not_differentiable hdW, grassmannCurveDeriv_of_not_differentiable hd,
      LinearMap.range_zero, LinearMap.range_zero, finrank_bot, finrank_bot]

private def twoMulFinEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

private def jetColEquiv (k n : ℕ) : Fin (2 * k) × Fin n ≃ (Fin k × Fin n) ⊕ (Fin k × Fin n) where
  toFun p := Sum.map (·, p.2) (·, p.2) ((twoMulFinEquiv k).symm p.1)
  invFun := Sum.elim (fun (p, c) ↦ (twoMulFinEquiv k (Sum.inl p), c))
    (fun (r, c) ↦ (twoMulFinEquiv k (Sum.inr r), c))
  left_inv p := by
    rcases p with ⟨d, c⟩
    rcases h : (twoMulFinEquiv k).symm d with a | b <;>
      simp [show d = twoMulFinEquiv k _ from (Equiv.symm_apply_eq (twoMulFinEquiv k)).1 h]
  right_inv q := by rcases q with ⟨p, c⟩ | ⟨r, c⟩ <;> simp

end Helpers

section JacobiCurves

variable {k n : ℕ}

/-- Canonical coordinate equivalence `(Fin k × Fin n) ⊕ (Fin k × Fin n) ≃ Fin (2 * k * n)`. -/
def jacobiCoordEquiv (k n : ℕ) : (Fin k × Fin n) ⊕ (Fin k × Fin n) ≃ Fin (2 * k * n) :=
  ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by ring))

/-- Definitional unfolding of `jacobiCoordEquiv`. -/
theorem jacobiCoordEquiv_def (k n : ℕ) :
    jacobiCoordEquiv k n =
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv).trans
        (finCongr (by ring)) := by rfl

/-- Continuous linear equivalence identifying `Fin (2 * k * n) → ℝ` with
`((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ`. -/
noncomputable def jacobiCoordCLE (k n : ℕ) :
    (Fin (2 * k * n) → ℝ) ≃L[ℝ] (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) where
  __ := LinearEquiv.funCongrLeft ℝ ℝ (jacobiCoordEquiv k n)
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (jacobiCoordEquiv k n i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply ((jacobiCoordEquiv k n).symm i)

/-- Definitional unfolding of `jacobiCoordCLE`. -/
theorem jacobiCoordCLE_def (k n : ℕ) (v : Fin (2 * k * n) → ℝ) :
    jacobiCoordCLE k n v = v ∘ jacobiCoordEquiv k n := by rfl

/-- Coordinate evaluation of `jacobiCoordCLE`. -/
@[simp]
theorem jacobiCoordCLE_apply (k n : ℕ) (v : Fin (2 * k * n) → ℝ)
    (i : (Fin k × Fin n) ⊕ (Fin k × Fin n)) :
    jacobiCoordCLE k n v i = v (jacobiCoordEquiv k n i) := by rfl

/-- Coordinate evaluation of `(jacobiCoordCLE k n).symm`. -/
@[simp]
theorem jacobiCoordCLE_symm_apply (k n : ℕ)
    (v : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) (i : Fin (2 * k * n)) :
    (jacobiCoordCLE k n).symm v i = v ((jacobiCoordEquiv k n).symm i) := by rfl

/-- The `2kn × n` frame matrix `𝒜(t)` whose rows are the transpose `hᵢ(t)ᵀ` of a fundamental
set of Jacobi solutions (Eq. (4.5)). -/
def QuadraticLagrangian.jacobiBaseFrame (_L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) (Fin n) ℝ :=
  Matrix.of fun i c ↦ h i t c

/-- Definitional unfolding of `QuadraticLagrangian.jacobiBaseFrame`. -/
theorem QuadraticLagrangian.jacobiBaseFrame_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.jacobiBaseFrame h t = Matrix.of fun i c ↦ h i t c := by rfl

/-- Entrywise evaluation of `QuadraticLagrangian.jacobiBaseFrame`. -/
@[simp]
theorem QuadraticLagrangian.jacobiBaseFrame_apply (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ)
    (i : (Fin k × Fin n) ⊕ (Fin k × Fin n)) (c : Fin n) :
    L.jacobiBaseFrame h t i c = h i t c := by rfl

/-- Coordinate-reindexed `Fin (2 * k * n) × Fin n` version of `L.jacobiBaseFrame h t`. -/
def QuadraticLagrangian.jacobiBaseFrameFin (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix (Fin (2 * k * n)) (Fin n) ℝ :=
  (L.jacobiBaseFrame h t).reindex (jacobiCoordEquiv k n) (Equiv.refl (Fin n))

/-- Definitional unfolding of `QuadraticLagrangian.jacobiBaseFrameFin`. -/
theorem QuadraticLagrangian.jacobiBaseFrameFin_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.jacobiBaseFrameFin h t =
      (L.jacobiBaseFrame h t).reindex (jacobiCoordEquiv k n) (Equiv.refl (Fin n)) := by rfl

/-- Entrywise evaluation of `QuadraticLagrangian.jacobiBaseFrameFin`. -/
@[simp]
theorem QuadraticLagrangian.jacobiBaseFrameFin_apply (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ)
    (r : Fin (2 * k * n)) (c : Fin n) :
    L.jacobiBaseFrameFin h t r c = h ((jacobiCoordEquiv k n).symm r) t c := by rfl

private lemma iteratedDerivWithin_jacobiBaseFrameFin_col (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q)) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b)
    (r : Fin (2 * k * n)) (c : Fin n) :
    iteratedDerivWithin m (fun τ ↦ (L.jacobiBaseFrameFin h τ).col c) (Set.Icc L.a L.b) t r =
      iteratedDerivWithin m (h ((jacobiCoordEquiv k n).symm r)) (Set.Icc L.a L.b) t c := by
  have hsm : ∀ q, ContDiffOn ℝ m (h q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hcol_sm : ContDiffOn ℝ m (fun τ ↦ (L.jacobiBaseFrameFin h τ).col c) (Set.Icc L.a L.b) :=
    contDiffOn_pi.2 fun row ↦ contDiffOn_pi.1 (hsm ((jacobiCoordEquiv k n).symm row)) c
  have h1 := iteratedDerivWithin_clm_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k * n) ↦ ℝ) r) L.hab m hcol_sm ht
  have h2 := iteratedDerivWithin_clm_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c) L.hab m
    (hsm ((jacobiCoordEquiv k n).symm r)) ht
  exact h1.symm.trans h2

private lemma jetProlongMatrix_jacobiBaseFrameFin_eq (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q)) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    jetProlongMatrix (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) (2 * k) t =
      ((L.jetFrameMatrix h t)ᵀ).reindex (jacobiCoordEquiv k n) (jetColEquiv k n).symm := by
  ext r ⟨d, c⟩
  rw [jetProlongMatrix_apply, iteratedDerivWithin_jacobiBaseFrameFin_col L h hsol d.1 ht r c]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.transpose_apply,
    QuadraticLagrangian.jetFrameMatrix_def, Matrix.of_apply, QuadraticLagrangian.hJet_def,
    jetColEquiv, Equiv.coe_fn_mk]
  rcases hdc : (twoMulFinEquiv k).symm d with p | p
  · have hp : d.1 = p.1 := by
      have hd' := congrArg Fin.val ((Equiv.symm_apply_eq (twoMulFinEquiv k)).1 hdc)
      simpa [twoMulFinEquiv] using hd'
    simp [hp]
  · have hp : d.1 = k + p.1 := by
      have hd' := congrArg Fin.val ((Equiv.symm_apply_eq (twoMulFinEquiv k)).1 hdc)
      simpa [twoMulFinEquiv, Nat.add_comm] using hd'
    simp [hp]

/-- **Theorem 4.7 (Generalized Fanning Theorem)**: for any fundamental set
of `2kn` linearly independent Jacobi solutions `h` on `[L.a, L.b]`, the `(2k - 1)`-jet prolongation
of `L.jacobiBaseFrameFin h` has full rank at every `t ∈ [L.a, L.b]`. -/
theorem QuadraticLagrangian.isFanningDivisible_jacobiBaseFrame (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    IsFanningDivisible (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) (2 * k) t := by
  have hunit : IsUnit (L.jetFrameMatrix h t) := by
    simpa [Matrix.reindex_apply] using
      L.isUnit_jetFrameMatrix_of_linearIndependent (Equiv.refl _) h hsol hlin ht
  have hunitT : IsUnit (L.jetFrameMatrix h t)ᵀ := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  have hliT : LinearIndependent ℝ (L.jetFrameMatrix h t)ᵀ.col :=
    Matrix.mulVec_injective_iff.1 (Matrix.mulVec_injective_iff_isUnit.2 hunitT)
  rw [isFanningDivisible_iff, jetProlongMatrix_jacobiBaseFrameFin_eq L h hsol ht]
  rw [show (((L.jetFrameMatrix h t)ᵀ).reindex
      (jacobiCoordEquiv k n) (jetColEquiv k n).symm).col =
      fun j ↦ (jacobiCoordCLE k n).symm
        ((L.jetFrameMatrix h t)ᵀ.col (jetColEquiv k n j)) from by ext j r; rfl]
  exact (LinearMap.linearIndependent_iff (jacobiCoordCLE k n).symm.toLinearMap
    (jacobiCoordCLE k n).symm.toLinearEquiv.ker).2
    (hliT.comp (jetColEquiv k n) (jetColEquiv k n).injective)

/-- Stage `i` of the canonical Jacobi flag in `((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ`,
spanned by `𝒜(t), 𝒜'(t), ..., 𝒜^{(i)}(t)`. -/
noncomputable def QuadraticLagrangian.jacobiFlagSubmodule (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (i : ℕ) (t : ℝ) :
    Submodule ℝ (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :=
  (canonicalFlagSubmodule (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) i t).map
    (jacobiCoordCLE k n).toLinearMap

/-- Definitional unfolding of `QuadraticLagrangian.jacobiFlagSubmodule`. -/
theorem QuadraticLagrangian.jacobiFlagSubmodule_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (i : ℕ) (t : ℝ) :
    L.jacobiFlagSubmodule h i t =
      (canonicalFlagSubmodule (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) i t).map
        (jacobiCoordCLE k n).toLinearMap := by rfl

/-- Monotonicity of `L.jacobiFlagSubmodule h i t` in the stage index `i`. -/
theorem QuadraticLagrangian.jacobiFlagSubmodule_mono (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) {i j : ℕ} (hij : i ≤ j) (t : ℝ) :
    L.jacobiFlagSubmodule h i t ≤ L.jacobiFlagSubmodule h j t :=
  Submodule.map_mono (canonicalFlagSubmodule_mono (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) hij t)

/-- Explicit spanning description of `L.jacobiFlagSubmodule h i t` by derivative columns
`q ↦ iteratedDerivWithin m (h q) (Set.Icc L.a L.b) t c` for `m ≤ i`. -/
theorem QuadraticLagrangian.jacobiFlagSubmodule_eq_span (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q)) (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.jacobiFlagSubmodule h i t = Submodule.span ℝ (Set.range fun p : Fin (i + 1) × Fin n ↦
      fun q ↦ iteratedDerivWithin p.1.1 (h q) (Set.Icc L.a L.b) t p.2) := by
  rw [L.jacobiFlagSubmodule_def, canonicalFlagSubmodule_def, colSpanSubmodule_eq_span,
    Submodule.map_span, ← Set.range_comp]
  congr 1; ext v; simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun p ↦ ?_
  have hcol : (jacobiCoordCLE k n) ((jetProlongMatrix (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b)
      (i + 1) t).col p) = fun q ↦ iteratedDerivWithin p.1.1 (h q) (Set.Icc L.a L.b) t p.2 := by
    ext q
    rw [jacobiCoordCLE_apply, Matrix.col_apply, jetProlongMatrix_apply,
      iteratedDerivWithin_jacobiBaseFrameFin_col L h hsol p.1.1 ht _ p.2, Equiv.symm_apply_apply]
  rw [show ((jacobiCoordCLE k n).toLinearMap : _ → _) = jacobiCoordCLE k n from rfl, hcol]

/-- Dimension `(i + 1) * n` of stage `i < 2 * k` of `L.jacobiFlagSubmodule h i t`. -/
theorem QuadraticLagrangian.jacobiFlagSubmodule_finrank (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {i : ℕ} (hi : i < 2 * k) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    Module.finrank ℝ (L.jacobiFlagSubmodule h i t) = (i + 1) * n := by
  rw [L.jacobiFlagSubmodule_def, LinearEquiv.finrank_map_eq,
    canonicalFlagSubmodule_finrank (L.isFanningDivisible_jacobiBaseFrame h hsol hlin ht) hi]

/-- Stabilization `L.jacobiFlagSubmodule h (2 * k - 1) t = ⊤` for `t ∈ [L.a, L.b]`. -/
theorem QuadraticLagrangian.jacobiFlagSubmodule_eq_top (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.jacobiFlagSubmodule h (2 * k - 1) t = ⊤ := by
  have hk2 : 0 < 2 * k := by have := L.hk; omega
  have htop := canonicalFlagSubmodule_eq_top hk2 (by ring : 2 * k * n = 2 * k * n)
    (L.isFanningDivisible_jacobiBaseFrame h hsol hlin ht)
  rw [L.jacobiFlagSubmodule_def, htop, Submodule.map_top, LinearEquiv.range]

private lemma mem_Icc_ite (L : QuadraticLagrangian k n) (t : ℝ) :
    (if t ∈ Set.Icc L.a L.b then t else L.a) ∈ Set.Icc L.a L.b := by
  split_ifs with ht <;> [exact ht; exact Set.left_mem_Icc.mpr L.hab.le]

/-- The base Grassmannian curve `p : [L.a, L.b] → Gr(n, 2kn)` spanned by the columns of
`L.jacobiBaseFrame h t`. -/
noncomputable def QuadraticLagrangian.jacobiCurveBase (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)) (t : ℝ) :
    Grassmannian ℝ n (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :=
  ⟨L.jacobiFlagSubmodule h 0 (if t ∈ Set.Icc L.a L.b then t else L.a), inferInstance, by
    rw [L.jacobiFlagSubmodule_finrank h hsol hlin (i := 0) (by have := L.hk; omega)
      (mem_Icc_ite L t), zero_add, one_mul]⟩

/-- Definitional unfolding of `QuadraticLagrangian.jacobiCurveBase`. -/
theorem QuadraticLagrangian.jacobiCurveBase_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)) (t : ℝ) :
    (L.jacobiCurveBase h hsol hlin t).submodule =
      L.jacobiFlagSubmodule h 0 (if t ∈ Set.Icc L.a L.b then t else L.a) := by rfl

/-- Underlying submodule of `L.jacobiCurveBase h hsol hlin t` for `t ∈ [L.a, L.b]`. -/
@[simp]
theorem QuadraticLagrangian.jacobiCurveBase_submodule_of_mem (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (L.jacobiCurveBase h hsol hlin t).submodule = L.jacobiFlagSubmodule h 0 t := by
  rw [L.jacobiCurveBase_def, ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt]

/-- The **Jacobi curve** `ℓ : [L.a, L.b] → Gr(kn, 2kn)` (Definition 4.8, Eq. (4.6)), given by
the `(k - 1)`-jet prolongation `span{𝒜(t), 𝒜'(t), ..., 𝒜^{(k-1)}(t)}`. -/
noncomputable def QuadraticLagrangian.jacobiCurve (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)) (t : ℝ) :
    Grassmannian ℝ (k * n) (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :=
  ⟨L.jacobiFlagSubmodule h (k - 1) (if t ∈ Set.Icc L.a L.b then t else L.a), inferInstance, by
    have hk := L.hk
    rw [L.jacobiFlagSubmodule_finrank h hsol hlin (by omega) (mem_Icc_ite L t),
      Nat.sub_add_cancel hk]⟩

/-- Definitional unfolding of `QuadraticLagrangian.jacobiCurve`. -/
theorem QuadraticLagrangian.jacobiCurve_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)) (t : ℝ) :
    (L.jacobiCurve h hsol hlin t).submodule =
      L.jacobiFlagSubmodule h (k - 1) (if t ∈ Set.Icc L.a L.b then t else L.a) := by rfl

/-- Underlying submodule of `L.jacobiCurve h hsol hlin t` for `t ∈ [L.a, L.b]`. -/
@[simp]
theorem QuadraticLagrangian.jacobiCurve_submodule_of_mem (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (L.jacobiCurve h hsol hlin t).submodule = L.jacobiFlagSubmodule h (k - 1) t := by
  rw [L.jacobiCurve_def, ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt]

/-- Connection between `L.jacobiCurve h hsol hlin t` and `canonicalFlagGrassmann ... (k - 1)`. -/
theorem QuadraticLagrangian.jacobiCurve_submodule_eq_map_canonicalFlagGrassmann
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (L.jacobiCurve h hsol hlin t).submodule =
      (canonicalFlagGrassmann (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) t
        (L.isFanningDivisible_jacobiBaseFrame h hsol hlin ht) (k - 1)
        (by have := L.hk; omega)).submodule.map (jacobiCoordCLE k n).toLinearMap := by
  rw [L.jacobiCurve_submodule_of_mem h hsol hlin ht, L.jacobiFlagSubmodule_def,
    canonicalFlagGrassmann_submodule]

/-- The **vertical subspace** `𝒱_{kn}^{2kn} ⊂ ℝ^{2kn}` of vectors with vanishing first `kn`
coordinates (`Sum.inl` block). -/
def verticalSubspace (k n : ℕ) :
    Submodule ℝ (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) where
  carrier := {v | ∀ p : Fin k × Fin n, v (Sum.inl p) = 0}
  add_mem' ha hb p := by simp [ha p, hb p]
  zero_mem' _ := rfl
  smul_mem' _ _ hv p := by simp [hv p]

/-- Definitional unfolding of `verticalSubspace`. -/
theorem verticalSubspace_def (k n : ℕ) :
    (verticalSubspace k n : Set (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ)) =
      {v | ∀ p : Fin k × Fin n, v (Sum.inl p) = 0} := by rfl

/-- Membership characterization for `verticalSubspace`. -/
@[simp]
theorem mem_verticalSubspace_iff (k n : ℕ) (v : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :
    v ∈ verticalSubspace k n ↔ ∀ p : Fin k × Fin n, v (Sum.inl p) = 0 := by rfl

/-- Dimension `k * n` of `verticalSubspace k n`. -/
theorem finrank_verticalSubspace (k n : ℕ) : Module.finrank ℝ (verticalSubspace k n) = k * n := by
  let e : verticalSubspace k n ≃ₗ[ℝ] (Fin k × Fin n → ℝ) :=
    { toFun := fun v p ↦ v.1 (Sum.inr p), invFun := fun y ↦ ⟨Sum.elim 0 y, fun _ ↦ rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun q ↦ by
        rcases q with p | p <;> [exact (v.2 p).symm; rfl])
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Identity `𝒱_{kn}^{2kn} = ℓ(a)` when the first `kn` Jacobi solutions vanish up to order
`k - 1` at `t = L.a`. -/
theorem QuadraticLagrangian.verticalSubspace_eq_jacobiCurve_left (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    (hvan : ∀ q : Fin k × Fin n, ∀ j < k,
      iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0) :
    verticalSubspace k n = (L.jacobiCurve h hsol hlin L.a).submodule := by
  have ha := Set.left_mem_Icc.mpr L.hab.le
  have hk := L.hk
  have hle : (L.jacobiCurve h hsol hlin L.a).submodule ≤ verticalSubspace k n := by
    rw [L.jacobiCurve_submodule_of_mem h hsol hlin ha,
      L.jacobiFlagSubmodule_eq_span h hsol (k - 1) ha, Submodule.span_le]
    rintro _ ⟨⟨r, c⟩, rfl⟩
    rw [SetLike.mem_coe, mem_verticalSubspace_iff]
    intro q
    simp [hvan q r.1 (by omega)]
  have hfin : Module.finrank ℝ (L.jacobiCurve h hsol hlin L.a).submodule =
      Module.finrank ℝ (verticalSubspace k n) := by
    rw [(L.jacobiCurve h hsol hlin L.a).finrank_submodule, finrank_verticalSubspace]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- Disjointness `ℓ(t*) ∩ 𝒱_{kn}^{2kn} = {0}` on `(L.a, L.b]` rules out conjugate points. -/
theorem QuadraticLagrangian.not_isConjugatePoint_of_jacobiCurve_disjoint
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    (hvan : ∀ q : Fin k × Fin n, ∀ j < k,
      iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0)
    (hdisj : ∀ tStar ∈ Set.Ioc L.a L.b,
      (L.jacobiCurve h hsol hlin tStar).submodule ⊓ verticalSubspace k n = ⊥) :
    ¬ ∃ tStar, L.IsConjugatePoint tStar := by
  rintro ⟨tStar, hconj⟩
  let hVert : Fin (k * n) → ℝ → Fin n → ℝ := fun i ↦ h (Sum.inl (finProdFinEquiv.symm i))
  have hsolV : ∀ i, L.IsJacobiSolOn (hVert i) := fun i ↦ hsol _
  have hvanV : ∀ i, ∀ j < k, iteratedDerivWithin j (hVert i) (Set.Icc L.a L.b) L.a = 0 :=
    fun i j hj ↦ hvan _ j hj
  have hlinV : LinearIndependent ℝ (fun i (τ : Set.Icc L.a L.b) ↦ hVert i τ.1) :=
    hlin.comp (Sum.inl ∘ finProdFinEquiv.symm)
      (Sum.inl_injective.comp finProdFinEquiv.symm.injective)
  have hleft := (L.isConjugateToLeft_iff_isConjugatePoint hVert hsolV hvanV hlinV tStar).2 hconj
  rw [L.isConjugateToLeft_iff, L.subWronskian_eq_zero_iff_not_isUnit_legendreYMatrix] at hleft
  rcases hleft with ⟨htStar, hnot⟩
  have htIcc := Set.Ioc_subset_Icc_self htStar
  let Y := L.legendreYMatrix (hVert ∘ finProdFinEquiv) tStar
  have hnotT : ¬ IsUnit Yᵀ := fun hT ↦ hnot (by
    rwa [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det])
  rw [← Matrix.mulVec_injective_iff_isUnit] at hnotT
  dsimp only [Function.Injective] at hnotT; push Not at hnotT
  obtain ⟨x₁, x₂, hx_eq, hx_ne⟩ := hnotT
  let x := x₁ - x₂
  have hx0 : x ≠ 0 := sub_ne_zero.2 hx_ne
  have hYx : Yᵀ *ᵥ x = 0 := by simp only [x, Matrix.mulVec_sub, hx_eq, sub_self]
  let gen : Fin k × Fin n → ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ :=
    fun p q ↦ iteratedDerivWithin p.1.1 (h q) (Set.Icc L.a L.b) tStar p.2
  let v := ∑ p : Fin k × Fin n, x p • gen p
  have hv_mem_curve : v ∈ (L.jacobiCurve h hsol hlin tStar).submodule := by
    rw [L.jacobiCurve_submodule_of_mem h hsol hlin htIcc,
      L.jacobiFlagSubmodule_eq_span h hsol (k - 1) htIcc]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(⟨p.1.1, by have := L.hk; have := p.1.2; omega⟩, p.2), rfl⟩
  have hv_mem_vert : v ∈ verticalSubspace k n := by
    rw [mem_verticalSubspace_iff]; intro q
    have hq := congrFun hYx q
    simp only [Y, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      QuadraticLagrangian.legendreYMatrix_apply, Function.comp_apply,
      hVert, L.legendreY_apply, Pi.zero_apply] at hq
    simpa [v, gen, Finset.sum_apply, mul_comm] using hq
  have hv0 : v = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hdisj tStar htStar]
    exact ⟨hv_mem_curve, hv_mem_vert⟩
  have hgen_li : LinearIndependent ℝ gen := by
    have hfan := L.isFanningDivisible_jacobiBaseFrame h hsol hlin htIcc
    have hli_k := canonicalFlagSubmodule_linearIndependent hfan (i := k - 1)
      (by have := L.hk; omega)
    let e : Fin k × Fin n ≃ Fin ((k - 1) + 1) × Fin n :=
      Equiv.prodCongr (finCongr (Nat.sub_add_cancel L.hk).symm) (Equiv.refl _)
    have hgen_eq : gen = fun p ↦ jacobiCoordCLE k n ((jetProlongMatrix (L.jacobiBaseFrameFin h)
        (Set.Icc L.a L.b) ((k - 1) + 1) tStar).col (e p)) := by
      ext p q
      rw [jacobiCoordCLE_apply, Matrix.col_apply, jetProlongMatrix_apply,
        iteratedDerivWithin_jacobiBaseFrameFin_col L h hsol _ htIcc _ _, Equiv.symm_apply_apply]
      rfl
    rw [hgen_eq]
    exact (LinearMap.linearIndependent_iff (jacobiCoordCLE k n).toLinearMap
      (jacobiCoordCLE k n).toLinearEquiv.ker).2 (hli_k.comp e e.injective)
  exact hx0 (funext (Fintype.linearIndependent_iff.1 hgen_li x hv0))

/-- **Theorem (L859–861)**: if `ℓ(t*) ∩ 𝒱_{kn}^{2kn} = {0}` for all `t* ∈ (a, b]`, then
`L.quadFunctional` is positive definite on `C^k` curves with vanishing `(k - 1)`-jet at `a`
and `b`. -/
theorem QuadraticLagrangian.positivity_of_jacobiCurve_disjoint (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    (hvan : ∀ q : Fin k × Fin n, ∀ j < k,
      iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0)
    (hdisj : ∀ tStar ∈ Set.Ioc L.a L.b,
      (L.jacobiCurve h hsol hlin tStar).submodule ⊓ verticalSubspace k n = ⊥)
    {g : ℝ → Fin n → ℝ} (hg : ContDiffOn ℝ k g (Set.Icc L.a L.b))
    (hvan_g : IsVanishingJetOn k L.a L.b g) :
    0 ≤ L.quadFunctional g ∧ (L.quadFunctional g = 0 → ∀ t ∈ Set.Icc L.a L.b, g t = 0) :=
  L.positivity_any_dimension
    (L.not_isConjugatePoint_of_jacobiCurve_disjoint h hsol hlin hvan hdisj) hg hvan_g

private noncomputable def jacobiCurveFin (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)) (t : ℝ) :
    Grassmannian ℝ (k * n) (Fin (2 * k * n) → ℝ) :=
  ⟨canonicalFlagSubmodule (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) (k - 1)
      (if t ∈ Set.Icc L.a L.b then t else L.a), inferInstance, by
    have hk := L.hk
    rw [canonicalFlagSubmodule_finrank (L.isFanningDivisible_jacobiBaseFrame h hsol hlin
      (mem_Icc_ite L t)) (by omega), Nat.sub_add_cancel hk]⟩

private lemma jacobiCurve_eq_mapEquiv_jacobiCurveFin (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)) :
    L.jacobiCurve h hsol hlin =
      fun s ↦ (jacobiCurveFin L h hsol hlin s).mapEquiv (jacobiCoordCLE k n).toLinearEquiv := by
  ext s v
  rw [Grassmannian.mapEquiv_submodule, L.jacobiCurve_def, L.jacobiFlagSubmodule_def]
  rfl

private noncomputable def jacobiFrameFin (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (s : ℝ) :
    Matrix (Fin (2 * k * n)) (Fin (k * n)) ℝ :=
  (jetProlongMatrix (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) k s).reindex
    (Equiv.refl _) finProdFinEquiv

private noncomputable def jacobiFrameFinDeriv (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix (Fin (2 * k * n)) (Fin (k * n)) ℝ :=
  Matrix.of fun r col ↦
    let p := finProdFinEquiv.symm col
    iteratedDerivWithin (p.1.1 + 1) (fun τ ↦ (L.jacobiBaseFrameFin h τ).col p.2)
      (Set.Icc L.a L.b) t r

private lemma jacobiCurveFin_frame_props (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (∀ s ∈ Set.Icc L.a L.b,
      (jacobiCurveFin L h hsol hlin s).submodule = colSpanSubmodule (jacobiFrameFin L h s)) ∧
    (∀ s ∈ Set.Icc L.a L.b, LinearIndependent ℝ (jacobiFrameFin L h s).col) ∧
    HasDerivWithinAt (jacobiFrameFin L h) (jacobiFrameFinDeriv L h t) (Set.Icc L.a L.b) t := by
  have hℓ : ∀ s ∈ Set.Icc L.a L.b,
      (jacobiCurveFin L h hsol hlin s).submodule = colSpanSubmodule (jacobiFrameFin L h s) :=
    fun s hs ↦ by
    have hsub : (jacobiCurveFin L h hsol hlin s).submodule =
        canonicalFlagSubmodule (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) (k - 1)
          (if s ∈ Set.Icc L.a L.b then s else L.a) := rfl
    let e : Fin ((k - 1) + 1) × Fin n ≃ Fin k × Fin n :=
      Equiv.prodCongr (finCongr (Nat.sub_add_cancel L.hk)) (Equiv.refl _)
    rw [hsub, ite_eq_left_iff.mpr fun hns ↦ absurd hs hns,
      canonicalFlagSubmodule_def, jacobiFrameFin, colSpanSubmodule_reindex_right,
      ← colSpanSubmodule_reindex_right _ e]
    congr 1; ext row ⟨r, c⟩; simp [jetProlongMatrix_apply, e]
  have hli : ∀ s ∈ Set.Icc L.a L.b, LinearIndependent ℝ (jacobiFrameFin L h s).col :=
    fun s hs ↦ by
    have hli_k := canonicalFlagSubmodule_linearIndependent
      (L.isFanningDivisible_jacobiBaseFrame h hsol hlin hs) (i := k - 1) (by have := L.hk; omega)
    let e : Fin (k * n) ≃ Fin ((k - 1) + 1) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr (finCongr (Nat.sub_add_cancel L.hk).symm)
        (Equiv.refl _))
    have hcol : (jacobiFrameFin L h s).col =
        (jetProlongMatrix (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) ((k - 1) + 1) s).col ∘ e := by
      ext col row; simp [jacobiFrameFin, Matrix.reindex_apply, Matrix.submatrix_apply, e]
    rw [hcol]; exact hli_k.comp e e.injective
  have h𝒜 : HasDerivWithinAt (jacobiFrameFin L h) (jacobiFrameFinDeriv L h t)
      (Set.Icc L.a L.b) t := by
    rw [hasDerivWithinAt_matrix_iff]; intro r col
    let p := finProdFinEquiv.symm col
    have hsm : ContDiffOn ℝ ((p.1.1 + 1 : ℕ) : ℕ∞ω)
        (fun τ ↦ (L.jacobiBaseFrameFin h τ).col p.2) (Set.Icc L.a L.b) :=
      contDiffOn_pi.2 fun row ↦ contDiffOn_pi.1
        (((hsol ((jacobiCoordEquiv k n).symm row)).contDiffOn_infty L).of_le
          (WithTop.coe_le_coe.2 le_top)) p.2
    have hfun : (fun τ ↦ jacobiFrameFin L h τ r col) = fun τ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k * n) ↦ ℝ) r)
          (iteratedDerivWithin p.1.1 (fun σ ↦ (L.jacobiBaseFrameFin h σ).col p.2)
            (Set.Icc L.a L.b) τ) := by
      ext τ; simp [jacobiFrameFin, Matrix.reindex_apply, jetProlongMatrix_apply, p]
    rw [hfun]
    exact ContinuousLinearMap.hasFDerivAt _ |>.comp_hasDerivWithinAt t
      (hasDerivWithinAt_iteratedDerivWithin L.hab hsm ht)
  exact ⟨hℓ, hli, h𝒜⟩

/-- Differentiability of `L.jacobiCurve h hsol hlin` at every `t ∈ [L.a, L.b]`. -/
theorem QuadraticLagrangian.isDifferentiableGrassmannCurve_jacobiCurve
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    IsDifferentiableGrassmannCurve (L.jacobiCurve h hsol hlin) (Set.Icc L.a L.b) t := by
  rw [jacobiCurve_eq_mapEquiv_jacobiCurveFin L h hsol hlin,
    (grassmannCurveRank_mapEquiv (jacobiCoordCLE k n) (jacobiCurveFin L h hsol hlin)
      ht (uniqueDiffOn_Icc L.hab t ht)).2]
  obtain ⟨hℓ, hli, h𝒜⟩ := jacobiCurveFin_frame_props L h hsol hlin ht
  exact isDifferentiableGrassmannCurve_of_frame ht hℓ hli h𝒜.differentiableWithinAt

/-- **Theorem 4.10 (Rank of the Jacobi Curve, L868–881)**: for every `t ∈ [L.a, L.b]`,
`grassmannCurveRank (L.jacobiCurve h hsol hlin) (Set.Icc L.a L.b) t = n`, and for `1 < k` and
`0 < n` the Jacobi curve is never fanning in the half-Grassmannian `Gr(kn, 2kn)`. -/
theorem QuadraticLagrangian.grassmannCurveRank_jacobiCurve_eq (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    grassmannCurveRank (L.jacobiCurve h hsol hlin) (Set.Icc L.a L.b) t = n ∧
      (1 < k → 0 < n → ¬ IsFanningHalf (L.jacobiCurve h hsol hlin) (Set.Icc L.a L.b) t) := by
  have hU := uniqueDiffOn_Icc L.hab t ht
  have hmp := grassmannCurveRank_mapEquiv (jacobiCoordCLE k n) (jacobiCurveFin L h hsol hlin) ht hU
  rw [jacobiCurve_eq_mapEquiv_jacobiCurveFin L h hsol hlin, isFanningHalf_iff, hmp.1, hmp.2,
    ← isFanningHalf_iff]
  obtain ⟨hℓ, hli, h𝒜⟩ := jacobiCurveFin_frame_props L h hsol hlin ht
  have hspan : colSpanSubmodule (Matrix.fromCols (jacobiFrameFin L h t)
      (jacobiFrameFinDeriv L h t)) =
      canonicalFlagSubmodule (L.jacobiBaseFrameFin h) (Set.Icc L.a L.b) k t := by
    rw [colSpanSubmodule_fromCols, canonicalFlagSubmodule_def]
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [jacobiFrameFin, colSpanSubmodule_reindex_right, colSpanSubmodule_eq_span,
        colSpanSubmodule_eq_span, Submodule.span_le]
      rintro _ ⟨⟨r, c⟩, rfl⟩
      exact Submodule.subset_span ⟨(Fin.castLE (Nat.le_succ k) r, c), by simp⟩
    · rw [colSpanSubmodule_eq_span, colSpanSubmodule_eq_span, Submodule.span_le]
      rintro _ ⟨col, rfl⟩
      let p := finProdFinEquiv.symm col
      refine Submodule.subset_span ⟨(⟨p.1.1 + 1, by have := p.1.2; omega⟩, p.2), ?_⟩
      ext r; simp [jetProlongMatrix_apply, jacobiFrameFinDeriv, p]
    · rw [colSpanSubmodule_eq_span, Submodule.span_le]
      rintro _ ⟨⟨m, c⟩, rfl⟩
      by_cases hmk : m.1 < k
      · refine Submodule.mem_sup_left ?_
        rw [jacobiFrameFin, colSpanSubmodule_reindex_right, colSpanSubmodule_eq_span]
        exact Submodule.subset_span ⟨(⟨m.1, hmk⟩, c), by simp⟩
      · have hm_eq : m.1 = (k - 1) + 1 := by have := L.hk; have := m.2; omega
        refine Submodule.mem_sup_right ?_
        rw [colSpanSubmodule_eq_span]
        refine Submodule.subset_span ⟨finProdFinEquiv (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c),
          ?_⟩
        ext r
        simp only [jetProlongMatrix_apply, jacobiFrameFinDeriv, Matrix.col_apply, Matrix.of_apply,
          Equiv.symm_apply_apply, hm_eq]
  have hrank : (Matrix.fromCols (jacobiFrameFin L h t) (jacobiFrameFinDeriv L h t)).rank =
      (k + 1) * n := by
    rw [rank_eq_finrank_colSpanSubmodule, hspan,
      canonicalFlagSubmodule_finrank (L.isFanningDivisible_jacobiBaseFrame h hsol hlin ht)
        (by have := L.hk; omega)]
  have hrk : grassmannCurveRank (jacobiCurveFin L h hsol hlin) (Set.Icc L.a L.b) t = n := by
    rw [rank_frameGrassmann_eq_sub ht hU hℓ hli h𝒜, hrank, Nat.add_mul, one_mul,
      Nat.add_sub_cancel_left]
  refine ⟨hrk, fun hk1 hn0 hfan ↦ ?_⟩
  rw [isFanningHalf_iff, hrk] at hfan
  exact (by nlinarith : n < k * n).ne hfan.2

end JacobiCurves

section CanonicalSymplecticFormAndFlag

variable {k n : ℕ}

/-- Linear equivalence identifying `((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ` with
`EuclideanSpace ℝ (Fin k × Fin n) × EuclideanSpace ℝ (Fin k × Fin n)`. -/
noncomputable def canonSympEquiv (k n : ℕ) :
    (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k × Fin n) × EuclideanSpace ℝ (Fin k × Fin n) where
  toFun u := (WithLp.toLp 2 (u ∘ Sum.inl), WithLp.toLp 2 (u ∘ Sum.inr))
  invFun p := Sum.elim p.1.ofLp p.2.ofLp
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv u := by ext (i | i) <;> rfl
  right_inv p := by ext <;> rfl

/-- Definitional unfolding of `canonSympEquiv`. -/
theorem canonSympEquiv_def (k n : ℕ) (u : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :
    canonSympEquiv k n u = (WithLp.toLp 2 (u ∘ Sum.inl), WithLp.toLp 2 (u ∘ Sum.inr)) := by rfl

/-- Coordinate evaluation of `canonSympEquiv`. -/
@[simp]
theorem canonSympEquiv_apply (k n : ℕ) (u : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :
    canonSympEquiv k n u = (WithLp.toLp 2 (u ∘ Sum.inl), WithLp.toLp 2 (u ∘ Sum.inr)) := by rfl

/-- Coordinate evaluation of `(canonSympEquiv k n).symm`. -/
@[simp]
theorem canonSympEquiv_symm_apply (k n : ℕ)
    (p : EuclideanSpace ℝ (Fin k × Fin n) × EuclideanSpace ℝ (Fin k × Fin n)) :
    (canonSympEquiv k n).symm p = Sum.elim p.1.ofLp p.2.ofLp := by rfl

/-- The canonical symplectic form `ω_can` on `((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ`, defined
by pulling back `TauCeti.stdSymplecticForm` along `canonSympEquiv k n`. -/
noncomputable def canonSymplecticForm (k n : ℕ) :
    TauCeti.SymplecticForm (((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) where
  toBilinForm := (TauCeti.stdSymplecticForm
    (V := EuclideanSpace ℝ (Fin k × Fin n))).toBilinForm.comp
      (canonSympEquiv k n).toLinearMap (canonSympEquiv k n).toLinearMap
  isAlt u := TauCeti.stdSymplecticForm.isAlt (canonSympEquiv k n u)
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (fun u ↦
      TauCeti.stdSymplecticForm.isAlt (canonSympEquiv k n u))).nondegenerate_iff_separatingLeft.2
      fun u hu ↦ ?_
    apply (canonSympEquiv k n).injective
    apply TauCeti.stdSymplecticForm.separatingLeft
    intro y
    have hy := hu ((canonSympEquiv k n).symm y)
    simpa using hy

/-- Definitional unfolding of `canonSymplecticForm`. -/
theorem canonSymplecticForm_def (k n : ℕ) :
    (canonSymplecticForm k n).toBilinForm =
      (TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin k × Fin n))).toBilinForm.comp
        (canonSympEquiv k n).toLinearMap (canonSympEquiv k n).toLinearMap := by rfl

/-- Explicit coordinate pairing `ω_can(u, w) = u₁ ⬝ᵥ w₂ - u₂ ⬝ᵥ w₁`. -/
@[simp]
theorem canonSymplecticForm_apply (k n : ℕ)
    (u w : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :
    canonSymplecticForm k n u w =
      (u ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) - (u ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inl) := by
  change TauCeti.stdSymplecticForm (canonSympEquiv k n u) (canonSympEquiv k n w) = _
  rw [TauCeti.stdSymplecticForm_apply]
  simp only [canonSympEquiv_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [dotProduct_comm (w ∘ Sum.inr), dotProduct_comm (w ∘ Sum.inl)]

/-- Matrix representation `ω_can(u, w) = u ⬝ᵥ ((-Matrix.J (Fin k × Fin n) ℝ) *ᵥ w)` (matching
the paper's `J = [[0, I], [-I, 0]]`). -/
theorem canonSymplecticForm_eq_dotProduct_neg_J (k n : ℕ)
    (u w : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → ℝ) :
    canonSymplecticForm k n u w = u ⬝ᵥ ((-Matrix.J (Fin k × Fin n) ℝ) *ᵥ w) := by
  rw [canonSymplecticForm_apply, Matrix.neg_mulVec, dotProduct_neg, Matrix.J]
  have hJw : (Matrix.fromBlocks (0 : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ) (-1) 1 0) *ᵥ w =
      Sum.elim (-(w ∘ Sum.inr)) (w ∘ Sum.inl) := by
    ext (p | p) <;> simp [Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hJw]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Symplectic group membership propagation: if `L.legendreFrameMatrix h L.a ∈ Sp(2kn, ℝ)` then
`L.legendreFrameMatrix h t` and its transpose belong to `Sp(2kn, ℝ)` for all `t ∈ [L.a, L.b]`. -/
theorem QuadraticLagrangian.legendreFrameMatrix_mem_symplecticGroup_of_at_left
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreFrameMatrix h t ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ ∧
      (L.legendreFrameMatrix h t)ᵀ ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ := by
  have ha := Set.left_mem_Icc.mpr L.hab.le
  have hmem : L.legendreFrameMatrix h t ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ := by
    rw [L.legendreFrameMatrix_eq_hamPropagator_mul h hsol ha ht]
    exact (Matrix.symplecticGroup (Fin k × Fin n) ℝ).mul_mem
      (L.hamPropagator_mem_symplecticGroup t L.a) hSp
  exact ⟨hmem, SymplecticGroup.transpose_mem hmem⟩

private lemma canonSymplecticForm_transpose_col (k n : ℕ)
    {Φ : Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ}
    (hΦ : Φ ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ)
    (j₁ j₂ : (Fin k × Fin n) ⊕ (Fin k × Fin n)) :
    canonSymplecticForm k n (Φᵀ.col j₁) (Φᵀ.col j₂) = (-Matrix.J (Fin k × Fin n) ℝ) j₁ j₂ := by
  rw [canonSymplecticForm_eq_dotProduct_neg_J]
  have hSp : Φ * (-Matrix.J (Fin k × Fin n) ℝ) * Φᵀ = -Matrix.J (Fin k × Fin n) ℝ := by
    rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff.1 hΦ]
  have h_ent := congrFun (congrFun hSp j₁) j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc] at h_ent
  rw [Finset.sum_comm] at h_ent
  simp_rw [← Finset.mul_sum] at h_ent
  simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.transpose_apply] using h_ent

private lemma legendreFrameMatrix_apply_eq (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b)
    (i q : (Fin k × Fin n) ⊕ (Fin k × Fin n)) :
    L.legendreFrameMatrix h t i q =
      Sum.elim (L.legendreY (h q) t) (L.legendreZ (h q) t) i := by
  rw [L.legendreFrameMatrix_eq_legendreMatrix_mul h hh ht, Matrix.mul_apply]
  have hmul : (∑ j, L.legendreMatrix t i j * L.jetFrameMatrix h t j q) =
      (L.legendreMatrix t *ᵥ L.hJet (h q) t) i := by
    simp only [Matrix.mulVec, dotProduct, QuadraticLagrangian.jetFrameMatrix_def, Matrix.of_apply]
  rw [hmul, ← L.legendreTransform_eq_legendreMatrix_mulVec (hh q) ht]

private lemma transpose_legendreFrameMatrix_col_inl (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) (p : Fin k) (c : Fin n) :
    (L.legendreFrameMatrix h t)ᵀ.col (Sum.inl (p, c)) =
      fun q ↦ iteratedDerivWithin p.1 (h q) (Set.Icc L.a L.b) t c := by
  ext q
  rw [Matrix.col_apply, Matrix.transpose_apply, legendreFrameMatrix_apply_eq L h hh ht]
  simp [L.legendreY_apply]

private lemma transpose_legendreFrameMatrix_col_inr (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) (p : Fin k) (d₀ : Fin n) :
    (L.legendreFrameMatrix h t)ᵀ.col (Sum.inr (p, d₀)) =
      ∑ m : Fin (2 * k), ∑ e' : Fin n, L.legendreZCoeff p m t d₀ e' •
        fun q ↦ iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b) t e' := by
  ext q
  rw [Matrix.col_apply, Matrix.transpose_apply, legendreFrameMatrix_apply_eq L h hh ht]
  simp only [Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hz := congrFun (L.legendreZ_eq_sum_legendreZCoeff (hh q) p ht) d₀
  simpa only [Finset.sum_apply, Matrix.mulVec, dotProduct] using hz

/-- **Equation (4.9)**: for `0 ≤ i, j < k`, all lower jet columns pair
trivially under `canonSymplecticForm k n`. -/
theorem QuadraticLagrangian.symplectic_jet_pairing_eq_zero_lower (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) {i j : ℕ} (hi : i < k) (hj : j < k) (c d : Fin n) :
    canonSymplecticForm k n
      (fun q ↦ iteratedDerivWithin i (h q) (Set.Icc L.a L.b) t c)
      (fun q ↦ iteratedDerivWithin j (h q) (Set.Icc L.a L.b) t d) = 0 := by
  have hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hΦ := (L.legendreFrameMatrix_mem_symplecticGroup_of_at_left h hsol hSp ht).1
  rw [← transpose_legendreFrameMatrix_col_inl L h hh ht ⟨i, hi⟩ c,
    ← transpose_legendreFrameMatrix_col_inl L h hh ht ⟨j, hj⟩ d,
    canonSymplecticForm_transpose_col k n hΦ]
  simp [Matrix.J]

/-- **Equation (4.10)**: for `k ≤ i ≤ 2k - 2` and `0 ≤ j ≤ 2k - i - 2`,
the higher jet column pairs trivially with lower jet columns under `canonSymplecticForm k n`. -/
theorem QuadraticLagrangian.symplectic_jet_pairing_eq_zero_upper (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) {i j : ℕ} (hik : k ≤ i) (hi2 : i ≤ 2 * k - 2)
    (hj : j ≤ 2 * k - i - 2) (c d : Fin n) :
    canonSymplecticForm k n
      (fun q ↦ iteratedDerivWithin i (h q) (Set.Icc L.a L.b) t d)
      (fun q ↦ iteratedDerivWithin j (h q) (Set.Icc L.a L.b) t c) = 0 := by
  have hk := L.hk
  have hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hΦ := (L.legendreFrameMatrix_mem_symplecticGroup_of_at_left h hsol hSp ht).1
  let Ω := canonSymplecticForm k n
  have hmain : ∀ s : ℕ, s ≤ k - 2 → ∀ j' < k - 1 - s, ∀ d' c' : Fin n,
      Ω (fun q ↦ iteratedDerivWithin (k + s) (h q) (Set.Icc L.a L.b) t d')
        (fun q ↦ iteratedDerivWithin j' (h q) (Set.Icc L.a L.b) t c') = 0 := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
        intro hs j' hj' d' c'
        have hk2 : 2 ≤ k := by omega
        let q₀ : Fin k := ⟨k - 1 - s, by omega⟩
        have hj'_k : j' < k := by dsimp [q₀] at *; omega
        let w : Fin n → ℝ := fun r' ↦
          Ω (fun q ↦ iteratedDerivWithin (k + s) (h q) (Set.Icc L.a L.b) t r')
            (fun q ↦ iteratedDerivWithin j' (h q) (Set.Icc L.a L.b) t c')
        have hdiag_w :
            ((-1 : ℝ) ^ (k - 1 - q₀.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) *ᵥ w = 0 := by
          ext d₀
          have hpair := canonSymplecticForm_transpose_col k n hΦ
            (Sum.inr (q₀, d₀)) (Sum.inl (⟨j', hj'_k⟩, c'))
          have hJ0 : (-Matrix.J (Fin k × Fin n) ℝ) (Sum.inr (q₀, d₀))
              (Sum.inl (⟨j', hj'_k⟩, c')) = 0 := by
            have hne : q₀ ≠ ⟨j', hj'_k⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [q₀] at this; omega
            simp [Matrix.J, hne]
          rw [hJ0, transpose_legendreFrameMatrix_col_inr L h hh ht q₀ d₀,
            transpose_legendreFrameMatrix_col_inl L h hh ht ⟨j', hj'_k⟩ c'] at hpair
          have hmap : Ω
              (∑ m : Fin (2 * k), ∑ e' : Fin n, L.legendreZCoeff q₀ m t d₀ e' •
                fun q ↦ iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b) t e')
              (fun q ↦ iteratedDerivWithin j' (h q) (Set.Icc L.a L.b) t c') =
              ∑ m : Fin (2 * k), ∑ e' : Fin n, L.legendreZCoeff q₀ m t d₀ e' *
                Ω (fun q ↦ iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b) t e')
                  (fun q ↦ iteratedDerivWithin j' (h q) (Set.Icc L.a L.b) t c') := by
            change Ω.toBilinForm _ _ = _
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [hmap] at hpair
          let m₀ : Fin (2 * k) := ⟨k + s, by omega⟩
          have hsum_single : (∑ m : Fin (2 * k), ∑ e' : Fin n, L.legendreZCoeff q₀ m t d₀ e' *
                Ω (fun q ↦ iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b) t e')
                  (fun q ↦ iteratedDerivWithin j' (h q) (Set.Icc L.a L.b) t c')) =
              ∑ e' : Fin n, L.legendreZCoeff q₀ m₀ t d₀ e' * w e' := by
            refine Finset.sum_eq_single m₀ (fun m _ hm ↦ Finset.sum_eq_zero fun e' _ ↦ ?_)
              (by simp)
            have hmne : m.1 ≠ k + s := fun e ↦ hm (Fin.ext (by dsimp [m₀]; exact e))
            by_cases hmk : m.1 < k
            · rw [L.symplectic_jet_pairing_eq_zero_lower h hsol hSp ht hmk hj'_k e' c', mul_zero]
            · by_cases hms : m.1 < k + s
              · have hr : m.1 - k < s := by omega
                have hadd' : k + (m.1 - k) = m.1 := by omega
                have h0 := ih (m.1 - k) hr (by omega) j' (by omega) e' c'
                rw [hadd'] at h0; rw [h0, mul_zero]
              · have hgt : 2 * k - 1 - q₀.1 < m.1 := by dsimp [q₀]; omega
                rw [L.legendreZCoeff_eq_zero_of_gt q₀ hgt ht, Matrix.zero_apply, zero_mul]
          rw [hsum_single] at hpair
          have hm₀_eq : m₀ = ⟨2 * k - 1 - q₀.1, by dsimp [q₀]; omega⟩ := by
            ext; dsimp [m₀, q₀]; omega
          rw [hm₀_eq, L.legendreZCoeff_antiDiag q₀ ht] at hpair
          simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using hpair
        have hu : IsUnit ((-1 : ℝ) ^ (k - 1 - q₀.1) • L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) :=
          isUnit_smul_of_ne_zero (pow_ne_zero _ (by norm_num)) (L.top_isUnit ht)
        exact congrFun (Matrix.mulVec_injective_of_isUnit hu
          (hdiag_w.trans (Matrix.mulVec_zero _).symm)) d'
  have hadd : k + (i - k) = i := Nat.add_sub_cancel' hik
  have h0 := hmain (i - k) (by omega) j (by omega) d c
  rwa [hadd] at h0

private lemma linearIndependent_of_legendreFrameMatrix_mem_symplecticGroup
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ) :
    LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1) := by
  have ha := Set.left_mem_Icc.mpr L.hab.le
  have hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hunit_leg : IsUnit (L.legendreFrameMatrix h L.a) := by
    rw [Matrix.isUnit_iff_isUnit_det, SymplecticGroup.det_eq_one hSp]; exact isUnit_one
  have hunit_jet : IsUnit (L.jetFrameMatrix h L.a) := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit_leg
    rw [L.legendreFrameMatrix_eq_legendreMatrix_mul h hh ha, Matrix.det_mul] at hdet
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hdet)
  have hcol : LinearIndependent ℝ (L.jetFrameMatrix h L.a).col :=
    Matrix.mulVec_injective_iff.1 (Matrix.mulVec_injective_iff_isUnit.2 hunit_jet)
  exact (L.linearIndependent_jetFrameMatrix_col_iff_on h hsol ha).1 hcol

/-- Symplectic complement duality `(S i)^ω = S (2 * k - 2 - i)` along the Jacobi flag
for `i ≤ 2 * k - 2`. -/
theorem QuadraticLagrangian.orthogonal_jacobiFlagSubmodule_eq (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) {i : ℕ} (hi : i ≤ 2 * k - 2) :
    (canonSymplecticForm k n).orthogonal (L.jacobiFlagSubmodule h i t) =
      L.jacobiFlagSubmodule h (2 * k - 2 - i) t := by
  have hk := L.hk
  have hlin := linearIndependent_of_legendreFrameMatrix_mem_symplecticGroup L h hsol hSp
  let Ω := canonSymplecticForm k n
  let S := fun m ↦ L.jacobiFlagSubmodule h m t
  have hsymp_le : ∀ {a b : ℕ}, a ≤ 2 * k - 2 → b ≤ 2 * k - 2 → a + b ≤ 2 * k - 2 →
      S b ≤ Ω.orthogonal (S a) := fun {a b} ha hb hab ↦ by
    dsimp [S]
    rw [L.jacobiFlagSubmodule_eq_span h hsol a ht, L.jacobiFlagSubmodule_eq_span h hsol b ht,
      Submodule.span_le]
    rintro _ ⟨⟨m₂, d⟩, rfl⟩
    rw [SetLike.mem_coe, TauCeti.SymplecticForm.mem_orthogonal_span_iff]
    rintro _ ⟨⟨m₁, c⟩, rfl⟩
    by_cases hm₁ : m₁.1 < k
    · by_cases hm₂ : m₂.1 < k
      · exact L.symplectic_jet_pairing_eq_zero_lower h hsol hSp ht hm₁ hm₂ c d
      · have hle : m₁.1 ≤ 2 * k - m₂.1 - 2 := by have := m₁.2; have := m₂.2; omega
        have hpair := L.symplectic_jet_pairing_eq_zero_upper h hsol hSp ht (Nat.not_lt.1 hm₂)
          (by have := m₂.2; omega) hle c d
        linarith [Ω.neg_eq (fun q ↦ iteratedDerivWithin m₁.1 (h q) (Set.Icc L.a L.b) t c)
          (fun q ↦ iteratedDerivWithin m₂.1 (h q) (Set.Icc L.a L.b) t d)]
    · have hm₂ : m₂.1 < k := by have := m₁.2; have := m₂.2; omega
      exact L.symplectic_jet_pairing_eq_zero_upper h hsol hSp ht (Nat.not_lt.1 hm₁)
        (by have := m₁.2; omega) (by have := m₁.2; have := m₂.2; omega) d c
  have hle : S (2 * k - 2 - i) ≤ Ω.orthogonal (S i) := hsymp_le hi (by omega) (by omega)
  have hfin : Module.finrank ℝ (S (2 * k - 2 - i)) = Module.finrank ℝ (Ω.orthogonal (S i)) := by
    rw [Ω.finrank_orthogonal, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      L.jacobiFlagSubmodule_finrank h hsol hlin (by omega) ht,
      L.jacobiFlagSubmodule_finrank h hsol hlin (by omega) ht]
    rw [show k * n + k * n = 2 * k * n by ring, ← Nat.sub_mul,
      show 2 * k - (i + 1) = 2 * k - 2 - i + 1 by omega]
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

/-- **Theorem 4.11 (Symplectic Flag Theorem, repaired)**: under the symplectic
initial condition `L.legendreFrameMatrix h L.a ∈ Sp(2kn, ℝ)`, for every `t ∈ [L.a, L.b]`:
- `jⁱ p(t)` is isotropic for `i + 1 < k` (in particular `i ≤ k - 2`),
- `j^{k-1} p(t)` is Lagrangian,
- `jⁱ p(t)` is coisotropic for `k ≤ i ≤ 2 * k - 1`. -/
theorem QuadraticLagrangian.sympFrameFlag_of_symplectic (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (∀ i, i + 1 < k → (canonSymplecticForm k n).IsIsotropic (L.jacobiFlagSubmodule h i t)) ∧
      (canonSymplecticForm k n).IsLagrangian (L.jacobiFlagSubmodule h (k - 1) t) ∧
      (∀ i, k ≤ i → i ≤ 2 * k - 1 →
        (canonSymplecticForm k n).IsCoisotropic (L.jacobiFlagSubmodule h i t)) := by
  have hk := L.hk
  have hlin := linearIndependent_of_legendreFrameMatrix_mem_symplecticGroup L h hsol hSp
  have hiso : ∀ i < k, (canonSymplecticForm k n).IsIsotropic (L.jacobiFlagSubmodule h i t) := by
    intro i hi
    rw [L.jacobiFlagSubmodule_eq_span h hsol i ht, TauCeti.SymplecticForm.isIsotropic_span_iff]
    rintro _ ⟨⟨m₁, c⟩, rfl⟩ _ ⟨⟨m₂, d⟩, rfl⟩
    exact L.symplectic_jet_pairing_eq_zero_lower h hsol hSp ht (by omega) (by omega) c d
  have hlag : (canonSymplecticForm k n).IsLagrangian (L.jacobiFlagSubmodule h (k - 1) t) := by
    refine (hiso (k - 1) (by omega)).isLagrangian_of_finrank ?_
    rw [L.jacobiFlagSubmodule_finrank h hsol hlin (by omega) ht, Nat.sub_add_cancel hk,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  refine ⟨fun i hi ↦ hiso i (by omega), hlag, fun i hik hi2 ↦ ?_⟩
  rcases eq_or_lt_of_le hi2 with rfl | hlt
  · rw [L.jacobiFlagSubmodule_eq_top h hsol hlin ht]
    exact TauCeti.SymplecticForm.isCoisotropic_top
  · rw [TauCeti.SymplecticForm.isCoisotropic_iff_le,
      L.orthogonal_jacobiFlagSubmodule_eq h hsol hSp ht (by omega)]
    exact L.jacobiFlagSubmodule_mono h (by omega) t

/-- Version of `sympFrameFlag_of_symplectic` under `(L.legendreFrameMatrix h L.a)ᵀ = -Matrix.J`
(L948), which additionally supplies the vanishing condition at `L.a` and Lagrangianity of
`(L.jacobiCurve h hsol hlin t).submodule`. -/
theorem QuadraticLagrangian.sympFrameFlag_of_transpose_at_left_eq_neg_J
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hJ : (L.legendreFrameMatrix h L.a)ᵀ = -Matrix.J (Fin k × Fin n) ℝ) :
    (L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ) ∧
      (∀ q : Fin k × Fin n, ∀ j < k,
        iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0) ∧
      ∃ hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1),
        ∀ t ∈ Set.Icc L.a L.b,
          (∀ i, i + 1 < k →
            (canonSymplecticForm k n).IsIsotropic (L.jacobiFlagSubmodule h i t)) ∧
          (canonSymplecticForm k n).IsLagrangian (L.jacobiCurve h hsol hlin t).submodule ∧
          (∀ i, k ≤ i → i ≤ 2 * k - 1 →
            (canonSymplecticForm k n).IsCoisotropic (L.jacobiFlagSubmodule h i t)) := by
  have ha := Set.left_mem_Icc.mpr L.hab.le
  have hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hSpT : (L.legendreFrameMatrix h L.a)ᵀ ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ := by
    rw [hJ, SymplecticGroup.mem_iff, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
    exact SymplecticGroup.mem_iff.1 (SymplecticGroup.J_mem _ _)
  have hSp : L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ := by
    rw [← Matrix.transpose_transpose (L.legendreFrameMatrix h L.a)]
    exact SymplecticGroup.transpose_mem hSpT
  have hvan : ∀ q : Fin k × Fin n, ∀ j < k,
      iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0 := by
    intro q j hj
    ext c
    have h_ent := congrFun (congrFun hJ (Sum.inl q)) (Sum.inl (⟨j, hj⟩, c))
    rw [Matrix.transpose_apply, legendreFrameMatrix_apply_eq L h hh ha] at h_ent
    simpa [L.legendreY_apply, Matrix.J] using h_ent
  have hlin := linearIndependent_of_legendreFrameMatrix_mem_symplecticGroup L h hsol hSp
  refine ⟨hSp, hvan, hlin, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := L.sympFrameFlag_of_symplectic h hsol hSp ht
  rw [L.jacobiCurve_submodule_of_mem h hsol hlin ht]
  exact ⟨h1, h2, h3⟩

/-- Existence of a symplectic fundamental system of Jacobi solutions `(h, Φ)` satisfying
`(Φ a)ᵀ = -J` and all items of Theorem 4.11. -/
theorem QuadraticLagrangian.exists_sympFrameFlag (L : QuadraticLagrangian k n) :
    ∃ (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
      (Φ : ℝ → Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n))
        ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ),
      (∀ q, L.IsJacobiSolOn (h q)) ∧
      (∀ t ∈ Set.Icc L.a L.b, Φ t = L.legendreFrameMatrix h t) ∧
      (∀ t, Φ t ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ) ∧
      ((Φ L.a)ᵀ = -Matrix.J (Fin k × Fin n) ℝ) ∧
      (∀ q : Fin k × Fin n, ∀ j < k,
        iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0) ∧
      LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1) ∧
      ∀ t ∈ Set.Icc L.a L.b,
        (∀ i, i + 1 < k →
          (canonSymplecticForm k n).IsIsotropic (L.jacobiFlagSubmodule h i t)) ∧
        (canonSymplecticForm k n).IsLagrangian (L.jacobiFlagSubmodule h (k - 1) t) ∧
        (∀ i, k ≤ i → i ≤ 2 * k - 1 →
          (canonSymplecticForm k n).IsCoisotropic (L.jacobiFlagSubmodule h i t)) := by
  obtain ⟨h, Φ, hsol, hSm, _, hSp, hJ, hLeg, _⟩ := L.exists_symplectic_fundamental_jacobi
  have hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b) :=
    fun q ↦ (hSm q).of_le (WithTop.coe_le_coe.2 le_top)
  have hΦ_eq : ∀ t ∈ Set.Icc L.a L.b, Φ t = L.legendreFrameMatrix h t := fun t ht ↦ by
    ext i q
    exact (congrFun (hLeg t ht q) i).trans (legendreFrameMatrix_apply_eq L h hh ht i q).symm
  have ha := Set.left_mem_Icc.mpr L.hab.le
  have hLJ : (L.legendreFrameMatrix h L.a)ᵀ = -Matrix.J (Fin k × Fin n) ℝ := by
    rw [← hΦ_eq L.a ha]; exact hJ
  obtain ⟨hSpL, hvan, hlin, _⟩ := L.sympFrameFlag_of_transpose_at_left_eq_neg_J h hsol hLJ
  exact ⟨h, Φ, hsol, hΦ_eq, hSp, hJ, hvan, hlin,
    fun t ht ↦ L.sympFrameFlag_of_symplectic h hsol hSpL ht⟩

end CanonicalSymplecticFormAndFlag

section Counterexample

/-- Explicit Lagrangian `L(h) = (1/2) ∫₀¹ (h'')²` with `k = 2, n = 1, a = 0, b = 1` witnessing
that unamended Theorem 4.11 requires the symplectic initial condition of L948. -/
noncomputable def counterexampleLagrangian : QuadraticLagrangian 2 1 where
  a := 0
  b := 1
  hab := zero_lt_one
  hk := by omega
  diagCoeff i _ := if i.1 = 2 then 1 else 0
  offCoeff _ _ := 0
  diagCoeff_smooth _ := contDiffOn_const
  offCoeff_smooth _ := contDiffOn_const
  diagCoeff_isSymm i _ _ := by split_ifs <;> [exact Matrix.isSymm_one; exact Matrix.isSymm_zero]
  top_posDef _ _ := by
    simpa using (Matrix.PosDef.one : Matrix.PosDef (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Left endpoint of `counterexampleLagrangian`. -/
@[simp]
theorem counterexampleLagrangian_a : counterexampleLagrangian.a = 0 := by rfl

/-- Right endpoint of `counterexampleLagrangian`. -/
@[simp]
theorem counterexampleLagrangian_b : counterexampleLagrangian.b = 1 := by rfl

/-- Diagonal coefficients of `counterexampleLagrangian`. -/
@[simp]
theorem counterexampleLagrangian_diagCoeff (i : Fin 3) (t : ℝ) :
    counterexampleLagrangian.diagCoeff i t = if i.1 = 2 then 1 else 0 := by rfl

/-- Off-diagonal coefficients of `counterexampleLagrangian`. -/
@[simp]
theorem counterexampleLagrangian_offCoeff (i : Fin 2) (t : ℝ) :
    counterexampleLagrangian.offCoeff i t = 0 := by rfl

/-- The fundamental solution family `h = ![t²/2, t³/6, 1, t]` indexed by
`(Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)`. -/
noncomputable def counterexampleBasis :
    (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ → Fin 1 → ℝ :=
  fun q t _ ↦ ![fun τ ↦ τ ^ 2 / 2, fun τ ↦ τ ^ 3 / 6, fun _ ↦ 1, fun τ ↦ τ]
    (jacobiCoordEquiv 2 1 q) t

/-- Definitional unfolding of `counterexampleBasis`. -/
theorem counterexampleBasis_def :
    counterexampleBasis = fun q t (_ : Fin 1) ↦
      ![fun τ ↦ τ ^ 2 / 2, fun τ ↦ τ ^ 3 / 6, fun _ ↦ 1, fun τ ↦ τ]
        (jacobiCoordEquiv 2 1 q) t := by rfl

/-- Evaluation of `counterexampleBasis` at `Sum.inl (0, 0)`. -/
@[simp]
theorem counterexampleBasis_inl_zero (t : ℝ) (c : Fin 1) :
    counterexampleBasis (Sum.inl (0, 0)) t c = t ^ 2 / 2 := by
  simp [counterexampleBasis_def, show jacobiCoordEquiv 2 1 (Sum.inl (0, 0)) = 0 by decide]

/-- Evaluation of `counterexampleBasis` at `Sum.inl (1, 0)`. -/
@[simp]
theorem counterexampleBasis_inl_one (t : ℝ) (c : Fin 1) :
    counterexampleBasis (Sum.inl (1, 0)) t c = t ^ 3 / 6 := by
  simp [counterexampleBasis_def, show jacobiCoordEquiv 2 1 (Sum.inl (1, 0)) = 1 by decide]

/-- Evaluation of `counterexampleBasis` at `Sum.inr (0, 0)`. -/
@[simp]
theorem counterexampleBasis_inr_zero (t : ℝ) (c : Fin 1) :
    counterexampleBasis (Sum.inr (0, 0)) t c = 1 := by
  simp [counterexampleBasis_def, show jacobiCoordEquiv 2 1 (Sum.inr (0, 0)) = 2 by decide]

/-- Evaluation of `counterexampleBasis` at `Sum.inr (1, 0)`. -/
@[simp]
theorem counterexampleBasis_inr_one (t : ℝ) (c : Fin 1) :
    counterexampleBasis (Sum.inr (1, 0)) t c = t := by
  simp [counterexampleBasis_def, show jacobiCoordEquiv 2 1 (Sum.inr (1, 0)) = 3 by decide]

private def cexDeg : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℕ
  | Sum.inl (⟨0, _⟩, _) => 2 | Sum.inl (⟨1, _⟩, _) => 3
  | Sum.inr (⟨0, _⟩, _) => 0 | Sum.inr (⟨1, _⟩, _) => 1

private lemma counterexampleBasis_eq_taylor (q : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) :
    counterexampleBasis q = fun t _ ↦ taylorMonomial 0 (cexDeg q) t := by
  ext t c; fin_cases c
  rcases q with ⟨p, r⟩ | ⟨p, r⟩ <;> fin_cases p <;> fin_cases r <;>
    simp [cexDeg, taylorMonomial_apply]; norm_num

private lemma iteratedDerivWithin_counterexampleBasis (m : ℕ)
    (q : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) t = fun _ ↦
      if m ≤ cexDeg q then taylorMonomial 0 (cexDeg q - m) t else 0 := by
  let clm : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hcomp : counterexampleBasis q = fun τ ↦ clm (taylorMonomial 0 (cexDeg q) τ) :=
    counterexampleBasis_eq_taylor q
  rw [hcomp, iteratedDerivWithin_clm_comp clm zero_lt_one m
      ((contDiff_taylorMonomial 0 (cexDeg q)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn ht,
    iteratedDerivWithin_taylorMonomial zero_lt_one m (cexDeg q) ht]
  ext c; simp [clm]

/-- All four curves in `counterexampleBasis` are Jacobi solutions of `counterexampleLagrangian`. -/
theorem counterexampleBasis_isJacobiSolOn (q : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) :
    counterexampleLagrangian.IsJacobiSolOn (counterexampleBasis q) := by
  rw [counterexampleLagrangian.isJacobiSolOn_iff]
  have hsm : ContDiffOn ℝ ∞ (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) := by
    rw [counterexampleBasis_eq_taylor q]
    exact contDiffOn_pi.2 fun _ ↦ (contDiff_taylorMonomial 0 _).contDiffOn
  refine ⟨hsm.of_le (WithTop.coe_le_coe.2 le_top), fun t ht ↦ ?_⟩
  simp only [counterexampleLagrangian_a, counterexampleLagrangian_b] at ht ⊢
  rw [QuadraticLagrangian.jacobiOp_def]
  have hp0 : counterexampleLagrangian.partialQ (counterexampleBasis q) 0 = 0 := by
    ext τ c; simp [QuadraticLagrangian.partialQ_def]
  have hp1 : counterexampleLagrangian.partialQ (counterexampleBasis q) 1 = 0 := by
    ext τ c; simp [QuadraticLagrangian.partialQ_def]
  have hp2 : Set.EqOn (counterexampleLagrangian.partialQ (counterexampleBasis q) 2)
      (iteratedDerivWithin 2 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    fun τ _ ↦ by ext c; simp [QuadraticLagrangian.partialQ_def]
  simp only [counterexampleLagrangian_a, counterexampleLagrangian_b] at hp2 ⊢
  rw [Fin.sum_univ_three, hp0, hp1]
  simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero,
    iteratedDerivWithin_const_zero, smul_zero, Nat.one_mod, pow_one, add_zero, Nat.mod_succ,
    even_two, Even.neg_pow, one_pow, one_smul, zero_add]
  rw [iteratedDerivWithin_congr hp2 ht, iteratedDerivWithin_iteratedDerivWithin,
    iteratedDerivWithin_counterexampleBasis 4 q ht]
  ext c; rcases q with ⟨p, r⟩ | ⟨p, r⟩ <;> fin_cases p <;> fin_cases r <;> simp [cexDeg]

/-- The four curves in `counterexampleBasis` are linearly independent on `[0, 1]`. -/
theorem counterexampleBasis_linearIndependent :
    LinearIndependent ℝ (fun q (τ : Set.Icc counterexampleLagrangian.a counterexampleLagrangian.b) ↦
      counterexampleBasis q τ.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have heq : Set.EqOn (fun τ ↦ ∑ q, c q • counterexampleBasis q τ) 0 (Set.Icc (0 : ℝ) 1) :=
    fun τ hτ ↦ by simpa [Finset.sum_apply] using congrFun hc ⟨τ, hτ⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsm : ∀ q, ContDiffOn ℝ ∞ (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) := fun q ↦ by
    rw [counterexampleBasis_eq_taylor q]
    exact contDiffOn_pi.2 fun _ ↦ (contDiff_taylorMonomial 0 _).contDiffOn
  have hm : ∀ m : ℕ, ∑ q, c q * (iteratedDerivWithin m (counterexampleBasis q)
      (Set.Icc (0 : ℝ) 1) 0 0) = 0 := fun m ↦ by
    have hd : iteratedDerivWithin m (fun τ ↦ ∑ q, c q • counterexampleBasis q τ)
        (Set.Icc (0 : ℝ) 1) 0 = 0 := by rw [iteratedDerivWithin_congr heq h0]; simp
    rw [iteratedDerivWithin_fun_sum h0 (uniqueDiffOn_Icc zero_lt_one) fun q _ ↦
        (((hsm q).of_le (WithTop.coe_le_coe.2 le_top)).const_smul (c q)).contDiffWithinAt h0] at hd
    have hd0 := congrFun hd 0
    simp only [Finset.sum_apply, Pi.zero_apply] at hd0
    refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ Eq.symm ?_) hd0
    change iteratedDerivWithin m (c q • counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 0 0 = _
    rw [iteratedDerivWithin_const_smul h0 (uniqueDiffOn_Icc zero_lt_one) (c q)
      (((hsm q).of_le (WithTop.coe_le_coe.2 le_top)) 0 h0), Pi.smul_apply, smul_eq_mul]
  have hc0 := hm 0; have hc1 := hm 1; have hc2 := hm 2; have hc3 := hm 3
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    iteratedDerivWithin_counterexampleBasis _ _ h0, cexDeg, taylorMonomial_apply]
    at hc0 hc1 hc2 hc3
  norm_num at hc0 hc1 hc2 hc3
  rintro (⟨p, r⟩ | ⟨p, r⟩) <;> fin_cases p <;> fin_cases r <;>
    first | exact hc2 | exact hc3 | exact hc0 | exact hc1

/-- **Counterexample** for unamended Theorem 4.11 (L890) without the symplectic
initial condition (L948): `counterexampleBasis` satisfies every §4.2 hypothesis (`IsJacobiSolOn`,
linear independence on `[0, 1]`, vanishing up to order `1` at `0`), yet `ω_can(A(1), A'(1)) = -4/3`
and `(L.jacobiCurve counterexampleBasis _ _ 1).submodule` is neither isotropic nor Lagrangian. -/
theorem sympFrame_counterexample_without_symplectic_ic :
    (∀ q, counterexampleLagrangian.IsJacobiSolOn (counterexampleBasis q)) ∧
      LinearIndependent ℝ
        (fun q (τ : Set.Icc counterexampleLagrangian.a counterexampleLagrangian.b) ↦
          counterexampleBasis q τ.1) ∧
      (∀ q : Fin 2 × Fin 1, ∀ j < 2,
        iteratedDerivWithin j (counterexampleBasis (Sum.inl q))
          (Set.Icc counterexampleLagrangian.a counterexampleLagrangian.b)
          counterexampleLagrangian.a = 0) ∧
      canonSymplecticForm 2 1 (fun q ↦ counterexampleBasis q 1 0)
        (fun q ↦ iteratedDerivWithin 1 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 1 0) =
        -4 / 3 ∧
      ¬ (canonSymplecticForm 2 1).IsIsotropic
        (counterexampleLagrangian.jacobiCurve counterexampleBasis
          counterexampleBasis_isJacobiSolOn counterexampleBasis_linearIndependent 1).submodule ∧
      ¬ (canonSymplecticForm 2 1).IsLagrangian
        (counterexampleLagrangian.jacobiCurve counterexampleBasis
          counterexampleBasis_isJacobiSolOn counterexampleBasis_linearIndependent 1).submodule := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hvan : ∀ q : Fin 2 × Fin 1, ∀ j < 2,
      iteratedDerivWithin j (counterexampleBasis (Sum.inl q))
        (Set.Icc counterexampleLagrangian.a counterexampleLagrangian.b)
        counterexampleLagrangian.a = 0 := by
    rintro ⟨p, r⟩ j hj; ext c
    simp only [counterexampleLagrangian_a, counterexampleLagrangian_b]
    fin_cases p <;> fin_cases r <;> interval_cases j <;>
      simp [iteratedDerivWithin_counterexampleBasis _ _ h0, cexDeg, taylorMonomial_apply]
  have hpair : canonSymplecticForm 2 1 (fun q ↦ counterexampleBasis q 1 0)
      (fun q ↦ iteratedDerivWithin 1 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 1 0) =
      -4 / 3 := by
    rw [canonSymplecticForm_apply, dotProduct, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Function.comp_apply, counterexampleBasis_inl_zero,
      iteratedDerivWithin_counterexampleBasis 1 _ h1, cexDeg, taylorMonomial_apply]
    norm_num
  have hnot_iso : ¬ (canonSymplecticForm 2 1).IsIsotropic
      (counterexampleLagrangian.jacobiCurve counterexampleBasis
        counterexampleBasis_isJacobiSolOn counterexampleBasis_linearIndependent 1).submodule := by
    intro hiso
    have h1' : (1 : ℝ) ∈ Set.Icc counterexampleLagrangian.a counterexampleLagrangian.b := h1
    rw [counterexampleLagrangian.jacobiCurve_submodule_of_mem counterexampleBasis
        counterexampleBasis_isJacobiSolOn counterexampleBasis_linearIndependent h1',
      counterexampleLagrangian.jacobiFlagSubmodule_eq_span counterexampleBasis
        counterexampleBasis_isJacobiSolOn 1 h1',
      TauCeti.SymplecticForm.isIsotropic_span_iff] at hiso
    simp only [counterexampleLagrangian_a, counterexampleLagrangian_b] at hiso
    have hu : (fun q ↦ counterexampleBasis q 1 0) ∈
        Set.range fun p : Fin 2 × Fin 1 ↦ fun q ↦
          iteratedDerivWithin p.1.1 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 1 p.2 :=
      ⟨(0, 0), by ext q; simp⟩
    have hw : (fun q ↦ iteratedDerivWithin 1 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 1 0) ∈
        Set.range fun p : Fin 2 × Fin 1 ↦ fun q ↦
          iteratedDerivWithin p.1.1 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 1 p.2 :=
      ⟨(1, 0), rfl⟩
    have h0 : canonSymplecticForm 2 1 (fun q ↦ counterexampleBasis q 1 0)
        (fun q ↦ iteratedDerivWithin 1 (counterexampleBasis q) (Set.Icc (0 : ℝ) 1) 1 0) = 0 :=
      hiso _ hu _ hw
    rw [hpair] at h0; norm_num at h0
  exact ⟨counterexampleBasis_isJacobiSolOn, counterexampleBasis_linearIndependent, hvan, hpair,
    hnot_iso, fun hlag ↦ hnot_iso hlag.isIsotropic⟩

/-- Negated universal statement showing that unamended Theorem 4.11 (L890) fails
without the symplectic initial condition of L948. -/
theorem not_sympFrameFlag_without_symplectic_ic :
    ¬ ∀ (k n : ℕ) (L : QuadraticLagrangian k n)
        (h : (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ → Fin n → ℝ)
        (hsol : ∀ q, L.IsJacobiSolOn (h q))
        (hlin : LinearIndependent ℝ (fun q (τ : Set.Icc L.a L.b) ↦ h q τ.1)),
        (∀ q : Fin k × Fin n, ∀ j < k,
          iteratedDerivWithin j (h (Sum.inl q)) (Set.Icc L.a L.b) L.a = 0) →
        ∀ t ∈ Set.Icc L.a L.b,
          (canonSymplecticForm k n).IsLagrangian (L.jacobiCurve h hsol hlin t).submodule := by
  intro H
  rcases sympFrame_counterexample_without_symplectic_ic with ⟨_, _, hvan, _, _, hnot⟩
  exact hnot (H 2 1 counterexampleLagrangian counterexampleBasis
    counterexampleBasis_isJacobiSolOn counterexampleBasis_linearIndependent hvan
    1 ⟨zero_le_one, le_rfl⟩)

end Counterexample

end Papers.arxiv_1510_02762
