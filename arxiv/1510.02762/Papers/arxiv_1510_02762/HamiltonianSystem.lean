module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HamiltonianRiccati
public import Papers.arxiv_1510_02762.QuadraticLagrangian

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Hamiltonian Presentation, Legendre Transform, and Zeroing Transform

Formalization of the Hamiltonian reformulation in `arXiv:1510.02762v1` (§4.0–4.1, lines 583–713):
the Hamiltonian block matrices `A(t)`, `B(t)`, `C(t)` and `H(t) ∈ sp(2kn, ℝ)`, the identity
relating `(∂L/∂q_0, ..., ∂L/∂q_{k-1})` to `C(t) y`, the Legendre transform `(y, z)`, the
Hamiltonian ODE system `L.IsHamiltonianSolOn` with `C^∞` regularity bootstrapping, and the
zeroing transform `(ŷ, ẑ)` satisfying `ŷ' = A ŷ + B ẑ` and `ẑᵀ B ẑ + ŷᵀ C ŷ = 2 L`.

## Source correspondence (`main.tex`)

- §4.0 (L583–600): `QuadraticLagrangian.matA`, `matB`, `matC`, `partialQ_vec_eq_matC_mulVec`
  (note the typo in L596 writing `M_{(k-2)(k-1)}^T` instead of `M_{(k-2)(k-1)}`, contradicted by
  `C(t)ᵀ = C(t)` and L585).
- Eq. (4.2) (L607–656): `matHam`, `isHamiltonianGenerator_matHam`,
  `legendreY`, `legendreZ`, `legendreTransform`, `IsHamiltonianSolOn`,
  `IsHamiltonianSolOn.contDiffOn_infty`.
- Eq. (4.3) (L658–713): `zeroingY`, `zeroingZ`, `hasDerivWithinAt_zeroingY`,
  `zeroingTransform_quad_eq_two_mul`, `integral_zeroingTransform_eq_two_mul_quadFunctional`.

## Formalization notes

- L596 writes `M_{(k-2)(k-1)}^T` for the `(k - 2, k - 1)` block of `C(t)` instead of
  `M_{(k-2)(k-1)}`; `matC` uses `M_{(k-2)(k-1)}`, matching `C(t)ᵀ = C(t)` and L585.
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

private lemma contDiffOn_matrix_iff {p q : Type*} [Fintype p] [Fintype q]
    {m : ℕ∞ω} {A : ℝ → Matrix p q ℝ} {s : Set ℝ} :
    ContDiffOn ℝ m A s ↔ ∀ i j, ContDiffOn ℝ m (fun t ↦ A t i j) s := by
  classical
  refine ⟨fun h i j ↦ (evalMatCLM i j).contDiff.comp_contDiffOn h, fun h ↦ ?_⟩
  rw [show A = fun t ↦ ∑ i, ∑ j, A t i j • Matrix.single i j (1 : ℝ) from
    funext fun t ↦ eq_sum_single (A t)]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (h i j).smul contDiffOn_const

private lemma contDiffOn_matrix_transpose {p q : Type*} [Fintype p] [Fintype q]
    {m : ℕ∞ω} {A : ℝ → Matrix p q ℝ} {s : Set ℝ} (hA : ContDiffOn ℝ m A s) :
    ContDiffOn ℝ m (fun t ↦ (A t)ᵀ) s :=
  contDiffOn_matrix_iff.2 fun i j ↦ contDiffOn_matrix_iff.1 hA j i

private lemma contDiffOn_matrix_mulVec {p q : Type*} [Fintype p] [Fintype q]
    {m : ℕ∞ω} {A : ℝ → Matrix p q ℝ} {v : ℝ → q → ℝ} {s : Set ℝ}
    (hA : ContDiffOn ℝ m A s) (hv : ContDiffOn ℝ m v s) :
    ContDiffOn ℝ m (fun t ↦ A t *ᵥ v t) s := by
  rw [contDiffOn_matrix_iff] at hA; rw [contDiffOn_pi] at hv ⊢
  exact fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using ContDiffOn.sum fun j _ ↦ (hA i j).mul (hv j)

private lemma hasDerivWithinAt_pi_iff {ι : Type*}
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔ ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (v' i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ v' =
      ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' i)) := by
    ext; simp
  rw [hclm]; exact hasFDerivWithinAt_pi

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
  exact ⟨fun j hj ↦ by simpa only [hiter j] using hf.1 (j + r) (by omega),
    fun j hj ↦ by simpa only [hiter j] using hf.2 (j + r) (by omega)⟩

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

private lemma sum_fin_ite_add_eq {E : Type*} [AddCommMonoid E] {k : ℕ} (p : Fin k)
    (f : Fin k → E) :
    (∑ q : Fin k, if p.1 + 1 = q.1 then f q else 0) =
      if h : p.1 + 1 < k then f ⟨p.1 + 1, h⟩ else 0 := by
  by_cases h : p.1 + 1 < k
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨p.1 + 1, h⟩ (fun q _ hq ↦ by
      simp [show p.1 + 1 ≠ q.1 from fun heq ↦ hq (Fin.ext heq.symm)]) (by simp)]
    simp
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [show p.1 + 1 ≠ q.1 by have := q.2; omega]

private lemma sum_fin_ite_sub_eq {E : Type*} [AddCommMonoid E] {k : ℕ} (p : Fin k)
    (f : Fin k → E) :
    (∑ q : Fin k, if q.1 + 1 = p.1 then f q else 0) =
      if h : 0 < p.1 then f ⟨p.1 - 1, by omega⟩ else 0 := by
  by_cases h : 0 < p.1
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨p.1 - 1, by omega⟩ : Fin k) (fun q _ hq ↦ by
      simp [show q.1 + 1 ≠ p.1 from fun heq ↦ hq (Fin.ext (by dsimp; omega))]) (by simp)]
    simp [Nat.sub_add_cancel h]
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [show q.1 + 1 ≠ p.1 by omega]

private lemma sum_fin_ite_eq_last {E : Type*} [AddCommMonoid E] {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → E) :
    (∑ q : Fin k, if q.1 = k - 1 then f q else 0) = f ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
  rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    (fun q _ hq ↦ by simp [show q.1 ≠ k - 1 from fun e ↦ hq (Fin.ext e)]) (by simp)]
  simp

private lemma dotProduct_mulVec_transpose_eq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private def blockMat {k n : ℕ} (F : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := Matrix.of fun (p, r) (q, c) ↦ F p q r c

private lemma blockMat_mulVec {k n : ℕ} (F : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin k × Fin n → ℝ) (p : Fin k) (r : Fin n) :
    (blockMat F *ᵥ v) (p, r) = (∑ q : Fin k, F p q *ᵥ fun c ↦ v (q, c)) r := by
  simp only [blockMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_apply]

private lemma blockMat_transpose {k n : ℕ} (F : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    (blockMat F)ᵀ = blockMat fun p q ↦ (F q p)ᵀ := by ext ⟨p, r⟩ ⟨q, c⟩; rfl

private lemma blockMat_isSymm_of {k n : ℕ} (F : Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (hF : ∀ p q, (F p q)ᵀ = F q p) : (blockMat F).IsSymm := by
  rw [Matrix.IsSymm, blockMat_transpose]; ext ⟨p, r⟩ ⟨q, c⟩
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) (hF q p)

private lemma contDiffOn_blockMat {k n : ℕ} {s : Set ℝ}
    {F : ℝ → Fin k → Fin k → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ p q, ContDiffOn ℝ ∞ (fun t ↦ F t p q) s) :
    ContDiffOn ℝ ∞ (fun t ↦ blockMat (F t)) s := by
  rw [contDiffOn_matrix_iff]; intro ⟨p, r⟩ ⟨q, c⟩; exact contDiffOn_matrix_iff.1 (hF p q) r c

end Helpers

section HamiltonianMatrices

variable {k n : ℕ}

/-- `C^∞` smoothness of `t ↦ M_{kk}(t)⁻¹` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.top_inv_contDiffOn (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ (fun t ↦ (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) (Set.Icc L.a L.b) :=
  (Matrix.contDiffOn_inv_isUnit (𝕜 := ℝ) (n := Fin n) (m := ∞)).comp
    (L.diagCoeff_smooth ⟨k, Nat.lt_succ_self k⟩) fun _ ht ↦ L.top_isUnit ht

private noncomputable def matABlock (L : QuadraticLagrangian k n) (t : ℝ)
    (p q : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  if p.1 + 1 = q.1 then 1
  else if p.1 = k - 1 ∧ q.1 = k - 1 then
    -((L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
      (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ)
  else 0

private noncomputable def matBBlock (L : QuadraticLagrangian k n) (t : ℝ)
    (p q : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  if p.1 = k - 1 ∧ q.1 = k - 1 then (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ else 0

private noncomputable def matCBlock (L : QuadraticLagrangian k n) (t : ℝ)
    (p q : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  if p.1 = q.1 then
    if p.1 = k - 1 then
      L.diagCoeff ⟨k - 1, by omega⟩ t -
        L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
          (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
          (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ
    else L.diagCoeff ⟨p.1, by omega⟩ t
  else if p.1 + 1 = q.1 then L.offCoeff ⟨p.1, by omega⟩ t
  else if q.1 + 1 = p.1 then (L.offCoeff ⟨q.1, by omega⟩ t)ᵀ
  else 0

/-- Upper-left Hamiltonian matrix block `A(t)` (`kn × kn`). -/
noncomputable def QuadraticLagrangian.matA (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := blockMat (matABlock L t)

/-- Upper-right Hamiltonian matrix block `B(t)` (`kn × kn`). -/
noncomputable def QuadraticLagrangian.matB (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := blockMat (matBBlock L t)

/-- Lower-left Hamiltonian matrix block `C(t)` (`kn × kn`). -/
noncomputable def QuadraticLagrangian.matC (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := blockMat (matCBlock L t)

/-- Full `2kn × 2kn` Hamiltonian system matrix `H(t) = [[A(t), B(t)], [C(t), -A(t)ᵀ]]`. -/
noncomputable def QuadraticLagrangian.matHam (L : QuadraticLagrangian k n) (t : ℝ) :
    Matrix ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ((Fin k × Fin n) ⊕ (Fin k × Fin n)) ℝ :=
  Matrix.fromBlocks (L.matA t) (L.matB t) (L.matC t) (-(L.matA t)ᵀ)

/-- Unfolded formula for `QuadraticLagrangian.matHam`. -/
lemma QuadraticLagrangian.matHam_def (L : QuadraticLagrangian k n) (t : ℝ) :
    L.matHam t = Matrix.fromBlocks (L.matA t) (L.matB t) (L.matC t) (-(L.matA t)ᵀ) := by rfl

/-- Symmetry of `L.matB t` for `t ∈ [L.a, L.b]`. -/
lemma QuadraticLagrangian.matB_isSymm (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : (L.matB t).IsSymm := by
  refine blockMat_isSymm_of (matBBlock L t) fun p q ↦ ?_
  dsimp only [matBBlock]; split_ifs <;> try omega
  · exact L.top_inv_isSymm ht
  · exact Matrix.transpose_zero

/-- Positive semidefiniteness of `L.matB t` for `t ∈ [L.a, L.b]`. -/
lemma QuadraticLagrangian.matB_posSemidef (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : (L.matB t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, (L.matB_isSymm ht).eq]
  · simp only [star_trivial, dotProduct, Fintype.sum_prod_type, QuadraticLagrangian.matB,
      blockMat_mulVec, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm]
    have hmul : ∀ p q : Fin k,
        (∑ r : Fin n, x (p, r) * (matBBlock L t p q *ᵥ fun c ↦ x (q, c)) r) =
          if p.1 = k - 1 ∧ q.1 = k - 1 then
            (fun r ↦ x (p, r)) ⬝ᵥ
              ((L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *ᵥ fun c ↦ x (q, c))
          else 0 := fun p q ↦ by
      dsimp only [matBBlock]
      by_cases h : p.1 = k - 1 ∧ q.1 = k - 1
      · simp only [h, and_self, ↓reduceIte, dotProduct]
      · simp [h]
    simp_rw [hmul]
    let p₀ : Fin k := ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩
    rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [show p.1 ≠ k - 1 from fun e ↦ hp (Fin.ext e)]) (by simp),
      Finset.sum_eq_single p₀ (fun q _ hq ↦ by
        simp [show q.1 ≠ k - 1 from fun e ↦ hq (Fin.ext e)]) (by simp)]
    simp only [show p₀.1 = k - 1 from rfl, and_self, ↓reduceIte]
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.1 (L.top_inv_posDef ht).posSemidef).2
        fun c ↦ x (p₀, c)

/-- Symmetry of `L.matC t` for `t ∈ [L.a, L.b]`. -/
lemma QuadraticLagrangian.matC_isSymm (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : (L.matC t).IsSymm := by
  refine blockMat_isSymm_of (matCBlock L t) fun p q ↦ ?_
  dsimp only [matCBlock]
  by_cases hpq : p.1 = q.1
  · obtain rfl : p = q := Fin.ext hpq
    by_cases hpk : p.1 = k - 1
    · simp only [↓reduceIte, hpk, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, (L.diagCoeff_isSymm ⟨k - 1, by omega⟩ t ht).eq,
        (L.top_inv_isSymm ht).eq, Matrix.mul_assoc]
    · simp only [↓reduceIte, hpk, (L.diagCoeff_isSymm ⟨p.1, by omega⟩ t ht).eq]
  · have hqp : q.1 ≠ p.1 := fun h ↦ hpq h.symm
    by_cases hsup : p.1 + 1 = q.1
    · simp only [hpq, hqp, hsup, show ¬ q.1 + 1 = p.1 by omega, ↓reduceIte]
    · by_cases hsub : q.1 + 1 = p.1 <;> simp only [hpq, hqp, hsup, hsub, ↓reduceIte,
        Matrix.transpose_transpose, Matrix.transpose_zero]

/-- `L.matHam t` belongs to the symplectic Lie algebra `sp(2kn, ℝ)` for `t ∈ [L.a, L.b]`. -/
lemma QuadraticLagrangian.isHamiltonianGenerator_matHam (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : Matrix.IsHamiltonianGenerator (L.matHam t) := by
  have heq : L.matHam t = Matrix.hamiltonianBlock (L.matA t) (-L.matB t) (-L.matC t) := by
    simp only [matHam_def, Matrix.hamiltonianBlock_def, neg_neg]
  rw [heq, Matrix.isHamiltonianGenerator_hamiltonianBlock_iff]
  exact ⟨(L.matB_isSymm ht).neg, (L.matC_isSymm ht).neg⟩

/-- `C^∞` smoothness of `L.matA` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_matA (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.matA (Set.Icc L.a L.b) := contDiffOn_blockMat fun p q ↦ by
  dsimp only [matABlock]; split_ifs
  · exact contDiffOn_const
  · exact (L.top_inv_contDiffOn.mul (contDiffOn_matrix_transpose
      (L.offCoeff_smooth ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩))).neg
  · exact contDiffOn_const

/-- `C^∞` smoothness of `L.matB` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_matB (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.matB (Set.Icc L.a L.b) := contDiffOn_blockMat fun p q ↦ by
  dsimp only [matBBlock]; split_ifs
  · exact L.top_inv_contDiffOn
  · exact contDiffOn_const

/-- `C^∞` smoothness of `L.matC` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_matC (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.matC (Set.Icc L.a L.b) := contDiffOn_blockMat fun p q ↦ by
  dsimp only [matCBlock]; split_ifs
  · exact (L.diagCoeff_smooth ⟨k - 1, by omega⟩).sub
      (((L.offCoeff_smooth ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩).mul
        L.top_inv_contDiffOn).mul (contDiffOn_matrix_transpose
        (L.offCoeff_smooth ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩)))
  · exact L.diagCoeff_smooth ⟨p.1, by omega⟩
  · exact L.offCoeff_smooth ⟨p.1, by omega⟩
  · exact contDiffOn_matrix_transpose (L.offCoeff_smooth ⟨q.1, by omega⟩)
  · exact contDiffOn_const

/-- `C^∞` smoothness of `L.matHam` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.contDiffOn_matHam (L : QuadraticLagrangian k n) :
    ContDiffOn ℝ ∞ L.matHam (Set.Icc L.a L.b) := by
  rw [contDiffOn_matrix_iff]; rintro (i | i) (j | j)
  · exact contDiffOn_matrix_iff.1 L.contDiffOn_matA i j
  · exact contDiffOn_matrix_iff.1 L.contDiffOn_matB i j
  · exact contDiffOn_matrix_iff.1 L.contDiffOn_matC i j
  · exact contDiffOn_matrix_iff.1 (contDiffOn_matrix_transpose L.contDiffOn_matA).neg i j

/-- Blockwise evaluation of `L.matA t *ᵥ y`. -/
lemma QuadraticLagrangian.matA_mulVec_block (L : QuadraticLagrangian k n) (t : ℝ)
    (y : Fin k × Fin n → ℝ) (p : Fin k) :
    (fun c ↦ (L.matA t *ᵥ y) (p, c)) =
      (if hlt : p.1 + 1 < k then fun c ↦ y (⟨p.1 + 1, hlt⟩, c) else 0) +
      (if p.1 = k - 1 then
        -((L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
          (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ) *ᵥ
            (fun c ↦ y (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c))
      else 0) := by
  have hterm : ∀ q : Fin k, matABlock L t p q *ᵥ (fun c ↦ y (q, c)) =
      (if p.1 + 1 = q.1 then fun c ↦ y (q, c) else 0) +
      (if p.1 = k - 1 then if q.1 = k - 1 then
        -((L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
          (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ) *ᵥ fun c ↦ y (q, c)
      else 0 else 0) := fun q ↦ by
    dsimp only [matABlock]; split_ifs <;> try omega
    all_goals simp [Matrix.one_mulVec]
  ext c; rw [QuadraticLagrangian.matA, blockMat_mulVec]
  simp_rw [hterm, Finset.sum_add_distrib, sum_fin_ite_add_eq]
  by_cases hlast : p.1 = k - 1
  · simp only [hlast, ↓reduceIte, sum_fin_ite_eq_last L.hk, Pi.add_apply]
  · simp only [hlast, ↓reduceIte, Finset.sum_const_zero, Pi.add_apply]

/-- Blockwise evaluation of `L.matB t *ᵥ z`. -/
lemma QuadraticLagrangian.matB_mulVec_block (L : QuadraticLagrangian k n) (t : ℝ)
    (z : Fin k × Fin n → ℝ) (p : Fin k) :
    (fun c ↦ (L.matB t *ᵥ z) (p, c)) =
      if p.1 = k - 1 then
        (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *ᵥ
          (fun c ↦ z (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c))
      else 0 := by
  ext c; rw [QuadraticLagrangian.matB, blockMat_mulVec]
  have hterm : ∀ q : Fin k, matBBlock L t p q *ᵥ (fun c ↦ z (q, c)) =
      if p.1 = k - 1 then if q.1 = k - 1 then
        (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *ᵥ fun c ↦ z (q, c)
      else 0 else 0 := fun q ↦ by
    dsimp only [matBBlock]
    by_cases hp : p.1 = k - 1 <;> by_cases hq : q.1 = k - 1 <;> simp [hp, hq]
  simp_rw [hterm]; by_cases hlast : p.1 = k - 1
  · simp only [hlast, ↓reduceIte, sum_fin_ite_eq_last L.hk]
  · simp only [hlast, ↓reduceIte, Finset.sum_const_zero, Pi.zero_apply]

/-- Blockwise evaluation of `(L.matA t)ᵀ *ᵥ z`. -/
lemma QuadraticLagrangian.matA_transpose_mulVec_block (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) (z : Fin k × Fin n → ℝ) (p : Fin k) :
    (fun c ↦ ((L.matA t)ᵀ *ᵥ z) (p, c)) =
      (if hpos : 0 < p.1 then fun c ↦ z (⟨p.1 - 1, by omega⟩, c) else 0) +
      (if p.1 = k - 1 then
        -(L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
          (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) *ᵥ
            (fun c ↦ z (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c))
      else 0) := by
  have hterm : ∀ q : Fin k, (matABlock L t q p)ᵀ *ᵥ (fun c ↦ z (q, c)) =
      (if q.1 + 1 = p.1 then fun c ↦ z (q, c) else 0) +
      (if p.1 = k - 1 then if q.1 = k - 1 then
        -(L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
          (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) *ᵥ fun c ↦ z (q, c)
      else 0 else 0) := fun q ↦ by
    dsimp only [matABlock]
    by_cases h1 : q.1 + 1 = p.1
    · by_cases hp : p.1 = k - 1 <;> by_cases hq : q.1 = k - 1 <;>
        first | omega | simp [h1, hp, hq]
    · by_cases hp : p.1 = k - 1 <;> by_cases hq : q.1 = k - 1
      · have hne : k - 1 + 1 ≠ k - 1 := by omega
        simp only [hp, hq, hne, ↓reduceIte, and_self, Matrix.transpose_neg, Matrix.transpose_mul,
          Matrix.transpose_transpose, (L.top_inv_isSymm ht).eq, zero_add]
      · have hne : q.1 + 1 ≠ k - 1 := by omega
        simp [hp, hq, hne]
      · have hne : k - 1 + 1 ≠ p.1 := by omega
        simp [hp, hq, hne]
      · simp [h1, hp, hq]
  ext c; rw [QuadraticLagrangian.matA, blockMat_transpose, blockMat_mulVec]
  simp_rw [hterm, Finset.sum_add_distrib, sum_fin_ite_sub_eq]
  by_cases hlast : p.1 = k - 1
  · simp only [hlast, ↓reduceIte, sum_fin_ite_eq_last L.hk, Pi.add_apply]
  · simp only [hlast, ↓reduceIte, Finset.sum_const_zero, Pi.add_apply]

/-- Quadratic pairing `u ⬝ᵥ (L.matB t *ᵥ v)` collapses onto the top `(k - 1)`-th block. -/
lemma QuadraticLagrangian.matB_dotProduct_mulVec (L : QuadraticLagrangian k n) (t : ℝ)
    (u v : Fin k × Fin n → ℝ) :
    u ⬝ᵥ (L.matB t *ᵥ v) =
      (fun c ↦ u (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c)) ⬝ᵥ
        ((L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *ᵥ
          (fun c ↦ v (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c))) := by
  let p₀ : Fin k := ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ Finset.sum_eq_zero fun r _ ↦ by
    have hblk := congrFun (L.matB_mulVec_block t v p) r
    have hne : p.1 ≠ k - 1 := fun e ↦ hp (Fin.ext e)
    simp only [hne, ↓reduceIte, Pi.zero_apply] at hblk; simp [hblk]) (by simp)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hblk := congrFun (L.matB_mulVec_block t v p₀) r
  simp only [show p₀.1 = k - 1 from rfl, ↓reduceIte] at hblk; rw [hblk]

/-- Identity relating `(∂L/∂q_0, ..., ∂L/∂q_{k-1})` to `L.matC t *ᵥ (h, ..., h^(k-1))`
and `∂L/∂q_k`. -/
theorem QuadraticLagrangian.partialQ_vec_eq_matC_mulVec (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (fun (p : Fin k × Fin n) ↦ L.partialQ h ⟨p.1.1, Nat.lt_succ_of_lt p.1.2⟩ t p.2) =
      L.matC t *ᵥ (fun (p : Fin k × Fin n) ↦
        iteratedDerivWithin p.1.1 h (Set.Icc L.a L.b) t p.2) +
      (fun (p : Fin k × Fin n) ↦
        if p.1.1 = k - 1 then
          ((L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
            (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) *ᵥ
            L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t) p.2
        else 0) := by
  funext ⟨p, r⟩
  let v : ℕ → Fin n → ℝ := fun j ↦ iteratedDerivWithin j h (Set.Icc L.a L.b) t
  have hmul : (L.matC t *ᵥ (fun (q : Fin k × Fin n) ↦ v q.1.1 q.2)) (p, r) =
      (∑ q : Fin k, matCBlock L t p q *ᵥ v q.1) r := blockMat_mulVec (matCBlock L t) _ p r
  have hterm : ∀ q : Fin k, matCBlock L t p q *ᵥ v q.1 =
      (if p.1 = q.1 then matCBlock L t p q *ᵥ v q.1 else 0) +
      ((if p.1 + 1 = q.1 then L.offCoeff ⟨p.1, p.2⟩ t *ᵥ v q.1 else 0) +
       (if q.1 + 1 = p.1 then (L.offCoeff ⟨q.1, q.2⟩ t)ᵀ *ᵥ v q.1 else 0)) := fun q ↦ by
    dsimp only [matCBlock]; split_ifs <;> try omega
    all_goals simp only [add_zero, zero_add, Matrix.zero_mulVec]
  have hdiag : (∑ q : Fin k, if p.1 = q.1 then matCBlock L t p q *ᵥ v q.1 else 0) =
      matCBlock L t p p *ᵥ v p.1 := by
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by
      simp [show p.1 ≠ q.1 from fun e ↦ hq (Fin.ext e.symm)]) (by simp)]
    simp
  have hsum : (∑ q : Fin k, matCBlock L t p q *ᵥ v q.1) = matCBlock L t p p *ᵥ v p.1 +
      ((if hlt : p.1 + 1 < k then L.offCoeff ⟨p.1, p.2⟩ t *ᵥ v (p.1 + 1) else 0) +
       (if hpos : 0 < p.1 then (L.offCoeff ⟨p.1 - 1, by omega⟩ t)ᵀ *ᵥ v (p.1 - 1) else 0)) := by
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hdiag, sum_fin_ite_add_eq, sum_fin_ite_sub_eq]
  rw [Pi.add_apply, hmul, hsum, QuadraticLagrangian.partialQ_def]
  change (L.diagCoeff ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t *ᵥ v p.1 +
      (if 0 < p.1 then (L.offCoeff ⟨p.1 - 1, by omega⟩ t)ᵀ *ᵥ v (p.1 - 1) else 0) +
      (if p.1 < k then L.offCoeff ⟨p.1, p.2⟩ t *ᵥ v (p.1 + 1) else 0)) r = _
  simp only [p.2, ↓reduceIte]
  by_cases hpos : 0 < p.1 <;> simp only [hpos, ↓reduceIte, ↓reduceDIte]
  · by_cases hlast : p.1 = k - 1
    · have hu : (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
          L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (L.top_isUnit ht))
      have hq_k : L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
          L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *ᵥ v k +
            (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ *ᵥ v (k - 1) := by
        simp only [L.partialQ_last]; rfl
      have hcorr : (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
            (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
          L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *ᵥ v k +
            (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
              (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
              (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ) *ᵥ v (k - 1) := by
        rw [hq_k, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mul_assoc _ _ (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t), hu, Matrix.mul_one,
          Matrix.mulVec_mulVec]
      simp only [hlast, ↓reduceIte, matCBlock, Matrix.sub_mulVec, hcorr,
        show k - 1 + 1 = k by omega, Nat.lt_irrefl, ↓reduceDIte, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply]
      ring
    · simp only [hlast, ↓reduceIte, show p.1 + 1 < k by omega, ↓reduceDIte, matCBlock,
        show (⟨p.1, Nat.lt_succ_of_lt p.2⟩ : Fin (k + 1)) = ⟨p.1, by omega⟩ from rfl,
        Pi.add_apply, add_zero]
      ring
  · by_cases hlast : p.1 = k - 1
    · have hu : (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
          L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (L.top_isUnit ht))
      have hq_k : L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
          L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *ᵥ v k +
            (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ *ᵥ v (k - 1) := by
        simp only [L.partialQ_last]; rfl
      have hcorr : (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
            (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
          L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *ᵥ v k +
            (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t *
              (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
              (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ) *ᵥ v (k - 1) := by
        rw [hq_k, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.mul_assoc _ _ (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t), hu, Matrix.mul_one,
          Matrix.mulVec_mulVec]
      simp only [hlast, ↓reduceIte, matCBlock, Matrix.sub_mulVec, hcorr,
        show k - 1 + 1 = k by omega, Nat.lt_irrefl, ↓reduceDIte, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply]
      ring
    · simp only [hlast, ↓reduceIte, show p.1 + 1 < k by omega, ↓reduceDIte, matCBlock,
        show (⟨p.1, Nat.lt_succ_of_lt p.2⟩ : Fin (k + 1)) = ⟨p.1, by omega⟩ from rfl,
        Pi.add_apply, add_zero]

end HamiltonianMatrices

section LegendreAndHamiltonianSystem

variable {k n : ℕ}

/-- First Hamiltonian coordinate `y = (h, h', ..., h^(k-1))` of the Legendre transform. -/
noncomputable def QuadraticLagrangian.legendreY (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : Fin k × Fin n → ℝ :=
  fun pc ↦ iteratedDerivWithin pc.1.1 h (Set.Icc L.a L.b) t pc.2

/-- Unfolded formula for `QuadraticLagrangian.legendreY`. -/
lemma QuadraticLagrangian.legendreY_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.legendreY h t = fun pc ↦ iteratedDerivWithin pc.1.1 h (Set.Icc L.a L.b) t pc.2 := by rfl

/-- Componentwise evaluation of `QuadraticLagrangian.legendreY`. -/
@[simp]
lemma QuadraticLagrangian.legendreY_apply (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) (p : Fin k) (c : Fin n) :
    L.legendreY h t (p, c) = iteratedDerivWithin p.1 h (Set.Icc L.a L.b) t c := by rfl

/-- Second Hamiltonian coordinate `z = (z_1, ..., z_k)` (`z_{p+1} = ∑_{j=p+1}^k (-1)^{j-(p+1)}
(d/dt)^{j-(p+1)} (∂L/∂q_j)`) of the Legendre transform. -/
noncomputable def QuadraticLagrangian.legendreZ (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : Fin k × Fin n → ℝ :=
  fun pc ↦ (∑ j : Fin (k + 1), if pc.1.1 + 1 ≤ j.1 then
    (-1 : ℝ) ^ (j.1 - (pc.1.1 + 1)) •
      iteratedDerivWithin (j.1 - (pc.1.1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) t
    else 0) pc.2

/-- Unfolded formula for `QuadraticLagrangian.legendreZ`. -/
lemma QuadraticLagrangian.legendreZ_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.legendreZ h t = fun pc ↦ (∑ j : Fin (k + 1), if pc.1.1 + 1 ≤ j.1 then
      (-1 : ℝ) ^ (j.1 - (pc.1.1 + 1)) •
        iteratedDerivWithin (j.1 - (pc.1.1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) t
      else 0) pc.2 := by rfl

/-- Top component `z_k` of the Legendre transform equals `∂L/∂q_k`. -/
lemma QuadraticLagrangian.legendreZ_last (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    (fun c ↦ L.legendreZ h t (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c)) =
      L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t := by
  ext c; rw [QuadraticLagrangian.legendreZ_def]
  let j₀ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hsum : (∑ j : Fin (k + 1), if k - 1 + 1 ≤ j.1 then
      (-1 : ℝ) ^ (j.1 - (k - 1 + 1)) •
        iteratedDerivWithin (j.1 - (k - 1 + 1)) (L.partialQ h j) (Set.Icc L.a L.b) t else 0) =
      L.partialQ h j₀ t := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
      have := j.2; have := L.hk
      have hlt : ¬ k - 1 + 1 ≤ j.1 := fun hle ↦ hj (Fin.ext (by dsimp [j₀]; omega))
      simp only [hlt, ↓reduceIte]) (by simp)]
    simp [j₀, Nat.sub_add_cancel L.hk]
  exact congrFun hsum c

/-- Full Legendre transform `Leg(h)(t) = (y(t), z(t))`. -/
noncomputable def QuadraticLagrangian.legendreTransform (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : (Fin k × Fin n → ℝ) × (Fin k × Fin n → ℝ) :=
  (L.legendreY h t, L.legendreZ h t)

/-- Unfolded formula for `QuadraticLagrangian.legendreTransform`. -/
lemma QuadraticLagrangian.legendreTransform_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.legendreTransform h t = (L.legendreY h t, L.legendreZ h t) := by rfl

/-- Identity `y' = A(t) y + B(t) z` whenever `z_{k-1} = ∂L/∂q_k`. -/
lemma QuadraticLagrangian.hasDerivWithinAt_legendreY_of_eq_last (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc L.a L.b))
    {z : ℝ → Fin k × Fin n → ℝ} {t : ℝ} (ht : t ∈ Set.Icc L.a L.b)
    (hz : (fun c ↦ z t (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c)) =
      L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t) :
    HasDerivWithinAt (L.legendreY h) (L.matA t *ᵥ L.legendreY h t + L.matB t *ᵥ z t)
      (Set.Icc L.a L.b) t := by
  rw [hasDerivWithinAt_pi_iff]; rintro ⟨p, c⟩
  have hd : HasDerivWithinAt (fun τ ↦ L.legendreY h τ (p, c))
      (iteratedDerivWithin (p.1 + 1) h (Set.Icc L.a L.b) t c) (Set.Icc L.a L.b) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c).hasFDerivAt.comp_hasDerivWithinAt
      t (hasDerivWithinAt_iteratedDerivWithin L.hab (r := p.1) (hh.of_le (Nat.cast_le.mpr p.2)) ht)
  refine hd.congr_deriv ?_
  have hblock : (fun d ↦ (L.matA t *ᵥ L.legendreY h t + L.matB t *ᵥ z t) (p, d)) =
      iteratedDerivWithin (p.1 + 1) h (Set.Icc L.a L.b) t := by
    change (fun d ↦ (L.matA t *ᵥ L.legendreY h t) (p, d)) + (fun d ↦ (L.matB t *ᵥ z t) (p, d)) = _
    rw [L.matA_mulVec_block, L.matB_mulVec_block]
    by_cases hlt : p.1 + 1 < k
    · simp only [hlt, ↓reduceDIte, show p.1 ≠ k - 1 by omega, ↓reduceIte, add_zero]; rfl
    · have hlast : p.1 = k - 1 := by have := p.2; omega
      have hnot : ¬ (k - 1) + 1 < k := by omega
      have hu : (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹ *
          L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (L.top_isUnit ht))
      have hq_k : L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
          L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *ᵥ iteratedDerivWithin k h (Set.Icc L.a L.b) t +
          (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ *ᵥ
            iteratedDerivWithin (k - 1) h (Set.Icc L.a L.b) t := by
        simp only [L.partialQ_last]
      simp only [hlast, hnot, ↓reduceDIte, ↓reduceIte, zero_add, hz, hq_k,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
      dsimp only [QuadraticLagrangian.legendreY]
      rw [show (fun c ↦ iteratedDerivWithin (k - 1) h (Set.Icc L.a L.b) t c) =
        iteratedDerivWithin (k - 1) h (Set.Icc L.a L.b) t from rfl,
        Matrix.neg_mulVec, add_comm (iteratedDerivWithin k h (Set.Icc L.a L.b) t),
        neg_add_cancel_left, show k - 1 + 1 = k by omega]
  exact (congrFun hblock c).symm

/-- Predicate asserting that `(y, z)` solves the Hamiltonian ODE system
`y' = A(t) y + B(t) z`, `z' = C(t) y - A(t)ᵀ z` within `[L.a, L.b]`. -/
def QuadraticLagrangian.IsHamiltonianSolOn (L : QuadraticLagrangian k n)
    (y z : ℝ → Fin k × Fin n → ℝ) : Prop :=
  ∀ t ∈ Set.Icc L.a L.b,
    HasDerivWithinAt y (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (Set.Icc L.a L.b) t ∧
    HasDerivWithinAt z (L.matC t *ᵥ y t - (L.matA t)ᵀ *ᵥ z t) (Set.Icc L.a L.b) t

/-- Unfolded definition of `QuadraticLagrangian.IsHamiltonianSolOn`. -/
lemma QuadraticLagrangian.isHamiltonianSolOn_def (L : QuadraticLagrangian k n)
    (y z : ℝ → Fin k × Fin n → ℝ) :
    L.IsHamiltonianSolOn y z ↔
      ∀ t ∈ Set.Icc L.a L.b,
        HasDerivWithinAt y (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (Set.Icc L.a L.b) t ∧
        HasDerivWithinAt z (L.matC t *ᵥ y t - (L.matA t)ᵀ *ᵥ z t) (Set.Icc L.a L.b) t := Iff.rfl

/-- Characterization of `QuadraticLagrangian.IsHamiltonianSolOn`. -/
@[simp]
lemma QuadraticLagrangian.isHamiltonianSolOn_iff (L : QuadraticLagrangian k n)
    (y z : ℝ → Fin k × Fin n → ℝ) :
    L.IsHamiltonianSolOn y z ↔
      ∀ t ∈ Set.Icc L.a L.b,
        HasDerivWithinAt y (L.matA t *ᵥ y t + L.matB t *ᵥ z t) (Set.Icc L.a L.b) t ∧
        HasDerivWithinAt z (L.matC t *ᵥ y t - (L.matA t)ᵀ *ᵥ z t) (Set.Icc L.a L.b) t := Iff.rfl

/-- The zero pair `(0, 0)` solves the Hamiltonian ODE system. -/
lemma QuadraticLagrangian.isHamiltonianSolOn_zero (L : QuadraticLagrangian k n) :
    L.IsHamiltonianSolOn 0 0 := fun t _ ↦ by
  simp only [Pi.zero_apply, Matrix.mulVec_zero, add_zero, sub_zero]
  exact ⟨hasDerivWithinAt_const t _ 0, hasDerivWithinAt_const t _ 0⟩

/-- Sum of two Hamiltonian solutions is a Hamiltonian solution. -/
lemma QuadraticLagrangian.IsHamiltonianSolOn.add (L : QuadraticLagrangian k n)
    {y₁ z₁ y₂ z₂ : ℝ → Fin k × Fin n → ℝ}
    (hs₁ : L.IsHamiltonianSolOn y₁ z₁) (hs₂ : L.IsHamiltonianSolOn y₂ z₂) :
    L.IsHamiltonianSolOn (y₁ + y₂) (z₁ + z₂) := fun t ht ↦ by
  refine ⟨((hs₁ t ht).1.add (hs₂ t ht).1).congr_deriv ?_,
    ((hs₁ t ht).2.add (hs₂ t ht).2).congr_deriv ?_⟩ <;>
  · simp only [Pi.add_apply, Matrix.mulVec_add]; abel

/-- Scalar multiple of a Hamiltonian solution is a Hamiltonian solution. -/
lemma QuadraticLagrangian.IsHamiltonianSolOn.smul (L : QuadraticLagrangian k n) (c : ℝ)
    {y z : ℝ → Fin k × Fin n → ℝ} (hs : L.IsHamiltonianSolOn y z) :
    L.IsHamiltonianSolOn (c • y) (c • z) := fun t ht ↦ by
  refine ⟨((hs t ht).1.const_smul c).congr_deriv ?_,
    ((hs t ht).2.const_smul c).congr_deriv ?_⟩
  · simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_add]
  · simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_sub]

/-- Negation of a Hamiltonian solution is a Hamiltonian solution. -/
lemma QuadraticLagrangian.IsHamiltonianSolOn.neg (L : QuadraticLagrangian k n)
    {y z : ℝ → Fin k × Fin n → ℝ} (hs : L.IsHamiltonianSolOn y z) :
    L.IsHamiltonianSolOn (-y) (-z) := by
  simpa only [neg_one_smul] using hs.smul L (-1)

/-- Difference of two Hamiltonian solutions is a Hamiltonian solution. -/
lemma QuadraticLagrangian.IsHamiltonianSolOn.sub (L : QuadraticLagrangian k n)
    {y₁ z₁ y₂ z₂ : ℝ → Fin k × Fin n → ℝ}
    (hs₁ : L.IsHamiltonianSolOn y₁ z₁) (hs₂ : L.IsHamiltonianSolOn y₂ z₂) :
    L.IsHamiltonianSolOn (y₁ - y₂) (z₁ - z₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hs₁.add L (hs₂.neg L)

/-- Regularity bootstrapping: every solution `(y, z)` of `L.IsHamiltonianSolOn` is `C^∞` on
`[L.a, L.b]`. -/
theorem QuadraticLagrangian.IsHamiltonianSolOn.contDiffOn_infty (L : QuadraticLagrangian k n)
    {y z : ℝ → Fin k × Fin n → ℝ} (hsol : L.IsHamiltonianSolOn y z) :
    ContDiffOn ℝ ∞ y (Set.Icc L.a L.b) ∧ ContDiffOn ℝ ∞ z (Set.Icc L.a L.b) := by
  have hm_le : ∀ m : ℕ, (m : ℕ∞ω) ≤ ∞ := fun _ ↦ WithTop.coe_le_coe.2 le_top
  have hnat : ∀ m : ℕ, ContDiffOn ℝ m y (Set.Icc L.a L.b) ∧ ContDiffOn ℝ m z (Set.Icc L.a L.b) := by
    intro m; induction m with
    | zero =>
        simp only [Nat.cast_zero, contDiffOn_zero]
        exact ⟨fun t ht ↦ (hsol t ht).1.continuousWithinAt,
          fun t ht ↦ (hsol t ht).2.continuousWithinAt⟩
    | succ m ih =>
        simp only [Nat.cast_succ, contDiffOn_succ_iff_derivWithin L.uniqueDiffOn]
        have heqy : Set.EqOn (derivWithin y (Set.Icc L.a L.b))
            (fun t ↦ L.matA t *ᵥ y t + L.matB t *ᵥ z t) (Set.Icc L.a L.b) :=
          fun t ht ↦ (hsol t ht).1.derivWithin (L.uniqueDiffOn t ht)
        have heqz : Set.EqOn (derivWithin z (Set.Icc L.a L.b))
            (fun t ↦ L.matC t *ᵥ y t - (L.matA t)ᵀ *ᵥ z t) (Set.Icc L.a L.b) :=
          fun t ht ↦ (hsol t ht).2.derivWithin (L.uniqueDiffOn t ht)
        refine ⟨⟨fun t ht ↦ (hsol t ht).1.differentiableWithinAt, fun h ↦ absurd h (by simp),
            ((contDiffOn_matrix_mulVec (L.contDiffOn_matA.of_le (hm_le m)) ih.1).add
              (contDiffOn_matrix_mulVec (L.contDiffOn_matB.of_le (hm_le m)) ih.2)).congr heqy⟩,
          ⟨fun t ht ↦ (hsol t ht).2.differentiableWithinAt, fun h ↦ absurd h (by simp),
            ((contDiffOn_matrix_mulVec (L.contDiffOn_matC.of_le (hm_le m)) ih.1).sub
              (contDiffOn_matrix_mulVec
                ((contDiffOn_matrix_transpose L.contDiffOn_matA).of_le (hm_le m))
                ih.2)).congr heqz⟩⟩
  exact ⟨_root_.contDiffOn_infty.2 fun m ↦ (hnat m).1, _root_.contDiffOn_infty.2 fun m ↦ (hnat m).2⟩

end LegendreAndHamiltonianSystem

section ZeroingTransform

variable {k n : ℕ}

/-- First coordinate `ŷ(t) = (h(t), ..., h^(k-1)(t))` of the zeroing transform. -/
noncomputable def QuadraticLagrangian.zeroingY (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : Fin k × Fin n → ℝ := L.legendreY h t

/-- Unfolded formula for `QuadraticLagrangian.zeroingY`. -/
lemma QuadraticLagrangian.zeroingY_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.zeroingY h t = L.legendreY h t := by rfl

/-- Componentwise evaluation of `QuadraticLagrangian.zeroingY`. -/
@[simp]
lemma QuadraticLagrangian.zeroingY_apply (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) (p : Fin k) (c : Fin n) :
    L.zeroingY h t (p, c) = iteratedDerivWithin p.1 h (Set.Icc L.a L.b) t c := by rfl

/-- Second coordinate `ẑ(t) = (0, ..., 0, ∂L/∂q_k)` of the zeroing transform. -/
noncomputable def QuadraticLagrangian.zeroingZ (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : Fin k × Fin n → ℝ :=
  fun (p, c) ↦ if p.1 = k - 1 then L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t c else 0

/-- Unfolded formula for `QuadraticLagrangian.zeroingZ`. -/
lemma QuadraticLagrangian.zeroingZ_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.zeroingZ h t = fun (p, c) ↦
      if p.1 = k - 1 then L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t c else 0 := by rfl

/-- Componentwise evaluation of `QuadraticLagrangian.zeroingZ`. -/
@[simp]
lemma QuadraticLagrangian.zeroingZ_apply (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) (p : Fin k) (c : Fin n) :
    L.zeroingZ h t (p, c) =
      if p.1 = k - 1 then L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t c else 0 := by rfl

/-- Zeroing identity `ŷ'(t) = A(t) ŷ(t) + B(t) ẑ(t)` for every `C^k` curve `h` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.hasDerivWithinAt_zeroingY (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    HasDerivWithinAt (L.zeroingY h) (L.matA t *ᵥ L.zeroingY h t + L.matB t *ᵥ L.zeroingZ h t)
      (Set.Icc L.a L.b) t :=
  L.hasDerivWithinAt_legendreY_of_eq_last hh ht (by ext c; simp)

/-- Pointwise zeroing transform identity `ẑᵀ B ẑ + ŷᵀ C ŷ = 2 L` on `[L.a, L.b]`. -/
theorem QuadraticLagrangian.zeroingTransform_quad_eq_two_mul (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.zeroingZ h t ⬝ᵥ (L.matB t *ᵥ L.zeroingZ h t) +
        L.zeroingY h t ⬝ᵥ (L.matC t *ᵥ L.zeroingY h t) = 2 * L.integrand h t := by
  let v : ℕ → Fin n → ℝ := fun j ↦ iteratedDerivWithin j h (Set.Icc L.a L.b) t
  let Mk := L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t
  let Mk1 := L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t
  have hu : Mk⁻¹ * Mk = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (L.top_isUnit ht))
  have hum : Mk * Mk⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (L.top_isUnit ht))
  have hB : L.zeroingZ h t ⬝ᵥ (L.matB t *ᵥ L.zeroingZ h t) =
      v k ⬝ᵥ (Mk *ᵥ v k) + 2 * (v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k)) +
        v (k - 1) ⬝ᵥ ((Mk1 * Mk⁻¹ * Mk1ᵀ) *ᵥ v (k - 1)) := by
    rw [L.matB_dotProduct_mulVec]
    have hzk : (fun c ↦ L.zeroingZ h t (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c)) =
        Mk *ᵥ v k + Mk1ᵀ *ᵥ v (k - 1) := by
      ext c; simp [Mk, Mk1, v, L.partialQ_last]
    have hcross : (Mk1ᵀ *ᵥ v (k - 1)) ⬝ᵥ v k = v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose_eq, Matrix.transpose_transpose]
    have hcross2 : (Mk *ᵥ v k) ⬝ᵥ (Mk⁻¹ *ᵥ (Mk1ᵀ *ᵥ v (k - 1))) =
        v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) := by
      rw [dotProduct_mulVec_transpose_eq, (L.top_inv_isSymm ht).eq,
        Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, hcross]
    have hquad1 : (Mk *ᵥ v k) ⬝ᵥ v k = v k ⬝ᵥ (Mk *ᵥ v k) := dotProduct_comm _ _
    have hquad2 : (Mk1ᵀ *ᵥ v (k - 1)) ⬝ᵥ (Mk⁻¹ *ᵥ (Mk1ᵀ *ᵥ v (k - 1))) =
        v (k - 1) ⬝ᵥ ((Mk1 * Mk⁻¹ * Mk1ᵀ) *ᵥ v (k - 1)) := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose_eq, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hzk, Matrix.mulVec_add, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec,
      dotProduct_add, add_dotProduct, add_dotProduct, hquad1, hcross, hcross2, hquad2]; ring
  have hC_eq := L.partialQ_vec_eq_matC_mulVec h ht
  have hCy : L.zeroingY h t ⬝ᵥ (L.matC t *ᵥ L.zeroingY h t) =
      (∑ p : Fin k, v p.1 ⬝ᵥ L.partialQ h ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t) -
        (v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) +
          v (k - 1) ⬝ᵥ ((Mk1 * Mk⁻¹ * Mk1ᵀ) *ᵥ v (k - 1))) := by
    rw [L.zeroingY_def]
    have hmatC : L.matC t *ᵥ L.legendreY h t =
        (fun p : Fin k × Fin n ↦ L.partialQ h ⟨p.1.1, Nat.lt_succ_of_lt p.1.2⟩ t p.2) -
        (fun p : Fin k × Fin n ↦ if p.1.1 = k - 1 then
          ((Mk1 * Mk⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t) p.2 else 0) :=
      eq_sub_of_add_eq hC_eq.symm
    rw [hmatC, dotProduct_sub]
    have h1 : L.legendreY h t ⬝ᵥ
          (fun p : Fin k × Fin n ↦ L.partialQ h ⟨p.1.1, Nat.lt_succ_of_lt p.1.2⟩ t p.2) =
        ∑ p : Fin k, v p.1 ⬝ᵥ L.partialQ h ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t := by
      simp [dotProduct, Fintype.sum_prod_type, v]
    have h2 : L.legendreY h t ⬝ᵥ (fun p : Fin k × Fin n ↦ if p.1.1 = k - 1 then
          ((Mk1 * Mk⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t) p.2 else 0) =
        v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) + v (k - 1) ⬝ᵥ ((Mk1 * Mk⁻¹ * Mk1ᵀ) *ᵥ v (k - 1)) := by
      let p₀ : Fin k := ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [show p.1 ≠ k - 1 from fun e ↦ hp (Fin.ext e)]) (by simp)]
      have hzk : L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t = Mk *ᵥ v k + Mk1ᵀ *ᵥ v (k - 1) := by
        simp only [L.partialQ_last]; rfl
      have hvec : (Mk1 * Mk⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
          Mk1 *ᵥ v k + (Mk1 * Mk⁻¹ * Mk1ᵀ) *ᵥ v (k - 1) := by
        rw [hzk, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc Mk1 Mk⁻¹ Mk, hu,
          Matrix.mul_one, Matrix.mulVec_mulVec]
      have hsum : ∑ c : Fin n, L.legendreY h t (p₀, c) *
            ((Mk1 * Mk⁻¹) *ᵥ L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t) c =
          v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) + v (k - 1) ⬝ᵥ ((Mk1 * Mk⁻¹ * Mk1ᵀ) *ᵥ v (k - 1)) := by
        rw [hvec]; simp only [Pi.add_apply, dotProduct, mul_add, Finset.sum_add_distrib]; rfl
      simp only [show p₀.1 = k - 1 from rfl, ↓reduceIte]
      exact hsum.trans (by simp only [dotProduct])
    rw [h1, h2]
  have hsum_pq : (∑ p : Fin k, v p.1 ⬝ᵥ L.partialQ h ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t) =
      (∑ p : Fin k, v p.1 ⬝ᵥ (L.diagCoeff ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t *ᵥ v p.1)) +
        (2 * ∑ p : Fin (k - 1),
          v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, by omega⟩ t *ᵥ v (p.1 + 1))) +
        v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) := by
    have hsplit : ∀ p : Fin k,
        v p.1 ⬝ᵥ L.partialQ h ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t =
          v p.1 ⬝ᵥ (L.diagCoeff ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t *ᵥ v p.1) +
          (if hpos : 0 < p.1 then
            v (p.1 - 1) ⬝ᵥ (L.offCoeff ⟨p.1 - 1, by omega⟩ t *ᵥ v p.1) else 0) +
          (v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, p.2⟩ t *ᵥ v (p.1 + 1))) := fun p ↦ by
      rw [QuadraticLagrangian.partialQ_def, dotProduct_add, dotProduct_add]
      congr 1
      · congr 1
        by_cases hpos : 0 < p.1 <;> simp only [hpos, ↓reduceDIte, dotProduct_zero]
        rw [dotProduct_mulVec_transpose_eq, Matrix.transpose_transpose]
      · simp only [p.2, ↓reduceDIte]; rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hshift1 : (∑ p : Fin k, if hpos : 0 < p.1 then
          v (p.1 - 1) ⬝ᵥ (L.offCoeff ⟨p.1 - 1, by omega⟩ t *ᵥ v p.1) else 0) =
        ∑ p : Fin (k - 1), v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, by omega⟩ t *ᵥ v (p.1 + 1)) := by
      let f : ℕ → ℝ := fun r ↦ if hr : r < k - 1 then
        v r ⬝ᵥ (L.offCoeff ⟨r, by omega⟩ t *ᵥ v (r + 1)) else 0
      rw [show (∑ p : Fin k, if hpos : 0 < p.1 then
            v (p.1 - 1) ⬝ᵥ (L.offCoeff ⟨p.1 - 1, by omega⟩ t *ᵥ v p.1) else 0) =
          ∑ r ∈ Finset.range k, if 0 < r then f (r - 1) else 0 from by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpos : 0 < p.1
        · simp only [hpos, ↓reduceDIte, ↓reduceIte, f, show p.1 - 1 < k - 1 by omega,
            Nat.sub_add_cancel hpos]
        · simp only [hpos, ↓reduceDIte, ↓reduceIte]]
      have h0 : k = (k - 1) + 1 := (Nat.sub_add_cancel L.hk).symm
      rw [show Finset.range k = Finset.range ((k - 1) + 1) from congrArg Finset.range h0,
        Finset.sum_range_succ']
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun (p : Fin (k - 1)) _ ↦ by simp [f, p.2]
    have hshift2 : (∑ p : Fin k, v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, p.2⟩ t *ᵥ v (p.1 + 1))) =
        (∑ p : Fin (k - 1), v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, by omega⟩ t *ᵥ v (p.1 + 1))) +
          v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) := by
      let g : ℕ → ℝ := fun r ↦ if hr : r < k then
        v r ⬝ᵥ (L.offCoeff ⟨r, hr⟩ t *ᵥ v (r + 1)) else 0
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel L.hk).symm
      rw [show (∑ p : Fin k, v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, p.2⟩ t *ᵥ v (p.1 + 1))) =
          ∑ r ∈ Finset.range k, g r from by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2]]
      rw [show Finset.range k = Finset.range ((k - 1) + 1) from congrArg Finset.range hk1,
        Finset.sum_range_succ]
      simp only [g, show k - 1 < k by omega, ↓reduceDIte, Nat.sub_add_cancel L.hk]
      rw [← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun (p : Fin (k - 1)) _ ↦ by simp [show p.1 < k by omega]
    rw [hshift1, hshift2]; ring
  have hdiag_top : (∑ i : Fin (k + 1), v i.1 ⬝ᵥ (L.diagCoeff i t *ᵥ v i.1)) =
      (∑ p : Fin k, v p.1 ⬝ᵥ (L.diagCoeff ⟨p.1, Nat.lt_succ_of_lt p.2⟩ t *ᵥ v p.1)) +
        v k ⬝ᵥ (Mk *ᵥ v k) := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hoff_top : (∑ i : Fin k, v i.1 ⬝ᵥ (L.offCoeff i t *ᵥ v (i.1 + 1))) =
      (∑ p : Fin (k - 1), v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, by omega⟩ t *ᵥ v (p.1 + 1))) +
        v (k - 1) ⬝ᵥ (Mk1 *ᵥ v k) := by
    let p₀ : Fin k := ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
    have hpart : ∑ i ∈ Finset.univ.erase p₀, v i.1 ⬝ᵥ (L.offCoeff i t *ᵥ v (i.1 + 1)) =
        ∑ p : Fin (k - 1), v p.1 ⬝ᵥ (L.offCoeff ⟨p.1, by omega⟩ t *ᵥ v (p.1 + 1)) := by
      refine Finset.sum_bij (fun (i : Fin k) (hi : i ∈ Finset.univ.erase p₀) ↦
          (⟨i.1, by
            have hne := (Finset.mem_erase.1 hi).1
            have h1 : i.1 ≠ k - 1 := fun e ↦ hne (Fin.ext e)
            have := i.2; omega⟩ : Fin (k - 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) h))
        (fun p _ ↦ ⟨⟨p.1, by omega⟩, Finset.mem_erase.2 ⟨fun h ↦ by
          have := congrArg (Fin.val : Fin k → ℕ) h; dsimp [p₀] at this; omega,
          Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hpart, add_comm]; simp [p₀, Mk1, Nat.sub_add_cancel L.hk]
  rw [hB, hCy, hsum_pq, QuadraticLagrangian.integrand_def]
  change _ = 2 * ((1 / 2 : ℝ) * ∑ i : Fin (k + 1), v i.1 ⬝ᵥ (L.diagCoeff i t *ᵥ v i.1) +
    ∑ i : Fin k, v i.1 ⬝ᵥ (L.offCoeff i t *ᵥ v (i.1 + 1)))
  rw [hdiag_top, hoff_top]; ring

/-- Integrated zeroing transform identity `∫_a^b (ẑᵀ B ẑ + ŷᵀ C ŷ) dt = 2 Q[h]`. -/
theorem QuadraticLagrangian.integral_zeroingTransform_eq_two_mul_quadFunctional
    (L : QuadraticLagrangian k n) (h : ℝ → Fin n → ℝ) :
    (∫ t in L.a..L.b, (L.zeroingZ h t ⬝ᵥ (L.matB t *ᵥ L.zeroingZ h t) +
        L.zeroingY h t ⬝ᵥ (L.matC t *ᵥ L.zeroingY h t))) = 2 * L.quadFunctional h := by
  have hcongr : Set.EqOn
      (fun t ↦ L.zeroingZ h t ⬝ᵥ (L.matB t *ᵥ L.zeroingZ h t) +
        L.zeroingY h t ⬝ᵥ (L.matC t *ᵥ L.zeroingY h t))
      (fun t ↦ 2 * L.integrand h t) (Set.uIcc L.a L.b) := fun t ht ↦ by
    rw [Set.uIcc_of_le L.hab.le] at ht
    exact L.zeroingTransform_quad_eq_two_mul h ht
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    L.quadFunctional_def]

end ZeroingTransform

end Papers.arxiv_1510_02762
