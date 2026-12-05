module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_02762.QuadraticLagrangian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration-by-Parts Reductions for Higher-Order Quadratic Functionals

Formalizes the integration-by-parts reductions of `arXiv:1510.02762v1`:
- §4.0 (Section 4, lines 543–563): reduction of a general smooth `k`-th order
  `ℝⁿ`-valued quadratic functional with symmetric positive definite top coefficient `Q_{kk}(t)`
  on curves with vanishing `(k - 1)`-jet to the tridiagonal `QuadraticLagrangian.quadFunctional`.
- §3 (Section 3, Eq. (3.1), lines 372–381): embedding
  `oneDimQuadraticLagrangian` of scalar diagonal functionals into `QuadraticLagrangian k 1`
  and full diagonal reduction `exists_diagonal_eq_generalQuadFunctional_oneDim`.

## Source correspondence (`main.tex`)

- §4.0 (L543–563): `exists_tridiagonal_eq_generalQuadFunctional`.
- §3 (Eq. (3.1), L372–381): `IsVanishingJetOnOneDim`, `oneDimQuadraticLagrangian`,
  `quadFunctional_oneDimQuadraticLagrangian`, `exists_diagonal_eq_generalQuadFunctional_oneDim`.

## Formalization notes

- L374 and L549 write `1 ≤ i ≤ j ≤ k` instead of `0 ≤ i ≤ j ≤ k`; both reductions handle the
  full range `0 ≤ i ≤ j ≤ k`.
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

private lemma hasDerivWithinAt_pi_iff {ι : Type*}
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔ ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (v' i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ v' =
      ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' i)) := by
    ext; simp
  rw [hclm]; exact hasFDerivWithinAt_pi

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

private lemma hasDerivWithinAt_matrix_mulVec {p q : Type*} [Finite p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} {A' : Matrix p q ℝ} {v : ℝ → q → ℝ} {v' : q → ℝ}
    {s : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ v τ) (A' *ᵥ v t + A t *ᵥ v') s t := by
  rw [hasDerivWithinAt_pi_iff]; intro i
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun j _ ↦
      (hasDerivWithinAt_matrix_iff.1 hA i j).fun_mul (hasDerivWithinAt_pi_iff.1 hv j)

private lemma hasDerivWithinAt_dotProduct {p : Type*} [Fintype p]
    {u v : ℝ → p → ℝ} {u' v' : p → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') s t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_pi_iff.1 hu i).fun_mul (hasDerivWithinAt_pi_iff.1 hv i)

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

private lemma dotProduct_mulVec_transpose_eq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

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

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) : ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ ((hf t (Set.mem_Icc_of_Ioo ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) (hf'.intervalIntegrable_of_Icc hab)

private lemma continuousOn_sum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  simpa only [show (∑ i ∈ s, f i) = (fun t ↦ ∑ i ∈ s, f i t) from by ext t; simp] using
    IntervalIntegrable.sum s hf

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hsum : (∑ j ∈ s, f j) = (fun t ↦ ∑ j ∈ s, f j t) := by ext t; simp
      have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (hsum ▸ intervalIntegrable_sum_fun fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      simpa only [Pi.add_apply, hsum, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)] using hadd

private lemma continuousOn_quadTerm_ibp {k n : ℕ} {a b : ℝ} (hab : a < b)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (hM : ContDiffOn ℝ ∞ M (Set.Icc a b))
    (r s : ℕ) (hr : r ≤ k) (hs : s ≤ k)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b)) :
    ContinuousOn (fun t ↦ iteratedDerivWithin r h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin s h (Set.Icc a b) t)) (Set.Icc a b) := by
  have hd : ∀ m ≤ k, ContinuousOn (iteratedDerivWithin m h (Set.Icc a b)) (Set.Icc a b) :=
    fun m hm ↦ hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hm) (uniqueDiffOn_Icc hab)
  exact continuousOn_sum Finset.univ fun u _ ↦ (continuousOn_pi.1 (hd r hr) u).mul
    (continuousOn_sum Finset.univ fun v _ ↦
      (contDiffOn_matrix_iff.1 hM u v).continuousOn.mul (continuousOn_pi.1 (hd s hs) v))

end Helpers

section TridiagonalReduction

private noncomputable def tridiagExpr {k n : ℕ} (a b : ℝ)
    (D : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (E : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ r : Fin (k + 1), iteratedDerivWithin r.1 h (Set.Icc a b) t ⬝ᵥ
      (D r t *ᵥ iteratedDerivWithin r.1 h (Set.Icc a b) t) +
    ∑ r : Fin k, iteratedDerivWithin r.1 h (Set.Icc a b) t ⬝ᵥ
      (E r t *ᵥ iteratedDerivWithin (r.1 + 1) h (Set.Icc a b) t)

private lemma continuousOn_tridiagExpr {k n : ℕ} {a b : ℝ} (hab : a < b)
    {D : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ r, ContDiffOn ℝ ∞ (D r) (Set.Icc a b))
    (hE : ∀ r, ContDiffOn ℝ ∞ (E r) (Set.Icc a b))
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b)) :
    ContinuousOn (tridiagExpr a b D E h) (Set.Icc a b) :=
  (continuousOn_sum Finset.univ fun r _ ↦ continuousOn_quadTerm_ibp hab (D r) (hD r) r.1 r.1
    (Nat.lt_succ_iff.1 r.2) (Nat.lt_succ_iff.1 r.2) hh).add
    (continuousOn_sum Finset.univ fun r _ ↦ continuousOn_quadTerm_ibp hab (E r) (hE r) r.1 (r.1 + 1)
      r.2.le r.2 hh)

private lemma ibp_single_term {k n : ℕ} {a b : ℝ} (hab : a < b)
    (i j : Fin (k + 1)) (hij : i.1 + 2 ≤ j.1)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : ContDiffOn ℝ ∞ M (Set.Icc a b))
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b))
    (hv : IsVanishingJetOn k a b h) :
    ∫ t in a..b, iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t) =
      ∫ t in a..b,
        (iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
            ((-M t) *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
          iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
            ((-derivWithin M (Set.Icc a b) t) *ᵥ
              iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t)) := by
  have hjle : j.1 ≤ k := Nat.lt_succ_iff.1 j.2
  have hM' : ContDiffOn ℝ ∞ (derivWithin M (Set.Icc a b)) (Set.Icc a b) :=
    hM.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hT1 := continuousOn_quadTerm_ibp hab M hM i.1 j.1 (by omega) hjle hh
  have hT2a : ContinuousOn (fun t ↦ iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
      ((-M t) *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t)) (Set.Icc a b) :=
    continuousOn_quadTerm_ibp hab (-M) hM.neg (i.1 + 1) (j.1 - 1) (by omega) (by omega) hh
  have hT2b : ContinuousOn (fun t ↦ iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
      ((-derivWithin M (Set.Icc a b) t) *ᵥ
        iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t)) (Set.Icc a b) :=
    continuousOn_quadTerm_ibp hab (-derivWithin M (Set.Icc a b)) hM'.neg
      i.1 (j.1 - 1) (by omega) (by omega) hh
  have hF : ∀ t ∈ Set.Icc a b, HasDerivWithinAt
      (fun τ ↦ iteratedDerivWithin i.1 h (Set.Icc a b) τ ⬝ᵥ
        (M τ *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) τ))
      (iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
          (M t *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
        (iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
          (derivWithin M (Set.Icc a b) t *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
        iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
          (M t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t))) (Set.Icc a b) t := fun t ht ↦ by
    have hi_d := hasDerivWithinAt_iteratedDerivWithin hab (r := i.1)
      (hh.of_le (Nat.cast_le.mpr (by omega))) ht
    have hj_d : HasDerivWithinAt (iteratedDerivWithin (j.1 - 1) h (Set.Icc a b))
        (iteratedDerivWithin j.1 h (Set.Icc a b) t) (Set.Icc a b) t := by
      have h0 := hasDerivWithinAt_iteratedDerivWithin hab (r := j.1 - 1)
        (hh.of_le (Nat.cast_le.mpr (by omega))) ht
      rwa [Nat.sub_add_cancel (by omega)] at h0
    have hM_d := ((hM t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hd := hasDerivWithinAt_dotProduct hi_d (hasDerivWithinAt_matrix_mulVec hM_d hj_d)
    exact hd.congr_deriv (by simp only [dotProduct_add]; congr 1)
  have hcont : ContinuousOn (fun t ↦
      iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
      (iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (derivWithin M (Set.Icc a b) t *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
      iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t))) (Set.Icc a b) :=
    (continuousOn_quadTerm_ibp hab M hM (i.1 + 1) (j.1 - 1) (by omega) (by omega) hh).add
      ((continuousOn_quadTerm_ibp hab (derivWithin M (Set.Icc a b)) hM'
        i.1 (j.1 - 1) (by omega) (by omega) hh).add hT1)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hab.le hF hcont
  have hv' := (isVanishingJetOn_iff k a b h).1 hv i.1 (by omega)
  simp only [hv'.1, hv'.2, zero_dotProduct, sub_self] at hint
  have hneg : Set.EqOn
      (fun t ↦ iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
      (iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (derivWithin M (Set.Icc a b) t *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
      iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t)))
      (fun t ↦ iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (M t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t) -
      (iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
          ((-M t) *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
        iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
          ((-derivWithin M (Set.Icc a b) t) *ᵥ
            iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t))) (Set.uIcc a b) := fun t _ ↦ by
    simp only [Matrix.neg_mulVec, dotProduct_neg, sub_eq_add_neg, neg_add, neg_neg]
    ring
  have hT2ab : ContinuousOn (fun t ↦
      iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t ⬝ᵥ
          ((-M t) *ᵥ iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t) +
        iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
          ((-derivWithin M (Set.Icc a b) t) *ᵥ
            iteratedDerivWithin (j.1 - 1) h (Set.Icc a b) t)) (Set.Icc a b) := hT2a.add hT2b
  have hsub := intervalIntegral.integral_sub (μ := volume) (hT1.intervalIntegrable_of_Icc hab.le)
    (hT2ab.intervalIntegrable_of_Icc hab.le)
  rw [intervalIntegral.integral_congr hneg, hsub, sub_eq_zero] at hint
  exact hint

private lemma reduce_single_term {k n : ℕ} {a b : ℝ} (hab : a < b) :
    ∀ (d : ℕ) (i j : Fin (k + 1)), i.1 ≤ j.1 → j.1 - i.1 = d →
      ∀ (M : ℝ → Matrix (Fin n) (Fin n) ℝ), ContDiffOn ℝ ∞ M (Set.Icc a b) →
      ∃ (D : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
        (E : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ r, ContDiffOn ℝ ∞ (D r) (Set.Icc a b)) ∧ (∀ r, ContDiffOn ℝ ∞ (E r) (Set.Icc a b)) ∧
        ((j.1 < k ∨ i.1 < j.1) → D ⟨k, Nat.lt_succ_self k⟩ = 0) ∧
        ((i.1 = k ∧ j.1 = k) → D ⟨k, Nat.lt_succ_self k⟩ = M) ∧
        ∀ (h : ℝ → Fin n → ℝ), ContDiffOn ℝ k h (Set.Icc a b) → IsVanishingJetOn k a b h →
          ∫ t in a..b, iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
              (M t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t) =
            ∫ t in a..b, tridiagExpr a b D E h t := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro i j hij hd M hM
      by_cases hgap0 : j.1 = i.1
      · obtain rfl : i = j := Fin.ext hgap0.symm
        refine ⟨fun r ↦ if r = i then M else 0, fun _ ↦ 0,
          fun r ↦ by dsimp only; split_ifs <;> [exact hM; exact contDiffOn_const],
          fun _ ↦ contDiffOn_const, fun hlt ↦ ?_, fun heq ↦ ?_, fun h _ _ ↦ ?_⟩
        · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := fun hc ↦ by
            rw [Fin.ext_iff] at hc; dsimp at hc; rcases hlt with h1 | h2 <;> omega
          simp [hne]
        · simp [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i from Fin.ext heq.1.symm]
        · refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [tridiagExpr, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
            Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
      · by_cases hgap1 : j.1 = i.1 + 1
        · let i' : Fin k := ⟨i.1, by omega⟩
          refine ⟨fun _ ↦ 0, fun r ↦ if r = i' then M else 0, fun _ ↦ contDiffOn_const,
            fun r ↦ by dsimp only; split_ifs <;> [exact hM; exact contDiffOn_const],
            fun _ ↦ rfl, fun heq ↦ by omega, fun h _ _ ↦ ?_⟩
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [tridiagExpr, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
            Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single i' (fun r _ hr ↦ by simp [hr]) (by simp)]; simp [i', hgap1]
        · have hij2 : i.1 + 2 ≤ j.1 := by omega
          let i1 : Fin (k + 1) := ⟨i.1 + 1, by have := j.2; omega⟩
          let j1 : Fin (k + 1) := ⟨j.1 - 1, by have := j.2; omega⟩
          have hM' : ContDiffOn ℝ ∞ (derivWithin M (Set.Icc a b)) (Set.Icc a b) :=
            hM.derivWithin (uniqueDiffOn_Icc hab) (by simp)
          obtain ⟨D1, E1, hD1s, hE1s, hD1k, _, hI1⟩ := ih (j1.1 - i1.1)
            (by dsimp [i1, j1]; omega) i1 j1 (by dsimp [i1, j1]; omega) rfl (-M) hM.neg
          obtain ⟨D2, E2, hD2s, hE2s, hD2k, _, hI2⟩ := ih (j1.1 - i.1)
            (by dsimp [j1]; omega) i j1 (by dsimp [j1]; omega) rfl (-derivWithin M (Set.Icc a b))
            hM'.neg
          have hj1k : j1.1 < k := by dsimp [j1]; have := j.2; omega
          refine ⟨fun r ↦ D1 r + D2 r, fun r ↦ E1 r + E2 r,
            fun r ↦ (hD1s r).add (hD2s r), fun r ↦ (hE1s r).add (hE2s r),
            fun _ ↦ by simp [hD1k (Or.inl hj1k), hD2k (Or.inl hj1k)],
            fun heq ↦ by omega, fun h hh hv ↦ ?_⟩
          have hcontA := continuousOn_quadTerm_ibp hab (-M) hM.neg i1.1 j1.1
            (by dsimp [i1]; have := j.2; omega) (by dsimp [j1]; have := j.2; omega) hh
          have hcontB := continuousOn_quadTerm_ibp hab (-derivWithin M (Set.Icc a b)) hM'.neg
            i.1 j1.1 (by have := j.2; omega) (by dsimp [j1]; have := j.2; omega) hh
          have h1 := hI1 h hh hv; have h2 := hI2 h hh hv
          simp only [Pi.neg_apply] at hcontA hcontB h1 h2
          rw [ibp_single_term hab i j hij2 hM hh hv,
            intervalIntegral.integral_add (hcontA.intervalIntegrable_of_Icc hab.le)
              (hcontB.intervalIntegrable_of_Icc hab.le), h1, h2,
            ← intervalIntegral.integral_add
              ((continuousOn_tridiagExpr hab hD1s hE1s hh).intervalIntegrable_of_Icc hab.le)
              ((continuousOn_tridiagExpr hab hD2s hE2s hh).intervalIntegrable_of_Icc hab.le)]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [tridiagExpr, Pi.add_apply, Matrix.add_mulVec, dotProduct_add,
            Finset.sum_add_distrib]; ring

/-- Integration-by-parts reduction of any smooth `k`-th order quadratic functional with
symmetric positive definite top coefficient `Q_{kk}(t)` on `C^k` curves with vanishing `(k - 1)`-jet
to the tridiagonal form `L.quadFunctional`. -/
theorem exists_tridiagonal_eq_generalQuadFunctional {k n : ℕ} (a b : ℝ) (hab : a < b)
    (hk : 1 ≤ k) (Q : Fin (k + 1) → Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ_smooth : ∀ i j, ContDiffOn ℝ ∞ (Q i j) (Set.Icc a b))
    (hQ_symm : ∀ t ∈ Set.Icc a b, (Q ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t).IsSymm)
    (hQ_pos : ∀ t ∈ Set.Icc a b, (Q ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    ∃ L : QuadraticLagrangian k n, L.a = a ∧ L.b = b ∧
      ∀ h : ℝ → Fin n → ℝ, ContDiffOn ℝ k h (Set.Icc a b) → IsVanishingJetOn k a b h →
        L.quadFunctional h = generalQuadFunctional a b Q h := by
  classical
  let top : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hred : ∀ i j : Fin (k + 1),
      ∃ (D : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
        (E : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ r, ContDiffOn ℝ ∞ (D r) (Set.Icc a b)) ∧ (∀ r, ContDiffOn ℝ ∞ (E r) (Set.Icc a b)) ∧
        (D top = if i = top ∧ j = top then Q i j else 0) ∧
        (∀ h, ContDiffOn ℝ k h (Set.Icc a b) → IsVanishingJetOn k a b h →
          (if i.1 ≤ j.1 then ∫ t in a..b,
              iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
                (Q i j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t) else 0) =
            ∫ t in a..b, tridiagExpr a b D E h t) := fun i j ↦ by
    by_cases hij : i.1 ≤ j.1
    · obtain ⟨D, E, hDs, hEs, hDk, hDtop, hI⟩ :=
        reduce_single_term hab (j.1 - i.1) i j hij rfl (Q i j) (hQ_smooth i j)
      refine ⟨D, E, hDs, hEs, ?_, fun h hh hv ↦ by simp [hij, hI h hh hv]⟩
      by_cases htop : i = top ∧ j = top
      · rcases htop with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]; exact hDtop ⟨rfl, rfl⟩
      · have hlt : j.1 < k ∨ i.1 < j.1 := by
          by_cases hj : j.1 = k
          · right; have := i.2; exact lt_of_le_of_ne (by omega)
              fun hi ↦ htop ⟨Fin.ext (hi.trans hj), Fin.ext hj⟩
          · left; exact lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) hj
        simp only [htop, ↓reduceIte]; exact hDk hlt
    · have hntop : ¬ (i = top ∧ j = top) := fun ⟨hi, hj⟩ ↦ hij (by
        have := congrArg Fin.val hi; have := congrArg Fin.val hj; omega)
      exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
        by simp [hntop], fun h _ _ ↦ by simp [hij, tridiagExpr]⟩
  choose D E hDs hEs hDtop hI using hred
  let Dtot : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun r t ↦ ∑ i, ∑ j, D i j r t
  let Etot : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ := fun r t ↦ ∑ i, ∑ j, E i j r t
  have hDtot_s : ∀ r, ContDiffOn ℝ ∞ (Dtot r) (Set.Icc a b) :=
    fun r ↦ ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ hDs i j r
  have hEtot_s : ∀ r, ContDiffOn ℝ ∞ (Etot r) (Set.Icc a b) :=
    fun r ↦ ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ hEs i j r
  have hDtot_top : ∀ t, Dtot top t = Q top top t := fun t ↦ by
    have hterm : ∀ i j : Fin (k + 1),
        D i j top t = if i = top ∧ j = top then Q top top t else 0 := fun i j ↦ by
      have h0 := congrFun (hDtop i j) t
      by_cases htop : i = top ∧ j = top
      · rcases htop with ⟨rfl, rfl⟩; simpa using h0
      · simp only [htop, ↓reduceIte, Pi.zero_apply] at h0; simp only [htop, ↓reduceIte, h0]
    simp [Dtot, hterm, ite_and]
  let diag : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun r t ↦ Dtot r t + (Dtot r t)ᵀ
  let L : QuadraticLagrangian k n :=
    { a := a, b := b, hab := hab, hk := hk, diagCoeff := diag, offCoeff := Etot,
      diagCoeff_smooth := fun r ↦ (hDtot_s r).add (contDiffOn_matrix_transpose (hDtot_s r)),
      offCoeff_smooth := hEtot_s,
      diagCoeff_isSymm := fun r t _ ↦ by
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm],
      top_posDef := fun t ht ↦ by
        have hsym : (Q top top t)ᵀ = Q top top t := (hQ_symm t ht).eq
        have heq : diag top t = Q top top t + Q top top t := by simp only [diag, hDtot_top t, hsym]
        rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = top from rfl, heq]
        exact (hQ_pos t ht).add (hQ_pos t ht) }
  refine ⟨L, rfl, rfl, fun h hh hv ↦ ?_⟩
  have hquad_eq : L.quadFunctional h = ∫ t in a..b, tridiagExpr a b Dtot Etot h t := by
    rw [L.quadFunctional_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [QuadraticLagrangian.integrand_def, tridiagExpr, L, diag]
    have hsum : ∑ r : Fin (k + 1), iteratedDerivWithin r.1 h (Set.Icc a b) t ⬝ᵥ
          ((Dtot r t + (Dtot r t)ᵀ) *ᵥ iteratedDerivWithin r.1 h (Set.Icc a b) t) =
        2 * ∑ r : Fin (k + 1), iteratedDerivWithin r.1 h (Set.Icc a b) t ⬝ᵥ
          (Dtot r t *ᵥ iteratedDerivWithin r.1 h (Set.Icc a b) t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hT := dotProduct_mulVec_transpose_eq (Dtot r t)
        (iteratedDerivWithin r.1 h (Set.Icc a b) t) (iteratedDerivWithin r.1 h (Set.Icc a b) t)
      rw [Matrix.add_mulVec, dotProduct_add, ← hT]; ring
    rw [hsum]; ring
  have hL_int : ∀ i j : Fin (k + 1), IntervalIntegrable (fun t ↦
      if i.1 ≤ j.1 then iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (Q i j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t) else 0) volume a b := fun i j ↦ by
    by_cases hij : i.1 ≤ j.1
    · simpa [hij] using (continuousOn_quadTerm_ibp hab (Q i j) (hQ_smooth i j) i.1 j.1
        (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) hh).intervalIntegrable_of_Icc hab.le
    · simp [hij, intervalIntegrable_const]
  have hR_int : ∀ i j : Fin (k + 1), IntervalIntegrable (tridiagExpr a b (D i j) (E i j) h)
      volume a b := fun i j ↦
    (continuousOn_tridiagExpr hab (hDs i j) (hEs i j) hh).intervalIntegrable_of_Icc hab.le
  have hpt : tridiagExpr a b Dtot Etot h =
      fun t ↦ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), tridiagExpr a b (D i j) (E i j) h t := by
    ext t
    simp only [tridiagExpr, Dtot, Etot, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_add_distrib]
    have hsw : ∀ {ι} [Fintype ι] (f : Fin (k + 1) → Fin (k + 1) → ι → ℝ),
        (∑ r, ∑ i, ∑ j, f i j r) = ∑ i, ∑ j, ∑ r, f i j r := fun f ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsw (fun i j r ↦ iteratedDerivWithin r.1 h (Set.Icc a b) t ⬝ᵥ
        (D i j r t *ᵥ iteratedDerivWithin r.1 h (Set.Icc a b) t)),
      hsw (fun i j r ↦ iteratedDerivWithin r.1 h (Set.Icc a b) t ⬝ᵥ
        (E i j r t *ᵥ iteratedDerivWithin (r.1 + 1) h (Set.Icc a b) t))]
  rw [hquad_eq, hpt, generalQuadFunctional_def]; dsimp only
  rw [intervalIntegral_sum (fun i _ ↦ intervalIntegrable_sum_fun fun j _ ↦ hR_int i j),
    intervalIntegral_sum (fun i _ ↦ intervalIntegrable_sum_fun fun j _ ↦ hL_int i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_sum fun j _ ↦ hR_int i j, intervalIntegral_sum fun j _ ↦ hL_int i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq := (hI i j h hh hv).symm
  by_cases hij : i.1 ≤ j.1
  · simpa only [Fin.val_fin_le, hij, ite_true] using heq
  · simpa only [Fin.val_fin_le, hij, ite_false, intervalIntegral.integral_zero] using heq

end TridiagonalReduction

section OneDimDiagonalReduction

/-- Vanishing `(k - 1)`-jet condition at `a` and `b` for a scalar function `h : ℝ → ℝ`. -/
def IsVanishingJetOnOneDim (k : ℕ) (a b : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0 ∧
    iteratedDerivWithin j h (Set.Icc a b) b = 0

/-- Unfolded definition of `IsVanishingJetOnOneDim`. -/
lemma isVanishingJetOnOneDim_def (k : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    IsVanishingJetOnOneDim k a b h ↔ ∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0 ∧
      iteratedDerivWithin j h (Set.Icc a b) b = 0 := Iff.rfl

/-- Characterization of `IsVanishingJetOnOneDim`. -/
@[simp]
lemma isVanishingJetOnOneDim_iff (k : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    IsVanishingJetOnOneDim k a b h ↔ ∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0 ∧
      iteratedDerivWithin j h (Set.Icc a b) b = 0 := Iff.rfl

private noncomputable def constFin1CLE : ℝ ≃L[ℝ] (Fin 1 → ℝ) where
  toFun x _ := x
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_id
  continuous_invFun := continuous_apply 0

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

/-- Compatibility between `IsVanishingJetOn` for `(fun τ _ ↦ h τ)` and `IsVanishingJetOnOneDim`. -/
lemma isVanishingJetOn_constFin1_iff (k : ℕ) {a b : ℝ} (hab : a < b) (h : ℝ → ℝ) :
    IsVanishingJetOn k a b (fun τ (_ : Fin 1) ↦ h τ) ↔ IsVanishingJetOnOneDim k a b h := by
  have ha := Set.left_mem_Icc.mpr hab.le
  have hb := Set.right_mem_Icc.mpr hab.le
  have hs := uniqueDiffOn_Icc hab
  simp only [isVanishingJetOn_iff, isVanishingJetOnOneDim_iff]
  refine ⟨fun hv j hj ↦ ?_, fun hv j hj ↦ ?_⟩
  · have hja := congrFun (hv j hj).1 0
    have hjb := congrFun (hv j hj).2 0
    rw [iteratedDerivWithin_constFin1 h hs j ha] at hja
    rw [iteratedDerivWithin_constFin1 h hs j hb] at hjb
    exact ⟨hja, hjb⟩
  · rw [iteratedDerivWithin_constFin1 h hs j ha, iteratedDerivWithin_constFin1 h hs j hb]
    exact ⟨funext fun _ ↦ (hv j hj).1, funext fun _ ↦ (hv j hj).2⟩

/-- Embed a 1D diagonal quadratic Lagrangian `∑_{i=0}^k P_i(t) (h^(i))²` with `P_k(t) > 0`
into `QuadraticLagrangian k 1` (with `diagCoeff i t = 2 * P_i(t)` and `offCoeff = 0`). -/
noncomputable def oneDimQuadraticLagrangian {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) :
    QuadraticLagrangian k 1 :=
  QuadraticLagrangian.mkOfEntries a b hab hk
    (fun i t ↦ Matrix.of fun _ _ ↦ 2 * P i t) (fun _ _ ↦ Matrix.of fun _ _ ↦ 0)
    (fun i _ _ ↦ contDiffOn_const.mul (hP_smooth i)) (fun _ _ _ ↦ contDiffOn_const)
    (fun _ _ _ ↦ by ext i j; fin_cases i; fin_cases j; rfl)
    (fun t ht ↦ by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      have hpos : 0 < 2 * P ⟨k, Nat.lt_succ_self k⟩ t := mul_pos two_pos (hP_pos t ht)
      have hdot : star x ⬝ᵥ
          ((Matrix.of fun (_ _ : Fin 1) ↦ 2 * P ⟨k, Nat.lt_succ_self k⟩ t) *ᵥ x) =
          (2 * P ⟨k, Nat.lt_succ_self k⟩ t) * (x 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec]; ring
      rw [hdot]
      exact mul_pos hpos (sq_pos_of_ne_zero hx0))

/-- Left endpoint of `oneDimQuadraticLagrangian`. -/
@[simp]
lemma oneDimQuadraticLagrangian_a {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).a = a :=
  QuadraticLagrangian.mkOfEntries_a _ _ _ _ _ _ _ _ _ _

/-- Right endpoint of `oneDimQuadraticLagrangian`. -/
@[simp]
lemma oneDimQuadraticLagrangian_b {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).b = b :=
  QuadraticLagrangian.mkOfEntries_b _ _ _ _ _ _ _ _ _ _

/-- Diagonal coefficients of `oneDimQuadraticLagrangian`. -/
@[simp]
lemma oneDimQuadraticLagrangian_diagCoeff {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).diagCoeff =
      fun i t ↦ Matrix.of fun _ _ ↦ 2 * P i t :=
  QuadraticLagrangian.mkOfEntries_diagCoeff _ _ _ _ _ _ _ _ _ _

/-- Superdiagonal coefficients of `oneDimQuadraticLagrangian`. -/
@[simp]
lemma oneDimQuadraticLagrangian_offCoeff {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).offCoeff =
      fun _ _ ↦ Matrix.of fun _ _ ↦ (0 : ℝ) :=
  QuadraticLagrangian.mkOfEntries_offCoeff _ _ _ _ _ _ _ _ _ _

/-- Evaluation of `(oneDimQuadraticLagrangian ...).quadFunctional` on `(fun τ _ ↦ h τ)`. -/
theorem quadFunctional_oneDimQuadraticLagrangian {k : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (P : Fin (k + 1) → ℝ → ℝ) (hP_smooth : ∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b))
    (hP_pos : ∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) (h : ℝ → ℝ) :
    (oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos).quadFunctional
        (fun τ (_ : Fin 1) ↦ h τ) =
      ∫ t in a..b, ∑ i : Fin (k + 1),
        P i t * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2 := by
  let L := oneDimQuadraticLagrangian a b hab hk P hP_smooth hP_pos
  have ha : L.a = a := oneDimQuadraticLagrangian_a a b hab hk P hP_smooth hP_pos
  have hb : L.b = b := oneDimQuadraticLagrangian_b a b hab hk P hP_smooth hP_pos
  rw [L.quadFunctional_def, ha, hb]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab.le] at ht
  simp only [QuadraticLagrangian.integrand_def, ha, hb, L, oneDimQuadraticLagrangian_diagCoeff,
    oneDimQuadraticLagrangian_offCoeff]
  have hoff : ∀ i : Fin k, iteratedDerivWithin i.1 (fun τ (_ : Fin 1) ↦ h τ) (Set.Icc a b) t ⬝ᵥ
      ((Matrix.of fun _ _ ↦ (0 : ℝ)) *ᵥ
        iteratedDerivWithin (i.1 + 1) (fun τ (_ : Fin 1) ↦ h τ) (Set.Icc a b) t) = 0 :=
    fun i ↦ by simp [dotProduct, Matrix.mulVec]
  simp_rw [hoff, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) i.1 ht]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton]; ring

/-- General 1D `k`-th order quadratic functional
`∫_a^b ∑_{0 ≤ i ≤ j ≤ k} Q_{ij}(t) h^(i)(t) h^(j)(t) dt`. -/
noncomputable def generalQuadFunctionalOneDim {k : ℕ} (a b : ℝ)
    (Q : Fin (k + 1) → Fin (k + 1) → ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
    if i.1 ≤ j.1 then
      Q i j t * iteratedDerivWithin i.1 h (Set.Icc a b) t *
        iteratedDerivWithin j.1 h (Set.Icc a b) t
    else 0

/-- Unfolded definition of `generalQuadFunctionalOneDim`. -/
lemma generalQuadFunctionalOneDim_def {k : ℕ} (a b : ℝ)
    (Q : Fin (k + 1) → Fin (k + 1) → ℝ → ℝ) (h : ℝ → ℝ) :
    generalQuadFunctionalOneDim a b Q h =
      ∫ t in a..b, ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if i.1 ≤ j.1 then
          Q i j t * iteratedDerivWithin i.1 h (Set.Icc a b) t *
            iteratedDerivWithin j.1 h (Set.Icc a b) t
        else 0 := by rfl

private lemma ibp_oneDim_offDiag {k : ℕ} {a b : ℝ} (hab : a < b) (i : Fin k)
    {M : ℝ → ℝ} (hM : ContDiffOn ℝ ∞ M (Set.Icc a b))
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b)) (hv : IsVanishingJetOnOneDim k a b h) :
    ∫ t in a..b, M t * iteratedDerivWithin i.1 h (Set.Icc a b) t *
        iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t =
      ∫ t in a..b, (-(1 / 2 : ℝ) * derivWithin M (Set.Icc a b) t) *
        (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2 := by
  let u := iteratedDerivWithin i.1 h (Set.Icc a b)
  let u' := iteratedDerivWithin (i.1 + 1) h (Set.Icc a b)
  let M' := derivWithin M (Set.Icc a b)
  have hM' : ContDiffOn ℝ ∞ M' (Set.Icc a b) := hM.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hu_c : ContinuousOn u (Set.Icc a b) :=
    hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr i.2.le) (uniqueDiffOn_Icc hab)
  have hu'_c : ContinuousOn u' (Set.Icc a b) :=
    hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr i.2) (uniqueDiffOn_Icc hab)
  have hF : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * M τ * (u τ) ^ 2)
      ((1 / 2 : ℝ) * M' t * (u t) ^ 2 + M t * u t * u' t) (Set.Icc a b) t := fun t ht ↦ by
    have hMd := ((hM t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hud : HasDerivWithinAt u (u' t) (Set.Icc a b) t :=
      hasDerivWithinAt_iteratedDerivWithin hab (hh.of_le (Nat.cast_le.mpr i.2)) ht
    have hsq : HasDerivWithinAt (fun τ ↦ (u τ) ^ 2) (2 * u t * u' t) (Set.Icc a b) t :=
      ((hud.fun_mul hud).congr (fun τ _ ↦ pow_two (u τ))
        (pow_two (u t))).congr_deriv (by ring)
    have hprod := ((hMd.const_mul (1 / 2 : ℝ)).mul hsq)
    refine hprod.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * M' t * (u t) ^ 2 + M t * u t * u' t)
      (Set.Icc a b) :=
    ((continuousOn_const.mul hM'.continuousOn).mul (hu_c.pow 2)).add
      ((hM.continuousOn.mul hu_c).mul hu'_c)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hab.le hF hcont
  simp only [u, (hv i.1 i.2).1, (hv i.1 i.2).2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_self] at hint
  have h1c : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * M' t * (u t) ^ 2) (Set.Icc a b) :=
    (continuousOn_const.mul hM'.continuousOn).mul (hu_c.pow 2)
  have h2c : ContinuousOn (fun t ↦ M t * u t * u' t) (Set.Icc a b) :=
    (hM.continuousOn.mul hu_c).mul hu'_c
  rw [intervalIntegral.integral_add (h1c.intervalIntegrable_of_Icc hab.le)
    (h2c.intervalIntegrable_of_Icc hab.le), add_eq_zero_iff_eq_neg'] at hint
  rw [hint, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Diagonal integration-by-parts reduction in 1D (§3, Eq. (3.1)):
every smooth `k`-th order 1D quadratic functional with `Q_{kk}(t) > 0` on `C^k` functions with
vanishing `(k - 1)`-jet equals a purely diagonal functional `∫_a^b ∑_{l=0}^k P_l(t) (h^(l))² dt`
with smooth `P_l` and `P_k(t) > 0`. -/
theorem exists_diagonal_eq_generalQuadFunctional_oneDim {k : ℕ} (a b : ℝ) (hab : a < b)
    (hk : 1 ≤ k) (Q : Fin (k + 1) → Fin (k + 1) → ℝ → ℝ)
    (hQ_smooth : ∀ i j, ContDiffOn ℝ ∞ (Q i j) (Set.Icc a b))
    (hQ_pos : ∀ t ∈ Set.Icc a b, 0 < Q ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t) :
    ∃ P : Fin (k + 1) → ℝ → ℝ, (∀ i, ContDiffOn ℝ ∞ (P i) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, 0 < P ⟨k, Nat.lt_succ_self k⟩ t) ∧
      ∀ h : ℝ → ℝ, ContDiffOn ℝ k h (Set.Icc a b) → IsVanishingJetOnOneDim k a b h →
        (∫ t in a..b, ∑ i : Fin (k + 1),
          P i t * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) =
          generalQuadFunctionalOneDim a b Q h := by
  let Qmat : Fin (k + 1) → Fin (k + 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun i j t _ _ ↦ Q i j t
  have hQmat_sm : ∀ i j, ContDiffOn ℝ ∞ (Qmat i j) (Set.Icc a b) :=
    fun i j ↦ contDiffOn_matrix_iff.2 fun _ _ ↦ hQ_smooth i j
  have hQmat_symm : ∀ t ∈ Set.Icc a b,
      (Qmat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t).IsSymm := fun _ _ ↦ by
    ext i j; fin_cases i; fin_cases j; rfl
  have hQmat_pos : ∀ t ∈ Set.Icc a b,
      (Qmat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t).PosDef := fun t ht ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hdot : star x ⬝ᵥ (Qmat ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t *ᵥ x) =
        Q ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t * (x 0) ^ 2 := by
      simp [Qmat, dotProduct, Matrix.mulVec]; ring
    rw [hdot]; exact mul_pos (hQ_pos t ht) (sq_pos_of_ne_zero hx0)
  obtain ⟨L, ha, hb, hred⟩ :=
    exists_tridiagonal_eq_generalQuadFunctional a b hab hk Qmat hQmat_sm hQmat_symm hQmat_pos
  let P : Fin (k + 1) → ℝ → ℝ := fun i t ↦
    (1 / 2 : ℝ) * L.diagCoeff i t 0 0 -
      if hlt : i.1 < k then
        (1 / 2 : ℝ) * derivWithin (fun τ ↦ L.offCoeff ⟨i.1, hlt⟩ τ 0 0) (Set.Icc a b) t
      else 0
  refine ⟨P, fun i ↦ ?_, fun t ht ↦ ?_, fun h hh hv ↦ ?_⟩
  · have hD : ContDiffOn ℝ ∞ (fun t ↦ (1 / 2 : ℝ) * L.diagCoeff i t 0 0) (Set.Icc a b) :=
      contDiffOn_const.mul (ha ▸ hb ▸ L.diagCoeff_entry_contDiffOn i 0 0)
    by_cases hlt : i.1 < k
    · have hE : ContDiffOn ℝ ∞
          (derivWithin (fun τ ↦ L.offCoeff ⟨i.1, hlt⟩ τ 0 0) (Set.Icc a b)) (Set.Icc a b) :=
        (ha ▸ hb ▸ L.offCoeff_entry_contDiffOn ⟨i.1, hlt⟩ 0 0).derivWithin
          (uniqueDiffOn_Icc hab) (by simp)
      simpa only [P, hlt, ↓reduceDIte] using hD.sub (contDiffOn_const.mul hE)
    · simpa only [P, hlt, ↓reduceDIte, sub_zero] using hD
  · have htL : t ∈ Set.Icc L.a L.b := ha.symm ▸ hb.symm ▸ ht
    have hpd := (L.top_posDef t htL).dotProduct_mulVec_pos
      (x := fun _ : Fin 1 ↦ (1 : ℝ)) (fun h0 ↦ one_ne_zero (congrFun h0 0))
    have hval : star (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
        (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *ᵥ fun _ ↦ 1) =
        L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t 0 0 := by
      simp [dotProduct, Matrix.mulVec]
    rw [hval] at hpd
    have hnot : ¬ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 < k := Nat.lt_irrefl k
    simpa only [P, hnot, ↓reduceDIte, sub_zero] using mul_pos (by norm_num) hpd
  · have hh' : ContDiffOn ℝ k (fun τ (_ : Fin 1) ↦ h τ) (Set.Icc a b) :=
      contDiffOn_pi.2 fun _ ↦ hh
    have hv' : IsVanishingJetOn k a b (fun τ (_ : Fin 1) ↦ h τ) :=
      (isVanishingJetOn_constFin1_iff k hab h).2 hv
    have hgen : generalQuadFunctional a b Qmat (fun τ _ ↦ h τ) =
        generalQuadFunctionalOneDim a b Q h := by
      rw [generalQuadFunctional_def, generalQuadFunctionalOneDim_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab.le] at ht
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) i.1 ht,
          iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) j.1 ht]
        simp only [Qmat, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton]; ring
      · rfl
    have hLquad := hred (fun τ _ ↦ h τ) hh' hv'
    rw [hgen] at hLquad; rw [← hLquad, L.quadFunctional_def, ha, hb]
    have hdiag_cont : ∀ i : Fin (k + 1), ContinuousOn (fun t ↦
        (1 / 2 : ℝ) * L.diagCoeff i t 0 0 * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2)
        (Set.Icc a b) := fun i ↦
      (continuousOn_const.mul (ha ▸ hb ▸ L.diagCoeff_entry_contDiffOn i 0 0).continuousOn).mul
        ((hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.lt_succ_iff.1 i.2))
          (uniqueDiffOn_Icc hab)).pow 2)
    have hoff_cont : ∀ i : Fin k, ContinuousOn (fun t ↦
        L.offCoeff i t 0 0 * iteratedDerivWithin i.1 h (Set.Icc a b) t *
          iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t) (Set.Icc a b) := fun i ↦
      ((ha ▸ hb ▸ L.offCoeff_entry_contDiffOn i 0 0).continuousOn.mul
        (hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr i.2.le)
          (uniqueDiffOn_Icc hab))).mul
        (hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr i.2) (uniqueDiffOn_Icc hab))
    have hoff_corr_sm : ∀ i : Fin k, ContDiffOn ℝ ∞
        (derivWithin (fun τ ↦ L.offCoeff i τ 0 0) (Set.Icc a b)) (Set.Icc a b) := fun i ↦
      (ha ▸ hb ▸ L.offCoeff_entry_contDiffOn i 0 0).derivWithin (uniqueDiffOn_Icc hab) (by simp)
    have hoff_corr_cont : ∀ i : Fin k, ContinuousOn (fun t ↦
        (-(1 / 2 : ℝ) * derivWithin (fun τ ↦ L.offCoeff i τ 0 0) (Set.Icc a b) t) *
          (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) (Set.Icc a b) := fun i ↦
      (continuousOn_const.mul (hoff_corr_sm i).continuousOn).mul
        ((hh.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr i.2.le)
          (uniqueDiffOn_Icc hab)).pow 2)
    have hL_rew : (∫ t in a..b, L.integrand (fun τ _ ↦ h τ) t) =
        (∑ i : Fin (k + 1), ∫ t in a..b, (1 / 2 : ℝ) * L.diagCoeff i t 0 0 *
          (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) +
        (∑ i : Fin k, ∫ t in a..b, L.offCoeff i t 0 0 *
          iteratedDerivWithin i.1 h (Set.Icc a b) t *
          iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t) := by
      have hcongr : Set.EqOn (L.integrand (fun τ _ ↦ h τ)) (fun t ↦
          (∑ i : Fin (k + 1), (1 / 2 : ℝ) * L.diagCoeff i t 0 0 *
            (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) +
          (∑ i : Fin k, L.offCoeff i t 0 0 *
            iteratedDerivWithin i.1 h (Set.Icc a b) t *
            iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t)) (Set.uIcc a b) := fun t ht ↦ by
        rw [Set.uIcc_of_le hab.le] at ht
        simp only [L.integrand_def, ha, hb, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) i.1 ht]
          simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
            Fin.isValue, Finset.sum_singleton]; ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) i.1 ht,
            iteratedDerivWithin_constFin1 h (uniqueDiffOn_Icc hab) (i.1 + 1) ht]
          simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
            Fin.isValue, Finset.sum_singleton]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
        (intervalIntegrable_sum_fun fun i _ ↦ (hdiag_cont i).intervalIntegrable_of_Icc hab.le)
        (intervalIntegrable_sum_fun fun i _ ↦ (hoff_cont i).intervalIntegrable_of_Icc hab.le),
        intervalIntegral_sum (fun i _ ↦ (hdiag_cont i).intervalIntegrable_of_Icc hab.le),
        intervalIntegral_sum (fun i _ ↦ (hoff_cont i).intervalIntegrable_of_Icc hab.le)]
    have hoff_eq : (∑ i : Fin k, ∫ t in a..b, L.offCoeff i t 0 0 *
          iteratedDerivWithin i.1 h (Set.Icc a b) t *
          iteratedDerivWithin (i.1 + 1) h (Set.Icc a b) t) =
        ∑ i : Fin k, ∫ t in a..b,
          (-(1 / 2 : ℝ) * derivWithin (fun τ ↦ L.offCoeff i τ 0 0) (Set.Icc a b) t) *
            (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦
        ibp_oneDim_offDiag hab i (ha ▸ hb ▸ L.offCoeff_entry_contDiffOn i 0 0) hh hv
    have hP_rew : (∫ t in a..b, ∑ i : Fin (k + 1),
          P i t * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) =
        (∑ i : Fin (k + 1), ∫ t in a..b, (1 / 2 : ℝ) * L.diagCoeff i t 0 0 *
          (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) +
        (∑ i : Fin k, ∫ t in a..b,
          (-(1 / 2 : ℝ) * derivWithin (fun τ ↦ L.offCoeff i τ 0 0) (Set.Icc a b) t) *
            (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) := by
      have hsum_pt : (fun t ↦ ∑ i : Fin (k + 1),
            P i t * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) =
          fun t ↦ (∑ i : Fin (k + 1), (1 / 2 : ℝ) * L.diagCoeff i t 0 0 *
              (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) +
            (∑ i : Fin k,
              (-(1 / 2 : ℝ) * derivWithin (fun τ ↦ L.offCoeff i τ 0 0) (Set.Icc a b) t) *
                (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2) := by
        ext t
        have hsub : ∀ i : Fin k, P i.castSucc t * (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2 =
            (1 / 2 : ℝ) * L.diagCoeff i.castSucc t 0 0 *
                (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2 +
              (-(1 / 2 : ℝ) * derivWithin (fun τ ↦ L.offCoeff i τ 0 0) (Set.Icc a b) t) *
                (iteratedDerivWithin i.1 h (Set.Icc a b) t) ^ 2 := fun i ↦ by
          dsimp only [P]
          simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
          ring
        have hlast : P (Fin.last k) t * (iteratedDerivWithin k h (Set.Icc a b) t) ^ 2 =
            (1 / 2 : ℝ) * L.diagCoeff (Fin.last k) t 0 0 *
              (iteratedDerivWithin k h (Set.Icc a b) t) ^ 2 := by
          dsimp only [P]
          simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, sub_zero]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, hsub, hlast, Finset.sum_add_distrib]
        ring
      rw [hsum_pt, intervalIntegral.integral_add
        (intervalIntegrable_sum_fun fun i _ ↦ (hdiag_cont i).intervalIntegrable_of_Icc hab.le)
        (intervalIntegrable_sum_fun fun i _ ↦ (hoff_corr_cont i).intervalIntegrable_of_Icc hab.le),
        intervalIntegral_sum (fun i _ ↦ (hdiag_cont i).intervalIntegrable_of_Icc hab.le),
        intervalIntegral_sum (fun i _ ↦ (hoff_corr_cont i).intervalIntegrable_of_Icc hab.le)]
    rw [hL_rew, hoff_eq, hP_rew]

end OneDimDiagonalReduction

end Papers.arxiv_1510_02762
