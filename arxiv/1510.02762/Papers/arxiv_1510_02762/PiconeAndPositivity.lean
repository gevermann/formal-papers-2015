module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_02762.IntegrationByParts
public import Papers.arxiv_1510_02762.LegendreJetMatrix

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conjugate Points, Generalized Picone Identity, and Positivity in Any Dimension

Formalizes §4.1 of `arXiv:1510.02762v1` (lines 715–822):
- Sub-Wronskian `QuadraticLagrangian.subWronskian`, conjugate points
  `QuadraticLagrangian.IsConjugateToLeft` and `QuadraticLagrangian.IsConjugatePoint`, and their
  equivalence `isConjugateToLeft_iff_isConjugatePoint` (Definition 4.1, Lemma 4.2), together with
  existence of a vertical Jacobi basis `exists_vertical_jacobi_basis`.
- Symmetry of `Yᵀ Z` and `Z Y⁻¹` (`legendreYMatrix_transpose_mul_legendreZMatrix_sub` and
  `legendreZMatrix_mul_inv_isSymm`, Lemma 4.4 and Corollary 4.5).
- Generalized Picone identity (`generalizedPiconeIdentity` and
  `generalizedPiconeIdentity_legendre_zeroing`, Theorem 4.6, Eq. (4.4)).
- Positivity in any dimension (`positivity_any_dimension`, Theorem 4.3)
  via the generalized Picone identity and boundary asymptotics at `t → L.a⁺`, plus the corollary
  `positivity_generalQuadFunctional` for general smooth `k`-th order quadratic functionals.

## Source correspondence (`main.tex`)

- §4.1 (Definition 4.1, Lemma 4.2, L715–734): `legendreYMatrix`, `legendreZMatrix`, `subWronskian`,
  `IsConjugateToLeft`, `IsConjugatePoint`, `isConjugateToLeft_iff_isConjugatePoint`,
  `exists_vertical_jacobi_basis`.
- §4.1 (Lemma 4.4, Corollary 4.5, L761–770): `legendreYMatrix_transpose_mul_legendreZMatrix_sub`,
  `legendreZMatrix_mul_inv_isSymm`.
- §4.1 (Theorem 4.6, Eq. (4.4), L774–804): `generalizedPiconeIdentity`,
  `generalizedPiconeIdentity_legendre_zeroing`.
- §4.1 (Theorem 4.3, L738–741, L806–821): `positivity_any_dimension`,
  `positivity_generalQuadFunctional`.
-/

public section

namespace Papers.arxiv_1510_02762

open Filter MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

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

private lemma continuousOn_sum {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_of_entries {p q α : Type*} {l : Filter α}
    {A : α → Matrix p q ℝ} {B : Matrix p q ℝ}
    (h : ∀ i j, Tendsto (fun t ↦ A t i j) l (𝓝 (B i j))) : Tendsto A l (𝓝 B) :=
  tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 (h i)

private lemma continuousOn_matrix_mulVec {p q : Type*} [Fintype q]
    {A : ℝ → Matrix p q ℝ} {v : ℝ → q → ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ A t *ᵥ v t) s := by
  rw [continuousOn_pi]; intro i
  exact continuousOn_sum Finset.univ fun j _ ↦
    ((continuousOn_pi.1 (continuousOn_pi.1 hA i) j)).mul ((continuousOn_pi.1 hv) j)

private lemma continuousOn_dotProduct {p : Type*} [Fintype p]
    {u v : ℝ → p → ℝ} {s : Set ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ u t ⬝ᵥ v t) s :=
  continuousOn_sum Finset.univ fun i _ ↦
    (continuousOn_pi.1 hu i).mul (continuousOn_pi.1 hv i)

private lemma hasDerivWithinAt_pi_iff {ι : Type*}
    {v : ℝ → ι → ℝ} {v' : ι → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt v v' s t ↔ ∀ i, HasDerivWithinAt (fun τ ↦ v τ i) (v' i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ v' = ContinuousLinearMap.pi
      (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v' i)) := by ext; simp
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

private lemma hasDerivWithinAt_matrix_mul {p q r : Type*} [Finite p] [Fintype q] [Finite r]
    {A : ℝ → Matrix p q ℝ} {A' : Matrix p q ℝ} {B : ℝ → Matrix q r ℝ} {B' : Matrix q r ℝ}
    {s : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' s t) (hB : HasDerivWithinAt B B' s t) :
    HasDerivWithinAt (fun τ ↦ A τ * B τ) (A' * B t + A t * B') s t := by
  rw [hasDerivWithinAt_matrix_iff]; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  simpa only [Finset.sum_add_distrib] using HasDerivWithinAt.fun_sum fun l _ ↦
    (hasDerivWithinAt_matrix_iff.1 hA i l).fun_mul (hasDerivWithinAt_matrix_iff.1 hB l j)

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
  simpa only [dotProduct, Finset.sum_add_distrib] using HasDerivWithinAt.fun_sum fun i _ ↦
    (hasDerivWithinAt_pi_iff.1 hu i).fun_mul (hasDerivWithinAt_pi_iff.1 hv i)

private lemma dotProduct_mulVec_transpose_eq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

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

private lemma iteratedDerivWithin_Icc_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a c b : ℝ} (hac : a < c) (hcb : c ≤ b) (j : ℕ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (j : ℕ) g (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a c) :
    iteratedDerivWithin j g (Set.Icc a c) x = iteratedDerivWithin j g (Set.Icc a b) x := by
  induction j generalizing x with
  | zero => simp only [iteratedDerivWithin_zero]
  | succ j ih =>
      have hg' : ContDiffOn ℝ (j : ℕ) g (Set.Icc a b) := hg.of_le (Nat.cast_le.2 (by omega))
      have heq : Set.EqOn (iteratedDerivWithin j g (Set.Icc a c))
          (iteratedDerivWithin j g (Set.Icc a b)) (Set.Icc a c) := fun _ hτ ↦ ih hg' hτ
      have hd := (hasDerivWithinAt_iteratedDerivWithin (lt_of_lt_of_le hac hcb) hg
        (Set.Icc_subset_Icc_right hcb hx)).mono (Set.Icc_subset_Icc_right hcb)
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hx),
        hd.derivWithin (uniqueDiffOn_Icc hac x hx), iteratedDerivWithin_succ]

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ContinuousOn f' (Set.Icc a b)) : ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ ((hf t (Set.mem_Icc_of_Ioo ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (hf'.intervalIntegrable_of_Icc hab)

private lemma isConst_on_Icc_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc ht.1
    (fun x hx ↦ (hf x (Set.Icc_subset_Icc_right ht.2 hx)).mono
      (Set.Icc_subset_Icc_right ht.2)) continuousOn_const
  rw [intervalIntegral.integral_zero] at hint; exact sub_eq_zero.1 hint.symm

private lemma continuousAt_matrix_inv {p : Type*} [Fintype p] [DecidableEq p]
    {M₀ : Matrix p p ℝ} (hM₀ : IsUnit M₀) : ContinuousAt (fun A : Matrix p p ℝ ↦ A⁻¹) M₀ := by
  have hdet : M₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hM₀).ne_zero
  rw [show (fun A : Matrix p p ℝ ↦ A⁻¹) = fun A ↦ A.det⁻¹ • A.adjugate from
    funext fun A ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv]]
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ hdet).smul
    (Continuous.matrix_adjugate continuous_id).continuousAt

private lemma isSymm_mul_inv_of_symplectic {p : Type*} [Fintype p] [DecidableEq p]
    {Y Z : Matrix p p ℝ} (hsym : Yᵀ * Z - Zᵀ * Y = 0) (hY : IsUnit Y) : (Z * Y⁻¹).IsSymm := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hY
  have hdetT : IsUnit Yᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc Yᵀ⁻¹ * Zᵀ = (Yᵀ⁻¹ * Zᵀ) * (Y * Y⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = Yᵀ⁻¹ * (Zᵀ * Y) * Y⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Yᵀ⁻¹ * (Yᵀ * Z) * Y⁻¹ := by rw [sub_eq_zero.1 hsym]
    _ = (Yᵀ⁻¹ * Yᵀ) * (Z * Y⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Z * Y⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]

private lemma isJacobiSolOn_sum_smul {k n : ℕ} {ι : Type*} [Fintype ι]
    (L : QuadraticLagrangian k n) (h : ι → ℝ → Fin n → ℝ) (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (c : ι → ℝ) : L.IsJacobiSolOn (fun τ ↦ ∑ q : ι, c q • h q τ) := by
  classical
  have hs : ∀ s : Finset ι, L.IsJacobiSolOn (∑ q ∈ s, c q • h q) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using L.isJacobiSolOn_zero
    | insert q s hq ih => rw [Finset.sum_insert hq]; exact ((hsol q).smul L (c q)).add L ih
  simpa only [show (fun τ ↦ ∑ q : ι, c q • h q τ) = ∑ q : ι, c q • h q from by
    ext τ r; simp [Finset.sum_apply]] using hs Finset.univ

private lemma iteratedDerivWithin_sum_smul {k n : ℕ} {ι : Type*} [Fintype ι]
    (L : QuadraticLagrangian k n) (h : ι → ℝ → Fin n → ℝ) {m : ℕ}
    (hh : ∀ q, ContDiffOn ℝ m (h q) (Set.Icc L.a L.b)) (c : ι → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    iteratedDerivWithin m (fun τ ↦ ∑ q : ι, c q • h q τ) (Set.Icc L.a L.b) t =
      ∑ q : ι, c q • iteratedDerivWithin m (h q) (Set.Icc L.a L.b) t := by
  rw [iteratedDerivWithin_fun_sum ht L.uniqueDiffOn fun q _ ↦
    ((hh q).const_smul (c q)).contDiffWithinAt ht]
  exact Finset.sum_congr rfl fun q _ ↦
    iteratedDerivWithin_const_smul ht L.uniqueDiffOn (c q) ((hh q) t ht)

private lemma legendreY_sum_smul {k n : ℕ} {ι : Type*} [Fintype ι]
    (L : QuadraticLagrangian k n) (h : ι → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ k (h q) (Set.Icc L.a L.b)) (c : ι → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreY (fun τ ↦ ∑ q : ι, c q • h q τ) t = ∑ q : ι, c q • L.legendreY (h q) t := by
  ext ⟨p, r⟩
  have hl := iteratedDerivWithin_sum_smul L h
    (fun q ↦ (hh q).of_le (by exact_mod_cast p.2.le)) c ht
  simp only [QuadraticLagrangian.legendreY_apply, Finset.sum_apply, hl, Pi.smul_apply]

private lemma legendreZ_sum_smul {k n : ℕ} {ι : Type*} [Fintype ι]
    (L : QuadraticLagrangian k n) (h : ι → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b)) (c : ι → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.legendreZ (fun τ ↦ ∑ q : ι, c q • h q τ) t = ∑ q : ι, c q • L.legendreZ (h q) t := by
  have hg : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (fun τ ↦ ∑ q : ι, c q • h q τ) (Set.Icc L.a L.b) :=
    ContDiffOn.sum fun q _ ↦ (hh q).const_smul (c q)
  ext ⟨p, r⟩; rw [Finset.sum_apply, congrFun (L.legendreZ_eq_sum_legendreZCoeff hg p ht) r]
  have hstep : ∀ m : Fin (2 * k),
      iteratedDerivWithin m.1 (fun τ ↦ ∑ q : ι, c q • h q τ) (Set.Icc L.a L.b) t =
        ∑ q : ι, c q • iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b) t := fun m ↦
    iteratedDerivWithin_sum_smul L h (fun q ↦ (hh q).of_le (by exact_mod_cast m.2.le)) c ht
  simp_rw [hstep, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq := congrFun (L.legendreZ_eq_sum_legendreZCoeff (hh q) p ht) r
  simp only [Finset.sum_apply] at hq; simp [smul_eq_mul, ← Finset.mul_sum, hq]

private lemma eqOn_zero_of_integral_eq_zero_of_nonneg {c b : ℝ} (hcb : c < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc c b))
    (hnn : ∀ t ∈ Set.Icc c b, 0 ≤ f t) (hint : ∫ t in c..b, f t = 0) :
    ∀ t ∈ Set.Icc c b, f t = 0 := by
  intro t ht; by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.1 (hf t ht) (f t / 2) (half_pos hpos)
  let u := max c (t - δ / 2); let v := min b (t + δ / 2)
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    exact ⟨⟨hcb, by linarith [ht.2, hδ]⟩, ⟨by linarith [ht.1, hδ], by linarith⟩⟩
  have hcu : c ≤ u := le_max_left _ _; have hvb : v ≤ b := min_le_left _ _
  have hle : ∀ x ∈ Set.Icc u v, f t / 2 ≤ f x := fun x hx ↦ by
    have h1 : |x - t| < δ := abs_lt.2
      ⟨by linarith [(le_max_right c (t - δ / 2)).trans hx.1],
       by linarith [hx.2.trans (min_le_right b (t + δ / 2))]⟩
    have hft := abs_lt.1
      (by simpa [Real.dist_eq] using hdist ⟨hcu.trans hx.1, hx.2.trans hvb⟩ h1)
    linarith
  have hI : ∀ {x y : ℝ}, c ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y :=
    fun hcx hxy hyb ↦ (hf.mono (Set.Icc_subset_Icc hcx hyb)).intervalIntegrable_of_Icc hxy
  have h0uv : (v - u) * (f t / 2) ≤ ∫ x in u..v, f x := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) huv.le
      intervalIntegrable_const (hI hcu huv.le hvb) hle
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [mul_pos (sub_pos.2 huv) (half_pos hpos),
    intervalIntegral.integral_nonneg (μ := volume) hcu
      fun x hx ↦ hnn x ⟨hx.1, hx.2.trans (huv.le.trans hvb)⟩,
    intervalIntegral.integral_nonneg (μ := volume) hvb
      fun x hx ↦ hnn x ⟨(hcu.trans huv.le).trans hx.1, hx.2⟩,
    intervalIntegral.integral_add_adjacent_intervals
      (hI le_rfl hcu (huv.le.trans hvb)) (hI hcu huv.le hvb),
    intervalIntegral.integral_add_adjacent_intervals
      (hI le_rfl (hcu.trans huv.le) hvb) (hI (hcu.trans huv.le) hvb le_rfl)]

end Helpers

section SubWronskianAndConjugatePoints

variable {k n : ℕ}

/-- Matrix `Y(t)` whose `q`-th column is `L.legendreY (h q) t` (`0..k-1` derivatives). -/
noncomputable def QuadraticLagrangian.legendreYMatrix (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := Matrix.of fun p q ↦ L.legendreY (h q) t p

/-- Unfolded formula for `QuadraticLagrangian.legendreYMatrix`. -/
lemma QuadraticLagrangian.legendreYMatrix_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.legendreYMatrix h t = Matrix.of fun p q ↦ L.legendreY (h q) t p := by rfl

/-- Entrywise evaluation of `QuadraticLagrangian.legendreYMatrix`. -/
@[simp]
lemma QuadraticLagrangian.legendreYMatrix_apply (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) (p q : Fin k × Fin n) :
    L.legendreYMatrix h t p q = L.legendreY (h q) t p := by rfl

/-- `C^∞` smoothness of `L.legendreYMatrix h` on `[L.a, L.b]` when each `h q` is `C^∞`. -/
lemma QuadraticLagrangian.contDiffOn_legendreYMatrix (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ∞ (h q) (Set.Icc L.a L.b)) :
    ContDiffOn ℝ ∞ (L.legendreYMatrix h) (Set.Icc L.a L.b) := by
  rw [contDiffOn_matrix_iff]; rintro ⟨p, c⟩ q
  have hp : ContDiffOn ℝ ∞ (iteratedDerivWithin p.1 (h q) (Set.Icc L.a L.b)) (Set.Icc L.a L.b) :=
    contDiffOn_infty.2 fun _ ↦ contDiffOn_iteratedDerivWithin_of_add L.uniqueDiffOn
      ((hh q).of_le (WithTop.coe_le_coe.2 le_top))
  refine (contDiffOn_pi.1 hp c).congr fun t _ ↦ ?_
  rw [QuadraticLagrangian.legendreYMatrix_apply, QuadraticLagrangian.legendreY_apply]

/-- Matrix `Z(t)` whose `q`-th column is `L.legendreZ (h q) t`. -/
noncomputable def QuadraticLagrangian.legendreZMatrix (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := Matrix.of fun p q ↦ L.legendreZ (h q) t p

/-- Unfolded formula for `QuadraticLagrangian.legendreZMatrix`. -/
lemma QuadraticLagrangian.legendreZMatrix_def (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.legendreZMatrix h t = Matrix.of fun p q ↦ L.legendreZ (h q) t p := by rfl

/-- Entrywise evaluation of `QuadraticLagrangian.legendreZMatrix`. -/
@[simp]
lemma QuadraticLagrangian.legendreZMatrix_apply (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (t : ℝ) (p q : Fin k × Fin n) :
    L.legendreZMatrix h t p q = L.legendreZ (h q) t p := by rfl

/-- `C^∞` smoothness of `L.legendreZMatrix h` on `[L.a, L.b]` when each `h q` is `C^∞`. -/
lemma QuadraticLagrangian.contDiffOn_legendreZMatrix (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ∞ (h q) (Set.Icc L.a L.b)) :
    ContDiffOn ℝ ∞ (L.legendreZMatrix h) (Set.Icc L.a L.b) := by
  rw [contDiffOn_matrix_iff]; rintro ⟨p, c⟩ q
  have h2k : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h q) (Set.Icc L.a L.b) :=
    (hh q).of_le (WithTop.coe_le_coe.2 le_top)
  have hiter : ∀ m : Fin (2 * k), ContDiffOn ℝ ∞
      (iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b)) (Set.Icc L.a L.b) := fun _ ↦
    contDiffOn_infty.2 fun _ ↦ contDiffOn_iteratedDerivWithin_of_add L.uniqueDiffOn
      ((hh q).of_le (WithTop.coe_le_coe.2 le_top))
  have hsum : ContDiffOn ℝ ∞ (fun t ↦ ∑ m : Fin (2 * k), ∑ d : Fin n,
      L.legendreZCoeff p m t c d * iteratedDerivWithin m.1 (h q) (Set.Icc L.a L.b) t d)
      (Set.Icc L.a L.b) := ContDiffOn.sum fun m _ ↦ ContDiffOn.sum fun d _ ↦
    (contDiffOn_matrix_iff.1 (L.contDiffOn_legendreZCoeff p m) c d).mul
      (contDiffOn_pi.1 (hiter m) d)
  refine hsum.congr fun t ht ↦ ?_
  simpa [QuadraticLagrangian.legendreZMatrix_apply, Finset.sum_apply,
    Matrix.mulVec, dotProduct] using congrFun (L.legendreZ_eq_sum_legendreZCoeff h2k p ht) c

/-- Sub-Wronskian `W[h₁, ..., h_{kn}](t)` built from derivatives of order `0..k-1`. -/
noncomputable def QuadraticLagrangian.subWronskian (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (Matrix.of fun (i j : Fin (k * n)) ↦ L.legendreY (h i) t (finProdFinEquiv.symm j)).det

/-- Unfolded formula for `QuadraticLagrangian.subWronskian`. -/
lemma QuadraticLagrangian.subWronskian_def (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.subWronskian h t = (Matrix.of fun (i j : Fin (k * n)) ↦
      L.legendreY (h i) t (finProdFinEquiv.symm j)).det := by rfl

/-- `L.subWronskian h t` equals the determinant of `L.legendreYMatrix (h ∘ finProdFinEquiv) t`. -/
lemma QuadraticLagrangian.subWronskian_eq_det_legendreYMatrix (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.subWronskian h t = (L.legendreYMatrix (h ∘ finProdFinEquiv) t).det := by
  have heq : (Matrix.of fun (i j : Fin (k * n)) ↦ L.legendreY (h i) t (finProdFinEquiv.symm j)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (L.legendreYMatrix (h ∘ finProdFinEquiv) t)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, QuadraticLagrangian.legendreYMatrix_apply, Function.comp_apply,
      Equiv.apply_symm_apply]
  rw [QuadraticLagrangian.subWronskian_def, heq, Matrix.det_reindex_self, Matrix.det_transpose]

/-- Vanishing of `L.subWronskian h t` is equivalent to non-invertibility of `L.legendreYMatrix`. -/
lemma QuadraticLagrangian.subWronskian_eq_zero_iff_not_isUnit_legendreYMatrix
    (L : QuadraticLagrangian k n) (h : Fin (k * n) → ℝ → Fin n → ℝ) (t : ℝ) :
    L.subWronskian h t = 0 ↔ ¬ IsUnit (L.legendreYMatrix (h ∘ finProdFinEquiv) t) := by
  rw [L.subWronskian_eq_det_legendreYMatrix, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]

/-- A point `tStar ∈ (L.a, L.b]` is conjugate to `L.a` with respect to `h` if
`L.subWronskian h tStar = 0`. -/
def QuadraticLagrangian.IsConjugateToLeft (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (tStar : ℝ) : Prop :=
  tStar ∈ Set.Ioc L.a L.b ∧ L.subWronskian h tStar = 0

/-- Unfolded definition of `QuadraticLagrangian.IsConjugateToLeft`. -/
lemma QuadraticLagrangian.isConjugateToLeft_def (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (tStar : ℝ) :
    L.IsConjugateToLeft h tStar ↔ tStar ∈ Set.Ioc L.a L.b ∧ L.subWronskian h tStar = 0 := Iff.rfl

/-- Characterization of `QuadraticLagrangian.IsConjugateToLeft`. -/
@[simp]
lemma QuadraticLagrangian.isConjugateToLeft_iff (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (tStar : ℝ) :
    L.IsConjugateToLeft h tStar ↔ tStar ∈ Set.Ioc L.a L.b ∧ L.subWronskian h tStar = 0 := Iff.rfl

/-- A point `tStar ∈ (L.a, L.b]` is conjugate to `L.a` if there exists a nontrivial Jacobi
solution `g` vanishing up to order `k - 1` at `L.a` and at `tStar`. -/
def QuadraticLagrangian.IsConjugatePoint (L : QuadraticLagrangian k n) (tStar : ℝ) : Prop :=
  tStar ∈ Set.Ioc L.a L.b ∧ ∃ g : ℝ → Fin n → ℝ, L.IsJacobiSolOn g ∧
    (∃ t ∈ Set.Icc L.a L.b, g t ≠ 0) ∧
    (∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) L.a = 0) ∧
    (∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) tStar = 0)

/-- Unfolded definition of `QuadraticLagrangian.IsConjugatePoint`. -/
lemma QuadraticLagrangian.isConjugatePoint_def (L : QuadraticLagrangian k n) (tStar : ℝ) :
    L.IsConjugatePoint tStar ↔ tStar ∈ Set.Ioc L.a L.b ∧ ∃ g : ℝ → Fin n → ℝ,
      L.IsJacobiSolOn g ∧ (∃ t ∈ Set.Icc L.a L.b, g t ≠ 0) ∧
      (∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) L.a = 0) ∧
      (∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) tStar = 0) := Iff.rfl

/-- Characterization of `QuadraticLagrangian.IsConjugatePoint`. -/
@[simp]
lemma QuadraticLagrangian.isConjugatePoint_iff (L : QuadraticLagrangian k n) (tStar : ℝ) :
    L.IsConjugatePoint tStar ↔ tStar ∈ Set.Ioc L.a L.b ∧ ∃ g : ℝ → Fin n → ℝ,
      L.IsJacobiSolOn g ∧ (∃ t ∈ Set.Icc L.a L.b, g t ≠ 0) ∧
      (∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) L.a = 0) ∧
      (∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) tStar = 0) := Iff.rfl

/-- Characterization of `L.IsConjugatePoint tStar` using `IsVanishingJetOn k L.a tStar g`. -/
theorem QuadraticLagrangian.isConjugatePoint_iff_isVanishingJetOn
    (L : QuadraticLagrangian k n) (tStar : ℝ) :
    L.IsConjugatePoint tStar ↔ tStar ∈ Set.Ioc L.a L.b ∧ ∃ g : ℝ → Fin n → ℝ,
      L.IsJacobiSolOn g ∧ (∃ t ∈ Set.Icc L.a L.b, g t ≠ 0) ∧
      IsVanishingJetOn k L.a tStar g := by
  refine and_congr_right fun htStar ↦ exists_congr fun g ↦
    and_congr_right fun hsol ↦ and_congr_right fun _ ↦ ?_
  have hsm : ContDiffOn ℝ (k : ℕ) g (Set.Icc L.a L.b) :=
    (hsol.contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have ha := Set.left_mem_Icc.mpr htStar.1.le; have ht := Set.right_mem_Icc.mpr htStar.1.le
  have heq : ∀ j < k, ∀ x ∈ Set.Icc L.a tStar, iteratedDerivWithin j g (Set.Icc L.a tStar) x =
      iteratedDerivWithin j g (Set.Icc L.a L.b) x := fun j hj _ hx ↦
    iteratedDerivWithin_Icc_subset htStar.1 htStar.2 j (hsm.of_le (Nat.cast_le.2 hj.le)) hx
  rw [isVanishingJetOn_iff]
  exact ⟨fun ⟨h1, h2⟩ j hj ↦ ⟨(heq j hj L.a ha).symm ▸ h1 j hj, (heq j hj tStar ht).symm ▸ h2 j hj⟩,
    fun hv ↦ ⟨fun j hj ↦ (heq j hj L.a ha).symm.trans (hv j hj).1,
      fun j hj ↦ (heq j hj tStar ht).symm.trans (hv j hj).2⟩⟩

private lemma legendreMatrix_mul_jetFrameMatrix_mulVec {k n : ℕ}
    (L : QuadraticLagrangian k n) (h' : (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hh : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (h' q) (Set.Icc L.a L.b))
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) (v : Fin k × Fin n → ℝ) :
    L.legendreMatrix t *ᵥ (L.jetFrameMatrix h' t *ᵥ v) =
      Sum.elim (L.legendreYMatrix h' t *ᵥ v) (L.legendreZMatrix h' t *ᵥ v) := by
  rw [Matrix.mulVec_mulVec]; ext i
  have hcol := fun q ↦ congrFun (L.legendreTransform_eq_legendreMatrix_mulVec (hh q) ht) i
  rcases i with p | p <;>
    · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        L.jetFrameMatrix_def, Matrix.of_apply] at hcol ⊢
      exact Finset.sum_congr rfl fun q _ ↦ by rw [← hcol q]; rfl

/-- For any linearly independent `kn`-tuple `h` of Jacobi solutions vanishing to order `k - 1` at
`L.a`, `L.IsConjugateToLeft h tStar ↔ L.IsConjugatePoint tStar`. -/
theorem QuadraticLagrangian.isConjugateToLeft_iff_isConjugatePoint
    (L : QuadraticLagrangian k n) (h : Fin (k * n) → ℝ → Fin n → ℝ)
    (hsol : ∀ i, L.IsJacobiSolOn (h i))
    (hvan : ∀ i, ∀ j < k, iteratedDerivWithin j (h i) (Set.Icc L.a L.b) L.a = 0)
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc L.a L.b) ↦ h i τ.1))
    (tStar : ℝ) : L.IsConjugateToLeft h tStar ↔ L.IsConjugatePoint tStar := by
  rw [L.isConjugateToLeft_iff, L.isConjugatePoint_iff]
  refine and_congr_right fun htStar ↦ ?_
  have htIcc := Set.Ioc_subset_Icc_self htStar; have haIcc := Set.left_mem_Icc.mpr L.hab.le
  let h' : (Fin k × Fin n) → ℝ → Fin n → ℝ := h ∘ finProdFinEquiv
  have hsol' : ∀ q, L.IsJacobiSolOn (h' q) := fun q ↦ hsol (finProdFinEquiv q)
  have hsm' : ∀ {m : ℕ} (q), ContDiffOn ℝ m (h' q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol' q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hlin' := hlin.comp finProdFinEquiv finProdFinEquiv.injective
  let Y := L.legendreYMatrix h'; let Z := L.legendreZMatrix h'
  have hYa0 : Y L.a = 0 := by
    ext ⟨p, r⟩ q; simp only [Y, QuadraticLagrangian.legendreYMatrix_apply, L.legendreY_apply,
      Matrix.zero_apply]; exact congrFun (hvan (finProdFinEquiv q) p.1 p.2) r
  have hY_mulVec : ∀ (c : Fin k × Fin n → ℝ) (t : ℝ), t ∈ Set.Icc L.a L.b →
      L.legendreY (fun τ ↦ ∑ q, c q • h' q τ) t = Y t *ᵥ c := fun c t ht ↦ by
    rw [legendreY_sum_smul L h' (fun q ↦ hsm' q) c ht]; ext p
    simp [Y, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hZ_mulVec : ∀ (c : Fin k × Fin n → ℝ) (t : ℝ), t ∈ Set.Icc L.a L.b →
      L.legendreZ (fun τ ↦ ∑ q, c q • h' q τ) t = Z t *ᵥ c := fun c t ht ↦ by
    rw [legendreZ_sum_smul L h' (fun q ↦ hsm' q) c ht]; ext p
    simp [Z, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [L.subWronskian_eq_zero_iff_not_isUnit_legendreYMatrix]; constructor
  · intro hnot; rw [← Matrix.mulVec_injective_iff_isUnit] at hnot
    dsimp only [Function.Injective] at hnot; push Not at hnot
    obtain ⟨v₁, v₂, hmv, hvne⟩ := hnot; let c := v₁ - v₂
    have hcmv : Y tStar *ᵥ c = 0 := by dsimp only [c]; rw [Matrix.mulVec_sub, hmv, sub_self]
    refine ⟨fun τ ↦ ∑ q, c q • h' q τ, isJacobiSolOn_sum_smul L h' hsol' c, ?_,
      fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_contra hall; push Not at hall
      have h0 : ∑ q, c q • (fun (τ : Set.Icc L.a L.b) ↦ h' q τ.1) = 0 := by
        ext ⟨τ, hτ⟩ r; simpa [Finset.sum_apply] using congrFun (hall τ hτ) r
      exact (sub_ne_zero.2 hvne) (funext (Fintype.linearIndependent_iff.1 hlin' c h0))
    · ext r; have h0 := congrFun (hY_mulVec c L.a haIcc) (⟨j, hj⟩, r)
      rwa [L.legendreY_apply, hYa0, Matrix.zero_mulVec] at h0
    · ext r; have h0 := congrFun (hY_mulVec c tStar htIcc) (⟨j, hj⟩, r)
      rwa [L.legendreY_apply, hcmv] at h0
  · rintro ⟨g, hg_sol, ⟨t₀, ht₀, hgt₀⟩, hg_a, hg_t⟩
    have hZa_unit : IsUnit (Z L.a) := by
      rw [← Matrix.mulVec_injective_iff_isUnit]; intro v₁ v₂ hmv; let v := v₁ - v₂
      have hv0 : Z L.a *ᵥ v = 0 := by dsimp only [v]; rw [Matrix.mulVec_sub, hmv, sub_self]
      have hcol := (L.linearIndependent_jetFrameMatrix_col_iff_on h' hsol' haIcc).2 hlin'
      have hmul0 : L.legendreMatrix L.a *ᵥ (L.jetFrameMatrix h' L.a *ᵥ v) = 0 := by
        rw [legendreMatrix_mul_jetFrameMatrix_mulVec L h' (fun q ↦ hsm' q) haIcc v]
        change Sum.elim (Y L.a *ᵥ v) (Z L.a *ᵥ v) = 0
        rw [hYa0, Matrix.zero_mulVec, hv0]; ext (i | i) <;> rfl
      have hjet0 := Matrix.mulVec_injective_of_isUnit (L.isUnit_legendreMatrix haIcc)
        (hmul0.trans (Matrix.mulVec_zero _).symm)
      have hsum0 : ∑ q, v q • (L.jetFrameMatrix h' L.a).col q = 0 := by
        ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hjet0 i
      exact sub_eq_zero.1 (funext (Fintype.linearIndependent_iff.1 hcol v hsum0))
    let c : Fin k × Fin n → ℝ := (Z L.a)⁻¹ *ᵥ L.legendreZ g L.a
    have hZc : Z L.a *ᵥ c = L.legendreZ g L.a := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hZa_unit), Matrix.one_mulVec]
    let g₀ : ℝ → Fin n → ℝ := fun τ ↦ ∑ q, c q • h' q τ
    have hg₀_sol : L.IsJacobiSolOn g₀ := isJacobiSolOn_sum_smul L h' hsol' c
    let d : ℝ → Fin n → ℝ := g - g₀
    have hsm_g := hg_sol.contDiffOn_infty L; have hsm_g₀ := hg₀_sol.contDiffOn_infty L
    have h2k : ∀ {f : ℝ → Fin n → ℝ}, ContDiffOn ℝ ∞ f (Set.Icc L.a L.b) →
        ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) f (Set.Icc L.a L.b) :=
      fun hf ↦ hf.of_le (WithTop.coe_le_coe.2 le_top)
    have hd_legY : ∀ t ∈ Set.Icc L.a L.b,
        L.legendreY d t = L.legendreY g t - L.legendreY g₀ t := fun t ht ↦ by
      ext ⟨p, r⟩
      have hsub := iteratedDerivWithin_sub (n := p.1) ht L.uniqueDiffOn
        ((hsm_g.of_le (WithTop.coe_le_coe.2 le_top)) t ht)
        ((hsm_g₀.of_le (WithTop.coe_le_coe.2 le_top)) t ht)
      simpa [d, L.legendreY_apply] using congrFun hsub r
    have hd_legZ : ∀ t ∈ Set.Icc L.a L.b,
        L.legendreZ d t = L.legendreZ g t - L.legendreZ g₀ t := fun t ht ↦ by
      ext ⟨p, r⟩; rw [Pi.sub_apply]
      change L.legendreZ (fun x ↦ g x - g₀ x) t (p, r) =
        L.legendreZ g t (p, r) - L.legendreZ g₀ t (p, r)
      rw [congrFun (L.legendreZ_eq_sum_legendreZCoeff ((h2k hsm_g).sub (h2k hsm_g₀)) p ht) r,
        congrFun (L.legendreZ_eq_sum_legendreZCoeff (h2k hsm_g) p ht) r,
        congrFun (L.legendreZ_eq_sum_legendreZCoeff (h2k hsm_g₀) p ht) r]
      have hsub : ∀ m : Fin (2 * k),
          iteratedDerivWithin m.1 (fun x ↦ g x - g₀ x) (Set.Icc L.a L.b) t =
          iteratedDerivWithin m.1 g (Set.Icc L.a L.b) t -
            iteratedDerivWithin m.1 g₀ (Set.Icc L.a L.b) t := fun m ↦
        iteratedDerivWithin_sub (n := m.1) ht L.uniqueDiffOn
          (((h2k hsm_g) t ht).of_le (Nat.cast_le.2 m.2.le))
          (((h2k hsm_g₀) t ht).of_le (Nat.cast_le.2 m.2.le))
      simp only [hsub, Matrix.mulVec_sub, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    have hdYa : L.legendreY d L.a = 0 := by
      rw [hd_legY L.a haIcc, hY_mulVec c L.a haIcc, hYa0, Matrix.zero_mulVec, sub_zero]
      ext ⟨p, r⟩; simp [L.legendreY_apply, hg_a p.1 p.2]
    have hdZa : L.legendreZ d L.a = 0 := by
      rw [hd_legZ L.a haIcc, hZ_mulVec c L.a haIcc, hZc, sub_self]
    have hd_all : ∀ t ∈ Set.Icc L.a L.b, L.legendreY d t = 0 ∧ L.legendreZ d t = 0 := fun t ht ↦
      ((hg_sol.sub L hg₀_sol).isHamiltonianSolOn L).eq_zero_of_at L haIcc hdYa hdZa ht
    have hc_ne : c ≠ 0 := fun hc0 ↦ hgt₀ (by
      ext r; have hY0 := congrFun (hd_all t₀ ht₀).1 (⟨0, L.hk⟩, r)
      rw [hd_legY t₀ ht₀] at hY0
      simpa [g₀, hc0, L.legendreY_apply, iteratedDerivWithin_zero] using hY0)
    have hYt_mul : Y tStar *ᵥ c = 0 := by
      have hY0 := (hd_all tStar htIcc).1
      rw [hd_legY tStar htIcc, hY_mulVec c tStar htIcc] at hY0
      have hgt0 : L.legendreY g tStar = 0 := by
        ext ⟨p, r⟩; simp [L.legendreY_apply, hg_t p.1 p.2]
      rwa [hgt0, zero_sub, neg_eq_zero] at hY0
    rw [← Matrix.mulVec_injective_iff_isUnit]
    exact fun hinj ↦ hc_ne (hinj (hYt_mul.trans (Matrix.mulVec_zero _).symm))

/-- Existence of a linearly independent `kn`-element vertical basis of Jacobi solutions on
`[L.a, L.b]` whose `(k - 1)`-jets vanish at `t = L.a`. -/
theorem QuadraticLagrangian.exists_vertical_jacobi_basis (L : QuadraticLagrangian k n) :
    ∃ h : Fin (k * n) → ℝ → Fin n → ℝ, (∀ i, L.IsJacobiSolOn (h i)) ∧
      (∀ i, ContDiffOn ℝ ∞ (h i) (Set.Icc L.a L.b)) ∧
      (∀ i, ∀ j < k, iteratedDerivWithin j (h i) (Set.Icc L.a L.b) L.a = 0) ∧
      LinearIndependent ℝ (fun i (τ : Set.Icc L.a L.b) ↦ h i τ.1) := by
  obtain ⟨H, Φ, hJac, hSm, _, hSp, _, hLeg, hVan⟩ := L.exists_symplectic_fundamental_jacobi
  have ha := Set.left_mem_Icc.mpr L.hab.le
  have hΦ_unit : IsUnit (Φ L.a) := by
    rw [Matrix.isUnit_iff_isUnit_det, SymplecticGroup.det_eq_one (hSp L.a)]; exact isUnit_one
  have hΦ_eq : Φ L.a = L.legendreMatrix L.a * L.jetFrameMatrix H L.a := by
    ext i q
    have hcol := congrFun (L.legendreTransform_eq_legendreMatrix_mulVec
      ((hSm q).of_le (WithTop.coe_le_coe.2 le_top)) ha) i
    rw [← hLeg L.a ha q] at hcol
    simpa [QuadraticLagrangian.jetFrameMatrix_def, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using hcol
  have hcol_jet : LinearIndependent ℝ (L.jetFrameMatrix H L.a).col := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmv : L.jetFrameMatrix H L.a *ᵥ c = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hc i
    have hmvΦ : Φ L.a *ᵥ c = 0 := by rw [hΦ_eq, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
    exact congrFun
      (Matrix.mulVec_injective_of_isUnit hΦ_unit (hmvΦ.trans (Matrix.mulVec_zero _).symm))
  have hlin_H := (L.linearIndependent_jetFrameMatrix_col_iff_on H hJac ha).1 hcol_jet
  let e : Fin (k * n) → (Fin k × Fin n) ⊕ (Fin k × Fin n) := Sum.inl ∘ finProdFinEquiv.symm
  exact ⟨fun i ↦ H (e i), fun i ↦ hJac _, fun i ↦ hSm _,
    fun i j hj ↦ hVan (finProdFinEquiv.symm i) j hj,
    hlin_H.comp e (Sum.inl_injective.comp finProdFinEquiv.symm.injective)⟩

end SubWronskianAndConjugatePoints

section SymmetryAndPicone

variable {k n : ℕ}

/-- Symmetry of the canonical symplectic pairing `Yᵀ Z - Zᵀ Y = 0` along a vertical Jacobi
basis. -/
theorem QuadraticLagrangian.legendreYMatrix_transpose_mul_legendreZMatrix_sub
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hvan : ∀ q, ∀ j < k, iteratedDerivWithin j (h q) (Set.Icc L.a L.b) L.a = 0)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    (L.legendreYMatrix h t)ᵀ * L.legendreZMatrix h t -
      (L.legendreZMatrix h t)ᵀ * L.legendreYMatrix h t = 0 := by
  have ha := Set.left_mem_Icc.mpr L.hab.le; ext q₁ q₂
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    QuadraticLagrangian.legendreYMatrix_apply, QuadraticLagrangian.legendreZMatrix_apply,
    Matrix.zero_apply]
  have hpair := ((hsol q₁).isHamiltonianSolOn L).symplectic_pairing_const L
    ((hsol q₂).isHamiltonianSolOn L) ht ha
  have hya : ∀ q, L.legendreY (h q) L.a = 0 :=
    fun q ↦ by ext ⟨p, c⟩; simp [L.legendreY_apply, hvan q p.1 p.2]
  rw [hya q₁, hya q₂, zero_dotProduct, dotProduct_zero, sub_zero] at hpair
  simpa [dotProduct] using hpair

/-- Symmetry of `Z(t) Y(t)⁻¹` when `Y(t)` is invertible. -/
theorem QuadraticLagrangian.legendreZMatrix_mul_inv_isSymm
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hvan : ∀ q, ∀ j < k, iteratedDerivWithin j (h q) (Set.Icc L.a L.b) L.a = 0)
    {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) (hY : IsUnit (L.legendreYMatrix h t)) :
    (L.legendreZMatrix h t * (L.legendreYMatrix h t)⁻¹).IsSymm :=
  isSymm_mul_inv_of_symplectic
    (L.legendreYMatrix_transpose_mul_legendreZMatrix_sub h hsol hvan ht) hY

private lemma picone_deriv_alg {m : Type*} [Fintype m]
    (A B C P : Matrix m m ℝ) (hP : Pᵀ = P) (hB : Bᵀ = B) (y z : m → ℝ) :
    (A *ᵥ y + B *ᵥ z) ⬝ᵥ (P *ᵥ y) +
      y ⬝ᵥ ((C - Aᵀ * P - P * A - P * B * P) *ᵥ y + P *ᵥ (A *ᵥ y + B *ᵥ z)) =
    z ⬝ᵥ (B *ᵥ z) + y ⬝ᵥ (C *ᵥ y) - (z - P *ᵥ y) ⬝ᵥ (B *ᵥ (z - P *ᵥ y)) := by
  have h1 : (A *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ ((Aᵀ * P) *ᵥ y) := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose_eq, Matrix.mulVec_mulVec]
  have h2 : (B *ᵥ z) ⬝ᵥ (P *ᵥ y) = z ⬝ᵥ (B *ᵥ (P *ᵥ y)) := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose_eq, hB]
  have h3 : y ⬝ᵥ (P *ᵥ (A *ᵥ y)) = y ⬝ᵥ ((P * A) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
  have h4 : y ⬝ᵥ (P *ᵥ (B *ᵥ z)) = z ⬝ᵥ (B *ᵥ (P *ᵥ y)) := by
    rw [dotProduct_mulVec_transpose_eq, hP, dotProduct_comm, dotProduct_mulVec_transpose_eq B, hB]
  have h5 : y ⬝ᵥ ((P * B * P) *ᵥ y) = (P *ᵥ y) ⬝ᵥ (B *ᵥ (P *ᵥ y)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose_eq, hP,
      dotProduct_comm, ← Matrix.mulVec_mulVec]
  simp only [add_dotProduct, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    dotProduct_add, dotProduct_sub, sub_dotProduct, h1, h2, h3, h4, h5,
    (dotProduct_comm (P *ᵥ y) (B *ᵥ z)).trans h2]; ring

/-- **Generalized Picone Identity**: for any symplectic solution pair `(Y, Z)` with `IsUnit (Y t)`
and `y' = A(t) y + B(t) z`,
`d/dt (yᵀ Z Y⁻¹ y) = zᵀ B z + yᵀ C y - (z - Z Y⁻¹ y)ᵀ B (z - Z Y⁻¹ y)`. -/
theorem QuadraticLagrangian.generalizedPiconeIdentity (L : QuadraticLagrangian k n)
    {Y Z : ℝ → Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ}
    {y z : ℝ → Fin k × Fin n → ℝ} {S : Set ℝ} {t : ℝ} (ht : t ∈ S)
    (hS : S ⊆ Set.Icc L.a L.b) (hsym : (Y t)ᵀ * Z t - (Z t)ᵀ * Y t = 0) (hYu : IsUnit (Y t))
    (hYd : HasDerivWithinAt Y (L.matA t * Y t + L.matB t * Z t) S t)
    (hZd : HasDerivWithinAt Z (L.matC t * Y t - (L.matA t)ᵀ * Z t) S t)
    (hyd : HasDerivWithinAt y (L.matA t *ᵥ y t + L.matB t *ᵥ z t) S t) :
    HasDerivWithinAt (fun τ ↦ y τ ⬝ᵥ ((Z τ * (Y τ)⁻¹) *ᵥ y τ))
      (z t ⬝ᵥ (L.matB t *ᵥ z t) + y t ⬝ᵥ (L.matC t *ᵥ y t) -
        (z t - (Z t * (Y t)⁻¹) *ᵥ y t) ⬝ᵥ
          (L.matB t *ᵥ (z t - (Z t * (Y t)⁻¹) *ᵥ y t))) S t := by
  let A := L.matA t; let B := L.matB t; let C := L.matC t; let P := Z t * (Y t)⁻¹
  have hPsym : Pᵀ = P := (isSymm_mul_inv_of_symplectic hsym hYu).eq
  have hBsym : Bᵀ = B := (L.matB_isSymm (hS ht)).eq
  have hYY : Y t * (Y t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hYu)
  have hPd : HasDerivWithinAt (fun τ ↦ Z τ * (Y τ)⁻¹) (C - Aᵀ * P - P * A - P * B * P) S t := by
    refine (hasDerivWithinAt_matrix_mul hZd (Matrix.hasDerivWithinAt_inv hYd hYu)).congr_deriv ?_
    calc (C * Y t - Aᵀ * Z t) * (Y t)⁻¹ + Z t * (-(Y t)⁻¹ * (A * Y t + B * Z t) * (Y t)⁻¹)
        = C * (Y t * (Y t)⁻¹) - Aᵀ * P - P * (A * (Y t * (Y t)⁻¹)) - P * B * P := by
          simp only [sub_mul, mul_add, add_mul, Matrix.neg_mul, Matrix.mul_neg, P,
            Matrix.mul_assoc]; abel
      _ = C - Aᵀ * P - P * A - P * B * P := by rw [hYY, Matrix.mul_one, Matrix.mul_one]
  exact (hasDerivWithinAt_dotProduct hyd (hasDerivWithinAt_matrix_mulVec hPd hyd)).congr_deriv
    (picone_deriv_alg A B C P hPsym hBsym (y t) (z t))

private lemma hasDerivWithinAt_legendreYMatrix {k n : ℕ} (L : QuadraticLagrangian k n)
    (h : (Fin k × Fin n) → ℝ → Fin n → ℝ) (hsol : ∀ q, L.IsJacobiSolOn (h q))
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) (hS : S ⊆ Set.Icc L.a L.b) :
    HasDerivWithinAt (L.legendreYMatrix h)
      (L.matA t * L.legendreYMatrix h t + L.matB t * L.legendreZMatrix h t) S t := by
  rw [hasDerivWithinAt_matrix_iff]; intro p q
  have hham := (L.isHamiltonianSolOn_iff _ _).1 ((hsol q).isHamiltonianSolOn L) t (hS ht)
  exact ((hasDerivWithinAt_pi_iff.1 hham.1 p).mono hS).congr_deriv
    (by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])

/-- Generalized Picone identity instantiated on `(L.legendreYMatrix h, L.legendreZMatrix h)` and
the zeroing transform `(L.zeroingY g, L.zeroingZ g)`. -/
theorem QuadraticLagrangian.generalizedPiconeIdentity_legendre_zeroing
    (L : QuadraticLagrangian k n) (h : (Fin k × Fin n) → ℝ → Fin n → ℝ)
    (hsol : ∀ q, L.IsJacobiSolOn (h q))
    (hvan : ∀ q, ∀ j < k, iteratedDerivWithin j (h q) (Set.Icc L.a L.b) L.a = 0)
    {g : ℝ → Fin n → ℝ} (hg : ContDiffOn ℝ k g (Set.Icc L.a L.b))
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) (hS : S ⊆ Set.Icc L.a L.b)
    (hY : IsUnit (L.legendreYMatrix h t)) :
    HasDerivWithinAt
      (fun τ ↦ L.zeroingY g τ ⬝ᵥ
        ((L.legendreZMatrix h τ * (L.legendreYMatrix h τ)⁻¹) *ᵥ L.zeroingY g τ))
      (L.zeroingZ g t ⬝ᵥ (L.matB t *ᵥ L.zeroingZ g t) +
        L.zeroingY g t ⬝ᵥ (L.matC t *ᵥ L.zeroingY g t) -
        (L.zeroingZ g t - (L.legendreZMatrix h t * (L.legendreYMatrix h t)⁻¹) *ᵥ
          L.zeroingY g t) ⬝ᵥ
          (L.matB t *ᵥ (L.zeroingZ g t -
            (L.legendreZMatrix h t * (L.legendreYMatrix h t)⁻¹) *ᵥ L.zeroingY g t))) S t := by
  have hZd : HasDerivWithinAt (L.legendreZMatrix h)
      (L.matC t * L.legendreYMatrix h t - (L.matA t)ᵀ * L.legendreZMatrix h t) S t := by
    rw [hasDerivWithinAt_matrix_iff]; intro p q
    have hham := (L.isHamiltonianSolOn_iff _ _).1 ((hsol q).isHamiltonianSolOn L) t (hS ht)
    exact ((hasDerivWithinAt_pi_iff.1 hham.2 p).mono hS).congr_deriv
      (by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])
  exact L.generalizedPiconeIdentity ht hS
    (L.legendreYMatrix_transpose_mul_legendreZMatrix_sub h hsol hvan (hS ht)) hY
    (hasDerivWithinAt_legendreYMatrix L h hsol ht hS) hZd
    ((L.hasDerivWithinAt_zeroingY hg (hS ht)).mono hS)

end SymmetryAndPicone

section PositivityAnyDimension

variable {k n : ℕ}

/-- Normalized Taylor monomial `(t - a)^N / N!`. -/
noncomputable def taylorMonomial (a : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (t - a) ^ N / (N.factorial : ℝ)

/-- Unfolded formula for `taylorMonomial`. -/
lemma taylorMonomial_def (a : ℝ) (N : ℕ) (t : ℝ) :
    taylorMonomial a N t = (t - a) ^ N / (N.factorial : ℝ) := by rfl

/-- Evaluation of `taylorMonomial`. -/
@[simp]
lemma taylorMonomial_apply (a : ℝ) (N : ℕ) (t : ℝ) :
    taylorMonomial a N t = (t - a) ^ N / (N.factorial : ℝ) := by rfl

/-- `C^∞` smoothness of `taylorMonomial a N`. -/
lemma contDiff_taylorMonomial (a : ℝ) (N : ℕ) : ContDiff ℝ ∞ (taylorMonomial a N) :=
  ((contDiff_id.sub contDiff_const).pow N).div_const (N.factorial : ℝ)

private lemma deriv_taylorMonomial (a : ℝ) (N : ℕ) :
    deriv (taylorMonomial a N) = if N = 0 then 0 else taylorMonomial a (N - 1) := by
  ext t; rcases N with _ | N
  · simp [show taylorMonomial a 0 = fun _ ↦ 1 from funext fun _ ↦ by simp]
  · have hhd : HasDerivAt (taylorMonomial a (N + 1))
        ((↑(N + 1) * (t - a) ^ (N + 1 - 1) * 1) / ↑(N + 1).factorial) t :=
      (((hasDerivAt_id' t).sub_const a).pow (N + 1)).div_const ((N + 1).factorial : ℝ)
    have hfac : ((N + 1).factorial : ℝ) = (N + 1 : ℝ) * (N.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; rfl
    rw [hhd.deriv]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      taylorMonomial_apply, hfac, Nat.cast_add, Nat.cast_one, mul_one]
    field_simp [(by positivity : (N + 1 : ℝ) ≠ 0)]

private lemma iteratedDeriv_taylorMonomial (a : ℝ) (m N : ℕ) :
    iteratedDeriv m (taylorMonomial a N) = if m ≤ N then taylorMonomial a (N - m) else 0 := by
  induction m generalizing N with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      rw [iteratedDeriv_succ', deriv_taylorMonomial]
      rcases N with _ | N
      · ext x; simp [Pi.zero_def]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, ih]
        by_cases hm : m ≤ N <;> simp [hm]

/-- Iterated within-`[a, b]` derivative of `taylorMonomial a N`. -/
lemma iteratedDerivWithin_taylorMonomial {a b : ℝ} (hab : a < b) (m N : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin m (taylorMonomial a N) (Set.Icc a b) t =
      if m ≤ N then taylorMonomial a (N - m) t else 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((contDiff_taylorMonomial a N).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt ht,
    iteratedDeriv_taylorMonomial]; split_ifs <;> rfl

/-- Taylor remainder norm bound on `[a, b]` for `C^m` functions whose derivatives of order
`0..m-1` vanish at `a`. -/
lemma norm_le_const_mul_sub_pow_of_vanish {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {m : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ m f (Set.Icc a b))
    (hvan : ∀ j < m, iteratedDerivWithin j f (Set.Icc a b) a = 0)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin m f (Set.Icc a b) t‖ ≤ C)
    {r : ℕ} (hr : r ≤ m) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖iteratedDerivWithin r f (Set.Icc a b) t‖ ≤ C * (t - a) ^ (m - r) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a (Set.left_mem_Icc.mpr hab.le))
  have hmain : ∀ d ≤ m, ∀ τ ∈ Set.Icc a b,
      ‖iteratedDerivWithin (m - d) f (Set.Icc a b) τ‖ ≤ C * (τ - a) ^ d := by
    intro d; induction d with
    | zero => intro _ τ hτ; simpa using hC τ hτ
    | succ d ih =>
        intro hd τ hτ; let r' := m - (d + 1)
        have hsucc : r' + 1 = m - d := by omega
        have hcont : ContinuousOn (iteratedDerivWithin (r' + 1) f (Set.Icc a b)) (Set.Icc a b) :=
          hf.continuousOn_iteratedDerivWithin (Nat.cast_le.2 (by omega)) (uniqueDiffOn_Icc hab)
        have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hτ.1 (fun σ hσ ↦
          (hasDerivWithinAt_iteratedDerivWithin hab (hf.of_le (Nat.cast_le.2 (by omega)))
            ⟨hσ.1, hσ.2.trans hτ.2⟩).mono (Set.Icc_subset_Icc_right hτ.2))
          (hcont.mono (Set.Icc_subset_Icc_right hτ.2))
        rw [hvan r' (by omega), sub_zero] at hftc
        have hmono : ∫ σ in a..τ, ‖iteratedDerivWithin (r' + 1) f (Set.Icc a b) σ‖ ≤
            C * (τ - a) ^ d * (τ - a) := by
          have hm := intervalIntegral.integral_mono_on (μ := volume) hτ.1
            ((hcont.mono (Set.Icc_subset_Icc_right hτ.2)).norm.intervalIntegrable_of_Icc hτ.1)
            intervalIntegrable_const fun σ hσ ↦ by
              have hih := ih (by omega) σ ⟨hσ.1, hσ.2.trans hτ.2⟩; rw [← hsucc] at hih
              exact hih.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (sub_nonneg.2 hσ.1) (sub_le_sub_right hσ.2 a) d) hC0)
          rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
        rw [← hftc]
        exact (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans
          (hmono.trans_eq (by rw [pow_succ]; ring))
  simpa [Nat.sub_sub_self hr] using hmain (m - r) (Nat.sub_le m r) t ht

private noncomputable def K_mat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun p s ↦ ((k + s.1 - p.1).factorial : ℝ)⁻¹

private lemma iterate_derivative_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) : ∀ p : ℕ,
    (⇑(Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R))^[p] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (⇑(Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R))^[p] (f i)
  | 0 => rfl
  | p + 1 => by simp only [Function.iterate_succ_apply', iterate_derivative_sum s f p, map_sum]

private lemma iterate_derivative_C_mul {R : Type*} [CommRing R] (c : R) (f : Polynomial R) :
    ∀ p : ℕ, (⇑(Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R))^[p] (Polynomial.C c * f) =
      Polynomial.C c * (⇑(Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R))^[p] f
  | 0 => rfl
  | p + 1 => by simp [Function.iterate_succ_apply', iterate_derivative_C_mul c f p]

private lemma iterate_derivative_comp_X_add_C {R : Type*} [CommRing R] (f : Polynomial R)
    (c : R) : ∀ p : ℕ, (⇑(Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R))^[p]
        (f.comp (Polynomial.X + Polynomial.C c)) =
      ((⇑(Polynomial.derivative : Polynomial R →ₗ[R] Polynomial R))^[p] f).comp
        (Polynomial.X + Polynomial.C c)
  | 0 => rfl
  | p + 1 => by
      simp only [Function.iterate_succ_apply', iterate_derivative_comp_X_add_C f c p,
        Polynomial.derivative_comp, map_add, Polynomial.derivative_X, Polynomial.derivative_C,
        add_zero, one_mul]

private lemma isUnit_K_mat (k : ℕ) : IsUnit (K_mat k) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro v₁ v₂ hmv; let v := v₁ - v₂
  have hv0 : K_mat k *ᵥ v = 0 := by dsimp only [v]; rw [Matrix.mulVec_sub, hmv, sub_self]
  let P : Polynomial ℝ :=
    ∑ s : Fin k, Polynomial.C (v s / ((k + s.1).factorial : ℝ)) * Polynomial.X ^ (k + s.1)
  let Q : Polynomial ℝ :=
    ∑ s : Fin k, Polynomial.C (v s / ((k + s.1).factorial : ℝ)) * Polynomial.X ^ s.1
  have hPQ : P = Polynomial.X ^ k * Q := by
    simp only [P, Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_add]; ring
  have heval : ∀ p < k,
      ((⇑(Polynomial.derivative : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ))^[p] P).eval 1 = 0 :=
    fun p hp ↦ by
    have hp0 := congrFun hv0 ⟨p, hp⟩
    simp only [K_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hp0
    simp only [P, iterate_derivative_sum, iterate_derivative_C_mul,
      Polynomial.iterate_derivative_X_pow_eq_smul, Polynomial.smul_eq_C_mul]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, ← hp0]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfac : ((k + s.1).descFactorial p : ℝ) * ((k + s.1 - p).factorial : ℝ) =
        ((k + s.1).factorial : ℝ) := by
      exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm p.factorial,
        Nat.choose_mul_factorial_mul_factorial (by omega)] :
        (k + s.1).descFactorial p * (k + s.1 - p).factorial = (k + s.1).factorial)
    field_simp [(by positivity : ((k + s.1 - p).factorial : ℝ) ≠ 0),
      (by exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne' :
        ((k + s.1).descFactorial p : ℝ) ≠ 0)]
    rw [← hfac]; ring
  have hdvdP : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ k ∣ P := by
    rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]; intro p hp
    have hcoeff := Polynomial.coeff_iterate_derivative (P.comp (Polynomial.X + Polynomial.C 1)) 0
      (k := p)
    simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul, Polynomial.coeff_zero_eq_eval_zero,
      iterate_derivative_comp_X_add_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, heval p hp] at hcoeff
    exact (mul_eq_zero.1 hcoeff.symm).resolve_left (by positivity)
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ k) (Polynomial.X ^ k) := by
    simpa using (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.2 (by norm_num : (1 : ℝ) - 0 ≠ 0))).pow (m := k) (n := k)
  have hQ0 : Q = 0 := by
    by_contra hne
    have hdeg1 : k ≤ Q.natDegree := by
      rw [← show ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ k).natDegree = k by
        simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]]
      exact Polynomial.natDegree_le_of_dvd (hcop.dvd_of_dvd_mul_left (hPQ ▸ hdvdP)) hne
    have hdeg2 : Q.natDegree ≤ k - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro N _
      dsimp only [Q]; rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      exact Finset.sum_eq_zero fun s _ ↦ by have := s.2; simp [show N ≠ s.1 by omega]
    rcases Nat.eq_zero_or_pos k with rfl | _ <;> [simp [Q] at hne; omega]
  refine sub_eq_zero.1 (funext fun s ↦ ?_)
  have hcs := congrArg (fun p : Polynomial ℝ ↦ p.coeff s.1) hQ0
  dsimp only [Q] at hcs; rw [← Polynomial.lcoeff_apply, map_sum] at hcs
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hcs
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by
    simp [show s.1 ≠ s'.1 from fun e ↦ hs' (Fin.ext e.symm)]) (by simp)] at hcs
  simp only [↓reduceIte, mul_one] at hcs
  exact (div_eq_zero_iff.1 hcs).resolve_right (by positivity)

private noncomputable def M₀_mat (k n : ℕ) : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  Matrix.of fun (p, c) (s, d) ↦ if c = d then K_mat k p s else 0

private lemma isUnit_M₀_mat (k n : ℕ) : IsUnit (M₀_mat k n) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro v₁ v₂ hmv; let v := v₁ - v₂
  have hv0 : M₀_mat k n *ᵥ v = 0 := by dsimp only [v]; rw [Matrix.mulVec_sub, hmv, sub_self]
  refine sub_eq_zero.1 (funext fun ⟨s, d⟩ ↦ ?_)
  have hcol : K_mat k *ᵥ (fun s' ↦ v (s', d)) = 0 := by
    ext p; have hp := congrFun hv0 (p, d)
    simp only [M₀_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Pi.zero_apply] at hp ⊢
    have hswap : (∑ x, ∑ y, (if d = y then K_mat k p x else 0) * v (x, y)) =
        ∑ x, K_mat k p x * v (x, d) := Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.sum_eq_single d (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]; simp
    rwa [hswap] at hp
  exact congrFun (Matrix.mulVec_injective_of_isUnit (isUnit_K_mat k)
    (hcol.trans (Matrix.mulVec_zero _).symm)) s

private lemma pow_mul_inv_mul_pow_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) {a b c : ℕ}
    (hbc : b ≤ a + c) (h1 : 1 ≤ a + c - b) : u ^ a * (u ^ b)⁻¹ * u ^ c ≤ u := by
  have heq : u ^ a * (u ^ b)⁻¹ * u ^ c = u ^ (a + c - b) := by
    rw [mul_right_comm, ← pow_add]
    conv_lhs => rw [show a + c = a + c - b + b by omega]
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0.ne'), mul_one]
  exact heq ▸ pow_le_of_le_one hu0.le hu1 (by omega)

private lemma tendsto_zeroingY_quadraticForm_nhdsGT_a (L : QuadraticLagrangian k n)
    (h : Fin (k * n) → ℝ → Fin n → ℝ) (hsol : ∀ i, L.IsJacobiSolOn (h i))
    (hvan : ∀ i, ∀ j < k, iteratedDerivWithin j (h i) (Set.Icc L.a L.b) L.a = 0)
    (hlin : LinearIndependent ℝ (fun i (τ : Set.Icc L.a L.b) ↦ h i τ.1))
    (hunit : ∀ t ∈ Set.Ioc L.a L.b, IsUnit (L.legendreYMatrix (h ∘ finProdFinEquiv) t))
    {g : ℝ → Fin n → ℝ} (hg : ContDiffOn ℝ k g (Set.Icc L.a L.b))
    (hvan_g : IsVanishingJetOn k L.a L.b g) :
    Tendsto (fun t ↦ L.zeroingY g t ⬝ᵥ
      ((L.legendreZMatrix (h ∘ finProdFinEquiv) t *
        (L.legendreYMatrix (h ∘ finProdFinEquiv) t)⁻¹) *ᵥ L.zeroingY g t))
      (𝓝[>] L.a) (𝓝 0) := by
  have ha := Set.left_mem_Icc.mpr L.hab.le
  let h' : (Fin k × Fin n) → ℝ → Fin n → ℝ := h ∘ finProdFinEquiv
  have hsol' : ∀ q, L.IsJacobiSolOn (h' q) := fun q ↦ hsol (finProdFinEquiv q)
  have hsm' : ∀ {m : ℕ} (q), ContDiffOn ℝ m (h' q) (Set.Icc L.a L.b) :=
    fun q ↦ ((hsol' q).contDiffOn_infty L).of_le (WithTop.coe_le_coe.2 le_top)
  have hvan' : ∀ q, ∀ j < k, iteratedDerivWithin j (h' q) (Set.Icc L.a L.b) L.a = 0 :=
    fun q j hj ↦ hvan (finProdFinEquiv q) j hj
  let Y_up : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
    Matrix.of fun (r, d) q ↦ iteratedDerivWithin (k + r.1) (h' q) (Set.Icc L.a L.b) L.a d
  have hYup_unit : IsUnit Y_up := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro v₁ v₂ hmv; let v := v₁ - v₂
    have hv0 : Y_up *ᵥ v = 0 := by dsimp only [v]; rw [Matrix.mulVec_sub, hmv, sub_self]
    have hcol := (L.linearIndependent_jetFrameMatrix_col_iff_on h' hsol' ha).2
      (hlin.comp finProdFinEquiv finProdFinEquiv.injective)
    have hjet0 : L.jetFrameMatrix h' L.a *ᵥ v = 0 := by
      ext (⟨p, c⟩ | ⟨r, d⟩)
      · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        exact Finset.sum_eq_zero fun q _ ↦ by
          simp [L.jetFrameMatrix_def, L.hJet_def, hvan' q p.1 p.2]
      · simpa [Y_up, Matrix.mulVec, dotProduct, L.jetFrameMatrix_def, L.hJet_def] using
          congrFun hv0 (r, d)
    have hsum0 : ∑ q, v q • (L.jetFrameMatrix h' L.a).col q = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hjet0 i
    exact sub_eq_zero.1 (funext (Fintype.linearIndependent_iff.1 hcol v hsum0))
  let U : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := Y_up⁻¹
  have hU_unit : IsUnit U := Matrix.isUnit_nonsing_inv_iff.2 hYup_unit
  have hU_mul : Y_up * U = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hYup_unit)
  let htilde : (Fin k × Fin n) → ℝ → Fin n → ℝ := fun q τ ↦ ∑ q₀, U q₀ q • h' q₀ τ
  have ht_sm2k : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (htilde q) (Set.Icc L.a L.b) := fun q ↦
    ContDiffOn.sum fun q₀ _ ↦ (hsm' q₀).const_smul (U q₀ q)
  have ht_deriv : ∀ q m, m < 2 * k → ∀ t ∈ Set.Icc L.a L.b,
      iteratedDerivWithin m (htilde q) (Set.Icc L.a L.b) t =
        ∑ q₀, U q₀ q • iteratedDerivWithin m (h' q₀) (Set.Icc L.a L.b) t := fun q m _ t ht ↦
    iteratedDerivWithin_sum_smul L h' (fun q₀ ↦ hsm' q₀) (fun q₀ ↦ U q₀ q) ht
  let Y := L.legendreYMatrix h'; let Z := L.legendreZMatrix h'
  let Ytilde := L.legendreYMatrix htilde; let Ztilde := L.legendreZMatrix htilde
  have hYt_eq : ∀ t ∈ Set.Icc L.a L.b, Ytilde t = Y t * U := fun t ht ↦ by
    ext ⟨p, c⟩ q; simp only [Ytilde, Y, QuadraticLagrangian.legendreYMatrix_apply, Matrix.mul_apply]
    simpa [htilde, Finset.sum_apply, mul_comm] using
      congrFun (legendreY_sum_smul L h' (fun q₀ ↦ hsm' q₀) (fun q₀ ↦ U q₀ q) ht) (p, c)
  have hZt_eq : ∀ t ∈ Set.Icc L.a L.b, Ztilde t = Z t * U := fun t ht ↦ by
    ext ⟨p, c⟩ q; simp only [Ztilde, Z, QuadraticLagrangian.legendreZMatrix_apply, Matrix.mul_apply]
    simpa [htilde, Finset.sum_apply, mul_comm] using
      congrFun (legendreZ_sum_smul L h' (fun q₀ ↦ hsm' q₀) (fun q₀ ↦ U q₀ q) ht) (p, c)
  have hZY_eq : ∀ t ∈ Set.Ioc L.a L.b, Ztilde t * (Ytilde t)⁻¹ = Z t * (Y t)⁻¹ := fun t ht ↦ by
    have htIcc := Set.Ioc_subset_Icc_self ht
    have hUdet := (Matrix.isUnit_iff_isUnit_det _).1 hU_unit
    have hinv : (Ytilde t)⁻¹ = U⁻¹ * (Y t)⁻¹ := Matrix.inv_eq_right_inv (by
      rw [hYt_eq t htIcc, Matrix.mul_assoc, ← Matrix.mul_assoc U, Matrix.mul_nonsing_inv _ hUdet,
        Matrix.one_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit t ht))])
    rw [hZt_eq t htIcc, hinv, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      Matrix.mul_nonsing_inv _ hUdet, Matrix.one_mul]
  let D₁ : ℝ → Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
    fun t ↦ Matrix.diagonal fun (p, _) ↦ (t - L.a) ^ (k - p.1)
  let D₂ : ℝ → Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
    fun t ↦ Matrix.diagonal fun (s, _) ↦ (t - L.a) ^ s.1
  let M : ℝ → Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := fun t ↦ Matrix.of fun (p, c) (s, d) ↦
    ((t - L.a) ^ (k - p.1) * (t - L.a) ^ s.1)⁻¹ * Ytilde t (p, c) (s, d)
  let W : ℝ → Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ := fun t ↦ Matrix.of fun (p, c) (s, d) ↦
    (t - L.a) ^ (k - p.1) * ((t - L.a) ^ s.1)⁻¹ * Ztilde t (p, c) (s, d)
  let v : ℝ → Fin k × Fin n → ℝ :=
    fun t (p, c) ↦ ((t - L.a) ^ (k - p.1))⁻¹ * L.zeroingY g t (p, c)
  have hForm : ∀ t ∈ Set.Ioc L.a L.b,
      L.zeroingY g t ⬝ᵥ ((Z t * (Y t)⁻¹) *ᵥ L.zeroingY g t) =
        v t ⬝ᵥ ((W t * (M t)⁻¹) *ᵥ v t) := fun t ht ↦ by
    have hta : t - L.a ≠ 0 := sub_ne_zero.2 ht.1.ne'
    have hd1 : ∀ p : Fin k, (t - L.a) ^ (k - p.1) ≠ 0 := fun _ ↦ pow_ne_zero _ hta
    have hd2 : ∀ s : Fin k, (t - L.a) ^ s.1 ≠ 0 := fun _ ↦ pow_ne_zero _ hta
    have hdet_diag : ∀ {f : Fin k → ℝ}, (∀ p, f p ≠ 0) →
        IsUnit (Matrix.diagonal (fun q : Fin k × Fin n ↦ f q.1)).det := fun hf ↦ by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun q _ ↦ hf q.1)
    have hD1det : IsUnit (D₁ t).det := hdet_diag hd1
    have hD2det : IsUnit (D₂ t).det := hdet_diag hd2
    have hD1_inv : (D₁ t)⁻¹ = Matrix.diagonal fun (p, _) ↦ ((t - L.a) ^ (k - p.1))⁻¹ :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext ⟨p, _⟩
        exact mul_inv_cancel₀ (hd1 p))
    have hYt_fac : Ytilde t = D₁ t * M t * D₂ t := by
      ext ⟨p, c⟩ ⟨s, d⟩
      simp only [D₁, D₂, M, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
      field_simp [hd1 p, hd2 s]
    have hZt_fac : Ztilde t = (D₁ t)⁻¹ * W t * D₂ t := by
      rw [hD1_inv]; ext ⟨p, c⟩ ⟨s, d⟩
      simp only [D₂, W, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
      field_simp [hd1 p, hd2 s]
    have hy_fac : L.zeroingY g t = D₁ t *ᵥ v t := by
      ext ⟨p, c⟩; simp only [D₁, v, Matrix.mulVec_diagonal]; field_simp [hd1 p]
    have hMdet : IsUnit (M t).det := by
      have hYdet : IsUnit (Ytilde t).det := (Matrix.isUnit_iff_isUnit_det _).1
        (hYt_eq t (Set.Ioc_subset_Icc_self ht) ▸ (hunit t ht).mul hU_unit)
      rw [hYt_fac, Matrix.det_mul, Matrix.det_mul] at hYdet
      exact isUnit_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hYdet
    have hYt_inv : (Ytilde t)⁻¹ = (D₂ t)⁻¹ * (M t)⁻¹ * (D₁ t)⁻¹ := Matrix.inv_eq_right_inv (by
      rw [hYt_fac]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (D₂ t),
        Matrix.mul_nonsing_inv _ hD2det, Matrix.one_mul, ← Matrix.mul_assoc (M t),
        Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_nonsing_inv _ hD1det])
    have hZY_fac : Ztilde t * (Ytilde t)⁻¹ = (D₁ t)⁻¹ * W t * (M t)⁻¹ * (D₁ t)⁻¹ := by
      rw [hZt_fac, hYt_inv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (D₂ t),
        Matrix.mul_nonsing_inv _ hD2det, Matrix.one_mul]
    rw [← hZY_eq t ht, hy_fac, hZY_fac, ← Matrix.mulVec_mulVec (D₁ t *ᵥ v t),
      Matrix.mulVec_mulVec (v t) (D₁ t)⁻¹ (D₁ t), Matrix.nonsing_inv_mul _ hD1det,
      Matrix.one_mulVec, Matrix.mul_assoc (D₁ t)⁻¹ (W t) (M t)⁻¹, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose_eq, Matrix.transpose_nonsing_inv, Matrix.diagonal_transpose,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD1det, Matrix.one_mulVec, dotProduct_comm]
  let R : Fin k × Fin n → ℝ → Fin n → ℝ :=
    fun (s, d) ↦ htilde (s, d) - (taylorMonomial L.a (k + s.1) • fun _ ↦ Pi.single d (1 : ℝ))
  have htm : ∀ (s : Fin k) (m : ℕ), ContDiff ℝ m (taylorMonomial L.a (k + s.1)) := fun s _ ↦
    (contDiff_taylorMonomial L.a (k + s.1)).of_le (WithTop.coe_le_coe.2 le_top)
  have hR_sm : ∀ q, ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) (R q) (Set.Icc L.a L.b) := fun ⟨s, d⟩ ↦
    (ht_sm2k (s, d)).sub ((htm s (2 * k)).contDiffOn.smul contDiffOn_const)
  have hmono_d : ∀ (s : Fin k) (d : Fin n) (m : ℕ) {t : ℝ}, t ∈ Set.Icc L.a L.b →
      iteratedDerivWithin m (taylorMonomial L.a (k + s.1) • fun _ ↦ Pi.single d (1 : ℝ))
        (Set.Icc L.a L.b) t = (if m ≤ k + s.1 then taylorMonomial L.a (k + s.1 - m) t else 0) •
          Pi.single d (1 : ℝ) := fun s d m t ht ↦
    (iteratedDerivWithin_smul_const ht L.uniqueDiffOn (htm s m).contDiffWithinAt _).trans
      (by rw [iteratedDerivWithin_taylorMonomial L.hab m (k + s.1) ht])
  have hR_van : ∀ q, ∀ m < 2 * k,
      iteratedDerivWithin m (R q) (Set.Icc L.a L.b) L.a = 0 := fun ⟨s, d⟩ m hm ↦ by
    dsimp only [R]
    rw [iteratedDerivWithin_sub ha L.uniqueDiffOn ((ht_sm2k (s, d)).of_le (Nat.cast_le.2 hm.le)
        L.a ha) ((htm s m).smul contDiff_const).contDiffWithinAt, hmono_d s d m ha]
    by_cases hmk : m < k
    · rw [ht_deriv (s, d) m hm L.a ha]
      simp [hvan' _ m hmk, show m ≤ k + s.1 by omega,
        zero_pow (show 0 < k + s.1 - m by omega).ne']
    · let r : Fin k := ⟨m - k, by omega⟩; have hmr : m = k + r.1 := by dsimp [r]; omega
      have h1 : iteratedDerivWithin m (htilde (s, d)) (Set.Icc L.a L.b) L.a =
          Pi.single d (if r = s then (1 : ℝ) else 0) := by
        ext e; rw [ht_deriv (s, d) m hm L.a ha]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmr]
        have heq := congrFun (congrFun hU_mul (r, e)) (s, d)
        simp only [Matrix.mul_apply, Y_up, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq] at heq
        rw [(Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans heq]
        by_cases hed : e = d <;> by_cases hrs : r = s <;> simp [hed, hrs]
      have h2 : (if m ≤ k + s.1 then taylorMonomial L.a (k + s.1 - m) L.a else 0) •
            Pi.single d (1 : ℝ) = Pi.single d (if r = s then (1 : ℝ) else 0) := by
        ext e; by_cases hrs : r = s
        · subst hrs; simp [hmr]
        · by_cases hmle : m ≤ k + s.1 <;> [simp [hmle, hrs,
            zero_pow (show 0 < k + s.1 - m by omega).ne']; simp [hmle, hrs]]
      rw [h1, h2, sub_self]
  have ht_decomp : ∀ (s : Fin k) (d : Fin n) (m : ℕ), m < 2 * k → ∀ {t : ℝ},
      t ∈ Set.Icc L.a L.b → ∀ c, iteratedDerivWithin m (htilde (s, d)) (Set.Icc L.a L.b) t c =
        (if c = d ∧ m ≤ k + s.1 then taylorMonomial L.a (k + s.1 - m) t else 0) +
          iteratedDerivWithin m (R (s, d)) (Set.Icc L.a L.b) t c := fun s d m hm t ht c ↦ by
    rw [show htilde (s, d) = (taylorMonomial L.a (k + s.1) • fun _ ↦ Pi.single d (1 : ℝ)) +
        R (s, d) from by ext τ e; simp [R],
      iteratedDerivWithin_add ht L.uniqueDiffOn ((htm s m).smul contDiff_const).contDiffWithinAt
        (((hR_sm (s, d)).of_le (by exact_mod_cast hm.le)) t ht), Pi.add_apply, hmono_d s d m ht]
    by_cases hmle : m ≤ k + s.1 <;> by_cases hcd : c = d <;> simp [hmle, hcd]
  choose Cq hCq using fun q ↦ isCompact_Icc.exists_bound_of_continuousOn
    ((hR_sm q).continuousOn_iteratedDerivWithin le_rfl L.uniqueDiffOn)
  let C_R : ℝ := ∑ q, max (Cq q) 0
  have hCR0 : 0 ≤ C_R := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hCR : ∀ q m, m < 2 * k → ∀ t ∈ Set.Icc L.a L.b,
      ‖iteratedDerivWithin m (R q) (Set.Icc L.a L.b) t‖ ≤ C_R * (t - L.a) ^ (2 * k - m) :=
    fun q m hm t ht ↦ norm_le_const_mul_sub_pow_of_vanish L.hab (hR_sm q) (hR_van q) (fun τ hτ ↦
      (hCq q τ hτ).trans ((le_max_left _ 0).trans (Finset.single_le_sum
        (fun q' _ ↦ le_max_right (Cq q') 0) (Finset.mem_univ q)))) hm.le ht
  have hg_van : ∀ j < k, iteratedDerivWithin j g (Set.Icc L.a L.b) L.a = 0 :=
    fun j hj ↦ ((isVanishingJetOn_iff k L.a L.b g).1 hvan_g j hj).1
  obtain ⟨C_g, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_iteratedDerivWithin le_rfl L.uniqueDiffOn)
  have hCg0 : 0 ≤ C_g := (norm_nonneg _).trans (hCg L.a ha)
  have hv_bound : ∀ t ∈ Set.Ioc L.a L.b, ∀ i, |v t i| ≤ C_g := fun t ht ⟨p, c⟩ ↦ by
    have hgp := norm_le_const_mul_sub_pow_of_vanish L.hab hg hg_van hCg p.2.le
      (Set.Ioc_subset_Icc_self ht)
    have hta : 0 < (t - L.a) ^ (k - p.1) := pow_pos (sub_pos.2 ht.1) _
    simp only [v, abs_mul, abs_inv, abs_of_pos hta, inv_mul_le_iff₀ hta,
      QuadraticLagrangian.zeroingY_apply]
    exact (norm_le_pi_norm (iteratedDerivWithin p.1 g (Set.Icc L.a L.b) t) c).trans
      (hgp.trans (mul_comm _ _).le)
  have hsub_lim : Tendsto (fun t ↦ t - L.a) (𝓝[>] L.a) (𝓝 0) := by
    simpa using ((continuous_sub_right L.a).tendsto L.a).mono_left nhdsWithin_le_nhds
  have hM_lim : Tendsto M (𝓝[>] L.a) (𝓝 (M₀_mat k n)) := by
    refine tendsto_matrix_of_entries fun ⟨p, c⟩ ⟨s, d⟩ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hlim : Tendsto (fun t ↦ C_R * (t - L.a) ^ (k - s.1)) (𝓝[>] L.a) (𝓝 0) := by
      simpa [show k - s.1 ≠ 0 by omega] using
        (tendsto_const_nhds (x := C_R)).mul (hsub_lim.pow (k - s.1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT L.hab] with t ht
    have htIcc := Set.Ioo_subset_Icc_self ht; have hu0 : 0 < t - L.a := sub_pos.2 ht.1
    have hM_eq : M t (p, c) (s, d) - M₀_mat k n (p, c) (s, d) = ((t - L.a) ^ (k + s.1 - p.1))⁻¹ *
        iteratedDerivWithin p.1 (R (s, d)) (Set.Icc L.a L.b) t c := by
      simp only [M, M₀_mat, K_mat, Ytilde, Matrix.of_apply,
        QuadraticLagrangian.legendreYMatrix_apply, QuadraticLagrangian.legendreY_apply]
      rw [ht_decomp s d p.1 (by omega) htIcc c, ← pow_add,
        show k - p.1 + s.1 = k + s.1 - p.1 by omega]
      by_cases hcd : c = d
      · subst hcd
        simp only [show p.1 ≤ k + s.1 by omega, and_self, ↓reduceIte, taylorMonomial_apply,
          div_eq_mul_inv, mul_add]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu0.ne'), one_mul, add_sub_cancel_left]
      · simp [hcd]
    rw [Real.norm_eq_abs, hM_eq, abs_mul, abs_inv, abs_of_pos (pow_pos hu0 _)]
    have hRn := (norm_le_pi_norm (iteratedDerivWithin p.1 (R (s, d)) (Set.Icc L.a L.b) t)
      c).trans (hCR (s, d) p.1 (by omega) t htIcc)
    exact (mul_le_mul_of_nonneg_left hRn (inv_nonneg.2 (pow_nonneg hu0.le _))).trans_eq (by
      rw [show 2 * k - p.1 = (k + s.1 - p.1) + (k - s.1) by omega, pow_add]
      field_simp [pow_ne_zero (k + s.1 - p.1) hu0.ne'])
  choose Cz hCz_bd using fun i : Fin k × Fin (2 * k) × Fin n × Fin n ↦
    isCompact_Icc.exists_bound_of_continuousOn
      (contDiffOn_matrix_iff.1 (L.contDiffOn_legendreZCoeff i.1 i.2.1)
        i.2.2.1 i.2.2.2).continuousOn
  let C_Z : ℝ := ∑ i, max (Cz i) 0
  have hCZ0 : 0 ≤ C_Z := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hCZ : ∀ (p : Fin k) (m : Fin (2 * k)) (c d : Fin n),
      ∀ t ∈ Set.Icc L.a L.b, |L.legendreZCoeff p m t c d| ≤ C_Z := fun p m c d t ht ↦
    (hCz_bd (p, m, c, d) t ht).trans ((le_max_left _ 0).trans (Finset.single_le_sum
      (fun j _ ↦ le_max_right (Cz j) 0) (Finset.mem_univ (p, m, c, d))))
  have hW_lim : Tendsto W (𝓝[>] L.a) (𝓝 0) := by
    refine tendsto_matrix_of_entries fun ⟨p, c⟩ ⟨s, d⟩ ↦ ?_
    let C_W : ℝ := (2 * k : ℝ) * (Fintype.card (Fin n) : ℝ) * C_Z * (1 + C_R)
    have hbound : ∀ᶠ t in 𝓝[>] L.a, ‖W t (p, c) (s, d)‖ ≤ C_W * (t - L.a) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min L.hab (lt_add_one L.a))] with t ht
      let u := t - L.a; have hu0 : 0 < u := sub_pos.2 ht.1
      have hu1 : u ≤ 1 := by linarith [ht.2.trans_le (min_le_right _ _)]
      have htIcc : t ∈ Set.Icc L.a L.b := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      have hZ_sum := congrFun (L.legendreZ_eq_sum_legendreZCoeff (ht_sm2k (s, d)) p htIcc) c
      simp only [W, Ztilde, Matrix.of_apply, QuadraticLagrangian.legendreZMatrix_apply]
      rw [hZ_sum]
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ (Fintype.card (Fin n) : ℝ) * C_Z * (1 + C_R) * u) fun m _ ↦ ?_).trans
        (by simp [Finset.sum_const, nsmul_eq_mul, C_W]; dsimp only [u]; ring_nf; rfl))
      by_cases hgt : 2 * k - 1 - p.1 < m.1
      · rw [L.legendreZCoeff_eq_zero_of_gt p hgt htIcc]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
        positivity
      · have hmle : m.1 ≤ 2 * k - 1 - p.1 := Nat.not_lt.1 hgt
        have hm_deriv : ∀ d', |iteratedDerivWithin m.1 (htilde (s, d)) (Set.Icc L.a L.b) t d'| ≤
            (if m.1 ≤ k + s.1 then u ^ (k + s.1 - m.1) else 0) + C_R * u ^ (2 * k - m.1) :=
          fun d' ↦ by
          rw [ht_decomp s d m.1 m.2 htIcc d']
          refine (abs_add_le _ _).trans (add_le_add ?_ ((norm_le_pi_norm
            (iteratedDerivWithin m.1 (R (s, d)) (Set.Icc L.a L.b) t) d').trans
            (hCR (s, d) m.1 m.2 t htIcc)))
          by_cases hm_le : m.1 ≤ k + s.1
          · by_cases hcd : d' = d
            · simp only [hcd, hm_le, and_self, ↓reduceIte, taylorMonomial_apply, abs_div,
                Nat.abs_cast]
              rw [abs_of_nonneg (pow_nonneg (sub_nonneg.2 ht.1.le) _)]
              exact div_le_self (pow_nonneg hu0.le _)
                (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + s.1 - m.1)))
            · simp [hcd, hm_le, pow_nonneg hu0.le]
          · simp [hm_le]
        have hsum_bd : |∑ d' : Fin n, L.legendreZCoeff p m t c d' *
              iteratedDerivWithin m.1 (htilde (s, d)) (Set.Icc L.a L.b) t d'| ≤
            (Fintype.card (Fin n) : ℝ) * C_Z *
              ((if m.1 ≤ k + s.1 then u ^ (k + s.1 - m.1) else 0) + C_R * u ^ (2 * k - m.1)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
            (g := fun _ ↦ C_Z * ((if m.1 ≤ k + s.1 then u ^ (k + s.1 - m.1) else 0) +
              C_R * u ^ (2 * k - m.1))) fun d' _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hCZ p m c d' t htIcc) (hm_deriv d')
                (abs_nonneg _) hCZ0).trans
            (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
        have hprod1 : u ^ (k - p.1) * (u ^ s.1)⁻¹ *
            (if m.1 ≤ k + s.1 then u ^ (k + s.1 - m.1) else 0) ≤ u := by
          split_ifs <;> [exact pow_mul_inv_mul_pow_le hu0 hu1 (by omega) (by omega);
            simpa using hu0.le]
        have hprod2 : u ^ (k - p.1) * (u ^ s.1)⁻¹ * (C_R * u ^ (2 * k - m.1)) ≤ C_R * u := by
          rw [← mul_assoc, mul_comm _ C_R, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (pow_mul_inv_mul_pow_le hu0 hu1 (by omega) (by omega)) hCR0
        rw [← Finset.mul_sum, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (t - L.a) ^ (k - p.1) * ((t - L.a) ^ s.1)⁻¹)]
        calc u ^ (k - p.1) * (u ^ s.1)⁻¹ * |∑ d', _|
            ≤ u ^ (k - p.1) * (u ^ s.1)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
          _ = (Fintype.card (Fin n) : ℝ) * C_Z * (u ^ (k - p.1) * (u ^ s.1)⁻¹ *
                (if m.1 ≤ k + s.1 then u ^ (k + s.1 - m.1) else 0) +
                u ^ (k - p.1) * (u ^ s.1)⁻¹ * (C_R * u ^ (2 * k - m.1))) := by ring
          _ ≤ (Fintype.card (Fin n) : ℝ) * C_Z * (1 + C_R) * u :=
            (mul_le_mul_of_nonneg_left (add_le_add hprod1 hprod2)
              (mul_nonneg (Nat.cast_nonneg _) hCZ0)).trans_eq (by ring)
    exact squeeze_zero_norm' hbound (by simpa using tendsto_const_nhds.mul hsub_lim)
  have hWM_lim : Tendsto (fun t ↦ W t * (M t)⁻¹) (𝓝[>] L.a) (𝓝 0) := by
    simpa [Matrix.zero_mul] using
      hW_lim.mul ((continuousAt_matrix_inv (isUnit_M₀_mat k n)).tendsto.comp hM_lim)
  have h0 : ∀ i j,
      Tendsto (fun t ↦ v t i * ((W t * (M t)⁻¹) i j * v t j)) (𝓝[>] L.a) (𝓝 0) := fun i j ↦ by
    have hb : ∀ᶠ t in 𝓝[>] L.a,
        ‖v t i * ((W t * (M t)⁻¹) i j * v t j)‖ ≤ C_g * C_g * ‖(W t * (M t)⁻¹) i j‖ := by
      filter_upwards [Ioo_mem_nhdsGT L.hab] with t ht
      have htIoc := Set.Ioo_subset_Ioc_self ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul ((W t * (M t)⁻¹) i j)]
      calc |v t i| * (|(W t * (M t)⁻¹) i j| * |v t j|)
          ≤ C_g * (|(W t * (M t)⁻¹) i j| * C_g) := mul_le_mul (hv_bound t htIoc i)
            (mul_le_mul_of_nonneg_left (hv_bound t htIoc j)
              (abs_nonneg ((W t * (M t)⁻¹) i j))) (by positivity) hCg0
        _ = C_g * C_g * |(W t * (M t)⁻¹) i j| := by ring
    have hl : Tendsto (fun t ↦ C_g * C_g * ‖(W t * (M t)⁻¹) i j‖) (𝓝[>] L.a) (𝓝 0) := by
      change Tendsto (fun t ↦ C_g * C_g * ‖evalMatCLM i j (W t * (M t)⁻¹)‖) (𝓝[>] L.a) (𝓝 0)
      simpa using (tendsto_const_nhds (x := C_g * C_g)).mul
        ((evalMatCLM i j).continuous.continuousAt.tendsto.comp hWM_lim).norm
    exact squeeze_zero_norm' hb hl
  have hquad_lim : Tendsto (fun t ↦ v t ⬝ᵥ ((W t * (M t)⁻¹) *ᵥ v t)) (𝓝[>] L.a) (𝓝 0) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun i _ ↦ tendsto_finset_sum Finset.univ fun j _ ↦ h0 i j
  exact hquad_lim.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT L.hab)
    fun t ht ↦ (hForm t (Set.Ioo_subset_Ioc_self ht)).symm)

/-- **Positivity in any dimension**: if there are no conjugate points to `L.a` on `(L.a, L.b]`,
then `L.quadFunctional` is positive definite on `C^k` curves with vanishing `(k - 1)`-jet at
`L.a` and `L.b`. -/
theorem QuadraticLagrangian.positivity_any_dimension (L : QuadraticLagrangian k n)
    (hconj : ¬ ∃ tStar, L.IsConjugatePoint tStar)
    {g : ℝ → Fin n → ℝ} (hg : ContDiffOn ℝ k g (Set.Icc L.a L.b))
    (hvan : IsVanishingJetOn k L.a L.b g) :
    0 ≤ L.quadFunctional g ∧ (L.quadFunctional g = 0 → ∀ t ∈ Set.Icc L.a L.b, g t = 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [show g = 0 from funext fun _ ↦ Subsingleton.elim _ _]
  obtain ⟨h, hsol, _, hvan_h, hlin⟩ := L.exists_vertical_jacobi_basis
  let h' := h ∘ finProdFinEquiv
  have hsol' : ∀ q, L.IsJacobiSolOn (h' q) := fun q ↦ hsol (finProdFinEquiv q)
  have hvan' : ∀ q, ∀ j < k, iteratedDerivWithin j (h' q) (Set.Icc L.a L.b) L.a = 0 :=
    fun q j hj ↦ hvan_h (finProdFinEquiv q) j hj
  have hunit : ∀ t ∈ Set.Ioc L.a L.b, IsUnit (L.legendreYMatrix h' t) := fun t ht ↦ by
    by_contra hnot; rw [← L.subWronskian_eq_zero_iff_not_isUnit_legendreYMatrix] at hnot
    exact hconj ⟨t, (L.isConjugateToLeft_iff_isConjugatePoint h hsol hvan_h hlin t).1 ⟨ht, hnot⟩⟩
  let Y := L.legendreYMatrix h'; let Z := L.legendreZMatrix h'
  let F : ℝ → ℝ := fun t ↦ L.zeroingY g t ⬝ᵥ ((Z t * (Y t)⁻¹) *ᵥ L.zeroingY g t)
  let Q_int : ℝ → ℝ := fun t ↦
    L.zeroingZ g t ⬝ᵥ (L.matB t *ᵥ L.zeroingZ g t) + L.zeroingY g t ⬝ᵥ (L.matC t *ᵥ L.zeroingY g t)
  let D : ℝ → ℝ := fun t ↦ (L.zeroingZ g t - (Z t * (Y t)⁻¹) *ᵥ L.zeroingY g t) ⬝ᵥ
    (L.matB t *ᵥ (L.zeroingZ g t - (Z t * (Y t)⁻¹) *ᵥ L.zeroingY g t))
  have hQ_cont : ContinuousOn Q_int (Set.Icc L.a L.b) :=
    (continuousOn_const.mul (L.continuousOn_integrand hg)).congr
      fun t ht ↦ L.zeroingTransform_quad_eq_two_mul g ht
  have hD_nn : ∀ t ∈ Set.Icc L.a L.b, 0 ≤ D t := fun t ht ↦ by
    simpa only [D, star_trivial] using (L.matB_posSemidef ht).dotProduct_mulVec_nonneg _
  have hD_cont : ∀ {c : ℝ}, c ∈ Set.Ioo L.a L.b → ContinuousOn D (Set.Icc c L.b) := fun {c} hc ↦ by
    have hsub : Set.Icc c L.b ⊆ Set.Icc L.a L.b := Set.Icc_subset_Icc_left hc.1.le
    have hsm_h := fun q ↦ (hsol' q).contDiffOn_infty L
    have hy_cont : ContinuousOn (L.zeroingY g) (Set.Icc L.a L.b) := by
      rw [continuousOn_pi]; rintro ⟨p, r⟩
      simpa only [L.zeroingY_apply] using continuousOn_pi.1
        (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast p.2.le) L.uniqueDiffOn) r
    have hz_cont : ContinuousOn (L.zeroingZ g) (Set.Icc L.a L.b) := by
      rw [continuousOn_pi]; rintro ⟨p, r⟩
      by_cases hp : p.1 = k - 1
      · have h12 := (continuousOn_matrix_mulVec
            (L.diagCoeff_smooth ⟨k, Nat.lt_succ_self k⟩).continuousOn
            (hg.continuousOn_iteratedDerivWithin le_rfl L.uniqueDiffOn)).add
          (continuousOn_matrix_mulVec (contDiffOn_matrix_transpose
            (L.offCoeff_smooth ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩)).continuousOn
            (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.sub_le k 1)
              L.uniqueDiffOn))
        exact (continuousOn_pi.1 h12 r).congr fun t _ ↦ by
          simp [L.zeroingZ_apply, hp, QuadraticLagrangian.partialQ_last]
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ by simp [L.zeroingZ_apply, hp]
    have hZY_cont : ContinuousOn (fun t ↦ Z t * (Y t)⁻¹) (Set.Icc c L.b) :=
      ((L.contDiffOn_legendreZMatrix h' hsm_h).continuousOn.mono hsub).mul fun t ht ↦
        (continuousAt_matrix_inv (hunit t ⟨hc.1.trans_le ht.1, ht.2⟩)).comp_continuousWithinAt
          ((L.contDiffOn_legendreYMatrix h' hsm_h).continuousOn.mono hsub t ht)
    have hw_cont := (hz_cont.mono hsub).sub
      (continuousOn_matrix_mulVec hZY_cont (hy_cont.mono hsub))
    exact continuousOn_dotProduct hw_cont
      (continuousOn_matrix_mulVec (L.contDiffOn_matB.continuousOn.mono hsub) hw_cont)
  have hb0 : L.zeroingY g L.b = 0 := by
    ext ⟨p, r⟩; simp [((isVanishingJetOn_iff k L.a L.b g).1 hvan p.1 p.2).2]
  have hF_b : F L.b = 0 := by simp [F, hb0]
  have hD_eq : ∀ {c : ℝ}, c ∈ Set.Ioo L.a L.b →
      ∫ t in c..L.b, D t = (∫ t in c..L.b, Q_int t) + F c := fun {c} hc ↦ by
    have hsub : Set.Icc c L.b ⊆ Set.Icc L.a L.b := Set.Icc_subset_Icc_left hc.1.le
    have hftc : ∫ t in c..L.b, (Q_int t - D t) = F L.b - F c :=
      integral_eq_sub_of_hasDerivWithinAt_Icc hc.2.le
        (fun τ hτ ↦ L.generalizedPiconeIdentity_legendre_zeroing h' hsol' hvan' hg hτ hsub
          (hunit τ ⟨hc.1.trans_le hτ.1, hτ.2⟩)) ((hQ_cont.mono hsub).sub (hD_cont hc))
    rw [hF_b, zero_sub, intervalIntegral.integral_sub
      ((hQ_cont.mono hsub).intervalIntegrable_of_Icc hc.2.le)
      ((hD_cont hc).intervalIntegrable_of_Icc hc.2.le)] at hftc
    linarith
  have hQ_lim : Tendsto (fun c ↦ ∫ t in c..L.b, Q_int t) (𝓝[>] L.a)
      (𝓝 (2 * L.quadFunctional g)) := by
    have hlim0 : Tendsto (fun c ↦ ∫ t in L.a..c, Q_int t) (𝓝[>] L.a) (𝓝 0) := by
      have h_prim : ContinuousOn (fun c ↦ ∫ t in L.a..c, Q_int t) (Set.Icc L.a L.b) :=
        Set.uIcc_of_le L.hab.le ▸ intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (Set.uIcc_of_le L.hab.le ▸ hQ_cont.integrableOn_Icc)
      simpa using (h_prim L.a (Set.left_mem_Icc.mpr L.hab.le)).mono_left (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsGT L.hab) Set.Ioo_subset_Icc_self))
    refine (by simpa using tendsto_const_nhds.sub hlim0 :
      Tendsto (fun c ↦ 2 * L.quadFunctional g - ∫ t in L.a..c, Q_int t)
        (𝓝[>] L.a) (𝓝 (2 * L.quadFunctional g))).congr'
      (Filter.mem_of_superset (Ioo_mem_nhdsGT L.hab) fun c hc ↦ by
        rw [← L.integral_zeroingTransform_eq_two_mul_quadFunctional g]
        exact intervalIntegral.integral_interval_sub_left
          (hQ_cont.intervalIntegrable_of_Icc L.hab.le)
          ((hQ_cont.mono (Set.Icc_subset_Icc_right hc.2.le)).intervalIntegrable_of_Icc hc.1.le))
  have hD_lim : Tendsto (fun c ↦ ∫ t in c..L.b, D t) (𝓝[>] L.a)
      (𝓝 (2 * L.quadFunctional g)) :=
    (by simpa using hQ_lim.add (tendsto_zeroingY_quadraticForm_nhdsGT_a
      L h hsol hvan_h hlin hunit hg hvan) :
      Tendsto (fun c ↦ (∫ t in c..L.b, Q_int t) + F c)
        (𝓝[>] L.a) (𝓝 (2 * L.quadFunctional g))).congr'
      (Filter.mem_of_superset (Ioo_mem_nhdsGT L.hab) fun c hc ↦ (hD_eq hc).symm)
  have h_nonneg : 0 ≤ L.quadFunctional g := by
    have hev : ∀ᶠ c in 𝓝[>] L.a, 0 ≤ ∫ t in c..L.b, D t :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT L.hab) fun c hc ↦
        intervalIntegral.integral_nonneg hc.2.le fun t ht ↦
          hD_nn t (Set.Icc_subset_Icc_left hc.1.le ht)
    linarith [ge_of_tendsto hD_lim hev]
  refine ⟨h_nonneg, fun hq0 t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact ((isVanishingJetOn_iff k L.a L.b g).1 hvan 0 L.hk).1
  rcases eq_or_lt_of_le ht.2 with rfl | hgt
  · exact ((isVanishingJetOn_iff k L.a L.b g).1 hvan 0 L.hk).2
  have hD_int_zero : ∫ τ in t..L.b, D τ = 0 := by
    have hle : ∫ τ in t..L.b, D τ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa [hq0] using hD_lim) ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with d hd
      linarith [intervalIntegral.integral_nonneg (μ := volume) hd.2.le
          fun τ hτ ↦ hD_nn τ ⟨hd.1.le.trans hτ.1, hτ.2.trans hgt.le⟩,
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (((hD_cont ⟨hd.1, hd.2.trans hgt⟩).mono
            (Set.Icc_subset_Icc_right hgt.le)).intervalIntegrable_of_Icc hd.2.le)
          ((hD_cont ⟨hlt, hgt⟩).intervalIntegrable_of_Icc hgt.le)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hgt.le
      fun τ hτ ↦ hD_nn τ (Set.Icc_subset_Icc_left hlt.le hτ)]
  have hD_zero := eqOn_zero_of_integral_eq_zero_of_nonneg hgt (hD_cont ⟨hlt, hgt⟩)
    (fun τ hτ ↦ hD_nn τ (Set.Icc_subset_Icc_left hlt.le hτ)) hD_int_zero
  have hB_zero : ∀ τ ∈ Set.Icc t L.b,
      L.matB τ *ᵥ (L.zeroingZ g τ - (Z τ * (Y τ)⁻¹) *ᵥ L.zeroingY g τ) = 0 := fun τ hτ ↦ by
    have hDτ : D τ = 0 := hD_zero τ hτ; dsimp only [D] at hDτ
    rw [L.matB_dotProduct_mulVec] at hDτ
    have hu : (fun c ↦ (L.zeroingZ g τ - (Z τ * (Y τ)⁻¹) *ᵥ L.zeroingY g τ)
        (⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩, c)) = 0 := by_contra fun hne ↦
      (L.top_inv_posDef (Set.Icc_subset_Icc_left hlt.le hτ)).dotProduct_mulVec_pos hne |>.ne' hDτ
    ext ⟨p, r⟩; rw [congrFun (L.matB_mulVec_block τ _ p) r, Pi.zero_apply]
    split_ifs <;> [rw [hu, Matrix.mulVec_zero, Pi.zero_apply]; rfl]
  let u : ℝ → Fin k × Fin n → ℝ := fun τ ↦ (Y τ)⁻¹ *ᵥ L.zeroingY g τ
  have hu_const : ∀ τ ∈ Set.Icc t L.b, HasDerivWithinAt u 0 (Set.Icc t L.b) τ := fun τ hτ ↦ by
    have hτ_ab := Set.Icc_subset_Icc_left hlt.le hτ
    have hYτ_u := hunit τ ⟨hlt.trans_le hτ.1, hτ.2⟩
    have hYd := hasDerivWithinAt_legendreYMatrix L h' hsol' hτ (Set.Icc_subset_Icc_left hlt.le)
    refine (hasDerivWithinAt_matrix_mulVec (Matrix.hasDerivWithinAt_inv hYd hYτ_u)
      ((L.hasDerivWithinAt_zeroingY hg hτ_ab).mono
        (Set.Icc_subset_Icc_left hlt.le))).congr_deriv ?_
    have hBz : L.matB τ *ᵥ L.zeroingZ g τ =
        L.matB τ *ᵥ ((Z τ * (Y τ)⁻¹) *ᵥ L.zeroingY g τ) :=
      sub_eq_zero.1 (by simpa only [Matrix.mulVec_sub] using hB_zero τ hτ)
    have hM : (L.matA τ * Y τ + L.matB τ * Z τ) * (Y τ)⁻¹ =
        L.matA τ + L.matB τ * (Z τ * (Y τ)⁻¹) := by
      rw [Matrix.add_mul, Matrix.mul_assoc (L.matA τ), Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).1 hYτ_u), Matrix.mul_one, Matrix.mul_assoc]
    rw [hBz, Matrix.mulVec_mulVec _ (L.matB τ), ← Matrix.add_mulVec, ← hM, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_assoc (Y τ)⁻¹, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec _ (Y τ)⁻¹ _, neg_add_cancel]
  have hut0 : u t = 0 := (isConst_on_Icc_of_hasDerivWithinAt_zero hu_const
    (Set.left_mem_Icc.mpr hgt.le)).trans ((isConst_on_Icc_of_hasDerivWithinAt_zero hu_const
    (Set.right_mem_Icc.mpr hgt.le)).symm.trans (by simp [u, hb0]))
  have hy_t0 : L.zeroingY g t = 0 := by
    rw [← Matrix.one_mulVec (L.zeroingY g t), ← Matrix.mul_nonsing_inv (Y t)
      ((Matrix.isUnit_iff_isUnit_det _).1 (hunit t ⟨hlt, hgt.le⟩)), ← Matrix.mulVec_mulVec]
    change Y t *ᵥ u t = 0; rw [hut0, Matrix.mulVec_zero]
  ext r; simpa [QuadraticLagrangian.zeroingY_apply, iteratedDerivWithin_zero] using
    congrFun hy_t0 (⟨0, L.hk⟩, r)

/-- **Positivity in any dimension for general smooth `k`-th order quadratic functionals**: reduces
`generalQuadFunctional a b Q` to a tridiagonal `QuadraticLagrangian` via
`exists_tridiagonal_eq_generalQuadFunctional` and yields positivity and definiteness whenever that
tridiagonal Lagrangian has no conjugate points. -/
theorem positivity_generalQuadFunctional {k n : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (Q : Fin (k + 1) → Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ_smooth : ∀ i j, ContDiffOn ℝ ∞ (Q i j) (Set.Icc a b))
    (hQ_symm : ∀ t ∈ Set.Icc a b, (Q ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t).IsSymm)
    (hQ_pos : ∀ t ∈ Set.Icc a b, (Q ⟨k, Nat.lt_succ_self k⟩ ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    ∃ L : QuadraticLagrangian k n, L.a = a ∧ L.b = b ∧
      (∀ g : ℝ → Fin n → ℝ, ContDiffOn ℝ k g (Set.Icc a b) → IsVanishingJetOn k a b g →
        L.quadFunctional g = generalQuadFunctional a b Q g) ∧
      ((¬ ∃ tStar, L.IsConjugatePoint tStar) →
        ∀ g : ℝ → Fin n → ℝ, ContDiffOn ℝ k g (Set.Icc a b) → IsVanishingJetOn k a b g →
          0 ≤ generalQuadFunctional a b Q g ∧
          (generalQuadFunctional a b Q g = 0 → ∀ t ∈ Set.Icc a b, g t = 0)) := by
  obtain ⟨L, ha, hb, hred⟩ :=
    exists_tridiagonal_eq_generalQuadFunctional a b hab hk Q hQ_smooth hQ_symm hQ_pos
  refine ⟨L, ha, hb, hred, fun hconj g hg hvan ↦ ?_⟩
  have hpos := L.positivity_any_dimension hconj (by rwa [ha, hb]) (by rwa [ha, hb])
  rw [hred g hg hvan] at hpos; simpa [ha, hb] using hpos

end PositivityAnyDimension

end Papers.arxiv_1510_02762
