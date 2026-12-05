module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Durán, D. Otero, "The projective
   symplectic geometry of higher order variational problems: minimality conditions",
   arXiv:1510.02762v1, https://arxiv.org/abs/1510.02762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Smooth Quadratic Lagrangians, Vanishing Jets, and the Jacobi Differential Operator

Formalization of the variational setup of `arXiv:1510.02762v1` (§2.1, §3, §4.0): smooth `k`-th
order tridiagonal quadratic Lagrangians `L` on `[a, b]` with symmetric diagonal blocks `M_{ii}(t)`
and strong Legendre condition `M_{kk}(t) > 0`, vanishing `(k - 1)`-jet boundary conditions, the
quadratic functionals `L.quadFunctional` and `generalQuadFunctional`, variational partial
derivatives `L.partialQ`, and the `2k`-th order Euler--Lagrange / Jacobi operator `L.jacobiOp`.

## Source correspondence (`main.tex`)

- §2.1 (L218–233), §3 (L372–387), §4.0 (L543–582): `QuadraticLagrangian`, `IsVanishingJetOn`,
  `QuadraticLagrangian.integrand`, `QuadraticLagrangian.quadFunctional`, `generalQuadFunctional`,
  `QuadraticLagrangian.partialQ`, `QuadraticLagrangian.jacobiOp`,
  `QuadraticLagrangian.IsJacobiSolOn`.

## Formalization notes

- L225, L374, L549 write `1 ≤ i ≤ j ≤ k` instead of `0 ≤ i ≤ j ≤ k`; `generalQuadFunctional`
  sums over `0 ≤ i ≤ j ≤ k` (which includes `1 ≤ i ≤ j ≤ k` as a special case when `0`-th
  terms vanish).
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

private lemma continuousOn_quadTerm_local {k n : ℕ} {a b : ℝ} (hab : a < b)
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

section QuadraticLagrangians

/-- A smooth `k`-th order tridiagonal quadratic Lagrangian on `[a, b]` with values in `ℝⁿ`,
satisfying symmetry of all diagonal coefficient matrices `M_{ii}(t)` and `M_{kk}(t) > 0`. -/
@[ext]
structure QuadraticLagrangian (k n : ℕ) where
  /-- Left endpoint of the domain interval `[a, b]`. -/
  a : ℝ
  /-- Right endpoint of the domain interval `[a, b]`. -/
  b : ℝ
  /-- Strict ordering `a < b`. -/
  hab : a < b
  /-- Differential order `k ≥ 1`. -/
  hk : 1 ≤ k
  /-- Diagonal symmetric matrix coefficients `M_{ii}(t)` for `i = 0, ..., k`. -/
  diagCoeff : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Superdiagonal matrix coefficients `M_{i(i+1)}(t)` for `i = 0, ..., k - 1`. -/
  offCoeff : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Smoothness (`C^∞`) of every diagonal coefficient matrix on `[a, b]`. -/
  diagCoeff_smooth : ∀ i, ContDiffOn ℝ ∞ (diagCoeff i) (Set.Icc a b)
  /-- Smoothness (`C^∞`) of every superdiagonal coefficient matrix on `[a, b]`. -/
  offCoeff_smooth : ∀ i, ContDiffOn ℝ ∞ (offCoeff i) (Set.Icc a b)
  /-- Symmetry of every diagonal coefficient matrix `M_{ii}(t)` on `[a, b]`. -/
  diagCoeff_isSymm : ∀ i, ∀ t ∈ Set.Icc a b, (diagCoeff i t).IsSymm
  /-- Strong Legendre condition: `M_{kk}(t)` is positive definite for all `t ∈ [a, b]`. -/
  top_posDef : ∀ t ∈ Set.Icc a b, (diagCoeff ⟨k, Nat.lt_succ_self k⟩ t).PosDef

variable {k n : ℕ}

/-- The interval `[L.a, L.b]` has unique differentiation sets. -/
lemma QuadraticLagrangian.uniqueDiffOn (L : QuadraticLagrangian k n) :
    UniqueDiffOn ℝ (Set.Icc L.a L.b) := uniqueDiffOn_Icc L.hab

/-- Entrywise `C^∞` smoothness of `L.diagCoeff i`. -/
lemma QuadraticLagrangian.diagCoeff_entry_contDiffOn (L : QuadraticLagrangian k n)
    (i : Fin (k + 1)) (r c : Fin n) :
    ContDiffOn ℝ ∞ (fun t ↦ L.diagCoeff i t r c) (Set.Icc L.a L.b) :=
  contDiffOn_matrix_iff.1 (L.diagCoeff_smooth i) r c

/-- Entrywise `C^∞` smoothness of `L.offCoeff i`. -/
lemma QuadraticLagrangian.offCoeff_entry_contDiffOn (L : QuadraticLagrangian k n)
    (i : Fin k) (r c : Fin n) :
    ContDiffOn ℝ ∞ (fun t ↦ L.offCoeff i t r c) (Set.Icc L.a L.b) :=
  contDiffOn_matrix_iff.1 (L.offCoeff_smooth i) r c

/-- Construct a `QuadraticLagrangian` from entrywise `C^∞` smoothness on `[a, b]`. -/
noncomputable def QuadraticLagrangian.mkOfEntries {k n : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (diagCoeff : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (offCoeff : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (diag_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ diagCoeff i t r c) (Set.Icc a b))
    (off_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ offCoeff i t r c) (Set.Icc a b))
    (diag_symm : ∀ i, ∀ t ∈ Set.Icc a b, (diagCoeff i t).IsSymm)
    (top_pd : ∀ t ∈ Set.Icc a b, (diagCoeff ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    QuadraticLagrangian k n :=
  { a := a, b := b, hab := hab, hk := hk, diagCoeff := diagCoeff, offCoeff := offCoeff,
    diagCoeff_smooth := fun i ↦ contDiffOn_matrix_iff.2 (diag_smooth i),
    offCoeff_smooth := fun i ↦ contDiffOn_matrix_iff.2 (off_smooth i),
    diagCoeff_isSymm := diag_symm, top_posDef := top_pd }

/-- Left endpoint of `QuadraticLagrangian.mkOfEntries`. -/
@[simp]
lemma QuadraticLagrangian.mkOfEntries_a {k n : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (diagCoeff : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (offCoeff : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (diag_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ diagCoeff i t r c) (Set.Icc a b))
    (off_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ offCoeff i t r c) (Set.Icc a b))
    (diag_symm : ∀ i, ∀ t ∈ Set.Icc a b, (diagCoeff i t).IsSymm)
    (top_pd : ∀ t ∈ Set.Icc a b, (diagCoeff ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    (QuadraticLagrangian.mkOfEntries a b hab hk diagCoeff offCoeff
      diag_smooth off_smooth diag_symm top_pd).a = a := by rfl

/-- Right endpoint of `QuadraticLagrangian.mkOfEntries`. -/
@[simp]
lemma QuadraticLagrangian.mkOfEntries_b {k n : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (diagCoeff : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (offCoeff : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (diag_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ diagCoeff i t r c) (Set.Icc a b))
    (off_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ offCoeff i t r c) (Set.Icc a b))
    (diag_symm : ∀ i, ∀ t ∈ Set.Icc a b, (diagCoeff i t).IsSymm)
    (top_pd : ∀ t ∈ Set.Icc a b, (diagCoeff ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    (QuadraticLagrangian.mkOfEntries a b hab hk diagCoeff offCoeff
      diag_smooth off_smooth diag_symm top_pd).b = b := by rfl

/-- Diagonal coefficients of `QuadraticLagrangian.mkOfEntries`. -/
@[simp]
lemma QuadraticLagrangian.mkOfEntries_diagCoeff {k n : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (diagCoeff : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (offCoeff : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (diag_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ diagCoeff i t r c) (Set.Icc a b))
    (off_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ offCoeff i t r c) (Set.Icc a b))
    (diag_symm : ∀ i, ∀ t ∈ Set.Icc a b, (diagCoeff i t).IsSymm)
    (top_pd : ∀ t ∈ Set.Icc a b, (diagCoeff ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    (QuadraticLagrangian.mkOfEntries a b hab hk diagCoeff offCoeff
      diag_smooth off_smooth diag_symm top_pd).diagCoeff = diagCoeff := by rfl

/-- Superdiagonal coefficients of `QuadraticLagrangian.mkOfEntries`. -/
@[simp]
lemma QuadraticLagrangian.mkOfEntries_offCoeff {k n : ℕ} (a b : ℝ) (hab : a < b) (hk : 1 ≤ k)
    (diagCoeff : Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (offCoeff : Fin k → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (diag_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ diagCoeff i t r c) (Set.Icc a b))
    (off_smooth : ∀ i r c, ContDiffOn ℝ ∞ (fun t ↦ offCoeff i t r c) (Set.Icc a b))
    (diag_symm : ∀ i, ∀ t ∈ Set.Icc a b, (diagCoeff i t).IsSymm)
    (top_pd : ∀ t ∈ Set.Icc a b, (diagCoeff ⟨k, Nat.lt_succ_self k⟩ t).PosDef) :
    (QuadraticLagrangian.mkOfEntries a b hab hk diagCoeff offCoeff
      diag_smooth off_smooth diag_symm top_pd).offCoeff = offCoeff := by rfl

/-- Invertibility of `M_{kk}(t)` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.top_isUnit (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : IsUnit (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t) :=
  (L.top_posDef t ht).isUnit

/-- Positive definiteness of `M_{kk}(t)⁻¹` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.top_inv_posDef (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹.PosDef :=
  (L.top_posDef t ht).inv

/-- Symmetry of `M_{kk}(t)⁻¹` on `[L.a, L.b]`. -/
lemma QuadraticLagrangian.top_inv_isSymm (L : QuadraticLagrangian k n) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : (L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t)⁻¹.IsSymm :=
  (L.top_inv_posDef ht).isHermitian.isSymm

/-- Predicate asserting that the `(k - 1)`-jet of `h : ℝ → Fin n → ℝ` vanishes at `a` and `b`. -/
def IsVanishingJetOn (k : ℕ) {n : ℕ} (a b : ℝ) (h : ℝ → Fin n → ℝ) : Prop :=
  ∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0 ∧
    iteratedDerivWithin j h (Set.Icc a b) b = 0

/-- Unfolded definition of `IsVanishingJetOn`. -/
lemma isVanishingJetOn_def (k : ℕ) (a b : ℝ) (h : ℝ → Fin n → ℝ) :
    IsVanishingJetOn k a b h ↔ ∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0 ∧
      iteratedDerivWithin j h (Set.Icc a b) b = 0 := Iff.rfl

/-- Characterization of `IsVanishingJetOn`. -/
@[simp]
lemma isVanishingJetOn_iff (k : ℕ) (a b : ℝ) (h : ℝ → Fin n → ℝ) :
    IsVanishingJetOn k a b h ↔ ∀ j < k, iteratedDerivWithin j h (Set.Icc a b) a = 0 ∧
      iteratedDerivWithin j h (Set.Icc a b) b = 0 := Iff.rfl

/-- The zero curve satisfies `IsVanishingJetOn k a b 0`. -/
lemma isVanishingJetOn_zero (k : ℕ) (a b : ℝ) :
    IsVanishingJetOn k a b (0 : ℝ → Fin n → ℝ) := fun _ _ ↦ by
  simp only [Pi.zero_def, iteratedDerivWithin_const, ite_self, and_self]

/-- Closure of `IsVanishingJetOn` under addition for `C^k` curves. -/
lemma IsVanishingJetOn.add {a b : ℝ} (hab : a < b) {h₁ h₂ : ℝ → Fin n → ℝ}
    (hc₁ : ContDiffOn ℝ k h₁ (Set.Icc a b)) (hc₂ : ContDiffOn ℝ k h₂ (Set.Icc a b))
    (hv₁ : IsVanishingJetOn k a b h₁) (hv₂ : IsVanishingJetOn k a b h₂) :
    IsVanishingJetOn k a b (h₁ + h₂) := fun j hj ↦ by
  have ha := Set.left_mem_Icc.mpr hab.le; have hb := Set.right_mem_Icc.mpr hab.le
  rw [iteratedDerivWithin_add ha (uniqueDiffOn_Icc hab) (hc₁.of_le (Nat.cast_le.mpr hj.le) a ha)
      (hc₂.of_le (Nat.cast_le.mpr hj.le) a ha),
    iteratedDerivWithin_add hb (uniqueDiffOn_Icc hab) (hc₁.of_le (Nat.cast_le.mpr hj.le) b hb)
      (hc₂.of_le (Nat.cast_le.mpr hj.le) b hb),
    (hv₁ j hj).1, (hv₂ j hj).1, (hv₁ j hj).2, (hv₂ j hj).2, add_zero]
  exact ⟨rfl, rfl⟩

/-- Closure of `IsVanishingJetOn` under scalar multiplication for `C^k` curves. -/
lemma IsVanishingJetOn.smul {a b : ℝ} (hab : a < b) (c : ℝ) {h : ℝ → Fin n → ℝ}
    (hc : ContDiffOn ℝ k h (Set.Icc a b)) (hv : IsVanishingJetOn k a b h) :
    IsVanishingJetOn k a b (c • h) := fun j hj ↦ by
  have ha := Set.left_mem_Icc.mpr hab.le; have hb := Set.right_mem_Icc.mpr hab.le
  rw [iteratedDerivWithin_const_smul ha (uniqueDiffOn_Icc hab) c
      (hc.of_le (Nat.cast_le.mpr hj.le) a ha),
    iteratedDerivWithin_const_smul hb (uniqueDiffOn_Icc hab) c
      (hc.of_le (Nat.cast_le.mpr hj.le) b hb),
    (hv j hj).1, (hv j hj).2, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Closure of `IsVanishingJetOn` under negation. -/
lemma IsVanishingJetOn.neg {a b : ℝ} {h : ℝ → Fin n → ℝ} (hv : IsVanishingJetOn k a b h) :
    IsVanishingJetOn k a b (-h) := fun j hj ↦ by
  rw [iteratedDerivWithin_neg, iteratedDerivWithin_neg, (hv j hj).1, (hv j hj).2, neg_zero]
  exact ⟨rfl, rfl⟩

/-- Closure of `IsVanishingJetOn` under subtraction for `C^k` curves. -/
lemma IsVanishingJetOn.sub {a b : ℝ} (hab : a < b) {h₁ h₂ : ℝ → Fin n → ℝ}
    (hc₁ : ContDiffOn ℝ k h₁ (Set.Icc a b)) (hc₂ : ContDiffOn ℝ k h₂ (Set.Icc a b))
    (hv₁ : IsVanishingJetOn k a b h₁) (hv₂ : IsVanishingJetOn k a b h₂) :
    IsVanishingJetOn k a b (h₁ - h₂) := by
  rw [sub_eq_add_neg]; exact hv₁.add hab hc₁ hc₂.neg hv₂.neg

/-- Pointwise quadratic integrand
`(1/2) ∑_{i=0}^k (h^(i))ᵀ M_{ii} h^(i) + ∑_{i=0}^{k-1} (h^(i))ᵀ M_{i(i+1)} h^(i+1)`. -/
noncomputable def QuadraticLagrangian.integrand (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (k + 1),
      iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t ⬝ᵥ
        (L.diagCoeff i t *ᵥ iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t) +
    ∑ i : Fin k,
      iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t ⬝ᵥ
        (L.offCoeff i t *ᵥ iteratedDerivWithin (i.1 + 1) h (Set.Icc L.a L.b) t)

/-- Unfolded definition of `QuadraticLagrangian.integrand`. -/
lemma QuadraticLagrangian.integrand_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.integrand h t =
      (1 / 2 : ℝ) * ∑ i : Fin (k + 1),
          iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t ⬝ᵥ
            (L.diagCoeff i t *ᵥ iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t) +
        ∑ i : Fin k,
          iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t ⬝ᵥ
            (L.offCoeff i t *ᵥ iteratedDerivWithin (i.1 + 1) h (Set.Icc L.a L.b) t) := by rfl

/-- Tridiagonal quadratic functional `Q[h] = ∫ t in L.a..L.b, L.integrand h t`. -/
noncomputable def QuadraticLagrangian.quadFunctional (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) : ℝ := ∫ t in L.a..L.b, L.integrand h t

/-- Unfolded integral formula for `QuadraticLagrangian.quadFunctional`. -/
lemma QuadraticLagrangian.quadFunctional_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) : L.quadFunctional h = ∫ t in L.a..L.b, L.integrand h t := by rfl

/-- Continuity of `L.integrand h` on `[L.a, L.b]` for any `C^k` curve `h`. -/
lemma QuadraticLagrangian.continuousOn_integrand (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc L.a L.b)) :
    ContinuousOn (L.integrand h) (Set.Icc L.a L.b) :=
  (continuousOn_const.mul (continuousOn_sum Finset.univ fun i _ ↦
    continuousOn_quadTerm_local L.hab (L.diagCoeff i) (L.diagCoeff_smooth i) i.1 i.1
      (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 i.2) hh)).add
    (continuousOn_sum Finset.univ fun i _ ↦
      continuousOn_quadTerm_local L.hab (L.offCoeff i) (L.offCoeff_smooth i) i.1 (i.1 + 1)
        i.2.le i.2 hh)

/-- Interval integrability of `L.integrand h` on `[L.a, L.b]` for any `C^k` curve `h`. -/
lemma QuadraticLagrangian.intervalIntegrable_integrand (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc L.a L.b)) :
    IntervalIntegrable (L.integrand h) volume L.a L.b :=
  (L.continuousOn_integrand hh).intervalIntegrable_of_Icc L.hab.le

/-- `L.quadFunctional 0 = 0`. -/
@[simp]
lemma QuadraticLagrangian.quadFunctional_zero (L : QuadraticLagrangian k n) :
    L.quadFunctional (0 : ℝ → Fin n → ℝ) = 0 := by
  have hz : L.integrand (0 : ℝ → Fin n → ℝ) = 0 := by ext t; simp [integrand_def, dotProduct]
  rw [quadFunctional_def, hz, Pi.zero_def, intervalIntegral.integral_zero]

/-- Quadratic scaling `L.quadFunctional (c • h) = c ^ 2 * L.quadFunctional h` for `C^k` curves. -/
lemma QuadraticLagrangian.quadFunctional_smul (L : QuadraticLagrangian k n)
    (c : ℝ) {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc L.a L.b)) :
    L.quadFunctional (c • h) = c ^ 2 * L.quadFunctional h := by
  have hcongr : Set.EqOn (L.integrand (c • h)) (fun t ↦ c ^ 2 * L.integrand h t)
      (Set.uIcc L.a L.b) := fun t ht ↦ by
    rw [Set.uIcc_of_le L.hab.le] at ht
    have hc : ∀ r ≤ k, iteratedDerivWithin r (c • h) (Set.Icc L.a L.b) t =
        c • iteratedDerivWithin r h (Set.Icc L.a L.b) t := fun r hr ↦
      iteratedDerivWithin_const_smul ht L.uniqueDiffOn c (hh.of_le (Nat.cast_le.mpr hr) t ht)
    simp only [integrand_def, Finset.mul_sum]
    have h1 : ∀ i : Fin (k + 1), iteratedDerivWithin i.1 (c • h) (Set.Icc L.a L.b) t ⬝ᵥ
          (L.diagCoeff i t *ᵥ iteratedDerivWithin i.1 (c • h) (Set.Icc L.a L.b) t) =
        c ^ 2 * (iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t ⬝ᵥ
          (L.diagCoeff i t *ᵥ iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t)) := fun i ↦ by
      rw [hc i.1 (Nat.lt_succ_iff.1 i.2), Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]; ring
    have h2 : ∀ i : Fin k, iteratedDerivWithin i.1 (c • h) (Set.Icc L.a L.b) t ⬝ᵥ
          (L.offCoeff i t *ᵥ iteratedDerivWithin (i.1 + 1) (c • h) (Set.Icc L.a L.b) t) =
        c ^ 2 * (iteratedDerivWithin i.1 h (Set.Icc L.a L.b) t ⬝ᵥ
          (L.offCoeff i t *ᵥ iteratedDerivWithin (i.1 + 1) h (Set.Icc L.a L.b) t)) := fun i ↦ by
      rw [hc i.1 i.2.le, hc (i.1 + 1) i.2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]; ring
    simp_rw [h1, h2, ← Finset.mul_sum]; ring
  rw [quadFunctional_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, quadFunctional_def]

/-- `L.quadFunctional (-h) = L.quadFunctional h` for `C^k` curves. -/
lemma QuadraticLagrangian.quadFunctional_neg (L : QuadraticLagrangian k n)
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc L.a L.b)) :
    L.quadFunctional (-h) = L.quadFunctional h := by
  simpa only [neg_one_smul, neg_one_sq, one_mul] using L.quadFunctional_smul (-1) hh

/-- General `k`-th order quadratic functional
`∫_a^b ∑_{0 ≤ i ≤ j ≤ k} (h^(i))ᵀ Q_{ij}(t) h^(j) dt`. -/
noncomputable def generalQuadFunctional {k n : ℕ} (a b : ℝ)
    (Q : Fin (k + 1) → Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in a..b, ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
    if i.1 ≤ j.1 then
      iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
        (Q i j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t)
    else 0

/-- Unfolded definition of `generalQuadFunctional`. -/
lemma generalQuadFunctional_def {k n : ℕ} (a b : ℝ)
    (Q : Fin (k + 1) → Fin (k + 1) → ℝ → Matrix (Fin n) (Fin n) ℝ) (h : ℝ → Fin n → ℝ) :
    generalQuadFunctional a b Q h =
      ∫ t in a..b, ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if i.1 ≤ j.1 then
          iteratedDerivWithin i.1 h (Set.Icc a b) t ⬝ᵥ
            (Q i j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc a b) t)
        else 0 := by rfl

end QuadraticLagrangians

section JacobiOperator

variable {k n : ℕ}

/-- Variational partial derivative `∂L/∂q_j` (`j = 0, ..., k`) of `L : QuadraticLagrangian k n`
along `h` at `t ∈ [L.a, L.b]`. -/
noncomputable def QuadraticLagrangian.partialQ (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (j : Fin (k + 1)) (t : ℝ) : Fin n → ℝ :=
  L.diagCoeff j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc L.a L.b) t +
    (if hpos : 0 < j.1 then
      (L.offCoeff ⟨j.1 - 1, by omega⟩ t)ᵀ *ᵥ
        iteratedDerivWithin (j.1 - 1) h (Set.Icc L.a L.b) t
    else 0) +
    (if hlt : j.1 < k then
      L.offCoeff ⟨j.1, hlt⟩ t *ᵥ iteratedDerivWithin (j.1 + 1) h (Set.Icc L.a L.b) t
    else 0)

/-- Unfolded formula for `QuadraticLagrangian.partialQ`. -/
lemma QuadraticLagrangian.partialQ_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (j : Fin (k + 1)) (t : ℝ) :
    L.partialQ h j t =
      L.diagCoeff j t *ᵥ iteratedDerivWithin j.1 h (Set.Icc L.a L.b) t +
        (if hpos : 0 < j.1 then
          (L.offCoeff ⟨j.1 - 1, by omega⟩ t)ᵀ *ᵥ
            iteratedDerivWithin (j.1 - 1) h (Set.Icc L.a L.b) t
        else 0) +
        (if hlt : j.1 < k then
          L.offCoeff ⟨j.1, hlt⟩ t *ᵥ iteratedDerivWithin (j.1 + 1) h (Set.Icc L.a L.b) t
        else 0) := by rfl

/-- Formula for the top variational partial derivative `∂L/∂q_k`. -/
lemma QuadraticLagrangian.partialQ_last (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.partialQ h ⟨k, Nat.lt_succ_self k⟩ t =
      L.diagCoeff ⟨k, Nat.lt_succ_self k⟩ t *ᵥ iteratedDerivWithin k h (Set.Icc L.a L.b) t +
        (L.offCoeff ⟨k - 1, Nat.sub_lt L.hk zero_lt_one⟩ t)ᵀ *ᵥ
          iteratedDerivWithin (k - 1) h (Set.Icc L.a L.b) t := by
  simp only [QuadraticLagrangian.partialQ_def, Nat.lt_irrefl, ↓reduceDIte,
    show 0 < k from L.hk, add_zero]

/-- Variational partial derivative along the zero curve vanishes. -/
lemma QuadraticLagrangian.partialQ_zero (L : QuadraticLagrangian k n) (j : Fin (k + 1)) (t : ℝ) :
    L.partialQ (0 : ℝ → Fin n → ℝ) j t = 0 := by
  dsimp only [QuadraticLagrangian.partialQ]
  have hz : ∀ r, iteratedDerivWithin r (0 : ℝ → Fin n → ℝ) (Set.Icc L.a L.b) t = 0 := fun r ↦ by
    change iteratedDerivWithin r (fun _ ↦ (0 : Fin n → ℝ)) (Set.Icc L.a L.b) t = 0; simp
  simp [hz]

/-- Additivity of `L.partialQ` for `C^k` curves. -/
lemma QuadraticLagrangian.partialQ_add (L : QuadraticLagrangian k n) {h₁ h₂ : ℝ → Fin n → ℝ}
    (hc₁ : ContDiffOn ℝ k h₁ (Set.Icc L.a L.b)) (hc₂ : ContDiffOn ℝ k h₂ (Set.Icc L.a L.b))
    (j : Fin (k + 1)) {t : ℝ} (ht : t ∈ Set.Icc L.a L.b) :
    L.partialQ (h₁ + h₂) j t = L.partialQ h₁ j t + L.partialQ h₂ j t := by
  have hj := j.2
  have hd : ∀ r ≤ k, iteratedDerivWithin r (h₁ + h₂) (Set.Icc L.a L.b) t =
      iteratedDerivWithin r h₁ (Set.Icc L.a L.b) t +
        iteratedDerivWithin r h₂ (Set.Icc L.a L.b) t := fun r hr ↦
    iteratedDerivWithin_add ht L.uniqueDiffOn
      (hc₁.of_le (Nat.cast_le.mpr hr) t ht) (hc₂.of_le (Nat.cast_le.mpr hr) t ht)
  dsimp only [QuadraticLagrangian.partialQ]
  rw [hd j.1 (Nat.lt_succ_iff.1 hj), Matrix.mulVec_add]
  by_cases hpos : 0 < j.1
  · by_cases hlt : j.1 < k
    · simp only [hpos, hlt, ↓reduceDIte, hd (j.1 - 1) (by omega), hd (j.1 + 1) hlt,
        Matrix.mulVec_add]; abel
    · simp only [hpos, hlt, ↓reduceDIte, hd (j.1 - 1) (by omega), Matrix.mulVec_add]; abel
  · by_cases hlt : j.1 < k
    · simp only [hpos, hlt, ↓reduceDIte, hd (j.1 + 1) hlt, Matrix.mulVec_add]; abel
    · simp only [hpos, hlt, ↓reduceDIte]; abel

/-- Homogeneity of `L.partialQ` under scalar multiplication for `C^k` curves. -/
lemma QuadraticLagrangian.partialQ_smul (L : QuadraticLagrangian k n) (c : ℝ) {h : ℝ → Fin n → ℝ}
    (hc : ContDiffOn ℝ k h (Set.Icc L.a L.b)) (j : Fin (k + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc L.a L.b) : L.partialQ (c • h) j t = c • L.partialQ h j t := by
  have hj := j.2
  have hd : ∀ r ≤ k, iteratedDerivWithin r (c • h) (Set.Icc L.a L.b) t =
      c • iteratedDerivWithin r h (Set.Icc L.a L.b) t := fun r hr ↦
    iteratedDerivWithin_const_smul ht L.uniqueDiffOn c (hc.of_le (Nat.cast_le.mpr hr) t ht)
  dsimp only [QuadraticLagrangian.partialQ]
  rw [hd j.1 (Nat.lt_succ_iff.1 hj), Matrix.mulVec_smul]
  by_cases hpos : 0 < j.1
  · by_cases hlt : j.1 < k
    · simp only [hpos, hlt, ↓reduceDIte, hd (j.1 - 1) (by omega), hd (j.1 + 1) hlt,
        Matrix.mulVec_smul, smul_add]
    · simp only [hpos, hlt, ↓reduceDIte, hd (j.1 - 1) (by omega), Matrix.mulVec_smul,
        smul_add, smul_zero]
  · by_cases hlt : j.1 < k
    · simp only [hpos, hlt, ↓reduceDIte, hd (j.1 + 1) hlt, Matrix.mulVec_smul, smul_add, smul_zero]
    · simp only [hpos, hlt, ↓reduceDIte, add_zero]

/-- Smoothness transfer: if `h` is `C^{m+k}` on `[L.a, L.b]`, then `L.partialQ h j` is `C^m`. -/
lemma QuadraticLagrangian.partialQ_contDiffOn (L : QuadraticLagrangian k n) {m : ℕ}
    {h : ℝ → Fin n → ℝ} (hh : ContDiffOn ℝ ((m + k : ℕ) : ℕ∞ω) h (Set.Icc L.a L.b))
    (j : Fin (k + 1)) : ContDiffOn ℝ m (L.partialQ h j) (Set.Icc L.a L.b) := by
  have hm_le : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hd : ∀ r ≤ k, ContDiffOn ℝ m (iteratedDerivWithin r h (Set.Icc L.a L.b))
      (Set.Icc L.a L.b) := fun r hr ↦
    contDiffOn_iteratedDerivWithin_of_add L.uniqueDiffOn (hh.of_le (Nat.cast_le.mpr (by omega)))
  refine ((contDiffOn_matrix_mulVec ((L.diagCoeff_smooth j).of_le hm_le)
    (hd j.1 (Nat.lt_succ_iff.1 j.2))).add ?_).add ?_
  · by_cases hpos : 0 < j.1
    · simpa only [hpos, ↓reduceDIte] using contDiffOn_matrix_mulVec
        ((contDiffOn_matrix_transpose (L.offCoeff_smooth ⟨j.1 - 1, by omega⟩)).of_le hm_le)
        (hd (j.1 - 1) (by omega))
    · simpa only [hpos, ↓reduceDIte] using contDiffOn_const
  · by_cases hlt : j.1 < k
    · simpa only [hlt, ↓reduceDIte] using contDiffOn_matrix_mulVec
        ((L.offCoeff_smooth ⟨j.1, hlt⟩).of_le hm_le) (hd (j.1 + 1) hlt)
    · simpa only [hlt, ↓reduceDIte] using contDiffOn_const

/-- Euler--Lagrange / Jacobi differential operator
`∑_{j=0}^k (-1)^j (d/dt)^j (∂L/∂q_j)` along `h` on `[L.a, L.b]`. -/
noncomputable def QuadraticLagrangian.jacobiOp (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  ∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 •
    iteratedDerivWithin j.1 (L.partialQ h j) (Set.Icc L.a L.b) t

/-- Unfolded definition of `QuadraticLagrangian.jacobiOp`. -/
lemma QuadraticLagrangian.jacobiOp_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) (t : ℝ) :
    L.jacobiOp h t = ∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 •
      iteratedDerivWithin j.1 (L.partialQ h j) (Set.Icc L.a L.b) t := by rfl

/-- Solution predicate for the `2k`-th order Jacobi / Euler--Lagrange equation on `[L.a, L.b]`. -/
def QuadraticLagrangian.IsJacobiSolOn (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) : Prop :=
  ContDiffOn ℝ (2 * k) h (Set.Icc L.a L.b) ∧ ∀ t ∈ Set.Icc L.a L.b, L.jacobiOp h t = 0

/-- Unfolded definition of `QuadraticLagrangian.IsJacobiSolOn`. -/
lemma QuadraticLagrangian.isJacobiSolOn_def (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) :
    L.IsJacobiSolOn h ↔ ContDiffOn ℝ (2 * k) h (Set.Icc L.a L.b) ∧
      ∀ t ∈ Set.Icc L.a L.b, L.jacobiOp h t = 0 := Iff.rfl

/-- Characterization of `QuadraticLagrangian.IsJacobiSolOn`. -/
@[simp]
lemma QuadraticLagrangian.isJacobiSolOn_iff (L : QuadraticLagrangian k n)
    (h : ℝ → Fin n → ℝ) :
    L.IsJacobiSolOn h ↔ ContDiffOn ℝ (2 * k) h (Set.Icc L.a L.b) ∧
      ∀ t ∈ Set.Icc L.a L.b, L.jacobiOp h t = 0 := Iff.rfl

/-- The zero curve solves the Jacobi equation. -/
lemma QuadraticLagrangian.isJacobiSolOn_zero (L : QuadraticLagrangian k n) :
    L.IsJacobiSolOn (0 : ℝ → Fin n → ℝ) := by
  refine ⟨contDiffOn_const, fun t _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  rw [show L.partialQ (0 : ℝ → Fin n → ℝ) j = 0 from funext fun τ ↦ L.partialQ_zero j τ]
  change (-1 : ℝ) ^ j.1 • iteratedDerivWithin j.1 (fun _ ↦ (0 : Fin n → ℝ)) (Set.Icc L.a L.b) t = 0
  simp

/-- Sum of two Jacobi solutions is a Jacobi solution. -/
lemma QuadraticLagrangian.IsJacobiSolOn.add (L : QuadraticLagrangian k n) {h₁ h₂ : ℝ → Fin n → ℝ}
    (hs₁ : L.IsJacobiSolOn h₁) (hs₂ : L.IsJacobiSolOn h₂) :
    L.IsJacobiSolOn (h₁ + h₂) := by
  refine ⟨hs₁.1.add hs₂.1, fun t ht ↦ ?_⟩
  have hle : (k : ℕ∞ω) ≤ 2 * k := by norm_cast; omega
  have h2k : ((k + k : ℕ) : ℕ∞ω) = 2 * k := by norm_cast; omega
  rw [jacobiOp_def]
  have hterm : ∀ j : Fin (k + 1),
      iteratedDerivWithin j.1 (L.partialQ (h₁ + h₂) j) (Set.Icc L.a L.b) t =
        iteratedDerivWithin j.1 (L.partialQ h₁ j) (Set.Icc L.a L.b) t +
          iteratedDerivWithin j.1 (L.partialQ h₂ j) (Set.Icc L.a L.b) t := fun j ↦ by
    have heq : Set.EqOn (L.partialQ (h₁ + h₂) j) (L.partialQ h₁ j + L.partialQ h₂ j)
        (Set.Icc L.a L.b) := fun τ hτ ↦ L.partialQ_add (hs₁.1.of_le hle) (hs₂.1.of_le hle) j hτ
    rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_add ht L.uniqueDiffOn
      ((L.partialQ_contDiffOn (h2k ▸ hs₁.1) j).of_le
        (Nat.cast_le.mpr (Nat.lt_succ_iff.1 j.2)) t ht)
      ((L.partialQ_contDiffOn (h2k ▸ hs₂.1) j).of_le
        (Nat.cast_le.mpr (Nat.lt_succ_iff.1 j.2)) t ht)]
  simp_rw [hterm, smul_add, Finset.sum_add_distrib, ← jacobiOp_def, hs₁.2 t ht, hs₂.2 t ht,
    add_zero]

/-- Scalar multiple of a Jacobi solution is a Jacobi solution. -/
lemma QuadraticLagrangian.IsJacobiSolOn.smul (L : QuadraticLagrangian k n) (c : ℝ)
    {h : ℝ → Fin n → ℝ} (hs : L.IsJacobiSolOn h) :
    L.IsJacobiSolOn (c • h) := by
  refine ⟨hs.1.const_smul c, fun t ht ↦ ?_⟩
  have h2k : ((k + k : ℕ) : ℕ∞ω) = 2 * k := by norm_cast; omega
  rw [jacobiOp_def]
  have hterm : ∀ j : Fin (k + 1),
      iteratedDerivWithin j.1 (L.partialQ (c • h) j) (Set.Icc L.a L.b) t =
        c • iteratedDerivWithin j.1 (L.partialQ h j) (Set.Icc L.a L.b) t := fun j ↦ by
    have heq : Set.EqOn (L.partialQ (c • h) j) (c • L.partialQ h j) (Set.Icc L.a L.b) :=
      fun τ hτ ↦ L.partialQ_smul c (hs.1.of_le (by norm_cast; omega)) j hτ
    rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const_smul ht L.uniqueDiffOn c
      ((L.partialQ_contDiffOn (h2k ▸ hs.1) j).of_le
        (Nat.cast_le.mpr (Nat.lt_succ_iff.1 j.2)) t ht)]
  simp_rw [hterm, smul_comm ((-1 : ℝ) ^ _) c, ← Finset.smul_sum, ← jacobiOp_def, hs.2 t ht,
    smul_zero]

/-- Negation of a Jacobi solution is a Jacobi solution. -/
lemma QuadraticLagrangian.IsJacobiSolOn.neg (L : QuadraticLagrangian k n) {h : ℝ → Fin n → ℝ}
    (hs : L.IsJacobiSolOn h) : L.IsJacobiSolOn (-h) := by
  simpa only [neg_one_smul] using hs.smul L (-1)

/-- Difference of two Jacobi solutions is a Jacobi solution. -/
lemma QuadraticLagrangian.IsJacobiSolOn.sub (L : QuadraticLagrangian k n) {h₁ h₂ : ℝ → Fin n → ℝ}
    (hs₁ : L.IsJacobiSolOn h₁) (hs₂ : L.IsJacobiSolOn h₂) : L.IsJacobiSolOn (h₁ - h₂) := by
  rw [sub_eq_add_neg]; exact hs₁.add L (hs₂.neg L)

end JacobiOperator

end Papers.arxiv_1510_02762
