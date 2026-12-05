module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic

/-!
# Remote State Estimation System Model, Riccati Operators, and Problem Formulation

Discrete-time LTI remote state estimation model, Lyapunov and Riccati covariance operators
$h(X) = A X A^\top + Q$ and $\tilde{g}(X) = X - X C^\top (C X C^\top + R)^{-1} C X$,
steady-state error covariance $\overline{P}$, monotonicity and strict trace growth of
$h^t(\overline{P})$, two-level sensor transmission power schedules, holding-time covariance
representation, and the infinite-horizon constrained estimation optimization problem.

## Main declarations

- `Papers.arxiv_1506_07955.lyapunovOp`, `Papers.arxiv_1506_07955.riccatiMeasOp`,
  `Papers.arxiv_1506_07955.IsSteadyStateCov`: Lyapunov and Riccati measurement-update
  operators and steady-state covariance fixed-point predicate.
- `Papers.arxiv_1506_07955.lyapunovOp_iter_posSemidef_sub`,
  `Papers.arxiv_1506_07955.trace_lyapunovOp_iter_mono`,
  `Papers.arxiv_1506_07955.trace_lyapunovOp_iter_strictMono`: monotonicity and strict trace
  growth of $h^t(\overline{P})$ for $0 \le t_1 \le t_2$.
- `Papers.arxiv_1506_07955.PowerSchedule`, `Papers.arxiv_1506_07955.arrivalProcess`,
  `Papers.arxiv_1506_07955.holdingTime`, `Papers.arxiv_1506_07955.remoteErrorCov`,
  `Papers.arxiv_1506_07955.remoteErrorCov_eq_lyapunovOp_holdingTime`: two-level transmission
  schedules, packet arrival indicator, holding time since last successful arrival, and remote
  estimator covariance recursion.
- `Papers.arxiv_1506_07955.stepEnergy`, `Papers.arxiv_1506_07955.finiteEnergyAvg`,
  `Papers.arxiv_1506_07955.energyCost`, `Papers.arxiv_1506_07955.finiteEstimationAvg`,
  `Papers.arxiv_1506_07955.estimationCost`, `Papers.arxiv_1506_07955.IsFeasibleSchedule`:
  average energy consumption, finite-horizon and asymptotic trace covariance cost functionals,
  and Problem 2.2 feasibility.

## Source correspondence

- `fake_ACK_attack.tex` (`arXiv:1506.07955v1`), Section II: Eqs. (1)–(2) (LTI process and
  measurement dynamics), Eq. (5) (steady-state error covariance), Lemma 2.1 and Eqs. (6)–(7)
  (monotonicity and strict trace growth of $h^t(\overline{P})$), Eq. (8) (power schedule
  $\theta$), Eq. (10) (remote estimator error covariance recursion), Problem 2.2 (constrained
  infinite-horizon estimation optimization), Section IV-B Eq. (11) (holding time $\tau_k$),
  and Section V unnumbered display (empirical average $J_k(\theta)$).

## Formalization Notes

- For `trace_lyapunovOp_iter_strictMono` ($t_1 < t_2 \implies \mathrm{Tr}(h^{t_1}(\overline{P})) <
  \mathrm{Tr}(h^{t_2}(\overline{P}))$, Lemma 2.1 / Eq. (7)), the source states strict trace
  inequality under observability of $(A, C)$ and controllability of $(A, Q^{1/2})$ without
  requiring $A$ to be nonsingular; for singular $A$ (e.g., $A = 0, C = Q = R = 1,
  \overline{P} = 1/2$), $h^t(\overline{P}) = Q$ for all $t \ge 1$. Requiring `IsUnit A`
  (equivalently $\det A \ne 0$) or $h^{t_1 + 1}(\overline{P}) \ne h^{t_1}(\overline{P})$ makes
  the strict trace inequality hold unconditionally.
-/

public section

namespace Papers.arxiv_1506_07955

open Filter Matrix ProbabilityTheory

section Operators

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- Lyapunov time-update covariance operator $h(X) = A X A^\top + Q$. -/
def lyapunovOp (A : Matrix nx nx ℝ) (Q : Matrix nx nx ℝ) (X : Matrix nx nx ℝ) :
    Matrix nx nx ℝ :=
  kalmanTimeUpdateCov A (1 : Matrix nx nx ℝ) Q X

/-- Definitional unfolding of `lyapunovOp A Q X`. -/
lemma lyapunovOp_def (A Q X : Matrix nx nx ℝ) :
    lyapunovOp A Q X = A * X * Aᵀ + Q := by
  simp [lyapunovOp, kalmanTimeUpdateCov_def]

/-- Entrywise evaluation of `lyapunovOp A Q X`. -/
@[simp, grind =]
lemma lyapunovOp_apply (A Q X : Matrix nx nx ℝ) (i j : nx) :
    lyapunovOp A Q X i j = (A * X * Aᵀ + Q) i j := by
  rw [lyapunovOp_def]

/-- Riccati measurement-update covariance operator
$\tilde{g}(X) = X - X C^\top (C X C^\top + R)^{-1} C X$. -/
noncomputable def riccatiMeasOp (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (X : Matrix nx nx ℝ) :
    Matrix nx nx ℝ :=
  kalmanMeasUpdateCov C R X

/-- Definitional unfolding of `riccatiMeasOp C R X`. -/
lemma riccatiMeasOp_def (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (X : Matrix nx nx ℝ) :
    riccatiMeasOp C R X = (1 - kalmanFilterGain C R X * C) * X := by
  delta riccatiMeasOp; rfl

/-- `riccatiMeasOp C R X` in expanded subtraction form. -/
theorem riccatiMeasOp_eq_sub (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (X : Matrix nx nx ℝ) :
    riccatiMeasOp C R X = X - X * Cᵀ * (C * X * Cᵀ + R)⁻¹ * C * X := by
  rw [riccatiMeasOp, kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]

/-- Steady-state error covariance predicate: $\overline{P} \succeq 0$ and
$\tilde{g}(h(\overline{P})) = \overline{P}$. -/
def IsSteadyStateCov (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix ny ny ℝ) (Pbar : Matrix nx nx ℝ) : Prop :=
  Pbar.PosSemidef ∧ riccatiMeasOp C R (lyapunovOp A Q Pbar) = Pbar

/-- Unfolding lemma for `IsSteadyStateCov`. -/
@[simp, grind =]
lemma isSteadyStateCov_iff (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix ny ny ℝ) (Pbar : Matrix nx nx ℝ) :
    IsSteadyStateCov A C Q R Pbar ↔
      Pbar.PosSemidef ∧ riccatiMeasOp C R (lyapunovOp A Q Pbar) = Pbar := by
  delta IsSteadyStateCov; exact Iff.rfl

/-- `lyapunovOp A Q` preserves positive semidefiniteness when $Q \succeq 0$. -/
theorem posSemidef_lyapunovOp {A Q X : Matrix nx nx ℝ} (hQ : Q.PosSemidef) (hX : X.PosSemidef) :
    (lyapunovOp A Q X).PosSemidef := by
  simpa [lyapunovOp] using posSemidef_kalmanTimeUpdateCov A (1 : Matrix nx nx ℝ) hX hQ

/-- Iterates `(lyapunovOp A Q)^[k] Pbar` remain positive semidefinite for all $k \in \mathbb{N}$. -/
theorem posSemidef_lyapunovOp_iter {A Q Pbar : Matrix nx nx ℝ} (hQ : Q.PosSemidef)
    (hP : Pbar.PosSemidef) (k : ℕ) :
    ((lyapunovOp A Q)^[k] Pbar).PosSemidef := by
  induction k with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact posSemidef_lyapunovOp hQ ih

/-- Monotonicity of `lyapunovOp A Q` in the positive semidefinite difference order. -/
theorem posSemidef_lyapunovOp_sub {A Q X₁ X₂ : Matrix nx nx ℝ} (h : (X₂ - X₁).PosSemidef) :
    (lyapunovOp A Q X₂ - lyapunovOp A Q X₁).PosSemidef := by
  have heq : lyapunovOp A Q X₂ - lyapunovOp A Q X₁ = A * (X₂ - X₁) * Aᵀ := by
    rw [lyapunovOp_def, lyapunovOp_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [heq]
  exact h.mul_mul_conjTranspose_same A

/-- One-step inequality $h(\overline{P}) - \overline{P} \succeq 0$ for any steady-state
covariance $\overline{P}$ when $Q \succeq 0$ and $R \succ 0$. -/
theorem posSemidef_lyapunovOp_sub_self {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar) :
    (lyapunovOp A Q Pbar - Pbar).PosSemidef := by
  set Y := lyapunovOp A Q Pbar
  have hY : Y.PosSemidef := posSemidef_lyapunovOp hQ hss.1
  have hquad : riccatiMeasOp C R Y =
      Y - kalmanFilterGain C R Y * kalmanInnovCov C R Y * (kalmanFilterGain C R Y)ᵀ :=
    kalmanMeasUpdateCov_eq_sub_quad C hY hR
  have hdiff : Y - Pbar =
      kalmanFilterGain C R Y * kalmanInnovCov C R Y * (kalmanFilterGain C R Y)ᵀ := by
    have hfp : riccatiMeasOp C R Y = Pbar := hss.2
    rw [← hfp, hquad, sub_sub_cancel]
  rw [hdiff]
  exact (posDef_kalmanInnovCov C hY hR).posSemidef.mul_mul_conjTranspose_same
    (kalmanFilterGain C R Y)

/-- Successive difference identity $(h^{k+1}(\overline{P}) - h^k(\overline{P})) =
A^k (h(\overline{P}) - \overline{P}) (A^\top)^k$. -/
theorem lyapunovOp_iter_succ_sub (A Q Pbar : Matrix nx nx ℝ) (k : ℕ) :
    (lyapunovOp A Q)^[k + 1] Pbar - (lyapunovOp A Q)^[k] Pbar =
      A ^ k * (lyapunovOp A Q Pbar - Pbar) * (Aᵀ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (lyapunovOp A Q)^[k + 2] Pbar - (lyapunovOp A Q)^[k + 1] Pbar =
        A * ((lyapunovOp A Q)^[k + 1] Pbar - (lyapunovOp A Q)^[k] Pbar) * Aᵀ := by
      rw [Function.iterate_succ_apply' (lyapunovOp A Q) (k + 1),
        Function.iterate_succ_apply' (lyapunovOp A Q) k, lyapunovOp_def, lyapunovOp_def,
        Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hstep, ih, pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]

/-- Positive semidefinite ordering $h^{t_1}(\overline{P}) \le h^{t_2}(\overline{P})$ for
$0 \le t_1 \le t_2$. -/
theorem lyapunovOp_iter_posSemidef_sub {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    ((lyapunovOp A Q)^[t₂] Pbar - (lyapunovOp A Q)^[t₁] Pbar).PosSemidef := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero =>
    simpa using Matrix.PosSemidef.zero
  | succ d ih =>
    have hdecomp : (lyapunovOp A Q)^[t₁ + (d + 1)] Pbar - (lyapunovOp A Q)^[t₁] Pbar =
        ((lyapunovOp A Q)^[t₁ + d + 1] Pbar - (lyapunovOp A Q)^[t₁ + d] Pbar) +
          ((lyapunovOp A Q)^[t₁ + d] Pbar - (lyapunovOp A Q)^[t₁] Pbar) := by
      abel_nf
    rw [hdecomp]
    have h1 : ((lyapunovOp A Q)^[t₁ + d + 1] Pbar - (lyapunovOp A Q)^[t₁ + d] Pbar).PosSemidef := by
      rw [lyapunovOp_iter_succ_sub, ← Matrix.transpose_pow]
      exact (posSemidef_lyapunovOp_sub_self hQ hR hss).mul_mul_conjTranspose_same (A ^ (t₁ + d))
    exact h1.add ih

omit [DecidableEq nx] in
/-- Nonnegative trace of any positive semidefinite real matrix. -/
theorem trace_nonneg_of_posSemidef {M : Matrix nx nx ℝ} (hM : M.PosSemidef) :
    0 ≤ M.trace :=
  hM.trace_nonneg

private lemma sum_two_pair_terms {α : Type*} [Fintype α]
    {i j : α} (hij : i ≠ j) (f : α → ℝ) (hf : ∀ x, x ≠ i → x ≠ j → f x = 0) :
    ∑ x : α, f x = f i + f j := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
    Finset.sum_eq_zero, add_zero]
  intro x hx
  simp only [Finset.mem_erase] at hx
  exact hf x hx.2.1 hx.1

omit [DecidableEq nx] in
/-- A positive semidefinite real matrix with zero trace is identically zero. -/
theorem eq_zero_of_posSemidef_of_trace_eq_zero {M : Matrix nx nx ℝ} (hM : M.PosSemidef)
    (htr : M.trace = 0) : M = 0 := by
  classical
  have hdiag0 : ∀ i : nx, M i i = 0 := by
    have hsum : ∑ i : nx, M i i = 0 := by simpa [Matrix.trace] using htr
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hM.diag_nonneg)] at hsum
    exact fun i ↦ hsum i (Finset.mem_univ i)
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag0 i
  · have hq (t : ℝ) : 0 ≤ t ^ 2 * M i i + 2 * t * M i j + M j j := by
      let v : nx → ℝ := fun l ↦ if l = i then t else if l = j then 1 else 0
      have hv : 0 ≤ star v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_nonneg v
      have hsym : M j i = M i j := by
        have := congrFun (congrFun hM.1.eq i) j
        simpa using this
      simp only [v, star_trivial, dotProduct, Matrix.mulVec] at hv
      have hinner (a : nx) :
          ((if a = i then t else if a = j then 1 else 0) * ∑ b : nx, M a b *
            (if b = i then t else if b = j then 1 else 0)) =
            (if a = i then t else if a = j then 1 else 0) * (M a i * t + M a j) := by
        rw [Finset.mul_sum, sum_two_pair_terms hij _ (fun b hb1 hb2 ↦ by simp [hb1, hb2])]
        by_cases hai : a = i
        · simp [hai, Ne.symm hij]; ring
        · by_cases haj : a = j
          · simp [haj, Ne.symm hij]
          · simp [hai, haj]
      have hv' : 0 ≤ ∑ a : nx,
          (if a = i then t else if a = j then 1 else 0) * (M a i * t + M a j) := by
        refine le_trans hv (le_of_eq ?_)
        exact Finset.sum_congr rfl fun a _ ↦ hinner a
      rw [sum_two_pair_terms hij _ (fun a ha1 ha2 ↦ by simp [ha1, ha2])] at hv'
      simp only [↓reduceIte, Ne.symm hij, hsym] at hv'
      linarith
    rw [hdiag0 i, hdiag0 j] at hq
    rw [Matrix.zero_apply]
    have h1 := hq 1
    have hm1 := hq (-1)
    linarith

/-- Monotonicity of $\mathrm{Tr}(h^t(\overline{P}))$ for $0 \le t_1 \le t_2$. -/
theorem trace_lyapunovOp_iter_mono {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    ((lyapunovOp A Q)^[t₁] Pbar).trace ≤ ((lyapunovOp A Q)^[t₂] Pbar).trace := by
  have hsub := trace_nonneg_of_posSemidef (lyapunovOp_iter_posSemidef_sub hQ hR hss ht)
  rw [Matrix.trace_sub] at hsub
  linarith

private lemma posSemidef_mul_self_transpose {m k : Type*} [Fintype k] [Finite m]
    (M : Matrix m k ℝ) : (M * Mᵀ).PosSemidef := by
  simpa using Matrix.posSemidef_self_mul_conjTranspose M

private lemma mul_posSemidef_eq_zero_of_diag_eq_zero {m k : Type*} [Fintype k]
    {P : Matrix k k ℝ} (hP : P.PosSemidef) (M : Matrix m k ℝ)
    (hdiag : ∀ i : m, (M * P * Mᵀ) i i = 0) : M * P = 0 := by
  have hPT : P * Mᵀ = 0 := by
    ext j i
    let row_i : k → ℝ := fun l ↦ M i l
    have hPsym : ∀ a b : k, P a b = P b a := fun a b ↦
      by simpa using congrFun (congrFun hP.1.eq b) a
    have hi : ∑ a : k, ∑ b : k, M i a * P a b * M i b = 0 := by
      have h0 := hdiag i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h0
      rw [Finset.sum_comm]; exact h0
    have hqf : star row_i ⬝ᵥ (P *ᵥ row_i) = 0 := by
      simp only [row_i, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ hi
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hPsym a b]; ring
    have hProw : P *ᵥ row_i = 0 := (hP.dotProduct_mulVec_zero_iff).mp hqf
    have hcomp := congrFun hProw j
    simpa [row_i, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hcomp
  have htr := congrArg Matrix.transpose hPT
  simpa [Matrix.transpose_mul, hP.isHermitian.isSymm.eq] using htr

/-- Under observability of $(A, C)$, controllability of $(A, B)$ with $Q = B B^\top$, and
nonemptiness of the state space, $h(\overline{P}) \ne \overline{P}$. -/
theorem lyapunovOp_ne_self_of_observable_controllable [Nonempty nx] {nw : Type*} [Fintype nw]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ} (hobs : Matrix.IsObservable A C)
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef)
    (hss : IsSteadyStateCov A C (B * Bᵀ) R Pbar) :
    lyapunovOp A (B * Bᵀ) Pbar ≠ Pbar := by
  intro heq
  have hgain_eq : riccatiMeasOp C R Pbar = Pbar := by simpa [heq] using hss.2
  have hquad : riccatiMeasOp C R Pbar =
      Pbar - kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar * (kalmanFilterGain C R Pbar)ᵀ :=
    kalmanMeasUpdateCov_eq_sub_quad C hss.1 hR
  have hKSK : kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar *
      (kalmanFilterGain C R Pbar)ᵀ = 0 := by
    have h1 : Pbar - kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar *
        (kalmanFilterGain C R Pbar)ᵀ = Pbar := hquad.symm.trans hgain_eq
    calc kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar * (kalmanFilterGain C R Pbar)ᵀ
      _ = Pbar - (Pbar - kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar *
            (kalmanFilterGain C R Pbar)ᵀ) := by rw [sub_sub_cancel]
      _ = Pbar - Pbar := by rw [h1]
      _ = 0 := sub_self Pbar
  have hS_unit : IsUnit (kalmanInnovCov C R Pbar) := isUnit_kalmanInnovCov C hss.1 hR
  have hK_zero : kalmanFilterGain C R Pbar = 0 := by
    have hKS_def : kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar = Pbar * Cᵀ :=
      kalmanFilterGain_mul_kalmanInnovCov C hS_unit
    have hK_eq : kalmanFilterGain C R Pbar = Pbar * Cᵀ * (kalmanInnovCov C R Pbar)⁻¹ :=
      kalmanFilterGain_eq_mul_inv_kalmanInnovCov C R Pbar
    have hSinv_pos : (kalmanInnovCov C R Pbar)⁻¹.PosDef :=
      (posDef_kalmanInnovCov C hss.1 hR).inv
    have hquad0 : (Pbar * Cᵀ) * (kalmanInnovCov C R Pbar)⁻¹ * (Pbar * Cᵀ)ᵀ = 0 := by
      calc (Pbar * Cᵀ) * (kalmanInnovCov C R Pbar)⁻¹ * (Pbar * Cᵀ)ᵀ
        _ = (kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar) *
              (kalmanInnovCov C R Pbar)⁻¹ *
              (kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar)ᵀ := by rw [hKS_def]
        _ = kalmanFilterGain C R Pbar *
              (kalmanInnovCov C R Pbar * (kalmanInnovCov C R Pbar)⁻¹) *
              (kalmanInnovCov C R Pbar)ᵀ * (kalmanFilterGain C R Pbar)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = kalmanFilterGain C R Pbar * kalmanInnovCov C R Pbar *
              (kalmanFilterGain C R Pbar)ᵀ := by
            have hinv : kalmanInnovCov C R Pbar * (kalmanInnovCov C R Pbar)⁻¹ = 1 :=
              Matrix.mul_nonsing_inv _
                ((kalmanInnovCov C R Pbar).isUnit_iff_isUnit_det.mp hS_unit)
            have hSsym : (kalmanInnovCov C R Pbar)ᵀ = kalmanInnovCov C R Pbar :=
              (posDef_kalmanInnovCov C hss.1 hR).isHermitian.isSymm
            rw [hinv, Matrix.mul_one, hSsym]
        _ = 0 := hKSK
    have hPC0 : Pbar * Cᵀ = 0 := by
      ext i j
      have hSinv_sym : ∀ a b : ny,
          (kalmanInnovCov C R Pbar)⁻¹ a b = (kalmanInnovCov C R Pbar)⁻¹ b a := fun a b ↦
        by simpa using congrFun (congrFun hSinv_pos.isHermitian.eq b) a
      have hd : ∑ a : ny, ∑ b : ny,
          (Pbar * Cᵀ) i a * (kalmanInnovCov C R Pbar)⁻¹ a b * (Pbar * Cᵀ) i b = 0 := by
        have h0 : ((Pbar * Cᵀ) * (kalmanInnovCov C R Pbar)⁻¹ * (Pbar * Cᵀ)ᵀ) i i = 0 := by
          rw [hquad0, Matrix.zero_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h0
        rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        exact h0
      let row_i : ny → ℝ := fun l ↦ (Pbar * Cᵀ) i l
      have hqf : star row_i ⬝ᵥ ((kalmanInnovCov C R Pbar)⁻¹ *ᵥ row_i) = 0 := by
        simp only [row_i, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Eq.trans ?_ hd
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hSinv_sym a b]; ring
      have hSinv_row : (kalmanInnovCov C R Pbar)⁻¹ *ᵥ row_i = 0 :=
        (hSinv_pos.posSemidef.dotProduct_mulVec_zero_iff).mp hqf
      have hrow0 : row_i = 0 :=
        hSinv_pos.mulVec_injective (by simpa using hSinv_row)
      exact congrFun hrow0 j
    rw [hK_eq, hPC0, Matrix.zero_mul]
  have hPC : Pbar * Cᵀ = 0 := by
    rw [← kalmanFilterGain_mul_kalmanInnovCov C hS_unit, hK_zero, Matrix.zero_mul]
  have hCP : C * Pbar = 0 := by
    have := congrArg Matrix.transpose hPC
    simpa [Matrix.transpose_mul, hss.1.isHermitian.isSymm.eq] using this
  have h1 : A * Pbar * Aᵀ + B * Bᵀ = Pbar := by simpa [lyapunovOp_def] using heq
  have hCA_ind : ∀ k : ℕ, C * A ^ k * Pbar = 0 ∧ C * A ^ k * B = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      have hClyap : C * (A * Pbar * Aᵀ + B * Bᵀ) * Cᵀ = 0 := by
        rw [h1, Matrix.mul_assoc, hPC, Matrix.mul_zero]
      have h1_psd : ((C * A) * Pbar * (C * A)ᵀ).PosSemidef :=
        hss.1.mul_mul_conjTranspose_same (C * A)
      have h2_psd : ((C * B) * (C * B)ᵀ).PosSemidef := posSemidef_mul_self_transpose (C * B)
      have hsum0 : (C * A) * Pbar * (C * A)ᵀ + (C * B) * (C * B)ᵀ = 0 := by
        have hexp : C * (A * Pbar * Aᵀ + B * Bᵀ) * Cᵀ =
            (C * A) * Pbar * (C * A)ᵀ + (C * B) * (C * B)ᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        rwa [← hexp]
      have hCB0 : C * B = 0 := by
        have htr : ((C * B) * (C * B)ᵀ).trace = 0 := by
          rw [Matrix.trace]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hdl : ((C * A) * Pbar * (C * A)ᵀ).diag l + ((C * B) * (C * B)ᵀ).diag l = 0 := by
            simpa [Matrix.diag] using congrFun (congrFun hsum0 l) l
          have hn1 : 0 ≤ ((C * A) * Pbar * (C * A)ᵀ).diag l := h1_psd.diag_nonneg
          have hn2 : 0 ≤ ((C * B) * (C * B)ᵀ).diag l := h2_psd.diag_nonneg
          linarith
        exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by simpa using htr)
      exact ⟨hCP, hCB0⟩
    | succ k ih =>
      obtain ⟨ihP, _⟩ := ih
      have hCA_step : C * A ^ k * (A * Pbar * Aᵀ + B * Bᵀ) * (C * A ^ k)ᵀ = 0 := by
        calc C * A ^ k * (A * Pbar * Aᵀ + B * Bᵀ) * (C * A ^ k)ᵀ
          _ = (C * A ^ k * (A * Pbar * Aᵀ + B * Bᵀ)) * (C * A ^ k)ᵀ := rfl
          _ = (C * A ^ k * Pbar) * (C * A ^ k)ᵀ := by rw [h1]
          _ = 0 := by rw [ihP, Matrix.zero_mul]
      have h1_psd : ((C * A ^ (k + 1)) * Pbar * (C * A ^ (k + 1))ᵀ).PosSemidef :=
        hss.1.mul_mul_conjTranspose_same (C * A ^ (k + 1))
      have h2_psd : ((C * A ^ k * B) * (C * A ^ k * B)ᵀ).PosSemidef :=
        posSemidef_mul_self_transpose (C * A ^ k * B)
      have hexp : C * A ^ k * (A * Pbar * Aᵀ + B * Bᵀ) * (C * A ^ k)ᵀ =
          (C * A ^ (k + 1)) * Pbar * (C * A ^ (k + 1))ᵀ +
            (C * A ^ k * B) * (C * A ^ k * B)ᵀ := by
        simp only [pow_succ, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      have hsum0 : (C * A ^ (k + 1)) * Pbar * (C * A ^ (k + 1))ᵀ +
          (C * A ^ k * B) * (C * A ^ k * B)ᵀ = 0 := hexp.symm.trans hCA_step
      have hCAB0 : C * A ^ k * B = 0 := by
        have htr : ((C * A ^ k * B) * (C * A ^ k * B)ᵀ).trace = 0 := by
          rw [Matrix.trace]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hdl : ((C * A ^ (k + 1)) * Pbar * (C * A ^ (k + 1))ᵀ).diag l +
              ((C * A ^ k * B) * (C * A ^ k * B)ᵀ).diag l = 0 := by
            simpa [Matrix.diag] using congrFun (congrFun hsum0 l) l
          have hn1 : 0 ≤ ((C * A ^ (k + 1)) * Pbar * (C * A ^ (k + 1))ᵀ).diag l :=
            h1_psd.diag_nonneg
          have hn2 : 0 ≤ ((C * A ^ k * B) * (C * A ^ k * B)ᵀ).diag l := h2_psd.diag_nonneg
          linarith
        exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by simpa using htr)
      have hCAP0 : C * A ^ (k + 1) * Pbar = 0 := by
        refine mul_posSemidef_eq_zero_of_diag_eq_zero hss.1 (C * A ^ (k + 1)) fun l ↦ ?_
        have hdl : ((C * A ^ (k + 1)) * Pbar * (C * A ^ (k + 1))ᵀ) l l +
            ((C * A ^ k * B) * (C * A ^ k * B)ᵀ) l l = 0 := by
          simpa using congrFun (congrFun hsum0 l) l
        have h2l : ((C * A ^ k * B) * (C * A ^ k * B)ᵀ) l l = 0 := by simp [hCAB0]
        linarith
      have hCAB_next : C * A ^ (k + 1) * B = 0 := by
        have hstep1 : C * A ^ (k + 1) * (A * Pbar * Aᵀ + B * Bᵀ) * (C * A ^ (k + 1))ᵀ = 0 := by
          calc C * A ^ (k + 1) * (A * Pbar * Aᵀ + B * Bᵀ) * (C * A ^ (k + 1))ᵀ
            _ = (C * A ^ (k + 1) * (A * Pbar * Aᵀ + B * Bᵀ)) * (C * A ^ (k + 1))ᵀ := rfl
            _ = (C * A ^ (k + 1) * Pbar) * (C * A ^ (k + 1))ᵀ := by rw [h1]
            _ = 0 := by rw [hCAP0, Matrix.zero_mul]
        have h1_next : ((C * A ^ (k + 2)) * Pbar * (C * A ^ (k + 2))ᵀ).PosSemidef :=
          hss.1.mul_mul_conjTranspose_same (C * A ^ (k + 2))
        have h2_next : ((C * A ^ (k + 1) * B) * (C * A ^ (k + 1) * B)ᵀ).PosSemidef :=
          posSemidef_mul_self_transpose (C * A ^ (k + 1) * B)
        have hexp_next : C * A ^ (k + 1) * (A * Pbar * Aᵀ + B * Bᵀ) * (C * A ^ (k + 1))ᵀ =
            (C * A ^ (k + 2)) * Pbar * (C * A ^ (k + 2))ᵀ +
              (C * A ^ (k + 1) * B) * (C * A ^ (k + 1) * B)ᵀ := by
          simp only [pow_succ A (k + 1), Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
            Matrix.mul_assoc]
        have hsum_next := hexp_next.symm.trans hstep1
        have htr : ((C * A ^ (k + 1) * B) * (C * A ^ (k + 1) * B)ᵀ).trace = 0 := by
          rw [Matrix.trace]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hdl : ((C * A ^ (k + 2)) * Pbar * (C * A ^ (k + 2))ᵀ).diag l +
              ((C * A ^ (k + 1) * B) * (C * A ^ (k + 1) * B)ᵀ).diag l = 0 := by
            simpa [Matrix.diag] using congrFun (congrFun hsum_next l) l
          have hn1 : 0 ≤ ((C * A ^ (k + 2)) * Pbar * (C * A ^ (k + 2))ᵀ).diag l :=
            h1_next.diag_nonneg
          have hn2 : 0 ≤ ((C * A ^ (k + 1) * B) * (C * A ^ (k + 1) * B)ᵀ).diag l :=
            h2_next.diag_nonneg
          linarith
        exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (by simpa using htr)
      exact ⟨hCAP0, hCAB_next⟩
  have hobs_all : ∀ x : nx → ℝ, ∀ m : ℕ, (C * A ^ m) *ᵥ x = 0 := by
    intro x m
    obtain ⟨N, u, hu⟩ := (Matrix.isControllable_iff_forall_exists_control_zero.mp hctrl) x
    rw [← hu, ← Matrix.forcedResponseLinearMap_apply, Matrix.forcedResponseLinearMap_eq_sum,
      Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc C (A ^ m), ← pow_add,
      (hCA_ind (m + (N - 1 - k))).2, Matrix.zero_mulVec]
  obtain ⟨x₀⟩ := ‹Nonempty nx›
  have h10 : (1 : nx → ℝ) = 0 :=
    (Matrix.isObservable_iff_forall_eq_zero.mp hobs) 1 (hobs_all 1)
  exact one_ne_zero (congrFun h10 x₀)

/-- Strict trace monotonicity $\mathrm{Tr}(h^{t_1}(\overline{P})) <
\mathrm{Tr}(h^{t_2}(\overline{P}))$ for $0 \le t_1 < t_2$ when $A$ is invertible and
$h(\overline{P}) \ne \overline{P}$. -/
theorem trace_lyapunovOp_iter_strictMono_of_isUnit {A : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Pbar : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hss : IsSteadyStateCov A C Q R Pbar)
    (hA : IsUnit A) (hne : lyapunovOp A Q Pbar ≠ Pbar)
    {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    ((lyapunovOp A Q)^[t₁] Pbar).trace < ((lyapunovOp A Q)^[t₂] Pbar).trace := by
  have hle : ((lyapunovOp A Q)^[t₁ + 1] Pbar).trace ≤ ((lyapunovOp A Q)^[t₂] Pbar).trace :=
    trace_lyapunovOp_iter_mono hQ hR hss (Nat.succ_le_of_lt ht)
  suffices hstep : ((lyapunovOp A Q)^[t₁] Pbar).trace < ((lyapunovOp A Q)^[t₁ + 1] Pbar).trace by
    exact lt_of_lt_of_le hstep hle
  have hpsd : ((lyapunovOp A Q)^[t₁ + 1] Pbar - (lyapunovOp A Q)^[t₁] Pbar).PosSemidef :=
    lyapunovOp_iter_posSemidef_sub hQ hR hss (Nat.le_succ t₁)
  have hnonneg : 0 ≤ ((lyapunovOp A Q)^[t₁ + 1] Pbar - (lyapunovOp A Q)^[t₁] Pbar).trace :=
    trace_nonneg_of_posSemidef hpsd
  have hne_tr : ((lyapunovOp A Q)^[t₁ + 1] Pbar - (lyapunovOp A Q)^[t₁] Pbar).trace ≠ 0 := by
    intro htr0
    have hdiff0 := eq_zero_of_posSemidef_of_trace_eq_zero hpsd htr0
    rw [lyapunovOp_iter_succ_sub] at hdiff0
    have hAt : IsUnit (A ^ t₁) := hA.pow t₁
    have hAtT : IsUnit ((Aᵀ) ^ t₁) := by
      rw [← Matrix.transpose_pow]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hAt)
    have h1 : A ^ t₁ * (lyapunovOp A Q Pbar - Pbar) = 0 :=
      (IsUnit.mul_left_eq_zero hAtT).mp hdiff0
    have h2 : lyapunovOp A Q Pbar - Pbar = 0 :=
      (IsUnit.mul_right_eq_zero hAt).mp h1
    exact hne (sub_eq_zero.mp h2)
  rw [Matrix.trace_sub] at hnonneg hne_tr
  linarith [lt_of_le_of_ne hnonneg (Ne.symm hne_tr)]

/-- Full Lemma 2.1: strict trace monotonicity $\mathrm{Tr}(h^{t_1}(\overline{P})) <
\mathrm{Tr}(h^{t_2}(\overline{P}))$ for $0 \le t_1 < t_2$ under observability of $(A, C)$,
controllability of $(A, B)$ with $Q = B B^\top$, invertibility of $A$, and `Nonempty nx`. -/
theorem trace_lyapunovOp_iter_strictMono [Nonempty nx] {nw : Type*} [Fintype nw]
    {A : Matrix nx nx ℝ} {B : Matrix nx nw ℝ} {C : Matrix ny nx ℝ} {R : Matrix ny ny ℝ}
    {Pbar : Matrix nx nx ℝ} (hA : IsUnit A) (hobs : Matrix.IsObservable A C)
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef)
    (hss : IsSteadyStateCov A C (B * Bᵀ) R Pbar) {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    ((lyapunovOp A (B * Bᵀ))^[t₁] Pbar).trace <
      ((lyapunovOp A (B * Bᵀ))^[t₂] Pbar).trace :=
  trace_lyapunovOp_iter_strictMono_of_isUnit
    (posSemidef_mul_self_transpose B) hR hss hA
    (lyapunovOp_ne_self_of_observable_controllable hobs hctrl hR hss) ht

end Operators

section SchedulesAndCost

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Sensor transmission power schedule $\theta = (\gamma_1, \gamma_2, \dots)$ indexed by
0-based step `k : ℕ`, where `true` denotes high energy $\Delta$ and `false` denotes low energy
$\delta$. -/
abbrev PowerSchedule := ℕ → Bool

/-- Packet arrival indicator $\lambda_{k+1} = \gamma_{k+1} \lor \xi_{k+1}$ given sensor schedule
`θ` and low-power Bernoulli channel realization `ξ : ℕ → Bool`. -/
def arrivalProcess (θ : PowerSchedule) (ξ : ℕ → Bool) (k : ℕ) : Bool :=
  θ k || ξ k

@[simp, grind =]
lemma arrivalProcess_apply (θ : PowerSchedule) (ξ : ℕ → Bool) (k : ℕ) :
    arrivalProcess θ ξ k = (θ k || ξ k) := by
  delta arrivalProcess; rfl

/-- Holding time $\tau_k$ since the most recent successful packet arrival (`0` when the current
packet arrives, incremented by `1` on each dropout). -/
def holdingTime (lam : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec 0 (fun k ih ↦ if lam k then 0 else ih + 1)

@[simp]
lemma holdingTime_zero (lam : ℕ → Bool) : holdingTime lam 0 = 0 := by
  delta holdingTime; rfl

@[simp]
lemma holdingTime_succ (lam : ℕ → Bool) (k : ℕ) :
    holdingTime lam (k + 1) = if lam k then 0 else holdingTime lam k + 1 := by
  delta holdingTime; rfl

/-- Remote estimator error covariance recursion $P_k$: resets to $\overline{P}$ upon arrival
and applies $h(P_{k-1})$ upon dropout. -/
def remoteErrorCov (A Q Pbar : Matrix nx nx ℝ) (lam : ℕ → Bool) : ℕ → Matrix nx nx ℝ :=
  Nat.rec Pbar (fun k ih ↦ if lam k then Pbar else lyapunovOp A Q ih)

@[simp]
lemma remoteErrorCov_zero (A Q Pbar : Matrix nx nx ℝ) (lam : ℕ → Bool) :
    remoteErrorCov A Q Pbar lam 0 = Pbar := by
  delta remoteErrorCov; rfl

@[simp]
lemma remoteErrorCov_succ (A Q Pbar : Matrix nx nx ℝ) (lam : ℕ → Bool) (k : ℕ) :
    remoteErrorCov A Q Pbar lam (k + 1) =
      if lam k then Pbar else lyapunovOp A Q (remoteErrorCov A Q Pbar lam k) := by
  delta remoteErrorCov; rfl

/-- Closed-form holding-time representation $P_k = h^{\tau_k}(\overline{P})$ for all $k$. -/
theorem remoteErrorCov_eq_lyapunovOp_holdingTime (A Q Pbar : Matrix nx nx ℝ) (lam : ℕ → Bool)
    (k : ℕ) :
    remoteErrorCov A Q Pbar lam k = (lyapunovOp A Q)^[holdingTime lam k] Pbar := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [remoteErrorCov_succ, holdingTime_succ]
    split_ifs with h
    · simp
    · rw [ih, Function.iterate_succ_apply']

/-- Pathwise monotonicity of holding time under componentwise schedule ordering. -/
theorem holdingTime_le_of_arrival_le {lam₁ lam₂ : ℕ → Bool} (h : ∀ k, lam₂ k → lam₁ k) (k : ℕ) :
    holdingTime lam₁ k ≤ holdingTime lam₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [holdingTime_succ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · exact absurd (h k h2) h1
    · exact Nat.succ_le_succ ih

/-- Single-step transmission energy given high-power cost `Δ`, low-power cost `δ`, and
action `b : Bool`. -/
def stepEnergy (Δ δ : ℝ) (b : Bool) : ℝ :=
  if b then Δ else δ

@[simp, grind =]
lemma stepEnergy_true (Δ δ : ℝ) : stepEnergy Δ δ true = Δ := by
  delta stepEnergy; rfl

@[simp, grind =]
lemma stepEnergy_false (Δ δ : ℝ) : stepEnergy Δ δ false = δ := by
  delta stepEnergy; rfl

/-- Finite-horizon average energy consumption $\frac{1}{T} \sum_{k=0}^{T-1} E(\gamma_k)$ of a
deterministic schedule `θ`. -/
noncomputable def finiteEnergyAvg (Δ δ : ℝ) (θ : PowerSchedule) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, stepEnergy Δ δ (θ k)

/-- Definitional unfolding of `finiteEnergyAvg`. -/
lemma finiteEnergyAvg_def (Δ δ : ℝ) (θ : PowerSchedule) (T : ℕ) :
    finiteEnergyAvg Δ δ θ T = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, stepEnergy Δ δ (θ k) := by
  delta finiteEnergyAvg; rfl

/-- Asymptotic average energy consumption $\Phi(\theta) = \limsup_{T \to \infty}
\frac{1}{T} \sum_{k=0}^{T-1} E(\gamma_k)$. -/
noncomputable def energyCost (Δ δ : ℝ) (θ : PowerSchedule) : ℝ :=
  limsup (finiteEnergyAvg Δ δ θ) atTop

/-- Definitional unfolding of `energyCost`. -/
lemma energyCost_def (Δ δ : ℝ) (θ : PowerSchedule) :
    energyCost Δ δ θ = limsup (finiteEnergyAvg Δ δ θ) atTop := by
  delta energyCost; rfl

/-- Finite-horizon empirical average trace covariance $J_T(\theta) =
\frac{1}{T} \sum_{k=1}^{T} \mathrm{Tr}(\mathbb{E}[P_k])$. -/
noncomputable def finiteEstimationAvg (expectedTrace : ℕ → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, expectedTrace (k + 1)

/-- Definitional unfolding of `finiteEstimationAvg`. -/
lemma finiteEstimationAvg_def (expectedTrace : ℕ → ℝ) (T : ℕ) :
    finiteEstimationAvg expectedTrace T =
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, expectedTrace (k + 1) := by
  delta finiteEstimationAvg; rfl

/-- Asymptotic average estimation error covariance trace $J(\theta) =
\limsup_{T \to \infty} J_T(\theta)$. -/
noncomputable def estimationCost (expectedTrace : ℕ → ℝ) : ℝ :=
  limsup (finiteEstimationAvg expectedTrace) atTop

/-- Definitional unfolding of `estimationCost`. -/
lemma estimationCost_def (expectedTrace : ℕ → ℝ) :
    estimationCost expectedTrace = limsup (finiteEstimationAvg expectedTrace) atTop := by
  delta estimationCost; rfl

/-- Energy feasibility constraint $\Phi(\theta) \le \Psi$ in Problem 2.2. -/
def IsFeasibleSchedule (Δ δ Ψ : ℝ) (θ : PowerSchedule) : Prop :=
  energyCost Δ δ θ ≤ Ψ

/-- Unfolding lemma for `IsFeasibleSchedule`. -/
@[simp, grind =]
lemma isFeasibleSchedule_iff (Δ δ Ψ : ℝ) (θ : PowerSchedule) :
    IsFeasibleSchedule Δ δ Ψ θ ↔ energyCost Δ δ θ ≤ Ψ := by
  delta IsFeasibleSchedule; exact Iff.rfl

/-- Boundedness of finite-horizon averages when `0 ≤ expectedTrace k ≤ B` for all `k`. -/
theorem isBoundedUnder_finiteEstimationAvg {expectedTrace : ℕ → ℝ} {B : ℝ}
    (h0 : ∀ k, 0 ≤ expectedTrace k) (hB : ∀ k, expectedTrace k ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop (finiteEstimationAvg expectedTrace) ∧
      IsBoundedUnder (· ≥ ·) atTop (finiteEstimationAvg expectedTrace) := by
  have hB0 : 0 ≤ B := le_trans (h0 0) (hB 0)
  refine ⟨⟨B, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩,
    ⟨0, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩⟩
  · rw [finiteEstimationAvg, one_div]
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsum : ∑ k ∈ Finset.range T, expectedTrace (k + 1) ≤ T * B := by
      calc ∑ k ∈ Finset.range T, expectedTrace (k + 1)
        _ ≤ ∑ _ ∈ Finset.range T, B := Finset.sum_le_sum fun k _ ↦ hB (k + 1)
        _ = T * B := by simp
    calc (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, expectedTrace (k + 1)
      _ ≤ (T : ℝ)⁻¹ * (T * B) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
      _ = B := inv_mul_cancel_left₀ hTpos.ne' B
  · rw [finiteEstimationAvg, one_div]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun k _ ↦ h0 (k + 1))

/-- Comparison of asymptotic estimation costs under pointwise dominance of expected traces. -/
theorem estimationCost_le_of_pointwise_le {tr₁ tr₂ : ℕ → ℝ} {B : ℝ}
    (h0 : ∀ k, 0 ≤ tr₁ k) (hB : ∀ k, tr₂ k ≤ B) (hle : ∀ k, tr₁ k ≤ tr₂ k) :
    estimationCost tr₁ ≤ estimationCost tr₂ := by
  have h0₂ : ∀ k, 0 ≤ tr₂ k := fun k ↦ le_trans (h0 k) (hle k)
  refine limsup_le_limsup ?_
    (isBoundedUnder_finiteEstimationAvg h0 hB0_bound).2.isCoboundedUnder_le
    (isBoundedUnder_finiteEstimationAvg h0₂ hB).1
  refine Filter.Eventually.of_forall fun T ↦ ?_
  rw [finiteEstimationAvg, finiteEstimationAvg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hle (k + 1))
    (by positivity)
where
  hB0_bound : ∀ k, tr₁ k ≤ B := fun k ↦ le_trans (hle k) (hB k)

end SchedulesAndCost

end Papers.arxiv_1506_07955
