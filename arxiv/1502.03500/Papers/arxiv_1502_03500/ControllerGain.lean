module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Yongcan Cao, Xiaofeng Wang,
   David W. Casbeer, "Decentralized Event-Triggered Consensus of Linear Multi-agent Systems
   under Directed Graphs", arXiv:1502.03500v1, https://arxiv.org/abs/1502.03500v1. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Papers.arxiv_1502_03500.RiccatiGain

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Kronecker-Jordan Closed-Loop Decay and Operator-Norm Identities

This module formalizes the Kronecker-Jordan closed-loop consensus matrix $\hat{A}$, its exponential
operator-norm decay bound, and Kronecker $\ell_2$ operator-norm identities (`arXiv:1502.03500v1`,
Section III, equations (9), (13)–(14)):

1. **Kronecker-Jordan closed-loop matrix and exponential decay**: `hatAMatrix A BF c J`,
   block-triangular spectral reduction `exists_modal_eigenvector_of_hatAMatrix_mulVec`, Hurwitz
   characteristic polynomial root margin `re_lt_neg_of_hatAMatrix_charpoly`, and quantitative
   exponential decay `exists_isHatAExpDecayBound` and
   `exists_isHatAExpDecayBound_jordanNormalMatrix` via `TauCeti`.
2. **Kronecker and real-to-complex $\ell_2$ operator-norm identities**: submultiplicativity
   `l2_opNorm_kronecker_le`, exact right-identity Kronecker norm preservation
   `l2_opNorm_kronecker_one_eq`, real-to-complex operator norm preservation
   `l2_opNorm_map_ofReal`, and block-slice Euclidean bounds.

## Main declarations

- `Papers.arxiv_1502_03500.hatAMatrix`,
  `Papers.arxiv_1502_03500.hatAMatrix_def`,
  `Papers.arxiv_1502_03500.hatAMatrix_apply`,
  `Papers.arxiv_1502_03500.IsHatAExpDecayBound`,
  `Papers.arxiv_1502_03500.isHatAExpDecayBound_def`,
  `Papers.arxiv_1502_03500.isHatAExpDecayBound_iff`,
  `Papers.arxiv_1502_03500.exists_isHatAExpDecayBound`,
  `Papers.arxiv_1502_03500.exists_isHatAExpDecayBound_jordanNormalMatrix`
- `Papers.arxiv_1502_03500.l2_opNorm_kronecker_le`,
  `Papers.arxiv_1502_03500.l2_opNorm_kronecker_one_eq`,
  `Papers.arxiv_1502_03500.l2_opNorm_map_ofReal`,
  `Papers.arxiv_1502_03500.norm_agent_slice_le`,
  `Papers.arxiv_1502_03500.norm_stacked_le_sqrt_mul`

## Source correspondence

- `ETCdirGraph_arxiv.tex`, Section III, equations (9), (13)–(14),
  lines 150–277.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology WithLp
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_1502_03500

/-! ### 1. Kronecker-Jordan Closed-Loop Matrix $\hat{A}$ and Exponential Decay -/

section KroneckerJordanHatA

/-- The Kronecker-Jordan closed-loop consensus matrix
$\hat{A} = I_M \otimes A_{\mathbb{C}} + (c J) \otimes (B F)_{\mathbb{C}}$ on
$\mathrm{Fin}\,M \times \mathrm{Fin}\,n$. -/
def hatAMatrix {M n : ℕ} (A BF : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (J : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ :=
  (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ A.map Complex.ofReal +
    ((c : ℂ) • J) ⊗ₖ BF.map Complex.ofReal

/-- Definitional unfolding of `hatAMatrix`. -/
theorem hatAMatrix_def {M n : ℕ} (A BF : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (J : Matrix (Fin M) (Fin M) ℂ) :
    hatAMatrix A BF c J =
      (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ A.map Complex.ofReal +
        ((c : ℂ) • J) ⊗ₖ BF.map Complex.ofReal :=
  rfl

/-- Entrywise formula for `hatAMatrix`. -/
@[simp, grind =]
theorem hatAMatrix_apply {M n : ℕ} (A BF : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (J : Matrix (Fin M) (Fin M) ℂ) (p q : Fin M × Fin n) :
    hatAMatrix A BF c J p q =
      (if p.1 = q.1 then (A p.2 q.2 : ℂ) else 0) +
        (c : ℂ) * J p.1 q.1 * (BF p.2 q.2 : ℂ) := by
  simp [hatAMatrix_def, Matrix.one_apply, mul_assoc]

/-- Quantitative exponential operator-norm decay bound
$\|\exp(t \hat{A})\|_2 \le \hat{\beta} e^{-\hat{\lambda} t}$ ($t \ge 0$) with
$\hat{\beta} > 0$ and $\hat{\lambda} > 0$. -/
def IsHatAExpDecayBound {M n : ℕ} (H : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ)
    (β_hat lam_hat : ℝ) : Prop :=
  0 < β_hat ∧ 0 < lam_hat ∧
    ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • H)‖ ≤ β_hat * Real.exp (-lam_hat * t)

/-- Definitional unfolding of `IsHatAExpDecayBound`. -/
theorem isHatAExpDecayBound_def {M n : ℕ} (H : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ)
    (β_hat lam_hat : ℝ) :
    IsHatAExpDecayBound H β_hat lam_hat =
      (0 < β_hat ∧ 0 < lam_hat ∧
        ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • H)‖ ≤ β_hat * Real.exp (-lam_hat * t)) :=
  rfl

/-- Logical characterization of `IsHatAExpDecayBound`. -/
@[simp, grind =]
theorem isHatAExpDecayBound_iff {M n : ℕ} {H : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ}
    {β_hat lam_hat : ℝ} :
    IsHatAExpDecayBound H β_hat lam_hat ↔
      0 < β_hat ∧ 0 < lam_hat ∧
        ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • H)‖ ≤ β_hat * Real.exp (-lam_hat * t) :=
  Iff.rfl

/-- **Block-triangular spectral reduction of `hatAMatrix`.**
Whenever $J$ is upper triangular (`J.IsUpperTriangular`), every eigenvector $w \ne 0$ of
`hatAMatrix A BF c J` with eigenvalue $\mu$ yields a block index $k_0 \in \mathrm{Fin}\,M$ and a
nonzero eigenvector $v \ne 0$ of `modalClosedLoopMatrix A BF c (J k₀ k₀)` with the same eigenvalue
$\mu$. -/
theorem exists_modal_eigenvector_of_hatAMatrix_mulVec {M n : ℕ}
    {A BF : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} {J : Matrix (Fin M) (Fin M) ℂ}
    (hJ : J.IsUpperTriangular) {μ : ℂ} {w : Fin M × Fin n → ℂ} (hw : w ≠ 0)
    (heig : hatAMatrix A BF c J *ᵥ w = μ • w) :
    ∃ k₀ : Fin M, ∃ v : Fin n → ℂ, v ≠ 0 ∧
      modalClosedLoopMatrix A BF c (J k₀ k₀) *ᵥ v = μ • v := by
  classical
  have hex : ∃ p : Fin M × Fin n, w p ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hw (funext hnot)
  obtain ⟨⟨k_wit, j_wit⟩, hkwit⟩ := hex
  let S : Finset (Fin M) := Finset.univ.filter fun k ↦ ∃ j : Fin n, w (k, j) ≠ 0
  have hS_ne : S.Nonempty := ⟨k_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j_wit, hkwit⟩⟩
  let k₀ : Fin M := S.max' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hk₀_mem).2
  let v : Fin n → ℂ := fun j ↦ w (k₀, j)
  have hv_ne : v ≠ 0 := fun h ↦ hj₀ (congrFun h j₀)
  refine ⟨k₀, v, hv_ne, ?_⟩
  ext i
  have hrow := congrFun heig (k₀, i)
  change (∑ p : Fin M × Fin n, hatAMatrix A BF c J (k₀, i) p * w p) = μ * w (k₀, i) at hrow
  rw [← Finset.univ_product_univ, Finset.sum_product] at hrow
  have hcollapse :
      (∑ k' : Fin M, ∑ j' : Fin n, hatAMatrix A BF c J (k₀, i) (k', j') * w (k', j')) =
        ∑ j' : Fin n, hatAMatrix A BF c J (k₀, i) (k₀, j') * w (k₀, j') := by
    refine Finset.sum_eq_single k₀ ?_ (fun habs ↦ False.elim (habs (Finset.mem_univ k₀)))
    intro k' _ hk'ne
    rcases lt_trichotomy k' k₀ with hlt | rfl | hgt
    · refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hJk : J k₀ k' = 0 := hJ hlt
      have h1k : k₀ ≠ k' := hlt.ne'
      simp [hatAMatrix_apply, h1k, hJk]
    · exact False.elim (hk'ne rfl)
    · refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hw0 : w (k', j') = 0 := by
        by_contra hne
        have hmem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hne⟩
        have hle : k' ≤ k₀ := Finset.le_max' S k' hmem
        exact not_lt_of_ge hle hgt
      rw [hw0, mul_zero]
  rw [hcollapse] at hrow
  simpa [Matrix.mulVec, dotProduct, v, hatAMatrix_apply, modalClosedLoopMatrix_apply,
    Pi.smul_apply, smul_eq_mul] using hrow

/-- **Characteristic polynomial root margin for `hatAMatrix`.**
If `IsRiccatiLMISolution A B α P`, $J$ is upper triangular, and $1 \le c\,\mathrm{Re}(J_{kk})$ for
every $k \in \mathrm{Fin}\,M$, then every root $\mu$ of
`(hatAMatrix A (B * feedbackGain B P) c J).charpoly` satisfies $\mathrm{Re}(\mu) < -\alpha$. -/
theorem re_lt_neg_of_hatAMatrix_charpoly {M n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiLMISolution A B α P)
    {c : ℝ} {J : Matrix (Fin M) (Fin M) ℂ} (hJ : J.IsUpperTriangular)
    (hc : ∀ k : Fin M, 1 ≤ c * (J k k).re) {μ : ℂ}
    (hroot : (hatAMatrix A (B * feedbackGain B P) c J).charpoly.eval μ = 0) :
    μ.re < -α := by
  obtain ⟨w, hw, heig⟩ := exists_eigenvector_of_eval_charpoly_eq_zero _ hroot
  obtain ⟨k₀, v, hv, hveig⟩ := exists_modal_eigenvector_of_hatAMatrix_mulVec hJ hw heig
  exact re_lt_neg_of_isRiccatiLMISolution_mulVec hP (hc k₀) hv hveig

/-- **Exponential decay of the Kronecker-Jordan closed-loop consensus generator $\hat{A}$.**
Suppose $\alpha > 0$, `IsRiccatiLMISolution A B α P`, $J$ is upper triangular, and
$1 \le c\,\mathrm{Re}(J_{kk})$ for all $k \in \mathrm{Fin}\,M$. Then there exist
$\hat{\beta} > 0$ and $\hat{\lambda} > 0$ such that
$\|\exp(t \hat{A})\|_2 \le \hat{\beta} e^{-\hat{\lambda} t}$ for all $t \ge 0$. -/
theorem exists_isHatAExpDecayBound {M n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} (hα : 0 < α)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiLMISolution A B α P)
    {c : ℝ} {J : Matrix (Fin M) (Fin M) ℂ} (hJ : J.IsUpperTriangular)
    (hc : ∀ k : Fin M, 1 ≤ c * (J k k).re) :
    ∃ β_hat lam_hat : ℝ,
      IsHatAExpDecayBound (hatAMatrix A (B * feedbackGain B P) c J) β_hat lam_hat := by
  set H := hatAMatrix A (B * feedbackGain B P) c J
  let T : EuclideanSpace ℂ (Fin M × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin M × Fin n) :=
    Matrix.toEuclideanCLM (n := Fin M × Fin n) (𝕜 := ℂ) H
  let φ : Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ →ₐ[ℂ]
      (EuclideanSpace ℂ (Fin M × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin M × Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin M × Fin n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom
  have hq : Polynomial.aeval T H.charpoly = 0 := by
    have h1 : Polynomial.aeval (φ H) H.charpoly = φ (Polynomial.aeval H H.charpoly) :=
      Polynomial.aeval_algHom_apply φ H H.charpoly
    change Polynomial.aeval (φ H) H.charpoly = 0
    rw [h1, Matrix.aeval_self_charpoly, map_zero]
  have hroots : ∀ z : ℂ, H.charpoly.eval z = 0 → z.re < 0 := fun z hz ↦
    (re_lt_neg_of_hatAMatrix_charpoly hP hJ hc hz).trans (neg_lt_zero.mpr hα)
  obtain ⟨K, lam_hat, hK, hlam, hdecay⟩ :=
    ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero' T hq hroots
  refine ⟨K, lam_hat, hK, hlam, fun t ht ↦ ?_⟩
  let +nondep : NormedAlgebra ℚ (Matrix (Fin M × Fin n) (Fin M × Fin n) ℂ) :=
    .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ
      (EuclideanSpace ℂ (Fin M × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin M × Fin n)) :=
    .restrictScalars ℚ ℂ _
  have hcont : Continuous φ := Matrix.continuous_toEuclideanCLM
  have hexp : φ (NormedSpace.exp ((t : ℂ) • H)) = NormedSpace.exp ((t : ℂ) • T) := by
    rw [map_exp φ hcont, map_smul]
    rfl
  rw [← Matrix.l2_opNorm_toEuclideanCLM (NormedSpace.exp ((t : ℂ) • H))]
  change ‖φ (NormedSpace.exp ((t : ℂ) • H))‖ ≤ K * Real.exp (-lam_hat * t)
  rw [hexp]
  exact hdecay t ht

/-- Specialization of `exists_isHatAExpDecayBound` directly to a `Matrix.jordanNormalMatrix`
whose block eigenvalues $\mu_k$ satisfy $1 \le c\,\mathrm{Re}(\mu_k)$. -/
theorem exists_isHatAExpDecayBound_jordanNormalMatrix {p M n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {α : ℝ} (hα : 0 < α)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiLMISolution A B α P)
    {c : ℝ} (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = M)
    (hc : ∀ i : Fin p, 1 ≤ c * (μ i).re) :
    ∃ β_hat lam_hat : ℝ,
      IsHatAExpDecayBound
        (hatAMatrix A (B * feedbackGain B P) c (Matrix.jordanNormalMatrix r μ hsum))
        β_hat lam_hat := by
  refine exists_isHatAExpDecayBound hα hP
    (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum) fun k ↦ ?_
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin M := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  change 1 ≤ c * (Matrix.jordanNormalMatrix r μ hsum
    (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))
    (Fin.cast hsum (finSigmaFinEquiv ⟨i, j⟩))).re
  rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
  exact hc i

end KroneckerJordanHatA

/-! ### 2. Kronecker and Real-to-Complex $\ell_2$ Operator-Norm Identities -/

section KroneckerNorms

private lemma l2_opNorm_le_of_mulVec_bound {𝕜 α β : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace 𝕜 β,
      ‖(EuclideanSpace.equiv α 𝕜).symm (M *ᵥ v.ofLp)‖ ≤ C * ‖v‖) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ h v

private lemma l2_opNorm_one_kronecker_le {𝕜 α γ δ : Type*} [RCLike 𝕜]
    [Fintype α] [DecidableEq α] [Fintype γ] [Fintype δ] [DecidableEq δ]
    (Y : Matrix γ δ 𝕜) :
    ‖(1 : Matrix α α 𝕜) ⊗ₖ Y‖ ≤ ‖Y‖ := by
  refine l2_opNorm_le_of_mulVec_bound ((1 : Matrix α α 𝕜) ⊗ₖ Y) (norm_nonneg Y) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    ← Finset.univ_product_univ, Finset.sum_product,
    ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum (N := ℝ) fun a _ ↦ ?_
  let va : EuclideanSpace 𝕜 δ := (EuclideanSpace.equiv δ 𝕜).symm (fun d ↦ v.ofLp (a, d))
  have hva_sq : ‖va‖ ^ 2 = ∑ d : δ, ‖v.ofLp (a, d)‖ ^ 2 := EuclideanSpace.norm_sq_eq va
  have hmul_row : ∀ c : γ, (((1 : Matrix α α 𝕜) ⊗ₖ Y) *ᵥ v.ofLp) (a, c) = (Y *ᵥ va.ofLp) c := by
    intro c
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_eq_single a]
    · simp [Matrix.mulVec, dotProduct, va]
    · intro a' _ ha'
      have hne : a ≠ a' := ha'.symm
      simp [hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ a))
  have hYva : ‖(EuclideanSpace.equiv γ 𝕜).symm (Y *ᵥ va.ofLp)‖ ^ 2 ≤ ‖Y‖ ^ 2 * ‖va‖ ^ 2 := by
    have h1 := Y.l2_opNorm_mulVec va
    have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    rwa [mul_pow] at h2
  rw [← hva_sq]
  refine le_trans ?_ hYva
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Finset.sum_congr rfl fun c _ ↦ ?_)
  simp [hmul_row c]

private lemma l2_opNorm_kronecker_one_le_aux {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (X : Matrix α β 𝕜) :
    ‖X ⊗ₖ (1 : Matrix γ γ 𝕜)‖ ≤ ‖X‖ := by
  refine l2_opNorm_le_of_mulVec_bound (X ⊗ₖ (1 : Matrix γ γ 𝕜)) (norm_nonneg X) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hlhs : ‖(EuclideanSpace.equiv (α × γ) 𝕜).symm
      ((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp)‖ ^ 2 =
      ∑ c : γ, ∑ a : α, ‖((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp) (a, c)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_comm]
    rfl
  have hrhs : (‖X‖ * ‖v‖) ^ 2 = ∑ c : γ, ‖X‖ ^ 2 * ∑ b : β, ‖v.ofLp (b, c)‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product,
      Finset.sum_comm, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum (N := ℝ) fun c _ ↦ ?_
  let vc : EuclideanSpace 𝕜 β := (EuclideanSpace.equiv β 𝕜).symm (fun b ↦ v.ofLp (b, c))
  have hvc_sq : ‖vc‖ ^ 2 = ∑ b : β, ‖v.ofLp (b, c)‖ ^ 2 := EuclideanSpace.norm_sq_eq vc
  have hmul_col : ∀ a : α, ((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp) (a, c) = (X *ᵥ vc.ofLp) a := by
    intro a
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm,
      Finset.sum_eq_single c]
    · simp [Matrix.mulVec, dotProduct, vc]
    · intro c' _ hc'
      have hne : c ≠ c' := hc'.symm
      simp [hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ c))
  have hXvc : ‖(EuclideanSpace.equiv α 𝕜).symm (X *ᵥ vc.ofLp)‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖vc‖ ^ 2 := by
    have h1 := X.l2_opNorm_mulVec vc
    have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    rwa [mul_pow] at h2
  rw [← hvc_sq]
  refine le_trans ?_ hXvc
  rw [EuclideanSpace.norm_sq_eq]
  refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  simp [hmul_col a]

/-- **Kronecker submultiplicativity of the induced $\ell_2$ operator norm** (including rectangular
matrices over $\mathbb{R}$ or $\mathbb{C}$): $\|X \otimes Y\|_2 \le \|X\|_2 \|Y\|_2$. -/
theorem l2_opNorm_kronecker_le {𝕜 α β γ δ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [Fintype δ] [DecidableEq δ]
    (X : Matrix α β 𝕜) (Y : Matrix γ δ 𝕜) :
    ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  classical
  have hfac : X ⊗ₖ Y = (X ⊗ₖ (1 : Matrix γ γ 𝕜)) * ((1 : Matrix β β 𝕜) ⊗ₖ Y) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (l2_opNorm_kronecker_one_le_aux X) (l2_opNorm_one_kronecker_le Y)
      (norm_nonneg _) (norm_nonneg _))

/-- **Exact Kronecker right-identity operator norm**: when $\gamma$ is nonempty (`0 < n` for
`Fin n`), $\|X \otimes I_\gamma\|_2 = \|X\|_2$. -/
theorem l2_opNorm_kronecker_one_eq {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (X : Matrix α β 𝕜) :
    ‖X ⊗ₖ (1 : Matrix γ γ 𝕜)‖ = ‖X‖ := by
  refine le_antisymm (l2_opNorm_kronecker_one_le_aux X) ?_
  obtain ⟨c₀⟩ := ‹Nonempty γ›
  refine l2_opNorm_le_of_mulVec_bound X (norm_nonneg _) fun u ↦ ?_
  let v : EuclideanSpace 𝕜 (β × γ) :=
    (EuclideanSpace.equiv (β × γ) 𝕜).symm (fun p ↦ if p.2 = c₀ then u.ofLp p.1 else 0)
  have hv_norm : ‖v‖ = ‖u‖ := by
    have hv_sq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm,
        Finset.sum_eq_single c₀]
      · simp [v]
      · intro c _ hc
        simp [v, hc]
      · intro habs
        exact False.elim (habs (Finset.mem_univ c₀))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hv_sq
  have hmul : ∀ a : α, ((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp) (a, c₀) = (X *ᵥ u.ofLp) a := by
    intro a
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm,
      Finset.sum_eq_single c₀]
    · simp [Matrix.mulVec, dotProduct, v]
    · intro c _ hc
      simp [v, hc]
    · intro habs
      exact False.elim (habs (Finset.mem_univ c₀))
  have hslice : ‖(EuclideanSpace.equiv α 𝕜).symm (X *ᵥ u.ofLp)‖ ≤
      ‖(EuclideanSpace.equiv (α × γ) 𝕜).symm ((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    let g : γ → ℝ := fun c ↦ ∑ a : α, ‖((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp) (a, c)‖ ^ 2
    have hsingle : g c₀ ≤ ∑ c : γ, g c :=
      Finset.single_le_sum (N := ℝ) (f := g)
        (fun c _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ c₀)
    refine le_trans ?_ hsingle
    exact le_of_eq (Finset.sum_congr rfl fun a _ ↦ by simp [hmul a])
  calc
    ‖(EuclideanSpace.equiv α 𝕜).symm (X *ᵥ u.ofLp)‖
      ≤ ‖(EuclideanSpace.equiv (α × γ) 𝕜).symm ((X ⊗ₖ (1 : Matrix γ γ 𝕜)) *ᵥ v.ofLp)‖ := hslice
    _ ≤ ‖X ⊗ₖ (1 : Matrix γ γ 𝕜)‖ * ‖v‖ := (X ⊗ₖ (1 : Matrix γ γ 𝕜)).l2_opNorm_mulVec v
    _ = ‖X ⊗ₖ (1 : Matrix γ γ 𝕜)‖ * ‖u‖ := by rw [hv_norm]

/-- **Real-to-complex $\ell_2$ operator norm equality**: complexifying a real rectangular matrix
via `Complex.ofReal` preserves its Euclidean operator norm:
$\|M_{\mathbb{C}}\|_2 = \|M\|_2$. -/
theorem l2_opNorm_map_ofReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_mulVec_bound (M.map Complex.ofReal) (norm_nonneg M) fun z ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    let u : EuclideanSpace ℝ β := (EuclideanSpace.equiv β ℝ).symm (fun b ↦ (z.ofLp b).re)
    let v : EuclideanSpace ℝ β := (EuclideanSpace.equiv β ℝ).symm (fun b ↦ (z.ofLp b).im)
    have hz_sq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simpa [u, v, Real.norm_eq_abs, sq_abs, pow_two] using
        (Complex.normSq_eq_norm_sq (z.ofLp b)).symm.trans (Complex.normSq_apply (z.ofLp b))
    have hMz_sq :
        ‖(EuclideanSpace.equiv α ℂ).symm ((M.map Complex.ofReal) *ᵥ z.ofLp)‖ ^ 2 =
          ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ u.ofLp)‖ ^ 2 +
            ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ v.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hre : ((M.map Complex.ofReal *ᵥ z.ofLp) a).re = (M *ᵥ u.ofLp) a := by
        simp [Matrix.mulVec, dotProduct, Complex.re_sum, u]
      have him : ((M.map Complex.ofReal *ᵥ z.ofLp) a).im = (M *ᵥ v.ofLp) a := by
        simp [Matrix.mulVec, dotProduct, Complex.im_sum, v]
      have hc := (Complex.normSq_eq_norm_sq ((M.map Complex.ofReal *ᵥ z.ofLp) a)).symm.trans
        (Complex.normSq_apply ((M.map Complex.ofReal *ᵥ z.ofLp) a))
      simpa [hre, him, Real.norm_eq_abs, sq_abs, pow_two] using hc
    have hu_le : ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ u.ofLp)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 := M.l2_opNorm_mulVec u
      have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      rwa [mul_pow] at h2
    have hv_le : ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ v.ofLp)‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 := M.l2_opNorm_mulVec v
      have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      rwa [mul_pow] at h2
    rw [hMz_sq, mul_pow, hz_sq, mul_add]
    exact add_le_add hu_le hv_le
  · refine l2_opNorm_le_of_mulVec_bound M (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ β := (EuclideanSpace.equiv β ℂ).symm (fun b ↦ (x.ofLp b : ℂ))
    have hz_norm : ‖z‖ = ‖x‖ := by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [z]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hMz_norm :
        ‖(EuclideanSpace.equiv α ℂ).symm ((M.map Complex.ofReal) *ᵥ z.ofLp)‖ =
          ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ x.ofLp)‖ := by
      have hsq :
          ‖(EuclideanSpace.equiv α ℂ).symm ((M.map Complex.ofReal) *ᵥ z.ofLp)‖ ^ 2 =
            ‖(EuclideanSpace.equiv α ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ha : (M.map Complex.ofReal *ᵥ z.ofLp) a = ((M *ᵥ x.ofLp) a : ℂ) := by
          simp [Matrix.mulVec, dotProduct, z]
        simp [ha]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [← hMz_norm, ← hz_norm]
    exact (M.map Complex.ofReal).l2_opNorm_mulVec z

/-- **Agent-slice Euclidean norm bound**: for a stacked vector
$z \in \mathrm{EuclideanSpace}\,\mathbb{K}\,(\iota \times \kappa)$, every block slice $z_i$
satisfies $\|z_i\|_2 \le \|z\|_2$. -/
theorem norm_agent_slice_le {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (z : EuclideanSpace 𝕜 (ι × κ)) (i : ι) :
    ‖(EuclideanSpace.equiv κ 𝕜).symm (fun j ↦ z.ofLp (i, j))‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.univ_product_univ, Finset.sum_product]
  let f : ι → ℝ := fun i' ↦ ∑ j : κ, ‖z.ofLp (i', j)‖ ^ 2
  have hf : f i ≤ ∑ i' : ι, f i' :=
    Finset.single_le_sum (N := ℝ) (f := f)
      (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact hf

/-- **Stacked Euclidean norm bound from uniform agent bounds**: if each of $N$ agent error vectors
satisfies $\|e_i\|_2 \le B$, then the stacked vector satisfies $\|e\|_2 \le \sqrt{N}\,B$. -/
theorem norm_stacked_le_sqrt_mul {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {κ : Type*} [Fintype κ]
    (e : EuclideanSpace 𝕜 (Fin N × κ)) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ i : Fin N, ‖(EuclideanSpace.equiv κ 𝕜).symm (fun j ↦ e.ofLp (i, j))‖ ≤ B) :
    ‖e‖ ≤ Real.sqrt N * B := by
  have hrhs_nn : 0 ≤ Real.sqrt N * B := mul_nonneg (Real.sqrt_nonneg _) hB
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  calc
    (∑ i : Fin N, ∑ j : κ, ‖e.ofLp (i, j)‖ ^ 2)
      ≤ ∑ _i : Fin N, B ^ 2 := by
        refine Finset.sum_le_sum (N := ℝ) fun i _ ↦ ?_
        have hi := (sq_le_sq₀ (norm_nonneg _) hB).mpr (he i)
        rwa [EuclideanSpace.norm_sq_eq] at hi
    _ = (N : ℝ) * B ^ 2 := by simp

end KroneckerNorms

end Papers.arxiv_1502_03500
