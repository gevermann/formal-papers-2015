module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.KroneckerContinuous
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Papers.arxiv_1503_04531.Defs
public import TauCeti.Topology.Circle.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Action-Angle Coordinates and Invariant Tori

This module formalizes the spectral basis, action-angle coordinates, and invariant torus lemma
(Lemma 2) for `arXiv:1503.04531`. (The counterexample for `Vind` and the one-particle
controllability theorem, Proposition 1, live in `CounterexampleAndN1.lean`.)

## Main declarations

- Spectral & action-angle coordinates: `specBasis`, `specEig`, `freq`, `QVec`, `PVec`, `qTilde`,
  `pTilde`, `qTildeCLM`, `pTildeCLM`, `actionSq`, `action`, `invTorus`, `torusIndexSet`,
  `hamiltonian_eq_half_sum_actionSq`, `hamFlow_QVec`, `hamFlow_PVec`, `qTilde_hamFlow`,
  `pTilde_hamFlow`, `actionSq_hamFlow`, `action_hamFlow`, `hamFlow_eq_of_hasDerivAt`
- Invariant torus lemma (Lemma 2): `invTorus_invariant`,
  `image_hamFlow_invTorus`, `invTorusEmbed`, `invTorusHomeomorphPiCircle`,
  `invTorusHomeomorphUnitAddTorus`, `isSmoothEmbedding_invTorusEmbed`, `range_invTorusEmbed`,
  `card_active_torus_coords`, `closure_hamFlow_nonneg_eq_invTorus`,
  `closure_range_hamFlow_eq_invTorus`, `invTorus_nonempty`, `invTorus_eq_iff`,
  `invTorus_subset_energySurface_iff`, `invTorus_subset_unitEnergySurface_iff`

## Source correspondence

Corresponds to `main.tex`:

- Action-angle coordinates and invariant tori (`main.tex:364-428, 1521-1551`), Lemma 2

## Formalization notes

Literal `main.tex:205-207` defines `Vind` using $\mathbb{Q}$-linear independence of the
eigenvalues $\omega_k^2$ of $V$, and `main.tex:1550` writes the torus velocity as
$(\omega_1^2, \dots, \omega_N^2)$ instead of $(\omega_1, \dots, \omega_N)$. The repaired
orbit-closure theorem `closure_hamFlow_nonneg_eq_invTorus` uses `VindSharp` ($\mathbb{Q}$-linear
independence of $\omega_k = \sqrt{\lambda_k}$); see `CounterexampleAndN1.lean` and `README.md`.
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix MatrixOrder

namespace Papers.arxiv_1503_04531

noncomputable section

section SpectralAndActionAngle

variable {N : ℕ}

/-- Orthonormal eigenbasis $\{v_1, \dots, v_N\}$ of $V$ in $\mathbb{R}^N$ (`main.tex:366`). -/
def specBasis (V : SymMatrix N) : OrthonormalBasis (Fin N) ℝ (CoordSpace N) :=
  V.2.isHermitian.eigenvectorBasis

/-- Eigenvalue $\lambda_k = \omega_k^2$ of $V$ corresponding to $v_k$ (`main.tex:367`). -/
def specEig (V : SymMatrix N) (k : Fin N) : ℝ := V.2.isHermitian.eigenvalues k

/-- Eigenfrequency $\omega_k = \sqrt{\lambda_k}$ of mode $k$ (`main.tex:367, 385`). -/
def freq (V : SymMatrix N) (k : Fin N) : ℝ := Real.sqrt (specEig V k)

lemma specBasis_def (V : SymMatrix N) :
    specBasis V = V.2.isHermitian.eigenvectorBasis := by rfl

lemma specEig_def (V : SymMatrix N) (k : Fin N) :
    specEig V k = V.2.isHermitian.eigenvalues k := by rfl

lemma freq_def (V : SymMatrix N) (k : Fin N) : freq V k = Real.sqrt (specEig V k) := by rfl

lemma specEig_pos {V : SymMatrix N} (hV : V ∈ posDefSet N) (k : Fin N) : 0 < specEig V k := by
  rw [mem_posDefSet_iff] at hV; simpa [specEig_def] using hV.eigenvalues_pos k

lemma freq_nonneg (V : SymMatrix N) (k : Fin N) : 0 ≤ freq V k := by
  rw [freq_def]; exact Real.sqrt_nonneg _

lemma freq_pos {V : SymMatrix N} (hV : V ∈ posDefSet N) (k : Fin N) : 0 < freq V k := by
  rw [freq_def]; exact Real.sqrt_pos.mpr (specEig_pos hV k)

lemma freq_sq {V : SymMatrix N} (hV : V ∈ posDefSet N) (k : Fin N) :
    freq V k ^ 2 = specEig V k := by rw [freq_def]; exact Real.sq_sqrt (specEig_pos hV k).le

lemma toEuclideanLin_specBasis (V : SymMatrix N) (k : Fin N) :
    Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (specBasis V k) =
      specEig V k • specBasis V k := by
  ext i; simpa [specBasis_def, specEig_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrFun (V.2.isHermitian.mulVec_eigenvectorBasis k) i

/-- Phase-space coordinate eigenvector $Q_k = (v_k, 0)^T \in L$ (`main.tex:371`). -/
def QVec (V : SymMatrix N) (k : Fin N) : PhaseSpace N := mkPhase (specBasis V k) 0

/-- Phase-space momentum eigenvector $P_k = (0, v_k)^T \in L$ (`main.tex:371`). -/
def PVec (V : SymMatrix N) (k : Fin N) : PhaseSpace N := mkPhase 0 (specBasis V k)

lemma QVec_def (V : SymMatrix N) (k : Fin N) : QVec V k = mkPhase (specBasis V k) 0 := by rfl
lemma PVec_def (V : SymMatrix N) (k : Fin N) : PVec V k = mkPhase 0 (specBasis V k) := by rfl

@[simp] lemma qPart_QVec (V : SymMatrix N) (k : Fin N) : qPart (QVec V k) = specBasis V k := by
  rw [QVec_def, qPart_mkPhase]
@[simp] lemma pPart_QVec (V : SymMatrix N) (k : Fin N) : pPart (QVec V k) = 0 := by
  rw [QVec_def, pPart_mkPhase]
@[simp] lemma qPart_PVec (V : SymMatrix N) (k : Fin N) : qPart (PVec V k) = 0 := by
  rw [PVec_def, qPart_mkPhase]
@[simp] lemma pPart_PVec (V : SymMatrix N) (k : Fin N) : pPart (PVec V k) = specBasis V k := by
  rw [PVec_def, pPart_mkPhase]

/-- Modal coordinate $\tilde{q}_k = (q, v_k)_2$ (`main.tex:374-376`). -/
def qTilde (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) : ℝ := ⟪qPart ψ, specBasis V k⟫_ℝ

/-- Modal momentum $\tilde{p}_k = (p, v_k)_2$ (`main.tex:374-376`). -/
def pTilde (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) : ℝ := ⟪pPart ψ, specBasis V k⟫_ℝ

lemma qTilde_def (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    qTilde V ψ k = ⟪qPart ψ, specBasis V k⟫_ℝ := by rfl
lemma pTilde_def (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    pTilde V ψ k = ⟪pPart ψ, specBasis V k⟫_ℝ := by rfl

lemma qTilde_eq_inner_QVec (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    qTilde V ψ k = ⟪ψ, QVec V k⟫_ℝ := by
  rw [qTilde_def, inner_phaseSpace_eq, qPart_QVec, pPart_QVec, inner_zero_right, add_zero]
lemma pTilde_eq_inner_PVec (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    pTilde V ψ k = ⟪ψ, PVec V k⟫_ℝ := by
  rw [pTilde_def, inner_phaseSpace_eq, qPart_PVec, pPart_PVec, inner_zero_right, zero_add]

@[simp] lemma qTilde_mkPhase (V : SymMatrix N) (q p : CoordSpace N) (k : Fin N) :
    qTilde V (mkPhase q p) k = ⟪q, specBasis V k⟫_ℝ := by rw [qTilde_def, qPart_mkPhase]
@[simp] lemma pTilde_mkPhase (V : SymMatrix N) (q p : CoordSpace N) (k : Fin N) :
    pTilde V (mkPhase q p) k = ⟪p, specBasis V k⟫_ℝ := by rw [pTilde_def, pPart_mkPhase]
@[simp] lemma qTilde_QVec (V : SymMatrix N) (j k : Fin N) :
    qTilde V (QVec V j) k = if j = k then 1 else 0 := by
  rw [qTilde_def, qPart_QVec, orthonormal_iff_ite.mp (specBasis V).orthonormal j k]
@[simp] lemma pTilde_QVec (V : SymMatrix N) (j k : Fin N) : pTilde V (QVec V j) k = 0 := by
  rw [pTilde_def, pPart_QVec, inner_zero_left]
@[simp] lemma qTilde_PVec (V : SymMatrix N) (j k : Fin N) : qTilde V (PVec V j) k = 0 := by
  rw [qTilde_def, qPart_PVec, inner_zero_left]
@[simp] lemma pTilde_PVec (V : SymMatrix N) (j k : Fin N) :
    pTilde V (PVec V j) k = if j = k then 1 else 0 := by
  rw [pTilde_def, pPart_PVec, orthonormal_iff_ite.mp (specBasis V).orthonormal j k]
@[simp] lemma qTilde_zero (V : SymMatrix N) (k : Fin N) : qTilde V 0 k = 0 := by
  simp [qTilde_def]
@[simp] lemma pTilde_zero (V : SymMatrix N) (k : Fin N) : pTilde V 0 k = 0 := by
  simp [pTilde_def]
@[simp] lemma qTilde_add (V : SymMatrix N) (u w : PhaseSpace N) (k : Fin N) :
    qTilde V (u + w) k = qTilde V u k + qTilde V w k := by
  simp only [qTilde_def, qPart_add, inner_add_left]
@[simp] lemma pTilde_add (V : SymMatrix N) (u w : PhaseSpace N) (k : Fin N) :
    pTilde V (u + w) k = pTilde V u k + pTilde V w k := by
  simp only [pTilde_def, pPart_add, inner_add_left]
@[simp] lemma qTilde_neg (V : SymMatrix N) (u : PhaseSpace N) (k : Fin N) :
    qTilde V (-u) k = -qTilde V u k := by simp only [qTilde_def, qPart_neg, inner_neg_left]
@[simp] lemma pTilde_neg (V : SymMatrix N) (u : PhaseSpace N) (k : Fin N) :
    pTilde V (-u) k = -pTilde V u k := by simp only [pTilde_def, pPart_neg, inner_neg_left]
@[simp] lemma qTilde_sub (V : SymMatrix N) (u w : PhaseSpace N) (k : Fin N) :
    qTilde V (u - w) k = qTilde V u k - qTilde V w k := by
  simp only [qTilde_def, qPart_sub, inner_sub_left]
@[simp] lemma pTilde_sub (V : SymMatrix N) (u w : PhaseSpace N) (k : Fin N) :
    pTilde V (u - w) k = pTilde V u k - pTilde V w k := by
  simp only [pTilde_def, pPart_sub, inner_sub_left]
@[simp] lemma qTilde_smul (V : SymMatrix N) (c : ℝ) (u : PhaseSpace N) (k : Fin N) :
    qTilde V (c • u) k = c * qTilde V u k := by
  simp only [qTilde_def, qPart_smul, inner_smul_left, RCLike.conj_to_real]
@[simp] lemma pTilde_smul (V : SymMatrix N) (c : ℝ) (u : PhaseSpace N) (k : Fin N) :
    pTilde V (c • u) k = c * pTilde V u k := by
  simp only [pTilde_def, pPart_smul, inner_smul_left, RCLike.conj_to_real]

/-- `qTilde` as a continuous linear functional `PhaseSpace N →L[ℝ] ℝ`. -/
def qTildeCLM (V : SymMatrix N) (k : Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  (innerSL ℝ (specBasis V k)).comp (qPartCLM N)

/-- `pTilde` as a continuous linear functional `PhaseSpace N →L[ℝ] ℝ`. -/
def pTildeCLM (V : SymMatrix N) (k : Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  (innerSL ℝ (specBasis V k)).comp (pPartCLM N)

@[simp] lemma qTildeCLM_apply (V : SymMatrix N) (k : Fin N) (ψ : PhaseSpace N) :
    qTildeCLM V k ψ = qTilde V ψ k := by
  simp only [qTildeCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply, qPartCLM_apply,
    qTilde_def, real_inner_comm]
@[simp] lemma pTildeCLM_apply (V : SymMatrix N) (k : Fin N) (ψ : PhaseSpace N) :
    pTildeCLM V k ψ = pTilde V ψ k := by
  simp only [pTildeCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply, pPartCLM_apply,
    pTilde_def, real_inner_comm]
@[fun_prop] lemma continuous_qTilde (V : SymMatrix N) (k : Fin N) :
    Continuous (fun ψ ↦ qTilde V ψ k) := by
  simpa only [← qTildeCLM_apply V k] using (qTildeCLM V k).continuous
@[fun_prop] lemma continuous_pTilde (V : SymMatrix N) (k : Fin N) :
    Continuous (fun ψ ↦ pTilde V ψ k) := by
  simpa only [← pTildeCLM_apply V k] using (pTildeCLM V k).continuous

private lemma qTilde_sum {ι : Type*} (s : Finset ι) (V : SymMatrix N) (f : ι → PhaseSpace N)
    (k : Fin N) : qTilde V (∑ i ∈ s, f i) k = ∑ i ∈ s, qTilde V (f i) k := by
  simpa only [qTildeCLM_apply] using map_sum (qTildeCLM V k) f s

private lemma pTilde_sum {ι : Type*} (s : Finset ι) (V : SymMatrix N) (f : ι → PhaseSpace N)
    (k : Fin N) : pTilde V (∑ i ∈ s, f i) k = ∑ i ∈ s, pTilde V (f i) k := by
  simpa only [pTildeCLM_apply] using map_sum (pTildeCLM V k) f s

lemma qPart_eq_sum_qTilde (V : SymMatrix N) (ψ : PhaseSpace N) :
    qPart ψ = ∑ k, qTilde V ψ k • specBasis V k := by
  simpa only [qTilde_def, real_inner_comm] using ((specBasis V).sum_repr' (qPart ψ)).symm

lemma pPart_eq_sum_pTilde (V : SymMatrix N) (ψ : PhaseSpace N) :
    pPart ψ = ∑ k, pTilde V ψ k • specBasis V k := by
  simpa only [pTilde_def, real_inner_comm] using ((specBasis V).sum_repr' (pPart ψ)).symm

/-- Expansion $\psi = \sum_k \tilde{q}_k Q_k + \sum_k \tilde{p}_k P_k$ (`main.tex:376`). -/
theorem phase_eq_sum_QVec_PVec (V : SymMatrix N) (ψ : PhaseSpace N) :
    ψ = ∑ k, qTilde V ψ k • QVec V k + ∑ k, pTilde V ψ k • PVec V k := by
  have hq : qPart (∑ k, qTilde V ψ k • QVec V k + ∑ k, pTilde V ψ k • PVec V k) = qPart ψ := by
    rw [qPart_add, ← qPartCLM_apply, map_sum, ← qPartCLM_apply, map_sum]
    simp only [qPartCLM_apply, qPart_smul, qPart_QVec, qPart_PVec, smul_zero,
      Finset.sum_const_zero, add_zero]
    exact (qPart_eq_sum_qTilde V ψ).symm
  have hp : pPart (∑ k, qTilde V ψ k • QVec V k + ∑ k, pTilde V ψ k • PVec V k) = pPart ψ := by
    rw [pPart_add, ← pPartCLM_apply, map_sum, ← pPartCLM_apply, map_sum]
    simp only [pPartCLM_apply, pPart_smul, pPart_QVec, pPart_PVec, smul_zero,
      Finset.sum_const_zero, zero_add]
    exact (pPart_eq_sum_pTilde V ψ).symm
  exact (phaseProdEquiv N).symm.injective (by simp [hq, hp])

lemma inner_qPart_V_qPart_eq (V : SymMatrix N) (ψ : PhaseSpace N) :
    ⟪qPart ψ, Matrix.toEuclideanLin (V : Matrix (Fin N) (Fin N) ℝ) (qPart ψ)⟫_ℝ =
      ∑ k, specEig V k * qTilde V ψ k ^ 2 := by
  nth_rw 2 [qPart_eq_sum_qTilde V ψ]
  simp only [map_sum, map_smul, toEuclideanLin_specBasis, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← qTilde_def V ψ k]; ring

lemma inner_pPart_pPart_eq (V : SymMatrix N) (ψ : PhaseSpace N) :
    ⟪pPart ψ, pPart ψ⟫_ℝ = ∑ k, pTilde V ψ k ^ 2 := by
  nth_rw 2 [pPart_eq_sum_pTilde V ψ]
  simp only [inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← pTilde_def V ψ k]; ring

/-- Squared action coordinate $r_k^2(\psi) = \tilde{p}_k^2 + \omega_k^2 \tilde{q}_k^2$
(`main.tex:382`). -/
def actionSq (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) : ℝ :=
  pTilde V ψ k ^ 2 + specEig V k * qTilde V ψ k ^ 2

/-- Action coordinate $r_k(\psi) = \sqrt{r_k^2(\psi)} \ge 0$ (`main.tex:385`). -/
def action (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) : ℝ := Real.sqrt (actionSq V ψ k)

lemma actionSq_def (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    actionSq V ψ k = pTilde V ψ k ^ 2 + specEig V k * qTilde V ψ k ^ 2 := by rfl
lemma action_def (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) :
    action V ψ k = Real.sqrt (actionSq V ψ k) := by rfl

lemma actionSq_nonneg {V : SymMatrix N} (hV : V ∈ posDefSet N) (ψ : PhaseSpace N) (k : Fin N) :
    0 ≤ actionSq V ψ k := by rw [actionSq_def]; have := specEig_pos hV k; positivity
lemma action_nonneg (V : SymMatrix N) (ψ : PhaseSpace N) (k : Fin N) : 0 ≤ action V ψ k := by
  rw [action_def]; exact Real.sqrt_nonneg _
lemma sq_action {V : SymMatrix N} (hV : V ∈ posDefSet N) (ψ : PhaseSpace N) (k : Fin N) :
    action V ψ k ^ 2 = actionSq V ψ k := by
  rw [action_def]; exact Real.sq_sqrt (actionSq_nonneg hV ψ k)
@[simp] lemma actionSq_zero (V : SymMatrix N) (k : Fin N) : actionSq V 0 k = 0 := by
  simp [actionSq_def]
@[simp] lemma action_zero (V : SymMatrix N) (k : Fin N) : action V 0 k = 0 := by
  simp [action_def]
@[fun_prop] lemma continuous_actionSq (V : SymMatrix N) (k : Fin N) :
    Continuous (fun ψ ↦ actionSq V ψ k) := by
  rw [show (fun ψ ↦ actionSq V ψ k) = fun ψ ↦ pTilde V ψ k ^ 2 + specEig V k * qTilde V ψ k ^ 2
    from funext fun ψ ↦ actionSq_def V ψ k]
  exact ((continuous_pTilde V k).pow 2).add (continuous_const.mul ((continuous_qTilde V k).pow 2))
@[fun_prop] lemma continuous_action (V : SymMatrix N) (k : Fin N) :
    Continuous (fun ψ ↦ action V ψ k) := by
  rw [show (fun ψ ↦ action V ψ k) = fun ψ ↦ Real.sqrt (actionSq V ψ k) from
    funext fun ψ ↦ action_def V ψ k]
  exact (continuous_actionSq V k).sqrt

/-- The quadratic Hamiltonian equals half the sum of squared action coordinates
(`main.tex:379`). -/
theorem hamiltonian_eq_half_sum_actionSq (V : SymMatrix N) (ψ : PhaseSpace N) :
    hamiltonian (V : Matrix (Fin N) (Fin N) ℝ) ψ = (1 / 2 : ℝ) * ∑ k, actionSq V ψ k := by
  rw [hamiltonian_def, inner_pPart_pPart_eq V ψ, inner_qPart_V_qPart_eq V ψ]
  simp only [actionSq_def, Finset.sum_add_distrib]; ring

/-- Uniqueness of ODE solutions for $\dot{\gamma} = A\gamma$: $\gamma(t) = e^{tA}\gamma(0)$. -/
lemma hamFlow_eq_of_hasDerivAt (V : Matrix (Fin N) (Fin N) ℝ) {γ : ℝ → PhaseSpace N}
    (hγ : ∀ s : ℝ, HasDerivAt γ (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (γ s)) s)
    (t : ℝ) : γ t = hamFlow V t (γ 0) := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  let A : PhaseSpace N →L[ℝ] PhaseSpace N := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  let Φ : ℝ → PhaseSpace N →L[ℝ] PhaseSpace N := fun s ↦ hamFlow V (-s)
  have hΦ : ∀ s : ℝ, HasDerivAt Φ (Φ s * (-A)) s := fun s ↦ by
    have heq : Φ = fun r ↦ NormedSpace.exp (r • (-A)) := by
      funext r; dsimp [Φ]; rw [hamFlow_def, neg_smul, smul_neg]
    rw [heq]; exact hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ Φ r (γ r)) 0 s := fun s ↦ by
    refine ((hΦ s).clm_apply (hγ s)).congr_deriv ?_
    change Φ s (-(A (γ s))) + Φ s (A (γ s)) = 0; rw [map_neg, neg_add_cancel]
  have h0 : hamFlow V (-t) (γ t) = γ 0 := by
    simpa [Φ, hamFlow_zero] using
      is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  have hcomp := congrArg (· (γ t)) (hamFlow_comp_neg V t)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
  rw [← hcomp, h0]

private lemma hamMatrix_QVec (V : SymMatrix N) (k : Fin N) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix (V : Matrix (Fin N) (Fin N) ℝ)) (QVec V k) =
      -(specEig V k) • PVec V k := by
  rw [hamMatrix_toEuclideanCLM_apply, qPart_QVec, pPart_QVec, toEuclideanLin_specBasis, PVec_def,
    ← mkPhase_smul, smul_zero, neg_smul]

private lemma hamMatrix_PVec (V : SymMatrix N) (k : Fin N) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix (V : Matrix (Fin N) (Fin N) ℝ)) (PVec V k) =
      QVec V k := by
  rw [hamMatrix_toEuclideanCLM_apply, qPart_PVec, pPart_PVec, map_zero, neg_zero, QVec_def]

/-- Flow formula on basis vectors $Q_k$:
$e^{tA} Q_k = \cos(\omega_k t) Q_k - \omega_k \sin(\omega_k t) P_k$ (`main.tex:1533`). -/
theorem hamFlow_QVec {V : SymMatrix N} (hV : V ∈ posDefSet N) (k : Fin N) (t : ℝ) :
    hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t (QVec V k) =
      Real.cos (freq V k * t) • QVec V k - (freq V k * Real.sin (freq V k * t)) • PVec V k := by
  let γ : ℝ → PhaseSpace N := fun s ↦
    Real.cos (freq V k * s) • QVec V k - (freq V k * Real.sin (freq V k * s)) • PVec V k
  have hγ : ∀ s : ℝ, HasDerivAt γ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix (V : Matrix (Fin N) (Fin N) ℝ)) (γ s)) s :=
    fun s ↦ by
      have harg : HasDerivAt (fun r : ℝ ↦ freq V k * r) (freq V k) s := by
        simpa using (hasDerivAt_id s).const_mul (freq V k)
      refine ((harg.cos.smul_const (QVec V k)).sub
        ((harg.sin.const_mul (freq V k)).smul_const (PVec V k))).congr_deriv ?_
      simp only [γ, map_sub, map_smul, hamMatrix_QVec, hamMatrix_PVec, smul_smul, ← freq_sq hV k]
      rw [sub_eq_add_neg, add_comm, sub_eq_add_neg]
      congr 1 <;> [rw [← neg_smul]; rw [← neg_smul]] <;> congr 1 <;> ring
  simpa [γ] using (hamFlow_eq_of_hasDerivAt (V : Matrix (Fin N) (Fin N) ℝ) hγ t).symm

/-- Flow formula on basis vectors $P_k$:
$e^{tA} P_k = \frac{\sin(\omega_k t)}{\omega_k} Q_k + \cos(\omega_k t) P_k$ (`main.tex:1534`). -/
theorem hamFlow_PVec {V : SymMatrix N} (hV : V ∈ posDefSet N) (k : Fin N) (t : ℝ) :
    hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t (PVec V k) =
      (Real.sin (freq V k * t) / freq V k) • QVec V k + Real.cos (freq V k * t) • PVec V k := by
  let γ : ℝ → PhaseSpace N := fun s ↦
    (Real.sin (freq V k * s) / freq V k) • QVec V k + Real.cos (freq V k * s) • PVec V k
  have hωne : freq V k ≠ 0 := (freq_pos hV k).ne'
  have hγ : ∀ s : ℝ, HasDerivAt γ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix (V : Matrix (Fin N) (Fin N) ℝ)) (γ s)) s :=
    fun s ↦ by
      have harg : HasDerivAt (fun r : ℝ ↦ freq V k * r) (freq V k) s := by
        simpa using (hasDerivAt_id s).const_mul (freq V k)
      refine (((harg.sin.div_const (freq V k)).smul_const (QVec V k)).add
        (harg.cos.smul_const (PVec V k))).congr_deriv ?_
      simp only [γ, map_add, map_smul, hamMatrix_QVec, hamMatrix_PVec, smul_smul, ← freq_sq hV k,
        mul_div_cancel_right₀ _ hωne, smul_neg, neg_smul]
      rw [add_comm]; congr 1; rw [← neg_smul]; congr 1; field_simp [hωne]
  simpa [γ] using (hamFlow_eq_of_hasDerivAt (V : Matrix (Fin N) (Fin N) ℝ) hγ t).symm

/-- Modal coordinate flow (`main.tex:1542`):
$\tilde{q}_k(e^{tA}\psi) = \cos(\omega_k t)\tilde{q}_k(\psi) +
\frac{\sin(\omega_k t)}{\omega_k}\tilde{p}_k(\psi)$. -/
theorem qTilde_hamFlow {V : SymMatrix N} (hV : V ∈ posDefSet N) (t : ℝ) (ψ : PhaseSpace N)
    (k : Fin N) :
    qTilde V (hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ) k =
      Real.cos (freq V k * t) * qTilde V ψ k +
        (Real.sin (freq V k * t) / freq V k) * pTilde V ψ k := by
  nth_rw 1 [phase_eq_sum_QVec_PVec V ψ]
  rw [map_add, map_sum, map_sum, qTilde_add, qTilde_sum, qTilde_sum]
  simp only [map_smul, qTilde_smul, hamFlow_QVec hV, hamFlow_PVec hV, qTilde_sub, qTilde_add,
    qTilde_QVec, qTilde_PVec, mul_ite, mul_one, mul_zero, sub_zero, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Modal momentum flow (`main.tex:1543`):
$\tilde{p}_k(e^{tA}\psi) = -\omega_k \sin(\omega_k t)\tilde{q}_k(\psi) +
\cos(\omega_k t)\tilde{p}_k(\psi)$. -/
theorem pTilde_hamFlow {V : SymMatrix N} (hV : V ∈ posDefSet N) (t : ℝ) (ψ : PhaseSpace N)
    (k : Fin N) :
    pTilde V (hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ) k =
      -(freq V k * Real.sin (freq V k * t)) * qTilde V ψ k +
        Real.cos (freq V k * t) * pTilde V ψ k := by
  nth_rw 1 [phase_eq_sum_QVec_PVec V ψ]
  rw [map_add, map_sum, map_sum, pTilde_add, pTilde_sum, pTilde_sum]
  simp only [map_smul, pTilde_smul, hamFlow_QVec hV, hamFlow_PVec hV, pTilde_sub, pTilde_add,
    pTilde_QVec, pTilde_PVec, zero_sub, zero_add, mul_neg, mul_ite, mul_one, mul_zero,
    neg_ite, neg_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Conservation of squared action coordinates along $e^{tA}$ (`main.tex:389`). -/
@[simp] theorem actionSq_hamFlow {V : SymMatrix N} (hV : V ∈ posDefSet N) (t : ℝ)
    (ψ : PhaseSpace N) (k : Fin N) :
    actionSq V (hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ) k = actionSq V ψ k := by
  have hωne : freq V k ≠ 0 := (freq_pos hV k).ne'
  rw [actionSq_def, actionSq_def, qTilde_hamFlow hV, pTilde_hamFlow hV, ← freq_sq hV k]
  calc
    (-(freq V k * Real.sin (freq V k * t)) * qTilde V ψ k +
          Real.cos (freq V k * t) * pTilde V ψ k) ^ 2 +
        freq V k ^ 2 * (Real.cos (freq V k * t) * qTilde V ψ k +
          Real.sin (freq V k * t) / freq V k * pTilde V ψ k) ^ 2
      = (Real.sin (freq V k * t) ^ 2 + Real.cos (freq V k * t) ^ 2) *
          (pTilde V ψ k ^ 2 + freq V k ^ 2 * qTilde V ψ k ^ 2) := by
          field_simp [hωne]; ring
    _ = pTilde V ψ k ^ 2 + freq V k ^ 2 * qTilde V ψ k ^ 2 := by
          rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Conservation of action coordinates along $e^{tA}$. -/
@[simp] theorem action_hamFlow {V : SymMatrix N} (hV : V ∈ posDefSet N) (t : ℝ)
    (ψ : PhaseSpace N) (k : Fin N) :
    action V (hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ) k = action V ψ k := by
  simp only [action_def, actionSq_hamFlow hV]

/-- Invariant torus $T(r_1, \dots, r_N) = \{\psi \in L \mid r_k(\psi) = r_k\ \forall k\}$
(`main.tex:403`). -/
def invTorus (V : SymMatrix N) (r : Fin N → ℝ) : Set (PhaseSpace N) :=
  {ψ | ∀ k, action V ψ k = r k}

/-- Invariant torus index set $\mathbf{T} = \{r \mid r_k \ge 0,\ \sum_k r_k^2 = 1\}$
(`main.tex:427`). -/
def torusIndexSet (N : ℕ) : Set (Fin N → ℝ) := {r | (∀ k, 0 ≤ r k) ∧ ∑ k, r k ^ 2 = 1}

lemma invTorus_def (V : SymMatrix N) (r : Fin N → ℝ) :
    invTorus V r = {ψ | ∀ k, action V ψ k = r k} := by rfl
lemma mem_invTorus_iff (V : SymMatrix N) (r : Fin N → ℝ) (ψ : PhaseSpace N) :
    ψ ∈ invTorus V r ↔ ∀ k, action V ψ k = r k := by rfl
lemma torusIndexSet_def (N : ℕ) :
    torusIndexSet N = {r | (∀ k, 0 ≤ r k) ∧ ∑ k, r k ^ 2 = 1} := by rfl
lemma mem_torusIndexSet_iff (N : ℕ) (r : Fin N → ℝ) :
    r ∈ torusIndexSet N ↔ (∀ k, 0 ≤ r k) ∧ ∑ k, r k ^ 2 = 1 := by rfl

lemma isClosed_invTorus (V : SymMatrix N) (r : Fin N → ℝ) : IsClosed (invTorus V r) := by
  rw [show invTorus V r = ⋂ k : Fin N, (fun ψ ↦ action V ψ k) ⁻¹' {r k} by
    ext ψ; simp [mem_invTorus_iff]]
  exact isClosed_iInter fun k ↦ isClosed_singleton.preimage (continuous_action V k)

end SpectralAndActionAngle

section ActionAngleLemma

variable {N : ℕ}

lemma hamFlow_mem_invTorus_iff {V : SymMatrix N} (hV : V ∈ posDefSet N) (r : Fin N → ℝ)
    (t : ℝ) (ψ : PhaseSpace N) :
    hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ ∈ invTorus V r ↔ ψ ∈ invTorus V r := by
  simp only [mem_invTorus_iff, action_hamFlow hV]

/-- Lemma 2 (1), invariance: $T(r)$ is invariant under $e^{tA}$
(`main.tex:405`). -/
theorem invTorus_invariant {V : SymMatrix N} (hV : V ∈ posDefSet N) (r : Fin N → ℝ) (t : ℝ) :
    MapsTo (hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t) (invTorus V r) (invTorus V r) :=
  fun ψ hψ ↦ (hamFlow_mem_invTorus_iff hV r t ψ).mpr hψ

theorem image_hamFlow_invTorus {V : SymMatrix N} (hV : V ∈ posDefSet N) (r : Fin N → ℝ)
    (t : ℝ) :
    hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t '' invTorus V r = invTorus V r := by
  ext ψ
  refine ⟨fun ⟨φ, hφ, hp⟩ ↦ hp ▸ (hamFlow_mem_invTorus_iff hV r t φ).mpr hφ, fun hψ ↦
    ⟨hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (-t) ψ, (hamFlow_mem_invTorus_iff hV r (-t) ψ).mpr hψ,
      by simpa using congrArg (· ψ) (hamFlow_comp_neg (V : Matrix (Fin N) (Fin N) ℝ) t)⟩⟩

/-- Smooth embedding parametrization of `invTorus V r` from `({k : Fin N // r k ≠ 0} → Circle)`
into `PhaseSpace N`, mapping active mode $k$ via $(\omega_k \tilde{q}_k, \tilde{p}_k) =
r_k (\mathrm{Re}(z_k), \mathrm{Im}(z_k))$ (`main.tex:401-406`). -/
def invTorusEmbed (V : SymMatrix N) (r : Fin N → ℝ) :
    ({k : Fin N // r k ≠ 0} → Circle) → PhaseSpace N := fun z ↦
  mkPhase
    (∑ k : Fin N,
      (@dite ℝ (r k ≠ 0) (Classical.propDecidable _)
        (fun hk ↦ (r k / freq V k) * (z ⟨k, hk⟩ : ℂ).re) (fun _ ↦ 0)) • specBasis V k)
    (∑ k : Fin N,
      (@dite ℝ (r k ≠ 0) (Classical.propDecidable _)
        (fun hk ↦ r k * (z ⟨k, hk⟩ : ℂ).im) (fun _ ↦ 0)) • specBasis V k)

lemma invTorusEmbed_def (V : SymMatrix N) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) :
    invTorusEmbed V r z =
      mkPhase
        (∑ k : Fin N,
          (@dite ℝ (r k ≠ 0) (Classical.propDecidable _)
            (fun hk ↦ (r k / freq V k) * (z ⟨k, hk⟩ : ℂ).re) (fun _ ↦ 0)) • specBasis V k)
        (∑ k : Fin N,
          (@dite ℝ (r k ≠ 0) (Classical.propDecidable _)
            (fun hk ↦ r k * (z ⟨k, hk⟩ : ℂ).im) (fun _ ↦ 0)) • specBasis V k) := by rfl

private lemma inner_sum_specBasis (V : SymMatrix N) (c : Fin N → ℝ) (k : Fin N) :
    ⟪∑ x : Fin N, c x • specBasis V x, specBasis V k⟫_ℝ = c k := by
  simp [sum_inner, inner_smul_left, orthonormal_iff_ite.mp (specBasis V).orthonormal,
    Finset.sum_ite_eq']

private lemma sum_fin_eq_subtype_ne_zero {r : Fin N → ℝ} {M : Type*} [AddCommMonoid M]
    (f : Fin N → M) (hf : ∀ j, r j = 0 → f j = 0) [Fintype {k : Fin N // r k ≠ 0}] :
    ∑ j : Fin N, f j = ∑ k : {k : Fin N // r k ≠ 0}, f k.1 := by
  classical
  have h1 : ∑ j : Fin N, f j =
      ∑ x : {k : Fin N // r k ≠ 0} ⊕ {k : Fin N // ¬r k ≠ 0},
        Sum.elim (fun a ↦ f a.1) (fun b ↦ f b.1) x :=
    (Fintype.sum_equiv (Equiv.sumCompl (fun j : Fin N ↦ r j ≠ 0)) _ f
      (fun x ↦ by cases x <;> rfl)).symm
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  have h2 : ∑ k : {k : Fin N // ¬r k ≠ 0}, f k.1 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hf k.1 (not_not.mp k.2)
  rw [h1, h2, add_zero]

lemma invTorusEmbed_eq_sum_active (V : SymMatrix N) (r : Fin N → ℝ)
    [Fintype {k : Fin N // r k ≠ 0}] (z : {k : Fin N // r k ≠ 0} → Circle) :
    invTorusEmbed V r z =
      ∑ k : {k : Fin N // r k ≠ 0},
        (((r k.1 / freq V k.1) * (z k : ℂ).re) • QVec V k.1 +
          (r k.1 * (z k : ℂ).im) • PVec V k.1) := by
  classical
  apply (phaseProdEquiv N).symm.injective
  simp only [phaseProdEquiv_symm_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [invTorusEmbed_def, qPart_mkPhase,
      sum_fin_eq_subtype_ne_zero (r := r) _ (fun j hj ↦ by simp [hj]),
      ← qPartCLM_apply, map_sum]
    simp only [qPartCLM_apply, qPart_add, qPart_smul, qPart_QVec, qPart_PVec, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  · rw [invTorusEmbed_def, pPart_mkPhase,
      sum_fin_eq_subtype_ne_zero (r := r) _ (fun j hj ↦ by simp [hj]),
      ← pPartCLM_apply, map_sum]
    simp only [pPartCLM_apply, pPart_add, pPart_smul, pPart_QVec, pPart_PVec, smul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]

@[simp] lemma qTilde_invTorusEmbed_of_ne (V : SymMatrix N) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) {k : Fin N} (hk : r k ≠ 0) :
    qTilde V (invTorusEmbed V r z) k = (r k / freq V k) * (z ⟨k, hk⟩ : ℂ).re := by
  classical rw [invTorusEmbed_def, qTilde_mkPhase, inner_sum_specBasis]; simp [hk]

@[simp] lemma qTilde_invTorusEmbed_of_eq (V : SymMatrix N) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) {k : Fin N} (hk : r k = 0) :
    qTilde V (invTorusEmbed V r z) k = 0 := by
  classical rw [invTorusEmbed_def, qTilde_mkPhase, inner_sum_specBasis]; simp [hk]

@[simp] lemma pTilde_invTorusEmbed_of_ne (V : SymMatrix N) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) {k : Fin N} (hk : r k ≠ 0) :
    pTilde V (invTorusEmbed V r z) k = r k * (z ⟨k, hk⟩ : ℂ).im := by
  classical rw [invTorusEmbed_def, pTilde_mkPhase, inner_sum_specBasis]; simp [hk]

@[simp] lemma pTilde_invTorusEmbed_of_eq (V : SymMatrix N) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) {k : Fin N} (hk : r k = 0) :
    pTilde V (invTorusEmbed V r z) k = 0 := by
  classical rw [invTorusEmbed_def, pTilde_mkPhase, inner_sum_specBasis]; simp [hk]

lemma actionSq_invTorusEmbed (V : SymMatrix N) (hV : V.1.PosDef) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) (k : Fin N) :
    actionSq V (invTorusEmbed V r z) k = r k ^ 2 := by
  have hV' : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr hV
  have hωne : freq V k ≠ 0 := (freq_pos hV' k).ne'
  rw [actionSq_def, ← freq_sq hV' k]
  by_cases hk : r k = 0
  · simp [hk]
  · rw [qTilde_invTorusEmbed_of_ne V r z hk, pTilde_invTorusEmbed_of_ne V r z hk]
    have hnorm : (z ⟨k, hk⟩ : ℂ).re ^ 2 + (z ⟨k, hk⟩ : ℂ).im ^ 2 = 1 := by
      have hns := Circle.normSq_coe (z ⟨k, hk⟩); rw [Complex.normSq_apply] at hns; nlinarith
    calc (r k * (z ⟨k, hk⟩ : ℂ).im) ^ 2 +
          freq V k ^ 2 * ((r k / freq V k) * (z ⟨k, hk⟩ : ℂ).re) ^ 2
        = r k ^ 2 * ((z ⟨k, hk⟩ : ℂ).re ^ 2 + (z ⟨k, hk⟩ : ℂ).im ^ 2) := by
          field_simp [hωne]; ring
      _ = r k ^ 2 := by rw [hnorm, mul_one]

lemma action_invTorusEmbed (V : SymMatrix N) (hV : V.1.PosDef) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) (z : {k : Fin N // r k ≠ 0} → Circle) (k : Fin N) :
    action V (invTorusEmbed V r z) k = r k := by
  rw [action_def, actionSq_invTorusEmbed V hV r z k, Real.sqrt_sq (hr k)]

lemma invTorusEmbed_mem_invTorus (V : SymMatrix N) (hV : V.1.PosDef) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) (z : {k : Fin N // r k ≠ 0} → Circle) :
    invTorusEmbed V r z ∈ invTorus V r := fun k ↦ action_invTorusEmbed V hV hr z k

private lemma continuous_sum_finset {α M ι : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

@[fun_prop] lemma continuous_invTorusEmbed (V : SymMatrix N) (r : Fin N → ℝ) :
    Continuous (invTorusEmbed V r) := by
  classical
  rw [funext (invTorusEmbed_eq_sum_active V r)]
  refine continuous_sum_finset _ _ fun k _ ↦ Continuous.add ?_ ?_
  · exact (continuous_const.mul (Complex.continuous_re.comp
      (continuous_subtype_val.comp (continuous_apply k)))).smul continuous_const
  · exact (continuous_const.mul (Complex.continuous_im.comp
      (continuous_subtype_val.comp (continuous_apply k)))).smul continuous_const

private noncomputable def invTorusCoordComplex (V : SymMatrix N) (r : Fin N → ℝ)
    (ψ : PhaseSpace N) (k : {k : Fin N // r k ≠ 0}) : ℂ :=
  ((freq V k.1 / r k.1 * qTilde V ψ k.1 : ℝ) : ℂ) +
    ((1 / r k.1 * pTilde V ψ k.1 : ℝ) : ℂ) * Complex.I

private lemma norm_invTorusCoordComplex {V : SymMatrix N} (hV : V.1.PosDef) {r : Fin N → ℝ}
    {ψ : PhaseSpace N} (hψ : ψ ∈ invTorus V r) (k : {k : Fin N // r k ≠ 0}) :
    ‖invTorusCoordComplex V r ψ k‖ = 1 := by
  have hV' : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr hV
  have hact : actionSq V ψ k.1 = r k.1 ^ 2 := by rw [← sq_action hV' ψ k.1, hψ k.1]
  rw [actionSq_def, ← freq_sq hV' k.1] at hact
  have hns : ‖invTorusCoordComplex V r ψ k‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, invTorusCoordComplex, Complex.normSq_add_mul_I]
    have hrne : r k.1 ≠ 0 := k.2
    calc (freq V k.1 / r k.1 * qTilde V ψ k.1) ^ 2 + (1 / r k.1 * pTilde V ψ k.1) ^ 2
        = (pTilde V ψ k.1 ^ 2 + freq V k.1 ^ 2 * qTilde V ψ k.1 ^ 2) / r k.1 ^ 2 := by
          field_simp [hrne]; ring
      _ = r k.1 ^ 2 / r k.1 ^ 2 := by rw [hact]
      _ = 1 := div_self (pow_ne_zero 2 hrne)
  nlinarith [norm_nonneg (invTorusCoordComplex V r ψ k)]

private noncomputable def invTorusCoordCircle {V : SymMatrix N} (hV : V.1.PosDef) {r : Fin N → ℝ}
    (ψ : invTorus V r) (k : {k : Fin N // r k ≠ 0}) : Circle :=
  ⟨invTorusCoordComplex V r ψ.1 k,
    mem_sphere_zero_iff_norm.mpr (norm_invTorusCoordComplex hV ψ.2 k)⟩

private lemma invTorusCoordComplex_embed (V : SymMatrix N) (hV : V.1.PosDef) (r : Fin N → ℝ)
    (z : {k : Fin N // r k ≠ 0} → Circle) (k : {k : Fin N // r k ≠ 0}) :
    invTorusCoordComplex V r (invTorusEmbed V r z) k = (z k : ℂ) := by
  have hωne : freq V k.1 ≠ 0 := (freq_pos ((mem_posDefSet_iff V).mpr hV) k.1).ne'
  have hrne : r k.1 ≠ 0 := k.2
  rw [invTorusCoordComplex, qTilde_invTorusEmbed_of_ne V r z hrne,
    pTilde_invTorusEmbed_of_ne V r z hrne]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    field_simp [hrne, hωne]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    field_simp [hrne]

private lemma invTorusEmbed_invTorusCoordCircle {V : SymMatrix N} (hV : V.1.PosDef)
    {r : Fin N → ℝ} (ψ : invTorus V r) :
    invTorusEmbed V r (invTorusCoordCircle hV ψ) = ψ.1 := by
  have hV' : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr hV
  have hzero : ∀ k, r k = 0 → qTilde V ψ.1 k = 0 ∧ pTilde V ψ.1 k = 0 := fun k hk ↦ by
    have hact : actionSq V ψ.1 k = 0 := by rw [← sq_action hV' ψ.1 k, ψ.2 k, hk]; norm_num
    rw [actionSq_def, ← freq_sq hV' k] at hact
    have hq0 : qTilde V ψ.1 k = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show
      freq V k ^ 2 * qTilde V ψ.1 k ^ 2 = 0 by
        nlinarith [sq_nonneg (pTilde V ψ.1 k),
          sq_nonneg (freq V k * qTilde V ψ.1 k)])).resolve_left
      (pow_ne_zero 2 (freq_pos hV' k).ne'))
    exact ⟨hq0, sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (freq V k * qTilde V ψ.1 k)])⟩
  have hq : qPart (invTorusEmbed V r (invTorusCoordCircle hV ψ)) = qPart ψ.1 := by
    rw [qPart_eq_sum_qTilde V _, qPart_eq_sum_qTilde V ψ.1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : r k = 0
    · rw [qTilde_invTorusEmbed_of_eq V r _ hk, (hzero k hk).1]
    · have hωne : freq V k ≠ 0 := (freq_pos hV' k).ne'
      rw [qTilde_invTorusEmbed_of_ne V r _ hk]
      have hre : (invTorusCoordCircle hV ψ ⟨k, hk⟩ : ℂ).re = freq V k / r k * qTilde V ψ.1 k := by
        simp [invTorusCoordCircle, invTorusCoordComplex]
      rw [hre]; congr 1; field_simp [hk, hωne]
  have hp : pPart (invTorusEmbed V r (invTorusCoordCircle hV ψ)) = pPart ψ.1 := by
    rw [pPart_eq_sum_pTilde V _, pPart_eq_sum_pTilde V ψ.1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : r k = 0
    · rw [pTilde_invTorusEmbed_of_eq V r _ hk, (hzero k hk).2]
    · rw [pTilde_invTorusEmbed_of_ne V r _ hk]
      have him : (invTorusCoordCircle hV ψ ⟨k, hk⟩ : ℂ).im = 1 / r k * pTilde V ψ.1 k := by
        simp [invTorusCoordCircle, invTorusCoordComplex]
      rw [him]; congr 1; field_simp [hk]
  apply (phaseProdEquiv N).symm.injective
  simp only [phaseProdEquiv_symm_apply, Prod.mk.injEq]; exact ⟨hq, hp⟩

/-- Homeomorphism $T(r) \simeq_t (S^1)^{\{k \mid r_k \neq 0\}}$ (`main.tex:405`). -/
def invTorusHomeomorphPiCircle (V : SymMatrix N) (hV : V.1.PosDef) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) : invTorus V r ≃ₜ ({k : Fin N // r k ≠ 0} → Circle) where
  toFun := invTorusCoordCircle hV
  invFun z := ⟨invTorusEmbed V r z, invTorusEmbed_mem_invTorus V hV hr z⟩
  left_inv ψ := Subtype.ext (invTorusEmbed_invTorusCoordCircle hV ψ)
  right_inv z := by ext1 k; exact Subtype.ext (invTorusCoordComplex_embed V hV r z k)
  continuous_toFun := continuous_pi fun k ↦ Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_qTilde V k.1).comp
      continuous_subtype_val))).add ((Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_pTilde V k.1).comp continuous_subtype_val))).mul continuous_const)) _
  continuous_invFun := (continuous_invTorusEmbed V r).subtype_mk _

@[simp] lemma invTorusHomeomorphPiCircle_symm_apply (V : SymMatrix N) (hV : V.1.PosDef)
    {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (z : {k : Fin N // r k ≠ 0} → Circle) :
    ((invTorusHomeomorphPiCircle V hV hr).symm z : PhaseSpace N) =
      invTorusEmbed V r z := by rfl

@[simp] lemma invTorusHomeomorphPiCircle_apply_coe (V : SymMatrix N) (hV : V.1.PosDef)
    {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (ψ : invTorus V r) (k : {k : Fin N // r k ≠ 0}) :
    ((invTorusHomeomorphPiCircle V hV hr ψ k : Circle) : ℂ) =
      ((freq V k.1 / r k.1 * qTilde V ψ.1 k.1 : ℝ) : ℂ) +
        ((1 / r k.1 * pTilde V ψ.1 k.1 : ℝ) : ℂ) * Complex.I := by rfl

lemma injective_invTorusEmbed (V : SymMatrix N) (hV : V.1.PosDef) (r : Fin N → ℝ) :
    Function.Injective (invTorusEmbed V r) := fun _ _ h ↦ funext fun k ↦ Subtype.ext <| by
  rw [← invTorusCoordComplex_embed V hV r _ k, h, invTorusCoordComplex_embed V hV r _ k]

theorem range_invTorusEmbed (V : SymMatrix N) (hV : V.1.PosDef) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) : Set.range (invTorusEmbed V r) = invTorus V r := by
  ext ψ
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ invTorusEmbed_mem_invTorus V hV hr z,
    fun hψ ↦ ⟨invTorusCoordCircle hV ⟨ψ, hψ⟩, invTorusEmbed_invTorusCoordCircle hV ⟨ψ, hψ⟩⟩⟩

/-- Homeomorphism $T(r) \simeq_t (\mathbb{R}/\mathbb{Z})^{\{k \mid r_k \neq 0\}}$
(`main.tex:405`). -/
def invTorusHomeomorphUnitAddTorus (V : SymMatrix N) (hV : V.1.PosDef) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) : invTorus V r ≃ₜ UnitAddTorus {k : Fin N // r k ≠ 0} :=
  (invTorusHomeomorphPiCircle V hV hr).trans
    { toFun := fun z ↦ TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z)
      invFun := fun x ↦ (TauCeti.unitAddTorusEquivPiCircle x).toMul
      left_inv := fun z ↦ by simp
      right_inv := fun x ↦ by simp
      continuous_toFun :=
        TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp continuous_ofMul
      continuous_invFun := continuous_toMul.comp TauCeti.unitAddTorusEquivPiCircle.continuous }

@[simp] lemma toMul_unitAddTorusEquivPiCircle_invTorusHomeomorphUnitAddTorus (V : SymMatrix N)
    (hV : V.1.PosDef) {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (ψ : invTorus V r) :
    (TauCeti.unitAddTorusEquivPiCircle (invTorusHomeomorphUnitAddTorus V hV hr ψ)).toMul =
      invTorusHomeomorphPiCircle V hV hr ψ := by
  change (TauCeti.unitAddTorusEquivPiCircle (TauCeti.unitAddTorusEquivPiCircle.symm
    (Additive.ofMul (invTorusHomeomorphPiCircle V hV hr ψ)))).toMul = _
  simp

/-- Lemma 2 (1), smooth embedding: `invTorusEmbed V r` is a
$C^\infty$ smooth embedding from `({k : Fin N // r k ≠ 0} → Circle)` into `PhaseSpace N`
(`main.tex:405-406`). -/
theorem isSmoothEmbedding_invTorusEmbed (V : SymMatrix N) (hV : V.1.PosDef)
    (r : Fin N → ℝ) [Fintype {k : Fin N // r k ≠ 0}] :
    Manifold.IsSmoothEmbedding
      (ModelWithCorners.pi fun _ : {k : Fin N // r k ≠ 0} ↦ 𝓡 1)
      𝓘(ℝ, PhaseSpace N) ∞ (invTorusEmbed V r) := by
  let S := {k : Fin N // r k ≠ 0}
  let I_T := ModelWithCorners.pi fun _ : S ↦ 𝓡 1
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have hContEmb : ContMDiff I_T 𝓘(ℝ, PhaseSpace N) ∞ (invTorusEmbed V r) := by
    rw [funext (invTorusEmbed_eq_sum_active V r)]
    refine ContMDiff.sum fun k _ ↦ ?_
    have hzk : ContMDiff I_T 𝓘(ℝ, ℂ) ∞ (fun z : S → Circle ↦ (z k : ℂ)) :=
      contMDiff_coe_sphere.comp (contMDiff_apply (Ii := fun _ : S ↦ 𝓡 1) (i := k))
    have hq : ContMDiff I_T 𝓘(ℝ, PhaseSpace N) ∞
        (fun z : S → Circle ↦ ((r k.1 / freq V k.1) * (z k : ℂ).re) • QVec V k.1) :=
      (((r k.1 / freq V k.1) • Complex.reCLM).contDiff.contMDiff.comp hzk).smul contMDiff_const
    have hp : ContMDiff I_T 𝓘(ℝ, PhaseSpace N) ∞
        (fun z : S → Circle ↦ (r k.1 * (z k : ℂ).im) • PVec V k.1) :=
      ((r k.1 • Complex.imCLM).contDiff.contMDiff.comp hzk).smul contMDiff_const
    exact hq.add hp
  let L : PhaseSpace N →L[ℝ] (S → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun ψ k ↦ invTorusCoordComplex V r ψ k
      map_add' := fun u w ↦ by
        ext k; simp only [invTorusCoordComplex, Pi.add_apply, qTilde_add, pTilde_add]
        push_cast; ring
      map_smul' := fun c u ↦ by
        ext k; simp only [invTorusCoordComplex, Pi.smul_apply, qTilde_smul, pTilde_smul,
          RingHom.id_apply, Complex.real_smul]
        push_cast; ring }
  let U : TopologicalSpace.Opens (PhaseSpace N) := ⟨{ψ | ∀ k : S, L ψ k ≠ 0}, by
    rw [show ({ψ : PhaseSpace N | ∀ k : S, L ψ k ≠ 0}) =
        ⋂ k : S, (fun ψ : PhaseSpace N ↦ L ψ k) ⁻¹' ({0}ᶜ : Set ℂ) by ext; simp]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_compl_singleton.preimage ((ContinuousLinearMap.proj k |>.comp L).continuous)⟩
  let fU : (S → Circle) → U := fun z ↦ ⟨invTorusEmbed V r z, fun k ↦ by
    change invTorusCoordComplex V r (invTorusEmbed V r z) k ≠ 0
    rw [invTorusCoordComplex_embed V hV r z k]; exact ne_zero_of_mem_unit_sphere (z k)⟩
  have hfU : ContMDiff I_T 𝓘(ℝ, PhaseSpace N) ∞ fU :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U fU).mp hContEmb
  let Pzero : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let gU : U → (S → Circle) := fun ψ k ↦
    ⟨NormedSpace.normalize (L ψ.1 k),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr (ψ.2 k))⟩
  have hgU : ContMDiff 𝓘(ℝ, PhaseSpace N) I_T 1 gU := by
    rw [contMDiff_pi_iff]; intro k
    let lk : U → Pzero := fun ψ ↦ ⟨L ψ.1 k, ψ.2 k⟩
    have hlk : ContMDiff 𝓘(ℝ, PhaseSpace N) 𝓘(ℝ, ℂ) 1 lk := by
      rw [← TauCeti.ContMDiff.subtypeVal_comp_iff Pzero lk]
      exact (ContinuousLinearMap.proj k |>.comp L).contDiff.contMDiff.comp
        (contMDiff_subtype_val (I := 𝓘(ℝ, PhaseSpace N)) (n := 1))
    exact (TauCeti.contMDiff_normalize_sphere (E := ℂ) (n := 1) (m := 1)).comp hlk
  have hleft : Function.LeftInverse gU fU := fun z ↦ by
    ext1 k; apply Subtype.ext
    change NormedSpace.normalize (L (fU z).1 k) = (z k : ℂ)
    rw [show L (fU z).1 k = (z k : ℂ) from invTorusCoordComplex_embed V hV r z k,
      NormedSpace.normalize_eq_self_of_norm_eq_one (z k).norm_coe]
  exact (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff (U := U) (g := fU)).mpr
    (hfU.isSmoothEmbedding_of_leftInverse (by simp : (1 : ℕ∞ω) ≤ ∞) hgU hleft)

/-- Dimension formula for the invariant torus `invTorus V r`: the number of active circle factors
is $N - \#\{k \mid r_k = 0\}$ (`main.tex:405`). -/
theorem card_active_torus_coords (r : Fin N → ℝ) [Fintype {k : Fin N // r k ≠ 0}]
    [DecidablePred fun k : Fin N ↦ r k = 0] :
    Fintype.card {k : Fin N // r k ≠ 0} =
      N - (Finset.univ.filter fun k : Fin N ↦ r k = 0).card := by
  classical
  have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun k : Fin N ↦ r k = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  have h1 : Fintype.card {k : Fin N // r k ≠ 0} =
      (Finset.univ.filter fun k : Fin N ↦ ¬r k = 0).card := by
    rw [Fintype.card_subtype]
  omega

private lemma invTorusHomeomorphUnitAddTorus_hamFlow {V : SymMatrix N} (hV : V.1.PosDef)
    (ψ : PhaseSpace N) (t : ℝ) :
    invTorusHomeomorphUnitAddTorus V hV (action_nonneg V ψ)
        ⟨hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ,
          (hamFlow_mem_invTorus_iff ((mem_posDefSet_iff V).mpr hV) (action V ψ) t ψ).mpr
            ((mem_invTorus_iff V (action V ψ) ψ).mpr fun _ ↦ rfl)⟩ =
      UnitAddTorus.torusMk (fun k : {k : Fin N // action V ψ k ≠ 0} ↦
        -(t / (2 * Real.pi)) * freq V k.1) +
        invTorusHomeomorphUnitAddTorus V hV (action_nonneg V ψ)
          ⟨ψ, (mem_invTorus_iff V (action V ψ) ψ).mpr fun _ ↦ rfl⟩ := by
  have hV' : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr hV
  apply TauCeti.unitAddTorusEquivPiCircle.injective
  apply Additive.toMul.injective
  ext k
  rw [map_add, toMul_add, Pi.mul_apply,
    toMul_unitAddTorusEquivPiCircle_invTorusHomeomorphUnitAddTorus,
    toMul_unitAddTorusEquivPiCircle_invTorusHomeomorphUnitAddTorus,
    TauCeti.toMul_unitAddTorusEquivPiCircle_apply, Circle.coe_mul,
    UnitAddTorus.torusMk_apply, AddCircle.toCircle_apply_mk]
  have hangle : (2 * Real.pi / 1 * (-(t / (2 * Real.pi)) * freq V k.1)) = -(freq V k.1 * t) := by
    field_simp [Real.pi_ne_zero]
  rw [hangle, Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp only [invTorusHomeomorphPiCircle_apply_coe, qTilde_hamFlow hV', pTilde_hamFlow hV']
  have hωne : freq V k.1 ≠ 0 := (freq_pos hV' k.1).ne'
  have hrne : action V ψ k.1 ≠ 0 := k.2
  apply Complex.ext <;> simp [Real.cos_neg, Real.sin_neg] <;> field_simp [hωne, hrne] <;> ring

/-- Lemma 2 (2), repaired under `VindSharp`: for $V \in \mathbf{V}_{ind}'$
and any $\psi \in L$, the forward orbit closure $\overline{\{e^{tA}\psi : t \ge 0\}}$ coincides
with the invariant torus $T(r_1(\psi), \dots, r_N(\psi))$ (`main.tex:407-411`). -/
theorem closure_hamFlow_nonneg_eq_invTorus {V : SymMatrix N} (hV : V ∈ VindSharp N)
    (ψ : PhaseSpace N) :
    closure {hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ | t ≥ 0} = invTorus V (action V ψ) := by
  classical
  rw [mem_VindSharp_iff] at hV
  have hV' : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr hV.1
  have hψ_mem : ψ ∈ invTorus V (action V ψ) := (mem_invTorus_iff _ _ _).mpr fun _ ↦ rfl
  let S := {k : Fin N // action V ψ k ≠ 0}
  let e := invTorusHomeomorphUnitAddTorus V hV.1 (action_nonneg V ψ)
  let x₀ : UnitAddTorus S := e ⟨ψ, hψ_mem⟩
  let s : S → ℝ := fun k ↦ -(freq V k.1 / (2 * Real.pi))
  have hs : LinearIndependent ℚ s := by
    have hli : LinearIndependent ℚ (freq V) := by convert hV.2 using 1; ext k; exact freq_def V k
    have hsub := hli.comp (Subtype.val : S → Fin N) Subtype.val_injective
    have hc : (-(1 / (2 * Real.pi)) : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [Fintype.linearIndependent_iff] at hsub ⊢; intro g hg k
    have hg' : ∑ j : S, (g j : ℝ) * freq V j.1 = 0 := by
      have hmul : (-(1 / (2 * Real.pi)) : ℝ) * ∑ j : S, (g j : ℝ) * freq V j.1 = 0 := by
        rw [Finset.mul_sum]; convert hg using 1
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [s, Rat.smul_def]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hc
    exact hsub g (by simpa only [Rat.smul_def, Function.comp_apply] using hg') k
  have hdense_pos := UnitAddTorus.denseRange_pos_smul_torusMk hs
  let orbTorus : Set (UnitAddTorus S) :=
    {x | ∃ t : ℝ, 0 ≤ t ∧ UnitAddTorus.torusMk (t • s) + x₀ = x}
  have hclosure_torus : closure orbTorus = Set.univ := by
    apply Set.eq_univ_of_forall; intro y
    have hsub : Homeomorph.addRight x₀ ''
        (Set.range fun r : Set.Ioi (0 : ℝ) ↦ UnitAddTorus.torusMk ((r : ℝ) • s)) ⊆ orbTorus := by
      rintro _ ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩; exact ⟨t, ht.le, rfl⟩
    refine closure_mono hsub ?_
    rw [← (Homeomorph.addRight x₀).image_closure _, hdense_pos.closure_range]
    exact ⟨y - x₀, trivial, sub_add_cancel y x₀⟩
  let F : UnitAddTorus S → PhaseSpace N := Subtype.val ∘ e.symm
  have hF_emb : Topology.IsClosedEmbedding F :=
    (isClosed_invTorus V (action V ψ)).isClosedEmbedding_subtypeVal.comp e.symm.isClosedEmbedding
  have he_orb : ∀ t : ℝ, e.symm (UnitAddTorus.torusMk (t • s) + x₀) =
      ⟨hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ,
        (hamFlow_mem_invTorus_iff hV' (action V ψ) t ψ).mpr hψ_mem⟩ := fun t ↦ by
    apply e.injective; rw [e.apply_symm_apply]
    dsimp [e]; rw [invTorusHomeomorphUnitAddTorus_hamFlow hV.1 ψ t]
    congr 1; congr 1; ext k; simp only [s, Pi.smul_apply, smul_eq_mul]; ring
  have hF_img : F '' orbTorus = {hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ | t ≥ 0} := by
    ext φ; constructor
    · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (congrArg Subtype.val (he_orb t)).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨UnitAddTorus.torusMk (t • s) + x₀, ⟨t, ht, rfl⟩, congrArg Subtype.val (he_orb t)⟩
  rw [← hF_img, hF_emb.closure_image_eq, hclosure_torus, Set.image_univ,
    Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_val]

/-- Full-line $\mathbb{R}$-orbit closure version of Lemma 2 (2) under
`VindSharp` (`main.tex:407-411`). -/
theorem closure_range_hamFlow_eq_invTorus {V : SymMatrix N} (hV : V ∈ VindSharp N)
    (ψ : PhaseSpace N) :
    closure (Set.range fun t : ℝ ↦ hamFlow (V : Matrix (Fin N) (Fin N) ℝ) t ψ) =
      invTorus V (action V ψ) := by
  have hV' : V ∈ posDefSet N := (mem_posDefSet_iff V).mpr ((mem_VindSharp_iff V).mp hV).1
  refine Set.Subset.antisymm ?_ ?_
  · refine (isClosed_invTorus V (action V ψ)).closure_subset_iff.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact (hamFlow_mem_invTorus_iff hV' (action V ψ) t ψ).mpr
      ((mem_invTorus_iff _ _ _).mpr fun _ ↦ rfl)
  · rw [← closure_hamFlow_nonneg_eq_invTorus hV ψ]
    exact closure_mono (by rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩)

/-- Lemma 2 (3), nonemptiness: every $T(r)$ with $r \ge 0$ is nonempty
for $V \in \mathbf{V}$ (`main.tex:413-415`). -/
theorem invTorus_nonempty {V : SymMatrix N} (hV : V ∈ posDefSet N) {r : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) : (invTorus V r).Nonempty :=
  ⟨invTorusEmbed V r (fun _ ↦ 1),
    invTorusEmbed_mem_invTorus V ((mem_posDefSet_iff V).mp hV) hr (fun _ ↦ 1)⟩

/-- Lemma 2 (3), uniqueness: distinct $r, r' \ge 0$ define distinct
invariant tori (`main.tex:413-415`). -/
theorem invTorus_eq_iff {V : SymMatrix N} (hV : V ∈ posDefSet N) {r r' : Fin N → ℝ}
    (hr : ∀ k, 0 ≤ r k) : invTorus V r = invTorus V r' ↔ r = r' := by
  refine ⟨fun heq ↦ funext fun k ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨ψ, hψ⟩ := invTorus_nonempty hV hr
  exact (hψ k).symm.trans ((heq ▸ hψ) k)

/-- Lemma 2 (3), energy shell characterization: $T(r) \subseteq
\mathcal{M}_h$ iff $\sum_{k=1}^N r_k^2 = 2h$ (`main.tex:415-419`). -/
theorem invTorus_subset_energySurface_iff {V : SymMatrix N} (hV : V ∈ posDefSet N)
    {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (h : ℝ) :
    invTorus V r ⊆ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h ↔ ∑ k, r k ^ 2 = 2 * h := by
  refine ⟨fun hsub ↦ ?_, fun hsum ψ hψ ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := invTorus_nonempty hV hr
    have hE := (mem_energySurface_iff _ _ _).mp (hsub hψ)
    rw [hamiltonian_eq_half_sum_actionSq V ψ] at hE
    have hact : ∑ k, actionSq V ψ k = ∑ k, r k ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      rw [← sq_action hV ψ k, hψ k]
    linarith
  · rw [mem_energySurface_iff, hamiltonian_eq_half_sum_actionSq V ψ]
    have hact : ∑ k, actionSq V ψ k = ∑ k, r k ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      rw [← sq_action hV ψ k, hψ k]
    rw [hact, hsum]; ring

theorem invTorus_subset_unitEnergySurface_iff {V : SymMatrix N} (hV : V ∈ posDefSet N)
    {r : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) :
    invTorus V r ⊆ unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ) ↔ r ∈ torusIndexSet N := by
  rw [unitEnergySurface_def, invTorus_subset_energySurface_iff hV hr (1 / 2),
    mem_torusIndexSet_iff]
  norm_num [hr]

end ActionAngleLemma

end

end Papers.arxiv_1503_04531
