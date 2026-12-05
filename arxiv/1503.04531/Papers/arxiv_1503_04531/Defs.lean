module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Core Definitions for Linear Multi-Particle Hamiltonian Systems with Velocity Flips

This module defines the phase space, quadratic Hamiltonian, energy surfaces, piecewise
deterministic flip dynamics, mixing subspaces, allowed positive-definite potential classes,
inter-flip time distribution assumption `A0)`, and Liouville surface measure for the linear
multi-particle Hamiltonian system with velocity flips of particle 1 (`arXiv:1503.04531`,
Section 2, Section 3, and Section 4).

## Main declarations

- `Papers.arxiv_1503_04531.CoordSpace`, `Papers.arxiv_1503_04531.PhaseSpace`,
  `Papers.arxiv_1503_04531.qPart`, `Papers.arxiv_1503_04531.pPart`,
  `Papers.arxiv_1503_04531.mkPhase`, `Papers.arxiv_1503_04531.eVec`,
  `Papers.arxiv_1503_04531.gUnit`, `Papers.arxiv_1503_04531.g1`
- `Papers.arxiv_1503_04531.hamiltonian`, `Papers.arxiv_1503_04531.hamInner`,
  `Papers.arxiv_1503_04531.hamNorm`, `Papers.arxiv_1503_04531.energySurface`
- `Papers.arxiv_1503_04531.hamMatrix`, `Papers.arxiv_1503_04531.hamFlow`,
  `Papers.arxiv_1503_04531.velFlip`, `Papers.arxiv_1503_04531.jumpMap`,
  `Papers.arxiv_1503_04531.jumpEval`, `Papers.arxiv_1503_04531.reachableSet`,
  `Papers.arxiv_1503_04531.posOrthant`
- `Papers.arxiv_1503_04531.mixingCoordSubspace`, `Papers.arxiv_1503_04531.mixingSubspace`,
  `Papers.arxiv_1503_04531.invariantNullSubspace`, `Papers.arxiv_1503_04531.SymMatrix`,
  `Papers.arxiv_1503_04531.posDefSet`, `Papers.arxiv_1503_04531.Vplus`,
  `Papers.arxiv_1503_04531.Vind`, `Papers.arxiv_1503_04531.VindSharp`
- `Papers.arxiv_1503_04531.energyToSphereCLE`, `Papers.arxiv_1503_04531.sphereEquivEnergy`,
  `Papers.arxiv_1503_04531.gradHamiltonian`, `Papers.arxiv_1503_04531.liouvilleMeasure`,
  `Papers.arxiv_1503_04531.IsInterFlipDensity`, `Papers.arxiv_1503_04531.tauLaw`,
  `Papers.arxiv_1503_04531.embeddedKernel`

## Source correspondence

Corresponds to definitions in `main.tex` (`arXiv:1503.04531`):

- Section 2 (`main.tex:151-306`): phase space $L = \mathbb{R}^{2N}$, quadratic Hamiltonian
  $H(\psi)$, energy surface $\mathcal{M}_h$, mixing subspace $L_-(V)$, matrix classes
  $\mathbf{V}, \mathbf{V}^+, \mathbf{V}_{ind}$, velocity flip $I$, linear flow $e^{tA}$,
  jump operator $J(t) = I e^{tA}$, reachable set $\mathcal{J}_m(\psi)$, density assumption
  `A0)`, and Liouville measure $\pi$.
- Section 3 (`main.tex:337-345, 424-428, 470, 584, 770-773`): $J_m^\psi$ on $\Omega_m$,
  invariant torus index set $\mathbf{T}$, vectors $g_1$ and $(0, e_1)^T$, energy norm
  $\|\psi\|_H$.
- Appendix (`main.tex:1581-1597`): orthogonal complement $L_0 = L_-^\perp$.

## Formalization notes

Literal `main.tex:205-207` defines $\mathbf{V}_{ind}$ (`Vind`) by $\mathbb{Q}$-linear
independence of the eigenvalues $\omega_k^2$ of $V$, whereas the repaired class `VindSharp`
requires $\mathbb{Q}$-linear independence of the oscillator frequencies
$\omega_k = \sqrt{\lambda_k}$. See `MixingSubspace.lean`, `ActionAngle.lean`,
`CounterexampleAndN1.lean`, and `README.md`.
-/

public section

open MeasureTheory Measure Module Set Filter Metric
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1503_04531

noncomputable section

section PhaseSpace

/-- The $N$-dimensional coordinate/momentum space $\mathbb{R}^N$. -/
abbrev CoordSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The $2N$-dimensional phase space $L = \mathbb{R}^{2N}$ indexed by `Fin N ⊕ Fin N`,
with first summand for positions $q$ and second summand for momenta $p$. -/
abbrev PhaseSpace (N : ℕ) := EuclideanSpace ℝ (Fin N ⊕ Fin N)

/-- Symmetric real $N \times N$ matrices as a Hilbert space of dimension $N(N+1)/2$. -/
abbrev SymMatrix (N : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)

variable {N : ℕ}

/-- The position projection $q \in \mathbb{R}^N$ of a phase-space vector $\psi = (q, p)^T$. -/
def qPart (ψ : PhaseSpace N) : CoordSpace N := WithLp.toLp 2 (fun i ↦ ψ (Sum.inl i))

/-- The momentum projection $p \in \mathbb{R}^N$ of a phase-space vector $\psi = (q, p)^T$. -/
def pPart (ψ : PhaseSpace N) : CoordSpace N := WithLp.toLp 2 (fun i ↦ ψ (Sum.inr i))

/-- Assemble $\psi = (q, p)^T \in L$ from $q, p \in \mathbb{R}^N$. -/
def mkPhase (q p : CoordSpace N) : PhaseSpace N := WithLp.toLp 2 (Sum.elim q.ofLp p.ofLp)

/-- Unfolding lemma for `qPart`. -/
lemma qPart_def (ψ : PhaseSpace N) : qPart ψ = WithLp.toLp 2 (fun i ↦ ψ (Sum.inl i)) := by rfl

/-- Unfolding lemma for `pPart`. -/
lemma pPart_def (ψ : PhaseSpace N) : pPart ψ = WithLp.toLp 2 (fun i ↦ ψ (Sum.inr i)) := by rfl

/-- Unfolding lemma for `mkPhase`. -/
lemma mkPhase_def (q p : CoordSpace N) :
    mkPhase q p = WithLp.toLp 2 (Sum.elim q.ofLp p.ofLp) := by rfl

@[simp, grind =] lemma qPart_apply (ψ : PhaseSpace N) (i : Fin N) :
    qPart ψ i = ψ (Sum.inl i) := by rfl

@[simp, grind =] lemma pPart_apply (ψ : PhaseSpace N) (i : Fin N) :
    pPart ψ i = ψ (Sum.inr i) := by rfl

@[simp, grind =] lemma mkPhase_apply_inl (q p : CoordSpace N) (i : Fin N) :
    mkPhase q p (Sum.inl i) = q i := by rfl

@[simp, grind =] lemma mkPhase_apply_inr (q p : CoordSpace N) (i : Fin N) :
    mkPhase q p (Sum.inr i) = p i := by rfl

@[simp] lemma qPart_mkPhase (q p : CoordSpace N) : qPart (mkPhase q p) = q := by
  ext i; simp

@[simp] lemma pPart_mkPhase (q p : CoordSpace N) : pPart (mkPhase q p) = p := by
  ext i; simp

@[simp] lemma mkPhase_qPart_pPart (ψ : PhaseSpace N) : mkPhase (qPart ψ) (pPart ψ) = ψ := by
  ext x; cases x <;> simp

@[simp] lemma qPart_zero : qPart (0 : PhaseSpace N) = 0 := by ext i; simp
@[simp] lemma pPart_zero : pPart (0 : PhaseSpace N) = 0 := by ext i; simp
@[simp] lemma mkPhase_zero : mkPhase (0 : CoordSpace N) 0 = 0 := by ext x; cases x <;> simp

@[simp] lemma qPart_add (u w : PhaseSpace N) : qPart (u + w) = qPart u + qPart w := by ext i; simp
@[simp] lemma pPart_add (u w : PhaseSpace N) : pPart (u + w) = pPart u + pPart w := by ext i; simp
@[simp] lemma mkPhase_add (q₁ q₂ p₁ p₂ : CoordSpace N) :
    mkPhase (q₁ + q₂) (p₁ + p₂) = mkPhase q₁ p₁ + mkPhase q₂ p₂ := by
  ext x; cases x <;> simp

@[simp] lemma qPart_neg (u : PhaseSpace N) : qPart (-u) = -qPart u := by ext i; simp
@[simp] lemma pPart_neg (u : PhaseSpace N) : pPart (-u) = -pPart u := by ext i; simp
@[simp] lemma mkPhase_neg (q p : CoordSpace N) : mkPhase (-q) (-p) = -mkPhase q p := by
  ext x; cases x <;> simp

@[simp] lemma qPart_sub (u w : PhaseSpace N) : qPart (u - w) = qPart u - qPart w := by ext i; simp
@[simp] lemma pPart_sub (u w : PhaseSpace N) : pPart (u - w) = pPart u - pPart w := by ext i; simp

@[simp] lemma qPart_smul (c : ℝ) (u : PhaseSpace N) : qPart (c • u) = c • qPart u := by
  ext i; simp

@[simp] lemma pPart_smul (c : ℝ) (u : PhaseSpace N) : pPart (c • u) = c • pPart u := by
  ext i; simp

@[simp] lemma mkPhase_smul (c : ℝ) (q p : CoordSpace N) :
    mkPhase (c • q) (c • p) = c • mkPhase q p := by
  ext x; cases x <;> simp

/-- `qPart` as a continuous linear map `PhaseSpace N →L[ℝ] CoordSpace N`. -/
def qPartCLM (N : ℕ) : PhaseSpace N →L[ℝ] CoordSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := qPart
      map_add' := qPart_add
      map_smul' := qPart_smul }

/-- `pPart` as a continuous linear map `PhaseSpace N →L[ℝ] CoordSpace N`. -/
def pPartCLM (N : ℕ) : PhaseSpace N →L[ℝ] CoordSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := pPart
      map_add' := pPart_add
      map_smul' := pPart_smul }

@[simp] lemma qPartCLM_apply (ψ : PhaseSpace N) : qPartCLM N ψ = qPart ψ := by rfl
@[simp] lemma pPartCLM_apply (ψ : PhaseSpace N) : pPartCLM N ψ = pPart ψ := by rfl

@[fun_prop] lemma continuous_qPart : Continuous (qPart (N := N)) := (qPartCLM N).continuous
@[fun_prop] lemma continuous_pPart : Continuous (pPart (N := N)) := (pPartCLM N).continuous

/-- `mkPhase` as a continuous linear equivalence
`(CoordSpace N × CoordSpace N) ≃L[ℝ] PhaseSpace N`. -/
def phaseProdEquiv (N : ℕ) : (CoordSpace N × CoordSpace N) ≃L[ℝ] PhaseSpace N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun qp ↦ mkPhase qp.1 qp.2
      invFun := fun ψ ↦ (qPart ψ, pPart ψ)
      left_inv := fun ⟨q, p⟩ ↦ by simp
      right_inv := fun ψ ↦ mkPhase_qPart_pPart ψ
      map_add' := fun ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ ↦ by simp
      map_smul' := fun c ⟨q, p⟩ ↦ by simp }

@[simp] lemma phaseProdEquiv_apply (q p : CoordSpace N) :
    phaseProdEquiv N (q, p) = mkPhase q p := by rfl

@[simp] lemma phaseProdEquiv_symm_apply (ψ : PhaseSpace N) :
    (phaseProdEquiv N).symm ψ = (qPart ψ, pPart ψ) := by rfl

@[fun_prop] lemma continuous_mkPhase :
    Continuous (fun qp : CoordSpace N × CoordSpace N ↦ mkPhase qp.1 qp.2) :=
  (phaseProdEquiv N).continuous

/-- The Euclidean inner product on $L = \mathbb{R}^{2N}$ splits as
`(q, q')₂ + (p, p')₂` (`main.tex:165`). -/
theorem inner_phaseSpace_eq (u w : PhaseSpace N) :
    ⟪u, w⟫_ℝ = ⟪qPart u, qPart w⟫_ℝ + ⟪pPart u, pPart w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fintype.sum_sum_type, qPart_apply, pPart_apply]

theorem inner_mkPhase (q₁ p₁ q₂ p₂ : CoordSpace N) :
    ⟪mkPhase q₁ p₁, mkPhase q₂ p₂⟫_ℝ = ⟪q₁, q₂⟫_ℝ + ⟪p₁, p₂⟫_ℝ := by
  rw [inner_phaseSpace_eq, qPart_mkPhase, pPart_mkPhase, qPart_mkPhase, pPart_mkPhase]

/-- Standard basis vector $e_i \in \mathbb{R}^N$. -/
def eVec (i : Fin N) : CoordSpace N := EuclideanSpace.single i 1

lemma eVec_def (i : Fin N) : eVec i = EuclideanSpace.single i 1 := by rfl

@[simp, grind =] lemma eVec_apply (i j : Fin N) : eVec i j = if j = i then 1 else 0 := by
  simp [eVec, EuclideanSpace.single]

lemma inner_eVec_left (i : Fin N) (v : CoordSpace N) : ⟪eVec i, v⟫_ℝ = v i := by
  simp [eVec, EuclideanSpace.inner_single_left]

lemma inner_eVec_right (i : Fin N) (v : CoordSpace N) : ⟪v, eVec i⟫_ℝ = v i := by
  simp [eVec, EuclideanSpace.inner_single_right]

lemma norm_eVec (i : Fin N) : ‖eVec i‖ = 1 := by
  simp [eVec]

/-- Unit vector $g_{\mathrm{unit}} = (0, e_1)^T \in L$ used in the projector formulation
$I = E - 2 P_1$ (`main.tex:470, 828`). -/
def gUnit [NeZero N] : PhaseSpace N := mkPhase 0 (eVec 0)

lemma gUnit_def [NeZero N] : (gUnit (N := N)) = mkPhase 0 (eVec 0) := by rfl

@[simp] lemma qPart_gUnit [NeZero N] : qPart (gUnit (N := N)) = 0 := by
  rw [gUnit_def, qPart_mkPhase]

@[simp] lemma pPart_gUnit [NeZero N] : pPart (gUnit (N := N)) = eVec 0 := by
  rw [gUnit_def, pPart_mkPhase]

lemma norm_gUnit [NeZero N] : ‖(gUnit (N := N))‖ = 1 := by
  have hsq : ‖(gUnit (N := N))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_phaseSpace_eq]
    simp [norm_eVec]
  nlinarith [norm_nonneg (gUnit (N := N))]

lemma inner_gUnit_right [NeZero N] (ψ : PhaseSpace N) :
    ⟪ψ, gUnit⟫_ℝ = pPart ψ 0 := by
  rw [inner_phaseSpace_eq, qPart_gUnit, pPart_gUnit, inner_zero_right, zero_add, inner_eVec_right]

/-- Distinguished energy-shell vector $g_1 = \sqrt{2h}\,(0, e_1)^T \in \mathcal{M}_h$
(at $h = 1/2$, $g_1 = \sqrt{2}\,(0, e_1)^T$ as in `main.tex:584`). -/
def g1 [NeZero N] (h : ℝ := 1 / 2) : PhaseSpace N := Real.sqrt (2 * h) • gUnit

lemma g1_def [NeZero N] (h : ℝ) : (g1 (N := N) h) = Real.sqrt (2 * h) • gUnit := by rfl

end PhaseSpace

section HamiltonianAndDynamics

variable {N : ℕ}

/-- The quadratic Hamiltonian $H(\psi) = \frac{1}{2}\|p\|^2 + \frac{1}{2}(q, V q)_2$
(`main.tex:169`). -/
def hamiltonian (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) : ℝ :=
  (1 / 2 : ℝ) * ⟪pPart ψ, pPart ψ⟫_ℝ +
    (1 / 2 : ℝ) * ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ

lemma hamiltonian_def (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    hamiltonian V ψ = (1 / 2 : ℝ) * ⟪pPart ψ, pPart ψ⟫_ℝ +
      (1 / 2 : ℝ) * ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ := by rfl

/-- The energy inner product $(u, w)_H = (p_u, p_w)_2 + (q_u, V q_w)_2$ (`main.tex:886, 892`). -/
def hamInner (V : Matrix (Fin N) (Fin N) ℝ) (u w : PhaseSpace N) : ℝ :=
  ⟪pPart u, pPart w⟫_ℝ + ⟪qPart u, Matrix.toEuclideanLin V (qPart w)⟫_ℝ

lemma hamInner_def (V : Matrix (Fin N) (Fin N) ℝ) (u w : PhaseSpace N) :
    hamInner V u w = ⟪pPart u, pPart w⟫_ℝ +
      ⟪qPart u, Matrix.toEuclideanLin V (qPart w)⟫_ℝ := by rfl

/-- The energy norm $\|\psi\|_H = \sqrt{H(\psi)}$ (`main.tex:772`). -/
def hamNorm (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) : ℝ :=
  Real.sqrt (hamiltonian V ψ)

lemma hamNorm_def (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    hamNorm V ψ = Real.sqrt (hamiltonian V ψ) := by rfl

lemma two_mul_hamiltonian_eq_hamInner (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    2 * hamiltonian V ψ = hamInner V ψ ψ := by
  simp only [hamiltonian_def, hamInner_def]; ring

lemma hamiltonian_smul (V : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (ψ : PhaseSpace N) :
    hamiltonian V (c • ψ) = c ^ 2 * hamiltonian V ψ := by
  simp only [hamiltonian_def, pPart_smul, qPart_smul, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

@[fun_prop] lemma continuous_hamiltonian (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (hamiltonian V) := by
  have h1 : Continuous fun ψ : PhaseSpace N ↦ ⟪pPart ψ, pPart ψ⟫_ℝ :=
    continuous_pPart.inner continuous_pPart
  have h2 : Continuous fun ψ : PhaseSpace N ↦ ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ :=
    continuous_qPart.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) V).continuous.comp continuous_qPart)
  have heq : hamiltonian V = fun ψ ↦
      (1 / 2 : ℝ) * ⟪pPart ψ, pPart ψ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ := by
    funext ψ; exact hamiltonian_def V ψ
  rw [heq]
  exact (continuous_const.mul h1).add (continuous_const.mul h2)

/-- The constant-energy manifold $\mathcal{M}_h = \{\psi \in L \mid H(\psi) = h\}$
(`main.tex:179`). -/
def energySurface (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : Set (PhaseSpace N) :=
  {ψ | hamiltonian V ψ = h}

lemma mem_energySurface_iff (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (ψ : PhaseSpace N) :
    ψ ∈ energySurface V h ↔ hamiltonian V ψ = h := by rfl

@[simp] lemma g1_mem_energySurface [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) {h : ℝ}
    (hh : 0 ≤ h) : g1 h ∈ energySurface V h := by
  rw [mem_energySurface_iff, g1_def, hamiltonian_smul, Real.sq_sqrt (by linarith)]
  simp only [hamiltonian_def, pPart_gUnit, qPart_gUnit, map_zero, inner_zero_right, mul_zero,
    add_zero, real_inner_self_eq_norm_sq, norm_eVec, one_pow, mul_one]
  ring

/-- The normalized energy surface $\mathcal{M} = \mathcal{M}_{1/2}$ (`main.tex:425`). -/
def unitEnergySurface (V : Matrix (Fin N) (Fin N) ℝ) : Set (PhaseSpace N) :=
  energySurface V (1 / 2)

lemma unitEnergySurface_def (V : Matrix (Fin N) (Fin N) ℝ) :
    unitEnergySurface V = energySurface V (1 / 2) := by rfl

/-- Block matrix $A = \begin{pmatrix} 0 & I_N \\ -V & 0 \end{pmatrix}$ of the linear
Hamiltonian vector field $\dot{\psi} = A \psi$ (`main.tex:242-249`). -/
def hamMatrix (V : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-V) 0

lemma hamMatrix_def (V : Matrix (Fin N) (Fin N) ℝ) :
    hamMatrix V = Matrix.fromBlocks 0 1 (-V) 0 := by rfl

lemma hamMatrix_toEuclideanCLM_apply (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) ψ =
      mkPhase (pPart ψ) (-Matrix.toEuclideanLin V (qPart ψ)) := by
  ext x
  change (hamMatrix V).mulVec ψ.ofLp x = _
  rw [hamMatrix_def, Matrix.mulVec, dotProduct]
  cases x with
  | inl i =>
    simp [Fintype.sum_sum_type, Matrix.one_apply]
  | inr i =>
    simp [Fintype.sum_sum_type, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]

/-- Hamiltonian flow $e^{tA}$ acting on phase space $L$ (`main.tex:254`). -/
def hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V))

lemma hamFlow_def (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    hamFlow V t = NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)) := by rfl

@[simp] lemma hamFlow_zero (V : Matrix (Fin N) (Fin N) ℝ) :
    hamFlow V 0 = ContinuousLinearMap.id ℝ (PhaseSpace N) := by
  rw [hamFlow_def, zero_smul, NormedSpace.exp_zero]
  rfl

lemma hamFlow_add (V : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    hamFlow V (s + t) = (hamFlow V s).comp (hamFlow V t) := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  rw [hamFlow_def, add_smul, NormedSpace.exp_add_of_commute hcomm, hamFlow_def, hamFlow_def]
  rfl

lemma hamFlow_neg_comp (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    (hamFlow V (-t)).comp (hamFlow V t) = ContinuousLinearMap.id ℝ (PhaseSpace N) := by
  rw [← hamFlow_add, neg_add_cancel, hamFlow_zero]

lemma hamFlow_comp_neg (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    (hamFlow V t).comp (hamFlow V (-t)) = ContinuousLinearMap.id ℝ (PhaseSpace N) := by
  rw [← hamFlow_add, add_neg_cancel, hamFlow_zero]

lemma hasDerivAt_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) (t : ℝ) :
    HasDerivAt (fun s ↦ hamFlow V s ψ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (hamFlow V t ψ)) t := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)
  let L : (PhaseSpace N →L[ℝ] PhaseSpace N) →L[ℝ] PhaseSpace N :=
    ContinuousLinearMap.apply ℝ (PhaseSpace N) ψ
  have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  have hd := L.hasFDerivAt.comp_hasDerivAt t hexp
  have heq : (fun s ↦ hamFlow V s ψ) = fun s ↦ L (NormedSpace.exp (s • A)) := by
    funext s; rw [hamFlow_def]; rfl
  rw [heq]
  refine hd.congr_deriv ?_
  have hcomm : Commute (NormedSpace.exp (t • A)) A :=
    Commute.exp_left ((Commute.refl A).smul_left t)
  change (NormedSpace.exp (t • A) * A) ψ = A (hamFlow V t ψ)
  rw [hcomm.eq, hamFlow_def]
  rfl

@[fun_prop] lemma continuous_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun p : ℝ × PhaseSpace N ↦ hamFlow V p.1 p.2) := by
  let : NormedAlgebra ℚ (PhaseSpace N →L[ℝ] PhaseSpace N) := TauCeti.normedAlgebraRatOfReal
  have heq : (fun p : ℝ × PhaseSpace N ↦ hamFlow V p.1 p.2) =
      fun p ↦ NormedSpace.exp (p.1 • Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)) p.2 := by
    funext p; rw [hamFlow_def]
  rw [heq]
  have hM : Continuous fun p : ℝ × PhaseSpace N ↦
      NormedSpace.exp (p.1 • Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V)) :=
    NormedSpace.exp_continuous.comp (continuous_fst.smul continuous_const)
  exact hM.clm_apply continuous_snd

lemma hamInner_comm (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian) (u w : PhaseSpace N) :
    hamInner V u w = hamInner V w u := by
  simp only [hamInner_def, real_inner_comm (pPart u) (pPart w)]
  congr 1
  have hsym : Vᴴ = V := hV.eq
  calc ⟪qPart u, Matrix.toEuclideanLin V (qPart w)⟫_ℝ
      = ⟪(Matrix.toEuclideanLin V).adjoint (qPart u), qPart w⟫_ℝ :=
        (LinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪Matrix.toEuclideanLin Vᴴ (qPart u), qPart w⟫_ℝ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪Matrix.toEuclideanLin V (qPart u), qPart w⟫_ℝ := by rw [hsym]
    _ = ⟪qPart w, Matrix.toEuclideanLin V (qPart u)⟫_ℝ := real_inner_comm _ _

lemma hamInner_hamMatrix_self (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian)
    (u w : PhaseSpace N) :
    hamInner V (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) u) w =
      -hamInner V u (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) w) := by
  rw [hamInner_def, hamInner_def, hamMatrix_toEuclideanCLM_apply, hamMatrix_toEuclideanCLM_apply,
    pPart_mkPhase, qPart_mkPhase, pPart_mkPhase, qPart_mkPhase, inner_neg_left, inner_neg_right]
  have hsym : ⟪Matrix.toEuclideanLin V (qPart u), pPart w⟫_ℝ =
      ⟪qPart u, Matrix.toEuclideanLin V (pPart w)⟫_ℝ := by
    calc ⟪Matrix.toEuclideanLin V (qPart u), pPart w⟫_ℝ
        = ⟪Matrix.toEuclideanLin Vᴴ (qPart u), pPart w⟫_ℝ := by rw [hV.eq]
      _ = ⟪(Matrix.toEuclideanLin V).adjoint (qPart u), pPart w⟫_ℝ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = ⟪qPart u, Matrix.toEuclideanLin V (pPart w)⟫_ℝ := LinearMap.adjoint_inner_left _ _ _
  rw [hsym]
  ring

lemma hamiltonian_hamFlow (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian) (t : ℝ)
    (ψ : PhaseSpace N) : hamiltonian V (hamFlow V t ψ) = hamiltonian V ψ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ hamiltonian V (hamFlow V r ψ)) 0 s := fun s ↦ by
    have hf : HasDerivAt (fun r ↦ hamFlow V r ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (hamFlow V s ψ)) s :=
      hasDerivAt_hamFlow V ψ s
    have hq : HasDerivAt (fun r ↦ qPart (hamFlow V r ψ))
        (qPart (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (hamFlow V s ψ))) s :=
      (qPartCLM N).hasFDerivAt.comp_hasDerivAt s hf
    have hp : HasDerivAt (fun r ↦ pPart (hamFlow V r ψ))
        (pPart (Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) (hamFlow V s ψ))) s :=
      (pPartCLM N).hasFDerivAt.comp_hasDerivAt s hf
    have h1 := hp.inner ℝ hp
    have h2 := hq.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) V).hasFDerivAt.comp_hasDerivAt s hq)
    have hsum := (h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))
    have heq : (fun r ↦ hamiltonian V (hamFlow V r ψ)) =ᶠ[𝓝 s]
        ((fun t ↦ 1 / 2 * ⟪pPart (hamFlow V t ψ), pPart (hamFlow V t ψ)⟫_ℝ) +
          fun t ↦ 1 / 2 * ⟪qPart (hamFlow V t ψ),
            (Matrix.toEuclideanCLM (𝕜 := ℝ) V) (qPart (hamFlow V t ψ))⟫_ℝ) := by
      refine Eventually.of_forall fun r ↦ ?_
      simp [hamiltonian_def, Matrix.toEuclideanCLM_apply]
    refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
    set u := hamFlow V s ψ
    set Au := Matrix.toEuclideanCLM (𝕜 := ℝ) (hamMatrix V) u
    have hperp := hamInner_hamMatrix_self V hV u u
    have hcomm' := hamInner_comm V hV u Au
    have hzero : hamInner V Au u = 0 := by linarith
    have hsymV : ⟪qPart Au, Matrix.toEuclideanLin V (qPart u)⟫_ℝ =
        ⟪qPart u, Matrix.toEuclideanLin V (qPart Au)⟫_ℝ := by
      calc ⟪qPart Au, Matrix.toEuclideanLin V (qPart u)⟫_ℝ
          = ⟪qPart Au, Matrix.toEuclideanLin Vᴴ (qPart u)⟫_ℝ := by rw [hV.eq]
        _ = ⟪qPart Au, (Matrix.toEuclideanLin V).adjoint (qPart u)⟫_ℝ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        _ = ⟪Matrix.toEuclideanLin V (qPart Au), qPart u⟫_ℝ :=
            LinearMap.adjoint_inner_right _ _ _
        _ = ⟪qPart u, Matrix.toEuclideanLin V (qPart Au)⟫_ℝ := real_inner_comm _ _
    have hp_sym : ⟪pPart Au, pPart u⟫_ℝ = ⟪pPart u, pPart Au⟫_ℝ := real_inner_comm _ _
    change 1 / 2 * (⟪pPart u, pPart Au⟫_ℝ + ⟪pPart Au, pPart u⟫_ℝ) +
        1 / 2 * (⟪qPart u, (Matrix.toEuclideanCLM (𝕜 := ℝ) V) (qPart Au)⟫_ℝ +
          ⟪qPart Au, (Matrix.toEuclideanCLM (𝕜 := ℝ) V) (qPart u)⟫_ℝ) = 0
    simp only [Matrix.toEuclideanCLM_apply]
    rw [hamInner_def] at hzero
    linarith [hzero, hsymV, hp_sym]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa using hconst

/-- Velocity flip $I : L \to L$ inverting $p_1$ and fixing $q$ and $p_2, \dots, p_N$
(`main.tex:223-227, 467, 828`). -/
def velFlip [NeZero N] : PhaseSpace N →L[ℝ] PhaseSpace N :=
  ContinuousLinearMap.id ℝ (PhaseSpace N) -
    ((2 : ℝ) • (innerSL ℝ (gUnit (N := N)))).smulRight (gUnit (N := N))

lemma velFlip_def [NeZero N] :
    (velFlip (N := N)) = ContinuousLinearMap.id ℝ (PhaseSpace N) -
      ((2 : ℝ) • (innerSL ℝ (gUnit (N := N)))).smulRight (gUnit (N := N)) := by rfl

lemma velFlip_apply [NeZero N] (ψ : PhaseSpace N) :
    velFlip ψ = ψ - (2 * ⟪ψ, gUnit⟫_ℝ) • gUnit := by
  simp [velFlip_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, mul_smul,
    real_inner_comm]

@[simp] lemma qPart_velFlip [NeZero N] (ψ : PhaseSpace N) : qPart (velFlip ψ) = qPart ψ := by
  rw [velFlip_apply, qPart_sub, qPart_smul, qPart_gUnit, smul_zero, sub_zero]

lemma pPart_velFlip_apply [NeZero N] (ψ : PhaseSpace N) (i : Fin N) :
    pPart (velFlip ψ) i = if i = 0 then -pPart ψ 0 else pPart ψ i := by
  rw [velFlip_apply, pPart_sub, pPart_smul, pPart_gUnit, inner_gUnit_right]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply]
  split_ifs with h <;> simp [h]; ring

@[simp] lemma velFlip_velFlip [NeZero N] (ψ : PhaseSpace N) : velFlip (velFlip ψ) = ψ := by
  ext x
  cases x with
  | inl j =>
    rw [← qPart_apply, ← qPart_apply, qPart_velFlip, qPart_velFlip]
  | inr j =>
    calc (velFlip (velFlip ψ)) (Sum.inr j) = pPart (velFlip (velFlip ψ)) j :=
        (pPart_apply _ _).symm
      _ = pPart ψ j := by
        by_cases h : j = 0 <;> simp only [pPart_velFlip_apply, h, ↓reduceIte, neg_neg]
      _ = ψ (Sum.inr j) := pPart_apply _ _

@[simp] lemma velFlip_comp_velFlip [NeZero N] :
    (velFlip (N := N)).comp velFlip = ContinuousLinearMap.id ℝ (PhaseSpace N) := by
  ext ψ x
  exact congrArg (· x) (velFlip_velFlip ψ)

@[simp] lemma hamiltonian_velFlip [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    hamiltonian V (velFlip ψ) = hamiltonian V ψ := by
  simp only [hamiltonian_def, qPart_velFlip]
  congr 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change pPart (velFlip ψ) i * pPart (velFlip ψ) i = pPart ψ i * pPart ψ i
  rw [pPart_velFlip_apply]
  split_ifs with h <;> [rw [h]; skip] <;> ring

lemma velFlip_gUnit [NeZero N] : velFlip (gUnit (N := N)) = -gUnit := by
  rw [velFlip_apply, real_inner_self_eq_norm_sq, norm_gUnit, one_pow, mul_one, two_smul]
  abel

/-- One-step jump operator $J(t) = I e^{tA}$ (`main.tex:264`). -/
def jumpMap [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  velFlip.comp (hamFlow V t)

lemma jumpMap_def [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    jumpMap V t = velFlip.comp (hamFlow V t) := by rfl

@[simp] lemma jumpMap_apply [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (ψ : PhaseSpace N) :
    jumpMap V t ψ = velFlip (hamFlow V t ψ) := by rfl

@[fun_prop] lemma continuous_jumpMap [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun p : ℝ × PhaseSpace N ↦ jumpMap V p.1 p.2) := by
  have heq : (fun p : ℝ × PhaseSpace N ↦ jumpMap V p.1 p.2) =
      fun p ↦ velFlip (hamFlow V p.1 p.2) := by
    funext p; exact jumpMap_apply V p.1 p.2
  rw [heq]
  exact velFlip.continuous.comp (continuous_hamFlow V)

lemma hamiltonian_jumpMap [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian)
    (t : ℝ) (ψ : PhaseSpace N) : hamiltonian V (jumpMap V t ψ) = hamiltonian V ψ := by
  rw [jumpMap_apply, hamiltonian_velFlip, hamiltonian_hamFlow V hV]

/-- Iterated jump map $J_m^\psi(\tau_1, \dots, \tau_m) = J(\tau_m) \cdots J(\tau_1)\psi$
(`main.tex:337-343`). -/
def jumpEval [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    (m : ℕ) → (Fin m → ℝ) → PhaseSpace N
  | 0, _ => ψ
  | m + 1, τ => jumpMap V (τ (Fin.last m)) (jumpEval V ψ m (Fin.init τ))

@[simp] lemma jumpEval_zero [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (τ : Fin 0 → ℝ) : jumpEval V ψ 0 τ = ψ := by rfl

@[simp] lemma jumpEval_succ [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (m : ℕ) (τ : Fin (m + 1) → ℝ) :
    jumpEval V ψ (m + 1) τ = jumpMap V (τ (Fin.last m)) (jumpEval V ψ m (Fin.init τ)) := by rfl

lemma hamiltonian_jumpEval [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian)
    (ψ : PhaseSpace N) (m : ℕ) (τ : Fin m → ℝ) :
    hamiltonian V (jumpEval V ψ m τ) = hamiltonian V ψ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [jumpEval_succ, hamiltonian_jumpMap V hV, ih]

@[fun_prop] lemma continuous_jumpEval [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N)
    (m : ℕ) : Continuous (jumpEval V ψ m) := by
  induction m with
  | zero =>
    have hfun : jumpEval V ψ 0 = fun _ ↦ ψ := by funext τ; exact jumpEval_zero V ψ τ
    rw [hfun]
    exact continuous_const
  | succ m ih =>
    have hfun : jumpEval V ψ (m + 1) =
        (fun p : ℝ × PhaseSpace N ↦ jumpMap V p.1 p.2) ∘
          (fun τ : Fin (m + 1) → ℝ ↦ (τ (Fin.last m), jumpEval V ψ m (Fin.init τ))) := by
      funext τ; exact jumpEval_succ V ψ m τ
    rw [hfun]
    refine (continuous_jumpMap V).comp ((continuous_apply (Fin.last m)).prodMk ?_)
    exact ih.comp (continuous_pi fun i ↦ continuous_apply i.castSucc)

/-- Open positive orthant $\Omega_m = (0, \infty)^m$ (`main.tex:344`). -/
def posOrthant (m : ℕ) : Set (Fin m → ℝ) := {τ | ∀ i, 0 < τ i}

lemma mem_posOrthant_iff (m : ℕ) (τ : Fin m → ℝ) : τ ∈ posOrthant m ↔ ∀ i, 0 < τ i := by rfl

lemma isOpen_posOrthant (m : ℕ) : IsOpen (posOrthant m) := by
  have heq : posOrthant m = ⋂ i : Fin m, (fun τ : Fin m → ℝ ↦ τ i) ⁻¹' Ioi 0 := by
    ext; simp [posOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Reachable set $\mathcal{J}_m(\psi) = \{J(\tau_m)\cdots J(\tau_1)\psi \mid \tau_i \ge 0\}$
(`main.tex:270`). -/
def reachableSet [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (ψ : PhaseSpace N) :
    Set (PhaseSpace N) :=
  jumpEval V ψ m '' {τ : Fin m → ℝ | ∀ i, 0 ≤ τ i}

lemma mem_reachableSet_iff [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (ψ φ : PhaseSpace N) :
    φ ∈ reachableSet V m ψ ↔ ∃ τ : Fin m → ℝ, (∀ i, 0 ≤ τ i) ∧ jumpEval V ψ m τ = φ := by
  rfl

lemma posOrthant_image_subset_reachableSet [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (m : ℕ)
    (ψ : PhaseSpace N) :
    jumpEval V ψ m '' posOrthant m ⊆ reachableSet V m ψ := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨τ, fun i ↦ (hτ i).le, rfl⟩

lemma reachableSet_subset_energySurface [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (hV : V.IsHermitian) (m : ℕ) {h : ℝ} {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V h) :
    reachableSet V m ψ ⊆ energySurface V h := by
  rintro _ ⟨τ, _, rfl⟩
  rw [mem_energySurface_iff, hamiltonian_jumpEval V hV]
  exact hψ

end HamiltonianAndDynamics

section MixingSubspacesAndMatrixClasses

variable {N : ℕ}

/-- Coordinate mixing subspace $l_V = \mathrm{span}\{V^k e_1 \mid k \ge 0\} \subseteq \mathbb{R}^N$
(`main.tex:194-196`). -/
def mixingCoordSubspace [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) : Submodule ℝ (CoordSpace N) :=
  Submodule.span ℝ (Set.range fun k : ℕ ↦ Matrix.toEuclideanLin (V ^ k) (eVec 0))

lemma mixingCoordSubspace_def [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    mixingCoordSubspace V =
      Submodule.span ℝ (Set.range fun k : ℕ ↦ Matrix.toEuclideanLin (V ^ k) (eVec 0)) := by rfl

/-- Phase-space mixing subspace $L_-(V) = \{(q, p)^T \in L \mid q, p \in l_V\}$
(`main.tex:188-193`). -/
def mixingSubspace [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) : Submodule ℝ (PhaseSpace N) where
  carrier := {ψ | qPart ψ ∈ mixingCoordSubspace V ∧ pPart ψ ∈ mixingCoordSubspace V}
  add_mem' {u w} hu hw := by
    simp only [mem_ofPred_eq, qPart_add, pPart_add] at hu hw ⊢
    exact ⟨Submodule.add_mem _ hu.1 hw.1, Submodule.add_mem _ hu.2 hw.2⟩
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    simp only [mem_ofPred_eq, qPart_smul, pPart_smul] at hu ⊢
    exact ⟨Submodule.smul_mem _ c hu.1, Submodule.smul_mem _ c hu.2⟩

@[simp] lemma mem_mixingSubspace_iff [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    ψ ∈ mixingSubspace V ↔ qPart ψ ∈ mixingCoordSubspace V ∧ pPart ψ ∈ mixingCoordSubspace V := by
  rfl

/-- Orthogonal complement $L_0(V) = L_-(V)^\perp$ in $(L, (\cdot,\cdot)_2)$ (`main.tex:1592`). -/
def invariantNullSubspace [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) : Submodule ℝ (PhaseSpace N) :=
  (mixingSubspace V)ᗮ

lemma invariantNullSubspace_def [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) :
    invariantNullSubspace V = (mixingSubspace V)ᗮ := by rfl

/-- Set $\mathbf{V}$ of real symmetric positive-definite matrices (`main.tex:198`). -/
def posDefSet (N : ℕ) : Set (SymMatrix N) :=
  {V | (V : Matrix (Fin N) (Fin N) ℝ).PosDef}

lemma mem_posDefSet_iff {N : ℕ} (V : SymMatrix N) :
    V ∈ posDefSet N ↔ (V : Matrix (Fin N) (Fin N) ℝ).PosDef := by rfl

/-- Set $\mathbf{V}^+ \subseteq \mathbf{V}$ of positive-definite matrices with $L_-(V) = L$
(`main.tex:199-204`). -/
def Vplus (N : ℕ) [NeZero N] : Set (SymMatrix N) :=
  {V ∈ posDefSet N | mixingSubspace (V : Matrix (Fin N) (Fin N) ℝ) = ⊤}

lemma mem_Vplus_iff {N : ℕ} [NeZero N] (V : SymMatrix N) :
    V ∈ Vplus N ↔ V ∈ posDefSet N ∧ mixingSubspace (V : Matrix (Fin N) (Fin N) ℝ) = ⊤ := by rfl

/-- Literal matrix class $\mathbf{V}_{ind}$ (`main.tex:205-207`): positive-definite matrices whose
eigenvalues $\omega_1^2, \dots, \omega_N^2$ are $\mathbb{Q}$-linearly independent. -/
def Vind (N : ℕ) : Set (SymMatrix N) :=
  {V | (V : Matrix (Fin N) (Fin N) ℝ).PosDef ∧
    LinearIndependent ℚ (V.2.isHermitian.eigenvalues)}

lemma mem_Vind_iff {N : ℕ} (V : SymMatrix N) :
    V ∈ Vind N ↔ (V : Matrix (Fin N) (Fin N) ℝ).PosDef ∧
      LinearIndependent ℚ (V.2.isHermitian.eigenvalues) := by rfl

/-- Repaired matrix class $\mathbf{V}_{ind}'$: positive-definite matrices whose oscillator
frequencies $\omega_k = \sqrt{\lambda_k}$ are $\mathbb{Q}$-linearly independent. -/
def VindSharp (N : ℕ) : Set (SymMatrix N) :=
  {V | (V : Matrix (Fin N) (Fin N) ℝ).PosDef ∧
    LinearIndependent ℚ (fun k : Fin N ↦ Real.sqrt (V.2.isHermitian.eigenvalues k))}

lemma mem_VindSharp_iff {N : ℕ} (V : SymMatrix N) :
    V ∈ VindSharp N ↔ (V : Matrix (Fin N) (Fin N) ℝ).PosDef ∧
      LinearIndependent ℚ (fun k : Fin N ↦ Real.sqrt (V.2.isHermitian.eigenvalues k)) := by
  rfl

end MixingSubspacesAndMatrixClasses

section EnergySphereAndLiouville

variable {N : ℕ}

/-- Linear transformation $T_{V,h}(q, p) = \frac{1}{\sqrt{2h}}(V^{1/2} q, p)$ mapping
$\mathcal{M}_h$ onto the unit Euclidean sphere $S^{2N-1}(1)$. -/
def energyToSphereCLM (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : PhaseSpace N →L[ℝ] PhaseSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ (Real.sqrt (2 * h))⁻¹ •
        mkPhase (Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ)) (pPart ψ)
      map_add' := fun u w ↦ by
        simp only [qPart_add, pPart_add, map_add, mkPhase_add, smul_add]
      map_smul' := fun c ψ ↦ by
        simp only [qPart_smul, pPart_smul, map_smul, mkPhase_smul, RingHom.id_apply]
        rw [smul_comm] }

lemma energyToSphereCLM_apply (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) (ψ : PhaseSpace N) :
    energyToSphereCLM V h ψ =
      (Real.sqrt (2 * h))⁻¹ •
        mkPhase (Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ)) (pPart ψ) := by rfl

lemma norm_sq_energyToSphereCLM {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) (ψ : PhaseSpace N) :
    ‖energyToSphereCLM V h ψ‖ ^ 2 = hamiltonian V ψ / h := by
  rw [energyToSphereCLM_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, inner_mkPhase]
  have hsq : ⟪Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ),
      Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ)⟫_ℝ =
      ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ := by
    have hV' := hV.posSemidef
    have hs : (CFC.sqrt V)ᴴ = CFC.sqrt V :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg V)).isHermitian.eq
    calc ⟪Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ),
          Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ)⟫_ℝ
        = ⟪qPart ψ, (Matrix.toEuclideanLin (CFC.sqrt V)).adjoint
            (Matrix.toEuclideanLin (CFC.sqrt V) (qPart ψ))⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪qPart ψ, Matrix.toEuclideanLin ((CFC.sqrt V) * CFC.sqrt V) (qPart ψ)⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hs]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = ⟪qPart ψ, Matrix.toEuclideanLin V (qPart ψ)⟫_ℝ := by
          rw [CFC.sqrt_mul_sqrt_self V hV'.nonneg]
  rw [hsq, hamiltonian_def, real_inner_self_eq_norm_sq, add_comm]
  field_simp [hh.ne']

lemma mem_energySurface_iff_energyToSphereCLM_mem_sphere {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) (ψ : PhaseSpace N) :
    ψ ∈ energySurface V h ↔ energyToSphereCLM V h ψ ∈ Metric.sphere (0 : PhaseSpace N) 1 := by
  rw [mem_energySurface_iff, mem_sphere_zero_iff_norm, div_eq_one_iff_eq hh.ne' |>.symm]
  rw [← norm_sq_energyToSphereCLM hV hh]
  exact ⟨fun h1 ↦ by nlinarith [norm_nonneg (energyToSphereCLM V h ψ)],
    fun h1 ↦ by rw [h1]; norm_num⟩

/-- Continuous linear equivalence $T_{V,h} : L \simeq_L L$ sending $\mathcal{M}_h$ onto
$S^{2N-1}(1)$. -/
def energyToSphereCLE {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    PhaseSpace N ≃L[ℝ] PhaseSpace N :=
  let hc : Real.sqrt (2 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let invMap : PhaseSpace N →L[ℝ] PhaseSpace N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ Real.sqrt (2 * h) •
          mkPhase (Matrix.toEuclideanLin (CFC.sqrt V)⁻¹ (qPart u)) (pPart u)
        map_add' := fun u w ↦ by
          simp only [qPart_add, pPart_add, map_add, mkPhase_add, smul_add]
        map_smul' := fun c u ↦ by
          simp only [qPart_smul, pPart_smul, map_smul, mkPhase_smul, RingHom.id_apply]
          rw [smul_comm] }
  have hunit : IsUnit (CFC.sqrt V).det := by
    have hdet : (CFC.sqrt V).det ^ 2 = V.det := by
      have hm := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg)
      rw [Matrix.det_mul, ← sq] at hm
      exact hm
    have hVdet : V.det ≠ 0 := hV.det_pos.ne'
    exact isUnit_iff_ne_zero.mpr (fun h0 ↦ hVdet (by rw [← hdet, h0]; norm_num))
  LinearEquiv.toContinuousLinearEquiv
    { toFun := energyToSphereCLM V h
      invFun := invMap
      map_add' := map_add (energyToSphereCLM V h)
      map_smul' := map_smul (energyToSphereCLM V h)
      left_inv := fun u ↦ by
        have hinv : ∀ w, invMap w = Real.sqrt (2 * h) •
            mkPhase (Matrix.toEuclideanLin (CFC.sqrt V)⁻¹ (qPart w)) (pPart w) := fun _ ↦ rfl
        have hmul : (CFC.sqrt V)⁻¹ * CFC.sqrt V = 1 := Matrix.nonsing_inv_mul _ hunit
        have hq : Matrix.toEuclideanLin (CFC.sqrt V)⁻¹
            (Matrix.toEuclideanLin (CFC.sqrt V) (qPart u)) = qPart u := by
          change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹).comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V))) (qPart u) = qPart u
          have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹ *
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) = 1 := by
            rw [← map_mul, hmul, map_one]
          exact congrArg (· (qPart u)) hcomp
        rw [hinv, energyToSphereCLM_apply, qPart_smul, pPart_smul, qPart_mkPhase, pPart_mkPhase,
          map_smul, hq, ← mkPhase_smul]
        simp_rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        exact mkPhase_qPart_pPart u
      right_inv := fun ψ ↦ by
        rw [energyToSphereCLM_apply]
        have hinv : invMap ψ = Real.sqrt (2 * h) •
            mkPhase (Matrix.toEuclideanLin (CFC.sqrt V)⁻¹ (qPart ψ)) (pPart ψ) := rfl
        have hmul : CFC.sqrt V * (CFC.sqrt V)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
        have hq : Matrix.toEuclideanLin (CFC.sqrt V)
            (Matrix.toEuclideanLin (CFC.sqrt V)⁻¹ (qPart ψ)) = qPart ψ := by
          change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)).comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹)) (qPart ψ) = qPart ψ
          have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V) *
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt V)⁻¹ = 1 := by
            rw [← map_mul, hmul, map_one]
          exact congrArg (· (qPart ψ)) hcomp
        rw [hinv, qPart_smul, pPart_smul, qPart_mkPhase, pPart_mkPhase, map_smul, hq,
          ← mkPhase_smul]
        simp_rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        exact mkPhase_qPart_pPart ψ }

@[simp] lemma energyToSphereCLE_apply {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) (ψ : PhaseSpace N) :
    energyToSphereCLE hV hh ψ = energyToSphereCLM V h ψ := by rfl

lemma energyToSphereCLE_symm_apply {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) (u : PhaseSpace N) :
    (energyToSphereCLE hV hh).symm u = Real.sqrt (2 * h) •
      mkPhase (Matrix.toEuclideanLin (CFC.sqrt V)⁻¹ (qPart u)) (pPart u) := by rfl

private lemma symm_energyToSphereCLE_mem_energySurface {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) (u : Metric.sphere (0 : PhaseSpace N) 1) :
    (energyToSphereCLE hV hh).symm u.1 ∈ energySurface V h := by
  rw [mem_energySurface_iff_energyToSphereCLM_mem_sphere hV hh, ← energyToSphereCLE_apply hV hh]
  simp

private lemma energyToSphereCLE_mem_sphere {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) (ψ : energySurface V h) :
    energyToSphereCLE hV hh ψ.1 ∈ Metric.sphere (0 : PhaseSpace N) 1 := by
  rw [energyToSphereCLE_apply]
  exact (mem_energySurface_iff_energyToSphereCLM_mem_sphere hV hh ψ.1).mp ψ.2

/-- Homeomorphism $S^{2N-1}(1) \simeq_t \mathcal{M}_h$ induced by $(T_{V,h})^{-1}$. -/
def sphereEquivEnergy {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    Metric.sphere (0 : PhaseSpace N) 1 ≃ₜ energySurface V h where
  toFun u := ⟨(energyToSphereCLE hV hh).symm u.1,
    symm_energyToSphereCLE_mem_energySurface hV hh u⟩
  invFun ψ := ⟨energyToSphereCLE hV hh ψ.1, energyToSphereCLE_mem_sphere hV hh ψ⟩
  left_inv u := Subtype.ext ((energyToSphereCLE hV hh).apply_symm_apply u.1)
  right_inv ψ := Subtype.ext ((energyToSphereCLE hV hh).symm_apply_apply ψ.1)
  continuous_toFun :=
    ((energyToSphereCLE hV hh).symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((energyToSphereCLE hV hh).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] lemma coe_sphereEquivEnergy_apply {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (hh : 0 < h) (u : Metric.sphere (0 : PhaseSpace N) 1) :
    ((sphereEquivEnergy hV hh u : energySurface V h) : PhaseSpace N) =
      (energyToSphereCLE hV hh).symm u.1 := by rfl

@[simp] lemma coe_sphereEquivEnergy_symm_apply {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) (ψ : energySurface V h) :
    (((sphereEquivEnergy hV hh).symm ψ : Metric.sphere (0 : PhaseSpace N) 1) : PhaseSpace N) =
      energyToSphereCLE hV hh ψ.1 := by rfl

lemma isCompact_energySurface {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ} (hh : 0 < h) :
    IsCompact (energySurface V h) := by
  rw [show energySurface V h =
      (fun u : Metric.sphere (0 : PhaseSpace N) 1 ↦
        (sphereEquivEnergy hV hh u : PhaseSpace N)) '' Set.univ by
    ext ψ; constructor
    · intro hψ; exact ⟨(sphereEquivEnergy hV hh).symm ⟨ψ, hψ⟩, trivial, by simp⟩
    · rintro ⟨u, -, rfl⟩; exact (sphereEquivEnergy hV hh u).2]
  exact isCompact_univ.image (continuous_subtype_val.comp (sphereEquivEnergy hV hh).continuous)

/-- The gradient $\nabla H(\psi) = (V q, p)^T$ of the quadratic Hamiltonian $H$ (`main.tex:303`). -/
def gradHamiltonian (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) : PhaseSpace N :=
  mkPhase (Matrix.toEuclideanLin V (qPart ψ)) (pPart ψ)

lemma gradHamiltonian_def (V : Matrix (Fin N) (Fin N) ℝ) (ψ : PhaseSpace N) :
    gradHamiltonian V ψ = mkPhase (Matrix.toEuclideanLin V (qPart ψ)) (pPart ψ) := by rfl

lemma gradHamiltonian_ne_zero {V : Matrix (Fin N) (Fin N) ℝ} {h : ℝ} (hh : 0 < h)
    {ψ : PhaseSpace N} (hψ : ψ ∈ energySurface V h) : gradHamiltonian V ψ ≠ 0 := by
  intro h0
  have hq : Matrix.toEuclideanLin V (qPart ψ) = 0 := by
    have := congrArg qPart h0; simpa [gradHamiltonian_def] using this
  have hp : pPart ψ = 0 := by
    have := congrArg pPart h0; simpa [gradHamiltonian_def] using this
  rw [mem_energySurface_iff, hamiltonian_def, hq, hp, inner_zero_right, inner_zero_right] at hψ
  linarith

@[fun_prop] lemma continuous_gradHamiltonian (V : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (gradHamiltonian V) := by
  have heq : gradHamiltonian V = fun ψ ↦ mkPhase (Matrix.toEuclideanLin V (qPart ψ)) (pPart ψ) := by
    funext ψ; exact gradHamiltonian_def V ψ
  rw [heq]
  exact continuous_mkPhase.comp
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) V).continuous.comp continuous_qPart).prodMk continuous_pPart)

/-- Unnormalized Liouville measure $d\sigma / \|\nabla H\|$ on $\mathcal{M}_h$
(`main.tex:302-304`). -/
def liouvilleUnnormalized (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    Measure (energySurface V h) :=
  ((μHE[2 * N - 1] : Measure (PhaseSpace N)).comap Subtype.val).withDensity
    (fun ψ ↦ ENNReal.ofReal ‖gradHamiltonian V ψ.1‖⁻¹)

/-- Normalized Liouville probability measure $\pi$ on $\mathcal{M}_h$. -/
def liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) : Measure (energySurface V h) :=
  (liouvilleUnnormalized V h Set.univ)⁻¹ • liouvilleUnnormalized V h

lemma liouvilleUnnormalized_def (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    liouvilleUnnormalized V h =
      ((μHE[2 * N - 1] : Measure (PhaseSpace N)).comap Subtype.val).withDensity
        (fun ψ ↦ ENNReal.ofReal ‖gradHamiltonian V ψ.1‖⁻¹) := by rfl

lemma liouvilleMeasure_def (V : Matrix (Fin N) (Fin N) ℝ) (h : ℝ) :
    liouvilleMeasure V h =
      (liouvilleUnnormalized V h Set.univ)⁻¹ • liouvilleUnnormalized V h := by rfl

end EnergySphereAndLiouville

section InterFlipDensityAndKernel

variable {N : ℕ}

/-- Assumption `A0)` (`main.tex:284-291`): $\rho$ is a probability density w.r.t. Lebesgue
measure on $\mathbb{R}_+ = (0, \infty)$ that is everywhere strictly positive on $\mathbb{R}_+$ and
has finite first moment $\mathbb{E}[\tau_1] = \int_0^\infty s\,\rho(s)\,ds < \infty$. -/
structure IsInterFlipDensity (ρ : ℝ → ℝ) : Prop where
  measurable : Measurable ρ
  pos_on_Ioi : ∀ s : ℝ, 0 < s → 0 < ρ s
  zero_on_Iic : ∀ s : ℝ, s ≤ 0 → ρ s = 0
  lintegral_eq_one : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ s) = 1
  finite_first_moment : IntegrableOn (fun s : ℝ ↦ s * ρ s) (Set.Ioi (0 : ℝ)) volume

/-- The probability law $P_\tau = \rho(s)\,ds$ on $\mathbb{R}$ supported on $(0, \infty)$. -/
def tauLaw (ρ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (ρ s))

lemma tauLaw_def (ρ : ℝ → ℝ) :
    tauLaw ρ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (ρ s)) := by
  rfl

lemma sFinite_tauLaw (ρ : ℝ → ℝ) : SFinite (tauLaw ρ) := by
  rw [tauLaw_def]
  infer_instance

lemma isProbabilityMeasure_tauLaw {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    IsProbabilityMeasure (tauLaw ρ) where
  measure_univ := by
    rw [tauLaw_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hρ.lintegral_eq_one

lemma tauLaw_compl_Ioi_eq_zero (ρ : ℝ → ℝ) : tauLaw ρ (Set.Ioi (0 : ℝ))ᶜ = 0 := by
  rw [tauLaw_def, withDensity_apply _ measurableSet_Ioi.compl, Measure.restrict_restrict
    measurableSet_Ioi.compl, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

lemma integrable_id_tauLaw {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    Integrable (fun s : ℝ ↦ s) (tauLaw ρ) := by
  rw [tauLaw_def, integrable_withDensity_iff (hρ.measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hρ.finite_first_moment.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (hρ.pos_on_Ioi s hs).le]

lemma pos_integral_id_tauLaw {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    0 < ∫ s : ℝ, s ∂(tauLaw ρ) := by
  have hint' : Integrable (fun s ↦ (ENNReal.ofReal (ρ s)).toReal • s)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine hρ.finite_first_moment.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (hρ.pos_on_Ioi s hs).le, smul_eq_mul, mul_comm]
  rw [tauLaw_def, integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun s ↦ ?_) hint').mpr ?_
  · by_cases hs : 0 < s
    · rw [ENNReal.toReal_ofReal (hρ.pos_on_Ioi s hs).le, smul_eq_mul]
      exact mul_nonneg (hρ.pos_on_Ioi s hs).le hs.le
    · simp [hρ.zero_on_Iic s (not_lt.mp hs)]
  · have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
        (fun s ↦ ENNReal.toReal (ENNReal.ofReal (ρ s)) • s) := by
      intro s hs
      rw [Function.mem_support, ENNReal.toReal_ofReal (hρ.pos_on_Ioi s hs).le, smul_eq_mul]
      exact (mul_pos (hρ.pos_on_Ioi s hs) hs).ne'
    have hpos : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ)) := by simp
    exact hpos.trans_le (measure_mono (Set.subset_inter hsub subset_rfl))

private def jumpOnEnergy [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ψ : energySurface V h) (t : ℝ) : energySurface V h :=
  ⟨jumpMap V t ψ.1, by
    rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian]
    exact ψ.2⟩

private lemma continuous_jumpOnEnergy [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (h : ℝ) : Continuous (fun p : energySurface V h × ℝ ↦ jumpOnEnergy hV h p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_jumpMap V).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))
    _

/-- Embedded Markov chain transition kernel $P(\psi, B) = P_\tau(\{t \mid J(t)\psi \in B\})$
on $\mathcal{M}_h$ (`main.tex:1066-1074, 1147, 1166`). -/
def embeddedKernel [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ρ : ℝ → ℝ) : ProbabilityTheory.Kernel (energySurface V h) (energySurface V h) where
  toFun ψ := (tauLaw ρ).map (jumpOnEnergy hV h ψ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    let f : energySurface V h × ℝ → energySurface V h := fun p ↦ jumpOnEnergy hV h p.1 p.2
    have hpre : MeasurableSet (f ⁻¹' B) := hB.preimage (continuous_jumpOnEnergy hV h).measurable
    have hm (ψ : energySurface V h) :
        Measurable (jumpOnEnergy hV h ψ) :=
      ((continuous_jumpOnEnergy hV h).comp (continuous_const.prodMk continuous_id)).measurable
    have hfun : (fun ψ : energySurface V h ↦
        ((tauLaw ρ).map (jumpOnEnergy hV h ψ)) B) =
        fun ψ ↦ (tauLaw ρ) (Prod.mk ψ ⁻¹' (f ⁻¹' B)) := by
      ext1 ψ
      rw [Measure.map_apply (hm ψ) hB]
      rfl
    have := sFinite_tauLaw ρ
    rw [hfun]
    exact measurable_measure_prodMk_left hpre

lemma embeddedKernel_apply [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ρ : ℝ → ℝ) (ψ : energySurface V h) :
    embeddedKernel hV h ρ ψ = (tauLaw ρ).map fun t ↦ ⟨jumpMap V t ψ.1, by
      rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian]
      exact ψ.2⟩ := by rfl

lemma embeddedKernel_apply_eval [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ρ : ℝ → ℝ) (ψ : energySurface V h) {B : Set (energySurface V h)} (hB : MeasurableSet B) :
    embeddedKernel hV h ρ ψ B =
      (tauLaw ρ) {t : ℝ | (⟨jumpMap V t ψ.1, by
        rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian]
        exact ψ.2⟩ : energySurface V h) ∈ B} := by
  rw [embeddedKernel_apply, Measure.map_apply _ hB]
  · rfl
  · exact ((continuous_jumpOnEnergy hV h).comp (continuous_const.prodMk continuous_id)).measurable

lemma isMarkovKernel_embeddedKernel [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (h : ℝ) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ProbabilityTheory.IsMarkovKernel (embeddedKernel hV h ρ) where
  isProbabilityMeasure ψ := by
    have := isProbabilityMeasure_tauLaw hρ
    rw [embeddedKernel_apply]
    infer_instance

end InterFlipDensityAndKernel

end

end Papers.arxiv_1503_04531
