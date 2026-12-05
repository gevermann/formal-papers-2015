module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xifeng Su, Rafael de la Llave, "A
   continuous family of equilibria in ferromagnetic media are ground states", arXiv:1506.03582
   (v1), https://arxiv.org/abs/1506.03582. Original paper copyright (c) 2015 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Lattice Interaction Potentials, Equilibria, Ground States, and Foliations

This module formalizes the general statistical-mechanics setup of Xifeng Su and Rafael de la Llave
(`arXiv:1506.03582v1`, Section 2.1) under standard Lean axioms.

Given a countable discrete metric space `Λ` of sites and real-valued configurations `u : Λ → ℝ`,
an interaction potential assigns to each finite subset `B : Finset Λ` a local energy function
`H B : (B → ℝ) → ℝ`. From `H` we define site partial derivatives, the Euler–Lagrange equilibrium
operator `eulerLagrangeOp`, relative finite-volume energy differences `energyDiff`, ground states
(class-A minimizers), foliations and strict foliations of equilibria, the ferromagnetic and
ferromagnetic-transitivity conditions, single-site and finite-subset coercivity, and tail-decay
summability.

## Main declarations

* `Papers.arxiv_1506_03582.InteractionPotential`: family `(B : Finset Λ) → (B → ℝ) → ℝ` of
  finite-cluster interaction energies.
* `Papers.arxiv_1506_03582.kroneckerDelta`: unit perturbation at a single site `i : Λ`.
* `Papers.arxiv_1506_03582.sitePartialDeriv` / `siteSecondPartialDeriv`: first and second site
  partial derivatives of a cluster interaction `H B`.
* `Papers.arxiv_1506_03582.eulerLagrangeOp` / `IsEquilibrium`: formal variational derivative
  `E_i(u)` and equilibrium equation `E_i(u) = 0`.
* `Papers.arxiv_1506_03582.energyDiff` / `IsGroundState`: cancelled energy difference
  `Γ(φ; u, B̃)` and ground-state (class-A minimizer) predicate.
* `Papers.arxiv_1506_03582.IsFoliation` / `IsStrictFoliation`: continuous increasing families of
  equilibria sweeping `Λ × ℝ`.
* `Papers.arxiv_1506_03582.IsFerromagnetic` / `IsFerromagneticTransitive`: `C²` off-diagonal
  concavity `∂_p ∂_q H_B ≤ 0` and strict-coupling chain transitivity.
* `Papers.arxiv_1506_03582.IsCoerciveInteraction` / `IsFiniteSetCoerciveInteraction`: single-site
  and finite-subset coercivity of the relative energy.
* `Papers.arxiv_1506_03582.HasFiniteMetricBalls` / `IsCompactSupportSummable` /
  `IsSummableInteraction`: metric local finiteness and uniform tail decay of cluster derivatives.

## Source correspondence

* `paper5.tex`, lines 219–418 (Definitions 2–5, Eqs. (2)–(7), `(A1)`–`(A4)`, `(A2)'`).
* `paper5.tex`, lines 545–600 (Eq. (12) and Eq. (13)).

## Formalization notes

See `README.md` (`## Formalization Notes`) for documented statement notes on downstream
propositions (Proposition 7, Proposition 8, Proposition 11, and Proposition 12). None in the
definitions of this module; summability hypotheses explicitly guard infinite series against
totalized zero values.
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set MeasureTheory

section BasicPotentials

variable {Λ : Type*}

/-- An interaction potential on a site space `Λ` assigns to each finite cluster `B : Finset Λ`
a real-valued local energy on configurations `B → ℝ`. -/
abbrev InteractionPotential (Λ : Type*) : Type _ :=
  (B : Finset Λ) → (B → ℝ) → ℝ

/-- The Kronecker delta configuration `δ_i : Λ → ℝ`, equal to `1` at site `i` and `0` elsewhere. -/
noncomputable def kroneckerDelta (i : Λ) : Λ → ℝ :=
  Set.indicator ({i} : Set Λ) 1

theorem kroneckerDelta_def (i : Λ) :
    kroneckerDelta i = Set.indicator ({i} : Set Λ) 1 := by
  rfl

theorem kroneckerDelta_apply (i j : Λ) :
    kroneckerDelta i j = ({i} : Set Λ).indicator (1 : Λ → ℝ) j := by
  rfl

@[simp]
theorem kroneckerDelta_self (i : Λ) : kroneckerDelta i i = 1 := by
  simp [kroneckerDelta]

theorem kroneckerDelta_of_ne {i j : Λ} (h : j ≠ i) : kroneckerDelta i j = 0 := by
  simp [kroneckerDelta, h]

theorem support_kroneckerDelta (i : Λ) :
    Function.support (kroneckerDelta i) = {i} := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.mem_support, kroneckerDelta_of_ne h, h]

theorem finite_support_kroneckerDelta (i : Λ) :
    (Function.support (kroneckerDelta i)).Finite := by
  rw [support_kroneckerDelta]
  exact Set.finite_singleton i

/-- Restriction of a site perturbation `u + t • kroneckerDelta p` to `B : Finset Λ`. -/
@[simp]
theorem restrict_add_smul_kroneckerDelta_of_notMem {B : Finset Λ} {p : Λ} (hp : p ∉ B)
    (u : Λ → ℝ) (t : ℝ) :
    B.restrict (u + t • kroneckerDelta p) = B.restrict u := by
  ext ⟨q, hq⟩
  have hne : q ≠ p := fun h ↦ hp (h ▸ hq)
  simp [Finset.restrict, kroneckerDelta_of_ne hne]

/-- First partial derivative `∂_{u_p} H_B(u)` of cluster interaction `H B` at configuration `u`. -/
noncomputable def sitePartialDeriv (H : InteractionPotential Λ) (B : Finset Λ) (p : Λ)
    (u : Λ → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ H B (B.restrict (u + t • kroneckerDelta p))) 0

theorem sitePartialDeriv_def (H : InteractionPotential Λ) (B : Finset Λ) (p : Λ) (u : Λ → ℝ) :
    sitePartialDeriv H B p u =
      deriv (fun t : ℝ ↦ H B (B.restrict (u + t • kroneckerDelta p))) 0 := by
  rfl

/-- Second partial derivative `∂_{u_p} ∂_{u_q} H_B(u)` of cluster interaction `H B`, defined as
the directional derivative with respect to site `q` of `sitePartialDeriv H B p`. -/
noncomputable def siteSecondPartialDeriv (H : InteractionPotential Λ) (B : Finset Λ) (p q : Λ)
    (u : Λ → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ sitePartialDeriv H B p (u + s • kroneckerDelta q)) 0

theorem siteSecondPartialDeriv_def (H : InteractionPotential Λ) (B : Finset Λ) (p q : Λ)
    (u : Λ → ℝ) :
    siteSecondPartialDeriv H B p q u =
      deriv (fun s : ℝ ↦ sitePartialDeriv H B p (u + s • kroneckerDelta q)) 0 := by
  rfl

@[simp]
theorem sitePartialDeriv_eq_zero_of_notMem (H : InteractionPotential Λ) {B : Finset Λ} {p : Λ}
    (hp : p ∉ B) (u : Λ → ℝ) :
    sitePartialDeriv H B p u = 0 := by
  rw [sitePartialDeriv_def]
  simp [restrict_add_smul_kroneckerDelta_of_notMem hp]

@[simp]
theorem siteSecondPartialDeriv_eq_zero_of_notMem_left (H : InteractionPotential Λ) {B : Finset Λ}
    {p : Λ} (hp : p ∉ B) (q : Λ) (u : Λ → ℝ) :
    siteSecondPartialDeriv H B p q u = 0 := by
  rw [siteSecondPartialDeriv_def]
  simp [hp]

@[simp]
theorem siteSecondPartialDeriv_eq_zero_of_notMem_right (H : InteractionPotential Λ) {B : Finset Λ}
    (p : Λ) {q : Λ} (hq : q ∉ B) (u : Λ → ℝ) :
    siteSecondPartialDeriv H B p q u = 0 := by
  rw [siteSecondPartialDeriv_def]
  have hconst : (fun s : ℝ ↦ sitePartialDeriv H B p (u + s • kroneckerDelta q)) =
      fun _ : ℝ ↦ sitePartialDeriv H B p u := by
    ext s
    rw [sitePartialDeriv_def, sitePartialDeriv_def]
    congr 1
    ext t
    congr 1
    ext ⟨r, hr⟩
    have hne : r ≠ q := fun h ↦ hq (h ▸ hr)
    simp [Finset.restrict, kroneckerDelta_of_ne hne]
  rw [hconst, deriv_const]

theorem sitePartialDeriv_eq_zero_of_cluster_zero {H : InteractionPotential Λ} {B : Finset Λ}
    (h0 : H B = 0) (p : Λ) (u : Λ → ℝ) :
    sitePartialDeriv H B p u = 0 := by
  simp [sitePartialDeriv_def, h0]

theorem siteSecondPartialDeriv_eq_zero_of_cluster_zero {H : InteractionPotential Λ}
    {B : Finset Λ} (h0 : H B = 0) (p q : Λ) (u : Λ → ℝ) :
    siteSecondPartialDeriv H B p q u = 0 := by
  simp [siteSecondPartialDeriv_def, sitePartialDeriv_eq_zero_of_cluster_zero h0]

theorem sitePartialDeriv_congr_restrict (H : InteractionPotential Λ) (B : Finset Λ) (p : Λ)
    {u v : Λ → ℝ} (huv : B.restrict u = B.restrict v) :
    sitePartialDeriv H B p u = sitePartialDeriv H B p v := by
  rw [sitePartialDeriv_def, sitePartialDeriv_def]
  congr 1
  ext t
  congr 1
  ext ⟨r, hr⟩
  have hr_eq : u r = v r := congrFun huv ⟨r, hr⟩
  simp [Finset.restrict, hr_eq]

theorem siteSecondPartialDeriv_congr_restrict (H : InteractionPotential Λ) (B : Finset Λ)
    (p q : Λ) {u v : Λ → ℝ} (huv : B.restrict u = B.restrict v) :
    siteSecondPartialDeriv H B p q u = siteSecondPartialDeriv H B p q v := by
  rw [siteSecondPartialDeriv_def, siteSecondPartialDeriv_def]
  congr 1
  ext s
  apply sitePartialDeriv_congr_restrict
  ext ⟨r, hr⟩
  have hr_eq : u r = v r := congrFun huv ⟨r, hr⟩
  simp [Finset.restrict, hr_eq]

/-- Continuous linear map embedding a scalar coordinate perturbation at site `p` into `B → ℝ`. -/
noncomputable def clusterCoordCLM (B : Finset Λ) (p : Λ) : ℝ →L[ℝ] (B → ℝ) :=
  ContinuousLinearMap.pi fun q : B ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (kroneckerDelta p q)

@[simp]
theorem clusterCoordCLM_apply (B : Finset Λ) (p : Λ) (t : ℝ) (q : B) :
    clusterCoordCLM B p t q = t * kroneckerDelta p q := by
  rfl

theorem restrict_add_smul_eq_clusterCoordCLM (B : Finset Λ) (p : Λ) (u : Λ → ℝ) (t : ℝ) :
    B.restrict (u + t • kroneckerDelta p) = B.restrict u + clusterCoordCLM B p t := by
  ext ⟨q, _⟩
  simp [Finset.restrict]

private theorem hasDerivAt_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {G' : E →L[ℝ] ℝ} (x₀ v : E) (t : ℝ) (hG : HasFDerivAt G G' (x₀ + t • v)) :
    HasDerivAt (fun s : ℝ ↦ G (x₀ + s • v)) (G' v) t := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have haff : HasFDerivAt (fun s : ℝ ↦ x₀ + L s) L t := by
    simpa using L.hasFDerivAt.const_add x₀
  have hG' : HasFDerivAt G G' (x₀ + L t) := by
    simpa [L] using hG
  have hcomp : HasDerivAt (fun s : ℝ ↦ G (x₀ + L s)) ((G'.comp L) 1) t :=
    (hG'.comp t haff).hasDerivAt
  simpa [L] using hcomp

/-- For a differentiable cluster interaction `H B`, `sitePartialDeriv` equals the Fréchet
derivative applied to the unit vector along site `p`. -/
theorem sitePartialDeriv_eq_fderiv {H : InteractionPotential Λ} {B : Finset Λ}
    (hDiff : Differentiable ℝ (H B)) (p : Λ) (u : Λ → ℝ) :
    sitePartialDeriv H B p u = fderiv ℝ (H B) (B.restrict u) (clusterCoordCLM B p 1) := by
  rw [sitePartialDeriv_def]
  have h0 : B.restrict u + (0 : ℝ) • clusterCoordCLM B p 1 = B.restrict u := by simp
  have hG : HasFDerivAt (H B) (fderiv ℝ (H B) (B.restrict u))
      (B.restrict u + (0 : ℝ) • clusterCoordCLM B p 1) := by
    rw [h0]
    exact (hDiff (B.restrict u)).hasFDerivAt
  have hcomp := hasDerivAt_comp_affine (B.restrict u) (clusterCoordCLM B p 1) 0 hG
  have heq : (fun t : ℝ ↦ H B (B.restrict (u + t • kroneckerDelta p))) =
      (fun t : ℝ ↦ H B (B.restrict u + t • clusterCoordCLM B p 1)) := by
    ext t
    rw [restrict_add_smul_eq_clusterCoordCLM]
    congr 2
    ext ⟨q, _⟩
    simp
  rw [heq]
  exact hcomp.deriv

/-- For a `C²` cluster interaction `H B`, `siteSecondPartialDeriv` equals the second Fréchet
derivative evaluated on the pair of unit coordinate vectors `(p, q)`. -/
theorem siteSecondPartialDeriv_eq_fderiv2 {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (p q : Λ) (u : Λ → ℝ) :
    siteSecondPartialDeriv H B p q u =
      fderiv ℝ (fderiv ℝ (H B)) (B.restrict u) (clusterCoordCLM B q 1)
        (clusterCoordCLM B p 1) := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (H B)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
  have hDiff1 : Differentiable ℝ (H B) := hC2.differentiable (by decide)
  have hDiff2 : Differentiable ℝ (fderiv ℝ (H B)) := hC1.differentiable one_ne_zero
  let evalP : ((B → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (clusterCoordCLM B p 1)
  have hF : HasFDerivAt (fun x : B → ℝ ↦ evalP (fderiv ℝ (H B) x))
      (evalP.comp (fderiv ℝ (fderiv ℝ (H B)) (B.restrict u)))
      (B.restrict u + (0 : ℝ) • clusterCoordCLM B q 1) := by
    have h0 : B.restrict u + (0 : ℝ) • clusterCoordCLM B q 1 = B.restrict u := by simp
    rw [h0]
    exact evalP.hasFDerivAt.comp (B.restrict u) (hDiff2 (B.restrict u)).hasFDerivAt
  have hcomp := hasDerivAt_comp_affine (B.restrict u) (clusterCoordCLM B q 1) 0 hF
  rw [siteSecondPartialDeriv_def]
  have heq : (fun s : ℝ ↦ sitePartialDeriv H B p (u + s • kroneckerDelta q)) =
      (fun s : ℝ ↦ evalP (fderiv ℝ (H B) (B.restrict u + s • clusterCoordCLM B q 1))) := by
    ext s
    rw [sitePartialDeriv_eq_fderiv hDiff1, restrict_add_smul_eq_clusterCoordCLM]
    have hsmul : clusterCoordCLM B q s = s • clusterCoordCLM B q 1 := by
      ext ⟨r, _⟩; simp
    simp [evalP, hsmul]
  rw [heq, hcomp.deriv]
  rfl

/-- Symmetry of mixed second partial derivatives `∂_p ∂_q H_B = ∂_q ∂_p H_B` for `C²`
interactions (Schwarz's theorem). -/
theorem siteSecondPartialDeriv_comm {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (p q : Λ) (u : Λ → ℝ) :
    siteSecondPartialDeriv H B p q u = siteSecondPartialDeriv H B q p u := by
  rw [siteSecondPartialDeriv_eq_fderiv2 hC2, siteSecondPartialDeriv_eq_fderiv2 hC2]
  have hsymm : IsSymmSndFDerivAt ℝ (H B) (B.restrict u) :=
    (hC2.contDiffAt).isSymmSndFDerivAt (by simp)
  exact hsymm.eq (clusterCoordCLM B q 1) (clusterCoordCLM B p 1)

/-- Expansion of `B.restrict v` in the coordinate basis of `B : Finset Λ`. -/
theorem restrict_eq_sum_clusterCoordCLM (B : Finset Λ) (v : Λ → ℝ) :
    B.restrict v = ∑ j ∈ B, clusterCoordCLM B j (v j) := by
  classical
  ext ⟨q, hq⟩
  simp only [Finset.restrict, Finset.sum_apply, clusterCoordCLM_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hbq
    simp [kroneckerDelta_of_ne hbq.symm]
  · intro hnot
    exact False.elim (hnot hq)

/-- Chain rule for `t ↦ H B (B.restrict (u + t • η))` on a finite cluster `B`. -/
theorem hasDerivAt_cluster_line {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (u η : Λ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ H B (B.restrict (u + s • η)))
      (∑ j ∈ B, η j * sitePartialDeriv H B j (u + t • η)) t := by
  have hDiff : Differentiable ℝ (H B) := hC2.differentiable (by decide)
  have hpt : B.restrict u + t • B.restrict η = B.restrict (u + t • η) := by
    ext ⟨q, _⟩; simp [Finset.restrict]
  have hG : HasFDerivAt (H B) (fderiv ℝ (H B) (B.restrict (u + t • η)))
      (B.restrict u + t • B.restrict η) := by
    rw [hpt]
    exact (hDiff (B.restrict (u + t • η))).hasFDerivAt
  have hcomp := hasDerivAt_comp_affine (B.restrict u) (B.restrict η) t hG
  have heq_fn : (fun s : ℝ ↦ H B (B.restrict (u + s • η))) =
      (fun s : ℝ ↦ H B (B.restrict u + s • B.restrict η)) := by
    ext s; rfl
  rw [heq_fn]
  convert hcomp using 1
  rw [restrict_eq_sum_clusterCoordCLM B η, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sitePartialDeriv_eq_fderiv hDiff]
  have hsmul : clusterCoordCLM B j (η j) = η j • clusterCoordCLM B j 1 := by
    ext ⟨q, _⟩; simp
  rw [hsmul, map_smul, smul_eq_mul]

/-- Chain rule for `t ↦ sitePartialDeriv H B i (u + t • η)` on a finite cluster `B`. -/
theorem hasDerivAt_sitePartialDeriv_line {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (i : Λ) (u η : Λ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sitePartialDeriv H B i (u + s • η))
      (∑ j ∈ B, η j * siteSecondPartialDeriv H B i j (u + t • η)) t := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (H B)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
  have hDiff1 : Differentiable ℝ (H B) := hC2.differentiable (by decide)
  have hDiff2 : Differentiable ℝ (fderiv ℝ (H B)) := hC1.differentiable one_ne_zero
  let evalI : ((B → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (clusterCoordCLM B i 1)
  have hpt : B.restrict u + t • B.restrict η = B.restrict (u + t • η) := by
    ext ⟨q, _⟩; simp [Finset.restrict]
  have hF : HasFDerivAt (fun x : B → ℝ ↦ evalI (fderiv ℝ (H B) x))
      (evalI.comp (fderiv ℝ (fderiv ℝ (H B)) (B.restrict (u + t • η))))
      (B.restrict u + t • B.restrict η) := by
    rw [hpt]
    exact evalI.hasFDerivAt.comp (B.restrict (u + t • η))
      (hDiff2 (B.restrict (u + t • η))).hasFDerivAt
  have hcomp := hasDerivAt_comp_affine (B.restrict u) (B.restrict η) t hF
  have heq_fn : (fun s : ℝ ↦ sitePartialDeriv H B i (u + s • η)) =
      (fun s : ℝ ↦ evalI (fderiv ℝ (H B) (B.restrict u + s • B.restrict η))) := by
    ext s
    rw [sitePartialDeriv_eq_fderiv hDiff1]
    have hs : B.restrict (u + s • η) = B.restrict u + s • B.restrict η := rfl
    simp [evalI, hs]
  rw [heq_fn]
  convert hcomp using 1
  change (∑ j ∈ B, η j * siteSecondPartialDeriv H B i j (u + t • η)) =
    fderiv ℝ (fderiv ℝ (H B)) (B.restrict (u + t • η)) (B.restrict η) (clusterCoordCLM B i 1)
  rw [restrict_eq_sum_clusterCoordCLM B η, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [siteSecondPartialDeriv_eq_fderiv2 hC2]
  have hsmul : clusterCoordCLM B j (η j) = η j • clusterCoordCLM B j 1 := by
    ext ⟨q, _⟩; simp
  rw [hsmul, map_smul, smul_apply, smul_eq_mul]

/-- Continuity of `t ↦ siteSecondPartialDeriv H B i j (u + t • η)` for a `C²` cluster potential. -/
theorem continuous_siteSecondPartialDeriv_line {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (i j : Λ) (u η : Λ → ℝ) :
    Continuous (fun t : ℝ ↦ siteSecondPartialDeriv H B i j (u + t • η)) := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (H B)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
  have hCont2 : Continuous (fderiv ℝ (fderiv ℝ (H B))) :=
    (((contDiff_succ_iff_fderiv (n := 0)).mp hC1).2.2).continuous
  have heq : (fun t : ℝ ↦ siteSecondPartialDeriv H B i j (u + t • η)) =
      fun t : ℝ ↦ fderiv ℝ (fderiv ℝ (H B)) (B.restrict u + t • B.restrict η)
        (clusterCoordCLM B j 1) (clusterCoordCLM B i 1) := by
    ext t
    rw [siteSecondPartialDeriv_eq_fderiv2 hC2]
    rfl
  rw [heq]
  fun_prop

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    (∫ t in a..b, ∑ j ∈ s, f j t) = ∑ j ∈ s, ∫ t in a..b, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hk_int : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k s)
    have hs_int : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      clear hk ih hf hk_int
      induction s using Finset.induction_on with
      | empty => simp
      | insert m t hm iht =>
        have hm_i := hs_int m (Finset.mem_insert_self m t)
        have ht_i := iht fun j hj ↦ hs_int j (Finset.mem_insert_of_mem hj)
        simpa [Finset.sum_insert hm] using hm_i.add ht_i
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add hk_int hsum_int, ih hs_int]

/-- Fundamental theorem of calculus for `sitePartialDeriv H B i` along a segment `u + t • η`. -/
theorem sitePartialDeriv_add_sub_eq_sum_integral {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (i : Λ) (u η : Λ → ℝ) :
    sitePartialDeriv H B i (u + η) - sitePartialDeriv H B i u =
      ∑ j ∈ B, η j * ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B i j (u + t • η) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ sitePartialDeriv H B i (u + s • η))
        (∑ j ∈ B, η j * siteSecondPartialDeriv H B i j (u + t • η)) t :=
    fun t _ ↦ hasDerivAt_sitePartialDeriv_line hC2 i u η t
  have hcont_term : ∀ j : Λ,
      Continuous fun t : ℝ ↦ η j * siteSecondPartialDeriv H B i j (u + t • η) :=
    fun j ↦ continuous_const.mul (continuous_siteSecondPartialDeriv_line hC2 i j u η)
  have hcont : Continuous fun t : ℝ ↦
      ∑ j ∈ B, η j * siteSecondPartialDeriv H B i j (u + t • η) := by
    have := hcont_term
    fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, (∑ j ∈ B, η j * siteSecondPartialDeriv H B i j (u + t • η)) =
      sitePartialDeriv H B i (u + (1 : ℝ) • η) - sitePartialDeriv H B i (u + (0 : ℝ) • η) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral_finset_sum B fun j _ ↦ (hcont_term j).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact intervalIntegral.integral_const_mul (η j) _

/-- Fundamental theorem of calculus for `H B` along a segment `u + t • η`. -/
theorem cluster_add_sub_eq_sum_integral {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (u η : Λ → ℝ) :
    H B (B.restrict (u + η)) - H B (B.restrict u) =
      ∑ j ∈ B, η j * ∫ t in (0 : ℝ)..1, sitePartialDeriv H B j (u + t • η) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ H B (B.restrict (u + s • η)))
        (∑ j ∈ B, η j * sitePartialDeriv H B j (u + t • η)) t :=
    fun t _ ↦ hasDerivAt_cluster_line hC2 u η t
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (H B)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
  have hDiff1 : Differentiable ℝ (H B) := hC2.differentiable (by decide)
  have hCont1 : Continuous (fderiv ℝ (H B)) := hC1.continuous
  have hcont_part : ∀ j : Λ, Continuous fun t : ℝ ↦ sitePartialDeriv H B j (u + t • η) := by
    intro j
    have heq : (fun t : ℝ ↦ sitePartialDeriv H B j (u + t • η)) =
        fun t : ℝ ↦ fderiv ℝ (H B) (B.restrict u + t • B.restrict η) (clusterCoordCLM B j 1) := by
      ext t
      rw [sitePartialDeriv_eq_fderiv hDiff1]
      rfl
    rw [heq]
    fun_prop
  have hcont_term : ∀ j : Λ, Continuous fun t : ℝ ↦ η j * sitePartialDeriv H B j (u + t • η) :=
    fun j ↦ continuous_const.mul (hcont_part j)
  have hcont : Continuous fun t : ℝ ↦ ∑ j ∈ B, η j * sitePartialDeriv H B j (u + t • η) := by
    have := hcont_term
    fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, (∑ j ∈ B, η j * sitePartialDeriv H B j (u + t • η)) =
      H B (B.restrict (u + (1 : ℝ) • η)) - H B (B.restrict (u + (0 : ℝ) • η)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral_finset_sum B fun j _ ↦ (hcont_term j).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact intervalIntegral.integral_const_mul (η j) _

/-! ### Equilibria, energy differences, ground states, and foliations -/

/-- Summability of the variational derivative series `∑_{B} ∂_{u_i} H_B(u)` at site `i`.
Note that `sitePartialDeriv H B i u = 0` whenever `i ∉ B`, so summing over all `B : Finset Λ`
is equivalent to summing over `{B : Finset Λ // i ∈ B}`. -/
def SummableEulerLagrange (H : InteractionPotential Λ) (i : Λ) (u : Λ → ℝ) : Prop :=
  Summable fun B : Finset Λ ↦ sitePartialDeriv H B i u

@[simp]
theorem summableEulerLagrange_iff {H : InteractionPotential Λ} {i : Λ} {u : Λ → ℝ} :
    SummableEulerLagrange H i u ↔ Summable fun B : Finset Λ ↦ sitePartialDeriv H B i u :=
  Iff.rfl

/-- The Euler–Lagrange variational derivative `E_i(u) = ∑_{B ∋ i} ∂_{u_i} H_B(u)` at site `i`. -/
noncomputable def eulerLagrangeOp (H : InteractionPotential Λ) (i : Λ) (u : Λ → ℝ) : ℝ :=
  ∑' B : Finset Λ, sitePartialDeriv H B i u

theorem eulerLagrangeOp_def (H : InteractionPotential Λ) (i : Λ) (u : Λ → ℝ) :
    eulerLagrangeOp H i u = ∑' B : Finset Λ, sitePartialDeriv H B i u := by
  rfl

@[simp]
theorem eulerLagrangeOp_eq_tsum_mem (H : InteractionPotential Λ) (i : Λ) (u : Λ → ℝ) :
    (∑' B : {B : Finset Λ // i ∈ B}, sitePartialDeriv H B.1 i u) = eulerLagrangeOp H i u := by
  let f : Finset Λ → ℝ := fun B ↦ sitePartialDeriv H B i u
  have hsub : Function.support f ⊆ {B : Finset Λ | i ∈ B} := by
    intro B hB
    by_contra hnot
    exact hB (sitePartialDeriv_eq_zero_of_notMem H hnot u)
  rw [eulerLagrangeOp_def]
  change (∑' B : ↑{B : Finset Λ | i ∈ B}, f B.1) = ∑' B : Finset Λ, f B
  exact tsum_subtype_eq_of_support_subset hsub

/-- A configuration `u : Λ → ℝ` is an equilibrium of `H` when for every site `i : Λ`, the
variational derivative series is summable and `E_i(u) = 0`. -/
def IsEquilibrium (H : InteractionPotential Λ) (u : Λ → ℝ) : Prop :=
  ∀ i : Λ, SummableEulerLagrange H i u ∧ eulerLagrangeOp H i u = 0

@[simp]
theorem isEquilibrium_iff {H : InteractionPotential Λ} {u : Λ → ℝ} :
    IsEquilibrium H u ↔ ∀ i : Λ, SummableEulerLagrange H i u ∧ eulerLagrangeOp H i u = 0 :=
  Iff.rfl

/-- Summability of the cancelled energy difference series over finite clusters intersecting `S`. -/
def SummableEnergyDiff (H : InteractionPotential Λ) (φ u : Λ → ℝ) (S : Set Λ) : Prop :=
  Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ S).Nonempty} ↦
    H B.1 (B.1.restrict u) - H B.1 (B.1.restrict (u + φ))

@[simp]
theorem summableEnergyDiff_iff {H : InteractionPotential Λ} {φ u : Λ → ℝ} {S : Set Λ} :
    SummableEnergyDiff H φ u S ↔
      Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ S).Nonempty} ↦
        H B.1 (B.1.restrict u) - H B.1 (B.1.restrict (u + φ)) :=
  Iff.rfl

/-- Cancelled relative energy functional
`Γ(φ; u, S) = ∑_{B ∩ S ≠ ∅} (H_B(u) - H_B(u + φ))`. -/
noncomputable def energyDiff (H : InteractionPotential Λ) (φ u : Λ → ℝ) (S : Set Λ) : ℝ :=
  ∑' B : {B : Finset Λ // ((B : Set Λ) ∩ S).Nonempty},
    (H B.1 (B.1.restrict u) - H B.1 (B.1.restrict (u + φ)))

theorem energyDiff_def (H : InteractionPotential Λ) (φ u : Λ → ℝ) (S : Set Λ) :
    energyDiff H φ u S =
      ∑' B : {B : Finset Λ // ((B : Set Λ) ∩ S).Nonempty},
        (H B.1 (B.1.restrict u) - H B.1 (B.1.restrict (u + φ))) := by
  rfl

@[simp]
theorem energyDiff_zero (H : InteractionPotential Λ) (u : Λ → ℝ) (S : Set Λ) :
    energyDiff H 0 u S = 0 := by
  simp [energyDiff_def]

theorem summableEnergyDiff_zero (H : InteractionPotential Λ) (u : Λ → ℝ) (S : Set Λ) :
    SummableEnergyDiff H 0 u S := by
  simp [SummableEnergyDiff]

/-- Clusters missing `Function.support φ` contribute zero to `H_B(u) - H_B(u + φ)`. -/
theorem cluster_energy_diff_eq_zero_of_disjoint_support (H : InteractionPotential Λ)
    {B : Finset Λ} {φ : Λ → ℝ} (u : Λ → ℝ)
    (hdisj : ¬ ((B : Set Λ) ∩ Function.support φ).Nonempty) :
    H B (B.restrict u) - H B (B.restrict (u + φ)) = 0 := by
  have hres : B.restrict (u + φ) = B.restrict u := by
    ext ⟨q, hq⟩
    have hq0 : φ q = 0 := by
      by_contra hne
      exact hdisj ⟨q, hq, hne⟩
    simp [Finset.restrict, hq0]
  rw [hres, sub_self]

/-- Summability of `Γ(φ; u, S)` for `Function.support φ ⊆ S` is equivalent to summability over
clusters intersecting `Function.support φ`. -/
theorem summableEnergyDiff_iff_support (H : InteractionPotential Λ) {φ u : Λ → ℝ} {S : Set Λ}
    (hsupp : Function.support φ ⊆ S) :
    SummableEnergyDiff H φ u S ↔ SummableEnergyDiff H φ u (Function.support φ) := by
  let f : Finset Λ → ℝ := fun B ↦ H B (B.restrict u) - H B (B.restrict (u + φ))
  let s₁ : Set (Finset Λ) := {B : Finset Λ | ((B : Set Λ) ∩ S).Nonempty}
  let s₂ : Set (Finset Λ) := {B : Finset Λ | ((B : Set Λ) ∩ Function.support φ).Nonempty}
  have hsub₂ : Function.support f ⊆ s₂ := by
    intro B hB
    by_contra hnot
    exact hB (cluster_energy_diff_eq_zero_of_disjoint_support H u hnot)
  have hsub₁ : Function.support f ⊆ s₁ :=
    hsub₂.trans fun B ⟨q, hqB, hqφ⟩ ↦ ⟨q, hqB, hsupp hqφ⟩
  have hind₁ : s₁.indicator f = f := by
    ext B
    by_cases hB : B ∈ s₁
    · simp [hB]
    · have h0 : f B = 0 := by
        by_contra hne
        exact hB (hsub₁ hne)
      simp [hB, h0]
  have hind₂ : s₂.indicator f = f := by
    ext B
    by_cases hB : B ∈ s₂
    · simp [hB]
    · have h0 : f B = 0 := by
        by_contra hne
        exact hB (hsub₂ hne)
      simp [hB, h0]
  rw [summableEnergyDiff_iff, summableEnergyDiff_iff]
  change Summable (f ∘ ((↑) : s₁ → Finset Λ)) ↔ Summable (f ∘ ((↑) : s₂ → Finset Λ))
  rw [summable_subtype_iff_indicator, summable_subtype_iff_indicator, hind₁, hind₂]

/-- When `Function.support φ ⊆ S`, `Γ(φ; u, S) = Γ(φ; u, Function.support φ)` because all
clusters outside `Function.support φ` contribute zero (`paper5.tex`, lines 329–336). -/
theorem energyDiff_eq_support (H : InteractionPotential Λ) {φ u : Λ → ℝ} {S : Set Λ}
    (hsupp : Function.support φ ⊆ S) :
    energyDiff H φ u S = energyDiff H φ u (Function.support φ) := by
  let f : Finset Λ → ℝ := fun B ↦ H B (B.restrict u) - H B (B.restrict (u + φ))
  have hsub_φ :
      Function.support f ⊆ {B : Finset Λ | ((B : Set Λ) ∩ Function.support φ).Nonempty} := by
    intro B hB
    by_contra hnot
    exact hB (cluster_energy_diff_eq_zero_of_disjoint_support H u hnot)
  have hsub_S : Function.support f ⊆ {B : Finset Λ | ((B : Set Λ) ∩ S).Nonempty} :=
    hsub_φ.trans fun B ⟨q, hqB, hqφ⟩ ↦ ⟨q, hqB, hsupp hqφ⟩
  rw [energyDiff_def, energyDiff_def]
  change (∑' B : ↑{B : Finset Λ | ((B : Set Λ) ∩ S).Nonempty}, f B.1) =
    ∑' B : ↑{B : Finset Λ | ((B : Set Λ) ∩ Function.support φ).Nonempty}, f B.1
  rw [tsum_subtype_eq_of_support_subset hsub_S, tsum_subtype_eq_of_support_subset hsub_φ]

/-- A configuration `u : Λ → ℝ` is a ground state (class-A minimizer) of `H` when for every
finitely supported perturbation `φ : Λ → ℝ`, the cancelled energy difference series is summable
and `Γ(φ; u, Function.support φ) ≤ 0`. -/
def IsGroundState (H : InteractionPotential Λ) (u : Λ → ℝ) : Prop :=
  ∀ φ : Λ → ℝ, (Function.support φ).Finite →
    SummableEnergyDiff H φ u (Function.support φ) ∧
      energyDiff H φ u (Function.support φ) ≤ 0

@[simp]
theorem isGroundState_iff {H : InteractionPotential Λ} {u : Λ → ℝ} :
    IsGroundState H u ↔
      ∀ φ : Λ → ℝ, (Function.support φ).Finite →
        SummableEnergyDiff H φ u (Function.support φ) ∧
          energyDiff H φ u (Function.support φ) ≤ 0 :=
  Iff.rfl

/-- A real-indexed family of configurations `u : ℝ → Λ → ℝ` is a foliation of equilibria for `H`
when `(A1)` each `u β` is an equilibrium, `(A2)` `β ↦ u β i` is monotone at every site,
`(A3)` `u β i → ±∞` as `β → ±∞`, and `(A4)` `{u β i | β ∈ ℝ} = ℝ` at every site. -/
structure IsFoliation (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop where
  /-- `(A1)` Every leaf `u β` satisfies the equilibrium equation `E_i(u β) = 0`. -/
  equilibrium : ∀ β : ℝ, IsEquilibrium H (u β)
  /-- `(A2)` Each site coordinate `β ↦ u β i` is nondecreasing. -/
  mono : ∀ i : Λ, Monotone fun β : ℝ ↦ u β i
  /-- `(A3)` Each site coordinate tends to `+∞` as `β → +∞`. -/
  tendsto_atTop : ∀ i : Λ, Tendsto (fun β : ℝ ↦ u β i) atTop atTop
  /-- `(A3)` Each site coordinate tends to `-∞` as `β → -∞`. -/
  tendsto_atBot : ∀ i : Λ, Tendsto (fun β : ℝ ↦ u β i) atBot atBot
  /-- `(A4)` The leaves sweep out all of `ℝ` at every site. -/
  surjective : ∀ i : Λ, Function.Surjective fun β : ℝ ↦ u β i

/-- A foliation `u : ℝ → Λ → ℝ` is strict when `(A2)'` holds: `β₁ < β₂ → u β₁ i < u β₂ i` at
every site `i : Λ`. -/
structure IsStrictFoliation (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop extends
    IsFoliation H u where
  /-- `(A2)'` Strict monotonicity of each site coordinate `β ↦ u β i`. -/
  strictMono : ∀ i : Λ, StrictMono fun β : ℝ ↦ u β i

/-- Every foliation coordinate `β ↦ u β i` is automatically continuous on `ℝ`, since a monotone
surjective map onto `ℝ` has no jump discontinuities. -/
theorem IsFoliation.continuous_coord {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFol : IsFoliation H u) (i : Λ) :
    Continuous fun β : ℝ ↦ u β i :=
  (hFol.mono i).continuous_of_surjective (hFol.surjective i)

/-! ### Ferromagnetic and transitivity conditions -/

/-- An interaction potential `H` satisfies the `C²` ferromagnetic condition when each cluster
energy `H B` is `C²` and all off-diagonal second partial derivatives satisfy
`∂_p ∂_q H_B(u) ≤ 0` for `p ≠ q`. -/
structure IsFerromagnetic (H : InteractionPotential Λ) : Prop where
  /-- Each local interaction `H B : (B → ℝ) → ℝ` is twice continuously differentiable. -/
  contDiff : ∀ B : Finset Λ, ContDiff ℝ 2 (H B)
  /-- Off-diagonal mixed partial derivatives are nonpositive everywhere. -/
  secondPartial_nonpos :
    ∀ (B : Finset Λ) (p q : Λ) (u : Λ → ℝ), p ≠ q → siteSecondPartialDeriv H B p q u ≤ 0

/-- Two distinct sites `p, q : Λ` are ferromagnetically linked with respect to `u : ℝ → Λ → ℝ`
when some finite cluster `B` containing `p` and `q` has strictly negative mixed partial derivative
`∂_p ∂_q H_B(u β + φ) < 0` for all `β : ℝ` and all finitely supported `φ`. -/
def AreLinkedSites (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) (p q : Λ) : Prop :=
  p ≠ q ∧ ∃ B : Finset Λ, p ∈ B ∧ q ∈ B ∧
    ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
      siteSecondPartialDeriv H B p q (u β + φ) < 0

@[simp]
theorem areLinkedSites_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ} {p q : Λ} :
    AreLinkedSites H u p q ↔
      p ≠ q ∧ ∃ B : Finset Λ, p ∈ B ∧ q ∈ B ∧
        ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
          siteSecondPartialDeriv H B p q (u β + φ) < 0 :=
  Iff.rfl

/-- Because `H B` depends only on coordinates in the finite set `B`, a strict inequality holding
at `u β + φ` for all finitely supported `φ` holds at every configuration `w : Λ → ℝ`. -/
theorem secondPartial_neg_of_linked_cluster {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    {B : Finset Λ} {p q : Λ}
    (hneg : ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
      siteSecondPartialDeriv H B p q (u β + φ) < 0)
    (w : Λ → ℝ) :
    siteSecondPartialDeriv H B p q w < 0 := by
  classical
  let φ : Λ → ℝ := fun r ↦ if r ∈ B then w r - u 0 r else 0
  have hφ_fin : (Function.support φ).Finite := by
    refine B.finite_toSet.subset ?_
    intro r hr
    by_contra hrB
    have hrB' : r ∉ B := fun h ↦ hrB h
    simp [φ, hrB'] at hr
  have hres : B.restrict w = B.restrict (u 0 + φ) := by
    ext ⟨r, hr⟩
    simp [Finset.restrict, φ, hr]
  rw [siteSecondPartialDeriv_congr_restrict H B p q hres]
  exact hneg 0 φ hφ_fin

theorem AreLinkedSites.symm {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hFerro : IsFerromagnetic H) {p q : Λ} (h : AreLinkedSites H u p q) :
    AreLinkedSites H u q p := by
  rcases h with ⟨hne, B, hpB, hqB, hneg⟩
  refine ⟨hne.symm, B, hqB, hpB, fun β φ hφ ↦ ?_⟩
  rw [siteSecondPartialDeriv_comm (hFerro.contDiff B)]
  exact hneg β φ hφ

/-- A ferromagnetic interaction `H` is transitive for `u : ℝ → Λ → ℝ` when for every pair of sites
`p, q : Λ` there exists a chain `p = p_0, p_1, ..., p_k = q` (`k ≥ 1`) of pairwise distinct
consecutive sites linked by clusters `B_0, ..., B_{k-1}` with `∂_{p_m} ∂_{p_{m+1}} H_{B_m} < 0`
on all finitely supported perturbations of `u β` (Definition 5). -/
def IsFerromagneticTransitive (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop :=
  ∀ p q : Λ, ∃ (k : ℕ) (_ : 1 ≤ k) (seq : Fin (k + 1) → Λ) (Bs : Fin k → Finset Λ),
    seq 0 = p ∧ seq (Fin.last k) = q ∧
      ∀ m : Fin k,
        seq m.castSucc ≠ seq m.succ ∧
        seq m.castSucc ∈ Bs m ∧ seq m.succ ∈ Bs m ∧
        ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
          siteSecondPartialDeriv H (Bs m) (seq m.castSucc) (seq m.succ) (u β + φ) < 0

@[simp]
theorem isFerromagneticTransitive_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ} :
    IsFerromagneticTransitive H u ↔
      ∀ p q : Λ, ∃ (k : ℕ) (_ : 1 ≤ k) (seq : Fin (k + 1) → Λ) (Bs : Fin k → Finset Λ),
        seq 0 = p ∧ seq (Fin.last k) = q ∧
          ∀ m : Fin k,
            seq m.castSucc ≠ seq m.succ ∧
            seq m.castSucc ∈ Bs m ∧ seq m.succ ∈ Bs m ∧
            ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
              siteSecondPartialDeriv H (Bs m) (seq m.castSucc) (seq m.succ) (u β + φ) < 0 := by
  rfl

/-! ### Coerciveness and regularity (summability) assumptions -/

/-- Single-site coercivity (Eq. (12), `paper5.tex` lines 548–555): for every
`β : ℝ`, every finitely supported `φ : Λ → ℝ`, and every `i ∈ Function.support φ`, varying site `i`
by `t • kroneckerDelta i` sends the relative energy to `+∞` as `|t| → ∞`. -/
def IsCoerciveInteraction (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop :=
  ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
    ∀ i ∈ Function.support φ,
      (∀ t : ℝ,
        Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
          H B.1 (B.1.restrict (u β + φ + t • kroneckerDelta i)) -
            H B.1 (B.1.restrict (u β + φ))) ∧
      Tendsto
        (fun t : ℝ ↦
          ∑' B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty},
            (H B.1 (B.1.restrict (u β + φ + t • kroneckerDelta i)) -
              H B.1 (B.1.restrict (u β + φ))))
        (cocompact ℝ) atTop

@[simp]
theorem isCoerciveInteraction_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ} :
    IsCoerciveInteraction H u ↔
      ∀ (β : ℝ) (φ : Λ → ℝ), (Function.support φ).Finite →
        ∀ i ∈ Function.support φ,
          (∀ t : ℝ,
            Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
              H B.1 (B.1.restrict (u β + φ + t • kroneckerDelta i)) -
                H B.1 (B.1.restrict (u β + φ))) ∧
          Tendsto
            (fun t : ℝ ↦
              ∑' B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty},
                (H B.1 (B.1.restrict (u β + φ + t • kroneckerDelta i)) -
                  H B.1 (B.1.restrict (u β + φ))))
            (cocompact ℝ) atTop := by
  rfl

/-- Canonical linear embedding extending a finite-cluster configuration `x : S → ℝ` by zero outside
`S : Finset Λ`. -/
noncomputable def extendFromFinset (S : Finset Λ) (x : S → ℝ) : Λ → ℝ :=
  fun i ↦ ∑ j : S, x j * kroneckerDelta j.1 i

theorem extendFromFinset_def (S : Finset Λ) (x : S → ℝ) :
    extendFromFinset S x = fun i ↦ ∑ j : S, x j * kroneckerDelta j.1 i := by
  rfl

@[simp]
theorem extendFromFinset_mem {S : Finset Λ} (x : S → ℝ) {i : Λ} (hi : i ∈ S) :
    extendFromFinset S x i = x ⟨i, hi⟩ := by
  classical
  simp only [extendFromFinset]
  rw [Fintype.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro ⟨j, hj⟩ hne
    have hij : i ≠ j := fun h ↦ hne (Subtype.ext h.symm)
    simp [kroneckerDelta_of_ne hij]

@[simp]
theorem extendFromFinset_notMem {S : Finset Λ} (x : S → ℝ) {i : Λ} (hi : i ∉ S) :
    extendFromFinset S x i = 0 := by
  simp only [extendFromFinset]
  apply Finset.sum_eq_zero
  intro ⟨j, hj⟩ _
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  simp [kroneckerDelta_of_ne hij]

@[simp]
theorem extendFromFinset_zero (S : Finset Λ) :
    extendFromFinset S (0 : S → ℝ) = 0 := by
  ext i
  simp [extendFromFinset]

@[simp]
theorem extendFromFinset_add (S : Finset Λ) (x y : S → ℝ) :
    extendFromFinset S (x + y) = extendFromFinset S x + extendFromFinset S y := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

@[simp]
theorem extendFromFinset_smul (S : Finset Λ) (c : ℝ) (x : S → ℝ) :
    extendFromFinset S (c • x) = c • extendFromFinset S x := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem support_extendFromFinset_subset (S : Finset Λ) (x : S → ℝ) :
    Function.support (extendFromFinset S x) ⊆ (S : Set Λ) := by
  intro i hi
  by_contra hnot
  exact hi (extendFromFinset_notMem x hnot)

theorem finite_support_extendFromFinset (S : Finset Λ) (x : S → ℝ) :
    (Function.support (extendFromFinset S x)).Finite :=
  S.finite_toSet.subset (support_extendFromFinset_subset S x)

theorem extendFromFinset_restrict_self {S : Finset Λ} {φ : Λ → ℝ}
    (hsupp : Function.support φ ⊆ (S : Set Λ)) :
    extendFromFinset S (S.restrict φ) = φ := by
  ext i
  by_cases hi : i ∈ S
  · simp [extendFromFinset_mem _ hi, Finset.restrict]
  · rw [extendFromFinset_notMem _ hi]
    symm
    by_contra hne
    exact hi (hsupp hne)

/-- Joint finite-subset coercivity on every finite cluster `S : Finset Λ`: as `‖x‖ → ∞` on
`S → ℝ`, the relative energy `-Γ(extendFromFinset S x; u β, S)` tends to `+∞`. -/
def IsFiniteSetCoerciveInteraction (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop :=
  ∀ (β : ℝ) (S : Finset Λ),
    Tendsto (fun x : S → ℝ ↦ -energyDiff H (extendFromFinset S x) (u β) (S : Set Λ))
      (cocompact (S → ℝ)) atTop

@[simp]
theorem isFiniteSetCoerciveInteraction_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ} :
    IsFiniteSetCoerciveInteraction H u ↔
      ∀ (β : ℝ) (S : Finset Λ),
        Tendsto (fun x : S → ℝ ↦ -energyDiff H (extendFromFinset S x) (u β) (S : Set Λ))
          (cocompact (S → ℝ)) atTop := by
  rfl

end BasicPotentials

section MetricRegularity

/-- Standing discrete-geometry condition on the site metric space `Λ`: every open metric ball
`{y : Λ | dist x y < r}` is finite (`paper5.tex`, lines 285–287 and 308–309, ensuring that
finite-range interactions have only finitely many clusters of bounded diameter intersecting any
finite set). -/
def HasFiniteMetricBalls (Λ : Type*) [PseudoMetricSpace Λ] : Prop :=
  ∀ (x : Λ) (r : ℝ), {y : Λ | dist x y < r}.Finite

@[simp]
theorem hasFiniteMetricBalls_iff (Λ : Type*) [PseudoMetricSpace Λ] :
    HasFiniteMetricBalls Λ ↔ ∀ (x : Λ) (r : ℝ), {y : Λ | dist x y < r}.Finite := by
  rfl

variable {Λ : Type*} [PseudoMetricSpace Λ]

/-- On a metric space with finite balls, the collection of finite clusters `B : Finset Λ`
intersecting a finite set `S : Finset Λ` and satisfying `Metric.diam (B : Set Λ) < L` is finite. -/
theorem finite_clusters_of_diam_lt (hBalls : HasFiniteMetricBalls Λ) (S : Finset Λ) (L : ℝ) :
    {B : Finset Λ | ((B : Set Λ) ∩ (S : Set Λ)).Nonempty ∧ Metric.diam (B : Set Λ) < L}.Finite := by
  classical
  let R : ℝ := max L 1
  have hU_fin : (⋃ x ∈ (S : Set Λ), {y : Λ | dist x y < R}).Finite :=
    S.finite_toSet.biUnion fun x _ ↦ hBalls x R
  obtain ⟨U, hU⟩ := hU_fin.exists_finset_coe
  refine U.powerset.finite_toSet.subset ?_
  intro B ⟨⟨x, hxB, hxS⟩, hdiam⟩
  have hBU : B ⊆ U := by
    intro y hyB
    have hyU : y ∈ (U : Set Λ) := by
      rw [hU, Set.mem_iUnion₂]
      refine ⟨x, hxS, ?_⟩
      have hxy : dist x y ≤ Metric.diam (B : Set Λ) :=
        Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hxB hyB
      have h0 : 0 ≤ Metric.diam (B : Set Λ) := Metric.diam_nonneg
      have hLR : L ≤ R := le_max_left L 1
      exact lt_of_le_of_lt hxy (lt_of_lt_of_le hdiam hLR)
    exact hyU
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hBU)

/-- The integer lattice `ℤ` has finite metric balls. -/
theorem hasFiniteMetricBalls_int : HasFiniteMetricBalls ℤ := by
  intro x r
  let N : ℕ := Nat.ceil (max r 0)
  refine (Finset.Icc (x - (N : ℤ)) (x + (N : ℤ))).finite_toSet.subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq, Int.dist_eq] at hy
  simp only [Finset.coe_Icc, Set.mem_Icc]
  have hN : r ≤ (N : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  have habs : |(x : ℝ) - (y : ℝ)| < (N : ℝ) := lt_of_lt_of_le hy hN
  rw [abs_lt] at habs
  have h1 : ((x - (N : ℤ) : ℤ) : ℝ) ≤ (y : ℝ) := by push_cast; linarith
  have h2 : (y : ℝ) ≤ ((x + (N : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩

/-- Uniform tail-decay summability along segment `u β + t • φ` (`t ∈ [0, 1]`) for a single
perturbation `φ : Λ → ℝ` (Eq. (13), `paper5.tex` lines 584–596). -/
def HasUniformSegmentTailDecay (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) (φ : Λ → ℝ) : Prop :=
  ∀ (β : ℝ) (i j : Λ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
        |sitePartialDeriv H B.1 i (u β + t • φ)|) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
        |siteSecondPartialDeriv H B.1 i j (u β + t • φ)|) ∧
    TendstoUniformlyOn
      (fun (L : ℝ) (t : ℝ) ↦
        ∑' B : {B : Finset Λ //
            L ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support φ).Nonempty},
          |sitePartialDeriv H B.1 i (u β + t • φ)|)
      (fun _ : ℝ ↦ (0 : ℝ)) atTop (Set.Icc (0 : ℝ) 1) ∧
    TendstoUniformlyOn
      (fun (L : ℝ) (t : ℝ) ↦
        ∑' B : {B : Finset Λ //
            L ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support φ).Nonempty},
          |siteSecondPartialDeriv H B.1 i j (u β + t • φ)|)
      (fun _ : ℝ ↦ (0 : ℝ)) atTop (Set.Icc (0 : ℝ) 1)

@[simp]
theorem hasUniformSegmentTailDecay_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    {φ : Λ → ℝ} :
    HasUniformSegmentTailDecay H u φ ↔
      ∀ (β : ℝ) (i j : Λ),
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
            |sitePartialDeriv H B.1 i (u β + t • φ)|) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
            |siteSecondPartialDeriv H B.1 i j (u β + t • φ)|) ∧
        TendstoUniformlyOn
          (fun (L : ℝ) (t : ℝ) ↦
            ∑' B : {B : Finset Λ //
                L ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support φ).Nonempty},
              |sitePartialDeriv H B.1 i (u β + t • φ)|)
          (fun _ : ℝ ↦ (0 : ℝ)) atTop (Set.Icc (0 : ℝ) 1) ∧
        TendstoUniformlyOn
          (fun (L : ℝ) (t : ℝ) ↦
            ∑' B : {B : Finset Λ //
                L ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support φ).Nonempty},
              |siteSecondPartialDeriv H B.1 i j (u β + t • φ)|)
          (fun _ : ℝ ↦ (0 : ℝ)) atTop (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- Compact-support regularity (case `a)` of Eq. (13), `paper5.tex` line 579):
uniform segment tail decay holds for every finitely supported perturbation `φ : Λ → ℝ`. -/
def IsCompactSupportSummable (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop :=
  ∀ φ : Λ → ℝ, (Function.support φ).Finite → HasUniformSegmentTailDecay H u φ

@[simp]
theorem isCompactSupportSummable_iff {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ} :
    IsCompactSupportSummable H u ↔
      ∀ φ : Λ → ℝ, (Function.support φ).Finite → HasUniformSegmentTailDecay H u φ := by
  rfl

/-- Full `u^β`-summability (Eq. (13), `paper5.tex` lines 576–596): uniform segment
tail decay holds both `(a)` for all finitely supported `φ` and `(b)` for all leaf differences
`φ = u β₁ - u β₂`. -/
structure IsSummableInteraction (H : InteractionPotential Λ) (u : ℝ → Λ → ℝ) : Prop where
  /-- Case `a)`: finitely supported perturbations `φ`. -/
  compactSupport : IsCompactSupportSummable H u
  /-- Case `b)`: differences `u β₁ - u β₂` between any two foliation leaves. -/
  leafDiff : ∀ β₁ β₂ : ℝ, HasUniformSegmentTailDecay H u (u β₁ - u β₂)

/-- An interaction `H` has finite range `L₀` when `H B = 0` for all clusters `B` with
`L₀ ≤ Metric.diam (B : Set Λ)`. -/
def IsFiniteRangeInteraction (H : InteractionPotential Λ) (L₀ : ℝ) : Prop :=
  ∀ B : Finset Λ, L₀ ≤ Metric.diam (B : Set Λ) → H B = 0

@[simp]
theorem isFiniteRangeInteraction_iff {H : InteractionPotential Λ} {L₀ : ℝ} :
    IsFiniteRangeInteraction H L₀ ↔ ∀ B : Finset Λ, L₀ ≤ Metric.diam (B : Set Λ) → H B = 0 := by
  rfl

/-- Every finite-range interaction on a site space with finite metric balls satisfies full
`IsSummableInteraction` (`paper5.tex`, lines 569–572). -/
theorem isSummableInteraction_of_finiteRange (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (u : ℝ → Λ → ℝ) {L₀ : ℝ}
    (hRange : IsFiniteRangeInteraction H L₀) :
    IsSummableInteraction H u := by
  classical
  have hSeg : ∀ φ : Λ → ℝ, HasUniformSegmentTailDecay H u φ := by
    intro φ β i j
    let S_i : Set (Finset Λ) :=
      {B : Finset Λ | ((B : Set Λ) ∩ (({i} : Finset Λ) : Set Λ)).Nonempty ∧
        Metric.diam (B : Set Λ) < max L₀ 1}
    have hS_i_fin : S_i.Finite := finite_clusters_of_diam_lt hBalls {i} (max L₀ 1)
    obtain ⟨F, hF⟩ := hS_i_fin.exists_finset_coe
    have hsupp1 : ∀ (t : ℝ) (B : Finset Λ), B ∉ F →
        |sitePartialDeriv H B i (u β + t • φ)| = 0 := by
      intro t B hBF
      by_contra hne
      apply hBF
      have hBS : B ∈ S_i := by
        have hiB : i ∈ B := by
          by_contra hnot
          simp [sitePartialDeriv_eq_zero_of_notMem H hnot] at hne
        have hlt : Metric.diam (B : Set Λ) < max L₀ 1 := by
          by_contra hge
          push Not at hge
          have hL₀ : L₀ ≤ Metric.diam (B : Set Λ) := (le_max_left L₀ 1).trans hge
          simp [sitePartialDeriv_eq_zero_of_cluster_zero (hRange B hL₀)] at hne
        exact ⟨⟨i, hiB, Finset.mem_coe.mpr (Finset.mem_singleton_self i)⟩, hlt⟩
      exact Finset.mem_coe.mp (hF.symm ▸ hBS)
    have hsupp2 : ∀ (t : ℝ) (B : Finset Λ), B ∉ F →
        |siteSecondPartialDeriv H B i j (u β + t • φ)| = 0 := by
      intro t B hBF
      by_contra hne
      apply hBF
      have hBS : B ∈ S_i := by
        have hiB : i ∈ B := by
          by_contra hnot
          simp [siteSecondPartialDeriv_eq_zero_of_notMem_left H hnot] at hne
        have hlt : Metric.diam (B : Set Λ) < max L₀ 1 := by
          by_contra hge
          push Not at hge
          have hL₀ : L₀ ≤ Metric.diam (B : Set Λ) := (le_max_left L₀ 1).trans hge
          simp [siteSecondPartialDeriv_eq_zero_of_cluster_zero (hRange B hL₀)] at hne
        exact ⟨⟨i, hiB, Finset.mem_coe.mpr (Finset.mem_singleton_self i)⟩, hlt⟩
      exact Finset.mem_coe.mp (hF.symm ▸ hBS)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      exact (summable_of_ne_finset_zero (hsupp1 t)).subtype _
    · intro t _
      exact (summable_of_ne_finset_zero (hsupp2 t)).subtype _
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Filter.eventually_ge_atTop L₀] with L hL t _
      have hfn0 : (fun B : {B : Finset Λ //
            L ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
          |sitePartialDeriv H B.1 i (u β + t • φ)|) = fun _ ↦ 0 := by
        ext ⟨B, hBL, _⟩
        simp [sitePartialDeriv_eq_zero_of_cluster_zero (hRange B (hL.trans hBL))]
      rw [hfn0, tsum_zero]
      simpa using hε
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Filter.eventually_ge_atTop L₀] with L hL t _
      have hfn0 : (fun B : {B : Finset Λ //
            L ≤ Metric.diam (B : Set Λ) ∧ ((B : Set Λ) ∩ Function.support φ).Nonempty} ↦
          |siteSecondPartialDeriv H B.1 i j (u β + t • φ)|) = fun _ ↦ 0 := by
        ext ⟨B, hBL, _⟩
        simp [siteSecondPartialDeriv_eq_zero_of_cluster_zero (hRange B (hL.trans hBL))]
      rw [hfn0, tsum_zero]
      simpa using hε
  exact ⟨fun φ _ ↦ hSeg φ, fun β₁ β₂ ↦ hSeg (u β₁ - u β₂)⟩

end MetricRegularity

end Papers.arxiv_1506_03582


