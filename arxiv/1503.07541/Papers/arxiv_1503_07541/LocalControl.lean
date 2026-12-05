module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_07541.VectorLyapunov

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Local Control Design and Stage-Switched Closed-Loop DAE Stability

Formalization of Section V of `ecc_v8.tex` (`arXiv:1503.07541v1`): closed-loop polynomial
feedback perturbation, subsystem control boundaries $\mathcal{I}_i^k$, the active control set
$\mathcal{U}^k$, boundary SOS control synthesis with Putinar completeness, continuity-based
selection of next stage thresholds $\epsilon_i^{k+1}$, constructive global existence and
asymptotic stability of stage-switched closed-loop DAE solutions, and an active-control
2-subsystem overlapping nonlinear circle DAE witness under standard Lean axioms.

## Main declarations

1. **Feedback (`FeedbackPerturbation`)**: `addFeedbackPoly`, `nbrDotV_congr_Fsub_self`,
   `nbrDotV_addFeedbackPoly_zero`, `nbrDotV_addFeedbackPoly_eq_add_polyLieDeriv`.
2. **Control boundary & active set (`ControlBoundaryAndActiveSet`)**: `controlBoundary`,
   `isClosed_controlBoundary`, `controlBoundary_subset_stageSlice`, `isCompact_controlBoundary`,
   `activeControlSet`, `nbrDotV_neg_of_not_mem_activeControlSet`.
3. **Local boundary control & SOS (`LocalControlAndSOS`)**: `IsLocalControlOnBoundary`,
   `controlBoundarySOSSynth`, `controlBoundary_neg_of_sos`,
   `controlBoundarySOSSynth_of_stageSliceSOSSynth`, `controlBoundaryQuadGen`,
   `forall_eval_nonneg_controlBoundaryQuadGen_iff`,
   `controlBoundarySOSSynth_of_mem_finQuadraticModule`, `exists_sos_of_controlBoundary_neg`,
   `isLocalControlOnBoundary_iff_exists_pos_sos`.
4. **Task 3 (`Task3Continuity`)**: `exists_next_epsilon_of_control`.
5. **Stage-switched closed-loop DAE (`StageSwitchedClosedLoop`)**: `IsStageSwitchedFrom`,
   `IsStageSwitchedODESol`, `stageSwitchedFrom_invariant_and_tendsto`,
   `switched_closedLoop_asympStable`, `exists_switched_closedLoop_sol`.
6. **Active-control witness (`ActiveControlWitness`)**: `overlapCirclePerturbedFsub`,
   `overlapCirclePerturbedF`, `overlapCircleActiveU`, `overlapCirclePerturbed_hdecomp`,
   `overlapCircle_zero_mem_activeControlSet`, `overlapCircleActiveU_controlBoundarySOSSynth`,
   `overlapCircleActiveU_isLocalControlOnBoundary`, `overlapCircle_closedLoop_exists_switched_sol`,
   `overlapCircle_closedLoop_asympStable`.

## Source correspondence and formalization notes

Corresponds to Section V, Eq. (21), Eq. (22), and Tasks 1–3 in `ecc_v8.tex`
(`arXiv:1503.07541v1`):
- In $\mathcal{U}^k$, Eq. (21), Eq. (22), and Task 3, the source prints $F_i + G_i$ (and
  $F_i + G_i + U_i^k$) in place of $F_i + H_i$ (and $F_i + H_i + U_i^k$), and Eq. (22) prints
  $\Sigma_{\bar{n}_i}$ in place of $\Sigma_{\bar{m}_i}$; we use $H_i$ (`nbrDotV`) and ambient
  neighbor dimension $\bar{m}_i$ (`mBar mSub Hpair i`).
- Strict negativity in Eq. (22) requires a positive margin $\eta > 0$, and Putinar completeness
  requires a compactness/sphere witness.
- Global existence (`exists_switched_closedLoop_sol`) uses polynomial tangency
  `polyLieDeriv (Fctrl k) (G r) = 0` so trajectories preserve `daeManifold G` and cannot escape
  `stageSet idx G V eps k` before reaching `stageSet idx G V eps (k + 1)`.
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology

namespace Papers.arxiv_1503_07541

/-! ## 1. Closed-Loop Feedback Perturbation -/

section FeedbackPerturbation

/-- Add local polynomial state-feedback `U i` to the isolated subsystem vector field `Fsub i`. -/
noncomputable def addFeedbackPoly {S : ℕ} {mSub : Fin S → ℕ}
    (Fsub U : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : MvPolynomial (Fin (mSub i)) ℝ := Fsub i a + U i a

/-- Explicit definitional formula for `addFeedbackPoly`. -/
theorem addFeedbackPoly_def {S : ℕ} {mSub : Fin S → ℕ}
    (Fsub U : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ) :
    addFeedbackPoly Fsub U = fun i a ↦ Fsub i a + U i a := rfl

/-- Componentwise evaluation formula for `addFeedbackPoly`. -/
@[simp, grind =]
theorem addFeedbackPoly_apply {S : ℕ} {mSub : Fin S → ℕ}
    (Fsub U : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : addFeedbackPoly Fsub U i a = Fsub i a + U i a := rfl

/-- Zero feedback leaves the subsystem vector fields unchanged. -/
theorem addFeedbackPoly_zero {S : ℕ} {mSub : Fin S → ℕ}
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ) :
    addFeedbackPoly Fsub 0 = Fsub := by ext i a; simp

/-- `nbrDotV` at subsystem `i` depends on `Fsub` only through `Fsub i`. -/
theorem nbrDotV_congr_Fsub_self {S : ℕ} {mSub : Fin S → ℕ}
    {Fsub₁ Fsub₂ : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
    {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
    {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ} {i : Fin S} (hF : Fsub₁ i = Fsub₂ i) :
    nbrDotV mSub Fsub₁ Hpair V i = nbrDotV mSub Fsub₂ Hpair V i := by
  rw [nbrDotV_def, nbrDotV_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [nbrDynamicsPoly_def, nbrDynamicsPoly_def, congrFun hF a]

/-- When `U i = 0`, `nbrDotV` for `addFeedbackPoly Fsub U` at `i` coincides with `Fsub`. -/
theorem nbrDotV_addFeedbackPoly_zero {S : ℕ} {mSub : Fin S → ℕ}
    {Fsub U : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
    {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
    {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ} {i : Fin S} (hU : U i = 0) :
    nbrDotV mSub (addFeedbackPoly Fsub U) Hpair V i = nbrDotV mSub Fsub Hpair V i :=
  nbrDotV_congr_Fsub_self (by ext a; simp [hU])

/-- Linearity of `nbrDotV` under feedback perturbation: adding `U` shifts `nbrDotV` by the lifted
local Lie derivative of `V i` along `U i`. -/
theorem nbrDotV_addFeedbackPoly_eq_add_polyLieDeriv {S : ℕ} {mSub : Fin S → ℕ}
    (Fsub U : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (i : Fin S) :
    nbrDotV mSub (addFeedbackPoly Fsub U) Hpair V i = nbrDotV mSub Fsub Hpair V i +
      liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (polyLieDeriv (U i) (V i)) := by
  rw [nbrDotV_def, nbrDotV_def, polyLieDeriv_def, liftSubPoly_def, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [nbrDynamicsPoly_def, addFeedbackPoly_apply, liftSubPoly_def, map_add, map_mul]; ring

end FeedbackPerturbation

/-! ## 2. Control Boundary and Active Control Set -/

section ControlBoundaryAndActiveSet

/-- Subsystem control boundary $\mathcal{I}_i^k \subseteq \mathbb{R}^{\bar{m}_i}$ where
$V_i(z_i) = \epsilon_i^k$, $V_j(z_j) \le \epsilon_j^k$ for $j \in \mathcal{N}_i \setminus \{i\}$,
and $G_j(z_j) = 0$ for $j \in \mathcal{N}_i$. -/
def controlBoundary {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :=
  {w | MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i) = eps i k ∧
    (∀ j : ↥(nbrSet Hpair i), j.1 ≠ i →
      MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤ eps j.1 k) ∧
    (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1))}

section ControlBoundaryAPI

variable {S : ℕ} {mSub pSub : Fin S → ℕ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

/-- Explicit definitional formula for `controlBoundary`. -/
theorem controlBoundary_def (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    controlBoundary mSub Gsub Hpair V eps i k =
      {w | MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i) = eps i k ∧
        (∀ j : ↥(nbrSet Hpair i), j.1 ≠ i →
          MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤ eps j.1 k) ∧
        (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1))} := rfl

/-- Membership characterization of `controlBoundary`. -/
@[simp, grind =]
theorem mem_controlBoundary_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))} :
    w ∈ controlBoundary mSub Gsub Hpair V eps i k ↔
      MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i) = eps i k ∧
        (∀ j : ↥(nbrSet Hpair i), j.1 ≠ i →
          MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤ eps j.1 k) ∧
        (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1)) := Iff.rfl

/-- `controlBoundary mSub Gsub Hpair V eps i k` is closed in `EuclideanSpace ℝ (Fin (mBar ...))`. -/
theorem isClosed_controlBoundary (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    IsClosed (controlBoundary mSub Gsub Hpair V eps i k) := by
  have heq : controlBoundary mSub Gsub Hpair V eps i k = ((fun w ↦ MvPolynomial.eval
      (nbrBlock (Hpair := Hpair) i i (mem_nbrSet_self Hpair i) w).ofLp (V i)) ⁻¹' {eps i k}) ∩
      (⋂ j : ↥(nbrSet Hpair i), ⋂ (_ : j.1 ≠ i), (fun w ↦ MvPolynomial.eval
        (nbrBlock (Hpair := Hpair) i j.1 j.2 w).ofLp (V j.1)) ⁻¹' Iic (eps j.1 k)) ∩
      (⋂ j : ↥(nbrSet Hpair i),
        nbrBlock (Hpair := Hpair) i j.1 j.2 ⁻¹' daeManifold (Gsub j.1)) := by
    ext w; simp only [mem_controlBoundary_iff, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, mem_Iic, and_assoc]
  rw [heq]; refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_singleton.preimage ((continuous_eval_poly (V i)).comp
      (continuous_nbrBlock (Hpair := Hpair) i i (mem_nbrSet_self Hpair i)))
  · exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_Iic.preimage
      ((continuous_eval_poly (V j.1)).comp (continuous_nbrBlock (Hpair := Hpair) i j.1 j.2))
  · exact isClosed_iInter fun j ↦ (isClosed_daeManifold (Gsub j.1)).preimage
      (continuous_nbrBlock (Hpair := Hpair) i j.1 j.2)

/-- Whenever `eps i (k + 1) ≤ eps i k`, `controlBoundary` is a subset of `stageSlice`. -/
theorem controlBoundary_subset_stageSlice {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (heps : eps i (k + 1) ≤ eps i k) :
    controlBoundary mSub Gsub Hpair V eps i k ⊆ stageSlice mSub Gsub Hpair V eps i k := by
  intro w hw; rw [mem_controlBoundary_iff] at hw; rw [mem_stageSlice_iff]
  refine ⟨heps.trans_eq hw.1.symm, fun j ↦ ?_, hw.2.2⟩
  by_cases hji : j.1 = i
  · rw [show j = ⟨i, mem_nbrSet_self Hpair i⟩ from Subtype.ext hji]; exact hw.1.le
  · exact hw.2.1 j hji

/-- Compactness of `controlBoundary` from compactness of neighbor subsystem ROA sublevels. -/
theorem isCompact_controlBoundary {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (hcomp : ∀ j : ↥(nbrSet Hpair i),
      IsCompact (roaSet (Gsub j.1) (fun u ↦ MvPolynomial.eval u.ofLp (V j.1)) (eps j.1 k))) :
    IsCompact (controlBoundary mSub Gsub Hpair V eps i k) := by
  let eps' : Fin S → ℕ → ℝ := fun j n ↦ if n = k + 1 then eps j k else eps j n
  have he : ∀ j : Fin S, eps' j k = eps j k := fun j ↦
    ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self k))
  refine (isCompact_stageSlice (Gsub := Gsub) (V := V) (eps := eps') (k := k)
    fun j ↦ ?_).of_isClosed_subset (isClosed_controlBoundary eps i k) ?_
  · rw [he j.1]; exact hcomp j
  · intro w hw; rw [mem_controlBoundary_iff] at hw; rw [mem_stageSlice_iff]
    refine ⟨by simp only [eps', ↓reduceIte, hw.1, le_refl], fun j ↦ ?_, hw.2.2⟩
    rw [he j.1]; by_cases hji : j.1 = i
    · rw [show j = ⟨i, mem_nbrSet_self Hpair i⟩ from Subtype.ext hji]; exact hw.1.le
    · exact hw.2.1 j hji

end ControlBoundaryAPI

/-- Active control set $\mathcal{U}^k$: subsystems `i` admitting a point on
`controlBoundary mSub Gsub Hpair V eps i k` where the uncontrolled Lie derivative
`nbrDotV mSub Fsub Hpair V i` is nonnegative. -/
def activeControlSet {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (k : ℕ) :
    Set (Fin S) :=
  {i : Fin S | ∃ w ∈ controlBoundary mSub Gsub Hpair V eps i k,
    0 ≤ MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i)}

section ActiveControlSetAPI

variable {S : ℕ} {mSub pSub : Fin S → ℕ}
  {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

/-- Explicit definitional formula for `activeControlSet`. -/
theorem activeControlSet_def (eps : Fin S → ℕ → ℝ) (k : ℕ) :
    activeControlSet mSub Fsub Gsub Hpair V eps k =
      {i : Fin S | ∃ w ∈ controlBoundary mSub Gsub Hpair V eps i k,
        0 ≤ MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i)} := rfl

/-- Membership characterization of `activeControlSet`. -/
@[simp, grind =]
theorem mem_activeControlSet_iff {eps : Fin S → ℕ → ℝ} {k : ℕ} {i : Fin S} :
    i ∈ activeControlSet mSub Fsub Gsub Hpair V eps k ↔
      ∃ w ∈ controlBoundary mSub Gsub Hpair V eps i k,
        0 ≤ MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) := Iff.rfl

/-- If `i ∉ activeControlSet ... k`, then `nbrDotV` is strictly negative everywhere on
`controlBoundary ... i k`. -/
theorem nbrDotV_neg_of_not_mem_activeControlSet {eps : Fin S → ℕ → ℝ} {k : ℕ} {i : Fin S}
    (hi : i ∉ activeControlSet mSub Fsub Gsub Hpair V eps k)
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))}
    (hw : w ∈ controlBoundary mSub Gsub Hpair V eps i k) :
    MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0 := by
  by_contra hnot; exact hi ⟨w, hw, not_lt.mp hnot⟩

end ActiveControlSetAPI

end ControlBoundaryAndActiveSet

/-! ## 3. Local Boundary Control and Sum-of-Squares Synthesis -/

section LocalControlAndSOS

/-- A local polynomial state-feedback law `U` for subsystem `i` at stage `k` vanishes at `0` and
renders `nbrDotV` strictly negative across `controlBoundary mSub Gsub Hpair V eps i k`. -/
def IsLocalControlOnBoundary {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ)
    (U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ) : Prop :=
  evalVec U 0 = 0 ∧ ∀ w ∈ controlBoundary mSub Gsub Hpair V eps i k, MvPolynomial.eval w.ofLp
    (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) < 0

/-- Boundary SOS relaxation with margin `η` for local control `U` on `controlBoundary`. -/
def controlBoundarySOSSynth {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ)
    (U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ) (η : ℝ) : Prop :=
  ∃ (ρ : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ)
    (σ : ↥(nbrSet Hpair i) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ)
    (lam : (j : ↥(nbrSet Hpair i)) → Fin (pSub j.1) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ),
    (∀ j : ↥(nbrSet Hpair i), j.1 ≠ i → IsSumSq (σ j)) ∧
    -nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i - MvPolynomial.C η -
      ρ * (MvPolynomial.C (eps i k) - liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i)) -
      ∑ j : ↥(nbrSet Hpair i), (if j.1 = i then 0 else σ j * (MvPolynomial.C (eps j.1 k) -
        liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) -
      ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
        lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) ∈ sosCone (mBar mSub Hpair i)

section LocalControlSOSAPI

variable {S : ℕ} {mSub pSub : Fin S → ℕ}
  {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

/-- Explicit definitional formula for `IsLocalControlOnBoundary`. -/
theorem isLocalControlOnBoundary_def (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ)
    (U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ) :
    IsLocalControlOnBoundary mSub Fsub Gsub Hpair V eps i k U = (evalVec U 0 = 0 ∧
      ∀ w ∈ controlBoundary mSub Gsub Hpair V eps i k, MvPolynomial.eval w.ofLp
        (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) < 0) := rfl

/-- Characterization of `IsLocalControlOnBoundary`. -/
@[grind =]
theorem isLocalControlOnBoundary_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} :
    IsLocalControlOnBoundary mSub Fsub Gsub Hpair V eps i k U ↔ evalVec U 0 = 0 ∧
      ∀ w ∈ controlBoundary mSub Gsub Hpair V eps i k, MvPolynomial.eval w.ofLp
        (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) < 0 := Iff.rfl

/-- Outside the active control set `activeControlSet ... k`, the zero control `0` satisfies
`IsLocalControlOnBoundary`. -/
theorem isLocalControlOnBoundary_zero_of_not_mem_activeControlSet {eps : Fin S → ℕ → ℝ} {k : ℕ}
    {i : Fin S} (hi : i ∉ activeControlSet mSub Fsub Gsub Hpair V eps k) :
    IsLocalControlOnBoundary mSub Fsub Gsub Hpair V eps i k 0 := by
  refine ⟨by ext a; simp, fun w hw ↦ ?_⟩
  rw [nbrDotV_congr_Fsub_self (Fsub₂ := Fsub) (by ext a; simp)]
  exact nbrDotV_neg_of_not_mem_activeControlSet hi hw

/-- Explicit definitional formula for `controlBoundarySOSSynth`. -/
theorem controlBoundarySOSSynth_def (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ)
    (U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ) (η : ℝ) :
    controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η =
      ∃ (ρ : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ)
        (σ : ↥(nbrSet Hpair i) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ) (lam :
          (j : ↥(nbrSet Hpair i)) → Fin (pSub j.1) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ),
        (∀ j : ↥(nbrSet Hpair i), j.1 ≠ i → IsSumSq (σ j)) ∧
        -nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i - MvPolynomial.C η -
          ρ * (MvPolynomial.C (eps i k) - liftSubPoly mSub Hpair i i
            (mem_nbrSet_self Hpair i) (V i)) - ∑ j : ↥(nbrSet Hpair i), (if j.1 = i then 0 else
            σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) -
          ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
            lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) ∈
          sosCone (mBar mSub Hpair i) := rfl

/-- Characterization of `controlBoundarySOSSynth`. -/
@[grind =]
theorem controlBoundarySOSSynth_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ} :
    controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η ↔
      ∃ (ρ : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ)
        (σ : ↥(nbrSet Hpair i) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ) (lam :
          (j : ↥(nbrSet Hpair i)) → Fin (pSub j.1) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ),
        (∀ j : ↥(nbrSet Hpair i), j.1 ≠ i → IsSumSq (σ j)) ∧
        -nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i - MvPolynomial.C η -
          ρ * (MvPolynomial.C (eps i k) - liftSubPoly mSub Hpair i i
            (mem_nbrSet_self Hpair i) (V i)) - ∑ j : ↥(nbrSet Hpair i), (if j.1 = i then 0 else
            σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) -
          ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
            lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) ∈
          sosCone (mBar mSub Hpair i) := Iff.rfl

/-- Quantitative soundness of `controlBoundarySOSSynth`: `nbrDotV ≤ -η` on `controlBoundary`. -/
theorem controlBoundary_le_neg_of_sos {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ}
    (hsos : controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η)
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))}
    (hw : w ∈ controlBoundary mSub Gsub Hpair V eps i k) :
    MvPolynomial.eval w.ofLp
      (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) ≤ -η := by
  obtain ⟨ρ, σ, lam, hσ, hcone⟩ := hsos; rw [mem_controlBoundary_iff] at hw
  have hnn := MvPolynomial.isSumSq_eval_nonneg (mem_sosCone_iff.mp hcone) w.ofLp
  have h0 : MvPolynomial.eval w.ofLp (ρ * (MvPolynomial.C (eps i k) -
      liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i))) = 0 := by
    rw [map_mul, map_sub, eval_C, eval_liftSubPoly, hw.1, sub_self, mul_zero]
  have h1 : 0 ≤ ∑ j : ↥(nbrSet Hpair i), MvPolynomial.eval w.ofLp (if j.1 = i then 0 else
      σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) :=
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs with hji
      · simp
      · rw [map_mul, map_sub, eval_C, eval_liftSubPoly]
        exact mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hσ j hji) w.ofLp)
          (sub_nonneg.mpr (hw.2.1 j hji))
  have h2 : (∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1), MvPolynomial.eval w.ofLp (lam j r) *
      MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (Gsub j.1 r)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [mem_daeManifold_iff_eval.mp (hw.2.2 j) r, mul_zero]
  simp only [map_sub, map_neg, map_sum, map_mul, eval_C, eval_liftSubPoly] at hnn h0; linarith

/-- Strict negativity on `controlBoundary` from a feasible SOS certificate with `0 < η`. -/
theorem controlBoundary_neg_of_sos {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ} (hη : 0 < η)
    (hsos : controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η)
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))}
    (hw : w ∈ controlBoundary mSub Gsub Hpair V eps i k) :
    MvPolynomial.eval w.ofLp
      (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) < 0 :=
  lt_of_le_of_lt (controlBoundary_le_neg_of_sos hsos hw) (neg_lt_zero.mpr hη)

private lemma isSumSq_C {m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin m) ℝ) :=
  (IsSquare.sq (MvPolynomial.C (Real.sqrt r))).isSumSq |> fun h ↦ by
    simpa only [sq, ← map_mul, Real.mul_self_sqrt hr] using h

private lemma isSumSq_rename {m n : ℕ} (f : Fin m → Fin n) {p : MvPolynomial (Fin m) ℝ}
    (hp : IsSumSq p) : IsSumSq (MvPolynomial.rename f p) := by
  obtain ⟨r, H, rfl⟩ := isSumSq_iff_exists_fin_sq.mp hp; rw [map_sum]
  exact IsSumSq.sum fun i _ ↦ (map_pow (MvPolynomial.rename f) (H i) 2).symm ▸
    (IsSquare.sq (MvPolynomial.rename f (H i))).isSumSq

private lemma sum_nbr_split_self {S : ℕ} {mSub : Fin S → ℕ}
    {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
    {i : Fin S} (hi : i ∈ nbrSet Hpair i)
    (f : ↥(nbrSet Hpair i) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ) :
    (∑ j : ↥(nbrSet Hpair i), f j) =
      f ⟨i, hi⟩ + ∑ j : ↥(nbrSet Hpair i), if j.1 = i then 0 else f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨i, hi⟩),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if j.1 = i then 0 else f j)
      (Finset.mem_univ ⟨i, hi⟩), ite_eq_left rfl, zero_add]
  exact congrArg (f ⟨i, hi⟩ + ·) (Finset.sum_congr rfl fun j hj ↦
    (ite_eq_right fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)).symm)

/-- Any stage-slice SOS certificate for `Function.update Fsub i fun a ↦ Fsub i a + U a` induces
a `controlBoundarySOSSynth` certificate whenever `eps i (k + 1) ≤ eps i k`. -/
theorem controlBoundarySOSSynth_of_stageSliceSOSSynth {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ} (heps : eps i (k + 1) ≤ eps i k)
    (hsos : stageSliceSOSSynth mSub (Function.update Fsub i fun a ↦ Fsub i a + U a)
      Gsub Hpair V eps i k η) :
    controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η := by
  rw [stageSliceSOSSynth_iff] at hsos; obtain ⟨σ₀, σ, lam, hσ₀, hσ, hcone⟩ := hsos
  let hi := mem_nbrSet_self Hpair i; let Vi := liftSubPoly mSub Hpair i i hi (V i)
  refine ⟨σ ⟨i, hi⟩ - σ₀, σ, lam, fun j _ ↦ hσ j, mem_sosCone_iff.mpr ?_⟩
  have hsplit := sum_nbr_split_self hi fun j ↦
    σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1))
  rw [show -nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i -
        MvPolynomial.C η - (σ ⟨i, hi⟩ - σ₀) * (MvPolynomial.C (eps i k) - Vi) -
        ∑ j : ↥(nbrSet Hpair i), (if j.1 = i then 0 else σ j * (MvPolynomial.C (eps j.1 k) -
          liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) -
        ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
          lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) =
      (-nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i -
        MvPolynomial.C η - σ₀ * (Vi - MvPolynomial.C (eps i (k + 1))) -
        ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps j.1 k) -
          liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) -
        ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
          lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r)) +
        MvPolynomial.C (eps i k - eps i (k + 1)) * σ₀ from by
    rw [hsplit]; simp only [map_sub]; ring]
  exact (mem_sosCone_iff.mp hcone).add ((isSumSq_C (sub_nonneg.mpr heps)).mul hσ₀)

/-- Quadratic-module generator family for `controlBoundary mSub Gsub Hpair V eps i k`. -/
noncomputable def controlBoundaryQuadGen (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    Fin (((nbrSet Hpair i).card + 1) + ((∑ j : ↥(nbrSet Hpair i), pSub j.1) +
        (∑ j : ↥(nbrSet Hpair i), pSub j.1))) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i
  let gV := Fin.cons (liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) -
    MvPolynomial.C (eps i k)) fun a ↦ MvPolynomial.C (eps (eN a).1 k) -
      liftSubPoly mSub Hpair i (eN a).1 (eN a).2 (V (eN a).1)
  let gG := fun b ↦ liftSubPoly mSub Hpair i (eG b).1.1 (eG b).1.2 (Gsub (eG b).1.1 (eG b).2)
  Sum.elim gV (Sum.elim gG (-gG) ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv.symm

private lemma cbQuad_inl_zero {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} :
    controlBoundaryQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inl 0)) =
      liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C (eps i k) := by
  dsimp only [controlBoundaryQuadGen, Function.comp_apply]; rw [Equiv.symm_apply_apply]; rfl
private lemma cbQuad_inl_succ {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (a : Fin (nbrSet Hpair i).card) :
    controlBoundaryQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inl (Fin.succ a))) =
      MvPolynomial.C (eps (nbrSetEquiv Hpair i a).1 k) - liftSubPoly mSub Hpair i
        (nbrSetEquiv Hpair i a).1 (nbrSetEquiv Hpair i a).2 (V (nbrSetEquiv Hpair i a).1) := by
  dsimp only [controlBoundaryQuadGen, Function.comp_apply]; rw [Equiv.symm_apply_apply]; rfl
private lemma cbQuad_inr_inl {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (b : Fin (∑ j : ↥(nbrSet Hpair i), pSub j.1)) : controlBoundaryQuadGen mSub Gsub Hpair V eps
      i k (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) = liftSubPoly mSub Hpair i
      (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).1.2
      (Gsub (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).2) := by
  dsimp only [controlBoundaryQuadGen, Function.comp_apply]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply]; rfl
private lemma cbQuad_inr_inr {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (b : Fin (∑ j : ↥(nbrSet Hpair i), pSub j.1)) : controlBoundaryQuadGen mSub Gsub Hpair V eps
      i k (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b)))) = -liftSubPoly mSub Hpair i
      (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).1.2
      (Gsub (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).2) := by
  dsimp only [controlBoundaryQuadGen, Function.comp_apply]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply]; rfl

/-- Nonnegativity of all `controlBoundaryQuadGen` generators characterizes membership in
`controlBoundary`. -/
theorem forall_eval_nonneg_controlBoundaryQuadGen_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))} :
    (∀ l, 0 ≤ MvPolynomial.eval w.ofLp (controlBoundaryQuadGen mSub Gsub Hpair V eps i k l)) ↔
      w ∈ controlBoundary mSub Gsub Hpair V eps i k := by
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i
  refine ⟨fun h ↦ ⟨?_, fun j _ ↦ ?_, fun j ↦ mem_daeManifold_iff_eval.mpr fun r ↦ ?_⟩,
      fun hw l ↦ ?_⟩
  · have hlow := h (finSumFinEquiv (Sum.inl 0))
    have hup := h (finSumFinEquiv (Sum.inl (Fin.succ (eN.symm ⟨i, mem_nbrSet_self Hpair i⟩))))
    rw [cbQuad_inl_zero, map_sub, eval_C, eval_liftSubPoly, sub_nonneg] at hlow
    rw [cbQuad_inl_succ, Equiv.apply_symm_apply, map_sub, eval_C, eval_liftSubPoly,
      sub_nonneg] at hup; exact le_antisymm hup hlow
  · have hj := h (finSumFinEquiv (Sum.inl (Fin.succ (eN.symm j))))
    rwa [cbQuad_inl_succ, Equiv.apply_symm_apply, map_sub, eval_C, eval_liftSubPoly,
      sub_nonneg] at hj
  · have hp := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (eG.symm ⟨j, r⟩)))))
    have hn := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (eG.symm ⟨j, r⟩)))))
    rw [cbQuad_inr_inl, Equiv.apply_symm_apply, eval_liftSubPoly] at hp
    rw [cbQuad_inr_inr, Equiv.apply_symm_apply, map_neg, eval_liftSubPoly,
      Left.nonneg_neg_iff] at hn; exact le_antisymm hn hp
  · rw [mem_controlBoundary_iff] at hw; obtain ⟨a | c, rfl⟩ := finSumFinEquiv.surjective l
    · obtain rfl | ⟨a', rfl⟩ := Fin.eq_zero_or_eq_succ a
      · rw [cbQuad_inl_zero, map_sub, eval_C, eval_liftSubPoly, sub_nonneg]; exact hw.1.ge
      · rw [cbQuad_inl_succ, map_sub, eval_C, eval_liftSubPoly, sub_nonneg]
        by_cases hji : (eN a').1 = i
        · rw [show eN a' = ⟨i, mem_nbrSet_self Hpair i⟩ from Subtype.ext hji]; exact hw.1.le
        · exact hw.2.1 (eN a') hji
    · obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective c
      · rw [cbQuad_inr_inl, eval_liftSubPoly, mem_daeManifold_iff_eval.mp (hw.2.2 _) (eG b).2]
      · rw [cbQuad_inr_inr, map_neg, eval_liftSubPoly,
          mem_daeManifold_iff_eval.mp (hw.2.2 (eG b).1) (eG b).2, neg_zero]

/-- Any `-nbrDotV - C η` in `finQuadraticModule (controlBoundaryQuadGen ...)` yields
`controlBoundarySOSSynth`. -/
theorem controlBoundarySOSSynth_of_mem_finQuadraticModule {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ}
    (hmem : -nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i -
        MvPolynomial.C η ∈ finQuadraticModule (controlBoundaryQuadGen mSub Gsub Hpair V eps i k)) :
    controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η := by
  obtain ⟨s₀, s, _, hs, hsum⟩ := hmem
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i; let hi := mem_nbrSet_self Hpair i
  let σ := fun j : ↥(nbrSet Hpair i) ↦ s (finSumFinEquiv (Sum.inl (Fin.succ (eN.symm j))))
  let ρ := σ ⟨i, hi⟩ - s (finSumFinEquiv (Sum.inl 0))
  let lam := fun (j : ↥(nbrSet Hpair i)) (r : Fin (pSub j.1)) ↦
    s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (eG.symm ⟨j, r⟩))))) -
      s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (eG.symm ⟨j, r⟩)))))
  refine ⟨ρ, σ, lam, fun j _ ↦ hs _, mem_sosCone_iff.mpr ?_⟩
  have hsum_eq : ∑ l, s l * controlBoundaryQuadGen mSub Gsub Hpair V eps i k l =
      ρ * (MvPolynomial.C (eps i k) - liftSubPoly mSub Hpair i i hi (V i)) +
      ∑ j : ↥(nbrSet Hpair i), (if j.1 = i then 0 else σ j * (MvPolynomial.C (eps j.1 k) -
        liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) +
      ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
        lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) := by
    rw [← Equiv.sum_comp finSumFinEquiv
        (fun l ↦ s l * controlBoundaryQuadGen mSub Gsub Hpair V eps i k l),
      Fintype.sum_sum_type, Fin.sum_univ_succ, cbQuad_inl_zero]
    have hV : (∑ a : Fin (nbrSet Hpair i).card, s (finSumFinEquiv (Sum.inl (Fin.succ a))) *
        controlBoundaryQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inl (Fin.succ a)))) =
        ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps j.1 k) -
          liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) := Fintype.sum_equiv eN _ (fun j ↦ σ j *
      (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) fun a ↦ by
      rw [cbQuad_inl_succ]; simp [σ, eN]
    have hG : (∑ c, s (finSumFinEquiv (Sum.inr c)) * controlBoundaryQuadGen mSub Gsub Hpair V eps
        i k (finSumFinEquiv (Sum.inr c))) = ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1),
          lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) := by
      rw [← Equiv.sum_comp finSumFinEquiv (fun c ↦ s (finSumFinEquiv (Sum.inr c)) *
          controlBoundaryQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inr c))),
        Fintype.sum_sum_type, ← Finset.sum_add_distrib, show (∑ b : Fin (∑ j : ↥(nbrSet Hpair i),
          pSub j.1), (s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) *
          controlBoundaryQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inr (finSumFinEquiv
          (Sum.inl b)))) + s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b)))) *
          controlBoundaryQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inr (finSumFinEquiv
          (Sum.inr b)))))) = ∑ b, (s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) -
          s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b))))) * liftSubPoly mSub Hpair i
          (eG b).1.1 (eG b).1.2 (Gsub (eG b).1.1 (eG b).2) from Finset.sum_congr rfl fun b _ ↦ by
          rw [cbQuad_inr_inl, cbQuad_inr_inr]; ring,
        Fintype.sum_equiv eG _ (fun p ↦ lam p.1 p.2 * liftSubPoly mSub Hpair i p.1.1 p.1.2
          (Gsub p.1.1 p.2)) (fun b ↦ by
            dsimp only [lam, eG]; simp only [Sigma.eta, Equiv.symm_apply_apply]),
        Fintype.sum_sigma]
    rw [hV, hG, sum_nbr_split_self hi fun j ↦
      σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1))]
    dsimp only [ρ]; ring
  rwa [show -nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i -
      MvPolynomial.C η - ρ * (MvPolynomial.C (eps i k) - liftSubPoly mSub Hpair i i hi (V i)) -
      ∑ j : ↥(nbrSet Hpair i), (if j.1 = i then 0 else σ j * (MvPolynomial.C (eps j.1 k) -
        liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) - ∑ j : ↥(nbrSet Hpair i),
      ∑ r : Fin (pSub j.1), lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) = s₀ from by
    rw [hsum, hsum_eq]; ring]

/-- **Putinar completeness for `controlBoundarySOSSynth` with a compact witness**. -/
theorem exists_sos_of_controlBoundary_neg_of_compact_witness {eps : Fin S → ℕ → ℝ} {i : Fin S}
    {k : ℕ} {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ}
    {u : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ}
    (hu_mem : u ∈ finQuadraticModule (controlBoundaryQuadGen mSub Gsub Hpair V eps i k))
    (hu_comp : IsCompact {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) |
      0 ≤ MvPolynomial.eval w.ofLp u})
    (hneg : ∀ w ∈ controlBoundary mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp
        (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) < -η) :
    controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η := by
  refine controlBoundarySOSSynth_of_mem_finQuadraticModule (putinar_compact_witness_euclidean
    (controlBoundaryQuadGen mSub Gsub Hpair V eps i k) hu_mem hu_comp fun w hw ↦ ?_)
  have hlt := hneg w (forall_eval_nonneg_controlBoundaryQuadGen_iff.mp hw)
  simp only [map_sub, map_neg, eval_C]; linarith

private lemma exists_controlBoundary_compact_witness_of_sphere {eps : Fin S → ℕ → ℝ} {i : Fin S}
    {k : ℕ}
    (hsphere : ∀ j : ↥(nbrSet Hpair i), ∃ N : ℕ, (N : MvPolynomial (Fin (mSub j.1)) ℝ) -
      ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2 ∈ finQuadraticModule (Fin.cons (MvPolynomial.C
        (eps j.1 k) - V j.1) (Sum.elim (Gsub j.1) (-Gsub j.1) ∘ finSumFinEquiv.symm))) :
    ∃ u : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ,
      u ∈ finQuadraticModule (controlBoundaryQuadGen mSub Gsub Hpair V eps i k) ∧
      IsCompact {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) |
        0 ≤ MvPolynomial.eval w.ofLp u} := by
  choose N hN using hsphere
  let M := AddSubmonoid.quadraticModuleClosure
    (Set.range (controlBoundaryQuadGen mSub Gsub Hpair V eps i k))
  have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    (Set.range (controlBoundaryQuadGen mSub Gsub Hpair V eps i k))
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i
  have hsub_mem : ∀ j : ↥(nbrSet Hpair i), liftSubPoly mSub Hpair i j.1 j.2
      ((N j : MvPolynomial (Fin (mSub j.1)) ℝ) - ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2) ∈
      M := fun j ↦ by
    obtain ⟨s₀, s, hs₀, hs, hq⟩ := hN j; rw [hq, liftSubPoly_def, map_add, map_sum]
    refine M.add_mem (hM.mem_of_isSumSq (isSumSq_rename _ hs₀)) (sum_mem fun l _ ↦ ?_)
    rw [map_mul]; refine hM.isSumSq_mul_mem (isSumSq_rename _ (hs l))
      (AddSubmonoid.subset_quadraticModuleClosure _ ?_)
    obtain rfl | ⟨l', rfl⟩ := Fin.eq_zero_or_eq_succ l
    · exact ⟨finSumFinEquiv (Sum.inl (Fin.succ (eN.symm j))), by
        rw [cbQuad_inl_succ, Equiv.apply_symm_apply]; simp [liftSubPoly_def]⟩
    · obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective l'
      · exact ⟨finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (eG.symm ⟨j, r⟩)))), by
          rw [cbQuad_inr_inl, Equiv.apply_symm_apply]; simp [liftSubPoly_def]⟩
      · exact ⟨finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (eG.symm ⟨j, r⟩)))), by
          rw [cbQuad_inr_inr, Equiv.apply_symm_apply]
          simp only [liftSubPoly_def, Fin.cons_succ, Function.comp_apply, Equiv.symm_apply_apply,
            Sum.elim_inr, Pi.neg_apply, map_neg]⟩
  let Ntot : ℕ := ∑ j : ↥(nbrSet Hpair i), N j
  let u := MvPolynomial.C (Ntot : ℝ) - ∑ b : Fin (mBar mSub Hpair i), MvPolynomial.X b ^ 2
  have hu_eq : (∑ j : ↥(nbrSet Hpair i), liftSubPoly mSub Hpair i j.1 j.2
      ((N j : MvPolynomial (Fin (mSub j.1)) ℝ) - ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2)) =
      u := by
    simp only [liftSubPoly_def, map_sub, map_natCast, map_sum, map_pow, MvPolynomial.rename_X,
      Finset.sum_sub_distrib, Ntot, u]
    congr 1
    · rw [← Nat.cast_sum, ← map_natCast MvPolynomial.C]
    · rw [← Fintype.sum_sigma (f := fun p : (j : ↥(nbrSet Hpair i)) × Fin (mSub j.1) ↦
        MvPolynomial.X (nbrCoordEquiv mSub Hpair i p) ^ 2)]
      exact Fintype.sum_equiv (nbrCoordEquiv mSub Hpair i) _ _ fun _ ↦ rfl
  refine ⟨u, ?_, ?_⟩
  · rw [finQuadraticModule_eq_quadraticModuleClosure, ← hu_eq]; exact sum_mem fun j _ ↦ hsub_mem j
  · refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt Ntot))
      (isClosed_Ici.preimage (continuous_eval_poly u)) fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    have hnorm : ‖w‖ ^ 2 = ∑ b : Fin (mBar mSub Hpair i), MvPolynomial.eval w.ofLp (X b ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun b _ ↦ by simp [sq_abs]
    simp only [Set.mem_ofPred_eq, u, map_sub, map_sum, eval_C] at hw
    rw [hnorm, Real.sq_sqrt (Nat.cast_nonneg Ntot)]; linarith

/-- **Putinar completeness for `controlBoundarySOSSynth`** from subsystem sphere witnesses. -/
theorem exists_sos_of_controlBoundary_neg {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ} {η : ℝ}
    (hsphere : ∀ j : ↥(nbrSet Hpair i), ∃ N : ℕ, (N : MvPolynomial (Fin (mSub j.1)) ℝ) -
      ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2 ∈ finQuadraticModule (Fin.cons (MvPolynomial.C
        (eps j.1 k) - V j.1) (Sum.elim (Gsub j.1) (-Gsub j.1) ∘ finSumFinEquiv.symm)))
    (hneg : ∀ w ∈ controlBoundary mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp
        (nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i) < -η) :
    controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η := by
  obtain ⟨u, hu_mem, hu_comp⟩ := exists_controlBoundary_compact_witness_of_sphere hsphere
  exact exists_sos_of_controlBoundary_neg_of_compact_witness hu_mem hu_comp hneg

/-- Exact equivalence between local boundary control `IsLocalControlOnBoundary` and existence
of a strictly positive margin `controlBoundarySOSSynth` certificate under sphere witnesses. -/
theorem isLocalControlOnBoundary_iff_exists_pos_sos {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {U : Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
    (hsphere : ∀ j : ↥(nbrSet Hpair i), ∃ N : ℕ, (N : MvPolynomial (Fin (mSub j.1)) ℝ) -
      ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2 ∈ finQuadraticModule (Fin.cons (MvPolynomial.C
        (eps j.1 k) - V j.1) (Sum.elim (Gsub j.1) (-Gsub j.1) ∘ finSumFinEquiv.symm))) :
    IsLocalControlOnBoundary mSub Fsub Gsub Hpair V eps i k U ↔
      evalVec U 0 = 0 ∧ ∃ η > (0 : ℝ),
        controlBoundarySOSSynth mSub Fsub Gsub Hpair V eps i k U η := by
  refine ⟨fun ⟨hU0, hneg⟩ ↦ ⟨hU0, ?_⟩, fun ⟨hU0, η, hη, hsos⟩ ↦
    ⟨hU0, fun w hw ↦ controlBoundary_neg_of_sos hη hsos hw⟩⟩
  obtain ⟨u, hu_mem, hu_comp⟩ := exists_controlBoundary_compact_witness_of_sphere hsphere
  have hcb_comp : IsCompact (controlBoundary mSub Gsub Hpair V eps i k) :=
    hu_comp.of_isClosed_subset (isClosed_controlBoundary eps i k) fun w hw ↦ by
      obtain ⟨σ₀, σ, hσ₀, hσ, rfl⟩ := hu_mem
      have hg := forall_eval_nonneg_controlBoundaryQuadGen_iff.mpr hw
      simp only [Set.mem_ofPred_eq, map_add, map_sum, map_mul]
      exact add_nonneg (MvPolynomial.isSumSq_eval_nonneg hσ₀ w.ofLp) (Finset.sum_nonneg fun l _ ↦
        mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hσ l) w.ofLp) (hg l))
  rcases (controlBoundary mSub Gsub Hpair V eps i k).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, one_pos, exists_sos_of_controlBoundary_neg_of_compact_witness hu_mem hu_comp
      fun w hw ↦ False.elim (hemp.subset hw)⟩
  · let p := nbrDotV mSub (Function.update Fsub i fun a ↦ Fsub i a + U a) Hpair V i
    obtain ⟨wstar, hwstar, hmax⟩ :=
      hcb_comp.exists_isMaxOn hne (continuous_eval_poly p).continuousOn
    have hM_neg : MvPolynomial.eval wstar.ofLp p < 0 := hneg wstar hwstar
    let η : ℝ := -(MvPolynomial.eval wstar.ofLp p) / 2
    refine ⟨η, by dsimp [η]; linarith, exists_sos_of_controlBoundary_neg_of_compact_witness
      hu_mem hu_comp fun w hw ↦ ?_⟩
    have hle : MvPolynomial.eval w.ofLp p ≤ MvPolynomial.eval wstar.ofLp p := hmax hw
    change MvPolynomial.eval w.ofLp p < -η; dsimp [η]; linarith

end LocalControlSOSAPI

end LocalControlAndSOS

/-! ## 4. Continuity of Next Stage Threshold Selection -/

section Task3Continuity

/-- **Task 3 threshold continuity**: if `0 < eps i k`, the neighbor ROA sublevels at `k` are
compact, and the controlled Lie derivative `nbrDotV` is strictly negative on `controlBoundary`,
then there exists `epsNext ∈ (0, eps i k)` such that `nbrDotV` stays strictly negative on the
entire resulting stage slice `stageSlice ... i k`. -/
theorem exists_next_epsilon_of_control {S : ℕ} {mSub pSub : Fin S → ℕ}
    {FsubCtrl : (j : Fin S) → Fin (mSub j) → MvPolynomial (Fin (mSub j)) ℝ}
    {Gsub : (j : Fin S) → Fin (pSub j) → MvPolynomial (Fin (mSub j)) ℝ}
    {Hpair : (j l : Fin S) → Fin (mSub j) → MvPolynomial (Fin (mSub j) ⊕ Fin (mSub l)) ℝ}
    {V : (j : Fin S) → MvPolynomial (Fin (mSub j)) ℝ} {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (heps_pos : 0 < eps i k)
    (hcomp : ∀ j : ↥(nbrSet Hpair i),
      IsCompact (roaSet (Gsub j.1) (fun u ↦ MvPolynomial.eval u.ofLp (V j.1)) (eps j.1 k)))
    (hctrl : ∀ w ∈ controlBoundary mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub FsubCtrl Hpair V i) < 0) :
    ∃ epsNext : ℝ, 0 < epsNext ∧ epsNext < eps i k ∧
      ∀ w ∈ stageSlice mSub Gsub Hpair V
        (Function.update eps i (fun n ↦ if n = k + 1 then epsNext else eps i n)) i k,
        MvPolynomial.eval w.ofLp (nbrDotV mSub FsubCtrl Hpair V i) < 0 := by
  classical
  let box : Set (EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :=
    {w | (∀ j : ↥(nbrSet Hpair i),
        MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤ eps j.1 k) ∧
      (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1))}
  have hbox_closed : IsClosed box := by
    rw [show box = (⋂ j : ↥(nbrSet Hpair i), (fun w ↦ MvPolynomial.eval
        (nbrBlock (Hpair := Hpair) i j.1 j.2 w).ofLp (V j.1)) ⁻¹' Iic (eps j.1 k)) ∩
        (⋂ j : ↥(nbrSet Hpair i),
          nbrBlock (Hpair := Hpair) i j.1 j.2 ⁻¹' daeManifold (Gsub j.1)) from by
      ext w; simp only [box, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]]
    refine IsClosed.inter (isClosed_iInter fun j ↦ isClosed_Iic.preimage
      ((continuous_eval_poly (V j.1)).comp (continuous_nbrBlock (Hpair := Hpair) i j.1 j.2))) ?_
    exact isClosed_iInter fun j ↦ (isClosed_daeManifold (Gsub j.1)).preimage
      (continuous_nbrBlock (Hpair := Hpair) i j.1 j.2)
  have hbox_comp : IsCompact box := by
    choose R hR using fun j ↦ (hcomp j).isBounded.exists_norm_le
    refine IsCompact.of_isClosed_subset (isCompact_closedBall 0
      (Real.sqrt (∑ j : ↥(nbrSet Hpair i), R j ^ 2))) hbox_closed fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    have hsum : ‖w‖ ^ 2 = ∑ j : ↥(nbrSet Hpair i), ‖nbrBlock i j.1 j.2 w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv (nbrCoordEquiv mSub Hpair i).symm (fun b ↦
        ‖w.ofLp b‖ ^ 2) (fun p ↦ ‖w.ofLp (nbrCoordEquiv mSub Hpair i p)‖ ^ 2) (fun _ ↦ by simp),
        Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simpa [nbrBlock_apply] using (EuclideanSpace.norm_sq_eq (nbrBlock i j.1 j.2 w)).symm
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_le_sum fun j _ ↦ sq_le_sq'
      (by linarith [norm_nonneg (nbrBlock i j.1 j.2 w), hR j _ ⟨hw.2 j, hw.1 j⟩])
      (hR j _ ⟨hw.2 j, hw.1 j⟩)
  have hZ_comp : IsCompact {w ∈ box |
      0 ≤ MvPolynomial.eval w.ofLp (nbrDotV mSub FsubCtrl Hpair V i)} :=
    hbox_comp.of_isClosed_subset (hbox_closed.inter (isClosed_Ici.preimage
      (continuous_eval_poly _))) fun _ hw ↦ hw.1
  have hslice_sub : ∀ epsNext : ℝ, stageSlice mSub Gsub Hpair V
      (Function.update eps i (fun n ↦ if n = k + 1 then epsNext else eps i n)) i k ⊆ box := by
    intro epsNext w hw; rw [mem_stageSlice_iff] at hw; refine ⟨fun j ↦ ?_, hw.2.2⟩
    have hle := hw.2.1 j
    by_cases hj : j.1 = i
    · exact hle.trans_eq (by
        rw [hj, Function.update_self, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self k))])
    · rwa [Function.update_of_ne hj] at hle
  rcases ({w ∈ box | 0 ≤ MvPolynomial.eval w.ofLp
      (nbrDotV mSub FsubCtrl Hpair V i)}).eq_empty_or_nonempty with hemp | hne
  · exact ⟨eps i k / 2, half_pos heps_pos, half_lt_self heps_pos, fun w hw ↦ by
      by_contra hnot; exact hemp.subset ⟨hslice_sub _ hw, not_lt.mp hnot⟩⟩
  · let obj := fun w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) ↦
      MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i)
    obtain ⟨wstar, hwstar, hmax⟩ := hZ_comp.exists_isMaxOn hne ((continuous_eval_poly (V i)).comp
      (continuous_nbrBlock i i (mem_nbrSet_self Hpair i))).continuousOn
    have hM_lt : obj wstar < eps i k := lt_of_le_of_ne (hwstar.1.1 ⟨i, mem_nbrSet_self Hpair i⟩)
      fun heq ↦ by linarith [hctrl wstar ⟨heq, fun j _ ↦ hwstar.1.1 j, hwstar.1.2⟩, hwstar.2]
    let epsNext : ℝ := (max (obj wstar) 0 + eps i k) / 2
    refine ⟨epsNext, by have := le_max_right (obj wstar) 0; dsimp [epsNext]; linarith,
      by have := max_lt hM_lt heps_pos; dsimp [epsNext]; linarith, fun w hw ↦ ?_⟩
    have hw_low : epsNext ≤ obj w := by
      rw [mem_stageSlice_iff] at hw; simpa only [Function.update_self, ↓reduceIte] using hw.1
    by_contra hnot; have hw_le : obj w ≤ max (obj wstar) 0 :=
      (hmax ⟨hslice_sub epsNext hw, not_lt.mp hnot⟩).trans (le_max_left _ _)
    dsimp [epsNext] at hw_low; linarith [max_lt hM_lt heps_pos]

end Task3Continuity

/-! ## 5. Stage-Switched Closed-Loop DAE Stability and Global Existence -/

section StageSwitchedClosedLoop

/-- Stage-switched closed-loop DAE solution starting at stage `k₀` and initial state `z₀`:
there exists a monotone unbounded switching schedule `τ` with `τ 0 = 0`, `z 0 = z₀`, each
segment `s ↦ z (τ n + s)` is a local forward ODE solution of `evalVec (Fctrl (k₀ + n))` on
`daeManifold G` over `[0, τ (n + 1) - τ n]`, and each switch point `z (τ (n + 1))` enters
`stageSet idx G V eps (k₀ + n + 1)`. -/
def IsStageSwitchedFrom {S m q : ℕ} {mSub : Fin S → ℕ}
    (Fctrl : ℕ → Fin m → MvPolynomial (Fin m) ℝ) (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
    (G : Fin q → MvPolynomial (Fin m) ℝ) (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ)
    (eps : Fin S → ℕ → ℝ) (k₀ : ℕ) (z₀ : EuclideanSpace ℝ (Fin m))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ Monotone τ ∧ Tendsto τ atTop atTop ∧ z 0 = z₀ ∧
    (∀ n : ℕ, ODE.IsLocalForwardODESol (evalVec (Fctrl (k₀ + n))) (daeManifold G)
      (z (τ n)) (τ (n + 1) - τ n) (fun s ↦ z (τ n + s))) ∧
    (∀ n : ℕ, z (τ (n + 1)) ∈ stageSet idx G V eps (k₀ + n + 1))

/-- Stage-switched closed-loop DAE solution starting at stage `0`. -/
def IsStageSwitchedODESol {S m q : ℕ} {mSub : Fin S → ℕ}
    (Fctrl : ℕ → Fin m → MvPolynomial (Fin m) ℝ) (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
    (G : Fin q → MvPolynomial (Fin m) ℝ) (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ)
    (eps : Fin S → ℕ → ℝ) (z₀ : EuclideanSpace ℝ (Fin m)) (z : ℝ → EuclideanSpace ℝ (Fin m)) :
    Prop := IsStageSwitchedFrom Fctrl idx G V eps 0 z₀ z

section SwitchedAPI

variable {S m q : ℕ} {mSub : Fin S → ℕ}
  (Fctrl : ℕ → Fin m → MvPolynomial (Fin m) ℝ) (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
  (G : Fin q → MvPolynomial (Fin m) ℝ) (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ)

/-- Explicit definitional formula for `IsStageSwitchedFrom`. -/
theorem isStageSwitchedFrom_def (eps : Fin S → ℕ → ℝ) (k₀ : ℕ) (z₀ : EuclideanSpace ℝ (Fin m))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) : IsStageSwitchedFrom Fctrl idx G V eps k₀ z₀ z =
      (∃ τ : ℕ → ℝ, τ 0 = 0 ∧ Monotone τ ∧ Tendsto τ atTop atTop ∧ z 0 = z₀ ∧
        (∀ n : ℕ, ODE.IsLocalForwardODESol (evalVec (Fctrl (k₀ + n))) (daeManifold G)
          (z (τ n)) (τ (n + 1) - τ n) (fun s ↦ z (τ n + s))) ∧
        (∀ n : ℕ, z (τ (n + 1)) ∈ stageSet idx G V eps (k₀ + n + 1))) := rfl

/-- Characterization of `IsStageSwitchedFrom`. -/
@[grind =]
theorem isStageSwitchedFrom_iff {eps : Fin S → ℕ → ℝ} {k₀ : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin m)} {z : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsStageSwitchedFrom Fctrl idx G V eps k₀ z₀ z ↔
      ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ Monotone τ ∧ Tendsto τ atTop atTop ∧ z 0 = z₀ ∧
        (∀ n : ℕ, ODE.IsLocalForwardODESol (evalVec (Fctrl (k₀ + n))) (daeManifold G)
          (z (τ n)) (τ (n + 1) - τ n) (fun s ↦ z (τ n + s))) ∧
        (∀ n : ℕ, z (τ (n + 1)) ∈ stageSet idx G V eps (k₀ + n + 1)) := Iff.rfl

/-- Explicit definitional formula for `IsStageSwitchedODESol`. -/
theorem isStageSwitchedODESol_def (eps : Fin S → ℕ → ℝ) (z₀ : EuclideanSpace ℝ (Fin m))
    (z : ℝ → EuclideanSpace ℝ (Fin m)) : IsStageSwitchedODESol Fctrl idx G V eps z₀ z =
      IsStageSwitchedFrom Fctrl idx G V eps 0 z₀ z := rfl

/-- Characterization of `IsStageSwitchedODESol`. -/
@[grind =]
theorem isStageSwitchedODESol_iff {eps : Fin S → ℕ → ℝ} {z₀ : EuclideanSpace ℝ (Fin m)}
    {z : ℝ → EuclideanSpace ℝ (Fin m)} : IsStageSwitchedODESol Fctrl idx G V eps z₀ z ↔
      IsStageSwitchedFrom Fctrl idx G V eps 0 z₀ z := Iff.rfl

end SwitchedAPI

private lemma stageSet_mono_of_step {S m q : ℕ} {mSub : Fin S → ℕ}
    {idx : (i : Fin S) → Fin (mSub i) ↪ Fin m} {G : Fin q → MvPolynomial (Fin m) ℝ}
    {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ} {eps : Fin S → ℕ → ℝ}
    (heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    stageSet idx G V eps k₂ ⊆ stageSet idx G V eps k₁ := fun _ hz ↦ by
  rw [mem_stageSet_iff] at hz ⊢
  exact ⟨hz.1, fun i ↦ (hz.2 i).trans (antitone_nat_of_succ_le (heps_step i) hk)⟩

private lemma roaSet_compact_stage {S : ℕ} {mSub pSub : Fin S → ℕ}
    {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
    {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ} {eps : Fin S → ℕ → ℝ}
    (heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k) (hcomp_roa : ∀ i : Fin S,
      IsCompact (roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i 0)))
    (i : Fin S) (k : ℕ) :
    IsCompact (roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i k)) :=
  (hcomp_roa i).of_isClosed_subset
    ((isClosed_daeManifold _).inter (isClosed_Iic.preimage (continuous_eval_poly (V i))))
    fun _ hu ↦ ⟨hu.1, hu.2.trans (antitone_nat_of_succ_le (heps_step i) (Nat.zero_le k))⟩

private lemma daeManifold_invariant_of_polyLieDeriv_zero {m q : ℕ}
    {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
    (htang : ∀ r : Fin q, polyLieDeriv F (G r) = 0)
    {z₀ : EuclideanSpace ℝ (Fin m)} {T : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz₀ : z₀ ∈ daeManifold G) (hz : ODE.IsLocalForwardODESol (evalVec F) Set.univ z₀ T z) :
    ∀ t ∈ Set.Icc 0 T, z t ∈ daeManifold G := fun t ht ↦ mem_daeManifold_iff_eval.mpr fun r ↦ by
  let φ : ℝ → ℝ := fun s ↦ MvPolynomial.eval (z s).ofLp (G r)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    (continuous_eval_poly (G r)).comp_continuousOn hz.continuousOn
  have hφ_deriv : ∀ s ∈ interior (Set.Icc 0 T), HasDerivWithinAt φ 0 (interior (Set.Icc 0 T)) s :=
    fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd := (hasFDerivAt_eval_poly (G r) (z s)).comp_hasDerivAt s (hz.hasDerivAt hs)
      have h0 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval w.ofLp (G r))
          (z s) (evalVec F (z s)) = 0 := by rw [← eval_polyLieDeriv, htang r, map_zero]
      rw [fderiv_eval_poly] at h0; rw [h0] at hd; exact hd.hasDerivWithinAt
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hφ_cont hφ_deriv
    (fun _ _ ↦ le_rfl) ⟨le_rfl, hz.nonneg⟩ ht ht.1
  have hge := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hφ_cont.neg (fun s hs ↦ by
    simpa only [neg_zero] using (hφ_deriv s hs).neg) (fun _ _ ↦ le_rfl) ⟨le_rfl, hz.nonneg⟩ ht ht.1
  have h0 : φ 0 = 0 := by dsimp [φ]; rw [hz.apply_zero]; exact mem_daeManifold_iff_eval.mp hz₀ r
  change -φ t ≤ -φ 0 at hge; linarith

section SwitchedTheorems

variable {S m q : ℕ} {mSub pSub : Fin S → ℕ}
  {Fctrl : ℕ → Fin m → MvPolynomial (Fin m) ℝ}
  {idx : (i : Fin S) → Fin (mSub i) ↪ Fin m} {G : Fin q → MvPolynomial (Fin m) ℝ}
  {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}
  {eps : Fin S → ℕ → ℝ} {U : ℕ → (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}

/-- Invariance of `stageSet ... k₀` and global convergence to `0` for any stage-switched
closed-loop solution `IsStageSwitchedFrom ... k₀ z₀ z` starting inside `stageSet ... k₀`. -/
theorem stageSwitchedFrom_invariant_and_tendsto
    (hdecomp : ∀ k : ℕ, ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename
      (idx i) (addFeedbackPoly Fsub (U k) i a) + fullInteractionPoly idx Hpair i a) =
      MvPolynomial.eval z.ofLp (Fctrl k (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (hV0 : ∀ i : Fin S, MvPolynomial.eval 0 (V i) = 0)
    (hV_pos : ∀ i : Fin S, ∀ w ∈ daeManifold (Gsub i), w ≠ 0 → 0 < MvPolynomial.eval w.ofLp (V i))
    (heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k)
    (heps_lim : ∀ i : Fin S, Tendsto (eps i) atTop (𝓝 0))
    (hdot : ∀ k : ℕ, ∀ i : Fin S, ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i) < 0)
    (hcomp_roa : ∀ i : Fin S, IsCompact (roaSet (Gsub i)
      (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i 0))) {k₀ : ℕ}
    {z₀ : EuclideanSpace ℝ (Fin m)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz₀ : z₀ ∈ stageSet idx G V eps k₀) (hz : IsStageSwitchedFrom Fctrl idx G V eps k₀ z₀ z) :
    (∀ t, 0 ≤ t → z t ∈ stageSet idx G V eps k₀) ∧ Tendsto z atTop (𝓝 0) := by
  classical
  obtain ⟨τ, hτ0, hτ_mono, hτ_lim, hz0, hsol, hstep⟩ := hz
  have hτ_mem : ∀ n : ℕ, z (τ n) ∈ stageSet idx G V eps (k₀ + n) := fun n ↦ by
    cases n with | zero => rw [hτ0, hz0]; exact hz₀ | succ n => exact hstep n
  have htail_mem : ∀ K : ℕ, ∀ t, τ K ≤ t → z t ∈ stageSet idx G V eps (k₀ + K) := fun K t ht ↦ by
    obtain ⟨m0, hm0⟩ := (Filter.tendsto_atTop.mp hτ_lim (t + 1)).exists
    have hex : ∃ m : ℕ, t < τ m := ⟨m0, by linarith⟩
    rcases hm_eq : Nat.find hex with _ | n
    · linarith [hm_eq ▸ Nat.find_spec hex, hτ_mono (Nat.zero_le K)]
    · have hm_lt := hm_eq ▸ Nat.find_spec hex
      have hKm : K ≤ n :=
        Nat.lt_succ_iff.mp (by by_contra hnot; linarith [hτ_mono (not_lt.mp hnot)])
      have hτn_le : τ n ≤ t := not_lt.mp (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self n))
      have hz_in : z t ∈ stageSet idx G V eps (k₀ + n) := by
        simpa only [add_sub_cancel] using stageSet_isForwardInvariantOn_local (hdecomp (k₀ + n))
          hGsub (fun i ↦ heps_step i (k₀ + n)) (hdot (k₀ + n)) (hτ_mem n) (hsol n) (t - τ n)
          ⟨sub_nonneg.mpr hτn_le, by linarith⟩
      exact stageSet_mono_of_step heps_step (Nat.add_le_add_left hKm k₀) hz_in
  have hinv : ∀ t, 0 ≤ t → z t ∈ stageSet idx G V eps k₀ := fun t ht ↦ by
    simpa only [add_zero] using htail_mem 0 t (hτ0 ▸ ht)
  refine ⟨hinv, (tendsto_zero_iff_forall_lyap_tendsto_zero (isCompact_stageSet hGsub hcover
    hcomp_roa) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ stageSet_mono_of_step heps_step
      (Nat.zero_le k₀) (hinv t ht)) hV0 (fun w hw i ↦ hGsub w hw.1 i) hV_pos hcover).mpr
    fun i ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((heps_lim i).eventually (Iio_mem_nhds hε))
  refine ⟨max 0 (τ (k₀ + K)), fun t ht ↦ ?_⟩
  have hV_nn : 0 ≤ MvPolynomial.eval (subProj (idx i) (z t)).ofLp (V i) := by
    by_cases hsub0 : subProj (idx i) (z t) = 0
    · rw [hsub0]; change 0 ≤ MvPolynomial.eval 0 (V i); rw [hV0 i]
    · exact (hV_pos i _ (hGsub (z t) (hinv t ((le_max_left _ _).trans ht)).1 i) hsub0).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hV_nn]
  exact ((htail_mem K t ((hτ_mono (Nat.le_add_left K k₀)).trans
    ((le_max_right _ _).trans ht))).2 i).trans_lt (hK (k₀ + K) (Nat.le_add_left K k₀))

/-- **Closed-loop asymptotic stability** of stage-switched trajectories:
1. For every `ε > 0`, there exist a starting stage `k₀` and `δ > 0` such that any initial state
   `z₀ ∈ daeManifold G` within `δ` of `0` lies in `stageSet ... k₀`, and every `IsStageSwitchedFrom`
   solution from `(k₀, z₀)` stays inside the `ε`-ball for all `t ≥ 0` and converges to `0`.
2. There exists `δ₀ > 0` such that `ball 0 δ₀ ∩ daeManifold G ⊆ stageSet ... 0`, and every
   `IsStageSwitchedODESol` starting in `stageSet ... 0` remains in `stageSet ... 0` and converges
   to `0`. -/
theorem switched_closedLoop_asympStable
    (hdecomp : ∀ k : ℕ, ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename
      (idx i) (addFeedbackPoly Fsub (U k) i a) + fullInteractionPoly idx Hpair i a) =
      MvPolynomial.eval z.ofLp (Fctrl k (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (hV0 : ∀ i : Fin S, MvPolynomial.eval 0 (V i) = 0)
    (hV_pos : ∀ i : Fin S, ∀ w ∈ daeManifold (Gsub i), w ≠ 0 → 0 < MvPolynomial.eval w.ofLp (V i))
    (heps_anti : ∀ i : Fin S, StrictAnti (eps i))
    (heps_lim : ∀ i : Fin S, Tendsto (eps i) atTop (𝓝 0))
    (hdot : ∀ k : ℕ, ∀ i : Fin S, ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i) < 0)
    (hcomp_roa : ∀ i : Fin S, IsCompact (roaSet (Gsub i)
      (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i 0))) :
    (∀ ε > (0 : ℝ), ∃ k₀ : ℕ, ∃ δ > (0 : ℝ), ∀ z₀ ∈ daeManifold G, dist z₀ 0 < δ →
      z₀ ∈ stageSet idx G V eps k₀ ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin m), IsStageSwitchedFrom Fctrl idx G V eps k₀ z₀ z →
        (∀ t, 0 ≤ t → dist (z t) 0 < ε) ∧ Tendsto z atTop (𝓝 0)) ∧
    (∃ δ₀ > (0 : ℝ), ∀ z₀ ∈ daeManifold G, dist z₀ 0 < δ₀ → z₀ ∈ stageSet idx G V eps 0) ∧
    (∀ z₀ ∈ stageSet idx G V eps 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin m),
      IsStageSwitchedODESol Fctrl idx G V eps z₀ z →
        (∀ t, 0 ≤ t → z t ∈ stageSet idx G V eps 0) ∧ Tendsto z atTop (𝓝 0)) := by
  have heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k :=
    fun i k ↦ (heps_anti i (Nat.lt_succ_self k)).le
  have heps_pos : ∀ i : Fin S, ∀ k : ℕ, 0 < eps i k := fun i k ↦ by
    by_contra hnot; linarith [heps_anti i (Nat.lt_succ_self k), le_of_tendsto (heps_lim i)
      (eventually_atTop.mpr ⟨k + 1, fun _ hn ↦ (heps_anti i).antitone hn⟩)]
  have hnhds_stage : ∀ k : ℕ, ∃ δ > (0 : ℝ),
      ∀ z₀ ∈ daeManifold G, dist z₀ 0 < δ → z₀ ∈ stageSet idx G V eps k := fun k ↦ by
    by_cases hS : S = 0
    · exact ⟨1, one_pos, fun z₀ hz₀ _ ↦ ⟨hz₀, fun i ↦ Fin.elim0 (hS ▸ i)⟩⟩
    have hS_ne : (Finset.univ : Finset (Fin S)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hS⟩⟩
    have hball_i : ∀ i : Fin S, ∃ δi > (0 : ℝ), ∀ z₀ : EuclideanSpace ℝ (Fin m),
        dist z₀ 0 < δi → MvPolynomial.eval (subProj (idx i) z₀).ofLp (V i) ≤ eps i k := fun i ↦ by
      have h0 : MvPolynomial.eval (subProj (idx i) 0).ofLp (V i) < eps i k := by
        rw [subProj_zero]; change MvPolynomial.eval 0 (V i) < eps i k
        rw [hV0 i]; exact heps_pos i k
      obtain ⟨δi, hδi, hδi_lt⟩ := Metric.mem_nhds_iff.mp ((((continuous_eval_poly (V i)).comp
        (continuous_subProj (idx i))).continuousAt (x := 0)).preimage_mem_nhds (Iio_mem_nhds h0))
      exact ⟨δi, hδi, fun z₀ hz₀ ↦ (hδi_lt hz₀).le⟩
    choose δfn hδ_pos hδ_le using hball_i
    exact ⟨Finset.univ.inf' hS_ne δfn, (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ hδ_pos i,
      fun z₀ hz₀G hd ↦ ⟨hz₀G, fun i ↦
        hδ_le i z₀ (hd.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))⟩⟩
  have hshrink : ∀ ε > (0 : ℝ), ∃ k₀ : ℕ, ∀ z ∈ stageSet idx G V eps k₀, dist z 0 < ε := by
    intro ε hε; by_contra hnot; push Not at hnot; choose z hzm hzd using hnot
    obtain ⟨zstar, hzstar, φ, hφ_mono, hφ_lim⟩ := (isCompact_stageSet hGsub hcover
      hcomp_roa).tendsto_subseq fun k ↦ stageSet_mono_of_step heps_step (Nat.zero_le k) (hzm k)
    have hzstar_zero : zstar = 0 := by
      have hsub0 : ∀ i : Fin S, subProj (idx i) zstar = 0 := fun i ↦ by
        by_contra hne; have hpos := hV_pos i _ (hGsub zstar hzstar.1 i) hne
        have hle : MvPolynomial.eval (subProj (idx i) zstar).ofLp (V i) ≤ 0 :=
          ge_of_tendsto (heps_lim i) (eventually_atTop.mpr ⟨0, fun k _ ↦
            le_of_tendsto (((continuous_eval_poly (V i)).comp
              (continuous_subProj (idx i))).continuousAt.tendsto.comp hφ_lim)
              (eventually_atTop.mpr ⟨k, fun n hn ↦ ((hzm (φ n)).2 i).trans
                ((heps_anti i).antitone (hn.trans (hφ_mono.id_le n)))⟩)⟩)
        linarith
      ext a; obtain ⟨i, b, rfl⟩ := hcover a
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin (mSub i)) ↦ u b) (hsub0 i)
    have hdist_lim : Tendsto (fun n ↦ dist (z (φ n)) 0) atTop (𝓝 (dist zstar 0)) :=
      (continuous_id.dist (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin m) ↦
        (0 : EuclideanSpace ℝ (Fin m)))).continuousAt.tendsto.comp hφ_lim
    rw [hzstar_zero, dist_self] at hdist_lim
    linarith [ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hzd (φ n))]
  refine ⟨fun ε hε ↦ ?_, hnhds_stage 0, fun z₀ hz₀ z hz ↦ stageSwitchedFrom_invariant_and_tendsto
    hdecomp hGsub hcover hV0 hV_pos heps_step heps_lim hdot hcomp_roa hz₀ hz⟩
  obtain ⟨k₀, hk₀⟩ := hshrink ε hε; obtain ⟨δ, hδ, hδ_mem⟩ := hnhds_stage k₀
  exact ⟨k₀, δ, hδ, fun z₀ hz₀G hd ↦ ⟨hδ_mem z₀ hz₀G hd, fun z hz ↦
    let ⟨hinv, hlim⟩ := stageSwitchedFrom_invariant_and_tendsto hdecomp hGsub hcover hV0 hV_pos
      heps_step heps_lim hdot hcomp_roa (hδ_mem z₀ hz₀G hd) hz
    ⟨fun t ht ↦ hk₀ (z t) (hinv t ht), hlim⟩⟩⟩

private lemma exists_single_step_entry_stageSet (k : ℕ)
    (htang : ∀ r : Fin q, polyLieDeriv (Fctrl k) (G r) = 0)
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename
      (idx i) (addFeedbackPoly Fsub (U k) i a) + fullInteractionPoly idx Hpair i a) =
      MvPolynomial.eval z.ofLp (Fctrl k (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (heps_step : ∀ i : Fin S, eps i (k + 1) ≤ eps i k)
    (hdot : ∀ i : Fin S, ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i) < 0)
    (hcomp_roa : ∀ i : Fin S, IsCompact (roaSet (Gsub i)
      (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i k)))
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ stageSet idx G V eps k) :
    ∃ Δ ≥ (1 : ℝ), ∃ x : ℝ → EuclideanSpace ℝ (Fin m),
      ODE.IsLocalForwardODESol (evalVec (Fctrl k)) (daeManifold G) y₀ Δ x ∧
      x Δ ∈ stageSet idx G V eps (k + 1) := by
  classical
  obtain ⟨x, hx_univ, hx_stage⟩ := ODE.exists_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_evalVec (Fctrl k) Set.univ)
    (isCompact_stageSet hGsub hcover hcomp_roa) (Set.subset_univ _) hy₀ fun T _ x hx t ht ↦
      stageSet_isForwardInvariantOn_local hdecomp hGsub heps_step hdot hy₀ ⟨hx.nonneg,
        hx.apply_zero, daeManifold_invariant_of_polyLieDeriv_zero htang hy₀.1 hx,
        fun s hs ↦ hx.hasDerivWithinAt hs⟩ t ht
  have hx : ODE.IsGlobalForwardODESol (evalVec (Fctrl k)) (daeManifold G) y₀ x :=
    ⟨hx_univ.apply_zero, fun t ht ↦ (hx_stage t ht).1, fun t ht ↦ hx_univ.hasDerivWithinAt ht⟩
  have hsub : ∀ i : Fin S, ∃ ti ≥ (0 : ℝ), ∀ t ≥ ti,
      MvPolynomial.eval (subProj (idx i) (x t)).ofLp (V i) ≤ eps i (k + 1) := fun i ↦ by
    let φ : ℝ → ℝ := fun t ↦ MvPolynomial.eval (subProj (idx i) (x t)).ofLp (V i)
    have hφ_cont : ContinuousOn φ (Set.Ici 0) := ((continuous_eval_poly (V i)).comp
      (continuous_subProj (idx i))).comp_continuousOn hx.continuousOn
    have htrap_i : ∀ s₀ ≥ (0 : ℝ), φ s₀ ≤ eps i (k + 1) → ∀ t ≥ s₀, φ t ≤ eps i (k + 1) := by
      intro s₀ hs₀ hφ₀ T hT; by_contra hgtT
      have hT_lt : eps i (k + 1) < φ T := not_le.mp hgtT
      let A : Set ℝ := {t ∈ Set.Icc s₀ T | φ t ≤ eps i (k + 1)}; let tstar := sSup A
      have htstarA : tstar ∈ A := ((hφ_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr hs₀))).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic).csSup_mem ⟨s₀, ⟨le_rfl, hT⟩, hφ₀⟩ ⟨T, fun _ ht ↦ ht.1.2⟩
      have hlt : tstar < T := lt_of_le_of_ne htstarA.1.2 fun hEq ↦ by
        rw [hEq] at htstarA; exact not_le_of_gt hT_lt htstarA.2
      have hgt_after : ∀ s ∈ Set.Ioc tstar T, eps i (k + 1) < φ s := fun s hs ↦ not_le.mp
        fun hle ↦ not_le_of_gt hs.1 (le_csSup ⟨T, fun _ ht ↦ ht.1.2⟩
          ⟨⟨htstarA.1.1.trans hs.1.le, hs.2⟩, hle⟩)
      have hne_Ioc : (𝓝[Set.Ioc tstar T] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
      have ht0 : 0 ≤ tstar := hs₀.trans htstarA.1.1
      have heq_ts : φ tstar = eps i (k + 1) := le_antisymm htstarA.2 (isClosed_Ici.mem_of_tendsto
        ((hφ_cont tstar ht0).mono fun _ (hs : _ ∈ Set.Ioc tstar T) ↦
          hs₀.trans (htstarA.1.1.trans hs.1.le))
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_after s hs).le))
      have hneg := hdot i _ ⟨by rw [nbrBlock_nbrProj]; exact heq_ts.symm.le,
        fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact (hx_stage tstar ht0).2 ℓ.1,
        fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hGsub (x tstar) (hx_stage tstar ht0).1 ℓ.1⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((hasDerivWithinAt_iff_tendsto_slope.mp
        ((hasDerivWithinAt_eval_subProj_of_globalODESol (Hpair := Hpair) (V := V)
          hdecomp hx i ht0).mono (Set.Ici_subset_Ici.mpr ht0))).mono_left
        (nhdsWithin_mono tstar (s := Set.Ioi tstar) fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
        (Iio_mem_nhds hneg))
      let s := min T (tstar + δ / 2); have hts_s : tstar < s := lt_min hlt (by linarith)
      have hsl : slope φ tstar s < 0 := hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts_s)]
        linarith [min_le_right T (tstar + δ / 2)], hts_s⟩
      rw [slope_def_field] at hsl
      have hs_lt := (div_neg_iff.mp hsl).elim (fun h ↦ by linarith [h.2, hts_s]) (fun h ↦ h.1)
      linarith [hgt_after s ⟨hts_s, min_le_left _ _⟩]
    by_contra hnot; push Not at hnot
    have hgt : ∀ s ≥ (0 : ℝ), eps i (k + 1) < φ s := fun s hs ↦ by
      by_contra hle; obtain ⟨t, ht_ge, ht_lt⟩ := hnot s hs
      exact (not_le.mpr ht_lt) (htrap_i s hs (not_lt.mp hle) t ht_ge)
    have hmem_slice : ∀ s ≥ (0 : ℝ), nbrProj (Hpair := Hpair) idx i (x s) ∈
        stageSlice mSub Gsub Hpair V eps i k := fun s hs ↦
      ⟨by rw [nbrBlock_nbrProj]; exact (hgt s hs).le,
        fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact (hx_stage s hs).2 ℓ.1,
        fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hGsub (x s) (hx_stage s hs).1 ℓ.1⟩
    obtain ⟨wstar, hwstar, hmax⟩ := (isCompact_stageSlice fun j ↦ hcomp_roa j.1).exists_isMaxOn
      ⟨_, hmem_slice 0 le_rfl⟩ (continuous_eval_poly
        (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i)).continuousOn
    let rbar := MvPolynomial.eval wstar.ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i)
    have hrbar_neg : rbar < 0 := hdot i wstar hwstar
    have hanti : AntitoneOn (fun s ↦ φ s - rbar * s) (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (hφ_cont.sub (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ by
          rw [interior_Ici] at hs; exact ((hasDerivWithinAt_eval_subProj_of_globalODESol
            (Hpair := Hpair) (V := V) hdecomp hx i hs.le).sub
            (((hasDerivAt_id s).const_mul rbar).congr_deriv (mul_one rbar)).hasDerivWithinAt).mono
            interior_subset)
        fun s hs ↦ by
          rw [interior_Ici] at hs; have hle : MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i
              (x s)).ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i) ≤ rbar :=
            hmax (hmem_slice s hs.le); linarith
    let s₁ : ℝ := (φ 0 - eps i (k + 1) + 1) / (-rbar)
    have hs₁_ge : (0 : ℝ) ≤ s₁ := (div_pos (by linarith [hgt 0 le_rfl]) (neg_pos.mpr hrbar_neg)).le
    have hdiff := hanti le_rfl hs₁_ge hs₁_ge
    have hcancel : rbar * s₁ = -(φ 0 - eps i (k + 1) + 1) := by
      dsimp [s₁]; field_simp [hrbar_neg.ne]
    simp only [mul_zero, sub_zero] at hdiff; linarith [hgt s₁ hs₁_ge]
  choose ti hti_ge hti using hsub; let Δ : ℝ := 1 + ∑ i : Fin S, ti i
  have hΔ_ge : 1 ≤ Δ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hti_ge i)
  refine ⟨Δ, hΔ_ge, x, hx.restrict_Icc (zero_le_one.trans hΔ_ge),
    (hx_stage Δ (zero_le_one.trans hΔ_ge)).1, fun i ↦ hti i Δ (by
      dsimp [Δ]; linarith [Finset.single_le_sum (fun j _ ↦ hti_ge j) (Finset.mem_univ i)])⟩

/-- **Constructive global existence of stage-switched closed-loop DAE solutions**:
under polynomial tangency `polyLieDeriv (Fctrl k) (G r) = 0`, decomposition of `Fctrl k` with
`addFeedbackPoly Fsub (U k)` and `Hpair` on `daeManifold G`, strict negativity of `nbrDotV` on
`stageSlice ... k`, and compact subsystem ROAs at stage `0`, every `z₀ ∈ stageSet ... k₀` admits
a global stage-switched closed-loop trajectory `IsStageSwitchedFrom Fctrl idx G V eps k₀ z₀ z`. -/
theorem exists_switched_closedLoop_sol
    (htang : ∀ k : ℕ, ∀ r : Fin q, polyLieDeriv (Fctrl k) (G r) = 0)
    (hdecomp : ∀ k : ℕ, ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename
      (idx i) (addFeedbackPoly Fsub (U k) i a) + fullInteractionPoly idx Hpair i a) =
      MvPolynomial.eval z.ofLp (Fctrl k (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k)
    (hdot : ∀ k : ℕ, ∀ i : Fin S, ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i) < 0)
    (hcomp_roa : ∀ i : Fin S,
      IsCompact (roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i 0)))
    {k₀ : ℕ} {z₀ : EuclideanSpace ℝ (Fin m)} (hz₀ : z₀ ∈ stageSet idx G V eps k₀) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin m), IsStageSwitchedFrom Fctrl idx G V eps k₀ z₀ z := by
  classical
  choose Δfn hΔ_ge segfn hseg_sol hseg_next using fun (n : ℕ)
      (y : {w : EuclideanSpace ℝ (Fin m) // w ∈ stageSet idx G V eps (k₀ + n)}) ↦
    exists_single_step_entry_stageSet (k₀ + n) (htang (k₀ + n)) (hdecomp (k₀ + n)) hGsub
      hcover (fun i ↦ heps_step i (k₀ + n)) (hdot (k₀ + n))
      (fun i ↦ roaSet_compact_stage heps_step hcomp_roa i (k₀ + n)) y.2
  let state : (n : ℕ) → {w : EuclideanSpace ℝ (Fin m) // w ∈ stageSet idx G V eps (k₀ + n)} :=
    Nat.rec ⟨z₀, hz₀⟩ fun n st ↦ ⟨segfn n st (Δfn n st), hseg_next n st⟩
  let τ : ℕ → ℝ := Nat.rec 0 fun n t ↦ t + Δfn n (state n)
  have hτ_succ : ∀ n : ℕ, τ (n + 1) = τ n + Δfn n (state n) := fun _ ↦ rfl
  have hτ_strict : StrictMono τ :=
    strictMono_nat_of_lt_succ fun n ↦ by rw [hτ_succ]; linarith [hΔ_ge n (state n)]
  have hτ_mono : Monotone τ := hτ_strict.monotone
  have hτ_ge_nat : ∀ n : ℕ, (n : ℝ) ≤ τ n :=
    Nat.rec (by simp [τ]) fun n _ ↦ by rw [hτ_succ, Nat.cast_succ]; linarith [hΔ_ge n (state n)]
  have hex_lt : ∀ t : ℝ, ∃ n : ℕ, t < τ (n + 1) := fun t ↦
    ⟨⌈max t 0⌉₊, (le_max_left t 0).trans_lt <| (Nat.le_ceil _).trans_lt <|
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self ⌈max t 0⌉₊) (hτ_ge_nat (⌈max t 0⌉₊ + 1))⟩
  let idxOf (t : ℝ) : ℕ := Nat.find (hex_lt t)
  have hidx_eq : ∀ n : ℕ, ∀ t : ℝ, τ n ≤ t → t < τ (n + 1) → idxOf t = n := fun n t _ hlt ↦
    le_antisymm (Nat.find_min' (hex_lt t) hlt)
      (by by_contra hnot; linarith [hτ_mono (not_le.mp hnot), Nat.find_spec (hex_lt t)])
  let z := fun t : ℝ ↦ segfn (idxOf t) (state (idxOf t)) (t - τ (idxOf t))
  have hz_at_tau : ∀ n : ℕ, z (τ n) = (state n).1 := fun n ↦ by
    dsimp [z]; rw [hidx_eq n (τ n) le_rfl (hτ_strict (Nat.lt_succ_self n)), sub_self,
      (hseg_sol n (state n)).apply_zero]
  refine ⟨z, τ, rfl, hτ_mono, tendsto_atTop_mono hτ_ge_nat tendsto_natCast_atTop_atTop,
    by rw [show (0 : ℝ) = τ 0 from rfl, hz_at_tau 0]; rfl, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hΔeq : τ (n + 1) - τ n = Δfn n (state n) := by change τ n + Δfn n (state n) - τ n = _; ring
    rw [hz_at_tau n, hΔeq]; refine (hseg_sol n (state n)).congr fun s hs ↦ ?_
    rcases hs.2.eq_or_lt with htop | hlt
    · rw [← hΔeq] at htop; rw [htop, add_sub_cancel, hz_at_tau (n + 1), hΔeq]
    · dsimp [z]; rw [hidx_eq n (τ n + s) (by linarith [hs.1]) (by linarith), add_sub_cancel_left]
  · rw [hz_at_tau (n + 1)]; exact (state (n + 1)).2

/-- Stage-`0` global existence specialization of `exists_switched_closedLoop_sol`. -/
theorem exists_switched_closedLoop_sol_zero
    (htang : ∀ k : ℕ, ∀ r : Fin q, polyLieDeriv (Fctrl k) (G r) = 0)
    (hdecomp : ∀ k : ℕ, ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename
      (idx i) (addFeedbackPoly Fsub (U k) i a) + fullInteractionPoly idx Hpair i a) =
      MvPolynomial.eval z.ofLp (Fctrl k (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k)
    (hdot : ∀ k : ℕ, ∀ i : Fin S, ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub (addFeedbackPoly Fsub (U k)) Hpair V i) < 0)
    (hcomp_roa : ∀ i : Fin S,
      IsCompact (roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i 0)))
    {z₀ : EuclideanSpace ℝ (Fin m)} (hz₀ : z₀ ∈ stageSet idx G V eps 0) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin m), IsStageSwitchedODESol Fctrl idx G V eps z₀ z :=
  exists_switched_closedLoop_sol htang hdecomp hGsub hcover heps_step hdot hcomp_roa hz₀

end SwitchedTheorems

end StageSwitchedClosedLoop

/-! ## 6. Concrete Active-Control 2-Subsystem Overlapping Witness -/

section ActiveControlWitness

/-- Destabilized subsystem vector fields `Fsub_pert` for the overlapping circle DAE. -/
noncomputable def overlapCirclePerturbedFsub (i : Fin 2) (a : Fin (overlapCircleMSub i)) :
    MvPolynomial (Fin (overlapCircleMSub i)) ℝ :=
  if i = 0 then if a = 0 then -X 0 + X 0 * X 1 + 4 * X 0 * (1 - X 1) ^ 2
    else -X 0 ^ 2 - 4 * X 0 ^ 2 * (X 1 - 1)
  else if a = 0 then -X 0 + 4 * X 0 * (1 - X 0 ^ 2) else -X 1

/-- Destabilized global polynomial vector field for the overlapping circle DAE, tangent to
`overlapCircleG`. -/
noncomputable def overlapCirclePerturbedF : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![-X 0 + X 0 * X 1 + 4 * X 0 * (1 - X 1) ^ 2 + C (1 / 4) * (1 - X 1) * X 0 * X 2 ^ 2,
    -X 0 ^ 2 - 4 * X 0 ^ 2 * (X 1 - 1) + C (1 / 4) * X 0 ^ 2 * X 2 ^ 2, -X 2]

/-- Local stabilizing polynomial feedback `U_i` canceling the destabilizing perturbation on the
circle DAE. -/
noncomputable def overlapCircleActiveU (i : Fin 2) (a : Fin (overlapCircleMSub i)) :
    MvPolynomial (Fin (overlapCircleMSub i)) ℝ :=
  if i = 0 then if a = 0 then -(4 * X 0 * (1 - X 1) ^ 2) else 4 * X 0 ^ 2 * (X 1 - 1)
  else if a = 0 then -(4 * X 0 * (1 - X 0 ^ 2)) else 0

/-- Active-boundary witness state `(√3 / 2, 1 / 2, 0)` on `overlapCircleG = 0`. -/
noncomputable def overlapCircleActiveZ : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![Real.sqrt 3 / 2, 1 / 2, 0]

private lemma overlapCircleIdx_apply (i a : Fin 2) :
    overlapCircleIdx i a = if a = 0 then 0 else if i = 0 then 1 else 2 := rfl
private lemma overlapCircleG_eq : overlapCircleG = fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 2 * X 1 := rfl
private lemma overlapCircleGsub_apply (i : Fin 2) (r : Fin (overlapCirclePSub i)) :
    overlapCircleGsub i r = if i = 0 then X 0 ^ 2 + X 1 ^ 2 - 2 * X 1 else 0 := rfl
private lemma overlapCircleF_eq : overlapCircleF =
    ![-X 0 + X 0 * X 1 + C (1 / 4) * (1 - X 1) * X 0 * X 2 ^ 2,
      -X 0 ^ 2 + C (1 / 4) * X 0 ^ 2 * X 2 ^ 2, -X 2] := rfl
private lemma overlapCircleFsub_eq : overlapCircleFsub = fun i a ↦ if i = 0 then
    if a = 0 then -X 0 + X 0 * X 1 else -X 0 ^ 2 else if a = 0 then -X 0 else -X 1 := rfl
private lemma overlapCircleHpair_eq : overlapCircleHpair = fun i j a ↦
  if i = 0 ∧ j = 1 then if a = 0 then C (1 / 4) * (1 - X (Sum.inl 1)) * X (Sum.inl 0) *
    X (Sum.inr 1) ^ 2 else C (1 / 4) * X (Sum.inl 0) ^ 2 * X (Sum.inr 1) ^ 2
  else if i = 1 ∧ j = 0 then if a = 0 then X (Sum.inl 0) * X (Sum.inr 1) + C (1 / 4) *
    (1 - X (Sum.inr 1)) * X (Sum.inl 0) * X (Sum.inl 1) ^ 2 else 0 else 0 := rfl
private lemma overlapCircleV_eq : overlapCircleV = fun _ ↦ X 0 ^ 2 + X 1 ^ 2 := rfl
private lemma overlapCircleEps_eq : overlapCircleEps = fun _ k ↦ (1 / 2 : ℝ) ^ k := rfl

private lemma overlapCircle_mem_nbrSet' (i j : Fin 2) : j ∈ nbrSet overlapCircleHpair i := by
  let z0 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let z1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  fin_cases i <;> fin_cases j
  · exact mem_nbrSet_self overlapCircleHpair 0
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z0, z1, 0, by simp [overlapCircleHpair_eq, z0, z1]⟩)
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z0, z1, 0, by simp [overlapCircleHpair_eq, z0, z1]⟩)
  · exact mem_nbrSet_self overlapCircleHpair 1

private lemma overlapCircle_sum_nbr' {α : Type*} [AddCommMonoid α] (i : Fin 2)
    (g : (j : Fin 2) → j ∈ nbrSet overlapCircleHpair i → α) :
    (∑ j : ↥(nbrSet overlapCircleHpair i), g j.1 j.2) =
      g 0 (overlapCircle_mem_nbrSet' i 0) + g 1 (overlapCircle_mem_nbrSet' i 1) := by
  rw [Fintype.sum_equiv ⟨Subtype.val, fun j ↦ ⟨j, overlapCircle_mem_nbrSet' i j⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩ (fun j ↦ g j.1 j.2) (fun j ↦ g j (overlapCircle_mem_nbrSet' i j)) (fun _ ↦ rfl),
    Fin.sum_univ_two]

private lemma pderiv_overlapCircleV' (i a : Fin 2) : pderiv a (overlapCircleV i) = 2 * X a := by
  rw [overlapCircleV_eq]; fin_cases a <;> simp [pderiv_X]

private lemma polyLieDeriv_overlapCircleG_eq_zero {F : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (h : (2 * X 0) * F 0 + (2 * (X 1 - 1)) * F 1 = 0) (r : Fin 1) :
    polyLieDeriv F (overlapCircleG r) = 0 := by
  rw [polyLieDeriv_def, overlapCircleG_eq, Fin.sum_univ_three,
    show (X 0 ^ 2 + X 1 ^ 2 - 2 * X 1 : MvPolynomial (Fin 3) ℝ) =
      X 0 ^ 2 + X 1 ^ 2 - C (2 : ℝ) * X 1 by simp [map_ofNat]]
  rw [show pderiv (0 : Fin 3) (X 0 ^ 2 + X 1 ^ 2 - C (2 : ℝ) * X 1) = 2 * X 0 by simp [pderiv_X],
    show pderiv (1 : Fin 3) (X 0 ^ 2 + X 1 ^ 2 - C (2 : ℝ) * X 1) = 2 * (X 1 - 1) by
      simp only [Fin.isValue, map_sub, map_add, Derivation.leibniz_pow, Nat.add_one_sub_one,
        pow_one, pderiv_X, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul,
        mul_zero, Pi.single_eq_same, mul_one, nsmul_eq_mul, Nat.cast_ofNat, zero_add,
        Derivation.leibniz, derivation_C, add_zero]
      rw [show (C (2 : ℝ) : MvPolynomial (Fin 3) ℝ) = 2 from map_ofNat C 2]; ring,
    show pderiv (2 : Fin 3) (X 0 ^ 2 + X 1 ^ 2 - C (2 : ℝ) * X 1) = 0 by simp [pderiv_X],
    zero_mul, add_zero]
  exact h

/-- On `daeManifold overlapCircleG`, `overlapCirclePerturbedF` decomposes into
`overlapCirclePerturbedFsub` plus `overlapCircleHpair`. -/
theorem overlapCirclePerturbed_hdecomp (z : EuclideanSpace ℝ (Fin 3))
    (hz : z ∈ daeManifold overlapCircleG) (i : Fin 2) (a : Fin (overlapCircleMSub i)) :
    MvPolynomial.eval z.ofLp (MvPolynomial.rename (overlapCircleIdx i) (overlapCirclePerturbedFsub i
      a) + fullInteractionPoly overlapCircleIdx overlapCircleHpair i a) =
      MvPolynomial.eval z.ofLp (overlapCirclePerturbedF (overlapCircleIdx i a)) := by
  have hg0 : z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 - 2 * z.ofLp 1 = 0 := by
    simpa only [overlapCircleG_eq, map_sub, map_add, map_pow, map_mul, map_ofNat, eval_X] using
      mem_daeManifold_iff_eval.mp hz 0
  rw [map_add, MvPolynomial.eval_rename, eval_fullInteractionPoly]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals simp [overlapCirclePerturbedFsub, overlapCirclePerturbedF, overlapCircleHpair_eq,
      overlapCircleIdx_apply, Fin.sum_univ_two]
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton]
      simp only [overlapCirclePerturbedFsub, overlapCirclePerturbedF, overlapCircleHpair_eq,
        overlapCircleIdx_apply, subProj_ofLp, one_ne_zero, false_and, ↓reduceIte, and_self,
        Function.comp_apply, map_add, map_neg, map_mul, map_sub, map_one, map_ofNat, map_pow,
        eval_X, eval_C, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      linear_combination (-4 * z.ofLp 0) * hg0
    · simp [overlapCirclePerturbedFsub, overlapCirclePerturbedF, overlapCircleHpair_eq,
        overlapCircleIdx_apply]

/-- Exact polynomial tangency of `overlapCirclePerturbedF` to `overlapCircleG`. -/
theorem overlapCirclePerturbed_tangent (r : Fin 1) :
    polyLieDeriv overlapCirclePerturbedF (overlapCircleG r) = 0 :=
  polyLieDeriv_overlapCircleG_eq_zero (by
    simp only [overlapCirclePerturbedF, Matrix.cons_val_zero, Matrix.cons_val_one]; ring) r

/-- Subsystem `0` belongs to `activeControlSet ... 0` for the perturbed circle DAE, witnessed at
`(√3 / 2, 1 / 2, 0)`. -/
theorem overlapCircle_zero_mem_activeControlSet :
    (0 : Fin 2) ∈ activeControlSet overlapCircleMSub overlapCirclePerturbedFsub overlapCircleGsub
      overlapCircleHpair overlapCircleV overlapCircleEps 0 := by
  let w := nbrProj (Hpair := overlapCircleHpair) overlapCircleIdx 0 overlapCircleActiveZ
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz0 : overlapCircleActiveZ.ofLp 0 = Real.sqrt 3 / 2 := rfl
  have hz1 : overlapCircleActiveZ.ofLp 1 = 1 / 2 := rfl
  have hz2 : overlapCircleActiveZ.ofLp 2 = 0 := rfl
  refine ⟨w, mem_controlBoundary_iff.mpr ⟨?_, fun j hj ↦ ?_, fun j ↦
      mem_daeManifold_iff_eval.mpr fun r ↦ ?_⟩, ?_⟩
  · simp only [w, nbrBlock_nbrProj, overlapCircleV_eq, overlapCircleEps_eq, overlapCircleIdx_apply,
      subProj_ofLp, map_add, map_pow, eval_X, ↓reduceIte, one_ne_zero, pow_zero]
    rw [hz0, hz1]; nlinarith [hsq]
  · rcases j with ⟨j, hjN⟩; have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
    subst hj1; simp only [w, nbrBlock_nbrProj, overlapCircleV_eq, overlapCircleEps_eq,
      overlapCircleIdx_apply, subProj_ofLp, map_add, map_pow, eval_X, ↓reduceIte, one_ne_zero,
      pow_zero]; rw [hz0, hz2]; nlinarith [hsq]
  · rcases j with ⟨j, hjN⟩; obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [w, nbrBlock_nbrProj, overlapCircleGsub_apply, overlapCircleIdx_apply, subProj_ofLp,
        map_sub, map_add, map_pow, map_mul, map_ofNat, eval_X, ↓reduceIte, one_ne_zero]
      rw [hz0, hz1]; nlinarith [hsq]
    · exact r.elim0
  · rw [eval_nbrDotV, Fin.sum_univ_two, pderiv_overlapCircleV', pderiv_overlapCircleV',
      overlapCircle_sum_nbr' 0 (fun j hj ↦ if j = 0 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
        (nbrBlock 0 0 (mem_nbrSet_self overlapCircleHpair 0) w).ofLp (nbrBlock 0 j hj w).ofLp)
        (overlapCircleHpair 0 j 0)),
      overlapCircle_sum_nbr' 0 (fun j hj ↦ if j = 0 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
        (nbrBlock 0 0 (mem_nbrSet_self overlapCircleHpair 0) w).ofLp (nbrBlock 0 j hj w).ofLp)
        (overlapCircleHpair 0 j 1))]
    simp only [w, nbrBlock_nbrProj]; simp only [overlapCirclePerturbedFsub, overlapCircleHpair_eq,
      overlapCircleIdx_apply, subProj_ofLp, map_neg, map_add, map_sub, map_mul, map_pow, map_one,
      map_ofNat, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, one_ne_zero, and_self,
      zero_add]; rw [hz0, hz1, hz2]; nlinarith [hsq]

/-- Each local feedback `overlapCircleActiveU i` vanishes at `0`. -/
theorem overlapCircleActiveU_zero_at_zero (i : Fin 2) : evalVec (overlapCircleActiveU i) 0 = 0 := by
  ext a; fin_cases i <;> fin_cases a <;> simp [overlapCircleActiveU]

/-- Adding `overlapCircleActiveU` to `overlapCirclePerturbedFsub` recovers `overlapCircleFsub`. -/
theorem overlapCirclePerturbedFsub_add_activeU :
    addFeedbackPoly overlapCirclePerturbedFsub overlapCircleActiveU = overlapCircleFsub := by
  funext i a; obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals simp only [addFeedbackPoly_apply, overlapCirclePerturbedFsub, overlapCircleActiveU,
      overlapCircleFsub_eq, ↓reduceIte, one_ne_zero]; ring
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    all_goals simp only [addFeedbackPoly_apply, overlapCirclePerturbedFsub, overlapCircleActiveU,
      overlapCircleFsub_eq, one_ne_zero, ↓reduceIte]; ring

/-- `overlapCircleActiveU i` satisfies `controlBoundarySOSSynth` at every stage `k` with margin
`(3 / 4) * (1 / 2) ^ (k + 1)`. -/
theorem overlapCircleActiveU_controlBoundarySOSSynth (i : Fin 2) (k : ℕ) :
    controlBoundarySOSSynth overlapCircleMSub overlapCirclePerturbedFsub overlapCircleGsub
      overlapCircleHpair overlapCircleV overlapCircleEps i k (overlapCircleActiveU i)
      ((3 / 4 : ℝ) * (1 / 2) ^ (k + 1)) :=
  controlBoundarySOSSynth_of_stageSliceSOSSynth (by
    rw [overlapCircleEps_eq]; exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
      (Nat.lt_succ_self k)).le) (by
    rw [stageSliceSOSSynth_iff, nbrDotV_congr_Fsub_self (Fsub₂ := overlapCircleFsub) (by
      rw [Function.update_self]; funext a
      rw [← addFeedbackPoly_apply, overlapCirclePerturbedFsub_add_activeU])]
    exact overlapCircle_stageSliceSOSSynth i k)

/-- `overlapCircleActiveU i` is a valid local boundary control at every stage `k`. -/
theorem overlapCircleActiveU_isLocalControlOnBoundary (i : Fin 2) (k : ℕ) :
    IsLocalControlOnBoundary overlapCircleMSub overlapCirclePerturbedFsub overlapCircleGsub
      overlapCircleHpair overlapCircleV overlapCircleEps i k (overlapCircleActiveU i) := ⟨
  overlapCircleActiveU_zero_at_zero i, fun _ hw ↦ controlBoundary_neg_of_sos (by positivity)
    (overlapCircleActiveU_controlBoundarySOSSynth i k) hw⟩

/-- Exact polynomial tangency of the closed-loop field `overlapCircleF` to `overlapCircleG`. -/
theorem overlapCircle_closedLoop_tangent (r : Fin 1) :
    polyLieDeriv overlapCircleF (overlapCircleG r) = 0 := polyLieDeriv_overlapCircleG_eq_zero
  (by rw [overlapCircleF_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring) r

private lemma overlapCircle_closedLoop_dot_neg (k : ℕ) (i : Fin 2)
    (w : EuclideanSpace ℝ (Fin (mBar overlapCircleMSub overlapCircleHpair i))) (hw : w ∈ stageSlice
      overlapCircleMSub overlapCircleGsub overlapCircleHpair overlapCircleV overlapCircleEps i k) :
    MvPolynomial.eval w.ofLp (nbrDotV overlapCircleMSub (addFeedbackPoly overlapCirclePerturbedFsub
      overlapCircleActiveU) overlapCircleHpair overlapCircleV i) < 0 := by
  rw [overlapCirclePerturbedFsub_add_activeU]; exact stageSlice_neg_of_sos (by positivity)
    (overlapCircle_stageSliceSOSSynth i k) hw

private lemma overlapCircle_Gsub (z : EuclideanSpace ℝ (Fin 3))
    (hz : z ∈ daeManifold overlapCircleG) (i : Fin 2) :
    subProj (overlapCircleIdx i) z ∈ daeManifold (overlapCircleGsub i) :=
  mem_daeManifold_iff_eval.mpr fun r ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simpa only [overlapCircleG_eq, overlapCircleGsub_apply, overlapCircleIdx_apply, subProj_ofLp,
        map_sub, map_add, map_pow, map_mul, map_ofNat, eval_X, ↓reduceIte, one_ne_zero] using
        mem_daeManifold_iff_eval.mp hz 0
    · exact r.elim0

private lemma overlapCircle_cover (a : Fin 3) : ∃ i : Fin 2, ∃ b : Fin (overlapCircleMSub i),
    overlapCircleIdx i b = a := by fin_cases a; exacts [⟨0, 0, rfl⟩, ⟨0, 1, rfl⟩, ⟨1, 1, rfl⟩]

private lemma overlapCircle_comp_roa (i : Fin 2) : IsCompact (roaSet (overlapCircleGsub i)
    (fun w ↦ MvPolynomial.eval w.ofLp (overlapCircleV i)) (overlapCircleEps i 0)) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) ((isClosed_daeManifold _).inter
    (isClosed_Iic.preimage (continuous_eval_poly _))) fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ zero_le_one
    have h2 : MvPolynomial.eval w.ofLp (overlapCircleV i) ≤ 1 := by
      simpa only [overlapCircleEps_eq, pow_zero] using hw.2
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa only [overlapCircleV_eq,
      map_add, map_pow, eval_X, Real.norm_eq_abs, sq_abs] using h2

/-- Global stage-switched closed-loop DAE solution existence from every state in `stageSet ... 0`
for the perturbed overlapping circle DAE under `overlapCircleActiveU`. -/
theorem overlapCircle_closedLoop_exists_switched_sol {z₀ : EuclideanSpace ℝ (Fin 3)}
    (hz₀ : z₀ ∈ stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps 0) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin 3), IsStageSwitchedODESol (fun _ ↦ overlapCircleF)
      overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps z₀ z :=
  exists_switched_closedLoop_sol_zero (eps := overlapCircleEps)
    (fun _ ↦ overlapCircle_closedLoop_tangent) (fun _ z hz i a ↦ by
      rw [overlapCirclePerturbedFsub_add_activeU]; exact overlapCircle_hdecomp z hz i a)
    overlapCircle_Gsub overlapCircle_cover (fun _ k ↦ by
      rw [overlapCircleEps_eq]; exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.lt_succ_self k)).le)
    overlapCircle_closedLoop_dot_neg overlapCircle_comp_roa hz₀

/-- Closed-loop stage-switched asymptotic stability and convergence `z t → 0` for the perturbed
overlapping circle DAE stabilized by `overlapCircleActiveU`. -/
theorem overlapCircle_closedLoop_asympStable :
    (∀ ε > (0 : ℝ), ∃ k₀ : ℕ, ∃ δ > (0 : ℝ), ∀ z₀ ∈ daeManifold overlapCircleG, dist z₀ 0 < δ →
      z₀ ∈ stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps k₀ ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3), IsStageSwitchedFrom (fun _ ↦ overlapCircleF)
        overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps k₀ z₀ z →
        (∀ t, 0 ≤ t → dist (z t) 0 < ε) ∧ Tendsto z atTop (𝓝 0)) ∧
    (∃ δ₀ > (0 : ℝ), ∀ z₀ ∈ daeManifold overlapCircleG, dist z₀ 0 < δ₀ →
      z₀ ∈ stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps 0) ∧
    (∀ z₀ ∈ stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps 0,
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 3), IsStageSwitchedODESol (fun _ ↦ overlapCircleF)
        overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps z₀ z →
        (∀ t, 0 ≤ t → z t ∈ stageSet overlapCircleIdx overlapCircleG overlapCircleV
          overlapCircleEps 0) ∧ Tendsto z atTop (𝓝 0)) :=
  switched_closedLoop_asympStable (Fsub := overlapCirclePerturbedFsub) (Gsub := overlapCircleGsub)
    (Hpair := overlapCircleHpair) (V := overlapCircleV) (eps := overlapCircleEps)
    (U := fun _ ↦ overlapCircleActiveU) (fun _ z hz i a ↦ by
      rw [overlapCirclePerturbedFsub_add_activeU]; exact overlapCircle_hdecomp z hz i a)
    overlapCircle_Gsub overlapCircle_cover (fun _ ↦ by simp [overlapCircleV_eq])
    (fun i w _ hw ↦ by
      have hnorm := sq_pos_of_pos (norm_pos_iff.mpr hw)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm; simpa only
        [overlapCircleV_eq, map_add, map_pow, eval_X, Real.norm_eq_abs, sq_abs] using hnorm)
    (fun i ↦ strictAnti_nat_of_succ_lt (f := overlapCircleEps i) fun k ↦ by
      rw [overlapCircleEps_eq]; exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.lt_succ_self k))
    (fun _ ↦ by
      rw [overlapCircleEps_eq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num))
    overlapCircle_closedLoop_dot_neg overlapCircle_comp_roa

end ActiveControlWitness

end Papers.arxiv_1503_07541
