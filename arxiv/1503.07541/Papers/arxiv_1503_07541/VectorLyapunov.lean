module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "Stability and
   Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods",
   arXiv:1503.07541v1, https://arxiv.org/abs/1503.07541. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_07541.PolyDAE
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Vector Lyapunov Stability and Distributed SOS Certification

Formalization of Sections III–IV and Appendix A of `ecc_v8.tex` (`arXiv:1503.07541v1`):
overlapping subsystem decompositions for polynomial DAEs, stagewise vector Lyapunov stability
and residual-set attraction (Lemma 1 and Appendix A), and distributed SOS relaxation with Putinar
completeness under standard Lean axioms.

## Main declarations

1. **Overlapping subsystems (`OverlappingSubsystems`)**: `subProjCLM`, `subProj`, `nbrSet`,
   `mem_nbrSet_iff`, `Hpair_eq_zero_of_not_mem_nbrSet`, `mBar`, `nbrCoordEquiv`, `nbrBlock`,
   `nbrProj`, `liftSubPoly`, `liftPairPoly`, `fullInteractionPoly`, `nbrInteractionPoly`,
   `nbrDynamicsPoly`, `nbrDotV`, `hasDerivWithinAt_eval_subProj_of_localODESol`,
   `hasDerivWithinAt_eval_subProj_of_globalODESol`.
2. **Stage domains & Lemma 1 (`StageDomainsAndLemma1`)**: `isolatedROA`, `stageSlice`, `stageSet`,
   `globalDomain`, `limitResidualSet`, `isCompact_stageSlice`, `isCompact_stageSet`,
   `tendsto_zero_iff_forall_lyap_tendsto_zero`, `stageSet_isForwardInvariantOn_local`,
   `stageSet_isForwardInvariantOn`, `exists_entryTime_stageSet`,
   `setAsympStable_of_vectorLyapunov_tendsto_limit`, `asympStableOn_of_vectorLyapunov`.
3. **Distributed SOS & witness (`SOSRelaxation`, `OverlappingWitness`)**: `stageSliceSOSSynth`,
   `stageSlice_le_neg_of_sos`, `stageSlice_neg_of_sos`, `stageSliceSOSSynth_mono_nextEps`,
   `stageSliceQuadGen`, `forall_eval_nonneg_stageSliceQuadGen_iff`,
   `stageSliceSOSSynth_of_mem_finQuadraticModule`,
   `exists_sos_of_stageSlice_neg_of_compact_witness`, `exists_sos_of_stageSlice_neg`,
   `overlapCircle_stageSliceSOSSynth`, `overlapCircle_asympStableOn`.

## Source correspondence and formalization notes

Corresponds to Eq. (9), Eq. (12), Eq. (15), Eq. (16), Eq. (17b), Eq. (18), Lemma 1, Appendix A,
Eq. (19), and Eq. (20) in `ecc_v8.tex` (`arXiv:1503.07541v1`). For Lemma 1 and Appendix A,
standing hypotheses are made explicit: compactness of $S^0$ and $\mathcal{D}_i^k$, strict
monotonicity of $\{\epsilon_i^k\}_k$, and $\epsilon_i^k \to \epsilon_i^*$ (with set stability to
$S^*$ when $\epsilon_i^* \ne 0$). In Eq. (19), strict negativity on $\mathcal{D}_i^k$ requires
margin $\eta > 0$.
-/

@[expose] public section

open Filter Metric MvPolynomial Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1503_07541

/-! ## 1. Overlapping Subsystem Projections, Neighbor Sets, and Lifted Dynamics -/

section OverlappingSubsystems

/-- Continuous linear projection extracting subsystem coordinates along `ι : Fin n ↪ Fin m`. -/
noncomputable def subProjCLM {m n : ℕ} (ι : Fin n ↪ Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin n ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι k))

/-- Coordinate projection of `z : EuclideanSpace ℝ (Fin m)` onto subsystem `ι : Fin n ↪ Fin m`. -/
noncomputable def subProj {m n : ℕ} (ι : Fin n ↪ Fin m) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ z.ofLp (ι k))
theorem subProj_def {m n : ℕ} (ι : Fin n ↪ Fin m) (z : EuclideanSpace ℝ (Fin m)) :
    subProj ι z = (EuclideanSpace.equiv (Fin n) ℝ).symm (fun k ↦ z.ofLp (ι k)) := rfl
@[simp, grind =] theorem subProj_apply {m n : ℕ} (ι : Fin n ↪ Fin m)
    (z : EuclideanSpace ℝ (Fin m)) (k : Fin n) : subProj ι z k = z (ι k) := rfl
@[simp, grind =] theorem subProj_ofLp {m n : ℕ} (ι : Fin n ↪ Fin m)
    (z : EuclideanSpace ℝ (Fin m)) : (subProj ι z).ofLp = fun k ↦ z.ofLp (ι k) := rfl
@[simp, grind =] theorem subProjCLM_apply {m n : ℕ} (ι : Fin n ↪ Fin m)
    (z : EuclideanSpace ℝ (Fin m)) : subProjCLM ι z = subProj ι z := rfl
@[simp, grind =] theorem subProj_zero {m n : ℕ} (ι : Fin n ↪ Fin m) :
    subProj ι 0 = 0 := by ext k; simp
theorem continuous_subProj {m n : ℕ} (ι : Fin n ↪ Fin m) : Continuous (subProj ι) :=
  (subProjCLM ι).continuous
theorem hasFDerivAt_subProj {m n : ℕ} (ι : Fin n ↪ Fin m) (z : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (subProj ι) (subProjCLM ι) z := (subProjCLM ι).hasFDerivAt

/-- Neighbor set of subsystem `i`, consisting of `i` and all `j` with `Hpair i j ≠ 0`. -/
noncomputable def nbrSet {S : ℕ} {mSub : Fin S → ℕ}
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) : Finset (Fin S) :=
  let _ := Classical.propDecidable; insert i (Finset.univ.filter fun j ↦ Hpair i j ≠ 0)
theorem nbrSet_def {S : ℕ} {mSub : Fin S → ℕ}
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) : nbrSet Hpair i =
      let _ := Classical.propDecidable; insert i (Finset.univ.filter fun j ↦ Hpair i j ≠ 0) := rfl
@[simp] theorem mem_nbrSet_self {S : ℕ} {mSub : Fin S → ℕ}
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) : i ∈ nbrSet Hpair i := by simp [nbrSet]

/-- Total dimension $\bar{m}_i = \sum_{j \in \mathcal{N}_i} m_j$ of the neighbor space for `i`. -/
noncomputable def mBar {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) : ℕ := ∑ j ∈ nbrSet Hpair i, mSub j
/-- Canonical coordinate equivalence `((j : nbrSet) × Fin (mSub j)) ≃ Fin (mBar mSub Hpair i)`. -/
noncomputable def nbrCoordEquiv {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) : ((j : ↥(nbrSet Hpair i)) × Fin (mSub j.1)) ≃ Fin (mBar mSub Hpair i) :=
  Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach, Finset.sum_attach (nbrSet Hpair i) mSub]; rfl
/-- Extract the `j`-th subsystem block (`j ∈ nbrSet Hpair i`) from a neighbor vector `w`. -/
noncomputable def nbrBlock {S : ℕ} {mSub : Fin S → ℕ}
    {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
    (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) : EuclideanSpace ℝ (Fin (mSub j)) :=
  (EuclideanSpace.equiv (Fin (mSub j)) ℝ).symm
    (fun a ↦ w.ofLp (nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩))
/-- Project `z : EuclideanSpace ℝ (Fin m)` onto `EuclideanSpace ℝ (Fin (mBar mSub Hpair i))`. -/
noncomputable def nbrProj {S m : ℕ} {mSub : Fin S → ℕ}
    {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m) (i : Fin S)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) :=
  (EuclideanSpace.equiv (Fin (mBar mSub Hpair i)) ℝ).symm fun k ↦
    let p := (nbrCoordEquiv mSub Hpair i).symm k; z.ofLp (idx p.1.1 p.2)
/-- Lift a subsystem polynomial `p` into the neighbor polynomial ring for `j ∈ nbrSet Hpair i`. -/
noncomputable def liftSubPoly {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i j : Fin S) (hj : j ∈ nbrSet Hpair i) (p : MvPolynomial (Fin (mSub j)) ℝ) :
    MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  MvPolynomial.rename (fun a : Fin (mSub j) ↦ nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩) p
/-- Lift a pairwise interaction polynomial `p` into the neighbor polynomial ring. -/
noncomputable def liftPairPoly {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (p : MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ) :
    MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  MvPolynomial.rename (Sum.elim
    (fun a : Fin (mSub i) ↦ nbrCoordEquiv mSub Hpair i ⟨⟨i, mem_nbrSet_self Hpair i⟩, a⟩)
    (fun b : Fin (mSub j) ↦ nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, b⟩)) p

section HpairImplicit

variable {S m : ℕ} {mSub : Fin S → ℕ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}

theorem Hpair_eq_zero_of_not_mem_nbrSet {i j : Fin S} (hj : j ∉ nbrSet Hpair i) :
    Hpair i j = 0 := by by_contra hne; exact hj (by simp [nbrSet, hne])

/-- Semantic characterization of `nbrSet Hpair i`. -/
theorem mem_nbrSet_iff {i j : Fin S} : j ∈ nbrSet Hpair i ↔ j = i ∨
    ∃ (z_i : EuclideanSpace ℝ (Fin (mSub i))) (z_j : EuclideanSpace ℝ (Fin (mSub j)))
      (a : Fin (mSub i)), MvPolynomial.eval (Sum.elim z_i.ofLp z_j.ofLp) (Hpair i j a) ≠ 0 := by
  rw [nbrSet_def]; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr_right ⟨fun hne ↦ ?_, fun ⟨_, _, _, hev⟩ heq ↦ hev (by simp [heq])⟩
  have ⟨a, ha⟩ : ∃ a, Hpair i j a ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  have ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (Hpair i j a) ≠ 0 := by
    by_contra h; push Not at h; exact ha (MvPolynomial.funext h)
  refine ⟨(EuclideanSpace.equiv (Fin (mSub i)) ℝ).symm (fun k ↦ x (Sum.inl k)),
    (EuclideanSpace.equiv (Fin (mSub j)) ℝ).symm (fun k ↦ x (Sum.inr k)), a, ?_⟩
  rwa [show Sum.elim ((EuclideanSpace.equiv (Fin (mSub i)) ℝ).symm (fun k ↦ x (Sum.inl k))).ofLp
    ((EuclideanSpace.equiv (Fin (mSub j)) ℝ).symm (fun k ↦ x (Sum.inr k))).ofLp = x from
    funext fun s ↦ by cases s <;> rfl]

theorem nbrBlock_def (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) : nbrBlock i j hj w =
      (EuclideanSpace.equiv (Fin (mSub j)) ℝ).symm
        (fun a ↦ w.ofLp (nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩)) := rfl
@[simp, grind =] theorem nbrBlock_apply (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) (a : Fin (mSub j)) :
    nbrBlock i j hj w a = w (nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩) := rfl
@[simp, grind =] theorem nbrBlock_ofLp (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :
    (nbrBlock i j hj w).ofLp = fun a ↦ w.ofLp (nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩) := rfl
@[simp, grind =] theorem nbrBlock_zero (i j : Fin S) (hj : j ∈ nbrSet Hpair i) :
    nbrBlock (Hpair := Hpair) i j hj 0 = 0 := by ext a; simp
theorem continuous_nbrBlock (i j : Fin S) (hj : j ∈ nbrSet Hpair i) :
    Continuous (nbrBlock (Hpair := Hpair) i j hj) :=
  (EuclideanSpace.equiv (Fin (mSub j)) ℝ).symm.continuous.comp <| continuous_pi fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩)).continuous
theorem nbrProj_def (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m) (i : Fin S)
    (z : EuclideanSpace ℝ (Fin m)) : nbrProj (Hpair := Hpair) idx i z =
      (EuclideanSpace.equiv (Fin (mBar mSub Hpair i)) ℝ).symm fun k ↦
        let p := (nbrCoordEquiv mSub Hpair i).symm k; z.ofLp (idx p.1.1 p.2) := rfl
@[simp, grind =] theorem nbrProj_apply (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m) (i : Fin S)
    (z : EuclideanSpace ℝ (Fin m)) (k : Fin (mBar mSub Hpair i)) :
    nbrProj (Hpair := Hpair) idx i z k =
      let p := (nbrCoordEquiv mSub Hpair i).symm k; z (idx p.1.1 p.2) := rfl
@[simp, grind =] theorem nbrBlock_nbrProj (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m) {i j : Fin S}
    (hj : j ∈ nbrSet Hpair i) (z : EuclideanSpace ℝ (Fin m)) :
    nbrBlock i j hj (nbrProj (Hpair := Hpair) idx i z) = subProj (idx j) z := by
  ext a; rw [nbrBlock_apply, nbrProj_apply, Equiv.symm_apply_apply, subProj_apply]
@[simp, grind =] theorem nbrProj_zero (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m) (i : Fin S) :
    nbrProj (Hpair := Hpair) idx i 0 = 0 := by ext k; simp
@[simp, grind =] theorem eval_liftSubPoly (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (p : MvPolynomial (Fin (mSub j)) ℝ) (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :
    MvPolynomial.eval w.ofLp (liftSubPoly mSub Hpair i j hj p) =
      MvPolynomial.eval (nbrBlock i j hj w).ofLp p := by
  rw [liftSubPoly, MvPolynomial.eval_rename]; rfl
@[simp, grind =] theorem eval_liftPairPoly (i j : Fin S) (hj : j ∈ nbrSet Hpair i)
    (p : MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :
    MvPolynomial.eval w.ofLp (liftPairPoly mSub Hpair i j hj p) = MvPolynomial.eval
      (Sum.elim (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (nbrBlock i j hj w).ofLp) p := by
  rw [liftPairPoly, MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun s ↦ by cases s <;> rfl)

end HpairImplicit

theorem continuous_nbrProj {S m : ℕ} {mSub : Fin S → ℕ}
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m) (i : Fin S) :
    Continuous (nbrProj (Hpair := Hpair) idx i) :=
  (EuclideanSpace.equiv (Fin (mBar mSub Hpair i)) ℝ).symm.continuous.comp <| continuous_pi fun k ↦
    let p := (nbrCoordEquiv mSub Hpair i).symm k
    (EuclideanSpace.proj (𝕜 := ℝ) (idx p.1.1 p.2)).continuous

theorem liftSubPoly_def {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i j : Fin S) (hj : j ∈ nbrSet Hpair i) (p : MvPolynomial (Fin (mSub j)) ℝ) :
    liftSubPoly mSub Hpair i j hj p = MvPolynomial.rename
      (fun a : Fin (mSub j) ↦ nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, a⟩) p := rfl
theorem liftPairPoly_def {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i j : Fin S) (hj : j ∈ nbrSet Hpair i) (p : MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ) :
    liftPairPoly mSub Hpair i j hj p = MvPolynomial.rename (Sum.elim
      (fun a : Fin (mSub i) ↦ nbrCoordEquiv mSub Hpair i ⟨⟨i, mem_nbrSet_self Hpair i⟩, a⟩)
      (fun b : Fin (mSub j) ↦ nbrCoordEquiv mSub Hpair i ⟨⟨j, hj⟩, b⟩)) p := rfl

/-- Total interaction polynomial $H_{i,a}(z) = \sum_{j \ne i} H_{ij,a}(z_i, z_j)$ on `Fin m`. -/
noncomputable def fullInteractionPoly {S m : ℕ} {mSub : Fin S → ℕ}
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : MvPolynomial (Fin m) ℝ :=
  ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (idx i) (idx j)) (Hpair i j a)
theorem fullInteractionPoly_def {S m : ℕ} {mSub : Fin S → ℕ}
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : fullInteractionPoly idx Hpair i a =
      ∑ j ∈ Finset.univ.erase i, MvPolynomial.rename (Sum.elim (idx i) (idx j)) (Hpair i j a) := rfl

@[simp, grind =] theorem eval_fullInteractionPoly {S m : ℕ} {mSub : Fin S → ℕ}
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) (z : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval z.ofLp (fullInteractionPoly idx Hpair i a) = ∑ j ∈ Finset.univ.erase i,
      MvPolynomial.eval (Sum.elim (subProj (idx i) z).ofLp (subProj (idx j) z).ofLp)
        (Hpair i j a) := by
  rw [fullInteractionPoly_def, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f (Hpair i j a)) (funext fun s ↦ by cases s <;> rfl)

/-- Interaction polynomial $H_{i,a}$ lifted to the neighbor ring in `mBar mSub Hpair i` vars. -/
noncomputable def nbrInteractionPoly {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  ∑ j : ↥(nbrSet Hpair i),
    if j.1 = i then 0 else liftPairPoly mSub Hpair i j.1 j.2 (Hpair i j.1 a)
theorem nbrInteractionPoly_def {S : ℕ} (mSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : nbrInteractionPoly mSub Hpair i a = ∑ j : ↥(nbrSet Hpair i),
      if j.1 = i then 0 else liftPairPoly mSub Hpair i j.1 j.2 (Hpair i j.1 a) := rfl

@[simp, grind =] theorem eval_nbrInteractionPoly_nbrProj {S m : ℕ} {mSub : Fin S → ℕ}
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) (z : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i z).ofLp (nbrInteractionPoly mSub Hpair i a) =
      MvPolynomial.eval z.ofLp (fullInteractionPoly idx Hpair i a) := by
  classical
  rw [nbrInteractionPoly_def, eval_fullInteractionPoly, map_sum]
  let f : Fin S → ℝ := fun j ↦
    MvPolynomial.eval (Sum.elim (subProj (idx i) z).ofLp (subProj (idx j) z).ofLp) (Hpair i j a)
  calc ∑ j : ↥(nbrSet Hpair i), MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i z).ofLp
        (if j.1 = i then 0 else liftPairPoly mSub Hpair i j.1 j.2 (Hpair i j.1 a))
      = ∑ j ∈ nbrSet Hpair i, if j = i then 0 else f j := by
        rw [← Finset.sum_attach (nbrSet Hpair i) (fun j ↦ if j = i then 0 else f j)]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [f]
    _ = ∑ j ∈ (nbrSet Hpair i).erase i, f j := by
        rw [← Finset.add_sum_erase (nbrSet Hpair i) _ (mem_nbrSet_self Hpair i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hj).1 h)
    _ = ∑ j ∈ Finset.univ.erase i, f j :=
        Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) fun j hj hjn ↦ by
          simp [f, Hpair_eq_zero_of_not_mem_nbrSet fun hm ↦
            hjn (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hm⟩)]

/-- Neighbor-lifted subsystem dynamics polynomial $F_{i,a}(z_i) + H_{i,a}(z)$. -/
noncomputable def nbrDynamicsPoly {S : ℕ} (mSub : Fin S → ℕ)
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (Fsub i a) +
    nbrInteractionPoly mSub Hpair i a
theorem nbrDynamicsPoly_def {S : ℕ} (mSub : Fin S → ℕ)
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) : nbrDynamicsPoly mSub Fsub Hpair i a =
      liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (Fsub i a) +
        nbrInteractionPoly mSub Hpair i a := rfl

@[simp, grind =] theorem eval_nbrDynamicsPoly_nbrProj {S m : ℕ} {mSub : Fin S → ℕ}
    (idx : (k : Fin S) → Fin (mSub k) ↪ Fin m)
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) (a : Fin (mSub i)) (z : EuclideanSpace ℝ (Fin m)) :
    MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i z).ofLp
        (nbrDynamicsPoly mSub Fsub Hpair i a) = MvPolynomial.eval z.ofLp
      (MvPolynomial.rename (idx i) (Fsub i a) + fullInteractionPoly idx Hpair i a) := by
  rw [nbrDynamicsPoly_def, map_add, eval_liftSubPoly, nbrBlock_nbrProj,
    eval_nbrInteractionPoly_nbrProj, map_add, MvPolynomial.eval_rename]; rfl

/-- Neighbor-lifted subsystem Lie derivative $\dot{V}_i = \nabla V_i(z_i)^T (F_i(z_i) + H_i(z))$. -/
noncomputable def nbrDotV {S : ℕ} (mSub : Fin S → ℕ)
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (i : Fin S) :
    MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  ∑ a : Fin (mSub i), liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i)
    (MvPolynomial.pderiv a (V i)) * nbrDynamicsPoly mSub Fsub Hpair i a
theorem nbrDotV_def {S : ℕ} (mSub : Fin S → ℕ)
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (i : Fin S) : nbrDotV mSub Fsub Hpair V i =
      ∑ a : Fin (mSub i), liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i)
        (MvPolynomial.pderiv a (V i)) * nbrDynamicsPoly mSub Fsub Hpair i a := rfl

section DotVTheorems

variable {S m q : ℕ} {mSub : Fin S → ℕ}
  {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
  {idx : (k : Fin S) → Fin (mSub k) ↪ Fin m}
  {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

/-- On `daeManifold G`, evaluating `nbrDotV` at `nbrProj idx i z` equals the directional
derivative of `V i` along `subProj (idx i) (evalVec F z)`. -/
theorem eval_nbrDotV_nbrProj (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp
      (MvPolynomial.rename (idx i) (Fsub i a) + fullInteractionPoly idx Hpair i a) =
    MvPolynomial.eval z.ofLp (F (idx i a)))
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ daeManifold G) (i : Fin S) :
    MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i z).ofLp (nbrDotV mSub Fsub Hpair V i) =
      innerSL ℝ (polyGrad (V i) (subProj (idx i) z)) (subProj (idx i) (evalVec F z)) := by
  rw [nbrDotV_def, map_sum, innerSL_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, eval_liftSubPoly, nbrBlock_nbrProj, eval_nbrDynamicsPoly_nbrProj, hdecomp z hz i a,
    RCLike.inner_apply, conj_trivial, subProj_apply, evalVec_apply, polyGrad_apply, mul_comm]

private lemma hasDerivWithinAt_eval_subProj_of_sol
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i)
      (Fsub i a) + fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    {z : ℝ → EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ} (hzG : z t ∈ daeManifold G)
    (hzd : HasDerivWithinAt z (evalVec F (z t)) s t) (i : Fin S) :
    HasDerivWithinAt (fun u ↦ MvPolynomial.eval (subProj (idx i) (z u)).ofLp (V i))
      (MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i (z t)).ofLp
        (nbrDotV mSub Fsub Hpair V i)) s t := by
  rw [eval_nbrDotV_nbrProj hdecomp hzG i]
  exact (hasFDerivAt_eval_poly (V i) (subProj (idx i) (z t))).comp_hasDerivWithinAt t <| by
    simpa only [Function.comp_def, subProjCLM_apply] using
      (hasFDerivAt_subProj (idx i) (z t)).comp_hasDerivWithinAt t hzd

/-- Time derivative of `t ↦ V_i((z t)_i)` along any local forward DAE solution on `Icc 0 T`. -/
theorem hasDerivWithinAt_eval_subProj_of_localODESol (hdecomp : ∀ z ∈ daeManifold G, ∀ i a,
      MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i) (Fsub i a) +
        fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    {z₀ : EuclideanSpace ℝ (Fin m)} {T : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz : ODE.IsLocalForwardODESol (evalVec F) (daeManifold G) z₀ T z) (i : Fin S) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ MvPolynomial.eval (subProj (idx i) (z s)).ofLp (V i))
      (MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i (z t)).ofLp
        (nbrDotV mSub Fsub Hpair V i)) (Set.Icc 0 T) t :=
  hasDerivWithinAt_eval_subProj_of_sol hdecomp (hz.mem_domain ht) (hz.hasDerivWithinAt ht) i

/-- Time derivative of `t ↦ V_i((z t)_i)` along any global forward DAE solution on `Ici 0`. -/
theorem hasDerivWithinAt_eval_subProj_of_globalODESol (hdecomp : ∀ z ∈ daeManifold G, ∀ i a,
      MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i) (Fsub i a) +
        fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    {z₀ : EuclideanSpace ℝ (Fin m)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz : ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) z₀ z) (i : Fin S) {t : ℝ}
    (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun s ↦ MvPolynomial.eval (subProj (idx i) (z s)).ofLp (V i))
      (MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i (z t)).ofLp
        (nbrDotV mSub Fsub Hpair V i)) (Set.Ici 0) t :=
  hasDerivWithinAt_eval_subProj_of_sol hdecomp (hz.mem_domain ht) (hz.hasDerivWithinAt ht) i

end DotVTheorems

/-- Pointwise evaluation of `nbrDotV` at any `w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))`. -/
theorem eval_nbrDotV {S : ℕ} {mSub : Fin S → ℕ}
    {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
    {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
    {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ} (i : Fin S)
    (w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :
    MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) = ∑ a : Fin (mSub i),
      MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp
        (MvPolynomial.pderiv a (V i)) *
      (MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (Fsub i a) +
        ∑ j : ↥(nbrSet Hpair i), if j.1 = i then 0 else MvPolynomial.eval
          (Sum.elim (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (nbrBlock i j.1 j.2 w).ofLp)
          (Hpair i j.1 a)) := by
  simp only [nbrDotV_def, nbrDynamicsPoly_def, nbrInteractionPoly_def, map_sum, map_mul,
    map_add, eval_liftSubPoly]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (congrArg _
    (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp))

end OverlappingSubsystems

/-! ## 2. Stage Domains, ROA Product, and Vector Lyapunov Stability -/

section StageDomainsAndLemma1

/-- Estimated region of attraction of the interconnected system under zero interaction. -/
def isolatedROA {S m : ℕ} {mSub pSub : Fin S → ℕ} (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin S,
    subProj (idx i) z ∈ roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) 1}

/-- Stage slice $\mathcal{D}_i^k \subseteq \mathbb{R}^{\bar{m}_i}$ for subsystem `i` at step
`k`. -/
def stageSlice {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin (mBar mSub Hpair i))) :=
  {w | eps i (k + 1) ≤ MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i) ∧
    (∀ j : ↥(nbrSet Hpair i), MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤ eps j.1 k)
    ∧ (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1))}

/-- Full-space stage set $S^k = \{z \in \mathrm{daeManifold}\, G \mid \forall i,\, V_i(z_i) \le
\epsilon_i^k\}$. -/
def stageSet {S m q : ℕ} {mSub : Fin S → ℕ} (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
    (G : Fin q → MvPolynomial (Fin m) ℝ) (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ)
    (eps : Fin S → ℕ → ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z ∈ daeManifold G | ∀ i : Fin S, MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ eps i k}

/-- Global region-of-attraction domain $\mathcal{D}$ formed from subsystem ROA sublevels. -/
def globalDomain {S m : ℕ} {mSub pSub : Fin S → ℕ} (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (gamma0 : Fin S → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin S,
    subProj (idx i) z ∈ roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (gamma0 i)}

/-- Residual limit set $S^* = \{z \in \mathrm{daeManifold}\, G \mid \forall i,\, V_i(z_i) \le
\epsilon_i^*\}$. -/
def limitResidualSet {S m q : ℕ} {mSub : Fin S → ℕ} (idx : (i : Fin S) → Fin (mSub i) ↪ Fin m)
    (G : Fin q → MvPolynomial (Fin m) ℝ) (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ)
    (epsStar : Fin S → ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z ∈ daeManifold G | ∀ i : Fin S, MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ epsStar i}

section StageImplicit

variable {S m q : ℕ} {mSub pSub : Fin S → ℕ}
  {idx : (i : Fin S) → Fin (mSub i) ↪ Fin m} {G : Fin q → MvPolynomial (Fin m) ℝ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

@[simp, grind =] theorem mem_isolatedROA_iff {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ isolatedROA idx Gsub V ↔ ∀ i : Fin S,
      subProj (idx i) z ∈ roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) 1 := Iff.rfl
@[simp, grind =] theorem mem_stageSlice_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))} : w ∈ stageSlice mSub Gsub Hpair V eps i k ↔
      eps i (k + 1) ≤ MvPolynomial.eval (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i) ∧
        (∀ j : ↥(nbrSet Hpair i), MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤
          eps j.1 k) ∧ (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1)) :=
  Iff.rfl
@[simp, grind =] theorem mem_stageSet_iff {eps : Fin S → ℕ → ℝ} {k : ℕ}
    {z : EuclideanSpace ℝ (Fin m)} : z ∈ stageSet idx G V eps k ↔ z ∈ daeManifold G ∧
      ∀ i : Fin S, MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ eps i k := Iff.rfl
@[simp, grind =] theorem mem_globalDomain_iff {gamma0 : Fin S → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} : z ∈ globalDomain idx Gsub V gamma0 ↔ ∀ i : Fin S,
      subProj (idx i) z ∈ roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (gamma0 i) :=
  Iff.rfl
@[simp, grind =] theorem mem_limitResidualSet_iff {epsStar : Fin S → ℝ}
    {z : EuclideanSpace ℝ (Fin m)} : z ∈ limitResidualSet idx G V epsStar ↔ z ∈ daeManifold G ∧
      ∀ i : Fin S, MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ epsStar i := Iff.rfl
theorem isolatedROA_def : isolatedROA idx Gsub V = {z | ∀ i : Fin S,
    subProj (idx i) z ∈ roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) 1} := rfl
theorem stageSlice_def (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    stageSlice mSub Gsub Hpair V eps i k = {w | eps i (k + 1) ≤ MvPolynomial.eval
      (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i) ∧ (∀ j : ↥(nbrSet Hpair i),
      MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1) ≤ eps j.1 k) ∧
      (∀ j : ↥(nbrSet Hpair i), nbrBlock i j.1 j.2 w ∈ daeManifold (Gsub j.1))} := rfl
theorem stageSet_def (eps : Fin S → ℕ → ℝ) (k : ℕ) : stageSet idx G V eps k = {z ∈ daeManifold G |
    ∀ i : Fin S, MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ eps i k} := rfl
theorem stageSet_subset_daeManifold (eps : Fin S → ℕ → ℝ) (k : ℕ) :
    stageSet idx G V eps k ⊆ daeManifold G := fun _ hz ↦ hz.1
theorem globalDomain_def (gamma0 : Fin S → ℝ) : globalDomain idx Gsub V gamma0 = {z | ∀ i : Fin S,
    subProj (idx i) z ∈ roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (gamma0 i)} := rfl
theorem isolatedROA_eq_globalDomain_one :
    isolatedROA idx Gsub V = globalDomain idx Gsub V 1 := rfl
theorem limitResidualSet_def (epsStar : Fin S → ℝ) : limitResidualSet idx G V epsStar =
    {z ∈ daeManifold G | ∀ i : Fin S,
      MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ epsStar i} := rfl

theorem isClosed_stageSlice (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    IsClosed (stageSlice mSub Gsub Hpair V eps i k) := by
  have h1 : IsClosed ((fun w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) ↦ MvPolynomial.eval
      (nbrBlock i i (mem_nbrSet_self Hpair i) w).ofLp (V i)) ⁻¹' Ici (eps i (k + 1))) :=
    isClosed_Ici.preimage ((continuous_eval_poly (V i)).comp
      (continuous_nbrBlock (Hpair := Hpair) i i (mem_nbrSet_self Hpair i)))
  have h2 : IsClosed (⋂ j : ↥(nbrSet Hpair i), (fun w ↦ MvPolynomial.eval
      (nbrBlock (Hpair := Hpair) i j.1 j.2 w).ofLp (V j.1)) ⁻¹' Iic (eps j.1 k)) :=
    isClosed_iInter fun j ↦ isClosed_Iic.preimage
      ((continuous_eval_poly (V j.1)).comp (continuous_nbrBlock (Hpair := Hpair) i j.1 j.2))
  have h3 : IsClosed (⋂ j : ↥(nbrSet Hpair i),
      nbrBlock (Hpair := Hpair) i j.1 j.2 ⁻¹' daeManifold (Gsub j.1)) := isClosed_iInter fun j ↦
    (isClosed_daeManifold (Gsub j.1)).preimage (continuous_nbrBlock (Hpair := Hpair) i j.1 j.2)
  rw [show stageSlice mSub Gsub Hpair V eps i k = ((fun w ↦ MvPolynomial.eval
      (nbrBlock (Hpair := Hpair) i i (mem_nbrSet_self Hpair i) w).ofLp (V i)) ⁻¹'
      Ici (eps i (k + 1))) ∩ (⋂ j : ↥(nbrSet Hpair i), (fun w ↦ MvPolynomial.eval
      (nbrBlock (Hpair := Hpair) i j.1 j.2 w).ofLp (V j.1)) ⁻¹' Iic (eps j.1 k)) ∩
      (⋂ j : ↥(nbrSet Hpair i), nbrBlock (Hpair := Hpair) i j.1 j.2 ⁻¹' daeManifold (Gsub j.1))
    from by ext w; simp only [mem_stageSlice_iff, mem_inter_iff, mem_iInter, mem_preimage,
      mem_Ici, mem_Iic, and_assoc]]
  exact (h1.inter h2).inter h3

theorem isClosed_stageSet (eps : Fin S → ℕ → ℝ) (k : ℕ) : IsClosed (stageSet idx G V eps k) := by
  rw [show stageSet idx G V eps k = daeManifold G ∩ ⋂ i : Fin S,
      (fun z ↦ MvPolynomial.eval (subProj (idx i) z).ofLp (V i)) ⁻¹' Iic (eps i k) by ext z; simp]
  exact (isClosed_daeManifold G).inter (isClosed_iInter fun i ↦
    isClosed_Iic.preimage ((continuous_eval_poly (V i)).comp (continuous_subProj (idx i))))
theorem isClosed_globalDomain (gamma0 : Fin S → ℝ) : IsClosed (globalDomain idx Gsub V gamma0) := by
  rw [show globalDomain idx Gsub V gamma0 = ⋂ i : Fin S, (subProj (idx i) ⁻¹' daeManifold (Gsub i))
      ∩ ((fun z ↦ MvPolynomial.eval (subProj (idx i) z).ofLp (V i)) ⁻¹' Iic (gamma0 i)) by
    ext z; simp [and_comm]]
  exact isClosed_iInter fun i ↦ ((isClosed_daeManifold _).preimage (continuous_subProj _)).inter
    (isClosed_Iic.preimage ((continuous_eval_poly (V i)).comp (continuous_subProj _)))
theorem isClosed_isolatedROA : IsClosed (isolatedROA idx Gsub V) :=
  isClosed_globalDomain (idx := idx) (Gsub := Gsub) (V := V) 1

theorem isClosed_limitResidualSet (epsStar : Fin S → ℝ) :
    IsClosed (limitResidualSet idx G V epsStar) :=
  isClosed_stageSet (idx := idx) (G := G) (V := V) (fun i _ ↦ epsStar i) 0

/-- Compactness of `stageSlice` from compactness of the neighbor subsystem ROA sublevels. -/
theorem isCompact_stageSlice {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (hcomp : ∀ j : ↥(nbrSet Hpair i),
      IsCompact (roaSet (Gsub j.1) (fun u ↦ MvPolynomial.eval u.ofLp (V j.1)) (eps j.1 k))) :
    IsCompact (stageSlice mSub Gsub Hpair V eps i k) := by
  choose R hR using fun j ↦ (hcomp j).isBounded.exists_norm_le
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall 0 (Real.sqrt (∑ j : ↥(nbrSet Hpair i), R j ^ 2)))
    (isClosed_stageSlice (mSub := mSub) (Gsub := Gsub) (Hpair := Hpair) (V := V) eps i k)
    fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  have hsum : ‖w‖ ^ 2 = ∑ j : ↥(nbrSet Hpair i), ‖nbrBlock i j.1 j.2 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv (nbrCoordEquiv mSub Hpair i).symm (fun b ↦
      ‖w.ofLp b‖ ^ 2) (fun p ↦ ‖w.ofLp (nbrCoordEquiv mSub Hpair i p)‖ ^ 2) (fun _ ↦ by simp),
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [nbrBlock_apply] using (EuclideanSpace.norm_sq_eq (nbrBlock i j.1 j.2 w)).symm
  rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_le_sum fun j _ ↦ sq_le_sq'
    (by linarith [norm_nonneg (nbrBlock i j.1 j.2 w), hR j _ ⟨hw.2.2 j, hw.2.1 j⟩])
    (hR j _ ⟨hw.2.2 j, hw.2.1 j⟩)

/-- Compactness of `stageSet idx G V eps k` from coordinate coverage and subsystem ROAs. -/
theorem isCompact_stageSet {eps : Fin S → ℕ → ℝ} {k : ℕ}
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (hcomp : ∀ i : Fin S,
      IsCompact (roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i k))) :
    IsCompact (stageSet idx G V eps k) := by
  choose R₀ hR₀ using fun i ↦ (hcomp i).isBounded.exists_norm_le
  let R : Fin S → ℝ := fun i ↦ max (R₀ i) 0
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt (m * (∑ i, R i) ^ 2)))
    (isClosed_stageSet (idx := idx) (G := G) (V := V) eps k) fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  have hcoord : ∀ a : Fin m, ‖z a‖ ≤ ∑ i : Fin S, R i := fun a ↦ by
    obtain ⟨i, b, rfl⟩ := hcover a
    exact (PiLp.norm_apply_le (subProj (idx i) z) b).trans <| ((hR₀ i _ ⟨hGsub z hz.1 i,
      hz.2 i⟩).trans (le_max_left _ _)).trans (Finset.single_le_sum (fun j _ ↦ le_max_right _ _)
      (Finset.mem_univ i))
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by positivity)]
  calc ∑ a : Fin m, ‖z a‖ ^ 2 ≤ ∑ _a : Fin m, (∑ i, R i) ^ 2 := Finset.sum_le_sum fun a _ ↦
        sq_le_sq' (by linarith [norm_nonneg (z a), hcoord a]) (hcoord a)
    _ = m * (∑ i : Fin S, R i) ^ 2 := by simp

/-- On a compact set `K` where each `V i` is positive definite and coordinates cover `Fin m`,
convergence `z t → 0` is equivalent to `V_i((z t)_i) → 0` for all `i`. -/
theorem tendsto_zero_iff_forall_lyap_tendsto_zero {K : Set (EuclideanSpace ℝ (Fin m))}
    {z : ℝ → EuclideanSpace ℝ (Fin m)} (hK : IsCompact K) (hzK : ∀ᶠ t in atTop, z t ∈ K)
    (hV0 : ∀ i : Fin S, MvPolynomial.eval 0 (V i) = 0)
    (hGsub : ∀ w ∈ K, ∀ i : Fin S, subProj (idx i) w ∈ daeManifold (Gsub i))
    (hV_pos : ∀ i : Fin S, ∀ w ∈ daeManifold (Gsub i), w ≠ 0 → 0 < MvPolynomial.eval w.ofLp (V i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a) :
    Tendsto z atTop (𝓝 0) ↔ ∀ i : Fin S,
      Tendsto (fun t ↦ MvPolynomial.eval (subProj (idx i) (z t)).ofLp (V i)) atTop (𝓝 0) := by
  refine ⟨fun hlim i ↦ ?_, fun hVlim ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · have h0 : MvPolynomial.eval (subProj (idx i) 0).ofLp (V i) = 0 := by
      rw [subProj_zero]; simpa using hV0 i
    rw [← h0]; exact (((continuous_eval_poly (V i)).comp
      (continuous_subProj (idx i))).continuousAt.tendsto.comp hlim)
  · let Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦
      ∑ i : Fin S, |MvPolynomial.eval (subProj (idx i) w).ofLp (V i)|
    have hΦ_cont : Continuous Φ := by
      suffices ∀ F : Finset (Fin S), Continuous fun w : EuclideanSpace ℝ (Fin m) ↦
          ∑ i ∈ F, |MvPolynomial.eval (subProj (idx i) w).ofLp (V i)| from this Finset.univ
      intro F; induction F using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i F hi ih => simp_rw [Finset.sum_insert hi]; exact
          (((continuous_eval_poly (V i)).comp (continuous_subProj (idx i))).abs).add ih
    let Kε : Set (EuclideanSpace ℝ (Fin m)) := {w ∈ K | ε ≤ ‖w‖}
    obtain ⟨mval, hmval_pos, hmval_le⟩ : ∃ mval : ℝ, 0 < mval ∧ ∀ w ∈ Kε, mval ≤ Φ w := by
      rcases Kε.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun _ hw ↦ False.elim (hemp.subset hw)⟩
      · obtain ⟨wstar, hwstar, hmin⟩ := (hK.of_isClosed_subset (hK.isClosed.inter
          (isClosed_Ici.preimage continuous_norm)) fun _ h ↦ h.1).exists_isMinOn hne
          hΦ_cont.continuousOn
        have hwne : wstar ≠ 0 := fun h0 ↦ by
          have hn : ε ≤ ‖wstar‖ := hwstar.2; rw [h0, norm_zero] at hn; linarith
        obtain ⟨a, ha⟩ : ∃ a : Fin m, wstar a ≠ 0 := by
          by_contra hnot; push Not at hnot; exact hwne (by ext a; exact hnot a)
        obtain ⟨i, b, rfl⟩ := hcover a
        have hsub_ne : subProj (idx i) wstar ≠ 0 := fun h0 ↦ ha <| by
          simpa using congrArg (fun u : EuclideanSpace ℝ (Fin (mSub i)) ↦ u b) h0
        exact ⟨Φ wstar, lt_of_lt_of_le (abs_pos.mpr (hV_pos i _ (hGsub wstar hwstar.1 i)
          hsub_ne).ne') (Finset.single_le_sum (f := fun j ↦ |MvPolynomial.eval
          (subProj (idx j) wstar).ofLp (V j)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)),
          fun _ hw ↦ hmin hw⟩
    have hΦ_lim : Tendsto (fun t ↦ Φ (z t)) atTop (𝓝 0) := by
      suffices ∀ F : Finset (Fin S), Tendsto (fun t ↦ ∑ i ∈ F,
          |MvPolynomial.eval (subProj (idx i) (z t)).ofLp (V i)|) atTop (𝓝 0) from this Finset.univ
      intro F; induction F using Finset.induction_on with
      | empty => simp
      | @insert i F hi ih => simp_rw [Finset.sum_insert hi]; simpa using (hVlim i).abs.add ih
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hΦ_lim) mval hmval_pos
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hzK; refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    have h1 := hT₁ t ((le_max_left T₁ T₂).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h1
    rw [dist_zero_right]; by_contra hnot
    linarith [hmval_le (z t) ⟨hT₂ t ((le_max_right T₁ T₂).trans ht), not_lt.mp hnot⟩]

end StageImplicit

private lemma interval_trap_of_right_ext {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (ha : P a)
    (hclosed : ∀ t ∈ Set.Icc a b, (∀ s ∈ Set.Ico a t, P s) → P t) (hext : ∀ t ∈ Set.Ico a b,
      (∀ s ∈ Set.Icc a t, P s) → ∃ δ > (0 : ℝ), ∀ s ∈ Set.Icc t (min b (t + δ)), P s) :
    ∀ t ∈ Set.Icc a b, P t := by
  let A : Set ℝ := {t ∈ Set.Icc a b | ∀ s ∈ Set.Icc a t, P s}
  have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact ha⟩
  have hAbdd : BddAbove A := ⟨b, fun _ ht ↦ ht.1.2⟩
  let tstar := sSup A; have hge := le_csSup hAbdd haA
  have hle : tstar ≤ b := csSup_le ⟨a, haA⟩ fun _ ht ↦ ht.1.2
  have hpre : ∀ s ∈ Set.Ico a tstar, P s := fun s hs ↦ by
    obtain ⟨t, htA, hst⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ hs.2; exact htA.2 s ⟨hs.1, hst.le⟩
  have htstarA : tstar ∈ A := ⟨⟨hge, hle⟩, fun s hs ↦ hs.2.eq_or_lt.elim
    (fun h ↦ h ▸ hclosed tstar ⟨hge, hle⟩ hpre) (fun h ↦ hpre s ⟨hs.1, h⟩)⟩
  suffices hb : b ∈ A from fun t ht ↦ hb.2 t ht
  by_contra hnot; have hlt : tstar < b := lt_of_le_of_ne hle fun hEq ↦ hnot (hEq ▸ htstarA)
  obtain ⟨δ, _, hδP⟩ := hext tstar ⟨hge, hlt⟩ htstarA.2
  have hlt₁ : tstar < min b (tstar + δ) := lt_min hlt (by linarith)
  exact not_lt_of_ge (le_csSup hAbdd ⟨⟨hge.trans hlt₁.le, min_le_left _ _⟩, fun s hs ↦
    (le_or_gt s tstar).elim (fun h ↦ htstarA.2 s ⟨hs.1, h⟩) (fun h ↦ hδP s ⟨h.le, hs.2⟩)⟩) hlt₁

private lemma exists_right_le_of_dot_neg {φ : ℝ → ℝ} {tstar T c : ℝ} (hc : φ tstar ≤ c)
    (hcont : ContinuousWithinAt φ (Set.Icc tstar T) tstar) (hderiv : φ tstar = c →
      ∃ d : ℝ, HasDerivWithinAt φ d (Set.Ici tstar) tstar ∧ d < 0) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Set.Icc tstar (min T (tstar + δ)), φ s ≤ c := by
  rcases lt_or_eq_of_le hc with hlt | heq
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont (Iio_mem_nhds hlt))
    refine ⟨δ / 2, half_pos hδ, fun s hs ↦ le_of_lt (hball ⟨?_, hs.1,
      hs.2.trans (min_le_left _ _)⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2.trans (min_le_right _ _)]
  · obtain ⟨d, hd, hd_neg⟩ := hderiv heq
    have hslope : Tendsto (slope φ tstar) (𝓝[>] tstar) (𝓝 d) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono tstar fun _ (hs : tstar < _) ↦ ⟨hs.le, hs.ne'⟩)
    obtain ⟨δ, hδ, hneg⟩ := Metric.mem_nhdsWithin_iff.mp (hslope (Iio_mem_nhds hd_neg))
    refine ⟨δ / 2, half_pos hδ, fun s hs ↦ ?_⟩
    rcases hs.1.eq_or_lt with rfl | hgt
    · exact heq.le
    · have hsl : slope φ tstar s < 0 := hneg ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hs.2.trans (min_le_right _ _)], hgt⟩
      rw [slope_def_field] at hsl
      linarith [(div_neg_iff.mp hsl).elim (fun h ↦ by linarith [h.2, hgt]) (fun h ↦ h.1)]

private lemma strictAnti_lt_of_tendsto {f : ℕ → ℝ} {l : ℝ} (hf : StrictAnti f)
    (hlim : Tendsto f atTop (𝓝 l)) (k : ℕ) : l < f k := by
  by_contra hnot; have h1 := hf (Nat.lt_succ_self k)
  have h2 := le_of_tendsto hlim (eventually_atTop.mpr ⟨k + 1, fun _ hn ↦ hf.antitone hn⟩); linarith

section Lemma1Theorems

variable {S m q : ℕ} {mSub pSub : Fin S → ℕ}
  {F : Fin m → MvPolynomial (Fin m) ℝ} {G : Fin q → MvPolynomial (Fin m) ℝ}
  {idx : (i : Fin S) → Fin (mSub i) ↪ Fin m}
  {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

/-- Local forward invariance of `stageSet idx G V eps k` along any local DAE solution. -/
theorem stageSet_isForwardInvariantOn_local {eps : Fin S → ℕ → ℝ} {k : ℕ}
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i)
      (Fsub i a) + fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (heps_step : ∀ i : Fin S, eps i (k + 1) ≤ eps i k) (hdot : ∀ i : Fin S,
      ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
        MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0)
    {z₀ : EuclideanSpace ℝ (Fin m)} {T : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz₀ : z₀ ∈ stageSet idx G V eps k)
    (hz : ODE.IsLocalForwardODESol (evalVec F) (daeManifold G) z₀ T z) :
    ∀ t ∈ Set.Icc 0 T, z t ∈ stageSet idx G V eps k := by
  by_cases hS : S = 0
  · subst hS; exact fun t ht ↦ ⟨hz.mem_domain ht, fun i ↦ i.elim0⟩
  have hS_ne : (Finset.univ : Finset (Fin S)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hS⟩⟩
  refine interval_trap_of_right_ext hz.nonneg (by rwa [hz.apply_zero]) (fun t ht hpre ↦ ?_)
    (fun t ht hpre ↦ ?_)
  · rcases ht.1.eq_or_lt with h0 | hpos
    · rw [← h0, hz.apply_zero]; exact hz₀
    · have : (𝓝[Set.Ico 0 t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      exact (isClosed_stageSet (idx := idx) (G := G) (V := V) eps k).mem_of_tendsto
        ((hz.continuousOn t ht).mono fun _ (hs : _ ∈ Set.Ico 0 t) ↦ ⟨hs.1, hs.2.le.trans ht.2⟩)
        (eventually_nhdsWithin_of_forall hpre)
  · have hzt := hpre t ⟨ht.1, le_rfl⟩
    choose δfn hδ_pos hδ_le using fun j : Fin S ↦ exists_right_le_of_dot_neg (hzt.2 j)
      (((continuous_eval_poly (V j)).comp (continuous_subProj (idx j))).continuousAt
        |>.comp_continuousWithinAt ((hz.continuousOn t ⟨ht.1, ht.2.le⟩).mono fun _ hs ↦
          ⟨ht.1.trans hs.1, hs.2⟩))
      fun heq ↦ ⟨_, (hasDerivWithinAt_eval_subProj_of_localODESol (Hpair := Hpair) (V := V)
        hdecomp hz j ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset
          (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦
            ⟨ht.1.trans hs.1, hs.2.le⟩), hdot j _ ⟨by rw [nbrBlock_nbrProj, show MvPolynomial.eval
          (subProj (idx j) (z t)).ofLp (V j) = eps j k from heq]; exact heps_step j,
          fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hzt.2 ℓ.1,
          fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hGsub (z t) hzt.1 ℓ.1⟩⟩
    exact ⟨Finset.univ.inf' hS_ne δfn, (Finset.lt_inf'_iff hS_ne).mpr fun j _ ↦ hδ_pos j,
      fun s hs ↦ ⟨hz.mem_domain ⟨ht.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩, fun j ↦
        hδ_le j s ⟨hs.1, hs.2.trans (min_le_min le_rfl (add_le_add_right
          (Finset.inf'_le _ (Finset.mem_univ j)) t))⟩⟩⟩

/-- Global forward invariance of `stageSet idx G V eps k` on `daeManifold G`. -/
theorem stageSet_isForwardInvariantOn {eps : Fin S → ℕ → ℝ} {k : ℕ}
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i)
      (Fsub i a) + fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (heps_step : ∀ i : Fin S, eps i (k + 1) ≤ eps i k) (hdot : ∀ i : Fin S,
      ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
        MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0) :
    ODE.IsForwardInvariantOn (evalVec F) (daeManifold G) (stageSet idx G V eps k) :=
  fun _ hz₀ _ hz t ht ↦ stageSet_isForwardInvariantOn_local hdecomp hGsub heps_step hdot hz₀
    (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Finite-time entry into each `stageSet idx G V eps k` from `stageSet idx G V eps 0`. -/
theorem exists_entryTime_stageSet {eps : Fin S → ℕ → ℝ}
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i)
      (Fsub i a) + fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k) (hdot : ∀ i : Fin S, ∀ k : ℕ,
      ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
        MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0)
    (hslice_comp : ∀ i : Fin S, ∀ k : ℕ, IsCompact (stageSlice mSub Gsub Hpair V eps i k))
    {z₀ : EuclideanSpace ℝ (Fin m)} {z : ℝ → EuclideanSpace ℝ (Fin m)}
    (hz₀ : z₀ ∈ stageSet idx G V eps 0)
    (hz : ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) z₀ z) :
    ∀ k : ℕ, ∃ tk ≥ (0 : ℝ), ∀ t ≥ tk, z t ∈ stageSet idx G V eps k
  | 0 => ⟨0, le_rfl, fun t ht ↦ stageSet_isForwardInvariantOn hdecomp hGsub
      (fun i ↦ heps_step i 0) (fun i ↦ hdot i 0) z₀ hz₀ z hz t ht⟩
  | k + 1 => by
    obtain ⟨tk, htk_ge, htk⟩ :=
      exists_entryTime_stageSet hdecomp hGsub heps_step hdot hslice_comp hz₀ hz k
    have hsub : ∀ i : Fin S, ∃ ti ≥ tk, ∀ t ≥ ti,
        MvPolynomial.eval (subProj (idx i) (z t)).ofLp (V i) ≤ eps i (k + 1) := fun i ↦ by
      let φ : ℝ → ℝ := fun t ↦ MvPolynomial.eval (subProj (idx i) (z t)).ofLp (V i)
      have hφ_cont : ContinuousOn φ (Set.Ici 0) :=
        ((continuous_eval_poly (V i)).comp (continuous_subProj (idx i))).comp_continuousOn
          hz.continuousOn
      have htrap : ∀ s₀ ≥ tk, φ s₀ ≤ eps i (k + 1) → ∀ t ≥ s₀, φ t ≤ eps i (k + 1) :=
          fun s₀ hs₀ hφ₀ T hT ↦ (interval_trap_of_right_ext hT hφ₀ (fun t ht hpre ↦ by
        rcases ht.1.eq_or_lt with rfl | hpos
        · exact hφ₀
        · have : (𝓝[Set.Ico s₀ t] t).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
          exact isClosed_Iic.mem_of_tendsto ((hφ_cont t (htk_ge.trans (hs₀.trans ht.1))).mono
            fun _ (hs : _ ∈ Set.Ico s₀ t) ↦ htk_ge.trans (hs₀.trans hs.1))
            (eventually_nhdsWithin_of_forall hpre))
        fun t ht hpre ↦ exists_right_le_of_dot_neg (hpre t ⟨ht.1, le_rfl⟩)
          ((hφ_cont t (htk_ge.trans (hs₀.trans ht.1))).mono fun _ (hs : _ ∈ Set.Icc t T) ↦
            htk_ge.trans (hs₀.trans (ht.1.trans hs.1))) fun heq ↦ by
          have hz_mem := htk t (hs₀.trans ht.1); have ht0 := htk_ge.trans (hs₀.trans ht.1)
          exact ⟨_, (hasDerivWithinAt_eval_subProj_of_globalODESol (Hpair := Hpair) (V := V)
              hdecomp hz i ht0).mono (Set.Ici_subset_Ici.mpr ht0),
            hdot i k _ ⟨by rw [nbrBlock_nbrProj]; exact heq.symm.le,
              fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hz_mem.2 ℓ.1,
              fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hGsub (z t) hz_mem.1 ℓ.1⟩⟩) T ⟨hT, le_rfl⟩
      by_contra hnot; push Not at hnot
      have hgt : ∀ s ≥ tk, eps i (k + 1) < φ s := fun s hs ↦ by
        by_contra hle; obtain ⟨t, ht_ge, ht_lt⟩ := hnot s hs
        exact (not_le.mpr ht_lt) (htrap s hs (not_lt.mp hle) t ht_ge)
      have hmem_slice : ∀ s ≥ tk, nbrProj (Hpair := Hpair) idx i (z s) ∈
          stageSlice mSub Gsub Hpair V eps i k := fun s hs ↦ ⟨by rw [nbrBlock_nbrProj]; exact
        (hgt s hs).le, fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact (htk s hs).2 ℓ.1,
        fun ℓ ↦ by rw [nbrBlock_nbrProj]; exact hGsub (z s) (htk s hs).1 ℓ.1⟩
      obtain ⟨wstar, hwstar, hmax⟩ := (hslice_comp i k).exists_isMaxOn
        ⟨_, hmem_slice tk le_rfl⟩ (continuous_eval_poly (nbrDotV mSub Fsub Hpair V i)).continuousOn
      let rbar := MvPolynomial.eval wstar.ofLp (nbrDotV mSub Fsub Hpair V i)
      have hrbar_neg : rbar < 0 := hdot i k wstar hwstar
      have hanti : AntitoneOn (fun s ↦ φ s - rbar * s) (Set.Ici tk) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici tk) ((hφ_cont.mono
          (Set.Ici_subset_Ici.mpr htk_ge)).sub (continuousOn_const.mul continuousOn_id))
          (f' := fun s ↦ MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i (z s)).ofLp
            (nbrDotV mSub Fsub Hpair V i) - rbar) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Ici] at hs
          exact (((hasDerivWithinAt_eval_subProj_of_globalODESol (Hpair := Hpair) (V := V)
            hdecomp hz i (htk_ge.trans hs.le)).mono (Set.Ici_subset_Ici.mpr htk_ge)).sub
            (by simpa using (hasDerivAt_id s).const_mul rbar : HasDerivAt (fun u : ℝ ↦ rbar * u)
              rbar s).hasDerivWithinAt).mono interior_subset
        · rw [interior_Ici] at hs; have hle : MvPolynomial.eval (nbrProj (Hpair := Hpair) idx i
            (z s)).ofLp (nbrDotV mSub Fsub Hpair V i) ≤ rbar := hmax (hmem_slice s hs.le); linarith
      let s₁ : ℝ := tk + (φ tk - eps i (k + 1) + 1) / (-rbar)
      have hs₁_ge : tk ≤ s₁ := by
        have hpos : 0 < (φ tk - eps i (k + 1) + 1) / (-rbar) :=
          div_pos (by linarith [hgt tk le_rfl]) (neg_pos.mpr hrbar_neg)
        dsimp [s₁]; linarith
      have hdiff := hanti le_rfl hs₁_ge hs₁_ge
      have hcancel : rbar * (s₁ - tk) = -(φ tk - eps i (k + 1) + 1) := by
        dsimp [s₁]; rw [add_sub_cancel_left]; field_simp [hrbar_neg.ne]
      have hmul_sub : rbar * s₁ - rbar * tk = rbar * (s₁ - tk) := by ring
      linarith [hgt s₁ hs₁_ge]
    choose ti hti_ge hti using hsub
    refine ⟨tk + ∑ i : Fin S, (ti i - tk), add_nonneg htk_ge (Finset.sum_nonneg fun i _ ↦
      sub_nonneg.mpr (hti_ge i)), fun t ht ↦ ⟨(htk t (le_trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hti_ge i))) ht)).1, fun i ↦ hti i t (by
        linarith [Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hti_ge j))
          (Finset.mem_univ i)])⟩⟩

/-- **Repaired Lemma 1 (residual-set asymptotic stability)**. -/
theorem setAsympStable_of_vectorLyapunov_tendsto_limit {eps : Fin S → ℕ → ℝ} {epsStar : Fin S → ℝ}
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i)
      (Fsub i a) + fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (heps_anti : ∀ i : Fin S, StrictAnti (eps i))
    (heps_lim : ∀ i : Fin S, Tendsto (eps i) atTop (𝓝 (epsStar i))) (hdot : ∀ i : Fin S, ∀ k : ℕ,
      ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
        MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0)
    (hstage_comp : IsCompact (stageSet idx G V eps 0))
    (hslice_comp : ∀ i : Fin S, ∀ k : ℕ, IsCompact (stageSlice mSub Gsub Hpair V eps i k))
    (hres_ne : (limitResidualSet idx G V epsStar).Nonempty) :
    ODE.IsSetAsympStableOn (evalVec F) (daeManifold G) (limitResidualSet idx G V epsStar) ∧
      ODE.IsForwardInvariantOn (evalVec F) (daeManifold G) (stageSet idx G V eps 0) ∧
      ∀ z₀ ∈ stageSet idx G V eps 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin m),
        ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) z₀ z →
          Tendsto (fun t ↦ Metric.infDist (z t) (limitResidualSet idx G V epsStar))
            atTop (𝓝 0) := by
  let SStar := limitResidualSet idx G V epsStar
  have heps_gt : ∀ i : Fin S, ∀ k : ℕ, epsStar i < eps i k :=
    fun i k ↦ strictAnti_lt_of_tendsto (heps_anti i) (heps_lim i) k
  have hres_comp : IsCompact SStar := hstage_comp.of_isClosed_subset (isClosed_limitResidualSet
    (idx := idx) (G := G) (V := V) epsStar) fun _ hz ↦ ⟨hz.1, fun i ↦ (hz.2 i).trans
    (heps_gt i 0).le⟩
  have hnear : ∀ k : ℕ, ∃ δ > (0 : ℝ), ∀ z ∈ daeManifold G,
      Metric.infDist z SStar < δ → z ∈ stageSet idx G V eps k := fun k ↦ by
    by_contra hnot; push Not at hnot
    choose z hzG hzdist hznot using fun n : ℕ ↦ hnot ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    choose w hwS hzw using fun n : ℕ ↦ (Metric.infDist_lt_iff hres_ne).mp (hzdist n)
    obtain ⟨wstar, hwstar, φ, hφ_mono, hφ_lim⟩ := hres_comp.tendsto_subseq hwS
    have hz_lim : Tendsto (z ∘ φ) atTop (𝓝 wstar) := Metric.tendsto_nhds.mpr fun ρ hρ ↦ by
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hφ_lim) (ρ / 2) (half_pos hρ)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).comp
          hφ_mono.tendsto_atTop)) (ρ / 2) (half_pos hρ)
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : dist (w (φ n)) wstar < ρ / 2 := hN₁ n ((le_max_left N₁ N₂).trans hn)
      have hpos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
      have h2 : (1 : ℝ) / ((φ n : ℝ) + 1) < ρ / 2 := by
        simpa [Real.dist_eq, abs_inv, abs_of_pos hpos] using hN₂ n ((le_max_right N₁ N₂).trans hn)
      exact (dist_triangle (z (φ n)) (w (φ n)) wstar).trans_lt (by linarith [hzw (φ n)])
    have hV_ev : ∀ᶠ n in atTop, ∀ i : Fin S, MvPolynomial.eval (subProj (idx i)
        (z (φ n))).ofLp (V i) < eps i k := by
      rw [eventually_all]; intro i; exact (((continuous_eval_poly (V i)).comp
        (continuous_subProj (idx i))).continuousAt.tendsto.comp hz_lim).eventually
        (Iio_mem_nhds ((hwstar.2 i).trans_lt (heps_gt i k)))
    obtain ⟨n, hn⟩ := hV_ev.exists; exact hznot (φ n) ⟨hzG (φ n), fun i ↦ (hn i).le⟩
  have hfar : ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ z ∈ stageSet idx G V eps K,
      Metric.infDist z SStar < ε := fun ε hε ↦ by
    by_contra hnot; push Not at hnot; choose z hzm hzd using hnot
    obtain ⟨zstar, hzstar, φ, hφ_mono, hφ_lim⟩ := hstage_comp.tendsto_subseq fun k ↦
      ⟨(hzm k).1, fun i ↦ ((hzm k).2 i).trans ((heps_anti i).antitone (Nat.zero_le k))⟩
    have hzstar_res : zstar ∈ SStar := ⟨hzstar.1, fun i ↦ ge_of_tendsto (heps_lim i)
      (eventually_atTop.mpr ⟨0, fun k _ ↦ le_of_tendsto (((continuous_eval_poly (V i)).comp
        (continuous_subProj (idx i))).continuousAt.tendsto.comp hφ_lim) (eventually_atTop.mpr ⟨k,
        fun n hn ↦ ((hzm (φ n)).2 i).trans ((heps_anti i).antitone (hn.trans
          (hφ_mono.id_le n)))⟩)⟩)⟩
    have hdist_lim : Tendsto (fun n ↦ Metric.infDist (z (φ n)) SStar) atTop (𝓝 0) := by
      simpa [Function.comp_def, Metric.infDist_zero_of_mem hzstar_res] using
        ((Metric.continuous_infDist_pt SStar).continuousAt.tendsto.comp hφ_lim)
    linarith [ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hzd (φ n))]
  have heps_step : ∀ i : Fin S, ∀ k : ℕ, eps i (k + 1) ≤ eps i k :=
    fun i k ↦ ((heps_anti i) (Nat.lt_succ_self k)).le
  have hinv0 :=
    stageSet_isForwardInvariantOn hdecomp hGsub (fun i ↦ heps_step i 0) (fun i ↦ hdot i 0)
  have hattract : ∀ z₀ ∈ stageSet idx G V eps 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin m),
      ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) z₀ z →
        Tendsto (fun t ↦ Metric.infDist (z t) SStar) atTop (𝓝 0) := fun z₀ hz₀ z hz ↦ by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_; obtain ⟨K, hK⟩ := hfar ε hε
    obtain ⟨tK, _, htK⟩ :=
      exists_entryTime_stageSet hdecomp hGsub heps_step hdot hslice_comp hz₀ hz K
    refine ⟨tK, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]; exact hK (z t) (htK t ht)
  refine ⟨⟨fun ε hε ↦ ?_, ?_⟩, hinv0, hattract⟩
  · obtain ⟨K, hK⟩ := hfar ε hε; obtain ⟨δ, hδ, hδ_mem⟩ := hnear K
    exact ⟨δ, hδ, fun z₀ hz₀G hdist z hz t ht ↦ hK (z t) <| stageSet_isForwardInvariantOn hdecomp
      hGsub (fun i ↦ heps_step i K) (fun i ↦ hdot i K) z₀ (hδ_mem z₀ hz₀G hdist) z hz t ht⟩
  · obtain ⟨δ₀, hδ₀, hδ₀_mem⟩ := hnear 0
    exact ⟨δ₀, hδ₀, fun z₀ hz₀G hdist z hz ↦ hattract z₀ (hδ₀_mem z₀ hz₀G hdist) z hz⟩

/-- **Vector Lyapunov asymptotic stability** on `daeManifold G`. -/
theorem asympStableOn_of_vectorLyapunov {eps : Fin S → ℕ → ℝ}
    (hdecomp : ∀ z ∈ daeManifold G, ∀ i a, MvPolynomial.eval z.ofLp (MvPolynomial.rename (idx i)
      (Fsub i a) + fullInteractionPoly idx Hpair i a) = MvPolynomial.eval z.ofLp (F (idx i a)))
    (hG0 : evalVec G 0 = 0)
    (hGsub : ∀ z ∈ daeManifold G, ∀ i : Fin S, subProj (idx i) z ∈ daeManifold (Gsub i))
    (hcover : ∀ a : Fin m, ∃ i : Fin S, ∃ b : Fin (mSub i), idx i b = a)
    (hV0 : ∀ i : Fin S, MvPolynomial.eval 0 (V i) = 0)
    (hV_pos : ∀ i : Fin S, ∀ w ∈ daeManifold (Gsub i), w ≠ 0 → 0 < MvPolynomial.eval w.ofLp (V i))
    (heps_anti : ∀ i : Fin S, StrictAnti (eps i))
    (heps_lim : ∀ i : Fin S, Tendsto (eps i) atTop (𝓝 0)) (hdot : ∀ i : Fin S, ∀ k : ℕ,
      ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
        MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0)
    (hcomp_roa : ∀ i : Fin S,
      IsCompact (roaSet (Gsub i) (fun w ↦ MvPolynomial.eval w.ofLp (V i)) (eps i 0))) :
    ODE.IsAsympStableOn (evalVec F) (daeManifold G) 0 ∧
      ODE.IsForwardInvariantOn (evalVec F) (daeManifold G) (stageSet idx G V eps 0) ∧
      ∀ z₀ ∈ stageSet idx G V eps 0, ∀ z : ℝ → EuclideanSpace ℝ (Fin m),
        ODE.IsGlobalForwardODESol (evalVec F) (daeManifold G) z₀ z → Tendsto z atTop (𝓝 0) := by
  have hres_eq : limitResidualSet idx G V 0 = {0} := by
    ext z; refine ⟨fun hz ↦ ?_, ?_⟩
    · have hsub0 : ∀ i : Fin S, subProj (idx i) z = 0 := fun i ↦ by
        by_contra hne; have hle : MvPolynomial.eval (subProj (idx i) z).ofLp (V i) ≤ 0 := hz.2 i
        linarith [hV_pos i _ (hGsub z hz.1 i) hne]
      ext a; obtain ⟨i, b, rfl⟩ := hcover a
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin (mSub i)) ↦ u b) (hsub0 i)
    · rintro rfl; refine ⟨hG0, fun i ↦ ?_⟩
      change MvPolynomial.eval (subProj (idx i) 0).ofLp (V i) ≤ 0
      rw [subProj_zero]; change MvPolynomial.eval 0 (V i) ≤ 0; rw [hV0 i]
  obtain ⟨hset_stab, hinv0, hattract⟩ := setAsympStable_of_vectorLyapunov_tendsto_limit
    (epsStar := 0) hdecomp hGsub heps_anti (fun i ↦ heps_lim i) hdot (isCompact_stageSet hGsub
      hcover hcomp_roa) (fun _ k ↦ isCompact_stageSlice fun j ↦ (hcomp_roa j.1).of_isClosed_subset
      ((isClosed_daeManifold _).inter (isClosed_Iic.preimage (continuous_eval_poly (V j.1))))
      fun _ hu ↦ ⟨hu.1, hu.2.trans ((heps_anti j.1).antitone (Nat.zero_le k))⟩)
    (hres_eq ▸ Set.singleton_nonempty 0)
  rw [hres_eq] at hset_stab hattract
  refine ⟨ODE.isSetAsympStableOn_singleton_iff.mp hset_stab, hinv0, fun z₀ hz₀ z hz ↦ ?_⟩
  simpa [Metric.infDist_singleton, tendsto_iff_dist_tendsto_zero] using hattract z₀ hz₀ z hz

end Lemma1Theorems
end StageDomainsAndLemma1

/-! ## 3. Distributed SOS Relaxation, Putinar Completeness, and Overlapping Witness -/

section SOSRelaxation

/-- Stage-wise distributed SOS relaxation on `Fin (mBar mSub Hpair i)`. -/
def stageSliceSOSSynth {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ)
    (η : ℝ) : Prop := ∃ (σ₀ : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ) (σ : ↥(nbrSet Hpair i) →
    MvPolynomial (Fin (mBar mSub Hpair i)) ℝ) (lam : (j : ↥(nbrSet Hpair i)) → Fin (pSub j.1) →
    MvPolynomial (Fin (mBar mSub Hpair i)) ℝ), IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧
    -nbrDotV mSub Fsub Hpair V i - MvPolynomial.C η - σ₀ * (liftSubPoly mSub Hpair i i
      (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C (eps i (k + 1))) -
    ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2
      (V j.1)) - ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1), lam j r * liftSubPoly mSub Hpair i
      j.1 j.2 (Gsub j.1 r) ∈ sosCone (mBar mSub Hpair i)

theorem stageSliceSOSSynth_def {S : ℕ} (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ)
    (η : ℝ) : stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η = ∃ (σ₀ : MvPolynomial (Fin
      (mBar mSub Hpair i)) ℝ) (σ : ↥(nbrSet Hpair i) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ)
      (lam : (j : ↥(nbrSet Hpair i)) → Fin (pSub j.1) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ),
      IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ -nbrDotV mSub Fsub Hpair V i - MvPolynomial.C η -
        σ₀ * (liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C
          (eps i (k + 1))) - ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps j.1 k) -
          liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) - ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin
          (pSub j.1), lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) ∈
          sosCone (mBar mSub Hpair i) := rfl

section SOSTheorems

variable {S : ℕ} {mSub pSub : Fin S → ℕ}
  {Fsub : (i : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ}
  {Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ}
  {V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ}

@[grind =] theorem stageSliceSOSSynth_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} {η : ℝ} :
    stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η ↔ ∃ (σ₀ : MvPolynomial (Fin
      (mBar mSub Hpair i)) ℝ) (σ : ↥(nbrSet Hpair i) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ)
      (lam : (j : ↥(nbrSet Hpair i)) → Fin (pSub j.1) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ),
      IsSumSq σ₀ ∧ (∀ j, IsSumSq (σ j)) ∧ -nbrDotV mSub Fsub Hpair V i - MvPolynomial.C η -
        σ₀ * (liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C
          (eps i (k + 1))) - ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps j.1 k) -
          liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) - ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin
          (pSub j.1), lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) ∈
          sosCone (mBar mSub Hpair i) := Iff.rfl

/-- Quantitative soundness of `stageSliceSOSSynth`: `nbrDotV ≤ -η` everywhere on `stageSlice`. -/
theorem stageSlice_le_neg_of_sos {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} {η : ℝ}
    (hsos : stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η)
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))}
    (hw : w ∈ stageSlice mSub Gsub Hpair V eps i k) :
    MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) ≤ -η := by
  obtain ⟨σ₀, σ, lam, hσ₀, hσ, hcone⟩ := hsos
  have hnn := MvPolynomial.isSumSq_eval_nonneg (mem_sosCone_iff.mp hcone) w.ofLp
  have h0 := mul_nonneg (MvPolynomial.isSumSq_eval_nonneg hσ₀ w.ofLp) (sub_nonneg.mpr hw.1)
  have h1 : 0 ≤ ∑ j : ↥(nbrSet Hpair i), MvPolynomial.eval w.ofLp (σ j) *
      (eps j.1 k - MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (V j.1)) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hσ j) w.ofLp) (sub_nonneg.mpr (hw.2.1 j))
  have h2 : (∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1), MvPolynomial.eval w.ofLp (lam j r) *
      MvPolynomial.eval (nbrBlock i j.1 j.2 w).ofLp (Gsub j.1 r)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [mem_daeManifold_iff_eval.mp (hw.2.2 j) r, mul_zero]
  simp only [map_sub, map_neg, map_mul, map_sum, eval_C, eval_liftSubPoly] at hnn; linarith
/-- Strict negativity of `nbrDotV` on `stageSlice` from a feasible SOS certificate with `0 < η`. -/
theorem stageSlice_neg_of_sos {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} {η : ℝ} (hη : 0 < η)
    (hsos : stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η)
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))}
    (hw : w ∈ stageSlice mSub Gsub Hpair V eps i k) :
    MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < 0 :=
  lt_of_le_of_lt (stageSlice_le_neg_of_sos hsos hw) (neg_lt_zero.mpr hη)
private lemma isSumSq_C {m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin m) ℝ) :=
  ⟨MvPolynomial.C (Real.sqrt r), by rw [← map_mul, Real.mul_self_sqrt hr]⟩ |> IsSquare.isSumSq

/-- Monotonicity of `stageSliceSOSSynth` under tightening stage bounds. -/
theorem stageSliceSOSSynth_mono_nextEps {eps₁ eps₂ : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} {η : ℝ}
    (hk : ∀ j ∈ nbrSet Hpair i, eps₂ j k ≤ eps₁ j k) (hnext : eps₁ i (k + 1) ≤ eps₂ i (k + 1))
    (hsos : stageSliceSOSSynth mSub Fsub Gsub Hpair V eps₁ i k η) :
    stageSliceSOSSynth mSub Fsub Gsub Hpair V eps₂ i k η := by
  obtain ⟨σ₀, σ, lam, hσ₀, hσ, hcone⟩ := hsos
  refine ⟨σ₀, σ, lam, hσ₀, hσ, mem_sosCone_iff.mpr ?_⟩
  rw [show -nbrDotV mSub Fsub Hpair V i - MvPolynomial.C η - σ₀ * (liftSubPoly mSub Hpair i i
      (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C (eps₂ i (k + 1))) -
      ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps₂ j.1 k) - liftSubPoly mSub Hpair i
        j.1 j.2 (V j.1)) - ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1), lam j r *
        liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) = (-nbrDotV mSub Fsub Hpair V i -
      MvPolynomial.C η - σ₀ * (liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) -
        MvPolynomial.C (eps₁ i (k + 1))) - ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C
        (eps₁ j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) - ∑ j : ↥(nbrSet Hpair i),
        ∑ r : Fin (pSub j.1), lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r)) +
      MvPolynomial.C (eps₂ i (k + 1) - eps₁ i (k + 1)) * σ₀ + ∑ j : ↥(nbrSet Hpair i),
        MvPolynomial.C (eps₁ j.1 k - eps₂ j.1 k) * σ j by
    simp only [map_sub, mul_sub, sub_mul]; simp_rw [mul_comm (σ _)]
    simp only [Finset.sum_sub_distrib]; ring]
  exact ((mem_sosCone_iff.mp hcone).add ((isSumSq_C (sub_nonneg.mpr hnext)).mul hσ₀)).add
    (IsSumSq.sum fun j _ ↦ (isSumSq_C (sub_nonneg.mpr (hk j.1 j.2))).mul (hσ j))

/-- Canonical enumeration of `nbrSet Hpair i`. -/
noncomputable def nbrSetEquiv {S : ℕ} {mSub : Fin S → ℕ}
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) : Fin (nbrSet Hpair i).card ≃ ↥(nbrSet Hpair i) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (nbrSet Hpair i))).symm

/-- Canonical enumeration of all neighbor subsystem equality constraints. -/
noncomputable def nbrGEquiv {S : ℕ} {mSub : Fin S → ℕ} (pSub : Fin S → ℕ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (i : Fin S) :
    Fin (∑ j : ↥(nbrSet Hpair i), pSub j.1) ≃ (j : ↥(nbrSet Hpair i)) × Fin (pSub j.1) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm

/-- Quadratic-module generator family for `stageSlice mSub Gsub Hpair V eps i k`. -/
noncomputable def stageSliceQuadGen (mSub : Fin S → ℕ) {pSub : Fin S → ℕ}
    (Gsub : (i : Fin S) → Fin (pSub i) → MvPolynomial (Fin (mSub i)) ℝ)
    (Hpair : (i j : Fin S) → Fin (mSub i) → MvPolynomial (Fin (mSub i) ⊕ Fin (mSub j)) ℝ)
    (V : (i : Fin S) → MvPolynomial (Fin (mSub i)) ℝ) (eps : Fin S → ℕ → ℝ) (i : Fin S) (k : ℕ) :
    Fin (((nbrSet Hpair i).card + 1) + ((∑ j : ↥(nbrSet Hpair i), pSub j.1) +
        (∑ j : ↥(nbrSet Hpair i), pSub j.1))) → MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i
  let gV := Fin.cons (liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) -
    MvPolynomial.C (eps i (k + 1))) fun a ↦ MvPolynomial.C (eps (eN a).1 k) -
      liftSubPoly mSub Hpair i (eN a).1 (eN a).2 (V (eN a).1)
  let gG := fun b ↦ liftSubPoly mSub Hpair i (eG b).1.1 (eG b).1.2 (Gsub (eG b).1.1 (eG b).2)
  Sum.elim gV (Sum.elim gG (-gG) ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv.symm

private lemma stageSliceQuadGen_inl_zero {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} :
    stageSliceQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inl 0)) =
      liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C (eps i (k + 1)) :=
  by dsimp only [stageSliceQuadGen, Function.comp_apply]; rw [Equiv.symm_apply_apply]; rfl
private lemma stageSliceQuadGen_inl_succ {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (a : Fin (nbrSet Hpair i).card) : stageSliceQuadGen mSub Gsub Hpair V eps i k
      (finSumFinEquiv (Sum.inl (Fin.succ a))) = MvPolynomial.C (eps (nbrSetEquiv Hpair i a).1 k) -
      liftSubPoly mSub Hpair i (nbrSetEquiv Hpair i a).1 (nbrSetEquiv Hpair i a).2
        (V (nbrSetEquiv Hpair i a).1) := by
  dsimp only [stageSliceQuadGen, Function.comp_apply]; rw [Equiv.symm_apply_apply]; rfl
private lemma stageSliceQuadGen_inr_inl {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (b : Fin (∑ j : ↥(nbrSet Hpair i), pSub j.1)) : stageSliceQuadGen mSub Gsub Hpair V eps i k
      (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) = liftSubPoly mSub Hpair i
      (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).1.2
      (Gsub (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).2) := by
  dsimp only [stageSliceQuadGen, Function.comp_apply]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply]; rfl
private lemma stageSliceQuadGen_inr_inr {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    (b : Fin (∑ j : ↥(nbrSet Hpair i), pSub j.1)) : stageSliceQuadGen mSub Gsub Hpair V eps i k
      (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b)))) = -liftSubPoly mSub Hpair i
      (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).1.2
      (Gsub (nbrGEquiv pSub Hpair i b).1.1 (nbrGEquiv pSub Hpair i b).2) := by
  dsimp only [stageSliceQuadGen, Function.comp_apply]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply]; rfl

/-- Nonnegativity of all `stageSliceQuadGen` generators characterizes membership in `stageSlice`. -/
theorem forall_eval_nonneg_stageSliceQuadGen_iff {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i))} :
    (∀ l, 0 ≤ MvPolynomial.eval w.ofLp (stageSliceQuadGen mSub Gsub Hpair V eps i k l)) ↔
      w ∈ stageSlice mSub Gsub Hpair V eps i k := by
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i; constructor
  · intro h; refine ⟨?_, fun j ↦ ?_, fun j ↦ mem_daeManifold_iff_eval.mpr fun r ↦ ?_⟩
    · have h0 := h (finSumFinEquiv (Sum.inl 0))
      rw [stageSliceQuadGen_inl_zero, map_sub, eval_C, eval_liftSubPoly, sub_nonneg] at h0; exact h0
    · have hj := h (finSumFinEquiv (Sum.inl (Fin.succ (eN.symm j))))
      rw [stageSliceQuadGen_inl_succ, Equiv.apply_symm_apply] at hj; simpa [sub_nonneg] using hj
    · have hp := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (eG.symm ⟨j, r⟩)))))
      have hn := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (eG.symm ⟨j, r⟩)))))
      rw [stageSliceQuadGen_inr_inl, Equiv.apply_symm_apply, eval_liftSubPoly] at hp
      rw [stageSliceQuadGen_inr_inr, Equiv.apply_symm_apply, map_neg, eval_liftSubPoly,
        Left.nonneg_neg_iff] at hn; exact le_antisymm hn hp
  · intro hw l; obtain ⟨a | c, rfl⟩ := finSumFinEquiv.surjective l
    · obtain rfl | ⟨a', rfl⟩ := Fin.eq_zero_or_eq_succ a
      · rw [stageSliceQuadGen_inl_zero, map_sub, eval_C, eval_liftSubPoly, sub_nonneg]; exact hw.1
      · rw [stageSliceQuadGen_inl_succ, map_sub, eval_C, eval_liftSubPoly, sub_nonneg]
        exact hw.2.1 (eN a')
    · obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective c
      · rw [stageSliceQuadGen_inr_inl, eval_liftSubPoly, mem_daeManifold_iff_eval.mp
          (hw.2.2 (eG b).1) (eG b).2]
      · rw [stageSliceQuadGen_inr_inr, map_neg, eval_liftSubPoly, mem_daeManifold_iff_eval.mp
          (hw.2.2 (eG b).1) (eG b).2, neg_zero]

/-- Any `-nbrDotV - C η` in `finQuadraticModule (stageSliceQuadGen ...)` yields SOS. -/
theorem stageSliceSOSSynth_of_mem_finQuadraticModule {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {η : ℝ} (hmem : -nbrDotV mSub Fsub Hpair V i - MvPolynomial.C η ∈
      finQuadraticModule (stageSliceQuadGen mSub Gsub Hpair V eps i k)) :
    stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η := by
  obtain ⟨s₀, s, _, hs, hsum⟩ := hmem
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i
  let σ₀ := s (finSumFinEquiv (Sum.inl 0))
  let σ := fun j : ↥(nbrSet Hpair i) ↦ s (finSumFinEquiv (Sum.inl (Fin.succ (eN.symm j))))
  let lam := fun (j : ↥(nbrSet Hpair i)) (r : Fin (pSub j.1)) ↦ s (finSumFinEquiv (Sum.inr
    (finSumFinEquiv (Sum.inl (eG.symm ⟨j, r⟩))))) - s (finSumFinEquiv (Sum.inr (finSumFinEquiv
      (Sum.inr (eG.symm ⟨j, r⟩)))))
  refine ⟨σ₀, σ, lam, hs _, fun j ↦ hs _, mem_sosCone_iff.mpr ?_⟩
  have hsum_eq : ∑ l, s l * stageSliceQuadGen mSub Gsub Hpair V eps i k l =
      σ₀ * (liftSubPoly mSub Hpair i i (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C
        (eps i (k + 1))) + ∑ j : ↥(nbrSet Hpair i), σ j * (MvPolynomial.C (eps j.1 k) -
        liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) + ∑ j : ↥(nbrSet Hpair i),
        ∑ r : Fin (pSub j.1), lam j r * liftSubPoly mSub Hpair i j.1 j.2 (Gsub j.1 r) := by
    rw [← Equiv.sum_comp finSumFinEquiv (fun l ↦ s l * stageSliceQuadGen mSub Gsub Hpair V eps i k
        l), Fintype.sum_sum_type, Fin.sum_univ_succ, stageSliceQuadGen_inl_zero]; congr 1
    · congr 1; exact Fintype.sum_equiv eN _ (fun j ↦ σ j * (MvPolynomial.C (eps j.1 k) -
        liftSubPoly mSub Hpair i j.1 j.2 (V j.1))) fun a ↦ by
        rw [stageSliceQuadGen_inl_succ]; simp [σ, eN]
    · rw [← Equiv.sum_comp finSumFinEquiv (fun c ↦ s (finSumFinEquiv (Sum.inr c)) *
          stageSliceQuadGen mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inr c))),
        Fintype.sum_sum_type, ← Finset.sum_add_distrib, show (∑ b : Fin (∑ j : ↥(nbrSet Hpair i),
          pSub j.1), (s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) * stageSliceQuadGen
            mSub Gsub Hpair V eps i k (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) +
          s (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b)))) * stageSliceQuadGen mSub Gsub
            Hpair V eps i k (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b)))))) = ∑ b, (s
          (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)))) - s (finSumFinEquiv (Sum.inr
            (finSumFinEquiv (Sum.inr b))))) * liftSubPoly mSub Hpair i (eG b).1.1 (eG b).1.2
          (Gsub (eG b).1.1 (eG b).2) from Finset.sum_congr rfl fun b _ ↦ by
          rw [stageSliceQuadGen_inr_inl, stageSliceQuadGen_inr_inr]; ring,
        Fintype.sum_equiv eG _ (fun p ↦ lam p.1 p.2 * liftSubPoly mSub Hpair i p.1.1 p.1.2
          (Gsub p.1.1 p.2)) (fun b ↦ by dsimp only [lam, eG]; simp only [Sigma.eta,
          Equiv.symm_apply_apply]), Fintype.sum_sigma]
  rwa [show -nbrDotV mSub Fsub Hpair V i - MvPolynomial.C η - σ₀ * (liftSubPoly mSub Hpair i i
      (mem_nbrSet_self Hpair i) (V i) - MvPolynomial.C (eps i (k + 1))) - ∑ j : ↥(nbrSet Hpair i),
      σ j * (MvPolynomial.C (eps j.1 k) - liftSubPoly mSub Hpair i j.1 j.2 (V j.1)) -
      ∑ j : ↥(nbrSet Hpair i), ∑ r : Fin (pSub j.1), lam j r * liftSubPoly mSub Hpair i j.1 j.2
        (Gsub j.1 r) = s₀ from by rw [hsum, hsum_eq]; ring]

/-- **Putinar completeness for `stageSliceSOSSynth` with a compact witness**. -/
theorem exists_sos_of_stageSlice_neg_of_compact_witness {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ}
    {η : ℝ} {u : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ}
    (hu_mem : u ∈ finQuadraticModule (stageSliceQuadGen mSub Gsub Hpair V eps i k))
    (hu_comp : IsCompact {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) |
      0 ≤ MvPolynomial.eval w.ofLp u}) (hneg : ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < -η) :
    stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η := by
  refine stageSliceSOSSynth_of_mem_finQuadraticModule (putinar_compact_witness_euclidean
    (stageSliceQuadGen mSub Gsub Hpair V eps i k) hu_mem hu_comp fun w hw ↦ ?_)
  have hlt := hneg w (forall_eval_nonneg_stageSliceQuadGen_iff.mp hw)
  simp only [map_sub, map_neg, eval_C]; linarith

private lemma isSumSq_rename {m n : ℕ} (f : Fin m → Fin n) {p : MvPolynomial (Fin m) ℝ}
    (hp : IsSumSq p) : IsSumSq (MvPolynomial.rename f p) := by
  obtain ⟨r, H, rfl⟩ := isSumSq_iff_exists_fin_sq.mp hp; rw [map_sum]
  exact IsSumSq.sum fun i _ ↦ (map_pow (MvPolynomial.rename f) (H i) 2).symm ▸
    (IsSquare.sq (MvPolynomial.rename f (H i))).isSumSq

/-- **Putinar completeness for `stageSliceSOSSynth`** from subsystem sphere witnesses. -/
theorem exists_sos_of_stageSlice_neg {eps : Fin S → ℕ → ℝ} {i : Fin S} {k : ℕ} {η : ℝ}
    (hsphere : ∀ j : ↥(nbrSet Hpair i), ∃ N : ℕ, (N : MvPolynomial (Fin (mSub j.1)) ℝ) -
      ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2 ∈ finQuadraticModule (Fin.cons (MvPolynomial.C
        (eps j.1 k) - V j.1) (Sum.elim (Gsub j.1) (-Gsub j.1) ∘ finSumFinEquiv.symm)))
    (hneg : ∀ w ∈ stageSlice mSub Gsub Hpair V eps i k,
      MvPolynomial.eval w.ofLp (nbrDotV mSub Fsub Hpair V i) < -η) :
    stageSliceSOSSynth mSub Fsub Gsub Hpair V eps i k η := by
  choose N hN using hsphere; let gAll := stageSliceQuadGen mSub Gsub Hpair V eps i k
  let M := AddSubmonoid.quadraticModuleClosure (Set.range gAll)
  have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range gAll)
  let eN := nbrSetEquiv Hpair i; let eG := nbrGEquiv pSub Hpair i
  have hsub_mem : ∀ j : ↥(nbrSet Hpair i), liftSubPoly mSub Hpair i j.1 j.2 ((N j : MvPolynomial
      (Fin (mSub j.1)) ℝ) - ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2) ∈ M := fun j ↦ by
    obtain ⟨s₀, s, hs₀, hs, hq⟩ := hN j; rw [hq, liftSubPoly_def, map_add, map_sum]
    refine M.add_mem (hM.mem_of_isSumSq (isSumSq_rename _ hs₀)) (sum_mem fun l _ ↦ ?_)
    rw [map_mul]; refine hM.isSumSq_mul_mem (isSumSq_rename _ (hs l))
      (AddSubmonoid.subset_quadraticModuleClosure _ ?_)
    obtain rfl | ⟨l', rfl⟩ := Fin.eq_zero_or_eq_succ l
    · refine ⟨finSumFinEquiv (Sum.inl (Fin.succ (eN.symm j))), ?_⟩; dsimp only [gAll, eN]
      rw [stageSliceQuadGen_inl_succ, Equiv.apply_symm_apply]; simp [liftSubPoly_def]
    · obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective l'
      · refine ⟨finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (eG.symm ⟨j, r⟩)))), ?_⟩
        dsimp only [gAll, eG]; rw [stageSliceQuadGen_inr_inl, Equiv.apply_symm_apply]
        simp [liftSubPoly_def]
      · refine ⟨finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (eG.symm ⟨j, r⟩)))), ?_⟩
        dsimp only [gAll, eG]; rw [stageSliceQuadGen_inr_inr, Equiv.apply_symm_apply]
        simp only [liftSubPoly_def, Fin.cons_succ, Function.comp_apply, Equiv.symm_apply_apply,
          Sum.elim_inr, Pi.neg_apply, map_neg]
  let Ntot : ℕ := ∑ j : ↥(nbrSet Hpair i), N j
  let u : MvPolynomial (Fin (mBar mSub Hpair i)) ℝ :=
    MvPolynomial.C (Ntot : ℝ) - ∑ b : Fin (mBar mSub Hpair i), MvPolynomial.X b ^ 2
  have hu_eq : (∑ j : ↥(nbrSet Hpair i), liftSubPoly mSub Hpair i j.1 j.2 ((N j : MvPolynomial
      (Fin (mSub j.1)) ℝ) - ∑ a : Fin (mSub j.1), MvPolynomial.X a ^ 2)) = u := by
    simp only [liftSubPoly_def, map_sub, map_natCast, map_sum, map_pow, MvPolynomial.rename_X,
      Finset.sum_sub_distrib, Ntot, u]; congr 1
    · rw [← Nat.cast_sum, ← map_natCast MvPolynomial.C]
    · rw [← Fintype.sum_sigma (f := fun p : (j : ↥(nbrSet Hpair i)) × Fin (mSub j.1) ↦
        MvPolynomial.X (nbrCoordEquiv mSub Hpair i p) ^ 2)]
      exact Fintype.sum_equiv (nbrCoordEquiv mSub Hpair i) _ _ fun _ ↦ rfl
  have hu_mem : u ∈ finQuadraticModule gAll := by
    rw [finQuadraticModule_eq_quadraticModuleClosure, ← hu_eq]; exact sum_mem fun j _ ↦ hsub_mem j
  have hu_comp : IsCompact {w : EuclideanSpace ℝ (Fin (mBar mSub Hpair i)) |
      0 ≤ MvPolynomial.eval w.ofLp u} := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 (Real.sqrt Ntot))
      (isClosed_Ici.preimage (continuous_eval_poly u)) fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    have hnorm : ‖w‖ ^ 2 = ∑ b : Fin (mBar mSub Hpair i), MvPolynomial.eval w.ofLp (X b ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun b _ ↦ by simp [sq_abs]
    simp only [Set.mem_ofPred_eq, u, map_sub, map_sum, eval_C] at hw
    rw [hnorm, Real.sq_sqrt (Nat.cast_nonneg Ntot)]; linarith
  exact exists_sos_of_stageSlice_neg_of_compact_witness hu_mem hu_comp hneg

end SOSTheorems

/-! ### Concrete 2-Subsystem Overlapping Nonlinear DAE Witness (`S = 2, m = 3, q = 1`) -/

section OverlappingWitness

/-- Subsystem dimensions for the 2-subsystem overlapping circle DAE (`m₀ = m₁ = 2`). -/
abbrev overlapCircleMSub : Fin 2 → ℕ := fun _ ↦ 2
/-- Subsystem algebraic constraint counts (`p₀ = 1`, `p₁ = 0`). -/
abbrev overlapCirclePSub : Fin 2 → ℕ := ![1, 0]
/-- Embedding of subsystem `i` coordinates into `Fin 3`, overlapping at coordinate `0`. -/
def overlapCircleIdx (i : Fin 2) : Fin (overlapCircleMSub i) ↪ Fin 3 :=
  ⟨fun a ↦ if a = 0 then 0 else if i = 0 then 1 else 2,
    fun a b hab ↦ by fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all⟩
/-- Full algebraic constraint `z₀² + z₁² - 2 z₁ = 0` for the circle DAE. -/
noncomputable def overlapCircleG : Fin 1 → MvPolynomial (Fin 3) ℝ :=
  fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 2 * X 1
/-- Full polynomial vector field for the 2-subsystem overlapping circle DAE. -/
noncomputable def overlapCircleF : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![-X 0 + X 0 * X 1 + C (1 / 4) * (1 - X 1) * X 0 * X 2 ^ 2,
    -X 0 ^ 2 + C (1 / 4) * X 0 ^ 2 * X 2 ^ 2, -X 2]
/-- Isolated subsystem vector fields `F_i` for the overlapping circle DAE. -/
noncomputable def overlapCircleFsub (i : Fin 2) (a : Fin (overlapCircleMSub i)) :
    MvPolynomial (Fin (overlapCircleMSub i)) ℝ :=
  if i = 0 then if a = 0 then -X 0 + X 0 * X 1 else -X 0 ^ 2 else if a = 0 then -X 0 else -X 1
/-- Subsystem algebraic constraint polynomials `G_i` for the overlapping circle DAE. -/
noncomputable def overlapCircleGsub (i : Fin 2) (_ : Fin (overlapCirclePSub i)) :
    MvPolynomial (Fin (overlapCircleMSub i)) ℝ :=
  if i = 0 then X 0 ^ 2 + X 1 ^ 2 - 2 * X 1 else 0
/-- Pairwise interaction polynomials `H_{ij}` for the overlapping circle DAE. -/
noncomputable def overlapCircleHpair (i j : Fin 2) (a : Fin (overlapCircleMSub i)) :
    MvPolynomial (Fin (overlapCircleMSub i) ⊕ Fin (overlapCircleMSub j)) ℝ :=
  if i = 0 ∧ j = 1 then if a = 0 then C (1 / 4) * (1 - X (Sum.inl 1)) * X (Sum.inl 0) *
    X (Sum.inr 1) ^ 2 else C (1 / 4) * X (Sum.inl 0) ^ 2 * X (Sum.inr 1) ^ 2
  else if i = 1 ∧ j = 0 then if a = 0 then X (Sum.inl 0) * X (Sum.inr 1) + C (1 / 4) *
    (1 - X (Sum.inr 1)) * X (Sum.inl 0) * X (Sum.inl 1) ^ 2 else 0 else 0
/-- Quadratic subsystem Lyapunov polynomials `V_i(z_i) = z_{i,0}² + z_{i,1}²`. -/
noncomputable def overlapCircleV : (i : Fin 2) → MvPolynomial (Fin (overlapCircleMSub i)) ℝ :=
  fun _ ↦ X 0 ^ 2 + X 1 ^ 2
/-- Decreasing geometric stage thresholds `ε_i^k = 2^{-k}` for the overlapping circle DAE. -/
noncomputable def overlapCircleEps : Fin 2 → ℕ → ℝ := fun _ k ↦ (1 / 2 : ℝ) ^ k

private lemma overlapCircle_mem_nbrSet (i j : Fin 2) : j ∈ nbrSet overlapCircleHpair i := by
  let z0 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let z1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  fin_cases i <;> fin_cases j
  · exact mem_nbrSet_self overlapCircleHpair 0
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z0, z1, 0, by simp [overlapCircleHpair, z0, z1]⟩)
  · exact mem_nbrSet_iff.mpr (Or.inr ⟨z0, z1, 0, by simp [overlapCircleHpair, z0, z1]⟩)
  · exact mem_nbrSet_self overlapCircleHpair 1

/-- Exact decomposition of `overlapCircleF` into `overlapCircleFsub` plus `fullInteractionPoly`. -/
theorem overlapCircle_hdecomp (z : EuclideanSpace ℝ (Fin 3)) (_hz : z ∈ daeManifold overlapCircleG)
    (i : Fin 2) (a : Fin (overlapCircleMSub i)) :
    MvPolynomial.eval z.ofLp (MvPolynomial.rename (overlapCircleIdx i) (overlapCircleFsub i a) +
        fullInteractionPoly overlapCircleIdx overlapCircleHpair i a) =
      MvPolynomial.eval z.ofLp (overlapCircleF (overlapCircleIdx i a)) := by
  rw [map_add, MvPolynomial.eval_rename, eval_fullInteractionPoly]
  fin_cases i <;> fin_cases a <;>
    simp [overlapCircleFsub, overlapCircleF, overlapCircleHpair, overlapCircleIdx, Fin.sum_univ_two]
  ring

private lemma overlapCircle_sum_nbr {α : Type*} [AddCommMonoid α] (i : Fin 2)
    (g : (j : Fin 2) → j ∈ nbrSet overlapCircleHpair i → α) : (∑ j : ↥(nbrSet overlapCircleHpair i),
      g j.1 j.2) = g 0 (overlapCircle_mem_nbrSet i 0) + g 1 (overlapCircle_mem_nbrSet i 1) := by
  let e : ↥(nbrSet overlapCircleHpair i) ≃ Fin 2 :=
    ⟨Subtype.val, fun j ↦ ⟨j, overlapCircle_mem_nbrSet i j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e (fun j : ↥(nbrSet overlapCircleHpair i) ↦ g j.1 j.2)
    (fun j ↦ g j (overlapCircle_mem_nbrSet i j)) (fun _ ↦ rfl), Fin.sum_univ_two]
private lemma sum_fin_one {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    (∑ r : Fin n, f r) = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by subst hn; simp
private lemma sum_fin_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 0) (f : Fin n → α) :
    (∑ r : Fin n, f r) = 0 := by subst hn; simp
private lemma pderiv_overlapCircleV (i a : Fin 2) : pderiv a (overlapCircleV i) = 2 * X a :=
  by fin_cases a <;> simp [overlapCircleV, pderiv_X]
private lemma isSumSq_const_mul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Fin m) ℝ}
    (hp : IsSumSq p) : IsSumSq (C c * p) := (isSumSq_C hc).mul hp

/-- Explicit SOS certificate witnessing `stageSliceSOSSynth` at every stage `k` for both
overlapping subsystems of the circle DAE. -/
theorem overlapCircle_stageSliceSOSSynth (i : Fin 2) (k : ℕ) :
    stageSliceSOSSynth overlapCircleMSub overlapCircleFsub overlapCircleGsub overlapCircleHpair
      overlapCircleV overlapCircleEps i k ((3 / 4 : ℝ) * (1 / 2) ^ (k + 1)) := by
  let a : ℝ := (1 / 2 : ℝ) ^ (k + 1); let b : ℝ := (1 / 2 : ℝ) ^ k
  have ha_pos : 0 < a := by positivity
  have hb_le : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hba : b - a = a := by simp only [a, b, pow_succ]; ring
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · let h0 := overlapCircle_mem_nbrSet 0 0; let h1 := overlapCircle_mem_nbrSet 0 1
    let x₀ := liftSubPoly overlapCircleMSub overlapCircleHpair 0 0 h0 (X 0)
    let x₁ := liftSubPoly overlapCircleMSub overlapCircleHpair 0 0 h0 (X 1)
    let y₀ := liftSubPoly overlapCircleMSub overlapCircleHpair 0 1 h1 (X 0)
    let V0 := liftSubPoly overlapCircleMSub overlapCircleHpair 0 0 h0 (overlapCircleV 0)
    let σ₀ := C (3 / 2 * (3 / 4 + 1 / 4 * (1 - b))) + C (3 / 8 / a) * (C b - V0) ^ 2
    let σ_fin : Fin 2 → MvPolynomial (Fin (mBar overlapCircleMSub overlapCircleHpair 0)) ℝ :=
      ![C (3 / 8 * a) + C (3 / 8 / a) * (V0 - C a) ^ 2, C (1 / 2 : ℝ) * x₀ ^ 2]
    let lam_fin : (j : Fin 2) → Fin (overlapCirclePSub j) →
        MvPolynomial (Fin (mBar overlapCircleMSub overlapCircleHpair 0)) ℝ
      | 0 => fun _ ↦ C (3 / 4 : ℝ) * (x₁ + C (1 / 2 : ℝ) * V0)
      | 1 => Fin.elim0
    refine ⟨σ₀, fun j ↦ σ_fin j.1, fun j r ↦ lam_fin j.1 r, (isSumSq_C (by linarith)).add
      (isSumSq_const_mul (by positivity) (IsSquare.sq _).isSumSq), fun j ↦ ?_,
      mem_sosCone_iff.mpr ?_⟩
    · rcases j with ⟨j, _⟩; fin_cases j
      · exact (isSumSq_C (by positivity)).add (isSumSq_const_mul (by positivity)
          (IsSquare.sq _).isSumSq)
      · exact isSumSq_const_mul (by norm_num) (IsSquare.sq _).isSumSq
    · have hsq : IsSumSq (C (3 / 8 * a + 3 / 8 * a * (1 - b)) + C (1 / 2 * (1 - b)) * x₀ ^ 2 +
          C (1 / 2 : ℝ) * (x₀ * y₀) ^ 2) :=
        ((isSumSq_C (by nlinarith)).add (isSumSq_const_mul (by linarith)
          (IsSquare.sq _).isSumSq)).add (isSumSq_const_mul (by norm_num) (IsSquare.sq _).isSumSq)
      refine (congrArg IsSumSq ?_).mpr hsq; apply MvPolynomial.funext; intro u
      let w : EuclideanSpace ℝ (Fin (mBar overlapCircleMSub overlapCircleHpair 0)) :=
        (EuclideanSpace.equiv _ ℝ).symm u
      change MvPolynomial.eval w.ofLp _ = MvPolynomial.eval w.ofLp _; dsimp only [overlapCircleEps]
      simp only [map_sub, map_neg, map_add, map_mul, map_sum, eval_C, eval_nbrDotV,
        pderiv_overlapCircleV, Fin.sum_univ_two]
      rw [overlapCircle_sum_nbr 0 (fun j hj ↦ MvPolynomial.eval w.ofLp (σ_fin j) * ((1 / 2 : ℝ) ^ k
          - MvPolynomial.eval w.ofLp (liftSubPoly overlapCircleMSub overlapCircleHpair 0 j hj
            (overlapCircleV j)))), overlapCircle_sum_nbr 0 (fun j hj ↦ ∑ r : Fin
          (overlapCirclePSub j), MvPolynomial.eval w.ofLp (lam_fin j r) * MvPolynomial.eval w.ofLp
          (liftSubPoly overlapCircleMSub overlapCircleHpair 0 j hj (overlapCircleGsub j r))),
        overlapCircle_sum_nbr 0 (fun j hj ↦ if j = 0 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
          (nbrBlock 0 0 h0 w).ofLp (nbrBlock 0 j hj w).ofLp) (overlapCircleHpair 0 j 0)),
        overlapCircle_sum_nbr 0 (fun j hj ↦ if j = 0 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
          (nbrBlock 0 0 h0 w).ofLp (nbrBlock 0 j hj w).ofLp) (overlapCircleHpair 0 j 1)),
        sum_fin_one (rfl : overlapCirclePSub 0 = 1), sum_fin_zero (rfl : overlapCirclePSub 1 = 0)]
      simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, add_zero, zero_add, σ₀, σ_fin,
        lam_fin, V0, x₀, x₁, y₀, overlapCircleV, overlapCircleFsub, overlapCircleGsub,
        overlapCircleHpair, eval_liftSubPoly, eval_X, nbrBlock_ofLp, Sum.elim_inl, Sum.elim_inr,
        map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [a, b]; rw [pow_succ]; field_simp; ring
  · let h0 := overlapCircle_mem_nbrSet 1 0; let h1 := overlapCircle_mem_nbrSet 1 1
    let x₀ := liftSubPoly overlapCircleMSub overlapCircleHpair 1 0 h0 (X 0)
    let x₁ := liftSubPoly overlapCircleMSub overlapCircleHpair 1 0 h0 (X 1)
    let y₀ := liftSubPoly overlapCircleMSub overlapCircleHpair 1 1 h1 (X 0)
    let y₁ := liftSubPoly overlapCircleMSub overlapCircleHpair 1 1 h1 (X 1)
    let σ₀ : MvPolynomial (Fin (mBar overlapCircleMSub overlapCircleHpair 1)) ℝ := C (3 / 4 : ℝ)
    let σ_fin : Fin 2 → MvPolynomial (Fin (mBar overlapCircleMSub overlapCircleHpair 1)) ℝ :=
      ![y₀ ^ 2, C (1 / 2 : ℝ) * y₁ ^ 2]
    let lam_fin : (j : Fin 2) → Fin (overlapCirclePSub j) →
        MvPolynomial (Fin (mBar overlapCircleMSub overlapCircleHpair 1)) ℝ
      | 0 => fun _ ↦ y₀ ^ 2 - C (1 / 4 : ℝ) * y₀ ^ 2 * y₁ ^ 2
      | 1 => Fin.elim0
    refine ⟨σ₀, fun j ↦ σ_fin j.1, fun j r ↦ lam_fin j.1 r, isSumSq_C (by norm_num),
      fun j ↦ ?_, mem_sosCone_iff.mpr ?_⟩
    · rcases j with ⟨j, _⟩; fin_cases j
      · exact (IsSquare.sq _).isSumSq
      · exact isSumSq_const_mul (by norm_num) (IsSquare.sq _).isSumSq
    · have hsq : IsSumSq (C (1 / 4 + (1 - b)) * y₀ ^ 2 + C (3 / 4 + 1 / 2 * (1 - b)) * y₁ ^ 2 +
          C (1 / 2 : ℝ) * (y₁ ^ 2) ^ 2 + C (1 / 4 : ℝ) * (y₀ * x₀ * y₁) ^ 2 +
          C (1 / 4 : ℝ) * (y₀ * x₁ * y₁) ^ 2) :=
        ((((isSumSq_const_mul (by linarith) (IsSquare.sq _).isSumSq).add (isSumSq_const_mul
          (by linarith) (IsSquare.sq _).isSumSq)).add (isSumSq_const_mul (by norm_num)
          (IsSquare.sq _).isSumSq)).add (isSumSq_const_mul (by norm_num)
          (IsSquare.sq _).isSumSq)).add (isSumSq_const_mul (by norm_num) (IsSquare.sq _).isSumSq)
      refine (congrArg IsSumSq ?_).mpr hsq; apply MvPolynomial.funext; intro u
      let w : EuclideanSpace ℝ (Fin (mBar overlapCircleMSub overlapCircleHpair 1)) :=
        (EuclideanSpace.equiv _ ℝ).symm u
      change MvPolynomial.eval w.ofLp _ = MvPolynomial.eval w.ofLp _; dsimp only [overlapCircleEps]
      simp only [map_sub, map_neg, map_add, map_mul, map_sum, eval_C, eval_nbrDotV,
        pderiv_overlapCircleV, Fin.sum_univ_two]
      rw [overlapCircle_sum_nbr 1 (fun j hj ↦ MvPolynomial.eval w.ofLp (σ_fin j) * ((1 / 2 : ℝ) ^ k
          - MvPolynomial.eval w.ofLp (liftSubPoly overlapCircleMSub overlapCircleHpair 1 j hj
            (overlapCircleV j)))), overlapCircle_sum_nbr 1 (fun j hj ↦ ∑ r : Fin
          (overlapCirclePSub j), MvPolynomial.eval w.ofLp (lam_fin j r) * MvPolynomial.eval w.ofLp
          (liftSubPoly overlapCircleMSub overlapCircleHpair 1 j hj (overlapCircleGsub j r))),
        overlapCircle_sum_nbr 1 (fun j hj ↦ if j = 1 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
          (nbrBlock 1 1 h1 w).ofLp (nbrBlock 1 j hj w).ofLp) (overlapCircleHpair 1 j 0)),
        overlapCircle_sum_nbr 1 (fun j hj ↦ if j = 1 then (0 : ℝ) else MvPolynomial.eval (Sum.elim
          (nbrBlock 1 1 h1 w).ofLp (nbrBlock 1 j hj w).ofLp) (overlapCircleHpair 1 j 1)),
        sum_fin_one (rfl : overlapCirclePSub 0 = 1), sum_fin_zero (rfl : overlapCirclePSub 1 = 0)]
      simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, add_zero, σ₀, σ_fin, lam_fin,
        x₀, x₁, y₀, y₁, overlapCircleV, overlapCircleFsub, overlapCircleGsub, overlapCircleHpair,
        eval_liftSubPoly, eval_X, nbrBlock_ofLp, Sum.elim_inl, Sum.elim_inr, map_zero, map_sub,
        map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one]; dsimp only [b]; ring

/-- Non-degenerate initial point `z_test = (4/5, 2/5, 1/2) ≠ 0` inside `stageSet ... 0`. -/
noncomputable def overlapCircleZTest : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![4 / 5, 2 / 5, 1 / 2]
theorem overlapCircleZTest_ne_zero : overlapCircleZTest ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) h
  norm_num [overlapCircleZTest] at h2
theorem overlapCircleZTest_mem_stageSet : overlapCircleZTest ∈
    stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps 0 := by
  refine ⟨mem_daeManifold_iff_eval.mpr fun _ ↦ ?_, fun i ↦ ?_⟩
  · simp [overlapCircleG, overlapCircleZTest]; norm_num
  · fin_cases i <;>
      simp [overlapCircleV, overlapCircleEps, overlapCircleIdx, overlapCircleZTest] <;> norm_num

/-- End-to-end asymptotic stability and forward-invariant ROA certification for the overlapping
2-subsystem nonlinear circle DAE. -/
theorem overlapCircle_asympStableOn :
    ODE.IsAsympStableOn (evalVec overlapCircleF) (daeManifold overlapCircleG) 0 ∧
      ODE.IsForwardInvariantOn (evalVec overlapCircleF) (daeManifold overlapCircleG)
        (stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps 0) ∧
      ∀ z₀ ∈ stageSet overlapCircleIdx overlapCircleG overlapCircleV overlapCircleEps 0,
        ∀ z : ℝ → EuclideanSpace ℝ (Fin 3),
          ODE.IsGlobalForwardODESol (evalVec overlapCircleF) (daeManifold overlapCircleG) z₀ z →
            Tendsto z atTop (𝓝 0) := by
  refine asympStableOn_of_vectorLyapunov (Fsub := overlapCircleFsub) (Gsub := overlapCircleGsub)
    (Hpair := overlapCircleHpair) overlapCircle_hdecomp
    (by ext k; simp [evalVec_apply, overlapCircleG])
    (fun z hz i ↦ mem_daeManifold_iff_eval.mpr fun r ↦ by
      fin_cases i <;> [simpa [overlapCircleG, overlapCircleGsub, overlapCircleIdx] using
        mem_daeManifold_iff_eval.mp hz 0; exact r.elim0])
    (fun a ↦ by fin_cases a <;> [exact ⟨0, 0, rfl⟩; exact ⟨0, 1, rfl⟩; exact ⟨1, 1, rfl⟩])
    (fun _ ↦ by simp [overlapCircleV]) (fun i w _ hw ↦ by
      have hnorm := sq_pos_of_pos (norm_pos_iff.mpr hw)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm; simpa [overlapCircleV] using hnorm)
    (fun _ ↦ strictAnti_nat_of_succ_lt fun k ↦ by
      simpa [overlapCircleEps] using pow_lt_pow_right_of_lt_one₀ (a := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (Nat.lt_succ_self k))
    (fun _ ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun i k w hw ↦ stageSlice_neg_of_sos (by positivity) (overlapCircle_stageSliceSOSSynth i k) hw)
    fun i ↦ IsCompact.of_isClosed_subset (isCompact_closedBall 0 1)
      ((isClosed_daeManifold _).inter (isClosed_Iic.preimage (continuous_eval_poly _)))
      fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ zero_le_one
      have h2 : eval w.ofLp (overlapCircleV i) ≤ 1 := by simpa [overlapCircleEps] using hw.2
      rw [one_pow]; simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, overlapCircleV] using h2
end OverlappingWitness
end SOSRelaxation
end Papers.arxiv_1503_07541
