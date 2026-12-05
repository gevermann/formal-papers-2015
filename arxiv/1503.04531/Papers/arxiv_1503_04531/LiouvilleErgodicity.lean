module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, "Liouville
   ergodicity of linear multi-particle hamiltonian system with one marked particle velocity
   flips", arXiv:1503.04531, https://arxiv.org/abs/1503.04531. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1503_04531.Defs
public import Papers.arxiv_1503_04531.LocalCovering
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.SteinMethod.MultivariatePoisson
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.StrongLaw
import Papers.arxiv_1503_04531.GlobalCoveringAndEmbeddedChain
import Papers.arxiv_1503_04531.LiouvilleMeasure
import Papers.arxiv_1503_04531.MarkovDoeblin
import Papers.arxiv_1503_04531.MixingSubspace
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Continuous-Time PDMP Liouville Ergodicity (Theorem 2) and Non-Vacuity Witness

This module completes the formalization of `arXiv:1503.04531` by proving the continuous-time
piecewise-deterministic Markov process (PDMP) Liouville ergodicity theorem (Theorem 2,
`main.tex:307-315, 1449-1513`) and verifying joint non-vacuity of all hypotheses on a concrete
$2 \times 2$ potential $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$ with unit-rate exponential
inter-flip density $\rho(s) = \mathbf{1}_{(0, \infty)}(s) e^{-s}$.

## Main declarations

- PDMP trajectory: `flipTime`, `pdmpEmbedState`, `pdmpEmbedOnEnergy`, `pdmpJumpIndex`,
  `pdmpState`, `pdmpStateOnEnergy`
- Augmented chain & jump-time Lemma 12 (`main.tex:1449-1491`): `jumpOnEnergy`, `hamFlowOnEnergy`,
  `augKernel`, `augKernel_pow_apply`, `invariant_augKernel`, `hasLaw_pdmpEmbed_augKernel`,
  `cycleTimeAvg`, `tendsto_timeAvg_flipTimes_ae`
- Convergence Theorem 2 (`main.tex:307-315, 1492-1513`): `liouville_ergodicity`,
  `liouville_ergodicity_phaseSpace`
- Concrete joint witness: `witnessV2`, `mem_Vplus_witnessV2`, `mem_VindSharp_witnessV2`,
  `expOneDensity`, `isInterFlipDensity_expOne`, `nonvacuity_liouville_ergodicity`
-/

public section

open Filter Function MeasureTheory Measure ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_1503_04531

noncomputable section

section PDMPTrajectory

/-- Cumulative flip times $t_0 = 0$, $t_{k+1} = t_k + \omega_k$ for inter-flip sequence
$\omega = (\tau_1, \tau_2, \dots)$ (`main.tex:256-261, 285-287`). -/
def flipTime (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => flipTime ω k + ω k

@[simp] lemma flipTime_zero (ω : ℕ → ℝ) : flipTime ω 0 = 0 := by rfl

@[simp] lemma flipTime_succ (ω : ℕ → ℝ) (k : ℕ) :
    flipTime ω (k + 1) = flipTime ω k + ω k := by rfl

lemma flipTime_eq_sum (ω : ℕ → ℝ) (n : ℕ) :
    flipTime ω n = ∑ k ∈ Finset.range n, ω k := by
  induction n with
  | zero => simp
  | succ n ih => rw [flipTime_succ, Finset.sum_range_succ, ih]

lemma flipTime_strictMono {ω : ℕ → ℝ} (hpos : ∀ k, 0 < ω k) : StrictMono (flipTime ω) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [flipTime_succ]; linarith [hpos k]

lemma flipTime_nonneg {ω : ℕ → ℝ} (hpos : ∀ k, 0 ≤ ω k) (k : ℕ) : 0 ≤ flipTime ω k := by
  rw [flipTime_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ hpos i

lemma flipTime_prefix_congr {ω ω' : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, ω k = ω' k) :
    flipTime ω n = flipTime ω' n := by
  rw [flipTime_eq_sum, flipTime_eq_sum]
  exact Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- Embedded jump-chain states $\psi_k = J(\tau_k) \cdots J(\tau_1)\psi_0$ in $L$. -/
def pdmpEmbedState {N : ℕ} [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ₀ : PhaseSpace N)
    (ω : ℕ → ℝ) : ℕ → PhaseSpace N
  | 0 => ψ₀
  | k + 1 => jumpMap V (ω k) (pdmpEmbedState V ψ₀ ω k)

@[simp] lemma pdmpEmbedState_zero {N : ℕ} [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (ψ₀ : PhaseSpace N) (ω : ℕ → ℝ) : pdmpEmbedState V ψ₀ ω 0 = ψ₀ := by rfl

@[simp] lemma pdmpEmbedState_succ {N : ℕ} [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ)
    (ψ₀ : PhaseSpace N) (ω : ℕ → ℝ) (k : ℕ) :
    pdmpEmbedState V ψ₀ ω (k + 1) = jumpMap V (ω k) (pdmpEmbedState V ψ₀ ω k) := by rfl

lemma hamiltonian_pdmpEmbedState {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.IsHermitian) (ψ₀ : PhaseSpace N) (ω : ℕ → ℝ) (k : ℕ) :
    hamiltonian V (pdmpEmbedState V ψ₀ ω k) = hamiltonian V ψ₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pdmpEmbedState_succ, hamiltonian_jumpMap V hV, ih]

/-- Embedded jump-chain states $\psi_k \in \mathcal{M}_h$ on the energy surface. -/
def pdmpEmbedOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (ψ₀ : energySurface V h) (ω : ℕ → ℝ) (k : ℕ) : energySurface V h :=
  ⟨pdmpEmbedState V ψ₀.1 ω k, by
    rw [mem_energySurface_iff, hamiltonian_pdmpEmbedState hV.isHermitian, ← mem_energySurface_iff]
    exact ψ₀.2⟩

@[simp] lemma coe_pdmpEmbedOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (ψ₀ : energySurface V h) (ω : ℕ → ℝ) (k : ℕ) :
    (pdmpEmbedOnEnergy hV ψ₀ ω k : PhaseSpace N) = pdmpEmbedState V ψ₀.1 ω k := by rfl

@[simp] lemma pdmpEmbedOnEnergy_zero {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (ψ₀ : energySurface V h) (ω : ℕ → ℝ) :
    pdmpEmbedOnEnergy hV ψ₀ ω 0 = ψ₀ := Subtype.ext (pdmpEmbedState_zero V ψ₀.1 ω)

lemma pdmpEmbedOnEnergy_prefix_congr {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (ψ₀ : energySurface V h) {ω ω' : ℕ → ℝ} (n : ℕ)
    (hω : ∀ k < n, ω k = ω' k) :
    pdmpEmbedOnEnergy hV ψ₀ ω n = pdmpEmbedOnEnergy hV ψ₀ ω' n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Subtype.ext
    rw [coe_pdmpEmbedOnEnergy, pdmpEmbedState_succ, coe_pdmpEmbedOnEnergy, pdmpEmbedState_succ,
      hω n (Nat.lt_succ_self n)]
    congr 1
    exact congrArg Subtype.val (ih fun k hk ↦ hω k (Nat.lt_succ_of_lt hk))

/-- Jump index $N(t)$ such that $t_{N(t)} \le t < t_{N(t)+1}$ for $t \ge 0$ (`main.tex:1499`). -/
def pdmpJumpIndex (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ k : ℕ, t < flipTime ω (k + 1) then Nat.find h else 0

lemma pdmpJumpIndex_eq_of_mem_Ico {ω : ℕ → ℝ} (hpos : ∀ k, 0 < ω k) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (flipTime ω k) (flipTime ω (k + 1))) :
    pdmpJumpIndex ω t = k := by
  let _ := Classical.propDecidable
  have hex : ∃ j : ℕ, t < flipTime ω (j + 1) := ⟨k, ht.2⟩
  rw [pdmpJumpIndex]
  split_ifs
  rw [Nat.find_eq_iff]
  refine ⟨ht.2, fun j hj hlt ↦ ?_⟩
  have hle : flipTime ω (j + 1) ≤ flipTime ω k :=
    (flipTime_strictMono hpos).monotone (Nat.succ_le_of_lt hj)
  linarith [ht.1]

lemma mem_Ico_flipTime_pdmpJumpIndex {ω : ℕ → ℝ}
    (htop : Tendsto (flipTime ω) atTop atTop) {t : ℝ} (ht0 : 0 ≤ t) :
    t ∈ Set.Ico (flipTime ω (pdmpJumpIndex ω t)) (flipTime ω (pdmpJumpIndex ω t + 1)) := by
  let _ := Classical.propDecidable
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp htop) (t + 1)
  have hex : ∃ k : ℕ, t < flipTime ω (k + 1) :=
    ⟨K, lt_of_lt_of_le (by linarith) (hK (K + 1) (Nat.le_succ K))⟩
  have hidx : pdmpJumpIndex ω t = Nat.find hex := by
    rw [pdmpJumpIndex]
    split_ifs
    rfl
  rw [hidx]
  refine ⟨?_, Nat.find_spec hex⟩
  cases hn : Nat.find hex with
  | zero => simpa using ht0
  | succ m =>
    have hnot : ¬ t < flipTime ω (m + 1) := Nat.find_min hex (hn ▸ Nat.lt_succ_self m)
    exact not_lt.mp hnot

lemma le_pdmpJumpIndex_of_flipTime_le {ω : ℕ → ℝ} (hpos : ∀ k, 0 < ω k)
    (htop : Tendsto (flipTime ω) atTop atTop) {K : ℕ} {t : ℝ} (ht : flipTime ω K ≤ t) :
    K ≤ pdmpJumpIndex ω t := by
  have ht0 : 0 ≤ t := (flipTime_nonneg (fun k ↦ (hpos k).le) K).trans ht
  have hmem := mem_Ico_flipTime_pdmpJumpIndex htop ht0
  by_contra hlt
  rw [not_le] at hlt
  have hle : flipTime ω (pdmpJumpIndex ω t + 1) ≤ flipTime ω K :=
    (flipTime_strictMono hpos).monotone (Nat.succ_le_of_lt hlt)
  linarith [hmem.2]

/-- Continuous-time PDMP trajectory $\psi(t) = e^{(t - t_k)A} \psi_k$ on $[t_k, t_{k+1})$
(`main.tex:257-260`). -/
def pdmpState {N : ℕ} [NeZero N] (V : Matrix (Fin N) (Fin N) ℝ) (ψ₀ : PhaseSpace N)
    (ω : ℕ → ℝ) (t : ℝ) : PhaseSpace N :=
  if 0 ≤ t then
    hamFlow V (t - flipTime ω (pdmpJumpIndex ω t)) (pdmpEmbedState V ψ₀ ω (pdmpJumpIndex ω t))
  else ψ₀

lemma hamiltonian_pdmpState {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.IsHermitian)
    (ψ₀ : PhaseSpace N) (ω : ℕ → ℝ) (t : ℝ) :
    hamiltonian V (pdmpState V ψ₀ ω t) = hamiltonian V ψ₀ := by
  rw [pdmpState]
  split_ifs
  · rw [hamiltonian_hamFlow V hV, hamiltonian_pdmpEmbedState hV]
  · rfl

/-- Continuous-time PDMP trajectory valued in $\mathcal{M}_h$. -/
def pdmpStateOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (ψ₀ : energySurface V h) (ω : ℕ → ℝ) (t : ℝ) : energySurface V h :=
  ⟨pdmpState V ψ₀.1 ω t, by
    rw [mem_energySurface_iff, hamiltonian_pdmpState hV.isHermitian, ← mem_energySurface_iff]
    exact ψ₀.2⟩

@[simp] lemma coe_pdmpStateOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (ψ₀ : energySurface V h) (ω : ℕ → ℝ) (t : ℝ) :
    (pdmpStateOnEnergy hV ψ₀ ω t : PhaseSpace N) = pdmpState V ψ₀.1 ω t := by rfl

/-- Continuous-time Hamiltonian flow on $\mathcal{M}_h$. -/
def hamFlowOnEnergy {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ) (t : ℝ)
    (ψ : energySurface V h) : energySurface V h :=
  ⟨hamFlow V t ψ.1, by
    rw [mem_energySurface_iff, hamiltonian_hamFlow V hV.isHermitian, ← mem_energySurface_iff]
    exact ψ.2⟩

@[simp] lemma coe_hamFlowOnEnergy {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (t : ℝ) (ψ : energySurface V h) :
    (hamFlowOnEnergy hV h t ψ : PhaseSpace N) = hamFlow V t ψ.1 := by rfl

@[fun_prop] lemma continuous_hamFlowOnEnergy {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) (h : ℝ) :
    Continuous (fun p : ℝ × energySurface V h ↦ hamFlowOnEnergy hV h p.1 p.2) :=
  ((continuous_hamFlow V).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

lemma pdmpStateOnEnergy_eq_on_Ico {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (ψ₀ : energySurface V h) {ω : ℕ → ℝ} (hpos : ∀ j, 0 < ω j)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (flipTime ω k) (flipTime ω (k + 1))) :
    pdmpStateOnEnergy hV ψ₀ ω s =
      hamFlowOnEnergy hV h (s - flipTime ω k) (pdmpEmbedOnEnergy hV ψ₀ ω k) := by
  have hs0 : 0 ≤ s := (flipTime_nonneg (fun j ↦ (hpos j).le) k).trans hs.1
  apply Subtype.ext
  rw [coe_pdmpStateOnEnergy, pdmpState]
  split_ifs
  rw [pdmpJumpIndex_eq_of_mem_Ico hpos hs, coe_hamFlowOnEnergy, coe_pdmpEmbedOnEnergy]

lemma ae_pos_infinitePi_tauLaw {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ), ∀ k : ℕ, 0 < ω k := by
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  rw [ae_all_iff]
  intro k
  have hzero : (Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ) {ω | ¬ 0 < ω k} = 0 := by
    have hpre : {ω : ℕ → ℝ | ¬ 0 < ω k} = (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (Set.Ioi (0 : ℝ))ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Ioi.compl,
      Measure.infinitePi_map_eval]
    exact tauLaw_compl_Ioi_eq_zero ρ
  exact ae_iff.mpr hzero

lemma tendsto_flipTime_div_nat_ae {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * flipTime ω n) atTop (𝓝 (∫ s, s ∂(tauLaw ρ))) := by
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hint : Integrable (X 0) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ tauLaw ρ) 0).integrable_comp_of_integrable
      (integrable_id_tauLaw hρ)
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on X) := by
    have hi : iIndepFun X P := iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
    exact fun _ _ hij ↦ hi.indepFun hij
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦ by
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hslln := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  have hexp : P[X 0] = ∫ s, s ∂(tauLaw ρ) := by
    have hmap0 : P.map (fun ω : ℕ → ℝ ↦ ω 0) = tauLaw ρ :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ tauLaw ρ) 0
    have hasm : AEStronglyMeasurable (id : ℝ → ℝ) (P.map (fun ω : ℕ → ℝ ↦ ω 0)) :=
      hmap0 ▸ measurable_id.aestronglyMeasurable
    change ∫ ω : ℕ → ℝ, id ((fun ω : ℕ → ℝ ↦ ω 0) ω) ∂P = ∫ s : ℝ, id s ∂(tauLaw ρ)
    rw [← hmap0]
    exact (integral_map (measurable_pi_apply 0).aemeasurable hasm).symm
  rw [hexp] at hslln
  filter_upwards [hslln] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [flipTime_eq_sum, mul_comm, ← div_eq_mul_inv]

lemma tendsto_flipTime_atTop_ae {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ), Tendsto (flipTime ω) atTop atTop := by
  have hmean : 0 < ∫ s, s ∂(tauLaw ρ) := pos_integral_id_tauLaw hρ
  filter_upwards [tendsto_flipTime_div_nat_ae hρ] with ω hω
  have hprod := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hmean hω
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

lemma tendsto_omega_div_flipTime_zero_ae {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ),
      Tendsto (fun n : ℕ ↦ ω n / flipTime ω n) atTop (𝓝 0) := by
  have hmean : 0 < ∫ s, s ∂(tauLaw ρ) := pos_integral_id_tauLaw hρ
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0]
  filter_upwards [tendsto_flipTime_div_nat_ae hρ, ae_pos_infinitePi_tauLaw hρ] with ω hω hpos
  have hshift := hratio.mul (hω.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at hshift
  have hdiff := hshift.sub hω
  rw [sub_self] at hdiff
  have hdiv := hdiff.div hω hmean.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hft : flipTime ω n ≠ 0 :=
    ((flipTime_strictMono hpos (Nat.pos_of_ne_zero (by omega))).trans_eq' (flipTime_zero ω)).ne'
  change (((n + 1 : ℕ) : ℝ) / (n : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * flipTime ω (n + 1)) -
      (n : ℝ)⁻¹ * flipTime ω n) / ((n : ℝ)⁻¹ * flipTime ω n) = ω n / flipTime ω n
  rw [flipTime_succ]
  field_simp [hn0, hn1, hft]
  ring

end PDMPTrajectory

section AugmentedChainAndJumpTimes

/-- Deterministic jump map $(ψ, t) \mapsto J(t)ψ$ restricted to $\mathcal{M}_h$. -/
def jumpOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ψ : energySurface V h) (t : ℝ) : energySurface V h :=
  ⟨jumpMap V t ψ.1, by
    rw [mem_energySurface_iff, hamiltonian_jumpMap V hV.isHermitian, ← mem_energySurface_iff]
    exact ψ.2⟩

@[simp] lemma coe_jumpOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) (h : ℝ) (ψ : energySurface V h) (t : ℝ) :
    (jumpOnEnergy hV h ψ t : PhaseSpace N) = jumpMap V t ψ.1 := by rfl

@[fun_prop] lemma continuous_jumpOnEnergy {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) (h : ℝ) :
    Continuous (fun p : energySurface V h × ℝ ↦ jumpOnEnergy hV h p.1 p.2) :=
  ((continuous_jumpMap V).comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _

/-- Augmented Markov transition kernel of $(\psi_k, \tau_{k+1})$ on
$\mathcal{M}_h \times \mathbb{R}$ (`main.tex:1456-1474`). -/
def augKernel {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ρ : ℝ → ℝ) : ProbabilityTheory.Kernel (energySurface V h × ℝ) (energySurface V h × ℝ) where
  toFun p := (Measure.dirac (jumpOnEnergy hV h p.1 p.2)).prod (tauLaw ρ)
  measurable' := by
    have : SFinite (tauLaw ρ) := sFinite_tauLaw ρ
    have hdet : Measurable (fun p : energySurface V h × ℝ ↦ jumpOnEnergy hV h p.1 p.2) :=
      (continuous_jumpOnEnergy hV h).measurable
    have heq : (⇑((ProbabilityTheory.Kernel.deterministic _ hdet) ×ₖ
        (ProbabilityTheory.Kernel.const (energySurface V h × ℝ) (tauLaw ρ)))) =
        fun p ↦ (Measure.dirac (jumpOnEnergy hV h p.1 p.2)).prod (tauLaw ρ) := funext fun p ↦ by
      rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.deterministic_apply,
        ProbabilityTheory.Kernel.const_apply]
    exact heq ▸ ProbabilityTheory.Kernel.measurable _

lemma augKernel_apply {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (ρ : ℝ → ℝ) (p : energySurface V h × ℝ) :
    augKernel hV h ρ p = (Measure.dirac (jumpOnEnergy hV h p.1 p.2)).prod (tauLaw ρ) := by rfl

lemma isMarkovKernel_augKernel {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (h : ℝ) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ProbabilityTheory.IsMarkovKernel (augKernel hV h ρ) where
  isProbabilityMeasure p := by
    have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
    rw [augKernel_apply]
    infer_instance

lemma augKernel_pow_apply {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (h : ℝ) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    ∀ (n : ℕ) (p : energySurface V h × ℝ),
      (augKernel hV h ρ ^ (n + 1)) p =
        (((embeddedKernel hV h ρ ^ n) (jumpOnEnergy hV h p.1 p.2)).prod (tauLaw ρ))
  | 0, p => by
    rw [zero_add, pow_one, pow_zero, ProbabilityTheory.Kernel.one_def,
      ProbabilityTheory.Kernel.id_apply, augKernel_apply]
  | n + 1, p => by
    have : ProbabilityTheory.IsMarkovKernel (augKernel hV h ρ) := isMarkovKernel_augKernel hV h hρ
    have : ProbabilityTheory.IsMarkovKernel (embeddedKernel hV h ρ) :=
      isMarkovKernel_embeddedKernel hV h hρ
    have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
    have ih := augKernel_pow_apply hV h hρ n
    ext E hE
    have hpow_aug : (augKernel hV h ρ ^ (n + 1 + 1)) p =
        (augKernel hV h ρ p).bind (augKernel hV h ρ ^ (n + 1)) := by
      have h1 : augKernel hV h ρ ^ (n + 1 + 1) =
          (augKernel hV h ρ ^ (n + 1)) ∘ₖ (augKernel hV h ρ ^ 1) :=
        ProbabilityTheory.Kernel.pow_add _ (n + 1) 1
      rw [h1, pow_one, ProbabilityTheory.Kernel.comp_apply]
    have hpow_emb : (embeddedKernel hV h ρ ^ (n + 1)) (jumpOnEnergy hV h p.1 p.2) =
        (embeddedKernel hV h ρ (jumpOnEnergy hV h p.1 p.2)).bind (embeddedKernel hV h ρ ^ n) := by
      have h1 : embeddedKernel hV h ρ ^ (n + 1) =
          (embeddedKernel hV h ρ ^ n) ∘ₖ (embeddedKernel hV h ρ ^ 1) :=
        ProbabilityTheory.Kernel.pow_add _ n 1
      rw [h1, pow_one, ProbabilityTheory.Kernel.comp_apply]
    rw [hpow_aug, Measure.bind_apply hE (ProbabilityTheory.Kernel.aemeasurable _),
      augKernel_apply, MeasureTheory.lintegral_prod _
        ((ProbabilityTheory.Kernel.measurable_coe _ hE).aemeasurable),
      lintegral_dirac]
    simp_rw [ih]
    have hinner : ∀ t : ℝ,
        (((embeddedKernel hV h ρ ^ n) (jumpOnEnergy hV h (jumpOnEnergy hV h p.1 p.2) t)).prod
          (tauLaw ρ)) E =
        ∫⁻ y, (tauLaw ρ) (Prod.mk y ⁻¹' E) ∂((embeddedKernel hV h ρ ^ n)
          (jumpOnEnergy hV h (jumpOnEnergy hV h p.1 p.2) t)) :=
      fun _ ↦ Measure.prod_apply hE
    simp_rw [hinner]
    have hmeas_E : Measurable fun y : energySurface V h ↦ (tauLaw ρ) (Prod.mk y ⁻¹' E) :=
      measurable_measure_prodMk_left hE
    let κ_step : ℝ → Measure (energySurface V h) := fun t ↦
      (embeddedKernel hV h ρ ^ n) (jumpOnEnergy hV h (jumpOnEnergy hV h p.1 p.2) t)
    have hκ_meas : Measurable κ_step :=
      (ProbabilityTheory.Kernel.measurable _).comp
        ((continuous_jumpOnEnergy hV h).comp (continuous_const.prodMk continuous_id)).measurable
    change ∫⁻ t, ∫⁻ y, (tauLaw ρ) (Prod.mk y ⁻¹' E) ∂(κ_step t) ∂(tauLaw ρ) = _
    rw [← Measure.lintegral_bind hκ_meas.aemeasurable hmeas_E.aemeasurable]
    have hbind_eq :
        (tauLaw ρ).bind κ_step =
        (embeddedKernel hV h ρ ^ (n + 1)) (jumpOnEnergy hV h p.1 p.2) := by
      rw [hpow_emb, embeddedKernel_apply]
      ext C hC
      rw [Measure.bind_apply hC hκ_meas.aemeasurable,
        Measure.bind_apply hC (ProbabilityTheory.Kernel.aemeasurable _)]
      let g : ℝ → energySurface V h := fun t ↦ jumpOnEnergy hV h (jumpOnEnergy hV h p.1 p.2) t
      have hg_meas : Measurable g :=
        ((continuous_jumpOnEnergy hV h).comp (continuous_const.prodMk continuous_id)).measurable
      exact (lintegral_map (μ := tauLaw ρ) (ProbabilityTheory.Kernel.measurable_coe _ hC)
        hg_meas).symm
    rw [hbind_eq, Measure.prod_apply hE]

lemma tendsto_tvDist_augKernel_pow {N : ℕ} [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ)
    (p : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h × ℝ) :
    Tendsto (fun n : ℕ ↦
      tvDist ((augKernel (posDef_of_mem_Vplus hV.1) h ρ ^ n) p)
        ((liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h).prod (tauLaw ρ)))
      atTop (𝓝 0) := by
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  have : IsProbabilityMeasure (liouvilleMeasure V.1 h) :=
    isProbabilityMeasure_liouvilleMeasure N hVpos hh
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  have : ProbabilityTheory.IsMarkovKernel (embeddedKernel hVpos h ρ) :=
    isMarkovKernel_embeddedKernel hVpos h hρ
  have herg := (embeddedKernel_ergodic hV hh hρ).2
  have h2 : Tendsto (fun n : ℕ ↦ 2 * ⨆ (ψ : energySurface V.1 h) (B : Set (energySurface V.1 h))
      (_ : MeasurableSet B), |((embeddedKernel hVpos h ρ ^ n) ψ).real B -
        (liouvilleMeasure V.1 h).real B|) atTop (𝓝 (2 * 0)) := herg.const_mul 2
  rw [mul_zero] at h2
  have hshift : Tendsto (fun n : ℕ ↦ 2 * ⨆ (ψ : energySurface V.1 h)
      (B : Set (energySurface V.1 h)) (_ : MeasurableSet B),
      |((embeddedKernel hVpos h ρ ^ (n - 1)) ψ).real B - (liouvilleMeasure V.1 h).real B|)
      atTop (𝓝 0) := by
    refine (h2.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rfl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hshift
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, augKernel_pow_apply hVpos h hρ k p, tvDist_prod_right]
  have hbdd : BddAbove (Set.range fun ψ : energySurface V.1 h ↦
      ⨆ (B : Set (energySurface V.1 h)) (_ : MeasurableSet B),
        |((embeddedKernel hVpos h ρ ^ k) ψ).real B - (liouvilleMeasure V.1 h).real B|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    dsimp only
    rw [← tvDist_div_two_eq_iSup_abs (μ := (embeddedKernel hVpos h ρ ^ k) ψ)
      (ν := liouvilleMeasure V.1 h) (by simp)]
    have hle := tvDist_le_add (μ := (embeddedKernel hVpos h ρ ^ k) ψ) (ν := liouvilleMeasure V.1 h)
    simp only [probReal_univ] at hle
    linarith
  have heq_tv : tvDist ((embeddedKernel hVpos h ρ ^ k) (jumpOnEnergy hVpos h p.1 p.2))
      (liouvilleMeasure V.1 h) =
      2 * ⨆ (B : Set (energySurface V.1 h)) (_ : MeasurableSet B),
        |((embeddedKernel hVpos h ρ ^ k) (jumpOnEnergy hVpos h p.1 p.2)).real B -
          (liouvilleMeasure V.1 h).real B| := by
    rw [← tvDist_div_two_eq_iSup_abs (μ := (embeddedKernel hVpos h ρ ^ k) _)
      (ν := liouvilleMeasure V.1 h) (by simp)]
    ring
  rw [heq_tv]
  exact mul_le_mul_of_nonneg_left (le_ciSup hbdd (jumpOnEnergy hVpos h p.1 p.2)) zero_le_two

lemma invariant_augKernel {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ) :
    (augKernel hV h ρ).Invariant ((liouvilleMeasure V h).prod (tauLaw ρ)) := by
  have : IsProbabilityMeasure (liouvilleMeasure V h) :=
    isProbabilityMeasure_liouvilleMeasure N hV hh
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  rw [ProbabilityTheory.Kernel.Invariant]
  ext E hE
  rw [Measure.bind_apply hE (ProbabilityTheory.Kernel.aemeasurable _),
    Measure.prod_apply hE]
  simp_rw [augKernel_apply, Measure.prod_apply hE, lintegral_dirac]
  let G : energySurface V h → ℝ≥0∞ := fun ψ ↦ (tauLaw ρ) (Prod.mk ψ ⁻¹' E)
  have hG_meas : Measurable G := measurable_measure_prodMk_left hE
  have hswap : ∫⁻ p : energySurface V h × ℝ, G (jumpOnEnergy hV h p.1 p.2)
      ∂((liouvilleMeasure V h).prod (tauLaw ρ)) =
      ∫⁻ t : ℝ, ∫⁻ ψ : energySurface V h, G (jumpOnEnergy hV h ψ t)
        ∂(liouvilleMeasure V h) ∂(tauLaw ρ) := by
    rw [MeasureTheory.lintegral_prod_symm
      (fun p : energySurface V h × ℝ ↦ G (jumpOnEnergy hV h p.1 p.2))
      (hG_meas.comp (continuous_jumpOnEnergy hV h).measurable).aemeasurable]
  rw [hswap]
  have hinner : ∀ t : ℝ,
      ∫⁻ ψ : energySurface V h, G (jumpOnEnergy hV h ψ t) ∂(liouvilleMeasure V h) =
        ∫⁻ ψ : energySurface V h, G ψ ∂(liouvilleMeasure V h) := fun t ↦ by
    have hmp := measurePreserving_jumpMap_onEnergy hV hh t
    exact hmp.lintegral_comp hG_meas
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  rfl

private def padIic (n : ℕ) (u : Finset.Iic n → ℝ) : ℕ → ℝ :=
  fun k ↦ if hk : k ≤ n then u ⟨k, Finset.mem_Iic.mpr hk⟩ else 0

private lemma measurable_padIic (n : ℕ) : Measurable (padIic n) :=
  measurable_pi_iff.mpr fun k ↦ by
    dsimp only [padIic]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const

lemma hasLaw_pdmpEmbed_augKernel {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    {h : ℝ} {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ)
    [ProbabilityTheory.IsMarkovKernel (augKernel hV h ρ)] (ψ₀ : energySurface V h) :
    HasLaw (fun ω k ↦ (pdmpEmbedOnEnergy hV ψ₀ ω k, ω k))
      (TauCeti.Probability.markovChainLaw ((Measure.dirac ψ₀).prod (tauLaw ρ)) (augKernel hV h ρ))
      (Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ) := by
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ
  let X : ℕ → (ℕ → ℝ) → energySurface V h × ℝ := fun k ω ↦ (pdmpEmbedOnEnergy hV ψ₀ ω k, ω k)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ by
    induction k with
    | zero =>
      change Measurable fun ω : ℕ → ℝ ↦ (pdmpEmbedOnEnergy hV ψ₀ ω 0, ω 0)
      simp_rw [pdmpEmbedOnEnergy_zero]
      exact measurable_const.prodMk (measurable_pi_apply 0)
    | succ k ih =>
      have heq : X (k + 1) = fun ω ↦
          (jumpOnEnergy hV h (X k ω).1 (X k ω).2, ω (k + 1)) := funext fun ω ↦ rfl
      rw [heq]
      exact ((continuous_jumpOnEnergy hV h).measurable.comp ih).prodMk (measurable_pi_apply (k + 1))
  change HasLaw (fun ω n ↦ X n ω) _ P
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff _ _ fun k ↦ (hX_meas k).aemeasurable]
  constructor
  · have hcomp : X 0 = (fun s : ℝ ↦ (ψ₀, s)) ∘ (fun ω : ℕ → ℝ ↦ ω 0) := funext fun ω ↦ by
      simp [X]
    rw [hcomp, ← Measure.map_map (g := fun s : ℝ ↦ (ψ₀, s)) (f := fun ω : ℕ → ℝ ↦ ω 0)
        measurable_prodMk_left (measurable_pi_apply 0),
      Measure.infinitePi_map_eval]
    ext E hE
    rw [Measure.map_apply measurable_prodMk_left hE, Measure.prod_apply hE,
      lintegral_dirac]
  · intro n
    have hi : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P :=
      iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)
    have hind_sets : IndepFun (fun ω (i : Finset.Iic n) ↦ ω i)
        (fun ω (j : ({n + 1} : Finset ℕ)) ↦ ω j) P :=
      hi.indepFun_finset (Finset.Iic n) {n + 1} (by simp) (fun k ↦ measurable_pi_apply k)
    let prefMeas : (Finset.Iic n → ℝ) → (Fin (n + 1) → energySurface V h × ℝ) :=
      fun u i ↦ (pdmpEmbedOnEnergy hV ψ₀ (padIic n u) i.1, padIic n u i.1)
    have hprefMeas : Measurable prefMeas := measurable_pi_iff.mpr fun i ↦ by
      have hm_pad : Measurable fun u ↦ pdmpEmbedOnEnergy hV ψ₀ (padIic n u) i.1 :=
        (measurable_fst.comp (hX_meas i.1)).comp (measurable_padIic n)
      exact hm_pad.prodMk ((measurable_pi_apply i.1).comp (measurable_padIic n))
    have hpref_eq : (fun ω (i : Fin (n + 1)) ↦ X i ω) =
        prefMeas ∘ (fun ω (i : Finset.Iic n) ↦ ω i) := by
      funext ω i
      dsimp only [prefMeas, comp_apply, X]
      have hpad : ∀ k ≤ n, padIic n (fun j : Finset.Iic n ↦ ω j) k = ω k := fun k hk ↦ by
        simp [padIic, hk]
      have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
      congr 1
      · exact (pdmpEmbedOnEnergy_prefix_congr hV ψ₀ i.1 fun k hk ↦
          hpad k (Nat.le_trans hk.le hi_le)).symm
      · exact (hpad i.1 hi_le).symm
    have hnext_eq : (fun ω : ℕ → ℝ ↦ ω (n + 1)) =
        (fun v : ({n + 1} : Finset ℕ) → ℝ ↦ v ⟨n + 1, by simp⟩) ∘
          (fun ω (j : ({n + 1} : Finset ℕ)) ↦ ω j) := rfl
    have hind_pair : IndepFun (fun ω (i : Fin (n + 1)) ↦ X i ω)
        (fun ω : ℕ → ℝ ↦ ω (n + 1)) P := by
      rw [hpref_eq, hnext_eq]
      exact hind_sets.comp hprefMeas (measurable_pi_apply _)
    have hmap_prod := hind_pair.map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ hX_meas i.1).aemeasurable
      (measurable_pi_apply (n + 1)).aemeasurable
    rw [Measure.infinitePi_map_eval] at hmap_prod
    let step : (Fin (n + 1) → energySurface V h × ℝ) × ℝ →
        (Fin (n + 1) → energySurface V h × ℝ) × (energySurface V h × ℝ) :=
      fun q ↦ (q.1, (jumpOnEnergy hV h (q.1 (Fin.last n)).1 (q.1 (Fin.last n)).2, q.2))
    have hstep_meas : Measurable step :=
      measurable_fst.prodMk
        (((continuous_jumpOnEnergy hV h).measurable.comp
          ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).prodMk measurable_snd)
    have hcomp_step : (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) =
        step ∘ (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), ω (n + 1))) := by
      funext ω; rfl
    have hpre_eq : P.map (fun ω (i : Fin (n + 1)) ↦ X i ω) =
        TauCeti.Probability.prefixLaw P X (n + 1) := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    rw [hcomp_step, ← Measure.map_map hstep_meas
        ((measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ hX_meas i.1).prodMk
          (measurable_pi_apply (n + 1))),
      hmap_prod, hpre_eq]
    have : SFinite (TauCeti.Probability.prefixLaw P X (n + 1)) := by
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
      infer_instance
    ext A hA
    rw [Measure.map_apply hstep_meas hA, Measure.prod_apply (hA.preimage hstep_meas),
      Measure.compProd_apply hA]
    refine lintegral_congr fun w ↦ ?_
    simp only [ProbabilityTheory.Kernel.comap_apply, augKernel_apply]
    rw [Measure.prod_apply (hA.preimage measurable_prodMk_left), lintegral_dirac]
    rfl

/-- Cycle time-average functional $F(\psi, t) = \int_0^t f(e^{sA}\psi)\,ds$
(`main.tex:1464`). -/
def cycleTimeAvg {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    (f : energySurface V h → ℝ) (ψ : energySurface V h) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f (hamFlowOnEnergy hV h s ψ)

lemma measurable_cycleTimeAvg {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) (h : ℝ)
    {f : energySurface V h → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (cycleTimeAvg hV h f)) := by
  let g : (energySurface V h × ℝ) → ℝ → ℝ :=
    fun p s ↦ (Set.Ioc 0 p.2).indicator (fun r ↦ f (hamFlowOnEnergy hV h r p.1)) s
  let g' : (energySurface V h × ℝ) → ℝ → ℝ :=
    fun p s ↦ (Set.Ioc p.2 0).indicator (fun r ↦ f (hamFlowOnEnergy hV h r p.1)) s
  have hflow_m : Measurable (fun q : (energySurface V h × ℝ) × ℝ ↦
      f (hamFlowOnEnergy hV h q.2 q.1.1)) :=
    hf.comp ((continuous_hamFlowOnEnergy hV h).measurable.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have hg_m : StronglyMeasurable (Function.uncurry g) := by
    refine (Measurable.ite ?_ hflow_m measurable_const).stronglyMeasurable
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hg'_m : StronglyMeasurable (Function.uncurry g') := by
    refine (Measurable.ite ?_ hflow_m measurable_const).stronglyMeasurable
    exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have heq : Function.uncurry (cycleTimeAvg hV h f) =
      fun p ↦ (∫ s, g p s) - (∫ s, g' p s) := funext fun p ↦ by
    dsimp only [Function.uncurry, cycleTimeAvg, g, g']
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    rcases le_or_gt 0 p.2 with hp | hp
    · have hemp : Set.Ioc p.2 0 = ∅ := Set.Ioc_eq_empty (not_lt.mpr hp)
      rw [hemp, Set.indicator_empty, integral_zero, sub_zero, Set.uIoc_of_le hp]
      split_ifs with h0
      · rw [one_smul, integral_indicator measurableSet_Ioc]
      · exact absurd hp h0
    · have hemp : Set.Ioc 0 p.2 = ∅ := Set.Ioc_eq_empty (not_lt.mpr hp.le)
      rw [hemp, Set.indicator_empty, integral_zero, zero_sub, Set.uIoc_of_ge hp.le]
      split_ifs with h0
      · exact absurd h0 hp.not_ge
      · rw [neg_smul, one_smul, integral_indicator measurableSet_Ioc]
  rw [heq]
  exact (hg_m.integral_prod_right.sub hg'_m.integral_prod_right).measurable

lemma integrable_and_integral_cycleTimeAvg {N : ℕ} [NeZero N] {V : Matrix (Fin N) (Fin N) ℝ}
    (hV : V.PosDef) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ)
    {f : energySurface V h → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ y, |f y| ≤ C) :
    Integrable (Function.uncurry (cycleTimeAvg hV h f))
        ((liouvilleMeasure V h).prod (tauLaw ρ)) ∧
      ∫ p : energySurface V h × ℝ, cycleTimeAvg hV h f p.1 p.2
        ∂((liouvilleMeasure V h).prod (tauLaw ρ)) =
        (∫ y, f y ∂(liouvilleMeasure V h)) * (∫ s, s ∂(tauLaw ρ)) := by
  have : IsProbabilityMeasure (liouvilleMeasure V h) :=
    isProbabilityMeasure_liouvilleMeasure N hV hh
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  have hC0 : 0 ≤ C := (abs_nonneg (f ⟨g1 h, g1_mem_energySurface V hh.le⟩)).trans (hf_bdd _)
  have hint_fn : Integrable (Function.uncurry (cycleTimeAvg hV h f))
      ((liouvilleMeasure V h).prod (tauLaw ρ)) := by
    have hbound : Integrable (fun p : energySurface V h × ℝ ↦ |p.2| * C)
        ((liouvilleMeasure V h).prod (tauLaw ρ)) := by
      have hid_tau : Integrable (fun s : ℝ ↦ |s| * C) (tauLaw ρ) :=
        ((integrable_id_tauLaw hρ).abs).mul_const C
      exact hid_tau.comp_snd (μ := liouvilleMeasure V h)
    refine hbound.mono (measurable_cycleTimeAvg hV h hf_meas).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg p.2) hC0), Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p.2)
      (f := fun s ↦ f (hamFlowOnEnergy hV h s p.1)) (C := C) fun s _ ↦ by
        simpa [Real.norm_eq_abs] using hf_bdd _
    rw [sub_zero, mul_comm C |p.2|] at hnorm
    simpa [Function.uncurry, cycleTimeAvg, Real.norm_eq_abs] using hnorm
  refine ⟨hint_fn, ?_⟩
  change ∫ p : energySurface V h × ℝ, Function.uncurry (cycleTimeAvg hV h f) p
      ∂((liouvilleMeasure V h).prod (tauLaw ρ)) = _
  rw [MeasureTheory.integral_prod_symm _ hint_fn]
  dsimp only [Function.uncurry]
  have hslice : ∀ t : ℝ, 0 < t →
      ∫ ψ : energySurface V h, cycleTimeAvg hV h f ψ t ∂(liouvilleMeasure V h) =
        t * ∫ y, f y ∂(liouvilleMeasure V h) := fun t ht ↦ by
    have heq_i : ∀ ψ : energySurface V h,
        cycleTimeAvg hV h f ψ t = ∫ s in Set.Ioc 0 t, f (hamFlowOnEnergy hV h s ψ) := fun ψ ↦ by
      rw [cycleTimeAvg, intervalIntegral.integral_of_le ht.le]
    simp_rw [heq_i]
    let μ_t : Measure ℝ := volume.restrict (Set.Ioc 0 t)
    have : IsFiniteMeasure μ_t := ⟨by simp⟩
    have hint_prod : Integrable (Function.uncurry fun ψ s ↦ f (hamFlowOnEnergy hV h s ψ))
        ((liouvilleMeasure V h).prod μ_t) := by
      refine Integrable.of_bound ?_ C (Eventually.of_forall fun q ↦ by
        change ‖f (hamFlowOnEnergy hV h q.2 q.1)‖ ≤ C
        simpa [Real.norm_eq_abs] using hf_bdd _)
      exact (hf_meas.comp ((continuous_hamFlowOnEnergy hV h).measurable.comp
        (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hinv : ∀ s : ℝ, ∫ ψ : energySurface V h, f (hamFlowOnEnergy hV h s ψ)
        ∂(liouvilleMeasure V h) = ∫ y, f y ∂(liouvilleMeasure V h) := fun s ↦ by
      have hmp_eq : (liouvilleMeasure V h).map (fun ψ : energySurface V h ↦
          hamFlowOnEnergy hV h s ψ) = liouvilleMeasure V h :=
        (measurePreserving_hamFlow_onEnergy hV hh s).map_eq
      have hm : Measurable (fun ψ : energySurface V h ↦ hamFlowOnEnergy hV h s ψ) :=
        ((continuous_hamFlowOnEnergy hV h).comp (continuous_const.prodMk continuous_id)).measurable
      rw [← integral_map hm.aemeasurable (hmp_eq ▸ hf_meas.aestronglyMeasurable), hmp_eq]
    simp_rw [hinv, integral_const, smul_eq_mul, μ_t, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le]
  have hae_slice :
      (fun t : ℝ ↦ ∫ ψ : energySurface V h, cycleTimeAvg hV h f ψ t ∂(liouvilleMeasure V h))
        =ᵐ[tauLaw ρ] fun t : ℝ ↦ t * ∫ y, f y ∂(liouvilleMeasure V h) := by
    have hpos_ae : ∀ᵐ t ∂(tauLaw ρ), 0 < t := ae_iff.mpr (tauLaw_compl_Ioi_eq_zero ρ)
    filter_upwards [hpos_ae] with t ht
    exact hslice t ht
  rw [integral_congr_ae hae_slice, integral_mul_const, mul_comm]

private lemma intervalIntegrable_pdmpState_on_Ico {N : ℕ} [NeZero N]
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (ψ₀ : energySurface V h) {ω : ℕ → ℝ} (hpos : ∀ j, 0 < ω j)
    {f : energySurface V h → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ y, |f y| ≤ C)
    (k : ℕ) :
    IntervalIntegrable (fun s ↦ f (pdmpStateOnEnergy hV ψ₀ ω s)) volume
      (flipTime ω k) (flipTime ω (k + 1)) := by
  have hle : flipTime ω k ≤ flipTime ω (k + 1) := by
    rw [flipTime_succ]; linarith [hpos k]
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr ?_
  let g : ℝ → ℝ := fun s ↦
    f (hamFlowOnEnergy hV h (s - flipTime ω k) (pdmpEmbedOnEnergy hV ψ₀ ω k))
  have hg_meas : Measurable g :=
    hf_meas.comp ((continuous_hamFlowOnEnergy hV h).measurable.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const))
  have hg_int : IntegrableOn g (Set.Ioo (flipTime ω k) (flipTime ω (k + 1))) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top hg_meas.aestronglyMeasurable C
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
  refine hg_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hs_Ico : s ∈ Set.Ico (flipTime ω k) (flipTime ω (k + 1)) := ⟨hs.1.le, hs.2⟩
  rw [pdmpStateOnEnergy_eq_on_Ico hV ψ₀ hpos k hs_Ico]

private lemma integral_pdmpState_on_Ico {N : ℕ} [NeZero N]
    {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {h : ℝ}
    (ψ₀ : energySurface V h) {ω : ℕ → ℝ} (hpos : ∀ j, 0 < ω j)
    (f : energySurface V h → ℝ) (k : ℕ) :
    ∫ s in (flipTime ω k)..(flipTime ω (k + 1)), f (pdmpStateOnEnergy hV ψ₀ ω s) =
      cycleTimeAvg hV h f (pdmpEmbedOnEnergy hV ψ₀ ω k) (ω k) := by
  have hle : flipTime ω k ≤ flipTime ω (k + 1) := by
    rw [flipTime_succ]; linarith [hpos k]
  have hcongr : ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ Set.uIoc (flipTime ω k) (flipTime ω (k + 1)) →
      f (pdmpStateOnEnergy hV ψ₀ ω s) =
        f (hamFlowOnEnergy hV h (s - flipTime ω k) (pdmpEmbedOnEnergy hV ψ₀ ω k)) := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ flipTime ω (k + 1) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with s hs_ne hs_mem
    rw [Set.uIoc_of_le hle] at hs_mem
    have hs_Ico : s ∈ Set.Ico (flipTime ω k) (flipTime ω (k + 1)) :=
      ⟨hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩
    rw [pdmpStateOnEnergy_eq_on_Ico hV ψ₀ hpos k hs_Ico]
  rw [intervalIntegral.integral_congr_ae hcongr,
    intervalIntegral.integral_comp_sub_right
      (fun r ↦ f (hamFlowOnEnergy hV h r (pdmpEmbedOnEnergy hV ψ₀ ω k))) (flipTime ω k),
    sub_self, flipTime_succ, add_sub_cancel_left]
  rfl

/-- Jump-time ergodic convergence lemma (`main.tex:1449-1491`): $M_f(t_n) \to \pi(f)$ a.s. -/
theorem tendsto_timeAvg_flipTimes_ae {N : ℕ} [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ)
    (ψ₀ : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    {f : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ),
      Tendsto (fun n : ℕ ↦ (flipTime ω n)⁻¹ *
        ∫ s in (0 : ℝ)..(flipTime ω n),
          f (pdmpStateOnEnergy (posDef_of_mem_Vplus hV.1) ψ₀ ω s))
        atTop (𝓝 (∫ y, f y ∂(liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h))) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  have : IsProbabilityMeasure (liouvilleMeasure V.1 h) :=
    isProbabilityMeasure_liouvilleMeasure N hVpos hh
  have : IsProbabilityMeasure (tauLaw ρ) := isProbabilityMeasure_tauLaw hρ
  have : ProbabilityTheory.IsMarkovKernel (augKernel hVpos h ρ) :=
    isMarkovKernel_augKernel hVpos h hρ
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ
  let μ : Measure (energySurface V.1 h × ℝ) := (liouvilleMeasure V.1 h).prod (tauLaw ρ)
  let F : energySurface V.1 h × ℝ → ℝ := Function.uncurry (cycleTimeAvg hVpos h f)
  have hF_int := integrable_and_integral_cycleTimeAvg hVpos hh hρ hf_meas hC
  have hinv_aug : (augKernel hVpos h ρ).Invariant μ := invariant_augKernel hVpos hh hρ
  have hlaw := hasLaw_pdmpEmbed_augKernel hVpos hρ ψ₀
  let E_good : Set (ℕ → energySurface V.1 h × ℝ) :=
    {x | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F (x k))
      atTop (𝓝 (∫ p, F p ∂μ))}
  have hm_good : MeasurableSet E_good := by
    have hF_m : Measurable F := measurable_cycleTimeAvg hVpos h hf_meas
    refine measurableSet_tendsto (𝓝 (∫ p, F p ∂μ)) fun n ↦ ?_
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hF_m.comp (measurable_pi_apply k))
  have hE_dirac : ∀ p : energySurface V.1 h × ℝ,
      (TauCeti.Probability.markovChainLaw (Measure.dirac p) (augKernel hVpos h ρ)) E_goodᶜ = 0 :=
    fun p ↦ ae_iff.mp (markovChain_strongLaw_of_tendsto_tvDist hinv_aug
      (fun q ↦ tendsto_tvDist_augKernel_pow hV hh hρ q) hF_int.1 p)
  have hE_law : (TauCeti.Probability.markovChainLaw ((Measure.dirac ψ₀).prod (tauLaw ρ))
      (augKernel hVpos h ρ)) E_goodᶜ = 0 := by
    rw [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hm_good.compl (ProbabilityTheory.Kernel.aemeasurable _)]
    simp_rw [ProbabilityTheory.Kernel.markovChainKernel_apply, hE_dirac]
    simp
  have hE_P : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), F (pdmpEmbedOnEnergy hVpos ψ₀ ω k, ω k))
      atTop (𝓝 (∫ p, F p ∂μ)) :=
    (hlaw.ae_iff (measurable_mem.mpr hm_good)).mpr (ae_iff.mpr hE_law)
  have hmean : 0 < ∫ s, s ∂(tauLaw ρ) := pos_integral_id_tauLaw hρ
  have hratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn0]
  filter_upwards [ae_pos_infinitePi_tauLaw hρ, tendsto_flipTime_div_nat_ae hρ, hE_P]
    with ω hpos htime hsum
  have hsum_shift : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (pdmpEmbedOnEnergy hVpos ψ₀ ω k, ω k))
      atTop (𝓝 (∫ p, F p ∂μ)) := by
    have h1 := hratio.mul (hsum.comp (tendsto_sub_atTop_nat 1))
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    dsimp only [Function.comp_def]
    rw [hsub1, ← mul_assoc]
    congr 1
    field_simp [hn0, hn1]
  have hquot := hsum_shift.div htime hmean.ne'
  have hlim_eq : (∫ p, F p ∂μ) / (∫ s, s ∂(tauLaw ρ)) =
      ∫ y, f y ∂(liouvilleMeasure V.1 h) := by
    have heq_int : ∫ p, F p ∂μ =
        (∫ y, f y ∂(liouvilleMeasure V.1 h)) * (∫ s, s ∂(tauLaw ρ)) := hF_int.2
    rw [heq_int, mul_div_cancel_right₀ _ hmean.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := flipTime ω) (f := fun s ↦ f (pdmpStateOnEnergy hVpos ψ₀ ω s)) (μ := volume) (n := n)
    fun k _ ↦ intervalIntegrable_pdmpState_on_Ico hVpos ψ₀ hpos hf_meas hC k
  rw [flipTime_zero] at hadj
  have hsum_int :
      ∑ k ∈ Finset.range n, F (pdmpEmbedOnEnergy hVpos ψ₀ ω k, ω k) =
        ∫ s in (0 : ℝ)..(flipTime ω n), f (pdmpStateOnEnergy hVpos ψ₀ ω s) := by
    rw [← hadj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_pdmpState_on_Ico hVpos ψ₀ hpos f k]
    rfl
  change ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F (pdmpEmbedOnEnergy hVpos ψ₀ ω k, ω k)) /
      ((n : ℝ)⁻¹ * flipTime ω n) = _
  rw [hsum_int, mul_div_mul_left _ _ (inv_ne_zero hn0), div_eq_inv_mul]

end AugmentedChainAndJumpTimes

section LiouvilleErgodicityTheorem

/-- **Convergence Theorem (Theorem 2, `main.tex:307-315, 1492-1513`)**: under
$V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$, $h > 0$, and inter-flip density `A0)` ($\rho$),
for every initial state $\psi_0 \in \mathcal{M}_h$ and every bounded measurable function
$f : \mathcal{M}_h \to \mathbb{R}$,
$$M_f(T) = \frac{1}{T}\int_0^T f(\psi(t))\,dt
  \xrightarrow{T \to \infty} \int_{\mathcal{M}_h} f\,d\pi$$
almost surely under the i.i.d. inter-flip law $\bigotimes_{k=0}^\infty P_\tau$. -/
theorem liouville_ergodicity {N : ℕ} [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ)
    (ψ₀ : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    {f : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ),
      Tendsto (fun T : ℝ ↦ T⁻¹ *
        ∫ t in (0 : ℝ)..T, f (pdmpStateOnEnergy (posDef_of_mem_Vplus hV.1) ψ₀ ω t))
        atTop (𝓝 (∫ y, f y ∂(liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h))) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hVpos : V.1.PosDef := posDef_of_mem_Vplus hV.1
  have hC0 : 0 ≤ C := (abs_nonneg (f ψ₀)).trans (hC ψ₀)
  let L : ℝ := ∫ y, f y ∂(liouvilleMeasure V.1 h)
  filter_upwards [ae_pos_infinitePi_tauLaw hρ, tendsto_flipTime_atTop_ae hρ,
    tendsto_omega_div_flipTime_zero_ae hρ,
    tendsto_timeAvg_flipTimes_ae hV hh hρ ψ₀ hf_meas ⟨C, hC⟩]
    with ω hpos htop homega htimes
  have hidx_top : Tendsto (pdmpJumpIndex ω) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦
      ⟨flipTime ω K, fun _ hT ↦ le_pdmpJumpIndex_of_flipTime_le hpos htop hT⟩
  have htimes_T : Tendsto (fun T : ℝ ↦ (flipTime ω (pdmpJumpIndex ω T))⁻¹ *
      ∫ s in (0 : ℝ)..(flipTime ω (pdmpJumpIndex ω T)),
        f (pdmpStateOnEnergy hVpos ψ₀ ω s)) atTop (𝓝 L) := htimes.comp hidx_top
  have htail_zero : Tendsto (fun T : ℝ ↦ (ω (pdmpJumpIndex ω T) /
      flipTime ω (pdmpJumpIndex ω T)) *
      (C + |(flipTime ω (pdmpJumpIndex ω T))⁻¹ *
        ∫ s in (0 : ℝ)..(flipTime ω (pdmpJumpIndex ω T)),
          f (pdmpStateOnEnergy hVpos ψ₀ ω s)|)) atTop (𝓝 0) := by
    have hmul := (homega.comp hidx_top).mul ((tendsto_const_nhds (x := C)).add htimes_T.abs)
    dsimp only [Function.comp_def] at hmul
    simpa only [zero_mul] using hmul
  have hdiff_zero : Tendsto (fun T : ℝ ↦
      (T⁻¹ * ∫ t in (0 : ℝ)..T, f (pdmpStateOnEnergy hVpos ψ₀ ω t)) -
      ((flipTime ω (pdmpJumpIndex ω T))⁻¹ *
        ∫ s in (0 : ℝ)..(flipTime ω (pdmpJumpIndex ω T)),
          f (pdmpStateOnEnergy hVpos ψ₀ ω s))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htail_zero
    filter_upwards [eventually_ge_atTop (flipTime ω 1)] with T hT
    let k : ℕ := pdmpJumpIndex ω T
    have hk1 : 1 ≤ k := le_pdmpJumpIndex_of_flipTime_le hpos htop hT
    have hT0 : 0 ≤ T := (flipTime_nonneg (fun j ↦ (hpos j).le) 1).trans hT
    have hmem := mem_Ico_flipTime_pdmpJumpIndex htop hT0
    have htk_pos : 0 < flipTime ω k :=
      (flipTime_strictMono hpos (Nat.pos_of_ne_zero (by omega))).trans_eq' (flipTime_zero ω)
    have hT_pos : 0 < T := htk_pos.trans_le hmem.1
    have hInt_0k : IntervalIntegrable (fun s ↦ f (pdmpStateOnEnergy hVpos ψ₀ ω s)) volume
        0 (flipTime ω k) := by
      have hrec : ∀ m : ℕ, IntervalIntegrable (fun s ↦ f (pdmpStateOnEnergy hVpos ψ₀ ω s))
          volume 0 (flipTime ω m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          exact ih.trans (intervalIntegrable_pdmpState_on_Ico hVpos ψ₀ hpos hf_meas hC m)
      exact hrec k
    have hInt_kT : IntervalIntegrable (fun s ↦ f (pdmpStateOnEnergy hVpos ψ₀ ω s)) volume
        (flipTime ω k) T := by
      refine (intervalIntegrable_pdmpState_on_Ico hVpos ψ₀ hpos hf_meas hC k).mono_set ?_
      rw [Set.uIcc_of_le hmem.1, Set.uIcc_of_le (by rw [flipTime_succ]; linarith [hpos k])]
      exact Set.Icc_subset_Icc_right hmem.2.le
    have hsplit : ∫ s in (0 : ℝ)..T, f (pdmpStateOnEnergy hVpos ψ₀ ω s) =
        (∫ s in (0 : ℝ)..(flipTime ω k), f (pdmpStateOnEnergy hVpos ψ₀ ω s)) +
        ∫ s in (flipTime ω k)..T, f (pdmpStateOnEnergy hVpos ψ₀ ω s) :=
      (intervalIntegral.integral_add_adjacent_intervals hInt_0k hInt_kT).symm
    let I_k := ∫ s in (0 : ℝ)..(flipTime ω k), f (pdmpStateOnEnergy hVpos ψ₀ ω s)
    let I_tail := ∫ s in (flipTime ω k)..T, f (pdmpStateOnEnergy hVpos ψ₀ ω s)
    have hdiff_id : T⁻¹ * (I_k + I_tail) - (flipTime ω k)⁻¹ * I_k =
        T⁻¹ * I_tail - ((T - flipTime ω k) / T) * ((flipTime ω k)⁻¹ * I_k) := by
      field_simp [hT_pos.ne', htk_pos.ne']
      ring
    have hI_tail_le : |I_tail| ≤ C * (T - flipTime ω k) := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := flipTime ω k) (b := T)
        (f := fun s ↦ f (pdmpStateOnEnergy hVpos ψ₀ ω s)) (C := C) fun s _ ↦ by
          simpa [Real.norm_eq_abs] using hC _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.1)] at hn
      exact hn
    have hratio_le : (T - flipTime ω k) / T ≤ ω k / flipTime ω k := by
      have h1 : T - flipTime ω k ≤ ω k := by
        have hlt := hmem.2
        change T < flipTime ω (k + 1) at hlt
        rw [flipTime_succ] at hlt
        linarith
      exact (div_le_div_of_nonneg_right h1 hT_pos.le).trans
        (div_le_div_of_nonneg_left (hpos k).le htk_pos hmem.1)
    rw [Real.norm_eq_abs, hsplit, hdiff_id]
    calc |T⁻¹ * I_tail - ((T - flipTime ω k) / T) * ((flipTime ω k)⁻¹ * I_k)|
        ≤ |T⁻¹ * I_tail| + |((T - flipTime ω k) / T) * ((flipTime ω k)⁻¹ * I_k)| :=
          abs_sub _ _
      _ = T⁻¹ * |I_tail| + ((T - flipTime ω k) / T) * |(flipTime ω k)⁻¹ * I_k| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hT_pos), abs_mul,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmem.1) hT_pos.le)]
      _ ≤ ((T - flipTime ω k) / T) * C +
            ((T - flipTime ω k) / T) * |(flipTime ω k)⁻¹ * I_k| := by
          refine add_le_add ?_ le_rfl
          calc T⁻¹ * |I_tail| ≤ T⁻¹ * (C * (T - flipTime ω k)) :=
                mul_le_mul_of_nonneg_left hI_tail_le (inv_pos.mpr hT_pos).le
            _ = ((T - flipTime ω k) / T) * C := by ring
      _ = ((T - flipTime ω k) / T) * (C + |(flipTime ω k)⁻¹ * I_k|) := by ring
      _ ≤ (ω k / flipTime ω k) * (C + |(flipTime ω k)⁻¹ * I_k|) :=
          mul_le_mul_of_nonneg_right hratio_le (add_nonneg hC0 (abs_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hdiff_zero.add htimes_T

/-- **Convergence Theorem (Theorem 2) in ambient phase-space form**: for
$\psi_0 \in \mathcal{M}_h$ and any bounded measurable $f : L \to \mathbb{R}$,
$T^{-1} \int_0^T f(\psi(t))\,dt \to \int_{\mathcal{M}_h} f\,d\pi$ almost surely. -/
theorem liouville_ergodicity_phaseSpace {N : ℕ} [NeZero N] {V : SymMatrix N}
    (hV : V ∈ Vplus N ∩ VindSharp N) {h : ℝ} (hh : 0 < h) {ρ : ℝ → ℝ} (hρ : IsInterFlipDensity ρ)
    {ψ₀ : PhaseSpace N} (hψ₀ : ψ₀ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h)
    {f : PhaseSpace N → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ ψ ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h, |f ψ| ≤ C) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw ρ),
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f (pdmpState V.1 ψ₀ ω t))
        atTop (𝓝 (∫ y : energySurface (V : Matrix (Fin N) (Fin N) ℝ) h,
          f y.1 ∂(liouvilleMeasure (V : Matrix (Fin N) (Fin N) ℝ) h))) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hf_on_meas : Measurable (fun y : energySurface V.1 h ↦ f y.1) :=
    hf_meas.comp continuous_subtype_val.measurable
  have hmain := liouville_ergodicity hV hh hρ ⟨ψ₀, hψ₀⟩ hf_on_meas ⟨C, fun y ↦ hC y.1 y.2⟩
  refine hmain.mono fun ω hω ↦ hω.congr fun T ↦ rfl

end LiouvilleErgodicityTheorem

section JointNonVacuityWitness

/-- Concrete $2 \times 2$ potential matrix $V = \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$
witnessing joint non-vacuity of $V \in \mathbf{V}^+ \cap \mathbf{V}_{ind}'$. -/
def witnessV2 : SymMatrix 2 :=
  ⟨Matrix.of ![![(3 : ℝ), 1], ![1, 2]], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

lemma witnessV2_posDef : (witnessV2 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos witnessV2.2.isHermitian fun x hx ↦ ?_
  have hcalc : star x ⬝ᵥ (witnessV2.1 *ᵥ x) =
      (x 0 + x 1) ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessV2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hcalc]
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    positivity
  · positivity

/-- The $2 \times 2$ witness matrix `witnessV2` belongs to $\mathbf{V}^+$. -/
theorem mem_Vplus_witnessV2 : witnessV2 ∈ Vplus 2 := by
  rw [mem_Vplus_iff, mem_posDefSet_iff, mixingSubspace_eq_top_iff_det_krylovMatrix_ne_zero]
  refine ⟨witnessV2_posDef, ?_⟩
  have hk00 : krylovMatrix witnessV2.1 0 0 = 1 := by
    simp [krylovMatrix_apply, Matrix.toEuclideanLin]
  have hk10 : krylovMatrix witnessV2.1 1 0 = 0 := by
    simp [krylovMatrix_apply, Matrix.toEuclideanLin]
  have hk01 : krylovMatrix witnessV2.1 0 1 = 3 := by
    simp [krylovMatrix_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, witnessV2]
  have hk11 : krylovMatrix witnessV2.1 1 1 = 1 := by
    simp [krylovMatrix_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, witnessV2]
  rw [Matrix.det_fin_two, hk00, hk11, hk01, hk10]
  norm_num

/-- The $2 \times 2$ witness matrix `witnessV2` belongs to $\mathbf{V}_{ind}'$. -/
theorem mem_VindSharp_witnessV2 : witnessV2 ∈ VindSharp 2 := by
  rw [mem_VindSharp_iff]
  refine ⟨witnessV2_posDef, ?_⟩
  let lam : Fin 2 → ℝ := witnessV2.2.isHermitian.eigenvalues
  have hlam0_pos : 0 < lam 0 := witnessV2_posDef.eigenvalues_pos 0
  have hlam1_pos : 0 < lam 1 := witnessV2_posDef.eigenvalues_pos 1
  have hchar_mat : witnessV2.1.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (5 : ℝ) * Polynomial.X + Polynomial.C (5 : ℝ) := by
    rw [Matrix.charpoly_fin_two]
    have htr : witnessV2.1.trace = 5 := by
      simp [Matrix.trace, Fin.sum_univ_two, witnessV2]; norm_num
    have hdet : witnessV2.1.det = 5 := by simp [Matrix.det_fin_two, witnessV2]; norm_num
    rw [htr, hdet]
  have hchar_spec : witnessV2.1.charpoly =
      (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) := by
    simpa [lam, Fin.prod_univ_two] using witnessV2.2.isHermitian.charpoly_eq
  have heq_poly : Polynomial.X ^ 2 - Polynomial.C (5 : ℝ) * Polynomial.X + Polynomial.C (5 : ℝ) =
      Polynomial.X ^ 2 - Polynomial.C (lam 0 + lam 1) * Polynomial.X +
        Polynomial.C (lam 0 * lam 1) := by
    calc Polynomial.X ^ 2 - Polynomial.C (5 : ℝ) * Polynomial.X + Polynomial.C (5 : ℝ)
        = witnessV2.1.charpoly := hchar_mat.symm
      _ = (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) :=
          hchar_spec
      _ = Polynomial.X ^ 2 - Polynomial.C (lam 0 + lam 1) * Polynomial.X +
            Polynomial.C (lam 0 * lam 1) := by
          simp only [map_add, map_mul]
          ring
  have hsum : lam 0 + lam 1 = 5 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) heq_poly
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
    norm_num at hc
    linarith
  have hprod : lam 0 * lam 1 = 5 := by
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) heq_poly
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
    norm_num at hc
    linarith
  rw [Fintype.linearIndependent_iff]
  intro q hq
  rw [Fin.sum_univ_two] at hq
  simp only [Rat.smul_def] at hq
  have hq1 : q 1 = 0 := by
    by_contra hq1_ne
    let r : ℚ := (-q 0 / q 1) ^ 2
    have hsqrt1 : Real.sqrt (lam 1) = ((-q 0 / q 1 : ℚ) : ℝ) * Real.sqrt (lam 0) := by
      have hq1_r : (q 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq1_ne
      push_cast
      field_simp [hq1_r]
      linarith
    have hlam1_eq : lam 1 = (r : ℝ) * lam 0 := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt1
      rw [mul_pow, Real.sq_sqrt hlam1_pos.le, Real.sq_sqrt hlam0_pos.le] at hsq
      simpa [r] using hsq
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by dsimp [r]; positivity
    have hlam0_eq : lam 0 = 5 / (1 + (r : ℝ)) := by
      have h1r : 1 + (r : ℝ) ≠ 0 := by linarith
      rw [hlam1_eq] at hsum
      field_simp [h1r]
      linarith
    have hquad : (5 : ℝ) * (r : ℝ) = (1 + (r : ℝ)) ^ 2 := by
      have h1r : 1 + (r : ℝ) ≠ 0 := by linarith
      rw [hlam1_eq, hlam0_eq] at hprod
      have hprod' : 25 * (r : ℝ) = 5 * (1 + (r : ℝ)) ^ 2 := by
        field_simp [h1r] at hprod
        linarith
      linarith
    have hsq5 : (((2 * r - 3 : ℚ) : ℝ)) ^ 2 = 5 := by
      push_cast
      linarith
    have hirr : Irrational (Real.sqrt 5) := (by decide : Nat.Prime 5).irrational_sqrt
    refine hirr ⟨|2 * r - 3|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hsq5]
  have hq0 : q 0 = 0 := by
    rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq
    have hsqrt0 : Real.sqrt (lam 0) ≠ 0 := (Real.sqrt_pos.mpr hlam0_pos).ne'
    exact Rat.cast_eq_zero.mp (mul_eq_zero.mp hq |>.resolve_right hsqrt0)
  intro i
  fin_cases i <;> assumption

/-- Standard rate-$1$ exponential inter-flip density
$\rho(s) = \mathbf{1}_{(0, \infty)}(s) e^{-s}$. -/
def expOneDensity (s : ℝ) : ℝ := if 0 < s then Real.exp (-s) else 0

/-- The rate-$1$ exponential density satisfies assumption `A0)`. -/
theorem isInterFlipDensity_expOne : IsInterFlipDensity expOneDensity where
  measurable :=
    Measurable.ite measurableSet_Ioi (Real.continuous_exp.comp continuous_neg).measurable
      measurable_const
  pos_on_Ioi s hs := by simp [expOneDensity, hs, Real.exp_pos]
  zero_on_Iic s hs := by simp [expOneDensity, not_lt.mpr hs]
  lintegral_eq_one := by
    have hcongr : Set.EqOn (fun s ↦ ENNReal.ofReal (expOneDensity s))
        (fun s ↦ ENNReal.ofReal (Real.exp (-s))) (Set.Ioi 0) := fun s hs ↦ by
      simp [expOneDensity, hs.out]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) volume := by
      simpa using exp_neg_integrableOn_Ioi (0 : ℝ) zero_lt_one
    have hval : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) = 1 := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto'
        (f := fun t : ℝ ↦ -Real.exp (-t)) (f' := fun t : ℝ ↦ Real.exp (-t))
        (fun x _ ↦
          (((hasDerivAt_id x).neg.exp.neg).congr_deriv (by simp)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl))
        hint (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)]
      simp
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun s ↦ (Real.exp_pos _).le), hval, ENNReal.ofReal_one]
  finite_first_moment := by
    have hcongr : Set.EqOn (fun s ↦ s * Real.exp (-s)) (fun s ↦ s * expOneDensity s) (Set.Ioi 0) :=
      fun s hs ↦ by simp [expOneDensity, hs.out]
    have hint : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-s)) (Set.Ioi 0) volume := by
      refine integrableOn_Ioi_deriv_of_nonneg' (l := (0 : ℝ))
        (g := fun x : ℝ ↦ -(x + 1) * Real.exp (-x))
        (g' := fun x : ℝ ↦ x * Real.exp (-x)) (fun x _ ↦ ?_)
        (fun x hx ↦ mul_nonneg hx.out.le (Real.exp_pos _).le) ?_
      · refine ((((hasDerivAt_id x).add_const (1 : ℝ)).neg.mul
          (hasDerivAt_id x).neg.exp).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by
            simp only [Pi.mul_apply, Pi.neg_apply, id_eq])).congr_deriv
          (by simp only [Pi.neg_apply, id_eq]; ring)
      · have h1 : (fun x : ℝ ↦ -(x + 1) * Real.exp (-x)) =
            fun x ↦ -(x ^ 1 * Real.exp (-x) + Real.exp (-x)) := funext fun x ↦ by ring
        rw [h1]
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
          Real.tendsto_exp_neg_atTop_nhds_zero).neg
    exact hint.congr_fun hcongr measurableSet_Ioi

/-- Joint non-vacuity of `liouville_ergodicity` instantiated at $N = 2$, $V = \text{witnessV2}$,
$h = 1/2$, $\rho(s) = \mathbf{1}_{(0,\infty)}(s) e^{-s}$, $\psi_0 = g_1(1/2)$, and $f \equiv 1$. -/
theorem nonvacuity_liouville_ergodicity :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ tauLaw expOneDensity),
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
        (fun _ : energySurface (witnessV2 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) ↦ (1 : ℝ))
          (pdmpStateOnEnergy witnessV2_posDef
            ⟨g1 (1 / 2), g1_mem_energySurface witnessV2.1 (by norm_num)⟩ ω t))
        atTop (𝓝 (∫ _ : energySurface (witnessV2 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2),
          (1 : ℝ) ∂(liouvilleMeasure (witnessV2 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2)))) :=
  liouville_ergodicity ⟨mem_Vplus_witnessV2, mem_VindSharp_witnessV2⟩ (by norm_num)
    isInterFlipDensity_expOne ⟨g1 (1 / 2), g1_mem_energySurface witnessV2.1 (by norm_num)⟩
    measurable_const ⟨1, fun _ ↦ by norm_num⟩

end JointNonVacuityWitness

end

end Papers.arxiv_1503_04531
