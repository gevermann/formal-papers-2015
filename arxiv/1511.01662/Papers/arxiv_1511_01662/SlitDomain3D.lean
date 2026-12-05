module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karina Gulyaeva, Sergei Kalmykov, Elena
   Prilepkina, "Extremal decomposition problems in the Euclidean space", arXiv:1511.01662v1,
   https://arxiv.org/abs/1511.01662. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_01662.Defs
public import Papers.arxiv_1511_01662.RemovableSingularity
public import Papers.arxiv_1511_01662.Uniqueness
public import Papers.arxiv_1511_01662.BallRobin
public import Papers.arxiv_1511_01662.HalfBall3D
public import Papers.arxiv_1511_01662.WienerRobin

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 3D Slit Domains, Mixed Half-Ball Robin Functions, and Reduced-Modulus Counterexample

Concrete 3D slit-disk and annulus-slit unit-ball domains (`r₀ = 9/10`), planar-disk Wiener
verification, mixed Robin function on `(upperHalfBall3D, halfBallAnnulusBoundary3D)` via
even-extension Sobolev gluing, explicit full-Dirichlet Green function on `lowerHalfBall3D`, and
quantitative bounds refuting the unrepaired split-boundary inequality, under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti (HasWeakFDerivOn W1p)
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "e₂" => (EuclideanSpace.single (2 : Fin 3) : ℝ → E3)
local notation "λ₃" => fundamentalConst 3
local notation "U3" => upperHalfBall3D
local notation "L3" => lowerHalfBall3D
local notation "ρZ" => reflectZ3D
local notation "B3" => ball (0 : E3) 1
local notation "∂B3" => frontier (ball (0 : E3) 1)
local notation "gR" => robinFunction
local notation "cR" => robinRegularConst
local notation "GB" => ballDirichletGreen 3 0 1
private lemma cont2 : Continuous (fun x : E3 ↦ x 2) := PiLp.continuous_apply 2 _ 2
private lemma ne_of_2 {a b : E3} (h : a 2 ≠ b 2) : a ≠ b := fun e ↦ h (congrArg (· 2) e)
private lemma openU : IsOpen U3 := isBoundedDomain_upperHalfBall3D.isOpen
private lemma openL : IsOpen L3 := isBoundedDomain_lowerHalfBall3D.isOpen
private lemma lam3_pos : 0 < λ₃ := fundamentalConst_pos le_rfl
private lemma norm_e2 (t : ℝ) : ‖e₂ t‖ = |t| := by rw [PiLp.norm_single, Real.norm_eq_abs]
private lemma abs2_le (x : E3) : |x 2| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 2
private lemma ref_2 (x : E3) : (ρZ x) 2 = -x 2 := by simp
private lemma pairB3 : IsWeakRobinPair B3 ∂B3 := isWeakRobinPair_ball le_rfl 0 one_pos
private lemma hbU : {x ∈ B3 | 0 < (1 : ℝ) * x 2} = U3 := by ext; simp
private lemma hbL : {x ∈ B3 | 0 < (-1 : ℝ) * x 2} = L3 := by ext; simp

/-! ### 1. Concrete 3D slit domains (r₀ = 9/10) -/
section SlitDomains

/-- Closed equatorial disk of radius `9/10` in `ℝ³`. -/
def diskSlit3D : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧ ‖x‖ ≤ 9 / 10}
theorem diskSlit3D_def : diskSlit3D = {x | x 2 = 0 ∧ ‖x‖ ≤ 9 / 10} := by rfl
@[simp, grind =] theorem mem_diskSlit3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ diskSlit3D ↔ x 2 = 0 ∧ ‖x‖ ≤ 9 / 10 := by rfl

/-- Unit ball in `ℝ³` slit along `diskSlit3D`. -/
def slitDiskDomain3D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1 \ diskSlit3D
theorem slitDiskDomain3D_def : slitDiskDomain3D = Metric.ball 0 1 \ diskSlit3D := by rfl
@[simp, grind =] theorem mem_slitDiskDomain3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ slitDiskDomain3D ↔ ‖x‖ < 1 ∧ (x 2 ≠ 0 ∨ 9 / 10 < ‖x‖) := by
  rw [slitDiskDomain3D_def, Set.mem_sdiff, mem_ball, dist_zero_right, mem_diskSlit3D_iff,
    not_and_or, not_le]

/-- Closed equatorial annulus `9/10 ≤ ‖x‖ ≤ 1` in `ℝ³`. -/
def annulusSlit3D : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧ 9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
theorem annulusSlit3D_def : annulusSlit3D = {x | x 2 = 0 ∧ 9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by rfl
@[simp, grind =] theorem mem_annulusSlit3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ annulusSlit3D ↔ x 2 = 0 ∧ 9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by rfl

/-- Unit ball in `ℝ³` slit along `annulusSlit3D`. -/
def annulusSlitDomain3D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1 \ annulusSlit3D
theorem annulusSlitDomain3D_def : annulusSlitDomain3D = Metric.ball 0 1 \ annulusSlit3D := by rfl
@[simp, grind =] theorem mem_annulusSlitDomain3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ annulusSlitDomain3D ↔ ‖x‖ < 1 ∧ (x 2 ≠ 0 ∨ ‖x‖ < 9 / 10) := by
  rw [annulusSlitDomain3D_def, Set.mem_sdiff, mem_ball, dist_zero_right, mem_annulusSlit3D_iff]
  exact and_congr_right fun hx ↦ ⟨fun hn ↦ by by_contra! h; exact hn ⟨h.1, h.2, hx.le⟩,
    fun h ⟨h0, h9, _⟩ ↦ h.elim (· h0) h9.not_gt⟩

/-- Boundary portion `{x ∈ frontier upperHalfBall3D | 9 / 10 ≤ ‖x‖}` of `upperHalfBall3D`. -/
def halfBallAnnulusBoundary3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ frontier upperHalfBall3D | 9 / 10 ≤ ‖x‖}
theorem halfBallAnnulusBoundary3D_def :
    halfBallAnnulusBoundary3D = {x ∈ frontier upperHalfBall3D | 9 / 10 ≤ ‖x‖} := by rfl
@[simp, grind =] theorem mem_halfBallAnnulusBoundary3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ halfBallAnnulusBoundary3D ↔ x ∈ frontier upperHalfBall3D ∧ 9 / 10 ≤ ‖x‖ := by rfl

/-- `diskSlit3D` is closed in `ℝ³`. -/
theorem isClosed_diskSlit3D : IsClosed diskSlit3D :=
  (isClosed_eq cont2 continuous_const).inter (isClosed_le continuous_norm continuous_const)
/-- `annulusSlit3D` is closed in `ℝ³`. -/
theorem isClosed_annulusSlit3D : IsClosed annulusSlit3D :=
  (isClosed_eq cont2 continuous_const).inter ((isClosed_le continuous_const
    continuous_norm).inter (isClosed_le continuous_norm continuous_const))
/-- `halfBallAnnulusBoundary3D` is closed in `ℝ³`. -/
theorem isClosed_halfBallAnnulusBoundary3D : IsClosed halfBallAnnulusBoundary3D :=
  isClosed_frontier.inter (isClosed_le continuous_const continuous_norm)

private lemma u1 {x : E3} (h : x ∈ U3) : ‖x‖ < 1 := (mem_upperHalfBall3D_iff.mp h).1
private lemma u2 {x : E3} (h : x ∈ U3) : 0 < x 2 := (mem_upperHalfBall3D_iff.mp h).2
private lemma l1 {x : E3} (h : x ∈ L3) : ‖x‖ < 1 := (mem_lowerHalfBall3D_iff.mp h).1
private lemma l2 {x : E3} (h : x ∈ L3) : x 2 < 0 := (mem_lowerHalfBall3D_iff.mp h).2
private lemma ds0 : ∀ x ∈ diskSlit3D, x 2 = 0 := fun _ h ↦ h.1
private lemma as0 : ∀ x ∈ annulusSlit3D, x 2 = 0 := fun _ h ↦ h.1
private lemma clHB {s : ℝ} (hs : s = 1 ∨ s = -1) {D : Set E3}
    (hD : D = {x ∈ B3 | 0 < s * x 2}) {x : E3} : x ∈ closure D ↔ ‖x‖ ≤ 1 ∧ 0 ≤ s * x 2 := by
  have ⟨ha, hsq⟩ : |s| = 1 ∧ s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨fun hx ↦ closure_minimal (fun _ hy ↦ hD ▸ hy |> fun h ↦
      ⟨(mem_ball_zero_iff.mp h.1).le, h.2.le⟩) ((isClosed_le continuous_norm
      continuous_const).inter (isClosed_le continuous_const (continuous_const.mul cont2))) hx,
    fun ⟨hx1, hx2⟩ ↦ ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • e₂ (s / 2)) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ ↦ (1 - t) • x + t • e₂ (s / 2)) from
      by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ⟨ht0, ht1⟩ ↦
    hD ▸ ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le,
        norm_e2, abs_div, ha]; norm_num; nlinarith), by simp; nlinarith [hsq]⟩)
private lemma frHB {s : ℝ} (hs : s = 1 ∨ s = -1) {D : Set E3} (hDo : IsOpen D)
    (hD : D = {x ∈ B3 | 0 < s * x 2}) {x : E3} :
    x ∈ frontier D ↔ ‖x‖ ≤ 1 ∧ 0 ≤ s * x 2 ∧ (‖x‖ = 1 ∨ x 2 = 0) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [frontier, hDo.interior_eq, Set.mem_sdiff, clHB hs hD, hD]
  simp only [mem_ofPred_eq, mem_ball_zero_iff, not_and, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h1.2, (eq_or_lt_of_le h1.1).imp id fun hlt ↦
    (mul_eq_zero.mp (le_antisymm (h2 hlt) h1.2)).resolve_left hs0⟩, fun ⟨h1, h2, hbd⟩ ↦
    ⟨⟨h1, h2⟩, fun hlt ↦ hbd.elim (fun e ↦ absurd hlt e.not_lt) fun h0 ↦ by simp [h0]⟩⟩
private lemma clU {x : E3} : x ∈ closure U3 ↔ ‖x‖ ≤ 1 ∧ 0 ≤ x 2 := by
  simpa using clHB (Or.inl rfl) hbU.symm
private lemma frU {x : E3} : x ∈ frontier U3 ↔ ‖x‖ ≤ 1 ∧ 0 ≤ x 2 ∧ (‖x‖ = 1 ∨ x 2 = 0) := by
  simpa using frHB (Or.inl rfl) openU hbU.symm
private lemma U_sdiff {S : Set E3} (hS : ∀ x ∈ S, x 2 = 0) : U3 ⊆ B3 \ S :=
  fun _ hx ↦ ⟨mem_ball_zero_iff.mpr (u1 hx), fun h ↦ (u2 hx).ne' (hS _ h)⟩
private lemma L_sdiff {S : Set E3} (hS : ∀ x ∈ S, x 2 = 0) : L3 ⊆ B3 \ S :=
  fun _ hx ↦ ⟨mem_ball_zero_iff.mpr (l1 hx), fun h ↦ (l2 hx).ne (hS _ h)⟩
private lemma cl_UL {x : E3} (hx : ‖x‖ ≤ 1) : x ∈ closure (U3 ∪ L3) :=
  (le_total 0 (x 2)).elim (fun h ↦ closure_mono subset_union_left (clU.mpr ⟨hx, h⟩))
    fun h ↦ closure_mono subset_union_right ((clHB (Or.inr rfl) hbL.symm).mpr ⟨hx, by linarith⟩)
private lemma cl_sdiff {S : Set E3} (hS : ∀ x ∈ S, x 2 = 0) : closure (B3 \ S) = closedBall 0 1 :=
  (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall).antisymm
    fun _ hx ↦ closure_mono (union_subset (U_sdiff hS) (L_sdiff hS))
      (cl_UL (mem_closedBall_zero_iff.mp hx))
private lemma fr_sdiff {S : Set E3} (hSc : IsClosed S) (hSb : S ⊆ closedBall 0 1)
    (hSe : ∀ x ∈ S, x 2 = 0) : frontier (B3 \ S) = sphere 0 1 ∪ S := by
  rw [frontier, cl_sdiff hSe, (isOpen_ball.sdiff hSc).interior_eq]; ext x
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, mem_union, mem_sphere]
  exact ⟨fun ⟨hx1, hn⟩ ↦ (eq_or_lt_of_le hx1).imp id fun hlt ↦ by_contra fun hS ↦ hn ⟨hlt, hS⟩,
    fun h ↦ h.elim (fun heq ↦ ⟨heq.le, fun h ↦ lt_irrefl _ (heq ▸ h.1)⟩)
      fun hxS ↦ ⟨mem_closedBall_zero_iff.mp (hSb hxS), fun h ↦ h.2 hxS⟩⟩
private lemma bdd_sdiff {S : Set E3} (hSc : IsClosed S) (hSe : ∀ x ∈ S, x 2 = 0)
    {p : E3} (hp : p ∈ B3 \ S) (hp2 : p 2 = 0) : IsBoundedDomain (B3 \ S) := by
  obtain ⟨r, hr0, hb⟩ := Metric.isOpen_iff.mp (isOpen_ball.sdiff hSc) p hp
  have hq : ∀ {s : ℝ}, |s| = r / 2 → p + e₂ s ∈ ball p r := fun hs ↦ by
    simp [mem_ball, dist_eq_norm, hs, half_lt_self hr0]
  have hpP := hq (abs_of_pos (half_pos hr0))
  have hpN := hq (by rw [abs_neg, abs_of_pos (half_pos hr0)])
  have hpc := (isBoundedDomain_upperHalfBall3D.isPreconnected.union' ⟨_, mem_upperHalfBall3D_iff.mpr
    ⟨mem_ball_zero_iff.mp (hb hpP).1, by simp [hp2, hr0]⟩, hpP⟩
    (convex_ball p r).isPreconnected).union' ⟨_, Or.inr hpN, mem_lowerHalfBall3D_iff.mpr
      ⟨mem_ball_zero_iff.mp (hb hpN).1, by simp [hp2]; linarith⟩⟩
    isBoundedDomain_lowerHalfBall3D.isPreconnected
  refine isBoundedDomain_iff.mpr ⟨isOpen_ball.sdiff hSc, ⟨p, hp⟩, hpc.subset_closure
    (fun _ h ↦ by rcases h with (h | h) | h; exacts [U_sdiff hSe h, hb h, L_sdiff hSe h])
    (fun _ hz ↦ closure_mono (union_subset (subset_union_left.trans subset_union_left)
      subset_union_right) (cl_UL (mem_ball_zero_iff.mp hz.1).le)),
    isBounded_ball.subset sdiff_subset⟩

/-- `slitDiskDomain3D` is a bounded domain in `ℝ³`. -/
theorem isBoundedDomain_slitDiskDomain3D : IsBoundedDomain slitDiskDomain3D :=
  bdd_sdiff isClosed_diskSlit3D ds0 ((mem_slitDiskDomain3D_iff (x := EuclideanSpace.single 0
    (19 / 20 : ℝ))).mpr ⟨by rw [PiLp.norm_single]; norm_num,
      Or.inr (by rw [PiLp.norm_single]; norm_num)⟩) (by simp)
/-- `annulusSlitDomain3D` is a bounded domain in `ℝ³`. -/
theorem isBoundedDomain_annulusSlitDomain3D : IsBoundedDomain annulusSlitDomain3D :=
  bdd_sdiff isClosed_annulusSlit3D as0
    ((mem_annulusSlitDomain3D_iff (x := 0)).mpr ⟨by norm_num, Or.inr (by norm_num)⟩) rfl
/-- Exact frontier `S(0, 1) ∪ diskSlit3D` of `slitDiskDomain3D`. -/
theorem frontier_slitDiskDomain3D : frontier slitDiskDomain3D = Metric.sphere 0 1 ∪ diskSlit3D :=
  fr_sdiff isClosed_diskSlit3D
    (fun _ hx ↦ mem_closedBall_zero_iff.mpr (hx.2.trans (by norm_num))) ds0
/-- Exact frontier `S(0, 1) ∪ annulusSlit3D` of `annulusSlitDomain3D`. -/
theorem frontier_annulusSlitDomain3D :
    frontier annulusSlitDomain3D = Metric.sphere 0 1 ∪ annulusSlit3D :=
  fr_sdiff isClosed_annulusSlit3D (fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2.2) as0

private lemma wiener_ann {S : Set E3} (a b r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀_le : 2 * r₀ ≤ b - a)
    (ha : a = 0 ∨ r₀ < 2 * a) (hS : ∀ x, x ∈ S ↔ x 2 = 0 ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b) {ξ : E3}
    (hξ : ξ ∈ S) : HasWienerConditionAt volume (B3 \ S) ξ := by
  obtain ⟨hξ2, hξa, hξb⟩ := (hS ξ).mp hξ
  refine hasWienerConditionAt_of_exists_plane_closedBall hξ2 hr₀ fun r ⟨hr, hrr₀⟩ ↦ ?_
  by_cases hsm : ‖ξ‖ ≤ r / 2
  · have ha0 := ha.resolve_right fun h ↦ by linarith
    exact ⟨0, rfl, fun y ⟨hy2, hyd⟩ ↦ ⟨fun hD ↦ hD.2 ((hS y).mpr ⟨hy2, ha0 ▸ norm_nonneg _,
      by rw [dist_zero_right] at hyd; linarith⟩),
      mem_closedBall.mpr (by linarith [dist_triangle y 0 ξ, dist_zero_left ξ])⟩⟩
  · have hξp : 0 < ‖ξ‖ := by linarith [not_le.mp hsm]
    let t := if ‖ξ‖ ≤ (a + b) / 2 then r / 4 else -(r / 4); let c := (1 + t / ‖ξ‖) • ξ
    have ht : |t| = r / 4 := by dsimp [t]; split_ifs <;> simp [abs_of_pos (div_pos hr four_pos)]
    have hcn : ‖c‖ = ‖ξ‖ + t := by
      have h1 : |t / ‖ξ‖| < 1 / 2 := by rw [abs_div, abs_of_pos hξp, ht, div_lt_iff₀ hξp]; linarith
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_lt.mp h1).1]), add_mul, one_mul]
      field_simp [hξp.ne']
    refine ⟨c, by simp [c, hξ2], fun y ⟨hy2, hyd⟩ ↦ ⟨fun hD ↦ hD.2 ((hS y).mpr ⟨hy2, ?_, ?_⟩),
      mem_closedBall.mpr ((dist_triangle y c ξ).trans (by
        rw [dist_eq_norm c ξ, show c - ξ = (t / ‖ξ‖) • ξ by simp [c, add_smul], norm_smul,
          Real.norm_eq_abs, abs_div, abs_of_pos hξp, ht, div_mul_cancel₀ _ hξp.ne']; linarith))⟩⟩
    all_goals
      have := abs_le.mp (dist_eq_norm y c ▸ abs_norm_sub_norm_le y c)
      dsimp only [t] at hcn; split_ifs at hcn <;> linarith
private lemma pair_sdiff {S : Set E3} (hD : IsBoundedDomain (B3 \ S))
    (hfr : frontier (B3 \ S) = sphere 0 1 ∪ S) (a b r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_le : 2 * r₀ ≤ b - a) (ha : a = 0 ∨ r₀ < 2 * a)
    (hS : ∀ x, x ∈ S ↔ x 2 = 0 ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ b) :
    IsWeakRobinPair (B3 \ S) (frontier (B3 \ S)) :=
  isWeakRobinPair_frontier_of_forall_wiener le_rfl hD fun _ hξ ↦ (hfr ▸ hξ).elim
    (fun h ↦ (hasWienerConditionAt_ball volume 0 one_pos
      (frontier_ball (0 : E3) one_ne_zero ▸ h)).anti_set sdiff_subset)
    (wiener_ann a b r₀ hr₀ hr₀_le ha hS)

/-- `(slitDiskDomain3D, frontier slitDiskDomain3D)` is a weak Robin pair. -/
theorem isWeakRobinPair_slitDiskDomain3D_frontier :
    IsWeakRobinPair slitDiskDomain3D (frontier slitDiskDomain3D) :=
  pair_sdiff isBoundedDomain_slitDiskDomain3D frontier_slitDiskDomain3D 0 (9 / 10) (9 / 20)
    (by norm_num) (by norm_num) (Or.inl rfl) fun _ ↦ by simp [mem_diskSlit3D_iff, norm_nonneg]
/-- `(annulusSlitDomain3D, frontier annulusSlitDomain3D)` is a weak Robin pair. -/
theorem isWeakRobinPair_annulusSlitDomain3D_frontier :
    IsWeakRobinPair annulusSlitDomain3D (frontier annulusSlitDomain3D) :=
  pair_sdiff isBoundedDomain_annulusSlitDomain3D frontier_annulusSlitDomain3D (9 / 10) 1 (1 / 20)
    (by norm_num) (by norm_num) (Or.inr (by norm_num)) fun _ ↦ mem_annulusSlit3D_iff

end SlitDomains

local notation "DS" => slitDiskDomain3D
local notation "∂DS" => frontier slitDiskDomain3D
local notation "DA" => annulusSlitDomain3D
local notation "∂DA" => frontier annulusSlitDomain3D
local notation "ΓA" => halfBallAnnulusBoundary3D
local notation "pairS" => isWeakRobinPair_slitDiskDomain3D_frontier
local notation "pairA" => isWeakRobinPair_annulusSlitDomain3D_frontier
private lemma a1 {x : E3} (h : x ∈ DA) : ‖x‖ < 1 := (mem_annulusSlitDomain3D_iff.mp h).1
private lemma robA {z : E3} (hz : z ∈ DA) :
    IsRobinFunction DA ∂DA z (gR DA ∂DA z) (cR DA ∂DA z) :=
  robinFunction_self ▸ isWeakRobinPair_annulusSlitDomain3D_frontier.isRobinFunction_robinFunction hz
private lemma robS {z : E3} (hz : z ∈ DS) :
    IsRobinFunction DS ∂DS z (gR DS ∂DS z) (cR DS ∂DS z) :=
  robinFunction_self ▸ isWeakRobinPair_slitDiskDomain3D_frontier.isRobinFunction_robinFunction hz

/-! ### 2. Mixed Robin function on (upperHalfBall3D, halfBallAnnulusBoundary3D) -/
section MixedHalfBall

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "nHS" => TauCeti.normalHalfSpace (E := E2) 0
private def ρE : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := ρZ; invFun := ρZ; left_inv := reflectZ3D_reflectZ3D; right_inv := reflectZ3D_reflectZ3D
  norm_map' := norm_reflectZ3D; map_smul' _ _ := by ext i; simp [reflectZ3D_apply]
  map_add' _ _ := by ext i; simp [reflectZ3D_apply]; split_ifs <;> ring
private lemma ρE_apply (x : E3) : ρE x = ρZ x := rfl
private lemma ρE_pre_U : ρE ⁻¹' U3 = L3 := by ext; simp [ρE_apply]
private lemma norm_sub_ρZ (a b : E3) : ‖ρZ a - b‖ = ‖a - ρZ b‖ := by
  rw [← ρE.norm_map (a - ρZ b), map_sub]; simp [ρE_apply]
private lemma ρZ_eq_self {x : E3} (hx : x 2 = 0) : ρZ x = x := by
  ext i; rw [reflectZ3D_apply]; split_ifs with h <;> [rw [h, hx, neg_zero]; rfl]
private lemma ΓA_ne : Set.Nonempty ΓA :=
  ⟨e₂ 1, by simp [mem_halfBallAnnulusBoundary3D_iff, frU]; norm_num⟩

/-- Mixed Dirichlet-Neumann Robin function on `(upperHalfBall3D, halfBallAnnulusBoundary3D)`. -/
def halfBallAnnulusRobin (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D) y x +
    robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D) (reflectZ3D y) x
theorem halfBallAnnulusRobin_def (y x : EuclideanSpace ℝ (Fin 3)) :
    halfBallAnnulusRobin y x =
      robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D) y x +
        robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D) (reflectZ3D y) x := by
  rfl

private lemma rob_comp_refZ {D Γ : Set E3} (hΓne : Γ.Nonempty) (hD : ∀ {z}, ρZ z ∈ D ↔ z ∈ D)
    (hΓ : ∀ {z}, ρZ z ∈ Γ ↔ z ∈ Γ) {y : E3} (hy : y ∈ D) {g : E3 → ℝ} {c : ℝ}
    (hg : IsRobinFunction D Γ (ρZ y) g c) : IsRobinFunction D Γ y (fun z ↦ g (ρZ z)) c := by
  let mp := ρE.measurePreserving; let me := ρE.toHomeomorph.measurableEmbedding
  let Ω : Opens E3 := ⟨D, hg.isBoundedDomain.isOpen⟩
  have hcl : ∀ z ∈ closure D, ρZ z ∈ closure D := fun _ hz ↦ closure_minimal
    (fun _ hw ↦ by rw [Set.mem_preimage, ρE_apply]; exact subset_closure (hD.mpr hw))
    (isClosed_closure.preimage ρE.continuous) hz
  have hpre : ∀ a r, ρE ⁻¹' (D \ ball a r) = D \ ball (ρZ a) r := fun a r ↦ Set.ext fun _ ↦ by
    simp only [Set.mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, ρE_apply, hD, norm_sub_ρZ]
  have hΩ : (Ω : Set _) = ρE.toAffineIsometryEquiv ⁻¹' (Ω : Set _) := Set.ext fun _ ↦ hD.symm
  have hgrad : ∀ z : E3, ∇ (fun u ↦ g (ρZ u)) z = ρZ (∇ g (ρZ z)) :=
    fun z ↦ TauCeti.gradient_comp_linearIsometryEquiv_right ρE g z
  refine isRobinFunction_iff.mpr ⟨hg.isBoundedDomain, hg.subset_frontier, hg.isClosed, hy,
    fun _ ⟨hzD, hzne⟩ ↦ (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff ρE).mpr
      (hg.harmonicOnNhd _ ⟨hD.mpr hzD, fun h ↦ hzne (ρE.injective h)⟩),
    hg.continuousOn.comp ρE.continuous.continuousOn fun _ ⟨hz, hne⟩ ↦
      ⟨hcl _ hz, fun h ↦ hne (ρE.injective h)⟩, fun _ hz ↦ hg.eq_zero_on _ (hΓ.mpr hz),
    (hg.tendsto_sub.comp (show Tendsto ρE (𝓝[≠] y) (𝓝[≠] ρZ y) from tendsto_nhdsWithin_iff.mpr
      ⟨(ρE.continuous.tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hz h ↦ hz (ρE.injective h)⟩)).congr fun _ ↦ by
      simp [ρE_apply, norm_sub_ρZ],
    fun r hr ↦ by
      simp_rw [hgrad, norm_reflectZ3D]
      rw [← reflectZ3D_reflectZ3D y, ← hpre (ρZ y) r]
      exact (mp.integrableOn_comp_preimage me).mpr
        (hg.integrableOn_norm_gradient_sq_sdiff_ball hr),
    fun _ r hr φ φ₀ hφ₀_c hφ_v hφ₀_d hφ₀_p ↦ ?_, hΓne.ne_empty.elim⟩
  let ψ := W1p.compAffineIsometryEquivL ρE.toAffineIsometryEquiv hΩ φ
  have hmp : MeasurePreserving ρE (volume.restrict D) (volume.restrict D) := by
    simpa [show ρE ⁻¹' D = D from Set.ext fun _ ↦ hD] using
      mp.restrict_preimage (s := D) Ω.isOpen.measurableSet
  have hibp := hg.integral_inner_gradient_eq_zero hΓne hr ψ
    (hφ₀_c.comp ρE.continuous.continuousOn hcl) ((W1p.value_compAffineIsometryEquivL_ae _ hΩ φ
      ).trans ((hmp.quasiMeasurePreserving.ae hφ_v).mono fun _ hz ↦ by simpa [ρE_apply] using hz))
    (fun _ hz ↦ hφ₀_d _ (hΓ.mpr hz)) fun _ hz ↦ hφ₀_p (ρZ _)
      (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_ρZ]; exact mem_closedBall.mp hz))
  have heq : (fun z ↦ ⟪∇ g z, W1p.gradient ψ z⟫_ℝ) =ᵐ[volume.restrict (D \ ball (ρZ y) r)]
      fun z ↦ ⟪∇ (fun u ↦ g (ρZ u)) (ρE z), W1p.gradient φ (ρE z)⟫_ℝ :=
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset (W1p.gradient_compAffineIsometryEquivL_ae
      ρE.toAffineIsometryEquiv hΩ φ)).mono fun w hw ↦ by
        dsimp only; rw [show W1p.gradient ψ w = ρZ (W1p.gradient φ (ρZ w)) from hw,
          ← inner_reflectZ3D_left, ρE_apply, hgrad (ρZ w), reflectZ3D_reflectZ3D]
  rw [integral_congr_ae heq, ← hpre y r, mp.setIntegral_preimage_emb me
    (fun x ↦ ⟪∇ (fun u ↦ g (ρZ u)) x, W1p.gradient φ x⟫_ℝ) (D \ ball y r)] at hibp
  exact hibp

/-- Reflection symmetry of `robinFunction` on `annulusSlitDomain3D`. -/
theorem robinFunction_annulusSlitDomain3D_reflectZ3D {y x : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ annulusSlitDomain3D) (hx : x ∈ closure annulusSlitDomain3D) :
    robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D)
        (reflectZ3D y) (reflectZ3D x) =
      robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D) y x := by
  have hD : ∀ {z}, ρZ z ∈ DA ↔ z ∈ DA := by simp [mem_annulusSlitDomain3D_iff]
  have hΓne := isBoundedDomain_annulusSlitDomain3D.frontier_nonempty (by omega)
  obtain ⟨heq, hc⟩ := (rob_comp_refZ hΓne hD (by simp [frontier_annulusSlitDomain3D]) hy
    (robA (hD.mpr hy))).eq_of_nonempty le_rfl hΓne (robA hy)
  exact (eq_or_ne x y).elim (fun h ↦ by subst h; simp [hc]) fun hne ↦ heq ⟨hx, hne⟩

private lemma meas_z0 : volume {x : E3 | x 2 = 0} = 0 :=
  (show {x : E3 | x 2 = 0} = {x | ⟪x, e₂ 1⟫_ℝ = 0} from
    Set.ext fun _ ↦ by simp [EuclideanSpace.inner_single_right]) ▸
    Measure.addHaar_setOf_inner_eq volume (ne_of_2 (by simp)) 0
private lemma cont_even {φ₀ : E3 → ℝ} (hφ₀ : ContinuousOn φ₀ (closure U3)) :
    ContinuousOn (fun x ↦ if 0 ≤ x 2 then φ₀ x else φ₀ (ρZ x)) (closedBall 0 1) := by
  let absZ (x : E3) := x + (|x 2| - x 2) • e₂ 1
  rw [show (fun x ↦ if 0 ≤ x 2 then φ₀ x else φ₀ (ρZ x)) = φ₀ ∘ absZ from funext fun x ↦ by
    dsimp [absZ]; split_ifs with h <;> [simp [abs_of_nonneg h];
      (congr 1; ext i; fin_cases i <;> simp [reflectZ3D_apply, abs_of_neg (not_le.mp h)])]]
  refine hφ₀.comp (continuous_id.add (((cont2.abs).sub cont2).smul continuous_const)).continuousOn
    fun x hx ↦ clU.mpr ⟨(sq_le_one_iff₀ (norm_nonneg _)).mp ?_, by simp [absZ]⟩
  have hsq := (sq_le_one_iff₀ (norm_nonneg x)).mpr (mem_closedBall_zero_iff.mp hx)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq ⊢
  simpa [absZ, PiLp.add_apply, PiLp.smul_apply, Real.norm_eq_abs, sq_abs] using hsq
private lemma int_grad {S : Set E3} {Ω : Opens E3} (F : E3 → ℝ) (Φ : W1p volume Ω 2)
    (hF : IntegrableOn (fun z ↦ ‖∇ F z‖ ^ 2) S volume)
    (hΦ : IntegrableOn (fun z ↦ ‖W1p.gradient Φ z‖ ^ 2) S volume) :
    IntegrableOn (fun z ↦ ⟪∇ F z, W1p.gradient Φ z⟫_ℝ) S volume :=
  ((hF.add hΦ).div_const 2).mono' (continuous_inner.measurable.comp ((TauCeti.measurable_gradient
    F).prodMk (Lp.stronglyMeasurable _).measurable)).aestronglyMeasurable (ae_of_all _ fun z ↦
    (Real.norm_eq_abs _).trans_le ((abs_real_inner_le_norm _ _).trans (by
      dsimp; linarith [sq_nonneg (‖∇ F z‖ - ‖W1p.gradient Φ z‖)])))
private def cE : WithLp 2 (ℝ × E2) ≃ₗᵢ[ℝ] E3 where
  toFun p := WithLp.toLp 2 ![p.snd 0, p.snd 1, p.fst]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun x := WithLp.toLp 2 (x 2, WithLp.toLp 2 ![x 0, x 1])
  left_inv _ := congrArg (WithLp.toLp 2) (Prod.ext rfl (by ext i; fin_cases i <;> simp))
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]; ring
private lemma cE_nr (p : WithLp 2 (ℝ × E2)) :
    cE (TauCeti.normalReflection E2 0 p) = ρZ (cE p) := by ext i; fin_cases i <;> simp [cE]
private lemma cE_nlr (p : WithLp 2 (ℝ × E2)) :
    cE (TauCeti.normalLinearReflection E2 p) = ρZ (cE p) := by ext i; fin_cases i <;> simp [cE]
private lemma weakFDeriv_even (φ : W1p volume ⟨U3, openU⟩ 2) {φ₀ : E3 → ℝ}
    (hφ₀ : ContinuousOn φ₀ (closure U3)) (hφ_val : W1p.value φ =ᵐ[volume.restrict U3] φ₀)
    {V : Opens E3} (hVc : IsCompact (closure (V : Set E3))) (hVΩ : closure (V : Set E3) ⊆ DA) :
    HasWeakFDerivOn volume V (fun x ↦ if 0 ≤ x 2 then φ₀ x else φ₀ (ρZ x))
      (fun x ↦ innerSL ℝ (if 0 < x 2 then (W1p.gradient φ : _ → _) x else
        if x 2 < 0 then ρZ ((W1p.gradient φ : _ → _) (ρZ x)) else 0)) := by
  let Ω_pos : Opens _ := ⟨U3, openU⟩; let gφ : E3 → E3 := (W1p.gradient φ : _ → _)
  let mp := cE.measurePreserving; let me := cE.toHomeomorph.measurableEmbedding
  obtain ⟨η, M, hη_cd, _, hη_one, _, hη_ts, hM0, hηM, hgradM⟩ :=
    (hVc.union (hVc.image ρE.continuous)).exists_contDiff_cutoff_with_bounds isOpen_ball fun x h ↦
      mem_ball_zero_iff.mpr <| h.elim (fun h ↦ a1 (hVΩ h)) fun ⟨y, hy, e⟩ ↦ by
        rw [← e, ρE_apply, norm_reflectZ3D]; exact a1 (hVΩ hy)
  let HS : Opens E3 := ⟨{x | 0 < x 2}, isOpen_lt continuous_const cont2⟩
  have hU_hs : Ω_pos ≤ HS := fun _ hx ↦ u2 hx
  have hsupp : (HS : Set _) ∩ tsupport η ⊆ Ω_pos := fun _ ⟨hxH, hxη⟩ ↦
    mem_upperHalfBall3D_iff.mpr ⟨by simpa [mem_ball, dist_zero_right] using hη_ts hxη, hxH⟩
  let w_up := Set.indicator U3 (fun x ↦ η x * φ₀ x)
  let G_up := Set.indicator U3 (fun x ↦ η x • gφ x + φ₀ x • ∇ η x)
  have hU_m := openU.measurableSet; have hφ_ae := (ae_restrict_iff' hU_m).1 hφ_val
  let hη' : ∀ x ∈ Ω_pos, |η x| ≤ M := fun _ _ ↦ hηM _
  let hg' : ∀ x ∈ Ω_pos, ‖∇ η x‖ ≤ M := fun _ _ ↦ hgradM _
  have hw_hs : HasWeakFDerivOn volume HS w_up (fun x ↦ innerSL ℝ (G_up x)) :=
    ((W1p.hasWeakFDerivOn (W1p.localizeL hU_hs η hη_cd hM0 hη' hg' hsupp φ)).congr_ae <| by
      filter_upwards [W1p.value_localizeL_ae hU_hs hη_cd hM0 hη' hg' hsupp φ,
        ae_restrict_of_ae hφ_ae] with x hx hv
      rw [hx]; by_cases h : x ∈ U3 <;> simp [Ω_pos, w_up, h, hv]).congr_ae_deriv <| by
      filter_upwards [W1p.gradient_localizeL_ae hU_hs hη_cd hM0 hη' hg' hsupp φ,
        ae_restrict_of_ae hφ_ae] with x hx hv
      rw [hx]; by_cases h : x ∈ U3 <;> simp [Ω_pos, G_up, gφ, h, hv]
  have hU_cpt := isBoundedDomain_upperHalfBall3D.isBounded.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (Ω_pos : Set E3)) :=
    ⟨by simpa [Ω_pos] using isBoundedDomain_upperHalfBall3D.isBounded.measure_lt_top⟩
  have hG_int : Integrable G_up volume := (integrable_indicator_iff hU_m).mpr
    (((((Lp.memLp (W1p.gradient φ)).integrable one_le_two).norm.const_mul M).mono'
      (hη_cd.continuous.aestronglyMeasurable.smul (Lp.stronglyMeasurable _).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hηM x) (norm_nonneg _)))).add (((hφ₀.smul
          (hη_cd.continuous_gradient (by simp)).continuousOn).integrableOn_compact hU_cpt
            ).mono_set subset_closure))
  have hnotU : ∀ p ∉ (nHS : Set _), cE p ∉ U3 := fun p hp hU ↦
    hp <| (TauCeti.mem_normalHalfSpace 0 p).mpr (by simpa [cE] using u2 hU)
  let G_c := fun p ↦ cE.symm (G_up (cE p))
  have hw_V := (((((cE.toContinuousLinearEquiv.hasWeakFDerivOn_comp_iff mp (show (nHS : Set _) =
      cE ⁻¹' HS from by ext p; simp [TauCeti.mem_normalHalfSpace, HS, cE])).mpr hw_hs
      ).congr_ae_deriv (ae_of_all _ fun _ ↦ by
        ext v; simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
        rw [← cE.inner_map_map, cE.apply_symm_apply])
      ).add_comp_normalReflection ((mp.integrable_comp_emb me).mpr ((integrable_indicator_iff
      hU_m).mpr (((hη_cd.continuous.continuousOn.mul hφ₀).integrableOn_compact hU_cpt
      ).mono_set subset_closure))).locallyIntegrable
      (by simpa [G_c, Function.comp_def] using ((mp.integrable_comp_emb me).mpr
        (cE.symm.toContinuousLinearMap.integrable_comp hG_int)).locallyIntegrable)
      (fun p hp ↦ by dsimp [w_up]; exact indicator_of_notMem (hnotU p hp) _)
      (fun p hp ↦ by simp only [G_up, indicator_of_notMem (hnotU p hp), map_zero])
      ).comp_continuousLinearEquiv (U := V) cE.symm.toContinuousLinearEquiv
      cE.symm.measurePreserving fun _ _ ↦ trivial)
  have hη_loc : ∀ z ∈ closure (V : Set _) ∪ ρZ '' closure (V : Set _), η z = 1 ∧ ∇ η z = 0 :=
    fun z hz ↦ have h1 : η =ᶠ[𝓝 z] 1 := mem_interior_iff_mem_nhds.mp (hη_one hz)
    ⟨h1.eq_of_nhds, by simp [gradient, h1.fderiv_eq]⟩
  have hZ := (ae_restrict_mem V.isOpen.measurableSet).and
    (ae_restrict_of_ae (compl_mem_ae_iff.mpr meas_z0))
  refine (hw_V.congr_ae (hZ.mono fun x ⟨hxV, hx0⟩ ↦ ?_)).congr_ae_deriv
    (hZ.mono fun x ⟨hxV, hx0⟩ ↦ ?_) <;> (
    have h1 := a1 (hVΩ (subset_closure hxV))
    have hxU : x ∈ U3 ↔ 0 < x 2 := by simp [h1]
    have hrxU : ρZ x ∈ U3 ↔ x 2 < 0 := by simp [h1]
    obtain ⟨hηx, hgηx⟩ := hη_loc x (Or.inl (subset_closure hxV))
    obtain ⟨hηrx, hgηrx⟩ := hη_loc (ρZ x) (Or.inr ⟨x, subset_closure hxV, rfl⟩))
  · simp only [Function.comp_apply, w_up, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      cE_nr, cE.apply_symm_apply]
    rcases lt_or_gt_of_ne hx0 with h | h
    · simp [hxU, hrxU, h, h.not_gt, hηrx]
    · simp [hxU, hrxU, h, h.not_gt, h.le, hηx]
  · ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, innerSL_apply_apply]
    rw [← cE.inner_map_map]; refine congrArg₂ (inner ℝ) ?_ (cE.apply_symm_apply v)
    dsimp only [G_c, G_up, gφ]; simp only [map_add, cE_nlr, cE_nr, cE.apply_symm_apply]
    rcases lt_or_gt_of_ne hx0 with h | h
    · simp [hxU, hrxU, h, h.not_gt, hηrx, hgηrx]
    · rw [indicator_of_notMem (hrxU.not.mpr h.le.not_gt)]; simp [hxU, h, hηx, hgηx, ← ρE_apply]
private lemma exists_even_DA (φ : W1p volume ⟨U3, openU⟩ 2) {φ₀ : E3 → ℝ}
    (hφ₀ : ContinuousOn φ₀ (closure U3)) (hφ_val : W1p.value φ =ᵐ[volume.restrict U3] φ₀) :
    let Ω : Opens E3 := ⟨DA, isBoundedDomain_annulusSlitDomain3D.isOpen⟩
    let Φ₀ : E3 → ℝ := fun x ↦ if 0 ≤ x 2 then φ₀ x else φ₀ (ρZ x)
    ∃ Φ_ext : W1p volume Ω 2, W1p.value Φ_ext =ᵐ[volume.restrict DA] Φ₀ ∧
      W1p.gradient Φ_ext =ᵐ[volume.restrict U3] W1p.gradient φ ∧
      W1p.gradient Φ_ext =ᵐ[volume.restrict L3] fun x ↦ ρZ (W1p.gradient φ (ρZ x)) := by
  intro Ω Φ₀; let gφ : E3 → E3 := (W1p.gradient φ : _ → _)
  let G₀ : E3 → E3 := fun x ↦ if 0 < x 2 then gφ x else if x 2 < 0 then ρZ (gφ (ρZ x)) else 0
  have hG_U : ∀ x ∈ U3, G₀ x = gφ x := fun _ hx ↦ by simp [G₀, u2 hx]
  have hG_L : ∀ x ∈ L3, G₀ x = ρZ (gφ (ρZ x)) := fun _ hx ↦ by simp [G₀, l2 hx, (l2 hx).not_gt]
  have hG₀_m : Measurable G₀ := have hm := cont2.measurable
    Measurable.ite (measurableSet_lt measurable_const hm) (Lp.stronglyMeasurable _).measurable
      (Measurable.ite (measurableSet_lt hm measurable_const) (ρE.continuous.measurable.comp
        ((Lp.stronglyMeasurable _).measurable.comp ρE.continuous.measurable)) measurable_const)
  have hφ_g2 := (Lp.memLp (W1p.gradient φ)).norm.integrable_sq
  have hG₀_int : IntegrableOn (fun x ↦ ‖G₀ x‖ ^ 2) DA volume :=
    ((IntegrableOn.congr_fun hφ_g2 (fun x hx ↦ by rw [hG_U x hx])
      openU.measurableSet).union (IntegrableOn.congr_fun (ρE_pre_U ▸
        (ρE.measurePreserving.integrableOn_comp_preimage
          ρE.toHomeomorph.measurableEmbedding).mpr hφ_g2)
        (fun x hx ↦ by simp [ρE_apply, hG_L x hx, gφ]) openL.measurableSet)).union
      (integrableOn_empty.congr_set_ae (ae_eq_empty.mpr meas_z0)) |>.mono_set fun x hx ↦
      (lt_trichotomy (x 2) 0).elim (fun h ↦ Or.inl (Or.inr (mem_lowerHalfBall3D_iff.mpr
        ⟨a1 hx, h⟩))) fun h ↦ h.elim Or.inr fun h ↦ Or.inl (Or.inl (mem_upperHalfBall3D_iff.mpr
          ⟨a1 hx, h⟩))
  obtain ⟨Φ_ext, hΦ_val, hΦ_grad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Omega := Ω) ((cont_even hφ₀).memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 1)
      Ω.isOpen.measurableSet (sdiff_subset.trans ball_subset_closedBall) 2)
    ((innerSL ℝ (E := E3)).comp_memLp' ((memLp_two_iff_integrable_sq_norm
      hG₀_m.aestronglyMeasurable).mpr hG₀_int))
    (TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure.mpr fun _ hVc hVΩ ↦
      weakFDeriv_even φ hφ₀ hφ_val hVc hVΩ)
  have hres : ∀ {S : Set E3} {F : E3 → E3}, S ⊆ DA → IsOpen S → (∀ x ∈ S, G₀ x = F x) →
      W1p.gradient Φ_ext =ᵐ[volume.restrict S] F := fun hSD hSo hGF ↦
    ((ae_restrict_of_ae_restrict_of_subset hSD hΦ_grad).and (ae_restrict_mem hSo.measurableSet)
      ).mono fun x ⟨hx, hxS⟩ ↦ ext_inner_right ℝ fun _ ↦ by
        dsimp at hx; rw [hx, toDual_symm_apply, innerSL_apply_apply, hGF x hxS]
  exact ⟨Φ_ext, hΦ_val, hres (U_sdiff as0) openU hG_U, hres (L_sdiff as0) openL hG_L⟩

/-- `halfBallAnnulusRobin y` is a weak Robin function on
`(upperHalfBall3D, halfBallAnnulusBoundary3D)`. -/
theorem isRobinFunction_upperHalfBall3D_annulus {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ upperHalfBall3D) :
    IsRobinFunction upperHalfBall3D halfBallAnnulusBoundary3D y (halfBallAnnulusRobin y)
      (robinRegularConst annulusSlitDomain3D (frontier annulusSlitDomain3D) y +
        robinFunction annulusSlitDomain3D (frontier annulusSlitDomain3D) (reflectZ3D y) y) := by
  have hUm := openU.measurableSet; have hU_D : U3 ⊆ DA := U_sdiff as0
  have hyD : y ∈ DA := hU_D hy; have hy2 : 0 < y 2 := u2 hy
  have hD_cl : closure DA = closedBall 0 1 := annulusSlitDomain3D_def ▸ cl_sdiff as0
  have href_y : ρZ y ∈ DA :=
    mem_annulusSlitDomain3D_iff.mpr ⟨by simpa using u1 hy, Or.inl (by simp [hy2.ne'])⟩
  have hU_nref : ∀ z ∈ closure U3, z ≠ ρZ y :=
    fun _ hz ↦ ne_of_2 (by linarith [(clU.mp hz).2, ref_2 y])
  have hΓU_sub : ΓA ⊆ ∂DA := fun _ hz ↦ by
    obtain ⟨hz1, _, hbd⟩ := frU.mp hz.1
    exact frontier_annulusSlitDomain3D ▸ hbd.elim (Or.inl ∘ mem_sphere_zero_iff_norm.mpr)
      fun h0 ↦ Or.inr (mem_annulusSlit3D_iff.mpr ⟨h0, hz.2, hz1⟩)
  let g₁ := gR DA ∂DA y; let g₂ := gR DA ∂DA (ρZ y); have hg₁ := robA hyD; have hg₂ := robA href_y
  have hU_disj : U3 ⊆ DA \ ball (ρZ y) (y 2 / 2) := fun z hzU ↦ ⟨hU_D hzU, fun hb ↦ by
    have := (abs2_le (z - ρZ y)).trans_lt (mem_ball.mp hb)
    rw [PiLp.sub_apply, ref_2] at this; linarith [u2 hzU, (abs_lt.mp this).2]⟩
  have hcl_sub : closure U3 ⊆ closure DA :=
    fun _ hz ↦ hD_cl ▸ mem_closedBall_zero_iff.mpr (clU.mp hz).1
  have hgrad_sum : ∀ r > 0, ∀ z ∈ U3 \ ball y r, ∇ (halfBallAnnulusRobin y) z = ∇ g₁ z + ∇ g₂ z :=
    fun _ hr z ⟨hzU, hnb⟩ ↦ (congrArg (fun f ↦ ∇ f z) (funext (halfBallAnnulusRobin_def y))).trans
      (TauCeti.gradient_add ((hg₁.harmonicOnNhd z ⟨hU_D hzU, fun h ↦ hnb (h ▸ mem_ball_self hr)⟩
        ).1.differentiableAt (by norm_num)) ((hg₂.harmonicOnNhd z ⟨hU_D hzU, hU_nref z
        (subset_closure hzU)⟩).1.differentiableAt (by norm_num)))
  have hint : ∀ r > 0, IntegrableOn (fun z ↦ ‖∇ (halfBallAnnulusRobin y) z‖ ^ 2)
      (U3 \ ball y r) volume := fun r hr ↦
    ((((hg₁.integrableOn_norm_gradient_sq_sdiff_ball hr).mono_set (fun _ (hx : _ ∈ U3 \ ball y r) ↦
      ⟨hU_D hx.1, hx.2⟩)).add ((hg₂.integrableOn_norm_gradient_sq_sdiff_ball
        (half_pos hy2)).mono_set (sdiff_subset.trans hU_disj))).const_mul 2).mono'
      ((TauCeti.measurable_gradient _).norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem (hUm.diff isOpen_ball.measurableSet)).mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hgrad_sum r hr z hz]; dsimp only [Pi.add_apply]
        nlinarith [norm_add_le (∇ g₁ z) (∇ g₂ z), sq_nonneg (‖∇ g₁ z‖ - ‖∇ g₂ z‖),
          norm_nonneg (∇ g₁ z + ∇ g₂ z)])
  refine isRobinFunction_iff.mpr ⟨isBoundedDomain_upperHalfBall3D, fun _ hx ↦ hx.1,
    isClosed_halfBallAnnulusBoundary3D, hy, fun z ⟨hzU, hzne⟩ ↦ (hg₁.harmonicOnNhd z
      ⟨hU_D hzU, hzne⟩).add (hg₂.harmonicOnNhd z ⟨hU_D hzU, hU_nref z (subset_closure hzU)⟩),
    (hg₁.continuousOn.mono fun _ (hz : _ ∈ closure U3 \ {y}) ↦ ⟨hcl_sub hz.1, hz.2⟩).add
      (hg₂.continuousOn.mono fun _ (hz : _ ∈ closure U3 \ {y}) ↦ ⟨hcl_sub hz.1, hU_nref _ hz.1⟩),
    fun z hz ↦ by rw [halfBallAnnulusRobin_def, hg₁.eq_zero_on z (hΓU_sub hz),
      hg₂.eq_zero_on z (hΓU_sub hz), add_zero], (hg₁.tendsto_sub.add ((hg₂.harmonicOnNhd y
      ⟨hyD, hU_nref y (subset_closure hy)⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ).congr fun _ ↦ by rw [halfBallAnnulusRobin_def]; ring,
    hint, ?_, fun h ↦ False.elim (ΓA_ne.ne_empty h)⟩
  intro _ r hr φ φ₀ hφ₀_cont hφ_val hφ₀_dir hφ₀_pole
  let r' := min r (y 2 / 2); have hr' : 0 < r' := lt_min hr (half_pos hy2)
  obtain ⟨Φ_ext, hΦ_val, hΦ_gradU, hΦ_gradL⟩ := exists_even_DA φ hφ₀_cont hφ_val
  let Φ₀ := fun z ↦ if 0 ≤ z 2 then φ₀ z else φ₀ (ρZ z)
  have hΦ₀_dir : ∀ z ∈ ∂DA, Φ₀ z = 0 := fun z hz ↦ by
    have hsph : ∀ {w : E3}, ‖w‖ = 1 → 0 ≤ w 2 → w ∈ ΓA :=
      fun h1 h2 ↦ ⟨frU.mpr ⟨h1.le, h2, Or.inl h1⟩, by linarith⟩
    rcases frontier_annulusSlitDomain3D ▸ hz with h | h
    · have hzn := mem_sphere_zero_iff_norm.mp h; dsimp only [Φ₀]; split_ifs with hz2
      exacts [hφ₀_dir z (hsph hzn hz2), hφ₀_dir (ρZ z) (hsph (by simp [hzn]) (by simp; linarith))]
    · rw [show Φ₀ z = φ₀ z from ite_eq_left_iff.mpr fun hc ↦ absurd h.1.ge hc]
      exact hφ₀_dir z ⟨frU.mpr ⟨h.2.2, h.1.ge, Or.inr h.1⟩, h.2.1⟩
  have hΦ₀_pole : ∀ z ∈ closedBall y r', Φ₀ z = 0 := fun z hz ↦ by
    have h2 := (abs2_le (z - y)).trans ((mem_closedBall.mp hz).trans (min_le_right _ _))
    rw [PiLp.sub_apply] at h2
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [(abs_le.mp h2).1]) h).trans
      (hφ₀_pole z (closedBall_subset_closedBall (min_le_left _ _) hz))
  have hibp := hg₁.integral_inner_gradient_eq_zero
    (isBoundedDomain_annulusSlitDomain3D.frontier_nonempty (by omega)) hr' Φ_ext
    (hD_cl ▸ cont_even hφ₀_cont) hΦ_val hΦ₀_dir hΦ₀_pole
  have hint_full := int_grad g₁ Φ_ext (hg₁.integrableOn_norm_gradient_sq_sdiff_ball hr')
    (IntegrableOn.mono_set (Lp.memLp (W1p.gradient Φ_ext)).norm.integrable_sq sdiff_subset)
  let hU_sub_D : U3 \ ball y r' ⊆ DA \ ball y r' := fun _ hz ↦ ⟨hU_D hz.1, hz.2⟩
  have hL_sub : L3 ⊆ DA \ ball y r' := fun z hz ↦ ⟨L_sdiff as0 hz, fun hb ↦ by
    have h2 := (abs2_le (z - y)).trans_lt ((mem_ball.mp hb).trans_le (min_le_right _ _))
    rw [PiLp.sub_apply] at h2; linarith [l2 hz, (abs_lt.mp h2).1]⟩
  have hset_ae : (DA \ ball y r' : Set E3) =ᵐ[volume] (U3 \ ball y r') ∪ L3 := ae_eq_set.mpr
    ⟨measure_mono_null (t := {x : E3 | x 2 = 0}) (fun z ⟨hzD, hnot⟩ ↦ by_contra fun hz0 ↦
      (lt_or_gt_of_ne hz0).elim (fun hn ↦ hnot (Or.inr (mem_lowerHalfBall3D_iff.mpr
        ⟨a1 hzD.1, hn⟩))) fun hp ↦ hnot (Or.inl ⟨mem_upperHalfBall3D_iff.mpr ⟨a1 hzD.1, hp⟩,
        hzD.2⟩)) meas_z0, by simp [sdiff_eq_empty.mpr (union_subset hU_sub_D hL_sub)]⟩
  rw [setIntegral_congr_set hset_ae, setIntegral_union (disjoint_left.mpr fun _ (hzU : _ ∈ U3 \ _)
      hzL ↦ (u2 hzU.1).not_gt (l2 hzL)) openL.measurableSet (hint_full.mono_set hU_sub_D)
      (hint_full.mono_set hL_sub), integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      sdiff_subset hΦ_gradU).mono fun _ hz ↦ congrArg (inner ℝ (∇ g₁ _)) hz)] at hibp
  have hL_part : ∫ z in L3, ⟪∇ g₁ z, W1p.gradient Φ_ext z⟫_ℝ =
      ∫ w in U3, ⟪∇ g₂ w, W1p.gradient φ w⟫_ℝ := by
    have hgrad_ref : ∀ w ∈ U3, ∇ g₂ w = ρZ (∇ g₁ (ρZ w)) := fun w hw ↦
      (EventuallyEq.gradient_eq (eventually_of_mem (openU.mem_nhds hw) fun z hz ↦
        by simpa [g₁, g₂, ρE_apply] using (robinFunction_annulusSlitDomain3D_reflectZ3D hyD
          (x := ρZ z) (hD_cl ▸ mem_closedBall_zero_iff.mpr (by simpa using (u1 hz).le))).symm)
        ).symm.trans (TauCeti.gradient_comp_linearIsometryEquiv_right ρE g₁ w)
    have hL_ae : (fun z ↦ ⟪∇ g₁ z, W1p.gradient Φ_ext z⟫_ℝ) =ᵐ[volume.restrict L3]
        fun z ↦ ⟪∇ g₂ (ρE z), W1p.gradient φ (ρE z)⟫_ℝ := by
      filter_upwards [hΦ_gradL, ae_restrict_mem openL.measurableSet] with z hz hzL
      have hzU : ρZ z ∈ U3 := by simpa [mem_upperHalfBall3D_iff, mem_lowerHalfBall3D_iff] using hzL
      rw [hz, ← ρE.inner_map_map]; simp only [ρE_apply, reflectZ3D_reflectZ3D, hgrad_ref _ hzU]
    rw [integral_congr_ae hL_ae, ← ρE_pre_U]
    exact ρE.measurePreserving.setIntegral_preimage_emb ρE.toHomeomorph.measurableEmbedding
      (fun w ↦ ⟪∇ g₂ w, W1p.gradient φ w⟫_ℝ) U3
  have hgrad_0 : ∀ᵐ w ∂volume.restrict (U3 ∩ ball y r), W1p.gradient φ w = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (Omega := ⟨U3, openU⟩)
      (V := ⟨U3 ∩ ball y r, openU.inter isOpen_ball⟩) inter_subset_left <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hφ_val,
        ae_restrict_mem (openU.inter isOpen_ball).measurableSet] with w hw hwB
      rw [hw, hφ₀_pole w (ball_subset_closedBall hwB.2)]
  have hcut : ∀ {F : E3 → E3} {A B : Set E3}, A ⊆ B → B \ A ⊆ U3 ∩ ball y r → MeasurableSet A →
      IntegrableOn (fun w ↦ ⟪F w, W1p.gradient φ w⟫_ℝ) B volume →
      ∫ w in A, ⟪F w, W1p.gradient φ w⟫_ℝ = ∫ w in B, ⟪F w, W1p.gradient φ w⟫_ℝ :=
    fun hAB hBA hAm hB ↦ by
      rw [← sdiff_union_of_subset hAB, setIntegral_union disjoint_sdiff_self_left hAm
        (hB.mono_set sdiff_subset) (hB.mono_set hAB), integral_eq_zero_of_ae
        ((ae_restrict_of_ae_restrict_of_subset hBA hgrad_0).mono fun _ h ↦ by simp [h]), zero_add]
  have hφ_g2 := (Lp.memLp (W1p.gradient φ)).norm.integrable_sq
  have hint₁ := int_grad g₁ φ ((hg₁.integrableOn_norm_gradient_sq_sdiff_ball hr').mono_set hU_sub_D)
    (IntegrableOn.mono_set hφ_g2 sdiff_subset)
  have hint₂ := int_grad g₂ φ ((hg₂.integrableOn_norm_gradient_sq_sdiff_ball (half_pos hy2)
    ).mono_set hU_disj) hφ_g2
  let mUr : MeasurableSet (U3 \ ball y r) := hUm.diff isOpen_ball.measurableSet
  have hsum_ae : (fun w ↦ ⟪∇ (halfBallAnnulusRobin y) w, W1p.gradient φ w⟫_ℝ) =ᵐ[
      volume.restrict (U3 \ ball y r)]
      fun w ↦ ⟪∇ g₁ w, W1p.gradient φ w⟫_ℝ + ⟪∇ g₂ w, W1p.gradient φ w⟫_ℝ :=
    (ae_restrict_mem mUr).mono fun _ hw ↦ by dsimp; rw [hgrad_sum r hr _ hw, inner_add_left]
  have hsub_r : U3 \ ball y r ⊆ U3 \ ball y r' :=
    sdiff_subset_sdiff Subset.rfl (ball_subset_ball (min_le_left _ _))
  rw [integral_congr_ae hsum_ae, integral_add (hint₁.mono_set hsub_r) (hint₂.mono_set sdiff_subset),
    hcut hsub_r (fun _ hz ↦ ⟨hz.1.1, by by_contra hb; exact hz.2 ⟨hz.1.1, hb⟩⟩) mUr hint₁,
    hcut sdiff_subset (fun _ hz ↦ ⟨hz.1, by by_contra hb; exact hz.2 ⟨hz.1, hb⟩⟩) mUr hint₂,
    ← hL_part]; exact hibp

/-- `(upperHalfBall3D, halfBallAnnulusBoundary3D)` is a weak Robin pair. -/
theorem isWeakRobinPair_upperHalfBall3D_annulus :
    IsWeakRobinPair upperHalfBall3D halfBallAnnulusBoundary3D :=
  isWeakRobinPair_iff.mpr ⟨le_rfl, isBoundedDomain_upperHalfBall3D, fun _ hx ↦ hx.1,
    isClosed_halfBallAnnulusBoundary3D,
    fun _ hy ↦ ⟨_, _, isRobinFunction_upperHalfBall3D_annulus hy⟩⟩

end MixedHalfBall

/-! ### 3. Explicit full-Dirichlet Robin function on half-balls -/
section HalfBallDirichlet

private lemma GB_unit3 (y x : E3) :
    GB y x = λ₃ * (‖x - y‖⁻¹ - (Real.sqrt (reflectionPoly3D x y))⁻¹) := by
  have hc : (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2) * volume.real B3)⁻¹ = λ₃ := by
    rw [fundamentalConst_def, unitSphereArea_eq_mul_volume_unitBall]; congr 1; ring
  have hs : (Real.sqrt (reflectionPoly3D x y))⁻¹ =
      (‖y‖ ^ 2 * ‖x‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + 1) ^ ((2 - ((3 : ℕ) : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (reflectionPoly3D_nonneg x y), reflectionPoly3D_comm,
      reflectionPoly3D_def]; congr 1; norm_num
  rw [ballDirichletGreen_def, TauCeti.ballGreenKernel_def, newtonianKernel_eq_fundamentalConst_mul,
    TauCeti.ballGreenCorrector_def]; simp only [inv_one, one_smul, sub_zero]
  rw [hc, ← hs, Nat.cast_ofNat]
  simp [Real.rpow_neg_one, show (2 : ℝ) - 3 = -1 by norm_num, mul_sub]
private lemma GB_refZ (y x : E3) : GB (ρZ y) x = GB y (ρZ x) := by
  simp only [GB_unit3, reflectionPoly3D_def, norm_reflectZ3D, inner_reflectZ3D_left, norm_sub_ρZ]
private lemma refZ_e2 (t : ℝ) : ρZ (e₂ t) = e₂ (-t) := by ext i; fin_cases i <;> simp
private lemma GB_e2 {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    GB (e₂ a) (e₂ b) = λ₃ * (|b - a|⁻¹ - (1 - a * b)⁻¹) := by
  rw [GB_unit3, show ‖e₂ b - e₂ a‖ = |b - a| by
      rw [show e₂ b - e₂ a = e₂ (b - a) by ext i; fin_cases i <;> simp, norm_e2],
    show reflectionPoly3D (e₂ b) (e₂ a) = (1 - a * b) ^ 2 by
      simp [reflectionPoly3D_def, EuclideanSpace.inner_single_left, sq_abs]; ring,
    Real.sqrt_sq (by nlinarith [abs_lt.mp ha, abs_lt.mp hb])]

/-- Explicit full-Dirichlet Green kernel on `lowerHalfBall3D` by reflection across `{x₂ = 0}`. -/
def lowerHalfBallDirichletGreen (y x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ballDirichletGreen 3 0 1 y x - ballDirichletGreen 3 0 1 (reflectZ3D y) x
theorem lowerHalfBallDirichletGreen_def (y x : EuclideanSpace ℝ (Fin 3)) :
    lowerHalfBallDirichletGreen y x =
      ballDirichletGreen 3 0 1 y x - ballDirichletGreen 3 0 1 (reflectZ3D y) x := by rfl

private lemma robHB {s : ℝ} (hs : s = 1 ∨ s = -1) {D : Set E3} (hDo : IsBoundedDomain D)
    (hD : D = {x ∈ B3 | 0 < s * x 2}) {y : E3} (hy : y ∈ D) :
    IsRobinFunction D (frontier D) y (lowerHalfBallDirichletGreen y)
      (-λ₃ * (1 - ‖y‖ ^ 2) ^ (2 - (3 : ℝ)) - GB (ρZ y) y) := by
  have hy_b : y ∈ B3 := (hD ▸ hy).1
  have hB := isRobinFunction_ballDirichletGreen (n := 3) le_rfl 0 one_pos hy_b
  have hBr := isRobinFunction_ballDirichletGreen (n := 3) le_rfl 0 one_pos
    (by simpa [mem_ball] using hy_b : ρZ y ∈ B3)
  have hnm : ∀ z ∈ closure D, z ≠ ρZ y := fun z hz h ↦ by
    have := (clHB hs hD).mp hz; have hzx := congrArg (fun v : E3 ↦ v 2) h; rw [ref_2] at hzx
    nlinarith [(hD ▸ hy).2, show s * z 2 = -(s * y 2) by rw [hzx]; ring]
  have hcl : ∀ z ∈ closure D, z ∈ closure B3 := fun z hz ↦ closure_ball (0 : E3) one_ne_zero ▸
    mem_closedBall_zero_iff.mpr ((clHB hs hD).mp hz).1
  refine isRobinFunction_frontier_of_harmonicOnNhd (by omega) hDo hy
    (fun z ⟨hzD, hzne⟩ ↦ (hB.harmonicOnNhd z ⟨(hD ▸ hzD).1, hzne⟩).sub
      (hBr.harmonicOnNhd z ⟨(hD ▸ hzD).1, hnm z (subset_closure hzD)⟩))
    ((hB.continuousOn.mono fun _ (hz : _ ∈ closure D \ {y}) ↦ ⟨hcl _ hz.1, hz.2⟩).sub
      (hBr.continuousOn.mono fun _ (hz : _ ∈ closure D \ {y}) ↦ ⟨hcl _ hz.1, hnm _ hz.1⟩))
    (fun z hz ↦ by
      rw [lowerHalfBallDirichletGreen_def]
      rcases ((frHB hs hDo.isOpen hD).mp hz).2.2 with heq | hz0
      · have hzs : z ∈ Metric.sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.mpr heq
        rw [ballDirichletGreen_eq_zero_of_mem_sphere 3 0 one_pos y hzs,
          ballDirichletGreen_eq_zero_of_mem_sphere 3 0 one_pos (ρZ y) hzs, sub_self]
      · rw [GB_refZ, ρZ_eq_self hz0, sub_self])
    (by simpa only [Nat.cast_ofNat, one_pow, sub_zero, div_one] using
      ((hB.tendsto_sub.sub ((hBr.harmonicOnNhd y ⟨hy_b, hnm y (subset_closure hy)⟩
        ).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr fun _ ↦ by
        rw [lowerHalfBallDirichletGreen_def, sub_right_comm]; simp only [Nat.cast_ofNat]))

/-- `lowerHalfBallDirichletGreen y` is the full-Dirichlet Robin function on `lowerHalfBall3D`. -/
theorem isRobinFunction_lowerHalfBall3D_frontier {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ lowerHalfBall3D) :
    IsRobinFunction lowerHalfBall3D (frontier lowerHalfBall3D) y (lowerHalfBallDirichletGreen y)
      (-fundamentalConst 3 * (1 - ‖y‖ ^ 2) ^ (2 - (3 : ℝ)) -
        ballDirichletGreen 3 0 1 (reflectZ3D y) y) :=
  robHB (Or.inr rfl) isBoundedDomain_lowerHalfBall3D hbL.symm hy

private lemma pairHB {s : ℝ} (hs : s = 1 ∨ s = -1) {D : Set E3} (hDo : IsBoundedDomain D)
    (hD : D = {x ∈ B3 | 0 < s * x 2}) : IsWeakRobinPair D (frontier D) :=
  isWeakRobinPair_iff.mpr ⟨le_rfl, hDo, subset_rfl, isClosed_frontier,
    fun _ hy ↦ ⟨_, _, robHB hs hDo hD hy⟩⟩
/-- `(lowerHalfBall3D, frontier lowerHalfBall3D)` is a weak Robin pair. -/
theorem isWeakRobinPair_lowerHalfBall3D_frontier :
    IsWeakRobinPair lowerHalfBall3D (frontier lowerHalfBall3D) :=
  pairHB (Or.inr rfl) isBoundedDomain_lowerHalfBall3D hbL.symm
private lemma pairU : IsWeakRobinPair U3 (frontier U3) :=
  pairHB (Or.inl rfl) isBoundedDomain_upperHalfBall3D hbU.symm

private lemma cR_HB_axis {s : ℝ} (hs : s = 1 ∨ s = -1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let D := {x ∈ B3 | 0 < s * x 2}
    cR D (frontier D) (e₂ (s * t)) = -((1 - t ^ 2)⁻¹ + (2 * t)⁻¹ - (1 + t ^ 2)⁻¹) * λ₃ := by
  intro D; have ⟨hs1, hsq⟩ : |s| = 1 ∧ s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hy_n : ‖e₂ (s * t)‖ = t := by rw [norm_e2, abs_mul, hs1, one_mul, abs_of_pos ht0]
  have hy_D : e₂ (s * t) ∈ D :=
    ⟨mem_ball_zero_iff.mpr (by rw [hy_n]; exact ht1), by simp [← mul_assoc, hsq, ht0]⟩
  have hDb : IsBoundedDomain D := by dsimp only [D]; rcases hs with rfl | rfl <;>
    [exact hbU ▸ isBoundedDomain_upperHalfBall3D; exact hbL ▸ isBoundedDomain_lowerHalfBall3D]
  rw [← robinFunction_self, (((pairHB hs hDb rfl).isRobinFunction_robinFunction hy_D).eq_of_nonempty
    le_rfl (hDb.frontier_nonempty (by omega)) (robHB hs hDb rfl hy_D)).2]
  have hlt : |s * t| < 1 := by simpa [abs_mul, hs1, abs_of_pos ht0] using ht1
  rw [refZ_e2, GB_e2 (by simpa [abs_neg] using hlt) hlt, hy_n,
    show |s * t - -(s * t)| = 2 * t by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_mul,
      abs_of_pos two_pos, hs1, one_mul, abs_of_pos ht0],
    show -(s * t) * (s * t) = -(s * s) * t ^ 2 by ring, hsq, neg_one_mul, sub_neg_eq_add,
    show (2 : ℝ) - (3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring

/-- Lower bound `c(lowerHalfBall3D, (0, 0, -1/2)) > -2 * λ₃` (exact value `-(23/15) * λ₃`). -/
theorem lowerHalfBall3D_regularConst_neg_half :
    -(2 : ℝ) * fundamentalConst 3 < robinRegularConst lowerHalfBall3D (frontier lowerHalfBall3D)
      (EuclideanSpace.single 2 (-1 / 2 : ℝ)) := by
  have heq := cR_HB_axis (Or.inr rfl) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hbL, show (-1 : ℝ) * (1 / 2 : ℝ) = -1 / 2 by norm_num] at heq
  rw [heq]; have := lam3_pos; nlinarith

end HalfBallDirichlet

/-! ### 4. Quantitative bounds at y₀ = (0, 0, 1/4), z₂ = (0, 0, -1/2), Δ = ![1, 1/20] -/
section Counterexample

local notation "q₀" => e₂ (1 / 4)
local notation "p₀" => e₂ (-1 / 2)

private lemma ball_q0 :
    cR B3 ∂B3 q₀ = -(16 / 15 : ℝ) * λ₃ ∧ gR B3 ∂B3 (ρZ q₀) q₀ = (18 / 17 : ℝ) * λ₃ := by
  have hy₀ : q₀ ∈ B3 := mem_ball_zero_iff.mpr (by rw [norm_e2]; norm_num)
  have h := (pairB3.isRobinFunction_robinFunction hy₀).eq_of_nonempty le_rfl
    ((isBoundedDomain_ball 0 one_pos).frontier_nonempty (by omega))
    (isRobinFunction_ballDirichletGreen le_rfl 0 one_pos hy₀)
  refine ⟨by rw [← robinFunction_self, h.2, sub_zero, norm_e2]; norm_num; ring,
    by rw [robinFunction_ball_eq le_rfl 0 one_pos (by simpa [mem_ball] using hy₀)
      ⟨ball_subset_closedBall hy₀, ne_of_2 (by simp; norm_num)⟩, refZ_e2,
      GB_e2 (by norm_num) (by norm_num)]; norm_num; ring⟩
private lemma q0_props : q₀ ∈ U3 ∧ q₀ ∈ DA ∧ ρZ q₀ ∈ DA ∧ q₀ ≠ ρZ q₀ := by
  have : ‖q₀‖ = 1 / 4 := by rw [norm_e2]; norm_num
  exact ⟨mem_upperHalfBall3D_iff.mpr ⟨by linarith, by simp⟩,
    mem_annulusSlitDomain3D_iff.mpr ⟨by linarith, Or.inl (by simp)⟩,
    mem_annulusSlitDomain3D_iff.mpr ⟨by rw [norm_reflectZ3D]; linarith, Or.inl (by simp)⟩,
    ne_of_2 (by simp; norm_num)⟩
private lemma q0_mix : cR U3 ΓA q₀ = cR DA ∂DA q₀ + gR DA ∂DA (ρZ q₀) q₀ := by
  rw [← robinFunction_self, ((isWeakRobinPair_upperHalfBall3D_annulus.isRobinFunction_robinFunction
    q0_props.1).eq_of_nonempty le_rfl ΓA_ne (isRobinFunction_upperHalfBall3D_annulus q0_props.1)).2]

/-- Explicit boundary upper bound for the unit-ball Green kernel with pole `(0, 0, 1/4)` on the
equatorial annulus `annulusSlit3D`: `G_B(y₀, x) ≤ (12/100) * λ₃`. -/
theorem ballDirichletGreen_y₀_flat_annulus_le {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ annulusSlit3D) : ballDirichletGreen 3 0 1 (EuclideanSpace.single 2 (1 / 4 : ℝ)) x ≤
      (12 / 100 : ℝ) * fundamentalConst 3 := by
  obtain ⟨hx0, hx9, hx1⟩ := mem_annulusSlit3D_iff.mp hx
  have hq : ‖q₀‖ = 1 / 4 := by rw [norm_e2]; norm_num
  have hin : ⟪x, q₀⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_right]; simp [hx0]
  have hinv : ‖x - q₀‖⁻¹ ≤ 100 / 93 := (show (100 / 93 : ℝ) = (93 / 100)⁻¹ by norm_num) ▸
    inv_anti₀ (by norm_num) (by have := norm_sub_sq_real x q₀; nlinarith [norm_nonneg (x - q₀)])
  have hs : 100 / 104 ≤ (Real.sqrt (reflectionPoly3D x q₀))⁻¹ :=
    (show (100 / 104 : ℝ) = (104 / 100)⁻¹ by norm_num) ▸ inv_anti₀ (Real.sqrt_pos.mpr
      (reflectionPoly3D_pos (by rw [hq]; nlinarith [norm_nonneg x]))) ((Real.sqrt_le_sqrt
        (by rw [reflectionPoly3D_def, hin, hq]; nlinarith [norm_nonneg x])).trans_eq
        (Real.sqrt_sq (by norm_num)))
  rw [GB_unit3]; have := lam3_pos; nlinarith

private lemma gB_q0_ann_le {z x : E3} (hz : z = q₀ ∨ z = ρZ q₀) (hx : x ∈ annulusSlit3D)
    (hzx : x ≠ z) : gR B3 ∂B3 z x ≤ (12 / 100 : ℝ) * λ₃ := by
  rw [robinFunction_ball_eq le_rfl 0 one_pos (by rcases hz with rfl | rfl <;>
    simp [mem_ball] <;> norm_num) ⟨mem_closedBall_zero_iff.mpr hx.2.2, hzx⟩]
  rcases hz with rfl | rfl <;> try rw [GB_refZ, ρZ_eq_self hx.1]
  all_goals exact ballDirichletGreen_y₀_flat_annulus_le hx

/-- Strict negativity of the mixed regular constant on
`(upperHalfBall3D, halfBallAnnulusBoundary3D)` at `y₀ = (0, 0, 1/4)`. -/
theorem robinRegularConst_upperHalfBall3D_annulus_quarter_neg :
    robinRegularConst upperHalfBall3D halfBallAnnulusBoundary3D
      (EuclideanSpace.single 2 (1 / 4 : ℝ)) < 0 := by
  obtain ⟨-, hy₀, href, hne⟩ := q0_props
  have := (robinFunction_mono_of_subset_frontier pairA pairB3 sdiff_subset hy₀).2
  have := (robinFunction_mono_of_subset_frontier pairA pairB3 sdiff_subset href).1 q₀
    ⟨subset_closure hy₀, hne⟩
  have ⟨_, _⟩ := ball_q0; rw [q0_mix]; have := lam3_pos; linarith

/-- Existence of a positive Robin radius for `(upperHalfBall3D, halfBallAnnulusBoundary3D)` at
`y₀ = (0, 0, 1/4)`. -/
theorem exists_hasRobinRadius_upperHalfBall3D_annulus_quarter :
    ∃ r > 0, HasRobinRadius upperHalfBall3D halfBallAnnulusBoundary3D
      (EuclideanSpace.single 2 (1 / 4 : ℝ)) r := by
  have hrob := isWeakRobinPair_upperHalfBall3D_annulus.isRobinFunction_robinFunction q0_props.1
  rw [robinFunction_self] at hrob
  have hc0 : 0 < -(4 * Real.pi * cR U3 ΓA q₀) := neg_pos.mpr
    (mul_neg_of_pos_of_neg (by positivity) robinRegularConst_upperHalfBall3D_annulus_quarter_neg)
  refine ⟨_, inv_pos.mpr hc0, hasRobinRadius_iff.mpr ⟨inv_pos.mpr hc0, gR U3 ΓA q₀, ?_⟩⟩
  convert hrob using 1; rw [fundamentalConst_three, Nat.cast_ofNat,
    show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one, inv_inv]; field_simp

/-- Lower bound `c_mix(y₀) > -(32/100) * λ₃` at `y₀ = (0, 0, 1/4)`. -/
theorem robinRegularConst_upperHalfBall3D_annulus_quarter_gt :
    -(32 / 100 : ℝ) * fundamentalConst 3 < robinRegularConst upperHalfBall3D
      halfBallAnnulusBoundary3D (EuclideanSpace.single 2 (1 / 4 : ℝ)) := by
  obtain ⟨-, hy₀, href, hne⟩ := q0_props
  have hbdry : ∀ z, z = q₀ ∨ z = ρZ q₀ → z ∈ DA →
      ∀ x ∈ ∂DA, gR B3 ∂B3 z x - (12 / 100 : ℝ) * λ₃ ≤ gR DA ∂DA z x := fun z hz hzA x hfr ↦ by
    rw [(robA hzA).eq_zero_on x hfr]; rcases frontier_annulusSlitDomain3D ▸ hfr with hs | ha
    · rw [robinFunction_ball_eq le_rfl 0 one_pos (sdiff_subset hzA) ⟨sphere_subset_closedBall hs,
        fun h ↦ by linarith [mem_sphere_zero_iff_norm.mp hs, a1 (h ▸ hzA)]⟩,
        ballDirichletGreen_eq_zero_of_mem_sphere 3 0 one_pos z hs, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) lam3_pos.le)
    · exact sub_nonpos.mpr (gB_q0_ann_le hz ha fun h ↦
        (mem_annulusSlitDomain3D_iff.mp hzA).2.elim (· (h ▸ ha.1)) fun h9 ↦ ha.2.1.not_gt (h ▸ h9))
  have := (robinFunction_sub_le_of_frontier_le pairA pairB3 sdiff_subset hy₀ _
    (hbdry q₀ (Or.inl rfl) hy₀)).2
  have := (robinFunction_sub_le_of_frontier_le pairA pairB3 sdiff_subset href _
    (hbdry (ρZ q₀) (Or.inr rfl) href)).1 q₀ ⟨subset_closure hy₀, hne⟩
  have ⟨_, _⟩ := ball_q0; rw [q0_mix]; have := lam3_pos; nlinarith

/-- Quantitative upper bound for `slitDiskDomain3D` at `![y₀, z₂]`, `![1, 1/20]`. -/
theorem reducedModulus_slitDiskDomain3D_quarter_half_lt :
    reducedModulus slitDiskDomain3D (frontier slitDiskDomain3D)
      ![EuclideanSpace.single 2 (1 / 4 : ℝ), EuclideanSpace.single 2 (-1 / 2 : ℝ)]
      ![1, 1 / 20] < -(18 / 10 : ℝ) * fundamentalConst 3 := by
  have hy₀ : q₀ ∈ DS := by simp; norm_num
  have hz₂ : p₀ ∈ DS := by simp; norm_num
  have hbdry : ∀ x ∈ frontier U3, gR DS ∂DS q₀ x - (12 / 100 : ℝ) * λ₃ ≤
      gR U3 (frontier U3) q₀ x := fun x hxfr ↦ by
    rw [(pairU.isRobinFunction_robinFunction q0_props.1).eq_zero_on x hxfr]
    obtain ⟨hx1, _, hbd⟩ := frU.mp hxfr
    by_cases hx9 : x 2 = 0 ∧ 9 / 10 < ‖x‖
    · have hne : x ≠ q₀ := ne_of_2 (by simp [hx9.1])
      exact sub_nonpos.mpr (((robinFunction_mono_of_subset_frontier pairS pairB3 sdiff_subset
        hy₀).1 x ⟨by rw [slitDiskDomain3D_def, cl_sdiff ds0]; exact mem_closedBall_zero_iff.mpr hx1,
        hne⟩).trans (gB_q0_ann_le (Or.inl rfl) ⟨hx9.1, hx9.2.le, hx1⟩ hne))
    · rw [(robS hy₀).eq_zero_on x (frontier_slitDiskDomain3D ▸ hbd.elim
        (Or.inl ∘ mem_sphere_zero_iff_norm.mpr)
        fun h0 ↦ Or.inr ⟨h0, not_lt.mp fun h ↦ hx9 ⟨h0, h⟩⟩), zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) lam3_pos.le)
  have hsub := (robinFunction_sub_le_of_frontier_le pairU pairS (U_sdiff ds0) q0_props.1 _ hbdry).2
  have heq := cR_HB_axis (Or.inl rfl) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have : cR DS ∂DS p₀ < 0 := by simpa [← robinFunction_self] using (robS hz₂).neg_of_frontier le_rfl
  have hyz : q₀ ≠ p₀ := ne_of_2 (by simp; norm_num)
  have hbc : GB q₀ p₀ = (4 / 9 : ℝ) * λ₃ := by
    rw [GB_e2 (by norm_num) (by norm_num)]; norm_num; ring
  have hcr : ∀ {a b}, a ∈ DS → b ∈ DS → a ≠ b → gR DS ∂DS a b ≤ GB a b :=
    fun {a b} ha hb hab ↦ by
      have hm := (robinFunction_mono_of_subset_frontier pairS pairB3 sdiff_subset ha).1 b
        ⟨subset_closure hb, hab.symm⟩
      rwa [robinFunction_ball_eq le_rfl 0 one_pos (sdiff_subset ha)
        ⟨ball_subset_closedBall (sdiff_subset hb), hab.symm⟩] at hm
  have := hbc ▸ ballDirichletGreen_comm 3 0 1 q₀ p₀ ▸ hcr hz₂ hy₀ hyz.symm
  have := hbc ▸ hcr hy₀ hz₂ hyz
  rw [hbU, one_mul, show (1 - (1 / 4 : ℝ) ^ 2)⁻¹ + (2 * (1 / 4))⁻¹ - (1 + (1 / 4) ^ 2)⁻¹ =
    542 / 255 by norm_num] at heq
  rw [heq] at hsub; rw [reducedModulus_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    robinFunction_self]; have := lam3_pos; nlinarith

/-- Counterexample inequality refuting split-boundary reduced-modulus superadditivity:
for `D₁ = upperHalfBall3D` with `Γ₁ = halfBallAnnulusBoundary3D`, `D₂ = lowerHalfBall3D` with
`Γ₂ = frontier lowerHalfBall3D`, inside `D = slitDiskDomain3D` with
`Γ = frontier slitDiskDomain3D`, the reduced modulus of `D` is strictly less than the sum of
subdomain reduced moduli at `y₀ = (0, 0, 1/4)`, `z₂ = (0, 0, -1/2)`, `δ = ![1, 1/20]`. -/
theorem theorem23_counterexample_ineq :
    reducedModulus slitDiskDomain3D (frontier slitDiskDomain3D)
      ![EuclideanSpace.single 2 (1 / 4 : ℝ), EuclideanSpace.single 2 (-1 / 2 : ℝ)] ![1, 1 / 20] <
      reducedModulus upperHalfBall3D halfBallAnnulusBoundary3D
        ![EuclideanSpace.single 2 (1 / 4 : ℝ)] ![1] +
      reducedModulus lowerHalfBall3D (frontier lowerHalfBall3D)
        ![EuclideanSpace.single 2 (-1 / 2 : ℝ)] ![1 / 20] := by
  have := lam3_pos; rw [reducedModulus_fin_one, reducedModulus_fin_one]
  simp only [Matrix.cons_val_zero]
  nlinarith [reducedModulus_slitDiskDomain3D_quarter_half_lt,
    robinRegularConst_upperHalfBall3D_annulus_quarter_gt, lowerHalfBall3D_regularConst_neg_half]

/-- Complete 3D disk-slit counterexample to the literal boundary conditions of Theorem 2.3: for
`D = slitDiskDomain3D`, `Γ = frontier D`,
subdomains `D₁ = upperHalfBall3D` (`Γ₁ = halfBallAnnulusBoundary3D`) and `D₂ = lowerHalfBall3D`
(`Γ₂ = frontier D₂`), and poles `y₀ = (0, 0, 1/4)`, `z₂ = (0, 0, -1/2)` with weights `![1, 1/20]`,
all literal hypotheses of Theorem 2.3 (including `D ∩ frontier Dᵢ ⊆ Γᵢ` and
`Γ ⊆ (Γ₁ ∪ Γ₂) ∪ (closure D₁ ∪ closure D₂)ᶜ`) hold, yet `M(D, Γ, Z, Δ) < M₁ + M₂`. -/
theorem theorem23_counterexample :
    let D := slitDiskDomain3D
    let Γ := frontier slitDiskDomain3D
    let D₁ := upperHalfBall3D
    let Γ₁ := halfBallAnnulusBoundary3D
    let D₂ := lowerHalfBall3D
    let Γ₂ := frontier lowerHalfBall3D
    let y₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 / 4 : ℝ)
    let z₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (-1 / 2 : ℝ)
    IsWeakRobinPair D Γ ∧
    IsWeakRobinPair D₁ Γ₁ ∧
    IsWeakRobinPair D₂ Γ₂ ∧
    D₁ ⊆ D ∧
    D₂ ⊆ D ∧
    Disjoint D₁ D₂ ∧
    (D ∩ frontier D₁ ⊆ Γ₁) ∧
    (D ∩ frontier D₂ ⊆ Γ₂) ∧
    (Γ ⊆ (Γ₁ ∪ Γ₂) ∪ (closure D₁ ∪ closure D₂)ᶜ) ∧
    IsValidPoleConfig D Γ ![y₀, z₂] ![1, 1 / 20] ∧
    IsValidPoleConfig D₁ Γ₁ ![y₀] ![1] ∧
    IsValidPoleConfig D₂ Γ₂ ![z₂] ![1 / 20] ∧
    reducedModulus D Γ ![y₀, z₂] ![1, 1 / 20] <
      reducedModulus D₁ Γ₁ ![y₀] ![1] + reducedModulus D₂ Γ₂ ![z₂] ![1 / 20] := by
  intro D Γ D₁ Γ₁ D₂ Γ₂ y₀ z₂
  have hy₀_mem : y₀ ∈ D₁ := by simp [D₁, y₀]; norm_num
  have hz₂_mem : z₂ ∈ D₂ := by simp [D₂, z₂]; norm_num
  have hsub₁ : D₁ ⊆ D := fun x hx ↦
    mem_slitDiskDomain3D_iff.mpr ⟨(mem_upperHalfBall3D_iff.mp hx).1,
      Or.inl (mem_upperHalfBall3D_iff.mp hx).2.ne'⟩
  have hsub₂ : D₂ ⊆ D := fun x hx ↦
    mem_slitDiskDomain3D_iff.mpr ⟨(mem_lowerHalfBall3D_iff.mp hx).1,
      Or.inl (mem_lowerHalfBall3D_iff.mp hx).2.ne⟩
  have hdisj : Disjoint D₁ D₂ := disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    linarith [(mem_upperHalfBall3D_iff.mp hx₁).2, (mem_lowerHalfBall3D_iff.mp hx₂).2]
  have hcond1_1 : D ∩ frontier D₁ ⊆ Γ₁ := fun x ⟨hxD, hxfr⟩ ↦ by
    refine mem_halfBallAnnulusBoundary3D_iff.mpr ⟨hxfr, ?_⟩
    rcases (mem_slitDiskDomain3D_iff.mp hxD).2 with hx2 | hx9
    · exact absurd ((frU.mp hxfr).2.2.resolve_left fun h1 ↦
        (mem_slitDiskDomain3D_iff.mp hxD).1.ne h1) hx2
    · exact hx9.le
  have hΓ_sub : Γ ⊆ (Γ₁ ∪ Γ₂) ∪ (closure D₁ ∪ closure D₂)ᶜ := fun x hxΓ ↦ by
    left
    have hxΓ' : x ∈ Metric.sphere (0 : E3) 1 ∪ diskSlit3D := by
      simpa [Γ, D, frontier_slitDiskDomain3D] using hxΓ
    rcases hxΓ' with hsp | hdk
    · have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hsp
      by_cases hx2 : 0 ≤ x 2
      · left; exact mem_halfBallAnnulusBoundary3D_iff.mpr
          ⟨frU.mpr ⟨hx1.le, hx2, Or.inl hx1⟩, by linarith⟩
      · right; exact (frHB (Or.inr rfl) isBoundedDomain_lowerHalfBall3D.isOpen hbL.symm).mpr
          ⟨hx1.le, by linarith, Or.inl hx1⟩
    · right
      obtain ⟨hx2, hx9⟩ := mem_diskSlit3D_iff.mp hdk
      exact (frHB (Or.inr rfl) isBoundedDomain_lowerHalfBall3D.isOpen hbL.symm).mpr
        ⟨by linarith, by linarith, Or.inr hx2⟩
  have hne : y₀ ≠ z₂ := fun h ↦ by
    have := congrArg (fun v : E3 ↦ v 2) h; simp [y₀, z₂] at this; norm_num at this
  have hval : IsValidPoleConfig D Γ ![y₀, z₂] ![1, 1 / 20] := by
    refine isValidPoleConfig_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun hempty ↦
      False.elim ((isBoundedDomain_slitDiskDomain3D.frontier_nonempty (by omega)).ne_empty
        hempty)⟩
    · fin_cases k <;> [exact hsub₁ hy₀_mem; exact hsub₂ hz₂_mem]
    · fin_cases i <;> fin_cases j <;> simp_all
  have hval₁ : IsValidPoleConfig D₁ Γ₁ ![y₀] ![1] :=
    isValidPoleConfig_iff.mpr ⟨fun k ↦ by fin_cases k; exact hy₀_mem,
      fun a b _ ↦ Subsingleton.elim a b,
      fun hempty ↦ False.elim (ΓA_ne.ne_empty hempty)⟩
  have hval₂ : IsValidPoleConfig D₂ Γ₂ ![z₂] ![1 / 20] :=
    isValidPoleConfig_iff.mpr ⟨fun k ↦ by fin_cases k; exact hz₂_mem,
      fun a b _ ↦ Subsingleton.elim a b,
      fun hempty ↦ False.elim ((isBoundedDomain_lowerHalfBall3D.frontier_nonempty
        (by omega)).ne_empty hempty)⟩
  exact ⟨isWeakRobinPair_slitDiskDomain3D_frontier, isWeakRobinPair_upperHalfBall3D_annulus,
    isWeakRobinPair_lowerHalfBall3D_frontier, hsub₁, hsub₂, hdisj, hcond1_1,
    Set.inter_subset_right, hΓ_sub, hval, hval₁, hval₂, theorem23_counterexample_ineq⟩

end Counterexample

end Papers.arxiv_1511_01662
end
