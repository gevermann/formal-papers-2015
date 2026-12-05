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
public import Papers.arxiv_1511_01662.BoundaryFlux
public import Papers.arxiv_1511_01662.Asymptotics

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Composition Principles for Generalized Reduced Moduli

This module establishes the piecewise potential function and the two composition principles for
generalized reduced moduli of pairwise disjoint subdomains in $\mathbb{R}^n$ ($n \ge 3$),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.piecewisePotentialFun`,
  `Papers.arxiv_1511_01662.piecewisePotentialFun_def`: piecewise multipole potential built from
  subdomain potentials on $\overline{D_i}$ and $0$ outside $\bigcup_{i=1}^p \overline{D_i}$.
* `Papers.arxiv_1511_01662.inter_frontier_subset_frontier_inter_closure_sdiff`,
  `Papers.arxiv_1511_01662.frontier_inter_closure_sdiff_subset_of_dense`: topological boundary
  matching helpers for subdomains.
* `Papers.arxiv_1511_01662.isAdmissibleFunc_piecewisePotentialFun`: Sobolev admissibility of
  `piecewisePotentialFun` without any boundary regularity assumptions on the subdomains.
* `Papers.arxiv_1511_01662.reducedModulus_subdomains_le`: sharp superadditivity composition
  principle for reduced moduli.
* `Papers.arxiv_1511_01662.sum_reducedModulus_ge_add_dirichletIntegral`: subadditivity
  composition principle for reduced moduli when $\Gamma_i \subseteq \Gamma$.

## Source correspondence

* Section 2: composition principles for reduced moduli (Theorem 2.3 and Theorem 2.4 of
  `arXiv:1511.01662v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Topological boundary helpers and piecewise potential function -/

section Piecewise

/-- For an open set $D$ and any subset $U$, every point of $D \cap \partial U$ lies in
$\partial U \cap \overline{D \setminus U}$. -/
theorem inter_frontier_subset_frontier_inter_closure_sdiff {X : Type*} [TopologicalSpace X]
    {D U : Set X} (hD : IsOpen D) :
    D ∩ frontier U ⊆ frontier U ∩ closure (D \ U) := by
  refine fun x ⟨hxD, hxfr⟩ ↦ ⟨hxfr, _root_.mem_closure_iff.mpr fun V hVo hxV ↦ ?_⟩
  by_contra hnot
  refine hxfr.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((hVo.inter hD).mem_nhds ⟨hxV, hxD⟩) fun y hy ↦
      by_contra fun hyU ↦ hnot ⟨y, hy.1, hy.2, hyU⟩))

/-- If $\Gamma$ is closed, $D \cap \partial U \subseteq \Gamma$, and $D \cap \partial U$ is
dense in $\partial U \cap \overline{D \setminus U}$, then
$\partial U \cap \overline{D \setminus U} \subseteq \Gamma$. -/
theorem frontier_inter_closure_sdiff_subset_of_dense {X : Type*} [TopologicalSpace X]
    {D U Γ : Set X} (hΓ : IsClosed Γ) (hsub : D ∩ frontier U ⊆ Γ)
    (hdense : frontier U ∩ closure (D \ U) ⊆ closure (D ∩ frontier U)) :
    frontier U ∩ closure (D \ U) ⊆ Γ :=
  hdense.trans (closure_minimal hsub hΓ)

/-- Piecewise multipole potential equal to the subdomain potential $u_i$ on $\overline{D_i}$ and
$0$ outside $\bigcup_{i=1}^p \overline{D_i}$. -/
def piecewisePotentialFun {n p : ℕ} {nSub : Fin p → ℕ}
    (Dsub : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n))
    (δSub : ∀ i : Fin p, Fin (nSub i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @dite ℝ (∃ i : Fin p, x ∈ closure (Dsub i)) (Classical.propDecidable _)
    (fun h ↦ potentialFun (Dsub h.choose) (Γsub h.choose) (zSub h.choose) (δSub h.choose) x)
    (fun _ ↦ 0)

theorem piecewisePotentialFun_def {n p : ℕ} {nSub : Fin p → ℕ}
    (Dsub : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n))
    (δSub : ∀ i : Fin p, Fin (nSub i) → ℝ) :
    piecewisePotentialFun Dsub Γsub zSub δSub = fun x ↦
      @dite ℝ (∃ i : Fin p, x ∈ closure (Dsub i)) (Classical.propDecidable _)
        (fun h ↦ potentialFun (Dsub h.choose) (Γsub h.choose) (zSub h.choose) (δSub h.choose) x)
        (fun _ ↦ 0) := by
  rfl

private lemma piecewisePotentialFun_eq_of_mem {n p : ℕ} {nSub : Fin p → ℕ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hopen : ∀ i : Fin p, IsOpen (Dsub i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    {i : Fin p} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Dsub i) :
    piecewisePotentialFun Dsub Γsub zSub δSub x =
      potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i) x := by
  classical
  have h : ∃ j : Fin p, x ∈ closure (Dsub j) := ⟨i, subset_closure hx⟩
  rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_left h]
  have hch : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp ((hdisj (Ne.symm hne)).closure_right (hopen i)) hx h.choose_spec
  exact (by rintro k rfl; rfl : ∀ k, k = i →
    potentialFun (Dsub k) (Γsub k) (zSub k) (δSub k) x =
      potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i) x) _ hch

private lemma piecewisePotentialFun_eq_zero_of_mem_sdiff {n p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    {x : EuclideanSpace ℝ (Fin n)} (hxD : x ∈ D) (hxnot : ∀ i : Fin p, x ∉ Dsub i) :
    piecewisePotentialFun Dsub Γsub zSub δSub x = 0 := by
  classical
  rw [piecewisePotentialFun_def]; dsimp only
  by_cases h : ∃ i : Fin p, x ∈ closure (Dsub i)
  · rw [dite_eq_left h]
    let i := h.choose
    have hxi_cl : x ∈ closure (Dsub i) := h.choose_spec
    have hxi_fr : x ∈ frontier (Dsub i) :=
      ⟨hxi_cl, fun hint ↦ hxnot i (interior_subset hint)⟩
    have hxi_Γ : x ∈ Γsub i := hcond1 i ⟨hxi_fr, subset_closure ⟨hxD, hxnot i⟩⟩
    exact ((hpair_sub i).isAdmissibleFunc_potentialFun (hz_sub i)).eq_zero_on x hxi_Γ
  · rw [dite_eq_right h]

private lemma continuousOn_piecewisePotentialFun {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j) :
    ContinuousOn (piecewisePotentialFun Dsub Γsub zSub δSub) (closure D \ Set.range z) := by
  classical
  intro x ⟨hx_clD, hx_nz⟩
  have hx_nz_sub : ∀ i : Fin p, x ∉ Set.range (zSub i) := fun i ⟨j, hj⟩ ↦
    hx_nz ⟨e ⟨i, j⟩, (hz_eq i j).trans hj⟩
  by_cases h_any : ∃ i : Fin p, x ∈ closure (Dsub i)
  · by_cases h_unique : ∃ i : Fin p, x ∈ closure (Dsub i) ∧ x ∉ closure (D \ Dsub i)
    · obtain ⟨i, hxi_cl, hxi_ncl⟩ := h_unique
      let U : Set (EuclideanSpace ℝ (Fin n)) := (closure (D \ Dsub i))ᶜ
      have hU_open : IsOpen U := isClosed_closure.isOpen_compl
      have hU_mem : U ∩ (closure D \ Set.range z) ∈ nhdsWithin x (closure D \ Set.range z) :=
        inter_mem (nhdsWithin_le_nhds (hU_open.mem_nhds hxi_ncl)) self_mem_nhdsWithin
      have heq_on : Set.EqOn (piecewisePotentialFun Dsub Γsub zSub δSub)
          (potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i))
          (U ∩ (closure D \ Set.range z)) := by
        intro y ⟨hyU, hy_clD, _⟩
        have hy_cli : y ∈ closure (Dsub i) := by
          rw [_root_.mem_closure_iff]; intro V hVo hyV
          obtain ⟨w, ⟨hwV, hwU⟩, hwD⟩ := _root_.mem_closure_iff.mp hy_clD (V ∩ U)
            (hVo.inter hU_open) ⟨hyV, hyU⟩
          exact ⟨w, hwV, by_contra fun hnot ↦ hwU (subset_closure ⟨hwD, hnot⟩)⟩
        have hy_uniq : ∀ j : Fin p, y ∈ closure (Dsub j) → j = i := fun j hyj ↦ by
          by_contra hne
          have hsub_sdiff : Dsub j ⊆ D \ Dsub i := fun w hw ↦
            ⟨hsub_D j hw, (hdisj hne).notMem_of_mem_left hw⟩
          exact hyU (closure_mono hsub_sdiff hyj)
        have hy_ex : ∃ j : Fin p, y ∈ closure (Dsub j) := ⟨i, hy_cli⟩
        rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_left hy_ex]
        have hch : hy_ex.choose = i := hy_uniq _ hy_ex.choose_spec
        exact (by rintro k rfl; rfl : ∀ k, k = i →
          potentialFun (Dsub k) (Γsub k) (zSub k) (δSub k) y =
            potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i) y) _ hch
      have hsub_dom :
          U ∩ (closure D \ Set.range z) ⊆ closure (Dsub i) \ Set.range (zSub i) :=
        fun y ⟨hyU, hy_clD, hy_nz⟩ ↦ by
          refine ⟨?_, fun ⟨j, hj⟩ ↦ hy_nz ⟨e ⟨i, j⟩, (hz_eq i j).trans hj⟩⟩
          rw [_root_.mem_closure_iff]; intro V hVo hyV
          obtain ⟨w, ⟨hwV, hwU⟩, hwD⟩ := _root_.mem_closure_iff.mp hy_clD (V ∩ U)
            (hVo.inter hU_open) ⟨hyV, hyU⟩
          exact ⟨w, hwV, by_contra fun hnot ↦ hwU (subset_closure ⟨hwD, hnot⟩)⟩
      have hu_cwa := (((hpair_sub i).isAdmissibleFunc_potentialFun (hz_sub i)).continuousOn
        x ⟨hxi_cl, hx_nz_sub i⟩).mono hsub_dom
      exact (hu_cwa.mono_of_mem_nhdsWithin hU_mem).congr_of_eventuallyEq
        (eventually_of_mem hU_mem heq_on) (heq_on ⟨hxi_ncl, hx_clD, hx_nz⟩)
    · push Not at h_unique
      have h_all_zero : ∀ j : Fin p, x ∈ closure (Dsub j) →
          potentialFun (Dsub j) (Γsub j) (zSub j) (δSub j) x = 0 := fun j hxj ↦ by
        have hxj_sdiff : x ∈ closure (D \ Dsub j) := h_unique j hxj
        have hxj_not_open : x ∉ Dsub j := fun hxj_in ↦
          Set.disjoint_left.mp
            ((disjoint_sdiff_self_right (x := Dsub j) (y := D)).closure_right
              (hpair_sub j).isBoundedDomain.isOpen)
            hxj_in hxj_sdiff
        have hxj_fr : x ∈ frontier (Dsub j) :=
          ⟨hxj, fun hint ↦ hxj_not_open (interior_subset hint)⟩
        exact ((hpair_sub j).isAdmissibleFunc_potentialFun (hz_sub j)).eq_zero_on x
          (hcond1 j ⟨hxj_fr, hxj_sdiff⟩)
      have hvx : piecewisePotentialFun Dsub Γsub zSub δSub x = 0 := by
        rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_left h_any]
        exact h_all_zero _ h_any.choose_spec
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hU_j : ∀ j : Fin p, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
          ∀ y ∈ U ∩ (closure (Dsub j) \ Set.range (zSub j)),
            |potentialFun (Dsub j) (Γsub j) (zSub j) (δSub j) y| < ε := fun j ↦ by
        by_cases hxj : x ∈ closure (Dsub j)
        · obtain ⟨δj, hδj, hball⟩ := Metric.continuousWithinAt_iff.mp
            (((hpair_sub j).isAdmissibleFunc_potentialFun (hz_sub j)).continuousOn
              x ⟨hxj, hx_nz_sub j⟩) ε hε
          refine ⟨Metric.ball x δj, Metric.isOpen_ball, Metric.mem_ball_self hδj,
            fun y ⟨hyb, hy⟩ ↦ ?_⟩
          have hdist := hball hy hyb
          rwa [h_all_zero j hxj, Real.dist_eq, sub_zero] at hdist
        · refine ⟨(closure (Dsub j))ᶜ, isClosed_closure.isOpen_compl, hxj, fun y ⟨hyc, hy⟩ ↦ ?_⟩
          exact False.elim (hyc hy.1)
      choose U hUo hxU hU_bd using hU_j
      have hI_open : IsOpen (⋂ j : Fin p, U j) := isOpen_iInter_of_finite hUo
      obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.mp hI_open x (mem_iInter.mpr hxU)
      refine ⟨δ₀, hδ₀, ?_⟩
      intro y ⟨hy_clD, hy_nz⟩ hyb
      rw [Real.dist_eq, hvx, sub_zero]
      by_cases hy_any : ∃ j : Fin p, y ∈ closure (Dsub j)
      · rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_left hy_any]
        let k := hy_any.choose
        have hy_Uk : y ∈ U k := mem_iInter.mp (hball_sub hyb) k
        have hy_nzk : y ∉ Set.range (zSub k) := fun ⟨l, hl⟩ ↦
          hy_nz ⟨e ⟨k, l⟩, (hz_eq k l).trans hl⟩
        exact hU_bd k y ⟨hy_Uk, hy_any.choose_spec, hy_nzk⟩
      · rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_right hy_any, abs_zero]
        exact hε
  · let K : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i : Fin p, closure (Dsub i)
    have hK_closed : IsClosed K := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
    have hx_nK : x ∉ K := fun hxK ↦ h_any (mem_iUnion.mp hxK)
    have hev : piecewisePotentialFun Dsub Γsub zSub δSub =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hx_nK] with y hy
      rw [piecewisePotentialFun_def]; dsimp only
      exact dite_eq_right fun h ↦ hy (mem_iUnion.mpr h)
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

private def piecewiseWeakGrad {n p : ℕ} {nSub : Fin p → ℕ}
    (Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n))
    (δSub : ∀ i : Fin p, Fin (nSub i) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin p,
    (Dsub i).indicator (∇ (potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i))) x

private lemma piecewise_memLp_value_and_gradient {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hD : IsBoundedDomain D)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    (hv_cont : ContinuousOn (piecewisePotentialFun Dsub Γsub zSub δSub) (closure D \ Set.range z))
    {r : ℝ} (hr : 0 < r) :
    let Ω_r : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
    let v := piecewisePotentialFun Dsub Γsub zSub δSub
    let g := piecewiseWeakGrad Dsub Γsub zSub δSub
    MemLp v 2 (volume.restrict (Ω_r : Set _)) ∧
      MemLp g 2 (volume.restrict (Ω_r : Set _)) ∧
      MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (Ω_r : Set _)) := by
  intro Ω_r v g
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure D \ ⋃ k : Fin m, Metric.ball (z k) r
  have hK_cpt : IsCompact K := hD.isCompact_closure.of_isClosed_subset
    (isClosed_closure.sdiff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)) sdiff_subset
  have hK_sub : K ⊆ closure D \ Set.range z := fun x hx ↦
    ⟨hx.1, by rintro ⟨k, rfl⟩; exact hx.2 (Set.mem_iUnion.mpr ⟨k, Metric.mem_ball_self hr⟩)⟩
  have hΩK : (Ω_r : Set _) ⊆ K := fun x hx ↦ by
    change x ∈ closedPuncturedDomain D z r at hx
    rw [mem_closedPuncturedDomain_iff] at hx
    exact ⟨subset_closure hx.1, fun hb ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
      rw [Metric.mem_ball] at hk
      exact (hx.2 k).not_gt hk⟩
  have hv_memLp : MemLp v 2 (volume.restrict (Ω_r : Set _)) :=
    (hv_cont.mono hK_sub).memLp_restrict_of_subset_isCompact hK_cpt Ω_r.isOpen.measurableSet hΩK 2
  let uSub : Fin p → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  have hg_disj_sq : ∀ x, ‖g x‖ ^ 2 =
      ∑ i : Fin p, (Dsub i).indicator (fun y ↦ ‖∇ (uSub i) y‖ ^ 2) x := fun x ↦ by
    by_cases hx : ∃ i : Fin p, x ∈ Dsub i
    · obtain ⟨i, hxi⟩ := hx
      have hsingle : ∀ j ≠ i, x ∉ Dsub j := fun j hji hxj ↦
        Set.disjoint_left.mp (hdisj hji) hxj hxi
      have hg_val : g x = ∇ (uSub i) x := by
        dsimp only [g, piecewiseWeakGrad, uSub]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem (hsingle j hji) _)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i))), indicator_of_mem hxi]
      rw [hg_val, Finset.sum_eq_single i
        (fun j _ hji ↦ indicator_of_notMem (hsingle j hji) _)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))), indicator_of_mem hxi]
    · push Not at hx
      have hg0 : g x = 0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hx j) _
      rw [hg0, norm_zero, sq, mul_zero]
      exact (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hx j) _).symm
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (TauCeti.measurable_gradient (uSub i)).indicator
        (hpair_sub i).isBoundedDomain.isOpen.measurableSet
  have hg_int_i : ∀ i : Fin p, IntegrableOn
      ((Dsub i).indicator (fun y ↦ ‖∇ (uSub i) y‖ ^ 2)) (Ω_r : Set _) volume := fun i ↦ by
    have hmeas_i : MeasurableSet (Dsub i) := (hpair_sub i).isBoundedDomain.isOpen.measurableSet
    rw [IntegrableOn, integrable_indicator_iff hmeas_i, IntegrableOn,
      Measure.restrict_restrict hmeas_i, Set.inter_comm]
    have hsub_i : (Ω_r : Set _) ∩ Dsub i ⊆ puncturedDomain (Dsub i) (zSub i) r :=
      fun x ⟨hxΩ, hxi⟩ ↦ by
        rw [mem_puncturedDomain_iff]
        refine ⟨hxi, fun j ↦ ?_⟩
        have hx_cb := (mem_closedPuncturedDomain_iff.mp hxΩ).2 (e ⟨i, j⟩)
        rw [hz_eq i j] at hx_cb
        exact hx_cb.le
    exact (((hpair_sub i).isAdmissibleFunc_potentialFun
      (hz_sub i)).integrableOn_norm_gradient_sq_puncturedDomain
        (by have := (hpair_sub i).dim_ge_three; omega) hr).mono_set hsub_i
  have hg_memLp : MemLp g 2 (volume.restrict (Ω_r : Set _)) := by
    refine (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mpr ?_
    simpa only [hg_disj_sq] using integrable_finsetSum Finset.univ fun i _ ↦ hg_int_i i
  have hD_memLp : MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (Ω_r : Set _)) := by
    refine hg_memLp.of_le
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
        hg_memLp.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        simpa only [innerSL_apply_apply] using norm_inner_le_norm (g x) y)
  exact ⟨hv_memLp, hg_memLp, hD_memLp⟩

private lemma piecewise_subdomain_ibp {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hD : IsBoundedDomain D)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r : ℝ} (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ closedPuncturedDomain D z r)
    {Mφ : ℝ} (hMφ0 : 0 ≤ Mφ) (hφM : ∀ x, |φ x| ≤ Mφ) (hgradφM : ∀ x, ‖∇ φ x‖ ≤ Mφ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    let Ω_r : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
    let V_i : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Dsub i ∩ (Ω_r : Set _), (hpair_sub i).isBoundedDomain.isOpen.inter Ω_r.isOpen⟩
    let u_i := potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
    IntegrableOn (fun x ↦ lineDeriv ℝ φ x w * u_i x) (V_i : Set _) volume ∧
      IntegrableOn (fun x ↦ φ x * ⟪∇ u_i x, w⟫_ℝ) (V_i : Set _) volume ∧
      ∫ x in (V_i : Set _), lineDeriv ℝ φ x w * u_i x =
        -∫ x in (V_i : Set _), φ x * ⟪∇ u_i x, w⟫_ℝ := by
  intro Ω_r V_i u_i
  have hu_adm := (hpair_sub i).isAdmissibleFunc_potentialFun (hz_sub i)
  let Ω_ir : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨closedPuncturedDomain (Dsub i) (zSub i) r,
      isOpen_closedPuncturedDomain (hpair_sub i).isBoundedDomain.isOpen (zSub i) r⟩
  have hV_le : V_i ≤ Ω_ir := fun x ⟨hxi, hxΩ⟩ ↦ by
    change x ∈ closedPuncturedDomain (Dsub i) (zSub i) r
    change x ∈ closedPuncturedDomain D z r at hxΩ
    rw [mem_closedPuncturedDomain_iff] at hxΩ ⊢
    refine ⟨hxi, fun j ↦ ?_⟩
    have hx_cb := hxΩ.2 (e ⟨i, j⟩)
    rwa [hz_eq i j] at hx_cb
  obtain ⟨Wi0, hWi0_val, hWi0_grad⟩ := hu_adm.exists_w1p_away hr
  let Wi := TauCeti.W1p.restrictL hV_le Wi0
  have hWi_val : TauCeti.W1p.value Wi =ᵐ[volume.restrict (V_i : Set _)] u_i :=
    (TauCeti.W1p.value_restrictL_ae hV_le Wi0).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV_le) hWi0_val)
  have hWi_grad : TauCeti.W1p.gradient Wi =ᵐ[volume.restrict (V_i : Set _)] ∇ u_i :=
    (TauCeti.W1p.gradient_restrictL_ae hV_le Wi0).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hV_le) hWi0_grad)
  let ψ_i := TauCeti.W1p.contDiffSMul φ hφ hMφ0 (fun x _ ↦ hφM x) (fun x _ ↦ hgradφM x) Wi
  have hV_bdd : Bornology.IsBounded (V_i : Set _) :=
    (hpair_sub i).isBoundedDomain.isBounded.subset Set.inter_subset_left
  have hcl_sub : closure (V_i : Set _) ⊆ closure (Dsub i) \ Set.range (zSub i) := by
    intro x hx
    refine ⟨closure_mono Set.inter_subset_left hx, fun ⟨j, hj⟩ ↦ ?_⟩
    have hV_sub_compl : (V_i : Set _) ⊆ (Metric.ball (zSub i j) r)ᶜ := fun y hy hb ↦ by
      have hdist := (mem_closedPuncturedDomain_iff.mp hy.2).2 (e ⟨i, j⟩)
      rw [hz_eq i j] at hdist
      rw [Metric.mem_ball] at hb; linarith
    have hx_compl : x ∈ (Metric.ball (zSub i j) r)ᶜ :=
      (closure_minimal hV_sub_compl Metric.isOpen_ball.isClosed_compl) hx
    exact hx_compl (hj ▸ Metric.mem_ball_self hr)
  have hφu_cont : ContinuousOn (fun x ↦ φ x * u_i x) (closure (V_i : Set _)) :=
    hφ.continuous.continuousOn.mul (hu_adm.continuousOn.mono hcl_sub)
  have hφu_zero : ∀ x ∈ frontier (V_i : Set _), φ x * u_i x = 0 := fun x hxfr ↦ by
    have hx_cl : x ∈ closure (V_i : Set _) := frontier_subset_closure hxfr
    have hx_not : x ∉ (V_i : Set _) := fun hxV ↦ hxfr.2 (V_i.isOpen.interior_eq.symm ▸ hxV)
    by_cases hxΩ : x ∈ (Ω_r : Set _)
    · have hx_ni : x ∉ Dsub i := fun hxi ↦ hx_not ⟨hxi, hxΩ⟩
      have hx_fr_i : x ∈ frontier (Dsub i) :=
        ⟨closure_mono Set.inter_subset_left hx_cl, fun hint ↦ hx_ni (interior_subset hint)⟩
      have hx_Γ : x ∈ Γsub i := hcond1 i
        ((inter_frontier_subset_frontier_inter_closure_sdiff hD.isOpen)
          ⟨(mem_closedPuncturedDomain_iff.mp hxΩ).1, hx_fr_i⟩)
      dsimp only [u_i]; rw [hu_adm.eq_zero_on x hx_Γ, mul_zero]
    · have hx_nts : x ∉ tsupport φ := fun hts ↦ hxΩ (hφs hts)
      rw [image_eq_zero_of_notMem_tsupport hx_nts, zero_mul]
  have hψ_val :
      TauCeti.W1p.value ψ_i =ᵐ[volume.restrict (V_i : Set _)] fun x ↦ φ x * u_i x := by
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hφ hMφ0 (fun x _ ↦ hφM x)
        (fun x _ ↦ hgradφM x) Wi, hWi_val] with x h1 h2
    rw [h1, smul_eq_mul, h2]
  have hψ_mem : ψ_i ∈ TauCeti.w1p0Submodule volume V_i 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hV_bdd
      hφu_cont hφu_zero hψ_val
  have h0 : ∫ x in (V_i : Set _), ⟪TauCeti.W1p.gradient ψ_i x, w⟫_ℝ = 0 :=
    TauCeti.W1p0.setIntegral_inner_gradient_eq_zero hV_bdd ⟨ψ_i, hψ_mem⟩ w
  have hlt_Vi : volume (V_i : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (measure_mono (Set.inter_subset_left :
      (V_i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Dsub i)).trans_lt
      (hpair_sub i).isBoundedDomain.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (V_i : Set _)) := ⟨by simpa using hlt_Vi⟩
  have hint_ld : IntegrableOn (fun x ↦ lineDeriv ℝ φ x w * u_i x) (V_i : Set _) volume := by
    have hld_bdd : ∀ x, ‖lineDeriv ℝ φ x w‖ ≤ Mφ * ‖w‖ := fun x ↦ by
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgradφM x) (norm_nonneg w))
    have hld_eq : (fun x ↦ lineDeriv ℝ φ x w) = fun x ↦ fderiv ℝ φ x w := funext fun x ↦
      ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv
    have hld_cont : Continuous (fun x ↦ fderiv ℝ φ x w) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hm : AEStronglyMeasurable (fun x ↦ lineDeriv ℝ φ x w) (volume.restrict (V_i : Set _)) :=
      hld_eq ▸ hld_cont.aestronglyMeasurable
    exact (((Lp.memLp (TauCeti.W1p.value Wi)).integrable one_le_two).bdd_mul
      hm (ae_of_all _ hld_bdd)).congr (hWi_val.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_gr : IntegrableOn (fun x ↦ φ x * ⟪∇ u_i x, w⟫_ℝ) (V_i : Set _) volume := by
    have hgL1 := (Lp.memLp (TauCeti.W1p.gradient Wi)).integrable one_le_two
    have hinn : Integrable (fun x ↦ innerSL ℝ w (TauCeti.W1p.gradient Wi x))
        (volume.restrict (V_i : Set _)) := (innerSL ℝ w).integrable_comp hgL1
    have hbdd := hinn.bdd_mul hφ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hφM x)
    refine hbdd.congr ?_
    filter_upwards [hWi_grad] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm]
  have hgrad_split : ∫ x in (V_i : Set _), ⟪TauCeti.W1p.gradient ψ_i x, w⟫_ℝ =
      (∫ x in (V_i : Set _), φ x * ⟪∇ u_i x, w⟫_ℝ) +
        ∫ x in (V_i : Set _), lineDeriv ℝ φ x w * u_i x := by
    have hae : (fun x ↦ ⟪TauCeti.W1p.gradient ψ_i x, w⟫_ℝ) =ᵐ[volume.restrict (V_i : Set _)]
        fun x ↦ φ x * ⟪∇ u_i x, w⟫_ℝ + lineDeriv ℝ φ x w * u_i x := by
      filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hφ hMφ0 (fun x _ ↦ hφM x)
          (fun x _ ↦ hgradφM x) Wi, hWi_val, hWi_grad] with x h1 h2 h3
      rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2, h3,
        mul_comm (u_i x), ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv,
        ← inner_gradient_left]
    rw [integral_congr_ae hae, integral_add hint_gr hint_ld]
  exact ⟨hint_ld, hint_gr, by linarith⟩

private lemma hasWeakFDerivOn_piecewise {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hD : IsBoundedDomain D)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r : ℝ} (hr : 0 < r)
    (hv_memLp : MemLp (piecewisePotentialFun Dsub Γsub zSub δSub) 2
      (volume.restrict (closedPuncturedDomain D z r)))
    (hD_memLp : MemLp (fun x ↦ innerSL ℝ (piecewiseWeakGrad Dsub Γsub zSub δSub x)) 2
      (volume.restrict (closedPuncturedDomain D z r))) :
    let Ω_r : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
    TauCeti.HasWeakFDerivOn volume Ω_r (piecewisePotentialFun Dsub Γsub zSub δSub)
      (fun x ↦ innerSL ℝ (piecewiseWeakGrad Dsub Γsub zSub δSub x)) := by
  intro Ω_r
  let v := piecewisePotentialFun Dsub Γsub zSub δSub
  let g_weak := piecewiseWeakGrad Dsub Γsub zSub δSub
  let D_weak : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ innerSL ℝ (g_weak x)
  let uSub : Fin p → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  have hlt_Ω : volume (Ω_r : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (measure_mono (show (Ω_r : Set (EuclideanSpace ℝ (Fin n))) ⊆ D from
      fun _ hx ↦ (mem_closedPuncturedDomain_iff.mp hx).1)).trans_lt hD.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω_r : Set _)) := ⟨by simpa using hlt_Ω⟩
  rw [TauCeti.hasWeakFDerivOn_iff]; intro w
  have hv_loc : LocallyIntegrableOn v (Ω_r : Set _) volume :=
    IntegrableOn.locallyIntegrableOn (hv_memLp.integrable one_le_two)
  have hDw_loc : LocallyIntegrableOn (fun x ↦ D_weak x w) (Ω_r : Set _) volume :=
    (ContinuousLinearMap.apply ℝ ℝ w).locallyIntegrableOn_comp
      (IntegrableOn.locallyIntegrableOn (hD_memLp.integrable one_le_two))
  rw [TauCeti.hasWeakLineDerivOn_iff hv_loc hDw_loc]
  intro φ hφ hφc hφs
  obtain ⟨Mφ, hMφ0, hφM, hgradφM⟩ :=
    (hφ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφc
  have h_each := fun i : Fin p ↦
    piecewise_subdomain_ibp hD hpair_sub hcond1 hz_sub e hz_eq hr hφ hφs hMφ0 hφM hgradφM w i
  let V : Fin p → Opens (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ ⟨Dsub i ∩ (Ω_r : Set _), (hpair_sub i).isBoundedDomain.isOpen.inter Ω_r.isOpen⟩
  have hv_split_Ω : ∀ x ∈ (Ω_r : Set _), v x = ∑ i : Fin p, (Dsub i).indicator (uSub i) x := by
    intro x hxΩ
    change x ∈ closedPuncturedDomain D z r at hxΩ
    by_cases hx : ∃ i : Fin p, x ∈ Dsub i
    · obtain ⟨i, hxi⟩ := hx
      have hsingle : ∀ j ≠ i, x ∉ Dsub j := fun j hji hxj ↦
        Set.disjoint_left.mp (hdisj hji) hxj hxi
      rw [show v x = _ from piecewisePotentialFun_eq_of_mem
          (fun j ↦ (hpair_sub j).isBoundedDomain.isOpen) hdisj hxi,
        Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem (hsingle j hji) _)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i))), indicator_of_mem hxi]
    · push Not at hx
      dsimp only [v]
      rw [piecewisePotentialFun_eq_zero_of_mem_sdiff hpair_sub hcond1 hz_sub
        (mem_closedPuncturedDomain_iff.mp hxΩ).1 hx]
      exact (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hx j) _).symm
  have hlhs_pt : ∀ x, lineDeriv ℝ φ x w • v x =
      ∑ i : Fin p, (V i : Set _).indicator (fun y ↦ lineDeriv ℝ φ y w * uSub i y) x := fun x ↦ by
    by_cases hxΩ : x ∈ (Ω_r : Set _)
    · simp only [smul_eq_mul, hv_split_Ω x hxΩ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hxi : x ∈ Dsub i
      · simp [V, hxi, hxΩ]
      · simp [V, hxi]
    · have hx_nts : x ∉ tsupport φ := fun hts ↦ hxΩ (hφs hts)
      rw [TauCeti.lineDeriv_of_notMem_tsupport hx_nts w, zero_smul]
      exact (Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
        (fun hxV ↦ hxΩ (by dsimp only [V, Opens.coe_mk] at hxV; exact hxV.2)) _).symm
  have hrhs_pt : ∀ x, φ x • D_weak x w =
      ∑ i : Fin p, (V i : Set _).indicator (fun y ↦ φ y * ⟪∇ (uSub i) y, w⟫_ℝ) x := fun x ↦ by
    by_cases hxΩ : x ∈ (Ω_r : Set _)
    · simp only [D_weak, innerSL_apply_apply, smul_eq_mul, g_weak, piecewiseWeakGrad, sum_inner,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hxi : x ∈ Dsub i
      · simp [V, uSub, hxi, hxΩ]
      · simp [V, hxi]
    · have hx_nts : x ∉ tsupport φ := fun hts ↦ hxΩ (hφs hts)
      rw [image_eq_zero_of_notMem_tsupport hx_nts, zero_smul]
      exact (Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
        (fun hxV ↦ hxΩ (by dsimp only [V, Opens.coe_mk] at hxV; exact hxV.2)) _).symm
  have hint_lhs_i : ∀ i : Fin p, Integrable
      ((V i : Set _).indicator (fun y ↦ lineDeriv ℝ φ y w * uSub i y)) volume :=
    fun i ↦ (integrable_indicator_iff (V i).isOpen.measurableSet).mpr (h_each i).1
  have hint_rhs_i : ∀ i : Fin p, Integrable
      ((V i : Set _).indicator (fun y ↦ φ y * ⟪∇ (uSub i) y, w⟫_ℝ)) volume :=
    fun i ↦ (integrable_indicator_iff (V i).isOpen.measurableSet).mpr (h_each i).2.1
  calc ∫ x, lineDeriv ℝ φ x w • v x
      = ∫ x, ∑ i : Fin p,
          (V i : Set _).indicator (fun y ↦ lineDeriv ℝ φ y w * uSub i y) x :=
        integral_congr_ae (ae_of_all _ hlhs_pt)
    _ = ∑ i : Fin p, ∫ x in (V i : Set _), lineDeriv ℝ φ x w * uSub i x := by
        rw [integral_finsetSum _ fun i _ ↦ hint_lhs_i i]
        exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (V i).isOpen.measurableSet
    _ = ∑ i : Fin p, -∫ x in (V i : Set _), φ x * ⟪∇ (uSub i) x, w⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ (h_each i).2.2
    _ = -∑ i : Fin p, ∫ x in (V i : Set _), φ x * ⟪∇ (uSub i) x, w⟫_ℝ := by
        rw [Finset.sum_neg_distrib]
    _ = -∫ x, ∑ i : Fin p, (V i : Set _).indicator (fun y ↦ φ y * ⟪∇ (uSub i) y, w⟫_ℝ) x := by
        congr 1; rw [integral_finsetSum _ fun i _ ↦ hint_rhs_i i]
        exact (Finset.sum_congr rfl fun i _ ↦ integral_indicator (V i).isOpen.measurableSet).symm
    _ = -∫ x, φ x • D_weak x w := by
        congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ (hrhs_pt x).symm)

private lemma exists_w1p_away_piecewise {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hD : IsBoundedDomain D)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    (hv_cont : ContinuousOn (piecewisePotentialFun Dsub Γsub zSub δSub) (closure D \ Set.range z))
    {r : ℝ} (hr : 0 < r) :
    let Ω_r : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩
    ∃ W : TauCeti.W1p volume Ω_r 2,
      TauCeti.W1p.value W =ᵐ[volume.restrict (Ω_r : Set _)]
        piecewisePotentialFun Dsub Γsub zSub δSub ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (Ω_r : Set _)]
        ∇ (piecewisePotentialFun Dsub Γsub zSub δSub) := by
  intro Ω_r
  let v := piecewisePotentialFun Dsub Γsub zSub δSub
  let g_weak := piecewiseWeakGrad Dsub Γsub zSub δSub
  let uSub : Fin p → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  obtain ⟨hv_memLp, -, hD_memLp⟩ :=
    piecewise_memLp_value_and_gradient hD hpair_sub hdisj hz_sub e hz_eq hv_cont hr
  have hweak :=
    hasWeakFDerivOn_piecewise hD hpair_sub hdisj hcond1 hz_sub e hz_eq hr hv_memLp hD_memLp
  obtain ⟨W, hW_val, hW_dual⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hv_memLp hD_memLp hweak
  have hS_meas : MeasurableSet ((Ω_r : Set _) \ ⋃ i : Fin p, Dsub i) :=
    Ω_r.isOpen.measurableSet.diff
      (MeasurableSet.iUnion fun i ↦ (hpair_sub i).isBoundedDomain.isOpen.measurableSet)
  have hS_grad : ∀ᵐ x ∂volume.restrict ((Ω_r : Set _) \ ⋃ i : Fin p, Dsub i), ∇ v x = 0 :=
    gradient_ae_eq_zero_of_eq_zero_on hS_meas fun x ⟨hxΩ, hxnot⟩ ↦
      piecewisePotentialFun_eq_zero_of_mem_sdiff hpair_sub hcond1 hz_sub
        (mem_closedPuncturedDomain_iff.mp hxΩ).1
        (fun i hxi ↦ hxnot (mem_iUnion.mpr ⟨i, hxi⟩))
  have hgrad_ae : ∀ᵐ x ∂volume.restrict (Ω_r : Set _), g_weak x = ∇ v x := by
    rw [ae_restrict_iff' Ω_r.isOpen.measurableSet]
    filter_upwards [(ae_restrict_iff' hS_meas).mp hS_grad] with x hxS hxΩ
    by_cases hx : ∃ i : Fin p, x ∈ Dsub i
    · obtain ⟨i, hxi⟩ := hx
      have hsingle : ∀ j ≠ i, x ∉ Dsub j := fun j hji hxj ↦
        Set.disjoint_left.mp (hdisj hji) hxj hxi
      have hg_val : g_weak x = ∇ (uSub i) x := by
        dsimp only [g_weak, piecewiseWeakGrad, uSub]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem (hsingle j hji) _)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i))), indicator_of_mem hxi]
      have hev : v =ᶠ[𝓝 x] uSub i := Filter.eventually_of_mem
        ((hpair_sub i).isBoundedDomain.isOpen.mem_nhds hxi) fun y hy ↦
        piecewisePotentialFun_eq_of_mem (fun j ↦ (hpair_sub j).isBoundedDomain.isOpen) hdisj hy
      rw [hg_val, gradient, gradient, hev.fderiv_eq]
    · push Not at hx
      have hg0 : g_weak x = 0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hx j) _
      have hv0 : ∇ v x = 0 := hxS ⟨hxΩ, fun hmem ↦ let ⟨i, hi⟩ := mem_iUnion.mp hmem; hx i hi⟩
      rw [hg0, hv0]
  refine ⟨W, hW_val, ?_⟩
  filter_upwards [hW_dual, hgrad_ae] with x h1 h2
  rw [h1, toDual_symm_innerSL]; exact h2

/-- Sobolev admissibility of `piecewisePotentialFun` under the sharp Theorem 2.3 conditions,
without any boundary regularity assumptions on the subdomains. -/
theorem isAdmissibleFunc_piecewisePotentialFun {n m p : ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    {nSub : Fin p → ℕ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair : IsWeakRobinPair D Γ)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hcond2 : ∀ i : Fin p, Γ ∩ frontier (Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j) :
    IsAdmissibleFunc D Γ z δ
      (fun k ↦ expansionConst (Dsub (e.symm k).1) (Γsub (e.symm k).1)
        (zSub (e.symm k).1) (δSub (e.symm k).1) (e.symm k).2)
      (piecewisePotentialFun Dsub Γsub zSub δSub) := by
  classical
  have hD := hpair.isBoundedDomain
  have hv_cont := continuousOn_piecewisePotentialFun hpair_sub hsub_D hdisj hcond1 hz_sub e hz_eq
  refine isAdmissibleFunc_iff.mpr ⟨hD, hv_cont, ?_, ?_, fun r hr ↦
    exists_w1p_away_piecewise hD hpair_sub hdisj hcond1 hz_sub e hz_eq hv_cont hr⟩
  · intro x hxΓ
    by_cases h : ∃ i : Fin p, x ∈ closure (Dsub i)
    · rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_left h]
      let i := h.choose
      have hx_nD : x ∉ D := fun hxD ↦ (hpair.subset_frontier hxΓ).2
        (hD.isOpen.interior_eq.symm ▸ hxD)
      have hx_ni : x ∉ Dsub i := fun hxi ↦ hx_nD (hsub_D i hxi)
      have hx_fri : x ∈ frontier (Dsub i) :=
        ⟨h.choose_spec, fun hint ↦ hx_ni (interior_subset hint)⟩
      exact ((hpair_sub i).isAdmissibleFunc_potentialFun (hz_sub i)).eq_zero_on x
        (hcond2 i ⟨hxΓ, hx_fri⟩)
    · rw [piecewisePotentialFun_def]; dsimp only; rw [dite_eq_right h]
  · intro k
    let i := (e.symm k).1
    let j := (e.symm k).2
    have hzk : z k = zSub i j := by simpa [i, j] using hz_eq i j
    have hδk : δ k = δSub i j := by simpa [i, j] using hδ_eq i j
    have hev : piecewisePotentialFun Dsub Γsub zSub δSub =ᶠ[𝓝 (z k)]
        potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i) := by
      filter_upwards [(hpair_sub i).isBoundedDomain.isOpen.mem_nhds
        (hzk ▸ (hz_sub i).mem j)] with y hy
      exact piecewisePotentialFun_eq_of_mem
        (fun l ↦ (hpair_sub l).isBoundedDomain.isOpen) hdisj hy
    rw [hzk, hδk]
    refine ((hpair_sub i).tendsto_potentialFun_sub (hz_sub i) j).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hzk ▸ hev)] with y hy
    rw [hy]

end Piecewise

/-! ### 2. Shared subdomain energy-comparison helpers and Theorems 2.3 and 2.4 -/

section CompositionPrinciples

private lemma exists_closedBall_subset_subdomain {n p : ℕ} {nSub : Fin p → ℕ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i)) :
    ∃ r_sep > 0, ∀ (i : Fin p) (j : Fin (nSub i)),
      Metric.closedBall (zSub i j) r_sep ⊆ Dsub i := by
  classical
  choose ρ hρ_pos hρ_sub using fun (x : Σ i : Fin p, Fin (nSub i)) ↦
    Metric.isOpen_iff.mp (hpair_sub x.1).isBoundedDomain.isOpen (zSub x.1 x.2)
      ((hz_sub x.1).mem x.2)
  let R : Finset ℝ := insert 1 (Finset.univ.image fun x ↦ ρ x / 2)
  let r_sep := R.min' (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r_sep := (Finset.lt_min'_iff R (Finset.insert_nonempty _ _)).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy'; exact half_pos (hρ_pos x)
  refine ⟨r_sep, hr_pos, fun i j ↦ ?_⟩
  have hle : r_sep ≤ ρ ⟨i, j⟩ / 2 := Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ (⟨i, j⟩ : Σ i : Fin p, Fin (nSub i)))))
  exact (Metric.closedBall_subset_ball (lt_of_le_of_lt hle (half_lt_self (hρ_pos ⟨i, j⟩)))).trans
    (hρ_sub ⟨i, j⟩)

private lemma puncturedDomain_subdomain_subset {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r_sep r : ℝ} (hball : ∀ i j, Metric.closedBall (zSub i j) r_sep ⊆ Dsub i)
    (i : Fin p) :
    puncturedDomain (Dsub i) (zSub i) r ⊆ puncturedDomain D z (min r r_sep) := by
  intro x hx
  rw [mem_puncturedDomain_iff] at hx ⊢
  refine ⟨hsub_D i hx.1, fun k ↦ ?_⟩
  let l := (e.symm k).1
  let j := (e.symm k).2
  have hzk : z k = zSub l j := by simpa [l, j] using hz_eq l j
  rw [hzk]
  rcases eq_or_ne l i with rfl | hli
  · exact (min_le_left _ _).trans (hx.2 j)
  · have hx_nl : x ∉ Dsub l := Set.disjoint_left.mp (hdisj hli.symm) hx.1
    have hx_ncb : x ∉ Metric.closedBall (zSub l j) r_sep := fun hcb ↦ hx_nl (hball l j hcb)
    rw [Metric.mem_closedBall, not_le] at hx_ncb
    exact (min_le_right _ _).trans hx_ncb.le

private lemma closedPuncturedDomain_subdomain_subset {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r_sep r : ℝ} (hball : ∀ i j, Metric.closedBall (zSub i j) r_sep ⊆ Dsub i)
    (i : Fin p) :
    closedPuncturedDomain (Dsub i) (zSub i) r ⊆ closedPuncturedDomain D z (min r r_sep) := by
  intro x hx
  rw [mem_closedPuncturedDomain_iff] at hx ⊢
  refine ⟨hsub_D i hx.1, fun k ↦ ?_⟩
  let l := (e.symm k).1
  let j := (e.symm k).2
  have hzk : z k = zSub l j := by simpa [l, j] using hz_eq l j
  rw [hzk]
  rcases eq_or_ne l i with rfl | hli
  · exact (min_le_left _ _).trans_lt (hx.2 j)
  · have hx_nl : x ∉ Dsub l := Set.disjoint_left.mp (hdisj hli.symm) hx.1
    have hx_ncb : x ∉ Metric.closedBall (zSub l j) r_sep := fun hcb ↦ hx_nl (hball l j hcb)
    rw [Metric.mem_closedBall, not_le] at hx_ncb
    exact (min_le_right _ _).trans_lt hx_ncb

private lemma inter_puncturedDomain_eq_of_lt {n m p : ℕ} {nSub : Fin p → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {Dsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r_sep r : ℝ} (hball : ∀ i j, Metric.closedBall (zSub i j) r_sep ⊆ Dsub i)
    (hr : r < r_sep) (i : Fin p) :
    Dsub i ∩ puncturedDomain D z r = puncturedDomain (Dsub i) (zSub i) r := by
  ext x; constructor
  · rintro ⟨hxi, hxD⟩
    rw [mem_puncturedDomain_iff] at hxD ⊢
    exact ⟨hxi, fun j ↦ by simpa [hz_eq i j] using hxD.2 (e ⟨i, j⟩)⟩
  · intro hxi
    have hsub := puncturedDomain_subdomain_subset hsub_D hdisj e hz_eq hball i hxi
    rw [min_eq_left hr.le] at hsub
    exact ⟨(mem_puncturedDomain_iff.mp hxi).1, hsub⟩

private lemma ae_differentiableAt_potentialFun {n m : ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ) :
    ∀ᵐ x ∂volume.restrict D, DifferentiableAt ℝ (potentialFun D Γ z δ) x := by
  have hn := hpair.dim_ge_three
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hne : ∀ᵐ x ∂volume.restrict D, x ∉ Set.range z :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.finite_range z).measure_zero _))
  filter_upwards [ae_restrict_mem hpair.isBoundedDomain.isOpen.measurableSet, hne] with x hxD hxz
  rw [potentialFun_def]
  refine DifferentiableAt.fun_sum fun k _ ↦ (((hpair.isRobinFunction_robinFunction
    (hz.mem k)).harmonicOnNhd x ⟨hxD, fun h ↦ hxz ⟨k, h.symm⟩⟩).1.differentiableAt
    (by norm_num)).const_mul (δ k)

private lemma integrableOn_norm_gradient_sub_puncturedDomain {n m p : ℕ} {nSub : Fin p → ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r_sep : ℝ} (hr_sep : 0 < r_sep)
    (hball : ∀ i j, Metric.closedBall (zSub i j) r_sep ⊆ Dsub i)
    (i : Fin p) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun x ↦ ‖∇ (potentialFun D Γ z δ -
        potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)) x‖ ^ 2)
      (puncturedDomain (Dsub i) (zSub i) r) volume := by
  let u := potentialFun D Γ z δ
  let u_i := potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  have hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2)
      (puncturedDomain (Dsub i) (zSub i) r) volume :=
    ((hpair.isAdmissibleFunc_potentialFun hz).integrableOn_norm_gradient_sq_puncturedDomain
      (by have := hpair.dim_ge_three; omega) (lt_min hr hr_sep)).mono_set
      (puncturedDomain_subdomain_subset hsub_D hdisj e hz_eq hball i)
  have hui_int : IntegrableOn (fun x ↦ ‖∇ u_i x‖ ^ 2)
      (puncturedDomain (Dsub i) (zSub i) r) volume :=
    ((hpair_sub i).isAdmissibleFunc_potentialFun (hz_sub i)
      ).integrableOn_norm_gradient_sq_puncturedDomain (by have := hpair.dim_ge_three; omega) hr
  have hdiff_u : ∀ᵐ x ∂volume.restrict (puncturedDomain (Dsub i) (zSub i) r),
      DifferentiableAt ℝ u x :=
    ae_restrict_of_ae_restrict_of_subset
      (fun _ hx ↦ hsub_D i (mem_puncturedDomain_iff.mp hx).1)
      (ae_differentiableAt_potentialFun hpair hz)
  have hdiff_ui : ∀ᵐ x ∂volume.restrict (puncturedDomain (Dsub i) (zSub i) r),
      DifferentiableAt ℝ u_i x :=
    ae_restrict_of_ae_restrict_of_subset
      (fun _ hx ↦ (mem_puncturedDomain_iff.mp hx).1)
      (ae_differentiableAt_potentialFun (hpair_sub i) (hz_sub i))
  have hdom : IntegrableOn (fun x ↦ 2 * ‖∇ u x‖ ^ 2 + 2 * ‖∇ u_i x‖ ^ 2)
      (puncturedDomain (Dsub i) (zSub i) r) volume :=
    (hu_int.const_mul 2).add (hui_int.const_mul 2)
  refine hdom.mono'
    ((TauCeti.measurable_gradient (u - u_i)).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hdiff_u, hdiff_ui] with x hdu hdui
  rw [Real.norm_of_nonneg (sq_nonneg _), TauCeti.gradient_sub hdu hdui]
  have htri : ‖∇ u x - ∇ u_i x‖ ≤ ‖∇ u x‖ + ‖∇ u_i x‖ := norm_sub_le _ _
  nlinarith [sq_nonneg (‖∇ u x‖ - ‖∇ u_i x‖), norm_nonneg (∇ u x - ∇ u_i x)]

private lemma sum_sq_sigma_eq {m p : ℕ} {nSub : Fin p → ℕ}
    {δ : Fin m → ℝ} {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j) :
    ∑ k : Fin m, (δ k) ^ 2 = ∑ i : Fin p, ∑ j : Fin (nSub i), (δSub i j) ^ 2 := by
  rw [← Equiv.sum_comp e (fun k ↦ (δ k) ^ 2), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hδ_eq i j]

private lemma sum_mul_sigma_eq {m p : ℕ} {nSub : Fin p → ℕ}
    {δ : Fin m → ℝ} {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (c : Fin m → ℝ) (cSub : ∀ i : Fin p, Fin (nSub i) → ℝ)
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j)
    (hc_eq : ∀ i j, c (e ⟨i, j⟩) = cSub i j) :
    ∑ k : Fin m, δ k * c k = ∑ i : Fin p, ∑ j : Fin (nSub i), δSub i j * cSub i j := by
  rw [← Equiv.sum_comp e (fun k ↦ δ k * c k), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hδ_eq i j, hc_eq i j]

private lemma tendsto_sum_dirichletIntegral_subdomains {n m p : ℕ} {nSub : Fin p → ℕ}
    {δ : Fin m → ℝ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j) :
    Tendsto (fun r ↦
        (∑ i : Fin p, dirichletIntegral (potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i))
          (puncturedDomain (Dsub i) (zSub i) r)) -
        ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) +
          ∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_each : ∀ i : Fin p, Tendsto (fun r ↦
      dirichletIntegral (potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i))
        (puncturedDomain (Dsub i) (zSub i) r) -
      ((∑ j : Fin (nSub i), (δSub i j) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) +
        reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun i ↦ by
    simpa only [reducedModulus_eq_sum_mul_expansionConst] using
      tendsto_dirichletIntegral_potentialFun (hpair_sub i) (hz_sub i)
  have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ h_each i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_zero] at hsum
  refine hsum.congr fun r ↦ ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_sq_sigma_eq e hδ_eq]

private lemma tendsto_nhdsWithin_Ioi_zero_of_antitone_bddAbove {f : ℝ → ℝ}
    (hf_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → f b ≤ f a)
    {B : ℝ} (hf_bdd : ∀ r > 0, f r ≤ B) :
    ∃ L : ℝ, Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧ (∀ r > 0, f r ≤ L) := by
  let S : Set ℝ := f '' Set.Ioi 0
  have hS_ne : S.Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddAbove S := ⟨B, by rintro y ⟨r, hr, rfl⟩; exact hf_bdd r hr⟩
  let L := sSup S
  have hle : ∀ r > 0, f r ≤ L := fun r hr ↦ le_csSup hS_bdd ⟨r, hr, rfl⟩
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_, hle⟩
  obtain ⟨y, ⟨r₀, hr₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self L hε)
  refine ⟨r₀, hr₀, fun {r} hr hdist ↦ ?_⟩
  have hrr₀ : r ≤ r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hdist; exact hdist.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hf_anti hr hrr₀], by linarith [hle r hr]⟩

private lemma integrableOn_dirichlet_sum_le_of_eventually_le {n p : ℕ} {nSub : Fin p → ℕ}
    {Dsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {w : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} {err : ℝ → ℝ}
    (hint : ∀ (i : Fin p) {r : ℝ}, 0 < r → IntegrableOn
      (fun x ↦ ‖∇ (w i) x‖ ^ 2) (puncturedDomain (Dsub i) (zSub i) r) volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hle : ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      ∑ i : Fin p, dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) r) ≤ B + err r)
    (herr : Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    (∀ i : Fin p, IntegrableOn (fun x ↦ ‖∇ (w i) x‖ ^ 2) (Dsub i) volume) ∧
      ∑ i : Fin p, dirichletIntegral (w i) (Dsub i) ≤ B := by
  have hfixed : ∀ r₁ > 0,
      ∑ i : Fin p, dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) r₁) ≤ B := by
    intro r₁ hr₁
    have hlim : Tendsto (fun r ↦ B + err r) (nhdsWithin 0 (Set.Ioi 0)) (nhds B) := by
      simpa only [add_zero] using tendsto_const_nhds.add herr
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁ hr₀)] with r hr
    have hrr₁ : r ≤ r₁ := (hr.2.trans_le (min_le_left _ _)).le
    have hrr₀ : r ∈ Set.Ioo (0 : ℝ) r₀ := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    have hsum_le : ∑ i : Fin p, dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) r₁) ≤
        ∑ i : Fin p, dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) r) :=
      Finset.sum_le_sum fun i _ ↦ dirichletIntegral_mono_set (fun x hx ↦ by
        rw [mem_puncturedDomain_iff] at hx ⊢
        exact ⟨hx.1, fun j ↦ hrr₁.trans (hx.2 j)⟩) (hint i hr.1)
    exact hsum_le.trans (hle r hrr₀)
  have h_each_bdd : ∀ (i : Fin p) (r₁ : ℝ), 0 < r₁ →
      dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) r₁) ≤ B := fun i r₁ hr₁ ↦
    (Finset.single_le_sum
      (f := fun j ↦ dirichletIntegral (w j) (puncturedDomain (Dsub j) (zSub j) r₁))
      (fun j _ ↦ dirichletIntegral_nonneg _ _) (Finset.mem_univ i)).trans (hfixed r₁ hr₁)
  have h_each_anti : ∀ i : Fin p, ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) b) ≤
        dirichletIntegral (w i) (puncturedDomain (Dsub i) (zSub i) a) := fun i a b ha hab ↦
    dirichletIntegral_mono_set (fun x hx ↦ by
      rw [mem_puncturedDomain_iff] at hx ⊢
      exact ⟨hx.1, fun j ↦ hab.trans (hx.2 j)⟩) (hint i ha)
  choose L hL_tend _ using fun i : Fin p ↦
    tendsto_nhdsWithin_Ioi_zero_of_antitone_bddAbove (h_each_anti i) (h_each_bdd i)
  have hconv : ∀ i : Fin p,
      IntegrableOn (fun x ↦ ‖∇ (w i) x‖ ^ 2) (Dsub i) volume ∧
        dirichletIntegral (w i) (Dsub i) = L i := fun i ↦
    integrableOn_dirichlet_of_tendsto_puncturedDomain (fun r hr ↦ hint i hr) (hL_tend i)
  refine ⟨fun i ↦ (hconv i).1, ?_⟩
  simp_rw [fun i ↦ (hconv i).2]
  exact le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦ hL_tend i)
    (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ hfixed r hr)

private lemma piecewise_w1p_energy_relations {n m p : ℕ} {nSub : Fin p → ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    {r_sep : ℝ} (hball : ∀ i j, Metric.closedBall (zSub i j) r_sep ⊆ Dsub i)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) r_sep)
    (W : TauCeti.W1p volume ⟨closedPuncturedDomain D z r,
      isOpen_closedPuncturedDomain hpair.isBoundedDomain.isOpen z r⟩ 2)
    (hW_grad : TauCeti.W1p.gradient W =ᵐ[
      volume.restrict (closedPuncturedDomain D z r)]
      ∇ (piecewisePotentialFun Dsub Γsub zSub δSub)) :
    (∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient W x‖ ^ 2 =
      ∑ i : Fin p, dirichletIntegral (potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i))
        (puncturedDomain (Dsub i) (zSub i) r)) ∧
    (∑ i : Fin p, dirichletIntegral
        (potentialFun D Γ z δ - potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i))
        (puncturedDomain (Dsub i) (zSub i) r) ≤
      ∫ x in puncturedDomain D z r,
        ‖TauCeti.W1p.gradient W x - ∇ (potentialFun D Γ z δ) x‖ ^ 2) := by
  let u := potentialFun D Γ z δ
  let uSub : Fin p → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  let v := piecewisePotentialFun Dsub Γsub zSub δSub
  have hn : 1 ≤ n := by have := hpair.dim_ge_three; omega
  have hW_grad_Dr : TauCeti.W1p.gradient W =ᵐ[volume.restrict (puncturedDomain D z r)] ∇ v := by
    rw [← restrict_closedPuncturedDomain_eq hn]; exact hW_grad
  have hv_int : IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) (puncturedDomain D z r) volume := by
    have hW_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient W x‖ ^ 2)
        (puncturedDomain D z r) volume := by
      rw [IntegrableOn, ← restrict_closedPuncturedDomain_eq hn]
      exact (Lp.memLp (TauCeti.W1p.gradient W)).norm.integrable_sq
    exact hW_int.congr (hW_grad_Dr.mono fun _ hx ↦ by dsimp only; rw [hx])
  let S : Fin p → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ Dsub i ∩ puncturedDomain D z r
  have hS_eq : ∀ i, S i = puncturedDomain (Dsub i) (zSub i) r := fun i ↦
    inter_puncturedDomain_eq_of_lt hsub_D hdisj e hz_eq hball hr.2 i
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ by
    rw [hS_eq i, puncturedDomain_def]
    exact (hpair_sub i).isBoundedDomain.isOpen.measurableSet.diff
      (MeasurableSet.iUnion fun _ : Fin (nSub i) ↦ Metric.isOpen_ball.measurableSet)
  have hS_disj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint S :=
    fun i _ j _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have h_grad_v_on : ∀ i, ∀ x ∈ Dsub i, ∇ v x = ∇ (uSub i) x := fun i x hxi ↦ by
    have hev : v =ᶠ[𝓝 x] uSub i := Filter.eventually_of_mem
      ((hpair_sub i).isBoundedDomain.isOpen.mem_nhds hxi) fun y hy ↦
      piecewisePotentialFun_eq_of_mem (fun l ↦ (hpair_sub l).isBoundedDomain.isOpen) hdisj hy
    rw [gradient, gradient, hev.fderiv_eq]
  let S_out : Set (EuclideanSpace ℝ (Fin n)) := puncturedDomain D z r \ ⋃ i : Fin p, Dsub i
  have hSout_meas : MeasurableSet S_out := by
    dsimp only [S_out]; rw [puncturedDomain_def]
    exact (hpair.isBoundedDomain.isOpen.measurableSet.diff
      (MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)).diff
      (MeasurableSet.iUnion fun i ↦ (hpair_sub i).isBoundedDomain.isOpen.measurableSet)
  have hSout_grad : ∀ᵐ x ∂volume.restrict S_out, ∇ v x = 0 :=
    gradient_ae_eq_zero_of_eq_zero_on hSout_meas fun x ⟨hxDr, hxnot⟩ ↦
      piecewisePotentialFun_eq_zero_of_mem_sdiff hpair_sub hcond1 hz_sub
        (mem_puncturedDomain_iff.mp hxDr).1
        (fun i hxi ↦ hxnot (mem_iUnion.mpr ⟨i, hxi⟩))
  have hunion_eq :
      (⋃ i ∈ (Finset.univ : Finset (Fin p)), S i) ∪ S_out = puncturedDomain D z r := by
    ext x; simp only [S, S_out, mem_union, mem_iUnion, Finset.mem_univ, exists_true_left,
      mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨_, _, hx⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : ∃ i : Fin p, x ∈ Dsub i
      · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hi, hx⟩
      · exact Or.inr ⟨hx, h⟩
  have hunion_disj : Disjoint (⋃ i ∈ (Finset.univ : Finset (Fin p)), S i) S_out := by
    rw [Set.disjoint_left]
    rintro x ⟨_, ⟨i, rfl⟩, ⟨_, ⟨_, rfl⟩, hxi, _⟩⟩ ⟨_, hxnot⟩
    exact hxnot (mem_iUnion.mpr ⟨i, hxi⟩)
  have heq1 : ∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient W x‖ ^ 2 =
      ∑ i : Fin p, dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r) := by
    have hW_int_eq : ∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient W x‖ ^ 2 =
        ∫ x in puncturedDomain D z r, ‖∇ v x‖ ^ 2 :=
      integral_congr_ae (hW_grad_Dr.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [hW_int_eq, ← hunion_eq, setIntegral_union hunion_disj hSout_meas
        (hv_int.mono_set (hunion_eq ▸ Set.subset_union_left))
        (hv_int.mono_set Set.sdiff_subset),
      integral_eq_zero_of_ae
        (hSout_grad.mono fun _ hx ↦ by rw [hx, norm_zero, sq, mul_zero, Pi.zero_apply]),
      add_zero, integral_biUnion_finset Finset.univ (fun i _ ↦ hS_meas i) hS_disj
        (fun i _ ↦ hv_int.mono_set Set.inter_subset_right)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hS_eq i, dirichletIntegral_def]
    exact setIntegral_congr_fun (hS_meas i) fun x hx ↦ by rw [h_grad_v_on i x hx.1]
  have hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (puncturedDomain D z r) volume :=
    (hpair.isAdmissibleFunc_potentialFun hz).integrableOn_norm_gradient_sq_puncturedDomain hn hr.1
  have hW_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient W x‖ ^ 2)
      (puncturedDomain D z r) volume := by
    rw [IntegrableOn, ← restrict_closedPuncturedDomain_eq hn]
    exact (Lp.memLp (TauCeti.W1p.gradient W)).norm.integrable_sq
  have hdiff_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient W x - ∇ u x‖ ^ 2)
      (puncturedDomain D z r) volume := by
    have hmeas_g : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient W x)
        (volume.restrict (puncturedDomain D z r)) :=
      (TauCeti.measurable_gradient v).aestronglyMeasurable.congr hW_grad_Dr.symm
    have hmeas_diff : AEStronglyMeasurable
        (fun x ↦ ‖TauCeti.W1p.gradient W x - ∇ u x‖ ^ 2)
        (volume.restrict (puncturedDomain D z r)) :=
      ((hmeas_g.sub (TauCeti.measurable_gradient u).aestronglyMeasurable).norm.pow 2)
    refine ((hW_int.const_mul 2).add (hu_int.const_mul 2)).mono' hmeas_diff
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    have htri : ‖TauCeti.W1p.gradient W x - ∇ u x‖ ≤ ‖TauCeti.W1p.gradient W x‖ + ‖∇ u x‖ :=
      norm_sub_le _ _
    nlinarith [sq_nonneg (‖TauCeti.W1p.gradient W x‖ - ‖∇ u x‖),
      norm_nonneg (TauCeti.W1p.gradient W x - ∇ u x)]
  have heq2 : ∑ i : Fin p, dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r) ≤
      ∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient W x - ∇ u x‖ ^ 2 := by
    have hmono := setIntegral_mono_set hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ae_of_all _ (show ∀ x, x ∈ ⋃ i ∈ (Finset.univ : Finset (Fin p)), S i →
        x ∈ puncturedDomain D z r from hunion_eq ▸ Set.subset_union_left))
    rw [integral_biUnion_finset Finset.univ (fun i _ ↦ hS_meas i) hS_disj
      (fun i _ ↦ hdiff_int.mono_set Set.inter_subset_right)] at hmono
    refine le_trans ?_ hmono
    refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
    rw [← hS_eq i, dirichletIntegral_def]
    refine integral_congr_ae ?_
    have hsub_Si : S i ⊆ D := fun _ hx ↦ hsub_D i hx.1
    have hsub_Dr : S i ⊆ puncturedDomain D z r := Set.inter_subset_right
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Dr hW_grad_Dr,
      ae_restrict_of_ae_restrict_of_subset hsub_Si (ae_differentiableAt_potentialFun hpair hz),
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left
        (ae_differentiableAt_potentialFun (hpair_sub i) (hz_sub i)),
      ae_restrict_mem (hS_meas i)] with x hWg hdu hdui hxSi
    rw [TauCeti.gradient_sub hdu hdui, hWg, h_grad_v_on i x hxSi.1, norm_sub_rev]
  exact ⟨heq1, heq2⟩

/-- **Sharp Theorem 2.3**: superadditivity of generalized reduced moduli for pairwise disjoint
subdomains under the sharp boundary matching conditions, with explicit energy remainder. -/
theorem reducedModulus_subdomains_le {n m p : ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    {nSub : Fin p → ℕ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hcond1 : ∀ i : Fin p, frontier (Dsub i) ∩ closure (D \ Dsub i) ⊆ Γsub i)
    (hcond2 : ∀ i : Fin p, Γ ∩ frontier (Dsub i) ⊆ Γsub i)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j) :
    (∀ i : Fin p, IntegrableOn
      (fun x ↦ ‖∇ (potentialFun D Γ z δ -
        potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)) x‖ ^ 2)
      (Dsub i) volume) ∧
    (∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i) +
      ∑ i : Fin p, dirichletIntegral
        (potentialFun D Γ z δ - potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)) (Dsub i) ≤
      reducedModulus D Γ z δ) ∧
    (∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i) ≤
      reducedModulus D Γ z δ) := by
  classical
  let u := potentialFun D Γ z δ
  let uSub : Fin p → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  let v := piecewisePotentialFun Dsub Γsub zSub δSub
  let b : Fin m → ℝ := fun k ↦ expansionConst (Dsub (e.symm k).1) (Γsub (e.symm k).1)
    (zSub (e.symm k).1) (δSub (e.symm k).1) (e.symm k).2
  have hv_adm := isAdmissibleFunc_piecewisePotentialFun hpair hpair_sub hsub_D hdisj
    hcond1 hcond2 hz_sub e hz_eq hδ_eq
  let W : ∀ r : ℝ, TauCeti.W1p volume
      ⟨closedPuncturedDomain D z r,
        isOpen_closedPuncturedDomain hpair.isBoundedDomain.isOpen z r⟩ 2 :=
    fun r ↦ if hr : 0 < r then Classical.choose (hv_adm.exists_w1p_away hr) else 0
  have hW_val : ∀ r > 0, TauCeti.W1p.value (W r) =ᵐ[
      volume.restrict (closedPuncturedDomain D z r)] v := fun r hr ↦ by
    simp only [W, hr, ↓reduceDIte]; exact (Classical.choose_spec (hv_adm.exists_w1p_away hr)).1
  have hW_grad : ∀ r > 0, TauCeti.W1p.gradient (W r) =ᵐ[
      volume.restrict (closedPuncturedDomain D z r)] ∇ v := fun r hr ↦ by
    simp only [W, hr, ↓reduceDIte]; exact (Classical.choose_spec (hv_adm.exists_w1p_away hr)).2
  have hweak := tendsto_setIntegral_norm_w1pGradient_sub_potentialFun hpair hz
    hv_adm.continuousOn hv_adm.eq_zero_on hv_adm.tendsto_sub W hW_val
  have hlim_u := tendsto_dirichletIntegral_potentialFun hpair hz
  have hlim_sub := tendsto_sum_dirichletIntegral_subdomains hpair_sub hz_sub e hδ_eq
  let M := reducedModulus D Γ z δ
  let Msub := ∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i)
  have hM_eq : ∑ k : Fin m, δ k * expansionConst D Γ z δ k = M :=
    reducedModulus_eq_sum_mul_expansionConst.symm
  have hMsub_eq : ∑ k : Fin m, δ k * b k = Msub := by
    rw [sum_mul_sigma_eq b (fun i j ↦ expansionConst (Dsub i) (Γsub i) (zSub i) (δSub i) j)
      e hδ_eq (fun i j ↦ by dsimp only [b]; rw [e.symm_apply_apply])]
    exact Finset.sum_congr rfl fun i _ ↦ reducedModulus_eq_sum_mul_expansionConst.symm
  have hcross : ∑ k : Fin m, δ k * (b k - expansionConst D Γ z δ k) = Msub - M := by
    simp only [mul_sub, Finset.sum_sub_distrib, hMsub_eq, hM_eq]
  let err : ℝ → ℝ := fun r ↦
    ((∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x - ∇ u x‖ ^ 2) -
      ((∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x‖ ^ 2) -
        dirichletIntegral u (puncturedDomain D z r) - 2 * (Msub - M))) +
    ((∑ i : Fin p, dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
      ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) + Msub)) -
    (dirichletIntegral u (puncturedDomain D z r) -
      ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) + M))
  have herr : Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have herr_raw := (hweak.add hlim_sub).sub hlim_u
    rw [add_zero, sub_zero] at herr_raw
    refine herr_raw.congr fun r ↦ ?_
    dsimp only [err]
    rw [hcross, hM_eq]
  obtain ⟨r_sep, hr_sep, hball⟩ := exists_closedBall_subset_subdomain hpair_sub hz_sub
  have hle : ∀ r ∈ Set.Ioo (0 : ℝ) r_sep,
      ∑ i : Fin p, dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r) ≤
        (M - Msub) + err r := fun r hr ↦ by
    obtain ⟨heq1, heq2⟩ := piecewise_w1p_energy_relations hpair hz hpair_sub hsub_D hdisj
      hcond1 hz_sub e hz_eq hball hr (W r) (hW_grad r hr.1)
    have h_id : (M - Msub) + err r =
        ∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x - ∇ u x‖ ^ 2 := by
      dsimp only [err]; rw [heq1]; ring
    linarith [heq2]
  have hint : ∀ (i : Fin p) {r : ℝ}, 0 < r → IntegrableOn
      (fun x ↦ ‖∇ (u - uSub i) x‖ ^ 2) (puncturedDomain (Dsub i) (zSub i) r) volume :=
    fun i {r} hr ↦
      integrableOn_norm_gradient_sub_puncturedDomain hpair hz hpair_sub hsub_D hdisj
        hz_sub e hz_eq hr_sep hball i hr
  obtain ⟨h_int, h_dir⟩ :=
    integrableOn_dirichlet_sum_le_of_eventually_le hint hr_sep hle herr
  have h_nonneg : 0 ≤ ∑ i : Fin p, dirichletIntegral (u - uSub i) (Dsub i) :=
    Finset.sum_nonneg fun i _ ↦ dirichletIntegral_nonneg _ _
  exact ⟨h_int, by linarith, by linarith⟩

private lemma isAdmissibleFunc_potentialFun_subdomain {n m p : ℕ} {nSub : Fin p → ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hΓ_sub : ∀ i : Fin p, Γsub i ⊆ Γ)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j)
    (i : Fin p) :
    IsAdmissibleFunc (Dsub i) (Γsub i) (zSub i) (δSub i)
      (fun j ↦ expansionConst D Γ z δ (e ⟨i, j⟩)) (potentialFun D Γ z δ) := by
  have hu_adm := hpair.isAdmissibleFunc_potentialFun hz
  obtain ⟨r_sep, hr_sep, hball⟩ := exists_closedBall_subset_subdomain hpair_sub hz_sub
  refine isAdmissibleFunc_iff.mpr ⟨(hpair_sub i).isBoundedDomain, hu_adm.continuousOn.mono ?_,
    fun x hx ↦ hu_adm.eq_zero_on x (hΓ_sub i hx), fun j ↦ ?_, fun r hr ↦ ?_⟩
  · intro x ⟨hx_cl, hx_nz⟩
    refine ⟨closure_mono (hsub_D i) hx_cl, fun ⟨k, hk⟩ ↦ ?_⟩
    let l := (e.symm k).1
    let j := (e.symm k).2
    have hzk : z k = zSub l j := by simpa [l, j] using hz_eq l j
    rcases eq_or_ne l i with rfl | hli
    · exact hx_nz ⟨j, hzk.symm.trans hk⟩
    · have hx_in : x ∈ Dsub l := by rw [← hk, hzk]; exact (hz_sub l).mem j
      exact Set.disjoint_left.mp
        ((hdisj hli).closure_right (hpair_sub l).isBoundedDomain.isOpen) hx_in hx_cl
  · have ht := hpair.tendsto_potentialFun_sub hz (e ⟨i, j⟩)
    rwa [hz_eq i j, hδ_eq i j] at ht
  · obtain ⟨W₀, hW₀_val, hW₀_grad⟩ := hu_adm.exists_w1p_away (lt_min hr hr_sep)
    let Ω_ir : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain (Dsub i) (zSub i) r,
        isOpen_closedPuncturedDomain (hpair_sub i).isBoundedDomain.isOpen (zSub i) r⟩
    let Ω' : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨closedPuncturedDomain D z (min r r_sep),
        isOpen_closedPuncturedDomain hpair.isBoundedDomain.isOpen z (min r r_sep)⟩
    have hle : Ω_ir ≤ Ω' :=
      closedPuncturedDomain_subdomain_subset hsub_D hdisj e hz_eq hball i
    refine ⟨TauCeti.W1p.restrictL hle W₀, ?_, ?_⟩
    · exact (TauCeti.W1p.value_restrictL_ae hle W₀).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle) hW₀_val)
    · exact (TauCeti.W1p.gradient_restrictL_ae hle W₀).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle) hW₀_grad)

/-- **Theorem 2.4**: subadditivity of generalized reduced moduli when $\Gamma_i \subseteq \Gamma$,
with explicit Dirichlet energy remainder. -/
theorem sum_reducedModulus_ge_add_dirichletIntegral {n m p : ℕ}
    {D Γ : Set (EuclideanSpace ℝ (Fin n))}
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    {nSub : Fin p → ℕ}
    {Dsub Γsub : Fin p → Set (EuclideanSpace ℝ (Fin n))}
    {zSub : ∀ i : Fin p, Fin (nSub i) → EuclideanSpace ℝ (Fin n)}
    {δSub : ∀ i : Fin p, Fin (nSub i) → ℝ}
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hpair_sub : ∀ i : Fin p, IsWeakRobinPair (Dsub i) (Γsub i))
    (hsub_D : ∀ i : Fin p, Dsub i ⊆ D)
    (hdisj : Pairwise fun i j ↦ Disjoint (Dsub i) (Dsub j))
    (hΓ_sub : ∀ i : Fin p, Γsub i ⊆ Γ)
    (hz_sub : ∀ i : Fin p, IsValidPoleConfig (Dsub i) (Γsub i) (zSub i) (δSub i))
    (e : (Σ i : Fin p, Fin (nSub i)) ≃ Fin m)
    (hz_eq : ∀ i j, z (e ⟨i, j⟩) = zSub i j)
    (hδ_eq : ∀ i j, δ (e ⟨i, j⟩) = δSub i j) :
    (∀ i : Fin p, IntegrableOn
      (fun x ↦ ‖∇ (potentialFun D Γ z δ -
        potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)) x‖ ^ 2)
      (Dsub i) volume) ∧
    (reducedModulus D Γ z δ +
      ∑ i : Fin p, dirichletIntegral
        (potentialFun D Γ z δ - potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)) (Dsub i) ≤
      ∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i)) ∧
    (reducedModulus D Γ z δ ≤
      ∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i)) := by
  let u := potentialFun D Γ z δ
  let uSub : Fin p → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ potentialFun (Dsub i) (Γsub i) (zSub i) (δSub i)
  let bSub : ∀ i : Fin p, Fin (nSub i) → ℝ := fun i j ↦ expansionConst D Γ z δ (e ⟨i, j⟩)
  have hu_adm_sub : ∀ i : Fin p,
      IsAdmissibleFunc (Dsub i) (Γsub i) (zSub i) (δSub i) (bSub i) u := fun i ↦
    isAdmissibleFunc_potentialFun_subdomain hpair hz hpair_sub hsub_D hdisj hΓ_sub
      hz_sub e hz_eq hδ_eq i
  have hdiff_sub : ∀ i : Fin p, Tendsto (fun r ↦
      dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r) -
        (dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r) -
          dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r) -
          2 * ∑ j : Fin (nSub i), δSub i j *
            (bSub i j - expansionConst (Dsub i) (Γsub i) (zSub i) (δSub i) j)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun i ↦
    tendsto_dirichletIntegral_sub_potentialFun (hpair_sub i) (hz_sub i) (hu_adm_sub i)
      (ae_restrict_of_ae_restrict_of_subset (hsub_D i)
        (ae_differentiableAt_potentialFun hpair hz))
  have hdiff_sum := tendsto_finsetSum Finset.univ fun i _ ↦ hdiff_sub i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_zero] at hdiff_sum
  have hlim_u := tendsto_dirichletIntegral_potentialFun hpair hz
  have hlim_sub := tendsto_sum_dirichletIntegral_subdomains hpair_sub hz_sub e hδ_eq
  let M := reducedModulus D Γ z δ
  let Msub := ∑ i : Fin p, reducedModulus (Dsub i) (Γsub i) (zSub i) (δSub i)
  have hM_eq : ∑ i : Fin p, ∑ j : Fin (nSub i), δSub i j * bSub i j = M := by
    rw [← sum_mul_sigma_eq (expansionConst D Γ z δ) bSub e hδ_eq (fun _ _ ↦ rfl)]
    exact reducedModulus_eq_sum_mul_expansionConst.symm
  have hMsub_eq :
      ∑ i : Fin p, ∑ j : Fin (nSub i),
        δSub i j * expansionConst (Dsub i) (Γsub i) (zSub i) (δSub i) j = Msub :=
    Finset.sum_congr rfl fun i _ ↦ reducedModulus_eq_sum_mul_expansionConst.symm
  have hcross :
      2 * ∑ i : Fin p, ∑ j : Fin (nSub i), δSub i j *
        (bSub i j - expansionConst (Dsub i) (Γsub i) (zSub i) (δSub i) j) =
      2 * (M - Msub) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hM_eq, hMsub_eq]
  have hsum_eq : ∀ r : ℝ,
      ∑ i : Fin p, (dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r) -
        dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r) -
        2 * ∑ j : Fin (nSub i), δSub i j *
          (bSub i j - expansionConst (Dsub i) (Γsub i) (zSub i) (δSub i) j)) =
      (∑ i : Fin p, dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r)) -
        (∑ i : Fin p, dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
        2 * (M - Msub) := fun r ↦ by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcross]
  let err : ℝ → ℝ := fun r ↦
    ((∑ i : Fin p, dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
      ((∑ i : Fin p, dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r)) -
        (∑ i : Fin p, dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
        2 * (M - Msub))) +
    (dirichletIntegral u (puncturedDomain D z r) -
      ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) + M)) -
    ((∑ i : Fin p, dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
      ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) + Msub))
  have herr : Tendsto err (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hdiff_sum' : Tendsto (fun r ↦
        (∑ i : Fin p, dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
          ((∑ i : Fin p, dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r)) -
            (∑ i : Fin p, dirichletIntegral (uSub i) (puncturedDomain (Dsub i) (zSub i) r)) -
            2 * (M - Msub))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine hdiff_sum.congr fun r ↦ ?_
      rw [Finset.sum_sub_distrib, hsum_eq r]
    have herr_raw := (hdiff_sum'.add hlim_u).sub hlim_sub
    rw [add_zero, sub_zero] at herr_raw
    refine herr_raw.congr fun r ↦ ?_
    dsimp only [err]
    rw [← reducedModulus_eq_sum_mul_expansionConst]
  obtain ⟨r_sep, hr_sep, hball⟩ := exists_closedBall_subset_subdomain hpair_sub hz_sub
  have hle : ∀ r ∈ Set.Ioo (0 : ℝ) r_sep,
      ∑ i : Fin p, dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r) ≤
        (Msub - M) + err r := fun r hr ↦ by
    let S : Fin p → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ Dsub i ∩ puncturedDomain D z r
    have hS_eq : ∀ i, S i = puncturedDomain (Dsub i) (zSub i) r := fun i ↦
      inter_puncturedDomain_eq_of_lt hsub_D hdisj e hz_eq hball hr.2 i
    have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ by
      rw [hS_eq i, puncturedDomain_def]
      exact (hpair_sub i).isBoundedDomain.isOpen.measurableSet.diff
        (MeasurableSet.iUnion fun _ : Fin (nSub i) ↦ Metric.isOpen_ball.measurableSet)
    have hS_disj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint S :=
      fun i _ j _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hu_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (puncturedDomain D z r) volume :=
      (hpair.isAdmissibleFunc_potentialFun hz).integrableOn_norm_gradient_sq_puncturedDomain
        (by have := hpair.dim_ge_three; omega) hr.1
    have hsum_le_Dr :
        ∑ i : Fin p, dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r) ≤
          dirichletIntegral u (puncturedDomain D z r) := by
      simp_rw [← hS_eq]
      rw [← dirichletIntegral_biUnion_finset Finset.univ u (fun i _ ↦ hS_meas i) hS_disj
        (fun i _ ↦ hu_int.mono_set Set.inter_subset_right)]
      exact dirichletIntegral_mono_set
        (Set.iUnion₂_subset fun i _ ↦ Set.inter_subset_right) hu_int
    have h_id : (Msub - M) + err r =
        (∑ i : Fin p, dirichletIntegral (u - uSub i) (puncturedDomain (Dsub i) (zSub i) r)) +
        (dirichletIntegral u (puncturedDomain D z r) -
          ∑ i : Fin p, dirichletIntegral u (puncturedDomain (Dsub i) (zSub i) r)) := by
      dsimp only [err]; ring
    linarith [hsum_le_Dr]
  have hint : ∀ (i : Fin p) {r : ℝ}, 0 < r → IntegrableOn
      (fun x ↦ ‖∇ (u - uSub i) x‖ ^ 2) (puncturedDomain (Dsub i) (zSub i) r) volume :=
    fun i {r} hr ↦
      integrableOn_norm_gradient_sub_puncturedDomain hpair hz hpair_sub hsub_D hdisj
        hz_sub e hz_eq hr_sep hball i hr
  obtain ⟨h_int, h_dir⟩ :=
    integrableOn_dirichlet_sum_le_of_eventually_le hint hr_sep hle herr
  have h_nonneg : 0 ≤ ∑ i : Fin p, dirichletIntegral (u - uSub i) (Dsub i) :=
    Finset.sum_nonneg fun i _ ↦ dirichletIntegral_nonneg _ _
  exact ⟨h_int, by linarith, by linarith⟩

end CompositionPrinciples

end Papers.arxiv_1511_01662

end
