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

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Uniqueness, Witness Independence, and Sign Negativity of Robin Functions

This module proves uniqueness of weak Robin functions (exact when $\Gamma \ne \emptyset$ and up
to an additive constant when $\Gamma = \emptyset$), witness independence of multipole potential
functions and reduced moduli, and strict negativity of the regular constant when $\Gamma =
\partial D$ in dimension $n \ge 3$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.IsRobinFunction.eq_of_nonempty`,
  `Papers.arxiv_1511_01662.IsRobinFunction.exists_const_of_empty`: uniqueness of weak Robin
  functions.
* `Papers.arxiv_1511_01662.potentialFunWith_eq_potentialFun`,
  `Papers.arxiv_1511_01662.gradient_potentialFunWith_eqOn`,
  `Papers.arxiv_1511_01662.reducedModulusWith_eq_reducedModulus`: witness independence of
  multipole potentials and reduced moduli.
* `Papers.arxiv_1511_01662.IsRobinFunction.neg_of_frontier`,
  `Papers.arxiv_1511_01662.IsWeakRobinPair.isAdmissiblePair_frontier`,
  `Papers.arxiv_1511_01662.IsWeakRobinPair.harmonicRadius_pos`: negativity of the Robin
  constant and strict positivity of the harmonic radius for $\Gamma = \partial D$.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

section Uniqueness

variable {n m : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}

private lemma nontrivial_of_three_le' (hn : 3 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma harmonicAt_congr_nhds_u {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : HarmonicAt f₁ x) (heq : f₁ =ᶠ[𝓝 x] f₂) :
    HarmonicAt f₂ x :=
  ⟨h.1.congr_of_eventuallyEq heq.symm,
    (h.2.and (laplacian_congr_nhds heq)).mono fun _ ⟨hy₁, hy₂⟩ ↦ hy₂ ▸ hy₁⟩

private lemma notMem_frontier_of_mem_isOpen {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s) : x ∉ frontier s :=
  fun hfr ↦ hfr.2 (hs.interior_eq.symm ▸ hx)

private lemma continuousOn_closure_eq_const {X : Type*} [TopologicalSpace X]
    {s : Set X} {u : X → ℝ} (hcont : ContinuousOn u (closure s)) {d : ℝ}
    (hd : ∀ x ∈ s, u x = d) : ∀ x ∈ closure s, u x = d := by
  intro x hx
  have : Filter.NeBot (nhdsWithin x s) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht1 : Filter.Tendsto u (nhdsWithin x s) (nhds (u x)) :=
    (hcont x hx).mono_left (nhdsWithin_mono x subset_closure)
  have ht2 : Filter.Tendsto u (nhdsWithin x s) (nhds d) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hd y hy).symm)
  exact tendsto_nhds_unique ht1 ht2

private lemma isRobinFunction_diff_harmonic_continuous (hn : 3 ≤ n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D Γ z₀ g₁ c₁) (h₂ : IsRobinFunction D Γ z₀ g₂ c₂) :
    let u := Function.update (g₁ - g₂) z₀ (c₁ - c₂)
    HarmonicOnNhd u D ∧ ContinuousOn u (closure D) ∧
      MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) D MeasureTheory.volume := by
  have hD := h₁.isBoundedDomain
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp hD.isOpen z₀ h₁.mem
  let u := Function.update (g₁ - g₂) z₀ (c₁ - c₂)
  have hharm_punct : HarmonicOnNhd (g₁ - g₂) (D \ {z₀}) := fun x hx ↦
    (h₁.harmonicOnNhd x hx).sub (h₂.harmonicOnNhd x hx)
  have htend : Filter.Tendsto (g₁ - g₂) (nhdsWithin z₀ {z₀}ᶜ) (nhds (c₁ - c₂)) := by
    refine (h₁.tendsto_sub.sub h₂.tendsto_sub).congr fun x ↦ ?_
    rw [Pi.sub_apply]; ring
  have hharm_ball : HarmonicOnNhd u (Metric.ball z₀ R) :=
    harmonicOnNhd_of_tendsto_nhdsWithin hn hR
      (hharm_punct.mono fun x hx ↦ ⟨hball_sub hx.1, hx.2⟩) htend
  have hharm_D : HarmonicOnNhd u D := fun x hx ↦ by
    rcases eq_or_ne x z₀ with hx0 | hxne
    · subst hx0; exact hharm_ball x (Metric.mem_ball_self hR)
    · exact harmonicAt_congr_nhds_u (hharm_punct x ⟨hx, hxne⟩)
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hxne)
          fun y hy ↦ (Function.update_of_ne hy (c₁ - c₂) (g₁ - g₂)).symm)
  have hcont_D : ContinuousOn u (closure D) := fun x hx ↦ by
    rcases eq_or_ne x z₀ with hx0 | hxne
    · subst hx0; exact (hharm_D x h₁.mem).1.continuousAt.continuousWithinAt
    · have hcont_sub := (h₁.continuousOn.sub h₂.continuousOn) x ⟨hx, hxne⟩
      have hsub_nhds : closure D \ {z₀} ∈ nhdsWithin x (closure D) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxne)) self_mem_nhdsWithin)
          fun y hy ↦ ⟨hy.2, hy.1⟩
      have heq_nhds : u =ᶠ[nhdsWithin x (closure D)] g₁ - g₂ :=
        Filter.eventually_of_mem hsub_nhds fun y hy ↦
          Function.update_of_ne hy.2 (c₁ - c₂) (g₁ - g₂)
      exact (hcont_sub.mono_of_mem_nhdsWithin hsub_nhds).congr_of_eventuallyEq heq_nhds
        (Function.update_of_ne hxne (c₁ - c₂) (g₁ - g₂))
  have hint_out : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2)
      (D \ Metric.ball z₀ (R / 2)) MeasureTheory.volume := by
    have hgrad_eq : ∀ x ∈ D \ Metric.ball z₀ (R / 2), ∇ u x = ∇ g₁ x - ∇ g₂ x := fun x hx ↦ by
      have hxne : x ≠ z₀ := fun h ↦ hx.2 (h ▸ Metric.mem_ball_self (half_pos hR))
      have hd₁ := (h₁.harmonicOnNhd x ⟨hx.1, hxne⟩).1.differentiableAt (by norm_num)
      have hd₂ := (h₂.harmonicOnNhd x ⟨hx.1, hxne⟩).1.differentiableAt (by norm_num)
      have heq : u =ᶠ[𝓝 x] g₁ - g₂ := Filter.eventually_of_mem (isOpen_ne.mem_nhds hxne)
        fun y hy ↦ Function.update_of_ne hy (c₁ - c₂) (g₁ - g₂)
      simp only [gradient, heq.fderiv_eq]
      rw [Pi.sub_def, fderiv_fun_sub hd₁ hd₂, map_sub]
    have hsq_le : ∀ x ∈ D \ Metric.ball z₀ (R / 2),
        ‖∇ u x‖ ^ 2 ≤ 2 * ‖∇ g₁ x‖ ^ 2 + 2 * ‖∇ g₂ x‖ ^ 2 := fun x hx ↦ by
      rw [hgrad_eq x hx]
      have htri : ‖∇ g₁ x - ∇ g₂ x‖ ≤ ‖∇ g₁ x‖ + ‖∇ g₂ x‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖∇ g₁ x‖ - ‖∇ g₂ x‖), norm_nonneg (∇ g₁ x - ∇ g₂ x)]
    have hdom := ((h₁.integrableOn_norm_gradient_sq_sdiff_ball (half_pos hR)).const_mul 2).add
      ((h₂.integrableOn_norm_gradient_sq_sdiff_ball (half_pos hR)).const_mul 2)
    refine hdom.mono' ((TauCeti.measurable_gradient u).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet)]
      with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq_le x hx
  have hint_in : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (Metric.ball z₀ (R / 2))
      MeasureTheory.volume := by
    have hgrad_cont : ContinuousOn (fun x ↦ ‖∇ u x‖ ^ 2) (Metric.closedBall z₀ (R / 2)) := by
      have hc : ContinuousOn (∇ u) D := fun x hx ↦
        ((hharm_D x hx).1.gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt
      exact (hc.mono ((Metric.closedBall_subset_ball (half_lt_self hR)).trans hball_sub)).norm.pow 2
    exact (hgrad_cont.integrableOn_compact (isCompact_closedBall z₀ (R / 2))).mono_set
      Metric.ball_subset_closedBall
  have hint_D : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) D MeasureTheory.volume := by
    have hsub : D ⊆ (D \ Metric.ball z₀ (R / 2)) ∪ Metric.ball z₀ (R / 2) := fun x hx ↦ by
      by_cases hb : x ∈ Metric.ball z₀ (R / 2) <;> [exact Or.inr hb; exact Or.inl ⟨hx, hb⟩]
    exact (hint_out.union hint_in).mono_set hsub
  exact ⟨hharm_D, hcont_D, hint_D⟩

private lemma integrableOn_inner_gradient_w1p {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hg : IsRobinFunction D Γ z₀ g c) {r : ℝ} (hr : 0 < r)
    (φ : TauCeti.W1p MeasureTheory.volume ⟨D, hg.isBoundedDomain.isOpen⟩ 2) :
    MeasureTheory.IntegrableOn (fun z ↦ ⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ)
      (D \ Metric.ball z₀ r) MeasureTheory.volume := by
  have hint_1 := hg.integrableOn_norm_gradient_sq_sdiff_ball hr
  have hint_2 : MeasureTheory.IntegrableOn (fun z ↦ ‖TauCeti.W1p.gradient φ z‖ ^ 2)
      (D \ Metric.ball z₀ r) MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.mono_set
      (MeasureTheory.Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq sdiff_subset
  refine ((hint_1.add hint_2).div_const 2).mono'
    (continuous_inner.measurable.comp ((TauCeti.measurable_gradient g).prodMk
      (MeasureTheory.Lp.stronglyMeasurable _).measurable)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪∇ g z, TauCeti.W1p.gradient φ z⟫_ℝ|
      ≤ ‖∇ g z‖ * ‖TauCeti.W1p.gradient φ z‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖∇ g z‖ ^ 2 + ‖TauCeti.W1p.gradient φ z‖ ^ 2) / 2 := by
        linarith [sq_nonneg (‖∇ g z‖ - ‖TauCeti.W1p.gradient φ z‖)]

private lemma radial_cutoff_w1p_energy_zero
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D Γ z₀ g₁ c₁) (h₂ : IsRobinFunction D Γ z₀ g₂ c₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_eq : ∀ z ≠ z₀, u z = g₁ z - g₂ z)
    {r : ℝ} (hr : 0 < r)
    (φ_r : TauCeti.W1p MeasureTheory.volume ⟨D, h₁.isBoundedDomain.isOpen⟩ 2)
    {φ₀_r : EuclideanSpace ℝ (Fin n) → ℝ} (hφ₀_cont : ContinuousOn φ₀_r (closure D))
    (hφ_r_val : TauCeti.W1p.value φ_r =ᵐ[MeasureTheory.volume.restrict D] φ₀_r)
    (hφ₀_pole : ∀ z ∈ Metric.closedBall z₀ r, φ₀_r z = 0)
    (hφ₀_dir : ∀ z ∈ Γ, u z = 0 → φ₀_r z = 0) :
    ∫ z in D \ Metric.ball z₀ r, ⟪∇ u z, TauCeti.W1p.gradient φ_r z⟫_ℝ = 0 := by
  have hD := h₁.isBoundedDomain
  have hgrad_u : ∀ z ∈ D \ Metric.ball z₀ r, ∇ u z = ∇ g₁ z - ∇ g₂ z := fun z hz ↦ by
    have hzne : z ≠ z₀ := fun h ↦ hz.2 (h ▸ Metric.mem_ball_self hr)
    have hd₁ := (h₁.harmonicOnNhd z ⟨hz.1, hzne⟩).1.differentiableAt (by norm_num)
    have hd₂ := (h₂.harmonicOnNhd z ⟨hz.1, hzne⟩).1.differentiableAt (by norm_num)
    have heq : u =ᶠ[𝓝 z] fun y ↦ g₁ y - g₂ y := Filter.eventually_of_mem (isOpen_ne.mem_nhds hzne)
      fun y hy ↦ hu_eq y hy
    simp only [gradient, heq.fderiv_eq]
    rw [fderiv_fun_sub hd₁ hd₂, map_sub]
  have hsub_meas : MeasurableSet (D \ Metric.ball z₀ r) :=
    hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet
  have heq_int : ∫ z in D \ Metric.ball z₀ r, ⟪∇ u z, TauCeti.W1p.gradient φ_r z⟫_ℝ =
      (∫ z in D \ Metric.ball z₀ r, ⟪∇ g₁ z, TauCeti.W1p.gradient φ_r z⟫_ℝ) -
        ∫ z in D \ Metric.ball z₀ r, ⟪∇ g₂ z, TauCeti.W1p.gradient φ_r z⟫_ℝ := by
    rw [← MeasureTheory.integral_sub
      (integrableOn_inner_gradient_w1p h₁ hr φ_r)
      (integrableOn_inner_gradient_w1p h₂ hr φ_r)]
    refine MeasureTheory.setIntegral_congr_fun hsub_meas fun z hz ↦ ?_
    rw [hgrad_u z hz, inner_sub_left]
  rw [heq_int]
  rcases Γ.eq_empty_or_nonempty with rfl | hΓne
  · rw [h₁.integral_inner_gradient_eq_of_empty rfl hr φ_r hφ₀_cont hφ_r_val hφ₀_pole,
      h₂.integral_inner_gradient_eq_of_empty rfl hr φ_r hφ₀_cont hφ_r_val hφ₀_pole, sub_self]
  · have hdir : ∀ z ∈ Γ, φ₀_r z = 0 := fun z hz ↦ by
      have hzne : z ≠ z₀ := fun h ↦
        notMem_frontier_of_mem_isOpen hD.isOpen (h ▸ h₁.mem) (h₁.subset_frontier hz)
      exact hφ₀_dir z hz (by rw [hu_eq z hzne, h₁.eq_zero_on z hz, h₂.eq_zero_on z hz, sub_self])
    rw [h₁.integral_inner_gradient_eq_zero hΓne hr φ_r hφ₀_cont hφ_r_val hdir hφ₀_pole,
      h₂.integral_inner_gradient_eq_zero hΓne hr φ_r hφ₀_cont hφ_r_val hdir hφ₀_pole, sub_self]

private lemma radial_cutoff_congr_zero
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D Γ z₀ g₁ c₁) (h₂ : IsRobinFunction D Γ z₀ g₂ c₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_eq : ∀ z ≠ z₀, u z = g₁ z - g₂ z)
    (hcont_D : ContinuousOn u (closure D))
    {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_one : ∀ x ∈ Metric.closedBall z₀ r, ψ x = 1)
    (hχ_bdd : ∀ x ∈ D, |1 - ψ x| ≤ M) (hgrad_bdd : ∀ x ∈ D, ‖∇ (fun y ↦ 1 - ψ y) x‖ ≤ M)
    (φ : TauCeti.W1p MeasureTheory.volume ⟨D, h₁.isBoundedDomain.isOpen⟩ 2)
    (hφ_val : TauCeti.W1p.value φ =ᵐ[MeasureTheory.volume.restrict D] u)
    (hφ_grad : TauCeti.W1p.gradient φ =ᵐ[MeasureTheory.volume.restrict D] ∇ u) :
    ∫ x in D \ Metric.ball z₀ r, ((1 - ψ x) * ‖∇ u x‖ ^ 2 - u x * ⟪∇ u x, ∇ ψ x⟫_ℝ) = 0 := by
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 - ψ x
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.sub hψ_cd
  let φ_r := TauCeti.W1p.contDiffSMul χ hχ_cd hM0 hχ_bdd hgrad_bdd φ
  let φ₀_r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * u x
  have hφ₀_cont : ContinuousOn φ₀_r (closure D) := hχ_cd.continuous.continuousOn.mul hcont_D
  have hφ_r_val : TauCeti.W1p.value φ_r =ᵐ[MeasureTheory.volume.restrict D] φ₀_r := by
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hχ_cd hM0 hχ_bdd hgrad_bdd φ, hφ_val]
      with x hx1 hx2
    rw [hx1, hx2, smul_eq_mul]
  have hφ_r_grad : TauCeti.W1p.gradient φ_r =ᵐ[MeasureTheory.volume.restrict D]
      fun x ↦ χ x • ∇ u x + u x • ∇ χ x := by
    filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hχ_cd hM0 hχ_bdd hgrad_bdd φ,
      hφ_val, hφ_grad] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hφ₀_pole : ∀ x ∈ Metric.closedBall z₀ r, φ₀_r x = 0 := fun x hx ↦ by
    simp [φ₀_r, χ, hψ_one x hx]
  have hgradχ_eq : ∀ x, ∇ χ x = -∇ ψ x := fun x ↦ by
    have hdψ : DifferentiableAt ℝ ψ x := hψ_cd.differentiable (by simp) x
    change (toDual ℝ _).symm (fderiv ℝ (fun y ↦ 1 - ψ y) x) = -((toDual ℝ _).symm (fderiv ℝ ψ x))
    rw [fderiv_fun_sub (differentiableAt_const 1) hdψ, (hasFDerivAt_const (1 : ℝ) x).fderiv,
      zero_sub, map_neg]
  have hdiff_zero := radial_cutoff_w1p_energy_zero h₁ h₂ hu_eq hr φ_r hφ₀_cont hφ_r_val hφ₀_pole
    (fun z _ huz ↦ by simp [φ₀_r, huz])
  have hcongr : ∫ x in D \ Metric.ball z₀ r,
      ((1 - ψ x) * ‖∇ u x‖ ^ 2 - u x * ⟪∇ u x, ∇ ψ x⟫_ℝ) =
      ∫ x in D \ Metric.ball z₀ r, ⟪∇ u x, TauCeti.W1p.gradient φ_r x⟫_ℝ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hφ_r_grad] with x hx
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, hgradχ_eq, inner_neg_right,
      real_inner_self_eq_norm_sq]
    dsimp only [χ]; ring
  exact hcongr.trans hdiff_zero

private lemma exists_radial_cutoff_energy_identity
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D Γ z₀ g₁ c₁) (h₂ : IsRobinFunction D Γ z₀ g₂ c₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_eq : ∀ z ≠ z₀, u z = g₁ z - g₂ z)
    (hharm_D : HarmonicOnNhd u D) (hcont_D : ContinuousOn u (closure D))
    (hint_D : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) D MeasureTheory.volume)
    {C r : ℝ} (hr : 0 < r)
    (hcut : ∀ (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ →
      ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ ∧
        Set.range ψ ⊆ Set.Icc 0 1 ∧ (∀ x ∈ Metric.closedBall c r₁, ψ x = 1) ∧
        tsupport ψ ⊆ Metric.closedBall c r₂ ∧ (∀ x, ‖∇ ψ x‖ ≤ C / (r₂ - r₁)) ∧
        ∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ C / (r₂ - r₁) ^ 2) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall z₀ r, ψ x = 1) ∧
      tsupport ψ ⊆ Metric.closedBall z₀ (2 * r) ∧
      (∀ x, ‖∇ ψ x‖ ≤ C / r) ∧
      ∫ x in D \ Metric.ball z₀ r, ((1 - ψ x) * ‖∇ u x‖ ^ 2 -
        u x * ⟪∇ u x, ∇ ψ x⟫_ℝ) = 0 := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨D, h₁.isBoundedDomain.isOpen⟩
  have hD := h₁.isBoundedDomain
  have hu_memLp : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Ω : Set _)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hcont_D hD.isCompact_closure
      Ω.isOpen.measurableSet subset_closure 2
  have hgrad_memLp : MeasureTheory.MemLp (∇ u) 2 (MeasureTheory.volume.restrict (Ω : Set _)) :=
    (memLp_two_iff_integrable_sq_norm
      (TauCeti.measurable_gradient u).aestronglyMeasurable).mpr hint_D
  have hc1 : ContDiffOn ℝ 1 u Ω := fun x hx ↦ ((hharm_D x hx).1.of_le one_le_two).contDiffWithinAt
  obtain ⟨φ, hφ_val, hφ_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn (Omega := Ω) hc1 hu_memLp hgrad_memLp
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_one, hψ_ts, hψ_grad, -⟩ := hcut z₀ hr.le (lt_two_mul_self hr)
  have hψ_mem : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ hψ_range (Set.mem_range_self x)
  let M : ℝ := max 1 (C / r)
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hχ_bdd : ∀ x ∈ D, |1 - ψ x| ≤ M := fun x _ ↦ by
    have hm := hψ_mem x
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]
    exact (by linarith : 1 - ψ x ≤ 1).trans (le_max_left _ _)
  have hrr : 2 * r - r = r := by ring
  have hψ_grad' : ∀ x, ‖∇ ψ x‖ ≤ C / r := fun x ↦ hrr ▸ hψ_grad x
  have hgrad_bdd : ∀ x ∈ D, ‖∇ (fun y ↦ 1 - ψ y) x‖ ≤ M := fun x _ ↦ by
    have hdψ : DifferentiableAt ℝ ψ x := hψ_cd.differentiable (by simp) x
    have hgrad : ∇ (fun y ↦ 1 - ψ y) x = -∇ ψ x := by
      change (toDual ℝ _).symm (fderiv ℝ (fun y ↦ 1 - ψ y) x) = -((toDual ℝ _).symm (fderiv ℝ ψ x))
      rw [fderiv_fun_sub (differentiableAt_const 1) hdψ, (hasFDerivAt_const (1 : ℝ) x).fderiv,
        zero_sub, map_neg]
    rw [hgrad, norm_neg]
    exact (hψ_grad' x).trans (le_max_right _ _)
  have hint_id := radial_cutoff_congr_zero h₁ h₂ hu_eq hcont_D hr hM0 hψ_cd hψ_one hχ_bdd
    hgrad_bdd φ hφ_val hφ_grad
  exact ⟨ψ, hψ_cd, hψ_mem, hψ_one, hψ_ts, hψ_grad', hint_id⟩

private lemma tendsto_radial_cutoff_main (hn : 3 ≤ n) (hD : IsBoundedDomain D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint_D : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) D MeasureTheory.volume)
    {R : ℝ} (hR : 0 < R)
    {ψ : (r : ℝ) → r ∈ Set.Ioo (0 : ℝ) (R / 4) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cd : ∀ r hr, ContDiff ℝ ∞ (ψ r hr))
    (hψ_mem : ∀ r hr x, 0 ≤ ψ r hr x ∧ ψ r hr x ≤ 1)
    (hψ_ts : ∀ r hr, tsupport (ψ r hr) ⊆ Metric.closedBall z₀ (2 * r)) :
    Filter.Tendsto
      (fun r ↦ ∫ x in D, if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
        (D \ Metric.ball z₀ r).indicator (fun x ↦ (1 - ψ r hr x) * ‖∇ u x‖ ^ 2) x else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in D, ‖∇ u x‖ ^ 2)) := by
  have := nontrivial_of_three_le' hn
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun r x ↦ if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
      (D \ Metric.ball z₀ r).indicator (fun x ↦ (1 - ψ r hr x) * ‖∇ u x‖ ^ 2) x else 0)
    (fun x ↦ ‖∇ u x‖ ^ 2) (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
    hint_D ?_
  · split_ifs with hr
    · have hc : Continuous (fun x ↦ 1 - ψ r hr x) := continuous_const.sub (hψ_cd r hr).continuous
      exact (hc.aestronglyMeasurable.mul
        ((TauCeti.measurable_gradient u).norm.pow_const 2).aestronglyMeasurable).indicator
        (hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet)
    · exact aestronglyMeasurable_zero
  · filter_upwards with x
    split_ifs with hr
    · by_cases hx : x ∈ D \ Metric.ball z₀ r
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg
          (mul_nonneg (sub_nonneg.mpr (hψ_mem r hr x).2) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [(hψ_mem r hr x).1])
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
    · simp
  · have hne_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict D, x ≠ z₀ :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z₀))
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet, hne_ae] with x hxD hxz
    have hdist : 0 < dist x z₀ := dist_pos.mpr hxz
    have hlim_r : 0 < min (dist x z₀ / 3) (R / 4) := lt_min (by positivity) (by positivity)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlim_r] with r hr
    have hrIoo : r ∈ Set.Ioo (0 : ℝ) (R / 4) := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    have h2r : 2 * r < dist x z₀ := by
      have := hr.2.trans_le (min_le_left _ _); linarith
    have hx_in : x ∈ D \ Metric.ball z₀ r := ⟨hxD, by simp [Metric.mem_ball]; linarith⟩
    have hx_out : ψ r hrIoo x = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦
      not_le_of_gt h2r (Metric.mem_closedBall.mp (hψ_ts r hrIoo hts))
    simp [hrIoo, hx_in, hx_out]

private lemma tendsto_radial_cutoff_err (hn : 3 ≤ n) (hD : IsBoundedDomain D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcont_u : ContinuousOn u D) {R Mu Mg C : ℝ}
    (hR : 0 < R) (hMu0 : 0 ≤ Mu) (hMg0 : 0 ≤ Mg) (hC0 : 0 ≤ C)
    (hMu : ∀ x ∈ Metric.closedBall z₀ (R / 2), ‖u x‖ ≤ Mu)
    (hMg : ∀ x ∈ Metric.closedBall z₀ (R / 2), ‖∇ u x‖ ≤ Mg)
    {ψ : (r : ℝ) → r ∈ Set.Ioo (0 : ℝ) (R / 4) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cd : ∀ r hr, ContDiff ℝ ∞ (ψ r hr))
    (hψ_ts : ∀ r hr, tsupport (ψ r hr) ⊆ Metric.closedBall z₀ (2 * r))
    (hψ_grad : ∀ r hr x, ‖∇ (ψ r hr) x‖ ≤ C / r) :
    Filter.Tendsto
      (fun r ↦ ∫ x in D, if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
        (D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ) x else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let V₁ : ℝ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let C_err : ℝ := Mg * Mu * C * 2 ^ n * V₁
  have hpow : Filter.Tendsto (fun r : ℝ ↦ C_err * r ^ (n - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hn1 : (n - 1 : ℕ) ≠ 0 := by omega
    simpa [zero_pow hn1] using ((continuous_pow (n - 1)).tendsto 0 |>.mono_left
      nhdsWithin_le_nhds).const_mul C_err
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [Ioo_mem_nhdsGT (div_pos hR zero_lt_four)] with r hr
  have h2r_le : 2 * r ≤ R / 2 := by linarith [hr.2]
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if h : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
      (D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ (ψ r h) x⟫_ℝ) x else 0
  have hpt : ∀ x, ‖F x‖ ≤
      (Metric.closedBall z₀ (2 * r)).indicator (fun _ ↦ Mg * Mu * (C / r)) x := fun x ↦ by
    dsimp only [F]; simp only [hr, ↓reduceDIte]
    by_cases hx_cb : x ∈ Metric.closedBall z₀ (2 * r)
    · rw [Set.indicator_of_mem hx_cb]
      by_cases hx_in : x ∈ D \ Metric.ball z₀ r
      · rw [Set.indicator_of_mem hx_in, Real.norm_eq_abs, abs_mul]
        have hx_R2 : x ∈ Metric.closedBall z₀ (R / 2) :=
          Metric.closedBall_subset_closedBall h2r_le hx_cb
        have hu_le : |u x| ≤ Mu := Real.norm_eq_abs (u x) ▸ hMu x hx_R2
        have hg_le : ‖∇ u x‖ ≤ Mg := hMg x hx_R2
        have hinn : |⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ| ≤ Mg * (C / r) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hg_le (hψ_grad r hr x) (norm_nonneg _) hMg0)
        exact (mul_le_mul hu_le hinn (abs_nonneg _) hMu0).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hx_in, norm_zero]
        exact mul_nonneg (mul_nonneg hMg0 hMu0) (div_nonneg hC0 hr.1.le)
    · rw [Set.indicator_of_notMem hx_cb]
      by_cases hx_in : x ∈ D \ Metric.ball z₀ r
      · rw [Set.indicator_of_mem hx_in]
        have hgrad0 : ∇ (ψ r hr) x = 0 :=
          TauCeti.gradient_of_notMem_tsupport fun h ↦ hx_cb (hψ_ts r hr h)
        simp [hgrad0]
      · rw [Set.indicator_of_notMem hx_in, norm_zero]
  have hdom_int : MeasureTheory.Integrable
      ((Metric.closedBall z₀ (2 * r)).indicator (fun _ ↦ Mg * Mu * (C / r)))
      MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_closedBall).mpr
      (MeasureTheory.integrableOn_const measure_closedBall_lt_top.ne)
  have hF_meas : AEStronglyMeasurable F (MeasureTheory.volume.restrict D) := by
    have hF_eq : F = (D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ) := by
      ext x; simp [F, hr]
    rw [hF_eq]
    have hgrad_cont : Continuous (∇ (ψ r hr)) :=
      ((hψ_cd r hr).gradient_right (m := 1) (by simp)).continuous
    exact ((hcont_u.aestronglyMeasurable hD.isOpen.measurableSet).mul
      (continuous_inner.measurable.comp ((TauCeti.measurable_gradient u).prodMk
        hgrad_cont.measurable)).aestronglyMeasurable).indicator
      (hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet)
  have hF_int : MeasureTheory.IntegrableOn F D MeasureTheory.volume :=
    hdom_int.integrableOn.mono' hF_meas (ae_of_all _ fun x ↦ hpt x)
  have hle_int := (MeasureTheory.norm_integral_le_integral_norm F).trans
    (MeasureTheory.setIntegral_mono_on hF_int.norm hdom_int.integrableOn
      hD.isOpen.measurableSet fun x _ ↦ hpt x)
  have hle_whole : ∫ x in D, (Metric.closedBall z₀ (2 * r)).indicator
      (fun _ ↦ Mg * Mu * (C / r)) x ≤
      ∫ x, (Metric.closedBall z₀ (2 * r)).indicator (fun _ ↦ Mg * Mu * (C / r)) x :=
    MeasureTheory.setIntegral_le_integral hdom_int
      (ae_of_all _ fun x ↦ Set.indicator_apply_nonneg
        fun _ ↦ mul_nonneg (mul_nonneg hMg0 hMu0) (div_nonneg hC0 hr.1.le))
  refine (hle_int.trans hle_whole).trans_eq ?_
  have h2r0 : 0 ≤ 2 * r := by linarith [hr.1]
  rw [MeasureTheory.integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm,
    Measure.real_def, MeasureTheory.Measure.addHaar_closedBall _ z₀ h2r0, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg h2r0 n), ← Measure.real_def,
    mul_pow, show r ^ n = r * r ^ (n - 1) by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]]
  dsimp only [C_err, V₁]; field_simp [hr.1.ne']

private lemma integrableOn_radial_cutoff_integrands (hD : IsBoundedDomain D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hcont_D : ContinuousOn u (closure D))
    (hint_D : MeasureTheory.IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) D MeasureTheory.volume)
    {r : ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_mem : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ_ts : tsupport ψ ⊆ Metric.closedBall z₀ (2 * r)) :
    MeasureTheory.IntegrableOn
      ((D \ Metric.ball z₀ r).indicator (fun x ↦ (1 - ψ x) * ‖∇ u x‖ ^ 2))
      D MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn
      ((D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ ψ x⟫_ℝ))
      D MeasureTheory.volume := by
  have hmeas_s : MeasurableSet (D \ Metric.ball z₀ r) :=
    hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet
  refine ⟨?_, ?_⟩
  · have h1 : MeasureTheory.IntegrableOn (fun x ↦ (1 - ψ x) * ‖∇ u x‖ ^ 2) D MeasureTheory.volume :=
      hint_D.bdd_mul (continuous_const.sub hψ_cd.continuous).aestronglyMeasurable
        (c := 1) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (hψ_mem x).2)]
          linarith [(hψ_mem x).1])
    exact h1.indicator hmeas_s
  · obtain ⟨Mu, hMu⟩ := hD.isCompact_closure.exists_bound_of_continuousOn hcont_D
    have hgrad_cont : Continuous (∇ ψ) := (hψ_cd.gradient_right (m := 1) (by simp)).continuous
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall z₀ (2 * r)).exists_bound_of_continuousOn
      hgrad_cont.continuousOn
    have hMg_all : ∀ x, ‖∇ ψ x‖ ≤ max Mg 0 := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall z₀ (2 * r)
      · exact (hMg x hx).trans (le_max_left _ _)
      · simp [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hψ_ts h)]
    have hint_2nd : MeasureTheory.IntegrableOn (fun x ↦ ‖u x • ∇ ψ x‖ ^ 2)
        D MeasureTheory.volume := by
      refine (MeasureTheory.integrableOn_const (C := (max Mu 0 * max Mg 0) ^ 2)
          hD.measure_lt_top.ne).mono'
        (((hcont_D.mono subset_closure).aestronglyMeasurable hD.isOpen.measurableSet).smul
          hgrad_cont.aestronglyMeasurable |>.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hxD
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMu x (subset_closure hxD)).trans (le_max_left _ _))
        (hMg_all x) (norm_nonneg _) (le_max_right _ _)
    have hint_prod : MeasureTheory.IntegrableOn (fun x ↦ u x * ⟪∇ u x, ∇ ψ x⟫_ℝ)
        D MeasureTheory.volume := by
      refine ((hint_D.add hint_2nd).div_const 2).mono'
        (((hcont_D.mono subset_closure).aestronglyMeasurable hD.isOpen.measurableSet).mul
          (continuous_inner.measurable.comp ((TauCeti.measurable_gradient u).prodMk
            hgrad_cont.measurable)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |u x * ⟪∇ u x, ∇ ψ x⟫_ℝ|
          = |⟪∇ u x, u x • ∇ ψ x⟫_ℝ| := by rw [inner_smul_right, mul_comm]
        _ ≤ ‖∇ u x‖ * ‖u x • ∇ ψ x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖∇ u x‖ ^ 2 + ‖u x • ∇ ψ x‖ ^ 2) / 2 := by
            linarith [sq_nonneg (‖∇ u x‖ - ‖u x • ∇ ψ x‖)]
    exact hint_prod.indicator hmeas_s

private lemma isRobinFunction_diff_const (hn : 3 ≤ n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D Γ z₀ g₁ c₁) (h₂ : IsRobinFunction D Γ z₀ g₂ c₂) :
    ∃ d : ℝ, (∀ z ∈ closure D \ {z₀}, g₁ z = g₂ z + d) ∧ c₁ = c₂ + d := by
  have := nontrivial_of_three_le' hn
  have hD := h₁.isBoundedDomain
  let u := Function.update (g₁ - g₂) z₀ (c₁ - c₂)
  obtain ⟨hharm_D, hcont_D, hint_D⟩ := isRobinFunction_diff_harmonic_continuous hn h₁ h₂
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp hD.isOpen z₀ h₁.mem
  obtain ⟨C, hC0, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  have hcb_cont : ContinuousOn u (Metric.closedBall z₀ (R / 2)) :=
    hcont_D.mono ((Metric.closedBall_subset_ball (half_lt_self hR)).trans
      (hball_sub.trans subset_closure))
  obtain ⟨Mu, hMu⟩ := (isCompact_closedBall z₀ (R / 2)).exists_bound_of_continuousOn hcb_cont
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu z₀ (Metric.mem_closedBall_self (half_pos hR).le))
  have hgrad_cb : ContinuousOn (∇ u) (Metric.closedBall z₀ (R / 2)) := by
    have hc : ContinuousOn (∇ u) D := fun x hx ↦
      ((hharm_D x hx).1.gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt
    exact hc.mono ((Metric.closedBall_subset_ball (half_lt_self hR)).trans hball_sub)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall z₀ (R / 2)).exists_bound_of_continuousOn hgrad_cb
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg z₀ (Metric.mem_closedBall_self (half_pos hR).le))
  choose ψ hψ_cd hψ_mem hψ_one hψ_ts hψ_grad hψ_eq using fun r (hr : r ∈ Set.Ioo (0 : ℝ) (R / 4)) ↦
    exists_radial_cutoff_energy_identity h₁ h₂
      (fun z hzne ↦ by simp [Function.update_of_ne hzne])
      hharm_D hcont_D hint_D hr.1 hcut
  have htend_main := tendsto_radial_cutoff_main hn hD hint_D hR hψ_cd hψ_mem hψ_ts
  have htend_err := tendsto_radial_cutoff_err hn hD (hcont_D.mono subset_closure) hR
    hMu0 hMg0 hC0 hMu hMg hψ_cd hψ_ts hψ_grad
  have hzero_comb : Filter.Tendsto (fun r ↦ ∫ x in D,
      (if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
        (D \ Metric.ball z₀ r).indicator (fun x ↦ (1 - ψ r hr x) * ‖∇ u x‖ ^ 2) x else 0) -
      (if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
        (D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ) x else 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hR zero_lt_four)] with r hr
    have hmeas_s : MeasurableSet (D \ Metric.ball z₀ r) :=
      hD.isOpen.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hsplit : ∀ x, (if h : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
          (D \ Metric.ball z₀ r).indicator (fun x ↦ (1 - ψ r h x) * ‖∇ u x‖ ^ 2) x else 0) -
        (if h : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
          (D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ (ψ r h) x⟫_ℝ) x else 0) =
        (D \ Metric.ball z₀ r).indicator
          (fun x ↦ (1 - ψ r hr x) * ‖∇ u x‖ ^ 2 - u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ) x := fun x ↦ by
      simp only [hr, ↓reduceDIte]
      by_cases hx : x ∈ D \ Metric.ball z₀ r <;> simp [hx]
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ hsplit)]
    have hset : ∫ x in D, (D \ Metric.ball z₀ r).indicator
        (fun x ↦ (1 - ψ r hr x) * ‖∇ u x‖ ^ 2 - u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ) x =
        ∫ x in D \ Metric.ball z₀ r,
          (1 - ψ r hr x) * ‖∇ u x‖ ^ 2 - u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ := by
      rw [MeasureTheory.setIntegral_indicator hmeas_s, Set.inter_eq_right.mpr sdiff_subset]
    rw [hset, hψ_eq r hr]
  have hint_zero : ∫ x in D, ‖∇ u x‖ ^ 2 = 0 := by
    have hlim_sub := htend_main.sub htend_err
    rw [sub_zero] at hlim_sub
    have hlim_eq : Filter.Tendsto (fun r ↦ ∫ x in D,
        (if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
          (D \ Metric.ball z₀ r).indicator (fun x ↦ (1 - ψ r hr x) * ‖∇ u x‖ ^ 2) x else 0) -
        (if hr : r ∈ Set.Ioo (0 : ℝ) (R / 4) then
          (D \ Metric.ball z₀ r).indicator (fun x ↦ u x * ⟪∇ u x, ∇ (ψ r hr) x⟫_ℝ) x else 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in D, ‖∇ u x‖ ^ 2)) :=
      hlim_sub.congr fun r ↦ by
        rw [← MeasureTheory.integral_sub]
        · split_ifs with hr
          · exact (integrableOn_radial_cutoff_integrands hD hcont_D hint_D
              (hψ_cd r hr) (hψ_mem r hr) (hψ_ts r hr)).1
          · exact integrableOn_zero
        · split_ifs with hr
          · exact (integrableOn_radial_cutoff_integrands hD hcont_D hint_D
              (hψ_cd r hr) (hψ_mem r hr) (hψ_ts r hr)).2
          · exact integrableOn_zero
    exact tendsto_nhds_unique hlim_eq hzero_comb
  have hae_zero : (fun x ↦ ‖∇ u x‖ ^ 2) =ᵐ[MeasureTheory.volume.restrict D] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint_D).mp hint_zero
  have hcont_norm : ContinuousOn (fun x ↦ ‖∇ u x‖ ^ 2) D := by
    have hc : ContinuousOn (∇ u) D := fun x hx ↦
      ((hharm_D x hx).1.gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt
    exact hc.norm.pow 2
  have hnorm_zero : Set.EqOn (fun x ↦ ‖∇ u x‖ ^ 2) 0 D :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae_zero hcont_norm continuousOn_const
      (by rw [hD.isOpen.interior_eq]; exact subset_closure)
  have hfderiv_zero : Set.EqOn (fderiv ℝ u) 0 D := fun x hx ↦ by
    have h0 : ‖∇ u x‖ ^ 2 = 0 := hnorm_zero hx
    rw [sq_eq_zero_iff, norm_eq_zero] at h0
    exact TauCeti.gradient_eq_zero_iff.mp h0
  have hdiff_D : DifferentiableOn ℝ u D := fun x hx ↦
    ((hharm_D x hx).1.differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨d, hd⟩ := hD.isOpen.exists_is_const_of_fderiv_eq_zero hD.isPreconnected hdiff_D
    hfderiv_zero
  have hd_cl : ∀ x ∈ closure D, u x = d := continuousOn_closure_eq_const hcont_D hd
  refine ⟨d, fun z hz ↦ ?_, ?_⟩
  · have huz : u z = d := hd_cl z hz.1
    dsimp only [u] at huz
    rw [Function.update_of_ne hz.2, Pi.sub_apply] at huz
    linarith
  · have huz0 : u z₀ = d := hd_cl z₀ (subset_closure h₁.mem)
    simp only [u, Function.update_self] at huz0
    linarith

/-- Uniqueness of the Robin function when $\Gamma \ne \emptyset$. -/
theorem IsRobinFunction.eq_of_nonempty (hn : 3 ≤ n) (hΓ : Γ.Nonempty)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D Γ z₀ g₁ c₁) (h₂ : IsRobinFunction D Γ z₀ g₂ c₂) :
    Set.EqOn g₁ g₂ (closure D \ {z₀}) ∧ c₁ = c₂ := by
  obtain ⟨d, hd_eq, hc_eq⟩ := isRobinFunction_diff_const hn h₁ h₂
  obtain ⟨w, hwΓ⟩ := hΓ
  have hD := h₁.isBoundedDomain
  have hw_cl : w ∈ closure D := frontier_subset_closure (h₁.subset_frontier hwΓ)
  have hw_ne : w ≠ z₀ := fun h ↦
    notMem_frontier_of_mem_isOpen hD.isOpen (h ▸ h₁.mem) (h₁.subset_frontier hwΓ)
  have h0 : g₁ w = g₂ w + d := hd_eq w ⟨hw_cl, hw_ne⟩
  rw [h₁.eq_zero_on w hwΓ, h₂.eq_zero_on w hwΓ, zero_add] at h0
  subst h0
  exact ⟨fun z hz ↦ by rw [hd_eq z hz, add_zero], by linarith⟩

/-- Uniqueness up to an additive constant of the Neumann function ($\Gamma = \emptyset$). -/
theorem IsRobinFunction.exists_const_of_empty (hn : 3 ≤ n)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (h₁ : IsRobinFunction D ∅ z₀ g₁ c₁) (h₂ : IsRobinFunction D ∅ z₀ g₂ c₂) :
    ∃ d : ℝ, (∀ z ∈ closure D \ {z₀}, g₁ z = g₂ z + d) ∧ c₁ = c₂ + d :=
  isRobinFunction_diff_const hn h₁ h₂

/-- When $\Gamma \ne \emptyset$, any witness family `(g, c)` yields the canonical `potentialFun`. -/
theorem potentialFunWith_eq_potentialFun_of_nonempty (hpair : IsWeakRobinPair D Γ)
    (hΓ : Γ.Nonempty) {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ}
    (hz : IsValidPoleConfig D Γ z δ) {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {c : Fin m → ℝ} (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    Set.EqOn (potentialFunWith g δ) (potentialFun D Γ z δ) (closure D \ Set.range z) := by
  intro x hx
  simp only [potentialFunWith_apply, potentialFun_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq := ((hg k).eq_of_nonempty hpair.dim_ge_three hΓ
    (hpair.isRobinFunction_robinFunction (hz.mem k))).1
  rw [heq ⟨hx.1, fun h ↦ hx.2 ⟨k, h.symm⟩⟩]

/-- Any witness family `(g, c)` produces `potentialFunWith g δ` differing from `potentialFun` by
an additive constant (zero when $\Gamma \ne \emptyset$). -/
theorem exists_const_potentialFunWith_eq_add (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    ∃ C : ℝ, (Γ.Nonempty → C = 0) ∧
      Set.EqOn (potentialFunWith g δ) (fun x ↦ potentialFun D Γ z δ x + C)
        (closure D \ Set.range z) := by
  rcases Γ.eq_empty_or_nonempty with rfl | hΓne
  · choose d hd using fun k : Fin m ↦ (hg k).exists_const_of_empty hpair.dim_ge_three
      (hpair.isRobinFunction_robinFunction (hz.mem k))
    refine ⟨∑ k : Fin m, δ k * d k, fun h ↦ False.elim (Set.not_nonempty_empty h), fun x hx ↦ ?_⟩
    simp only [potentialFunWith_apply, potentialFun_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hd k).1 x ⟨hx.1, fun h ↦ hx.2 ⟨k, h.symm⟩⟩, mul_add]
  · exact ⟨0, fun _ ↦ rfl, fun x hx ↦ by
      dsimp only; rw [add_zero]
      exact potentialFunWith_eq_potentialFun_of_nonempty hpair hΓne hz hg hx⟩

/-- When all witness Neumann functions share a common additive normalization (automatically true
when $\Gamma \ne \emptyset$), `potentialFunWith g δ` agrees with `potentialFun D Γ z δ` on
$\overline{D} \setminus Z$. -/
theorem potentialFunWith_eq_potentialFun (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    (hconst : Γ = ∅ → ∃ d : ℝ, ∀ k : Fin m, c k = robinRegularConst D Γ (z k) + d) :
    Set.EqOn (potentialFunWith g δ) (potentialFun D Γ z δ) (closure D \ Set.range z) := by
  rcases Γ.eq_empty_or_nonempty with rfl | hΓne
  · obtain ⟨d, hd⟩ := hconst rfl
    choose dk hdk using fun k : Fin m ↦ (hg k).exists_const_of_empty hpair.dim_ge_three
      (hpair.isRobinFunction_robinFunction (hz.mem k))
    have hdk_eq : ∀ k : Fin m, dk k = d := fun k ↦ by
      have h1 := (hdk k).2
      have h2 := hd k
      rw [robinFunction_self] at h1
      linarith
    intro x hx
    simp only [potentialFunWith_apply, potentialFun_apply]
    calc ∑ k : Fin m, δ k * g k x
        = ∑ k : Fin m, δ k * (robinFunction D ∅ (z k) x + d) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [(hdk k).1 x ⟨hx.1, fun h ↦ hx.2 ⟨k, h.symm⟩⟩, hdk_eq k]
      _ = (∑ k : Fin m, δ k * robinFunction D ∅ (z k) x) + (∑ k : Fin m, δ k) * d := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ k : Fin m, δ k * robinFunction D ∅ (z k) x := by
          rw [hz.sum_eq_zero rfl, zero_mul, add_zero]
  · exact potentialFunWith_eq_potentialFun_of_nonempty hpair hΓne hz hg

/-- Unconditional gradient equality on $D \setminus Z$ for any witness family `(g, c)`. -/
theorem gradient_potentialFunWith_eqOn (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    Set.EqOn (∇ (potentialFunWith g δ)) (∇ (potentialFun D Γ z δ)) (D \ Set.range z) := by
  obtain ⟨C, -, hC⟩ := exists_const_potentialFunWith_eq_add hpair hz hg
  intro x hx
  have hopen : IsOpen (D \ Set.range z) :=
    hpair.isBoundedDomain.isOpen.sdiff (Set.finite_range z).isClosed
  have heq : potentialFunWith g δ =ᶠ[𝓝 x] fun y ↦ potentialFun D Γ z δ y + C :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ hC ⟨subset_closure hy.1, hy.2⟩
  have hdiff : DifferentiableAt ℝ (potentialFun D Γ z δ) x := by
    rw [potentialFun_def]
    refine DifferentiableAt.fun_sum fun k _ ↦
      ((hpair.isRobinFunction_robinFunction (hz.mem k)).harmonicOnNhd
        x ⟨hx.1, fun h ↦ hx.2 ⟨k, h.symm⟩⟩).1.differentiableAt (by norm_num) |>.const_mul (δ k)
  change (toDual ℝ _).symm (fderiv ℝ (potentialFunWith g δ) x) =
    (toDual ℝ _).symm (fderiv ℝ (potentialFun D Γ z δ) x)
  rw [heq.fderiv_eq, fderiv_add_const]

/-- Unconditional witness-independence of the reduced modulus `reducedModulusWith`. -/
theorem reducedModulusWith_eq_reducedModulus (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    reducedModulusWith g c z δ = reducedModulus D Γ z δ := by
  rw [reducedModulus_eq_reducedModulusWith, reducedModulusWith_def, reducedModulusWith_def]
  rcases Γ.eq_empty_or_nonempty with rfl | hΓne
  · choose d hd using fun k : Fin m ↦ (hg k).exists_const_of_empty hpair.dim_ge_three
      (hpair.isRobinFunction_robinFunction (hz.mem k))
    have hexp : ∀ k : Fin m, expansionConstWith g c z δ k =
        expansionConstWith (fun l ↦ robinFunction D ∅ (z l))
          (fun l ↦ robinRegularConst D ∅ (z l)) z δ k + ∑ l : Fin m, δ l * d l := fun k ↦ by
      simp only [expansionConstWith_apply, ← robinFunction_self]
      have h1 := (hd k).2
      have h2 : ∑ l ∈ Finset.univ.erase k, δ l * g l (z k) =
          ∑ l ∈ Finset.univ.erase k, δ l * (robinFunction D ∅ (z l) (z k) + d l) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [(hd l).1 (z k) ⟨subset_closure (hz.mem k),
            hz.ne_of_ne (Finset.ne_of_mem_erase hl).symm⟩]
      rw [h1, h2]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ δ l * d l) (Finset.mem_univ k)]
      ring
    simp_rw [hexp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hz.sum_eq_zero rfl, zero_mul, add_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hkk := (hg k).eq_of_nonempty hpair.dim_ge_three hΓne
      (hpair.isRobinFunction_robinFunction (hz.mem k))
    simp only [expansionConstWith_apply, hkk.2, robinFunction_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hll := (hg l).eq_of_nonempty hpair.dim_ge_three hΓne
      (hpair.isRobinFunction_robinFunction (hz.mem l))
    rw [hll.1 ⟨subset_closure (hz.mem k), hz.ne_of_ne (Finset.ne_of_mem_erase hl).symm⟩]

/-- For the full Dirichlet boundary $\Gamma = \partial D$ in dimension $n \ge 3$, the regular
constant $c$ of any Robin function is strictly negative. -/
theorem IsRobinFunction.neg_of_frontier (hn : 3 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hg : IsRobinFunction D (frontier D) z₀ g c) : c < 0 := by
  have hD := hg.isBoundedDomain
  let h : EuclideanSpace ℝ (Fin n) → ℝ :=
    Function.update (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ))) z₀ c
  have hharm_punct : HarmonicOnNhd
      (fun z ↦ g z - fundamentalConst n * ‖z - z₀‖ ^ (2 - (n : ℝ))) (D \ {z₀}) := fun z hz ↦
    (hg.harmonicOnNhd z hz).sub (harmonicAt_fundamental_sub hz.2)
  obtain ⟨R, hR, hball_sub⟩ := Metric.isOpen_iff.mp hD.isOpen z₀ hg.mem
  have hharm_ball : HarmonicOnNhd h (Metric.ball z₀ R) :=
    harmonicOnNhd_of_tendsto_nhdsWithin hn hR
      (hharm_punct.mono fun z hz ↦ ⟨hball_sub hz.1, hz.2⟩) hg.tendsto_sub
  have hharm_D : HarmonicOnNhd h D := fun z hz ↦ by
    rcases eq_or_ne z z₀ with hz0 | hzne
    · subst hz0; exact hharm_ball z (Metric.mem_ball_self hR)
    · exact harmonicAt_congr_nhds_u (hharm_punct z ⟨hz, hzne⟩)
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hzne)
          fun y hy ↦ by simp [h, Function.update_of_ne hy])
  have hcont_cl : ContinuousOn h (closure D) := fun z hz ↦ by
    rcases eq_or_ne z z₀ with hz0 | hzne
    · subst hz0; exact (hharm_D z hg.mem).1.continuousAt.continuousWithinAt
    · have hsub_nhds : closure D \ {z₀} ∈ nhdsWithin z (closure D) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzne)) self_mem_nhdsWithin)
          fun y hy ↦ ⟨hy.2, hy.1⟩
      have hfund_cont : ContinuousOn (fun y ↦ fundamentalConst n * ‖y - z₀‖ ^ (2 - (n : ℝ)))
          (closure D \ {z₀}) := continuousOn_const.mul (ContinuousOn.rpow_const
        ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
        fun y hy ↦ Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.2)))
      have heq_nhds : h =ᶠ[nhdsWithin z (closure D)]
          fun y ↦ g y - fundamentalConst n * ‖y - z₀‖ ^ (2 - (n : ℝ)) :=
        Filter.eventually_of_mem hsub_nhds fun y hy ↦ by simp [h, Function.update_of_ne hy.2]
      exact (((hg.continuousOn.sub hfund_cont) z ⟨hz, hzne⟩).mono_of_mem_nhdsWithin
        hsub_nhds).congr_of_eventuallyEq heq_nhds (by simp [h, Function.update_of_ne hzne])
  have hfr_neg : ∀ z ∈ frontier D, h z < 0 := fun z hz ↦ by
    have hzne : z ≠ z₀ := fun h ↦ notMem_frontier_of_mem_isOpen hD.isOpen (h ▸ hg.mem) hz
    have hgz : g z = 0 := hg.eq_zero_on z hz
    simp only [h, Function.update_of_ne hzne, hgz, zero_sub, neg_lt_zero]
    exact mul_pos (fundamentalConst_pos hn)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzne)) _)
  obtain ⟨w, hw_fr, hw_max⟩ := hD.isCompact_frontier.exists_isMaxOn
    (hD.frontier_nonempty (by omega)) (hcont_cl.mono frontier_subset_closure)
  have hle : c ≤ h w := by
    have h1 := le_of_harmonicOnNhd_le_frontier hn hD hharm_D hcont_cl
      (fun z hz ↦ hw_max hz) z₀ (subset_closure hg.mem)
    simpa [h] using h1
  exact hle.trans_lt (hfr_neg w hw_fr)

/-- Every weak Robin pair with full Dirichlet boundary $\Gamma = \partial D$ is admissible. -/
theorem IsWeakRobinPair.isAdmissiblePair_frontier
    (hpair : IsWeakRobinPair D (frontier D)) : IsAdmissiblePair D (frontier D) := by
  rw [isAdmissiblePair_iff]
  refine ⟨hpair.dim_ge_three, hpair.isBoundedDomain, subset_rfl, isClosed_frontier, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨g, c, hg⟩ := hpair.exists_isRobinFunction hz₀
  have hc : c < 0 := hg.neg_of_frontier hpair.dim_ge_three
  have hn := hpair.dim_ge_three
  have hexp_ne : 2 - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 ≠ n by omega))
  let r : ℝ := ((-c) / fundamentalConst n) ^ ((2 - (n : ℝ))⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos
    (div_pos (neg_pos.mpr hc) (fundamentalConst_pos hn)) _
  have hcr : -fundamentalConst n * r ^ (2 - (n : ℝ)) = c := by
    have hnonneg : 0 ≤ (-c) / fundamentalConst n :=
      div_nonneg (neg_pos.mpr hc).le (fundamentalConst_pos hn).le
    rw [← Real.rpow_mul hnonneg, inv_mul_cancel₀ hexp_ne, Real.rpow_one]
    field_simp [(fundamentalConst_pos hn).ne']
  exact ⟨r, hr, hasRobinRadius_iff.mpr ⟨hr, g, hcr ▸ hg⟩⟩

/-- On a weak Robin pair with $\Gamma = \partial D$, the harmonic radius is positive everywhere in
$D$. -/
theorem IsWeakRobinPair.harmonicRadius_pos (hpair : IsWeakRobinPair D (frontier D))
    (hz₀ : z₀ ∈ D) : 0 < harmonicRadius D z₀ := by
  rw [harmonicRadius_apply]
  exact hpair.isAdmissiblePair_frontier.robinRadius_pos hz₀

end Uniqueness

end Papers.arxiv_1511_01662

end
