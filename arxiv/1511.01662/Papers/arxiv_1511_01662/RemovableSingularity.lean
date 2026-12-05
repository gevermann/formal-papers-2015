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

import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Removable Singularities and Boundary Maximum Principle

This module establishes the removable singularity theorem for harmonic functions on punctured balls
and the boundary maximum principle on arbitrary bounded open sets in $\mathbb{R}^n$ ($n \ge 3$),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.harmonicAt_fundamental_sub`: harmonicity of the translated
  fundamental solution away from its pole.
* `Papers.arxiv_1511_01662.harmonicOnNhd_of_tendsto_nhdsWithin`: removable singularity theorem
  for harmonic functions on punctured balls in $\mathbb{R}^n$ ($n \ge 3$).
* `Papers.arxiv_1511_01662.le_of_harmonicOnNhd_le_frontier`: boundary maximum principle on
  arbitrary bounded open sets in $\mathbb{R}^n$ ($n \ge 3$).
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology

section RemovableSingularity

variable {n : ℕ}

private lemma nontrivial_of_three_le (hn : 3 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma harmonicAt_congr_nhds' {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : HarmonicAt f₁ x) (heq : f₁ =ᶠ[𝓝 x] f₂) :
    HarmonicAt f₂ x :=
  ⟨h.1.congr_of_eventuallyEq heq.symm,
    (h.2.and (laplacian_congr_nhds heq)).mono fun _ ⟨hy₁, hy₂⟩ ↦ hy₂ ▸ hy₁⟩

private lemma frontier_closedBall_sdiff_ball_subset {z₀ : EuclideanSpace ℝ (Fin n)}
    (ε r₁ : ℝ) :
    frontier (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) ⊆
      Metric.sphere z₀ ε ∪ Metric.sphere z₀ r₁ := by
  intro y hy
  have hK_closed : IsClosed (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) :=
    Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have hyK := hK_closed.frontier_subset hy
  rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt] at hyK
  rcases eq_or_lt_of_le hyK.2 with h1 | h1
  · exact Or.inl (Metric.mem_sphere.mpr h1.symm)
  · rcases eq_or_lt_of_le hyK.1 with h2 | h2
    · exact Or.inr (Metric.mem_sphere.mpr h2)
    · exfalso; refine hy.2 (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [(Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).mem_nhds ⟨h2, by
        simpa [Metric.mem_closedBall, not_le] using h1⟩] with x hx
      exact ⟨Metric.ball_subset_closedBall hx.1,
        fun hb ↦ hx.2 (Metric.ball_subset_closedBall hb)⟩

/-- Harmonicity of the shifted Newtonian fundamental kernel $\lambda_n \|x - z_0\|^{2 - n}$ away
from its pole $z_0$. -/
theorem harmonicAt_fundamental_sub {z₀ y : EuclideanSpace ℝ (Fin n)}
    (hy : y ≠ z₀) :
    HarmonicAt (fun x ↦ fundamentalConst n * ‖x - z₀‖ ^ (2 - (n : ℝ))) y := by
  have hfun : (fun x ↦ fundamentalConst n * ‖x - z₀‖ ^ (2 - (n : ℝ))) =
      fun x ↦ TauCeti.newtonianKernel n (x - z₀) := by
    funext x; exact (newtonianKernel_eq_fundamentalConst_mul n (x - z₀)).symm
  rw [hfun]; exact TauCeti.harmonicAt_newtonianKernel_sub n hy

/-- **Removable singularity for harmonic functions**: if $n \ge 3$, $g$ is harmonic on
$B(z_0, R) \setminus \{z_0\}$, and $g(z) \to c$ as $z \to z_0$, then `Function.update g z₀ c`
is harmonic on the full ball $B(z_0, R)$. -/
theorem harmonicOnNhd_of_tendsto_nhdsWithin (hn : 3 ≤ n)
    {z₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hg : HarmonicOnNhd g (Metric.ball z₀ R \ {z₀}))
    (htend : Filter.Tendsto g (nhdsWithin z₀ {z₀}ᶜ) (nhds c)) :
    HarmonicOnNhd (Function.update g z₀ c) (Metric.ball z₀ R) := by
  have := nontrivial_of_three_le hn
  let r₁ : ℝ := R / 2
  have hr₁ : 0 < r₁ := half_pos hR
  have hr₁_lt : r₁ < R := half_lt_self hR
  have hsphere_sub : Metric.sphere z₀ r₁ ⊆ Metric.ball z₀ R \ {z₀} := fun y hy ↦ by
    rw [Metric.mem_sphere] at hy
    exact ⟨Metric.mem_ball.mpr (hy ▸ hr₁_lt),
      fun h ↦ hr₁.ne' (by rw [h, dist_self] at hy; exact hy.symm)⟩
  have hg_cont : ContinuousOn g (Metric.ball z₀ R \ {z₀}) :=
    fun y hy ↦ (hg y hy).1.continuousAt.continuousWithinAt
  obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere (hg_cont.mono hsphere_sub)
  have hh_at_z₀ : ContinuousAt h z₀ :=
    (hh_harm z₀ (Metric.mem_ball_self hr₁)).1.continuousAt
  have hsub_tend : Filter.Tendsto (fun y ↦ g y - h y) (nhdsWithin z₀ {z₀}ᶜ) (nhds (c - h z₀)) :=
    htend.sub (hh_at_z₀.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.mem_nhdsWithin_iff.mp
    (hsub_tend (Metric.closedBall_mem_nhds (c - h z₀) zero_lt_one))
  let δ₁ : ℝ := min δ (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (half_pos hr₁)
  have hKδ_cpt : IsCompact (Metric.closedBall z₀ r₁ \ Metric.ball z₀ δ₁) :=
    (isCompact_closedBall z₀ r₁).of_isClosed_subset
      (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball) sdiff_subset
  have hKδ_sub : Metric.closedBall z₀ r₁ \ Metric.ball z₀ δ₁ ⊆ Metric.ball z₀ R \ {z₀} :=
    fun y hy ↦ ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy.1) hr₁_lt),
      fun h ↦ hy.2 (h ▸ Metric.mem_ball_self hδ₁_pos)⟩
  have hKδ_cont : ContinuousOn (fun y ↦ g y - h y) (Metric.closedBall z₀ r₁ \ Metric.ball z₀ δ₁) :=
    (hg_cont.mono hKδ_sub).sub (hh_cont.mono sdiff_subset)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ y ∈ Metric.closedBall z₀ r₁ \ Metric.ball z₀ δ₁,
      |g y - h y| ≤ M₁ := by
    rcases (Metric.closedBall z₀ r₁ \ Metric.ball z₀ δ₁).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun y hy ↦ by simp [hemp] at hy⟩
    · obtain ⟨x₁, -, hx₁⟩ := hKδ_cpt.exists_isMaxOn hne hKδ_cont.norm
      exact ⟨‖g x₁ - h x₁‖, fun y hy ↦ Real.norm_eq_abs _ ▸ hx₁ hy⟩
  let M : ℝ := max (|c - h z₀| + 1) M₁
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hM_bound : ∀ y ∈ Metric.closedBall z₀ r₁ \ {z₀}, |g y - h y| ≤ M := by
    intro y ⟨hy_cb, hy_ne⟩
    by_cases hy_b : y ∈ Metric.ball z₀ δ₁
    · have hy_d : y ∈ Metric.ball z₀ δ ∩ {z₀}ᶜ :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hy_b, hy_ne⟩
      have hdist := Metric.mem_closedBall.mp (hδ_bound hy_d)
      rw [Real.dist_eq] at hdist
      calc |g y - h y| = |(g y - h y - (c - h z₀)) + (c - h z₀)| := by ring_nf
        _ ≤ |g y - h y - (c - h z₀)| + |c - h z₀| := abs_add_le _ _
        _ ≤ 1 + |c - h z₀| := by linarith
        _ ≤ M := by linarith [le_max_left (|c - h z₀| + 1) M₁]
    · exact (hM₁ y ⟨hy_cb, hy_b⟩).trans (le_max_right _ _)
  have hexp_neg : 2 - (n : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast (show 2 < n by omega))
  have hbarrier : ∀ ⦃ε : ℝ⦄, 0 < ε → ε < r₁ → ∀ y ∈ Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε,
      |g y - h y| ≤ M * (‖y - z₀‖ ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))) /
        (ε ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))) := by
    intro ε hε hεr y hyK
    let Dε : ℝ := ε ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))
    have hDε : 0 < Dε := sub_pos.mpr (Real.rpow_lt_rpow_of_neg hε hεr hexp_neg)
    let B : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ M * (‖x - z₀‖ ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))) / Dε
    have hKε_cpt : IsCompact (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) :=
      (isCompact_closedBall z₀ r₁).of_isClosed_subset
        (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball) sdiff_subset
    have hKε_sub : Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε ⊆ Metric.closedBall z₀ r₁ \ {z₀} :=
      fun x hx ↦ ⟨hx.1, fun hx0 ↦ hx.2 (hx0 ▸ Metric.mem_ball_self hε)⟩
    have hKε_subR : Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε ⊆ Metric.ball z₀ R \ {z₀} :=
      fun x hx ↦ ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx.1) hr₁_lt),
        (hKε_sub hx).2⟩
    have hB_cont : ContinuousOn B (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) := by
      refine ContinuousOn.div_const (ContinuousOn.const_smul ?_ M) Dε
      refine ContinuousOn.sub ?_ continuousOn_const
      exact ContinuousOn.rpow_const
        ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
        fun x hx ↦ Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hKε_sub hx).2))
    have hB_harm : HarmonicOnNhd B (interior (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε)) := by
      intro x hx
      have hxne : x ≠ z₀ := (hKε_sub (interior_subset hx)).2
      have hpow : HarmonicAt (fun x ↦ ‖x - z₀‖ ^ (2 - (n : ℝ))) x := by
        have h := (harmonicAt_fundamental_sub hxne).const_smul (c := (fundamentalConst n)⁻¹)
        refine harmonicAt_congr_nhds' h (Filter.Eventually.of_forall fun w ↦ ?_)
        simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (fundamentalConst_ne_zero hn)]
      have hB_fun : B = fun w ↦ (M / Dε) • (‖w - z₀‖ ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))) := by
        funext w; simp [B]; ring
      rw [hB_fun]
      exact (hpow.sub (harmonicAt_const _)).const_smul (c := M / Dε)
    have hdiff_cont : ContinuousOn (fun x ↦ g x - h x)
        (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) :=
      (hg_cont.mono hKε_subR).sub (hh_cont.mono sdiff_subset)
    have hdiff_harm : HarmonicOnNhd (fun x ↦ g x - h x)
        (interior (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε)) := fun x hx ↦
      (hg x (hKε_subR (interior_subset hx))).sub
        (hh_harm x (Metric.ball_subset_ball (le_refl _)
          ((interior_subset hx).1 |> fun hcb ↦ by
            have := interior_mono sdiff_subset hx
            rwa [interior_closedBall z₀ hr₁.ne'] at this)))
    have hbdry_pos : ∀ ⦃x⦄, x ∈ frontier (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) →
        (g x - h x - B x) ≤ 0 := by
      intro x hx
      rcases frontier_closedBall_sdiff_ball_subset ε r₁ hx with hxs | hxs
      · rw [Metric.mem_sphere, dist_eq_norm] at hxs
        have hBx : B x = M := by simp [B, hxs, Dε, mul_div_cancel_right₀ _ hDε.ne']
        have hx_ne : x ≠ z₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp (hxs ▸ hε.ne'))
        have hx_cb : x ∈ Metric.closedBall z₀ r₁ := by
          rw [Metric.mem_closedBall, dist_eq_norm, hxs]; exact hεr.le
        linarith [(abs_le.mp (hM_bound x ⟨hx_cb, hx_ne⟩)).2]
      · rw [Metric.mem_sphere, dist_eq_norm] at hxs
        have hBx : B x = 0 := by simp [B, hxs]
        rw [hBx, sub_zero, hh_eq (Metric.mem_sphere.mpr (by rw [dist_eq_norm, hxs])), sub_self]
    have hbdry_neg : ∀ ⦃x⦄, x ∈ frontier (Metric.closedBall z₀ r₁ \ Metric.ball z₀ ε) →
        (-(g x - h x) - B x) ≤ 0 := by
      intro x hx
      rcases frontier_closedBall_sdiff_ball_subset ε r₁ hx with hxs | hxs
      · rw [Metric.mem_sphere, dist_eq_norm] at hxs
        have hBx : B x = M := by simp [B, hxs, Dε, mul_div_cancel_right₀ _ hDε.ne']
        have hx_ne : x ≠ z₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp (hxs ▸ hε.ne'))
        have hx_cb : x ∈ Metric.closedBall z₀ r₁ := by
          rw [Metric.mem_closedBall, dist_eq_norm, hxs]; exact hεr.le
        linarith [(abs_le.mp (hM_bound x ⟨hx_cb, hx_ne⟩)).1]
      · rw [Metric.mem_sphere, dist_eq_norm] at hxs
        have hBx : B x = 0 := by simp [B, hxs]
        rw [hBx, sub_zero, hh_eq (Metric.mem_sphere.mpr (by rw [dist_eq_norm, hxs])),
          sub_self, neg_zero]
    have hle1 := TauCeti.le_of_laplacian_nonneg_le_frontier hKε_cpt (hdiff_cont.sub hB_cont)
      (fun x hx ↦ ((hdiff_harm x hx).sub (hB_harm x hx)).1)
      (fun x hx ↦ (((hdiff_harm x hx).sub (hB_harm x hx)).2.self_of_nhds).ge) hbdry_pos hyK
    have hle2 := TauCeti.le_of_laplacian_nonneg_le_frontier hKε_cpt (hdiff_cont.neg.sub hB_cont)
      (fun x hx ↦ (((hdiff_harm x hx).neg).sub (hB_harm x hx)).1)
      (fun x hx ↦ ((((hdiff_harm x hx).neg).sub (hB_harm x hx)).2.self_of_nhds).ge) hbdry_neg hyK
    dsimp only [Pi.sub_apply, Pi.neg_apply] at hle1 hle2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq_punct : ∀ y ∈ Metric.ball z₀ r₁ \ {z₀}, g y = h y := by
    intro y ⟨hyb, hyne⟩
    have hynorm : 0 < ‖y - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
    have htend_B : Filter.Tendsto
        (fun ε : ℝ ↦ M * (‖y - z₀‖ ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))) /
          (ε ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hden : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (2 - (n : ℝ)) - r₁ ^ (2 - (n : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa only [sub_eq_add_neg] using
          (tendsto_rpow_neg_nhdsGT_zero hexp_neg).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have hle_zero : |g y - h y| ≤ 0 := by
      refine ge_of_tendsto htend_B ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min hynorm hr₁)] with ε hε
      refine hbarrier hε.1 (hε.2.trans_le (min_le_right _ _)) y
        ⟨Metric.ball_subset_closedBall hyb, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact not_lt.mpr (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)
  have hz₀_eq : c = h z₀ := by
    have htend_h : Filter.Tendsto h (nhdsWithin z₀ {z₀}ᶜ) (nhds c) := by
      refine htend.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr₁), self_mem_nhdsWithin]
        with y hyb hyne
      exact heq_punct y ⟨hyb, hyne⟩
    exact tendsto_nhds_unique htend_h (hh_at_z₀.tendsto.mono_left nhdsWithin_le_nhds)
  have heq_ball : ∀ y ∈ Metric.ball z₀ r₁, Function.update g z₀ c y = h y := by
    intro y hy
    rcases eq_or_ne y z₀ with hy0 | hyne
    · subst hy0; simp [hz₀_eq]
    · simp [hyne, heq_punct y ⟨hy, hyne⟩]
  intro x hx
  rcases eq_or_ne x z₀ with hx0 | hxne
  · subst hx0
    exact harmonicAt_congr_nhds' (hh_harm x (Metric.mem_ball_self hr₁))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x hr₁) (fun y hy ↦ (heq_ball y hy).symm))
  · exact harmonicAt_congr_nhds' (hg x ⟨hx, hxne⟩)
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hxne)
        (fun y hy ↦ (Function.update_of_ne hy c g).symm))

/-- **Boundary maximum principle on an arbitrary bounded open set**: a function continuous on
$\overline{D}$ and harmonic on $D$ is bounded on $\overline{D}$ by any upper bound on $\partial D$.
(Valid even when $D$ has interior boundary slits so $\mathrm{int}(\overline{D}) \ne D$.) -/
theorem le_of_harmonicOnNhd_le_frontier (hn : 3 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (hharm : HarmonicOnNhd h D) (hcont : ContinuousOn h (closure D))
    (hbdry : ∀ z ∈ frontier D, h z ≤ m) : ∀ z ∈ closure D, h z ≤ m := by
  have := nontrivial_of_three_le hn
  intro x hx
  by_contra! hlt
  let ε : ℝ := (h x - m) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  let K' : Set (EuclideanSpace ℝ (Fin n)) := closure D ∩ h ⁻¹' Set.Ici (m + ε)
  have hK'_closed : IsClosed K' :=
    hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK'_cpt : IsCompact K' :=
    hD.isCompact_closure.of_isClosed_subset hK'_closed Set.inter_subset_left
  have hK'_sub : K' ⊆ D := by
    intro y ⟨hycl, hyval⟩
    by_contra hyD
    have hyfr : y ∈ frontier D := ⟨hycl, fun hyint ↦ hyD (interior_subset hyint)⟩
    have := hbdry y hyfr
    simp only [Set.mem_preimage, Set.mem_Ici] at hyval
    linarith
  have hxK' : x ∈ K' := ⟨hx, by simp [ε]; linarith⟩
  have hbdryK' : ∀ ⦃y⦄, y ∈ frontier K' → h y ≤ m + ε := by
    intro y hyfr
    have hyK' := hK'_closed.frontier_subset hyfr
    have hyD : y ∈ D := hK'_sub hyK'
    by_contra! hgt
    have hy_nhds : D ∈ 𝓝 y := hD.isOpen.mem_nhds hyD
    have hcont_at : ContinuousAt h y :=
      (hcont y (subset_closure hyD)).continuousAt (Filter.mem_of_superset hy_nhds subset_closure)
    have hy_int : y ∈ interior K' := mem_interior_iff_mem_nhds.mpr <| by
      filter_upwards [hy_nhds, hcont_at.preimage_mem_nhds (Ioi_mem_nhds hgt)] with w hwD hwgt
      exact ⟨subset_closure hwD, hwgt.le⟩
    exact hyfr.2 hy_int
  have hle := TauCeti.le_of_laplacian_nonneg_le_frontier hK'_cpt (hcont.mono Set.inter_subset_left)
    (fun y hy ↦ (hharm y (hK'_sub (interior_subset hy))).1)
    (fun y hy ↦ ((hharm y (hK'_sub (interior_subset hy))).2.self_of_nhds).ge) hbdryK' hxK'
  dsimp only [ε] at hle; linarith

end RemovableSingularity

end Papers.arxiv_1511_01662

end
