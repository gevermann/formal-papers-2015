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

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Papers.arxiv_1506_03582.Defs

/-!
# Local Variational Regularity, Box Obstacle Minimizers, and Finite-Volume Equilibria

This module develops the finite-volume variational calculus for lattice interaction potentials
from Xifeng Su and Rafael de la Llave (`arXiv:1506.03582v1`, Sections 2.1.2 and 2.1.6) under
standard Lean axioms.

We first establish the off-diagonal monotonicity of first cluster partial derivatives under the
ferromagnetic condition `∂_p ∂_q H_B ≤ 0` (`p ≠ q`). Combining this monotone comparison with
compact-support segment tail decay (`IsCompactSupportSummable`) along monotone sweeping families
`u : ℝ → Λ → ℝ`, we prove uniform tail decay of cluster partial derivatives and relative energy
series on arbitrary finite-support boxes `[-R, R]^S`. From uniform convergence of finite-cluster
partial sums we deduce continuity and coordinate differentiability of the finite-volume relative
energy `localEnergy`, prove that every ground state is an equilibrium, construct constrained
minimizers of `localEnergy` on compact coordinate boxes `[a, b] ⊆ S → ℝ` satisfying variational
sign inequalities, and establish existence of unconstrained finite-subset relative-energy
maximizers solving the local Euler–Lagrange equations on `S`.

## Main declarations

* `Papers.arxiv_1506_03582.sitePartialDeriv_antitone_offDiag`: off-diagonal antitonicity of
  `sitePartialDeriv H B i` for ferromagnetic interactions.
* `Papers.arxiv_1506_03582.localEnergy`: finite-volume relative energy
  `-Γ(extendFromFinset S x; u₀, S)` on `S → ℝ`.
* `Papers.arxiv_1506_03582.isEquilibrium_of_isGroundState`: every ground state of a `C²`
  compact-support summable interaction is an equilibrium.
* `Papers.arxiv_1506_03582.summableEulerLagrange_add_finite_support` /
  `Papers.arxiv_1506_03582.summableEnergyDiff_of_finite_support`: summability of variational
  derivatives and cancelled energy differences under finitely supported perturbations.
* `Papers.arxiv_1506_03582.continuous_localEnergy` /
  `Papers.arxiv_1506_03582.hasDerivAt_localEnergy_coord`: continuity and coordinate partial
  derivatives of `localEnergy` on `S → ℝ`.
* `Papers.arxiv_1506_03582.exists_box_minimizer_localEnergy`: existence of a minimizer of
  `localEnergy` on a compact box `Set.Icc a b` in `S → ℝ` with one-sided Euler–Lagrange
  inequalities.
* `Papers.arxiv_1506_03582.exists_maximizer_of_finiteSetCoercive` /
  `Papers.arxiv_1506_03582.exists_singleton_maximizer_of_coercive`: existence of finite-volume
  and single-site relative-energy maximizers solving the local equilibrium equations.

## Source correspondence

* `paper5.tex`, line 340 (ground states satisfy the equilibrium equation).
* `paper5.tex`, lines 561–652 (Eq. (13), Proposition 8, Eq. (14), Remark 9).

## Formalization notes

In `paper5.tex`, Proposition 8 (lines 617–619) writes `\inf` for `\Gamma(\varphi; u^\beta,
\tilde B)`, whereas by Eq. (6) `\Gamma(\varphi; u, \tilde B) = \sum (H_B(u) - H_B(u + \varphi))`
is the negative of the relative energy, so minimizing relative energy corresponds to maximizing
`\Gamma` (`\sup`). Moreover, for `#\tilde B \ge 2`, single-site coercivity (Eq. (12)) along
coordinate axes does not by itself preclude runaway along diagonal directions;
`exists_maximizer_of_finiteSetCoercive` uses joint finite-subset coercivity
(`IsFiniteSetCoerciveInteraction`), while `exists_singleton_maximizer_of_coercive` proves the
singleton case directly from single-site `IsCoerciveInteraction`. See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set MeasureTheory

section FerromagneticAntitone

variable {Λ : Type*}

/-- For a ferromagnetic interaction `H`, increasing off-diagonal coordinates on a cluster `B`
while keeping coordinate `i` fixed decreases `sitePartialDeriv H B i`. -/
theorem sitePartialDeriv_antitone_offDiag {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) (B : Finset Λ) (i : Λ) {w₁ w₂ : Λ → ℝ}
    (hw_diag : w₁ i = w₂ i) (hw_off : ∀ q ∈ B, q ≠ i → w₁ q ≤ w₂ q) :
    sitePartialDeriv H B i w₂ ≤ sitePartialDeriv H B i w₁ := by
  have hadd : w₁ + (w₂ - w₁) = w₂ := add_sub_cancel w₁ w₂
  have hftc := sitePartialDeriv_add_sub_eq_sum_integral (hFerro.contDiff B) i w₁ (w₂ - w₁)
  rw [hadd] at hftc
  suffices hsum :
      (∑ j ∈ B, (w₂ - w₁) j *
        ∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B i j (w₁ + t • (w₂ - w₁))) ≤ 0 by
    linarith
  refine Finset.sum_nonpos fun j hj ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp [hw_diag]
  · have hdiff_nonneg : 0 ≤ (w₂ - w₁) j := sub_nonneg.mpr (hw_off j hj hji)
    have hcont : Continuous fun t : ℝ ↦
        siteSecondPartialDeriv H B i j (w₁ + t • (w₂ - w₁)) :=
      continuous_siteSecondPartialDeriv_line (hFerro.contDiff B) i j w₁ (w₂ - w₁)
    have hint_nonpos :
        (∫ t in (0 : ℝ)..1, siteSecondPartialDeriv H B i j (w₁ + t • (w₂ - w₁))) ≤ 0 := by
      have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          siteSecondPartialDeriv H B i j (w₁ + t • (w₂ - w₁)) ≤ 0 :=
        fun t _ ↦ hFerro.secondPartial_nonpos B i j _ (Ne.symm hji)
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hcont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hle
      simpa using hmono
    exact mul_nonpos_of_nonneg_of_nonpos hdiff_nonneg hint_nonpos

/-- Finite-volume relative energy `-Γ(extendFromFinset S x; u₀, S)` for perturbations `x : S → ℝ`
supported in a finite set `S : Finset Λ`. -/
noncomputable def localEnergy (H : InteractionPotential Λ) (u₀ : Λ → ℝ) (S : Finset Λ)
    (x : S → ℝ) : ℝ :=
  -energyDiff H (extendFromFinset S x) u₀ (S : Set Λ)

theorem localEnergy_def (H : InteractionPotential Λ) (u₀ : Λ → ℝ) (S : Finset Λ)
    (x : S → ℝ) :
    localEnergy H u₀ S x = -energyDiff H (extendFromFinset S x) u₀ (S : Set Λ) := by
  rfl

@[simp]
theorem localEnergy_zero (H : InteractionPotential Λ) (u₀ : Λ → ℝ) (S : Finset Λ) :
    localEnergy H u₀ S 0 = 0 := by
  rw [localEnergy_def, extendFromFinset_zero, energyDiff_zero, neg_zero]

/-- Evaluating `localEnergy H u₀ S` on the restriction of `φ` with `Function.support φ ⊆ S`
recovers `-energyDiff H φ u₀ S`. -/
theorem localEnergy_restrict_eq (H : InteractionPotential Λ) (u₀ : Λ → ℝ) {S : Finset Λ}
    {φ : Λ → ℝ} (hsupp : Function.support φ ⊆ (S : Set Λ)) :
    localEnergy H u₀ S (S.restrict φ) = -energyDiff H φ u₀ (S : Set Λ) := by
  rw [localEnergy_def, extendFromFinset_restrict_self hsupp]

private theorem finset_eventually_all {α β : Type*} {l : Filter α} (s : Finset β)
    {P : α → β → Prop} (h : ∀ b ∈ s, ∀ᶠ a in l, P a b) :
    ∀ᶠ a in l, ∀ b ∈ s, P a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    have hk_ev := h k (Finset.mem_insert_self k t)
    have ht_ev := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    filter_upwards [hk_ev, ht_ev] with a ha_k ha_t b hb
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact ha_k
    · exact ha_t b hbt

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    (∫ t in a..b, ∑ j ∈ s, f j t) = ∑ j ∈ s, ∫ t in a..b, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k r hk ih =>
    have hk_c := hf k (Finset.mem_insert_self k r)
    have hr_c := continuous_sum_finset r fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hk_c.intervalIntegrable a b)
      (hr_c.intervalIntegrable a b), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem box_mem_nhds {S : Finset Λ} (x₀ : S → ℝ) :
    {x : S → ℝ | ∀ q : S, |x q| ≤ (∑ r : S, |x₀ r|) + 1} ∈ 𝓝 x₀ := by
  have hev : ∀ᶠ x : S → ℝ in 𝓝 x₀, ∀ q ∈ (Finset.univ : Finset S), |x q - x₀ q| < 1 := by
    refine finset_eventually_all Finset.univ fun q _ ↦ ?_
    have hcont : Continuous fun x : S → ℝ ↦ |x q - x₀ q| :=
      ((continuous_apply q).sub continuous_const).abs
    have hlim : Tendsto (fun x : S → ℝ ↦ |x q - x₀ q|) (𝓝 x₀) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := x₀)).tendsto
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev] with x hx q
  have hxq : |x q - x₀ q| < 1 := hx q (Finset.mem_univ q)
  have hle_sum : |x₀ q| ≤ ∑ r : S, |x₀ r| :=
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (x₀ r)) (Finset.mem_univ q)
  have htri : |x q| ≤ |x₀ q| + |x q - x₀ q| := by
    simpa [add_sub_cancel] using abs_add_le (x₀ q) (x q - x₀ q)
  linarith

private theorem extendFromFinset_single [DecidableEq Λ] (S : Finset Λ) (i : S) (c : ℝ) :
    extendFromFinset S (Pi.single i c) = c • kroneckerDelta i.1 := by
  ext q
  by_cases hq : q ∈ S
  · rw [extendFromFinset_mem _ hq]
    by_cases hqi : q = i.1
    · subst hqi; simp
    · have hne : (⟨q, hq⟩ : S) ≠ i := fun h ↦ hqi (congrArg Subtype.val h)
      simp [Pi.single_eq_of_ne hne, kroneckerDelta_of_ne hqi]
  · have hqi : q ≠ i.1 := fun h ↦ hq (h ▸ i.2)
    simp [hq, kroneckerDelta_of_ne hqi]

private theorem support_smul_kroneckerDelta {c : ℝ} (hc : c ≠ 0) (i : Λ) :
    Function.support (c • kroneckerDelta i) = {i} := by
  ext q
  by_cases hq : q = i
  · subst hq; simp [hc]
  · simp [kroneckerDelta_of_ne hq, hq]

private theorem summable_of_subtype_support {α : Type*} {f : α → ℝ} {s : Set α}
    (hsupp : Function.support f ⊆ s) (hs : Summable fun x : s ↦ f x.1) :
    Summable f := by
  have hind : s.indicator f = f := Set.indicator_eq_self.mpr hsupp
  have hs' : Summable (f ∘ ((↑) : s → α)) := hs
  rwa [summable_subtype_iff_indicator, hind] at hs'

private theorem tsum_subtype_congr_of_vanish {α : Type*} (f : α → ℝ) (p₁ p₂ : α → Prop)
    (h : ∀ a, f a ≠ 0 → (p₁ a ↔ p₂ a)) :
    (∑' x : Subtype p₁, f x.1) = ∑' x : Subtype p₂, f x.1 := by
  let s₁ : Set α := {a | p₁ a}
  let s₂ : Set α := {a | p₂ a}
  change (∑' x : s₁, f x.1) = ∑' x : s₂, f x.1
  rw [tsum_subtype, tsum_subtype]
  congr 1; ext a
  by_cases ha₁ : a ∈ s₁
  · by_cases hfa : f a = 0
    · by_cases ha₂ : a ∈ s₂ <;> simp [ha₁, ha₂, hfa]
    · have ha₂ : a ∈ s₂ := (h a hfa).mp ha₁
      simp [ha₁, ha₂]
  · by_cases ha₂ : a ∈ s₂
    · have hfa : f a = 0 := by by_contra hne; exact ha₁ ((h a hne).mpr ha₂)
      simp [ha₁, ha₂, hfa]
    · simp [ha₁, ha₂]

private theorem abs_tsum_sub_sum_le {α : Type*} {f : α → ℝ} (hf : Summable fun a ↦ |f a|)
    (F : Finset α) :
    |(∑' a, f a) - ∑ a ∈ F, f a| ≤ ∑' a : ↥(F : Set α)ᶜ, |f a.1| := by
  have hf_sum : Summable f :=
    Summable.of_norm_bounded hf fun a ↦ le_of_eq (Real.norm_eq_abs (f a))
  have hsplit := hf_sum.sum_add_tsum_compl (s := F)
  have hsub : (∑' a, f a) - ∑ a ∈ F, f a = ∑' a : ↥(F : Set α)ᶜ, f a.1 := by linarith
  rw [hsub, ← Real.norm_eq_abs]
  have hs : Summable fun a : ↥(F : Set α)ᶜ ↦ |f a.1| := hf.comp_injective Subtype.val_injective
  have hf_compl : Summable fun a : ↥(F : Set α)ᶜ ↦ ‖f a.1‖ :=
    hs.congr fun a ↦ (Real.norm_eq_abs (f a.1)).symm
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_compl

private theorem deriv_nonneg_of_Ioo_right {g : ℝ → ℝ} {g' δ : ℝ} (hg : HasDerivAt g g' 0)
    (hδ : 0 < δ) (hmin : ∀ s ∈ Set.Ioo 0 δ, g 0 ≤ g s) :
    0 ≤ g' := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) (𝓝[>] 0) (𝓝 g') :=
    hg.tendsto_slope_zero_right
  refine ge_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht.1)) (sub_nonneg.mpr (hmin t ht))

private theorem deriv_nonpos_of_Ioo_left {g : ℝ → ℝ} {g' δ : ℝ} (hg : HasDerivAt g g' 0)
    (hδ : 0 < δ) (hmin : ∀ s ∈ Set.Ioo (-δ) 0, g 0 ≤ g s) :
    g' ≤ 0 := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) (𝓝[<] 0) (𝓝 g') :=
    hg.tendsto_slope_zero_left
  refine le_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt ht.2))
    (sub_nonneg.mpr (hmin t ht))

private theorem continuous_restrict_extend (u₀ : Λ → ℝ) (S B : Finset Λ) :
    Continuous fun x : S → ℝ ↦ B.restrict (u₀ + extendFromFinset S x) := by
  refine continuous_pi fun q ↦ ?_
  have heq : (fun x : S → ℝ ↦ B.restrict (u₀ + extendFromFinset S x) q) =
      fun x : S → ℝ ↦ u₀ q.1 + extendFromFinset S x q.1 := by
    rfl
  rw [heq]
  refine continuous_const.add ?_
  by_cases hq : q.1 ∈ S
  · have hmem : (fun x : S → ℝ ↦ extendFromFinset S x q.1) =
        fun x : S → ℝ ↦ x (⟨q.1, hq⟩ : S) := by
      ext x
      exact extendFromFinset_mem x hq
    rw [hmem]
    exact continuous_apply (⟨q.1, hq⟩ : S)
  · have hnot : (fun x : S → ℝ ↦ extendFromFinset S x q.1) = fun _ : S → ℝ ↦ 0 := by
      ext x
      exact extendFromFinset_notMem x hq
    rw [hnot]
    exact continuous_const

private theorem continuous_cluster_extend {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (u₀ : Λ → ℝ) (S : Finset Λ) :
    Continuous fun x : S → ℝ ↦ H B (B.restrict (u₀ + extendFromFinset S x)) :=
  hC2.continuous.comp (continuous_restrict_extend u₀ S B)

private theorem continuous_sitePartialDeriv_extend {H : InteractionPotential Λ} {B : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (j : Λ) (u₀ : Λ → ℝ) (S : Finset Λ) :
    Continuous fun x : S → ℝ ↦ sitePartialDeriv H B j (u₀ + extendFromFinset S x) := by
  have hDiff : Differentiable ℝ (H B) := hC2.differentiable (by decide)
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (H B)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hC2).2.2
  have heq : (fun x : S → ℝ ↦ sitePartialDeriv H B j (u₀ + extendFromFinset S x)) =
      fun x : S → ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ (clusterCoordCLM B j 1))
        (fderiv ℝ (H B) (B.restrict (u₀ + extendFromFinset S x))) := by
    ext x
    exact sitePartialDeriv_eq_fderiv hDiff j (u₀ + extendFromFinset S x)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
    (hC1.continuous.comp (continuous_restrict_extend u₀ S B))

private theorem cluster_diff_eq_sum_finset {H : InteractionPotential Λ} {B S : Finset Λ}
    (hC2 : ContDiff ℝ 2 (H B)) (u₀ : Λ → ℝ) (x : S → ℝ) :
    H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀) =
      ∑ j ∈ S, extendFromFinset S x j *
        ∫ t in (0 : ℝ)..1, sitePartialDeriv H B j (u₀ + t • extendFromFinset S x) := by
  classical
  rw [cluster_add_sub_eq_sum_integral hC2 u₀ (extendFromFinset S x)]
  let f : Λ → ℝ := fun j ↦ extendFromFinset S x j *
    ∫ t in (0 : ℝ)..1, sitePartialDeriv H B j (u₀ + t • extendFromFinset S x)
  change ∑ j ∈ B, f j = ∑ j ∈ S, f j
  have hB : ∑ j ∈ B, f j = ∑ j ∈ B ∩ S, f j := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun j hjB hjBS ↦ ?_
    have hjS : j ∉ S := fun h ↦ hjBS (Finset.mem_inter.mpr ⟨hjB, h⟩)
    simp [f, hjS]
  have hS : ∑ j ∈ S, f j = ∑ j ∈ B ∩ S, f j := by
    symm
    refine Finset.sum_subset Finset.inter_subset_right fun j hjS hjBS ↦ ?_
    have hjB : j ∉ B := fun h ↦ hjBS (Finset.mem_inter.mpr ⟨h, hjS⟩)
    simp [f, sitePartialDeriv_eq_zero_of_notMem H hjB]
  exact hB.trans hS.symm

end FerromagneticAntitone

section BoxApproximationEngine

variable {Λ : Type*} [PseudoMetricSpace Λ]

/-- Uniform box tail-decay property for `sitePartialDeriv H B j (u₀ + extendFromFinset S x)`
at every site `j ∈ S` and every radius `R ≥ 0`. -/
private def HasBoxSiteTailDecay (H : InteractionPotential Λ) (u₀ : Λ → ℝ) (S : Finset Λ) : Prop :=
  ∀ (R : ℝ), 0 ≤ R → ∀ j ∈ S,
    (∀ x : S → ℝ, (∀ q : S, |x q| ≤ R) →
      Summable fun B : Finset Λ ↦ |sitePartialDeriv H B j (u₀ + extendFromFinset S x)|) ∧
    TendstoUniformlyOn
      (fun (L : ℝ) (x : S → ℝ) ↦
        ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 j (u₀ + extendFromFinset S x)|)
      (fun _ ↦ (0 : ℝ)) atTop {x : S → ℝ | ∀ q : S, |x q| ≤ R}

private theorem continuous_eulerLagrange_on_box (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B))
    {u₀ : Λ → ℝ} {S : Finset Λ} (hBox : HasBoxSiteTailDecay H u₀ S)
    {j : Λ} (hj : j ∈ S) :
    Continuous fun x : S → ℝ ↦ eulerLagrangeOp H j (u₀ + extendFromFinset S x) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := (∑ q : S, |x₀ q|) + 1
  have hR : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
  let box : Set (S → ℝ) := {x : S → ℝ | ∀ q : S, |x q| ≤ R}
  obtain ⟨hSum, hTail⟩ := hBox R hR j hj
  let F : ℝ → Finset (Finset Λ) := fun L ↦ (finite_clusters_of_diam_lt hBalls {j} L).toFinset
  let approx : ℝ → (S → ℝ) → ℝ := fun L x ↦
    ∑ B ∈ F L, sitePartialDeriv H B j (u₀ + extendFromFinset S x)
  have hunif : TendstoUniformlyOn approx
      (fun x : S → ℝ ↦ eulerLagrangeOp H j (u₀ + extendFromFinset S x)) atTop box := by
    rw [Metric.tendstoUniformlyOn_iff] at hTail ⊢
    intro ε hε
    filter_upwards [hTail ε hε] with L hL x hx
    have hbd := abs_tsum_sub_sum_le (hSum x hx) (F L)
    have hcongr : (∑' B : ↥(F L : Set (Finset Λ))ᶜ,
          |sitePartialDeriv H B.1 j (u₀ + extendFromFinset S x)|) =
        ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 j (u₀ + extendFromFinset S x)| := by
      refine tsum_subtype_congr_of_vanish
        (fun B ↦ |sitePartialDeriv H B j (u₀ + extendFromFinset S x)|)
        (fun B ↦ B ∈ (F L : Set (Finset Λ))ᶜ)
        (fun B ↦ L ≤ Metric.diam (B : Set Λ)) fun B hne ↦ ?_
      have hjB : j ∈ B := by
        by_contra hnot
        exact hne (by simp [sitePartialDeriv_eq_zero_of_notMem H hnot])
      have hne_inter : ((B : Set Λ) ∩ (({j} : Finset Λ) : Set Λ)).Nonempty :=
        ⟨j, hjB, Finset.mem_coe.mpr (Finset.mem_singleton_self j)⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, not_and, not_lt, F]
      exact ⟨fun h ↦ h hne_inter, fun h _ ↦ h⟩
    rw [Real.dist_eq, eulerLagrangeOp_def]
    have hL_x := hL x hx
    rw [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hL_x
    exact lt_of_le_of_lt (hbd.trans_eq hcongr) hL_x
  have hcont_approx : ∀ L : ℝ, ContinuousOn (approx L) box := fun L ↦
    (continuous_sum_finset (F L) fun B _ ↦
      continuous_sitePartialDeriv_extend (hC2 B) j u₀ S).continuousOn
  have hcont_box : ContinuousOn
      (fun x : S → ℝ ↦ eulerLagrangeOp H j (u₀ + extendFromFinset S x)) box :=
    hunif.continuousOn (Filter.Eventually.of_forall hcont_approx).frequently
  exact hcont_box.continuousAt (box_mem_nhds x₀)

private theorem cluster_tail_bound_on_box {H : InteractionPotential Λ}
    (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B)) {u₀ : Λ → ℝ} {S : Finset Λ}
    {R L δ : ℝ} (hR : 0 ≤ R)
    (hSum : ∀ j ∈ S, ∀ y : S → ℝ, (∀ q : S, |y q| ≤ R) →
      Summable fun B : Finset Λ ↦ |sitePartialDeriv H B j (u₀ + extendFromFinset S y)|)
    (hBound : ∀ j ∈ S, ∀ y : S → ℝ, (∀ q : S, |y q| ≤ R) →
      (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
        |sitePartialDeriv H B.1 j (u₀ + extendFromFinset S y)|) ≤ δ)
    {x : S → ℝ} (hx : ∀ q : S, |x q| ≤ R)
    (E : Finset {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)}) :
    (∑ b ∈ E,
      |H b.1 (b.1.restrict (u₀ + extendFromFinset S x)) - H b.1 (b.1.restrict u₀)|) ≤
      (S.card : ℝ) * (R * δ) := by
  let φ := extendFromFinset S x
  have hterm : ∀ b : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
      |H b.1 (b.1.restrict (u₀ + φ)) - H b.1 (b.1.restrict u₀)| ≤
        ∑ j ∈ S, R * ∫ t in (0 : ℝ)..1, |sitePartialDeriv H b.1 j (u₀ + t • φ)| := by
    intro b
    rw [cluster_diff_eq_sum_finset (hC2 b.1) u₀ x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul]
    have hφj : |φ j| ≤ R := by
      simpa [φ, extendFromFinset_mem x hj] using hx ⟨j, hj⟩
    have hint_le : |∫ t in (0 : ℝ)..1, sitePartialDeriv H b.1 j (u₀ + t • φ)| ≤
        ∫ t in (0 : ℝ)..1, |sitePartialDeriv H b.1 j (u₀ + t • φ)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    exact mul_le_mul hφj hint_le (abs_nonneg _) hR
  refine (Finset.sum_le_sum fun b _ ↦ hterm b).trans ?_
  rw [Finset.sum_comm]
  have hcard : (S.card : ℝ) * (R * δ) = ∑ _j ∈ S, R * δ := by
    simp
  rw [hcard]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hR
  have hcont_b : ∀ b : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
      Continuous fun t : ℝ ↦ |sitePartialDeriv H b.1 j (u₀ + t • φ)| := by
    intro b
    have heq : (fun t : ℝ ↦ |sitePartialDeriv H b.1 j (u₀ + t • φ)|) =
        fun t : ℝ ↦ |sitePartialDeriv H b.1 j (u₀ + extendFromFinset S (t • x))| := by
      ext t
      rw [extendFromFinset_smul]
    rw [heq]
    exact ((continuous_sitePartialDeriv_extend (hC2 b.1) j u₀ S).comp
      (continuous_id.smul continuous_const)).abs
  have hsum_int : (∑ b ∈ E, ∫ t in (0 : ℝ)..1, |sitePartialDeriv H b.1 j (u₀ + t • φ)|) =
      ∫ t in (0 : ℝ)..1, ∑ b ∈ E, |sitePartialDeriv H b.1 j (u₀ + t • φ)| :=
    (intervalIntegral_finset_sum_local E fun b _ ↦ hcont_b b).symm
  rw [hsum_int]
  have hle_δ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ b ∈ E, |sitePartialDeriv H b.1 j (u₀ + t • φ)|) ≤ δ := by
    intro t ht
    have htx : ∀ q : S, |(t • x) q| ≤ R := by
      intro q
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hx q)
    have hsum_sub : Summable fun b : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)} ↦
        |sitePartialDeriv H b.1 j (u₀ + extendFromFinset S (t • x))| :=
      (hSum j hj (t • x) htx).subtype fun B ↦ L ≤ Metric.diam (B : Set Λ)
    have hle_tsum : (∑ b ∈ E, |sitePartialDeriv H b.1 j (u₀ + extendFromFinset S (t • x))|) ≤
        ∑' b : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H b.1 j (u₀ + extendFromFinset S (t • x))| :=
      hsum_sub.sum_le_tsum E fun _ _ ↦ abs_nonneg _
    simpa only [extendFromFinset_smul, φ] using hle_tsum.trans (hBound j hj (t • x) htx)
  have hcont_sum : Continuous fun t : ℝ ↦ ∑ b ∈ E, |sitePartialDeriv H b.1 j (u₀ + t • φ)| :=
    continuous_sum_finset E fun b _ ↦ hcont_b b
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hcont_sum.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hle_δ
  simpa [intervalIntegral.integral_const] using hmono

private theorem summable_and_unif_localEnergy_on_box (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B))
    {u₀ : Λ → ℝ} {S : Finset Λ} (hBox : HasBoxSiteTailDecay H u₀ S)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ x : S → ℝ, (∀ q : S, |x q| ≤ R) →
      Summable fun B : Finset Λ ↦
        |H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀)|) ∧
    TendstoUniformlyOn
      (fun (L : ℝ) (x : S → ℝ) ↦
        ∑ B ∈ (finite_clusters_of_diam_lt hBalls S L).toFinset,
          (H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀)))
      (localEnergy H u₀ S) atTop {x : S → ℝ | ∀ q : S, |x q| ≤ R} := by
  classical
  let box : Set (S → ℝ) := {x : S → ℝ | ∀ q : S, |x q| ≤ R}
  have hSum_part : ∀ j ∈ S, ∀ y ∈ box,
      Summable fun B : Finset Λ ↦ |sitePartialDeriv H B j (u₀ + extendFromFinset S y)| :=
    fun j hj y hy ↦ (hBox R hR j hj).1 y hy
  have hEv : ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ j ∈ S, ∀ y ∈ box,
      (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
        |sitePartialDeriv H B.1 j (u₀ + extendFromFinset S y)|) ≤ δ := by
    intro δ hδ
    refine finset_eventually_all S fun j hj ↦ ?_
    have hTail := (Metric.tendstoUniformlyOn_iff.mp (hBox R hR j hj).2) δ hδ
    filter_upwards [hTail] with L hL y hy
    have hLy := hL y hy
    rw [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hLy
    exact le_of_lt hLy
  have hSummable_box : ∀ x ∈ box,
      Summable fun B : Finset Λ ↦
        |H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀)| := by
    intro x hx
    obtain ⟨L₁, hL₁⟩ := (hEv 1 zero_lt_one).exists
    let g : Finset Λ → ℝ := fun B ↦
      |H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀)|
    have htail_sum : Summable fun b : {B : Finset Λ // L₁ ≤ Metric.diam (B : Set Λ)} ↦ g b.1 :=
      summable_of_sum_le (fun _ ↦ abs_nonneg _) fun E ↦
        cluster_tail_bound_on_box hC2 hR hSum_part hL₁ hx E
    let F₁ : Finset (Finset Λ) := (finite_clusters_of_diam_lt hBalls S L₁).toFinset
    let sTail : Set (Finset Λ) := {B : Finset Λ | L₁ ≤ Metric.diam (B : Set Λ)}
    let hInd : Finset Λ → ℝ := sTail.indicator g
    have hInd_sum : Summable hInd := by
      have hs : Summable (g ∘ ((↑) : sTail → Finset Λ)) := htail_sum
      exact summable_subtype_iff_indicator.mp hs
    refine Summable.of_norm_bounded_eventually hInd_sum ?_
    rw [Filter.eventually_cofinite]
    refine F₁.finite_toSet.subset fun B hB ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at hB
    by_contra hnotF₁
    apply hB
    by_cases hL : B ∈ sTail
    · dsimp only [hInd]
      rw [Set.indicator_of_mem hL]
    · have hlt : Metric.diam (B : Set Λ) < L₁ := not_le.mp hL
      have hdisj : ¬ ((B : Set Λ) ∩ Function.support (extendFromFinset S x)).Nonempty := by
        intro ⟨q, hqB, hqφ⟩
        have hqS : q ∈ (S : Set Λ) := support_extendFromFinset_subset S x hqφ
        apply hnotF₁
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, F₁]
        exact ⟨⟨q, hqB, hqS⟩, hlt⟩
      have h0 := cluster_energy_diff_eq_zero_of_disjoint_support H u₀ hdisj
      have hdiff0 : H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀) = 0 := by
        linarith
      dsimp only [hInd]
      rw [Set.indicator_of_notMem hL, hdiff0, abs_zero]
  refine ⟨hSummable_box, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let denom : ℝ := (S.card : ℝ) * R + 1
  have hdenom_pos : 0 < denom :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hR) zero_lt_one
  let δ : ℝ := ε / (2 * denom)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hdenom_pos)
  filter_upwards [hEv δ hδ_pos] with L hL x hx
  let g : Finset Λ → ℝ := fun B ↦
    H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀)
  have hloc_eq : localEnergy H u₀ S x = ∑' B : Finset Λ, g B := by
    rw [localEnergy_def, energyDiff_def, ← tsum_neg]
    have hneg_eq : (fun B : {B : Finset Λ // ((B : Set Λ) ∩ (S : Set Λ)).Nonempty} ↦
          -(H B.1 (B.1.restrict u₀) - H B.1 (B.1.restrict (u₀ + extendFromFinset S x)))) =
        fun B ↦ g B.1 := by ext B; simp [g]
    have hvan : ∀ B : Finset Λ, ¬ ((B : Set Λ) ∩ (S : Set Λ)).Nonempty → g B = 0 := fun B hnot ↦ by
      have h0 := cluster_energy_diff_eq_zero_of_disjoint_support H u₀
        (fun ⟨q, hqB, hqφ⟩ ↦ hnot ⟨q, hqB, support_extendFromFinset_subset S x hqφ⟩)
      dsimp [g]; linarith
    rw [hneg_eq]
    refine tsum_subtype_eq_of_support_subset
      (s := {B : Finset Λ | ((B : Set Λ) ∩ (S : Set Λ)).Nonempty}) fun B hB ↦ ?_
    by_contra hnot; exact hB (hvan B hnot)
  let FL : Finset (Finset Λ) := (finite_clusters_of_diam_lt hBalls S L).toFinset
  have hbd := abs_tsum_sub_sum_le (hSummable_box x hx) FL
  have hcongr : (∑' B : ↥(FL : Set (Finset Λ))ᶜ, |g B.1|) =
      ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)}, |g B.1| := by
    refine tsum_subtype_congr_of_vanish (fun B ↦ |g B|) (fun B ↦ B ∈ (FL : Set (Finset Λ))ᶜ)
      (fun B ↦ L ≤ Metric.diam (B : Set Λ)) fun B hne ↦ ?_
    have hne_S : ((B : Set Λ) ∩ (S : Set Λ)).Nonempty := by
      by_contra hnot
      have h0 := cluster_energy_diff_eq_zero_of_disjoint_support H u₀
        (fun ⟨q, hqB, hqφ⟩ ↦ hnot ⟨q, hqB, support_extendFromFinset_subset S x hqφ⟩)
      exact hne (by simp [show g B = 0 by dsimp [g]; linarith])
    simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, not_and, not_lt, FL]
    exact ⟨fun h ↦ h hne_S, fun h _ ↦ h⟩
  have htsum_le : (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)}, |g B.1|) ≤
      (S.card : ℝ) * (R * δ) :=
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) fun E ↦
      cluster_tail_bound_on_box hC2 hR hSum_part hL hx E
  have hcalc : (S.card : ℝ) * (R * δ) < ε := by
    have h1 : (S.card : ℝ) * (R * δ) = ((S.card : ℝ) * R) * (ε / (2 * denom)) := by ring
    have h2 : (S.card : ℝ) * R < 2 * denom := by
      dsimp [denom]
      linarith [mul_nonneg (Nat.cast_nonneg S.card) hR]
    rw [h1, mul_div_assoc', div_lt_iff₀ (mul_pos two_pos hdenom_pos)]
    nlinarith
  rw [Real.dist_eq, hloc_eq]
  exact lt_of_le_of_lt (hbd.trans (hcongr.trans_le htsum_le)) hcalc

private theorem continuous_localEnergy_of_boxDecay (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B))
    {u₀ : Λ → ℝ} {S : Finset Λ} (hBox : HasBoxSiteTailDecay H u₀ S) :
    Continuous (localEnergy H u₀ S) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  let R : ℝ := (∑ q : S, |x₀ q|) + 1
  have hR : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
  let box : Set (S → ℝ) := {x : S → ℝ | ∀ q : S, |x q| ≤ R}
  have hunif := (summable_and_unif_localEnergy_on_box hBalls hC2 hBox hR).2
  have hcont_approx : ∀ L : ℝ, ContinuousOn
      (fun x : S → ℝ ↦ ∑ B ∈ (finite_clusters_of_diam_lt hBalls S L).toFinset,
        (H B (B.restrict (u₀ + extendFromFinset S x)) - H B (B.restrict u₀))) box :=
    fun L ↦ (continuous_sum_finset _ fun B _ ↦
      (continuous_cluster_extend (hC2 B) u₀ S).sub continuous_const).continuousOn
  have hcont_box : ContinuousOn (localEnergy H u₀ S) box :=
    hunif.continuousOn (Filter.Eventually.of_forall hcont_approx).frequently
  exact hcont_box.continuousAt (box_mem_nhds x₀)

private theorem hasDerivAt_localEnergy_of_boxDecay [DecidableEq Λ]
    (hBalls : HasFiniteMetricBalls Λ) {H : InteractionPotential Λ}
    (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B)) {u₀ : Λ → ℝ} {S : Finset Λ}
    (hBox : HasBoxSiteTailDecay H u₀ S) (x : S → ℝ) (i : S) :
    HasDerivAt (fun s : ℝ ↦ localEnergy H u₀ S (x + s • Pi.single i 1))
      (eulerLagrangeOp H i.1 (u₀ + extendFromFinset S x)) 0 := by
  classical
  let R : ℝ := (∑ q : S, |x q|) + 1
  have hR : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
  let box : Set (S → ℝ) := {y : S → ℝ | ∀ q : S, |y q| ≤ R}
  let e_i : S → ℝ := Pi.single i 1
  have hline_mem : ∀ s ∈ Set.Icc (-1 : ℝ) 1, x + s • e_i ∈ box := by
    intro s hs q
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have hq_le : |x q| ≤ ∑ r : S, |x r| :=
      Finset.single_le_sum (fun r _ ↦ abs_nonneg (x r)) (Finset.mem_univ q)
    have hsingle_abs : |e_i q| ≤ 1 := by
      by_cases hqi : q = i
      · subst hqi; simp [e_i]
      · simp [e_i, Pi.single_eq_of_ne hqi]
    have hval : (x + s • e_i) q = x q + s * e_i q := rfl
    rw [hval]
    have htri : |x q + s * e_i q| ≤ |x q| + |s| * |e_i q| := by
      simpa [abs_mul] using abs_add_le (x q) (s * e_i q)
    nlinarith [abs_nonneg s]
  have hx_mem : x ∈ box := by
    simpa using hline_mem 0 ⟨by norm_num, by norm_num⟩
  let G : ℝ → ℝ := fun τ ↦ eulerLagrangeOp H i.1 (u₀ + extendFromFinset S (x + τ • e_i))
  have hG_cont : Continuous G :=
    (continuous_eulerLagrange_on_box hBalls hC2 hBox i.2).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hftc_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      localEnergy H u₀ S (x + s • e_i) = localEnergy H u₀ S x + ∫ τ in (0 : ℝ)..s, G τ := by
    intro s hs
    let FS : ℝ → Finset (Finset Λ) := fun L ↦ (finite_clusters_of_diam_lt hBalls S L).toFinset
    let Fi : ℝ → Finset (Finset Λ) := fun L ↦ (finite_clusters_of_diam_lt hBalls {i.1} L).toFinset
    let partE : ℝ → (S → ℝ) → ℝ := fun L y ↦
      ∑ B ∈ FS L, (H B (B.restrict (u₀ + extendFromFinset S y)) - H B (B.restrict u₀))
    let partG : ℝ → ℝ → ℝ := fun L τ ↦
      ∑ B ∈ FS L, sitePartialDeriv H B i.1 (u₀ + extendFromFinset S (x + τ • e_i))
    have hstep_L : ∀ L : ℝ,
        partE L (x + s • e_i) - partE L x = ∫ τ in (0 : ℝ)..s, partG L τ := by
      intro L
      have hder_B : ∀ (B : Finset Λ) (τ : ℝ),
          HasDerivAt (fun r : ℝ ↦
              H B (B.restrict (u₀ + extendFromFinset S (x + r • e_i))) - H B (B.restrict u₀))
            (sitePartialDeriv H B i.1 (u₀ + extendFromFinset S (x + τ • e_i))) τ := by
        intro B τ
        have hlin : ∀ r : ℝ,
            u₀ + extendFromFinset S (x + r • e_i) =
              (u₀ + extendFromFinset S x) + r • kroneckerDelta i.1 := by
          intro r
          dsimp only [e_i]
          rw [extendFromFinset_add, extendFromFinset_smul, extendFromFinset_single, smul_smul,
            mul_one, add_assoc]
        have hd := (hasDerivAt_cluster_line (hC2 B) (u₀ + extendFromFinset S x)
          (kroneckerDelta i.1) τ).sub_const (H B (B.restrict u₀))
        simp_rw [← hlin] at hd
        convert hd using 1
        by_cases hiB : i.1 ∈ B
        · symm
          rw [Finset.sum_eq_single i.1]
          · simp
          · intro b _ hbi
            simp [kroneckerDelta_of_ne hbi]
          · intro hnot
            exact False.elim (hnot hiB)
        · rw [sitePartialDeriv_eq_zero_of_notMem H hiB]
          symm
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hbi : b ≠ i.1 := fun h ↦ hiB (h ▸ hb)
          simp [kroneckerDelta_of_ne hbi]
      have hder_sum : ∀ τ ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun r : ℝ ↦ partE L (x + r • e_i)) (partG L τ) τ := by
        intro τ _
        have hd := HasDerivAt.sum fun B (_ : B ∈ FS L) ↦ hder_B B τ
        convert hd using 1
        ext r; simp [partE]
      have hcont_partG : Continuous (partG L) :=
        continuous_sum_finset (FS L) fun B _ ↦
          (continuous_sitePartialDeriv_extend (hC2 B) i.1 u₀ S).comp
            (continuous_const.add (continuous_id.smul continuous_const))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder_sum
        (hcont_partG.intervalIntegrable 0 s)
      simpa using hftc.symm
    have hpartG_eq_Fi : ∀ (L τ : ℝ),
        partG L τ =
          ∑ B ∈ Fi L, sitePartialDeriv H B i.1 (u₀ + extendFromFinset S (x + τ • e_i)) := by
      intro L τ
      symm
      refine Finset.sum_subset ?_ ?_
      · intro B hB
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Fi, FS] at hB ⊢
        rcases hB with ⟨⟨q, hqB, hqi⟩, hdiam⟩
        have hq_eq : q = i.1 := Finset.mem_singleton.mp (Finset.mem_coe.mp hqi)
        exact ⟨⟨q, hqB, hq_eq ▸ i.2⟩, hdiam⟩
      · intro B hBFS hnotFi
        have hinotB : i.1 ∉ B := by
          intro hiB
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, FS, Fi] at hnotFi hBFS
          exact hnotFi ⟨⟨i.1, hiB, Finset.mem_coe.mpr (Finset.mem_singleton_self i.1)⟩, hBFS.2⟩
        exact sitePartialDeriv_eq_zero_of_notMem H hinotB _
    have hunif_E := (summable_and_unif_localEnergy_on_box hBalls hC2 hBox hR).2
    have hlim_lhs : Tendsto (fun L : ℝ ↦ partE L (x + s • e_i) - partE L x) atTop
        (𝓝 (localEnergy H u₀ S (x + s • e_i) - localEnergy H u₀ S x)) :=
      (hunif_E.tendsto_at (hline_mem s hs)).sub (hunif_E.tendsto_at hx_mem)
    obtain ⟨hSum_i, hTail_i⟩ := hBox R hR i.1 i.2
    have hlim_rhs : Tendsto (fun L : ℝ ↦ ∫ τ in (0 : ℝ)..s, partG L τ) atTop
        (𝓝 (∫ τ in (0 : ℝ)..s, G τ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (|s| + 1)
      have hδ : 0 < δ := div_pos hε (add_pos_of_nonneg_of_pos (abs_nonneg s) zero_lt_one)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hTail_i) δ hδ] with L hL
      have hcont_pG : Continuous (partG L) :=
        continuous_sum_finset (FS L) fun B _ ↦
          (continuous_sitePartialDeriv_extend (hC2 B) i.1 u₀ S).comp
            (continuous_const.add (continuous_id.smul continuous_const))
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcont_pG.intervalIntegrable 0 s)
        (hG_cont.intervalIntegrable 0 s)]
      have hpt_bd : ∀ τ ∈ Set.uIoc (0 : ℝ) s, ‖partG L τ - G τ‖ ≤ δ := by
        intro τ hτ
        have hτ_uIcc : τ ∈ Set.uIcc (0 : ℝ) s := Set.uIoc_subset_uIcc hτ
        have hτ_Icc : τ ∈ Set.Icc (-1 : ℝ) 1 := by
          have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          exact (uIcc_subset_Icc h0 hs) hτ_uIcc
        have hy_mem := hline_mem τ hτ_Icc
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_sub_comm, hpartG_eq_Fi L τ, eulerLagrangeOp_def]
        have hbd := abs_tsum_sub_sum_le (hSum_i _ hy_mem) (Fi L)
        have hcongr : (∑' B : ↥(Fi L : Set (Finset Λ))ᶜ,
              |sitePartialDeriv H B.1 i.1 (u₀ + extendFromFinset S (x + τ • e_i))|) =
            ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
              |sitePartialDeriv H B.1 i.1 (u₀ + extendFromFinset S (x + τ • e_i))| := by
          refine tsum_subtype_congr_of_vanish
            (fun B ↦ |sitePartialDeriv H B i.1 (u₀ + extendFromFinset S (x + τ • e_i))|)
            (fun B ↦ B ∈ (Fi L : Set (Finset Λ))ᶜ)
            (fun B ↦ L ≤ Metric.diam (B : Set Λ)) fun B hne ↦ ?_
          have hiB : i.1 ∈ B := by
            by_contra hnot
            exact hne (by simp [sitePartialDeriv_eq_zero_of_notMem H hnot])
          have hne_inter : ((B : Set Λ) ∩ (({i.1} : Finset Λ) : Set Λ)).Nonempty :=
            ⟨i.1, hiB, Finset.mem_coe.mpr (Finset.mem_singleton_self i.1)⟩
          simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
            Set.mem_ofPred_eq, not_and, not_lt, Fi]
          exact ⟨fun h ↦ h hne_inter, fun h _ ↦ h⟩
        have hL_y := hL _ hy_mem
        rw [Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hL_y
        exact (hbd.trans_eq hcongr).trans (le_of_lt hL_y)
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
      rw [Real.norm_eq_abs, sub_zero] at hint_norm
      have hcalc : δ * |s| < ε := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg s) zero_lt_one)]
        linarith
      exact lt_of_le_of_lt hint_norm hcalc
    have hlim_rhs' : Tendsto (fun L : ℝ ↦ partE L (x + s • e_i) - partE L x) atTop
        (𝓝 (∫ τ in (0 : ℝ)..s, G τ)) := by simpa only [hstep_L] using hlim_rhs
    linarith [tendsto_nhds_unique hlim_lhs hlim_rhs']
  have hder_int :
      HasDerivAt (fun s : ℝ ↦ localEnergy H u₀ S x + ∫ τ in (0 : ℝ)..s, G τ) (G 0) 0 := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hG_cont.intervalIntegrable 0 0) (hG_cont.stronglyMeasurableAtFilter volume (𝓝 0))
      hG_cont.continuousAt).const_add (localEnergy H u₀ S x)
  have hG0 : G 0 = eulerLagrangeOp H i.1 (u₀ + extendFromFinset S x) := by simp [G]
  rw [← hG0]
  refine hder_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs
  exact hftc_eq s ⟨le_of_lt hs.1, le_of_lt hs.2⟩

end BoxApproximationEngine

section RayAndSingletonVariational

variable {Λ : Type*} [PseudoMetricSpace Λ]

/-- Two-ray uniform tail decay for single-site perturbations `u β + c • kroneckerDelta i`
on `c ∈ [-K, K]` (`0 < K`), deduced solely from `IsCompactSupportSummable`. -/
private theorem ray_interval_tail_decay {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hComp : IsCompactSupportSummable H u) (β : ℝ) (i : Λ) {K : ℝ} (hK : 0 < K) :
    (∀ c ∈ Set.Icc (-K) K,
      Summable fun B : Finset Λ ↦ |sitePartialDeriv H B i (u β + c • kroneckerDelta i)|) ∧
    TendstoUniformlyOn
      (fun (L : ℝ) (c : ℝ) ↦
        ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 i (u β + c • kroneckerDelta i)|)
      (fun _ ↦ (0 : ℝ)) atTop (Set.Icc (-K) K) := by
  let φPos : Λ → ℝ := K • kroneckerDelta i
  let φNeg : Λ → ℝ := (-K) • kroneckerDelta i
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have hnegK_ne : -K ≠ 0 := neg_ne_zero.mpr hK_ne
  have hsuppPos : Function.support φPos = {i} := support_smul_kroneckerDelta hK_ne i
  have hsuppNeg : Function.support φNeg = {i} := support_smul_kroneckerDelta hnegK_ne i
  have hfinPos : (Function.support φPos).Finite := hsuppPos ▸ Set.finite_singleton i
  have hfinNeg : (Function.support φNeg).Finite := hsuppNeg ▸ Set.finite_singleton i
  have hSegPos := isCompactSupportSummable_iff.mp hComp φPos hfinPos
  have hSegNeg := isCompactSupportSummable_iff.mp hComp φNeg hfinNeg
  obtain ⟨hSumPos, _, hTailPos, _⟩ := hasUniformSegmentTailDecay_iff.mp hSegPos β i i
  obtain ⟨hSumNeg, _, hTailNeg, _⟩ := hasUniformSegmentTailDecay_iff.mp hSegNeg β i i
  have hray : ∀ c ∈ Set.Icc (-K) K,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, c • kroneckerDelta i = t • φPos) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, c • kroneckerDelta i = t • φNeg) := by
    intro c hc
    by_cases hc0 : 0 ≤ c
    · left
      refine ⟨c / K, ⟨div_nonneg hc0 (le_of_lt hK), (div_le_one hK).mpr hc.2⟩, ?_⟩
      dsimp [φPos]
      rw [smul_smul, div_mul_cancel₀ c hK_ne]
    · right
      push Not at hc0
      refine ⟨(-c) / K, ⟨div_nonneg (by linarith) (le_of_lt hK),
        (div_le_one hK).mpr (by linarith [hc.1])⟩, ?_⟩
      dsimp [φNeg]
      have hmul : ((-c) / K) * (-K) = c := by field_simp [hK_ne]
      rw [smul_smul, hmul]
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases hray c hc with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · rw [heq]
      refine summable_of_subtype_support
        (s := {B : Finset Λ | ((B : Set Λ) ∩ Function.support φPos).Nonempty}) ?_ (hSumPos t ht)
      intro B hB
      have hiB : i ∈ B := by
        by_contra hnot
        exact hB (by simp [sitePartialDeriv_eq_zero_of_notMem H hnot])
      exact ⟨i, hiB, hsuppPos.symm ▸ Set.mem_singleton i⟩
    · rw [heq]
      refine summable_of_subtype_support
        (s := {B : Finset Λ | ((B : Set Λ) ∩ Function.support φNeg).Nonempty}) ?_ (hSumNeg t ht)
      intro B hB
      have hiB : i ∈ B := by
        by_contra hnot
        exact hB (by simp [sitePartialDeriv_eq_zero_of_notMem H hnot])
      exact ⟨i, hiB, hsuppNeg.symm ▸ Set.mem_singleton i⟩
  · rw [Metric.tendstoUniformlyOn_iff] at hTailPos hTailNeg ⊢
    intro ε hε
    filter_upwards [hTailPos ε hε, hTailNeg ε hε] with L hLP hLN c hc
    rcases hray c hc with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · rw [heq]
      have hcongr : (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
            |sitePartialDeriv H B.1 i (u β + t • φPos)|) =
          ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ) ∧
              ((B : Set Λ) ∩ Function.support φPos).Nonempty},
            |sitePartialDeriv H B.1 i (u β + t • φPos)| := by
        refine tsum_subtype_congr_of_vanish
          (fun B ↦ |sitePartialDeriv H B i (u β + t • φPos)|)
          (fun B ↦ L ≤ Metric.diam (B : Set Λ))
          (fun B ↦ L ≤ Metric.diam (B : Set Λ) ∧
            ((B : Set Λ) ∩ Function.support φPos).Nonempty) fun B hne ↦ ?_
        have hiB : i ∈ B := by
          by_contra hnot
          exact hne (by simp [sitePartialDeriv_eq_zero_of_notMem H hnot])
        exact ⟨fun h ↦ ⟨h, ⟨i, hiB, hsuppPos.symm ▸ Set.mem_singleton i⟩⟩, fun h ↦ h.1⟩
      rw [hcongr]
      exact hLP t ht
    · rw [heq]
      have hcongr : (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
            |sitePartialDeriv H B.1 i (u β + t • φNeg)|) =
          ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ) ∧
              ((B : Set Λ) ∩ Function.support φNeg).Nonempty},
            |sitePartialDeriv H B.1 i (u β + t • φNeg)| := by
        refine tsum_subtype_congr_of_vanish
          (fun B ↦ |sitePartialDeriv H B i (u β + t • φNeg)|)
          (fun B ↦ L ≤ Metric.diam (B : Set Λ))
          (fun B ↦ L ≤ Metric.diam (B : Set Λ) ∧
            ((B : Set Λ) ∩ Function.support φNeg).Nonempty) fun B hne ↦ ?_
        have hiB : i ∈ B := by
          by_contra hnot
          exact hne (by simp [sitePartialDeriv_eq_zero_of_notMem H hnot])
        exact ⟨fun h ↦ ⟨h, ⟨i, hiB, hsuppNeg.symm ▸ Set.mem_singleton i⟩⟩, fun h ↦ h.1⟩
      rw [hcongr]
      exact hLN t ht

private theorem hasBoxSiteTailDecay_singleton {H : InteractionPotential Λ} {u : ℝ → Λ → ℝ}
    (hComp : IsCompactSupportSummable H u) (β : ℝ) (i₀ : Λ) :
    HasBoxSiteTailDecay H (u β) {i₀} := by
  intro R hR j hj
  have hj_eq : j = i₀ := Finset.mem_singleton.mp hj
  subst hj_eq
  let K : ℝ := R + 1
  have hK : 0 < K := by linarith
  obtain ⟨hSum, hTail⟩ := ray_interval_tail_decay hComp β j hK
  let iSub : ({j} : Finset Λ) := ⟨j, Finset.mem_singleton_self j⟩
  have hext : ∀ x : ({j} : Finset Λ) → ℝ,
      extendFromFinset {j} x = x iSub • kroneckerDelta j := by
    intro x
    ext q
    by_cases hq : q = j
    · subst hq; simp [iSub]
    · have hq_not : q ∉ ({j} : Finset Λ) := by simp [hq]
      simp [hq_not, kroneckerDelta_of_ne hq]
  have hmem_K : ∀ x : ({j} : Finset Λ) → ℝ,
      (∀ q : ({j} : Finset Λ), |x q| ≤ R) → x iSub ∈ Set.Icc (-K) K := by
    intro x hx
    have hxi := abs_le.mp (hx iSub)
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun x hx ↦ hext x ▸ hSum (x iSub) (hmem_K x hx), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hTail ⊢
  intro ε hε
  filter_upwards [hTail ε hε] with L hL x hx
  simp_rw [hext x]
  exact hL (x iSub) (hmem_K x hx)

/-- Every ground state `u β₀` of a `C²` interaction potential `H` satisfying compact-support
summability on a metric site space with finite balls is an equilibrium. -/
theorem isEquilibrium_of_isGroundState (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B))
    {u : ℝ → Λ → ℝ} (hComp : IsCompactSupportSummable H u) {β₀ : ℝ}
    (hGS : IsGroundState H (u β₀)) :
    IsEquilibrium H (u β₀) := by
  classical
  rw [isEquilibrium_iff]
  intro i
  have hBox := hasBoxSiteTailDecay_singleton hComp β₀ i
  have hSum0 := (hBox 0 le_rfl i (Finset.mem_singleton_self i)).1 0 (by simp)
  rw [extendFromFinset_zero, add_zero] at hSum0
  have hSummable_EL : SummableEulerLagrange H i (u β₀) :=
    summableEulerLagrange_iff.mpr
      (Summable.of_norm_bounded hSum0 fun B ↦ le_of_eq (Real.norm_eq_abs _))
  refine ⟨hSummable_EL, ?_⟩
  let iSub : ({i} : Finset Λ) := ⟨i, Finset.mem_singleton_self i⟩
  have hder := hasDerivAt_localEnergy_of_boxDecay hBalls hC2 hBox 0 iSub
  simp only [zero_add, extendFromFinset_zero, add_zero] at hder
  have hmin : ∀ s : ℝ,
      localEnergy H (u β₀) {i} ((0 : ℝ) • Pi.single iSub 1) ≤
        localEnergy H (u β₀) {i} (s • Pi.single iSub 1) := by
    intro s
    simp only [zero_smul, localEnergy_zero]
    let φs := extendFromFinset {i} (s • Pi.single iSub 1)
    have hfin : (Function.support φs).Finite := finite_support_extendFromFinset _ _
    have hsupp : Function.support φs ⊆ (({i} : Finset Λ) : Set Λ) :=
      support_extendFromFinset_subset _ _
    have hle0 : energyDiff H φs (u β₀) (({i} : Finset Λ) : Set Λ) ≤ 0 := by
      rw [energyDiff_eq_support H hsupp]
      exact (isGroundState_iff.mp hGS φs hfin).2
    rw [localEnergy_def]
    linarith
  have hge0 : 0 ≤ eulerLagrangeOp H i (u β₀) :=
    deriv_nonneg_of_Ioo_right hder zero_lt_one fun s _ ↦ hmin s
  have hle0 : eulerLagrangeOp H i (u β₀) ≤ 0 :=
    deriv_nonpos_of_Ioo_left hder zero_lt_one fun s _ ↦ hmin s
  exact le_antisymm hle0 hge0

/-- For a `C²` interaction potential satisfying single-site coercivity (`IsCoerciveInteraction`)
and compact-support summability (`IsCompactSupportSummable`), at every singleton `{i₀}` there
exists a perturbation `φStar` supported in `{i₀}` maximizing `energyDiff H · (u β) {i₀}` and
satisfying `eulerLagrangeOp H i₀ (u β + φStar) = 0`. -/
theorem exists_singleton_maximizer_of_coercive (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hC2 : ∀ B : Finset Λ, ContDiff ℝ 2 (H B))
    {u : ℝ → Λ → ℝ} (hComp : IsCompactSupportSummable H u)
    (hCoerc : IsCoerciveInteraction H u) (β : ℝ) (i₀ : Λ) :
    ∃ φStar : Λ → ℝ,
      Function.support φStar ⊆ (({i₀} : Finset Λ) : Set Λ) ∧
      (∀ φ : Λ → ℝ, Function.support φ ⊆ (({i₀} : Finset Λ) : Set Λ) →
        energyDiff H φ (u β) (({i₀} : Finset Λ) : Set Λ) ≤
          energyDiff H φStar (u β) (({i₀} : Finset Λ) : Set Λ)) ∧
      energyDiff H φStar (u β) (({i₀} : Finset Λ) : Set Λ) =
        sSup {energyDiff H φ (u β) (({i₀} : Finset Λ) : Set Λ) |
          (φ : Λ → ℝ) (_ : Function.support φ ⊆ (({i₀} : Finset Λ) : Set Λ))} ∧
      ∀ i ∈ ({i₀} : Finset Λ), eulerLagrangeOp H i (u β + φStar) = 0 := by
  classical
  let S : Finset Λ := {i₀}
  let iSub : S := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hBox := hasBoxSiteTailDecay_singleton hComp β i₀
  have hcont_loc : Continuous (localEnergy H (u β) S) :=
    continuous_localEnergy_of_boxDecay hBalls hC2 hBox
  let f1D : ℝ → ℝ := fun s ↦ localEnergy H (u β) S (s • Pi.single iSub 1)
  have hf1D_cont : Continuous f1D := hcont_loc.comp (continuous_id.smul continuous_const)
  let φ₀ : Λ → ℝ := kroneckerDelta i₀
  have hφ₀_fin : (Function.support φ₀).Finite := finite_support_kroneckerDelta i₀
  have hi₀_mem : i₀ ∈ Function.support φ₀ := by simp [φ₀, support_kroneckerDelta]
  obtain ⟨_, hCoerc_lim⟩ := isCoerciveInteraction_iff.mp hCoerc β φ₀ hφ₀_fin i₀ hi₀_mem
  have hsub_cocompact : Tendsto (fun s : ℝ ↦ s - 1) (cocompact ℝ) (cocompact ℝ) := by
    intro U hU
    obtain ⟨K, hKc, hKU⟩ := Filter.mem_cocompact.mp hU
    have hcont_add : Continuous fun x : ℝ ↦ x + 1 := by fun_prop
    refine Filter.mem_cocompact.mpr ⟨(· + 1) '' K, hKc.image hcont_add, ?_⟩
    intro s hs
    apply hKU
    intro hs1
    exact hs ⟨s - 1, hs1, sub_add_cancel s 1⟩
  have hshift_lim : Tendsto
      (fun s : ℝ ↦ ∑' B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ₀).Nonempty},
        (H B.1 (B.1.restrict (u β + φ₀ + (s - 1) • kroneckerDelta i₀)) -
          H B.1 (B.1.restrict (u β + φ₀))))
      (cocompact ℝ) atTop :=
    hCoerc_lim.comp hsub_cocompact
  have hq_eq : ∀ q : S, q = iSub :=
    fun q ↦ Subtype.ext (Finset.mem_singleton.mp (show q.1 ∈ ({i₀} : Finset Λ) from q.2))
  have hsum_r : ∀ r : ℝ,
      Summable fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ₀).Nonempty} ↦
        H B.1 (B.1.restrict (u β + extendFromFinset S (r • Pi.single iSub 1))) -
          H B.1 (B.1.restrict (u β)) := fun r ↦ by
    have hbx : ∀ q : S, |(r • Pi.single iSub (1 : ℝ)) q| ≤ |r| := fun q ↦ by rw [hq_eq q]; simp
    have hall := (summable_and_unif_localEnergy_on_box hBalls hC2 hBox (abs_nonneg r)).1 _ hbx
    exact (Summable.of_norm_bounded hall fun B ↦ le_of_eq (Real.norm_eq_abs _)).subtype _
  have hf1D_eq : ∀ s : ℝ,
      f1D s = (∑' B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ₀).Nonempty},
          (H B.1 (B.1.restrict (u β + φ₀ + (s - 1) • kroneckerDelta i₀)) -
            H B.1 (B.1.restrict (u β + φ₀)))) + f1D 1 := by
    intro s
    have hsupp_eq : Function.support φ₀ = (S : Set Λ) := by simp [φ₀, S, support_kroneckerDelta]
    have hs_ext : extendFromFinset S (s • Pi.single iSub 1) = s • kroneckerDelta i₀ := by
      rw [extendFromFinset_smul, extendFromFinset_single, smul_smul, mul_one]
    have h1_ext : extendFromFinset S ((1 : ℝ) • Pi.single iSub 1) = φ₀ := by
      rw [extendFromFinset_smul, extendFromFinset_single, smul_smul, mul_one, one_smul]
    have hcfg : u β + φ₀ + (s - 1) • kroneckerDelta i₀ =
        u β + extendFromFinset S (s • Pi.single iSub 1) := by
      rw [hs_ext]; ext q; simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsum_1 := hsum_r 1; rw [h1_ext] at hsum_1
    have htsum_sub := (hsum_r s).tsum_sub hsum_1
    have hterm_eq : (fun B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ₀).Nonempty} ↦
          H B.1 (B.1.restrict (u β + φ₀ + (s - 1) • kroneckerDelta i₀)) -
            H B.1 (B.1.restrict (u β + φ₀))) =
        fun B ↦
          (H B.1 (B.1.restrict (u β + extendFromFinset S (s • Pi.single iSub 1))) -
            H B.1 (B.1.restrict (u β))) -
          (H B.1 (B.1.restrict (u β + φ₀)) - H B.1 (B.1.restrict (u β))) := by
      ext B; rw [hcfg]; ring
    have hf_val : ∀ r : ℝ,
        f1D r = ∑' B : {B : Finset Λ // ((B : Set Λ) ∩ Function.support φ₀).Nonempty},
          (H B.1 (B.1.restrict (u β + extendFromFinset S (r • Pi.single iSub 1))) -
            H B.1 (B.1.restrict (u β))) := fun r ↦ by
      rw [hsupp_eq]
      simp only [f1D, localEnergy_def, energyDiff_def, ← tsum_neg, neg_sub]
    rw [hterm_eq, htsum_sub, hf_val s, hf_val 1, h1_ext]; ring
  have hf1D_lim : Tendsto f1D (cocompact ℝ) atTop :=
    (hshift_lim.atTop_add (tendsto_const_nhds (x := f1D 1))).congr fun s ↦ (hf1D_eq s).symm
  obtain ⟨sStar, hsStar_min⟩ := hf1D_cont.exists_forall_le hf1D_lim
  let xStar : S → ℝ := sStar • Pi.single iSub 1
  let φStar : Λ → ℝ := extendFromFinset S xStar
  have hsupp_star : Function.support φStar ⊆ (S : Set Λ) :=
    support_extendFromFinset_subset S xStar
  have hmax : ∀ φ : Λ → ℝ, Function.support φ ⊆ (S : Set Λ) →
      energyDiff H φ (u β) (S : Set Λ) ≤ energyDiff H φStar (u β) (S : Set Λ) := by
    intro φ hsupp
    have hres_eq : S.restrict φ = (φ i₀) • Pi.single iSub 1 := by
      ext q; rw [hq_eq q]; simp [Finset.restrict, iSub]
    have hle : localEnergy H (u β) S xStar ≤ localEnergy H (u β) S (S.restrict φ) := by
      rw [hres_eq]; exact hsStar_min (φ i₀)
    rw [localEnergy_def, localEnergy_restrict_eq H (u β) hsupp] at hle
    linarith
  have hgr : IsGreatest
      {energyDiff H φ (u β) (S : Set Λ) | (φ : Λ → ℝ) (_ : Function.support φ ⊆ (S : Set Λ))}
      (energyDiff H φStar (u β) (S : Set Λ)) :=
    ⟨⟨φStar, hsupp_star, rfl⟩, fun _ ⟨φ, hsupp, hval⟩ ↦ hval ▸ hmax φ hsupp⟩
  have hel : ∀ i ∈ S, eulerLagrangeOp H i (u β + φStar) = 0 := by
    intro i hi
    have hi_eq : i = i₀ := Finset.mem_singleton.mp hi
    have hder : HasDerivAt (fun s : ℝ ↦ localEnergy H (u β) S (xStar + s • Pi.single iSub 1))
        (eulerLagrangeOp H i₀ (u β + φStar)) 0 :=
      hasDerivAt_localEnergy_of_boxDecay hBalls hC2 hBox xStar iSub
    have hline_min : ∀ t : ℝ,
        localEnergy H (u β) S (xStar + (0 : ℝ) • Pi.single iSub 1) ≤
          localEnergy H (u β) S (xStar + t • Pi.single iSub 1) := by
      intro t
      have hadd : xStar + t • Pi.single iSub 1 = (sStar + t) • Pi.single iSub 1 := by
        dsimp [xStar]; rw [add_smul]
      simp only [zero_smul, add_zero, hadd]
      exact hsStar_min (sStar + t)
    have hge0 : 0 ≤ eulerLagrangeOp H i₀ (u β + φStar) :=
      deriv_nonneg_of_Ioo_right hder zero_lt_one fun t _ ↦ hline_min t
    have hle0 : eulerLagrangeOp H i₀ (u β + φStar) ≤ 0 :=
      deriv_nonpos_of_Ioo_left hder zero_lt_one fun t _ ↦ hline_min t
    exact hi_eq ▸ le_antisymm hle0 hge0
  exact ⟨φStar, hsupp_star, hmax, hgr.csSup_eq.symm, hel⟩

end RayAndSingletonVariational

section FerromagneticLocalVariational

variable {Λ : Type*} [PseudoMetricSpace Λ]

/-- Under the ferromagnetic condition and a monotone family `u : ℝ → Λ → ℝ` sweeping from `-∞`
to `+∞` with compact-support summability, cluster partial derivatives have uniform tail decay on
every finite-support coordinate box `[-R, R]^S`. -/
private theorem hasBoxSiteTailDecay_of_ferromagnetic {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) (S : Finset Λ) (i : Λ)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ x : S → ℝ, (∀ q : S, |x q| ≤ R) →
      Summable fun B : Finset Λ ↦ |sitePartialDeriv H B i (u β₀ + extendFromFinset S x)|) ∧
    TendstoUniformlyOn
      (fun (L : ℝ) (x : S → ℝ) ↦
        ∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 i (u β₀ + extendFromFinset S x)|)
      (fun _ ↦ (0 : ℝ)) atTop {x : S → ℝ | ∀ q : S, |x q| ≤ R} := by
  classical
  let T : Finset Λ := insert i S
  have hEvHi : ∀ᶠ β : ℝ in atTop, β₀ ≤ β ∧ ∀ q ∈ T, u β₀ q + R ≤ u β q :=
    (Filter.eventually_ge_atTop β₀).and
      (finset_eventually_all T fun q _ ↦ (hTop q).eventually_ge_atTop (u β₀ q + R))
  obtain ⟨βHi, hβHi₀, hβHi_val⟩ := hEvHi.exists
  have hEvLo : ∀ᶠ β : ℝ in atBot, β ≤ β₀ ∧ ∀ q ∈ T, u β q ≤ u β₀ q - R :=
    (Filter.eventually_le_atBot β₀).and
      (finset_eventually_all T fun q _ ↦ (hBot q).eventually_le_atBot (u β₀ q - R))
  obtain ⟨βLo, hβLo₀, hβLo_val⟩ := hEvLo.exists
  let K : ℝ := max (|u β₀ i - u βHi i| + R + 1) (|u β₀ i - u βLo i| + R + 1)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨hSumHi, hTailHi⟩ := ray_interval_tail_decay hComp βHi i hK
  obtain ⟨hSumLo, hTailLo⟩ := ray_interval_tail_decay hComp βLo i hK
  let cHi : (S → ℝ) → ℝ := fun x ↦ (u β₀ i + extendFromFinset S x i) - u βHi i
  let cLo : (S → ℝ) → ℝ := fun x ↦ (u β₀ i + extendFromFinset S x i) - u βLo i
  have hc_mem : ∀ x : S → ℝ, (∀ q : S, |x q| ≤ R) →
      cHi x ∈ Set.Icc (-K) K ∧ cLo x ∈ Set.Icc (-K) K := by
    intro x hx
    have hxi : |extendFromFinset S x i| ≤ R := by
      by_cases hiS : i ∈ S
      · simpa [extendFromFinset_mem x hiS] using hx ⟨i, hiS⟩
      · simp [extendFromFinset_notMem x hiS, hR]
    have habsHi : |cHi x| ≤ K := by
      have h1 : |cHi x| ≤ |u β₀ i - u βHi i| + |extendFromFinset S x i| := by
        have heq : cHi x = (u β₀ i - u βHi i) + extendFromFinset S x i := by
          dsimp [cHi]; ring
        rw [heq]
        exact abs_add_le _ _
      have h2 : |u β₀ i - u βHi i| + R + 1 ≤ K := le_max_left _ _
      linarith
    have habsLo : |cLo x| ≤ K := by
      have h1 : |cLo x| ≤ |u β₀ i - u βLo i| + |extendFromFinset S x i| := by
        have heq : cLo x = (u β₀ i - u βLo i) + extendFromFinset S x i := by
          dsimp [cLo]; ring
        rw [heq]
        exact abs_add_le _ _
      have h2 : |u β₀ i - u βLo i| + R + 1 ≤ K := le_max_right _ _
      linarith
    exact ⟨abs_le.mp habsHi, abs_le.mp habsLo⟩
  have hsandwich : ∀ (x : S → ℝ), (∀ q : S, |x q| ≤ R) → ∀ B : Finset Λ,
      |sitePartialDeriv H B i (u β₀ + extendFromFinset S x)| ≤
        |sitePartialDeriv H B i (u βHi + cHi x • kroneckerDelta i)| +
          |sitePartialDeriv H B i (u βLo + cLo x • kroneckerDelta i)| := by
    intro x hx B
    let w := u β₀ + extendFromFinset S x
    let wHi := u βHi + cHi x • kroneckerDelta i
    let wLo := u βLo + cLo x • kroneckerDelta i
    have hdiagHi : w i = wHi i := by
      simp [w, wHi, cHi]
    have hdiagLo : wLo i = w i := by
      simp [w, wLo, cLo]
    have hoffHi : ∀ q ∈ B, q ≠ i → w q ≤ wHi q := by
      intro q _ hqi
      have hwHi_q : wHi q = u βHi q := by simp [wHi, kroneckerDelta_of_ne hqi]
      rw [hwHi_q]
      by_cases hqS : q ∈ S
      · have hxq : extendFromFinset S x q ≤ R := by
          rw [extendFromFinset_mem x hqS]
          exact (le_abs_self _).trans (hx ⟨q, hqS⟩)
        have hHi := hβHi_val q (Finset.mem_insert_of_mem hqS)
        dsimp [w]
        linarith
      · have hxq : extendFromFinset S x q = 0 := extendFromFinset_notMem x hqS
        have hmono_q : u β₀ q ≤ u βHi q := hMono q hβHi₀
        dsimp [w]
        linarith
    have hoffLo : ∀ q ∈ B, q ≠ i → wLo q ≤ w q := by
      intro q _ hqi
      have hwLo_q : wLo q = u βLo q := by simp [wLo, kroneckerDelta_of_ne hqi]
      rw [hwLo_q]
      by_cases hqS : q ∈ S
      · have hxq : -R ≤ extendFromFinset S x q := by
          rw [extendFromFinset_mem x hqS]
          exact (abs_le.mp (hx ⟨q, hqS⟩)).1
        have hLo := hβLo_val q (Finset.mem_insert_of_mem hqS)
        dsimp [w]
        linarith
      · have hxq : extendFromFinset S x q = 0 := extendFromFinset_notMem x hqS
        have hmono_q : u βLo q ≤ u β₀ q := hMono q hβLo₀
        dsimp [w]
        linarith
    have hle1 := sitePartialDeriv_antitone_offDiag hFerro B i hdiagHi hoffHi
    have hle2 := sitePartialDeriv_antitone_offDiag hFerro B i hdiagLo hoffLo
    have hneg : -(|sitePartialDeriv H B i wHi| + |sitePartialDeriv H B i wLo|) ≤
        sitePartialDeriv H B i w := by
      linarith [neg_abs_le (sitePartialDeriv H B i wHi), abs_nonneg (sitePartialDeriv H B i wLo)]
    have hpos : sitePartialDeriv H B i w ≤
        |sitePartialDeriv H B i wHi| + |sitePartialDeriv H B i wLo| := by
      linarith [le_abs_self (sitePartialDeriv H B i wLo), abs_nonneg (sitePartialDeriv H B i wHi)]
    exact abs_le.mpr ⟨hneg, hpos⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hmHi, hmLo⟩ := hc_mem x hx
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hsandwich x hx)
      ((hSumHi (cHi x) hmHi).add (hSumLo (cLo x) hmLo))
  · rw [Metric.tendstoUniformlyOn_iff] at hTailHi hTailLo ⊢
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [hTailHi (ε / 2) hε2, hTailLo (ε / 2) hε2] with L hLHi hLLo x hx
    obtain ⟨hmHi, hmLo⟩ := hc_mem x hx
    have hsHi : Summable fun B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)} ↦
        |sitePartialDeriv H B.1 i (u βHi + cHi x • kroneckerDelta i)| :=
      (hSumHi (cHi x) hmHi).subtype fun B ↦ L ≤ Metric.diam (B : Set Λ)
    have hsLo : Summable fun B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)} ↦
        |sitePartialDeriv H B.1 i (u βLo + cLo x • kroneckerDelta i)| :=
      (hSumLo (cLo x) hmLo).subtype fun B ↦ L ≤ Metric.diam (B : Set Λ)
    have hsW : Summable fun B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)} ↦
        |sitePartialDeriv H B.1 i (u β₀ + extendFromFinset S x)| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun B ↦ hsandwich x hx B.1)
        (hsHi.add hsLo)
    have htsum_le : (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 i (u β₀ + extendFromFinset S x)|) ≤
        (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 i (u βHi + cHi x • kroneckerDelta i)|) +
        (∑' B : {B : Finset Λ // L ≤ Metric.diam (B : Set Λ)},
          |sitePartialDeriv H B.1 i (u βLo + cLo x • kroneckerDelta i)|) := by
      rw [← hsHi.tsum_add hsLo]
      exact hsW.tsum_le_tsum (fun B ↦ hsandwich x hx B.1) (hsHi.add hsLo)
    have hdHi := hLHi (cHi x) hmHi
    have hdLo := hLLo (cLo x) hmLo
    rw [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hdHi hdLo ⊢
    linarith

private theorem hasBoxSiteTailDecay_ferro {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) (S : Finset Λ) :
    HasBoxSiteTailDecay H (u β₀) S :=
  fun _ hR j _ ↦ hasBoxSiteTailDecay_of_ferromagnetic hFerro hMono hTop hBot hComp β₀ S j hR

/-- Under the ferromagnetic condition and a monotone sweeping family `u` satisfying
`IsCompactSupportSummable`, the Euler–Lagrange variational derivative series is summable at every
finitely supported perturbation `u β + φ`. -/
theorem summableEulerLagrange_add_finite_support {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β : ℝ) {φ : Λ → ℝ}
    (hφ : (Function.support φ).Finite) (i : Λ) :
    SummableEulerLagrange H i (u β + φ) := by
  let S : Finset Λ := hφ.toFinset
  have hsupp : Function.support φ ⊆ (S : Set Λ) := by
    intro q hq
    exact Finset.mem_coe.mpr (hφ.mem_toFinset.mpr hq)
  let x : S → ℝ := S.restrict φ
  let R : ℝ := ∑ q : S, |x q|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : ∀ q : S, |x q| ≤ R :=
    fun q ↦ Finset.single_le_sum (fun r _ ↦ abs_nonneg (x r)) (Finset.mem_univ q)
  have hSum := (hasBoxSiteTailDecay_of_ferromagnetic hFerro hMono hTop hBot hComp β S i hR).1 x hx
  rw [extendFromFinset_restrict_self hsupp] at hSum
  exact summableEulerLagrange_iff.mpr
    (Summable.of_norm_bounded hSum fun B ↦ le_of_eq (Real.norm_eq_abs _))

/-- Under the ferromagnetic condition and a monotone sweeping family `u` satisfying
`IsCompactSupportSummable` on a metric site space with finite balls, the cancelled energy
difference series `SummableEnergyDiff H φ (u β) (Function.support φ)` is summable for every
finitely supported `φ : Λ → ℝ`. -/
theorem summableEnergyDiff_of_finite_support (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β : ℝ) {φ : Λ → ℝ}
    (hφ : (Function.support φ).Finite) :
    SummableEnergyDiff H φ (u β) (Function.support φ) := by
  let S : Finset Λ := hφ.toFinset
  have hsupp : Function.support φ ⊆ (S : Set Λ) := by
    intro q hq
    exact Finset.mem_coe.mpr (hφ.mem_toFinset.mpr hq)
  let x : S → ℝ := S.restrict φ
  let R : ℝ := ∑ q : S, |x q|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : ∀ q : S, |x q| ≤ R :=
    fun q ↦ Finset.single_le_sum (fun r _ ↦ abs_nonneg (x r)) (Finset.mem_univ q)
  have hBox := hasBoxSiteTailDecay_ferro hFerro hMono hTop hBot hComp β S
  have hSum := (summable_and_unif_localEnergy_on_box hBalls hFerro.contDiff hBox hR).1 x hx
  rw [extendFromFinset_restrict_self hsupp] at hSum
  have hSum_neg : Summable fun B : Finset Λ ↦
      H B (B.restrict (u β)) - H B (B.restrict (u β + φ)) :=
    Summable.of_norm_bounded hSum fun B ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
  exact summableEnergyDiff_iff.mpr (hSum_neg.subtype _)

/-- Continuity of the finite-volume relative energy `localEnergy H (u β₀) S` on `S → ℝ`. -/
theorem continuous_localEnergy (hBalls : HasFiniteMetricBalls Λ) {H : InteractionPotential Λ}
    (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) (S : Finset Λ) :
    Continuous (localEnergy H (u β₀) S) :=
  continuous_localEnergy_of_boxDecay hBalls hFerro.contDiff
    (hasBoxSiteTailDecay_ferro hFerro hMono hTop hBot hComp β₀ S)

/-- Continuity of `x ↦ eulerLagrangeOp H i (u β₀ + extendFromFinset S x)` on `S → ℝ`. -/
theorem continuous_eulerLagrangeOp_extendFromFinset (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) (S : Finset Λ) (i : Λ) :
    Continuous fun x : S → ℝ ↦ eulerLagrangeOp H i (u β₀ + extendFromFinset S x) := by
  classical
  let T : Finset Λ := insert i S
  have hBox := hasBoxSiteTailDecay_ferro hFerro hMono hTop hBot hComp β₀ T
  have hcontT := continuous_eulerLagrange_on_box hBalls hFerro.contDiff hBox
    (Finset.mem_insert_self i S)
  let emb : (S → ℝ) → (T → ℝ) := fun x q ↦
    if hq : q.1 ∈ S then x (⟨q.1, hq⟩ : S) else 0
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun q ↦ ?_
    by_cases hq : q.1 ∈ S
    · simp only [emb, hq, ↓reduceDIte]
      exact continuous_apply (⟨q.1, hq⟩ : S)
    · simp only [emb, hq, ↓reduceDIte]
      exact continuous_const
  have hemb_ext : ∀ x : S → ℝ, extendFromFinset T (emb x) = extendFromFinset S x := by
    intro x
    ext q
    by_cases hqS : q ∈ S
    · have hqT : q ∈ T := Finset.mem_insert_of_mem hqS
      simp [emb, hqS, hqT]
    · by_cases hqT : q ∈ T
      · simp [emb, hqS, hqT]
      · simp [hqS, hqT]
  have heq : (fun x : S → ℝ ↦ eulerLagrangeOp H i (u β₀ + extendFromFinset S x)) =
      (fun y : T → ℝ ↦ eulerLagrangeOp H i (u β₀ + extendFromFinset T y)) ∘ emb := by
    ext x
    simp [Function.comp, hemb_ext x]
  rw [heq]
  exact hcontT.comp hemb_cont

/-- Coordinate directional derivative of `localEnergy H (u β₀) S` at `x : S → ℝ` along site
`i : S` equals the Euler–Lagrange variational derivative `eulerLagrangeOp H i.1`. -/
theorem hasDerivAt_localEnergy_coord [DecidableEq Λ] (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) (S : Finset Λ) (x : S → ℝ) (i : S) :
    HasDerivAt (fun s : ℝ ↦ localEnergy H (u β₀) S (x + s • Pi.single i 1))
      (eulerLagrangeOp H i.1 (u β₀ + extendFromFinset S x)) 0 :=
  hasDerivAt_localEnergy_of_boxDecay hBalls hFerro.contDiff
    (hasBoxSiteTailDecay_ferro hFerro hMono hTop hBot hComp β₀ S) x i

/-- Existence of a minimizer `xStar` of `localEnergy H (u β₀) S` on any nonempty compact
coordinate box `[a, b] ⊆ S → ℝ`, together with variational obstacle sign inequalities for
`eulerLagrangeOp` at strict lower, upper, and interior coordinates. -/
theorem exists_box_minimizer_localEnergy (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (β₀ : ℝ) (S : Finset Λ)
    {a b : S → ℝ} (hab : ∀ j : S, a j ≤ b j) :
    ∃ xStar : S → ℝ,
      (∀ j : S, a j ≤ xStar j ∧ xStar j ≤ b j) ∧
      (∀ x : S → ℝ, (∀ j : S, a j ≤ x j ∧ x j ≤ b j) →
        localEnergy H (u β₀) S xStar ≤ localEnergy H (u β₀) S x) ∧
      (∀ i : S, a i < xStar i →
        eulerLagrangeOp H i.1 (u β₀ + extendFromFinset S xStar) ≤ 0) ∧
      (∀ i : S, xStar i < b i →
        0 ≤ eulerLagrangeOp H i.1 (u β₀ + extendFromFinset S xStar)) ∧
      (∀ i : S, a i < xStar i → xStar i < b i →
        eulerLagrangeOp H i.1 (u β₀ + extendFromFinset S xStar) = 0) := by
  classical
  have ha_mem : a ∈ Set.Icc a b := ⟨fun _ ↦ le_rfl, hab⟩
  have hcont : Continuous (localEnergy H (u β₀) S) :=
    continuous_localEnergy hBalls hFerro hMono hTop hBot hComp β₀ S
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hcont.continuousOn
  have hmem_iff : ∀ x : S → ℝ, x ∈ Set.Icc a b ↔ ∀ j : S, a j ≤ x j ∧ x j ≤ b j :=
    fun x ↦ ⟨fun h j ↦ ⟨h.1 j, h.2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  have hmin_pt : ∀ x ∈ Set.Icc a b,
      localEnergy H (u β₀) S xStar ≤ localEnergy H (u β₀) S x :=
    fun _ hx ↦ hxStar_min hx
  have hlow : ∀ i : S, a i < xStar i →
      eulerLagrangeOp H i.1 (u β₀ + extendFromFinset S xStar) ≤ 0 := by
    intro i hai
    have hder := hasDerivAt_localEnergy_coord hBalls hFerro hMono hTop hBot hComp β₀ S xStar i
    have hδ : 0 < xStar i - a i := sub_pos.mpr hai
    refine deriv_nonpos_of_Ioo_left hder hδ fun s hs ↦ ?_
    have hs_mem : xStar + s • Pi.single i 1 ∈ Set.Icc a b := by
      rw [hmem_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        exact ⟨by linarith [hs.1], by linarith [hs.2, hxStar_mem.2 j]⟩
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero,
          add_zero]
        exact ⟨hxStar_mem.1 j, hxStar_mem.2 j⟩
    simpa only [zero_smul, add_zero] using hmin_pt _ hs_mem
  have hhigh : ∀ i : S, xStar i < b i →
      0 ≤ eulerLagrangeOp H i.1 (u β₀ + extendFromFinset S xStar) := by
    intro i hbi
    have hder := hasDerivAt_localEnergy_coord hBalls hFerro hMono hTop hBot hComp β₀ S xStar i
    have hδ : 0 < b i - xStar i := sub_pos.mpr hbi
    refine deriv_nonneg_of_Ioo_right hder hδ fun s hs ↦ ?_
    have hs_mem : xStar + s • Pi.single i 1 ∈ Set.Icc a b := by
      rw [hmem_iff]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        exact ⟨by linarith [hs.1, hxStar_mem.1 j], by linarith [hs.2]⟩
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero,
          add_zero]
        exact ⟨hxStar_mem.1 j, hxStar_mem.2 j⟩
    simpa only [zero_smul, add_zero] using hmin_pt _ hs_mem
  refine ⟨xStar, (hmem_iff xStar).mp hxStar_mem,
    fun x hx ↦ hmin_pt x ((hmem_iff x).mpr hx), hlow, hhigh,
    fun i hai hbi ↦ le_antisymm (hlow i hai) (hhigh i hbi)⟩

/-- Under finite-subset coercivity (`IsFiniteSetCoerciveInteraction`) and compact-support
summability for a ferromagnetic interaction and monotone sweeping family `u`, for any `β : ℝ`
and finite cluster `S : Finset Λ` there exists a perturbation `φStar` supported in `S` maximizing
`energyDiff H · (u β) S` and solving `eulerLagrangeOp H i (u β + φStar) = 0` for all `i ∈ S`. -/
theorem exists_maximizer_of_finiteSetCoercive (hBalls : HasFiniteMetricBalls Λ)
    {H : InteractionPotential Λ} (hFerro : IsFerromagnetic H) {u : ℝ → Λ → ℝ}
    (hMono : ∀ k : Λ, Monotone fun β : ℝ ↦ u β k)
    (hTop : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atTop atTop)
    (hBot : ∀ k : Λ, Tendsto (fun β : ℝ ↦ u β k) atBot atBot)
    (hComp : IsCompactSupportSummable H u) (hCoerc : IsFiniteSetCoerciveInteraction H u)
    (β : ℝ) (S : Finset Λ) :
    ∃ φStar : Λ → ℝ,
      Function.support φStar ⊆ (S : Set Λ) ∧
      (∀ φ : Λ → ℝ, Function.support φ ⊆ (S : Set Λ) →
        energyDiff H φ (u β) (S : Set Λ) ≤ energyDiff H φStar (u β) (S : Set Λ)) ∧
      energyDiff H φStar (u β) (S : Set Λ) =
        sSup {energyDiff H φ (u β) (S : Set Λ) |
          (φ : Λ → ℝ) (_ : Function.support φ ⊆ (S : Set Λ))} ∧
      ∀ i ∈ S, eulerLagrangeOp H i (u β + φStar) = 0 := by
  classical
  have hcont : Continuous (localEnergy H (u β) S) :=
    continuous_localEnergy hBalls hFerro hMono hTop hBot hComp β S
  have hcoerc_S : Tendsto (localEnergy H (u β) S) (cocompact (S → ℝ)) atTop := by
    have h := isFiniteSetCoerciveInteraction_iff.mp hCoerc β S
    simpa only [← localEnergy_def] using h
  obtain ⟨xStar, hxStar_min⟩ := hcont.exists_forall_le hcoerc_S
  let φStar : Λ → ℝ := extendFromFinset S xStar
  have hsupp_star : Function.support φStar ⊆ (S : Set Λ) :=
    support_extendFromFinset_subset S xStar
  have hmax : ∀ φ : Λ → ℝ, Function.support φ ⊆ (S : Set Λ) →
      energyDiff H φ (u β) (S : Set Λ) ≤ energyDiff H φStar (u β) (S : Set Λ) := by
    intro φ hsupp
    have hle := hxStar_min (S.restrict φ)
    rw [localEnergy_def, localEnergy_restrict_eq H (u β) hsupp] at hle
    linarith
  have hgr : IsGreatest
      {energyDiff H φ (u β) (S : Set Λ) | (φ : Λ → ℝ) (_ : Function.support φ ⊆ (S : Set Λ))}
      (energyDiff H φStar (u β) (S : Set Λ)) :=
    ⟨⟨φStar, hsupp_star, rfl⟩, fun _ ⟨φ, hsupp, hval⟩ ↦ hval ▸ hmax φ hsupp⟩
  have hel : ∀ i ∈ S, eulerLagrangeOp H i (u β + φStar) = 0 := by
    intro i hi
    let iSub : S := ⟨i, hi⟩
    have hder := hasDerivAt_localEnergy_coord hBalls hFerro hMono hTop hBot hComp β S xStar iSub
    have hline_min : ∀ s : ℝ,
        localEnergy H (u β) S (xStar + (0 : ℝ) • Pi.single iSub 1) ≤
          localEnergy H (u β) S (xStar + s • Pi.single iSub 1) :=
      fun s ↦ by simpa only [zero_smul, add_zero] using hxStar_min (xStar + s • Pi.single iSub 1)
    have hge0 : 0 ≤ eulerLagrangeOp H i (u β + φStar) :=
      deriv_nonneg_of_Ioo_right hder zero_lt_one fun s _ ↦ hline_min s
    have hle0 : eulerLagrangeOp H i (u β + φStar) ≤ 0 :=
      deriv_nonpos_of_Ioo_left hder zero_lt_one fun s _ ↦ hline_min s
    exact le_antisymm hle0 hge0
  exact ⟨φStar, hsupp_star, hmax, hgr.csSup_eq.symm, hel⟩

end FerromagneticLocalVariational

end Papers.arxiv_1506_03582
