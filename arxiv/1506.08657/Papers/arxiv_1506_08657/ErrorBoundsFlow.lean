module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gugan Thoppe, Vivek S. Borkar, "A
   Concentration Bound for Stochastic Approximation via Alekseev's Formula",
   arXiv:1506.08657v6 (2019-03-30), https://arxiv.org/abs/1506.08657. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1506_08657.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Section 5 Continuous-Time ODE and Variational Matrix Stability Bounds

Continuous-time stability and variational bounds from Section 5 of Thoppe and Borkar
(`arXiv:1506.08657v6`, Lemmas 5.1–5.4):

1. `exists_sublevel_close_solutions_exp_decay` (**Claim (i)** of Lemma 5.1): local exponential
   contraction `‖x(t, s, u₀) - x(t, s, u₁)‖ ≤ K₁' ‖u₀ - u₁‖ exp (-λ (t - s))` on a sufficiently
   small sublevel set `V^{r'}` via the continuous-time Lyapunov quadratic form.
2. `exists_close_solutions_exp_decay` (**Lemma 5.1**): extension of the exponential contraction to
   the full compact sublevel `V^r` via Gronwall on `[s, s + T₀]` and finite hitting time into
   `V^{r'}`.
3. `integral_norm_fderiv_sub_le` (**Lemma 5.2**): uniform bound
   `∫ τ in s..t, ‖Dh(x(τ, s, u₀)) - Dh(x*)‖ ≤ K₂`.
4. `norm_variationalMatrix_le` (**Lemma 5.3**): exponential decay
   `‖Φ(t, s, u₀)‖ ≤ K₃ exp (-λ (t - s))` via variation of constants and scalar Gronwall.
5. `norm_variationalMatrix_sub_le` (**Lemma 5.4**): Lipschitz stability
   `‖Φ(t, s, u₀) - Φ(t, s, u₁)‖ ≤ K₄ exp (-λ (t - s)) ‖u₀ - u₁‖`.

All constants `K₁, K₂, K₃, K₄ ≥ 0` depend only on the ODE and Lyapunov sublevel setup
`(h, xStar, V, domV, r, lam', κ, Ktilde, Rcut)`, independent of `u₀, u₁, s, t` and of the
step-size / tolerance parameters `a, n₀, n, ε`.

## Main declarations

* `Papers.arxiv_1506_08657.localODEFlow_eq_xStar`
* `Papers.arxiv_1506_08657.exists_sublevel_close_solutions_exp_decay`
* `Papers.arxiv_1506_08657.exists_close_solutions_exp_decay`
* `Papers.arxiv_1506_08657.integral_norm_fderiv_sub_le`
* `Papers.arxiv_1506_08657.norm_variationalMatrix_le`
* `Papers.arxiv_1506_08657.norm_variationalMatrix_sub_le`
* `Papers.arxiv_1506_08657.exists_flow_and_variational_bounds`
* `Papers.arxiv_1506_08657.exists_flow_and_variational_bounds_of_isLyapunovAssump`
-/

public section

open Filter MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1506_08657

variable {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {V : EuclideanSpace ℝ (Fin d) → ℝ}
  {domV : Set (EuclideanSpace ℝ (Fin d))} {r Rcut lam' κ Ktilde : ℝ}

/-! ### 1. Auxiliary Forward-Invariance, Equilibrium, and Analytic Lemmas -/

section AuxLemmas

/-- An equilibrium `h xStar = 0` inside `Metric.closedBall 0 Rcut` is fixed by `localODEFlow`
for all `t ≥ s`. -/
theorem localODEFlow_eq_xStar (hh : ContDiff ℝ 2 h) (hx0 : h xStar = 0)
    (hR : 0 < Rcut) (hx_ball : xStar ∈ Metric.closedBall 0 Rcut) {s t : ℝ} (hst : s ≤ t) :
    localODEFlow h Rcut t s xStar = xStar :=
  (localODEFlow_eq_of_hasDerivWithinAt_Icc hh hR hst (γ := fun _ ↦ xStar) (fun _ _ ↦ hx_ball)
    (fun τ _ ↦ by simpa [hx0] using hasDerivWithinAt_const τ (Set.Icc s t) xStar)
    t ⟨hst, le_rfl⟩).symm

private lemma continuous_localODEFlow_time (hh : ContDiff ℝ 2 h) (hR : 0 < Rcut) (s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun τ ↦ localODEFlow h Rcut τ s u₀ :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_localODEFlow hh hR s τ u₀).continuousAt

private lemma continuous_variationalMatrix_time (hh : ContDiff ℝ 2 h) (hR : 0 < Rcut) (s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun τ ↦ variationalMatrix h Rcut τ s u₀ :=
  (continuous_variationalMatrix hh hR).comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)

private lemma localODEFlow_mem_sublevel_of_lyapunov (hA1 : IsDriftAssump h xStar)
    (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut) {c : ℝ} (hc_le : c ≤ r)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ lyapunovSublevel V domV c) {s : ℝ} :
    ∀ t ≥ s, localODEFlow h Rcut t s u₀ ∈ lyapunovSublevel V domV c ∧
      HasDerivAt (fun τ ↦ localODEFlow h Rcut τ s u₀)
        (h (localODEFlow h Rcut t s u₀)) t := by
  have hV_diff : ∀ x ∈ domV, HasFDerivAt V (fderiv ℝ V x) x := fun x hx ↦
    ((hV.differentiableOn one_ne_zero x hx).differentiableAt (hdomV.mem_nhds hx)).hasFDerivAt
  have hV_neg : ∀ x ∈ domV, fderiv ℝ V x (h x) ≤ 0 := fun x hx ↦ by
    by_cases hxeq : x = xStar
    · subst hxeq; rw [hA1.eq_zero, map_zero]
    · exact (hVpos x hx hxeq).2.le
  have hVu₀_le : V u₀ ≤ r := (mem_lyapunovSublevel_iff.mp hu₀).2.trans hc_le
  have hK_sub : IsCompact {x ∈ domV | (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x =
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) u₀ ∧ V x ≤ V u₀} := by
    convert isCompact_lyapunovSublevel_of_le hK hV.continuousOn hVu₀_le using 1
    ext x; simp [lyapunovSublevel_def]
  obtain ⟨γ, hγ0, hγ, _⟩ := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    hdomV (hA1.contDiff.contDiffOn.of_le (by norm_num)) hV_diff hV_neg 0
    (fun _ _ ↦ rfl) (mem_lyapunovSublevel_iff.mp hu₀).1 hK_sub
  intro t ht
  have hγ_ball : ∀ σ ∈ Set.Icc s t, γ (σ - s) ∈ Metric.closedBall 0 Rcut := fun σ hσ ↦ by
    have hm := hγ (σ - s) (sub_nonneg.mpr hσ.1)
    exact Metric.ball_subset_closedBall
      (hball (mem_lyapunovSublevel_iff.mpr ⟨hm.1, hm.2.2.1.trans hVu₀_le⟩))
  have hγ_deriv : ∀ σ ∈ Set.Icc s t,
      HasDerivWithinAt (fun u ↦ γ (u - s)) (h (γ (σ - s))) (Set.Icc s t) σ := fun σ hσ ↦
    ((hγ (σ - s) (sub_nonneg.mpr hσ.1)).2.2.2.comp_sub_const σ s).hasDerivWithinAt
  have heqt : localODEFlow h Rcut t s u₀ = γ (t - s) := by
    simpa [sub_self, hγ0] using
      (localODEFlow_eq_of_hasDerivWithinAt_Icc hA1.contDiff hR ht hγ_ball hγ_deriv t
        ⟨ht, le_rfl⟩).symm
  have hm := hγ (t - s) (sub_nonneg.mpr ht)
  have hmemc : localODEFlow h Rcut t s u₀ ∈ lyapunovSublevel V domV c := by
    rw [heqt]
    exact mem_lyapunovSublevel_iff.mpr ⟨hm.1, hm.2.2.1.trans (mem_lyapunovSublevel_iff.mp hu₀).2⟩
  exact ⟨hmemc, (hasDerivAt_localODEFlow hA1.contDiff hR s t u₀).congr_deriv
    (cutoffDrift_eq_on_closedBall h hR
      (Metric.ball_subset_closedBall (hball (lyapunovSublevel_mono V domV hc_le hmemc))))⟩

private lemma hasDerivAt_variationalMatrix_of_lyapunov (hA1 : IsDriftAssump h xStar)
    (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ lyapunovSublevel V domV r)
    {s t : ℝ} (ht : s ≤ t) :
    HasDerivAt (fun τ ↦ variationalMatrix h Rcut τ s u₀)
      ((fderiv ℝ h (localODEFlow h Rcut t s u₀)).comp (variationalMatrix h Rcut t s u₀)) t := by
  have hmem := (localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball
    le_rfl hu₀ t ht).1
  exact (hasDerivAt_variationalMatrix hA1.contDiff hR s t u₀).congr_deriv
    (by rw [fderiv_cutoffDrift_eq_on_ball h hR (hball hmem)])

private noncomputable def lyapBilin
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), ⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫

private lemma norm_inner_exp_le {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (hKtilde : 0 < Ktilde)
    (hdec : ‖NormedSpace.exp (τ • A)‖ ≤ Ktilde * Real.exp (-lam' * τ))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫‖ ≤
      (Ktilde ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * lam') * τ) := by
  have h1 := (ContinuousLinearMap.le_opNorm (NormedSpace.exp (τ • A)) u).trans
    (mul_le_mul_of_nonneg_right hdec (norm_nonneg u))
  have h2 := (ContinuousLinearMap.le_opNorm (NormedSpace.exp (τ • A)) v).trans
    (mul_le_mul_of_nonneg_right hdec (norm_nonneg v))
  have hexp2 : Real.exp (-lam' * τ) * Real.exp (-lam' * τ) = Real.exp (-(2 * lam') * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫‖
      ≤ ‖NormedSpace.exp (τ • A) u‖ * ‖NormedSpace.exp (τ • A) v‖ := norm_inner_le_norm _ _
    _ ≤ (Ktilde * Real.exp (-lam' * τ) * ‖u‖) * (Ktilde * Real.exp (-lam' * τ) * ‖v‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (Ktilde ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * lam') * τ) := by rw [← hexp2]; ring

private lemma integrableOn_lyapIntegrand
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hlam' : 0 < lam') (hKtilde : 0 < Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t))
    (u v : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun τ : ℝ ↦ ⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫) (Set.Ioi 0) := by
  have hcont : Continuous fun τ : ℝ ↦ ⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫ :=
    ((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const).inner
      ((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const)
  refine ((integrableOn_exp_mul_Ioi (a := -(2 * lam')) (by linarith) 0).const_mul
    (Ktilde ^ 2 * ‖u‖ * ‖v‖)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact norm_inner_exp_le hKtilde (hexp τ (le_of_lt hτ)) u v

private lemma abs_lyapBilin_le {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hlam' : 0 < lam') (hKtilde : 0 < Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t))
    (u v : EuclideanSpace ℝ (Fin d)) :
    |lyapBilin A u v| ≤ (Ktilde ^ 2 / (2 * lam')) * ‖u‖ * ‖v‖ := by
  have hdom := (integrableOn_exp_mul_Ioi (a := -(2 * lam')) (by linarith) 0).const_mul
    (Ktilde ^ 2 * ‖u‖ * ‖v‖)
  calc |lyapBilin A u v|
      = ‖∫ τ in Set.Ioi (0 : ℝ), ⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫‖ := by
          rw [lyapBilin, Real.norm_eq_abs]
    _ ≤ ∫ τ in Set.Ioi (0 : ℝ), ‖⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) v⟫‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Set.Ioi (0 : ℝ), (Ktilde ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * lam') * τ) :=
          setIntegral_mono_on (integrableOn_lyapIntegrand hlam' hKtilde hexp u v).norm hdom
            measurableSet_Ioi fun τ hτ ↦ norm_inner_exp_le hKtilde (hexp τ (le_of_lt hτ)) u v
    _ = (Ktilde ^ 2 * ‖u‖ * ‖v‖) * (-(Real.exp (-(2 * lam') * 0)) / -(2 * lam')) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (a := -(2 * lam')) (by linarith) 0]
    _ = (Ktilde ^ 2 / (2 * lam')) * ‖u‖ * ‖v‖ := by
          rw [mul_zero, Real.exp_zero, neg_div_neg_eq]; ring

private lemma lyapBilin_add_right {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hlam' : 0 < lam') (hKtilde : 0 < Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t))
    (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    lyapBilin A u (v₁ + v₂) = lyapBilin A u v₁ + lyapBilin A u v₂ := by
  simp only [lyapBilin, map_add, inner_add_right]
  exact integral_add (integrableOn_lyapIntegrand hlam' hKtilde hexp u v₁)
    (integrableOn_lyapIntegrand hlam' hKtilde hexp u v₂)

private lemma le_lyapQuad {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hlam' : 0 < lam') (hKtilde : 0 < Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t))
    (u : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 * (‖A‖ + 1))) * ‖u‖ ^ 2 ≤ lyapBilin A u u := by
  let M : ℝ := ‖A‖ + 1
  have hM : 0 < M := by positivity
  have hlow_int := (integrableOn_exp_mul_Ioi (a := -(2 * M)) (by linarith) 0).mul_const (‖u‖ ^ 2)
  have hup_int : IntegrableOn (fun τ : ℝ ↦ ‖NormedSpace.exp (τ • A) u‖ ^ 2) (Set.Ioi 0) := by
    simpa only [real_inner_self_eq_norm_sq] using integrableOn_lyapIntegrand hlam' hKtilde hexp u u
  have hpt : ∀ τ ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(2 * M) * τ) * ‖u‖ ^ 2 ≤ ‖NormedSpace.exp (τ • A) u‖ ^ 2 := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    have hback : u = NormedSpace.exp ((-τ) • A) (NormedSpace.exp (τ • A) u) := by
      rw [← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    have hnorm_back : ‖NormedSpace.exp ((-τ) • A)‖ ≤ Real.exp (M * τ) := by
      have h1 := TauCeti.norm_exp_smul_le
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))) A (-τ)
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ0] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by dsimp [M]; nlinarith))
    have hle : ‖u‖ ≤ Real.exp (M * τ) * ‖NormedSpace.exp (τ • A) u‖ :=
      calc ‖u‖ = ‖NormedSpace.exp ((-τ) • A) (NormedSpace.exp (τ • A) u)‖ := congrArg norm hback
        _ ≤ ‖NormedSpace.exp ((-τ) • A)‖ * ‖NormedSpace.exp (τ • A) u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (M * τ) * ‖NormedSpace.exp (τ • A) u‖ := by gcongr
    have hle' : Real.exp (-(M * τ)) * ‖u‖ ≤ ‖NormedSpace.exp (τ • A) u‖ := by
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(M * τ))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hsq := pow_le_pow_left₀ (by positivity) hle' 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    simpa only [show (2 : ℕ) * -(M * τ) = -(2 * M) * τ by push_cast; ring] using hsq
  have hint := setIntegral_mono_on hlow_int hup_int measurableSet_Ioi hpt
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -(2 * M)) (by linarith) 0, mul_zero,
    Real.exp_zero, neg_div_neg_eq] at hint
  simpa only [lyapBilin, real_inner_self_eq_norm_sq] using hint

private lemma two_mul_lyapBilin_apply {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hlam' : 0 < lam') (hKtilde : 0 < Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t))
    (u : EuclideanSpace ℝ (Fin d)) :
    2 * lyapBilin A u (A u) = -(‖u‖ ^ 2) := by
  let g : ℝ → ℝ := fun τ ↦ ‖NormedSpace.exp (τ • A) u‖ ^ 2
  have hg_deriv : ∀ τ : ℝ,
      HasDerivAt g (2 * ⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) (A u)⟫) τ :=
    fun τ ↦ by
      have horb : HasDerivAt (fun σ : ℝ ↦ NormedSpace.exp (σ • A) u)
          (NormedSpace.exp (τ • A) (A u)) τ := by
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
          (hasDerivAt_exp_smul_const A τ).clm_apply (hasDerivAt_const τ u)
      have hsq : HasDerivAt g
          (⟪NormedSpace.exp (τ • A) u, NormedSpace.exp (τ • A) (A u)⟫ +
            ⟪NormedSpace.exp (τ • A) (A u), NormedSpace.exp (τ • A) u⟫) τ := by
        simpa only [g, real_inner_self_eq_norm_sq] using horb.inner ℝ horb
      exact hsq.congr_deriv (by rw [real_inner_comm (NormedSpace.exp (τ • A) (A u)), two_mul])
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun τ : ℝ ↦ (Ktilde * Real.exp (-lam' * τ) * ‖u‖) ^ 2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hexp τ hτ) (norm_nonneg u))) 2
    · have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-lam' * τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam'))
      have hlin : Tendsto (fun τ : ℝ ↦ Ktilde * Real.exp (-lam' * τ) * ‖u‖) atTop (𝓝 0) := by
        simpa [mul_zero, zero_mul] using (hexp0.const_mul Ktilde).mul_const ‖u‖
      simpa [zero_pow two_ne_zero] using hlin.pow 2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun τ _ ↦ hg_deriv τ)
    ((integrableOn_lyapIntegrand hlam' hKtilde hexp u (A u)).const_mul 2) hg_tendsto
  rw [integral_const_mul, zero_sub] at hftc
  have h0 : NormedSpace.exp ((0 : ℝ) • A) u = u := by
    rw [show (0 : ℝ) • A = 0 from zero_smul ℝ A, NormedSpace.exp_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  simpa [g, lyapBilin, h0] using hftc

private lemma hasDerivAt_lyapQuad_comp {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hlam' : 0 < lam') (hKtilde : 0 < Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Ktilde * Real.exp (-lam' * t))
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {y' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ ↦ lyapBilin A (y τ) (y τ)) (2 * lyapBilin A (y t) y') t := by
  let c₂ : ℝ := Ktilde ^ 2 / (2 * lam')
  have hc₂ : 0 < c₂ := by positivity
  let Llin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ 2 * lyapBilin A (y t) v
      map_add' := fun v₁ v₂ ↦ by rw [lyapBilin_add_right hlam' hKtilde hexp]; ring
      map_smul' := fun a v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, lyapBilin, map_smul, real_inner_smul_right,
          integral_const_mul]; ring }
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := Llin.mkContinuous (2 * c₂ * ‖y t‖) fun v ↦ by
    change |2 * lyapBilin A (y t) v| ≤ (2 * c₂ * ‖y t‖) * ‖v‖
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_lyapBilin_le hlam' hKtilde hexp (y t) v]
  have hL : HasFDerivAt (fun u ↦ lyapBilin A u u) L (y t) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (div_pos hε hc₂)] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hsymm : ∀ a b, lyapBilin A a b = lyapBilin A b a := fun a b ↦ by
      simp only [lyapBilin, real_inner_comm]
    have hdiff : lyapBilin A (y t + v) (y t + v) - lyapBilin A (y t) (y t) - L v =
        lyapBilin A v v := by
      change lyapBilin A (y t + v) (y t + v) - lyapBilin A (y t) (y t) -
        2 * lyapBilin A (y t) v = _
      rw [lyapBilin_add_right hlam' hKtilde hexp, hsymm (y t + v) (y t), hsymm (y t + v) v,
        lyapBilin_add_right hlam' hKtilde hexp, lyapBilin_add_right hlam' hKtilde hexp,
        hsymm v (y t)]
      ring
    rw [hdiff, Real.norm_eq_abs]
    calc |lyapBilin A v v| ≤ c₂ * ‖v‖ * ‖v‖ := abs_lyapBilin_le hlam' hKtilde hexp v v
      _ ≤ ε * ‖v‖ := by gcongr; exact ((lt_div_iff₀' hc₂).mp hv).le
  exact hL.comp_hasDerivAt t hy

private lemma exists_sublevel_subset_ball {ρ : ℝ} (hr : 0 < r) (hV : ContinuousOn V domV)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hρ : 0 < ρ) :
    ∃ r' > (0 : ℝ), r' < r ∧ lyapunovSublevel V domV r' ⊆ Metric.ball xStar ρ := by
  let S := lyapunovSublevel V domV r \ Metric.ball xStar ρ
  by_cases hS : S.Nonempty
  · obtain ⟨y₀, hy₀S, hy₀min⟩ := (hK.diff Metric.isOpen_ball).exists_isMinOn hS
      (hV.mono fun x hx ↦ (mem_lyapunovSublevel_iff.mp hx.1).1)
    have hVy₀ : 0 < V y₀ :=
      hVpos y₀ (mem_lyapunovSublevel_iff.mp hy₀S.1).1 fun heq ↦
        hy₀S.2 (heq ▸ Metric.mem_ball_self hρ)
    refine ⟨min (r / 2) (V y₀ / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), fun x hx ↦ ?_⟩
    by_contra hx_ball
    have hle : V y₀ ≤ V x :=
      hy₀min ⟨lyapunovSublevel_mono V domV ((min_le_left _ _).trans (by linarith)) hx, hx_ball⟩
    have hlt : V x < V y₀ :=
      (mem_lyapunovSublevel_iff.mp hx).2.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hS
    exact ⟨r / 2, by linarith, by linarith, (lyapunovSublevel_mono V domV (by linarith)).trans hS⟩

private lemma exists_lipschitz_fderiv_on_closedBall (hh : ContDiff ℝ 2 h) (Rcut : ℝ) :
    ∃ L_D ≥ (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut,
        ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ L_D * ‖x - y‖ := by
  have hfd_cd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) (by norm_num)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut).exists_bound_of_continuousOn
      (hfd_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x hx y hy ↦ ?_⟩
  refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rcut).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hfd_cd.differentiable one_ne_zero z) (fun z hz ↦ ?_) hy hx
  have hCz := hC z hz; rw [norm_norm] at hCz; exact hCz.trans (le_max_left C 0)

private lemma integral_exp_neg_mul_le {lam s t : ℝ} (hlam : 0 < lam) :
    ∫ τ in s..t, Real.exp (-lam * (τ - s)) ≤ 1 / lam := by
  let F : ℝ → ℝ := fun τ ↦ -(1 / lam) * Real.exp (-lam * (τ - s))
  have hF : ∀ τ ∈ Set.uIcc s t, HasDerivAt F (Real.exp (-lam * (τ - s))) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -lam * (u - s)) (-lam) τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul (-lam)
    refine ((h1.exp).const_mul (-(1 / lam))).congr_deriv ?_
    field_simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) s t)]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  linarith [show 0 ≤ (1 / lam) * Real.exp (-lam * (t - s)) by positivity]

private lemma scalar_gronwall_of_continuous {φ k : ℝ → ℝ} {C s t : ℝ} (hst : s ≤ t)
    (hφ : Continuous φ) (hk : Continuous k) (hk_nonneg : ∀ τ ∈ Set.Icc s t, 0 ≤ k τ)
    (hbound : ∀ u ∈ Set.Icc s t, φ u ≤ C + ∫ τ in s..u, k τ * φ τ) :
    ∀ u ∈ Set.Icc s t, φ u ≤ C * Real.exp (∫ τ in s..u, k τ) := by
  let G : ℝ → ℝ := fun u ↦ C + ∫ τ in s..u, k τ * φ τ
  let H : ℝ → ℝ := fun u ↦ ∫ τ in s..u, k τ
  let ψ : ℝ → ℝ := fun u ↦ G u * Real.exp (-H u)
  have hG_cont : ContinuousOn G (Set.Icc s t) := by
    have h1 : ContinuousOn (fun u ↦ ∫ τ in s..u, k τ * φ τ) (Set.Icc s t) := by
      simpa [Set.uIcc_of_le hst] using intervalIntegral.continuousOn_primitive_interval'
        ((hk.mul hφ).intervalIntegrable s t) Set.left_mem_uIcc
    exact continuousOn_const.add h1
  have hH_cont : ContinuousOn H (Set.Icc s t) := by
    simpa [Set.uIcc_of_le hst, H] using
      intervalIntegral.continuousOn_primitive_interval' (hk.intervalIntegrable s t)
        Set.left_mem_uIcc
  have hψ_deriv : ∀ u ∈ Set.Ioo s t,
      HasDerivAt ψ (k u * (φ u - G u) * Real.exp (-H u)) u := fun u _ ↦ by
    have hG_at : HasDerivAt G (k u * φ u) u := by
      simpa [G] using (intervalIntegral.integral_hasDerivAt_right
        ((hk.mul hφ).intervalIntegrable s u) ((hk.mul hφ).stronglyMeasurableAtFilter _ _)
        (hk.mul hφ).continuousAt).const_add C
    have hH_at : HasDerivAt H (k u) u :=
      intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable s u)
        (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
    exact (hG_at.mul hH_at.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hψ_anti : AntitoneOn ψ (Set.Icc s t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (hG_cont.mul (Real.continuous_exp.comp_continuousOn hH_cont.neg))
      (by
        rw [interior_Icc]
        exact fun u hu ↦ (hψ_deriv u hu).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]; intro u hu; rw [(hψ_deriv u hu).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hk_nonneg u (Set.Ioo_subset_Icc_self hu))
            (sub_nonpos.mpr (hbound u (Set.Ioo_subset_Icc_self hu)))) (Real.exp_pos _).le)
  intro u hu
  have hψ_le : ψ u ≤ C := by simpa [ψ, G, H] using hψ_anti ⟨le_rfl, hst⟩ hu hu.1
  have hGu : G u ≤ C * Real.exp (H u) := by
    have hmul := mul_le_mul_of_nonneg_right hψ_le (Real.exp_pos (H u)).le
    dsimp only [ψ] at hmul
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact (hbound u hu).trans hGu

end AuxLemmas

/-! ### 2. Claim (i) and Lemma 5.1 -/

section CloseSolutions

/-- **Claim (i)** in Lemma 5.1 (`arXiv:1506.08657v6`): there exists
`r' ∈ (0, r)` and a constant `K₁' ≥ 0` (independent of `u₀, u₁, s, t`) such that any two
solutions starting in `V^{r'}` contract at exponential rate `λ = decayRateLambda Ktilde lam' κ`. -/
theorem exists_sublevel_close_solutions_exp_decay (hA1 : IsDriftAssump h xStar)
    (hr : 0 < r) (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ r' > (0 : ℝ), r' < r ∧ ∃ K₁' ≥ (0 : ℝ),
      ∀ u₀ ∈ lyapunovSublevel V domV r', ∀ u₁ ∈ lyapunovSublevel V domV r',
      ∀ s t : ℝ, s ≤ t →
        ‖localODEFlow h Rcut t s u₀ - localODEFlow h Rcut t s u₁‖ ≤
          K₁' * ‖u₀ - u₁‖ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s)) := by
  let A := fderiv ℝ h xStar
  have hKpos : 0 < Ktilde := by linarith
  let c₁ : ℝ := 1 / (2 * (‖A‖ + 1))
  let c₂ : ℝ := Ktilde ^ 2 / (2 * lam')
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let η : ℝ := κ * lam' / Ktilde ^ 2
  have hfd_cont : Continuous (fderiv ℝ h) := hA1.contDiff.continuous_fderiv (by norm_num)
  obtain ⟨ρ, hρ, hρ_bound⟩ := Metric.continuousAt_iff.mp hfd_cont.continuousAt η (by positivity)
  obtain ⟨r', hr'0, hr'r, hr'_ball⟩ := exists_sublevel_subset_ball hr hV.continuousOn
    (fun x hx hne ↦ (hVpos x hx hne).1) hK hρ
  refine ⟨r', hr'0, hr'r, Real.sqrt (c₂ / c₁), Real.sqrt_nonneg _, fun u₀ hu₀ u₁ hu₁ s t hst ↦ ?_⟩
  let x₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₀
  let x₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₁
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ x₀ τ - x₁ τ
  let v : ℝ → ℝ := fun τ ↦ lyapBilin A (y τ) (y τ)
  let lam : ℝ := decayRateLambda Ktilde lam' κ
  have hflow₀ := localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball
    hr'r.le hu₀ (s := s)
  have hflow₁ := localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball
    hr'r.le hu₁ (s := s)
  have hrem_bound : ∀ w₀ ∈ Metric.ball xStar ρ, ∀ w₁ ∈ Metric.ball xStar ρ,
      ‖h w₀ - h w₁ - A (w₀ - w₁)‖ ≤ η * ‖w₀ - w₁‖ := fun w₀ hw₀ w₁ hw₁ ↦ by
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ h w - A w
    have hg_diff : ∀ w, HasFDerivAt g (fderiv ℝ h w - A) w := fun w ↦
      ((hA1.contDiff.differentiable (by norm_num)) w).hasFDerivAt.sub A.hasFDerivAt
    have hmv := (convex_ball xStar ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hg_diff w).differentiableAt)
      (fun w hw ↦ by rw [(hg_diff w).fderiv]; simpa only [dist_eq_norm] using (hρ_bound hw).le)
      hw₁ hw₀
    rwa [show g w₀ - g w₁ = h w₀ - h w₁ - A (w₀ - w₁) by dsimp only [g]; rw [map_sub]; abel] at hmv
  have hv_deriv : ∀ τ ∈ Set.Ici s,
      HasDerivAt v (2 * lyapBilin A (y τ) (h (x₀ τ) - h (x₁ τ))) τ := fun τ hτ ↦
    hasDerivAt_lyapQuad_comp hlam' hKpos hexp ((hflow₀ τ hτ).2.sub (hflow₁ τ hτ).2)
  have hv_le : ∀ τ ∈ Set.Ici s,
      2 * lyapBilin A (y τ) (h (x₀ τ) - h (x₁ τ)) ≤ -(2 * lam) * v τ := fun τ hτ ↦ by
    let rem := h (x₀ τ) - h (x₁ τ) - A (y τ)
    have hrem : ‖rem‖ ≤ η * ‖y τ‖ :=
      hrem_bound (x₀ τ) (hr'_ball (hflow₀ τ hτ).1) (x₁ τ) (hr'_ball (hflow₁ τ hτ).1)
    have hbilin : 2 * lyapBilin A (y τ) (h (x₀ τ) - h (x₁ τ)) =
        -(‖y τ‖ ^ 2) + 2 * lyapBilin A (y τ) rem := by
      rw [show h (x₀ τ) - h (x₁ τ) = A (y τ) + rem by dsimp only [rem]; abel,
        lyapBilin_add_right hlam' hKpos hexp, mul_add, two_mul_lyapBilin_apply hlam' hKpos hexp]
    have herr : 2 * lyapBilin A (y τ) rem ≤ κ * ‖y τ‖ ^ 2 := by
      calc 2 * lyapBilin A (y τ) rem
          ≤ 2 * |lyapBilin A (y τ) rem| := by linarith [le_abs_self (lyapBilin A (y τ) rem)]
        _ ≤ 2 * (c₂ * ‖y τ‖ * ‖rem‖) := by gcongr; exact abs_lyapBilin_le hlam' hKpos hexp _ _
        _ ≤ 2 * (c₂ * ‖y τ‖ * (η * ‖y τ‖)) := by gcongr
        _ = κ * ‖y τ‖ ^ 2 := by dsimp only [c₂, η]; field_simp [hlam'.ne', hKpos.ne']
    have hv_upper : v τ ≤ c₂ * ‖y τ‖ ^ 2 := by
      calc v τ ≤ |lyapBilin A (y τ) (y τ)| := le_abs_self _
        _ ≤ c₂ * ‖y τ‖ * ‖y τ‖ := abs_lyapBilin_le hlam' hKpos hexp (y τ) (y τ)
        _ = c₂ * ‖y τ‖ ^ 2 := by ring
    have hcoeff : (1 - κ) / c₂ = 2 * lam := by
      dsimp only [c₂, lam]; rw [decayRateLambda_def]; field_simp [hlam'.ne', hKpos.ne']
    have hnorm_ge : v τ / c₂ ≤ ‖y τ‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by linarith)
    have hstep : -(1 - κ) * ‖y τ‖ ^ 2 ≤ -(2 * lam) * v τ := by
      rw [← hcoeff]
      have := mul_le_mul_of_nonneg_left hnorm_ge (sub_pos.mpr hκ1).le
      nlinarith [show (1 - κ) * (v τ / c₂) = (1 - κ) / c₂ * v τ by ring]
    linarith
  have hgron := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hv_deriv hv_le hst
  have hinit : v s ≤ c₂ * ‖u₀ - u₁‖ ^ 2 := by
    have hys : y s = u₀ - u₁ := by simp [y, x₀, x₁]
    calc v s ≤ |lyapBilin A (y s) (y s)| := le_abs_self _
      _ ≤ c₂ * ‖y s‖ * ‖y s‖ := abs_lyapBilin_le hlam' hKpos hexp (y s) (y s)
      _ = c₂ * ‖u₀ - u₁‖ ^ 2 := by rw [hys]; ring
  have hyt_le : c₁ * ‖y t‖ ^ 2 ≤ c₂ * ‖u₀ - u₁‖ ^ 2 * Real.exp (-(2 * lam * (t - s))) :=
    (le_lyapQuad hlam' hKpos hexp (y t)).trans
      (hgron.trans (mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le))
  have hsq : ‖y t‖ ^ 2 ≤
      (Real.sqrt (c₂ / c₁) * ‖u₀ - u₁‖ * Real.exp (-lam * (t - s))) ^ 2 := by
    have hexp_sq : Real.exp (-(2 * lam * (t - s))) = Real.exp (-lam * (t - s)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hdiv : ‖y t‖ ^ 2 ≤ (c₂ / c₁) * ‖u₀ - u₁‖ ^ 2 * Real.exp (-(2 * lam * (t - s))) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
    simpa only [mul_pow, Real.sq_sqrt (div_nonneg hc₂.le hc₁.le), ← hexp_sq] using hdiv
  have hrhs_nonneg : 0 ≤ Real.sqrt (c₂ / c₁) * ‖u₀ - u₁‖ * Real.exp (-lam * (t - s)) := by
    positivity
  nlinarith [sq_nonneg (‖y t‖ - Real.sqrt (c₂ / c₁) * ‖u₀ - u₁‖ * Real.exp (-lam * (t - s))),
    norm_nonneg (y t)]

private lemma norm_sub_localODEFlow_le_gronwall (hh : ContDiff ℝ 2 h) (hR : 0 < Rcut)
    {L_h : ℝ≥0} (hL : LipschitzWith L_h (cutoffDrift h Rcut))
    (u₀ u₁ : EuclideanSpace ℝ (Fin d)) {s t : ℝ} (hst : s ≤ t) :
    ‖localODEFlow h Rcut t s u₀ - localODEFlow h Rcut t s u₁‖ ≤
      ‖u₀ - u₁‖ * Real.exp ((L_h : ℝ) * (t - s)) := by
  let x₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₀
  let x₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₁
  let φ : ℝ → ℝ := fun τ ↦ ‖x₀ τ - x₁ τ‖
  have hx₀_cont := continuous_localODEFlow_time hh hR s u₀
  have hx₁_cont := continuous_localODEFlow_time hh hR s u₁
  have hφ_cont : Continuous φ := (hx₀_cont.sub hx₁_cont).norm
  have hbound : ∀ u ∈ Set.Icc s t, φ u ≤ ‖u₀ - u₁‖ + (L_h : ℝ) * ∫ τ in s..u, φ τ := fun u hu ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hasDerivAt_localODEFlow hh hR s τ u₀).sub (hasDerivAt_localODEFlow hh hR s τ u₁))
      (((hL.continuous.comp hx₀_cont).sub (hL.continuous.comp hx₁_cont)).intervalIntegrable s u)
    dsimp only [Pi.sub_apply] at hftc
    have hsub : x₀ u - x₁ u =
        (u₀ - u₁) + ∫ τ in s..u, (cutoffDrift h Rcut (x₀ τ) - cutoffDrift h Rcut (x₁ τ)) := by
      have hs0 : localODEFlow h Rcut s s u₀ - localODEFlow h Rcut s s u₁ = u₀ - u₁ := by simp
      rw [hs0] at hftc; exact eq_add_of_sub_eq' hftc.symm
    calc φ u = ‖(u₀ - u₁) +
            ∫ τ in s..u, (cutoffDrift h Rcut (x₀ τ) - cutoffDrift h Rcut (x₁ τ))‖ := by
          rw [← hsub]
      _ ≤ ‖u₀ - u₁‖ +
            ‖∫ τ in s..u, (cutoffDrift h Rcut (x₀ τ) - cutoffDrift h Rcut (x₁ τ))‖ :=
          norm_add_le _ _
      _ ≤ ‖u₀ - u₁‖ +
            ∫ τ in s..u, ‖cutoffDrift h Rcut (x₀ τ) - cutoffDrift h Rcut (x₁ τ)‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm hu.1
      _ ≤ ‖u₀ - u₁‖ + ∫ τ in s..u, (L_h : ℝ) * φ τ := by
          gcongr
          refine intervalIntegral.integral_mono_on hu.1
            (((hL.continuous.comp hx₀_cont).sub
              (hL.continuous.comp hx₁_cont)).norm.intervalIntegrable s u)
            ((continuous_const.mul hφ_cont).intervalIntegrable s u) fun τ _ ↦ ?_
          simpa only [φ, dist_eq_norm] using hL.norm_sub_le (x₀ τ) (x₁ τ)
      _ = ‖u₀ - u₁‖ + (L_h : ℝ) * ∫ τ in s..u, φ τ := by
          rw [intervalIntegral.integral_const_mul]
  exact TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.continuousOn L_h.coe_nonneg hbound t
    ⟨hst, le_rfl⟩

private lemma exists_hitting_time_sublevel (hA1 : IsDriftAssump h xStar)
    (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    {r' : ℝ} (hr'0 : 0 < r') (hr'r : r' < r) :
    ∃ T₀ ≥ (0 : ℝ), ∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s : ℝ,
      localODEFlow h Rcut (s + T₀) s u₀ ∈ lyapunovSublevel V domV r' := by
  let A_set := lyapunovSublevel V domV r ∩ V ⁻¹' Set.Ici r'
  have hA_comp : IsCompact A_set :=
    hK.of_isClosed_subset
      ((hV.continuousOn.mono fun x hx ↦
        (mem_lyapunovSublevel_iff.mp hx).1).preimage_isClosed_of_isClosed
          hK.isClosed isClosed_Ici) Set.inter_subset_left
  have hVd_cont : ContinuousOn (fun x ↦ fderiv ℝ V x (h x)) domV :=
    ((hV.continuousOn_fderivWithin hdomV.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hdomV hx).symm).clm_apply hA1.contDiff.continuous.continuousOn
  by_cases hA_ne : A_set.Nonempty
  · obtain ⟨x₀, hx₀A, hx₀max⟩ := hA_comp.exists_isMaxOn hA_ne
      (hVd_cont.mono fun x hx ↦ (mem_lyapunovSublevel_iff.mp hx.1).1)
    have hx₀_ne : x₀ ≠ xStar := fun heq ↦ by
      have hge : r' ≤ V x₀ := hx₀A.2
      rw [heq, hV0] at hge; linarith
    let δ : ℝ := -fderiv ℝ V x₀ (h x₀)
    have hδ : 0 < δ := neg_pos.mpr (hVpos x₀ (mem_lyapunovSublevel_iff.mp hx₀A.1).1 hx₀_ne).2
    let T₀ : ℝ := (r - r') / δ + 1
    have hT₀ : 0 ≤ T₀ := by linarith [div_nonneg (sub_nonneg.mpr hr'r.le) hδ.le]
    refine ⟨T₀, hT₀, fun u₀ hu₀ s ↦ ?_⟩
    let x : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₀
    have hflow := localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball
      le_rfl hu₀ (s := s)
    have hVx_deriv : ∀ τ ∈ Set.Ici s,
        HasDerivAt (fun σ ↦ V (x σ)) (fderiv ℝ V (x τ) (h (x τ))) τ := fun τ hτ ↦ by
      have hmem := (mem_lyapunovSublevel_iff.mp (hflow τ hτ).1).1
      exact (((hV.differentiableOn one_ne_zero (x τ) hmem).differentiableAt
        (hdomV.mem_nhds hmem)).hasFDerivAt).comp_hasDerivAt τ (hflow τ hτ).2
    have hVx_anti : AntitoneOn (fun τ ↦ V (x τ)) (Set.Ici s) :=
      antitoneOn_of_deriv_nonpos (convex_Ici s)
        (fun τ hτ ↦ (hVx_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hVx_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ by
          have hτ' : τ ∈ Set.Ici s := interior_subset hτ
          rw [(hVx_deriv τ hτ').deriv]
          by_cases hxeq : x τ = xStar
          · rw [hxeq, hA1.eq_zero, map_zero]
          · exact (hVpos (x τ) (mem_lyapunovSublevel_iff.mp (hflow τ hτ').1).1 hxeq).2.le)
    by_contra hnot
    have hmem_r := (hflow (s + T₀) (le_add_of_nonneg_right hT₀)).1
    have hV_gt : r' < V (x (s + T₀)) := by
      by_contra hle
      exact hnot (mem_lyapunovSublevel_iff.mpr
        ⟨(mem_lyapunovSublevel_iff.mp hmem_r).1, not_lt.mp hle⟩)
    have hcont_Vd : ContinuousOn (fun τ ↦ fderiv ℝ V (x τ) (h (x τ))) (Set.Icc s (s + T₀)) :=
      hVd_cont.comp (continuous_localODEFlow_time hA1.contDiff hR s u₀).continuousOn fun τ hτ ↦
        (mem_lyapunovSublevel_iff.mp (hflow τ hτ.1).1).1
    have hint_Vd : IntervalIntegrable (fun τ ↦ fderiv ℝ V (x τ) (h (x τ))) volume s (s + T₀) :=
      hcont_Vd.intervalIntegrable_of_Icc (le_add_of_nonneg_right hT₀)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hVx_deriv τ
        (by rw [Set.uIcc_of_le (le_add_of_nonneg_right hT₀)] at hτ; exact hτ.1))
      hint_Vd
    have hint_le : ∫ τ in s..(s + T₀), fderiv ℝ V (x τ) (h (x τ)) ≤ -δ * T₀ := by
      calc ∫ τ in s..(s + T₀), fderiv ℝ V (x τ) (h (x τ))
          ≤ ∫ _ in s..(s + T₀), (-δ) :=
            intervalIntegral.integral_mono_on (le_add_of_nonneg_right hT₀) hint_Vd
              intervalIntegrable_const fun τ hτ ↦ by
                have hτA : x τ ∈ A_set :=
                  ⟨(hflow τ hτ.1).1,
                    hV_gt.le.trans (hVx_anti hτ.1 (le_add_of_nonneg_right hT₀) hτ.2)⟩
                have hmax : fderiv ℝ V (x τ) (h (x τ)) ≤ fderiv ℝ V x₀ (h x₀) := hx₀max hτA
                dsimp only [δ]; linarith
        _ = -δ * T₀ := by simp [intervalIntegral.integral_const]; ring
    have hxs : V (x s) ≤ r := by simpa [x] using (mem_lyapunovSublevel_iff.mp hu₀).2
    have hδT₀ : -δ * T₀ = -(r - r') - δ := by dsimp only [T₀]; field_simp [hδ.ne']; ring
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hA_ne
    refine ⟨0, le_rfl, fun u₀ hu₀ s ↦ ?_⟩
    rw [add_zero, localODEFlow_self]
    by_contra hnot
    have hge : r' ≤ V u₀ := by
      by_contra hlt
      exact hnot (mem_lyapunovSublevel_iff.mpr
        ⟨(mem_lyapunovSublevel_iff.mp hu₀).1, (not_le.mp hlt).le⟩)
    exact (Set.eq_empty_iff_forall_notMem.mp hA_ne u₀) ⟨hu₀, hge⟩

/-- **Lemma 5.1** (`arXiv:1506.08657v6`): there exists a constant
`K₁ ≥ 0` (independent of `u₀, u₁, s, t`) such that for all `u₀, u₁ ∈ V^r` and `s ≤ t`,
`‖x(t, s, u₀) - x(t, s, u₁)‖ ≤ K₁ * ‖u₀ - u₁‖ * exp (-λ * (t - s))`. -/
theorem exists_close_solutions_exp_decay (hA1 : IsDriftAssump h xStar)
    (hr : 0 < r) (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV) (hV0 : V xStar = 0)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₁ ≥ (0 : ℝ),
      ∀ u₀ ∈ lyapunovSublevel V domV r, ∀ u₁ ∈ lyapunovSublevel V domV r,
      ∀ s t : ℝ, s ≤ t →
        ‖localODEFlow h Rcut t s u₀ - localODEFlow h Rcut t s u₁‖ ≤
          K₁ * ‖u₀ - u₁‖ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s)) := by
  obtain ⟨r', hr'0, hr'r, K₁', hK₁'0, hclaim⟩ :=
    exists_sublevel_close_solutions_exp_decay hA1 hr hdomV hV hVpos hK hR hball
      hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨L_h, hL⟩ := lipschitzWith_cutoffDrift (hA1.contDiff.of_le (by norm_num)) hR
  obtain ⟨T₀, hT₀, hhit⟩ :=
    exists_hitting_time_sublevel hA1 hdomV hV hV0 hVpos hK hR hball hr'0 hr'r
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_pos : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  refine ⟨max 1 K₁' * Real.exp (((L_h : ℝ) + lam) * T₀), by positivity, ?_⟩
  intro u₀ hu₀ u₁ hu₁ s t hst
  by_cases ht : t ≤ s + T₀
  · have hgron := norm_sub_localODEFlow_le_gronwall hA1.contDiff hR hL u₀ u₁ hst
    have hexp_le : Real.exp (((L_h : ℝ) + lam) * (t - s)) ≤
        Real.exp (((L_h : ℝ) + lam) * T₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hsplit : Real.exp ((L_h : ℝ) * (t - s)) =
        Real.exp (((L_h : ℝ) + lam) * (t - s)) * Real.exp (-lam * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖localODEFlow h Rcut t s u₀ - localODEFlow h Rcut t s u₁‖
        ≤ ‖u₀ - u₁‖ * Real.exp ((L_h : ℝ) * (t - s)) := hgron
      _ = 1 * Real.exp (((L_h : ℝ) + lam) * (t - s)) * ‖u₀ - u₁‖ * Real.exp (-lam * (t - s)) := by
          rw [hsplit]; ring
      _ ≤ max 1 K₁' * Real.exp (((L_h : ℝ) + lam) * T₀) * ‖u₀ - u₁‖ *
            Real.exp (-lam * (t - s)) := by gcongr; exact le_max_left 1 K₁'
  · have ht' : s + T₀ ≤ t := (not_le.mp ht).le
    let w₀ := localODEFlow h Rcut (s + T₀) s u₀
    let w₁ := localODEFlow h Rcut (s + T₀) s u₁
    have h1 := hclaim w₀ (hhit u₀ hu₀ s) w₁ (hhit u₁ hu₁ s) (s + T₀) t ht'
    have h2 : ‖w₀ - w₁‖ ≤ ‖u₀ - u₁‖ * Real.exp ((L_h : ℝ) * T₀) := by
      simpa [w₀, w₁, add_sub_cancel_left] using
        norm_sub_localODEFlow_le_gronwall hA1.contDiff hR hL u₀ u₁ (le_add_of_nonneg_right hT₀)
    have hexp_comb : Real.exp ((L_h : ℝ) * T₀) * Real.exp (-lam * (t - (s + T₀))) =
        Real.exp (((L_h : ℝ) + lam) * T₀) * Real.exp (-lam * (t - s)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← localODEFlow_trans hA1.contDiff hR t (s + T₀) s u₀,
      ← localODEFlow_trans hA1.contDiff hR t (s + T₀) s u₁]
    calc ‖localODEFlow h Rcut t (s + T₀) w₀ - localODEFlow h Rcut t (s + T₀) w₁‖
        ≤ K₁' * ‖w₀ - w₁‖ * Real.exp (-lam * (t - (s + T₀))) := h1
      _ ≤ K₁' * (‖u₀ - u₁‖ * Real.exp ((L_h : ℝ) * T₀)) * Real.exp (-lam * (t - (s + T₀))) := by
          gcongr
      _ = K₁' * ‖u₀ - u₁‖ * (Real.exp ((L_h : ℝ) * T₀) * Real.exp (-lam * (t - (s + T₀)))) := by
          ring
      _ = K₁' * Real.exp (((L_h : ℝ) + lam) * T₀) * ‖u₀ - u₁‖ * Real.exp (-lam * (t - s)) := by
          rw [hexp_comb]; ring
      _ ≤ max 1 K₁' * Real.exp (((L_h : ℝ) + lam) * T₀) * ‖u₀ - u₁‖ *
            Real.exp (-lam * (t - s)) := by gcongr; exact le_max_right 1 K₁'

end CloseSolutions

/-! ### 3. Lemma 5.2 -/

section BoundDh

/-- **Lemma 5.2** (`arXiv:1506.08657v6`): there exists a constant `K₂ ≥ 0`
(independent of `u₀, s, t`) such that for all `u₀ ∈ V^r` and `s ≤ t`,
`∫ τ in s..t, ‖Dh(x(τ, s, u₀)) - Dh(x*)‖ ≤ K₂`. -/
theorem integral_norm_fderiv_sub_le (hA1 : IsDriftAssump h xStar)
    (hr : 0 < r) (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV)
    (hV0 : V xStar = 0) (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₂ ≥ (0 : ℝ),
      ∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s t : ℝ, s ≤ t →
        ∫ τ in s..t, ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - fderiv ℝ h xStar‖ ≤ K₂ := by
  obtain ⟨K₁, hK₁0, hclose⟩ :=
    exists_close_solutions_exp_decay hA1 hr hdomV hV hV0 hVpos hK hR hball
      hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨L_D, hLD0, hLD⟩ := exists_lipschitz_fderiv_on_closedBall hA1.contDiff Rcut
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_pos : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  let R_V := lyapunovRadius xStar V domV r
  have hRV_nonneg : 0 ≤ R_V := lyapunovRadius_nonneg
  have hxStar_sub : xStar ∈ lyapunovSublevel V domV r :=
    mem_lyapunovSublevel_iff.mpr ⟨hxStar, by rw [hV0]; exact hr.le⟩
  have hxStar_ball : xStar ∈ Metric.closedBall 0 Rcut :=
    Metric.ball_subset_closedBall (hball hxStar_sub)
  refine ⟨L_D * K₁ * R_V / lam, by positivity, fun u₀ hu₀ s t hst ↦ ?_⟩
  let x : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₀
  have hfd_cont : Continuous (fderiv ℝ h) := hA1.contDiff.continuous_fderiv (by norm_num)
  have hpt : ∀ τ ∈ Set.Icc s t,
      ‖fderiv ℝ h (x τ) - fderiv ℝ h xStar‖ ≤ (L_D * K₁ * R_V) * Real.exp (-lam * (τ - s)) :=
    fun τ hτ ↦ by
      have hxτ_ball := Metric.ball_subset_closedBall (hball
        (localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball le_rfl hu₀ τ hτ.1).1)
      have hfix := localODEFlow_eq_xStar hA1.contDiff hA1.eq_zero hR hxStar_ball hτ.1
      have hdist : ‖x τ - xStar‖ ≤ K₁ * ‖u₀ - xStar‖ * Real.exp (-lam * (τ - s)) := by
        simpa only [x, hfix] using hclose u₀ hu₀ xStar hxStar_sub s τ hτ.1
      have hu₀_R : ‖u₀ - xStar‖ ≤ R_V := norm_sub_le_lyapunovRadius hK hu₀
      calc ‖fderiv ℝ h (x τ) - fderiv ℝ h xStar‖
          ≤ L_D * ‖x τ - xStar‖ := hLD (x τ) hxτ_ball xStar hxStar_ball
        _ ≤ L_D * (K₁ * ‖u₀ - xStar‖ * Real.exp (-lam * (τ - s))) := by gcongr
        _ ≤ L_D * (K₁ * R_V * Real.exp (-lam * (τ - s))) := by gcongr
        _ = (L_D * K₁ * R_V) * Real.exp (-lam * (τ - s)) := by ring
  calc ∫ τ in s..t, ‖fderiv ℝ h (x τ) - fderiv ℝ h xStar‖
      ≤ ∫ τ in s..t, (L_D * K₁ * R_V) * Real.exp (-lam * (τ - s)) :=
          intervalIntegral.integral_mono_on hst
            ((((hfd_cont.comp (continuous_localODEFlow_time hA1.contDiff hR s u₀)).sub
              continuous_const).norm).intervalIntegrable s t)
            (Continuous.intervalIntegrable (by fun_prop) s t) hpt
    _ = (L_D * K₁ * R_V) * ∫ τ in s..t, Real.exp (-lam * (τ - s)) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (L_D * K₁ * R_V) * (1 / lam) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hlam_pos) (by positivity)
    _ = L_D * K₁ * R_V / lam := by ring

end BoundDh

/-! ### 4. Lemma 5.3 -/

section BoundPhi

private lemma hasDerivAt_exp_sub_mul_const
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t τ : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ NormedSpace.exp ((t - σ) • A))
      (-(NormedSpace.exp ((t - τ) • A) * A)) τ := by
  have h1 : HasDerivAt (fun σ : ℝ ↦ t - σ) (-1) τ := (hasDerivAt_id τ).const_sub t
  have h2 := (hasDerivAt_exp_smul_const A (t - τ)).scomp τ h1
  refine h2.congr_deriv ?_
  simp

private lemma variationalMatrix_variation_of_constants (hA1 : IsDriftAssump h xStar)
    (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ lyapunovSublevel V domV r)
    {s t : ℝ} (hst : s ≤ t) :
    variationalMatrix h Rcut t s u₀ =
      NormedSpace.exp ((t - s) • fderiv ℝ h xStar) +
        ∫ τ in s..t,
          NormedSpace.exp ((t - τ) • fderiv ℝ h xStar) *
            (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - fderiv ℝ h xStar) *
            variationalMatrix h Rcut τ s u₀ := by
  let A := fderiv ℝ h xStar
  let Φ : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ variationalMatrix h Rcut τ s u₀
  let F : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ NormedSpace.exp ((t - τ) • A) * Φ τ
  have hF_deriv : ∀ τ ∈ Set.uIcc s t,
      HasDerivAt F
        (NormedSpace.exp ((t - τ) • A) * (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A) * Φ τ)
        τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hst] at hτ
    have hd1 := hasDerivAt_exp_sub_mul_const A t τ
    have hd2 : HasDerivAt Φ (fderiv ℝ h (localODEFlow h Rcut τ s u₀) * Φ τ) τ := by
      simpa only [ContinuousLinearMap.mul_def] using
        hasDerivAt_variationalMatrix_of_lyapunov hA1 hdomV hV hVpos hK hR hball hu₀ hτ.1
    refine (hd1.mul hd2).congr_deriv ?_
    ext v; simp [ContinuousLinearMap.mul_def]; abel
  have hexp_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_exp_sub_mul_const A t τ).continuousAt
  have hfd_cont : Continuous (fderiv ℝ h) := hA1.contDiff.continuous_fderiv (by norm_num)
  have hcont_int : Continuous fun τ ↦
      NormedSpace.exp ((t - τ) • A) *
        (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A) * Φ τ :=
    (hexp_cont.mul ((hfd_cont.comp (continuous_localODEFlow_time hA1.contDiff hR s u₀)).sub
      continuous_const)).mul (continuous_variationalMatrix_time hA1.contDiff hR s u₀)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_int.intervalIntegrable s t)
  have hFt : F t = Φ t := by
    dsimp only [F]
    rw [sub_self, show (0 : ℝ) • A = 0 from zero_smul ℝ A, NormedSpace.exp_zero, one_mul]
  have hFs : F s = NormedSpace.exp ((t - s) • A) := by
    simp only [F, Φ, variationalMatrix_self, ← ContinuousLinearMap.one_def, mul_one]
  rw [hFt, hFs] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- **Lemma 5.3** (`arXiv:1506.08657v6`): there exists a constant `K₃ ≥ 0`
(independent of `u₀, s, t`) such that for all `u₀ ∈ V^r` and `s ≤ t`,
`‖Φ(t, s, u₀)‖ ≤ K₃ * exp (-λ * (t - s))`. -/
theorem norm_variationalMatrix_le (hA1 : IsDriftAssump h xStar)
    (hr : 0 < r) (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV)
    (hV0 : V xStar = 0) (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₃ ≥ (0 : ℝ),
      ∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s t : ℝ, s ≤ t →
        ‖variationalMatrix h Rcut t s u₀‖ ≤
          K₃ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s)) := by
  obtain ⟨K₂, hK₂0, hDh⟩ :=
    integral_norm_fderiv_sub_le hA1 hr hdomV hxStar hV hV0 hVpos hK hR hball
      hlam' hκ0 hκ1 hKtilde hexp
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_le : lam ≤ lam' := decayRateLambda_le hKtilde hlam'.le hκ0.le
  have hKpos : 0 < Ktilde := by linarith
  refine ⟨Ktilde * Real.exp (Ktilde * K₂), by positivity, fun u₀ hu₀ s t hst ↦ ?_⟩
  let A := fderiv ℝ h xStar
  let Φ : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ variationalMatrix h Rcut τ s u₀
  let φ : ℝ → ℝ := fun u ↦ Real.exp (lam * u) * ‖Φ u‖
  let k : ℝ → ℝ := fun τ ↦ Ktilde * ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A‖
  have hx_cont := continuous_localODEFlow_time hA1.contDiff hR s u₀
  have hΦ_cont := continuous_variationalMatrix_time hA1.contDiff hR s u₀
  have hfd_cont : Continuous (fderiv ℝ h) := hA1.contDiff.continuous_fderiv (by norm_num)
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hΦ_cont.norm
  have hk_cont : Continuous k :=
    continuous_const.mul (((hfd_cont.comp hx_cont).sub continuous_const).norm)
  have hexp_lam : ∀ δ : ℝ, 0 ≤ δ →
      ‖NormedSpace.exp (δ • A)‖ ≤ Ktilde * Real.exp (-lam * δ) := fun δ hδ ↦
    (hexp δ hδ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) hKpos.le)
  have hgron_hyp : ∀ u ∈ Set.Icc s t,
      φ u ≤ Ktilde * Real.exp (lam * s) + ∫ τ in s..u, k τ * φ τ := fun u hu ↦ by
    have hvoc := variationalMatrix_variation_of_constants hA1 hdomV hV hVpos hK hR hball hu₀ hu.1
    have hexp_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((u - τ) • A) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_exp_sub_mul_const A u τ).continuousAt
    have hnorm_u : ‖Φ u‖ ≤ Ktilde * Real.exp (-lam * (u - s)) +
        ∫ τ in s..u, Ktilde * Real.exp (-lam * (u - τ)) *
          ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A‖ * ‖Φ τ‖ := by
      calc ‖Φ u‖
          ≤ ‖NormedSpace.exp ((u - s) • A)‖ +
              ‖∫ τ in s..u, NormedSpace.exp ((u - τ) • A) *
                (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A) * Φ τ‖ := by
              rw [show Φ u = _ from hvoc]; exact norm_add_le _ _
        _ ≤ Ktilde * Real.exp (-lam * (u - s)) +
              ∫ τ in s..u, ‖NormedSpace.exp ((u - τ) • A) *
                (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A) * Φ τ‖ := by
              gcongr
              · exact hexp_lam (u - s) (sub_nonneg.mpr hu.1)
              · exact intervalIntegral.norm_integral_le_integral_norm hu.1
        _ ≤ Ktilde * Real.exp (-lam * (u - s)) +
              ∫ τ in s..u, Ktilde * Real.exp (-lam * (u - τ)) *
                ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A‖ * ‖Φ τ‖ := by
              gcongr
              refine intervalIntegral.integral_mono_on hu.1
                ((((hexp_cont.mul ((hfd_cont.comp hx_cont).sub continuous_const)).mul
                  hΦ_cont).norm).intervalIntegrable s u)
                ((((continuous_const.mul (Real.continuous_exp.comp
                  (continuous_const.mul (continuous_const.sub continuous_id)))).mul
                  (((hfd_cont.comp hx_cont).sub continuous_const).norm)).mul
                  hΦ_cont.norm).intervalIntegrable s u) fun τ hτ ↦ ?_
              have hdec := hexp_lam (u - τ) (sub_nonneg.mpr hτ.2)
              calc ‖NormedSpace.exp ((u - τ) • A) *
                      (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A) * Φ τ‖
                  ≤ ‖NormedSpace.exp ((u - τ) • A) *
                      (fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A)‖ * ‖Φ τ‖ := norm_mul_le _ _
                _ ≤ ‖NormedSpace.exp ((u - τ) • A)‖ *
                      ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A‖ * ‖Φ τ‖ :=
                      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
                _ ≤ (Ktilde * Real.exp (-lam * (u - τ))) *
                      ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A‖ * ‖Φ τ‖ := by gcongr
    have hmul := mul_le_mul_of_nonneg_left hnorm_u (Real.exp_pos (lam * u)).le
    rw [mul_add, ← intervalIntegral.integral_const_mul] at hmul
    have h1 : Real.exp (lam * u) * (Ktilde * Real.exp (-lam * (u - s))) =
        Ktilde * Real.exp (lam * s) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have h2 : (fun τ ↦ Real.exp (lam * u) * (Ktilde * Real.exp (-lam * (u - τ)) *
          ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - A‖ * ‖Φ τ‖)) = fun τ ↦ k τ * φ τ := by
      ext τ; dsimp only [k, φ]
      have hexp_eq : Real.exp (lam * u) * Real.exp (-lam * (u - τ)) = Real.exp (lam * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp_eq]; ring
    rwa [h1, h2] at hmul
  have hgron := scalar_gronwall_of_continuous hst hφ_cont hk_cont
    (fun τ _ ↦ mul_nonneg hKpos.le (norm_nonneg _)) hgron_hyp t ⟨hst, le_rfl⟩
  have hint_k : ∫ τ in s..t, k τ ≤ Ktilde * K₂ := by
    dsimp only [k]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hDh u₀ hu₀ s t hst) hKpos.le
  have hφ_le := hgron.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_k) (by positivity))
  have hfinal := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-lam * t)).le
  have hlhs : Real.exp (-lam * t) * (Real.exp (lam * t) * ‖Φ t‖) = ‖Φ t‖ := by
    rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-lam * t) * (Ktilde * Real.exp (lam * s) * Real.exp (Ktilde * K₂)) =
      Ktilde * Real.exp (Ktilde * K₂) * Real.exp (-lam * (t - s)) := by
    have : Real.exp (-lam * t) * Real.exp (lam * s) = Real.exp (-lam * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]; ring
  rwa [hlhs, hrhs] at hfinal

end BoundPhi

/-! ### 5. Lemma 5.4 -/

section BoundPhiDiff

private lemma variationalMatrix_comp_inv (hh : ContDiff ℝ 2 h) (hR : 0 < Rcut) (τ s : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    (variationalMatrix h Rcut τ s u₀) *
        (variationalMatrix h Rcut s τ (localODEFlow h Rcut τ s u₀)) = 1 := by
  have htr : localODEFlow h Rcut s τ (localODEFlow h Rcut τ s u₀) = u₀ := by
    rw [localODEFlow_trans hh hR s τ s u₀, localODEFlow_self]
  have hcomp := variationalMatrix_comp_flow hh hR τ s τ (localODEFlow h Rcut τ s u₀)
  rw [htr, variationalMatrix_self] at hcomp
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using hcomp.symm

private lemma hasDerivAt_variationalMatrix_second (hA1 : IsDriftAssump h xStar)
    (hdomV : IsOpen domV) (hV : ContDiffOn ℝ 1 V domV)
    (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ lyapunovSublevel V domV r)
    (t s : ℝ) {τ : ℝ} (hτ : s ≤ τ) :
    HasDerivAt (fun σ ↦ variationalMatrix h Rcut t σ (localODEFlow h Rcut σ s u₀))
      (-(variationalMatrix h Rcut t τ (localODEFlow h Rcut τ s u₀) *
        fderiv ℝ h (localODEFlow h Rcut τ s u₀))) τ := by
  let x₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun σ ↦ localODEFlow h Rcut σ s u₀
  let Ψ₀ : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun σ ↦ variationalMatrix h Rcut t σ (x₀ σ)
  let Φ₀ : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun σ ↦ variationalMatrix h Rcut σ s u₀
  let Φ₀_inv := variationalMatrix h Rcut s τ (x₀ τ)
  have hcomp : ∀ σ : ℝ, Ψ₀ σ * Φ₀ σ = Φ₀ t := fun σ ↦
    (variationalMatrix_comp_flow hA1.contDiff hR t σ s u₀).symm
  have hinv : Φ₀ τ * Φ₀_inv = 1 := variationalMatrix_comp_inv hA1.contDiff hR τ s u₀
  have hslope_eq : ∀ σ : ℝ, slope Ψ₀ τ σ = -(Ψ₀ σ * slope Φ₀ τ σ * Φ₀_inv) := fun σ ↦ by
    rw [slope_def_module, slope_def_module]
    have hdiff : -(Ψ₀ σ * (Φ₀ σ - Φ₀ τ) * Φ₀_inv) = Ψ₀ σ - Ψ₀ τ := by
      calc -(Ψ₀ σ * (Φ₀ σ - Φ₀ τ) * Φ₀_inv)
          = -((Ψ₀ σ * Φ₀ σ) * Φ₀_inv - Ψ₀ σ * (Φ₀ τ * Φ₀_inv)) := by
              simp only [mul_sub, sub_mul, mul_assoc]
        _ = -((Ψ₀ τ * Φ₀ τ) * Φ₀_inv - Ψ₀ σ * 1) := by rw [hcomp σ, ← hcomp τ, hinv]
        _ = -(Ψ₀ τ * (Φ₀ τ * Φ₀_inv) - Ψ₀ σ) := by rw [mul_assoc, mul_one]
        _ = Ψ₀ σ - Ψ₀ τ := by rw [hinv, mul_one, neg_sub]
    rw [← hdiff, smul_neg]
    ext v; simp [ContinuousLinearMap.mul_def]
  rw [hasDerivAt_iff_tendsto_slope]
  have hΨ₀_cont : Continuous Ψ₀ :=
    (continuous_variationalMatrix hA1.contDiff hR).comp
      ((continuous_const.prodMk continuous_id).prodMk
        (continuous_localODEFlow_time hA1.contDiff hR s u₀))
  have hΦ₀_deriv : HasDerivAt Φ₀ (fderiv ℝ h (x₀ τ) * Φ₀ τ) τ := by
    simpa only [ContinuousLinearMap.mul_def] using
      hasDerivAt_variationalMatrix_of_lyapunov hA1 hdomV hV hVpos hK hR hball hu₀ hτ
  have hlim : Tendsto (fun σ ↦ -(Ψ₀ σ * slope Φ₀ τ σ * Φ₀_inv)) (𝓝[≠] τ)
      (𝓝 (-(Ψ₀ τ * (fderiv ℝ h (x₀ τ) * Φ₀ τ) * Φ₀_inv))) :=
    (((hΨ₀_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.mp hΦ₀_deriv)).mul tendsto_const_nhds).neg
  have htarget : -(Ψ₀ τ * (fderiv ℝ h (x₀ τ) * Φ₀ τ) * Φ₀_inv) =
      -(Ψ₀ τ * fderiv ℝ h (x₀ τ)) := by
    rw [mul_assoc (Ψ₀ τ), mul_assoc (fderiv ℝ h (x₀ τ)), hinv, mul_one]
  rw [htarget] at hlim
  exact hlim.congr fun σ ↦ (hslope_eq σ).symm

/-- **Lemma 5.4** (`arXiv:1506.08657v6`): there exists a constant `K₄ ≥ 0`
(independent of `u₀, u₁, s, t`) such that for all `u₀, u₁ ∈ V^r` and `s ≤ t`,
`‖Φ(t, s, u₀) - Φ(t, s, u₁)‖ ≤ K₄ * exp (-λ * (t - s)) * ‖u₀ - u₁‖`. -/
theorem norm_variationalMatrix_sub_le (hA1 : IsDriftAssump h xStar)
    (hr : 0 < r) (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV)
    (hV0 : V xStar = 0) (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₄ ≥ (0 : ℝ),
      ∀ u₀ ∈ lyapunovSublevel V domV r, ∀ u₁ ∈ lyapunovSublevel V domV r,
      ∀ s t : ℝ, s ≤ t →
        ‖variationalMatrix h Rcut t s u₀ - variationalMatrix h Rcut t s u₁‖ ≤
          K₄ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s)) * ‖u₀ - u₁‖ := by
  obtain ⟨K₁, hK₁0, hclose⟩ :=
    exists_close_solutions_exp_decay hA1 hr hdomV hV hV0 hVpos hK hR hball
      hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₃, hK₃0, hPhi⟩ :=
    norm_variationalMatrix_le hA1 hr hdomV hxStar hV hV0 hVpos hK hR hball
      hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨L_D, hLD0, hLD⟩ := exists_lipschitz_fderiv_on_closedBall hA1.contDiff Rcut
  let lam := decayRateLambda Ktilde lam' κ
  have hlam_pos : 0 < lam := decayRateLambda_pos hKtilde hlam' hκ1
  refine ⟨K₃ ^ 2 * L_D * K₁ / lam, by positivity, fun u₀ hu₀ u₁ hu₁ s t hst ↦ ?_⟩
  let x₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₀
  let x₁ : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ localODEFlow h Rcut τ s u₁
  let Ψ₀ : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ variationalMatrix h Rcut t τ (x₀ τ)
  let Φ₁ : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ variationalMatrix h Rcut τ s u₁
  let G : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun τ ↦ Ψ₀ τ * Φ₁ τ
  have hG_deriv : ∀ τ ∈ Set.uIcc s t,
      HasDerivAt G (Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)) * Φ₁ τ) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hst] at hτ
    have hd1 := hasDerivAt_variationalMatrix_second hA1 hdomV hV hVpos hK hR hball hu₀ t s hτ.1
    have hd2 : HasDerivAt Φ₁ (fderiv ℝ h (x₁ τ) * Φ₁ τ) τ := by
      simpa only [ContinuousLinearMap.mul_def] using
        hasDerivAt_variationalMatrix_of_lyapunov hA1 hdomV hV hVpos hK hR hball hu₁ hτ.1
    refine (hd1.mul hd2).congr_deriv ?_
    ext v; simp [ContinuousLinearMap.mul_def, Ψ₀, x₀]; abel
  have hΨ₀_cont : Continuous Ψ₀ :=
    (continuous_variationalMatrix hA1.contDiff hR).comp
      ((continuous_const.prodMk continuous_id).prodMk
        (continuous_localODEFlow_time hA1.contDiff hR s u₀))
  have hfd_cont : Continuous (fderiv ℝ h) := hA1.contDiff.continuous_fderiv (by norm_num)
  have hint_G : IntervalIntegrable
      (fun τ ↦ Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)) * Φ₁ τ) volume s t :=
    ((hΨ₀_cont.mul ((hfd_cont.comp (continuous_localODEFlow_time hA1.contDiff hR s u₁)).sub
      (hfd_cont.comp (continuous_localODEFlow_time hA1.contDiff hR s u₀)))).mul
      (continuous_variationalMatrix_time hA1.contDiff hR s u₁)).intervalIntegrable s t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_G
  have hGt : G t = variationalMatrix h Rcut t s u₁ := by
    simp only [G, Ψ₀, Φ₁, variationalMatrix_self, ← ContinuousLinearMap.one_def, one_mul]
  have hGs : G s = variationalMatrix h Rcut t s u₀ := by
    simp only [G, Ψ₀, Φ₁, x₀, localODEFlow_self, variationalMatrix_self,
      ← ContinuousLinearMap.one_def, mul_one]
  rw [hGt, hGs] at hftc
  have hpt : ∀ τ ∈ Set.Icc s t,
      ‖Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)) * Φ₁ τ‖ ≤
        (K₃ ^ 2 * L_D * K₁ * Real.exp (-lam * (t - s)) * ‖u₀ - u₁‖) *
          Real.exp (-lam * (τ - s)) := fun τ hτ ↦ by
    have hx₀_sub :=
      (localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball le_rfl hu₀ τ hτ.1).1
    have hx₁_sub :=
      (localODEFlow_mem_sublevel_of_lyapunov hA1 hdomV hV hVpos hK hR hball le_rfl hu₁ τ hτ.1).1
    have hΨ_b : ‖Ψ₀ τ‖ ≤ K₃ * Real.exp (-lam * (t - τ)) := hPhi (x₀ τ) hx₀_sub τ t hτ.2
    have hΦ_b : ‖Φ₁ τ‖ ≤ K₃ * Real.exp (-lam * (τ - s)) := hPhi u₁ hu₁ s τ hτ.1
    have hD_b : ‖fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)‖ ≤
        L_D * (K₁ * ‖u₀ - u₁‖ * Real.exp (-lam * (τ - s))) := by
      have h1 := hLD (x₁ τ) (Metric.ball_subset_closedBall (hball hx₁_sub))
        (x₀ τ) (Metric.ball_subset_closedBall (hball hx₀_sub))
      rw [norm_sub_rev (x₁ τ) (x₀ τ)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hclose u₀ hu₀ u₁ hu₁ s τ hτ.1) hLD0)
    have hexp_mul : Real.exp (-lam * (t - τ)) * Real.exp (-lam * (τ - s)) =
        Real.exp (-lam * (t - s)) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)) * Φ₁ τ‖
        ≤ ‖Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ))‖ * ‖Φ₁ τ‖ := norm_mul_le _ _
      _ ≤ ‖Ψ₀ τ‖ * ‖fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)‖ * ‖Φ₁ τ‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (K₃ * Real.exp (-lam * (t - τ))) *
            (L_D * (K₁ * ‖u₀ - u₁‖ * Real.exp (-lam * (τ - s)))) *
            (K₃ * Real.exp (-lam * (τ - s))) := by gcongr
      _ = (K₃ ^ 2 * L_D * K₁ * (Real.exp (-lam * (t - τ)) * Real.exp (-lam * (τ - s))) *
            ‖u₀ - u₁‖) * Real.exp (-lam * (τ - s)) := by ring
      _ = (K₃ ^ 2 * L_D * K₁ * Real.exp (-lam * (t - s)) * ‖u₀ - u₁‖) *
            Real.exp (-lam * (τ - s)) := by rw [hexp_mul]
  rw [norm_sub_rev, ← hftc]
  calc ‖∫ τ in s..t, Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)) * Φ₁ τ‖
      ≤ ∫ τ in s..t, ‖Ψ₀ τ * (fderiv ℝ h (x₁ τ) - fderiv ℝ h (x₀ τ)) * Φ₁ τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hst
    _ ≤ ∫ τ in s..t, (K₃ ^ 2 * L_D * K₁ * Real.exp (-lam * (t - s)) * ‖u₀ - u₁‖) *
          Real.exp (-lam * (τ - s)) :=
          intervalIntegral.integral_mono_on hst hint_G.norm
            (Continuous.intervalIntegrable (by fun_prop) s t) hpt
    _ = (K₃ ^ 2 * L_D * K₁ * Real.exp (-lam * (t - s)) * ‖u₀ - u₁‖) *
          ∫ τ in s..t, Real.exp (-lam * (τ - s)) :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (K₃ ^ 2 * L_D * K₁ * Real.exp (-lam * (t - s)) * ‖u₀ - u₁‖) * (1 / lam) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hlam_pos) (by positivity)
    _ = K₃ ^ 2 * L_D * K₁ / lam * Real.exp (-lam * (t - s)) * ‖u₀ - u₁‖ := by ring

end BoundPhiDiff

/-! ### 6. Bundled Section 5 Flow and Variational Bounds -/

section BundledBounds

/-- Combined Section 5 continuous-time ODE and variational bounds (Lemmas 5.1–5.4) with shared
constants `K₁, K₂, K₃, K₄ ≥ 0` depending only on the ODE and Lyapunov sublevel setup
`(h, xStar, V, domV, r, lam', κ, Ktilde, Rcut)`. -/
theorem exists_flow_and_variational_bounds (hA1 : IsDriftAssump h xStar)
    (hr : 0 < r) (hdomV : IsOpen domV) (hxStar : xStar ∈ domV) (hV : ContDiffOn ℝ 1 V domV)
    (hV0 : V xStar = 0) (hVpos : ∀ x ∈ domV, x ≠ xStar → 0 < V x ∧ fderiv ℝ V x (h x) < 0)
    (hK : IsCompact (lyapunovSublevel V domV r)) (hR : 0 < Rcut)
    (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₁ ≥ (0 : ℝ), ∃ K₂ ≥ (0 : ℝ), ∃ K₃ ≥ (0 : ℝ), ∃ K₄ ≥ (0 : ℝ),
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ u₁ ∈ lyapunovSublevel V domV r,
        ∀ s t : ℝ, s ≤ t →
          ‖localODEFlow h Rcut t s u₀ - localODEFlow h Rcut t s u₁‖ ≤
            K₁ * ‖u₀ - u₁‖ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s))) ∧
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s t : ℝ, s ≤ t →
        ∫ τ in s..t, ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - fderiv ℝ h xStar‖ ≤ K₂) ∧
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s t : ℝ, s ≤ t →
        ‖variationalMatrix h Rcut t s u₀‖ ≤
          K₃ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s))) ∧
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ u₁ ∈ lyapunovSublevel V domV r,
        ∀ s t : ℝ, s ≤ t →
          ‖variationalMatrix h Rcut t s u₀ - variationalMatrix h Rcut t s u₁‖ ≤
            K₄ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s)) * ‖u₀ - u₁‖) := by
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_close_solutions_exp_decay hA1 hr hdomV hV hV0 hVpos hK
    hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₂, hK₂, hb₂⟩ := integral_norm_fderiv_sub_le hA1 hr hdomV hxStar hV hV0 hVpos hK
    hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₃, hK₃, hb₃⟩ := norm_variationalMatrix_le hA1 hr hdomV hxStar hV hV0 hVpos hK
    hR hball hlam' hκ0 hκ1 hKtilde hexp
  obtain ⟨K₄, hK₄, hb₄⟩ := norm_variationalMatrix_sub_le hA1 hr hdomV hxStar hV hV0 hVpos hK
    hR hball hlam' hκ0 hκ1 hKtilde hexp
  exact ⟨K₁, hK₁, K₂, hK₂, K₃, hK₃, K₄, hK₄, hb₁, hb₂, hb₃, hb₄⟩

/-- Specialization of `exists_flow_and_variational_bounds` to the standing Lyapunov assumption
`IsLyapunovAssump`. -/
theorem exists_flow_and_variational_bounds_of_isLyapunovAssump
    {B : Set (EuclideanSpace ℝ (Fin d))} {r₀ ε ε₀ : ℝ}
    (hA1 : IsDriftAssump h xStar) (hA4 : IsLyapunovAssump h xStar V domV B r r₀ ε ε₀)
    (hR : 0 < Rcut) (hball : lyapunovSublevel V domV r ⊆ Metric.ball 0 Rcut)
    (hlam' : 0 < lam') (hκ0 : 0 < κ) (hκ1 : κ < 1) (hKtilde : 1 ≤ Ktilde)
    (hexp : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • fderiv ℝ h xStar)‖ ≤ Ktilde * Real.exp (-lam' * t)) :
    ∃ K₁ ≥ (0 : ℝ), ∃ K₂ ≥ (0 : ℝ), ∃ K₃ ≥ (0 : ℝ), ∃ K₄ ≥ (0 : ℝ),
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ u₁ ∈ lyapunovSublevel V domV r,
        ∀ s t : ℝ, s ≤ t →
          ‖localODEFlow h Rcut t s u₀ - localODEFlow h Rcut t s u₁‖ ≤
            K₁ * ‖u₀ - u₁‖ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s))) ∧
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s t : ℝ, s ≤ t →
        ∫ τ in s..t, ‖fderiv ℝ h (localODEFlow h Rcut τ s u₀) - fderiv ℝ h xStar‖ ≤ K₂) ∧
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ s t : ℝ, s ≤ t →
        ‖variationalMatrix h Rcut t s u₀‖ ≤
          K₃ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s))) ∧
      (∀ u₀ ∈ lyapunovSublevel V domV r, ∀ u₁ ∈ lyapunovSublevel V domV r,
        ∀ s t : ℝ, s ≤ t →
          ‖variationalMatrix h Rcut t s u₀ - variationalMatrix h Rcut t s u₁‖ ≤
            K₄ * Real.exp (-decayRateLambda Ktilde lam' κ * (t - s)) * ‖u₀ - u₁‖) :=
  exists_flow_and_variational_bounds hA1 (hA4.r₀_pos.trans hA4.r₀_lt_r) hA4.isOpen_domV
    hA4.xStar_mem_domV hA4.contDiffOn_V hA4.V_xStar
    (fun _ hx hne ↦ hA4.V_pos_and_deriv_neg hx hne) hA4.isCompact_sublevel
    hR hball hlam' hκ0 hκ1 hKtilde hexp

end BundledBounds

end Papers.arxiv_1506_08657
