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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Energy Asymptotics and Monotone Convergence

This module establishes Lemma 2.1, the reduced-modulus limit formula, weak and classical forms of
Lemma 2.2, Rademacher differentiability and subtraction closure for admissible test functions, and
monotone convergence of punctured Dirichlet integrals in $\mathbb{R}^n$ ($n \ge 3$), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1511_01662.IsLocallyLipOffFiniteAdmissible.ae_differentiableAt`,
  `Papers.arxiv_1511_01662.IsAdmissibleFunc.sub`,
  `Papers.arxiv_1511_01662.IsAdmissibleFunc.sub_potentialFunWith`,
  `Papers.arxiv_1511_01662.IsAdmissibleFunc.sub_potentialFun`,
  `Papers.arxiv_1511_01662.IsLocallyLipOffFiniteAdmissible.sub_potentialFunWith`,
  `Papers.arxiv_1511_01662.IsLocallyLipOffFiniteAdmissible.sub_potentialFun`:
  almost-everywhere differentiability and subtraction closure of admissible functions.
* `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_potentialFunWith`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_potentialFun`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_potentialFunWith_sub_eq_reducedModulusWith`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_potentialFun_sub_eq_reducedModulus`:
  asymptotic expansion of the punctured Dirichlet energy of a potential function (Lemma 2.1) and
  the limit formula for the reduced modulus $M(D, \Gamma, Z, \Delta)$.
* `Papers.arxiv_1511_01662.tendsto_setIntegral_norm_w1pGradient_sub_potentialFunWith`,
  `Papers.arxiv_1511_01662.tendsto_setIntegral_norm_w1pGradient_sub_potentialFun`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_sub_potentialFunWith`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_sub_potentialFun`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_sub_potentialFunWith_of_locallyLip`,
  `Papers.arxiv_1511_01662.tendsto_dirichletIntegral_sub_potentialFun_of_locallyLip`:
  weak and classical energy comparison identities (Lemma 2.2).
* `Papers.arxiv_1511_01662.integrableOn_dirichlet_of_tendsto_puncturedDomain`:
  monotone convergence of punctured Dirichlet integrals to the full-domain Dirichlet integral.

## Source correspondence

* Section 2: Lemma 2.1, Lemma 2.2, and the limit formula for $M(D, \Gamma, Z, \Delta)$ of
  `arXiv:1511.01662v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_01662

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Rademacher differentiability and subtraction of admissible functions -/

section SubAdmissible

variable {n m : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))}
  {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ b δ' b' : Fin m → ℝ}
  {v w : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma differentiableAt_of_subsingleton {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton E]
    (f : E → F) (x : E) : DifferentiableAt ℝ f x :=
  ⟨0, hasFDerivAt_iff_isLittleO_nhds_zero.mpr <| (Asymptotics.isLittleO_zero _ _).congr'
    (Filter.Eventually.of_forall fun h ↦ by simp [Subsingleton.elim h 0])
    (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

private lemma ae_differentiableAt_potentialFunWith
    (hD : IsBoundedDomain D) {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hz : IsValidPoleConfig D Γ z δ) (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ (potentialFunWith g δ) x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ae_of_all _ fun x ↦ differentiableAt_of_subsingleton _ x
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hne : ∀ᵐ x ∂volume.restrict D, x ∉ Set.range z :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr ((Set.finite_range z).measure_zero _))
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet, hne] with x hxD hxz
    rw [potentialFunWith_def]
    refine DifferentiableAt.fun_sum fun k _ ↦ (((hg k).harmonicOnNhd x
      ⟨hxD, fun h ↦ hxz ⟨k, h.symm⟩⟩).1.differentiableAt (by norm_num)).const_mul (δ k)

/-- **Rademacher differentiability for `IsLocallyLipOffFiniteAdmissible` functions**: every
locally-Lipschitz-off-finite-set admissible function is classically differentiable almost
everywhere on $D$. -/
theorem IsLocallyLipOffFiniteAdmissible.ae_differentiableAt
    (h : IsLocallyLipOffFiniteAdmissible D Γ z δ b v) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ v x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ae_of_all _ fun x ↦ differentiableAt_of_subsingleton _ x
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    rw [isLocallyLipOffFiniteAdmissible_iff] at h
    rcases h with ⟨hD, ⟨E, hE_fin, hlip⟩, -, -, -, -⟩
    have hfin : (Set.range z ∪ E).Finite := (Set.finite_range z).union hE_fin
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (hfin.measure_zero _)),
      ae_restrict_of_ae (hlip.ae_differentiableAt_of_mem (hD.isOpen.sdiff hfin.isClosed))] with
      x hxD hxnot hxrad
    exact hxrad ⟨hxD, hxnot⟩

/-- Difference of two Sobolev-admissible functions that are differentiable almost everywhere on $D$
is Sobolev-admissible with weights $\delta - \delta'$ and expansion constants $b - b'$. -/
theorem IsAdmissibleFunc.sub
    (hv : IsAdmissibleFunc D Γ z δ b v) (hw : IsAdmissibleFunc D Γ z δ' b' w)
    (hv_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ v x)
    (hw_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ w x) :
    IsAdmissibleFunc D Γ z (δ - δ') (b - b') (v - w) := by
  have hD := hv.isBoundedDomain
  rw [isAdmissibleFunc_iff]
  refine ⟨hD, hv.continuousOn.sub hw.continuousOn, fun x hx ↦ by
      simp [hv.eq_zero_on x hx, hw.eq_zero_on x hx], fun k ↦
      ((hv.tendsto_sub k).sub (hw.tendsto_sub k)).congr fun x ↦ by simp only [Pi.sub_apply]; ring,
    fun r hr ↦ ?_⟩
  obtain ⟨Wv, hWv_val, hWv_grad⟩ := hv.exists_w1p_away hr
  obtain ⟨Ww, hWw_val, hWw_grad⟩ := hw.exists_w1p_away hr
  have hsub : closedPuncturedDomain D z r ⊆ D := fun _ hx ↦ (mem_closedPuncturedDomain_iff.mp hx).1
  refine ⟨Wv - Ww, ?_, ?_⟩
  · have hval : TauCeti.W1p.value (Wv - Ww) = TauCeti.W1p.value Wv - TauCeti.W1p.value Ww := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    filter_upwards [hval ▸ Lp.coeFn_sub (TauCeti.W1p.value Wv) (TauCeti.W1p.value Ww),
      hWv_val, hWw_val] with x hx hxv hxw
    simp only [hx, Pi.sub_apply, hxv, hxw]
  · have hgrad :
        TauCeti.W1p.gradient (Wv - Ww) = TauCeti.W1p.gradient Wv - TauCeti.W1p.gradient Ww := by
      rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    filter_upwards [hgrad ▸ Lp.coeFn_sub (TauCeti.W1p.gradient Wv) (TauCeti.W1p.gradient Ww),
      hWv_grad, hWw_grad, ae_restrict_of_ae_restrict_of_subset hsub hv_diff,
      ae_restrict_of_ae_restrict_of_subset hsub hw_diff] with x hx hxgv hxgw hdv hdw
    rw [hx, Pi.sub_apply, hxgv, hxgw, ← TauCeti.gradient_sub hdv hdw]

/-- Subtracting a witness multipole potential `potentialFunWith g δ` from an almost-everywhere
differentiable admissible function cancels the pole weights and shifts the expansion constants to
$b - a$. -/
theorem IsAdmissibleFunc.sub_potentialFunWith
    (hv : IsAdmissibleFunc D Γ z δ b v) (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    (hv_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ v x) :
    IsAdmissibleFunc D Γ z 0 (b - expansionConstWith g c z δ) (v - potentialFunWith g δ) := by
  simpa using hv.sub (isAdmissibleFunc_potentialFunWith hv.isBoundedDomain hz hg) hv_diff
    (ae_differentiableAt_potentialFunWith hv.isBoundedDomain hz hg)

/-- Subtracting `potentialFun D Γ z δ` from an almost-everywhere differentiable admissible function
cancels the pole weights and shifts the expansion constants to $b - a$. -/
theorem IsAdmissibleFunc.sub_potentialFun
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hv : IsAdmissibleFunc D Γ z δ b v)
    (hv_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ v x) :
    IsAdmissibleFunc D Γ z 0 (b - expansionConst D Γ z δ) (v - potentialFun D Γ z δ) := by
  have hexp_eq : expansionConst D Γ z δ = expansionConstWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ :=
    funext fun _ ↦ expansionConst_eq_expansionConstWith
  rw [potentialFun_eq_potentialFunWith, hexp_eq]
  exact hv.sub_potentialFunWith hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l)) hv_diff

/-- Subtracting `potentialFunWith g δ` from a `IsLocallyLipOffFiniteAdmissible` function gives an
`IsAdmissibleFunc` with zero pole weights and expansion constants $b - a$. -/
theorem IsLocallyLipOffFiniteAdmissible.sub_potentialFunWith (hn : 3 ≤ n)
    (hv : IsLocallyLipOffFiniteAdmissible D Γ z δ b v) (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    IsAdmissibleFunc D Γ z 0 (b - expansionConstWith g c z δ) (v - potentialFunWith g δ) :=
  (hv.isAdmissibleFunc hn).sub_potentialFunWith hz hg hv.ae_differentiableAt

/-- Subtracting `potentialFun D Γ z δ` from a `IsLocallyLipOffFiniteAdmissible` function gives an
`IsAdmissibleFunc` with zero pole weights and expansion constants $b - a$. -/
theorem IsLocallyLipOffFiniteAdmissible.sub_potentialFun
    (hpair : IsWeakRobinPair D Γ) (hz : IsValidPoleConfig D Γ z δ)
    (hv : IsLocallyLipOffFiniteAdmissible D Γ z δ b v) :
    IsAdmissibleFunc D Γ z 0 (b - expansionConst D Γ z δ) (v - potentialFun D Γ z δ) :=
  (hv.isAdmissibleFunc hpair.dim_ge_three).sub_potentialFun hpair hz hv.ae_differentiableAt

end SubAdmissible

/-! ### 2. Energy asymptotics (Lemma 2.1, limit formula for M, and Lemma 2.2) -/

section EnergyAsymptotics

variable {n m : ℕ} {D Γ : Set (EuclideanSpace ℝ (Fin n))}
  {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ b : Fin m → ℝ}

private lemma integrableOn_sphere_of_continuousOn {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (sphere c r)) :
    IntegrableOn f (sphere c r) μHE[n - 1] := by
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound (euclideanHausdorffMeasure_sphere_lt_top n c hr)
    (hf.aestronglyMeasurable isClosed_sphere.measurableSet) M
    ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun _ hx ↦ hM _ hx)

private lemma sphere_hausdorff_real_eq (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    μHE[n - 1].real (sphere c r) = unitSphereArea n * r ^ (n - 1) := by
  rw [Measure.real_def, euclideanHausdorffMeasure_sphere_eq_ofReal n c hr,
    ENNReal.toReal_ofReal (mul_nonneg (unitSphereArea_nonneg n) (pow_nonneg hr.le _))]

private lemma rpow_one_sub_mul_pow (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ (1 - (n : ℝ)) * r ^ (n - 1) = 1 := by
  rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hr]; simp

private lemma setIntegral_sphere_pow_const (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    ∫ _ in sphere c r, α * r ^ (1 - (n : ℝ)) ∂μHE[n - 1] = α * unitSphereArea n := by
  rw [setIntegral_const, smul_eq_mul, sphere_hausdorff_real_eq c hr,
    show unitSphereArea n * r ^ (n - 1) * (α * r ^ (1 - (n : ℝ))) =
      α * unitSphereArea n * (r ^ (1 - (n : ℝ)) * r ^ (n - 1)) by ring,
    rpow_one_sub_mul_pow hn hr, mul_one]

private lemma harmonicAt_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ i ∈ s, HarmonicAt (f i) x) : HarmonicAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  | insert j s hj ih =>
    have hadd := (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    have h_eq : f j + (fun y ↦ ∑ i ∈ s, f i y) = fun y ↦ ∑ i ∈ insert j s, f i y := by
      ext y; simp [Finset.sum_insert hj]
    exact h_eq ▸ hadd

private def regularPart {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (z : Fin m → EuclideanSpace ℝ (Fin n)) (δ : Fin m → ℝ) (k : Fin m) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Function.update
    (fun y ↦ potentialFunWith g δ y - δ k * fundamentalConst n * ‖y - z k‖ ^ (2 - (n : ℝ)))
    (z k) (expansionConstWith g c z δ k)

private lemma regularPart_spec (hn : 3 ≤ n) (_hD : IsBoundedDomain D)
    (hz : IsValidPoleConfig D Γ z δ) {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ l : Fin m, IsRobinFunction D Γ (z l) (g l) (c l)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_sub : ∀ l : Fin m, closedBall (z l) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀))) (k : Fin m) :
    let h := regularPart (g := g) (c := c) z δ k
    HarmonicOnNhd h (ball (z k) (2 * r₀)) ∧ h (z k) = expansionConstWith g c z δ k ∧
      (∀ y ∈ ball (z k) (2 * r₀) \ {z k},
        potentialFunWith g δ y = δ k * fundamentalConst n * ‖y - z k‖ ^ (2 - (n : ℝ)) + h y) ∧
      (∀ {r : ℝ}, 0 < r → r < 2 * r₀ → ∀ y ∈ sphere (z k) r,
        ⟪∇ (potentialFunWith g δ) y, r⁻¹ • (y - z k)⟫_ℝ =
          δ k * (2 - (n : ℝ)) * fundamentalConst n * r ^ (1 - (n : ℝ)) +
            ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ) := by
  let u := potentialFunWith g δ; let h := regularPart (g := g) (c := c) z δ k
  have hsub := ball_sdiff_singleton_subset_sdiff_range hr₀ hr₀_sub hr₀_disj k
  have hharm_diff : HarmonicOnNhd
      (fun y ↦ u y - δ k * fundamentalConst n * ‖y - z k‖ ^ (2 - (n : ℝ)))
      (ball (z k) (2 * r₀) \ {z k}) := fun y hy ↦ by
    have hu_y : HarmonicAt u y := by
      dsimp only [u]; rw [potentialFunWith_def]
      refine harmonicAt_finset_sum Finset.univ fun l _ ↦ ?_
      have hyl := hsub hy
      have h_eq : δ l • g l = fun x ↦ δ l * g l x := by ext x; simp [smul_eq_mul]
      exact h_eq ▸
        ((hg l).harmonicOnNhd y ⟨hyl.1, fun h0 ↦ hyl.2 ⟨l, h0.symm⟩⟩).const_smul (c := δ l)
    have hfund_y :
        HarmonicAt (fun x ↦ δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ))) y := by
      have h_eq : (δ k • fun x ↦ fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ))) =
          fun x ↦ δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)) := by
        ext x; simp [smul_eq_mul, mul_assoc]
      exact h_eq ▸ (harmonicAt_fundamental_sub hy.2).const_smul (c := δ k)
    exact hu_y.sub hfund_y
  have hh_harm : HarmonicOnNhd h (ball (z k) (2 * r₀)) :=
    harmonicOnNhd_of_tendsto_nhdsWithin hn (by positivity) hharm_diff
      (tendsto_potentialFunWith_sub hz hg k)
  have hu_eq : ∀ y ∈ ball (z k) (2 * r₀) \ {z k},
      u y = δ k * fundamentalConst n * ‖y - z k‖ ^ (2 - (n : ℝ)) + h y := fun y hy ↦ by
    dsimp only [h, regularPart]; rw [Function.update_of_ne hy.2]; ring
  refine ⟨hh_harm, Function.update_self _ _ _, hu_eq, fun {r} hr hr_lt y hy ↦ ?_⟩
  have hy_norm : ‖y - z k‖ = r := by rw [← dist_eq_norm, mem_sphere.mp hy]
  have hy_mem : y ∈ ball (z k) (2 * r₀) \ {z k} :=
    ⟨mem_ball.mpr (by rw [mem_sphere.mp hy]; exact hr_lt),
      fun h0 ↦ hr.ne' (by simpa [Set.mem_singleton_iff.mp h0] using (mem_sphere.mp hy).symm)⟩
  have hev : u =ᶠ[𝓝 y] fun x ↦ δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)) + h x :=
    eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hy_mem) hu_eq
  have h1 : HasFDerivAt (fun x ↦ ‖x - z k‖ ^ (2 - (n : ℝ)))
      (((2 - (n : ℝ)) * ‖y - z k‖ ^ (2 - (n : ℝ) - 2)) • innerSL ℝ (y - z k)) y := by
    simpa [Function.comp_def] using
      (TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - (n : ℝ)) (sub_ne_zero.mpr hy_mem.2)).comp y
        ((hasFDerivAt_id y).sub_const (z k))
  have hfs : HasFDerivAt (fun x ↦ δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      ((δ k * fundamentalConst n * (2 - (n : ℝ)) * ‖y - z k‖ ^ (-(n : ℝ))) •
        innerSL ℝ (y - z k)) y := by
    convert h1.const_mul (δ k * fundamentalConst n) using 1
    ext v; simp only [smul_apply, smul_eq_mul, show (2 : ℝ) - (n : ℝ) - 2 = -(n : ℝ) by ring]; ring
  have hfu := (hfs.add ((hh_harm y hy_mem.1).1.differentiableAt
    (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hev
  have hgrad : ∇ u y = (δ k * fundamentalConst n * (2 - (n : ℝ)) * ‖y - z k‖ ^ (-(n : ℝ))) •
      (y - z k) + ∇ h y := by
    rw [gradient, hfu.fderiv, map_add, map_smul, toDual_symm_innerSL]; rfl
  have hrpow : r ^ (-(n : ℝ)) * r⁻¹ * r ^ 2 = r ^ (1 - (n : ℝ)) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_two r, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; ring
  rw [hgrad, inner_add_left, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq, hy_norm,
    show δ k * fundamentalConst n * (2 - (n : ℝ)) * r ^ (-(n : ℝ)) * (r⁻¹ * r ^ 2) =
      δ k * (2 - (n : ℝ)) * fundamentalConst n * (r ^ (-(n : ℝ)) * r⁻¹ * r ^ 2) by ring, hrpow]

private lemma sphere_inner_unit_bound {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {r₀ r Mg : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀)
    (hMg : ∀ x ∈ closedBall c r₀, ‖∇ h x‖ ≤ Mg) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ sphere c r) : |⟪∇ h y, r⁻¹ • (y - c)⟫_ℝ| ≤ max Mg 0 := by
  have hunit : ‖r⁻¹ • (y - c)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm, mem_sphere.mp hy,
      inv_mul_cancel₀ hr.ne']
  have hcb : y ∈ closedBall c r₀ := mem_closedBall.mpr (by rw [mem_sphere.mp hy]; exact hrr₀)
  simpa [hunit] using (abs_real_inner_le_norm (∇ h y) (r⁻¹ • (y - c))).trans
    (mul_le_mul_of_nonneg_right ((hMg y hcb).trans (le_max_left Mg 0)) (norm_nonneg _))

private lemma tendsto_sphereFlux_of_tendsto (hn : 3 ≤ n) (hD : IsBoundedDomain D)
    (hz : IsValidPoleConfig D Γ z δ) {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ l : Fin m, IsRobinFunction D Γ (z l) (g l) (c l)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_sub : ∀ l : Fin m, closedBall (z l) (2 * r₀) ⊆ D)
    (hr₀_disj : Pairwise fun k l ↦
      Disjoint (closedBall (z k) (2 * r₀)) (closedBall (z l) (2 * r₀)))
    {k : Fin m} {w : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hw_cont : ContinuousOn w (ball (z k) (2 * r₀) \ {z k}))
    (hw_lim : Tendsto w (nhdsWithin (z k) {z k}ᶜ) (nhds β)) :
    Tendsto (fun r ↦ sphereFlux n (potentialFunWith g δ) w (z k) r)
      (nhdsWithin 0 (Ioi 0)) (nhds (-(δ k * β))) := by
  obtain ⟨hh_harm, -, -, hgrad_u⟩ := regularPart_spec hn hD hz hg hr₀ hr₀_sub hr₀_disj k
  let h := regularPart (g := g) (c := c) z δ k; let u := potentialFunWith g δ
  have hgrad_h_cont : ContinuousOn (∇ h) (closedBall (z k) r₀) := fun x hx ↦
    ((hh_harm x (closedBall_subset_ball (by linarith) hx)).1.gradient_right
      (m := 1) le_rfl).continuousAt.continuousWithinAt
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (z k) r₀).exists_bound_of_continuousOn hgrad_h_cont
  let Mg₀ := max Mg 0; let c_k := δ k * (2 - (n : ℝ)) * fundamentalConst n
  have hsub := ball_sdiff_singleton_subset_sdiff_range hr₀ hr₀_sub hr₀_disj k
  have hgu_cont := continuousOn_gradient_potentialFunWith hD δ hg
  rw [Metric.tendsto_nhds]; intro ε hε
  let C₁ := |c_k| * unitSphereArea n + 1; let C₂ := (|β| + 1) * Mg₀ * unitSphereArea n + 1
  have hC₁ : 0 < C₁ := by have := unitSphereArea_nonneg n; positivity
  have hC₂ : 0 < C₂ := by have := unitSphereArea_nonneg n; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (hw_lim (ball_mem_nhds β (lt_min (div_pos hε (by positivity) : 0 < ε / (2 * C₁)) one_pos)))
  let R := min r₀ (min δ₁ (min 1 (ε / (2 * C₂))))
  have hR_pos : 0 < R := lt_min hr₀ (lt_min hδ₁_pos (lt_min one_pos (by positivity)))
  filter_upwards [Ioo_mem_nhdsGT hR_pos] with r hr
  have hr_r₀ : r < r₀ := hr.2.trans_le (min_le_left _ _)
  have hr_δ₁ : r < δ₁ := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_1 : r < 1 :=
    hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_ε₂ : r < ε / (2 * C₂) :=
    hr.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hconst_int : ∫ _ in sphere (z k) r, (c_k * β) * r ^ (1 - (n : ℝ)) ∂μHE[n - 1] =
      -(δ k * β) := by
    rw [setIntegral_sphere_pow_const (by omega) (z k) hr.1,
      show c_k * β * unitSphereArea n =
        δ k * β * ((2 - (n : ℝ)) * fundamentalConst n * unitSphereArea n) by dsimp [c_k]; ring,
      two_sub_mul_fundamentalConst_mul_unitSphereArea hn]; ring
  have hsphere_sub : sphere (z k) r ⊆ ball (z k) (2 * r₀) \ {z k} := fun y hy ↦
    ⟨mem_ball.mpr (by rw [mem_sphere.mp hy]; linarith),
      fun h0 ↦ hr.1.ne' (by simpa [Set.mem_singleton_iff.mp h0] using (mem_sphere.mp hy).symm)⟩
  have hint_flux : IntegrableOn (fun y ↦ w y * ⟪∇ u y, r⁻¹ • (y - z k)⟫_ℝ)
      (sphere (z k) r) μHE[n - 1] :=
    integrableOn_sphere_of_continuousOn hr.1 ((hw_cont.mono hsphere_sub).mul
      ((hgu_cont.mono (hsphere_sub.trans hsub)).inner
        ((continuousOn_const (c := r⁻¹)).smul (continuousOn_id.sub continuousOn_const))))
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (c_k * β) * r ^ (1 - (n : ℝ)))
      (sphere (z k) r) μHE[n - 1] :=
    integrableOn_const (euclideanHausdorffMeasure_sphere_lt_top n (z k) hr.1).ne
  rw [Real.dist_eq, sphereFlux_def, ← hconst_int, ← integral_sub hint_flux hint_const]
  have hbd : ∀ y ∈ sphere (z k) r,
      ‖w y * ⟪∇ u y, r⁻¹ • (y - z k)⟫_ℝ - (c_k * β) * r ^ (1 - (n : ℝ))‖ ≤
        |c_k| * r ^ (1 - (n : ℝ)) * (ε / (2 * C₁)) + (|β| + 1) * Mg₀ := fun y hy ↦ by
    have hwy_dist := mem_ball.mp (hδ₁ ⟨mem_ball.mpr (by rw [mem_sphere.mp hy]; exact hr_δ₁),
      (hsphere_sub hy).2⟩)
    rw [Real.dist_eq] at hwy_dist
    have hwy_abs : |w y| ≤ |β| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (w y) β, lt_of_lt_of_le hwy_dist (min_le_right _ _)]
    rw [hgrad_u hr.1 (by linarith) y hy, mul_add, Real.norm_eq_abs,
      show w y * (c_k * r ^ (1 - (n : ℝ))) + w y * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ -
          (c_k * β) * r ^ (1 - (n : ℝ)) =
          c_k * r ^ (1 - (n : ℝ)) * (w y - β) + w y * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
      exact mul_le_mul_of_nonneg_left (lt_of_lt_of_le hwy_dist (min_le_left _ _)).le
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.1.le _))
    · rw [abs_mul]
      exact mul_le_mul hwy_abs (sphere_inner_unit_bound hr.1 hr_r₀.le hMg hy)
        (abs_nonneg _) (by positivity)
  have hint_le := norm_setIntegral_le_of_norm_le_const
    (euclideanHausdorffMeasure_sphere_lt_top n (z k) hr.1) hbd
  rw [Real.norm_eq_abs, sphere_hausdorff_real_eq (z k) hr.1] at hint_le
  have hpow_le : r ^ (n - 1) ≤ r := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_left hr.1.le (pow_le_one₀ hr.1.le hr_1.le)
  have ht1 : |c_k| * r ^ (1 - (n : ℝ)) * (ε / (2 * C₁)) * (unitSphereArea n * r ^ (n - 1)) <
      ε / 2 := by
    rw [show |c_k| * r ^ (1 - (n : ℝ)) * (ε / (2 * C₁)) * (unitSphereArea n * r ^ (n - 1)) =
        (|c_k| * unitSphereArea n) / C₁ * (ε / 2) * (r ^ (1 - (n : ℝ)) * r ^ (n - 1)) by
        simp only [div_eq_mul_inv]; ring_nf,
      rpow_one_sub_mul_pow (by omega) hr.1, mul_one]
    have hlt1 : (|c_k| * unitSphereArea n) / C₁ < 1 :=
      (div_lt_one hC₁).mpr (by dsimp [C₁]; linarith)
    nlinarith
  have ht2 : (|β| + 1) * Mg₀ * (unitSphereArea n * r ^ (n - 1)) < ε / 2 := by
    have h1 : (|β| + 1) * Mg₀ * unitSphereArea n < C₂ := by dsimp [C₂]; linarith
    have h2 : C₂ * r ^ (n - 1) ≤ C₂ * r := mul_le_mul_of_nonneg_left hpow_le hC₂.le
    have h3 : C₂ * r < ε / 2 :=
      (mul_lt_mul_of_pos_left hr_ε₂ hC₂).trans_eq (by field_simp [hC₂.ne'])
    nlinarith [pow_pos hr.1 (n - 1)]
  linarith

/-- **Lemma 2.1 (`potentialFunWith` form)**: for a multipole potential $u$,
$I(u, D_r) = \left(\sum_{k=1}^m \delta_k^2\right) \lambda_n r^{2 - n} + \sum_{k=1}^m \delta_k a_k
+ o(1)$ as $r \to 0^+$. -/
theorem tendsto_dirichletIntegral_potentialFunWith (hn : 3 ≤ n)
    {D Γ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    Tendsto (fun r ↦
        dirichletIntegral (potentialFunWith g δ) (puncturedDomain D z r) -
          ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) +
            ∑ k : Fin m, δ k * expansionConstWith g c z δ k))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let u := potentialFunWith g δ
  have hu_adm := isAdmissibleFunc_potentialFunWith hD hz hg
  obtain ⟨r₀, hr₀, hr₀_sub, hr₀_disj⟩ := exists_disjoint_closedBall_subset hD hz
  have hflux_dir : ∀ r ∈ Ioo (0 : ℝ) r₀,
      dirichletIntegral u (puncturedDomain D z r) = -∑ k : Fin m, sphereFlux n u u (z k) r :=
    fun r hr ↦ by
      obtain ⟨W, hW_val, hW_grad⟩ := hu_adm.exists_w1p_away hr.1
      have hgrad_ae : ∇ u =ᵐ[volume.restrict (puncturedDomain D z r)] TauCeti.W1p.gradient W := by
        rw [← restrict_closedPuncturedDomain_eq (by omega)]; exact hW_grad.symm
      have h_eq : ∫ x in puncturedDomain D z r, ‖∇ u x‖ ^ 2 =
          ∫ x in puncturedDomain D z r, ⟪∇ u x, TauCeti.W1p.gradient W x⟫_ℝ :=
        integral_congr_ae (hgrad_ae.mono fun _ hx ↦ by
          dsimp only; rw [← real_inner_self_eq_norm_sq, hx])
      rw [dirichletIntegral_def, h_eq]
      simp_rw [sphereFlux_def]
      exact setIntegral_inner_gradient_potentialFunWith_w1p (by omega) hD hz hg
        hu_adm.continuousOn hu_adm.eq_zero_on hr₀ hr₀_sub hr₀_disj hr.1 hr.2 W hW_val
  have hterm : ∀ k : Fin m, Tendsto (fun r ↦ -sphereFlux n u u (z k) r -
      ((δ k) ^ 2 * fundamentalConst n * r ^ (2 - (n : ℝ)) +
        δ k * expansionConstWith g c z δ k))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := fun k ↦ by
    obtain ⟨hh_harm, hh_self, hu_eq, hgrad_u⟩ :=
      regularPart_spec hn hD hz hg hr₀ hr₀_sub hr₀_disj k
    let h := regularPart (g := g) (c := c) z δ k
    have hh_cont : ContinuousOn h (ball (z k) (2 * r₀) \ {z k}) :=
      fun x hx ↦ (hh_harm x hx.1).1.continuousAt.continuousWithinAt
    have hh_lim : Tendsto h (nhdsWithin (z k) {z k}ᶜ)
        (nhds (expansionConstWith g c z δ k)) :=
      hh_self ▸ (hh_harm (z k) (mem_ball_self (by positivity))).1.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hflux_h : Tendsto (fun r ↦ -sphereFlux n u h (z k) r -
        δ k * expansionConstWith g c z δ k) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_sphereFlux_of_tendsto hn hD hz hg hr₀ hr₀_sub hr₀_disj
        hh_cont hh_lim).neg.sub_const (δ k * expansionConstWith g c z δ k)
    have hgrad_h_cont : ContinuousOn (∇ h) (closedBall (z k) r₀) := fun x hx ↦
      ((hh_harm x (closedBall_subset_ball (by linarith) hx)).1.gradient_right
        (m := 1) le_rfl).continuousAt.continuousWithinAt
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (z k) r₀).exists_bound_of_continuousOn hgrad_h_cont
    let C_err := |δ k * fundamentalConst n| * max Mg 0 * unitSphereArea n
    have hcross_lim : Tendsto (fun r ↦ -∫ y in sphere (z k) r,
        (δ k * fundamentalConst n * r ^ (2 - (n : ℝ))) * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ ∂μHE[n - 1])
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using
        ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul C_err)
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
      have hrpow_mul : r ^ (2 - (n : ℝ)) * r ^ (n - 1) = r := by
        rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub (by omega), Nat.cast_one,
          ← Real.rpow_add hr.1]; simp [show 2 - (n : ℝ) + ((n : ℝ) - 1) = 1 by ring]
      rw [norm_neg]
      have hbd : ∀ y ∈ sphere (z k) r,
          ‖(δ k * fundamentalConst n * r ^ (2 - (n : ℝ))) * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ‖ ≤
            |δ k * fundamentalConst n| * r ^ (2 - (n : ℝ)) * max Mg 0 := fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
        exact mul_le_mul_of_nonneg_left (sphere_inner_unit_bound hr.1 hr.2.le hMg hy)
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.1.le _))
      refine (norm_setIntegral_le_of_norm_le_const
        (euclideanHausdorffMeasure_sphere_lt_top n (z k) hr.1) hbd).trans_eq ?_
      rw [sphere_hausdorff_real_eq (z k) hr.1,
        show |δ k * fundamentalConst n| * r ^ (2 - (n : ℝ)) * max Mg 0 *
            (unitSphereArea n * r ^ (n - 1)) = C_err * (r ^ (2 - (n : ℝ)) * r ^ (n - 1)) by
          dsimp [C_err]; ring, hrpow_mul]
    have hsum_lim : Tendsto (fun r ↦ (-∫ y in sphere (z k) r,
          (δ k * fundamentalConst n * r ^ (2 - (n : ℝ))) *
            ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ ∂μHE[n - 1]) +
        (-sphereFlux n u h (z k) r - δ k * expansionConstWith g c z δ k))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [add_zero] using hcross_lim.add hflux_h
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    let A := δ k * fundamentalConst n * r ^ (2 - (n : ℝ))
    let B := δ k * (2 - (n : ℝ)) * fundamentalConst n * r ^ (1 - (n : ℝ))
    have hsphere_sub : sphere (z k) r ⊆ ball (z k) (2 * r₀) \ {z k} := fun y hy ↦
      ⟨mem_ball.mpr (by rw [mem_sphere.mp hy]; linarith [hr.2]),
        fun h0 ↦ hr.1.ne' (by simpa [Set.mem_singleton_iff.mp h0] using (mem_sphere.mp hy).symm)⟩
    have hdir_cont : ContinuousOn (fun y ↦ r⁻¹ • (y - z k)) (sphere (z k) r) :=
      (continuousOn_const (c := r⁻¹)).smul (continuousOn_id.sub continuousOn_const)
    have hc1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ A * B)
        (sphere (z k) r) μHE[n - 1] :=
      integrableOn_const (euclideanHausdorffMeasure_sphere_lt_top n (z k) hr.1).ne
    have hc2 : IntegrableOn (fun y ↦ A * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ)
        (sphere (z k) r) μHE[n - 1] := integrableOn_sphere_of_continuousOn hr.1
      ((continuousOn_const (c := A)).mul ((hgrad_h_cont.mono fun _ hy ↦
        mem_closedBall.mpr (by rw [mem_sphere.mp hy]; exact hr.2.le)).inner hdir_cont))
    have hc3 : IntegrableOn (fun y ↦ h y * ⟪∇ u y, r⁻¹ • (y - z k)⟫_ℝ)
        (sphere (z k) r) μHE[n - 1] := integrableOn_sphere_of_continuousOn hr.1
      ((hh_cont.mono hsphere_sub).mul (((continuousOn_gradient_potentialFunWith hD δ hg).mono
        (hsphere_sub.trans (ball_sdiff_singleton_subset_sdiff_range hr₀ hr₀_sub hr₀_disj k))).inner
        hdir_cont))
    have hc12 : IntegrableOn (fun y ↦ A * B + A * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ)
        (sphere (z k) r) μHE[n - 1] := by simpa only [Pi.add_def] using hc1.add hc2
    have heq_f : ∀ y ∈ sphere (z k) r, u y * ⟪∇ u y, r⁻¹ • (y - z k)⟫_ℝ =
        (A * B + A * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ) + h y * ⟪∇ u y, r⁻¹ • (y - z k)⟫_ℝ :=
      fun y hy ↦ by
        have hy_norm : ‖y - z k‖ = r := by rw [← dist_eq_norm, mem_sphere.mp hy]
        dsimp only [u]; rw [hu_eq y (hsphere_sub hy), hy_norm, add_mul,
          hgrad_u hr.1 (by linarith [hr.2]) y hy]; dsimp only [A, B]; ring
    have hconst_eval : ∫ _ in sphere (z k) r, A * B ∂μHE[n - 1] =
        -(δ k) ^ 2 * fundamentalConst n * r ^ (2 - (n : ℝ)) := by
      rw [show A * B = ((δ k) ^ 2 * fundamentalConst n * r ^ (2 - (n : ℝ)) *
            (2 - (n : ℝ)) * fundamentalConst n) * r ^ (1 - (n : ℝ)) by dsimp only [A, B]; ring,
        setIntegral_sphere_pow_const (by omega) (z k) hr.1,
        show (δ k) ^ 2 * fundamentalConst n * r ^ (2 - (n : ℝ)) * (2 - (n : ℝ)) *
            fundamentalConst n * unitSphereArea n = (δ k) ^ 2 * fundamentalConst n *
            r ^ (2 - (n : ℝ)) * ((2 - (n : ℝ)) * fundamentalConst n * unitSphereArea n) by ring,
        two_sub_mul_fundamentalConst_mul_unitSphereArea hn]; ring
    have hflux_eq : sphereFlux n u u (z k) r =
        -(δ k) ^ 2 * fundamentalConst n * r ^ (2 - (n : ℝ)) +
        (∫ y in sphere (z k) r, A * ⟪∇ h y, r⁻¹ • (y - z k)⟫_ℝ ∂μHE[n - 1]) +
        sphereFlux n u h (z k) r := by
      rw [sphereFlux_def, sphereFlux_def, setIntegral_congr_fun isClosed_sphere.measurableSet heq_f,
        integral_add hc12 hc3, integral_add hc1 hc2, hconst_eval]
    rw [hflux_eq]; ring
  have hsum_all : Tendsto (fun r ↦ ∑ k : Fin m, (-sphereFlux n u u (z k) r -
      ((δ k) ^ 2 * fundamentalConst n * r ^ (2 - (n : ℝ)) +
        δ k * expansionConstWith g c z δ k)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hterm k
  refine hsum_all.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  rw [hflux_dir r hr]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul]

/-- **Lemma 2.1**: asymptotic expansion of the punctured Dirichlet energy of `potentialFun`. -/
theorem tendsto_dirichletIntegral_potentialFun (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (potentialFun D Γ z δ) (puncturedDomain D z r) -
          ((∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)) +
            ∑ k : Fin m, δ k * expansionConst D Γ z δ k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp_eq : expansionConst D Γ z δ = expansionConstWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ :=
    funext fun _ ↦ expansionConst_eq_expansionConstWith
  rw [potentialFun_eq_potentialFunWith, hexp_eq]
  exact tendsto_dirichletIntegral_potentialFunWith hpair.dim_ge_three hpair.isBoundedDomain hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l))

/-- Limit formula for the unbundled reduced modulus `reducedModulusWith`. -/
theorem tendsto_dirichletIntegral_potentialFunWith_sub_eq_reducedModulusWith (hn : 3 ≤ n)
    {D Γ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k)) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (potentialFunWith g δ) (puncturedDomain D z r) -
          (∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (reducedModulusWith g c z δ)) := by
  have h := (tendsto_dirichletIntegral_potentialFunWith hn hD hz hg).add_const
    (reducedModulusWith g c z δ)
  simpa [reducedModulusWith_def] using h.congr (fun r ↦ by rw [reducedModulusWith_def]; ring)

/-- **Limit formula for the reduced modulus $M(D, \Gamma, Z, \Delta)$**:
$$M(D, \Gamma, Z, \Delta) = \lim_{r \to 0^+}
  \left(I(u, D_r) - \left(\sum_{k=1}^m \delta_k^2\right)\lambda_n r^{2-n}\right).$$ -/
theorem tendsto_dirichletIntegral_potentialFun_sub_eq_reducedModulus
    (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (potentialFun D Γ z δ) (puncturedDomain D z r) -
          (∑ k : Fin m, (δ k) ^ 2) * fundamentalConst n * r ^ (2 - (n : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (reducedModulus D Γ z δ)) := by
  rw [potentialFun_eq_potentialFunWith, reducedModulus_eq_reducedModulusWith]
  exact tendsto_dirichletIntegral_potentialFunWith_sub_eq_reducedModulusWith hpair.dim_ge_three
    hpair.isBoundedDomain hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l))

/-- **Weak Lemma 2.2 (`potentialFunWith` form)**: energy comparison for any $W^{1,2}(D_r)$ family
representing a boundary-vanishing continuous trace $v$ with pole expansions $b_k$, without
assuming almost-everywhere classical differentiability of $v$. -/
theorem tendsto_setIntegral_norm_w1pGradient_sub_potentialFunWith (hn : 3 ≤ n)
    {D Γ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsBoundedDomain D)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {b : Fin m → ℝ}
    (hv_cont : ContinuousOn v (closure D \ Set.range z)) (hv_dir : ∀ x ∈ Γ, v x = 0)
    (hv_exp : ∀ k : Fin m, Filter.Tendsto
      (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (b k)))
    (W : ∀ r : ℝ, TauCeti.W1p MeasureTheory.volume
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩ 2)
    (hW_val : ∀ r > 0, TauCeti.W1p.value (W r) =ᵐ[
      MeasureTheory.volume.restrict (closedPuncturedDomain D z r)] v) :
    Filter.Tendsto (fun r ↦
        (∫ x in puncturedDomain D z r,
          ‖TauCeti.W1p.gradient (W r) x - ∇ (potentialFunWith g δ) x‖ ^ 2) -
        ((∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x‖ ^ 2) -
          dirichletIntegral (potentialFunWith g δ) (puncturedDomain D z r) -
          2 * ∑ k : Fin m, δ k * (b k - expansionConstWith g c z δ k)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let u := potentialFunWith g δ; let w := v - u
  have hu_adm := isAdmissibleFunc_potentialFunWith hD hz hg
  have hw_cont : ContinuousOn w (closure D \ Set.range z) := hv_cont.sub hu_adm.continuousOn
  have hw_dir : ∀ x ∈ Γ, w x = 0 := fun x hx ↦ by
    simp only [w, u, Pi.sub_apply, hv_dir x hx, hu_adm.eq_zero_on x hx, sub_zero]
  have hw_lim : ∀ k : Fin m,
      Tendsto w (nhdsWithin (z k) {z k}ᶜ) (nhds (b k - expansionConstWith g c z δ k)) :=
    fun k ↦ ((hv_exp k).sub (tendsto_potentialFunWith_sub hz hg k)).congr fun x ↦ by
      simp only [w, Pi.sub_apply]; ring
  obtain ⟨r₀, hr₀, hr₀_sub, hr₀_disj⟩ := exists_disjoint_closedBall_subset hD hz
  have hflux_lim : ∀ k : Fin m, Tendsto
      (fun r ↦ sphereFlux n u w (z k) r + δ k * (b k - expansionConstWith g c z δ k))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := fun k ↦ by
    have hsub := ball_sdiff_singleton_subset_sdiff_range hr₀ hr₀_sub hr₀_disj k
    simpa using (tendsto_sphereFlux_of_tendsto hn hD hz hg hr₀ hr₀_sub hr₀_disj
      (hw_cont.mono fun _ hy ↦ ⟨subset_closure (hsub hy).1, (hsub hy).2⟩) (hw_lim k)).add_const
      (δ k * (b k - expansionConstWith g c z δ k))
  have hsum_lim : Tendsto (fun r ↦ 2 * ∑ k : Fin m,
      (sphereFlux n u w (z k) r + δ k * (b k - expansionConstWith g c z δ k)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun k _ ↦ hflux_lim k).const_mul 2
  refine hsum_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  obtain ⟨Wu, hWu_val, hWu_grad⟩ := hu_adm.exists_w1p_away hr.1
  let Wdiff := W r - Wu
  have hWdiff_val :
      TauCeti.W1p.value Wdiff =ᵐ[volume.restrict (closedPuncturedDomain D z r)] w := by
    have hval : TauCeti.W1p.value Wdiff = TauCeti.W1p.value (W r) - TauCeti.W1p.value Wu := by
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    filter_upwards [hval ▸ Lp.coeFn_sub (TauCeti.W1p.value (W r)) (TauCeti.W1p.value Wu),
      hW_val r hr.1, hWu_val] with x hx hxv hxu
    simp only [w, u, hx, Pi.sub_apply, hxv, hxu]
  have hWdiff_grad : TauCeti.W1p.gradient Wdiff =ᵐ[volume.restrict (puncturedDomain D z r)]
      fun x ↦ TauCeti.W1p.gradient (W r) x - ∇ u x := by
    rw [← restrict_closedPuncturedDomain_eq (by omega)]
    have hgrad : TauCeti.W1p.gradient Wdiff =
        TauCeti.W1p.gradient (W r) - TauCeti.W1p.gradient Wu := by
      rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    filter_upwards [hgrad ▸ Lp.coeFn_sub (TauCeti.W1p.gradient (W r)) (TauCeti.W1p.gradient Wu),
      hWu_grad] with x hx hxu
    rw [hx, Pi.sub_apply, hxu]
  have hInt_W : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient (W r) x‖ ^ 2)
      (puncturedDomain D z r) volume := by
    rw [IntegrableOn, ← restrict_closedPuncturedDomain_eq (by omega)]
    exact (Lp.memLp (TauCeti.W1p.gradient (W r))).norm.integrable_sq
  have hInt_u := hu_adm.integrableOn_norm_gradient_sq_puncturedDomain (by omega) hr.1
  have hInt_in : IntegrableOn (fun x ↦ ⟪∇ u x, TauCeti.W1p.gradient (W r) x - ∇ u x⟫_ℝ)
      (puncturedDomain D z r) volume := by
    have h0 := integrableOn_inner_gradient_potentialFunWith_w1p (by omega) hD hz hg hr.1 Wdiff
    rw [IntegrableOn, restrict_closedPuncturedDomain_eq (by omega)] at h0
    exact h0.congr (hWdiff_grad.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hInt_diff : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient (W r) x‖ ^ 2 - ‖∇ u x‖ ^ 2)
      (puncturedDomain D z r) volume := by simpa only [Pi.sub_def] using hInt_W.sub hInt_u
  have hI_split : ∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x - ∇ u x‖ ^ 2 =
      (∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x‖ ^ 2) -
        dirichletIntegral u (puncturedDomain D z r) -
        2 * ∫ x in puncturedDomain D z r, ⟪∇ u x, TauCeti.W1p.gradient (W r) x - ∇ u x⟫_ℝ := by
    simp_rw [fun x ↦ show ‖TauCeti.W1p.gradient (W r) x - ∇ u x‖ ^ 2 =
        (‖TauCeti.W1p.gradient (W r) x‖ ^ 2 - ‖∇ u x‖ ^ 2) -
          2 * ⟪∇ u x, TauCeti.W1p.gradient (W r) x - ∇ u x⟫_ℝ by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring]
    rw [integral_sub hInt_diff (hInt_in.const_mul 2), integral_sub hInt_W hInt_u,
      integral_const_mul, dirichletIntegral_def]
  have hI_flux : ∫ x in puncturedDomain D z r,
      ⟪∇ u x, TauCeti.W1p.gradient (W r) x - ∇ u x⟫_ℝ = -∑ k : Fin m, sphereFlux n u w (z k) r := by
    simp_rw [sphereFlux_def]
    exact (integral_congr_ae (hWdiff_grad.symm.mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx])).trans
      (setIntegral_inner_gradient_potentialFunWith_w1p (by omega) hD hz hg hw_cont hw_dir
        hr₀ hr₀_sub hr₀_disj hr.1 hr.2 Wdiff hWdiff_val)
  rw [hI_split, hI_flux]; simp only [Finset.sum_add_distrib]; ring

/-- **Weak Lemma 2.2 (`potentialFun` form)**: Sobolev energy comparison without assuming
almost-everywhere classical differentiability of $v$. -/
theorem tendsto_setIntegral_norm_w1pGradient_sub_potentialFun (hpair : IsWeakRobinPair D Γ)
    {z : Fin m → EuclideanSpace ℝ (Fin n)} {δ : Fin m → ℝ} (hz : IsValidPoleConfig D Γ z δ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {b : Fin m → ℝ}
    (hv_cont : ContinuousOn v (closure D \ Set.range z)) (hv_dir : ∀ x ∈ Γ, v x = 0)
    (hv_exp : ∀ k : Fin m, Filter.Tendsto
      (fun x ↦ v x - δ k * fundamentalConst n * ‖x - z k‖ ^ (2 - (n : ℝ)))
      (nhdsWithin (z k) {z k}ᶜ) (nhds (b k)))
    (W : ∀ r : ℝ, TauCeti.W1p MeasureTheory.volume
      ⟨closedPuncturedDomain D z r,
        isOpen_closedPuncturedDomain hpair.isBoundedDomain.isOpen z r⟩ 2)
    (hW_val : ∀ r > 0, TauCeti.W1p.value (W r) =ᵐ[
      MeasureTheory.volume.restrict (closedPuncturedDomain D z r)] v) :
    Filter.Tendsto (fun r ↦
        (∫ x in puncturedDomain D z r,
          ‖TauCeti.W1p.gradient (W r) x - ∇ (potentialFun D Γ z δ) x‖ ^ 2) -
        ((∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x‖ ^ 2) -
          dirichletIntegral (potentialFun D Γ z δ) (puncturedDomain D z r) -
          2 * ∑ k : Fin m, δ k * (b k - expansionConst D Γ z δ k)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp_eq : expansionConst D Γ z δ = expansionConstWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ :=
    funext fun _ ↦ expansionConst_eq_expansionConstWith
  rw [potentialFun_eq_potentialFunWith, hexp_eq]
  exact tendsto_setIntegral_norm_w1pGradient_sub_potentialFunWith hpair.dim_ge_three
    hpair.isBoundedDomain hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l))
    hv_cont hv_dir hv_exp W hW_val

/-- **Lemma 2.2 (`potentialFunWith` form)**: for an almost-everywhere differentiable admissible
function $v$,
$I(v - u, D_r) = I(v, D_r) - I(u, D_r) - 2 \sum_{k=1}^m \delta_k (b_k - a_k) + o(1)$. -/
theorem tendsto_dirichletIntegral_sub_potentialFunWith (hn : 3 ≤ n)
    (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsAdmissibleFunc D Γ z δ b v)
    (hv_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ v x) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (v - potentialFunWith g δ) (puncturedDomain D z r) -
          (dirichletIntegral v (puncturedDomain D z r) -
            dirichletIntegral (potentialFunWith g δ) (puncturedDomain D z r) -
            2 * ∑ k : Fin m, δ k * (b k - expansionConstWith g c z δ k)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  classical
  have hD := hv.isBoundedDomain
  let W : ∀ r : ℝ, TauCeti.W1p volume
      ⟨closedPuncturedDomain D z r, isOpen_closedPuncturedDomain hD.isOpen z r⟩ 2 :=
    fun r ↦ if hr : 0 < r then Classical.choose (hv.exists_w1p_away hr) else 0
  have hW_val : ∀ r > 0, TauCeti.W1p.value (W r) =ᵐ[volume.restrict (closedPuncturedDomain D z r)]
      v := fun r hr ↦ by
    simp only [W, hr, ↓reduceDIte]; exact (Classical.choose_spec (hv.exists_w1p_away hr)).1
  have hW_grad : ∀ r > 0, TauCeti.W1p.gradient (W r) =ᵐ[
      volume.restrict (closedPuncturedDomain D z r)] ∇ v := fun r hr ↦ by
    simp only [W, hr, ↓reduceDIte]; exact (Classical.choose_spec (hv.exists_w1p_away hr)).2
  have hu_diff := ae_differentiableAt_potentialFunWith hD hz hg
  refine (tendsto_setIntegral_norm_w1pGradient_sub_potentialFunWith hn hD hz hg
    hv.continuousOn hv.eq_zero_on hv.tendsto_sub W hW_val).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hsub : puncturedDomain D z r ⊆ D := fun _ hx ↦ (mem_puncturedDomain_iff.mp hx).1
  have hgrad_W : TauCeti.W1p.gradient (W r) =ᵐ[volume.restrict (puncturedDomain D z r)] ∇ v := by
    rw [← restrict_closedPuncturedDomain_eq (by omega)]; exact hW_grad r hr
  have hgrad_sub : ∇ (v - potentialFunWith g δ) =ᵐ[volume.restrict (puncturedDomain D z r)]
      fun x ↦ TauCeti.W1p.gradient (W r) x - ∇ (potentialFunWith g δ) x := by
    filter_upwards [hgrad_W, ae_restrict_of_ae_restrict_of_subset hsub hv_diff,
      ae_restrict_of_ae_restrict_of_subset hsub hu_diff] with x hxW hdv hdu
    rw [TauCeti.gradient_sub hdv hdu, hxW]
  have h1 : ∫ x in puncturedDomain D z r,
      ‖TauCeti.W1p.gradient (W r) x - ∇ (potentialFunWith g δ) x‖ ^ 2 =
      ∫ x in puncturedDomain D z r, ‖∇ (v - potentialFunWith g δ) x‖ ^ 2 :=
    integral_congr_ae (hgrad_sub.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have h2 : ∫ x in puncturedDomain D z r, ‖TauCeti.W1p.gradient (W r) x‖ ^ 2 =
      ∫ x in puncturedDomain D z r, ‖∇ v x‖ ^ 2 :=
    integral_congr_ae (hgrad_W.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [dirichletIntegral_def, dirichletIntegral_def, dirichletIntegral_def, h1, h2]

/-- **Lemma 2.2 (`potentialFun` form)**: energy comparison for an almost-everywhere differentiable
admissible function $v$. -/
theorem tendsto_dirichletIntegral_sub_potentialFun (hpair : IsWeakRobinPair D Γ)
    (hz : IsValidPoleConfig D Γ z δ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsAdmissibleFunc D Γ z δ b v)
    (hv_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict D, DifferentiableAt ℝ v x) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (v - potentialFun D Γ z δ) (puncturedDomain D z r) -
          (dirichletIntegral v (puncturedDomain D z r) -
            dirichletIntegral (potentialFun D Γ z δ) (puncturedDomain D z r) -
            2 * ∑ k : Fin m, δ k * (b k - expansionConst D Γ z δ k)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp_eq : expansionConst D Γ z δ = expansionConstWith (fun l ↦ robinFunction D Γ (z l))
      (fun l ↦ robinRegularConst D Γ (z l)) z δ :=
    funext fun _ ↦ expansionConst_eq_expansionConstWith
  rw [potentialFun_eq_potentialFunWith, hexp_eq]
  exact tendsto_dirichletIntegral_sub_potentialFunWith hpair.dim_ge_three hz
    (fun l ↦ robinFunction_self ▸ hpair.isRobinFunction_robinFunction (hz.mem l)) hv hv_diff

/-- **Lemma 2.2 (`IsLocallyLipOffFiniteAdmissible` + `potentialFunWith` form)**: no extra
differentiability hypothesis is required thanks to Rademacher's theorem. -/
theorem tendsto_dirichletIntegral_sub_potentialFunWith_of_locallyLip (hn : 3 ≤ n)
    (hz : IsValidPoleConfig D Γ z δ)
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → ℝ}
    (hg : ∀ k : Fin m, IsRobinFunction D Γ (z k) (g k) (c k))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsLocallyLipOffFiniteAdmissible D Γ z δ b v) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (v - potentialFunWith g δ) (puncturedDomain D z r) -
          (dirichletIntegral v (puncturedDomain D z r) -
            dirichletIntegral (potentialFunWith g δ) (puncturedDomain D z r) -
            2 * ∑ k : Fin m, δ k * (b k - expansionConstWith g c z δ k)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_dirichletIntegral_sub_potentialFunWith hn hz hg (hv.isAdmissibleFunc hn)
    hv.ae_differentiableAt

/-- **Lemma 2.2 (`IsLocallyLipOffFiniteAdmissible` + `potentialFun` form)**. -/
theorem tendsto_dirichletIntegral_sub_potentialFun_of_locallyLip (hpair : IsWeakRobinPair D Γ)
    (hz : IsValidPoleConfig D Γ z δ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsLocallyLipOffFiniteAdmissible D Γ z δ b v) :
    Filter.Tendsto (fun r ↦
        dirichletIntegral (v - potentialFun D Γ z δ) (puncturedDomain D z r) -
          (dirichletIntegral v (puncturedDomain D z r) -
            dirichletIntegral (potentialFun D Γ z δ) (puncturedDomain D z r) -
            2 * ∑ k : Fin m, δ k * (b k - expansionConst D Γ z δ k)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_dirichletIntegral_sub_potentialFun hpair hz (hv.isAdmissibleFunc hpair.dim_ge_three)
    hv.ae_differentiableAt

end EnergyAsymptotics

/-! ### 4. Monotone convergence of punctured Dirichlet integrals -/

section MonotoneConvergence

variable {n m : ℕ}

/-- Monotone convergence of punctured Dirichlet integrals: if $I(w, D_r)$ is finite for every
$r > 0$ and $I(w, D_r) \to L$ as $r \to 0^+$, then $\|\nabla w\|^2 \in L^1(D)$ and $I(w, D) = L$. -/
theorem integrableOn_dirichlet_of_tendsto_puncturedDomain
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : Fin m → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hint : ∀ r > 0, MeasureTheory.IntegrableOn (fun x ↦ ‖∇ w x‖ ^ 2)
      (puncturedDomain D z r) MeasureTheory.volume)
    (htend : Filter.Tendsto (fun r ↦ dirichletIntegral w (puncturedDomain D z r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    MeasureTheory.IntegrableOn (fun x ↦ ‖∇ w x‖ ^ 2) D MeasureTheory.volume ∧
      dirichletIntegral w D = L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun x : EuclideanSpace ℝ (Fin 0) ↦ ‖∇ w x‖ ^ 2) = 0 := by
      funext x; have hf0 : fderiv ℝ w x = 0 := by ext v; simp [Subsingleton.elim v 0]
      simp [gradient, hf0]
    have hL0 : L = 0 := tendsto_nhds_unique htend
      (tendsto_const_nhds.congr fun r ↦ by simp [dirichletIntegral_def, hzero])
    exact ⟨hzero ▸ integrableOn_zero, by simp [dirichletIntegral_def, hzero, hL0]⟩
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    let r_seq : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
    let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ puncturedDomain D z (r_seq j)
    have hr_pos : ∀ j : ℕ, 0 < r_seq j := fun j ↦ by dsimp [r_seq]; positivity
    have hr_tend : Tendsto r_seq atTop (nhdsWithin 0 (Ioi 0)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Filter.Eventually.of_forall hr_pos⟩
    have hS_mono : Monotone S := fun i j hij x hx ↦ by
      rw [mem_puncturedDomain_iff] at hx ⊢
      refine ⟨hx.1, fun k ↦ (inv_anti₀ (by positivity) (by gcongr)).trans (hx.2 k)⟩
    have hS_union : (⋃ j : ℕ, S j) = D \ Set.range z := by
      ext x; constructor
      · rintro ⟨_, ⟨j, rfl⟩, hx⟩; rw [mem_puncturedDomain_iff] at hx
        refine ⟨hx.1, ?_⟩; rintro ⟨k, rfl⟩
        have := hx.2 k; rw [dist_self] at this; linarith [hr_pos j]
      · rintro ⟨hxD, hxz⟩; rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact mem_iUnion.mpr ⟨0, mem_puncturedDomain_iff.mpr ⟨hxD, fun k ↦ k.elim0⟩⟩
        · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          let d := Finset.univ.inf' hne fun k ↦ dist x (z k)
          have hd : 0 < d := (Finset.lt_inf'_iff hne).mpr fun k _ ↦
            dist_pos.mpr fun h ↦ hxz ⟨k, h.symm⟩
          obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
          refine mem_iUnion.mpr ⟨j, mem_puncturedDomain_iff.mpr ⟨hxD, fun k ↦ ?_⟩⟩
          exact (by simpa [r_seq, one_div] using hj.le : r_seq j ≤ d).trans
            (Finset.inf'_le _ (Finset.mem_univ k))
    have hD_ae : D \ Set.range z =ᵐ[volume] D :=
      ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨⟨hxD, _⟩, hnx⟩ ↦ hnx hxD) measure_empty,
        measure_mono_null (fun x ⟨hxD, hnx⟩ ↦ not_not.mp fun hxz ↦ hnx ⟨hxD, hxz⟩)
          ((Set.finite_range z).measure_zero _)⟩
    have hL_lim := htend.comp hr_tend
    have hL_nonneg : 0 ≤ L := ge_of_tendsto hL_lim
      (Filter.Eventually.of_forall fun j ↦ dirichletIntegral_nonneg w (S j))
    have hI_mono : Monotone fun j ↦ dirichletIntegral w (S j) := fun _ _ hij ↦
      dirichletIntegral_mono_set (hS_mono hij) (hint _ (hr_pos _))
    have hI_le : ∀ j, dirichletIntegral w (S j) ≤ L := fun j ↦ hI_mono.ge_of_tendsto hL_lim j
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖∇ w x‖ ^ 2
    have hlhs_iSup : ∫⁻ x in D, ENNReal.ofReal (g x) ∂volume =
        ⨆ j : ℕ, ENNReal.ofReal (dirichletIntegral w (S j)) := by
      rw [(Measure.restrict_congr_set hD_ae).symm, ← hS_union,
        setLIntegral_iUnion_of_directed _ hS_mono.directed_le]
      refine iSup_congr fun j ↦ ?_; rw [dirichletIntegral_def]
      exact (ofReal_integral_eq_lintegral_ofReal (hint (r_seq j) (hr_pos j))
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have hiSup_le : ⨆ j : ℕ, ENNReal.ofReal (dirichletIntegral w (S j)) ≤ ENNReal.ofReal L :=
      iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (hI_le j)
    have hint_D : IntegrableOn g D volume := by
      refine ⟨((TauCeti.measurable_gradient w).norm.pow_const 2).aestronglyMeasurable, ?_⟩
      change ∫⁻ x in D, ‖g x‖ₑ ∂volume < ⊤
      rw [show (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) by
        funext x; rw [Real.eNorm_of_nonneg (sq_nonneg _)], hlhs_iSup]
      exact hiSup_le.trans_lt ENNReal.ofReal_lt_top
    have hdir_le : dirichletIntegral w D ≤ L := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_D (ae_of_all _ fun _ ↦ sq_nonneg _)
      rw [← dirichletIntegral_def, hlhs_iSup] at hof
      exact (ENNReal.ofReal_le_ofReal_iff hL_nonneg).mp (hof ▸ hiSup_le)
    have hle_dir : L ≤ dirichletIntegral w D := le_of_tendsto hL_lim
      (Filter.Eventually.of_forall fun _ ↦ dirichletIntegral_mono_set
        (fun _ hx ↦ (mem_puncturedDomain_iff.mp hx).1) hint_D)
    exact ⟨hint_D, le_antisymm hdir_le hle_dir⟩

end MonotoneConvergence

end Papers.arxiv_1511_01662

end
