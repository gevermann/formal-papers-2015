module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souad Benchaira, Djamel Meraghni,
   Abdelhakim Necir, "Tail product-limit process for truncated data with application to extreme
   value index estimation", arXiv:1507.01548, https://arxiv.org/abs/1507.01548. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_01548.BurrModel
public import Papers.arxiv_1507_01548.LimitingGaussian
public import Papers.arxiv_1507_01548.TailAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
import TauCeti.Probability.Independence.InfinitePi

/-!
# Refutation of Almost-Sure Space Representations in Theorems 1 and 2 (Part 2)

This module formalizes the refutation of the fixed-probability-space statements of Theorem 1 and
Theorem 2 (Part 2) in Benchaira, Meraghni, and Necir (`arXiv:1507.01548`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

In both theorems, the paper asserts that a single standard Wiener process $\mathbf{W}$ defined on
the original sample probability space $(\Omega, \mathcal{A}, \mathbf{P})$ carrying the i.i.d.
truncated observations $(X_i, Y_i)_{i \ge 1}$ satisfies an in-probability approximation for the
symmetric tail product-limit process $\mathbf{D}_n(x)$ or the truncated Hill estimator
$\widehat{\gamma}_1$. When $(\Omega, \mathcal{A}, \mathbf{P})$ is the canonical product space
supporting an i.i.d. Burr Type XII sample satisfying all standing assumptions, every statistic
built symmetrically from the first $n$ observations is invariant under permutations fixing
$\{j \ge n\}$, so any in-probability limit is exchangeable and hence $\mathbf{P}$-almost surely
constant by the Hewitt–Savage zero–one law. This contradicts the non-constancy of
`limitingGaussianProcess` and `limitingGaussianTarget`.

## Main declarations

- `Papers.arxiv_1507_01548.standingHypotheses_nonvacuous_sample`: non-vacuity of all standing
  distributional and sample-space assumptions on a canonical Burr Type XII i.i.d. product space.
- `Papers.arxiv_1507_01548.theorem1_disproof`: refutation of Theorem 2.1 on the canonical Burr
  i.i.d. sample space.
- `Papers.arxiv_1507_01548.theorem2_part2_disproof`: refutation of Theorem 3.1 (Part 2) on the
  canonical Burr i.i.d. sample space.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1507.01548`):
- Section 2 (Theorem 2.1): `theorem1_disproof`.
- Section 3 (Theorem 3.1, Part 2): `theorem2_part2_disproof`.
See `Papers/arxiv_1507_01548/README.md` (`## Formalization Notes` and `## Refuted Key Results`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_1507_01548

/-! ### 1. Finite-Prefix Permutation Invariance and Measurability -/

private lemma perm_lt_of_ge_eq {π : Equiv.Perm ℕ} {n : ℕ}
    (hπ : ∀ j, n ≤ j → π j = j) {i : ℕ} (hi : i < n) : π i < n := by
  by_contra hge
  have hge' : n ≤ π i := not_lt.mp hge
  have hfix : π (π i) = π i := hπ (π i) hge'
  have heq : π i = i := π.injective hfix
  omega

private lemma perm_symm_eq_of_ge_eq {π : Equiv.Perm ℕ} {n : ℕ}
    (hπ : ∀ j, n ≤ j → π j = j) (j : ℕ) (hj : n ≤ j) : π.symm j = j := by
  conv_lhs => rw [← hπ j hj]
  exact π.symm_apply_apply j

private def restrictPerm {π : Equiv.Perm ℕ} {n : ℕ} (hπ : ∀ j, n ≤ j → π j = j) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨π i.val, perm_lt_of_ge_eq hπ i.isLt⟩
  invFun i := ⟨π.symm i.val, perm_lt_of_ge_eq (perm_symm_eq_of_ge_eq hπ) i.isLt⟩
  left_inv i := Fin.ext (π.symm_apply_apply i.val)
  right_inv i := Fin.ext (π.apply_symm_apply i.val)

private lemma empiricalRiskSet_perm {Ω : Type*} {X Y : ℕ → Ω → ℝ} {π : Equiv.Perm ℕ} {n : ℕ}
    (hπ : ∀ j, n ≤ j → π j = j) {ω ω' : Ω}
    (hX : ∀ i < n, X i ω' = X (π i) ω) (hY : ∀ i < n, Y i ω' = Y (π i) ω) (z : ℝ) :
    empiricalRiskSet X Y n z ω' = empiricalRiskSet X Y n z ω := by
  rw [empiricalRiskSet_apply, empiricalRiskSet_apply]
  congr 1
  refine Finset.sum_equiv π ?_ ?_
  · intro i
    simp only [Finset.mem_range]
    refine ⟨perm_lt_of_ge_eq hπ, fun hpi ↦ ?_⟩
    simpa only [Equiv.symm_apply_apply] using
      perm_lt_of_ge_eq (perm_symm_eq_of_ge_eq hπ) hpi
  · intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hX i hin, hY i hin]

private lemma productLimitEst_perm {Ω : Type*} {X Y : ℕ → Ω → ℝ} {π : Equiv.Perm ℕ} {n : ℕ}
    (hπ : ∀ j, n ≤ j → π j = j) {ω ω' : Ω}
    (hX : ∀ i < n, X i ω' = X (π i) ω) (hY : ∀ i < n, Y i ω' = Y (π i) ω) (z : ℝ) :
    productLimitEst X Y n z ω' = productLimitEst X Y n z ω := by
  rw [productLimitEst_apply, productLimitEst_apply]
  simp_rw [Finset.prod_filter]
  refine Finset.prod_equiv π ?_ ?_
  · intro i
    simp only [Finset.mem_range]
    refine ⟨perm_lt_of_ge_eq hπ, fun hpi ↦ ?_⟩
    simpa only [Equiv.symm_apply_apply] using
      perm_lt_of_ge_eq (perm_symm_eq_of_ge_eq hπ) hpi
  · intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hX i hin, empiricalRiskSet_perm hπ hX hY (X (π i) ω)]

private lemma orderedSample_perm {Ω : Type*} {X : ℕ → Ω → ℝ} {π : Equiv.Perm ℕ} {n : ℕ}
    (hπ : ∀ j, n ≤ j → π j = j) {ω ω' : Ω}
    (hX : ∀ i < n, X i ω' = X (π i) ω) (j : Fin n) :
    orderedSample X n j ω' = orderedSample X n j ω := by
  rw [orderedSample_apply, orderedSample_apply]
  let σ : Equiv.Perm (Fin n) := restrictPerm hπ
  have htuple : (fun i : Fin n ↦ X i.val ω') = (fun i : Fin n ↦ X i.val ω) ∘ σ := by
    funext i
    exact hX i.val i.isLt
  rw [htuple, TauCeti.orderStatistic_comp_perm]

private lemma tailProductLimitProcess_perm {Ω : Type*} {X Y : ℕ → Ω → ℝ}
    {π : Equiv.Perm ℕ} {n k : ℕ} (hk : k < n) (hπ : ∀ j, n ≤ j → π j = j)
    {ω ω' : Ω} (hX : ∀ i < n, X i ω' = X (π i) ω) (hY : ∀ i < n, Y i ω' = Y (π i) ω)
    (γ₁ x : ℝ) :
    tailProductLimitProcess X Y n k hk γ₁ x ω' =
      tailProductLimitProcess X Y n k hk γ₁ x ω := by
  simp_rw [tailProductLimitProcess_apply, survivalFun_apply]
  rw [orderedSample_perm hπ hX ⟨n - 1 - k, by omega⟩,
    productLimitEst_perm hπ hX hY, productLimitEst_perm hπ hX hY]

private lemma truncatedHillEstimator_perm {Ω : Type*} {X Y : ℕ → Ω → ℝ}
    {π : Equiv.Perm ℕ} {n k : ℕ} (hk : k < n) (hπ : ∀ j, n ≤ j → π j = j)
    {ω ω' : Ω} (hX : ∀ i < n, X i ω' = X (π i) ω) (hY : ∀ i < n, Y i ω' = Y (π i) ω) :
    truncatedHillEstimator X Y n k hk ω' = truncatedHillEstimator X Y n k hk ω := by
  rw [truncatedHillEstimator_apply, truncatedHillEstimator_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orderedSample_perm hπ hX ⟨n - 1 - i.val, by omega⟩,
      productLimitEst_perm hπ hX hY, empiricalRiskSet_perm hπ hX hY]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orderedSample_perm hπ hX ⟨n - 1 - i.val, by omega⟩,
      orderedSample_perm hπ hX ⟨n - 1 - k, by omega⟩,
      productLimitEst_perm hπ hX hY, empiricalRiskSet_perm hπ hX hY]

private lemma measurable_empiricalRiskSet {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n : ℕ) {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable (fun ω ↦ empiricalRiskSet X Y n (Z ω) ω) := by
  have heq : (fun ω ↦ empiricalRiskSet X Y n (Z ω) ω) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if X i ω ≤ Z ω ∧ Z ω ≤ Y i ω then (1 : ℝ) else 0 := by
    ext ω; rw [empiricalRiskSet_apply]
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact Measurable.ite
    ((measurableSet_le (hX i) hZ).inter (measurableSet_le hZ (hY i)))
    measurable_const measurable_const

private lemma measurable_productLimitEst {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n : ℕ) {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable (fun ω ↦ productLimitEst X Y n (Z ω) ω) := by
  have heq : (fun ω ↦ productLimitEst X Y n (Z ω) ω) =
      fun ω ↦ ∏ i ∈ Finset.range n,
        if Z ω < X i ω then
          Real.exp (-((n : ℝ) * empiricalRiskSet X Y n (X i ω) ω)⁻¹)
        else 1 := by
    ext ω
    rw [productLimitEst_apply, Finset.prod_filter]
  rw [heq]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  exact Measurable.ite (measurableSet_lt hZ (hX i))
    (((measurable_const.mul (measurable_empiricalRiskSet hX hY n (hX i))).inv.neg).exp)
    measurable_const

private lemma measurable_orderedSample {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) (j : Fin n) :
    Measurable (orderedSample X n j) := by
  have heq : orderedSample X n j =
      fun ω ↦ TauCeti.orderStatistic j (fun i : Fin n ↦ X i.val ω) := by
    ext ω; rw [orderedSample_apply]
  rw [heq]
  exact (TauCeti.measurable_orderStatistic j).comp (Measurable.of_eval fun i ↦ hX i.val)

private lemma measurable_tailProductLimitProcess {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n k : ℕ) (hk : k < n) (γ₁ x : ℝ) :
    Measurable (tailProductLimitProcess X Y n k hk γ₁ x) := by
  have heq : tailProductLimitProcess X Y n k hk γ₁ x =
      fun ω ↦ Real.sqrt k *
        ((1 - productLimitEst X Y n
            (x * orderedSample X n ⟨n - 1 - k, by omega⟩ ω) ω) /
          (1 - productLimitEst X Y n
            (orderedSample X n ⟨n - 1 - k, by omega⟩ ω) ω) - x ^ (-γ₁⁻¹)) := by
    ext ω; rw [tailProductLimitProcess_apply, survivalFun_apply, survivalFun_apply]
  rw [heq]
  have hord := measurable_orderedSample hX n ⟨n - 1 - k, by omega⟩
  have hnum : Measurable (fun ω ↦
      1 - productLimitEst X Y n (x * orderedSample X n ⟨n - 1 - k, by omega⟩ ω) ω) :=
    measurable_const.sub (measurable_productLimitEst hX hY n (measurable_const.mul hord))
  have hden : Measurable (fun ω ↦
      1 - productLimitEst X Y n (orderedSample X n ⟨n - 1 - k, by omega⟩ ω) ω) :=
    measurable_const.sub (measurable_productLimitEst hX hY n hord)
  exact measurable_const.mul ((hnum.div hden).sub measurable_const)

private lemma measurable_truncatedHillEstimator {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (n k : ℕ) (hk : k < n) :
    Measurable (truncatedHillEstimator X Y n k hk) := by
  have heq : truncatedHillEstimator X Y n k hk =
      fun ω ↦ (∑ i : Fin k,
        productLimitEst X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
          empiricalRiskSet X Y n
            (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω)⁻¹ *
        ∑ i : Fin k,
          (productLimitEst X Y n
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
            empiricalRiskSet X Y n
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω) *
            Real.log
              (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω /
                orderedSample X n ⟨n - 1 - k, by omega⟩ ω) := by
    ext ω; rw [truncatedHillEstimator_apply]
  rw [heq]
  have hthresh := measurable_orderedSample hX n ⟨n - 1 - k, by omega⟩
  have hw : ∀ i : Fin k, Measurable (fun ω ↦
      productLimitEst X Y n (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω /
        empiricalRiskSet X Y n
          (orderedSample X n ⟨n - 1 - i.val, by omega⟩ ω) ω) := fun i ↦ by
    have htop := measurable_orderedSample hX n ⟨n - 1 - i.val, by omega⟩
    exact (measurable_productLimitEst hX hY n htop).div
      (measurable_empiricalRiskSet hX hY n htop)
  refine (Finset.measurable_sum _ fun i _ ↦ hw i).inv.mul
    (Finset.measurable_sum _ fun i _ ↦ ?_)
  have htop := measurable_orderedSample hX n ⟨n - 1 - i.val, by omega⟩
  exact (hw i).mul (Real.measurable_log.comp (htop.div hthresh))

/-! ### 2. Hewitt–Savage Constancy Lemma on Product Path Space -/

private lemma ae_const_of_tendstoInMeasure_permInvariant
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : ℕ → (ℕ → α) → ℝ} {g : (ℕ → α) → ℝ}
    (hf_meas : ∀ n, Measurable (f n))
    (hf_perm : ∀ (n : ℕ) (π : Equiv.Perm ℕ), (∀ j, n ≤ j → π j = j) →
      ∀ ω, f n (TauCeti.Probability.permReindex π ω) = f n ω)
    (hconv : TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ ν) f atTop g) :
    ∃ c : ℝ, g =ᵐ[Measure.infinitePi fun _ : ℕ ↦ ν] fun _ ↦ c := by
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ ν
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hconv.exists_seq_tendsto_ae
  have hg_aemeas : AEMeasurable g P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m ↦ (hf_meas (φ m)).aemeasurable) hφ_ae
  let gAtan : ℕ → (ℕ → α) → ℝ := fun m ω ↦ Real.arctan (f (φ m) ω)
  have hgAtan_meas : ∀ m, Measurable (gAtan m) := fun m ↦
    Real.continuous_arctan.measurable.comp (hf_meas (φ m))
  have hgAtan_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ gAtan m ω) atTop (𝓝 (Real.arctan (g ω))) :=
    hφ_ae.mono fun _ hω ↦ Real.continuous_arctan.continuousAt.tendsto.comp hω
  let s : ℝ → Set (ℕ → α) := fun c ↦
    {ω | ∀ k : ℕ, ∃ M : ℕ, ∀ m, M ≤ m → gAtan m ω ≤ c + ((k : ℝ) + 1)⁻¹}
  have hs_meas : ∀ c : ℝ, MeasurableSet (s c) := fun c ↦ by
    have hset : s c =
        ⋂ k : ℕ, ⋃ M : ℕ, ⋂ (m : ℕ) (_ : M ≤ m), {ω | gAtan m ω ≤ c + ((k : ℝ) + 1)⁻¹} := by
      ext ω; simp [s]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (hgAtan_meas m) measurable_const
  have hs_inv : ∀ (c : ℝ) (π : Equiv.Perm ℕ), (MulAction.fixedBy ℕ π)ᶜ.Finite →
      TauCeti.Probability.permReindex (α := α) π ⁻¹' s c = s c := by
    intro c π hπ
    obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy hπ
    have hgAtan_eq : ∀ m ≥ N, ∀ ω,
        gAtan m (TauCeti.Probability.permReindex π ω) = gAtan m ω := by
      intro m hm ω
      have hφm : N ≤ φ m := hm.trans (hφ_mono.id_le m)
      have hfix : ∀ j, φ m ≤ j → π j = j := fun j hj ↦ hN j (hφm.trans hj)
      dsimp only [gAtan]
      rw [hf_perm (φ m) π hfix ω]
    ext ω
    simp only [Set.mem_preimage, s, Set.mem_ofPred_eq]
    constructor
    · intro h k
      obtain ⟨M, hM⟩ := h k
      refine ⟨max M N, fun m hm ↦ ?_⟩
      rw [← hgAtan_eq m (le_trans (le_max_right M N) hm) ω]
      exact hM m (le_trans (le_max_left M N) hm)
    · intro h k
      obtain ⟨M, hM⟩ := h k
      refine ⟨max M N, fun m hm ↦ ?_⟩
      rw [hgAtan_eq m (le_trans (le_max_right M N) hm) ω]
      exact hM m (le_trans (le_max_left M N) hm)
  have hs_zo : ∀ c : ℝ, P (s c) = 0 ∨ P (s c) = 1 := fun c ↦ by
    have hms := TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex
      (hs_meas c) (hs_inv c)
    exact TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi ⟨ν, inferInstance⟩ hms
  have harctan_zo : ∀ c : ℝ,
      P {ω | Real.arctan (g ω) ≤ c} = 0 ∨ P {ω | Real.arctan (g ω) ≤ c} = 1 := fun c ↦ by
    have hae : ∀ᵐ ω ∂P, (ω ∈ {ω | Real.arctan (g ω) ≤ c}) ↔ (ω ∈ s c) := by
      filter_upwards [hgAtan_ae] with ω hω
      simp only [Set.mem_ofPred_eq, s]
      constructor
      · intro hle k
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        have hlt : Real.arctan (g ω) < c + ((k : ℝ) + 1)⁻¹ := by linarith
        obtain ⟨M, hM⟩ := eventually_atTop.mp (hω.eventually (Iio_mem_nhds hlt))
        exact ⟨M, fun m hm ↦ (hM m hm).le⟩
      · intro h
        have hk_le : ∀ k : ℕ, Real.arctan (g ω) ≤ c + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
          obtain ⟨M, hM⟩ := h k
          exact le_of_tendsto hω (eventually_atTop.mpr ⟨M, hM⟩)
        have hinv0 : Tendsto (fun k : ℕ ↦ c + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (c + 0)) := by
          simp_rw [← one_div]
          exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hinv0
        exact ge_of_tendsto hinv0 (Eventually.of_forall hk_le)
    rw [measure_congr (eventuallyEqSet_iff.mpr hae)]
    exact hs_zo c
  let S : Set ℝ := {c : ℝ | P {ω | Real.arctan (g ω) ≤ c} = 1}
  have harctan_bd : ∀ ω, -2 < Real.arctan (g ω) ∧ Real.arctan (g ω) < 2 := fun ω ↦ by
    have hpi : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (g ω)],
      (Real.arctan_lt_pi_div_two (g ω)).trans hpi⟩
  have hS_ne : S.Nonempty := by
    refine ⟨2, ?_⟩
    have huniv : {ω : ℕ → α | Real.arctan (g ω) ≤ 2} = Set.univ := by
      ext ω; simp [(harctan_bd ω).2.le]
    change P {ω : ℕ → α | Real.arctan (g ω) ≤ 2} = 1
    rw [huniv, measure_univ]
  have hS_bdd : BddBelow S := by
    refine ⟨-2, fun c hc ↦ ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hemp : {ω : ℕ → α | Real.arctan (g ω) ≤ c} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hlt.trans (harctan_bd ω).1
    change P {ω : ℕ → α | Real.arctan (g ω) ≤ c} = 1 at hc
    rw [hemp, measure_empty] at hc
    exact zero_ne_one hc
  let c₀ : ℝ := sInf S
  have h_upper : ∀ k : ℕ, ∀ᵐ ω ∂P, Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨c, hcS, hclt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right c₀ hpos)
    have hsub : {ω | Real.arctan (g ω) ≤ c} ⊆ {ω | Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹} :=
      fun _ h ↦ h.trans hclt.le
    have h1 : (1 : ℝ≥0∞) ≤ P {ω | Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹} :=
      hcS ▸ measure_mono hsub
    have hP1 : P {ω | Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹} = 1 :=
      le_antisymm prob_le_one h1
    have hnull : NullMeasurableSet {ω | Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹} P :=
      (Real.continuous_arctan.measurable.comp_aemeasurable
        hg_aemeas).nullMeasurableSet_preimage measurableSet_Iic
    rw [ae_iff]
    have hcompl : {ω | ¬ Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹} =
        ({ω | Real.arctan (g ω) ≤ c₀ + ((k : ℝ) + 1)⁻¹})ᶜ := rfl
    rw [hcompl, measure_compl₀ hnull (measure_ne_top P _), measure_univ, hP1, tsub_self]
  have h_lower : ∀ k : ℕ, ∀ᵐ ω ∂P, c₀ - ((k : ℝ) + 1)⁻¹ < Real.arctan (g ω) := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hnot : c₀ - ((k : ℝ) + 1)⁻¹ ∉ S := fun hcS ↦ by
      have hle := csInf_le hS_bdd hcS
      linarith
    have h0 : P {ω | Real.arctan (g ω) ≤ c₀ - ((k : ℝ) + 1)⁻¹} = 0 := by
      rcases harctan_zo (c₀ - ((k : ℝ) + 1)⁻¹) with h | h
      · exact h
      · exact absurd h hnot
    rw [ae_iff]
    simpa only [not_lt] using h0
  have hae_eq : ∀ᵐ ω ∂P, Real.arctan (g ω) = c₀ := by
    filter_upwards [ae_all_iff.mpr h_upper, ae_all_iff.mpr h_lower] with ω hup hlo
    have hle : Real.arctan (g ω) ≤ c₀ := by
      have hinv0 : Tendsto (fun k : ℕ ↦ c₀ + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (c₀ + 0)) := by
        simp_rw [← one_div]
        exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hinv0
      exact ge_of_tendsto hinv0 (Eventually.of_forall hup)
    have hge : c₀ ≤ Real.arctan (g ω) := by
      have hinv0 : Tendsto (fun k : ℕ ↦ c₀ - ((k : ℝ) + 1)⁻¹) atTop (𝓝 (c₀ - 0)) := by
        simp_rw [← one_div]
        exact tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hinv0
      exact le_of_tendsto hinv0 (Eventually.of_forall fun k ↦ (hlo k).le)
    exact le_antisymm hle hge
  refine ⟨Real.tan c₀, hae_eq.mono fun ω hω ↦ ?_⟩
  rw [← hω, Real.tan_arctan]

/-! ### 3. Canonical Burr i.i.d. Product Space -/

private abbrev TruncatedSupport : Type := {q : ℝ × ℝ // 0 < q.1 ∧ q.1 ≤ q.2}

private noncomputable def truncatedSupportMeasure (μX μY : Measure ℝ) :
    Measure TruncatedSupport :=
  (truncatedLaw μX μY).comap Subtype.val

private lemma measurableSet_truncatedSupport :
    MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)

private lemma truncatedLaw_compl_truncatedSupport_eq_zero {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] (hX0 : μX (Iic 0) = 0) :
    truncatedLaw μX μY {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2}ᶜ = 0 := by
  have hsub : {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2}ᶜ ⊆
      {q : ℝ × ℝ | q.1 ≤ 0} ∪ {q : ℝ × ℝ | ¬ q.1 ≤ q.2} := by
    intro q hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union] at hq ⊢
    by_contra hnot
    push Not at hnot
    exact hq ⟨hnot.1, hnot.2⟩
  have h1 : truncatedLaw μX μY {q : ℝ × ℝ | q.1 ≤ 0} = 0 := by
    rw [truncatedLaw_def]
    refine cond_absolutelyContinuous ?_
    have hpre : {q : ℝ × ℝ | q.1 ≤ 0} = (Iic (0 : ℝ)) ×ˢ univ := by ext q; simp
    rw [hpre, Measure.prod_prod, hX0, zero_mul]
  have h2 : truncatedLaw μX μY {q : ℝ × ℝ | ¬ q.1 ≤ q.2} = 0 := by
    rw [truncatedLaw_def, cond_apply (measurableSet_le measurable_fst measurable_snd)]
    have hinter : {q : ℝ × ℝ | q.1 ≤ q.2} ∩ {q : ℝ × ℝ | ¬ q.1 ≤ q.2} = ∅ := by
      ext q; simp
    rw [hinter, measure_empty, mul_zero]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma isProbabilityMeasure_truncatedSupportMeasure {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX0 : μX (Iic 0) = 0) (hp : 0 < truncationProb μX μY) :
    IsProbabilityMeasure (truncatedSupportMeasure μX μY) := by
  have hprob := isProbabilityMeasure_truncatedLaw hp
  have hemb : MeasurableEmbedding (Subtype.val : TruncatedSupport → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_truncatedSupport
  refine ⟨?_⟩
  rw [truncatedSupportMeasure, hemb.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
  have hae : ∀ᵐ q ∂truncatedLaw μX μY, q ∈ {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2} := by
    rw [ae_iff]
    exact truncatedLaw_compl_truncatedSupport_eq_zero hX0
  have hres := Measure.restrict_eq_self_of_ae_mem hae
  calc truncatedLaw μX μY {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2}
      = (truncatedLaw μX μY).restrict {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2} univ := by
          rw [Measure.restrict_apply_univ]
    _ = truncatedLaw μX μY univ := by rw [hres]
    _ = 1 := measure_univ

private lemma map_val_truncatedSupportMeasure {μX μY : Measure ℝ}
    [IsProbabilityMeasure μY] (hX0 : μX (Iic 0) = 0) :
    (truncatedSupportMeasure μX μY).map Subtype.val = truncatedLaw μX μY := by
  have hemb : MeasurableEmbedding (Subtype.val : TruncatedSupport → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_truncatedSupport
  rw [truncatedSupportMeasure, hemb.map_comap, Subtype.range_coe_subtype]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (truncatedLaw_compl_truncatedSupport_eq_zero hX0))

private lemma hasLaw_infinitePi_truncatedSupport {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX0 : μX (Iic 0) = 0) (hp : 0 < truncationProb μX μY) (i : ℕ) :
    ProbabilityTheory.HasLaw
      (fun ω : ℕ → TruncatedSupport ↦ ((ω i).1.1, (ω i).1.2))
      (truncatedLaw μX μY)
      (Measure.infinitePi fun _ : ℕ ↦ truncatedSupportMeasure μX μY) := by
  have := isProbabilityMeasure_truncatedSupportMeasure hX0 hp
  have hfun : (fun ω : ℕ → TruncatedSupport ↦ ((ω i).1.1, (ω i).1.2)) =
      Subtype.val ∘ (fun ω : ℕ → TruncatedSupport ↦ ω i) := by
    ext ω <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (measurable_subtype_coe.comp (measurable_pi_apply i)).aemeasurable
  · rw [hfun, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply i),
      Measure.infinitePi_map_eval, map_val_truncatedSupportMeasure hX0]

private lemma iIndepFun_infinitePi_truncatedSupport {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX0 : μX (Iic 0) = 0) (hp : 0 < truncationProb μX μY) :
    ProbabilityTheory.iIndepFun
      (fun (i : ℕ) (ω : ℕ → TruncatedSupport) ↦ ((ω i).1.1, (ω i).1.2))
      (Measure.infinitePi fun _ : ℕ ↦ truncatedSupportMeasure μX μY) := by
  have := isProbabilityMeasure_truncatedSupportMeasure hX0 hp
  have hcoord := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ truncatedSupportMeasure μX μY)
  have hcomp := hcoord.comp (fun _ : ℕ ↦ (Subtype.val : TruncatedSupport → ℝ × ℝ))
    (fun _ ↦ measurable_subtype_coe)
  simpa only [Function.comp_def, Prod.mk.eta] using hcomp

private lemma measurable_infinitePi_truncatedSupport (i : ℕ) :
    Measurable (fun ω : ℕ → TruncatedSupport ↦ (ω i).1.1) ∧
      Measurable (fun ω : ℕ → TruncatedSupport ↦ (ω i).1.2) :=
  ⟨measurable_fst.comp (measurable_subtype_coe.comp (measurable_pi_apply i)),
   measurable_snd.comp (measurable_subtype_coe.comp (measurable_pi_apply i))⟩

private lemma exists_burrProduct_disproof
    (Q : (μX μY : Measure ℝ) → (γ₁ γ₂ τ₁ : ℝ) → (A_F : ℝ → ℝ) → (k : ℕ → ℕ) →
      (Ω : Type) → [MeasurableSpace Ω] → Measure Ω → (ℕ → Ω → ℝ) → (ℕ → Ω → ℝ) → Prop)
    (hQ : ∀ (μX μY : Measure ℝ) (γ₁ γ₂ τ₁ : ℝ) (A_F : ℝ → ℝ) (k : ℕ → ℕ)
      [IsProbabilityMeasure μX] [IsProbabilityMeasure μY],
      μX (Iic 0) = 0 → 0 < γ₁ → γ₁ < γ₂ → τ₁ < 0 → 0 < truncationProb μX μY →
      (∀ᶠ n in atTop, 1 < k n ∧ k n < n) →
      (∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 0)) →
      Q μX μY γ₁ γ₂ τ₁ A_F k (ℕ → TruncatedSupport)
        (Measure.infinitePi fun _ : ℕ ↦ truncatedSupportMeasure μX μY)
        (fun i ω ↦ (ω i).1.1) (fun i ω ↦ (ω i).1.2)) :
    ∃ (μX μY : Measure ℝ) (γ₁ γ₂ τ₁ τ₂ : ℝ) (A_F A_G : ℝ → ℝ) (k : ℕ → ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℕ → Ω → ℝ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      NullSingletonClass μX ∧ NullSingletonClass μY ∧
      μX (Iic 0) = 0 ∧ μY (Iic 0) = 0 ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ < γ₂ ∧ τ₁ < 0 ∧ τ₂ < 0 ∧
      Measurable A_F ∧ Measurable A_G ∧
      Tendsto A_F atTop (𝓝 0) ∧ Tendsto A_G atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A_F t) ∨ (∀ᶠ t in atTop, A_F t < 0)) ∧
      ((∀ᶠ t in atTop, 0 < A_G t) ∨ (∀ᶠ t in atTop, A_G t < 0)) ∧
      IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁) ∧
      IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂) ∧
      HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F ∧
      HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G ∧
      0 < truncationProb μX μY ∧
      (∀ᶠ n in atTop, 1 < k n ∧ k n < n) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      (∀ i ω, 0 < X i ω ∧ X i ω ≤ Y i ω) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ProbabilityTheory.HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) ∧
      Q μX μY γ₁ γ₂ τ₁ A_F k Ω P X Y := by
  obtain ⟨μX, μY, γ₁, γ₂, τ₁, τ₂, A_F, A_G, k,
    hμX, hμY, hNX, hNY, hX0, hY0, hγ₁, hγ₂, hγlt, hτ₁, hτ₂, hAFm, hAGm,
    hRV2X, hRV2Y, hp, hk_ev, hk_top, hk_div, hA₀_lim⟩ := standingHypotheses_nonvacuous
  let ν : Measure TruncatedSupport := truncatedSupportMeasure μX μY
  have : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedSupportMeasure hX0 hp
  refine ⟨μX, μY, γ₁, γ₂, τ₁, τ₂, A_F, A_G, k, ℕ → TruncatedSupport, inferInstance,
    Measure.infinitePi fun _ : ℕ ↦ ν, fun i ω ↦ (ω i).1.1, fun i ω ↦ (ω i).1.2,
    hμX, hμY, hNX, hNY, hX0, hY0, hγ₁, hγ₂, hγlt, hτ₁, hτ₂, hAFm, hAGm,
    hRV2X.tendsto_aux_nhds_zero hτ₁ hAFm, hRV2Y.tendsto_aux_nhds_zero hτ₂ hAGm,
    hRV2X.eventually_const_sign_aux hτ₁ hAFm, hRV2Y.eventually_const_sign_aux hτ₂ hAGm,
    isRegularlyVarying_survivalFun_of_tailQuantile hγ₁ hτ₁ hAFm hRV2X,
    isRegularlyVarying_survivalFun_of_tailQuantile hγ₂ hτ₂ hAGm hRV2Y,
    hRV2X, hRV2Y, hp, hk_ev, hk_top, hk_div, inferInstance,
    measurable_infinitePi_truncatedSupport,
    fun i ω ↦ (ω i).2,
    iIndepFun_infinitePi_truncatedSupport hX0 hp,
    hasLaw_infinitePi_truncatedSupport hX0 hp, ?_⟩
  refine hQ μX μY γ₁ γ₂ τ₁ A_F k hX0 hγ₁ hγlt hτ₁ hp hk_ev fun A₀ hA₀ ↦ ?_
  rw [observedXLaw_def, truncatedLaw_def] at hA₀
  exact hA₀_lim A₀ hA₀

/-- Non-vacuity of all standing distributional, asymptotic, and i.i.d. sample-space hypotheses of
`arXiv:1507.01548`, realized on the canonical infinite-product space of the Burr Type XII
right-truncation model (`δ = 1`, `γ₁ = 1`, `γ₂ = 4`, `k(n) = ⌊n^(1/3)⌋`). -/
theorem standingHypotheses_nonvacuous_sample :
    ∃ (μX μY : Measure ℝ) (γ₁ γ₂ τ₁ τ₂ : ℝ) (A_F A_G : ℝ → ℝ) (k : ℕ → ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℕ → Ω → ℝ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      NullSingletonClass μX ∧ NullSingletonClass μY ∧
      μX (Iic 0) = 0 ∧ μY (Iic 0) = 0 ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ < γ₂ ∧ τ₁ < 0 ∧ τ₂ < 0 ∧
      Measurable A_F ∧ Measurable A_G ∧
      Tendsto A_F atTop (𝓝 0) ∧ Tendsto A_G atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A_F t) ∨ (∀ᶠ t in atTop, A_F t < 0)) ∧
      ((∀ᶠ t in atTop, 0 < A_G t) ∨ (∀ᶠ t in atTop, A_G t < 0)) ∧
      IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁) ∧
      IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂) ∧
      HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F ∧
      HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G ∧
      0 < truncationProb μX μY ∧
      (∀ᶠ n in atTop, 1 < k n ∧ k n < n) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      (∀ i ω, 0 < X i ω ∧ X i ω ≤ Y i ω) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ProbabilityTheory.HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) ∧
      (∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 0) ∧
          IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|)) := by
  refine exists_burrProduct_disproof
    (fun μX μY _ _ _ A_F k _ _ _ _ _ ↦
      ∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 0) ∧
          IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA₀_lim A₀ hA₀ ↦ ?_
  have hlim := hA₀_lim A₀ hA₀
  exact ⟨hlim, hlim.abs.isBoundedUnder_le⟩

/-! ### 4. Disproofs of Theorem 1 and Theorem 2 (Part 2) -/

/-- Refutation of Theorem 1 of `arXiv:1507.01548`: there exist distributions, intermediate order
sequence, and an i.i.d. truncated sample on a probability space `(Ω, P)` satisfying all standing
and local hypotheses of Theorem 1 for which no auxiliary function `A₀` and standard Brownian
motion `W` on `(Ω, P)` satisfy the weighted in-probability approximation of the tail product-limit
process `tailProductLimitProcess`. -/
theorem theorem1_disproof :
    ∃ (μX μY : Measure ℝ) (γ₁ γ₂ τ₁ τ₂ : ℝ) (A_F A_G : ℝ → ℝ) (k : ℕ → ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℕ → Ω → ℝ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      NullSingletonClass μX ∧ NullSingletonClass μY ∧
      μX (Iic 0) = 0 ∧ μY (Iic 0) = 0 ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ < γ₂ ∧ τ₁ < 0 ∧ τ₂ < 0 ∧
      Measurable A_F ∧ Measurable A_G ∧
      Tendsto A_F atTop (𝓝 0) ∧ Tendsto A_G atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A_F t) ∨ (∀ᶠ t in atTop, A_F t < 0)) ∧
      ((∀ᶠ t in atTop, 0 < A_G t) ∨ (∀ᶠ t in atTop, A_G t < 0)) ∧
      IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁) ∧
      IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂) ∧
      HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F ∧
      HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G ∧
      0 < truncationProb μX μY ∧
      (∀ᶠ n in atTop, 1 < k n ∧ k n < n) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      (∀ i ω, 0 < X i ω ∧ X i ω ≤ Y i ω) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ProbabilityTheory.HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) ∧
      (∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|)) ∧
      ¬ ∃ (A₀ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ),
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|) ∧
        IsBrownianReal W P ∧
        ∀ x₀ > (0 : ℝ), ∀ ξ ∈ Ioo (0 : ℝ) (1 / 2 - harmonicTailIndex γ₁ γ₂ / γ₂),
          ∀ ε > (0 : ℝ),
            Tendsto (fun n : ℕ ↦
              if hkn : k n < n then
                P {ω | ∃ x ∈ Ici x₀,
                  ε ≤ x ^ ((1 / 2 - ξ) / harmonicTailIndex γ₁ γ₂ - 1 / γ₂) *
                    |tailProductLimitProcess X Y n (k n) hkn γ₁ x ω -
                      limitingGaussianProcess γ₁ γ₂ W x ω -
                      x ^ (-γ₁⁻¹) * ((x ^ (τ₁ / γ₁) - 1) / (γ₁ * τ₁)) *
                        (Real.sqrt (k n) * A₀ ((n : ℝ) / k n))|}
              else 0)
              atTop (𝓝 0) := by
  refine exists_burrProduct_disproof
    (fun μX μY γ₁ γ₂ τ₁ A_F k Ω _ P X Y ↦
      (∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|)) ∧
      ¬ ∃ (A₀ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ),
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|) ∧
        IsBrownianReal W P ∧
        ∀ x₀ > (0 : ℝ), ∀ ξ ∈ Ioo (0 : ℝ) (1 / 2 - harmonicTailIndex γ₁ γ₂ / γ₂),
          ∀ ε > (0 : ℝ),
            Tendsto (fun n : ℕ ↦
              if hkn : k n < n then
                P {ω | ∃ x ∈ Ici x₀,
                  ε ≤ x ^ ((1 / 2 - ξ) / harmonicTailIndex γ₁ γ₂ - 1 / γ₂) *
                    |tailProductLimitProcess X Y n (k n) hkn γ₁ x ω -
                      limitingGaussianProcess γ₁ γ₂ W x ω -
                      x ^ (-γ₁⁻¹) * ((x ^ (τ₁ / γ₁) - 1) / (γ₁ * τ₁)) *
                        (Real.sqrt (k n) * A₀ ((n : ℝ) / k n))|}
              else 0)
              atTop (𝓝 0))
    fun μX μY γ₁ γ₂ τ₁ _ k _ _ hX0 hγ₁ hγlt _ hp hk_ev hA₀_lim ↦ ?_
  refine ⟨fun A₀ hA₀ ↦ (hA₀_lim A₀ hA₀).abs.isBoundedUnder_le, ?_⟩
  rintro ⟨A₀, W, hA₀, _, hW, hThm1⟩
  let ν : Measure TruncatedSupport := truncatedSupportMeasure μX μY
  have : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedSupportMeasure hX0 hp
  let Ω := ℕ → TruncatedSupport
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.1
  let Y : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.2
  have hA₀_zero : Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 0) :=
    hA₀_lim A₀ hA₀
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγlt
  let γ : ℝ := harmonicTailIndex γ₁ γ₂
  have hγ_pos : 0 < γ := by dsimp only [γ]; rw [harmonicTailIndex_apply]; positivity
  have hγ_div_lt : γ / γ₂ < 1 / 2 := by
    dsimp only [γ]
    rw [harmonicTailIndex_apply, show γ₁ * γ₂ / (γ₁ + γ₂) / γ₂ = γ₁ / (γ₁ + γ₂) by
      field_simp [hγ₂.ne'], div_lt_div_iff₀ (add_pos hγ₁ hγ₂) two_pos]
    linarith
  let ξ : ℝ := (1 / 2 - γ / γ₂) / 2
  have hξ_mem : ξ ∈ Ioo (0 : ℝ) (1 / 2 - γ / γ₂) := by
    dsimp only [ξ]
    exact ⟨by linarith, by linarith⟩
  let e : ℝ := (1 / 2 - ξ) / γ - 1 / γ₂
  let c₂ : ℝ := (2 : ℝ) ^ e
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos two_pos e
  let bias : ℕ → ℝ := fun n ↦
    (2 : ℝ) ^ (-γ₁⁻¹) * (((2 : ℝ) ^ (τ₁ / γ₁) - 1) / (γ₁ * τ₁)) *
      (Real.sqrt (k n) * A₀ ((n : ℝ) / k n))
  have hbias_zero : Tendsto bias atTop (𝓝 0) := by
    simpa only [bias, mul_zero] using hA₀_zero.const_mul _
  let D : ℕ → Ω → ℝ := fun n ω ↦
    if hkn : k n < n then tailProductLimitProcess X Y n (k n) hkn γ₁ 2 ω else 0
  have hD_meas : ∀ n, Measurable (D n) := fun n ↦ by
    dsimp only [D]
    by_cases hkn : k n < n
    · simp only [dite_eq_left hkn]
      exact measurable_tailProductLimitProcess
        (fun i ↦ (measurable_infinitePi_truncatedSupport i).1)
        (fun i ↦ (measurable_infinitePi_truncatedSupport i).2) n (k n) hkn γ₁ 2
    · simp only [dite_eq_right hkn]
      exact measurable_const
  have hD_perm : ∀ (n : ℕ) (π : Equiv.Perm ℕ), (∀ j, n ≤ j → π j = j) →
      ∀ ω, D n (TauCeti.Probability.permReindex π ω) = D n ω := fun n π hπ ω ↦ by
    dsimp only [D]
    by_cases hkn : k n < n
    · simp only [dite_eq_left hkn]
      exact tailProductLimitProcess_perm hkn hπ
        (fun i _ ↦ rfl) (fun i _ ↦ rfl) γ₁ 2
    · simp only [dite_eq_right hkn]
  have hD_conv : TendstoInMeasure P D atTop (limitingGaussianProcess γ₁ γ₂ W 2) := by
    rw [tendstoInMeasure_iff_norm]
    intro δ hδ
    have hThm1_spec := hThm1 1 zero_lt_one ξ hξ_mem (c₂ * (δ / 2))
      (mul_pos hc₂_pos (half_pos hδ))
    have hbias_abs : Tendsto (fun n ↦ |bias n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hbias_zero.abs
    have hle : ∀ᶠ n in atTop,
        P {ω | δ ≤ ‖D n ω - limitingGaussianProcess γ₁ γ₂ W 2 ω‖} ≤
          if hkn : k n < n then
            P {ω | ∃ x ∈ Ici (1 : ℝ),
              c₂ * (δ / 2) ≤ x ^ e *
                |tailProductLimitProcess X Y n (k n) hkn γ₁ x ω -
                  limitingGaussianProcess γ₁ γ₂ W x ω -
                  x ^ (-γ₁⁻¹) * ((x ^ (τ₁ / γ₁) - 1) / (γ₁ * τ₁)) *
                    (Real.sqrt (k n) * A₀ ((n : ℝ) / k n))|}
          else 0 := by
      filter_upwards [hk_ev, hbias_abs.eventually (ge_mem_nhds (half_pos hδ))]
        with n ⟨_, hkn⟩ hbn
      rw [dite_eq_left hkn]
      refine measure_mono fun ω hω ↦ ?_
      refine ⟨2, by norm_num, ?_⟩
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, D, dite_eq_left hkn] at hω
      have hdiff : δ / 2 ≤ |tailProductLimitProcess X Y n (k n) hkn γ₁ 2 ω -
          limitingGaussianProcess γ₁ γ₂ W 2 ω - bias n| := by
        have htri : |tailProductLimitProcess X Y n (k n) hkn γ₁ 2 ω -
            limitingGaussianProcess γ₁ γ₂ W 2 ω| ≤
            |tailProductLimitProcess X Y n (k n) hkn γ₁ 2 ω -
              limitingGaussianProcess γ₁ γ₂ W 2 ω - bias n| + |bias n| := by
          calc |tailProductLimitProcess X Y n (k n) hkn γ₁ 2 ω -
                  limitingGaussianProcess γ₁ γ₂ W 2 ω|
              = |(tailProductLimitProcess X Y n (k n) hkn γ₁ 2 ω -
                    limitingGaussianProcess γ₁ γ₂ W 2 ω - bias n) + bias n| := by
                  ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith [hbn]
      dsimp only [c₂, e, bias] at hdiff ⊢
      exact mul_le_mul_of_nonneg_left hdiff hc₂_pos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hThm1_spec
      (Eventually.of_forall fun _ ↦ zero_le) hle
  obtain ⟨c, hc⟩ := ae_const_of_tendstoInMeasure_permInvariant ν hD_meas hD_perm hD_conv
  exact not_ae_const_limitingGaussianProcess_of_one_lt hW hγ₁ hγlt one_lt_two c hc

/-- Refutation of Theorem 2 (Part 2) of `arXiv:1507.01548`: there exist distributions,
intermediate order sequence, and an i.i.d. truncated sample on a probability space `(Ω, P)`
satisfying all standing and local hypotheses of Theorem 2 for which no auxiliary function `A₀` and
standard Brownian motion `W` on `(Ω, P)` satisfy the in-probability expansion of
`√k (truncatedHillEstimator - γ₁)`. -/
theorem theorem2_part2_disproof :
    ∃ (μX μY : Measure ℝ) (γ₁ γ₂ τ₁ τ₂ : ℝ) (A_F A_G : ℝ → ℝ) (k : ℕ → ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℕ → Ω → ℝ),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      NullSingletonClass μX ∧ NullSingletonClass μY ∧
      μX (Iic 0) = 0 ∧ μY (Iic 0) = 0 ∧
      0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ < γ₂ ∧ τ₁ < 0 ∧ τ₂ < 0 ∧
      Measurable A_F ∧ Measurable A_G ∧
      Tendsto A_F atTop (𝓝 0) ∧ Tendsto A_G atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A_F t) ∨ (∀ᶠ t in atTop, A_F t < 0)) ∧
      ((∀ᶠ t in atTop, 0 < A_G t) ∨ (∀ᶠ t in atTop, A_G t < 0)) ∧
      IsRegularlyVarying (survivalFun (cdf μX)) (-1 / γ₁) ∧
      IsRegularlyVarying (survivalFun (cdf μY)) (-1 / γ₂) ∧
      HasSecondOrderRegularVariation (tailQuantile μX) γ₁ τ₁ A_F ∧
      HasSecondOrderRegularVariation (tailQuantile μY) γ₂ τ₂ A_G ∧
      0 < truncationProb μX μY ∧
      (∀ᶠ n in atTop, 1 < k n ∧ k n < n) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) ∧
      (∀ i ω, 0 < X i ω ∧ X i ω ≤ Y i ω) ∧
      ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ProbabilityTheory.HasLaw (fun ω ↦ (X i ω, Y i ω)) (truncatedLaw μX μY) P) ∧
      (∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|)) ∧
      ¬ ∃ (A₀ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ),
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|) ∧
        IsBrownianReal W P ∧
        TendstoInMeasure P
          (fun n ω ↦ if hkn : k n < n then
            Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
              Real.sqrt (k n) * A₀ ((n : ℝ) / k n) / (1 - τ₁) -
              limitingGaussianTarget γ₁ γ₂ W ω
            else 0)
          atTop (fun _ ↦ 0) := by
  refine exists_burrProduct_disproof
    (fun μX μY γ₁ γ₂ τ₁ A_F k Ω _ P X Y ↦
      (∀ A₀ : ℝ → ℝ,
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) →
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|)) ∧
      ¬ ∃ (A₀ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ),
        A₀ ~[atTop]
          (fun t ↦ A_F (1 / survivalFun (cdf μX) (tailQuantile (observedXLaw μX μY) t))) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |Real.sqrt (k n) * A₀ ((n : ℝ) / k n)|) ∧
        IsBrownianReal W P ∧
        TendstoInMeasure P
          (fun n ω ↦ if hkn : k n < n then
            Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
              Real.sqrt (k n) * A₀ ((n : ℝ) / k n) / (1 - τ₁) -
              limitingGaussianTarget γ₁ γ₂ W ω
            else 0)
          atTop (fun _ ↦ 0))
    fun μX μY γ₁ γ₂ τ₁ _ k _ _ hX0 hγ₁ hγlt _ hp hk_ev hA₀_lim ↦ ?_
  refine ⟨fun A₀ hA₀ ↦ (hA₀_lim A₀ hA₀).abs.isBoundedUnder_le, ?_⟩
  rintro ⟨A₀, W, hA₀, _, hW, hThm2⟩
  let ν : Measure TruncatedSupport := truncatedSupportMeasure μX μY
  have : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedSupportMeasure hX0 hp
  let Ω := ℕ → TruncatedSupport
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.1
  let Y : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1.2
  have hA₀_zero : Tendsto (fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n)) atTop (𝓝 0) :=
    hA₀_lim A₀ hA₀
  let bias : ℕ → ℝ := fun n ↦ Real.sqrt (k n) * A₀ ((n : ℝ) / k n) / (1 - τ₁)
  have hbias_zero : Tendsto bias atTop (𝓝 0) := by
    simpa only [bias, zero_div] using hA₀_zero.div_const (1 - τ₁)
  let H : ℕ → Ω → ℝ := fun n ω ↦
    if hkn : k n < n then Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁)
    else 0
  have hH_meas : ∀ n, Measurable (H n) := fun n ↦ by
    dsimp only [H]
    by_cases hkn : k n < n
    · simp only [dite_eq_left hkn]
      exact measurable_const.mul ((measurable_truncatedHillEstimator
        (fun i ↦ (measurable_infinitePi_truncatedSupport i).1)
        (fun i ↦ (measurable_infinitePi_truncatedSupport i).2) n (k n) hkn).sub
          measurable_const)
    · simp only [dite_eq_right hkn]
      exact measurable_const
  have hH_perm : ∀ (n : ℕ) (π : Equiv.Perm ℕ), (∀ j, n ≤ j → π j = j) →
      ∀ ω, H n (TauCeti.Probability.permReindex π ω) = H n ω := fun n π hπ ω ↦ by
    dsimp only [H]
    by_cases hkn : k n < n
    · simp only [dite_eq_left hkn]
      rw [truncatedHillEstimator_perm hkn hπ (fun i _ ↦ rfl) (fun i _ ↦ rfl)]
    · simp only [dite_eq_right hkn]
  have hH_conv : TendstoInMeasure P H atTop (limitingGaussianTarget γ₁ γ₂ W) := by
    rw [tendstoInMeasure_iff_norm] at hThm2 ⊢
    intro ε hε
    have hThm2_half := hThm2 (ε / 2) (half_pos hε)
    have hbias_abs : Tendsto (fun n ↦ |bias n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hbias_zero.abs
    have hle : ∀ᶠ n in atTop,
        P {ω | ε ≤ ‖H n ω - limitingGaussianTarget γ₁ γ₂ W ω‖} ≤
          P {ω | ε / 2 ≤ ‖(if hkn : k n < n then
            Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
              Real.sqrt (k n) * A₀ ((n : ℝ) / k n) / (1 - τ₁) -
              limitingGaussianTarget γ₁ γ₂ W ω
            else 0) - 0‖} := by
      filter_upwards [hk_ev, hbias_abs.eventually (ge_mem_nhds (half_pos hε))]
        with n ⟨_, hkn⟩ hbn
      refine measure_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, H, dite_eq_left hkn, sub_zero] at hω ⊢
      have htri : |Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
          limitingGaussianTarget γ₁ γ₂ W ω| ≤
          |Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
            bias n - limitingGaussianTarget γ₁ γ₂ W ω| + |bias n| := by
        calc |Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
                limitingGaussianTarget γ₁ γ₂ W ω|
            = |(Real.sqrt (k n) * (truncatedHillEstimator X Y n (k n) hkn ω - γ₁) -
                  bias n - limitingGaussianTarget γ₁ γ₂ W ω) + bias n| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp only [bias] at htri hbn
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hThm2_half
      (Eventually.of_forall fun _ ↦ zero_le) hle
  obtain ⟨c, hc⟩ := ae_const_of_tendstoInMeasure_permInvariant ν hH_meas hH_perm hH_conv
  exact not_ae_const_limitingGaussianTarget hW hγ₁ hγlt c hc

end Papers.arxiv_1507_01548
