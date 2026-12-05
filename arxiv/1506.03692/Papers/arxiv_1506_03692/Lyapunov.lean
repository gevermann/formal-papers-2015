module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1506_03692.BrunPisot
public import Papers.arxiv_1506_03692.ExteriorLyapunov
public import Papers.arxiv_1506_03692.FullySubtractive

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Lyapunov Exponents and Pisot Spectrum for Exterior-Power Cocycles

Section 6 (Lemma 6, lines 381–470) of `arXiv:1506.03692v1`
(*Some monoids of Pisot matrices* by Artur Avila and Vincent Delecroix):
1. **Word Cylinders and Bernoulli Shift Positivity**: `wordCylinder` and cylinder measures under
   `Measure.infinitePi`.
2. **Log-Integrability, Lyapunov Exponents, and Subadditive Convergence**: `IsCocycleLogIntegrable`,
   `lyapunovExponentSum`, `lyapunovExponent`, `HasPisotSpectrum`, automatic log-integrability on
   finite alphabets, Fekete and Birkhoff–Kingman convergence, and monotonicity `γ_1 ≥ ⋯ ≥ γ_d`.
3. **Periodic-Orbit Measures and Eigenvalue Formula**: `periodicOrbitMeasure` (ergodic for shifts),
   exact `(1 / p) * log |λ_k|` formula, and counterexample to the missing `1 / p` factor.

## Main declarations

* `wordCylinder`, `measurableSet_wordCylinder`, `infinitePi_wordCylinder`,
  `infinitePi_wordCylinder_pos`.
* `IsCocycleLogIntegrable`, `isCocycleLogIntegrable_of_finite`, `lyapunovExponentSum`,
  `lyapunovExponent`, `HasPisotSpectrum`, `sum_lyapunovExponent_eq_lyapunovExponentSum`,
  `tendsto_integral_div_lyapunovExponentSum`, `ae_tendsto_log_norm_exteriorPower_div`,
  `lyapunovExponent_antitone`.
* `periodicOrbitMeasure`, `isProbabilityMeasure_periodicOrbitMeasure`,
  `ergodic_shift_periodicOrbitMeasure`, `lyapunovExponentSum_periodicOrbitMeasure`,
  `lyapunovExponent_periodicOrbitMeasure`, `periodicOrbit_missing_inv_period_counterexample`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 6 (Eq. (1), lines 381–407).
  Lemma 6 (lines 409–470) is formalized in `PisotSpectrum.lean`.

## Formalization notes

- Lines 399–401 (`arXiv:1506.03692v1`): the periodic-orbit formula omits the normalizing factor
  `1 / p` where `p` is the period (`periodicOrbit_missing_inv_period_counterexample`).
-/

public section

namespace Papers.arxiv_1506_03692

open Filter Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal Matrix.Norms.Operator

/-! ### 1. Cylinder sets and product-measure positivity -/

section WordCylinders

/-- The cylinder set `[w] = {x : ℕ → α | ∀ j : Fin w.length, x j = w[j]}` in `ℕ → α`. -/
def wordCylinder {α : Type*} (w : List α) : Set (ℕ → α) :=
  {x : ℕ → α | ∀ j : Fin w.length, x j.1 = w[j.1]}

theorem wordCylinder_def {α : Type*} (w : List α) :
    wordCylinder w = {x : ℕ → α | ∀ j : Fin w.length, x j.1 = w[j.1]} := by rfl

@[simp, grind =]
theorem mem_wordCylinder_iff {α : Type*} {w : List α} {x : ℕ → α} :
    x ∈ wordCylinder w ↔ ∀ j : Fin w.length, x j.1 = w[j.1] := Iff.rfl

@[simp]
theorem wordCylinder_nil {α : Type*} : wordCylinder ([] : List α) = Set.univ := by
  ext x; simp

theorem measurableSet_wordCylinder {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : List α) : MeasurableSet (wordCylinder w) := by
  have heq : wordCylinder w = ⋂ j : Fin w.length, (fun x : ℕ → α ↦ x j.1) ⁻¹' {w[j.1]} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (MeasurableSet.singleton _).preimage (measurable_pi_apply j.1)

theorem infinitePi_wordCylinder {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (w : List α) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) (wordCylinder w) = ∏ j : Fin w.length, ν {w[j.1]} := by
  let t : ℕ → Set α := fun i ↦ if hi : i < w.length then {w[i]} else Set.univ
  have heq : wordCylinder w = (Finset.range w.length : Set ℕ).pi t := by
    ext x
    simp only [mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro hx i hi; simp only [t, hi, ↓reduceDIte, Set.mem_singleton_iff]; exact hx ⟨i, hi⟩
    · intro hx j; simpa only [t, j.isLt, ↓reduceDIte, Set.mem_singleton_iff] using hx j.1 j.isLt
  have hmt : ∀ i ∈ Finset.range w.length, MeasurableSet (t i) := fun i hi ↦ by
    simp only [Finset.mem_range] at hi; simp [t, hi, MeasurableSet.singleton]
  rw [heq, Measure.infinitePi_pi (fun _ : ℕ ↦ ν) hmt]
  symm
  rw [Finset.prod_fin_eq_prod_range]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Finset.mem_range] at hi; simp [t, hi]

theorem infinitePi_wordCylinder_pos {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : Measure α} [IsProbabilityMeasure ν] {w : List α}
    (hw : ∀ j : Fin w.length, 0 < ν {w[j.1]}) :
    0 < Measure.infinitePi (fun _ : ℕ ↦ ν) (wordCylinder w) := by
  rw [infinitePi_wordCylinder]
  by_contra h0
  simp only [not_lt, nonpos_iff_eq_zero, Finset.prod_eq_zero_iff] at h0
  obtain ⟨j, _, hj⟩ := h0
  exact (hw j).ne' hj

end WordCylinders

/-! ### 2. Log-integrability, Lyapunov exponents, and Pisot spectrum -/

section LyapunovDefs

/-- A cocycle `A : α → GL (Fin d) ℤ` is *log-integrable* with respect to `μ : Measure (ℕ → α)`
if `x ↦ (A (x 0)).map Int.cast` is `μ`-a.e. strongly measurable and
`x ↦ max (log ‖A_1(x)‖) (log ‖A_1(x)⁻¹‖)` is `μ`-integrable (`arXiv:1506.03692v1`,
Eq. (1)). -/
def IsCocycleLogIntegrable {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) : Prop :=
  AEStronglyMeasurable
      (fun x : ℕ → α ↦ ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))) μ ∧
    Integrable (fun x : ℕ → α ↦
      max
        (Real.log ‖(A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
        (Real.log ‖(((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
          (Int.cast : ℤ → ℝ)‖)) μ

theorem isCocycleLogIntegrable_def {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) :
    IsCocycleLogIntegrable A μ ↔
      AEStronglyMeasurable
          (fun x : ℕ → α ↦ ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))) μ ∧
        Integrable (fun x : ℕ → α ↦
          max
            (Real.log ‖(A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
            (Real.log ‖(((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
              (Int.cast : ℤ → ℝ)‖)) μ := Iff.rfl

/-- On any finite alphabet `α` with measurable singletons and finite measure `μ`, every cocycle
`A : α → GL (Fin d) ℤ` is log-integrable. -/
theorem isCocycleLogIntegrable_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α))
    [IsFiniteMeasure μ] :
    IsCocycleLogIntegrable A μ := by
  have _ : DiscreteMeasurableSpace α := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have _ : Countable α := Finite.to_countable
  have hf_meas : StronglyMeasurable
      (fun a : α ↦ ((A a : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))) :=
    StronglyMeasurable.of_discrete
  refine ⟨(hf_meas.comp_measurable (measurable_pi_apply 0)).aestronglyMeasurable, ?_⟩
  · let g : α → ℝ := fun a ↦
      max
        (Real.log ‖(A a : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
        (Real.log ‖(((A a)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
    have hg_meas : Measurable (fun x : ℕ → α ↦ g (x 0)) :=
      (measurable_of_finite g).comp (measurable_pi_apply 0)
    rcases isEmpty_or_nonempty α with hemp | _
    · have hEmpty : IsEmpty (ℕ → α) := ⟨fun f ↦ hemp.elim (f 0)⟩
      have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
      simp [hμ0]
    · obtain ⟨C, hC⟩ := Finite.exists_le (fun a : α ↦ ‖g a‖)
      refine Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall fun x ↦ ?_)
      exact hC (x 0)

/-- Sum of top `k` Lyapunov exponents `γ_1 + ⋯ + γ_k` defined as the subadditive constant of the
`k`-th exterior power cocycle `exteriorPowerCocycle A k`. -/
noncomputable def lyapunovExponentSum {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) (k : ℕ) : ℝ :=
  subadditiveConstant
    (logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k)) μ

theorem lyapunovExponentSum_def {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) (k : ℕ) :
    lyapunovExponentSum A μ k =
      subadditiveConstant
        (logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k)) μ := by
  rfl

@[simp]
theorem lyapunovExponentSum_zero {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) :
    lyapunovExponentSum A μ 0 = 0 := by
  rw [lyapunovExponentSum_def]
  have hzero : logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A 0) =
      fun _ _ ↦ (0 : ℝ) := by
    funext n x
    rw [logOperatorCocycle_exteriorPowerCocycle, norm_exteriorPower_map_zero_eq, Real.log_one]
  rw [hzero, subadditiveConstant_zero]

/-- The `(k.1 + 1)`-th Lyapunov exponent `γ_{k+1}^μ = Σ_{k+1} - Σ_k` (`k : Fin d`). -/
noncomputable def lyapunovExponent {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) (k : Fin d) : ℝ :=
  lyapunovExponentSum A μ (k.1 + 1) - lyapunovExponentSum A μ k.1

theorem lyapunovExponent_def {α : Type*} [MeasurableSpace α] {d : ℕ}
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) (k : Fin d) :
    lyapunovExponent A μ k = lyapunovExponentSum A μ (k.1 + 1) - lyapunovExponentSum A μ k.1 := by
  rfl

@[simp]
theorem lyapunovExponent_zero {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 1 ≤ d)
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) :
    lyapunovExponent A μ ⟨0, hd⟩ = lyapunovExponentSum A μ 1 := by
  simp [lyapunovExponent_def]

/-- Telescoping identity `∑ j : Fin k, γ_{j+1}^μ = lyapunovExponentSum A μ k` for `k ≤ d`. -/
theorem sum_lyapunovExponent_eq_lyapunovExponentSum {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hk : k ≤ d) (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) :
    ∑ j : Fin k, lyapunovExponent A μ (Fin.castLE hk j) = lyapunovExponentSum A μ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (Nat.le_of_succ_le hk)
    have hcast : ∀ j : Fin k, Fin.castLE hk j.castSucc = Fin.castLE (Nat.le_of_succ_le hk) j :=
      fun j ↦ rfl
    simp only [hcast]
    rw [ih', lyapunovExponent_def, Fin.val_castLE, Fin.val_last]
    ring

/-- The cocycle `(Δ, T, A, μ)` has *Pisot spectrum* (`arXiv:1506.03692v1`, line 405) if
`γ_1^μ > 0 > γ_2^μ` (`2 ≤ d`). -/
def HasPisotSpectrum {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 2 ≤ d)
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) : Prop :=
  0 < lyapunovExponent A μ ⟨0, by omega⟩ ∧ lyapunovExponent A μ ⟨1, by omega⟩ < 0

theorem hasPisotSpectrum_def {α : Type*} [MeasurableSpace α] {d : ℕ} (hd : 2 ≤ d)
    (A : α → GL (Fin d) ℤ) (μ : Measure (ℕ → α)) :
    HasPisotSpectrum hd A μ ↔
      0 < lyapunovExponent A μ ⟨0, by omega⟩ ∧ lyapunovExponent A μ ⟨1, by omega⟩ < 0 := Iff.rfl

end LyapunovDefs

/-! ### 3. Exterior-power integrability bridge, convergence, and monotonicity -/

section IntegrabilityAndMonotonicity

private lemma map_intCast_one_mat (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul_mat {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) =
      M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma toEuclideanLin_one (d : ℕ) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) = LinearMap.id := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]; rfl

private lemma toEuclideanLin_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanLin (M * N) =
      Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin N := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

/-- For `k ≤ d`, the `k`-th exterior power `⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))` is nontrivial. -/
theorem nontrivial_exteriorPower_of_le {d k : ℕ} (hk : k ≤ d) :
    Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) := by
  let bExt := ((EuclideanSpace.basisFun (Fin d) ℝ).exteriorPower k).reindex
    (Set.powersetCard.finChooseEquiv d k)
  let i₀ : Fin (d.choose k) := ⟨0, Nat.choose_pos hk⟩
  exact ⟨⟨bExt i₀, 0, bExt.toBasis.ne_zero i₀⟩⟩

private lemma toEuclideanLin_basisFun {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (l : Fin d) :
    M.toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ l) =
      ∑ i : Fin d, M i l • EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext r
  have h1 : (M.toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ l)) r =
      (M *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ l).ofLp) r :=
    congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.basisFun (Fin d) ℝ l)) r
  rw [h1, Matrix.mulVec, dotProduct]
  have hb : (fun j : Fin d ↦ (EuclideanSpace.basisFun (Fin d) ℝ l).ofLp j) = Pi.single l 1 := by
    ext j
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply, eq_comm]
  simp only [hb, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single r]
  · simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  · intro i _ hir
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, hir.symm]
  · simp

/-- Continuity of `M ↦ (exteriorPower.map k M.toEuclideanLin).toContinuousLinearMap` on
`Matrix (Fin d) (Fin d) ℝ`. -/
theorem continuous_exteriorPower_map_toEuclideanLin (d k : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      LinearMap.toContinuousLinearMap (exteriorPower.map k M.toEuclideanLin)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let bExt := (b.exteriorPower k).reindex (Set.powersetCard.finChooseEquiv d k)
  let Φ : Matrix (Fin d) (Fin d) ℝ →
      ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) :=
    fun M ↦ LinearMap.toContinuousLinearMap (exteriorPower.map k M.toEuclideanLin)
  let α : Fin (d.choose k) → (Fin k ↪o Fin d) := fun s ↦
    Set.powersetCard.ofFinEmbEquiv.symm ((Set.powersetCard.finChooseEquiv d k).symm s)
  have hb_eq : ∀ s : Fin (d.choose k),
      bExt s = exteriorPower.ιMulti ℝ k (fun j : Fin k ↦ b (α s j)) := fun s ↦ by
    dsimp only [bExt, α]
    rw [OrthonormalBasis.reindex_apply, ← (b.exteriorPower k).coe_toBasis,
      OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]
    simp only [OrthonormalBasis.coe_toBasis]; rfl
  have hexpand : ∀ (s : Fin (d.choose k)) (M : Matrix (Fin d) (Fin d) ℝ),
      Φ M (bExt s) = ∑ f : Fin k → Fin d,
        (∏ j : Fin k, M (f j) (α s j)) • exteriorPower.ιMulti ℝ k (fun j ↦ b (f j)) := by
    intro s M
    change exteriorPower.map k M.toEuclideanLin (bExt s) = _
    rw [hb_eq s, exteriorPower.map_apply_ιMulti]
    have hfun : (M.toEuclideanLin ∘ fun j : Fin k ↦ b (α s j)) =
        fun j : Fin k ↦ ∑ i : Fin d, M i (α s j) • b i :=
      funext fun j ↦ toEuclideanLin_basisFun M (α s j)
    rw [hfun]
    have hms := (exteriorPower.ιMulti ℝ k).toMultilinearMap.map_sum
      (fun (j : Fin k) (i : Fin d) ↦ M i (α s j) • b i)
    change ((exteriorPower.ιMulti ℝ k).toMultilinearMap
      (fun j ↦ ∑ i : Fin d, M i (α s j) • b i)) = _
    rw [hms]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    change (exteriorPower.ιMulti ℝ k) (fun j ↦ M (f j) (α s j) • b (f j)) = _
    rw [AlternatingMap.map_smul_univ]
  have hdiff_le : ∀ (M M₀ : Matrix (Fin d) (Fin d) ℝ),
      ‖Φ M - Φ M₀‖ ≤
        ∑ s : Fin (d.choose k), ∑ f : Fin k → Fin d,
          |(∏ j : Fin k, M (f j) (α s j)) - (∏ j : Fin k, M₀ (f j) (α s j))| *
            ‖exteriorPower.ιMulti ℝ k (fun j ↦ b (f j))‖ := by
    intro M M₀
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun s _ ↦
      Finset.sum_nonneg fun f _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun u ↦ ?_
    have hsum_u : (Φ M - Φ M₀) u =
        ∑ s : Fin (d.choose k), (bExt.repr u).ofLp s • (Φ M (bExt s) - Φ M₀ (bExt s)) := by
      rw [sub_apply]
      conv_lhs => rw [← bExt.sum_repr u, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, map_smul]
      exact (smul_sub _ _ _).symm
    have hstep1 : ‖(Φ M - Φ M₀) u‖ ≤
        ∑ s : Fin (d.choose k), ‖bExt.repr u‖ * ‖Φ M (bExt s) - Φ M₀ (bExt s)‖ := by
      rw [hsum_u]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (bExt.repr u) s) (norm_nonneg _)
    have hstep2 : ∀ s : Fin (d.choose k),
        ‖Φ M (bExt s) - Φ M₀ (bExt s)‖ ≤
          ∑ f : Fin k → Fin d,
            |(∏ j : Fin k, M (f j) (α s j)) - (∏ j : Fin k, M₀ (f j) (α s j))| *
              ‖exteriorPower.ιMulti ℝ k (fun j ↦ b (f j))‖ := fun s ↦ by
      rw [hexpand s M, hexpand s M₀, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
      have hsm := (sub_smul (∏ j : Fin k, M (f j) (α s j)) (∏ j : Fin k, M₀ (f j) (α s j))
        (exteriorPower.ιMulti ℝ k (fun j ↦ b (f j)))).symm
      rw [hsm, norm_smul, Real.norm_eq_abs]
    have hnorm_repr : ‖bExt.repr u‖ = ‖u‖ := bExt.repr.norm_map u
    calc ‖(Φ M - Φ M₀) u‖
        ≤ ∑ s : Fin (d.choose k), ‖u‖ * ‖Φ M (bExt s) - Φ M₀ (bExt s)‖ := by
          simpa only [hnorm_repr] using hstep1
      _ = (∑ s : Fin (d.choose k), ‖Φ M (bExt s) - Φ M₀ (bExt s)‖) * ‖u‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
      _ ≤ (∑ s : Fin (d.choose k), ∑ f : Fin k → Fin d,
            |(∏ j : Fin k, M (f j) (α s j)) - (∏ j : Fin k, M₀ (f j) (α s j))| *
              ‖exteriorPower.ιMulti ℝ k (fun j ↦ b (f j))‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ hstep2 s) (norm_nonneg u)
  rw [continuous_iff_continuousAt]
  intro M₀
  rw [ContinuousAt]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun M ↦ norm_nonneg (Φ M - Φ M₀)) (fun M ↦ hdiff_le M M₀) ?_
  have hsum_tend :
      Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        ∑ s : Fin (d.choose k), ∑ f : Fin k → Fin d,
          |(∏ j : Fin k, M (f j) (α s j)) - (∏ j : Fin k, M₀ (f j) (α s j))| *
            ‖exteriorPower.ιMulti ℝ k (fun j ↦ b (f j))‖)
        (𝓝 M₀) (𝓝 0) := by
    have hzero_sum :
        (∑ _s : Fin (d.choose k), ∑ _f : Fin k → Fin d, (0 : ℝ)) = 0 := by simp
    rw [← hzero_sum]
    refine tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun f _ ↦ ?_
    have hprod : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ∏ j : Fin k, M (f j) (α s j))
        (𝓝 M₀) (𝓝 (∏ j : Fin k, M₀ (f j) (α s j))) := by
      refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
      exact ((continuous_apply (α s j)).comp (continuous_apply (f j))).continuousAt.tendsto
    have hsub : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        |(∏ j : Fin k, M (f j) (α s j)) - (∏ j : Fin k, M₀ (f j) (α s j))|)
        (𝓝 M₀) (𝓝 0) := by
      have h0 : Tendsto (fun M : Matrix (Fin d) (Fin d) ℝ ↦
          (∏ j : Fin k, M (f j) (α s j)) - (∏ j : Fin k, M₀ (f j) (α s j)))
          (𝓝 M₀) (𝓝 0) := by
        rw [← sub_self (∏ j : Fin k, M₀ (f j) (α s j))]
        exact hprod.sub tendsto_const_nhds
      rw [← abs_zero]
      exact h0.abs
    have hmul := hsub.mul
      (tendsto_const_nhds (x := ‖exteriorPower.ιMulti ℝ k (fun j ↦ b (f j))‖))
    rwa [zero_mul] at hmul
  exact hsum_tend

/-- For `1 ≤ d`, every `g : GL (Fin d) ℤ` has real `L^∞` operator norm at least `1`. -/
theorem one_le_linfty_norm_glInt {d : ℕ} (hd : 1 ≤ d) (g : GL (Fin d) ℤ) :
    (1 : ℝ) ≤ ‖(g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖ := by
  let i₀ : Fin d := ⟨0, hd⟩
  have h1 : ((g : Matrix (Fin d) (Fin d) ℤ) *
      ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ)) i₀ i₀ = 1 := by
    rw [← GeneralLinearGroup.coe_mul, mul_inv_cancel, GeneralLinearGroup.coe_one,
      Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  obtain ⟨j, _, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin d)),
      (g : Matrix (Fin d) (Fin d) ℤ) i₀ j *
        ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) j i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin d, (g : Matrix (Fin d) (Fin d) ℤ) i₀ j *
        ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) j i₀ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hall j hj
    omega
  have hgnz : (g : Matrix (Fin d) (Fin d) ℤ) i₀ j ≠ 0 := left_ne_zero_of_mul hj
  have hge1 : (1 : ℝ) ≤ |(g : Matrix (Fin d) (Fin d) ℤ) i₀ j| := by
    exact_mod_cast Int.one_le_abs hgnz
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  have hj_le : (1 : ℝ) ≤ ‖M i₀ j‖ := by simpa [M, Real.norm_eq_abs] using hge1
  have hrow_le : ‖M i₀ j‖ ≤ ∑ l : Fin d, (‖M i₀ l‖₊ : ℝ) := by
    have h := Finset.single_le_sum (fun l _ ↦ NNReal.coe_nonneg ‖M i₀ l‖₊) (Finset.mem_univ j)
    simpa [coe_nnNorm] using h
  rw [linfty_opNorm_def]
  have _ : Nonempty (Fin d) := ⟨i₀⟩
  have hsup : ∑ l : Fin d, ‖M i₀ l‖₊ ≤
      Finset.univ.sup (fun i : Fin d ↦ ∑ l : Fin d, ‖M i l‖₊) :=
    Finset.le_sup (f := fun i : Fin d ↦ ∑ l : Fin d, ‖M i l‖₊) (Finset.mem_univ i₀)
  exact hj_le.trans (hrow_le.trans (by exact_mod_cast hsup))

/-- Upper bound `|log ‖⋀^k g‖₂| ≤ k * log √d + k * max (log ‖g‖) (log ‖g⁻¹‖)` for `k ≤ d`. -/
theorem abs_log_norm_exteriorPower_map_le {d k : ℕ} (hk : k ≤ d) (g : GL (Fin d) ℤ) :
    |Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k
        (Matrix.toEuclideanLin
          ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖| ≤
      (k : ℝ) * Real.log √(d : ℝ) +
        (k : ℝ) * max
          (Real.log ‖(g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
          (Real.log ‖((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ)‖) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [norm_exteriorPower_map_zero_eq]
  · have hd : 1 ≤ d := (Nat.one_le_iff_ne_zero.mpr hk0).trans hk
    have _ : Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
      nontrivial_exteriorPower_of_le hk
    let M : Matrix (Fin d) (Fin d) ℝ :=
      (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
    let M_inv : Matrix (Fin d) (Fin d) ℝ :=
      ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
    let T := LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin M))
    let T_inv :=
      LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin M_inv))
    have hM_ge : 1 ≤ ‖M‖ := one_le_linfty_norm_glInt hd g
    have hMinv_ge : 1 ≤ ‖M_inv‖ := one_le_linfty_norm_glInt hd g⁻¹
    have hsqrt_ge : (1 : ℝ) ≤ √(d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have hsqrt_pos : 0 < √(d : ℝ) := zero_lt_one.trans_le hsqrt_ge
    have hT_ub : ‖T‖ ≤ (√(d : ℝ) * ‖M‖) ^ k :=
      (norm_exteriorPower_map_le_opNorm_pow hk M.toEuclideanLin).trans
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_toEuclideanCLM_le_sqrt_mul_linfty M) k)
    have hTinv_ub : ‖T_inv‖ ≤ (√(d : ℝ) * ‖M_inv‖) ^ k :=
      (norm_exteriorPower_map_le_opNorm_pow hk M_inv.toEuclideanLin).trans
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_toEuclideanCLM_le_sqrt_mul_linfty M_inv) k)
    have hcomp : T.comp T_inv = ContinuousLinearMap.id ℝ _ := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      change exteriorPower.map k (Matrix.toEuclideanLin M)
          (exteriorPower.map k (Matrix.toEuclideanLin M_inv) u) = u
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, ← toEuclideanLin_mul]
      have hmul : M * M_inv = 1 := by
        dsimp only [M, M_inv]
        rw [← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
          GeneralLinearGroup.coe_one, map_intCast_one_mat]
      rw [hmul, toEuclideanLin_one, exteriorPower.map_id, LinearMap.id_apply]
    have hone_le : 1 ≤ ‖T‖ * ‖T_inv‖ := by
      have h1 : ‖ContinuousLinearMap.id ℝ (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))‖ = 1 :=
        ContinuousLinearMap.norm_id
      rw [← h1, ← hcomp]
      exact ContinuousLinearMap.opNorm_comp_le T T_inv
    have hTinv_pos : 0 < (√(d : ℝ) * ‖M_inv‖) ^ k :=
      pow_pos (mul_pos hsqrt_pos (zero_lt_one.trans_le hMinv_ge)) k
    have hT_lb : ((√(d : ℝ) * ‖M_inv‖) ^ k)⁻¹ ≤ ‖T‖ := by
      rw [inv_le_iff_one_le_mul₀ hTinv_pos]
      exact hone_le.trans (mul_le_mul_of_nonneg_left hTinv_ub (norm_nonneg T))
    have hT_pos : 0 < ‖T‖ := lt_of_lt_of_le (inv_pos.mpr hTinv_pos) hT_lb
    have hlog_ub : Real.log ‖T‖ ≤
        (k : ℝ) * Real.log √(d : ℝ) + (k : ℝ) * Real.log ‖M‖ := by
      calc Real.log ‖T‖
          ≤ Real.log ((√(d : ℝ) * ‖M‖) ^ k) := Real.log_le_log hT_pos hT_ub
        _ = (k : ℝ) * Real.log (√(d : ℝ) * ‖M‖) := Real.log_pow _ _
        _ = (k : ℝ) * (Real.log √(d : ℝ) + Real.log ‖M‖) := by
            rw [Real.log_mul hsqrt_pos.ne' (zero_lt_one.trans_le hM_ge).ne']
        _ = (k : ℝ) * Real.log √(d : ℝ) + (k : ℝ) * Real.log ‖M‖ := by ring
    have hlog_lb : -((k : ℝ) * Real.log √(d : ℝ) + (k : ℝ) * Real.log ‖M_inv‖) ≤
        Real.log ‖T‖ := by
      have h1 : Real.log (((√(d : ℝ) * ‖M_inv‖) ^ k)⁻¹) ≤ Real.log ‖T‖ :=
        Real.log_le_log (inv_pos.mpr hTinv_pos) hT_lb
      rw [Real.log_inv, Real.log_pow,
        Real.log_mul hsqrt_pos.ne' (zero_lt_one.trans_le hMinv_ge).ne'] at h1
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm1 : Real.log ‖M‖ ≤ max (Real.log ‖M‖) (Real.log ‖M_inv‖) := le_max_left _ _
    have hm2 : Real.log ‖M_inv‖ ≤ max (Real.log ‖M‖) (Real.log ‖M_inv‖) := le_max_right _ _
    change |Real.log ‖T‖| ≤ _
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Positivity `0 < ‖(exteriorPower.map k g.toEuclideanLin).toContinuousLinearMap‖` for `k ≤ d`
and `g : GL (Fin d) ℤ`. -/
theorem norm_exteriorPower_map_glInt_pos {d k : ℕ} (hk : k ≤ d) (g : GL (Fin d) ℤ) :
    0 < ‖LinearMap.toContinuousLinearMap (exteriorPower.map k
      (Matrix.toEuclideanLin ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ := by
  have _ : Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
    nontrivial_exteriorPower_of_le hk
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  let M_inv : Matrix (Fin d) (Fin d) ℝ :=
    ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  let T := LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin M))
  let T_inv :=
    LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin M_inv))
  have hcomp : T.comp T_inv = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change exteriorPower.map k (Matrix.toEuclideanLin M)
        (exteriorPower.map k (Matrix.toEuclideanLin M_inv) u) = u
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, ← toEuclideanLin_mul]
    have hmul : M * M_inv = 1 := by
      dsimp only [M, M_inv]
      rw [← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
        GeneralLinearGroup.coe_one, map_intCast_one_mat]
    rw [hmul, toEuclideanLin_one, exteriorPower.map_id, LinearMap.id_apply]
  have hone_le : 1 ≤ ‖T‖ * ‖T_inv‖ := by
    have h1 : ‖ContinuousLinearMap.id ℝ (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))‖ = 1 :=
      ContinuousLinearMap.norm_id
    rw [← h1, ← hcomp]
    exact ContinuousLinearMap.opNorm_comp_le T T_inv
  change 0 < ‖T‖
  by_contra hle; push Not at hle
  have hT0 : ‖T‖ = 0 := le_antisymm hle (norm_nonneg T)
  rw [hT0, zero_mul] at hone_le; linarith

private lemma matrix_inv_glInt_eq {d : ℕ} (g : GL (Fin d) ℤ) :
    (((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) =
      ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).det⁻¹ •
        ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).adjugate := by
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  let M_inv : Matrix (Fin d) (Fin d) ℝ :=
    ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  have hmul : M * M_inv = 1 := by
    dsimp only [M, M_inv]
    rw [← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one, map_intCast_one_mat]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hadj : M.adjugate = M.det • M_inv := by
    calc M.adjugate = M.adjugate * 1 := (Matrix.mul_one _).symm
      _ = M.adjugate * (M * M_inv) := by rw [hmul]
      _ = (M.adjugate * M) * M_inv := (Matrix.mul_assoc _ _ _).symm
      _ = (M.det • 1) * M_inv := by rw [Matrix.adjugate_mul]
      _ = M.det • M_inv := by rw [Matrix.smul_mul, Matrix.one_mul]
  change M_inv = M.det⁻¹ • M.adjugate
  rw [hadj, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]

private lemma aestronglyMeasurable_inv_glInt {α : Type*} [MeasurableSpace α] {d : ℕ}
    {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)}
    (hA : AEStronglyMeasurable
      (fun x : ℕ → α ↦ (A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) μ) :
    AEStronglyMeasurable
      (fun x : ℕ → α ↦ (((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ)) μ := by
  have hdet : AEStronglyMeasurable
      (fun x : ℕ → α ↦ ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).det) μ :=
    continuous_id.matrix_det.comp_aestronglyMeasurable hA
  have hdet_inv : AEStronglyMeasurable
      (fun x : ℕ → α ↦ (((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).det)⁻¹)
      μ :=
    (measurable_inv.comp_aemeasurable hdet.aemeasurable).aestronglyMeasurable
  have hadj : AEStronglyMeasurable
      (fun x : ℕ → α ↦ ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).adjugate)
      μ :=
    continuous_id.matrix_adjugate.comp_aestronglyMeasurable hA
  have heq :
      (fun x : ℕ → α ↦ (((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ)) =
        fun x : ℕ → α ↦
          (((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).det)⁻¹ •
            ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).adjugate := by
    funext x; exact matrix_inv_glInt_eq (A (x 0))
  rw [heq]
  exact hdet_inv.smul hadj

private lemma aestronglyMeasurable_exteriorPowerCocycle {α : Type*} [MeasurableSpace α] {d : ℕ}
    {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)}
    (hA : AEStronglyMeasurable
      (fun x : ℕ → α ↦ (A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) μ)
    (k : ℕ) :
    AEStronglyMeasurable
      (fun x : ℕ → α ↦
        (exteriorPowerCocycle A k x :
          ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))) μ := by
  have heq :
      (fun x : ℕ → α ↦
        (exteriorPowerCocycle A k x :
          ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))) =
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦
          LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin Mᵀ))) ∘
          (fun x : ℕ → α ↦ (A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) := by
    funext x
    simp only [Function.comp_apply, exteriorPowerCocycle_apply,
      coe_continuousLinearEquivExteriorPower, glIntTransposeEuclideanEquiv_toLinearMap]
  rw [heq]
  exact ((continuous_exteriorPower_map_toEuclideanLin d k).comp
    continuous_id.matrix_transpose).comp_aestronglyMeasurable hA

private lemma integrable_log_exteriorPowerCocycle {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hk : k ≤ d) {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hint : IsCocycleLogIntegrable A μ) :
    Integrable
      (fun x : ℕ → α ↦
        Real.log ‖(exteriorPowerCocycle A k x :
          ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))‖) μ := by
  have hfun_eq :
      (fun x : ℕ → α ↦
        Real.log ‖(exteriorPowerCocycle A k x :
          ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))‖) =
        fun x : ℕ → α ↦
          Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
            ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ := by
    funext x
    congr 1
    simp only [exteriorPowerCocycle_apply, coe_continuousLinearEquivExteriorPower,
      glIntTransposeEuclideanEquiv_toLinearMap]
    exact norm_exteriorPower_map_transpose k _
  have hmeas_norm : AEStronglyMeasurable
      (fun x : ℕ → α ↦
        ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖) μ :=
    (continuous_exteriorPower_map_toEuclideanLin d k).norm.comp_aestronglyMeasurable hint.1
  have hmeas : AEStronglyMeasurable
      (fun x : ℕ → α ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖) μ :=
    (Real.measurable_log.comp_aemeasurable hmeas_norm.aemeasurable).aestronglyMeasurable
  have hdom : Integrable
      (fun x : ℕ → α ↦
        (k : ℝ) * Real.log √(d : ℝ) +
          (k : ℝ) * max
            (Real.log ‖(A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
            (Real.log ‖(((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
              (Int.cast : ℤ → ℝ)‖)) μ :=
    (integrable_const ((k : ℝ) * Real.log √(d : ℝ))).add (hint.2.const_mul (k : ℝ))
  rw [hfun_eq]
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_norm_exteriorPower_map_le hk (A (x 0))

private lemma integrable_log_symm_exteriorPowerCocycle {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hk : k ≤ d) {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hint : IsCocycleLogIntegrable A μ) :
    Integrable
      (fun x : ℕ → α ↦
        Real.log ‖((exteriorPowerCocycle A k x).symm :
          ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))‖) μ := by
  have hfun_eq :
      (fun x : ℕ → α ↦
        Real.log ‖((exteriorPowerCocycle A k x).symm :
          ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) →L[ℝ] ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)))‖) =
        fun x : ℕ → α ↦
          Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
            ((((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
              (Int.cast : ℤ → ℝ))))‖ := by
    funext x
    congr 1
    simp only [exteriorPowerCocycle_apply, continuousLinearEquivExteriorPower_symm,
      glIntTransposeEuclideanEquiv_symm, coe_continuousLinearEquivExteriorPower,
      glIntTransposeEuclideanEquiv_toLinearMap]
    exact norm_exteriorPower_map_transpose k _
  have hmeas_norm : AEStronglyMeasurable
      (fun x : ℕ → α ↦
        ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))))‖) μ :=
    (continuous_exteriorPower_map_toEuclideanLin d k).norm.comp_aestronglyMeasurable
      (aestronglyMeasurable_inv_glInt hint.1)
  have hmeas : AEStronglyMeasurable
      (fun x : ℕ → α ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))))‖) μ :=
    (Real.measurable_log.comp_aemeasurable hmeas_norm.aemeasurable).aestronglyMeasurable
  have hdom : Integrable
      (fun x : ℕ → α ↦
        (k : ℝ) * Real.log √(d : ℝ) +
          (k : ℝ) * max
            (Real.log ‖(A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
            (Real.log ‖(((A (x 0))⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
              (Int.cast : ℤ → ℝ)‖)) μ :=
    (integrable_const ((k : ℝ) * Real.log √(d : ℝ))).add (hint.2.const_mul (k : ℝ))
  rw [hfun_eq]
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hle := abs_log_norm_exteriorPower_map_le hk (A (x 0))⁻¹
  rw [inv_inv, max_comm] at hle
  exact hle

/-- **Integrability of level-`n` exterior-power log norms**: for `k ≤ d`, a shift-preserving finite
measure `μ`, and a log-integrable cocycle `A`, `log ‖⋀^k A_n(x)‖` is `μ`-integrable for all `n`. -/
theorem integrable_log_norm_exteriorPower_cocycle {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hk : k ≤ d) {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    (hint : IsCocycleLogIntegrable A μ) (n : ℕ) :
    Integrable
      (fun x : ℕ → α ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖) μ := by
  have _ : Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
    nontrivial_exteriorPower_of_le hk
  have heq :
      (fun x : ℕ → α ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖) =
        logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n := by
    funext x; exact (logOperatorCocycle_exteriorPowerCocycle A k n x).symm
  rw [heq]
  exact hmp.integrable_logOperatorCocycle (aestronglyMeasurable_exteriorPowerCocycle hint.1 k)
    (integrable_log_exteriorPowerCocycle hk hint)
    (integrable_log_symm_exteriorPowerCocycle hk hint) n

/-- **Fekete convergence for exterior-power Lyapunov sums**:
`∫ log ‖⋀^k A_n(x)‖ dμ / n → γ_1^μ + ⋯ + γ_k^μ` (`arXiv:1506.03692v1`, line 391). -/
theorem tendsto_integral_div_lyapunovExponentSum {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hk : k ≤ d) {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    (hint : IsCocycleLogIntegrable A μ) :
    Tendsto
      (fun n : ℕ ↦
        (∫ x : ℕ → α,
          Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ ∂μ) /
          (n : ℝ))
      atTop (𝓝 (lyapunovExponentSum A μ k)) := by
  have _ : Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
    nontrivial_exteriorPower_of_le hk
  rw [lyapunovExponentSum_def]
  have heq :
      (fun n : ℕ ↦
        (∫ x : ℕ → α,
          Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ ∂μ) /
          (n : ℝ)) =
        fun n : ℕ ↦
          (∫ x : ℕ → α,
            logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n x ∂μ) /
            (n : ℝ) := by
    funext n; congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (logOperatorCocycle_exteriorPowerCocycle A k n x).symm
  rw [heq]
  exact hmp.tendsto_integral_logOperatorCocycle_div
    (aestronglyMeasurable_exteriorPowerCocycle hint.1 k)
    (integrable_log_exteriorPowerCocycle hk hint)
    (integrable_log_symm_exteriorPowerCocycle hk hint)

/-- **Furstenberg–Kesten / Birkhoff–Kingman pointwise convergence**: for an ergodic probability
measure `μ`, `log ‖⋀^k A_n(x)‖ / n → lyapunovExponentSum A μ k` `μ`-a.e. -/
theorem ae_tendsto_log_norm_exteriorPower_div {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hk : k ≤ d) {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (herg : Ergodic (TauCeti.Probability.shift α) μ)
    (hint : IsCocycleLogIntegrable A μ) :
    ∀ᵐ x ∂μ,
      Tendsto
        (fun n : ℕ ↦
          Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
            ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
            (n : ℝ))
        atTop (𝓝 (lyapunovExponentSum A μ k)) := by
  have _ : Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
    nontrivial_exteriorPower_of_le hk
  rw [lyapunovExponentSum_def]
  filter_upwards [herg.ae_tendsto_logOperatorCocycle_div_subadditiveConstant
    (aestronglyMeasurable_exteriorPowerCocycle hint.1 k)
    (integrable_log_exteriorPowerCocycle hk hint)
    (integrable_log_symm_exteriorPowerCocycle hk hint)] with x hx
  have heq :
      (fun n : ℕ ↦
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖ /
          (n : ℝ)) =
        fun n : ℕ ↦
          logOperatorCocycle (TauCeti.Probability.shift α) (exteriorPowerCocycle A k) n x /
            (n : ℝ) := by
    funext n; rw [logOperatorCocycle_exteriorPowerCocycle]
  rwa [heq]

private noncomputable def extMapLogNorm {α : Type*} {d : ℕ}
    (A : α → GL (Fin d) ℤ) (k n : ℕ) (x : ℕ → α) : ℝ :=
  Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
    ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))))‖

private lemma integral_add_div_le_two_mul_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f₁ f₀ f : Ω → ℝ} (hf₁ : Integrable f₁ μ) (hf₀ : Integrable f₀ μ)
    (hf : Integrable f μ) (hle : ∀ x, f₁ x + f₀ x ≤ 2 * f x) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x, f₁ x ∂μ) / (n : ℝ) + (∫ x, f₀ x ∂μ) / (n : ℝ) ≤
      2 * ((∫ x, f x ∂μ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hadd : Integrable (fun x ↦ f₁ x + f₀ x) μ := hf₁.add hf₀
  have hmul : Integrable (fun x ↦ 2 * f x) μ := hf.const_mul 2
  have hint : ∫ x, f₁ x + f₀ x ∂μ ≤ ∫ x, 2 * f x ∂μ := integral_mono hadd hmul hle
  rw [integral_add hf₁ hf₀, integral_const_mul] at hint
  have hdiv := div_le_div_of_nonneg_right hint hn_pos.le
  linarith [add_div (∫ x, f₁ x ∂μ) (∫ x, f₀ x ∂μ) (n : ℝ),
    mul_div_assoc (2 : ℝ) (∫ x, f x ∂μ) (n : ℝ)]

/-- **Monotonicity of Lyapunov exponents**: `γ_1^μ ≥ γ_2^μ ≥ ⋯ ≥ γ_d^μ`
(`arXiv:1506.03692v1`, line 388). -/
theorem lyapunovExponent_antitone {α : Type*} [MeasurableSpace α] {d : ℕ}
    {A : α → GL (Fin d) ℤ} {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    (hint : IsCocycleLogIntegrable A μ) :
    Antitone (lyapunovExponent A μ) := by
  have hsucc : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkd : k + 1 ≤ d) →
      lyapunovExponent A μ ⟨k, by omega⟩ ≤ lyapunovExponent A μ ⟨k - 1, by omega⟩ := by
    intro k hk1 hkd
    have hlim_succ : Tendsto (fun n : ℕ ↦ (∫ x, extMapLogNorm A (k + 1) n x ∂μ) / (n : ℝ))
        atTop (𝓝 (lyapunovExponentSum A μ (k + 1))) :=
      tendsto_integral_div_lyapunovExponentSum hkd hmp hint
    have hlim_cur : Tendsto (fun n : ℕ ↦ (∫ x, extMapLogNorm A k n x ∂μ) / (n : ℝ))
        atTop (𝓝 (lyapunovExponentSum A μ k)) :=
      tendsto_integral_div_lyapunovExponentSum (by omega : k ≤ d) hmp hint
    have hlim_pred : Tendsto (fun n : ℕ ↦ (∫ x, extMapLogNorm A (k - 1) n x ∂μ) / (n : ℝ))
        atTop (𝓝 (lyapunovExponentSum A μ (k - 1))) :=
      tendsto_integral_div_lyapunovExponentSum (by omega : k - 1 ≤ d) hmp hint
    have hint_succ : ∀ n : ℕ, Integrable (extMapLogNorm A (k + 1) n) μ :=
      integrable_log_norm_exteriorPower_cocycle hkd hmp hint
    have hint_cur : ∀ n : ℕ, Integrable (extMapLogNorm A k n) μ :=
      integrable_log_norm_exteriorPower_cocycle (by omega) hmp hint
    have hint_pred : ∀ n : ℕ, Integrable (extMapLogNorm A (k - 1) n) μ :=
      integrable_log_norm_exteriorPower_cocycle (by omega) hmp hint
    have hpt : ∀ n : ℕ, 1 ≤ n →
        (∫ x, extMapLogNorm A (k + 1) n x ∂μ) / (n : ℝ) +
          (∫ x, extMapLogNorm A (k - 1) n x ∂μ) / (n : ℝ) ≤
        2 * ((∫ x, extMapLogNorm A k n x ∂μ) / (n : ℝ)) := by
      intro n hn
      refine integral_add_div_le_two_mul_div (hint_succ n) (hint_pred n) (hint_cur n) ?_ hn
      intro x
      dsimp only [extMapLogNorm]
      have hp1 := norm_exteriorPower_map_glInt_pos hkd (matCocycle A n x)
      have hp2 := norm_exteriorPower_map_glInt_pos (by omega : k - 1 ≤ d) (matCocycle A n x)
      have hsq := norm_exteriorPower_map_succ_mul_pred_le_sq hk1 hkd
        (Matrix.toEuclideanLin
          ((matCocycle A n x : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)))
      have hlog := Real.log_le_log (mul_pos hp1 hp2) hsq
      rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow] at hlog
      simpa using hlog
    have hlim_sum := hlim_succ.add hlim_pred
    have hlim_rhs := hlim_cur.const_mul 2
    have hle := le_of_tendsto_of_tendsto' hlim_sum hlim_rhs fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact hpt n hn
    have heq_sub : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    simp only [lyapunovExponent_def, heq_sub]
    linarith
  intro i j hij
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction m generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq; exact le_rfl
  | succ m ih =>
    have hj_pos : 1 ≤ j.1 := by omega
    have hj_lt : j.1 < d := j.isLt
    let jprev : Fin d := ⟨j.1 - 1, by omega⟩
    have hij_prev : i ≤ jprev := Fin.le_def.mpr (by dsimp [jprev]; omega)
    have hstep : lyapunovExponent A μ ⟨j.1, hj_lt⟩ ≤
        lyapunovExponent A μ ⟨j.1 - 1, by omega⟩ :=
      hsucc j.1 hj_pos (Nat.succ_le_of_lt hj_lt)
    exact hstep.trans (ih hij_prev (by dsimp [jprev]; omega))

end IntegrabilityAndMonotonicity

/-! ### 4. Periodic-orbit measures and eigenvalue formula -/

section PeriodicOrbitMeasure

private def periodicCycleEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun j := ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv j := Fin.ext <| by
    dsimp only
    by_cases hj : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + (n - 1) = j.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    · have hlast : j.1 + 1 = n := by omega
      rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  right_inv j := Fin.ext <| by
    dsimp only
    by_cases hj0 : j.1 = 0
    · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : (j.1 + (n - 1)) % n = j.1 - 1 := by
        rw [show j.1 + (n - 1) = (j.1 - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]

private lemma sum_measure_apply {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι)
    (m : ι → Measure Ω) (s : Set Ω) :
    (∑ i ∈ S, m i) s = ∑ i ∈ S, m i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zero_apply]
  | @insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma stronglyMeasurable_finset_fun_sum {Ω E ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (S : Finset ι)
    (g : ι → Ω → E) (hg : ∀ a ∈ S, StronglyMeasurable (g a)) :
    StronglyMeasurable (fun x ↦ ∑ a ∈ S, g a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, g b x) = fun x ↦ g a x + ∑ b ∈ s, g b x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- The uniform probability measure supported on the periodic shift orbit of
`List.periodicWord w hw` (`arXiv:1506.03692v1`, lines 399–401). -/
noncomputable def periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    (w : List α) (hw : w ≠ []) : Measure (ℕ → α) :=
  (w.length : ℝ≥0∞)⁻¹ •
    ∑ j : Fin w.length,
      Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw))

theorem periodicOrbitMeasure_def {α : Type*} [MeasurableSpace α]
    (w : List α) (hw : w ≠ []) :
    periodicOrbitMeasure w hw =
      (w.length : ℝ≥0∞)⁻¹ •
        ∑ j : Fin w.length,
          Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw)) := by
  rfl

/-- `periodicOrbitMeasure w hw` is a probability measure. -/
theorem isProbabilityMeasure_periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    (w : List α) (hw : w ≠ []) : IsProbabilityMeasure (periodicOrbitMeasure w hw) where
  measure_univ := by
    rw [periodicOrbitMeasure_def, smul_apply, smul_eq_mul, sum_measure_apply]
    have hlen : (w.length : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hw).ne'
    have hsum : ∑ j : Fin w.length,
        Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw)) Set.univ =
        (w.length : ℝ≥0∞) := by
      simp
    rw [hsum, ENNReal.inv_mul_cancel hlen (ENNReal.natCast_ne_top w.length)]

/-- The one-sided shift `TauCeti.Probability.shift α` preserves `periodicOrbitMeasure w hw`. -/
theorem measurePreserving_shift_periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    (w : List α) (hw : w ≠ []) :
    MeasurePreserving (TauCeti.Probability.shift α)
      (periodicOrbitMeasure w hw) (periodicOrbitMeasure w hw) := by
  classical
  refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
  ext s hs
  rw [Measure.map_apply TauCeti.Probability.measurable_shift hs, periodicOrbitMeasure_def,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [sum_measure_apply, sum_measure_apply]
  have hpos : 0 < w.length := List.length_pos_iff.mpr hw
  let cyc := periodicCycleEquiv w.length hpos
  have hstep : ∀ j : Fin w.length,
      Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw))
        (TauCeti.Probability.shift α ⁻¹' s) =
      Measure.dirac ((TauCeti.Probability.shift α)^[(cyc j).1] (List.periodicWord w hw)) s := by
    intro j
    rw [Measure.dirac_apply' _ (TauCeti.Probability.measurable_shift hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply, Set.mem_preimage,
      ← Function.iterate_succ_apply' (TauCeti.Probability.shift α) j.1]
    congr 2
    by_cases hj : j.1 + 1 < w.length
    · have hmod : (cyc j).1 = j.1 + 1 := Nat.mod_eq_of_lt hj
      rw [hmod]
    · have hlast : j.1 + 1 = w.length := by omega
      have hmod : (cyc j).1 = 0 := by
        change (j.1 + 1) % w.length = 0
        rw [hlast, Nat.mod_self]
      rw [Nat.succ_eq_add_one, hlast, hmod, Function.iterate_zero_apply,
        shift_iterate_length_periodicWord w hw]
  simp_rw [hstep]
  exact Equiv.sum_comp cyc
    (fun k : Fin w.length ↦
      Measure.dirac ((TauCeti.Probability.shift α)^[k.1] (List.periodicWord w hw)) s)

/-- `TauCeti.Probability.shift α` is ergodic with respect to `periodicOrbitMeasure w hw`. -/
theorem ergodic_shift_periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    (w : List α) (hw : w ≠ []) :
    Ergodic (TauCeti.Probability.shift α) (periodicOrbitMeasure w hw) := by
  have _ := isProbabilityMeasure_periodicOrbitMeasure w hw
  let x₀ := List.periodicWord w hw
  refine Ergodic.of_preimage_eq (measurePreserving_shift_periodicOrbitMeasure w hw)
    fun s hs hpre ↦ ?_
  have hiter : ∀ k : ℕ, (TauCeti.Probability.shift α)^[k] ⁻¹' s = s :=
    fun k ↦ Function.IsFixedPt.preimage_iterate hpre k
  have hmem_iff : ∀ j : Fin w.length, (TauCeti.Probability.shift α)^[j.1] x₀ ∈ s ↔ x₀ ∈ s :=
    fun j ↦ by rw [← Set.mem_preimage, hiter j.1]
  by_cases hx₀ : x₀ ∈ s
  · have hmeas : periodicOrbitMeasure w hw sᶜ = 0 := by
      rw [periodicOrbitMeasure_def, smul_apply, smul_eq_mul, sum_measure_apply]
      have hzero : ∑ j : Fin w.length,
          Measure.dirac ((TauCeti.Probability.shift α)^[j.1] x₀) sᶜ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Measure.dirac_apply' _ hs.compl]
          exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ((hmem_iff j).mpr hx₀)) _
      change (w.length : ℝ≥0∞)⁻¹ *
          ∑ j : Fin w.length, Measure.dirac ((TauCeti.Probability.shift α)^[j.1] x₀) sᶜ = 0
      rw [hzero, mul_zero]
    have hmeas' : periodicOrbitMeasure w hw {a | a ∉ s} = 0 := hmeas
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hmeas'))
  · have hmeas : periodicOrbitMeasure w hw s = 0 := by
      rw [periodicOrbitMeasure_def, smul_apply, smul_eq_mul, sum_measure_apply]
      have hzero : ∑ j : Fin w.length,
          Measure.dirac ((TauCeti.Probability.shift α)^[j.1] x₀) s = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Measure.dirac_apply' _ hs]
          exact Set.indicator_of_notMem (fun hm ↦ hx₀ ((hmem_iff j).mp hm)) _
      change (w.length : ℝ≥0∞)⁻¹ *
          ∑ j : Fin w.length, Measure.dirac ((TauCeti.Probability.shift α)^[j.1] x₀) s = 0
      rw [hzero, mul_zero]
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using hmeas)))

/-- Every cocycle `A : α → GL (Fin d) ℤ` is log-integrable for `periodicOrbitMeasure w hw` when
singletons in `α` are measurable. -/
theorem isCocycleLogIntegrable_periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (A : α → GL (Fin d) ℤ)
    (w : List α) (hw : w ≠ []) :
    IsCocycleLogIntegrable A (periodicOrbitMeasure w hw) := by
  classical
  let _ := isProbabilityMeasure_periodicOrbitMeasure w hw
  let S : Finset α := w.toFinset
  have hS_meas : MeasurableSet (S : Set α) := S.measurableSet
  have hae_mem : ∀ᵐ x ∂(periodicOrbitMeasure w hw), x 0 ∈ S := by
    rw [ae_iff]
    let bad : Set (ℕ → α) := (fun x : ℕ → α ↦ x 0) ⁻¹' (S : Set α)ᶜ
    have hbad_meas : MeasurableSet bad := hS_meas.compl.preimage (measurable_pi_apply 0)
    change periodicOrbitMeasure w hw bad = 0
    rw [periodicOrbitMeasure_def, smul_apply, smul_eq_mul, sum_measure_apply]
    have hzero : ∑ j : Fin w.length,
        Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw)) bad = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Measure.dirac_apply' _ hbad_meas]
      refine Set.indicator_of_notMem ?_ _
      simp only [bad, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, not_not,
        TauCeti.Probability.shift_iterate_apply, zero_add, S, List.mem_toFinset]
      rw [List.periodicWord_of_lt w hw j.isLt]
      exact List.getElem_mem j.isLt
    rw [hzero, mul_zero]
  let f : (ℕ → α) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ ∑ a ∈ S, (((fun y : ℕ → α ↦ y 0) ⁻¹' {a}).indicator
      (fun _ ↦ ((A a : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))) x)
  have hf_meas : StronglyMeasurable f :=
    stronglyMeasurable_finset_fun_sum S _ fun a _ ↦
      stronglyMeasurable_const.indicator
        ((MeasurableSet.singleton a).preimage (measurable_pi_apply 0))
  have hf_ae : f =ᵐ[periodicOrbitMeasure w hw]
      fun x : ℕ → α ↦ (A (x 0) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) := by
    filter_upwards [hae_mem] with x hx
    dsimp only [f]
    rw [Finset.sum_eq_single (x 0)]
    · simp
    · intro a _ hax
      rw [Set.indicator_of_notMem]
      simp [hax.symm]
    · intro hxS; exact (hxS hx).elim
  refine ⟨hf_meas.aestronglyMeasurable.congr hf_ae, ?_⟩
  let g : α → ℝ := fun a ↦
    max
      (Real.log ‖(A a : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
      (Real.log ‖(((A a)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)‖)
  let gf : (ℕ → α) → ℝ := fun x ↦ ∑ a ∈ S, (((fun y : ℕ → α ↦ y 0) ⁻¹' {a}).indicator
    (fun _ ↦ g a) x)
  have hgf_meas : StronglyMeasurable gf :=
    stronglyMeasurable_finset_fun_sum S _ fun a _ ↦
      stronglyMeasurable_const.indicator
        ((MeasurableSet.singleton a).preimage (measurable_pi_apply 0))
  have hgf_ae : gf =ᵐ[periodicOrbitMeasure w hw] fun x : ℕ → α ↦ g (x 0) := by
    filter_upwards [hae_mem] with x hx
    dsimp only [gf]
    rw [Finset.sum_eq_single (x 0)]
    · simp
    · intro a _ hax
      rw [Set.indicator_of_notMem]
      simp [hax.symm]
    · intro hxS; exact (hxS hx).elim
  have hS_ne : S.Nonempty := by
    have h0 : 0 < w.length := List.length_pos_iff.mpr hw
    exact ⟨w[0], List.mem_toFinset.mpr (List.getElem_mem h0)⟩
  let C : ℝ := S.sup' hS_ne (fun a ↦ ‖g a‖)
  refine Integrable.of_bound (hgf_meas.aestronglyMeasurable.congr hgf_ae) C ?_
  filter_upwards [hae_mem] with x hx
  exact Finset.le_sup' (fun a ↦ ‖g a‖) hx

private lemma ae_periodicOrbitMeasure_periodicWord {α : Type*} [MeasurableSpace α]
    (w : List α) (hw : w ≠ []) {P : (ℕ → α) → Prop}
    (hP : ∀ᵐ x ∂(periodicOrbitMeasure w hw), P x) :
    P (List.periodicWord w hw) := by
  by_contra hnot
  have hnull : periodicOrbitMeasure w hw {x | ¬ P x} = 0 := ae_iff.mp hP
  have hpos : 0 < periodicOrbitMeasure w hw {x | ¬ P x} := by
    rw [periodicOrbitMeasure_def, smul_apply, smul_eq_mul, sum_measure_apply]
    have hlen_pos : 0 < (w.length : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top w.length)
    have hdirac_ge : 1 ≤ ∑ j : Fin w.length,
        Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw))
          {x | ¬ P x} := by
      let j₀ : Fin w.length := ⟨0, List.length_pos_iff.mpr hw⟩
      have hterm := Finset.single_le_sum
        (f := fun j : Fin w.length ↦
          Measure.dirac ((TauCeti.Probability.shift α)^[j.1] (List.periodicWord w hw))
            {x | ¬ P x})
        (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
      simpa only [j₀, Function.iterate_zero_apply,
        Measure.dirac_apply_of_mem (show List.periodicWord w hw ∈ {x | ¬ P x} from hnot)]
        using hterm
    exact ENNReal.mul_pos hlen_pos.ne' (lt_of_lt_of_le zero_lt_one hdirac_ge).ne'
  exact hpos.ne' hnull

private lemma pow_map_glInt_mat {d : ℕ} (g : GL (Fin d) ℤ) (r : ℕ) :
    ((g ^ r : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) =
      ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, GeneralLinearGroup.coe_one, map_intCast_one_mat]
  | succ r ih =>
    rw [pow_succ, pow_succ, GeneralLinearGroup.coe_mul, map_intCast_mul_mat, ih]

private lemma exteriorPower_map_toEuclideanLin_pow {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) :
    LinearMap.toContinuousLinearMap (exteriorPower.map k M.toEuclideanLin) ^ m =
      LinearMap.toContinuousLinearMap (exteriorPower.map k (M ^ m).toEuclideanLin) := by
  induction m with
  | zero =>
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [pow_zero, pow_zero, one_apply_eq_self, LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin_one, exteriorPower.map_id, LinearMap.id_apply]
  | succ m ih =>
    refine ContinuousLinearMap.ext fun y ↦ ?_
    have hp := pow_succ (LinearMap.toContinuousLinearMap (exteriorPower.map k M.toEuclideanLin)) m
    have hstep := DFunLike.congr_fun ih (exteriorPower.map k M.toEuclideanLin y)
    rw [hp, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    change (LinearMap.toContinuousLinearMap (exteriorPower.map k M.toEuclideanLin) ^ m)
        (exteriorPower.map k M.toEuclideanLin y) = _
    rw [hstep]
    change (exteriorPower.map k (M ^ m).toEuclideanLin)
        ((exteriorPower.map k M.toEuclideanLin) y) =
      exteriorPower.map k (M ^ (m + 1)).toEuclideanLin y
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, ← toEuclideanLin_mul, ← pow_succ]

private lemma isUnit_map_intCast_glInt {d : ℕ} (g : GL (Fin d) ℤ) :
    IsUnit ((g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) := by
  let M : Matrix (Fin d) (Fin d) ℝ := (g : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  let M_inv : Matrix (Fin d) (Fin d) ℝ :=
    ((g⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  have hmul : M * M_inv = 1 := by
    dsimp only [M, M_inv]
    rw [← map_intCast_mul_mat, ← GeneralLinearGroup.coe_mul, mul_inv_cancel,
      GeneralLinearGroup.coe_one, map_intCast_one_mat]
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- **Periodic-orbit Lyapunov exponent sum formula**: for a nonempty word `w : List α` (`k ≤ d`),
`lyapunovExponentSum A (periodicOrbitMeasure w hw) k =
  (w.length : ℝ)⁻¹ * ∑ j : Fin k, log ‖sortedEigenvalues (wordGL A w) j‖`. -/
theorem lyapunovExponentSum_periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d k : ℕ} (hk : k ≤ d)
    (A : α → GL (Fin d) ℤ) (w : List α) (hw : w ≠ []) :
    lyapunovExponentSum A (periodicOrbitMeasure w hw) k =
      (w.length : ℝ)⁻¹ *
        ∑ j : Fin k, Real.log ‖sortedEigenvalues
          ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))
          (Fin.castLE hk j)‖ := by
  let _ := isProbabilityMeasure_periodicOrbitMeasure w hw
  let M : Matrix (Fin d) (Fin d) ℝ :=
    (wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)
  let T := LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin M))
  have hae := ae_tendsto_log_norm_exteriorPower_div hk (ergodic_shift_periodicOrbitMeasure w hw)
    (isCocycleLogIntegrable_periodicOrbitMeasure A w hw)
  have hx₀ := ae_periodicOrbitMeasure_periodicWord w hw hae
  have hmul_tend : Tendsto (fun m : ℕ ↦ m * w.length) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m (List.length_pos_iff.mpr hw))⟩
  have hsub := hx₀.comp hmul_tend
  have hsub_eq :
      ∀ m : ℕ,
        Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin
          ((matCocycle A (m * w.length) (List.periodicWord w hw) : Matrix (Fin d) (Fin d) ℤ).map
            (Int.cast : ℤ → ℝ))))‖ / ((m * w.length : ℕ) : ℝ) =
          (w.length : ℝ)⁻¹ * Real.log (‖T ^ m‖ ^ (m : ℝ)⁻¹) := by
    intro m
    rw [matCocycle_mul_length_periodicWord, pow_map_glInt_mat]
    have hpow_clm :
        LinearMap.toContinuousLinearMap (exteriorPower.map k (Matrix.toEuclideanLin (M ^ m))) =
          T ^ m := (exteriorPower_map_toEuclideanLin_pow (k := k) M m).symm
    change Real.log ‖LinearMap.toContinuousLinearMap (exteriorPower.map k
        (Matrix.toEuclideanLin (M ^ m)))‖ / ((m * w.length : ℕ) : ℝ) = _
    rw [hpow_clm]
    have _ : Nontrivial (⋀[ℝ]^k (EuclideanSpace ℝ (Fin d))) :=
      nontrivial_exteriorPower_of_le hk
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hTm_pos : 0 < ‖T ^ m‖ := by
        have hpos := norm_exteriorPower_map_glInt_pos hk (wordGL A w ^ m)
        rw [pow_map_glInt_mat] at hpos
        change 0 < ‖LinearMap.toContinuousLinearMap (exteriorPower.map k
          (Matrix.toEuclideanLin (M ^ m)))‖ at hpos
        rwa [hpow_clm] at hpos
      rw [Real.log_rpow hTm_pos, Nat.cast_mul]
      ring
  have hsub' :
      Tendsto (fun m : ℕ ↦ (w.length : ℝ)⁻¹ * Real.log (‖T ^ m‖ ^ (m : ℝ)⁻¹)) atTop
        (𝓝 (lyapunovExponentSum A (periodicOrbitMeasure w hw) k)) :=
    hsub.congr hsub_eq
  have hM_unit : IsUnit M := isUnit_map_intCast_glInt (wordGL A w)
  have hgelf_pos : 0 < gelfandRadius T := by
    rw [gelfandRadius_exteriorPower_map hk M]
    exact Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (sortedEigenvalues_ne_zero_of_isUnit hM_unit _)
  have hlog_tend :
      Tendsto (fun m : ℕ ↦ (w.length : ℝ)⁻¹ * Real.log (‖T ^ m‖ ^ (m : ℝ)⁻¹)) atTop
        (𝓝 ((w.length : ℝ)⁻¹ * Real.log (gelfandRadius T))) :=
    ((Real.continuousAt_log hgelf_pos.ne').tendsto.comp
      (tendsto_gelfandRadius T)).const_mul _
  have huniq := tendsto_nhds_unique hsub' hlog_tend
  rw [huniq, gelfandRadius_exteriorPower_map hk M, Real.log_prod fun j _ ↦
    norm_ne_zero_iff.mpr (sortedEigenvalues_ne_zero_of_isUnit hM_unit _)]

/-- **Periodic-orbit Lyapunov exponent formula** (`arXiv:1506.03692v1`, lines 399–401, with
the required normalizing factor `1 / w.length`):
`γ_{k+1}^μ = (w.length)⁻¹ * log ‖sortedEigenvalues (wordGL A w) k‖`. -/
theorem lyapunovExponent_periodicOrbitMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} (A : α → GL (Fin d) ℤ)
    (w : List α) (hw : w ≠ []) (k : Fin d) :
    lyapunovExponent A (periodicOrbitMeasure w hw) k =
      (w.length : ℝ)⁻¹ * Real.log ‖sortedEigenvalues
        ((wordGL A w : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) k‖ := by
  rw [lyapunovExponent_def,
    lyapunovExponentSum_periodicOrbitMeasure (Nat.succ_le_of_lt k.isLt) A w hw,
    lyapunovExponentSum_periodicOrbitMeasure k.isLt.le A w hw, ← mul_sub]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ j : Fin k.1, Fin.castLE (Nat.succ_le_of_lt k.isLt) j.castSucc =
      Fin.castLE k.isLt.le j := fun _ ↦ rfl
  have hlast : Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.1) = k := Fin.ext rfl
  simp [hcast, hlast]

/-- **Line 401 counterexample (missing `1 / p` normalization)**: for `d = 2`,
`A = fullySubtractiveGL 2`, and the period-`2` word `w = [0, 1]`, the top Lyapunov exponent
satisfies `γ_1^μ = (1 / 2) * log |λ_1| ≠ log |λ_1|`. -/
theorem periodicOrbit_missing_inv_period_counterexample :
    let w : List (Fin 2) := [0, 1]
    let hw : w ≠ [] := by decide
    let μ := periodicOrbitMeasure w hw
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (wordGL (fullySubtractiveGL 2) w : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)
    lyapunovExponent (fullySubtractiveGL 2) μ ⟨0, by decide⟩ =
      (2 : ℝ)⁻¹ * Real.log ‖sortedEigenvalues M ⟨0, by decide⟩‖ ∧
    lyapunovExponent (fullySubtractiveGL 2) μ ⟨0, by decide⟩ ≠
      Real.log ‖sortedEigenvalues M ⟨0, by decide⟩‖ := by
  dsimp only
  let w : List (Fin 2) := [0, 1]
  have hw : w ≠ [] := by decide
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    (wordGL (fullySubtractiveGL 2) w : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)
  have hform := lyapunovExponent_periodicOrbitMeasure (fullySubtractiveGL 2) w hw ⟨0, by decide⟩
  have hlen : (w.length : ℝ) = 2 := by norm_num [w]
  rw [hlen] at hform
  refine ⟨hform, ?_⟩
  rw [hform]
  have hMint : (wordGL (fullySubtractiveGL 2) w : Matrix (Fin 2) (Fin 2) ℤ) =
      ![![1, 1], ![1, 2]] := by
    rw [show w = [0, 1] from rfl, wordGL_cons, wordGL_cons, wordGL_nil, mul_one,
      GeneralLinearGroup.coe_mul, coe_fullySubtractiveGL, coe_fullySubtractiveGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fullySubtractiveMatrix_apply] <;> decide
  have hM_eq : M = ![![1, 1], ![1, 2]] := by
    ext i j
    have hij :
        M i j = (((wordGL (fullySubtractiveGL 2) w : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
      rfl
    rw [hij, hMint]
    fin_cases i <;> fin_cases j <;> norm_num
  have htr : M.trace = 3 := by
    rw [hM_eq]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hsum_eig : (∑ j : Fin 2, sortedEigenvalues M j) = (3 : ℂ) := by
    have hroots := coe_ofFn_sortedEigenvalues M
    have hsum_roots : (List.ofFn (sortedEigenvalues M)).sum =
        (M.map Complex.ofReal).charpoly.roots.sum := by
      rw [← Multiset.sum_coe, hroots]
    have htraceC : (M.map Complex.ofReal).trace = 3 := by
      simpa [Matrix.trace, htr] using congrArg Complex.ofReal htr
    have htr_roots : (M.map Complex.ofReal).trace = (M.map Complex.ofReal).charpoly.roots.sum :=
      Matrix.trace_eq_sum_roots_charpoly (M.map Complex.ofReal)
    rw [← List.sum_ofFn]
    calc (List.ofFn (sortedEigenvalues M)).sum
        = (M.map Complex.ofReal).charpoly.roots.sum := hsum_roots
      _ = (M.map Complex.ofReal).trace := htr_roots.symm
      _ = 3 := htraceC
  have hnorm0 : (1 : ℝ) < ‖sortedEigenvalues M ⟨0, by decide⟩‖ := by
    have hanti := sortedEigenvalues_antitone M (show (⟨0, by decide⟩ : Fin 2) ≤ 1 by decide)
    have htri : ‖(3 : ℂ)‖ ≤
        ‖sortedEigenvalues M ⟨0, by decide⟩‖ + ‖sortedEigenvalues M 1‖ := by
      rw [← hsum_eig, Fin.sum_univ_two]
      exact norm_add_le _ _
    have h3 : (3 : ℝ) = ‖(3 : ℂ)‖ := by norm_num
    linarith
  have hlog_pos : 0 < Real.log ‖sortedEigenvalues M ⟨0, by decide⟩‖ := Real.log_pos hnorm0
  linarith

end PeriodicOrbitMeasure

end Papers.arxiv_1506_03692
