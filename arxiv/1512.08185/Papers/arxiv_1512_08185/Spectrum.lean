module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Lykov, V. A. Malyshev, M. V.
   Melikian, "Phase diagram for one-way traffic flow with local control", arXiv:1512.08185 (v1),
   https://arxiv.org/abs/1512.08185. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_08185.Defs
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Spectral Analysis of the Infinite and Finite-Dimensional Traffic Operators

This module defines the complexified bounded-sequence Banach phase space `TrafficPhaseSpace`
(endowed with the max-sup norm), the bounded non-selfadjoint linear evolution operator
`trafficOp`, its explicit resolvent recurrence (`lemma_resolvent`), and the complete
characterization of its spectrum (`theorem_specTh`), together with its half-plane and
imaginary-axis corollaries (`specTh_cor_nonneg`, `specTh_cor_imag`), the failure of exponential
dichotomy (`remark_not_dichotomic`), and the strictly left-half-plane spectrum of every
finite-dimensional truncation (`remark_finite_dim_spectrum`).

## Main declarations

- `Papers.arxiv_1512_08185.TrafficSeq`, `Papers.arxiv_1512_08185.TrafficPhaseSpace`:
  `ℓ^∞(ℕ, ℂ)` and `ℓ^∞(ℕ, ℂ) × ℓ^∞(ℕ, ℂ)` with the max norm.
- `Papers.arxiv_1512_08185.trafficOp`: bounded linear operator `A` on `TrafficPhaseSpace`.
- `Papers.arxiv_1512_08185.resolventPhi`, `Papers.arxiv_1512_08185.resolventTerm`:
  transfer ratio `φ(z)` and coordinate forcing `l_k(z)`.
- `Papers.arxiv_1512_08185.lemma_resolvent`,
  `Papers.arxiv_1512_08185.lemma_resolvent_apply`: explicit resolvent formula for
  `R(z) = (A - z E)^{-1}`.
- `Papers.arxiv_1512_08185.theorem_specTh`:
  `spectrum ℂ (trafficOp α ω) = {z : ℂ | ‖z ^ 2 + α z + ω ^ 2‖ ≤ ω ^ 2}`.
- `Papers.arxiv_1512_08185.specTh_cor_nonneg`,
  `Papers.arxiv_1512_08185.specTh_cor_imag`: left-half-plane stability threshold
  `α ≥ √2 ω` and imaginary-axis interior segment for `0 ≤ α < √2 ω`.
- `Papers.arxiv_1512_08185.remark_not_dichotomic`: `0 ∈ spectrum ℂ (trafficOp α ω)` for all
  `α, ω : ℝ`.
- `Papers.arxiv_1512_08185.TrafficPhaseSpaceFin`,
  `Papers.arxiv_1512_08185.trafficOpFin`,
  `Papers.arxiv_1512_08185.remark_finite_dim_spectrum`: finite-dimensional truncation and
  strict left-half-plane spectrum for `α, ω > 0`.

## Source correspondence

Corresponds to Remark 1, the Banach space and operator definitions Equations (29)–(30), Theorem 9,
Lemma 5, and Remark 4 of `arXiv:1512.08185v1` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1512_08185

open Set Filter Topology Complex

/-! ### Banach Phase Space and Bounded Linear Operator `A` -/

/-- Bounded complex sequences `ℓ^∞(ℕ, ℂ)` where `0`-based index `n` represents particle
`k = n + 1`. -/
abbrev TrafficSeq : Type :=
  lp (fun _ : ℕ ↦ ℂ) ⊤

/-- Complexified phase space `X = ℓ^∞(ℕ, ℂ) × ℓ^∞(ℕ, ℂ)` endowed with the max norm
`‖(q, p)‖ = max ‖q‖ ‖p‖`. -/
abbrev TrafficPhaseSpace : Type :=
  TrafficSeq × TrafficSeq

theorem trafficPhaseSpace_def : TrafficPhaseSpace = (TrafficSeq × TrafficSeq) := by
  rfl

/-- Construct an element of `TrafficSeq` from a bounded complex sequence. -/
def trafficSeq_mk (f : ℕ → ℂ) (hf : BddAbove (Set.range fun n ↦ ‖f n‖)) : TrafficSeq :=
  ⟨f, memℓp_infty hf⟩

@[simp]
theorem trafficSeq_mk_apply (f : ℕ → ℂ) (hf : BddAbove (Set.range fun n ↦ ‖f n‖)) (n : ℕ) :
    trafficSeq_mk f hf n = f n := by
  rfl

private def trafficOpSndFun (α ω : ℝ) (ψ : TrafficPhaseSpace) (n : ℕ) : ℂ :=
  (ω ^ 2 : ℂ) * ((if n = 0 then 0 else ψ.1 (n - 1)) - ψ.1 n) - (α : ℂ) * ψ.2 n

private lemma norm_trafficOpSndFun_le (α ω : ℝ) (ψ : TrafficPhaseSpace) (n : ℕ) :
    ‖trafficOpSndFun α ω ψ n‖ ≤ (2 * ω ^ 2 + |α|) * ‖ψ‖ := by
  have hq : ‖ψ.1‖ ≤ ‖ψ‖ := le_max_left _ _
  have hp : ‖ψ.2‖ ≤ ‖ψ‖ := le_max_right _ _
  have hprev : ‖if n = 0 then (0 : ℂ) else ψ.1 (n - 1)‖ ≤ ‖ψ.1‖ := by
    split_ifs
    · simp
    · exact lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.1 (n - 1)
  have hqn : ‖ψ.1 n‖ ≤ ‖ψ.1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.1 n
  have hpn : ‖ψ.2 n‖ ≤ ‖ψ.2‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.2 n
  have hωnorm : ‖(ω ^ 2 : ℂ)‖ = ω ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hαnorm : ‖(α : ℂ)‖ = |α| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖trafficOpSndFun α ω ψ n‖
      ≤ ‖(ω ^ 2 : ℂ) * ((if n = 0 then 0 else ψ.1 (n - 1)) - ψ.1 n)‖ +
          ‖(α : ℂ) * ψ.2 n‖ := norm_sub_le _ _
    _ = ω ^ 2 * ‖(if n = 0 then 0 else ψ.1 (n - 1)) - ψ.1 n‖ + |α| * ‖ψ.2 n‖ := by
        rw [norm_mul, norm_mul, hωnorm, hαnorm]
    _ ≤ ω ^ 2 * (‖if n = 0 then (0 : ℂ) else ψ.1 (n - 1)‖ + ‖ψ.1 n‖) + |α| * ‖ψ.2 n‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ ω ^ 2 * (‖ψ.1‖ + ‖ψ.1‖) + |α| * ‖ψ.2‖ := by
        gcongr
    _ ≤ ω ^ 2 * (‖ψ‖ + ‖ψ‖) + |α| * ‖ψ‖ := by
        gcongr
    _ = (2 * ω ^ 2 + |α|) * ‖ψ‖ := by ring

private lemma bddAbove_trafficOpSndFun (α ω : ℝ) (ψ : TrafficPhaseSpace) :
    BddAbove (Set.range fun n ↦ ‖trafficOpSndFun α ω ψ n‖) := by
  refine ⟨(2 * ω ^ 2 + |α|) * ‖ψ‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact norm_trafficOpSndFun_le α ω ψ n

private def trafficOpLinear (α ω : ℝ) : TrafficPhaseSpace →ₗ[ℂ] TrafficPhaseSpace where
  toFun ψ := (ψ.2, trafficSeq_mk (trafficOpSndFun α ω ψ) (bddAbove_trafficOpSndFun α ω ψ))
  map_add' ψ₁ ψ₂ := by
    refine Prod.ext rfl ?_
    ext n
    simp only [trafficSeq_mk_apply, trafficOpSndFun, lp.coeFn_add, Pi.add_apply, Prod.fst_add,
      Prod.snd_add]
    split_ifs <;> ring
  map_smul' c ψ := by
    refine Prod.ext rfl ?_
    ext n
    simp only [trafficSeq_mk_apply, trafficOpSndFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> ring

/-- Bounded linear operator `A` on `TrafficPhaseSpace` given by
`A (q, p) = (p, (ω^2 (q_{k-1} - q_k) - α p_k)_{k ≥ 1})` with `q_0 = 0`. -/
noncomputable def trafficOp (α ω : ℝ) : TrafficPhaseSpace →L[ℂ] TrafficPhaseSpace :=
  (trafficOpLinear α ω).mkContinuous (max 1 (2 * ω ^ 2 + |α|)) fun ψ ↦ by
    have hC1 : (1 : ℝ) ≤ max 1 (2 * ω ^ 2 + |α|) := le_max_left _ _
    have hC2 : 2 * ω ^ 2 + |α| ≤ max 1 (2 * ω ^ 2 + |α|) := le_max_right _ _
    have hC0 : 0 ≤ max 1 (2 * ω ^ 2 + |α|) := le_trans zero_le_one hC1
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc
        ‖(trafficOpLinear α ω ψ).1‖ = ‖ψ.2‖ := rfl
        _ ≤ ‖ψ‖ := le_max_right _ _
        _ = 1 * ‖ψ‖ := (one_mul _).symm
        _ ≤ max 1 (2 * ω ^ 2 + |α|) * ‖ψ‖ := by gcongr
    · refine lp.norm_le_of_forall_le (mul_nonneg hC0 (norm_nonneg ψ)) fun n ↦ ?_
      calc
        ‖(trafficOpLinear α ω ψ).2 n‖ = ‖trafficOpSndFun α ω ψ n‖ := rfl
        _ ≤ (2 * ω ^ 2 + |α|) * ‖ψ‖ := norm_trafficOpSndFun_le α ω ψ n
        _ ≤ max 1 (2 * ω ^ 2 + |α|) * ‖ψ‖ := by gcongr

@[simp]
theorem trafficOp_apply_fst (α ω : ℝ) (ψ : TrafficPhaseSpace) :
    (trafficOp α ω ψ).1 = ψ.2 := by
  rfl

theorem trafficOp_apply_snd (α ω : ℝ) (ψ : TrafficPhaseSpace) (n : ℕ) :
    (trafficOp α ω ψ).2 n =
      (ω ^ 2 : ℂ) * ((if n = 0 then 0 else ψ.1 (n - 1)) - ψ.1 n) - (α : ℂ) * ψ.2 n := by
  rfl

@[simp]
theorem trafficOp_apply_snd_zero (α ω : ℝ) (ψ : TrafficPhaseSpace) :
    (trafficOp α ω ψ).2 0 = -((ω ^ 2 : ℂ) * ψ.1 0) - (α : ℂ) * ψ.2 0 := by
  rw [trafficOp_apply_snd]
  simp

@[simp]
theorem trafficOp_apply_snd_succ (α ω : ℝ) (ψ : TrafficPhaseSpace) (n : ℕ) :
    (trafficOp α ω ψ).2 (n + 1) =
      (ω ^ 2 : ℂ) * (ψ.1 n - ψ.1 (n + 1)) - (α : ℂ) * ψ.2 (n + 1) := by
  rw [trafficOp_apply_snd]
  simp

/-! ### Explicit Resolvent Formula (Lemma 5) -/

/-- Scalar transfer ratio `φ(z) = ω^2 / (z^2 + α z + ω^2)` appearing in the resolvent
recurrence. -/
noncomputable def resolventPhi (α ω : ℝ) (z : ℂ) : ℂ :=
  (ω ^ 2 : ℂ) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))

theorem resolventPhi_def (α ω : ℝ) (z : ℂ) :
    resolventPhi α ω z = (ω ^ 2 : ℂ) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) := by
  rfl

/-- Coordinate forcing term `l_k(z) = -((α + z) q_k + p_k) / (z^2 + α z + ω^2)` in the
resolvent recurrence (`0`-based index `n` represents particle `k = n + 1`). -/
noncomputable def resolventTerm (α ω : ℝ) (z : ℂ) (ψ : TrafficPhaseSpace) (n : ℕ) : ℂ :=
  -(((α : ℂ) + z) * ψ.1 n + ψ.2 n) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))

theorem resolventTerm_def (α ω : ℝ) (z : ℂ) (ψ : TrafficPhaseSpace) (n : ℕ) :
    resolventTerm α ω z ψ n =
      -(((α : ℂ) + z) * ψ.1 n + ψ.2 n) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) := by
  rfl

private lemma sum_geom_conv_succ (φ : ℂ) (f : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), φ ^ j * f (m + 1 - j) =
      φ * (∑ j ∈ Finset.range (m + 1), φ ^ j * f (m - j)) + f (m + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma charPoly_eq_zero_constraint (α ω : ℝ) (z : ℂ) (ψ' : TrafficPhaseSpace) :
    let ψ := (trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) ψ'
    ((α : ℂ) + z) * ψ.1 0 + ψ.2 0 = -(z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * ψ'.1 0 := by
  intro ψ
  have h1 : ψ.1 0 = ψ'.2 0 - z * ψ'.1 0 := by
    simp only [ψ, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, trafficOp_apply_fst, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  have h2 : ψ.2 0 = -((ω ^ 2 : ℂ) * ψ'.1 0) - (α : ℂ) * ψ'.2 0 - z * ψ'.2 0 := by
    simp only [ψ, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.snd_sub,
      Prod.smul_snd, trafficOp_apply_snd_zero, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
  ring

private lemma algebraMap_sub_eq_neg (α ω : ℝ) (z : ℂ) :
    algebraMap ℂ (TrafficPhaseSpace →L[ℂ] TrafficPhaseSpace) z - trafficOp α ω =
      -(trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) := by
  rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  rfl

/-- Every root of `z^2 + α z + ω^2 = 0` belongs to `spectrum ℂ (trafficOp α ω)` because
`A - z E` fails to be surjective onto the first velocity coordinate. -/
theorem charPoly_root_mem_spectrum {α ω : ℝ} {z : ℂ}
    (hz : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0) :
    z ∈ spectrum ℂ (trafficOp α ω) := by
  rw [spectrum.mem_iff, algebraMap_sub_eq_neg, IsUnit.neg_iff,
    ContinuousLinearMap.isUnit_iff_bijective]
  intro hbij
  let target : TrafficPhaseSpace := (0, lp.single ⊤ 0 (1 : ℂ))
  obtain ⟨ψ', hψ'⟩ := hbij.2 target
  have hc := charPoly_eq_zero_constraint α ω z ψ'
  dsimp only at hc
  rw [hψ', hz] at hc
  simp [target] at hc

/-- Explicit resolvent recurrence: if `(A - z E) ψ' = ψ` and `z^2 + α z + ω^2 ≠ 0`, then `ψ'`
is given coordinatewise by the geometric convolution
`q'_{n+1} = ∑_{j=0}^n φ(z)^j l_{n+1-j}(z)` and `p'_{n+1} = q_{n+1} + z q'_{n+1}`. -/
theorem lemma_resolvent {α ω : ℝ} {z : ℂ} {ψ ψ' : TrafficPhaseSpace}
    (hP : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) ≠ 0)
    (heq : (trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) ψ' = ψ) (n : ℕ) :
    ψ'.1 n =
      ∑ j ∈ Finset.range (n + 1), resolventPhi α ω z ^ j * resolventTerm α ω z ψ (n - j) ∧
    ψ'.2 n = ψ.1 n + z * ψ'.1 n := by
  have hp : ∀ k : ℕ, ψ'.2 k = ψ.1 k + z * ψ'.1 k := by
    intro k
    have hk : ((trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) ψ').1 k =
        ψ.1 k := congrArg (fun x : TrafficPhaseSpace ↦ x.1 k) heq
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, trafficOp_apply_fst, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hk
    linear_combination hk
  have hq : ∀ k : ℕ, ψ'.1 k =
      ∑ j ∈ Finset.range (k + 1), resolventPhi α ω z ^ j * resolventTerm α ω z ψ (k - j) := by
    intro k
    induction k with
    | zero =>
      have hc := charPoly_eq_zero_constraint α ω z ψ'
      dsimp only at hc
      rw [heq] at hc
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
        Nat.sub_zero, resolventTerm_def]
      refine mul_left_cancel₀ hP ?_
      rw [mul_div_cancel₀ _ hP]
      linear_combination hc
    | succ m ih =>
      have hk : ((trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) ψ').2 (m + 1) =
          ψ.2 (m + 1) := congrArg (fun x : TrafficPhaseSpace ↦ x.2 (m + 1)) heq
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.snd_sub,
        Prod.smul_snd, trafficOp_apply_snd_succ, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hk
      rw [hp (m + 1)] at hk
      have hstep : ψ'.1 (m + 1) =
          resolventPhi α ω z * ψ'.1 m + resolventTerm α ω z ψ (m + 1) := by
        rw [resolventPhi_def, resolventTerm_def]
        refine mul_left_cancel₀ hP ?_
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hP, mul_div_cancel₀ _ hP]
        linear_combination -hk
      rw [hstep, ih, ← sum_geom_conv_succ]
  exact ⟨hq n, hp n⟩

/-- Resolvent operator evaluation: for every `z ∉ spectrum ℂ (trafficOp α ω)`,
`ψ' = -(resolvent (trafficOp α ω) z) ψ = (A - z E)^{-1} ψ` satisfies the explicit geometric
convolution formulas for every coordinate `n : ℕ`. -/
theorem lemma_resolvent_apply {α ω : ℝ} {z : ℂ} (hz : z ∉ spectrum ℂ (trafficOp α ω))
    (ψ : TrafficPhaseSpace) (n : ℕ) :
    let ψ' := -(resolvent (trafficOp α ω) z) ψ
    ψ'.1 n =
      ∑ j ∈ Finset.range (n + 1), resolventPhi α ω z ^ j * resolventTerm α ω z ψ (n - j) ∧
    ψ'.2 n = ψ.1 n + z * ψ'.1 n := by
  have hP : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) ≠ 0 :=
    fun h0 ↦ hz (charPoly_root_mem_spectrum h0)
  have hunit : IsUnit (algebraMap ℂ (TrafficPhaseSpace →L[ℂ] TrafficPhaseSpace) z -
      trafficOp α ω) := by
    rwa [spectrum.mem_iff, not_not] at hz
  have hres : z ∈ resolventSet ℂ (trafficOp α ω) := spectrum.mem_resolventSet_iff.mpr hunit
  have hmul : (trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) *
      (-resolvent (trafficOp α ω) z) = 1 := by
    rw [spectrum.resolvent_eq hres]
    have hu : (hunit.unit : TrafficPhaseSpace →L[ℂ] TrafficPhaseSpace) =
        -(trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) := by
      rw [IsUnit.unit_spec, algebraMap_sub_eq_neg]
    calc
      (trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) *
          (-↑hunit.unit⁻¹)
        = (-(trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace)) *
            ↑hunit.unit⁻¹ := by rw [mul_neg, neg_mul]
      _ = ↑hunit.unit * ↑hunit.unit⁻¹ := by rw [← hu]
      _ = 1 := by exact_mod_cast hunit.unit.mul_inv
  have heq : (trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace)
      (-(resolvent (trafficOp α ω) z) ψ) = ψ := by
    have h1 := congrArg (fun T : TrafficPhaseSpace →L[ℂ] TrafficPhaseSpace ↦ T ψ) hmul
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, neg_apply,
      one_apply_eq_self] using h1
  exact lemma_resolvent hP heq n

private lemma resolvent_bounded_inverse_exists {α ω : ℝ} {z : ℂ}
    (hP : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) ≠ 0) (hφ : ‖resolventPhi α ω z‖ < 1)
    (ψ : TrafficPhaseSpace) :
    ∃ ψ' : TrafficPhaseSpace,
      (trafficOp α ω - z • ContinuousLinearMap.id ℂ TrafficPhaseSpace) ψ' = ψ := by
  let P : ℂ := z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)
  let r : ℝ := ‖resolventPhi α ω z‖
  let C : ℝ := (‖(α : ℂ) + z‖ + 1) * ‖ψ‖ / ‖P‖
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hCnonneg : 0 ≤ C := by positivity
  have hr0 : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 - r := sub_pos.mpr hφ
  have hl_bound : ∀ m : ℕ, ‖resolventTerm α ω z ψ m‖ ≤ C := by
    intro m
    have hq : ‖ψ.1 m‖ ≤ ‖ψ‖ :=
      le_trans (lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.1 m) (le_max_left _ _)
    have hp : ‖ψ.2 m‖ ≤ ‖ψ‖ :=
      le_trans (lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.2 m) (le_max_right _ _)
    rw [resolventTerm_def, norm_div, norm_neg]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hPpos)
    calc
      ‖((α : ℂ) + z) * ψ.1 m + ψ.2 m‖
        ≤ ‖((α : ℂ) + z) * ψ.1 m‖ + ‖ψ.2 m‖ := norm_add_le _ _
      _ = ‖(α : ℂ) + z‖ * ‖ψ.1 m‖ + ‖ψ.2 m‖ := by rw [norm_mul]
      _ ≤ ‖(α : ℂ) + z‖ * ‖ψ‖ + ‖ψ‖ := by gcongr
      _ = (‖(α : ℂ) + z‖ + 1) * ‖ψ‖ := by ring
  let qFun : ℕ → ℂ := fun n ↦
    ∑ j ∈ Finset.range (n + 1), resolventPhi α ω z ^ j * resolventTerm α ω z ψ (n - j)
  have hq_bound : ∀ n : ℕ, ‖qFun n‖ ≤ C / (1 - r) := by
    intro n
    have hgeom : ∑ j ∈ Finset.range (n + 1), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hφ)]
      have hrew : (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt h1r)
      have hrpow : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
      linarith
    calc
      ‖qFun n‖
        ≤ ∑ j ∈ Finset.range (n + 1),
            ‖resolventPhi α ω z ^ j * resolventTerm α ω z ψ (n - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), r ^ j * C := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (hl_bound (n - j)) (pow_nonneg hr0 j)
      _ = (∑ j ∈ Finset.range (n + 1), r ^ j) * C := (Finset.sum_mul ..).symm
      _ ≤ (1 / (1 - r)) * C := mul_le_mul_of_nonneg_right hgeom hCnonneg
      _ = C / (1 - r) := by ring
  have hq_bdd : BddAbove (Set.range fun n ↦ ‖qFun n‖) := by
    refine ⟨C / (1 - r), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hq_bound n
  let pFun : ℕ → ℂ := fun n ↦ ψ.1 n + z * qFun n
  have hp_bdd : BddAbove (Set.range fun n ↦ ‖pFun n‖) := by
    refine ⟨‖ψ‖ + ‖z‖ * (C / (1 - r)), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hψ1 : ‖ψ.1 n‖ ≤ ‖ψ‖ :=
      le_trans (lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.1 n) (le_max_left _ _)
    calc
      ‖ψ.1 n + z * qFun n‖ ≤ ‖ψ.1 n‖ + ‖z * qFun n‖ := norm_add_le _ _
      _ = ‖ψ.1 n‖ + ‖z‖ * ‖qFun n‖ := by rw [norm_mul]
      _ ≤ ‖ψ‖ + ‖z‖ * (C / (1 - r)) := by gcongr; exact hq_bound n
  let ψ' : TrafficPhaseSpace := (trafficSeq_mk qFun hq_bdd, trafficSeq_mk pFun hp_bdd)
  refine ⟨ψ', Prod.ext ?_ ?_⟩
  · ext n
    simp only [ψ', sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
      Prod.smul_fst, trafficOp_apply_fst, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, trafficSeq_mk_apply, pFun]
    ring
  · ext n
    cases n with
    | zero =>
      simp only [ψ', sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.snd_sub,
        Prod.smul_snd, trafficOp_apply_snd_zero, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, trafficSeq_mk_apply, pFun]
      have hPq0 : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * qFun 0 =
          -(((α : ℂ) + z) * ψ.1 0 + ψ.2 0) := by
        have hq0 : qFun 0 = resolventTerm α ω z ψ 0 := by simp [qFun]
        rw [hq0, resolventTerm_def, mul_div_cancel₀ _ hP]
      linear_combination -hPq0
    | succ m =>
      simp only [ψ', sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.snd_sub,
        Prod.smul_snd, trafficOp_apply_snd_succ, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, trafficSeq_mk_apply, pFun]
      have hPqsucc : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * qFun (m + 1) =
          (ω ^ 2 : ℂ) * qFun m + -(((α : ℂ) + z) * ψ.1 (m + 1) + ψ.2 (m + 1)) := by
        have hqsucc : qFun (m + 1) =
            resolventPhi α ω z * qFun m + resolventTerm α ω z ψ (m + 1) :=
          sum_geom_conv_succ _ _ m
        rw [hqsucc, resolventPhi_def, resolventTerm_def, mul_add, ← mul_assoc,
          mul_div_cancel₀ _ hP, mul_div_cancel₀ _ hP]
      linear_combination -hPqsucc

/-- Whenever `z^2 + α z + ω^2 ≠ 0` and `‖resolventPhi α ω z‖ < 1`, the point `z` lies in the
resolvent set of `trafficOp α ω`. -/
theorem not_mem_spectrum_of_norm_resolventPhi_lt_one {α ω : ℝ} {z : ℂ}
    (hP : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) ≠ 0) (hφ : ‖resolventPhi α ω z‖ < 1) :
    z ∉ spectrum ℂ (trafficOp α ω) := by
  rw [spectrum.mem_iff, algebraMap_sub_eq_neg, IsUnit.neg_iff,
    ContinuousLinearMap.isUnit_iff_bijective, not_not]
  refine ⟨?_, resolvent_bounded_inverse_exists hP hφ⟩
  intro ψ₁ ψ₂ h12
  have h1 := lemma_resolvent (ψ' := ψ₁) hP rfl
  have h2 := lemma_resolvent (ψ' := ψ₂) hP h12.symm
  refine Prod.ext (lp.ext (funext fun n ↦ ?_)) (lp.ext (funext fun n ↦ ?_))
  · rw [(h1 n).1, (h2 n).1]
  · rw [(h1 n).2, (h2 n).2, (h1 n).1, (h2 n).1]

/-! ### Spectrum Characterization (Theorem 9) -/

private lemma mem_spectrum_of_one_lt_norm_resolventPhi {α ω : ℝ} {z : ℂ}
    (hP : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) ≠ 0) (hφ : 1 < ‖resolventPhi α ω z‖) :
    z ∈ spectrum ℂ (trafficOp α ω) := by
  by_contra hz
  let R : TrafficPhaseSpace →L[ℂ] TrafficPhaseSpace := -resolvent (trafficOp α ω) z
  let P : ℂ := z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)
  let φ : ℂ := resolventPhi α ω z
  have hφne1 : φ ≠ 1 := by
    intro h1
    have : ‖φ‖ = 1 := by rw [h1, norm_one]
    linarith
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hφ1pos : 0 < ‖φ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hφne1)
  have hbound : ∀ n : ℕ, ‖φ‖ ^ (n + 1) ≤ ‖R‖ * (‖φ - 1‖ * ‖P‖) + 1 := by
    intro n
    have hb : BddAbove (Set.range fun k : ℕ ↦ ‖if k ≤ n then (1 : ℂ) else 0‖) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      split_ifs <;> simp
    let pSeq : TrafficSeq := trafficSeq_mk (fun k ↦ if k ≤ n then (1 : ℂ) else 0) hb
    let ψn : TrafficPhaseSpace := (0, pSeq)
    have hψn_norm : ‖ψn‖ ≤ 1 := by
      rw [Prod.norm_def]
      refine max_le (by rw [norm_zero]; exact zero_le_one) ?_
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      change ‖if k ≤ n then (1 : ℂ) else 0‖ ≤ 1
      split_ifs <;> simp
    have hres := (lemma_resolvent_apply hz ψn n).1
    have hterm : ∀ j ∈ Finset.range (n + 1),
        resolventTerm α ω z ψn (n - j) = -(1 : ℂ) / P := by
      intro j _
      have hle : n - j ≤ n := Nat.sub_le n j
      simp [resolventTerm_def, ψn, pSeq, hle, P]
    have hval : (R ψn).1 n = ((φ ^ (n + 1) - 1) / (φ - 1)) * (-(1 : ℂ) / P) := by
      change (-(resolvent (trafficOp α ω) z) ψn).1 n = _
      rw [hres, Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj], ← Finset.sum_mul,
        geom_sum_eq hφne1]
    have hlow : (‖φ‖ ^ (n + 1) - 1) / (‖φ - 1‖ * ‖P‖) ≤ ‖(R ψn).1 n‖ := by
      rw [hval, norm_mul, norm_div, norm_div, norm_neg, norm_one]
      have hrew : ‖φ ^ (n + 1) - 1‖ / ‖φ - 1‖ * (1 / ‖P‖) =
          ‖φ ^ (n + 1) - 1‖ / (‖φ - 1‖ * ‖P‖) := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos hφ1pos hPpos))
      calc
        ‖φ‖ ^ (n + 1) - 1 = ‖φ ^ (n + 1)‖ - ‖(1 : ℂ)‖ := by rw [norm_pow, norm_one]
        _ ≤ ‖φ ^ (n + 1) - 1‖ := norm_sub_norm_le _ _
    have hup : ‖(R ψn).1 n‖ ≤ ‖R‖ := by
      calc
        ‖(R ψn).1 n‖ ≤ ‖(R ψn).1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ n
        _ ≤ ‖R ψn‖ := le_max_left _ _
        _ ≤ ‖R‖ * ‖ψn‖ := R.le_opNorm ψn
        _ ≤ ‖R‖ * 1 := mul_le_mul_of_nonneg_left hψn_norm (norm_nonneg R)
        _ = ‖R‖ := mul_one _
    have hcomb : (‖φ‖ ^ (n + 1) - 1) / (‖φ - 1‖ * ‖P‖) ≤ ‖R‖ := le_trans hlow hup
    have hmul := (div_le_iff₀ (mul_pos hφ1pos hPpos)).mp hcomb
    linarith
  have htend : Tendsto (fun n : ℕ ↦ ‖φ‖ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hφ
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (‖R‖ * (‖φ - 1‖ * ‖P‖) + 2)).exists
  have hstep : ‖φ‖ ^ n ≤ ‖φ‖ ^ (n + 1) := by
    rw [pow_succ]
    have hnn : 0 ≤ ‖φ‖ ^ n := pow_nonneg (norm_nonneg _) n
    nlinarith
  have hbn := hbound n
  linarith

private lemma boundary_mem_closure_lt {α ω : ℝ} (hω : ω ≠ 0) {z₀ : ℂ}
    (hz₀ : ‖z₀ ^ 2 + (α : ℂ) * z₀ + (ω ^ 2 : ℂ)‖ = ω ^ 2) :
    z₀ ∈ closure {w : ℂ | ‖w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)‖ < ω ^ 2} := by
  let P : ℂ → ℂ := fun w ↦ w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hd : 2 * z₀ + (α : ℂ) ≠ 0
  · let v : ℂ := -(P z₀ / (2 * z₀ + (α : ℂ)))
    have hPz₀_ne : P z₀ ≠ 0 := by
      intro h0
      have : ‖P z₀‖ = 0 := by rw [h0, norm_zero]
      linarith
    have hv_pos : 0 < ‖v‖ := by
      refine norm_pos_iff.mpr ?_
      simp [v, div_eq_zero_iff, hPz₀_ne, hd]
    have hv_eq : (2 * z₀ + (α : ℂ)) * v = -P z₀ := by
      simp only [v, mul_neg, mul_div_cancel₀ _ hd]
    let t : ℝ := min (1 / 2) (min (ε / (2 * ‖v‖)) (ω ^ 2 / (2 * ‖v‖ ^ 2)))
    have ht_pos : 0 < t := by
      refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ε / (2 * ‖v‖) := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_le3 : t ≤ ω ^ 2 / (2 * ‖v‖ ^ 2) := le_trans (min_le_right _ _) (min_le_right _ _)
    let w : ℂ := z₀ + (t : ℂ) * v
    refine ⟨w, ?_, ?_⟩
    · change ‖P w‖ < ω ^ 2
      have hPw : P w = ((1 - t : ℝ) : ℂ) * P z₀ + (t : ℂ) ^ 2 * v ^ 2 := by
        have htaylor : P w = P z₀ + (t : ℂ) * ((2 * z₀ + (α : ℂ)) * v) + (t : ℂ) ^ 2 * v ^ 2 := by
          simp only [P, w]
          ring
        rw [htaylor, hv_eq]
        push_cast
        ring
      rw [hPw]
      have h1t : 0 < 1 - t := by linarith
      have htv2 : t * ‖v‖ ^ 2 < ω ^ 2 := by
        have h1 : t * (2 * ‖v‖ ^ 2) ≤ ω ^ 2 :=
          (le_div_iff₀ (by positivity)).mp ht_le3
        nlinarith
      calc
        ‖((1 - t : ℝ) : ℂ) * P z₀ + (t : ℂ) ^ 2 * v ^ 2‖
          ≤ ‖((1 - t : ℝ) : ℂ) * P z₀‖ + ‖(t : ℂ) ^ 2 * v ^ 2‖ := norm_add_le _ _
        _ = (1 - t) * ω ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1t, hz₀,
              norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        _ = (1 - t) * ω ^ 2 + t * (t * ‖v‖ ^ 2) := by ring
        _ < (1 - t) * ω ^ 2 + t * ω ^ 2 := by nlinarith
        _ = ω ^ 2 := by ring
    · rw [dist_eq_norm]
      have hdiff : z₀ - w = -((t : ℂ) * v) := by simp [w]
      rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      have h1 : t * (2 * ‖v‖) ≤ ε := (le_div_iff₀ (by positivity)).mp ht_le2
      nlinarith
  · push Not at hd
    have hz₀_eq : z₀ = -(α : ℂ) / 2 := by
      linear_combination hd / 2
    let c : ℝ := ω ^ 2 - α ^ 2 / 4
    have hPz₀_eq : P z₀ = (c : ℂ) := by
      simp only [P, hz₀_eq, c, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      ring
    have habsc : |c| = ω ^ 2 := by
      change ‖P z₀‖ = ω ^ 2 at hz₀
      rw [hPz₀_eq, Complex.norm_real, Real.norm_eq_abs] at hz₀
      exact hz₀
    have hc_cases : c = ω ^ 2 ∨ c = -ω ^ 2 := (abs_eq (sq_nonneg ω)).mp habsc
    let t : ℝ := min (ε / 2) (|ω| / 2)
    have hωabs : 0 < |ω| := abs_pos.mpr hω
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht_sq : t ^ 2 < ω ^ 2 := by
      have ht_ω : t ≤ |ω| / 2 := min_le_right _ _
      have hsq1 : t ^ 2 ≤ (|ω| / 2) ^ 2 := by nlinarith
      have hsq2 : (|ω| / 2) ^ 2 = ω ^ 2 / 4 := by
        rw [div_pow, sq_abs]
        norm_num
      linarith
    rcases hc_cases with hc_pos | hc_neg
    · let w : ℂ := z₀ + (t : ℂ) * I
      refine ⟨w, ?_, ?_⟩
      · change ‖P w‖ < ω ^ 2
        have hPw : P w = ((ω ^ 2 - t ^ 2 : ℝ) : ℂ) := by
          have h1 : P w = P z₀ + (2 * z₀ + (α : ℂ)) * ((t : ℂ) * I) + ((t : ℂ) * I) ^ 2 := by
            simp only [P, w]
            ring
          rw [h1, hd, hPz₀_eq, hc_pos, zero_mul, add_zero, mul_pow, I_sq]
          push_cast
          ring
        rw [hPw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith
      · rw [dist_eq_norm]
        have hdiff : z₀ - w = -((t : ℂ) * I) := by simp [w]
        rw [hdiff, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht_pos]
        exact ht_eps
    · let w : ℂ := z₀ + (t : ℂ)
      refine ⟨w, ?_, ?_⟩
      · change ‖P w‖ < ω ^ 2
        have hPw : P w = ((-(ω ^ 2 - t ^ 2) : ℝ) : ℂ) := by
          have h1 : P w = P z₀ + (2 * z₀ + (α : ℂ)) * (t : ℂ) + (t : ℂ) ^ 2 := by
            simp only [P, w]
            ring
          rw [h1, hd, hPz₀_eq, hc_neg, zero_mul, add_zero]
          push_cast
          ring
        rw [hPw, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
        nlinarith
      · rw [dist_eq_norm]
        have hdiff : z₀ - w = -(t : ℂ) := by simp [w]
        rw [hdiff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact ht_eps

/-- Exact spectrum of the infinite-dimensional traffic operator: for all real parameters `α, ω`,
`spectrum ℂ (trafficOp α ω) = {z : ℂ | ‖z ^ 2 + α z + ω ^ 2‖ ≤ ω ^ 2}`. -/
theorem theorem_specTh (α ω : ℝ) :
    spectrum ℂ (trafficOp α ω) =
      {z : ℂ | ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ ≤ ω ^ 2} := by
  ext z
  simp only [mem_ofPred_eq]
  have hωnorm : ‖(ω ^ 2 : ℂ)‖ = ω ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · intro hz
    by_contra hgt
    push Not at hgt
    have hPpos : 0 < ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ :=
      lt_of_le_of_lt (sq_nonneg ω) hgt
    have hP : z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) ≠ 0 := norm_pos_iff.mp hPpos
    have hφ : ‖resolventPhi α ω z‖ < 1 := by
      rw [resolventPhi_def, norm_div, hωnorm]
      exact (div_lt_one hPpos).mpr hgt
    exact not_mem_spectrum_of_norm_resolventPhi_lt_one hP hφ hz
  · intro hle
    by_cases hω : ω = 0
    · subst hω
      have h0 : ‖z ^ 2 + (α : ℂ) * z + ((0 : ℝ) ^ 2 : ℂ)‖ = 0 :=
        le_antisymm (by simpa using hle) (norm_nonneg _)
      exact charPoly_root_mem_spectrum (norm_eq_zero.mp h0)
    · have hsub : {w : ℂ | ‖w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)‖ < ω ^ 2} ⊆
          spectrum ℂ (trafficOp α ω) := by
        intro w hw
        by_cases hP : w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ) = 0
        · exact charPoly_root_mem_spectrum hP
        · have hPpos : 0 < ‖w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)‖ := norm_pos_iff.mpr hP
          have hφ : 1 < ‖resolventPhi α ω w‖ := by
            rw [resolventPhi_def, norm_div, hωnorm]
            exact (one_lt_div hPpos).mpr hw
          exact mem_spectrum_of_one_lt_norm_resolventPhi hP hφ
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hsub hlt
      · have hcl : z ∈ closure {w : ℂ | ‖w ^ 2 + (α : ℂ) * w + (ω ^ 2 : ℂ)‖ < ω ^ 2} :=
          boundary_mem_closure_lt hω heq
        exact (spectrum.isClosed (trafficOp α ω)).closure_subset_iff.mpr hsub hcl

/-! ### Spectral Corollaries and Non-Dichotomy Remark -/

private lemma charPoly_norm_sq_sub (α ω : ℝ) (z : ℂ) :
    ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ ^ 2 - (ω ^ 2) ^ 2 =
      z.im ^ 4 + (2 * z.re ^ 2 + 2 * α * z.re + α ^ 2 - 2 * ω ^ 2) * z.im ^ 2 +
        z.re * (z.re + α) * (z.re ^ 2 + α * z.re + 2 * ω ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)).re =
      z.re ^ 2 - z.im ^ 2 + α * z.re + ω ^ 2 := by
    simp [sq]
  have him : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)).im =
      2 * z.re * z.im + α * z.im := by
    simp [sq]
    ring
  rw [hre, him]
  ring

private lemma mem_spectrum_iff_quartic {α ω : ℝ} {z : ℂ} :
    z ∈ spectrum ℂ (trafficOp α ω) ↔
      z.im ^ 4 + (2 * z.re ^ 2 + 2 * α * z.re + α ^ 2 - 2 * ω ^ 2) * z.im ^ 2 +
        z.re * (z.re + α) * (z.re ^ 2 + α * z.re + 2 * ω ^ 2) ≤ 0 := by
  rw [theorem_specTh, mem_ofPred_eq, ← charPoly_norm_sq_sub]
  constructor
  · intro h
    have hsq : ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ ^ 2 ≤ (ω ^ 2) ^ 2 := by
      nlinarith [norm_nonneg (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)), sq_nonneg ω]
    linarith
  · intro h
    nlinarith [norm_nonneg (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)), sq_nonneg ω]

/-- Left-half-plane spectral bound for `α ≥ √2 ω`: if `ω > 0` and `α ≥ √2 ω`, then every
spectral value `z ∈ spectrum ℂ (trafficOp α ω)` satisfies `z.re ≤ 0`, with equality iff
`z = 0`. -/
theorem specTh_cor_nonneg {α ω : ℝ} (hω : 0 < ω) (hα : √2 * ω ≤ α) {z : ℂ}
    (hz : z ∈ spectrum ℂ (trafficOp α ω)) :
    z.re ≤ 0 ∧ (z.re = 0 ↔ z = 0) := by
  have hq := mem_spectrum_iff_quartic.mp hz
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 * ω := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hω
  have hαpos : 0 < α := lt_of_lt_of_le h0 hα
  have hA0 : 0 ≤ α ^ 2 - 2 * ω ^ 2 := by
    have h1 : (√2 * ω) ^ 2 ≤ α ^ 2 := by nlinarith
    have h2 : (√2 * ω) ^ 2 = 2 * ω ^ 2 := by
      rw [mul_pow, hsqrt2]
    linarith
  have hre : z.re ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have ht1 : 0 ≤ z.im ^ 4 := by positivity
    have ht2 : 0 ≤ (2 * z.re ^ 2 + 2 * α * z.re + α ^ 2 - 2 * ω ^ 2) * z.im ^ 2 := by
      refine mul_nonneg ?_ (sq_nonneg _)
      nlinarith
    have ht3 : 0 < z.re * (z.re + α) * (z.re ^ 2 + α * z.re + 2 * ω ^ 2) := by
      have hf1 : 0 < z.re + α := by linarith
      have hf2 : 0 < z.re ^ 2 + α * z.re + 2 * ω ^ 2 := by nlinarith
      positivity
    linarith
  refine ⟨hre, ?_⟩
  constructor
  · intro h0
    rw [h0] at hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add, zero_mul] at hq
    have hb2 : 0 ≤ (α ^ 2 - 2 * ω ^ 2) * z.im ^ 2 := mul_nonneg hA0 (sq_nonneg _)
    have hb4 : z.im ^ 4 ≤ 0 := by linarith
    have him : z.im = 0 := by
      have hsq : (z.im ^ 2) ^ 2 ≤ 0 := by linarith
      have hsq0 : z.im ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (z.im ^ 2)]) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    exact Complex.ext h0 him
  · intro h0
    rw [h0, Complex.zero_re]

/-- Imaginary-axis membership under `0 ≤ α < √2 ω`: every `b * I` with
`|b| ≤ √(2 ω^2 - α^2)` belongs to `spectrum ℂ (trafficOp α ω)`. -/
theorem specTh_cor_imag_mem {α ω b : ℝ} (hα0 : 0 ≤ α) (hα : α < √2 * ω)
    (hb : |b| ≤ √(2 * ω ^ 2 - α ^ 2)) :
    (b : ℂ) * I ∈ spectrum ℂ (trafficOp α ω) := by
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 * ω ^ 2 - α ^ 2 := by
    have h1 : α ^ 2 < (√2 * ω) ^ 2 := by nlinarith
    have h2 : (√2 * ω) ^ 2 = 2 * ω ^ 2 := by rw [mul_pow, hsqrt2]
    linarith
  have hbsq : b ^ 2 ≤ 2 * ω ^ 2 - α ^ 2 := by
    have h1 : |b| ^ 2 ≤ (√(2 * ω ^ 2 - α ^ 2)) ^ 2 := by
      nlinarith [abs_nonneg b, Real.sqrt_nonneg (2 * ω ^ 2 - α ^ 2)]
    rw [sq_abs, Real.sq_sqrt (le_of_lt hpos)] at h1
    exact h1
  rw [mem_spectrum_iff_quartic]
  have hre : ((b : ℂ) * I).re = 0 := by simp
  have him : ((b : ℂ) * I).im = b := by simp
  rw [hre, him]
  nlinarith [sq_nonneg b]

/-- Open-interior imaginary-axis membership under `0 ≤ α < √2 ω`: every nonzero imaginary point
`b * I` with `|b| < √(2 ω^2 - α^2)` lies in `interior (spectrum ℂ (trafficOp α ω))`. -/
theorem specTh_cor_imag_mem_interior {α ω b : ℝ} (hα0 : 0 ≤ α) (hα : α < √2 * ω)
    (hb0 : b ≠ 0) (hb : |b| < √(2 * ω ^ 2 - α ^ 2)) :
    (b : ℂ) * I ∈ interior (spectrum ℂ (trafficOp α ω)) := by
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 * ω ^ 2 - α ^ 2 := by
    have h1 : α ^ 2 < (√2 * ω) ^ 2 := by nlinarith
    have h2 : (√2 * ω) ^ 2 = 2 * ω ^ 2 := by rw [mul_pow, hsqrt2]
    linarith
  have hbsq : b ^ 2 < 2 * ω ^ 2 - α ^ 2 := by
    have h1 : |b| ^ 2 < (√(2 * ω ^ 2 - α ^ 2)) ^ 2 := by
      nlinarith [abs_nonneg b, Real.sqrt_nonneg (2 * ω ^ 2 - α ^ 2)]
    rw [sq_abs, Real.sq_sqrt (le_of_lt hpos)] at h1
    exact h1
  let U : Set ℂ := {z : ℂ | ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ < ω ^ 2}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun z : ℂ ↦ ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖) := by
      fun_prop
    exact isOpen_lt hcont continuous_const
  have hU_sub : U ⊆ spectrum ℂ (trafficOp α ω) := by
    intro z hz
    rw [theorem_specTh]
    exact le_of_lt (show ‖z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)‖ < ω ^ 2 from hz)
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
  change ‖((b : ℂ) * I) ^ 2 + (α : ℂ) * ((b : ℂ) * I) + (ω ^ 2 : ℂ)‖ < ω ^ 2
  have hquart : ‖((b : ℂ) * I) ^ 2 + (α : ℂ) * ((b : ℂ) * I) + (ω ^ 2 : ℂ)‖ ^ 2 -
      (ω ^ 2) ^ 2 < 0 := by
    rw [charPoly_norm_sq_sub]
    have hre : ((b : ℂ) * I).re = 0 := by simp
    have him : ((b : ℂ) * I).im = b := by simp
    rw [hre, him]
    have hb2pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
    nlinarith
  nlinarith [norm_nonneg (((b : ℂ) * I) ^ 2 + (α : ℂ) * ((b : ℂ) * I) + (ω ^ 2 : ℂ)),
    sq_nonneg ω]

/-- Imaginary-axis spectral instability for `0 ≤ α < √2 ω`: `spectrum ℂ (trafficOp α ω)`
contains the non-degenerate imaginary-axis segment
`{b * I | b ∈ [-√(2 ω^2 - α^2), √(2 ω^2 - α^2)]}`, and every nonzero interior point of this
segment lies in `interior (spectrum ℂ (trafficOp α ω))`. -/
theorem specTh_cor_imag {α ω : ℝ} (hα0 : 0 ≤ α) (hα : α < √2 * ω) :
    0 < √(2 * ω ^ 2 - α ^ 2) ∧
    (fun b : ℝ ↦ (b : ℂ) * I) '' Icc (-√(2 * ω ^ 2 - α ^ 2)) (√(2 * ω ^ 2 - α ^ 2)) ⊆
      spectrum ℂ (trafficOp α ω) ∧
    (fun b : ℝ ↦ (b : ℂ) * I) '' (Ioo (-√(2 * ω ^ 2 - α ^ 2)) (√(2 * ω ^ 2 - α ^ 2)) \ {0}) ⊆
      interior (spectrum ℂ (trafficOp α ω)) := by
  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 * ω ^ 2 - α ^ 2 := by
    have h1 : α ^ 2 < (√2 * ω) ^ 2 := by nlinarith
    have h2 : (√2 * ω) ^ 2 = 2 * ω ^ 2 := by rw [mul_pow, hsqrt2]
    linarith
  refine ⟨Real.sqrt_pos.mpr hpos, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact specTh_cor_imag_mem hα0 hα (abs_le.mpr hb)
  · rintro _ ⟨b, ⟨hb, hb0⟩, rfl⟩
    exact specTh_cor_imag_mem_interior hα0 hα hb0 (abs_lt.mpr hb)

/-- Non-dichotomy remark: for every real pair `(α, ω)`, `0 ∈ spectrum ℂ (trafficOp α ω)`, so
the spectrum cannot be separated from the imaginary axis (the operator is not exponentially
dichotomic). -/
theorem remark_not_dichotomic (α ω : ℝ) :
    (0 : ℂ) ∈ spectrum ℂ (trafficOp α ω) := by
  rw [theorem_specTh]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Finite-Dimensional Truncation Spectrum (Remark 1) -/

/-- Complexified finite-dimensional phase space for the first `N` particles. -/
abbrev TrafficPhaseSpaceFin (N : ℕ) : Type :=
  (Fin N → ℂ) × (Fin N → ℂ)

theorem trafficPhaseSpaceFin_def (N : ℕ) :
    TrafficPhaseSpaceFin N = ((Fin N → ℂ) × (Fin N → ℂ)) := by
  rfl

private def trafficOpFinSndFun (N : ℕ) (α ω : ℝ) (ψ : TrafficPhaseSpaceFin N) (k : Fin N) : ℂ :=
  (ω ^ 2 : ℂ) * ((if h : k.1 = 0 then 0 else ψ.1 ⟨k.1 - 1, by omega⟩) - ψ.1 k) -
    (α : ℂ) * ψ.2 k

private def trafficOpFinLinear (N : ℕ) (α ω : ℝ) :
    TrafficPhaseSpaceFin N →ₗ[ℂ] TrafficPhaseSpaceFin N where
  toFun ψ := (ψ.2, trafficOpFinSndFun N α ω ψ)
  map_add' ψ₁ ψ₂ := by
    refine Prod.ext rfl ?_
    ext k
    simp only [trafficOpFinSndFun, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> ring
  map_smul' c ψ := by
    refine Prod.ext rfl ?_
    ext k
    simp only [trafficOpFinSndFun, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply]
    split_ifs <;> ring

/-- Finite-dimensional truncation of the traffic operator `A` acting on the first `N`
particles. -/
noncomputable def trafficOpFin (N : ℕ) (α ω : ℝ) :
    TrafficPhaseSpaceFin N →L[ℂ] TrafficPhaseSpaceFin N :=
  (trafficOpFinLinear N α ω).mkContinuous (max 1 (2 * ω ^ 2 + |α|)) fun ψ ↦ by
    have hC1 : (1 : ℝ) ≤ max 1 (2 * ω ^ 2 + |α|) := le_max_left _ _
    have hC2 : 2 * ω ^ 2 + |α| ≤ max 1 (2 * ω ^ 2 + |α|) := le_max_right _ _
    have hC0 : 0 ≤ max 1 (2 * ω ^ 2 + |α|) := le_trans zero_le_one hC1
    have hωnorm : ‖(ω ^ 2 : ℂ)‖ = ω ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hαnorm : ‖(α : ℂ)‖ = |α| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc
        ‖(trafficOpFinLinear N α ω ψ).1‖ = ‖ψ.2‖ := rfl
        _ ≤ ‖ψ‖ := le_max_right _ _
        _ = 1 * ‖ψ‖ := (one_mul _).symm
        _ ≤ max 1 (2 * ω ^ 2 + |α|) * ‖ψ‖ := by gcongr
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg ψ))).mpr fun k ↦ ?_
      have hq : ‖ψ.1‖ ≤ ‖ψ‖ := le_max_left _ _
      have hp : ‖ψ.2‖ ≤ ‖ψ‖ := le_max_right _ _
      have hprev : ‖if h : k.1 = 0 then (0 : ℂ) else ψ.1 ⟨k.1 - 1, by omega⟩‖ ≤ ‖ψ.1‖ := by
        split_ifs
        · simp
        · exact norm_le_pi_norm ψ.1 ⟨k.1 - 1, by omega⟩
      have hqk : ‖ψ.1 k‖ ≤ ‖ψ.1‖ := norm_le_pi_norm ψ.1 k
      have hpk : ‖ψ.2 k‖ ≤ ‖ψ.2‖ := norm_le_pi_norm ψ.2 k
      calc
        ‖trafficOpFinSndFun N α ω ψ k‖
          ≤ ‖(ω ^ 2 : ℂ) * ((if h : k.1 = 0 then 0 else ψ.1 ⟨k.1 - 1, by omega⟩) - ψ.1 k)‖ +
              ‖(α : ℂ) * ψ.2 k‖ := norm_sub_le _ _
        _ = ω ^ 2 * ‖(if h : k.1 = 0 then 0 else ψ.1 ⟨k.1 - 1, by omega⟩) - ψ.1 k‖ +
              |α| * ‖ψ.2 k‖ := by rw [norm_mul, norm_mul, hωnorm, hαnorm]
        _ ≤ ω ^ 2 * (‖if h : k.1 = 0 then (0 : ℂ) else ψ.1 ⟨k.1 - 1, by omega⟩‖ + ‖ψ.1 k‖) +
              |α| * ‖ψ.2 k‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ω ^ 2 * (‖ψ.1‖ + ‖ψ.1‖) + |α| * ‖ψ.2‖ := by gcongr
        _ ≤ ω ^ 2 * (‖ψ‖ + ‖ψ‖) + |α| * ‖ψ‖ := by gcongr
        _ = (2 * ω ^ 2 + |α|) * ‖ψ‖ := by ring
        _ ≤ max 1 (2 * ω ^ 2 + |α|) * ‖ψ‖ := by gcongr

@[simp]
theorem trafficOpFin_apply_fst (N : ℕ) (α ω : ℝ) (ψ : TrafficPhaseSpaceFin N) :
    (trafficOpFin N α ω ψ).1 = ψ.2 := by
  rfl

theorem trafficOpFin_apply_snd (N : ℕ) (α ω : ℝ) (ψ : TrafficPhaseSpaceFin N) (k : Fin N) :
    (trafficOpFin N α ω ψ).2 k =
      (ω ^ 2 : ℂ) * ((if h : k.1 = 0 then 0 else ψ.1 ⟨k.1 - 1, by omega⟩) - ψ.1 k) -
        (α : ℂ) * ψ.2 k := by
  rfl

private lemma algebraMap_sub_fin_eq_neg (N : ℕ) (α ω : ℝ) (z : ℂ) :
    algebraMap ℂ (TrafficPhaseSpaceFin N →L[ℂ] TrafficPhaseSpaceFin N) z -
        trafficOpFin N α ω =
      -(trafficOpFin N α ω - z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) := by
  rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  rfl

/-- Every spectral value of the `N`-particle truncation `trafficOpFin N α ω` is a root of the
characteristic polynomial `z^2 + α z + ω^2 = 0`. -/
theorem charPoly_eq_zero_of_mem_spectrum_trafficOpFin {N : ℕ} {α ω : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (trafficOpFin N α ω)) :
    z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0 := by
  by_contra hP
  refine hz ?_
  rw [spectrum.mem_resolventSet_iff, algebraMap_sub_fin_eq_neg, IsUnit.neg_iff,
    ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro ψ₁ ψ₂ h12
    let δ : TrafficPhaseSpaceFin N := ψ₁ - ψ₂
    have hδ : (trafficOpFin N α ω - z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) δ =
        0 := by
      rw [map_sub, h12, sub_self]
    have hzero : ∀ m : ℕ, (hm : m < N) → δ.1 ⟨m, hm⟩ = 0 ∧ δ.2 ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h1 : ((trafficOpFin N α ω -
            z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) δ).1 ⟨0, hm⟩ = 0 := by
          rw [hδ]; rfl
        have h2 : ((trafficOpFin N α ω -
            z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) δ).2 ⟨0, hm⟩ = 0 := by
          rw [hδ]; rfl
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, trafficOpFin_apply_fst,
          trafficOpFin_apply_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ↓reduceDIte] at h1 h2
        have hq : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * δ.1 ⟨0, hm⟩ = 0 := by
          linear_combination -((α : ℂ) + z) * h1 - h2
        have hq0 : δ.1 ⟨0, hm⟩ = 0 := (mul_eq_zero.mp hq).resolve_left hP
        have hp0 : δ.2 ⟨0, hm⟩ = 0 := by linear_combination h1 + z * hq0
        exact ⟨hq0, hp0⟩
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have h1 : ((trafficOpFin N α ω -
            z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) δ).1 ⟨m + 1, hm⟩ = 0 := by
          rw [hδ]; rfl
        have h2 : ((trafficOpFin N α ω -
            z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) δ).2 ⟨m + 1, hm⟩ = 0 := by
          rw [hδ]; rfl
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
          Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, trafficOpFin_apply_fst,
          trafficOpFin_apply_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
        rw [hprev.1] at h2
        have hq : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * δ.1 ⟨m + 1, hm⟩ = 0 := by
          linear_combination -((α : ℂ) + z) * h1 - h2
        have hq0 : δ.1 ⟨m + 1, hm⟩ = 0 := (mul_eq_zero.mp hq).resolve_left hP
        have hp0 : δ.2 ⟨m + 1, hm⟩ = 0 := by linear_combination h1 + z * hq0
        exact ⟨hq0, hp0⟩
    have hδ0 : δ = 0 := Prod.ext (funext fun k ↦ (hzero k.1 k.2).1)
      (funext fun k ↦ (hzero k.1 k.2).2)
    exact sub_eq_zero.mp hδ0
  · intro ψ
    let lFin : ℕ → ℂ := fun m ↦
      if hm : m < N then
        -(((α : ℂ) + z) * ψ.1 ⟨m, hm⟩ + ψ.2 ⟨m, hm⟩) / (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ))
      else 0
    let qFun : ℕ → ℂ := fun m ↦
      ∑ j ∈ Finset.range (m + 1), resolventPhi α ω z ^ j * lFin (m - j)
    let ψ' : TrafficPhaseSpaceFin N := (fun k ↦ qFun k.1, fun k ↦ ψ.1 k + z * qFun k.1)
    refine ⟨ψ', Prod.ext ?_ ?_⟩
    · ext k
      simp only [ψ', sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub,
        Prod.smul_fst, trafficOpFin_apply_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · ext k
      simp only [ψ', sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.snd_sub,
        Prod.smul_snd, trafficOpFin_apply_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceDIte]
        have hlt0 : 0 < N := by omega
        have hk_eq : k = ⟨0, hlt0⟩ := Fin.ext hk0
        rw [hk_eq]
        have hPq0 : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * qFun 0 =
            -(((α : ℂ) + z) * ψ.1 ⟨0, hlt0⟩ + ψ.2 ⟨0, hlt0⟩) := by
          have hq0 : qFun 0 = lFin 0 := by simp [qFun]
          rw [hq0]
          simp only [lFin, hlt0, ↓reduceDIte, mul_div_cancel₀ _ hP]
        linear_combination -hPq0
      · simp only [hk0, ↓reduceDIte]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hPqsucc : (z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * qFun k.1 =
            (ω ^ 2 : ℂ) * qFun (k.1 - 1) + -(((α : ℂ) + z) * ψ.1 k + ψ.2 k) := by
          have hqsucc : qFun k.1 = resolventPhi α ω z * qFun (k.1 - 1) + lFin k.1 := by
            rw [hm, Nat.succ_sub_one]
            exact sum_geom_conv_succ _ _ m
          rw [hqsucc, resolventPhi_def]
          simp only [lFin, k.2, ↓reduceDIte]
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hP, mul_div_cancel₀ _ hP]
        linear_combination -hPqsucc

/-- Exact spectrum of the finite-dimensional truncation `trafficOpFin N α ω` for `N ≥ 1`. -/
theorem spectrum_trafficOpFin {N : ℕ} (hN : 1 ≤ N) (α ω : ℝ) :
    spectrum ℂ (trafficOpFin N α ω) = {z : ℂ | z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ) = 0} := by
  ext z
  simp only [mem_ofPred_eq]
  refine ⟨charPoly_eq_zero_of_mem_spectrum_trafficOpFin, fun hz ↦ ?_⟩
  rw [spectrum.mem_iff, algebraMap_sub_fin_eq_neg, IsUnit.neg_iff,
    ContinuousLinearMap.isUnit_iff_bijective]
  intro hbij
  let idx0 : Fin N := ⟨0, by omega⟩
  let target : TrafficPhaseSpaceFin N := (0, Pi.single idx0 (1 : ℂ))
  obtain ⟨ψ', hψ'⟩ := hbij.2 target
  have h1 : ((trafficOpFin N α ω -
      z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) ψ').1 idx0 = 0 := by
    rw [hψ']; rfl
  have h2 : ((trafficOpFin N α ω -
      z • ContinuousLinearMap.id ℂ (TrafficPhaseSpaceFin N)) ψ').2 idx0 = 1 := by
    rw [hψ']; simp [target]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, trafficOpFin_apply_fst, trafficOpFin_apply_snd, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, idx0, ↓reduceDIte] at h1 h2
  have hc : (1 : ℂ) = -(z ^ 2 + (α : ℂ) * z + (ω ^ 2 : ℂ)) * ψ'.1 ⟨0, by omega⟩ := by
    linear_combination -((α : ℂ) + z) * h1 - h2
  rw [hz] at hc
  norm_num at hc

/-- Strict left-half-plane spectrum for finite-dimensional truncations: for every particle
count `N` and all `α > 0`, `ω > 0`, the spectrum of `trafficOpFin N α ω` lies strictly in the
open left half-plane `Re z < 0`. -/
theorem remark_finite_dim_spectrum {N : ℕ} {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) {z : ℂ}
    (hz : z ∈ spectrum ℂ (trafficOpFin N α ω)) :
    z.re < 0 := by
  have hroot := charPoly_eq_zero_of_mem_spectrum_trafficOpFin hz
  have hre : z.re ^ 2 - z.im ^ 2 + α * z.re + ω ^ 2 = 0 := by
    have h := congrArg Complex.re hroot
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, sq, zero_mul, sub_zero] at h
    linarith
  have him : z.im * (2 * z.re + α) = 0 := by
    have h := congrArg Complex.im hroot
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, sq, zero_mul, add_zero] at h
    linarith
  rcases mul_eq_zero.mp him with hb | ha
  · rw [hb] at hre
    have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
    by_contra hge
    push Not at hge
    nlinarith
  · linarith

end Papers.arxiv_1512_08185
