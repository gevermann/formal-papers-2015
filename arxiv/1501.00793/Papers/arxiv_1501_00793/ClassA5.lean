module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_00793.UnimodularFlowHelpers
public import Papers.arxiv_1501_00793.SolvableLieGroups4D

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quasi-Convergence of the Ricci Flow on Class A5 (`U1[2,1]`)

Formalization of Section 6 of Songbo Hou, *Quasi-convergence of the Ricci flow on locally
homogeneous closed 4-manifolds* (`arXiv:1501.00793v2`), proved in Lean with standard Lean axioms:

1. **Diagonalizing frames and Koszul Ricci curvature (Section 6.1)**: frame transitions
   `matLambdaA5 a2 a4 a5 a6` (`det = 1`) preserving `GroupA5` brackets, exact Koszul Ricci
   curvature, and Ricci flow ODEs `A' = B / D`, `B' = -B² / (A D)`, `C' = 0`, `D' = 3 + B / A`.
2. **Exact invariants, global smooth Ricci flow, and asymptotics**: conserved product
   `A(t) B(t) = λ₁ λ₂`, invariant `D(t) = λ₄ (A(t) / λ₁) exp(3 (A(t)² - λ₁²) / (2 λ₁ λ₂))`,
   forward existence on `(-δ, ∞)` (`A(t) → ∞`, `B(t) → 0⁺`, `C(t) = λ₃`, `D(t) → ∞`),
   uniqueness on `[0, ∞)` (`eq_ricciFlowWeightsA5_of_ode`), and lift to
   `TauCeti.Manifold.IsSmoothRicciFlowOn` on `GroupA5`.
3. **Lemma 6.1 and Theorem 6.1 (Sections 6.1–6.2)**: `[g]_α` and `[g]` are 2-parameter families
   characterized by `λ̄₁ λ̄₂ = λ₁ λ₂` and `λ̄₃ = λ₃`, proved via `Λ Λ'⁻¹ = A`, `ḡ_α = A ḡ_β Aᵀ`,
   and the 8-term Frobenius norm expansion.

## Main declarations

* Frames & curvature: `matLambdaA5`, `frameA5`, `bracket_frameA5`,
  `ricciOfForm_frameA5_diagBasisBilin`, `isRicciDiagonalInFrame_frameA5`,
  `isMetricFlowOn_frameA5_iff`.
* Flow & uniqueness: `flowRateA5`, `exists_ricciFlowWeightsA5`, `ricciFlowWeightsA5`,
  `ricciFlowMetricA5`, `isSmoothRicciFlowOn_ricciFlowMetricA5`, `eq_ricciFlowWeightsA5_of_ode`.
* Transitions & Theorem 6.1 / Lemma 6.1: `transMatA5`, `matLambdaA5_mul_inv_eq_transMatA5`,
  `gramMatrix_frameA5_transform`, `lieBilinDiffNormSq_frameA5_diffFrame`,
  `quasiConvergesTo_frameA5_iff`, `quasiConvergesTo_frameA5_sameFrame_iff`,
  `frameA5_sameFrame_two_param_family`.

Source: `main.tex`, Section 6 (`A5`, `U1[2,1]`, lines 453–548);
formalization notes: none.
-/

public noncomputable section
open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff Manifold Matrix Topology
namespace Papers.arxiv_1501_00793
/-! ### 1. Analytic Helpers for 1D ODE Trapping -/
section AnalyticHelpersA5

private theorem trap_upper_bound {f f' : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (ha : f a ≤ B)
    (hneg : ∀ t ∈ Ioo a b, B ≤ f t → f' t < 0) : f b ≤ B := by
  by_contra! hgt
  let S : Set ℝ := {s ∈ Icc a b | f s ≤ B}
  have hf_cont : ContinuousOn f (Icc a b) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hs₀_mem : sSup S ∈ S :=
    hS_closed.csSup_mem ⟨a, left_mem_Icc.mpr hab, ha⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hs₀_lt : sSup S < b := lt_of_le_of_ne hs₀_mem.1.2 fun h_eq ↦ by
    have hle := hs₀_mem.2; rw [h_eq] at hle; linarith
  have hIcc_sub : Icc (sSup S) b ⊆ Icc a b := Icc_subset_Icc hs₀_mem.1.1 le_rfl
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hs₀_lt
    (hf_cont.mono hIcc_sub) (fun t ht ↦ hf t (hIcc_sub (Ioo_subset_Icc_self ht)))
  have hc_ab : c ∈ Ioo a b := ⟨lt_of_le_of_lt hs₀_mem.1.1 hc.1, hc.2⟩
  have hfc_gt : B < f c := by
    by_contra! hle
    exact not_le.mpr hc.1 (le_csSup ⟨b, fun _ hs ↦ hs.1.2⟩ ⟨Ioo_subset_Icc_self hc_ab, hle⟩)
  have hslope_pos : 0 < (f b - f (sSup S)) / (b - sSup S) :=
    div_pos (by linarith [hs₀_mem.2]) (sub_pos.mpr hs₀_lt)
  linarith [hneg c hc_ab hfc_gt.le]

private theorem trap_lower_bound {f f' : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (ha : B ≤ f a)
    (hpos : ∀ t ∈ Ioo a b, f t ≤ B → 0 < f' t) : B ≤ f b := by
  have hup := trap_upper_bound (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (B := -B) hab
    (fun t ht ↦ (hf t ht).neg) (neg_le_neg ha)
    (fun t ht hle ↦ neg_lt_zero.mpr (hpos t ht (by linarith)))
  linarith

private theorem eventually_lt_of_deriv_le_neg_mul {f f' r r' : ℝ → ℝ} {T B c : ℝ}
    (hc : 0 < c) (hf : ∀ t ∈ Ici T, HasDerivAt f (f' t) t)
    (hr : ∀ t ∈ Ici T, HasDerivAt r (r' t) t) (hr_lim : Tendsto r atTop atTop)
    (hstep : ∀ t ∈ Ici T, B ≤ f t → f' t ≤ -c * r' t) :
    ∃ t₀ ∈ Ici T, f t₀ < B := by
  by_contra! hall
  obtain ⟨t₁, ht₁⟩ := (tendsto_atTop.mp hr_lim ((f T + c * r T - B) / c + 1)).exists_forall_of_atTop
  let t := max T t₁
  have htT : T ≤ t := le_max_left _ _
  let h : ℝ → ℝ := fun s ↦ f s + c * r s
  have hh_deriv : ∀ s ∈ Icc T t, HasDerivAt h (f' s + c * r' s) s := fun s hs ↦
    (hf s hs.1).add ((hr s hs.1).const_mul c)
  have hh_le : h t ≤ h T := by
    rcases eq_or_lt_of_le htT with h_eq | hlt
    · rw [h_eq]
    · obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ f' s + c * r' s) hlt
        (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hh_deriv s (Ioo_subset_Icc_self hs))
      have hderiv_nonpos : f' s + c * r' s ≤ 0 := by linarith [hstep s hs.1.le (hall s hs.1.le)]
      have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hderiv_nonpos)
      linarith
  have hmul : f T + c * r T - B + c ≤ c * r t := by
    have := (div_le_iff₀ hc).mp (by linarith [ht₁ t (le_max_right T t₁)] :
      (f T + c * r T - B) / c ≤ r t - 1)
    linarith
  have hft : B ≤ f t := hall t htT
  dsimp only [h] at hh_le; linarith

/-- Comparison/trapping lemma for `w(t) = ABar(t)^2 - A(t)^2` in Class A5: if
`w'(t) = 2 p (1 / DBar(t) - 1 / D(t))` where `DBar(t)/D(t) = (ABar(t)/A(t)) exp(c (w(t) - w_*))`
and `A(t) → ∞` with `(A^2)'(t) = 2 p / D(t)`, then `w(t) → w_*` as `t → ∞`. -/
private theorem tendsto_a5_sq_diff {A ABar D DBar : ℝ → ℝ} {p c wStar : ℝ}
    (hp : 0 < p) (hc : 0 < c)
    (hA_pos : ∀ t ∈ Ici (0 : ℝ), 0 < A t) (hABar_pos : ∀ t ∈ Ici (0 : ℝ), 0 < ABar t)
    (hD_pos : ∀ t ∈ Ici (0 : ℝ), 0 < D t) (hDBar_pos : ∀ t ∈ Ici (0 : ℝ), 0 < DBar t)
    (hA_lim : Tendsto A atTop atTop)
    (hD_ratio : ∀ t ∈ Ici (0 : ℝ),
      DBar t / D t = (ABar t / A t) * Real.exp (c * (ABar t ^ 2 - A t ^ 2 - wStar)))
    (hA2_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ A s ^ 2) (2 * p / D t) t)
    (hw_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ABar s ^ 2 - A s ^ 2) (2 * p * ((DBar t)⁻¹ - (D t)⁻¹)) t) :
    Tendsto (fun t ↦ ABar t ^ 2 - A t ^ 2) atTop (𝓝 wStar) := by
  let z : ℝ → ℝ := fun t ↦ ABar t ^ 2 - A t ^ 2 - wStar
  have hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt z (2 * p * ((DBar t)⁻¹ - (D t)⁻¹)) t := fun t ht ↦
    (hw_deriv t ht).sub_const wStar
  let M : ℝ := max (|z 0| + 1) (|wStar| + 1)
  have hz0_lt_M : |z 0| < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hwStar_lt_M : |wStar| < M := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hz_upper : ∀ t ∈ Ici (0 : ℝ), z t ≤ M := fun t ht ↦
    trap_upper_bound ht (fun s hs ↦ hz_deriv s hs.1) ((le_abs_self _).trans hz0_lt_M.le)
      fun s hs hge ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := hs.1.le
        have hw_pos : 0 < ABar s ^ 2 - A s ^ 2 := by
          have := (abs_lt.mp hwStar_lt_M).1; dsimp [z] at hge; linarith
        have hABar_gt : A s < ABar s := by nlinarith [hA_pos s hs0, hABar_pos s hs0]
        have hratio_gt : 1 < DBar s / D s := by
          rw [hD_ratio s hs0]
          have h1 : 1 < ABar s / A s := (one_lt_div (hA_pos s hs0)).mpr hABar_gt
          have hz_nonneg : 0 ≤ z s := by linarith [abs_nonneg wStar, hwStar_lt_M]
          have h2 : 1 ≤ Real.exp (c * z s) := Real.one_le_exp (mul_nonneg hc.le hz_nonneg)
          nlinarith
        have hinv_lt : (DBar s)⁻¹ < (D s)⁻¹ :=
          inv_strictAnti₀ (hD_pos s hs0) ((one_lt_div (hD_pos s hs0)).mp hratio_gt)
        nlinarith
  have hz_lower : ∀ t ∈ Ici (0 : ℝ), -M ≤ z t := fun t ht ↦
    trap_lower_bound ht (fun s hs ↦ hz_deriv s hs.1) (by linarith [(abs_lt.mp hz0_lt_M).1])
      fun s hs hle ↦ by
        have hs0 : s ∈ Ici (0 : ℝ) := hs.1.le
        have hw_neg : ABar s ^ 2 - A s ^ 2 < 0 := by
          have := (abs_lt.mp hwStar_lt_M).2; dsimp [z] at hle; linarith
        have hABar_lt : ABar s < A s := by nlinarith [hA_pos s hs0, hABar_pos s hs0]
        have hratio_lt : DBar s / D s < 1 := by
          rw [hD_ratio s hs0]
          have h1 : ABar s / A s < 1 := (div_lt_one (hA_pos s hs0)).mpr hABar_lt
          have hz_nonpos : z s ≤ 0 := by linarith [abs_nonneg wStar, hwStar_lt_M]
          have h2 : Real.exp (c * z s) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hc.le hz_nonpos)
          have h1_pos : 0 < ABar s / A s := div_pos (hABar_pos s hs0) (hA_pos s hs0)
          have h2_pos : 0 < Real.exp (c * z s) := Real.exp_pos _
          nlinarith
        have hinv_gt : (D s)⁻¹ < (DBar s)⁻¹ :=
          inv_strictAnti₀ (hDBar_pos s hs0) ((div_lt_one (hD_pos s hs0)).mp hratio_lt)
        nlinarith
  have hA2_lim : Tendsto (fun t ↦ A t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hA_lim
  have hsq_ratio : Tendsto (fun t ↦ (ABar t / A t) ^ 2) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B₀ : ℝ := M + |wStar|
    have hB₀ : 0 < B₀ := by positivity
    obtain ⟨T, hT⟩ := (tendsto_atTop.mp hA2_lim (B₀ / ε + 1)).exists_forall_of_atTop
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : t ∈ Ici (0 : ℝ) := le_trans (le_max_right _ _) ht
    have hAt : 0 < A t := hA_pos t ht0
    have hw_abs : |ABar t ^ 2 - A t ^ 2| ≤ B₀ := by
      have hz_abs : |z t| ≤ M := abs_le.mpr ⟨hz_lower t ht0, hz_upper t ht0⟩
      have hsub : ABar t ^ 2 - A t ^ 2 = z t + wStar := by dsimp [z]; ring
      rw [hsub]; linarith [abs_add_le (z t) wStar]
    rw [Real.dist_eq, show (ABar t / A t) ^ 2 - 1 = (ABar t ^ 2 - A t ^ 2) / A t ^ 2 by
      field_simp [hAt.ne'], abs_div, abs_of_pos (sq_pos_of_pos hAt),
      div_lt_iff₀ (sq_pos_of_pos hAt)]
    have hmul := (div_lt_iff₀ hε).mp (by linarith [hT t (le_trans (le_max_left _ _) ht)] :
      B₀ / ε < A t ^ 2)
    nlinarith
  have hA_ratio : Tendsto (fun t ↦ ABar t / A t) atTop (𝓝 1) := by
    have hsqrt := hsq_ratio.sqrt; rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Real.sqrt_sq (div_pos (hABar_pos t ht) (hA_pos t ht)).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := Real.exp (c * (ε / 4))
  have hη_gt : 1 < η := Real.one_lt_exp_iff.mpr (by positivity)
  have hη_inv_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη_gt
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hA_ratio (1 - η⁻¹) (by linarith)
  let T : ℝ := max T₁ 0
  have hA_bounds : ∀ t ∈ Ici T, η⁻¹ < ABar t / A t ∧ ABar t / A t < η := fun t ht ↦ by
    have hd := hT₁ t (le_trans (le_max_left _ _) ht); rw [Real.dist_eq, abs_lt] at hd
    have hη_ge : 2 - η⁻¹ ≤ η := by
      have hη0 : 0 < η := by linarith
      have hsq : 0 ≤ η⁻¹ * (η - 1) ^ 2 := mul_nonneg (inv_pos.mpr hη0).le (sq_nonneg _)
      have hid : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
      have h1 : η⁻¹ * (η - 1) ^ 2 = η - 2 + η⁻¹ := by
        calc η⁻¹ * (η - 1) ^ 2 = (η⁻¹ * η) * η - 2 * (η⁻¹ * η) + η⁻¹ := by ring
          _ = η - 2 + η⁻¹ := by rw [hid]; ring
      linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨T₂, hT₂_ge, hT₂_lt⟩ := eventually_lt_of_deriv_le_neg_mul
    (f := z) (f' := fun t ↦ 2 * p * ((DBar t)⁻¹ - (D t)⁻¹))
    (r := fun t ↦ A t ^ 2) (r' := fun t ↦ 2 * p / D t)
    (T := T) (B := ε / 2) (c := 1 - η⁻¹) (by linarith)
    (fun t ht ↦ hz_deriv t (le_trans (le_max_right _ _) ht))
    (fun t ht ↦ hA2_deriv t (le_trans (le_max_right _ _) ht))
    hA2_lim fun t ht hge ↦ by
      have ht0 : t ∈ Ici (0 : ℝ) := le_trans (le_max_right _ _) ht
      have hratio : η ≤ DBar t / D t := by
        rw [hD_ratio t ht0]
        have h1 : η⁻¹ ≤ ABar t / A t := (hA_bounds t ht).1.le
        have h2 : Real.exp (c * (ε / 2)) ≤ Real.exp (c * z t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hc.le)
        have hprod : η⁻¹ * Real.exp (c * (ε / 2)) = η := by
          dsimp only [η]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        have hpos1 : 0 < η⁻¹ := inv_pos.mpr (by linarith)
        have hpos2 : 0 < Real.exp (c * (ε / 2)) := Real.exp_pos _
        nlinarith
      have hinv_le : (DBar t)⁻¹ ≤ η⁻¹ * (D t)⁻¹ := by
        have h1 := inv_anti₀ (mul_pos (by linarith) (hD_pos t ht0))
          ((le_div_iff₀ (hD_pos t ht0)).mp hratio)
        rwa [mul_inv] at h1
      have h2pD : 0 < 2 * p / D t := div_pos (by positivity) (hD_pos t ht0)
      calc 2 * p * ((DBar t)⁻¹ - (D t)⁻¹) ≤ 2 * p * (η⁻¹ * (D t)⁻¹ - (D t)⁻¹) := by nlinarith
        _ = -(1 - η⁻¹) * (2 * p / D t) := by ring
  obtain ⟨T₃, hT₃_ge, hT₃_gt⟩ := eventually_lt_of_deriv_le_neg_mul
    (f := fun t ↦ -z t) (f' := fun t ↦ -(2 * p * ((DBar t)⁻¹ - (D t)⁻¹)))
    (r := fun t ↦ A t ^ 2) (r' := fun t ↦ 2 * p / D t)
    (T := T) (B := ε / 2) (c := η - 1) (by linarith)
    (fun t ht ↦ (hz_deriv t (le_trans (le_max_right _ _) ht)).neg)
    (fun t ht ↦ hA2_deriv t (le_trans (le_max_right _ _) ht))
    hA2_lim fun t ht hge ↦ by
      have ht0 : t ∈ Ici (0 : ℝ) := le_trans (le_max_right _ _) ht
      have hratio : DBar t / D t ≤ η⁻¹ := by
        rw [hD_ratio t ht0]
        have h1 : ABar t / A t ≤ η := (hA_bounds t ht).2.le
        have h2 : Real.exp (c * z t) ≤ Real.exp (c * (-(ε / 2))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc.le)
        have hprod : η * Real.exp (c * (-(ε / 2))) = η⁻¹ := by
          dsimp only [η]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        have hpos1 : 0 < ABar t / A t := div_pos (hABar_pos t ht0) (hA_pos t ht0)
        have hpos2 : 0 < Real.exp (c * z t) := Real.exp_pos _
        nlinarith
      have hinv_ge : η * (D t)⁻¹ ≤ (DBar t)⁻¹ := by
        have h1 := inv_anti₀ (hDBar_pos t ht0) ((div_le_iff₀ (hD_pos t ht0)).mp hratio)
        rwa [mul_inv, inv_inv] at h1
      have h2pD : 0 < 2 * p / D t := div_pos (by positivity) (hD_pos t ht0)
      calc -(2 * p * ((DBar t)⁻¹ - (D t)⁻¹)) ≤ -(2 * p * (η * (D t)⁻¹ - (D t)⁻¹)) := by nlinarith
        _ = -(η - 1) * (2 * p / D t) := by ring
  refine ⟨max T₂ T₃, fun t ht ↦ ?_⟩
  have hup : z t ≤ ε / 2 := trap_upper_bound (le_trans (le_max_left _ _) ht)
    (fun s hs ↦ hz_deriv s (le_trans (le_max_right _ _) (le_trans hT₂_ge hs.1))) hT₂_lt.le
    fun s hs hge ↦ by
      have hsT : s ∈ Ici T := le_trans hT₂_ge hs.1.le
      have hs0 : s ∈ Ici (0 : ℝ) := le_trans (le_max_right _ _) hsT
      have hratio : 1 < DBar s / D s := by
        rw [hD_ratio s hs0]
        have h1 : η⁻¹ < ABar s / A s := (hA_bounds s hsT).1
        have h2 : η ≤ Real.exp (c * z s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc.le)
        have hpos_eta : 0 < η := by linarith
        calc (1 : ℝ) = η⁻¹ * η := (inv_mul_cancel₀ hpos_eta.ne').symm
          _ < (ABar s / A s) * η := mul_lt_mul_of_pos_right h1 hpos_eta
          _ ≤ (ABar s / A s) * Real.exp (c * z s) :=
              mul_le_mul_of_nonneg_left h2 (div_pos (hABar_pos s hs0) (hA_pos s hs0)).le
      have hinv_lt : (DBar s)⁻¹ < (D s)⁻¹ :=
        inv_strictAnti₀ (hD_pos s hs0) ((one_lt_div (hD_pos s hs0)).mp hratio)
      nlinarith
  have hlo : -(ε / 2) ≤ z t := trap_lower_bound (le_trans (le_max_right _ _) ht)
    (fun s hs ↦ hz_deriv s (le_trans (le_max_right _ _) (le_trans hT₃_ge hs.1))) (by linarith)
    fun s hs hle ↦ by
      have hsT : s ∈ Ici T := le_trans hT₃_ge hs.1.le
      have hs0 : s ∈ Ici (0 : ℝ) := le_trans (le_max_right _ _) hsT
      have hratio : DBar s / D s < 1 := by
        rw [hD_ratio s hs0]
        have h1 : ABar s / A s < η := (hA_bounds s hsT).2
        have h2 : Real.exp (c * z s) ≤ η⁻¹ := by
          dsimp only [η]; rw [← Real.exp_neg]
          have hzs : z s ≤ -(ε / 4) := by linarith
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hpos_eta : 0 < η := by linarith
        calc (ABar s / A s) * Real.exp (c * z s) ≤ (ABar s / A s) * η⁻¹ :=
              mul_le_mul_of_nonneg_left h2 (div_pos (hABar_pos s hs0) (hA_pos s hs0)).le
          _ < η * η⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpos_eta)
          _ = 1 := mul_inv_cancel₀ hpos_eta.ne'
      have hinv_gt : (D s)⁻¹ < (DBar s)⁻¹ :=
        inv_strictAnti₀ (hDBar_pos s hs0) ((div_lt_one (hD_pos s hs0)).mp hratio)
      nlinarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end AnalyticHelpersA5

/-! ### 2. Class A5 (`U1[2,1]`, Section 6) -/

section ClassA5

/-- Transition matrix `Λ` diagonalizing initial metrics in class **A5** (`main.tex:488–493`). -/
@[expose] def matLambdaA5 (a2 a4 a5 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a2, 0, 0;
     0, 1,  0, 0;
     0, 0,  1, 0;
     a4, a5, a6, 1]

/-- Definitional unfolding of `matLambdaA5`. -/
theorem matLambdaA5_def (a2 a4 a5 a6 : ℝ) :
    matLambdaA5 a2 a4 a5 a6 =
      !![1, a2, 0, 0;
         0, 1,  0, 0;
         0, 0,  1, 0;
         a4, a5, a6, 1] := rfl

/-- Determinant of `matLambdaA5 a2 a4 a5 a6` equals `1`. -/
@[simp] theorem det_matLambdaA5 (a2 a4 a5 a6 : ℝ) : (matLambdaA5 a2 a4 a5 a6).det = 1 := by
  simp [matLambdaA5, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]

/-- Invertibility of `matLambdaA5 a2 a4 a5 a6`. -/
theorem isUnit_det_matLambdaA5 (a2 a4 a5 a6 : ℝ) : IsUnit (matLambdaA5 a2 a4 a5 a6).det := by
  rw [det_matLambdaA5]; exact isUnit_one

/-- Diagonalizing frame `α = (Y₁, Y₂, Y₃, Y₄)` on `GroupA5` obtained from `basisA5` by
`matLambdaA5 a2 a4 a5 a6`. -/
@[expose] def frameA5 (a2 a4 a5 a6 : ℝ) :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv GroupA5) :=
  frameTransform basisA5 (matLambdaA5 a2 a4 a5 a6) (isUnit_det_matLambdaA5 a2 a4 a5 a6)

/-- Definitional unfolding of `frameA5`. -/
theorem frameA5_def (a2 a4 a5 a6 : ℝ) :
    frameA5 a2 a4 a5 a6 =
      frameTransform basisA5 (matLambdaA5 a2 a4 a5 a6) (isUnit_det_matLambdaA5 a2 a4 a5 a6) := rfl

/-- Setting `(a₂, a₄, a₅, a₆) = (0, 0, 0, 0)` recovers the canonical basis `basisA5`. -/
@[simp] theorem frameA5_zero : frameA5 0 0 0 0 = basisA5 := by
  have h1 : matLambdaA5 0 0 0 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matLambdaA5]
  rw [frameA5_def]; simp [h1]

private def a5StructConstLocal : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 3, 0 => 1 / 2 | 3, 0, 0 => -(1 / 2)
  | 0, 3, 1 => 1     | 3, 0, 1 => -1
  | 1, 3, 1 => 1 / 2 | 3, 1, 1 => -(1 / 2)
  | 2, 3, 2 => -1    | 3, 2, 2 => 1
  | _, _, _ => 0

private theorem solvStructConst_matA5_eq (i j k : Fin 4) :
    solvStructConst matA5 i j k = a5StructConstLocal i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [solvStructConst_def, matA5_def, a5StructConstLocal]

/-- `frameA5 a2 a4 a5 a6` preserves the exact structure constants `solvStructConst matA5`. -/
theorem bracket_frameA5 (a2 a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA5 a2 a4 a5 a6 i, frameA5 a2 a4 a5 a6 j⁆ =
      ∑ k : Fin 4, solvStructConst matA5 i j k • frameA5 a2 a4 a5 a6 k := by
  rw [frameA5_def]
  change ⁅frameTransform (solvBasis4 matA5) (matLambdaA5 a2 a4 a5 a6)
      (isUnit_det_matLambdaA5 a2 a4 a5 a6) i,
    frameTransform (solvBasis4 matA5) (matLambdaA5 a2 a4 a5 a6)
      (isUnit_det_matLambdaA5 a2 a4 a5 a6) j⁆ =
    ∑ k : Fin 4, solvStructConst matA5 i j k •
      frameTransform (solvBasis4 matA5) (matLambdaA5 a2 a4 a5 a6)
        (isUnit_det_matLambdaA5 a2 a4 a5 a6) k
  refine frameTransform_lie_bracket (solvBasis4 matA5) (solvStructConst matA5)
    (bracket_solvBasis4 matA5) (matLambdaA5 a2 a4 a5 a6)
    (isUnit_det_matLambdaA5 a2 a4 a5 a6) (fun p q ↦ ?_) i j
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, matLambdaA5, add_lie, lie_add, smul_lie, lie_smul,
      bracket_solvBasis4, solvStructConst_matA5_eq, a5StructConstLocal]
  all_goals module

private theorem bracket_frameA5_local (a2 a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA5 a2 a4 a5 a6 i, frameA5 a2 a4 a5 a6 j⁆ =
      ∑ k : Fin 4, a5StructConstLocal i j k • frameA5 a2 a4 a5 a6 k := by
  simpa only [solvStructConst_matA5_eq] using bracket_frameA5 a2 a4 a5 a6 i j

private theorem weight4_two_a5 (A B C D : ℝ) : (![A, B, C, D] : Fin 4 → ℝ) 2 = C := rfl
private theorem weight4_three_a5 (A B C D : ℝ) : (![A, B, C, D] : Fin 4 → ℝ) 3 = D := rfl

private def ricciA5Val (A B D : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => -B / (2 * D)
  | 1, 1 => B ^ 2 / (2 * A * D)
  | 2, 2 => 0
  | 3, 3 => -(3 / 2 + B / (2 * A))
  | _, _ => 0

private def koszulA5 (A B C D : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 3, 0 => 1 / 2        | 0, 0, 3 => -A / (2 * D)
  | 0, 3, 1 => 1 / 2        | 3, 0, 1 => -(1 / 2)
  | 0, 1, 3 => -B / (2 * D) | 1, 0, 3 => -B / (2 * D)
  | 3, 1, 0 => B / (2 * A)  | 1, 3, 0 => B / (2 * A)
  | 1, 3, 1 => 1 / 2        | 1, 1, 3 => -B / (2 * D)
  | 2, 3, 2 => -1           | 2, 2, 3 => C / D
  | _, _, _ => 0

private theorem koszulChristoffel_a5 {A B C D : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hD : D ≠ 0) (i j k : Fin 4) :
    koszulChristoffel a5StructConstLocal ![A, B, C, D] i j k = koszulA5 A B C D i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, koszulChristoffel_def,
      a5StructConstLocal, koszulA5]
  all_goals field_simp [hA, hB, hC, hD]
  all_goals ring

private theorem ricciA5_of_sum (a2 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (a b : Fin 4)
    (hsum : ∑ m : Fin 4, ∑ p : Fin 4,
        (koszulA5 A B C D a b p * koszulA5 A B C D m p m -
          koszulA5 A B C D m b p * koszulA5 A B C D a p m -
          a5StructConstLocal m a p * koszulA5 A B C D p b m) = ricciA5Val A B D a b) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA5 a2 a4 a5 a6) ![A, B, C, D])
        (isInnerProductForm_diagBasisBilin (frameA5 a2 a4 a5 a6) hw)
        (frameA5 a2 a4 a5 a6 a) (frameA5 a2 a4 a5 a6 b) = ricciA5Val A B D a b := by
  intro hw
  rw [ricciOfForm_diagBasisBilin_apply (frameA5 a2 a4 a5 a6) a5StructConstLocal
    (bracket_frameA5_local a2 a4 a5 a6) hw]
  simpa only [koszulChristoffel_a5 hA.ne' hB.ne' hC.ne' hD.ne'] using hsum

private theorem ricciA5_sum_row0a {A B C D : ℝ} (_hA : A ≠ 0) (_hB : B ≠ 0) (_hD : D ≠ 0)
    (c : Bool) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA5 A B C D 0 (if c then 1 else 0) p * koszulA5 A B C D m p m -
        koszulA5 A B C D m (if c then 1 else 0) p * koszulA5 A B C D 0 p m -
        a5StructConstLocal m 0 p * koszulA5 A B C D p (if c then 1 else 0) m) =
      ricciA5Val A B D 0 (if c then 1 else 0) := by
  cases c <;> simp [Fin.sum_univ_four, koszulA5, a5StructConstLocal, ricciA5Val]
  all_goals field_simp [_hA, _hB, _hD]
  all_goals ring

private theorem ricciA5_sum_row0b {A B C D : ℝ} (c : Bool) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA5 A B C D 0 (if c then 3 else 2) p * koszulA5 A B C D m p m -
        koszulA5 A B C D m (if c then 3 else 2) p * koszulA5 A B C D 0 p m -
        a5StructConstLocal m 0 p * koszulA5 A B C D p (if c then 3 else 2) m) =
      ricciA5Val A B D 0 (if c then 3 else 2) := by
  cases c <;> simp [Fin.sum_univ_four, koszulA5, a5StructConstLocal, ricciA5Val]

private theorem ricciA5_sum_row1a {A B C D : ℝ} (_hA : A ≠ 0) (_hB : B ≠ 0) (_hD : D ≠ 0)
    (c : Bool) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA5 A B C D 1 (if c then 1 else 0) p * koszulA5 A B C D m p m -
        koszulA5 A B C D m (if c then 1 else 0) p * koszulA5 A B C D 1 p m -
        a5StructConstLocal m 1 p * koszulA5 A B C D p (if c then 1 else 0) m) =
      ricciA5Val A B D 1 (if c then 1 else 0) := by
  cases c <;> simp [Fin.sum_univ_four, koszulA5, a5StructConstLocal, ricciA5Val]
  all_goals field_simp [_hA, _hB, _hD]
  all_goals ring

private theorem ricciA5_sum_row1b {A B C D : ℝ} (c : Bool) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA5 A B C D 1 (if c then 3 else 2) p * koszulA5 A B C D m p m -
        koszulA5 A B C D m (if c then 3 else 2) p * koszulA5 A B C D 1 p m -
        a5StructConstLocal m 1 p * koszulA5 A B C D p (if c then 3 else 2) m) =
      ricciA5Val A B D 1 (if c then 3 else 2) := by
  cases c <;> simp [Fin.sum_univ_four, koszulA5, a5StructConstLocal, ricciA5Val]

private theorem ricciA5_sum_row2 {A B C D : ℝ} (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA5 A B C D 2 b p * koszulA5 A B C D m p m -
        koszulA5 A B C D m b p * koszulA5 A B C D 2 p m -
        a5StructConstLocal m 2 p * koszulA5 A B C D p b m) = ricciA5Val A B D 2 b := by
  fin_cases b <;> dsimp only <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      koszulA5, a5StructConstLocal, ricciA5Val]; ring

private theorem ricciA5_sum_row3 {A B C D : ℝ} (b : Fin 4) :
    ∑ m : Fin 4, ∑ p : Fin 4,
      (koszulA5 A B C D 3 b p * koszulA5 A B C D m p m -
        koszulA5 A B C D m b p * koszulA5 A B C D 3 p m -
        a5StructConstLocal m 3 p * koszulA5 A B C D p b m) = ricciA5Val A B D 3 b := by
  fin_cases b <;> dsimp only <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four,
      koszulA5, a5StructConstLocal, ricciA5Val]; ring

/-- Koszul Ricci curvature of `diagBasisBilin (frameA5 a2 a4 a5 a6) ![A, B, C, D]` in `frameA5`. -/
theorem ricciOfForm_frameA5_diagBasisBilin (a2 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (a b : Fin 4) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    LieAlgebra.ricciOfForm (diagBasisBilin (frameA5 a2 a4 a5 a6) ![A, B, C, D])
        (isInnerProductForm_diagBasisBilin (frameA5 a2 a4 a5 a6) hw)
        (frameA5 a2 a4 a5 a6 a) (frameA5 a2 a4 a5 a6 b) =
      match a, b with
      | 0, 0 => -B / (2 * D)
      | 1, 1 => B ^ 2 / (2 * A * D)
      | 2, 2 => 0
      | 3, 3 => -(3 / 2 + B / (2 * A))
      | _, _ => 0 := by
  intro hw
  change _ = ricciA5Val A B D a b
  refine ricciA5_of_sum a2 a4 a5 a6 hA hB hC hD a b ?_
  match a with
  | 0 => match b with
    | 0 => exact ricciA5_sum_row0a hA.ne' hB.ne' hD.ne' false
    | 1 => exact ricciA5_sum_row0a hA.ne' hB.ne' hD.ne' true
    | 2 => exact ricciA5_sum_row0b false
    | 3 => exact ricciA5_sum_row0b true
  | 1 => match b with
    | 0 => exact ricciA5_sum_row1a hA.ne' hB.ne' hD.ne' false
    | 1 => exact ricciA5_sum_row1a hA.ne' hB.ne' hD.ne' true
    | 2 => exact ricciA5_sum_row1b false
    | 3 => exact ricciA5_sum_row1b true
  | 2 => exact ricciA5_sum_row2 b
  | 3 => exact ricciA5_sum_row3 b

/-- Every diagonal form `diagBasisBilin (frameA5 a2 a4 a5 a6) ![A, B, C, D]` with positive weights
belongs to the Ricci-diagonal locus `𝒟_α` (`IsRicciDiagonalInFrame`). -/
theorem isRicciDiagonalInFrame_frameA5 (a2 a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    let hw : ∀ i : Fin 4, 0 < (![A, B, C, D] : Fin 4 → ℝ) i := by
      intro i; fin_cases i <;> assumption
    IsRicciDiagonalInFrame (frameA5 a2 a4 a5 a6)
      (diagBasisBilin (frameA5 a2 a4 a5 a6) ![A, B, C, D])
      (isInnerProductForm_diagBasisBilin (frameA5 a2 a4 a5 a6) hw) := by
  intro hw
  rw [isRicciDiagonalInFrame_diagBasisBilin_iff]
  intro i j hij
  rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD i j]
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Ricci flow ODE equivalence for class A5** (`main.tex:461–462`): a positive diagonal family
`t ↦ diagBasisBilin (frameA5 a2 a4 a5 a6) ![A t, B t, C t, D t]` satisfies the Lie-algebraic
Ricci flow equation on `s` if and only if
`A' = B / D`, `B' = -B² / (A D)`, `C' = 0`, `D' = 3 + B / A`. -/
theorem isMetricFlowOn_frameA5_iff (a2 a4 a5 a6 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hpos : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i := by
      intro t ht i; obtain ⟨hA, hB, hC, hD⟩ := hpos t ht; fin_cases i <;> assumption
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin (frameA5 a2 a4 a5 a6) ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin (frameA5 a2 a4 a5 a6) (hw t ht)) ↔
      ∀ t ∈ s,
        HasDerivAt A (B t / D t) t ∧
        HasDerivAt B (-B t ^ 2 / (A t * D t)) t ∧
        HasDerivAt C 0 t ∧
        HasDerivAt D (3 + B t / A t) t := by
  intro hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff _ _ _ hw]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hA, hB, hC, hD⟩ := hpos t ht
    obtain ⟨_, hdiag⟩ := h t ht
    have h0 := hdiag 0; have h1 := hdiag 1; have h2 := hdiag 2; have h3 := hdiag 3
    rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD 0 0] at h0
    rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD 1 1] at h1
    rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD 2 2] at h2
    rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD 3 3] at h3
    simp only [Fin.isValue] at h0 h1 h2 h3
    exact ⟨h0.congr_deriv (by ring), h1.congr_deriv (by ring),
      h2.congr_deriv (by ring), h3.congr_deriv (by ring)⟩
  · obtain ⟨hA, hB, hC, hD⟩ := hpos t ht
    obtain ⟨hdA, hdB, hdC, hdD⟩ := h t ht
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD i j]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [ricciOfForm_frameA5_diagBasisBilin a2 a4 a5 a6 hA hB hC hD i i]
      fin_cases i
      · exact hdA.congr_deriv (by simp only [Fin.zero_eta, Fin.isValue]; ring)
      · exact hdB.congr_deriv (by simp only [Fin.mk_one, Fin.isValue]; ring)
      · exact hdC.congr_deriv (by simp only [Fin.reduceFinMk, Fin.isValue]; ring)
      · exact hdD.congr_deriv (by simp only [Fin.reduceFinMk, Fin.isValue]; ring)

/-! #### 2.2 Exact Invariants, Global Smooth Ricci Flow, and Long-Time Behavior for Class A5 -/

/-- Autonomous scalar ODE rate `f(u) = (p λ₁ / (λ₄ u²)) exp(-3 (u² - λ₁²) / (2 p))` governing
`A'(t) = f(A(t))` in class **A5**, where `p = λ₁ λ₂`. -/
@[expose] def flowRateA5 (lam1 lam2 lam4 u : ℝ) : ℝ :=
  ((lam1 * lam2) * lam1 / (lam4 * u ^ 2)) *
    Real.exp (-3 * (u ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2)))

/-- Definitional unfolding of `flowRateA5`. -/
theorem flowRateA5_def (lam1 lam2 lam4 u : ℝ) :
    flowRateA5 lam1 lam2 lam4 u =
      ((lam1 * lam2) * lam1 / (lam4 * u ^ 2)) *
        Real.exp (-3 * (u ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2))) := rfl

private theorem flowRateA5_pos {lam1 lam2 lam4 u : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam4 : 0 < lam4) (hu : 0 < u) :
    0 < flowRateA5 lam1 lam2 lam4 u :=
  mul_pos (div_pos (by positivity) (by positivity)) (Real.exp_pos _)

private theorem div_eq_flowRateA5 {lam1 lam2 lam4 A B D : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam4 : 0 < lam4) (hA : 0 < A)
    (hAB : A * B = lam1 * lam2)
    (hD : D = lam4 * (A / lam1) * Real.exp (3 * (A ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2)))) :
    B / D = flowRateA5 lam1 lam2 lam4 A := by
  have hBt : B = (lam1 * lam2) / A := eq_div_of_mul_eq hA.ne' (mul_comm A B ▸ hAB)
  dsimp only [flowRateA5]; rw [hBt, hD]
  have hexp_ne : Real.exp (3 * (A ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2))) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hA.ne', hlam1.ne', hlam4.ne', hexp_ne]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem contDiffOn_flowRateA5 {lam1 lam2 lam4 : ℝ} (hlam4 : 0 < lam4) :
    ContDiffOn ℝ ∞ (flowRateA5 lam1 lam2 lam4) (Ioi 0) := by
  unfold flowRateA5
  exact ContDiffOn.mul
    (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2)) fun u hu ↦ by
      have : 0 < u := hu; positivity)
    (Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const)).div_const _))

private theorem tendsto_integral_inv_flowRateA5 {lam1 lam2 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam4 : 0 < lam4) :
    Tendsto (fun u ↦ ∫ s in lam1..u, (flowRateA5 lam1 lam2 lam4 s)⁻¹) atTop atTop := by
  let p : ℝ := lam1 * lam2
  have hp : 0 < p := mul_pos hlam1 hlam2
  let c₀ : ℝ := lam4 / (p * lam1)
  have hc₀ : 0 < c₀ := by positivity
  let u₁ : ℝ := max lam1 1
  have hcont : ContinuousOn (fun s ↦ (flowRateA5 lam1 lam2 lam4 s)⁻¹) (Ioi 0) :=
    ((contDiffOn_flowRateA5 hlam4).continuousOn).inv₀ fun s hs ↦
      (flowRateA5_pos hlam1 hlam2 hlam4 hs).ne'
  have hlower : ∀ s ≥ u₁, c₀ ≤ (flowRateA5 lam1 lam2 lam4 s)⁻¹ := fun s hs ↦ by
    have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
    have hslam : lam1 ≤ s := (le_max_left _ _).trans hs
    have hexp_ge : 1 ≤ Real.exp (3 * (s ^ 2 - lam1 ^ 2) / (2 * p)) :=
      Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (by positivity))
    have hsq_ge : 1 ≤ s ^ 2 := by nlinarith
    have hinv_eq : (flowRateA5 lam1 lam2 lam4 s)⁻¹ =
        c₀ * (s ^ 2 * Real.exp (3 * (s ^ 2 - lam1 ^ 2) / (2 * p))) := by
      simp only [flowRateA5, c₀, p, mul_inv, inv_div, ← Real.exp_neg]
      have hneg : -(-3 * (s ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2))) =
          3 * (s ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2)) := by ring
      rw [hneg]; ring
    rw [hinv_eq]
    nlinarith [show 1 ≤ s ^ 2 * Real.exp (3 * (s ^ 2 - lam1 ^ 2) / (2 * p)) by nlinarith]
  have hlin_lim : Tendsto (fun u ↦ (∫ s in lam1..u₁, (flowRateA5 lam1 lam2 lam4 s)⁻¹) +
      c₀ * (u - u₁)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((Filter.tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hc₀)
  refine tendsto_atTop_mono' atTop ?_ hlin_lim
  filter_upwards [eventually_ge_atTop u₁] with u hu
  have hIcc1 : uIcc lam1 u₁ ⊆ Ioi 0 := by
    rw [uIcc_of_le (le_max_left _ _)]; exact fun x hx ↦ hlam1.trans_le hx.1
  have hIcc2 : uIcc u₁ u ⊆ Ioi 0 := by
    rw [uIcc_of_le hu]; exact fun x hx ↦ (hlam1.trans_le (le_max_left _ _)).trans_le hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.mono hIcc1).intervalIntegrable (hcont.mono hIcc2).intervalIntegrable,
    add_le_add_iff_left]
  have hmono := intervalIntegral.integral_mono_on hu
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hcont.mono hIcc2).intervalIntegrable fun s hs ↦ hlower s hs.1
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono

/-- **Global forward existence, invariants, and long-time asymptotics for class A5**
(`main.tex:461–467`). -/
theorem exists_ricciFlowWeightsA5 {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    ∃ δ > 0, ∃ A B C D : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) ∧
      (A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4) ∧
      (ContDiffOn ℝ ∞ A (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ B (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ C (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ D (Ioi (-δ))) ∧
      (∀ t ∈ Ioi (-δ),
        HasDerivAt A (B t / D t) t ∧
        HasDerivAt B (-B t ^ 2 / (A t * D t)) t ∧
        HasDerivAt C 0 t ∧
        HasDerivAt D (3 + B t / A t) t) ∧
      (∀ t ∈ Ioi (-δ), A t * B t = lam1 * lam2) ∧
      (∀ t ∈ Ioi (-δ), C t = lam3) ∧
      (∀ t ∈ Ioi (-δ),
        D t = lam4 * (A t / lam1) *
          Real.exp (3 * (A t ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2)))) ∧
      (Tendsto A atTop atTop ∧ Tendsto B atTop (𝓝 0) ∧ Tendsto D atTop atTop) := by
  obtain ⟨δ, hδ, A, hA_pos, hA0, hA_smooth, hA_deriv, _, hA_lim, _⟩ :=
    exists_contDiffOn_ode_of_pos_rate hlam1 (contDiffOn_flowRateA5 hlam4)
      (fun u hu ↦ flowRateA5_pos hlam1 hlam2 hlam4 hu)
      (tendsto_integral_inv_flowRateA5 hlam1 hlam2 hlam4)
  let p : ℝ := lam1 * lam2
  have hp : 0 < p := mul_pos hlam1 hlam2
  let B : ℝ → ℝ := fun t ↦ p / A t
  let C : ℝ → ℝ := fun _ ↦ lam3
  let D : ℝ → ℝ := fun t ↦
    lam4 * (A t / lam1) * Real.exp (3 * (A t ^ 2 - lam1 ^ 2) / (2 * p))
  have hpos : ∀ t ∈ Ioi (-δ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t := fun t ht ↦
    ⟨hA_pos t ht, div_pos hp (hA_pos t ht), hlam3,
      mul_pos (mul_pos hlam4 (div_pos (hA_pos t ht) hlam1)) (Real.exp_pos _)⟩
  have hAB : ∀ t ∈ Ioi (-δ), A t * B t = lam1 * lam2 :=
    fun t ht ↦ mul_div_cancel₀ p (hA_pos t ht).ne'
  have h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4 :=
    ⟨hA0, by dsimp [B, p]; rw [hA0]; field_simp [hlam1.ne'], rfl,
      by dsimp [D]; rw [hA0]; simp [hlam1.ne']⟩
  have hsmooth : ContDiffOn ℝ ∞ A (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ B (Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ C (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ D (Ioi (-δ)) :=
    ⟨hA_smooth, contDiffOn_const.div hA_smooth fun t ht ↦ (hA_pos t ht).ne', contDiffOn_const,
      (contDiffOn_const.mul (hA_smooth.div_const lam1)).mul
        (Real.contDiff_exp.comp_contDiffOn
          ((contDiffOn_const.mul ((hA_smooth.pow 2).sub contDiffOn_const)).div_const _))⟩
  have hode : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (B t / D t) t ∧ HasDerivAt B (-B t ^ 2 / (A t * D t)) t ∧
      HasDerivAt C 0 t ∧ HasDerivAt D (3 + B t / A t) t := fun t ht ↦ by
    have hAt := hA_pos t ht
    have hDt := (hpos t ht).2.2.2
    have hdA : HasDerivAt A (B t / D t) t :=
      (div_eq_flowRateA5 hlam1 hlam2 hlam4 hAt (hAB t ht) rfl) ▸ hA_deriv t ht
    have hdB : HasDerivAt B (-B t ^ 2 / (A t * D t)) t := by
      convert (hasDerivAt_const t p).div hdA hAt.ne' using 1
      dsimp only [B]; field_simp [hAt.ne', hDt.ne']; ring
    have hdD : HasDerivAt D (3 + B t / A t) t := by
      have h1 := (hdA.div_const lam1).const_mul lam4
      have h2 := (((hdA.fun_pow 2).sub_const (lam1 ^ 2)).const_mul 3).div_const (2 * p)
      refine (h1.mul (Real.hasDerivAt_exp _ |>.comp t h2)).congr_deriv ?_
      dsimp only [D, B, p, Function.comp_apply]
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      have hexp_ne : Real.exp (3 * (A t ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2))) ≠ 0 :=
        (Real.exp_pos _).ne'
      field_simp [hlam1.ne', hlam2.ne', hlam4.ne', hAt.ne', hexp_ne]; ring
    exact ⟨hdA, hdB, hasDerivAt_const t lam3, hdD⟩
  have hD_lim : Tendsto D atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((hA_lim.atTop_div_const hlam1).const_mul_atTop hlam4)
    filter_upwards [(tendsto_atTop.mp hA_lim lam1).exists_forall_of_atTop |> fun ⟨T, hT⟩ ↦
      eventually_ge_atTop T |>.mono fun t ht ↦ hT t ht] with t ht
    have hexp_ge : 1 ≤ Real.exp (3 * (A t ^ 2 - lam1 ^ 2) / (2 * p)) :=
      Real.one_le_exp (div_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (by positivity))
    have hpref_pos : 0 < lam4 * (A t / lam1) :=
      mul_pos hlam4 (div_pos (lt_of_lt_of_le hlam1 ht) hlam1)
    dsimp [D]; nlinarith
  exact ⟨δ, hδ, A, B, C, D, hpos, h0, hsmooth, hode, hAB, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    hA_lim, tendsto_const_nhds.div_atTop hA_lim, hD_lim⟩

/-- Canonical global forward Ricci flow weights `(A(t), B(t), C(t), D(t))` for class **A5**
with positive initial data `(λ₁, λ₂, λ₃, λ₄)`. -/
def ricciFlowWeightsA5 (lam1 lam2 lam3 lam4 : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    ℝ → ℝ × ℝ × ℝ × ℝ :=
  let h := exists_ricciFlowWeightsA5 hlam1 hlam2 hlam3 hlam4
  fun t ↦ (h.choose_spec.2.choose t, h.choose_spec.2.choose_spec.choose t,
    h.choose_spec.2.choose_spec.choose_spec.choose t,
    h.choose_spec.2.choose_spec.choose_spec.choose_spec.choose t)

private theorem ricciFlowWeightsA5_pos {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-(exists_ricciFlowWeightsA5 h1 h2 h3 h4).choose)) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.1 t ht

private theorem ricciFlowWeightsA5_zero {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w 0).1 = lam1 ∧ (w 0).2.1 = lam2 ∧ (w 0).2.2.1 = lam3 ∧ (w 0).2.2.2 = lam4 :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.1

private theorem ricciFlowWeightsA5_smooth {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let δ := (exists_ricciFlowWeightsA5 h1 h2 h3 h4).choose
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ)) :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1

private theorem ricciFlowWeightsA5_ode {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-(exists_ricciFlowWeightsA5 h1 h2 h3 h4).choose)) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    HasDerivAt (fun s ↦ (w s).1) ((w t).2.1 / (w t).2.2.2) t ∧
    HasDerivAt (fun s ↦ (w s).2.1) (-(w t).2.1 ^ 2 / ((w t).1 * (w t).2.2.2)) t ∧
    HasDerivAt (fun s ↦ (w s).2.2.1) 0 t ∧
    HasDerivAt (fun s ↦ (w s).2.2.2) (3 + (w t).2.1 / (w t).1) t :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1 t ht

private theorem ricciFlowWeightsA5_mul {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-(exists_ricciFlowWeightsA5 h1 h2 h3 h4).choose)) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w t).1 * (w t).2.1 = lam1 * lam2 :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1 t ht

private theorem ricciFlowWeightsA5_third {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-(exists_ricciFlowWeightsA5 h1 h2 h3 h4).choose)) :
    (ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 = lam3 :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 t ht

private theorem ricciFlowWeightsA5_fourth {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-(exists_ricciFlowWeightsA5 h1 h2 h3 h4).choose)) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w t).2.2.2 = lam4 * ((w t).1 / lam1) *
      Real.exp (3 * ((w t).1 ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2))) :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 t ht

private theorem ricciFlowWeightsA5_tendsto {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    Tendsto (fun t ↦ (w t).1) atTop atTop ∧ Tendsto (fun t ↦ (w t).2.1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.2.2) atTop atTop :=
  (exists_ricciFlowWeightsA5
    h1 h2 h3 h4).choose_spec.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2

/-- Canonical global forward smooth Ricci flow metric family on `GroupA5` diagonal in
`frameA5 a2 a4 a5 a6` with initial weights `(λ₁, λ₂, λ₃, λ₄)`. -/
def ricciFlowMetricA5 (a2 a4 a5 a6 lam1 lam2 lam3 lam4 : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ) (fun x : GroupA5 ↦ TangentSpace I4Solv x) :=
  let h := exists_ricciFlowWeightsA5 hlam1 hlam2 hlam3 hlam4
  let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4
  let hb : ∀ t ∈ Ioi (-h.choose), IsInnerProductForm
      (diagBasisBilin (frameA5 a2 a4 a5 a6) ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2]) :=
    fun t ht ↦ isInnerProductForm_diagBasisBilin (frameA5 a2 a4 a5 a6) fun i ↦ by
      obtain ⟨hA, hB, hC, hD⟩ := ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 ht
      match i with | 0 => exact hA | 1 => exact hB | 2 => exact hC | 3 => exact hD
  lieMetricFamilyOn (I := I4Solv)
    (fun t ↦ diagBasisBilin (frameA5 a2 a4 a5 a6) ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2])
    (Ioi (-h.choose)) hb
    (lieLeftInvariantMetric (I := I4Solv)
      (diagBasisBilin (frameA5 a2 a4 a5 a6) ![(w 0).1, (w 0).2.1, (w 0).2.2.1, (w 0).2.2.2])
      (hb 0 (neg_lt_zero.mpr h.choose_spec.1)))

/-- `ricciFlowMetricA5` is a smooth Ricci flow on `GroupA5` for all `t ∈ [0, ∞)`
(`main.tex:465`). -/
theorem isSmoothRicciFlowOn_ricciFlowMetricA5 (a2 a4 a5 a6 lam1 lam2 lam3 lam4 : ℝ)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA5 a2 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) (Ici 0) := by
  set h := exists_ricciFlowWeightsA5 hlam1 hlam2 hlam3 hlam4
  let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4
  have hsmooth := ricciFlowWeightsA5_smooth hlam1 hlam2 hlam3 hlam4
  dsimp only [ricciFlowMetricA5]
  refine isSmoothRicciFlowOn_Ici_of_lieMetricFlow h.choose_spec.1 _ _
    (fun u v ↦ contDiffOn_diagBasisBilin_four _
      hsmooth.1 hsmooth.2.1 hsmooth.2.2.1 hsmooth.2.2.2 u v) ?_
  exact (isMetricFlowOn_frameA5_iff a2 a4 a5 a6 (fun t ↦ (w t).1) (fun t ↦ (w t).2.1)
    (fun t ↦ (w t).2.2.1) (fun t ↦ (w t).2.2.2) (Ioi (-h.choose))
    (fun _ ht ↦ ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 ht)).mpr
    (fun _ ht ↦ ricciFlowWeightsA5_ode hlam1 hlam2 hlam3 hlam4 ht)

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, B, C, D)` of the A5 Ricci flow ODEs on
`[0, ∞)` with initial values `(λ₁, λ₂, λ₃, λ₄)` agrees on `[0, ∞)` with `ricciFlowWeightsA5`. -/
theorem eq_ricciFlowWeightsA5_of_ode {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt A (B t / D t) t ∧
      HasDerivAt B (-B t ^ 2 / (A t * D t)) t ∧
      HasDerivAt C 0 t ∧
      HasDerivAt D (3 + B t / A t) t) :
    ∀ t ∈ Ici (0 : ℝ),
      (A t, B t, C t, D t) = ricciFlowWeightsA5 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4 t := by
  let p : ℝ := lam1 * lam2
  have hp : 0 < p := mul_pos hlam1 hlam2
  have hAB : ∀ t ∈ Ici (0 : ℝ), A t * B t = p := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A s * B s)
      (fun s hs ↦ by
        obtain ⟨hAs, _, _, hDs⟩ := hpos s hs.1
        obtain ⟨hdA, hdB, _, _⟩ := hode s hs.1
        convert hdA.mul hdB using 1; field_simp [hAs.ne', hDs.ne']; ring) ht
    simpa [h0.1, h0.2.1, p] using hconst
  have hC_eq : ∀ t ∈ Ici (0 : ℝ), C t = lam3 := fun t ht ↦ by
    simpa [h0.2.2.1] using eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := C)
      (fun s hs ↦ (hode s hs.1).2.2.1) ht
  have hD_eq : ∀ t ∈ Ici (0 : ℝ),
      D t = lam4 * (A t / lam1) * Real.exp (3 * (A t ^ 2 - lam1 ^ 2) / (2 * p)) := fun t ht ↦ by
    let Q : ℝ → ℝ := fun s ↦ D s * (A s)⁻¹ * Real.exp (-3 * A s ^ 2 / (2 * p))
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := Q) (fun s hs ↦ by
      obtain ⟨hAs, _, _, hDs⟩ := hpos s hs.1
      obtain ⟨hdA, _, _, hdD⟩ := hode s hs.1
      have hd_exp := (Real.hasDerivAt_exp _).comp s
        ((((hdA.fun_pow 2).const_mul (-3)).div_const (2 * p)))
      refine ((hdD.mul (hdA.inv hAs.ne')).mul hd_exp).congr_deriv ?_
      dsimp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply]
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      have hp_eq : p = A s * B s := (hAB s hs.1).symm
      rw [hp_eq]; field_simp [hAs.ne', hDs.ne']; ring) ht
    obtain ⟨hAt, _, _, _⟩ := hpos t ht
    dsimp only [Q] at hconst; rw [h0.1, h0.2.2.2] at hconst
    have hmul := congrArg (fun x ↦ x * A t * Real.exp (3 * A t ^ 2 / (2 * p))) hconst
    rw [show D t * (A t)⁻¹ * Real.exp (-3 * A t ^ 2 / (2 * p)) * A t *
          Real.exp (3 * A t ^ 2 / (2 * p)) =
        D t * ((A t)⁻¹ * A t) *
          (Real.exp (-3 * A t ^ 2 / (2 * p)) * Real.exp (3 * A t ^ 2 / (2 * p))) by ring,
      inv_mul_cancel₀ hAt.ne', mul_one, ← Real.exp_add,
      (by ring : -3 * A t ^ 2 / (2 * p) + 3 * A t ^ 2 / (2 * p) = 0), Real.exp_zero, mul_one]
      at hmul
    rw [hmul, show lam4 * lam1⁻¹ * Real.exp (-3 * lam1 ^ 2 / (2 * p)) * A t *
        Real.exp (3 * A t ^ 2 / (2 * p)) =
      lam4 * (A t / lam1) *
        (Real.exp (-3 * lam1 ^ 2 / (2 * p)) * Real.exp (3 * A t ^ 2 / (2 * p))) by ring,
      ← Real.exp_add]
    congr 2; ring
  let h := exists_ricciFlowWeightsA5 hlam1 hlam2 hlam3 hlam4
  let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4
  have hδ := h.choose_spec.1
  have h0_can := ricciFlowWeightsA5_zero hlam1 hlam2 hlam3 hlam4
  let F : ℝ → ℝ := fun u ↦ ∫ s in lam1..u, (flowRateA5 lam1 lam2 lam4 s)⁻¹
  have hF_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (flowRateA5 lam1 lam2 lam4 u)⁻¹ u := fun u hu ↦ by
    have hcont : ContinuousOn (fun s ↦ (flowRateA5 lam1 lam2 lam4 s)⁻¹) (Ioi 0) :=
      ((contDiffOn_flowRateA5 hlam4).continuousOn).inv₀ fun s hs ↦
        (flowRateA5_pos hlam1 hlam2 hlam4 hs).ne'
    have hIcc : uIcc lam1 u ⊆ Ioi 0 := by
      rcases le_total lam1 u with hle | hle
      · rw [uIcc_of_le hle]; exact fun x hx ↦ hlam1.trans_le hx.1
      · rw [uIcc_of_ge hle]; exact fun x hx ↦ hu.trans_le hx.1
    exact (intervalIntegral.integral_hasStrictDerivAt_right
      ((hcont.mono hIcc).intervalIntegrable)
      ⟨Ioi 0, isOpen_Ioi.mem_nhds hu, hcont.aestronglyMeasurable isOpen_Ioi.measurableSet⟩
      (hcont.continuousAt (isOpen_Ioi.mem_nhds hu))).hasDerivAt
  have hF_strict : StrictMonoOn F (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        have hu' : u ∈ Ioi (0 : ℝ) := interior_subset hu
        rw [(hF_deriv u hu').deriv]; exact inv_pos.mpr (flowRateA5_pos hlam1 hlam2 hlam4 hu')
  intro t ht
  have ht' : t ∈ Ioi (-h.choose) := lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
  have hF_of : ∀ {A' : ℝ → ℝ},
      (∀ s ∈ Icc (0 : ℝ) t, 0 < A' s) → A' 0 = lam1 →
      (∀ s ∈ Icc (0 : ℝ) t, HasDerivAt A' (flowRateA5 lam1 lam2 lam4 (A' s)) s) →
      F (A' t) = t := fun {A'} hposA h0A hdA ↦ by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ F (A' s) - s) (fun s hs ↦ by
      refine (((hF_deriv (A' s) (hposA s hs)).comp s (hdA s hs)).sub
        (hasDerivAt_id s)).congr_deriv ?_
      rw [inv_mul_cancel₀ (flowRateA5_pos hlam1 hlam2 hlam4 (hposA s hs)).ne', sub_self]) ht
    dsimp only [F] at hc
    rw [h0A, intervalIntegral.integral_same, sub_zero, sub_eq_zero] at hc
    exact hc
  have hF1 : F (A t) = t := hF_of (fun s hs ↦ (hpos s hs.1).1) h0.1 fun s hs ↦
    (div_eq_flowRateA5 hlam1 hlam2 hlam4 (hpos s hs.1).1 (hAB s hs.1) (hD_eq s hs.1)) ▸
      (hode s hs.1).1
  have hF2 : F ((w t).1) = t := hF_of
    (fun s hs ↦ (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4
      (lt_of_lt_of_le (neg_lt_zero.mpr hδ) hs.1)).1) h0_can.1 fun s hs ↦ by
      have hs' : s ∈ Ioi (-h.choose) := lt_of_lt_of_le (neg_lt_zero.mpr hδ) hs.1
      exact (div_eq_flowRateA5 hlam1 hlam2 hlam4
        (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 hs').1
        (ricciFlowWeightsA5_mul hlam1 hlam2 hlam3 hlam4 hs')
        (ricciFlowWeightsA5_fourth hlam1 hlam2 hlam3 hlam4 hs')) ▸
        (ricciFlowWeightsA5_ode hlam1 hlam2 hlam3 hlam4 hs').1
  have hpos_can_t := ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 ht'
  have hAt_eq : A t = (w t).1 :=
    hF_strict.injOn (hpos t ht).1 hpos_can_t.1 (hF1.trans hF2.symm)
  have hBt_eq : B t = (w t).2.1 := by
    have h1 := hAB t ht; rw [hAt_eq] at h1
    exact mul_left_cancel₀ hpos_can_t.1.ne'
      (h1.trans (ricciFlowWeightsA5_mul hlam1 hlam2 hlam3 hlam4 ht').symm)
  refine Prod.ext hAt_eq (Prod.ext hBt_eq (Prod.ext
    ((hC_eq t ht).trans (ricciFlowWeightsA5_third hlam1 hlam2 hlam3 hlam4 ht').symm) ?_))
  rw [hD_eq t ht, ricciFlowWeightsA5_fourth hlam1 hlam2 hlam3 hlam4 ht', hAt_eq]

/-! #### 2.3 Section 6.2, Lemma 6.1, and Theorem 6.1 for Class A5 -/

/-- Relative frame transition matrix `A = Λ Λ'⁻¹` between two A5 frames (`main.tex:515–520`). -/
def transMatA5 (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     b, c, d, 1]

/-- Determinant of `transMatA5 a b c d` equals `1`. -/
@[simp] theorem det_transMatA5 (a b c d : ℝ) : (transMatA5 a b c d).det = 1 :=
  det_matLambdaA5 a b c d

/-- Invertibility of `transMatA5 a b c d`. -/
theorem isUnit_det_transMatA5 (a b c d : ℝ) : IsUnit (transMatA5 a b c d).det :=
  isUnit_det_matLambdaA5 a b c d

/-- **Relative frame transition law** `Λ * Λ'⁻¹ = A` in class **A5** (`main.tex:514–520`). -/
theorem matLambdaA5_mul_inv_eq_transMatA5 (a2 a4 a5 a6 a2' a4' a5' a6' : ℝ) :
    matLambdaA5 a2 a4 a5 a6 * (matLambdaA5 a2' a4' a5' a6')⁻¹ =
      transMatA5 (a2 - a2') (a4 - a4') (a5 - a5' + a2' * a4' - a2' * a4) (a6 - a6') := by
  have hunit : IsUnit (matLambdaA5 a2' a4' a5' a6').det := isUnit_det_matLambdaA5 a2' a4' a5' a6'
  let _ : Invertible (matLambdaA5 a2' a4' a5' a6').det := hunit.invertible
  let _ : Invertible (matLambdaA5 a2' a4' a5' a6') := Matrix.invertibleOfDetInvertible _
  refine (Matrix.mul_inv_eq_iff_eq_mul_of_invertible _ _ _).mpr ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matLambdaA5, transMatA5, Matrix.mul_apply, Fin.sum_univ_four]; ring

/-- **Gram matrix transformation law** `ḡ_α = A ḡ_β Aᵀ` in class **A5** (`main.tex:533–538`). -/
theorem gramMatrix_frameA5_transform {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α β : Module.Basis (Fin 4) ℝ L) (a b c d ABar BBar CBar DBar : ℝ)
    (hα : ∀ i, α i = ∑ k, transMatA5 a b c d i k • β k) :
    gramMatrix (diagBasisBilin β ![ABar, BBar, CBar, DBar]) α =
      !![ABar + a ^ 2 * BBar, a * BBar, 0, b * ABar + a * c * BBar;
         a * BBar, BBar, 0, c * BBar;
         0, 0, CBar, d * CBar;
         b * ABar + a * c * BBar, c * BBar, d * CBar,
           b ^ 2 * ABar + c ^ 2 * BBar + d ^ 2 * CBar + DBar] := by
  rw [gramMatrix_frameTransform _ α β (transMatA5 a b c d) hα, gramMatrix_diagBasisBilin]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transMatA5, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four] <;> ring

/-- **Eight-term Frobenius norm expansion** `|ḡ - g|²_g` across two A5 frames `α` and `β`
(`main.tex:540–542`). -/
theorem lieBilinDiffNormSq_frameA5_diffFrame {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (α β : Module.Basis (Fin 4) ℝ L)
    (a b c d A B C D ABar BBar CBar DBar : ℝ)
    (hα : ∀ i, α i = ∑ k, transMatA5 a b c d i k • β k)
    (hb : IsInnerProductForm (diagBasisBilin α ![A, B, C, D])) :
    lieBilinDiffNormSq (diagBasisBilin β ![ABar, BBar, CBar, DBar])
        (diagBasisBilin α ![A, B, C, D]) hb =
      ((A - ABar - a ^ 2 * BBar) / A) ^ 2 + ((B - BBar) / B) ^ 2 +
        ((C - CBar) / C) ^ 2 +
        ((b ^ 2 * ABar + c ^ 2 * BBar + d ^ 2 * CBar + DBar - D) / D) ^ 2 +
        2 * (a * BBar) ^ 2 / (A * B) +
        2 * (b * ABar + a * c * BBar) ^ 2 / (A * D) +
        2 * (c * BBar) ^ 2 / (B * D) +
        2 * (d * CBar) ^ 2 / (C * D) := by
  have hw := (isInnerProductForm_diagBasisBilin_iff α ![A, B, C, D]).mp hb
  have hA : 0 < A := hw 0; have hB : 0 < B := hw 1
  have hC : 0 < C := hw 2; have hD : 0 < D := hw 3
  rw [lieBilinDiffNormSq_eq_sum_gramMatrix,
    gramMatrix_frameA5_transform α β a b c d ABar BBar CBar DBar hα, Fin.sum_univ_four]
  simp [Fin.sum_univ_four, weight4_two_a5, weight4_three_a5]
  field_simp [hA.ne', hB.ne', hC.ne', hD.ne']
  ring

private theorem a5_asymptotic_ratios_of_invariants
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4)
    (hp_eq : lamBar1 * lamBar2 = lam1 * lam2) (h3_eq : lamBar3 = lam3) :
    let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4
    let wBar := ricciFlowWeightsA5 lamBar1 lamBar2 lamBar3 lamBar4
      hlamBar1 hlamBar2 hlamBar3 hlamBar4
    Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ (w t).1 / (w t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.1 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.1 / (w t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (w t).2.2.1 / (w t).2.2.2) atTop (𝓝 0) := by
  intro w wBar
  let h := exists_ricciFlowWeightsA5 hlam1 hlam2 hlam3 hlam4
  let hBar := exists_ricciFlowWeightsA5 hlamBar1 hlamBar2 hlamBar3 hlamBar4
  have hδ := h.choose_spec.1
  have hδBar := hBar.choose_spec.1
  have mem_dom : ∀ {t : ℝ}, 0 ≤ t → t ∈ Ioi (-h.choose) :=
    fun ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
  have mem_domBar : ∀ {t : ℝ}, 0 ≤ t → t ∈ Ioi (-hBar.choose) :=
    fun ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδBar) ht
  obtain ⟨hA_lim, hB_lim, hD_lim⟩ := ricciFlowWeightsA5_tendsto hlam1 hlam2 hlam3 hlam4
  let p : ℝ := lam1 * lam2
  have hp : 0 < p := mul_pos hlam1 hlam2
  let c : ℝ := 3 / (2 * p)
  have hc : 0 < c := by positivity
  let k : ℝ := (lam4 / lam1) * Real.exp (-c * lam1 ^ 2)
  let kBar : ℝ := (lamBar4 / lamBar1) * Real.exp (-c * lamBar1 ^ 2)
  have hk : 0 < k := mul_pos (div_pos hlam4 hlam1) (Real.exp_pos _)
  have hkBar : 0 < kBar := mul_pos (div_pos hlamBar4 hlamBar1) (Real.exp_pos _)
  let wStar : ℝ := (1 / c) * Real.log (k / kBar)
  have hkBar_exp : kBar * Real.exp (c * wStar) = k := by
    dsimp only [wStar]
    rw [← mul_assoc c (1 / c), mul_one_div_cancel hc.ne', one_mul,
      Real.exp_log (div_pos hk hkBar), mul_div_cancel₀ _ hkBar.ne']
  have hD_k : ∀ t ∈ Ici (0 : ℝ),
      (w t).2.2.2 = k * (w t).1 * Real.exp (c * (w t).1 ^ 2) := fun t ht ↦ by
    rw [ricciFlowWeightsA5_fourth hlam1 hlam2 hlam3 hlam4 (mem_dom ht)]; dsimp only [k, c, p]
    have hsplit : 3 * ((w t).1 ^ 2 - lam1 ^ 2) / (2 * (lam1 * lam2)) =
        -(3 / (2 * (lam1 * lam2))) * lam1 ^ 2 + 3 / (2 * (lam1 * lam2)) * (w t).1 ^ 2 := by ring
    rw [hsplit, Real.exp_add]; ring
  have hDBar_k : ∀ t ∈ Ici (0 : ℝ),
      (wBar t).2.2.2 = kBar * (wBar t).1 * Real.exp (c * (wBar t).1 ^ 2) := fun t ht ↦ by
    rw [ricciFlowWeightsA5_fourth hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)]
    dsimp only [kBar, c, p]; rw [hp_eq]
    have hsplit : 3 * ((wBar t).1 ^ 2 - lamBar1 ^ 2) / (2 * (lam1 * lam2)) =
        -(3 / (2 * (lam1 * lam2))) * lamBar1 ^ 2 +
          3 / (2 * (lam1 * lam2)) * (wBar t).1 ^ 2 := by ring
    rw [hsplit, Real.exp_add]; ring
  have hD_rel : ∀ t ∈ Ici (0 : ℝ),
      (wBar t).2.2.2 / (w t).2.2.2 =
        ((wBar t).1 / (w t).1) *
          Real.exp (c * ((wBar t).1 ^ 2 - (w t).1 ^ 2 - wStar)) := fun t ht ↦ by
    rw [hD_k t ht, hDBar_k t ht]
    have hA_ne : (w t).1 ≠ 0 := (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1.ne'
    have hexp_ne : Real.exp (c * (w t).1 ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_sub : Real.exp (c * (wBar t).1 ^ 2) = Real.exp (c * (w t).1 ^ 2) *
        Real.exp (c * ((wBar t).1 ^ 2 - (w t).1 ^ 2 - wStar)) * Real.exp (c * wStar) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_sub,
      show kBar * (wBar t).1 * (Real.exp (c * (w t).1 ^ 2) *
          Real.exp (c * ((wBar t).1 ^ 2 - (w t).1 ^ 2 - wStar)) * Real.exp (c * wStar)) /
          (k * (w t).1 * Real.exp (c * (w t).1 ^ 2)) =
        ((kBar * Real.exp (c * wStar)) / k) * ((wBar t).1 / (w t).1) *
          Real.exp (c * ((wBar t).1 ^ 2 - (w t).1 ^ 2 - wStar)) *
          (Real.exp (c * (w t).1 ^ 2) / Real.exp (c * (w t).1 ^ 2)) by
        field_simp [hk.ne', hA_ne, hexp_ne],
      hkBar_exp, div_self hk.ne', div_self hexp_ne, one_mul, mul_one]
  have hsq_lim : Tendsto (fun t ↦ (wBar t).1 ^ 2 - (w t).1 ^ 2) atTop (𝓝 wStar) :=
    tendsto_a5_sq_diff hp hc
      (fun _ ht ↦ (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1)
      (fun _ ht ↦ (ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)).1)
      (fun _ ht ↦ (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).2.2.2)
      (fun _ ht ↦
        (ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)).2.2.2)
      hA_lim hD_rel
      (fun t ht ↦ by
        convert (ricciFlowWeightsA5_ode hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1.fun_pow 2 using 1
        have hDt_ne := (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).2.2.2.ne'
        dsimp only [p]
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one,
          ← ricciFlowWeightsA5_mul hlam1 hlam2 hlam3 hlam4 (mem_dom ht)]
        field_simp [hDt_ne]; ring)
      (fun t ht ↦ by
        convert ((ricciFlowWeightsA5_ode hlamBar1 hlamBar2 hlamBar3 hlamBar4
          (mem_domBar ht)).1.fun_pow 2).sub
            ((ricciFlowWeightsA5_ode hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1.fun_pow 2) using 1
        dsimp only [p]; simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
        have h1 := (ricciFlowWeightsA5_mul hlamBar1 hlamBar2 hlamBar3 hlamBar4
          (mem_domBar ht)).trans hp_eq
        have h2 := ricciFlowWeightsA5_mul hlam1 hlam2 hlam3 hlam4 (mem_dom ht)
        field_simp [(ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4
            (mem_domBar ht)).2.2.2.ne',
          (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).2.2.2.ne']
        dsimp only at h2
        rw [show (w t).2.2.2 * (wBar t).1 * (wBar t).2.1 =
            (w t).2.2.2 * ((wBar t).1 * (wBar t).2.1) by ring,
          show (wBar t).2.2.2 * (w t).1 * (w t).2.1 =
            (wBar t).2.2.2 * ((w t).1 * (w t).2.1) by ring, h1, h2]
        ring)
  have hA2_lim : Tendsto (fun t ↦ (w t).1 ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hA_lim
  have hA_sq_ratio : Tendsto (fun t ↦ ((wBar t).1 / (w t).1) ^ 2) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hsq_lim.div_atTop hA2_lim)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hAt : (w t).1 ≠ 0 := (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1.ne'
    field_simp [hAt]; ring
  have hA_ratio : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) := by
    have hsqrt := hA_sq_ratio.sqrt; rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Real.sqrt_sq (div_pos
      (ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)).1
      (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1).le
  have hB_ratio : Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) := by
    refine (tendsto_inv_nhds_one hA_ratio).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [inv_div, div_eq_div_iff
      (ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)).1.ne'
      (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).2.1.ne']
    linarith [ricciFlowWeightsA5_mul hlam1 hlam2 hlam3 hlam4 (mem_dom ht),
      (ricciFlowWeightsA5_mul hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)).trans hp_eq,
      mul_comm (wBar t).1 (wBar t).2.1]
  have hC_ratio : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [ricciFlowWeightsA5_third hlam1 hlam2 hlam3 hlam4 (mem_dom ht),
      ricciFlowWeightsA5_third hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht),
      h3_eq, div_self hlam3.ne']
  have hD_ratio : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun t ↦ Real.exp (c * ((wBar t).1 ^ 2 - (w t).1 ^ 2 - wStar)))
        atTop (𝓝 1) := by
      have h0_lim : Tendsto (fun t ↦ c * ((wBar t).1 ^ 2 - (w t).1 ^ 2 - wStar)) atTop (𝓝 0) := by
        simpa using (hsq_lim.sub_const wStar).const_mul c
      rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp h0_lim
    have hmul := hA_ratio.mul hexp_lim; rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hD_rel t ht).symm
  have hAD_lim : Tendsto (fun t ↦ (w t).1 / (w t).2.2.2) atTop (𝓝 0) := by
    have hinv_lim := ((Real.tendsto_exp_atTop.comp
      (hA2_lim.const_mul_atTop hc)).const_mul_atTop hk).inv_tendsto_atTop
    refine hinv_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hAt_ne := (ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)).1.ne'
    dsimp only [Function.comp_apply, Pi.inv_apply]; rw [hD_k t ht]
    field_simp [hk.ne', hAt_ne, (Real.exp_pos (c * (w t).1 ^ 2)).ne']
    exact (div_self hAt_ne).symm
  have hCD_lim : Tendsto (fun t ↦ (w t).2.2.1 / (w t).2.2.2) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := lam3)).div_atTop hD_lim).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [ricciFlowWeightsA5_third hlam1 hlam2 hlam3 hlam4 (mem_dom ht)]
  exact ⟨hA_ratio, hB_ratio, hC_ratio, hD_ratio, hAD_lim,
    hB_lim.div_atTop hA_lim, hB_lim.div_atTop hD_lim, hCD_lim⟩

/-- **Theorem 6.1** (`main.tex:547`): across **any** two A5 frames `α = frameA5 a2 a4 a5 a6` and
`β = frameA5 a2' a4' a5' a6'`, a Ricci flow solution `ḡ` diagonal in `β` with initial weights
`(λ̄₁, λ̄₂, λ̄₃, λ̄₄)` belongs to `[g]` if and only if `λ̄₁ λ̄₂ = λ₁ λ₂` and `λ̄₃ = λ₃`. Thus `[g]`
is a 2-parameter family. -/
theorem quasiConvergesTo_frameA5_iff (a2 a4 a5 a6 a2' a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowMetricA5 a2' a4' a5' a6' lamBar1 lamBar2 lamBar3 lamBar4
          hlamBar1 hlamBar2 hlamBar3 hlamBar4)
        (ricciFlowMetricA5 a2 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) ↔
      lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3 := by
  let α := frameA5 a2 a4 a5 a6
  let β := frameA5 a2' a4' a5' a6'
  let a : ℝ := a2 - a2'; let b : ℝ := a4 - a4'
  let c : ℝ := a5 - a5' + a2' * a4' - a2' * a4; let d : ℝ := a6 - a6'
  have hαβ : ∀ i, α i = ∑ k, transMatA5 a b c d i k • β k := fun i ↦ by
    have htr := (frameTransform_frameTransform basisA5 (matLambdaA5 a2 a4 a5 a6)
      (matLambdaA5 a2' a4' a5' a6') (isUnit_det_matLambdaA5 a2 a4 a5 a6)
      (isUnit_det_matLambdaA5 a2' a4' a5' a6')).2 i
    simpa only [α, β, frameA5_def, matLambdaA5_mul_inv_eq_transMatA5] using htr
  set h := exists_ricciFlowWeightsA5 hlam1 hlam2 hlam3 hlam4
  set hBar := exists_ricciFlowWeightsA5 hlamBar1 hlamBar2 hlamBar3 hlamBar4
  let w := ricciFlowWeightsA5 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4
  let wBar := ricciFlowWeightsA5 lamBar1 lamBar2 lamBar3 lamBar4
    hlamBar1 hlamBar2 hlamBar3 hlamBar4
  have hδ := h.choose_spec.1; have hδBar := hBar.choose_spec.1
  have mem_dom : ∀ {t : ℝ}, 0 ≤ t → t ∈ Ioi (-h.choose) :=
    fun ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
  have mem_domBar : ∀ {t : ℝ}, 0 ≤ t → t ∈ Ioi (-hBar.choose) :=
    fun ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδBar) ht
  obtain ⟨hA_lim, hB_lim, _⟩ := ricciFlowWeightsA5_tendsto hlam1 hlam2 hlam3 hlam4
  have hpos_ev :
      ∀ᶠ t in atTop, 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
      ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (mem_dom ht)
  let wVec : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ if t ∈ Ioi (-h.choose) then w t else w 0
  let wBarVec : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ if t ∈ Ioi (-hBar.choose) then wBar t else wBar 0
  let hb : ∀ t : ℝ, IsInnerProductForm
      (diagBasisBilin α ![(wVec t).1, (wVec t).2.1, (wVec t).2.2.1, (wVec t).2.2.2]) :=
    fun t ↦ isInnerProductForm_diagBasisBilin α fun i ↦ by
      have hp : 0 < (wVec t).1 ∧ 0 < (wVec t).2.1 ∧ 0 < (wVec t).2.2.1 ∧ 0 < (wVec t).2.2.2 := by
        dsimp only [wVec]; split_ifs with ht
        · exact ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 ht
        · exact ricciFlowWeightsA5_pos hlam1 hlam2 hlam3 hlam4 (neg_lt_zero.mpr hδ)
      obtain ⟨h1, h2, h3, h4⟩ := hp
      fin_cases i <;> first | exact h1 | exact h2 | (dsimp; exact h3) | (dsimp; exact h4)
  let hbBar : ∀ t : ℝ, IsInnerProductForm
      (diagBasisBilin β ![(wBarVec t).1, (wBarVec t).2.1, (wBarVec t).2.2.1, (wBarVec t).2.2.2]) :=
    fun t ↦ isInnerProductForm_diagBasisBilin β fun i ↦ by
      have hp : 0 < (wBarVec t).1 ∧ 0 < (wBarVec t).2.1 ∧
          0 < (wBarVec t).2.2.1 ∧ 0 < (wBarVec t).2.2.2 := by
        dsimp only [wBarVec]; split_ifs with ht
        · exact ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4 ht
        · exact ricciFlowWeightsA5_pos hlamBar1 hlamBar2 hlamBar3 hlamBar4 (neg_lt_zero.mpr hδBar)
      obtain ⟨h1, h2, h3, h4⟩ := hp
      fin_cases i <;> first | exact h1 | exact h2 | (dsimp; exact h3) | (dsimp; exact h4)
  have hcongr1 : ∀ᶠ t in atTop,
      ricciFlowMetricA5 a2' a4' a5' a6' lamBar1 lamBar2 lamBar3 lamBar4
        hlamBar1 hlamBar2 hlamBar3 hlamBar4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagBasisBilin β ![(wBarVec t).1, (wBarVec t).2.1, (wBarVec t).2.2.1, (wBarVec t).2.2.2])
        (hbBar t) := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
    have hwv : wBarVec t = wBar t := by simp only [wBarVec, mem_domBar ht, ↓reduceIte]
    dsimp only [ricciFlowMetricA5, β]; rw [lieMetricFamilyOn_of_mem _ _ _ _ (mem_domBar ht)]
    simp_rw [hwv]; rfl
  have hcongr2 : ∀ᶠ t in atTop,
      ricciFlowMetricA5 a2 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagBasisBilin α ![(wVec t).1, (wVec t).2.1, (wVec t).2.2.1, (wVec t).2.2.2])
        (hb t) := (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
    have hwv : wVec t = w t := by simp only [wVec, mem_dom ht, ↓reduceIte]
    dsimp only [ricciFlowMetricA5, α]; rw [lieMetricFamilyOn_of_mem _ _ _ _ (mem_dom ht)]
    simp_rw [hwv]; rfl
  rw [quasiConvergesTo_congr_atTop hcongr1 hcongr2, quasiConvergesTo_lieLeftInvariantMetric_iff]
  simp_rw [lieBilinDiffNormSq_frameA5_diffFrame α β a b c d _ _ _ _ _ _ _ _ hαβ]
  let t1 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ ((v.1 - vBar.1 - a ^ 2 * vBar.2.1) / v.1) ^ 2
  let t2 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ ((v.2.1 - vBar.2.1) / v.2.1) ^ 2
  let t3 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ ((v.2.2.1 - vBar.2.2.1) / v.2.2.1) ^ 2
  let t4 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    ((b ^ 2 * vBar.1 + c ^ 2 * vBar.2.1 + d ^ 2 * vBar.2.2.1 + vBar.2.2.2 - v.2.2.2) / v.2.2.2) ^ 2
  let t5 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ 2 * (a * vBar.2.1) ^ 2 / (v.1 * v.2.1)
  let t6 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    2 * (b * vBar.1 + a * c * vBar.2.1) ^ 2 / (v.1 * v.2.2.2)
  let t7 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ 2 * (c * vBar.2.1) ^ 2 / (v.2.1 * v.2.2.2)
  let t8 := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦ 2 * (d * vBar.2.2.1) ^ 2 / (v.2.2.1 * v.2.2.2)
  let r := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    t4 v vBar + t5 v vBar + t6 v vBar + t7 v vBar + t8 v vBar
  let term := fun (v vBar : ℝ × ℝ × ℝ × ℝ) ↦
    t1 v vBar + t2 v vBar + t3 v vBar + t4 v vBar +
      t5 v vBar + t6 v vBar + t7 v vBar + t8 v vBar
  have hnorm_ev : (fun t ↦ term (wVec t) (wBarVec t)) =ᶠ[atTop] (fun t ↦ term (w t) (wBar t)) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      simp only [wVec, wBarVec, mem_dom ht, mem_domBar ht, ↓reduceIte]
  change Tendsto (fun t ↦ term (wVec t) (wBarVec t)) atTop (𝓝 0) ↔ _
  rw [tendsto_congr' hnorm_ev]
  have hA_ne : ∀ᶠ t in atTop, (w t).1 ≠ 0 := hpos_ev.mono fun _ h ↦ h.1.ne'
  have hB_ne : ∀ᶠ t in atTop, (w t).2.1 ≠ 0 := hpos_ev.mono fun _ h ↦ h.2.1.ne'
  have hC_ne : ∀ᶠ t in atTop, (w t).2.2.1 ≠ 0 := hpos_ev.mono fun _ h ↦ h.2.2.1.ne'
  have hD_ne : ∀ᶠ t in atTop, (w t).2.2.2 ≠ 0 := hpos_ev.mono fun _ h ↦ h.2.2.2.ne'
  refine ⟨fun hlim ↦ ?_, fun ⟨hp_eq, h3_eq⟩ ↦ ?_⟩
  · have hnn1 : ∀ᶠ t in atTop, 0 ≤ t1 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnn2 : ∀ᶠ t in atTop, 0 ≤ t2 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnn3 : ∀ᶠ t in atTop, 0 ≤ t3 (w t) (wBar t) := Eventually.of_forall fun _ ↦ sq_nonneg _
    have hnnr : ∀ᶠ t in atTop, 0 ≤ r (w t) (wBar t) :=
      hpos_ev.mono fun _ ⟨h1, h2, h3, h4⟩ ↦ by dsimp only [r, t4, t5, t6, t7, t8]; positivity
    have hlim' : Tendsto (fun t ↦
        (t1 (w t) (wBar t) + t2 (w t) (wBar t) + t3 (w t) (wBar t)) + r (w t) (wBar t))
        atTop (𝓝 0) := by
      simpa only [term, r, add_assoc] using hlim
    have h123 := tendsto_nonneg_left_of_add
      ((hnn1.and (hnn2.and hnn3)).mono fun _ ⟨p1, p2, p3⟩ ↦ by linarith) hnnr hlim'
    have h12 := tendsto_nonneg_left_of_add
      ((hnn1.and hnn2).mono fun _ ⟨p1, p2⟩ ↦ by linarith) hnn3 h123
    have hterm1 := tendsto_nonneg_left_of_add hnn1 hnn2 h12
    have hterm2 := tendsto_nonneg_right_of_add hnn1 hnn2 h12
    have hterm3 := tendsto_nonneg_right_of_add
      ((hnn1.and hnn2).mono fun _ ⟨p1, p2⟩ ↦ by linarith) hnn3 h123
    have h3 : lamBar3 = lam3 := by
      have hev : (fun t ↦ t3 (w t) (wBar t)) =ᶠ[atTop] fun _ ↦ ((lam3 - lamBar3) / lam3) ^ 2 := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp only [t3]
        rw [ricciFlowWeightsA5_third hlam1 hlam2 hlam3 hlam4 (mem_dom ht),
          ricciFlowWeightsA5_third hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)]
      rw [tendsto_congr' hev, tendsto_const_nhds_iff] at hterm3
      linarith [(div_eq_zero_iff.mp (sq_eq_zero_iff.mp hterm3)).resolve_right hlam3.ne']
    have hB_r : Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) :=
      (tendsto_div_nhds_one_iff_sub hB_ne).mpr (tendsto_zero_of_sq_tendsto_zero hterm2)
    have hBBarA_0 := tendsto_ratio_trans hB_ne hB_r (hB_lim.div_atTop hA_lim)
    have hA_sub : Tendsto (fun t ↦ ((w t).1 - (wBar t).1) / (w t).1) atTop (𝓝 0) := by
      have hsum := (tendsto_zero_of_sq_tendsto_zero hterm1).add (hBBarA_0.const_mul (a ^ 2))
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr' (hA_ne.mono fun t hat ↦ ?_)
      dsimp only [w] at hat ⊢; field_simp [hat]; ring
    have hA_r : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) :=
      (tendsto_div_nhds_one_iff_sub hA_ne).mpr hA_sub
    have hprod := hA_r.mul hB_r; rw [one_mul] at hprod
    have hev : (fun t ↦ ((wBar t).1 / (w t).1) * ((wBar t).2.1 / (w t).2.1)) =ᶠ[atTop]
        fun _ ↦ (lamBar1 * lamBar2) / (lam1 * lam2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [div_mul_div_comm,
        ricciFlowWeightsA5_mul hlam1 hlam2 hlam3 hlam4 (mem_dom ht),
        ricciFlowWeightsA5_mul hlamBar1 hlamBar2 hlamBar3 hlamBar4 (mem_domBar ht)]
    rw [tendsto_congr' hev, tendsto_const_nhds_iff] at hprod
    exact ⟨(div_eq_one_iff_eq (mul_pos hlam1 hlam2).ne').mp hprod, h3⟩
  · obtain ⟨hA_r, hB_r, hC_r, hD_r, hAD_0, hBA_0, hBD_0, hCD_0⟩ :=
      a5_asymptotic_ratios_of_invariants
        hlam1 hlam2 hlam3 hlam4 hlamBar1 hlamBar2 hlamBar3 hlamBar4 hp_eq h3_eq
    have hBBarA_0 := tendsto_ratio_trans hB_ne hB_r hBA_0
    have hABarD_0 := tendsto_ratio_trans hA_ne hA_r hAD_0
    have hBBarD_0 := tendsto_ratio_trans hB_ne hB_r hBD_0
    have hCBarD_0 := tendsto_ratio_trans hC_ne hC_r hCD_0
    have ht1 : Tendsto (fun t ↦ t1 (w t) (wBar t)) atTop (𝓝 0) := by
      have hlin := ((tendsto_const_nhds (x := (1 : ℝ))).sub hA_r).sub (hBBarA_0.const_mul (a ^ 2))
      rw [sub_self, mul_zero, sub_zero] at hlin
      have hsq := hlin.pow 2; rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' (hA_ne.mono fun t hat ↦ ?_)
      dsimp only [t1, w, wBar] at hat ⊢; congr 1; field_simp [hat]
    have ht2 := ((tendsto_div_nhds_one_iff_sub hB_ne).mp hB_r).pow 2
    have ht3 := ((tendsto_div_nhds_one_iff_sub hC_ne).mp hC_r).pow 2
    have ht4 : Tendsto (fun t ↦ t4 (w t) (wBar t)) atTop (𝓝 0) := by
      have hlin := (((hABarD_0.const_mul (b ^ 2)).add (hBBarD_0.const_mul (c ^ 2))).add
        (hCBarD_0.const_mul (d ^ 2))).add (hD_r.sub (tendsto_const_nhds (x := (1 : ℝ))))
      simp only [mul_zero, add_zero, sub_self] at hlin
      have hsq := hlin.pow 2; rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' (hD_ne.mono fun t hdt ↦ ?_)
      dsimp only [t4, w, wBar] at hdt ⊢; congr 1; field_simp [hdt]; ring
    have ht5 : Tendsto (fun t ↦ t5 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_offdiag_term hB_ne hA_ne hB_r hBBarA_0).const_mul
        (a ^ 2)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t5]; ring)
    have ht6 : Tendsto (fun t ↦ t6 (w t) (wBar t)) atTop (𝓝 0) :=
      tendsto_offdiag_term (f := fun t ↦ b * (wBar t).1 + a * c * (wBar t).2.1) hA_ne hD_ne
        (by simpa [add_div, mul_div_assoc] using
          (hA_r.const_mul b).add (hBBarA_0.const_mul (a * c)))
        (by simpa [add_div, mul_div_assoc] using
          (hABarD_0.const_mul b).add (hBBarD_0.const_mul (a * c)))
    have ht7 : Tendsto (fun t ↦ t7 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_offdiag_term hB_ne hD_ne hB_r hBBarD_0).const_mul
        (c ^ 2)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t7]; ring)
    have ht8 : Tendsto (fun t ↦ t8 (w t) (wBar t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_offdiag_term hC_ne hD_ne hC_r hCBarD_0).const_mul
        (d ^ 2)).congr' (Eventually.of_forall fun _ ↦ by dsimp only [t8]; ring)
    dsimp only [term, t2, t3]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      (((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8)

/-- **Lemma 6.1** (`main.tex:471`): within a fixed diagonalizing frame `α = frameA5 a2 a4 a5 a6`,
a Ricci flow solution `ḡ` with initial weights `(λ̄₁, λ̄₂, λ̄₃, λ̄₄)` belongs to `[g]_α` if and
only if `λ̄₁ λ̄₂ = λ₁ λ₂` and `λ̄₃ = λ₃`. -/
theorem quasiConvergesTo_frameA5_sameFrame_iff (a2 a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowMetricA5 a2 a4 a5 a6 lamBar1 lamBar2 lamBar3 lamBar4
          hlamBar1 hlamBar2 hlamBar3 hlamBar4)
        (ricciFlowMetricA5 a2 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) ↔
      lamBar1 * lamBar2 = lam1 * lam2 ∧ lamBar3 = lam3 :=
  quasiConvergesTo_frameA5_iff a2 a4 a5 a6 a2 a4 a5 a6 hlam1 hlam2 hlam3 hlam4
    hlamBar1 hlamBar2 hlamBar3 hlamBar4

/-- Explicit 2-parameter family parametrization of `[g]_α` in class **A5** (`main.tex:480`):
for any positive `(λ₁, λ₂, λ₃, λ₄)` and arbitrary positive parameters `(p₁, p₄)`, setting
`λ̄₁ = p₁`, `λ̄₂ = (λ₁ λ₂) / p₁`, `λ̄₃ = λ₃`, `λ̄₄ = p₄` produces a metric in `[g]_α`, and every
member of `[g]_α` arises uniquely in this form. -/
theorem frameA5_sameFrame_two_param_family (a2 a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4) :
    (∀ {p1 p4 : ℝ} (hp1 : 0 < p1) (hp4 : 0 < p4),
      let hp2 : 0 < lam1 * lam2 / p1 := div_pos (mul_pos hlam1 hlam2) hp1
      QuasiConvergesTo (I := I4Solv)
        (ricciFlowMetricA5 a2 a4 a5 a6 p1 (lam1 * lam2 / p1) lam3 p4 hp1 hp2 hlam3 hp4)
        (ricciFlowMetricA5 a2 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4)) ∧
    (∀ {lamBar1 lamBar2 lamBar3 lamBar4 : ℝ} (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2)
      (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4),
      QuasiConvergesTo (I := I4Solv)
        (ricciFlowMetricA5 a2 a4 a5 a6 lamBar1 lamBar2 lamBar3 lamBar4
          hlamBar1 hlamBar2 hlamBar3 hlamBar4)
        (ricciFlowMetricA5 a2 a4 a5 a6 lam1 lam2 lam3 lam4 hlam1 hlam2 hlam3 hlam4) →
      lamBar2 = lam1 * lam2 / lamBar1 ∧ lamBar3 = lam3) := by
  refine ⟨fun hp1 _ ↦ ?_, fun {lamBar1 lamBar2 _ _} hlamBar1 _ _ _ hqc ↦ ?_⟩
  · rw [quasiConvergesTo_frameA5_sameFrame_iff]; exact ⟨mul_div_cancel₀ _ hp1.ne', rfl⟩
  · obtain ⟨hp_eq, h3_eq⟩ := (quasiConvergesTo_frameA5_sameFrame_iff a2 a4 a5 a6
      hlam1 hlam2 hlam3 hlam4 hlamBar1 _ _ _).mp hqc
    exact ⟨eq_div_of_mul_eq hlamBar1.ne' (mul_comm lamBar1 lamBar2 ▸ hp_eq), h3_eq⟩
end ClassA5
end Papers.arxiv_1501_00793
end
