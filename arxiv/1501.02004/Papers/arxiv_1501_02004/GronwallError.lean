module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanya Kostova, Geoffrey Oxberry, Kyle
   Chand, William Arrighi, "Error bounds and analysis of proper orthogonal decomposition model
   reduction methods using snapshots from the solution and the time derivatives",
   arXiv:1501.02004, https://arxiv.org/abs/1501.02004. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Volterra–Gronwall Inequality and General POD ROM Error Bounds

This module formalizes the Volterra–Gronwall integral inequality (Theorem 3.1; Brunner and
van der Houwen, 1986, Theorem 1.5.1), its constant-kernel exponential corollary, and the general
proper orthogonal decomposition (POD) reduced-order model (ROM) error differential equation,
integral identity, and exponential error estimate from Section 3.1 of Kostova, Oxberry, Chand,
and Arrighi (`arXiv:1501.02004v1`).

All results are proved under standard Lean axioms without `sorry`.
-/

public section

namespace Papers.arxiv_1501_02004

open MeasureTheory Set Filter

/-! ### Continuous clamping helper on `[0, T]` -/

/-- Clamp a real number `t` to the closed interval `[0, T]`. -/
private def clampIcc (T t : ℝ) : ℝ := max 0 (min T t)

private lemma clampIcc_mem_Icc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    clampIcc T t ∈ Set.Icc 0 T :=
  ⟨le_max_left 0 _, max_le hT (min_le_left T t)⟩

private lemma clampIcc_eq_of_mem_Icc {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    clampIcc T t = t := by
  simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampIcc (T : ℝ) : Continuous (clampIcc T) := by
  unfold clampIcc
  fun_prop

private lemma continuous_comp_clampIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Continuous (fun t ↦ f (clampIcc T t)) :=
  hf.comp_continuous (continuous_clampIcc T) (clampIcc_mem_Icc hT)

private lemma intervalIntegral_comp_clampIcc {T : ℝ} {f : ℝ → ℝ}
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    (∫ s in a..b, f (clampIcc T s)) = ∫ s in a..b, f s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_sub : Set.uIcc a b ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ha hb
  rw [clampIcc_eq_of_mem_Icc (hs_sub hs)]

/-! ### Theorem 3.1: Volterra–Gronwall Integral Inequality -/

/-- **Volterra–Gronwall integral inequality** (Theorem 3.1; Brunner and van der Houwen, 1986,
Theorem 1.5.1).

If `g, A ≥ 0` and `η` are continuous real-valued functions on `[0, T]` satisfying
`η t ≤ g t + ∫ s in 0..t, A s * η s` for all `t ∈ [0, T]`, then
`η t ≤ g t + ∫ s in 0..t, A s * g s * Real.exp (∫ u in s..t, A u)` for all `t ∈ [0, T]`. -/
theorem volterra_gronwall {T : ℝ} (hT : 0 ≤ T) {g A η : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hA_cont : ContinuousOn A (Set.Icc 0 T)) (hA_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ A t)
    (hη_cont : ContinuousOn η (Set.Icc 0 T))
    (hη_le : ∀ t ∈ Set.Icc 0 T, η t ≤ g t + ∫ s in (0 : ℝ)..t, A s * η s) :
    ∀ t ∈ Set.Icc 0 T,
      η t ≤ g t + ∫ s in (0 : ℝ)..t, A s * g s * Real.exp (∫ u in s..t, A u) := by
  let g₀ : ℝ → ℝ := fun t ↦ max 0 (g (clampIcc T t))
  let A₀ : ℝ → ℝ := fun t ↦ A (clampIcc T t)
  let η₀ : ℝ → ℝ := fun t ↦ η (clampIcc T t)
  have hg₀_cont : Continuous g₀ := continuous_const.max (continuous_comp_clampIcc hT hg_cont)
  have hA₀_cont : Continuous A₀ := continuous_comp_clampIcc hT hA_cont
  have hη₀_cont : Continuous η₀ := continuous_comp_clampIcc hT hη_cont
  have hA₀_nonneg : ∀ t : ℝ, 0 ≤ A₀ t := fun t ↦ hA_nonneg _ (clampIcc_mem_Icc hT t)
  let z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, A₀ s * η₀ s
  let intA : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, A₀ u
  let fac : ℝ → ℝ := fun t ↦ Real.exp (-intA t)
  let w : ℝ → ℝ := fun t ↦ z t * fac t
  let w' : ℝ → ℝ := fun t ↦ A₀ t * fac t * (η₀ t - z t)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (A₀ t * η₀ t) t := fun t ↦ by
    have hcont : Continuous (fun s ↦ A₀ s * η₀ s) := hA₀_cont.mul hη₀_cont
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hintA_deriv : ∀ t : ℝ, HasDerivAt intA (A₀ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hA₀_cont.intervalIntegrable 0 t)
      hA₀_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hA₀_cont.continuousAt
  have hfac_deriv : ∀ t : ℝ, HasDerivAt fac (-A₀ t * fac t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ -intA s) (-A₀ t) t := (hintA_deriv t).neg
    convert h1.exp using 1
    simp only [fac]
    ring
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ by
    convert (hz_deriv t).mul (hfac_deriv t) using 1
    simp only [w']
    ring
  have hfac_cont : Continuous fac := Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun a b ↦ hA₀_cont.intervalIntegrable a b) 0).neg
  have hw'_cont : Continuous w' := (hA₀_cont.mul hfac_cont).mul
    (hη₀_cont.sub (intervalIntegral.continuous_primitive
      (fun a b ↦ (hA₀_cont.mul hη₀_cont).intervalIntegrable a b) 0))
  have hrhs_cont : Continuous (fun s ↦ A₀ s * fac s * g₀ s) :=
    (hA₀_cont.mul hfac_cont).mul hg₀_cont
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hg₀_eq : ∀ s ∈ Set.Icc 0 T, g₀ s = g s := fun s hsT ↦ by
    simp only [g₀, clampIcc_eq_of_mem_Icc hsT, max_eq_right (hg_nonneg s hsT)]
  have hw_bound : w t ≤ ∫ s in (0 : ℝ)..t, A₀ s * fac s * g₀ s := by
    have hftc : (∫ s in (0 : ℝ)..t, w' s) = w t - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s)
        (hw'_cont.intervalIntegrable 0 t)
    have hw0 : w 0 = 0 := by simp [w, z]
    rw [hw0, sub_zero] at hftc
    rw [← hftc]
    refine intervalIntegral.integral_mono_on ht.1 (hw'_cont.intervalIntegrable 0 t)
      (hrhs_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hη_s : η₀ s - z s ≤ g₀ s := by
      have h1 : η s ≤ g s + z s := by
        have h2 := hη_le s hsT
        have h3 : (∫ u in (0 : ℝ)..s, A₀ u * η₀ u) = ∫ u in (0 : ℝ)..s, A u * η u :=
          intervalIntegral_comp_clampIcc (f := fun u ↦ A u * η u) h0_mem hsT
        linarith
      have hη_eq : η₀ s = η s := by simp [η₀, clampIcc_eq_of_mem_Icc hsT]
      linarith [hg₀_eq s hsT]
    exact mul_le_mul_of_nonneg_left hη_s (mul_nonneg (hA₀_nonneg s) (Real.exp_nonneg _))
  have hz_bound : z t ≤ ∫ s in (0 : ℝ)..t, A₀ s * g₀ s * Real.exp (intA t - intA s) := by
    have hexp_pos : 0 < Real.exp (intA t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hw_bound hexp_pos.le
    have hleft : w t * Real.exp (intA t) = z t := by
      simp only [w, fac]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hright : (∫ s in (0 : ℝ)..t, A₀ s * fac s * g₀ s) * Real.exp (intA t) =
        ∫ s in (0 : ℝ)..t, A₀ s * g₀ s * Real.exp (intA t - intA s) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [fac]
      calc A₀ s * Real.exp (-intA s) * g₀ s * Real.exp (intA t)
          = A₀ s * g₀ s * (Real.exp (-intA s) * Real.exp (intA t)) := by ring
        _ = A₀ s * g₀ s * Real.exp (intA t - intA s) := by
          rw [← Real.exp_add, neg_add_eq_sub]
    linarith
  have hz_eq : z t = ∫ s in (0 : ℝ)..t, A s * η s :=
    intervalIntegral_comp_clampIcc (f := fun s ↦ A s * η s) h0_mem ht
  have hint_eq : (∫ s in (0 : ℝ)..t, A₀ s * g₀ s * Real.exp (intA t - intA s)) =
      ∫ s in (0 : ℝ)..t, A s * g s * Real.exp (∫ u in s..t, A u) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsub : intA t - intA s = ∫ u in s..t, A₀ u :=
      intervalIntegral.integral_interval_sub_left
        (hA₀_cont.intervalIntegrable 0 t) (hA₀_cont.intervalIntegrable 0 s)
    have hinner : (∫ u in s..t, A₀ u) = ∫ u in s..t, A u :=
      intervalIntegral_comp_clampIcc (f := A) hsT ht
    have hA_eq : A₀ s = A s := by simp [A₀, clampIcc_eq_of_mem_Icc hsT]
    rw [hsub, hinner, hA_eq, hg₀_eq s hsT]
  linarith [hη_le t ht]

/-- Constant-kernel Volterra–Gronwall inequality: if `Λ ≥ 0` and
`η t ≤ g t + ∫ s in 0..t, Λ * η s` on `[0, T]`, then
`η t ≤ g t + ∫ s in 0..t, Λ * Real.exp (Λ * (t - s)) * g s` for all `t ∈ [0, T]`. -/
theorem volterra_gronwall_const {T Λ : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) {g η : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hη_cont : ContinuousOn η (Set.Icc 0 T))
    (hη_le : ∀ t ∈ Set.Icc 0 T, η t ≤ g t + ∫ s in (0 : ℝ)..t, Λ * η s) :
    ∀ t ∈ Set.Icc 0 T,
      η t ≤ g t + ∫ s in (0 : ℝ)..t, Λ * Real.exp (Λ * (t - s)) * g s := by
  intro t ht
  have hvg := volterra_gronwall hT hg_cont hg_nonneg continuousOn_const
    (fun _ _ ↦ hΛ) hη_cont hη_le t ht
  refine hvg.trans_eq ?_
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) Λ]
  ring

/-- Exponential supremum bound from the constant-kernel Volterra–Gronwall inequality:
if `0 ≤ Λ`, `η t ≤ g t + ∫ s in 0..t, Λ * η s` on `[0, T]`, and `g s ≤ G` on `[0, t]`,
then `η t ≤ Real.exp (Λ * t) * G`. -/
theorem volterra_gronwall_const_le_exp {T Λ G : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    {g η : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hη_cont : ContinuousOn η (Set.Icc 0 T))
    (hη_le : ∀ t ∈ Set.Icc 0 T, η t ≤ g t + ∫ s in (0 : ℝ)..t, Λ * η s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hg_le : ∀ s ∈ Set.Icc 0 t, g s ≤ G) :
    η t ≤ Real.exp (Λ * t) * G := by
  have h1 := volterra_gronwall_const hT hΛ hg_cont hg_nonneg hη_cont hη_le t ht
  have hgt : g t ≤ G := hg_le t ⟨ht.1, le_rfl⟩
  have hcont_ker : Continuous (fun s ↦ Λ * Real.exp (Λ * (t - s))) := by fun_prop
  have hcont_lhs : ContinuousOn (fun s ↦ Λ * Real.exp (Λ * (t - s)) * g s) (Set.Icc 0 t) :=
    hcont_ker.continuousOn.mul (hg_cont.mono (Set.Icc_subset_Icc le_rfl ht.2))
  have hint_le : (∫ s in (0 : ℝ)..t, Λ * Real.exp (Λ * (t - s)) * g s) ≤
      (∫ s in (0 : ℝ)..t, Λ * Real.exp (Λ * (t - s))) * G := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on ht.1 (hcont_lhs.intervalIntegrable_of_Icc ht.1)
      ((hcont_ker.mul continuous_const).intervalIntegrable 0 t) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left (hg_le s hs)
      (mul_nonneg hΛ (Real.exp_nonneg _))
  have hint_eval : (∫ s in (0 : ℝ)..t, Λ * Real.exp (Λ * (t - s))) = Real.exp (Λ * t) - 1 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ -Real.exp (Λ * (t - u))) (Λ * Real.exp (Λ * (t - s))) s := by
      intro s _
      have hd1 : HasDerivAt (fun u ↦ Λ * (t - u)) (-Λ) s := by
        convert ((hasDerivAt_id s).const_sub t).const_mul Λ using 1
        · simp only [id]
        · ring
      convert hd1.exp.neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_ker.intervalIntegrable 0 t)]
    simp [sub_self, sub_zero]
    linarith
  rw [hint_eval] at hint_le
  nlinarith

/-! ### General POD ROM Error Differential Equation, Integral Identity, and Exponential Bound -/

/-- The complementary linear operator `I - P` for a continuous linear projector `P`. -/
@[expose] noncomputable def podOrthProject {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - P

/-- Unfolding lemma for `podOrthProject`. -/
theorem podOrthProject_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) :
    podOrthProject P = ContinuousLinearMap.id ℝ E - P := rfl

/-- Pointwise evaluation of `podOrthProject P`. -/
@[simp]
theorem podOrthProject_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (v : E) :
    podOrthProject P v = v - P v := rfl

/-- Decomposition of any vector `v` into `P v + (I - P) v`. -/
theorem add_podOrthProject_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (v : E) :
    P v + podOrthProject P v = v := by
  simp

/-- Approximation error `e t = x t - xP t` between a full-order trajectory `x` and a reduced-order
prolongation `xP`. -/
@[expose] def podError {E : Type*} [Sub E] (x xP : ℝ → E) (t : ℝ) : E :=
  x t - xP t

/-- Function-level definition of `podError`. -/
theorem podError_def {E : Type*} [Sub E] (x xP : ℝ → E) :
    podError x xP = fun t ↦ x t - xP t := rfl

/-- Pointwise evaluation of `podError x xP`. -/
@[simp]
theorem podError_apply {E : Type*} [Sub E] (x xP : ℝ → E) (t : ℝ) :
    podError x xP t = x t - xP t := rfl

/-- Initial value of the POD ROM error when `xP 0 = P (x 0)`. -/
theorem pod_error_initial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} {x xP : ℝ → E} (hxP0 : xP 0 = P (x 0)) :
    podError x xP 0 = podOrthProject P (x 0) := by
  simp [hxP0]

/-- Differential equation satisfied by the POD ROM error `e t = x t - xP t`:
`e'(t) = P (f (x t) t - f (xP t) t) + (I - P) (f (x t) t)`. -/
theorem pod_error_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (f (x t) t) t)
    (hxP : HasDerivAt xP (P (f (xP t) t)) t) :
    HasDerivAt (podError x xP)
      (P (f (x t) t - f (xP t) t) + podOrthProject P (f (x t) t)) t := by
  rw [podError_def]
  convert hx.sub hxP using 1
  simp only [map_sub, podOrthProject_apply]
  abel

/-- Expanded integral representation of the POD ROM error obtained by integrating the error ODE
from `0` to `t`. -/
theorem pod_error_integral_expanded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) t) t)
    (hxP0 : xP 0 = P (x 0))
    (hxP : ∀ t ∈ Set.Icc 0 T, HasDerivAt xP (P (f (xP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (x s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ P (f (x s) s - f (xP s) s)) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    podError x xP t =
      podOrthProject P (x 0) + (∫ s in (0 : ℝ)..t, podOrthProject P (f (x s) s)) +
        ∫ s in (0 : ℝ)..t, P (f (x s) s - f (xP s) s) := by
  have _ := hT
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have h1_cont : ContinuousOn (fun s ↦ P (f (x s) s - f (xP s) s)) (Set.uIcc 0 t) :=
    hPf_cont.mono hsub
  have h2_cont : ContinuousOn (fun s ↦ podOrthProject P (f (x s) s)) (Set.uIcc 0 t) :=
    ((podOrthProject P).continuous.comp_continuousOn hf_cont).mono hsub
  have hsum_int : IntervalIntegrable
      (fun s ↦ P (f (x s) s - f (xP s) s) + podOrthProject P (f (x s) s)) volume 0 t :=
    (h1_cont.add h2_cont).intervalIntegrable
  have hftc : (∫ s in (0 : ℝ)..t,
      (P (f (x s) s - f (xP s) s) + podOrthProject P (f (x s) s))) =
      podError x xP t - podError x xP 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ pod_error_hasDerivAt (hx s (hsub hs)) (hxP s (hsub hs))) hsum_int
  rw [intervalIntegral.integral_add h1_cont.intervalIntegrable h2_cont.intervalIntegrable,
    pod_error_initial hxP0] at hftc
  have heq : podError x xP t =
      podError x xP t - podOrthProject P (x 0) + podOrthProject P (x 0) := by
    abel
  rw [heq, ← hftc]
  abel

/-- Integral identity for the POD ROM error:
`e t = (I - P) (x t) + ∫ s in 0..t, P (f (x s) s - f (xP s) s)`. -/
theorem pod_error_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) t) t)
    (hxP0 : xP 0 = P (x 0))
    (hxP : ∀ t ∈ Set.Icc 0 T, HasDerivAt xP (P (f (xP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (x s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ P (f (x s) s - f (xP s) s)) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    podError x xP t =
      podOrthProject P (x t) + ∫ s in (0 : ℝ)..t, P (f (x s) s - f (xP s) s) := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have horth_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ podOrthProject P (x u)) (podOrthProject P (f (x s) s)) s :=
    fun s hs ↦ (podOrthProject P).hasFDerivAt.comp_hasDerivAt s (hx s (hsub hs))
  have horth_cont : ContinuousOn (fun s ↦ podOrthProject P (f (x s) s)) (Set.uIcc 0 t) :=
    ((podOrthProject P).continuous.comp_continuousOn hf_cont).mono hsub
  have horth_int : (∫ s in (0 : ℝ)..t, podOrthProject P (f (x s) s)) =
      podOrthProject P (x t) - podOrthProject P (x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt horth_deriv horth_cont.intervalIntegrable
  rw [pod_error_integral_expanded hT hx hxP0 hxP hf_cont hPf_cont ht, horth_int]
  abel

/-- Mean-value Lipschitz estimate for the projected nonlinearity difference along the line segment
between `xP s` and `x s`. -/
theorem norm_proj_sub_le_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E} {s Λ : ℝ}
    (hf_diff : ∀ z ∈ segment ℝ (xP s) (x s), DifferentiableAt ℝ (fun y ↦ f y s) z)
    (hJ_bound : ∀ z ∈ segment ℝ (xP s) (x s), ‖P.comp (fderiv ℝ (fun y ↦ f y s) z)‖ ≤ Λ) :
    ‖P (f (x s) s - f (xP s) s)‖ ≤ Λ * ‖podError x xP s‖ := by
  have hconv : Convex ℝ (segment ℝ (xP s) (x s)) := convex_segment (xP s) (x s)
  have hderiv : ∀ z ∈ segment ℝ (xP s) (x s),
      HasFDerivWithinAt (fun y ↦ P (f y s)) (P.comp (fderiv ℝ (fun y ↦ f y s) z))
        (segment ℝ (xP s) (x s)) z := fun z hz ↦
    (P.hasFDerivAt.comp z (hf_diff z hz).hasFDerivAt).hasFDerivWithinAt
  have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hJ_bound
    (left_mem_segment ℝ (xP s) (x s)) (right_mem_segment ℝ (xP s) (x s))
  simpa only [← map_sub, podError_apply] using hmvt

/-- Intermediate norm inequality for the POD ROM error before applying the Lipschitz bound. -/
theorem norm_pod_error_le_integral_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) t) t)
    (hxP0 : xP 0 = P (x 0))
    (hxP : ∀ t ∈ Set.Icc 0 T, HasDerivAt xP (P (f (xP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (x s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ P (f (x s) s - f (xP s) s)) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖podError x xP t‖ ≤
      ‖podOrthProject P (x t)‖ + ∫ s in (0 : ℝ)..t, ‖P (f (x s) s - f (xP s) s)‖ := by
  rw [pod_error_integral_eq hT hx hxP0 hxP hf_cont hPf_cont ht]
  refine (norm_add_le _ _).trans ?_
  gcongr
  exact intervalIntegral.norm_integral_le_integral_norm ht.1

/-- Volterra-type integral norm inequality for the POD ROM error:
`‖e t‖ ≤ ‖(I - P) (x t)‖ + Λ * ∫ s in 0..t, ‖e s‖`. -/
theorem norm_pod_error_le_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T Λ : ℝ} (hT : 0 ≤ T) {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) t) t)
    (hxP0 : xP 0 = P (x 0))
    (hxP : ∀ t ∈ Set.Icc 0 T, HasDerivAt xP (P (f (xP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (x s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ P (f (x s) s - f (xP s) s)) (Set.Icc 0 T))
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖P (f (x s) s - f (xP s) s)‖ ≤ Λ * ‖podError x xP s‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖podError x xP t‖ ≤ ‖podOrthProject P (x t)‖ + Λ * ∫ s in (0 : ℝ)..t, ‖podError x xP s‖ := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    HasDerivAt.continuousOn fun s hs ↦ hx s hs
  have hxP_cont : ContinuousOn xP (Set.Icc 0 T) :=
    HasDerivAt.continuousOn fun s hs ↦ hxP s hs
  have he_cont : ContinuousOn (fun s ↦ Λ * ‖podError x xP s‖) (Set.Icc 0 T) :=
    continuousOn_const.mul (hx_cont.sub hxP_cont).norm
  have h1 := norm_pod_error_le_integral_norm hT hx hxP0 hxP hf_cont hPf_cont ht
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
  have h2 : (∫ s in (0 : ℝ)..t, ‖P (f (x s) s - f (xP s) s)‖) ≤
      Λ * ∫ s in (0 : ℝ)..t, ‖podError x xP s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      ((hPf_cont.norm.mono hsub).intervalIntegrable_of_Icc ht.1)
      ((he_cont.mono hsub).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
    exact hLip s (hsub hs)
  linarith

/-- Exponential error bound for the general POD ROM: if `0 ≤ Λ` and
`‖(I - P) (x s)‖ ≤ G` for all `s ∈ [0, t]`, then `‖e t‖ ≤ Real.exp (Λ * t) * G`. -/
theorem norm_pod_error_le_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T Λ G : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    {P : E →L[ℝ] E} {f : E → ℝ → E} {x xP : ℝ → E}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) t) t)
    (hxP0 : xP 0 = P (x 0))
    (hxP : ∀ t ∈ Set.Icc 0 T, HasDerivAt xP (P (f (xP t) t)) t)
    (hf_cont : ContinuousOn (fun s ↦ f (x s) s) (Set.Icc 0 T))
    (hPf_cont : ContinuousOn (fun s ↦ P (f (x s) s - f (xP s) s)) (Set.Icc 0 T))
    (hLip : ∀ s ∈ Set.Icc 0 T, ‖P (f (x s) s - f (xP s) s)‖ ≤ Λ * ‖podError x xP s‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hg_le : ∀ s ∈ Set.Icc 0 t, ‖podOrthProject P (x s)‖ ≤ G) :
    ‖podError x xP t‖ ≤ Real.exp (Λ * t) * G := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    HasDerivAt.continuousOn fun s hs ↦ hx s hs
  have hxP_cont : ContinuousOn xP (Set.Icc 0 T) :=
    HasDerivAt.continuousOn fun s hs ↦ hxP s hs
  have hg_cont : ContinuousOn (fun s ↦ ‖podOrthProject P (x s)‖) (Set.Icc 0 T) :=
    ((podOrthProject P).continuous.comp_continuousOn hx_cont).norm
  have hη_cont : ContinuousOn (fun s ↦ ‖podError x xP s‖) (Set.Icc 0 T) :=
    (hx_cont.sub hxP_cont).norm
  refine volterra_gronwall_const_le_exp hT hΛ hg_cont (fun _ _ ↦ norm_nonneg _) hη_cont
    (fun s hs ↦ ?_) ht hg_le
  simpa only [intervalIntegral.integral_const_mul] using
    norm_pod_error_le_integral hT hx hxP0 hxP hf_cont hPf_cont hLip hs

end Papers.arxiv_1501_02004
