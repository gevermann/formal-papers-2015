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

public import Papers.arxiv_1506_03582.PeriodicModels
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Flat Nonlinear Non-Vacuity Witness for 1D Periodic Models

This module constructs a concrete non-flat, genuinely nonlinear interaction witness on `ℤ`
(`arXiv:1506.03582v1`, Section 3.1) under standard Lean axioms, showing that the hypotheses of
Theorem 14 (`isGroundState_periodic1D_of_finiteRange`) and Theorem 10
(`isGroundState_of_isFoliation`) are jointly satisfiable.

Using the smooth circle lift `witnessPsi x = x + (1 / (4π)) sin(2π x)`, its inverse
`witnessPsiInv`, the non-flat `1`-periodic hull function `witnessHull θ = witnessPsiInv θ - θ`,
and the nearest-neighbor periodic potential `witnessHPer ω 1 x = (1 / 2)(ψ(x₀) - ψ(x₁) + ω)²`,
we verify `IsDiagonallyPeriodic1D`, `IsFerromagnetic`, `IsFerromagneticTransitive`,
`IsSummableInteraction`, `IsStrictFoliation`, `IsCoerciveInteraction`,
`IsFiniteSetCoerciveInteraction`, and `IsGroundState` simultaneously.

## Main declarations

* `Papers.arxiv_1506_03582.witnessPsi` / `witnessPsiInv`: smooth circle lift
  `ψ(x) = x + (1 / (4π)) sin(2π x)` and its inverse.
* `Papers.arxiv_1506_03582.witnessHull`: non-flat `1`-periodic hull function `ψ⁻¹(θ) - θ`.
* `Papers.arxiv_1506_03582.witnessHPer`: finite-range nearest-neighbor nonlinear periodic
  interaction family.
* `Papers.arxiv_1506_03582.witness_isCoercive` / `witness_isFiniteSetCoercive`: single-site
  and finite-subset coercivity for `periodic1DPotential (witnessHPer ω)`.
* `Papers.arxiv_1506_03582.witness_periodic1D_nonvacuity`: simultaneous non-vacuity witness
  verifying all hypotheses and conclusions of Theorem 14
  (`isGroundState_periodic1D_of_finiteRange`), Theorem 10 (`isGroundState_of_isFoliation`),
  `IsStrictFoliation`, `IsCoerciveInteraction`, and `IsFiniteSetCoerciveInteraction`.

## Source correspondence

* `paper5.tex`, lines 867–935 (Section 3.1, Theorem 14).
-/

public section

namespace Papers.arxiv_1506_03582

open Filter Topology Set

section NonVacuityWitness

/-- Explicit smooth nonlinear circle lift `ψ(x) = x + (1 / (4π)) sin(2π x)`. -/
noncomputable def witnessPsi (x : ℝ) : ℝ :=
  x + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x)

theorem witnessPsi_def (x : ℝ) :
    witnessPsi x = x + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x) := by rfl

/-- Derivative formula `ψ'(x) = 1 + (1 / 2) cos(2π x)`. -/
theorem hasDerivAt_witnessPsi (x : ℝ) :
    HasDerivAt witnessPsi (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hadd := (hasDerivAt_id' x).add
    (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin).const_mul (1 / (4 * Real.pi)))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : 1 + 1 / (4 * Real.pi) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) =
      1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) := by field_simp [hpi]; ring
  rw [hval] at hadd
  refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  exact witnessPsi_def y

theorem contDiff_witnessPsi {n : WithTop ℕ∞} : ContDiff ℝ n witnessPsi := by
  rw [show witnessPsi = fun x : ℝ ↦ x + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x) from
    funext witnessPsi_def]
  exact contDiff_id.add (contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

theorem deriv_witnessPsi_ge (x : ℝ) : (1 / 2 : ℝ) ≤ deriv witnessPsi x := by
  rw [(hasDerivAt_witnessPsi x).deriv]
  linarith [show -1 ≤ Real.cos (2 * Real.pi * x) by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]]

theorem strictMono_witnessPsi : StrictMono witnessPsi :=
  strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le (by norm_num) (deriv_witnessPsi_ge x)

theorem witnessPsi_add_one (x : ℝ) : witnessPsi (x + 1) = witnessPsi x + 1 := by
  rw [witnessPsi_def, witnessPsi_def,
    show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  ring

theorem witnessPsi_sub_bound (x : ℝ) : |witnessPsi x - x| ≤ 1 / (4 * Real.pi) := by
  rw [witnessPsi_def, show x + 1 / (4 * Real.pi) * Real.sin (2 * Real.pi * x) - x =
    1 / (4 * Real.pi) * Real.sin (2 * Real.pi * x) by ring, abs_mul]
  have hsin : |Real.sin (2 * Real.pi * x)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]
  have hpos : 0 ≤ 1 / (4 * Real.pi) := by positivity
  rw [abs_of_nonneg hpos]; exact mul_le_of_le_one_right hpos hsin

private theorem abs_sub_le_witnessPsi_sub_add (a b : ℝ) :
    |a - b| ≤ |witnessPsi a - witnessPsi b| + 1 / (2 * Real.pi) := by
  have h1 := witnessPsi_sub_bound a
  have h2 := witnessPsi_sub_bound b
  have heq : a - b = (witnessPsi a - witnessPsi b) - (witnessPsi a - a) + (witnessPsi b - b) := by
    ring
  rw [heq]
  have hpi : 1 / (4 * Real.pi) + 1 / (4 * Real.pi) = 1 / (2 * Real.pi) := by ring
  calc |(witnessPsi a - witnessPsi b) - (witnessPsi a - a) + (witnessPsi b - b)|
      ≤ |(witnessPsi a - witnessPsi b) - (witnessPsi a - a)| + |witnessPsi b - b| :=
        abs_add_le _ _
    _ ≤ (|witnessPsi a - witnessPsi b| + |witnessPsi a - a|) + |witnessPsi b - b| := by
        gcongr
        exact (abs_sub_le _ 0 _).trans (by rw [sub_zero, zero_sub, abs_neg])
    _ ≤ |witnessPsi a - witnessPsi b| + 1 / (2 * Real.pi) := by linarith

theorem surjective_witnessPsi : Function.Surjective witnessPsi := by
  intro y
  have htop : Tendsto witnessPsi atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by
      simp only [id_eq]; linarith [(abs_le.mp (witnessPsi_sub_bound x)).1])
      ((tendsto_id : Tendsto id atTop atTop).atTop_add
        (tendsto_const_nhds (x := -(1 / (4 * Real.pi)))))
  have hbot : Tendsto witnessPsi atBot atBot :=
    tendsto_atBot_mono (fun x ↦ by
      simp only [id_eq]; linarith [(abs_le.mp (witnessPsi_sub_bound x)).2])
      ((tendsto_id : Tendsto id atBot atBot).atBot_add
        (tendsto_const_nhds (x := 1 / (4 * Real.pi))))
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp hbot y).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp htop y).exists
  obtain ⟨x, _, hx⟩ := intermediate_value_uIcc
    (contDiff_witnessPsi (n := 1)).continuous.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨ha, hb⟩))
  exact ⟨x, hx⟩

theorem bijective_witnessPsi : Function.Bijective witnessPsi :=
  ⟨strictMono_witnessPsi.injective, surjective_witnessPsi⟩

/-- Inverse diffeomorphism `ψ⁻¹` via `Function.surjInv surjective_witnessPsi`. -/
noncomputable def witnessPsiInv (θ : ℝ) : ℝ :=
  Function.surjInv surjective_witnessPsi θ

theorem witnessPsiInv_def (θ : ℝ) :
    witnessPsiInv θ = Function.surjInv surjective_witnessPsi θ := by rfl

@[simp]
theorem witnessPsi_witnessPsiInv (θ : ℝ) : witnessPsi (witnessPsiInv θ) = θ :=
  Function.surjInv_eq surjective_witnessPsi θ

@[simp]
theorem witnessPsiInv_witnessPsi (x : ℝ) : witnessPsiInv (witnessPsi x) = x :=
  Function.leftInverse_surjInv bijective_witnessPsi x

theorem strictMono_witnessPsiInv : StrictMono witnessPsiInv := fun _ _ hθ ↦ by
  rw [← strictMono_witnessPsi.lt_iff_lt, witnessPsi_witnessPsiInv, witnessPsi_witnessPsiInv]
  exact hθ

theorem continuous_witnessPsiInv : Continuous witnessPsiInv :=
  strictMono_witnessPsiInv.monotone.continuous_of_surjective fun x ↦ ⟨witnessPsi x, by simp⟩

theorem witnessPsiInv_add_one (θ : ℝ) : witnessPsiInv (θ + 1) = witnessPsiInv θ + 1 := by
  apply strictMono_witnessPsi.injective
  rw [witnessPsi_witnessPsiInv, witnessPsi_add_one, witnessPsi_witnessPsiInv]

/-- Non-flat `1`-periodic hull function `h(θ) = ψ⁻¹(θ) - θ`. -/
noncomputable def witnessHull (θ : ℝ) : ℝ := witnessPsiInv θ - θ

theorem witnessHull_def (θ : ℝ) : witnessHull θ = witnessPsiInv θ - θ := by rfl

theorem continuous_witnessHull : Continuous witnessHull := by
  rw [show witnessHull = fun θ ↦ witnessPsiInv θ - θ from funext witnessHull_def]
  exact continuous_witnessPsiInv.sub continuous_id

theorem periodic_witnessHull : Function.Periodic witnessHull 1 := fun θ ↦ by
  rw [witnessHull_def, witnessHull_def, witnessPsiInv_add_one]; ring

@[simp]
theorem add_witnessHull_eq (θ : ℝ) : θ + witnessHull θ = witnessPsiInv θ := by
  rw [witnessHull_def]; ring

theorem strictMono_add_witnessHull : StrictMono fun θ : ℝ ↦ θ + witnessHull θ := by
  simpa only [add_witnessHull_eq] using strictMono_witnessPsiInv

/-- `witnessHull` is not identically zero (`witnessHull (1/4 + 1/(4π)) = -1/(4π) ≠ 0`). -/
theorem witnessHull_ne_zero : ∃ θ : ℝ, witnessHull θ ≠ 0 := by
  let θ₀ : ℝ := 1 / 4 + 1 / (4 * Real.pi)
  refine ⟨θ₀, ?_⟩
  have hψ : witnessPsi (1 / 4) = θ₀ := by
    rw [witnessPsi_def, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    dsimp [θ₀]; ring
  rw [witnessHull_def]; nth_rw 1 [← hψ]; rw [witnessPsiInv_witnessPsi]
  rw [show (1 / 4 : ℝ) - θ₀ = -(1 / (4 * Real.pi)) by dsimp [θ₀]; ring]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact neg_ne_zero.mpr (one_div_ne_zero (by positivity))

/-- Nearest-neighbor nonlinear periodic interaction family
`H_1(x) = (1 / 2)(ψ(x₀) - ψ(x₁) + ω)²` and `H_L = 0` for `L ≠ 1`. -/
noncomputable def witnessHPer (ω : ℝ) : (L : ℕ) → (Fin (L + 1) → ℝ) → ℝ
  | 1, x => (1 / 2 : ℝ) * (witnessPsi (x 0) - witnessPsi (x 1) + ω) ^ 2
  | _, _ => 0

theorem witnessHPer_one (ω : ℝ) (x : Fin 2 → ℝ) :
    witnessHPer ω 1 x = (1 / 2 : ℝ) * (witnessPsi (x 0) - witnessPsi (x 1) + ω) ^ 2 := by rfl

theorem witnessHPer_ne_one (ω : ℝ) {L : ℕ} (hL : L ≠ 1) : witnessHPer ω L = 0 := by
  match L with
  | 0 => rfl
  | 1 => exact False.elim (hL rfl)
  | _ + 2 => rfl

theorem witnessHPer_isDiagonallyPeriodic1D (ω : ℝ) : IsDiagonallyPeriodic1D (witnessHPer ω) := by
  rw [isDiagonallyPeriodic1D_iff]
  intro L x
  match L with
  | 0 => rfl
  | 1 => simp only [witnessHPer_one, witnessPsi_add_one]; congr 2; ring
  | _ + 2 => rfl

theorem witnessHPer_contDiff (ω : ℝ) (L : ℕ) : ContDiff ℝ 2 (witnessHPer ω L) := by
  match L with
  | 0 => exact contDiff_const
  | 1 =>
    rw [show witnessHPer ω 1 = fun x : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * (witnessPsi (x 0) - witnessPsi (x 1) + ω) ^ 2 from
      funext (witnessHPer_one ω)]
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
    exact contDiff_const.mul
      ((((contDiff_witnessPsi.comp p0.contDiff).sub
        (contDiff_witnessPsi.comp p1.contDiff)).add contDiff_const).pow 2)
  | _ + 2 => exact contDiff_const

private theorem deriv_half_sq {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (f t) ^ 2) 0 = f 0 * f' := by
  have hsq : HasDerivAt (fun t : ℝ ↦ f t * f t) (f' * f 0 + f 0 * f') 0 := hf.mul hf
  have hhalf : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (f t) ^ 2)
      ((1 / 2 : ℝ) * (f' * f 0 + f 0 * f')) 0 :=
    (hsq.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [sq])
  rw [hhalf.deriv]; ring

private theorem coordPartialDeriv_witnessHPer_zero (ω : ℝ) (x : Fin 2 → ℝ) :
    coordPartialDeriv (witnessHPer ω 1) 0 x =
      (witnessPsi (x 0) - witnessPsi (x 1) + ω) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) := by
  rw [coordPartialDeriv_def]
  have heq : (fun t : ℝ ↦ witnessHPer ω 1 (x + t • Pi.single 0 (1 : ℝ))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (witnessPsi (x 0 + t) - witnessPsi (x 1) + ω) ^ 2 := by
    ext t; rw [witnessHPer_one]; simp
  rw [heq]
  have haff : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
  have hcomp := (hasDerivAt_witnessPsi (x 0 + 0)).comp 0 haff
  simp only [add_zero, mul_one] at hcomp
  have hf_raw := (hcomp.sub_const (witnessPsi (x 1))).add_const ω
  have hf : HasDerivAt (fun t : ℝ ↦ witnessPsi (x 0 + t) - witnessPsi (x 1) + ω)
      (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) 0 :=
    hf_raw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
  simpa only [add_zero] using deriv_half_sq hf

private theorem coordPartialDeriv_witnessHPer_one (ω : ℝ) (x : Fin 2 → ℝ) :
    coordPartialDeriv (witnessHPer ω 1) 1 x =
      -(witnessPsi (x 0) - witnessPsi (x 1) + ω) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 1)) := by
  rw [coordPartialDeriv_def]
  have heq : (fun t : ℝ ↦ witnessHPer ω 1 (x + t • Pi.single 1 (1 : ℝ))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (witnessPsi (x 0) - witnessPsi (x 1 + t) + ω) ^ 2 := by
    ext t; rw [witnessHPer_one]; simp
  rw [heq]
  have haff : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hcomp := (hasDerivAt_witnessPsi (x 1 + 0)).comp 0 haff
  simp only [add_zero, mul_one] at hcomp
  have hf_raw := ((hasDerivAt_const (0 : ℝ) (witnessPsi (x 0))).sub hcomp).add_const ω
  have hf : HasDerivAt (fun t : ℝ ↦ witnessPsi (x 0) - witnessPsi (x 1 + t) + ω)
      (-(1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 1))) 0 :=
    (hf_raw.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv (by ring)
  simpa only [add_zero] using (deriv_half_sq hf).trans (by ring)

private theorem coordSecondPartialDeriv_witnessHPer_01 (ω : ℝ) (x : Fin 2 → ℝ) :
    coordSecondPartialDeriv (witnessHPer ω 1) 0 1 x =
      -((1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 1))) := by
  rw [coordSecondPartialDeriv_def]
  have heq : (fun s : ℝ ↦ coordPartialDeriv (witnessHPer ω 1) 0 (x + s • Pi.single 1 (1 : ℝ))) =
      fun s : ℝ ↦ (witnessPsi (x 0) - witnessPsi (x 1 + s) + ω) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) := by
    ext s; rw [coordPartialDeriv_witnessHPer_zero]; simp
  rw [heq]
  have haff : HasDerivAt (fun s : ℝ ↦ x 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hcomp := (hasDerivAt_witnessPsi (x 1 + 0)).comp 0 haff
  simp only [add_zero, mul_one] at hcomp
  have hm_raw :=
    (((hasDerivAt_const (0 : ℝ) (witnessPsi (x 0))).sub hcomp).add_const ω).mul_const
      (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0))
  have hm : HasDerivAt (fun s : ℝ ↦ (witnessPsi (x 0) - witnessPsi (x 1 + s) + ω) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)))
      (-(1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 1)) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0))) 0 :=
    (hm_raw.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).congr_deriv (by ring)
  rw [hm.deriv]; ring

theorem witnessHPer_strictNN (ω : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (witnessHPer ω 1) 0 1 x ≤ -η := by
  refine ⟨1 / 4, by norm_num, fun x ↦ ?_⟩
  rw [coordSecondPartialDeriv_witnessHPer_01]
  have hc0 : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0) := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x 0)]
  have hc1 : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 1) := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x 1)]
  nlinarith

theorem witnessHPer_ferromagnetic (ω : ℝ) :
    ∀ (L : ℕ) (i j : Fin (L + 1)) (x : Fin (L + 1) → ℝ),
      i ≠ j → coordSecondPartialDeriv (witnessHPer ω L) i j x ≤ 0 := by
  intro L i j x hij
  match L with
  | 0 => exact False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))
  | 1 =>
    obtain ⟨η, hη, hbound⟩ := witnessHPer_strictNN ω
    have h01 : coordSecondPartialDeriv (witnessHPer ω 1) 0 1 x ≤ 0 :=
      le_trans (hbound x) (by linarith)
    have h10 : coordSecondPartialDeriv (witnessHPer ω 1) 1 0 x ≤ 0 := by
      rw [coordSecondPartialDeriv_comm (witnessHPer_contDiff ω 1) 1 0 x]; exact h01
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact h01 | exact h10
  | _ + 2 => rw [witnessHPer_ne_one ω (by omega), coordSecondPartialDeriv_zero]

theorem witness_hullEulerLagrange (ω : ℝ) (θ : ℝ) :
    SummableHullEulerLagrange (witnessHPer ω) ω witnessHull θ ∧
      hullEulerLagrangeOp (witnessHPer ω) ω witnessHull θ = 0 := by
  obtain ⟨hSum, hEq⟩ := hullEulerLagrangeOp_eq_sum_of_finiteRange
    (fun L hL ↦ witnessHPer_ne_one ω (by omega)) ω witnessHull θ (L₀ := 2)
  refine ⟨hSum, ?_⟩; rw [hEq]
  refine Finset.sum_eq_zero fun L hL ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hullEulerLagrangeTerm_def]
  have hL_lt := Finset.mem_range.mp hL
  dsimp only
  rcases (by omega : L = 0 ∨ L = 1) with rfl | rfl
  · rw [witnessHPer_ne_one ω (by decide), coordPartialDeriv_zero]
  · have hvec : ∀ m : Fin 2, witnessPsi (hullClusterVec ω witnessHull θ 1 j m) =
        θ + ω * ((m.1 : ℝ) - (j.1 : ℝ)) := fun m ↦ by
      rw [hullClusterVec_apply, add_witnessHull_eq, witnessPsi_witnessPsiInv]
    have hdiff : witnessPsi (hullClusterVec ω witnessHull θ 1 j 0) -
        witnessPsi (hullClusterVec ω witnessHull θ 1 j 1) + ω = 0 := by
      rw [hvec 0, hvec 1]; simp; ring
    fin_cases j <;> dsimp at hdiff ⊢
    · rw [coordPartialDeriv_witnessHPer_zero, hdiff, zero_mul]
    · rw [coordPartialDeriv_witnessHPer_one, hdiff, neg_zero, zero_mul]

private theorem witness_cluster_ground_zero (ω : ℝ) (β : ℝ) (B : Finset ℤ) :
    periodic1DPotential (witnessHPer ω) B (B.restrict (hullConfig1D ω witnessHull β)) = 0 := by
  by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
  · obtain ⟨k, L, rfl⟩ := hIcc; rw [periodic1DPotential_Icc]
    match L with
    | 0 => rw [witnessHPer_ne_one ω (by decide)]; rfl
    | 1 =>
      rw [witnessHPer_one]
      have h0 : witnessPsi (hullConfig1D ω witnessHull β (k + ((0 : Fin 2).1 : ℤ))) =
          ω * (k : ℝ) + β := by simp [hullConfig1D_apply]
      have h1 : witnessPsi (hullConfig1D ω witnessHull β (k + ((1 : Fin 2).1 : ℤ))) =
          ω * ((k : ℝ) + 1) + β := by simp [hullConfig1D_apply]
      simp only [Finset.restrict, h0, h1]; ring
    | _ + 2 => rw [witnessHPer_ne_one ω (by omega)]; rfl
  · push Not at hIcc; rw [periodic1DPotential_eq_zero_of_not_Icc _ hIcc]; rfl

private theorem witness_cluster_nonneg (ω : ℝ) (B : Finset ℤ) (w : B → ℝ) :
    0 ≤ periodic1DPotential (witnessHPer ω) B w := by
  by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
  · obtain ⟨k, L, rfl⟩ := hIcc; rw [periodic1DPotential_Icc]
    match L with
    | 0 => rw [witnessHPer_ne_one ω (by decide)]; rfl
    | 1 => rw [witnessHPer_one]; positivity
    | _ + 2 => rw [witnessHPer_ne_one ω (by omega)]; rfl
  · push Not at hIcc; rw [periodic1DPotential_eq_zero_of_not_Icc _ hIcc]; rfl

private theorem tendsto_half_sq_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (K M₀ C : ℝ) (hM₀ : 0 < M₀) :
    Tendsto (fun x : E ↦ (1 / 2 : ℝ) * (max (‖x‖ - K) 0 / M₀) ^ 2 - C)
      (cocompact E) atTop := by
  have h0 : Tendsto (fun x : E ↦ ‖x‖ - K) (cocompact E) atTop := by
    simp_rw [sub_eq_add_neg]
    exact (tendsto_norm_cocompact_atTop (E := E)).atTop_add (tendsto_const_nhds (x := -K))
  have h1 : Tendsto (fun x : E ↦ max (‖x‖ - K) 0 / M₀) (cocompact E) atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_atTop_mono (fun _ ↦ le_max_left _ _) h0).atTop_mul_const (inv_pos.mpr hM₀)
  have h2 := ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact h2.atTop_add (tendsto_const_nhds (x := -C))

theorem witness_isCoercive (ω : ℝ) :
    IsCoerciveInteraction (periodic1DPotential (witnessHPer ω)) (hullConfig1D ω witnessHull) := by
  rw [isCoerciveInteraction_iff]; intro β φ _ i hi_supp
  let S_i : Finset {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty} :=
    {⟨Finset.Icc i (i + 1), ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hi_supp⟩⟩,
     ⟨Finset.Icc (i - 1) i, ⟨i, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hi_supp⟩⟩}
  have hvanish : ∀ (t : ℝ) (B : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty}),
      B ∉ S_i →
        periodic1DPotential (witnessHPer ω) B.1
            (B.1.restrict (hullConfig1D ω witnessHull β + φ + t • kroneckerDelta i)) -
          periodic1DPotential (witnessHPer ω) B.1
            (B.1.restrict (hullConfig1D ω witnessHull β + φ)) = 0 := by
    intro t ⟨B, _⟩ hB_not
    by_cases hiB : i ∈ B
    · by_cases hIcc : ∃ k : ℤ, B = Finset.Icc k (k + 1)
      · obtain ⟨k, rfl⟩ := hIcc; rw [Finset.mem_Icc] at hiB
        exfalso; apply hB_not
        rcases (by omega : k = i ∨ k = i - 1) with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (Subtype.ext (by dsimp only; rw [sub_add_cancel])))
      · push Not at hIcc
        have hzero : periodic1DPotential (witnessHPer ω) B = 0 := by
          by_cases hIcc' : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
          · obtain ⟨k, L, rfl⟩ := hIcc'
            have hL1 : L ≠ 1 := fun hL ↦ hIcc k (by subst hL; rfl)
            ext w; simp [periodic1DPotential_Icc, witnessHPer_ne_one ω hL1]
          · push Not at hIcc'; exact periodic1DPotential_eq_zero_of_not_Icc _ hIcc'
        simp [hzero]
    · rw [restrict_add_smul_kroneckerDelta_of_notMem hiB, sub_self]
  refine ⟨fun t ↦ summable_of_ne_finset_zero (hvanish t), ?_⟩
  let B₀ : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty} :=
    ⟨Finset.Icc i (i + 1), ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hi_supp⟩⟩
  let B₁ : {B : Finset ℤ // ((B : Set ℤ) ∩ Function.support φ).Nonempty} :=
    ⟨Finset.Icc (i - 1) i, ⟨i, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hi_supp⟩⟩
  let C : ℝ :=
    periodic1DPotential (witnessHPer ω) B₀.1 (B₀.1.restrict (hullConfig1D ω witnessHull β + φ)) +
    periodic1DPotential (witnessHPer ω) B₁.1 (B₁.1.restrict (hullConfig1D ω witnessHull β + φ))
  let a : ℝ := hullConfig1D ω witnessHull β i + φ i
  let b : ℝ := witnessPsi (hullConfig1D ω witnessHull β (i + 1) + φ (i + 1))
  let K : ℝ := |a| + 1 / (4 * Real.pi) + |ω - b|
  refine tendsto_atTop_mono (fun t ↦ ?_) (tendsto_half_sq_cocompact (E := ℝ) K 1 C one_pos)
  rw [tsum_eq_sum (hvanish t), show S_i = {B₀, B₁} from rfl, Finset.sum_pair fun h ↦ by
    have := (Icc_int_nat_inj (k₁ := i) (L₁ := 1) (k₂ := i - 1) (L₂ := 1)
      (by simpa [B₀, B₁, sub_add_cancel] using congrArg Subtype.val h)).1
    omega]
  have h1_nonneg := witness_cluster_nonneg ω B₁.1
    (B₁.1.restrict (hullConfig1D ω witnessHull β + φ + t • kroneckerDelta i))
  have hB₀_val : periodic1DPotential (witnessHPer ω) B₀.1
      (B₀.1.restrict (hullConfig1D ω witnessHull β + φ + t • kroneckerDelta i)) =
      (1 / 2 : ℝ) * (witnessPsi (a + t) - b + ω) ^ 2 := by
    dsimp [B₀]
    rw [show i + (1 : ℤ) = i + ((1 : ℕ) : ℤ) from rfl, periodic1DPotential_Icc, witnessHPer_one]
    have h0 : (Finset.Icc i (i + ((1 : ℕ) : ℤ))).restrict
        (hullConfig1D ω witnessHull β + φ + t • kroneckerDelta i)
        ⟨i + ((0 : Fin 2).1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ = a + t := by
      simp [Finset.restrict, a]
    have h1 : (Finset.Icc i (i + ((1 : ℕ) : ℤ))).restrict
        (hullConfig1D ω witnessHull β + φ + t • kroneckerDelta i)
        ⟨i + ((1 : Fin 2).1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ =
        hullConfig1D ω witnessHull β (i + 1) + φ (i + 1) := by
      simp [Finset.restrict, kroneckerDelta_of_ne (by omega : i + 1 ≠ i)]
    simp only [h0, h1, b]
  have habs_le : max (|t| - K) 0 ≤ |witnessPsi (a + t) - b + ω| := by
    refine max_le ?_ (abs_nonneg _)
    have hb1 : |a + t| ≤ |witnessPsi (a + t)| + 1 / (4 * Real.pi) := by
      have hs := witnessPsi_sub_bound (a + t)
      have hadd := abs_add_le (a + t - witnessPsi (a + t)) (witnessPsi (a + t))
      rw [sub_add_cancel, abs_sub_comm] at hadd; linarith
    have hb2 : |t| - |a| ≤ |a + t| := by
      have := abs_add_le (a + t) (-a); simpa [add_sub_cancel_left] using this
    have hb3 : |witnessPsi (a + t)| - |ω - b| ≤ |witnessPsi (a + t) - b + ω| := by
      have := abs_add_le (witnessPsi (a + t) - b + ω) (b - ω)
      rw [show witnessPsi (a + t) - b + ω + (b - ω) = witnessPsi (a + t) by ring,
        abs_sub_comm b ω] at this; linarith
    dsimp [K]; linarith
  have hsq : (max (‖t‖ - K) 0 / 1) ^ 2 ≤ (witnessPsi (a + t) - b + ω) ^ 2 := by
    rw [div_one, Real.norm_eq_abs, ← sq_abs (witnessPsi (a + t) - b + ω)]
    exact sq_le_sq' (by linarith [le_max_right (|t| - K) 0]) habs_le
  dsimp [C] at *; linarith

private theorem sum_range_telescope (f : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ Finset.range m, (f r - f (r + 1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

theorem witness_isFiniteSetCoercive (ω : ℝ) :
    IsFiniteSetCoerciveInteraction (periodic1DPotential (witnessHPer ω))
      (hullConfig1D ω witnessHull) := by
  classical
  rw [isFiniteSetCoerciveInteraction_iff]; intro β S
  by_cases hS : S.Nonempty
  · let kMax := S.max' hS
    let kMin := S.min' hS
    let M₀ : ℕ := (kMax + 1 - kMin).toNat
    have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by
      have := Finset.min'_le S _ (Finset.max'_mem S hS); exact_mod_cast (by omega : 0 < M₀)
    let C₀ : ℝ := 1 / (2 * Real.pi)
    let Fsub : Finset {B : Finset ℤ // ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty} :=
      Finset.subtype (fun B : Finset ℤ ↦ ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty)
        ((Finset.Icc (kMin - 1) kMax).image fun k ↦ Finset.Icc k (k + 1))
    have hmem_Fsub : ∀ k : ℤ,
        (hkS : ((Finset.Icc k (k + 1) : Set ℤ) ∩ (S : Set ℤ)).Nonempty) →
          ⟨Finset.Icc k (k + 1), hkS⟩ ∈ Fsub := fun k hkS ↦ by
      rcases hkS with ⟨s, hsB, hsS⟩
      rw [Finset.coe_Icc, Set.mem_Icc] at hsB
      have hmin := Finset.min'_le S s hsS
      have hmax := Finset.le_max' S s hsS
      refine Finset.mem_subtype.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩)
      all_goals dsimp [kMin, kMax]; omega
    have hvanish : ∀ (x : S → ℝ) (B : {B : Finset ℤ // ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty}),
        B ∉ Fsub →
          periodic1DPotential (witnessHPer ω) B.1
              (B.1.restrict (hullConfig1D ω witnessHull β + extendFromFinset S x)) -
            periodic1DPotential (witnessHPer ω) B.1
              (B.1.restrict (hullConfig1D ω witnessHull β)) = 0 := by
      intro x ⟨B, hBS⟩ hB_not
      have hzero : periodic1DPotential (witnessHPer ω) B = 0 := by
        by_cases hIcc : ∃ (k : ℤ) (L : ℕ), B = Finset.Icc k (k + (L : ℤ))
        · obtain ⟨k, L, rfl⟩ := hIcc
          have hL1 : L ≠ 1 := fun hL ↦ by
            subst hL; exact hB_not (hmem_Fsub k hBS)
          ext w; simp [periodic1DPotential_Icc, witnessHPer_ne_one ω hL1]
        · push Not at hIcc; exact periodic1DPotential_eq_zero_of_not_Icc _ hIcc
      simp [hzero]
    have hE_ge_step : ∀ (x : S → ℝ) (k : ℤ),
        (1 / 2 : ℝ) * (witnessPsi ((hullConfig1D ω witnessHull β + extendFromFinset S x) k) -
          witnessPsi ((hullConfig1D ω witnessHull β + extendFromFinset S x) (k + 1)) + ω) ^ 2 ≤
          -energyDiff (periodic1DPotential (witnessHPer ω)) (extendFromFinset S x)
            (hullConfig1D ω witnessHull β) (S : Set ℤ) := by
      intro x k; let φ := extendFromFinset S x
      have hE_eq : -energyDiff (periodic1DPotential (witnessHPer ω)) φ
            (hullConfig1D ω witnessHull β) (S : Set ℤ) =
          ∑' B : {B : Finset ℤ // ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty},
            (periodic1DPotential (witnessHPer ω) B.1
                (B.1.restrict (hullConfig1D ω witnessHull β + φ)) -
              periodic1DPotential (witnessHPer ω) B.1
                (B.1.restrict (hullConfig1D ω witnessHull β))) := by
        rw [energyDiff_def, ← tsum_neg]; exact tsum_congr fun _ ↦ by ring
      rw [hE_eq, tsum_eq_sum (hvanish x)]
      have hterm_nn : ∀ B : {B : Finset ℤ // ((B : Set ℤ) ∩ (S : Set ℤ)).Nonempty},
          0 ≤ periodic1DPotential (witnessHPer ω) B.1
              (B.1.restrict (hullConfig1D ω witnessHull β + φ)) -
            periodic1DPotential (witnessHPer ω) B.1
              (B.1.restrict (hullConfig1D ω witnessHull β)) := fun B ↦ by
        rw [witness_cluster_ground_zero, sub_zero]; exact witness_cluster_nonneg ω _ _
      by_cases hkS : ((Finset.Icc k (k + 1) : Set ℤ) ∩ (S : Set ℤ)).Nonempty
      · have hsingle := Finset.single_le_sum (fun B _ ↦ hterm_nn B) (hmem_Fsub k hkS)
        have hB_k_val : periodic1DPotential (witnessHPer ω) (Finset.Icc k (k + 1))
              ((Finset.Icc k (k + 1)).restrict (hullConfig1D ω witnessHull β + φ)) -
            periodic1DPotential (witnessHPer ω) (Finset.Icc k (k + 1))
              ((Finset.Icc k (k + 1)).restrict (hullConfig1D ω witnessHull β)) =
            (1 / 2 : ℝ) * (witnessPsi ((hullConfig1D ω witnessHull β + φ) k) -
              witnessPsi ((hullConfig1D ω witnessHull β + φ) (k + 1)) + ω) ^ 2 := by
          rw [witness_cluster_ground_zero, sub_zero,
            show k + (1 : ℤ) = k + ((1 : ℕ) : ℤ) from rfl,
            periodic1DPotential_Icc, witnessHPer_one]
          simp [Finset.restrict]
        exact hB_k_val ▸ hsingle
      · have hk1 : k ∉ S := fun hk ↦ hkS ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hk⟩
        have hk2 : k + 1 ∉ S := fun hk ↦ hkS ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hk⟩
        have hd0 : witnessPsi ((hullConfig1D ω witnessHull β + φ) k) -
            witnessPsi ((hullConfig1D ω witnessHull β + φ) (k + 1)) + ω = 0 := by
          have hfk : φ k = 0 := extendFromFinset_notMem x hk1
          have hfk1 : φ (k + 1) = 0 := extendFromFinset_notMem x hk2
          rw [Pi.add_apply, Pi.add_apply, hfk, hfk1, add_zero, add_zero,
            hullConfig1D_apply, hullConfig1D_apply, add_witnessHull_eq,
            add_witnessHull_eq, witnessPsi_witnessPsiInv, witnessPsi_witnessPsiInv]
          push_cast; ring
        rw [hd0, sq, mul_zero, mul_zero]; exact Finset.sum_nonneg fun B _ ↦ hterm_nn B
    refine tendsto_atTop_mono (fun x ↦ ?_)
      (tendsto_half_sq_cocompact (E := S → ℝ) C₀ M₀ 0 hM₀_pos)
    rw [sub_zero]
    let E := -energyDiff (periodic1DPotential (witnessHPer ω)) (extendFromFinset S x)
      (hullConfig1D ω witnessHull β) (S : Set ℤ)
    have hE_nn : 0 ≤ E := le_trans (by positivity) (hE_ge_step x 0)
    have hstep_abs : ∀ k : ℤ,
        |witnessPsi ((hullConfig1D ω witnessHull β + extendFromFinset S x) k) -
          witnessPsi ((hullConfig1D ω witnessHull β + extendFromFinset S x) (k + 1)) + ω| ≤
        Real.sqrt (2 * E) := fun k ↦ by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [hE_ge_step x k])
    have hcoord : ∀ q : S, |x q| ≤ (M₀ : ℝ) * Real.sqrt (2 * E) + C₀ := fun q ↦ by
      let m : ℕ := (kMax + 1 - q.1).toNat
      have hqm_le : m ≤ M₀ := by
        have := Finset.min'_le S q.1 q.2; have := Finset.le_max' S q.1 q.2
        dsimp [m, M₀, kMin, kMax]; omega
      have hqm_eq : q.1 + (m : ℤ) = kMax + 1 := by
        have := Finset.le_max' S q.1 q.2; dsimp [m, kMax]; omega
      have hkMax1_not : kMax + 1 ∉ S := fun hm ↦ by
        have := Finset.le_max' S (kMax + 1) hm; omega
      let w := hullConfig1D ω witnessHull β + extendFromFinset S x
      have htele : witnessPsi (w q.1) - witnessPsi (w (q.1 + (m : ℤ))) + (m : ℝ) * ω =
          ∑ r ∈ Finset.range m,
            (witnessPsi (w (q.1 + (r : ℤ))) -
              witnessPsi (w (q.1 + ((r + 1 : ℕ) : ℤ))) + ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hs := sum_range_telescope (fun r : ℕ ↦ witnessPsi (w (q.1 + (r : ℤ)))) m
        simp only [Nat.cast_zero, add_zero] at hs; rw [hs]
      have hψ_end : witnessPsi (w (q.1 + (m : ℤ))) =
          witnessPsi (hullConfig1D ω witnessHull β q.1) + (m : ℝ) * ω := by
        rw [hqm_eq]
        simp only [w, Pi.add_apply, extendFromFinset_notMem x hkMax1_not, add_zero,
          hullConfig1D_apply, add_witnessHull_eq, witnessPsi_witnessPsiInv]
        have hqm' : ((kMax + 1 : ℤ) : ℝ) = (q.1 : ℝ) + (m : ℝ) := by exact_mod_cast hqm_eq.symm
        rw [hqm']; ring
      have hw_q : w q.1 = hullConfig1D ω witnessHull β q.1 + x q := by simp [w]
      have hdiff_eq : witnessPsi (hullConfig1D ω witnessHull β q.1 + x q) -
          witnessPsi (hullConfig1D ω witnessHull β q.1) =
          ∑ r ∈ Finset.range m,
            (witnessPsi (w (q.1 + (r : ℤ))) -
              witnessPsi (w (q.1 + ((r + 1 : ℕ) : ℤ))) + ω) := by
        rw [← htele, hψ_end, hw_q]; ring
      have hψ_diff : |witnessPsi (hullConfig1D ω witnessHull β q.1 + x q) -
          witnessPsi (hullConfig1D ω witnessHull β q.1)| ≤ (M₀ : ℝ) * Real.sqrt (2 * E) := by
        rw [hdiff_eq]
        calc |∑ r ∈ Finset.range m, (witnessPsi (w (q.1 + (r : ℤ))) -
                witnessPsi (w (q.1 + ((r + 1 : ℕ) : ℤ))) + ω)|
            ≤ ∑ r ∈ Finset.range m, |witnessPsi (w (q.1 + (r : ℤ))) -
                witnessPsi (w (q.1 + ((r + 1 : ℕ) : ℤ))) + ω| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.range m, Real.sqrt (2 * E) := Finset.sum_le_sum fun r _ ↦ by
              rw [show q.1 + ((r + 1 : ℕ) : ℤ) = (q.1 + (r : ℤ)) + 1 by push_cast; ring]
              exact hstep_abs _
          _ = (m : ℝ) * Real.sqrt (2 * E) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (M₀ : ℝ) * Real.sqrt (2 * E) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hqm_le) (Real.sqrt_nonneg _)
      have hxq := abs_sub_le_witnessPsi_sub_add (hullConfig1D ω witnessHull β q.1 + x q)
        (hullConfig1D ω witnessHull β q.1)
      rw [add_sub_cancel_left] at hxq; dsimp [C₀] at *; linarith
    have hnorm : ‖x‖ ≤ (M₀ : ℝ) * Real.sqrt (2 * E) + C₀ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro q; simpa only [Real.norm_eq_abs] using hcoord q
    have hdiv : max (‖x‖ - C₀) 0 / (M₀ : ℝ) ≤ Real.sqrt (2 * E) :=
      (div_le_iff₀ hM₀_pos).mpr
        (max_le (by linarith) (mul_nonneg (Real.sqrt_nonneg _) hM₀_pos.le))
    have hsq : (max (‖x‖ - C₀) 0 / (M₀ : ℝ)) ^ 2 ≤ 2 * E := by
      calc (max (‖x‖ - C₀) 0 / (M₀ : ℝ)) ^ 2 ≤ (Real.sqrt (2 * E)) ^ 2 :=
            sq_le_sq' (by linarith [div_nonneg (le_max_right (‖x‖ - C₀) 0) hM₀_pos.le,
              Real.sqrt_nonneg (2 * E)]) hdiv
        _ = 2 * E := Real.sq_sqrt (by linarith)
    linarith
  · have hEmpty : IsEmpty S := ⟨fun ⟨x, hx⟩ ↦ hS ⟨x, hx⟩⟩
    rw [Filter.cocompact_eq_bot]; exact tendsto_bot

/-- Simultaneous non-vacuity witness on `ℤ` with `ω = √2`, verifying all hypotheses and
conclusions of Theorem 14 (`isGroundState_periodic1D_of_finiteRange`),
Theorem 10 (`isGroundState_of_isFoliation`, for all `ω' : ℝ`), `IsStrictFoliation`,
`IsCoerciveInteraction`, and `IsFiniteSetCoerciveInteraction`. -/
theorem witness_periodic1D_nonvacuity :
    let ω : ℝ := Real.sqrt 2
    let H := periodic1DPotential (witnessHPer ω)
    let u := hullConfig1D ω witnessHull
    Continuous witnessHull ∧ Function.Periodic witnessHull 1 ∧
      StrictMono (fun θ : ℝ ↦ θ + witnessHull θ) ∧ (∃ θ : ℝ, witnessHull θ ≠ 0) ∧
      (∀ L : ℕ, ContDiff ℝ 2 (witnessHPer ω L)) ∧
      IsDiagonallyPeriodic1D (witnessHPer ω) ∧
      (∀ L ≥ 2, witnessHPer ω L = 0) ∧
      (∀ (L : ℕ) (i j : Fin (L + 1)) (x : Fin (L + 1) → ℝ),
        i ≠ j → coordSecondPartialDeriv (witnessHPer ω L) i j x ≤ 0) ∧
      (∃ η : ℝ, 0 < η ∧
        ∀ x : Fin 2 → ℝ, coordSecondPartialDeriv (witnessHPer ω 1) 0 1 x ≤ -η) ∧
      (∀ θ ∈ Set.Ico (0 : ℝ) 1,
        SummableHullEulerLagrange (witnessHPer ω) ω witnessHull θ ∧
          hullEulerLagrangeOp (witnessHPer ω) ω witnessHull θ = 0) ∧
      IsFerromagnetic H ∧ IsFerromagneticTransitive H u ∧
      IsSummableInteraction H u ∧ IsStrictFoliation H u ∧
      IsCoerciveInteraction H u ∧ IsFiniteSetCoerciveInteraction H u ∧
      (∀ β : ℝ, IsGroundState H (u β)) ∧
      (∀ (ω' β : ℝ),
        IsGroundState (periodic1DPotential (witnessHPer ω'))
          (hullConfig1D ω' witnessHull β)) := by
  let ω : ℝ := Real.sqrt 2
  have hFerro : IsFerromagnetic (periodic1DPotential (witnessHPer ω)) :=
    isFerromagnetic_periodic1DPotential (witnessHPer_contDiff ω) (witnessHPer_ferromagnetic ω)
  have hTrans : IsFerromagneticTransitive (periodic1DPotential (witnessHPer ω))
      (hullConfig1D ω witnessHull) :=
    isFerromagneticTransitive_periodic1DPotential (witnessHPer_contDiff ω 1)
      (witnessHPer_strictNN ω) _
  have hSum : IsSummableInteraction (periodic1DPotential (witnessHPer ω))
      (hullConfig1D ω witnessHull) :=
    isSummableInteraction_periodic1D_of_finiteRange (L₀ := 2)
      (fun L hL ↦ witnessHPer_ne_one ω (by omega)) _
  have hStrict : IsStrictFoliation (periodic1DPotential (witnessHPer ω))
      (hullConfig1D ω witnessHull) :=
    isStrictFoliation_hullConfig1D (witnessHPer ω) ω continuous_witnessHull periodic_witnessHull
      strictMono_add_witnessHull
      (isEquilibrium_hullConfig1D_of_hullEulerLagrange (witnessHPer ω) ω witnessHull
        (witness_hullEulerLagrange ω))
  refine ⟨continuous_witnessHull, periodic_witnessHull, strictMono_add_witnessHull,
    witnessHull_ne_zero, witnessHPer_contDiff ω, witnessHPer_isDiagonallyPeriodic1D ω,
    fun L hL ↦ witnessHPer_ne_one ω (by omega), witnessHPer_ferromagnetic ω,
    witnessHPer_strictNN ω, fun θ _ ↦ witness_hullEulerLagrange ω θ,
    hFerro, hTrans, hSum, hStrict, witness_isCoercive ω, witness_isFiniteSetCoercive ω,
    fun β ↦ isGroundState_periodic1D_of_finiteRange (witnessHPer_contDiff ω)
      (witnessHPer_isDiagonallyPeriodic1D ω) (L₀ := 2)
      (fun L hL ↦ witnessHPer_ne_one ω (by omega)) (witnessHPer_ferromagnetic ω)
      (witnessHPer_strictNN ω) ω continuous_witnessHull periodic_witnessHull
      strictMono_add_witnessHull.monotone (fun θ _ ↦ witness_hullEulerLagrange ω θ) β,
    fun ω' β ↦ ?_⟩
  exact isGroundState_of_isFoliation hasFiniteMetricBalls_int
    (isFerromagnetic_periodic1DPotential (witnessHPer_contDiff ω') (witnessHPer_ferromagnetic ω'))
    (isFoliation_hullConfig1D (witnessHPer ω') ω' continuous_witnessHull periodic_witnessHull
      strictMono_add_witnessHull.monotone
      (isEquilibrium_hullConfig1D_of_hullEulerLagrange (witnessHPer ω') ω' witnessHull
        (witness_hullEulerLagrange ω')))
    (isFerromagneticTransitive_periodic1DPotential (witnessHPer_contDiff ω' 1)
      (witnessHPer_strictNN ω') _)
    (isSummableInteraction_periodic1D_of_finiteRange (L₀ := 2)
      (fun L hL ↦ witnessHPer_ne_one ω' (by omega)) _) β

end NonVacuityWitness

end Papers.arxiv_1506_03582
