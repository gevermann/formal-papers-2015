module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Aydemir and O. Sh. Mukhtarov,
   "$\alpha$-Parameterized Differential Transform Method", arXiv:1507.03803 (v1),
   https://arxiv.org/abs/1507.03803. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_03803.Eigenvalue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1507_03803.Operations

/-!
# Specialized Sturm–Liouville Eigenvalue Problem and N = 6 α-p DTM Quintic

Formalization of the specialized Sturm–Liouville eigenvalue problem in Section 4, Example 2 of
K. Aydemir and O. Sh. Mukhtarov, *$\alpha$-Parameterized Differential Transform Method*
(`arXiv:1507.03803v1`, `Submision.tex`, lines 650–730): `y'' + λ y = 0` on `[0, 1]` with Robin
boundary conditions `y(0) + y'(0) = 0` and `y(1) - y'(1) = 0`. Covers the exact positive spectrum
(`tan μ = 2 μ / (1 - μ^2)` with infinitely many positive eigenvalues
`μ_n ∈ (n π + π / 2, (n + 1) π)`), the non-existence of `λ = 0` as an eigenvalue, the genuine
negative hyperbolic eigenvalue `λ₀ = -κ₀^2 ∈ (-4, -1)` missed by the purely trigonometric ansatz,
and the `N = 6` truncated `α`-p DTM boundary system and `α = 1 / 2` characteristic quintic.

## Main declarations

- **Exact specialized Sturm–Liouville problem**:
  `Papers.arxiv_1507_03803.DiffTransform.IsSpecialSLEigenpair`,
  `Papers.arxiv_1507_03803.DiffTransform.isSpecialSLEigenpair_def`,
  `Papers.arxiv_1507_03803.DiffTransform.specialSL_charEq_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.specialSL_tan_eq_of_eigenvalue`,
  `Papers.arxiv_1507_03803.DiffTransform.specialSL_eigenvalue_of_tan_eq`,
  `Papers.arxiv_1507_03803.DiffTransform.specialSLEigenpair_of_charEq`,
  `Papers.arxiv_1507_03803.DiffTransform.not_exists_specialSLEigenpair_zero`,
  `Papers.arxiv_1507_03803.DiffTransform.exists_specialSLEigenvalue_in_Ioo`,
  `Papers.arxiv_1507_03803.DiffTransform.specialSL_charEq_neg_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.exists_neg_specialSLEigenvalue`.
- **`N = 6` truncated α-p DTM boundary matrix and quintic at `α = 1 / 2`**:
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA11`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA11_def`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA12`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA12_def`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA21`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA21_def`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA22`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxA22_def`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxCharDet`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxCharDet_def`,
  `Papers.arxiv_1507_03803.DiffTransform.special_trunc6_left_bc`,
  `Papers.arxiv_1507_03803.DiffTransform.special_trunc6_right_bc`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxCharDet_eq_zero_iff_nontrivial_truncBC`,
  `Papers.arxiv_1507_03803.DiffTransform.specialApproxCharDet_half`,
  `Papers.arxiv_1507_03803.DiffTransform.exists_pos_root_specialApproxCharDet_half_Ioo`,
  `Papers.arxiv_1507_03803.DiffTransform.exists_neg_root_specialApproxCharDet_half_Ioo`.

## Source correspondence

From `Submision.tex` (`arXiv:1507.03803v1`, Section 4, Example 2, lines 650–730):
- Special Sturm–Liouville problem `y(0) + y'(0) = 0, y(1) - y'(1) = 0` (Eqs. (46)–(48)):
  `IsSpecialSLEigenpair`, `specialSL_charEq_sq`, `specialSL_tan_eq_of_eigenvalue`,
  `specialSL_eigenvalue_of_tan_eq`, `specialSLEigenpair_of_charEq`,
  `not_exists_specialSLEigenpair_zero`.
- Graphical intersection roots (Eqs. (49)–(51), Figure 1): `exists_specialSLEigenvalue_in_Ioo`,
  `specialSL_charEq_neg_sq`, `exists_neg_specialSLEigenvalue`.
- `N = 6` truncated `α`-p DTM boundary system and characteristic determinant
  (Eqs. (52)–(56), lines 710–724): `specialApproxA11`, `specialApproxA12`,
  `specialApproxA21`, `specialApproxA22`, `specialApproxCharDet`, `special_trunc6_left_bc`,
  `special_trunc6_right_bc`, `specialApproxCharDet_eq_zero_iff_nontrivial_truncBC`.
- `α = 1 / 2` algebraic quintic (Eq. (57), lines 725–730): `specialApproxCharDet_half`,
  `exists_pos_root_specialApproxCharDet_half_Ioo`,
  `exists_neg_root_specialApproxCharDet_half_Ioo`.

## Formalization notes

Extends the Example 2 spectral-regime note (`Submision.tex`, lines 621–678): the specialized
problem (Eqs. (46)–(48)) itself admits a negative eigenvalue `λ₀ = -κ₀^2 ∈ (-4, -1)`
(`exists_neg_specialSLEigenvalue`) with a non-trigonometric hyperbolic eigenfunction, which is
absent from the positive-spectrum ansatz `λ_n = μ_n^2` in Eqs. (49) and (51) and Figure 1, yet is
accurately approximated by the negative root `λ ∈ (-3, -2)` of the paper's own `α = 1 / 2` quintic
(Eq. (57), `exists_neg_root_specialApproxCharDet_half_Ioo`).
-/

@[expose] public section

open scoped ContDiff Nat Topology

namespace Papers.arxiv_1507_03803.DiffTransform

section SpecialSL

/-- Specialized Sturm–Liouville eigenvalue problem `y'' + lam * y = 0` on `[0, 1]` with Robin
boundary conditions `y(0) + y'(0) = 0` and `y(1) - y'(1) = 0`. -/
def IsSpecialSLEigenpair (lam : ℝ) (y : ℝ → ℝ) : Prop :=
  IsSLEigenpair 1 1 1 (-1) lam y

/-- Unfolding lemma for `IsSpecialSLEigenpair`. -/
theorem isSpecialSLEigenpair_def (lam : ℝ) (y : ℝ → ℝ) :
    IsSpecialSLEigenpair lam y ↔ IsSLEigenpair 1 1 1 (-1) lam y :=
  Iff.rfl

/-- Exact trigonometric characteristic equation for `lam = μ ^ 2` (`μ ≠ 0`):
`(1 - μ ^ 2) * Real.sin μ - 2 * μ * Real.cos μ = 0`. -/
theorem specialSL_charEq_sq {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ y : ℝ → ℝ, IsSpecialSLEigenpair (μ ^ 2) y) ↔
      (1 - μ ^ 2) * Real.sin μ - 2 * μ * Real.cos μ = 0 := by
  have hreg : IsRegularSLBC 1 1 1 (-1) := ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩
  have hiff : (∃ y : ℝ → ℝ, IsSpecialSLEigenpair (μ ^ 2) y) ↔
      (∃ y : ℝ → ℝ, IsSLEigenpair 1 1 1 (-1) (μ ^ 2) y) := Iff.rfl
  rw [hiff, isSLEigenvalue_iff_slCharDet_eq_zero hreg 0 (μ ^ 2),
    slCharDet_sq_eq_zero_iff 0 1 1 1 (-1) hμ]
  constructor <;> intro h <;> linarith

private theorem cos_one_ne_zero : Real.cos 1 ≠ 0 := by
  have hpos : 0 < Real.cos 1 := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_gt_three]
    · linarith [Real.pi_gt_three]
  exact hpos.ne'

private theorem specialSL_cos_and_denom_ne_zero {μ : ℝ} (hμ : μ ≠ 0)
    (hchar : (1 - μ ^ 2) * Real.sin μ - 2 * μ * Real.cos μ = 0) :
    Real.cos μ ≠ 0 ∧ 1 - μ ^ 2 ≠ 0 := by
  have hden : 1 - μ ^ 2 ≠ 0 := by
    intro h0
    have hsq : μ ^ 2 = 1 := by linarith
    have hcos0 : Real.cos μ = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hchar
      rcases mul_eq_zero.mp hchar with h1 | h2
      · exfalso
        exact hμ (by linarith)
      · exact h2
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact cos_one_ne_zero hcos0
    · rw [Real.cos_neg] at hcos0
      exact cos_one_ne_zero hcos0
  have hcos : Real.cos μ ≠ 0 := by
    intro h0
    have hsin0 : Real.sin μ = 0 := by
      rw [h0, mul_zero, sub_zero] at hchar
      exact (mul_eq_zero.mp hchar).resolve_left hden
    have h1 := Real.cos_sq_add_sin_sq μ
    rw [h0, hsin0] at h1
    norm_num at h1
  exact ⟨hcos, hden⟩

/-- Tangent form `Real.tan μ = 2 * μ / (1 - μ ^ 2)` for every nonzero oscillatory eigenvalue
`lam = μ ^ 2`, automatically guaranteeing `Real.cos μ ≠ 0` and `1 - μ ^ 2 ≠ 0`. -/
theorem specialSL_tan_eq_of_eigenvalue {μ : ℝ} (hμ : μ ≠ 0)
    (hex : ∃ y : ℝ → ℝ, IsSpecialSLEigenpair (μ ^ 2) y) :
    Real.cos μ ≠ 0 ∧ 1 - μ ^ 2 ≠ 0 ∧ Real.tan μ = 2 * μ / (1 - μ ^ 2) := by
  have hchar := (specialSL_charEq_sq hμ).mp hex
  obtain ⟨hcos, hden⟩ := specialSL_cos_and_denom_ne_zero hμ hchar
  refine ⟨hcos, hden, ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hden]
  linarith

/-- Converse tangent characterization: whenever `μ ≠ 0`, `Real.cos μ ≠ 0`, `1 - μ ^ 2 ≠ 0`, and
`Real.tan μ = 2 * μ / (1 - μ ^ 2)`, `lam = μ ^ 2` is an eigenvalue of the specialized
Sturm–Liouville problem. -/
theorem specialSL_eigenvalue_of_tan_eq {μ : ℝ} (hμ : μ ≠ 0) (hcos : Real.cos μ ≠ 0)
    (hden : 1 - μ ^ 2 ≠ 0) (htan : Real.tan μ = 2 * μ / (1 - μ ^ 2)) :
    ∃ y : ℝ → ℝ, IsSpecialSLEigenpair (μ ^ 2) y := by
  rw [specialSL_charEq_sq hμ]
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hden] at htan
  linarith

/-- Explicit eigenfunction construction `y(x) = μ * cos(μ x) - sin(μ x)` whenever `μ ≠ 0` solves
`(1 - μ ^ 2) * Real.sin μ - 2 * μ * Real.cos μ = 0`. -/
theorem specialSLEigenpair_of_charEq {μ : ℝ} (hμ : μ ≠ 0)
    (hchar : (1 - μ ^ 2) * Real.sin μ - 2 * μ * Real.cos μ = 0) :
    IsSpecialSLEigenpair (μ ^ 2) (fun x ↦ μ * Real.cos (μ * x) - Real.sin (μ * x)) := by
  let y : ℝ → ℝ := fun x ↦ μ * Real.cos (μ * x) - Real.sin (μ * x)
  have hcd : ContDiff ℝ ∞ y :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hy_hasDeriv : ∀ x : ℝ,
      HasDerivAt y (-(μ ^ 2) * Real.sin (μ * x) - μ * Real.cos (μ * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t ↦ μ * Real.cos (μ * t))
        (μ * (-Real.sin (μ * x) * (μ * 1))) x :=
      ((Real.hasDerivAt_cos (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul μ
    have h2 : HasDerivAt (fun t ↦ Real.sin (μ * t)) (Real.cos (μ * x) * (μ * 1)) x :=
      (Real.hasDerivAt_sin (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  refine ⟨hcd.contDiffOn.of_le (by simp), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hcd.contDiffAt.of_le (by simp)) hx]
    have h2 : iteratedDeriv 2 y x = deriv (deriv y) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_fun : deriv y = fun t ↦ -(μ ^ 2) * Real.sin (μ * t) - μ * Real.cos (μ * t) :=
      funext fun t ↦ (hy_hasDeriv t).deriv
    rw [h2, hderiv_fun]
    have h1 : HasDerivAt (fun t ↦ -(μ ^ 2) * Real.sin (μ * t))
        (-(μ ^ 2) * (Real.cos (μ * x) * (μ * 1))) x :=
      ((Real.hasDerivAt_sin (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul (-(μ ^ 2))
    have h2' : HasDerivAt (fun t ↦ μ * Real.cos (μ * t))
        (μ * (-Real.sin (μ * x) * (μ * 1))) x :=
      ((Real.hasDerivAt_cos (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul μ
    rw [(h1.fun_sub h2').deriv]
    dsimp [y]
    ring
  · have hud0 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc zero_lt_one _ (Set.left_mem_Icc.mpr zero_le_one)
    rw [(hy_hasDeriv 0).hasDerivWithinAt.derivWithin hud0]
    dsimp [y]
    simp
  · have hud1 : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 1 :=
      uniqueDiffOn_Icc zero_lt_one _ (Set.right_mem_Icc.mpr zero_le_one)
    rw [(hy_hasDeriv 1).hasDerivWithinAt.derivWithin hud1]
    dsimp [y]
    simp only [mul_one]
    linarith
  · exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [hμ]⟩

/-- Although `μ = 0` satisfies `(1 - μ^2) sin μ - 2 μ cos μ = 0` and `tan μ = 2 μ / (1 - μ^2)`,
`lam = 0` is not an eigenvalue of the specialized Sturm–Liouville problem. -/
theorem not_exists_specialSLEigenpair_zero :
    ¬∃ y : ℝ → ℝ, IsSpecialSLEigenpair 0 y := by
  have hreg : IsRegularSLBC 1 1 1 (-1) := ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩
  have hiff : (∃ y : ℝ → ℝ, IsSpecialSLEigenpair 0 y) ↔
      (∃ y : ℝ → ℝ, IsSLEigenpair 1 1 1 (-1) 0 y) := Iff.rfl
  rw [hiff, isSLEigenvalue_iff_slCharDet_eq_zero hreg 0 0, slCharDet_eq]
  norm_num

/-- Existence of infinitely many positive eigenvalues: for every `n : ℕ`, there exists
`μ ∈ (n * π + π / 2, (n + 1) * π)` such that `lam = μ ^ 2` is an eigenvalue of the specialized
Sturm–Liouville problem and `Real.tan μ = 2 * μ / (1 - μ ^ 2)`. -/
theorem exists_specialSLEigenvalue_in_Ioo (n : ℕ) :
    ∃ μ ∈ Set.Ioo ((n : ℝ) * Real.pi + Real.pi / 2) (((n + 1 : ℕ) : ℝ) * Real.pi),
      (∃ y : ℝ → ℝ, IsSpecialSLEigenpair (μ ^ 2) y) ∧ Real.tan μ = 2 * μ / (1 - μ ^ 2) := by
  let a : ℝ := (n : ℝ) * Real.pi + Real.pi / 2
  let b : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  have hab : a ≤ b := by
    dsimp [a, b]
    push_cast
    linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * Real.sin x - 2 * x * Real.cos x
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    fun_prop
  have ha_val : g a = (1 - a ^ 2) * (-1 : ℝ) ^ n := by
    dsimp [g, a]
    rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi]
    ring
  have hb_val : g b = 2 * b * (-1 : ℝ) ^ n := by
    dsimp [g, b]
    rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]
    ring
  have ha_gt_one : 1 < a := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [a]
    nlinarith [Real.pi_gt_three]
  have hb_pos : 0 < b := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    dsimp [b]
    nlinarith [Real.pi_pos]
  have hex_root : ∃ μ ∈ Set.Icc a b, g μ = 0 := by
    rcases n.even_or_odd with hev | hodd
    · have hpow : ((-1 : ℝ) ^ n) = 1 := hev.neg_one_pow
      have hmem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := by
        rw [ha_val, hb_val, hpow]
        constructor <;> nlinarith
      exact intermediate_value_Icc hab hg_cont hmem
    · have hpow : ((-1 : ℝ) ^ n) = -1 := hodd.neg_one_pow
      have hmem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := by
        rw [ha_val, hb_val, hpow]
        constructor <;> nlinarith
      exact intermediate_value_Icc' hab hg_cont hmem
  obtain ⟨μ, hμ_mem, hμ_root⟩ := hex_root
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by linarith) hμ_mem.1
  have hpow_ne : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hμ_ne_a : μ ≠ a := by
    rintro rfl
    rw [ha_val] at hμ_root
    rcases mul_eq_zero.mp hμ_root with h1 | h2
    · nlinarith
    · exact hpow_ne h2
  have hμ_ne_b : μ ≠ b := by
    rintro rfl
    rw [hb_val] at hμ_root
    have hprod : (2 * b) * (-1 : ℝ) ^ n = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · linarith
    · exact hpow_ne h2
  have hμ_ioo : μ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hμ_mem.1 (Ne.symm hμ_ne_a), lt_of_le_of_ne hμ_mem.2 hμ_ne_b⟩
  have hex : ∃ y : ℝ → ℝ, IsSpecialSLEigenpair (μ ^ 2) y :=
    ⟨_, specialSLEigenpair_of_charEq hμ_pos.ne' hμ_root⟩
  exact ⟨μ, hμ_ioo, hex, (specialSL_tan_eq_of_eigenvalue hμ_pos.ne' hex).2.2⟩

/-- Exact hyperbolic characteristic equation for negative eigenvalues `lam = -(κ ^ 2)` (`κ ≠ 0`)
of the specialized Sturm–Liouville problem:
`(1 + κ ^ 2) * Real.sinh κ - 2 * κ * Real.cosh κ = 0`. -/
theorem specialSL_charEq_neg_sq {κ : ℝ} (hκ : κ ≠ 0) :
    (∃ y : ℝ → ℝ, IsSpecialSLEigenpair (-(κ ^ 2)) y) ↔
      (1 + κ ^ 2) * Real.sinh κ - 2 * κ * Real.cosh κ = 0 := by
  have hreg : IsRegularSLBC 1 1 1 (-1) := ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩
  have hiff : (∃ y : ℝ → ℝ, IsSpecialSLEigenpair (-(κ ^ 2)) y) ↔
      (∃ y : ℝ → ℝ, IsSLEigenpair 1 1 1 (-1) (-(κ ^ 2)) y) := Iff.rfl
  rw [hiff, isSLEigenvalue_iff_slCharDet_eq_zero hreg 0 (-(κ ^ 2)),
    slCharDet_neg_sq_eq_zero_iff 0 1 1 1 (-1) hκ]
  constructor <;> intro h <;> linarith

/-- Existence of a negative hyperbolic eigenvalue `lam = -(κ ^ 2)` with `κ ∈ (1, 2)` for the
specialized Sturm–Liouville problem `y(0) + y'(0) = 0, y(1) - y'(1) = 0`, whose eigenfunction
cannot be written in trigonometric form `C * cos(μ * x) + D * sin(μ * x)`. -/
theorem exists_neg_specialSLEigenvalue :
    ∃ κ ∈ Set.Ioo (1 : ℝ) 2, ∃ y : ℝ → ℝ,
      IsSpecialSLEigenpair (-(κ ^ 2)) y ∧
        ¬∃ μ C D : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          y x = C * Real.cos (μ * x) + D * Real.sin (μ * x) := by
  let h : ℝ → ℝ := fun κ ↦ (1 + κ ^ 2) * Real.sinh κ - 2 * κ * Real.cosh κ
  have hcont : ContinuousOn h (Set.Icc 1 2) := by
    fun_prop
  have h1 : h 1 < 0 := by
    dsimp [h]
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  have h2 : 0 < h 2 := by
    dsimp [h]
    rw [Real.sinh_eq, Real.cosh_eq]
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add]
      simp
    have he2_gt : (4 : ℝ) < Real.exp 2 := by nlinarith
    have hem2_lt : Real.exp (-2) < 1 / 4 := by
      have hpos : 0 < Real.exp 2 := by linarith
      nlinarith
    linarith
  obtain ⟨κ, hκ_mem, hκ_root⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h1.le, h2.le⟩
  have hκ_ne1 : κ ≠ 1 := by
    rintro rfl
    linarith
  have hκ_ne2 : κ ≠ 2 := by
    rintro rfl
    linarith
  have hκ_ioo : κ ∈ Set.Ioo (1 : ℝ) 2 :=
    ⟨lt_of_le_of_ne hκ_mem.1 (Ne.symm hκ_ne1), lt_of_le_of_ne hκ_mem.2 hκ_ne2⟩
  have hκ_ne0 : κ ≠ 0 := by linarith [hκ_ioo.1]
  obtain ⟨y, hy⟩ := (specialSL_charEq_neg_sq hκ_ne0).mpr hκ_root
  refine ⟨κ, hκ_ioo, y, hy, ?_⟩
  rintro ⟨μ, C, D, hrepr⟩
  rcases hy with ⟨hcd, hode, _, _, x₀, hx₀, hyx₀⟩
  have h2_trig : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDerivWithin 2 y (Set.Icc 0 1) x = -(μ ^ 2) * y x := by
    intro x hx
    have hf : ContDiff ℝ ∞ (fun t ↦ C * Real.cos (μ * t) + D * Real.sin (μ * t)) :=
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    have hcongr : iteratedDerivWithin 2 y (Set.Icc 0 1) x =
        iteratedDerivWithin 2 (fun t ↦ C * Real.cos (μ * t) + D * Real.sin (μ * t))
          (Set.Icc 0 1) x :=
      iteratedDerivWithin_congr hrepr (Set.Ioo_subset_Icc_self hx)
    rw [hcongr, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hf.contDiffAt.of_le (by simp)) (Set.Ioo_subset_Icc_self hx)]
    have h1d : ∀ t : ℝ,
        HasDerivAt (fun s ↦ C * Real.cos (μ * s) + D * Real.sin (μ * s))
          (-C * μ * Real.sin (μ * t) + D * μ * Real.cos (μ * t)) t := by
      intro t
      have ha : HasDerivAt (fun s ↦ C * Real.cos (μ * s))
          (C * (-Real.sin (μ * t) * (μ * 1))) t :=
        ((Real.hasDerivAt_cos (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)).const_mul C
      have hb : HasDerivAt (fun s ↦ D * Real.sin (μ * s))
          (D * (Real.cos (μ * t) * (μ * 1))) t :=
        ((Real.hasDerivAt_sin (μ * t)).comp t ((hasDerivAt_id t).const_mul μ)).const_mul D
      exact (ha.fun_add hb).congr_deriv (by ring)
    have h2d :
        HasDerivAt (fun t ↦ -C * μ * Real.sin (μ * t) + D * μ * Real.cos (μ * t))
          (-(μ ^ 2) * (C * Real.cos (μ * x) + D * Real.sin (μ * x))) x := by
      have ha : HasDerivAt (fun t ↦ -C * μ * Real.sin (μ * t))
          (-C * μ * (Real.cos (μ * x) * (μ * 1))) x :=
        ((Real.hasDerivAt_sin (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul (-C * μ)
      have hb : HasDerivAt (fun t ↦ D * μ * Real.cos (μ * t))
          (D * μ * (-Real.sin (μ * x) * (μ * 1))) x :=
        ((Real.hasDerivAt_cos (μ * x)).comp x ((hasDerivAt_id x).const_mul μ)).const_mul (D * μ)
      exact (ha.fun_add hb).congr_deriv (by ring)
    have hderiv_fun : deriv (fun t ↦ C * Real.cos (μ * t) + D * Real.sin (μ * t)) =
        fun t ↦ -C * μ * Real.sin (μ * t) + D * μ * Real.cos (μ * t) :=
      funext fun t ↦ (h1d t).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun,
      h2d.deriv, ← hrepr x (Set.Ioo_subset_Icc_self hx)]
  have hy_zero_ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, y x = 0 := by
    intro x hx
    have h1 := hode x (Set.Ioo_subset_Icc_self hx)
    have h2 := h2_trig x hx
    have hsum : (κ ^ 2 + μ ^ 2) * y x = 0 := by linarith
    have hpos : 0 < κ ^ 2 + μ ^ 2 := by nlinarith [hκ_ioo.1, sq_nonneg μ]
    exact (mul_eq_zero.mp hsum).resolve_left hpos.ne'
  have hcont_y : ContinuousOn y (Set.Icc 0 1) := hcd.continuousOn
  have hclosure : x₀ ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hx₀
  have hy0 : y x₀ = 0 := by
    have htend : Filter.Tendsto y (𝓝[Set.Ioo (0 : ℝ) 1] x₀) (nhds (y x₀)) :=
      (hcont_y x₀ hx₀).mono Set.Ioo_subset_Icc_self
    have htend0 : Filter.Tendsto y (𝓝[Set.Ioo (0 : ℝ) 1] x₀) (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦
        (hy_zero_ioo t ht).symm)
    have : Filter.NeBot (𝓝[Set.Ioo (0 : ℝ) 1] x₀) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
    exact tendsto_nhds_unique htend htend0
  exact hyx₀ hy0

end SpecialSL

section TruncatedSpecialSL

/-- Entry `a₁₁(λ)` of the `N = 6` truncated `α`-p DTM characteristic matrix for the specialized
Sturm–Liouville problem. -/
noncomputable def specialApproxA11 (α lam : ℝ) : ℝ :=
  1 + ((α - 1) ^ 2 + 2 * (α - 1)) * (-lam) / 2 +
    ((α - 1) ^ 4 + 4 * (α - 1) ^ 3) * lam ^ 2 / 24 +
    ((α - 1) ^ 6 + 6 * (α - 1) ^ 5) * (-lam ^ 3) / 720

/-- Unfolding lemma for `specialApproxA11`. -/
theorem specialApproxA11_def (α lam : ℝ) :
    specialApproxA11 α lam =
      1 + ((α - 1) ^ 2 + 2 * (α - 1)) * (-lam) / 2 +
        ((α - 1) ^ 4 + 4 * (α - 1) ^ 3) * lam ^ 2 / 24 +
        ((α - 1) ^ 6 + 6 * (α - 1) ^ 5) * (-lam ^ 3) / 720 :=
  rfl

/-- Entry `a₁₂(λ)` of the `N = 6` truncated `α`-p DTM characteristic matrix for the specialized
Sturm–Liouville problem. -/
noncomputable def specialApproxA12 (α lam : ℝ) : ℝ :=
  α + ((α - 1) ^ 3 + 3 * (α - 1) ^ 2) * (-lam) / 6 +
    ((α - 1) ^ 5 + 5 * (α - 1) ^ 4) * lam ^ 2 / 120

/-- Unfolding lemma for `specialApproxA12`. -/
theorem specialApproxA12_def (α lam : ℝ) :
    specialApproxA12 α lam =
      α + ((α - 1) ^ 3 + 3 * (α - 1) ^ 2) * (-lam) / 6 +
        ((α - 1) ^ 5 + 5 * (α - 1) ^ 4) * lam ^ 2 / 120 :=
  rfl

/-- Entry `a₂₁(λ)` of the `N = 6` truncated `α`-p DTM characteristic matrix for the specialized
Sturm–Liouville problem. -/
noncomputable def specialApproxA21 (α lam : ℝ) : ℝ :=
  1 + (α ^ 2 - 2 * α) * (-lam) / 2 +
    (α ^ 4 - 4 * α ^ 3) * lam ^ 2 / 24 +
    (α ^ 6 - 6 * α ^ 5) * (-lam ^ 3) / 720

/-- Unfolding lemma for `specialApproxA21`. -/
theorem specialApproxA21_def (α lam : ℝ) :
    specialApproxA21 α lam =
      1 + (α ^ 2 - 2 * α) * (-lam) / 2 +
        (α ^ 4 - 4 * α ^ 3) * lam ^ 2 / 24 +
        (α ^ 6 - 6 * α ^ 5) * (-lam ^ 3) / 720 :=
  rfl

/-- Entry `a₂₂(λ)` of the `N = 6` truncated `α`-p DTM characteristic matrix for the specialized
Sturm–Liouville problem. -/
noncomputable def specialApproxA22 (α lam : ℝ) : ℝ :=
  (α - 1) + (α ^ 3 - 3 * α ^ 2) * (-lam) / 6 +
    (α ^ 5 - 5 * α ^ 4) * lam ^ 2 / 120

/-- Unfolding lemma for `specialApproxA22`. -/
theorem specialApproxA22_def (α lam : ℝ) :
    specialApproxA22 α lam =
      (α - 1) + (α ^ 3 - 3 * α ^ 2) * (-lam) / 6 +
        (α ^ 5 - 5 * α ^ 4) * lam ^ 2 / 120 :=
  rfl

/-- Characteristic determinant `a(λ) = a₁₁ a₂₂ - a₁₂ a₂₁` of the `N = 6` truncated `α`-p DTM
boundary system for the specialized Sturm–Liouville problem. -/
noncomputable def specialApproxCharDet (α lam : ℝ) : ℝ :=
  specialApproxA11 α lam * specialApproxA22 α lam -
    specialApproxA12 α lam * specialApproxA21 α lam

/-- Unfolding lemma for `specialApproxCharDet`. -/
theorem specialApproxCharDet_def (α lam : ℝ) :
    specialApproxCharDet α lam =
      specialApproxA11 α lam * specialApproxA22 α lam -
        specialApproxA12 α lam * specialApproxA21 α lam :=
  rfl

/-- Evaluating the left Robin boundary operator `ỹ(0) + ỹ'(0)` on the `N = 6` truncated `α`-p DTM
approximation `alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6` yields
`A * specialApproxA11 α lam + B * specialApproxA12 α lam`. -/
theorem special_trunc6_left_bc (α lam A B : ℝ) :
    alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6 0 +
        deriv (alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6) 0 =
      A * specialApproxA11 α lam + B * specialApproxA12 α lam := by
  rw [alphaInverseDTMTrunc_def, deriv_alphaInverseDTMTrunc, alphaCenter_zero_one,
    specialApproxA11_def, specialApproxA12_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : helmholtzSeq lam A B 0 = A := helmholtzSeq_zero _ _ _
  have h1 : helmholtzSeq lam A B 1 = B := helmholtzSeq_one _ _ _
  have h2 : helmholtzSeq lam A B 2 = A * (-lam) ^ 1 / (2 * 1)! :=
    helmholtzSeq_two_mul _ _ _ 1
  have h3 : helmholtzSeq lam A B 3 = B * (-lam) ^ 1 / (2 * 1 + 1)! :=
    helmholtzSeq_two_mul_add_one _ _ _ 1
  have h4 : helmholtzSeq lam A B 4 = A * (-lam) ^ 2 / (2 * 2)! :=
    helmholtzSeq_two_mul _ _ _ 2
  have h5 : helmholtzSeq lam A B 5 = B * (-lam) ^ 2 / (2 * 2 + 1)! :=
    helmholtzSeq_two_mul_add_one _ _ _ 2
  have h6 : helmholtzSeq lam A B 6 = A * (-lam) ^ 3 / (2 * 3)! :=
    helmholtzSeq_two_mul _ _ _ 3
  rw [h0, h1, h2, h3, h4, h5, h6]
  norm_num [Nat.factorial]
  ring

/-- Evaluating the right Robin boundary operator `ỹ(1) - ỹ'(1)` on the `N = 6` truncated `α`-p DTM
approximation `alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6` yields
`A * specialApproxA21 α lam + B * specialApproxA22 α lam`. -/
theorem special_trunc6_right_bc (α lam A B : ℝ) :
    alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6 1 -
        deriv (alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6) 1 =
      A * specialApproxA21 α lam + B * specialApproxA22 α lam := by
  rw [alphaInverseDTMTrunc_def, deriv_alphaInverseDTMTrunc, alphaCenter_zero_one,
    specialApproxA21_def, specialApproxA22_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : helmholtzSeq lam A B 0 = A := helmholtzSeq_zero _ _ _
  have h1 : helmholtzSeq lam A B 1 = B := helmholtzSeq_one _ _ _
  have h2 : helmholtzSeq lam A B 2 = A * (-lam) ^ 1 / (2 * 1)! :=
    helmholtzSeq_two_mul _ _ _ 1
  have h3 : helmholtzSeq lam A B 3 = B * (-lam) ^ 1 / (2 * 1 + 1)! :=
    helmholtzSeq_two_mul_add_one _ _ _ 1
  have h4 : helmholtzSeq lam A B 4 = A * (-lam) ^ 2 / (2 * 2)! :=
    helmholtzSeq_two_mul _ _ _ 2
  have h5 : helmholtzSeq lam A B 5 = B * (-lam) ^ 2 / (2 * 2 + 1)! :=
    helmholtzSeq_two_mul_add_one _ _ _ 2
  have h6 : helmholtzSeq lam A B 6 = A * (-lam) ^ 3 / (2 * 3)! :=
    helmholtzSeq_two_mul _ _ _ 3
  rw [h0, h1, h2, h3, h4, h5, h6]
  norm_num [Nat.factorial]
  ring

/-- Vanishing of `specialApproxCharDet α lam` is equivalent to the existence of a nontrivial pair
`(A, B) ≠ (0, 0)` for which the `N = 6` truncated `α`-p DTM approximation satisfies both Robin
boundary conditions `ỹ(0) + ỹ'(0) = 0` and `ỹ(1) - ỹ'(1) = 0`. -/
theorem specialApproxCharDet_eq_zero_iff_nontrivial_truncBC (α lam : ℝ) :
    specialApproxCharDet α lam = 0 ↔
      ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
        alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6 0 +
            deriv (alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6) 0 = 0 ∧
        alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6 1 -
            deriv (alphaInverseDTMTrunc (helmholtzSeq lam A B) 0 1 α 6) 1 = 0 := by
  simp_rw [special_trunc6_left_bc, special_trunc6_right_bc]
  rw [specialApproxCharDet_def]
  constructor
  · intro hdet
    by_cases hrow1 : specialApproxA11 α lam = 0 ∧ specialApproxA12 α lam = 0
    · by_cases hrow2 : specialApproxA21 α lam = 0 ∧ specialApproxA22 α lam = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hrow1.1], by simp [hrow2.1]⟩
      · refine ⟨specialApproxA22 α lam, -specialApproxA21 α lam, ?_,
          by simp [hrow1.1, hrow1.2], by ring⟩
        by_contra hzero
        push Not at hzero
        exact hrow2 ⟨neg_eq_zero.mp hzero.2, hzero.1⟩
    · refine ⟨specialApproxA12 α lam, -specialApproxA11 α lam, ?_, by ring, ?_⟩
      · by_contra hzero
        push Not at hzero
        exact hrow1 ⟨neg_eq_zero.mp hzero.2, hzero.1⟩
      · linear_combination -hdet
  · rintro ⟨A, B, hAB, h1, h2⟩
    have hdetA : (specialApproxA11 α lam * specialApproxA22 α lam -
        specialApproxA12 α lam * specialApproxA21 α lam) * A = 0 := by
      linear_combination specialApproxA22 α lam * h1 - specialApproxA12 α lam * h2
    have hdetB : (specialApproxA11 α lam * specialApproxA22 α lam -
        specialApproxA12 α lam * specialApproxA21 α lam) * B = 0 := by
      linear_combination -specialApproxA21 α lam * h1 + specialApproxA11 α lam * h2
    rcases hAB with hA | hB
    · exact (mul_eq_zero.mp hdetA).resolve_right hA
    · exact (mul_eq_zero.mp hdetB).resolve_right hB

/-- Exact quintic polynomial expansion of `specialApproxCharDet (1 / 2) lam`. -/
theorem specialApproxCharDet_half (lam : ℝ) :
    specialApproxCharDet (1 / 2) lam =
      -1 - lam / 6 + 11 * lam ^ 2 / 120 - 89 * lam ^ 3 / 15360 +
        299 * lam ^ 4 / 2211840 - 11 * lam ^ 5 / 9830400 := by
  rw [specialApproxCharDet_def, specialApproxA11_def, specialApproxA12_def,
    specialApproxA21_def, specialApproxA22_def]
  ring

/-- Existence of a positive approximate eigenvalue root `lam ∈ (5, 6)` of the `α = 1 / 2`, `N = 6`
characteristic quintic, approximating the first positive eigenvalue `λ₁ ≈ 5.4341`. -/
theorem exists_pos_root_specialApproxCharDet_half_Ioo :
    ∃ lam ∈ Set.Ioo (5 : ℝ) 6, specialApproxCharDet (1 / 2) lam = 0 := by
  have hcont : ContinuousOn (specialApproxCharDet (1 / 2)) (Set.Icc 5 6) := by
    have hfun : specialApproxCharDet (1 / 2) = fun lam ↦
        -1 - lam / 6 + 11 * lam ^ 2 / 120 - 89 * lam ^ 3 / 15360 +
          299 * lam ^ 4 / 2211840 - 11 * lam ^ 5 / 9830400 :=
      funext specialApproxCharDet_half
    rw [hfun]
    fun_prop
  have h5 : specialApproxCharDet (1 / 2) 5 < 0 := by
    rw [specialApproxCharDet_half]
    norm_num
  have h6 : 0 < specialApproxCharDet (1 / 2) 6 := by
    rw [specialApproxCharDet_half]
    norm_num
  obtain ⟨lam, hmem, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 6) hcont ⟨h5.le, h6.le⟩
  have hne5 : lam ≠ 5 := by
    rintro rfl
    linarith
  have hne6 : lam ≠ 6 := by
    rintro rfl
    linarith
  exact ⟨lam, ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne5), lt_of_le_of_ne hmem.2 hne6⟩, hroot⟩

/-- Existence of a negative approximate eigenvalue root `lam ∈ (-3, -2)` of the `α = 1 / 2`,
`N = 6` characteristic quintic, approximating the negative eigenvalue `λ₀ ≈ -2.3821`. -/
theorem exists_neg_root_specialApproxCharDet_half_Ioo :
    ∃ lam ∈ Set.Ioo (-3 : ℝ) (-2), specialApproxCharDet (1 / 2) lam = 0 := by
  have hcont : ContinuousOn (specialApproxCharDet (1 / 2)) (Set.Icc (-3) (-2)) := by
    have hfun : specialApproxCharDet (1 / 2) = fun lam ↦
        -1 - lam / 6 + 11 * lam ^ 2 / 120 - 89 * lam ^ 3 / 15360 +
          299 * lam ^ 4 / 2211840 - 11 * lam ^ 5 / 9830400 :=
      funext specialApproxCharDet_half
    rw [hfun]
    fun_prop
  have h3 : 0 < specialApproxCharDet (1 / 2) (-3) := by
    rw [specialApproxCharDet_half]
    norm_num
  have h2 : specialApproxCharDet (1 / 2) (-2) < 0 := by
    rw [specialApproxCharDet_half]
    norm_num
  obtain ⟨lam, hmem, hroot⟩ :=
    intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ -2) hcont ⟨h2.le, h3.le⟩
  have hne3 : lam ≠ -3 := by
    rintro rfl
    linarith
  have hne2 : lam ≠ -2 := by
    rintro rfl
    linarith
  exact ⟨lam, ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne3), lt_of_le_of_ne hmem.2 hne2⟩, hroot⟩

end TruncatedSpecialSL

end Papers.arxiv_1507_03803.DiffTransform
