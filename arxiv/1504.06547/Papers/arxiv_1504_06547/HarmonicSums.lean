module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "Some inverse problems
   associated with Hill operator", arXiv:1504.06547v1, https://arxiv.org/abs/1504.06547. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Forbidden-Index Sets and Harmonic Partial-Fraction Bounds for Hill Operators

Domain equivalences and one-dimensional harmonic/square-reciprocal series bounds used in the
Fourier–eigenfunction iteration method of Alp Arslan Kıraç, *Some inverse problems associated with
Hill operator* (`arXiv:1504.06547v1`, public domain), proved under standard Lean axioms:

1. **Forbidden-index sets and reindexing equivalences**: `ForbidTwo`, `ForbidPm`, and explicit
   subtype equivalences for reflection (`m ↦ -m`), shift (`m ↦ K - m`), double-sum reindexing
   (`(m₁, m₂) ↦ (m₁, m₁ + m₂)` and `(m₁, m₂) ↦ (-m₁ - m₂, m₂)`), and triple-sum reindexing
   (`(m₁, m₂, m₃) ↦ (m₁, m₁ + m₂, m₁ + m₂ + m₃)`).
2. **Harmonic and square-reciprocal bounds (for `K : ℕ`, `2 ≤ K`)**:
   * `summable_inv_sq_nonzero_int` and `tsum_inv_sq_nonzero_int_le`:
     `∑' m : {m : ℤ // m ≠ 0}, (m ^ 2)⁻¹ ≤ 4`.
   * `summable_inv_abs_mul_sub` and `tsum_inv_abs_mul_sub_le`:
     `∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K}, |m * (K - m)|⁻¹ ≤ 8 * (Real.log K + 1) / K`.
   * `summable_inv_sq_mul_sub_sq` and `tsum_inv_sq_mul_sub_sq_le`:
     `∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K}, (m ^ 2 * (K - m) ^ 2)⁻¹ ≤ 16 / K ^ 2`.
   * `±K` and `-K` variants over `{m : ℤ // m ≠ 0 ∧ m ≠ K ∧ m ≠ -K}` and
     `{m : ℤ // m ≠ 0 ∧ m ≠ -K}`.
3. **Log-harmonic convolution bounds (`b₁`, `b'₁`)**:
   `summable_inv_sq_mul_sub_sq_log`, `tsum_inv_sq_mul_sub_sq_log_le`,
   `tsum_b1_conv_of_log_add_one_le`, `tsum_b1_conv_of_log_le`, `tsum_b1_conv_of_inv_le`,
   `norm_tsum_b1_le`, and `norm_tsum_b1_neg_le`.

## Main declarations

* `Papers.arxiv_1504_06547.ForbidTwo`, `Papers.arxiv_1504_06547.ForbidPm`,
  `Papers.arxiv_1504_06547.forbidTwoNegEquiv`, `Papers.arxiv_1504_06547.forbidTwoShiftEquiv`,
  `Papers.arxiv_1504_06547.forbidTwoPairEquiv`,
  `Papers.arxiv_1504_06547.forbidTwoPairSwapEquiv`,
  `Papers.arxiv_1504_06547.forbidTwoTripleEquiv`.
* `Papers.arxiv_1504_06547.summable_inv_sq_nonzero_int`,
  `Papers.arxiv_1504_06547.tsum_inv_sq_nonzero_int_le`,
  `Papers.arxiv_1504_06547.inv_norm_lambda_le`.
* `Papers.arxiv_1504_06547.summable_inv_abs_mul_sub`,
  `Papers.arxiv_1504_06547.tsum_inv_abs_mul_sub_le`,
  `Papers.arxiv_1504_06547.summable_inv_sq_mul_sub_sq`,
  `Papers.arxiv_1504_06547.tsum_inv_sq_mul_sub_sq_le`,
  `Papers.arxiv_1504_06547.summable_inv_abs_mul_sub_pm`,
  `Papers.arxiv_1504_06547.tsum_inv_abs_mul_sub_pm_le`,
  `Papers.arxiv_1504_06547.summable_inv_abs_mul_add_pm`,
  `Papers.arxiv_1504_06547.tsum_inv_abs_mul_add_pm_le`,
  `Papers.arxiv_1504_06547.summable_inv_sq_mul_sub_sq_pm`,
  `Papers.arxiv_1504_06547.tsum_inv_sq_mul_sub_sq_pm_le`,
  `Papers.arxiv_1504_06547.summable_inv_sq_mul_add_sq_pm`,
  `Papers.arxiv_1504_06547.tsum_inv_sq_mul_add_sq_pm_le`,
  `Papers.arxiv_1504_06547.summable_inv_abs_mul_add_neg`,
  `Papers.arxiv_1504_06547.tsum_inv_abs_mul_add_neg_le`.
* `Papers.arxiv_1504_06547.summable_inv_sq_mul_sub_sq_log`,
  `Papers.arxiv_1504_06547.tsum_inv_sq_mul_sub_sq_log_le`,
  `Papers.arxiv_1504_06547.tsum_b1_conv_of_log_add_one_le`,
  `Papers.arxiv_1504_06547.tsum_b1_conv_of_log_le`,
  `Papers.arxiv_1504_06547.tsum_b1_conv_of_inv_le`,
  `Papers.arxiv_1504_06547.norm_tsum_b1_le`,
  `Papers.arxiv_1504_06547.norm_tsum_b1_neg_le`.

## Source correspondence

* `main.tex` (`arXiv:1504.06547v1`):
  * display `main.tex:225` and Eq. (2.16) — harmonic partial-fraction and inverse-square sums.
  * Eqs. `(b1o)`–`(b1oprime)` — quadratic-convolution bounds for `b₁` and `b'₁`.
-/

@[expose] public section

noncomputable section

open Complex Real
open scoped BigOperators

namespace Papers.arxiv_1504_06547

/-! ### 1. Forbidden-Index Sets and Reindexing Equivalences -/

/-- Set of integers excluding `0` and `K`. -/
def ForbidTwo (K : ℤ) : Set ℤ := {m | m ≠ 0 ∧ m ≠ K}

/-- Definitional characterization of `ForbidTwo`. -/
theorem forbidTwo_def (K : ℤ) : ForbidTwo K = {m : ℤ | m ≠ 0 ∧ m ≠ K} := rfl

@[simp, grind =]
theorem mem_forbidTwo_iff {K m : ℤ} : m ∈ ForbidTwo K ↔ m ≠ 0 ∧ m ≠ K := Iff.rfl

/-- Set of integers excluding `0`, `K`, and `-K`. -/
def ForbidPm (K : ℤ) : Set ℤ := {m | m ≠ 0 ∧ m ≠ K ∧ m ≠ -K}

/-- Definitional characterization of `ForbidPm`. -/
theorem forbidPm_def (K : ℤ) : ForbidPm K = {m : ℤ | m ≠ 0 ∧ m ≠ K ∧ m ≠ -K} := rfl

@[simp, grind =]
theorem mem_forbidPm_iff {K m : ℤ} : m ∈ ForbidPm K ↔ m ≠ 0 ∧ m ≠ K ∧ m ≠ -K := Iff.rfl

/-- Reflection equivalence `m ↦ -m` between `ForbidTwo K` and `ForbidTwo (-K)`. -/
def forbidTwoNegEquiv (K : ℤ) :
    {m : ℤ // m ≠ 0 ∧ m ≠ K} ≃ {m : ℤ // m ≠ 0 ∧ m ≠ -K} where
  toFun m := ⟨-m.1, neg_ne_zero.mpr m.2.1, fun h ↦ m.2.2 (by omega)⟩
  invFun m := ⟨-m.1, neg_ne_zero.mpr m.2.1, fun h ↦ m.2.2 (by omega)⟩
  left_inv m := Subtype.ext (neg_neg m.1)
  right_inv m := Subtype.ext (neg_neg m.1)

@[simp]
theorem forbidTwoNegEquiv_apply (K : ℤ) (m : {m : ℤ // m ≠ 0 ∧ m ≠ K}) :
    (forbidTwoNegEquiv K m : ℤ) = -m.1 := rfl

@[simp]
theorem forbidTwoNegEquiv_symm_apply (K : ℤ) (m : {m : ℤ // m ≠ 0 ∧ m ≠ -K}) :
    ((forbidTwoNegEquiv K).symm m : ℤ) = -m.1 := rfl

/-- Shift involution `m ↦ K - m` on `{m : ℤ // m ≠ 0 ∧ m ≠ K}`. -/
def forbidTwoShiftEquiv (K : ℤ) :
    {m : ℤ // m ≠ 0 ∧ m ≠ K} ≃ {m : ℤ // m ≠ 0 ∧ m ≠ K} where
  toFun m := ⟨K - m.1, sub_ne_zero.mpr m.2.2.symm, fun h ↦ m.2.1 (by omega)⟩
  invFun m := ⟨K - m.1, sub_ne_zero.mpr m.2.2.symm, fun h ↦ m.2.1 (by omega)⟩
  left_inv m := Subtype.ext (by ring)
  right_inv m := Subtype.ext (by ring)

@[simp]
theorem forbidTwoShiftEquiv_apply (K : ℤ) (m : {m : ℤ // m ≠ 0 ∧ m ≠ K}) :
    (forbidTwoShiftEquiv K m : ℤ) = K - m.1 := rfl

@[simp]
theorem forbidTwoShiftEquiv_symm_apply (K : ℤ) (m : {m : ℤ // m ≠ 0 ∧ m ≠ K}) :
    ((forbidTwoShiftEquiv K).symm m : ℤ) = K - m.1 := rfl

/-- Double-sum partial-sum reindexing `(m₁, m₂) ↦ (m₁, m₁ + m₂)`. -/
def forbidTwoPairEquiv (K : ℤ) :
    {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K} ≃
      {m : ℤ // m ≠ 0 ∧ m ≠ K} × {m : ℤ // m ≠ 0 ∧ m ≠ K} where
  toFun p := (⟨p.1.1, p.2.1, p.2.2.1⟩, ⟨p.1.1 + p.1.2, p.2.2.2.1, p.2.2.2.2⟩)
  invFun q := ⟨(q.1.1, q.2.1 - q.1.1), q.1.2.1, q.1.2.2,
    by simpa [add_sub_cancel] using q.2.2.1, by simpa [add_sub_cancel] using q.2.2.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by ring))
  right_inv q := Prod.ext (Subtype.ext rfl) (Subtype.ext (by ring))

@[simp]
theorem forbidTwoPairEquiv_apply (K : ℤ)
    (p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K}) :
    ((forbidTwoPairEquiv K p).1 : ℤ) = p.1.1 ∧
    ((forbidTwoPairEquiv K p).2 : ℤ) = p.1.1 + p.1.2 :=
  ⟨rfl, rfl⟩

@[simp]
theorem forbidTwoPairEquiv_symm_apply (K : ℤ)
    (q : {m : ℤ // m ≠ 0 ∧ m ≠ K} × {m : ℤ // m ≠ 0 ∧ m ≠ K}) :
    ((forbidTwoPairEquiv K).symm q : ℤ × ℤ) = (q.1.1, q.2.1 - q.1.1) := rfl

/-- Double-sum swap equivalence `(m₁, m₂) ↦ (-m₁ - m₂, m₂)` matching `a₂` and `a'₂`. -/
def forbidTwoPairSwapEquiv (K : ℤ) :
    {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K} ≃
      {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -K} where
  toFun p := ⟨(-p.1.1 - p.1.2, p.1.2),
    fun h ↦ p.2.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.2 (by dsimp at h; omega),
    fun h ↦ p.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.1 (by dsimp at h; omega)⟩
  invFun p := ⟨(-p.1.1 - p.1.2, p.1.2),
    fun h ↦ p.2.2.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.2.2 (by dsimp at h; omega),
    fun h ↦ p.2.1 (by dsimp at h; omega), fun h ↦ p.2.2.1 (by dsimp at h; omega)⟩
  left_inv p := Subtype.ext (Prod.ext (by ring) rfl)
  right_inv p := Subtype.ext (Prod.ext (by ring) rfl)

@[simp]
theorem forbidTwoPairSwapEquiv_apply (K : ℤ)
    (p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ K}) :
    (forbidTwoPairSwapEquiv K p : ℤ × ℤ) = (-p.1.1 - p.1.2, p.1.2) := rfl

@[simp]
theorem forbidTwoPairSwapEquiv_symm_apply (K : ℤ)
    (p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.1 ≠ -K ∧ p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ -K}) :
    ((forbidTwoPairSwapEquiv K).symm p : ℤ × ℤ) = (-p.1.1 - p.1.2, p.1.2) := rfl

/-- Triple-sum partial-sum reindexing `(m₁, m₂, m₃) ↦ (m₁, m₁ + m₂, m₁ + m₂ + m₃)`. -/
def forbidTwoTripleEquiv (K : ℤ) :
    {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ K ∧
        p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ K ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ K} ≃
      {m : ℤ // m ≠ 0 ∧ m ≠ K} × {m : ℤ // m ≠ 0 ∧ m ≠ K} × {m : ℤ // m ≠ 0 ∧ m ≠ K} where
  toFun p :=
    (⟨p.1.1, p.2.1, p.2.2.1⟩,
     ⟨p.1.1 + p.1.2.1, p.2.2.2.1, p.2.2.2.2.1⟩,
     ⟨p.1.1 + p.1.2.1 + p.1.2.2, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩)
  invFun q :=
    ⟨(q.1.1, q.2.1.1 - q.1.1, q.2.2.1 - q.2.1.1),
     q.1.2.1, q.1.2.2,
     by simpa [add_sub_cancel] using q.2.1.2.1,
     by simpa [add_sub_cancel] using q.2.1.2.2,
     by simpa [add_sub_cancel] using q.2.2.2.1,
     by simpa [add_sub_cancel] using q.2.2.2.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Prod.ext (by ring) (by ring)))
  right_inv q :=
    Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext (by ring)) (Subtype.ext (by ring)))

@[simp]
theorem forbidTwoTripleEquiv_apply (K : ℤ)
    (p : {p : ℤ × ℤ × ℤ //
        p.1 ≠ 0 ∧ p.1 ≠ K ∧
        p.1 + p.2.1 ≠ 0 ∧ p.1 + p.2.1 ≠ K ∧
        p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ K}) :
    ((forbidTwoTripleEquiv K p).1 : ℤ) = p.1.1 ∧
    ((forbidTwoTripleEquiv K p).2.1 : ℤ) = p.1.1 + p.1.2.1 ∧
    ((forbidTwoTripleEquiv K p).2.2 : ℤ) = p.1.1 + p.1.2.1 + p.1.2.2 :=
  ⟨rfl, rfl, rfl⟩

@[simp]
theorem forbidTwoTripleEquiv_symm_apply (K : ℤ)
    (q : {m : ℤ // m ≠ 0 ∧ m ≠ K} × {m : ℤ // m ≠ 0 ∧ m ≠ K} × {m : ℤ // m ≠ 0 ∧ m ≠ K}) :
    ((forbidTwoTripleEquiv K).symm q : ℤ × ℤ × ℤ) =
      (q.1.1, q.2.1.1 - q.1.1, q.2.2.1 - q.2.1.1) := rfl

/-! ### 2. Harmonic Partial-Fraction Sum Bounds -/

private def forbidTwoSplitEquiv (K : ℕ) (hK : 1 ≤ K) :
    (ℕ ⊕ Fin (K - 1)) ⊕ ℕ ≃ {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} where
  toFun
    | .inl (.inl n) => ⟨-((n + 1 : ℕ) : ℤ), by omega, by omega⟩
    | .inl (.inr j) => ⟨((j.1 + 1 : ℕ) : ℤ), by omega, by omega⟩
    | .inr n => ⟨((K + n + 1 : ℕ) : ℤ), by omega, by omega⟩
  invFun m :=
    if hm0 : m.1 < 0 then .inl (.inl (Int.natAbs m.1 - 1))
    else if hmK : m.1 < (K : ℤ) then
      .inl (.inr ⟨Int.natAbs m.1 - 1, by
        have : 1 ≤ Int.natAbs m.1 := by omega
        have : Int.natAbs m.1 < K := by omega
        omega⟩)
    else .inr (Int.natAbs m.1 - K - 1)
  left_inv x := by
    rcases x with (n | j) | n
    · dsimp; rw [dite_eq_left (by omega)]
      exact congrArg (Sum.inl ∘ Sum.inl) (by omega)
    · dsimp; have hj : j.1 < K - 1 := j.2
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
    · dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg Sum.inr (by omega)
  right_inv m := by
    ext; rcases m with ⟨m, hm0, hmK⟩; dsimp
    by_cases h1 : m < 0
    · rw [dite_eq_left h1]; dsimp; omega
    · by_cases h2 : m < (K : ℤ)
      · rw [dite_eq_right h1, dite_eq_left h2]; dsimp; omega
      · rw [dite_eq_right h1, dite_eq_right h2]; dsimp; omega

private def nonzeroIntSplitEquiv : ℕ ⊕ ℕ ≃ {m : ℤ // m ≠ 0} where
  toFun
    | .inl n => ⟨-((n + 1 : ℕ) : ℤ), by omega⟩
    | .inr n => ⟨((n + 1 : ℕ) : ℤ), by omega⟩
  invFun m := if m.1 < 0 then .inl (Int.natAbs m.1 - 1) else .inr (Int.natAbs m.1 - 1)
  left_inv x := by
    rcases x with n | n
    · dsimp; rw [ite_eq_left (by omega)]; congr 1
    · dsimp; rw [ite_eq_right (by omega)]; congr 1
  right_inv m := by
    ext; rcases m with ⟨m, hm⟩; dsimp
    by_cases h : m < 0
    · rw [ite_eq_left h]; dsimp; omega
    · rw [ite_eq_right h]; dsimp; omega

private lemma tsum_subtype_le_of_inj {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (i : α → β) (hi : Function.Injective i) (hg : Summable g)
    (hg0 : ∀ b, 0 ≤ g b) (hf0 : ∀ a, 0 ≤ f a) (hle : ∀ a, f a ≤ g (i a)) :
    Summable f ∧ ∑' a, f a ≤ ∑' b, g b := by
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hle (hg.comp_injective hi)
  exact ⟨hf, hf.tsum_le_tsum_of_inj i hi (fun b _ ↦ hg0 b) hle hg⟩

private lemma summable_and_tsum_nonzero_int {f : ℕ → ℝ}
    (hf : Summable f) {B : ℝ} (hB : ∑' n, f n ≤ B) :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ f (Int.natAbs m.1 - 1)) ∧
      ∑' m : {m : ℤ // m ≠ 0}, f (Int.natAbs m.1 - 1) ≤ 2 * B := by
  let g : {m : ℤ // m ≠ 0} → ℝ := fun m ↦ f (Int.natAbs m.1 - 1)
  have hL_eq : ∀ n : ℕ, g (nonzeroIntSplitEquiv (.inl n)) = f n := fun n ↦ by
    dsimp only [g, nonzeroIntSplitEquiv, Equiv.coe_fn_mk]; congr 1
  have hR_eq : ∀ n : ℕ, g (nonzeroIntSplitEquiv (.inr n)) = f n := fun n ↦ by
    dsimp only [g, nonzeroIntSplitEquiv, Equiv.coe_fn_mk]; congr 1
  have hs_sum : Summable (fun x ↦ g (nonzeroIntSplitEquiv x)) :=
    Summable.sum _ (hf.congr fun n ↦ (hL_eq n).symm) (hf.congr fun n ↦ (hR_eq n).symm)
  have hs : Summable g := nonzeroIntSplitEquiv.summable_iff.mp hs_sum
  have hsL : Summable (fun n ↦ g (nonzeroIntSplitEquiv (.inl n))) :=
    hs_sum.comp_injective Sum.inl_injective
  have hsR : Summable (fun n ↦ g (nonzeroIntSplitEquiv (.inr n))) :=
    hs_sum.comp_injective Sum.inr_injective
  refine ⟨hs, ?_⟩
  rw [← nonzeroIntSplitEquiv.tsum_eq g, hsL.tsum_sum hsR,
    tsum_congr hL_eq, tsum_congr hR_eq]
  linarith

private lemma sum_Ico_recip_sub_le (K N : ℕ) :
    ∑ i ∈ Finset.range N, ((i + 1 : ℝ)⁻¹ - (i + 1 + K : ℝ)⁻¹) ≤ (harmonic K : ℝ) := by
  have h1 : ∑ i ∈ Finset.range N, (i + 1 : ℝ)⁻¹ =
      ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ)⁻¹ := by
    have hcast : ∑ i ∈ Finset.range N, (i + 1 : ℝ)⁻¹ =
        ∑ i ∈ Finset.Ico 0 N, (((i + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Finset.range_eq_Ico]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
    rw [hcast, Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ)⁻¹) 0 N 1]
  have h2 : ∑ i ∈ Finset.range N, (i + 1 + K : ℝ)⁻¹ =
      ∑ j ∈ Finset.Ico (K + 1) (N + K + 1), (j : ℝ)⁻¹ := by
    have hcast : ∑ i ∈ Finset.range N, (i + 1 + K : ℝ)⁻¹ =
        ∑ i ∈ Finset.Ico 0 N, (((i + (K + 1) : ℕ) : ℝ)⁻¹) := by
      rw [Finset.range_eq_Ico]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
    rw [hcast, Finset.sum_Ico_add' (fun j : ℕ ↦ (j : ℝ)⁻¹) 0 N (K + 1)]
    exact Finset.sum_congr (by congr 1; omega) fun _ _ ↦ rfl
  have hharm : (harmonic K : ℝ) = ∑ j ∈ Finset.Ico 1 (K + 1), (j : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_sub_distrib, h1, h2, hharm]
  rcases le_or_gt N K with hNK | hKN
  · have hle : ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ)⁻¹ ≤
        ∑ j ∈ Finset.Ico 1 (K + 1), (j : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        fun _ _ _ ↦ by positivity
    have hpos : 0 ≤ ∑ j ∈ Finset.Ico (K + 1) (N + K + 1), (j : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  · have ha := (Finset.sum_Ico_consecutive (fun j : ℕ ↦ (j : ℝ)⁻¹)
      (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ N + 1)).symm
    have hb := (Finset.sum_Ico_consecutive (fun j : ℕ ↦ (j : ℝ)⁻¹)
      (by omega : K + 1 ≤ N + 1) (by omega : N + 1 ≤ N + K + 1)).symm
    have hpos : 0 ≤ ∑ j ∈ Finset.Ico (N + 1) (N + K + 1), (j : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith

private lemma inv_nat_mul_add_summary (K : ℕ) (hK : 1 ≤ K) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 1 + K))⁻¹) ∧
      ∑' n : ℕ, ((n + 1 : ℝ) * (n + 1 + K))⁻¹ ≤ (Real.log K + 1) / K := by
  have hbound : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((i + 1 : ℝ) * (i + 1 + K))⁻¹ ≤
      (K : ℝ)⁻¹ * (harmonic K : ℝ) := by
    intro N
    have hKpos : (0 : ℝ) < K := by positivity
    rw [← mul_le_mul_iff_right₀ hKpos, Finset.mul_sum]
    calc ∑ i ∈ Finset.range N, (K : ℝ) * ((i + 1 : ℝ) * (i + 1 + K))⁻¹
        = ∑ i ∈ Finset.range N, ((i + 1 : ℝ)⁻¹ - (i + 1 + K : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi1 : (0 : ℝ) < i + 1 := by positivity
          have hi2 : (0 : ℝ) < i + 1 + K := by positivity
          field_simp; ring
      _ ≤ (harmonic K : ℝ) := sum_Ico_recip_sub_le K N
      _ = (K : ℝ) * ((K : ℝ)⁻¹ * (harmonic K : ℝ)) := by field_simp
  refine ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hbound, ?_⟩
  calc ∑' n : ℕ, ((n + 1 : ℝ) * (n + 1 + K))⁻¹
      ≤ (K : ℝ)⁻¹ * (harmonic K : ℝ) := Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hbound
    _ ≤ (K : ℝ)⁻¹ * (1 + Real.log K) := by gcongr; exact harmonic_le_one_add_log K
    _ = (Real.log K + 1) / K := by ring

private lemma sum_fin_inv_mul_sub_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ j : Fin (K - 1), ((j.1 + 1 : ℝ) * ((K : ℝ) - (j.1 + 1 : ℝ)))⁻¹ ≤
      2 * (Real.log K + 1) / K := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hsplit : ∑ j : Fin (K - 1), ((j.1 + 1 : ℝ) * ((K : ℝ) - (j.1 + 1 : ℝ)))⁻¹ =
      (K : ℝ)⁻¹ * (∑ j : Fin (K - 1), (j.1 + 1 : ℝ)⁻¹ +
        ∑ j : Fin (K - 1), ((K : ℝ) - (j.1 + 1 : ℝ))⁻¹) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : (0 : ℝ) < j.1 + 1 := by positivity
    have hj2 : (0 : ℝ) < (K : ℝ) - (j.1 + 1 : ℝ) := by
      have hcast : (j.1 : ℝ) + 1 < K := by exact_mod_cast (by omega : j.1 + 1 < K)
      linarith
    field_simp; ring
  have hrefl : ∑ j : Fin (K - 1), ((K : ℝ) - (j.1 + 1 : ℝ))⁻¹ =
      ∑ j : Fin (K - 1), (j.1 + 1 : ℝ)⁻¹ := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have h1 : j.1 + 1 ≤ K - 1 := j.2
    have h2 : 1 ≤ K - 1 := Nat.le_trans (Nat.le_add_left 1 j.1) h1
    rw [Nat.cast_sub h1, Nat.cast_sub hK]
    push_cast
    ring
  have hharm : ∑ j : Fin (K - 1), (j.1 + 1 : ℝ)⁻¹ = (harmonic (K - 1) : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    have h1 : ∑ j : Fin (K - 1), (j.1 + 1 : ℝ)⁻¹ =
        ∑ i ∈ Finset.range (K - 1), (((i + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i + 1 : ℝ)⁻¹)]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
    rw [h1]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hmono : (harmonic (K - 1) : ℝ) ≤ (harmonic K : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le K 1))
      fun _ _ _ ↦ by positivity
  rw [hsplit, hrefl, hharm]
  calc (K : ℝ)⁻¹ * ((harmonic (K - 1) : ℝ) + (harmonic (K - 1) : ℝ))
      ≤ (K : ℝ)⁻¹ * ((harmonic K : ℝ) + (harmonic K : ℝ)) := by gcongr
    _ ≤ (K : ℝ)⁻¹ * ((1 + Real.log K) + (1 + Real.log K)) := by
        gcongr <;> exact harmonic_le_one_add_log K
    _ = 2 * (Real.log K + 1) / K := by ring

private lemma tsum_forbidTwoSplit_eq {K : ℕ} (hK : 1 ≤ K)
    (f : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} → ℝ)
    (hsLL : Summable (fun n : ℕ ↦ f (forbidTwoSplitEquiv K hK (.inl (.inl n)))))
    (hsR : Summable (fun n : ℕ ↦ f (forbidTwoSplitEquiv K hK (.inr n)))) :
    Summable f ∧
      ∑' m, f m =
        (∑' n : ℕ, f (forbidTwoSplitEquiv K hK (.inl (.inl n)))) +
          (∑ j : Fin (K - 1), f (forbidTwoSplitEquiv K hK (.inl (.inr j)))) +
          (∑' n : ℕ, f (forbidTwoSplitEquiv K hK (.inr n))) := by
  have hL : HasSum (fun x : ℕ ⊕ Fin (K - 1) ↦ f (forbidTwoSplitEquiv K hK (.inl x)))
      ((∑' n : ℕ, f (forbidTwoSplitEquiv K hK (.inl (.inl n)))) +
        (∑ j : Fin (K - 1), f (forbidTwoSplitEquiv K hK (.inl (.inr j))))) := by
    have h1 : HasSum ((fun x : ℕ ⊕ Fin (K - 1) ↦ f (forbidTwoSplitEquiv K hK (.inl x))) ∘ Sum.inl)
        (∑' n : ℕ, f (forbidTwoSplitEquiv K hK (.inl (.inl n)))) := hsLL.hasSum
    have h2 : HasSum ((fun x : ℕ ⊕ Fin (K - 1) ↦ f (forbidTwoSplitEquiv K hK (.inl x))) ∘ Sum.inr)
        (∑ j : Fin (K - 1), f (forbidTwoSplitEquiv K hK (.inl (.inr j)))) :=
      hasSum_fintype _
    exact HasSum.sum h1 h2
  have hE : HasSum (fun x ↦ f (forbidTwoSplitEquiv K hK x))
      ((∑' n : ℕ, f (forbidTwoSplitEquiv K hK (.inl (.inl n)))) +
        (∑ j : Fin (K - 1), f (forbidTwoSplitEquiv K hK (.inl (.inr j)))) +
        (∑' n : ℕ, f (forbidTwoSplitEquiv K hK (.inr n)))) :=
    HasSum.sum (f := fun x ↦ f (forbidTwoSplitEquiv K hK x)) hL hsR.hasSum
  have hf := (forbidTwoSplitEquiv K hK).hasSum_iff.mp hE
  exact ⟨hf.summable, hf.tsum_eq⟩

private lemma inv_abs_mul_sub_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K := by
  have hK1 : 1 ≤ K := by omega
  obtain ⟨hs_nat, hts_nat⟩ := inv_nat_mul_add_summary K hK1
  let f : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} → ℝ := fun m ↦ (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹
  have hL1 : ∀ n : ℕ, f (forbidTwoSplitEquiv K hK1 (.inl (.inl n))) =
      ((n + 1 : ℝ) * (n + 1 + K))⁻¹ := fun n ↦ by
    dsimp only [f, forbidTwoSplitEquiv, Equiv.coe_fn_mk]
    push_cast
    have hmul : -((n : ℝ) + 1) * ((K : ℝ) - -((n : ℝ) + 1)) =
        -((n + 1 : ℝ) * (n + 1 + K)) := by ring
    rw [hmul, abs_neg, abs_of_pos (by positivity)]
  have hR1 : ∀ n : ℕ, f (forbidTwoSplitEquiv K hK1 (.inr n)) =
      ((n + 1 : ℝ) * (n + 1 + K))⁻¹ := fun n ↦ by
    dsimp only [f, forbidTwoSplitEquiv, Equiv.coe_fn_mk]
    push_cast
    have hmul : ((K : ℝ) + n + 1) * ((K : ℝ) - ((K : ℝ) + n + 1)) =
        -((n + 1 : ℝ) * (n + 1 + K)) := by ring
    rw [hmul, abs_neg, abs_of_pos (by positivity)]
  have hsLL : Summable (fun n : ℕ ↦ f (forbidTwoSplitEquiv K hK1 (.inl (.inl n)))) :=
    hs_nat.congr fun n ↦ (hL1 n).symm
  have hsR : Summable (fun n : ℕ ↦ f (forbidTwoSplitEquiv K hK1 (.inr n))) :=
    hs_nat.congr fun n ↦ (hR1 n).symm
  obtain ⟨hs, heq⟩ := tsum_forbidTwoSplit_eq hK1 f hsLL hsR
  refine ⟨hs, ?_⟩
  have hmid : ∑ j : Fin (K - 1), f (forbidTwoSplitEquiv K hK1 (.inl (.inr j))) =
      ∑ j : Fin (K - 1), ((j.1 + 1 : ℝ) * ((K : ℝ) - (j.1 + 1 : ℝ)))⁻¹ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, forbidTwoSplitEquiv, Equiv.coe_fn_mk]
    push_cast
    have hj : (j.1 : ℝ) + 1 < K := by exact_mod_cast (by omega : j.1 + 1 < K)
    have hmul : 0 < (j.1 + 1 : ℝ) * ((K : ℝ) - (j.1 + 1 : ℝ)) :=
      mul_pos (by positivity) (by linarith)
    rw [abs_of_pos hmul]
  have h2 := sum_fin_inv_mul_sub_le K hK1
  have hKpos : (0 : ℝ) < K := by positivity
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  change ∑' m, f m ≤ 8 * (Real.log K + 1) / K
  rw [heq, tsum_congr hL1, tsum_congr hR1, hmid]
  calc (∑' n : ℕ, ((n + 1 : ℝ) * (n + 1 + K))⁻¹) +
        ∑ j : Fin (K - 1), ((j.1 + 1 : ℝ) * ((K : ℝ) - (j.1 + 1 : ℝ)))⁻¹ +
        ∑' n : ℕ, ((n + 1 : ℝ) * (n + 1 + K))⁻¹
      ≤ (Real.log K + 1) / K + 2 * (Real.log K + 1) / K + (Real.log K + 1) / K :=
        add_le_add (add_le_add hts_nat h2) hts_nat
    _ = 4 * (Real.log K + 1) / K := by ring
    _ ≤ 8 * (Real.log K + 1) / K := by
        apply div_le_div_of_nonneg_right _ hKpos.le
        linarith

/-- Summability of `|(m : ℝ) * (K - m)|⁻¹` over `m ≠ 0, K`. -/
theorem summable_inv_abs_mul_sub (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) :=
  (inv_abs_mul_sub_summary K hK).1

/-- Harmonic partial-fraction bound:
`∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K}, |m * (K - m)|⁻¹ ≤ 8 * (Real.log K + 1) / K`. -/
theorem tsum_inv_abs_mul_sub_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K :=
  (inv_abs_mul_sub_summary K hK).2

private lemma nonzero_int_inv_sq_summary :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ ((m : ℝ) ^ 2)⁻¹) ∧
      ∑' m : {m : ℤ // m ≠ 0}, ((m : ℝ) ^ 2)⁻¹ ≤ 4 := by
  have hs_nat : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective).congr
      fun n ↦ by dsimp [Function.comp_apply]; push_cast; rfl
  have hts_nat : ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ ≤ 2 := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
    cases N with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, one_pow, inv_one]
      have hIoc : ∑ i ∈ Finset.range n, (((i + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹ =
          ∑ j ∈ Finset.Ioc 1 (n + 1), ((j : ℝ) ^ 2)⁻¹ := by
        have hcast : ∑ i ∈ Finset.range n, (((i + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹ =
            ∑ i ∈ Finset.Ico 0 n, (((i + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.range_eq_Ico]
          exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
        rw [hcast, Finset.sum_Ico_add' (fun j : ℕ ↦ ((j : ℝ) ^ 2)⁻¹) 0 n 2]
        exact Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
      have hle := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := n + 1) one_ne_zero (by omega)
      have hsub : (1 : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ ≤ 1 := by
        simp only [inv_one, sub_le_self_iff, inv_nonneg]; positivity
      push_cast at hle
      rw [hIoc]
      linarith
  obtain ⟨hs, hts⟩ := summable_and_tsum_nonzero_int hs_nat hts_nat
  have heq : ∀ m : {m : ℤ // m ≠ 0},
      ((m : ℝ) ^ 2)⁻¹ = ((((Int.natAbs m.1 - 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
    intro m
    have h1 : 1 ≤ Int.natAbs m.1 := Int.natAbs_pos.mpr m.2
    have hnat : (Int.natAbs m.1 : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hsub : ((Int.natAbs m.1 - 1 : ℕ) : ℝ) + 1 = |(m : ℝ)| := by
      rw [Nat.cast_sub h1]; simp only [Nat.cast_one]; linarith
    rw [← sq_abs (m : ℝ), ← hsub]
  refine ⟨hs.congr fun m ↦ (heq m).symm, ?_⟩
  rw [tsum_congr heq]; linarith

/-- Summability of `((m : ℝ) ^ 2)⁻¹` over nonzero integers `m ≠ 0`. -/
theorem summable_inv_sq_nonzero_int :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ ((m : ℝ) ^ 2)⁻¹) :=
  nonzero_int_inv_sq_summary.1

/-- Bound `∑' m : {m : ℤ // m ≠ 0}, (m ^ 2)⁻¹ ≤ 4`. -/
theorem tsum_inv_sq_nonzero_int_le :
    ∑' m : {m : ℤ // m ≠ 0}, ((m : ℝ) ^ 2)⁻¹ ≤ 4 :=
  nonzero_int_inv_sq_summary.2

/-- Denominator lower-bound inversion helper: `d * |k * (K - k)| ≤ ‖Λ k‖` implies
`‖Λ m‖⁻¹ ≤ d⁻¹ * |m * (K - m)|⁻¹`. -/
theorem inv_norm_lambda_le (K : ℕ) {d : ℝ} (hd : 0 < d) (Λ : ℤ → ℂ)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ ‖Λ k‖)
    (m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}) :
    (‖Λ m.1‖)⁻¹ ≤ d⁻¹ * (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ := by
  have hpos : 0 < d * |(m : ℝ) * ((K : ℝ) - m)| := by
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr m.2.1
    have hmK : (K : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast m.2.2.symm)
    positivity
  calc (‖Λ m.1‖)⁻¹
      ≤ (d * |(m : ℝ) * ((K : ℝ) - m)|)⁻¹ := inv_anti₀ hpos (hΛ m.1 m.2.1 m.2.2)
    _ = d⁻¹ * (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ := by rw [mul_inv_rev, mul_comm]

private lemma inv_sq_mul_sub_sq_le (K : ℕ) (hK : 1 ≤ K) (m : ℤ) (hm0 : m ≠ 0)
    (hmK : m ≠ (K : ℤ)) :
    ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ ≤
      (2 / (K : ℝ) ^ 2) * (((m : ℝ) ^ 2)⁻¹ + (((K : ℝ) - m) ^ 2)⁻¹) := by
  have hm0' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hmK' : (K : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmK.symm)
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hid : ((m : ℝ) * ((K : ℝ) - m))⁻¹ = (K : ℝ)⁻¹ * ((m : ℝ)⁻¹ + ((K : ℝ) - m)⁻¹) := by
    field_simp; ring
  have hsq : ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ =
      ((K : ℝ) ^ 2)⁻¹ * ((m : ℝ)⁻¹ + ((K : ℝ) - m)⁻¹) ^ 2 := by
    rw [← mul_pow, ← inv_pow, hid, mul_pow, inv_pow]
  rw [hsq]
  have h2ab : ((m : ℝ)⁻¹ + ((K : ℝ) - m)⁻¹) ^ 2 ≤
      2 * (((m : ℝ) ^ 2)⁻¹ + (((K : ℝ) - m) ^ 2)⁻¹) := by
    have : 0 ≤ ((m : ℝ)⁻¹ - ((K : ℝ) - m)⁻¹) ^ 2 := sq_nonneg _
    have h1 : ((m : ℝ) ^ 2)⁻¹ = ((m : ℝ)⁻¹) ^ 2 := (inv_pow _ 2).symm
    have h2 : (((K : ℝ) - m) ^ 2)⁻¹ = (((K : ℝ) - m)⁻¹) ^ 2 := (inv_pow _ 2).symm
    nlinarith
  calc ((K : ℝ) ^ 2)⁻¹ * ((m : ℝ)⁻¹ + ((K : ℝ) - m)⁻¹) ^ 2
      ≤ ((K : ℝ) ^ 2)⁻¹ * (2 * (((m : ℝ) ^ 2)⁻¹ + (((K : ℝ) - m) ^ 2)⁻¹)) := by gcongr
    _ = (2 / (K : ℝ) ^ 2) * (((m : ℝ) ^ 2)⁻¹ + (((K : ℝ) - m) ^ 2)⁻¹) := by ring

private lemma inv_sq_mul_sub_sq_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ ≤
      16 / (K : ℝ) ^ 2 := by
  have hs_z := summable_inv_sq_nonzero_int
  have hts_z := tsum_inv_sq_nonzero_int_le
  let h : ℤ → ℝ := fun k ↦ ((k : ℝ) ^ 2)⁻¹
  have hh0 : ∀ k : ℤ, 0 ≤ h k := fun _ ↦ by positivity
  have hsub1 : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ h m.1) ∧
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h m.1 ≤
        ∑' n : {n : ℤ // n ≠ 0}, ((n : ℝ) ^ 2)⁻¹ :=
    tsum_subtype_le_of_inj
      (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ h m.1)
      (fun m ↦ (⟨m.1, m.2.1⟩ : {n : ℤ // n ≠ 0}))
      (fun _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
      hs_z (fun _ ↦ by positivity) (fun m ↦ hh0 m.1) (fun _ ↦ le_rfl)
  have hsub2 : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ h ((K : ℤ) - m.1)) ∧
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h ((K : ℤ) - m.1) ≤
        ∑' n : {n : ℤ // n ≠ 0}, ((n : ℝ) ^ 2)⁻¹ :=
    tsum_subtype_le_of_inj
      (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ h ((K : ℤ) - m.1))
      (fun m ↦ (⟨(K : ℤ) - m.1, sub_ne_zero.mpr m.2.2.symm⟩ : {n : ℤ // n ≠ 0}))
      (fun _ _ h' ↦ Subtype.ext (by have hv := Subtype.mk.inj h'; dsimp at hv; omega))
      hs_z (fun _ ↦ by positivity) (fun m ↦ hh0 _)
      (fun m ↦ by dsimp [h]; push_cast; exact le_rfl)
  let c : ℝ := 2 / (K : ℝ) ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hsum_add : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      c * (h m.1 + h ((K : ℤ) - m.1))) :=
    (hsub1.1.add hsub2.1).mul_left c
  have hpt : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ ≤ c * (h m.1 + h ((K : ℤ) - m.1)) := by
    intro m
    have hle := inv_sq_mul_sub_sq_le K (by omega) m.1 m.2.1 m.2.2
    simpa only [c, h, Int.cast_sub, Int.cast_natCast] using hle
  have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hsum_add
  refine ⟨hs, ?_⟩
  have ht1 : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h m.1 ≤ 4 := hsub1.2.trans hts_z
  have ht2 : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h ((K : ℤ) - m.1) ≤ 4 := hsub2.2.trans hts_z
  have h_has : HasSum (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ c * (h m.1 + h ((K : ℤ) - m.1)))
      (c * ((∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h m.1) +
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h ((K : ℤ) - m.1))) :=
    (hsub1.1.hasSum.add hsub2.1.hasSum).mul_left c
  calc ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹
      ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, c * (h m.1 + h ((K : ℤ) - m.1)) :=
        hs.tsum_le_tsum hpt hsum_add
    _ = c * ((∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h m.1) +
          ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h ((K : ℤ) - m.1)) := h_has.tsum_eq
    _ ≤ c * (4 + 4) := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hc0
    _ = 16 / (K : ℝ) ^ 2 := by simp only [c]; ring

/-- Summability of `((m : ℝ) ^ 2 * (K - m) ^ 2)⁻¹` over `m ≠ 0, K`. -/
theorem summable_inv_sq_mul_sub_sq (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹) :=
  (inv_sq_mul_sub_sq_summary K hK).1

/-- Square-reciprocal bound:
`∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K}, (m ^ 2 * (K - m) ^ 2)⁻¹ ≤ 16 / (K : ℝ) ^ 2`. -/
theorem tsum_inv_sq_mul_sub_sq_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ ≤
      16 / (K : ℝ) ^ 2 :=
  (inv_sq_mul_sub_sq_summary K hK).2

/-! #### `±K` and `-K` variants -/

private lemma inv_abs_mul_sub_pm_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K := by
  have h := tsum_subtype_le_of_inj
    (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹)
    (fun m ↦ (⟨m.1, m.2.1, m.2.2.1⟩ : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}))
    (fun _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
    (summable_inv_abs_mul_sub K hK) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ le_rfl)
  exact ⟨h.1, h.2.trans (tsum_inv_abs_mul_sub_le K hK)⟩

/-- Summability of `|m * (K - m)|⁻¹` over `m ≠ 0, K, -K`. -/
theorem summable_inv_abs_mul_sub_pm (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) :=
  (inv_abs_mul_sub_pm_summary K hK).1

/-- Harmonic bound over `m ≠ 0, K, -K`: `∑' m, |m * (K - m)|⁻¹ ≤ 8 * (Real.log K + 1) / K`. -/
theorem tsum_inv_abs_mul_sub_pm_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K :=
  (inv_abs_mul_sub_pm_summary K hK).2

private lemma inv_abs_mul_add_pm_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)}, (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K := by
  have h := tsum_subtype_le_of_inj
    (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹)
    (fun m ↦ (⟨-m.1, neg_ne_zero.mpr m.2.1, fun h' ↦ m.2.2.2 (by omega)⟩ :
      {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}))
    (fun _ _ h' ↦ Subtype.ext (by have hv := Subtype.mk.inj h'; dsimp at hv; omega))
    (summable_inv_abs_mul_sub K hK) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    fun m ↦ by
      simp only [Int.cast_neg]
      have hmul : -((m : ℝ)) * ((K : ℝ) - -((m : ℝ))) = -((m : ℝ) * ((K : ℝ) + m)) := by ring
      rw [hmul, abs_neg]
  exact ⟨h.1, h.2.trans (tsum_inv_abs_mul_sub_le K hK)⟩

/-- Summability of `|m * (K + m)|⁻¹` over `m ≠ 0, K, -K`. -/
theorem summable_inv_abs_mul_add_pm (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹) :=
  (inv_abs_mul_add_pm_summary K hK).1

/-- Harmonic bound over `m ≠ 0, K, -K`: `∑' m, |m * (K + m)|⁻¹ ≤ 8 * (Real.log K + 1) / K`. -/
theorem tsum_inv_abs_mul_add_pm_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)}, (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K :=
  (inv_abs_mul_add_pm_summary K hK).2

private lemma inv_sq_mul_sub_sq_pm_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)},
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ ≤ 16 / (K : ℝ) ^ 2 := by
  have h := tsum_subtype_le_of_inj
    (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹)
    (fun m ↦ (⟨m.1, m.2.1, m.2.2.1⟩ : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}))
    (fun _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
    (summable_inv_sq_mul_sub_sq K hK) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ le_rfl)
  exact ⟨h.1, h.2.trans (tsum_inv_sq_mul_sub_sq_le K hK)⟩

/-- Summability of `(m ^ 2 * (K - m) ^ 2)⁻¹` over `m ≠ 0, K, -K`. -/
theorem summable_inv_sq_mul_sub_sq_pm (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹) :=
  (inv_sq_mul_sub_sq_pm_summary K hK).1

/-- Square-reciprocal bound over `m ≠ 0, K, -K`: `∑' m, (m ^ 2 * (K - m) ^ 2)⁻¹ ≤ 16 / K ^ 2`. -/
theorem tsum_inv_sq_mul_sub_sq_pm_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)},
      ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ ≤ 16 / (K : ℝ) ^ 2 :=
  (inv_sq_mul_sub_sq_pm_summary K hK).2

private lemma inv_sq_mul_add_sq_pm_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) + m) ^ 2)⁻¹) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)},
      ((m : ℝ) ^ 2 * ((K : ℝ) + m) ^ 2)⁻¹ ≤ 16 / (K : ℝ) ^ 2 := by
  have h := tsum_subtype_le_of_inj
    (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) + m) ^ 2)⁻¹)
    (fun m ↦ (⟨-m.1, neg_ne_zero.mpr m.2.1, fun h' ↦ m.2.2.2 (by omega)⟩ :
      {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}))
    (fun a b h' ↦ Subtype.ext (by
      have hv := congrArg (fun x : {n : ℤ // n ≠ 0 ∧ n ≠ (K : ℤ)} ↦ x.1) h'; dsimp at hv; omega))
    (summable_inv_sq_mul_sub_sq K hK) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    fun m ↦ by simp only [Int.cast_neg]; ring_nf; rfl
  exact ⟨h.1, h.2.trans (tsum_inv_sq_mul_sub_sq_le K hK)⟩

/-- Summability of `(m ^ 2 * (K + m) ^ 2)⁻¹` over `m ≠ 0, K, -K`. -/
theorem summable_inv_sq_mul_add_sq_pm (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)} ↦
      ((m : ℝ) ^ 2 * ((K : ℝ) + m) ^ 2)⁻¹) :=
  (inv_sq_mul_add_sq_pm_summary K hK).1

/-- Square-reciprocal bound over `m ≠ 0, K, -K`: `∑' m, (m ^ 2 * (K + m) ^ 2)⁻¹ ≤ 16 / K ^ 2`. -/
theorem tsum_inv_sq_mul_add_sq_pm_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ) ∧ m ≠ -(K : ℤ)},
      ((m : ℝ) ^ 2 * ((K : ℝ) + m) ^ 2)⁻¹ ≤ 16 / (K : ℝ) ^ 2 :=
  (inv_sq_mul_add_sq_pm_summary K hK).2

/-- Summability of `|m * (K + m)|⁻¹` over `m ≠ 0, -K`. -/
theorem summable_inv_abs_mul_add_neg (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ -(K : ℤ)} ↦
      (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹) := by
  rw [← (forbidTwoNegEquiv (K : ℤ)).summable_iff]
  refine (summable_inv_abs_mul_sub K hK).congr fun m ↦ ?_
  simp only [Function.comp_apply, forbidTwoNegEquiv_apply, Int.cast_neg]
  have hmul : -((m : ℝ)) * ((K : ℝ) + -((m : ℝ))) = -((m : ℝ) * ((K : ℝ) - m)) := by ring
  rw [hmul, abs_neg]

/-- Harmonic bound over `m ≠ 0, -K`: `∑' m, |m * (K + m)|⁻¹ ≤ 8 * (Real.log K + 1) / K`. -/
theorem tsum_inv_abs_mul_add_neg_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ -(K : ℤ)}, (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹ ≤
      8 * (Real.log K + 1) / K := by
  have heq : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ -(K : ℤ)}, (|(m : ℝ) * ((K : ℝ) + m)|)⁻¹ =
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹ := by
    rw [← (forbidTwoNegEquiv (K : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [forbidTwoNegEquiv_apply, Int.cast_neg]
    have hmul : -((m : ℝ)) * ((K : ℝ) + -((m : ℝ))) = -((m : ℝ) * ((K : ℝ) - m)) := by ring
    rw [hmul, abs_neg]
  rw [heq]; exact tsum_inv_abs_mul_sub_le K hK

/-! ### 3. Log-Harmonic and Quadratic-Convolution `b₁` Bounds -/

private lemma log_add_one_div_sq_antitone {t₀ t : ℝ} (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t) :
    (Real.log t + 1) / t ^ 2 ≤ (Real.log t₀ + 1) / t₀ ^ 2 := by
  have ht0pos : 0 < t₀ := by linarith
  have htpos : 0 < t := by linarith
  let u := t / t₀
  have hu1 : 1 ≤ u := (one_le_div ht0pos).2 ht
  have hupos : 0 < u := by linarith
  have hlogt0 : 0 ≤ Real.log t₀ := Real.log_nonneg ht₀
  have hlog_eq : Real.log t = Real.log t₀ + Real.log u := by
    rw [← Real.log_mul ht0pos.ne' hupos.ne']; congr 1; dsimp [u]; field_simp
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  have hnum : Real.log t + 1 ≤ (Real.log t₀ + 1) * u := by
    have hmul : 0 ≤ Real.log t₀ * (u - 1) := mul_nonneg hlogt0 (sub_nonneg.mpr hu1)
    linarith
  have hteq : t = t₀ * u := by dsimp [u]; field_simp
  nth_rw 2 [hteq]
  rw [mul_pow]
  have hu2 : u ≤ u ^ 2 := by nlinarith
  calc (Real.log t + 1) / (t₀ ^ 2 * u ^ 2)
      ≤ ((Real.log t₀ + 1) * u) / (t₀ ^ 2 * u ^ 2) := by gcongr
    _ = (Real.log t₀ + 1) / (t₀ ^ 2 * u) := by field_simp
    _ ≤ (Real.log t₀ + 1) / (t₀ ^ 2 * 1) := by gcongr
    _ = (Real.log t₀ + 1) / t₀ ^ 2 := by ring

private lemma sum_nat_add_one_mul_inv_two_pow (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range M, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k =
      4 - ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M - 1) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (1 / 2 : ℝ) ^ (m - 1) = 2 * (1 / 2 : ℝ) ^ m := by
      have : m = (m - 1) + 1 := by omega
      nth_rw 2 [this]; rw [pow_succ]; ring
    rw [hpow, show m + 1 - 1 = m from Nat.add_sub_cancel m 1]
    push_cast
    ring

private lemma sum_log_add_one_div_nat_sq_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (Real.log (n + 1 : ℝ) + 1) / (n + 1 : ℝ) ^ 2 ≤ 4 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  let g : ℕ → ℝ := fun n ↦ (Real.log (n + 1 : ℝ) + 1) / (n + 1 : ℝ) ^ 2
  have hsub : Finset.range N ⊆ Finset.range (2 ^ (N + 1) - 1) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    have hlt : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    omega
  have hle1 : ∑ n ∈ Finset.range N, g n ≤ ∑ n ∈ Finset.range (2 ^ (N + 1) - 1), g n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by
      have : 0 ≤ Real.log (n + 1 : ℝ) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n by positivity])
      positivity
  have hsplit : ∑ n ∈ Finset.range (2 ^ (N + 1) - 1), g n =
      ∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), g n := by
    clear hle1 hsub
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right two_pos (by omega)
      have hcon := Finset.sum_Ico_consecutive g
        (Nat.zero_le (2 ^ (m + 1) - 1)) (Nat.sub_le_sub_right hpow_le 1)
      rw [Finset.range_eq_Ico] at ih ⊢
      rw [← hcon, ← ih]
  have hblk : ∀ k : ℕ, ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), g n ≤
      ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hle_pt : ∀ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        g n ≤ ((k : ℝ) + 1) / (4 : ℝ) ^ k := by
      intro n hn
      have hn_ge : 2 ^ k - 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
        exact_mod_cast (show 2 ^ k ≤ n + 1 by omega)
      have hanti := log_add_one_div_sq_antitone (t₀ := ((2 ^ k : ℕ) : ℝ))
        (by exact_mod_cast h2k_pos) h2k_le
      have hpow2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc g n ≤ (Real.log ((2 : ℝ) ^ k) + 1) / ((2 : ℝ) ^ k) ^ 2 := by
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using hanti
        _ = (k * Real.log 2 + 1) / (4 : ℝ) ^ k := by rw [Real.log_pow 2 k, hpow2]
        _ ≤ (k * 1 + 1) / (4 : ℝ) ^ k := by gcongr
        _ = ((k : ℝ) + 1) / (4 : ℝ) ^ k := by ring
    have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
      rw [Nat.card_Ico]; have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    calc ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), g n
        ≤ ∑ _ ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ((k : ℝ) + 1) / (4 : ℝ) ^ k :=
          Finset.sum_le_sum hle_pt
      _ = (2 ^ k : ℝ) * (((k : ℝ) + 1) / (4 : ℝ) ^ k) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
      _ = ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
          have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          rw [h4, one_div, inv_pow]; field_simp
  have hsum_blk : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 4 := by
    rw [sum_nat_add_one_mul_inv_two_pow (N + 1) (by omega), Nat.add_sub_cancel]
    have hpos : 0 ≤ (((N + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by positivity
    push_cast at hpos ⊢
    linarith
  exact hle1.trans (hsplit ▸ (Finset.sum_le_sum fun k _ ↦ hblk k).trans hsum_blk)

private lemma log_add_one_div_int_sq_summary :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ (Real.log |(m : ℝ)| + 1) / (m : ℝ) ^ 2) ∧
      ∑' m : {m : ℤ // m ≠ 0}, (Real.log |(m : ℝ)| + 1) / (m : ℝ) ^ 2 ≤ 8 := by
  have h0 : ∀ n : ℕ, 0 ≤ (Real.log (n + 1 : ℝ) + 1) / (n + 1 : ℝ) ^ 2 := fun n ↦ by
    have : 0 ≤ Real.log (n + 1 : ℝ) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n by positivity])
    positivity
  have hs_nat : Summable (fun n : ℕ ↦ (Real.log (n + 1 : ℝ) + 1) / (n + 1 : ℝ) ^ 2) :=
    summable_of_sum_range_le h0 sum_log_add_one_div_nat_sq_le
  have hts_nat : ∑' n : ℕ, (Real.log (n + 1 : ℝ) + 1) / (n + 1 : ℝ) ^ 2 ≤ 4 :=
    Real.tsum_le_of_sum_range_le h0 sum_log_add_one_div_nat_sq_le
  obtain ⟨hs, hts⟩ := summable_and_tsum_nonzero_int hs_nat hts_nat
  have heq : ∀ m : {m : ℤ // m ≠ 0},
      (Real.log |(m : ℝ)| + 1) / (m : ℝ) ^ 2 =
        (Real.log (((Int.natAbs m.1 - 1 : ℕ) : ℝ) + 1) + 1) /
          (((Int.natAbs m.1 - 1 : ℕ) : ℝ) + 1) ^ 2 := fun m ↦ by
    have h1 : 1 ≤ Int.natAbs m.1 := Int.natAbs_pos.mpr m.2
    have hnat : (Int.natAbs m.1 : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hsub : ((Int.natAbs m.1 - 1 : ℕ) : ℝ) + 1 = |(m : ℝ)| := by
      rw [Nat.cast_sub h1]; simp only [Nat.cast_one]; linarith
    rw [hsub, sq_abs]
  refine ⟨hs.congr fun m ↦ (heq m).symm, ?_⟩
  rw [tsum_congr heq]; linarith

private lemma log_add_one_le_three_log {K : ℕ} (hK : 2 ≤ K) :
    Real.log K + 1 ≤ 3 * Real.log K := by
  have hexp : Real.exp 1 < (K : ℝ) ^ 2 := by
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h4 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    linarith [Real.exp_one_lt_d9]
  have h1 : 1 < Real.log ((K : ℝ) ^ 2) := (Real.lt_log_iff_exp_lt (by positivity)).2 hexp
  rw [Real.log_pow] at h1; push_cast at h1; linarith

private lemma inv_sq_mul_sub_sq_log_summary (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2) ≤ 64 * (Real.log K + 1) / (K : ℝ) ^ 2 := by
  obtain ⟨hs_z, hts_z⟩ := log_add_one_div_int_sq_summary
  let h : ℤ → ℝ := fun k ↦ (Real.log |(k : ℝ)| + 1) / (k : ℝ) ^ 2
  have hh0 : ∀ k : ℤ, k ≠ 0 → 0 ≤ h k := fun k hk ↦ by
    have h1 : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have : 0 ≤ Real.log |(k : ℝ)| := Real.log_nonneg h1
    positivity
  have hsub1 := tsum_subtype_le_of_inj
    (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ h m.1)
    (fun m ↦ (⟨m.1, m.2.1⟩ : {n : ℤ // n ≠ 0}))
    (fun _ _ h' ↦ Subtype.ext (Subtype.mk.inj h'))
    hs_z (fun n ↦ hh0 n.1 n.2) (fun m ↦ hh0 m.1 m.2.1) (fun _ ↦ le_rfl)
  have hsub2 := tsum_subtype_le_of_inj
    (f := fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦ h ((K : ℤ) - m.1))
    (fun m ↦ (⟨(K : ℤ) - m.1, sub_ne_zero.mpr m.2.2.symm⟩ : {n : ℤ // n ≠ 0}))
    (fun _ _ h' ↦ Subtype.ext (by have hv := Subtype.mk.inj h'; dsimp at hv; omega))
    hs_z (fun n ↦ hh0 n.1 n.2) (fun m ↦ hh0 _ (sub_ne_zero.mpr m.2.2.symm))
    (fun m ↦ by dsimp [h]; push_cast; exact le_rfl)
  let B : ℝ := 4 * (Real.log K + 1) / (K : ℝ) ^ 2
  have hB : 0 ≤ B := by
    have : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    positivity
  have hpt : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2) ≤ B * (h m.1 + h ((K : ℤ) - m.1)) := by
    intro m
    have heq : (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2) = h m.1 * h ((K : ℤ) - m.1) := by
      dsimp only [h]; push_cast; rw [div_mul_div_comm]
    rw [heq]
    have hm_nonneg : 0 ≤ h m.1 := hh0 m.1 m.2.1
    have hkm_nonneg : 0 ≤ h ((K : ℤ) - m.1) := hh0 _ (sub_ne_zero.mpr m.2.2.symm)
    have htri : (K : ℝ) ≤ |(m : ℝ)| + |(K : ℝ) - m| := by
      have : (K : ℝ) = (m : ℝ) + ((K : ℝ) - m) := by ring
      calc (K : ℝ) = |(K : ℝ)| := (abs_of_nonneg (by positivity)).symm
        _ = |(m : ℝ) + ((K : ℝ) - m)| := by rw [← this]
        _ ≤ |(m : ℝ)| + |(K : ℝ) - m| := abs_add_le _ _
    have hhalf1 : (1 : ℝ) ≤ (K : ℝ) / 2 := by
      have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    have hlog_half : Real.log ((K : ℝ) / 2) ≤ Real.log K :=
      Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ K by positivity])
    have hB_half : (Real.log ((K : ℝ) / 2) + 1) / ((K : ℝ) / 2) ^ 2 ≤ B := by
      calc (Real.log ((K : ℝ) / 2) + 1) / ((K : ℝ) / 2) ^ 2
          ≤ (Real.log K + 1) / ((K : ℝ) / 2) ^ 2 := by gcongr
        _ = B := by simp only [B]; ring
    rcases le_or_gt ((K : ℝ) / 2) |(m : ℝ)| with hm_big | hm_small
    · have hle : h m.1 ≤ B := by
        simpa only [h, sq_abs] using (log_add_one_div_sq_antitone hhalf1 hm_big).trans hB_half
      calc h m.1 * h ((K : ℤ) - m.1) ≤ B * h ((K : ℤ) - m.1) := by gcongr
        _ ≤ B * (h m.1 + h ((K : ℤ) - m.1)) := by gcongr; linarith
    · have hkm_big : (K : ℝ) / 2 ≤ |(K : ℝ) - m| := by linarith
      have hle : h ((K : ℤ) - m.1) ≤ B := by
        have := (log_add_one_div_sq_antitone hhalf1 hkm_big).trans hB_half
        simpa [h, Int.cast_sub, Int.cast_natCast, sq_abs] using this
      calc h m.1 * h ((K : ℤ) - m.1) ≤ h m.1 * B := by gcongr
        _ = B * h m.1 := mul_comm _ _
        _ ≤ B * (h m.1 + h ((K : ℤ) - m.1)) := by gcongr; linarith
  have hs : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) hpt ((hsub1.1.add hsub2.1).mul_left B)
    have h1 : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs m.2.1
    have h2 : 1 ≤ |(K : ℝ) - m| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr m.2.2.symm)
    have hl1 : 0 ≤ Real.log |(m : ℝ)| := Real.log_nonneg h1
    have hl2 : 0 ≤ Real.log |(K : ℝ) - m| := Real.log_nonneg h2
    positivity
  refine ⟨hs, ?_⟩
  have h1 : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h m.1 ≤ 8 := hsub1.2.trans hts_z
  have h2 : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h ((K : ℤ) - m.1) ≤ 8 := hsub2.2.trans hts_z
  calc ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
        (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
          ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)
      ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, B * (h m.1 + h ((K : ℤ) - m.1)) :=
        hs.tsum_le_tsum hpt ((hsub1.1.add hsub2.1).mul_left B)
    _ = B * ((∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h m.1) +
          (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, h ((K : ℤ) - m.1))) := by
        rw [tsum_mul_left, hsub1.1.tsum_add hsub2.1]
    _ ≤ B * (8 + 8) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB
    _ = 64 * (Real.log K + 1) / (K : ℝ) ^ 2 := by simp only [B]; ring

/-- Summability of `(Real.log |m| + 1) * (Real.log |K - m| + 1) / (m ^ 2 * (K - m) ^ 2)`. -/
theorem summable_inv_sq_mul_sub_sq_log (K : ℕ) (hK : 2 ≤ K) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)) :=
  (inv_sq_mul_sub_sq_log_summary K hK).1

/-- Log-square convolution bound:
`∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ K}, (log |m| + 1) * (log |K - m| + 1) / (m^2 * (K - m)^2)`
is bounded by `64 * (Real.log K + 1) / K ^ 2` (and `192 * Real.log K / K ^ 2`). -/
theorem tsum_inv_sq_mul_sub_sq_log_le (K : ℕ) (hK : 2 ≤ K) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2) ≤ 64 * (Real.log K + 1) / (K : ℝ) ^ 2 ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
        ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2) ≤ 192 * Real.log K / (K : ℝ) ^ 2 := by
  have hmain := (inv_sq_mul_sub_sq_log_summary K hK).2
  refine ⟨hmain, hmain.trans ?_⟩
  have h3 := log_add_one_le_three_log hK
  calc 64 * (Real.log K + 1) / (K : ℝ) ^ 2
      ≤ 64 * (3 * Real.log K) / (K : ℝ) ^ 2 := by gcongr
    _ = 192 * Real.log K / (K : ℝ) ^ 2 := by ring

/-- Quadratic-convolution bound for `b₁` when `∀ k ≠ 0, ‖c k‖ ≤ C * (Real.log |k| + 1) / |k|`. -/
theorem tsum_b1_conv_of_log_add_one_le (K : ℕ) (hK : 2 ≤ K) (c : ℤ → ℂ) {C : ℝ}
    (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|) :
    Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)} ↦
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|) ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤
        192 * C ^ 2 * Real.log K / (K : ℝ) ^ 2 := by
  have hdom : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤
        C ^ 2 * ((Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
          ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)) := by
    intro m
    have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr m.2.1)
    have hkm_abs_pos : 0 < |(K : ℝ) - m| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast m.2.2.symm))
    have hc1 := hc m.1 m.2.1
    have hc2 : ‖c ((K : ℤ) - m.1)‖ ≤ C * (Real.log |(K : ℝ) - m| + 1) / |(K : ℝ) - m| := by
      simpa [Int.cast_sub, Int.cast_natCast] using hc ((K : ℤ) - m.1) (sub_ne_zero.mpr m.2.2.symm)
    have hmul_le : ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ ≤
        (C * (Real.log |(m : ℝ)| + 1) / |(m : ℝ)|) *
          (C * (Real.log |(K : ℝ) - m| + 1) / |(K : ℝ) - m|) :=
      mul_le_mul hc1 hc2 (norm_nonneg _) ((norm_nonneg _).trans hc1)
    calc ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|
        ≤ (C * (Real.log |(m : ℝ)| + 1) / |(m : ℝ)|) *
            (C * (Real.log |(K : ℝ) - m| + 1) / |(K : ℝ) - m|) /
            |(m : ℝ) * ((K : ℝ) - m)| :=
          div_le_div_of_nonneg_right hmul_le (abs_nonneg _)
      _ = C ^ 2 * ((Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
            ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)) := by
          rw [abs_mul, ← sq_abs (m : ℝ), ← sq_abs ((K : ℝ) - m)]
          field_simp
  have hs_maj := (summable_inv_sq_mul_sub_sq_log K hK).mul_left (C ^ 2)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hs_maj
  refine ⟨hs, ?_⟩
  calc ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
        ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|
      ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
          C ^ 2 * ((Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
            ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)) := hs.tsum_le_tsum hdom hs_maj
    _ = C ^ 2 * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
          (Real.log |(m : ℝ)| + 1) * (Real.log |(K : ℝ) - m| + 1) /
            ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2) := tsum_mul_left
    _ ≤ C ^ 2 * (192 * Real.log K / (K : ℝ) ^ 2) := by
        gcongr; exact (tsum_inv_sq_mul_sub_sq_log_le K hK).2
    _ = 192 * C ^ 2 * Real.log K / (K : ℝ) ^ 2 := by ring

/-- Quadratic-convolution bound for `b₁` when `∀ k ≠ 0, ‖c k‖ ≤ C * Real.log |k| / |k|`. -/
theorem tsum_b1_conv_of_log_le (K : ℕ) (hK : 2 ≤ K) (c : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C * Real.log |(k : ℝ)| / |(k : ℝ)|) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤
        192 * C ^ 2 * Real.log K / (K : ℝ) ^ 2 := by
  refine (tsum_b1_conv_of_log_add_one_le K hK c fun k hk ↦ ?_).2
  have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  calc ‖c k‖ ≤ C * Real.log |(k : ℝ)| / |(k : ℝ)| := hc k hk
    _ ≤ C * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)| := by gcongr; linarith

/-- Quadratic-convolution bound for `b₁` when `∀ k ≠ 0, ‖c k‖ ≤ C / |k|`, giving `O(K^-2)`. -/
theorem tsum_b1_conv_of_inv_le (K : ℕ) (hK : 2 ≤ K) (c : ℤ → ℂ) {C : ℝ}
    (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C / |(k : ℝ)|) :
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤ 16 * C ^ 2 / (K : ℝ) ^ 2 ∧
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤
        48 * C ^ 2 * Real.log K / (K : ℝ) ^ 2 := by
  have hdom : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤
        C ^ 2 * ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ := by
    intro m
    have hc1 := hc m.1 m.2.1
    have hc2 : ‖c ((K : ℤ) - m.1)‖ ≤ C / |(K : ℝ) - m| := by
      simpa [Int.cast_sub, Int.cast_natCast] using hc ((K : ℤ) - m.1) (sub_ne_zero.mpr m.2.2.symm)
    have hm_abs_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr m.2.1)
    have hkm_abs_pos : 0 < |(K : ℝ) - m| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast m.2.2.symm))
    have hmul_le : ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ ≤ (C / |(m : ℝ)|) * (C / |(K : ℝ) - m|) :=
      mul_le_mul hc1 hc2 (norm_nonneg _) ((norm_nonneg _).trans hc1)
    calc ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|
        ≤ (C / |(m : ℝ)|) * (C / |(K : ℝ) - m|) / |(m : ℝ) * ((K : ℝ) - m)| :=
          div_le_div_of_nonneg_right hmul_le (abs_nonneg _)
      _ = C ^ 2 * ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ := by
          rw [abs_mul, ← sq_abs (m : ℝ), ← sq_abs ((K : ℝ) - m)]
          field_simp
  have hs_maj := (summable_inv_sq_mul_sub_sq K hK).mul_left (C ^ 2)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hs_maj
  have hmain : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| ≤
      16 * C ^ 2 / (K : ℝ) ^ 2 := by
    calc ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
          ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|
        ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, C ^ 2 * ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ :=
          hs.tsum_le_tsum hdom hs_maj
      _ = C ^ 2 * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, ((m : ℝ) ^ 2 * ((K : ℝ) - m) ^ 2)⁻¹ :=
          tsum_mul_left
      _ ≤ C ^ 2 * (16 / (K : ℝ) ^ 2) := by gcongr; exact tsum_inv_sq_mul_sub_sq_le K hK
      _ = 16 * C ^ 2 / (K : ℝ) ^ 2 := by ring
  refine ⟨hmain, hmain.trans ?_⟩
  have h3 := log_add_one_le_three_log hK
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have h13 : (1 : ℝ) ≤ 3 * Real.log K := by linarith
  calc 16 * C ^ 2 / (K : ℝ) ^ 2
      = 16 * C ^ 2 * 1 / (K : ℝ) ^ 2 := by ring
    _ ≤ 16 * C ^ 2 * (3 * Real.log K) / (K : ℝ) ^ 2 := by gcongr
    _ = 48 * C ^ 2 * Real.log K / (K : ℝ) ^ 2 := by ring

/-- Complex `b₁` sum bound when `∀ k ≠ 0, ‖c k‖ ≤ C * (Real.log |k| + 1) / |k|`. -/
theorem norm_tsum_b1_le (K : ℕ) (hK : 2 ≤ K) (c Λ : ℤ → ℂ) {C d : ℝ} (hd : 0 < d)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ (K : ℤ) → d * |(k : ℝ) * ((K : ℝ) - k)| ≤ ‖Λ k‖) :
    ‖∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, c m.1 * c ((K : ℤ) - m.1) / Λ m.1‖ ≤
      (192 * C ^ 2 / d) * Real.log K / (K : ℝ) ^ 2 := by
  have hdom : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      ‖c m.1 * c ((K : ℤ) - m.1) / Λ m.1‖ ≤
        d⁻¹ * (‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|) := fun m ↦ by
    have hinv := inv_norm_lambda_le K hd Λ hΛ m
    rw [norm_div, norm_mul, div_eq_mul_inv]
    calc ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ * (‖Λ m.1‖)⁻¹
        ≤ ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ * (d⁻¹ * (|(m : ℝ) * ((K : ℝ) - m)|)⁻¹) := by gcongr
      _ = d⁻¹ * (‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|) := by ring
  obtain ⟨hs_conv, hconv⟩ := tsum_b1_conv_of_log_add_one_le K hK c hc
  have hs_maj := hs_conv.mul_left d⁻¹
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hs_maj
  calc ‖∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, c m.1 * c ((K : ℤ) - m.1) / Λ m.1‖
      ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)}, ‖c m.1 * c ((K : ℤ) - m.1) / Λ m.1‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
          d⁻¹ * (‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)|) :=
        hnorm_sum.tsum_le_tsum hdom hs_maj
    _ = d⁻¹ * ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
          ‖c m.1‖ * ‖c ((K : ℤ) - m.1)‖ / |(m : ℝ) * ((K : ℝ) - m)| := tsum_mul_left
    _ ≤ d⁻¹ * (192 * C ^ 2 * Real.log K / (K : ℝ) ^ 2) := by gcongr
    _ = (192 * C ^ 2 / d) * Real.log K / (K : ℝ) ^ 2 := by ring

/-- `-K` variant (`b'₁`) of `norm_tsum_b1_le`. -/
theorem norm_tsum_b1_neg_le (K : ℕ) (hK : 2 ≤ K) (c Λ : ℤ → ℂ) {C d : ℝ} (hd : 0 < d)
    (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C * (Real.log |(k : ℝ)| + 1) / |(k : ℝ)|)
    (hΛ : ∀ k : ℤ, k ≠ 0 → k ≠ -(K : ℤ) → d * |(k : ℝ) * ((K : ℝ) + k)| ≤ ‖Λ k‖) :
    ‖∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ -(K : ℤ)}, c m.1 * c (-(K : ℤ) - m.1) / Λ m.1‖ ≤
      (192 * C ^ 2 / d) * Real.log K / (K : ℝ) ^ 2 := by
  rw [← (forbidTwoNegEquiv (K : ℤ)).tsum_eq]
  have hmain := norm_tsum_b1_le K hK (fun k ↦ c (-k)) (fun k ↦ Λ (-k)) hd
    (fun k hk ↦ by simpa using hc (-k) (neg_ne_zero.mpr hk)) fun k hk0 hkK ↦ by
      have h := hΛ (-k) (neg_ne_zero.mpr hk0) (fun h' ↦ hkK (by omega))
      have hmul : ((-k : ℤ) : ℝ) * ((K : ℝ) + (-k : ℤ)) = -((k : ℝ) * ((K : ℝ) - k)) := by
        push_cast; ring
      rwa [hmul, abs_neg] at h
  have heq : ∀ m : {m : ℤ // m ≠ 0 ∧ m ≠ (K : ℤ)},
      (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ -(K : ℤ)} ↦ c m.1 * c (-(K : ℤ) - m.1) / Λ m.1)
        (forbidTwoNegEquiv (K : ℤ) m) =
      c (-m.1) * c (-((K : ℤ) - m.1)) / Λ (-m.1) := fun m ↦ by
    simp only [forbidTwoNegEquiv_apply]
    rw [show -(K : ℤ) - -m.1 = -((K : ℤ) - m.1) by ring]
  rwa [tsum_congr heq]

end Papers.arxiv_1504_06547

end
