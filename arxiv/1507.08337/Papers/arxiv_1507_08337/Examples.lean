module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah El Farissi, Zinelâabidine
   Latreuch, Benharrat Belaïdi, Asim Asiri, "On The Problem Of Entire Functions That Share a
   Small Function With Their Difference Operators", arXiv:1507.08337 (v1),
   https://arxiv.org/abs/1507.08337. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1507_08337.MainTheorems

import PaperLib.Analysis.Nevanlinna.RationalFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Remarks, Examples, and Non-Vacuity Witnesses for `arXiv:1507.08337v1`

Formalization of the Question 1 negative example (`[18]`), `Remarks 1.2–1.4`, `Examples 1.1–1.4`,
and a non-degenerate witness for `Corollary 1.2` from Section 1 of *On The Problem Of Entire
Functions That Share a Small Function With Their Difference Operators* (`arXiv:1507.08337v1`):

* `Papers.arxiv_1507_08337.question_1_counterexample` — Question 1 negative example (`[18]`,
  `main.tex:126-140`): for `1 ≤ n`, `n + 1 < m`, `b ≠ 0` with `b ^ n = b ^ m` and `b ^ n ≠ 1`,
  `a = b ^ n` and `f(z) = exp(b z) + a - 1` satisfy all hypotheses of Question 1 yet
  `iteratedDeriv n f ≠ f`.
* `Papers.arxiv_1507_08337.question_1_counterexample_witness` — concrete witness (`n = 1`,
  `m = 3`, `b = -1`, `a = -1`) instantiating `question_1_counterexample`.
* `Papers.arxiv_1507_08337.remark_1_2_necessity` — Remark 1.2 (part 1, `main.tex:260-264`):
  `f(z) = 1 + exp(2πi z)`, `c = a = 1` shows `(Δ_[c])^[n] f ≠ 0` is necessary in Theorem 1.1.
* `Papers.arxiv_1507_08337.remark_1_2_not_periodic` — Remark 1.2 (part 2, `main.tex:264-267`):
  under Theorem 1.1 hypotheses, `(Δ_[c])^[n] f` cannot be `c`-periodic.
* `Papers.arxiv_1507_08337.example_1_1` — Example 1.1 (`main.tex:271-285`):
  `f(z) = exp(z ln 2)`, `c = 1` satisfies Theorem 1.1 for every `a : ℂ` (`a ≠ 0`).
* `Papers.arxiv_1507_08337.remark_1_3_necessity` — Remark 1.3 (`main.tex:303-305`):
  necessity of `b ≠ 0` in Theorem 1.2 (`f(z) = exp(z ln 3)`, `a = b = 0`, `c = 1`).
* `Papers.arxiv_1507_08337.remark_1_4_strict_generalization` — Remark 1.4 (`main.tex:309-311`):
  `(Δ_[c])^[m] a = 0` strictly generalizes `c`-periodicity (`a(z) = z ^ 3`, `c = 1`, `m = 4`).
* `Papers.arxiv_1507_08337.example_1_2` — Example 1.2 (`main.tex:331-334`):
  `f(z) = exp(z ln 2) - 2`, `a = -1`, `b = 1` satisfies Corollary 1.1.
* `Papers.arxiv_1507_08337.example_1_3` — Example 1.3 (`main.tex:338-343`):
  `f(z) = exp(z ln 2) + z ^ 3 - 1`, `a(z) = z ^ 3`, `b = 1` satisfies Theorem 1.2 (`m = n = 4`).
* `Papers.arxiv_1507_08337.example_1_4` — Example 1.4 (`main.tex:357-372`):
  `f(z) = exp(a z)`, `c = 1` (`a ≠ 2kπi`) satisfies Theorem 1.3 with `C = exp a - 1`.
* `Papers.arxiv_1507_08337.corollary_1_2_witness` — non-degenerate witness for Corollary 1.2
  with `m = 3`, `C = exp(πi/3) - 1 ≠ 1`, `C ^ 3 = 1`, `Δ_[1] f ≠ f`, and `(Δ_[1])^[3] f = f`.

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (`Question 1 [17]` + negative example `[18]`,
lines 126–140; `Remarks 1.2–1.4`, `Examples 1.1–1.4`, lines 260–372).
-/

@[expose] public section

open Filter Function Polynomial Real Set ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Private Analytic Helpers for Examples -/

private lemma nevanlinnaOrder_cexp_mul (α : ℂ) (hα : α ≠ 0) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z)) = 1 := by
  have heq : (fun z : ℂ ↦ Complex.exp (α * z)) = fun z ↦ Complex.exp ((C α * X).eval z) := by
    ext z; simp
  rw [heq, nevanlinnaOrder_cexp_polynomial_eval, natDegree_C_mul_X _ hα]
  simp

private lemma isFiniteNevanlinnaOrder_cexp_mul_add_poly (α : ℂ) (hα : α ≠ 0) (p : ℂ[X]) :
    IsFiniteNevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z) + p.eval z) := by
  rw [← nevanlinnaOrder_lt_top_iff]
  have h1 : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z) + p.eval z) ≤ 1 :=
    (nevanlinnaOrder_add_le
      (meromorphic_of_differentiable
        (Complex.differentiable_exp.comp (differentiable_id.const_mul α)))
      (meromorphic_of_differentiable p.differentiable)).trans
      (max_le (nevanlinnaOrder_cexp_mul α hα).le
        (by rw [nevanlinnaOrder_polynomial_eval]; exact zero_le))
  exact h1.trans_lt ENNReal.one_lt_top

private lemma isTranscendental_cexp_mul_add_poly (α : ℂ) (hα : α ≠ 0) (p : ℂ[X]) :
    IsTranscendental (fun z : ℂ ↦ Complex.exp (α * z) + p.eval z) := by
  have hf_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (α * z) + p.eval z) :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul α)).add p.differentiable
  rcases exists_eq_polynomial_eval_or_isTranscendental hf_diff with ⟨q, hq⟩ | htr
  · exfalso
    have hord_f : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z) + p.eval z) = 0 := by
      rw [hq, nevanlinnaOrder_polynomial_eval]
    have hrew : (fun z : ℂ ↦ Complex.exp (α * z)) =
        (fun z : ℂ ↦ Complex.exp (α * z) + p.eval z) - p.eval := by ext z; simp
    have hle : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z)) ≤ 0 := by
      rw [hrew]
      exact (nevanlinnaOrder_sub_le (meromorphic_of_differentiable hf_diff)
        (meromorphic_of_differentiable p.differentiable)).trans
        (max_le hord_f.le (by rw [nevanlinnaOrder_polynomial_eval]))
    rw [nevanlinnaOrder_cexp_mul α hα] at hle
    exact not_lt_of_ge hle zero_lt_one
  · exact htr

private lemma isSmallFunction_polynomial_of_transcendental {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (p : ℂ[X]) : IsSmallFunction f p.eval := by
  refine ⟨meromorphic_of_differentiable p.differentiable, ?_⟩
  have heq : p.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) p) := by
    ext z; exact (evalRatFunc_algebraMap p z).symm
  rw [heq]
  exact IsSmallError.of_isBigO_log hf_tr (isBigO_characteristic_evalRatFunc_log _)

private lemma shareZeroCM_of_ne_zero {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : ∀ z : ℂ, f z ≠ 0) (hg0 : ∀ z : ℂ, g z ≠ 0) :
    ShareZeroCM f g := fun z ↦ by
  have h1 : meromorphicOrderAt f z = 0 := by
    have han := hf.analyticAt z
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (hf0 z)]; rfl
  have h2 : meromorphicOrderAt g z = 0 := by
    have han := hg.analyticAt z
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (hg0 z)]; rfl
  rw [h1, h2]

private lemma fwdDiff_iter_cube_four : (Δ_[(1 : ℂ)])^[4] (fun z : ℂ ↦ z ^ 3) = 0 := by
  ext z
  rw [fwdDiff_iter_eq_sum_complex]
  simp [Finset.sum_range_succ, Nat.choose]
  ring

private lemma log_two_ne_zero : (Real.log 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

private lemma cexp_log_two : Complex.exp (Real.log 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

private lemma iteratedDeriv_cexp_mul (b : ℂ) :
    ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ Complex.exp (b * z)) =
      fun z ↦ b ^ k * Complex.exp (b * z)
  | 0 => by ext z; simp
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_cexp_mul b k]
    ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (b * w)) (Complex.exp (b * z) * b) z := by
      have hlin : HasDerivAt (fun w : ℂ ↦ b * w) b z := by
        simpa using (hasDerivAt_id z).const_mul b
      exact (Complex.hasDerivAt_exp (b * z)).comp z hlin
    rw [(h1.const_mul (b ^ k)).deriv, pow_succ]
    ring

/-! ### Question 1 Negative Example (`[18]`, `main.tex:126-140`) -/

/-- **Question 1 negative example (`[18]`, `main.tex:126-140`)**: For integers `1 ≤ n` and
`n + 1 < m`, and a nonzero constant `b : ℂ` satisfying `b ^ n = b ^ m` and `b ^ n ≠ 1`, setting
`a := b ^ n` and `f(z) := exp(b z) + a - 1` gives a nonconstant entire function `f` with `a ≠ 0`
such that `f`, `iteratedDeriv n f`, and `iteratedDeriv m f` share `a` CM, while
`iteratedDeriv n f ≠ f`. The tacit condition `b ≠ 0` (needed so `a = b ^ n ≠ 0`) is made explicit
here. -/
theorem question_1_counterexample {n m : ℕ} {b : ℂ}
    (hn : 1 ≤ n) (hnm : n + 1 < m) (hb : b ≠ 0) (heq : b ^ n = b ^ m) (hne1 : b ^ n ≠ 1) :
    let a : ℂ := b ^ n
    let f : ℂ → ℂ := fun z ↦ Complex.exp (b * z) + a - 1
    Differentiable ℂ f ∧ (∃ z w : ℂ, f z ≠ f w) ∧ a ≠ 0 ∧ n < m ∧
      ShareCM f (iteratedDeriv n f) (fun _ ↦ a) ∧
      ShareCM f (iteratedDeriv m f) (fun _ ↦ a) ∧
      iteratedDeriv n f ≠ f := by
  intro a f
  have ha0 : a ≠ 0 := pow_ne_zero n hb
  have hf_diff : Differentiable ℂ f :=
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul b)).add_const a).sub_const 1
  have hiter : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k f = fun z ↦ b ^ k * Complex.exp (b * z) := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [iteratedDeriv_succ']
    have hdf : deriv f = deriv (fun z : ℂ ↦ Complex.exp (b * z)) := by
      ext z
      have hconst : f = fun w ↦ Complex.exp (b * w) + (a - 1) := by ext w; simp [f]; ring
      rw [hconst, deriv_add_const]
    rw [hdf, ← iteratedDeriv_succ', iteratedDeriv_cexp_mul b (j + 1)]
  have hfn_sub : iteratedDeriv n f - (fun _ ↦ a) = fun z ↦ a * (f z - a) := by
    rw [hiter n hn]; ext z; simp [f, a]; ring
  have hfm_sub : iteratedDeriv m f - (fun _ ↦ a) = fun z ↦ a * (f z - a) := by
    rw [hiter m (by omega)]; ext z; simp [f, a, ← heq]; ring
  have hmul_share : ShareZeroCM (f - fun _ ↦ a) (fun z ↦ a * (f z - a)) := fun z ↦ by
    have ha_an : AnalyticAt ℂ (fun _ : ℂ ↦ a) z := analyticAt_const
    have hfa_an : AnalyticAt ℂ (f - fun _ ↦ a) z := (hf_diff.sub_const a).analyticAt z
    have hord : meromorphicOrderAt (fun w : ℂ ↦ a * (f w - a)) z =
        meromorphicOrderAt (fun _ : ℂ ↦ a) z + meromorphicOrderAt (f - fun _ ↦ a) z :=
      meromorphicOrderAt_mul ha_an.meromorphicAt hfa_an.meromorphicAt
    have ha_ord : meromorphicOrderAt (fun _ : ℂ ↦ a) z = 0 := by
      rw [ha_an.meromorphicOrderAt_eq, ha_an.analyticOrderAt_eq_zero.mpr ha0]; rfl
    rw [hord, ha_ord, zero_add]
  refine ⟨hf_diff, ?_, ha0, by omega, ?_, ?_, ?_⟩
  · refine ⟨0, (Real.pi : ℂ) * Complex.I / b, ?_⟩
    dsimp only [f]
    rw [mul_zero, Complex.exp_zero, mul_div_cancel₀ _ hb, Complex.exp_pi_mul_I]
    intro h0
    have h2 : (2 : ℂ) = 0 := by linear_combination h0
    norm_num at h2
  · change ShareZeroCM (f - fun _ ↦ a) (iteratedDeriv n f - fun _ ↦ a)
    rw [hfn_sub]; exact hmul_share
  · change ShareZeroCM (f - fun _ ↦ a) (iteratedDeriv m f - fun _ ↦ a)
    rw [hfm_sub]; exact hmul_share
  · intro heq_f
    have hz := congrFun heq_f ((Real.pi : ℂ) * Complex.I / b)
    rw [hiter n hn] at hz
    dsimp only [f, a] at hz
    rw [mul_div_cancel₀ _ hb, Complex.exp_pi_mul_I] at hz
    have h1 : b ^ n = 1 := by linear_combination -hz / 2
    exact hne1 h1

/-- Concrete witness instantiating `question_1_counterexample` (`n = 1`, `m = 3`, `b = -1`,
`a = -1`, `f(z) = exp(-z) - 2`). -/
theorem question_1_counterexample_witness :
    let a : ℂ := -1
    let f : ℂ → ℂ := fun z ↦ Complex.exp ((-1 : ℂ) * z) + a - 1
    Differentiable ℂ f ∧ (∃ z w : ℂ, f z ≠ f w) ∧ a ≠ 0 ∧ (1 : ℕ) < 3 ∧
      ShareCM f (iteratedDeriv 1 f) (fun _ ↦ a) ∧
      ShareCM f (iteratedDeriv 3 f) (fun _ ↦ a) ∧
      iteratedDeriv 1 f ≠ f := by
  simpa using question_1_counterexample (n := 1) (m := 3) (b := -1)
    le_rfl (by omega) (by norm_num) (by norm_num) (by norm_num)

/-! ### Remark 1.2 (`main.tex:260-267`) -/

/-- **Remark 1.2 (part 1, `main.tex:260-264`)**: The hypothesis `(Δ_[c])^[n] f ≠ 0` in Theorem 1.1
is necessary: `f(z) = 1 + exp(2πi z)` with `c = 1` and `a = 1` satisfies every other hypothesis of
Theorem 1.1 for every `n ≥ 1`, yet `(Δ_[1])^[n] f = 0` and `Δ_[1] f ≠ f`. -/
theorem remark_1_2_necessity {n : ℕ} (hn : 1 ≤ n) :
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.exp (2 * Real.pi * Complex.I * z)
    let a : ℂ → ℂ := fun _ ↦ 1
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧ (∃ z w : ℂ, f z ≠ f w) ∧
      Differentiable ℂ a ∧ a ≠ 0 ∧ Function.Periodic a 1 ∧ IsSmallFunction f a ∧
      (Δ_[(1 : ℂ)])^[n] f = 0 ∧
      ShareCM f ((Δ_[(1 : ℂ)])^[n] f) a ∧
      ShareCM f ((Δ_[(1 : ℂ)])^[n + 1] f) a ∧
      Δ_[(1 : ℂ)] f ≠ f := by
  intro f a
  let α : ℂ := 2 * Real.pi * Complex.I
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hf_eq : f = fun z ↦ Complex.exp (α * z) + (Polynomial.C (1 : ℂ)).eval z := by
    ext z; simp [f, α, add_comm]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact (Complex.differentiable_exp.comp (differentiable_id.const_mul α)).add
      (Polynomial.C (1 : ℂ)).differentiable
  have hof : IsFiniteNevanlinnaOrder f :=
    hf_eq ▸ isFiniteNevanlinnaOrder_cexp_mul_add_poly α hα_ne (Polynomial.C 1)
  have hf_tr : IsTranscendental f :=
    hf_eq ▸ isTranscendental_cexp_mul_add_poly α hα_ne (Polynomial.C 1)
  have hf_per : Function.Periodic f 1 := fun z ↦ by
    dsimp only [f]
    rw [show 2 * ↑Real.pi * Complex.I * (z + 1) =
      2 * ↑Real.pi * Complex.I * z + 2 * ↑Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hΔn : (Δ_[(1 : ℂ)])^[n] f = 0 := fwdDiff_iter_eq_zero_of_periodic hf_per hn
  have hΔn1 : (Δ_[(1 : ℂ)])^[n + 1] f = 0 :=
    fwdDiff_iter_eq_zero_of_periodic hf_per (by omega)
  have hfa : f - a = fun z ↦ Complex.exp (α * z) := by ext z; simp [f, a, α]
  have hsh : ShareZeroCM (f - a) (0 - a) := by
    rw [hfa]
    exact shareZeroCM_of_ne_zero
      (Complex.differentiable_exp.comp (differentiable_id.const_mul α))
      ((differentiable_const 0).sub (differentiable_const 1))
      (fun z ↦ Complex.exp_ne_zero _) (fun z ↦ by simp [a])
  refine ⟨hf_diff, hof, ?_, differentiable_const 1, fun h ↦ one_ne_zero (congrFun h 0),
    fun _ ↦ rfl, IsSmallFunction.const hf_tr 1, hΔn, ?_, ?_, ?_⟩
  · refine ⟨0, (1 / 2 : ℂ), ?_⟩
    dsimp only [f]
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I := by ring
    rw [mul_zero, Complex.exp_zero, h1, Complex.exp_pi_mul_I]
    norm_num
  · change ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[n] f - a); rw [hΔn]; exact hsh
  · change ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[n + 1] f - a); rw [hΔn1]; exact hsh
  · intro heq
    have h0 := congrFun heq 0
    rw [fwdDiff_eq_zero_of_periodic hf_per] at h0
    simp only [f, mul_zero, Complex.exp_zero, Pi.zero_apply] at h0
    norm_num at h0

/-- **Remark 1.2 (part 2, `main.tex:264-267`)**: Under the hypotheses of Theorem 1.1,
`(Δ_[c])^[n] f` cannot be a `c`-periodic function, because Theorem E gives
`(Δ_[c])^[n + 1] f = (Δ_[c])^[n] f`. -/
theorem remark_1_2_not_periodic {f a : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a)
    (hsh_n : ShareCM f ((Δ_[c])^[n] f) a)
    (hsh_n1 : ShareCM f ((Δ_[c])^[n + 1] f) a) :
    ¬ Function.Periodic ((Δ_[c])^[n] f) c := by
  intro hper
  have hnc := nonconst_of_fwdDiff_iter_ne_zero hn hΔ
  have hE := theorem_E hf hof hnc ha_diff ha0 ha_per ha_sm hn hsh_n hsh_n1
  apply hΔ
  rw [← hE, Function.iterate_succ_apply']
  exact fwdDiff_eq_zero_of_periodic hper

/-! ### Example 1.1 (`main.tex:271-285`) -/

/-- **Example 1.1 (`main.tex:271-285`)**: For `f(z) = exp(z ln 2)` and `c = 1`, we have
`(Δ_[1])^[n] f = f` for all `n : ℕ`; hence for every `a : ℂ`, `f`, `(Δ_[1])^[n] f`, and
`(Δ_[1])^[n + 1] f` share `a` CM, and `Δ_[1] f = f` (witnessing non-vacuity of Theorem 1.1 when
`a ≠ 0` and `1 ≤ n`). -/
theorem example_1_1 (a : ℂ) (n : ℕ) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z * (Real.log 2 : ℂ))
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      (Δ_[(1 : ℂ)])^[n] f = f ∧ (Δ_[(1 : ℂ)])^[n] f ≠ 0 ∧
      IsSmallFunction f (fun _ ↦ a) ∧
      ShareCM f ((Δ_[(1 : ℂ)])^[n] f) (fun _ ↦ a) ∧
      ShareCM f ((Δ_[(1 : ℂ)])^[n + 1] f) (fun _ ↦ a) ∧
      Δ_[(1 : ℂ)] f = f := by
  intro f
  have hf_eq : f = fun z ↦ Complex.exp ((Real.log 2 : ℂ) * z) + (0 : ℂ[X]).eval z := by
    ext z; simp [f, mul_comm]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).add
      (0 : ℂ[X]).differentiable
  have hof : IsFiniteNevanlinnaOrder f :=
    hf_eq ▸ isFiniteNevanlinnaOrder_cexp_mul_add_poly _ log_two_ne_zero 0
  have hf_tr : IsTranscendental f :=
    hf_eq ▸ isTranscendental_cexp_mul_add_poly _ log_two_ne_zero 0
  have hΔ_all : ∀ k : ℕ, (Δ_[(1 : ℂ)])^[k] f = f := fun k ↦ by
    ext z
    have hlin : f = fun w ↦ Complex.exp ((Real.log 2 : ℂ) * w + 0) := by ext w; simp [f, mul_comm]
    rw [hlin, fwdDiff_iter_cexp_linear, mul_one, cexp_log_two]
    norm_num
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by
    have hz := congrFun h0 0
    simp only [f, zero_mul, Complex.exp_zero, Pi.zero_apply] at hz
    exact one_ne_zero hz
  refine ⟨hf_diff, hof, hΔ_all n, (hΔ_all n).symm ▸ hf_ne0, IsSmallFunction.const hf_tr a, ?_, ?_,
    by simpa [Function.iterate_one] using hΔ_all 1⟩
  · change ShareZeroCM (f - fun _ ↦ a) ((Δ_[(1 : ℂ)])^[n] f - fun _ ↦ a)
    rw [hΔ_all n]
  · change ShareZeroCM (f - fun _ ↦ a) ((Δ_[(1 : ℂ)])^[n + 1] f - fun _ ↦ a)
    rw [hΔ_all (n + 1)]

/-! ### Remarks 1.3 and 1.4 (`main.tex:303-311`) -/

/-- **Remark 1.3 (`main.tex:303-305`)**: The condition `b ≠ 0` is necessary in Theorem 1.2: with
`f(z) = exp(z ln 3)`, `a = 0`, `b = 0`, `c = 1`, `m = n = 1`, every hypothesis of Theorem 1.2
except `b ≠ 0` holds, yet `Δ_[1] f z = 2 f z ≠ f z = f z + b z + Δ_[1] a z - a z`. -/
theorem remark_1_3_necessity :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z * (Real.log 3 : ℂ))
    let a : ℂ → ℂ := 0
    let b : ℂ → ℂ := 0
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧ (Δ_[(1 : ℂ)])^[1] f ≠ 0 ∧
      Differentiable ℂ a ∧ Differentiable ℂ b ∧ Function.Periodic b 1 ∧
      IsSmallFunction f a ∧ IsSmallFunction f b ∧ (Δ_[(1 : ℂ)])^[1] a = 0 ∧
      ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[1] f - b) ∧
      ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[2] f - b) ∧
      Δ_[(1 : ℂ)] f ≠ fun z ↦ f z + b z + Δ_[(1 : ℂ)] a z - a z := by
  intro f a b
  let α : ℂ := (Real.log 3 : ℂ)
  have hα_ne : α ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hexp_α : Complex.exp α = 3 := by
    dsimp only [α]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hf_eq : f = fun z ↦ Complex.exp (α * z) + (0 : ℂ[X]).eval z := by
    ext z; simp [f, α, mul_comm]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]; exact (Complex.differentiable_exp.comp (differentiable_id.const_mul α)).add
      (0 : ℂ[X]).differentiable
  have hof : IsFiniteNevanlinnaOrder f :=
    hf_eq ▸ isFiniteNevanlinnaOrder_cexp_mul_add_poly α hα_ne 0
  have hf_tr : IsTranscendental f :=
    hf_eq ▸ isTranscendental_cexp_mul_add_poly α hα_ne 0
  have hΔk : ∀ k : ℕ, (Δ_[(1 : ℂ)])^[k] f = fun z ↦ (2 : ℂ) ^ k * f z := fun k ↦ by
    ext z
    have hlin : f = fun w ↦ Complex.exp (α * w + 0) := by ext w; simp [f, α, mul_comm]
    rw [hlin, fwdDiff_iter_cexp_linear, mul_one, hexp_α]
    norm_num
  have hsh : ∀ k : ℕ, ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[k] f - b) := fun k ↦ by
    have h1 : f - a = f := sub_zero f
    have h2 : (Δ_[(1 : ℂ)])^[k] f - b = fun z ↦ (2 : ℂ) ^ k * f z := by
      rw [sub_zero, hΔk k]
    rw [h1, h2]
    exact shareZeroCM_of_ne_zero hf_diff (hf_diff.const_mul _)
      (fun z ↦ Complex.exp_ne_zero _)
      (fun z ↦ mul_ne_zero (pow_ne_zero k (by norm_num)) (Complex.exp_ne_zero _))
  refine ⟨hf_diff, hof, ?_, differentiable_const 0, differentiable_const 0, fun _ ↦ rfl,
    IsSmallFunction.const hf_tr 0, IsSmallFunction.const hf_tr 0,
    fwdDiff_iter_eq_zero_of_periodic (fun _ ↦ rfl) le_rfl, hsh 1, hsh 2, ?_⟩
  · intro h0
    have hz := congrFun h0 0
    rw [hΔk 1] at hz
    simp only [f, pow_one, zero_mul, Complex.exp_zero, mul_one, Pi.zero_apply] at hz
    norm_num at hz
  · intro heq
    have hz := congrFun heq 0
    have h1 : Δ_[(1 : ℂ)] f 0 = 2 * f 0 := by
      simpa [Function.iterate_one] using congrFun (hΔk 1) 0
    rw [h1, fwdDiff_eq_zero_of_periodic (f := a) (c := 1) (fun _ ↦ rfl)] at hz
    simp only [f, a, b, zero_mul, Complex.exp_zero, Pi.zero_apply] at hz
    norm_num at hz

/-- **Remark 1.4 (`main.tex:309-311`)**: Every `c`-periodic function satisfies `(Δ_[c])^[m] a = 0`
for every `1 ≤ m`, and strictly more functions satisfy `(Δ_[c])^[m] a = 0` (witnessed by
`a(z) = z ^ 3`, `c = 1`, `m = 4`). -/
theorem remark_1_4_strict_generalization :
    (∀ {a : ℂ → ℂ} {c : ℂ} {m : ℕ}, 1 ≤ m → Function.Periodic a c → (Δ_[c])^[m] a = 0) ∧
    ∃ (a : ℂ → ℂ) (c : ℂ) (m : ℕ),
      Differentiable ℂ a ∧ 1 ≤ m ∧ (Δ_[c])^[m] a = 0 ∧ ¬ Function.Periodic a c := by
  refine ⟨fun hm hper ↦ fwdDiff_iter_eq_zero_of_periodic hper hm,
    fun z ↦ z ^ 3, 1, 4, differentiable_id.pow 3, by omega, fwdDiff_iter_cube_four, ?_⟩
  intro hper
  have h0 := hper 0
  norm_num at h0

/-! ### Examples 1.2, 1.3, 1.4 (`main.tex:331-372`) -/

/-- **Example 1.2 (`main.tex:331-334`)**: With `f(z) = exp(z ln 2) - 2`, `a = -1`, `b = 1`, `c = 1`,
and any `n ≥ 1`, all hypotheses of Corollary 1.1 hold and `Δ_[1] f = fun z ↦ f z + b z - a z`. -/
theorem example_1_2 {n : ℕ} (hn : 1 ≤ n) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 2
    let a : ℂ → ℂ := fun _ ↦ -1
    let b : ℂ → ℂ := fun _ ↦ 1
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧ (Δ_[(1 : ℂ)])^[n] f ≠ 0 ∧
      Differentiable ℂ a ∧ Differentiable ℂ b ∧ b ≠ 0 ∧
      Function.Periodic a 1 ∧ Function.Periodic b 1 ∧
      IsSmallFunction f a ∧ IsSmallFunction f b ∧
      ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[n] f - b) ∧
      ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[n + 1] f - b) ∧
      Δ_[(1 : ℂ)] f = fun z ↦ f z + b z - a z := by
  intro f a b
  have hf_eq : f = fun z ↦ Complex.exp ((Real.log 2 : ℂ) * z) + (Polynomial.C (-2 : ℂ)).eval z := by
    ext z; simp [f, mul_comm, sub_eq_add_neg]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).add
      (Polynomial.C (-2 : ℂ)).differentiable
  have hof : IsFiniteNevanlinnaOrder f :=
    hf_eq ▸ isFiniteNevanlinnaOrder_cexp_mul_add_poly _ log_two_ne_zero (Polynomial.C (-2))
  have hf_tr : IsTranscendental f :=
    hf_eq ▸ isTranscendental_cexp_mul_add_poly _ log_two_ne_zero (Polynomial.C (-2))
  have hΔk : ∀ {k : ℕ}, 1 ≤ k →
      (Δ_[(1 : ℂ)])^[k] f = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) := by
    intro k hk
    have hsplit : f = (fun z ↦ Complex.exp ((Real.log 2 : ℂ) * z + 0)) - fun _ ↦ (2 : ℂ) := by
      ext z; simp [f, mul_comm]
    rw [hsplit, fwdDiff_iter_sub,
      fwdDiff_iter_eq_zero_of_periodic (f := fun _ : ℂ ↦ (2 : ℂ)) (fun _ ↦ rfl) hk, sub_zero]
    ext z; rw [fwdDiff_iter_cexp_linear, mul_one, cexp_log_two]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_pow, one_mul, add_zero]
    simp [mul_comm]
  have hfa : f - a = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 1 := by
    ext z; simp [f, a]; ring
  have hΔn_sub : (Δ_[(1 : ℂ)])^[n] f - b = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 1 := by
    rw [hΔk hn]; ext z; simp [b]
  have hΔn1_sub :
      (Δ_[(1 : ℂ)])^[n + 1] f - b = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 1 := by
    rw [hΔk (by omega : 1 ≤ n + 1)]; ext z; simp [b]
  refine ⟨hf_diff, hof, ?_, differentiable_const (-1), differentiable_const 1,
    fun h ↦ one_ne_zero (congrFun h 0), fun _ ↦ rfl, fun _ ↦ rfl,
    IsSmallFunction.const hf_tr (-1), IsSmallFunction.const hf_tr 1,
    by rw [hfa, hΔn_sub], by rw [hfa, hΔn1_sub], ?_⟩
  · intro h0
    have hz := congrFun h0 0
    rw [hΔk hn] at hz
    simp at hz
  · have h1 := hΔk (k := 1) le_rfl
    rw [Function.iterate_one] at h1
    rw [h1]; ext z; simp [f, a, b]; ring

/-- **Example 1.3 (`main.tex:338-343`)**: With `f(z) = exp(z ln 2) + z ^ 3 - 1`, `a(z) = z ^ 3`,
`b = 1`, `c = 1`, `m = n = 4`, all hypotheses of Theorem 1.2 hold (with non-periodic `a`) and
`Δ_[1] f = fun z ↦ f z + b z + Δ_[1] a z - a z`. -/
theorem example_1_3 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) + z ^ 3 - 1
    let a : ℂ → ℂ := fun z ↦ z ^ 3
    let b : ℂ → ℂ := fun _ ↦ 1
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧ (Δ_[(1 : ℂ)])^[4] f ≠ 0 ∧
      Differentiable ℂ a ∧ Differentiable ℂ b ∧ b ≠ 0 ∧ Function.Periodic b 1 ∧
      IsSmallFunction f a ∧ IsSmallFunction f b ∧ (Δ_[(1 : ℂ)])^[4] a = 0 ∧
      ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[4] f - b) ∧
      ShareZeroCM (f - a) ((Δ_[(1 : ℂ)])^[5] f - b) ∧
      Δ_[(1 : ℂ)] f = fun z ↦ f z + b z + Δ_[(1 : ℂ)] a z - a z := by
  intro f a b
  let p : ℂ[X] := X ^ 3 - C 1
  have hf_eq : f = fun z ↦ Complex.exp ((Real.log 2 : ℂ) * z) + p.eval z := by
    ext z; simp [f, p, mul_comm]; ring
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).add p.differentiable
  have hof : IsFiniteNevanlinnaOrder f :=
    hf_eq ▸ isFiniteNevanlinnaOrder_cexp_mul_add_poly _ log_two_ne_zero p
  have hf_tr : IsTranscendental f :=
    hf_eq ▸ isTranscendental_cexp_mul_add_poly _ log_two_ne_zero p
  have ha_poly : a = (X ^ 3 : ℂ[X]).eval := by ext z; simp [a]
  have ha_sm : IsSmallFunction f a := ha_poly ▸ isSmallFunction_polynomial_of_transcendental hf_tr _
  have hΔk : ∀ {k : ℕ}, 4 ≤ k →
      (Δ_[(1 : ℂ)])^[k] f = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) := by
    intro k hk
    have hsplit : f = ((fun z ↦ Complex.exp ((Real.log 2 : ℂ) * z + 0)) + a) - fun _ ↦ (1 : ℂ) := by
      ext z; simp [f, a, mul_comm]
    rw [hsplit, fwdDiff_iter_sub, fwdDiff_iter_add,
      fwdDiff_iter_eq_zero_of_le fwdDiff_iter_cube_four hk,
      fwdDiff_iter_eq_zero_of_periodic (f := fun _ : ℂ ↦ (1 : ℂ)) (fun _ ↦ rfl)
        (by omega : 1 ≤ k),
      add_zero, sub_zero]
    ext z; rw [fwdDiff_iter_cexp_linear, mul_one, cexp_log_two]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_pow, one_mul, add_zero]
    simp [mul_comm]
  have hfa : f - a = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 1 := by
    ext z; simp [f, a]; ring
  have hΔ4_sub : (Δ_[(1 : ℂ)])^[4] f - b = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 1 := by
    rw [hΔk le_rfl]; ext z; simp [b]
  have hΔ5_sub : (Δ_[(1 : ℂ)])^[5] f - b = fun z ↦ Complex.exp (z * (Real.log 2 : ℂ)) - 1 := by
    rw [hΔk (by omega : 4 ≤ 5)]; ext z; simp [b]
  refine ⟨hf_diff, hof, ?_, differentiable_id.pow 3, differentiable_const 1,
    fun h ↦ one_ne_zero (congrFun h 0), fun _ ↦ rfl, ha_sm, IsSmallFunction.const hf_tr 1,
    fwdDiff_iter_cube_four, by rw [hfa, hΔ4_sub], by rw [hfa, hΔ5_sub], ?_⟩
  · intro h0
    have hz := congrFun h0 0
    rw [hΔk le_rfl] at hz
    simp at hz
  · ext z
    simp only [fwdDiff, f, a, b, add_mul, one_mul, Complex.exp_add]
    rw [cexp_log_two]; ring

/-- **Example 1.4 (`main.tex:357-372`)**: For `f(z) = exp(a z)` and `c = 1` with `a ≠ 2 k π i`
for all `k : ℤ`, we have `(Δ_[1])^[n] f = (exp a - 1) ^ n * f` for all `n : ℕ`; hence `f`,
`(Δ_[1])^[n] f`, and `(Δ_[1])^[n + 1] f` share `0` CM and `Δ_[1] f = (exp a - 1) * f` with
`exp a - 1 ≠ 0` (witnessing non-vacuity of Theorem 1.3). -/
theorem example_1_4 {a : ℂ} (ha : ∀ k : ℤ, a ≠ 2 * (k : ℂ) * Real.pi * Complex.I) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (a * z)
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      (∀ n : ℕ, (Δ_[(1 : ℂ)])^[n] f = fun z ↦ (Complex.exp a - 1) ^ n * f z) ∧
      (∀ n : ℕ, (Δ_[(1 : ℂ)])^[n] f ≠ 0) ∧
      (∀ n : ℕ, ShareZeroCM f ((Δ_[(1 : ℂ)])^[n] f)) ∧
      (∀ n : ℕ, ShareZeroCM f ((Δ_[(1 : ℂ)])^[n + 1] f)) ∧
      (Complex.exp a - 1 ≠ 0 ∧ Δ_[(1 : ℂ)] f = fun z ↦ (Complex.exp a - 1) * f z) := by
  intro f
  have ha0 : a ≠ 0 := by
    have h0 := ha 0; simpa using h0
  have hexp_ne1 : Complex.exp a ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    exact ha k (by rw [hk]; ring)
  have hC0 : Complex.exp a - 1 ≠ 0 := sub_ne_zero.mpr hexp_ne1
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul a)
  have hof : IsFiniteNevanlinnaOrder f := by
    rw [← nevanlinnaOrder_lt_top_iff, nevanlinnaOrder_cexp_mul a ha0]
    exact ENNReal.one_lt_top
  have hΔn : ∀ n : ℕ, (Δ_[(1 : ℂ)])^[n] f = fun z ↦ (Complex.exp a - 1) ^ n * f z := fun n ↦ by
    ext z
    have hlin : f = fun w ↦ Complex.exp (a * w + 0) := by ext w; simp [f]
    rw [hlin, fwdDiff_iter_cexp_linear, mul_one]
  have hsh : ∀ n : ℕ, ShareZeroCM f ((Δ_[(1 : ℂ)])^[n] f) := fun n ↦ by
    rw [hΔn n]
    exact shareZeroCM_of_ne_zero hf_diff (hf_diff.const_mul _)
      (fun z ↦ Complex.exp_ne_zero _)
      (fun z ↦ mul_ne_zero (pow_ne_zero n hC0) (Complex.exp_ne_zero _))
  refine ⟨hf_diff, hof, hΔn, fun n h0 ↦ ?_, hsh, fun n ↦ hsh (n + 1), hC0, ?_⟩
  · have hz := congrFun h0 0
    rw [hΔn n] at hz
    simp only [f, mul_zero, Complex.exp_zero, mul_one, Pi.zero_apply] at hz
    exact pow_ne_zero n hC0 hz
  · have h1 := hΔn 1
    rw [Function.iterate_one, pow_one] at h1
    exact h1

/-! ### Non-Degenerate Non-Vacuity Witness for Corollary 1.2 -/

/-- **Non-degenerate witness for Corollary 1.2**: With `a = (π / 3) * I`, `f(z) = exp(a z)`,
`c = 1`, `n = 1`, `m = 3`, and `z₀ = 0`, all hypotheses of Corollary 1.2 hold with
`C = exp(π i / 3) - 1 ≠ 1` (`C ^ 3 = 1`), so `Δ_[1] f ≠ f` while `(Δ_[1])^[3] f = f`. -/
theorem corollary_1_2_witness :
    let a : ℂ := ((Real.pi / 3 : ℝ) : ℂ) * Complex.I
    let f : ℂ → ℂ := fun z ↦ Complex.exp (a * z)
    Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧
      (Δ_[(1 : ℂ)])^[1] f ≠ 0 ∧
      ShareZeroCM f ((Δ_[(1 : ℂ)])^[1] f) ∧
      ShareZeroCM f ((Δ_[(1 : ℂ)])^[2] f) ∧
      (Δ_[(1 : ℂ)])^[3] f 0 = f 0 ∧ f 0 ≠ 0 ∧
      Δ_[(1 : ℂ)] f ≠ f ∧ (Δ_[(1 : ℂ)])^[3] f = f := by
  intro a f
  have hexp_a : Complex.exp a = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [a]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hC_cube : (Complex.exp a - 1) ^ 3 = 1 := by
    rw [hexp_a]
    set s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    have hsq : s ^ 2 = 3 := by
      dsimp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hrew : (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I - 1 =
        -(1 / 2 : ℂ) + s / 2 * Complex.I := by dsimp only [s]; push_cast; ring
    rw [hrew]
    linear_combination ((3 / 8 : ℂ) - s / 8 * Complex.I) * hsq +
      (-(3 / 8 : ℂ) * s ^ 2 + (1 / 8 : ℂ) * s ^ 3 * Complex.I) * hI2
  have ha_ne : ∀ k : ℤ, a ≠ 2 * (k : ℂ) * Real.pi * Complex.I := fun k heq ↦ by
    have hmul : ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) = 2 * (k : ℂ) * Real.pi := by push_cast; ring
    have him2 : (2 * (k : ℂ) * Real.pi * Complex.I).im = 2 * (k : ℝ) * Real.pi := by
      rw [← hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have heqR : Real.pi / 3 = 2 * (k : ℝ) * Real.pi := by
      have := congrArg Complex.im heq
      rw [him2] at this
      simpa [a] using this
    have hk6 : (6 : ℝ) * (k : ℝ) = 1 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linear_combination -3 * heqR)
    have hk_int : (6 : ℤ) * k = 1 := by exact_mod_cast hk6
    omega
  obtain ⟨hf_diff, hof, hΔn, hΔne, hsh, hsh1, _, hΔ1⟩ := example_1_4 ha_ne
  have hΔ3 : (Δ_[(1 : ℂ)])^[3] f = f := by
    rw [hΔn 3, hC_cube]; ext z; simp [f]
  refine ⟨hf_diff, hof, hΔne 1, hsh 1, hsh1 1, congrFun hΔ3 0,
    by simp [f], ?_, hΔ3⟩
  intro heq
  have h0 := congrFun (hΔ1.symm.trans heq) 0
  simp only [f, mul_zero, Complex.exp_zero, mul_one] at h0
  rw [hexp_a] at h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, mul_zero] at hre
  norm_num at hre

end Papers.arxiv_1507_08337
