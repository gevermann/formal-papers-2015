module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sean Prendiville,
"Four variants of the Fourier-analytic transference principle",
arXiv:1509.09200 (v1), https://arxiv.org/abs/1509.09200.
Original paper copyright (c) 2015 Sean Prendiville, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntFourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integer Fourier Analysis for the Transference Principle

Foundational definitions and Fourier-analytic identities on $\mathbb{Z}$ and the unit circle
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`AddCircle (1 : ℝ)`) for Sean Prendiville's *Four variants
of the Fourier-analytic transference principle* (`arXiv:1509.09200v1`), proved in Lean with
standard Lean axioms: discrete intervals $[N]$ and indicators $1_{[N]}$; integer Fourier
transforms, uniform Fourier norms, and unit-circle character Lipschitz bounds; discrete
convolution, single-mode Fourier inversion, Parseval's identity, linear-equation orthogonality
bridged to `Finset.linEqProdSum` and `Finset.linEqSolCount`, nonnegative $\ell^1$–$L^\infty$
duality, and zero-mode density transfer.

## Main declarations

- `Papers.arxiv_1509_09200.Int.intervalIcc`,
  `Papers.arxiv_1509_09200.Int.intervalIndicator`,
  `Papers.arxiv_1509_09200.Int.card_intervalIcc`,
  `Papers.arxiv_1509_09200.Int.tsum_intervalIndicator`,
  `Papers.arxiv_1509_09200.Int.summable_of_support_subset_finset`
- `Papers.arxiv_1509_09200.AddCircle.fourier_map_add`,
  `Papers.arxiv_1509_09200.AddCircle.norm_zsmul_le`,
  `Papers.arxiv_1509_09200.AddCircle.norm_fourier_sub_one_le`,
  `Papers.arxiv_1509_09200.AddCircle.norm_fourier_sub_fourier_le`
- `Papers.arxiv_1509_09200.Int.fourierTransform`,
  `Papers.arxiv_1509_09200.Int.realFourierTransform`,
  `Papers.arxiv_1509_09200.Int.continuous_fourierTransform`,
  `Papers.arxiv_1509_09200.Int.continuous_realFourierTransform`,
  `Papers.arxiv_1509_09200.Int.fourierSupNorm`,
  `Papers.arxiv_1509_09200.Int.realFourierSupNorm`
- `Papers.arxiv_1509_09200.Int.intConv`,
  `Papers.arxiv_1509_09200.Int.realFourierTransform_intConv`,
  `Papers.arxiv_1509_09200.Int.tsum_intConv`,
  `Papers.arxiv_1509_09200.Int.integral_fourierTransform_mul_fourier_neg`,
  `Papers.arxiv_1509_09200.Int.integral_norm_fourierTransform_sq`,
  `Papers.arxiv_1509_09200.Int.integral_norm_realFourierTransform_sq`,
  `Papers.arxiv_1509_09200.Int.orthogonality_linearEq`,
  `Papers.arxiv_1509_09200.Int.orthogonality_linearEq_indicator`,
  `Papers.arxiv_1509_09200.Int.realFourierSupNorm_eq_tsum`,
  `Papers.arxiv_1509_09200.Int.abs_tsum_sub_tsum_le_realFourierSupNorm`

## Source correspondence

`BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- `\label{orthogonality}` (eq. (1.4), line 94): `Int.orthogonality_linearEq`,
  `Int.orthogonality_linearEq_indicator`, `Int.linEqProdSum_eq_integral_realFourierTransform`
- `\label{fourier transform}` (eq. (1.5), line 98): `Int.fourierTransform`,
  `Int.realFourierTransform`, `Int.fourierSupNorm`, `Int.realFourierSupNorm`
- `\label{zero fourier coefficient}` (eq. (1.8), line 122, and line 233):
  `Int.fourierTransform_eval_zero`, `Int.realFourierTransform_eval_zero`,
  `Int.abs_tsum_sub_tsum_le_realFourierSupNorm`
- Section 1.3 (Notation, lines 250–256) and `\label{majorant1infinity}` (eq. (1.17), line 255):
  `Int.integral_norm_fourierTransform_sq`, `Int.integral_norm_realFourierTransform_sq`,
  `Int.realFourierSupNorm_eq_tsum`
- Convolution and circle character bounds (`\label{green approx sec}`, lines 307–351):
  `Int.intConv`, `Int.realFourierTransform_intConv`,
  `Int.integral_fourierTransform_mul_fourier_neg`, `AddCircle.norm_fourier_sub_one_le`,
  `AddCircle.norm_fourier_sub_fourier_le`, `AddCircle.norm_zsmul_le`
-/

public section

namespace Papers.arxiv_1509_09200

open Finset
open scoped BigOperators Pointwise

/-! ### Unit-Circle Character Lipschitz Bounds on `AddCircle (1 : ℝ)` -/

namespace AddCircle

/-- Each Fourier character `fourier n` on `AddCircle (1 : ℝ)` converts circle addition into
complex multiplication. -/
theorem fourier_map_add (n : ℤ) (α β : _root_.AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) n (α + β) =
      fourier (T := (1 : ℝ)) n α * fourier (T := (1 : ℝ)) n β := by
  simp only [fourier_apply, zsmul_add, _root_.AddCircle.toCircle_add, Circle.coe_mul]

/-- Submultiplicativity of the circle norm under integer scalar multiplication on
`AddCircle (1 : ℝ)`: `‖n • α‖ ≤ |n| * ‖α‖`. -/
theorem norm_zsmul_le (n : ℤ) (α : _root_.AddCircle (1 : ℝ)) : ‖n • α‖ ≤ |(n : ℝ)| * ‖α‖ := by
  simpa only [_root_.Int.norm_eq_abs] using _root_.norm_zsmul_le n α

private lemma norm_toCircle_sub_one_le (β : _root_.AddCircle (1 : ℝ)) :
    ‖(_root_.AddCircle.toCircle β : ℂ) - 1‖ ≤ 2 * Real.pi * ‖β‖ := by
  induction β using QuotientAddGroup.induction_on with
  | H x =>
    let y : ℝ := x - round x
    have hy_eq : (y : _root_.AddCircle (1 : ℝ)) = (x : _root_.AddCircle (1 : ℝ)) :=
      QuotientAddGroup.eq.mpr ⟨round x, by simp [y, zsmul_eq_mul]⟩
    have hnorm : ‖(x : _root_.AddCircle (1 : ℝ))‖ = |y| := by
      simpa only [y] using UnitAddCircle.norm_eq (x := x)
    have hexp : (_root_.AddCircle.toCircle (x : _root_.AddCircle (1 : ℝ)) : ℂ) =
        Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
      rw [← hy_eq, ← fourier_one, fourier_coe_apply]; congr 1; push_cast; ring
    rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one, hnorm]
    have harg : (2 * Real.pi * y) / 2 = Real.pi * y := by ring
    rw [harg, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)).trans_eq
      (by rw [abs_mul, abs_of_pos Real.pi_pos, mul_assoc])

/-- Chord-arc Lipschitz bound for unit-circle characters at the identity:
`‖e(n α) - 1‖ ≤ 2π ‖n • α‖` for all `n : ℤ` and `α : AddCircle (1 : ℝ)`. -/
theorem norm_fourier_sub_one_le (n : ℤ) (α : _root_.AddCircle (1 : ℝ)) :
    ‖fourier (T := (1 : ℝ)) n α - 1‖ ≤ 2 * Real.pi * ‖n • α‖ := by
  rw [fourier_apply]; exact norm_toCircle_sub_one_le (n • α)

/-- Global Lipschitz bound for the `n`-th Fourier character on `AddCircle (1 : ℝ)`:
`‖e(n α) - e(n β)‖ ≤ 2π |n| ‖α - β‖`. -/
theorem norm_fourier_sub_fourier_le (n : ℤ) (α β : _root_.AddCircle (1 : ℝ)) :
    ‖fourier (T := (1 : ℝ)) n α - fourier (T := (1 : ℝ)) n β‖ ≤
      2 * Real.pi * |(n : ℝ)| * ‖α - β‖ := by
  have hdecomp : fourier (T := (1 : ℝ)) n α - fourier (T := (1 : ℝ)) n β =
      (fourier (T := (1 : ℝ)) n (α - β) - 1) * fourier (T := (1 : ℝ)) n β := by
    conv_lhs => rw [← sub_add_cancel α β, fourier_map_add]
    rw [sub_one_mul]
  have hunit : ‖fourier (T := (1 : ℝ)) n β‖ = 1 := by
    rw [fourier_apply]; exact Circle.norm_coe _
  rw [hdecomp, norm_mul, hunit, mul_one, mul_assoc]
  exact (norm_fourier_sub_one_le n (α - β)).trans
    (mul_le_mul_of_nonneg_left (norm_zsmul_le n (α - β)) (by positivity))

end AddCircle

/-! ### Discrete Interval `[N]` and Its Indicator -/

namespace Int

/-- The discrete integer interval `[N] = {1, …, N}` as a `Finset ℤ`. -/
def intervalIcc (N : ℕ) : Finset ℤ := Finset.Icc 1 (N : ℤ)

theorem intervalIcc_def (N : ℕ) : Int.intervalIcc N = Finset.Icc 1 (N : ℤ) := by rfl

@[simp, grind =] theorem intervalIcc_zero : Int.intervalIcc 0 = ∅ := by simp [intervalIcc]

@[simp, grind =] theorem mem_intervalIcc {N : ℕ} {n : ℤ} :
    n ∈ Int.intervalIcc N ↔ 1 ≤ n ∧ n ≤ (N : ℤ) := Finset.mem_Icc

/-- The discrete interval `[N]` has cardinality `N`. -/
@[simp, grind =] theorem card_intervalIcc (N : ℕ) : #(Int.intervalIcc N) = N := by
  rw [intervalIcc, _root_.Int.card_Icc]; omega

/-- Real-valued indicator function `1_{[N]} : ℤ → ℝ` of `Int.intervalIcc N`. -/
def intervalIndicator (N : ℕ) (n : ℤ) : ℝ := if n ∈ Int.intervalIcc N then 1 else 0

theorem intervalIndicator_def (N : ℕ) :
    Int.intervalIndicator N = fun n ↦ if n ∈ Int.intervalIcc N then 1 else 0 := by rfl

theorem intervalIndicator_apply (N : ℕ) (n : ℤ) :
    Int.intervalIndicator N n = if n ∈ Int.intervalIcc N then 1 else 0 := by rfl

@[simp, grind =] theorem intervalIndicator_of_mem {N : ℕ} {n : ℤ} (hn : n ∈ Int.intervalIcc N) :
    Int.intervalIndicator N n = 1 := by simp [intervalIndicator_apply, hn]

@[simp, grind =] theorem intervalIndicator_of_notMem {N : ℕ} {n : ℤ}
    (hn : n ∉ Int.intervalIcc N) :
    Int.intervalIndicator N n = 0 := by simp [intervalIndicator_apply, hn]

/-- At scale `N = 0`, the interval indicator `1_{[0]}` vanishes identically. -/
@[grind =] theorem intervalIndicator_zero (n : ℤ) : Int.intervalIndicator 0 n = 0 := by simp

/-- Nonnegativity of the interval indicator `1_{[N]}`. -/
theorem intervalIndicator_nonneg (N : ℕ) (n : ℤ) : 0 ≤ Int.intervalIndicator N n := by
  rw [intervalIndicator_apply]; split_ifs <;> norm_num

/-- Upper bound `1_{[N]}(n) ≤ 1` for all `n : ℤ`. -/
theorem intervalIndicator_le_one (N : ℕ) (n : ℤ) : Int.intervalIndicator N n ≤ 1 := by
  rw [intervalIndicator_apply]; split_ifs <;> norm_num

@[simp, grind =] theorem intervalIndicator_sq (N : ℕ) (n : ℤ) :
    Int.intervalIndicator N n ^ 2 = Int.intervalIndicator N n := by
  rw [intervalIndicator_apply]; split_ifs <;> norm_num

/-- The support of `Int.intervalIndicator N` is contained in `Int.intervalIcc N`. -/
theorem support_intervalIndicator_subset (N : ℕ) :
    Function.support (Int.intervalIndicator N) ⊆ (Int.intervalIcc N : Set ℤ) :=
  fun _ hn ↦ Classical.not_not.mp fun hnot ↦ hn (intervalIndicator_of_notMem hnot)

/-- Any function on `ℤ` whose support is contained in a `Finset ℤ` is unconditionally summable. -/
theorem summable_of_support_subset_finset {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {S : Finset ℤ} (hf : Function.support f ⊆ (S : Set ℤ)) : Summable f :=
  summable_of_ne_finset_zero (s := S) fun _ hn ↦ Classical.not_not.mp fun hne ↦ hn (hf hne)

/-- The `ℓ¹` mass of `Int.intervalIndicator N` over `ℤ` equals `N`. -/
@[simp, grind =]
theorem tsum_intervalIndicator (N : ℕ) :
    (∑' n : ℤ, Int.intervalIndicator N n) = (N : ℝ) := by
  rw [tsum_eq_sum (s := Int.intervalIcc N) fun _ hn ↦ intervalIndicator_of_notMem hn,
    Finset.sum_congr rfl fun n hn ↦ intervalIndicator_of_mem hn,
    Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_one]

/-! ### Integer Fourier Transform and Uniform Fourier Norm on `AddCircle (1 : ℝ)` -/

/-- Integer Fourier transform `\hat{f}(α) = ∑' n : ℤ, f(n) e(n α)` on `AddCircle (1 : ℝ)`. -/
noncomputable def fourierTransform (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : ℤ, f n * fourier (T := (1 : ℝ)) n α

theorem fourierTransform_def (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform f α = ∑' n : ℤ, f n * fourier (T := (1 : ℝ)) n α := by rfl

private lemma norm_mul_fourier (z : ℂ) (n : ℤ) (α : _root_.AddCircle (1 : ℝ)) :
    ‖z * fourier (T := (1 : ℝ)) n α‖ = ‖z‖ := by
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

private lemma summable_mul_fourier_iff (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    Summable (fun n : ℤ ↦ f n * fourier (T := (1 : ℝ)) n α) ↔ Summable f := by
  rw [← summable_norm_iff (f := fun n : ℤ ↦ f n * fourier (T := (1 : ℝ)) n α),
    ← summable_norm_iff (f := f)]
  simp only [norm_mul_fourier]

@[simp, grind =] theorem fourierTransform_zero (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform 0 α = 0 := by simp [fourierTransform]

/-- For `f : ℤ → ℂ` vanishing outside `S : Finset ℤ`, `Int.fourierTransform f α` reduces to the
finite sum over `S`. -/
theorem fourierTransform_eq_sum {f : ℤ → ℂ} {S : Finset ℤ} (hf : ∀ n ∉ S, f n = 0)
    (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform f α = ∑ n ∈ S, f n * fourier (T := (1 : ℝ)) n α :=
  tsum_eq_sum fun n hn ↦ by simp [hf n hn]

/-- Continuity of `Int.fourierTransform f` on `AddCircle (1 : ℝ)` for finitely supported `f`. -/
theorem continuous_fourierTransform {f : ℤ → ℂ} {S : Finset ℤ} (hf : ∀ n ∉ S, f n = 0) :
    Continuous (Int.fourierTransform f) := by
  have heq : Int.fourierTransform f = fun α ↦ ∑ n ∈ S, f n * fourier (T := (1 : ℝ)) n α :=
    funext (fourierTransform_eq_sum hf)
  rw [heq]; fun_prop

/-- Evaluating `Int.fourierTransform f` at `0 : AddCircle (1 : ℝ)` recovers `∑' n : ℤ, f n`. -/
@[simp, grind =]
theorem fourierTransform_eval_zero (f : ℤ → ℂ) :
    Int.fourierTransform f 0 = ∑' n : ℤ, f n := by simp [fourierTransform]

/-- Additivity of `Int.fourierTransform` for summable sequences. -/
theorem fourierTransform_add {f g : ℤ → ℂ} (hf : Summable f) (hg : Summable g)
    (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform (f + g) α = Int.fourierTransform f α + Int.fourierTransform g α := by
  rw [fourierTransform, fourierTransform, fourierTransform,
    ← ((summable_mul_fourier_iff f α).mpr hf).tsum_add ((summable_mul_fourier_iff g α).mpr hg)]
  congr 1 with n; exact add_mul (f n) (g n) _

/-- Subtraction law for `Int.fourierTransform` on summable sequences. -/
theorem fourierTransform_sub {f g : ℤ → ℂ} (hf : Summable f) (hg : Summable g)
    (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform (f - g) α = Int.fourierTransform f α - Int.fourierTransform g α := by
  rw [fourierTransform, fourierTransform, fourierTransform,
    ← ((summable_mul_fourier_iff f α).mpr hf).tsum_sub ((summable_mul_fourier_iff g α).mpr hg)]
  congr 1 with n; exact sub_mul (f n) (g n) _

@[simp, grind =] theorem fourierTransform_neg (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform (-f) α = -Int.fourierTransform f α := by
  simp only [fourierTransform, Pi.neg_apply, neg_mul, tsum_neg]

/-- Complex scalar homogeneity of `Int.fourierTransform`. -/
theorem fourierTransform_smul (c : ℂ) (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform (c • f) α = c * Int.fourierTransform f α := by
  simp only [fourierTransform, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Complex conjugation symmetry `\widehat{\overline{f}}(α) = \overline{\hat{f}(-α)}`. -/
theorem fourierTransform_conj (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.fourierTransform (fun n ↦ starRingEnd ℂ (f n)) α =
      starRingEnd ℂ (Int.fourierTransform f (-α)) := by
  rw [fourierTransform, fourierTransform, Complex.conj_tsum]
  congr 1 with n; rw [map_mul]; congr 1
  have hneg : fourier (T := (1 : ℝ)) n (-α) = fourier (T := (1 : ℝ)) (-n) α := by
    simp only [fourier_apply, smul_neg, neg_smul]
  rw [hneg, fourier_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma norm_fourierTransform_le_tsum_norm_of_summable {f : ℤ → ℂ} (hf : Summable f)
    (α : _root_.AddCircle (1 : ℝ)) : ‖Int.fourierTransform f α‖ ≤ ∑' n : ℤ, ‖f n‖ := by
  have hfn : Summable (fun n : ℤ ↦ ‖f n * fourier (T := (1 : ℝ)) n α‖) := by
    simp only [norm_mul_fourier]; exact hf.norm
  exact (norm_tsum_le_tsum_norm hfn).trans_eq (by simp only [norm_mul_fourier])

private lemma norm_fourierTransform_le_tsum_norm_uncond (f : ℤ → ℂ)
    (α : _root_.AddCircle (1 : ℝ)) :
    ‖Int.fourierTransform f α‖ ≤ ∑' n : ℤ, ‖f n‖ := by
  by_cases hf : Summable f
  · exact norm_fourierTransform_le_tsum_norm_of_summable hf α
  · rw [fourierTransform, tsum_eq_zero_of_not_summable (mt (summable_mul_fourier_iff f α).mp hf),
      tsum_eq_zero_of_not_summable (mt summable_norm_iff.mp hf), norm_zero]

/-- Real-input integer Fourier transform `\hat{f}(α)` for `f : ℤ → ℝ`. -/
noncomputable def realFourierTransform (f : ℤ → ℝ) (α : _root_.AddCircle (1 : ℝ)) : ℂ :=
  Int.fourierTransform (fun n ↦ (f n : ℂ)) α

theorem realFourierTransform_def (f : ℤ → ℝ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform f α = Int.fourierTransform (fun n ↦ (f n : ℂ)) α := by rfl

@[simp, grind =]
theorem realFourierTransform_zero (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform 0 α = 0 := by
  have h0 : (fun n : ℤ ↦ (((0 : ℤ → ℝ) n : ℝ) : ℂ)) = 0 := by ext; simp
  rw [realFourierTransform, h0, fourierTransform_zero]

/-- Finite-sum representation of `Int.realFourierTransform` for `f : ℤ → ℝ` vanishing outside
`S : Finset ℤ`. -/
theorem realFourierTransform_eq_sum {f : ℤ → ℝ} {S : Finset ℤ} (hf : ∀ n ∉ S, f n = 0)
    (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform f α = ∑ n ∈ S, (f n : ℂ) * fourier (T := (1 : ℝ)) n α :=
  fourierTransform_eq_sum (fun n hn ↦ by simp [hf n hn]) α

/-- Continuity of `Int.realFourierTransform f` for finitely supported `f : ℤ → ℝ`. -/
theorem continuous_realFourierTransform {f : ℤ → ℝ} {S : Finset ℤ} (hf : ∀ n ∉ S, f n = 0) :
    Continuous (Int.realFourierTransform f) :=
  continuous_fourierTransform (S := S) fun n hn ↦ by simp [hf n hn]

/-- Evaluation of `Int.realFourierTransform` at `0 : AddCircle (1 : ℝ)`. -/
@[simp, grind =]
theorem realFourierTransform_eval_zero (f : ℤ → ℝ) :
    Int.realFourierTransform f 0 = ((∑' n : ℤ, f n : ℝ) : ℂ) := by
  rw [realFourierTransform, fourierTransform_eval_zero, Complex.ofReal_tsum]

/-- Additivity of `Int.realFourierTransform` on summable real sequences. -/
theorem realFourierTransform_add {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform (f + g) α =
      Int.realFourierTransform f α + Int.realFourierTransform g α := by
  have hcast : (fun n : ℤ ↦ (((f + g) n : ℝ) : ℂ)) =
      (fun n : ℤ ↦ (f n : ℂ)) + (fun n : ℤ ↦ (g n : ℂ)) := by ext; simp
  have hf' : Summable (fun n : ℤ ↦ (f n : ℂ)) := Complex.ofRealCLM.summable hf
  have hg' : Summable (fun n : ℤ ↦ (g n : ℂ)) := Complex.ofRealCLM.summable hg
  rw [realFourierTransform, hcast]; exact fourierTransform_add hf' hg' α

/-- Subtraction law for `Int.realFourierTransform` on summable real sequences. -/
theorem realFourierTransform_sub {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform (f - g) α =
      Int.realFourierTransform f α - Int.realFourierTransform g α := by
  have hcast : (fun n : ℤ ↦ (((f - g) n : ℝ) : ℂ)) =
      (fun n : ℤ ↦ (f n : ℂ)) - (fun n : ℤ ↦ (g n : ℂ)) := by ext; simp
  have hf' : Summable (fun n : ℤ ↦ (f n : ℂ)) := Complex.ofRealCLM.summable hf
  have hg' : Summable (fun n : ℤ ↦ (g n : ℂ)) := Complex.ofRealCLM.summable hg
  rw [realFourierTransform, hcast]; exact fourierTransform_sub hf' hg' α

@[simp, grind =] theorem realFourierTransform_neg (f : ℤ → ℝ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform (-f) α = -Int.realFourierTransform f α := by
  have hcast : (fun n : ℤ ↦ (((-f) n : ℝ) : ℂ)) = -(fun n : ℤ ↦ (f n : ℂ)) := by ext; simp
  rw [realFourierTransform, hcast, fourierTransform_neg, realFourierTransform]

/-- Real scalar homogeneity of `Int.realFourierTransform`. -/
theorem realFourierTransform_smul (c : ℝ) (f : ℤ → ℝ) (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform (c • f) α = (c : ℂ) * Int.realFourierTransform f α := by
  have hcast : (fun n : ℤ ↦ (((c • f) n : ℝ) : ℂ)) = (c : ℂ) • (fun n : ℤ ↦ (f n : ℂ)) := by
    ext; simp
  rw [realFourierTransform, hcast, fourierTransform_smul, realFourierTransform]

/-- Uniform Fourier norm `‖\hat{f}‖_∞ = ⨆ α : AddCircle (1 : ℝ), ‖\hat{f}(α)‖` for `f : ℤ → ℂ`. -/
noncomputable def fourierSupNorm (f : ℤ → ℂ) : ℝ :=
  ⨆ α : _root_.AddCircle (1 : ℝ), ‖Int.fourierTransform f α‖

theorem fourierSupNorm_def (f : ℤ → ℂ) :
    Int.fourierSupNorm f = ⨆ α : _root_.AddCircle (1 : ℝ), ‖Int.fourierTransform f α‖ := by rfl

/-- Uniform Fourier norm `‖\hat{f}‖_∞` for real-valued `f : ℤ → ℝ`. -/
noncomputable def realFourierSupNorm (f : ℤ → ℝ) : ℝ :=
  Int.fourierSupNorm (fun n ↦ (f n : ℂ))

theorem realFourierSupNorm_def (f : ℤ → ℝ) :
    Int.realFourierSupNorm f = Int.fourierSupNorm (fun n ↦ (f n : ℂ)) := by rfl

/-- Compactness-and-continuity proof that `α ↦ ‖Int.fourierTransform f α‖` is bounded above on
`AddCircle (1 : ℝ)` for finitely supported `f`. -/
theorem bddAbove_range_norm_fourierTransform_of_support {f : ℤ → ℂ} {S : Finset ℤ}
    (hf : ∀ n ∉ S, f n = 0) :
    BddAbove (Set.range fun α : _root_.AddCircle (1 : ℝ) ↦ ‖Int.fourierTransform f α‖) :=
  (isCompact_range (continuous_fourierTransform hf).norm).bddAbove

private lemma bddAbove_range_norm_fourierTransform (f : ℤ → ℂ) :
    BddAbove (Set.range fun α : _root_.AddCircle (1 : ℝ) ↦ ‖Int.fourierTransform f α‖) :=
  ⟨∑' n : ℤ, ‖f n‖, by rintro _ ⟨α, rfl⟩; exact norm_fourierTransform_le_tsum_norm_uncond f α⟩

/-- Pointwise bound `‖\hat{f}(α)‖ ≤ ‖\hat{f}‖_∞`. -/
theorem norm_fourierTransform_le_fourierSupNorm (f : ℤ → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    ‖Int.fourierTransform f α‖ ≤ Int.fourierSupNorm f :=
  le_ciSup (bddAbove_range_norm_fourierTransform f) α

theorem fourierSupNorm_nonneg (f : ℤ → ℂ) : 0 ≤ Int.fourierSupNorm f :=
  (norm_nonneg (Int.fourierTransform f 0)).trans (norm_fourierTransform_le_fourierSupNorm f 0)

@[simp, grind =] theorem fourierSupNorm_zero : Int.fourierSupNorm 0 = 0 := by simp [fourierSupNorm]

/-- Least-upper-bound characterization `Int.fourierSupNorm f ≤ M ↔ ∀ α, ‖\hat{f}(α)‖ ≤ M`. -/
theorem fourierSupNorm_le_iff {f : ℤ → ℂ} {M : ℝ} :
    Int.fourierSupNorm f ≤ M ↔ ∀ α : _root_.AddCircle (1 : ℝ), ‖Int.fourierTransform f α‖ ≤ M :=
  ciSup_le_iff (bddAbove_range_norm_fourierTransform f)

/-- Triangle inequality for `Int.fourierSupNorm` on summable sequences. -/
theorem fourierSupNorm_add_le {f g : ℤ → ℂ} (hf : Summable f) (hg : Summable g) :
    Int.fourierSupNorm (f + g) ≤ Int.fourierSupNorm f + Int.fourierSupNorm g := by
  rw [fourierSupNorm_le_iff]; intro α; rw [fourierTransform_add hf hg α]
  exact (norm_add_le _ _).trans (add_le_add (norm_fourierTransform_le_fourierSupNorm f α)
    (norm_fourierTransform_le_fourierSupNorm g α))

/-- Subtraction triangle inequality for `Int.fourierSupNorm` on summable sequences. -/
theorem fourierSupNorm_sub_le {f g : ℤ → ℂ} (hf : Summable f) (hg : Summable g) :
    Int.fourierSupNorm (f - g) ≤ Int.fourierSupNorm f + Int.fourierSupNorm g := by
  rw [fourierSupNorm_le_iff]; intro α; rw [fourierTransform_sub hf hg α]
  exact (norm_sub_le _ _).trans (add_le_add (norm_fourierTransform_le_fourierSupNorm f α)
    (norm_fourierTransform_le_fourierSupNorm g α))

@[simp, grind =] theorem fourierSupNorm_neg (f : ℤ → ℂ) :
    Int.fourierSupNorm (-f) = Int.fourierSupNorm f := by
  simp only [fourierSupNorm, fourierTransform_neg, norm_neg]

theorem fourierSupNorm_sub_comm (f g : ℤ → ℂ) :
    Int.fourierSupNorm (f - g) = Int.fourierSupNorm (g - f) := by
  rw [← neg_sub g f, fourierSupNorm_neg]

/-- Absolute homogeneity of `Int.fourierSupNorm`. -/
theorem fourierSupNorm_smul (c : ℂ) (f : ℤ → ℂ) :
    Int.fourierSupNorm (c • f) = ‖c‖ * Int.fourierSupNorm f := by
  have hle : ∀ (d : ℂ) (g : ℤ → ℂ), Int.fourierSupNorm (d • g) ≤ ‖d‖ * Int.fourierSupNorm g := by
    intro d g; rw [fourierSupNorm_le_iff]; intro α; rw [fourierTransform_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierTransform_le_fourierSupNorm g α) (norm_nonneg d)
  refine le_antisymm (hle c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · calc ‖c‖ * Int.fourierSupNorm f
        = ‖c‖ * Int.fourierSupNorm (c⁻¹ • (c • f)) := by rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * Int.fourierSupNorm (c • f)) :=
          mul_le_mul_of_nonneg_left (hle c⁻¹ (c • f)) (norm_nonneg c)
      _ = Int.fourierSupNorm (c • f) := by
          rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Complex conjugation preserves `Int.fourierSupNorm`. -/
theorem fourierSupNorm_conj (f : ℤ → ℂ) :
    Int.fourierSupNorm (fun n ↦ starRingEnd ℂ (f n)) = Int.fourierSupNorm f := by
  apply le_antisymm <;> rw [fourierSupNorm_le_iff] <;> intro α
  · rw [fourierTransform_conj, RCLike.norm_conj]
    exact norm_fourierTransform_le_fourierSupNorm f (-α)
  · have h := norm_fourierTransform_le_fourierSupNorm (fun n ↦ starRingEnd ℂ (f n)) (-α)
    rwa [fourierTransform_conj, neg_neg, RCLike.norm_conj] at h

/-- Hausdorff–Young `ℓ¹`–`L^\infty` inequality `‖\hat{f}‖_∞ ≤ ∑' n, ‖f n‖` for summable `f`. -/
theorem fourierSupNorm_le_tsum_norm {f : ℤ → ℂ} (hf : Summable f) :
    Int.fourierSupNorm f ≤ ∑' n : ℤ, ‖f n‖ :=
  fourierSupNorm_le_iff.mpr fun α ↦ norm_fourierTransform_le_tsum_norm_of_summable hf α

/-- Pointwise bound `‖\hat{f}(α)‖ ≤ Int.realFourierSupNorm f` for `f : ℤ → ℝ`. -/
theorem norm_realFourierTransform_le_realFourierSupNorm (f : ℤ → ℝ)
    (α : _root_.AddCircle (1 : ℝ)) :
    ‖Int.realFourierTransform f α‖ ≤ Int.realFourierSupNorm f :=
  norm_fourierTransform_le_fourierSupNorm (fun n ↦ (f n : ℂ)) α

theorem realFourierSupNorm_nonneg (f : ℤ → ℝ) : 0 ≤ Int.realFourierSupNorm f :=
  fourierSupNorm_nonneg _

@[simp, grind =] theorem realFourierSupNorm_zero : Int.realFourierSupNorm 0 = 0 := by
  have h0 : (fun n : ℤ ↦ (((0 : ℤ → ℝ) n : ℝ) : ℂ)) = 0 := by ext; simp
  rw [realFourierSupNorm, h0, fourierSupNorm_zero]

/-- Least-upper-bound characterization for `Int.realFourierSupNorm`. -/
theorem realFourierSupNorm_le_iff {f : ℤ → ℝ} {M : ℝ} :
    Int.realFourierSupNorm f ≤ M ↔
      ∀ α : _root_.AddCircle (1 : ℝ), ‖Int.realFourierTransform f α‖ ≤ M := fourierSupNorm_le_iff

/-- Triangle inequality for `Int.realFourierSupNorm` on summable real sequences. -/
theorem realFourierSupNorm_add_le {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    Int.realFourierSupNorm (f + g) ≤ Int.realFourierSupNorm f + Int.realFourierSupNorm g := by
  rw [realFourierSupNorm_le_iff]; intro α; rw [realFourierTransform_add hf hg α]
  exact (norm_add_le _ _).trans (add_le_add (norm_realFourierTransform_le_realFourierSupNorm f α)
    (norm_realFourierTransform_le_realFourierSupNorm g α))

/-- Subtraction triangle inequality for `Int.realFourierSupNorm` on summable real sequences. -/
theorem realFourierSupNorm_sub_le {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    Int.realFourierSupNorm (f - g) ≤ Int.realFourierSupNorm f + Int.realFourierSupNorm g := by
  rw [realFourierSupNorm_le_iff]; intro α; rw [realFourierTransform_sub hf hg α]
  exact (norm_sub_le _ _).trans (add_le_add (norm_realFourierTransform_le_realFourierSupNorm f α)
    (norm_realFourierTransform_le_realFourierSupNorm g α))

@[simp, grind =] theorem realFourierSupNorm_neg (f : ℤ → ℝ) :
    Int.realFourierSupNorm (-f) = Int.realFourierSupNorm f := by
  have hcast : (fun n : ℤ ↦ (((-f) n : ℝ) : ℂ)) = -(fun n : ℤ ↦ (f n : ℂ)) := by ext; simp
  rw [realFourierSupNorm, hcast, fourierSupNorm_neg, realFourierSupNorm]

theorem realFourierSupNorm_sub_comm (f g : ℤ → ℝ) :
    Int.realFourierSupNorm (f - g) = Int.realFourierSupNorm (g - f) := by
  rw [← neg_sub g f, realFourierSupNorm_neg]

/-- Real scalar homogeneity of `Int.realFourierSupNorm`. -/
theorem realFourierSupNorm_smul (c : ℝ) (f : ℤ → ℝ) :
    Int.realFourierSupNorm (c • f) = |c| * Int.realFourierSupNorm f := by
  have hcast : (fun n : ℤ ↦ (((c • f) n : ℝ) : ℂ)) = (c : ℂ) • (fun n : ℤ ↦ (f n : ℂ)) := by
    ext; simp
  rw [realFourierSupNorm, hcast, fourierSupNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    realFourierSupNorm]

/-- `ℓ¹`–`L^\infty` inequality `Int.realFourierSupNorm f ≤ ∑' n, |f n|` for summable `f`. -/
theorem realFourierSupNorm_le_tsum_abs {f : ℤ → ℝ} (hf : Summable f) :
    Int.realFourierSupNorm f ≤ ∑' n : ℤ, |f n| := by
  have hf' : Summable (fun n : ℤ ↦ (f n : ℂ)) := Complex.ofRealCLM.summable hf
  simpa only [realFourierSupNorm, Complex.norm_real, Real.norm_eq_abs] using
    fourierSupNorm_le_tsum_norm hf'

/-! ### Discrete Convolution, Fourier Inversion, Parseval, Orthogonality, and Density Transfer -/

/-- Discrete convolution `(f₁ * f₂)(n) = ∑' m : ℤ, f₁(m) f₂(n - m)` on `ℤ`. -/
noncomputable def intConv (f₁ f₂ : ℤ → ℝ) (n : ℤ) : ℝ := ∑' m : ℤ, f₁ m * f₂ (n - m)

theorem intConv_def (f₁ f₂ : ℤ → ℝ) (n : ℤ) :
    Int.intConv f₁ f₂ n = ∑' m : ℤ, f₁ m * f₂ (n - m) := by rfl

@[simp, grind =] theorem intConv_zero_left (f₂ : ℤ → ℝ) (n : ℤ) : Int.intConv 0 f₂ n = 0 := by
  simp [intConv]

@[simp, grind =] theorem intConv_zero_right (f₁ : ℤ → ℝ) (n : ℤ) : Int.intConv f₁ 0 n = 0 := by
  simp [intConv]

/-- Finite-sum representation of `Int.intConv` when the first factor vanishes outside `S₁`. -/
theorem intConv_eq_sum {f₁ : ℤ → ℝ} {S₁ : Finset ℤ} (hf₁ : ∀ m ∉ S₁, f₁ m = 0)
    (f₂ : ℤ → ℝ) (n : ℤ) : Int.intConv f₁ f₂ n = ∑ m ∈ S₁, f₁ m * f₂ (n - m) :=
  tsum_eq_sum fun m hm ↦ by simp [hf₁ m hm]

/-- Discrete convolution preserves nonnegativity. -/
theorem intConv_nonneg {f₁ f₂ : ℤ → ℝ} (hf₁ : ∀ n, 0 ≤ f₁ n) (hf₂ : ∀ n, 0 ≤ f₂ n) (n : ℤ) :
    0 ≤ Int.intConv f₁ f₂ n := tsum_nonneg fun m ↦ mul_nonneg (hf₁ m) (hf₂ (n - m))

/-- Support containment `supp(f₁ * f₂) ⊆ S₁ + S₂` for finitely supported functions. -/
theorem support_intConv_subset {f₁ f₂ : ℤ → ℝ} {S₁ S₂ : Finset ℤ}
    (hf₁ : ∀ m ∉ S₁, f₁ m = 0) (hf₂ : ∀ m ∉ S₂, f₂ m = 0) :
    Function.support (Int.intConv f₁ f₂) ⊆ ((S₁ + S₂ : Finset ℤ) : Set ℤ) := by
  intro n hn; by_contra hnot; apply hn
  have hnot' : n ∉ S₁ + S₂ := hnot
  rw [intConv_eq_sum hf₁]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hnm : n - m ∉ S₂ := fun hmem ↦ hnot' (by simpa [add_sub_cancel] using add_mem_add hm hmem)
  simp [hf₂ (n - m) hnm]

/-- Convolution theorem on `ℤ`: for finitely supported `f₁, f₂ : ℤ → ℝ`,
`\widehat{f₁ * f₂}(α) = \hat{f₁}(α) \hat{f₂}(α)`. -/
theorem realFourierTransform_intConv {f₁ f₂ : ℤ → ℝ} {S₁ S₂ : Finset ℤ}
    (hf₁ : ∀ m ∉ S₁, f₁ m = 0) (hf₂ : ∀ m ∉ S₂, f₂ m = 0) (α : _root_.AddCircle (1 : ℝ)) :
    Int.realFourierTransform (Int.intConv f₁ f₂) α =
      Int.realFourierTransform f₁ α * Int.realFourierTransform f₂ α := by
  have hconv_eq : ∀ n : ℤ, ((Int.intConv f₁ f₂ n : ℝ) : ℂ) * fourier (T := (1 : ℝ)) n α =
      ∑ m ∈ S₁, (f₁ m : ℂ) * (f₂ (n - m) : ℂ) * fourier (T := (1 : ℝ)) n α := by
    intro n; rw [intConv_eq_sum hf₁, Complex.ofReal_sum, Finset.sum_mul]
    congr 1 with m; rw [Complex.ofReal_mul, mul_assoc]
  have hsummable : ∀ m ∈ S₁,
      Summable (fun n : ℤ ↦ (f₁ m : ℂ) * (f₂ (n - m) : ℂ) * fourier (T := (1 : ℝ)) n α) := by
    intro m _
    refine summable_of_ne_finset_zero (s := S₂.map ⟨fun k ↦ m + k, add_right_injective m⟩) ?_
    intro n hn
    have hnm : n - m ∉ S₂ := fun hmem ↦ hn (Finset.mem_map.mpr ⟨n - m, hmem, by simp⟩)
    simp [hf₂ (n - m) hnm]
  rw [realFourierTransform, fourierTransform]; simp_rw [hconv_eq]
  rw [Summable.tsum_finsetSum hsummable]
  have hinner : ∀ m ∈ S₁,
      (∑' n : ℤ, (f₁ m : ℂ) * (f₂ (n - m) : ℂ) * fourier (T := (1 : ℝ)) n α) =
        ((f₁ m : ℂ) * fourier (T := (1 : ℝ)) m α) * Int.realFourierTransform f₂ α := by
    intro m _; rw [← (Equiv.addLeft m).tsum_eq]
    have hterm : (fun k : ℤ ↦
        (f₁ m : ℂ) * (f₂ ((Equiv.addLeft m) k - m) : ℂ) *
          fourier (T := (1 : ℝ)) ((Equiv.addLeft m) k) α) =
        fun k : ℤ ↦ ((f₁ m : ℂ) * fourier (T := (1 : ℝ)) m α) *
          ((f₂ k : ℂ) * fourier (T := (1 : ℝ)) k α) := by
      ext k
      change (f₁ m : ℂ) * (f₂ (m + k - m) : ℂ) * fourier (T := (1 : ℝ)) (m + k) α = _
      rw [add_sub_cancel_left, fourier_add]; ring
    rw [hterm, tsum_mul_left, realFourierTransform, fourierTransform]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, realFourierTransform_eq_sum hf₁ α]

/-- Total mass of a discrete convolution: `∑' n, (f₁ * f₂)(n) = (∑' m, f₁ m) * (∑' k, f₂ k)` for
finitely supported `f₁, f₂`. -/
theorem tsum_intConv {f₁ f₂ : ℤ → ℝ} {S₁ S₂ : Finset ℤ}
    (hf₁ : ∀ m ∉ S₁, f₁ m = 0) (hf₂ : ∀ m ∉ S₂, f₂ m = 0) :
    (∑' n : ℤ, Int.intConv f₁ f₂ n) = (∑' m : ℤ, f₁ m) * (∑' k : ℤ, f₂ k) := by
  have h0 := realFourierTransform_intConv hf₁ hf₂ 0
  simp only [realFourierTransform_eval_zero, ← Complex.ofReal_mul] at h0
  exact Complex.ofReal_inj.mp h0

private lemma integral_fourier_mul_fourier_neg (m n : ℤ) :
    ∫ α : _root_.AddCircle (1 : ℝ),
      fourier (T := (1 : ℝ)) m α * fourier (T := (1 : ℝ)) (-n) α ∂_root_.AddCircle.haarAddCircle =
      if m = n then 1 else 0 := by
  have hcoeff := congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) m) n
  have hcomm : (∫ α : _root_.AddCircle (1 : ℝ),
      fourier (T := (1 : ℝ)) m α * fourier (T := (1 : ℝ)) (-n) α
        ∂_root_.AddCircle.haarAddCircle) =
      fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) m) n := by
    rw [fourierCoeff]; congr 1 with α; rw [smul_eq_mul, mul_comm]
  rw [hcomm, hcoeff, Pi.single_apply]; simp only [eq_comm]

/-- Single-mode Fourier inversion on `AddCircle (1 : ℝ)`: for finitely supported `f : ℤ → ℂ`,
`∫ α, \hat{f}(α) e(-n α) dα = f(n)`. -/
theorem integral_fourierTransform_mul_fourier_neg {f : ℤ → ℂ} {S : Finset ℤ}
    (hf : ∀ m ∉ S, f m = 0) (n : ℤ) :
    ∫ α : _root_.AddCircle (1 : ℝ),
      Int.fourierTransform f α * fourier (T := (1 : ℝ)) (-n) α
        ∂_root_.AddCircle.haarAddCircle = f n := by
  have hexp : (fun α : _root_.AddCircle (1 : ℝ) ↦
      Int.fourierTransform f α * fourier (T := (1 : ℝ)) (-n) α) =
      fun α ↦ ∑ m ∈ S, f m * (fourier (T := (1 : ℝ)) m α * fourier (T := (1 : ℝ)) (-n) α) := by
    ext α; rw [fourierTransform_eq_sum hf α, Finset.sum_mul]; congr 1 with m; ring
  rw [hexp, MeasureTheory.integral_finsetSum S fun m _ ↦
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  simp_rw [MeasureTheory.integral_const_mul, integral_fourier_mul_fourier_neg, mul_ite, mul_one,
    mul_zero]
  by_cases hn : n ∈ S <;> simp [Finset.sum_ite_eq' S n f, hn, hf]

/-- Single-mode Fourier inversion specialized to `Int.realFourierTransform`. -/
theorem integral_realFourierTransform_mul_fourier_neg {f : ℤ → ℝ} {S : Finset ℤ}
    (hf : ∀ m ∉ S, f m = 0) (n : ℤ) :
    ∫ α : _root_.AddCircle (1 : ℝ),
      Int.realFourierTransform f α * fourier (T := (1 : ℝ)) (-n) α
        ∂_root_.AddCircle.haarAddCircle = (f n : ℂ) :=
  integral_fourierTransform_mul_fourier_neg (S := S) (fun m hm ↦ by simp [hf m hm]) n

/-- Parseval's identity for finitely supported `f : ℤ → ℂ`:
`∫ α, ‖\hat{f}(α)‖^2 dα = ∑' n : ℤ, ‖f n‖^2`. -/
theorem integral_norm_fourierTransform_sq {f : ℤ → ℂ} {S : Finset ℤ}
    (hf : ∀ n ∉ S, f n = 0) :
    ∫ α : _root_.AddCircle (1 : ℝ),
      ‖Int.fourierTransform f α‖ ^ 2 ∂_root_.AddCircle.haarAddCircle = ∑' n : ℤ, ‖f n‖ ^ 2 := by
  let F : C(_root_.AddCircle (1 : ℝ), ℂ) := ⟨Int.fourierTransform f, continuous_fourierTransform hf⟩
  let FLp := ContinuousMap.toLp (E := ℂ) 2 _root_.AddCircle.haarAddCircle ℂ F
  have hparseval := tsum_sq_fourierCoeff FLp
  have hcoeff : ∀ n : ℤ, fourierCoeff FLp n = f n := by
    intro n; rw [fourierCoeff_toLp, fourierCoeff, ← integral_fourierTransform_mul_fourier_neg hf n]
    congr 1 with α; exact mul_comm (fourier (T := (1 : ℝ)) (-n) α) (Int.fourierTransform f α)
  have hint : ∫ α : _root_.AddCircle (1 : ℝ),
      ‖FLp α‖ ^ 2 ∂_root_.AddCircle.haarAddCircle =
      ∫ α : _root_.AddCircle (1 : ℝ),
        ‖Int.fourierTransform f α‖ ^ 2 ∂_root_.AddCircle.haarAddCircle := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toAEEqFun _root_.AddCircle.haarAddCircle F] with α hα
    exact congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) hα
  rw [← hint, ← hparseval]; congr 1 with n; rw [hcoeff n]

/-- Parseval's identity specialized to `Int.realFourierTransform`:
`∫ α, ‖\hat{f}(α)‖^2 dα = ∑' n : ℤ, f(n)^2` for finitely supported `f : ℤ → ℝ`. -/
theorem integral_norm_realFourierTransform_sq {f : ℤ → ℝ} {S : Finset ℤ}
    (hf : ∀ n ∉ S, f n = 0) :
    ∫ α : _root_.AddCircle (1 : ℝ),
      ‖Int.realFourierTransform f α‖ ^ 2 ∂_root_.AddCircle.haarAddCircle = ∑' n : ℤ, f n ^ 2 := by
  simp only [realFourierTransform]
  rw [integral_norm_fourierTransform_sq (S := S) (fun n hn ↦ by simp [hf n hn])]
  congr 1 with n; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma fourier_finset_sum {ι : Type*} (I : Finset ι) (m : ι → ℤ)
    (α : _root_.AddCircle (1 : ℝ)) :
    (∏ i ∈ I, fourier (T := (1 : ℝ)) (m i) α) = fourier (T := (1 : ℝ)) (∑ i ∈ I, m i) α := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j J hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, fourier_add, ih]

/-- Orthogonality relation for solutions to a single homogeneous linear equation
`c₁ x₁ + ⋯ + cₛ xₛ = 0` weighted by finitely supported functions `g₁, …, gₛ : ℤ → ℝ`. -/
theorem orthogonality_linearEq {s : ℕ} (c : Fin s → ℤ) {g : Fin s → ℤ → ℝ} {S : Finset ℤ}
    (hg : ∀ i n, n ∉ S → g i n = 0) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin s ↦ S).filter (fun x ↦ ∑ i, c i * x i = 0),
      (∏ i : Fin s, (g i (x i) : ℂ)) =
    ∫ α : _root_.AddCircle (1 : ℝ),
      (∏ i : Fin s, Int.realFourierTransform (g i) (c i • α)) ∂_root_.AddCircle.haarAddCircle := by
  have hprod : ∀ α : _root_.AddCircle (1 : ℝ),
      (∏ i : Fin s, Int.realFourierTransform (g i) (c i • α)) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ S),
        (∏ i : Fin s, (g i (x i) : ℂ)) *
          fourier (T := (1 : ℝ)) (∑ i : Fin s, c i * x i) α := by
    intro α
    have hfactor : ∀ i : Fin s, Int.realFourierTransform (g i) (c i • α) =
        ∑ y ∈ S, (g i y : ℂ) * fourier (T := (1 : ℝ)) (c i * y) α := by
      intro i; rw [realFourierTransform_eq_sum (hg i) (c i • α)]
      congr 1 with y; congr 1; simp only [fourier_apply, smul_smul, mul_comm y (c i)]
    simp_rw [hfactor]; rw [Finset.prod_univ_sum]
    congr 1 with x; rw [Finset.prod_mul_distrib, fourier_finset_sum]
  simp_rw [hprod]
  rw [MeasureTheory.integral_finsetSum _ fun x _ ↦
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)]
  have hinter : ∀ x : Fin s → ℤ,
      (∫ α : _root_.AddCircle (1 : ℝ),
        (∏ i : Fin s, (g i (x i) : ℂ)) *
          fourier (T := (1 : ℝ)) (∑ i : Fin s, c i * x i) α ∂_root_.AddCircle.haarAddCircle) =
      if ∑ i : Fin s, c i * x i = 0 then ∏ i : Fin s, (g i (x i) : ℂ) else 0 := by
    intro x; rw [MeasureTheory.integral_const_mul]
    have hmode := integral_fourier_mul_fourier_neg (∑ i : Fin s, c i * x i) 0
    simp only [neg_zero, fourier_zero, mul_one] at hmode
    rw [hmode, mul_ite, mul_one, mul_zero]
  simp_rw [hinter]; rw [Finset.sum_filter]

/-- Bridge between `Finset.linEqProdSum` (`PaperLib.Combinatorics.Additive.IntFourier`) and
`orthogonality_linearEq` on `AddCircle (1 : ℝ)`. -/
theorem linEqProdSum_eq_integral_realFourierTransform {s : ℕ} (c : Fin s → ℤ)
    {g : Fin s → ℤ → ℝ} {S : Finset ℤ} (hg : ∀ i n, n ∉ S → g i n = 0) :
    ((Finset.linEqProdSum c S g : ℝ) : ℂ) =
      ∫ α : _root_.AddCircle (1 : ℝ),
        (∏ i : Fin s, Int.realFourierTransform (g i) (c i • α))
        ∂_root_.AddCircle.haarAddCircle := by
  rw [Finset.linEqProdSum_def, Complex.ofReal_sum, ← orthogonality_linearEq c hg,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp [Complex.ofReal_prod]

/-- Orthogonality relation specialized to the indicator function `1_A` of a subset
`A ⊆ Int.intervalIcc N`. -/
theorem orthogonality_linearEq_indicator {s N : ℕ} (c : Fin s → ℤ) {A : Finset ℤ}
    (hA : A ⊆ Int.intervalIcc N) :
    ∑ x ∈ (Fintype.piFinset fun _ : Fin s ↦ Int.intervalIcc N).filter
        (fun x ↦ ∑ i, c i * x i = 0),
      (∏ i : Fin s, (if x i ∈ A then (1 : ℂ) else 0)) =
    ∫ α : _root_.AddCircle (1 : ℝ),
      (∏ i : Fin s, Int.realFourierTransform (fun n ↦ if n ∈ A then 1 else 0) (c i • α))
      ∂_root_.AddCircle.haarAddCircle := by
  have hsupp : ∀ (_ : Fin s) (n : ℤ), n ∉ Int.intervalIcc N →
      (if n ∈ A then (1 : ℝ) else 0) = 0 := by
    intro _ n hn; have hnA : n ∉ A := fun hm ↦ hn (hA hm); simp [hnA]
  simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using
    orthogonality_linearEq c (g := fun _ n ↦ if n ∈ A then 1 else 0) hsupp

/-- Bridge between `Finset.linEqSolCount` and the circle integral of the indicator Fourier
transform. -/
theorem linEqSolCount_eq_integral_realFourierTransform {s : ℕ} (c : Fin s → ℤ)
    (A : Finset ℤ) :
    ((Finset.linEqSolCount c A : ℝ) : ℂ) =
      ∫ α : _root_.AddCircle (1 : ℝ),
        (∏ i : Fin s, Int.realFourierTransform (fun n ↦ if n ∈ A then 1 else 0) (c i • α))
        ∂_root_.AddCircle.haarAddCircle := by
  rw [← orthogonality_linearEq c (g := fun _ n ↦ if n ∈ A then 1 else 0)
    (S := A) (fun _ n hn ↦ by simp [hn]), Finset.linEqSolCount_def]
  have hsum :
      ∑ x ∈ (Fintype.piFinset fun _ : Fin s ↦ A).filter (fun x ↦ ∑ i, c i * x i = 0),
        (∏ i : Fin s, ((if x i ∈ A then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      (#((Fintype.piFinset fun _ : Fin s ↦ A).filter (fun x ↦ ∑ i, c i * x i = 0)) : ℂ) := by
    trans ∑ _x ∈ (Fintype.piFinset fun _ : Fin s ↦ A).filter
        (fun x ↦ ∑ i, c i * x i = 0), (1 : ℂ)
    · refine Finset.sum_congr rfl fun x hx ↦ Finset.prod_eq_one fun i _ ↦ ?_
      have hxA : x i ∈ A := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i
      simp [hxA]
    · simp
  simpa only [Complex.ofReal_natCast] using hsum.symm

/-- Nonnegative `ℓ¹`–`L^\infty` identity `‖\hat{ν}‖_∞ = ∑' n, ν(n)` for finitely supported
nonnegative `ν : ℤ → ℝ`. -/
theorem realFourierSupNorm_eq_tsum {ν : ℤ → ℝ} {S : Finset ℤ}
    (hS : ∀ n ∉ S, ν n = 0) (hν : ∀ n, 0 ≤ ν n) :
    Int.realFourierSupNorm ν = ∑' n : ℤ, ν n := by
  apply le_antisymm
  · refine (realFourierSupNorm_le_tsum_abs (summable_of_ne_finset_zero hS)).trans_eq ?_
    congr 1 with n; exact abs_of_nonneg (hν n)
  · have h0 := norm_realFourierTransform_le_realFourierSupNorm ν 0
    rwa [realFourierTransform_eval_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg hν)] at h0

@[simp, grind =]
theorem realFourierSupNorm_intervalIndicator (N : ℕ) :
    Int.realFourierSupNorm (Int.intervalIndicator N) = (N : ℝ) := by
  rw [realFourierSupNorm_eq_tsum (fun _ ↦ intervalIndicator_of_notMem)
    (intervalIndicator_nonneg N), tsum_intervalIndicator]

/-- Zero-mode `ℓ¹` closeness from uniform Fourier closeness for finitely supported functions
`f, g : ℤ → ℝ`: `|(∑' n, g n) - (∑' n, f n)| ≤ ‖\hat{f} - \hat{g}‖_∞`. -/
theorem abs_tsum_sub_tsum_le_realFourierSupNorm {f g : ℤ → ℝ} {S₁ S₂ : Finset ℤ}
    (hf : ∀ n ∉ S₁, f n = 0) (hg : ∀ n ∉ S₂, g n = 0) :
    |(∑' n : ℤ, g n) - (∑' n : ℤ, f n)| ≤ Int.realFourierSupNorm (f - g) := by
  rw [abs_sub_comm, ← (summable_of_ne_finset_zero hf).tsum_sub (summable_of_ne_finset_zero hg)]
  have h0 := norm_realFourierTransform_le_realFourierSupNorm (f - g) 0
  rwa [realFourierTransform_eval_zero, Complex.norm_real, Real.norm_eq_abs] at h0

end Int

end Papers.arxiv_1509_09200
