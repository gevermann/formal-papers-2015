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

public import Papers.arxiv_1509_09200.Majorant
public import Papers.arxiv_1509_09200.Minimax
public import Papers.arxiv_1509_09200.WeierstrassUpper

import Papers.arxiv_1509_09200.GreenApprox
import Papers.arxiv_1509_09200.HelfgottDeRotonNaslund
import Papers.arxiv_1509_09200.LinearEqTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dual Fourier Norm and the Hahn--Banach Bounded Approximation Lemma

Finite-dimensional Fourier norm $\lVert f \rVert := \lVert \hat{f} \rVert_\infty$ on
$\mathbb{C}^N$, its dual norm $\lVert \varphi \rVert^*$, the algebra, $L^\infty$, reality,
and duality properties of $\lVert \cdot \rVert^*$, and the Hahn--Banach / minimax bounded
approximation theorem with repaired exponent $-1$, inside `namespace Papers.arxiv_1509_09200`.

## Main declarations

- `Papers.arxiv_1509_09200.toIntSeq`: embeds `Fin N → ℂ` on `Int.intervalIcc N`.
- `Papers.arxiv_1509_09200.fourierFinNorm`: uniform Fourier norm on `Fin N → ℂ`
  (`fourierFinNorm_eq_zero_iff`, `fourierFinNorm_mul_fourier`, `norm_coord_le_fourierFinNorm`,
  `convex_ball_fourierFinNorm`, `continuous_fourierFinNorm`).
- `Papers.arxiv_1509_09200.dualFourierNorm`: dual norm on `Fin N → ℂ`
  (`abs_stdInner_le_mul_dualFourierNorm`, `dualFourierNorm_mul_le`,
  `norm_apply_le_dualFourierNorm`, `dualFourierNorm_re_le`,
  `exists_dualFourierNorm_eq_one_re_stdInner`).
- `Papers.arxiv_1509_09200.hahnBanachBoundedApprox`: bounded approximation achieving
  $C (\log \theta^{-1})^{-1} N$.
- `Papers.arxiv_1509_09200.joint_witness_all_theorems`: non-degenerate intended-domain witness
  jointly satisfying all majorant hypotheses and exercising all main transference results.

## Source correspondence

Anchored to `BoundedApproximation.tex` (`arXiv:1509.09200v1`):
- Section 5 (lines 611--626): `toIntSeq`, `fourierFinNorm`, `dualFourierNorm`,
  `abs_stdInner_le_mul_dualFourierNorm` (`\eqref{eqn:DualIneq}`).
- Section 5, `\label{DualProps}` (Lemma 5.1 (i)--(iv), lines 635--703):
  `dualFourierNorm_mul_le`, `norm_apply_le_dualFourierNorm`, `dualFourierNorm_eq_zero_iff`,
  `dualFourierNorm_re_le`, `exists_dualFourierNorm_eq_one_re_stdInner`.
- Section 5, `\label{lem:BoundedApprox}` (Theorem 5.1, lines 601--606, 705--775):
  `hahnBanachBoundedApprox`.
-/

public section

namespace Papers.arxiv_1509_09200

open Filter Finset Function Metric Set Topology

/-! ### Embedding `Fin N → ℂ` as Sequences on `ℤ` -/

/-- Embeds `v : Fin N → ℂ` as an integer sequence supported on `Int.intervalIcc N = {1, …, N}`. -/
def toIntSeq {N : ℕ} (v : Fin N → ℂ) (n : ℤ) : ℂ :=
  if h : 1 ≤ n ∧ n ≤ (N : ℤ) then v ⟨(n - 1).toNat, by omega⟩ else 0

/-- Unapplied definitional equality for `toIntSeq`. -/
theorem toIntSeq_def {N : ℕ} (v : Fin N → ℂ) : toIntSeq v = fun n ↦
    if h : 1 ≤ n ∧ n ≤ (N : ℤ) then v ⟨(n - 1).toNat, by omega⟩ else 0 := by rfl

/-- Applied definitional equality for `toIntSeq`. -/
theorem toIntSeq_apply {N : ℕ} (v : Fin N → ℂ) (n : ℤ) : toIntSeq v n =
    if h : 1 ≤ n ∧ n ≤ (N : ℤ) then v ⟨(n - 1).toNat, by omega⟩ else 0 := by rfl

/-- Evaluating `toIntSeq v` at `(i : ℤ) + 1` recovers `v i`. -/
@[simp, grind =]
theorem toIntSeq_apply_add_one {N : ℕ} (v : Fin N → ℂ) (i : Fin N) :
    toIntSeq v ((i.1 : ℤ) + 1) = v i := by
  rw [toIntSeq_apply]; split_ifs with h
  exacts [congrArg v (Fin.ext (by dsimp; omega)), False.elim (h (by omega))]

/-- Evaluating `toIntSeq v` at a point `n ∈ Int.intervalIcc N`. -/
theorem toIntSeq_of_mem {N : ℕ} (v : Fin N → ℂ) {n : ℤ} (hn : n ∈ Int.intervalIcc N) :
    toIntSeq v n = v ⟨(n - 1).toNat, by have := Int.mem_intervalIcc.mp hn; omega⟩ := by
  rw [toIntSeq_apply]; split_ifs with h; exacts [rfl, absurd (Int.mem_intervalIcc.mp hn) h]

/-- `toIntSeq v` vanishes outside `Int.intervalIcc N`. -/
@[simp, grind =]
theorem toIntSeq_of_notMem {N : ℕ} (v : Fin N → ℂ) {n : ℤ} (hn : n ∉ Int.intervalIcc N) :
    toIntSeq v n = 0 := by
  rw [toIntSeq_apply]; split_ifs with h; exacts [absurd (Int.mem_intervalIcc.mpr h) hn, rfl]

/-- `toIntSeq` maps the zero vector to zero. -/
@[simp, grind =]
theorem toIntSeq_zero (N : ℕ) : toIntSeq (0 : Fin N → ℂ) = 0 := by
  ext n; rw [toIntSeq_apply]; split_ifs <;> rfl

/-- Additivity of `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_add {N : ℕ} (u v : Fin N → ℂ) : toIntSeq (u + v) = toIntSeq u + toIntSeq v := by
  ext n; simp only [toIntSeq_apply, Pi.add_apply]; split_ifs <;> simp

/-- Subtraction law for `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_sub {N : ℕ} (u v : Fin N → ℂ) : toIntSeq (u - v) = toIntSeq u - toIntSeq v := by
  ext n; simp only [toIntSeq_apply, Pi.sub_apply]; split_ifs <;> simp

/-- Complex scalar homogeneity of `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_smul {N : ℕ} (c : ℂ) (v : Fin N → ℂ) : toIntSeq (c • v) = c • toIntSeq v := by
  ext n; simp only [toIntSeq_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Real scalar homogeneity of `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_real_smul {N : ℕ} (r : ℝ) (v : Fin N → ℂ) :
    toIntSeq (r • v) = r • toIntSeq v := by
  ext n; simp only [toIntSeq_apply, Pi.smul_apply, Complex.real_smul]; split_ifs <;> simp

/-- Negation law for `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_neg {N : ℕ} (v : Fin N → ℂ) : toIntSeq (-v) = -toIntSeq v := by
  ext n; simp only [toIntSeq_apply, Pi.neg_apply]; split_ifs <;> simp

/-- Multiplicativity of `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_mul {N : ℕ} (u v : Fin N → ℂ) : toIntSeq (u * v) = toIntSeq u * toIntSeq v := by
  ext n; simp only [toIntSeq_apply, Pi.mul_apply]; split_ifs <;> simp

/-- Complex conjugation compatibility of `toIntSeq`. -/
@[simp, grind =]
theorem toIntSeq_star {N : ℕ} (v : Fin N → ℂ) : toIntSeq (star v) = star (toIntSeq v) := by
  ext n; simp only [toIntSeq_apply, Pi.star_apply]; split_ifs <;> simp

private lemma toIntSeq_summable {N : ℕ} (v : Fin N → ℂ) : Summable (toIntSeq v) :=
  summable_of_ne_finset_zero (s := Int.intervalIcc N) fun _ hn ↦ toIntSeq_of_notMem v hn

private lemma tsum_eq_sum_fin_of_support_intervalIcc {N : ℕ} {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {G : ℤ → E} (hG : ∀ n ∉ Int.intervalIcc N, G n = 0) :
    ∑' n : ℤ, G n = ∑ i : Fin N, G ((i.1 : ℤ) + 1) := by
  rw [tsum_eq_sum (s := Int.intervalIcc N) hG]; symm
  refine Finset.sum_bij (fun i _ ↦ (i.1 : ℤ) + 1) (fun i _ ↦ Int.mem_intervalIcc.mpr (by omega))
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
  have hn' := Int.mem_intervalIcc.mp hn
  exact ⟨⟨(n - 1).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma fourierTransform_toIntSeq_eq_sum {N : ℕ} (v : Fin N → ℂ)
    (α : _root_.AddCircle (1 : ℝ)) : Int.fourierTransform (toIntSeq v) α =
      ∑ i : Fin N, v i * fourier (T := (1 : ℝ)) ((i.1 : ℤ) + 1) α := by
  rw [Int.fourierTransform_def, tsum_eq_sum_fin_of_support_intervalIcc
    (fun n hn ↦ by simp [toIntSeq_of_notMem v hn])]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toIntSeq_apply_add_one]

/-- Expresses `stdInner u v` as an integer sum via `toIntSeq`. -/
theorem stdInner_eq_tsum_toIntSeq {N : ℕ} (u v : Fin N → ℂ) :
    stdInner u v = ∑' n : ℤ, toIntSeq u n * star (toIntSeq v n) := by
  rw [tsum_eq_sum_fin_of_support_intervalIcc (fun n hn ↦ by simp [toIntSeq_of_notMem u hn]),
    stdInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toIntSeq_apply_add_one, toIntSeq_apply_add_one]

/-- Pairing `v` against the constant `1` vector equals `\hat{v}(0)`. -/
theorem stdInner_eq_fourierTransform_eval_zero {N : ℕ} (v : Fin N → ℂ) :
    stdInner v (fun _ ↦ 1) = Int.fourierTransform (toIntSeq v) 0 := by
  rw [fourierTransform_toIntSeq_eq_sum, stdInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-! ### The Uniform Fourier Norm on `Fin N → ℂ` -/

/-- The uniform Fourier norm `‖\hat{v}‖_∞` on `Fin N → ℂ`. -/
noncomputable def fourierFinNorm {N : ℕ} (v : Fin N → ℂ) : ℝ :=
  Int.fourierSupNorm (toIntSeq v)

/-- Definitional equality for `fourierFinNorm`. -/
theorem fourierFinNorm_def {N : ℕ} (v : Fin N → ℂ) :
    fourierFinNorm v = Int.fourierSupNorm (toIntSeq v) := by rfl

/-- Nonnegativity of `fourierFinNorm`. -/
theorem fourierFinNorm_nonneg {N : ℕ} (v : Fin N → ℂ) : 0 ≤ fourierFinNorm v :=
  Int.fourierSupNorm_nonneg (toIntSeq v)

/-- `fourierFinNorm` vanishes at `0`. -/
@[simp, grind =]
theorem fourierFinNorm_zero (N : ℕ) : fourierFinNorm (0 : Fin N → ℂ) = 0 := by
  rw [fourierFinNorm_def, toIntSeq_zero, Int.fourierSupNorm_zero]

/-- Definiteness of `fourierFinNorm` via Parseval's identity. -/
theorem fourierFinNorm_eq_zero_iff {N : ℕ} {v : Fin N → ℂ} :
    fourierFinNorm v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, by rintro rfl; exact fourierFinNorm_zero N⟩
  have h0 : ∀ α : _root_.AddCircle (1 : ℝ), Int.fourierTransform (toIntSeq v) α = 0 := fun α ↦
    norm_eq_zero.mp (le_antisymm ((Int.fourierSupNorm_le_iff.mp hv.le) α) (norm_nonneg _))
  have hint : ∫ α : _root_.AddCircle (1 : ℝ),
      ‖Int.fourierTransform (toIntSeq v) α‖ ^ 2 ∂_root_.AddCircle.haarAddCircle = 0 := by
    simp [h0]
  rw [Int.integral_norm_fourierTransform_sq (S := Int.intervalIcc N)
      (fun _ hn ↦ toIntSeq_of_notMem v hn),
    tsum_eq_sum (s := Int.intervalIcc N) fun n hn ↦ by simp [toIntSeq_of_notMem v hn]] at hint
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ sq_nonneg ‖toIntSeq v n‖).mp hint
  ext i
  have hi := hterm ((i.1 : ℤ) + 1) (Int.mem_intervalIcc.mpr (by omega))
  rw [toIntSeq_apply_add_one] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- Triangle inequality for `fourierFinNorm`. -/
theorem fourierFinNorm_add_le {N : ℕ} (u v : Fin N → ℂ) :
    fourierFinNorm (u + v) ≤ fourierFinNorm u + fourierFinNorm v := by
  rw [fourierFinNorm_def, fourierFinNorm_def, fourierFinNorm_def, toIntSeq_add]
  exact Int.fourierSupNorm_add_le (toIntSeq_summable u) (toIntSeq_summable v)

/-- Subtraction triangle inequality for `fourierFinNorm`. -/
theorem fourierFinNorm_sub_le {N : ℕ} (u v : Fin N → ℂ) :
    fourierFinNorm (u - v) ≤ fourierFinNorm u + fourierFinNorm v := by
  rw [fourierFinNorm_def, fourierFinNorm_def, fourierFinNorm_def, toIntSeq_sub]
  exact Int.fourierSupNorm_sub_le (toIntSeq_summable u) (toIntSeq_summable v)

/-- Complex scalar homogeneity of `fourierFinNorm`. -/
theorem fourierFinNorm_smul {N : ℕ} (c : ℂ) (v : Fin N → ℂ) :
    fourierFinNorm (c • v) = ‖c‖ * fourierFinNorm v := by
  rw [fourierFinNorm_def, fourierFinNorm_def, toIntSeq_smul, Int.fourierSupNorm_smul]

/-- Real scalar homogeneity of `fourierFinNorm`. -/
theorem fourierFinNorm_real_smul {N : ℕ} (r : ℝ) (v : Fin N → ℂ) :
    fourierFinNorm (r • v) = |r| * fourierFinNorm v := by
  rw [show (r • v : Fin N → ℂ) = (r : ℂ) • v from by ext i; simp [Complex.real_smul],
    fourierFinNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Negation invariance of `fourierFinNorm`. -/
@[simp, grind =]
theorem fourierFinNorm_neg {N : ℕ} (v : Fin N → ℂ) : fourierFinNorm (-v) = fourierFinNorm v := by
  rw [fourierFinNorm_def, fourierFinNorm_def, toIntSeq_neg, Int.fourierSupNorm_neg]

/-- Complex conjugation invariance of `fourierFinNorm`. -/
theorem fourierFinNorm_conj {N : ℕ} (v : Fin N → ℂ) :
    fourierFinNorm (star v) = fourierFinNorm v := by
  rw [fourierFinNorm_def, fourierFinNorm_def, toIntSeq_star]
  exact Int.fourierSupNorm_conj (toIntSeq v)

/-- Frequency phase-shift invariance of `fourierFinNorm`. -/
theorem fourierFinNorm_mul_fourier {N : ℕ} (v : Fin N → ℂ) (α : _root_.AddCircle (1 : ℝ)) :
    fourierFinNorm (fun i ↦ v i * fourier (T := (1 : ℝ)) ((i.1 : ℤ) + 1) α) =
      fourierFinNorm v := by
  let v' : Fin N → ℂ := fun i ↦ v i * fourier (T := (1 : ℝ)) ((i.1 : ℤ) + 1) α
  have hshift : ∀ β : _root_.AddCircle (1 : ℝ), Int.fourierTransform (toIntSeq v') β =
      Int.fourierTransform (toIntSeq v) (α + β) := fun β ↦ by
    rw [fourierTransform_toIntSeq_eq_sum, fourierTransform_toIntSeq_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [AddCircle.fourier_map_add, mul_assoc]
  rw [fourierFinNorm_def, fourierFinNorm_def]
  refine le_antisymm (Int.fourierSupNorm_le_iff.mpr fun β ↦ ?_)
    (Int.fourierSupNorm_le_iff.mpr fun γ ↦ ?_)
  · rw [hshift β]; exact Int.norm_fourierTransform_le_fourierSupNorm _ _
  · have hγ := Int.norm_fourierTransform_le_fourierSupNorm (toIntSeq v') (γ - α)
    rwa [hshift (γ - α), add_sub_cancel] at hγ

/-- Coordinatewise `ℓ^\infty` domination by `fourierFinNorm` via Fourier inversion. -/
theorem norm_coord_le_fourierFinNorm {N : ℕ} (v : Fin N → ℂ) (i : Fin N) :
    ‖v i‖ ≤ fourierFinNorm v := by
  have hinv := Int.integral_fourierTransform_mul_fourier_neg (S := Int.intervalIcc N)
    (fun _ hn ↦ toIntSeq_of_notMem v hn) ((i.1 : ℤ) + 1)
  rw [toIntSeq_apply_add_one] at hinv
  have hint : MeasureTheory.Integrable (fun α : _root_.AddCircle (1 : ℝ) ↦
      ‖Int.fourierTransform (toIntSeq v) α *
        fourier (T := (1 : ℝ)) (-((i.1 : ℤ) + 1)) α‖) _root_.AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (((Int.continuous_fourierTransform (S := Int.intervalIcc N)
        (fun _ hn ↦ toIntSeq_of_notMem v hn)).mul (by fun_prop)).norm) (.of_compactSpace _)
  rw [← hinv]
  calc ‖∫ α : _root_.AddCircle (1 : ℝ), Int.fourierTransform (toIntSeq v) α *
        fourier (T := (1 : ℝ)) (-((i.1 : ℤ) + 1)) α ∂_root_.AddCircle.haarAddCircle‖
    _ ≤ ∫ α : _root_.AddCircle (1 : ℝ), ‖Int.fourierTransform (toIntSeq v) α *
          fourier (T := (1 : ℝ)) (-((i.1 : ℤ) + 1)) α‖ ∂_root_.AddCircle.haarAddCircle :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _α : _root_.AddCircle (1 : ℝ), fourierFinNorm v ∂_root_.AddCircle.haarAddCircle :=
        MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) fun α ↦ by
          rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
          exact Int.norm_fourierTransform_le_fourierSupNorm _ _
    _ = fourierFinNorm v := by simp

private lemma fourierFinNorm_le_nat_mul_norm {N : ℕ} (v : Fin N → ℂ) :
    fourierFinNorm v ≤ (N : ℝ) * ‖v‖ := by
  rw [fourierFinNorm_def]
  refine (Int.fourierSupNorm_le_tsum_norm (toIntSeq_summable v)).trans ?_
  rw [tsum_eq_sum_fin_of_support_intervalIcc (fun n hn ↦ by simp [toIntSeq_of_notMem v hn])]
  refine (Finset.sum_le_sum (g := fun _ : Fin N ↦ ‖v‖) fun i _ ↦ ?_).trans_eq (by simp)
  rw [toIntSeq_apply_add_one]; exact norm_le_pi_norm v i

/-- Every sublevel ball `{v | fourierFinNorm v ≤ r}` is convex over `ℝ`. -/
theorem convex_ball_fourierFinNorm (N : ℕ) (r : ℝ) :
    Convex ℝ {v : Fin N → ℂ | fourierFinNorm v ≤ r} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hu hv ⊢
  refine (fourierFinNorm_add_le _ _).trans ?_
  rw [fourierFinNorm_real_smul, fourierFinNorm_real_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc a * fourierFinNorm u + b * fourierFinNorm v ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Continuity of `fourierFinNorm` on `Fin N → ℂ`. -/
theorem continuous_fourierFinNorm (N : ℕ) : Continuous (fourierFinNorm : (Fin N → ℂ) → ℝ) := by
  rw [Metric.continuous_iff]
  refine fun u ε hε ↦ ⟨ε / ((N : ℝ) + 1), by positivity, fun v hv ↦ ?_⟩
  have h1 : fourierFinNorm v ≤ fourierFinNorm u + fourierFinNorm (v - u) := by
    simpa using fourierFinNorm_add_le u (v - u)
  have h2 : fourierFinNorm u ≤ fourierFinNorm v + fourierFinNorm (v - u) := by
    simpa [← fourierFinNorm_neg (v - u)] using fourierFinNorm_add_le v (u - v)
  rw [Real.dist_eq]
  refine (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans_lt ?_
  refine (fourierFinNorm_le_nat_mul_norm (v - u)).trans_lt ?_
  rw [← dist_eq_norm]
  have hmul : ((N : ℝ) + 1) * dist v u < ((N : ℝ) + 1) * (ε / ((N : ℝ) + 1)) :=
    mul_lt_mul_of_pos_left hv (by positivity)
  rw [mul_div_cancel₀ ε (by positivity)] at hmul
  nlinarith [dist_nonneg (x := v) (y := u)]

/-! ### The Dual Fourier Norm and Lemma on Dual Properties -/

/-- Dual norm `‖φ‖* := sup {‖⟨f, φ⟩‖ : ‖\hat{f}‖_∞ ≤ 1}` on `Fin N → ℂ`. -/
noncomputable def dualFourierNorm {N : ℕ} (φ : Fin N → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ f : Fin N → ℂ, fourierFinNorm f ≤ 1 ∧ r = ‖stdInner f φ‖}

/-- Definitional equality for `dualFourierNorm`. -/
theorem dualFourierNorm_def {N : ℕ} (φ : Fin N → ℂ) : dualFourierNorm φ =
    sSup {r : ℝ | ∃ f : Fin N → ℂ, fourierFinNorm f ≤ 1 ∧ r = ‖stdInner f φ‖} := by rfl

private lemma dualFourierNorm_set_bddAbove {N : ℕ} (φ : Fin N → ℂ) :
    BddAbove {r : ℝ | ∃ f : Fin N → ℂ, fourierFinNorm f ≤ 1 ∧ r = ‖stdInner f φ‖} := by
  refine ⟨∑ i : Fin N, ‖φ i‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [stdInner_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_coord_le_fourierFinNorm f i).trans hf)

/-- Nonnegativity of `dualFourierNorm`. -/
theorem dualFourierNorm_nonneg {N : ℕ} (φ : Fin N → ℂ) : 0 ≤ dualFourierNorm φ := by
  rw [dualFourierNorm_def]
  exact le_csSup (dualFourierNorm_set_bddAbove φ) ⟨0, by simp, by simp⟩

/-- Least-upper-bound characterization of `dualFourierNorm`. -/
theorem dualFourierNorm_le_iff {N : ℕ} {φ : Fin N → ℂ} {M : ℝ} :
    dualFourierNorm φ ≤ M ↔ ∀ f : Fin N → ℂ, fourierFinNorm f ≤ 1 → ‖stdInner f φ‖ ≤ M := by
  rw [dualFourierNorm_def]
  exact ⟨fun h f hf ↦ (le_csSup (dualFourierNorm_set_bddAbove φ) ⟨f, hf, rfl⟩).trans h,
    fun h ↦ csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨f, hf, hr⟩ ↦ hr ▸ h f hf⟩

/-- Dual pairing inequality `|⟨f, φ⟩| ≤ ‖f‖ ‖φ‖*`. -/
theorem abs_stdInner_le_mul_dualFourierNorm {N : ℕ} (f φ : Fin N → ℂ) :
    ‖stdInner f φ‖ ≤ fourierFinNorm f * dualFourierNorm φ := by
  rcases eq_or_ne (fourierFinNorm f) 0 with hf0 | hfnz
  · simp [fourierFinNorm_eq_zero_iff.mp hf0]
  · have hfpos : 0 < fourierFinNorm f := lt_of_le_of_ne (fourierFinNorm_nonneg f) hfnz.symm
    have hnorm1 : fourierFinNorm ((fourierFinNorm f : ℂ)⁻¹ • f) ≤ 1 := by
      rw [fourierFinNorm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hfpos, inv_mul_cancel₀ hfpos.ne']
    have hle := dualFourierNorm_le_iff.mp (le_refl (dualFourierNorm φ)) _ hnorm1
    rw [stdInner_smul_left, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hfpos] at hle
    exact (inv_mul_le_iff₀ hfpos).mp hle

/-- `dualFourierNorm` vanishes at `0`. -/
@[simp, grind =]
theorem dualFourierNorm_zero (N : ℕ) : dualFourierNorm (0 : Fin N → ℂ) = 0 :=
  le_antisymm (dualFourierNorm_le_iff.mpr fun _ _ ↦ by simp) (dualFourierNorm_nonneg _)

/-- Triangle inequality for `dualFourierNorm`. -/
theorem dualFourierNorm_add_le {N : ℕ} (φ₁ φ₂ : Fin N → ℂ) :
    dualFourierNorm (φ₁ + φ₂) ≤ dualFourierNorm φ₁ + dualFourierNorm φ₂ :=
  dualFourierNorm_le_iff.mpr fun f hf ↦ by
    rw [stdInner_add_right]
    exact (norm_add_le _ _).trans
      (add_le_add (dualFourierNorm_le_iff.mp le_rfl f hf) (dualFourierNorm_le_iff.mp le_rfl f hf))

/-- Complex scalar homogeneity of `dualFourierNorm`. -/
theorem dualFourierNorm_smul {N : ℕ} (c : ℂ) (φ : Fin N → ℂ) :
    dualFourierNorm (c • φ) = ‖c‖ * dualFourierNorm φ := by
  have hle : ∀ (d : ℂ) (ψ : Fin N → ℂ), dualFourierNorm (d • ψ) ≤ ‖d‖ * dualFourierNorm ψ :=
    fun d ψ ↦ dualFourierNorm_le_iff.mpr fun f hf ↦ by
      rw [stdInner_smul_right, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (dualFourierNorm_le_iff.mp le_rfl f hf) (norm_nonneg d)
  refine le_antisymm (hle c φ) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · calc ‖c‖ * dualFourierNorm φ = ‖c‖ * dualFourierNorm (c⁻¹ • (c • φ)) := by
          rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * dualFourierNorm (c • φ)) :=
          mul_le_mul_of_nonneg_left (hle c⁻¹ (c • φ)) (norm_nonneg c)
      _ = dualFourierNorm (c • φ) := by
          rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)]

/-- Real scalar homogeneity of `dualFourierNorm`. -/
theorem dualFourierNorm_real_smul {N : ℕ} (r : ℝ) (φ : Fin N → ℂ) :
    dualFourierNorm (r • φ) = |r| * dualFourierNorm φ := by
  rw [show (r • φ : Fin N → ℂ) = (r : ℂ) • φ from by ext i; simp [Complex.real_smul],
    dualFourierNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Negation invariance of `dualFourierNorm`. -/
@[simp, grind =]
theorem dualFourierNorm_neg {N : ℕ} (φ : Fin N → ℂ) :
    dualFourierNorm (-φ) = dualFourierNorm φ := by
  rw [show -φ = (-1 : ℂ) • φ by simp, dualFourierNorm_smul, norm_neg, norm_one, one_mul]

/-- Complex conjugation invariance of `dualFourierNorm`. -/
theorem dualFourierNorm_conj {N : ℕ} (φ : Fin N → ℂ) :
    dualFourierNorm (star φ) = dualFourierNorm φ := by
  refine le_antisymm (dualFourierNorm_le_iff.mpr fun f hf ↦ ?_)
    (dualFourierNorm_le_iff.mpr fun f hf ↦ ?_)
  · rw [show stdInner f (star φ) = star (stdInner (star f) φ) from by
      rw [← stdInner_conj_conj (star f) φ, star_star], norm_star]
    exact dualFourierNorm_le_iff.mp le_rfl (star f) (by rwa [fourierFinNorm_conj])
  · rw [show stdInner f φ = star (stdInner (star f) (star φ)) from by
      rw [stdInner_conj_conj, star_star], norm_star]
    exact dualFourierNorm_le_iff.mp le_rfl (star f) (by rwa [fourierFinNorm_conj])

/-- The constant vector `1` has dual Fourier norm at most `1`. -/
theorem dualFourierNorm_one_le_one (N : ℕ) :
    dualFourierNorm (fun _ : Fin N ↦ (1 : ℂ)) ≤ 1 :=
  dualFourierNorm_le_iff.mpr fun f hf ↦ by
    rw [stdInner_eq_fourierTransform_eval_zero]
    exact (Int.norm_fourierTransform_le_fourierSupNorm (toIntSeq f) 0).trans hf

/-- Submultiplicativity (algebra property) of `dualFourierNorm`. -/
theorem dualFourierNorm_mul_le {N : ℕ} (φ₁ φ₂ : Fin N → ℂ) :
    dualFourierNorm (φ₁ * φ₂) ≤ dualFourierNorm φ₁ * dualFourierNorm φ₂ := by
  refine dualFourierNorm_le_iff.mpr fun f hf ↦ ?_
  rw [stdInner_mul_right]
  refine (abs_stdInner_le_mul_dualFourierNorm (f * star φ₁) φ₂).trans
    (mul_le_mul_of_nonneg_right ?_ (dualFourierNorm_nonneg φ₂))
  rw [fourierFinNorm_def, Int.fourierSupNorm_le_iff]; intro α
  have heq : Int.fourierTransform (toIntSeq (f * star φ₁)) α =
      stdInner (fun i ↦ f i * fourier (T := (1 : ℝ)) ((i.1 : ℤ) + 1) α) φ₁ := by
    rw [fourierTransform_toIntSeq_eq_sum, stdInner_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.mul_apply, Pi.star_apply]; ring
  rw [heq]
  refine (abs_stdInner_le_mul_dualFourierNorm _ φ₁).trans ?_
  rw [fourierFinNorm_mul_fourier]
  exact mul_le_of_le_one_left (dualFourierNorm_nonneg φ₁) hf

/-- Coordinatewise `ℓ^\infty` domination by `dualFourierNorm`. -/
theorem norm_apply_le_dualFourierNorm {N : ℕ} (φ : Fin N → ℂ) (i : Fin N) :
    ‖φ i‖ ≤ dualFourierNorm φ := by
  let e : Fin N → ℂ := Pi.single i 1
  have he : ∀ j : Fin N, e j = if j = i then 1 else 0 := fun j ↦ by simp [e, Pi.single_apply]
  have hsingle : fourierFinNorm e ≤ 1 := by
    rw [fourierFinNorm_def, Int.fourierSupNorm_le_iff]; intro α
    rw [fourierTransform_toIntSeq_eq_sum, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [he j, hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi), he]
    simp [fourier_apply, Circle.norm_coe]
  have hinner : stdInner e φ = star (φ i) := by
    rw [stdInner_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [he j, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), he]; simp
  have hle := dualFourierNorm_le_iff.mp (le_refl (dualFourierNorm φ)) e hsingle
  rwa [hinner, norm_star] at hle

/-- Definiteness of `dualFourierNorm`. -/
theorem dualFourierNorm_eq_zero_iff {N : ℕ} {φ : Fin N → ℂ} :
    dualFourierNorm φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ funext fun i ↦ norm_le_zero_iff.mp (h ▸ norm_apply_le_dualFourierNorm φ i),
   by rintro rfl; exact dualFourierNorm_zero N⟩

/-- Taking real parts coordinatewise does not increase `dualFourierNorm`. -/
theorem dualFourierNorm_re_le {N : ℕ} (φ : Fin N → ℂ) :
    dualFourierNorm (fun i ↦ ((φ i).re : ℂ)) ≤ dualFourierNorm φ := by
  have hre : (fun i ↦ ((φ i).re : ℂ)) = (1 / 2 : ℂ) • (φ + star φ) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.star_apply, Complex.star_def,
      Complex.add_conj]; push_cast; ring
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hre, dualFourierNorm_smul, hhalf]
  linarith [(dualFourierNorm_add_le φ (star φ)).trans (by rw [dualFourierNorm_conj])]

/-- Norming duality for `fourierFinNorm` and `dualFourierNorm` on `Fin N → ℂ` for `1 ≤ N`. -/
theorem exists_dualFourierNorm_eq_one_re_stdInner {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℂ) :
    ∃ φ : Fin N → ℂ, dualFourierNorm φ = 1 ∧ fourierFinNorm f = (stdInner f φ).re := by
  rcases eq_or_ne f 0 with rfl | hf
  · refine ⟨Pi.single ⟨0, hN⟩ (1 : ℂ), le_antisymm ?_ ?_, by simp⟩
    · rw [dualFourierNorm_le_iff]; intro g hg
      have hinner : stdInner g (Pi.single ⟨0, hN⟩ (1 : ℂ)) = g ⟨0, hN⟩ := by
        rw [stdInner_def, Finset.sum_eq_single ⟨0, hN⟩ (fun _ _ hj ↦ by simp [hj])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]; simp
      exact hinner ▸ (norm_coord_le_fourierFinNorm g ⟨0, hN⟩).trans hg
    · simpa using norm_apply_le_dualFourierNorm (Pi.single ⟨0, hN⟩ (1 : ℂ)) ⟨0, hN⟩
  · have hfpos : 0 < fourierFinNorm f :=
      lt_of_le_of_ne (fourierFinNorm_nonneg f) (Ne.symm (mt fourierFinNorm_eq_zero_iff.mp hf))
    let C : Set (Fin N → ℂ) := {g : Fin N → ℂ | fourierFinNorm g ≤ fourierFinNorm f}
    have hC_closed : IsClosed C := isClosed_le (continuous_fourierFinNorm N) continuous_const
    have hf_notInt : f ∉ interior C := fun hmem ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
      let δ : ℝ := ε / (2 * (‖f‖ + 1))
      have hδ_pos : 0 < δ := by positivity
      have hg_dist : dist ((1 + δ) • f) f < ε := by
        rw [dist_eq_norm, show (1 + δ) • f - f = δ • f by ext i; simp [add_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg f]
      have hgt : fourierFinNorm f < fourierFinNorm ((1 + δ) • f) := by
        rw [fourierFinNorm_real_smul, abs_of_pos (by linarith)]; nlinarith
      exact not_lt_of_ge (hball hg_dist) hgt
    obtain ⟨φ, hφ_ne, hφ_le⟩ := exists_supporting_hyperplane_complex hN
      (convex_ball_fourierFinNorm N (fourierFinNorm f)) hf_notInt
    rw [hC_closed.closure_eq] at hφ_le
    have hφ_dual_pos : 0 < dualFourierNorm φ := lt_of_le_of_ne (dualFourierNorm_nonneg φ)
      (Ne.symm (mt dualFourierNorm_eq_zero_iff.mp hφ_ne))
    have hbound : ∀ g : Fin N → ℂ, fourierFinNorm g ≤ fourierFinNorm f →
        ‖stdInner g φ‖ ≤ (stdInner f φ).re := fun g hg ↦ by
      set z : ℂ := stdInner g φ
      rcases eq_or_ne z 0 with hz0 | hznz
      · rw [hz0, norm_zero]
        simpa using hφ_le 0 (show (0 : Fin N → ℂ) ∈ C by simp [C, fourierFinNorm_nonneg])
      · let θ : ℂ := (‖z‖ : ℂ) / z
        have hθ_norm : ‖θ‖ = 1 := by
          dsimp [θ]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hznz)]
        have hre : (stdInner (θ • g) φ).re = ‖z‖ := by
          rw [stdInner_smul_left, show θ * stdInner g φ = (‖z‖ : ℂ) from div_mul_cancel₀ _ hznz,
            Complex.ofReal_re]
        exact hre ▸ hφ_le (θ • g) (by
          change fourierFinNorm (θ • g) ≤ fourierFinNorm f
          rw [fourierFinNorm_smul, hθ_norm, one_mul]; exact hg)
    have hdual_le : fourierFinNorm f * dualFourierNorm φ ≤ (stdInner f φ).re := by
      rw [← le_div_iff₀' hfpos, dualFourierNorm_le_iff]; intro g hg; rw [le_div_iff₀' hfpos]
      have hres := hbound ((fourierFinNorm f : ℝ) • g) (by
        rw [fourierFinNorm_real_smul, abs_of_pos hfpos]; exact mul_le_of_le_one_right hfpos.le hg)
      rwa [stdInner_real_smul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hfpos] at hres
    let φ₀ : Fin N → ℂ := (dualFourierNorm φ)⁻¹ • φ
    have hφ₀_norm : dualFourierNorm φ₀ = 1 := by
      dsimp [φ₀]; rw [dualFourierNorm_real_smul, abs_of_pos (inv_pos.mpr hφ_dual_pos),
        inv_mul_cancel₀ hφ_dual_pos.ne']
    refine ⟨φ₀, hφ₀_norm, le_antisymm ?_ ?_⟩
    · rw [show stdInner f φ₀ = ((dualFourierNorm φ)⁻¹ : ℝ) * stdInner f φ from by
          dsimp [φ₀]; rw [stdInner_real_smul_right], Complex.re_ofReal_mul]
      calc fourierFinNorm f = (dualFourierNorm φ)⁻¹ * (fourierFinNorm f * dualFourierNorm φ) := by
            rw [mul_left_comm, inv_mul_cancel₀ hφ_dual_pos.ne', mul_one]
        _ ≤ (dualFourierNorm φ)⁻¹ * (stdInner f φ).re :=
            mul_le_mul_of_nonneg_left hdual_le (inv_pos.mpr hφ_dual_pos).le
    · exact (Complex.re_le_norm _).trans ((abs_stdInner_le_mul_dualFourierNorm f φ₀).trans
        (by rw [hφ₀_norm, mul_one]))

/-! ### Hahn--Banach / Minimax Bounded Approximation Theorem -/

private lemma dualFourierNorm_pow_le_one {N : ℕ} {ψ : Fin N → ℂ} (hψ : dualFourierNorm ψ ≤ 1)
    (k : ℕ) : dualFourierNorm (ψ ^ k) ≤ 1 := by
  induction k with
  | zero => rw [pow_zero]; exact dualFourierNorm_one_le_one N
  | succ k ih =>
    rw [pow_succ]
    exact (dualFourierNorm_mul_le _ _).trans
      ((mul_le_mul ih hψ (dualFourierNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma dualFourierNorm_finset_sum_le {N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Fin N → ℂ) :
    dualFourierNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dualFourierNorm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dualFourierNorm_add_le _ _).trans (by gcongr)

private lemma dualFourierNorm_polyEval_le {N : ℕ} (P : Polynomial ℝ) {ψ : Fin N → ℝ}
    (hψ : dualFourierNorm (fun i ↦ (ψ i : ℂ)) ≤ 1) :
    dualFourierNorm (fun i ↦ ((P.eval (ψ i) : ℝ) : ℂ)) ≤ l1CoeffNorm P := by
  have heq : (fun i : Fin N ↦ ((P.eval (ψ i) : ℝ) : ℂ)) =
      ∑ k ∈ P.support, (P.coeff k : ℂ) • (fun i ↦ (ψ i : ℂ)) ^ k := by
    ext i; rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Complex.ofReal_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [heq, l1CoeffNorm_def]
  refine (dualFourierNorm_finset_sum_le P.support _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [dualFourierNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (dualFourierNorm_pow_le_one hψ k)

private lemma isCompact_dualFourierNorm_ball (N : ℕ) :
    IsCompact {φ : Fin N → ℂ | dualFourierNorm φ ≤ 1} := by
  have hB_closed : IsClosed {φ : Fin N → ℂ | dualFourierNorm φ ≤ 1} := by
    have heq : {φ : Fin N → ℂ | dualFourierNorm φ ≤ 1} =
        ⋂ f : {f : Fin N → ℂ // fourierFinNorm f ≤ 1},
          {φ : Fin N → ℂ | ‖stdInner f.1 φ‖ ≤ 1} := by
      ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, dualFourierNorm_le_iff]
    rw [heq]
    refine isClosed_iInter fun f ↦ isClosed_le ?_ continuous_const
    exact (show Continuous (fun φ : Fin N → ℂ ↦ stdInner f.1 φ) from by
      simp only [stdInner_def]; fun_prop).norm
  have hK₁ : IsCompact ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  refine (isCompact_univ_pi fun _ : Fin N ↦ hK₁).of_isClosed_subset hB_closed fun φ hφ i _ ↦ ?_
  have hni : ‖φ i‖ ≤ 1 := (norm_apply_le_dualFourierNorm φ i).trans hφ
  exact ⟨((φ i).re, (φ i).im),
    ⟨abs_le.mp ((Complex.abs_re_le_norm _).trans hni),
     abs_le.mp ((Complex.abs_im_le_norm _).trans hni)⟩, Complex.re_add_im (φ i)⟩

private lemma mem_convexHull_diff_bounds {N : ℕ} (f_fin : Fin N → ℂ) {a : Fin N → ℂ}
    (ha : a ∈ convexHull ℝ ((Finset.univ.powerset.image (fun T : Finset (Fin N) ↦
      fun i : Fin N ↦ (if i ∈ T then (1 : ℂ) else 0) - f_fin i) : Finset (Fin N → ℂ)) :
      Set (Fin N → ℂ))) :
    ∃ g : Fin N → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ a = fun i ↦ (g i : ℂ) - f_fin i := by
  let G : Set (Fin N → ℂ) :=
    {v | ∃ g : Fin N → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧ v = fun i ↦ (g i : ℂ) - f_fin i}
  have hG_conv : Convex ℝ G := by
    rintro x ⟨g₁, hg₁, rfl⟩ y ⟨g₂, hg₂, rfl⟩ r s hr hs hrs
    refine ⟨fun i ↦ r * g₁ i + s * g₂ i, fun i ↦
      ⟨by nlinarith [(hg₁ i).1, (hg₂ i).1], by nlinarith [(hg₁ i).2, (hg₂ i).2]⟩, ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_add,
      Complex.ofReal_mul]
    have hrsC : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
    linear_combination -f_fin i * hrsC
  refine convexHull_min (fun v hv ↦ ?_) hG_conv ha
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_powerset] at hv
  obtain ⟨T, _, rfl⟩ := hv
  exact ⟨fun i ↦ if i ∈ T then 1 else 0, fun i ↦ by dsimp; split_ifs <;> norm_num,
    by ext i; dsimp; split_ifs <;> simp⟩

private lemma fourierFinNorm_ofReal_eq {N : ℕ} {h : ℤ → ℝ}
    (hh : ∀ n ∉ Int.intervalIcc N, h n = 0) :
    fourierFinNorm (fun i : Fin N ↦ (h ((i.1 : ℤ) + 1) : ℂ)) = Int.realFourierSupNorm h := by
  rw [fourierFinNorm_def, Int.realFourierSupNorm_def]
  congr 1; ext n; rw [toIntSeq_apply]; split_ifs with hm
  · congr 2; dsimp; omega
  · symm; simp [hh n fun hmem ↦ hm (Int.mem_intervalIcc.mp hmem)]

/-- **Hahn--Banach / minimax bounded approximation theorem** (repaired exponent `-1`): if `ν` is a
quantitative majorant on `[N]` (`1 ≤ N`) with Fourier decay of level `θ ∈ (0, 1)` and `0 ≤ f ≤ ν`,
then there exists `0 ≤ g ≤ 1_{[N]}` satisfying
`‖\hat{f} - \hat{g}‖_∞ ≤ C (log θ⁻¹)⁻¹ N`. -/
theorem hahnBanachBoundedApprox :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {ν : ℤ → ℝ}, Int.IsMajorant N ν →
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) 1 → Int.HasFourierDecay N ν θ →
      ∀ {f : ℤ → ℝ}, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ ν n) →
      ∃ g : ℤ → ℝ, (∀ n, 0 ≤ g n) ∧ (∀ n, g n ≤ Int.intervalIndicator N n) ∧
        Int.realFourierSupNorm (f - g) ≤ C * (Real.log θ⁻¹)⁻¹ * (N : ℝ) := by
  obtain ⟨C_W, hC_W_pos, happrox⟩ := exists_posPart_approx
  refine ⟨6 * C_W + 4, by linarith, ?_⟩
  let C : ℝ := 6 * C_W + 4
  intro N hN ν hν θ ⟨hθ0, hθ1⟩ hdecay f hf0 hfν
  have hν_summable : Summable ν := hν.summable
  obtain ⟨hν_nonneg, hν_supp, _, hν_up⟩ := Int.isMajorant_iff.mp hν
  have hlog_pos : 0 < Real.log θ⁻¹ := Real.log_pos ((one_lt_inv₀ hθ0).mpr hθ1)
  have hf_supp : ∀ n ∉ Int.intervalIcc N, f n = 0 := fun n hn ↦
    le_antisymm ((hfν n).trans (hν_supp n hn).le) (hf0 n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hregime : Real.log θ⁻¹ ≤ C / 2
  · refine ⟨0, fun _ ↦ le_rfl, fun n ↦ Int.intervalIndicator_nonneg N n, ?_⟩
    rw [sub_zero, Int.realFourierSupNorm_eq_tsum hf_supp hf0]
    have htsum_f : ∑' n : ℤ, f n ≤ 2 * (N : ℝ) :=
      ((summable_of_ne_finset_zero hf_supp).tsum_le_tsum hfν hν_summable).trans hν_up
    exact htsum_f.trans (mul_le_mul_of_nonneg_right
      ((le_mul_inv_iff₀ hlog_pos).mpr (by linarith)) hN_pos.le)
  · push Not at hregime
    let ε : ℝ := C * (Real.log θ⁻¹)⁻¹
    have hC_pos : 0 < C := by dsimp [C]; linarith
    have hε_pos : 0 < ε := mul_pos hC_pos (inv_pos.mpr hlog_pos)
    have hε_lt_two : ε < 2 := by dsimp [ε]; rw [mul_inv_lt_iff₀ hlog_pos]; linarith
    by_contra! hcontra
    let f_fin : Fin N → ℂ := fun i ↦ (f ((i.1 : ℤ) + 1) : ℂ)
    let S_A : Finset (Fin N → ℂ) := Finset.univ.powerset.image
      (fun T : Finset (Fin N) ↦ fun i : Fin N ↦ (if i ∈ T then (1 : ℂ) else 0) - f_fin i)
    let A : Set (Fin N → ℂ) := convexHull ℝ (S_A : Set (Fin N → ℂ))
    let B : Set (Fin N → ℂ) := {φ : Fin N → ℂ | dualFourierNorm φ ≤ 1}
    have hA_ne : A.Nonempty := ⟨_, subset_convexHull ℝ (S_A : Set (Fin N → ℂ))
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (by simp), rfl⟩))⟩
    have hB_conv : Convex ℝ B := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ by
      simp only [B, Set.mem_ofPred_eq] at hφ₁ hφ₂ ⊢
      refine (dualFourierNorm_add_le _ _).trans ?_
      rw [dualFourierNorm_real_smul, dualFourierNorm_real_smul,
        abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith
    obtain ⟨a₀, ha₀A, φ₀, hφ₀B, hminimax⟩ := exists_re_stdInner_le_of_convexHull
      hA_ne ⟨0, by simp⟩ (S_A.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
      (isCompact_dualFourierNorm_ball N) (convex_convexHull ℝ _) hB_conv (Or.inl ⟨S_A, rfl⟩)
    obtain ⟨g₀_fin, hg₀_bounds, ha₀_eq⟩ := mem_convexHull_diff_bounds f_fin ha₀A
    let g₀ : ℤ → ℝ := fun n ↦
      if h : 1 ≤ n ∧ n ≤ (N : ℤ) then g₀_fin ⟨(n - 1).toNat, by omega⟩ else 0
    have hg₀0 : ∀ n, 0 ≤ g₀ n := fun n ↦ by
      dsimp [g₀]; split_ifs; exacts [(hg₀_bounds _).1, le_rfl]
    have hg₀1 : ∀ n, g₀ n ≤ Int.intervalIndicator N n := fun n ↦ by
      dsimp [g₀]; split_ifs with h
      · rw [Int.intervalIndicator_of_mem (Int.mem_intervalIcc.mpr h)]; exact (hg₀_bounds _).2
      · rw [Int.intervalIndicator_of_notMem fun hm ↦ h (Int.mem_intervalIcc.mp hm)]
    have hg₀_supp : ∀ n ∉ Int.intervalIcc N, g₀ n = 0 := fun n hn ↦ by
      dsimp [g₀]; split_ifs with h; exacts [absurd (Int.mem_intervalIcc.mpr h) hn, rfl]
    have hna₀_norm : ε * (N : ℝ) < fourierFinNorm (-a₀) := by
      have heq_neg : (-a₀ : Fin N → ℂ) =
          fun i : Fin N ↦ (((f - g₀) ((i.1 : ℤ) + 1) : ℝ) : ℂ) := by
        ext i; simp only [Pi.neg_apply, ha₀_eq, neg_sub, f_fin, Pi.sub_apply]
        have hg_val : g₀ ((i.1 : ℤ) + 1) = g₀_fin i := by
          dsimp [g₀]; split_ifs with h
          exacts [congrArg g₀_fin (Fin.ext (by dsimp; omega)), False.elim (h (by omega))]
        rw [hg_val, Complex.ofReal_sub]
      rw [heq_neg, fourierFinNorm_ofReal_eq fun n hn ↦ by simp [hf_supp n hn, hg₀_supp n hn]]
      exact hcontra g₀ hg₀0 hg₀1
    obtain ⟨φ₁, hφ₁_dual, hφ₁_std⟩ := exists_dualFourierNorm_eq_one_re_stdInner hN (-a₀)
    have ha_gt : ∀ a ∈ A, ε * (N : ℝ) < (stdInner (-a) φ₀).re := fun a ha ↦ by
      have hmm := hminimax a ha φ₁ (by simp [hφ₁_dual])
      rw [stdInner_neg_left, Complex.neg_re] at hφ₁_std ⊢; linarith
    let ψ : Fin N → ℝ := fun i ↦ (φ₀ i).re
    let T : Finset (Fin N) := Finset.univ.filter (fun i ↦ 0 ≤ ψ i)
    let a₁ : Fin N → ℂ := fun i ↦ (if i ∈ T then (1 : ℂ) else 0) - f_fin i
    have ha₁A : a₁ ∈ A := subset_convexHull ℝ (S_A : Set (Fin N → ℂ))
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr (by simp), rfl⟩))
    have hfg₁_gt : ε * (N : ℝ) <
        ∑ i : Fin N, f ((i.1 : ℤ) + 1) * ψ i - ∑ i : Fin N, posPart (ψ i) := by
      have hre : (stdInner (-a₁) φ₀).re =
          ∑ i : Fin N, f ((i.1 : ℤ) + 1) * ψ i - ∑ i : Fin N, posPart (ψ i) := by
        rw [show -a₁ = f_fin - fun i ↦ (if i ∈ T then (1 : ℂ) else 0) from by
            ext i; simp [a₁], stdInner_sub_left, Complex.sub_re, stdInner_def, stdInner_def,
          Complex.re_sum, Complex.re_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by simp [f_fin, ψ]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ψ]
          split_ifs with h; exacts [by simp [posPart_of_nonneg h],
            by simp [posPart_of_nonpos (le_of_not_ge h)]]
      exact hre ▸ ha_gt a₁ ha₁A
    have hν_posPart : ε * (N : ℝ) < ∑ i : Fin N, (ν ((i.1 : ℤ) + 1) - 1) * posPart (ψ i) := by
      have h1 : ∑ i : Fin N, f ((i.1 : ℤ) + 1) * ψ i ≤
          ∑ i : Fin N, ν ((i.1 : ℤ) + 1) * posPart (ψ i) := Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (by rw [posPart_def]; exact le_max_left _ _) (hf0 _)).trans
          (mul_le_mul_of_nonneg_right (hfν _) (posPart_nonneg _))
      have hsub : ∑ i : Fin N, (ν ((i.1 : ℤ) + 1) - 1) * posPart (ψ i) =
          ∑ i : Fin N, ν ((i.1 : ℤ) + 1) * posPart (ψ i) - ∑ i : Fin N, posPart (ψ i) := by
        simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
      linarith
    have hψ_bound : ∀ i : Fin N, ψ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ abs_le.mp
      ((Complex.abs_re_le_norm (φ₀ i)).trans ((norm_apply_le_dualFourierNorm φ₀ i).trans hφ₀B))
    obtain ⟨P, _, _, hP_l1, hP_unif⟩ := happrox (ε / 6) ⟨by linarith, by linarith⟩
    have hν_l1 : ∑ i : Fin N, |ν ((i.1 : ℤ) + 1) - 1| ≤ 3 * (N : ℝ) := by
      have htri : ∑ i : Fin N, |ν ((i.1 : ℤ) + 1) - 1| ≤ ∑ i : Fin N, (ν ((i.1 : ℤ) + 1) + 1) :=
        Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg (hν_nonneg _), abs_one])
      rw [Finset.sum_add_distrib, (tsum_eq_sum_fin_of_support_intervalIcc hν_supp).symm,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at htri
      linarith [hν_up]
    have hdiff_bound : |∑ i : Fin N, (ν ((i.1 : ℤ) + 1) - 1) * (P.eval (ψ i) - posPart (ψ i))| ≤
        (1 / 2 : ℝ) * ε * (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : ∑ i : Fin N, |(ν ((i.1 : ℤ) + 1) - 1) * (P.eval (ψ i) - posPart (ψ i))| ≤
          (∑ i : Fin N, |ν ((i.1 : ℤ) + 1) - 1|) * (ε / 6) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hP_unif (ψ i) (hψ_bound i)) (abs_nonneg _)
      exact hsum.trans ((mul_le_mul_of_nonneg_right hν_l1 (by positivity)).trans_eq (by ring))
    let νSub : Fin N → ℂ := fun i ↦ ((ν ((i.1 : ℤ) + 1) - 1 : ℝ) : ℂ)
    let pVec : Fin N → ℂ := fun i ↦ ((P.eval (ψ i) : ℝ) : ℂ)
    have hp_lower : (1 / 2 : ℝ) * ε * (N : ℝ) < ‖stdInner νSub pVec‖ := by
      have hre_eq : (stdInner νSub pVec).re =
          ∑ i : Fin N, (ν ((i.1 : ℤ) + 1) - 1) * posPart (ψ i) +
            ∑ i : Fin N, (ν ((i.1 : ℤ) + 1) - 1) * (P.eval (ψ i) - posPart (ψ i)) := by
        rw [stdInner_def, Complex.re_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [νSub, pVec]; ring
      have hneg := (abs_le.mp hdiff_bound).1
      exact (show (1 / 2 : ℝ) * ε * (N : ℝ) < (stdInner νSub pVec).re by
        rw [hre_eq]; linarith).trans_le (Complex.re_le_norm _)
    have hνSub_norm : fourierFinNorm νSub ≤ θ * (N : ℝ) := by
      have hsupp : ∀ n ∉ Int.intervalIcc N, (ν - Int.intervalIndicator N) n = 0 := fun n hn ↦ by
        simp [hν_supp n hn, Int.intervalIndicator_of_notMem hn]
      rw [show fourierFinNorm νSub = Int.realFourierSupNorm (ν - Int.intervalIndicator N) from by
        rw [← fourierFinNorm_ofReal_eq hsupp]; congr 1; ext i; simp [νSub]]
      exact Int.hasFourierDecay_iff.mp hdecay
    have hpVec_dual : dualFourierNorm pVec ≤ Real.exp ((6 * C_W) * ε⁻¹) := by
      refine (dualFourierNorm_polyEval_le P ((dualFourierNorm_re_le φ₀).trans hφ₀B)).trans ?_
      rwa [inv_div, show C_W * (6 / ε) = (6 * C_W) * ε⁻¹ by ring] at hP_l1
    have hcancel : (1 / 2 : ℝ) * ε < θ * Real.exp ((6 * C_W) * ε⁻¹) :=
      lt_of_mul_lt_mul_right (by
        have := hp_lower.trans_le ((abs_stdInner_le_mul_dualFourierNorm νSub pVec).trans
          (mul_le_mul hνSub_norm hpVec_dual (dualFourierNorm_nonneg _)
            (mul_nonneg hθ0.le hN_pos.le)))
        linarith) hN_pos.le
    have hθ_eq : θ = Real.exp (-C * ε⁻¹) := by
      have hlog_eq : Real.log θ⁻¹ = C * ε⁻¹ := by
        dsimp [ε]; rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
      rw [← inv_inv θ, ← Real.exp_log (inv_pos.mpr hθ0), hlog_eq, ← Real.exp_neg, neg_mul]
    have hrhs_eq : θ * Real.exp ((6 * C_W) * ε⁻¹) = Real.exp (-4 * ε⁻¹) := by
      rw [hθ_eq, ← Real.exp_add]; congr 1; dsimp [C]; ring
    have hlhs_gt : Real.exp (-2 * ε⁻¹) < (1 / 2 : ℝ) * ε := by
      have hexp_gt : 2 * ε⁻¹ < Real.exp (2 * ε⁻¹) := by linarith [Real.add_one_le_exp (2 * ε⁻¹)]
      have hrecip := (inv_lt_inv₀ (Real.exp_pos _) (by positivity : 0 < 2 * ε⁻¹)).mpr hexp_gt
      have heq_half : (2 * ε⁻¹)⁻¹ = (1 / 2 : ℝ) * ε := by rw [mul_inv, inv_inv]; ring
      rwa [← Real.exp_neg, show -(2 * ε⁻¹) = -2 * ε⁻¹ by ring, heq_half] at hrecip
    have hcontra_arg := Real.exp_lt_exp.mp
      (by linarith : Real.exp (-2 * ε⁻¹) < Real.exp (-4 * ε⁻¹))
    have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
    linarith

/-- Non-degenerate intended-domain witness jointly satisfying all majorant hypotheses and
simultaneously exercising Green (`Theorem 2.1`), Helfgott--De Roton (`Theorem 3.1`), Naslund
(`Theorem 4.1`), Hahn--Banach (`Theorem 5.1`), large-spectrum / Bohr-set bounds (`Lemmas A.1–A.2`),
and the Bloom-based $L^2$/$L^k$ linear-equation transfers (`Lemmas 1.2` and `4.1`). -/
theorem joint_witness_all_theorems :
    let N : ℕ := 30000000
    let ν : ℤ → ℝ := Int.intervalIndicator N + fun n ↦ if n = 1 then 2 else 0
    let f : ℤ → ℝ := Int.intervalIndicator N + fun n ↦ if n = 1 then 1 else 0
    let θ₁ : ℝ := 2 / (N : ℝ)
    let θ₂ : ℝ := 3 / (N : ℝ)
    let c : Fin 5 → ℤ := ![1, 1, 1, 1, -4]
    1 < f 1 ∧ f 1 < ν 1 ∧ f ≠ 0 ∧ f ≠ ν ∧
      Int.IsMajorant N ν ∧ Int.HasFourierDecay N ν θ₁ ∧
      Int.HasRestrictionEstimate N ν 2 2 ∧
      Int.HasTwoPointCorrelation N ν 2 ∧
      Int.HasMultiPointCorrelation N ν 2 2 ∧
      Int.HasL2Boundedness N ν θ₂ ∧
      Int.HasLInfBoundedness N ν θ₂ ∧
      (∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g : ℤ → ℝ,
        (∀ n, 0 ≤ g n) ∧ (∀ n, g n ≤ K * Int.intervalIndicator N n) ∧
        Int.realFourierSupNorm (f - g) ≤ C * (Real.log θ₁⁻¹) ^ (-(1 / (2 + 2 : ℝ))) * (N : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ g : ℤ → ℝ,
        (∀ n, 0 ≤ g n) ∧ (∑' n : ℤ, g n ^ 2) ≤ (1 + 2) * (N : ℝ) ∧
        Int.realFourierSupNorm (f - g) ≤ C * (Real.log θ₂⁻¹) ^ (-(1 / (2 + 2 : ℝ))) * (N : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ g : ℤ → ℝ,
        (∀ n, 0 ≤ g n) ∧ (∑' n : ℤ, g n ^ 2) ≤ 2 * 2 * (N : ℝ) ∧
        Int.realFourierSupNorm (f - g) ≤ C * (Real.log θ₂⁻¹) ^ (-(1 / (2 + 2 : ℝ))) * (N : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ g : ℤ → ℝ,
        (∀ n, 0 ≤ g n) ∧ (∀ n, g n ≤ Int.intervalIndicator N n) ∧
        Int.realFourierSupNorm (f - g) ≤ C * (Real.log θ₁⁻¹)⁻¹ * (N : ℝ)) ∧
      (∃ c₁ > 0, c₁ * (N : ℝ) ^ (5 - 1) ≤ Finset.linEqWeightedSum c (Int.intervalIcc N) f) ∧
      (∃ c₂ > 0, c₂ * (N : ℝ) ^ (5 - 1) ≤ Finset.linEqWeightedSum c (Int.intervalIcc N) f) := by
  intro N ν f θ₁ θ₂ c
  have hN : 1 ≤ N := by norm_num [N]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1_mem : (1 : ℤ) ∈ Int.intervalIcc N := Int.mem_intervalIcc.mpr ⟨le_rfl, by norm_num [N]⟩
  have hf1 : f 1 = 2 := by dsimp [f]; rw [Int.intervalIndicator_of_mem h1_mem]; norm_num
  have hν1 : ν 1 = 3 := by dsimp [ν]; rw [Int.intervalIndicator_of_mem h1_mem]; norm_num
  have hf_ne_0 : f ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 1; simp only [Pi.zero_apply] at h0; linarith
  have hf_ne_ν : f ≠ ν := fun h ↦ by have := congr_fun h 1; linarith
  have hf0 : ∀ n, 0 ≤ f n := fun n ↦ by
    dsimp [f]; split_ifs <;> linarith [Int.intervalIndicator_nonneg N n]
  have hfν : ∀ n, f n ≤ ν n := fun n ↦ by dsimp [f, ν]; split_ifs <;> linarith
  have hν0 : ∀ n, 0 ≤ ν n := fun n ↦ (hf0 n).trans (hfν n)
  have hν_supp : ∀ n ∉ Int.intervalIcc N, ν n = 0 := fun n hn ↦ by
    have hn1 : n ≠ 1 := fun h ↦ hn (h ▸ h1_mem)
    simp [ν, Int.intervalIndicator_of_notMem hn, hn1]
  have hf_supp : ∀ n ∉ Int.intervalIcc N, f n = 0 := fun n hn ↦
    le_antisymm ((hfν n).trans (hν_supp n hn).le) (hf0 n)
  have hS1 : Summable (fun n : ℤ ↦ if n = 1 then (2 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp_all
  have hS_ind : Summable (Int.intervalIndicator N) :=
    Int.summable_of_support_subset_finset (Int.support_intervalIndicator_subset N)
  have hν_sum : ∑' n : ℤ, ν n = (N : ℝ) + 2 := by
    rw [show (∑' n : ℤ, ν n) = ∑' n : ℤ, (Int.intervalIndicator N n +
        if n = 1 then (2 : ℝ) else 0) from rfl,
      hS_ind.tsum_add hS1, Int.tsum_intervalIndicator, tsum_ite_eq]
  have hν_sq_eq : (fun n : ℤ ↦ ν n ^ 2) =
      fun n ↦ Int.intervalIndicator N n + if n = 1 then (8 : ℝ) else 0 := by
    ext n; by_cases hn : n = 1
    · subst hn; simp only [ν, Pi.add_apply, ↓reduceIte, Int.intervalIndicator_of_mem h1_mem]
      norm_num
    · have : Int.intervalIndicator N n = 0 ∨ Int.intervalIndicator N n = 1 := by
        by_cases hm : n ∈ Int.intervalIcc N
        · right; exact Int.intervalIndicator_of_mem hm
        · left; exact Int.intervalIndicator_of_notMem hm
      rcases this with h | h <;> simp [ν, hn, h]
  have hν_sq_sum : ∑' n : ℤ, ν n ^ 2 = (N : ℝ) + 8 := by
    have hS8 : Summable (fun n : ℤ ↦ if n = 1 then (8 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp_all
    rw [hν_sq_eq, hS_ind.tsum_add hS8, Int.tsum_intervalIndicator, tsum_ite_eq]
  have hMaj : Int.IsMajorant N ν := by
    rw [Int.isMajorant_iff]
    refine ⟨hν0, hν_supp, ?_, ?_⟩ <;> rw [hν_sum] <;> norm_num [N]
  have hDec : Int.HasFourierDecay N ν θ₁ := by
    rw [Int.hasFourierDecay_iff]
    have hsub_supp : ∀ n ∉ ({1} : Finset ℤ), (ν - Int.intervalIndicator N) n = 0 := fun n hn ↦ by
      simp [ν, Finset.mem_singleton.not.mp hn]
    have hsub_nn : ∀ n, 0 ≤ (ν - Int.intervalIndicator N) n := fun n ↦ by
      dsimp [ν]; split_ifs <;> norm_num
    rw [Int.realFourierSupNorm_eq_tsum hsub_supp hsub_nn]
    have hsub_eq : (ν - Int.intervalIndicator N) = fun n ↦ if n = 1 then (2 : ℝ) else 0 := by
      ext n; simp [ν]
    rw [hsub_eq, tsum_ite_eq]; dsimp [θ₁]; field_simp; norm_num
  have hRest : Int.HasRestrictionEstimate N ν 2 2 := by
    rw [Int.hasRestrictionEstimate_iff]; intro φ hφ
    have hφ_supp : ∀ n ∉ Int.intervalIcc N, φ n = 0 := fun n hn ↦
      norm_le_zero_iff.mp ((hφ n).trans (hν_supp n hn).le)
    have hrpow : (fun α : _root_.AddCircle (1 : ℝ) ↦ ‖Int.fourierTransform φ α‖ ^ (2 : ℝ)) =
        fun α ↦ ‖Int.fourierTransform φ α‖ ^ (2 : ℕ) := funext fun _ ↦ Real.rpow_two _
    rw [hrpow, Int.integral_norm_fourierTransform_sq hφ_supp]
    have hφ_sq : Summable (fun n : ℤ ↦ ‖φ n‖ ^ 2) :=
      summable_of_ne_finset_zero (s := Int.intervalIcc N) fun n hn ↦ by simp [hφ_supp n hn]
    have hν_sq : Summable (fun n : ℤ ↦ ν n ^ 2) :=
      summable_of_ne_finset_zero (s := Int.intervalIcc N) fun n hn ↦ by simp [hν_supp n hn]
    have hsum_le : ∑' n : ℤ, ‖φ n‖ ^ 2 ≤ (N : ℝ) + 8 :=
      (hφ_sq.tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (hφ n) 2) hν_sq).trans_eq
        hν_sq_sum
    refine hsum_le.trans ?_
    rw [hν_sum, Real.rpow_two]
    have hle : ((N : ℝ) + 8) * (N : ℝ) ≤ 2 * ((N : ℝ) + 2) ^ 2 := by nlinarith
    exact (le_div_iff₀ hN_pos).mpr (by simpa [div_eq_mul_inv, mul_assoc] using hle)
  have hMulti : Int.HasMultiPointCorrelation N ν 2 2 := by
    rw [Int.hasMultiPointCorrelation_iff]; intro l hl1 hl2 m hm_inj
    rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
    · have heq : (fun n : ℤ ↦ ∏ i : Fin 1, ν (n + m i)) = fun n ↦ ν (n + m 0) := by ext n; simp
      rw [heq, show (∑' n : ℤ, ν (n + m 0)) = ∑' n : ℤ, ν n from (Equiv.addRight (m 0)).tsum_eq ν,
        hν_sum]; norm_num [N]
    · have hne : m 0 ≠ m 1 := fun h ↦ absurd (hm_inj h) (by decide)
      have hpt : ∀ n : ℤ, (∏ i : Fin 2, ν (n + m i)) ≤ Int.intervalIndicator N (n + m 0) +
          (if n + m 0 = 1 then (6 : ℝ) else 0) + (if n + m 1 = 1 then (3 : ℝ) else 0) := fun n ↦ by
        rw [Fin.prod_univ_two]
        have hν_le3 : ∀ x, ν x ≤ 3 := fun x ↦ by
          dsimp [ν]; split_ifs <;> linarith [Int.intervalIndicator_le_one N x]
        by_cases ha : n + m 0 = 1
        · have hb : n + m 1 ≠ 1 := fun h ↦ hne (by omega)
          have h1 : ν (n + m 1) ≤ 1 := by
            dsimp [ν]; simp only [hb, ↓reduceIte, add_zero]
            exact Int.intervalIndicator_le_one N _
          calc ν (n + m 0) * ν (n + m 1) ≤ 3 * 1 :=
                mul_le_mul (hν_le3 _) h1 (hν0 _) (by norm_num)
            _ ≤ _ := by simp [ha, hb]; linarith [Int.intervalIndicator_nonneg N 1]
        · by_cases hb : n + m 1 = 1
          · have h0 : ν (n + m 0) ≤ 1 := by
              dsimp [ν]; simp only [ha, ↓reduceIte, add_zero]
              exact Int.intervalIndicator_le_one N _
            calc ν (n + m 0) * ν (n + m 1) ≤ 1 * 3 :=
                  mul_le_mul h0 (hν_le3 _) (hν0 _) zero_le_one
              _ ≤ _ := by simp [ha, hb]; linarith [Int.intervalIndicator_nonneg N (n + m 0)]
          · have h0 : ν (n + m 0) = Int.intervalIndicator N (n + m 0) := by dsimp [ν]; simp [ha]
            have h1 : ν (n + m 1) ≤ 1 := by
              dsimp [ν]; simp only [hb, ↓reduceIte, add_zero]
              exact Int.intervalIndicator_le_one N _
            calc ν (n + m 0) * ν (n + m 1) ≤ Int.intervalIndicator N (n + m 0) * 1 :=
                  mul_le_mul (h0.le) h1 (hν0 _) (Int.intervalIndicator_nonneg N _)
              _ = _ := by simp [ha, hb]
      let T : Finset ℤ := (Int.intervalIcc N).map ⟨fun t ↦ t - m 0, sub_left_injective⟩
      have hlhs_sum : Summable (fun n : ℤ ↦ ∏ i : Fin 2, ν (n + m i)) :=
        summable_of_ne_finset_zero (s := T) fun n hn ↦ by
          have h0 : n + m 0 ∉ Int.intervalIcc N := fun hm ↦
            hn (Finset.mem_map.mpr ⟨n + m 0, hm, by simp⟩)
          rw [Fin.prod_univ_two, hν_supp _ h0, zero_mul]
      have hS_a : Summable (fun n : ℤ ↦ Int.intervalIndicator N (n + m 0)) :=
        (Equiv.addRight (m 0)).summable_iff.mpr hS_ind
      have hS_6 : Summable (fun n : ℤ ↦ if n + m 0 = 1 then (6 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {1 - m 0}) fun n hn ↦ by
          have : n + m 0 ≠ 1 := fun h ↦ hn (Finset.mem_singleton.mpr (by omega))
          simp [this]
      have hS_3 : Summable (fun n : ℤ ↦ if n + m 1 = 1 then (3 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := {1 - m 1}) fun n hn ↦ by
          have : n + m 1 ≠ 1 := fun h ↦ hn (Finset.mem_singleton.mpr (by omega))
          simp [this]
      refine (hlhs_sum.tsum_le_tsum hpt ((hS_a.add hS_6).add hS_3)).trans ?_
      rw [(hS_a.add hS_6).tsum_add hS_3, hS_a.tsum_add hS_6,
        show (∑' n : ℤ, Int.intervalIndicator N (n + m 0)) = ∑' n : ℤ, Int.intervalIndicator N n
          from (Equiv.addRight (m 0)).tsum_eq (Int.intervalIndicator N),
        Int.tsum_intervalIndicator]
      have heq6 : (fun n : ℤ ↦ if n + m 0 = 1 then (6 : ℝ) else 0) =
          fun n : ℤ ↦ if n = 1 - m 0 then 6 else 0 := by
        ext n; split_ifs with h1 h2 <;> first | rfl | omega
      have heq3 : (fun n : ℤ ↦ if n + m 1 = 1 then (3 : ℝ) else 0) =
          fun n : ℤ ↦ if n = 1 - m 1 then 3 else 0 := by
        ext n; split_ifs with h1 h2 <;> first | rfl | omega
      rw [heq6, heq3, tsum_ite_eq, tsum_ite_eq]; norm_num [N]
  have hTwo : Int.HasTwoPointCorrelation N ν 2 :=
    Int.hasTwoPointCorrelation_of_hasMultiPointCorrelation le_rfl hMulti
  have hLInf : Int.HasLInfBoundedness N ν θ₂ := by
    rw [Int.hasLInfBoundedness_iff]; intro n
    have hval : ν n ≤ 3 := by dsimp [ν]; split_ifs <;> linarith [Int.intervalIndicator_le_one N n]
    refine hval.trans_eq ?_; dsimp [θ₂]; field_simp
  have hL2 : Int.HasL2Boundedness N ν θ₂ := by
    rw [Int.hasL2Boundedness_iff, hν_sq_sum]; dsimp [θ₂]; norm_num [N]
  have hθ₁_mem : θ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [θ₁, N], by norm_num [θ₁, N]⟩
  have hθ₂_mem : θ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [θ₂, N], by norm_num [θ₂, N]⟩
  have hk_nas : (2 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (Real.log θ₂⁻¹) := by
    have hexp16 : Real.exp 16 < θ₂⁻¹ := by
      have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : Real.exp 1 ^ 16 < (2.72 : ℝ) ^ 16 :=
        pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
      rw [← Real.exp_nat_mul] at hpow
      have hnum : (2.72 : ℝ) ^ 16 < θ₂⁻¹ := by norm_num [θ₂, N]
      exact (show Real.exp 16 = Real.exp ((16 : ℕ) * 1) by norm_num) ▸ hpow.trans hnum
    have hlog16 : 16 ≤ Real.log θ₂⁻¹ := by
      simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 16) hexp16).le
    have hsqrt : 4 ≤ Real.sqrt (Real.log θ₂⁻¹) := by
      simpa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq zero_le_four] using
        Real.sqrt_le_sqrt hlog16
    linarith
  have hf_sum : Summable f :=
    Int.summable_of_support_subset_finset (S := Int.intervalIcc N) fun n hn ↦
      Classical.not_not.mp fun h ↦ hn (hf_supp n h)
  have hf_l1 : 1 * (N : ℝ) ≤ ∑' n : ℤ, f n := by
    have hS_f1 : Summable (fun n : ℤ ↦ if n = 1 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp_all
    rw [show (∑' n : ℤ, f n) = ∑' n : ℤ, (Int.intervalIndicator N n +
        if n = 1 then (1 : ℝ) else 0) from rfl,
      hS_ind.tsum_add hS_f1, Int.tsum_intervalIndicator, tsum_ite_eq]; linarith
  have hf_l2 : ∑' n : ℤ, f n ^ 2 ≤ 2 * (N : ℝ) := by
    have hsq_le : ∀ n : ℤ, f n ^ 2 ≤ ν n ^ 2 := fun n ↦
      pow_le_pow_left₀ (hf0 n) (hfν n) 2
    have hf_sq : Summable (fun n : ℤ ↦ f n ^ 2) :=
      summable_of_ne_finset_zero (s := Int.intervalIcc N) fun n hn ↦ by simp [hf_supp n hn]
    have hν_sq : Summable (fun n : ℤ ↦ ν n ^ 2) :=
      summable_of_ne_finset_zero (s := Int.intervalIcc N) fun n hn ↦ by simp [hν_supp n hn]
    exact (hf_sq.tsum_le_tsum hsq_le hν_sq).trans (by rw [hν_sq_sum]; norm_num [N])
  have hc_ne : ∀ i : Fin 5, c i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hc_sum : ∑ i : Fin 5, c i = 0 := by decide
  obtain ⟨C_G, K_G, hCG, hKG, hGreen⟩ := greenBoundedApprox (p := 2) (C_R := 2) two_pos
  obtain ⟨C_H, hCH, hHDR⟩ := helfgottDeRotonBoundedApprox (p := 2) (C_R := 2) two_pos
  obtain ⟨C_N, hCN, hNas⟩ := naslundBoundedApprox (p := 2) (C_R := 2) two_pos
  obtain ⟨C_HB, hCHB, hHB⟩ := hahnBanachBoundedApprox
  obtain ⟨c₁, hc₁, hl2_tr⟩ :=
    l2_suffices_bloom (by omega : 5 ≤ 5) c hc_ne hc_sum (δ := 1) (C := 2) one_pos two_pos
  obtain ⟨c₂, hc₂, hlk_tr⟩ := lk_suffices_bloom (by omega : 5 ≤ 5) (k := 2) (le_refl 2) c
    hc_ne hc_sum (δ := 1) (C := 2) one_pos two_pos
  exact ⟨by linarith, by linarith, hf_ne_0, hf_ne_ν,
    hMaj, hDec, hRest, hTwo, hMulti, hL2, hLInf,
    ⟨C_G, K_G, hCG, hKG, hGreen hN hMaj hθ₁_mem hDec hRest hf0 hfν⟩,
    ⟨C_H, hCH, hHDR hN hMaj hθ₂_mem hRest hTwo hL2 hf0 hfν⟩,
    ⟨C_N, hCN, hNas hN (by omega : 1 ≤ 2) hMaj hθ₂_mem hRest hMulti hLInf hk_nas hf0 hfν⟩,
    ⟨C_HB, hCHB, hHB hN hMaj hθ₁_mem hDec hf0 hfν⟩,
    ⟨c₁, hc₁, hl2_tr N f hf0 hf_supp hf_l2 hf_l1⟩,
    ⟨c₂, hc₂, hlk_tr N f hf0 hf_supp hf_l2 hf_l1⟩⟩

end Papers.arxiv_1509_09200
