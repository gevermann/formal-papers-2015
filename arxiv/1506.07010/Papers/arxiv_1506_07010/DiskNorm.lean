module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Vijay Gupta, "Approximation
   by Complex Baskakov-Szasz-Durrmeyer Operators in Compact Disks", arXiv:1506.07010v1,
   https://arxiv.org/abs/1506.07010, DOI: https://doi.org/10.4208/ata.2015.v31.n2.9. Original
   paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Compact-Disk Supremum Norm, Bernstein's Inequality, and Cauchy Estimates

This module formalizes the compact-disk supremum norm $\|f\|_r = \max\{|f(z)| : |z| \le r\}$
and the core complex-analytic inequalities used in Sorin G. Gal and Vijay Gupta,
*"Approximation by Complex Baskakov-Szász-Durrmeyer Operators in Compact Disks"*
(`arXiv:1506.07010v1`):

- **Main declarations**:
  - `diskNorm`: supremum of `‖f z‖` on `Metric.closedBall (0 : ℂ) r`.
  - `diskNorm_add_le`, `diskNorm_sub_le`, `diskNorm_sub_ge_sub_diskNorm`,
    `diskNorm_const_mul`, `diskNorm_mono`: seminorm and monotonicity properties on
    continuous functions on closed disks.
  - `diskNorm_derivative_le_of_natDegree_le`: scaled Bernstein polynomial inequality
    $\|P'\|_r \le (k / r) \|P\|_r$ for $\deg P \le k$ and $r > 0$, proved via M. Riesz's
    root-of-unity interpolation formula and the maximum modulus principle.
  - `diskNorm_iteratedDeriv_le`: concentric-disk Cauchy derivative estimate
    $\|f^{(p)}\|_r \le \frac{p!\,r_1}{(r_1 - r)^{p+1}} \|f\|_{r_1}$ for $0 \le r < r_1 < R$.
  - `exists_poly_deg_le_one_of_mul_second_deriv_eq_zero`,
    `exists_poly_deg_le_of_iteratedDeriv_mul_second_deriv_eq_zero`,
    `diskNorm_mul_second_deriv_pos`, `diskNorm_iteratedDeriv_mul_second_deriv_pos`:
    vanishing and strict-positivity characterizations of $z(z + 2) f''(z)$ and its
    $p$-th derivative on closed disks inside $\mathbb{D}_R$.

- **Source correspondence**:
  - Section 1 (`main.tex`, line 74): definition of $\|f\|_r$.
  - Section 3, Theorem 1: scaled Bernstein inequality on $\overline{\mathbb{D}}_r$
    and Cauchy derivative estimate on concentric disks.
  - Section 3, Theorem 2: scaled Bernstein inequality and triangle-inequality
    estimates for $E_{k,n}$.
  - Section 3, Theorem 3: lower-bound triangle inequality $\|F + G\|_r \ge
    \|F\|_r - \|G\|_r$, Cauchy derivative estimate, and polynomial characterizations when
    $\|e_1(e_1 + 2) f''\|_r = 0$ or $\|[e_1(e_1 + 2) f'']^{(p)}\|_r = 0$.
-/

public section

namespace Papers.arxiv_1506_07010

open Complex Finset Polynomial

/-! ### Compact-Disk Supremum Norm -/

/-- The supremum norm $\|f\|_r = \sup \{ \|f(z)\| : z \in \overline{\mathbb{D}}_r \}$ of a
complex function `f` on the closed disk centered at `0` of radius `r`. -/
noncomputable def diskNorm (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : ℂ) r)

/-- Unfolding lemma for `diskNorm`. -/
theorem diskNorm_def (r : ℝ) (f : ℂ → ℂ) :
    diskNorm r f = sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : ℂ) r) := by
  rfl

/-- `diskNorm r f` is always nonnegative. -/
theorem diskNorm_nonneg (r : ℝ) (f : ℂ → ℂ) : 0 ≤ diskNorm r f :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg (f z))

/-- The image of `Metric.closedBall 0 r` under `z ↦ ‖f z‖` is bounded above whenever `f` is
continuous on the closed disk. -/
theorem bddAbove_norm_image_closedBall {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r)) :
    BddAbove ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : ℂ) r) :=
  ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hf.norm).bddAbove

/-- Pointwise bound `‖f z‖ ≤ diskNorm r f` for `z ∈ Metric.closedBall 0 r`. -/
theorem norm_le_diskNorm {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖f z‖ ≤ diskNorm r f :=
  le_csSup (bddAbove_norm_image_closedBall hf) ⟨z, hz, rfl⟩

/-- If `‖f z‖ ≤ C` for all `z ∈ Metric.closedBall 0 r` and `0 ≤ C`, then `diskNorm r f ≤ C`. -/
theorem diskNorm_le_of_forall_mem {r C : ℝ} (hC : 0 ≤ C) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f z‖ ≤ C) :
    diskNorm r f ≤ C :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hf z hz) hC

/-- If `0 ≤ r` and `‖f z‖ ≤ C` on `Metric.closedBall 0 r`, then `diskNorm r f ≤ C`. -/
theorem diskNorm_le_of_forall_mem_of_nonneg {r C : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f z‖ ≤ C) :
    diskNorm r f ≤ C :=
  csSup_le ⟨‖f 0‖, 0, Metric.mem_closedBall_self hr, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hf z hz)

/-- A continuous function on a nonempty closed disk `Metric.closedBall 0 r` (`0 ≤ r`) attains
its `diskNorm` at some point of the closed disk. -/
theorem exists_mem_closedBall_norm_eq_diskNorm {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r)) :
    ∃ z ∈ Metric.closedBall (0 : ℂ) r, ‖f z‖ = diskNorm r f := by
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨0, Metric.mem_closedBall_self hr⟩ hf.norm
  exact ⟨z, hz, le_antisymm (norm_le_diskNorm hf hz)
    (diskNorm_le_of_forall_mem (norm_nonneg (f z)) fun _ hw ↦ hmax hw)⟩

/-- Triangle inequality for `diskNorm` under addition. -/
theorem diskNorm_add_le {r : ℝ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) r)) :
    diskNorm r (fun z ↦ f z + g z) ≤ diskNorm r f + diskNorm r g :=
  diskNorm_le_of_forall_mem (add_nonneg (diskNorm_nonneg r f) (diskNorm_nonneg r g)) fun z hz ↦
    (norm_add_le (f z) (g z)).trans (add_le_add (norm_le_diskNorm hf hz) (norm_le_diskNorm hg hz))

/-- Triangle inequality for `diskNorm` under subtraction. -/
theorem diskNorm_sub_le {r : ℝ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) r)) :
    diskNorm r (fun z ↦ f z - g z) ≤ diskNorm r f + diskNorm r g :=
  diskNorm_le_of_forall_mem (add_nonneg (diskNorm_nonneg r f) (diskNorm_nonneg r g)) fun z hz ↦
    (norm_sub_le (f z) (g z)).trans (add_le_add (norm_le_diskNorm hf hz) (norm_le_diskNorm hg hz))

/-- Reverse triangle inequality `diskNorm r f - diskNorm r g ≤ diskNorm r (f + g)`. -/
theorem diskNorm_sub_ge_sub_diskNorm {r : ℝ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) r)) :
    diskNorm r f - diskNorm r g ≤ diskNorm r (fun z ↦ f z + g z) := by
  have h1 := diskNorm_add_le (hf.add hg) hg.neg
  have hfeq : (fun z ↦ (f + g) z + (-g) z) = f := by ext z; simp
  have hgeq : diskNorm r (-g) = diskNorm r g := by simp [diskNorm_def]
  rw [hfeq, hgeq] at h1
  change diskNorm r f ≤ diskNorm r (fun z ↦ f z + g z) + diskNorm r g at h1
  linarith

/-- Reverse triangle inequality `diskNorm r f - diskNorm r g ≤ diskNorm r (f - g)`. -/
theorem diskNorm_sub_ge_sub_diskNorm' {r : ℝ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) r)) :
    diskNorm r f - diskNorm r g ≤ diskNorm r (fun z ↦ f z - g z) := by
  have h := diskNorm_sub_ge_sub_diskNorm hf hg.neg
  have hgeq : diskNorm r (-g) = diskNorm r g := by simp [diskNorm_def]
  rw [hgeq] at h
  simpa [sub_eq_add_neg] using h

open scoped Pointwise in
/-- Homogeneity of `diskNorm` under scalar multiplication by `c : ℂ`. -/
theorem diskNorm_const_mul (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    diskNorm r (fun z ↦ c * f z) = ‖c‖ * diskNorm r f := by
  have himg : ((fun z ↦ ‖c * f z‖) '' Metric.closedBall (0 : ℂ) r) =
      ‖c‖ • ((fun z ↦ ‖f z‖) '' Metric.closedBall (0 : ℂ) r) := by
    ext y
    simp only [Set.mem_image, norm_mul, Set.mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨‖f z‖, ⟨z, hz, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩⟩
  rw [diskNorm_def, himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul, diskNorm_def]

/-- Monotonicity of `diskNorm r f` in the radius `r`. -/
theorem diskNorm_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r₂)) :
    diskNorm r₁ f ≤ diskNorm r₂ f :=
  diskNorm_le_of_forall_mem (diskNorm_nonneg r₂ f) fun _ hz ↦
    norm_le_diskNorm hf (Metric.closedBall_subset_closedBall h hz)

/-- If `f` is continuous on `Metric.closedBall 0 r` and `diskNorm r f = 0`, then `f` vanishes
identically on `Metric.closedBall 0 r`. -/
theorem eqOn_zero_closedBall_of_diskNorm_eq_zero {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) r))
    (h0 : diskNorm r f = 0) :
    Set.EqOn f 0 (Metric.closedBall (0 : ℂ) r) := fun _ hz ↦
  norm_le_zero_iff.mp (h0 ▸ norm_le_diskNorm hf hz)

/-! ### Bernstein's Polynomial Derivative Inequality on Closed Disks -/

private noncomputable def rieszNode (k j : ℕ) : ℂ :=
  Complex.exp ((Real.pi * (2 * (j : ℝ) + 1) / (2 * (k : ℝ))) * Complex.I)

private noncomputable def fejerNodeWeight (k j : ℕ) : ℝ :=
  ‖∑ s ∈ range k, rieszNode k j ^ s‖ ^ 2

private lemma norm_rieszNode (k j : ℕ) : ‖rieszNode k j‖ = 1 := by
  unfold rieszNode
  have h : (Real.pi * (2 * (j : ℝ) + 1) / (2 * (k : ℝ)) : ℂ) =
      ↑(Real.pi * (2 * (j : ℝ) + 1) / (2 * (k : ℝ))) := by push_cast; rfl
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma rieszNode_pow_k {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    rieszNode k j ^ k = (-1 : ℂ) ^ j * Complex.I := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rieszNode
  rw [← Complex.exp_nat_mul]
  have harg : (k : ℂ) * ((Real.pi * (2 * (j : ℝ) + 1) / (2 * (k : ℝ))) * Complex.I) =
      (j : ℂ) * (Real.pi * Complex.I) + Real.pi / 2 * Complex.I := by
    push_cast; field_simp [hk0]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

private lemma rieszNode_pow_two_mul_k {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    rieszNode k j ^ (2 * k) = -1 := by
  rw [mul_comm 2 k, pow_mul, rieszNode_pow_k hk j, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
  norm_num

private lemma rieszNode_succ {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    rieszNode k (j + 1) =
      rieszNode k j * Complex.exp ((2 * Real.pi / (2 * (k : ℝ))) * Complex.I) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold rieszNode
  rw [← Complex.exp_add]
  congr 1; push_cast; field_simp [hk0]; ring

private lemma sum_rieszNode_zpow_eq_zero_of_not_dvd {k : ℕ} (hk : 1 ≤ k) {d : ℤ}
    (hd : ¬ (2 * (k : ℤ)) ∣ d) :
    ∑ j ∈ range (2 * k), rieszNode k j ^ d = 0 := by
  set ω : ℂ := (Complex.exp ((2 * Real.pi / (2 * (k : ℝ))) * Complex.I)) ^ d
  have hstep : ∀ j : ℕ, rieszNode k j ^ d = rieszNode k 0 ^ d * ω ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [rieszNode_succ hk j, mul_zpow, ih, pow_succ]; ring
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω2k : ω ^ (2 * k) = 1 := by
    dsimp [ω]
    rw [← zpow_natCast, ← zpow_mul, mul_comm d _, zpow_mul, zpow_natCast, ← Complex.exp_nat_mul]
    have harg : ((2 * k : ℕ) : ℂ) * ((2 * Real.pi / (2 * (k : ℝ))) * Complex.I) =
        2 * Real.pi * Complex.I := by push_cast; field_simp [hk0]
    rw [Complex.ofReal_natCast] at harg
    rw [harg, Complex.exp_two_pi_mul_I, one_zpow]
  have hωne : ω ≠ 1 := by
    intro hω1
    have hexp : Complex.exp (((d : ℝ) * (2 * Real.pi / (2 * (k : ℝ)))) * Complex.I) = 1 := by
      dsimp [ω] at hω1; rw [← Complex.exp_int_mul] at hω1; convert hω1 using 2; push_cast; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hn' : (d : ℝ) * (2 * Real.pi / (2 * (k : ℝ))) = (n : ℝ) * (2 * Real.pi) := by
      apply Complex.ofReal_injective; push_cast
      exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hn)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heqR : (d : ℝ) = (n : ℝ) * (2 * (k : ℝ)) := by
      field_simp [hkpos.ne', hpi] at hn' ⊢; linarith
    have heqZ : d = n * (2 * (k : ℤ)) := by exact_mod_cast heqR
    exact hd ⟨n, by linarith⟩
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j, ← Finset.mul_sum, geom_sum_eq hωne, hω2k,
    sub_self, zero_div, mul_zero]

private lemma sum_neg_one_mul_rieszNode_zpow {k : ℕ} (hk : 1 ≤ k) {d : ℤ}
    (hd1 : -(k : ℤ) + 1 ≤ d) (hd2 : d ≤ 2 * (k : ℤ) - 1) :
    ∑ j ∈ range (2 * k), (-1 : ℂ) ^ j * rieszNode k j ^ d =
      if d = (k : ℤ) then 2 * (k : ℂ) * Complex.I else 0 := by
  have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j * rieszNode k j ^ d =
      -Complex.I * rieszNode k j ^ (d + (k : ℤ)) := fun j ↦ by
    have hne : rieszNode k j ≠ 0 := Complex.exp_ne_zero _
    rw [zpow_add₀ hne, zpow_natCast, rieszNode_pow_k hk j]
    calc (-1 : ℂ) ^ j * rieszNode k j ^ d
      _ = (-Complex.I * Complex.I) * ((-1 : ℂ) ^ j * rieszNode k j ^ d) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * (rieszNode k j ^ d * ((-1 : ℂ) ^ j * Complex.I)) := by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  split_ifs with hdk
  · subst hdk
    have h2k : ∀ j : ℕ, rieszNode k j ^ ((k : ℤ) + (k : ℤ)) = -1 := fun j ↦ by
      rw [show (k : ℤ) + (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, rieszNode_pow_two_mul_k hk j]
    simp_rw [h2k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · have hndvd : ¬ (2 * (k : ℤ)) ∣ (d + (k : ℤ)) := by
      rintro ⟨n, hn⟩
      rcases le_or_gt n 0 with hn0 | hn1
      · have : (2 * (k : ℤ)) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hn0; omega
      · have hn1' : 1 ≤ n := hn1
        rcases eq_or_lt_of_le hn1' with rfl | hn2
        · omega
        · nlinarith
    rw [sum_rieszNode_zpow_eq_zero_of_not_dvd hk hndvd, mul_zero]

private lemma card_fiber_sub_eq (k : ℕ) {r : ℤ}
    (hr1 : -(k : ℤ) + 1 ≤ r) (hr2 : r ≤ (k : ℤ) - 1) :
    ((range k ×ˢ range k).filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = r)).card =
      k - r.natAbs := by
  symm; rw [← Finset.card_range (k - r.natAbs)]
  by_cases hr0 : 0 ≤ r
  · refine Finset.card_bij (fun t _ ↦ (t + r.natAbs, t))
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨s, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨t, Finset.mem_range.mpr (by omega), Prod.ext (by dsimp; omega) rfl⟩
  · refine Finset.card_bij (fun s _ ↦ (s, s + r.natAbs))
      (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨s, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨s, Finset.mem_range.mpr (by omega), Prod.ext rfl (by dsimp; omega)⟩

private lemma fejerNodeWeight_eq_sum (k j : ℕ) :
    (fejerNodeWeight k j : ℂ) =
      ∑ r ∈ Icc (-(k : ℤ) + 1) ((k : ℤ) - 1), ((k - r.natAbs : ℕ) : ℂ) * rieszNode k j ^ r := by
  have hne : rieszNode k j ≠ 0 := Complex.exp_ne_zero _
  have hconj : starRingEnd ℂ (rieszNode k j) = (rieszNode k j)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [Complex.mul_conj, ← Complex.ofReal_one]
    congr 1; rw [Complex.normSq_eq_norm_sq, norm_rieszNode, one_pow]
  have hsq : (fejerNodeWeight k j : ℂ) =
      (∑ s ∈ range k, rieszNode k j ^ s) * starRingEnd ℂ (∑ t ∈ range k, rieszNode k j ^ t) := by
    unfold fejerNodeWeight; rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hsq, map_sum]; simp_rw [map_pow, hconj]; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ p : ℕ × ℕ, rieszNode k j ^ p.1 * (rieszNode k j)⁻¹ ^ p.2 =
      rieszNode k j ^ ((p.1 : ℤ) - (p.2 : ℤ)) := fun p ↦ by
    rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ))
    (t := Icc (-(k : ℤ) + 1) ((k : ℤ) - 1))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul,
      card_fiber_sub_eq k (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma sum_fejerNodeWeight {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (2 * k), fejerNodeWeight k j = 2 * (k : ℝ) ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  simp_rw [fejerNodeWeight_eq_sum k]; rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Icc (-(k : ℤ) + 1) ((k : ℤ) - 1),
      ∑ j ∈ range (2 * k), ((k - r.natAbs : ℕ) : ℂ) * rieszNode k j ^ r =
        if r = 0 then (k : ℂ) * (2 * (k : ℂ)) else 0 := fun r hr ↦ by
    rw [← Finset.mul_sum]; split_ifs with hr0
    · subst hr0; simp [nsmul_eq_mul]
    · have hndvd : ¬ (2 * (k : ℤ)) ∣ r := by
        rintro ⟨n, hn⟩
        have hr1 := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
        rcases lt_trichotomy n 0 with hnneg | rfl | hnpos
        · nlinarith
        · rw [mul_zero] at hn; exact hr0 hn
        · nlinarith
      rw [sum_rieszNode_zpow_eq_zero_of_not_dvd hk hndvd, mul_zero]
  have hmem : (0 : ℤ) ∈ Icc (-(k : ℤ) + 1) ((k : ℤ) - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp only [hmem, ↓reduceIte]; ring

private lemma riesz_interpolation_monomial {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) :
    Complex.I * ((Polynomial.monomial m (1 : ℂ)).derivative.eval 1) =
      (2 * (k : ℂ))⁻¹ * ∑ j ∈ range (2 * k),
        (-1 : ℂ) ^ j * (fejerNodeWeight k j : ℂ) *
          (Polynomial.monomial m (1 : ℂ)).eval (rieszNode k j) := by
  simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial, one_pow, mul_one, one_mul]
  simp_rw [fejerNodeWeight_eq_sum k, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Icc (-(k : ℤ) + 1) ((k : ℤ) - 1),
      ∑ j ∈ range (2 * k), (2 * (k : ℂ))⁻¹ *
        ((-1 : ℂ) ^ j * (((k - r.natAbs : ℕ) : ℂ) * rieszNode k j ^ r) * rieszNode k j ^ m) =
        if r + (m : ℤ) = (k : ℤ) then
          (2 * (k : ℂ))⁻¹ * (((k - r.natAbs : ℕ) : ℂ) * (2 * (k : ℂ) * Complex.I))
        else 0 := fun r hr ↦ by
    have hterm : ∀ j : ℕ, (2 * (k : ℂ))⁻¹ *
        ((-1 : ℂ) ^ j * (((k - r.natAbs : ℕ) : ℂ) * rieszNode k j ^ r) * rieszNode k j ^ m) =
        ((2 * (k : ℂ))⁻¹ * ((k - r.natAbs : ℕ) : ℂ)) *
          ((-1 : ℂ) ^ j * rieszNode k j ^ (r + (m : ℤ))) := fun j ↦ by
      have hne : rieszNode k j ≠ 0 := Complex.exp_ne_zero _
      rw [zpow_add₀ hne, zpow_natCast]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_neg_one_mul_rieszNode_zpow hk
      (by have := (Finset.mem_Icc.mp hr).1; omega)
      (by have := (Finset.mem_Icc.mp hr).2; omega)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  have hk0 : (2 * (k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [Finset.sum_eq_zero (fun r hr ↦ ite_eq_right fun h ↦ by
        have := (Finset.mem_Icc.mp hr).2; omega), CharP.cast_eq_zero, mul_zero]
  · have hmem : (k : ℤ) - (m : ℤ) ∈ Icc (-(k : ℤ) + 1) ((k : ℤ) - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single ((k : ℤ) - (m : ℤ))]
    · rw [sub_add_cancel]; simp only [↓reduceIte, show k - ((k : ℤ) - (m : ℤ)).natAbs = m by omega]
      calc Complex.I * (m : ℂ)
        _ = ((2 * (k : ℂ))⁻¹ * (2 * (k : ℂ))) * (Complex.I * (m : ℂ)) := by
            rw [inv_mul_cancel₀ hk0, one_mul]
        _ = (2 * (k : ℂ))⁻¹ * ((m : ℂ) * (2 * (k : ℂ) * Complex.I)) := by ring
    · intro r _ hrne; exact ite_eq_right fun h ↦ absurd (by omega) hrne
    · intro hnot; exact absurd hmem hnot

private lemma riesz_interpolation {k : ℕ} (hk : 1 ≤ k) {R : Polynomial ℂ} (hR : R.natDegree ≤ k) :
    Complex.I * R.derivative.eval 1 =
      (2 * (k : ℂ))⁻¹ * ∑ j ∈ range (2 * k),
        (-1 : ℂ) ^ j * (fejerNodeWeight k j : ℂ) * R.eval (rieszNode k j) := by
  have heval_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ) (x : ℂ),
      (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x :=
    fun s g x ↦ map_sum (Polynomial.evalRingHom x) g s
  conv_lhs => rw [R.as_sum_range' (k + 1) (Nat.lt_succ_of_le hR)]
  conv_rhs => rw [R.as_sum_range' (k + 1) (Nat.lt_succ_of_le hR)]
  rw [Polynomial.derivative_sum, heval_sum, Finset.mul_sum]; simp_rw [heval_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmon : Polynomial.monomial m (R.coeff m) =
      Polynomial.C (R.coeff m) * Polynomial.monomial m 1 := by
    ext n; simp [Polynomial.coeff_monomial]
  have h1 := riesz_interpolation_monomial hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  simp_rw [hmon, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  calc Complex.I * (R.coeff m * (Polynomial.monomial m (1 : ℂ)).derivative.eval 1)
    _ = R.coeff m * (Complex.I * (Polynomial.monomial m (1 : ℂ)).derivative.eval 1) := by ring
    _ = ∑ j ∈ range (2 * k), (2 * (k : ℂ))⁻¹ *
          ((-1 : ℂ) ^ j * (fejerNodeWeight k j : ℂ) *
            (R.coeff m * (Polynomial.monomial m (1 : ℂ)).eval (rieszNode k j))) := by
        rw [h1, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_derivative_eval_one_le {k : ℕ} (hk : 1 ≤ k) {R : Polynomial ℂ}
    (hR : R.natDegree ≤ k) :
    ‖R.derivative.eval 1‖ ≤ (k : ℝ) * diskNorm 1 (fun z ↦ R.eval z) := by
  rw [show ‖R.derivative.eval 1‖ = ‖Complex.I * R.derivative.eval 1‖ by
    rw [norm_mul, Complex.norm_I, one_mul], riesz_interpolation hk hR, norm_mul, norm_inv]
  have h2k : ‖(2 * (k : ℂ))‖ = 2 * (k : ℝ) := by
    rw [show (2 * (k : ℂ)) = ((2 * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2k]
  have hsumle : ‖∑ j ∈ range (2 * k),
      (-1 : ℂ) ^ j * (fejerNodeWeight k j : ℂ) * R.eval (rieszNode k j)‖ ≤
      ∑ j ∈ range (2 * k), fejerNodeWeight k j * diskNorm 1 (fun z ↦ R.eval z) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hnn : 0 ≤ fejerNodeWeight k j := sq_nonneg _
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (norm_le_diskNorm R.continuous.continuousOn
      (by rw [Metric.mem_closedBall, dist_zero_right, norm_rieszNode])) hnn
  calc (2 * (k : ℝ))⁻¹ *
        ‖∑ j ∈ range (2 * k), (-1 : ℂ) ^ j * (fejerNodeWeight k j : ℂ) * R.eval (rieszNode k j)‖
    _ ≤ (2 * (k : ℝ))⁻¹ *
          ∑ j ∈ range (2 * k), fejerNodeWeight k j * diskNorm 1 (fun z ↦ R.eval z) :=
        mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ = (k : ℝ) * diskNorm 1 (fun z ↦ R.eval z) := by
        rw [← Finset.sum_mul, sum_fejerNodeWeight hk]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hk0]

private lemma natDegree_comp_C_mul_X_le {P : Polynomial ℂ} {k : ℕ} (hk : P.natDegree ≤ k) (c : ℂ) :
    (P.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ k := by
  refine (Polynomial.natDegree_comp_le).trans ?_
  have hdeg1 : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le c Polynomial.X).trans (by simp)
  exact (Nat.mul_le_mul_left _ hdeg1).trans (by simpa using hk)

private lemma diskNorm_one_derivative_le {k : ℕ} (hk : 1 ≤ k) {Q : Polynomial ℂ}
    (hQ : Q.natDegree ≤ k) :
    diskNorm 1 (fun z ↦ Q.derivative.eval z) ≤ (k : ℝ) * diskNorm 1 (fun z ↦ Q.eval z) := by
  refine diskNorm_le_of_forall_mem
    (mul_nonneg (Nat.cast_nonneg k) (diskNorm_nonneg 1 _)) fun z hz ↦ ?_
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    Q.derivative.differentiable.diffContOnCl (fun w hw ↦ ?_) hcl
  rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
  set R : Polynomial ℂ := Q.comp (Polynomial.C w * Polynomial.X)
  have hRder : ‖R.derivative.eval 1‖ = ‖Q.derivative.eval w‖ := by
    simp [R, Polynomial.derivative_comp, hw]
  have hRnorm : diskNorm 1 (fun u ↦ R.eval u) ≤ diskNorm 1 (fun u ↦ Q.eval u) := by
    refine diskNorm_le_of_forall_mem (diskNorm_nonneg 1 _) fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hwu : w * u ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hw, one_mul]; exact hu
    simpa [R, Polynomial.eval_comp] using norm_le_diskNorm Q.continuous.continuousOn hwu
  calc
    ‖Q.derivative.eval w‖ = ‖R.derivative.eval 1‖ := hRder.symm
    _ ≤ (k : ℝ) * diskNorm 1 (fun u ↦ R.eval u) :=
      norm_derivative_eval_one_le hk (natDegree_comp_C_mul_X_le hQ w)
    _ ≤ (k : ℝ) * diskNorm 1 (fun u ↦ Q.eval u) :=
      mul_le_mul_of_nonneg_left hRnorm (Nat.cast_nonneg k)

/-- **Bernstein's inequality on closed disks**: for any polynomial `P : Polynomial ℂ` of degree
at most `k` and any radius `r > 0`, `‖P'‖_r ≤ (k / r) ‖P‖_r`. -/
theorem diskNorm_derivative_le_of_natDegree_le {P : Polynomial ℂ} {k : ℕ}
    (hk : P.natDegree ≤ k) {r : ℝ} (hr : 0 < r) :
    diskNorm r (fun z ↦ P.derivative.eval z) ≤ (k : ℝ) / r * diskNorm r (fun z ↦ P.eval z) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hder0 : P.derivative = 0 := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hk) |>.recOn
      fun c hc ↦ by rw [← hc, Polynomial.derivative_C]
    rw [hder0, Nat.cast_zero, zero_div, zero_mul]
    exact diskNorm_le_of_forall_mem le_rfl fun z _ ↦ by simp
  · set Q : Polynomial ℂ := P.comp (Polynomial.C (r : ℂ) * Polynomial.X)
    have hQnorm : diskNorm 1 (fun u ↦ Q.eval u) ≤ diskNorm r (fun z ↦ P.eval z) := by
      refine diskNorm_le_of_forall_mem (diskNorm_nonneg r _) fun u hu ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hru : (r : ℂ) * u ∈ Metric.closedBall (0 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hu
      simpa [Q, Polynomial.eval_comp] using norm_le_diskNorm P.continuous.continuousOn hru
    refine diskNorm_le_of_forall_mem
      (mul_nonneg (div_nonneg (Nat.cast_nonneg k) hr.le) (diskNorm_nonneg r _)) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    set u : ℂ := z / (r : ℂ)
    have hu : u ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact (div_le_one hr).mpr hz
    have hQder : ‖Q.derivative.eval u‖ = ‖P.derivative.eval z‖ * r := by
      have hru : (r : ℂ) * u = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr.ne')
      simp [Q, Polynomial.derivative_comp, hru, Real.norm_of_nonneg hr.le]; ring
    have h3 : ‖P.derivative.eval z‖ * r ≤ (k : ℝ) * diskNorm r (fun z ↦ P.eval z) := by
      rw [← hQder]
      exact (norm_le_diskNorm Q.derivative.continuous.continuousOn hu).trans
        ((diskNorm_one_derivative_le hkpos (natDegree_comp_C_mul_X_le hk (r : ℂ))).trans
          (mul_le_mul_of_nonneg_left hQnorm (Nat.cast_nonneg k)))
    calc ‖P.derivative.eval z‖ = ‖P.derivative.eval z‖ * r / r := by field_simp [hr.ne']
      _ ≤ ((k : ℝ) * diskNorm r (fun z ↦ P.eval z)) / r := div_le_div_of_nonneg_right h3 hr.le
      _ = (k : ℝ) / r * diskNorm r (fun z ↦ P.eval z) := by ring

/-! ### Cauchy Concentric-Disk Derivative Estimate -/

/-- **Cauchy concentric-disk derivative estimate**: if `f` is complex differentiable on
`Metric.ball 0 R` and `0 ≤ r < r₁ < R`, then
`‖f^{(p)}‖_r ≤ (p! * r₁ / (r₁ - r)^(p + 1)) * ‖f‖_{r₁}`. -/
theorem diskNorm_iteratedDeriv_le {r r₁ R : ℝ} {f : ℂ → ℂ} (p : ℕ)
    (hr : 0 ≤ r) (hrr₁ : r < r₁) (hr₁R : r₁ < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    diskNorm r (iteratedDeriv p f) ≤
      (p.factorial : ℝ) * r₁ / (r₁ - r) ^ (p + 1) * diskNorm r₁ f := by
  have hsub1 : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hr₁R
  have hpos : 0 < r₁ - r := sub_pos.mpr hrr₁
  have hnorm_nn : 0 ≤ diskNorm r₁ f := diskNorm_nonneg r₁ f
  have hratio : 1 ≤ r₁ / (r₁ - r) := (one_le_div hpos).mpr (by linarith)
  have hbound_nonneg : 0 ≤ (p.factorial : ℝ) * r₁ / (r₁ - r) ^ (p + 1) * diskNorm r₁ f :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr.trans hrr₁.le))
      (pow_nonneg hpos.le _)) hnorm_nn
  refine diskNorm_le_of_forall_mem hbound_nonneg fun z hz ↦ ?_
  have hball_sub : Metric.closedBall z (r₁ - r) ⊆ Metric.closedBall (0 : ℂ) r₁ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (r₁ - r) + r := add_le_add hw hz
      _ = r₁ := sub_add_cancel r₁ r
  have hdiff_z : DiffContOnCl ℂ f (Metric.ball z (r₁ - r)) :=
    DifferentiableOn.diffContOnCl
      (by rw [closure_ball z hpos.ne']; exact hf.mono (hball_sub.trans hsub1))
  have hsphere : ∀ w ∈ Metric.sphere z (r₁ - r), ‖f w‖ ≤ diskNorm r₁ f := fun w hw ↦
    norm_le_diskNorm (hf.mono hsub1).continuousOn (hball_sub (Metric.sphere_subset_closedBall hw))
  calc ‖iteratedDeriv p f z‖
    _ ≤ (p.factorial : ℝ) * diskNorm r₁ f / (r₁ - r) ^ p :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le p hpos hdiff_z hsphere
    _ = ((p.factorial : ℝ) * diskNorm r₁ f / (r₁ - r) ^ p) * 1 := (mul_one _).symm
    _ ≤ ((p.factorial : ℝ) * diskNorm r₁ f / (r₁ - r) ^ p) * (r₁ / (r₁ - r)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (p.factorial : ℝ) * r₁ / (r₁ - r) ^ (p + 1) * diskNorm r₁ f := by
        rw [pow_succ]; field_simp [hpos.ne']

/-! ### Analytic and Polynomial Vanishing Characterizations -/

private lemma differentiableOn_iteratedDeriv_ball {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) R)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_ball hf k).deriv Metric.isOpen_ball

private lemma differentiableOn_mul_quadratic_second_deriv {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    DifferentiableOn ℂ (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w) (Metric.ball (0 : ℂ) R) :=
  (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 2))).mul
    (differentiableOn_iteratedDeriv_ball hf 2)

private lemma iteratedDeriv_add_eq (k m : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv (k + m) f = iteratedDeriv k (iteratedDeriv m f) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) + m = (n + m) + 1 by omega, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma eqOn_zero_ball_of_eqOn_closedBall {R r : ℝ} {g : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R))
    (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) r, g z = 0) :
    Set.EqOn g 0 (Metric.ball (0 : ℂ) R) := by
  have hev : g =ᶠ[nhds 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    exact h0 z (Metric.ball_subset_closedBall hz)
  exact (hg.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self (hr.trans hrR)) hev

private lemma exists_poly_of_iteratedDeriv_eq_zero {R : ℝ} {f : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hvan : ∀ z ∈ Metric.ball (0 : ℂ) R, iteratedDeriv m f z = 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ m - 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z := by
  refine ⟨∑ n ∈ range m, Polynomial.monomial n ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0), ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun n hn ↦ (Polynomial.natDegree_monomial_le _).trans
      (by have := Finset.mem_range.mp hn; omega)⟩
  · intro z hz
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (Metric.pos_of_mem_ball hz)
    have hderiv0 : ∀ k : ℕ, iteratedDeriv (k + m) f 0 = 0 := fun k ↦ by
      rw [iteratedDeriv_add_eq]
      have heq : iteratedDeriv m f =ᶠ[nhds 0] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds h0mem] with w hw; exact hvan w hw
      rw [heq.iteratedDeriv_eq k]; simp
    have heval_sum : (∑ n ∈ range m,
        Polynomial.monomial n ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)).eval z =
        ∑ n ∈ range m,
          (Polynomial.monomial n ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)).eval z :=
      map_sum (Polynomial.evalRingHom z) _ _
    rw [(Complex.taylorSeries_eq_on_ball' hz hf).symm, tsum_eq_sum (s := range m), heval_sum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [Polynomial.eval_monomial]
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
      rw [add_comm m k, hderiv0 k, mul_zero, zero_mul]

private lemma eq_of_tendsto_ray {δ : ℝ} {z₀ : ℂ} {h₁ h₂ : ℂ → ℂ}
    (hh₁ : ContinuousAt h₁ z₀) (hh₂ : ContinuousAt h₂ z₀)
    (heq : ∀ n : ℕ, h₁ (z₀ + ((δ / ((n : ℝ) + 1) : ℝ) : ℂ)) =
      h₂ (z₀ + ((δ / ((n : ℝ) + 1) : ℝ) : ℂ))) :
    h₁ z₀ = h₂ z₀ := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ z₀ + ((δ / ((n : ℝ) + 1) : ℝ) : ℂ))
      Filter.atTop (nhds z₀) := by
    simpa using (tendsto_const_nhds (x := z₀)).add
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
  exact tendsto_nhds_unique (hh₁.tendsto.comp hlim)
    ((hh₂.tendsto.comp hlim).congr' (Filter.Eventually.of_forall fun n ↦ (heq n).symm))

private lemma eqOn_of_mul_quadratic_eqOn {R : ℝ} {h₁ h₂ : ℂ → ℂ}
    (hh₁ : ContinuousOn h₁ (Metric.ball (0 : ℂ) R))
    (hh₂ : ContinuousOn h₂ (Metric.ball (0 : ℂ) R))
    (hmul : ∀ z ∈ Metric.ball (0 : ℂ) R, z * (z + 2) * h₁ z = z * (z + 2) * h₂ z) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, h₁ z = h₂ z := by
  intro z hz
  have hne_imp : ∀ w ∈ Metric.ball (0 : ℂ) R, w ≠ 0 → w ≠ -2 → h₁ w = h₂ w := fun w hw hw0 hw2 ↦
    mul_left_cancel₀ (mul_ne_zero hw0 (fun h ↦ hw2 (by linear_combination h))) (hmul w hw)
  by_cases hz0 : z = 0
  · subst hz0
    have hR0 : 0 < R := Metric.pos_of_mem_ball hz
    refine eq_of_tendsto_ray (δ := min R 2 / 2)
      (hh₁.continuousAt (Metric.isOpen_ball.mem_nhds hz))
      (hh₂.continuousAt (Metric.isOpen_ball.mem_nhds hz)) fun n ↦ ?_
    have hpos : 0 < min R 2 / 2 / ((n : ℝ) + 1) := by positivity
    have hle : min R 2 / 2 / ((n : ℝ) + 1) ≤ min R 2 / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmem : (0 : ℂ) + ((min R 2 / 2 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [zero_add, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      linarith [min_le_left R 2]
    refine hne_imp _ hmem (by rw [zero_add]; exact Complex.ofReal_ne_zero.mpr hpos.ne') fun h2 ↦ ?_
    have hre := congr_arg Complex.re h2
    simp only [zero_add, Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at hre; linarith
  · by_cases hz2 : z = -2
    · subst hz2
      have hbn : ‖(-2 : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have h2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
      have hR2 : 0 < R - 2 := by linarith
      refine eq_of_tendsto_ray (δ := min (R - 2) 2 / 2)
        (hh₁.continuousAt (Metric.isOpen_ball.mem_nhds hz))
        (hh₂.continuousAt (Metric.isOpen_ball.mem_nhds hz)) fun n ↦ ?_
      have hpos : 0 < min (R - 2) 2 / 2 / ((n : ℝ) + 1) := by positivity
      have hle : min (R - 2) 2 / 2 / ((n : ℝ) + 1) ≤ min (R - 2) 2 / 2 :=
        div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem : (-2 : ℂ) + ((min (R - 2) 2 / 2 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈
          Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖(-2 : ℂ) + ((min (R - 2) 2 / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)‖
          _ ≤ ‖(-2 : ℂ)‖ + ‖((min (R - 2) 2 / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = 2 + min (R - 2) 2 / 2 / ((n : ℝ) + 1) := by
              rw [h2n, Complex.norm_real, Real.norm_of_nonneg hpos.le]
          _ < R := by linarith [min_le_left (R - 2) 2]
      refine hne_imp _ hmem (fun h0eq ↦ ?_) (fun h2eq ↦ ?_)
      · have hre := congr_arg Complex.re h0eq
        simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re,
          Complex.zero_re] at hre; linarith [min_le_right (R - 2) 2]
      · have hre := congr_arg Complex.re h2eq
        simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re] at hre
        linarith
    · exact hne_imp z hz hz0 hz2

/-- If `f` is analytic on `Metric.ball 0 R` and `z * (z + 2) * iteratedDeriv 2 f z = 0` on a
closed subdisk `Metric.closedBall 0 r` (`0 < r < R`), then `f` agrees on `Metric.ball 0 R` with
a polynomial of degree at most `1`. -/
theorem exists_poly_deg_le_one_of_mul_second_deriv_eq_zero {R r : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z * (z + 2) * iteratedDeriv 2 f z = 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z := by
  have hvan_g := eqOn_zero_ball_of_eqOn_closedBall hr hrR
    (differentiableOn_mul_quadratic_second_deriv hf) h0
  have hvan_d2 : ∀ z ∈ Metric.ball (0 : ℂ) R, iteratedDeriv 2 f z = 0 :=
    eqOn_of_mul_quadratic_eqOn (differentiableOn_iteratedDeriv_ball hf 2).continuousOn
      continuousOn_const fun z hz ↦ by simpa using hvan_g hz
  simpa using exists_poly_of_iteratedDeriv_eq_zero (m := 2) (by omega) hf hvan_d2

/-- If `f` is analytic on `Metric.ball 0 R` (`2 < R`) and the `p`-th derivative of
`w ↦ w * (w + 2) * iteratedDeriv 2 f w` vanishes on `Metric.closedBall 0 r` (`0 < r < R`),
then `f` agrees on `Metric.ball 0 R` with a polynomial of degree at most `max 1 (p - 1)`. -/
theorem exists_poly_deg_le_of_iteratedDeriv_mul_second_deriv_eq_zero {R r : ℝ} {f : ℂ → ℂ}
    {p : ℕ} (hR : 2 < R) (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      iteratedDeriv p (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w) z = 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ max 1 (p - 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using exists_poly_deg_le_one_of_mul_second_deriv_eq_zero hr hrR hf (by simpa using h0)
  · have hd2 := differentiableOn_iteratedDeriv_ball hf 2
    have hg := differentiableOn_mul_quadratic_second_deriv hf
    obtain ⟨Q, hQdeg, hQg⟩ := exists_poly_of_iteratedDeriv_eq_zero hp hg
      (eqOn_zero_ball_of_eqOn_closedBall hr hrR (differentiableOn_iteratedDeriv_ball hg p) h0)
    have h2n : ‖(-2 : ℂ)‖ = 2 := by norm_num
    have hm2mem : (-2 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, h2n]; exact hR
    have hQ0 : Q.eval 0 = 0 := by
      have := hQg 0 (Metric.mem_ball_self (by linarith)); simp at this; exact this.symm
    have hQm2 : Q.eval (-2) = 0 := by
      have := hQg (-2) hm2mem; simp at this; exact this.symm
    obtain ⟨Q₁, rfl⟩ : Polynomial.X ∣ Q := by simpa using Polynomial.dvd_iff_isRoot.mpr hQ0
    have hQ1m2 : Q₁.eval (-2) = 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_X] at hQm2
      exact (mul_eq_zero.mp hQm2).resolve_left (by norm_num)
    obtain ⟨S, rfl⟩ : (Polynomial.X - Polynomial.C (-2)) ∣ Q₁ :=
      Polynomial.dvd_iff_isRoot.mpr hQ1m2
    have hquad : Polynomial.X * ((Polynomial.X - Polynomial.C (-2)) * S) =
        (Polynomial.X * (Polynomial.X + Polynomial.C 2)) * S := by simp [sub_eq_add_neg, mul_assoc]
    rw [hquad] at hQg hQdeg
    by_cases hS : S = 0
    · subst hS
      obtain ⟨P, hPdeg, hPf⟩ := exists_poly_of_iteratedDeriv_eq_zero (m := 2) (by omega) hf
        (eqOn_of_mul_quadratic_eqOn hd2.continuousOn continuousOn_const fun z hz ↦ by
          simpa using hQg z hz)
      exact ⟨P, hPdeg.trans (le_max_left 1 (p - 1)), hPf⟩
    · have hlin_ne : (Polynomial.X : Polynomial ℂ) + Polynomial.C (2 : ℂ) ≠ 0 := fun h ↦ by
        have hev := congr_arg (Polynomial.eval (0 : ℂ)) h; simp at hev
      have hSdeg : 2 + S.natDegree ≤ p - 1 := by
        have hmul_deg := Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero hlin_ne) hS
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hlin_ne,
          Polynomial.natDegree_X, Polynomial.natDegree_X_add_C] at hmul_deg
        linarith
      have hvan_d2 : ∀ z ∈ Metric.ball (0 : ℂ) R, iteratedDeriv 2 f z = S.eval z :=
        eqOn_of_mul_quadratic_eqOn hd2.continuousOn S.continuous.continuousOn fun z hz ↦ by
          simpa [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
            Polynomial.eval_C] using hQg z hz
      have hvan_fp : ∀ z ∈ Metric.ball (0 : ℂ) R, iteratedDeriv p f z = 0 := fun z hz ↦ by
        rw [show p = (p - 2) + 2 by omega, iteratedDeriv_add_eq]
        have heq : iteratedDeriv 2 f =ᶠ[nhds z] fun w ↦ S.eval w := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact hvan_d2 w hw
        have hiter : iteratedDeriv (p - 2) (fun w ↦ S.eval w) =
            fun w ↦ (derivative^[p - 2] S).eval w := by
          induction (p - 2) with
          | zero => simp
          | succ n ih =>
            rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
            ext w; exact ((derivative^[n] S).hasDerivAt w).deriv
        rw [heq.iteratedDeriv_eq (p - 2), hiter, Polynomial.iterate_derivative_eq_zero (by omega)]
        simp
      obtain ⟨P, hPdeg, hPf⟩ := exists_poly_of_iteratedDeriv_eq_zero hp hf hvan_fp
      exact ⟨P, hPdeg.trans (le_max_right 1 (p - 1)), hPf⟩

/-- Strict positivity `0 < diskNorm r (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w)` whenever `f`
is analytic on `Metric.ball 0 R` (`0 < r < R`) and is not a polynomial of degree at most `1`. -/
theorem diskNorm_mul_second_deriv_pos {R r : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hnot : ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) :
    0 < diskNorm r (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w) := by
  by_contra hle
  exact hnot (exists_poly_deg_le_one_of_mul_second_deriv_eq_zero hr hrR hf
    (eqOn_zero_closedBall_of_diskNorm_eq_zero
      ((differentiableOn_mul_quadratic_second_deriv hf).continuousOn.mono
        (Metric.closedBall_subset_ball hrR)) (le_antisymm (not_lt.mp hle) (diskNorm_nonneg r _))))

/-- Strict positivity `0 < diskNorm r (iteratedDeriv p (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w))`
whenever `f` is analytic on `Metric.ball 0 R` (`2 < R`, `0 < r < R`) and is not a polynomial of
degree at most `max 1 (p - 1)`. -/
theorem diskNorm_iteratedDeriv_mul_second_deriv_pos {R r : ℝ} {f : ℂ → ℂ} {p : ℕ}
    (hR : 2 < R) (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hnot : ¬ ∃ P : Polynomial ℂ, P.natDegree ≤ max 1 (p - 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = P.eval z) :
    0 < diskNorm r (iteratedDeriv p (fun w ↦ w * (w + 2) * iteratedDeriv 2 f w)) := by
  by_contra hle
  exact hnot (exists_poly_deg_le_of_iteratedDeriv_mul_second_deriv_eq_zero hR hr hrR hf
    (eqOn_zero_closedBall_of_diskNorm_eq_zero
      ((differentiableOn_iteratedDeriv_ball
        (differentiableOn_mul_quadratic_second_deriv hf) p).continuousOn.mono
        (Metric.closedBall_subset_ball hrR)) (le_antisymm (not_lt.mp hle) (diskNorm_nonneg r _))))

end Papers.arxiv_1506_07010
