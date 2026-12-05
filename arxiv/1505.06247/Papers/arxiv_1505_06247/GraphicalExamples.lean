module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, "On a linear non-homogeneous ordinary
differential equation of the higher order whose coefficients are real-valued simple step
functions", arXiv:1505.06247 (v1), https://arxiv.org/abs/1505.06247. Original paper copyright (c)
2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1505_06247.MainTheorems

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries

/-!
# Explicit Step-Coefficient and Constant-Coefficient Benchmark ODEs and Regularity Sharpness

Concrete solutions, piecewise Fourier-differentiable representations, multi-theorem instantiations,
and active-order regularity sharpness for higher-order linear non-homogeneous ordinary differential
equations on $[-\pi, \pi[$ and $[-l, l[$:

1. **22nd-order step-coefficient benchmark ODE on $[-\pi, \pi[$**:
   `Papers.arxiv_1505_06247.ode41Forcing` and `Papers.arxiv_1505_06247.ode41Solution`, exact
   simplified rational formulas `Papers.arxiv_1505_06247.ode41Branch_zero`,
   `Papers.arxiv_1505_06247.ode41Branch_one`, `Papers.arxiv_1505_06247.ode41Branch_two`, and
   `Papers.arxiv_1505_06247.ode41Branch_three` for all four quarter branches, membership
   `Papers.arxiv_1505_06247.memPiQuarterFourierDiff22_ode41Solution` in
   $FD^{(22)}([-\pi, \pi[ \setminus \{-\pi/2, 0, \pi/2\})$, $C^{22}$ regularity and ODE solution
   `Papers.arxiv_1505_06247.contDiffOn_and_isODESolutionOn_ode41`, and the explicit 6-term
   22nd-order differential equation `Papers.arxiv_1505_06247.ode41Solution_satisfies_eq_4_1`.
2. **Piecewise $FD^{(2M)}$ solutions for general trigonometric-polynomial forcing**:
   `Papers.arxiv_1505_06247.memPiecewiseFourierDiff_and_isODESolutionOn_of_trigPartialSum`, showing
   that for any $2M$-th order simple step-coefficient ODE on $[-l, l[$ forced by a trigonometric
   polynomial of order $K$, the variable-coefficient particular series belongs to
   `Papers.arxiv_1505_06247.MemPiecewiseFourierDiff P (2 * M)` and solves the ODE on
   $(-l, l) \setminus P.\mathrm{interiorBreakpoints}$.
3. **2nd-order constant-coefficient benchmark ODE and four-quarter step embedding**:
   `Papers.arxiv_1505_06247.ode44Forcing` and `Papers.arxiv_1505_06247.ode44Solution`, series
   identification `Papers.arxiv_1505_06247.constCoeffParticularSeries_ode44Forcing` for all
   $1 \le m$, instantiations of the constant-coefficient limit theorem
   (`Papers.arxiv_1505_06247.isConstODESolutionOn_ode44_via_limit`), $\ell^1$ series theorem at
   both $m = 1$ (`Papers.arxiv_1505_06247.memFourierDiff_and_isConstODESolutionOn_ode44`) and
   $m = 11$ (`Papers.arxiv_1505_06247.isConstODESolutionOn_ode44_order22`), quadratic-Hölder
   theorem (`Papers.arxiv_1505_06247.isConstODESolutionOn_ode44_via_quadratic_holder`), and
   four-quarter step theorem (`Papers.arxiv_1505_06247.isODESolutionOn_ode44_piQuarter_step`),
   together with the global identity `Papers.arxiv_1505_06247.ode44Solution_satisfies_eq_4_4`.
4. **Sharpness witness for `activeOrder` when $A_{2m} = 0$**:
   `Papers.arxiv_1505_06247.degZeroCoeff`, `Papers.arxiv_1505_06247.invSqCosSeries`, and
   `Papers.arxiv_1505_06247.degZeroCoeff_sharpness_witness`, showing that when $m = 1$ and
   $A_0 = 1, A_1 = A_2 = 0$ (`activeOrder 1 degZeroCoeff = 0`), continuous $\ell^1$-Fourier forcing
   yields a valid `IsConstODESolutionOn` particular series on $[-\pi, \pi[$ that does not belong to
   $FD^{(2)}[-\pi, \pi[$.

## Main declarations

- `Papers.arxiv_1505_06247.ode41Forcing`, `Papers.arxiv_1505_06247.ode41Solution`,
  `Papers.arxiv_1505_06247.ode41Branch_zero`, `Papers.arxiv_1505_06247.ode41Branch_one`,
  `Papers.arxiv_1505_06247.ode41Branch_two`, `Papers.arxiv_1505_06247.ode41Branch_three`,
  `Papers.arxiv_1505_06247.ode41Solution_eq_ode41Branch`,
  `Papers.arxiv_1505_06247.memPiQuarterFourierDiff22_ode41Solution`,
  `Papers.arxiv_1505_06247.contDiffOn_and_isODESolutionOn_ode41`,
  `Papers.arxiv_1505_06247.ode41Solution_satisfies_eq_4_1`: 22nd-order step-coefficient benchmark
  ODE (4.1) and Definition 4.1.
- `Papers.arxiv_1505_06247.memPiecewiseFourierDiff_and_isODESolutionOn_of_trigPartialSum`: general
  trigonometric-polynomial forcing theorem on a partition `P` (Remark 4.1).
- `Papers.arxiv_1505_06247.ode44Forcing`, `Papers.arxiv_1505_06247.ode44Solution`,
  `Papers.arxiv_1505_06247.constCoeffParticularSeries_ode44Forcing`,
  `Papers.arxiv_1505_06247.memFourierDiff_ode44Solution`,
  `Papers.arxiv_1505_06247.memPiQuarterFourierDiff22_ode44Solution`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_ode44_via_limit`,
  `Papers.arxiv_1505_06247.memFourierDiff_and_isConstODESolutionOn_ode44`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_ode44_order22`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_ode44_via_quadratic_holder`,
  `Papers.arxiv_1505_06247.isODESolutionOn_ode44_piQuarter_step`,
  `Papers.arxiv_1505_06247.ode44Solution_satisfies_eq_4_4`: 2nd-order constant-coefficient ODE
  (4.4) and Remark 4.2.
- `Papers.arxiv_1505_06247.degZeroCoeff`, `Papers.arxiv_1505_06247.invSqCosSeries`,
  `Papers.arxiv_1505_06247.degZeroCoeff_sharpness_witness`: active-order regularity sharpness when
  $A_{2m} = 0$.

## Source correspondence

- `arXiv:1505.06247v1` (`PanGioCharg.tex`), Section 4:
  22nd-order equation (4.1) and Definition 4.1 (lines 516--682), Remark 4.1 (lines 695--702), and
  Remark 4.2 and 2nd-order equation (4.4) (lines 705--743).
- `arXiv:1505.06247v1`, Section 2: Theorem 2.2 active differentiation order bound (lines 210--232).

## Formalization notes

- **Section 4 MATLAB listings (`arXiv:1505.06247v1`, lines 669--670 and 739--741)**:
  Line 670 repeats `O3(i)^2+S3(i)^2~=0` in place of `O4(i)^2+S4(i)^2~=0`, and lines 739--741 swap
  the cosine and sine coefficient arrays `C` and `D` relative to equation (4.4)
  ($\Psi - \Psi'' = 1/2 + \cos x$, which has $c_0 = 1, c_1 = 1, d_1 = 0$). Here equations (4.1) and
  (4.4) are formalized directly from their mathematical statements.
- **Active differentiation order when $A_{2m} = 0$ (`arXiv:1505.06247v1`, lines 210--232)**:
  When $A_{2m} = 0$ (as in Section 4's embedding of equation (4.4) into the $m = 11$ solver at
  lines 731--743, or `Papers.arxiv_1505_06247.degZeroCoeff` at $m = 1$), $\ell^1$ forcing
  guarantees membership in $FD^{(\mathrm{activeOrder}(m, A))}[-l, l[$ rather than
  $FD^{(2m)}[-l, l[$ in general, as witnessed by
  `Papers.arxiv_1505_06247.degZeroCoeff_sharpness_witness`.
-/

public section

open Filter Function Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_1505_06247

/-! ### Shared helpers for constant partitions, truncated harmonics, and congruence -/

private lemma jointBreakpoints_const {ι : Type*} [Nonempty ι] {l : ℝ} {s : ℕ}
    (P : IntervalPartition l s) :
    jointBreakpoints (fun _ : ι ↦ P) = P.interiorBreakpoints := by
  rw [jointBreakpoints_def, Set.iUnion_const]

private lemma trigPartialSum_trunc_eq_of_le (l c₀ : ℝ) (c d : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N)
    (x : ℝ) :
    Fourier.trigPartialSum l c₀ (fun k ↦ if k ≤ K then c k else 0)
        (fun k ↦ if k ≤ K then d k else 0) N x =
      Fourier.trigPartialSum l c₀ c d K x := by
  rw [Fourier.trigPartialSum_def, Fourier.trigPartialSum_def]
  congr 1
  have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hKN
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    simp [hkK]
  · intro k hk hnot
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnotK : ¬ k ≤ K := fun hkK ↦ hnot (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
    simp [hnotK]

private lemma tendsto_trigPartialSum_trunc (l c₀ : ℝ) (c d : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    Filter.Tendsto
      (fun N ↦ Fourier.trigPartialSum l c₀ (fun k ↦ if k ≤ K then c k else 0)
        (fun k ↦ if k ≤ K then d k else 0) N x)
      Filter.atTop (𝓝 (Fourier.trigPartialSum l c₀ c d K x)) :=
  tendsto_atTop_of_eventually_const (i₀ := K) fun _ hKN ↦
    trigPartialSum_trunc_eq_of_le l c₀ c d hKN x

private lemma isFourierSeqInL1_trunc (c₀ : ℝ) (c d : ℕ → ℝ) (K : ℕ) :
    IsFourierSeqInL1 c₀ (fun k ↦ if k ≤ K then c k else 0)
      (fun k ↦ if k ≤ K then d k else 0) := by
  rw [isFourierSeqInL1_iff]
  refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
  have hkK : ¬ k + 1 ≤ K := by simp only [Finset.mem_range, not_lt] at hk; omega
  simp [hkK]

private lemma isODESolutionOn_congr_fun {m : ℕ} {A : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {S : Set ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ} (hΨ : Set.EqOn Ψ₁ Ψ₂ S)
    (hsol : IsODESolutionOn m A f S Ψ₁) :
    IsODESolutionOn m A f S Ψ₂ := by
  rw [isODESolutionOn_iff] at hsol ⊢
  refine ⟨fun x hx n hn hAn j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have hcongr := iteratedDerivWithin_congr (n := j) hΨ.symm
    filter_upwards [hsol.1 x hx n hn hAn j hj, self_mem_nhdsWithin] with y hd hy
    exact hd.congr hcongr (hcongr hy)
  · rw [varDiffOpWithin_def, ← hsol.2 x hx, varDiffOpWithin_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [iteratedDerivWithin_congr hΨ.symm hx]

private lemma constCoeffParticularSeries_congr_modes (l : ℝ) (m : ℕ) (A : ℕ → ℝ) (c₀ : ℝ)
    {c₁ c₂ d₁ d₂ : ℕ → ℝ} (hc : ∀ k : ℕ, 1 ≤ k → c₁ k = c₂ k)
    (hd : ∀ k : ℕ, 1 ≤ k → d₁ k = d₂ k) (x : ℝ) :
    constCoeffParticularSeries l m A c₀ c₁ d₁ x =
      constCoeffParticularSeries l m A c₀ c₂ d₂ x := by
  rw [constCoeffParticularSeries_def, constCoeffParticularSeries_def, Fourier.trigSeries_def,
    Fourier.trigSeries_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  rw [resolvedCosCoeff_def, resolvedCosCoeff_def, resolvedSinCoeff_def, resolvedSinCoeff_def,
    hc (k + 1) hk1, hd (k + 1) hk1]

/-! ### 1. 22nd-order step-coefficient ODE (4.1) and Definition 4.1 -/

/-- Right-hand side forcing $f(x) = 1 + 2\cos x$ of the 22nd-order step-coefficient ODE on
$[-\pi, \pi[$. -/
noncomputable def ode41Forcing (x : ℝ) : ℝ :=
  1 + 2 * Real.cos x

/-- Definitional unfolding of `ode41Forcing`. -/
theorem ode41Forcing_def (x : ℝ) : ode41Forcing x = 1 + 2 * Real.cos x := by rfl

/-- Value of `ode41Forcing` at $x = 0$. -/
@[simp, grind =]
theorem ode41Forcing_zero : ode41Forcing 0 = 3 := by
  rw [ode41Forcing_def, Real.cos_zero]
  norm_num

/-- Particular solution series $\Psi(x)$ for the 22nd-order step-coefficient ODE with forcing
$1 + 2\cos x$ on $[-\pi, \pi[$. -/
noncomputable def ode41Solution (x : ℝ) : ℝ :=
  varParticularSeries Real.pi 11 ode41Coeff 2 (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0) x

/-- Definitional unfolding of `ode41Solution`. -/
theorem ode41Solution_def (x : ℝ) :
    ode41Solution x =
      varParticularSeries Real.pi 11 ode41Coeff 2 (fun k ↦ if k = 1 then 2 else 0)
        (fun _ ↦ 0) x := by rfl

private noncomputable def ode41BranchSigma (q : Fin 4) : ℝ :=
  ode41Val ⟨0, by decide⟩ q - ode41Val ⟨2, by decide⟩ q - ode41Val ⟨14, by decide⟩ q +
    ode41Val ⟨20, by decide⟩ q - ode41Val ⟨22, by decide⟩ q

private noncomputable def ode41BranchOmega (q : Fin 4) : ℝ :=
  ode41Val ⟨5, by decide⟩ q

private lemma sigmaConst_ode41BranchCoeff_one (q : Fin 4) :
    sigmaConst Real.pi 11 (fun n ↦ if h : n < 23 then ode41Val ⟨n, h⟩ q else 0) 1 =
      ode41BranchSigma q := by
  have hpi : ((1 : ℕ) : ℝ) * Real.pi / Real.pi = 1 := by
    simp [Real.pi_ne_zero]
  have hsub : ({0, 1, 7, 10, 11} : Finset ℕ) ⊆ Finset.range 12 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by decide)
  rw [sigmaConst_def, ← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hpi, one_pow, mul_one]
    norm_num only [Nat.mul_zero, Nat.mul_one, dite_true]
    rw [ode41BranchSigma]
    ring
  · intro j hj hnot
    have hj_lt : j < 12 := Finset.mem_range.mp hj
    have h2j : 2 * j < 23 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h0, h1, h7, h10, h11⟩ := hnot
    have hval0 : ode41Val ⟨2 * j, h2j⟩ = 0 := by
      rw [ode41Val_def]
      interval_cases j <;> first
        | rfl
        | exact False.elim (h0 rfl)
        | exact False.elim (h1 rfl)
        | exact False.elim (h7 rfl)
        | exact False.elim (h10 rfl)
        | exact False.elim (h11 rfl)
    simp [h2j, hval0]

private lemma omegaConst_ode41BranchCoeff_one (q : Fin 4) :
    omegaConst Real.pi 11 (fun n ↦ if h : n < 23 then ode41Val ⟨n, h⟩ q else 0) 1 =
      ode41BranchOmega q := by
  rw [omegaConst_def, Finset.sum_eq_single 2]
  · simp [Real.pi_ne_zero, ode41BranchOmega]
  · intro j hj hj2
    have hj_lt : j < 11 := Finset.mem_range.mp hj
    have h2j1 : 2 * j + 1 < 23 := by omega
    have hval0 : ode41Val ⟨2 * j + 1, h2j1⟩ = 0 := by
      rw [ode41Val_def]
      interval_cases j <;> first | rfl | exact False.elim (hj2 rfl)
    simp [h2j1, hval0]
  · exact fun h2 ↦ False.elim (h2 (Finset.mem_range.mpr (by decide)))

private lemma ode41Branch_eq_linear_comb (q : Fin 4) (x : ℝ) :
    ode41Branch q x =
      1 + (2 * ode41BranchSigma q / (ode41BranchSigma q ^ 2 + ode41BranchOmega q ^ 2)) *
          Real.cos x +
        (2 * ode41BranchOmega q / (ode41BranchSigma q ^ 2 + ode41BranchOmega q ^ 2)) *
          Real.sin x := by
  have harg : ((1 : ℕ) : ℝ) * Real.pi * x / Real.pi = x := by
    simp only [Nat.cast_one, one_mul]
    exact mul_div_cancel_left₀ x Real.pi_ne_zero
  rw [ode41Branch_eq_trigPartialSum, Fourier.trigPartialSum_eq_sum_range, Finset.sum_range_one,
    zero_add, harg, resolvedCosCoeff_def, resolvedSinCoeff_def,
    sigmaConst_ode41BranchCoeff_one, omegaConst_ode41BranchCoeff_one]
  simp only [↓reduceIte, zero_mul, sub_zero, add_zero]
  ring

/-- Exact closed-form rational trigonometric formula for `ode41Branch 0` (the $[-\pi, -\pi/2[$
branch of `ode41Solution`). -/
theorem ode41Branch_zero (x : ℝ) :
    ode41Branch 0 x = 1 + (8900 / 3961) * Real.cos x + (100 / 3961) * Real.sin x := by
  rw [ode41Branch_eq_linear_comb]
  simp only [ode41BranchSigma, ode41BranchOmega, ode41Val_def, Matrix.cons_val_zero]
  norm_num

/-- Exact closed-form rational trigonometric formula for `ode41Branch 1` (the $[-\pi/2, 0[$
branch of `ode41Solution`). -/
theorem ode41Branch_one (x : ℝ) :
    ode41Branch 1 x =
      1 + (2226000 / 1238869) * Real.cos x - (20000 / 1238869) * Real.sin x := by
  rw [ode41Branch_eq_linear_comb]
  simp only [ode41BranchSigma, ode41BranchOmega, ode41Val_def, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  norm_num
  ring

/-- Exact closed-form rational trigonometric formula for `ode41Branch 2` (the $[0, \pi/2[$
branch of `ode41Solution`). -/
theorem ode41Branch_two (x : ℝ) :
    ode41Branch 2 x =
      1 + (280540000 / 196757129) * Real.cos x + (400000 / 196757129) * Real.sin x := by
  rw [ode41Branch_eq_linear_comb]
  simp only [ode41BranchSigma, ode41BranchOmega, ode41Val_def, Fin.isValue, Matrix.cons_val]
  norm_num

/-- Exact closed-form rational trigonometric formula for `ode41Branch 3` (the $[\pi/2, \pi[$
branch of `ode41Solution`). -/
theorem ode41Branch_three (x : ℝ) :
    ode41Branch 3 x =
      1 + (155060000 / 60109409) * Real.cos x - (400000 / 60109409) * Real.sin x := by
  rw [ode41Branch_eq_linear_comb]
  simp only [ode41BranchSigma, ode41BranchOmega, ode41Val_def, Fin.isValue, Matrix.cons_val]
  norm_num
  ring

/-- On the $q$-th quarter-subinterval of $[-\pi, \pi[$, `ode41Solution` agrees with
`ode41Branch q`. -/
theorem ode41Solution_eq_ode41Branch {q : Fin 4} {x : ℝ}
    (hx : x ∈ piQuarterPartition.subinterval q) :
    ode41Solution x = ode41Branch q x := by
  rw [ode41Solution_def]
  exact varParticularSeries_ode41Coeff_eq_ode41Branch hx

/-- `ode41Solution` belongs to the four-quarter piecewise space
$FD^{(22)}([-\pi, \pi[ \setminus \{-\pi/2, 0, \pi/2\})$. -/
theorem memPiQuarterFourierDiff22_ode41Solution :
    MemPiQuarterFourierDiff22 ode41Solution := by
  rw [memPiQuarterFourierDiff22_iff_memPiecewiseFourierDiff, memPiecewiseFourierDiff_iff]
  refine ⟨ode41Branch, fun q ↦ ?_, fun x hx ↦ ?_⟩
  · rw [funext (ode41Branch_eq_trigPartialSum q)]
    exact memFourierDiff_trigPartialSum Real.pi_pos 2 _ _ 1 22
  · rw [ode41Solution_def]
    exact varParticularSeries_ode41Coeff_eq_sum_indicator hx

private lemma ode41Forcing_eq_trigPartialSum (x : ℝ) :
    Fourier.trigPartialSum Real.pi 2 (fun k ↦ if k = 1 then 2 else 0) (fun _ ↦ 0) 1 x =
      ode41Forcing x := by
  have harg : ((1 : ℕ) : ℝ) * Real.pi * x / Real.pi = x := by
    simp only [Nat.cast_one, one_mul]
    exact mul_div_cancel_left₀ x Real.pi_ne_zero
  rw [Fourier.trigPartialSum_eq_sum_range, Finset.sum_range_one, ode41Forcing_def, harg]
  norm_num

private lemma contDiffOn_and_isODESolutionOn_and_varDiffOp_ode41 :
    ContDiffOn ℝ 22 ode41Solution (Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2}) ∧
      IsODESolutionOn 11 ode41Coeff ode41Forcing
        (Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2}) ode41Solution ∧
      ∀ x ∈ Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2},
        varDiffOp 11 ode41Coeff ode41Solution x = ode41Forcing x := by
  let c : ℕ → ℝ := fun k ↦ if k = 1 then 2 else 0
  let d : ℕ → ℝ := fun _ ↦ 0
  have hA : ∀ (n : Fin 23), ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
      ode41Coeff n.1 x = stepFun piQuarterPartition (ode41Val n) x := fun n x _ ↦ by
    simp [ode41Coeff_def, n.2]
  have hA0 : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, ode41Coeff 0 x ≠ 0 := fun x hx ↦ by
    rw [ode41Coeff_zero_of_mem_Ico hx]
    exact one_ne_zero
  have hA22 : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, ode41Coeff (2 * 11) x ≠ 0 :=
    fun _ hx ↦ ode41Coeff_twentyTwo_ne_zero hx
  have hden : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, ∀ k : ℕ, 1 ≤ k →
      sigmaVar Real.pi 11 ode41Coeff k x ^ 2 +
        omegaVar Real.pi 11 ode41Coeff k x ^ 2 ≠ 0 :=
    fun _ hx _ hk ↦ (sigmaVar_sq_add_omegaVar_sq_ode41Coeff_pos hk hx).ne'
  have hf : ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum Real.pi 2 c d N x)
        Filter.atTop (𝓝 (ode41Forcing x)) := fun x _ ↦ by
    rw [← ode41Forcing_eq_trigPartialSum x]
    refine (tendsto_trigPartialSum_trunc Real.pi 2 c d 1 x).congr fun N ↦ ?_
    rw [Fourier.trigPartialSum_def, Fourier.trigPartialSum_def]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hc_eq : (if k ≤ 1 then c k else 0) = c k := by
      by_cases hk_le : k ≤ 1
      · simp [hk_le]
      · simp [c, hk_le, show k ≠ 1 by omega]
    simp [hc_eq, d]
  have hl1 : IsFourierSeqInL1 2 c d := by
    rw [isFourierSeqInL1_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
    simp [c, d, hk0]
  have hmain := contDiffOn_and_isODESolutionOn_stepCoeff_of_leading_ne_zero Real.pi_pos
    (fun _ : Fin 23 ↦ piQuarterPartition) ode41Val hA hA0 hA22 hden hf hl1
  have hjb : jointBreakpoints (fun _ : Fin 23 ↦ piQuarterPartition) =
      {-Real.pi / 2, 0, Real.pi / 2} := by
    rw [jointBreakpoints_const, piQuarterPartition_interiorBreakpoints]
  have hΨ : varParticularSeries Real.pi 11 ode41Coeff 2 c d = ode41Solution :=
    funext fun x ↦ (ode41Solution_def x).symm
  rw [hjb, hΨ] at hmain
  exact hmain

/-- Away from the three interior quarter-breakpoints $\{-\pi/2, 0, \pi/2\}$, `ode41Solution` is
$C^{22}$ on $(-\pi, \pi) \setminus \{-\pi/2, 0, \pi/2\}$ and solves the 22nd-order step-coefficient
ODE with forcing `ode41Forcing`. -/
theorem contDiffOn_and_isODESolutionOn_ode41 :
    ContDiffOn ℝ 22 ode41Solution
        (Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2}) ∧
      IsODESolutionOn 11 ode41Coeff ode41Forcing
        (Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2}) ode41Solution :=
  ⟨contDiffOn_and_isODESolutionOn_and_varDiffOp_ode41.1,
    contDiffOn_and_isODESolutionOn_and_varDiffOp_ode41.2.1⟩

/-- Explicit 6-term 22nd-order differential equation satisfied by `ode41Solution` at every
$x \in (-\pi, \pi) \setminus \{-\pi/2, 0, \pi/2\}$. -/
theorem ode41Solution_satisfies_eq_4_1 {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2}) :
    ode41Solution x +
        ode41Coeff 2 x * iteratedDeriv 2 ode41Solution x +
        ode41Coeff 5 x * iteratedDeriv 5 ode41Solution x +
        ode41Coeff 14 x * iteratedDeriv 14 ode41Solution x +
        ode41Coeff 20 x * iteratedDeriv 20 ode41Solution x +
        ode41Coeff 22 x * iteratedDeriv 22 ode41Solution x =
      1 + 2 * Real.cos x := by
  have hop := contDiffOn_and_isODESolutionOn_and_varDiffOp_ode41.2.2 x hx
  rw [varDiffOp_def, ode41Forcing_def] at hop
  have hsub : ({0, 2, 5, 14, 20, 22} : Finset ℕ) ⊆ Finset.range 23 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by decide)
  rw [← Finset.sum_subset hsub] at hop
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hop
    rw [iteratedDeriv_zero, ode41Coeff_zero_of_mem_Ico (Set.Ioo_subset_Ico_self hx.1),
      one_mul] at hop
    linarith
  · intro n hn hnot
    have hn_lt : n < 23 := Finset.mem_range.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h0, h2, h5, h14, h20, h22⟩ := hnot
    have hval0 : ode41Val ⟨n, hn_lt⟩ = 0 := by
      rw [ode41Val_def]
      interval_cases n <;> first
        | rfl
        | exact False.elim (h0 rfl)
        | exact False.elim (h2 rfl)
        | exact False.elim (h5 rfl)
        | exact False.elim (h14 rfl)
        | exact False.elim (h20 rfl)
        | exact False.elim (h22 rfl)
    have hcoeff0 : ode41Coeff n x = 0 := by
      simp [ode41Coeff_def, hn_lt, hval0, stepFun_def]
    rw [hcoeff0, zero_mul]

/-! ### 2. General trigonometric-polynomial forcing for step-coefficient ODEs (Remark 4.1) -/

/-- For any $0 < l$, order parameter $M$, finite partition `P` of $[-l, l[$, simple step-function
coefficients $A_n$ ($0 \le n \le 2M$) on `P` with $A_0(x) \ne 0$ and
$\sigma_k(x)^2 + \omega_k(x)^2 \ne 0$ ($k \ge 1$) on $[-l, l[$, and any trigonometric polynomial
`Fourier.trigPartialSum l c₀ c d K` of order $K$, the truncated variable-coefficient particular
series belongs to `MemPiecewiseFourierDiff P (2 * M)` and solves the $2M$-th order ODE on
$(-l, l) \setminus P.\mathrm{interiorBreakpoints}$. -/
theorem memPiecewiseFourierDiff_and_isODESolutionOn_of_trigPartialSum {l : ℝ} (hl : 0 < l)
    (M : ℕ) {s : ℕ} (P : IntervalPartition l s) (val : Fin (2 * M + 1) → Fin s → ℝ)
    {A : ℕ → ℝ → ℝ}
    (hA : ∀ (n : Fin (2 * M + 1)), ∀ x ∈ Set.Ico (-l) l, A n.1 x = stepFun P (val n) x)
    (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x ≠ 0)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l M A k x ^ 2 + omegaVar l M A k x ^ 2 ≠ 0)
    (c₀ : ℝ) (c d : ℕ → ℝ) (K : ℕ) :
    MemPiecewiseFourierDiff P (2 * M)
        (varParticularSeries l M A c₀ (fun k ↦ if k ≤ K then c k else 0)
          (fun k ↦ if k ≤ K then d k else 0)) ∧
      IsODESolutionOn M A (Fourier.trigPartialSum l c₀ c d K)
        (Set.Ioo (-l) l \ P.interiorBreakpoints)
        (varParticularSeries l M A c₀ (fun k ↦ if k ≤ K then c k else 0)
          (fun k ↦ if k ≤ K then d k else 0)) := by
  let cTrunc : ℕ → ℝ := fun k ↦ if k ≤ K then c k else 0
  let dTrunc : ℕ → ℝ := fun k ↦ if k ≤ K then d k else 0
  let cellCoeff : Fin s → ℕ → ℝ := fun i n ↦
    if h : n < 2 * M + 1 then val ⟨n, h⟩ i else 0
  let branch : Fin s → ℝ → ℝ := fun i ↦
    constCoeffParticularSeries l M (cellCoeff i) c₀ cTrunc dTrunc
  have htrunc_zero : ∀ k > K, cTrunc k = 0 ∧ dTrunc k = 0 := fun k hk ↦ by
    have hkK : ¬ k ≤ K := not_le.mpr hk
    exact ⟨by simp [cTrunc, hkK], by simp [dTrunc, hkK]⟩
  refine ⟨memPiecewiseFourierDiff_iff.mpr ⟨branch, fun i ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · have hbr_eq : branch i =
        Fourier.trigPartialSum l (c₀ / cellCoeff i 0)
          (resolvedCosCoeff l M (cellCoeff i) cTrunc dTrunc)
          (resolvedSinCoeff l M (cellCoeff i) cTrunc dTrunc) K := by
      ext y
      dsimp only [branch]
      rw [constCoeffParticularSeries_eq_partialSum l M (cellCoeff i) c₀ htrunc_zero y,
        constCoeffParticularPartialSum_def]
    rw [hbr_eq]
    exact memFourierDiff_trigPartialSum hl _ _ _ K (2 * M)
  · obtain ⟨i, hxi, _⟩ := P.existsUnique_mem_subinterval hx
    rw [P.sum_subinterval_indicator_of_mem branch hxi, varParticularSeries_def]
    refine constCoeffParticularSeries_congr l M (fun n hn ↦ ?_) c₀ cTrunc dTrunc x
    have hn_lt : n < 2 * M + 1 := Nat.lt_succ_of_le hn
    dsimp only [cellCoeff]
    simp only [hn_lt, ↓reduceDIte]
    rw [hA ⟨n, hn_lt⟩ x hx, stepFun_of_mem_subinterval (val ⟨n, hn_lt⟩) hxi]
  · obtain ⟨hsol, _⟩ := isODESolutionOn_stepCoeff_varParticularSeries hl
      (fun _ : Fin (2 * M + 1) ↦ P) val hA hA0 hden
      (fun x _ ↦ tendsto_trigPartialSum_trunc l c₀ c d K x)
      (isFourierSeqInL1_trunc c₀ c d K)
    rwa [jointBreakpoints_const] at hsol

/-! ### 3. Remark 4.2 and 2nd-order constant-coefficient ODE (4.4) -/

/-- Right-hand side forcing $f(x) = 1/2 + \cos x$ of the 2nd-order constant-coefficient ODE
$\Psi - \Psi'' = 1/2 + \cos x$. -/
noncomputable def ode44Forcing (x : ℝ) : ℝ :=
  1 / 2 + Real.cos x

/-- Definitional unfolding of `ode44Forcing`. -/
theorem ode44Forcing_def (x : ℝ) : ode44Forcing x = 1 / 2 + Real.cos x := by rfl

/-- Value of `ode44Forcing` at $x = 0$. -/
@[simp, grind =]
theorem ode44Forcing_zero : ode44Forcing 0 = 3 / 2 := by
  rw [ode44Forcing_def, Real.cos_zero]
  norm_num

/-- Closed-form particular solution $\Psi(x) = 1/2 + (1/2)\cos x$ of
$\Psi - \Psi'' = 1/2 + \cos x$. -/
noncomputable def ode44Solution (x : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * Real.cos x

/-- Definitional unfolding of `ode44Solution`. -/
theorem ode44Solution_def (x : ℝ) : ode44Solution x = 1 / 2 + (1 / 2) * Real.cos x := by rfl

/-- Value of `ode44Solution` at $x = 0$. -/
@[simp, grind =]
theorem ode44Solution_zero : ode44Solution 0 = 1 := by
  rw [ode44Solution_def, Real.cos_zero]
  norm_num

private lemma ode44Forcing_eq_trigPartialSum :
    ode44Forcing =
      Fourier.trigPartialSum Real.pi 1 (fun k ↦ if k = 1 then 1 else 0) (fun _ ↦ 0) 1 := by
  ext x
  have harg : ((1 : ℕ) : ℝ) * Real.pi * x / Real.pi = x := by
    simp only [Nat.cast_one, one_mul]
    exact mul_div_cancel_left₀ x Real.pi_ne_zero
  rw [ode44Forcing_def, Fourier.trigPartialSum_eq_sum_range, Finset.sum_range_one, harg]
  norm_num

private lemma ode44Solution_eq_trigPartialSum :
    ode44Solution =
      Fourier.trigPartialSum Real.pi 1 (fun k ↦ if k = 1 then 1 / 2 else 0) (fun _ ↦ 0) 1 := by
  ext x
  have harg : ((1 : ℕ) : ℝ) * Real.pi * x / Real.pi = x := by
    simp only [Nat.cast_one, one_mul]
    exact mul_div_cancel_left₀ x Real.pi_ne_zero
  rw [ode44Solution_def, Fourier.trigPartialSum_eq_sum_range, Finset.sum_range_one, harg]
  norm_num

private lemma fourierCosCoeff_ode44Forcing_zero :
    Fourier.fourierCosCoeff Real.pi ode44Forcing 0 = 1 := by
  rw [ode44Forcing_eq_trigPartialSum]
  exact Fourier.fourierCosCoeff_trigPartialSum_zero Real.pi_pos 1 _ _ 1

private lemma fourierCosCoeff_ode44Forcing_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    Fourier.fourierCosCoeff Real.pi ode44Forcing k = if k = 1 then 1 else 0 := by
  rw [ode44Forcing_eq_trigPartialSum]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simpa using Fourier.fourierCosCoeff_trigPartialSum Real.pi_pos 1
      (fun j ↦ if j = 1 then (1 : ℝ) else 0) (fun _ ↦ 0) le_rfl (N := 1) le_rfl
  · rw [Fourier.fourierCosCoeff_trigPartialSum_of_gt Real.pi_pos 1 _ _ hgt,
      ite_eq_right (by omega)]

private lemma fourierSinCoeff_ode44Forcing (k : ℕ) :
    Fourier.fourierSinCoeff Real.pi ode44Forcing k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Fourier.fourierSinCoeff_zero Real.pi ode44Forcing
  · rw [ode44Forcing_eq_trigPartialSum]
    rcases le_or_gt k 1 with hk1 | hgt
    · exact Fourier.fourierSinCoeff_trigPartialSum Real.pi_pos 1 _ _
        (Nat.one_le_iff_ne_zero.mpr hk0) hk1
    · exact Fourier.fourierSinCoeff_trigPartialSum_of_gt Real.pi_pos 1 _ _ hgt

private lemma summable_fourierCoeff_ode44Forcing :
    Summable (fun k : ℕ ↦
      |Fourier.fourierCosCoeff Real.pi ode44Forcing (k + 1)| +
        |Fourier.fourierSinCoeff Real.pi ode44Forcing (k + 1)|) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Finset.notMem_singleton.mp hk
  rw [fourierCosCoeff_ode44Forcing_of_one_le (Nat.le_add_left 1 k),
    fourierSinCoeff_ode44Forcing]
  simp [hk0]

private lemma isFourierSeqInL1_ode44Forcing :
    IsFourierSeqInL1 (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
      (Fourier.fourierCosCoeff Real.pi ode44Forcing)
      (Fourier.fourierSinCoeff Real.pi ode44Forcing) :=
  (isFourierSeqInL1_iff _ _ _).mpr summable_fourierCoeff_ode44Forcing

private lemma continuousOn_ode44Forcing :
    ContinuousOn ode44Forcing (Set.Icc (-Real.pi) Real.pi) := by
  rw [ode44Forcing_eq_trigPartialSum]
  exact (Fourier.continuous_trigPartialSum Real.pi 1 _ _ 1).continuousOn

/-- For every $1 \le m$, the constant-coefficient particular series for `ode44Coeff` with the
Fourier coefficients of `ode44Forcing` equals `ode44Solution`. -/
theorem constCoeffParticularSeries_ode44Forcing {m : ℕ} (hm : 1 ≤ m) :
    constCoeffParticularSeries Real.pi m ode44Coeff
        (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
        (Fourier.fourierCosCoeff Real.pi ode44Forcing)
        (Fourier.fourierSinCoeff Real.pi ode44Forcing) =
      ode44Solution := by
  ext x
  rw [fourierCosCoeff_ode44Forcing_zero,
    constCoeffParticularSeries_congr_modes Real.pi m ode44Coeff 1
      (fun k hk ↦ fourierCosCoeff_ode44Forcing_of_one_le hk)
      (fun k _ ↦ fourierSinCoeff_ode44Forcing k) x,
    constCoeffParticularSeries_ode44Coeff hm x, ode44Solution_def]

/-- `ode44Solution` belongs to $FD^{(n)}[-\pi, \pi[$ for every differentiation order $n \in
\mathbb{N}$. -/
theorem memFourierDiff_ode44Solution (n : ℕ) :
    MemFourierDiff Real.pi n ode44Solution := by
  rw [ode44Solution_eq_trigPartialSum]
  exact memFourierDiff_trigPartialSum Real.pi_pos 1 _ _ 1 n

/-- `ode44Solution` belongs to $FD^{(22)}([-\pi, \pi[ \setminus \{-\pi/2, 0, \pi/2\})$. -/
theorem memPiQuarterFourierDiff22_ode44Solution :
    MemPiQuarterFourierDiff22 ode44Solution :=
  memPiQuarterFourierDiff22_iff_memPiecewiseFourierDiff.mpr
    ((memFourierDiff_ode44Solution 22).memPiecewiseFourierDiff piQuarterPartition)

/-- Instantiation of the $FD^{(2m)}[-\pi, \pi[$ constant-coefficient limit theorem on `ode44Coeff`
and `ode44Forcing` for any $1 \le m$. -/
theorem isConstODESolutionOn_ode44_via_limit {m : ℕ} (hm : 1 ≤ m) :
    IsIteratedDifferentiableOn (2 * m) ode44Solution (Set.Ico (-Real.pi) Real.pi) ∧
      IsConstODESolutionOn m ode44Coeff ode44Forcing (Set.Ico (-Real.pi) Real.pi)
        ode44Solution := by
  have hA0 : ode44Coeff 0 ≠ 0 := by simp
  have hden : ∀ k : ℕ, 1 ≤ k →
      sigmaConst Real.pi m ode44Coeff k ^ 2 + omegaConst Real.pi m ode44Coeff k ^ 2 ≠ 0 :=
    fun k _ ↦ (sigmaConst_sq_add_omegaConst_sq_ode44Coeff_pos m k).ne'
  have hf_fd : MemFourierDiff Real.pi 0 ode44Forcing := by
    rw [ode44Forcing_eq_trigPartialSum]
    exact memFourierDiff_trigPartialSum Real.pi_pos 1 _ _ 1 0
  have hlim_eq :
      constCoeffParticularLimit Real.pi m ode44Coeff
          (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
          (Fourier.fourierCosCoeff Real.pi ode44Forcing)
          (Fourier.fourierSinCoeff Real.pi ode44Forcing) =
        ode44Solution := by
    ext x
    rw [constCoeffParticularLimit_eq_constCoeffParticularSeries Real.pi_pos hA0 hden _
      summable_fourierCoeff_ode44Forcing x, constCoeffParticularSeries_ode44Forcing hm]
  have hconv : ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
      ∃ y : ℝ, Filter.Tendsto
        (fun N ↦ constCoeffParticularPartialSum Real.pi m ode44Coeff
          (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
          (Fourier.fourierCosCoeff Real.pi ode44Forcing)
          (Fourier.fourierSinCoeff Real.pi ode44Forcing) N x)
        Filter.atTop (𝓝 y) := fun x _ ↦
    ⟨_, (tendstoUniformly_constCoeffParticularPartialSum Real.pi_pos hA0 hden _
      summable_fourierCoeff_ode44Forcing).tendsto_at x⟩
  have hΨ_fd : MemFourierDiff Real.pi (2 * m)
      (constCoeffParticularLimit Real.pi m ode44Coeff
        (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
        (Fourier.fourierCosCoeff Real.pi ode44Forcing)
        (Fourier.fourierSinCoeff Real.pi ode44Forcing)) := by
    rw [hlim_eq]
    exact memFourierDiff_ode44Solution (2 * m)
  have hmain :=
    isConstODESolutionOn_constCoeffParticularLimit_of_memFourierDiff Real.pi_pos hA0 hden
      hf_fd hconv hΨ_fd
  rwa [hlim_eq] at hmain

/-- Instantiation of the nonvanishing-leading-coefficient constant-coefficient series theorem at
$m = 1$ on `ode44Coeff` and `ode44Forcing`, yielding $C^2$ regularity, $FD^{(2)}[-\pi, \pi[$
membership, and `IsConstODESolutionOn 1` on $[-\pi, \pi[$. -/
theorem memFourierDiff_and_isConstODESolutionOn_ode44 :
    ContDiff ℝ 2 ode44Solution ∧
      MemFourierDiff Real.pi 2 ode44Solution ∧
      IsConstODESolutionOn 1 ode44Coeff ode44Forcing (Set.Ico (-Real.pi) Real.pi)
        ode44Solution := by
  have hmain := memFourierDiff_two_mul_and_isConstODESolutionOn_of_leading_ne_zero Real.pi_pos
    (m := 1) (A := ode44Coeff) (by simp) (by simp)
    (fun k _ ↦ (sigmaConst_sq_add_omegaConst_sq_ode44Coeff_pos 1 k).ne')
    continuousOn_ode44Forcing isFourierSeqInL1_ode44Forcing
  rwa [constCoeffParticularSeries_ode44Forcing le_rfl] at hmain

/-- Instantiation of the general $\ell^1$ constant-coefficient series theorem at $m = 11$ (matching
the 22nd-order constant-coefficient embedding of $\Psi - \Psi'' = 1/2 + \cos x$, where
`activeOrder 11 ode44Coeff = 2`). -/
theorem isConstODESolutionOn_ode44_order22 :
    ContDiff ℝ 2 ode44Solution ∧
      MemFourierDiff Real.pi 2 ode44Solution ∧
      IsConstODESolutionOn 11 ode44Coeff ode44Forcing (Set.Ico (-Real.pi) Real.pi)
        ode44Solution ∧
      ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        constDiffOp 11 ode44Coeff ode44Solution x = ode44Forcing x := by
  have hmain := isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn Real.pi_pos
    (m := 11) (A := ode44Coeff) (by simp)
    (fun k _ ↦ (sigmaConst_sq_add_omegaConst_sq_ode44Coeff_pos 11 k).ne')
    continuousOn_ode44Forcing isFourierSeqInL1_ode44Forcing
  rw [activeOrder_ode44Coeff (by decide : 1 ≤ 11),
    constCoeffParticularSeries_ode44Forcing (by decide : 1 ≤ 11)] at hmain
  exact hmain

/-- Instantiation of the quadratic-Hölder variable-coefficient theorem on `ode44Coeff` (viewed as
constant functions on $[-\pi, \pi]$) and `ode44Forcing` for any $1 \le m$. -/
theorem isConstODESolutionOn_ode44_via_quadratic_holder {m : ℕ} (hm : 1 ≤ m) :
    MemFourierDiff Real.pi 2 ode44Solution ∧
      IsConstODESolutionOn m ode44Coeff ode44Forcing (Set.Ico (-Real.pi) Real.pi)
        ode44Solution := by
  let A : ℕ → ℝ → ℝ := fun n _ ↦ ode44Coeff n
  have hA_cont : ∀ n ≤ 2 * m, ContinuousOn (A n) (Set.Icc (-Real.pi) Real.pi) :=
    fun _ _ ↦ continuousOn_const
  have hA0 : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, A 0 x = 1 := fun _ _ ↦ ode44Coeff_zero
  have hden : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, ∀ k : ℕ, 1 ≤ k →
      sigmaVar Real.pi m A k x ^ 2 + omegaVar Real.pi m A k x ^ 2 ≠ 0 := by
    intro _ _ k _
    rw [sigmaVar_def, omegaVar_def]
    exact (sigmaConst_sq_add_omegaConst_sq_ode44Coeff_pos m k).ne'
  have heq_Icc := Fourier.eqOn_Icc_trigSeries_of_continuousOn_of_summable Real.pi_pos
    continuousOn_ode44Forcing summable_fourierCoeff_ode44Forcing
  have hf : ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
      Filter.Tendsto
        (fun N ↦ Fourier.trigPartialSum Real.pi
          (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
          (Fourier.fourierCosCoeff Real.pi ode44Forcing)
          (Fourier.fourierSinCoeff Real.pi ode44Forcing) N x)
        Filter.atTop (𝓝 (ode44Forcing x)) := fun x hx ↦ by
    rw [heq_Icc (Set.Ico_subset_Icc_self hx)]
    exact (Fourier.tendstoUniformly_trigPartialSum_of_summable Real.pi _
      summable_fourierCoeff_ode44Forcing).tendsto_at x
  have hholder : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ico (-Real.pi) Real.pi, ∀ h : ℝ,
      x + h ∈ Set.Ico (-Real.pi) Real.pi →
        |omegaVar Real.pi m A k (x + h) /
              (sigmaVar Real.pi m A k (x + h) ^ 2 + omegaVar Real.pi m A k (x + h) ^ 2) -
            omegaVar Real.pi m A k x /
              (sigmaVar Real.pi m A k x ^ 2 + omegaVar Real.pi m A k x ^ 2)| ≤
          C * |h| ^ 2 ∧
        |sigmaVar Real.pi m A k (x + h) /
              (sigmaVar Real.pi m A k (x + h) ^ 2 + omegaVar Real.pi m A k (x + h) ^ 2) -
            sigmaVar Real.pi m A k x /
              (sigmaVar Real.pi m A k x ^ 2 + omegaVar Real.pi m A k x ^ 2)| ≤
          C * |h| ^ 2 := by
    refine ⟨1, zero_lt_one, fun k _ x _ h _ ↦ ?_⟩
    have hs : sigmaVar Real.pi m A k (x + h) = sigmaVar Real.pi m A k x := by
      rw [sigmaVar_def, sigmaVar_def]
    have ho : omegaVar Real.pi m A k (x + h) = omegaVar Real.pi m A k x := by
      rw [omegaVar_def, omegaVar_def]
    rw [hs, ho, sub_self, sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨_, hfd, hsol⟩ := isODESolutionOn_and_const_on_Icc_of_quadratic_holder Real.pi_pos
    hA_cont hA0 hden hf isFourierSeqInL1_ode44Forcing hholder
  have hΨ : varParticularSeriesUnitA0 Real.pi m A
      (Fourier.fourierCosCoeff Real.pi ode44Forcing 0)
      (Fourier.fourierCosCoeff Real.pi ode44Forcing)
      (Fourier.fourierSinCoeff Real.pi ode44Forcing) = ode44Solution := by
    ext x
    rw [varParticularSeriesUnitA0_eq_varParticularSeries Real.pi m A _ _ _ ode44Coeff_zero,
      varParticularSeries_def]
    exact congrFun (constCoeffParticularSeries_ode44Forcing hm) x
  rw [show (fun n ↦ A n (-Real.pi)) = ode44Coeff from rfl, activeOrder_ode44Coeff hm, hΨ] at hfd
  rw [hΨ, ← isConstODESolutionOn_def] at hsol
  exact ⟨hfd, hsol⟩

/-- Instantiation of the simple step-coefficient theorem at $m = 11$ via the four-quarter constant
step representation `const_eq_piQuarter_step` on `ode44Coeff` and `ode44Forcing`. -/
theorem isODESolutionOn_ode44_piQuarter_step :
    IsODESolutionOn 11 (fun n x ↦ stepFun piQuarterPartition (fun _ ↦ ode44Coeff n) x)
      ode44Forcing (Set.Ioo (-Real.pi) Real.pi \ {-Real.pi / 2, 0, Real.pi / 2})
      ode44Solution := by
  let Astep : ℕ → ℝ → ℝ := fun n x ↦ stepFun piQuarterPartition (fun _ ↦ ode44Coeff n) x
  have hstep_eq : ∀ (n : ℕ), ∀ x ∈ Set.Ico (-Real.pi) Real.pi, Astep n x = ode44Coeff n :=
    fun n x hx ↦ (stepFun_piQuarterPartition (fun _ ↦ ode44Coeff n) x).trans
      (const_eq_piQuarter_step (ode44Coeff n) hx).symm
  have hA : ∀ (n : Fin 23), ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
      Astep n.1 x = stepFun piQuarterPartition (fun _ ↦ ode44Coeff n.1) x :=
    fun _ _ _ ↦ rfl
  have hA0 : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, Astep 0 x ≠ 0 := fun x hx ↦ by
    rw [hstep_eq 0 x hx, ode44Coeff_zero]
    exact one_ne_zero
  have hden : ∀ x ∈ Set.Ico (-Real.pi) Real.pi, ∀ k : ℕ, 1 ≤ k →
      sigmaVar Real.pi 11 Astep k x ^ 2 + omegaVar Real.pi 11 Astep k x ^ 2 ≠ 0 := by
    intro x hx k _
    rw [sigmaVar_def, omegaVar_def,
      sigmaConst_congr Real.pi 11 (fun n _ ↦ hstep_eq n x hx) k,
      omegaConst_congr Real.pi 11 (fun n _ ↦ hstep_eq n x hx) k]
    exact (sigmaConst_sq_add_omegaConst_sq_ode44Coeff_pos 11 k).ne'
  obtain ⟨hsol, _⟩ := isODESolutionOn_stepCoeff_of_continuousOn Real.pi_pos
    (fun _ : Fin 23 ↦ piQuarterPartition) (fun n _ ↦ ode44Coeff n.1) hA hA0 hden
    continuousOn_ode44Forcing isFourierSeqInL1_ode44Forcing
  rw [jointBreakpoints_const, piQuarterPartition_interiorBreakpoints] at hsol
  refine isODESolutionOn_congr_fun (fun x hx ↦ ?_) hsol
  have hx_Ico : x ∈ Set.Ico (-Real.pi) Real.pi := Set.Ioo_subset_Ico_self hx.1
  rw [varParticularSeries_def,
    constCoeffParticularSeries_congr Real.pi 11 (fun n _ ↦ hstep_eq n x hx_Ico) _ _ _ x]
  exact congrFun (constCoeffParticularSeries_ode44Forcing (by decide : 1 ≤ 11)) x

/-- Global second-order differential equation $\Psi(x) - \Psi''(x) = 1/2 + \cos x$ satisfied by
`ode44Solution` at every $x \in \mathbb{R}$. -/
theorem ode44Solution_satisfies_eq_4_4 (x : ℝ) :
    ode44Solution x - iteratedDeriv 2 ode44Solution x = 1 / 2 + Real.cos x := by
  have hfun : ode44Solution = fun t : ℝ ↦ 1 / 2 + (1 / 2) * Real.cos ((1 : ℝ) * t) := by
    ext t
    rw [ode44Solution_def, one_mul]
  have hderiv2 : iteratedDeriv 2 ode44Solution x = -(1 / 2) * Real.cos x := by
    rw [hfun, iteratedDeriv_fun_add contDiffAt_const (by fun_prop),
      show iteratedDeriv 2 (fun _ : ℝ ↦ (1 / 2 : ℝ)) x = 0 by
        rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) = fun _ ↦ 0 from
          funext fun t ↦ deriv_const t (1 / 2)]
        simp,
      iteratedDeriv_const_mul_field,
      show (2 : ℕ) = 2 * 1 by rfl, Fourier.iteratedDeriv_two_mul_cos_mul]
    norm_num
  rw [ode44Solution_def, hderiv2]
  ring

/-! ### 4. Sharpness witness for `activeOrder` when `A_{2m} = 0` -/

/-- Degenerate second-order constant-coefficient sequence ($m = 1$) with $A_0 = 1$ and $A_n = 0$
for all $n \ge 1$. -/
def degZeroCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- Definitional unfolding of `degZeroCoeff`. -/
theorem degZeroCoeff_def (n : ℕ) : degZeroCoeff n = if n = 0 then 1 else 0 := by rfl

/-- Zeroth-order value `degZeroCoeff 0 = 1`. -/
@[simp, grind =]
theorem degZeroCoeff_zero : degZeroCoeff 0 = 1 := by rfl

/-- Vanishing of `degZeroCoeff n` for all $n \ne 0$. -/
theorem degZeroCoeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) : degZeroCoeff n = 0 := by
  rw [degZeroCoeff_def, ite_eq_right hn]

/-- Continuous $\ell^1$-Fourier cosine series $\sum_{k=1}^\infty k^{-2} \cos(kx)$ on $[-\pi, \pi]$.
-/
noncomputable def invSqCosSeries (x : ℝ) : ℝ :=
  Fourier.trigSeries Real.pi 0 (fun k ↦ 1 / (k : ℝ) ^ 2) (fun _ ↦ 0) x

/-- Definitional unfolding of `invSqCosSeries`. -/
theorem invSqCosSeries_def (x : ℝ) :
    invSqCosSeries x =
      Fourier.trigSeries Real.pi 0 (fun k ↦ 1 / (k : ℝ) ^ 2) (fun _ ↦ 0) x := by rfl

private noncomputable def invSqHarmonic (k : ℕ) : ℝ :=
  1 / (k : ℝ) ^ 2

private def zeroHarmonic : ℕ → ℝ :=
  fun _ ↦ 0

private lemma invSqCosSeries_eq_trigSeries :
    invSqCosSeries = Fourier.trigSeries Real.pi 0 invSqHarmonic zeroHarmonic :=
  funext invSqCosSeries_def

private lemma summable_invSqHarmonic :
    Summable (fun k : ℕ ↦ |invSqHarmonic (k + 1)| + |zeroHarmonic (k + 1)|) := by
  have hfun : (fun k : ℕ ↦ |invSqHarmonic (k + 1)| + |zeroHarmonic (k + 1)|) =
      fun k ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    ext k
    dsimp only [invSqHarmonic, zeroHarmonic]
    rw [abs_zero, add_zero, abs_of_pos (by positivity)]
  rw [hfun]
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

private lemma fourierCosCoeff_invSqCosSeries_zero :
    Fourier.fourierCosCoeff Real.pi invSqCosSeries 0 = 0 := by
  rw [invSqCosSeries_eq_trigSeries]
  exact Fourier.fourierCosCoeff_trigSeries_zero Real.pi_pos 0 summable_invSqHarmonic

private lemma fourierCosCoeff_invSqCosSeries_succ (k : ℕ) :
    Fourier.fourierCosCoeff Real.pi invSqCosSeries (k + 1) = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  rw [invSqCosSeries_eq_trigSeries]
  exact Fourier.fourierCosCoeff_trigSeries_succ Real.pi_pos 0 summable_invSqHarmonic k

private lemma fourierSinCoeff_invSqCosSeries_succ (k : ℕ) :
    Fourier.fourierSinCoeff Real.pi invSqCosSeries (k + 1) = 0 := by
  rw [invSqCosSeries_eq_trigSeries]
  exact Fourier.fourierSinCoeff_trigSeries_succ Real.pi_pos 0 summable_invSqHarmonic k

private lemma sigmaConst_degZeroCoeff (m k : ℕ) :
    sigmaConst Real.pi m degZeroCoeff k = 1 := by
  rw [sigmaConst_def, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn0
    rw [degZeroCoeff_of_ne_zero (by omega)]
    ring
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

private lemma omegaConst_degZeroCoeff (m k : ℕ) :
    omegaConst Real.pi m degZeroCoeff k = 0 := by
  rw [omegaConst_def]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [degZeroCoeff_of_ne_zero (by omega)]
  ring

private lemma constCoeffParticularSeries_degZeroCoeff_invSqCosSeries :
    constCoeffParticularSeries Real.pi 1 degZeroCoeff
        (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
        (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
        (Fourier.fourierSinCoeff Real.pi invSqCosSeries) =
      invSqCosSeries := by
  ext x
  rw [constCoeffParticularSeries_def, fourierCosCoeff_invSqCosSeries_zero, degZeroCoeff_zero,
    zero_div, invSqCosSeries_def, Fourier.trigSeries_def, Fourier.trigSeries_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [resolvedCosCoeff_def, resolvedSinCoeff_def, sigmaConst_degZeroCoeff, omegaConst_degZeroCoeff,
    fourierCosCoeff_invSqCosSeries_succ k, fourierSinCoeff_invSqCosSeries_succ k]
  ring

/-- Sharpness witness for `activeOrder` when $A_{2m} = 0$: for $m = 1$, `degZeroCoeff`, and
forcing `invSqCosSeries`, the forcing is continuous on $[-\pi, \pi]$ with $\ell^1$ Fourier
coefficients, `activeOrder 1 degZeroCoeff = 0`, and the constant-coefficient particular series
solves the ODE on $[-\pi, \pi[$ yet fails to belong to $FD^{(2)}[-\pi, \pi[$. -/
theorem degZeroCoeff_sharpness_witness :
    ContinuousOn invSqCosSeries (Set.Icc (-Real.pi) Real.pi) ∧
      IsFourierSeqInL1 (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
        (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
        (Fourier.fourierSinCoeff Real.pi invSqCosSeries) ∧
      activeOrder 1 degZeroCoeff = 0 ∧
      IsConstODESolutionOn 1 degZeroCoeff invSqCosSeries (Set.Ico (-Real.pi) Real.pi)
        (constCoeffParticularSeries Real.pi 1 degZeroCoeff
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
          (Fourier.fourierSinCoeff Real.pi invSqCosSeries)) ∧
      ¬ MemFourierDiff Real.pi 2
        (constCoeffParticularSeries Real.pi 1 degZeroCoeff
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
          (Fourier.fourierSinCoeff Real.pi invSqCosSeries)) := by
  have hcont : ContinuousOn invSqCosSeries (Set.Icc (-Real.pi) Real.pi) := by
    rw [invSqCosSeries_eq_trigSeries]
    exact (Fourier.continuous_trigSeries_of_summable Real.pi 0
      summable_invSqHarmonic).continuousOn
  have hl1 : IsFourierSeqInL1 (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
      (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
      (Fourier.fourierSinCoeff Real.pi invSqCosSeries) := by
    rw [isFourierSeqInL1_iff]
    refine summable_invSqHarmonic.congr fun k ↦ ?_
    rw [fourierCosCoeff_invSqCosSeries_succ k, fourierSinCoeff_invSqCosSeries_succ k]
    rfl
  have hact : activeOrder 1 degZeroCoeff = 0 := by
    rw [activeOrder_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn ↦ ?_)
    have hne : degZeroCoeff n ≠ 0 := (Finset.mem_filter.mp hn).2
    dsimp only [id]
    by_contra hn0
    exact hne (degZeroCoeff_of_ne_zero (by omega))
  have hA0 : degZeroCoeff 0 ≠ 0 := by simp
  have hden : ∀ k : ℕ, 1 ≤ k →
      sigmaConst Real.pi 1 degZeroCoeff k ^ 2 + omegaConst Real.pi 1 degZeroCoeff k ^ 2 ≠ 0 := by
    intro k _
    rw [sigmaConst_degZeroCoeff, omegaConst_degZeroCoeff]
    norm_num
  have hsol : IsConstODESolutionOn 1 degZeroCoeff invSqCosSeries (Set.Ico (-Real.pi) Real.pi)
      (constCoeffParticularSeries Real.pi 1 degZeroCoeff
        (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
        (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
        (Fourier.fourierSinCoeff Real.pi invSqCosSeries)) :=
    (isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn Real.pi_pos hA0 hden
      hcont hl1).2.2.1
  refine ⟨hcont, hl1, hact, hsol, ?_⟩
  rw [constCoeffParticularSeries_degZeroCoeff_invSqCosSeries]
  intro hfd
  have h0_mem : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi :=
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos⟩
  have htend := hfd.tendsto_iteratedDeriv (le_rfl : 2 ≤ 2) h0_mem
  have hderiv_N : ∀ N : ℕ,
      iteratedDeriv 2
        (Fourier.trigPartialSum Real.pi
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries 0)
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries)
          (Fourier.fourierSinCoeff Real.pi invSqCosSeries) N) 0 = -(N : ℝ) := fun N ↦ by
    rw [Fourier.iteratedDeriv_trigPartialSum _ _ _ _ N (by decide : 1 ≤ 2) 0]
    have hterm : ∀ j ∈ Finset.Icc 1 N,
        ((j : ℝ) * Real.pi / Real.pi) ^ 2 *
          (Fourier.fourierCosCoeff Real.pi invSqCosSeries j *
              Real.cos ((j : ℝ) * Real.pi * 0 / Real.pi + (2 : ℕ) * (Real.pi / 2)) +
            Fourier.fourierSinCoeff Real.pi invSqCosSeries j *
              Real.sin ((j : ℝ) * Real.pi * 0 / Real.pi + (2 : ℕ) * (Real.pi / 2))) =
        (-1 : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
      have hj_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfreq : ((m + 1 : ℕ) : ℝ) * Real.pi / Real.pi = ((m + 1 : ℕ) : ℝ) :=
        mul_div_cancel_right₀ _ Real.pi_ne_zero
      have hphase :
          ((m + 1 : ℕ) : ℝ) * Real.pi * 0 / Real.pi + (2 : ℕ) * (Real.pi / 2) = Real.pi := by
        push_cast
        ring
      rw [hfreq, hphase, Real.cos_pi, Real.sin_pi, fourierCosCoeff_invSqCosSeries_succ m,
        fourierSinCoeff_invSqCosSeries_succ m]
      field_simp [pow_ne_zero 2 hj_ne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    have hcard : N + 1 - 1 = N := Nat.add_sub_cancel N 1
    rw [hcard, nsmul_eq_mul]
    ring
  simp_rw [hderiv_N] at htend
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _
    ((htend.neg).congr fun N ↦ neg_neg (N : ℝ))

end Papers.arxiv_1505_06247

end
