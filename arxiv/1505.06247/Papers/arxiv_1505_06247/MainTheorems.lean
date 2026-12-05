module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, "On a linear non-homogeneous ordinary
differential equation of the higher order whose coefficients are real-valued simple step
functions", arXiv:1505.06247 (v1), https://arxiv.org/abs/1505.06247. Original paper copyright (c)
2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1505_06247.CharacteristicSymbols
public import Papers.arxiv_1505_06247.FourierDiff

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Particular-Solution Theorems for Constant-, Continuous-, and Step-Coefficient ODEs

Main existence, regularity, rigidity, and counterexample theorems for $2m$-th order linear
non-homogeneous ordinary differential equations on $[-l, l[$:

1. **Constant-coefficient particular solutions in $FD^{(2m)}[-l, l[$ (Theorem 2.1)**:
   `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularLimit` and its
   $FD^{(0)}[-l, l[$ Fourier-series specialization
   `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularLimit_of_memFourierDiff`,
   proving via Cantor's trigonometric uniqueness theorem that whenever the resolved harmonic series
   belongs to $FD^{(2m)}[-l, l[$, it solves $\sum_{n=0}^{2m} A_n \Psi^{(n)} = f$ on $[-l, l[$.
2. **Constant-coefficient $\ell^1$ series solutions (Theorem 2.2)**:
   the global differential-operator identity
   `Papers.arxiv_1505_06247.constDiffOp_constCoeffParticularSeries_eq_trigSeries`, the general
   $\ell^1$ trigonometric-forcing theorem
   `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularSeries`,
   Theorem 2.2 for continuous forcing $f \in C[-l, l]$
   `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn`, and
   full $C^{2m}$ / $FD^{(2m)}[-l, l[$ regularity under nonvanishing leading coefficient
   $A_{2m} \ne 0$
   `Papers.arxiv_1505_06247.memFourierDiff_two_mul_and_isConstODESolutionOn_of_leading_ne_zero`.
3. **Complete standing-assumption counterexample to Lemma 3.1**:
   `Papers.arxiv_1505_06247.sigmaVar_sq_add_omegaVar_sq_lemma31CounterCoeff_pos` and the bundled
   disproof `Papers.arxiv_1505_06247.lemma31_step_counterexample`, showing that all Section 3
   standing hypotheses ($\Psi \in FD^{(2m)}[-l, l[$, simple step coefficients $A_n$, nonvanishing
   $A_0$ and $A_{2m}$, and $\sigma_k(x)^2 + \omega_k(x)^2 > 0$ for $k \ge 1$) hold simultaneously
   while the midpoint grid operators $L_S(\Psi)$ fail to converge at an interior jump
   discontinuity.
4. **Variable-coefficient ODEs under quadratic-Hölder symbol bounds (Theorem 3.2 and Remark 3.3)**:
   `Papers.arxiv_1505_06247.isODESolutionOn_varParticularSeriesUnitA0_of_quadratic_holder` on
   $[-l, l[$, `Papers.arxiv_1505_06247.isODESolutionOn_and_const_on_Icc_of_quadratic_holder` for
   $A_n \in C[-l, l]$ extending coefficient constancy to $[-l, l]$, and Remark 3.3
   `Papers.arxiv_1505_06247.isConstODESolutionOn_via_theorem_3_2` deducing Theorem 2.2 directly
   from Theorem 3.2 by normalizing $A'_n = A_n / A_0$.
5. **Simple step-function coefficient ODEs away from interior breakpoints (Theorem 3.4)**:
   `Papers.arxiv_1505_06247.isODESolutionOn_stepCoeff_varParticularSeries` on
   $(-l, l) \setminus \mathrm{jointBreakpoints}(P)$, its continuous-forcing specialization
   `Papers.arxiv_1505_06247.isODESolutionOn_stepCoeff_of_continuousOn`, and $C^{2m}$ regularity on
   $(-l, l) \setminus \mathrm{jointBreakpoints}(P)$ when $A_{2m}$ is nonvanishing on $[-l, l[$
   `Papers.arxiv_1505_06247.contDiffOn_and_isODESolutionOn_stepCoeff_of_leading_ne_zero`.

## Main declarations

- `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularLimit`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularLimit_of_memFourierDiff`:
  Theorem 2.1.
- `Papers.arxiv_1505_06247.constDiffOp_constCoeffParticularSeries_eq_trigSeries`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularSeries`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn`,
  `Papers.arxiv_1505_06247.memFourierDiff_two_mul_and_isConstODESolutionOn_of_leading_ne_zero`:
  Theorem 2.2 and active-order / full-order regularity.
- `Papers.arxiv_1505_06247.sigmaVar_sq_add_omegaVar_sq_lemma31CounterCoeff_pos`,
  `Papers.arxiv_1505_06247.lemma31_step_counterexample`: complete Section 3 standing-assumption
  counterexample to Lemma 3.1.
- `Papers.arxiv_1505_06247.isODESolutionOn_varParticularSeriesUnitA0_of_quadratic_holder`,
  `Papers.arxiv_1505_06247.isODESolutionOn_and_const_on_Icc_of_quadratic_holder`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_via_theorem_3_2`: Theorem 3.2 and Remark 3.3.
- `Papers.arxiv_1505_06247.isODESolutionOn_stepCoeff_varParticularSeries`,
  `Papers.arxiv_1505_06247.isODESolutionOn_stepCoeff_of_continuousOn`,
  `Papers.arxiv_1505_06247.contDiffOn_and_isODESolutionOn_stepCoeff_of_leading_ne_zero`:
  Theorem 3.4 and continuous-RHS / nonvanishing-leading-coefficient specializations.

## Source correspondence

- `arXiv:1505.06247v1` (`PanGioCharg.tex`), Section 2:
  Theorem 2.1 (lines 180--207) and Theorem 2.2 (lines 210--232).
- `arXiv:1505.06247v1`, Section 3:
  Lemma 3.1 (lines 264--268), Theorem 3.2 (lines 274--322), Remark 3.3 (lines 426--429), and
  Theorem 3.4 (lines 441--505).

## Formalization notes

- **Lemma 3.1 (`arXiv:1505.06247v1`, lines 264--268)**:
  Statement discrepancy omitting continuity of the variable coefficients $A_n$ in
  $L(\Psi) = \lim_{S \to \infty} L_S(\Psi)$;
  `Papers.arxiv_1505_06247.lemma31_step_counterexample` verifies all Section 3 standing
  assumptions simultaneously on $[-1, 1[$ while $L_S(1)(1 / 3)$ oscillates between $1$ and $2$.
- **Theorem 3.2 (`arXiv:1505.06247v1`, lines 274--322)**:
  Condition numbering skips `(ii)` (jumping from `(i)` at line 298 to `(iii)` at line 300), and the
  quadratic-Hölder condition $|g(x + h) - g(x)| \le C |h|^2$ on $[-l, l[$ forces $\sigma_k(x)$ and
  $\omega_k(x)$, and hence every $A_n(x)$ ($0 \le n \le 2m$), to be constant on $[-l, l[$ (and on
  $[-l, l]$ when $A_n \in C[-l, l]$), bypassing Lemma 3.1 entirely.
- **Active differentiation order in Theorems 2.2 and 3.4 (`arXiv:1505.06247v1`, lines 210--232 and
  441--505)**:
  When higher coefficients vanish ($A_n = 0$ for $\mathrm{activeOrder}(m, A) < n \le 2m$), the
  characteristic denominator decays only at rate $k^{\mathrm{activeOrder}(m, A)}$, giving global
  $C^{\mathrm{activeOrder}(m, A)}$ regularity under $\ell^1$ forcing (which suffices for
  `IsConstODESolutionOn` / `IsODESolutionOn` because vanishing coefficients multiply no active
  derivative terms), and full $C^{2m}$ regularity whenever $A_{2m} \ne 0$. In the proof of
  Theorem 3.4 (lines 473--476), $G$ is introduced for the finite union of interior breakpoints in
  $(-l, l) \setminus G$ and then referred to where its open complement $(-l, l) \setminus G$ is
  intended.
-/

public section

open Filter Function Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_1505_06247

/-! ### 1. Constant-coefficient particular solutions in `FD^{(2m)}[-l, l[` (Theorem 2.1) -/

/-- **Theorem 2.1** (general convergent trigonometric-forcing form): if $0 < l$, $A_0 \ne 0$,
$\sigma_k^2 + \omega_k^2 \ne 0$ for all $k \ge 1$, the trigonometric partial sums of $(c_0, c, d)$
converge pointwise on $[-l, l[$ to $f$, the resolved partial sums
`constCoeffParticularPartialSum l m A c₀ c d N x` converge pointwise on $[-l, l[$, and their
pointwise limit `constCoeffParticularLimit l m A c₀ c d` belongs to $FD^{(2m)}[-l, l[$, then
`constCoeffParticularLimit l m A c₀ c d` is $2m$-times differentiable on $[-l, l[$ and solves
$\sum_{n=0}^{2m} A_n \Psi^{(n)} = f$ on $[-l, l[$. -/
theorem isConstODESolutionOn_constCoeffParticularLimit {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hf_series : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x) Filter.atTop (𝓝 (f x)))
    (hΨ_conv : ∀ x ∈ Set.Ico (-l) l,
      ∃ y : ℝ, Filter.Tendsto (fun N ↦ constCoeffParticularPartialSum l m A c₀ c d N x)
        Filter.atTop (𝓝 y))
    (hΨ_fd : MemFourierDiff l (2 * m) (constCoeffParticularLimit l m A c₀ c d)) :
    IsIteratedDifferentiableOn (2 * m) (constCoeffParticularLimit l m A c₀ c d)
        (Set.Ico (-l) l) ∧
      IsConstODESolutionOn m A f (Set.Ico (-l) l)
        (constCoeffParticularLimit l m A c₀ c d) := by
  let Ψ := constCoeffParticularLimit l m A c₀ c d
  have hΨ_fourier : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto
        (fun N ↦ Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
          (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N x)
        Filter.atTop (𝓝 (Ψ x)) := fun x hx ↦ by
    simpa only [iteratedDeriv_zero, iteratedDerivWithin_zero] using
      hΨ_fd.tendsto_iteratedDeriv (Nat.zero_le (2 * m)) hx
  have hΨ_part : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto
        (fun N ↦ Fourier.trigPartialSum l (c₀ / A 0) (resolvedCosCoeff l m A c d)
          (resolvedSinCoeff l m A c d) N x)
        Filter.atTop (𝓝 (Ψ x)) := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hΨ_conv x hx
    have hlim : Ψ x = y := by
      dsimp only [Ψ]
      rw [constCoeffParticularLimit_def, hy.limUnder_eq]
    rw [hlim]
    exact hy.congr fun N ↦ constCoeffParticularPartialSum_def l m A c₀ c d N x
  obtain ⟨hc0, hcd⟩ := Fourier.eq_of_tendsto_trigPartialSum_Ico hl hΨ_fourier hΨ_part
  have hps_eq : ∀ N : ℕ,
      Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
        (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N =
      constCoeffParticularPartialSum l m A c₀ c d N := fun N ↦ by
    ext y
    rw [Fourier.trigPartialSum_def, constCoeffParticularPartialSum_def,
      Fourier.trigPartialSum_def, hc0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk_cos, hk_sin⟩ := hcd k (Finset.mem_Icc.mp hk).1
    rw [hk_cos, hk_sin]
  refine ⟨hΨ_fd.isIteratedDifferentiableOn,
    isConstODESolutionOn_of_isIteratedDifferentiableOn hΨ_fd.isIteratedDifferentiableOn
      fun x hx ↦ ?_⟩
  have hsum_tendsto :
      Filter.Tendsto
        (fun N ↦ ∑ n ∈ Finset.range (2 * m + 1),
          A n * iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x)
        Filter.atTop
        (𝓝 (∑ n ∈ Finset.range (2 * m + 1),
          A n * iteratedDerivWithin n Ψ (Set.Ico (-l) l) x)) := by
    refine tendsto_finsetSum (Finset.range (2 * m + 1)) fun n hn ↦ ?_
    have hn_le : n ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have ht := (hΨ_fd.tendsto_iteratedDeriv hn_le hx).congr fun N ↦ by rw [hps_eq N]
    exact ht.const_mul (A n)
  have hsum_eq :
      (fun N ↦ ∑ n ∈ Finset.range (2 * m + 1),
        A n * iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x) =
      fun N ↦ Fourier.trigPartialSum l c₀ c d N x :=
    funext fun N ↦ sum_iteratedDeriv_constCoeffParticularPartialSum hA0 hden c₀ c d N x
  rw [hsum_eq, ← constDiffOpWithin_eq_sum] at hsum_tendsto
  exact tendsto_nhds_unique hsum_tendsto (hf_series x hx)

/-- **Theorem 2.1** ($FD^{(0)}[-l, l[$ Fourier-coefficient specialization): when $f \in
FD^{(0)}[-l, l[$ and $(c_0, c, d)$ are the Fourier coefficients of $f$ on $[-l, l]$, convergence of
`constCoeffParticularPartialSum` on $[-l, l[$ together with $FD^{(2m)}[-l, l[$ membership of its
limit implies that `constCoeffParticularLimit` solves $\sum_{n=0}^{2m} A_n \Psi^{(n)} = f$ on
$[-l, l[$. -/
theorem isConstODESolutionOn_constCoeffParticularLimit_of_memFourierDiff {l : ℝ} (hl : 0 < l)
    {m : ℕ} {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {f : ℝ → ℝ} (hf_fd : MemFourierDiff l 0 f)
    (hΨ_conv : ∀ x ∈ Set.Ico (-l) l,
      ∃ y : ℝ, Filter.Tendsto
        (fun N ↦ constCoeffParticularPartialSum l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f) N x)
        Filter.atTop (𝓝 y))
    (hΨ_fd : MemFourierDiff l (2 * m)
      (constCoeffParticularLimit l m A (Fourier.fourierCosCoeff l f 0)
        (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f))) :
    IsIteratedDifferentiableOn (2 * m)
        (constCoeffParticularLimit l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f))
        (Set.Ico (-l) l) ∧
      IsConstODESolutionOn m A f (Set.Ico (-l) l)
        (constCoeffParticularLimit l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) :=
  isConstODESolutionOn_constCoeffParticularLimit hl hA0 hden
    (fun _ hx ↦ by
      simpa only [iteratedDeriv_zero, iteratedDerivWithin_zero] using
        hf_fd.tendsto_iteratedDeriv (Nat.zero_le 0) hx)
    hΨ_conv hΨ_fd

/-! ### 2. Constant-coefficient particular series under `ℓ¹` forcing (Theorem 2.2) -/

private lemma sum_range_activeOrder_mul_eq {m : ℕ} {A : ℕ → ℝ} (g : ℕ → ℝ) :
    ∑ n ∈ Finset.range (activeOrder m A + 1), A n * g n =
      ∑ n ∈ Finset.range (2 * m + 1), A n * g n := by
  have hle : activeOrder m A + 1 ≤ 2 * m + 1 :=
    Nat.add_le_add_right (activeOrder_le_two_mul m A) 1
  refine Finset.sum_subset (Finset.range_mono hle) fun n hn hnot ↦ ?_
  have hn_le : n ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hn_gt : activeOrder m A < n := not_lt.mp fun hlt ↦ hnot (Finset.mem_range.mpr hlt)
  rw [eq_zero_of_gt_activeOrder hn_le hn_gt, zero_mul]

private lemma contDiff_and_memFourierDiff_constCoeffParticularSeries {l : ℝ} (hl : 0 < l)
    {m : ℕ} {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} (hl1 : IsFourierSeqInL1 c₀ c d) :
    ContDiff ℝ (activeOrder m A) (constCoeffParticularSeries l m A c₀ c d) ∧
      MemFourierDiff l (activeOrder m A) (constCoeffParticularSeries l m A c₀ c d) ∧
      ∀ k ≤ activeOrder m A, ∀ x : ℝ,
        Filter.Tendsto
          (fun N ↦ iteratedDeriv k (constCoeffParticularPartialSum l m A c₀ c d N) x)
          Filter.atTop
          (𝓝 (iteratedDeriv k (constCoeffParticularSeries l m A c₀ c d) x)) := by
  have hsum := (isFourierSeqInL1_iff c₀ c d).mp hl1
  have h0 := summable_resolvedCoeff hl hA0 hden hsum
  have hq := summable_pow_activeOrder_mul_resolvedCoeff hl hA0 hden hsum
  obtain ⟨hcd, hfd, hpt⟩ := contDiff_and_memFourierDiff_trigSeries hl (c₀ / A 0) h0 hq
  have hser :
      Fourier.trigSeries l (c₀ / A 0) (resolvedCosCoeff l m A c d) (resolvedSinCoeff l m A c d) =
        constCoeffParticularSeries l m A c₀ c d :=
    funext fun y ↦ (constCoeffParticularSeries_def l m A c₀ c d y).symm
  rw [hser] at hcd hfd
  refine ⟨hcd, hfd, fun k hk x ↦ ?_⟩
  have hpt_k := hpt k hk x
  rw [hser] at hpt_k
  exact hpt_k.congr fun N ↦ by
    rw [show Fourier.trigPartialSum l (c₀ / A 0) (resolvedCosCoeff l m A c d)
        (resolvedSinCoeff l m A c d) N = constCoeffParticularPartialSum l m A c₀ c d N from
      funext fun y ↦ (constCoeffParticularPartialSum_def l m A c₀ c d N y).symm]

/-- Global differential-operator identity on $\mathbb{R}$: under $0 < l$, $A_0 \ne 0$,
$\sigma_k^2 + \omega_k^2 \ne 0$ ($k \ge 1$), and `IsFourierSeqInL1 c₀ c d`, applying `constDiffOp`
to `constCoeffParticularSeries` recovers `Fourier.trigSeries l c₀ c d` at every $x \in \mathbb{R}$.
-/
theorem constDiffOp_constCoeffParticularSeries_eq_trigSeries {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} (hl1 : IsFourierSeqInL1 c₀ c d) (x : ℝ) :
    constDiffOp m A (constCoeffParticularSeries l m A c₀ c d) x =
      Fourier.trigSeries l c₀ c d x := by
  obtain ⟨_, _, hpt⟩ := contDiff_and_memFourierDiff_constCoeffParticularSeries hl hA0 hden hl1
  have hsum := (isFourierSeqInL1_iff c₀ c d).mp hl1
  have ht_op :
      Filter.Tendsto
        (fun N ↦ ∑ n ∈ Finset.range (activeOrder m A + 1),
          A n * iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x)
        Filter.atTop
        (𝓝 (∑ n ∈ Finset.range (activeOrder m A + 1),
          A n * iteratedDeriv n (constCoeffParticularSeries l m A c₀ c d) x)) :=
    tendsto_finsetSum (Finset.range (activeOrder m A + 1)) fun n hn ↦
      (hpt n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) x).const_mul (A n)
  have hseq_eq :
      (fun N ↦ ∑ n ∈ Finset.range (activeOrder m A + 1),
        A n * iteratedDeriv n (constCoeffParticularPartialSum l m A c₀ c d N) x) =
      fun N ↦ Fourier.trigPartialSum l c₀ c d N x :=
    funext fun N ↦ (sum_range_activeOrder_mul_eq _).trans
      (sum_iteratedDeriv_constCoeffParticularPartialSum hA0 hden c₀ c d N x)
  rw [hseq_eq, sum_range_activeOrder_mul_eq, ← constDiffOp_eq_sum] at ht_op
  exact tendsto_nhds_unique ht_op
    ((Fourier.tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).tendsto_at x)

/-- General $\ell^1$ trigonometric-forcing particular-solution theorem: if $0 < l$, $A_0 \ne 0$,
$\sigma_k^2 + \omega_k^2 \ne 0$ ($k \ge 1$), `Fourier.trigPartialSum l c₀ c d N` converges pointwise
on $[-l, l[$ to $f$, and `IsFourierSeqInL1 c₀ c d`, then `constCoeffParticularSeries l m A c₀ c d`
is $C^{\mathrm{activeOrder}(m, A)}$ on $\mathbb{R}$, belongs to
$FD^{(\mathrm{activeOrder}(m, A))}[-l, l[$, satisfies `IsConstODESolutionOn m A f (Set.Ico (-l) l)`,
and satisfies `constDiffOp m A ... x = f x` on $[-l, l[$. -/
theorem isConstODESolutionOn_constCoeffParticularSeries {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x) Filter.atTop (𝓝 (f x)))
    (hl1 : IsFourierSeqInL1 c₀ c d) :
    ContDiff ℝ (activeOrder m A) (constCoeffParticularSeries l m A c₀ c d) ∧
      MemFourierDiff l (activeOrder m A) (constCoeffParticularSeries l m A c₀ c d) ∧
      IsConstODESolutionOn m A f (Set.Ico (-l) l) (constCoeffParticularSeries l m A c₀ c d) ∧
      ∀ x ∈ Set.Ico (-l) l,
        constDiffOp m A (constCoeffParticularSeries l m A c₀ c d) x = f x := by
  let Ψ := constCoeffParticularSeries l m A c₀ c d
  obtain ⟨hcd, hfd, _⟩ := contDiff_and_memFourierDiff_constCoeffParticularSeries hl hA0 hden hl1
  have hsum := (isFourierSeqInL1_iff c₀ c d).mp hl1
  have hop_global : ∀ x ∈ Set.Ico (-l) l, constDiffOp m A Ψ x = f x := fun x hx ↦
    (constDiffOp_constCoeffParticularSeries_eq_trigSeries hl hA0 hden hl1 x).trans
      (tendsto_nhds_unique
        ((Fourier.tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).tendsto_at x)
        (hf x hx))
  refine ⟨hcd, hfd, isConstODESolutionOn_iff.mpr ⟨?_, ?_⟩, hop_global⟩
  · intro x _ n hn hAn j hj
    have hj_lt : j < activeOrder m A := lt_of_lt_of_le hj (le_activeOrder_of_ne_zero hn hAn)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (isIteratedDifferentiableOn_iff.mp hfd.isIteratedDifferentiableOn) j hj_lt y hy
  · intro x hx
    rw [varDiffOpWithin_def,
      ← sum_range_activeOrder_mul_eq (fun n ↦ iteratedDerivWithin n Ψ (Set.Ico (-l) l) x)]
    have hwithin_eq :
        ∑ n ∈ Finset.range (activeOrder m A + 1),
            A n * iteratedDerivWithin n Ψ (Set.Ico (-l) l) x =
          ∑ n ∈ Finset.range (activeOrder m A + 1), A n * iteratedDeriv n Ψ x :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn_le : n ≤ activeOrder m A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico (-l) l)
          ((hcd.of_le (Nat.cast_le.mpr hn_le)).contDiffAt) hx]
    rw [hwithin_eq, sum_range_activeOrder_mul_eq, ← constDiffOp_eq_sum, hop_global x hx]

/-- **Theorem 2.2**: if $0 < l$, $A_0 \ne 0$, $\sigma_k^2 + \omega_k^2 \ne 0$ for all $k \ge 1$,
$f \in C[-l, l]$, and the Fourier coefficients of $f$ belong to $\ell^1$, then the resolved series
$\Psi_p$ is $C^{\mathrm{activeOrder}(m, A)}$ on $\mathbb{R}$, belongs to
$FD^{(\mathrm{activeOrder}(m, A))}[-l, l[$, solves $\sum_{n=0}^{2m} A_n \Psi^{(n)} = f$ on
$[-l, l[$, and satisfies `constDiffOp m A Ψ_p x = f x` throughout the closed interval $[-l, l]$. -/
theorem isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn {l : ℝ} (hl : 0 < l)
    {m : ℕ} {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-l) l))
    (hl1 : IsFourierSeqInL1 (Fourier.fourierCosCoeff l f 0) (Fourier.fourierCosCoeff l f)
      (Fourier.fourierSinCoeff l f)) :
    ContDiff ℝ (activeOrder m A)
        (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) ∧
      MemFourierDiff l (activeOrder m A)
        (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) ∧
      IsConstODESolutionOn m A f (Set.Ico (-l) l)
        (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) ∧
      ∀ x ∈ Set.Icc (-l) l,
        constDiffOp m A
          (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
            (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) x = f x := by
  have hsum := (isFourierSeqInL1_iff _ _ _).mp hl1
  have heq_Icc := Fourier.eqOn_Icc_trigSeries_of_continuousOn_of_summable hl hf hsum
  have hf_tend : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto
        (fun N ↦ Fourier.trigPartialSum l (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f) N x)
        Filter.atTop (𝓝 (f x)) := fun x hx ↦ by
    rw [heq_Icc (Set.Ico_subset_Icc_self hx)]
    exact (Fourier.tendstoUniformly_trigPartialSum_of_summable l _ hsum).tendsto_at x
  obtain ⟨hcd, hfd, hsol, _⟩ :=
    isConstODESolutionOn_constCoeffParticularSeries hl hA0 hden hf_tend hl1
  exact ⟨hcd, hfd, hsol, fun x hx ↦
    (constDiffOp_constCoeffParticularSeries_eq_trigSeries hl hA0 hden hl1 x).trans
      (heq_Icc hx).symm⟩

/-- Nonvanishing-leading-coefficient corollary of Theorem 2.2: when additionally $A_{2m} \ne 0$,
the particular series $\Psi_p$ enjoys full $C^{2m}$ regularity on $\mathbb{R}$, belongs to
$FD^{(2m)}[-l, l[$, and solves $\sum_{n=0}^{2m} A_n \Psi^{(n)} = f$ on $[-l, l[$. -/
theorem memFourierDiff_two_mul_and_isConstODESolutionOn_of_leading_ne_zero {l : ℝ} (hl : 0 < l)
    {m : ℕ} {A : ℕ → ℝ} (hA0 : A 0 ≠ 0) (hA2m : A (2 * m) ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-l) l))
    (hl1 : IsFourierSeqInL1 (Fourier.fourierCosCoeff l f 0) (Fourier.fourierCosCoeff l f)
      (Fourier.fourierSinCoeff l f)) :
    ContDiff ℝ (2 * m)
        (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) ∧
      MemFourierDiff l (2 * m)
        (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) ∧
      IsConstODESolutionOn m A f (Set.Ico (-l) l)
        (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) := by
  obtain ⟨hcd, hfd, hsol, _⟩ :=
    isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn hl hA0 hden hf hl1
  rw [activeOrder_eq_two_mul_of_ne_zero hA2m] at hcd hfd
  exact ⟨hcd, hfd, hsol⟩

/-! ### 3. Complete standing-assumption counterexample to Lemma 3.1 -/

/-- Strict positivity $\sigma_k(x)^2 + \omega_k(x)^2 > 0$ on $[-1, 1[$ for the step-function
counterexample `lemma31CounterCoeff` ($l = 1$, $m = 1$) at every harmonic index $k \in \mathbb{N}$.
-/
theorem sigmaVar_sq_add_omegaVar_sq_lemma31CounterCoeff_pos (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (-1) 1) :
    0 < sigmaVar 1 1 lemma31CounterCoeff k x ^ 2 +
      omegaVar 1 1 lemma31CounterCoeff k x ^ 2 := by
  have hA0_pos : 0 < lemma31CounterCoeff 0 x := by
    rw [lemma31CounterCoeff_zero]
    exact (forall_mem_Ico_stepFun_iff lemma31CounterPartition ![1, 2]
      (p := fun v ↦ 0 < v)).mpr (fun i ↦ by fin_cases i <;> norm_num) x hx
  have hA2_eq : lemma31CounterCoeff 2 x = -1 := by
    rw [lemma31CounterCoeff_two]
    exact (forall_mem_Ico_stepFun_iff lemma31CounterPartition ![-1, -1]
      (p := fun v ↦ v = -1)).mpr (fun i ↦ by fin_cases i <;> norm_num) x hx
  have hsig :
      sigmaVar 1 1 lemma31CounterCoeff k x =
        lemma31CounterCoeff 0 x + ((k : ℝ) * Real.pi) ^ 2 := by
    rw [sigmaVar_def, sigmaConst_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, hA2_eq]
    ring
  have hsig_pos : 0 < sigmaVar 1 1 lemma31CounterCoeff k x := by
    rw [hsig]
    exact add_pos_of_pos_of_nonneg hA0_pos (sq_nonneg _)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hsig_pos) (sq_nonneg _)

/-- Bundled disproof of Lemma 3.1 without continuity of $A_n$: for $l = 1$, $m = 1$,
`lemma31CounterCoeff`, and $\Psi = 1$, every standing hypothesis of Section 3 holds ($\Psi \in
FD^{(2)}[-1, 1[$, each $A_n$ for $n \le 2$ is a simple step function on $[-1, 1[$, $A_0$ and $A_2$
are everywhere nonzero on $[-1, 1[$, and $\sigma_k(x)^2 + \omega_k(x)^2 > 0$ on $[-1, 1[$ for all
$k \ge 1$), yet $L_S(\Psi)(1 / 3)$ has no limit as $S \to \infty$. -/
theorem lemma31_step_counterexample :
    MemFourierDiff 1 2 (fun _ ↦ 1) ∧
      (∀ n ≤ 2, IsSimpleStepOn 1 (lemma31CounterCoeff n)) ∧
      (∀ x ∈ Set.Ico (-1) 1,
        lemma31CounterCoeff 0 x ≠ 0 ∧ lemma31CounterCoeff 2 x ≠ 0) ∧
      (∀ x ∈ Set.Ico (-1) 1, ∀ k : ℕ, 1 ≤ k →
        0 < sigmaVar 1 1 lemma31CounterCoeff k x ^ 2 +
          omegaVar 1 1 lemma31CounterCoeff k x ^ 2) ∧
      ¬ ∃ L : ℝ, Filter.Tendsto
        (fun S ↦ gridApproxDiffOp 1 1 lemma31CounterCoeff S (fun _ ↦ 1) (1 / 3))
        Filter.atTop (𝓝 L) :=
  ⟨memFourierDiff_lemma31Counter_one,
    fun _ hn ↦ isSimpleStepOn_lemma31CounterCoeff hn,
    fun _ hx ↦ lemma31CounterCoeff_ne_zero_on_Ico hx,
    fun _ hx k _ ↦ sigmaVar_sq_add_omegaVar_sq_lemma31CounterCoeff_pos k hx,
    not_exists_tendsto_gridApproxDiffOp_lemma31Counter⟩

/-! ### 4. Quadratic-Hölder variable-coefficient theorem (Theorem 3.2 and Remark 3.3) -/

private lemma isODESolutionOn_congr {m : ℕ} {A₁ A₂ : ℕ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    {S : Set ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (hA : ∀ n ≤ 2 * m, Set.EqOn (A₁ n) (A₂ n) S)
    (hf : Set.EqOn f₁ f₂ S) (hΨ : Set.EqOn Ψ₁ Ψ₂ S)
    (hsol : IsODESolutionOn m A₁ f₁ S Ψ₁) :
    IsODESolutionOn m A₂ f₂ S Ψ₂ := by
  rw [isODESolutionOn_iff] at hsol ⊢
  refine ⟨fun x hx n hn hA2 j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have hA1 : A₁ n x ≠ 0 := by rwa [hA n hn hx]
    have hcongr := iteratedDerivWithin_congr (n := j) hΨ.symm
    filter_upwards [hsol.1 x hx n hn hA1 j hj, self_mem_nhdsWithin] with y hd hy
    exact hd.congr hcongr (hcongr hy)
  · rw [varDiffOpWithin_def, ← hf hx, ← hsol.2 x hx, varDiffOpWithin_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [← hA n hn_le hx, iteratedDerivWithin_congr hΨ.symm hx]

/-- **Theorem 3.2** (half-open interval formulation): if $0 < l$, $A_0(x) = 1$ and
$\sigma_k(x)^2 + \omega_k(x)^2 \ne 0$ on $[-l, l[$ for all $k \ge 1$, the trigonometric partial sums
of $(c_0, c, d) \in \ell^1$ converge pointwise on $[-l, l[$ to $f$, and both normalized symbol
ratios satisfy a quadratic-Hölder bound $|g(x + h) - g(x)| \le C |h|^2$ on $[-l, l[$, then every
coefficient $A_n$ ($n \le 2m$) is constant on $[-l, l[$ ($A_n(x) = A_n(-l)$),
`varParticularSeriesUnitA0 l m A c₀ c d` belongs to
$FD^{(\mathrm{activeOrder}(m, A(\cdot)(-l)))}[-l, l[$, and it solves $\sum_{n=0}^{2m} A_n(x)
\Psi^{(n)}(x) = f(x)$ on $[-l, l[$. -/
theorem isODESolutionOn_varParticularSeriesUnitA0_of_quadratic_holder {l : ℝ} (hl : 0 < l)
    {m : ℕ} {A : ℕ → ℝ → ℝ} (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x = 1)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x) Filter.atTop (𝓝 (f x)))
    (hl1 : IsFourierSeqInL1 c₀ c d)
    (hholder : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ico (-l) l, ∀ h : ℝ,
      x + h ∈ Set.Ico (-l) l →
        |omegaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            omegaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2 ∧
        |sigmaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            sigmaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2) :
    (∀ n ≤ 2 * m, ∀ x ∈ Set.Ico (-l) l, A n x = A n (-l)) ∧
      MemFourierDiff l (activeOrder m (fun n ↦ A n (-l)))
        (varParticularSeriesUnitA0 l m A c₀ c d) ∧
      IsODESolutionOn m A f (Set.Ico (-l) l)
        (varParticularSeriesUnitA0 l m A c₀ c d) := by
  have hneg_mem : -l ∈ Set.Ico (-l) l := ⟨le_rfl, neg_lt_self hl⟩
  have hconst := coeff_eq_at_neg_left_of_quadratic_holder hl hA0 hden hholder
  have heq_Ψ : Set.EqOn (varParticularSeriesUnitA0 l m A c₀ c d)
      (constCoeffParticularSeries l m (fun n ↦ A n (-l)) c₀ c d) (Set.Ico (-l) l) :=
    fun _ hx ↦
      varParticularSeriesUnitA0_eq_constCoeffParticularSeries_of_quadratic_holder
        hl hA0 hden hholder c₀ c d hx
  have hA0_neg : A 0 (-l) ≠ 0 := by rw [hA0 (-l) hneg_mem]; exact one_ne_zero
  have hden_neg : ∀ k : ℕ, 1 ≤ k →
      sigmaConst l m (fun n ↦ A n (-l)) k ^ 2 + omegaConst l m (fun n ↦ A n (-l)) k ^ 2 ≠ 0 := by
    intro k hk
    rw [← sigmaVar_def, ← omegaVar_def]
    exact hden (-l) hneg_mem k hk
  obtain ⟨_, hfd_c, hsol_c, _⟩ :=
    isConstODESolutionOn_constCoeffParticularSeries hl hA0_neg hden_neg hf hl1
  rw [isConstODESolutionOn_def] at hsol_c
  exact ⟨hconst, (memFourierDiff_congr hl heq_Ψ.symm).mp hfd_c,
    isODESolutionOn_congr (fun n hn _ hx ↦ (hconst n hn _ hx).symm)
      (Set.eqOn_refl f _) heq_Ψ.symm hsol_c⟩

/-- **Theorem 3.2** (with continuous coefficients $A_n \in C[-l, l]$): under the hypotheses of
Theorem 3.2 together with $A_n \in C[-l, l]$ for $0 \le n \le 2m$, continuity across the right
endpoint extends constancy $A_n(x) = A_n(-l)$ to the entire closed interval $[-l, l]$, while
`varParticularSeriesUnitA0 l m A c₀ c d` belongs to
$FD^{(\mathrm{activeOrder}(m, A(\cdot)(-l)))}[-l, l[$ and solves the ODE on $[-l, l[$. -/
theorem isODESolutionOn_and_const_on_Icc_of_quadratic_holder {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ → ℝ} (hA_cont : ∀ n ≤ 2 * m, ContinuousOn (A n) (Set.Icc (-l) l))
    (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x = 1)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x) Filter.atTop (𝓝 (f x)))
    (hl1 : IsFourierSeqInL1 c₀ c d)
    (hholder : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ico (-l) l, ∀ h : ℝ,
      x + h ∈ Set.Ico (-l) l →
        |omegaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            omegaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2 ∧
        |sigmaVar l m A k (x + h) /
              (sigmaVar l m A k (x + h) ^ 2 + omegaVar l m A k (x + h) ^ 2) -
            sigmaVar l m A k x / (sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2)| ≤
          C * |h| ^ 2) :
    (∀ n ≤ 2 * m, ∀ x ∈ Set.Icc (-l) l, A n x = A n (-l)) ∧
      MemFourierDiff l (activeOrder m (fun n ↦ A n (-l)))
        (varParticularSeriesUnitA0 l m A c₀ c d) ∧
      IsODESolutionOn m A f (Set.Ico (-l) l)
        (varParticularSeriesUnitA0 l m A c₀ c d) := by
  obtain ⟨hconst_Ico, hfd, hsol⟩ :=
    isODESolutionOn_varParticularSeriesUnitA0_of_quadratic_holder hl hA0 hden hf hl1 hholder
  refine ⟨fun n hn ↦ ?_, hfd, hsol⟩
  have hcl : Set.Icc (-l) l ⊆ closure (Set.Ico (-l) l) :=
    (closure_Ico (neg_lt_self hl).ne).ge
  exact Set.EqOn.of_subset_closure (hconst_Ico n hn) (hA_cont n hn) continuousOn_const
    Set.Ico_subset_Icc_self hcl

/-- **Remark 3.3**: Theorem 2.2 recovered directly as a specialization of Theorem 3.2
(`isODESolutionOn_and_const_on_Icc_of_quadratic_holder`) by normalizing the constant coefficients
to $A'_n(x) = A_n / A_0$ and verifying the quadratic-Hölder condition with $C = 1 > 0$. -/
theorem isConstODESolutionOn_via_theorem_3_2 {l : ℝ} (hl : 0 < l) {m : ℕ}
    {A : ℕ → ℝ} (hA0 : A 0 ≠ 0)
    (hden : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2 ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-l) l))
    (hl1 : IsFourierSeqInL1 (Fourier.fourierCosCoeff l f 0) (Fourier.fourierCosCoeff l f)
      (Fourier.fourierSinCoeff l f)) :
    IsConstODESolutionOn m A f (Set.Ico (-l) l)
      (constCoeffParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
        (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) := by
  let A' : ℕ → ℝ → ℝ := fun n _ ↦ A n / A 0
  let c₀ : ℝ := Fourier.fourierCosCoeff l f 0
  let c : ℕ → ℝ := Fourier.fourierCosCoeff l f
  let d : ℕ → ℝ := Fourier.fourierSinCoeff l f
  let c₀' : ℝ := c₀ / A 0
  let c' : ℕ → ℝ := fun k ↦ c k / A 0
  let d' : ℕ → ℝ := fun k ↦ d k / A 0
  let f' : ℝ → ℝ := fun x ↦ f x / A 0
  have hsum := (isFourierSeqInL1_iff c₀ c d).mp hl1
  have heq_Icc := Fourier.eqOn_Icc_trigSeries_of_continuousOn_of_summable hl hf hsum
  have hA'_cont : ∀ n ≤ 2 * m, ContinuousOn (A' n) (Set.Icc (-l) l) :=
    fun _ _ ↦ continuousOn_const
  have hA'0 : ∀ x ∈ Set.Ico (-l) l, A' 0 x = 1 := fun _ _ ↦ div_self hA0
  have hden' : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A' k x ^ 2 + omegaVar l m A' k x ^ 2 ≠ 0 := by
    intro x _ k hk
    rw [sigmaVar_def, omegaVar_def, sigmaConst_div_const, omegaConst_div_const,
      show (sigmaConst l m A k / A 0) ^ 2 + (omegaConst l m A k / A 0) ^ 2 =
        (sigmaConst l m A k ^ 2 + omegaConst l m A k ^ 2) / A 0 ^ 2 by ring]
    exact div_ne_zero (hden k hk) (pow_ne_zero 2 hA0)
  have hf' : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀' c' d' N x)
        Filter.atTop (𝓝 (f' x)) := fun x hx ↦ by
    have ht : Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x)
        Filter.atTop (𝓝 (f x)) := by
      rw [heq_Icc (Set.Ico_subset_Icc_self hx)]
      exact (Fourier.tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).tendsto_at x
    refine (ht.div_const (A 0)).congr fun N ↦ ?_
    have hsmul := Fourier.trigPartialSum_smul l (A 0)⁻¹ c₀ c d N x
    simpa only [inv_mul_eq_div] using hsmul.symm
  have hl1' : IsFourierSeqInL1 c₀' c' d' := by
    rw [isFourierSeqInL1_iff]
    have hfun : (fun k : ℕ ↦ |c' (k + 1)| + |d' (k + 1)|) =
        fun k ↦ (|c (k + 1)| + |d (k + 1)|) / |A 0| := by
      ext k; dsimp only [c', d']; rw [abs_div, abs_div, add_div]
    rw [hfun]
    exact hsum.div_const |A 0|
  have hholder' : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Set.Ico (-l) l, ∀ h : ℝ,
      x + h ∈ Set.Ico (-l) l →
        |omegaVar l m A' k (x + h) /
              (sigmaVar l m A' k (x + h) ^ 2 + omegaVar l m A' k (x + h) ^ 2) -
            omegaVar l m A' k x / (sigmaVar l m A' k x ^ 2 + omegaVar l m A' k x ^ 2)| ≤
          C * |h| ^ 2 ∧
        |sigmaVar l m A' k (x + h) /
              (sigmaVar l m A' k (x + h) ^ 2 + omegaVar l m A' k (x + h) ^ 2) -
            sigmaVar l m A' k x / (sigmaVar l m A' k x ^ 2 + omegaVar l m A' k x ^ 2)| ≤
          C * |h| ^ 2 := by
    refine ⟨1, zero_lt_one, fun k _ x _ h _ ↦ ?_⟩
    have hsig_eq : sigmaVar l m A' k (x + h) = sigmaVar l m A' k x := by
      rw [sigmaVar_def, sigmaVar_def]
    have hom_eq : omegaVar l m A' k (x + h) = omegaVar l m A' k x := by
      rw [omegaVar_def, omegaVar_def]
    rw [hsig_eq, hom_eq, sub_self, sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨_, _, hsol'⟩ :=
    isODESolutionOn_and_const_on_Icc_of_quadratic_holder hl hA'_cont hA'0 hden' hf' hl1' hholder'
  have hΨ_eq : varParticularSeriesUnitA0 l m A' c₀' c' d' =
      constCoeffParticularSeries l m A c₀ c d := by
    ext x
    rw [varParticularSeriesUnitA0_eq_varParticularSeries l m A' c₀' c' d' (div_self hA0),
      varParticularSeries_def]
    exact constCoeffParticularSeries_div_const l m A c₀ c d hA0 x
  rw [hΨ_eq, isODESolutionOn_iff] at hsol'
  refine isConstODESolutionOn_iff.mpr ⟨fun x hx n hn hAn j hj ↦
    hsol'.1 x hx n hn (div_ne_zero hAn hA0) j hj, fun x hx ↦ ?_⟩
  have hop' := congrArg (A 0 * ·) (hsol'.2 x hx)
  dsimp only [f'] at hop'
  rw [mul_div_cancel₀ (f x) hA0, varDiffOpWithin_def, Finset.mul_sum] at hop'
  rw [varDiffOpWithin_def, ← hop']
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [A']
  rw [← mul_assoc, mul_div_cancel₀ (A n) hA0]

/-! ### 5. Simple step-function coefficient ODEs away from breakpoints (Theorem 3.4) -/

/-- **Theorem 3.4**: if $0 < l$, each coefficient $A_n$ ($0 \le n \le 2m$) agrees on $[-l, l[$ with
a simple step function `stepFun (P n) (val n)` on $[-l, l[$, $A_0(x) \ne 0$ and
$\sigma_k(x)^2 + \omega_k(x)^2 \ne 0$ on $[-l, l[$ for all $k \ge 1$, the trigonometric partial sums
of $(c_0, c, d) \in \ell^1$ converge pointwise on $[-l, l[$ to $f$, then on the open complement
$(-l, l) \setminus \mathrm{jointBreakpoints}(P)$ of all interior breakpoints,
`varParticularSeries l m A c₀ c d` satisfies `IsODESolutionOn`, is locally $C^n$ whenever
$A_n(x) \ne 0$, and satisfies `varDiffOp m A ... x = f x`. -/
theorem isODESolutionOn_stepCoeff_varParticularSeries {l : ℝ} (hl : 0 < l) {m : ℕ}
    {s : Fin (2 * m + 1) → ℕ} (P : ∀ n : Fin (2 * m + 1), IntervalPartition l (s n))
    (val : ∀ n : Fin (2 * m + 1), Fin (s n) → ℝ) {A : ℕ → ℝ → ℝ}
    (hA : ∀ (n : Fin (2 * m + 1)), ∀ x ∈ Set.Ico (-l) l, A n.1 x = stepFun (P n) (val n) x)
    (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x ≠ 0)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x) Filter.atTop (𝓝 (f x)))
    (hl1 : IsFourierSeqInL1 c₀ c d) :
    IsODESolutionOn m A f (Set.Ioo (-l) l \ jointBreakpoints P)
        (varParticularSeries l m A c₀ c d) ∧
      ∀ x ∈ Set.Ioo (-l) l \ jointBreakpoints P,
        (∀ n ≤ 2 * m, A n x ≠ 0 → ContDiffAt ℝ n (varParticularSeries l m A c₀ c d) x) ∧
          varDiffOp m A (varParticularSeries l m A c₀ c d) x = f x := by
  have hsum := (isFourierSeqInL1_iff c₀ c d).mp hl1
  refine isODESolutionOn_open_of_locally_eq (isOpen_Ioo_sdiff_jointBreakpoints P) fun x₀ hx₀ ↦ ?_
  have hx₀_Ico : x₀ ∈ Set.Ico (-l) l := Set.Ioo_subset_Ico_self hx₀.1
  obtain ⟨r, hr, hsub, hstep_const⟩ := exists_Ioo_subset_and_stepFun_const P val hx₀
  let A₀ : ℕ → ℝ := fun n ↦ A n x₀
  let Ψ₀ : ℝ → ℝ := constCoeffParticularSeries l m A₀ c₀ c d
  have hA0_x₀ : A₀ 0 ≠ 0 := hA0 x₀ hx₀_Ico
  have hden_x₀ : ∀ k : ℕ, 1 ≤ k → sigmaConst l m A₀ k ^ 2 + omegaConst l m A₀ k ^ 2 ≠ 0 := by
    intro k hk
    rw [← sigmaVar_def, ← omegaVar_def]
    exact hden x₀ hx₀_Ico k hk
  obtain ⟨hcd_q, _, _⟩ :=
    contDiff_and_memFourierDiff_constCoeffParticularSeries hl hA0_x₀ hden_x₀ hl1
  refine ⟨r, Ψ₀, hr, hsub, ?_, ?_, ?_⟩
  · intro x hxB
    have hx_Ico : x ∈ Set.Ico (-l) l := Set.Ioo_subset_Ico_self (hsub hxB).1
    rw [varParticularSeries_def]
    refine constCoeffParticularSeries_congr l m (fun n hn ↦ ?_) c₀ c d x
    let nFin : Fin (2 * m + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    exact (hA nFin x hx_Ico).trans
      ((hstep_const nFin x hxB).trans (hA nFin x₀ hx₀_Ico).symm)
  · intro n hn hAn
    exact hcd_q.of_le (Nat.cast_le.mpr (le_activeOrder_of_ne_zero hn hAn))
  · exact (constDiffOp_constCoeffParticularSeries_eq_trigSeries hl hA0_x₀ hden_x₀ hl1 x₀).trans
      (tendsto_nhds_unique
        ((Fourier.tendstoUniformly_trigPartialSum_of_summable l c₀ hsum).tendsto_at x₀)
        (hf x₀ hx₀_Ico))

/-- Continuous-forcing specialization of Theorem 3.4: when $f \in C[-l, l]$ has $\ell^1$ Fourier
coefficients on $[-l, l]$, `varParticularSeries` built from the Fourier coefficients of $f$ solves
the step-coefficient ODE on $(-l, l) \setminus \mathrm{jointBreakpoints}(P)$. -/
theorem isODESolutionOn_stepCoeff_of_continuousOn {l : ℝ} (hl : 0 < l) {m : ℕ}
    {s : Fin (2 * m + 1) → ℕ} (P : ∀ n : Fin (2 * m + 1), IntervalPartition l (s n))
    (val : ∀ n : Fin (2 * m + 1), Fin (s n) → ℝ) {A : ℕ → ℝ → ℝ}
    (hA : ∀ (n : Fin (2 * m + 1)), ∀ x ∈ Set.Ico (-l) l, A n.1 x = stepFun (P n) (val n) x)
    (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x ≠ 0)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-l) l))
    (hl1 : IsFourierSeqInL1 (Fourier.fourierCosCoeff l f 0) (Fourier.fourierCosCoeff l f)
      (Fourier.fourierSinCoeff l f)) :
    IsODESolutionOn m A f (Set.Ioo (-l) l \ jointBreakpoints P)
        (varParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
          (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) ∧
      ∀ x ∈ Set.Ioo (-l) l \ jointBreakpoints P,
        (∀ n ≤ 2 * m, A n x ≠ 0 →
          ContDiffAt ℝ n
            (varParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
              (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) x) ∧
          varDiffOp m A
            (varParticularSeries l m A (Fourier.fourierCosCoeff l f 0)
              (Fourier.fourierCosCoeff l f) (Fourier.fourierSinCoeff l f)) x = f x := by
  have hsum := (isFourierSeqInL1_iff _ _ _).mp hl1
  have heq_Icc := Fourier.eqOn_Icc_trigSeries_of_continuousOn_of_summable hl hf hsum
  refine isODESolutionOn_stepCoeff_varParticularSeries hl P val hA hA0 hden (fun x hx ↦ ?_) hl1
  rw [heq_Icc (Set.Ico_subset_Icc_self hx)]
  exact (Fourier.tendstoUniformly_trigPartialSum_of_summable l _ hsum).tendsto_at x

/-- Nonvanishing-leading-coefficient specialization of Theorem 3.4: when additionally
$A_{2m}(x) \ne 0$ for every $x \in [-l, l[$, `varParticularSeries l m A c₀ c d` is $C^{2m}$ on the
entire open set $(-l, l) \setminus \mathrm{jointBreakpoints}(P)$ and solves the step-coefficient
ODE there. -/
theorem contDiffOn_and_isODESolutionOn_stepCoeff_of_leading_ne_zero {l : ℝ} (hl : 0 < l)
    {m : ℕ} {s : Fin (2 * m + 1) → ℕ} (P : ∀ n : Fin (2 * m + 1), IntervalPartition l (s n))
    (val : ∀ n : Fin (2 * m + 1), Fin (s n) → ℝ) {A : ℕ → ℝ → ℝ}
    (hA : ∀ (n : Fin (2 * m + 1)), ∀ x ∈ Set.Ico (-l) l, A n.1 x = stepFun (P n) (val n) x)
    (hA0 : ∀ x ∈ Set.Ico (-l) l, A 0 x ≠ 0)
    (hA2m : ∀ x ∈ Set.Ico (-l) l, A (2 * m) x ≠ 0)
    (hden : ∀ x ∈ Set.Ico (-l) l, ∀ k : ℕ, 1 ≤ k →
      sigmaVar l m A k x ^ 2 + omegaVar l m A k x ^ 2 ≠ 0)
    {c₀ : ℝ} {c d : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto (fun N ↦ Fourier.trigPartialSum l c₀ c d N x) Filter.atTop (𝓝 (f x)))
    (hl1 : IsFourierSeqInL1 c₀ c d) :
    ContDiffOn ℝ (2 * m) (varParticularSeries l m A c₀ c d)
        (Set.Ioo (-l) l \ jointBreakpoints P) ∧
      IsODESolutionOn m A f (Set.Ioo (-l) l \ jointBreakpoints P)
        (varParticularSeries l m A c₀ c d) ∧
      ∀ x ∈ Set.Ioo (-l) l \ jointBreakpoints P,
        varDiffOp m A (varParticularSeries l m A c₀ c d) x = f x := by
  obtain ⟨hsol, hpt⟩ :=
    isODESolutionOn_stepCoeff_varParticularSeries hl P val hA hA0 hden hf hl1
  refine ⟨fun x hx ↦
    ((hpt x hx).1 (2 * m) le_rfl (hA2m x (Set.Ioo_subset_Ico_self hx.1))).contDiffWithinAt,
    hsol, fun x hx ↦ (hpt x hx).2⟩

end Papers.arxiv_1505_06247

end
