module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, "On a linear non-homogeneous ordinary
differential equation of the higher order whose coefficients are real-valued simple step
functions", arXiv:1505.06247 (v1), https://arxiv.org/abs/1505.06247. Original paper copyright (c)
2015 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CantorUniqueness.Basic
public import PaperLib.Analysis.Fourier.CantorUniqueness.Uniqueness
public import Papers.arxiv_1505_06247.StepPartitions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Fourier-Differentiable Function Spaces and Higher-Order Differential Operators

Function spaces, trigonometric regularity, grid-approximated differential operators, and ordinary
differential equation solution predicates on half-open intervals $[-l, l[$:

1. Iterated differentiability on subsets `Papers.arxiv_1505_06247.IsIteratedDifferentiableOn`,
   monotone order inclusion, smooth sufficient conditions under `UniqueDiffOn`, continuity, and
   linearity of iterated within-set derivatives.
2. The Fourier-differentiable function space `Papers.arxiv_1505_06247.MemFourierDiff`
   ($FD^{(n)}[-l, l[$) and its real vector-subspace bundle
   `Papers.arxiv_1505_06247.fourierDiffSubmodule`, half-open congruence, membership of constants
   and trigonometric partial sums, and $C^n$ / $FD^{(n)}$ regularity
   `Papers.arxiv_1505_06247.contDiff_and_memFourierDiff_trigSeries` of weighted-$\ell^1$
   trigonometric series.
3. The $\ell^1$ Fourier coefficient predicate `Papers.arxiv_1505_06247.IsFourierSeqInL1` and
   piecewise Fourier-differentiable spaces `Papers.arxiv_1505_06247.MemPiecewiseFourierDiff`,
   `Papers.arxiv_1505_06247.MemPiQuarterFourierDiff22`, and
   `Papers.arxiv_1505_06247.piecewiseFourierDiffSubmodule`.
4. Higher-order linear differential operators `Papers.arxiv_1505_06247.varDiffOpWithin`,
   `Papers.arxiv_1505_06247.varDiffOp`, `Papers.arxiv_1505_06247.constDiffOpWithin`,
   `Papers.arxiv_1505_06247.constDiffOp`, and the uniform-midpoint grid operator
   `Papers.arxiv_1505_06247.gridApproxDiffOp`, together with pointwise convergence under
   coefficient continuity and an explicit simple step-function counterexample at an interior jump
   discontinuity.
5. Genuine local-differentiability solution predicates `Papers.arxiv_1505_06247.IsODESolutionOn`
   and `Papers.arxiv_1505_06247.IsConstODESolutionOn`, together with open-set local-to-global
   gluing from smooth constant-coefficient solutions
   `Papers.arxiv_1505_06247.isODESolutionOn_open_of_locally_eq`.

## Main declarations

- `Papers.arxiv_1505_06247.IsIteratedDifferentiableOn`,
  `Papers.arxiv_1505_06247.iteratedDerivWithin_add_of_isIteratedDifferentiableOn`,
  `Papers.arxiv_1505_06247.iteratedDerivWithin_const_mul_of_isIteratedDifferentiableOn`,
  `Papers.arxiv_1505_06247.iteratedDerivWithin_neg_of_isIteratedDifferentiableOn`,
  `Papers.arxiv_1505_06247.iteratedDerivWithin_sum_of_isIteratedDifferentiableOn`: iterated
  differentiability on sets and linearity of `iteratedDerivWithin`.
- `Papers.arxiv_1505_06247.MemFourierDiff`, `Papers.arxiv_1505_06247.fourierDiffSubmodule`,
  `Papers.arxiv_1505_06247.memFourierDiff_congr`, `Papers.arxiv_1505_06247.memFourierDiff_const`,
  `Papers.arxiv_1505_06247.memFourierDiff_trigPartialSum`,
  `Papers.arxiv_1505_06247.contDiff_and_memFourierDiff_trigSeries`: the space $FD^{(n)}[-l, l[$
  and weighted-$\ell^1$ trigonometric series regularity.
- `Papers.arxiv_1505_06247.IsFourierSeqInL1`: summability of $(\frac{c_0}{2}, c_1, d_1, c_2, d_2,
  \dots)$.
- `Papers.arxiv_1505_06247.MemPiecewiseFourierDiff`,
  `Papers.arxiv_1505_06247.MemPiQuarterFourierDiff22`,
  `Papers.arxiv_1505_06247.memPiQuarterFourierDiff22_iff_memPiecewiseFourierDiff`,
  `Papers.arxiv_1505_06247.piecewiseFourierDiffSubmodule`: piecewise $FD^{(n)}$ spaces across
  partitions.
- `Papers.arxiv_1505_06247.varDiffOpWithin`, `Papers.arxiv_1505_06247.varDiffOp`,
  `Papers.arxiv_1505_06247.constDiffOpWithin`, `Papers.arxiv_1505_06247.constDiffOp`,
  `Papers.arxiv_1505_06247.gridApproxDiffOp`,
  `Papers.arxiv_1505_06247.varDiffOpWithin_eq_sum_uniformSubinterval_indicator`,
  `Papers.arxiv_1505_06247.tendsto_gridApproxDiffOp_of_continuousWithinAt`,
  `Papers.arxiv_1505_06247.tendsto_gridApproxDiffOp_of_continuousOn_Icc`: differential operators
  $L$ and $L_S$ and pointwise convergence.
- `Papers.arxiv_1505_06247.lemma31CounterPartition`,
  `Papers.arxiv_1505_06247.lemma31CounterCoeff`,
  `Papers.arxiv_1505_06247.not_exists_tendsto_gridApproxDiffOp_lemma31Counter`: step-coefficient
  divergence witness at an interior breakpoint.
- `Papers.arxiv_1505_06247.IsODESolutionOn`, `Papers.arxiv_1505_06247.IsConstODESolutionOn`,
  `Papers.arxiv_1505_06247.isConstODESolutionOn_of_isIteratedDifferentiableOn`,
  `Papers.arxiv_1505_06247.isODESolutionOn_open_of_locally_eq`: non-totalized ODE solution
  predicates and local-to-global open-set gluing.

## Source correspondence

- `arXiv:1505.06247v1` (`PanGioCharg.tex`), Section 2:
  definition of $FD^{(n)}[-l, l[$ (lines 166--171), constant-coefficient equation (2.3) (lines
  180--191), and $\ell_1$ Fourier sequence condition (lines 220--223).
- `arXiv:1505.06247v1`, Section 3: variable-coefficient operator $L$, indicator decomposition on
  the uniform $S$-grid, midpoint-approximated operator $L_S$, and Lemma 3.1 (lines 240--268), plus
  local reduction on $(-l, l) \setminus G$ in the proof of Theorem 3.4 (lines 472--505).
- `arXiv:1505.06247v1`, Section 4: Definition 4.1 of $FD^{(22)}([-\pi, \pi] \setminus G)$ on the
  four-quarter partition (lines 554--560) and general piecewise space $FD^{(2M)}([-l, l[ \setminus
  G)$ in Remark 4.1 (lines 695--702).

## Formalization notes

- **Statement discrepancy in Lemma 3.1 (`arXiv:1505.06247v1`, Section 3, lines 264--268)**:
  Lemma 3.1 states $L(\Psi) = \lim_{S \to \infty} L_S(\Psi)$ for every $\Psi \in FD^{(2m)}[-l, l[$
  without stating a continuity hypothesis on the variable coefficients $A_n$ (whereas Theorem 3.2
  immediately below assumes $A_n \in C[-l, l]$ at line 287, while Section 3 overall treats both
  continuous and simple step coefficients). When $A_n$ are simple step functions on $[-1, 1[$ with
  an interior jump at $x = 1 / 3$ (`Papers.arxiv_1505_06247.lemma31CounterCoeff`, $m = 1$) and
  $\Psi = 1 \in FD^{(2)}[-1, 1[$, $L(\Psi)(1 / 3) = 2$, whereas the uniform cell midpoint for
  $x = 1 / 3$ falls left of $1 / 3$ for $S = 3k + 1$ ($L_S(\Psi)(1 / 3) = 1$) and right of
  $1 / 3$ for $S = 3k + 2$ ($L_S(\Psi)(1 / 3) = 2$) for all $k \ge 1$, so $L_S(\Psi)(1 / 3)$ does
  not converge as $S \to \infty$
  (`Papers.arxiv_1505_06247.not_exists_tendsto_gridApproxDiffOp_lemma31Counter`).
  Pointwise convergence holds at every $x \in [-l, l[$ where each $A_n$ ($0 \le n \le 2m$) is
  continuous within $[-l, l[$
  (`Papers.arxiv_1505_06247.tendsto_gridApproxDiffOp_of_continuousWithinAt`),
  and hence throughout $[-l, l[$ whenever $A_n \in C[-l, l]$
  (`Papers.arxiv_1505_06247.tendsto_gridApproxDiffOp_of_continuousOn_Icc`).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Interval Topology

namespace Papers.arxiv_1505_06247

/-! ### 1. Iterated differentiability on subsets -/

/-- Predicate asserting that $\Psi : \mathbb{R} \to \mathbb{R}$ is $n$-times differentiable within
$S \subseteq \mathbb{R}$, meaning `iteratedDerivWithin j Ψ S` is differentiable on $S$ for every
$0 \le j < n$. -/
def IsIteratedDifferentiableOn (n : ℕ) (Ψ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j Ψ S) S

/-- Definitional unfolding of `IsIteratedDifferentiableOn`. -/
theorem isIteratedDifferentiableOn_def (n : ℕ) (Ψ : ℝ → ℝ) (S : Set ℝ) :
    IsIteratedDifferentiableOn n Ψ S =
      ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j Ψ S) S := by rfl

/-- Equivalence unfolding `IsIteratedDifferentiableOn n Ψ S`. -/
@[simp, grind =]
theorem isIteratedDifferentiableOn_iff {n : ℕ} {Ψ : ℝ → ℝ} {S : Set ℝ} :
    IsIteratedDifferentiableOn n Ψ S ↔
      ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j Ψ S) S := by rfl

/-- Vacuous order-$0$ iterated differentiability on any set $S$. -/
@[simp high]
theorem isIteratedDifferentiableOn_zero (Ψ : ℝ → ℝ) (S : Set ℝ) :
    IsIteratedDifferentiableOn 0 Ψ S :=
  fun j hj ↦ absurd hj (Nat.not_lt_zero j)

/-- Monotonicity of `IsIteratedDifferentiableOn` in the differentiation order $n_1 \le n_2$. -/
theorem IsIteratedDifferentiableOn.mono_order {n₁ n₂ : ℕ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (hle : n₁ ≤ n₂) (h : IsIteratedDifferentiableOn n₂ Ψ S) :
    IsIteratedDifferentiableOn n₁ Ψ S :=
  fun j hj ↦ h j (lt_of_lt_of_le hj hle)

/-- Congruence of `IsIteratedDifferentiableOn` under pointwise equality on $S$. -/
theorem IsIteratedDifferentiableOn.congr {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ} {S : Set ℝ}
    (heq : Set.EqOn Ψ₁ Ψ₂ S) (h : IsIteratedDifferentiableOn n Ψ₁ S) :
    IsIteratedDifferentiableOn n Ψ₂ S :=
  fun j hj ↦ (h j hj).congr (iteratedDerivWithin_congr heq.symm)

/-- On a set with unique derivatives, $C^n$ regularity on $S$ implies
`IsIteratedDifferentiableOn n Ψ S`. -/
theorem IsIteratedDifferentiableOn.of_contDiffOn {n : ℕ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hΨ : ContDiffOn ℝ n Ψ S) :
    IsIteratedDifferentiableOn n Ψ S :=
  fun _ hj ↦ hΨ.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj) hS

/-- On a set with unique derivatives, global $C^n$ regularity on $\mathbb{R}$ implies
`IsIteratedDifferentiableOn n Ψ S`. -/
theorem IsIteratedDifferentiableOn.of_contDiff {n : ℕ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hΨ : ContDiff ℝ n Ψ) :
    IsIteratedDifferentiableOn n Ψ S :=
  IsIteratedDifferentiableOn.of_contDiffOn hS hΨ.contDiffOn

/-- For $1 \le n$, any function satisfying `IsIteratedDifferentiableOn n Ψ S` is continuous on $S$.
-/
theorem IsIteratedDifferentiableOn.continuousOn {n : ℕ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (hn : 1 ≤ n) (h : IsIteratedDifferentiableOn n Ψ S) :
    ContinuousOn Ψ S := by
  simpa only [iteratedDerivWithin_zero] using
    (h 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)).continuousOn

/-- Every constant function satisfies `IsIteratedDifferentiableOn n` on any set $S$. -/
theorem isIteratedDifferentiableOn_const (n : ℕ) (c : ℝ) (S : Set ℝ) :
    IsIteratedDifferentiableOn n (fun _ ↦ c) S := by
  intro j _
  rw [show iteratedDerivWithin j (fun _ : ℝ ↦ c) S = fun _ ↦ if j = 0 then c else 0 from
    funext fun _ ↦ iteratedDerivWithin_const]
  exact differentiableOn_const _

/-- Additivity of `iteratedDerivWithin` up to order $n$ for functions satisfying
`IsIteratedDifferentiableOn n` on $S$. -/
theorem iteratedDerivWithin_add_of_isIteratedDifferentiableOn {n k : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    {S : Set ℝ} {x : ℝ} (h₁ : IsIteratedDifferentiableOn n Ψ₁ S)
    (h₂ : IsIteratedDifferentiableOn n Ψ₂ S) (hk : k ≤ n) (hx : x ∈ S) :
    iteratedDerivWithin k (fun y ↦ Ψ₁ y + Ψ₂ y) S x =
      iteratedDerivWithin k Ψ₁ S x + iteratedDerivWithin k Ψ₂ S x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hcongr : Set.EqOn (iteratedDerivWithin k (fun y ↦ Ψ₁ y + Ψ₂ y) S)
        (fun y ↦ iteratedDerivWithin k Ψ₁ S y + iteratedDerivWithin k Ψ₂ S y) S :=
      fun _ hy ↦ ih (Nat.le_of_succ_le hk) hy
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr hx),
      derivWithin_fun_add (h₁ k hk_lt x hx) (h₂ k hk_lt x hx), ← iteratedDerivWithin_succ,
      ← iteratedDerivWithin_succ]

/-- Closure of `IsIteratedDifferentiableOn n · S` under addition. -/
theorem IsIteratedDifferentiableOn.add {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsIteratedDifferentiableOn n Ψ₁ S) (h₂ : IsIteratedDifferentiableOn n Ψ₂ S) :
    IsIteratedDifferentiableOn n (fun x ↦ Ψ₁ x + Ψ₂ x) S :=
  fun j hj ↦ ((h₁ j hj).add (h₂ j hj)).congr fun _ hx ↦
    iteratedDerivWithin_add_of_isIteratedDifferentiableOn h₁ h₂ hj.le hx

/-- Constant-multiple linearity of `iteratedDerivWithin` up to order $n$ for functions satisfying
`IsIteratedDifferentiableOn n` on $S$. -/
theorem iteratedDerivWithin_const_mul_of_isIteratedDifferentiableOn {n k : ℕ} (c : ℝ)
    {Ψ : ℝ → ℝ} {S : Set ℝ} {x : ℝ} (h : IsIteratedDifferentiableOn n Ψ S)
    (hk : k ≤ n) (hx : x ∈ S) :
    iteratedDerivWithin k (fun y ↦ c * Ψ y) S x = c * iteratedDerivWithin k Ψ S x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hcongr : Set.EqOn (iteratedDerivWithin k (fun y ↦ c * Ψ y) S)
        (fun y ↦ c * iteratedDerivWithin k Ψ S y) S :=
      fun _ hy ↦ ih (Nat.le_of_succ_le hk) hy
    rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr hx),
      derivWithin_const_mul c (h k hk_lt x hx), ← iteratedDerivWithin_succ]

/-- Closure of `IsIteratedDifferentiableOn n · S` under left multiplication by a real constant. -/
theorem IsIteratedDifferentiableOn.const_mul {n : ℕ} (c : ℝ) {Ψ : ℝ → ℝ} {S : Set ℝ}
    (h : IsIteratedDifferentiableOn n Ψ S) :
    IsIteratedDifferentiableOn n (fun x ↦ c * Ψ x) S :=
  fun j hj ↦ ((h j hj).const_mul c).congr fun _ hx ↦
    iteratedDerivWithin_const_mul_of_isIteratedDifferentiableOn c h hj.le hx

/-- Closure of `IsIteratedDifferentiableOn n · S` under real scalar multiplication. -/
theorem IsIteratedDifferentiableOn.const_smul {n : ℕ} (c : ℝ) {Ψ : ℝ → ℝ} {S : Set ℝ}
    (h : IsIteratedDifferentiableOn n Ψ S) :
    IsIteratedDifferentiableOn n (c • Ψ) S :=
  h.const_mul c

/-- Negation linearity of `iteratedDerivWithin` up to order $n$ for functions satisfying
`IsIteratedDifferentiableOn n` on $S$. -/
theorem iteratedDerivWithin_neg_of_isIteratedDifferentiableOn {n k : ℕ} {Ψ : ℝ → ℝ}
    {S : Set ℝ} {x : ℝ} (h : IsIteratedDifferentiableOn n Ψ S) (hk : k ≤ n) (hx : x ∈ S) :
    iteratedDerivWithin k (fun y ↦ -Ψ y) S x = -iteratedDerivWithin k Ψ S x := by
  rw [show (fun y : ℝ ↦ -Ψ y) = fun y ↦ (-1 : ℝ) * Ψ y from funext fun _ ↦ by ring,
    iteratedDerivWithin_const_mul_of_isIteratedDifferentiableOn (-1) h hk hx]
  ring

/-- Closure of `IsIteratedDifferentiableOn n · S` under negation. -/
theorem IsIteratedDifferentiableOn.neg {n : ℕ} {Ψ : ℝ → ℝ} {S : Set ℝ}
    (h : IsIteratedDifferentiableOn n Ψ S) :
    IsIteratedDifferentiableOn n (fun x ↦ -Ψ x) S := by
  rw [show (fun x : ℝ ↦ -Ψ x) = fun x ↦ (-1 : ℝ) * Ψ x from funext fun _ ↦ by ring]
  exact h.const_mul (-1)

/-- Closure of `IsIteratedDifferentiableOn n · S` under subtraction. -/
theorem IsIteratedDifferentiableOn.sub {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsIteratedDifferentiableOn n Ψ₁ S) (h₂ : IsIteratedDifferentiableOn n Ψ₂ S) :
    IsIteratedDifferentiableOn n (fun x ↦ Ψ₁ x - Ψ₂ x) S := by
  rw [show (fun x : ℝ ↦ Ψ₁ x - Ψ₂ x) = fun x ↦ Ψ₁ x + -Ψ₂ x from funext fun _ ↦ by ring]
  exact h₁.add h₂.neg

/-- Closure of `IsIteratedDifferentiableOn n · S` under finite sums. -/
theorem IsIteratedDifferentiableOn.sum {ι : Type*} (J : Finset ι) {n : ℕ} {Φ : ι → ℝ → ℝ}
    {S : Set ℝ} (h : ∀ i ∈ J, IsIteratedDifferentiableOn n (Φ i) S) :
    IsIteratedDifferentiableOn n (fun x ↦ ∑ i ∈ J, Φ i x) S := by
  induction J using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using isIteratedDifferentiableOn_const n 0 S
  | cons a J ha ih =>
    simpa only [Finset.sum_cons] using (h a (Finset.mem_cons_self a J)).add
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Finite-sum linearity of `iteratedDerivWithin` up to order $n$ for families of functions
satisfying `IsIteratedDifferentiableOn n` on $S$. -/
theorem iteratedDerivWithin_sum_of_isIteratedDifferentiableOn {ι : Type*} (J : Finset ι)
    {n k : ℕ} {Φ : ι → ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (h : ∀ i ∈ J, IsIteratedDifferentiableOn n (Φ i) S) (hk : k ≤ n) (hx : x ∈ S) :
    iteratedDerivWithin k (fun y ↦ ∑ i ∈ J, Φ i y) S x =
      ∑ i ∈ J, iteratedDerivWithin k (Φ i) S x := by
  induction J using Finset.cons_induction with
  | empty => simp
  | cons a J ha ih =>
    have ha' : IsIteratedDifferentiableOn n (Φ a) S := h a (Finset.mem_cons_self a J)
    have hJ_mem : ∀ i ∈ J, IsIteratedDifferentiableOn n (Φ i) S :=
      fun i hi ↦ h i (Finset.mem_cons_of_mem hi)
    rw [show (fun y ↦ ∑ i ∈ Finset.cons a J ha, Φ i y) = fun y ↦ Φ a y + ∑ i ∈ J, Φ i y from
      funext fun _ ↦ Finset.sum_cons ha,
      iteratedDerivWithin_add_of_isIteratedDifferentiableOn ha'
        (IsIteratedDifferentiableOn.sum J hJ_mem) hk hx,
      ih hJ_mem, Finset.sum_cons]

/-! ### 2. Fourier-differentiable function space `FD^{(n)}[-l, l[` -/

/-- Membership in the Fourier-differentiable space $FD^{(n)}[-l, l[$: $\Psi$ is interval-integrable
on $(-l)..l$, $n$-times differentiable on $[-l, l[$, and for every $0 \le k \le n$ and
$x \in [-l, l[$, the $k$-th derivatives of the Fourier partial sums of $\Psi$ converge to
`iteratedDerivWithin k Ψ (Set.Ico (-l) l) x`. -/
def MemFourierDiff (l : ℝ) (n : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  IntervalIntegrable Ψ MeasureTheory.volume (-l) l ∧
    IsIteratedDifferentiableOn n Ψ (Set.Ico (-l) l) ∧
    ∀ k ≤ n, ∀ x ∈ Set.Ico (-l) l,
      Filter.Tendsto
        (fun N ↦ iteratedDeriv k
          (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
            (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N) x)
        Filter.atTop (𝓝 (iteratedDerivWithin k Ψ (Set.Ico (-l) l) x))

/-- Definitional unfolding of `MemFourierDiff`. -/
theorem memFourierDiff_def (l : ℝ) (n : ℕ) (Ψ : ℝ → ℝ) :
    MemFourierDiff l n Ψ =
      (IntervalIntegrable Ψ MeasureTheory.volume (-l) l ∧
        IsIteratedDifferentiableOn n Ψ (Set.Ico (-l) l) ∧
        ∀ k ≤ n, ∀ x ∈ Set.Ico (-l) l,
          Filter.Tendsto
            (fun N ↦ iteratedDeriv k
              (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
                (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N) x)
            Filter.atTop (𝓝 (iteratedDerivWithin k Ψ (Set.Ico (-l) l) x))) := by rfl

/-- Equivalence unfolding `MemFourierDiff l n Ψ`. -/
@[simp, grind =]
theorem memFourierDiff_iff {l : ℝ} {n : ℕ} {Ψ : ℝ → ℝ} :
    MemFourierDiff l n Ψ ↔
      IntervalIntegrable Ψ MeasureTheory.volume (-l) l ∧
        IsIteratedDifferentiableOn n Ψ (Set.Ico (-l) l) ∧
        ∀ k ≤ n, ∀ x ∈ Set.Ico (-l) l,
          Filter.Tendsto
            (fun N ↦ iteratedDeriv k
              (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
                (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N) x)
            Filter.atTop (𝓝 (iteratedDerivWithin k Ψ (Set.Ico (-l) l) x)) := by rfl

/-- Interval-integrability projection from `MemFourierDiff`. -/
theorem MemFourierDiff.intervalIntegrable {l : ℝ} {n : ℕ} {Ψ : ℝ → ℝ}
    (h : MemFourierDiff l n Ψ) :
    IntervalIntegrable Ψ MeasureTheory.volume (-l) l := by exact h.1

/-- Iterated differentiability on $[-l, l[$ extracted from `MemFourierDiff`. -/
theorem MemFourierDiff.isIteratedDifferentiableOn {l : ℝ} {n : ℕ} {Ψ : ℝ → ℝ}
    (h : MemFourierDiff l n Ψ) :
    IsIteratedDifferentiableOn n Ψ (Set.Ico (-l) l) := by exact h.2.1

/-- Pointwise convergence of $k$-th derivatives of the Fourier partial sums for $\Psi \in
FD^{(n)}[-l, l[$. -/
theorem MemFourierDiff.tendsto_iteratedDeriv {l : ℝ} {n : ℕ} {Ψ : ℝ → ℝ}
    (h : MemFourierDiff l n Ψ) {k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (-l) l) :
    Filter.Tendsto
      (fun N ↦ iteratedDeriv k
        (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
          (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N) x)
      Filter.atTop (𝓝 (iteratedDerivWithin k Ψ (Set.Ico (-l) l) x)) := by exact h.2.2 k hk x hx

/-- Monotonicity of `MemFourierDiff` in the differentiation order $n_1 \le n_2$. -/
theorem MemFourierDiff.mono {l : ℝ} {n₁ n₂ : ℕ} {Ψ : ℝ → ℝ} (hle : n₁ ≤ n₂)
    (h : MemFourierDiff l n₂ Ψ) : MemFourierDiff l n₁ Ψ :=
  ⟨h.intervalIntegrable, h.isIteratedDifferentiableOn.mono_order hle,
    fun _ hk _ hx ↦ h.tendsto_iteratedDeriv (hk.trans hle) hx⟩

private lemma integral_mul_congr_of_eqOn_Ico {l : ℝ} (hl : 0 < l) {Ψ₁ Ψ₂ : ℝ → ℝ}
    (heq : Set.EqOn Ψ₁ Ψ₂ (Set.Ico (-l) l)) (m : ℝ → ℝ) :
    (∫ x in (-l)..l, Ψ₁ x * m x) = ∫ x in (-l)..l, Ψ₂ x * m x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le (neg_lt_self hl).le]
  filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x (hxne : x ≠ l) hxIoc
  rw [heq ⟨hxIoc.1.le, lt_of_le_of_ne hxIoc.2 hxne⟩]

private lemma memFourierDiff_of_eqOn {l : ℝ} (hl : 0 < l) {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (heq : Set.EqOn Ψ₁ Ψ₂ (Set.Ico (-l) l)) (h₁ : MemFourierDiff l n Ψ₁) :
    MemFourierDiff l n Ψ₂ := by
  have huIoo : Set.EqOn Ψ₁ Ψ₂ (Set.uIoo (-l) l) := by
    rw [Set.uIoo_of_le (neg_lt_self hl).le]; exact heq.mono Set.Ioo_subset_Ico_self
  have hcos : Fourier.fourierCosCoeff l Ψ₁ = Fourier.fourierCosCoeff l Ψ₂ := by
    ext k
    rw [Fourier.fourierCosCoeff_def, Fourier.fourierCosCoeff_def,
      integral_mul_congr_of_eqOn_Ico hl heq]
  have hsin : Fourier.fourierSinCoeff l Ψ₁ = Fourier.fourierSinCoeff l Ψ₂ := by
    ext k
    rw [Fourier.fourierSinCoeff_def, Fourier.fourierSinCoeff_def,
      integral_mul_congr_of_eqOn_Ico hl heq]
  refine ⟨(intervalIntegrable_congr_uIoo huIoo).mp h₁.intervalIntegrable,
    h₁.isIteratedDifferentiableOn.congr heq, fun k hk x hx ↦ ?_⟩
  rw [← hcos, ← hsin, ← iteratedDerivWithin_congr heq hx]
  exact h₁.tendsto_iteratedDeriv hk hx

/-- For $0 < l$, `MemFourierDiff l n` depends only on the values of $\Psi$ on $[-l, l[$. -/
theorem memFourierDiff_congr {l : ℝ} (hl : 0 < l) {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (heq : Set.EqOn Ψ₁ Ψ₂ (Set.Ico (-l) l)) :
    MemFourierDiff l n Ψ₁ ↔ MemFourierDiff l n Ψ₂ :=
  ⟨memFourierDiff_of_eqOn hl heq, memFourierDiff_of_eqOn hl heq.symm⟩

private lemma integral_add_mul_mode {l : ℝ} {Ψ₁ Ψ₂ m : ℝ → ℝ}
    (h₁ : IntervalIntegrable Ψ₁ volume (-l) l) (h₂ : IntervalIntegrable Ψ₂ volume (-l) l)
    (hm : Continuous m) :
    (1 / l) * (∫ x in (-l)..l, (Ψ₁ + Ψ₂) x * m x) =
      (1 / l) * (∫ x in (-l)..l, Ψ₁ x * m x) + (1 / l) * (∫ x in (-l)..l, Ψ₂ x * m x) := by
  have hm' : ContinuousOn m (Set.uIcc (-l) l) := hm.continuousOn
  rw [show (fun x ↦ (Ψ₁ + Ψ₂) x * m x) = fun x ↦ Ψ₁ x * m x + Ψ₂ x * m x from
    funext fun x ↦ add_mul (Ψ₁ x) (Ψ₂ x) (m x),
    intervalIntegral.integral_add (h₁.mul_continuousOn hm') (h₂.mul_continuousOn hm'), mul_add]

private lemma fourierCosCoeff_add {l : ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable Ψ₁ volume (-l) l) (h₂ : IntervalIntegrable Ψ₂ volume (-l) l)
    (k : ℕ) :
    Fourier.fourierCosCoeff l (Ψ₁ + Ψ₂) k =
      Fourier.fourierCosCoeff l Ψ₁ k + Fourier.fourierCosCoeff l Ψ₂ k := by
  simpa only [Fourier.fourierCosCoeff_def] using
    integral_add_mul_mode h₁ h₂
      (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (k * Real.pi * x / l))

private lemma fourierSinCoeff_add {l : ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (h₁ : IntervalIntegrable Ψ₁ volume (-l) l) (h₂ : IntervalIntegrable Ψ₂ volume (-l) l)
    (k : ℕ) :
    Fourier.fourierSinCoeff l (Ψ₁ + Ψ₂) k =
      Fourier.fourierSinCoeff l Ψ₁ k + Fourier.fourierSinCoeff l Ψ₂ k := by
  simpa only [Fourier.fourierSinCoeff_def] using
    integral_add_mul_mode h₁ h₂
      (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (k * Real.pi * x / l))

private lemma fourierCosCoeff_smul (l c : ℝ) (Ψ : ℝ → ℝ) (k : ℕ) :
    Fourier.fourierCosCoeff l (c • Ψ) k = c * Fourier.fourierCosCoeff l Ψ k := by
  rw [Fourier.fourierCosCoeff_def, Fourier.fourierCosCoeff_def,
    show (fun x ↦ (c • Ψ) x * Real.cos (k * Real.pi * x / l)) =
      fun x ↦ c * (Ψ x * Real.cos (k * Real.pi * x / l)) from funext fun _ ↦ by simp [mul_assoc],
    intervalIntegral.integral_const_mul]
  ring

private lemma fourierSinCoeff_smul (l c : ℝ) (Ψ : ℝ → ℝ) (k : ℕ) :
    Fourier.fourierSinCoeff l (c • Ψ) k = c * Fourier.fourierSinCoeff l Ψ k := by
  rw [Fourier.fourierSinCoeff_def, Fourier.fourierSinCoeff_def,
    show (fun x ↦ (c • Ψ) x * Real.sin (k * Real.pi * x / l)) =
      fun x ↦ c * (Ψ x * Real.sin (k * Real.pi * x / l)) from funext fun _ ↦ by simp [mul_assoc],
    intervalIntegral.integral_const_mul]
  ring

/-- The zero function belongs to $FD^{(n)}[-l, l[$ for every $l \in \mathbb{R}$ and $n \in
\mathbb{N}$. -/
theorem memFourierDiff_zero (l : ℝ) (n : ℕ) : MemFourierDiff l n 0 := by
  refine ⟨intervalIntegrable_const, isIteratedDifferentiableOn_const n 0 _, fun k _ x _ ↦ ?_⟩
  have hc : Fourier.fourierCosCoeff l (0 : ℝ → ℝ) = fun _ ↦ 0 := by
    ext j; simp [Fourier.fourierCosCoeff_def]
  have hs : Fourier.fourierSinCoeff l (0 : ℝ → ℝ) = fun _ ↦ 0 := by
    ext j; simp [Fourier.fourierSinCoeff_def]
  have hps : ∀ N : ℕ,
      Fourier.trigPartialSum l (Fourier.fourierCosCoeff l (0 : ℝ → ℝ) 0)
        (Fourier.fourierCosCoeff l (0 : ℝ → ℝ))
        (Fourier.fourierSinCoeff l (0 : ℝ → ℝ)) N = fun _ ↦ 0 := fun N ↦ by
    ext y; rw [hc, hs, Fourier.trigPartialSum_def]; simp
  have hw : iteratedDerivWithin k (0 : ℝ → ℝ) (Set.Ico (-l) l) x = 0 := by simp
  simp_rw [hps, iteratedDeriv_fun_const_zero, hw]
  exact tendsto_const_nhds

/-- Closure of `MemFourierDiff l n` under addition. -/
theorem MemFourierDiff.add {l : ℝ} {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (h₁ : MemFourierDiff l n Ψ₁) (h₂ : MemFourierDiff l n Ψ₂) :
    MemFourierDiff l n (Ψ₁ + Ψ₂) := by
  refine ⟨h₁.intervalIntegrable.add h₂.intervalIntegrable,
    h₁.isIteratedDifferentiableOn.add h₂.isIteratedDifferentiableOn, fun k hk x hx ↦ ?_⟩
  have hcos := funext (fourierCosCoeff_add h₁.intervalIntegrable h₂.intervalIntegrable)
  have hsin := funext (fourierSinCoeff_add h₁.intervalIntegrable h₂.intervalIntegrable)
  have hps : ∀ N : ℕ,
      iteratedDeriv k
        (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l (Ψ₁ + Ψ₂) 0)
          (Fourier.fourierCosCoeff l (Ψ₁ + Ψ₂)) (Fourier.fourierSinCoeff l (Ψ₁ + Ψ₂)) N) x =
      iteratedDeriv k
        (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ₁ 0)
          (Fourier.fourierCosCoeff l Ψ₁) (Fourier.fourierSinCoeff l Ψ₁) N) x +
      iteratedDeriv k
        (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ₂ 0)
          (Fourier.fourierCosCoeff l Ψ₂) (Fourier.fourierSinCoeff l Ψ₂) N) x := fun N ↦ by
    have hfun : Fourier.trigPartialSum l (Fourier.fourierCosCoeff l (Ψ₁ + Ψ₂) 0)
        (Fourier.fourierCosCoeff l (Ψ₁ + Ψ₂)) (Fourier.fourierSinCoeff l (Ψ₁ + Ψ₂)) N =
      fun y ↦
        Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ₁ 0)
          (Fourier.fourierCosCoeff l Ψ₁) (Fourier.fourierSinCoeff l Ψ₁) N y +
        Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ₂ 0)
          (Fourier.fourierCosCoeff l Ψ₂) (Fourier.fourierSinCoeff l Ψ₂) N y := by
      ext y; rw [hcos, hsin]; exact Fourier.trigPartialSum_add l _ _ _ _ _ _ N y
    rw [hfun]
    exact iteratedDeriv_fun_add
      ((Fourier.contDiff_trigPartialSum l _ _ _ N).contDiffAt.of_le (by simp))
      ((Fourier.contDiff_trigPartialSum l _ _ _ N).contDiffAt.of_le (by simp))
  simp_rw [hps]
  have hw := iteratedDerivWithin_add_of_isIteratedDifferentiableOn
    h₁.isIteratedDifferentiableOn h₂.isIteratedDifferentiableOn hk hx
  change Filter.Tendsto _ Filter.atTop
    (𝓝 (iteratedDerivWithin k (fun y ↦ Ψ₁ y + Ψ₂ y) (Set.Ico (-l) l) x))
  rw [hw]
  exact (h₁.tendsto_iteratedDeriv hk hx).add (h₂.tendsto_iteratedDeriv hk hx)

/-- Closure of `MemFourierDiff l n` under real scalar multiplication. -/
theorem MemFourierDiff.const_smul {l : ℝ} {n : ℕ} (c : ℝ) {Ψ : ℝ → ℝ}
    (h : MemFourierDiff l n Ψ) : MemFourierDiff l n (c • Ψ) := by
  refine ⟨h.intervalIntegrable.smul c, h.isIteratedDifferentiableOn.const_smul c,
    fun k hk x hx ↦ ?_⟩
  have hcos := funext (fourierCosCoeff_smul l c Ψ)
  have hsin := funext (fourierSinCoeff_smul l c Ψ)
  have hps : ∀ N : ℕ,
      iteratedDeriv k
        (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l (c • Ψ) 0)
          (Fourier.fourierCosCoeff l (c • Ψ)) (Fourier.fourierSinCoeff l (c • Ψ)) N) x =
      c * iteratedDeriv k
        (Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
          (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N) x := fun N ↦ by
    have hfun : Fourier.trigPartialSum l (Fourier.fourierCosCoeff l (c • Ψ) 0)
        (Fourier.fourierCosCoeff l (c • Ψ)) (Fourier.fourierSinCoeff l (c • Ψ)) N =
      fun y ↦ c * Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
        (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N y := by
      ext y; rw [hcos, hsin]; exact Fourier.trigPartialSum_smul l c _ _ _ N y
    rw [hfun, iteratedDeriv_const_mul_field]
  simp_rw [hps]
  have hw := iteratedDerivWithin_const_mul_of_isIteratedDifferentiableOn c
    h.isIteratedDifferentiableOn hk hx
  change Filter.Tendsto _ Filter.atTop
    (𝓝 (iteratedDerivWithin k (fun y ↦ c * Ψ y) (Set.Ico (-l) l) x))
  rw [hw]
  exact (h.tendsto_iteratedDeriv hk hx).const_mul c

/-- Closure of `MemFourierDiff l n` under left multiplication by a real constant. -/
theorem MemFourierDiff.const_mul {l : ℝ} {n : ℕ} (c : ℝ) {Ψ : ℝ → ℝ}
    (h : MemFourierDiff l n Ψ) : MemFourierDiff l n (fun x ↦ c * Ψ x) :=
  h.const_smul c

/-- Closure of `MemFourierDiff l n` under negation. -/
theorem MemFourierDiff.neg {l : ℝ} {n : ℕ} {Ψ : ℝ → ℝ}
    (h : MemFourierDiff l n Ψ) : MemFourierDiff l n (-Ψ) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)

/-- Closure of `MemFourierDiff l n` under subtraction. -/
theorem MemFourierDiff.sub {l : ℝ} {n : ℕ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (h₁ : MemFourierDiff l n Ψ₁) (h₂ : MemFourierDiff l n Ψ₂) :
    MemFourierDiff l n (Ψ₁ - Ψ₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Real vector subspace $FD^{(n)}[-l, l[ \subseteq (\mathbb{R} \to \mathbb{R})$ of
Fourier-differentiable functions of order $n$. -/
noncomputable def fourierDiffSubmodule (l : ℝ) (n : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {Ψ | MemFourierDiff l n Ψ}
  zero_mem' := memFourierDiff_zero l n
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.const_smul c

/-- Membership in `fourierDiffSubmodule l n` is equivalent to `MemFourierDiff l n`. -/
@[simp, grind =]
theorem mem_fourierDiffSubmodule_iff {l : ℝ} {n : ℕ} {Ψ : ℝ → ℝ} :
    Ψ ∈ fourierDiffSubmodule l n ↔ MemFourierDiff l n Ψ := by rfl

/-- Every finite trigonometric partial sum `Fourier.trigPartialSum l c₀ c d M` belongs to
$FD^{(n)}[-l, l[$ for all $0 < l$ and $n \in \mathbb{N}$. -/
theorem memFourierDiff_trigPartialSum {l : ℝ} (hl : 0 < l) (c₀ : ℝ) (c d : ℕ → ℝ) (M n : ℕ) :
    MemFourierDiff l n (Fourier.trigPartialSum l c₀ c d M) := by
  let P := Fourier.trigPartialSum l c₀ c d M
  have hcd : ContDiff ℝ ∞ P := Fourier.contDiff_trigPartialSum l c₀ c d M
  refine ⟨hcd.continuous.intervalIntegrable (-l) l,
    IsIteratedDifferentiableOn.of_contDiff (uniqueDiffOn_Ico (-l) l) (hcd.of_le (by simp)),
    fun k _ x hx ↦ ?_⟩
  have hps_eq : ∀ N : ℕ, M ≤ N →
      Fourier.trigPartialSum l (Fourier.fourierCosCoeff l P 0)
        (Fourier.fourierCosCoeff l P) (Fourier.fourierSinCoeff l P) N = P := fun N hMN ↦ by
    ext y
    rw [Fourier.trigPartialSum_def, Fourier.fourierCosCoeff_trigPartialSum_zero hl]
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by simp only [Finset.mem_Icc] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead :
        (∑ j ∈ Finset.Icc 1 M,
          (Fourier.fourierCosCoeff l P j * Real.cos (j * Real.pi * y / l) +
            Fourier.fourierSinCoeff l P j * Real.sin (j * Real.pi * y / l))) =
        ∑ j ∈ Finset.Icc 1 M,
          (c j * Real.cos (j * Real.pi * y / l) + d j * Real.sin (j * Real.pi * y / l)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
        rw [Fourier.fourierCosCoeff_trigPartialSum hl c₀ c d hj1 hjM,
          Fourier.fourierSinCoeff_trigPartialSum hl c₀ c d hj1 hjM]
    have htail :
        (∑ j ∈ Finset.Icc (M + 1) N,
          (Fourier.fourierCosCoeff l P j * Real.cos (j * Real.pi * y / l) +
            Fourier.fourierSinCoeff l P j * Real.sin (j * Real.pi * y / l))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjgt : M < j := (Finset.mem_Icc.mp hj).1
        rw [Fourier.fourierCosCoeff_trigPartialSum_of_gt hl c₀ c d hjgt,
          Fourier.fourierSinCoeff_trigPartialSum_of_gt hl c₀ c d hjgt]; simp
    rw [hhead, htail, add_zero, ← Fourier.trigPartialSum_def]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico (-l) l)
    (hcd.contDiffAt.of_le (by simp)) hx]
  exact tendsto_atTop_of_eventually_const (i₀ := M) fun N hMN ↦ by rw [hps_eq N hMN]

/-- Every constant function belongs to $FD^{(n)}[-l, l[$ for all $0 < l$ and $n \in \mathbb{N}$. -/
theorem memFourierDiff_const {l : ℝ} (hl : 0 < l) (n : ℕ) (c : ℝ) :
    MemFourierDiff l n (fun _ ↦ c) := by
  have h0 := memFourierDiff_trigPartialSum hl (2 * c) (fun _ ↦ 0) (fun _ ↦ 0) 0 n
  rwa [show Fourier.trigPartialSum l (2 * c) (fun _ ↦ 0) (fun _ ↦ 0) 0 = fun _ ↦ c from
    funext fun x ↦ by rw [Fourier.trigPartialSum_zero]; ring] at h0

private lemma summable_pow_mul_of_le {l : ℝ} (hl : 0 < l) {c d : ℕ → ℝ} {k n : ℕ}
    (hk : k ≤ n) (hsum0 : Summable (fun j : ℕ ↦ |c (j + 1)| + |d (j + 1)|))
    (hsumn : Summable (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℝ) * Real.pi / l) ^ n * (|c (j + 1)| + |d (j + 1)|))) :
    Summable (fun j : ℕ ↦
      (((j + 1 : ℕ) : ℝ) * Real.pi / l) ^ k * (|c (j + 1)| + |d (j + 1)|)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hsum0.add hsumn)
  · exact mul_nonneg (pow_nonneg (by positivity) k) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · set w : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / l
    set a : ℝ := |c (j + 1)| + |d (j + 1)|
    have hw0 : 0 ≤ w := by dsimp [w]; positivity
    have hpow : w ^ k ≤ 1 + w ^ n := by
      rcases le_or_gt w 1 with hle1 | hgt1
      · exact (pow_le_one₀ hw0 hle1).trans (le_add_of_nonneg_right (pow_nonneg hw0 n))
      · exact (pow_le_pow_right₀ hgt1.le hk).trans (le_add_of_nonneg_left zero_le_one)
    calc w ^ k * a ≤ (1 + w ^ n) * a :=
          mul_le_mul_of_nonneg_right hpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = a + w ^ n * a := by ring

private lemma hasDerivAt_trigPartialSum (l c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (Fourier.trigPartialSum l c₀ c d N)
      (Fourier.trigPartialSum l 0
        (fun k ↦ ((k : ℝ) * Real.pi / l) * d k)
        (fun k ↦ -((k : ℝ) * Real.pi / l) * c k) N x) x := by
  have hfun : Fourier.trigPartialSum l c₀ c d N =
      fun t ↦ c₀ / 2 + ∑ k ∈ Finset.Icc 1 N,
        (c k * Real.cos (((k : ℝ) * Real.pi / l) * t) +
          d k * Real.sin (((k : ℝ) * Real.pi / l) * t)) := by
    ext t; rw [Fourier.trigPartialSum_def]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring_nf
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      HasDerivAt
        (fun t : ℝ ↦ c k * Real.cos (((k : ℝ) * Real.pi / l) * t) +
          d k * Real.sin (((k : ℝ) * Real.pi / l) * t))
        ((((k : ℝ) * Real.pi / l) * d k) * Real.cos ((k : ℝ) * Real.pi * x / l) +
          (-((k : ℝ) * Real.pi / l) * c k) * Real.sin ((k : ℝ) * Real.pi * x / l)) x := by
    intro k _
    set w : ℝ := (k : ℝ) * Real.pi / l
    have hcos := ((Real.hasDerivAt_cos (w * x)).comp x ((hasDerivAt_id x).const_mul w)).const_mul
      (c k)
    have hsin := ((Real.hasDerivAt_sin (w * x)).comp x ((hasDerivAt_id x).const_mul w)).const_mul
      (d k)
    refine (hcos.add hsin).congr_deriv ?_
    rw [show w * x = (k : ℝ) * Real.pi * x / l from by dsimp [w]; ring]
    ring
  rw [hfun, Fourier.trigPartialSum_def]
  simpa only [zero_div] using
    (hasDerivAt_const x (c₀ / 2)).fun_add (HasDerivAt.fun_sum hterm)

private lemma contDiff_and_tendstoUniformly_trigSeries_aux {l : ℝ} (hl : 0 < l) :
    ∀ (n : ℕ) (c₀ : ℝ) {c d : ℕ → ℝ},
      Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) →
      Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ n * (|c (k + 1)| + |d (k + 1)|)) →
      ContDiff ℝ n (Fourier.trigSeries l c₀ c d) ∧
        ∀ k ≤ n, TendstoUniformly
          (fun N x ↦ iteratedDeriv k (Fourier.trigPartialSum l c₀ c d N) x)
          (iteratedDeriv k (Fourier.trigSeries l c₀ c d)) Filter.atTop
  | 0, c₀, _, _, hsum0, _ => by
      refine ⟨contDiff_zero.mpr (Fourier.continuous_trigSeries_of_summable l c₀ hsum0),
        fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      simpa only [iteratedDeriv_zero] using
        Fourier.tendstoUniformly_trigPartialSum_of_summable l c₀ hsum0
  | n + 1, c₀, c, d, hsum0, hsumn1 => by
      let c' : ℕ → ℝ := fun k ↦ ((k : ℝ) * Real.pi / l) * d k
      let d' : ℕ → ℝ := fun k ↦ -((k : ℝ) * Real.pi / l) * c k
      have hnorm' : ∀ j : ℕ, |c' (j + 1)| + |d' (j + 1)| =
          (((j + 1 : ℕ) : ℝ) * Real.pi / l) * (|c (j + 1)| + |d (j + 1)|) := fun j ↦ by
        set w : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / l
        have hw0 : 0 ≤ w := by dsimp [w]; positivity
        change |w * d (j + 1)| + |-w * c (j + 1)| = w * (|c (j + 1)| + |d (j + 1)|)
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hw0]; ring
      have hsum1 : Summable (fun j : ℕ ↦ |c' (j + 1)| + |d' (j + 1)|) := by
        simp_rw [hnorm']
        simpa only [pow_one] using summable_pow_mul_of_le hl (Nat.le_add_left 1 n) hsum0 hsumn1
      have hsumn' : Summable (fun j : ℕ ↦
          (((j + 1 : ℕ) : ℝ) * Real.pi / l) ^ n * (|c' (j + 1)| + |d' (j + 1)|)) := by
        rwa [show (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) * Real.pi / l) ^ n *
            (|c' (j + 1)| + |d' (j + 1)|)) =
          fun j ↦ (((j + 1 : ℕ) : ℝ) * Real.pi / l) ^ (n + 1) * (|c (j + 1)| + |d (j + 1)|) from
          funext fun j ↦ by rw [hnorm', pow_succ]; ring]
      obtain ⟨hcd', hunif'⟩ := contDiff_and_tendstoUniformly_trigSeries_aux hl n 0 hsum1 hsumn'
      have hu0 := Fourier.tendstoUniformly_trigPartialSum_of_summable l c₀ hsum0
      have hu1 := Fourier.tendstoUniformly_trigPartialSum_of_summable l 0 hsum1
      have hderiv_series : ∀ x : ℝ,
          HasDerivAt (Fourier.trigSeries l c₀ c d) (Fourier.trigSeries l 0 c' d' x) x :=
        fun x ↦ hasDerivAt_of_tendstoUniformly hu1
          (Eventually.of_forall fun N y ↦ hasDerivAt_trigPartialSum l c₀ c d N y)
          (fun y ↦ hu0.tendsto_at y) x
      have hderiv_eq : deriv (Fourier.trigSeries l c₀ c d) = Fourier.trigSeries l 0 c' d' :=
        funext fun x ↦ (hderiv_series x).deriv
      have hcd_succ : ContDiff ℝ (n + 1 : ℕ) (Fourier.trigSeries l c₀ c d) := by
        rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
        exact ⟨fun x ↦ (hderiv_series x).differentiableAt, fun hana ↦ by simp at hana,
          hderiv_eq ▸ hcd'⟩
      refine ⟨hcd_succ, fun k hk ↦ ?_⟩
      cases k with
      | zero => simpa only [iteratedDeriv_zero] using hu0
      | succ m =>
        have hfn_N : (fun N x ↦ iteratedDeriv (m + 1) (Fourier.trigPartialSum l c₀ c d N) x) =
            fun N x ↦ iteratedDeriv m (Fourier.trigPartialSum l 0 c' d' N) x := by
          ext N x
          rw [iteratedDeriv_succ',
            show deriv (Fourier.trigPartialSum l c₀ c d N) = Fourier.trigPartialSum l 0 c' d' N from
              funext fun y ↦ (hasDerivAt_trigPartialSum l c₀ c d N y).deriv]
        rw [hfn_N, iteratedDeriv_succ', hderiv_eq]
        exact hunif' m (Nat.le_of_succ_le_succ hk)

/-- Weighted-$\ell^1$ regularity of trigonometric series: if $0 < l$,
$\sum_{k=0}^{\infty} (|c_{k+1}| + |d_{k+1}|) < \infty$, and
$\sum_{k=0}^{\infty} (\frac{(k + 1)\pi}{l})^n (|c_{k+1}| + |d_{k+1}|) < \infty$, then
`Fourier.trigSeries l c₀ c d` is $C^n$ on $\mathbb{R}$, belongs to $FD^{(n)}[-l, l[$, and its
partial sums converge term-by-term in $k$-th derivatives at every $x \in \mathbb{R}$ for all
$k \le n$. -/
theorem contDiff_and_memFourierDiff_trigSeries {l : ℝ} (hl : 0 < l) (c₀ : ℝ)
    {c d : ℕ → ℝ} {n : ℕ}
    (hsum0 : Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|))
    (hsumn : Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) * Real.pi / l) ^ n * (|c (k + 1)| + |d (k + 1)|))) :
    ContDiff ℝ n (Fourier.trigSeries l c₀ c d) ∧
      MemFourierDiff l n (Fourier.trigSeries l c₀ c d) ∧
      ∀ k ≤ n, ∀ x : ℝ,
        Filter.Tendsto
          (fun N ↦ iteratedDeriv k (Fourier.trigPartialSum l c₀ c d N) x)
          Filter.atTop (𝓝 (iteratedDeriv k (Fourier.trigSeries l c₀ c d) x)) := by
  obtain ⟨hcd, hunif⟩ := contDiff_and_tendstoUniformly_trigSeries_aux hl n c₀ hsum0 hsumn
  set Ψ := Fourier.trigSeries l c₀ c d
  have hpt : ∀ k ≤ n, ∀ x : ℝ,
      Filter.Tendsto (fun N ↦ iteratedDeriv k (Fourier.trigPartialSum l c₀ c d N) x)
        Filter.atTop (𝓝 (iteratedDeriv k Ψ x)) :=
    fun k hk x ↦ (hunif k hk).tendsto_at x
  refine ⟨hcd, ⟨hcd.continuous.intervalIntegrable (-l) l,
    IsIteratedDifferentiableOn.of_contDiff (uniqueDiffOn_Ico (-l) l) hcd, fun k hk x hx ↦ ?_⟩,
    hpt⟩
  have hps_eq : ∀ N : ℕ,
      Fourier.trigPartialSum l (Fourier.fourierCosCoeff l Ψ 0)
        (Fourier.fourierCosCoeff l Ψ) (Fourier.fourierSinCoeff l Ψ) N =
      Fourier.trigPartialSum l c₀ c d N := fun N ↦ by
    ext y
    rw [Fourier.trigPartialSum_eq_sum_range, Fourier.trigPartialSum_eq_sum_range,
      Fourier.fourierCosCoeff_trigSeries_zero hl c₀ hsum0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fourier.fourierCosCoeff_trigSeries_succ hl c₀ hsum0 j,
      Fourier.fourierSinCoeff_trigSeries_succ hl c₀ hsum0 j]
  simp_rw [hps_eq]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico (-l) l)
    ((hcd.of_le (Nat.cast_le.mpr hk)).contDiffAt) hx]
  exact hpt k hk x

/-! ### 3. Fourier sequence `\ell^1` predicate -/

/-- Summability predicate for the real Fourier coefficient sequence
$(\frac{c_0}{2}, c_1, d_1, c_2, d_2, \dots) \in \ell^1$. -/
def IsFourierSeqInL1 (c₀ : ℝ) (c d : ℕ → ℝ) : Prop :=
  Summable (fun k : ℕ ↦ if k = 0 then |c₀ / 2| else |c k| + |d k|)

/-- Definitional unfolding of `IsFourierSeqInL1`. -/
theorem isFourierSeqInL1_def (c₀ : ℝ) (c d : ℕ → ℝ) :
    IsFourierSeqInL1 c₀ c d =
      Summable (fun k : ℕ ↦ if k = 0 then |c₀ / 2| else |c k| + |d k|) := by rfl

/-- Equivalence between `IsFourierSeqInL1 c₀ c d` and tail summability of $|c_{k+1}| + |d_{k+1}|$.
-/
@[simp, grind =]
theorem isFourierSeqInL1_iff (c₀ : ℝ) (c d : ℕ → ℝ) :
    IsFourierSeqInL1 c₀ c d ↔ Summable (fun k : ℕ ↦ |c (k + 1)| + |d (k + 1)|) := by
  rw [isFourierSeqInL1_def]
  exact (summable_nat_add_iff (f := fun k : ℕ ↦ if k = 0 then |c₀ / 2| else |c k| + |d k|) 1).symm

/-! ### 4. Piecewise `FD^{(n)}` spaces across partitions -/

/-- Piecewise Fourier-differentiable space $FD^{(n)}([-l, l[ \setminus G)$ associated to a finite
partition `P` of $[-l, l[$: functions $g$ represented on $[-l, l[$ as $\sum_i \mathbf{1}_{I_i}
g_i$ with each branch $g_i \in FD^{(n)}[-l, l[$. -/
def MemPiecewiseFourierDiff {l : ℝ} {s : ℕ} (P : IntervalPartition l s) (n : ℕ)
    (g : ℝ → ℝ) : Prop :=
  ∃ branch : Fin s → ℝ → ℝ,
    (∀ i : Fin s, MemFourierDiff l n (branch i)) ∧
      ∀ x ∈ Set.Ico (-l) l, g x = ∑ i : Fin s, Set.indicator (P.subinterval i) (branch i) x

/-- Definitional unfolding of `MemPiecewiseFourierDiff`. -/
theorem memPiecewiseFourierDiff_def {l : ℝ} {s : ℕ} (P : IntervalPartition l s) (n : ℕ)
    (g : ℝ → ℝ) :
    MemPiecewiseFourierDiff P n g =
      ∃ branch : Fin s → ℝ → ℝ,
        (∀ i : Fin s, MemFourierDiff l n (branch i)) ∧
          ∀ x ∈ Set.Ico (-l) l,
            g x = ∑ i : Fin s, Set.indicator (P.subinterval i) (branch i) x := by rfl

/-- Equivalence unfolding `MemPiecewiseFourierDiff P n g`. -/
@[simp, grind =]
theorem memPiecewiseFourierDiff_iff {l : ℝ} {s : ℕ} {P : IntervalPartition l s} {n : ℕ}
    {g : ℝ → ℝ} :
    MemPiecewiseFourierDiff P n g ↔
      ∃ branch : Fin s → ℝ → ℝ,
        (∀ i : Fin s, MemFourierDiff l n (branch i)) ∧
          ∀ x ∈ Set.Ico (-l) l,
            g x = ∑ i : Fin s, Set.indicator (P.subinterval i) (branch i) x := by rfl

/-- Four-quarter piecewise space $FD^{(22)}([-\pi, \pi[ \setminus \{-\pi/2, 0, \pi/2\})$ consisting
of functions agreeing on $[-\pi, \pi[$ with a sum of indicators of four branches in
$FD^{(22)}[-\pi, \pi[$ across $[-\pi, -\pi/2[$, $[-\pi/2, 0[$, $[0, \pi/2[$, and $[\pi/2, \pi[$. -/
def MemPiQuarterFourierDiff22 (g : ℝ → ℝ) : Prop :=
  ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ,
    MemFourierDiff Real.pi 22 g₁ ∧
      MemFourierDiff Real.pi 22 g₂ ∧
      MemFourierDiff Real.pi 22 g₃ ∧
      MemFourierDiff Real.pi 22 g₄ ∧
      ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
        g x =
          Set.indicator (Set.Ico (-Real.pi) (-Real.pi / 2)) g₁ x +
            Set.indicator (Set.Ico (-Real.pi / 2) 0) g₂ x +
            Set.indicator (Set.Ico 0 (Real.pi / 2)) g₃ x +
            Set.indicator (Set.Ico (Real.pi / 2) Real.pi) g₄ x

/-- Definitional unfolding of `MemPiQuarterFourierDiff22`. -/
theorem memPiQuarterFourierDiff22_def (g : ℝ → ℝ) :
    MemPiQuarterFourierDiff22 g =
      ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ,
        MemFourierDiff Real.pi 22 g₁ ∧
          MemFourierDiff Real.pi 22 g₂ ∧
          MemFourierDiff Real.pi 22 g₃ ∧
          MemFourierDiff Real.pi 22 g₄ ∧
          ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
            g x =
              Set.indicator (Set.Ico (-Real.pi) (-Real.pi / 2)) g₁ x +
                Set.indicator (Set.Ico (-Real.pi / 2) 0) g₂ x +
                Set.indicator (Set.Ico 0 (Real.pi / 2)) g₃ x +
                Set.indicator (Set.Ico (Real.pi / 2) Real.pi) g₄ x := by rfl

/-- Equivalence unfolding `MemPiQuarterFourierDiff22 g`. -/
@[simp, grind =]
theorem memPiQuarterFourierDiff22_iff {g : ℝ → ℝ} :
    MemPiQuarterFourierDiff22 g ↔
      ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ,
        MemFourierDiff Real.pi 22 g₁ ∧
          MemFourierDiff Real.pi 22 g₂ ∧
          MemFourierDiff Real.pi 22 g₃ ∧
          MemFourierDiff Real.pi 22 g₄ ∧
          ∀ x ∈ Set.Ico (-Real.pi) Real.pi,
            g x =
              Set.indicator (Set.Ico (-Real.pi) (-Real.pi / 2)) g₁ x +
                Set.indicator (Set.Ico (-Real.pi / 2) 0) g₂ x +
                Set.indicator (Set.Ico 0 (Real.pi / 2)) g₃ x +
                Set.indicator (Set.Ico (Real.pi / 2) Real.pi) g₄ x := by rfl

/-- Equivalence between `MemPiQuarterFourierDiff22` and `MemPiecewiseFourierDiff piQuarterPartition
22`. -/
theorem memPiQuarterFourierDiff22_iff_memPiecewiseFourierDiff {g : ℝ → ℝ} :
    MemPiQuarterFourierDiff22 g ↔ MemPiecewiseFourierDiff piQuarterPartition 22 g := by
  constructor
  · rintro ⟨g₁, g₂, g₃, g₄, h₁, h₂, h₃, h₄, hsum⟩
    refine ⟨![g₁, g₂, g₃, g₄], fun i ↦ by fin_cases i <;> assumption, fun x hx ↦ ?_⟩
    rw [hsum x hx, Fin.sum_univ_four, piQuarterPartition_subinterval_zero,
      piQuarterPartition_subinterval_one, piQuarterPartition_subinterval_two,
      piQuarterPartition_subinterval_three]
    rfl
  · rintro ⟨branch, hbranch, hsum⟩
    refine ⟨branch 0, branch 1, branch 2, branch 3, hbranch 0, hbranch 1, hbranch 2, hbranch 3,
      fun x hx ↦ ?_⟩
    rw [hsum x hx, Fin.sum_univ_four, piQuarterPartition_subinterval_zero,
      piQuarterPartition_subinterval_one, piQuarterPartition_subinterval_two,
      piQuarterPartition_subinterval_three]

/-- Every global $FD^{(n)}[-l, l[$ function belongs to `MemPiecewiseFourierDiff P n` for any
partition `P` of $[-l, l[$. -/
theorem MemFourierDiff.memPiecewiseFourierDiff {l : ℝ} {s : ℕ} {n : ℕ} {g : ℝ → ℝ}
    (P : IntervalPartition l s) (hg : MemFourierDiff l n g) :
    MemPiecewiseFourierDiff P n g := by
  refine ⟨fun _ ↦ g, fun _ ↦ hg, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, _⟩ := P.existsUnique_mem_subinterval hx
  exact (P.sum_subinterval_indicator_of_mem (fun _ ↦ g) hi).symm

/-- Real vector subspace of piecewise $FD^{(n)}$ functions across a partition `P` of $[-l, l[$. -/
noncomputable def piecewiseFourierDiffSubmodule {l : ℝ} {s : ℕ} (P : IntervalPartition l s)
    (n : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | MemPiecewiseFourierDiff P n g}
  zero_mem' := (memFourierDiff_zero l n).memPiecewiseFourierDiff P
  add_mem' := by
    rintro g₁ g₂ ⟨b₁, hb₁, heq₁⟩ ⟨b₂, hb₂, heq₂⟩
    refine ⟨fun i ↦ b₁ i + b₂ i, fun i ↦ (hb₁ i).add (hb₂ i), fun x hx ↦ ?_⟩
    change g₁ x + g₂ x = _
    rw [heq₁ x hx, heq₂ x hx, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (congrFun (Set.indicator_add' _ _ _) x).symm
  smul_mem' := by
    rintro c g ⟨b, hb, heq⟩
    refine ⟨fun i ↦ c • b i, fun i ↦ (hb i).const_smul c, fun x hx ↦ ?_⟩
    change c * g x = _
    rw [heq x hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (Set.indicator_const_smul_apply (P.subinterval i) c (b i) x).symm

/-- Membership in `piecewiseFourierDiffSubmodule P n` is equivalent to
`MemPiecewiseFourierDiff P n`. -/
@[simp, grind =]
theorem mem_piecewiseFourierDiffSubmodule_iff {l : ℝ} {s : ℕ} {P : IntervalPartition l s}
    {n : ℕ} {g : ℝ → ℝ} :
    g ∈ piecewiseFourierDiffSubmodule P n ↔ MemPiecewiseFourierDiff P n g := by rfl

/-! ### 5. Differential operators, grid convergence, step counterexample, and ODE solutions -/

/-- Variable-coefficient linear differential operator of order $2m$ within a set $S$:
$\sum_{n=0}^{2m} A_n(x) \, \mathrm{iteratedDerivWithin}\,n\,\Psi\,S\,x$. -/
noncomputable def varDiffOpWithin (m : ℕ) (A : ℕ → ℝ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (2 * m + 1), A n x * iteratedDerivWithin n Ψ S x

/-- Definitional unfolding of `varDiffOpWithin`. -/
theorem varDiffOpWithin_def (m : ℕ) (A : ℕ → ℝ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    varDiffOpWithin m A S Ψ x =
      ∑ n ∈ Finset.range (2 * m + 1), A n x * iteratedDerivWithin n Ψ S x := by rfl

/-- Variable-coefficient linear differential operator of order $2m$ on $\mathbb{R}$:
$\sum_{n=0}^{2m} A_n(x) \, \Psi^{(n)}(x)$. -/
noncomputable def varDiffOp (m : ℕ) (A : ℕ → ℝ → ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (2 * m + 1), A n x * iteratedDeriv n Ψ x

/-- Definitional unfolding of `varDiffOp`. -/
theorem varDiffOp_def (m : ℕ) (A : ℕ → ℝ → ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    varDiffOp m A Ψ x = ∑ n ∈ Finset.range (2 * m + 1), A n x * iteratedDeriv n Ψ x := by rfl

/-- Constant-coefficient linear differential operator of order $2m$ within a set $S$. -/
noncomputable def constDiffOpWithin (m : ℕ) (A : ℕ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  varDiffOpWithin m (fun n _ ↦ A n) S Ψ x

/-- Definitional unfolding of `constDiffOpWithin`. -/
theorem constDiffOpWithin_def (m : ℕ) (A : ℕ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    constDiffOpWithin m A S Ψ x = varDiffOpWithin m (fun n _ ↦ A n) S Ψ x := by rfl

/-- Explicit finite-sum expansion of `constDiffOpWithin`. -/
theorem constDiffOpWithin_eq_sum (m : ℕ) (A : ℕ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    constDiffOpWithin m A S Ψ x =
      ∑ n ∈ Finset.range (2 * m + 1), A n * iteratedDerivWithin n Ψ S x := by rfl

/-- Constant-coefficient linear differential operator of order $2m$ on $\mathbb{R}$. -/
noncomputable def constDiffOp (m : ℕ) (A : ℕ → ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  varDiffOp m (fun n _ ↦ A n) Ψ x

/-- Definitional unfolding of `constDiffOp`. -/
theorem constDiffOp_def (m : ℕ) (A : ℕ → ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    constDiffOp m A Ψ x = varDiffOp m (fun n _ ↦ A n) Ψ x := by rfl

/-- Explicit finite-sum expansion of `constDiffOp`. -/
theorem constDiffOp_eq_sum (m : ℕ) (A : ℕ → ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    constDiffOp m A Ψ x = ∑ n ∈ Finset.range (2 * m + 1), A n * iteratedDeriv n Ψ x := by rfl

/-- Uniform-midpoint $S$-grid approximation $L_S(\Psi)(x)$ of the variable-coefficient differential
operator on $[-l, l[$. -/
noncomputable def gridApproxDiffOp (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (S : ℕ) (Ψ : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  ∑ s ∈ Finset.range S,
    Set.indicator (uniformSubinterval l S s)
      (fun y ↦ ∑ n ∈ Finset.range (2 * m + 1),
        A n (uniformMidpoint l S s) * iteratedDerivWithin n Ψ (Set.Ico (-l) l) y) x

/-- Definitional unfolding of `gridApproxDiffOp`. -/
theorem gridApproxDiffOp_def (l : ℝ) (m : ℕ) (A : ℕ → ℝ → ℝ) (S : ℕ) (Ψ : ℝ → ℝ) (x : ℝ) :
    gridApproxDiffOp l m A S Ψ x =
      ∑ s ∈ Finset.range S,
        Set.indicator (uniformSubinterval l S s)
          (fun y ↦ ∑ n ∈ Finset.range (2 * m + 1),
            A n (uniformMidpoint l S s) * iteratedDerivWithin n Ψ (Set.Ico (-l) l) y) x := by rfl

/-- Indicator decomposition of $L(\Psi)(x)$ across the uniform $S$-grid on $[-l, l[$ for $0 < l$
and $0 < S$. -/
theorem varDiffOpWithin_eq_sum_uniformSubinterval_indicator {l : ℝ} (hl : 0 < l) {S : ℕ}
    (hS : 0 < S) (m : ℕ) (A : ℕ → ℝ → ℝ) (Ψ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (-l) l) :
    varDiffOpWithin m A (Set.Ico (-l) l) Ψ x =
      ∑ s ∈ Finset.range S,
        Set.indicator (uniformSubinterval l S s)
          (varDiffOpWithin m A (Set.Ico (-l) l) Ψ) x :=
  (sum_uniformSubinterval_indicator_eq hl hS hx
    (varDiffOpWithin m A (Set.Ico (-l) l) Ψ)).symm

/-- Pointwise convergence $\lim_{S \to \infty} L_S(\Psi)(x) = L(\Psi)(x)$ at any $x \in [-l, l[$
where every coefficient $A_n$ ($0 \le n \le 2m$) is continuous within $[-l, l[$. -/
theorem tendsto_gridApproxDiffOp_of_continuousWithinAt {l : ℝ} (hl : 0 < l) (m : ℕ)
    {A : ℕ → ℝ → ℝ} (Ψ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (-l) l)
    (hA : ∀ n ≤ 2 * m, ContinuousWithinAt (A n) (Set.Ico (-l) l) x) :
    Filter.Tendsto (fun S ↦ gridApproxDiffOp l m A S Ψ x) Filter.atTop
      (𝓝 (varDiffOpWithin m A (Set.Ico (-l) l) Ψ x)) :=
  tendsto_sum_uniformSubinterval_indicator_sum_mul (Finset.range (2 * m + 1)) hl hx A
    (fun n y ↦ iteratedDerivWithin n Ψ (Set.Ico (-l) l) y)
    fun n hn ↦ hA n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

/-- Pointwise convergence $\lim_{S \to \infty} L_S(\Psi)(x) = L(\Psi)(x)$ on $[-l, l[$ whenever
every coefficient $A_n$ ($0 \le n \le 2m$) is continuous on $[-l, l]$. -/
theorem tendsto_gridApproxDiffOp_of_continuousOn_Icc {l : ℝ} (hl : 0 < l) (m : ℕ)
    {A : ℕ → ℝ → ℝ} (Ψ : ℝ → ℝ) (hA : ∀ n ≤ 2 * m, ContinuousOn (A n) (Set.Icc (-l) l))
    {x : ℝ} (hx : x ∈ Set.Ico (-l) l) :
    Filter.Tendsto (fun S ↦ gridApproxDiffOp l m A S Ψ x) Filter.atTop
      (𝓝 (varDiffOpWithin m A (Set.Ico (-l) l) Ψ x)) :=
  tendsto_gridApproxDiffOp_of_continuousWithinAt hl m Ψ hx
    fun n hn ↦ (hA n hn).mono Set.Ico_subset_Icc_self x hx

/-! #### Step-function counterexample at an interior breakpoint -/

/-- Two-cell partition $(-1, 1/3, 1)$ of $[-1, 1[$ with interior breakpoint $1 / 3$. -/
noncomputable def lemma31CounterPartition : IntervalPartition 1 2 where
  pts := ![-1, 1 / 3, 1]
  strictMono_pts := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change (-1 : ℝ) < 1 / 3; norm_num
    · change (1 / 3 : ℝ) < 1; norm_num
  pts_zero := rfl
  pts_last := rfl

/-- First subinterval $[-1, 1/3[$ of `lemma31CounterPartition`. -/
@[simp]
theorem lemma31CounterPartition_subinterval_zero :
    lemma31CounterPartition.subinterval 0 = Set.Ico (-1) (1 / 3) := by
  rw [IntervalPartition.subinterval_def]; rfl

/-- Second subinterval $[1/3, 1[$ of `lemma31CounterPartition`. -/
@[simp]
theorem lemma31CounterPartition_subinterval_one :
    lemma31CounterPartition.subinterval 1 = Set.Ico (1 / 3) 1 := by
  rw [IntervalPartition.subinterval_def]; rfl

/-- Second-order simple step-function coefficient family on $[-1, 1[$ with $A_0 = \mathbf{1}_{[-1,
1/3[} + 2 \mathbf{1}_{[1/3, 1[}$, $A_2 = -\mathbf{1}_{[-1, 1/3[} - \mathbf{1}_{[1/3, 1[}$, and
$A_n = 0$ otherwise. -/
noncomputable def lemma31CounterCoeff (n : ℕ) : ℝ → ℝ :=
  if n = 0 then stepFun lemma31CounterPartition ![1, 2]
  else if n = 2 then stepFun lemma31CounterPartition ![-1, -1]
  else 0

/-- Definitional unfolding of `lemma31CounterCoeff`. -/
theorem lemma31CounterCoeff_def (n : ℕ) :
    lemma31CounterCoeff n =
      if n = 0 then stepFun lemma31CounterPartition ![1, 2]
      else if n = 2 then stepFun lemma31CounterPartition ![-1, -1]
      else 0 := by rfl

/-- Order-$0$ coefficient of `lemma31CounterCoeff`. -/
@[simp, grind =]
theorem lemma31CounterCoeff_zero :
    lemma31CounterCoeff 0 = stepFun lemma31CounterPartition ![1, 2] := by rfl

/-- Order-$1$ coefficient of `lemma31CounterCoeff`. -/
@[simp, grind =]
theorem lemma31CounterCoeff_one : lemma31CounterCoeff 1 = 0 := by rfl

/-- Order-$2$ coefficient of `lemma31CounterCoeff`. -/
@[simp, grind =]
theorem lemma31CounterCoeff_two :
    lemma31CounterCoeff 2 = stepFun lemma31CounterPartition ![-1, -1] := by rfl

/-- The constant function $1$ belongs to $FD^{(2)}[-1, 1[$. -/
theorem memFourierDiff_lemma31Counter_one : MemFourierDiff 1 2 (fun _ ↦ 1) :=
  memFourierDiff_const one_pos 2 1

/-- Every coefficient `lemma31CounterCoeff n` ($0 \le n \le 2$) is a simple step function on
$[-1, 1[$. -/
theorem isSimpleStepOn_lemma31CounterCoeff {n : ℕ} (hn : n ≤ 2) :
    IsSimpleStepOn 1 (lemma31CounterCoeff n) := by
  interval_cases n
  · exact isSimpleStepOn_stepFun lemma31CounterPartition ![1, 2]
  · rw [lemma31CounterCoeff_one, Pi.zero_def]; exact isSimpleStepOn_const one_pos 0
  · exact isSimpleStepOn_stepFun lemma31CounterPartition ![-1, -1]

/-- Both `lemma31CounterCoeff 0` and `lemma31CounterCoeff 2` are everywhere nonzero on $[-1, 1[$.
-/
theorem lemma31CounterCoeff_ne_zero_on_Ico {x : ℝ} (hx : x ∈ Set.Ico (-1) 1) :
    lemma31CounterCoeff 0 x ≠ 0 ∧ lemma31CounterCoeff 2 x ≠ 0 :=
  ⟨(forall_mem_Ico_stepFun_iff lemma31CounterPartition ![1, 2] (p := fun v ↦ v ≠ 0)).mpr
      (fun i ↦ by fin_cases i <;> norm_num) x hx,
    (forall_mem_Ico_stepFun_iff lemma31CounterPartition ![-1, -1] (p := fun v ↦ v ≠ 0)).mpr
      (fun i ↦ by fin_cases i <;> norm_num) x hx⟩

/-- At the breakpoint $x = 1 / 3$, `varDiffOpWithin 1 lemma31CounterCoeff (Set.Ico (-1) 1) (fun _ ↦
1) (1 / 3)` evaluates to $2$. -/
theorem varDiffOpWithin_lemma31Counter_one_third :
    varDiffOpWithin 1 lemma31CounterCoeff (Set.Ico (-1) 1) (fun _ ↦ 1) (1 / 3) = 2 := by
  rw [varDiffOpWithin_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDerivWithin_const,
    ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, mul_zero, add_zero, mul_one,
    lemma31CounterCoeff_zero]
  have hmem : (1 / 3 : ℝ) ∈ lemma31CounterPartition.subinterval 1 := by
    rw [lemma31CounterPartition_subinterval_one, Set.mem_Ico]; norm_num
  rw [stepFun_of_mem_subinterval ![1, 2] hmem]; rfl

private lemma gridApproxDiffOp_lemma31Counter_eval {S s₀ : ℕ} (hs₀ : s₀ < S)
    (hx : (1 / 3 : ℝ) ∈ uniformSubinterval 1 S s₀) :
    gridApproxDiffOp 1 1 lemma31CounterCoeff S (fun _ ↦ 1) (1 / 3) =
      stepFun lemma31CounterPartition ![1, 2] (uniformMidpoint 1 S s₀) := by
  rw [gridApproxDiffOp_def, sum_uniformSubinterval_indicator_of_mem one_pos hs₀ hx]
  simp [iteratedDerivWithin_const]

/-- Along the grid subsequence $S = 3k + 1$ ($k \ge 1$), the uniform cell midpoint containing
$1 / 3$ lies in $[-1, 1 / 3[$, so $L_{3k+1}(1)(1 / 3) = 1$. -/
theorem gridApproxDiffOp_lemma31Counter_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    gridApproxDiffOp 1 1 lemma31CounterCoeff (3 * k + 1) (fun _ ↦ 1) (1 / 3) = 1 := by
  have hs₀ : 2 * k < 3 * k + 1 := by omega
  have hS_pos : (0 : ℝ) < ((3 * k + 1 : ℕ) : ℝ) := by positivity
  have hx : (1 / 3 : ℝ) ∈ uniformSubinterval 1 (3 * k + 1) (2 * k) := by
    rw [mem_uniformSubinterval_iff, div_le_iff₀ hS_pos, lt_div_iff₀ hS_pos]
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [gridApproxDiffOp_lemma31Counter_eval hs₀ hx]
  have hm : uniformMidpoint 1 (3 * k + 1) (2 * k) ∈ lemma31CounterPartition.subinterval 0 := by
    rw [lemma31CounterPartition_subinterval_zero, Set.mem_Ico, uniformMidpoint_def,
      le_div_iff₀ hS_pos, div_lt_iff₀ hS_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [stepFun_of_mem_subinterval ![1, 2] hm]; rfl

/-- Along the grid subsequence $S = 3k + 2$ ($k \ge 1$), the uniform cell midpoint containing
$1 / 3$ lies in $[1 / 3, 1[$, so $L_{3k+2}(1)(1 / 3) = 2$. -/
theorem gridApproxDiffOp_lemma31Counter_three_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    gridApproxDiffOp 1 1 lemma31CounterCoeff (3 * k + 2) (fun _ ↦ 1) (1 / 3) = 2 := by
  have hs₀ : 2 * k + 1 < 3 * k + 2 := by omega
  have hS_pos : (0 : ℝ) < ((3 * k + 2 : ℕ) : ℝ) := by positivity
  have hx : (1 / 3 : ℝ) ∈ uniformSubinterval 1 (3 * k + 2) (2 * k + 1) := by
    rw [mem_uniformSubinterval_iff, div_le_iff₀ hS_pos, lt_div_iff₀ hS_pos]
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [gridApproxDiffOp_lemma31Counter_eval hs₀ hx]
  have hm : uniformMidpoint 1 (3 * k + 2) (2 * k + 1) ∈ lemma31CounterPartition.subinterval 1 := by
    rw [lemma31CounterPartition_subinterval_one, Set.mem_Ico, uniformMidpoint_def,
      le_div_iff₀ hS_pos, div_lt_iff₀ hS_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [stepFun_of_mem_subinterval ![1, 2] hm]; rfl

/-- At the interior jump $x = 1 / 3$ of `lemma31CounterCoeff`, the grid-approximated values
`gridApproxDiffOp 1 1 lemma31CounterCoeff S (fun _ ↦ 1) (1 / 3)` fail to converge to any limit in
$\mathbb{R}$ as $S \to \infty$. -/
theorem not_exists_tendsto_gridApproxDiffOp_lemma31Counter :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun S ↦ gridApproxDiffOp 1 1 lemma31CounterCoeff S (fun _ ↦ 1) (1 / 3))
      Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hφ₁ : StrictMono (fun k : ℕ ↦ 3 * (k + 1) + 1) := fun a b hab ↦ by dsimp; omega
  have hφ₂ : StrictMono (fun k : ℕ ↦ 3 * (k + 1) + 2) := fun a b hab ↦ by dsimp; omega
  have ht₁ : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 L) :=
    (hL.comp hφ₁.tendsto_atTop).congr fun k ↦
      gridApproxDiffOp_lemma31Counter_three_mul_add_one (Nat.le_add_left 1 k)
  have ht₂ : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (𝓝 L) :=
    (hL.comp hφ₂.tendsto_atTop).congr fun k ↦
      gridApproxDiffOp_lemma31Counter_three_mul_add_two (Nat.le_add_left 1 k)
  linarith [tendsto_nhds_unique ht₁ tendsto_const_nhds, tendsto_nhds_unique ht₂ tendsto_const_nhds]

/-! #### Genuine non-totalized ODE solution predicates -/

/-- Genuine solution predicate on $S \subseteq \mathbb{R}$ for the $2m$-th order
variable-coefficient ODE $\sum_{n=0}^{2m} A_n(x) \Psi^{(n)}(x) = f(x)$: whenever $A_n(x) \ne 0$ at
$x \in S$, every lower iterated derivative ($j < n$) is differentiable within $S$ on a relative
neighborhood of $x$, and `varDiffOpWithin m A S Ψ x = f x` holds throughout $S$. -/
def IsODESolutionOn (m : ℕ) (A : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) : Prop :=
  (∀ x ∈ S, ∀ n ≤ 2 * m, A n x ≠ 0 → ∀ j < n,
    ∀ᶠ y in 𝓝[S] x, DifferentiableWithinAt ℝ (iteratedDerivWithin j Ψ S) S y) ∧
    ∀ x ∈ S, varDiffOpWithin m A S Ψ x = f x

/-- Definitional unfolding of `IsODESolutionOn`. -/
theorem isODESolutionOn_def (m : ℕ) (A : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) :
    IsODESolutionOn m A f S Ψ =
      ((∀ x ∈ S, ∀ n ≤ 2 * m, A n x ≠ 0 → ∀ j < n,
        ∀ᶠ y in 𝓝[S] x, DifferentiableWithinAt ℝ (iteratedDerivWithin j Ψ S) S y) ∧
        ∀ x ∈ S, varDiffOpWithin m A S Ψ x = f x) := by rfl

/-- Equivalence unfolding `IsODESolutionOn m A f S Ψ`. -/
@[simp, grind =]
theorem isODESolutionOn_iff {m : ℕ} {A : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} {Ψ : ℝ → ℝ} :
    IsODESolutionOn m A f S Ψ ↔
      (∀ x ∈ S, ∀ n ≤ 2 * m, A n x ≠ 0 → ∀ j < n,
        ∀ᶠ y in 𝓝[S] x, DifferentiableWithinAt ℝ (iteratedDerivWithin j Ψ S) S y) ∧
        ∀ x ∈ S, varDiffOpWithin m A S Ψ x = f x := by rfl

/-- Genuine solution predicate on $S \subseteq \mathbb{R}$ for the constant-coefficient ODE
$\sum_{n=0}^{2m} A_n \Psi^{(n)}(x) = f(x)$. -/
def IsConstODESolutionOn (m : ℕ) (A : ℕ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) : Prop :=
  IsODESolutionOn m (fun n _ ↦ A n) f S Ψ

/-- Definitional unfolding of `IsConstODESolutionOn`. -/
theorem isConstODESolutionOn_def (m : ℕ) (A : ℕ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) (Ψ : ℝ → ℝ) :
    IsConstODESolutionOn m A f S Ψ = IsODESolutionOn m (fun n _ ↦ A n) f S Ψ := by rfl

/-- Equivalence unfolding `IsConstODESolutionOn m A f S Ψ`. -/
@[simp, grind =]
theorem isConstODESolutionOn_iff {m : ℕ} {A : ℕ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} {Ψ : ℝ → ℝ} :
    IsConstODESolutionOn m A f S Ψ ↔
      (∀ x ∈ S, ∀ n ≤ 2 * m, A n ≠ 0 → ∀ j < n,
        ∀ᶠ y in 𝓝[S] x, DifferentiableWithinAt ℝ (iteratedDerivWithin j Ψ S) S y) ∧
        ∀ x ∈ S, varDiffOpWithin m (fun n _ ↦ A n) S Ψ x = f x := by rfl

/-- Any function satisfying `IsIteratedDifferentiableOn (2 * m) Ψ S` and `varDiffOpWithin m A S Ψ x
= f x` on $S$ satisfies `IsODESolutionOn m A f S Ψ`. -/
theorem isODESolutionOn_of_isIteratedDifferentiableOn {m : ℕ} {A : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {S : Set ℝ} {Ψ : ℝ → ℝ} (hΨ : IsIteratedDifferentiableOn (2 * m) Ψ S)
    (hop : ∀ x ∈ S, varDiffOpWithin m A S Ψ x = f x) :
    IsODESolutionOn m A f S Ψ := by
  refine ⟨fun x _ n hn _ j hj ↦ ?_, hop⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hΨ j (lt_of_lt_of_le hj hn) y hy

/-- Any function satisfying `IsIteratedDifferentiableOn (2 * m) Ψ S` and `constDiffOpWithin m A S Ψ
x = f x` on $S$ satisfies `IsConstODESolutionOn m A f S Ψ`. -/
theorem isConstODESolutionOn_of_isIteratedDifferentiableOn {m : ℕ} {A : ℕ → ℝ} {f : ℝ → ℝ}
    {S : Set ℝ} {Ψ : ℝ → ℝ} (hΨ : IsIteratedDifferentiableOn (2 * m) Ψ S)
    (hop : ∀ x ∈ S, constDiffOpWithin m A S Ψ x = f x) :
    IsConstODESolutionOn m A f S Ψ := by
  exact isODESolutionOn_of_isIteratedDifferentiableOn hΨ hop

/-- Local-to-global principle on an open set $U \subseteq \mathbb{R}$: if around every $x_0 \in U$
there exist $r > 0$ and $\Psi_0 : \mathbb{R} \to \mathbb{R}$ agreeing with $\Psi$ on $(x_0 - r, x_0
+ r) \subseteq U$ such that $\Psi_0$ is $C^n$ whenever $A_n(x_0) \ne 0$ ($n \le 2m$) and satisfies
`constDiffOp m (fun n ↦ A n x₀) Ψ₀ x₀ = f x₀`, then $\Psi$ satisfies `IsODESolutionOn m A f U Ψ`
and at every $x \in U$ enjoys local $C^n$ regularity (for $A_n(x) \ne 0$) and
`varDiffOp m A Ψ x = f x`. -/
theorem isODESolutionOn_open_of_locally_eq {m : ℕ} {A : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {U : Set ℝ}
    {Ψ : ℝ → ℝ} (hU : IsOpen U)
    (hloc : ∀ x₀ ∈ U, ∃ (r : ℝ) (Ψ₀ : ℝ → ℝ), 0 < r ∧
      Set.Ioo (x₀ - r) (x₀ + r) ⊆ U ∧
      Set.EqOn Ψ Ψ₀ (Set.Ioo (x₀ - r) (x₀ + r)) ∧
      (∀ n ≤ 2 * m, A n x₀ ≠ 0 → ContDiff ℝ n Ψ₀) ∧
      constDiffOp m (fun n ↦ A n x₀) Ψ₀ x₀ = f x₀) :
    IsODESolutionOn m A f U Ψ ∧
      ∀ x ∈ U, (∀ n ≤ 2 * m, A n x ≠ 0 → ContDiffAt ℝ n Ψ x) ∧ varDiffOp m A Ψ x = f x := by
  have hpt : ∀ x₀ ∈ U,
      (∀ n ≤ 2 * m, A n x₀ ≠ 0 →
        ContDiffAt ℝ n Ψ x₀ ∧
          ∀ j < n, ∀ᶠ y in 𝓝[U] x₀,
            DifferentiableWithinAt ℝ (iteratedDerivWithin j Ψ U) U y) ∧
        varDiffOp m A Ψ x₀ = f x₀ := by
    intro x₀ hx₀
    obtain ⟨r, Ψ₀, hr, hsub, heq, hcd₀, hop₀⟩ := hloc x₀ hx₀
    let B : Set ℝ := Set.Ioo (x₀ - r) (x₀ + r)
    have hx₀B : x₀ ∈ B := ⟨by linarith, by linarith⟩
    have hB_nhds : ∀ y ∈ B, B ∈ 𝓝 y := fun _ hy ↦ isOpen_Ioo.mem_nhds hy
    have hev_nhds : ∀ y ∈ B, Ψ =ᶠ[𝓝 y] Ψ₀ :=
      fun y hy ↦ Filter.eventuallyEq_of_mem (hB_nhds y hy) heq
    have hiter_eq : ∀ (k : ℕ), ∀ y ∈ B, iteratedDeriv k Ψ y = iteratedDeriv k Ψ₀ y :=
      fun k y hy ↦ (hev_nhds y hy).iteratedDeriv_eq k
    have hop_eq : varDiffOp m A Ψ x₀ = f x₀ := by
      rw [varDiffOp_def, ← hop₀, constDiffOp_eq_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hiter_eq n x₀ hx₀B]
    refine ⟨fun n hn hAn ↦ ⟨(hcd₀ n hn hAn).contDiffAt.congr_of_eventuallyEq (hev_nhds x₀ hx₀B),
      fun j hj ↦ ?_⟩, hop_eq⟩
    filter_upwards [nhdsWithin_le_nhds (hB_nhds x₀ hx₀B)] with y hyB
    have hd₀ : DifferentiableWithinAt ℝ (iteratedDeriv j Ψ₀) U y :=
      (((hcd₀ n hn hAn).differentiable_iteratedDeriv j (Nat.cast_lt.mpr hj))
        y).differentiableWithinAt
    have heqB : Set.EqOn (iteratedDerivWithin j Ψ U) (iteratedDeriv j Ψ₀) B := fun z hzB ↦ by
      rw [iteratedDerivWithin_of_isOpen hU (hsub hzB), hiter_eq j z hzB]
    exact hd₀.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (hB_nhds y hyB)) heqB) (heqB hyB)
  refine ⟨⟨fun x hx n hn hAn j hj ↦ ((hpt x hx).1 n hn hAn).2 j hj, fun x hx ↦ ?_⟩,
    fun x hx ↦ ⟨fun n hn hAn ↦ ((hpt x hx).1 n hn hAn).1, (hpt x hx).2⟩⟩
  rw [varDiffOpWithin_def, ← (hpt x hx).2, varDiffOp_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [iteratedDerivWithin_of_isOpen hU hx]

end Papers.arxiv_1505_06247

end
