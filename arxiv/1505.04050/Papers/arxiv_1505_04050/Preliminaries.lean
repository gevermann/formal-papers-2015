module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaé Ulrich Gaba, "$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces",
arXiv:1505.04050v1 (2015-05-15), https://arxiv.org/abs/1505.04050, Sohag J. Math. 2(2), 51-55.
Original paper copyright (c) 2015 Yaé Ulrich Gaba, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.QuasiPseudometricType.Basic
public import PaperLib.Topology.MetricSpace.QuasiPseudometricType.Completeness

import Mathlib.Tactic

/-!
# Introduction and Preliminaries (`arXiv:1505.04050v1`)

This module formalizes the paper-specific notions and examples from Section 1 of Yaé Ulrich
Gaba, *$(C_\alpha, C_\beta)$-admissible functions in quasi-pseudometric type spaces*
(`arXiv:1505.04050v1`, 2015-05-15; Sohag J. Math. 2(2), 51–55), building on the reusable theory of
quasi-pseudometric type spaces in `PaperLib.Topology.MetricSpace.QuasiPseudometricType`. Section
1 develops
quasi-pseudometric type spaces $(X, D, K)$ and $T_0$-quasi-pseudometric type spaces, conjugate
distances $D^{-1}$ and metric-type symmetrizations $D^s$, a three-point asymmetric $K = 2$ example
that fails $K = 1$, directional ($D$-, $D^{-1}$-, and $D^s$-) sequential convergence, left/right
$K$-Cauchy and $D^s$-Cauchy sequences, and left-, right-, and bi-completeness.

## Main declarations

- `Papers.arxiv_1505_04050.GabaThreePoint`, `Papers.arxiv_1505_04050.gabaExDist`,
  `Papers.arxiv_1505_04050.gabaExDist_def`, `Papers.arxiv_1505_04050.gabaExDist_apply`,
  `Papers.arxiv_1505_04050.isQuasiPseudometricType_two_gabaExDist`,
  `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_two_gabaExDist`,
  `Papers.arxiv_1505_04050.not_isQuasiPseudometricType_one_gabaExDist`,
  `Papers.arxiv_1505_04050.not_symm_gabaExDist`: three-point asymmetric $K = 2$
  $T_0$-quasi-pseudometric type failing $K = 1$ and symmetry.
- `Papers.arxiv_1505_04050.IsDsCauchy`, `Papers.arxiv_1505_04050.isDsCauchy_def`,
  `Papers.arxiv_1505_04050.isDsCauchy_iff`,
  `Papers.arxiv_1505_04050.isDsCauchy_iff_isWeakCauchy_symmetrizeDist`,
  `Papers.arxiv_1505_04050.isDsCauchy_iff_left_and_right`: bidirectional $D^s$-Cauchy sequences
  and their equivalences with `Metric.IsWeakCauchy (Metric.symmetrizeDist D)` and simultaneous
  left/right $K$-Cauchyness.
- `Papers.arxiv_1505_04050.IsRightKCompleteLit`, `Papers.arxiv_1505_04050.isRightKCompleteLit_def`,
  `Papers.arxiv_1505_04050.isRightKCompleteLit_iff`, `Papers.arxiv_1505_04050.IsRightKCompleteInv`,
  `Papers.arxiv_1505_04050.isRightKCompleteInv_def`,
  `Papers.arxiv_1505_04050.isRightKCompleteInv_iff`,
  `Papers.arxiv_1505_04050.isRightKCompleteInv_iff_dConverges`: literal and conjugate formulations
  of right-$K$-completeness.

## Source correspondence

- `main.tex`, Section 1 (lines 43–150):
  - **Definition 1.1** (lines 51–59):
    - Quasi-pseudometric type space $(X, D, K)$: `QuasiUniformity.IsQuasiPseudometricType`,
      `QuasiUniformity.chainSum`.
    - $T_0$-quasi-pseudometric type space: `QuasiUniformity.IsT0QuasiPseudometricType`.
  - **Remark 1.2** (lines 62–75):
    - Item 1 (conjugate $D^{-1}$): `QuasiUniformity.dualPremetric`,
      `QuasiUniformity.IsQuasiPseudometricType.dualPremetric`,
      `QuasiUniformity.isQuasiPseudometricType_dualPremetric_iff`.
    - Item 2 (metric type $D^s = D \vee D^{-1}$): `Metric.symmetrizeDist`, `Metric.IsMetricType`,
      `QuasiUniformity.IsQuasiPseudometricType.symmetrizeDist`,
      `QuasiUniformity.IsT0QuasiPseudometricType.isMetricType_symmetrizeDist`.
    - Item 3 (property (D3): $D(x, y) = 0 \iff x = y$):
      `QuasiUniformity.IsT0QuasiPseudometricType.of_eq_zero_iff`.
    - Item 4 ($K = 1$ classical case and monotonicity in $L \ge K$):
      `QuasiUniformity.isQuasiPseudometricType_one_iff`,
      `Metric.isMetricType_one_iff_isMetricDist`,
      `QuasiUniformity.IsQuasiPseudometricType.mono_const`,
      `QuasiUniformity.IsT0QuasiPseudometricType.mono_const`, `Metric.IsMetricType.mono_const`.
  - **Example 1.3** (lines 77–84): `Papers.arxiv_1505_04050.GabaThreePoint`,
    `Papers.arxiv_1505_04050.gabaExDist`,
    `Papers.arxiv_1505_04050.isQuasiPseudometricType_two_gabaExDist`,
    `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_two_gabaExDist`,
    `Papers.arxiv_1505_04050.not_isQuasiPseudometricType_one_gabaExDist`,
    `Papers.arxiv_1505_04050.not_symm_gabaExDist`.
  - **Definition 1.4** (lines 91–111):
    - $D$-convergence (left-convergence): `QuasiUniformity.DConverges`,
      `QuasiUniformity.IsPremetric.dConverges_iff_eps`.
    - $D^{-1}$-convergence (right-convergence):
      `QuasiUniformity.DConverges (QuasiUniformity.dualPremetric D)`,
      `QuasiUniformity.dConverges_dualPremetric_iff`.
    - $D^s$-convergence: `QuasiUniformity.DConverges (Metric.symmetrizeDist D)`,
      `QuasiUniformity.IsPremetric.dConverges_symmetrizeDist_iff`.
  - **Definition 1.5** (lines 115–125):
    - (a) Left $K$-Cauchy: `Metric.IsWeakCauchy`.
    - (b) Right $K$-Cauchy: `Metric.IsWeakCauchy (QuasiUniformity.dualPremetric D)`.
    - (c) $D^s$-Cauchy: `Papers.arxiv_1505_04050.IsDsCauchy`,
      `Papers.arxiv_1505_04050.isDsCauchy_iff_isWeakCauchy_symmetrizeDist`.
  - **Remark 1.6** (lines 128–134):
    - Item 1 (left $K$-Cauchy w.r.t. $D$ iff right $K$-Cauchy w.r.t. $D^{-1}$):
      `QuasiUniformity.dualPremetric_dualPremetric` applied to `Metric.IsWeakCauchy` (giving
      `Metric.IsWeakCauchy (QuasiUniformity.dualPremetric (QuasiUniformity.dualPremetric D)) u ↔
      Metric.IsWeakCauchy D u`).
    - Item 2 ($D^s$-Cauchy iff both left and right $K$-Cauchy):
      `Papers.arxiv_1505_04050.isDsCauchy_iff_left_and_right`,
      `Metric.isWeakCauchy_symmetrizeDist_iff`.
  - **Definition 1.7** (lines 136–138):
    - Left-completeness: `Metric.IsWeakComplete` (via `QuasiUniformity.DConverges`).
  - **Definition 1.8** (lines 140–142):
    - Literal formulation ($D$-convergence of right $K$-Cauchy sequences):
      `Papers.arxiv_1505_04050.IsRightKCompleteLit`.
    - Conjugate formulation ($D^{-1}$-convergence of right $K$-Cauchy sequences):
      `Papers.arxiv_1505_04050.IsRightKCompleteInv`.
  - **Definition 1.9** (lines 146–148):
    - Bicompleteness: `QuasiUniformity.IsBicomplete`,
      `QuasiUniformity.isBicomplete_iff_bMetric_isComplete`,
      `QuasiUniformity.IsT0QuasiPseudometricType.isMetricType_symmetrizeDist`.

## Implementation notes

- **Definition 1.8** (`main.tex`, lines 140–142): right-completeness is literally stated by
  requiring every right $K$-Cauchy sequence to be $D$-convergent
  (`Papers.arxiv_1505_04050.IsRightKCompleteLit`), rather than $D^{-1}$-convergent
  (`Papers.arxiv_1505_04050.IsRightKCompleteInv`). In Section 2, the fixed point corollary for
  right $K$-complete spaces (Corollary 2.14) produces a right $K$-Cauchy sequence and assumes
  $D^{-1}$-convergence in its subsequence hypothesis, so it requires
  `Papers.arxiv_1505_04050.IsRightKCompleteInv`. Both formulations are recorded separately here;
  see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1505_04050

open PaperLib
open QuasiUniformity

/-! ### Three-Point Asymmetric $K = 2$ Example -/

section ThreePointExample

/-- Three-point carrier $\{a, b, c\}$ for an asymmetric $K = 2$ quasi-pseudometric type space. -/
inductive GabaThreePoint
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Canonical inhabited instance on `Papers.arxiv_1505_04050.GabaThreePoint`. -/
instance : Inhabited GabaThreePoint := ⟨.a⟩

/-- Enumeration of the three elements of `Papers.arxiv_1505_04050.GabaThreePoint`. -/
instance : Fintype GabaThreePoint where
  elems := {.a, .b, .c}
  complete x := by cases x <;> decide

/-- Three-point asymmetric distance on `Papers.arxiv_1505_04050.GabaThreePoint` taking value $0$ on
the diagonal, $1/5$ at `(a, b)` and `(c, b)`, $1/4$ at `(b, c)`, `(b, a)`, and `(c, a)`, and $1/2$
at `(a, c)`. -/
@[expose] noncomputable def gabaExDist (x y : GabaThreePoint) : ℝ :=
  match x, y with
  | .a, .a => 0
  | .b, .b => 0
  | .c, .c => 0
  | .a, .b => 1 / 5
  | .c, .b => 1 / 5
  | .b, .c => 1 / 4
  | .b, .a => 1 / 4
  | .c, .a => 1 / 4
  | .a, .c => 1 / 2

/-- Definitional unfolding of `Papers.arxiv_1505_04050.gabaExDist`. -/
lemma gabaExDist_def (x y : GabaThreePoint) :
    gabaExDist x y =
      match x, y with
      | .a, .a => 0
      | .b, .b => 0
      | .c, .c => 0
      | .a, .b => 1 / 5
      | .c, .b => 1 / 5
      | .b, .c => 1 / 4
      | .b, .a => 1 / 4
      | .c, .a => 1 / 4
      | .a, .c => 1 / 2 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.gabaExDist`. -/
@[simp, grind =]
lemma gabaExDist_apply (x y : GabaThreePoint) :
    gabaExDist x y =
      match x, y with
      | .a, .a => 0
      | .b, .b => 0
      | .c, .c => 0
      | .a, .b => 1 / 5
      | .c, .b => 1 / 5
      | .b, .c => 1 / 4
      | .b, .a => 1 / 4
      | .c, .a => 1 / 4
      | .a, .c => 1 / 2 := rfl

private lemma gabaExDist_nonneg (x y : GabaThreePoint) : 0 ≤ gabaExDist x y := by
  cases x <;> cases y <;> norm_num [gabaExDist_apply]

private lemma gabaExDist_self (x : GabaThreePoint) : gabaExDist x x = 0 := by
  cases x <;> norm_num [gabaExDist_apply]

private lemma one_fifth_le_gabaExDist_of_ne {x y : GabaThreePoint} (hxy : x ≠ y) :
    1 / 5 ≤ gabaExDist x y := by
  cases x <;> cases y <;> simp_all [gabaExDist_apply] <;> norm_num

private lemma gabaExDist_le_half (x y : GabaThreePoint) : gabaExDist x y ≤ 1 / 2 := by
  cases x <;> cases y <;> norm_num [gabaExDist_apply]

private lemma one_fifth_le_chainSum_gabaExDist {x y : GabaThreePoint} (hxy : x ≠ y) :
    ∀ zs : List GabaThreePoint, 1 / 5 ≤ chainSum gabaExDist x zs y := by
  intro zs
  induction zs generalizing x with
  | nil => simpa only [chainSum_nil] using one_fifth_le_gabaExDist_of_ne hxy
  | cons z zs ih =>
    rw [chainSum_cons]
    by_cases hxz : x = z
    · subst hxz
      linarith [gabaExDist_nonneg x x, ih hxy]
    · linarith [one_fifth_le_gabaExDist_of_ne hxz, chainSum_nonneg gabaExDist_nonneg z zs y]

private lemma chainSum_gabaExDist_eq_zero_or_le (x : GabaThreePoint) (zs : List GabaThreePoint)
    (y : GabaThreePoint) :
    chainSum gabaExDist x zs y = 0 ∨ 1 / 5 ≤ chainSum gabaExDist x zs y := by
  induction zs generalizing x with
  | nil =>
    rw [chainSum_nil]
    by_cases hxy : x = y
    · left; subst hxy; exact gabaExDist_self x
    · right; exact one_fifth_le_gabaExDist_of_ne hxy
  | cons z zs ih =>
    rw [chainSum_cons]
    by_cases hxz : x = z
    · subst hxz
      rw [gabaExDist_self, zero_add]
      exact ih x
    · right
      linarith [one_fifth_le_gabaExDist_of_ne hxz, chainSum_nonneg gabaExDist_nonneg z zs y]

private lemma chainSum_gabaExDist_eq_or_two_fifths_le (x : GabaThreePoint)
    (zs : List GabaThreePoint) (y : GabaThreePoint) :
    chainSum gabaExDist x zs y = gabaExDist x y ∨ 2 / 5 ≤ chainSum gabaExDist x zs y := by
  induction zs generalizing x with
  | nil => left; exact chainSum_nil gabaExDist x y
  | cons z zs ih =>
    rw [chainSum_cons]
    by_cases hxz : x = z
    · subst hxz
      rw [gabaExDist_self, zero_add]
      exact ih x
    · by_cases hzy : z = y
      · subst hzy
        rcases chainSum_gabaExDist_eq_zero_or_le z zs z with h0 | h15
        · left; linarith
        · right; linarith [one_fifth_le_gabaExDist_of_ne hxz]
      · right
        linarith [one_fifth_le_gabaExDist_of_ne hxz, one_fifth_le_chainSum_gabaExDist hzy zs]

/-- `Papers.arxiv_1505_04050.gabaExDist` is a quasi-pseudometric type on
`Papers.arxiv_1505_04050.GabaThreePoint` with constant $K = 2$. -/
theorem isQuasiPseudometricType_two_gabaExDist : IsQuasiPseudometricType 2 gabaExDist := by
  refine ⟨by norm_num, isPremetric_iff.mpr ⟨gabaExDist_nonneg, gabaExDist_self⟩, fun x y zs ↦ ?_⟩
  rcases chainSum_gabaExDist_eq_or_two_fifths_le x zs y with heq | hge
  · linarith [gabaExDist_nonneg x y]
  · linarith [gabaExDist_le_half x y]

/-- `Papers.arxiv_1505_04050.gabaExDist` is a $T_0$-quasi-pseudometric type on
`Papers.arxiv_1505_04050.GabaThreePoint` with constant $K = 2$. -/
theorem isT0QuasiPseudometricType_two_gabaExDist : IsT0QuasiPseudometricType 2 gabaExDist := by
  refine ⟨isQuasiPseudometricType_two_gabaExDist, fun x y _ _ ↦ ?_⟩
  by_contra hne
  linarith [one_fifth_le_gabaExDist_of_ne hne]

/-- `Papers.arxiv_1505_04050.gabaExDist` is not a quasi-pseudometric type with constant $K = 1$,
witnessed by the chain $a \to b \to c$ ($1/2 > 1/5 + 1/4 = 9/20$). -/
theorem not_isQuasiPseudometricType_one_gabaExDist : ¬ IsQuasiPseudometricType 1 gabaExDist := by
  intro h
  have htri := h.triangle .a .c .b
  norm_num [gabaExDist_apply] at htri

/-- `Papers.arxiv_1505_04050.gabaExDist` fails symmetry. -/
theorem not_symm_gabaExDist : ¬ ∀ x y, gabaExDist x y = gabaExDist y x := by
  intro hsymm
  have hab := hsymm .a .b
  norm_num [gabaExDist_apply] at hab

end ThreePointExample

/-! ### Bidirectional $D^s$-Cauchy Sequences and Right-$K$-Completeness -/

section CauchyAndCompleteness

variable {X : Type*}

/-- A sequence $u : \mathbb{N} \to X$ is *$D^s$-Cauchy* with respect to $D : X \to X \to \mathbb{R}$
if for every $\varepsilon > 0$ there exists $n_0 \in \mathbb{N}$ such that $D(u_n, u_k) <
\varepsilon$ for all $n, k \ge n_0$. -/
@[expose] def IsDsCauchy (D : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n k : ℕ, n₀ ≤ n → n₀ ≤ k → D (u n) (u k) < ε

/-- Definitional unfolding of `Papers.arxiv_1505_04050.IsDsCauchy`. -/
lemma isDsCauchy_def (D : X → X → ℝ) (u : ℕ → X) :
    IsDsCauchy D u =
      (∀ ε > 0, ∃ n₀ : ℕ, ∀ n k : ℕ, n₀ ≤ n → n₀ ≤ k → D (u n) (u k) < ε) := rfl

/-- Unfolding characterization of `Papers.arxiv_1505_04050.IsDsCauchy`. -/
@[grind =]
lemma isDsCauchy_iff {D : X → X → ℝ} {u : ℕ → X} :
    IsDsCauchy D u ↔
      ∀ ε > 0, ∃ n₀ : ℕ, ∀ n k : ℕ, n₀ ≤ n → n₀ ≤ k → D (u n) (u k) < ε := Iff.rfl

/-- A sequence is $D^s$-Cauchy (`Papers.arxiv_1505_04050.IsDsCauchy D u`) if and only if it is
forward weak-Cauchy for the symmetrization `Metric.symmetrizeDist D`. -/
theorem isDsCauchy_iff_isWeakCauchy_symmetrizeDist {D : X → X → ℝ} {u : ℕ → X} :
    IsDsCauchy D u ↔ Metric.IsWeakCauchy (Metric.symmetrizeDist D) u := by
  rw [isDsCauchy_iff, Metric.isWeakCauchy_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, fun m n hm hmn ↦ ?_⟩
    rw [Metric.symmetrizeDist_apply]
    exact max_lt (hn₀ m n hm (hm.trans hmn)) (hn₀ n m (hm.trans hmn) hm)
  · obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, fun n k hn hk ↦ ?_⟩
    rcases le_total n k with hnk | hkn
    · exact (Metric.le_symmetrizeDist_left D (u n) (u k)).trans_lt (hn₀ hn hnk)
    · exact (Metric.le_symmetrizeDist_right D (u k) (u n)).trans_lt (hn₀ hk hkn)

/-- A sequence is $D^s$-Cauchy (`Papers.arxiv_1505_04050.IsDsCauchy D u`) if and only if it is both
left $K$-Cauchy and right $K$-Cauchy with respect to $D$. -/
theorem isDsCauchy_iff_left_and_right {D : X → X → ℝ} {u : ℕ → X} :
    IsDsCauchy D u ↔ Metric.IsWeakCauchy D u ∧ Metric.IsWeakCauchy (dualPremetric D) u :=
  isDsCauchy_iff_isWeakCauchy_symmetrizeDist.trans Metric.isWeakCauchy_symmetrizeDist_iff

/-- Literal right-completeness condition: every right $K$-Cauchy sequence (forward weak-Cauchy
with respect to `QuasiUniformity.dualPremetric D`) is $D$-convergent. -/
@[expose] def IsRightKCompleteLit (D : X → X → ℝ) : Prop :=
  ∀ u : ℕ → X, Metric.IsWeakCauchy (dualPremetric D) u → ∃ x : X, DConverges D u x

/-- Definitional unfolding of `Papers.arxiv_1505_04050.IsRightKCompleteLit`. -/
lemma isRightKCompleteLit_def (D : X → X → ℝ) :
    IsRightKCompleteLit D =
      (∀ u : ℕ → X, Metric.IsWeakCauchy (dualPremetric D) u → ∃ x : X, DConverges D u x) := rfl

/-- Unfolding characterization of `Papers.arxiv_1505_04050.IsRightKCompleteLit`. -/
@[grind =]
lemma isRightKCompleteLit_iff {D : X → X → ℝ} :
    IsRightKCompleteLit D ↔
      ∀ u : ℕ → X, Metric.IsWeakCauchy (dualPremetric D) u → ∃ x : X, DConverges D u x :=
  Iff.rfl

/-- Conjugate right-$K$-completeness: every right $K$-Cauchy sequence is $D^{-1}$-convergent, i.e.,
`Metric.IsWeakComplete (QuasiUniformity.dualPremetric D)`. -/
@[expose] def IsRightKCompleteInv (D : X → X → ℝ) : Prop :=
  Metric.IsWeakComplete (dualPremetric D)

/-- Definitional unfolding of `Papers.arxiv_1505_04050.IsRightKCompleteInv`. -/
lemma isRightKCompleteInv_def (D : X → X → ℝ) :
    IsRightKCompleteInv D = Metric.IsWeakComplete (dualPremetric D) := rfl

/-- Unfolding characterization of `Papers.arxiv_1505_04050.IsRightKCompleteInv`. -/
@[simp, grind =]
lemma isRightKCompleteInv_iff {D : X → X → ℝ} :
    IsRightKCompleteInv D ↔ Metric.IsWeakComplete (dualPremetric D) := Iff.rfl

/-- Sequential $D^{-1}$-convergence characterization of
`Papers.arxiv_1505_04050.IsRightKCompleteInv`. -/
theorem isRightKCompleteInv_iff_dConverges {D : X → X → ℝ} :
    IsRightKCompleteInv D ↔
      ∀ u : ℕ → X, Metric.IsWeakCauchy (dualPremetric D) u →
        ∃ x : X, DConverges (dualPremetric D) u x := by
  rw [isRightKCompleteInv_iff, Metric.isWeakComplete_iff]
  simp only [dConverges_iff]

end CauchyAndCompleteness

end Papers.arxiv_1505_04050
