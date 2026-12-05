module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaé Ulrich Gaba, "$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces",
arXiv:1505.04050v1 (2015-05-15), https://arxiv.org/abs/1505.04050, Sohag J. Math. 2(2), 51-55.
Original paper copyright (c) 2015 Yaé Ulrich Gaba, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1505_04050.Preliminaries

/-!
# $(C_\alpha, C_\beta)$-Admissible Fixed Point Theorems (`arXiv:1505.04050v1`)

This module formalizes Section 2 of Yaé Ulrich Gaba, *$(C_\alpha, C_\beta)$-admissible functions in
quasi-pseudometric type spaces* (`arXiv:1505.04050v1`, 2015-05-15; Sohag J. Math. 2(2), 51–55).
Section 2 introduces $D$-sequential continuity, $(C_\alpha, C_\beta)$-admissibility with respect to
a quasi-pseudometric type constant $K > 0$, weighted chain inequalities and ratio-contraction Cauchy
criteria (left and right $K$-Cauchyness for contraction ratio $0 \le \lambda < 1/K$), and fixed
point theorems for $(\alpha, \beta)$-contractions on Hausdorff left $K$-complete, Hausdorff right
$K$-complete, and bicomplete $T_0$-quasi-pseudometric type spaces under either directional
sequential continuity or sequential admissibility along convergent subsequences.

## Main declarations

- `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`,
  `Papers.arxiv_1505_04050.isCAlphaBetaAdmissible_def`,
  `Papers.arxiv_1505_04050.isCAlphaBetaAdmissible_iff`,
  `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.dual`,
  `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.alpha_iterate`,
  `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.beta_iterate` (and field projections):
  $(C_\alpha, C_\beta)$-admissibility with respect to $K > 0$, duality, and Picard iteration
  invariance.
- `Papers.arxiv_1505_04050.isLeftKCauchy_of_ratio_contraction`,
  `Papers.arxiv_1505_04050.isRightKCauchy_of_ratio_contraction`: left and right $K$-Cauchy criteria
  for sequences with step ratio $\lambda \in [0, 1/K)$.
- `Papers.arxiv_1505_04050.exists_fixedPt_of_isDSequentiallyContinuous`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_isDInvSequentiallyContinuous`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_both_dirs`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symm`: fixed point theorems under $D$-,
  $D^{-1}$-, and $D^s$-sequential continuity.
- `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible_dual`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_symm`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_both_dirs`: fixed point theorems
  replacing sequential continuity by subsequence admissibility along convergent sequences.
- `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_left`,
  `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_right`: bicomplete
  fixed point theorems for symmetrized $D^s$-contractions.

## Source correspondence

- `main.tex`, Section 2 (lines 161–432; compiled numbering includes `Proof.` environments sharing
  the `dfn` counter after Theorem 2.6):
  - **Definition 2.1** (lines 166–168): `QuasiUniformity.IsDSequentiallyContinuous`,
    `QuasiUniformity.isDSequentiallyContinuous_def`,
    `QuasiUniformity.isDSequentiallyContinuous_iff`.
  - **Definition 2.2** (lines 172–179): `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`,
    `Papers.arxiv_1505_04050.isCAlphaBetaAdmissible_def`,
    `Papers.arxiv_1505_04050.isCAlphaBetaAdmissible_iff`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.cAlpha_pos`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.cBeta_nonneg`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.alpha_nonneg`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.beta_nonneg`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.c1`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.c2`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.ratio_nonneg`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.ratio_lt`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.dual`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.alpha_iterate`,
    `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible.beta_iterate`.
  - **Lemma 2.3** (lines 183–188):
    `QuasiUniformity.IsQuasiPseudometricType.dist_le_weighted_chain_sum` (for $n \ge 1$) and
    `QuasiUniformity.IsQuasiPseudometricType.dist_le_sum_pow_succ_mul`.
  - **Lemma 2.4** (lines 191–198):
    `Papers.arxiv_1505_04050.isLeftKCauchy_of_ratio_contraction` (generalized to
    $0 \le \lambda < 1/K$ with step index $n \ge 1$).
  - **Lemma 2.5** (lines 202–209):
    `Papers.arxiv_1505_04050.isRightKCauchy_of_ratio_contraction` (generalized to
    $0 \le \lambda < 1/K$ with step index $n \ge 1$).
  - **Theorem 2.6** (lines 217–231):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_isDSequentiallyContinuous`.
  - **Corollary 2.8** (lines 256–270, repaired):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_isDInvSequentiallyContinuous`.
  - **Corollary 2.9** (lines 276–290):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symm`.
  - **Remark 2.11** (first two sentences, lines 297–299):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_both_dirs`.
  - **Theorem 2.12** (lines 310–324):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible`.
  - **Corollary 2.14** (lines 342–356, repaired):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible_dual`.
  - **Corollary 2.15** (lines 359–373, repaired):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_symm`.
  - **Corollary 2.16** (lines 377–390, repaired):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_both_dirs`.
  - **Theorem 2.17** (lines 403–417, repaired):
    `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_left`,
    `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_right`.

## Implementation notes

In `main.tex` (`arXiv:1505.04050v1`, 2015-05-15), five compiled statements in Section 2 have
statement discrepancies repaired in this module (see `README.md`, `## Formalization Notes`, and
compiling counterexamples in `Papers/arxiv_1505_04050/Errata.lean`):

1. **Corollary 2.8** (lines 256–270): literally assumes $\tau_D$-Hausdorffness and left
   $K$-completeness, whereas $D^{-1}$-sequential continuity and the initial condition on
   $(f x_0, x_0)$ produce a right $K$-Cauchy sequence requiring right $K$-completeness in the
   conjugate sense (`Papers.arxiv_1505_04050.IsRightKCompleteInv D`) and
   $\tau_{D^{-1}}$-Hausdorffness (`@T2Space X (Metric.weakMetricTopology (dualPremetric D))`),
   repaired in `Papers.arxiv_1505_04050.exists_fixedPt_of_isDInvSequentiallyContinuous`.
2. **Corollary 2.14** (lines 342–356): inherits the literal right-completeness convention of
   Definition 1.8 ($D$-convergence rather than $D^{-1}$-convergence) and leaves the Hausdorff
   topology unspecified; the proof requires `Papers.arxiv_1505_04050.IsRightKCompleteInv D` and
   `@T2Space X (Metric.weakMetricTopology (dualPremetric D))`, repaired in
   `Papers.arxiv_1505_04050.exists_fixedPt_of_subseq_admissible_dual`.
3. **Corollary 2.15** (lines 359–373): condition (ii) requires admissibility along all pairs
   $(x_m, x_n)$ ($m, n \in \mathbb{N}$) of a sequence, which $(C_\alpha, C_\beta)$-admissibility
   need not propagate to non-consecutive iterates $(x_m, x_n)$; repaired in
   `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_symm` by restricting the antecedent
   to consecutive pairs `(u n, u (n + 1))`.
4. **Corollary 2.16** (lines 377–390): takes $\min$ rather than $\max$ in the upper bounds on
   $\beta$ in (i) and (ii) (as also in the final sentence of Remark 2.11, line 298), and requires
   all pairs $(x_m, x_n)$ rather than consecutive pairs in the antecedent of (ii); repaired in
   `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_subseq_both_dirs` with $\max$ on $\beta$
   and consecutive pairs `(u n, u (n + 1))`, `(u (n + 1), u n)`.
5. **Theorem 2.17** (lines 403–417): condition (i) assumes admissibility at $(x_0, f x_0)$ (which
   propagates to `(x_n, x_{n+1})`), whereas condition (ii) assumes `(x_{n+1}, x_n)` in its
   antecedent; both repaired alignments are formalized as
   `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_left` (repaired (ii)
   with `(u n, u (n + 1))`) and
   `Papers.arxiv_1505_04050.exists_fixedPt_of_bicomplete_symmetrize_contraction_right` (repaired (i)
   with `(f x₀, x₀)`).
-/

public section

namespace Papers.arxiv_1505_04050

open PaperLib
open QuasiUniformity

/-! ### $(C_\alpha, C_\beta)$-Admissibility -/

section Admissibility

variable {X : Type*}

/-- A self-map $f : X \to X$ is *$(C_\alpha, C_\beta)$-admissible with respect to $K$* (for
nonnegative weight functions $\alpha, \beta : X \times X \to \mathbb{R}$ and constants
$C_\alpha > 0$, $C_\beta \ge 0$) if $\alpha(x, y) \ge C_\alpha \implies \alpha(fx, fy) \ge
C_\alpha$, $\beta(x, y) \le C_\beta \implies \beta(fx, fy) \le C_\beta$, and
$0 \le C_\beta / C_\alpha < 1 / K$. -/
@[expose] def IsCAlphaBetaAdmissible {X : Type*} (K : ℝ) (f : X → X) (α β : X → X → ℝ)
    (Cα Cβ : ℝ) : Prop :=
  0 < Cα ∧ 0 ≤ Cβ ∧ (∀ x y : X, 0 ≤ α x y) ∧ (∀ x y : X, 0 ≤ β x y) ∧
    (∀ x y : X, Cα ≤ α x y → Cα ≤ α (f x) (f y)) ∧
    (∀ x y : X, β x y ≤ Cβ → β (f x) (f y) ≤ Cβ) ∧
    0 ≤ Cβ / Cα ∧ Cβ / Cα < 1 / K

/-- Definitional unfolding of `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma isCAlphaBetaAdmissible_def (K : ℝ) (f : X → X) (α β : X → X → ℝ) (Cα Cβ : ℝ) :
    IsCAlphaBetaAdmissible K f α β Cα Cβ =
      (0 < Cα ∧ 0 ≤ Cβ ∧ (∀ x y : X, 0 ≤ α x y) ∧ (∀ x y : X, 0 ≤ β x y) ∧
        (∀ x y : X, Cα ≤ α x y → Cα ≤ α (f x) (f y)) ∧
        (∀ x y : X, β x y ≤ Cβ → β (f x) (f y) ≤ Cβ) ∧
        0 ≤ Cβ / Cα ∧ Cβ / Cα < 1 / K) := rfl

/-- Unfolding characterization of `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
@[grind =]
lemma isCAlphaBetaAdmissible_iff {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ} :
    IsCAlphaBetaAdmissible K f α β Cα Cβ ↔
      0 < Cα ∧ 0 ≤ Cβ ∧ (∀ x y : X, 0 ≤ α x y) ∧ (∀ x y : X, 0 ≤ β x y) ∧
        (∀ x y : X, Cα ≤ α x y → Cα ≤ α (f x) (f y)) ∧
        (∀ x y : X, β x y ≤ Cβ → β (f x) (f y) ≤ Cβ) ∧
        0 ≤ Cβ / Cα ∧ Cβ / Cα < 1 / K := Iff.rfl

/-- Strict positivity $0 < C_\alpha$ from `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma IsCAlphaBetaAdmissible.cAlpha_pos {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) : 0 < Cα := h.1

/-- Nonnegativity $0 \le C_\beta$ from `Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma IsCAlphaBetaAdmissible.cBeta_nonneg {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) : 0 ≤ Cβ := h.2.1

/-- Pointwise nonnegativity $0 \le \alpha(x, y)$ from
`Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma IsCAlphaBetaAdmissible.alpha_nonneg {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) (x y : X) : 0 ≤ α x y := h.2.2.1 x y

/-- Pointwise nonnegativity $0 \le \beta(x, y)$ from
`Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma IsCAlphaBetaAdmissible.beta_nonneg {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) (x y : X) : 0 ≤ β x y := h.2.2.2.1 x y

/-- Admissibility preservation $C_\alpha \le \alpha(x, y) \implies C_\alpha \le \alpha(fx, fy)$.
-/
lemma IsCAlphaBetaAdmissible.c1 {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) {x y : X} (hxy : Cα ≤ α x y) :
    Cα ≤ α (f x) (f y) := h.2.2.2.2.1 x y hxy

/-- Admissibility preservation $\beta(x, y) \le C_\beta \implies \beta(fx, fy) \le C_\beta$. -/
lemma IsCAlphaBetaAdmissible.c2 {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) {x y : X} (hxy : β x y ≤ Cβ) :
    β (f x) (f y) ≤ Cβ := h.2.2.2.2.2.1 x y hxy

/-- Nonnegativity $0 \le C_\beta / C_\alpha$ from
`Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma IsCAlphaBetaAdmissible.ratio_nonneg {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) : 0 ≤ Cβ / Cα := h.2.2.2.2.2.2.1

/-- Contraction bound $C_\beta / C_\alpha < 1 / K$ from
`Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
lemma IsCAlphaBetaAdmissible.ratio_lt {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) : Cβ / Cα < 1 / K := h.2.2.2.2.2.2.2

/-- Reversing the arguments of $\alpha$ and $\beta$ preserves
`Papers.arxiv_1505_04050.IsCAlphaBetaAdmissible`. -/
theorem IsCAlphaBetaAdmissible.dual {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) :
    IsCAlphaBetaAdmissible K f (fun x y ↦ α y x) (fun x y ↦ β y x) Cα Cβ :=
  ⟨h.cAlpha_pos, h.cBeta_nonneg, fun x y ↦ h.alpha_nonneg y x, fun x y ↦ h.beta_nonneg y x,
    fun _ _ hxy ↦ h.c1 hxy, fun _ _ hxy ↦ h.c2 hxy, h.ratio_nonneg, h.ratio_lt⟩

/-- Iterated admissibility along orbits: $C_\alpha \le \alpha(x, y)$ implies
$C_\alpha \le \alpha(f^n x, f^n y)$ for all $n \in \mathbb{N}$. -/
theorem IsCAlphaBetaAdmissible.alpha_iterate {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) {x y : X} (hxy : Cα ≤ α x y) :
    ∀ n : ℕ, Cα ≤ α (f^[n] x) (f^[n] y)
  | 0 => hxy
  | n + 1 => by
    simpa only [Function.iterate_succ_apply'] using h.c1 (h.alpha_iterate hxy n)

/-- Iterated admissibility along orbits: $\beta(x, y) \le C_\beta$ implies
$\beta(f^n x, f^n y) \le C_\beta$ for all $n \in \mathbb{N}$. -/
theorem IsCAlphaBetaAdmissible.beta_iterate {K : ℝ} {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (h : IsCAlphaBetaAdmissible K f α β Cα Cβ) {x y : X} (hxy : β x y ≤ Cβ) :
    ∀ n : ℕ, β (f^[n] x) (f^[n] y) ≤ Cβ
  | 0 => hxy
  | n + 1 => by
    simpa only [Function.iterate_succ_apply'] using h.c2 (h.beta_iterate hxy n)

end Admissibility

/-! ### Ratio-Contraction Cauchy Criteria -/

section CauchyCriteria

variable {X : Type*}

/-- Left $K$-Cauchy criterion for ratio contractions: if $(X, D, K)$ is a quasi-pseudometric type
space and a sequence $(x_n)$ satisfies $D(x_n, x_{n+1}) \le \lambda D(x_{n-1}, x_n)$ for all
$n \ge 1$ with $0 \le \lambda < 1/K$, then $(x_n)$ is forward weak-Cauchy for $D$. -/
theorem isLeftKCauchy_of_ratio_contraction {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {x : ℕ → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamK : lam < 1 / K)
    (hstep : ∀ n : ℕ, 1 ≤ n → D (x n) (x (n + 1)) ≤ lam * D (x (n - 1)) (x n)) :
    Metric.IsWeakCauchy D x := by
  rcases lt_or_ge K 1 with hK | hK
  · refine Metric.isWeakCauchy_iff.mpr fun ε hε ↦ ⟨0, fun m n _ _ ↦ ?_⟩
    simpa only [hD.eq_zero_of_lt_one hK (x m) (x n)] using hε
  · have hlam1 : lam < 1 := lt_of_lt_of_le hlamK ((div_le_one hD.pos).mpr hK)
    refine hD.isWeakCauchy_of_step_le_mul hlam0 hlam1 fun n ↦ ?_
    simpa only [Nat.add_sub_cancel] using hstep (n + 1) (Nat.le_add_left 1 n)

/-- Right $K$-Cauchy criterion for ratio contractions: if $(X, D, K)$ is a quasi-pseudometric type
space and a sequence $(x_n)$ satisfies $D(x_{n+1}, x_n) \le \lambda D(x_n, x_{n-1})$ for all
$n \ge 1$ with $0 \le \lambda < 1/K$, then $(x_n)$ is forward weak-Cauchy for `dualPremetric D`. -/
theorem isRightKCauchy_of_ratio_contraction {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {x : ℕ → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamK : lam < 1 / K)
    (hstep : ∀ n : ℕ, 1 ≤ n → D (x (n + 1)) (x n) ≤ lam * D (x n) (x (n - 1))) :
    Metric.IsWeakCauchy (dualPremetric D) x :=
  isLeftKCauchy_of_ratio_contraction hD.dualPremetric hlam0 hlamK fun n hn ↦ by
    simpa only [dualPremetric_apply] using hstep n hn

end CauchyCriteria

/-! ### Private Helpers for Picard Sequences and Contraction Limits -/

section Helpers

variable {X : Type*}

private lemma step_le_ratio_mul {D : X → X → ℝ} (hD_nn : ∀ x y : X, 0 ≤ D x y)
    {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ} (hCα : 0 < Cα)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    {a b : X} (hα : Cα ≤ α a b) (hβ : β a b ≤ Cβ) :
    D (f a) (f b) ≤ (Cβ / Cα) * D a b := by
  have h1 : Cα * D (f a) (f b) ≤ α a b * D (f a) (f b) :=
    mul_le_mul_of_nonneg_right hα (hD_nn (f a) (f b))
  have h2 : α a b * D (f a) (f b) ≤ β a b * D a b := hcontr a b
  have h3 : β a b * D a b ≤ Cβ * D a b := mul_le_mul_of_nonneg_right hβ (hD_nn a b)
  have hle : Cα * D (f a) (f b) ≤ Cβ * D a b := h1.trans (h2.trans h3)
  rw [div_mul_eq_mul_div, le_div_iff₀ hCα, mul_comm]
  exact hle

private lemma picard_isWeakCauchy {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    {x₀ : X} (hα0 : Cα ≤ α x₀ (f x₀)) (hβ0 : β x₀ (f x₀) ≤ Cβ) :
    Metric.IsWeakCauchy D (fun n ↦ f^[n] x₀) := by
  refine isLeftKCauchy_of_ratio_contraction hD hadm.ratio_nonneg hadm.ratio_lt fun n hn ↦ ?_
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hαm : Cα ≤ α (f^[m] x₀) (f^[m + 1] x₀) := by
      simpa only [Function.iterate_succ_apply] using hadm.alpha_iterate hα0 m
    have hβm : β (f^[m] x₀) (f^[m + 1] x₀) ≤ Cβ := by
      simpa only [Function.iterate_succ_apply] using hadm.beta_iterate hβ0 m
    have hstep := step_le_ratio_mul hD.nonneg hadm.cAlpha_pos hcontr hαm hβm
    simpa only [Nat.add_sub_cancel, Function.iterate_succ_apply'] using hstep

private lemma picard_dConverges {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hcomp : Metric.IsWeakComplete D)
    {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    {x₀ : X} (hα0 : Cα ≤ α x₀ (f x₀)) (hβ0 : β x₀ (f x₀) ≤ Cβ) :
    ∃ x : X, DConverges D (fun n ↦ f^[n] x₀) x := by
  have hcauchy := picard_isWeakCauchy hD hadm hcontr hα0 hβ0
  simpa only [dConverges_iff] using (Metric.isWeakComplete_iff.mp hcomp) _ hcauchy

private lemma picard_dConverges_symmetrizeDist {K : ℝ} {D : X → X → ℝ}
    (hD : IsQuasiPseudometricType K D) (hcomp : IsBicomplete D)
    {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    {x₀ : X} (hαf : Cα ≤ α x₀ (f x₀)) (hαb : Cα ≤ α (f x₀) x₀)
    (hβf : β x₀ (f x₀) ≤ Cβ) (hβb : β (f x₀) x₀ ≤ Cβ) :
    ∃ x : X, DConverges (Metric.symmetrizeDist D) (fun n ↦ f^[n] x₀) x := by
  have hleft : Metric.IsWeakCauchy D (fun n ↦ f^[n] x₀) :=
    picard_isWeakCauchy hD hadm hcontr hαf hβf
  have hright : Metric.IsWeakCauchy (dualPremetric D) (fun n ↦ f^[n] x₀) :=
    picard_isWeakCauchy hD.dualPremetric hadm.dual
      (fun x y ↦ by simpa only [dualPremetric_apply] using hcontr y x) hαb hβb
  have hsymm : Metric.IsWeakCauchy (Metric.symmetrizeDist D) (fun n ↦ f^[n] x₀) :=
    Metric.isWeakCauchy_symmetrizeDist_iff.mpr ⟨hleft, hright⟩
  simpa only [dConverges_iff] using
    (Metric.isWeakComplete_iff.mp (isBicomplete_iff.mp hcomp)) _ hsymm

private lemma dConverges_of_le_mul {E : X → X → ℝ} (hE_nn : ∀ a b : X, 0 ≤ E a b)
    {v w : ℕ → X} {x y : X} {lam : ℝ} (hv : DConverges E v x)
    (hle : ∀ k : ℕ, E y (w k) ≤ lam * E x (v k)) : DConverges E w y := by
  rw [dConverges_iff] at hv ⊢
  have hmul : Filter.Tendsto (fun k ↦ lam * E x (v k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hv.const_mul lam
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun k ↦ hE_nn y (w k)) hle

private lemma fixedPt_of_dConverges_symmetrizeDist_contraction {K : ℝ} {D : X → X → ℝ}
    (hD : IsT0QuasiPseudometricType K D) {f : X → X} {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X,
      α x y * Metric.symmetrizeDist D (f x) (f y) ≤ β x y * Metric.symmetrizeDist D x y)
    {x₀ x : X} (hx : DConverges (Metric.symmetrizeDist D) (fun n ↦ f^[n] x₀) x)
    (hlim : ∀ n : ℕ, Cα ≤ α (f^[n] x₀) x ∧ β (f^[n] x₀) x ≤ Cβ) :
    f x = x := by
  have hDs := hD.isQuasiPseudometricType.symmetrizeDist
  have hfx : DConverges (Metric.symmetrizeDist D) (fun n ↦ f^[n + 1] x₀) (f x) := by
    refine dConverges_of_le_mul hDs.nonneg hx (lam := Cβ / Cα) fun n ↦ ?_
    rw [Metric.symmetrizeDist_comm, Function.iterate_succ_apply']
    have hstep := step_le_ratio_mul hDs.nonneg hadm.cAlpha_pos hcontr (hlim n).1 (hlim n).2
    simpa only [Metric.symmetrizeDist_comm D (f^[n] x₀) x] using hstep
  exact hD.dConverges_symmetrizeDist_unique hfx (hx.shift 1)

end Helpers

/-! ### Fixed Point Theorems under Sequential Continuity -/

section SequentiallyContinuousFixedPoints

variable {X : Type*}

/-- Fixed point theorem for $(C_\alpha, C_\beta)$-admissible $(\alpha, \beta)$-contractions that
are $D$-sequentially continuous on a Hausdorff left $K$-complete $T_0$-quasi-pseudometric type
space. -/
theorem exists_fixedPt_of_isDSequentiallyContinuous
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hT2 : @T2Space X (Metric.weakMetricTopology D))
    (hcomp : Metric.IsWeakComplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hcont : IsDSequentiallyContinuous D D f)
    (hinit : ∃ x₀ : X, Cα ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ Cβ) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  obtain ⟨x, hx⟩ := picard_dConverges hD.isQuasiPseudometricType hcomp hadm hcontr hα0 hβ0
  have hfx : DConverges D (fun n ↦ f^[n + 1] x₀) (f x) := by
    have hcomp_eq : (fun n ↦ f^[n + 1] x₀) = f ∘ (fun n ↦ f^[n] x₀) :=
      funext fun n ↦ Function.iterate_succ_apply' f n x₀
    rw [hcomp_eq]
    exact hcont hx
  have huniq := hD.isQuasiPseudometricType.t2Space_weakMetricTopology_iff.mp hT2
  exact ⟨x, huniq (fun n ↦ f^[n + 1] x₀) (f x) x hfx (hx.shift 1)⟩

/-- Dual fixed point theorem for $(C_\alpha, C_\beta)$-admissible $(\alpha, \beta)$-contractions
that are $D^{-1}$-sequentially continuous on a $\tau_{D^{-1}}$-Hausdorff right $K$-complete
(conjugate sense) $T_0$-quasi-pseudometric type space. -/
theorem exists_fixedPt_of_isDInvSequentiallyContinuous
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hT2 : @T2Space X (Metric.weakMetricTopology (dualPremetric D)))
    (hcomp : IsRightKCompleteInv D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hcont : IsDSequentiallyContinuous (dualPremetric D) (dualPremetric D) f)
    (hinit : ∃ x₀ : X, Cα ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ Cβ) :
    ∃ x : X, f x = x :=
  exists_fixedPt_of_isDSequentiallyContinuous hD.dualPremetric hT2
    (isRightKCompleteInv_iff.mp hcomp) hadm.dual
    (fun x y ↦ by simpa only [dualPremetric_apply] using hcontr y x) hcont hinit

/-- Fixed point theorem on a bicomplete $T_0$-quasi-pseudometric type space for a
$D^s$-sequentially continuous $(C_\alpha, C_\beta)$-admissible contraction admitting a seed $x_0$
satisfying the admissibility bounds in both directions $(x_0, f x_0)$ and $(f x_0, x_0)$. -/
theorem exists_fixedPt_of_bicomplete_both_dirs
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hcomp : IsBicomplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hcont : IsDSequentiallyContinuous (Metric.symmetrizeDist D) (Metric.symmetrizeDist D) f)
    (hinit : ∃ x₀ : X, Cα ≤ α x₀ (f x₀) ∧ Cα ≤ α (f x₀) x₀ ∧
      β x₀ (f x₀) ≤ Cβ ∧ β (f x₀) x₀ ≤ Cβ) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hαf, hαb, hβf, hβb⟩ := hinit
  obtain ⟨x, hx⟩ := picard_dConverges_symmetrizeDist hD.isQuasiPseudometricType hcomp hadm hcontr
    hαf hαb hβf hβb
  have hfx : DConverges (Metric.symmetrizeDist D) (fun n ↦ f^[n + 1] x₀) (f x) := by
    have hcomp_eq : (fun n ↦ f^[n + 1] x₀) = f ∘ (fun n ↦ f^[n] x₀) :=
      funext fun n ↦ Function.iterate_succ_apply' f n x₀
    rw [hcomp_eq]
    exact hcont hx
  exact ⟨x, hD.dConverges_symmetrizeDist_unique hfx (hx.shift 1)⟩

/-- Fixed point theorem on a bicomplete $T_0$-quasi-pseudometric type space for a
$D^s$-sequentially continuous $(C_\alpha, C_\beta)$-admissible contraction with symmetric weight
functions $\alpha$ and $\beta$. -/
theorem exists_fixedPt_of_bicomplete_symm
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hcomp : IsBicomplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hcont : IsDSequentiallyContinuous (Metric.symmetrizeDist D) (Metric.symmetrizeDist D) f)
    (hinit : ∃ x₀ : X, Cα ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ Cβ)
    (hαsymm : ∀ a b : X, α a b = α b a)
    (hβsymm : ∀ a b : X, β a b = β b a) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  exact exists_fixedPt_of_bicomplete_both_dirs hD hcomp hadm hcontr hcont
    ⟨x₀, hα0, by rwa [hαsymm], hβ0, by rwa [hβsymm]⟩

end SequentiallyContinuousFixedPoints

/-! ### Fixed Point Theorems via Subsequence Admissibility and Symmetrized Contractions -/

section SubsequenceAdmissibleFixedPoints

variable {X : Type*}

/-- Fixed point theorem on a Hausdorff left $K$-complete $T_0$-quasi-pseudometric type space when
$D$-sequential continuity is replaced by subsequence admissibility along $D$-convergent
sequences. -/
theorem exists_fixedPt_of_subseq_admissible
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hT2 : @T2Space X (Metric.weakMetricTopology D))
    (hcomp : Metric.IsWeakComplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hinit : ∃ x₀ : X, Cα ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ Cβ)
    (hsub : ∀ (u : ℕ → X) (x : X),
      (∀ n ≥ 1, Cα ≤ α (u n) (u (n + 1)) ∧ β (u n) (u (n + 1)) ≤ Cβ) →
      DConverges D u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, Cα ≤ α x (u (φ k)) ∧ β x (u (φ k)) ≤ Cβ) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  obtain ⟨x, hx⟩ := picard_dConverges hD.isQuasiPseudometricType hcomp hadm hcontr hα0 hβ0
  have hseq : ∀ n ≥ 1, Cα ≤ α (f^[n] x₀) (f^[n + 1] x₀) ∧ β (f^[n] x₀) (f^[n + 1] x₀) ≤ Cβ :=
    fun n _ ↦ by
      simpa only [Function.iterate_succ_apply] using
        ⟨hadm.alpha_iterate hα0 n, hadm.beta_iterate hβ0 n⟩
  obtain ⟨φ, hφ, hφ_adm⟩ := hsub (fun n ↦ f^[n] x₀) x hseq hx
  have hfx : DConverges D (fun k ↦ f^[φ k + 1] x₀) (f x) := by
    refine dConverges_of_le_mul hD.nonneg (hx.subseq hφ.tendsto_atTop) (lam := Cβ / Cα) fun k ↦ ?_
    rw [Function.iterate_succ_apply']
    exact step_le_ratio_mul hD.nonneg hadm.cAlpha_pos hcontr (hφ_adm k).1 (hφ_adm k).2
  have hx' : DConverges D (fun k ↦ f^[φ k + 1] x₀) x := (hx.shift 1).subseq hφ.tendsto_atTop
  have huniq := hD.isQuasiPseudometricType.t2Space_weakMetricTopology_iff.mp hT2
  exact ⟨x, huniq (fun k ↦ f^[φ k + 1] x₀) (f x) x hfx hx'⟩

/-- Dual fixed point theorem on a $\tau_{D^{-1}}$-Hausdorff right $K$-complete (conjugate sense)
$T_0$-quasi-pseudometric type space via subsequence admissibility along $D^{-1}$-convergent
sequences. -/
theorem exists_fixedPt_of_subseq_admissible_dual
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hT2 : @T2Space X (Metric.weakMetricTopology (dualPremetric D)))
    (hcomp : IsRightKCompleteInv D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hinit : ∃ x₀ : X, Cα ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ Cβ)
    (hsub : ∀ (u : ℕ → X) (x : X),
      (∀ n ≥ 1, Cα ≤ α (u (n + 1)) (u n) ∧ β (u (n + 1)) (u n) ≤ Cβ) →
      DConverges (dualPremetric D) u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, Cα ≤ α (u (φ k)) x ∧ β (u (φ k)) x ≤ Cβ) :
    ∃ x : X, f x = x :=
  exists_fixedPt_of_subseq_admissible hD.dualPremetric hT2 (isRightKCompleteInv_iff.mp hcomp)
    hadm.dual (fun x y ↦ by simpa only [dualPremetric_apply] using hcontr y x) hinit hsub

/-- Fixed point theorem on a bicomplete $T_0$-quasi-pseudometric type space via subsequence
admissibility along $D^s$-convergent sequences for a seed $x_0$ satisfying the admissibility
bounds in both directions $(f x_0, x_0)$ and $(x_0, f x_0)$. -/
theorem exists_fixedPt_of_bicomplete_subseq_both_dirs
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hcomp : IsBicomplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hinit : ∃ x₀ : X, Cα ≤ min (α (f x₀) x₀) (α x₀ (f x₀)) ∧
      max (β (f x₀) x₀) (β x₀ (f x₀)) ≤ Cβ)
    (hsub : ∀ (u : ℕ → X) (x : X),
      (∀ n : ℕ, Cα ≤ min (α (u (n + 1)) (u n)) (α (u n) (u (n + 1))) ∧
        max (β (u (n + 1)) (u n)) (β (u n) (u (n + 1))) ≤ Cβ) →
      DConverges (Metric.symmetrizeDist D) u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k : ℕ, Cα ≤ min (α x (u (φ k))) (α (u (φ k)) x) ∧
          max (β x (u (φ k))) (β (u (φ k)) x) ≤ Cβ) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  have hαb : Cα ≤ α (f x₀) x₀ := hα0.trans (min_le_left _ _)
  have hαf : Cα ≤ α x₀ (f x₀) := hα0.trans (min_le_right _ _)
  have hβb : β (f x₀) x₀ ≤ Cβ := (le_max_left _ _).trans hβ0
  have hβf : β x₀ (f x₀) ≤ Cβ := (le_max_right _ _).trans hβ0
  obtain ⟨x, hx⟩ := picard_dConverges_symmetrizeDist hD.isQuasiPseudometricType hcomp hadm hcontr
    hαf hαb hβf hβb
  have hseq : ∀ n : ℕ,
      Cα ≤ min (α (f^[n + 1] x₀) (f^[n] x₀)) (α (f^[n] x₀) (f^[n + 1] x₀)) ∧
        max (β (f^[n + 1] x₀) (f^[n] x₀)) (β (f^[n] x₀) (f^[n + 1] x₀)) ≤ Cβ := fun n ↦ by
    simpa only [Function.iterate_succ_apply] using
      ⟨le_min (hadm.alpha_iterate hαb n) (hadm.alpha_iterate hαf n),
        max_le (hadm.beta_iterate hβb n) (hadm.beta_iterate hβf n)⟩
  obtain ⟨φ, hφ, hφ_adm⟩ := hsub (fun n ↦ f^[n] x₀) x hseq hx
  have hDs := hD.isQuasiPseudometricType.symmetrizeDist
  have hfx : DConverges (Metric.symmetrizeDist D) (fun k ↦ f^[φ k + 1] x₀) (f x) := by
    refine dConverges_of_le_mul hDs.nonneg (hx.subseq hφ.tendsto_atTop) (lam := Cβ / Cα) fun k ↦ ?_
    rw [Function.iterate_succ_apply', Metric.symmetrizeDist_apply]
    have h1 := (step_le_ratio_mul hD.nonneg hadm.cAlpha_pos hcontr
      ((hφ_adm k).1.trans (min_le_left _ _)) ((le_max_left _ _).trans (hφ_adm k).2)).trans
      (mul_le_mul_of_nonneg_left (Metric.le_symmetrizeDist_left D x (f^[φ k] x₀))
        hadm.ratio_nonneg)
    have h2 := (step_le_ratio_mul hD.nonneg hadm.cAlpha_pos hcontr
      ((hφ_adm k).1.trans (min_le_right _ _)) ((le_max_right _ _).trans (hφ_adm k).2)).trans
      (mul_le_mul_of_nonneg_left (Metric.le_symmetrizeDist_right D x (f^[φ k] x₀))
        hadm.ratio_nonneg)
    exact max_le h1 h2
  exact ⟨x, hD.dConverges_symmetrizeDist_unique hfx ((hx.shift 1).subseq hφ.tendsto_atTop)⟩

/-- Fixed point theorem on a bicomplete $T_0$-quasi-pseudometric type space via subsequence
admissibility along $D^s$-convergent sequences with symmetric weight functions $\alpha$ and
$\beta$. -/
theorem exists_fixedPt_of_bicomplete_subseq_symm
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hcomp : IsBicomplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X, α x y * D (f x) (f y) ≤ β x y * D x y)
    (hinit : ∃ x₀ : X, Cα ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ Cβ)
    (hsub : ∀ (u : ℕ → X) (x : X),
      (∀ n : ℕ, Cα ≤ α (u n) (u (n + 1)) ∧ β (u n) (u (n + 1)) ≤ Cβ) →
      DConverges (Metric.symmetrizeDist D) u x →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, Cα ≤ α x (u (φ k)) ∧ β x (u (φ k)) ≤ Cβ)
    (hαsymm : ∀ a b : X, α a b = α b a)
    (hβsymm : ∀ a b : X, β a b = β b a) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  refine exists_fixedPt_of_bicomplete_subseq_both_dirs hD hcomp hadm hcontr
    ⟨x₀, le_min (by rwa [hαsymm]) hα0, max_le (by rwa [hβsymm]) hβ0⟩ fun u x hu hx ↦ ?_
  have hu' : ∀ n : ℕ, Cα ≤ α (u n) (u (n + 1)) ∧ β (u n) (u (n + 1)) ≤ Cβ := fun n ↦
    ⟨(hu n).1.trans (min_le_right _ _), (le_max_right _ _).trans (hu n).2⟩
  obtain ⟨φ, hφ, hφ_adm⟩ := hsub u x hu' hx
  refine ⟨φ, hφ, fun k ↦ ⟨le_min (hφ_adm k).1 ?_, max_le (hφ_adm k).2 ?_⟩⟩
  · simpa only [hαsymm] using (hφ_adm k).1
  · simpa only [hβsymm] using (hφ_adm k).2

/-- Fixed point theorem on a bicomplete $T_0$-quasi-pseudometric type space for a symmetrized
$D^s$-contraction when the initial seed condition `(x₀, f x₀)` matches the consecutive-iterate
order `(u n, u (n + 1))` in the convergence-admissibility hypothesis. -/
theorem exists_fixedPt_of_bicomplete_symmetrize_contraction_left
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hcomp : IsBicomplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X,
      α x y * Metric.symmetrizeDist D (f x) (f y) ≤ β x y * Metric.symmetrizeDist D x y)
    (hinit : ∃ x₀ : X, Cα ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ Cβ)
    (hsub : ∀ (u : ℕ → X) (x : X),
      (∀ n : ℕ, Cα ≤ α (u n) (u (n + 1)) ∧ β (u n) (u (n + 1)) ≤ Cβ) →
      DConverges (Metric.symmetrizeDist D) u x →
      ∀ n : ℕ, Cα ≤ α (u n) x ∧ β (u n) x ≤ Cβ) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  obtain ⟨x, hx⟩ := picard_dConverges hD.isQuasiPseudometricType.symmetrizeDist
    (isBicomplete_iff.mp hcomp) hadm hcontr hα0 hβ0
  have hseq : ∀ n : ℕ, Cα ≤ α (f^[n] x₀) (f^[n + 1] x₀) ∧ β (f^[n] x₀) (f^[n + 1] x₀) ≤ Cβ :=
    fun n ↦ by
      simpa only [Function.iterate_succ_apply] using
        ⟨hadm.alpha_iterate hα0 n, hadm.beta_iterate hβ0 n⟩
  exact ⟨x, fixedPt_of_dConverges_symmetrizeDist_contraction hD hadm hcontr hx
    (hsub (fun n ↦ f^[n] x₀) x hseq hx)⟩

/-- Fixed point theorem on a bicomplete $T_0$-quasi-pseudometric type space for a symmetrized
$D^s$-contraction when the initial seed condition `(f x₀, x₀)` matches the consecutive-iterate
order `(u (n + 1), u n)` in the convergence-admissibility hypothesis. -/
theorem exists_fixedPt_of_bicomplete_symmetrize_contraction_right
    {K : ℝ} {D : X → X → ℝ} {f : X → X}
    {α β : X → X → ℝ} {Cα Cβ : ℝ}
    (hD : IsT0QuasiPseudometricType K D)
    (hcomp : IsBicomplete D)
    (hadm : IsCAlphaBetaAdmissible K f α β Cα Cβ)
    (hcontr : ∀ x y : X,
      α x y * Metric.symmetrizeDist D (f x) (f y) ≤ β x y * Metric.symmetrizeDist D x y)
    (hinit : ∃ x₀ : X, Cα ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ Cβ)
    (hsub : ∀ (u : ℕ → X) (x : X),
      (∀ n : ℕ, Cα ≤ α (u (n + 1)) (u n) ∧ β (u (n + 1)) (u n) ≤ Cβ) →
      DConverges (Metric.symmetrizeDist D) u x →
      ∀ n : ℕ, Cα ≤ α (u n) x ∧ β (u n) x ≤ Cβ) :
    ∃ x : X, f x = x := by
  obtain ⟨x₀, hα0, hβ0⟩ := hinit
  have hcontr_dual : ∀ x y : X,
      α y x * Metric.symmetrizeDist D (f x) (f y) ≤ β y x * Metric.symmetrizeDist D x y :=
    fun x y ↦ by simpa only [Metric.symmetrizeDist_comm D] using hcontr y x
  obtain ⟨x, hx⟩ := picard_dConverges hD.isQuasiPseudometricType.symmetrizeDist
    (isBicomplete_iff.mp hcomp) hadm.dual hcontr_dual hα0 hβ0
  have hseq : ∀ n : ℕ, Cα ≤ α (f^[n + 1] x₀) (f^[n] x₀) ∧ β (f^[n + 1] x₀) (f^[n] x₀) ≤ Cβ :=
    fun n ↦ by
      simpa only [Function.iterate_succ_apply] using
        ⟨hadm.alpha_iterate hα0 n, hadm.beta_iterate hβ0 n⟩
  exact ⟨x, fixedPt_of_dConverges_symmetrizeDist_contraction hD hadm hcontr hx
    (hsub (fun n ↦ f^[n] x₀) x hseq hx)⟩

end SubsequenceAdmissibleFixedPoints

end Papers.arxiv_1505_04050
