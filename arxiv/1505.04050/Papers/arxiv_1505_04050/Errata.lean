module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yaé Ulrich Gaba, "$(C_\alpha,C_\beta)$-admissible functions in quasi-pseudometric type spaces",
arXiv:1505.04050v1 (2015-05-15), https://arxiv.org/abs/1505.04050, Sohag J. Math. 2(2), 51-55.
Original paper copyright (c) 2015 Yaé Ulrich Gaba, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1505_04050.FixedPoint

import Mathlib.Tactic

/-!
# Section 2 Counterexamples and Statement Discrepancies (`arXiv:1505.04050v1`)

This module constructs concrete, genuine-carrier counterexamples for all five compiled Section 2
statement discrepancies in Yaé Ulrich Gaba, *$(C_\alpha, C_\beta)$-admissible functions in
quasi-pseudometric type spaces* (`arXiv:1505.04050v1`, 2015-05-15; Sohag J. Math. 2(2), 51–55).
Each counterexample satisfies every standing and local assumption of the corresponding printed
statement in `main.tex` while admitting no fixed point.

## Main declarations

- `Papers.arxiv_1505_04050.erratumNatDist`, `Papers.arxiv_1505_04050.erratumNatDist_def`,
  `Papers.arxiv_1505_04050.erratumNatDist_apply`,
  `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_one_erratumNatDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_erratumNatDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_dual_erratumNatDist`,
  `Papers.arxiv_1505_04050.isWeakComplete_erratumNatDist`,
  `Papers.arxiv_1505_04050.isBicomplete_erratumNatDist`: asymmetric $K = 1$
  $T_0$-quasi-pseudometric on $\mathbb{N}$ whose forward topology is discrete (hence left-complete
  and Hausdorff) and whose conjugate topology is Hausdorff, while $n \mapsto n$ is right-Cauchy
  without a $D^{-1}$-limit.
- `Papers.arxiv_1505_04050.erratum_cor2_8_leftComplete_counterexample`: refutes the literal
  left-complete $\tau_D$-Hausdorff statement of Corollary 2.8 on
  $(\mathbb{N}, \text{erratumNatDist})$.
- `Papers.arxiv_1505_04050.erratumSumDist`, `Papers.arxiv_1505_04050.erratumSumDist_def`,
  `Papers.arxiv_1505_04050.erratumSumDist_apply`,
  `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_one_erratumSumDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_erratumSumDist`,
  `Papers.arxiv_1505_04050.isRightKCompleteInv_erratumSumDist`,
  `Papers.arxiv_1505_04050.not_t2Space_weakMetricTopology_dual_erratumSumDist`,
  `Papers.arxiv_1505_04050.erratum_cor2_8_not_dualT2_counterexample`: $K = 1$ space on
  $\mathbb{N} \oplus \mathrm{Bool}$ that is right $K$-complete (conjugate sense) and
  $\tau_D$-Hausdorff, yet fails $\tau_{D^{-1}}$-Hausdorffness and Corollary 2.8.
- `Papers.arxiv_1505_04050.erratumOptDist`, `Papers.arxiv_1505_04050.erratumOptDist_def`,
  `Papers.arxiv_1505_04050.erratumOptDist_apply`,
  `Papers.arxiv_1505_04050.isT0QuasiPseudometricType_one_erratumOptDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_erratumOptDist`,
  `Papers.arxiv_1505_04050.t2Space_weakMetricTopology_dual_erratumOptDist`,
  `Papers.arxiv_1505_04050.isRightKCompleteLit_erratumOptDist`,
  `Papers.arxiv_1505_04050.erratum_cor2_14_rightCompleteLit_counterexample`,
  `Papers.arxiv_1505_04050.erratum_cor2_14_not_dualT2_counterexample`: counterexamples to
  Corollary 2.14 under literal right-completeness (Definition 1.8) on `Option ℕ` and without
  $\tau_{D^{-1}}$-Hausdorffness on $\mathbb{N} \oplus \mathrm{Bool}$.
- `Papers.arxiv_1505_04050.erratum_cor2_15_allPairs_counterexample`: symmetric
  $(\mathbb{R}, \mathrm{dist})$ counterexample to Corollary 2.15 showing that all-pairs
  subsequence admissibility (ii) fails to detect the Picard orbit $x_n = 2^{-n}$.
- `Papers.arxiv_1505_04050.erratum_cor2_16_allPairs_counterexample`,
  `Papers.arxiv_1505_04050.erratum_cor2_16_minBeta_counterexample`: counterexamples to
  Corollary 2.16 (both for all-pairs subsequence admissibility on $\mathbb{R}$ and for $\min$ on
  $\beta$ on $\mathbb{N}$, which also refutes the final sentence of Remark 2.11).
- `Papers.arxiv_1505_04050.erratum_thm2_17_reversedOrder_counterexample`:
  $(\mathbb{R}, \mathrm{dist})$ counterexample to Theorem 2.17 caused by the reversed pair order
  $(x_{n+1}, x_n)$ in condition (ii) relative to the seed $(x_0, fx_0)$ in condition (i).

## Source correspondence

- `main.tex`, Section 2 (compiled numbering includes `Proof.` environments sharing the `dfn`
  counter after Theorem 2.6):
  - **Corollary 2.8** (lines 256–270):
    `Papers.arxiv_1505_04050.erratum_cor2_8_leftComplete_counterexample`,
    `Papers.arxiv_1505_04050.erratum_cor2_8_not_dualT2_counterexample`.
  - **Remark 2.11** (final sentence, line 298):
    `Papers.arxiv_1505_04050.erratum_cor2_16_minBeta_counterexample`.
  - **Corollary 2.14** (lines 342–356, with Definition 1.8 lines 140–142):
    `Papers.arxiv_1505_04050.erratum_cor2_14_rightCompleteLit_counterexample`,
    `Papers.arxiv_1505_04050.erratum_cor2_14_not_dualT2_counterexample`.
  - **Corollary 2.15** (lines 359–373):
    `Papers.arxiv_1505_04050.erratum_cor2_15_allPairs_counterexample`.
  - **Corollary 2.16** (lines 377–390):
    `Papers.arxiv_1505_04050.erratum_cor2_16_allPairs_counterexample`,
    `Papers.arxiv_1505_04050.erratum_cor2_16_minBeta_counterexample`.
  - **Theorem 2.17** (lines 403–417):
    `Papers.arxiv_1505_04050.erratum_thm2_17_reversedOrder_counterexample`.

## Implementation notes

Each of the five Section 2 statement discrepancies in `main.tex` (documented in `README.md`,
`## Formalization Notes`) is witnessed below by compiling counterexamples on genuine carriers
(`ℕ`, `ℕ ⊕ Bool`, `Option ℕ`, and `ℝ`):
1. Corollary 2.8 (lines 256–270): fails under left $K$-completeness even when both $\tau_D$ and
   $\tau_{D^{-1}}$ are Hausdorff and the space is bicomplete; also fails under conjugate right
   $K$-completeness and $\tau_D$-Hausdorffness if $\tau_{D^{-1}}$ is not Hausdorff.
2. Corollary 2.14 (lines 342–356): fails under the literal right-completeness convention of
   Definition 1.8 even when both $\tau_D$ and $\tau_{D^{-1}}$ are Hausdorff; also fails under
   conjugate right $K$-completeness and $\tau_D$-Hausdorffness without
   $\tau_{D^{-1}}$-Hausdorffness.
3. Corollary 2.15 (lines 359–373): condition (ii) requires all-pairs admissibility `(u m, u n)`
   rather than consecutive pairs `(u n, u (n + 1))`.
4. Corollary 2.16 (lines 377–390) and Remark 2.11 (line 298): use $\min$ rather than $\max$ in the
   upper bounds on $\beta$, and Corollary 2.16(ii) uses all pairs `(u m, u n)`.
5. Theorem 2.17 (lines 403–417): condition (ii) reverses the consecutive-pair order to
   `(u (n + 1), u n)` while condition (i) seeds `(x₀, f x₀)`.
-/

public section

namespace Papers.arxiv_1505_04050

open PaperLib
open QuasiUniformity

/-! ### Shared Convergence and Separation Helpers -/

section Helpers

private lemma dConverges_of_eventually_eq {X : Type*} {E : X → X → ℝ} (hE : IsPremetric E)
    {u : ℕ → X} {x : X} {N : ℕ} (hconst : ∀ n ≥ N, u n = x) : DConverges E u x :=
  hE.dConverges_iff_eps.mpr fun ε hε ↦ ⟨N, fun n hn ↦ by rw [hconst n hn, hE.self]; exact hε⟩

private lemma t2Space_of_dConverges_eventually_eq {X : Type*} {K : ℝ} {E : X → X → ℝ}
    (hE : IsQuasiPseudometricType K E)
    (hevent : ∀ (u : ℕ → X) (x : X), DConverges E u x → ∃ N : ℕ, ∀ n ≥ N, u n = x) :
    @T2Space X (Metric.weakMetricTopology E) :=
  hE.t2Space_weakMetricTopology_iff.mpr fun u a b ha hb ↦ by
    obtain ⟨Na, hNa⟩ := hevent u a ha
    obtain ⟨Nb, hNb⟩ := hevent u b hb
    exact (hNa (max Na Nb) (le_max_left Na Nb)).symm.trans (hNb (max Na Nb) (le_max_right Na Nb))

private lemma pow_half_sub_pow_half_ge_succ {a b : ℕ} (hab : a < b) :
    (1 / 2 : ℝ) ^ (a + 1) ≤ (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
  have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  have hsucc : (1 / 2 : ℝ) ^ (a + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by rw [pow_succ']
  linarith

end Helpers

/-! ### Asymmetric Distance on `ℕ` and Corollary 2.8 Counterexample -/

section NatDist

/-- Asymmetric distance on $\mathbb{N}$ sending $(m, n)$ to $0$ if $m = n$, $1$ if $m < n$, and
$2^{-n} - 2^{-m}$ if $n < m$. -/
@[expose] noncomputable def erratumNatDist (m n : ℕ) : ℝ :=
  if m = n then 0 else if m < n then 1 else (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m

/-- Definitional unfolding of `Papers.arxiv_1505_04050.erratumNatDist`. -/
lemma erratumNatDist_def (m n : ℕ) :
    erratumNatDist m n =
      if m = n then 0 else if m < n then 1 else (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.erratumNatDist`. -/
@[simp, grind =]
lemma erratumNatDist_apply (m n : ℕ) :
    erratumNatDist m n =
      if m = n then 0 else if m < n then 1 else (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m := rfl

private lemma erratumNatDist_self (m : ℕ) : erratumNatDist m m = 0 := by
  simp [erratumNatDist_apply]

private lemma erratumNatDist_of_lt {m n : ℕ} (h : m < n) : erratumNatDist m n = 1 := by
  rw [erratumNatDist_apply]
  split_ifs <;> first | rfl | omega

private lemma erratumNatDist_of_gt {m n : ℕ} (h : n < m) :
    erratumNatDist m n = (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ m := by
  rw [erratumNatDist_apply]
  split_ifs <;> first | rfl | omega

private lemma erratumNatDist_nonneg (m n : ℕ) : 0 ≤ erratumNatDist m n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [erratumNatDist_of_lt hlt]; norm_num
  · rw [erratumNatDist_self]
  · rw [erratumNatDist_of_gt hgt]
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hgt.le
    linarith

private lemma erratumNatDist_le_one (m n : ℕ) : erratumNatDist m n ≤ 1 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [erratumNatDist_of_lt hlt]
  · rw [erratumNatDist_self]; norm_num
  · rw [erratumNatDist_of_gt hgt]
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith

private lemma erratumNatDist_eq_zero_iff (m n : ℕ) : erratumNatDist m n = 0 ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ erratumNatDist_self m⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [erratumNatDist_of_lt hlt] at h; norm_num at h
  · rw [erratumNatDist_of_gt hgt] at h
    have hpow := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hgt
    linarith

private lemma erratumNatDist_succ_succ_of_gt {m n : ℕ} (h : n < m) :
    erratumNatDist (m + 1) (n + 1) = (1 / 2 : ℝ) * erratumNatDist m n := by
  rw [erratumNatDist_of_gt (Nat.succ_lt_succ h), erratumNatDist_of_gt h, pow_succ', pow_succ']
  ring

private lemma erratumNatDist_triangle (m k n : ℕ) :
    erratumNatDist m n ≤ erratumNatDist m k + erratumNatDist k n := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [erratumNatDist_of_lt hmn]
    rcases lt_or_ge m k with hmk | hkm
    · rw [erratumNatDist_of_lt hmk]; linarith [erratumNatDist_nonneg k n]
    · rw [erratumNatDist_of_lt (lt_of_le_of_lt hkm hmn)]; linarith [erratumNatDist_nonneg m k]
  · rw [erratumNatDist_self]
    exact add_nonneg (erratumNatDist_nonneg m k) (erratumNatDist_nonneg k m)
  · rw [erratumNatDist_of_gt hnm]
    rcases lt_or_ge m k with hmk | hkm
    · rw [erratumNatDist_of_lt hmk]
      have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith [erratumNatDist_nonneg k n]
    · rcases lt_or_ge k n with hkn | hnk
      · rw [erratumNatDist_of_lt hkn]
        have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        linarith [erratumNatDist_nonneg m k]
      · rcases eq_or_lt_of_le hkm with rfl | hkm'
        · rw [erratumNatDist_self, zero_add, erratumNatDist_of_gt hnm]
        · rcases eq_or_lt_of_le hnk with rfl | hnk'
          · rw [erratumNatDist_self, add_zero, erratumNatDist_of_gt hnm]
          · rw [erratumNatDist_of_gt hkm', erratumNatDist_of_gt hnk']; linarith

private lemma erratumNatDist_pow_le_of_ne {m n : ℕ} (hne : m ≠ n) :
    (1 / 2 : ℝ) ^ m ≤ erratumNatDist m n := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [erratumNatDist_of_lt hlt]; exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [erratumNatDist_of_gt hgt]
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith

private lemma symmetrizeDist_erratumNatDist_eq (m n : ℕ) :
    Metric.symmetrizeDist erratumNatDist m n = if m = n then 0 else 1 := by
  rw [Metric.symmetrizeDist_apply]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h1 := erratumNatDist_of_lt hlt
    have h2 := erratumNatDist_le_one n m
    simp only [hlt.ne, ↓reduceIte]
    exact le_antisymm (max_le (h1 ▸ le_rfl) h2) (h1 ▸ le_max_left _ _)
  · simp
  · have h1 := erratumNatDist_of_lt hgt
    have h2 := erratumNatDist_le_one m n
    simp only [hgt.ne', ↓reduceIte]
    exact le_antisymm (max_le h2 (h1 ▸ le_rfl)) (h1 ▸ le_max_right _ _)

/-- `Papers.arxiv_1505_04050.erratumNatDist` is a $T_0$-quasi-pseudometric type on $\mathbb{N}$
with constant $K = 1$. -/
theorem isT0QuasiPseudometricType_one_erratumNatDist :
    IsT0QuasiPseudometricType 1 erratumNatDist :=
  IsT0QuasiPseudometricType.of_eq_zero_iff
    (isQuasiPseudometricType_one_iff.mpr
      ⟨isPremetric_iff.mpr ⟨erratumNatDist_nonneg, erratumNatDist_self⟩,
        fun x y z ↦ erratumNatDist_triangle x y z⟩)
    erratumNatDist_eq_zero_iff

private lemma dConverges_erratumNatDist_iff {u : ℕ → ℕ} {x : ℕ} :
    DConverges erratumNatDist u x ↔ ∃ N : ℕ, ∀ n ≥ N, u n = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨N, hN⟩ ↦
    dConverges_of_eventually_eq isT0QuasiPseudometricType_one_erratumNatDist.isPremetric hN⟩
  obtain ⟨N, hN⟩ :=
    (isT0QuasiPseudometricType_one_erratumNatDist.isPremetric.dConverges_iff_eps.mp hx)
      ((1 / 2 : ℝ) ^ x) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hne
  linarith [erratumNatDist_pow_le_of_ne (Ne.symm hne), hN n hn]

/-- The forward topology `Metric.weakMetricTopology erratumNatDist` on $\mathbb{N}$ is Hausdorff
(`T2Space`). -/
theorem t2Space_weakMetricTopology_erratumNatDist :
    @T2Space ℕ (Metric.weakMetricTopology erratumNatDist) :=
  t2Space_of_dConverges_eventually_eq
    isT0QuasiPseudometricType_one_erratumNatDist.isQuasiPseudometricType
    fun _ _ ↦ dConverges_erratumNatDist_iff.mp

/-- The conjugate topology `Metric.weakMetricTopology (dualPremetric erratumNatDist)` on
$\mathbb{N}$ is Hausdorff (`T2Space`). -/
theorem t2Space_weakMetricTopology_dual_erratumNatDist :
    @T2Space ℕ (Metric.weakMetricTopology (dualPremetric erratumNatDist)) := by
  refine isT0QuasiPseudometricType_one_erratumNatDist.dualPremetric.isQuasiPseudometricType
    |>.t2Space_weakMetricTopology_iff.mpr fun u a b ha hb ↦ ?_
  by_contra hab
  have hcase : ∀ x y : ℕ, x < y →
      DConverges (dualPremetric erratumNatDist) u x →
      DConverges (dualPremetric erratumNatDist) u y → False := fun x y hxy hx hy ↦ by
    have hε : 0 < (1 / 2 : ℝ) ^ x - (1 / 2 : ℝ) ^ y :=
      sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hxy)
    have hpre := isT0QuasiPseudometricType_one_erratumNatDist.dualPremetric.isPremetric
    obtain ⟨Nx, hNx⟩ := (hpre.dConverges_iff_eps.mp hx) _ hε
    obtain ⟨Ny, hNy⟩ := (hpre.dConverges_iff_eps.mp hy) 1 zero_lt_one
    let N := max Nx Ny
    have hxN : erratumNatDist (u N) x < (1 / 2 : ℝ) ^ x - (1 / 2 : ℝ) ^ y := by
      simpa only [dualPremetric_apply] using hNx N (le_max_left Nx Ny)
    have hyN : erratumNatDist (u N) y < 1 := by
      simpa only [dualPremetric_apply] using hNy N (le_max_right Nx Ny)
    have hy_le : y ≤ u N := by
      by_contra hlt; push Not at hlt
      rw [erratumNatDist_of_lt hlt] at hyN; linarith
    rw [erratumNatDist_of_gt (lt_of_lt_of_le hxy hy_le)] at hxN
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy_le
    linarith
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hcase a b hlt ha hb
  · exact hcase b a hgt hb ha

/-- `Papers.arxiv_1505_04050.erratumNatDist` is left $K$-complete (`Metric.IsWeakComplete`). -/
theorem isWeakComplete_erratumNatDist : Metric.IsWeakComplete erratumNatDist := by
  rw [Metric.isWeakComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := (Metric.isWeakCauchy_iff.mp hu) 1 zero_lt_one
  have hle_uN : ∀ m ≥ N, u m ≤ u N := fun m hm ↦ by
    by_contra hlt; push Not at hlt
    have h1 := erratumNatDist_of_lt hlt
    linarith [hN le_rfl hm]
  obtain ⟨M, hM⟩ := (Metric.isWeakCauchy_iff.mp hu) ((1 / 2 : ℝ) ^ (u N)) (by positivity)
  let K := max M N
  refine ⟨u K, dConverges_iff.mp (dConverges_erratumNatDist_iff.mpr ⟨K, fun n hn ↦ ?_⟩)⟩
  by_contra hne
  have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (hle_uN K (le_max_right M N))
  linarith [erratumNatDist_pow_le_of_ne (Ne.symm hne), hM (le_max_left M N) hn]

/-- `Papers.arxiv_1505_04050.erratumNatDist` is bicomplete (`QuasiUniformity.IsBicomplete`). -/
theorem isBicomplete_erratumNatDist : IsBicomplete erratumNatDist := by
  rw [isBicomplete_iff, Metric.isWeakComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := (Metric.isWeakCauchy_iff.mp hu) 1 zero_lt_one
  have hconst : ∀ n ≥ N, u n = u N := fun n hn ↦ by
    by_contra hne
    have h1 := symmetrizeDist_erratumNatDist_eq (u N) (u n)
    simp only [Ne.symm hne, ↓reduceIte] at h1
    linarith [hN le_rfl hn]
  exact ⟨u N, dConverges_iff.mp (dConverges_of_eventually_eq
    isT0QuasiPseudometricType_one_erratumNatDist.isQuasiPseudometricType.symmetrizeDist.isPremetric
    hconst)⟩

/-- Counterexample to Corollary 2.8 (`main.tex`, lines 256–270) as literally stated with left
$K$-completeness: on $(\mathbb{N}, \text{erratumNatDist}, 1)$, every hypothesis of Corollary 2.8
holds (and the space is even $\tau_{D^{-1}}$-Hausdorff and bicomplete), yet $f(n) = n + 1$ has no
fixed point. -/
theorem erratum_cor2_8_leftComplete_counterexample :
    let D := erratumNatDist
    let f : ℕ → ℕ := fun n ↦ n + 1
    let α : ℕ → ℕ → ℝ := fun m n ↦ if n < m then 1 else 0
    let β : ℕ → ℕ → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      @T2Space ℕ (Metric.weakMetricTopology D) ∧
      Metric.IsWeakComplete D ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℕ, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      IsDSequentiallyContinuous (dualPremetric D) (dualPremetric D) f ∧
      (∃ x₀ : ℕ, 1 ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ 1 / 2) ∧
      ¬ ∃ x : ℕ, f x = x := by
  dsimp only
  refine ⟨isT0QuasiPseudometricType_one_erratumNatDist, t2Space_weakMetricTopology_erratumNatDist,
    isWeakComplete_erratumNatDist, ?_, ?_, ?_, ?_, ?_⟩
  · refine isCAlphaBetaAdmissible_iff.mpr
      ⟨zero_lt_one, by norm_num, fun _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by norm_num,
        fun x y hxy ↦ ?_, fun _ _ _ ↦ by norm_num, by norm_num, by norm_num⟩
    split_ifs at hxy ⊢ with hyx hsucc <;> first | exact le_rfl | omega
  · intro x y
    split_ifs with hyx
    · rw [one_mul, erratumNatDist_succ_succ_of_gt hyx]
    · rw [zero_mul]; exact mul_nonneg (by norm_num) (erratumNatDist_nonneg x y)
  · rw [isDSequentiallyContinuous_dualPremetric_iff]
    intro u x hx
    have hle : ∀ n : ℕ, erratumNatDist (u n + 1) (x + 1) ≤ erratumNatDist (u n) x := fun n ↦ by
      rcases lt_trichotomy (u n) x with hlt | heq | hgt
      · rw [erratumNatDist_of_lt hlt, erratumNatDist_of_lt (Nat.succ_lt_succ hlt)]
      · rw [heq, erratumNatDist_self, erratumNatDist_self]
      · rw [erratumNatDist_succ_succ_of_gt hgt]
        linarith [erratumNatDist_nonneg (u n) x]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun n ↦ erratumNatDist_nonneg (u n + 1) (x + 1)) hle
  · refine ⟨0, ?_, by norm_num⟩; simp
  · rintro ⟨x, hx⟩; omega

end NatDist

/-! ### Sum Space `ℕ ⊕ Bool` and Hausdorffness Discrepancies -/

section SumDist

/-- Asymmetric distance on $\mathbb{N} \oplus \mathrm{Bool}$ sending $(\mathrm{inl}\;m,
\mathrm{inl}\;n) \mapsto |2^{-m} - 2^{-n}|$, $(\mathrm{inl}\;m, \mathrm{inr}\;b) \mapsto 2^{-m}$,
$(\mathrm{inr}\;b, \mathrm{inl}\;n) \mapsto 1$, and $(\mathrm{inr}\;b_1, \mathrm{inr}\;b_2) \mapsto
0$ if $b_1 = b_2$ else $1$. -/
@[expose] noncomputable def erratumSumDist (x y : ℕ ⊕ Bool) : ℝ :=
  match x, y with
  | .inl m, .inl n => |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n|
  | .inl m, .inr _ => (1 / 2 : ℝ) ^ m
  | .inr _, .inl _ => 1
  | .inr b₁, .inr b₂ => if b₁ = b₂ then 0 else 1

/-- Definitional unfolding of `Papers.arxiv_1505_04050.erratumSumDist`. -/
lemma erratumSumDist_def (x y : ℕ ⊕ Bool) :
    erratumSumDist x y =
      match x, y with
      | .inl m, .inl n => |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n|
      | .inl m, .inr _ => (1 / 2 : ℝ) ^ m
      | .inr _, .inl _ => 1
      | .inr b₁, .inr b₂ => if b₁ = b₂ then 0 else 1 := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.erratumSumDist`. -/
@[simp, grind =]
lemma erratumSumDist_apply (x y : ℕ ⊕ Bool) :
    erratumSumDist x y =
      match x, y with
      | .inl m, .inl n => |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n|
      | .inl m, .inr _ => (1 / 2 : ℝ) ^ m
      | .inr _, .inl _ => 1
      | .inr b₁, .inr b₂ => if b₁ = b₂ then 0 else 1 := rfl

private lemma erratumSumDist_nonneg (x y : ℕ ⊕ Bool) : 0 ≤ erratumSumDist x y := by
  cases x <;> cases y <;> simp only [erratumSumDist_apply]
  · exact abs_nonneg _
  · positivity
  · norm_num
  · split_ifs <;> norm_num

private lemma erratumSumDist_self (x : ℕ ⊕ Bool) : erratumSumDist x x = 0 := by
  cases x <;> simp [erratumSumDist_apply]

private lemma erratumSumDist_eq_zero_iff (x y : ℕ ⊕ Bool) : erratumSumDist x y = 0 ↔ x = y := by
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      simp only [erratumSumDist_apply, abs_eq_zero, sub_eq_zero, Sum.inl.injEq]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt).ne' h
      · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt).ne h
    | inr b => simp only [erratumSumDist_apply, reduceCtorEq, iff_false]; positivity
  | inr b₁ =>
    cases y with
    | inl n => simp [erratumSumDist_apply]
    | inr b₂ => simp only [erratumSumDist_apply, Sum.inr.injEq]; split_ifs with h <;> simp [h]

private lemma erratumSumDist_triangle (x y z : ℕ ⊕ Bool) :
    erratumSumDist x z ≤ erratumSumDist x y + erratumSumDist y z := by
  cases x with
  | inl m =>
    cases y with
    | inl k =>
      cases z with
      | inl n => simp only [erratumSumDist_apply]; exact abs_sub_le _ _ _
      | inr b =>
        simp only [erratumSumDist_apply]
        linarith [le_abs_self ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ k)]
    | inr b₁ =>
      cases z with
      | inl n =>
        simp only [erratumSumDist_apply]
        have hm1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hn1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        have habs : |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      | inr b₂ => simp only [erratumSumDist_apply]; split_ifs <;> norm_num
  | inr b₁ =>
    cases y with
    | inl k =>
      cases z with
      | inl n =>
        simp only [erratumSumDist_apply]
        linarith [abs_nonneg ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ n)]
      | inr b₂ =>
        simp only [erratumSumDist_apply]
        have hk : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        split_ifs <;> linarith
    | inr b₂ =>
      cases z with
      | inl n => simp only [erratumSumDist_apply]; split_ifs <;> norm_num
      | inr b₃ =>
        simp only [erratumSumDist_apply]
        cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

/-- `Papers.arxiv_1505_04050.erratumSumDist` is a $T_0$-quasi-pseudometric type on
$\mathbb{N} \oplus \mathrm{Bool}$ with constant $K = 1$. -/
theorem isT0QuasiPseudometricType_one_erratumSumDist :
    IsT0QuasiPseudometricType 1 erratumSumDist :=
  IsT0QuasiPseudometricType.of_eq_zero_iff
    (isQuasiPseudometricType_one_iff.mpr
      ⟨isPremetric_iff.mpr ⟨erratumSumDist_nonneg, erratumSumDist_self⟩,
        fun x y z ↦ erratumSumDist_triangle x y z⟩)
    erratumSumDist_eq_zero_iff

private lemma erratumSumDist_inl_sep {m : ℕ} {y : ℕ ⊕ Bool} (hne : Sum.inl m ≠ y) :
    (1 / 2 : ℝ) ^ (m + 1) ≤ erratumSumDist (Sum.inl m) y := by
  cases y with
  | inl n =>
    have hmn : m ≠ n := fun h ↦ hne (congrArg Sum.inl h)
    simp only [erratumSumDist_apply]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le))]
      exact pow_half_sub_pow_half_ge_succ hlt
    · rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le))]
      have hsucc : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hgt.le)
      exact hsucc.trans (pow_half_sub_pow_half_ge_succ hgt)
  | inr b =>
    simp only [erratumSumDist_apply]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)

private lemma erratumSumDist_dual_inl_sep {m : ℕ} {y : ℕ ⊕ Bool} (hne : y ≠ Sum.inl m) :
    (1 / 2 : ℝ) ^ (m + 1) ≤ erratumSumDist y (Sum.inl m) := by
  cases y with
  | inl n =>
    have hne' : (Sum.inl m : ℕ ⊕ Bool) ≠ Sum.inl n :=
      fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h).symm)
    simpa only [erratumSumDist_apply, abs_sub_comm] using erratumSumDist_inl_sep hne'
  | inr b =>
    simp only [erratumSumDist_apply]
    exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma dConverges_erratumSumDist_iff {u : ℕ → ℕ ⊕ Bool} {x : ℕ ⊕ Bool} :
    DConverges erratumSumDist u x ↔ ∃ N : ℕ, ∀ n ≥ N, u n = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨N, hN⟩ ↦
    dConverges_of_eventually_eq isT0QuasiPseudometricType_one_erratumSumDist.isPremetric hN⟩
  have hpre := isT0QuasiPseudometricType_one_erratumSumDist.isPremetric
  cases x with
  | inl m =>
    obtain ⟨N, hN⟩ := (hpre.dConverges_iff_eps.mp hx) ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    linarith [erratumSumDist_inl_sep (Ne.symm hne), hN n hn]
  | inr b =>
    obtain ⟨N, hN⟩ := (hpre.dConverges_iff_eps.mp hx) 1 zero_lt_one
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    have h1 : erratumSumDist (Sum.inr b) (u n) = 1 := by
      cases h : u n with
      | inl m => simp [erratumSumDist_apply]
      | inr b' =>
        have hbb' : b ≠ b' := fun heq ↦ hne (by simp [h, heq])
        simp [erratumSumDist_apply, hbb']
    linarith [hN n hn]

/-- The forward topology `Metric.weakMetricTopology erratumSumDist` on
$\mathbb{N} \oplus \mathrm{Bool}$ is Hausdorff (`T2Space`). -/
theorem t2Space_weakMetricTopology_erratumSumDist :
    @T2Space (ℕ ⊕ Bool) (Metric.weakMetricTopology erratumSumDist) :=
  t2Space_of_dConverges_eventually_eq
    isT0QuasiPseudometricType_one_erratumSumDist.isQuasiPseudometricType
    fun _ _ ↦ dConverges_erratumSumDist_iff.mp

/-- `Papers.arxiv_1505_04050.erratumSumDist` is right $K$-complete in the conjugate sense
(`Papers.arxiv_1505_04050.IsRightKCompleteInv`). -/
theorem isRightKCompleteInv_erratumSumDist : IsRightKCompleteInv erratumSumDist := by
  rw [isRightKCompleteInv_iff_dConverges]
  intro u hu
  have hdual_pre := isT0QuasiPseudometricType_one_erratumSumDist.dualPremetric.isPremetric
  obtain ⟨N, hN⟩ := (Metric.isWeakCauchy_iff.mp hu) 1 zero_lt_one
  by_cases hall_inr : ∃ M ≥ N, ∀ n ≥ M, ∃ b : Bool, u n = Sum.inr b
  · obtain ⟨M, hMN, hM⟩ := hall_inr
    obtain ⟨b, hb⟩ := hM M le_rfl
    refine ⟨Sum.inr b, dConverges_of_eventually_eq hdual_pre (N := M) fun n hn ↦ ?_⟩
    obtain ⟨b', hb'⟩ := hM n hn
    have hlt : erratumSumDist (u n) (u M) < 1 := by
      simpa only [dualPremetric_apply] using hN (hMN.trans le_rfl) hn
    rw [hb', hb, erratumSumDist_apply] at hlt
    dsimp only at hlt
    split_ifs at hlt with hbb'
    · rw [hb', hbb']
    · linarith
  · push Not at hall_inr
    obtain ⟨m₀, hm₀, hm₀_inl⟩ := hall_inr N le_rfl
    have hinl_from : ∀ n ≥ m₀, ∃ k : ℕ, u n = Sum.inl k := fun n hn ↦ by
      cases h : u n with
      | inl k => exact ⟨k, rfl⟩
      | inr b =>
        exfalso
        have hlt : erratumSumDist (u n) (u m₀) < 1 := by
          simpa only [dualPremetric_apply] using hN hm₀ hn
        cases hm : u m₀ with
        | inl k => rw [h, hm, erratumSumDist_apply] at hlt; linarith
        | inr b' => exact hm₀_inl b' hm
    choose k hk using fun n : ℕ ↦
      show ∃ j : ℕ, u (m₀ + n) = Sum.inl j from hinl_from (m₀ + n) (Nat.le_add_right m₀ n)
    by_cases hbdd : ∃ B : ℕ, ∀ n : ℕ, k n ≤ B
    · obtain ⟨B, hB⟩ := hbdd
      obtain ⟨L, hL⟩ := (Metric.isWeakCauchy_iff.mp hu) ((1 / 2 : ℝ) ^ (B + 1)) (by positivity)
      let L' := max L m₀
      refine ⟨u L', dConverges_of_eventually_eq hdual_pre (N := L') fun n hn ↦ ?_⟩
      obtain ⟨j, hj⟩ := hinl_from n ((le_max_right L m₀).trans hn)
      obtain ⟨j₀, hj₀⟩ := hinl_from L' (le_max_right L m₀)
      have hj₀b : j₀ ≤ B := by
        have hk_eq := hk (L' - m₀)
        rw [Nat.add_sub_of_le (le_max_right L m₀), hj₀] at hk_eq
        exact (Sum.inl.inj hk_eq) ▸ hB (L' - m₀)
      have hlt : erratumSumDist (u n) (u L') < (1 / 2 : ℝ) ^ (B + 1) := by
        simpa only [dualPremetric_apply] using hL (le_max_left L m₀) hn
      have hjj₀ : j = j₀ := by
        by_contra hne
        rw [hj, hj₀] at hlt
        have hpow : (1 / 2 : ℝ) ^ (B + 1) ≤ (1 / 2 : ℝ) ^ (j₀ + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hj₀b)
        linarith [hpow.trans (erratumSumDist_dual_inl_sep fun h ↦ hne (Sum.inl.inj h))]
      rw [hj, hj₀, hjj₀]
    · push Not at hbdd
      refine ⟨Sum.inr true, hdual_pre.dConverges_iff_eps.mpr fun ε hε ↦ ?_⟩
      obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨L, hL⟩ := (Metric.isWeakCauchy_iff.mp hu) (ε / 2) (half_pos hε)
      obtain ⟨i, hi⟩ := hbdd (B + (Finset.range L).sup k)
      have hiL : L ≤ m₀ + i := by
        by_contra hlt; push Not at hlt
        have hki : k i ≤ (Finset.range L).sup k :=
          Finset.le_sup (f := k) (Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_add_left i m₀) hlt))
        omega
      refine ⟨m₀ + i, fun n hn ↦ ?_⟩
      obtain ⟨jn, hjn⟩ := hinl_from n ((Nat.le_add_right m₀ i).trans hn)
      have hdist_cauchy : erratumSumDist (u n) (u (m₀ + i)) < ε / 2 := by
        simpa only [dualPremetric_apply] using hL hiL hn
      rw [hjn, hk i, erratumSumDist_apply] at hdist_cauchy
      have hki_lt : (1 / 2 : ℝ) ^ (k i) < ε / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : B ≤ k i)).trans_lt hB
      have htri : (1 / 2 : ℝ) ^ jn ≤
          |(1 / 2 : ℝ) ^ jn - (1 / 2 : ℝ) ^ (k i)| + (1 / 2 : ℝ) ^ (k i) := by
        linarith [le_abs_self ((1 / 2 : ℝ) ^ jn - (1 / 2 : ℝ) ^ (k i))]
      simpa only [dualPremetric_apply, hjn, erratumSumDist_apply] using htri.trans_lt (by linarith)

/-- The conjugate topology `Metric.weakMetricTopology (dualPremetric erratumSumDist)` on
$\mathbb{N} \oplus \mathrm{Bool}$ is not Hausdorff (`T2Space`), witnessed by `n ↦ Sum.inl n`
converging to both `Sum.inr true` and `Sum.inr false`. -/
theorem not_t2Space_weakMetricTopology_dual_erratumSumDist :
    ¬ @T2Space (ℕ ⊕ Bool) (Metric.weakMetricTopology (dualPremetric erratumSumDist)) := by
  rw [isT0QuasiPseudometricType_one_erratumSumDist.dualPremetric.isQuasiPseudometricType
    |>.t2Space_weakMetricTopology_iff]
  push Not
  have hconv : ∀ b : Bool,
      DConverges (dualPremetric erratumSumDist) (fun n : ℕ ↦ Sum.inl n) (Sum.inr b) := fun b ↦ by
    rw [dConverges_dualPremetric_iff]
    simpa only [erratumSumDist_apply] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact ⟨fun n ↦ Sum.inl n, Sum.inr true, Sum.inr false, hconv true, hconv false, by decide⟩

/-- Counterexample to Corollary 2.8 (`main.tex`, lines 256–270) showing that even under conjugate
right $K$-completeness (`IsRightKCompleteInv`) and $\tau_D$-Hausdorffness
(`@T2Space _ (Metric.weakMetricTopology D)`), the conclusion fails without
$\tau_{D^{-1}}$-Hausdorffness. -/
theorem erratum_cor2_8_not_dualT2_counterexample :
    let D := erratumSumDist
    let f : ℕ ⊕ Bool → ℕ ⊕ Bool := fun x ↦
      match x with
      | .inl m => .inl (m + 1)
      | .inr b => .inr !b
    let α : (ℕ ⊕ Bool) → (ℕ ⊕ Bool) → ℝ := fun x y ↦
      match x, y with
      | .inl _, .inl _ => 1
      | .inl _, .inr _ => 1
      | .inr _, _ => 0
    let β : (ℕ ⊕ Bool) → (ℕ ⊕ Bool) → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      @T2Space (ℕ ⊕ Bool) (Metric.weakMetricTopology D) ∧
      IsRightKCompleteInv D ∧
      ¬ @T2Space (ℕ ⊕ Bool) (Metric.weakMetricTopology (dualPremetric D)) ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℕ ⊕ Bool, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      IsDSequentiallyContinuous (dualPremetric D) (dualPremetric D) f ∧
      (∃ x₀ : ℕ ⊕ Bool, 1 ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ 1 / 2) ∧
      ¬ ∃ x : ℕ ⊕ Bool, f x = x := by
  dsimp only
  refine ⟨isT0QuasiPseudometricType_one_erratumSumDist, t2Space_weakMetricTopology_erratumSumDist,
    isRightKCompleteInv_erratumSumDist, not_t2Space_weakMetricTopology_dual_erratumSumDist,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine isCAlphaBetaAdmissible_iff.mpr
      ⟨zero_lt_one, by norm_num, fun x y ↦ by cases x <;> cases y <;> norm_num,
        fun _ _ ↦ by norm_num, fun x y hxy ↦ ?_, fun _ _ _ ↦ by norm_num, by norm_num, by norm_num⟩
    cases x with
    | inl _ => cases y <;> norm_num
    | inr _ => cases y <;> norm_num at hxy
  · intro x y
    cases x with
    | inl m =>
      cases y with
      | inl n =>
        simp only [erratumSumDist_apply, one_mul, pow_succ']
        have heq : |(1 / 2 : ℝ) * (1 / 2) ^ m - (1 / 2) * (1 / 2) ^ n| =
            (1 / 2 : ℝ) * |(1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact heq.le
      | inr b => simp only [erratumSumDist_apply, one_mul, pow_succ']; linarith
    | inr b =>
      simp only [zero_mul]
      exact mul_nonneg (by norm_num) (erratumSumDist_nonneg (Sum.inr b) y)
  · rw [isDSequentiallyContinuous_dualPremetric_iff]
    intro u x hx
    cases x with
    | inl m =>
      have hpre := isT0QuasiPseudometricType_one_erratumSumDist.dualPremetric.isPremetric
      obtain ⟨N, hN⟩ := (hpre.dConverges_iff_eps.mp (dConverges_dualPremetric_iff.mpr hx))
        ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
      have hev : ∀ n ≥ N, u n = Sum.inl m := fun n hn ↦ by
        by_contra hne
        have hlt : erratumSumDist (u n) (Sum.inl m) < (1 / 2 : ℝ) ^ (m + 1) := by
          simpa only [dualPremetric_apply] using hN n hn
        linarith [erratumSumDist_dual_inl_sep hne]
      exact dConverges_dualPremetric_iff.mp (dConverges_of_eventually_eq hpre (N := N) fun n hn ↦ by
        simp [hev n hn])
    | inr b =>
      have hle : ∀ n : ℕ,
          erratumSumDist (match u n with | .inl m => .inl (m + 1) | .inr b' => .inr !b')
            (Sum.inr !b) ≤ erratumSumDist (u n) (Sum.inr b) := fun n ↦ by
        cases h : u n with
        | inl k =>
          simp only [erratumSumDist_apply, pow_succ']
          have hk : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          linarith
        | inr b' =>
          simp only [erratumSumDist_apply]
          cases b <;> cases b' <;> norm_num
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
        (fun n ↦ erratumSumDist_nonneg _ _) hle
  · exact ⟨Sum.inl 0, by norm_num, by norm_num⟩
  · rintro ⟨x, hx⟩
    cases x with
    | inl m => simp only [Sum.inl.injEq] at hx; omega
    | inr b => cases b <;> simp at hx

end SumDist

/-! ### Option Space `Option ℕ` and Corollary 2.14 Counterexamples -/

section OptDist

/-- Asymmetric distance on `Option ℕ` extending `Papers.arxiv_1505_04050.erratumNatDist` with
`none` at distance $2^{-n}$ to `some n` and `some _` at distance $1$ to `none`. -/
@[expose] noncomputable def erratumOptDist (x y : Option ℕ) : ℝ :=
  match x, y with
  | none, none => 0
  | none, some n => (1 / 2 : ℝ) ^ n
  | some _, none => 1
  | some m, some n => erratumNatDist m n

/-- Definitional unfolding of `Papers.arxiv_1505_04050.erratumOptDist`. -/
lemma erratumOptDist_def (x y : Option ℕ) :
    erratumOptDist x y =
      match x, y with
      | none, none => 0
      | none, some n => (1 / 2 : ℝ) ^ n
      | some _, none => 1
      | some m, some n => erratumNatDist m n := rfl

/-- Evaluation formula for `Papers.arxiv_1505_04050.erratumOptDist`. -/
@[simp, grind =]
lemma erratumOptDist_apply (x y : Option ℕ) :
    erratumOptDist x y =
      match x, y with
      | none, none => 0
      | none, some n => (1 / 2 : ℝ) ^ n
      | some _, none => 1
      | some m, some n => erratumNatDist m n := rfl

private lemma erratumOptDist_nonneg (x y : Option ℕ) : 0 ≤ erratumOptDist x y := by
  cases x with
  | none => cases y with
    | none => simp [erratumOptDist_apply]
    | some n => simp only [erratumOptDist_apply]; positivity
  | some m => cases y with
    | none => simp [erratumOptDist_apply]
    | some n => exact erratumNatDist_nonneg m n

private lemma erratumOptDist_self (x : Option ℕ) : erratumOptDist x x = 0 := by
  cases x with
  | none => simp [erratumOptDist_apply]
  | some m => exact erratumNatDist_self m

private lemma erratumOptDist_eq_zero_iff (x y : Option ℕ) : erratumOptDist x y = 0 ↔ x = y := by
  cases x with
  | none => cases y with
    | none => simp [erratumOptDist_apply]
    | some n => simp only [erratumOptDist_apply, reduceCtorEq, iff_false]; positivity
  | some m => cases y with
    | none => simp [erratumOptDist_apply]
    | some n => simpa only [erratumOptDist_apply, Option.some.injEq] using
        erratumNatDist_eq_zero_iff m n

private lemma erratumOptDist_triangle (x y z : Option ℕ) :
    erratumOptDist x z ≤ erratumOptDist x y + erratumOptDist y z := by
  cases x with
  | none =>
    cases y with
    | none => rw [erratumOptDist_self, zero_add]
    | some m =>
      cases z with
      | none =>
        rw [erratumOptDist_self]
        exact add_nonneg (erratumOptDist_nonneg none (some m))
          (erratumOptDist_nonneg (some m) none)
      | some n =>
        simp only [erratumOptDist_apply]
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · rw [erratumNatDist_of_lt hlt]
          have hn : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hm : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
          linarith
        · rw [erratumNatDist_self, add_zero]
        · rw [erratumNatDist_of_gt hgt]; linarith
  | some m =>
    cases y with
    | none =>
      cases z with
      | none => simp only [erratumOptDist_apply]; norm_num
      | some n =>
        simp only [erratumOptDist_apply]
        have hn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith [erratumNatDist_le_one m n]
    | some k =>
      cases z with
      | none => simp only [erratumOptDist_apply]; linarith [erratumNatDist_nonneg m k]
      | some n => simp only [erratumOptDist_apply]; exact erratumNatDist_triangle m k n

/-- `Papers.arxiv_1505_04050.erratumOptDist` is a $T_0$-quasi-pseudometric type on `Option ℕ` with
constant $K = 1$. -/
theorem isT0QuasiPseudometricType_one_erratumOptDist :
    IsT0QuasiPseudometricType 1 erratumOptDist :=
  IsT0QuasiPseudometricType.of_eq_zero_iff
    (isQuasiPseudometricType_one_iff.mpr
      ⟨isPremetric_iff.mpr ⟨erratumOptDist_nonneg, erratumOptDist_self⟩,
        fun x y z ↦ erratumOptDist_triangle x y z⟩)
    erratumOptDist_eq_zero_iff

private lemma erratumOptDist_some_sep {m : ℕ} {y : Option ℕ} (hne : some m ≠ y) :
    (1 / 2 : ℝ) ^ m ≤ erratumOptDist (some m) y := by
  cases y with
  | none => simp only [erratumOptDist_apply]; exact pow_le_one₀ (by norm_num) (by norm_num)
  | some n => exact erratumNatDist_pow_le_of_ne (fun h ↦ hne (congrArg some h))

private lemma erratumOptDist_dual_some_sep {m : ℕ} {y : Option ℕ} (hne : y ≠ some m) :
    (1 / 2 : ℝ) ^ (m + 1) ≤ erratumOptDist y (some m) := by
  cases y with
  | none =>
    simp only [erratumOptDist_apply]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
  | some n =>
    have hnm : n ≠ m := fun h ↦ hne (congrArg some h)
    simp only [erratumOptDist_apply]
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · rw [erratumNatDist_of_lt hlt]; exact pow_le_one₀ (by norm_num) (by norm_num)
    · rw [erratumNatDist_of_gt hgt]; exact pow_half_sub_pow_half_ge_succ hgt

/-- The forward topology `Metric.weakMetricTopology erratumOptDist` on `Option ℕ` is Hausdorff
(`T2Space`). -/
theorem t2Space_weakMetricTopology_erratumOptDist :
    @T2Space (Option ℕ) (Metric.weakMetricTopology erratumOptDist) := by
  refine isT0QuasiPseudometricType_one_erratumOptDist.isQuasiPseudometricType
    |>.t2Space_weakMetricTopology_iff.mpr fun u a b ha hb ↦ ?_
  have hsome : ∀ (m : ℕ) (c : Option ℕ),
      DConverges erratumOptDist u (some m) → DConverges erratumOptDist u c → some m = c :=
    fun m c hm hc ↦ by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      have hpre := isT0QuasiPseudometricType_one_erratumOptDist.isPremetric
      obtain ⟨N₁, hN₁⟩ := (hpre.dConverges_iff_eps.mp hm) ((1 / 2 : ℝ) ^ m) hpos
      have hev : ∀ n ≥ N₁, u n = some m := fun n hn ↦ by
        by_contra hne
        linarith [erratumOptDist_some_sep (Ne.symm hne), hN₁ n hn]
      cases c with
      | none =>
        obtain ⟨N₂, hN₂⟩ := (hpre.dConverges_iff_eps.mp hc) ((1 / 2 : ℝ) ^ m) hpos
        have hlt := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
        rw [hev (max N₁ N₂) (le_max_left N₁ N₂), erratumOptDist_apply] at hlt
        exact absurd hlt (lt_irrefl _)
      | some k =>
        obtain ⟨N₂, hN₂⟩ := (hpre.dConverges_iff_eps.mp hc) ((1 / 2 : ℝ) ^ k) (by positivity)
        have hlt := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
        rw [hev (max N₁ N₂) (le_max_left N₁ N₂)] at hlt
        by_contra hne
        linarith [erratumOptDist_some_sep (fun h ↦ hne h.symm)]
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some m => exact (hsome m none hb ha).symm
  | some m => exact hsome m b ha hb

private lemma dConverges_dual_erratumOptDist_iff {u : ℕ → Option ℕ} {x : Option ℕ} :
    DConverges (dualPremetric erratumOptDist) u x ↔ ∃ N : ℕ, ∀ n ≥ N, u n = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨N, hN⟩ ↦
    dConverges_of_eventually_eq
      isT0QuasiPseudometricType_one_erratumOptDist.dualPremetric.isPremetric hN⟩
  have hpre := isT0QuasiPseudometricType_one_erratumOptDist.dualPremetric.isPremetric
  cases x with
  | none =>
    obtain ⟨N, hN⟩ := (hpre.dConverges_iff_eps.mp hx) 1 zero_lt_one
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    have h1 : erratumOptDist (u n) none = 1 := by
      cases h : u n with
      | none => exact absurd h hne
      | some m => simp [erratumOptDist_apply]
    have hlt : erratumOptDist (u n) none < 1 := by simpa only [dualPremetric_apply] using hN n hn
    linarith
  | some m =>
    obtain ⟨N, hN⟩ := (hpre.dConverges_iff_eps.mp hx) ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    have hlt : erratumOptDist (u n) (some m) < (1 / 2 : ℝ) ^ (m + 1) := by
      simpa only [dualPremetric_apply] using hN n hn
    linarith [erratumOptDist_dual_some_sep hne]

/-- The conjugate topology `Metric.weakMetricTopology (dualPremetric erratumOptDist)` on
`Option ℕ` is Hausdorff (`T2Space`). -/
theorem t2Space_weakMetricTopology_dual_erratumOptDist :
    @T2Space (Option ℕ) (Metric.weakMetricTopology (dualPremetric erratumOptDist)) :=
  t2Space_of_dConverges_eventually_eq
    isT0QuasiPseudometricType_one_erratumOptDist.dualPremetric.isQuasiPseudometricType
    fun _ _ ↦ dConverges_dual_erratumOptDist_iff.mp

/-- `Papers.arxiv_1505_04050.erratumOptDist` satisfies the literal right-completeness convention
(`Papers.arxiv_1505_04050.IsRightKCompleteLit`). -/
theorem isRightKCompleteLit_erratumOptDist : IsRightKCompleteLit erratumOptDist := by
  rw [isRightKCompleteLit_iff]
  intro u hu
  have hpre := isT0QuasiPseudometricType_one_erratumOptDist.isPremetric
  obtain ⟨N, hN⟩ := (Metric.isWeakCauchy_iff.mp hu) 1 zero_lt_one
  by_cases hnone : ∃ m ≥ N, u m = none
  · obtain ⟨m, hmN, hm⟩ := hnone
    refine ⟨none, dConverges_of_eventually_eq hpre (N := m) fun n hn ↦ ?_⟩
    have hlt : erratumOptDist (u n) (u m) < 1 := by
      simpa only [dualPremetric_apply] using hN hmN hn
    rw [hm] at hlt
    cases h : u n with
    | none => rfl
    | some k => rw [h, erratumOptDist_apply] at hlt; linarith
  · push Not at hnone
    have hsome : ∀ n ≥ N, ∃ k : ℕ, u n = some k := fun n hn ↦ by
      cases h : u n with
      | none => exact absurd h (hnone n hn)
      | some k => exact ⟨k, rfl⟩
    choose k hk using fun n : ℕ ↦
      show ∃ j : ℕ, u (N + n) = some j from hsome (N + n) (Nat.le_add_right N n)
    have hk_mono : ∀ m n : ℕ, m ≤ n → k m ≤ k n := fun m n hmn ↦ by
      have hlt : erratumOptDist (u (N + n)) (u (N + m)) < 1 := by
        simpa only [dualPremetric_apply] using
          hN (Nat.le_add_right N m) (Nat.add_le_add_left hmn N)
      rw [hk n, hk m, erratumOptDist_apply] at hlt
      dsimp only at hlt
      by_contra hlt_k; push Not at hlt_k
      rw [erratumNatDist_of_lt hlt_k] at hlt; linarith
    by_cases hbdd : ∃ B : ℕ, ∀ n : ℕ, k n ≤ B
    · obtain ⟨B, hB⟩ := hbdd
      obtain ⟨M, hM⟩ := (Metric.isWeakCauchy_iff.mp hu) ((1 / 2 : ℝ) ^ (B + 1)) (by positivity)
      let M' := max M N
      refine ⟨u M', dConverges_of_eventually_eq hpre (N := M') fun n hn ↦ ?_⟩
      obtain ⟨jn, hjn⟩ := hsome n ((le_max_right M N).trans hn)
      obtain ⟨jM, hjM⟩ := hsome M' (le_max_right M N)
      have hlt : erratumOptDist (u n) (u M') < (1 / 2 : ℝ) ^ (B + 1) := by
        simpa only [dualPremetric_apply] using hM (le_max_left M N) hn
      have hjMn : jM ≤ jn := by
        have hk1 := hk_mono (M' - N) (n - N) (Nat.sub_le_sub_right hn N)
        have h1 : some (k (M' - N)) = some jM := by
          rw [← hk (M' - N), Nat.add_sub_of_le (le_max_right M N), hjM]
        have h2 : some (k (n - N)) = some jn := by
          rw [← hk (n - N), Nat.add_sub_of_le ((le_max_right M N).trans hn), hjn]
        rwa [Option.some.inj h1, Option.some.inj h2] at hk1
      have hjnB : jn ≤ B := by
        have h2 : some (k (n - N)) = some jn := by
          rw [← hk (n - N), Nat.add_sub_of_le ((le_max_right M N).trans hn), hjn]
        exact (Option.some.inj h2) ▸ hB (n - N)
      have hjj : jn = jM := by
        by_contra hne
        have hgt : jM < jn := lt_of_le_of_ne hjMn (Ne.symm hne)
        rw [hjn, hjM, erratumOptDist_apply] at hlt
        dsimp only at hlt
        rw [erratumNatDist_of_gt hgt] at hlt
        have hpow : (1 / 2 : ℝ) ^ (B + 1) ≤ (1 / 2 : ℝ) ^ (jM + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (hjMn.trans hjnB))
        linarith [hpow.trans (pow_half_sub_pow_half_ge_succ hgt)]
      rw [hjn, hjM, hjj]
    · push Not at hbdd
      refine ⟨none, hpre.dConverges_iff_eps.mpr fun ε hε ↦ ?_⟩
      obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨i, hi⟩ := hbdd B
      refine ⟨N + i, fun n hn ↦ ?_⟩
      obtain ⟨jn, hjn⟩ := hsome n ((Nat.le_add_right N i).trans hn)
      have hki : k i ≤ jn := by
        have hk1 := hk_mono i (n - N) (Nat.le_sub_of_add_le' hn)
        have h2 : some (k (n - N)) = some jn := by
          rw [← hk (n - N), Nat.add_sub_of_le ((Nat.le_add_right N i).trans hn), hjn]
        exact (Option.some.inj h2) ▸ hk1
      rw [hjn, erratumOptDist_apply]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hi.le.trans hki)).trans_lt hB

/-- Counterexample to Corollary 2.14 (`main.tex`, lines 342–356) under the literal
right-completeness convention of Definition 1.8 (`IsRightKCompleteLit`): on
`(Option ℕ, erratumOptDist, 1)`, both $\tau_D$ and $\tau_{D^{-1}}$ are Hausdorff and every
hypothesis of Corollary 2.14 holds, yet $f$ has no fixed point. -/
theorem erratum_cor2_14_rightCompleteLit_counterexample :
    let D := erratumOptDist
    let f : Option ℕ → Option ℕ := fun x ↦
      match x with
      | none => some 0
      | some n => some (n + 1)
    let α : Option ℕ → Option ℕ → ℝ := fun x y ↦
      match x, y with
      | none, none => 1
      | some m, some n => if n ≤ m then 1 else 0
      | _, _ => 0
    let β : Option ℕ → Option ℕ → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      @T2Space (Option ℕ) (Metric.weakMetricTopology D) ∧
      @T2Space (Option ℕ) (Metric.weakMetricTopology (dualPremetric D)) ∧
      IsRightKCompleteLit D ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : Option ℕ, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      (∃ x₀ : Option ℕ, 1 ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ 1 / 2) ∧
      (∀ (u : ℕ → Option ℕ) (x : Option ℕ),
        (∀ n ≥ 1, 1 ≤ α (u (n + 1)) (u n) ∧ β (u (n + 1)) (u n) ≤ 1 / 2) →
        DConverges (dualPremetric D) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, 1 ≤ α (u (φ k)) x ∧ β (u (φ k)) x ≤ 1 / 2) ∧
      ¬ ∃ x : Option ℕ, f x = x := by
  dsimp only
  refine ⟨isT0QuasiPseudometricType_one_erratumOptDist, t2Space_weakMetricTopology_erratumOptDist,
    t2Space_weakMetricTopology_dual_erratumOptDist, isRightKCompleteLit_erratumOptDist,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine isCAlphaBetaAdmissible_iff.mpr
      ⟨zero_lt_one, by norm_num, fun x y ↦ ?_, fun _ _ ↦ by norm_num, fun x y hxy ↦ ?_,
        fun _ _ _ ↦ by norm_num, by norm_num, by norm_num⟩
    · cases x with
      | none => cases y <;> norm_num
      | some m => cases y with
        | none => norm_num
        | some n => dsimp only; split_ifs <;> norm_num
    · cases x with
      | none => cases y with
        | none => simp
        | some n => norm_num at hxy
      | some m => cases y with
        | none => norm_num at hxy
        | some n =>
          dsimp only at hxy ⊢
          split_ifs at hxy ⊢ with hnm hsucc <;> first | exact le_rfl | omega
  · intro x y
    cases x with
    | none =>
      cases y with
      | none => simp [erratumOptDist_apply]
      | some n =>
        simp only [zero_mul]
        exact mul_nonneg (by norm_num) (erratumOptDist_nonneg none (some n))
    | some m =>
      cases y with
      | none =>
        simp only [zero_mul]
        exact mul_nonneg (by norm_num) (erratumOptDist_nonneg (some m) none)
      | some n =>
        dsimp only
        split_ifs with hnm
        · rcases eq_or_lt_of_le hnm with rfl | hlt
          · simp [erratumOptDist_apply]
          · simp only [one_mul, erratumOptDist_apply]
            rw [erratumNatDist_succ_succ_of_gt hlt]
        · rw [zero_mul]; exact mul_nonneg (by norm_num) (erratumOptDist_nonneg (some m) (some n))
  · exact ⟨some 0, by simp, by norm_num⟩
  · intro u x _ hx
    obtain ⟨N, hN⟩ := dConverges_dual_erratumOptDist_iff.mp hx
    refine ⟨fun k ↦ N + k, fun a b hab ↦ Nat.add_lt_add_left hab N, fun k ↦ ⟨?_, by norm_num⟩⟩
    rw [hN (N + k) (Nat.le_add_right N k)]
    cases x with
    | none => norm_num
    | some m => simp
  · rintro ⟨x, hx⟩
    cases x with
    | none => simp at hx
    | some n => simp only [Option.some.injEq] at hx; omega

/-- Counterexample to Corollary 2.14 (`main.tex`, lines 342–356) showing that conjugate right
$K$-completeness (`IsRightKCompleteInv`) and $\tau_D$-Hausdorffness alone still fail
Corollary 2.14 without $\tau_{D^{-1}}$-Hausdorffness. -/
theorem erratum_cor2_14_not_dualT2_counterexample :
    let D := erratumSumDist
    let f : ℕ ⊕ Bool → ℕ ⊕ Bool := fun x ↦
      match x with
      | .inl m => .inl (m + 1)
      | .inr b => .inr !b
    let α : (ℕ ⊕ Bool) → (ℕ ⊕ Bool) → ℝ := fun x y ↦
      match x, y with
      | .inl _, .inl _ => 1
      | .inl _, .inr _ => 1
      | .inr _, _ => 0
    let β : (ℕ ⊕ Bool) → (ℕ ⊕ Bool) → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      @T2Space (ℕ ⊕ Bool) (Metric.weakMetricTopology D) ∧
      IsRightKCompleteInv D ∧
      ¬ @T2Space (ℕ ⊕ Bool) (Metric.weakMetricTopology (dualPremetric D)) ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℕ ⊕ Bool, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      (∃ x₀ : ℕ ⊕ Bool, 1 ≤ α (f x₀) x₀ ∧ β (f x₀) x₀ ≤ 1 / 2) ∧
      (∀ (u : ℕ → ℕ ⊕ Bool) (x : ℕ ⊕ Bool),
        (∀ n ≥ 1, 1 ≤ α (u (n + 1)) (u n) ∧ β (u (n + 1)) (u n) ≤ 1 / 2) →
        DConverges (dualPremetric D) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, 1 ≤ α (u (φ k)) x ∧ β (u (φ k)) x ≤ 1 / 2) ∧
      ¬ ∃ x : ℕ ⊕ Bool, f x = x := by
  dsimp only
  obtain ⟨hT0, hT2, hcomp, hnotT2, hadm, hcontr, _, hinit, hnofix⟩ :=
    erratum_cor2_8_not_dualT2_counterexample
  refine ⟨hT0, hT2, hcomp, hnotT2, hadm, hcontr, hinit, ?_, hnofix⟩
  intro u x hseq _
  refine ⟨fun k ↦ k + 2, fun a b hab ↦ Nat.add_lt_add_right hab 2, fun k ↦ ⟨?_, by norm_num⟩⟩
  have hstep := (hseq (k + 1) (Nat.le_add_left 1 k)).1
  cases hu : u (k + 1 + 1) with
  | inl m => cases x <;> norm_num
  | inr b =>
    rw [hu] at hstep
    cases hprev : u (k + 1) <;> rw [hprev] at hstep <;> norm_num at hstep

end OptDist

/-! ### Corollaries 2.15, 2.16, Remark 2.11, and Theorem 2.17 Counterexamples -/

section RealAndSymmErrata

private lemma three_point_orbit_const {u : ℕ → ℝ} {x : ℝ}
    (h0 : 0 < u 0)
    (hall : ∀ n : ℕ, u 0 = u n ∨ u 0 = 2 * u n ∨ u n = 2 * u 0)
    (hx : DConverges (Metric.symmetrizeDist (dist : ℝ → ℝ → ℝ)) u x) :
    ∃ N : ℕ, ∀ n ≥ N, u n = x := by
  have hsep : ∀ m n : ℕ, u m ≠ u n → u 0 / 2 ≤ dist (u m) (u n) := fun m n hne ↦ by
    rw [Real.dist_eq]
    rcases hall m with hm | hm | hm <;> rcases hall n with hn | hn | hn
    · exact absurd (hm.symm.trans hn) hne
    · rw [← hm, show u n = u 0 / 2 by linarith, abs_of_nonneg (by linarith)]; linarith
    · rw [← hm, hn, abs_of_neg (by linarith)]; linarith
    · rw [← hn, show u m = u 0 / 2 by linarith, abs_of_neg (by linarith)]; linarith
    · exact absurd (by linarith : u m = u n) hne
    · rw [show u m = u 0 / 2 by linarith, hn, abs_of_neg (by linarith)]; linarith
    · rw [hm, ← hn, abs_of_nonneg (by linarith)]; linarith
    · rw [hm, show u n = u 0 / 2 by linarith, abs_of_nonneg (by linarith)]; linarith
    · exact absurd (hm.trans hn.symm) hne
  have hconv : Filter.Tendsto (fun n ↦ dist x (u n)) Filter.atTop (nhds 0) := by
    simpa only [dConverges_iff, Metric.symmetrizeDist_dist] using hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hconv).2 (u 0 / 4) (by linarith))
  have hconst : ∀ n ≥ N, u n = u N := fun n hn ↦ by
    by_contra hne
    have h1 : dist (u N) x < u 0 / 4 := by rw [dist_comm]; exact hN N le_rfl
    have htri := (dist_triangle (u N) x (u n)).trans_lt (add_lt_add h1 (hN n hn))
    linarith [hsep N n (Ne.symm hne)]
  have hxu : x = u N := by
    by_contra hne
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hconv).2 (dist x (u N)) (dist_pos.mpr hne))
    have hlt := hM (max M N) (le_max_left M N)
    rw [hconst (max M N) (le_max_right M N)] at hlt
    exact lt_irrefl _ hlt
  exact ⟨N, fun n hn ↦ (hconst n hn).trans hxu.symm⟩

private lemma halving_step_adm :
    let f : ℝ → ℝ := fun x ↦ if 0 < x then x / 2 else 1
    let α : ℝ → ℝ → ℝ := fun x y ↦
      if 0 < x ∧ 0 < y ∧ (x = y ∨ x = 2 * y ∨ y = 2 * x) then 1 else 0
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℝ, α x y * dist (f x) (f y) ≤ β x y * dist x y) ∧
      ¬ ∃ x : ℝ, f x = x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine isCAlphaBetaAdmissible_iff.mpr
      ⟨zero_lt_one, by norm_num, fun _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by norm_num,
        fun x y hxy ↦ ?_, fun _ _ _ ↦ by norm_num, by norm_num, by norm_num⟩
    by_cases h : 0 < x ∧ 0 < y ∧ (x = y ∨ x = 2 * y ∨ y = 2 * x)
    · rcases h with ⟨hx, hy, hrel⟩
      have hnext : 0 < x / 2 ∧ 0 < y / 2 ∧
          (x / 2 = y / 2 ∨ x / 2 = 2 * (y / 2) ∨ y / 2 = 2 * (x / 2)) := by
        refine ⟨half_pos hx, half_pos hy, ?_⟩
        rcases hrel with rfl | rfl | rfl <;> [left; right; right] <;> [rfl; left; right] <;> ring
      have hfx : (if 0 < x then x / 2 else 1) = x / 2 := by simp [hx]
      have hfy : (if 0 < y then y / 2 else 1) = y / 2 := by simp [hy]
      rw [hfx, hfy]
      simp only [hnext, and_self, ↓reduceIte, le_rfl]
    · simp only [h, ↓reduceIte] at hxy
      norm_num at hxy
  · intro x y
    by_cases h : 0 < x ∧ 0 < y ∧ (x = y ∨ x = 2 * y ∨ y = 2 * x)
    · have hfx : (if 0 < x then x / 2 else 1) = x / 2 := by simp [h.1]
      have hfy : (if 0 < y then y / 2 else 1) = y / 2 := by simp [h.2.1]
      have hα : (if 0 < x ∧ 0 < y ∧ (x = y ∨ x = 2 * y ∨ y = 2 * x) then (1 : ℝ) else 0) = 1 := by
        simp [h]
      rw [hfx, hfy, hα, one_mul, Real.dist_eq, Real.dist_eq]
      have heq : |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y| := by
        rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact heq.le
    · simp only [h, ↓reduceIte, zero_mul]
      exact mul_nonneg (by norm_num) dist_nonneg
  · rintro ⟨x, hx⟩
    split_ifs at hx <;> linarith

/-- Counterexample to Corollary 2.15 (`main.tex`, lines 359–373) on
$(\mathbb{R}, \mathrm{dist}, 1)$: every printed hypothesis (including symmetry of $\alpha, \beta$
and the all-pairs subsequence condition (ii)) holds, yet $f$ has no fixed point. -/
theorem erratum_cor2_15_allPairs_counterexample :
    let D : ℝ → ℝ → ℝ := dist
    let f : ℝ → ℝ := fun x ↦ if 0 < x then x / 2 else 1
    let α : ℝ → ℝ → ℝ := fun x y ↦
      if 0 < x ∧ 0 < y ∧ (x = y ∨ x = 2 * y ∨ y = 2 * x) then 1 else 0
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      IsBicomplete D ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℝ, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      (∀ a b : ℝ, α a b = α b a) ∧
      (∀ a b : ℝ, β a b = β b a) ∧
      (∃ x₀ : ℝ, 1 ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ 1 / 2) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ m n : ℕ, 1 ≤ α (u m) (u n) ∧ β (u m) (u n) ≤ 1 / 2) →
        DConverges (Metric.symmetrizeDist D) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, 1 ≤ α x (u (φ k)) ∧ β x (u (φ k)) ≤ 1 / 2) ∧
      ¬ ∃ x : ℝ, f x = x := by
  dsimp only
  obtain ⟨hadm, hcontr, hnofix⟩ := halving_step_adm
  refine ⟨isT0QuasiPseudometricType_dist, isBicomplete_dist_iff_completeSpace.mpr inferInstance,
    hadm, hcontr, fun a b ↦ ?_, fun _ _ ↦ rfl, ?_, ?_, hnofix⟩
  · have heq : (0 < a ∧ 0 < b ∧ (a = b ∨ a = 2 * b ∨ b = 2 * a)) ↔
        (0 < b ∧ 0 < a ∧ (b = a ∨ b = 2 * a ∨ a = 2 * b)) := by tauto
    simp only [heq]
  · refine ⟨1, ?_, by norm_num⟩
    norm_num
  · intro u x hall hx
    have h00 : 0 < u 0 := by
      have h1 := (hall 0 0).1
      split_ifs at h1 with h
      · exact h.1
      · norm_num at h1
    have hrel : ∀ n : ℕ, u 0 = u n ∨ u 0 = 2 * u n ∨ u n = 2 * u 0 := fun n ↦ by
      have h1 := (hall 0 n).1
      split_ifs at h1 with h
      · exact h.2.2
      · norm_num at h1
    obtain ⟨N, hN⟩ := three_point_orbit_const h00 hrel hx
    have hxpos : 0 < x := by
      have h1 := (hall N N).1
      split_ifs at h1 with h
      · exact hN N le_rfl ▸ h.1
      · norm_num at h1
    refine ⟨fun k ↦ N + k, fun a b hab ↦ Nat.add_lt_add_left hab N, fun k ↦ ⟨?_, by norm_num⟩⟩
    rw [hN (N + k) (Nat.le_add_right N k)]
    split_ifs with h
    · exact le_rfl
    · exact absurd ⟨hxpos, hxpos, Or.inl rfl⟩ h

/-- Counterexample to Corollary 2.16 (`main.tex`, lines 377–390) on
$(\mathbb{R}, \mathrm{dist}, 1)$ with respect to its all-pairs subsequence condition (ii). -/
theorem erratum_cor2_16_allPairs_counterexample :
    let D : ℝ → ℝ → ℝ := dist
    let f : ℝ → ℝ := fun x ↦ if 0 < x then x / 2 else 1
    let α : ℝ → ℝ → ℝ := fun x y ↦
      if 0 < x ∧ 0 < y ∧ (x = y ∨ x = 2 * y ∨ y = 2 * x) then 1 else 0
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      IsBicomplete D ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℝ, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      (∃ x₀ : ℝ, 1 ≤ min (α (f x₀) x₀) (α x₀ (f x₀)) ∧
        min (β (f x₀) x₀) (β x₀ (f x₀)) ≤ 1 / 2) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ m n : ℕ, 1 ≤ min (α (u m) (u n)) (α (u n) (u m)) ∧
          min (β (u m) (u n)) (β (u n) (u m)) ≤ 1 / 2) →
        DConverges (Metric.symmetrizeDist D) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ min (α x (u (φ k))) (α (u (φ k)) x) ∧
            min (β x (u (φ k))) (β (u (φ k)) x) ≤ 1 / 2) ∧
      ¬ ∃ x : ℝ, f x = x := by
  dsimp only
  obtain ⟨hT0, hcomp, hadm, hcontr, hαsymm, _, _, hsub, hnofix⟩ :=
    erratum_cor2_15_allPairs_counterexample
  refine ⟨hT0, hcomp, hadm, hcontr, ⟨1, by norm_num, by norm_num⟩, ?_, hnofix⟩
  intro u x hall hx
  have hall' : ∀ m n : ℕ,
      1 ≤ (if 0 < u m ∧ 0 < u n ∧ (u m = u n ∨ u m = 2 * u n ∨ u n = 2 * u m) then (1 : ℝ)
        else 0) ∧ (1 / 2 : ℝ) ≤ 1 / 2 := fun m n ↦ ⟨(hall m n).1.trans (min_le_left _ _), le_rfl⟩
  obtain ⟨φ, hφ, hφ_adm⟩ := hsub u x hall' hx
  refine ⟨φ, hφ, fun k ↦ ⟨?_, by norm_num⟩⟩
  have hcomm := hαsymm (u (φ k)) x
  dsimp only at hcomm
  rw [hcomm, min_self]
  exact (hφ_adm k).1

/-- Counterexample to Corollary 2.16 (`main.tex`, lines 377–390) and the final sentence of
Remark 2.11 (line 298) regarding $\min$ on $\beta$: on $(\mathbb{N}, \text{erratumNatDist}, 1)$,
every printed condition holds (including $D^s$-sequential continuity, both consecutive-pair and
all-pair $\min$-on-$\beta$ subsequence admissibility, and the $\min$-on-$\beta$ seed at $x_0 = 0$),
yet $f(n) = n + 1$ has no fixed point. -/
theorem erratum_cor2_16_minBeta_counterexample :
    let D := erratumNatDist
    let f : ℕ → ℕ := fun n ↦ n + 1
    let α : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let β : ℕ → ℕ → ℝ := fun m n ↦ if n ≤ m then 1 / 2 else 1
    IsT0QuasiPseudometricType 1 D ∧
      IsBicomplete D ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℕ, α x y * D (f x) (f y) ≤ β x y * D x y) ∧
      IsDSequentiallyContinuous (Metric.symmetrizeDist D) (Metric.symmetrizeDist D) f ∧
      (∃ x₀ : ℕ, 1 ≤ min (α (f x₀) x₀) (α x₀ (f x₀)) ∧
        min (β (f x₀) x₀) (β x₀ (f x₀)) ≤ 1 / 2) ∧
      (∀ (u : ℕ → ℕ) (x : ℕ),
        (∀ n : ℕ, 1 ≤ min (α (u (n + 1)) (u n)) (α (u n) (u (n + 1))) ∧
          min (β (u (n + 1)) (u n)) (β (u n) (u (n + 1))) ≤ 1 / 2) →
        DConverges (Metric.symmetrizeDist D) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ min (α x (u (φ k))) (α (u (φ k)) x) ∧
            min (β x (u (φ k))) (β (u (φ k)) x) ≤ 1 / 2) ∧
      (∀ (u : ℕ → ℕ) (x : ℕ),
        (∀ m n : ℕ, 1 ≤ min (α (u m) (u n)) (α (u n) (u m)) ∧
          min (β (u m) (u n)) (β (u n) (u m)) ≤ 1 / 2) →
        DConverges (Metric.symmetrizeDist D) u x →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, 1 ≤ min (α x (u (φ k))) (α (u (φ k)) x) ∧
            min (β x (u (φ k))) (β (u (φ k)) x) ≤ 1 / 2) ∧
      ¬ ∃ x : ℕ, f x = x := by
  dsimp only
  have hmin_beta : ∀ m n : ℕ,
      min (if n ≤ m then (1 / 2 : ℝ) else 1) (if m ≤ n then (1 / 2 : ℝ) else 1) ≤ 1 / 2 :=
    fun m n ↦ by
      rcases le_total n m with hnm | hmn
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
  refine ⟨isT0QuasiPseudometricType_one_erratumNatDist, isBicomplete_erratumNatDist,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isCAlphaBetaAdmissible_iff.mpr
      ⟨zero_lt_one, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by split_ifs <;> norm_num,
        fun _ _ _ ↦ le_rfl, fun x y hxy ↦ ?_, by norm_num, by norm_num⟩
    by_cases hyx : y ≤ x
    · simp [Nat.succ_le_succ hyx]
    · simp only [hyx, ↓reduceIte] at hxy
      linarith
  · intro m n
    rw [one_mul]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [erratumNatDist_of_lt hlt, erratumNatDist_of_lt (Nat.succ_lt_succ hlt)]
      split_ifs with hle
      · exfalso; omega
      · norm_num
    · simp
    · rw [erratumNatDist_succ_succ_of_gt hgt]
      split_ifs with hle
      · exact le_rfl
      · exact absurd hgt.le hle
  · rw [isDSequentiallyContinuous_iff]
    intro u x hx
    rw [dConverges_iff] at hx ⊢
    have heq : ∀ n : ℕ, Metric.symmetrizeDist erratumNatDist (x + 1) (u n + 1) =
        Metric.symmetrizeDist erratumNatDist x (u n) := fun n ↦ by
      rw [symmetrizeDist_erratumNatDist_eq, symmetrizeDist_erratumNatDist_eq]
      split_ifs <;> first | rfl | omega
    simpa only [Function.comp_apply, heq] using hx
  · exact ⟨0, by norm_num, hmin_beta 1 0⟩
  · intro u x _ _
    exact ⟨id, strictMono_id, fun k ↦ ⟨by norm_num, hmin_beta x (u k)⟩⟩
  · intro u x _ _
    exact ⟨id, strictMono_id, fun k ↦ ⟨by norm_num, hmin_beta x (u k)⟩⟩
  · rintro ⟨x, hx⟩; omega

/-- Counterexample to Theorem 2.17 (`main.tex`, lines 403–417) on
$(\mathbb{R}, \mathrm{dist}, 1)$: condition (i) seeds $(x_0, f x_0)$ while condition (ii) tests
$(u_{n+1}, u_n)$, so every hypothesis holds vacuously along divergent doubling sequences while
$f$ has no fixed point. -/
theorem erratum_thm2_17_reversedOrder_counterexample :
    let D : ℝ → ℝ → ℝ := dist
    let f : ℝ → ℝ := fun x ↦ if 0 < x then x / 2 else 1
    let α : ℝ → ℝ → ℝ := fun x y ↦ if 0 < x ∧ y = x / 2 then 1 else 0
    let β : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    IsT0QuasiPseudometricType 1 D ∧
      IsBicomplete D ∧
      IsCAlphaBetaAdmissible 1 f α β 1 (1 / 2) ∧
      (∀ x y : ℝ, α x y * Metric.symmetrizeDist D (f x) (f y) ≤
        β x y * Metric.symmetrizeDist D x y) ∧
      (∃ x₀ : ℝ, 1 ≤ α x₀ (f x₀) ∧ β x₀ (f x₀) ≤ 1 / 2) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ),
        (∀ n : ℕ, 1 ≤ α (u (n + 1)) (u n) ∧ β (u (n + 1)) (u n) ≤ 1 / 2) →
        DConverges (Metric.symmetrizeDist D) u x →
        ∀ n : ℕ, 1 ≤ α (u n) x ∧ β (u n) x ≤ 1 / 2) ∧
      ¬ ∃ x : ℝ, f x = x := by
  dsimp only
  refine ⟨isT0QuasiPseudometricType_dist, isBicomplete_dist_iff_completeSpace.mpr inferInstance,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine isCAlphaBetaAdmissible_iff.mpr
      ⟨zero_lt_one, by norm_num, fun _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by norm_num,
        fun x y hxy ↦ ?_, fun _ _ _ ↦ by norm_num, by norm_num, by norm_num⟩
    by_cases h : 0 < x ∧ y = x / 2
    · rcases h with ⟨hx, rfl⟩
      simp [hx, half_pos hx]
    · simp only [h, ↓reduceIte] at hxy
      norm_num at hxy
  · intro x y
    rw [Metric.symmetrizeDist_dist]
    by_cases h : 0 < x ∧ y = x / 2
    · rcases h with ⟨hx, rfl⟩
      have hfx : (if 0 < x then x / 2 else 1) = x / 2 := by simp [hx]
      have hfy : (if 0 < x / 2 then x / 2 / 2 else 1) = x / 2 / 2 := by simp [half_pos hx]
      have hα : (if 0 < x ∧ x / 2 = x / 2 then (1 : ℝ) else 0) = 1 := by simp [hx]
      rw [hfx, hfy, hα, one_mul, Real.dist_eq, Real.dist_eq]
      have heq : |x / 2 - x / 2 / 2| = (1 / 2 : ℝ) * |x - x / 2| := by
        rw [show x / 2 - x / 2 / 2 = (1 / 2 : ℝ) * (x - x / 2) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact heq.le
    · simp only [h, ↓reduceIte, zero_mul]
      exact mul_nonneg (by norm_num) dist_nonneg
  · refine ⟨1, ?_, by norm_num⟩
    norm_num
  · intro u x hseq hx
    exfalso
    have hstep : ∀ n : ℕ, 0 < u (n + 1) ∧ u n = u (n + 1) / 2 := fun n ↦ by
      have h1 := (hseq n).1
      split_ifs at h1 with h
      · exact h
      · norm_num at h1
    have hu0 : 0 < u 0 := (hstep 0).2 ▸ half_pos (hstep 0).1
    have hmono : ∀ n : ℕ, u 0 ≤ u n := fun n ↦ by
      induction n with
      | zero => exact le_rfl
      | succ k ih => have hk := (hstep k).2; linarith
    have hconv : Filter.Tendsto (fun n ↦ dist x (u n)) Filter.atTop (nhds 0) := by
      simpa only [dConverges_iff, Metric.symmetrizeDist_dist] using hx
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp hconv).2 (u 0 / 2) (half_pos hu0))
    have h1 : dist (u N) x < u 0 / 2 := by rw [dist_comm]; exact hN N le_rfl
    have htri :=
      (dist_triangle (u N) x (u (N + 1))).trans_lt (add_lt_add h1 (hN (N + 1) (Nat.le_succ N)))
    have hdist_step : u 0 ≤ dist (u N) (u (N + 1)) := by
      rw [Real.dist_eq, (hstep N).2, abs_of_neg (by linarith [(hstep N).1])]
      have hN_ge := hmono N
      linarith [(hstep N).2]
    linarith
  · rintro ⟨x, hx⟩
    split_ifs at hx <;> linarith

end RealAndSymmErrata

end Papers.arxiv_1505_04050
