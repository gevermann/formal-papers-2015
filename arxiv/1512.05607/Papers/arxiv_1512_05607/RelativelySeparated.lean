module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Chlebík, "On the Erdős
   similarity problem", arXiv:1512.05607v1, https://arxiv.org/abs/1512.05607. Original paper
   copyright (c) 2015 Miroslav Chlebík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1512_05607.LocallyPeriodic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Probabilistic Non-Universality for Large Relatively Separated Subsets

This module formalizes Section 5 (Non-universality of sets with large relatively
$\delta$-separated subsets) of Miroslav Chlebík, *On the Erdős similarity problem*
(`arXiv:1512.05607v1`), under standard Lean axioms.

For a subset $X \subseteq \mathbb{R}$, we define the $n$-point maximal relative separation
$\delta_n(X)$ and the $\delta$-separated cardinality invariant $N_\delta(X)$, establish the
asymptotic equivalences characterizing the subexponential separation condition, prove the
probabilistic non-universality theorem for sets containing large relatively separated subsets,
deduce infinite-intersection / cofinite-copy avoidance and positive-measure non-universality, and
establish the dyadic scaling identity $\mu_{2^{-r} X} = \mu_X$ on strips and `simPlane` together
with explicit intended-domain witnesses satisfying all theorem hypotheses.

## Main declarations

* `Papers.arxiv_1512_05607.relSepGap`,
  `Papers.arxiv_1512_05607.relSepMaxCard`: the invariants $\delta_n(X)$ and $N_\delta(X)$, with
  unconditional upper bounds and positivity / finiteness guards.
* `Papers.arxiv_1512_05607.exists_relSeparated_iff_forall_neg_log_relSepGap_div_lt`,
  `Papers.arxiv_1512_05607.exists_relSeparated_iff_liminf_eq_zero`,
  `Papers.arxiv_1512_05607.exists_relSeparated_iff_forall_lt_relSepMaxCard`,
  `Papers.arxiv_1512_05607.exists_relSeparated_iff_limsup_eq_top`: asymptotic equivalences
  relating the subexponential separation condition to $\liminf_n (-\log \delta_n(X))/n = 0$ and
  $\limsup_{\delta \to 0^+} N_\delta(X) / (-\log \delta) = \infty$.
* `Papers.arxiv_1512_05607.isRelativelyDeltaSeparatedTuple_of_div_first_ge`: comparison with
  Kolountzakis's separation criterion.
* `Papers.arxiv_1512_05607.dyadicGeomSet`,
  `Papers.arxiv_1512_05607.bushOuterMeasure_dyadicGeomSet_smul_Icc_prod`,
  `Papers.arxiv_1512_05607.bushOuterMeasure_dyadicGeomSet_smul_simPlane`: scaling invariance of
  $\mu_X$ on strips and on `simPlane` for the dyadic geometric sequence $\{2^{-k}\}_{k=0}^\infty$.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 5, `\label{sec-five}`, lines 796–916):
* Invariants $\delta_n(X)$ and $N_\delta(X)$, Kolountzakis comparison, and asymptotic equivalences
  (lines 798–825): `relSepGap`, `relSepMaxCard`,
  `isRelativelyDeltaSeparatedTuple_of_div_first_ge`,
  `exists_relSeparated_iff_forall_neg_log_relSepGap_div_lt`,
  `exists_relSeparated_iff_liminf_eq_zero`,
  `exists_relSeparated_iff_forall_lt_relSepMaxCard`,
  `exists_relSeparated_iff_limsup_eq_top`.
* Geometric-sequence remark (lines 896–906): `dyadicGeomSet`,
  `bushOuterMeasure_dyadicGeomSet_smul_Icc_prod`,
  `bushOuterMeasure_dyadicGeomSet_smul_simPlane`.
* Theorem 15 (`\label{fifteen}`, lines 828–892) and intended-domain witnesses are formalized in
  `Papers.arxiv_1512_05607.RelativelySeparatedThm`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise BigOperators

namespace Papers.arxiv_1512_05607

/-! ### Relative separation invariants $\delta_n(X)$ and $N_\delta(X)$ -/

/-- The supremal relative separation `δ_n(X)` over all `n`-element relatively `δ`-separated
subsets `Y ⊆ X`. -/
noncomputable def relSepGap (X : Set ℝ) (n : ℕ) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y δ}

theorem relSepGap_def (X : Set ℝ) (n : ℕ) : relSepGap X n =
    sSup {δ : ℝ | 0 < δ ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y δ} := by
  rw [relSepGap]

/-- The maximal cardinality `N_δ(X)` of a relatively `δ`-separated subset `Y ⊆ X`. -/
noncomputable def relSepMaxCard (X : Set ℝ) (δ : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y δ ∧ Y.ncard = k}

theorem relSepMaxCard_def (X : Set ℝ) (δ : ℝ) : relSepMaxCard X δ =
    sSup {k : ℕ | ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y δ ∧ Y.ncard = k} := by
  rw [relSepMaxCard]

private lemma relSepGap_mem_le_one_div {X : Set ℝ} {n : ℕ} (hn : 3 ≤ n) {δ : ℝ}
    (hδ : δ ∈ {d : ℝ | 0 < d ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y d}) :
    δ ≤ 1 / ((n : ℝ) - 1) := by
  rcases hδ with ⟨hδ_pos, Y, _, _, hYcard, hYsep⟩
  have hle : (Y.ncard : ℝ) ≤ 1 / δ + 1 := hYsep.ncard_le hδ_pos
  rw [hYcard] at hle
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul : ((n : ℝ) - 1) * δ ≤ 1 := by
    have := (le_div_iff₀ hδ_pos).mp (by linarith : (n : ℝ) - 1 ≤ 1 / δ)
    linarith
  exact (le_div_iff₀ hn1).mpr (by linarith)

private lemma relSepGap_set_bddAbove_div (X : Set ℝ) {n : ℕ} (hn : 3 ≤ n) :
    BddAbove
      {δ : ℝ | 0 < δ ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y δ} :=
  ⟨1 / ((n : ℝ) - 1), fun _ hδ ↦ relSepGap_mem_le_one_div hn hδ⟩

/-- Unconditional upper bound: for `n ≥ 3`, `relSepGap X n ≤ 1 / (n - 1)`. -/
theorem relSepGap_le_one_div {X : Set ℝ} {n : ℕ} (hn : 3 ≤ n) :
    relSepGap X n ≤ 1 / ((n : ℝ) - 1) := by
  let S : Set ℝ :=
    {δ : ℝ | 0 < δ ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y δ}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [relSepGap_def]
    change sSup S ≤ 1 / ((n : ℝ) - 1)
    rw [hemp, Real.sSup_empty]
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  · rw [relSepGap_def]
    exact csSup_le hne fun _ hδ ↦ relSepGap_mem_le_one_div hn hδ

/-- Unconditional upper bound `relSepGap X n ≤ 1` for `n ≥ 3`. -/
theorem relSepGap_le_one {X : Set ℝ} {n : ℕ} (hn : 3 ≤ n) : relSepGap X n ≤ 1 := by
  have hn2 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (relSepGap_le_one_div hn).trans (div_le_one_of_le₀ hn2 (by positivity))

private lemma exists_relSeparated_of_strictAnti_tuple {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ}
    (hx : StrictAnti x) :
    ∃ δ : ℝ, 0 < δ ∧ IsRelativelyDeltaSeparatedTuple hk x δ := by
  let f : Fin (k - 1) → ℝ := fun i ↦
    (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) / (x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩)
  let δ : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f
  have hpos : ∀ i : Fin (k - 1), 0 < f i := fun i ↦ by
    dsimp only [f]
    have hnum : 0 < x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ :=
      sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
    have hden : 0 < x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩ :=
      sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
    exact div_pos hnum hden
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f
  have hδ_pos : 0 < δ := by
    change 0 < Finset.univ.inf' _ f
    rw [hi₀]
    exact hpos i₀
  refine ⟨δ, hδ_pos, ?_⟩
  rw [isRelativelyDeltaSeparatedTuple_def]
  exact ⟨hx, fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩

/-- For any infinite set `X ⊆ ℝ` and `n ≥ 3`, `0 < relSepGap X n ≤ 1 / (n - 1)`. -/
theorem relSepGap_pos_and_le_of_infinite {X : Set ℝ} (hX : X.Infinite) {n : ℕ} (hn : 3 ≤ n) :
    0 < relSepGap X n ∧ relSepGap X n ≤ 1 / ((n : ℝ) - 1) := by
  obtain ⟨Y, hYX, hYfin, hYcard⟩ := hX.exists_subset_ncard_eq n
  obtain ⟨m, hm, x, hx_anti, hx_range⟩ := exists_strictAnti_range_eq_iff.mpr ⟨hYfin, by omega⟩
  obtain ⟨δ, hδ_pos, hsep⟩ := exists_relSeparated_of_strictAnti_tuple hm hx_anti
  have hYsep : IsRelativelyDeltaSeparated Y δ := by
    rw [isRelativelyDeltaSeparated_def]
    exact ⟨m, hm, x, hx_range, hsep⟩
  have hmem : δ ∈ {d : ℝ | 0 < d ∧ ∃ Z ⊆ X, Z.Finite ∧ Z.ncard = n ∧
      IsRelativelyDeltaSeparated Z d} :=
    ⟨hδ_pos, Y, hYX, hYfin, hYcard, hYsep⟩
  have hle : δ ≤ relSepGap X n := by
    rw [relSepGap_def]
    exact le_csSup (relSepGap_set_bddAbove_div X hn) hmem
  exact ⟨hδ_pos.trans_le hle, relSepGap_le_one_div hn⟩

/-- Nonnegativity of `relSepGap X n` for `n ≥ 3`. -/
theorem relSepGap_nonneg (X : Set ℝ) {n : ℕ} (hn : 3 ≤ n) : 0 ≤ relSepGap X n := by
  let S : Set ℝ :=
    {δ : ℝ | 0 < δ ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y δ}
  rw [relSepGap_def]
  rcases S.eq_empty_or_nonempty with hemp | hne
  · change 0 ≤ sSup S
    rw [hemp, Real.sSup_empty]
  · obtain ⟨δ, hδ⟩ := hne
    exact hδ.1.le.trans (le_csSup (relSepGap_set_bddAbove_div X hn) hδ)

private lemma relSepMaxCard_mem_le {X : Set ℝ} {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : k ∈ {m : ℕ | ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y δ ∧ Y.ncard = m}) :
    k ≤ Nat.floor (1 / δ) + 1 := by
  rcases hk with ⟨Y, _, hsep, rfl⟩
  have hle : (Y.ncard : ℝ) ≤ 1 / δ + 1 := hsep.ncard_le hδ
  have hlt : (Y.ncard : ℝ) < (Nat.floor (1 / δ) : ℝ) + 2 := by
    linarith [Nat.lt_floor_add_one (1 / δ)]
  have hnat : Y.ncard < Nat.floor (1 / δ) + 2 := by exact_mod_cast hlt
  omega

/-- Guard lemma for `relSepMaxCard`: whenever `0 < δ`, the cardinality set `{k | ∃ Y ⊆ X, ...}`
is bounded above by `Nat.floor (1 / δ) + 1`, so `sSup` never hits `0` by unboundedness. -/
theorem relSepMaxCard_bddAbove (X : Set ℝ) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove {k : ℕ | ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y δ ∧ Y.ncard = k} :=
  ⟨Nat.floor (1 / δ) + 1, fun _ hk ↦ relSepMaxCard_mem_le hδ hk⟩

/-- Upper bound `relSepMaxCard X δ ≤ Nat.floor (1 / δ) + 1` for `0 < δ`. -/
theorem relSepMaxCard_le_floor_add_one (X : Set ℝ) {δ : ℝ} (hδ : 0 < δ) :
    relSepMaxCard X δ ≤ Nat.floor (1 / δ) + 1 := by
  rw [relSepMaxCard_def]
  exact csSup_le' fun _ hk ↦ relSepMaxCard_mem_le hδ hk

/-- Lower bound on `relSepMaxCard`: if `Y ⊆ X` is relatively `δ`-separated with `0 < δ`, then
`Y.ncard ≤ relSepMaxCard X δ`. -/
theorem ncard_le_relSepMaxCard {X Y : Set ℝ} {δ : ℝ} (hδ : 0 < δ) (hYX : Y ⊆ X)
    (hY : IsRelativelyDeltaSeparated Y δ) : Y.ncard ≤ relSepMaxCard X δ := by
  rw [relSepMaxCard_def]
  exact le_csSup (relSepMaxCard_bddAbove X hδ) ⟨Y, hYX, hY, rfl⟩

/-- Attainment of `relSepMaxCard`: whenever `0 < δ` and `0 < relSepMaxCard X δ`, there exists a
relatively `δ`-separated subset `Y ⊆ X` of cardinality `relSepMaxCard X δ`. -/
theorem exists_relSeparated_ncard_eq_relSepMaxCard {X : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpos : 0 < relSepMaxCard X δ) :
    ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y δ ∧ Y.ncard = relSepMaxCard X δ := by
  let S : Set ℕ := {k : ℕ | ∃ Y ⊆ X, IsRelativelyDeltaSeparated Y δ ∧ Y.ncard = k}
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : relSepMaxCard X δ = 0 := by
      rw [relSepMaxCard_def]
      change sSup S = 0
      rw [hemp]
      simp
    omega
  rw [relSepMaxCard_def]
  exact Nat.sSup_mem hSne (relSepMaxCard_bddAbove X hδ)

/-- If `n ≥ 3` and `δ < relSepGap X n`, then there exists an `n`-element strictly decreasing tuple
in `X` that is relatively `δ`-separated. -/
theorem exists_tuple_relSeparated_of_lt_relSepGap {X : Set ℝ} {n : ℕ} (hn : 3 ≤ n) {δ : ℝ}
    (hδ : δ < relSepGap X n) (hpos : 0 < relSepGap X n) :
    ∃ x : Fin n → ℝ, StrictAnti x ∧ (∀ i, x i ∈ X) ∧
      IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ n) x δ := by
  let S : Set ℝ :=
    {d : ℝ | 0 < d ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y d}
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : relSepGap X n = 0 := by
      rw [relSepGap_def]
      change sSup S = 0
      rw [hemp, Real.sSup_empty]
    linarith
  have hδ' : δ < sSup S := by rwa [relSepGap_def] at hδ
  obtain ⟨d, ⟨_, Y, hYX, hYfin, hYcard, hYd⟩, hδd⟩ :=
    (lt_csSup_iff (relSepGap_set_bddAbove_div X hn) hSne).mp hδ'
  obtain ⟨m, hm, x, hx_anti, hx_range⟩ :=
    exists_strictAnti_range_eq_iff.mpr ⟨hYfin, by omega⟩
  have hm_eq : m = n := by
    have hc := Set.ncard_range_of_injective hx_anti.injective
    rw [Nat.card_fin, hx_range, hYcard] at hc
    exact hc.symm
  subst hm_eq
  have hxt : IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ m) x d :=
    (isRelativelyDeltaSeparated_range_iff (by omega) hx_anti).mp (hx_range.symm ▸ hYd)
  exact ⟨x, hx_anti, fun i ↦ hYX (hx_range ▸ ⟨i, rfl⟩), hxt.mono hδd.le⟩

/-! ### Asymptotic equivalences for the subexponential separation condition -/

private lemma relSep_tuple_forces_large_n {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < 1)
    {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : StrictAnti x)
    (hsep : ∀ i : Fin (n - 1), (1 - σ) ^ n ≤
      (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) / (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) :
    (1 - σ) ^ n ≤ 1 / ((n : ℝ) - 1) := by
  have hrel : IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ n) x ((1 - σ) ^ n) := by
    rw [isRelativelyDeltaSeparatedTuple_def]
    exact ⟨hx, hsep⟩
  have hmul := hrel.mul_sub_one_le_one
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hmul
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (le_div_iff₀ hn1).mpr (by linarith)

/-- For any `0 < σ < 1` and any integer `N`, the relative-separation hypothesis forces the
existence of a relatively `(1 - σ)^n`-separated tuple in `X` of length `n ≥ max N 3`. -/
private lemma exists_relSeparated_large_n {X : Set ℝ}
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩))
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (N : ℕ) :
    ∃ (n : ℕ) (_ : max N 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩) := by
  let M : ℕ := max N 3
  let σ' : ℝ := min (σ / 2) (1 - ((3 : ℝ) / 4) ^ (1 / (M : ℝ)))
  have hM_ge3 : (3 : ℝ) ≤ M := by exact_mod_cast le_max_right N 3
  have hM_pos : (0 : ℝ) < M := by linarith
  have hbase_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have hbase_lt1 : (3 : ℝ) / 4 < 1 := by norm_num
  have hrpow_lt1 : ((3 : ℝ) / 4) ^ (1 / (M : ℝ)) < 1 :=
    Real.rpow_lt_one hbase_pos.le hbase_lt1 (by positivity)
  have hrpow_pos : 0 < ((3 : ℝ) / 4) ^ (1 / (M : ℝ)) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hσ'_pos : 0 < σ' := lt_min (by positivity) (by linarith)
  have hσ'_lt_half : σ' ≤ σ / 2 := min_le_left _ _
  have hσ'_lt1 : σ' < 1 := by linarith
  obtain ⟨n, hn3, x, hx_anti, hx_mem, hsep⟩ := hX_sep σ' hσ'_pos hσ'_lt1
  have hbd := relSep_tuple_forces_large_n hσ'_pos hσ'_lt1 hn3 hx_anti hsep
  have hn_ge_M : M ≤ n := by
    by_contra hlt
    push Not at hlt
    have hpow_ge_M : (1 - σ') ^ M ≤ (1 - σ') ^ n :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hlt.le
    have h1 : ((3 : ℝ) / 4) ^ (1 / (M : ℝ)) ≤ 1 - σ' := by
      have := min_le_right (σ / 2) (1 - ((3 : ℝ) / 4) ^ (1 / (M : ℝ)))
      linarith
    have hpow_eq : (3 : ℝ) / 4 ≤ (1 - σ') ^ M := calc
      (3 : ℝ) / 4
          = (((3 : ℝ) / 4) ^ (1 / (M : ℝ))) ^ (M : ℝ) := by
            rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hM_pos.ne', Real.rpow_one]
        _ = (((3 : ℝ) / 4) ^ (1 / (M : ℝ))) ^ M := by rw [Real.rpow_natCast]
        _ ≤ (1 - σ') ^ M := pow_le_pow_left₀ hrpow_pos.le h1 M
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hdiv_le : 1 / ((n : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn_ge2
    linarith
  refine ⟨n, hn_ge_M, x, hx_anti, hx_mem, fun i ↦ ?_⟩
  have hpow_mono : (1 - σ) ^ n ≤ (1 - σ') ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  exact hpow_mono.trans (hsep i)

/-- For any set `X` of cardinality at least `3`, quantifying over all `σ > 0` in the relative
separation condition is equivalent to quantifying over `σ ∈ (0, 1)`. -/
theorem forall_pos_relSeparated_iff_Ioo {X : Set ℝ} (hX3 : ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = 3) :
    (∀ σ : ℝ, 0 < σ → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) ↔
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) := by
  constructor
  · intro h σ hσ0 _
    exact h σ hσ0
  · intro h σ hσ0
    by_cases hσ1 : σ < 1
    · exact h σ hσ0 hσ1
    · push Not at hσ1
      obtain ⟨Y, hYX, hYfin, hYcard⟩ := hX3
      obtain ⟨m, hm, x, hx_anti, hx_range⟩ :=
        exists_strictAnti_range_eq_iff.mpr ⟨hYfin, by omega⟩
      have hm_eq : m = 3 := by
        have hc := Set.ncard_range_of_injective hx_anti.injective
        rw [Nat.card_fin, hx_range, hYcard] at hc
        exact hc.symm
      subst hm_eq
      refine ⟨3, le_rfl, x, hx_anti, fun i ↦ hYX (hx_range ▸ ⟨i, rfl⟩), fun i ↦ ?_⟩
      have hpow : (1 - σ) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (by linarith)
      have hnum : 0 < x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ :=
        sub_pos.mpr (hx_anti (Fin.mk_lt_mk.mpr (by omega)))
      have hden : 0 < x ⟨0, by omega⟩ - x ⟨2, by omega⟩ :=
        sub_pos.mpr (hx_anti (Fin.mk_lt_mk.mpr (by omega)))
      exact hpow.trans (div_pos hnum hden).le

/-- Subexponential relative separation is equivalent to the elementary `ε`-`N` characterization
of `liminf_{n → ∞} (-log δ_n(X)) / n = 0`. -/
theorem exists_relSeparated_iff_forall_neg_log_relSepGap_div_lt {X : Set ℝ} (hX : X.Infinite) :
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 3 ≤ n ∧ -Real.log (relSepGap X n) / (n : ℝ) < ε) := by
  constructor
  · intro hsep ε hε N
    let σ : ℝ := 1 - Real.exp (-ε / 2)
    have hσ_pos : 0 < σ := by
      dsimp only [σ]
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε / 2 < 0)]
    have hσ_lt : σ < 1 := by
      dsimp only [σ]
      linarith [Real.exp_pos (-ε / 2)]
    obtain ⟨n, hnN, x, hx_anti, hx_mem, hx_sep⟩ :=
      exists_relSeparated_large_n hsep hσ_pos hσ_lt N
    have hn3 : 3 ≤ n := (le_max_right N 3).trans hnN
    have hNle : N ≤ n := (le_max_left N 3).trans hnN
    have hpow_pos : 0 < (1 - σ) ^ n := pow_pos (by linarith) n
    have hYsep : IsRelativelyDeltaSeparated (Set.range x) ((1 - σ) ^ n) := by
      rw [isRelativelyDeltaSeparated_def]
      refine ⟨n, by omega, x, rfl, ?_⟩
      rw [isRelativelyDeltaSeparatedTuple_def]
      exact ⟨hx_anti, hx_sep⟩
    have hmem : (1 - σ) ^ n ∈
        {d : ℝ | 0 < d ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y d} := by
      refine ⟨hpow_pos, Set.range x, Set.range_subset_iff.mpr hx_mem, Set.finite_range x, ?_,
        hYsep⟩
      rw [Set.ncard_range_of_injective hx_anti.injective, Nat.card_fin]
    have hle_gap : (1 - σ) ^ n ≤ relSepGap X n := by
      rw [relSepGap_def]
      exact le_csSup (relSepGap_set_bddAbove_div X hn3) hmem
    have hgap_pos : 0 < relSepGap X n := hpow_pos.trans_le hle_gap
    have hlog_le : -Real.log (relSepGap X n) ≤ -Real.log ((1 - σ) ^ n) :=
      neg_le_neg (Real.log_le_log hpow_pos hle_gap)
    have hlog_pow : -Real.log ((1 - σ) ^ n) = (n : ℝ) * (ε / 2) := by
      rw [Real.log_pow]
      have h1σ : 1 - σ = Real.exp (-ε / 2) := by dsimp only [σ]; ring
      rw [h1σ, Real.log_exp]
      ring
    have hn_pos : (0 : ℝ) < n := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    refine ⟨n, hNle, hn3, ?_⟩
    calc
      -Real.log (relSepGap X n) / (n : ℝ)
          ≤ ((n : ℝ) * (ε / 2)) / (n : ℝ) := by
            gcongr
            linarith
        _ = ε / 2 := mul_div_cancel_left₀ _ hn_pos.ne'
        _ < ε := by linarith
  · intro hlim σ hσ hσ1
    let ε : ℝ := -Real.log (1 - σ)
    have hε_pos : 0 < ε := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    obtain ⟨n, _, hn3, hn_lt⟩ := hlim ε hε_pos 3
    have hn_pos : (0 : ℝ) < n := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    obtain ⟨hgap_pos, _⟩ := relSepGap_pos_and_le_of_infinite hX hn3
    have hneg_log_lt : -Real.log (relSepGap X n) < (n : ℝ) * ε := by
      linarith [(div_lt_iff₀ hn_pos).mp hn_lt]
    have hlog_lt : Real.log ((1 - σ) ^ n) < Real.log (relSepGap X n) := by
      rw [Real.log_pow]
      dsimp only [ε] at hneg_log_lt
      linarith
    have hpow_lt : (1 - σ) ^ n < relSepGap X n :=
      (Real.log_lt_log_iff (pow_pos (by linarith) n) hgap_pos).mp hlog_lt
    obtain ⟨x, hx_anti, hx_mem, hxt⟩ :=
      exists_tuple_relSeparated_of_lt_relSepGap hn3 hpow_lt hgap_pos
    rw [isRelativelyDeltaSeparatedTuple_def] at hxt
    exact ⟨n, hn3, x, hx_anti, hx_mem, hxt.2⟩

/-- `EReal`-valued formulation: for an infinite set `X ⊆ ℝ`, subexponential relative separation
is equivalent to `liminf_{n → ∞} (-log δ_n(X)) / n = 0`. -/
theorem exists_relSeparated_iff_liminf_eq_zero {X : Set ℝ} (hX : X.Infinite) :
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) ↔
    Filter.liminf (fun n : ℕ ↦ ((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal))
      Filter.atTop = 0 := by
  have hnonneg : ∀ n : ℕ, (0 : EReal) ≤ ((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal) := by
    intro n
    exact_mod_cast show (0 : ℝ) ≤ -Real.log (relSepGap X n) / (n : ℝ) by
      by_cases hn3 : 3 ≤ n
      · obtain ⟨hpos, hle⟩ := relSepGap_pos_and_le_of_infinite hX hn3
        have hn2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
          linarith
        have hle1 : relSepGap X n ≤ 1 := hle.trans (by
          calc
            1 / ((n : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
            _ ≤ 1 := by norm_num)
        have hlog : Real.log (relSepGap X n) ≤ 0 := Real.log_nonpos hpos.le hle1
        exact div_nonneg (by linarith) (Nat.cast_nonneg n)
      · by_cases hn2 : n = 2
        · subst hn2
          have hnonneg2 : 0 ≤ relSepGap X 2 := by
            rw [relSepGap_def]
            exact Real.sSup_nonneg fun _ hδ ↦ hδ.1.le
          have hle1 : relSepGap X 2 ≤ 1 := by
            rw [relSepGap_def]
            refine Real.sSup_le (fun δ hδ ↦ ?_) zero_le_one
            rcases hδ with ⟨hδ_pos, Y, _, _, hYcard, hYsep⟩
            have hle := hYsep.ncard_le hδ_pos
            rw [hYcard] at hle
            have : (2 : ℝ) ≤ 1 / δ + 1 := by exact_mod_cast hle
            have h1_div : (1 : ℝ) ≤ 1 / δ := by linarith
            have hδ1 : δ ≤ 1 := by
              have := (le_div_iff₀ hδ_pos).mp h1_div
              linarith
            exact hδ1
          have hlog : Real.log (relSepGap X 2) ≤ 0 := Real.log_nonpos hnonneg2 hle1
          exact div_nonneg (by linarith) (Nat.cast_nonneg 2)
        · have hemp :
              {δ : ℝ | 0 < δ ∧ ∃ Y ⊆ X, Y.Finite ∧ Y.ncard = n ∧ IsRelativelyDeltaSeparated Y δ} =
                ∅ := by
            ext δ
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            rintro _ ⟨Y, _, _, hYcard, hsep⟩
            have h2 : 2 ≤ Y.ncard := hsep.two_le_ncard
            omega
          have h0 : relSepGap X n = 0 := by
            rw [relSepGap_def, hemp, Real.sSup_empty]
          simp [h0]
  rw [exists_relSeparated_iff_forall_neg_log_relSepGap_div_lt hX, Filter.liminf_eq]
  constructor
  · intro h
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, Filter.Eventually.of_forall hnonneg⟩ ?_
      intro a ha
      by_contra hgt
      push Not at hgt
      rcases eq_top_or_lt_top a with ha_top | htop
      · rw [ha_top] at ha
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
        have hle_top : (⊤ : EReal) ≤ ((-Real.log (relSepGap X N) / (N : ℝ) : ℝ) : EReal) :=
          hN N le_rfl
        exact not_lt_of_ge hle_top (EReal.coe_lt_top _)
      · have ha_ne_bot : a ≠ ⊥ :=
          ne_of_gt (lt_of_le_of_lt (by norm_num : (⊥ : EReal) ≤ 0) hgt)
        have ha_pos : 0 < a.toReal := EReal.toReal_pos hgt htop.ne
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
        obtain ⟨n, hnN, _, hn_lt⟩ := h a.toReal ha_pos N
        have hle_a : a ≤ ((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal) := hN n hnN
        have hcoe : (((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal)) < a := by
          calc
            (((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal)) < (a.toReal : EReal) := by
              exact_mod_cast hn_lt
            _ = a := EReal.coe_toReal htop.ne ha_ne_bot
        exact not_lt_of_ge hle_a hcoe
    · exact le_csSup ⟨⊤, fun _ _ ↦ le_top⟩ (Filter.Eventually.of_forall hnonneg)
  · intro heq ε hε N
    by_contra hnone
    push Not at hnone
    have hev : ∀ᶠ n in Filter.atTop,
        (ε : EReal) ≤ ((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal) := by
      rw [Filter.eventually_atTop]
      refine ⟨max N 3, fun n hn ↦ ?_⟩
      exact_mod_cast hnone n ((le_max_left N 3).trans hn) ((le_max_right N 3).trans hn)
    have hle : (ε : EReal) ≤
        sSup {a : EReal |
          ∀ᶠ n in Filter.atTop, a ≤ ((-Real.log (relSepGap X n) / (n : ℝ) : ℝ) : EReal)} :=
      le_csSup ⟨⊤, fun _ _ ↦ le_top⟩ hev
    rw [heq] at hle
    have hε0 : (ε : EReal) ≤ 0 := hle
    have hε_le : ε ≤ 0 := by exact_mod_cast hε0
    linarith

/-- Subexponential relative separation is equivalent to unbounded growth of
`N_δ(X) / (-log δ)` as `δ → 0⁺`. -/
theorem exists_relSeparated_iff_forall_lt_relSepMaxCard (X : Set ℝ) :
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) ↔
    (∀ C : ℝ, 0 < C → ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ δ ∈ Set.Ioo (0 : ℝ) δ₀, C * (-Real.log δ) < (relSepMaxCard X δ : ℝ)) := by
  constructor
  · intro hsep C hC δ₀ hδ₀
    let σ : ℝ := 1 - Real.exp (-1 / (2 * C))
    have hσ_pos : 0 < σ := by
      dsimp only [σ]
      linarith [Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity : (0 : ℝ) < 2 * C))]
    have hσ_lt : σ < 1 := by
      dsimp only [σ]
      linarith [Real.exp_pos (-1 / (2 * C))]
    let N : ℕ := max 3 (Nat.ceil (1 / min δ₀ (1 / 2)) + 2)
    obtain ⟨n, hnN, x, hx_anti, hx_mem, hx_sep⟩ :=
      exists_relSeparated_large_n hsep hσ_pos hσ_lt N
    have hN_ge3 : 3 ≤ N := le_max_left 3 _
    have hn3 : 3 ≤ n := hN_ge3.trans ((le_max_left N 3).trans hnN)
    have hn_ge_N : N ≤ n := (le_max_left N 3).trans hnN
    have hn_ceil : Nat.ceil (1 / min δ₀ (1 / 2)) + 2 ≤ n :=
      (le_max_right 3 _).trans hn_ge_N
    let δ : ℝ := (1 - σ) ^ n
    have hδ_pos : 0 < δ := pow_pos (by linarith) n
    have hrel : IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ n) x δ := by
      rw [isRelativelyDeltaSeparatedTuple_def]
      exact ⟨hx_anti, hx_sep⟩
    have hδ_le_div : δ ≤ 1 / ((n : ℝ) - 1) := by
      have hmul := hrel.mul_sub_one_le_one
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hmul
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      exact (le_div_iff₀ hn1).mpr (by linarith)
    have hmin_pos : 0 < min δ₀ (1 / 2) := lt_min hδ₀ (by norm_num)
    have hδ_lt_min : δ < min δ₀ (1 / 2) := by
      have h1 : 1 / min δ₀ (1 / 2) < (n : ℝ) - 1 := by
        have h2 : (Nat.ceil (1 / min δ₀ (1 / 2)) : ℝ) + 2 ≤ n := by exact_mod_cast hn_ceil
        linarith [Nat.le_ceil (1 / min δ₀ (1 / 2))]
      calc
        δ ≤ 1 / ((n : ℝ) - 1) := hδ_le_div
        _ < 1 / (1 / min δ₀ (1 / 2)) := one_div_lt_one_div_of_lt (by positivity) h1
        _ = min δ₀ (1 / 2) := one_div_one_div _
    have hδ_lt_δ₀ : δ < δ₀ := hδ_lt_min.trans_le (min_le_left _ _)
    have hδ_lt_half : δ < 1 / 2 := hδ_lt_min.trans_le (min_le_right _ _)
    have hY_sep : IsRelativelyDeltaSeparated (Set.range x) δ := by
      rw [isRelativelyDeltaSeparated_def]
      exact ⟨n, by omega, x, rfl, hrel⟩
    have hcard_le : (n : ℝ) ≤ (relSepMaxCard X δ : ℝ) := by
      have hc : (Set.range x).ncard = n := by
        rw [Set.ncard_range_of_injective hx_anti.injective, Nat.card_fin]
      have hle := ncard_le_relSepMaxCard hδ_pos (Set.range_subset_iff.mpr hx_mem) hY_sep
      rw [hc] at hle
      exact_mod_cast hle
    have hlog_δ : -Real.log δ = (n : ℝ) / (2 * C) := by
      dsimp only [δ]
      rw [Real.log_pow]
      have h1σ : 1 - σ = Real.exp (-1 / (2 * C)) := by dsimp only [σ]; ring
      rw [h1σ, Real.log_exp]
      ring
    have hn_pos : (0 : ℝ) < n := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    refine ⟨δ, ⟨hδ_pos, hδ_lt_δ₀⟩, ?_⟩
    calc
      C * (-Real.log δ) = C * ((n : ℝ) / (2 * C)) := by rw [hlog_δ]
      _ = (n : ℝ) / 2 := by field_simp [hC.ne']
      _ < (n : ℝ) := by linarith
      _ ≤ (relSepMaxCard X δ : ℝ) := hcard_le
  · intro hgrowth σ hσ hσ1
    let ε : ℝ := -Real.log (1 - σ)
    have hε_pos : 0 < ε := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    let C : ℝ := 2 / ε
    have hC_pos : 0 < C := by positivity
    let δ₀ : ℝ := min (1 / 2) ((1 - σ) ^ 3)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (pow_pos (by linarith) 3)
    obtain ⟨δ, ⟨hδ_pos, hδ_lt_δ₀⟩, hcard_gt⟩ := hgrowth C hC_pos δ₀ hδ₀_pos
    have hδ_lt_half : δ < 1 / 2 := hδ_lt_δ₀.trans_le (min_le_left _ _)
    have hδ_lt_cube : δ < (1 - σ) ^ 3 := hδ_lt_δ₀.trans_le (min_le_right _ _)
    have hneg_log_gt : 3 * ε < -Real.log δ := by
      have hlog : Real.log δ < Real.log ((1 - σ) ^ 3) :=
        Real.log_lt_log hδ_pos hδ_lt_cube
      rw [Real.log_pow] at hlog
      have hlog3 : Real.log δ < 3 * Real.log (1 - σ) := by
        simpa using hlog
      dsimp only [ε]
      linarith
    have hcard_gt_six : (6 : ℝ) < (relSepMaxCard X δ : ℝ) := by
      calc
        (6 : ℝ) = C * (3 * ε) := by dsimp only [C]; field_simp [hε_pos.ne']; ring
        _ < C * (-Real.log δ) := mul_lt_mul_of_pos_left hneg_log_gt hC_pos
        _ < (relSepMaxCard X δ : ℝ) := hcard_gt
    have hn_ge7 : 7 ≤ relSepMaxCard X δ := by
      have hlt6 : (6 : ℕ) < relSepMaxCard X δ := by exact_mod_cast hcard_gt_six
      omega
    obtain ⟨Y, hYX, hYsep, hYcard⟩ :=
      exists_relSeparated_ncard_eq_relSepMaxCard hδ_pos (by omega : 0 < relSepMaxCard X δ)
    let n : ℕ := relSepMaxCard X δ
    have hn3 : 3 ≤ n := by omega
    have hpow_lt_δ : (1 - σ) ^ n < δ := by
      have h1 : (2 / ε) * (-Real.log δ) < (n : ℝ) := hcard_gt
      have h2 : (2 * (-Real.log δ)) / ε < (n : ℝ) := by
        have hdiv : (2 / ε) * (-Real.log δ) = (2 * (-Real.log δ)) / ε := by ring
        rwa [hdiv] at h1
      have h3 : 2 * (-Real.log δ) < (n : ℝ) * ε := (div_lt_iff₀ hε_pos).mp h2
      have hneg_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ_pos (by linarith))
      have hlog : Real.log ((1 - σ) ^ n) < Real.log δ := by
        rw [Real.log_pow]
        dsimp only [ε] at h3
        linarith
      exact (Real.log_lt_log_iff (pow_pos (by linarith) n) hδ_pos).mp hlog
    have hY_sub : IsRelativelyDeltaSeparated Y ((1 - σ) ^ n) :=
      hYsep.mono hpow_lt_δ.le
    obtain ⟨m, hm, x, hx_anti, hx_range⟩ :=
      exists_strictAnti_range_eq_iff.mpr ⟨hYsep.finite, by omega⟩
    have hm_eq : m = n := by
      have hc := Set.ncard_range_of_injective hx_anti.injective
      rw [Nat.card_fin, hx_range, hYcard] at hc
      exact hc.symm
    subst hm_eq
    have hxt : IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ n) x ((1 - σ) ^ n) :=
      (isRelativelyDeltaSeparated_range_iff (by omega) hx_anti).mp (hx_range.symm ▸ hY_sub)
    rw [isRelativelyDeltaSeparatedTuple_def] at hxt
    exact ⟨n, hn3, x, hx_anti, fun i ↦ hYX (hx_range ▸ ⟨i, rfl⟩), hxt.2⟩

/-- `ℝ≥0∞`-valued formulation: for any set `X ⊆ ℝ`, subexponential relative separation
is equivalent to `limsup_{δ → 0⁺} N_δ(X) / (-log δ) = ∞`. -/
theorem exists_relSeparated_iff_limsup_eq_top (X : Set ℝ) :
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) ↔
    Filter.limsup
      (fun δ : ℝ ↦ ENNReal.ofReal ((relSepMaxCard X δ : ℝ) / (-Real.log δ)))
      (nhdsWithin 0 (Set.Ioi 0)) = ⊤ := by
  rw [exists_relSeparated_iff_forall_lt_relSepMaxCard X, eq_top_iff, le_limsup_iff]
  constructor
  · intro h y hy
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    let C : ℝ := y.toReal + 1
    have hC_pos : 0 < C := by
      dsimp only [C]
      linarith [ENNReal.toReal_nonneg (a := y)]
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hcard_gt⟩ :=
      h C hC_pos (min δ₀ (1 / 2)) (lt_min hδ₀_pos (by norm_num))
    have hδ_lt_δ₀ : δ < δ₀ := hδ_lt.trans_le (min_le_left _ _)
    have hδ_lt_half : δ < 1 / 2 := hδ_lt.trans_le (min_le_right _ _)
    have hneg_log_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ_pos (by linarith))
    have hdiv_gt : C < (relSepMaxCard X δ : ℝ) / (-Real.log δ) :=
      (lt_div_iff₀ hneg_log_pos).mpr hcard_gt
    have hdiv_pos : 0 < (relSepMaxCard X δ : ℝ) / (-Real.log δ) := hC_pos.trans hdiv_gt
    have hy_lt : y < ENNReal.ofReal C := by
      calc
        y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy.ne).symm
        _ < ENNReal.ofReal C :=
          (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp only [C]; linarith)
    refine ⟨δ, ?_, ?_, hδ_pos⟩
    · apply hball
      change |δ - 0| < δ₀
      rw [sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt_δ₀
    · exact hy_lt.trans ((ENNReal.ofReal_lt_ofReal_iff hdiv_pos).mpr hdiv_gt)
  · intro htop C hC δ₀ hδ₀
    have hfreq := htop (ENNReal.ofReal C) ENNReal.ofReal_lt_top
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff] at hfreq
    obtain ⟨δ, hδ_ball, hδ_gt, hδ_pos⟩ :=
      hfreq (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 2)))
    change |δ - 0| < min δ₀ (1 / 2) at hδ_ball
    rw [sub_zero, abs_of_pos hδ_pos] at hδ_ball
    have hδ_lt_δ₀ : δ < δ₀ := hδ_ball.trans_le (min_le_left _ _)
    have hδ_lt_half : δ < 1 / 2 := hδ_ball.trans_le (min_le_right _ _)
    have hneg_log_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ_pos (by linarith))
    have hdiv_gt : C < (relSepMaxCard X δ : ℝ) / (-Real.log δ) := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hδ_gt
    exact ⟨δ, ⟨hδ_pos, hδ_lt_δ₀⟩, (lt_div_iff₀ hneg_log_pos).mp hdiv_gt⟩

/-- Comparison with Kolountzakis's separation criterion: for a positive strictly decreasing tuple
`x₁ > x₂ > ⋯ > xₙ > 0`, normalizing gaps by `x₁ - xₙ` gives a strictly larger relative
separation than normalizing by `x₁`. -/
theorem isRelativelyDeltaSeparatedTuple_of_div_first_ge {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : StrictAnti x) (hpos : 0 < x ⟨n - 1, by omega⟩) {δ : ℝ}
    (hkol : ∀ i : Fin (n - 1), δ ≤ (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) / x ⟨0, by omega⟩) :
    IsRelativelyDeltaSeparatedTuple hn x δ := by
  rw [isRelativelyDeltaSeparatedTuple_def]
  refine ⟨hx, fun i ↦ ?_⟩
  have hnum : 0 < x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ :=
    sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
  have hden1 : 0 < x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩ :=
    sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
  have hden_le : x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩ ≤ x ⟨0, by omega⟩ := by linarith
  exact (hkol i).trans (div_le_div_of_nonneg_left hnum.le hden1 hden_le)

/-! ### Geometric-sequence remark (`{2^{-k}}`) -/

/-- The dyadic geometric sequence `{2^{-k} : k ∈ ℕ}` from the concluding remark of Section 5. -/
noncomputable def dyadicGeomSet : Set ℝ := Set.range (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)

theorem dyadicGeomSet_def : dyadicGeomSet = Set.range (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) := by
  rw [dyadicGeomSet]

theorem two_inv_pow_smul_dyadicGeomSet_subset (r : ℕ) :
    (((2 : ℝ)⁻¹) ^ r) • dyadicGeomSet ⊆ dyadicGeomSet := by
  rw [dyadicGeomSet_def]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  refine ⟨r + k, ?_⟩
  simp only [smul_eq_mul, ← pow_add]

/-- On any strip `[0, 1] × B` (and more generally `[0, 2^r] × B`), dyadic rescaling of
`dyadicGeomSet` preserves `bushOuterMeasure`: `μ_{2^{-r} X}([0, 1] × B) = μ_X([0, 1] × B)`. -/
theorem bushOuterMeasure_dyadicGeomSet_smul_Icc_prod (r : ℕ) (B : Set ℝ) :
    bushOuterMeasure ((((2 : ℝ)⁻¹) ^ r) • dyadicGeomSet) (Set.Icc 0 1 ×ˢ B) =
      bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
  apply le_antisymm
  · have hscale :
        bushOuterMeasure ((((2 : ℝ)⁻¹) ^ r) • dyadicGeomSet) (Set.Icc 0 1 ×ˢ B) =
          ENNReal.ofReal (((2 : ℝ)⁻¹) ^ r) *
            bushOuterMeasure dyadicGeomSet (scaleFirst ((2 : ℝ) ^ r) '' (Set.Icc 0 1 ×ˢ B)) := by
      have h1 := bushOuterMeasure_inv_smul (δ := (2 : ℝ) ^ r) (by positivity) dyadicGeomSet
        (Set.Icc 0 1 ×ˢ B)
      rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r),
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← inv_pow] at h1
      exact h1
    rw [hscale]
    have himg : scaleFirst ((2 : ℝ) ^ r) '' (Set.Icc 0 1 ×ˢ B) =
        Set.Icc 0 ((2 : ℝ) ^ r) ×ˢ B := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists, scaleFirst_apply]
      constructor
      · rintro ⟨a₀, b₀, ⟨⟨ha0, ha1⟩, hb₀⟩, hp⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        refine ⟨⟨by positivity, ?_⟩, hb₀⟩
        calc
          (2 : ℝ) ^ r * a₀ ≤ (2 : ℝ) ^ r * 1 :=
            mul_le_mul_of_nonneg_left ha1 (by positivity)
          _ = (2 : ℝ) ^ r := mul_one _
      · rintro ⟨⟨ha0, har⟩, hb⟩
        refine ⟨a / (2 : ℝ) ^ r, b, ⟨⟨by positivity, (div_le_one (by positivity)).mpr har⟩, hb⟩, ?_⟩
        ext <;> simp [mul_div_cancel₀ a (by positivity : (2 : ℝ) ^ r ≠ 0)]
    rw [himg]
    have hcover : Set.Icc (0 : ℝ) ((2 : ℝ) ^ r) ×ˢ B ⊆
        ⋃ j ∈ Finset.range (2 ^ r),
          (fun p : ℝ × ℝ ↦ ((j : ℝ), (0 : ℝ)) + p) '' (Set.Icc 0 1 ×ˢ B) := by
      rintro ⟨a, b⟩ ⟨⟨ha0, har⟩, hb⟩
      by_cases ha_eq : a = (2 : ℝ) ^ r
      · subst ha_eq
        have hpos2 : 0 < 2 ^ r := Nat.two_pow_pos r
        refine Set.mem_iUnion₂.mpr ⟨2 ^ r - 1, Finset.mem_range.mpr (by omega), ⟨1, b⟩,
          ⟨⟨zero_le_one, le_rfl⟩, hb⟩, ?_⟩
        ext <;> simp [Nat.cast_sub (by omega : 1 ≤ 2 ^ r)]
      · have ha_lt : a < (2 : ℝ) ^ r := lt_of_le_of_ne har ha_eq
        have hfl_lt : Nat.floor a < 2 ^ r :=
          (Nat.floor_lt ha0).mpr (by exact_mod_cast ha_lt)
        refine Set.mem_iUnion₂.mpr ⟨Nat.floor a, Finset.mem_range.mpr hfl_lt,
          ⟨a - (Nat.floor a : ℝ), b⟩, ⟨⟨sub_nonneg.mpr (Nat.floor_le ha0), ?_⟩, hb⟩, ?_⟩
        · linarith [Nat.lt_floor_add_one a]
        · ext <;> simp
    have hsum :
        bushOuterMeasure dyadicGeomSet (Set.Icc 0 ((2 : ℝ) ^ r) ×ˢ B) ≤
          ENNReal.ofReal ((2 : ℝ) ^ r) * bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
      calc
        bushOuterMeasure dyadicGeomSet (Set.Icc 0 ((2 : ℝ) ^ r) ×ˢ B)
            ≤ bushOuterMeasure dyadicGeomSet
                (⋃ j ∈ Finset.range (2 ^ r),
                  (fun p : ℝ × ℝ ↦ ((j : ℝ), (0 : ℝ)) + p) '' (Set.Icc 0 1 ×ˢ B)) :=
              (bushOuterMeasure dyadicGeomSet).mono hcover
        _ ≤ ∑ j ∈ Finset.range (2 ^ r),
              bushOuterMeasure dyadicGeomSet
                ((fun p : ℝ × ℝ ↦ ((j : ℝ), (0 : ℝ)) + p) '' (Set.Icc 0 1 ×ˢ B)) :=
              MeasureTheory.measure_biUnion_finset_le _ _
        _ = ∑ _j ∈ Finset.range (2 ^ r), bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact bushOuterMeasure_add_fst (j : ℝ) dyadicGeomSet (Set.Icc 0 1 ×ˢ B)
        _ = (2 ^ r : ℕ) * bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
              simp
        _ = ENNReal.ofReal ((2 : ℝ) ^ r) * bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
              congr 1
              rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
              norm_cast
    calc
      ENNReal.ofReal (((2 : ℝ)⁻¹) ^ r) *
          bushOuterMeasure dyadicGeomSet (Set.Icc 0 ((2 : ℝ) ^ r) ×ˢ B)
          ≤ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ r) *
              (ENNReal.ofReal ((2 : ℝ) ^ r) * bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B)) :=
            mul_le_mul_right hsum _
      _ = (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ r) * ENNReal.ofReal ((2 : ℝ) ^ r)) *
            bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
            rw [mul_assoc]
      _ = bushOuterMeasure dyadicGeomSet (Set.Icc 0 1 ×ˢ B) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hprod : ((2 : ℝ)⁻¹) ^ r * (2 : ℝ) ^ r = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
            rw [hprod, ENNReal.ofReal_one, one_mul]
  · exact bushOuterMeasure_anti (two_inv_pow_smul_dyadicGeomSet_subset r) _

/-- On `simPlane`, `μ_{2^{-r} X}(simPlane) = μ_X(simPlane)` for `X = {2^{-k}}` and every `r ∈ ℕ`
(since `μ_X(simPlane) ∈ {0, ⊤}` by the local-to-global dichotomy). -/
theorem bushOuterMeasure_dyadicGeomSet_smul_simPlane (r : ℕ) :
    bushOuterMeasure ((((2 : ℝ)⁻¹) ^ r) • dyadicGeomSet) simPlane =
      bushOuterMeasure dyadicGeomSet simPlane := by
  have h1 := bushOuterMeasure_inv_smul (δ := (2 : ℝ) ^ r) (by positivity) dyadicGeomSet simPlane
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← inv_pow,
    image_scaleFirst_simPlane (by positivity)] at h1
  rw [h1]
  rcases eq_or_ne (bushOuterMeasure dyadicGeomSet simPlane) 0 with h0 | hne
  · simp [h0]
  · have htop : bushOuterMeasure dyadicGeomSet simPlane = ⊤ := by
      by_contra hnot_top
      have h2 := bushOuterMeasure_add_smul (α := 0) (β := 2) (by norm_num) dyadicGeomSet simPlane
      have himg : (fun p : ℝ × ℝ ↦ ((0 : ℝ), (0 : ℝ)) + (2 : ℝ) • p) '' simPlane = simPlane := by
        ext ⟨a, b⟩
        simp only [mem_simPlane_iff, Set.mem_image, Prod.exists, Prod.smul_mk, smul_eq_mul]
        constructor
        · rintro ⟨a₀, b₀, hb₀, hp⟩
          simp only [Prod.mk_add_mk, zero_add, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact mul_ne_zero (by norm_num) hb₀
        · intro hb
          refine ⟨a / 2, b / 2, div_ne_zero hb (by norm_num), ?_⟩
          ext <;> (simp; ring)
      rw [himg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      have hmul2 : (2 : ℝ≥0∞) * bushOuterMeasure dyadicGeomSet simPlane =
          bushOuterMeasure dyadicGeomSet simPlane := by
        simpa using h2.symm
      have htoReal : 2 * (bushOuterMeasure dyadicGeomSet simPlane).toReal =
          (bushOuterMeasure dyadicGeomSet simPlane).toReal := by
        have := congrArg ENNReal.toReal hmul2
        simpa using this
      have hμ0 : (bushOuterMeasure dyadicGeomSet simPlane).toReal = 0 := by linarith
      exact hne (((ENNReal.toReal_eq_zero_iff _).mp hμ0).resolve_right hnot_top)
    rw [htop, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end Papers.arxiv_1512_05607


