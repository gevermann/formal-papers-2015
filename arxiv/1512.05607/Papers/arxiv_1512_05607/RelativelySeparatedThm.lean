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

public import Papers.arxiv_1512_05607.RelativelySeparatedProb

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Probabilistic Non-Universality Theorem for Large Relatively Separated Subsets

This module proves Theorem 15 (`\label{fifteen}`) of Miroslav Chlebík, *On the Erdős similarity
problem* (`arXiv:1512.05607v1`), together with its consequences for cofinite-copy avoidance and
positive-measure non-universality, and constructs a concrete intended-domain witness satisfying
all theorem hypotheses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1512_05607.bushOuterMeasure_unitSquare_eq_zero_of_exists_relSeparated`,
  `Papers.arxiv_1512_05607.bushOuterMeasure_simPlane_eq_zero_of_exists_relSeparated`: vanishing
  of $\mu_X([0, 1] \times [1, 2])$ and $\mu_X(\mathbb{R} \times (\mathbb{R} \setminus \{0\}))$
  for any bounded infinite set $X \subseteq \mathbb{R}$ with subexponentially decaying relative
  separation.
* `Papers.arxiv_1512_05607.not_isUniversalFiniteCompl_of_exists_relSeparated`,
  `Papers.arxiv_1512_05607.not_isUniversalPosMeasure_of_exists_relSeparated`,
  `Papers.arxiv_1512_05607.exists_isOpen_inter_infinite_of_exists_relSeparated`: Theorem 15,
  establishing non-universality and cofinite-copy avoidance.
* `Papers.arxiv_1512_05607.harmonicUnitSet`,
  `Papers.arxiv_1512_05607.harmonicUnitSet_def`,
  `Papers.arxiv_1512_05607.isBounded_harmonicUnitSet`,
  `Papers.arxiv_1512_05607.harmonicUnitSet_satisfies_relSeparated`,
  `Papers.arxiv_1512_05607.not_isUniversalPosMeasure_harmonicUnitSet`: explicit bounded infinite
  witness $\{1 / (k + 1) : k \in \mathbb{N}\}$ satisfying all hypotheses of Theorem 15.

## Source correspondence

Corresponds to `arXiv:1512.05607v1` (`main.tex`, Section 5, `\label{fifteen}`, lines 828–892).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise BigOperators

namespace Papers.arxiv_1512_05607

private noncomputable def runLen {n : ℕ} (x : Fin n → ℝ) (K : Finset ℝ) : ℕ → ℕ
  | 0 => if h : 0 < n then if x ⟨0, h⟩ ∉ K then 1 else 0 else 0
  | i + 1 => if h : i + 1 < n then if x ⟨i + 1, h⟩ ∉ K then runLen x K i + 1 else 0 else 0

private lemma tendsto_nat_mul_pow_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * s ^ n) atTop (𝓝 0) := by
  by_cases hs : s = 0
  · subst hs
    refine tendsto_atTop_nhds.mpr fun U h0U hU ↦ ⟨1, fun n hn ↦ ?_⟩
    have hpow : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    simpa [hpow] using h0U
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let δ : ℝ := 1 / s - 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos, one_lt_div hs_pos]
      exact hs1
    have hs_inv : s⁻¹ = 1 + δ := by
      dsimp only [δ]
      ring
    have hpow_le : ∀ k : ℕ, s ^ k ≤ 1 / (1 + (k : ℝ) * δ) := by
      intro k
      have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
        one_add_mul_le_pow (by linarith) k
      have hpos_den : 0 < 1 + (k : ℝ) * δ := by positivity
      have hpow_eq : (1 + δ) ^ k = (s ^ k)⁻¹ := by
        rw [← hs_inv, inv_pow]
      rw [hpow_eq] at hbern
      calc
        s ^ k = ((s ^ k)⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (1 + (k : ℝ) * δ)⁻¹ := inv_anti₀ hpos_den hbern
        _ = 1 / (1 + (k : ℝ) * δ) := (one_div _).symm
    have hupper : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (δ ^ 2 * ((n / 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
      have hmul : Tendsto (fun n : ℕ ↦ δ ^ 2 * ((n / 2 : ℕ) : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) hdiv
      exact tendsto_const_nhds.div_atTop hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ by positivity) ?_
    refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    set k : ℕ := n / 2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hn_le : (n : ℝ) ≤ 3 * (k : ℝ) := by
      have : n ≤ 3 * k := by omega
      exact_mod_cast this
    have h2k_le : 2 * k ≤ n := by omega
    have hpow_n : s ^ n ≤ s ^ (2 * k) := pow_le_pow_of_le_one hs0 hs1.le h2k_le
    have hpow_2k : s ^ (2 * k) = (s ^ k) ^ 2 := by
      rw [mul_comm, pow_mul]
    have hsk : s ^ k ≤ 1 / ((k : ℝ) * δ) := by
      refine (hpow_le k).trans (one_div_le_one_div_of_le (by positivity) ?_)
      linarith
    calc
      (n : ℝ) * s ^ n ≤ (3 * (k : ℝ)) * (s ^ k) ^ 2 := by
        rw [← hpow_2k]
        exact mul_le_mul hn_le hpow_n (pow_nonneg hs0 n) (by positivity)
      _ ≤ (3 * (k : ℝ)) * (1 / ((k : ℝ) * δ)) ^ 2 := by
        gcongr
      _ = (3 : ℝ) / (δ ^ 2 * (k : ℝ)) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        field_simp [hk_ne, hδ_ne]

private lemma tendsto_nat_sq_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) atTop (𝓝 0) := by
  let s : ℝ := r ^ ((1 : ℝ) / 3)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hr0 _
  have hs1 : s < 1 := Real.rpow_lt_one hr0 hr1 (by norm_num)
  have hs_cube : s ^ 3 = r := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have h1 := tendsto_nat_mul_pow_zero hs0 hs1
  have h2 : Tendsto (fun n : ℕ ↦ s ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
  have hprod := (h1.mul h1).mul h2
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  calc
    ((n : ℝ) * s ^ n) * ((n : ℝ) * s ^ n) * s ^ n = (n : ℝ) ^ 2 * (s ^ 3) ^ n := by
      rw [← pow_mul, mul_comm 3 n, pow_mul]
      ring
    _ = (n : ℝ) ^ 2 * r ^ n := by rw [hs_cube]

/-! ### Theorem 15 (`\label{fifteen}`): Non-universality and cofinite-copy avoidance -/

/-- **Theorem 15 (Covering of `[0, 1] × [1, 2]`)**: if `X ⊆ ℝ` is bounded and contains, for
arbitrarily small `σ ∈ (0, 1)`, an `n`-point strictly decreasing subset (`n ≥ 3`) that is
relatively `(1 - σ)^n`-separated, then `μ_X([0, 1] × [1, 2]) = 0`. -/
theorem bushOuterMeasure_unitSquare_eq_zero_of_exists_relSeparated {X : Set ℝ}
    (hX_bnd : Bornology.IsBounded X)
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) :
    bushOuterMeasure X (Set.Icc 0 1 ×ˢ Set.Icc 1 2) = 0 := by
  rw [bushOuterMeasure_eq_zero_iff]
  intro ε hε_pos
  let ε' : ℝ := min (ε / 3) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_lt1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨R₀, hXR₀⟩ := hX_bnd.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hXR : X ⊆ Metric.closedBall 0 R :=
    hXR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hX_abs : ∀ z ∈ X, |z| ≤ R := by
    intro z hz
    simpa [Real.dist_eq] using hXR hz
  let D_max : ℝ := 1 + 12 * R
  have hD_max_pos : 0 < D_max := by dsimp only [D_max]; linarith
  let q : ℝ := ε' / (3 * D_max)
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q, D_max]
    rw [div_lt_one (by positivity)]
    linarith
  let σ : ℝ := 1 - Real.exp (-q / 2)
  have hσ_pos : 0 < σ := by
    dsimp only [σ]
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -q / 2 < 0)]
  have hσ_lt1 : σ < 1 := by
    dsimp only [σ]
    linarith [Real.exp_pos (-q / 2)]
  -- Choose `n` sufficiently large so that `(1 + 2 * R) * (4 * n / (1 - σ)^n) * (1 - q)^n ≤ ε' / 3`
  have htend : Tendsto
      (fun n : ℕ ↦ (1 + 2 * R) * (4 * (n : ℝ) * ((1 - q) / (1 - σ)) ^ n)) atTop (𝓝 0) := by
    have hratio_nonneg : 0 ≤ (1 - q) / (1 - σ) := div_nonneg (by linarith) (by linarith)
    have hratio_lt1 : (1 - q) / (1 - σ) < 1 := by
      rw [div_lt_one (by linarith)]
      have h1σ : 1 - σ = Real.exp (-q / 2) := by dsimp only [σ]; ring
      rw [h1σ]
      have hlog : -q < -q / 2 := by linarith
      have hexp : Real.exp (-q) < Real.exp (-q / 2) := Real.exp_lt_exp.mpr hlog
      have h1q : 1 - q ≤ Real.exp (-q) := by
        linarith [Real.add_one_le_exp (-q)]
      linarith
    have h1 := tendsto_nat_mul_pow_zero hratio_nonneg hratio_lt1
    simpa [mul_assoc] using h1.const_mul ((1 + 2 * R) * 4)
  have hev_n : ∀ᶠ n : ℕ in atTop,
      (1 + 2 * R) * (4 * (n : ℝ) * ((1 - q) / (1 - σ)) ^ n) < ε' / 3 :=
    (tendsto_order.mp htend).2 (ε' / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_n
  have hX_inf : X.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let M_card : ℕ := hfin.toFinset.card + 3
    let σ_fin : ℝ := 1 - ((3 : ℝ) / 4) ^ (1 / (M_card : ℝ))
    have hM_pos : (0 : ℝ) < M_card := by positivity
    have hσf_pos : 0 < σ_fin := by
      dsimp only [σ_fin]
      linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
        (by positivity : (0 : ℝ) < 1 / (M_card : ℝ))]
    have hσf_lt1 : σ_fin < 1 := by
      dsimp only [σ_fin]
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (1 / (M_card : ℝ))]
    obtain ⟨n, hn3, x, hx_anti, hx_mem, hsep⟩ := hX_sep σ_fin hσf_pos hσf_lt1
    have hcard_le : n ≤ hfin.toFinset.card := by
      have hsub : Set.range x ⊆ (hfin.toFinset : Set ℝ) := by
        rintro _ ⟨i, rfl⟩
        exact hfin.mem_toFinset.mpr (hx_mem i)
      have hc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_range_of_injective hx_anti.injective, Nat.card_fin, Set.ncard_coe_finset] at hc
      exact hc
    have hrel : IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ n) x ((1 - σ_fin) ^ n) := by
      rw [isRelativelyDeltaSeparatedTuple_def]
      exact ⟨hx_anti, hsep⟩
    have hmul := hrel.mul_sub_one_le_one
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hmul
    have hpow_ge : (3 : ℝ) / 4 ≤ (1 - σ_fin) ^ n := by
      have hle_M : (1 - σ_fin) ^ M_card ≤ (1 - σ_fin) ^ n :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      have heq_M : (1 - σ_fin) ^ M_card = 3 / 4 := by
        dsimp only [σ_fin]
        have : 1 - (1 - ((3 : ℝ) / 4) ^ (1 / (M_card : ℝ))) =
            ((3 : ℝ) / 4) ^ (1 / (M_card : ℝ)) := by ring
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel hM_pos.ne', Real.rpow_one]
      linarith
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    nlinarith
  obtain ⟨n, hnN₀, hn3, hlog_lt⟩ :=
    (exists_relSeparated_iff_forall_neg_log_relSepGap_div_lt hX_inf).mp hX_sep
      (-Real.log (1 - σ)) (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) N₀
  obtain ⟨hgap_pos, _⟩ := relSepGap_pos_and_le_of_infinite hX_inf hn3
  have hn_pos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hpow_lt_gap : (1 - σ) ^ n < relSepGap X n := by
    have h1 := (div_lt_iff₀ hn_pos).mp hlog_lt
    have h2 : Real.log ((1 - σ) ^ n) < Real.log (relSepGap X n) := by
      rw [Real.log_pow]
      linarith
    exact (Real.log_lt_log_iff (pow_pos (by linarith) n) hgap_pos).mp h2
  obtain ⟨x, hx_anti, hx_mem, hxt⟩ :=
    exists_tuple_relSeparated_of_lt_relSepGap hn3 hpow_lt_gap hgap_pos
  rw [isRelativelyDeltaSeparatedTuple_def] at hxt
  -- Translate `x` by `c = x_{n-1}` so `y_i = x_i - x_{n-1}` satisfies `y_0 > ⋯ > y_{n-1} = 0`
  let c : ℝ := x ⟨n - 1, by omega⟩
  let y : Fin n → ℝ := fun i ↦ x i - c
  have hy_anti : StrictAnti y := fun i j hij ↦ sub_lt_sub_right (hx_anti hij) c
  have hy_last : y ⟨n - 1, by omega⟩ = 0 := sub_self c
  let A : ℝ := min 0 (2 * c)
  let B : ℝ := max 1 (1 + 2 * c)
  have hBA : (1 : ℝ) ≤ B - A := by
    dsimp only [A, B]
    have : min 0 (2 * c) ≤ 0 := min_le_left 0 (2 * c)
    have : (1 : ℝ) ≤ max 1 (1 + 2 * c) := le_max_left 1 (1 + 2 * c)
    linarith
  have hc_abs : |c| ≤ R := hX_abs c (hx_mem ⟨n - 1, by omega⟩)
  have hx0_abs : |x ⟨0, by omega⟩| ≤ R := hX_abs (x ⟨0, by omega⟩) (hx_mem ⟨0, by omega⟩)
  have hBA_le : B - A ≤ 1 + 2 * R := by
    dsimp only [A, B]
    rcases le_total 0 c with hc0 | hc0
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      linarith [le_abs_self c]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      linarith [neg_le_abs c]
  let τ : ℝ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
  let y₀ : ℝ := y ⟨0, by omega⟩
  have hy₀_eq : y₀ = x ⟨0, by omega⟩ - c := rfl
  have hy₀_pos : 0 < y₀ := by
    rw [hy₀_eq]
    exact sub_pos.mpr (hx_anti (Fin.mk_lt_mk.mpr (by omega)))
  have hy₀_le : y₀ ≤ 2 * R := by
    rw [hy₀_eq]
    linarith [le_abs_self (x ⟨0, by omega⟩), neg_le_abs c]
  have hτ_le_y₀ : τ ≤ y₀ := by
    have h0 : τ ≤ y ⟨0, by omega⟩ - y ⟨1, by omega⟩ :=
      Finset.inf'_le (fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
        (Finset.mem_univ ⟨0, by omega⟩)
    have h1 : 0 ≤ y ⟨1, by omega⟩ := by
      rw [← hy_last]
      exact (hy_anti (Fin.mk_lt_mk.mpr (by omega))).le
    dsimp only [y₀]
    linarith
  have hpow_le_δ : (1 - σ) ^ n ≤ τ / y₀ := by
    rw [le_div_iff₀ hy₀_pos]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ - y ⟨i.1 + 1, by omega⟩)
    change (1 - σ) ^ n * y₀ ≤ Finset.univ.inf' _ _
    rw [hi₀]
    have hstep := (le_div_iff₀ hy₀_pos).mp (hxt.2 i₀)
    have hdiff : y ⟨i₀.1, by omega⟩ - y ⟨i₀.1 + 1, by omega⟩ =
        x ⟨i₀.1, by omega⟩ - x ⟨i₀.1 + 1, by omega⟩ := by
      dsimp only [y]; ring
    rw [hdiff]
    exact hstep
  have hlarge_cond :
      let D : ℝ := B - A + 2 * y₀ + 3 * τ
      let q_loc : ℝ := ε' / (3 * D)
      (B - A) * (4 * (n : ℝ) / (τ / y₀)) * (1 - q_loc) ^ n ≤ ε' / 3 := by
    dsimp only
    let D : ℝ := B - A + 2 * y₀ + 3 * τ
    let q_loc : ℝ := ε' / (3 * D)
    have hD_pos : 0 < D := by
      dsimp only [D]
      have : 0 < τ := (mul_pos (pow_pos (by linarith) n) hy₀_pos).trans_le
        ((le_div_iff₀ hy₀_pos).mp hpow_le_δ)
      linarith
    have hD_le : D ≤ D_max := by
      dsimp only [D, D_max]
      linarith
    have hq_le : q ≤ q_loc := by
      dsimp only [q, q_loc]
      exact div_le_div_of_nonneg_left hε'_pos.le (by positivity) (by linarith)
    have hq_loc_lt1 : q_loc < 1 := by
      dsimp only [q_loc, D]
      rw [div_lt_one (by positivity)]
      have : 0 < τ := (mul_pos (pow_pos (by linarith) n) hy₀_pos).trans_le
        ((le_div_iff₀ hy₀_pos).mp hpow_le_δ)
      linarith
    have hδ_pos : 0 < τ / y₀ :=
      (pow_pos (by linarith) n).trans_le hpow_le_δ
    calc
      (B - A) * (4 * (n : ℝ) / (τ / y₀)) * (1 - q_loc) ^ n
          ≤ (1 + 2 * R) * (4 * (n : ℝ) / ((1 - σ) ^ n)) * (1 - q) ^ n := by
            have h1 : B - A ≤ 1 + 2 * R := hBA_le
            have h2 : 4 * (n : ℝ) / (τ / y₀) ≤ 4 * (n : ℝ) / ((1 - σ) ^ n) :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) n) hpow_le_δ
            have h3 : (1 - q_loc) ^ n ≤ (1 - q) ^ n :=
              pow_le_pow_left₀ (by linarith) (by linarith) n
            gcongr
      _ = (1 + 2 * R) * (4 * (n : ℝ) * ((1 - q) / (1 - σ)) ^ n) := by
            rw [div_pow]
            ring
      _ ≤ ε' / 3 := (hN₀ n hnN₀).le
  obtain ⟨H, hH_open, hH_vol, hH_cov⟩ :=
    exists_open_lineBush_cover_rect_of_tuple hn3 hy_anti hy_last hBA hε'_pos hε'_lt1 hlarge_cond
  refine ⟨H, hH_open, ?_, ?_⟩
  · refine lt_of_lt_of_le hH_vol ((ENNReal.ofReal_le_ofReal_iff hε_pos.le).mpr ?_)
    have : ε' ≤ ε / 3 := min_le_left _ _
    linarith
  · have hshear_sub :
        shearFirst c '' (Set.Icc 0 1 ×ˢ Set.Icc 1 2) ⊆ Set.Icc A B ×ˢ Set.Icc 1 2 := by
      rintro _ ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb1, hb2⟩⟩, rfl⟩
      simp only [shearFirst_apply, Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hb1, hb2⟩
      · dsimp only [A]
        rcases le_total 0 c with hc0 | hc0
        · have : 0 ≤ b * c := mul_nonneg (by linarith) hc0
          linarith [min_le_left (0 : ℝ) (2 * c)]
        · have : 2 * c ≤ b * c := mul_le_mul_of_nonpos_right hb2 hc0
          linarith [min_le_right (0 : ℝ) (2 * c)]
      · dsimp only [B]
        rcases le_total 0 c with hc0 | hc0
        · have : b * c ≤ 2 * c := mul_le_mul_of_nonneg_right hb2 hc0
          linarith [le_max_right (1 : ℝ) (1 + 2 * c)]
        · have : b * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc0
          linarith [le_max_left (1 : ℝ) (1 + 2 * c)]
    have hy_range : Set.range y = (fun z ↦ z - c) '' Set.range x := by
      ext z
      simp [y]
    have hbush_eq : lineBush (Set.range y) H = shearFirst c '' lineBush (Set.range x) H := by
      rw [hy_range, lineBush_sub_const]
    have hsub_x : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 1 2 ⊆ lineBush (Set.range x) H := by
      intro p hp
      have hp' := hH_cov (hshear_sub (Set.mem_image_of_mem _ hp))
      rw [hbush_eq] at hp'
      rcases hp' with ⟨q, hq, heq⟩
      rwa [shearFirst_injective c heq] at hq
    intro p hp
    exact mem_lineBush_iff.mp
      ((hsub_x.trans (lineBush_mono_left (Set.range_subset_iff.mpr hx_mem) H)) hp)

/-- Global vanishing of `μ_X` on `simPlane` under the hypotheses of Theorem 15. -/
theorem bushOuterMeasure_simPlane_eq_zero_of_exists_relSeparated {X : Set ℝ}
    (hX_bnd : Bornology.IsBounded X)
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) :
    bushOuterMeasure X simPlane = 0 :=
  (bushOuterMeasure_simPlane_eq_zero_iff_unitSquare X).mpr
    (bushOuterMeasure_unitSquare_eq_zero_of_exists_relSeparated hX_bnd hX_sep)

/-- **Theorem 15 (Non-universality w.r.t. finite-complement sets)**: any bounded set `X ⊆ ℝ`
satisfying the subexponential relative-separation condition is non-universal modulo similarities
with respect to sets with complement of finite Lebesgue measure. -/
theorem not_isUniversalFiniteCompl_of_exists_relSeparated {X : Set ℝ}
    (hX_bnd : Bornology.IsBounded X)
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) :
    ¬ IsUniversalFiniteCompl X := by
  rw [not_isUniversalFiniteCompl_iff_bushOuterMeasure_simPlane_eq_zero]
  exact bushOuterMeasure_simPlane_eq_zero_of_exists_relSeparated hX_bnd hX_sep

/-- **Theorem 15 (Non-universality w.r.t. positive-measure sets)**: any bounded set `X ⊆ ℝ`
satisfying the subexponential relative-separation condition is non-universal in the classical
Erdős sense. -/
theorem not_isUniversalPosMeasure_of_exists_relSeparated {X : Set ℝ}
    (hX_bnd : Bornology.IsBounded X)
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩)) :
    ¬ IsUniversalPosMeasure X := by
  rw [isUniversalPosMeasure_iff_isUniversalFiniteCompl_of_isBounded hX_bnd]
  exact not_isUniversalFiniteCompl_of_exists_relSeparated hX_bnd hX_sep

/-- Contiguous-block pigeonhole lemma: removing a finite set `K` from a bounded set satisfying
the subexponential relative-separation condition preserves the condition. -/
private lemma diff_finset_satisfies_relSeparated {X : Set ℝ}
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩))
    (K : Finset ℝ) :
    ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (L : ℕ) (_ : 3 ≤ L) (y : Fin L → ℝ),
      StrictAnti y ∧ (∀ j, y j ∈ X \ (K : Set ℝ)) ∧ ∀ j : Fin (L - 1),
        (1 - σ) ^ L ≤
          (y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩) /
            (y ⟨0, by omega⟩ - y ⟨L - 1, by omega⟩) := by
  intro σ hσ0 hσ1
  let m : ℕ := K.card
  let w : ℕ := 2 * m + 1
  have hw_pos : (0 : ℝ) < w := by positivity
  let σ' : ℝ := 1 - (1 - σ) ^ (1 / (w : ℝ))
  have hσ'_pos : 0 < σ' := by
    dsimp only [σ']
    linarith [Real.rpow_lt_one (by linarith : (0 : ℝ) ≤ 1 - σ) (by linarith)
      (by positivity : (0 : ℝ) < 1 / (w : ℝ))]
  have hσ'_lt1 : σ' < 1 := by
    dsimp only [σ']
    linarith [Real.rpow_pos_of_pos (by linarith : 0 < 1 - σ) (1 / (w : ℝ))]
  -- Obtain a tuple of length `n ≥ 3 * (m + 1)`
  have hX_inf : X.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨n, hn3, x, hx_anti, hx_mem, hsep⟩ :=
      hX_sep (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)))
        (by
          have : (0 : ℝ) < (hfin.toFinset.card + 3 : ℕ) := by positivity
          linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
            (by positivity : (0 : ℝ) < 1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))])
        (by
          have : (0 : ℝ) < (hfin.toFinset.card + 3 : ℕ) := by positivity
          linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
            (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))])
    have hsub : Set.range x ⊆ (hfin.toFinset : Set ℝ) := by
      rintro _ ⟨i, rfl⟩
      exact hfin.mem_toFinset.mpr (hx_mem i)
    have hc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_range_of_injective hx_anti.injective, Nat.card_fin, Set.ncard_coe_finset] at hc
    have hrel : IsRelativelyDeltaSeparatedTuple (by omega : 2 ≤ n) x
        ((1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)))) ^ n) := by
      rw [isRelativelyDeltaSeparatedTuple_def]
      exact ⟨hx_anti, hsep⟩
    have hmul := hrel.mul_sub_one_le_one
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hmul
    have hpow_ge : (3 : ℝ) / 4 ≤
        (1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)))) ^ n := by
      have hposM : (0 : ℝ) < (hfin.toFinset.card + 3 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hbase_nn :
          0 ≤ 1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))) := by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
          (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))]
      have hbase_le1 :
          1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))) ≤ 1 := by
        linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
          (by positivity : (0 : ℝ) < 1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))]
      have hle_M :
          (1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)))) ^
            (hfin.toFinset.card + 3) ≤
          (1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)))) ^ n :=
        pow_le_pow_of_le_one hbase_nn hbase_le1 (by omega)
      have heq_M :
          (1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)))) ^
            (hfin.toFinset.card + 3) = 3 / 4 := by
        have h1 : 1 - (1 - ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ))) =
            ((3 : ℝ) / 4) ^ (1 / ((hfin.toFinset.card + 3 : ℕ) : ℝ)) := by ring
        rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel hposM.ne', Real.rpow_one]
      linarith
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    nlinarith
  obtain ⟨n, hn_ge, hn3, hlog_lt⟩ :=
    (exists_relSeparated_iff_forall_neg_log_relSepGap_div_lt hX_inf).mp hX_sep
      (-Real.log (1 - σ')) (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) (3 * (m + 1))
  obtain ⟨hgap_pos, _⟩ := relSepGap_pos_and_le_of_infinite hX_inf hn3
  have hn_pos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hpow_lt_gap : (1 - σ') ^ n < relSepGap X n := by
    have h1 := (div_lt_iff₀ hn_pos).mp hlog_lt
    have h2 : Real.log ((1 - σ') ^ n) < Real.log (relSepGap X n) := by
      rw [Real.log_pow]
      linarith
    exact (Real.log_lt_log_iff (pow_pos (by linarith) n) hgap_pos).mp h2
  obtain ⟨x, hx_anti, hx_mem, hxt⟩ :=
    exists_tuple_relSeparated_of_lt_relSepGap hn3 hpow_lt_gap hgap_pos
  rw [isRelativelyDeltaSeparatedTuple_def] at hxt
  -- Track contiguous runs of indices with `x i ∉ K`
  have hrun_le_idx : ∀ i : ℕ, runLen x K i ≤ i + 1 := by
    intro i
    induction i with
    | zero => simp [runLen]; split_ifs <;> omega
    | succ i ih => simp [runLen]; split_ifs <;> omega
  have hrun_valid : ∀ i : ℕ, ∀ j < runLen x K i,
      ∃ h : i + 1 - runLen x K i + j < n, x ⟨i + 1 - runLen x K i + j, h⟩ ∉ K := by
    intro i
    induction i with
    | zero =>
      intro j hj
      by_cases h0 : 0 < n
      · by_cases hx0 : x ⟨0, h0⟩ ∉ K
        · have hrun0 : runLen x K 0 = 1 := by simp [runLen, h0, hx0]
          rw [hrun0] at hj ⊢
          have hj0 : j = 0 := by omega
          rw [hj0]
          refine ⟨by omega, ?_⟩
          have heq_idx : (⟨0 + 1 - 1 + 0, by omega⟩ : Fin n) = ⟨0, h0⟩ := by ext; simp
          rwa [heq_idx]
        · have hrun0 : runLen x K 0 = 0 := by simp [runLen, h0, hx0]
          rw [hrun0] at hj
          omega
      · have hrun0 : runLen x K 0 = 0 := by simp [runLen, h0]
        rw [hrun0] at hj
        omega
    | succ i ih =>
      intro j hj
      have hle_i := hrun_le_idx i
      by_cases hs : i + 1 < n
      · by_cases hxs : x ⟨i + 1, hs⟩ ∉ K
        · have hruns : runLen x K (i + 1) = runLen x K i + 1 := by simp [runLen, hs, hxs]
          rw [hruns] at hj ⊢
          by_cases hj_last : j = runLen x K i
          · rw [hj_last]
            have hbound_idx : i + 1 + 1 - (runLen x K i + 1) + runLen x K i < n := by omega
            refine ⟨hbound_idx, ?_⟩
            have heq_idx :
                (⟨i + 1 + 1 - (runLen x K i + 1) + runLen x K i, hbound_idx⟩ : Fin n) =
                  ⟨i + 1, hs⟩ := by
              ext; simp; omega
            rwa [heq_idx]
          · obtain ⟨h_idx, h_not⟩ := ih j (by omega)
            have hbound_idx : i + 1 + 1 - (runLen x K i + 1) + j < n := by omega
            refine ⟨hbound_idx, ?_⟩
            have heq_idx :
                (⟨i + 1 + 1 - (runLen x K i + 1) + j, hbound_idx⟩ : Fin n) =
                  ⟨i + 1 - runLen x K i + j, h_idx⟩ := by
              ext; simp
            rwa [heq_idx]
        · have hruns : runLen x K (i + 1) = 0 := by simp [runLen, hs, hxs]
          rw [hruns] at hj
          omega
      · have hruns : runLen x K (i + 1) = 0 := by simp [runLen, hs]
        rw [hruns] at hj
        omega
  set L_max : ℕ := (Finset.range n).sup (runLen x K)
  have hrun_le_max : ∀ i < n, runLen x K i ≤ L_max := fun i hi ↦
    Finset.le_sup (Finset.mem_range.mpr hi)
  have hcount_bound : ∀ k ≤ n,
      ((Finset.range k).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∉ K)).card ≤
        L_max * ((Finset.range k).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K)).card +
          (if k = 0 then 0 else runLen x K (k - 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk_le
      have hk_lt : k < n := by omega
      have hih := ih (by omega)
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      have hk_not_mem1 : k ∉ (Finset.range k).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∉ K) := by
        simp [Finset.mem_filter, Finset.mem_range]
      have hk_not_mem2 : k ∉ (Finset.range k).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K) := by
        simp [Finset.mem_filter, Finset.mem_range]
      by_cases hmemK : x ⟨k, hk_lt⟩ ∈ K
      · have hnot_cond : ¬ ∃ h : k < n, x ⟨k, h⟩ ∉ K := fun ⟨_, h⟩ ↦ h hmemK
        have hmem_cond : ∃ h : k < n, x ⟨k, h⟩ ∈ K := ⟨hk_lt, hmemK⟩
        simp only [hnot_cond, hmem_cond, ↓reduceIte,
          Finset.card_insert_of_notMem hk_not_mem2,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hrun_k : runLen x K k = 0 := by
          cases k with
          | zero => simp [runLen, hk_lt, hmemK]
          | succ k' => simp [runLen, hk_lt, hmemK]
        rw [hrun_k, add_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceIte] at hih
          have hle_L : runLen x K (k - 1) ≤ L_max := hrun_le_max (k - 1) (by omega)
          have hmul_step :
              L_max * (((Finset.range k).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K)).card + 1) =
              L_max * ((Finset.range k).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K)).card +
                L_max := by ring
          omega
      · have hnot_cond : ∃ h : k < n, x ⟨k, h⟩ ∉ K := ⟨hk_lt, hmemK⟩
        have hmem_cond : ¬ ∃ h : k < n, x ⟨k, h⟩ ∈ K := fun ⟨_, h⟩ ↦ hmemK h
        simp only [hnot_cond, hmem_cond, ↓reduceIte,
          Finset.card_insert_of_notMem hk_not_mem1,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hrun_k : runLen x K k = (if k = 0 then 0 else runLen x K (k - 1)) + 1 := by
          cases k with
          | zero => simp [runLen, hk_lt, hmemK]
          | succ k' => simp [runLen, hk_lt, hmemK]
        rw [hrun_k]
        omega
  have hbad_le_m :
      ((Finset.range n).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K)).card ≤ m := by
    let emb : {i ∈ Finset.range n | ∃ h : i < n, x ⟨i, h⟩ ∈ K} → K := fun ⟨i, hi⟩ ↦
      ⟨x ⟨i, (Finset.mem_filter.mp hi).2.1⟩, (Finset.mem_filter.mp hi).2.2⟩
    have hemb_inj : Function.Injective emb := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      have hval := congrArg Subtype.val heq
      dsimp only [emb] at hval
      have hfin_eq := hx_anti.injective hval
      ext
      exact congrArg Fin.val hfin_eq
    have hcard := Fintype.card_le_of_injective emb hemb_inj
    simpa [m] using hcard
  have hgood_ge :
      n - m ≤ ((Finset.range n).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∉ K)).card := by
    have hunion :
        (Finset.range n).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K) ∪
          (Finset.range n).filter (fun i ↦ ¬ ∃ h : i < n, x ⟨i, h⟩ ∈ K) =
        Finset.range n := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint
        ((Finset.range n).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K))
        ((Finset.range n).filter (fun i ↦ ¬ ∃ h : i < n, x ⟨i, h⟩ ∈ K)) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
    have hpart := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hpart
    have hsub :
        (Finset.range n).filter (fun i ↦ ¬ ∃ h : i < n, x ⟨i, h⟩ ∈ K) ⊆
        (Finset.range n).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∉ K) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, not_exists] at hi ⊢
      exact ⟨hi.1, hi.1, hi.2 hi.1⟩
    have hle := Finset.card_le_card hsub
    omega
  have hL_max_ineq : n - m ≤ L_max * (m + 1) := by
    have h1 := hcount_bound n le_rfl
    have hn_ne0 : n ≠ 0 := by omega
    simp only [hn_ne0, ↓reduceIte] at h1
    have h2 : runLen x K (n - 1) ≤ L_max := hrun_le_max (n - 1) (by omega)
    have h3 : L_max * ((Finset.range n).filter (fun i ↦ ∃ h : i < n, x ⟨i, h⟩ ∈ K)).card ≤
        L_max * m := Nat.mul_le_mul_left L_max hbad_le_m
    have hmul1 : L_max * m + L_max = L_max * (m + 1) := by ring
    omega
  have hL_max_ge3 : 3 ≤ L_max := by
    by_contra hlt3
    have hle2 : L_max ≤ 2 := by omega
    have : L_max * (m + 1) ≤ 2 * (m + 1) := Nat.mul_le_mul_right (m + 1) hle2
    omega
  obtain ⟨i_best, hi_best_mem, hi_best_eq⟩ :=
    Finset.exists_mem_eq_sup (s := Finset.range n) ⟨0, Finset.mem_range.mpr (by omega)⟩ (runLen x K)
  have hi_best_lt : i_best < n := Finset.mem_range.mp hi_best_mem
  have hrun_best : runLen x K i_best = L_max := hi_best_eq.symm
  let y : Fin L_max → ℝ := fun j ↦
    x ⟨i_best + 1 - L_max + j.1, by
      have hidx := (hrun_valid i_best j.1 (by omega)).1
      rw [hrun_best] at hidx
      omega⟩
  have hy_anti : StrictAnti y := by
    intro j₁ j₂ hj
    apply hx_anti
    rw [Fin.mk_lt_mk] at hj ⊢
    omega
  have hy_mem : ∀ j : Fin L_max, y j ∈ X \ (K : Set ℝ) := by
    intro j
    refine ⟨hx_mem _, ?_⟩
    rw [Finset.mem_coe]
    obtain ⟨h_idx, h_not⟩ := hrun_valid i_best j.1 (by omega)
    have heq_fin :
        (⟨i_best + 1 - L_max + j.1, by
          have hidx := (hrun_valid i_best j.1 (by omega)).1
          rw [hrun_best] at hidx
          omega⟩ : Fin n) =
        ⟨i_best + 1 - runLen x K i_best + j.1, h_idx⟩ := by
      ext; simp [hrun_best]
    dsimp only [y]
    rwa [heq_fin]
  have hn_le_wL : n ≤ w * L_max := by
    dsimp only [w]
    have h1 : m ≤ m * L_max := Nat.le_mul_of_pos_right m (by omega)
    have hmul_id : L_max * (m + 1) + m * L_max = (2 * m + 1) * L_max := by ring
    omega
  refine ⟨L_max, hL_max_ge3, y, hy_anti, hy_mem, fun j ↦ ?_⟩
  have hpow_le : (1 - σ) ^ L_max ≤ (1 - σ') ^ n := by
    have h1 : (1 - σ') ^ (w * L_max) ≤ (1 - σ') ^ n :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hn_le_wL
    have heq : (1 - σ') ^ (w * L_max) = (1 - σ) ^ L_max := by
      dsimp only [σ']
      have hsub1 : 1 - (1 - (1 - σ) ^ (1 / (w : ℝ))) = (1 - σ) ^ (1 / (w : ℝ)) := by ring
      rw [hsub1, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        Nat.cast_mul, ← mul_assoc, one_div_mul_cancel hw_pos.ne', one_mul, Real.rpow_natCast]
    linarith
  have hgap_y : (1 - σ') ^ n ≤
      (y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩) /
        (y ⟨0, by omega⟩ - y ⟨L_max - 1, by omega⟩) := by
    have hj_succ_lt : i_best + 1 - L_max + j.1 + 1 < n := by
      have hidx := (hrun_valid i_best (j.1 + 1) (by omega)).1
      rw [hrun_best] at hidx
      omega
    have hstep := hxt.2 ⟨i_best + 1 - L_max + j.1, by omega⟩
    have hnum_eq :
        x ⟨i_best + 1 - L_max + j.1, by omega⟩ -
        x ⟨i_best + 1 - L_max + j.1 + 1, by omega⟩ =
        y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩ := by
      dsimp only [y]
      congr 2
    have hden_le : y ⟨0, by omega⟩ - y ⟨L_max - 1, by omega⟩ ≤
        x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩ := by
      dsimp only [y]
      have h0_le : x ⟨i_best + 1 - L_max + 0, by
          have hidx := (hrun_valid i_best 0 (by omega)).1
          rw [hrun_best] at hidx
          omega⟩ ≤ x ⟨0, by omega⟩ :=
        hx_anti.antitone (Fin.mk_le_mk.mpr (by omega))
      have hlast_ge : x ⟨n - 1, by omega⟩ ≤
          x ⟨i_best + 1 - L_max + (L_max - 1), by
            have hidx := (hrun_valid i_best (L_max - 1) (by omega)).1
            rw [hrun_best] at hidx
            omega⟩ :=
        hx_anti.antitone (Fin.mk_le_mk.mpr (by
          have hidx := (hrun_valid i_best (L_max - 1) (by omega)).1
          rw [hrun_best] at hidx
          omega))
      linarith
    have hnum_pos : 0 < y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩ :=
      sub_pos.mpr (hy_anti (Fin.mk_lt_mk.mpr (by omega)))
    have hden_pos : 0 < y ⟨0, by omega⟩ - y ⟨L_max - 1, by omega⟩ :=
      sub_pos.mpr (hy_anti (Fin.mk_lt_mk.mpr (by omega)))
    rw [hnum_eq] at hstep
    exact hstep.trans (div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_le)
  exact hpow_le.trans hgap_y

/-- **Theorem 15 (Cofinite-copy avoidance / infinite open intersections)**: for every `ε > 0`,
there exists an open set `G ⊆ ℝ` with `volume G < ENNReal.ofReal ε` such that `(a + b • X) ∩ G`
is infinite for every `(a, b) ∈ simPlane` (equivalently, `ℝ \ G` contains no similar copy of
`X \ K` for any finite set `K`). -/
theorem exists_isOpen_inter_infinite_of_exists_relSeparated {X : Set ℝ}
    (hX_bnd : Bornology.IsBounded X)
    (hX_sep : ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ X) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Set ℝ, IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
      ∀ p ∈ simPlane, ((fun x ↦ p.1 + p.2 * x) '' X ∩ G).Infinite := by
  have hX_inf : X.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨L, hL3, y, _, hy_mem, _⟩ :=
      diff_finset_satisfies_relSeparated hX_sep hfin.toFinset (1 / 2) (by norm_num) (by norm_num)
    have hy0 := hy_mem ⟨0, by omega⟩
    exact hy0.2 (hfin.mem_toFinset.mpr hy0.1)
  have htilde : tildeBushOuterMeasure X simPlane = 0 := by
    rw [tildeBushOuterMeasure_eq_iSup_finset, ENNReal.iSup_eq_zero]
    exact fun K ↦ bushOuterMeasure_simPlane_eq_zero_of_exists_relSeparated
      (hX_bnd.subset Set.sdiff_subset) (diff_finset_satisfies_relSeparated hX_sep K)
  exact (tildeBushOuterMeasure_eq_zero_iff hX_inf Subset.rfl).mp htilde ε hε

/-! ### Intended-domain witnesses -/

/-- The harmonic zero-sequence `{1 / (k + 1) : k ∈ ℕ}` as a bounded infinite witness for
Theorem 15. -/
noncomputable def harmonicUnitSet : Set ℝ :=
  Set.range (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))

theorem harmonicUnitSet_def :
    harmonicUnitSet = Set.range (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  rw [harmonicUnitSet]

theorem isBounded_harmonicUnitSet : Bornology.IsBounded harmonicUnitSet := by
  rw [Metric.isBounded_iff]
  refine ⟨1, ?_⟩
  rw [harmonicUnitSet_def]
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
  rw [Real.dist_eq, abs_le]
  have h1 : (0 : ℝ) < 1 / ((k₁ : ℝ) + 1) := by positivity
  have h2 : (0 : ℝ) < 1 / ((k₂ : ℝ) + 1) := by positivity
  have h1_le : 1 / ((k₁ : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h2_le : 1 / ((k₂ : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  constructor <;> linarith

/-- `harmonicUnitSet` satisfies the subexponential relative-separation condition of Theorem 15. -/
theorem harmonicUnitSet_satisfies_relSeparated :
    ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (n : ℕ) (_ : 3 ≤ n) (x : Fin n → ℝ),
      StrictAnti x ∧ (∀ i, x i ∈ harmonicUnitSet) ∧ ∀ i : Fin (n - 1),
        (1 - σ) ^ n ≤
          (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
            (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩) := by
  intro σ hσ0 hσ1
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - σ) ^ n) atTop (𝓝 0) :=
    tendsto_nat_sq_mul_pow_zero (by linarith) (by linarith)
  have hev := (tendsto_order.mp htend).2 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let n : ℕ := max N₀ 3
  have hn3 : 3 ≤ n := le_max_right N₀ 3
  have hn_pos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  let x : Fin n → ℝ := fun i ↦ 1 / ((i.1 : ℝ) + 1)
  have hx_anti : StrictAnti x := by
    intro i j hij
    dsimp only [x]
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
    linarith
  have hx_mem : ∀ i : Fin n, x i ∈ harmonicUnitSet := fun i ↦ by
    rw [harmonicUnitSet_def]
    exact ⟨i.1, rfl⟩
  refine ⟨n, hn3, x, hx_anti, hx_mem, fun i ↦ ?_⟩
  have hden_le1 : x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩ ≤ 1 := by
    dsimp only [x]
    have h0 : 1 / (((0 : ℕ) : ℝ) + 1) = 1 := by simp
    have hlast : 0 < 1 / (((n - 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hden_pos : 0 < x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩ :=
    sub_pos.mpr (hx_anti (Fin.mk_lt_mk.mpr (by omega)))
  have hgap_ge : 1 / ((n : ℝ) ^ 2) ≤ x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ := by
    dsimp only [x]
    have hd1 : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) + 1 := by positivity
    have hsub :
        1 / ((i.1 : ℝ) + 1) - 1 / (((i.1 + 1 : ℕ) : ℝ) + 1) =
        1 / (((i.1 : ℝ) + 1) * (((i.1 + 1 : ℕ) : ℝ) + 1)) := by
      have : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; ring
      rw [this]
      field_simp [hd1.ne', hd2.ne']
      ring
    rw [hsub]
    apply one_div_le_one_div_of_le (mul_pos hd1 hd2)
    have hle1 : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
    have hle2 : ((i.1 + 1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i.1 + 1 + 1 ≤ n)
    calc
      ((i.1 : ℝ) + 1) * (((i.1 + 1 : ℕ) : ℝ) + 1) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hle1 hle2 hd2.le hn_pos.le
      _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
  have hpow_le : (1 - σ) ^ n ≤ 1 / ((n : ℝ) ^ 2) := by
    have hlt := hN₀ n (le_max_left N₀ 3)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hnum_nonneg : 0 ≤ x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ :=
    (sub_pos.mpr (hx_anti (Fin.mk_lt_mk.mpr (by omega)))).le
  calc
    (1 - σ) ^ n ≤ 1 / ((n : ℝ) ^ 2) := hpow_le
    _ ≤ x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ := hgap_ge
    _ = (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) / 1 := (div_one _).symm
    _ ≤ (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) /
          (x ⟨0, by omega⟩ - x ⟨n - 1, by omega⟩) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le1

/-- Concrete corollary of Theorem 15: `harmonicUnitSet = {1 / (k + 1) : k ∈ ℕ}` is
non-universal modulo similarities w.r.t. sets of positive Lebesgue measure. -/
theorem not_isUniversalPosMeasure_harmonicUnitSet :
    ¬ IsUniversalPosMeasure harmonicUnitSet :=
  not_isUniversalPosMeasure_of_exists_relSeparated
    isBounded_harmonicUnitSet harmonicUnitSet_satisfies_relSeparated

end Papers.arxiv_1512_05607
