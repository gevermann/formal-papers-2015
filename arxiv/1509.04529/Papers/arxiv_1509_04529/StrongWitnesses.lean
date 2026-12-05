module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hıfsı Altınok and Damla Yağdıran, "Lacunary statistical convergence of order β in difference
sequences of fuzzy numbers", arXiv:1509.04529 (v1), https://arxiv.org/abs/1509.04529. Original
paper copyright (c) 2015 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1509_04529.StatisticalWitnesses

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strong Lacunary Strictness Fuzzy Witnesses from Section 2 (`Theorems 2.7` and `2.12`)

This module formalizes the two strong-lacunary triangular fuzzy-number sequence strictness
constructions from Section 2 of Hıfsı Altınok and Damla Yağdıran, *Lacunary statistical convergence
of order $\beta$ in difference sequences of fuzzy numbers* (`arXiv:1509.04529v1`, dated
`2015-09-15`):

1. **Theorem 2.7 square-index strictness witness (`squareWitnessSeq`)**: the triangular fuzzy
   sequence supported on $[-k, k]$ at positive squares $k = n^2$ and $[2, 6]$ elsewhere, belonging
   to $S_{2^r}^\beta(F, \Delta^m)$ with limit level set
   $[2^{m+1}(\alpha - 1), 2^{m+1}(1 - \alpha)]$ for $1/2 < \beta \le 1$, yet outside
   $N_{2^r}^\beta(1, F, \Delta^m)$ (noting that the preprint's text prints $2^m(1 - \alpha)$ for the
   upper endpoint, whereas Minkowski subtraction gives $2^{m+1}(1 - \alpha)$).
2. **Theorem 2.12 cube-index strictness witness (`cubeStrongWitnessSeq`)**: the triangular fuzzy
   sequence supported on $[2, 4]$ at positive cubes $k = n^3$ and $[5, 11]$ elsewhere, belonging to
   $N_{2^r}^\gamma(1, F, \Delta^m)$ with limit level set $[2^m(3\alpha - 3), 2^m(3 - 3\alpha)]$
   for $1/3 < \gamma \le 1$, yet outside $N_{2^r}^\beta(1, F, \Delta^m)$ for $0 < \beta \le 1/3$.

## Main declarations

* `squareWitnessSeq`, `squareWitnessLimit`, `squareWitnessLimit_levelSet`,
  `squareWitnessSeq_isLacunaryStatDiffConvergentTo`,
  `squareWitnessSeq_not_mem_strongLacunaryDiffSpace`: `Theorem 2.7` witness.
* `cubeStrongWitnessSeq`, `cubeStrongWitnessLimit`, `cubeStrongWitnessLimit_levelSet`,
  `cubeStrongWitnessSeq_isStrongLacunaryDiffSummableTo`,
  `cubeStrongWitnessSeq_not_mem_strongLacunaryDiffSpace`: `Theorem 2.12` witness.

## Source correspondence

All anchors refer to `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`) inside
`namespace Papers.arxiv_1509_04529`:
* `Theorem 2.7` strictness witness (lines 507–545): `squareWitnessSeq`, `squareWitnessLimit`,
  `squareWitnessLimit_levelSet`, `squareWitnessSeq_isLacunaryStatDiffConvergentTo`,
  `squareWitnessSeq_not_mem_strongLacunaryDiffSpace`.
* `Theorem 2.12` strictness witness (lines 645–683): `cubeStrongWitnessSeq`,
  `cubeStrongWitnessLimit`, `cubeStrongWitnessLimit_levelSet`,
  `cubeStrongWitnessSeq_isStrongLacunaryDiffSummableTo`,
  `cubeStrongWitnessSeq_not_mem_strongLacunaryDiffSpace`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for `Theorem 2.7` (line 541 prints
$[2^{m+1}(\alpha - 1), 2^m(1 - \alpha)]$ for the limit's $\alpha$-level set, whereas symmetric
Minkowski subtraction of $[2 + 2\alpha, 6 - 2\alpha]$ gives
$[2^{m+1}(\alpha - 1), 2^{m+1}(1 - \alpha)]$, formalized in `squareWitnessLimit_levelSet`).
-/

@[expose] public section

namespace Papers.arxiv_1509_04529

open PaperLib
open _root_.Filter PaperLib.Filter FuzzyNumber
open scoped Topology

/-! ### 1. Theorem 2.7 Square-Index Triangular Fuzzy Witness -/

/-- Square-index triangular fuzzy sequence from `Theorem 2.7` (`arXiv:1509.04529v1`, lines 513–535).
-/
noncomputable def squareWitnessSeq (k : ℕ) : FuzzyNumber := by
  classical
  exact if ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2 then
    triangular (-(k : ℝ)) 0 (k : ℝ) (by linarith) (by linarith)
  else
    triangular 2 4 6 (by norm_num) (by norm_num)

private lemma squareWitnessSeq_of_not_square {k : ℕ}
    (hk : ¬ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 2) :
    squareWitnessSeq k = triangular 2 4 6 (by norm_num) (by norm_num) := by
  classical
  dsimp only [squareWitnessSeq]
  exact ite_eq_right hk

private lemma squareWitnessSeq_of_square {n : ℕ} (hn : 1 ≤ n) :
    squareWitnessSeq (n ^ 2) =
      triangular (-((n ^ 2 : ℕ) : ℝ)) 0 ((n ^ 2 : ℕ) : ℝ) (by linarith) (by linarith) := by
  classical
  dsimp only [squareWitnessSeq]
  exact ite_eq_left ⟨n, hn, rfl⟩

/-- Limit fuzzy number `X₀` of `Δ^m squareWitnessSeq` in `Theorem 2.7`. -/
noncomputable def squareWitnessLimit (m : ℕ) : FuzzyNumber :=
  Function.iterSeqDiff m (fun _ ↦ triangular 2 4 6 (by norm_num) (by norm_num)) 0

/-- Exact $\alpha$-level set of `squareWitnessLimit m` for `m ≥ 1`:
`[2^{m+1}(α - 1), 2^{m+1}(1 - α)]`. -/
theorem squareWitnessLimit_levelSet {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (squareWitnessLimit m).levelSet α =
      Set.Icc ((2 : ℝ) ^ (m + 1) * (α - 1)) ((2 : ℝ) ^ (m + 1) * (1 - α)) := by
  let base := triangular 2 4 6 (by norm_num) (by norm_num)
  have hb := iterSeqDiff_const_bounds base m hm hα
  rw [levelSet_eq_Icc _ hα.2]
  dsimp only [squareWitnessLimit]
  have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m - 1) * 4 := by
    have : m + 1 = (m - 1) + 2 := by omega
    rw [this, pow_add]
    norm_num
  rw [hb.1, hb.2]
  dsimp only [base]
  rw [lower_triangular _ _ _ _ _ hα, upper_triangular _ _ _ _ _ hα, hpow]
  congr 1 <;> ring

/-- For `θ = (2^r)`, `m ≥ 1`, and `1/2 < β ≤ 1`, `squareWitnessSeq` converges in
`S_{2^r}^β(F, Δ^m)` to `squareWitnessLimit m`. -/
theorem squareWitnessSeq_isLacunaryStatDiffConvergentTo {m : ℕ} (_hm : 1 ≤ m) {β : ℝ}
    (hβ : (1 : ℝ) / 2 < β) :
    IsLacunaryStatDiffConvergentTo LacunaryIndexSeq.dyadic β m squareWitnessSeq
      (squareWitnessLimit m) := by
  classical
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hβ' : (1 : ℝ) / ((2 : ℕ) : ℝ) < β := by norm_num; linarith
  have hlim := tendsto_dyadic_rpow_count_div_zero 2 m (by norm_num) hβ'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r _ ↦ ?_)
  have hsub :
      (LacunaryIndexSeq.dyadic.block r).filter
          (· ∈ {k : ℕ | ε ≤ dist (Function.iterSeqDiff m squareWitnessSeq k)
            (squareWitnessLimit m)}) ⊆
        (LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 2) := by
    intro k hk
    obtain ⟨hkblk, hkε⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkblk, ?_⟩
    by_contra hnot
    have heq : Function.iterSeqDiff m squareWitnessSeq k = squareWitnessLimit m :=
      iterSeqDiff_eq_const_of_forall_add_le fun j hjm ↦
        squareWitnessSeq_of_not_square fun ⟨n, _, hkn⟩ ↦ hnot ⟨j, hjm, n, hkn⟩
    rw [Set.mem_ofPred_eq, heq, dist_self] at hkε
    linarith
  have hcard :
      Filter.lacunaryCount LacunaryIndexSeq.dyadic
        {k : ℕ | ε ≤ dist (Function.iterSeqDiff m squareWitnessSeq k) (squareWitnessLimit m)} r ≤
      ((LacunaryIndexSeq.dyadic.block r).filter
        (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 2)).card := by
    rw [Filter.lacunaryCount_eq_card_filter]
    convert Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For `θ = (2^r)`, `p = 1`, `m ≥ 1`, and `1/2 < β ≤ 1`, `squareWitnessSeq` does NOT belong to
`N_{2^r}^β(1, F, Δ^m)`. -/
theorem squareWitnessSeq_not_mem_strongLacunaryDiffSpace {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ0 : (1 : ℝ) / 2 < β) (hβ1 : β ≤ 1) :
    squareWitnessSeq ∉ strongLacunaryDiffSpace LacunaryIndexSeq.dyadic 1 β m := by
  classical
  rintro ⟨X₀, hX₀⟩
  have hβ_pos : 0 < β := by linarith
  have hstat_X₀ : IsLacunaryStatDiffConvergentTo LacunaryIndexSeq.dyadic β m squareWitnessSeq X₀ :=
    hX₀.isLacunaryStatDiffConvergentTo_self hβ_pos zero_lt_one
  have hstat_lim : IsLacunaryStatDiffConvergentTo LacunaryIndexSeq.dyadic β m squareWitnessSeq
      (squareWitnessLimit m) :=
    squareWitnessSeq_isLacunaryStatDiffConvergentTo hm hβ0
  have hX₀_eq : X₀ = squareWitnessLimit m := hstat_X₀.unique hβ_pos hβ1 hstat_lim
  rw [hX₀_eq] at hX₀
  rw [isStrongLacunaryDiffSummableTo_iff, Filter.isStrongLacunarySummableTo_iff] at hX₀
  obtain ⟨c, hc, hcount⟩ := card_rpow_in_dyadic_block_lower 2 m le_rfl
  have hpow_top : Tendsto (fun r : ℕ ↦ ((2 ^ (r - 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat 1))
  have hlower : Tendsto (fun r : ℕ ↦ (1 : ℝ) - 6 / ((2 ^ (r - 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow_top)
  have hhalf_pos : (0 : ℝ) < (1 : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have hle : ∀ᶠ r in atTop,
      (1 : ℝ) - 6 / ((2 ^ (r - 1) : ℕ) : ℝ) ≤
        (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
          dist (Function.iterSeqDiff m squareWitnessSeq k) (squareWitnessLimit m) ^ (1 : ℝ)) /
            (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β := by
    filter_upwards [eventually_ge_atTop 4, hcount,
      ((tendsto_rpow_atTop hhalf_pos).comp hpow_top).eventually
        (eventually_gt_atTop (1 / c))] with r hr hcnt hbig
    let S := (LacunaryIndexSeq.dyadic.block r).filter
      (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ 2 ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ 2 = k + j)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have h1 : (1 : ℝ) < c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) := by
        calc (1 : ℝ) = c * (1 / c) := by field_simp
          _ < c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) :=
              mul_lt_mul_of_pos_left hbig hc
      exact lt_of_lt_of_le (zero_lt_one.trans h1) hcnt
    have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
    obtain ⟨k₀, hk₀⟩ := hS_ne
    obtain ⟨hk₀_blk, n, hnm1, rfl, hnoq⟩ := Finset.mem_filter.mp hk₀
    have hk₀_gt : ((2 ^ (r - 1) : ℕ) : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
      rw [LacunaryIndexSeq.dyadic.mem_block_iff (by omega),
        LacunaryIndexSeq.dyadic_apply_pos (by omega : 0 < r - 1)] at hk₀_blk
      exact_mod_cast hk₀_blk.1
    have htail : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        squareWitnessSeq (n ^ 2 + j) = triangular 2 4 6 (by norm_num) (by norm_num) :=
      fun j hj1 hjm ↦
        squareWitnessSeq_of_not_square fun ⟨q, _, hqeq⟩ ↦ hnoq j hj1 hjm ⟨q, hqeq.symm⟩
    have hn1 : 1 ≤ n := by omega
    have h2rR : (8 : ℝ) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by
      have h2r : 2 ^ 3 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h2r
    have hdist_k₀ :
        ((2 ^ (r - 1) : ℕ) : ℝ) - 6 ≤
          dist (Function.iterSeqDiff m squareWitnessSeq (n ^ 2)) (squareWitnessLimit m) := by
      rw [squareWitnessLimit, dist_iterSeqDiff_const_of_eq_tail htail,
        squareWitnessSeq_of_square hn1, dist_triangular]
      have habs1 : |-((n ^ 2 : ℕ) : ℝ) - 2| = ((n ^ 2 : ℕ) : ℝ) + 2 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      calc ((2 ^ (r - 1) : ℕ) : ℝ) - 6
          ≤ ((n ^ 2 : ℕ) : ℝ) + 2 := by linarith
        _ = |-((n ^ 2 : ℕ) : ℝ) - 2| := habs1.symm
        _ ≤ max |-((n ^ 2 : ℕ) : ℝ) - 2| |0 - 4| := le_max_left _ _
        _ ≤ max (max |-((n ^ 2 : ℕ) : ℝ) - 2| |0 - 4|) |((n ^ 2 : ℕ) : ℝ) - 6| :=
              le_max_left _ _
    have hsum_ge :
        ((2 ^ (r - 1) : ℕ) : ℝ) - 6 ≤
          ∑ k ∈ LacunaryIndexSeq.dyadic.block r,
            dist (Function.iterSeqDiff m squareWitnessSeq k) (squareWitnessLimit m) :=
      hdist_k₀.trans (Finset.single_le_sum (fun _ _ ↦ dist_nonneg) hk₀_blk)
    have hlen : (LacunaryIndexSeq.dyadic.blockLen r : ℝ) = ((2 ^ (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast LacunaryIndexSeq.blockLen_dyadic_of_two_le (by omega)
    have hlen1 : (1 : ℝ) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow_le : ((2 ^ (r - 1) : ℕ) : ℝ) ^ β ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlen1 hβ1
    have hpow_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have hlen_pos : (0 : ℝ) < ((2 ^ (r - 1) : ℕ) : ℝ) := by positivity
    simp only [Real.rpow_one]
    rw [hlen]
    calc (1 : ℝ) - 6 / ((2 ^ (r - 1) : ℕ) : ℝ)
        = (((2 ^ (r - 1) : ℕ) : ℝ) - 6) / ((2 ^ (r - 1) : ℕ) : ℝ) := by
            rw [sub_div, div_self hlen_pos.ne']
      _ ≤ (((2 ^ (r - 1) : ℕ) : ℝ) - 6) / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_left (by linarith) hpow_pos hpow_le
      _ ≤ (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
              dist (Function.iterSeqDiff m squareWitnessSeq k) (squareWitnessLimit m)) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_right hsum_ge hpow_pos.le
  have h1le0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlower hX₀ hle
  linarith

/-! ### 2. Theorem 2.12 Cube-Index Triangular Fuzzy Witness -/

/-- Cube-index triangular fuzzy sequence from `Theorem 2.12` (`arXiv:1509.04529v1`, lines 649–671).
-/
noncomputable def cubeStrongWitnessSeq (k : ℕ) : FuzzyNumber := by
  classical
  exact if ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 3 then
    triangular 2 3 4 (by norm_num) (by norm_num)
  else
    triangular 5 8 11 (by norm_num) (by norm_num)

private lemma cubeStrongWitnessSeq_of_not_cube {k : ℕ}
    (hk : ¬ ∃ n : ℕ, 1 ≤ n ∧ k = n ^ 3) :
    cubeStrongWitnessSeq k = triangular 5 8 11 (by norm_num) (by norm_num) := by
  classical
  dsimp only [cubeStrongWitnessSeq]
  exact ite_eq_right hk

private lemma cubeStrongWitnessSeq_of_cube {n : ℕ} (hn : 1 ≤ n) :
    cubeStrongWitnessSeq (n ^ 3) = triangular 2 3 4 (by norm_num) (by norm_num) := by
  classical
  dsimp only [cubeStrongWitnessSeq]
  exact ite_eq_left ⟨n, hn, rfl⟩

/-- Limit fuzzy number `X₀` of `Δ^m cubeStrongWitnessSeq` in `Theorem 2.12`. -/
noncomputable def cubeStrongWitnessLimit (m : ℕ) : FuzzyNumber :=
  Function.iterSeqDiff m (fun _ ↦ triangular 5 8 11 (by norm_num) (by norm_num)) 0

/-- Exact $\alpha$-level set of `cubeStrongWitnessLimit m` for `m ≥ 1`:
`[2^m(3α - 3), 2^m(3 - 3α)]` (`arXiv:1509.04529v1`, line 678). -/
theorem cubeStrongWitnessLimit_levelSet {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (cubeStrongWitnessLimit m).levelSet α =
      Set.Icc ((2 : ℝ) ^ m * (3 * α - 3)) ((2 : ℝ) ^ m * (3 - 3 * α)) := by
  let base := triangular 5 8 11 (by norm_num) (by norm_num)
  have hb := iterSeqDiff_const_bounds base m hm hα
  rw [levelSet_eq_Icc _ hα.2]
  dsimp only [cubeStrongWitnessLimit]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  rw [hb.1, hb.2]
  dsimp only [base]
  rw [lower_triangular _ _ _ _ _ hα, upper_triangular _ _ _ _ _ hα, hpow]
  congr 1 <;> ring

private lemma dist_iterSeqDiff_cubeStrongWitnessSeq_le (m k : ℕ) :
    dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) ≤
      (2 : ℝ) ^ m * 7 := by
  induction m generalizing k with
  | zero =>
    simp only [Function.iterSeqDiff_zero, cubeStrongWitnessLimit, pow_zero, one_mul]
    dsimp only [cubeStrongWitnessSeq]
    split_ifs
    · rw [dist_triangular]
      norm_num
    · rw [dist_self]
      norm_num
  | succ m ih =>
    have hconst : cubeStrongWitnessLimit (m + 1) =
        cubeStrongWitnessLimit m - cubeStrongWitnessLimit m := by
      dsimp only [cubeStrongWitnessLimit]
      rw [Function.iterSeqDiff_succ, Function.seqDiff_apply]
      congr 1
      exact iterSeqDiff_eq_const_of_forall_add_le (m := m) (k := 1) fun _ _ ↦ rfl
    rw [Function.iterSeqDiff_succ, Function.seqDiff_apply, hconst, pow_succ']
    calc dist (Function.iterSeqDiff m cubeStrongWitnessSeq k -
            Function.iterSeqDiff m cubeStrongWitnessSeq (k + 1))
          (cubeStrongWitnessLimit m - cubeStrongWitnessLimit m)
        ≤ dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) +
            dist (Function.iterSeqDiff m cubeStrongWitnessSeq (k + 1))
              (cubeStrongWitnessLimit m) := dist_sub_sub_le _ _ _ _
      _ ≤ (2 : ℝ) ^ m * 7 + (2 : ℝ) ^ m * 7 := add_le_add (ih k) (ih (k + 1))
      _ = 2 * (2 : ℝ) ^ m * 7 := by ring

/-- For `θ = (2^r)`, `p = 1`, `m ≥ 1`, and `1/3 < γ ≤ 1`, `cubeStrongWitnessSeq` is strongly
summable in `N_{2^r}^γ(1, F, Δ^m)` to `cubeStrongWitnessLimit m`. -/
theorem cubeStrongWitnessSeq_isStrongLacunaryDiffSummableTo {m : ℕ} (_hm : 1 ≤ m) {γ : ℝ}
    (hγ : (1 : ℝ) / 3 < γ) :
    IsStrongLacunaryDiffSummableTo LacunaryIndexSeq.dyadic 1 γ m cubeStrongWitnessSeq
      (cubeStrongWitnessLimit m) := by
  classical
  rw [isStrongLacunaryDiffSummableTo_iff, Filter.isStrongLacunarySummableTo_iff]
  let C : ℝ := (2 : ℝ) ^ m * 7
  have hγ' : (1 : ℝ) / ((3 : ℕ) : ℝ) < γ := by norm_num; linarith
  have hlim :
      Tendsto (fun r : ℕ ↦ C *
        ((((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3)).card : ℝ) /
            (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ γ))
        atTop (𝓝 0) := by
    have h0 := (tendsto_dyadic_rpow_count_div_zero 3 m (by norm_num) hγ').const_mul C
    rw [mul_zero] at h0
    convert h0 using 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    ((eventually_ge_atTop 1).mono fun r _ ↦ ?_)
  let Bad := (LacunaryIndexSeq.dyadic.block r).filter
    (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3)
  have hsplit :
      ∑ k ∈ LacunaryIndexSeq.dyadic.block r,
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) =
        (∑ k ∈ (LacunaryIndexSeq.dyadic.block r).filter
            (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3),
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m)) +
        (∑ k ∈ (LacunaryIndexSeq.dyadic.block r).filter
            (fun k ↦ ¬ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3),
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hzero :
      ∑ k ∈ (LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ¬ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3),
        dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hnot := (Finset.mem_filter.mp hk).2
      have heq : Function.iterSeqDiff m cubeStrongWitnessSeq k = cubeStrongWitnessLimit m :=
        iterSeqDiff_eq_const_of_forall_add_le fun j hjm ↦
          cubeStrongWitnessSeq_of_not_cube fun ⟨n, _, hkn⟩ ↦ hnot ⟨j, hjm, n, hkn⟩
      rw [heq, dist_self]
  have hbad_le :
      ∑ k ∈ Bad,
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) ≤
        (Bad.card : ℝ) * C := by
    calc ∑ k ∈ Bad,
            dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m)
        ≤ ∑ _ ∈ Bad, C :=
          Finset.sum_le_sum fun k _ ↦ dist_iterSeqDiff_cubeStrongWitnessSeq_le m k
      _ = (Bad.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Real.rpow_one]
  have hsum_le :
      ∑ k ∈ LacunaryIndexSeq.dyadic.block r,
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) ≤
        (Bad.card : ℝ) * C := by
    rw [hsplit, hzero, add_zero]
    exact hbad_le
  calc (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m)) /
        (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ γ
      ≤ ((Bad.card : ℝ) * C) / (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ γ :=
        div_le_div_of_nonneg_right hsum_le (Real.rpow_nonneg (Nat.cast_nonneg _) γ)
    _ = C * ((Bad.card : ℝ) / (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ γ) := by ring

/-- For `θ = (2^r)`, `p = 1`, `m ≥ 1`, and `0 < β ≤ 1/3`, `cubeStrongWitnessSeq` does NOT belong
to `N_{2^r}^β(1, F, Δ^m)`. -/
theorem cubeStrongWitnessSeq_not_mem_strongLacunaryDiffSpace {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ (1 : ℝ) / 3) :
    cubeStrongWitnessSeq ∉ strongLacunaryDiffSpace LacunaryIndexSeq.dyadic 1 β m := by
  classical
  rintro ⟨X₀, hX₀⟩
  have h1_X₀ : IsStrongLacunaryDiffSummableTo LacunaryIndexSeq.dyadic 1 1 m
      cubeStrongWitnessSeq X₀ :=
    hX₀.mono_order hβ0 (hβ1.trans (by norm_num))
  have h1_lim : IsStrongLacunaryDiffSummableTo LacunaryIndexSeq.dyadic 1 1 m
      cubeStrongWitnessSeq (cubeStrongWitnessLimit m) :=
    cubeStrongWitnessSeq_isStrongLacunaryDiffSummableTo hm (by norm_num)
  have hX₀_eq : X₀ = cubeStrongWitnessLimit m :=
    (h1_X₀.isLacunaryStatDiffConvergentTo_self zero_lt_one zero_lt_one).unique
      zero_lt_one le_rfl
      (h1_lim.isLacunaryStatDiffConvergentTo_self zero_lt_one zero_lt_one)
  rw [hX₀_eq] at hX₀
  rw [isStrongLacunaryDiffSummableTo_iff, Filter.isStrongLacunarySummableTo_iff] at hX₀
  obtain ⟨c, hc, hcount⟩ := card_rpow_in_dyadic_block_lower 3 m (by norm_num)
  have hpos_lim :
      ∀ᶠ r in atTop,
        7 * c ≤
          (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
            dist (Function.iterSeqDiff m cubeStrongWitnessSeq k)
              (cubeStrongWitnessLimit m) ^ (1 : ℝ)) /
            (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β := by
    filter_upwards [eventually_ge_atTop 2, hcount] with r hr hcnt
    let S := (LacunaryIndexSeq.dyadic.block r).filter
      (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ 3 ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ 3 = k + j)
    have hS_sub : S ⊆ LacunaryIndexSeq.dyadic.block r := Finset.filter_subset _ _
    have hterm : ∀ k ∈ S,
        (7 : ℝ) ≤ dist (Function.iterSeqDiff m cubeStrongWitnessSeq k)
          (cubeStrongWitnessLimit m) := by
      intro k hk
      obtain ⟨_, n, hnm1, rfl, hnoq⟩ := Finset.mem_filter.mp hk
      have htail : ∀ j : ℕ, 1 ≤ j → j ≤ m →
          cubeStrongWitnessSeq (n ^ 3 + j) = triangular 5 8 11 (by norm_num) (by norm_num) :=
        fun j hj1 hjm ↦
          cubeStrongWitnessSeq_of_not_cube fun ⟨q, _, hqeq⟩ ↦ hnoq j hj1 hjm ⟨q, hqeq.symm⟩
      have hn1 : 1 ≤ n := by omega
      rw [cubeStrongWitnessLimit, dist_iterSeqDiff_const_of_eq_tail htail,
        cubeStrongWitnessSeq_of_cube hn1, dist_triangular]
      norm_num
    simp only [Real.rpow_one]
    have hsum_ge : (S.card : ℝ) * 7 ≤
        ∑ k ∈ LacunaryIndexSeq.dyadic.block r,
          dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) := by
      calc (S.card : ℝ) * 7 = ∑ _ ∈ S, (7 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S,
              dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ LacunaryIndexSeq.dyadic.block r,
              dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ dist_nonneg
    have hlen : (LacunaryIndexSeq.dyadic.blockLen r : ℝ) = ((2 ^ (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast LacunaryIndexSeq.blockLen_dyadic_of_two_le hr
    have hlen1 : (1 : ℝ) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow_le : ((2 ^ (r - 1) : ℕ) : ℝ) ^ β ≤
        ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hlen1 hβ1
    have hpow_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have hpow3_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hcnt' : c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ (S.card : ℝ) := by
      convert hcnt using 2
    rw [hlen]
    calc 7 * c
        = (7 * (c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
            field_simp [hpow3_pos.ne']
      _ ≤ (7 * (c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by norm_num) (mul_nonneg hc.le hpow3_pos.le)) hpow_pos hpow_le
      _ = (c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * 7) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := by ring
      _ ≤ ((S.card : ℝ) * 7) / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcnt' (by norm_num)) hpow_pos.le
      _ ≤ (∑ k ∈ LacunaryIndexSeq.dyadic.block r,
              dist (Function.iterSeqDiff m cubeStrongWitnessSeq k) (cubeStrongWitnessLimit m)) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_right hsum_ge hpow_pos.le
  have hle0 : 7 * c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hX₀ hpos_lim
  linarith

end Papers.arxiv_1509_04529
