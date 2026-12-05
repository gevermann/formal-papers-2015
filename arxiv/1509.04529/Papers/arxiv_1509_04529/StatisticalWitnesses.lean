module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hıfsı Altınok and Damla Yağdıran, "Lacunary statistical convergence of order β in difference
sequences of fuzzy numbers", arXiv:1509.04529 (v1), https://arxiv.org/abs/1509.04529. Original
paper copyright (c) 2015 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1509_04529.Inclusions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Statistical Strictness and $\beta > 1$ Alternating Fuzzy Witnesses from Section 2

This module formalizes the dyadic power-counting infrastructure and the first two explicit
triangular fuzzy-number sequence constructions from Section 2 of Hıfsı Altınok and Damla Yağdıran,
*Lacunary statistical convergence of order $\beta$ in difference sequences of fuzzy numbers*
(`arXiv:1509.04529v1`, dated `2015-09-15`):

1. **Post-Lemma 2.2 $\beta > 1$ non-uniqueness example (`altOddEvenSeq`)**: the alternating
   triangular fuzzy sequence taking values `triangular 0 1 2` on even indices and `triangular 3 4 5`
   on odd indices, with exact $\alpha$-level sets
   $[2^m \alpha - 2^{m-1} \cdot 5, -2^m \alpha - 2^{m-1}]$ and
   $[2^m \alpha + 2^{m-1}, -2^m \alpha + 2^{m-1} \cdot 5]$ for $m \ge 1$, converging in
   $S_\theta^\beta(F, \Delta^m)$ simultaneously to two distinct limits whenever $\beta > 1$.
2. **Theorem 2.5 cube-index strictness witness (`cubeWitnessSeq`)**: the triangular fuzzy sequence
   supported on $[k - 1/2, k + 1/2]$ at cubes $k = n^3$ and $[1/2, 3/2]$ elsewhere, belonging to
   $S_{2^r}^\gamma(F, \Delta^m)$ with limit level set $[2^{m-1}(\alpha - 1), 2^{m-1}(1 - \alpha)]$
   for $1/3 < \gamma \le 1$, yet outside $S_{2^r}^\beta(F, \Delta^m)$ for $0 < \beta \le 1/3$.

## Main declarations

* `altOddEvenSeq`, `altOddEvenSeq_levelSet_even`, `altOddEvenSeq_levelSet_odd`,
  `iterSeqDiff_altOddEvenSeq_levelSet_even`, `iterSeqDiff_altOddEvenSeq_levelSet_odd`,
  `iterSeqDiff_altOddEvenSeq_zero_ne_one`,
  `altOddEvenSeq_isLacunaryStatDiffConvergentTo_both`: post-`Lemma 2.2` $\beta > 1$ example.
* `cubeWitnessSeq`, `cubeWitnessLimit`, `cubeWitnessLimit_levelSet`,
  `cubeWitnessSeq_isLacunaryStatDiffConvergentTo`, `cubeWitnessSeq_not_mem_lacunaryStatDiffSpace`:
  `Theorem 2.5` witness.

## Source correspondence

All anchors refer to `hfs-dam-tez1.tex` (`arXiv:1509.04529v1`) inside
`namespace Papers.arxiv_1509_04529`:
* Post-`Lemma 2.2` $\beta > 1$ example (lines 267–336): `altOddEvenSeq`,
  `altOddEvenSeq_levelSet_even`, `altOddEvenSeq_levelSet_odd`,
  `iterSeqDiff_altOddEvenSeq_levelSet_even`, `iterSeqDiff_altOddEvenSeq_levelSet_odd`,
  `iterSeqDiff_altOddEvenSeq_zero_ne_one`, `altOddEvenSeq_isLacunaryStatDiffConvergentTo_both`.
* `Theorem 2.5` strictness witness (lines 421–455): `cubeWitnessSeq`, `cubeWitnessLimit`,
  `cubeWitnessLimit_levelSet`, `cubeWitnessSeq_isLacunaryStatDiffConvergentTo`,
  `cubeWitnessSeq_not_mem_lacunaryStatDiffSpace`.
-/

@[expose] public section

namespace Papers.arxiv_1509_04529

open PaperLib
open _root_.Filter PaperLib.Filter FuzzyNumber
open scoped Topology

/-! ### Shared level-endpoint and dyadic power-counting helpers -/

/-- Translation invariance of `FuzzyNumber` supremum-level distance under right Minkowski
subtraction. -/
lemma dist_sub_right_eq (A B L : FuzzyNumber) : dist (A - L) (B - L) = dist A B := by
  rw [dist_def, dist_def]
  congr 1
  ext d
  simp only [Set.mem_image, levelDist_def]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α, hα, ?_⟩
    simp only [lower_sub _ _ hα, upper_sub _ _ hα, sub_sub_sub_cancel_right]
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α, hα, ?_⟩
    simp only [lower_sub _ _ hα, upper_sub _ _ hα, sub_sub_sub_cancel_right]

private lemma iterSeqDiff_const_shift (X₀ : FuzzyNumber) (m k : ℕ) :
    Function.iterSeqDiff m (fun _ ↦ X₀) k = Function.iterSeqDiff m (fun _ ↦ X₀) 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterSeqDiff_succ, Function.seqDiff_apply, ih k, ih (k + 1), ih (0 + 1)]

/-- Exact $\alpha$-level endpoints of the `m`-th iterated forward difference of a constant fuzzy
sequence `fun _ ↦ X₀` at index `0` for `m ≥ 1`. -/
lemma iterSeqDiff_const_bounds (X₀ : FuzzyNumber) (m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (Function.iterSeqDiff m (fun _ ↦ X₀) 0).lower α =
        (2 : ℝ) ^ (m - 1) * (X₀.lower α - X₀.upper α) ∧
      (Function.iterSeqDiff m (fun _ ↦ X₀) 0).upper α =
        (2 : ℝ) ^ (m - 1) * (X₀.upper α - X₀.lower α) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Function.iterSeqDiff_one, Function.seqDiff_apply, Nat.sub_self, pow_zero, one_mul,
      lower_sub X₀ X₀ hα, upper_sub X₀ X₀ hα, and_self]
  | succ m hm ih =>
    rw [Function.iterSeqDiff_succ, Function.seqDiff_apply, iterSeqDiff_const_shift X₀ m 1,
      lower_sub _ _ hα, upper_sub _ _ hα, ih.1, ih.2]
    have hpow : (2 : ℝ) ^ (m + 1 - 1) = 2 * (2 : ℝ) ^ (m - 1) := by
      have : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    constructor <;> ring

/-- If `X` equals `X₀` on the entire stencil `[k, k + m]`, then `Δ^m X k` equals the
constant-sequence limit `Δ^m (fun _ ↦ X₀) 0`. -/
lemma iterSeqDiff_eq_const_of_forall_add_le {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    {m k : ℕ} (h : ∀ j : ℕ, j ≤ m → X (k + j) = X₀) :
    Function.iterSeqDiff m X k = Function.iterSeqDiff m (fun _ ↦ X₀) 0 :=
  (Function.iterSeqDiff_eq_of_forall_add_le h).trans (iterSeqDiff_const_shift X₀ m k)

/-- If `X (k + j) = X₀` for all `1 ≤ j ≤ m`, then
`dist (Δ^m X k) (Δ^m (fun _ ↦ X₀) 0) = dist (X k) X₀`. -/
lemma dist_iterSeqDiff_const_of_eq_tail {X : ℕ → FuzzyNumber} {X₀ : FuzzyNumber}
    {m k : ℕ} (htail : ∀ j : ℕ, 1 ≤ j → j ≤ m → X (k + j) = X₀) :
    dist (Function.iterSeqDiff m X k) (Function.iterSeqDiff m (fun _ ↦ X₀) 0) =
      dist (X k) X₀ := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hk1 : ∀ j : ℕ, j ≤ m → X (k + 1 + j) = X₀ := fun j hj ↦ by
      have h1 := htail (j + 1) (by omega) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using h1
    have hright : Function.iterSeqDiff m X (k + 1) = Function.iterSeqDiff m (fun _ ↦ X₀) 0 :=
      iterSeqDiff_eq_const_of_forall_add_le hk1
    have hconst : Function.iterSeqDiff (m + 1) (fun _ ↦ X₀) 0 =
        Function.iterSeqDiff m (fun _ ↦ X₀) 0 - Function.iterSeqDiff m (fun _ ↦ X₀) 0 := by
      rw [Function.iterSeqDiff_succ, Function.seqDiff_apply, iterSeqDiff_const_shift X₀ m (0 + 1)]
    rw [Function.iterSeqDiff_succ, Function.seqDiff_apply, hright, hconst, dist_sub_right_eq]
    exact ih fun j hj1 hjm ↦ htail j hj1 (by omega)

private lemma card_shift_le_mul (P : ℕ → Prop) (m r : ℕ) [DecidablePred P]
    [DecidablePred (fun k ↦ ∃ j : ℕ, j ≤ m ∧ P (k + j))] (hr : 1 ≤ r) :
    ((LacunaryIndexSeq.dyadic.block r).filter
        (fun k ↦ ∃ j : ℕ, j ≤ m ∧ P (k + j))).card ≤
      (m + 1) * (((Finset.Ioc 0 (LacunaryIndexSeq.dyadic r + m)).filter P).card) := by
  classical
  let T := (Finset.Ioc 0 (LacunaryIndexSeq.dyadic r + m)).filter P
  have hsub :
      (LacunaryIndexSeq.dyadic.block r).filter (fun k ↦ ∃ j : ℕ, j ≤ m ∧ P (k + j)) ⊆
        (Finset.range (m + 1)).biUnion (fun j ↦ T.image (fun t ↦ t - j)) := by
    intro k hk
    obtain ⟨hkblk, j, hjm, hkjS⟩ := Finset.mem_filter.mp hk
    rw [LacunaryIndexSeq.dyadic.mem_block_iff hr] at hkblk
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + j, ?_, by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hkjS⟩
  calc ((LacunaryIndexSeq.dyadic.block r).filter (fun k ↦ ∃ j : ℕ, j ≤ m ∧ P (k + j))).card
      ≤ ((Finset.range (m + 1)).biUnion (fun j ↦ T.image (fun t ↦ t - j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (m + 1), (T.image (fun t ↦ t - j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range (m + 1), T.card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = (m + 1) * T.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma card_rpow_filter_le (d N : ℕ) (hd : 1 ≤ d)
    [DecidablePred (fun k : ℕ ↦ ∃ n : ℕ, k = n ^ d)] :
    ((Finset.Ioc 0 N).filter (fun k : ℕ ↦ ∃ n : ℕ, k = n ^ d)).card ≤
      Nat.floor ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
  classical
  let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hsub : (Finset.Ioc 0 N).filter (fun k : ℕ ↦ ∃ n : ℕ, k = n ^ d) ⊆
      (Finset.Icc 1 M).image (fun n ↦ n ^ d) := by
    intro k hk
    obtain ⟨hkIoc, n, rfl⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Ioc] at hkIoc
    rw [Finset.mem_image]
    refine ⟨n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hn0
      have : n = 0 := by omega
      subst this
      simp [zero_pow (by omega : d ≠ 0)] at hkIoc
    · rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
      have hnd : ((n : ℝ) ^ d) ≤ (N : ℝ) := by exact_mod_cast hkIoc.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      calc (n : ℝ) = ((n : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
              mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hnd (by positivity)
  calc ((Finset.Ioc 0 N).filter (fun k : ℕ ↦ ∃ n : ℕ, k = n ^ d)).card
      ≤ ((Finset.Icc 1 M).image (fun n ↦ n ^ d)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 M).card := Finset.card_image_le
    _ = M := Nat.card_Icc 1 M

/-- Upper asymptotic vanishing of the `m`-shifted `d`-th power density in dyadic blocks
`(2^{r-1}, 2^r]` whenever `1 / d < β`. -/
lemma tendsto_dyadic_rpow_count_div_zero (d m : ℕ) (hd : 1 ≤ d) {β : ℝ}
    (hβ : (1 : ℝ) / (d : ℝ) < β)
    [DecidablePred (fun k : ℕ ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)] :
    Tendsto (fun r : ℕ ↦
        (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)).card : ℝ) /
          (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β)
      atTop (𝓝 0) := by
  classical
  let α : ℝ := (1 : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα0 : 0 < α := div_pos zero_lt_one hd_pos
  let C : ℝ := ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ α
  have hneg : Tendsto (fun r : ℕ ↦ C * ((2 ^ (r - 1) : ℕ) : ℝ) ^ (-(β - α))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℕ ↦ ((2 ^ (r - 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat 1))
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp hpow).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop (max 2 (m + 1))).mono fun r hr ↦ ?_)
  have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hrm : m + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hlen : (LacunaryIndexSeq.dyadic.blockLen r : ℝ) = ((2 ^ (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast LacunaryIndexSeq.blockLen_dyadic_of_two_le hr2
  have hpow_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have hm_le_pow : m ≤ 2 ^ r := by
    have : m < r := by omega
    exact le_trans (Nat.le_of_lt this) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hN_le : ((LacunaryIndexSeq.dyadic r + m : ℕ) : ℝ) ≤ 4 * ((2 ^ (r - 1) : ℕ) : ℝ) := by
    rw [LacunaryIndexSeq.dyadic_apply_pos (by omega : 0 < r)]
    have hnat : 2 ^ r + m ≤ 4 * 2 ^ (r - 1) := by
      have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
        rw [← pow_succ', show r - 1 + 1 = r by omega]
      omega
    exact_mod_cast hnat
  have hcard1 := card_shift_le_mul (fun k : ℕ ↦ ∃ n : ℕ, k = n ^ d) m r (by omega)
  have hcard2 := card_rpow_filter_le d (LacunaryIndexSeq.dyadic r + m) hd
  have hcardR :
      (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)).card : ℝ) ≤
        C * ((2 ^ (r - 1) : ℕ) : ℝ) ^ α := by
    have hfloor : (Nat.floor (((LacunaryIndexSeq.dyadic r + m : ℕ) : ℝ) ^ α) : ℝ) ≤
        ((LacunaryIndexSeq.dyadic r + m : ℕ) : ℝ) ^ α :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) α)
    have hpow_le : ((LacunaryIndexSeq.dyadic r + m : ℕ) : ℝ) ^ α ≤
        (4 : ℝ) ^ α * ((2 ^ (r - 1) : ℕ) : ℝ) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le hα0.le
    have hcomb : (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)).card : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) *
          (Nat.floor (((LacunaryIndexSeq.dyadic r + m : ℕ) : ℝ) ^ α) : ℝ) := by
      dsimp only [α]
      have hnat_comb :
          ((LacunaryIndexSeq.dyadic.block r).filter
            (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)).card ≤
            (m + 1) * Nat.floor
              (((LacunaryIndexSeq.dyadic r + m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
        convert hcard1.trans (Nat.mul_le_mul_left (m + 1) hcard2)
      exact_mod_cast hnat_comb
    calc (((LacunaryIndexSeq.dyadic.block r).filter
            (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)).card : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ α * ((2 ^ (r - 1) : ℕ) : ℝ) ^ α) :=
          hcomb.trans (mul_le_mul_of_nonneg_left (hfloor.trans hpow_le) (Nat.cast_nonneg _))
      _ = C * ((2 ^ (r - 1) : ℕ) : ℝ) ^ α := by dsimp [C]; ring
  rw [hlen]
  have hdiv1 :
      (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ d)).card : ℝ) /
        ((2 ^ (r - 1) : ℕ) : ℝ) ^ β ≤
      (C * ((2 ^ (r - 1) : ℕ) : ℝ) ^ α) / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
    div_le_div_of_nonneg_right hcardR hpow_pos.le
  refine hdiv1.trans_eq ?_
  calc (C * ((2 ^ (r - 1) : ℕ) : ℝ) ^ α) / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β
      = C * (((2 ^ (r - 1) : ℕ) : ℝ) ^ α / ((2 ^ (r - 1) : ℕ) : ℝ) ^ β) := by ring
    _ = C * ((2 ^ (r - 1) : ℕ) : ℝ) ^ (-(β - α)) := by
        rw [← Real.rpow_sub (by positivity), show α - β = -(β - α) by ring]

/-- Lower asymptotic count of isolated `d`-th powers `k = n^d` (`n ≥ m + 1`) inside dyadic blocks
`(2^{r-1}, 2^r]` whose forward `m`-window `(k, k + m]` contains no `d`-th power. -/
lemma card_rpow_in_dyadic_block_lower (d m : ℕ) (hd : 2 ≤ d)
    [DecidablePred (fun k : ℕ ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ d ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ d = k + j)] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop,
      c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ d ∧
            ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ d = k + j)).card : ℝ) := by
  classical
  let α : ℝ := (1 : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < α := div_pos zero_lt_one hd_pos
  let δ : ℝ := (2 : ℝ) ^ α - 1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα0)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hpow_top : Tendsto (fun r : ℕ ↦ ((2 ^ (r - 1) : ℕ) : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp
      (tendsto_natCast_atTop_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat 1)))
  filter_upwards [eventually_ge_atTop (d * (m + 3) + 2),
    hpow_top.eventually (eventually_ge_atTop ((2 : ℝ) / δ + ((m + 2 : ℕ) : ℝ)))] with r hr hbig
  have hr1 : 1 ≤ r := by omega
  let A : ℝ := ((2 ^ (r - 1) : ℕ) : ℝ) ^ α
  let B : ℝ := ((2 ^ r : ℕ) : ℝ) ^ α
  have hB_eq : B = (2 : ℝ) ^ α * A := by
    dsimp [B, A]
    have h2r : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ (r - 1) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    rw [h2r, Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
  let a : ℕ := Nat.floor A
  let b : ℕ := Nat.floor B
  have ha_ge_m1 : m + 1 ≤ a := by
    have hpos : (0 : ℝ) < 2 / δ := div_pos two_pos hδ
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (m + 1)
    have hm1R : ((m + 1 : ℕ) : ℝ) ≤ A := by
      change (2 : ℝ) / δ + ((m + 2 : ℕ) : ℝ) ≤ A at hbig
      linarith
    exact Nat.le_floor hm1R
  have hsub : (Finset.Ioc a b).image (fun n ↦ n ^ d) ⊆
      (LacunaryIndexSeq.dyadic.block r).filter
        (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ d ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ d = k + j) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioc] at hn
    have hnm1 : m + 1 ≤ n := le_trans ha_ge_m1 hn.1.le
    refine Finset.mem_filter.mpr ⟨?_, n, hnm1, rfl, ?_⟩
    · rw [LacunaryIndexSeq.dyadic.mem_block_iff hr1,
        LacunaryIndexSeq.dyadic_apply_pos (by omega : 0 < r - 1),
        LacunaryIndexSeq.dyadic_apply_pos hr1]
      constructor
      · have hAn : A < (n : ℝ) := (Nat.lt_floor_add_one A).trans_le (by exact_mod_cast hn.1)
        have hpow : A ^ d < (n : ℝ) ^ d :=
          pow_lt_pow_left₀ hAn (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by omega)
        have hAd : A ^ d = ((2 ^ (r - 1) : ℕ) : ℝ) := by
          dsimp [A, α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        rw [hAd] at hpow
        exact_mod_cast hpow
      · have hnB : (n : ℝ) ≤ B :=
          (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        have hpow : (n : ℝ) ^ d ≤ B ^ d := pow_le_pow_left₀ (Nat.cast_nonneg n) hnB d
        have hBd : B ^ d = ((2 ^ r : ℕ) : ℝ) := by
          dsimp [B, α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        rw [hBd] at hpow
        exact_mod_cast hpow
    · intro j hj1 hjm ⟨q, hqeq⟩
      rcases Nat.eq_zero_or_pos q with rfl | _
      · simp only [zero_pow (by omega : d ≠ 0)] at hqeq
        omega
      · have hqn : n < q := by
          by_contra hle
          have hpow : q ^ d ≤ n ^ d := Nat.pow_le_pow_left (not_lt.mp hle) d
          omega
        have hgap : n ^ d + m < (n + 1) ^ d := by
          have hd1 : 1 ≤ d - 1 := by omega
          have h1 : n ^ (d - 1) * (n + 1) ≤ (n + 1) ^ (d - 1) * (n + 1) :=
            Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) (d - 1))
          have h2 : (n + 1) ^ (d - 1) * (n + 1) = (n + 1) ^ d := by
            rw [← pow_succ, show d - 1 + 1 = d by omega]
          have h3 : n ^ (d - 1) * (n + 1) = n ^ d + n ^ (d - 1) := by
            have : n ^ d = n ^ (d - 1) * n := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            linarith
          have h4 : n ≤ n ^ (d - 1) := Nat.le_self_pow (by omega) n
          omega
        have hq_ge : (n + 1) ^ d ≤ q ^ d := Nat.pow_le_pow_left hqn d
        omega
  have hinj : Set.InjOn (fun n : ℕ ↦ n ^ d) (Finset.Ioc a b : Set ℕ) := fun x _ y _ hxy ↦
    Nat.pow_left_injective (by omega : d ≠ 0) hxy
  have hcard_ge : ((b - a : ℕ) : ℝ) ≤
      (((LacunaryIndexSeq.dyadic.block r).filter
        (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ d ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ d = k + j)).card : ℝ) := by
    have h1 : b - a ≤ (((LacunaryIndexSeq.dyadic.block r).filter
        (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ d ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ d = k + j)).card) := by
      calc b - a = (Finset.Ioc a b).card := (Nat.card_Ioc a b).symm
        _ = ((Finset.Ioc a b).image (fun n ↦ n ^ d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := by convert Finset.card_le_card hsub
    exact_mod_cast h1
  have hab_le : a ≤ b := Nat.floor_mono (by
    dsimp [A, B, α]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : r - 1 ≤ r)) hα0.le)
  have hdiff : (δ / 2) * A ≤ ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab_le]
    have hb_gt : B - 1 < (b : ℝ) := Nat.sub_one_lt_floor B
    have ha_le : (a : ℝ) ≤ A := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hδA : (δ / 2) * A ≥ 1 := by
      have hA_ge : 2 / δ ≤ A := by linarith [show (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) by positivity]
      calc (δ / 2) * A ≥ (δ / 2) * (2 / δ) := mul_le_mul_of_nonneg_left hA_ge (by positivity)
        _ = 1 := by field_simp
    have hBA : B - A = δ * A := by rw [hB_eq]; dsimp [δ]; ring
    linarith
  exact hdiff.trans hcard_ge

/-! ### 1. Post-Lemma 2.2 $\beta > 1$ Alternating Fuzzy-Number Sequence -/

/-- Alternating triangular fuzzy-number sequence from `arXiv:1509.04529v1` (lines 272–294):
`triangular 0 1 2` on even indices `k = 2r` and `triangular 3 4 5` on odd indices. -/
noncomputable def altOddEvenSeq (k : ℕ) : FuzzyNumber :=
  if Even k then triangular 0 1 2 (by norm_num) (by norm_num)
  else triangular 3 4 5 (by norm_num) (by norm_num)

private lemma altOddEvenSeq_eq_even {k : ℕ} (hk : Even k) :
    altOddEvenSeq k = triangular 0 1 2 (by norm_num) (by norm_num) :=
  ite_eq_left hk

private lemma altOddEvenSeq_eq_odd {k : ℕ} (hk : ¬ Even k) :
    altOddEvenSeq k = triangular 3 4 5 (by norm_num) (by norm_num) :=
  ite_eq_right hk

/-- Even-index $\alpha$-level set of `altOddEvenSeq`: `[α, 2 - α]` for `α ∈ [0, 1]`. -/
theorem altOddEvenSeq_levelSet_even {k : ℕ} (hk : Even k) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (altOddEvenSeq k).levelSet α = Set.Icc α (2 - α) := by
  rw [altOddEvenSeq_eq_even hk, levelSet_triangular _ _ _ _ _ hα]
  congr 1 <;> ring

/-- Odd-index $\alpha$-level set of `altOddEvenSeq`: `[3 + α, 5 - α]` for `α ∈ [0, 1]`. -/
theorem altOddEvenSeq_levelSet_odd {k : ℕ} (hk : ¬ Even k) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (altOddEvenSeq k).levelSet α = Set.Icc (3 + α) (5 - α) := by
  rw [altOddEvenSeq_eq_odd hk, levelSet_triangular _ _ _ _ _ hα]
  congr 1 <;> ring

private lemma iterSeqDiff_altOddEvenSeq_bounds (m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k : ℕ,
      (Even k →
        (Function.iterSeqDiff m altOddEvenSeq k).lower α =
            (2 : ℝ) ^ m * α - (2 : ℝ) ^ (m - 1) * 5 ∧
          (Function.iterSeqDiff m altOddEvenSeq k).upper α =
            -((2 : ℝ) ^ m * α) - (2 : ℝ) ^ (m - 1)) ∧
      (¬ Even k →
        (Function.iterSeqDiff m altOddEvenSeq k).lower α =
            (2 : ℝ) ^ m * α + (2 : ℝ) ^ (m - 1) ∧
          (Function.iterSeqDiff m altOddEvenSeq k).upper α =
            -((2 : ℝ) ^ m * α) + (2 : ℝ) ^ (m - 1) * 5) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k
    constructor
    · intro hk
      have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [Function.iterSeqDiff_one, Function.seqDiff_apply, pow_one, Nat.sub_self, pow_zero,
        one_mul, lower_sub _ _ hα, upper_sub _ _ hα,
        altOddEvenSeq_eq_even hk, altOddEvenSeq_eq_odd hk1,
        lower_triangular _ _ _ _ _ hα, upper_triangular _ _ _ _ _ hα]
      constructor <;> ring
    · intro hk
      have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [Function.iterSeqDiff_one, Function.seqDiff_apply, pow_one, Nat.sub_self, pow_zero,
        one_mul, lower_sub _ _ hα, upper_sub _ _ hα,
        altOddEvenSeq_eq_odd hk, altOddEvenSeq_eq_even hk1,
        lower_triangular _ _ _ _ _ hα, upper_triangular _ _ _ _ _ hα]
      constructor <;> ring
  | succ m hm ih =>
    intro k
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
    have hpow1 : (2 : ℝ) ^ (m + 1 - 1) = 2 * (2 : ℝ) ^ (m - 1) := by
      have : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [this, pow_succ']
    constructor
    · intro hk
      have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have h0 := (ih k).1 hk
      have h1 := (ih (k + 1)).2 hk1
      simp only [Function.iterSeqDiff_succ, Function.seqDiff_apply,
        lower_sub _ _ hα, upper_sub _ _ hα, h0.1, h0.2, h1.1, h1.2, hpow, hpow1]
      constructor <;> ring
    · intro hk
      have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have h0 := (ih k).2 hk
      have h1 := (ih (k + 1)).1 hk1
      simp only [Function.iterSeqDiff_succ, Function.seqDiff_apply,
        lower_sub _ _ hα, upper_sub _ _ hα, h0.1, h0.2, h1.1, h1.2, hpow, hpow1]
      constructor <;> ring

/-- Even-index $\alpha$-level set of `Δ^m altOddEvenSeq` for `m ≥ 1` (`arXiv:1509.04529v1`,
line 310). -/
theorem iterSeqDiff_altOddEvenSeq_levelSet_even {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : Even k)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (Function.iterSeqDiff m altOddEvenSeq k).levelSet α =
      Set.Icc ((2 : ℝ) ^ m * α - (2 : ℝ) ^ (m - 1) * 5)
        (-((2 : ℝ) ^ m * α) - (2 : ℝ) ^ (m - 1)) := by
  have hb := (iterSeqDiff_altOddEvenSeq_bounds m hm hα k).1 hk
  rw [levelSet_eq_Icc _ hα.2, hb.1, hb.2]

/-- Odd-index $\alpha$-level set of `Δ^m altOddEvenSeq` for `m ≥ 1` (`arXiv:1509.04529v1`,
lines 312–313). -/
theorem iterSeqDiff_altOddEvenSeq_levelSet_odd {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : ¬ Even k)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (Function.iterSeqDiff m altOddEvenSeq k).levelSet α =
      Set.Icc ((2 : ℝ) ^ m * α + (2 : ℝ) ^ (m - 1))
        (-((2 : ℝ) ^ m * α) + (2 : ℝ) ^ (m - 1) * 5) := by
  have hb := (iterSeqDiff_altOddEvenSeq_bounds m hm hα k).2 hk
  rw [levelSet_eq_Icc _ hα.2, hb.1, hb.2]

private lemma iterSeqDiff_altOddEvenSeq_periodic (m k : ℕ) :
    Function.iterSeqDiff m altOddEvenSeq k =
      if Even k then Function.iterSeqDiff m altOddEvenSeq 0
      else Function.iterSeqDiff m altOddEvenSeq 1 := by
  induction m generalizing k with
  | zero =>
    simp only [Function.iterSeqDiff_zero, altOddEvenSeq, Even.zero, ↓reduceIte,
      Nat.not_even_one]
  | succ m ih =>
    simp only [Function.iterSeqDiff_succ, Function.seqDiff_apply]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [ite_eq_left hk, ih k, ih (k + 1), ite_eq_left hk, ite_eq_right hk1,
        ih 1, ite_eq_right Nat.not_even_one]
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [ite_eq_right hk, ih k, ih (k + 1), ite_eq_right hk, ite_eq_left hk1,
        ih (1 + 1), ite_eq_left (by decide : Even (1 + 1))]

/-- For every `m : ℕ`, the even-index and odd-index values of `Δ^m altOddEvenSeq` are distinct. -/
theorem iterSeqDiff_altOddEvenSeq_zero_ne_one (m : ℕ) :
    Function.iterSeqDiff m altOddEvenSeq 0 ≠ Function.iterSeqDiff m altOddEvenSeq 1 := by
  intro heq
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := congr_arg (fun X : FuzzyNumber ↦ X.lower 1) heq
    dsimp only [Function.iterSeqDiff_zero] at h0
    rw [altOddEvenSeq_eq_even Even.zero, altOddEvenSeq_eq_odd Nat.not_even_one,
      lower_triangular _ _ _ _ _ ⟨zero_le_one, le_rfl⟩,
      lower_triangular _ _ _ _ _ ⟨zero_le_one, le_rfl⟩] at h0
    norm_num at h0
  · have h0 := congr_arg (fun X : FuzzyNumber ↦ X.lower 0) heq
    have hb0 := (iterSeqDiff_altOddEvenSeq_bounds m hm ⟨le_rfl, zero_le_one⟩ 0).1 Even.zero
    have hb1 :=
      (iterSeqDiff_altOddEvenSeq_bounds m hm ⟨le_rfl, zero_le_one⟩ 1).2 Nat.not_even_one
    rw [hb0.1, hb1.1] at h0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    linarith

/-- Post-Lemma 2.2 non-uniqueness theorem: for any lacunary sequence `θ`, any `β > 1`, and any
`m : ℕ`, `altOddEvenSeq` is `S_θ^β(F, Δ^m)`-convergent simultaneously to two distinct limits. -/
theorem altOddEvenSeq_isLacunaryStatDiffConvergentTo_both (θ : LacunaryIndexSeq) {β : ℝ}
    (hβ : 1 < β) (m : ℕ) :
    IsLacunaryStatDiffConvergentTo θ β m altOddEvenSeq
        (Function.iterSeqDiff m altOddEvenSeq 0) ∧
      IsLacunaryStatDiffConvergentTo θ β m altOddEvenSeq
        (Function.iterSeqDiff m altOddEvenSeq 1) := by
  have heq : Function.iterSeqDiff m altOddEvenSeq =
      fun k ↦ if Even k then Function.iterSeqDiff m altOddEvenSeq 0
        else Function.iterSeqDiff m altOddEvenSeq 1 :=
    funext (iterSeqDiff_altOddEvenSeq_periodic m)
  rw [isLacunaryStatDiffConvergentTo_iff, isLacunaryStatDiffConvergentTo_iff, heq]
  exact Filter.isLacunaryStatConvergentTo_alternating θ hβ
    (Function.iterSeqDiff m altOddEvenSeq 0) (Function.iterSeqDiff m altOddEvenSeq 1)

/-! ### 2. Theorem 2.5 Cube-Index Triangular Fuzzy Witness -/

/-- Cube-index triangular fuzzy sequence from `Theorem 2.5` (`arXiv:1509.04529v1`, lines 426–443).
-/
noncomputable def cubeWitnessSeq (k : ℕ) : FuzzyNumber := by
  classical
  exact if ∃ n : ℕ, k = n ^ 3 then
    triangular ((k : ℝ) - 1 / 2) (k : ℝ) ((k : ℝ) + 1 / 2) (by linarith) (by linarith)
  else
    triangular (1 / 2) 1 (3 / 2) (by norm_num) (by norm_num)

private lemma cubeWitnessSeq_of_not_cube {k : ℕ} (hk : ¬ ∃ n : ℕ, k = n ^ 3) :
    cubeWitnessSeq k = triangular (1 / 2) 1 (3 / 2) (by norm_num) (by norm_num) := by
  classical
  dsimp only [cubeWitnessSeq]
  exact ite_eq_right hk

private lemma cubeWitnessSeq_of_cube (n : ℕ) :
    cubeWitnessSeq (n ^ 3) =
      triangular (((n ^ 3 : ℕ) : ℝ) - 1 / 2) ((n ^ 3 : ℕ) : ℝ)
        (((n ^ 3 : ℕ) : ℝ) + 1 / 2) (by linarith) (by linarith) := by
  classical
  dsimp only [cubeWitnessSeq]
  exact ite_eq_left ⟨n, rfl⟩

/-- Limit fuzzy number `X₀` of `Δ^m cubeWitnessSeq` in `Theorem 2.5`. -/
noncomputable def cubeWitnessLimit (m : ℕ) : FuzzyNumber :=
  Function.iterSeqDiff m
    (fun _ ↦ triangular (1 / 2) 1 (3 / 2) (by norm_num) (by norm_num)) 0

/-- Exact $\alpha$-level set of `cubeWitnessLimit m` for `m ≥ 1`:
`[2^{m-1}(α - 1), 2^{m-1}(1 - α)]` (`arXiv:1509.04529v1`, line 447). -/
theorem cubeWitnessLimit_levelSet {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (cubeWitnessLimit m).levelSet α =
      Set.Icc ((2 : ℝ) ^ (m - 1) * (α - 1)) ((2 : ℝ) ^ (m - 1) * (1 - α)) := by
  let base := triangular (1 / 2) 1 (3 / 2) (by norm_num) (by norm_num)
  have hb := iterSeqDiff_const_bounds base m hm hα
  rw [levelSet_eq_Icc _ hα.2]
  dsimp only [cubeWitnessLimit]
  rw [hb.1, hb.2]
  dsimp only [base]
  rw [lower_triangular _ _ _ _ _ hα, upper_triangular _ _ _ _ _ hα]
  congr 1 <;> ring

/-- For `θ = (2^r)`, `m ≥ 1`, and `1/3 < γ ≤ 1`, `cubeWitnessSeq` converges in
`S_{2^r}^γ(F, Δ^m)` to `cubeWitnessLimit m`. -/
theorem cubeWitnessSeq_isLacunaryStatDiffConvergentTo {m : ℕ} (_hm : 1 ≤ m) {γ : ℝ}
    (hγ : (1 : ℝ) / 3 < γ) :
    IsLacunaryStatDiffConvergentTo LacunaryIndexSeq.dyadic γ m cubeWitnessSeq
      (cubeWitnessLimit m) := by
  classical
  rw [isLacunaryStatDiffConvergentTo_iff, Filter.isLacunaryStatConvergentTo_iff]
  intro ε hε
  have hγ' : (1 : ℝ) / ((3 : ℕ) : ℝ) < γ := by norm_num; linarith
  have hlim := tendsto_dyadic_rpow_count_div_zero 3 m (by norm_num) hγ'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun r _ ↦ ?_)
  have hsub :
      (LacunaryIndexSeq.dyadic.block r).filter
          (· ∈ {k : ℕ | ε ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k)
            (cubeWitnessLimit m)}) ⊆
        (LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3) := by
    intro k hk
    obtain ⟨hkblk, hkε⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkblk, ?_⟩
    by_contra hnot
    have heq : Function.iterSeqDiff m cubeWitnessSeq k = cubeWitnessLimit m :=
      iterSeqDiff_eq_const_of_forall_add_le fun j hjm ↦
        cubeWitnessSeq_of_not_cube fun hex ↦ hnot ⟨j, hjm, hex⟩
    rw [Set.mem_ofPred_eq, heq, dist_self] at hkε
    linarith
  have hcard :
      Filter.lacunaryCount LacunaryIndexSeq.dyadic
        {k : ℕ | ε ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k) (cubeWitnessLimit m)} r ≤
      ((LacunaryIndexSeq.dyadic.block r).filter
        (fun k ↦ ∃ j : ℕ, j ≤ m ∧ ∃ n : ℕ, k + j = n ^ 3)).card := by
    rw [Filter.lacunaryCount_eq_card_filter]
    convert Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For `θ = (2^r)`, `m ≥ 1`, and `0 < β ≤ 1/3`, `cubeWitnessSeq` does NOT belong to
`S_{2^r}^β(F, Δ^m)`. -/
theorem cubeWitnessSeq_not_mem_lacunaryStatDiffSpace {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ (1 : ℝ) / 3) :
    cubeWitnessSeq ∉ lacunaryStatDiffSpace LacunaryIndexSeq.dyadic β m := by
  classical
  rintro ⟨X₀, hX₀⟩
  have h1_X₀ : IsLacunaryStatDiffConvergentTo LacunaryIndexSeq.dyadic 1 m cubeWitnessSeq X₀ :=
    hX₀.mono_order hβ0 (hβ1.trans (by norm_num))
  have h1_lim : IsLacunaryStatDiffConvergentTo LacunaryIndexSeq.dyadic 1 m cubeWitnessSeq
      (cubeWitnessLimit m) :=
    cubeWitnessSeq_isLacunaryStatDiffConvergentTo hm (by norm_num)
  have hX₀_eq : X₀ = cubeWitnessLimit m := h1_X₀.unique zero_lt_one le_rfl h1_lim
  rw [hX₀_eq] at hX₀
  have hlim0 := (isLacunaryStatDiffConvergentTo_iff.mp hX₀) 1 zero_lt_one
  obtain ⟨c, hc, hcount⟩ := card_rpow_in_dyadic_block_lower 3 m (by norm_num)
  have hpos_lim :
      ∀ᶠ r in atTop,
        c ≤
          (Filter.lacunaryCount LacunaryIndexSeq.dyadic
            {k : ℕ | (1 : ℝ) ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k)
              (cubeWitnessLimit m)} r : ℝ) /
            (LacunaryIndexSeq.dyadic.blockLen r : ℝ) ^ β := by
    filter_upwards [eventually_ge_atTop 2, hcount] with r hr hcnt
    have hsub :
        (LacunaryIndexSeq.dyadic.block r).filter
            (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ 3 ∧
              ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ 3 = k + j) ⊆
          (LacunaryIndexSeq.dyadic.block r).filter
            (· ∈ {k : ℕ | (1 : ℝ) ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k)
              (cubeWitnessLimit m)}) := by
      intro k hk
      obtain ⟨hkblk, n, hnm1, rfl, hnoq⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hkblk, ?_⟩
      rw [Set.mem_ofPred_eq]
      have htail : ∀ j : ℕ, 1 ≤ j → j ≤ m →
          cubeWitnessSeq (n ^ 3 + j) =
            triangular (1 / 2) 1 (3 / 2) (by norm_num) (by norm_num) :=
        fun j hj1 hjm ↦ cubeWitnessSeq_of_not_cube fun ⟨q, hqeq⟩ ↦ hnoq j hj1 hjm ⟨q, hqeq.symm⟩
      rw [cubeWitnessLimit, dist_iterSeqDiff_const_of_eq_tail htail, cubeWitnessSeq_of_cube n,
        dist_triangular]
      have hn3 : (2 : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by
        have h2n : 2 ≤ n := by omega
        have h2pow : 2 ≤ n ^ 3 :=
          h2n.trans ((pow_one n).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
        exact_mod_cast h2pow
      have habs : |((n ^ 3 : ℕ) : ℝ) - 1 / 2 - 1 / 2| = ((n ^ 3 : ℕ) : ℝ) - 1 := by
        rw [abs_of_nonneg (by linarith)]
        ring
      calc (1 : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) - 1 := by linarith
        _ = |((n ^ 3 : ℕ) : ℝ) - 1 / 2 - 1 / 2| := habs.symm
        _ ≤ max |((n ^ 3 : ℕ) : ℝ) - 1 / 2 - 1 / 2| |((n ^ 3 : ℕ) : ℝ) - 1| := le_max_left _ _
        _ ≤ max (max |((n ^ 3 : ℕ) : ℝ) - 1 / 2 - 1 / 2| |((n ^ 3 : ℕ) : ℝ) - 1|)
              |((n ^ 3 : ℕ) : ℝ) + 1 / 2 - 3 / 2| := le_max_left _ _
    have hcard_le :
        (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ 3 ∧
            ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ 3 = k + j)).card : ℝ) ≤
        (Filter.lacunaryCount LacunaryIndexSeq.dyadic
          {k : ℕ | (1 : ℝ) ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k)
            (cubeWitnessLimit m)} r : ℝ) := by
      rw [Filter.lacunaryCount_eq_card_filter]
      have hnat_le :
          ((LacunaryIndexSeq.dyadic.block r).filter
            (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ 3 ∧
              ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ 3 = k + j)).card ≤
          ((LacunaryIndexSeq.dyadic.block r).filter
            (· ∈ {k : ℕ | (1 : ℝ) ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k)
              (cubeWitnessLimit m)})).card := by
        convert Finset.card_le_card hsub
      exact_mod_cast hnat_le
    have hlen : (LacunaryIndexSeq.dyadic.blockLen r : ℝ) = ((2 ^ (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast LacunaryIndexSeq.blockLen_dyadic_of_two_le hr
    have hlen1 : (1 : ℝ) ≤ ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow_le : ((2 ^ (r - 1) : ℕ) : ℝ) ^ β ≤
        ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hlen1 hβ1
    have hpow_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have hpow3_pos : 0 < ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hcnt' : c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
        (((LacunaryIndexSeq.dyadic.block r).filter
          (fun k ↦ ∃ n : ℕ, m + 1 ≤ n ∧ k = n ^ 3 ∧
            ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ ∃ q : ℕ, q ^ 3 = k + j)).card : ℝ) := by
      convert hcnt using 2
    rw [hlen]
    calc c
        = (c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
            (mul_div_cancel_right₀ c hpow3_pos.ne').symm
      _ ≤ (c * ((2 ^ (r - 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_left
              (mul_nonneg hc.le hpow3_pos.le) hpow_pos hpow_le
      _ ≤ (Filter.lacunaryCount LacunaryIndexSeq.dyadic
            {k : ℕ | (1 : ℝ) ≤ dist (Function.iterSeqDiff m cubeWitnessSeq k)
              (cubeWitnessLimit m)} r : ℝ) /
            ((2 ^ (r - 1) : ℕ) : ℝ) ^ β :=
            div_le_div_of_nonneg_right (hcnt'.trans hcard_le) hpow_pos.le
  have hle0 : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 hpos_lim
  linarith

end Papers.arxiv_1509_04529
