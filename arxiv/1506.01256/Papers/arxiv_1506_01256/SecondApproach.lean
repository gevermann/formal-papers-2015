module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Ndoundam, Stephane Gael Raymond
   Ekodeck, "PDF Steganography based on Chinese Remainder Theorem", arXiv:1506.01256,
   https://arxiv.org/abs/1506.01256. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Papers.arxiv_1506_01256.ChebyshevWindow
public import Papers.arxiv_1506_01256.ChineseRemainder
public import Papers.arxiv_1506_01256.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.PrimeCounting.Asymptotics

/-!
# Second Approach: Prime-Window CRT Embedding, Theorem 3, Prime Asymptotics, and Corollary 1

Formalization of **Section 6.2 (`main.tex:315-537`)** of `arXiv:1506.01256`:

* **Hiding and recovery methods (`main.tex:316-451`)**:
  * Given secret key `m`, extract the primes `2m ≤ p₁ < p₂ < ⋯ < p_t ≤ 3m` (`primesInWindow m`),
    set `prod = ∏ i, p_i` (`secondProd m`), `k = ⌊log₂ prod⌋` (`secondBlockLen m`), and
    `h = t * p_t` (`secondH m`).
  * For each block `i`, map remainders `r[j, i] = dec[i] mod p_j` to pairwise distinct positions
    `(i - 1) * h + (j - 1) + t * r[j, i]` inside `[i * h, (i + 1) * h)`, sort, and embed via
    `embedSingleAndEnd` (`secondApproachHide`).
  * Lossless recovery (`secondApproachRecover_hide`) recovers all sorted positions, extracts
    each `(j, r[j, i])` by `(pos - l) mod t` and `(pos - l) / t`, reconstructs `dec[i]` via
    Garner's algorithm (`garner`), and merges blocks into `s`.
* **Theorem 3 (`main.tex:462-473`)**: `a0Count (secondApproachHide s m f)` equals `t + 1` if
  `|s| ≤ k` and `t * n + 1` if `|s| > k` (`theorem3_second_approach_count`).
* **Prime Number Theorem & Equation `(2)` (`E:mm8`, `main.tex:476-494`)**: direct recall of
  Mathlib's PNT (`prime_number_theorem`) and proof of
  `t(m) ~ 3m / log(3m) - 2m / log(2m)` (`secondT_isEquivalent`) via
  `TauCeti.tendsto_primeCounting_mul_sub_mul_div`.
* **Equation `(3)` (`E:mm9`, `main.tex:522-524`)**:
  * Unconditional lower bound `(2 / 10) * m ≤ k(m)` for all `m ≥ e^5`
    (`secondBlockLen_ge_of_exp_five`) and upper bound `k(m) ≤ (17 / (10 * log 2)) * m` from
    `theta_three_sub_two_bounds`, reflecting the base-2 logarithm factor `1 / log 2`.
  * Asymptotic limit `k(m) / m → 1 / log 2 ≈ 1.4427` (`tendsto_secondBlockLen_div`) and
    eventually `(2 / 10) * m ≤ k(m) ≤ (17 / 10) * m` (`eventually_secondBlockLen_bounds`).
* **Corollary 1 (`main.tex:527-536`)** — counterexample and sharp repair:
  * The literal first-branch condition `|s| ≤ (17 / 10) * m` is too loose: for
    `|s(m)| = ⌊(16 / 10) * m⌋₊ ≤ (17 / 10) * m`, `k(m) < |s(m)| ≤ 2 * k(m)` eventually, so
    `n(m) = 2` and `N(m) / (3m / log(3m) - 2m / log(2m) + 1) → 2 ≠ 1`
    (`corollary1_first_branch_counterexample`).
  * Repaired Corollary 1 holds unconditionally for `|s(m)| ≤ k(m)` (in particular for
    `|s(m)| ≤ (2 / 10) * m` or any fixed nonempty `s`, `corollary1_repaired_small`), for
    `(17 / 10) * m < |s(m)|` (`corollary1_repaired_large`), and uniformly for all nonempty
    sequences (`corollary1_unified`).

## Main results

* `Papers.arxiv_1506_01256.theorem3_second_approach_count`: Theorem 3 (`main.tex:462-473`).
* `Papers.arxiv_1506_01256.secondApproachRecover_hide`: lossless recovery for Second Approach.
* `Papers.arxiv_1506_01256.secondT_isEquivalent`: Equation `(2)` (`E:mm8`, `main.tex:493`).
* `Papers.arxiv_1506_01256.secondBlockLen_ge_of_exp_five`,
  `Papers.arxiv_1506_01256.eventually_secondBlockLen_bounds`: Equation `(3)` (`E:mm9`).
* `Papers.arxiv_1506_01256.corollary1_first_branch_counterexample`,
  `Papers.arxiv_1506_01256.corollary1_repaired_small`,
  `Papers.arxiv_1506_01256.corollary1_repaired_large`,
  `Papers.arxiv_1506_01256.corollary1_unified`: Corollary 1 (`main.tex:527-536`).
-/

public section

namespace Papers.arxiv_1506_01256

open Cslib.BitString Filter Asymptotics Finset Real
open scoped Topology

/-! ### Prime window `[2m, 3m]`, product, and block length `k` -/

/-- Sorted list of all prime numbers `p` satisfying `2 * m ≤ p ≤ 3 * m` (`main.tex:323`). -/
@[expose] def primesInWindow (m : ℕ) : List ℕ :=
  (List.range (3 * m + 1)).filter fun p ↦ decide (2 * m ≤ p ∧ Nat.Prime p)

/-- Number `t` of primes in `[2 * m, 3 * m]` (`main.tex:325`). -/
@[expose] def secondT (m : ℕ) : ℕ :=
  (primesInWindow m).length

/-- Product `prod = ∏_{i=1}^t p_i` of all primes in `[2 * m, 3 * m]` (`main.tex:331`). -/
@[expose] def secondProd (m : ℕ) : ℕ :=
  (primesInWindow m).prod

/-- Block bit-length `k = ⌊log₂(prod)⌋ = Nat.log 2 (secondProd m)` (`main.tex:329`). -/
@[expose] def secondBlockLen (m : ℕ) : ℕ :=
  Nat.log 2 (secondProd m)

/-- Largest prime `p_t` in `[2 * m, 3 * m]` (or `0` if none). -/
@[expose] def secondMaxPrime (m : ℕ) : ℕ :=
  (primesInWindow m).getLast?.getD 0

/-- Block stride in the cover PDF file: `h = t * p_t` (`main.tex:351, 385`). -/
@[expose] def secondH (m : ℕ) : ℕ :=
  secondT m * secondMaxPrime m

/-- Membership characterization of `primesInWindow m`. -/
theorem mem_primesInWindow_iff {m p : ℕ} :
    p ∈ primesInWindow m ↔ Nat.Prime p ∧ 2 * m ≤ p ∧ p ≤ 3 * m := by
  simp only [primesInWindow, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hge, hpr⟩; exact ⟨hpr, hge, by omega⟩
  · rintro ⟨hpr, hge, hle⟩; exact ⟨by omega, hge, hpr⟩

/-- `primesInWindow m` is strictly increasing. -/
theorem primesInWindow_pairwise_lt (m : ℕ) : (primesInWindow m).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- `primesInWindow m` has no duplicate entries. -/
theorem primesInWindow_nodup (m : ℕ) : (primesInWindow m).Nodup :=
  (primesInWindow_pairwise_lt m).imp ne_of_lt

/-- Every element of `primesInWindow m` is prime and strictly positive. -/
theorem primesInWindow_pos (m : ℕ) : ∀ p ∈ primesInWindow m, 0 < p := fun _ hp ↦
  (mem_primesInWindow_iff.mp hp).1.pos

/-- Distinct primes in `primesInWindow m` are pairwise coprime. -/
theorem primesInWindow_pairwise_coprime (m : ℕ) : (primesInWindow m).Pairwise Nat.Coprime := by
  have hlt := primesInWindow_pairwise_lt m
  refine hlt.imp_of_mem fun {p q} hp hq hpq ↦ ?_
  exact ((Nat.coprime_primes (mem_primesInWindow_iff.mp hp).1
    (mem_primesInWindow_iff.mp hq).1).mpr (ne_of_lt hpq))

/-- Every prime in `primesInWindow m` is at most `secondMaxPrime m`. -/
theorem le_secondMaxPrime_of_mem {m p : ℕ} (hp : p ∈ primesInWindow m) :
    p ≤ secondMaxPrime m := by
  have hne : primesInWindow m ≠ [] := List.ne_nil_of_mem hp
  have hlast : secondMaxPrime m = (primesInWindow m).getLast hne := by
    rw [secondMaxPrime, List.getLast?_eq_some_getLast hne, Option.getD_some]
  rw [hlast]
  have hpair := primesInWindow_pairwise_lt m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hlast_eq : (primesInWindow m).getLast hne =
      (primesInWindow m)[(primesInWindow m).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
        Nat.one_pos) :=
    List.getLast_eq_getElem hne
  rw [hlast_eq]
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt_idx | heq_idx
  · exact le_of_lt ((List.pairwise_iff_getElem.mp hpair) i _ hi _ hlt_idx)
  · simp [heq_idx]

/-- `secondProd m` is strictly positive for all `m`. -/
theorem secondProd_pos (m : ℕ) : 0 < secondProd m := by
  rw [secondProd]
  exact List.prod_pos (primesInWindow_pos m)

/-- CRT capacity bound: `2 ^ secondBlockLen m ≤ secondProd m` (`main.tex:329`). -/
theorem two_pow_secondBlockLen_le_secondProd (m : ℕ) :
    2 ^ secondBlockLen m ≤ secondProd m :=
  Nat.pow_log_le_self 2 (Nat.ne_of_gt (secondProd_pos m))

/-- Equivalence between `Nat.log 2 (secondProd m)` and `⌊log₂ (secondProd m)⌋₊` (`main.tex:329`). -/
theorem secondBlockLen_eq_floor_logb (m : ℕ) :
    secondBlockLen m = ⌊Real.logb 2 (secondProd m : ℝ)⌋₊ := by
  have hpos : 0 < secondProd m := secondProd_pos m
  have hge1 : (1 : ℝ) ≤ (secondProd m : ℝ) := by exact_mod_cast hpos
  have hnonneg : 0 ≤ Real.logb 2 (secondProd m : ℝ) :=
    Real.logb_nonneg (by norm_num) hge1
  symm
  rw [Nat.floor_eq_iff hnonneg]
  have hlo : 2 ^ secondBlockLen m ≤ secondProd m := two_pow_secondBlockLen_le_secondProd m
  have hhi : secondProd m < 2 ^ (secondBlockLen m + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (secondProd m)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, le_div_iff₀ hlog2_pos, div_lt_iff₀ hlog2_pos]
  constructor
  · have hcast : ((2 : ℝ) ^ secondBlockLen m) ≤ (secondProd m : ℝ) := by exact_mod_cast hlo
    have hlog := Real.log_le_log (by positivity) hcast
    rwa [Real.log_pow] at hlog
  · have hcast : (secondProd m : ℝ) < (2 : ℝ) ^ (secondBlockLen m + 1) := by exact_mod_cast hhi
    have hlog := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow] at hlog
    push_cast at hlog
    exact hlog

/-- For `m ≥ 2`, `2 * m` is composite, so `(primesInWindow m).toFinset` equals
`Nat.primesLE (3 * m) \ Nat.primesLE (2 * m)`. -/
theorem primesInWindow_toFinset_eq_sdiff {m : ℕ} (hm : 2 ≤ m) :
    (primesInWindow m).toFinset = Nat.primesLE (3 * m) \ Nat.primesLE (2 * m) := by
  ext p
  simp only [List.mem_toFinset, mem_primesInWindow_iff, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hpr, hge, hle⟩
    refine ⟨⟨hle, hpr⟩, fun h ↦ ?_⟩
    have hpeq : p = 2 * m := by omega
    subst hpeq
    have h2 : 2 ∣ 2 * m := dvd_mul_right 2 m
    rcases (Nat.dvd_prime hpr).mp h2 with h1 | h2m
    · omega
    · omega
  · rintro ⟨⟨hle, hpr⟩, hnot⟩
    have hgt : 2 * m < p := by
      by_contra hle2; exact hnot ⟨by omega, hpr⟩
    exact ⟨hpr, by omega, hle⟩

/-- For `m ≥ 2`, `t = π(3m) - π(2m)` (`main.tex:478`). -/
theorem secondT_eq_primeCounting_sub {m : ℕ} (hm : 2 ≤ m) :
    secondT m = Nat.primeCounting (3 * m) - Nat.primeCounting (2 * m) := by
  have hsub : Nat.primesLE (2 * m) ⊆ Nat.primesLE (3 * m) := Nat.primesLE_mono (by omega)
  calc
    secondT m = (primesInWindow m).toFinset.card :=
      (List.toFinset_card_of_nodup (primesInWindow_nodup m)).symm
    _ = (Nat.primesLE (3 * m) \ Nat.primesLE (2 * m)).card := by
      rw [primesInWindow_toFinset_eq_sdiff hm]
    _ = (Nat.primesLE (3 * m)).card - (Nat.primesLE (2 * m)).card :=
      Finset.card_sdiff_of_subset hsub
    _ = Nat.primeCounting (3 * m) - Nat.primeCounting (2 * m) := by
      rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- For `m ≥ 2`, `Real.log (secondProd m) = Chebyshev.theta (3 * m) - Chebyshev.theta (2 * m)`. -/
theorem log_secondProd_eq_theta_sub {m : ℕ} (hm : 2 ≤ m) :
    Real.log (secondProd m : ℝ) =
      Chebyshev.theta (3 * (m : ℝ)) - Chebyshev.theta (2 * (m : ℝ)) := by
  have hsub : Nat.primesLE (2 * m) ⊆ Nat.primesLE (3 * m) := Nat.primesLE_mono (by omega)
  have hprod_fin :
      (secondProd m : ℝ) = ∏ p ∈ (primesInWindow m).toFinset, (p : ℝ) := by
    rw [secondProd, List.prod_toFinset _ (primesInWindow_nodup m)]
    exact Nat.cast_list_prod (primesInWindow m)
  rw [hprod_fin, Real.log_prod (fun p hp ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (primesInWindow_pos m p (List.mem_toFinset.mp hp)))),
    primesInWindow_toFinset_eq_sdiff hm, Finset.sum_sdiff_eq_sub hsub]
  have h3 : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
  have h2 : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [← h3, ← h2, Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]

/-! ### Section 6.2.1–6.2.2: Hiding, Recovery, and Theorem 3 (`main.tex:316-474`) -/

/-- Unsorted positions computed for block `i` with decimal value `d` (`main.tex:355`). -/
@[expose] def secondBlockRawPositions (m i d : ℕ) : List ℕ :=
  let ps := primesInWindow m
  let t := ps.length
  let h := secondH m
  (List.range t).map fun j ↦ i * h + j + t * (d % ps.getD j 1)

/-- Sorted positions for block `i` (`main.tex:362`). -/
@[expose] def secondBlockSortedPositions (m i d : ℕ) : List ℕ :=
  (secondBlockRawPositions m i d).mergeSort (· ≤ ·)

/-- Globally sorted positions across all `n = ⌈|s| / k⌉` blocks (`main.tex:348-362`). -/
@[expose] def secondSortedPositions (s : List Bool) (m : ℕ) : List ℕ :=
  let k := secondBlockLen m
  let n := ceilDiv s.length k
  let blks := splitBlocks n k s
  (List.range n).flatMap fun i ↦
    secondBlockSortedPositions m i (binaryValue (blks.getD i []))

/-- **Second Approach hiding method** (`main.tex:316-365`): embeds single `A0`s at the first
`n * t - 1` sorted positions and a double-`A0` stop marker at the last sorted position. -/
@[expose] def secondApproachHide (s : List Bool) (m : ℕ) (f : List PdfChar) : List PdfChar :=
  embedSingleAndEnd f (secondSortedPositions s m)

private theorem secondBlockRawPositions_bounds (m i d : ℕ) :
    (secondBlockRawPositions m i d).Nodup ∧
    ∀ p ∈ secondBlockRawPositions m i d, i * secondH m ≤ p ∧ p < (i + 1) * secondH m := by
  have ht_eq : (primesInWindow m).length = secondT m := rfl
  constructor
  · rw [secondBlockRawPositions, List.nodup_map_iff_inj_on List.nodup_range]
    intro j₁ hj₁ j₂ hj₂ heq
    have hlt1 : j₁ < (primesInWindow m).length := List.mem_range.mp hj₁
    have hlt2 : j₂ < (primesInWindow m).length := List.mem_range.mp hj₂
    have hsub :
        j₁ + (primesInWindow m).length * (d % (primesInWindow m).getD j₁ 1) =
          j₂ + (primesInWindow m).length * (d % (primesInWindow m).getD j₂ 1) := by omega
    have hmod := congrArg (· % (primesInWindow m).length) hsub
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod
  · intro p hp
    rw [secondBlockRawPositions, List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hj_lt : j < (primesInWindow m).length := List.mem_range.mp hj
    have hpj_mem : (primesInWindow m)[j] ∈ primesInWindow m := List.getElem_mem hj_lt
    have hget : (primesInWindow m).getD j 1 = (primesInWindow m)[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    rw [hget]
    have hrem_lt : d % (primesInWindow m)[j] < (primesInWindow m)[j] :=
      Nat.mod_lt d (primesInWindow_pos m _ hpj_mem)
    have hle_max : (primesInWindow m)[j] ≤ secondMaxPrime m :=
      le_secondMaxPrime_of_mem hpj_mem
    have hmul : (i + 1) * secondH m = i * secondH m + secondT m * secondMaxPrime m := by
      rw [secondH]; ring
    have hrem_le : d % (primesInWindow m)[j] + 1 ≤ secondMaxPrime m := by omega
    have hprod_le :
        secondT m * (d % (primesInWindow m)[j] + 1) ≤ secondT m * secondMaxPrime m :=
      Nat.mul_le_mul_left (secondT m) hrem_le
    rw [ht_eq] at hj_lt ⊢
    constructor
    · omega
    · rw [hmul]
      have : j + secondT m * (d % (primesInWindow m)[j]) <
          secondT m * (d % (primesInWindow m)[j] + 1) := by
        rw [Nat.mul_add_one]; omega
      omega

private theorem pairwise_lt_of_mergeSort_nodup {l : List ℕ} (hnodup : l.Nodup) :
    (l.mergeSort (· ≤ ·)).Pairwise (· < ·) := by
  have hsorted : (l.mergeSort (· ≤ ·)).Pairwise (fun a b ↦ decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
      (fun a b c h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a b)
      l
  have hle : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    hsorted.imp fun h ↦ of_decide_eq_true h
  have hnd : (l.mergeSort (· ≤ ·)).Nodup := (List.mergeSort_perm l _).nodup_iff.mpr hnodup
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ Nat.lt_of_le_of_ne h1 h2

/-- Length of `secondSortedPositions s m` is `n * t`. -/
theorem length_secondSortedPositions (s : List Bool) (m : ℕ) :
    (secondSortedPositions s m).length = ceilDiv s.length (secondBlockLen m) * secondT m := by
  rw [secondSortedPositions, List.length_flatMap]
  have hmap :
      ((List.range (ceilDiv s.length (secondBlockLen m))).map fun i ↦
        (secondBlockSortedPositions m i
          (binaryValue ((splitBlocks (ceilDiv s.length (secondBlockLen m))
            (secondBlockLen m) s).getD i []))).length) =
        List.replicate (ceilDiv s.length (secondBlockLen m)) (secondT m) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [secondBlockSortedPositions, secondBlockRawPositions, secondT]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- `secondSortedPositions s m` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem secondSortedPositions_pairwise_lt (s : List Bool) (m : ℕ) :
    (secondSortedPositions s m).Pairwise (· < ·) := by
  rw [secondSortedPositions, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact pairwise_lt_of_mergeSort_nodup (secondBlockRawPositions_bounds m i _).1
  · refine List.pairwise_lt_range.imp_of_mem fun {i j} _ _ hij x hx y hy ↦ ?_
    have hx' : x ∈ secondBlockRawPositions m i _ :=
      (List.mergeSort_perm _ _).subset hx
    have hy' : y ∈ secondBlockRawPositions m j _ :=
      (List.mergeSort_perm _ _).subset hy
    have hxi := ((secondBlockRawPositions_bounds m i _).2 x hx').2
    have hyj := ((secondBlockRawPositions_bounds m j _).2 y hy').1
    have hstep : (i + 1) * secondH m ≤ j * secondH m := Nat.mul_le_mul_right _ hij
    omega

/-- Every embedded position in the Second Approach is strictly below `n * h`. -/
theorem secondSortedPositions_lt {s : List Bool} {m p : ℕ}
    (hp : p ∈ secondSortedPositions s m) :
    p < ceilDiv s.length (secondBlockLen m) * secondH m := by
  rw [secondSortedPositions, List.mem_flatMap] at hp
  rcases hp with ⟨i, hi, hp_in⟩
  have hi_lt : i < ceilDiv s.length (secondBlockLen m) := List.mem_range.mp hi
  have hp_raw : p ∈ secondBlockRawPositions m i _ := (List.mergeSort_perm _ _).subset hp_in
  have hpi := ((secondBlockRawPositions_bounds m i _).2 p hp_raw).2
  have hle : (i + 1) * secondH m ≤ ceilDiv s.length (secondBlockLen m) * secondH m :=
    Nat.mul_le_mul_right _ hi_lt
  omega

/-- Closed-form `A0` insertion count function of Theorem 3 (`main.tex:466-470`). -/
@[expose] def secondInsertCount (m sLen : ℕ) : ℕ :=
  if sLen ≤ secondBlockLen m then secondT m + 1
  else secondT m * ceilDiv sLen (secondBlockLen m) + 1

/-- **Theorem 3 (`main.tex:462-473`, Second Approach `A0` insertion count)**:
given a nonempty secret message `s`, secret key `m` with at least one prime in `[2m, 3m]` and
positive block length `k = ⌊log₂ ∏ p_i⌋`, `n = ⌈|s| / k⌉`, and a clean cover `f` with at least
`n * t * p_t` between-character locations, the number `N` of `A0` insertions equals
`t + 1` if `|s| ≤ k`, and `t * n + 1` if `|s| > k`. -/
theorem theorem3_second_approach_count {s : List Bool} {m : ℕ} {f : List PdfChar}
    (hs : 0 < s.length) (ht : 0 < secondT m) (hk : 0 < secondBlockLen m)
    (hf : IsCleanCover f)
    (hcover : ceilDiv s.length (secondBlockLen m) * secondH m ≤ f.length - 1) :
    a0Count (secondApproachHide s m f) = secondInsertCount m s.length := by
  have hne : secondSortedPositions s m ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_secondSortedPositions, List.length_nil] at hlen
    have hn : 0 < ceilDiv s.length (secondBlockLen m) := one_le_ceilDiv hs hk
    have hmul : 0 < ceilDiv s.length (secondBlockLen m) * secondT m := Nat.mul_pos hn ht
    omega
  have hnodup : (secondSortedPositions s m).Nodup :=
    (secondSortedPositions_pairwise_lt s m).imp ne_of_lt
  have hbound : ∀ p ∈ secondSortedPositions s m, p < f.length - 1 := fun p hp ↦
    lt_of_lt_of_le (secondSortedPositions_lt hp) hcover
  rw [secondApproachHide, a0Count_embedSingleAndEnd hf hne hnodup hbound,
    length_secondSortedPositions, secondInsertCount, mul_comm]
  split_ifs with hle
  · rw [ceilDiv_eq_one_of_le hs hle, mul_one]
  · rfl

/-- Recover the `j`-th remainder from a block's `t` sorted positions at offset `l = i * h`
(Step 5 of Second Approach recovery, `main.tex:419-431`). -/
@[expose] def recoverSecondRemainder (l t j : ℕ) (chunk : List ℕ) : ℕ :=
  ((chunk.find? fun p ↦ (p - l) % t == j).getD l - l) / t

/-- Decode `n` consecutive `t`-element position chunks back into `k`-bit blocks using Garner's
algorithm on `primesInWindow m` (Steps 5–7 of Second Approach recovery, `main.tex:419-442`). -/
@[expose] def decodeSecondChunksAux (m : ℕ) : ℕ → ℕ → List ℕ → List (List Bool)
  | 0, _, _ => []
  | count + 1, i, xs =>
    let ps := primesInWindow m
    let t := ps.length
    let l := i * secondH m
    let chunk := xs.take t
    let rs := (List.range t).map fun j ↦ recoverSecondRemainder l t j chunk
    let d := garner ps rs
    binaryWord (secondBlockLen m) d :: decodeSecondChunksAux m count (i + 1) (xs.drop t)

/-- **Second Approach recovery method** (`main.tex:367-450`): scans embedded positions up to the
double-`A0` stop marker, extracts remainders per block, reconstructs each block via Garner's
algorithm on `primesInWindow m`, and merges blocks into `s`. -/
@[expose] def secondApproachRecover (stego : List PdfChar) (m : ℕ) : List Bool :=
  let allPos := scanSingleAndEndPositions stego
  let t := secondT m
  let n := if t = 0 then 0 else allPos.length / t
  mergeBlocks (decodeSecondChunksAux m n 0 allPos)

private theorem recoverSecondRemainder_eq {m i d j : ℕ} (hj : j < secondT m) :
    let ps := primesInWindow m
    recoverSecondRemainder (i * secondH m) (secondT m) j (secondBlockSortedPositions m i d) =
      d % ps.getD j 1 := by
  dsimp only
  set ps := primesInWindow m
  set t := secondT m
  set l := i * secondH m
  set chunk := secondBlockSortedPositions m i d
  set target := l + j + t * (d % ps.getD j 1)
  have htarget_raw : target ∈ secondBlockRawPositions m i d := by
    rw [secondBlockRawPositions, List.mem_map]
    exact ⟨j, List.mem_range.mpr hj, rfl⟩
  have htarget_mem : target ∈ chunk := (List.mergeSort_perm _ _).symm.subset htarget_raw
  have hpred_target : ((target - l) % t == j) = true := by
    have hsub : target - l = j + t * (d % ps.getD j 1) := by omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, beq_self_eq_true]
  have hex : ∃ p, chunk.find? (fun p ↦ (p - l) % t == j) = some p := by
    rcases hfind : chunk.find? (fun p ↦ (p - l) % t == j) with _ | p
    · exfalso
      have hfalse := List.find?_eq_none.mp hfind target htarget_mem
      simp [hpred_target] at hfalse
    · exact ⟨p, rfl⟩
  rcases hex with ⟨p, hp⟩
  have hp_mem : p ∈ chunk := List.mem_of_find?_eq_some hp
  have hp_pred : ((p - l) % t == j) = true := List.find?_some (p := fun x ↦ (x - l) % t == j) hp
  have hp_raw : p ∈ secondBlockRawPositions m i d := (List.mergeSort_perm _ _).subset hp_mem
  rw [secondBlockRawPositions, List.mem_map] at hp_raw
  rcases hp_raw with ⟨j', hj', rfl⟩
  have hj'_lt : j' < t := List.mem_range.mp hj'
  have hsub' : l + j' + t * (d % ps.getD j' 1) - l = j' + t * (d % ps.getD j' 1) := by omega
  change ((l + j' + t * (d % ps.getD j' 1) - l) % t == j) = true at hp_pred
  rw [hsub', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj'_lt, beq_iff_eq] at hp_pred
  subst hp_pred
  rw [recoverSecondRemainder, hp, Option.getD_some]
  change (l + j' + t * (d % ps.getD j' 1) - l) / t = d % ps.getD j' 1
  rw [hsub']
  have ht_pos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le j') hj'_lt
  rw [Nat.add_mul_div_left _ _ ht_pos, Nat.div_eq_of_lt hj'_lt, Nat.zero_add]

private theorem decodeSecondChunksAux_eq (s : List Bool) (m n : ℕ) (ht : 0 < secondT m)
    (blks : List (List Bool)) (hblks : blks = splitBlocks n (secondBlockLen m) s) :
    ∀ (start count : ℕ), start + count = n →
      decodeSecondChunksAux m count start
          (((List.range count).map (start + ·)).flatMap fun i ↦
            secondBlockSortedPositions m i (binaryValue (blks.getD i []))) =
        ((List.range count).map (start + ·)).map fun i ↦ blks.getD i [] := by
  intro start count
  induction count generalizing start with
  | zero => intro _; simp [decodeSecondChunksAux]
  | succ count ih =>
    intro hsum
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_cons]
    simp only [Nat.add_zero]
    have hshift :
        List.map (start + ·) (List.map Nat.succ (List.range count)) =
          List.map (start + 1 + ·) (List.range count) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _; simp only [Function.comp_apply]; omega
    rw [hshift]
    set chunk := secondBlockSortedPositions m start (binaryValue (blks.getD start []))
    have hchunk_len : chunk.length = secondT m := by
      simp [chunk, secondBlockSortedPositions, secondBlockRawPositions, secondT]
    rw [decodeSecondChunksAux]
    have ht_eq : (primesInWindow m).length = chunk.length := hchunk_len.symm
    rw [ht_eq, List.take_left, List.drop_left, hchunk_len]
    have hlt_n : start < n := by omega
    have hblk_len : (blks.getD start []).length = secondBlockLen m :=
      hblks ▸ length_getD_splitBlocks hlt_n
    set d := binaryValue (blks.getD start [])
    have hrs :
        ((List.range (secondT m)).map fun j ↦
            recoverSecondRemainder (start * secondH m) (secondT m) j chunk) =
          (primesInWindow m).map (d % ·) := by
      apply List.ext_getElem
      · simp [secondT]
      · intro j hj _
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]
        rw [recoverSecondRemainder_eq hj]
        simp only [d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        rfl
    have hne_ps : primesInWindow m ≠ [] := List.ne_nil_of_length_pos ht
    have hd_lt_pow : d < 2 ^ secondBlockLen m := hblk_len ▸ binaryValue_lt_two_pow _
    have hd_lt_prod : d < (primesInWindow m).prod :=
      lt_of_lt_of_le hd_lt_pow (two_pow_secondBlockLen_le_secondProd m)
    have hgarner : garner (primesInWindow m) ((primesInWindow m).map (d % ·)) = d :=
      garner_eq_of_lt hne_ps (primesInWindow_pos m) (primesInWindow_pairwise_coprime m) hd_lt_prod
    have hbw : binaryWord (secondBlockLen m) d = blks.getD start [] := by
      apply binaryValue_injective_of_length_eq
      · rw [length_binaryWord hd_lt_pow, hblk_len]
      · rw [binaryValue_binaryWord]
    rw [hrs, hgarner, hbw, ih (start + 1) (by omega)]

/-- **Lossless round-trip recovery for Second Approach (`main.tex:316-450`)**:
for every key `m` with `0 < secondT m` and `0 < secondBlockLen m`, `n ≥ 1`, secret message `s`
with `s.length = n * secondBlockLen m`, and sufficiently long clean cover `f`,
`secondApproachRecover (secondApproachHide s m f) m = s`. -/
theorem secondApproachRecover_hide {s : List Bool} {m n : ℕ} {f : List PdfChar}
    (ht : 0 < secondT m) (hk : 0 < secondBlockLen m) (hn : 0 < n)
    (hs : s.length = n * secondBlockLen m) (hf : IsCleanCover f)
    (hcover : n * secondH m ≤ f.length - 1) :
    secondApproachRecover (secondApproachHide s m f) m = s := by
  have hceil : ceilDiv s.length (secondBlockLen m) = n := by
    rw [hs, ceilDiv_eq_div_of_dvd hk (dvd_mul_left (secondBlockLen m) n),
      Nat.mul_div_cancel n hk]
  have hne : secondSortedPositions s m ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_secondSortedPositions, hceil, List.length_nil] at hlen
    have : 0 < n * secondT m := Nat.mul_pos hn ht
    omega
  have hbound : ∀ p ∈ secondSortedPositions s m, p < f.length - 1 := fun p hp ↦
    lt_of_lt_of_le (secondSortedPositions_lt hp) (hceil ▸ hcover)
  rw [secondApproachRecover, secondApproachHide,
    scanSingleAndEndPositions_embedSingleAndEnd hf hne (secondSortedPositions_pairwise_lt s m)
      hbound]
  rw [length_secondSortedPositions, hceil,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt ht)),
    Nat.mul_div_cancel n ht]
  have hpos_eq :
      secondSortedPositions s m =
        ((List.range n).map (0 + ·)).flatMap fun i ↦
          secondBlockSortedPositions m i
            (binaryValue ((splitBlocks n (secondBlockLen m) s).getD i [])) := by
    rw [secondSortedPositions, hceil]; simp
  rw [hpos_eq, decodeSecondChunksAux_eq s m n ht (splitBlocks n (secondBlockLen m) s) rfl 0 n
    (Nat.zero_add n)]
  have hblks_eq :
      ((List.range n).map (0 + ·)).map
          (fun i ↦ (splitBlocks n (secondBlockLen m) s).getD i []) =
        splitBlocks n (secondBlockLen m) s := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_map, List.length_range] at hi
      have hi' : i < (splitBlocks n (secondBlockLen m) s).length := by simp [hi]
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [hblks_eq, mergeBlocks_splitBlocks hs]

/-! ### Prime Number Theorem, Equation `(2)` (`E:mm8`), Equation `(3)` (`E:mm9`), and Corollary 1 -/

/-- **Prime Number Theorem (`main.tex:481-489`)**: direct recall of Mathlib's
`Nat.isEquivalent_primeCounting`. -/
theorem prime_number_theorem :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x ↦ x / Real.log x :=
  Nat.isEquivalent_primeCounting

/-- The asymptotic prime-window expression `3m / log(3m) - 2m / log(2m)` from `main.tex:493`. -/
@[expose] noncomputable def asympT (m : ℕ) : ℝ :=
  3 * (m : ℝ) / Real.log (3 * (m : ℝ)) - 2 * (m : ℝ) / Real.log (2 * (m : ℝ))

private theorem tendsto_asympT_div :
    Tendsto (fun m : ℕ ↦ asympT m / ((m : ℝ) / Real.log (m : ℝ))) atTop (𝓝 1) := by
  have hcast : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hreal :
      Tendsto (fun x : ℝ ↦ (3 * x / Real.log (3 * x) - 2 * x / Real.log (2 * x)) /
          (x / Real.log x)) atTop (𝓝 1) := by
    have hlog_div : ∀ c : ℝ, 0 < c →
        Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
      intro c hc
      have hinv : Tendsto (fun x : ℝ ↦ Real.log c / Real.log x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.log c / Real.log x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at h1
      have h2 := h1.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
      rw [inv_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
      rw [Real.log_mul hc.ne' hx0.ne']
      field_simp [hlogx]
      ring
    have h3 := (hlog_div 3 (by norm_num)).const_mul 3
    have h2 := (hlog_div 2 (by norm_num)).const_mul 2
    have hsub := h3.sub h2
    have hlim : (3 : ℝ) * 1 - 2 * 1 = 1 := by norm_num
    rw [hlim] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
    field_simp [hx0, hlogx]
  exact hreal.comp hcast

private theorem tendsto_secondT_div :
    Tendsto (fun m : ℕ ↦ (secondT m : ℝ) / ((m : ℝ) / Real.log (m : ℝ))) atTop (𝓝 1) := by
  have htau := TauCeti.tendsto_primeCounting_mul_sub_mul_div (a := 2) (b := 3)
    (by norm_num) (by norm_num)
  rw [show (3 : ℝ) - 2 = 1 by norm_num] at htau
  have hcomp := htau.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  simp only [Function.comp_apply]
  have h3 : ⌊3 * (m : ℝ)⌋₊ = 3 * m := by exact_mod_cast Nat.floor_natCast (3 * m)
  have h2 : ⌊2 * (m : ℝ)⌋₊ = 2 * m := by exact_mod_cast Nat.floor_natCast (2 * m)
  have hle : Nat.primeCounting (2 * m) ≤ Nat.primeCounting (3 * m) :=
    Nat.monotone_primeCounting (by omega)
  rw [h3, h2, secondT_eq_primeCounting_sub hm, Nat.cast_sub hle]

/-- **Equation `(2)` (`E:mm8`, `main.tex:492-494`)**: the prime-window count `t(m)` satisfies
`t(m) ~ 3m / log(3m) - 2m / log(2m)` as `m → ∞`. -/
theorem secondT_isEquivalent :
    (fun m : ℕ ↦ (secondT m : ℝ)) ~[atTop] asympT := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := tendsto_secondT_div.div tendsto_asympT_div (by norm_num : (1 : ℝ) ≠ 0)
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlog : Real.log (m : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hm1)
    have hpos : (m : ℝ) / Real.log (m : ℝ) ≠ 0 := div_ne_zero (by linarith) hlog
    simp only [Pi.div_apply]
    field_simp [hpos, hlog]
  · filter_upwards [(tendsto_order.mp tendsto_asympT_div).1 (1 / 2) (by norm_num),
      eventually_ge_atTop (2 : ℕ)] with m hm h2
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hpos : 0 < (m : ℝ) / Real.log (m : ℝ) :=
      div_pos (by linarith) (Real.log_pos hm1)
    have : 0 < asympT m := by
      have h1 := (lt_div_iff₀ hpos).mp hm
      linarith
    exact ne_of_gt this

private theorem tendsto_asympT_atTop : Tendsto asympT atTop atTop := by
  have hmlog : Tendsto (fun m : ℕ ↦ (m : ℝ) / Real.log (m : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hsqrt.eventually_ge_atTop (max (2 * B) 1),
      eventually_ge_atTop (4 : ℕ)] with m hm h4
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
    have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      rw [Real.log_sqrt (by linarith)] at h1
      linarith
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    rw [le_div_iff₀ hlog_pos]
    have hB : 2 * B ≤ Real.sqrt (m : ℝ) := le_trans (le_max_left _ _) hm
    have h1 : 1 ≤ Real.sqrt (m : ℝ) := le_trans (le_max_right _ _) hm
    by_cases hB0 : 0 ≤ B
    · nlinarith
    · nlinarith
  exact tendsto_atTop_mono' atTop
    (by
      filter_upwards [(tendsto_order.mp tendsto_asympT_div).1 (1 / 2) (by norm_num),
        eventually_ge_atTop (2 : ℕ)] with m hm h2
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hpos : 0 < (m : ℝ) / Real.log (m : ℝ) := div_pos (by linarith) (Real.log_pos hm1)
      have h1 := (lt_div_iff₀ hpos).mp hm
      exact h1.le)
    (hmlog.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))

/-- **Equation `(3)` (`E:mm9`, `main.tex:523`) lower bound**: for EVERY `m : ℕ` with `e^5 ≤ m`,
`(2 / 10) * m ≤ secondBlockLen m`. -/
theorem secondBlockLen_ge_of_exp_five {m : ℕ} (hm : Real.exp 5 ≤ (m : ℝ)) :
    (2 / 10 : ℝ) * (m : ℝ) ≤ (secondBlockLen m : ℝ) := by
  have hm148 : (148 : ℝ) < (m : ℝ) := by
    have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.71828 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : (m : ℝ) < 2 := by exact_mod_cast (by omega : m < 2)
    linarith
  have hth := theta_three_sub_two_ge hm
  rw [← log_secondProd_eq_theta_sub hm2] at hth
  rw [secondBlockLen_eq_floor_logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hfl : Real.logb 2 (secondProd m : ℝ) - 1 < (⌊Real.logb 2 (secondProd m : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.logb 2 (secondProd m : ℝ))]
  rw [Real.logb] at hfl ⊢
  have hdiv_ge : (2 / 10 : ℝ) * (m : ℝ) / Real.log 2 ≤ Real.log (secondProd m : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right hth hlog2_pos.le
  have hmargin : (2 / 10 : ℝ) * (m : ℝ) + 1 ≤ (2 / 10 : ℝ) * (m : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith
  linarith

/-- **Equation `(3)` (`E:mm9`, `main.tex:523`) upper bound with the `1 / log 2` factor**:
for EVERY `m : ℕ` with `e^5 ≤ m`, `(secondBlockLen m : ℝ) ≤ (17 / (10 * Real.log 2)) * m`. -/
theorem secondBlockLen_le_div_log_two_of_exp_five {m : ℕ} (hm : Real.exp 5 ≤ (m : ℝ)) :
    (secondBlockLen m : ℝ) ≤ (17 / (10 * Real.log 2)) * (m : ℝ) := by
  have hm2 : 2 ≤ m := by
    have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.71828 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    by_contra hlt
    have : (m : ℝ) < 2 := by exact_mod_cast (by omega : m < 2)
    linarith
  have hth := theta_three_sub_two_le hm
  rw [← log_secondProd_eq_theta_sub hm2] at hth
  rw [secondBlockLen_eq_floor_logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hge1 : (1 : ℝ) ≤ (secondProd m : ℝ) := by exact_mod_cast secondProd_pos m
  have hfl : (⌊Real.logb 2 (secondProd m : ℝ)⌋₊ : ℝ) ≤ Real.logb 2 (secondProd m : ℝ) :=
    Nat.floor_le (Real.logb_nonneg (by norm_num) hge1)
  rw [Real.logb] at hfl
  calc
    (⌊Real.logb 2 (secondProd m : ℝ)⌋₊ : ℝ)
        ≤ Real.log (secondProd m : ℝ) / Real.log 2 := hfl
    _ ≤ ((17 / 10 : ℝ) * (m : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hth hlog2_pos.le
    _ = (17 / (10 * Real.log 2)) * (m : ℝ) := by ring

/-- Exact asymptotic density of the Second Approach block length: `k(m) / m → 1 / log 2`. -/
theorem tendsto_secondBlockLen_div :
    Tendsto (fun m : ℕ ↦ (secondBlockLen m : ℝ) / (m : ℝ)) atTop (𝓝 (1 / Real.log 2)) := by
  have hth3 : Tendsto (fun x : ℝ ↦ Chebyshev.theta (3 * x) / x) atTop (𝓝 3) := by
    have h := (Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_mul 3
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    field_simp [hx.ne']
  have hth2 : Tendsto (fun x : ℝ ↦ Chebyshev.theta (2 * x) / x) atTop (𝓝 2) := by
    have h := (Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    field_simp [hx.ne']
  have hdiff :
      Tendsto (fun m : ℕ ↦ (Chebyshev.theta (3 * (m : ℝ)) - Chebyshev.theta (2 * (m : ℝ))) /
        (m : ℝ)) atTop (𝓝 1) := by
    have hsub := (hth3.sub hth2).comp tendsto_natCast_atTop_atTop
    rw [show (3 : ℝ) - 2 = 1 by norm_num] at hsub
    refine hsub.congr fun m ↦ ?_
    simp only [Function.comp_apply, sub_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb :
      Tendsto (fun m : ℕ ↦ Real.logb 2 (secondProd m : ℝ) / (m : ℝ)) atTop
        (𝓝 (1 / Real.log 2)) := by
    have h := hdiff.div_const (Real.log 2)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    rw [← log_secondProd_eq_theta_sub hm, Real.logb, div_right_comm]
  have hinv_m : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun m : ℕ ↦ Real.logb 2 (secondProd m : ℝ) / (m : ℝ) - 1 / (m : ℝ)) atTop
      (𝓝 (1 / Real.log 2)) := by
    simpa using hlogb.sub hinv_m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hlogb ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [secondBlockLen_eq_floor_logb, ← sub_div]
    apply div_le_div_of_nonneg_right _ hm_pos.le
    linarith [Nat.lt_floor_add_one (Real.logb 2 (secondProd m : ℝ))]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hge1 : (1 : ℝ) ≤ (secondProd m : ℝ) := by exact_mod_cast secondProd_pos m
    rw [secondBlockLen_eq_floor_logb]
    exact div_le_div_of_nonneg_right (Nat.floor_le (Real.logb_nonneg (by norm_num) hge1)) hm_pos.le

/-- **Asymptotic Equation `(3)` (`E:mm9`, `main.tex:522-524`)**: since `k(m) / m → 1 / log 2`
and `2 / 10 < 1 / log 2 < 17 / 10`, eventually `(2 / 10) * m ≤ k(m) ≤ (17 / 10) * m`. -/
theorem eventually_secondBlockLen_bounds :
    ∀ᶠ m : ℕ in atTop,
      (2 / 10 : ℝ) * (m : ℝ) ≤ (secondBlockLen m : ℝ) ∧
        (secondBlockLen m : ℝ) ≤ (17 / 10 : ℝ) * (m : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_c : (2 / 10 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]; linarith [Real.log_two_lt_d9]
  have hhi_c : 1 / Real.log 2 < (17 / 10 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
  filter_upwards [(tendsto_order.mp tendsto_secondBlockLen_div).1 (2 / 10) hlo_c,
    (tendsto_order.mp tendsto_secondBlockLen_div).2 (17 / 10) hhi_c,
    eventually_ge_atTop (1 : ℕ)] with m hlo hhi h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h1
  exact ⟨((lt_div_iff₀ hm_pos).mp hlo).le, ((div_lt_iff₀ hm_pos).mp hhi).le⟩

/-- **Counterexample to the literal first branch of Corollary 1 (`main.tex:527-536`)**:
taking message lengths `sLen m = ⌊(16 / 10) * m⌋₊` satisfies the literal first-branch condition
`|s| ≤ (17 / 10) * m` for every `m`, yet since `k(m) / m → 1 / log 2 ≈ 1.4427 < 1.6`, eventually
`k(m) < sLen m ≤ 2 * k(m)` so `n(m) = 2` and the insertion count `N(m) = 2 * t(m) + 1` satisfies
`N(m) / (asympT m + 1) → 2 ≠ 1`, refuting `N ~ asympT + 1`. -/
theorem corollary1_first_branch_counterexample :
    let sLen : ℕ → ℕ := fun m ↦ ⌊(16 / 10 : ℝ) * (m : ℝ)⌋₊
    (∀ m : ℕ, (sLen m : ℝ) ≤ (17 / 10 : ℝ) * (m : ℝ)) ∧
    Tendsto (fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ) / (asympT m + 1)) atTop (𝓝 2) ∧
    ¬ ((fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ)) ~[atTop] (fun m ↦ asympT m + 1)) := by
  intro sLen
  have hle17 : ∀ m : ℕ, (sLen m : ℝ) ≤ (17 / 10 : ℝ) * (m : ℝ) := fun m ↦ by
    have hfl : (sLen m : ℝ) ≤ (16 / 10 : ℝ) * (m : ℝ) := Nat.floor_le (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhi_15 : 1 / Real.log 2 < (15 / 10 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
  have hlo_10 : (1 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]; linarith [Real.log_two_lt_d9]
  have hev_n2 : ∀ᶠ m : ℕ in atTop, secondInsertCount m (sLen m) = 2 * secondT m + 1 := by
    filter_upwards [(tendsto_order.mp tendsto_secondBlockLen_div).2 (15 / 10) hhi_15,
      (tendsto_order.mp tendsto_secondBlockLen_div).1 1 hlo_10,
      eventually_ge_atTop (20 : ℕ)] with m hhi hlo hm20
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hk_lt : (secondBlockLen m : ℝ) < (15 / 10 : ℝ) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hhi
    have hk_gt : (m : ℝ) < (secondBlockLen m : ℝ) := by
      have := (lt_div_iff₀ hm_pos).mp hlo; linarith
    have hs_gt : (16 / 10 : ℝ) * (m : ℝ) - 1 < (sLen m : ℝ) := by
      dsimp only [sLen]
      linarith [Nat.lt_floor_add_one ((16 / 10 : ℝ) * (m : ℝ))]
    have hs_le : (sLen m : ℝ) ≤ (16 / 10 : ℝ) * (m : ℝ) := Nat.floor_le (by positivity)
    have hm20R : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
    have hk_lt_s : secondBlockLen m < sLen m := by
      exact_mod_cast (by linarith : (secondBlockLen m : ℝ) < (sLen m : ℝ))
    have hs_le_2k : sLen m ≤ 2 * secondBlockLen m := by
      have : (sLen m : ℝ) ≤ ((2 * secondBlockLen m : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hk_pos : 0 < secondBlockLen m := by
      have : (0 : ℝ) < (secondBlockLen m : ℝ) := by linarith
      exact_mod_cast this
    have hceil2 : ceilDiv (sLen m) (secondBlockLen m) = 2 :=
      ceilDiv_eq_succ_of_bounds (q := 1) hk_pos (by omega) hs_le_2k
    simp only [secondInsertCount, not_le.mpr hk_lt_s, ↓reduceIte, hceil2, mul_comm]
  have hrat :
      Tendsto (fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ) / (asympT m + 1)) atTop (𝓝 2) := by
    have ht_rat : Tendsto (fun m : ℕ ↦ (secondT m : ℝ) / asympT m) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one
        (by
          filter_upwards [tendsto_asympT_atTop.eventually_gt_atTop 0] with m hm
          exact ne_of_gt hm)).mp
        secondT_isEquivalent
    have hinv_a : Tendsto (fun m : ℕ ↦ (1 : ℝ) / asympT m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_asympT_atTop
    have hnum : Tendsto (fun m : ℕ ↦ 2 * ((secondT m : ℝ) / asympT m) + 1 / asympT m) atTop
        (𝓝 (2 * 1 + 0)) := (ht_rat.const_mul 2).add hinv_a
    have hden : Tendsto (fun m : ℕ ↦ 1 + (1 : ℝ) / asympT m) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_a
    have hquot := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hlim : (2 * (1 : ℝ) + 0) / (1 + 0) = 2 := by norm_num
    rw [hlim] at hquot
    refine hquot.congr' ?_
    filter_upwards [hev_n2, tendsto_asympT_atTop.eventually_gt_atTop 0] with m hm ha
    simp only [Pi.div_apply]
    rw [hm]
    push_cast
    field_simp [ha.ne']
  refine ⟨hle17, hrat, fun heq ↦ ?_⟩
  have hone : Tendsto (fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ) / (asympT m + 1)) atTop
      (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (by filter_upwards [tendsto_asympT_atTop.eventually_gt_atTop 0] with m hm; linarith)).mp heq
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique hrat hone
  norm_num at h21

/-- **Unified asymptotic Corollary 1 (`main.tex:527-536`)**: for ANY sequence of nonempty message
lengths `sLen m > 0` (eventually), `N(m) ~ asympT(m) * n(m) + 1` where
`n(m) = ⌈sLen m / k(m)⌉`. -/
theorem corollary1_unified (sLen : ℕ → ℕ) (hs : ∀ᶠ m : ℕ in atTop, 0 < sLen m) :
    (fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ)) ~[atTop]
      fun m ↦ asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ) + 1 := by
  have hev_a : ∀ᶠ m : ℕ in atTop, 0 < asympT m := tendsto_asympT_atTop.eventually_gt_atTop 0
  have hev_k : ∀ᶠ m : ℕ in atTop, 0 < secondBlockLen m := by
    filter_upwards [eventually_secondBlockLen_bounds, eventually_ge_atTop (10 : ℕ)] with m hm h10
    have h10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h10
    have : (0 : ℝ) < (secondBlockLen m : ℝ) := by linarith [hm.1]
    exact_mod_cast this
  have hev_n : ∀ᶠ m : ℕ in atTop, 1 ≤ ceilDiv (sLen m) (secondBlockLen m) := by
    filter_upwards [hs, hev_k] with m hsm hkm
    exact one_le_ceilDiv hsm hkm
  have hev_eq : ∀ᶠ m : ℕ in atTop,
      secondInsertCount m (sLen m) = secondT m * ceilDiv (sLen m) (secondBlockLen m) + 1 := by
    filter_upwards [hs] with m hsm
    rw [secondInsertCount]
    split_ifs with hle
    · rw [ceilDiv_eq_one_of_le hsm hle, mul_one]
    · rfl
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have ht_rat : Tendsto (fun m : ℕ ↦ (secondT m : ℝ) / asympT m) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one
        (by filter_upwards [hev_a] with m hm; exact ne_of_gt hm)).mp secondT_isEquivalent
    have hinv_an :
        Tendsto (fun m : ℕ ↦ (1 : ℝ) / (asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ)))
          atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_asympT_atTop)
      · filter_upwards [hev_a, hev_n] with m ha hn
        have hnR : (1 : ℝ) ≤ (ceilDiv (sLen m) (secondBlockLen m) : ℝ) := by exact_mod_cast hn
        exact div_nonneg (by norm_num) (mul_nonneg ha.le (by linarith))
      · filter_upwards [hev_a, hev_n] with m ha hn
        have hnR : (1 : ℝ) ≤ (ceilDiv (sLen m) (secondBlockLen m) : ℝ) := by exact_mod_cast hn
        have hle : asympT m ≤ asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_left (by norm_num) ha hle
    have hnum :
        Tendsto (fun m : ℕ ↦ (secondT m : ℝ) / asympT m +
          1 / (asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ))) atTop (𝓝 (1 + 0)) :=
      ht_rat.add hinv_an
    have hden :
        Tendsto (fun m : ℕ ↦ 1 + 1 / (asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ)))
          atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_an
    have hquot := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [hev_eq, hev_a, hev_n] with m heq ha hn
    simp only [Pi.div_apply]
    rw [heq]
    have hnR : (ceilDiv (sLen m) (secondBlockLen m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [ha.ne', hnR]
  · filter_upwards [hev_a, hev_n] with m ha hn
    have hnR : (1 : ℝ) ≤ (ceilDiv (sLen m) (secondBlockLen m) : ℝ) := by exact_mod_cast hn
    have : (0 : ℝ) < asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ) + 1 := by nlinarith
    exact ne_of_gt this

/-- **Repaired Corollary 1, first branch (`main.tex:532`)**: whenever `0 < sLen m ≤ k(m)`
eventually (in particular whenever `0 < sLen m ≤ (2 / 10) * m`, or for any fixed nonempty
message `s`), `N(m) ~ 3m / log(3m) - 2m / log(2m) + 1`. -/
theorem corollary1_repaired_small (sLen : ℕ → ℕ)
    (hs : ∀ᶠ m : ℕ in atTop, 0 < sLen m ∧ sLen m ≤ secondBlockLen m) :
    (fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ)) ~[atTop] fun m ↦ asympT m + 1 := by
  have hunif := corollary1_unified sLen (hs.mono fun _ h ↦ h.1)
  refine hunif.trans (Filter.EventuallyEq.isEquivalent ?_)
  filter_upwards [hs] with m ⟨hpos, hle⟩
  rw [ceilDiv_eq_one_of_le hpos hle, Nat.cast_one, mul_one]

/-- Specialization of repaired Corollary 1 (first branch) under the sharp linear threshold
`0 < sLen m ≤ (2 / 10) * m` for all `m ≥ e^5`. -/
theorem corollary1_repaired_small_linear (sLen : ℕ → ℕ)
    (hs : ∀ m : ℕ, Real.exp 5 ≤ (m : ℝ) → 0 < sLen m ∧ (sLen m : ℝ) ≤ (2 / 10 : ℝ) * (m : ℝ)) :
    (fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ)) ~[atTop] fun m ↦ asympT m + 1 := by
  refine corollary1_repaired_small sLen ?_
  filter_upwards [eventually_ge_atTop (150 : ℕ)] with m hm
  have hexp : Real.exp 5 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 5 < (2.7183 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    have hmR : (150 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨hpos, hle⟩ := hs m hexp
  have hk := secondBlockLen_ge_of_exp_five hexp
  exact ⟨hpos, by exact_mod_cast (le_trans hle hk)⟩

/-- **Corollary 1, second branch (`main.tex:533`)**: whenever `(17 / 10) * m < sLen m` eventually,
then eventually `k(m) < sLen m` and `N(m) ~ (3m / log(3m) - 2m / log(2m)) * n(m) + 1`. -/
theorem corollary1_repaired_large (sLen : ℕ → ℕ)
    (hs : ∀ᶠ m : ℕ in atTop, (17 / 10 : ℝ) * (m : ℝ) < (sLen m : ℝ)) :
    (∀ᶠ m : ℕ in atTop, secondBlockLen m < sLen m) ∧
    ((fun m : ℕ ↦ (secondInsertCount m (sLen m) : ℝ)) ~[atTop]
      fun m ↦ asympT m * (ceilDiv (sLen m) (secondBlockLen m) : ℝ) + 1) := by
  have hgt_k : ∀ᶠ m : ℕ in atTop, secondBlockLen m < sLen m := by
    filter_upwards [hs, eventually_secondBlockLen_bounds] with m hsm hkm
    exact_mod_cast (lt_of_le_of_lt hkm.2 hsm)
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < sLen m := by
    filter_upwards [hs, eventually_ge_atTop (1 : ℕ)] with m hsm h1
    have h1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) < (sLen m : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨hgt_k, corollary1_unified sLen hpos⟩

/-- Joint non-vacuity witness for Theorem 3 and Second Approach recovery (`m = 3`:
primes in `[6, 9]` are `[7]`, `t = 1`, `prod = 7`, `k = ⌊log₂ 7⌋ = 2`, `h = 7`; for a 4-bit
message `s` of `n = 2` blocks, `N = 1 * 2 + 1 = 3` and recovery is exact). -/
theorem secondApproach_witness :
    let m : ℕ := 3
    let s : List Bool := [true, false, true, true]
    let f : List PdfChar := cleanCover 20
    primesInWindow m = [7] ∧
    secondT m = 1 ∧
    secondBlockLen m = 2 ∧
    IsCleanCover f ∧
    a0Count (secondApproachHide s m f) = 3 ∧
    secondApproachRecover (secondApproachHide s m f) m = s := by
  refine ⟨by decide, by decide, by decide, isCleanCover_cleanCover 20, ?_, ?_⟩
  · exact theorem3_second_approach_count (by decide) (by decide) (by decide)
      (isCleanCover_cleanCover 20) (by decide)
  · exact secondApproachRecover_hide (n := 2) (by decide) (by decide) (by decide) (by decide)
      (isCleanCover_cleanCover 20) (by decide)

end Papers.arxiv_1506_01256
