# Formalization of *PDF Steganography based on Chinese Remainder Theorem* (`arXiv:1506.01256`)

## Source & Attribution

- **Title**: *PDF Steganography based on Chinese Remainder Theorem*
- **Author(s)**: René Ndoundam, Stéphane Gael R. Ekodeck
- **Copyright**: Copyright © 2015 René Ndoundam, Stéphane Gael R. Ekodeck (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.01256 (`arXiv:1506.01256`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, hiding and recovery algorithms, theorems,
equations, and corollaries from *PDF Steganography based on Chinese Remainder Theorem*
(`arXiv:1506.01256`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms.

Two compiled claims in the source preprint require tightened hypotheses (see
[Formalization Notes](#formalization-notes)): Theorem 2's bound `N ≤ |s| + 1` holds for even
block length `k` and fails for odd `k` (repaired sharply to `N ≤ 2 * n * ⌈k / 2⌉ + 1`), and
Corollary 1's first-branch threshold `|s| ≤ (17 / 10) * m` is too loose for `k(m) < |s| ≤ (17 / 10) * m`
(repaired to `|s| ≤ k(m)` / `|s| ≤ (2 / 10) * m`). All other theorems (Theorems 1, 3, 4, and 5),
the classic CRT idempotent construction, Garner's algorithm, the prime-window Chebyshev estimate
`(2 / 10) * x ≤ ϑ(3x) - ϑ(2x) ≤ (17 / 10) * x` for all `x ≥ e^5`, and lossless hiding/recovery
theorems are formalized and proved unconditionally under standard Lean axioms.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1506_01256.Defs` | PDF character stream model (`PdfChar`), Section 5 `A0`-cleansing `preprocess`, between-character insertion/scanning, and bit-block helpers on `Cslib.BitString`. |
| `Papers.arxiv_1506_01256.ChineseRemainder` | Section 4 Theorem 1 (integer CRT), Eq. `(1)` idempotent construction, and Garner's algorithm on `Cslib.crtCombine`. |
| `Papers.arxiv_1506_01256.FirstApproach` | Section 6.1 hiding/recovery, odd-`k` counterexamples to literal Theorem 2, sharp repaired Theorem 2 (`N ≤ 2 * n * ⌈k / 2⌉ + 1`), even-`k` Theorem 2, and Step 5 / Recovery Step 2 witnesses. |
| `Papers.arxiv_1506_01256.ChebyshevWindow` | Unconditional elementary proof of `(2 / 10) * x ≤ ϑ(3x) - ϑ(2x) ≤ (17 / 10) * x` for all `x ≥ e^5` (`main.tex:518`). |
| `Papers.arxiv_1506_01256.SecondApproach` | Section 6.2 prime-window hiding/recovery, Theorem 3, PNT recall, Eq. `(2)` (`E:mm8`), Eq. `(3)` (`E:mm9`), Corollary 1 counterexample, and repaired Corollary 1. |
| `Papers.arxiv_1506_01256.ThirdAndFourthApproach` | Section 6.3 Third Approach (Theorem 4, lossless recovery, Table 5 verification) and Section 6.4 Fourth Approach (Theorem 5, lossless recovery for even `n`, odd-`n` and `r₁ = 0` collision witnesses). |
| `Papers.arxiv_1506_01256` | Root umbrella re-exporting all six submodules. |

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 4, Theorem 1 (`main.tex:85-97`) | `Papers.arxiv_1506_01256.theorem1_chinese_remainder` | Faithful |
| Section 4, Eq. `(1)` / `eeq:n1` (`main.tex:100-118`) | `Papers.arxiv_1506_01256.crtIdempotent_modEq_self`, `crtIdempotent_modEq_zero`, `crtConstruct_modEq` | Faithful |
| Section 4, Garner's algorithm (`main.tex:120-137`) | `Papers.arxiv_1506_01256.garner`, `garner_modEq`, `garner_lt_prod`, `garner_eq_of_lt` | Faithful |
| Section 5, Preprocessing (`main.tex:141-160`) | `Papers.arxiv_1506_01256.preprocess`, `isCleanCover_preprocess`, `a0Count_preprocess` | Faithful |
| Section 6.1, First Approach (`main.tex:165-289`) | `Papers.arxiv_1506_01256.firstApproachHide`, `firstApproachRecover`, `firstApproachRecover_hide` | Faithful (see notes) |
| Section 6.1, Theorem 2 (`main.tex:302-309`) | `Papers.arxiv_1506_01256.theorem2_counterexample_odd`, `theorem2_even`, `theorem2_general_bound`, `theorem2_tight` | Repaired (see notes) |
| Section 6.2, Second Approach (`main.tex:316-451`) | `Papers.arxiv_1506_01256.secondApproachHide`, `secondApproachRecover`, `secondApproachRecover_hide` | Faithful |
| Section 6.2, Theorem 3 (`main.tex:462-473`) | `Papers.arxiv_1506_01256.theorem3_second_approach_count` | Faithful |
| Section 6.2, Prime Number Theorem (`main.tex:481-489`) | `Papers.arxiv_1506_01256.prime_number_theorem` | Direct recall (`Mathlib`) |
| Section 6.2, Eq. `(2)` / `E:mm8` (`main.tex:492-494`) | `Papers.arxiv_1506_01256.secondT_isEquivalent` | Faithful |
| Section 6.2, Chebyshev window (`main.tex:518`) | `Papers.arxiv_1506_01256.theta_three_sub_two_bounds` | Unconditional proof |
| Section 6.2, Eq. `(3)` / `E:mm9` (`main.tex:522-524`) | `Papers.arxiv_1506_01256.secondBlockLen_ge_of_exp_five`, `secondBlockLen_le_div_log_two_of_exp_five`, `eventually_secondBlockLen_bounds` | Clarified (see notes) |
| Section 6.2, Corollary 1 (`main.tex:527-536`) | `Papers.arxiv_1506_01256.corollary1_first_branch_counterexample`, `corollary1_repaired_small`, `corollary1_repaired_small_linear`, `corollary1_repaired_large`, `corollary1_unified` | Repaired (see notes) |
| Section 6.3, Third Approach (`main.tex:538-657`) | `Papers.arxiv_1506_01256.thirdApproachHide`, `thirdApproachRecover`, `thirdApproachRecover_hide` | Faithful |
| Section 6.3, Theorem 4 (`main.tex:660-671`) | `Papers.arxiv_1506_01256.theorem4_third_approach_count` | Faithful |
| Section 6.4, Fourth Approach (`main.tex:674-749`) | `Papers.arxiv_1506_01256.fourthApproachHide`, `fourthApproachRecover`, `fourthApproachRecover_hide_of_even` | Clarified (see notes) |
| Section 6.4, Theorem 5 (`main.tex:752-758`) | `Papers.arxiv_1506_01256.theorem5_fourth_approach_count` | Faithful |
| Section 7.3, Table 5 (`main.tex:1003-1021`) | `Papers.arxiv_1506_01256.table5_third_approach_values` | Verified |

## Formalization Notes

All observations below refer to the compiled source `main.tex` of `arXiv:1506.01256` and are backed
by compiling theorems under standard Lean axioms.

1. **Theorem 2 (`main.tex:302-309`) requires even block length `k` (or sharp bound `2 * n * ⌈k / 2⌉ + 1`)**:
   In the evaluation preceding Theorem 2 (`main.tex:293-299`), the bound `N ≤ |s| + 1` is obtained
   by multiplying the per-remainder bit budget `⌈k / 2⌉` by `2` to get `k` per block, which holds
   when `k` is even (`2 * ⌈k / 2⌉ = k`) but yields `k + 1` per block when `k` is odd.
   - Counterexamples: `Papers.arxiv_1506_01256.theorem2_counterexample_odd` constructs `k = 1`,
     `s = [true]` (`|s| = 1`, `n = 1`, with both `p₁ = 2` and `p₂ = 3` prime and both remainders
     `< 2 ^ ⌈1 / 2⌉`), giving `N = 3 > 2 = |s| + 1`; `Papers.arxiv_1506_01256.theorem2_counterexample_k3`
     gives `k = 3`, `s = [false, true, true]`, yielding `N = 5 > 4`.
   - Sharp repair: `Papers.arxiv_1506_01256.theorem2_general_bound` proves
     `N ≤ 2 * n * ⌈k / 2⌉ + 1` for all `k ≥ 1, n ≥ 1`, `Papers.arxiv_1506_01256.theorem2_tight`
     shows equality is attained for every `k ≥ 1, n ≥ 1`, and
     `Papers.arxiv_1506_01256.theorem2_even` recovers the original bound `N ≤ |s| + 1` whenever
     `k` is even and `k ∣ |s|`.

2. **Corollary 1 (`main.tex:527-536`) first-branch threshold `|s| ≤ (17 / 10) * m`**:
   Theorem 3 splits on `|s| ≤ k(m)` vs. `|s| > k(m)` (`main.tex:468-469`), where
   `k(m) = ⌊log₂ ∏_{2m ≤ p ≤ 3m} p⌋` satisfies `k(m) / m → 1 / log 2 ≈ 1.4427`
   (`Papers.arxiv_1506_01256.tendsto_secondBlockLen_div`). Replacing `|s| ≤ k(m)` by the upper
   bound `|s| ≤ (17 / 10) * m` admits message lengths in `(k(m), (17 / 10) * m]` that actually
   require `n(m) = 2` blocks instead of `1`.
   - Counterexample: `Papers.arxiv_1506_01256.corollary1_first_branch_counterexample` sets
     `sLen m = ⌊(16 / 10) * m⌋₊` (satisfying `sLen m ≤ (17 / 10) * m` for all `m`) and proves
     `N(m) / (3m / log(3m) - 2m / log(2m) + 1) → 2 ≠ 1`, refuting the literal first-branch
     asymptotic equivalence.
   - Sharp repair: `Papers.arxiv_1506_01256.corollary1_repaired_small` proves the first branch
     whenever `0 < sLen m ≤ k(m)` eventually, `Papers.arxiv_1506_01256.corollary1_repaired_small_linear`
     specializes this to the valid linear threshold `0 < sLen m ≤ (2 / 10) * m` for `m ≥ e^5`,
     `Papers.arxiv_1506_01256.corollary1_repaired_large` proves the second branch under
     `(17 / 10) * m < sLen m`, and `Papers.arxiv_1506_01256.corollary1_unified` proves the
     asymptotic formula uniformly for all nonempty sequences.

3. **Equation `(3)` (`E:mm9`, `main.tex:518-524`) base-2 logarithm factor**:
   Since `ϑ(3m) - ϑ(2m) = log (∏_{2m ≤ p ≤ 3m} p)` uses the natural logarithm while
   `k(m) = ⌊log₂ (∏_{2m ≤ p ≤ 3m} p)⌋ = ⌊(ϑ(3m) - ϑ(2m)) / log 2⌋` uses base 2, dividing the
   unconditional estimate `(2 / 10) * x ≤ ϑ(3x) - ϑ(2x) ≤ (17 / 10) * x` (`main.tex:518`, proved
   unconditionally in `Papers.arxiv_1506_01256.theta_three_sub_two_bounds`) by `log 2` gives
   `(2 / 10) * m ≤ k(m)` (`Papers.arxiv_1506_01256.secondBlockLen_ge_of_exp_five`) and
   `k(m) ≤ (17 / (10 * log 2)) * m` (`Papers.arxiv_1506_01256.secondBlockLen_le_div_log_two_of_exp_five`)
   for all `m ≥ e^5`. Because `2 / 10 < 1 / log 2 < 17 / 10`, the exact double inequality
   `(2 / 10) * m ≤ k(m) ≤ (17 / 10) * m` holds for all sufficiently large `m`
   (`Papers.arxiv_1506_01256.eventually_secondBlockLen_bounds`). (We also note that the quoted
   Rosser–Schoenfeld upper bound on `main.tex:500` prints `1 < x ≤ 41` rather than `1 < x`; our
   proof of `main.tex:518` avoids Rosser–Schoenfeld altogether by using elementary Chebyshev
   factorial identities.)

4. **First Approach Step 5 (`main.tex:193-196`) and Recovery Step 2 (`main.tex:248`)**:
   Since `r[2, i] = dec[i] mod (2 ^ ⌈k / 2⌉ + 1)` can attain `2 ^ ⌈k / 2⌉`, it does not always fit
   in `⌈k / 2⌉` bits (`Papers.arxiv_1506_01256.firstApproach_step5_overflow` at `k = 4, dec = 4`).
   Padding remainder rows to `⌈k / 2⌉ + 1` bits leaves the Hamming weight (and hence the `A0`
   insertion count) unchanged while ensuring lossless recovery. Furthermore, because Step 7
   inserts at most one `A0` at each between-character location, adjacent `(A0, A0)` pairs never
   appear (`Papers.arxiv_1506_01256.firstApproach_no_adjacent_a0`), so Recovery Step 2's
   `(a = A0 ∧ b = A0)` termination condition cannot trigger. Rather than dynamically halting on
   the control bit `1`, `firstApproachRecover` takes the block count `n : ℕ` as an explicit input
   parameter, scanning `2 * n * (⌈k / 2⌉ + 2)` bit positions via `scanBits` and framing them into
   `2 * n` rows (`Papers.arxiv_1506_01256.firstApproachRecover_hide`).

5. **Fourth Approach odd-length collisions (`main.tex:687, 717`) and `r₁ = 0` (`main.tex:675, 702`)**:
   With `p₁ = 2 ^ ⌊n / 2⌋` and `p₂ = p₁ + 1`, we have `p₁ * p₂ < 2 ^ n` for every odd `n ≥ 3`
   (`Papers.arxiv_1506_01256.fourthP1_mul_fourthP2_lt_two_pow_of_odd`), so distinct odd-length
   messages collide (`Papers.arxiv_1506_01256.fourthApproach_odd_collision` at `n = 3`:
   `[false, false, false]` and `[true, true, false]` produce identical stego streams). Recovery is
   lossless for all even-length messages (`Papers.arxiv_1506_01256.fourthApproachRecover_hide_of_even`).
   When `p₁ ∣ dec`, `pos₁ = n = pos₀` places two of the three `A0`s at the same location
   (`Papers.arxiv_1506_01256.fourthApproach_pos_collision_of_dvd`), while the total number of
   inserted `A0`s remains `3` (`Papers.arxiv_1506_01256.theorem5_fourth_approach_count`).

6. **Terminology and minor notation notes**:
   In Theorems 2, 4, and 5 (`main.tex:304, 662, 754`), "two primes $p_1, p_2$" refers to the
   coprime pair `p₁ = 2 ^ m`, `p₂ = p₁ + 1` defined in Step 1 (`main.tex:171, 543, 685`). In
   Theorem 1 (`main.tex:96`), `$a \equiv a'$` refers to the solution `$x \equiv a'$`.

## Upstream Dependencies Reused

- `Mathlib.NumberTheory.LSeries.WeakPNT` (`Nat.isEquivalent_primeCounting`, `Chebyshev.tendsto_theta_div_atTop`)
- `Mathlib.NumberTheory.Chebyshev` (`Chebyshev.theta`, `Chebyshev.psi`, `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`)
- `Mathlib.Data.Nat.ChineseRemainder`, `Mathlib.Data.Int.ModEq`, `Mathlib.Analysis.Complex.ExponentialBounds`
- `TauCeti.NumberTheory.PrimeCounting.Asymptotics` (`TauCeti.tendsto_primeCounting_mul_sub_mul_div`)
- `TauCeti.Analysis.SpecialFunctions.Log.Factorial` (`Real.log_floor_factorial_le`, `Real.le_log_floor_factorial`)
- `CslibFrontier.Foundations.Data.Nat.ChineseRemainder` (`Cslib.crtCombine`)
- `CslibFrontier.Foundations.Data.BitString.List`, `CslibFrontier.Foundations.Data.BitString.List.Binary` (`Cslib.BitString.listRows`, `binaryValue`, `binaryWord`, `lowBits`)
- `CslibFrontier.Foundations.NumberTheory.PrimeCounting` (`Nat.lcmUpto_lt_four_pow`)
