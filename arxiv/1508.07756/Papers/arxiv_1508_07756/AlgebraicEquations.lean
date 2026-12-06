module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Bouftass, "On a new fast public key
   cryptosystem", arXiv:1508.07756, https://arxiv.org/abs/1508.07756. Original paper copyright
   (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1508_07756.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic, Logical XOR, NAND, and `𝔽₂` Multivariate Polynomial Equations (§6.1)

Complete formalization of Section 6.1 ("Hardness evaluation") of Samir Bouftass,
*On a new fast public key cryptosystem* (`arXiv:1508.07756`, `main.tex:175-257`):

1. **Column-by-column binary multiplication equations (Equations (1) and (2),
   `main.tex:184-218`)**: exact three-zone column sums, carry recurrence, bit-level correctness
   for `Y = A * X` and `modDiv A p q X = Y`, carry upper bound `c_j < m`, and compiling
   counterexamples to the printed carry index typos at `main.tex:190, 194, 207, 211` and the
   single-bit carry claim at `main.tex:200`.
2. **Logical XOR equations (Equations (3), `main.tex:220-233`)**: exact repaired Boolean XOR
   characterization plus a compiling counterexample to the printed middle-zone XOR index bounds at
   `main.tex:230`.
3. **NAND functional completeness and `𝔽₂` arithmetization (`main.tex:237`)**: constructive proof
   that every Boolean function is realized by a NAND expression and that replacing `¬ e ↦ 1 - e`
   and `e₁ ∧ e₂ ↦ e₁ * e₂` yields an exact `MvPolynomial (Fin m) (ZMod 2)` representation.
4. **Multivariate polynomial system over `𝔽₂` (`main.tex:239-256`)**: exact polynomial system
   characterizing `modDiv I.a I.p I.q X = I.y`, exact achievability of degree `j ≥ q` for
   `A = 2 ^ (n - 1) + 3` (`2 ≤ q ≤ j ≤ m < n`), and sharpness counterexamples (`A = 2 ^ (n - 1)`
   giving degree `≤ 1`, and universal multilinear upper bound `≤ m` when `q > m`) clarifying
   `main.tex:256`.

## Main definitions

- `Papers.arxiv_1508_07756.colSum`, `mulCarry`, `mulBit`: repaired Equations (1)–(2).
- `Papers.arxiv_1508_07756.colXor`: repaired Equations (3) column XOR.
- `Papers.arxiv_1508_07756.NandExpr`, `NandExpr.evalBool`, `NandExpr.toMvPoly`: NAND circuits
  and `𝔽₂` arithmetization.
- `Papers.arxiv_1508_07756.boolFunToMvPoly`, `carryPoly`, `modDivPoly`: canonical multilinear
  ANF polynomials over `ZMod 2` for the carry parities and `ModDiv` inversion system.

## Main results

- `Papers.arxiv_1508_07756.mulBit_eq_bitNat_mul`, `modDiv_iff_colEquations`: correctness of
  repaired Equations (1)–(2).
- `Papers.arxiv_1508_07756.eq1_zone1_printed_carry_counterexample`,
  `eq1_zone2_printed_carry_counterexample`, `mulCarry_not_single_bit`,
  `eq3_zone2_printed_xor_counterexample`: compiling counterexamples to printed §6.1 discrepancies.
- `Papers.arxiv_1508_07756.modDiv_iff_logicalXorEquations`: correctness of repaired Equations (3).
- `Papers.arxiv_1508_07756.exists_nandExpr_eq`, `eval_toMvPoly_eq`: NAND completeness and
  arithmetization soundness.
- `Papers.arxiv_1508_07756.modDiv_iff_mvPoly_zero`: exact `𝔽₂` polynomial-system equivalence.
- `Papers.arxiv_1508_07756.totalDegree_modDivPoly_pow_two_add_three_ge`,
  `totalDegree_modDivPoly_le_m`, `totalDegree_modDivPoly_pow_two_le_one`: degree achievability
  (`= j ≥ q`) and sharpness counterexamples for `main.tex:256`.
-/

public section

namespace Papers.arxiv_1508_07756

open MvPolynomial

/-! ### Equations (1) and (2): Column-by-Column Binary Multiplication (§6.1, `main.tex:184-218`) -/

/-- The `k`-th binary digit of `N` as a natural number in `{0, 1}`. -/
@[expose] def bitNat (N k : ℕ) : ℕ :=
  (N.testBit k).toNat

/-- Reconstruction of an `n`-bit integer `N < 2 ^ n` from its binary digits. -/
theorem sum_bitNat_mul_two_pow {N n : ℕ} (hN : N < 2 ^ n) :
    ∑ k ∈ Finset.range n, bitNat N k * 2 ^ k = N := by
  induction n generalizing N with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hN
    simp [hN]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hdiv : N / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hN
      omega
    have hbit : ∀ k, bitNat N (k + 1) = bitNat (N / 2) k := by
      intro k
      simp only [bitNat, Nat.testBit_succ]
    have hsum :
        (∑ k ∈ Finset.range n, bitNat N (k + 1) * 2 ^ (k + 1)) =
          2 * ∑ k ∈ Finset.range n, bitNat (N / 2) k * 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hbit k, Nat.pow_succ]
      ring
    rw [hsum, ih hdiv]
    have h0 : bitNat N 0 = N % 2 := by
      simp only [bitNat, Nat.testBit_zero]
      have hlt : N % 2 < 2 := Nat.mod_lt N (by decide)
      interval_cases h : N % 2 <;> decide
    rw [pow_zero, mul_one, h0]
    omega

/-- Column-`j` partial product sum `S_j = ∑_{i < m, 0 ≤ j - i < n} a_{j-i} x_i` for multiplying
an `n`-bit integer `A` by an `m`-bit integer `X`. -/
@[expose] def colSum (A X n m j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if i ≤ j ∧ j - i < n then bitNat A (j - i) * bitNat X i else 0

/-- Zone 1 (`0 ≤ j ≤ m - 1`, `m ≤ n`): `colSum` matches `∑_{i=0}^{j} a_{j-i} x_i`
(`main.tex:190`). -/
theorem colSum_zone1 (A X : ℕ) {n m j : ℕ} (hmn : m ≤ n) (hj : j < m) :
    colSum A X n m j = ∑ i ∈ Finset.range (j + 1), bitNat A (j - i) * bitNat X i := by
  unfold colSum
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (fun i => i ≤ j ∧ j - i < n) = Finset.range (j + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

/-- Zone 2 (`m - 1 ≤ j ≤ n - 1`, `0 < m`): `colSum` matches `∑_{i=0}^{m-1} a_{j-i} x_i`
(`main.tex:194`). -/
theorem colSum_zone2 (A X : ℕ) {n m j : ℕ} (hj1 : m - 1 ≤ j) (hj2 : j < n) :
    colSum A X n m j = ∑ i ∈ Finset.range m, bitNat A (j - i) * bitNat X i := by
  unfold colSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i < m := Finset.mem_range.1 hi
  have hcond : i ≤ j ∧ j - i < n := by omega
  simp [hcond]

/-- Zone 3 (`n - 1 ≤ j ≤ m + n - 1`, `m ≤ n`, `0 < n`): `colSum` matches
`∑_{i=j-n+1}^{m-1} a_{j-i} x_i` (`main.tex:198`). -/
theorem colSum_zone3 (A X : ℕ) {n m j : ℕ} (hmn : m ≤ n) (hj1 : n - 1 ≤ j) (hn : 0 < n) :
    colSum A X n m j = ∑ i ∈ Finset.Ico (j + 1 - n) m, bitNat A (j - i) * bitNat X i := by
  unfold colSum
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (fun i => i ≤ j ∧ j - i < n) =
      Finset.Ico (j + 1 - n) m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt]

/-- True column carry recurrence (`c_0 = 0`, `c_{j+1} = (colSum j + c_j) / 2`), repairing the
index typos in `main.tex:190,194,198,207,211,217`. -/
@[expose] def mulCarry (A X n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (colSum A X n m j + mulCarry A X n m j) / 2

/-- Output bit `y_j = (colSum j + c_j) % 2` at column `j` (`main.tex:190,194,198`). -/
@[expose] def mulBit (A X n m j : ℕ) : ℕ :=
  (colSum A X n m j + mulCarry A X n m j) % 2

/-- Weighted partial-sum invariant for column multiplication:
`∑_{j < k} y_j 2^j + c_k 2^k = ∑_{j < k} colSum_j 2^j`. -/
theorem sum_mulBit_add_carry (A X n m k : ℕ) :
    (∑ j ∈ Finset.range k, mulBit A X n m j * 2 ^ j) + mulCarry A X n m k * 2 ^ k =
      ∑ j ∈ Finset.range k, colSum A X n m j * 2 ^ j := by
  induction k with
  | zero => simp [mulCarry]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep :
        mulBit A X n m k + 2 * mulCarry A X n m (k + 1) =
          colSum A X n m k + mulCarry A X n m k := by
      simp only [mulBit, mulCarry]
      omega
    have hmul :
        mulBit A X n m k * 2 ^ k + mulCarry A X n m (k + 1) * 2 ^ (k + 1) =
          colSum A X n m k * 2 ^ k + mulCarry A X n m k * 2 ^ k := by
      rw [Nat.pow_succ]
      calc
        mulBit A X n m k * 2 ^ k + mulCarry A X n m (k + 1) * (2 ^ k * 2)
            = (mulBit A X n m k + 2 * mulCarry A X n m (k + 1)) * 2 ^ k := by ring
        _ = (colSum A X n m k + mulCarry A X n m k) * 2 ^ k := by rw [hstep]
        _ = colSum A X n m k * 2 ^ k + mulCarry A X n m k * 2 ^ k := by ring
    linarith

/-- Convolution identity: the weighted sum of column partial products equals `A * X`. -/
theorem sum_colSum_mul_two_pow {A X n m : ℕ} (hA : A < 2 ^ n) (hX : X < 2 ^ m) :
    ∑ j ∈ Finset.range (m + n), colSum A X n m j * 2 ^ j = A * X := by
  have h1 :
      ∑ j ∈ Finset.range (m + n), colSum A X n m j * 2 ^ j =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + n),
          if i ≤ j ∧ j - i < n then bitNat A (j - i) * bitNat X i * 2 ^ j else 0 := by
    simp only [colSum, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
  rw [h1]
  have hinner : ∀ i ∈ Finset.range m,
      (∑ j ∈ Finset.range (m + n),
        if i ≤ j ∧ j - i < n then bitNat A (j - i) * bitNat X i * 2 ^ j else 0) =
        A * (bitNat X i * 2 ^ i) := by
    intro i hi
    have him : i < m := Finset.mem_range.1 hi
    rw [← Finset.sum_filter]
    have hbij :
        (∑ j ∈ (Finset.range (m + n)).filter (fun j => i ≤ j ∧ j - i < n),
          bitNat A (j - i) * bitNat X i * 2 ^ j) =
          ∑ r ∈ Finset.range n, bitNat A r * 2 ^ r * (bitNat X i * 2 ^ i) := by
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2.2
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_filter] at hj₁ hj₂
        omega
      · intro r hr
        have hrn : r < n := Finset.mem_range.1 hr
        refine ⟨r + i, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro j hj
        simp only [Finset.mem_filter] at hj
        have hpow : 2 ^ j = 2 ^ (j - i) * 2 ^ i := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hj.2.1]
        rw [hpow]
        ring
    rw [hbij, ← Finset.sum_mul, sum_bitNat_mul_two_pow hA]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_bitNat_mul_two_pow hX]

/-- For `A < 2 ^ n` and `X < 2 ^ m`, the final carry `mulCarry A X n m (m + n)` vanishes. -/
theorem mulCarry_add_eq_zero {A X n m : ℕ} (hA : A < 2 ^ n) (hX : X < 2 ^ m) :
    mulCarry A X n m (m + n) = 0 := by
  have hinv := sum_mulBit_add_carry A X n m (m + n)
  rw [sum_colSum_mul_two_pow hA hX] at hinv
  have hlt : A * X < 2 ^ (m + n) := by
    rw [Nat.pow_add, mul_comm (2 ^ m)]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    nlinarith
  have hle : mulCarry A X n m (m + n) * 2 ^ (m + n) < 2 ^ (m + n) := by omega
  by_contra hne
  have h1 : 1 ≤ mulCarry A X n m (m + n) := Nat.pos_of_ne_zero hne
  have h2 : 2 ^ (m + n) ≤ mulCarry A X n m (m + n) * 2 ^ (m + n) := by
    simpa using Nat.mul_le_mul_right (2 ^ (m + n)) h1
  omega

/-- Uniqueness of binary digits for a weighted sum `∑_{j < k} d_j 2^j`. -/
private theorem testBit_sum_digits {k : ℕ} {d : ℕ → ℕ} (hd : ∀ j < k, d j < 2) {j : ℕ}
    (hj : j < k) :
    ((∑ i ∈ Finset.range k, d i * 2 ^ i).testBit j).toNat = d j := by
  induction k generalizing d j with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hsum :
        (∑ i ∈ Finset.range k, d (i + 1) * 2 ^ (i + 1)) =
          2 * ∑ i ∈ Finset.range k, d (i + 1) * 2 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.pow_succ]; ring
    rw [hsum, pow_zero, mul_one]
    have hd0 : d 0 < 2 := hd 0 (by omega)
    cases j with
    | zero =>
      simp only [Nat.testBit_zero]
      have hmod : (2 * (∑ i ∈ Finset.range k, d (i + 1) * 2 ^ i) + d 0) % 2 = d 0 := by omega
      rw [hmod]
      interval_cases h0 : d 0 <;> decide
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv :
          (2 * (∑ i ∈ Finset.range k, d (i + 1) * 2 ^ i) + d 0) / 2 =
            ∑ i ∈ Finset.range k, d (i + 1) * 2 ^ i := by omega
      rw [hdiv]
      exact ih (fun i hi => hd (i + 1) (by omega)) (by omega)

/-- **Correctness of Repaired Equations (1) (§6.1, `main.tex:184-200`)**: for `A < 2 ^ n`,
`X < 2 ^ m`, and every `j < m + n`, `mulBit A X n m j` equals bit `j` of `A * X`. -/
theorem mulBit_eq_bitNat_mul {A X n m j : ℕ} (hA : A < 2 ^ n) (hX : X < 2 ^ m)
    (hj : j < m + n) :
    mulBit A X n m j = bitNat (A * X) j := by
  have hinv := sum_mulBit_add_carry A X n m (m + n)
  rw [sum_colSum_mul_two_pow hA hX, mulCarry_add_eq_zero hA hX, zero_mul, add_zero] at hinv
  rw [bitNat, ← hinv]
  exact (testBit_sum_digits (d := mulBit A X n m) (fun i _ => Nat.mod_lt _ (by decide)) hj).symm

/-- **Correctness of Repaired Equations (2) (§6.1, `main.tex:202-218`)**: for `A < 2 ^ n`,
`X < 2 ^ m`, `q ≤ p ≤ m + n`, and `Y < 2 ^ (p - q)`, `modDiv A p q X = Y` holds iff the column
equations `mulBit A X n m j = bitNat Y (j - q)` hold for all `q ≤ j < p`. -/
theorem modDiv_iff_colEquations {A X Y n m p q : ℕ} (hA : A < 2 ^ n) (hX : X < 2 ^ m)
    (hq : q ≤ p) (hp : p ≤ m + n) (hY : Y < 2 ^ (p - q)) :
    modDiv A p q X = Y ↔
      ∀ j, q ≤ j → j < p → mulBit A X n m j = bitNat Y (j - q) := by
  rw [modDiv_eq_iff_testBit hq hY]
  constructor
  · intro h j hqj hjp
    rw [mulBit_eq_bitNat_mul hA hX (by omega), bitNat, bitNat, h j hqj hjp]
  · intro h j hqj hjp
    have h1 := h j hqj hjp
    rw [mulBit_eq_bitNat_mul hA hX (by omega), bitNat, bitNat] at h1
    cases htb1 : (A * X).testBit j <;> cases htb2 : Y.testBit (j - q) <;>
      simp [htb1, htb2] at h1 ⊢

/-- Upper bound on the column carry: for `1 ≤ m`, `mulCarry A X n m j < m` for all `j`. -/
theorem mulCarry_lt_m (A X n : ℕ) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    mulCarry A X n m j < m := by
  induction j with
  | zero => simpa [mulCarry] using Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  | succ j ih =>
    have hcol : colSum A X n m j ≤ m := by
      unfold colSum
      calc
        ∑ i ∈ Finset.range m, (if i ≤ j ∧ j - i < n then bitNat A (j - i) * bitNat X i else 0)
            ≤ ∑ _i ∈ Finset.range m, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · have h1 : bitNat A (j - i) ≤ 1 := by
                  unfold bitNat; cases A.testBit (j - i) <;> decide
                have h2 : bitNat X i ≤ 1 := by
                  unfold bitNat; cases X.testBit i <;> decide
                nlinarith
              · exact Nat.zero_le 1
        _ = m := by simp
    simp only [mulCarry]
    omega

/-! ### Formal Disproofs of Printed §6.1 Discrepancies (`main.tex:190,194,200,230`) -/

/-- Counterexample to the single-bit carry description at `main.tex:200` ("$c_j$ is the retenue
bit"): for `n = m = 3`, `A = 7`, `X = 7` (`Y = 49`), the carry at column `3` is `c_3 = 2 > 1`. -/
theorem mulCarry_not_single_bit :
    let n := 3; let m := 3; let A := 7; let X := 7
    A < 2 ^ n ∧ X < 2 ^ m ∧ mulCarry A X n m 3 = 2 ∧ 1 < mulCarry A X n m 3 := by
  decide

/-- Counterexample to the printed Zone-1 carry formula at `main.tex:190,207`, which sums up to
`i = j - 1` instead of `i = j` (dropping the `i = j` term `a_0 x_j`): for `n = 2, m = 2, A = 3,
X = 3` (`A * X = 9`) at `j = 1`, the printed formula yields `c_2 = 0` whereas the true carry is
`mulCarry 3 3 2 2 2 = 1`, causing the predicted bit `y_2` to equal `1 ≠ 0 = (9).testBit 2`. -/
theorem eq1_zone1_printed_carry_counterexample :
    let n := 2; let m := 2; let A := 3; let X := 3; let j := 1
    let c1 := mulCarry A X n m 1
    let printedC2 := ((∑ i ∈ Finset.range j, bitNat A (j - i) * bitNat X i) + c1) / 2
    A < 2 ^ n ∧ X < 2 ^ m ∧ j < m ∧
      printedC2 = 0 ∧ mulCarry A X n m 2 = 1 ∧ printedC2 ≠ mulCarry A X n m 2 ∧
      (colSum A X n m 2 + printedC2) % 2 ≠ bitNat (A * X) 2 := by
  decide

/-- Counterexample to the printed Zone-2 carry formula at `main.tex:194,211`, which shifts the
index of `a` to `a_{j-1-i}` instead of `a_{j-i}`: for `n = 3, m = 2, A = 6, X = 3` (`A * X = 18`)
at `j = 2` (strictly inside `[m, n - 1]`), the printed formula yields `c_3 = 0` whereas the true
carry is `mulCarry 6 3 3 2 3 = 1`, causing the predicted bit `y_3` to equal
`1 ≠ 0 = (18).testBit 3`. -/
theorem eq1_zone2_printed_carry_counterexample :
    let n := 3; let m := 2; let A := 6; let X := 3; let j := 2
    let c2 := mulCarry A X n m 2
    let printedC3 := ((∑ i ∈ Finset.range m, bitNat A (j - 1 - i) * bitNat X i) + c2) / 2
    A < 2 ^ n ∧ X < 2 ^ m ∧ m ≤ j ∧ j < n ∧
      printedC3 = 0 ∧ mulCarry A X n m 3 = 1 ∧ printedC3 ≠ mulCarry A X n m 3 ∧
      (colSum A X n m 3 + printedC3) % 2 ≠ bitNat (A * X) 3 := by
  decide

/-- Counterexample to the printed Zone-2 logical XOR range `i = j - m .. j` at `main.tex:230`
(which omits `i = 0` whenever `j > m`): for `n = 4, m = 2, A = 8, X = 1` (`A * X = 8`) at `j = 3`
(`m ≤ j < n`), the printed XOR over `i ∈ [j - m, j]` combined with `c_3 = 0` evaluates to `false`,
whereas `(A * X).testBit 3 = true`. -/
theorem eq3_zone2_printed_xor_counterexample :
    let n := 4; let m := 2; let A := 8; let X := 1; let j := 3
    let printedXor :=
      (List.range (j + 1)).foldl
        (fun acc i => if j - m ≤ i then acc ^^ (A.testBit (j - i) && X.testBit i) else acc)
        false
    A < 2 ^ n ∧ X < 2 ^ m ∧ m ≤ j ∧ j < n ∧
      mulCarry A X n m j = 0 ∧
      (printedXor ^^ decide (mulCarry A X n m j % 2 = 1)) = false ∧
      (A * X).testBit j = true := by
  decide

/-! ### Repaired Equations (3): Logical XOR Characterization (§6.1, `main.tex:220-233`) -/

/-- Repaired column-`j` Boolean XOR `⨁_{i < m, 0 ≤ j - i < n} (a_{j-i} ∧ x_i)` for Equations (3)
(`main.tex:228-232`). -/
@[expose] def colXor (A X n m j : ℕ) : Bool :=
  (List.range m).foldl
    (fun acc i =>
      if i ≤ j ∧ j - i < n then acc ^^ (A.testBit (j - i) && X.testBit i) else acc)
    false

/-- Helper relating `foldl` of Boolean XOR over `List.range k` to the parity of a `Finset.range k`
sum of `{0, 1}` values. -/
private theorem foldl_xor_eq_decide_sum_odd (f : ℕ → Bool) (k : ℕ) :
    (List.range k).foldl (fun acc i => acc ^^ f i) false =
      decide ((∑ i ∈ Finset.range k, (f i).toNat) % 2 = 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    have h1 : (∑ i ∈ Finset.range k, (f i).toNat) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases f k <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
    · by_cases hodd : (∑ i ∈ Finset.range k, (f i).toNat) % 2 = 1 <;> simp [hodd]
    · by_cases hodd : (∑ i ∈ Finset.range k, (f i).toNat) % 2 = 1
      · have hmod : ((∑ i ∈ Finset.range k, (f i).toNat) + 1) % 2 = 0 := by omega
        simp [hodd, hmod]
      · have hmod : ((∑ i ∈ Finset.range k, (f i).toNat) + 1) % 2 = 1 := by omega
        simp [hodd, hmod]

/-- `colXor A X n m j` equals the parity `colSum A X n m j % 2 = 1`. -/
theorem colXor_eq_decide_colSum_odd (A X n m j : ℕ) :
    colXor A X n m j = decide (colSum A X n m j % 2 = 1) := by
  let f : ℕ → Bool := fun i =>
    if i ≤ j ∧ j - i < n then A.testBit (j - i) && X.testBit i else false
  have hfold : colXor A X n m j = (List.range m).foldl (fun acc i => acc ^^ f i) false := by
    unfold colXor
    congr 1
    funext acc i
    dsimp only [f]
    split_ifs <;> simp
  have hsum : colSum A X n m j = ∑ i ∈ Finset.range m, (f i).toNat := by
    unfold colSum
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f, bitNat]
    split_ifs with h
    · cases A.testBit (j - i) <;> cases X.testBit i <;> decide
    · rfl
  rw [hfold, hsum, foldl_xor_eq_decide_sum_odd]

/-- **Correctness of Repaired Equations (3) (§6.1, `main.tex:220-233`)**: for `A < 2 ^ n`,
`X < 2 ^ m`, `q ≤ p ≤ m + n`, and `Y < 2 ^ (p - q)`, `modDiv A p q X = Y` holds iff the logical
XOR equations `(colXor j) ⊕ (c_j mod 2) = y_j` hold for all `q ≤ j < p`. -/
theorem modDiv_iff_logicalXorEquations {A X Y n m p q : ℕ} (hA : A < 2 ^ n) (hX : X < 2 ^ m)
    (hq : q ≤ p) (hp : p ≤ m + n) (hY : Y < 2 ^ (p - q)) :
    modDiv A p q X = Y ↔
      ∀ j, q ≤ j → j < p →
        (colXor A X n m j ^^ decide (mulCarry A X n m j % 2 = 1)) = Y.testBit (j - q) := by
  rw [modDiv_iff_colEquations hA hX hq hp hY]
  refine forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [colXor_eq_decide_colSum_odd, mulBit, bitNat]
  have hs : colSum A X n m j % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : mulCarry A X n m j % 2 < 2 := Nat.mod_lt _ (by decide)
  have hadd : (colSum A X n m j + mulCarry A X n m j) % 2 =
      (colSum A X n m j % 2 + mulCarry A X n m j % 2) % 2 := Nat.add_mod _ _ _
  rw [hadd]
  cases Y.testBit (j - q) <;>
    (interval_cases h1 : colSum A X n m j % 2 <;>
      interval_cases h2 : mulCarry A X n m j % 2 <;> decide)

/-! ### NAND Functional Completeness & `𝔽₂` Arithmetization (§6.1, `main.tex:237`) -/

/-- Boolean expression built strictly from variables, constants, and `NAND` gates
(`main.tex:237`). -/
inductive NandExpr (m : ℕ) : Type
  /-- Input Boolean variable `x_i`. -/
  | var (i : Fin m)
  /-- Constant Boolean value. -/
  | const (b : Bool)
  /-- Binary NAND gate `¬ (e₁ ∧ e₂)`. -/
  | nand (e₁ e₂ : NandExpr m)

/-- Boolean evaluation of a `NandExpr`. -/
@[expose] def NandExpr.evalBool {m : ℕ} (v : Fin m → Bool) : NandExpr m → Bool
  | .var i => v i
  | .const b => b
  | .nand e₁ e₂ => !(e₁.evalBool v && e₂.evalBool v)

/-- Boolean-to-`𝔽₂` embedding (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Arithmetization of a `NandExpr` into `MvPolynomial (Fin m) (ZMod 2)` following `main.tex:237`
(`¬ e ↦ 1 - e` and `e₁ ∧ e₂ ↦ e₁ * e₂`, hence `nand e₁ e₂ ↦ 1 - e₁ * e₂`). -/
@[expose] noncomputable def NandExpr.toMvPoly {m : ℕ} :
    NandExpr m → MvPolynomial (Fin m) (ZMod 2)
  | .var i => MvPolynomial.X i
  | .const b => MvPolynomial.C (boolToZMod2 b)
  | .nand e₁ e₂ => 1 - e₁.toMvPoly * e₂.toMvPoly

/-- **Arithmetization Soundness (`main.tex:237`)**: evaluating `e.toMvPoly` over `ZMod 2` agrees
with Boolean evaluation `e.evalBool`. -/
theorem eval_toMvPoly_eq {m : ℕ} (e : NandExpr m) (v : Fin m → Bool) :
    MvPolynomial.eval (fun i => boolToZMod2 (v i)) e.toMvPoly = boolToZMod2 (e.evalBool v) := by
  induction e with
  | var i => simp [NandExpr.toMvPoly, NandExpr.evalBool]
  | const b => simp [NandExpr.toMvPoly, NandExpr.evalBool]
  | nand e₁ e₂ ih₁ ih₂ =>
    simp only [NandExpr.toMvPoly, NandExpr.evalBool, map_sub, map_one, map_mul, ih₁, ih₂]
    cases e₁.evalBool v <;> cases e₂.evalBool v <;> decide

/-- NAND-derived negation `¬ e = nand e e`. -/
@[expose] def NandExpr.not {m : ℕ} (e : NandExpr m) : NandExpr m := .nand e e

/-- NAND-derived conjunction `e₁ ∧ e₂ = ¬ (nand e₁ e₂)`. -/
@[expose] def NandExpr.and {m : ℕ} (e₁ e₂ : NandExpr m) : NandExpr m := .not (.nand e₁ e₂)

/-- NAND-derived disjunction `e₁ ∨ e₂ = nand (¬ e₁) (¬ e₂)`. -/
@[expose] def NandExpr.or {m : ℕ} (e₁ e₂ : NandExpr m) : NandExpr m := .nand (.not e₁) (.not e₂)

/-- Reindexing variables along `Fin m → Fin n`. -/
@[expose] def NandExpr.rename {m n : ℕ} (ρ : Fin m → Fin n) : NandExpr m → NandExpr n
  | .var i => .var (ρ i)
  | .const b => .const b
  | .nand e₁ e₂ => .nand (e₁.rename ρ) (e₂.rename ρ)

private theorem evalBool_rename {m n : ℕ} (ρ : Fin m → Fin n) (e : NandExpr m)
    (v : Fin n → Bool) : (e.rename ρ).evalBool v = e.evalBool (v ∘ ρ) := by
  induction e with
  | var i => rfl
  | const b => rfl
  | nand e₁ e₂ ih₁ ih₂ => simp [NandExpr.rename, NandExpr.evalBool, ih₁, ih₂]

/-- **NAND Functional Completeness (`main.tex:237`)**: every Boolean function
`f : (Fin m → Bool) → Bool` is realized by a `NandExpr m`. -/
theorem exists_nandExpr_eq {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ∃ e : NandExpr m, ∀ v : Fin m → Bool, e.evalBool v = f v := by
  induction m with
  | zero =>
    refine ⟨.const (f Fin.elim0), fun v => ?_⟩
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    simp [NandExpr.evalBool, hv]
  | succ m ih =>
    obtain ⟨e0, he0⟩ := ih (fun w => f (Fin.cons false w))
    obtain ⟨e1, he1⟩ := ih (fun w => f (Fin.cons true w))
    let e : NandExpr (m + 1) :=
      NandExpr.or
        (NandExpr.and (.var 0) (e1.rename Fin.succ))
        (NandExpr.and (NandExpr.not (.var 0)) (e0.rename Fin.succ))
    refine ⟨e, fun v => ?_⟩
    have hv : v = Fin.cons (v 0) (v ∘ Fin.succ) := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    dsimp only [e, NandExpr.or, NandExpr.and, NandExpr.not]
    simp only [NandExpr.evalBool, evalBool_rename, he0, he1]
    conv_rhs => rw [hv]
    cases h0 : v 0 <;> simp

/-! ### Exact `𝔽₂` Multivariate Polynomial System and Degree Analysis (§6.1, `main.tex:239-256`) -/

/-- Unsigned natural value of a Boolean vector `v : Fin m → Bool` (LSB-first). -/
@[expose] def boolVecToNat {m : ℕ} (v : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, (v i).toNat * 2 ^ i.val

/-- `boolVecToNat v < 2 ^ m`. -/
theorem boolVecToNat_lt {m : ℕ} (v : Fin m → Bool) : boolVecToNat v < 2 ^ m := by
  induction m with
  | zero => simp [boolVecToNat]
  | succ m ih =>
    rw [boolVecToNat, Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    have hlt := ih (fun i : Fin m => v i.castSucc)
    have hlast : (v (Fin.last m)).toNat ≤ 1 := by cases v (Fin.last m) <;> decide
    have hprod : (v (Fin.last m)).toNat * 2 ^ m ≤ 1 * 2 ^ m :=
      Nat.mul_le_mul_right (2 ^ m) hlast
    rw [Nat.pow_succ]
    dsimp only [boolVecToNat] at hlt
    omega

/-- Bit `i` of `boolVecToNat v` equals `v i`. -/
theorem testBit_boolVecToNat {m : ℕ} (v : Fin m → Bool) (i : Fin m) :
    (boolVecToNat v).testBit i.val = v i := by
  have h1 : boolVecToNat v = ∑ j ∈ Finset.range m, (if hj : j < m then (v ⟨j, hj⟩).toNat else 0) *
      2 ^ j := by
    rw [boolVecToNat, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have htb := testBit_sum_digits
    (d := fun j => if hj : j < m then (v ⟨j, hj⟩).toNat else 0)
    (fun j hj => by simp only [hj, ↓reduceDIte]; cases v ⟨j, hj⟩ <;> decide) i.isLt
  rw [← h1] at htb
  simp only [i.isLt, ↓reduceDIte] at htb
  cases h : (boolVecToNat v).testBit i.val <;> cases hv : v i <;> simp [h, hv] at htb ⊢

/-- Round-trip: `boolVecToNat (fun i => X.testBit i.val) = X` for `X < 2 ^ m`. -/
theorem boolVecToNat_testBit {m X : ℕ} (hX : X < 2 ^ m) :
    boolVecToNat (fun i : Fin m => X.testBit i.val) = X := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · exact testBit_boolVecToNat (fun i : Fin m => X.testBit i.val) ⟨k, hk⟩
  · rw [Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (boolVecToNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- Embedding an `m`-bit integer `X` into `Fin m → ZMod 2`. -/
@[expose] def natBitsZMod2 (m X : ℕ) : Fin m → ZMod 2 :=
  fun i => boolToZMod2 (X.testBit i.val)

/-- Canonical multilinear indicator polynomial `∏ i, (if a i then X i else 1 - X i)` over
`ZMod 2`. -/
@[expose] noncomputable def boolIndicatorPoly {m : ℕ} (a : Fin m → Bool) :
    MvPolynomial (Fin m) (ZMod 2) :=
  ∏ i : Fin m, if a i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Canonical multilinear ANF polynomial over `ZMod 2` representing a Boolean function `f`. -/
@[expose] noncomputable def boolFunToMvPoly {m : ℕ} (f : (Fin m → Bool) → Bool) :
    MvPolynomial (Fin m) (ZMod 2) :=
  ∑ a : Fin m → Bool, if f a then boolIndicatorPoly a else 0

/-- Evaluating `boolIndicatorPoly a` on `boolToZMod2 ∘ v` gives `1` iff `v = a`, else `0`. -/
theorem eval_boolIndicatorPoly {m : ℕ} (a v : Fin m → Bool) :
    MvPolynomial.eval (fun i => boolToZMod2 (v i)) (boolIndicatorPoly a) =
      if v = a then 1 else 0 := by
  unfold boolIndicatorPoly
  rw [map_prod]
  by_cases hva : v = a
  · subst hva
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hv : v i <;> simp [boolToZMod2, hv]
  · simp only [hva, ↓reduceIte]
    have hex : ∃ i : Fin m, v i ≠ a i := by
      by_contra h
      push Not at h
      exact hva (funext h)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hv : v i <;> cases ha : a i <;> simp [hv, ha, boolToZMod2] at hi ⊢

/-- Evaluating `boolFunToMvPoly f` on `boolToZMod2 ∘ v` equals `boolToZMod2 (f v)`. -/
theorem eval_boolFunToMvPoly {m : ℕ} (f : (Fin m → Bool) → Bool) (v : Fin m → Bool) :
    MvPolynomial.eval (fun i => boolToZMod2 (v i)) (boolFunToMvPoly f) =
      boolToZMod2 (f v) := by
  unfold boolFunToMvPoly
  rw [map_sum]
  have hterm :
      (∑ a : Fin m → Bool,
        MvPolynomial.eval (fun i => boolToZMod2 (v i)) (if f a then boolIndicatorPoly a else 0)) =
        ∑ a : Fin m → Bool, if a = v then boolToZMod2 (f v) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : a = v
    · subst hav
      cases hf : f a
      · simp [boolToZMod2]
      · simp only [↓reduceIte]
        rw [eval_boolIndicatorPoly]
        simp [boolToZMod2]
    · have hne : v ≠ a := Ne.symm hav
      split_ifs with hf
      · simp [eval_boolIndicatorPoly, hne]
      · simp
  rw [hterm, Finset.sum_ite_eq']
  simp

/-- Every canonical multilinear polynomial `boolFunToMvPoly f` has total degree at most `m`. -/
theorem totalDegree_boolFunToMvPoly_le {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (boolFunToMvPoly f).totalDegree ≤ m := by
  unfold boolFunToMvPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro a _
  split_ifs
  · unfold boolIndicatorPoly
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    calc
      ∑ i : Fin m, (if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
          else 1 - MvPolynomial.X i).totalDegree
          ≤ ∑ _i : Fin m, 1 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · rw [MvPolynomial.totalDegree_X]
            · have hsub : (1 - MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2)) =
                  1 + MvPolynomial.X i := by
                rw [sub_eq_add_neg]
                congr 1
                rw [← one_smul (ZMod 2) (MvPolynomial.X i), ← neg_smul,
                  show (-1 : ZMod 2) = 1 by decide]
              rw [hsub]
              refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
              rw [MvPolynomial.totalDegree_X]
      _ = m := by simp
  · simp

/-- Multivariate carry-parity polynomial `F_j(x_0, ..., x_{m-1}) ∈ 𝔽₂[x_0, ..., x_{m-1}]`
corresponding to `c_j mod 2` (§6.1, `main.tex:239-251`). -/
@[expose] noncomputable def carryPoly (A n m j : ℕ) : MvPolynomial (Fin m) (ZMod 2) :=
  boolFunToMvPoly (fun v => decide (mulCarry A (boolVecToNat v) n m j % 2 = 1))

/-- Evaluating `carryPoly A n m j` at the bits of `X < 2 ^ m` returns `(mulCarry A X n m j) % 2`
in `ZMod 2`. -/
theorem eval_carryPoly {A X n m j : ℕ} (hX : X < 2 ^ m) :
    MvPolynomial.eval (natBitsZMod2 m X) (carryPoly A n m j) =
      boolToZMod2 (decide (mulCarry A X n m j % 2 = 1)) := by
  unfold carryPoly natBitsZMod2
  rw [eval_boolFunToMvPoly, boolVecToNat_testBit hX]

/-- Column-`j` multivariate polynomial equation over `𝔽₂` for `ModDivInstance` `I`
(§6.1, `main.tex:239-250`):
`P_j(x) = (∑_{i < m, 0 ≤ j - i < n} a_{j-i} x_i) + F_j(x) + y_{j - q}`. -/
@[expose] noncomputable def modDivPoly (I : ModDivInstance) (j : ℕ) :
    MvPolynomial (Fin I.m) (ZMod 2) :=
  (∑ i : Fin I.m,
      if i.val ≤ j ∧ j - i.val < I.n ∧ I.a.testBit (j - i.val) then MvPolynomial.X i else 0) +
    carryPoly I.a I.n I.m j +
    MvPolynomial.C (boolToZMod2 (I.y.testBit (j - I.q)))

/-- Helper: sum of `ZMod 2` terms equals `boolToZMod2` of the parity of the natural sum. -/
private theorem sum_zmod2_eq_boolToZMod2_colSum (A X n m j : ℕ) :
    (∑ i : Fin m,
        if i.val ≤ j ∧ j - i.val < n ∧ A.testBit (j - i.val)
        then natBitsZMod2 m X i else 0) =
      boolToZMod2 (decide (colSum A X n m j % 2 = 1)) := by
  have hcast :
      (∑ i : Fin m,
          if i.val ≤ j ∧ j - i.val < n ∧ A.testBit (j - i.val)
          then natBitsZMod2 m X i else 0) =
        ((colSum A X n m j : ℕ) : ZMod 2) := by
    rw [colSum, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [natBitsZMod2, bitNat, boolToZMod2]
    by_cases h1 : i.val ≤ j ∧ j - i.val < n
    · simp only [h1, true_and, ↓reduceIte]
      cases A.testBit (j - i.val) <;> cases X.testBit i.val <;> decide
    · have hnot : ¬ (i.val ≤ j ∧ j - i.val < n ∧ A.testBit (j - i.val) = true) := fun h =>
        h1 ⟨h.1, h.2.1⟩
      simp [h1, hnot]
  rw [hcast, ← ZMod.natCast_mod]
  have hlt : colSum A X n m j % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : colSum A X n m j % 2 <;> decide

/-- **Main Theorem (§6.1, `main.tex:237-251`)**: for every `ModDivInstance` `I` with
`I.p ≤ I.m + I.n` and every `m`-bit integer `X < 2 ^ I.m`, `modDiv I.a I.p I.q X = I.y` holds if
and only if `natBitsZMod2 I.m X` is a simultaneous root in `𝔽₂ ^ I.m` of the multivariate
polynomial system `{modDivPoly I j | I.q ≤ j < I.p}`. -/
theorem modDiv_iff_mvPoly_zero (I : ModDivInstance) (hp : I.p ≤ I.m + I.n) {X : ℕ}
    (hX : X < 2 ^ I.m) :
    modDiv I.a I.p I.q X = I.y ↔
      ∀ j, I.q ≤ j → j < I.p → MvPolynomial.eval (natBitsZMod2 I.m X) (modDivPoly I j) = 0 := by
  rw [modDiv_iff_logicalXorEquations I.ha hX (Nat.le_of_lt I.hq) hp I.hy]
  refine forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  unfold modDivPoly
  rw [map_add, map_add, map_sum, eval_carryPoly hX, eval_C]
  have hsum :
      (∑ i : Fin I.m, MvPolynomial.eval (natBitsZMod2 I.m X)
          (if i.val ≤ j ∧ j - i.val < I.n ∧ I.a.testBit (j - i.val)
            then MvPolynomial.X i else 0)) =
        boolToZMod2 (decide (colSum I.a X I.n I.m j % 2 = 1)) := by
    rw [← sum_zmod2_eq_boolToZMod2_colSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hsum, colXor_eq_decide_colSum_odd]
  cases decide (colSum I.a X I.n I.m j % 2 = 1) <;>
    cases decide (mulCarry I.a X I.n I.m j % 2 = 1) <;>
    cases I.y.testBit (j - I.q) <;> decide

/-! ### Degree Analysis & Sharpness for `main.tex:256` -/

/-- Universal multilinear degree upper bound: for EVERY `ModDivInstance` `I` and column `j`,
`(modDivPoly I j).totalDegree ≤ I.m` (hence when `I.q > I.m`, no reduced polynomial in the
system can have degree `≥ I.q`, clarifying `main.tex:256`). -/
theorem totalDegree_modDivPoly_le_m (I : ModDivInstance) (j : ℕ) :
    (modDivPoly I j).totalDegree ≤ I.m := by
  by_cases hm0 : I.m = 0
  · unfold modDivPoly carryPoly
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro i _; exact absurd i.isLt (by omega)
    · simpa [hm0] using totalDegree_boolFunToMvPoly_le
        (fun v : Fin I.m → Bool => decide (mulCarry I.a (boolVecToNat v) I.n I.m j % 2 = 1))
  have hm1 : 1 ≤ I.m := Nat.pos_of_ne_zero hm0
  unfold modDivPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    split_ifs
    · rw [MvPolynomial.totalDegree_X]; exact hm1
    · simp
  · exact totalDegree_boolFunToMvPoly_le _

/-- Sharpness counterexample to the unconditional degree claim at `main.tex:256` ("degrees
superior or equal to parameter `q`"): for an exact `n`-bit power-of-two multiplier
`A = 2 ^ (n - 1)`, all carries vanish identically (`mulCarry = 0`), so every polynomial
`modDivPoly I j` has total degree at most `1` (strictly less than `q` for any `q ≥ 2`). -/
theorem totalDegree_modDivPoly_pow_two_le_one (I : ModDivInstance) (hn : 1 ≤ I.n)
    (hA : I.a = 2 ^ (I.n - 1)) (j : ℕ) :
    (modDivPoly I j).totalDegree ≤ 1 := by
  have hcol_le : ∀ X k, colSum I.a X I.n I.m k ≤ 1 := by
    intro X k
    unfold colSum
    by_cases hkn : I.n - 1 ≤ k ∧ k - (I.n - 1) < I.m
    · have hsingle :
          (∑ i ∈ Finset.range I.m,
            if i ≤ k ∧ k - i < I.n then bitNat I.a (k - i) * bitNat X i else 0) =
            bitNat I.a (I.n - 1) * bitNat X (k - (I.n - 1)) := by
        rw [Finset.sum_eq_single (k - (I.n - 1))]
        · have heq : k - (k - (I.n - 1)) = I.n - 1 := by omega
          have hcond : k - (I.n - 1) ≤ k ∧ I.n - 1 < I.n := by omega
          simp only [heq, hcond, and_self, ↓reduceIte]
        · intro i _ hne
          split_ifs with hc
          · have hneq : k - i ≠ I.n - 1 := by omega
            have htb : I.a.testBit (k - i) = false := by
              rw [hA, Nat.testBit_two_pow]
              exact decide_eq_false (Ne.symm hneq)
            simp [bitNat, htb]
          · rfl
        · intro hnot
          exact absurd (Finset.mem_range.2 hkn.2) hnot
      rw [hsingle]
      have h1 : bitNat I.a (I.n - 1) ≤ 1 := by unfold bitNat; cases I.a.testBit (I.n - 1) <;> decide
      have h2 : bitNat X (k - (I.n - 1)) ≤ 1 := by
        unfold bitNat; cases X.testBit (k - (I.n - 1)) <;> decide
      nlinarith
    · rw [Finset.sum_eq_zero fun i hi => ?_]
      · exact Nat.zero_le 1
      · have him : i < I.m := Finset.mem_range.1 hi
        split_ifs with hc
        · have hneq : k - i ≠ I.n - 1 := by omega
          have htb : I.a.testBit (k - i) = false := by
            rw [hA, Nat.testBit_two_pow]
            exact decide_eq_false (Ne.symm hneq)
          simp [bitNat, htb]
        · rfl
  have hcarry0 : ∀ X k, mulCarry I.a X I.n I.m k = 0 := by
    intro X k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [mulCarry, ih, add_zero]
      have := hcol_le X k
      omega
  have hcarryPoly0 : carryPoly I.a I.n I.m j = 0 := by
    unfold carryPoly boolFunToMvPoly
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hcarry0]
  unfold modDivPoly
  rw [hcarryPoly0, add_zero]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro i _
  split_ifs
  · rw [MvPolynomial.totalDegree_X]
  · simp

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
private theorem finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih => simp [Finset.sum_insert hxt, Finsupp.add_apply, ih]

/-- Helper: a product of linear factors `(X i)` or `(1 - X i)` over `i ∈ t` has zero coefficient
at any monomial `d` with `d x ≠ 0` when `x ∉ t`. -/
private theorem coeff_prod_linear_eq_zero_of_notMem {m : ℕ} (a : Fin m → Bool)
    (t : Finset (Fin m)) {x : Fin m} (hxt : x ∉ t) :
    ∀ d : Fin m →₀ ℕ, d x ≠ 0 →
      (∏ i ∈ t, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
        else 1 - MvPolynomial.X i).coeff d = 0 := by
  induction t using Finset.induction with
  | empty =>
    intro d hdx
    have hd0 : d ≠ 0 := fun h => hdx (by simp [h])
    simp only [Finset.prod_empty, MvPolynomial.coeff_one, hd0.symm, ↓reduceIte]
  | insert y t hyt ih =>
    intro d hdx
    have hxy : x ≠ y := fun h => hxt (h ▸ Finset.mem_insert_self y t)
    have hxt' : x ∉ t := fun h => hxt (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hyt]
    have hX :
        (MvPolynomial.X y *
          ∏ i ∈ t, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
            else 1 - MvPolynomial.X i).coeff d = 0 := by
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hy
      · apply ih hxt'
        have hsub : ((d - Finsupp.single y 1 : Fin m →₀ ℕ) x) = d x := by
          simp [Finsupp.tsub_apply, hxy.symm]
        rw [hsub]
        exact hdx
      · rfl
    by_cases hay : a y = true
    · simp only [hay, ↓reduceIte, hX]
    · simp only [hay, Bool.false_eq_true, ↓reduceIte]
      rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ih hxt' d hdx, hX,
        sub_zero]

/-- Coefficient of a square-free monomial `∏_{i ∈ s} X i` in `boolIndicatorPoly a` over `ZMod 2`:
equals `1` iff every variable outside `s` has `a i = false`, and `0` otherwise. -/
private theorem coeff_squarefree_boolIndicatorPoly {m : ℕ} (s : Finset (Fin m)) (a : Fin m → Bool) :
    (boolIndicatorPoly a).coeff (∑ i ∈ s, Finsupp.single i 1) =
      if ∀ i : Fin m, i ∉ s → a i = false then 1 else 0 := by
  have hgen : ∀ (t : Finset (Fin m)) (u : Finset (Fin m)), u ⊆ t →
      (∏ i ∈ t, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
        else 1 - MvPolynomial.X i).coeff (∑ i ∈ u, Finsupp.single i 1) =
        if ∀ i ∈ t, i ∉ u → a i = false then 1 else 0 := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro u hu
      have hu0 : u = ∅ := Finset.subset_empty.1 hu
      subst hu0
      simp
    | insert x t hxt ih =>
      intro u hu
      rw [Finset.prod_insert hxt]
      by_cases hxu : x ∈ u
      · let u' := u.erase x
        have hu'_sub : u' ⊆ t := by
          intro i hi
          have hmem := hu (Finset.mem_of_mem_erase hi)
          rcases Finset.mem_insert.1 hmem with rfl | ht
          · exact absurd (Finset.mem_erase.1 hi).1 (by simp)
          · exact ht
        have hsum_u : ∑ i ∈ u, Finsupp.single i 1 =
            Finsupp.single x 1 + ∑ i ∈ u', Finsupp.single i 1 := by
          rw [← Finset.add_sum_erase u _ hxu]
        have hnotx : (∑ i ∈ u', Finsupp.single i 1) x = 0 := by
          rw [finsupp_sum_apply]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne : i ≠ x := (Finset.mem_erase.1 hi).1
          simp [hne]
        have hcoeff_step :
            ((if a x then (MvPolynomial.X x : MvPolynomial (Fin m) (ZMod 2))
              else 1 - MvPolynomial.X x) *
              ∏ i ∈ t, if a i then MvPolynomial.X i else 1 - MvPolynomial.X i).coeff
                (Finsupp.single x 1 + ∑ i ∈ u', Finsupp.single i 1) =
              (∏ i ∈ t, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
                else 1 - MvPolynomial.X i).coeff (∑ i ∈ u', Finsupp.single i 1) := by
          by_cases hax : a x = true
          · simp only [hax, ↓reduceIte, MvPolynomial.coeff_X_mul]
          · simp only [hax, Bool.false_eq_true, ↓reduceIte]
            rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
              MvPolynomial.coeff_X_mul]
            have hzero :
                (∏ i ∈ t, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
                  else 1 - MvPolynomial.X i).coeff
                    (Finsupp.single x 1 + ∑ i ∈ u', Finsupp.single i 1) = 0 :=
              coeff_prod_linear_eq_zero_of_notMem a t hxt _ (by simp)
            rw [hzero, zero_sub]
            exact CharTwo.neg_eq _
        rw [hsum_u, hcoeff_step, ih u' hu'_sub]
        have hiff : (∀ i ∈ t, i ∉ u' → a i = false) ↔ (∀ i ∈ insert x t, i ∉ u → a i = false) := by
          constructor
          · intro h i hi hiu
            rcases Finset.mem_insert.1 hi with rfl | hit
            · exact absurd hxu hiu
            · exact h i hit (fun hmem => hiu (Finset.mem_of_mem_erase hmem))
          · intro h i hit hiu'
            have hne : i ≠ x := fun heq => hxt (heq ▸ hit)
            exact h i (Finset.mem_insert_of_mem hit) (fun hmem => hiu' (Finset.mem_erase.2 ⟨hne,
              hmem⟩))
        simp only [hiff]
      · have hu_sub : u ⊆ t := by
          intro i hi
          rcases Finset.mem_insert.1 (hu hi) with rfl | hit
          · exact absurd hi hxu
          · exact hit
        have hnotx : (∑ i ∈ u, Finsupp.single i 1) x = 0 := by
          rw [finsupp_sum_apply]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne : i ≠ x := fun heq => hxu (heq ▸ hi)
          simp [hne]
        have hXzero :
            (MvPolynomial.X x *
              ∏ i ∈ t, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))
                else 1 - MvPolynomial.X i).coeff (∑ i ∈ u, Finsupp.single i 1) = 0 := by
          rw [MvPolynomial.coeff_X_mul']
          have hnotmem : x ∉ (∑ i ∈ u, Finsupp.single i 1).support :=
            Finsupp.notMem_support_iff.2 hnotx
          simp [hnotmem]
        by_cases hax : a x = true
        · simp only [hax, ↓reduceIte]
          rw [hXzero]
          have hnot : ¬ ∀ i ∈ insert x t, i ∉ u → a i = false := by
            intro h
            have := h x (Finset.mem_insert_self x t) hxu
            rw [hax] at this; contradiction
          simp only [hnot, ↓reduceIte]
        · simp only [hax, Bool.false_eq_true, ↓reduceIte]
          rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hXzero, sub_zero,
            ih u hu_sub]
          have haxf : a x = false := Bool.eq_false_iff.2 hax
          have hiff : (∀ i ∈ t, i ∉ u → a i = false) ↔ (∀ i ∈ insert x t, i ∉ u → a i = false) := by
            constructor
            · intro h i hi hiu
              rcases Finset.mem_insert.1 hi with rfl | hit
              · exact haxf
              · exact h i hit hiu
            · intro h i hit hiu
              exact h i (Finset.mem_insert_of_mem hit) hiu
          simp only [hiff]
  simpa [boolIndicatorPoly] using hgen Finset.univ s (Finset.subset_univ s)

/-- Möbius coefficient formula over `ZMod 2`: the coefficient of `∏_{i ∈ s} X i` in
`boolFunToMvPoly f` equals the parity (in `ZMod 2`) of the number of Boolean assignments
supported inside `s` on which `f` evaluates to `true`. -/
theorem coeff_squarefree_boolFunToMvPoly {m : ℕ} (f : (Fin m → Bool) → Bool)
    (s : Finset (Fin m)) :
    (boolFunToMvPoly f).coeff (∑ i ∈ s, Finsupp.single i 1) =
      (((Finset.univ.filter fun a : Fin m → Bool =>
          (∀ i, i ∉ s → a i = false) ∧ f a = true).card : ℕ) : ZMod 2) := by
  unfold boolFunToMvPoly
  change (MvPolynomial.coeffAddMonoidHom (∑ i ∈ s, Finsupp.single i 1))
    (∑ a : Fin m → Bool, if f a then boolIndicatorPoly a else 0) = _
  rw [map_sum]
  have h1 :
      (∑ a : Fin m → Bool,
        (MvPolynomial.coeffAddMonoidHom (∑ i ∈ s, Finsupp.single i 1))
          (if f a then boolIndicatorPoly a else 0)) =
        ∑ a : Fin m → Bool,
          if (∀ i, i ∉ s → a i = false) ∧ f a = true then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hfa : f a = true
    · simp only [hfa, ↓reduceIte, and_true, MvPolynomial.coeffAddMonoidHom_apply,
        coeff_squarefree_boolIndicatorPoly]
    · simp only [hfa, Bool.false_eq_true, ↓reduceIte, map_zero, and_false]
  rw [h1, Finset.sum_boole]

/-- Helper for degree achievability: for `A = 2 ^ (n - 1) + 3` and `2 ≤ k ≤ m < n`, for any
`X < 2 ^ k`, the column carry `mulCarry A X n m k` equals `(X + 2 * (X % 2 ^ (k - 1))) / 2 ^ k`,
which lies in `{0, 1}`. -/
private theorem mulCarry_pow_two_add_three {n m k X : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    (hmn : m < n) (hX : X < 2 ^ k) :
    mulCarry (2 ^ (n - 1) + 3) X n m k = (X + 2 * (X % 2 ^ (k - 1))) / 2 ^ k ∧
      mulCarry (2 ^ (n - 1) + 3) X n m k ≤ 1 := by
  have hA_bit : ∀ r < k, bitNat (2 ^ (n - 1) + 3) r = if r = 0 ∨ r = 1 then 1 else 0 := by
    intro r hr
    have hrn : r < n - 1 := by omega
    have hpow : 2 ^ (n - 1) = (2 * 2 ^ (n - 1 - r - 1)) * 2 ^ r := by
      have : n - 1 = (1 + (n - 1 - r - 1)) + r := by omega
      conv_lhs => rw [this, Nat.pow_add, Nat.pow_add, pow_one]
    have htb_eq : (2 ^ (n - 1) + 3).testBit r = (3 : ℕ).testBit r := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, add_comm, hpow,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.add_mul_mod_self_left]
    simp only [bitNat, htb_eq]
    match r with
    | 0 => decide
    | 1 => decide
    | r + 2 =>
      have h3lt : 3 < 2 ^ (r + 2) := by
        calc
          3 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [Nat.testBit_lt_two_pow h3lt]
  have hcol_eq : ∀ j < k,
      colSum (2 ^ (n - 1) + 3) X n m j =
        bitNat X j + if j = 0 then 0 else bitNat X (j - 1) := by
    intro j hj
    rw [colSum_zone1 (2 ^ (n - 1) + 3) X (by omega) (by omega)]
    cases j with
    | zero =>
      simp [hA_bit 0 (by omega)]
    | succ j =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest :
          (∑ i ∈ Finset.range j, bitNat (2 ^ (n - 1) + 3) (j + 1 - i) * bitNat X i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i < j := Finset.mem_range.1 hi
        have hr : j + 1 - i < k := by omega
        rw [hA_bit (j + 1 - i) hr]
        have hnot : ¬ (j + 1 - i = 0 ∨ j + 1 - i = 1) := by omega
        simp [hnot]
      rw [hrest, zero_add]
      have h0 : bitNat (2 ^ (n - 1) + 3) 0 = 1 := by simpa using hA_bit 0 (by omega)
      have h1 : bitNat (2 ^ (n - 1) + 3) 1 = 1 := by simpa using hA_bit 1 (by omega)
      have hsub1 : j + 1 - j = 1 := by omega
      have hsub0 : j + 1 - (j + 1) = 0 := by omega
      rw [hsub1, hsub0, h1, h0, one_mul, one_mul, add_comm]
      simp
  have hsum_col :
      (∑ j ∈ Finset.range k, colSum (2 ^ (n - 1) + 3) X n m j * 2 ^ j) =
        X + 2 * (X % 2 ^ (k - 1)) := by
    have h1 :
        (∑ j ∈ Finset.range k, colSum (2 ^ (n - 1) + 3) X n m j * 2 ^ j) =
          (∑ j ∈ Finset.range k, bitNat X j * 2 ^ j) +
            ∑ j ∈ Finset.range k, (if j = 0 then 0 else bitNat X (j - 1)) * 2 ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcol_eq j (Finset.mem_range.1 hj), add_mul]
    rw [h1, sum_bitNat_mul_two_pow hX]
    congr 1
    have hk_succ : k = (k - 1) + 1 := by omega
    rw [hk_succ, Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_mul, add_zero,
      Nat.add_sub_cancel]
    have h2 :
        (∑ j ∈ Finset.range (k - 1), bitNat X j * 2 ^ (j + 1)) =
          2 * ∑ j ∈ Finset.range (k - 1), bitNat (X % 2 ^ (k - 1)) j * 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k - 1 := Finset.mem_range.1 hj
      have htb : bitNat (X % 2 ^ (k - 1)) j = bitNat X j := by
        simp [bitNat, Nat.testBit_mod_two_pow, hjk]
      rw [htb, Nat.pow_succ]
      ring
    rw [h2, sum_bitNat_mul_two_pow (Nat.mod_lt X (Nat.two_pow_pos (k - 1)))]
  have hinv := sum_mulBit_add_carry (2 ^ (n - 1) + 3) X n m k
  rw [hsum_col] at hinv
  have hsum_lt : (∑ j ∈ Finset.range k, mulBit (2 ^ (n - 1) + 3) X n m j * 2 ^ j) < 2 ^ k := by
    have hle :
        (∑ j ∈ Finset.range k, mulBit (2 ^ (n - 1) + 3) X n m j * 2 ^ j) ≤
          ∑ j ∈ Finset.range k, 1 * 2 ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hb : mulBit (2 ^ (n - 1) + 3) X n m j ≤ 1 := by
        have := Nat.mod_lt (colSum (2 ^ (n - 1) + 3) X n m j +
          mulCarry (2 ^ (n - 1) + 3) X n m j) (by decide : 0 < 2)
        unfold mulBit
        omega
      exact Nat.mul_le_mul_right _ hb
    have hgeom : (∑ j ∈ Finset.range k, 1 * 2 ^ j) = 2 ^ k - 1 := by
      simp only [one_mul]
      have := Nat.geomSum_eq (m := 2) (by decide) k
      simpa using this
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hdiv :
      (X + 2 * (X % 2 ^ (k - 1))) / 2 ^ k = mulCarry (2 ^ (n - 1) + 3) X n m k := by
    rw [← hinv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hsum_lt, zero_add]
  have hbound : X + 2 * (X % 2 ^ (k - 1)) < 2 * 2 ^ k := by
    have hrem : X % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt X (Nat.two_pow_pos _)
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, mul_comm]
    omega
  refine ⟨hdiv.symm, ?_⟩
  rw [← hdiv]
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 hbound)

/-- Counting lemma for degree achievability: for `k ≥ 2`, the number of `X < 2 ^ k` satisfying
`(X + 2 * (X % 2 ^ (k - 1))) / 2 ^ k = 1` is `2 ^ (k - 1) - 1` (which is always odd). -/
private theorem card_carry_three_eq_odd {k : ℕ} (hk2 : 2 ≤ k) :
    ((Finset.range (2 ^ k)).filter (fun X => (X + 2 * (X % 2 ^ (k - 1))) / 2 ^ k = 1)).card =
      2 ^ (k - 1) - 1 := by
  set M := 2 ^ (k - 1)
  have hMpos : 0 < M := Nat.two_pow_pos _
  have h2k : 2 ^ k = 2 * M := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, mul_comm]
  -- Split `X < 2 * M` into `X < M` and `X = M + r` (`r < M`).
  have hpart :
      ((Finset.range (2 * M)).filter (fun X => (X + 2 * (X % M)) / (2 * M) = 1)).card =
        ((Finset.range M).filter (fun r => 2 * M ≤ 3 * r)).card +
          ((Finset.range M).filter (fun r => M ≤ 3 * r)).card := by
    have hrange : Finset.range (2 * M) = Finset.range M ∪ Finset.Ico M (2 * M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M (2 * M)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hrange, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
    congr 1
    · refine congrArg Finset.card (Finset.filter_congr fun r hr => ?_)
      have hrm : r < M := Finset.mem_range.1 hr
      rw [Nat.mod_eq_of_lt hrm]
      have h3r : r + 2 * r = 3 * r := by ring
      rw [h3r]
      have h2Mpos : 0 < 2 * M := by omega
      constructor
      · intro h
        have hge : 1 * (2 * M) ≤ 3 * r := (Nat.le_div_iff_mul_le h2Mpos).1 (by omega)
        omega
      · intro h
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2Mpos).2 (by omega))
        · exact (Nat.le_div_iff_mul_le h2Mpos).2 (by omega)
    · refine Finset.card_bij (fun X _ => X - M) ?_ ?_ ?_
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hX ⊢
        refine ⟨by omega, ?_⟩
        have hmod : X % M = X - M := by
          have hXeq : X = (X - M) + M := by omega
          conv_lhs => rw [hXeq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hX
        have hge : 1 * (2 * M) ≤ X + 2 * (X - M) :=
          (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
        omega
      · intro X₁ hX₁ X₂ hX₂ hEq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hX₁ hX₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨M + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        have hmod : (M + r) % M = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr.1]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hmod]
        have h2Mpos : 0 < 2 * M := by omega
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2Mpos).2 (by omega))
        · exact (Nat.le_div_iff_mul_le h2Mpos).2 (by omega)
  rw [h2k, hpart]
  -- Count `{r < M | 2 * M ≤ 3 * r}` and `{r < M | M ≤ 3 * r}` via the exact remainder `M % 3`.
  have hnotdvd : ¬ 3 ∣ M := by
    intro hdvd
    have hcop : Nat.Coprime 3 (2 ^ (k - 1)) := Nat.Coprime.pow_right (k - 1) (by decide)
    have h1 : 3 ∣ 1 := by
      have := hcop.gcd_eq_one
      exact (Nat.dvd_gcd (dvd_refl 3) hdvd).trans (by rw [this])
    omega
  have hmod3 : M % 3 = 1 ∨ M % 3 = 2 := by
    have hlt := Nat.mod_lt M (by decide : 0 < 3)
    have hne : M % 3 ≠ 0 := fun h0 => hnotdvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  set q := M / 3
  have hM_eq : M = 3 * q + M % 3 := (Nat.div_add_mod M 3).symm
  have hcnt : ∀ c ≤ M, ((Finset.range M).filter (fun r => c ≤ r)).card = M - c := by
    intro c hc
    have heq : (Finset.range M).filter (fun r => c ≤ r) = Finset.Ico c M := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [heq, Nat.card_Ico]
  rcases hmod3 with hm1 | hm2
  · have hf1 : (Finset.range M).filter (fun r => 2 * M ≤ 3 * r) =
        (Finset.range M).filter (fun r => 2 * q + 1 ≤ r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hf2 : (Finset.range M).filter (fun r => M ≤ 3 * r) =
        (Finset.range M).filter (fun r => q + 1 ≤ r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf1, hf2, hcnt (2 * q + 1) (by omega), hcnt (q + 1) (by omega)]
    omega
  · have hf1 : (Finset.range M).filter (fun r => 2 * M ≤ 3 * r) =
        (Finset.range M).filter (fun r => 2 * q + 2 ≤ r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hf2 : (Finset.range M).filter (fun r => M ≤ 3 * r) =
        (Finset.range M).filter (fun r => q + 1 ≤ r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf1, hf2, hcnt (2 * q + 2) (by omega), hcnt (q + 1) (by omega)]
    omega

/-- **Degree Achievability Theorem (§6.1, `main.tex:256`)**: for the exact `n`-bit multiplier
`I.a = 2 ^ (I.n - 1) + 3` with `2 ≤ I.q ≤ I.m < I.n`, every column equation `modDivPoly I j` with
`I.q ≤ j ≤ I.m` has total degree at least `j` (and in particular `≥ I.q`). -/
theorem totalDegree_modDivPoly_pow_two_add_three_ge (I : ModDivInstance)
    (hmn : I.m < I.n) (hA : I.a = 2 ^ (I.n - 1) + 3) {j : ℕ} (hj2 : 2 ≤ j) (hjm : j ≤ I.m) :
    j ≤ (modDivPoly I j).totalDegree := by
  let s : Finset (Fin I.m) := Finset.univ.filter (fun i : Fin I.m => i.val < j)
  have hs_card : s.card = j := by
    have hbij : s.card = (Finset.range j).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      · intro i₁ _ i₂ _ hEq; exact Fin.ext hEq
      · intro r hr
        have hrj : r < j := Finset.mem_range.1 hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrj⟩, rfl⟩
    rw [hbij, Finset.card_range]
  set d : Fin I.m →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1
  have hd_sum : d.sum (fun _ e => e) = j := by
    rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]
    calc
      ∑ x : Fin I.m, d x
          = ∑ x : Fin I.m, ∑ i ∈ s, (Finsupp.single i (1 : ℕ)) x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact finsupp_sum_apply s (fun i => Finsupp.single i 1) x
      _ = ∑ i ∈ s, ∑ x : Fin I.m, (Finsupp.single i (1 : ℕ)) x := Finset.sum_comm
      _ = ∑ _i ∈ s, 1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Finsupp.single_apply]
      _ = j := by rw [Finset.sum_const, smul_eq_mul, mul_one, hs_card]
  -- The linear and constant parts of `modDivPoly I j` have total degree `≤ 1 < j`, so their
  -- coefficient at `d` (degree `j ≥ 2`) is `0`.
  have hlin_deg :
      ((∑ i : Fin I.m,
          if i.val ≤ j ∧ j - i.val < I.n ∧ I.a.testBit (j - i.val)
          then (MvPolynomial.X i : MvPolynomial (Fin I.m) (ZMod 2)) else 0) +
        MvPolynomial.C (boolToZMod2 (I.y.testBit (j - I.q)))).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro i _
    split_ifs
    · rw [MvPolynomial.totalDegree_X]
    · simp
  have hlin_zero :
      ((∑ i : Fin I.m,
          if i.val ≤ j ∧ j - i.val < I.n ∧ I.a.testBit (j - i.val)
          then (MvPolynomial.X i : MvPolynomial (Fin I.m) (ZMod 2)) else 0) +
        MvPolynomial.C (boolToZMod2 (I.y.testBit (j - I.q)))).coeff d = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
    rw [hd_sum] at hle
    omega
  -- Compute `(carryPoly I.a I.n I.m j).coeff d = 1` via the Möbius counting lemma.
  have hcarry_one : (carryPoly I.a I.n I.m j).coeff d = 1 := by
    unfold carryPoly
    rw [coeff_squarefree_boolFunToMvPoly]
    have hbij :
        (Finset.univ.filter fun a : Fin I.m → Bool =>
            (∀ i, i ∉ s → a i = false) ∧
              decide (mulCarry I.a (boolVecToNat a) I.n I.m j % 2 = 1) = true).card =
          ((Finset.range (2 ^ j)).filter
            (fun X => (X + 2 * (X % 2 ^ (j - 1))) / 2 ^ j = 1)).card := by
      refine Finset.card_bij (fun a _ => boolVecToNat a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha ⊢
        have hlt : boolVecToNat a < 2 ^ j := by
          let v' : Fin j → Bool := fun i => a ⟨i.val, by omega⟩
          have heq : boolVecToNat a = boolVecToNat v' := by
            unfold boolVecToNat
            have h1 :
                (∑ i ∈ Finset.range I.m,
                    (if hi : i < I.m then (a ⟨i, hi⟩).toNat else 0) * 2 ^ i) =
                  ∑ i ∈ Finset.range j,
                    (if hi : i < I.m then (a ⟨i, hi⟩).toNat else 0) * 2 ^ i := by
              rw [← Finset.sum_subset (Finset.range_mono hjm)]
              intro i hi hnot
              have him : i < I.m := Finset.mem_range.1 hi
              have hnotj : ¬ i < j := fun h => hnot (Finset.mem_range.2 h)
              have hnotin : (⟨i, him⟩ : Fin I.m) ∉ s := by simp [s, hnotj]
              simp [him, ha.1 ⟨i, him⟩ hnotin]
            calc
              (∑ i : Fin I.m, (a i).toNat * 2 ^ i.val)
                  = ∑ i ∈ Finset.range I.m,
                      (if hi : i < I.m then (a ⟨i, hi⟩).toNat else 0) * 2 ^ i := by
                    rw [← Fin.sum_univ_eq_sum_range]
                    refine Finset.sum_congr rfl fun i _ => by simp
              _ = ∑ i ∈ Finset.range j,
                      (if hi : i < I.m then (a ⟨i, hi⟩).toNat else 0) * 2 ^ i := h1
              _ = ∑ i : Fin j, (v' i).toNat * 2 ^ i.val := by
                    rw [← Fin.sum_univ_eq_sum_range]
                    refine Finset.sum_congr rfl fun i _ => by simp [v',
                      Nat.lt_of_lt_of_le i.isLt hjm]
          rw [heq]
          exact boolVecToNat_lt v'
        have hmc := mulCarry_pow_two_add_three hj2 hjm hmn hlt
        rw [← hA] at hmc
        refine ⟨Finset.mem_range.2 hlt, ?_⟩
        omega
      · intro a₁ _ a₂ _ hEq
        funext i
        rw [← testBit_boolVecToNat a₁ i, ← testBit_boolVecToNat a₂ i, hEq]
      · intro X hX
        simp only [Finset.mem_filter, Finset.mem_range] at hX
        let a : Fin I.m → Bool := fun i => X.testBit i.val
        have hXm : X < 2 ^ I.m := lt_of_lt_of_le hX.1 (Nat.pow_le_pow_right (by decide) hjm)
        have hval : boolVecToNat a = X := boolVecToNat_testBit hXm
        refine ⟨a, ?_, hval⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hval]
        refine ⟨fun i hi => ?_, ?_⟩
        · have hge : j ≤ i.val := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact hi
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hX.1 (Nat.pow_le_pow_right (by decide) hge))
        · have hmc := mulCarry_pow_two_add_three hj2 hjm hmn hX.1
          rw [← hA] at hmc
          omega
    rw [hbij, card_carry_three_eq_odd hj2]
    have h2 : 2 ∣ 2 ^ (j - 1) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    have hpos : 0 < t := by
      have : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _
      omega
    have hodd : (2 ^ (j - 1) - 1) % 2 = 1 := by omega
    rw [← ZMod.natCast_mod, hodd]
    rfl
  have hcoeff_ne : (modDivPoly I j).coeff d ≠ 0 := by
    have hrearr :
        modDivPoly I j =
          carryPoly I.a I.n I.m j +
            ((∑ i : Fin I.m,
                if i.val ≤ j ∧ j - i.val < I.n ∧ I.a.testBit (j - i.val)
                then MvPolynomial.X i else 0) +
              MvPolynomial.C (boolToZMod2 (I.y.testBit (j - I.q)))) := by
      unfold modDivPoly; ring
    rw [hrearr, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcarry_one, hlin_zero, add_zero]
    decide
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hcoeff_ne)
  rwa [hd_sum] at hle

end Papers.arxiv_1508_07756
