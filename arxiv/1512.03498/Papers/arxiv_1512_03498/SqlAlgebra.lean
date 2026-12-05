module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Gahi, Mouhcine Guennoun, Khalil
   El-Khatib, "A Secure Database System using Homomorphic Encryption Schemes", arXiv:1512.03498,
   https://arxiv.org/abs/1512.03498. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Algebraic Semantics of Secured SQL Operations (Section III)

Formalizes the bit-level algebraic circuits for SQL `SELECT`, `UPDATE`, `DELETE`, and `COUNT`
over a relational table from Section III of Gahi, Guennoun, and El-Khatib, *A Secure Database
System using Homomorphic Encryption Schemes* (`arXiv:1512.03498`,
`paper.md`, lines 42–109).

## Main definitions

* `Papers.arxiv_1512_03498.matchIndicator`: the per-record equality indicator
  `I_R = ∏ i, (1 + c i + v i)` over `ZMod 2` (`paper.md:60`).
* `Papers.arxiv_1512_03498.prefixMatchCount`: the running match count
  `S_R = ∑_{j ≤ R} I_j` (`paper.md:68`, correcting the bound-variable typo `I_R` to `I_j`).
* `Papers.arxiv_1512_03498.nthMatchIndicator`: the `n`-th matching-record indicator
  `I'_R = I_R * ∏ i, (1 + η i + S_{R,i})` (`paper.md:73`), parameterized by counter bit-width
  `countBits`.
* `Papers.arxiv_1512_03498.maskedRecord`, `Papers.arxiv_1512_03498.selectRecord`:
  record masking `R' = I'_R * R` (`paper.md:79`) and summation `R_S = ∑ R'` (`paper.md:92`).
* `Papers.arxiv_1512_03498.updateTable`, `Papers.arxiv_1512_03498.deleteTable`:
  blind `UPDATE` (`R' = (1 + I_R) * R + I_R * U`, `paper.md:101`) and `DELETE`
  (`R' = (1 + I_R) * R`, `paper.md:107`).
* `Papers.arxiv_1512_03498.incBits`, `Papers.arxiv_1512_03498.incZMod2`:
  ripple-carry binary incrementers realizing the running binary counter `S_R`.

## Main results

* `matchIndicator_eq_one_iff`, `matchIndicator_eq_ite`: `I_R = 1` iff column `c` matches `v`.
* `nthMatchIndicator_eq_one_iff`, `nthMatchIndicator_unique`: under `m < 2 ^ countBits` and
  `n < 2 ^ countBits`, `I'_R = 1` iff `R` is the unique `n`-th (1-indexed) matching record.
* `maskedRecord_eq`, `selectRecord_eq_nthMatch`, `selectRecord_eq_zero_of_no_nthMatch`,
  `selectRecord_eq_matchingRows_getD`: exact correctness of blind `SELECT`.
* `updateTable_eq`, `deleteTable_eq`: exact correctness of blind `UPDATE` and `DELETE`.
* `incBits_natToBitString`, `prefixSumZMod2_eq_natToBits`: exact binary counter semantics.
* `literal_prefixSum_typo_counterexample`, `literal_colWidth_counter_overflow_counterexample`:
  compiling counterexamples documenting the index typo in `paper.md:68` and counter-width
  overflow when `countBits = colWidth` with `m ≥ 2 ^ colWidth` in `paper.md:73`.
-/

public section

namespace Papers.arxiv_1512_03498

open Cslib

/-! ### Bit-level conversions between `Bool` and `ZMod 2` -/

/-- Embed a Boolean bit into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Extract a Boolean bit from `ZMod 2` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Convert a `Cslib.BitString w` (`Fin w → Bool`) to a bit-vector over `ZMod 2`. -/
@[expose] def bitStringToZMod2 {w : ℕ} (x : BitString w) : Fin w → ZMod 2 :=
  fun i ↦ boolToZMod2 (x i)

/-- Convert a bit-vector over `ZMod 2` to a `Cslib.BitString w`. -/
@[expose] def zmod2ToBitString {w : ℕ} (x : Fin w → ZMod 2) : BitString w :=
  fun i ↦ zmod2ToBool (x i)

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := rfl

@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := rfl

/-- Converting the zero vector over `ZMod 2` to a `BitString` yields all `false`. -/
@[simp] theorem zmod2ToBitString_zero {w : ℕ} :
    zmod2ToBitString (0 : Fin w → ZMod 2) = fun _ ↦ false := rfl

/-- Coordinatewise characterization of `zmod2ToBitString`. -/
theorem zmod2ToBitString_coord {w : ℕ} (x : Fin w → ZMod 2) (i : Fin w) :
    zmod2ToBitString x i = zmod2ToBool (x i) := rfl

/-- `zmod2ToBool` is a left inverse to `boolToZMod2`. -/
@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

/-- `boolToZMod2` is a left inverse to `zmod2ToBool`. -/
@[simp] theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- `boolToZMod2` is injective. -/
theorem boolToZMod2_injective : Function.Injective boolToZMod2 :=
  Function.LeftInverse.injective zmod2ToBool_boolToZMod2

/-- `boolToZMod2` maps Boolean XOR to addition in `ZMod 2`. -/
theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` maps Boolean AND to multiplication in `ZMod 2`. -/
theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `boolToZMod2` maps Boolean NOT to adding `1` in `ZMod 2`. -/
theorem boolToZMod2_not (a : Bool) :
    boolToZMod2 (!a) = 1 + boolToZMod2 a := by
  cases a <;> decide

/-- `zmod2ToBitString` is a left inverse to `bitStringToZMod2`. -/
@[simp] theorem zmod2ToBitString_bitStringToZMod2 {w : ℕ} (x : BitString w) :
    zmod2ToBitString (bitStringToZMod2 x) = x := by
  funext i
  exact zmod2ToBool_boolToZMod2 (x i)

/-- `bitStringToZMod2` is a left inverse to `zmod2ToBitString`. -/
@[simp] theorem bitStringToZMod2_zmod2ToBitString {w : ℕ} (x : Fin w → ZMod 2) :
    bitStringToZMod2 (zmod2ToBitString x) = x := by
  funext i
  exact boolToZMod2_zmod2ToBool (x i)

/-- `bitStringToZMod2` is injective. -/
theorem bitStringToZMod2_injective {w : ℕ} : Function.Injective (@bitStringToZMod2 w) :=
  Function.LeftInverse.injective zmod2ToBitString_bitStringToZMod2

/-- `zmod2ToBool` maps addition in `ZMod 2` to Boolean XOR. -/
theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = (zmod2ToBool x ^^ zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- `zmod2ToBool` maps multiplication in `ZMod 2` to Boolean AND. -/
theorem zmod2ToBool_mul (x y : ZMod 2) :
    zmod2ToBool (x * y) = (zmod2ToBool x && zmod2ToBool y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Binary representation and ripple-carry increment -/

/-- Little-endian `k`-bit Boolean representation of a natural number `n` (modulo `2 ^ k`). -/
@[expose] def natToBitString (k n : ℕ) : BitString k :=
  fun i ↦ n.testBit i.val

/-- The `k`-bit Boolean representation of `0` is all `false`. -/
@[simp] theorem natToBitString_zero (k : ℕ) (i : Fin k) : natToBitString k 0 i = false := by
  simp [natToBitString]

/-- Little-endian `k`-bit representation of a natural number `n` over `ZMod 2`. -/
@[expose] def natToBits (k n : ℕ) : Fin k → ZMod 2 :=
  fun i ↦ boolToZMod2 (n.testBit i.val)

/-- `natToBits` is `bitStringToZMod2` applied to `natToBitString`. -/
theorem natToBits_eq_bitStringToZMod2 (k n : ℕ) :
    natToBits k n = bitStringToZMod2 (natToBitString k n) := rfl

/-- Two natural numbers strictly below `2 ^ k` have equal `k`-bit representations iff they are
equal. -/
theorem natToBitString_eq_iff {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    natToBitString k x = natToBitString k y ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · exact congrFun h ⟨i, hi⟩
    · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy hpow)]
  · intro h
    subst h
    rfl

/-- `ZMod 2` version of `natToBitString_eq_iff`. -/
theorem natToBits_eq_iff {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    natToBits k x = natToBits k y ↔ x = y := by
  rw [natToBits_eq_bitStringToZMod2, natToBits_eq_bitStringToZMod2,
    bitStringToZMod2_injective.eq_iff, natToBitString_eq_iff hx hy]

/-- Carry bits of a `k`-bit ripple-carry increment of `a` by a single bit `b`. -/
@[expose] def incCarry {k : ℕ} (a : BitString k) (b : Bool) : Fin (k + 1) → Bool :=
  Fin.induction b (fun i c ↦ a i && c)

/-- Result bits of a `k`-bit ripple-carry increment of `a` by a single bit `b` (mod `2 ^ k`). -/
@[expose] def incBits {k : ℕ} (a : BitString k) (b : Bool) : BitString k :=
  fun i ↦ a i ^^ incCarry a b i.castSucc

@[simp] theorem incCarry_zero {k : ℕ} (a : BitString k) (b : Bool) :
    incCarry a b 0 = b := rfl

@[simp] theorem incCarry_succ {k : ℕ} (a : BitString k) (b : Bool) (i : Fin k) :
    incCarry a b i.succ = (a i && incCarry a b i.castSucc) := rfl

/-- Coordinatewise characterization of `incBits`. -/
theorem incBits_coord {k : ℕ} (a : BitString k) (b : Bool) (i : Fin k) :
    incBits a b i = (a i ^^ incCarry a b i.castSucc) := rfl

private theorem incCarry_shift {k : ℕ} (a : BitString (k + 1)) (b : Bool) (i : Fin (k + 1)) :
    incCarry a b i.succ = incCarry (fun j : Fin k ↦ a j.succ) (a 0 && b) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [incCarry_succ, incCarry_succ, show j.succ.castSucc = j.castSucc.succ from rfl, ih]

private theorem testBit_zero_add_bool (x : ℕ) (b : Bool) :
    (x + if b then 1 else 0).testBit 0 = (x.testBit 0 ^^ b) := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.testBit_zero, Bool.xor_true]
    by_cases h : x % 2 = 1
    · have h2 : (x + 1) % 2 = 0 := by omega
      simp [h, h2]
    · have h1 : x % 2 = 0 := by omega
      have h2 : (x + 1) % 2 = 1 := by omega
      simp [h1, h2]

private theorem div_two_add_bool (x : ℕ) (b : Bool) :
    (x + if b then 1 else 0) / 2 = x / 2 + if (x.testBit 0 && b) then 1 else 0 := by
  cases b
  · simp
  · simp only [↓reduceIte, Bool.and_true, Nat.testBit_zero]
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

/-- Ripple-carry increment computes exact binary addition modulo `2 ^ k`. -/
theorem incBits_natToBitString (k x : ℕ) (b : Bool) :
    incBits (natToBitString k x) b = natToBitString k (x + if b then 1 else 0) := by
  induction k generalizing x b with
  | zero =>
    funext i
    exact i.elim0
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [incBits, Fin.castSucc_zero, incCarry_zero, natToBitString, Fin.val_zero]
      exact (testBit_zero_add_bool x b).symm
    · have hshift : (fun t : Fin k ↦ natToBitString (k + 1) x t.succ) =
          natToBitString k (x / 2) := by
        funext t
        simp [natToBitString, Nat.testBit_succ]
      have hcarry : incCarry (natToBitString (k + 1) x) b j.succ.castSucc =
          incCarry (natToBitString k (x / 2)) (x.testBit 0 && b) j.castSucc := by
        rw [show j.succ.castSucc = j.castSucc.succ from rfl, incCarry_shift, hshift]
        rfl
      have hstep := congrFun (ih (x / 2) (x.testBit 0 && b)) j
      simp only [incBits, natToBitString, Fin.val_succ, Nat.testBit_succ,
        div_two_add_bool] at hstep ⊢
      rw [hcarry, ← hstep]

/-- Carry bits of the `k`-bit ripple-carry increment over `ZMod 2`. -/
@[expose] def incCarryZMod2 {k : ℕ} (a : Fin k → ZMod 2) (b : ZMod 2) : Fin (k + 1) → ZMod 2 :=
  Fin.induction b (fun i c ↦ a i * c)

/-- Result bits of the `k`-bit ripple-carry increment over `ZMod 2`. -/
@[expose] def incZMod2 {k : ℕ} (a : Fin k → ZMod 2) (b : ZMod 2) : Fin k → ZMod 2 :=
  fun i ↦ a i + incCarryZMod2 a b i.castSucc

@[simp] theorem incCarryZMod2_zero {k : ℕ} (a : Fin k → ZMod 2) (b : ZMod 2) :
    incCarryZMod2 a b 0 = b := rfl

@[simp] theorem incCarryZMod2_succ {k : ℕ} (a : Fin k → ZMod 2) (b : ZMod 2) (i : Fin k) :
    incCarryZMod2 a b i.succ = a i * incCarryZMod2 a b i.castSucc := rfl

/-- `incCarryZMod2` corresponds to `incCarry` under `boolToZMod2`. -/
theorem incCarryZMod2_bitStringToZMod2 {k : ℕ} (a : BitString k) (b : Bool) (i : Fin (k + 1)) :
    incCarryZMod2 (bitStringToZMod2 a) (boolToZMod2 b) i = boolToZMod2 (incCarry a b i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [incCarryZMod2_succ, incCarry_succ, bitStringToZMod2, ih, boolToZMod2_and]

/-- `incZMod2` corresponds to `incBits` under `bitStringToZMod2`. -/
theorem incZMod2_bitStringToZMod2 {k : ℕ} (a : BitString k) (b : Bool) :
    incZMod2 (bitStringToZMod2 a) (boolToZMod2 b) = bitStringToZMod2 (incBits a b) := by
  funext i
  simp only [incZMod2, incBits, bitStringToZMod2, incCarryZMod2_bitStringToZMod2, boolToZMod2_xor]

/-- `incZMod2` on `natToBits k x` computes the `k`-bit representation of `x + ZMod.val b`. -/
theorem incZMod2_natToBits (k x : ℕ) (b : ZMod 2) :
    incZMod2 (natToBits k x) b = natToBits k (x + ZMod.val b) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · change incZMod2 (bitStringToZMod2 (natToBitString k x)) (boolToZMod2 false) =
      bitStringToZMod2 (natToBitString k (x + 0))
    rw [incZMod2_bitStringToZMod2, incBits_natToBitString]
    rfl
  · change incZMod2 (bitStringToZMod2 (natToBitString k x)) (boolToZMod2 true) =
      bitStringToZMod2 (natToBitString k (x + 1))
    rw [incZMod2_bitStringToZMod2, incBits_natToBitString]
    rfl

/-! ### Section III: Match Indicator, Prefix Counter, SELECT, UPDATE, and DELETE -/

/-- Extract the queried column bits `c` from row `r` of table `T` via bit-index map `col`. -/
@[expose] def colBits {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (r : Fin m) : Fin colWidth → ZMod 2 :=
  fun i ↦ T r (col i)

/-- Sub-circuit 1 (`paper.md:60`): match indicator `I_R = ∏_{i < size} (1 ⊕ c_i ⊕ v_i)` over
`ZMod 2`. -/
@[expose] def matchIndicator {colWidth : ℕ} (c v : Fin colWidth → ZMod 2) : ZMod 2 :=
  ∏ i : Fin colWidth, (1 + c i + v i)

/-- Product expansion of `matchIndicator`. -/
theorem matchIndicator_eq_prod {colWidth : ℕ} (c v : Fin colWidth → ZMod 2) :
    matchIndicator c v = ∏ i : Fin colWidth, (1 + c i + v i) := rfl

/-- Single-bit XNOR factor `1 + a + b` in `ZMod 2` equals `1` iff `a = b`, and `0` otherwise. -/
theorem xnor_zmod2_eq_ite (a b : ZMod 2) : 1 + a + b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- `I_R = 1` if and only if the column bit-vector `c` equals the search criterion `v`
(`paper.md:62`). -/
theorem matchIndicator_eq_one_iff {colWidth : ℕ} (c v : Fin colWidth → ZMod 2) :
    matchIndicator c v = 1 ↔ c = v := by
  constructor
  · intro h
    funext i
    by_contra hne
    have hfactor : 1 + c i + v i = 0 := by
      rw [xnor_zmod2_eq_ite]
      simp [hne]
    have hzero : matchIndicator c v = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hfactor
    rw [hzero] at h
    exact absurd h (by decide)
  · intro h
    subst h
    simp only [matchIndicator]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [xnor_zmod2_eq_ite]
      simp

/-- `I_R = 0` if and only if `c ≠ v` (`paper.md:62`). -/
theorem matchIndicator_eq_zero_iff {colWidth : ℕ} (c v : Fin colWidth → ZMod 2) :
    matchIndicator c v = 0 ↔ c ≠ v := by
  rcases zmod2_eq_zero_or_one (matchIndicator c v) with h0 | h1
  · simp [h0, ← matchIndicator_eq_one_iff]
  · have hcv : c = v := (matchIndicator_eq_one_iff c v).mp h1
    rw [h1]
    simp [hcv]

/-- Closed-form characterization `I_R = if c = v then 1 else 0` (`paper.md:62`). -/
theorem matchIndicator_eq_ite {colWidth : ℕ} (c v : Fin colWidth → ZMod 2) :
    matchIndicator c v = if c = v then 1 else 0 := by
  split_ifs with h
  · exact (matchIndicator_eq_one_iff c v).mpr h
  · exact (matchIndicator_eq_zero_iff c v).mpr h

/-- The integer value `ZMod.val (matchIndicator c v)` is `1` if `c = v` and `0` otherwise. -/
theorem matchIndicator_val_eq_ite {colWidth : ℕ} (c v : Fin colWidth → ZMod 2) :
    ZMod.val (matchIndicator c v) = if c = v then 1 else 0 := by
  rw [matchIndicator_eq_ite]
  split_ifs <;> rfl

/-- Sub-circuit 2 running match count (`paper.md:68`, with the bound-index correction `I_j`
for `I_R`): `S_R = ∑_{j ≤ R} I_j` as a natural number. -/
@[expose] def prefixMatchCount {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· ≤ r), ZMod.val (matchIndicator (colBits T col j) v)

/-- Sum expansion of `prefixMatchCount`. -/
theorem prefixMatchCount_eq_sum {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    prefixMatchCount T col v r =
      ∑ j ∈ Finset.univ.filter (· ≤ r), ZMod.val (matchIndicator (colBits T col j) v) := rfl

/-- Total number of rows in table `T` matching `c = v` (SQL `COUNT`, `paper.md:183`). -/
@[expose] def countMatches {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) : ℕ :=
  ∑ j : Fin m, ZMod.val (matchIndicator (colBits T col j) v)

/-- `countMatches` equals the cardinality of the set of matching row indices. -/
theorem countMatches_eq_card {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) :
    countMatches T col v = (Finset.univ.filter fun j ↦ colBits T col j = v).card := by
  simp only [countMatches, matchIndicator_val_eq_ite, Finset.sum_boole, Nat.cast_id]

/-- `prefixMatchCount` equals the number of matching rows at index `≤ r`. -/
theorem prefixMatchCount_eq_card {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    prefixMatchCount T col v r =
      ((Finset.univ.filter (· ≤ r)).filter fun j ↦ colBits T col j = v).card := by
  simp only [prefixMatchCount, matchIndicator_val_eq_ite, Finset.sum_boole, Nat.cast_id]

/-- `prefixMatchCount` at row `r` is at most `r.val + 1`. -/
theorem prefixMatchCount_le_succ {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    prefixMatchCount T col v r ≤ r.val + 1 := by
  rw [prefixMatchCount_eq_card]
  calc
    ((Finset.univ.filter (· ≤ r)).filter fun j ↦ colBits T col j = v).card
        ≤ (Finset.univ.filter (· ≤ r)).card := Finset.card_filter_le _ _
    _ = r.val + 1 := by
      have h : Finset.univ.filter (· ≤ r) = Finset.Iic r := by
        ext j
        simp
      rw [h, Fin.card_Iic]

/-- `prefixMatchCount` is bounded above by the total number of matches `countMatches`. -/
theorem prefixMatchCount_le_countMatches {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    prefixMatchCount T col v r ≤ countMatches T col v :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- `prefixMatchCount` is bounded above by the number of rows `m`. -/
theorem prefixMatchCount_le_rows {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    prefixMatchCount T col v r ≤ m :=
  le_trans (prefixMatchCount_le_succ T col v r) r.isLt

/-- `prefixMatchCount` is monotone in the row index `r`. -/
theorem prefixMatchCount_mono {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) {r₁ r₂ : Fin m} (h : r₁ ≤ r₂) :
    prefixMatchCount T col v r₁ ≤ prefixMatchCount T col v r₂ := by
  apply Finset.sum_le_sum_of_subset
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans hj h

/-- If `r₁ < r₂` and row `r₂` matches, then `prefixMatchCount` strictly increases from `r₁` to
`r₂`. -/
theorem prefixMatchCount_lt_of_lt_of_match {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) {r₁ r₂ : Fin m}
    (hlt : r₁ < r₂) (hmatch : colBits T col r₂ = v) :
    prefixMatchCount T col v r₁ < prefixMatchCount T col v r₂ := by
  have hsub : Finset.univ.filter (· ≤ r₁) ⊆ (Finset.univ.filter (· ≤ r₂)).erase r₂ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
    exact ⟨ne_of_lt (lt_of_le_of_lt hj hlt), le_of_lt (lt_of_le_of_lt hj hlt)⟩
  have hr₂_mem : r₂ ∈ Finset.univ.filter (· ≤ r₂) := by simp
  have hsplit : prefixMatchCount T col v r₂ =
      (∑ j ∈ (Finset.univ.filter (· ≤ r₂)).erase r₂,
        ZMod.val (matchIndicator (colBits T col j) v)) +
      ZMod.val (matchIndicator (colBits T col r₂) v) := by
    rw [prefixMatchCount, Finset.sum_erase_add _ _ hr₂_mem]
  have hval : ZMod.val (matchIndicator (colBits T col r₂) v) = 1 := by
    rw [matchIndicator_val_eq_ite]
    simp [hmatch]
  have hle : prefixMatchCount T col v r₁ ≤
      ∑ j ∈ (Finset.univ.filter (· ≤ r₂)).erase r₂,
        ZMod.val (matchIndicator (colBits T col j) v) :=
    Finset.sum_le_sum_of_subset hsub
  omega

/-- If row `r` matches, then `prefixMatchCount T col v r ≥ 1`. -/
theorem one_le_prefixMatchCount_of_match {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) {r : Fin m}
    (hmatch : colBits T col r = v) :
    1 ≤ prefixMatchCount T col v r := by
  have hr_mem : r ∈ Finset.univ.filter (· ≤ r) := by simp
  have hle : ZMod.val (matchIndicator (colBits T col r) v) ≤ prefixMatchCount T col v r :=
    Finset.single_le_sum (f := fun j ↦ ZMod.val (matchIndicator (colBits T col j) v))
      (fun _ _ ↦ Nat.zero_le _) hr_mem
  rw [matchIndicator_val_eq_ite] at hle
  simpa [hmatch] using hle

/-- Iterative `countBits`-bit binary running match counter over `ZMod 2`, initialized to `0` and
incremented by `I_j` at each row `j = 0, …, r`. -/
@[expose] def prefixSumZMod2 {m w colWidth : ℕ} (countBits : ℕ) (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) :
    (k : ℕ) → k ≤ m → (Fin countBits → ZMod 2)
  | 0, _ => fun _ ↦ 0
  | k + 1, hk =>
    incZMod2 (prefixSumZMod2 countBits T col v k (Nat.le_of_succ_le hk))
      (matchIndicator (colBits T col ⟨k, hk⟩) v)

private theorem prefixMatchCount_zero {m w colWidth : ℕ} (hm : 0 < m)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) :
    prefixMatchCount T col v ⟨0, hm⟩ = ZMod.val (matchIndicator (colBits T col ⟨0, hm⟩) v) := by
  have h : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin m)) = {⟨0, hm⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_iff_val_le_val]
    omega
  rw [prefixMatchCount, h, Finset.sum_singleton]

private theorem prefixMatchCount_succ_step {m w colWidth : ℕ}
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2)
    (k : ℕ) (hk : k + 1 < m) :
    prefixMatchCount T col v ⟨k + 1, hk⟩ =
      prefixMatchCount T col v ⟨k, Nat.lt_of_succ_lt hk⟩ +
        ZMod.val (matchIndicator (colBits T col ⟨k + 1, hk⟩) v) := by
  have hmem : (⟨k + 1, hk⟩ : Fin m) ∈ Finset.univ.filter (· ≤ (⟨k + 1, hk⟩ : Fin m)) := by simp
  have herase : (Finset.univ.filter (· ≤ (⟨k + 1, hk⟩ : Fin m))).erase ⟨k + 1, hk⟩ =
      Finset.univ.filter (· ≤ (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, Fin.le_iff_val_le_val]
    omega
  rw [prefixMatchCount, ← Finset.sum_erase_add _ _ hmem, herase]
  rfl

/-- `prefixSumZMod2` at step `r.val + 1` computes the exact `countBits`-bit binary representation
of `prefixMatchCount T col v r`. -/
theorem prefixSumZMod2_eq_natToBits {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2)
    (r : Fin m) :
    prefixSumZMod2 countBits T col v (r.val + 1) r.isLt =
      natToBits countBits (prefixMatchCount T col v r) := by
  rcases r with ⟨rval, hr⟩
  induction rval with
  | zero =>
    simp only [prefixSumZMod2, prefixMatchCount_zero hr]
    have hzero : (fun _ : Fin countBits ↦ (0 : ZMod 2)) = natToBits countBits 0 := by
      funext i
      simp [natToBits]
    rw [hzero, incZMod2_natToBits, Nat.zero_add]
  | succ k ih =>
    change incZMod2 (prefixSumZMod2 countBits T col v (k + 1) (Nat.lt_of_succ_lt hr))
        (matchIndicator (colBits T col ⟨k + 1, hr⟩) v) =
      natToBits countBits (prefixMatchCount T col v ⟨k + 1, hr⟩)
    rw [ih (Nat.lt_of_succ_lt hr), incZMod2_natToBits, prefixMatchCount_succ_step T col v k hr]

/-- Specification of "`r` is the `n`-th (1-indexed) record in `T` matching `c = v`". -/
@[expose] def IsNthMatch {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (n : ℕ) (r : Fin m) : Prop :=
  colBits T col r = v ∧ prefixMatchCount T col v r = n

/-- `IsNthMatch` is decidable. -/
instance instDecidableIsNthMatch {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (n : ℕ) (r : Fin m) :
    Decidable (IsNthMatch T col v n r) :=
  inferInstanceAs (Decidable (colBits T col r = v ∧ prefixMatchCount T col v r = n))

/-- At most one row in `T` is the `n`-th matching record. -/
theorem isNthMatch_unique {m w colWidth : ℕ} {T : Fin m → Fin w → ZMod 2}
    {col : Fin colWidth → Fin w} {v : Fin colWidth → ZMod 2} {n : ℕ} {r₁ r₂ : Fin m}
    (h₁ : IsNthMatch T col v n r₁) (h₂ : IsNthMatch T col v n r₂) : r₁ = r₂ := by
  have hc₁ : prefixMatchCount T col v r₁ = n := h₁.2
  have hc₂ : prefixMatchCount T col v r₂ = n := h₂.2
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have := prefixMatchCount_lt_of_lt_of_match T col v hlt h₂.1
    omega
  · exact heq
  · have := prefixMatchCount_lt_of_lt_of_match T col v hgt h₁.1
    omega

/-- No row is the `0`-th (1-indexed) matching record. -/
theorem not_isNthMatch_zero {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    ¬ IsNthMatch T col v 0 r := by
  intro ⟨hmatch, hcount⟩
  have := one_le_prefixMatchCount_of_match T col v hmatch
  omega

/-- The ordered list of matching row indices in `T`, corresponding to relational
`SELECT * FROM T WHERE c = v`. -/
@[expose] def matchingRows {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) : List (Fin m) :=
  (List.finRange m).filter fun r ↦ decide (colBits T col r = v)

private theorem matchingRows_length_take {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    (((List.finRange m).take (r.val + 1)).filter fun j ↦ decide (colBits T col j = v)).length =
      prefixMatchCount T col v r := by
  rw [prefixMatchCount_eq_card]
  have hnodup : ((List.finRange m).take (r.val + 1)).Nodup :=
    (List.nodup_finRange m).sublist (List.take_sublist _ _)
  have hfilt_nodup :
      (((List.finRange m).take (r.val + 1)).filter
        fun j ↦ decide (colBits T col j = v)).Nodup :=
    hnodup.filter _
  rw [← List.toFinset_card_of_nodup hfilt_nodup]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmem, hcol⟩
    refine ⟨?_, hcol⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨idx, hidx, hget⟩ := hmem
    have hidx' : idx < r.val + 1 := by
      have := List.length_take_le (r.val + 1) (List.finRange m)
      omega
    have hget' : ((List.finRange m).take (r.val + 1))[idx] = ⟨idx, by omega⟩ := by
      simp [List.getElem_take]
    have hjeq : (⟨idx, by omega⟩ : Fin m) = j := hget'.symm.trans hget
    rw [← hjeq]
    exact Fin.le_iff_val_le_val.mpr (show idx ≤ r.val by omega)
  · rintro ⟨hle, hcol⟩
    refine ⟨?_, hcol⟩
    rw [List.mem_iff_getElem]
    refine ⟨j.val, ?_, ?_⟩
    · rw [List.length_take, List.length_finRange]
      have := Fin.le_iff_val_le_val.mp hle
      omega
    · simp [List.getElem_take]

private theorem matchingRows_getElem_of_isNthMatch {m w colWidth : ℕ}
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2)
    {n : ℕ} {r : Fin m} (h : IsNthMatch T col v n r) :
    (matchingRows T col v)[n - 1]? = some r := by
  have hcnt : prefixMatchCount T col v r = n := h.2
  have h1 : 1 ≤ n := by
    have := one_le_prefixMatchCount_of_match T col v h.1
    omega
  have hsplit : List.finRange m =
      (List.finRange m).take r.val ++ r :: (List.finRange m).drop (r.val + 1) := by
    have h1' : (List.finRange m).take r.val ++ (List.finRange m).drop r.val = List.finRange m :=
      List.take_append_drop r.val (List.finRange m)
    have hdrop : (List.finRange m).drop r.val = r :: (List.finRange m).drop (r.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    rw [← hdrop, h1']
  have htake_succ : (List.finRange m).take (r.val + 1) = (List.finRange m).take r.val ++ [r] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  have hlen_prefix :
      (((List.finRange m).take r.val).filter fun j ↦ decide (colBits T col j = v)).length =
        n - 1 := by
    have htot := matchingRows_length_take T col v r
    rw [htake_succ, List.filter_append, List.length_append, hcnt] at htot
    simp only [List.filter_cons, h.1, decide_true, ↓reduceIte, List.filter_nil,
      List.length_cons, List.length_nil] at htot
    omega
  rw [matchingRows, hsplit, List.filter_append, List.filter_cons]
  simp only [h.1, decide_true, ↓reduceIte]
  rw [List.getElem?_append_right (by omega), hlen_prefix, Nat.sub_self]
  rfl

/-- `IsNthMatch T col v n r` holds (for `1 ≤ n`) iff `r` is the `(n - 1)`-th element of the
filtered list `matchingRows T col v`. -/
theorem matchingRows_getElem?_eq_some_iff {m w colWidth : ℕ}
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2)
    {n : ℕ} (hn : 1 ≤ n) (r : Fin m) :
    (matchingRows T col v)[n - 1]? = some r ↔ IsNthMatch T col v n r := by
  constructor
  · intro hget
    have hr_mem : r ∈ matchingRows T col v := List.mem_of_getElem? hget
    have hcol : colBits T col r = v := by
      simp only [matchingRows, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hr_mem
      exact hr_mem
    have hself := matchingRows_getElem_of_isNthMatch T col v (n := prefixMatchCount T col v r)
      ⟨hcol, rfl⟩
    have hnodup : (matchingRows T col v).Nodup := (List.nodup_finRange m).filter _
    have hlt1 : n - 1 < (matchingRows T col v).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      simp at hget
    have hlt2 : prefixMatchCount T col v r - 1 < (matchingRows T col v).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hself
      simp at hself
    rw [List.getElem?_eq_getElem hlt1] at hget
    rw [List.getElem?_eq_getElem hlt2] at hself
    have heq_elem : (matchingRows T col v)[n - 1] =
        (matchingRows T col v)[prefixMatchCount T col v r - 1] := by
      rw [Option.some.inj hget, Option.some.inj hself]
    have hidx_eq : n - 1 = prefixMatchCount T col v r - 1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp heq_elem
    have h1' : 1 ≤ prefixMatchCount T col v r := one_le_prefixMatchCount_of_match T col v hcol
    exact ⟨hcol, by omega⟩
  · exact matchingRows_getElem_of_isNthMatch T col v

/-- Sub-circuit 2 (`paper.md:73`): second index
`I'_R = I_R * ∏_{i < countBits} (1 ⊕ η_i ⊕ S_{R,i})` over `ZMod 2`. -/
@[expose] def nthMatchIndicator {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (n : ℕ) (r : Fin m) : ZMod 2 :=
  matchIndicator (colBits T col r) v *
    matchIndicator (natToBits countBits n) (natToBits countBits (prefixMatchCount T col v r))

/-- Product formula for `nthMatchIndicator`. -/
theorem nthMatchIndicator_eq_mul {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (n : ℕ) (r : Fin m) :
    nthMatchIndicator countBits T col v n r =
      matchIndicator (colBits T col r) v *
        matchIndicator (natToBits countBits n)
          (natToBits countBits (prefixMatchCount T col v r)) := rfl

/-- Whenever `m < 2 ^ countBits` and `n < 2 ^ countBits`, `I'_R = 1` iff `R` is the `n`-th
(1-indexed) matching record (`paper.md:75`). -/
theorem nthMatchIndicator_eq_one_iff {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (r : Fin m) :
    nthMatchIndicator countBits T col v n r = 1 ↔ IsNthMatch T col v n r := by
  have hS : prefixMatchCount T col v r < 2 ^ countBits :=
    lt_of_le_of_lt (prefixMatchCount_le_rows T col v r) hm
  simp only [nthMatchIndicator, matchIndicator_eq_ite, natToBits_eq_iff hn hS]
  by_cases h1 : colBits T col r = v
  · by_cases h2 : n = prefixMatchCount T col v r
    · simp [h1, h2, IsNthMatch]
    · simp [h1, h2, IsNthMatch, Ne.symm h2]
  · simp [h1, IsNthMatch]

/-- Whenever `m < 2 ^ countBits` and `n < 2 ^ countBits`, `I'_R = 0` iff `R` is not the `n`-th
matching record (`paper.md:75`). -/
theorem nthMatchIndicator_eq_zero_iff {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (r : Fin m) :
    nthMatchIndicator countBits T col v n r = 0 ↔ ¬ IsNthMatch T col v n r := by
  rcases zmod2_eq_zero_or_one (nthMatchIndicator countBits T col v n r) with h0 | h1
  · simp [h0, ← nthMatchIndicator_eq_one_iff countBits T col v hm hn r]
  · have hm' := (nthMatchIndicator_eq_one_iff countBits T col v hm hn r).mp h1
    rw [h1]
    simp [hm']

/-- Closed form `I'_R = if IsNthMatch T col v n r then 1 else 0`. -/
theorem nthMatchIndicator_eq_ite {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (r : Fin m) :
    nthMatchIndicator countBits T col v n r =
      if IsNthMatch T col v n r then 1 else 0 := by
  split_ifs with h
  · exact (nthMatchIndicator_eq_one_iff countBits T col v hm hn r).mpr h
  · exact (nthMatchIndicator_eq_zero_iff countBits T col v hm hn r).mpr h

/-- At most one record `r` satisfies `I'_r = 1`. -/
theorem nthMatchIndicator_unique {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    {r₁ r₂ : Fin m}
    (h₁ : nthMatchIndicator countBits T col v n r₁ = 1)
    (h₂ : nthMatchIndicator countBits T col v n r₂ = 1) : r₁ = r₂ :=
  isNthMatch_unique
    ((nthMatchIndicator_eq_one_iff countBits T col v hm hn r₁).mp h₁)
    ((nthMatchIndicator_eq_one_iff countBits T col v hm hn r₂).mp h₂)

/-- For `n = 0`, `I'_R = 0` for every row `R`. -/
theorem nthMatchIndicator_zero {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (hm : m < 2 ^ countBits) (r : Fin m) :
    nthMatchIndicator countBits T col v 0 r = 0 :=
  (nthMatchIndicator_eq_zero_iff countBits T col v hm (Nat.two_pow_pos countBits) r).mpr
    (not_isNthMatch_zero T col v r)

/-- Sub-circuit 3 masking (`paper.md:79`): `R' = I'_R * R` bit-wise over `ZMod 2`. -/
@[expose] def maskedRecord {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (n : ℕ) (r : Fin m) : Fin w → ZMod 2 :=
  fun j ↦ nthMatchIndicator countBits T col v n r * T r j

/-- Coordinatewise formula for `maskedRecord`. -/
theorem maskedRecord_coord {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (n : ℕ) (r : Fin m) (j : Fin w) :
    maskedRecord countBits T col v n r j = nthMatchIndicator countBits T col v n r * T r j := rfl

/-- Exact characterization of the masked table `T'` (`paper.md:84–87`): `R' = R` if `R` is the
`n`-th matching record, and `0` otherwise. -/
theorem maskedRecord_eq {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (r : Fin m) :
    maskedRecord countBits T col v n r =
      if IsNthMatch T col v n r then T r else 0 := by
  funext j
  simp only [maskedRecord, nthMatchIndicator_eq_ite countBits T col v hm hn r]
  split_ifs <;> simp

/-- Sub-circuit 3 summation (`paper.md:92`): `R_S = ∑_{R' ∈ T'} R'` bit-wise over `ZMod 2`. -/
@[expose] def selectRecord {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (n : ℕ) : Fin w → ZMod 2 :=
  fun j ↦ ∑ r : Fin m, maskedRecord countBits T col v n r j

/-- Coordinatewise sum formula for `selectRecord`. -/
theorem selectRecord_coord {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) (n : ℕ) (j : Fin w) :
    selectRecord countBits T col v n j = ∑ r : Fin m, maskedRecord countBits T col v n r j := rfl

/-- **SELECT retrieval theorem (`paper.md:90–93`)**: if row `r₀` is the `n`-th matching record
and `m, n < 2 ^ countBits`, then `selectRecord` returns `T r₀`. -/
theorem selectRecord_eq_nthMatch {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    {r₀ : Fin m} (hmatch : IsNthMatch T col v n r₀) :
    selectRecord countBits T col v n = T r₀ := by
  funext j
  simp only [selectRecord]
  rw [Finset.sum_eq_single r₀]
  · rw [maskedRecord_eq countBits T col v hm hn r₀]
    simp [hmatch]
  · intro r _ hne
    have hnot : ¬ IsNthMatch T col v n r := fun hr ↦ hne (isNthMatch_unique hr hmatch)
    rw [maskedRecord_eq countBits T col v hm hn r]
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ r₀) hnot

/-- **SELECT zero-output theorem (`paper.md:95`)**: if no record is the `n`-th match (in
particular if no record matches, `n = 0`, or fewer than `n` records match), `selectRecord`
returns the all-zero record `0`. -/
theorem selectRecord_eq_zero_of_no_nthMatch {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hm : m < 2 ^ countBits) (hn : n < 2 ^ countBits)
    (hnone : ∀ r : Fin m, ¬ IsNthMatch T col v n r) :
    selectRecord countBits T col v n = 0 := by
  funext j
  simp only [selectRecord, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [maskedRecord_eq countBits T col v hm hn r]
  simp [hnone r]

/-- Direct correspondence between `selectRecord` and list-filtered SQL `SELECT * FROM T WHERE c = v`
(`matchingRows`). -/
theorem selectRecord_eq_matchingRows_getD {m w colWidth : ℕ} (countBits : ℕ)
    (T : Fin m → Fin w → ZMod 2) (col : Fin colWidth → Fin w)
    (v : Fin colWidth → ZMod 2) {n : ℕ} (hn1 : 1 ≤ n) (hm : m < 2 ^ countBits)
    (hn : n < 2 ^ countBits) :
    selectRecord countBits T col v n =
      ((matchingRows T col v)[n - 1]?).elim 0 T := by
  cases hget : (matchingRows T col v)[n - 1]? with
  | none =>
    simp only [Option.elim_none]
    apply selectRecord_eq_zero_of_no_nthMatch countBits T col v hm hn
    intro r hr
    have hsome := (matchingRows_getElem?_eq_some_iff T col v hn1 r).mpr hr
    rw [hget] at hsome
    simp at hsome
  | some r₀ =>
    simp only [Option.elim_some]
    exact selectRecord_eq_nthMatch countBits T col v hm hn
      ((matchingRows_getElem?_eq_some_iff T col v hn1 r₀).mp hget)

/-- **UPDATE circuit (`paper.md:101`)**: `R' = (1 + I_R) * R + I_R * U` bit-wise over `ZMod 2`. -/
@[expose] def updateTable {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2)
    (U : Fin w → ZMod 2) : Fin m → Fin w → ZMod 2 :=
  fun r j ↦ (1 + matchIndicator (colBits T col r) v) * T r j +
    matchIndicator (colBits T col r) v * U j

/-- Coordinatewise formula for `updateTable`. -/
theorem updateTable_coord {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2)
    (U : Fin w → ZMod 2) (r : Fin m) (j : Fin w) :
    updateTable T col v U r j =
      (1 + matchIndicator (colBits T col r) v) * T r j +
        matchIndicator (colBits T col r) v * U j := rfl

/-- **UPDATE correctness theorem (`paper.md:99–103`)**: matching rows are replaced by `U`, and
non-matching rows are preserved unchanged. -/
theorem updateTable_eq {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (U : Fin w → ZMod 2) (r : Fin m) :
    updateTable T col v U r = if colBits T col r = v then U else T r := by
  funext j
  simp only [updateTable, matchIndicator_eq_ite]
  split_ifs with h
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]
  · simp

/-- **DELETE circuit (`paper.md:107`)**: `R' = (1 + I_R) * R` bit-wise over `ZMod 2`. -/
@[expose] def deleteTable {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) : Fin m → Fin w → ZMod 2 :=
  fun r j ↦ (1 + matchIndicator (colBits T col r) v) * T r j

/-- Coordinatewise formula for `deleteTable`. -/
theorem deleteTable_coord {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) (j : Fin w) :
    deleteTable T col v r j = (1 + matchIndicator (colBits T col r) v) * T r j := rfl

/-- **DELETE correctness theorem (`paper.md:105–108`)**: matching rows are replaced by `0`, and
non-matching rows are preserved unchanged. -/
theorem deleteTable_eq {m w colWidth : ℕ} (T : Fin m → Fin w → ZMod 2)
    (col : Fin colWidth → Fin w) (v : Fin colWidth → ZMod 2) (r : Fin m) :
    deleteTable T col v r = if colBits T col r = v then 0 else T r := by
  funext j
  simp only [deleteTable, matchIndicator_eq_ite]
  split_ifs with h
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]
  · simp

/-! ### Source-Note Counterexamples (Case 1) -/

/-- Counterexample for the summation-index typo in `paper.md:68` (`∑_{i ≤ R} I_R` instead of
`∑_{i ≤ R} I_i`): on a 2-row table where row 0 does not match and row 1 matches, the literal
sum `∑_{i ≤ 1} I_1` evaluates to `2 ≠ 1`, so row 1 is not identified as the 1st match. -/
theorem literal_prefixSum_typo_counterexample :
    ∃ (T : Fin 2 → Fin 2 → ZMod 2) (col : Fin 1 → Fin 2) (v : Fin 1 → ZMod 2),
      IsNthMatch T col v 1 1 ∧
      (∑ _i ∈ Finset.univ.filter (· ≤ (1 : Fin 2)),
        ZMod.val (matchIndicator (colBits T col 1) v)) ≠ 1 := by
  refine ⟨fun r _ ↦ if r = 1 then 1 else 0, fun _ ↦ 0, fun _ ↦ 1, ?_, ?_⟩
  · constructor
    · funext i
      simp [colBits]
    · decide
  · decide

/-- Counterexample for reusing the column width `size` as the counter width in `paper.md:73`
without requiring `m < 2 ^ size`: for `colWidth = 1`, `m = 3` matching rows, and `n = 1`,
the literal `countBits = 1` indicator sets `I'_r = 1` on both row 0 (`S_0 = 1`) and row 2
(`S_2 = 3 ≡ 1 mod 2`), so `selectRecord` returns `T 0 + T 2 ≠ T 0`. -/
theorem literal_colWidth_counter_overflow_counterexample :
    ∃ (T : Fin 3 → Fin 2 → ZMod 2) (col : Fin 1 → Fin 2) (v : Fin 1 → ZMod 2),
      IsNthMatch T col v 1 0 ∧
      ¬ IsNthMatch T col v 1 2 ∧
      nthMatchIndicator 1 T col v 1 0 = 1 ∧
      nthMatchIndicator 1 T col v 1 2 = 1 ∧
      selectRecord 1 T col v 1 ≠ T 0 := by
  let T : Fin 3 → Fin 2 → ZMod 2 := fun r j ↦
    if j = 0 then 1 else if r = 2 then 1 else 0
  let col : Fin 1 → Fin 2 := fun _ ↦ 0
  let v : Fin 1 → ZMod 2 := fun _ ↦ 1
  refine ⟨T, col, v, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · funext i
      simp [T, col, v, colBits]
    · decide
  · intro h
    have hcount : prefixMatchCount T col v 2 = 3 := by decide
    have h2 := h.2
    omega
  · decide
  · decide
  · intro h
    have h1 := congrFun h 1
    revert h1
    decide

end Papers.arxiv_1512_03498
