module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marghny H. Mohamed, Yousef B. Mahdy, Wafaa
   Abd El-Wahed Shaban, "Confidential Algorithm for Golden Cryptography Using Haar Wavelet",
   arXiv:1501.03617, https://arxiv.org/abs/1501.03617. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations and Golden Matrices (Section I.B)

Formalization of Section I.B (Equations (1)–(14)) of `arXiv:1501.03617`
(*Confidential Algorithm for Golden Cryptography Using Haar Wavelet*):
Fibonacci numbers and the `2 × 2` Q-matrix powers and inverses, Stakhov's generalized
`(p + 1) × (p + 1)` Fibonacci `Q_p`-matrices and their integer powers, and second-order
Fibonacci-type matrices instantiated at the Lucas and ELC sequences.

## Main definitions

* `Papers.arxiv_1501_03617.fibQMatrix`, `fibQUnit`, `fibQPower`, `fibQInvFormula`:
  the Fibonacci `Q`-matrix (Eq. (3)), its unit witness, power formula (Eq. (4)), and inverse
  formula (Eq. (5)).
* `Papers.arxiv_1501_03617.genFibQMatrix`, `genFibQUnit`, `pFib`, `genFibQPowerFormula`:
  the generalized `(p + 1) × (p + 1)` Fibonacci matrix `Q_p` (Eqs. (6), (8)), two-sided
  `p`-Fibonacci sequence, and general power matrix `Q_p^n`.
* `Papers.arxiv_1501_03617.fibTypeSeq`, `fibTypeMatrix`, `fibTypeInvMatrix`:
  general second-order Fibonacci-type sequence `a_{n+1} = a_n + a_{n-1}`, associated `2 × 2`
  golden matrix, and closed-form inverse.
* `Papers.arxiv_1501_03617.lucas`, `lucasMatrix`, `lucasInvMatrix`, `paperLucasEq11`,
  `paperLucasEq12`: Lucas sequence (Eq. (9)), matrix (Eq. (10)), exact inverse, and the literal
  Eqs. (11)–(12) expressions from the source paper.
* `Papers.arxiv_1501_03617.elc`, `elcMatrix`, `elcInvMatrix`:
  ELC sequence (`E_0 = 8`, `E_1 = 14`), matrix (Eq. (13)), and inverse formula (Eq. (14)).

## Main results

* `fibQUnit_zpow_eq_fibQPower`: Eq. (4) for all `n : ℤ`.
* `fibQPower_mul_fibQInvFormula`, `fibQInvFormula_eq_zpow_neg`: Eq. (5) for all `n : ℤ`.
* `det_genFibQMatrix`: `det (Q_p) = (-1)^p` for all `p : ℕ`.
* `genFibQUnit_zpow_eq_formula`: exact `Q_p^n` formula in terms of `pFib` for all `p ≥ 1`, `n : ℤ`.
* `det_lucasMatrix`, `lucasMatrix_mul_lucasInvMatrix`: exact determinant `(-1)^(n+1) * 5` and
  inverse for Lucas matrices, plus compiling counterexamples `lucasMatrix_one_ne_paper_eq11` and
  `lucasMatrix_mul_paperLucasEq12_ne_one` documenting the source discrepancies in Eqs. (11)–(12).
* `det_elcMatrix`, `elcMatrix_mul_elcInvMatrix`: Eq. (14) for all `n : ℤ`.
-/

public section

namespace Papers.arxiv_1501_03617

/-! ### Section I.B.1: Fibonacci Numbers and the `2 × 2` Q-Matrix (Eqs. (1)–(5)) -/

/-- Two-sided Fibonacci recurrence relation `F_{n+1} = F_n + F_{n-1}` (Eq. (1), `paper.md:57`). -/
theorem fib_recurrence (n : ℤ) : Int.fib (n + 1) = Int.fib n + Int.fib (n - 1) := by
  have h := Int.fib_add_two (n - 1)
  have h1 : n - 1 + 2 = n + 1 := by ring
  have h2 : n - 1 + 1 = n := by ring
  rw [h1, h2] at h
  linarith

/-- Fibonacci initial conditions `F_1 = 1` and `F_2 = 1` (Eq. (2), `paper.md:63`). -/
theorem fib_initial_conditions : Int.fib 1 = 1 ∧ Int.fib 2 = 1 :=
  ⟨Int.fib_one, Int.fib_two⟩

/-- The `2 × 2` Fibonacci Q-matrix `Q = [[1, 1], [1, 0]]` (Eq. (3), `paper.md:69`). -/
def fibQMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0

@[simp] theorem fibQMatrix_00 (R : Type*) [CommRing R] : fibQMatrix R 0 0 = 1 := by
  simp [fibQMatrix]

@[simp] theorem fibQMatrix_01 (R : Type*) [CommRing R] : fibQMatrix R 0 1 = 1 := by
  simp [fibQMatrix]

@[simp] theorem fibQMatrix_10 (R : Type*) [CommRing R] : fibQMatrix R 1 0 = 1 := by
  simp [fibQMatrix]

@[simp] theorem fibQMatrix_11 (R : Type*) [CommRing R] : fibQMatrix R 1 1 = 0 := by
  simp [fibQMatrix]

/-- The determinant of the Fibonacci Q-matrix is `-1`. -/
@[simp] theorem det_fibQMatrix (R : Type*) [CommRing R] : (fibQMatrix R).det = -1 := by
  rw [Matrix.det_fin_two]
  simp

/-- The Fibonacci Q-matrix is invertible over any commutative ring. -/
theorem isUnit_fibQMatrix (R : Type*) [CommRing R] : IsUnit (fibQMatrix R) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fibQMatrix]
  exact isUnit_one.neg

/-- The Fibonacci Q-matrix bundled as a unit in `Matrix (Fin 2) (Fin 2) R`. -/
noncomputable def fibQUnit (R : Type*) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  (isUnit_fibQMatrix R).unit

@[simp] theorem val_fibQUnit (R : Type*) [CommRing R] :
    ((fibQUnit R : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) = fibQMatrix R :=
  IsUnit.unit_spec (isUnit_fibQMatrix R)

/-- The closed-form `n`-th power matrix `[[F_{n+1}, F_n], [F_n, F_{n-1}]]`
(Eq. (4), `paper.md:76`). -/
def fibQPower (R : Type*) [CommRing R] (n : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (Int.fib (n + 1) : R)
    | 0, 1 => (Int.fib n : R)
    | 1, 0 => (Int.fib n : R)
    | _, _ => (Int.fib (n - 1) : R)

@[simp] theorem fibQPower_00 (R : Type*) [CommRing R] (n : ℤ) :
    fibQPower R n 0 0 = (Int.fib (n + 1) : R) := by
  simp [fibQPower]

@[simp] theorem fibQPower_01 (R : Type*) [CommRing R] (n : ℤ) :
    fibQPower R n 0 1 = (Int.fib n : R) := by
  simp [fibQPower]

@[simp] theorem fibQPower_10 (R : Type*) [CommRing R] (n : ℤ) :
    fibQPower R n 1 0 = (Int.fib n : R) := by
  simp [fibQPower]

@[simp] theorem fibQPower_11 (R : Type*) [CommRing R] (n : ℤ) :
    fibQPower R n 1 1 = (Int.fib (n - 1) : R) := by
  simp [fibQPower]

/-- At `n = 0`, `fibQPower R 0` is the identity matrix. -/
theorem fibQPower_zero (R : Type*) [CommRing R] : fibQPower R 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Left multiplication by `Q` increments the index of `fibQPower`. -/
theorem fibQMatrix_mul_fibQPower (R : Type*) [CommRing R] (n : ℤ) :
    fibQMatrix R * fibQPower R n = fibQPower R (n + 1) := by
  have h1 := congrArg (Int.cast (R := R)) (fib_recurrence (n + 1))
  have h1_idx : n + 1 - 1 = n := by ring
  rw [h1_idx] at h1
  push_cast at h1
  have h2 := congrArg (Int.cast (R := R)) (fib_recurrence n)
  push_cast at h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- Equation (4) (`paper.md:76`): for every integer `n : ℤ`,
`Q^n = [[F_{n+1}, F_n], [F_n, F_{n-1}]]`. -/
theorem fibQUnit_zpow_eq_fibQPower (R : Type*) [CommRing R] (n : ℤ) :
    ((fibQUnit R ^ n : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) =
      fibQPower R n := by
  refine Int.induction_on n ?_ ?_ ?_
  · simp [fibQPower_zero]
  · intro k ih
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Units.val_mul, val_fibQUnit, ih,
      fibQMatrix_mul_fibQPower, add_comm (1 : ℤ) k]
  · intro k ih
    have hstep := fibQMatrix_mul_fibQPower R (-(k : ℤ) - 1)
    have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [hidx, ← ih] at hstep
    have hmul :
        (((fibQUnit R)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) *
          (fibQMatrix R * fibQPower R (-(k : ℤ) - 1)) =
        (((fibQUnit R)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) *
          ((fibQUnit R ^ (-(k : ℤ)) : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) :=
      congrArg _ hstep
    rw [← Matrix.mul_assoc, ← val_fibQUnit, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add] at hmul
    have hexp : (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1 := by ring
    rw [hexp] at hmul
    exact hmul.symm

/-- Natural-number power version of Equation (4): `Q^n = [[F_{n+1}, F_n], [F_n, F_{n-1}]]`. -/
theorem fibQMatrix_pow_eq_fibQPower (R : Type*) [CommRing R] (n : ℕ) :
    (fibQMatrix R) ^ n = fibQPower R n := by
  have h := fibQUnit_zpow_eq_fibQPower R (n : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, val_fibQUnit] at h
  exact h

/-- Cassini's determinant identity for `Q^n`: `det (fibQPower R n) = (-1)^(n.natAbs)`. -/
theorem det_fibQPower (R : Type*) [CommRing R] (n : ℤ) :
    (fibQPower R n).det = (-1 : R) ^ n.natAbs := by
  rw [Matrix.det_fin_two]
  simp only [fibQPower_00, fibQPower_01, fibQPower_10, fibQPower_11]
  have h := congrArg (Int.cast (R := R)) (Int.fib_succ_mul_fib_pred_sub_fib_sq n)
  push_cast at h
  rw [sq] at h
  exact h

/-- Over a field, `(-1 : K) ^ n = (-1 : K) ^ n.natAbs`. -/
private theorem neg_one_zpow_eq_natAbs {K : Type*} [Field K] (n : ℤ) :
    (-1 : K) ^ n = (-1 : K) ^ n.natAbs := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    rw [zpow_natCast]
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast]
    have hsq : ((-1 : K) ^ n.natAbs) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    apply inv_eq_of_mul_eq_one_right
    simpa [sq] using hsq

/-- Explicit inverse formula `Q^{-n}` from Equation (5) (`paper.md:84`). -/
def fibQInvFormula (K : Type*) [Field K] (n : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (Int.fib (n - 1) : K) / (-1 : K) ^ n
    | 0, 1 => -(Int.fib n : K) / (-1 : K) ^ n
    | 1, 0 => -(Int.fib n : K) / (-1 : K) ^ n
    | _, _ => (Int.fib (n + 1) : K) / (-1 : K) ^ n

@[simp] theorem fibQInvFormula_00 (K : Type*) [Field K] (n : ℤ) :
    fibQInvFormula K n 0 0 = (Int.fib (n - 1) : K) / (-1 : K) ^ n := by
  simp [fibQInvFormula]

@[simp] theorem fibQInvFormula_01 (K : Type*) [Field K] (n : ℤ) :
    fibQInvFormula K n 0 1 = -(Int.fib n : K) / (-1 : K) ^ n := by
  simp [fibQInvFormula]

@[simp] theorem fibQInvFormula_10 (K : Type*) [Field K] (n : ℤ) :
    fibQInvFormula K n 1 0 = -(Int.fib n : K) / (-1 : K) ^ n := by
  simp [fibQInvFormula]

@[simp] theorem fibQInvFormula_11 (K : Type*) [Field K] (n : ℤ) :
    fibQInvFormula K n 1 1 = (Int.fib (n + 1) : K) / (-1 : K) ^ n := by
  simp [fibQInvFormula]

/-- Equation (5) (`paper.md:84`): `Q^n * Q^{-n} = I_2` for all `n : ℤ`. -/
theorem fibQPower_mul_fibQInvFormula (K : Type*) [Field K] (n : ℤ) :
    fibQPower K n * fibQInvFormula K n = 1 := by
  have hdet : (Int.fib (n + 1) : K) * (Int.fib (n - 1) : K) -
      (Int.fib n : K) * (Int.fib n : K) = (-1 : K) ^ n := by
    have h := det_fibQPower K n
    rw [Matrix.det_fin_two] at h
    simpa [neg_one_zpow_eq_natAbs] using h
  have hne : (-1 : K) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      fibQPower_00, fibQPower_01, fibQPower_10, fibQPower_11,
      fibQInvFormula_00, fibQInvFormula_01, fibQInvFormula_10, fibQInvFormula_11,
      Matrix.one_apply, ↓reduceIte]
  · field_simp [hne]
    rw [← hdet]
    ring
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    ring
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    ring
  · field_simp [hne]
    rw [← hdet]
    ring

/-- Equation (5) (`paper.md:84`): `Q^{-n} * Q^n = I_2` for all `n : ℤ`. -/
theorem fibQInvFormula_mul_fibQPower (K : Type*) [Field K] (n : ℤ) :
    fibQInvFormula K n * fibQPower K n = 1 := by
  have hcomm : fibQInvFormula K n * fibQPower K n = fibQPower K n * fibQInvFormula K n := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hcomm]
  exact fibQPower_mul_fibQInvFormula K n

/-- Equation (5) (`paper.md:84`) equals the group inverse `(Q^n)^{-1} = Q^{-n}` for all `n : ℤ`. -/
theorem fibQInvFormula_eq_zpow_neg (K : Type*) [Field K] (n : ℤ) :
    fibQInvFormula K n =
      ((fibQUnit K ^ (-n) : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
  have h1 := fibQPower_mul_fibQInvFormula K n
  rw [← fibQUnit_zpow_eq_fibQPower K n] at h1
  have h2 := congrArg
    ((((fibQUnit K ^ (-n) : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K)) * ·) h1
  rw [← Matrix.mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, Matrix.one_mul, Matrix.mul_one] at h2
  exact h2

/-! ### Section I.B.1 (cont.): Generalized Fibonacci `Q_p`-Matrices (Eqs. (6), (8), `Q_p^n`) -/

/-- The generalized `(p + 1) × (p + 1)` Fibonacci matrix `Q_p` (Eqs. (6) and (8),
`paper.md:90-120`). For `p = 0`, `Q_0 = (1)`. For `p ≥ 1`, row `0` has `1` in columns `0` and `1`,
each row `1 ≤ i ≤ p - 1` has `1` in column `i + 1`, and row `p` has `1` in column `0`. -/
def genFibQMatrix (R : Type*) [CommRing R] (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
  Matrix.of fun i j ↦
    if p = 0 then 1
    else if i.val = 0 then (if j.val = 0 ∨ j.val = 1 then 1 else 0)
    else if i.val = p then (if j.val = 0 then 1 else 0)
    else (if j.val = i.val + 1 then 1 else 0)

/-- Explicit verification of `Q_0 = (1)` (Eq. (8), `paper.md:106`). -/
theorem genFibQMatrix_zero (R : Type*) [CommRing R] : genFibQMatrix R 0 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [genFibQMatrix]

/-- Explicit verification of `Q_1 = Q` (Eq. (8), `paper.md:106-109`). -/
theorem genFibQMatrix_one (R : Type*) [CommRing R] : genFibQMatrix R 1 = fibQMatrix R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genFibQMatrix, fibQMatrix]

/-- Explicit verification of `Q_2` entries (Eq. (8), `paper.md:110-113`). -/
theorem genFibQMatrix_two_entries (R : Type*) [CommRing R] :
    genFibQMatrix R 2 0 0 = 1 ∧ genFibQMatrix R 2 0 1 = 1 ∧ genFibQMatrix R 2 0 2 = 0 ∧
    genFibQMatrix R 2 1 0 = 0 ∧ genFibQMatrix R 2 1 1 = 0 ∧ genFibQMatrix R 2 1 2 = 1 ∧
    genFibQMatrix R 2 2 0 = 1 ∧ genFibQMatrix R 2 2 1 = 0 ∧ genFibQMatrix R 2 2 2 = 0 := by
  simp [genFibQMatrix]

/-- Explicit verification of `Q_3` entries (Eq. (8), `paper.md:114-119`). -/
theorem genFibQMatrix_three_entries (R : Type*) [CommRing R] :
    genFibQMatrix R 3 0 0 = 1 ∧ genFibQMatrix R 3 0 1 = 1 ∧
    genFibQMatrix R 3 0 2 = 0 ∧ genFibQMatrix R 3 0 3 = 0 ∧
    genFibQMatrix R 3 1 2 = 1 ∧ genFibQMatrix R 3 2 3 = 1 ∧
    genFibQMatrix R 3 3 0 = 1 ∧ genFibQMatrix R 3 3 3 = 0 := by
  simp [genFibQMatrix]

/-- The determinant of the generalized Fibonacci matrix `Q_p` is `(-1)^p` for all `p : ℕ`. -/
theorem det_genFibQMatrix (R : Type*) [CommRing R] (p : ℕ) :
    (genFibQMatrix R p).det = (-1 : R) ^ p := by
  cases p with
  | zero =>
    rw [genFibQMatrix_zero, Matrix.det_one, pow_zero]
  | succ q =>
    set p := q + 1
    have hp0 : p ≠ 0 := Nat.succ_ne_zero q
    have h0ne : (0 : Fin (p + 1)) ≠ Fin.last p := by
      intro h
      have hval : (0 : ℕ) = p := congrArg Fin.val h
      exact hp0 hval.symm
    let M : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
      (genFibQMatrix R p).updateRow 0
        (genFibQMatrix R p 0 + (-1 : R) • genFibQMatrix R p (Fin.last p))
    have hdet : M.det = (genFibQMatrix R p).det :=
      Matrix.det_updateRow_add_smul_self (genFibQMatrix R p) h0ne (-1 : R)
    rw [← hdet, Matrix.det_succ_column_zero]
    have hcol0 : ∀ i : Fin (p + 1), M i 0 = if i = Fin.last p then 1 else 0 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        simp [M, genFibQMatrix, hp0, h0ne]
      · by_cases hip : i = Fin.last p
        · subst hip
          simp [M, genFibQMatrix, hp0, h0ne.symm]
        · have hivalp : i.val ≠ p := fun h ↦ hip (Fin.ext h)
          simp [M, genFibQMatrix, hp0, hi0, hivalp, hip]
    have hminor : M.submatrix (Fin.last p).succAbove Fin.succ = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_last]
      by_cases hi0 : i = 0
      · subst hi0
        have hic : (0 : Fin p).castSucc = (0 : Fin (p + 1)) := by rfl
        rw [hic]
        simp [M, genFibQMatrix, hp0, Matrix.one_apply, eq_comm]
      · have hic0 : i.castSucc ≠ 0 := fun h ↦ hi0 (Fin.ext (by simpa using congrArg Fin.val h))
        have hival0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hivalp : i.val ≠ p := by omega
        simp only [M, Matrix.updateRow_ne hic0, genFibQMatrix, Matrix.of_apply, hp0, ↓reduceIte,
          Fin.val_castSucc, Fin.val_succ, hival0, hivalp, Matrix.one_apply]
        simp [Fin.ext_iff, eq_comm]
    rw [Finset.sum_eq_single (Fin.last p)]
    · rw [hcol0 (Fin.last p), hminor, Matrix.det_one]
      simp [Fin.val_last]
    · intro i _ hne
      rw [hcol0 i]
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last p)) hmem

/-- Every generalized Fibonacci matrix `Q_p` is invertible over any commutative ring. -/
theorem isUnit_genFibQMatrix (R : Type*) [CommRing R] (p : ℕ) :
    IsUnit (genFibQMatrix R p) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_genFibQMatrix]
  exact (isUnit_one.neg).pow p

/-- The generalized Fibonacci matrix `Q_p` bundled as a unit. -/
noncomputable def genFibQUnit (R : Type*) [CommRing R] (p : ℕ) :
    (Matrix (Fin (p + 1)) (Fin (p + 1)) R)ˣ :=
  (isUnit_genFibQMatrix R p).unit

@[simp] theorem val_genFibQUnit (R : Type*) [CommRing R] (p : ℕ) :
    ((genFibQUnit R p : (Matrix (Fin (p + 1)) (Fin (p + 1)) R)ˣ) :
      Matrix (Fin (p + 1)) (Fin (p + 1)) R) = genFibQMatrix R p :=
  IsUnit.unit_spec (isUnit_genFibQMatrix R p)

/-- Distance measure to the initial interval `[1 - p, 1]` used for well-founded recursion
defining the two-sided `p`-Fibonacci sequence. -/
private def pFibMeasure (p : ℕ) (n : ℤ) : ℕ :=
  if 1 < n then (n - 1).toNat
  else if n < 1 - (p : ℤ) then (1 - (p : ℤ) - n).toNat
  else 0

/-- Two-sided `p`-Fibonacci sequence `F_p(n)` (`p ≥ 1`) satisfying
`F_p(k + 1) = F_p(k) + F_p(k - p)` with `F_p(1) = 1` and `F_p(k) = 0` for `1 - p ≤ k ≤ 0`.
For `p = 0`, defaults to the constant `1` sequence. -/
def pFib (p : ℕ) (n : ℤ) : ℤ :=
  if p = 0 then 1
  else if 1 < n then
    pFib p (n - 1) + pFib p (n - 1 - (p : ℤ))
  else if n < 1 - (p : ℤ) then
    pFib p (n + (p : ℤ) + 1) - pFib p (n + (p : ℤ))
  else if n = 1 then 1
  else 0
termination_by pFibMeasure p n
decreasing_by
  all_goals
    simp only [pFibMeasure]
    split_ifs <;> omega

/-- Value at `n = 1`: `F_p(1) = 1` for all `p ≥ 1`. -/
theorem pFib_one {p : ℕ} (hp : 1 ≤ p) : pFib p 1 = 1 := by
  have hp0 : p ≠ 0 := by omega
  rw [pFib]
  have h2 : ¬ (1 : ℤ) < 1 - (p : ℤ) := by omega
  simp [hp0, h2]

/-- Initial zeros: `F_p(n) = 0` for `1 - p ≤ n ≤ 0` (`p ≥ 1`). -/
theorem pFib_eq_zero_of_mem_Icc {p : ℕ} (hp : 1 ≤ p) {n : ℤ}
    (h1 : 1 - (p : ℤ) ≤ n) (h2 : n ≤ 0) : pFib p n = 0 := by
  have hp0 : p ≠ 0 := by omega
  rw [pFib]
  have hgt : ¬ (1 : ℤ) < n := by omega
  have hlt : ¬ n < 1 - (p : ℤ) := by omega
  have hne : n ≠ 1 := by omega
  simp [hp0, hgt, hlt, hne]

/-- Recurrence relation for the two-sided `p`-Fibonacci sequence:
`F_p(n + 1) = F_p(n) + F_p(n - p)` for all `p ≥ 1` and all `n : ℤ`. -/
theorem pFib_recurrence {p : ℕ} (hp : 1 ≤ p) (n : ℤ) :
    pFib p (n + 1) = pFib p n + pFib p (n - (p : ℤ)) := by
  have hp0 : p ≠ 0 := by omega
  by_cases hgt : 1 < n + 1
  · conv_lhs => rw [pFib]
    simp only [hp0, ↓reduceIte, hgt, add_sub_cancel_right]
  · have hlt : n - (p : ℤ) < 1 - (p : ℤ) := by omega
    have hgt' : ¬ (1 : ℤ) < n - (p : ℤ) := by omega
    have hunf : pFib p (n - (p : ℤ)) =
        pFib p (n - (p : ℤ) + (p : ℤ) + 1) - pFib p (n - (p : ℤ) + (p : ℤ)) := by
      conv_lhs => rw [pFib]
      simp [hp0, hgt', hlt]
    have h1 : n - (p : ℤ) + (p : ℤ) + 1 = n + 1 := by ring
    have h2 : n - (p : ℤ) + (p : ℤ) = n := by ring
    rw [h1, h2] at hunf
    linarith

/-- For `p ≥ 1`, `F_p(-p) = 1`. -/
theorem pFib_neg_p {p : ℕ} (hp : 1 ≤ p) : pFib p (-(p : ℤ)) = 1 := by
  have h := pFib_recurrence hp 0
  simp only [zero_add, zero_sub] at h
  rw [pFib_one hp, pFib_eq_zero_of_mem_Icc hp (by omega) (le_refl 0)] at h
  linarith

/-- For `p ≥ 1`, `F_p(m) = 0` for `1 - 2p ≤ m ≤ -p - 1`. -/
theorem pFib_eq_zero_of_neg_band {p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (h1 : 1 - 2 * (p : ℤ) ≤ m) (h2 : m ≤ -(p : ℤ) - 1) : pFib p m = 0 := by
  have h := pFib_recurrence hp (m + (p : ℤ))
  have hsub : m + (p : ℤ) - (p : ℤ) = m := by ring
  rw [hsub] at h
  have hz1 : pFib p (m + (p : ℤ) + 1) = 0 :=
    pFib_eq_zero_of_mem_Icc hp (by omega) (by omega)
  have hz2 : pFib p (m + (p : ℤ)) = 0 :=
    pFib_eq_zero_of_mem_Icc hp (by omega) (by omega)
  rw [hz1, hz2] at h
  linarith

/-- For `p = 1`, `pFib 1` coincides with the standard two-sided Fibonacci sequence `Int.fib`. -/
theorem pFib_one_eq_intFib (n : ℤ) : pFib 1 n = Int.fib n := by
  suffices h : ∀ m : ℤ, pFib 1 m = Int.fib m ∧ pFib 1 (m + 1) = Int.fib (m + 1) from (h n).1
  intro m
  refine Int.induction_on m ?_ ?_ ?_
  · exact ⟨(pFib_eq_zero_of_mem_Icc (le_refl 1) (by omega) (le_refl 0)).trans Int.fib_zero.symm,
      by simpa using (pFib_one (le_refl 1)).trans Int.fib_one.symm⟩
  · intro k ih
    refine ⟨ih.2, ?_⟩
    have hr1 := pFib_recurrence (le_refl 1) ((k : ℤ) + 1)
    have hr2 := fib_recurrence ((k : ℤ) + 1)
    have hsub : (k : ℤ) + 1 - (1 : ℕ) = (k : ℤ) := by norm_num
    have hsub' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
    rw [hsub] at hr1
    rw [hsub'] at hr2
    linarith [ih.1, ih.2]
  · intro k ih
    have hr1 := pFib_recurrence (le_refl 1) (-(k : ℤ))
    have hr2 := fib_recurrence (-(k : ℤ))
    have hsub : -(k : ℤ) - (1 : ℕ) = -(k : ℤ) - 1 := by norm_num
    rw [hsub] at hr1
    refine ⟨by linarith [ih.1, ih.2], ?_⟩
    have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [hidx]
    exact ih.1

/-- Closed-form matrix formula for `Q_p^n` (`paper.md:124-130`): row `0` holds
`F_p(n + 1 - j)` and row `i` (`1 ≤ i ≤ p`) holds `F_p(n - p + i - j)`. -/
def genFibQPowerFormula (R : Type*) [CommRing R] (p : ℕ) (n : ℤ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
  Matrix.of fun i j ↦
    if i.val = 0 then (pFib p (n + 1 - (j.val : ℤ)) : R)
    else (pFib p (n - (p : ℤ) + (i.val : ℤ) - (j.val : ℤ)) : R)

/-- Base case `n = 0`: `genFibQPowerFormula R p 0 = I_{p+1}` for all `p ≥ 1`. -/
theorem genFibQPowerFormula_zero (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    genFibQPowerFormula R p 0 = 1 := by
  ext i j
  simp only [genFibQPowerFormula, Matrix.of_apply, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hi0, Nat.cast_zero, zero_add, sub_zero]
      rw [pFib_one hp]
      norm_num
    · simp only [hij, ↓reduceIte]
      have hjpos : 1 ≤ j.val := by
        by_contra h
        exact hij (Fin.ext (by omega))
      have hz : pFib p (0 + 1 - (j.val : ℤ)) = 0 :=
        pFib_eq_zero_of_mem_Icc hp (by omega) (by omega)
      rw [hz]
      norm_num
  · simp only [hi0, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hidx : (0 : ℤ) - (p : ℤ) + (i.val : ℤ) - (i.val : ℤ) = -(p : ℤ) := by ring
      rw [hidx, pFib_neg_p hp]
      norm_num
    · simp only [hij, ↓reduceIte]
      have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hz : pFib p (0 - (p : ℤ) + (i.val : ℤ) - (j.val : ℤ)) = 0 :=
          pFib_eq_zero_of_neg_band hp (by omega) (by omega)
        rw [hz]
        norm_num
      · have hz : pFib p (0 - (p : ℤ) + (i.val : ℤ) - (j.val : ℤ)) = 0 :=
          pFib_eq_zero_of_mem_Icc hp (by omega) (by omega)
        rw [hz]
        norm_num

/-- Left multiplication by `Q_p` shifts the power index by `+1` for all `p ≥ 1` and `n : ℤ`. -/
theorem genFibQMatrix_mul_formula (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) (n : ℤ) :
    genFibQMatrix R p * genFibQPowerFormula R p n = genFibQPowerFormula R p (n + 1) := by
  have hp0 : p ≠ 0 := by omega
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi0 : i = 0
  · subst hi0
    let k0 : Fin (p + 1) := ⟨0, Nat.succ_pos p⟩
    let k1 : Fin (p + 1) := ⟨1, by omega⟩
    have hk01 : k0 ≠ k1 := by
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    have hsum :
        ∑ k : Fin (p + 1), genFibQMatrix R p 0 k * genFibQPowerFormula R p n k j =
          genFibQMatrix R p 0 k0 * genFibQPowerFormula R p n k0 j +
          genFibQMatrix R p 0 k1 * genFibQPowerFormula R p n k1 j := by
      rw [← Finset.sum_subset (s₁ := {k0, k1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hk01]
      · intro k _ hk
        have hkn0 : k ≠ 0 := fun h ↦ hk (by simp [h, k0])
        have hkn1 : k.val ≠ 1 := fun h ↦ by
          have : k = k1 := Fin.ext h
          exact hk (by simp [this])
        simp [genFibQMatrix, hp0, hkn0, hkn1]
    rw [hsum]
    have hq0 : genFibQMatrix R p 0 k0 = 1 := by simp [genFibQMatrix, hp0, k0]
    have hq1 : genFibQMatrix R p 0 k1 = 1 := by simp [genFibQMatrix, hp0, k1]
    rw [hq0, hq1, one_mul, one_mul]
    simp only [genFibQPowerFormula, Matrix.of_apply, Fin.val_zero, ↓reduceIte, k0, k1,
      Nat.one_ne_zero, Nat.cast_one]
    have hrec := pFib_recurrence hp (n + 1 - (j.val : ℤ))
    have h1 : n + 1 - (j.val : ℤ) + 1 = n + 1 + 1 - (j.val : ℤ) := by ring
    have h2 : n + 1 - (j.val : ℤ) - (p : ℤ) = n - (p : ℤ) + 1 - (j.val : ℤ) := by ring
    rw [h1, h2] at hrec
    have hcast := congrArg (Int.cast (R := R)) hrec
    push_cast at hcast
    exact hcast.symm
  · have hival0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    by_cases hip : i.val = p
    · let k0 : Fin (p + 1) := ⟨0, Nat.succ_pos p⟩
      rw [Finset.sum_eq_single k0]
      · have hq0 : genFibQMatrix R p i k0 = 1 := by simp [genFibQMatrix, hp0, hi0, hip, k0]
        rw [hq0, one_mul]
        simp only [genFibQPowerFormula, Matrix.of_apply, hival0, ↓reduceIte, k0]
        have hidx : n + 1 - (j.val : ℤ) = n + 1 - (p : ℤ) + (i.val : ℤ) - (j.val : ℤ) := by
          rw [hip]; ring
        rw [hidx]
      · intro k _ hk
        have hkn0 : k ≠ 0 := fun h ↦ hk (Fin.ext (congrArg Fin.val h))
        simp [genFibQMatrix, hp0, hi0, hip, hkn0]
      · intro hmem
        exact absurd (Finset.mem_univ k0) hmem
    · have hilt : i.val + 1 < p + 1 := by omega
      let kn : Fin (p + 1) := ⟨i.val + 1, hilt⟩
      rw [Finset.sum_eq_single kn]
      · have hqn : genFibQMatrix R p i kn = 1 := by simp [genFibQMatrix, hp0, hi0, hip, kn]
        rw [hqn, one_mul]
        have hkn0 : kn.val ≠ 0 := Nat.succ_ne_zero i.val
        simp only [genFibQPowerFormula, Matrix.of_apply, hival0, hkn0, ↓reduceIte, kn]
        have hidx :
            n - (p : ℤ) + ((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ) =
              n + 1 - (p : ℤ) + (i.val : ℤ) - (j.val : ℤ) := by
          push_cast; ring
        rw [hidx]
      · intro k _ hk
        have hkn : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
        simp [genFibQMatrix, hp0, hi0, hip, hkn]
      · intro hmem
        exact absurd (Finset.mem_univ kn) hmem

/-- General `Q_p^n` power theorem (`paper.md:124-130`): for all `p ≥ 1` and all `n : ℤ`,
`Q_p^n` equals `genFibQPowerFormula R p n`. -/
theorem genFibQUnit_zpow_eq_formula (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) (n : ℤ) :
    ((genFibQUnit R p ^ n : (Matrix (Fin (p + 1)) (Fin (p + 1)) R)ˣ) :
      Matrix (Fin (p + 1)) (Fin (p + 1)) R) = genFibQPowerFormula R p n := by
  refine Int.induction_on n ?_ ?_ ?_
  · simp [genFibQPowerFormula_zero R hp]
  · intro k ih
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Units.val_mul, val_genFibQUnit, ih,
      genFibQMatrix_mul_formula R hp, add_comm (1 : ℤ) k]
  · intro k ih
    have hstep := genFibQMatrix_mul_formula R hp (-(k : ℤ) - 1)
    have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    rw [hidx, ← ih] at hstep
    have hmul :
        (((genFibQUnit R p)⁻¹ : (Matrix (Fin (p + 1)) (Fin (p + 1)) R)ˣ) :
          Matrix (Fin (p + 1)) (Fin (p + 1)) R) *
          (genFibQMatrix R p * genFibQPowerFormula R p (-(k : ℤ) - 1)) =
        (((genFibQUnit R p)⁻¹ : (Matrix (Fin (p + 1)) (Fin (p + 1)) R)ˣ) :
          Matrix (Fin (p + 1)) (Fin (p + 1)) R) *
          ((genFibQUnit R p ^ (-(k : ℤ)) : (Matrix (Fin (p + 1)) (Fin (p + 1)) R)ˣ) :
            Matrix (Fin (p + 1)) (Fin (p + 1)) R) :=
      congrArg _ hstep
    rw [← Matrix.mul_assoc, ← val_genFibQUnit, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add] at hmul
    have hexp : (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1 := by ring
    rw [hexp] at hmul
    exact hmul.symm

/-- For `p = 0`, every integer power of `Q_0 = (1)` is the `1 × 1` identity matrix. -/
theorem genFibQUnit_zero_zpow (R : Type*) [CommRing R] (n : ℤ) :
    ((genFibQUnit R 0 ^ n : (Matrix (Fin 1) (Fin 1) R)ˣ) : Matrix (Fin 1) (Fin 1) R) = 1 := by
  have h1 : genFibQUnit R 0 = 1 := by
    apply Units.ext
    rw [val_genFibQUnit, Units.val_one, genFibQMatrix_zero]
  rw [h1, one_zpow, Units.val_one]

/-- Natural-number power version of `Q_p^n` for `p ≥ 1`. -/
theorem genFibQMatrix_pow_eq_formula (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (genFibQMatrix R p) ^ n = genFibQPowerFormula R p n := by
  have h := genFibQUnit_zpow_eq_formula R hp (n : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, val_genFibQUnit] at h
  exact h

/-- Determinant of `Q_p^n`: `det (Q_p^n) = (-1)^(p * n)` for all `p, n : ℕ`. -/
theorem det_genFibQMatrix_pow (R : Type*) [CommRing R] (p n : ℕ) :
    ((genFibQMatrix R p) ^ n).det = (-1 : R) ^ (p * n) := by
  rw [Matrix.det_pow, det_genFibQMatrix, ← pow_mul]

/-! ### Section I.B.2–3: Fibonacci-Type Sequences, Lucas (Eqs. (9)–(12)) & ELC (Eqs. (13)–(14)) -/

/-- General two-sided second-order Fibonacci-type sequence with `a_0 = a₀`, `a_1 = a₁`,
and `a_{n+1} = a_n + a_{n-1}`. -/
def fibTypeSeq (a₀ a₁ : ℤ) (n : ℤ) : ℤ :=
  a₀ * Int.fib (n - 1) + a₁ * Int.fib n

@[simp] theorem fibTypeSeq_zero (a₀ a₁ : ℤ) : fibTypeSeq a₀ a₁ 0 = a₀ := by
  simp [fibTypeSeq]

@[simp] theorem fibTypeSeq_one (a₀ a₁ : ℤ) : fibTypeSeq a₀ a₁ 1 = a₁ := by
  simp [fibTypeSeq]

/-- Every `fibTypeSeq` satisfies `a_{n+1} = a_n + a_{n-1}` for all `n : ℤ`. -/
theorem fibTypeSeq_recurrence (a₀ a₁ n : ℤ) :
    fibTypeSeq a₀ a₁ (n + 1) = fibTypeSeq a₀ a₁ n + fibTypeSeq a₀ a₁ (n - 1) := by
  simp only [fibTypeSeq]
  have h1 := fib_recurrence n
  have h2 := fib_recurrence (n - 1)
  have hidx1 : n + 1 - 1 = n := by ring
  have hidx2 : n - 1 + 1 = n := by ring
  rw [hidx2] at h2
  rw [hidx1, h1, h2]
  ring

/-- The `2 × 2` golden matrix `[[a_{n+1}, a_n], [a_n, a_{n-1}]]` for a Fibonacci-type sequence. -/
def fibTypeMatrix (R : Type*) [CommRing R] (a₀ a₁ : ℤ) (n : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (fibTypeSeq a₀ a₁ (n + 1) : R)
    | 0, 1 => (fibTypeSeq a₀ a₁ n : R)
    | 1, 0 => (fibTypeSeq a₀ a₁ n : R)
    | _, _ => (fibTypeSeq a₀ a₁ (n - 1) : R)

@[simp] theorem fibTypeMatrix_00 (R : Type*) [CommRing R] (a₀ a₁ n : ℤ) :
    fibTypeMatrix R a₀ a₁ n 0 0 = (fibTypeSeq a₀ a₁ (n + 1) : R) := by
  simp [fibTypeMatrix]

@[simp] theorem fibTypeMatrix_01 (R : Type*) [CommRing R] (a₀ a₁ n : ℤ) :
    fibTypeMatrix R a₀ a₁ n 0 1 = (fibTypeSeq a₀ a₁ n : R) := by
  simp [fibTypeMatrix]

@[simp] theorem fibTypeMatrix_10 (R : Type*) [CommRing R] (a₀ a₁ n : ℤ) :
    fibTypeMatrix R a₀ a₁ n 1 0 = (fibTypeSeq a₀ a₁ n : R) := by
  simp [fibTypeMatrix]

@[simp] theorem fibTypeMatrix_11 (R : Type*) [CommRing R] (a₀ a₁ n : ℤ) :
    fibTypeMatrix R a₀ a₁ n 1 1 = (fibTypeSeq a₀ a₁ (n - 1) : R) := by
  simp [fibTypeMatrix]

/-- Factorization `M_a(n) = Q^n * M_a(0)` showing how `M_a(n)` is obtained recursively via `Q`. -/
theorem fibTypeMatrix_eq_fibQPower_mul (R : Type*) [CommRing R] (a₀ a₁ n : ℤ) :
    fibTypeMatrix R a₀ a₁ n = fibQPower R n * fibTypeMatrix R a₀ a₁ 0 := by
  have hrec0 := congrArg (Int.cast (R := R)) (fib_recurrence n)
  push_cast at hrec0
  have hrec1_z := fib_recurrence (n - 1)
  have hidx : n - 1 + 1 = n := by ring
  rw [hidx] at hrec1_z
  have hrec1 := congrArg (Int.cast (R := R)) hrec1_z
  push_cast at hrec1
  have h00 : fibTypeMatrix R a₀ a₁ 0 0 0 = (a₁ : R) := by
    simp [fibTypeMatrix, fibTypeSeq]
  have h01 : fibTypeMatrix R a₀ a₁ 0 0 1 = (a₀ : R) := by
    simp [fibTypeMatrix, fibTypeSeq]
  have h10 : fibTypeMatrix R a₀ a₁ 0 1 0 = (a₀ : R) := by
    simp [fibTypeMatrix, fibTypeSeq]
  have h11 : fibTypeMatrix R a₀ a₁ 0 1 1 = (a₁ : R) - (a₀ : R) := by
    have hm1 : fibTypeSeq a₀ a₁ (-1) = a₁ - a₀ := by
      simp [fibTypeSeq]
      ring
    simp only [fibTypeMatrix_11, zero_sub, hm1, Int.cast_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      fibTypeMatrix_00, fibTypeMatrix_01, fibTypeMatrix_10, fibTypeMatrix_11,
      fibQPower_00, fibQPower_01, fibQPower_10, fibQPower_11, h00, h01, h10, h11,
      fibTypeSeq, add_sub_cancel_right, Int.cast_add, Int.cast_mul]
  · ring
  · rw [hrec0]
    ring
  · ring
  · rw [hrec1]
    ring

/-- General Cassini-type determinant identity for `fibTypeMatrix`:
`det M_a(n) = (-1)^(n.natAbs) * (a₁^2 - a₁ * a₀ - a₀^2)`. -/
theorem det_fibTypeMatrix (R : Type*) [CommRing R] (a₀ a₁ n : ℤ) :
    (fibTypeMatrix R a₀ a₁ n).det =
      (-1 : R) ^ n.natAbs * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : R) := by
  rw [fibTypeMatrix_eq_fibQPower_mul, Matrix.det_mul, det_fibQPower, Matrix.det_fin_two]
  simp only [fibTypeMatrix_00, fibTypeMatrix_01, fibTypeMatrix_10, fibTypeMatrix_11,
    zero_add, zero_sub, fibTypeSeq_zero, fibTypeSeq_one]
  have hm1 : fibTypeSeq a₀ a₁ (-1) = a₁ - a₀ := by
    simp [fibTypeSeq]
    ring
  rw [hm1]
  push_cast
  ring

/-- Explicit inverse formula for `fibTypeMatrix` over a field `K`. -/
def fibTypeInvMatrix (K : Type*) [Field K] (a₀ a₁ n : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  let d : K := (-1 : K) ^ n * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K)
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (fibTypeSeq a₀ a₁ (n - 1) : K) / d
    | 0, 1 => -(fibTypeSeq a₀ a₁ n : K) / d
    | 1, 0 => -(fibTypeSeq a₀ a₁ n : K) / d
    | _, _ => (fibTypeSeq a₀ a₁ (n + 1) : K) / d

@[simp] theorem fibTypeInvMatrix_00 (K : Type*) [Field K] (a₀ a₁ n : ℤ) :
    fibTypeInvMatrix K a₀ a₁ n 0 0 =
      (fibTypeSeq a₀ a₁ (n - 1) : K) / ((-1 : K) ^ n * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K)) := by
  simp [fibTypeInvMatrix]

@[simp] theorem fibTypeInvMatrix_01 (K : Type*) [Field K] (a₀ a₁ n : ℤ) :
    fibTypeInvMatrix K a₀ a₁ n 0 1 =
      -(fibTypeSeq a₀ a₁ n : K) / ((-1 : K) ^ n * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K)) := by
  simp [fibTypeInvMatrix]

@[simp] theorem fibTypeInvMatrix_10 (K : Type*) [Field K] (a₀ a₁ n : ℤ) :
    fibTypeInvMatrix K a₀ a₁ n 1 0 =
      -(fibTypeSeq a₀ a₁ n : K) / ((-1 : K) ^ n * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K)) := by
  simp [fibTypeInvMatrix]

@[simp] theorem fibTypeInvMatrix_11 (K : Type*) [Field K] (a₀ a₁ n : ℤ) :
    fibTypeInvMatrix K a₀ a₁ n 1 1 =
      (fibTypeSeq a₀ a₁ (n + 1) : K) / ((-1 : K) ^ n * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K)) := by
  simp [fibTypeInvMatrix]

/-- General right-inverse theorem for `fibTypeMatrix` whenever
`a₁^2 - a₁ * a₀ - a₀^2 ≠ 0` in `K`. -/
theorem fibTypeMatrix_mul_inv (K : Type*) [Field K] (a₀ a₁ n : ℤ)
    (hd : ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K) ≠ 0) :
    fibTypeMatrix K a₀ a₁ n * fibTypeInvMatrix K a₀ a₁ n = 1 := by
  set D : K := (-1 : K) ^ n * ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K)
  have hD : D ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) hd
  have hdet :
      (fibTypeSeq a₀ a₁ (n + 1) : K) * (fibTypeSeq a₀ a₁ (n - 1) : K) -
        (fibTypeSeq a₀ a₁ n : K) * (fibTypeSeq a₀ a₁ n : K) = D := by
    have h := det_fibTypeMatrix K a₀ a₁ n
    rw [Matrix.det_fin_two] at h
    simpa [D, neg_one_zpow_eq_natAbs] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      fibTypeMatrix_00, fibTypeMatrix_01, fibTypeMatrix_10, fibTypeMatrix_11,
      fibTypeInvMatrix_00, fibTypeInvMatrix_01, fibTypeInvMatrix_10, fibTypeInvMatrix_11,
      Matrix.one_apply, ↓reduceIte]
  · change (fibTypeSeq a₀ a₁ (n + 1) : K) * ((fibTypeSeq a₀ a₁ (n - 1) : K) / D) +
      (fibTypeSeq a₀ a₁ n : K) * (-(fibTypeSeq a₀ a₁ n : K) / D) = 1
    field_simp [hD]
    rw [← hdet]
    ring
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    ring
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    ring
  · change (fibTypeSeq a₀ a₁ n : K) * (-(fibTypeSeq a₀ a₁ n : K) / D) +
      (fibTypeSeq a₀ a₁ (n - 1) : K) * ((fibTypeSeq a₀ a₁ (n + 1) : K) / D) = 1
    field_simp [hD]
    rw [← hdet]
    ring

/-- General left-inverse theorem for `fibTypeMatrix`. -/
theorem fibTypeInvMatrix_mul (K : Type*) [Field K] (a₀ a₁ n : ℤ)
    (hd : ((a₁ ^ 2 - a₁ * a₀ - a₀ ^ 2 : ℤ) : K) ≠ 0) :
    fibTypeInvMatrix K a₀ a₁ n * fibTypeMatrix K a₀ a₁ n = 1 := by
  have hcomm :
      fibTypeInvMatrix K a₀ a₁ n * fibTypeMatrix K a₀ a₁ n =
        fibTypeMatrix K a₀ a₁ n * fibTypeInvMatrix K a₀ a₁ n := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hcomm]
  exact fibTypeMatrix_mul_inv K a₀ a₁ n hd

/-! #### Lucas Numbers and Matrices (Eqs. (9)–(12)) -/

/-- Two-sided Lucas sequence `L_{k+1} = L_k + L_{k-1}`, `L_0 = 2`, `L_1 = 1`
(Eq. (9), `paper.md:135`). -/
def lucas (n : ℤ) : ℤ := fibTypeSeq 2 1 n

/-- Verification of Equation (9) (`paper.md:135`): recurrence and initial conditions for `L_k`. -/
theorem lucas_spec (k : ℤ) :
    lucas (k + 1) = lucas k + lucas (k - 1) ∧ lucas 0 = 2 ∧ lucas 1 = 1 :=
  ⟨fibTypeSeq_recurrence 2 1 k, fibTypeSeq_zero 2 1, fibTypeSeq_one 2 1⟩

/-- The `2 × 2` Lucas matrix `L^{(n)} = [[L_{n+1}, L_n], [L_n, L_{n-1}]]`
(Eq. (10), `paper.md:141`). -/
def lucasMatrix (R : Type*) [CommRing R] (n : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  fibTypeMatrix R 2 1 n

/-- Exact Cassini determinant for Lucas matrices: `det (L^{(n)}) = (-1)^(n+1) * 5`. -/
theorem det_lucasMatrix (K : Type*) [Field K] (n : ℤ) :
    (lucasMatrix K n).det = (-1 : K) ^ (n + 1) * 5 := by
  rw [lucasMatrix, det_fibTypeMatrix, ← neg_one_zpow_eq_natAbs, zpow_add_one₀ (by norm_num)]
  norm_num

/-- Repaired exact inverse of `lucasMatrix K n`, using the true determinant `(-1)^(n+1) * 5`
(correcting the denominator `(-1)^n * 4` in Eq. (12), `paper.md:153`). -/
def lucasInvMatrix (K : Type*) [Field K] (n : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  fibTypeInvMatrix K 2 1 n

/-- Exact right-inverse theorem for Lucas matrices when `(5 : K) ≠ 0` (e.g. `ℚ`, `ℝ`). -/
theorem lucasMatrix_mul_lucasInvMatrix (K : Type*) [Field K] (h5 : (5 : K) ≠ 0) (n : ℤ) :
    lucasMatrix K n * lucasInvMatrix K n = 1 := by
  apply fibTypeMatrix_mul_inv
  have hval : ((1 ^ 2 - 1 * 2 - 2 ^ 2 : ℤ) : K) = -5 := by norm_num
  rw [hval]
  exact neg_ne_zero.mpr h5

/-- Exact left-inverse theorem for Lucas matrices when `(5 : K) ≠ 0`. -/
theorem lucasInvMatrix_mul_lucasMatrix (K : Type*) [Field K] (h5 : (5 : K) ≠ 0) (n : ℤ) :
    lucasInvMatrix K n * lucasMatrix K n = 1 := by
  apply fibTypeInvMatrix_mul
  have hval : ((1 ^ 2 - 1 * 2 - 2 ^ 2 : ℤ) : K) = -5 := by norm_num
  rw [hval]
  exact neg_ne_zero.mpr h5

/-- The literal matrix `[[2, 1], [1, 3]]` printed as `L^1` in Equation (11) (`paper.md:145`). -/
def paperLucasEq11 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 3

/-- Source-note counterexample for Equation (11) (`paper.md:145`):
substituting `n = 1` into Equation (10) yields `[[3, 1], [1, 2]] ≠ [[2, 1], [1, 3]]`. -/
theorem lucasMatrix_one_ne_paper_eq11 :
    lucasMatrix ℚ 1 ≠ paperLucasEq11 ℚ := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [lucasMatrix, fibTypeSeq, paperLucasEq11] at h00

/-- Source-note clarification: `lucasMatrix` is not a matrix power of `lucasMatrix ℚ 1`,
since `(L^{(1)})^2 ≠ L^{(2)}` (rather `L^{(n)} = Q^n * L^{(0)}`). -/
theorem lucasMatrix_not_matrix_pow :
    lucasMatrix ℚ 1 * lucasMatrix ℚ 1 ≠ lucasMatrix ℚ 2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hf3 : Int.fib 3 = 2 := by
    have := Int.fib_add_two 1
    simpa using this
  simp [Matrix.mul_apply, Fin.sum_univ_two, lucasMatrix, fibTypeSeq, hf3] at h00
  norm_num at h00

/-- The literal expression printed as `L^{-n}` in Equation (12) (`paper.md:153`), with
denominator `(-1)^n * 4`. -/
def paperLucasEq12 (K : Type*) [Field K] (n : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  let d : K := (-1 : K) ^ n * 4
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (lucas (n - 1) : K) / d
    | 0, 1 => -(lucas n : K) / d
    | 1, 0 => -(lucas n : K) / d
    | _, _ => (lucas (n + 1) : K) / d

@[simp] theorem paperLucasEq12_00 (K : Type*) [Field K] (n : ℤ) :
    paperLucasEq12 K n 0 0 = (lucas (n - 1) : K) / ((-1 : K) ^ n * 4) := by
  simp [paperLucasEq12]

@[simp] theorem paperLucasEq12_01 (K : Type*) [Field K] (n : ℤ) :
    paperLucasEq12 K n 0 1 = -(lucas n : K) / ((-1 : K) ^ n * 4) := by
  simp [paperLucasEq12]

@[simp] theorem paperLucasEq12_10 (K : Type*) [Field K] (n : ℤ) :
    paperLucasEq12 K n 1 0 = -(lucas n : K) / ((-1 : K) ^ n * 4) := by
  simp [paperLucasEq12]

@[simp] theorem paperLucasEq12_11 (K : Type*) [Field K] (n : ℤ) :
    paperLucasEq12 K n 1 1 = (lucas (n + 1) : K) / ((-1 : K) ^ n * 4) := by
  simp [paperLucasEq12]

/-- Source-note counterexample for Equation (12) (`paper.md:153`): for EVERY integer `n : ℤ`,
`L^{(n)} * paperLucasEq12 ℚ n = (-5 / 4) • I_2 ≠ I_2`. -/
theorem lucasMatrix_mul_paperLucasEq12_eq_smul (n : ℤ) :
    lucasMatrix ℚ n * paperLucasEq12 ℚ n = (-5 / 4 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  have hdet : (fibTypeSeq 2 1 (n + 1) : ℚ) * (fibTypeSeq 2 1 (n - 1) : ℚ) -
      (fibTypeSeq 2 1 n : ℚ) * (fibTypeSeq 2 1 n : ℚ) = -((-1 : ℚ) ^ n * 5) := by
    have h := det_lucasMatrix ℚ n
    rw [Matrix.det_fin_two, lucasMatrix] at h
    have hpow : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by
      rw [zpow_add_one₀ (by norm_num)]
      ring
    rw [hpow] at h
    simpa [mul_comm, neg_mul] using h
  have hne : (-1 : ℚ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, lucasMatrix, lucas]
  · field_simp [hne]
    linarith [hdet]
  · ring
  · ring
  · field_simp [hne]
    linarith [hdet]

/-- Equation (12) (`paper.md:153`) fails to invert `L^{(n)}` for every `n : ℤ`. -/
theorem lucasMatrix_mul_paperLucasEq12_ne_one (n : ℤ) :
    lucasMatrix ℚ n * paperLucasEq12 ℚ n ≠ 1 := by
  rw [lucasMatrix_mul_paperLucasEq12_eq_smul]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  norm_num at h00

/-! #### ELC Numbers and Matrices (Eqs. (13)–(14)) -/

/-- Two-sided ELC sequence `E_{n+1} = E_n + E_{n-1}`, `E_0 = 8`, `E_1 = 14`
(`paper.md:159`). -/
def elc (n : ℤ) : ℤ := fibTypeSeq 8 14 n

/-- Verification of the ELC recurrence and initial conditions (`paper.md:159`). -/
theorem elc_spec (n : ℤ) :
    elc (n + 1) = elc n + elc (n - 1) ∧ elc 0 = 8 ∧ elc 1 = 14 :=
  ⟨fibTypeSeq_recurrence 8 14 n, fibTypeSeq_zero 8 14, fibTypeSeq_one 8 14⟩

/-- The `2 × 2` ELC golden matrix `E^{(n)} = [[E_{n+1}, E_n], [E_n, E_{n-1}]]`
(Eq. (13), `paper.md:161`). -/
def elcMatrix (R : Type*) [CommRing R] (n : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  fibTypeMatrix R 8 14 n

/-- Exact determinant of the ELC golden matrix: `det (E^{(n)}) = (-1)^n * 20`. -/
theorem det_elcMatrix (K : Type*) [Field K] (n : ℤ) :
    (elcMatrix K n).det = (-1 : K) ^ n * 20 := by
  rw [elcMatrix, det_fibTypeMatrix, ← neg_one_zpow_eq_natAbs]
  norm_num

/-- Explicit inverse formula `E^{-n}` from Equation (14) (`paper.md:168`), with
denominator `(-1)^n * 20`. -/
def elcInvMatrix (K : Type*) [Field K] (n : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  let d : K := (-1 : K) ^ n * 20
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (elc (n - 1) : K) / d
    | 0, 1 => -(elc n : K) / d
    | 1, 0 => -(elc n : K) / d
    | _, _ => (elc (n + 1) : K) / d

/-- Equation (14) (`paper.md:168`): `E^{(n)} * E^{-n} = I_2` for all `n : ℤ`
(whenever `(20 : K) ≠ 0`, e.g. `ℚ`, `ℝ`). -/
theorem elcMatrix_mul_elcInvMatrix (K : Type*) [Field K] (h20 : (20 : K) ≠ 0) (n : ℤ) :
    elcMatrix K n * elcInvMatrix K n = 1 := by
  have heq : elcInvMatrix K n = fibTypeInvMatrix K 8 14 n := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [elcInvMatrix, fibTypeInvMatrix, elc, Matrix.of_apply] <;>
      norm_num
  rw [heq]
  apply fibTypeMatrix_mul_inv
  have hval : ((14 ^ 2 - 14 * 8 - 8 ^ 2 : ℤ) : K) = 20 := by norm_num
  rw [hval]
  exact h20

/-- Equation (14) (`paper.md:168`): `E^{-n} * E^{(n)} = I_2` for all `n : ℤ`. -/
theorem elcInvMatrix_mul_elcMatrix (K : Type*) [Field K] (h20 : (20 : K) ≠ 0) (n : ℤ) :
    elcInvMatrix K n * elcMatrix K n = 1 := by
  have heq : elcInvMatrix K n = fibTypeInvMatrix K 8 14 n := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [elcInvMatrix, fibTypeInvMatrix, elc, Matrix.of_apply] <;>
      norm_num
  rw [heq]
  apply fibTypeInvMatrix_mul
  have hval : ((14 ^ 2 - 14 * 8 - 8 ^ 2 : ℤ) : K) = 20 := by norm_num
  rw [hval]
  exact h20

end Papers.arxiv_1501_03617
