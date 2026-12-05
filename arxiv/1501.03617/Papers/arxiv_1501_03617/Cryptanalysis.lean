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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chosen-Plaintext Cryptanalysis of Continuous Golden Cryptosystems (Section II, Eqs. (19)–(27))

Formalization of the Section II cryptanalytic formulas (`paper.md:228-298`) recalling the
chosen-plaintext attacks of Rey & Sanchez (2008) on Stakhov's continuous golden cryptography
(Equations (19)–(20)) and Tahghighi et al. (2012) on Nally's Hadamard-product cryptosystem
(Equations (21)–(25)) and Stakhov's generalized `k`-golden cryptosystem (Equations (26)–(27)),
built directly on Mathlib's `Real.goldenRatio`.

## Main definitions

* `sFs`, `cFs`, `stakhovQ2x`: Stakhov's hyperbolic Fibonacci functions and continuous golden
  enciphering matrix `Q^{2x}` (`paper.md:249-252`).
* `cpaBasisM1`, `cpaBasisM2`, `cpaBasisM3`, `cpaBasisM4`: the four standard matrix units
  `M1..M4` (`paper.md:230-245`).
* `hadamardT1`, `hadamardT2`: the nonlinear observables `t₁, t₂` from Equations (22)–(23).
* `metallicMean`, `sFsGen`, `cFsGen`: Gazale's `k`-metallic mean `σ_k` and generalized
  `k`-hyperbolic Fibonacci functions (`paper.md:288-296`).
* `paperEq19RHS`, `paperEq21Discriminant`, `paperEq24LHS`, `paperEq25LHS`: literal expressions
  printed in `paper.md` for source-note counterexamples.

## Main results

* `det_stakhovQ2x`: continuous Cassini identity `det (Q^{2x}) = 1` for all `x : ℝ`.
* `reySanchez_eq20`, `reySanchez_key_recovery`: exact Equation (20) and repaired Equation (19),
  plus counterexample `paper_eq19_counterexample` documenting the extraneous radical in Eq. (19).
* `hadamard_t1_eq_one`, `hadamard_t2_sub_t1_rpow`, `tahghighi_hadamard_key_recovery_nonneg`,
  `tahghighi_hadamard_key_recovery_nonpos`: exact key recovery from Equations (22)–(23), plus
  counterexamples `paper_eq21_discriminant_neg`, `paper_eq24_counterexample`, and
  `paper_eq25_counterexample` for the literal source typos in Eqs. (21), (24), (25).
* `genGolden_eq26`, `genGolden_eq27_first`, `genGolden_eq27_second`: exact verification of
  Equations (26) and both branches of Equation (27) for all `0 < k` and all `x : ℝ`.
-/

public section

namespace Papers.arxiv_1501_03617

/-! ### Stakhov's Hyperbolic Fibonacci Functions and Rey–Sanchez CPA (Eqs. (19)–(20)) -/

/-- Stakhov's symmetrical hyperbolic Fibonacci sine `sFs(x) = (φ^x - φ^(-x)) / √5`. -/
noncomputable def sFs (x : ℝ) : ℝ :=
  (Real.goldenRatio ^ x - Real.goldenRatio ^ (-x)) / √5

/-- Stakhov's symmetrical hyperbolic Fibonacci cosine `cFs(x) = (φ^x + φ^(-x)) / √5`. -/
noncomputable def cFs (x : ℝ) : ℝ :=
  (Real.goldenRatio ^ x + Real.goldenRatio ^ (-x)) / √5

/-- Stakhov's continuous `2 × 2` golden enciphering matrix `Q^{2x}` (`paper.md:249-252`). -/
noncomputable def stakhovQ2x (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => cFs (2 * x + 1)
    | 0, 1 => sFs (2 * x)
    | 1, 0 => sFs (2 * x)
    | _, _ => cFs (2 * x - 1)

/-- Chosen-plaintext basis matrix `M1 = [[1, 0], [0, 0]]` (`paper.md:231-234`). -/
def cpaBasisM1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- Chosen-plaintext basis matrix `M2 = [[0, 1], [0, 0]]` (`paper.md:234-237`). -/
def cpaBasisM2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0

/-- Chosen-plaintext basis matrix `M3 = [[0, 0], [1, 0]]` (`paper.md:238-241`). -/
def cpaBasisM3 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 0 then 1 else 0

/-- Chosen-plaintext basis matrix `M4 = [[0, 0], [0, 1]]` (`paper.md:241-244`). -/
def cpaBasisM4 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 1 then 1 else 0

/-- Multiplying the basis plaintext `M1` by `Q^{2x}` directly reveals `cFs(2x + 1)`
and `sFs(2x)`. -/
theorem cpaBasisM1_mul_stakhovQ2x (x : ℝ) :
    (cpaBasisM1 * stakhovQ2x x) 0 0 = cFs (2 * x + 1) ∧
    (cpaBasisM1 * stakhovQ2x x) 0 1 = sFs (2 * x) := by
  constructor <;> simp [Matrix.mul_apply, cpaBasisM1, stakhovQ2x]

/-- Multiplying the basis plaintext `M4` by `Q^{2x}` directly reveals `sFs(2x)`
and `cFs(2x - 1)`. -/
theorem cpaBasisM4_mul_stakhovQ2x (x : ℝ) :
    (cpaBasisM4 * stakhovQ2x x) 1 0 = sFs (2 * x) ∧
    (cpaBasisM4 * stakhovQ2x x) 1 1 = cFs (2 * x - 1) := by
  constructor <;> simp [Matrix.mul_apply, cpaBasisM4, stakhovQ2x]

/-- Auxiliary identity `φ^2 + φ^(-2) = 3`. -/
private theorem goldenRatio_sq_add_inv_sq :
    Real.goldenRatio ^ (2 : ℝ) + Real.goldenRatio ^ (-2 : ℝ) = 3 := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hne : Real.goldenRatio ≠ 0 := hpos.ne'
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h1 : Real.goldenRatio ^ (2 : ℝ) = Real.goldenRatio ^ 2 := Real.rpow_two Real.goldenRatio
  have h2 : Real.goldenRatio ^ (-2 : ℝ) = (Real.goldenRatio ^ 2)⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_two]
  rw [h1, h2]
  have hinv : (Real.goldenRatio ^ 2)⁻¹ = 2 - Real.goldenRatio := by
    apply inv_eq_of_mul_eq_one_right
    calc Real.goldenRatio ^ 2 * (2 - Real.goldenRatio)
        = (Real.goldenRatio + 1) * (2 - Real.goldenRatio) := by rw [hsq]
      _ = 2 + Real.goldenRatio - Real.goldenRatio ^ 2 := by ring
      _ = 2 + Real.goldenRatio - (Real.goldenRatio + 1) := by rw [hsq]
      _ = 1 := by ring
  rw [hinv, hsq]
  ring

/-- Helper: `cFs (2x + 1) * cFs (2x - 1) = (φ^(4x) + φ^(-4x) + 3) / 5`. -/
theorem cFs_mul_cFs_eq (x : ℝ) :
    cFs (2 * x + 1) * cFs (2 * x - 1) =
      (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) + 3) / 5 := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [cFs]
  have hmul :
      (Real.goldenRatio ^ (2 * x + 1) + Real.goldenRatio ^ (-(2 * x + 1))) *
        (Real.goldenRatio ^ (2 * x - 1) + Real.goldenRatio ^ (-(2 * x - 1))) =
      Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) + 3 := by
    have ha : Real.goldenRatio ^ (2 * x + 1) * Real.goldenRatio ^ (2 * x - 1) =
        Real.goldenRatio ^ (4 * x) := by
      rw [← Real.rpow_add hpos]
      congr 1; ring
    have hb : Real.goldenRatio ^ (2 * x + 1) * Real.goldenRatio ^ (-(2 * x - 1)) =
        Real.goldenRatio ^ (2 : ℝ) := by
      rw [← Real.rpow_add hpos]
      congr 1; ring
    have hc : Real.goldenRatio ^ (-(2 * x + 1)) * Real.goldenRatio ^ (2 * x - 1) =
        Real.goldenRatio ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hpos]
      congr 1; ring
    have hd : Real.goldenRatio ^ (-(2 * x + 1)) * Real.goldenRatio ^ (-(2 * x - 1)) =
        Real.goldenRatio ^ (-(4 * x)) := by
      rw [← Real.rpow_add hpos]
      congr 1; ring
    calc (Real.goldenRatio ^ (2 * x + 1) + Real.goldenRatio ^ (-(2 * x + 1))) *
            (Real.goldenRatio ^ (2 * x - 1) + Real.goldenRatio ^ (-(2 * x - 1)))
        = Real.goldenRatio ^ (2 * x + 1) * Real.goldenRatio ^ (2 * x - 1) +
          Real.goldenRatio ^ (2 * x + 1) * Real.goldenRatio ^ (-(2 * x - 1)) +
          Real.goldenRatio ^ (-(2 * x + 1)) * Real.goldenRatio ^ (2 * x - 1) +
          Real.goldenRatio ^ (-(2 * x + 1)) * Real.goldenRatio ^ (-(2 * x - 1)) := by ring
      _ = Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (2 : ℝ) +
          Real.goldenRatio ^ (-2 : ℝ) + Real.goldenRatio ^ (-(4 * x)) := by rw [ha, hb, hc, hd]
      _ = Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) +
          (Real.goldenRatio ^ (2 : ℝ) + Real.goldenRatio ^ (-2 : ℝ)) := by ring
      _ = Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) + 3 := by
          rw [goldenRatio_sq_add_inv_sq]
  calc (Real.goldenRatio ^ (2 * x + 1) + Real.goldenRatio ^ (-(2 * x + 1))) / √5 *
        ((Real.goldenRatio ^ (2 * x - 1) + Real.goldenRatio ^ (-(2 * x - 1))) / √5)
      = ((Real.goldenRatio ^ (2 * x + 1) + Real.goldenRatio ^ (-(2 * x + 1))) *
          (Real.goldenRatio ^ (2 * x - 1) + Real.goldenRatio ^ (-(2 * x - 1)))) / (√5) ^ 2 := by
        ring
    _ = (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) + 3) / 5 := by
        rw [hmul, h5]

/-- Helper: `(sFs (2x))^2 = (φ^(4x) + φ^(-4x) - 2) / 5`. -/
theorem sFs_sq_eq (x : ℝ) :
    (sFs (2 * x)) ^ 2 = (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) - 2) / 5 := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ha : Real.goldenRatio ^ (2 * x) * Real.goldenRatio ^ (2 * x) =
      Real.goldenRatio ^ (4 * x) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hb : Real.goldenRatio ^ (-(2 * x)) * Real.goldenRatio ^ (-(2 * x)) =
      Real.goldenRatio ^ (-(4 * x)) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hc : Real.goldenRatio ^ (2 * x) * Real.goldenRatio ^ (-(2 * x)) = 1 := by
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  simp only [sFs, div_pow, h5]
  congr 1
  calc (Real.goldenRatio ^ (2 * x) - Real.goldenRatio ^ (-(2 * x))) ^ 2
      = Real.goldenRatio ^ (2 * x) * Real.goldenRatio ^ (2 * x) -
        2 * (Real.goldenRatio ^ (2 * x) * Real.goldenRatio ^ (-(2 * x))) +
        Real.goldenRatio ^ (-(2 * x)) * Real.goldenRatio ^ (-(2 * x)) := by ring
    _ = Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) - 2 := by
        rw [ha, hb, hc]; ring

/-- Continuous Cassini identity: `det (Q^{2x}) = cFs(2x+1) cFs(2x-1) - sFs(2x)^2 = 1`. -/
theorem det_stakhovQ2x (x : ℝ) : (stakhovQ2x x).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [stakhovQ2x, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  rw [← sq, cFs_mul_cFs_eq, sFs_sq_eq]
  ring

/-- Equation (20) (`paper.md:263`, positive branch): for `k₁ = sFs(2x)` and `z = φ^(2x)`,
`z = (k₁ √5 + √(5 k₁^2 + 4)) / 2`. -/
theorem reySanchez_eq20 (x : ℝ) :
    let k₁ := sFs (2 * x)
    Real.goldenRatio ^ (2 * x) = (k₁ * √5 + √(5 * k₁ ^ 2 + 4)) / 2 := by
  intro k₁
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hzpos : 0 < Real.goldenRatio ^ (2 * x) := Real.rpow_pos_of_pos hpos _
  have hzinvpos : 0 < Real.goldenRatio ^ (-(2 * x)) := Real.rpow_pos_of_pos hpos _
  have hsqrt5 : √5 ≠ 0 := by positivity
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hk1 : k₁ * √5 = Real.goldenRatio ^ (2 * x) - Real.goldenRatio ^ (-(2 * x)) := by
    simp only [k₁, sFs]
    exact div_mul_cancel₀ _ hsqrt5
  have hprod : Real.goldenRatio ^ (2 * x) * Real.goldenRatio ^ (-(2 * x)) = 1 := by
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  have hrad : 5 * k₁ ^ 2 + 4 =
      (Real.goldenRatio ^ (2 * x) + Real.goldenRatio ^ (-(2 * x))) ^ 2 := by
    have hsq : 5 * k₁ ^ 2 = (k₁ * √5) ^ 2 := by
      rw [mul_pow, h5]
      ring
    rw [hsq, hk1]
    calc (Real.goldenRatio ^ (2 * x) - Real.goldenRatio ^ (-(2 * x))) ^ 2 + 4
        = (Real.goldenRatio ^ (2 * x) + Real.goldenRatio ^ (-(2 * x))) ^ 2 -
          4 * (Real.goldenRatio ^ (2 * x) * Real.goldenRatio ^ (-(2 * x))) + 4 := by ring
      _ = (Real.goldenRatio ^ (2 * x) + Real.goldenRatio ^ (-(2 * x))) ^ 2 := by
          rw [hprod]; ring
  rw [hrad, Real.sqrt_sq (by linarith), hk1]
  ring

/-- Repaired Equation (19) (`paper.md:257`): exact Rey–Sanchez key recovery
`x = (1 / 2) * log_φ ((k₁ √5 + √(5 k₁^2 + 4)) / 2)` for all `x : ℝ`. -/
theorem reySanchez_key_recovery (x : ℝ) :
    let k₁ := sFs (2 * x)
    x = (1 / 2 : ℝ) * Real.logb Real.goldenRatio ((k₁ * √5 + √(5 * k₁ ^ 2 + 4)) / 2) := by
  intro k₁
  rw [← reySanchez_eq20 x, Real.logb_rpow Real.goldenRatio_pos Real.one_lt_goldenRatio.ne']
  ring

/-- Literal RHS of Equation (19) as printed in `paper.md:257`, which contains an extraneous
radical around `k₁ √5 + √(5 k₁^2 + 4)`. -/
noncomputable def paperEq19RHS (k₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb Real.goldenRatio (√(k₁ * √5 + √(5 * k₁ ^ 2 + 4)) / 2)

/-- Source-note counterexample for literal Equation (19) (`paper.md:257`):
at `x = 0` (`k₁ = sFs 0 = 0`), the literal formula evaluates to
`(1 / 2) * log_φ (√2 / 2) < 0 ≠ 0`. -/
theorem paper_eq19_counterexample :
    paperEq19RHS (sFs (2 * 0)) ≠ 0 := by
  have hs0 : sFs (2 * 0) = 0 := by simp [sFs]
  rw [hs0, paperEq19RHS]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : √((0 : ℝ) * √5 + √(5 * 0 ^ 2 + 4)) / 2 = √2 / 2 := by
    simp [h4]
  rw [hval]
  have hpos : 0 < √2 / 2 := by positivity
  have hlt1 : √2 / 2 < 1 := by
    have hsq : √2 < 2 := by
      have : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hneg : Real.logb Real.goldenRatio (√2 / 2) < 0 :=
    Real.logb_neg Real.one_lt_goldenRatio hpos hlt1
  linarith

/-! ### Tahghighi et al. CPA on Hadamard-Product Golden Cryptography (Eqs. (21)–(25)) -/

/-- First nonlinear observable `t₁ = cFs(2x+1) cFs(2x-1) - sFs(2x)^2`
(Eq. (22), `paper.md:275`). -/
noncomputable def hadamardT1 (x : ℝ) : ℝ :=
  cFs (2 * x + 1) * cFs (2 * x - 1) - (sFs (2 * x)) ^ 2

/-- Second nonlinear observable `t₂ = cFs(2x+1) cFs(2x-1) + sFs(2x)^2`
(Eq. (23), `paper.md:276`). -/
noncomputable def hadamardT2 (x : ℝ) : ℝ :=
  cFs (2 * x + 1) * cFs (2 * x - 1) + (sFs (2 * x)) ^ 2

/-- From Equation (22), `t₁ = 1` identically by the continuous Cassini identity. -/
theorem hadamard_t1_eq_one (x : ℝ) : hadamardT1 x = 1 := by
  simp only [hadamardT1, cFs_mul_cFs_eq, sFs_sq_eq]
  ring

/-- Difference `t₂ - t₁ = 2 sFs(2x)^2` from Equations (22)–(23). -/
theorem hadamard_t2_sub_t1 (x : ℝ) :
    hadamardT2 x - hadamardT1 x = 2 * (sFs (2 * x)) ^ 2 := by
  simp only [hadamardT1, hadamardT2]
  ring

/-- Exponential expression `t₂ - t₁ = (2 / 5) * (φ^(4x) + φ^(-4x) - 2)`. -/
theorem hadamard_t2_sub_t1_rpow (x : ℝ) :
    hadamardT2 x - hadamardT1 x =
      (2 / 5 : ℝ) * (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) - 2) := by
  rw [hadamard_t2_sub_t1, sFs_sq_eq]
  ring

/-- Exact quadratic discriminant identity for Tahghighi et al. (2012) from Equations (22)–(23):
`(25 / 4)(t₁ - t₂)^2 - 10(t₁ - t₂) = (φ^(4x) - φ^(-4x))^2`. -/
theorem hadamard_discriminant_eq_sq (x : ℝ) :
    let d := hadamardT1 x - hadamardT2 x
    (25 / 4 : ℝ) * d ^ 2 - 10 * d =
      (Real.goldenRatio ^ (4 * x) - Real.goldenRatio ^ (-(4 * x))) ^ 2 := by
  intro d
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hprod : Real.goldenRatio ^ (4 * x) * Real.goldenRatio ^ (-(4 * x)) = 1 := by
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  have hd : d = -(2 / 5 : ℝ) *
      (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) - 2) := by
    have h := hadamard_t2_sub_t1_rpow x
    dsimp only [d]
    linarith
  rw [hd]
  calc (25 / 4 : ℝ) * (-(2 / 5) * (Real.goldenRatio ^ (4 * x) +
            Real.goldenRatio ^ (-(4 * x)) - 2)) ^ 2 -
          10 * (-(2 / 5) * (Real.goldenRatio ^ (4 * x) +
            Real.goldenRatio ^ (-(4 * x)) - 2))
      = (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x))) ^ 2 -
        4 * (Real.goldenRatio ^ (4 * x) * Real.goldenRatio ^ (-(4 * x))) := by
        rw [hprod]; ring
    _ = (Real.goldenRatio ^ (4 * x) - Real.goldenRatio ^ (-(4 * x))) ^ 2 := by ring

/-- Repaired Equation (21) (`paper.md:269`) for `x ≥ 0`: exact key recovery using the true
discriminant `6.25(t₁ - t₂)^2 - 10(t₁ - t₂)` (with the `+` branch). -/
theorem tahghighi_hadamard_key_recovery_nonneg {x : ℝ} (hx : 0 ≤ x) :
    let d := hadamardT1 x - hadamardT2 x
    x = (1 / 4 : ℝ) * Real.logb Real.goldenRatio
      ((2 - (5 / 2 : ℝ) * d + √((25 / 4 : ℝ) * d ^ 2 - 10 * d)) / 2) := by
  intro d
  have hsum : 2 - (5 / 2 : ℝ) * d =
      Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) := by
    have h := hadamard_t2_sub_t1_rpow x
    dsimp only [d]
    linarith
  have hge : Real.goldenRatio ^ (-(4 * x)) ≤ Real.goldenRatio ^ (4 * x) :=
    Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le (by linarith)
  rw [hadamard_discriminant_eq_sq x, Real.sqrt_sq (by linarith), hsum]
  have hsimp : (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) +
      (Real.goldenRatio ^ (4 * x) - Real.goldenRatio ^ (-(4 * x)))) / 2 =
      Real.goldenRatio ^ (4 * x) := by ring
  rw [hsimp, Real.logb_rpow Real.goldenRatio_pos Real.one_lt_goldenRatio.ne']
  ring

/-- Repaired Equation (21) (`paper.md:269`) for `x ≤ 0`: exact key recovery using the true
discriminant `6.25(t₁ - t₂)^2 - 10(t₁ - t₂)` (with the `-` branch). -/
theorem tahghighi_hadamard_key_recovery_nonpos {x : ℝ} (hx : x ≤ 0) :
    let d := hadamardT1 x - hadamardT2 x
    x = (1 / 4 : ℝ) * Real.logb Real.goldenRatio
      ((2 - (5 / 2 : ℝ) * d - √((25 / 4 : ℝ) * d ^ 2 - 10 * d)) / 2) := by
  intro d
  have hsum : 2 - (5 / 2 : ℝ) * d =
      Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) := by
    have h := hadamard_t2_sub_t1_rpow x
    dsimp only [d]
    linarith
  have hle : Real.goldenRatio ^ (4 * x) ≤ Real.goldenRatio ^ (-(4 * x)) :=
    Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le (by linarith)
  have hrad : (Real.goldenRatio ^ (4 * x) - Real.goldenRatio ^ (-(4 * x))) ^ 2 =
      (Real.goldenRatio ^ (-(4 * x)) - Real.goldenRatio ^ (4 * x)) ^ 2 := by ring
  rw [hadamard_discriminant_eq_sq x, hrad, Real.sqrt_sq (by linarith), hsum]
  have hsimp : (Real.goldenRatio ^ (4 * x) + Real.goldenRatio ^ (-(4 * x)) -
      (Real.goldenRatio ^ (-(4 * x)) - Real.goldenRatio ^ (4 * x))) / 2 =
      Real.goldenRatio ^ (4 * x) := by ring
  rw [hsimp, Real.logb_rpow Real.goldenRatio_pos Real.one_lt_goldenRatio.ne']
  ring

/-- Literal radicand printed inside the square root of Equation (21) (`paper.md:269`):
`6.25(t₁ - t₂)^2 + 5(t₁ - t₂)`. -/
noncomputable def paperEq21Discriminant (t₁ t₂ : ℝ) : ℝ :=
  (25 / 4 : ℝ) * (t₁ - t₂) ^ 2 + 5 * (t₁ - t₂)

/-- Source-note counterexample for literal Equation (21) (`paper.md:269`):
at `x = 1 / 4`, the literal discriminant `6.25(t₁ - t₂)^2 + 5(t₁ - t₂)` is strictly negative. -/
theorem paper_eq21_discriminant_neg :
    paperEq21Discriminant (hadamardT1 (1 / 4)) (hadamardT2 (1 / 4)) < 0 := by
  have h1 : Real.goldenRatio ^ (4 * (1 / 4 : ℝ)) = Real.goldenRatio := by norm_num
  have h2 : Real.goldenRatio ^ (-(4 * (1 / 4 : ℝ))) = Real.goldenRatio⁻¹ := by
    rw [show -(4 * (1 / 4 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hsum : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
    rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]
  have hd : hadamardT1 (1 / 4) - hadamardT2 (1 / 4) = -(2 / 5 : ℝ) * (√5 - 2) := by
    have h := hadamard_t2_sub_t1_rpow (1 / 4)
    rw [h1, h2, hsum] at h
    linarith
  have hgt2 : (2 : ℝ) < √5 := by
    have : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt4 : √5 < 4 := by
    have : (4 : ℝ) = √(4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [paperEq21Discriminant, hd]
  have hfact : (25 / 4 : ℝ) * (-(2 / 5) * (√5 - 2)) ^ 2 + 5 * (-(2 / 5) * (√5 - 2)) =
      (√5 - 2) * (√5 - 4) := by ring
  rw [hfact]
  nlinarith

/-- Literal LHS printed in Equation (24) (`paper.md:282`), missing the factor `cFs(2x - 1)`
and the square on `sFs(2x)`. -/
noncomputable def paperEq24LHS (x : ℝ) : ℝ :=
  (Real.goldenRatio ^ (2 * x + 1) + Real.goldenRatio ^ (-(2 * x + 1))) / 5 -
    (Real.goldenRatio ^ (2 * x) - Real.goldenRatio ^ (-(2 * x))) / 5

/-- Literal LHS printed in Equation (25) (`paper.md:283`). -/
noncomputable def paperEq25LHS (x : ℝ) : ℝ :=
  (Real.goldenRatio ^ (2 * x + 1) + Real.goldenRatio ^ (-(2 * x + 1))) / 5 +
    (Real.goldenRatio ^ (2 * x) - Real.goldenRatio ^ (-(2 * x))) / 5

/-- Source-note counterexample for literal Equation (24) (`paper.md:282`):
at `x = 0`, `hadamardT1 0 = 1`, whereas `paperEq24LHS 0 = √5 / 5 ≠ 1`. -/
theorem paper_eq24_counterexample : paperEq24LHS 0 ≠ hadamardT1 0 := by
  rw [hadamard_t1_eq_one, paperEq24LHS]
  have h1 : Real.goldenRatio ^ (2 * (0 : ℝ) + 1) = Real.goldenRatio := by norm_num
  have h2 : Real.goldenRatio ^ (-(2 * (0 : ℝ) + 1)) = Real.goldenRatio⁻¹ := by
    rw [show -(2 * (0 : ℝ) + 1) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hsum : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
    rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]
  rw [h1, h2, hsum]
  simp only [mul_zero, neg_zero, Real.rpow_zero, sub_self, zero_div, sub_zero]
  intro h
  have hsq : (√5 / 5 : ℝ) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Source-note counterexample for literal Equation (25) (`paper.md:283`):
at `x = 0`, `hadamardT2 0 = 1`, whereas `paperEq25LHS 0 = √5 / 5 ≠ 1`. -/
theorem paper_eq25_counterexample : paperEq25LHS 0 ≠ hadamardT2 0 := by
  have ht2 : hadamardT2 0 = 1 := by
    have h := hadamard_t2_sub_t1 0
    have h1 := hadamard_t1_eq_one 0
    have hs : sFs (2 * 0) = 0 := by simp [sFs]
    rw [h1, hs] at h
    linarith
  rw [ht2, paperEq25LHS]
  have h1 : Real.goldenRatio ^ (2 * (0 : ℝ) + 1) = Real.goldenRatio := by norm_num
  have h2 : Real.goldenRatio ^ (-(2 * (0 : ℝ) + 1)) = Real.goldenRatio⁻¹ := by
    rw [show -(2 * (0 : ℝ) + 1) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hsum : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
    rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]
  rw [h1, h2, hsum]
  simp only [mul_zero, neg_zero, Real.rpow_zero, sub_self, zero_div, add_zero]
  intro h
  have hsq : (√5 / 5 : ℝ) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### Tahghighi et al. CPA on Generalized `k`-Golden Cryptography (Eqs. (26)–(27)) -/

/-- The `k`-metallic mean `σ_k = (k + √(k^2 + 4)) / 2` (Gazale / Stakhov [15], `paper.md:289`). -/
noncomputable def metallicMean (k : ℝ) : ℝ :=
  (k + √(k ^ 2 + 4)) / 2

/-- For every `k : ℝ`, `0 < metallicMean k`. -/
theorem metallicMean_pos (k : ℝ) : 0 < metallicMean k := by
  have hsq : k ^ 2 < k ^ 2 + 4 := by linarith
  have habs : |k| < √(k ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg k) hsq
  have hneg : -k ≤ |k| := neg_le_abs k
  simp only [metallicMean]
  linarith

/-- For every `0 < k`, `1 < metallicMean k`. -/
theorem one_lt_metallicMean {k : ℝ} (hk : 0 < k) : 1 < metallicMean k := by
  have hgt2 : (2 : ℝ) < √(k ^ 2 + 4) := by
    have : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  simp only [metallicMean]
  linarith

/-- Characteristic quadratic equation `σ_k^2 = k * σ_k + 1`. -/
theorem metallicMean_sq (k : ℝ) : (metallicMean k) ^ 2 = k * metallicMean k + 1 := by
  have hrad : (√(k ^ 2 + 4)) ^ 2 = k ^ 2 + 4 := Real.sq_sqrt (by positivity)
  simp only [metallicMean]
  calc ((k + √(k ^ 2 + 4)) / 2) ^ 2
      = (k ^ 2 + 2 * k * √(k ^ 2 + 4) + (√(k ^ 2 + 4)) ^ 2) / 4 := by ring
    _ = (k ^ 2 + 2 * k * √(k ^ 2 + 4) + (k ^ 2 + 4)) / 4 := by rw [hrad]
    _ = k * ((k + √(k ^ 2 + 4)) / 2) + 1 := by ring

/-- Equation (26) (`paper.md:289`): `k = (σ_k^2 - 1) / σ_k` for all `k : ℝ`. -/
theorem genGolden_eq26 (k : ℝ) :
    k = ((metallicMean k) ^ 2 - 1) / metallicMean k := by
  have hne : metallicMean k ≠ 0 := (metallicMean_pos k).ne'
  rw [metallicMean_sq k]
  field_simp [hne]
  ring

/-- Reciprocal identity `σ_k⁻¹ = σ_k - k`. -/
theorem metallicMean_inv (k : ℝ) : (metallicMean k)⁻¹ = metallicMean k - k := by
  apply inv_eq_of_mul_eq_one_right
  calc metallicMean k * (metallicMean k - k)
      = (metallicMean k) ^ 2 - k * metallicMean k := by ring
    _ = 1 := by rw [metallicMean_sq k]; ring

/-- Sum with reciprocal `σ_k + σ_k⁻¹ = √(k^2 + 4)`. -/
theorem metallicMean_add_inv (k : ℝ) :
    metallicMean k + (metallicMean k)⁻¹ = √(k ^ 2 + 4) := by
  rw [metallicMean_inv k]
  simp only [metallicMean]
  ring

/-- Generalized `k`-hyperbolic Fibonacci sine `sFs_k(x) = (σ_k^x - σ_k^(-x)) / √(k^2 + 4)`. -/
noncomputable def sFsGen (k x : ℝ) : ℝ :=
  ((metallicMean k) ^ x - (metallicMean k) ^ (-x)) / √(k ^ 2 + 4)

/-- Generalized `k`-hyperbolic Fibonacci cosine `cFs_k(x) = (σ_k^x + σ_k^(-x)) / √(k^2 + 4)`. -/
noncomputable def cFsGen (k x : ℝ) : ℝ :=
  ((metallicMean k) ^ x + (metallicMean k) ^ (-x)) / √(k ^ 2 + 4)

/-- First branch of Equation (27) (`paper.md:295`): for `0 < k` and `x : ℝ`,
with `t₁ = sFs_k(2x)` and `t₃ = cFs_k(2x - 1)`, `x = (1 / 2) * log_{σ_k} (t₁ * σ_k + t₃)`. -/
theorem genGolden_eq27_first {k : ℝ} (hk : 0 < k) (x : ℝ) :
    let σ := metallicMean k
    let t₁ := sFsGen k (2 * x)
    let t₃ := cFsGen k (2 * x - 1)
    x = (1 / 2 : ℝ) * Real.logb σ (t₁ * σ + t₃) := by
  intro σ t₁ t₃
  have hpos : 0 < σ := metallicMean_pos k
  have hgt1 : 1 < σ := one_lt_metallicMean hk
  have hrad : √(k ^ 2 + 4) ≠ 0 := by positivity
  have h1 : σ ^ (2 * x) * σ = σ ^ (2 * x + 1) := by
    rw [← Real.rpow_add_one hpos.ne']
  have h2 : σ ^ (-(2 * x)) * σ = σ ^ (-(2 * x - 1)) := by
    have : -(2 * x) + 1 = -(2 * x - 1) := by ring
    rw [← this, Real.rpow_add_one hpos.ne']
  have h3 : σ ^ (2 * x + 1) + σ ^ (2 * x - 1) = σ ^ (2 * x) * (σ + σ⁻¹) := by
    have ha : σ ^ (2 * x + 1) = σ ^ (2 * x) * σ := h1.symm
    have hb : σ ^ (2 * x - 1) = σ ^ (2 * x) * σ⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
    rw [ha, hb]
    ring
  have hcomb : t₁ * σ + t₃ = σ ^ (2 * x) := by
    simp only [t₁, t₃, sFsGen, cFsGen, σ]
    calc ((metallicMean k) ^ (2 * x) - (metallicMean k) ^ (-(2 * x))) / √(k ^ 2 + 4) *
            metallicMean k +
          ((metallicMean k) ^ (2 * x - 1) + (metallicMean k) ^ (-(2 * x - 1))) / √(k ^ 2 + 4)
        = ((metallicMean k) ^ (2 * x) * metallicMean k -
            (metallicMean k) ^ (-(2 * x)) * metallicMean k +
            (metallicMean k) ^ (2 * x - 1) + (metallicMean k) ^ (-(2 * x - 1))) /
            √(k ^ 2 + 4) := by ring
      _ = ((metallicMean k) ^ (2 * x + 1) + (metallicMean k) ^ (2 * x - 1)) /
            √(k ^ 2 + 4) := by rw [h1, h2]; ring
      _ = ((metallicMean k) ^ (2 * x) * (metallicMean k + (metallicMean k)⁻¹)) /
            √(k ^ 2 + 4) := by rw [h3]
      _ = ((metallicMean k) ^ (2 * x) * √(k ^ 2 + 4)) / √(k ^ 2 + 4) := by
            rw [metallicMean_add_inv k]
      _ = (metallicMean k) ^ (2 * x) := mul_div_cancel_right₀ _ hrad
  rw [hcomb, Real.logb_rpow hpos hgt1.ne']
  ring

/-- Second branch of Equation (27) (`paper.md:295`): for `0 < k` and `x : ℝ`,
with `t₁ = sFs_k(2x)` and `t₂ = cFs_k(2x + 1)`, `x = (1 / 2) * log_{σ_k} (t₁ * σ_k⁻¹ + t₂)`. -/
theorem genGolden_eq27_second {k : ℝ} (hk : 0 < k) (x : ℝ) :
    let σ := metallicMean k
    let t₁ := sFsGen k (2 * x)
    let t₂ := cFsGen k (2 * x + 1)
    x = (1 / 2 : ℝ) * Real.logb σ (t₁ * σ⁻¹ + t₂) := by
  intro σ t₁ t₃
  have hpos : 0 < σ := metallicMean_pos k
  have hgt1 : 1 < σ := one_lt_metallicMean hk
  have hrad : √(k ^ 2 + 4) ≠ 0 := by positivity
  have h1 : σ ^ (2 * x) * σ⁻¹ = σ ^ (2 * x - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
  have h2 : σ ^ (-(2 * x)) * σ⁻¹ = σ ^ (-(2 * x + 1)) := by
    have : -(2 * x + 1) = -(2 * x) + (-1) := by ring
    rw [this, Real.rpow_add hpos, Real.rpow_neg_one]
  have h3 : σ ^ (2 * x - 1) + σ ^ (2 * x + 1) = σ ^ (2 * x) * (σ + σ⁻¹) := by
    have ha : σ ^ (2 * x + 1) = σ ^ (2 * x) * σ := by
      rw [Real.rpow_add_one hpos.ne']
    rw [← h1, ha]
    ring
  have hcomb : t₁ * σ⁻¹ + t₃ = σ ^ (2 * x) := by
    simp only [t₁, t₃, sFsGen, cFsGen, σ]
    calc ((metallicMean k) ^ (2 * x) - (metallicMean k) ^ (-(2 * x))) / √(k ^ 2 + 4) *
            (metallicMean k)⁻¹ +
          ((metallicMean k) ^ (2 * x + 1) + (metallicMean k) ^ (-(2 * x + 1))) / √(k ^ 2 + 4)
        = ((metallicMean k) ^ (2 * x) * (metallicMean k)⁻¹ -
            (metallicMean k) ^ (-(2 * x)) * (metallicMean k)⁻¹ +
            (metallicMean k) ^ (2 * x + 1) + (metallicMean k) ^ (-(2 * x + 1))) /
            √(k ^ 2 + 4) := by ring
      _ = ((metallicMean k) ^ (2 * x - 1) + (metallicMean k) ^ (2 * x + 1)) /
            √(k ^ 2 + 4) := by rw [h1, h2]; ring
      _ = ((metallicMean k) ^ (2 * x) * (metallicMean k + (metallicMean k)⁻¹)) /
            √(k ^ 2 + 4) := by rw [h3]
      _ = ((metallicMean k) ^ (2 * x) * √(k ^ 2 + 4)) / √(k ^ 2 + 4) := by
            rw [metallicMean_add_inv k]
      _ = (metallicMean k) ^ (2 * x) := mul_div_cancel_right₀ _ hrad
  rw [hcomb, Real.logb_rpow hpos hgt1.ne']
  ring

end Papers.arxiv_1501_03617
