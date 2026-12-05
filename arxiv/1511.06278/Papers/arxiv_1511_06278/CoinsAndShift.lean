module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, Jennifer H. Watkins,
   "Quantum Walks with Gremlin", arXiv:1511.06278, https://arxiv.org/abs/1511.06278. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover
public import Papers.arxiv_1511_06278.Machine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unitary Coin Operators, Reflecting Axis Shifts, and Distributed Gremlin Evolution

This module formalizes the quantum walk coins (`H`, `Y`, `R`), reflecting shift operators, and
the exact equivalence between global unitary evolution $U = S \cdot (\bigoplus_v C_v)$ and
distributed Gremlin traverser execution (`sack(coin).union(shift . out / reflect)` with merge)
from Rodriguez and Watkins, *Quantum Walks with Gremlin* (`arXiv:1511.06278`,
`main.tex`, lines 212–236, 419–467, 515–655).

## Main definitions

- `Papers.arxiv_1511_06278.hadamardCoin`: the 2×2 Hadamard coin $H$ (`main.tex:214-217`),
  bridged to `Cslib.Quantum.Gate.hadamardMatrix`.
- `Papers.arxiv_1511_06278.balancedCoin`: the 2×2 balanced coin $Y$ (`main.tex:221-225, 453-457`).
- `Papers.arxiv_1511_06278.reflectCoin`: the 2×2 boundary reflection/swap coin (`main.tex:521`).
- `Papers.arxiv_1511_06278.groverCoin`: the 4×4 Grover coin $R$ (`main.tex:567-573`), defined
  directly via `PaperLib.LinearAlgebra.Matrix.Permutative.Grover`'s `Matrix.groverMatrix 4 ℂ`.
- `Papers.arxiv_1511_06278.AxisGraph`: directed graph with involutive opposite directions and
  symmetric partial neighbor maps supporting boundary/barrier reflection (`main.tex:515-655`).
- `Papers.arxiv_1511_06278.AxisGraph.shiftEquiv`, `shiftMatrix`, `stepMatrix`,
  `gremlinStep`, and `gremlinStepInv`: reflecting shift bijection, global step operator
  $U = S \cdot (\bigoplus_v C_v)$, and distributed forward/reverse Gremlin traversals.

## Main results

- `Papers.arxiv_1511_06278.hadamardCoin_mem_unitaryGroup`, `balancedCoin_mem_unitaryGroup`,
  `reflectCoin_mem_unitaryGroup`, `groverMatrix_mem_unitaryGroup`, and
  `groverCoin_mem_unitaryGroup`: unitarity of all coins used in the paper.
- `Papers.arxiv_1511_06278.AxisGraph.shiftMatrix_mem_unitaryGroup` and
  `stepMatrix_mem_unitaryGroup`: exact unitarity of reflecting shifts and heterogeneous-coin
  walks on any `AxisGraph`.
- `Papers.arxiv_1511_06278.AxisGraph.gremlinStep_eq_stepMatrix_mulVec`,
  `sum_vertexProb_gremlinStep_iterate`, and `gremlinStepInv_iterate_gremlinStep_iterate`:
  equivalence of distributed Gremlin semantics with $U^n$, conservation of probability, and exact
  reversibility (`main.tex:188, 233-235, 419-437`).
-/

public section

namespace Papers.arxiv_1511_06278

open scoped BigOperators Matrix Kronecker

/-! ### Unitary coin operators (`H`, `Y`, `reflect`, and Grover `R`) -/

/-- The normalization scalar $1 / \sqrt{2} \in \mathbb{C}$ shared by the 2×2 coins `H` and `Y`. -/
noncomputable def invSqrtTwo : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ)

/-- `invSqrtTwo` is self-conjugate (real). -/
@[simp]
theorem star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  simp [invSqrtTwo]

/-- Squaring `invSqrtTwo` yields `1 / 2` in `ℂ`. -/
@[simp]
theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = (2 : ℂ)⁻¹ := by
  rw [invSqrtTwo, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

/-- `invSqrtTwo ^ 2 = 2⁻¹` in `ℂ`. -/
@[simp]
theorem invSqrtTwo_sq : invSqrtTwo ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, invSqrtTwo_mul_self]

/-- The squared norm of `invSqrtTwo` is `1 / 2` in `ℝ`. -/
@[simp]
theorem norm_invSqrtTwo_sq : ‖invSqrtTwo‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [invSqrtTwo, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by norm_num)]

/-- The 2×2 Hadamard coin $H = \frac{1}{\sqrt{2}}\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$
(`main.tex:214-217, 313-316`). -/
noncomputable def hadamardCoin : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (if i = 1 ∧ j = 1 then (-1 : ℂ) else 1) * invSqrtTwo

/-- Equivalence between `Fin 2` (`0 = left`, `1 = right`) and `Bool` (`false`, `true`). -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := decide (i = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- `hadamardCoin` coincides with `Cslib.Quantum.Gate.hadamardMatrix` reindexed along
`Fin 2 ≃ Bool`. -/
theorem hadamardCoin_eq_reindex_hadamardMatrix :
    hadamardCoin =
      Cslib.Quantum.Gate.hadamardMatrix.reindex finTwoEquivBool.symm finTwoEquivBool.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardCoin, Cslib.Quantum.Gate.hadamardMatrix, finTwoEquivBool, invSqrtTwo]

/-- The Hadamard coin is Hermitian ($H^\dagger = H$). -/
theorem hadamardCoin_isHermitian : hadamardCoin.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardCoin, Matrix.conjTranspose_apply]

/-- Explicit entries of `hadamardCoin`. -/
@[simp]
theorem hadamardCoin_apply_00 : hadamardCoin 0 0 = invSqrtTwo := by
  simp [hadamardCoin]

/-- `(0, 1)` entry of `hadamardCoin`. -/
@[simp]
theorem hadamardCoin_apply_01 : hadamardCoin 0 1 = invSqrtTwo := by
  simp [hadamardCoin]

/-- `(1, 0)` entry of `hadamardCoin`. -/
@[simp]
theorem hadamardCoin_apply_10 : hadamardCoin 1 0 = invSqrtTwo := by
  simp [hadamardCoin]

/-- `(1, 1)` entry of `hadamardCoin`. -/
@[simp]
theorem hadamardCoin_apply_11 : hadamardCoin 1 1 = -invSqrtTwo := by
  simp [hadamardCoin]

/-- The Hadamard coin is involutory ($H^2 = I$). -/
theorem hadamardCoin_mul_self : hadamardCoin * hadamardCoin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, invSqrtTwo_mul_self] <;>
    norm_num

/-- The Hadamard coin is unitary ($H^\dagger H = I$, `main.tex:227`). -/
theorem hadamardCoin_mem_unitaryGroup : hadamardCoin ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self hadamardCoin_isHermitian hadamardCoin_mul_self

/-- The 2×2 balanced coin $Y = \frac{1}{\sqrt{2}}\begin{bmatrix} 1 & i \\ i & 1 \end{bmatrix}$
(`main.tex:221-225, 453-457`). -/
noncomputable def balancedCoin : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℂ) else Complex.I) * invSqrtTwo

/-- `(0, 0)` entry of `balancedCoin`. -/
@[simp]
theorem balancedCoin_apply_00 : balancedCoin 0 0 = invSqrtTwo := by
  simp [balancedCoin]

/-- `(0, 1)` entry of `balancedCoin`. -/
@[simp]
theorem balancedCoin_apply_01 : balancedCoin 0 1 = Complex.I * invSqrtTwo := by
  simp [balancedCoin]

/-- `(1, 0)` entry of `balancedCoin`. -/
@[simp]
theorem balancedCoin_apply_10 : balancedCoin 1 0 = Complex.I * invSqrtTwo := by
  simp [balancedCoin]

/-- `(1, 1)` entry of `balancedCoin`. -/
@[simp]
theorem balancedCoin_apply_11 : balancedCoin 1 1 = invSqrtTwo := by
  simp [balancedCoin]

/-- The balanced coin `Y` is symmetric ($Y^\top = Y$). -/
theorem balancedCoin_transpose : balancedCoinᵀ = balancedCoin := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [balancedCoin]

/-- The balanced coin `Y` is unitary ($Y^\dagger Y = I$, `main.tex:227`). -/
theorem balancedCoin_mem_unitaryGroup : balancedCoin ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change balancedCoinᴴ * balancedCoin = 1
  have hconj : starRingEnd ℂ invSqrtTwo = invSqrtTwo := star_invSqrtTwo
  ext i j
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      balancedCoin_apply_00, balancedCoin_apply_10, Complex.star_def, map_mul, Complex.conj_I,
      hconj, Matrix.one_apply_eq]
    calc invSqrtTwo * invSqrtTwo + -Complex.I * invSqrtTwo * (Complex.I * invSqrtTwo)
      _ = invSqrtTwo * invSqrtTwo - (Complex.I * Complex.I) * (invSqrtTwo * invSqrtTwo) := by ring
      _ = (2 : ℂ)⁻¹ - (-1) * (2 : ℂ)⁻¹ := by rw [invSqrtTwo_mul_self, Complex.I_mul_I]
      _ = 1 := by ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      balancedCoin_apply_00, balancedCoin_apply_01, balancedCoin_apply_10, balancedCoin_apply_11,
      Complex.star_def, map_mul, Complex.conj_I, hconj, Matrix.one_apply_ne, ne_eq,
      Fin.zero_ne_one, not_false_eq_true]
    ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      balancedCoin_apply_00, balancedCoin_apply_01, balancedCoin_apply_10, balancedCoin_apply_11,
      Complex.star_def, map_mul, Complex.conj_I, hconj, Matrix.one_apply_ne, ne_eq,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true]
    ring
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      balancedCoin_apply_01, balancedCoin_apply_11, Complex.star_def, map_mul, Complex.conj_I,
      hconj, Matrix.one_apply_eq]
    calc -Complex.I * invSqrtTwo * (Complex.I * invSqrtTwo) + invSqrtTwo * invSqrtTwo
      _ = -(Complex.I * Complex.I) * (invSqrtTwo * invSqrtTwo) + invSqrtTwo * invSqrtTwo := by ring
      _ = -(-1) * (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [invSqrtTwo_mul_self, Complex.I_mul_I]
      _ = 1 := by ring

/-- The 2×2 spin-reflection matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ swapping left
and right spin components (`main.tex:521`). -/
def reflectCoin : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- `reflectCoin` is Hermitian. -/
theorem reflectCoin_isHermitian : reflectCoin.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectCoin, Matrix.conjTranspose_apply]

/-- `reflectCoin` is involutory. -/
theorem reflectCoin_mul_self : reflectCoin * reflectCoin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectCoin, Matrix.mul_apply, Fin.sum_univ_two]

/-- `reflectCoin` is unitary (`main.tex:551`). -/
theorem reflectCoin_mem_unitaryGroup : reflectCoin ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self reflectCoin_isHermitian reflectCoin_mul_self

/-- `reflectCoin` commutes with `balancedCoin` ($X Y = Y X$). -/
theorem reflectCoin_mul_balancedCoin : reflectCoin * balancedCoin = balancedCoin * reflectCoin := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectCoin, balancedCoin, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every `n × n` Grover diffusion matrix `Matrix.groverMatrix n ℂ` (`PaperLib`) is Hermitian. -/
theorem groverMatrix_isHermitian (n : ℕ) : (Matrix.groverMatrix n ℂ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.groverMatrix_apply]
  by_cases h : j = i
  · subst h
    simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

/-- Every `n × n` Grover diffusion matrix `Matrix.groverMatrix n ℂ` (`n ≥ 1`) is unitary. -/
theorem groverMatrix_mem_unitaryGroup {n : ℕ} (hn : 0 < n) :
    Matrix.groverMatrix n ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self (groverMatrix_isHermitian n)
    (Matrix.groverMatrix_mul_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))

/-- The 4×4 Grover coin $R = \frac{1}{2}\begin{bmatrix} -1 & 1 & 1 & 1 \\ 1 & -1 & 1 & 1 \\
1 & 1 & -1 & 1 \\ 1 & 1 & 1 & -1 \end{bmatrix}$ (`main.tex:567-573`), defined directly as
`Matrix.groverMatrix 4 ℂ` from `PaperLib.LinearAlgebra.Matrix.Permutative.Grover`. -/
noncomputable abbrev groverCoin : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.groverMatrix 4 ℂ

/-- Diagonal entries of `groverCoin` equal `-1 / 2` (`main.tex:565-573`). -/
theorem groverCoin_apply_diag (i : Fin 4) : groverCoin i i = -(2 : ℂ)⁻¹ := by
  rw [groverCoin, Matrix.groverMatrix_apply]
  simp only [↓reduceIte]
  norm_num

/-- Off-diagonal entries of `groverCoin` equal `1 / 2` (`main.tex:565-573`). -/
theorem groverCoin_apply_offDiag {i j : Fin 4} (h : i ≠ j) : groverCoin i j = (2 : ℂ)⁻¹ := by
  rw [groverCoin, Matrix.groverMatrix_apply]
  simp only [h, ↓reduceIte, sub_zero]
  norm_num

/-- The 4×4 Grover coin is unitary (`main.tex:565`). -/
theorem groverCoin_mem_unitaryGroup : groverCoin ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  groverMatrix_mem_unitaryGroup (by decide)

/-- The 4×4 Grover coin is involutory ($R^2 = I_4$). -/
theorem groverCoin_mul_self : groverCoin * groverCoin = 1 :=
  Matrix.groverMatrix_mul_self (by norm_num)

/-- Applying `groverCoin` to the initial spin-up basis vector `[0, 0, 1, 0]ᵀ` scales the `up`
component by `-1 / 2` and each orthogonal direction by `1 / 2` (`main.tex:562, 565`). -/
theorem groverCoin_mulVec_up :
    groverCoin *ᵥ ![(0 : ℂ), 0, 1, 0] = ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹, -(2 : ℂ)⁻¹, (2 : ℂ)⁻¹] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, groverCoin, Matrix.groverMatrix_apply] <;>
    norm_num

/-! ### General reflecting axis-symmetric graph shift (`AxisGraph`) and Gremlin semantics -/

/-- A directed graph with paired opposite directions `opp : D → D` and a partial neighbor map
`step : V → D → Option V` satisfying bidirectional symmetry: vertex `v` has a `d`-edge to `w`
iff `w` has an `opp d`-edge back to `v`. Missing edges represent boundaries or barriers at which
quantum walkers reflect to the opposite spin direction (`main.tex:515-655`). -/
@[ext]
structure AxisGraph (V D : Type*) where
  /-- Opposite direction involution (e.g., `left ↔ right`, `up ↔ down`). -/
  opp : D → D
  /-- `opp` is an involution (`opp (opp d) = d`). -/
  opp_involutive : Function.Involutive opp
  /-- Partial outgoing neighbor in direction `d`; `none` marks a boundary or barrier. -/
  step : V → D → Option V
  /-- Bidirectionality along opposite axes. -/
  step_symm : ∀ v w d, step v d = some w ↔ step w (opp d) = some v

namespace AxisGraph

/-- Forward reflecting shift map on `V × D`: move along `step v d` when an outgoing edge exists,
and reflect in place to `(v, opp d)` at a boundary or barrier (`main.tex:533-538, 617-632`). -/
def shiftFn {V D : Type*} (G : AxisGraph V D) (p : V × D) : V × D :=
  match G.step p.1 p.2 with
  | some w => (w, p.2)
  | none => (p.1, G.opp p.2)

/-- Inverse reflecting shift map on `V × D`: step backward along `opp d` when an incoming edge
exists, and reflect in place otherwise (`main.tex:431-434`). -/
def shiftInvFn {V D : Type*} (G : AxisGraph V D) (p : V × D) : V × D :=
  match G.step p.1 (G.opp p.2) with
  | some w => (w, p.2)
  | none => (p.1, G.opp p.2)

/-- `shiftInvFn` is a left inverse of `shiftFn`. -/
theorem shiftInvFn_shiftFn {V D : Type*} (G : AxisGraph V D) (p : V × D) :
    G.shiftInvFn (G.shiftFn p) = p := by
  rcases p with ⟨v, d⟩
  simp only [shiftFn, shiftInvFn]
  cases h : G.step v d with
  | some w =>
    have hw : G.step w (G.opp d) = some v := (G.step_symm v w d).mp h
    simp [hw]
  | none =>
    simp [G.opp_involutive d, h]

/-- `shiftInvFn` is a right inverse of `shiftFn`. -/
theorem shiftFn_shiftInvFn {V D : Type*} (G : AxisGraph V D) (p : V × D) :
    G.shiftFn (G.shiftInvFn p) = p := by
  rcases p with ⟨v, d⟩
  simp only [shiftFn, shiftInvFn]
  cases h : G.step v (G.opp d) with
  | some w =>
    have hw : G.step w d = some v := by
      simpa [G.opp_involutive d] using (G.step_symm v w (G.opp d)).mp h
    simp [hw]
  | none =>
    simp [G.opp_involutive d, h]

/-- The reflecting shift on any `AxisGraph` is a bijection on `V × D`. -/
def shiftEquiv {V D : Type*} (G : AxisGraph V D) : Equiv.Perm (V × D) where
  toFun := G.shiftFn
  invFun := G.shiftInvFn
  left_inv := G.shiftInvFn_shiftFn
  right_inv := G.shiftFn_shiftInvFn

/-- Forward evaluation of `shiftEquiv` when an edge `v →_d w` exists. -/
theorem shiftEquiv_of_step_some {V D : Type*} (G : AxisGraph V D) {v w : V} {d : D}
    (h : G.step v d = some w) :
    G.shiftEquiv (v, d) = (w, d) := by
  simp [shiftEquiv, shiftFn, h]

/-- Forward evaluation of `shiftEquiv` at a boundary or barrier (`step v d = none`). -/
theorem shiftEquiv_of_step_none {V D : Type*} (G : AxisGraph V D) {v : V} {d : D}
    (h : G.step v d = none) :
    G.shiftEquiv (v, d) = (v, G.opp d) := by
  simp [shiftEquiv, shiftFn, h]

/-- Global reflecting shift matrix $S$ on `V × D`, sending $|v, d\rangle \mapsto |S(v, d)\rangle$
(`main.tex:229, 551, 645`). -/
def shiftMatrix {V D : Type*} [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) :
    Matrix (V × D) (V × D) ℂ :=
  (G.shiftEquiv⁻¹).permMatrix ℂ

/-- The reflecting shift matrix `G.shiftMatrix` is unitary (`main.tex:551, 645`). -/
theorem shiftMatrix_mem_unitaryGroup {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) :
    G.shiftMatrix ∈ Matrix.unitaryGroup (V × D) ℂ :=
  permMatrix_mem_unitaryGroup G.shiftEquiv⁻¹

/-- Action of `G.shiftMatrix` on a global vector pulls back along `G.shiftEquiv.symm`. -/
theorem shiftMatrix_mulVec {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) (ψ : V × D → ℂ) (p : V × D) :
    (G.shiftMatrix *ᵥ ψ) p = ψ (G.shiftEquiv.symm p) := by
  rw [shiftMatrix, Matrix.permMatrix_mulVec]
  rfl

/-- Action of `G.shiftMatrix` on a basis ket $|v, d\rangle$ yields
$|G.\mathrm{shiftEquiv}(v, d)\rangle$ (`main.tex:229`). -/
theorem shiftMatrix_mulVec_ket {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) (v : V) (d : D) :
    G.shiftMatrix *ᵥ (Cslib.Quantum.ket (v, d)).ofLp =
      (Cslib.Quantum.ket (G.shiftEquiv (v, d))).ofLp := by
  ext p
  rw [shiftMatrix_mulVec, Cslib.Quantum.ket_apply, Cslib.Quantum.ket_apply]
  have hiff : G.shiftEquiv.symm p = (v, d) ↔ p = G.shiftEquiv (v, d) :=
    G.shiftEquiv.symm_apply_eq
  simp [hiff]

/-- Complete one-step quantum walk operator $U = S \cdot (\bigoplus_v C_v)$ on `G` with
vertex-dependent coins `C : V → Matrix D D ℂ` (`main.tex:233, 551`). -/
def stepMatrix {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (G : AxisGraph V D) (C : V → Matrix D D ℂ) : Matrix (V × D) (V × D) ℂ :=
  G.shiftMatrix * vertexCoinMatrix C

/-- For a uniform coin `C₀`, `G.stepMatrix (fun _ ↦ C₀)` equals $S \cdot (I \otimes C_0)$
(`main.tex:233`). -/
theorem stepMatrix_const {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (G : AxisGraph V D) (C₀ : Matrix D D ℂ) :
    G.stepMatrix (fun _ ↦ C₀) = G.shiftMatrix * ((1 : Matrix V V ℂ) ⊗ₖ C₀) := by
  rw [stepMatrix, vertexCoinMatrix_const_eq_one_kronecker]

/-- The one-step operator `G.stepMatrix C` is unitary whenever every vertex coin `C v` is
unitary (`main.tex:235, 551, 645`). -/
theorem stepMatrix_mem_unitaryGroup {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) {C : V → Matrix D D ℂ}
    (hC : ∀ v, C v ∈ Matrix.unitaryGroup D ℂ) :
    G.stepMatrix C ∈ Matrix.unitaryGroup (V × D) ℂ :=
  Submonoid.mul_mem _ G.shiftMatrix_mem_unitaryGroup (vertexCoinMatrix_mem_unitaryGroup hC)

/-- Every `n`-step iterate `(G.stepMatrix C) ^ n` is unitary (`main.tex:235`). -/
theorem stepMatrix_pow_mem_unitaryGroup {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) {C : V → Matrix D D ℂ}
    (hC : ∀ v, C v ∈ Matrix.unitaryGroup D ℂ) (n : ℕ) :
    G.stepMatrix C ^ n ∈ Matrix.unitaryGroup (V × D) ℂ :=
  unitaryGroup_pow_mem (G.stepMatrix_mem_unitaryGroup hC) n

/-- Distributed Gremlin operational step on vertex-spin maps `ψ : V → D → ℂ`:
at each vertex `u`, apply coin `C u`, split/project each spin component `e` across `G.shiftEquiv`
(traversing outgoing edges or reflecting at barriers), and merge all traversers arriving at `(v, d)`
by pairwise complex addition (`main.tex:156, 235, 340-350, 529-543, 613-635`). -/
def gremlinStep {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (G : AxisGraph V D) (C : V → Matrix D D ℂ) (ψ : V → D → ℂ) (v : V) (d : D) : ℂ :=
  ∑ u : V, ∑ e : D, if G.shiftEquiv (u, e) = (v, d) then (C u *ᵥ ψ u) e else 0

/-- Exact equivalence between distributed Gremlin execution `G.gremlinStep` and global unitary
matrix-vector multiplication by $U = S \cdot (\bigoplus_v C_v)$ (`main.tex:174, 233-235`). -/
theorem gremlinStep_eq_stepMatrix_mulVec {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) (C : V → Matrix D D ℂ)
    (ψ : V → D → ℂ) :
    wavefunctionOfDistributed (G.gremlinStep C ψ) =
      WithLp.toLp 2 (G.stepMatrix C *ᵥ (wavefunctionOfDistributed ψ).ofLp) := by
  ext ⟨v, d⟩
  simp only [wavefunctionOfDistributed_apply, gremlinStep, stepMatrix, ← Matrix.mulVec_mulVec,
    shiftMatrix_mulVec]
  have hsum :
      (∑ u : V, ∑ e : D, if G.shiftEquiv (u, e) = (v, d) then (C u *ᵥ ψ u) e else 0) =
        ∑ p : V × D, if G.shiftEquiv p = (v, d) then (C p.1 *ᵥ ψ p.1) p.2 else 0 :=
    (Fintype.sum_prod_type
      fun p : V × D ↦ if G.shiftEquiv p = (v, d) then (C p.1 *ᵥ ψ p.1) p.2 else 0).symm
  rw [hsum, Finset.sum_eq_single (G.shiftEquiv.symm (v, d))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rcases h : G.shiftEquiv.symm (v, d) with ⟨u, e⟩
    rw [vertexCoinMatrix_mulVec]
    simp only [wavefunctionOfDistributed_apply]
  · intro p _ hp
    have hne : G.shiftEquiv p ≠ (v, d) := fun heq ↦ hp (G.shiftEquiv.eq_symm_apply.mpr heq)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `n` iterations of the distributed Gremlin step equal multiplication by $U^n$
(`main.tex:235`). -/
theorem gremlinStep_iterate_eq_pow {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) (C : V → Matrix D D ℂ)
    (n : ℕ) (ψ : V → D → ℂ) :
    wavefunctionOfDistributed ((G.gremlinStep C)^[n] ψ) =
      WithLp.toLp 2 (G.stepMatrix C ^ n *ᵥ (wavefunctionOfDistributed ψ).ofLp) := by
  induction n generalizing ψ with
  | zero =>
    ext ⟨v, d⟩
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, gremlinStep_eq_stepMatrix_mulVec, pow_succ,
      ← Matrix.mulVec_mulVec]

/-- Conservation of total Born probability across any `n` iterations of a unitary Gremlin quantum
walk on any `AxisGraph` (`main.tex:188, 210, 551, 645`). -/
theorem sum_vertexProb_gremlinStep_iterate {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) {C : V → Matrix D D ℂ}
    (hC : ∀ v, C v ∈ Matrix.unitaryGroup D ℂ) (n : ℕ) (ψ : V → D → ℂ) :
    ∑ v : V, vertexProb ((G.gremlinStep C)^[n] ψ) v = ∑ v : V, vertexProb ψ v := by
  rw [sum_vertexProb_eq_norm_sq, sum_vertexProb_eq_norm_sq, gremlinStep_iterate_eq_pow]
  rw [norm_toLp_mulVec_of_unitary (G.stepMatrix_pow_mem_unitaryGroup hC n)]

/-- Distributed reverse Gremlin step: first invert the shift via `G.shiftEquiv` (i.e., traverse
incoming edges / reverse reflection), then apply the adjoint coin `(C v)ᴴ` at each vertex
(`main.tex:430-435`). -/
def gremlinStepInv {V D : Type*} [Fintype D]
    (G : AxisGraph V D) (C : V → Matrix D D ℂ) (ψ : V → D → ℂ) (v : V) (d : D) : ℂ :=
  ((C v)ᴴ *ᵥ fun e ↦ (let p := G.shiftEquiv (v, e); ψ p.1 p.2)) d

/-- The reverse Gremlin step equals matrix multiplication by `(G.stepMatrix C)ᴴ`. -/
theorem gremlinStepInv_eq_star_stepMatrix_mulVec {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) (C : V → Matrix D D ℂ)
    (ψ : V → D → ℂ) :
    wavefunctionOfDistributed (G.gremlinStepInv C ψ) =
      WithLp.toLp 2 (star (G.stepMatrix C) *ᵥ (wavefunctionOfDistributed ψ).ofLp) := by
  ext ⟨v, d⟩
  simp only [wavefunctionOfDistributed_apply, gremlinStepInv, stepMatrix,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, conjTranspose_vertexCoinMatrix,
    shiftMatrix, Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.mulVec_mulVec]
  rw [vertexCoinMatrix_mulVec]
  congr 1
  ext e
  rw [Matrix.permMatrix_mulVec, Function.comp_apply]
  rcases G.shiftEquiv (v, e) with ⟨w, f⟩
  simp [wavefunctionOfDistributed_apply]

/-- Exact `n`-step reversibility of distributed Gremlin quantum walks (`main.tex:419-437`):
running `n` forward steps followed by `n` inverse steps reconstructs the exact initial state `ψ`. -/
theorem gremlinStepInv_iterate_gremlinStep_iterate {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (G : AxisGraph V D) {C : V → Matrix D D ℂ}
    (hC : ∀ v, C v ∈ Matrix.unitaryGroup D ℂ) (n : ℕ) (ψ : V → D → ℂ) :
    (G.gremlinStepInv C)^[n] ((G.gremlinStep C)^[n] ψ) = ψ := by
  have hinv : ∀ k φ,
      wavefunctionOfDistributed ((G.gremlinStepInv C)^[k] φ) =
        WithLp.toLp 2 (star (G.stepMatrix C) ^ k *ᵥ (wavefunctionOfDistributed φ).ofLp) := by
    intro k
    induction k with
    | zero =>
      intro φ
      ext ⟨v, d⟩
      simp
    | succ m ih =>
      intro φ
      rw [Function.iterate_succ_apply, ih, gremlinStepInv_eq_star_stepMatrix_mulVec, pow_succ,
        ← Matrix.mulVec_mulVec]
  have hwf :
      wavefunctionOfDistributed ((G.gremlinStepInv C)^[n] ((G.gremlinStep C)^[n] ψ)) =
        wavefunctionOfDistributed ψ := by
    rw [hinv, gremlinStep_iterate_eq_pow,
      unitary_reversible_pow (G.stepMatrix_mem_unitaryGroup hC) n]
  ext v d
  simpa using congr_arg (fun f : EuclideanSpace ℂ (V × D) ↦ f.ofLp (v, d)) hwf

end AxisGraph

end Papers.arxiv_1511_06278
