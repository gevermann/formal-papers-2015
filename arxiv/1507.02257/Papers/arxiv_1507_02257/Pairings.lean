module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Poincare Extension of
   Moebius Transformations", arXiv:1507.02257, https://arxiv.org/abs/1507.02257, DOI:
   https://doi.org/10.1080/17476933.2016.1250399. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_02257.Cycles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

/-!
# Extended Cycle Pairings, Normalized Conics, and Canonical One-Parameter Subgroups

This module formalizes extended $2 \times 2$ cycle coordinates, the explicit $4 \times 4$
representation of $\mathrm{SL}(2, \mathbb{R})$, the classification of
$\mathrm{SL}(2, \mathbb{R})$-invariant elliptic-parabolic-hyperbolic (EPH) pairings, normalized
$\tau$-isotropic matrices, quadratic conic incidence, the normalized real-line form, and the
canonical one-parameter subgroups $A, N, K, A', N', H_\tau$ from Vladimir V. Kisil, "Poincaré
Extension of Möbius Transformations" (`arXiv:1507.02257`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1507.02257».extCycleEquiv`, `Papers.«arxiv-1507.02257».sl2RepMat`,
  `Papers.«arxiv-1507.02257».scaleFirst`, `Papers.«arxiv-1507.02257».ephBilinMat`,
  `Papers.«arxiv-1507.02257».ephVecPairing`: linear parametrization $(n, l, k, m) \leftrightarrow
  \mathrm{Mat}_{2 \times 2}(\mathbb{R})$, $4 \times 4$ representation of
  $\mathrm{SL}(2, \mathbb{R})$, and classification of invariant pairings into EPH classes.
* `Papers.«arxiv-1507.02257».ephDualMat`, `Papers.«arxiv-1507.02257».ephPairing`,
  `Papers.«arxiv-1507.02257».IsTauOrthogonal`, `Papers.«arxiv-1507.02257».IsTauIsotropic`,
  `Papers.«arxiv-1507.02257».normIsoMat`, `Papers.«arxiv-1507.02257».normIsoEquiv`,
  `Papers.«arxiv-1507.02257».iotaMat`, `Papers.«arxiv-1507.02257».realLineMat`: matrix EPH duals
  $Q_\tau$, EPH pairings $\langle Q, \tilde{Q}\rangle_\tau$, normalized $\tau$-isotropic bijection
  with $\mathbb{R}^2$, quadratic conic incidence, basepoint $\iota_\tau$, and normalized real-line
  bilinear form $\mathbb{R} = \mathrm{diag}(2^{-1/2}, 2^{-1/2})$.
* `Papers.«arxiv-1507.02257».matA`, `Papers.«arxiv-1507.02257».matN`,
  `Papers.«arxiv-1507.02257».matK`, `Papers.«arxiv-1507.02257».matAPrime`,
  `Papers.«arxiv-1507.02257».matNPrime`, `Papers.«arxiv-1507.02257».subgroupA`,
  `Papers.«arxiv-1507.02257».subgroupN`, `Papers.«arxiv-1507.02257».subgroupK`,
  `Papers.«arxiv-1507.02257».subgroupAPrime`, `Papers.«arxiv-1507.02257».subgroupNPrime`,
  `Papers.«arxiv-1507.02257».subgroupHFull`, `Papers.«arxiv-1507.02257».subgroupH`: canonical
  one-parameter subgroups $A, N, K, A', N', H_\tau$ of $\mathrm{SL}(2, \mathbb{R})$ and
  conjugation stabilization of $\iota_\tau$.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 4 (`\label{sec:extending-cycles}`), `\label{eq:sl2-similarity-2x2-matrices}`,
  `\label{eq:SL2-act-cycle-linear}`, `\label{eq:scaling-n}`, Lemma 5
  (`\label{le:sl2-invariant-pairing}`), Corollary 6 (`\label{eq:cycle-product-expl}`), and
  Definition 7 (`\label{de:product-cycles}`, `\label{eq:quadratics-equation}`): `extCycleEquiv`,
  `sl2RepMat`, `extCycleEquiv_sl2RepMat_mulVec`, `sl2RepMat_invariant_iff`,
  `exists_ephVecPairing_of_sl2RepMat_invariant`, `sl2RepMat_invariant_degenerate_counterexample`,
  `ephDualMat`, `ephDualMat_one_ne_neg_inv_counterexample`, `ephPairing`, `ephPairing_sl2_conj`,
  `sl2_conj_invariant_bilin_iff`, `exists_ephPairing_of_sl2_conj_invariant`,
  `sl2_conj_invariant_bilin_degenerate_counterexample`, `IsTauOrthogonal`, `IsTauIsotropic`,
  `normIsoMat`, `normIsoEquiv`, `isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff`,
  `iotaMat`, `realLineMat`, `ephPairing_realLineMat_self`, `sl2_conj_realLineMat`,
  `ephPairing_extCycleEquiv_realLineMat`, `isTauOrthogonal_neg_one_realLineMat_normIsoMat_iff`.
* Sections 5–6 (`\label{eq:ank-subgroup}`, `\label{eq:a1n1-subgroup}`,
  `\label{eq:a1n1k-universal}`): `matA`, `matN`, `matK`, `matAPrime`, `matNPrime`, `homA`, `homN`,
  `homK`, `homAPrime`, `homNPrime`, `subgroupA`, `subgroupN`, `subgroupK`, `subgroupAPrime`,
  `subgroupNPrime`, `subgroupHFull`, `subgroupH`, `conj_iotaMat_of_mem_subgroupHFull`.

## Formalization notes

* Section 4, Lemma 5 & Corollary 6 (`\label{le:sl2-invariant-pairing}`, lines 968–1044 of
  `poincare-extension.tex` in `arXiv:1507.02257`): the scaling step $j_{43} \mapsto 1$ implicitly
  requires nondegeneracy on the traceless subspace ($j_{43} = \beta \neq 0$); rank-1 trace forms
  such as $J_0 = \mathrm{diag}(1, 0, 0, 0)$ and $B_0(Q, R) = \mathrm{tr}(Q)\,\mathrm{tr}(R)$ are
  $\mathrm{SL}(2, \mathbb{R})$-invariant yet not isomorphic to any `ephVecPairing τ` /
  `ephPairing τ` (`sl2RepMat_invariant_degenerate_counterexample`,
  `sl2_conj_invariant_bilin_degenerate_counterexample`).
* Section 4 (`poincare-extension.tex:1060`): the identity $Q_h = -Q^{-1}$ holds when $\det Q = 1$
  (`ephDualMat_one_eq_neg_inv_of_det_eq_one`), whereas in general $Q_h = -Q^{\mathrm{adj}} =
  -(\det Q)\,Q^{-1}$ (`ephDualMat_one_eq_neg_det_smul_inv`) and fails for $\det Q = -1$ at
  `cycleMat (-1) 1` as well as singular matrices (`ephDualMat_one_ne_neg_inv_counterexample`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Extended Cycle Parametrization, `4 × 4` Representation, and Invariant Pairings -/

/-- Linear isomorphism `(Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ` sending `![n, l, k, m]` to
`[[l + n, -m], [k, -l + n]]`. -/
noncomputable def extCycleEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := Matrix.of ![![v 1 + v 0, -v 3], ![v 2, -v 1 + v 0]]
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  invFun M := ![(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, M 1 0, -M 0 1]
  left_inv v := by ext r; fin_cases r <;> simp; ring
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem extCycleEquiv_apply_def (v : Fin 4 → ℝ) :
    extCycleEquiv v = Matrix.of ![![v 1 + v 0, -v 3], ![v 2, -v 1 + v 0]] := rfl
theorem extCycleEquiv_symm_apply_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    extCycleEquiv.symm M = ![(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, M 1 0, -M 0 1] := rfl
@[simp, grind =] theorem extCycleEquiv_apply_zero_zero (v : Fin 4 → ℝ) :
    extCycleEquiv v 0 0 = v 1 + v 0 := rfl
@[simp, grind =] theorem extCycleEquiv_apply_zero_one (v : Fin 4 → ℝ) :
    extCycleEquiv v 0 1 = -v 3 := rfl
@[simp, grind =] theorem extCycleEquiv_apply_one_zero (v : Fin 4 → ℝ) :
    extCycleEquiv v 1 0 = v 2 := rfl
@[simp, grind =] theorem extCycleEquiv_apply_one_one (v : Fin 4 → ℝ) :
    extCycleEquiv v 1 1 = -v 1 + v 0 := rfl
@[simp, grind =] theorem extCycleEquiv_symm_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    extCycleEquiv.symm M 0 = (M 0 0 + M 1 1) / 2 := rfl
@[simp, grind =] theorem extCycleEquiv_symm_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    extCycleEquiv.symm M 1 = (M 0 0 - M 1 1) / 2 := rfl
@[simp, grind =] theorem extCycleEquiv_symm_apply_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    extCycleEquiv.symm M 2 = M 1 0 := rfl
@[simp, grind =] theorem extCycleEquiv_symm_apply_three (M : Matrix (Fin 2) (Fin 2) ℝ) :
    extCycleEquiv.symm M 3 = -M 0 1 := rfl
@[simp, grind =] theorem extCycleEquiv_cycleMat (x y : ℝ) :
    extCycleEquiv ![0, (x + y) / 2, 1, x * y] = cycleMat x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `4 × 4` matrix of the `SL(2, ℝ)`-similarity action on `(n, l, k, m) ∈ Fin 4 → ℝ`. -/
def sl2RepMat (g : SL(2, ℝ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![0, g 1 0 * g 0 1 + g 0 0 * g 1 1, g 0 1 * g 1 1, g 1 0 * g 0 0],
    ![0, 2 * g 1 0 * g 1 1, g 1 1 ^ 2, g 1 0 ^ 2],
    ![0, 2 * g 0 0 * g 0 1, g 0 1 ^ 2, g 0 0 ^ 2]]
theorem sl2RepMat_def (g : SL(2, ℝ)) :
    sl2RepMat g = Matrix.of ![![1, 0, 0, 0],
      ![0, g 1 0 * g 0 1 + g 0 0 * g 1 1, g 0 1 * g 1 1, g 1 0 * g 0 0],
      ![0, 2 * g 1 0 * g 1 1, g 1 1 ^ 2, g 1 0 ^ 2],
      ![0, 2 * g 0 0 * g 0 1, g 0 1 ^ 2, g 0 0 ^ 2]] := rfl

/-- Intertwining identity `extCycleEquiv ((sl2RepMat g).mulVec v) = g * extCycleEquiv v * g⁻¹`. -/
@[simp, grind =] theorem extCycleEquiv_sl2RepMat_mulVec (g : SL(2, ℝ)) (v : Fin 4 → ℝ) :
    extCycleEquiv ((sl2RepMat g).mulVec v) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * extCycleEquiv v *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hmul : (sl2RepMat g).mulVec v =
      ![v 0,
        (g 1 0 * g 0 1 + g 0 0 * g 1 1) * v 1 + g 0 1 * g 1 1 * v 2 + g 1 0 * g 0 0 * v 3,
        2 * g 1 0 * g 1 1 * v 1 + g 1 1 ^ 2 * v 2 + g 1 0 ^ 2 * v 3,
        2 * g 0 0 * g 0 1 * v 1 + g 0 1 ^ 2 * v 2 + g 0 0 ^ 2 * v 3] := by
    ext r; fin_cases r <;> simp [sl2RepMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hmul, Matrix.SpecialLinearGroup.coe_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  · linear_combination -v 0 * hdet
  · ring
  · ring
  · linear_combination -v 0 * hdet

@[simp, grind =] theorem sl2RepMat_one : sl2RepMat 1 = 1 := by
  apply Matrix.ext_of_mulVec_single; intro k; apply extCycleEquiv.injective
  rw [extCycleEquiv_sl2RepMat_mulVec, Matrix.one_mulVec]; simp
@[simp, grind =] theorem sl2RepMat_mul (g h : SL(2, ℝ)) :
    sl2RepMat (g * h) = sl2RepMat g * sl2RepMat h := by
  apply Matrix.ext_of_mulVec_single; intro k; apply extCycleEquiv.injective
  rw [← Matrix.mulVec_mulVec, extCycleEquiv_sl2RepMat_mulVec, extCycleEquiv_sl2RepMat_mulVec,
    extCycleEquiv_sl2RepMat_mulVec]; simp [Matrix.mul_assoc]
@[simp, grind =] theorem sl2RepMat_mul_inv (g : SL(2, ℝ)) : sl2RepMat g * sl2RepMat g⁻¹ = 1 := by
  rw [← sl2RepMat_mul, mul_inv_cancel, sl2RepMat_one]
@[simp, grind =] theorem sl2RepMat_inv_mul (g : SL(2, ℝ)) : sl2RepMat g⁻¹ * sl2RepMat g = 1 := by
  rw [← sl2RepMat_mul, inv_mul_cancel, sl2RepMat_one]
@[simp, grind =] theorem sl2RepMat_inv (g : SL(2, ℝ)) : (sl2RepMat g)⁻¹ = sl2RepMat g⁻¹ :=
  Matrix.inv_eq_right_inv (sl2RepMat_mul_inv g)

/-- Scaling of the first coordinate `(n, l, k, m) ↦ (c * n, l, k, m)` on `Fin 4 → ℝ`. -/
def scaleFirst (c : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![c * v 0, v 1, v 2, v 3]
theorem scaleFirst_def (c : ℝ) (v : Fin 4 → ℝ) : scaleFirst c v = ![c * v 0, v 1, v 2, v 3] := rfl
@[simp, grind =] theorem scaleFirst_apply_zero (c : ℝ) (v : Fin 4 → ℝ) :
    scaleFirst c v 0 = c * v 0 := rfl
@[simp, grind =] theorem scaleFirst_apply_one (c : ℝ) (v : Fin 4 → ℝ) :
    scaleFirst c v 1 = v 1 := rfl
@[simp, grind =] theorem scaleFirst_apply_two (c : ℝ) (v : Fin 4 → ℝ) :
    scaleFirst c v 2 = v 2 := rfl
@[simp, grind =] theorem scaleFirst_apply_three (c : ℝ) (v : Fin 4 → ℝ) :
    scaleFirst c v 3 = v 3 := rfl
@[simp, grind =] theorem scaleFirst_one (v : Fin 4 → ℝ) : scaleFirst 1 v = v := by
  ext r; fin_cases r <;> simp [scaleFirst]
@[simp, grind =] theorem scaleFirst_mul (a b : ℝ) (v : Fin 4 → ℝ) :
    scaleFirst (a * b) v = scaleFirst a (scaleFirst b v) := by
  ext r; fin_cases r <;> simp [scaleFirst, mul_assoc]

/-- The `SL(2, ℝ)` action `sl2RepMat g` commutes with `scaleFirst c`. -/
@[simp, grind =] theorem sl2RepMat_mulVec_scaleFirst (g : SL(2, ℝ)) (c : ℝ) (v : Fin 4 → ℝ) :
    (sl2RepMat g).mulVec (scaleFirst c v) = scaleFirst c ((sl2RepMat g).mulVec v) := by
  ext r; fin_cases r <;>
    simp [sl2RepMat_def, scaleFirst_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Canonical `4 × 4` EPH bilinear-form matrix `[[2τ, 0, 0, 0], [0, -2, 0, 0], [0, 0, 0, 1],
[0, 0, 1, 0]]`. -/
def ephBilinMat (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2 * τ, 0, 0, 0], ![0, -2, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]
theorem ephBilinMat_def (τ : ℝ) :
    ephBilinMat τ =
      Matrix.of ![![2 * τ, 0, 0, 0], ![0, -2, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]] := rfl

/-- Canonical `SL(2, ℝ)`-invariant EPH vector pairing
`2 τ v₀ w₀ - 2 v₁ w₁ + v₂ w₃ + v₃ w₂` on `Fin 4 → ℝ`. -/
def ephVecPairing (τ : ℝ) (v w : Fin 4 → ℝ) : ℝ :=
  2 * τ * v 0 * w 0 - 2 * v 1 * w 1 + v 2 * w 3 + v 3 * w 2
theorem ephVecPairing_def (τ : ℝ) (v w : Fin 4 → ℝ) :
    ephVecPairing τ v w = 2 * τ * v 0 * w 0 - 2 * v 1 * w 1 + v 2 * w 3 + v 3 * w 2 := rfl

@[simp, grind =] theorem dotProduct_ephBilinMat_mulVec (τ : ℝ) (v w : Fin 4 → ℝ) :
    dotProduct v ((ephBilinMat τ).mulVec w) = ephVecPairing τ v w := by
  simp [ephBilinMat_def, ephVecPairing_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Expression of `ephVecPairing τ v w` in terms of traces on `2 × 2` matrices via
`extCycleEquiv`. -/
theorem ephVecPairing_eq_trace (τ : ℝ) (v w : Fin 4 → ℝ) :
    ephVecPairing τ v w =
      ((τ + 1) / 2) * (extCycleEquiv v).trace * (extCycleEquiv w).trace -
        (extCycleEquiv v * extCycleEquiv w).trace := by
  simp [ephVecPairing_def, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `SL(2, ℝ)`-invariance of `ephVecPairing τ` under `sl2RepMat g`. -/
@[simp, grind =] theorem ephVecPairing_sl2RepMat_mulVec (g : SL(2, ℝ)) (τ : ℝ)
    (v w : Fin 4 → ℝ) :
    ephVecPairing τ ((sl2RepMat g).mulVec v) ((sl2RepMat g).mulVec w) = ephVecPairing τ v w := by
  rw [ephVecPairing_eq_trace, ephVecPairing_eq_trace, extCycleEquiv_sl2RepMat_mulVec,
    extCycleEquiv_sl2RepMat_mulVec]
  have htr (M : Matrix (Fin 2) (Fin 2) ℝ) :
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * M *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).trace = M.trace := by
    have hinv : ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hmul := cyclePairing_sl2_conj g (extCycleEquiv v) (extCycleEquiv w)
  rw [cyclePairing_def, cyclePairing_def, neg_inj] at hmul; rw [htr, htr, hmul]

/-- `SL(2, ℝ)`-invariance `(sl2RepMat g)ᵀ * ephBilinMat τ * sl2RepMat g = ephBilinMat τ`. -/
@[simp, grind =] theorem sl2RepMat_transpose_mul_ephBilinMat_mul (g : SL(2, ℝ)) (τ : ℝ) :
    (sl2RepMat g)ᵀ * ephBilinMat τ * sl2RepMat g = ephBilinMat τ := by
  ext r k
  have hd := ephVecPairing_sl2RepMat_mulVec g τ (Pi.single r 1) (Pi.single k 1)
  rw [← dotProduct_ephBilinMat_mulVec, ← dotProduct_ephBilinMat_mulVec] at hd
  have hmat (M : Matrix (Fin 4) (Fin 4) ℝ) :
      dotProduct (Pi.single r 1) (M.mulVec (Pi.single k 1)) = M r k := by simp
  have hlhs : dotProduct ((sl2RepMat g).mulVec (Pi.single r 1))
      ((ephBilinMat τ).mulVec ((sl2RepMat g).mulVec (Pi.single k 1))) =
      ((sl2RepMat g)ᵀ * ephBilinMat τ * sl2RepMat g) r k := by
    rw [← hmat ((sl2RepMat g)ᵀ * ephBilinMat τ * sl2RepMat g), Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (Pi.single r 1) (sl2RepMat g)ᵀ, Matrix.vecMul_transpose]
  rwa [hlhs, hmat] at hd

/-- Complete classification of `SL(2, ℝ)`-invariant `4 × 4` bilinear-form matrices `J`:
`∀ g : SL(2, ℝ), (sl2RepMat g)ᵀ * J * sl2RepMat g = J` holds if and only if
`J = [[α, 0, 0, 0], [0, -2β, 0, 0], [0, 0, 0, β], [0, 0, β, 0]]` for some `α, β : ℝ`. -/
theorem sl2RepMat_invariant_iff (J : Matrix (Fin 4) (Fin 4) ℝ) :
    (∀ g : SL(2, ℝ), (sl2RepMat g)ᵀ * J * sl2RepMat g = J) ↔
      ∃ α β : ℝ,
        J = Matrix.of ![![α, 0, 0, 0], ![0, -2 * β, 0, 0], ![0, 0, 0, β], ![0, 0, β, 0]] := by
  refine ⟨fun hinv ↦ ?_, ?_⟩
  · have hlin {g h : SL(2, ℝ)} (hgh : g * h = 1) (r s : Fin 4) :
        ((sl2RepMat g)ᵀ * J) r s = (J * sl2RepMat h) r s := by
      have hm : sl2RepMat g * sl2RepMat h = 1 := by rw [← sl2RepMat_mul, hgh, sl2RepMat_one]
      have hM : (sl2RepMat g)ᵀ * J = J * sl2RepMat h := by
        calc (sl2RepMat g)ᵀ * J = ((sl2RepMat g)ᵀ * J * sl2RepMat g) * sl2RepMat h := by
              rw [Matrix.mul_assoc, hm, Matrix.mul_one]
          _ = J * sl2RepMat h := by rw [hinv g]
      rw [hM]
    let gD : SL(2, ℝ) := ⟨Matrix.of ![![2, 0], ![0, 2⁻¹]], by norm_num [Matrix.det_fin_two]⟩
    let hD : SL(2, ℝ) := ⟨Matrix.of ![![2⁻¹, 0], ![0, 2]], by norm_num [Matrix.det_fin_two]⟩
    have hgD : gD * hD = 1 := by
      apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
      intro i j; fin_cases i <;> fin_cases j <;> simp [gD, hD, Matrix.mul_apply, Fin.sum_univ_two]
    have hrepD : sl2RepMat gD = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 4⁻¹, 0],
        ![0, 0, 0, 4]] := by
      rw [sl2RepMat_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [gD]
    have hrephD : sl2RepMat hD = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 4, 0],
        ![0, 0, 0, 4⁻¹]] := by
      rw [sl2RepMat_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [hD]
    let gU : SL(2, ℝ) := ⟨Matrix.of ![![1, 1], ![0, 1]], by norm_num [Matrix.det_fin_two]⟩
    let hU : SL(2, ℝ) := ⟨Matrix.of ![![1, -1], ![0, 1]], by norm_num [Matrix.det_fin_two]⟩
    have hgU : gU * hU = 1 := by
      apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
      intro i j; fin_cases i <;> fin_cases j <;> simp [gU, hU, Matrix.mul_apply, Fin.sum_univ_two]
    have hrepU : sl2RepMat gU = Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 0],
        ![0, 2, 1, 1]] := by
      rw [sl2RepMat_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [gU]
    have hrephU : sl2RepMat hU = Matrix.of ![![1, 0, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, 0],
        ![0, -2, 1, 1]] := by
      rw [sl2RepMat_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [hU]
    let gL : SL(2, ℝ) := ⟨Matrix.of ![![1, 0], ![1, 1]], by norm_num [Matrix.det_fin_two]⟩
    let hL : SL(2, ℝ) := ⟨Matrix.of ![![1, 0], ![-1, 1]], by norm_num [Matrix.det_fin_two]⟩
    have hgL : gL * hL = 1 := by
      apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
      intro i j; fin_cases i <;> fin_cases j <;> simp [gL, hL, Matrix.mul_apply, Fin.sum_univ_two]
    have hrepL : sl2RepMat gL = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 2, 1, 1],
        ![0, 0, 0, 1]] := by
      rw [sl2RepMat_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [gL]
    have hrephL : sl2RepMat hL = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, -2, 1, 1],
        ![0, 0, 0, 1]] := by
      rw [sl2RepMat_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [hL]
    have dz (r s : Fin 4) (hdiff : (Matrix.of ![![(1 : ℝ), 0, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 4⁻¹, 0], ![0, 0, 0, 4]]) r r ≠ (Matrix.of ![![(1 : ℝ), 0, 0, 0], ![0, 1, 0, 0],
          ![0, 0, 4, 0], ![0, 0, 0, 4⁻¹]]) s s) : J r s = 0 := by
      have e := hlin hgD r s; rw [hrepD, hrephD] at e
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] at e hdiff ⊢ <;> linarith
    obtain ⟨h02, h03, h20, h30, h12, h13, h21, h31, h22, h33⟩ :
        J 0 2 = 0 ∧ J 0 3 = 0 ∧ J 2 0 = 0 ∧ J 3 0 = 0 ∧ J 1 2 = 0 ∧ J 1 3 = 0 ∧
        J 2 1 = 0 ∧ J 3 1 = 0 ∧ J 2 2 = 0 ∧ J 3 3 = 0 :=
      ⟨dz 0 2 (by norm_num), dz 0 3 (by norm_num), dz 2 0 (by norm_num), dz 3 0 (by norm_num),
       dz 1 2 (by norm_num), dz 1 3 (by norm_num), dz 2 1 (by norm_num), dz 3 1 (by norm_num),
       dz 2 2 (by norm_num), dz 3 3 (by norm_num)⟩
    have h01 : J 0 1 = 0 := by
      have e := hlin hgU 0 2; rw [hrepU, hrephU] at e
      simp [Matrix.mul_apply, Fin.sum_univ_four, h02, h03] at e; linarith
    have h10 : J 1 0 = 0 := by
      have e := hlin hgU 2 0; rw [hrepU, hrephU] at e
      simp [Matrix.mul_apply, Fin.sum_univ_four, h20, h30] at e; linarith
    have h11 : J 1 1 = -2 * J 3 2 := by
      have e := hlin hgU 1 2; rw [hrepU, hrephU] at e
      simp [Matrix.mul_apply, Fin.sum_univ_four, h12, h13, h22] at e; linarith
    have h23 : J 2 3 = J 3 2 := by
      have e := hlin hgL 1 3; rw [hrepL, hrephL] at e
      simp [Matrix.mul_apply, Fin.sum_univ_four, h12, h13, h33, h11] at e; linarith
    refine ⟨J 0 0, J 3 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h33]
  · rintro ⟨α, β, rfl⟩ g
    by_cases hβ : β = 0
    · subst hβ; ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl2RepMat_def, Matrix.mul_apply, Fin.sum_univ_four]
    · have hmat :
          Matrix.of ![![α, 0, 0, 0], ![0, -2 * β, 0, 0], ![0, 0, 0, β], ![0, 0, β, 0]] =
            β • ephBilinMat (α / (2 * β)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ephBilinMat_def]
        · field_simp [hβ]
        · ring
      rw [hmat, Matrix.mul_smul, Matrix.smul_mul, sl2RepMat_transpose_mul_ephBilinMat_mul]

/-- Classification of `SL(2, ℝ)`-invariant pairings on `ℝ⁴` up to nonzero scalar `β` and positive
first-coordinate scaling `scaleFirst c` (`0 < c`): every invariant pairing nontrivial on the
traceless subspace `{v | v 0 = 0}` reduces to `ephVecPairing τ` for a unique `τ ∈ {-1, 0, 1}`. -/
theorem exists_ephVecPairing_of_sl2RepMat_invariant {J : Matrix (Fin 4) (Fin 4) ℝ}
    (hinv : ∀ g : SL(2, ℝ), (sl2RepMat g)ᵀ * J * sl2RepMat g = J)
    (hnt : ∃ v w : Fin 4 → ℝ, v 0 = 0 ∧ w 0 = 0 ∧ dotProduct v (J.mulVec w) ≠ 0) :
    ∃! τ : ℝ, τ ∈ ({-1, 0, 1} : Set ℝ) ∧
      ∃ β c : ℝ, β ≠ 0 ∧ 0 < c ∧ ∀ v w : Fin 4 → ℝ,
        dotProduct v (J.mulVec w) = β * ephVecPairing τ (scaleFirst c v) (scaleFirst c w) := by
  obtain ⟨α, β, rfl⟩ := (sl2RepMat_invariant_iff J).mp hinv
  have hβ : β ≠ 0 := by
    rintro rfl; obtain ⟨v, w, hv0, hw0, hne⟩ := hnt
    exact hne (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hw0])
  have heval (v w : Fin 4 → ℝ) :
      dotProduct v
        ((Matrix.of ![![α, 0, 0, 0], ![0, -2 * β, 0, 0], ![0, 0, 0, β], ![0, 0, β, 0]]).mulVec w) =
      α * v 0 * w 0 + β * (-2 * v 1 * w 1 + v 2 * w 3 + v 3 * w 2) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  let τ₀ : ℝ := if α / (2 * β) < 0 then -1 else if α / (2 * β) = 0 then 0 else 1
  let c₀ : ℝ := if α / (2 * β) = 0 then 1 else Real.sqrt (|α / (2 * β)|)
  have hτ₀_mem : τ₀ ∈ ({-1, 0, 1} : Set ℝ) := by dsimp only [τ₀]; split_ifs <;> simp
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]; split_ifs with h0
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (abs_pos.mpr h0)
  have hαeq : 2 * β * τ₀ * c₀ ^ 2 = α := by
    rcases lt_trichotomy (α / (2 * β)) 0 with hneg | hzero | hpos
    · have h0 : α / (2 * β) ≠ 0 := hneg.ne
      have hsq : c₀ ^ 2 = -(α / (2 * β)) := by
        simp [c₀, h0, abs_of_neg hneg, Real.sq_sqrt (neg_nonneg.mpr hneg.le)]
      have hτ : τ₀ = -1 := by simp [τ₀, hneg]
      rw [hτ, hsq]; field_simp [hβ]
    · have hα0 : α = 0 := (div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero two_ne_zero hβ)
      simp [τ₀, hα0]
    · have h0 : α / (2 * β) ≠ 0 := hpos.ne'
      have hsq : c₀ ^ 2 = α / (2 * β) := by simp [c₀, h0, abs_of_pos hpos, Real.sq_sqrt hpos.le]
      have hτ : τ₀ = 1 := by simp [τ₀, not_lt.mpr hpos.le, h0]
      rw [hτ, hsq]; field_simp [hβ]
  refine ⟨τ₀, ⟨hτ₀_mem, β, c₀, hβ, hc₀_pos, fun v w ↦ ?_⟩,
    fun τ' ⟨hτ'mem, β', c', hβ', hc', hfeq⟩ ↦ ?_⟩
  · rw [heval]
    simp only [ephVecPairing_def, scaleFirst_apply_zero, scaleFirst_apply_one,
      scaleFirst_apply_two, scaleFirst_apply_three]
    linear_combination -(v 0 * w 0) * hαeq
  · have hβeq : β' = β := by
      have e := hfeq ![0, 0, 1, 0] ![0, 0, 0, 1]; rw [heval] at e
      simp [ephVecPairing_def] at e; linarith
    subst hβeq
    have hα' : 2 * β' * τ' * c' ^ 2 = α := by
      have e := hfeq ![1, 0, 0, 0] ![1, 0, 0, 0]; rw [heval] at e
      simp [ephVecPairing_def] at e; linear_combination -e
    have hrel : τ' * c' ^ 2 = τ₀ * c₀ ^ 2 :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hβ') (by linear_combination hα' - hαeq)
    have hc0sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
    have hc'sq : 0 < c' ^ 2 := sq_pos_of_pos hc'
    rcases hτ'mem with rfl | rfl | rfl <;> rcases hτ₀_mem with h | h | h <;>
      first | exact h.symm | (exfalso; rw [h] at hrel; nlinarith)

/-- Counterexample to Lemma 5 without nondegeneracy on `{v | v 0 = 0}`: `J₀ = diag(1, 0, 0, 0)`
is `SL(2, ℝ)`-invariant under `sl2RepMat` and nonzero on `(![1, 0, 0, 0], ![1, 0, 0, 0])`, yet
vanishes on `{v | v 0 = 0}` and is not isomorphic to any `β * ephVecPairing τ` under `scaleFirst`
or any linear equivalence `L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
theorem sl2RepMat_invariant_degenerate_counterexample :
    let J₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    (∀ g : SL(2, ℝ), (sl2RepMat g)ᵀ * J₀ * sl2RepMat g = J₀) ∧
      dotProduct ![1, 0, 0, 0] (J₀.mulVec ![1, 0, 0, 0]) ≠ 0 ∧
      (∀ v w : Fin 4 → ℝ, v 0 = 0 → w 0 = 0 → dotProduct v (J₀.mulVec w) = 0) ∧
      (¬∃ τ β c : ℝ, ∀ v w : Fin 4 → ℝ,
        dotProduct v (J₀.mulVec w) = β * ephVecPairing τ (scaleFirst c v) (scaleFirst c w)) ∧
      (¬∃ (τ β : ℝ) (L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)), ∀ v w : Fin 4 → ℝ,
        dotProduct v (J₀.mulVec w) = β * ephVecPairing τ (L v) (L w)) := by
  intro J₀
  have heval (v w : Fin 4 → ℝ) : dotProduct v (J₀.mulVec w) = v 0 * w 0 := by
    simp [J₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨(sl2RepMat_invariant_iff J₀).mpr
      ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [J₀]⟩,
    by simp [heval], fun v w hv0 _ ↦ by simp [heval, hv0], ?_, ?_⟩
  · rintro ⟨τ, β, c, h⟩
    have hβ : β = 0 := by
      have e : ephVecPairing τ (scaleFirst c ![0, 0, 1, 0]) (scaleFirst c ![0, 0, 0, 1]) = 1 := by
        simp [ephVecPairing_def]
      have h2 := h ![0, 0, 1, 0] ![0, 0, 0, 1]
      rw [heval, e] at h2
      norm_num at h2
      exact h2.symm
    have h1 := h ![1, 0, 0, 0] ![1, 0, 0, 0]
    rw [heval, hβ, zero_mul] at h1
    norm_num at h1
  · rintro ⟨τ, β, L, h⟩
    have hβ : β ≠ 0 := by
      intro h0
      have h1 := h ![1, 0, 0, 0] ![1, 0, 0, 0]
      rw [heval, h0, zero_mul] at h1
      norm_num at h1
    have hzero (v : Fin 4 → ℝ) (hv0 : v 0 = 0) :
        L v 1 = 0 ∧ L v 2 = 0 ∧ L v 3 = 0 := by
      have horth (y : Fin 4 → ℝ) : ephVecPairing τ (L v) y = 0 := by
        have hv := h v (L.symm y)
        rw [heval, hv0, zero_mul, L.apply_symm_apply] at hv
        exact (mul_eq_zero.mp hv.symm).resolve_left hβ
      have hy1 : L v 1 = 0 := by
        have e : ephVecPairing τ (L v) ![0, 1, 0, 0] = -2 * L v 1 := by
          simp [ephVecPairing_def]
        linarith [e, horth ![0, 1, 0, 0]]
      have hy2 : L v 2 = 0 := by
        simpa [ephVecPairing_def] using horth ![0, 0, 0, 1]
      have hy3 : L v 3 = 0 := by
        simpa [ephVecPairing_def] using horth ![0, 0, 1, 0]
      exact ⟨hy1, hy2, hy3⟩
    let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
    let e2 : Fin 4 → ℝ := ![0, 0, 1, 0]
    have h1 := hzero e1 rfl
    have h2 := hzero e2 rfl
    let u : Fin 4 → ℝ := (L e2 0) • e1 - (L e1 0) • e2
    have hLu : L u = 0 := by
      ext i
      fin_cases i
      · simp [u]; ring
      · simp [u, h1.1, h2.1]
      · simp [u, h1.2.1, h2.2.1]
      · simp [u, h1.2.2, h2.2.2]
    have hu0 : u = 0 := L.injective (hLu.trans L.map_zero.symm)
    have hcoeff1 : L e2 0 = 0 := by
      have := congr_fun hu0 1
      simpa [u, e1, e2] using this
    have hLe2 : L e2 = 0 := by
      ext i; fin_cases i <;> simp [hcoeff1, h2.1, h2.2.1, h2.2.2]
    have he2 : e2 = 0 := L.injective (hLe2.trans L.map_zero.symm)
    have h10 := congr_fun he2 2
    simp [e2] at h10

/-! ### 2. EPH Matrix Duals, Cycle Pairings, and Normalized `τ`-Isotropic Conics -/

/-- EPH dual `Q_τ = [[l - τ n, -m], [k, -l - τ n]]` of `Q = [[l + n, -m], [k, -l + n]]`. -/
noncomputable def ephDualMat (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(Q 0 0 - Q 1 1) / 2 - τ * ((Q 0 0 + Q 1 1) / 2), Q 0 1],
    ![Q 1 0, -((Q 0 0 - Q 1 1) / 2) - τ * ((Q 0 0 + Q 1 1) / 2)]]
theorem ephDualMat_def (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat τ Q = Matrix.of ![![(Q 0 0 - Q 1 1) / 2 - τ * ((Q 0 0 + Q 1 1) / 2), Q 0 1],
      ![Q 1 0, -((Q 0 0 - Q 1 1) / 2) - τ * ((Q 0 0 + Q 1 1) / 2)]] := rfl

@[simp, grind =] theorem ephDualMat_extCycleEquiv (τ : ℝ) (v : Fin 4 → ℝ) :
    ephDualMat τ (extCycleEquiv v) = extCycleEquiv ![-τ * v 0, v 1, v 2, v 3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ephDualMat_def] <;> ring

/-- Elliptic dual (`τ = -1`): `Q_e = ephDualMat (-1) Q = Q`. -/
@[simp, grind =] theorem ephDualMat_neg_one (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat (-1) Q = Q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ephDualMat_def] <;> ring

/-- Parabolic dual (`τ = 0`): `Q_p = ephDualMat 0 Q = Q - (tr Q / 2) • 1` (traceless part). -/
theorem ephDualMat_zero (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat 0 Q = Q - (Q.trace / 2) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ephDualMat_def, Matrix.trace_fin_two] <;> ring

/-- Hyperbolic dual (`τ = 1`): `Q_h = ephDualMat 1 Q = -Q.adjugate = [[-d, b], [c, -a]]`. -/
@[simp, grind =] theorem ephDualMat_one (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat 1 Q = -Q.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ephDualMat_def, Matrix.adjugate_fin_two] <;> ring

/-- Averaging identity `Q_p = (1 / 2) • (Q_e + Q_h)` and `tr(Q_p) = 0`. -/
theorem ephDualMat_zero_eq_half_add (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat 0 Q = (2⁻¹ : ℝ) • (ephDualMat (-1) Q + ephDualMat 1 Q) ∧
      (ephDualMat 0 Q).trace = 0 := by
  refine ⟨?_, by simp [ephDualMat_def, Matrix.trace_fin_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [ephDualMat_def] <;> ring

/-- Projective hyperbolic dual identity `Q_h = -(det Q) • Q⁻¹` when `det Q ≠ 0`. -/
theorem ephDualMat_one_eq_neg_det_smul_inv {Q : Matrix (Fin 2) (Fin 2) ℝ} (hdet : Q.det ≠ 0) :
    ephDualMat 1 Q = (-Q.det) • Q⁻¹ := by
  rw [ephDualMat_one, Matrix.inv_def, smul_smul, neg_mul,
    Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hdet), neg_one_smul]

/-- Literal hyperbolic dual identity `Q_h = -Q⁻¹` when `det Q = 1`. -/
theorem ephDualMat_one_eq_neg_inv_of_det_eq_one {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : Q.det = 1) : ephDualMat 1 Q = -Q⁻¹ := by
  rw [ephDualMat_one_eq_neg_det_smul_inv (by rw [hdet]; exact one_ne_zero), hdet, neg_one_smul]

/-- Counterexample refuting `Q_h = -Q⁻¹` outside `det Q = 1`: at `Q = cycleMat (-1) 1` (with
`det Q = -1`) and at the singular cycle `Q = cycleMat 0 0` (with `det Q = 0`),
`ephDualMat 1 Q ≠ -Q⁻¹`. -/
theorem ephDualMat_one_ne_neg_inv_counterexample :
    (cycleMat (-1) 1).det = -1 ∧
      ephDualMat 1 (cycleMat (-1) 1) ≠ -(cycleMat (-1) 1)⁻¹ ∧
      (cycleMat 0 0).det = 0 ∧
      ephDualMat 1 (cycleMat 0 0) ≠ 0 ∧
      ephDualMat 1 (cycleMat 0 0) ≠ -(cycleMat 0 0)⁻¹ := by
  refine ⟨by rw [det_cycleMat]; norm_num, ?_, by rw [det_cycleMat]; norm_num, ?_, ?_⟩
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    rw [ephDualMat_one, Matrix.inv_def, det_cycleMat] at h01
    simp [Matrix.adjugate_fin_two, cycleMat_def] at h01
    norm_num at h01
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    rw [ephDualMat_one] at h10
    simp [Matrix.adjugate_fin_two, cycleMat_def] at h10
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    rw [ephDualMat_one, Matrix.inv_def, det_cycleMat] at h10
    simp [Matrix.adjugate_fin_two, cycleMat_def] at h10

/-- Equivariance of `ephDualMat τ` under `SL(2, ℝ)` conjugation. -/
theorem ephDualMat_sl2_conj (g : SL(2, ℝ)) (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephDualMat τ
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * ephDualMat τ Q *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← extCycleEquiv.apply_symm_apply Q, ← extCycleEquiv_sl2RepMat_mulVec,
    ephDualMat_extCycleEquiv, ephDualMat_extCycleEquiv, ← extCycleEquiv_sl2RepMat_mulVec]
  congr 1; ext r; fin_cases r <;> simp [sl2RepMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- EPH matrix pairing `⟨Q, R⟩_τ = -tr(ephDualMat τ Q * R)` on `2 × 2` real matrices. -/
noncomputable def ephPairing (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(ephDualMat τ Q * R).trace
theorem ephPairing_def (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing τ Q R = -(ephDualMat τ Q * R).trace := rfl

@[simp, grind =] theorem ephPairing_extCycleEquiv (τ : ℝ) (v w : Fin 4 → ℝ) :
    ephPairing τ (extCycleEquiv v) (extCycleEquiv w) = ephVecPairing τ v w := by
  rw [ephPairing_def, ephDualMat_extCycleEquiv]
  simp [ephVecPairing_def, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem ephPairing_comm (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing τ Q R = ephPairing τ R Q := by
  rw [← extCycleEquiv.apply_symm_apply Q, ← extCycleEquiv.apply_symm_apply R,
    ephPairing_extCycleEquiv, ephPairing_extCycleEquiv]; simp [ephVecPairing_def]; ring

/-- Elliptic specialization `ephPairing (-1) Q R = -tr(Q * R) = cyclePairing Q R`. -/
@[simp, grind =] theorem ephPairing_neg_one (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing (-1) Q R = cyclePairing Q R := by
  rw [ephPairing_def, ephDualMat_neg_one, cyclePairing_def]

/-- Hyperbolic specialization `ephPairing 1 Q R = tr(Q.adjugate * R)`. -/
theorem ephPairing_one (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing 1 Q R = (Q.adjugate * R).trace := by
  rw [ephPairing_def, ephDualMat_one, Matrix.neg_mul, Matrix.trace_neg, neg_neg]

/-- On traceless matrices (standard cycles), `ephPairing τ` agrees with `cyclePairing`. -/
theorem ephPairing_of_trace_eq_zero (τ : ℝ) {Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.trace = 0) : ephPairing τ Q R = cyclePairing Q R := by
  have hv0 : extCycleEquiv.symm Q 0 = 0 := by simp [Matrix.trace_fin_two] at hQ ⊢; linarith
  rw [← extCycleEquiv.apply_symm_apply Q, ← extCycleEquiv.apply_symm_apply R,
    ephPairing_extCycleEquiv, ← ephPairing_neg_one, ephPairing_extCycleEquiv]
  simp [ephVecPairing_def, hv0]

/-- `SL(2, ℝ)`-similarity invariance of `ephPairing τ`. -/
theorem ephPairing_sl2_conj (g : SL(2, ℝ)) (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing τ
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * R * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      ephPairing τ Q R := by
  rw [ephPairing_def, ephDualMat_sl2_conj, ← cyclePairing_def, cyclePairing_sl2_conj,
    cyclePairing_def, ← ephPairing_def]

/-- Matrix-level classification of all `SL(2, ℝ)`-conjugation-invariant bilinear maps on
`Matrix (Fin 2) (Fin 2) ℝ`: `B` is invariant iff `B Q R = c₁ tr(Q) tr(R) + c₂ tr(Q R)`. -/
theorem sl2_conj_invariant_bilin_iff
    (B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ) :
    (∀ (g : SL(2, ℝ)) (Q R : Matrix (Fin 2) (Fin 2) ℝ),
      B ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * R * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      B Q R) ↔
      ∃ c₁ c₂ : ℝ, ∀ Q R : Matrix (Fin 2) (Fin 2) ℝ,
        B Q R = c₁ * Q.trace * R.trace + c₂ * (Q * R).trace := by
  refine ⟨fun hinv ↦ ?_, fun ⟨c₁, c₂, hB⟩ g Q R ↦ ?_⟩
  · let J : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun r s ↦ B (extCycleEquiv (Pi.single r 1)) (extCycleEquiv (Pi.single s 1))
    have hB_eq (v w : Fin 4 → ℝ) :
        B (extCycleEquiv v) (extCycleEquiv w) = dotProduct v (J.mulVec w) := by
      have hdec (u : Fin 4 → ℝ) : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 +
          u 2 • Pi.single 2 1 + u 3 • Pi.single 3 1 := by ext i; fin_cases i <;> simp
      conv_lhs => rw [hdec v, hdec w]
      simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hJinv : ∀ g : SL(2, ℝ), (sl2RepMat g)ᵀ * J * sl2RepMat g = J := by
      intro g; ext r s
      have hmat (M : Matrix (Fin 4) (Fin 4) ℝ) :
          dotProduct (Pi.single r 1) (M.mulVec (Pi.single s 1)) = M r s := by simp
      rw [← hmat ((sl2RepMat g)ᵀ * J * sl2RepMat g), ← hmat J, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single r 1) (sl2RepMat g)ᵀ, Matrix.vecMul_transpose,
        ← hB_eq, ← hB_eq, extCycleEquiv_sl2RepMat_mulVec, extCycleEquiv_sl2RepMat_mulVec]
      exact hinv g _ _
    obtain ⟨α, β, hJ⟩ := (sl2RepMat_invariant_iff J).mp hJinv
    refine ⟨(α + 2 * β) / 4, -β, fun Q R ↦ ?_⟩
    rw [← extCycleEquiv.apply_symm_apply Q, ← extCycleEquiv.apply_symm_apply R, hB_eq, hJ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · have htr (M : Matrix (Fin 2) (Fin 2) ℝ) :
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * M *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).trace = M.trace := by
      have h1 : ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * g = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have hmul := cyclePairing_sl2_conj g Q R
    rw [cyclePairing_def, cyclePairing_def, neg_inj] at hmul; rw [hB, hB, htr, htr, hmul]

/-- Matrix-level Corollary 6: every `SL(2, ℝ)`-conjugation-invariant bilinear pairing `B` on
`Matrix (Fin 2) (Fin 2) ℝ` that is nontrivial on traceless matrices (`Q.trace = 0`) reduces via
unique `τ ∈ {-1, 0, 1}`, nonzero `β`, and `0 < c` to `β * ephPairing τ` composed with
first-coordinate scaling `extCycleEquiv ∘ scaleFirst c ∘ extCycleEquiv.symm`. -/
theorem exists_ephPairing_of_sl2_conj_invariant
    (B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ (g : SL(2, ℝ)) (Q R : Matrix (Fin 2) (Fin 2) ℝ),
      B ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * R * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        B Q R)
    (hnt : ∃ Q R : Matrix (Fin 2) (Fin 2) ℝ, Q.trace = 0 ∧ R.trace = 0 ∧ B Q R ≠ 0) :
    ∃! τ : ℝ, τ ∈ ({-1, 0, 1} : Set ℝ) ∧
      ∃ β c : ℝ, β ≠ 0 ∧ 0 < c ∧ ∀ Q R : Matrix (Fin 2) (Fin 2) ℝ,
        B Q R =
          β * ephPairing τ
            (extCycleEquiv (scaleFirst c (extCycleEquiv.symm Q)))
            (extCycleEquiv (scaleFirst c (extCycleEquiv.symm R))) := by
  let J : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun r s ↦ B (extCycleEquiv (Pi.single r 1)) (extCycleEquiv (Pi.single s 1))
  have hB_eq (v w : Fin 4 → ℝ) :
      B (extCycleEquiv v) (extCycleEquiv w) = dotProduct v (J.mulVec w) := by
    have hdec (u : Fin 4 → ℝ) : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 +
        u 2 • Pi.single 2 1 + u 3 • Pi.single 3 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hdec v, hdec w]
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hJinv : ∀ g : SL(2, ℝ), (sl2RepMat g)ᵀ * J * sl2RepMat g = J := by
    intro g; ext r s
    have hmat (M : Matrix (Fin 4) (Fin 4) ℝ) :
        dotProduct (Pi.single r 1) (M.mulVec (Pi.single s 1)) = M r s := by simp
    rw [← hmat ((sl2RepMat g)ᵀ * J * sl2RepMat g), ← hmat J, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (Pi.single r 1) (sl2RepMat g)ᵀ, Matrix.vecMul_transpose,
      ← hB_eq, ← hB_eq, extCycleEquiv_sl2RepMat_mulVec, extCycleEquiv_sl2RepMat_mulVec]
    exact hinv g _ _
  have hJnt : ∃ v w : Fin 4 → ℝ, v 0 = 0 ∧ w 0 = 0 ∧ dotProduct v (J.mulVec w) ≠ 0 := by
    obtain ⟨Q, R, hQ, hR, hBne⟩ := hnt
    refine ⟨extCycleEquiv.symm Q, extCycleEquiv.symm R, ?_, ?_, ?_⟩
    · simp only [extCycleEquiv_symm_apply_zero]; rw [Matrix.trace_fin_two] at hQ; linarith
    · simp only [extCycleEquiv_symm_apply_zero]; rw [Matrix.trace_fin_two] at hR; linarith
    · rw [← hB_eq, extCycleEquiv.apply_symm_apply, extCycleEquiv.apply_symm_apply]; exact hBne
  obtain ⟨τ, ⟨hτmem, β, c, hβ, hc, hvec⟩, huniq⟩ :=
    exists_ephVecPairing_of_sl2RepMat_invariant hJinv hJnt
  refine ⟨τ, ⟨hτmem, β, c, hβ, hc, fun Q R ↦ ?_⟩,
    fun τ' ⟨hτ'mem, β', c', hβ', hc', hmat⟩ ↦ ?_⟩
  · conv_lhs => rw [← extCycleEquiv.apply_symm_apply Q, ← extCycleEquiv.apply_symm_apply R]
    rw [hB_eq, hvec, ephPairing_extCycleEquiv]
  · refine huniq τ' ⟨hτ'mem, β', c', hβ', hc', fun v w ↦ ?_⟩
    have hm := hmat (extCycleEquiv v) (extCycleEquiv w)
    rw [hB_eq, extCycleEquiv.symm_apply_apply, extCycleEquiv.symm_apply_apply,
      ephPairing_extCycleEquiv] at hm
    exact hm

/-- Counterexample to Corollary 6 without nondegeneracy on traceless matrices: the rank-one trace
pairing `B₀(Q, R) = Q.trace * R.trace` is `SL(2, ℝ)`-conjugation-invariant and nonzero on `(1, 1)`,
yet vanishes on traceless matrices and is not isomorphic to any `β * ephPairing τ` under
`scaleFirst` or any linear equivalence on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem sl2_conj_invariant_bilin_degenerate_counterexample :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun Q :=
          { toFun R := Q.trace * R.trace
            map_add' R₁ R₂ := by simp [Matrix.trace_add, mul_add]
            map_smul' a R := by simp [Matrix.trace_smul]; ring }
        map_add' Q₁ Q₂ := by ext R; simp [Matrix.trace_add, add_mul]
        map_smul' a Q := by ext R; simp [Matrix.trace_smul]; ring }
    (∀ (g : SL(2, ℝ)) (Q R : Matrix (Fin 2) (Fin 2) ℝ),
      B₀ ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * R * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        B₀ Q R) ∧
      B₀ 1 1 ≠ 0 ∧
      (∀ Q R : Matrix (Fin 2) (Fin 2) ℝ, Q.trace = 0 → R.trace = 0 → B₀ Q R = 0) ∧
      (¬∃ τ β c : ℝ, ∀ Q R : Matrix (Fin 2) (Fin 2) ℝ,
        B₀ Q R =
          β * ephPairing τ
            (extCycleEquiv (scaleFirst c (extCycleEquiv.symm Q)))
            (extCycleEquiv (scaleFirst c (extCycleEquiv.symm R)))) ∧
      (¬∃ (τ β : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ),
        ∀ Q R : Matrix (Fin 2) (Fin 2) ℝ, B₀ Q R = β * ephPairing τ (L Q) (L R)) := by
  intro B₀
  have hinv : ∀ (g : SL(2, ℝ)) (Q R : Matrix (Fin 2) (Fin 2) ℝ),
      B₀ ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * R * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
        B₀ Q R :=
    (sl2_conj_invariant_bilin_iff B₀).mpr ⟨1, 0, fun Q R ↦ by simp [B₀]⟩
  have h11 : B₀ 1 1 ≠ 0 := by simp [B₀]
  have htr0 : ∀ Q R : Matrix (Fin 2) (Fin 2) ℝ, Q.trace = 0 → R.trace = 0 → B₀ Q R = 0 :=
    fun Q R hQ _ ↦ by simp [B₀, hQ]
  have hdeg := sl2RepMat_invariant_degenerate_counterexample
  let J₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  have hJ0_eq (v w : Fin 4 → ℝ) :
      dotProduct v (J₀.mulVec w) = 4⁻¹ * B₀ (extCycleEquiv v) (extCycleEquiv w) := by
    simp [J₀, B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.trace_fin_two]; ring
  refine ⟨hinv, h11, htr0, ?_, ?_⟩
  · rintro ⟨τ, β, c, h⟩
    apply hdeg.2.2.2.1
    refine ⟨τ, 4⁻¹ * β, c, fun v w ↦ ?_⟩
    rw [hJ0_eq, h, ephPairing_extCycleEquiv, extCycleEquiv.symm_apply_apply,
      extCycleEquiv.symm_apply_apply, mul_assoc]
  · rintro ⟨τ, β, L, h⟩
    apply hdeg.2.2.2.2
    let L' : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      extCycleEquiv.trans (L.trans extCycleEquiv.symm)
    refine ⟨τ, 4⁻¹ * β, L', fun v w ↦ ?_⟩
    rw [hJ0_eq, h, mul_assoc]
    have hL' (u : Fin 4 → ℝ) : L (extCycleEquiv u) = extCycleEquiv (L' u) := by simp [L']
    rw [hL' v, hL' w, ephPairing_extCycleEquiv]

/-- `τ`-orthogonality predicate `ephPairing τ Q R = 0`. -/
def IsTauOrthogonal (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ephPairing τ Q R = 0
theorem isTauOrthogonal_def (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauOrthogonal τ Q R = (ephPairing τ Q R = 0) := rfl
@[simp, grind =] theorem isTauOrthogonal_iff (τ : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauOrthogonal τ Q R ↔ ephPairing τ Q R = 0 := Iff.rfl

/-- `τ`-isotropy (self-orthogonality) predicate `ephPairing τ Q Q = 0`. -/
def IsTauIsotropic (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ephPairing τ Q Q = 0
theorem isTauIsotropic_def (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauIsotropic τ Q = (ephPairing τ Q Q = 0) := rfl
@[simp, grind =] theorem isTauIsotropic_iff (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauIsotropic τ Q ↔ ephPairing τ Q Q = 0 := Iff.rfl

/-- Hyperbolic self-pairing `ephPairing 1 Q Q = 2 * det Q` and `1`-isotropy `↔ det Q = 0`. -/
@[simp, grind =] theorem ephPairing_one_self (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing 1 Q Q = 2 * Q.det := by
  rw [ephPairing_one, Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_fin_two]; simp; ring

theorem isTauIsotropic_one_iff (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauIsotropic 1 Q ↔ Q.det = 0 := by
  rw [isTauIsotropic_iff, ephPairing_one_self, mul_eq_zero]; simp

/-- Normalized `τ`-isotropic matrix `[[u + v, -(u² - τ v²)], [1, -u + v]]` for `(u, v) ∈ ℝ × ℝ`. -/
noncomputable def normIsoMat (τ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  extCycleEquiv ![p.2, p.1, 1, p.1 ^ 2 - τ * p.2 ^ 2]
theorem normIsoMat_def (τ : ℝ) (p : ℝ × ℝ) :
    normIsoMat τ p = extCycleEquiv ![p.2, p.1, 1, p.1 ^ 2 - τ * p.2 ^ 2] := rfl
theorem normIsoMat_isTauIsotropic (τ : ℝ) (p : ℝ × ℝ) :
    IsTauIsotropic τ (normIsoMat τ p) := by
  rw [isTauIsotropic_iff, normIsoMat_def, ephPairing_extCycleEquiv, ephVecPairing_def]; simp; ring
@[simp, grind =] theorem normIsoMat_one_zero (τ : ℝ) (p : ℝ × ℝ) : normIsoMat τ p 1 0 = 1 := rfl

/-- Bijection between `ℝ × ℝ` and normalized `τ`-isotropic `2 × 2` matrices (`Q 1 0 = 1`). -/
noncomputable def normIsoEquiv (τ : ℝ) :
    (ℝ × ℝ) ≃ {Q : Matrix (Fin 2) (Fin 2) ℝ // Q 1 0 = 1 ∧ IsTauIsotropic τ Q} where
  toFun p := ⟨normIsoMat τ p, normIsoMat_one_zero τ p, normIsoMat_isTauIsotropic τ p⟩
  invFun Q := ((Q.1 0 0 - Q.1 1 1) / 2, (Q.1 0 0 + Q.1 1 1) / 2)
  left_inv p := by ext <;> simp [normIsoMat_def]; ring
  right_inv := by
    rintro ⟨Q, hk1, hiso⟩; apply Subtype.ext
    rw [isTauIsotropic_iff, ← extCycleEquiv.apply_symm_apply Q, ephPairing_extCycleEquiv,
      ephVecPairing_def] at hiso
    simp only [extCycleEquiv_symm_apply_zero, extCycleEquiv_symm_apply_one,
      extCycleEquiv_symm_apply_two, extCycleEquiv_symm_apply_three, hk1] at hiso
    have hm : Q 0 1 = -(((Q 0 0 - Q 1 1) / 2) ^ 2 - τ * ((Q 0 0 + Q 1 1) / 2) ^ 2) := by linarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [normIsoMat_def, hk1, hm] <;> ring

/-- General `(τ', τ)` and `e`-orthogonal (`τ' = -1`) conic incidence equations. -/
theorem isTauOrthogonal_extCycleEquiv_normIsoMat_iff (τ' τ n l k m u v : ℝ) :
    IsTauOrthogonal τ' (extCycleEquiv ![n, l, k, m]) (normIsoMat τ (u, v)) ↔
      k * (u ^ 2 - τ * v ^ 2) - 2 * l * u + 2 * τ' * n * v + m = 0 := by
  rw [isTauOrthogonal_iff, normIsoMat_def, ephPairing_extCycleEquiv, ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff (τ n l k m u v : ℝ) :
    IsTauOrthogonal (-1) (extCycleEquiv ![n, l, k, m]) (normIsoMat τ (u, v)) ↔
      k * (u ^ 2 - τ * v ^ 2) - 2 * l * u - 2 * n * v + m = 0 := by
  rw [isTauOrthogonal_extCycleEquiv_normIsoMat_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Basepoint matrix `ι_τ = normIsoMat τ (0, 1) = [[1, τ], [1, 1]]` representing `(0, 1)`. -/
noncomputable def iotaMat (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, τ], ![1, 1]]
theorem iotaMat_def (τ : ℝ) : iotaMat τ = Matrix.of ![![1, τ], ![1, 1]] := rfl
@[simp, grind =] theorem normIsoMat_zero_one (τ : ℝ) : normIsoMat τ (0, 1) = iotaMat τ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [normIsoMat_def, iotaMat_def]
theorem iotaMat_isTauIsotropic (τ : ℝ) : IsTauIsotropic τ (iotaMat τ) := by
  rw [← normIsoMat_zero_one]; exact normIsoMat_isTauIsotropic τ (0, 1)

/-- Normalized real-line bilinear form `realLineMat = [[2^{-1/2}, 0], [0, 2^{-1/2}]]` satisfying
`⟨realLineMat, realLineMat⟩_τ = τ` (hence `±1` for `τ = ±1`). -/
noncomputable def realLineMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(Real.sqrt 2)⁻¹, 0], ![0, (Real.sqrt 2)⁻¹]]
theorem realLineMat_def :
    realLineMat = Matrix.of ![![(Real.sqrt 2)⁻¹, 0], ![0, (Real.sqrt 2)⁻¹]] := rfl

/-- Coordinate expression `extCycleEquiv ![(Real.sqrt 2)⁻¹, 0, 0, 0] = realLineMat`. -/
theorem extCycleEquiv_realLine :
    extCycleEquiv ![(Real.sqrt 2)⁻¹, 0, 0, 0] = realLineMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realLineMat_def]

/-- Self-pairing `⟨realLineMat, realLineMat⟩_τ = τ` (normalizing `⟨ℝ, ℝ⟩_τ = ±1` for `τ = ±1`). -/
theorem ephPairing_realLineMat_self (τ : ℝ) :
    ephPairing τ realLineMat realLineMat = τ := by
  rw [← extCycleEquiv_realLine, ephPairing_extCycleEquiv, ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc 2 * τ * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ - 2 * 0 * 0 + 0 * 0 + 0 * 0
    _ = 2 * τ * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
    _ = 2 * τ * 2⁻¹ := by rw [hsq]
    _ = τ := by ring

/-- Central `SL(2, ℝ)`-conjugation invariance `g * realLineMat * g⁻¹ = realLineMat`. -/
theorem sl2_conj_realLineMat (g : SL(2, ℝ)) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * realLineMat *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = realLineMat := by
  have hsmul : realLineMat = (Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realLineMat_def]
  have hinv : (g : Matrix (Fin 2) (Fin 2) ℝ) * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinv]

/-- Explicit EPH pairing `⟨extCycleEquiv ![n, l, k, m], realLineMat⟩_τ = √2 * τ * n`. -/
theorem ephPairing_extCycleEquiv_realLineMat (τ n l k m : ℝ) :
    ephPairing τ (extCycleEquiv ![n, l, k, m]) realLineMat = Real.sqrt 2 * τ * n := by
  rw [← extCycleEquiv_realLine, ephPairing_extCycleEquiv, ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    calc (2 : ℝ) * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
      _ = Real.sqrt 2 := by rw [mul_inv_cancel₀ hne, mul_one]
  linear_combination τ * n * h2

/-- `realLineMat` is `(-1)`-orthogonal to `normIsoMat τ (u, v)` if and only if `v = 0`. -/
theorem isTauOrthogonal_neg_one_realLineMat_normIsoMat_iff (τ u v : ℝ) :
    IsTauOrthogonal (-1) realLineMat (normIsoMat τ (u, v)) ↔ v = 0 := by
  rw [← extCycleEquiv_realLine, isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]
  have hne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
  have hmul : -2 * (Real.sqrt 2)⁻¹ * v = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hne)

/-! ### 3. Canonical One-Parameter Subgroups `A`, `N`, `K`, `A'`, `N'`, and `H_τ` -/

/-- Canonical diagonal subgroup element `[[exp(-t), 0], [0, exp(t)]] ∈ SL(2, ℝ)`. -/
noncomputable def matA (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.exp (-t), 0], ![0, Real.exp t]], by
    rw [Matrix.det_fin_two]; simp [← Real.exp_add]⟩

/-- Canonical upper-unitriangular subgroup element `[[1, t], [0, 1]] ∈ SL(2, ℝ)`. -/
def matN (t : ℝ) : SL(2, ℝ) := ⟨Matrix.of ![![1, t], ![0, 1]], by norm_num [Matrix.det_fin_two]⟩

/-- Canonical rotation subgroup element `[[cos t, -sin t], [sin t, cos t]] ∈ SL(2, ℝ)`. -/
noncomputable def matK (t : ℝ) : SL(2, ℝ) := Matrix.SpecialLinearGroup.rotation (-t)

/-- Canonical split hyperbolic subgroup element `[[cosh t, sinh t], [sinh t, cosh t]]` in
`SL(2, ℝ)`. -/
noncomputable def matAPrime (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]], by
    rw [Matrix.det_fin_two]; simp [← sq, Real.cosh_sq_sub_sinh_sq]⟩

/-- Canonical lower-unitriangular subgroup element `[[1, 0], [t, 1]] ∈ SL(2, ℝ)`. -/
def matNPrime (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by norm_num [Matrix.det_fin_two]⟩

@[simp, grind =] theorem matA_zero : matA 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matA]
@[simp, grind =] theorem matA_add (s t : ℝ) : matA (s + t) = matA s * matA t := by
  apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [matA, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]
@[simp, grind =] theorem matN_zero : matN 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matN]
@[simp, grind =] theorem matN_add (s t : ℝ) : matN (s + t) = matN s * matN t := by
  apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [matN, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
@[simp, grind =] theorem matK_zero : matK 0 = 1 := by simp [matK]
@[simp, grind =] theorem matK_add (s t : ℝ) : matK (s + t) = matK s * matK t := by
  rw [matK, matK, matK, neg_add, add_comm (-s) (-t), Matrix.SpecialLinearGroup.rotation_add]
  apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp, grind =] theorem matAPrime_zero : matAPrime 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matAPrime]
@[simp, grind =] theorem matAPrime_add (s t : ℝ) :
    matAPrime (s + t) = matAPrime s * matAPrime t := by
  apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [matAPrime, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring
@[simp, grind =] theorem matNPrime_zero : matNPrime 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matNPrime]
@[simp, grind =] theorem matNPrime_add (s t : ℝ) :
    matNPrime (s + t) = matNPrime s * matNPrime t := by
  apply Matrix.SpecialLinearGroup.ext; rw [Matrix.SpecialLinearGroup.coe_mul]
  intro i j; fin_cases i <;> fin_cases j <;> simp [matNPrime, Matrix.mul_apply, Fin.sum_univ_two]

/-- Continuous one-parameter homomorphism `Multiplicative ℝ →ₜ* SL(2, ℝ)` for `A`. -/
noncomputable def homA : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun t := matA (Multiplicative.toAdd t)
  map_one' := matA_zero
  map_mul' _ _ := matA_add _ _
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> fun_prop) _

/-- Continuous one-parameter homomorphism `Multiplicative ℝ →ₜ* SL(2, ℝ)` for `N`. -/
def homN : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun t := matN (Multiplicative.toAdd t)
  map_one' := matN_zero
  map_mul' _ _ := matN_add _ _
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> fun_prop) _

/-- Continuous one-parameter homomorphism `Multiplicative ℝ →ₜ* SL(2, ℝ)` for `K`. -/
noncomputable def homK : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun t := matK (Multiplicative.toAdd t)
  map_one' := matK_zero
  map_mul' _ _ := matK_add _ _
  continuous_toFun := Matrix.SpecialLinearGroup.continuous_rotation.comp continuous_toAdd.neg

/-- Continuous one-parameter homomorphism `Multiplicative ℝ →ₜ* SL(2, ℝ)` for `A'`. -/
noncomputable def homAPrime : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun t := matAPrime (Multiplicative.toAdd t)
  map_one' := matAPrime_zero
  map_mul' _ _ := matAPrime_add _ _
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> fun_prop) _

/-- Continuous one-parameter homomorphism `Multiplicative ℝ →ₜ* SL(2, ℝ)` for `N'`. -/
def homNPrime : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun t := matNPrime (Multiplicative.toAdd t)
  map_one' := matNPrime_zero
  map_mul' _ _ := matNPrime_add _ _
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;> fun_prop) _

/-- Canonical diagonal one-parameter subgroup `A ≤ SL(2, ℝ)`. -/
noncomputable def subgroupA : Subgroup SL(2, ℝ) := homA.toMonoidHom.range

/-- Canonical upper-unitriangular one-parameter subgroup `N ≤ SL(2, ℝ)`. -/
def subgroupN : Subgroup SL(2, ℝ) := homN.toMonoidHom.range

/-- Canonical rotation one-parameter subgroup `K = SO(2) ≤ SL(2, ℝ)`. -/
noncomputable def subgroupK : Subgroup SL(2, ℝ) := homK.toMonoidHom.range

/-- Canonical split hyperbolic one-parameter subgroup `A' ≤ SL(2, ℝ)`. -/
noncomputable def subgroupAPrime : Subgroup SL(2, ℝ) := homAPrime.toMonoidHom.range

/-- Canonical lower-unitriangular one-parameter subgroup `N' ≤ SL(2, ℝ)`. -/
def subgroupNPrime : Subgroup SL(2, ℝ) := homNPrime.toMonoidHom.range

/-- Universal `H_τ` matrix subgroup `{[[a, τ b], [b, a]] ∈ SL(2, ℝ)}`. -/
def subgroupHFull (τ : ℝ) : Subgroup SL(2, ℝ) where
  carrier := {g : SL(2, ℝ) | g 0 0 = g 1 1 ∧ g 0 1 = τ * g 1 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at hg hh ⊢
    exact ⟨by rw [hg.1, hg.2, hh.1, hh.2]; ring, by rw [hg.1, hg.2, hh.1, hh.2]; ring⟩
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hg ⊢
    exact ⟨hg.1.symm, by rw [hg.2]; ring⟩

/-- Connected one-parameter subgroup `H_τ ≤ SL(2, ℝ)` (`K, N', A'` for `τ = -1, 0, 1`). -/
noncomputable def subgroupH (τ : ℝ) : Subgroup SL(2, ℝ) :=
  if τ < 0 then subgroupK else if τ = 0 then subgroupNPrime else subgroupAPrime

@[simp, grind =] theorem subgroupH_neg_one : subgroupH (-1) = subgroupK := by simp [subgroupH]
@[simp, grind =] theorem subgroupH_zero : subgroupH 0 = subgroupNPrime := by simp [subgroupH]
@[simp, grind =] theorem subgroupH_one : subgroupH 1 = subgroupAPrime := by simp [subgroupH]

/-- Every element of `subgroupHFull τ` stabilizes the basepoint `iotaMat τ` under conjugation. -/
theorem conj_iotaMat_of_mem_subgroupHFull {τ : ℝ} {g : SL(2, ℝ)} (hg : g ∈ subgroupHFull τ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * iotaMat τ *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = iotaMat τ := by
  obtain ⟨h00, h01⟩ : g 0 0 = g 1 1 ∧ g 0 1 = τ * g 1 0 := hg
  have hdet : g 1 1 ^ 2 - τ * g 1 0 ^ 2 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two, h00, h01] at h; linear_combination h
  rw [Matrix.SpecialLinearGroup.coe_inv, iotaMat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h00, h01]
  · linear_combination hdet
  · linear_combination τ * hdet
  · linear_combination hdet
  · linear_combination hdet

end Papers.arxiv_1507_02257
