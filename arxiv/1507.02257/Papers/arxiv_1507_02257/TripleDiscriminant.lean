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

public import Papers.arxiv_1507_02257.MoebiusClassification
public import Papers.arxiv_1507_02257.CycleGeometrisation

/-!
# Triple Discriminant, Fixed-Point Classification of $\phi_{XY}$, and $H_\tau$-Invariant Families

This module formalizes the second half of Section 6 of Vladimir V. Kisil, "Poincaré Extension of
Möbius Transformations" (`arXiv:1507.02257`), under standard Lean axioms: the explicit
$3 \times 3$ determinant coefficients and quadratic discriminant classifying the number of
projective fixed points of the canonical Möbius transformation $\phi_{XY}$ associated to an
aligned triple of intervals, the $4 \times 4$ homogeneous fixed-point linear system and its
elliptic-orthogonality reformulation via rank-one mixed-point matrices, the $H_\tau$-invariant
interval families $I_{\tau, t}$, the $2$-dimensional centralizer space of $H_\tau$-invariant
$2 \times 2$ bilinear forms, and the sharp classification of $\tau$-isotropic forms in that
centralizer.

## Main declarations

* `Papers.«arxiv-1507.02257».tripleDetA`, `Papers.«arxiv-1507.02257».tripleDetB`,
  `Papers.«arxiv-1507.02257».tripleDetC`, `Papers.«arxiv-1507.02257».tripleDiscriminant`,
  `Papers.«arxiv-1507.02257».fixedPointSysMat`,
  `Papers.«arxiv-1507.02257».det_fixedPointSysMat`,
  `Papers.«arxiv-1507.02257».tripleDiscriminant_eq_of_sl2_smul`: the three $3 \times 3$
  determinants, the triple discriminant $B^2 - 4 A C$, the $4 \times 4$ fixed-point system matrix
  and its quadratic determinant expansion, and the rational Vandermonde-trace identity relating
  `tripleDiscriminant` to $\mathrm{tr}(g)^2 - 4$.
* `Papers.«arxiv-1507.02257».phiXY_fixedPoints_finite`,
  `Papers.«arxiv-1507.02257».phiXY_no_fixedPoint_iff_tripleDiscriminant_neg`,
  `Papers.«arxiv-1507.02257».phiXY_ncard_fixedPoints_eq_zero_iff`,
  `Papers.«arxiv-1507.02257».phiXY_existsUnique_fixedPoint_iff_tripleDiscriminant_eq_zero`,
  `Papers.«arxiv-1507.02257».phiXY_ncard_fixedPoints_eq_one_iff`,
  `Papers.«arxiv-1507.02257».phiXY_two_fixedPoints_iff_tripleDiscriminant_pos`,
  `Papers.«arxiv-1507.02257».phiXY_ncard_fixedPoints_eq_two_iff`: finiteness of the projective
  fixed-point set of a non-identity $\phi_{XY}$ and exact characterization of $0$, $1$, or $2$
  fixed points on $\mathbb{R}\mathrm{P}^1$ by the sign of `tripleDiscriminant`.
* `Papers.«arxiv-1507.02257».mixedPointMat`,
  `Papers.«arxiv-1507.02257».mixedPointMat_isTauIsotropic_one`,
  `Papers.«arxiv-1507.02257».isTauOrthogonal_neg_one_mixedPointMat_iff`: rank-one $1$-isotropic
  matrix $\begin{pmatrix} x & -x y \\ 1 & -y \end{pmatrix}$ and elliptic-orthogonality
  characterization of $a x + b - c x y - d y = 0$.
* `Papers.«arxiv-1507.02257».subgroupHFull_mul_comm`,
  `Papers.«arxiv-1507.02257».subgroupH_mul_comm`,
  `Papers.«arxiv-1507.02257».iTauGen`, `Papers.«arxiv-1507.02257».projITauSet`,
  `Papers.«arxiv-1507.02257».affineITauSet`, `Papers.«arxiv-1507.02257».hTauCentralizer`,
  `Papers.«arxiv-1507.02257».mem_hTauCentralizer_iff_exists`,
  `Papers.«arxiv-1507.02257».eq_smul_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic`:
  commutativity of $H_\tau$, $H_\tau$-invariance of $I_{\tau, t}$, complete description of
  $H_\tau$-invariant $2 \times 2$ matrices, and sharp $\tau$-isotropic uniqueness up to scalar.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 6, Proposition 14, Eq. (23), and Eq. (24) (lines 1352–1430):
  `tripleDetA`, `tripleDetB`, `tripleDetC`, `tripleDiscriminant`,
  `fixedPointSysMat`, `fixedPointSysMat_mulVec_eq_zero_iff`, `det_fixedPointSysMat`,
  `det_fixedPointSysMat_eq_zero_iff`, `tripleDetA_eq_of_sl2_smul`, `tripleDetB_eq_of_sl2_smul`,
  `tripleDetC_eq_of_sl2_smul`, `tripleDiscriminant_eq_of_sl2_smul`, `phiXY_ne_one_of_first_ne`,
  `phiXY_smul_ofReal_eq_self_iff`, `phiXY_smul_infty_eq_self_iff`, `phiXY_fixedPoints_finite`,
  `phiXY_no_fixedPoint_iff_tripleDiscriminant_neg`, `phiXY_ncard_fixedPoints_eq_zero_iff`,
  `phiXY_existsUnique_fixedPoint_iff_tripleDiscriminant_eq_zero`,
  `phiXY_ncard_fixedPoints_eq_one_iff`, `phiXY_two_fixedPoints_iff_tripleDiscriminant_pos`,
  `phiXY_ncard_fixedPoints_eq_two_iff`.
* Section 6, Remark 15 (lines 1431–1441): `mixedPointMat`, `det_mixedPointMat`,
  `ephPairing_mixedPointMat_self`, `ephPairing_one_mixedPointMat_self`,
  `mixedPointMat_isTauIsotropic_one`, `ephPairing_neg_one_mixedPointMat`,
  `isTauOrthogonal_neg_one_mixedPointMat_iff`, `fixedPointSysMat_mulVec_eq_zero_iff_orthogonal`.
* Section 6, Lemma 16 (Eq. (25)) and centralizer analysis
  (lines 1442–1485): `subgroupHFull_mul_comm`, `subgroupH_le_subgroupHFull`, `subgroupH_mul_comm`,
  `iTauGen`, `iTauGen_eq_hTauElem`, `iTauGen_mem_subgroupH`, `iTauGen_psl_ne_one`,
  `iTauGen_smul_ofReal`, `projITauSet`, `affineITauSet`, `ofReal_prod_mem_projITauSet_iff`,
  `projITauSet_invariant_subgroupH`, `affineITauSet_invariant_subgroupH`,
  `phiXY_eq_iTauGen_of_mem_affineITauSet`, `hTauCentralizer`, `mem_hTauCentralizer_iff_exists`,
  `sl2RepMat_mulVec_eq_self_iff_mem_hTauCentralizer`, `ephPairing_centralizerMat_self`,
  `iotaMat_mem_hTauCentralizer`, `eq_smul_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic`,
  `eq_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic`.

## Formalization notes

* Section 6 (lines 1476–1480 of `poincare-extension.tex` in `arXiv:1507.02257`): for a general
  matrix $Q = \begin{pmatrix} a & \tau b \\ b & a \end{pmatrix}$ in the $H_\tau$-centralizer, one
  has $\langle Q, Q\rangle_\tau = 2 \tau (a^2 - b^2)$ (`ephPairing_centralizerMat_self`). At
  $\tau = 0$, every matrix in the $2$-dimensional centralizer `hTauCentralizer 0` is $0$-isotropic,
  so $\begin{pmatrix} 2 & 0 \\ 1 & 2 \end{pmatrix}$ is $0$-isotropic and $H_0$-invariant without
  being a scalar multiple of $\iota_0 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
  (`hTauCentralizer_zero_isotropic_counterexample`). At $\tau \in \{-1, 1\}$, $a^2 = b^2$ has two
  scalar lines $a = b$ and $a = -b$, so $\begin{pmatrix} -1 & \tau \\ 1 & -1 \end{pmatrix}$
  (corresponding to $(0, -1)$ in the lower half-plane) is also $\tau$-isotropic and
  $H_\tau$-invariant without being a scalar multiple of $\iota_\tau$
  (`hTauCentralizer_sign_isotropic_counterexample`). Restricting to $\tau \in \{-1, 1\}$ with the
  upper-half-plane sign condition $0 \le Q_{00} Q_{10}$ uniquely singles out the scalar multiples
  of $\iota_\tau$ (`eq_smul_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic`). See
  `README.md#formalization-notes`.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Triple Determinants, Discriminant, and Fixed-Point Classification of `φ_{XY}` -/

/-- Quadratic-term `3 × 3` determinant `det [[x₁, 1, y₁], [x₂, 1, y₂], [x₃, 1, y₃]]` in the
fixed-point equation for three endpoint pairs `(x_j, y_j)`. -/
noncomputable def tripleDetA (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  (Matrix.of ![![x₁, 1, y₁], ![x₂, 1, y₂], ![x₃, 1, y₃]]).det

/-- Definitional unfolding of `tripleDetA`. -/
theorem tripleDetA_def (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ =
      (Matrix.of ![![x₁, 1, y₁], ![x₂, 1, y₂], ![x₃, 1, y₃]]).det := by rfl

/-- Linear-term `3 × 3` determinant
`det [[1, x₁ y₁, y₁ - x₁], [1, x₂ y₂, y₂ - x₂], [1, x₃ y₃, y₃ - x₃]]` in the fixed-point equation
for three endpoint pairs `(x_j, y_j)`. -/
noncomputable def tripleDetB (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  (Matrix.of ![![1, x₁ * y₁, y₁ - x₁], ![1, x₂ * y₂, y₂ - x₂], ![1, x₃ * y₃, y₃ - x₃]]).det

/-- Definitional unfolding of `tripleDetB`. -/
theorem tripleDetB_def (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    tripleDetB x₁ x₂ x₃ y₁ y₂ y₃ =
      (Matrix.of ![![1, x₁ * y₁, y₁ - x₁],
        ![1, x₂ * y₂, y₂ - x₂], ![1, x₃ * y₃, y₃ - x₃]]).det := by rfl

/-- Constant-term `3 × 3` determinant
`det [[x₁, -x₁ y₁, y₁], [x₂, -x₂ y₂, y₂], [x₃, -x₃ y₃, y₃]]` in the fixed-point equation for three
endpoint pairs `(x_j, y_j)`. -/
noncomputable def tripleDetC (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  (Matrix.of ![![x₁, -(x₁ * y₁), y₁], ![x₂, -(x₂ * y₂), y₂], ![x₃, -(x₃ * y₃), y₃]]).det

/-- Definitional unfolding of `tripleDetC`. -/
theorem tripleDetC_def (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    tripleDetC x₁ x₂ x₃ y₁ y₂ y₃ =
      (Matrix.of ![![x₁, -(x₁ * y₁), y₁], ![x₂, -(x₂ * y₂), y₂], ![x₃, -(x₃ * y₃), y₃]]).det := by
  rfl

/-- Discriminant `B² - 4 A C` classifying the number of fixed points of the Möbius transformation
determined by three endpoint pairs `(x₁, y₁), (x₂, y₂), (x₃, y₃)`. -/
noncomputable def tripleDiscriminant (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : ℝ :=
  (tripleDetB x₁ x₂ x₃ y₁ y₂ y₃) ^ 2 -
    4 * tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ * tripleDetC x₁ x₂ x₃ y₁ y₂ y₃

/-- Definitional unfolding of `tripleDiscriminant`. -/
theorem tripleDiscriminant_def (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ =
      (tripleDetB x₁ x₂ x₃ y₁ y₂ y₃) ^ 2 -
        4 * tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ * tripleDetC x₁ x₂ x₃ y₁ y₂ y₃ := by rfl

/-- Homogeneous `4 × 4` linear system matrix encoding the conditions that `[[a, b], [c, d]]` maps
`x_j ↦ y_j` (`j = 1, 2, 3`) and fixes `s`. -/
noncomputable def fixedPointSysMat (x₁ x₂ x₃ y₁ y₂ y₃ s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![x₁, 1, -(x₁ * y₁), -y₁],
    ![x₂, 1, -(x₂ * y₂), -y₂],
    ![x₃, 1, -(x₃ * y₃), -y₃],
    ![s, 1, -(s ^ 2), -s]]

/-- Definitional unfolding of `fixedPointSysMat`. -/
theorem fixedPointSysMat_def (x₁ x₂ x₃ y₁ y₂ y₃ s : ℝ) :
    fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s =
      Matrix.of ![![x₁, 1, -(x₁ * y₁), -y₁],
        ![x₂, 1, -(x₂ * y₂), -y₂],
        ![x₃, 1, -(x₃ * y₃), -y₃],
        ![s, 1, -(s ^ 2), -s]] := by rfl

/-- Characterization of the homogeneous linear system
`(fixedPointSysMat ... s).mulVec ![a, b, c, d] = 0` as the four bilinear fixed-point/mapping
equations. -/
@[simp, grind =] theorem fixedPointSysMat_mulVec_eq_zero_iff
    (x₁ x₂ x₃ y₁ y₂ y₃ s a b c d : ℝ) :
    (fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s).mulVec ![a, b, c, d] = 0 ↔
      (a * x₁ + b - c * x₁ * y₁ - d * y₁ = 0) ∧
      (a * x₂ + b - c * x₂ * y₂ - d * y₂ = 0) ∧
      (a * x₃ + b - c * x₃ * y₃ - d * y₃ = 0) ∧
      (a * s + b - c * s ^ 2 - d * s = 0) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [fixedPointSysMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i; fin_cases i <;>
      simp [fixedPointSysMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- Exact last-row cofactor expansion of `det (fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s)` as a
quadratic polynomial in `s` with coefficients `-tripleDetA`, `-tripleDetB`, and `-tripleDetC`. -/
theorem det_fixedPointSysMat (x₁ x₂ x₃ y₁ y₂ y₃ s : ℝ) :
    (fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s).det =
      -(s ^ 2 * tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ +
        s * tripleDetB x₁ x₂ x₃ y₁ y₂ y₃ +
        tripleDetC x₁ x₂ x₃ y₁ y₂ y₃) := by
  rw [fixedPointSysMat_def, tripleDetA_def, tripleDetB_def, tripleDetC_def,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, even_two, Even.neg_pow, one_pow,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.succAbove]
  norm_num
  ring

/-- Vanishing of `det (fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s)` is equivalent to the quadratic
equation `s² A + s B + C = 0`. -/
@[simp, grind =] theorem det_fixedPointSysMat_eq_zero_iff (x₁ x₂ x₃ y₁ y₂ y₃ s : ℝ) :
    (fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s).det = 0 ↔
      s ^ 2 * tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ +
        s * tripleDetB x₁ x₂ x₃ y₁ y₂ y₃ +
        tripleDetC x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
  rw [det_fixedPointSysMat, neg_eq_zero]

/-- Rational Vandermonde formula for `tripleDetA` when `y_j = (g₀₀ x_j + g₀₁) / (g₁₀ x_j + g₁₁)`
for `g ∈ SL(2, ℝ)`. -/
theorem tripleDetA_eq_of_sl2_smul (g : SL(2, ℝ)) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁ : g 1 0 * x₁ + g 1 1 ≠ 0) (hx₂ : g 1 0 * x₂ + g 1 1 ≠ 0)
    (hx₃ : g 1 0 * x₃ + g 1 1 ≠ 0)
    (hy₁ : y₁ = (g 0 0 * x₁ + g 0 1) / (g 1 0 * x₁ + g 1 1))
    (hy₂ : y₂ = (g 0 0 * x₂ + g 0 1) / (g 1 0 * x₂ + g 1 1))
    (hy₃ : y₃ = (g 0 0 * x₃ + g 0 1) / (g 1 0 * x₃ + g 1 1)) :
    tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ =
      g 1 0 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  rw [tripleDetA_def, Matrix.det_fin_three, hy₁, hy₂, hy₃,
    eq_div_iff (mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃)]
  simp
  field_simp [hx₁, hx₂, hx₃,
    mul_comm (g 1 0) x₁ ▸ hx₁, mul_comm (g 1 0) x₂ ▸ hx₂, mul_comm (g 1 0) x₃ ▸ hx₃]
  linear_combination g 1 0 * (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) * hdet

/-- Rational Vandermonde formula for `tripleDetB` when `y_j = (g₀₀ x_j + g₀₁) / (g₁₀ x_j + g₁₁)`
for `g ∈ SL(2, ℝ)`. -/
theorem tripleDetB_eq_of_sl2_smul (g : SL(2, ℝ)) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁ : g 1 0 * x₁ + g 1 1 ≠ 0) (hx₂ : g 1 0 * x₂ + g 1 1 ≠ 0)
    (hx₃ : g 1 0 * x₃ + g 1 1 ≠ 0)
    (hy₁ : y₁ = (g 0 0 * x₁ + g 0 1) / (g 1 0 * x₁ + g 1 1))
    (hy₂ : y₂ = (g 0 0 * x₂ + g 0 1) / (g 1 0 * x₂ + g 1 1))
    (hy₃ : y₃ = (g 0 0 * x₃ + g 0 1) / (g 1 0 * x₃ + g 1 1)) :
    tripleDetB x₁ x₂ x₃ y₁ y₂ y₃ =
      (g 1 1 - g 0 0) * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  rw [tripleDetB_def, Matrix.det_fin_three, hy₁, hy₂, hy₃,
    eq_div_iff (mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃)]
  simp
  field_simp [hx₁, hx₂, hx₃,
    mul_comm (g 1 0) x₁ ▸ hx₁, mul_comm (g 1 0) x₂ ▸ hx₂, mul_comm (g 1 0) x₃ ▸ hx₃]
  linear_combination (g 1 1 - g 0 0) * (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) * hdet

/-- Rational Vandermonde formula for `tripleDetC` when `y_j = (g₀₀ x_j + g₀₁) / (g₁₀ x_j + g₁₁)`
for `g ∈ SL(2, ℝ)`. -/
theorem tripleDetC_eq_of_sl2_smul (g : SL(2, ℝ)) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁ : g 1 0 * x₁ + g 1 1 ≠ 0) (hx₂ : g 1 0 * x₂ + g 1 1 ≠ 0)
    (hx₃ : g 1 0 * x₃ + g 1 1 ≠ 0)
    (hy₁ : y₁ = (g 0 0 * x₁ + g 0 1) / (g 1 0 * x₁ + g 1 1))
    (hy₂ : y₂ = (g 0 0 * x₂ + g 0 1) / (g 1 0 * x₂ + g 1 1))
    (hy₃ : y₃ = (g 0 0 * x₃ + g 0 1) / (g 1 0 * x₃ + g 1 1)) :
    tripleDetC x₁ x₂ x₃ y₁ y₂ y₃ =
      -g 0 1 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  rw [tripleDetC_def, Matrix.det_fin_three, hy₁, hy₂, hy₃,
    eq_div_iff (mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃)]
  simp
  field_simp [hx₁, hx₂, hx₃,
    mul_comm (g 1 0) x₁ ▸ hx₁, mul_comm (g 1 0) x₂ ▸ hx₂, mul_comm (g 1 0) x₃ ▸ hx₃]
  linear_combination -g 0 1 * (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) * hdet

/-- Exact rational identity expressing `tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃` as the squared
Vandermonde-to-denominator ratio times `tr(g)² - 4` whenever `g ∈ SL(2, ℝ)` sends `x_j ↦ y_j`
(`j = 1, 2, 3`). -/
theorem tripleDiscriminant_eq_of_sl2_smul (g : SL(2, ℝ)) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx₁ : g 1 0 * x₁ + g 1 1 ≠ 0) (hx₂ : g 1 0 * x₂ + g 1 1 ≠ 0)
    (hx₃ : g 1 0 * x₃ + g 1 1 ≠ 0)
    (hy₁ : y₁ = (g 0 0 * x₁ + g 0 1) / (g 1 0 * x₁ + g 1 1))
    (hy₂ : y₂ = (g 0 0 * x₂ + g 0 1) / (g 1 0 * x₂ + g 1 1))
    (hy₃ : y₃ = (g 0 0 * x₃ + g 0 1) / (g 1 0 * x₃ + g 1 1)) :
    tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ =
      ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))) ^ 2 *
      ((g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  rw [tripleDiscriminant_def,
    tripleDetA_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃,
    tripleDetB_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃,
    tripleDetC_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃,
    Matrix.trace_fin_two]
  set R := (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) /
    ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))
  have hA : g 1 0 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
      ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) = g 1 0 * R :=
    mul_div_assoc _ _ _
  have hB : (g 1 1 - g 0 0) * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
      ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) =
      (g 1 1 - g 0 0) * R := mul_div_assoc _ _ _
  have hC : -g 0 1 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
      ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) = -g 0 1 * R :=
    mul_div_assoc _ _ _
  rw [hA, hB, hC]
  change ((g 1 1 - g 0 0) * R) ^ 2 - 4 * (g 1 0 * R) * (-g 0 1 * R) =
    R ^ 2 * ((g 0 0 + g 1 1) ^ 2 - 4)
  generalize R = r
  linear_combination -4 * r ^ 2 * hdet

private lemma pairwise_ne_of_tripleOrient_ofReal_ne_zero {x₁ x₂ x₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
      (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0) :
    x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₃ ≠ x₁ := by
  have hor_cases : Projectivization.tripleOrient (Projectivization.ofReal x₁)
      (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) = 1 ∨
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) = -1 := by
    generalize h : Projectivization.tripleOrient (Projectivization.ofReal x₁)
      (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) = s at hor
    fin_cases s
    · exact absurd rfl hor
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨h12, h23, h31⟩ := Projectivization.tripleOrient_eq_one_or_neg_one_iff.mp hor_cases
  exact ⟨fun h ↦ h12 (congrArg Projectivization.ofReal h),
    fun h ↦ h23 (congrArg Projectivization.ofReal h),
    fun h ↦ h31 (congrArg Projectivization.ofReal h)⟩

private lemma sl2_smul_ofReal_eq_ofReal_iff (g : SL(2, ℝ)) (x y : ℝ) :
    g • Projectivization.ofReal x = Projectivization.ofReal y ↔
      g 1 0 * x + g 1 1 ≠ 0 ∧ y = (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) := by
  by_cases hden : g 1 0 * x + g 1 1 = 0
  · rw [sl2_smul_ofReal_of_eq_zero g hden]
    exact ⟨fun h ↦ absurd h (Projectivization.infty_ne_ofReal y), fun ⟨hne, _⟩ ↦ absurd hden hne⟩
  · rw [sl2_smul_ofReal_of_ne_zero g hden, Projectivization.ofReal_inj]
    exact ⟨fun h ↦ ⟨hden, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

/-- Sufficient condition for `phiXY` to be non-identity: if `x₁ ≠ y₁`, then `phiXY ... ≠ 1`. -/
theorem phiXY_ne_one_of_first_ne {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hxy₁ : x₁ ≠ y₁) :
    phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂) (Projectivization.ofReal x₃)
      (Projectivization.ofReal y₁) (Projectivization.ofReal y₂) (Projectivization.ofReal y₃)
      hor ≠ 1 := by
  intro h1
  have hs := phiXY_smul_first (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  rw [h1, one_smul, Projectivization.ofReal_inj] at hs
  exact hxy₁ hs

/-- Every non-identity transformation `γ ∈ PSL(2, ℝ)` has a finite fixed-point set on
`ℙ ℝ (Fin 2 → ℝ)`. -/
theorem psl_fixedPoints_finite {γ : PSL(2, ℝ)} (hγ : γ ≠ 1) :
    {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.Finite := by
  by_contra hinf
  change {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.Infinite at hinf
  obtain ⟨p₁, hp₁⟩ := hinf.nonempty
  have hinf₂ : ({p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p} \ {p₁}).Infinite :=
    hinf.sdiff (Set.finite_singleton p₁)
  obtain ⟨p₂, hp₂, hp₂₁⟩ := hinf₂.nonempty
  have hinf₃ : ({p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p} \ {p₁, p₂}).Infinite :=
    hinf.sdiff ((Set.finite_singleton p₂).insert p₁)
  obtain ⟨p₃, hp₃, hp₃₁₂⟩ := hinf₃.nonempty
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hp₂₁ hp₃₁₂
  exact hγ (psl_eq_of_smul_three (Ne.symm hp₂₁) (Ne.symm hp₃₁₂.2) hp₃₁₂.1
    (by simpa using hp₁) (by simpa using hp₂) (by simpa using hp₃))

/-- For any aligned endpoint triples `(x₁, x₂, x₃)` and `(y₁, y₂, y₃)` with `φ_{XY} ≠ 1`, the
projective fixed-point set `{p : ℙ ℝ (Fin 2 → ℝ) | φ_{XY} • p = p}` is finite. -/
theorem phiXY_fixedPoints_finite {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    {p : ℙ ℝ (Fin 2 → ℝ) |
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • p = p}.Finite :=
  psl_fixedPoints_finite hne

private lemma sl2_rep_of_eq_phiXY {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    {g : SL(2, ℝ)}
    (hg : (g : PSL(2, ℝ)) = phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor) :
    (g 1 0 * x₁ + g 1 1 ≠ 0 ∧ y₁ = (g 0 0 * x₁ + g 0 1) / (g 1 0 * x₁ + g 1 1)) ∧
    (g 1 0 * x₂ + g 1 1 ≠ 0 ∧ y₂ = (g 0 0 * x₂ + g 0 1) / (g 1 0 * x₂ + g 1 1)) ∧
    (g 1 0 * x₃ + g 1 1 ≠ 0 ∧ y₃ = (g 0 0 * x₃ + g 0 1) / (g 1 0 * x₃ + g 1 1)) ∧
    ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
      ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1)) ≠ 0 := by
  have hspec := phiXY_spec (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  rw [← hg, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at hspec
  obtain ⟨hx₁, hy₁⟩ := (sl2_smul_ofReal_eq_ofReal_iff g x₁ y₁).mp hspec.1
  obtain ⟨hx₂, hy₂⟩ := (sl2_smul_ofReal_eq_ofReal_iff g x₂ y₂).mp hspec.2.1
  obtain ⟨hx₃, hy₃⟩ := (sl2_smul_ofReal_eq_ofReal_iff g x₃ y₃).mp hspec.2.2
  obtain ⟨hne12, hne23, hne31⟩ := pairwise_ne_of_tripleOrient_ofReal_ne_zero hor.1
  exact ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩, ⟨hx₃, hy₃⟩,
    div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne12) (sub_ne_zero.mpr hne23))
      (sub_ne_zero.mpr hne31)) (mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃)⟩

/-- Finite fixed points `ofReal s` of `phiXY` are characterized by the quadratic equation
`s² * tripleDetA + s * tripleDetB + tripleDetC = 0` (equivalently
`det (fixedPointSysMat ... s) = 0`). -/
theorem phiXY_smul_ofReal_eq_self_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (s : ℝ) :
    phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • Projectivization.ofReal s =
      Projectivization.ofReal s ↔
      s ^ 2 * tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ +
        s * tripleDetB x₁ x₂ x₃ y₁ y₂ y₃ +
        tripleDetC x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
  set φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩, ⟨hx₃, hy₃⟩, hratio_ne⟩ := sl2_rep_of_eq_phiXY hor hg
  rw [← hg, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, sl2_smul_ofReal_eq_ofReal_iff,
    tripleDetA_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃,
    tripleDetB_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃,
    tripleDetC_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃]
  set R := ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
    ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))
  have hquad : s ^ 2 * (g 1 0 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))) +
      s * ((g 1 1 - g 0 0) * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))) +
      (-g 0 1 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
        ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))) =
      R * (s * (g 1 0 * s + g 1 1) - (g 0 0 * s + g 0 1)) := by
    dsimp only [R]; ring
  rw [hquad, mul_eq_zero, or_iff_right hratio_ne]
  constructor
  · rintro ⟨hs_den, hs_eq⟩
    have hm := (eq_div_iff hs_den).mp hs_eq
    linarith
  · intro h0
    have hden : g 1 0 * s + g 1 1 ≠ 0 := by
      intro hd0
      have hnum0 : g 0 0 * s + g 0 1 = 0 := by rw [hd0] at h0; linarith
      have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h := g.2; rwa [Matrix.det_fin_two] at h
      have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) * 1 = 0 := by
        linear_combination g 0 0 * hd0 - g 1 0 * hnum0
      linarith
    exact ⟨hden, (eq_div_iff hden).mpr (by linarith)⟩

/-- `Projectivization.infty` is fixed by `phiXY` if and only if `tripleDetA = 0`. -/
theorem phiXY_smul_infty_eq_self_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃)) :
    phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • Projectivization.infty = Projectivization.infty ↔
      tripleDetA x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
  set φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩, ⟨hx₃, hy₃⟩, hratio_ne⟩ := sl2_rep_of_eq_phiXY hor hg
  rw [← hg, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
    tripleDetA_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃, mul_div_assoc, mul_eq_zero,
    or_iff_left hratio_ne]
  by_cases hg10 : g 1 0 = 0
  · simp [hg10, sl2_smul_infty_of_eq_zero g hg10]
  · simp [hg10, sl2_smul_infty_of_ne_zero g hg10, Projectivization.ofReal_ne_infty]

private lemma exists_pos_factor_tripleDiscriminant {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃)) :
    ∃ (g : SL(2, ℝ)) (K : ℝ),
      (g : PSL(2, ℝ)) = phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor ∧
      0 ≤ (g : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      0 < K ∧
      tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ =
        K * ((g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4) := by
  set φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective φ
  let g : SL(2, ℝ) := if 0 ≤ (g₀ : Matrix (Fin 2) (Fin 2) ℝ).trace then g₀ else -g₀
  have hg_mk : (g : PSL(2, ℝ)) = φ := by
    rw [← hg₀]; dsimp [g]; split_ifs
    · rfl
    · exact Matrix.ProjectiveSpecialLinearGroup.mk_neg g₀
  have hg_tr : 0 ≤ (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    dsimp [g]; split_ifs with h0
    · exact h0
    · change 0 ≤ (-(g₀ : Matrix (Fin 2) (Fin 2) ℝ)).trace; rw [Matrix.trace_neg]; linarith
  obtain ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩, ⟨hx₃, hy₃⟩, hratio_ne⟩ := sl2_rep_of_eq_phiXY hor hg_mk
  refine ⟨g, (((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) /
      ((g 1 0 * x₁ + g 1 1) * (g 1 0 * x₂ + g 1 1) * (g 1 0 * x₃ + g 1 1))) ^ 2,
    hg_mk, hg_tr, sq_pos_of_ne_zero hratio_ne,
    tripleDiscriminant_eq_of_sl2_smul g hx₁ hx₂ hx₃ hy₁ hy₂ hy₃⟩

private lemma conj_psl_mem_map {H : Subgroup SL(2, ℝ)} {g h : SL(2, ℝ)} {φ : PSL(2, ℝ)}
    (hg : (g : PSL(2, ℝ)) = φ) (hh : h * g * h⁻¹ ∈ H) :
    (h : PSL(2, ℝ)) * φ * (h : PSL(2, ℝ))⁻¹ ∈
      Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) H := by
  rw [← hg, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact Subgroup.mem_map_of_mem (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) hh

/-- For `φ_{XY} ≠ 1`, the fixed-point cardinality of `φ_{XY}` on `ℙ ℝ (Fin 2 → ℝ)` is `0` if and
only if `tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0`. -/
theorem phiXY_ncard_fixedPoints_eq_zero_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    {p : ℙ ℝ (Fin 2 → ℝ) |
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • p = p}.ncard = 0 ↔
      tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0 := by
  obtain ⟨g, K, hg_mk, hg_tr, hK, hdisc⟩ := exists_pos_factor_tripleDiscriminant hor
  set φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  rw [hdisc]
  constructor
  · intro hcard
    rcases lt_trichotomy (g : Matrix (Fin 2) (Fin 2) ℝ).trace 2 with hlt | heq | hgt
    · have hsq : (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hK hsq
    · obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupN_iff_trace g).mpr heq
      have hN : ∃ h' : PSL(2, ℝ), h' * φ * h'⁻¹ ∈ pslSubgroupN :=
        ⟨(h : PSL(2, ℝ)), pslSubgroupN_def ▸ conj_psl_mem_map hg_mk hh⟩
      have h1 := (psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one hne).mp hN
      linarith
    · obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupA_iff_trace g).mpr (Or.inl hgt)
      have hA : ∃ h' : PSL(2, ℝ), h' * φ * h'⁻¹ ∈ pslSubgroupA :=
        ⟨(h : PSL(2, ℝ)), pslSubgroupA_def ▸ conj_psl_mem_map hg_mk hh⟩
      have h2 := (psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two hne).mp hA
      linarith
  · intro hneg
    have hsq : (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 < 0 :=
      (mul_neg_iff.mp hneg).resolve_right (fun ⟨hK0, _⟩ ↦ absurd hK0 hK.not_gt) |>.2
    have habs : |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
      rw [abs_of_nonneg hg_tr]; nlinarith
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupK_iff_trace g).mpr (Or.inl habs)
    exact (psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero hne).mp
      ⟨(h : PSL(2, ℝ)), pslSubgroupK_def ▸ conj_psl_mem_map hg_mk hh⟩

/-- For `φ_{XY} ≠ 1`, `φ_{XY}` has no fixed points on `ℙ ℝ (Fin 2 → ℝ)` if and only if
`tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0`. -/
theorem phiXY_no_fixedPoint_iff_tripleDiscriminant_neg {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    (¬ ∃ p : ℙ ℝ (Fin 2 → ℝ),
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • p = p) ↔
      tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ < 0 := by
  rw [← phiXY_ncard_fixedPoints_eq_zero_iff hor hne,
    Set.ncard_eq_zero (hs := phiXY_fixedPoints_finite hor hne), Set.eq_empty_iff_forall_notMem]
  simp

/-- For `φ_{XY} ≠ 1`, the fixed-point cardinality of `φ_{XY}` on `ℙ ℝ (Fin 2 → ℝ)` is `1` if and
only if `tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0`. -/
theorem phiXY_ncard_fixedPoints_eq_one_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    {p : ℙ ℝ (Fin 2 → ℝ) |
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • p = p}.ncard = 1 ↔
      tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
  obtain ⟨g, K, hg_mk, hg_tr, hK, hdisc⟩ := exists_pos_factor_tripleDiscriminant hor
  set φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  rw [hdisc, mul_eq_zero, or_iff_right hK.ne']
  constructor
  · intro hcard
    rcases lt_trichotomy (g : Matrix (Fin 2) (Fin 2) ℝ).trace 2 with hlt | heq | hgt
    · have habs : |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
        rw [abs_of_nonneg hg_tr]; exact hlt
      obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupK_iff_trace g).mpr (Or.inl habs)
      have h0 := (psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero hne).mp
        ⟨(h : PSL(2, ℝ)), pslSubgroupK_def ▸ conj_psl_mem_map hg_mk hh⟩
      linarith
    · rw [heq]; norm_num
    · obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupA_iff_trace g).mpr (Or.inl hgt)
      have h2 := (psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two hne).mp
        ⟨(h : PSL(2, ℝ)), pslSubgroupA_def ▸ conj_psl_mem_map hg_mk hh⟩
      linarith
  · intro hsq
    have heq : (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by nlinarith
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupN_iff_trace g).mpr heq
    exact (psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one hne).mp
      ⟨(h : PSL(2, ℝ)), pslSubgroupN_def ▸ conj_psl_mem_map hg_mk hh⟩

/-- For `φ_{XY} ≠ 1`, `φ_{XY}` has a unique fixed point on `ℙ ℝ (Fin 2 → ℝ)` if and only if
`tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0`. -/
theorem phiXY_existsUnique_fixedPoint_iff_tripleDiscriminant_eq_zero {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    (∃! p : ℙ ℝ (Fin 2 → ℝ),
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • p = p) ↔
      tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
  rw [← phiXY_ncard_fixedPoints_eq_one_iff hor hne, Set.ncard_eq_one]
  constructor
  · rintro ⟨p, hp, huniq⟩
    exact ⟨p, Set.ext fun q ↦ ⟨fun hq ↦ huniq q hq, fun hq ↦ by rwa [Set.mem_singleton_iff.mp hq]⟩⟩
  · rintro ⟨p, hset⟩
    refine ⟨p, ?_, fun q hq ↦ Set.mem_singleton_iff.mp (hset ▸ hq)⟩
    have hp : p ∈ ({p} : Set (ℙ ℝ (Fin 2 → ℝ))) := Set.mem_singleton p
    rwa [← hset] at hp

/-- For `φ_{XY} ≠ 1`, the fixed-point cardinality of `φ_{XY}` on `ℙ ℝ (Fin 2 → ℝ)` is `2` if and
only if `0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃`. -/
theorem phiXY_ncard_fixedPoints_eq_two_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    {p : ℙ ℝ (Fin 2 → ℝ) |
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
        (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
        (Projectivization.ofReal y₃) hor • p = p}.ncard = 2 ↔
      0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ := by
  obtain ⟨g, K, hg_mk, hg_tr, hK, hdisc⟩ := exists_pos_factor_tripleDiscriminant hor
  set φ := phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
    (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
    (Projectivization.ofReal y₃) hor
  rw [hdisc]
  constructor
  · intro hcard
    rcases lt_trichotomy (g : Matrix (Fin 2) (Fin 2) ℝ).trace 2 with hlt | heq | hgt
    · have habs : |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
        rw [abs_of_nonneg hg_tr]; exact hlt
      obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupK_iff_trace g).mpr (Or.inl habs)
      have h0 := (psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero hne).mp
        ⟨(h : PSL(2, ℝ)), pslSubgroupK_def ▸ conj_psl_mem_map hg_mk hh⟩
      linarith
    · obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupN_iff_trace g).mpr heq
      have h1 := (psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one hne).mp
        ⟨(h : PSL(2, ℝ)), pslSubgroupN_def ▸ conj_psl_mem_map hg_mk hh⟩
      linarith
    · exact mul_pos hK (by nlinarith)
  · intro hpos
    have hsq : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 - 4 :=
      pos_of_mul_pos_right hpos hK.le
    have hgt : 2 < (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by nlinarith
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupA_iff_trace g).mpr (Or.inl hgt)
    exact (psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two hne).mp
      ⟨(h : PSL(2, ℝ)), pslSubgroupA_def ▸ conj_psl_mem_map hg_mk hh⟩

/-- For `φ_{XY} ≠ 1`, `φ_{XY}` has exactly two distinct fixed points on `ℙ ℝ (Fin 2 → ℝ)` if and
only if `0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃`. -/
theorem phiXY_two_fixedPoints_iff_tripleDiscriminant_pos {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃))
    (hne : phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
      (Projectivization.ofReal y₃) hor ≠ 1) :
    (∃ p q : ℙ ℝ (Fin 2 → ℝ), p ≠ q ∧
      {r : ℙ ℝ (Fin 2 → ℝ) |
        phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
          (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
          (Projectivization.ofReal y₃) hor • r = r} = {p, q}) ↔
      0 < tripleDiscriminant x₁ x₂ x₃ y₁ y₂ y₃ := by
  rw [← phiXY_ncard_fixedPoints_eq_two_iff hor hne, Set.ncard_eq_two]

/-! ### 2. Mixed-Point Rank-One Matrices and Elliptic Orthogonality -/

/-- Mixed-point `2 × 2` matrix `[[x, -x y], [1, -y]]` encoding the mapping relation `x ↦ y`. -/
def mixedPointMat (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![x, -(x * y)], ![1, -y]]

/-- Definitional unfolding of `mixedPointMat`. -/
theorem mixedPointMat_def (x y : ℝ) :
    mixedPointMat x y = Matrix.of ![![x, -(x * y)], ![1, -y]] := by rfl

@[simp, grind =] theorem mixedPointMat_apply_zero_zero (x y : ℝ) :
    mixedPointMat x y 0 0 = x := by rfl
@[simp, grind =] theorem mixedPointMat_apply_zero_one (x y : ℝ) :
    mixedPointMat x y 0 1 = -(x * y) := by rfl
@[simp, grind =] theorem mixedPointMat_apply_one_zero (x y : ℝ) :
    mixedPointMat x y 1 0 = 1 := by rfl
@[simp, grind =] theorem mixedPointMat_apply_one_one (x y : ℝ) :
    mixedPointMat x y 1 1 = -y := by rfl

/-- At `x = y`, `mixedPointMat x x` coincides with the point cycle `cycleMat x x`. -/
@[simp, grind =] theorem mixedPointMat_self (x : ℝ) : mixedPointMat x x = cycleMat x x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `mixedPointMat x y` has determinant `0`. -/
@[simp, grind =] theorem det_mixedPointMat (x y : ℝ) : (mixedPointMat x y).det = 0 := by
  rw [mixedPointMat_def, Matrix.det_fin_two]; simp

/-- General EPH self-pairing `⟨mixedPointMat x y, mixedPointMat x y⟩_τ = (τ - 1)(x - y)² / 2`. -/
theorem ephPairing_mixedPointMat_self (τ x y : ℝ) :
    ephPairing τ (mixedPointMat x y) (mixedPointMat x y) = (τ - 1) * (x - y) ^ 2 / 2 := by
  have heq : mixedPointMat x y = extCycleEquiv ![(x - y) / 2, (x + y) / 2, 1, x * y] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [heq, ephPairing_extCycleEquiv, ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Hyperbolic (`τ = 1`) self-pairing of `mixedPointMat x y` vanishes identically. -/
theorem ephPairing_one_mixedPointMat_self (x y : ℝ) :
    ephPairing 1 (mixedPointMat x y) (mixedPointMat x y) = 0 := by
  rw [ephPairing_one_self, det_mixedPointMat, mul_zero]

/-- `mixedPointMat x y` is `1`-isotropic for all `x, y : ℝ`. -/
theorem mixedPointMat_isTauIsotropic_one (x y : ℝ) : IsTauIsotropic 1 (mixedPointMat x y) := by
  rw [isTauIsotropic_iff]; exact ephPairing_one_mixedPointMat_self x y

/-- Elliptic (`τ = -1`) pairing of `M` with `mixedPointMat x y` equals
`-(M₀₀ x + M₀₁ - M₁₀ x y - M₁₁ y)`. -/
theorem ephPairing_neg_one_mixedPointMat (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    ephPairing (-1) M (mixedPointMat x y) = -(M 0 0 * x + M 0 1 - M 1 0 * x * y - M 1 1 * y) := by
  rw [ephPairing_neg_one, cyclePairing_def, Matrix.trace_fin_two]
  simp [mixedPointMat_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `M` is `(-1)`-orthogonal (`e`-orthogonal) to `mixedPointMat x y` if and only if
`M 0 0 * x + M 0 1 - M 1 0 * x * y - M 1 1 * y = 0`. -/
theorem isTauOrthogonal_neg_one_mixedPointMat_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    IsTauOrthogonal (-1) M (mixedPointMat x y) ↔
      M 0 0 * x + M 0 1 - M 1 0 * x * y - M 1 1 * y = 0 := by
  rw [isTauOrthogonal_iff, ephPairing_neg_one_mixedPointMat, neg_eq_zero]

/-- Reformulation of the `4 × 4` fixed-point homogeneous system as simultaneous `(-1)`-orthogonality
of `[[a, b], [c, d]]` to `mixedPointMat x_j y_j` (`j = 1, 2, 3`) and `mixedPointMat s s`. -/
theorem fixedPointSysMat_mulVec_eq_zero_iff_orthogonal (x₁ x₂ x₃ y₁ y₂ y₃ s a b c d : ℝ) :
    (fixedPointSysMat x₁ x₂ x₃ y₁ y₂ y₃ s).mulVec ![a, b, c, d] = 0 ↔
      let M := Matrix.of ![![a, b], ![c, d]]
      IsTauOrthogonal (-1) M (mixedPointMat x₁ y₁) ∧
      IsTauOrthogonal (-1) M (mixedPointMat x₂ y₂) ∧
      IsTauOrthogonal (-1) M (mixedPointMat x₃ y₃) ∧
      IsTauOrthogonal (-1) M (mixedPointMat s s) := by
  rw [fixedPointSysMat_mulVec_eq_zero_iff]
  simp only [isTauOrthogonal_neg_one_mixedPointMat_iff, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, sq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by linear_combination h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, by linear_combination h4⟩⟩

/-! ### 3. `H_τ`-Invariant Interval Families, Centralizer Forms, and `τ`-Isotropic Uniqueness -/

/-- Commutativity of multiplication in `subgroupHFull τ` for every `τ : ℝ`. -/
theorem subgroupHFull_mul_comm (τ : ℝ) {g h : SL(2, ℝ)}
    (hg : g ∈ subgroupHFull τ) (hh : h ∈ subgroupHFull τ) : g * h = h * g := by
  obtain ⟨hg00, hg01⟩ := mem_subgroupHFull_iff.mp hg
  obtain ⟨hh00, hh01⟩ := mem_subgroupHFull_iff.mp hh
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg00, hg01, hh00, hh01] <;> ring

/-- For `τ ∈ {-1, 0, 1}`, the connected subgroup `subgroupH τ` is contained in `subgroupHFull τ`. -/
theorem subgroupH_le_subgroupHFull {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ)) :
    subgroupH τ ≤ subgroupHFull τ := by
  rcases hτ with rfl | rfl | rfl
  · rw [subgroupH_neg_one, subgroupK_eq_subgroupHFull_neg_one]
  · rw [subgroupH_zero]; intro g hg
    exact (mem_subgroupNPrime_iff_mem_subgroupHFull_zero_pos.mp hg).1
  · rw [subgroupH_one]; intro g hg
    exact (mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos.mp hg).1

/-- Commutativity of multiplication in `subgroupH τ` for every `τ : ℝ`. -/
theorem subgroupH_mul_comm (τ : ℝ) {g h : SL(2, ℝ)}
    (hg : g ∈ subgroupH τ) (hh : h ∈ subgroupH τ) : g * h = h * g := by
  rw [← homH_range] at hg hh
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨b, rfl⟩ := hh
  rw [← map_mul, mul_comm a b, map_mul]

/-- Normalized generator `(1 / √(1 - τ t²)) • [[1, τ t], [t, 1]]` in `SL(2, ℝ)` defining the
interval family `I_{τ, t}` when `0 < 1 - τ * t ^ 2`. -/
noncomputable def iTauGen (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) : SL(2, ℝ) :=
  ⟨(1 / Real.sqrt (1 - τ * t ^ 2)) • Matrix.of ![![1, τ * t], ![t, 1]], by
    have hs : Real.sqrt (1 - τ * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (1 - τ * t ^ 2) * Real.sqrt (1 - τ * t ^ 2) = 1 - τ * t ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
    field_simp [hs]; linear_combination -hsq⟩

/-- Underlying `2 × 2` matrix of `iTauGen τ t hpos`. -/
theorem iTauGen_def (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) :
    (iTauGen τ t hpos : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt (1 - τ * t ^ 2)) • Matrix.of ![![1, τ * t], ![t, 1]] := by rfl

/-- Identification `iTauGen τ t hpos = hTauElem τ t hpos`. -/
theorem iTauGen_eq_hTauElem (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) :
    iTauGen τ t hpos = hTauElem τ t hpos := by
  apply Subtype.ext; rw [iTauGen_def, coe_hTauElem, one_div]

/-- `iTauGen τ t hpos` belongs to `subgroupHFull τ` for every `τ : ℝ`. -/
theorem iTauGen_mem_subgroupHFull (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) :
    iTauGen τ t hpos ∈ subgroupHFull τ := by
  rw [iTauGen_eq_hTauElem]; exact hTauElem_mem_subgroupHFull τ t hpos

/-- For `τ ∈ {-1, 0, 1}`, `iTauGen τ t hpos` belongs to the connected subgroup `subgroupH τ`. -/
theorem iTauGen_mem_subgroupH {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (hpos : 0 < 1 - τ * t ^ 2) : iTauGen τ t hpos ∈ subgroupH τ := by
  rw [iTauGen_eq_hTauElem]; exact hTauElem_mem_subgroupH hτ hpos

/-- Whenever `t ≠ 0`, `iTauGen τ t hpos` projects to a non-identity Möbius transformation in
`PSL(2, ℝ)`. -/
theorem iTauGen_psl_ne_one {τ t : ℝ} (ht : t ≠ 0) (hpos : 0 < 1 - τ * t ^ 2) :
    (iTauGen τ t hpos : PSL(2, ℝ)) ≠ 1 := by
  intro h1
  have hr : 1 / Real.sqrt (1 - τ * t ^ 2) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hmk : (iTauGen τ t hpos : PSL(2, ℝ)) = ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := by
    rwa [QuotientGroup.mk_one]
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with heq | heq
  · have h10 := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ) 1 0) heq.symm
    simp only [iTauGen_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
    exact mul_ne_zero hr ht h10
  · have h10 := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ) 1 0) heq.symm
    simp only [iTauGen_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
    exact mul_ne_zero hr ht (neg_eq_zero.mp h10)

/-- Fractional-linear action of `iTauGen τ t hpos` on `Projectivization.ofReal x` away from the pole
`t * x + 1 = 0`. -/
@[simp, grind =] theorem iTauGen_smul_ofReal {τ t x : ℝ} (hpos : 0 < 1 - τ * t ^ 2)
    (htx : t * x + 1 ≠ 0) :
    iTauGen τ t hpos • Projectivization.ofReal x =
      Projectivization.ofReal ((x + τ * t) / (t * x + 1)) := by
  set r := 1 / Real.sqrt (1 - τ * t ^ 2)
  have hr : r ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hden : (iTauGen τ t hpos) 1 0 * x + (iTauGen τ t hpos) 1 1 ≠ 0 := by
    change r * t * x + r * 1 ≠ 0
    rw [show r * t * x + r * 1 = r * (t * x + 1) by ring]
    exact mul_ne_zero hr htx
  rw [sl2_smul_ofReal_of_ne_zero _ hden, Projectivization.ofReal_inj]
  change (r * 1 * x + r * (τ * t)) / (r * t * x + r * 1) = (x + τ * t) / (t * x + 1)
  rw [show r * 1 * x + r * (τ * t) = r * (x + τ * t) by ring,
    show r * t * x + r * 1 = r * (t * x + 1) by ring, mul_div_mul_left _ _ hr]

/-- Projective interval family `I_{τ, t} = {(p, iTauGen τ t hpos • p) | p ∈ ℝP¹}` on
`ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)`. -/
noncomputable def projITauSet (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) :
    Set (ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :=
  {(p, iTauGen τ t hpos • p) | p : ℙ ℝ (Fin 2 → ℝ)}

/-- Definitional unfolding of `projITauSet`. -/
theorem projITauSet_def (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) :
    projITauSet τ t hpos = {(p, iTauGen τ t hpos • p) | p : ℙ ℝ (Fin 2 → ℝ)} := by rfl

/-- Membership characterization for `projITauSet τ t hpos`. -/
@[simp, grind =] theorem mem_projITauSet_iff {τ t : ℝ} (hpos : 0 < 1 - τ * t ^ 2)
    (pq : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    pq ∈ projITauSet τ t hpos ↔ pq.2 = iTauGen τ t hpos • pq.1 := by
  rw [projITauSet_def]
  exact ⟨fun ⟨p, hp⟩ ↦ by rw [← hp], fun h ↦ ⟨pq.1, Prod.ext rfl h.symm⟩⟩

/-- Affine interval family `I_{τ, t} = {(x, (x + τ t) / (t x + 1)) | t x + 1 ≠ 0}` on `ℝ × ℝ`. -/
noncomputable def affineITauSet (τ t : ℝ) : Set (ℝ × ℝ) :=
  {(x, (x + τ * t) / (t * x + 1)) | (x : ℝ) (_ : t * x + 1 ≠ 0)}

/-- Definitional unfolding of `affineITauSet`. -/
theorem affineITauSet_def (τ t : ℝ) :
    affineITauSet τ t = {(x, (x + τ * t) / (t * x + 1)) | (x : ℝ) (_ : t * x + 1 ≠ 0)} := by rfl

/-- Membership characterization for `affineITauSet τ t`. -/
@[simp, grind =] theorem mem_affineITauSet_iff {τ t : ℝ} (xy : ℝ × ℝ) :
    xy ∈ affineITauSet τ t ↔ t * xy.1 + 1 ≠ 0 ∧ xy.2 = (xy.1 + τ * t) / (t * xy.1 + 1) := by
  rw [affineITauSet_def]
  constructor
  · rintro ⟨x, htx, hxy⟩; rw [← hxy]; exact ⟨htx, rfl⟩
  · rintro ⟨htx, hxy⟩; exact ⟨xy.1, htx, Prod.ext rfl hxy.symm⟩

/-- `affineITauSet τ t` is the exact finite chart `(ofReal × ofReal)⁻¹' (projITauSet τ t hpos)`. -/
theorem ofReal_prod_mem_projITauSet_iff {τ t : ℝ} (hpos : 0 < 1 - τ * t ^ 2) (x y : ℝ) :
    (Projectivization.ofReal x, Projectivization.ofReal y) ∈ projITauSet τ t hpos ↔
      (x, y) ∈ affineITauSet τ t := by
  rw [mem_projITauSet_iff, mem_affineITauSet_iff]
  by_cases htx : t * x + 1 = 0
  · have hden : (iTauGen τ t hpos) 1 0 * x + (iTauGen τ t hpos) 1 1 = 0 := by
      change (1 / Real.sqrt (1 - τ * t ^ 2)) * t * x +
        (1 / Real.sqrt (1 - τ * t ^ 2)) * 1 = 0
      linear_combination (1 / Real.sqrt (1 - τ * t ^ 2)) * htx
    rw [sl2_smul_ofReal_of_eq_zero _ hden]
    exact ⟨fun h ↦ absurd h (Projectivization.ofReal_ne_infty y), fun ⟨hne, _⟩ ↦ absurd htx hne⟩
  · rw [iTauGen_smul_ofReal hpos htx, Projectivization.ofReal_inj]
    exact ⟨fun h ↦ ⟨htx, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- `subgroupHFull τ`-invariance of `projITauSet τ t hpos` under diagonal action
`(p, q) ↦ (h • p, h • q)`. -/
theorem projITauSet_invariant_subgroupHFull (τ t : ℝ) (hpos : 0 < 1 - τ * t ^ 2) :
    ∀ h ∈ subgroupHFull τ, ∀ pq ∈ projITauSet τ t hpos,
      (h • pq.1, h • pq.2) ∈ projITauSet τ t hpos := by
  intro h hh pq hpq
  rw [mem_projITauSet_iff] at hpq ⊢
  dsimp only
  rw [hpq, ← mul_smul, subgroupHFull_mul_comm τ hh (iTauGen_mem_subgroupHFull τ t hpos), mul_smul]

/-- For `τ ∈ {-1, 0, 1}`, `projITauSet τ t hpos` is preserved by the diagonal action of
`subgroupH τ`. -/
theorem projITauSet_invariant_subgroupH {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (hpos : 0 < 1 - τ * t ^ 2) :
    ∀ h ∈ subgroupH τ, ∀ pq ∈ projITauSet τ t hpos,
      (h • pq.1, h • pq.2) ∈ projITauSet τ t hpos :=
  fun h hh ↦ projITauSet_invariant_subgroupHFull τ t hpos h (subgroupH_le_subgroupHFull hτ hh)

/-- Pole-guarded `subgroupHFull τ`-invariance of `affineITauSet τ t`. -/
theorem affineITauSet_invariant_subgroupHFull (τ t : ℝ) {h : SL(2, ℝ)}
    (hh : h ∈ subgroupHFull τ) {x y : ℝ} (hxy : (x, y) ∈ affineITauSet τ t)
    (hx : h 1 0 * x + h 1 1 ≠ 0) (hy : h 1 0 * y + h 1 1 ≠ 0) :
    ((h 0 0 * x + h 0 1) / (h 1 0 * x + h 1 1),
      (h 0 0 * y + h 0 1) / (h 1 0 * y + h 1 1)) ∈ affineITauSet τ t := by
  obtain ⟨h00, h01⟩ := mem_subgroupHFull_iff.mp hh
  obtain ⟨htx, hy_eq⟩ := (mem_affineITauSet_iff (x, y)).mp hxy
  dsimp only at htx hy_eq
  subst hy_eq
  rw [mem_affineITauSet_iff]
  dsimp only
  rw [h00, h01]
  have hx' : x * h 1 0 + h 1 1 ≠ 0 := mul_comm (h 1 0) x ▸ hx
  have htx2 : x * t + 1 ≠ 0 := mul_comm t x ▸ htx
  have hden_rel : (t * ((h 1 1 * x + τ * h 1 0) / (h 1 0 * x + h 1 1)) + 1) *
      (h 1 0 * x + h 1 1) =
      (h 1 0 * ((x + τ * t) / (t * x + 1)) + h 1 1) * (t * x + 1) := by
    field_simp [hx, hx', htx, htx2]; ring
  have htx' : t * ((h 1 1 * x + τ * h 1 0) / (h 1 0 * x + h 1 1)) + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hden_rel
    exact mul_ne_zero hy htx hden_rel.symm
  refine ⟨htx', ?_⟩
  rw [div_eq_div_iff hy htx']
  field_simp [hx, hx', htx, htx2]; ring

/-- For `τ ∈ {-1, 0, 1}`, `affineITauSet τ t` is preserved under the fractional-linear action of
any `h ∈ subgroupH τ` away from the affine poles of `x` and `y`. -/
theorem affineITauSet_invariant_subgroupH {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    {h : SL(2, ℝ)} (hh : h ∈ subgroupH τ) {x y : ℝ} (hxy : (x, y) ∈ affineITauSet τ t)
    (hx : h 1 0 * x + h 1 1 ≠ 0) (hy : h 1 0 * y + h 1 1 ≠ 0) :
    ((h 0 0 * x + h 0 1) / (h 1 0 * x + h 1 1),
      (h 0 0 * y + h 0 1) / (h 1 0 * y + h 1 1)) ∈ affineITauSet τ t :=
  affineITauSet_invariant_subgroupHFull τ t (subgroupH_le_subgroupHFull hτ hh) hxy hx hy

/-- Any three distinct intervals in `affineITauSet τ t` (`0 < 1 - τ t²`) are automatically aligned
and recover `(iTauGen τ t hpos : PSL(2, ℝ)) ∈ pslSubgroupH τ` as their canonical map `φ_{XY}`. -/
theorem phiXY_eq_iTauGen_of_mem_affineITauSet {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (hpos : 0 < 1 - τ * t ^ 2) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (h₁ : (x₁, y₁) ∈ affineITauSet τ t) (h₂ : (x₂, y₂) ∈ affineITauSet τ t)
    (h₃ : (x₃, y₃) ∈ affineITauSet τ t)
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h31 : x₃ ≠ x₁) :
    ∃ hor : Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 ∧
      Projectivization.tripleOrient (Projectivization.ofReal x₁)
        (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃),
      phiXY (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
          (Projectivization.ofReal x₃) (Projectivization.ofReal y₁) (Projectivization.ofReal y₂)
          (Projectivization.ofReal y₃) hor = (iTauGen τ t hpos : PSL(2, ℝ)) ∧
        (iTauGen τ t hpos : PSL(2, ℝ)) ∈ pslSubgroupH τ := by
  have hs₁ : iTauGen τ t hpos • Projectivization.ofReal x₁ = Projectivization.ofReal y₁ :=
    ((mem_projITauSet_iff hpos _).mp ((ofReal_prod_mem_projITauSet_iff hpos x₁ y₁).mpr h₁)).symm
  have hs₂ : iTauGen τ t hpos • Projectivization.ofReal x₂ = Projectivization.ofReal y₂ :=
    ((mem_projITauSet_iff hpos _).mp ((ofReal_prod_mem_projITauSet_iff hpos x₂ y₂).mpr h₂)).symm
  have hs₃ : iTauGen τ t hpos • Projectivization.ofReal x₃ = Projectivization.ofReal y₃ :=
    ((mem_projITauSet_iff hpos _).mp ((ofReal_prod_mem_projITauSet_iff hpos x₃ y₃).mpr h₃)).symm
  have hp_ne : Projectivization.tripleOrient (Projectivization.ofReal x₁)
      (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) ≠ 0 := by
    rcases Projectivization.tripleOrient_eq_one_or_neg_one_iff.mpr
      ⟨Projectivization.ofReal_injective.ne h12,
       Projectivization.ofReal_injective.ne h23,
       Projectivization.ofReal_injective.ne h31⟩ with h | h <;> simp [h]
  have hp_eq : Projectivization.tripleOrient (Projectivization.ofReal x₁)
      (Projectivization.ofReal x₂) (Projectivization.ofReal x₃) =
      Projectivization.tripleOrient (Projectivization.ofReal y₁)
        (Projectivization.ofReal y₂) (Projectivization.ofReal y₃) := by
    rw [← hs₁, ← hs₂, ← hs₃,
      ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (iTauGen τ t hpos),
      ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (iTauGen τ t hpos),
      ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (iTauGen τ t hpos),
      Projectivization.tripleOrient_psl_smul]
  refine ⟨⟨hp_ne, hp_eq⟩, ((eq_phiXY_iff ⟨hp_ne, hp_eq⟩).mpr ?_).symm, by
    rw [pslSubgroupH_def]; exact Subgroup.mem_map_of_mem _ (iTauGen_mem_subgroupH hτ hpos)⟩
  simp only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  exact ⟨hs₁, hs₂, hs₃⟩

/-- Centralizer space of `2 × 2` real matrices invariant under conjugation by all elements of
`subgroupH τ`. -/
def hTauCentralizer (τ : ℝ) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {Q | ∀ h ∈ subgroupH τ,
    (h : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Q}

/-- Definitional unfolding of `hTauCentralizer`. -/
theorem hTauCentralizer_def (τ : ℝ) :
    hTauCentralizer τ =
      {Q | ∀ h ∈ subgroupH τ,
        (h : Matrix (Fin 2) (Fin 2) ℝ) * Q *
          ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Q} := by rfl

@[simp, grind =] theorem mem_hTauCentralizer_iff (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Q ∈ hTauCentralizer τ ↔
      ∀ h ∈ subgroupH τ,
        (h : Matrix (Fin 2) (Fin 2) ℝ) * Q *
          ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = Q := by exact Iff.rfl

/-- Characterization of `hTauCentralizer τ` in extended cycle coordinates as the common fixed
(`1`-eigenvector) subspace of `sl2RepMat h` for `h ∈ subgroupH τ`. -/
theorem sl2RepMat_mulVec_eq_self_iff_mem_hTauCentralizer (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ h ∈ subgroupH τ, (sl2RepMat h).mulVec (extCycleEquiv.symm Q) = extCycleEquiv.symm Q) ↔
      Q ∈ hTauCentralizer τ := by
  rw [mem_hTauCentralizer_iff]
  refine forall₂_congr fun h _ ↦ ?_
  rw [← extCycleEquiv.injective.eq_iff, extCycleEquiv_sl2RepMat_mulVec,
    extCycleEquiv.apply_symm_apply]

/-- For `τ ∈ {-1, 0, 1}`, a `2 × 2` real matrix `Q` is `subgroupH τ`-conjugation-invariant if and
only if `Q = [[a, τ b], [b, a]]` for some `a, b : ℝ`. -/
theorem mem_hTauCentralizer_iff_exists {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Q ∈ hTauCentralizer τ ↔ ∃ a b : ℝ, Q = Matrix.of ![![a, τ * b], ![b, a]] := by
  constructor
  · intro hQ
    have hcomm : ∀ h ∈ subgroupH τ,
        (h : Matrix (Fin 2) (Fin 2) ℝ) * Q = Q * (h : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro h hh
      have hconj := hQ h hh
      have hinv : ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          (h : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      calc (h : Matrix (Fin 2) (Fin 2) ℝ) * Q
          = (h : Matrix (Fin 2) (Fin 2) ℝ) * Q *
              (((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ)) := by
              rw [hinv, Matrix.mul_one]
        _ = ((h : Matrix (Fin 2) (Fin 2) ℝ) * Q *
              ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
              (h : Matrix (Fin 2) (Fin 2) ℝ) := by rw [← Matrix.mul_assoc]
        _ = Q * (h : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hconj]
    rcases hτ with rfl | rfl | rfl
    · have hk : matK (Real.pi / 2) ∈ subgroupH (-1) := by
        rw [subgroupH_neg_one, mem_subgroupK_iff]; exact ⟨Real.pi / 2, rfl⟩
      have hc := hcomm (matK (Real.pi / 2)) hk
      rw [coe_matK, Real.cos_pi_div_two, Real.sin_pi_div_two] at hc
      have h00 := congrFun (congrFun hc 0) 0
      have h01 := congrFun (congrFun hc 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01
      refine ⟨Q 0 0, Q 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · have hn : matNPrime 1 ∈ subgroupH 0 := by
        rw [subgroupH_zero, mem_subgroupNPrime_iff]; exact ⟨1, rfl⟩
      have hc := hcomm (matNPrime 1) hn
      rw [coe_matNPrime] at hc
      have h00 := congrFun (congrFun hc 0) 0
      have h10 := congrFun (congrFun hc 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h10
      refine ⟨Q 0 0, Q 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · have ha : matAPrime 1 ∈ subgroupH 1 := by
        rw [subgroupH_one, mem_subgroupAPrime_iff]; exact ⟨1, rfl⟩
      have hc := hcomm (matAPrime 1) ha
      rw [coe_matAPrime] at hc
      have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
      have h00 := congrFun (congrFun hc 0) 0
      have h01 := congrFun (congrFun hc 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01
      have hoff : Real.sinh 1 * (Q 1 0 - Q 0 1) = 0 := by linear_combination h00
      have hdiag : Real.sinh 1 * (Q 1 1 - Q 0 0) = 0 := by linear_combination h01
      have hQ01 : Q 0 1 = Q 1 0 := by linarith [(mul_eq_zero.mp hoff).resolve_left hs]
      have hQ11 : Q 1 1 = Q 0 0 := by linarith [(mul_eq_zero.mp hdiag).resolve_left hs]
      refine ⟨Q 0 0, Q 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hQ01, hQ11]
  · rintro ⟨a, b, rfl⟩ h hh
    obtain ⟨hh00, hh01⟩ := mem_subgroupHFull_iff.mp (subgroupH_le_subgroupHFull hτ hh)
    have hcomm : (h : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![a, τ * b], ![b, a]] =
        Matrix.of ![![a, τ * b], ![b, a]] * (h : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hh00, hh01] <;> ring
    have hinv : (h : Matrix (Fin 2) (Fin 2) ℝ) *
        ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hcomm, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Set-level equality `hTauCentralizer τ = {[[a, τ b], [b, a]] | a b : ℝ}` for `τ ∈ {-1, 0, 1}`. -/
theorem hTauCentralizer_eq {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ)) :
    hTauCentralizer τ = {Matrix.of ![![a, τ * b], ![b, a]] | (a : ℝ) (b : ℝ)} := by
  ext Q; rw [mem_hTauCentralizer_iff_exists hτ]; simp [eq_comm]

/-- EPH self-pairing of a centralizer matrix `[[a, τ b], [b, a]]` equals `2 * τ * (a² - b²)`. -/
@[simp, grind =] theorem ephPairing_centralizerMat_self (τ a b : ℝ) :
    ephPairing τ (Matrix.of ![![a, τ * b], ![b, a]]) (Matrix.of ![![a, τ * b], ![b, a]]) =
      2 * τ * (a ^ 2 - b ^ 2) := by
  have heq : Matrix.of ![![a, τ * b], ![b, a]] = extCycleEquiv ![a, 0, b, -(τ * b)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq, ephPairing_extCycleEquiv, ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- For `τ ∈ {-1, 0, 1}`, the basepoint `iotaMat τ = [[1, τ], [1, 1]]` belongs to
`hTauCentralizer τ` and is `τ`-isotropic. -/
theorem iotaMat_mem_hTauCentralizer {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ)) :
    iotaMat τ ∈ hTauCentralizer τ ∧ IsTauIsotropic τ (iotaMat τ) :=
  ⟨fun _ hh ↦ conj_iotaMat_of_mem_subgroupHFull (subgroupH_le_subgroupHFull hτ hh),
    iotaMat_isTauIsotropic τ⟩

/-- Parabolic (`τ = 0`) counterexample: `[[2, 0], [1, 2]]` lies in `hTauCentralizer 0` and is
`0`-isotropic, yet is not a scalar multiple of `iotaMat 0 = [[1, 0], [1, 1]]`. -/
theorem hTauCentralizer_zero_isotropic_counterexample :
    Matrix.of ![![(2 : ℝ), 0], ![1, 2]] ∈ hTauCentralizer 0 ∧
      IsTauIsotropic 0 (Matrix.of ![![(2 : ℝ), 0], ![1, 2]]) ∧
      ¬ ∃ c : ℝ, Matrix.of ![![(2 : ℝ), 0], ![1, 2]] = c • iotaMat 0 := by
  refine ⟨(mem_hTauCentralizer_iff_exists (by simp) _).mpr ⟨2, 1, by simp⟩, ?_, ?_⟩
  · rw [isTauIsotropic_iff]
    simpa using ephPairing_centralizerMat_self 0 2 1
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h10 := congrFun (congrFun hc 1) 0
    simp [iotaMat_def] at h00 h10
    linarith

/-- Elliptic/hyperbolic (`τ ∈ {-1, 1}`) counterexample: `[[-1, τ], [1, -1]]` lies in
`hTauCentralizer τ` and is `τ`-isotropic, yet is not a scalar multiple of `iotaMat τ`. -/
theorem hTauCentralizer_sign_isotropic_counterexample {τ : ℝ} (hτ : τ ∈ ({-1, 1} : Set ℝ)) :
    Matrix.of ![![(-1 : ℝ), τ], ![1, -1]] ∈ hTauCentralizer τ ∧
      IsTauIsotropic τ (Matrix.of ![![(-1 : ℝ), τ], ![1, -1]]) ∧
      ¬ ∃ c : ℝ, Matrix.of ![![(-1 : ℝ), τ], ![1, -1]] = c • iotaMat τ := by
  have hτ3 : τ ∈ ({-1, 0, 1} : Set ℝ) := by rcases hτ with rfl | rfl <;> simp
  refine ⟨(mem_hTauCentralizer_iff_exists hτ3 _).mpr ⟨-1, 1, by simp⟩, ?_, ?_⟩
  · rw [isTauIsotropic_iff]
    have hp := ephPairing_centralizerMat_self τ (-1) 1
    norm_num at hp; simpa using hp
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h10 := congrFun (congrFun hc 1) 0
    simp [iotaMat_def] at h00 h10
    linarith

/-- Complete two-line classification for `τ ∈ {-1, 1}`: `Q` is `H_τ`-invariant and `τ`-isotropic if
and only if `Q` is a scalar multiple of `iotaMat τ = [[1, τ], [1, 1]]` or of `[[-1, τ], [1, -1]]`.
-/
theorem mem_hTauCentralizer_and_isTauIsotropic_iff {τ : ℝ} (hτ : τ ∈ ({-1, 1} : Set ℝ))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (Q ∈ hTauCentralizer τ ∧ IsTauIsotropic τ Q) ↔
      (∃ c : ℝ, Q = c • iotaMat τ) ∨ (∃ c : ℝ, Q = c • Matrix.of ![![-1, τ], ![1, -1]]) := by
  have hτ3 : τ ∈ ({-1, 0, 1} : Set ℝ) := by rcases hτ with rfl | rfl <;> simp
  have hτ_ne : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  rw [mem_hTauCentralizer_iff_exists hτ3, isTauIsotropic_iff]
  constructor
  · rintro ⟨⟨a, b, rfl⟩, hiso⟩
    rw [ephPairing_centralizerMat_self] at hiso
    have hab : a ^ 2 - b ^ 2 = 0 :=
      (mul_eq_zero.mp hiso).resolve_left (mul_ne_zero two_ne_zero hτ_ne)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hab) with rfl | rfl
    · left; refine ⟨a, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [iotaMat_def, mul_comm]
    · right; refine ⟨b, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨⟨c, c, ?_⟩, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [iotaMat_def, mul_comm]
      · rw [ephPairing_smul_left, ephPairing_smul_right,
          (isTauIsotropic_iff τ (iotaMat τ)).mp (iotaMat_isTauIsotropic τ), mul_zero, mul_zero]
    · have hmat : c • Matrix.of ![![-1, τ], ![1, -1]] = Matrix.of ![![-c, τ * c], ![c, -c]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
      rw [hmat]
      exact ⟨⟨-c, c, rfl⟩, by rw [ephPairing_centralizerMat_self]; ring⟩

/-- Sharp upper-half-plane uniqueness for `τ ∈ {-1, 1}`: if `Q ∈ hTauCentralizer τ` is
`τ`-isotropic and satisfies the upper-half-plane sign condition `0 ≤ Q 0 0 * Q 1 0`, then
`Q = (Q 1 0) • iotaMat τ` (and if `Q ≠ 0`, then `Q 1 0 ≠ 0`). -/
theorem eq_smul_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic {τ : ℝ}
    (hτ : τ ∈ ({-1, 1} : Set ℝ)) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ hTauCentralizer τ) (hiso : IsTauIsotropic τ Q) (hsign : 0 ≤ Q 0 0 * Q 1 0) :
    Q = (Q 1 0) • iotaMat τ ∧ (Q ≠ 0 → Q 1 0 ≠ 0) := by
  have heq : Q = (Q 1 0) • iotaMat τ := by
    rcases (mem_hTauCentralizer_and_isTauIsotropic_iff hτ Q).mp ⟨hQ, hiso⟩ with
      ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp [iotaMat_def]
    · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_neg, mul_one] at hsign ⊢
      have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      subst hc0; simp
  refine ⟨heq, fun hne h10 ↦ hne ?_⟩
  rw [heq, h10, zero_smul]

/-- Normalized uniqueness for `τ ∈ {-1, 1}`: if `Q ∈ hTauCentralizer τ` is `τ`-isotropic with
`0 ≤ Q 0 0` and `Q 1 0 = 1`, then `Q = iotaMat τ`. -/
theorem eq_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic {τ : ℝ}
    (hτ : τ ∈ ({-1, 1} : Set ℝ)) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ hTauCentralizer τ) (hiso : IsTauIsotropic τ Q)
    (h00 : 0 ≤ Q 0 0) (h10 : Q 1 0 = 1) :
    Q = iotaMat τ := by
  have h := (eq_smul_iotaMat_of_mem_hTauCentralizer_of_isTauIsotropic hτ hQ hiso
    (by rw [h10, mul_one]; exact h00)).1
  rwa [h10, one_smul] at h

end Papers.arxiv_1507_02257
