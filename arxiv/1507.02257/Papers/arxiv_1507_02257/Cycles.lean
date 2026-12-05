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

public import PaperLib.LinearAlgebra.Projectivization.RealLineTopology

/-!
# Cycles, Projective Null Loci, and Symmetric Cycle Variants

This module formalizes the $2 \times 2$ matrix calculus of cycles on the real projective line
$\mathbb{R}\mathrm{P}^1$, symplectic and transpose row-column intertwiners, projective null loci of
bilinear forms, the $\mathrm{SL}(2, \mathbb{R})$-invariant trace pairing on cycles, and the
symmetric congruence variant from Vladimir V. Kisil, "Poincaré Extension of Möbius Transformations"
(`arXiv:1507.02257`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1507.02257».iVec`, `Papers.«arxiv-1507.02257».iMat`,
  `Papers.«arxiv-1507.02257».colMat`, `Papers.«arxiv-1507.02257».homogColMat`,
  `Papers.«arxiv-1507.02257».cycleMat`, `Papers.«arxiv-1507.02257».homogCycleMat`,
  `Papers.«arxiv-1507.02257».cycleGL`: symplectic intertwiners, cycle matrices $C_{xy}$,
  projective involutions swapping $(x, y)$ with $\mathbb{R}\mathrm{P}^1 \setminus [x, y]$,
  zero-trace non-positive-determinant factorization, and $\mathrm{SL}(2, \mathbb{R})$ similarity
  covariance.
* `Papers.«arxiv-1507.02257».matBilin`, `Papers.«arxiv-1507.02257».projBilinPairNull`,
  `Papers.«arxiv-1507.02257».projBilinNull`, `Papers.«arxiv-1507.02257».cyclePairing`: matrix
  bilinear forms, projective null loci, trace inner-product evaluation on cycles, quadratic null
  characterization $\{x, y\}$, and $\mathrm{SL}(2, \mathbb{R})$-invariant cycle pairing.
* `Papers.«arxiv-1507.02257».tMat`, `Papers.«arxiv-1507.02257».symmCycleMat`,
  `Papers.«arxiv-1507.02257».homogSymmCycleMat`: transpose column-intertwiner $\mathrm{t}$,
  symmetric cycle matrices $C^t_{xy} = \frac{1}{2} M_{xy} \mathrm{t}(M_{xy})$, and
  $\mathrm{SL}(2, \mathbb{R})$ congruence covariance.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 3, Eqs. (5)–(12), Lemma 2 (Eq. (13)), Corollary 3, and Corollary 4:
  `sl2_smul_ofReal_of_ne_zero`, `sl2_smul_ofReal_of_eq_zero`, `iVec`, `iVec_mulVec_sl2`, `iMat`,
  `iMat_sl2_mul`, `colMat`, `cycleMat`, `homogCycleMat`, `cycleGL`, `cycle_inversion_sub_midpoint`,
  `cycleGL_interval_swap_iff`, `eq_smul_cycleMat_of_trace_eq_zero_of_det_nonpos`,
  `sl2_conj_homogCycleMat`, `sl2_conj_cycleMat`, `matBilin`, `projBilinPairNull`, `projBilinNull`,
  `matBilin_cycleMat_eq_trace_mul`, `trace_cycleMat_mul`, `setOf_matBilin_cycleMat_eq_zero`,
  `setOf_projBilinNull_cycleMat`, `cyclePairing`, `cyclePairing_sl2_conj`.
* Section 8, symmetric cycle variant: `tMat`, `tMat_mul`, `symmCycleMat`,
  `half_smul_colMat_mul_tMat`, `homogSymmCycleMat`, `sl2_congr_homogSymmCycleMat`,
  `sl2_congr_symmCycleMat`.

## Formalization notes

* Section 3 (lines 888–895 of `poincare-extension.tex` in `arXiv:1507.02257`): under
  $\langle C_{xy}, C_{x'y'}\rangle = -\mathrm{tr}(C_{xy} C_{x'y'})$, one has
  $\mathrm{tr}(C_{xy}^2) = -2\det(C_{xy}) = (x - y)^2/2 \ge 0$, so
  $\langle C_{xy}, C_{xy}\rangle = +2\det(C_{xy}) = -(x - y)^2/2 \le 0$ rather than
  $-2\det(C_{xy}) = (x - y)^2/2 \ge 0$ (`cyclePairing_cycleMat_self_eq_two_mul_det`,
  `cyclePairing_cycleMat_self`, `trace_cycleMat_mul_self`, and counterexample
  `cyclePairing_cycleMat_neg_one_one_neg`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Möbius Transformations, Symplectic Intertwiners, and Cycles -/

/-- Explicit linear left action of `g : SL(2, ℝ)` on column vectors in `Fin 2 → ℝ`. -/
theorem sl2_mulVec_apply (g : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v =
      ![g 0 0 * v 0 + g 0 1 * v 1, g 1 0 * v 0 + g 1 1 * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Homogeneous coordinates `[x₁ : x₂]` equal `Projectivization.ofReal (x₁ / x₂)` when `x₂ ≠ 0`. -/
theorem mk_eq_ofReal_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) (h1 : v 1 ≠ 0) :
    Projectivization.mk ℝ v hv = Projectivization.ofReal (v 0 / v 1) := by
  rw [Projectivization.ofReal_def, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  simp only [Projectivization.detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [h1]; ring

/-- Homogeneous coordinates `[x₁ : 0]` equal `Projectivization.infty`. -/
theorem mk_eq_infty_of_eq_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) (h1 : v 1 = 0) :
    Projectivization.mk ℝ v hv = Projectivization.infty := by
  rw [Projectivization.infty_def, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  simp [Projectivization.detFinTwo_def, h1]

/-- Projective Möbius action of `A : GL (Fin 2) ℝ` on `Projectivization.ofReal x` when
`A 1 0 * x + A 1 1 ≠ 0`. -/
theorem gl_smul_ofReal_of_ne_zero (A : GL (Fin 2) ℝ) {x : ℝ}
    (hden : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0) :
    A • Projectivization.ofReal x =
      Projectivization.ofReal
        (((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
          ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)) := by
  rw [Projectivization.ofReal_def, Projectivization.smul_mk]
  have hw (i : Fin 2) : (A • ![x, (1 : ℝ)]) i =
      (A : Matrix (Fin 2) (Fin 2) ℝ) i 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) i 1 := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1]) i = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [mk_eq_ofReal_of_ne_zero _ (hw 1 ▸ hden), hw 0, hw 1]

/-- Projective Möbius action of `A : GL (Fin 2) ℝ` on `Projectivization.ofReal x` when
`A 1 0 * x + A 1 1 = 0`. -/
theorem gl_smul_ofReal_of_eq_zero (A : GL (Fin 2) ℝ) {x : ℝ}
    (hden : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0) :
    A • Projectivization.ofReal x = Projectivization.infty := by
  rw [Projectivization.ofReal_def, Projectivization.smul_mk]
  exact mk_eq_infty_of_eq_zero _ (by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1]) 1 = 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hden)

/-- Projective Möbius action of `A : GL (Fin 2) ℝ` on `Projectivization.infty` when `A 1 0 ≠ 0`. -/
theorem gl_smul_infty_of_ne_zero (A : GL (Fin 2) ℝ)
    (h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    A • Projectivization.infty =
      Projectivization.ofReal
        ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  rw [Projectivization.infty_def, Projectivization.smul_mk]
  have hw (i : Fin 2) : (A • ![(1 : ℝ), 0]) i = (A : Matrix (Fin 2) (Fin 2) ℝ) i 0 := by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]) i = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [mk_eq_ofReal_of_ne_zero _ (hw 1 ▸ h10), hw 0, hw 1]

/-- Projective Möbius action of `A : GL (Fin 2) ℝ` on `Projectivization.infty` when `A 1 0 = 0`. -/
theorem gl_smul_infty_of_eq_zero (A : GL (Fin 2) ℝ)
    (h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    A • Projectivization.infty = Projectivization.infty := by
  rw [Projectivization.infty_def, Projectivization.smul_mk]
  exact mk_eq_infty_of_eq_zero _ (by
    change ((A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0]) 1 = 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h10)

/-- Fractional-linear Möbius action of `g : SL(2, ℝ)` on `Projectivization.ofReal x` when
`g 1 0 * x + g 1 1 ≠ 0`. -/
theorem sl2_smul_ofReal_of_ne_zero (g : SL(2, ℝ)) {x : ℝ} (hden : g 1 0 * x + g 1 1 ≠ 0) :
    g • Projectivization.ofReal x =
      Projectivization.ofReal ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) :=
  gl_smul_ofReal_of_ne_zero (Matrix.SpecialLinearGroup.toGL g) hden

/-- Projective Möbius action of `g : SL(2, ℝ)` sending a pole `Projectivization.ofReal x` with
`g 1 0 * x + g 1 1 = 0` to `Projectivization.infty`. -/
theorem sl2_smul_ofReal_of_eq_zero (g : SL(2, ℝ)) {x : ℝ} (hden : g 1 0 * x + g 1 1 = 0) :
    g • Projectivization.ofReal x = Projectivization.infty :=
  gl_smul_ofReal_of_eq_zero (Matrix.SpecialLinearGroup.toGL g) hden

/-- Projective Möbius action of `g : SL(2, ℝ)` on `Projectivization.infty` when `g 1 0 ≠ 0`. -/
theorem sl2_smul_infty_of_ne_zero (g : SL(2, ℝ)) (h10 : g 1 0 ≠ 0) :
    g • Projectivization.infty = Projectivization.ofReal (g 0 0 / g 1 0) :=
  gl_smul_infty_of_ne_zero (Matrix.SpecialLinearGroup.toGL g) h10

/-- Projective Möbius action of `g : SL(2, ℝ)` fixing `Projectivization.infty` when `g 1 0 = 0`. -/
theorem sl2_smul_infty_of_eq_zero (g : SL(2, ℝ)) (h10 : g 1 0 = 0) :
    g • Projectivization.infty = Projectivization.infty :=
  gl_smul_infty_of_eq_zero (Matrix.SpecialLinearGroup.toGL g) h10

/-- Symplectic vector map `(x₁, x₂) ↦ (x₂, -x₁)` intertwining left multiplication by `g ∈ SL(2, ℝ)`
with right multiplication by `g⁻¹`. -/
def iVec (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 1, -v 0]
theorem iVec_def (v : Fin 2 → ℝ) : iVec v = ![v 1, -v 0] := rfl
@[simp, grind =] theorem iVec_apply_zero (v : Fin 2 → ℝ) : iVec v 0 = v 1 := rfl
@[simp, grind =] theorem iVec_apply_one (v : Fin 2 → ℝ) : iVec v 1 = -v 0 := rfl
@[simp, grind =] theorem iVec_smul (c : ℝ) (v : Fin 2 → ℝ) : iVec (c • v) = c • iVec v := by
  ext i; fin_cases i <;> simp [iVec, mul_neg]
@[simp, grind =] theorem iVec_add (u v : Fin 2 → ℝ) : iVec (u + v) = iVec u + iVec v := by
  ext i; fin_cases i <;> simp [iVec]; ring
@[simp, grind =] theorem iVec_zero : iVec 0 = 0 := by ext i; fin_cases i <;> simp [iVec]
@[simp, grind =] theorem iVec_iVec (v : Fin 2 → ℝ) : iVec (iVec v) = -v := by
  ext i; fin_cases i <;> simp [iVec]

/-- Every vector in `Fin 2 → ℝ` is orthogonal to its symplectic image `iVec v`. -/
theorem dotProduct_iVec_self (v : Fin 2 → ℝ) : dotProduct (iVec v) v = 0 := by
  simp [dotProduct, Fin.sum_univ_two]; ring
theorem dotProduct_self_iVec (v : Fin 2 → ℝ) : dotProduct v (iVec v) = 0 := by
  rw [dotProduct_comm, dotProduct_iVec_self]

/-- `iVec` intertwines left multiplication by any `2 × 2` matrix `A` with right multiplication by
`A.adjugate`. -/
theorem iVec_mulVec_adjugate (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    iVec (A.mulVec v) = Matrix.vecMul (iVec v) A.adjugate := by
  ext i; fin_cases i <;>
    simp [iVec, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two] <;> ring

/-- `iVec` intertwines left matrix multiplication by `g : SL(2, ℝ)` with right matrix
multiplication by `g⁻¹`. -/
theorem iVec_mulVec_sl2 (g : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    iVec ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) =
      Matrix.vecMul (iVec v) ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; exact iVec_mulVec_adjugate _ _

/-- Symplectic matrix map sending `[[x₁, y₁], [x₂, y₂]]` to `[[y₂, -y₁], [x₂, -x₁]]`. -/
def iMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![M 1 1, -M 0 1], ![M 1 0, -M 0 0]]
theorem iMat_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat M = Matrix.of ![![M 1 1, -M 0 1], ![M 1 0, -M 0 0]] := rfl
@[simp, grind =] theorem iMat_apply_zero_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat M 0 0 = M 1 1 := rfl
@[simp, grind =] theorem iMat_apply_zero_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat M 0 1 = -M 0 1 := rfl
@[simp, grind =] theorem iMat_apply_one_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat M 1 0 = M 1 0 := rfl
@[simp, grind =] theorem iMat_apply_one_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat M 1 1 = -M 0 0 := rfl
@[simp, grind =] theorem iMat_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat (c • M) = c • iMat M := by ext i j; fin_cases i <;> fin_cases j <;> simp [iMat, mul_neg]

/-- `iMat` intertwines left matrix multiplication by `A` with right multiplication by
`A.adjugate`. -/
theorem iMat_mul_adjugate (A M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat (A * M) = iMat M * A.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [iMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring

/-- `iMat` intertwines left matrix multiplication by `g : SL(2, ℝ)` with right multiplication by
`g⁻¹`. -/
theorem iMat_sl2_mul (g : SL(2, ℝ)) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    iMat ((g : Matrix (Fin 2) (Fin 2) ℝ) * M) =
      iMat M * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; exact iMat_mul_adjugate _ _

/-- Affine column matrix `M_{xy} = [[x, y], [1, 1]]` assembled from `[x : 1]` and `[y : 1]`. -/
def colMat (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![x, y], ![1, 1]]
theorem colMat_def (x y : ℝ) : colMat x y = Matrix.of ![![x, y], ![1, 1]] := rfl
@[simp, grind =] theorem colMat_apply_zero_zero (x y : ℝ) : colMat x y 0 0 = x := rfl
@[simp, grind =] theorem colMat_apply_zero_one (x y : ℝ) : colMat x y 0 1 = y := rfl
@[simp, grind =] theorem colMat_apply_one_zero (x y : ℝ) : colMat x y 1 0 = 1 := rfl
@[simp, grind =] theorem colMat_apply_one_one (x y : ℝ) : colMat x y 1 1 = 1 := rfl

/-- Homogeneous column matrix `[[u₀, v₀], [u₁, v₁]]` with columns `u, v : Fin 2 → ℝ`. -/
def homogColMat (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![u 0, v 0], ![u 1, v 1]]
theorem homogColMat_def (u v : Fin 2 → ℝ) :
    homogColMat u v = Matrix.of ![![u 0, v 0], ![u 1, v 1]] := rfl
@[simp, grind =] theorem homogColMat_apply_zero_zero (u v : Fin 2 → ℝ) :
    homogColMat u v 0 0 = u 0 := rfl
@[simp, grind =] theorem homogColMat_apply_zero_one (u v : Fin 2 → ℝ) :
    homogColMat u v 0 1 = v 0 := rfl
@[simp, grind =] theorem homogColMat_apply_one_zero (u v : Fin 2 → ℝ) :
    homogColMat u v 1 0 = u 1 := rfl
@[simp, grind =] theorem homogColMat_apply_one_one (u v : Fin 2 → ℝ) :
    homogColMat u v 1 1 = v 1 := rfl
@[simp, grind =] theorem homogColMat_affine (x y : ℝ) :
    homogColMat ![x, 1] ![y, 1] = colMat x y := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Left matrix multiplication acts columnwise on `homogColMat`. -/
theorem mul_homogColMat (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    A * homogColMat u v = homogColMat (A.mulVec u) (A.mulVec v) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [homogColMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The cycle matrix `C_{xy} = [[(x + y) / 2, -x y], [1, -(x + y) / 2]]` associated to a pair of
real roots `x, y : ℝ`. -/
noncomputable def cycleMat (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(x + y) / 2, -(x * y)], ![1, -((x + y) / 2)]]
theorem cycleMat_def (x y : ℝ) :
    cycleMat x y = Matrix.of ![![(x + y) / 2, -(x * y)], ![1, -((x + y) / 2)]] := rfl
@[simp, grind =] theorem cycleMat_apply_zero_zero (x y : ℝ) : cycleMat x y 0 0 = (x + y) / 2 := rfl
@[simp, grind =] theorem cycleMat_apply_zero_one (x y : ℝ) : cycleMat x y 0 1 = -(x * y) := rfl
@[simp, grind =] theorem cycleMat_apply_one_zero (x y : ℝ) : cycleMat x y 1 0 = 1 := rfl
@[simp, grind =] theorem cycleMat_apply_one_one (x y : ℝ) :
    cycleMat x y 1 1 = -((x + y) / 2) := rfl

/-- Homogeneous cycle matrix `(1 / 2) • homogColMat u v * iMat (homogColMat u v)` on `Fin 2 → ℝ`. -/
noncomputable def homogCycleMat (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2⁻¹ : ℝ) • (homogColMat u v * iMat (homogColMat u v))
theorem homogCycleMat_def (u v : Fin 2 → ℝ) :
    homogCycleMat u v = (2⁻¹ : ℝ) • (homogColMat u v * iMat (homogColMat u v)) := rfl
@[simp, grind =] theorem homogCycleMat_apply_zero_zero (u v : Fin 2 → ℝ) :
    homogCycleMat u v 0 0 = (u 0 * v 1 + v 0 * u 1) / 2 := by
  simp [homogCycleMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp, grind =] theorem homogCycleMat_apply_zero_one (u v : Fin 2 → ℝ) :
    homogCycleMat u v 0 1 = -(u 0 * v 0) := by
  simp [homogCycleMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp, grind =] theorem homogCycleMat_apply_one_zero (u v : Fin 2 → ℝ) :
    homogCycleMat u v 1 0 = u 1 * v 1 := by
  simp [homogCycleMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp, grind =] theorem homogCycleMat_apply_one_one (u v : Fin 2 → ℝ) :
    homogCycleMat u v 1 1 = -((u 0 * v 1 + v 0 * u 1) / 2) := by
  simp [homogCycleMat, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Factorization `(1 / 2) • (colMat x y * iMat (colMat x y)) = cycleMat x y`. -/
theorem half_smul_colMat_mul_iMat (x y : ℝ) :
    (2⁻¹ : ℝ) • (colMat x y * iMat (colMat x y)) = cycleMat x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colMat, iMat, cycleMat] <;> ring

/-- Symmetry of `cycleMat x y` in its two endpoints. -/
theorem cycleMat_comm (x y : ℝ) : cycleMat y x = cycleMat x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycleMat, add_comm, mul_comm]

/-- Symmetry of `homogCycleMat u v` in its two homogeneous arguments. -/
theorem homogCycleMat_comm (u v : Fin 2 → ℝ) : homogCycleMat v u = homogCycleMat u v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Specialization of `homogCycleMat` to affine columns `![x, 1]` and `![y, 1]`. -/
@[simp, grind =] theorem homogCycleMat_affine (x y : ℝ) :
    homogCycleMat ![x, 1] ![y, 1] = cycleMat x y := by
  rw [homogCycleMat_def, homogColMat_affine]; exact half_smul_colMat_mul_iMat x y

/-- Left scalar homogeneity of `homogCycleMat`. -/
@[simp, grind =] theorem homogCycleMat_smul_left (a : ℝ) (u v : Fin 2 → ℝ) :
    homogCycleMat (a • u) v = a • homogCycleMat u v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Right scalar homogeneity of `homogCycleMat`. -/
@[simp, grind =] theorem homogCycleMat_smul_right (b : ℝ) (u v : Fin 2 → ℝ) :
    homogCycleMat u (b • v) = b • homogCycleMat u v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Joint bilinear scaling `homogCycleMat (a • u) (b • v) = (a * b) • homogCycleMat u v`. -/
theorem homogCycleMat_smul_smul (a b : ℝ) (u v : Fin 2 → ℝ) :
    homogCycleMat (a • u) (b • v) = (a * b) • homogCycleMat u v := by
  rw [homogCycleMat_smul_left, homogCycleMat_smul_right, smul_smul]

/-- Explicit scaling identity `(1 / 2) • ([[a x, b y], [a, b]] * [[b, -b y], [a, -a x]]) =
(a * b) • cycleMat x y`. -/
theorem half_smul_scaled_colMat_mul_iMat (a b x y : ℝ) :
    (2⁻¹ : ℝ) •
      (Matrix.of ![![a * x, b * y], ![a, b]] *
        Matrix.of ![![b, -(b * y)], ![a, -(a * x)]]) = (a * b) • cycleMat x y := by
  have hcol : homogColMat (a • ![x, 1]) (b • ![y, 1]) = Matrix.of ![![a * x, b * y], ![a, b]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [homogColMat]
  have himat : iMat (homogColMat (a • ![x, 1]) (b • ![y, 1])) =
      Matrix.of ![![b, -(b * y)], ![a, -(a * x)]] := by
    rw [hcol]; ext i j; fin_cases i <;> fin_cases j <;> simp [iMat]
  rw [← hcol, ← himat, ← homogCycleMat_def, homogCycleMat_smul_smul, homogCycleMat_affine]

/-- Determinant formula `det C_{xy} = -(x - y)² / 4`. -/
@[simp, grind =] theorem det_cycleMat (x y : ℝ) : (cycleMat x y).det = -(x - y) ^ 2 / 4 := by
  rw [Matrix.det_fin_two]; simp [cycleMat]; ring

/-- `det C_{xy} = 0` if and only if `x = y`. -/
theorem det_cycleMat_eq_zero_iff {x y : ℝ} : (cycleMat x y).det = 0 ↔ x = y := by
  rw [det_cycleMat]
  exact ⟨fun h ↦ sub_eq_zero.mp (by nlinarith [sq_nonneg (x - y)]), fun h ↦ by simp [h]⟩

/-- Non-positivity of `det C_{xy}` for all `x, y : ℝ`. -/
theorem det_cycleMat_nonpos (x y : ℝ) : (cycleMat x y).det ≤ 0 := by
  rw [det_cycleMat]; nlinarith [sq_nonneg (x - y)]

/-- Strict negativity of `det C_{xy}` when `x ≠ y`. -/
theorem det_cycleMat_neg {x y : ℝ} (hxy : x ≠ y) : (cycleMat x y).det < 0 :=
  lt_of_le_of_ne (det_cycleMat_nonpos x y) (mt det_cycleMat_eq_zero_iff.mp hxy)

/-- Every cycle matrix `cycleMat x y` has trace zero. -/
@[simp, grind =] theorem trace_cycleMat (x y : ℝ) : (cycleMat x y).trace = 0 := by
  simp [Matrix.trace_fin_two, cycleMat]

/-- Every homogeneous cycle matrix `homogCycleMat u v` has trace zero. -/
@[simp, grind =] theorem trace_homogCycleMat (u v : Fin 2 → ℝ) :
    (homogCycleMat u v).trace = 0 := by simp [Matrix.trace_fin_two]

/-- Determinant of `homogCycleMat u v` in terms of `Projectivization.detFinTwo u v`. -/
theorem det_homogCycleMat (u v : Fin 2 → ℝ) :
    (homogCycleMat u v).det = -(Projectivization.detFinTwo u v) ^ 2 / 4 := by
  rw [Matrix.det_fin_two, Projectivization.detFinTwo_def]
  simp only [homogCycleMat_apply_zero_zero, homogCycleMat_apply_zero_one,
    homogCycleMat_apply_one_zero, homogCycleMat_apply_one_one]; ring

/-- Square of `cycleMat x y` as a scalar matrix `((x - y)² / 4) • 1`. -/
theorem cycleMat_mul_self (x y : ℝ) :
    cycleMat x y * cycleMat x y = ((x - y) ^ 2 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cycleMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `[x, 1]` is an eigenvector of `cycleMat x y` with eigenvalue `(x - y) / 2`. -/
theorem cycleMat_mulVec_left (x y : ℝ) :
    (cycleMat x y).mulVec ![x, 1] = ((x - y) / 2) • ![x, 1] := by
  ext i; fin_cases i <;> simp [cycleMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `[y, 1]` is an eigenvector of `cycleMat x y` with eigenvalue `-((x - y) / 2)`. -/
theorem cycleMat_mulVec_right (x y : ℝ) :
    (cycleMat x y).mulVec ![y, 1] = (-((x - y) / 2)) • ![y, 1] := by
  ext i; fin_cases i <;> simp [cycleMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Invertible `GL (Fin 2) ℝ` element defined by `cycleMat x y` when `x ≠ y`. -/
noncomputable def cycleGL {x y : ℝ} (hxy : x ≠ y) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (cycleMat x y) (det_cycleMat_neg hxy).ne
theorem cycleGL_def {x y : ℝ} (hxy : x ≠ y) :
    cycleGL hxy =
      Matrix.GeneralLinearGroup.mkOfDetNeZero (cycleMat x y) (det_cycleMat_neg hxy).ne := rfl
@[simp, grind =] theorem coe_cycleGL {x y : ℝ} (hxy : x ≠ y) :
    (cycleGL hxy : Matrix (Fin 2) (Fin 2) ℝ) = cycleMat x y := rfl

/-- `cycleGL hxy` has strictly negative determinant, hence reverses orientation on `ℝP¹`. -/
theorem det_cycleGL_neg {x y : ℝ} (hxy : x ≠ y) : (cycleGL hxy).det.val < 0 := det_cycleMat_neg hxy

/-- `cycleGL hxy` fixes `Projectivization.ofReal x`. -/
@[simp, grind =] theorem cycleGL_smul_ofReal_left {x y : ℝ} (hxy : x ≠ y) :
    cycleGL hxy • Projectivization.ofReal x = Projectivization.ofReal x := by
  rw [Projectivization.ofReal_def, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  have hm : (cycleGL hxy • ![x, (1 : ℝ)]) = ((x - y) / 2) • ![x, 1] := cycleMat_mulVec_left x y
  rw [hm, Projectivization.detFinTwo_smul_left]; simp

/-- `cycleGL hxy` fixes `Projectivization.ofReal y`. -/
@[simp, grind =] theorem cycleGL_smul_ofReal_right {x y : ℝ} (hxy : x ≠ y) :
    cycleGL hxy • Projectivization.ofReal y = Projectivization.ofReal y := by
  rw [Projectivization.ofReal_def, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  have hm : (cycleGL hxy • ![y, (1 : ℝ)]) = (-((x - y) / 2)) • ![y, 1] := cycleMat_mulVec_right x y
  rw [hm, Projectivization.detFinTwo_smul_left]; simp

/-- `cycleGL hxy` acts as an involution on the real projective line `ℙ ℝ (Fin 2 → ℝ)`. -/
@[simp, grind =] theorem cycleGL_smul_smul {x y : ℝ} (hxy : x ≠ y) (p : ℙ ℝ (Fin 2 → ℝ)) :
    cycleGL hxy • (cycleGL hxy • p) = p := by
  rw [← mul_smul]; induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]
  have hm : ((cycleGL hxy * cycleGL hxy : GL (Fin 2) ℝ) • v) = (((x - y) ^ 2 / 4) • v) := by
    change ((cycleMat x y * cycleMat x y).mulVec v) = _
    rw [cycleMat_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hm, Projectivization.detFinTwo_smul_left]; simp

/-- `cycleGL hxy` maps `Projectivization.infty` to `Projectivization.ofReal ((x + y) / 2)`. -/
@[simp, grind =] theorem cycleGL_smul_infty {x y : ℝ} (hxy : x ≠ y) :
    cycleGL hxy • Projectivization.infty = Projectivization.ofReal ((x + y) / 2) := by
  rw [gl_smul_infty_of_ne_zero (cycleGL hxy) (by simp [coe_cycleGL])]; simp [coe_cycleGL]

/-- `cycleGL hxy` maps `Projectivization.ofReal ((x + y) / 2)` to `Projectivization.infty`. -/
@[simp, grind =] theorem cycleGL_smul_midpoint {x y : ℝ} (hxy : x ≠ y) :
    cycleGL hxy • Projectivization.ofReal ((x + y) / 2) = Projectivization.infty :=
  gl_smul_ofReal_of_eq_zero (cycleGL hxy) (by simp [coe_cycleGL])

/-- Explicit circle-inversion formula for `cycleGL hxy` away from the midpoint `(x + y) / 2`. -/
theorem cycleGL_smul_ofReal_of_ne_midpoint {x y z : ℝ} (hxy : x ≠ y) (hz : z ≠ (x + y) / 2) :
    cycleGL hxy • Projectivization.ofReal z =
      Projectivization.ofReal (((x + y) / 2 * z - x * y) / (z - (x + y) / 2)) := by
  have hden : 1 * z + -((x + y) / 2) ≠ 0 := fun h ↦ hz (by linarith)
  rw [gl_smul_ofReal_of_ne_zero (cycleGL hxy) (by simpa [coe_cycleGL] using hden)]
  simp only [coe_cycleGL, cycleMat_apply_zero_zero, cycleMat_apply_zero_one,
    cycleMat_apply_one_zero, cycleMat_apply_one_one, Projectivization.ofReal_inj]
  congr 1; ring

/-- Algebraic circle-inversion identity centering the fractional-linear map of `cycleMat x y` at
the midpoint `(x + y) / 2` with radius `|y - x| / 2`. -/
theorem cycle_inversion_sub_midpoint {x y z : ℝ} (hz : z ≠ (x + y) / 2) :
    ((x + y) / 2 * z - x * y) / (z - (x + y) / 2) - (x + y) / 2 =
      ((y - x) / 2) ^ 2 / (z - (x + y) / 2) := by
  rw [div_sub' (sub_ne_zero.mpr hz)]; congr 1; ring

/-- Interval-complement swap: for `x < y`, `cycleGL hxy` swaps the open affine interval `(x, y)`
with the complement `ℙ ℝ (Fin 2 → ℝ) \ [x, y]` of the closed interval `[x, y]`. -/
theorem cycleGL_interval_swap_iff {x y : ℝ} (hxy : x < y) (p : ℙ ℝ (Fin 2 → ℝ)) :
    (∃ z : ℝ, x < z ∧ z < y ∧ p = Projectivization.ofReal z) ↔
      ¬ (∃ w : ℝ, x ≤ w ∧ w ≤ y ∧ cycleGL hxy.ne • p = Projectivization.ofReal w) := by
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨z, rfl⟩
  · refine ⟨?_, fun h ↦
      False.elim (h ⟨(x + y) / 2, by linarith, by linarith, cycleGL_smul_infty hxy.ne⟩)⟩
    rintro ⟨z, -, -, h⟩; exact absurd h.symm (Projectivization.ofReal_ne_infty z)
  · by_cases hz : z = (x + y) / 2
    · subst hz; rw [cycleGL_smul_midpoint hxy.ne]
      constructor
      · rintro _ ⟨w, -, -, hw⟩; exact Projectivization.infty_ne_ofReal w hw
      · exact fun _ ↦ ⟨(x + y) / 2, by linarith, by linarith, rfl⟩
    · rw [cycleGL_smul_ofReal_of_ne_midpoint hxy.ne hz]
      set m := (x + y) / 2; set r := (y - x) / 2; set w₀ := (m * z - x * y) / (z - m)
      have hxm : x = m - r := by simp [m, r]; ring
      have hym : y = m + r := by simp [m, r]; ring
      have hr : 0 < r := by simp [r]; linarith
      have hsub : z - m ≠ 0 := sub_ne_zero.mpr hz
      have hinv : w₀ - m = r ^ 2 / (z - m) := cycle_inversion_sub_midpoint hz
      have hprod : (w₀ - m) ^ 2 * (z - m) ^ 2 = (r ^ 2) ^ 2 := by
        have h1 : (w₀ - m) * (z - m) = r ^ 2 := by rw [hinv, div_mul_cancel₀ _ hsub]
        linear_combination ((w₀ - m) * (z - m) + r ^ 2) * h1
      constructor
      · rintro ⟨z', hxz', hzy', hzeq⟩ ⟨w, hxw, hwy, hweq⟩
        rw [Projectivization.ofReal_inj] at hzeq hweq; subst hzeq; subst hweq
        have hzsq : (z - m) ^ 2 < r ^ 2 := by nlinarith
        have hwsq : (w₀ - m) ^ 2 ≤ r ^ 2 := by nlinarith
        nlinarith [sq_pos_of_ne_zero hsub, sq_nonneg (w₀ - m)]
      · intro hnot
        have hwgt : r ^ 2 < (w₀ - m) ^ 2 := by
          by_contra hle; push Not at hle
          have hwabs : -r ≤ w₀ - m ∧ w₀ - m ≤ r := ⟨by nlinarith, by nlinarith⟩
          exact hnot ⟨w₀, by linarith, by linarith, rfl⟩
        have hzlt : (z - m) ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hsub]
        have hzabs : -r < z - m ∧ z - m < r := ⟨by nlinarith, by nlinarith⟩
        exact ⟨z, by linarith, by linarith, rfl⟩

/-- Every zero-trace `2 × 2` real matrix `M` with `M.det ≤ 0` and `M 1 0 ≠ 0` factors as
`(M 1 0) • cycleMat x y` with `x, y = (M 0 0 ± √(M 0 0² + M 0 1 * M 1 0)) / M 1 0`. -/
theorem eq_smul_cycleMat_of_trace_eq_zero_of_det_nonpos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) (hdet : M.det ≤ 0) (h10 : M 1 0 ≠ 0) :
    M = M 1 0 • cycleMat
      ((M 0 0 + Real.sqrt (M 0 0 ^ 2 + M 0 1 * M 1 0)) / M 1 0)
      ((M 0 0 - Real.sqrt (M 0 0 ^ 2 + M 0 1 * M 1 0)) / M 1 0) := by
  have h11 : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linarith
  have hdisc : 0 ≤ M 0 0 ^ 2 + M 0 1 * M 1 0 := by rw [Matrix.det_fin_two, h11] at hdet; linarith
  set s := Real.sqrt (M 0 0 ^ 2 + M 0 1 * M 1 0)
  have hsq : s ^ 2 = M 0 0 ^ 2 + M 0 1 * M 1 0 := Real.sq_sqrt hdisc
  have hsum : (M 0 0 + s) / M 1 0 + (M 0 0 - s) / M 1 0 = 2 * M 0 0 / M 1 0 := by ring
  have hmul : (M 0 0 + s) / M 1 0 * ((M 0 0 - s) / M 1 0) = -(M 0 1) / M 1 0 := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h10 h10) h10]; linear_combination -M 1 0 * hsq
  ext i j; fin_cases i <;> fin_cases j
  · change M 0 0 = M 1 0 * (((M 0 0 + s) / M 1 0 + (M 0 0 - s) / M 1 0) / 2)
    rw [hsum]; linarith [mul_div_cancel₀ (2 * M 0 0) h10]
  · change M 0 1 = M 1 0 * -((M 0 0 + s) / M 1 0 * ((M 0 0 - s) / M 1 0))
    rw [hmul]; linarith [mul_div_cancel₀ (-M 0 1) h10]
  · simp [cycleMat]
  · change M 1 1 = M 1 0 * -(((M 0 0 + s) / M 1 0 + (M 0 0 - s) / M 1 0) / 2)
    rw [hsum, h11]; linarith [mul_div_cancel₀ (2 * M 0 0) h10]

/-- Projective characterization: a `2 × 2` real matrix `M` has `M.trace = 0` and `M.det ≤ 0` if
and only if `M = homogCycleMat u v` for some `u, v : Fin 2 → ℝ`. -/
theorem trace_eq_zero_and_det_nonpos_iff_exists_homogCycleMat (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.trace = 0 ∧ M.det ≤ 0) ↔ ∃ u v : Fin 2 → ℝ, M = homogCycleMat u v := by
  refine ⟨fun ⟨htr, hdet⟩ ↦ ?_, fun ⟨u, v, hM⟩ ↦ ?_⟩
  · have h11 : M 1 1 = -M 0 0 := by rw [Matrix.trace_fin_two] at htr; linarith
    by_cases h10 : M 1 0 ≠ 0
    · set s := Real.sqrt (M 0 0 ^ 2 + M 0 1 * M 1 0)
      refine ⟨M 1 0 • ![(M 0 0 + s) / M 1 0, 1], ![(M 0 0 - s) / M 1 0, 1], ?_⟩
      rw [homogCycleMat_smul_left, homogCycleMat_affine]
      exact eq_smul_cycleMat_of_trace_eq_zero_of_det_nonpos htr hdet h10
    · push Not at h10; refine ⟨![1, 0], ![-M 0 1, 2 * M 0 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]
  · subst hM; rw [trace_homogCycleMat, det_homogCycleMat]
    exact ⟨rfl, by nlinarith [sq_nonneg (Projectivization.detFinTwo u v)]⟩

/-- Point cycle `cycleMat x x = [[x, -x²], [1, -x]]` embedding `x : ℝ` with zero determinant. -/
theorem cycleMat_self (x : ℝ) : cycleMat x x = Matrix.of ![![x, -(x ^ 2)], ![1, -x]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycleMat, sq]
theorem det_cycleMat_self (x : ℝ) : (cycleMat x x).det = 0 := by simp

private lemma sl2_mulVec_affine (g : SL(2, ℝ)) {x : ℝ} (hx : g 1 0 * x + g 1 1 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1] =
      (g 1 0 * x + g 1 1) • ![(g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1), 1] := by
  rw [sl2_mulVec_apply]; ext i; fin_cases i
  · change g 0 0 * x + g 0 1 * 1 =
      (g 1 0 * x + g 1 1) * ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1))
    rw [mul_one, mul_div_cancel₀ _ hx]
  · simp

/-- Homogeneous `SL(2, ℝ)`-similarity covariance of `homogCycleMat`:
`g * homogCycleMat u v * g⁻¹ = homogCycleMat (g • u) (g • v)`. -/
theorem sl2_conj_homogCycleMat (g : SL(2, ℝ)) (u v : Fin 2 → ℝ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * homogCycleMat u v *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      homogCycleMat ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec u)
        ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
  rw [homogCycleMat_def, homogCycleMat_def, ← mul_homogColMat, iMat_sl2_mul]
  simp [Matrix.mul_assoc]

/-- Affine `SL(2, ℝ)`-similarity covariance of `cycleMat x y`: when `g 1 0 * x + g 1 1 ≠ 0` and
`g 1 0 * y + g 1 1 ≠ 0`, `g * cycleMat x y * g⁻¹` equals the cycle matrix of the Möbius images
scaled by `(g 1 0 * x + g 1 1) * (g 1 0 * y + g 1 1)`. -/
theorem sl2_conj_cycleMat (g : SL(2, ℝ)) {x y : ℝ}
    (hx : g 1 0 * x + g 1 1 ≠ 0) (hy : g 1 0 * y + g 1 1 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat x y *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g 1 0 * x + g 1 1) * (g 1 0 * y + g 1 1)) •
        cycleMat ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1))
          ((g 0 0 * y + g 0 1) / (g 1 0 * y + g 1 1)) := by
  rw [← homogCycleMat_affine x y, sl2_conj_homogCycleMat, sl2_mulVec_affine g hx,
    sl2_mulVec_affine g hy, homogCycleMat_smul_smul, homogCycleMat_affine]

/-! ### 2. Bilinear Forms, Null Sets, and Cycle Pairing -/

/-- Bilinear form `Q(u, v) = uᵀ Q v` on `Fin 2 → ℝ` generated by a `2 × 2` real matrix `Q`. -/
def matBilin (Q : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) : ℝ := dotProduct u (Q.mulVec v)
theorem matBilin_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    matBilin Q u v = dotProduct u (Q.mulVec v) := rfl
@[simp, grind =] theorem matBilin_apply (Q : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    matBilin Q u v = u 0 * (Q 0 0 * v 0 + Q 0 1 * v 1) + u 1 * (Q 1 0 * v 0 + Q 1 1 * v 1) := by
  simp [matBilin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem matBilin_smul_left (Q : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (u v : Fin 2 → ℝ) :
    matBilin Q (a • u) v = a * matBilin Q u v := by
  simp only [matBilin_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem matBilin_smul_right (Q : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (u v : Fin 2 → ℝ) :
    matBilin Q u (b • v) = b * matBilin Q u v := by
  simp only [matBilin_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Projective null relation `(p, q) ∈ ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)` defined by
`matBilin Q p.rep q.rep = 0`. -/
def projBilinPairNull (Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  matBilin Q p.rep q.rep = 0
theorem projBilinPairNull_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℙ ℝ (Fin 2 → ℝ)) :
    projBilinPairNull Q p q = (matBilin Q p.rep q.rep = 0) := rfl

/-- Scale-independence of `projBilinPairNull` on arbitrary nonzero vector representatives. -/
@[simp, grind =] theorem projBilinPairNull_mk_iff (Q : Matrix (Fin 2) (Fin 2) ℝ)
    {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    projBilinPairNull Q (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) ↔
      matBilin Q u v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [projBilinPairNull_def, ← ha, ← hb, Units.smul_def, Units.smul_def,
    matBilin_smul_left, matBilin_smul_right, mul_eq_zero, mul_eq_zero]; simp [a.ne_zero, b.ne_zero]

/-- Projective quadratic null predicate `Q(i(p), p) = 0` on `ℙ ℝ (Fin 2 → ℝ)`. -/
def projBilinNull (Q : Matrix (Fin 2) (Fin 2) ℝ) (p : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  matBilin Q (iVec p.rep) p.rep = 0
theorem projBilinNull_def (Q : Matrix (Fin 2) (Fin 2) ℝ) (p : ℙ ℝ (Fin 2 → ℝ)) :
    projBilinNull Q p = (matBilin Q (iVec p.rep) p.rep = 0) := rfl

/-- Representative-independence of `projBilinNull Q (Projectivization.mk ℝ v hv)`. -/
@[simp, grind =] theorem projBilinNull_mk_iff (Q : Matrix (Fin 2) (Fin 2) ℝ)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    projBilinNull Q (Projectivization.mk ℝ v hv) ↔ matBilin Q (iVec v) v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [projBilinNull_def, ← ha, Units.smul_def, iVec_smul, matBilin_smul_left,
    matBilin_smul_right, mul_eq_zero, mul_eq_zero]; simp [a.ne_zero]

@[simp, grind =] theorem projBilinNull_ofReal_iff (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    projBilinNull Q (Projectivization.ofReal x) ↔ matBilin Q (iVec ![x, 1]) ![x, 1] = 0 := by
  rw [Projectivization.ofReal_def, projBilinNull_mk_iff]
@[simp, grind =] theorem projBilinNull_infty_iff (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    projBilinNull Q Projectivization.infty ↔ Q 1 0 = 0 := by
  rw [Projectivization.infty_def, projBilinNull_mk_iff]; simp

/-- Symplectic shift identity `matBilin Q (iVec u) v = matBilin [[-Q₁₀, -Q₁₁], [Q₀₀, Q₀₁]] u v`. -/
theorem matBilin_iVec_left (Q : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    matBilin Q (iVec u) v = matBilin (Matrix.of ![![-Q 1 0, -Q 1 1], ![Q 0 0, Q 0 1]]) u v := by
  simp [matBilin_apply]; ring

/-- Inner-product identity `C_{xy}(i([x', 1]), [y', 1]) = tr(C_{xy} C_{x'y'})` and explicit trace
formula `tr(C_{xy} C_{x'y'}) = (x + y)(x' + y') / 2 - (x y + x' y')`. -/
theorem matBilin_cycleMat_eq_trace_mul (x y x' y' : ℝ) :
    matBilin (cycleMat x y) (iVec ![x', 1]) ![y', 1] = (cycleMat x y * cycleMat x' y').trace := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem trace_cycleMat_mul (x y x' y' : ℝ) :
    (cycleMat x y * cycleMat x' y').trace = (x + y) * (x' + y') / 2 - (x * y + x' * y') := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem matBilin_cycleMat_pair_comm (x y x' y' : ℝ) :
    matBilin (cycleMat x y) (iVec ![x', 1]) ![y', 1] =
      matBilin (cycleMat x' y') (iVec ![x, 1]) ![y, 1] := by
  rw [matBilin_cycleMat_eq_trace_mul, matBilin_cycleMat_eq_trace_mul, Matrix.trace_mul_comm]

theorem matBilin_cycleMat_diag (x y x' : ℝ) :
    matBilin (cycleMat x y) (iVec ![x', 1]) ![x', 1] = -((x' - x) * (x' - y)) := by
  rw [matBilin_cycleMat_eq_trace_mul, trace_cycleMat_mul]; ring

/-- Affine and projective quadratic null sets of `cycleMat x y` equal `{x, y}`. -/
theorem setOf_matBilin_cycleMat_eq_zero (x y : ℝ) :
    {x' : ℝ | matBilin (cycleMat x y) (iVec ![x', 1]) ![x', 1] = 0} = {x, y} := by
  ext x'; rw [Set.mem_ofPred_eq, matBilin_cycleMat_diag, neg_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

@[simp, grind =] theorem setOf_projBilinNull_cycleMat (x y : ℝ) :
    {p : ℙ ℝ (Fin 2 → ℝ) | projBilinNull (cycleMat x y) p} =
      {Projectivization.ofReal x, Projectivization.ofReal y} := by
  ext p; rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x', rfl⟩
  · simp [Set.mem_ofPred_eq]
  · simp only [Set.mem_ofPred_eq, projBilinNull_ofReal_iff, matBilin_cycleMat_diag, neg_eq_zero,
      mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
      Projectivization.ofReal_inj]

/-- Cycle pairing `⟨A, B⟩ = -tr(A * B)` on `2 × 2` real matrices. -/
def cyclePairing (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := -(A * B).trace
theorem cyclePairing_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cyclePairing A B = -(A * B).trace := rfl
theorem cyclePairing_comm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cyclePairing A B = cyclePairing B A := by
  rw [cyclePairing_def, cyclePairing_def, Matrix.trace_mul_comm]

theorem cyclePairing_self_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (htr : A.trace = 0) :
    cyclePairing A A = 2 * A.det := by
  have h11 : A 1 1 = -A 0 0 := by rw [Matrix.trace_fin_two] at htr; linarith
  rw [cyclePairing_def, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h11]; ring

@[simp, grind =] theorem cyclePairing_cycleMat (x y x' y' : ℝ) :
    cyclePairing (cycleMat x y) (cycleMat x' y') = x * y + x' * y' - (x + y) * (x' + y') / 2 := by
  rw [cyclePairing_def, trace_cycleMat_mul]; ring

/-- Exact self-pairing `⟨C_{xy}, C_{xy}⟩ = 2 det C_{xy} = -(x - y)² / 2 ≤ 0` and trace-square
identity `tr(C_{xy}²) = -2 det C_{xy} = (x - y)² / 2 ≥ 0`. -/
theorem cyclePairing_cycleMat_self_eq_two_mul_det (x y : ℝ) :
    cyclePairing (cycleMat x y) (cycleMat x y) = 2 * (cycleMat x y).det :=
  cyclePairing_self_of_trace_eq_zero (trace_cycleMat x y)
theorem cyclePairing_cycleMat_self (x y : ℝ) :
    cyclePairing (cycleMat x y) (cycleMat x y) = -(x - y) ^ 2 / 2 := by
  rw [cyclePairing_cycleMat_self_eq_two_mul_det, det_cycleMat]; ring
theorem trace_cycleMat_mul_self (x y : ℝ) :
    (cycleMat x y * cycleMat x y).trace = -2 * (cycleMat x y).det ∧
      -2 * (cycleMat x y).det = (x - y) ^ 2 / 2 ∧ 0 ≤ (x - y) ^ 2 / 2 := by
  rw [trace_cycleMat_mul, det_cycleMat]; exact ⟨by ring, by ring, by positivity⟩

/-- Counterexample (`x = -1, y = 1`) refuting `⟨C_{xy}, C_{xy}⟩ = -2 det(C_{xy}) = (x - y)² / 2`. -/
theorem cyclePairing_cycleMat_neg_one_one_neg :
    cyclePairing (cycleMat (-1) 1) (cycleMat (-1) 1) = -2 ∧
      cyclePairing (cycleMat (-1) 1) (cycleMat (-1) 1) ≠ -2 * (cycleMat (-1) 1).det ∧
      cyclePairing (cycleMat (-1) 1) (cycleMat (-1) 1) < 0 := by
  rw [cyclePairing_cycleMat_self, det_cycleMat]; norm_num

/-- Witness that `cyclePairing` takes both positive and negative values on pairs of cycles. -/
theorem cyclePairing_indefinite_on_cycles :
    (∃ x y x' y' : ℝ, 0 < cyclePairing (cycleMat x y) (cycleMat x' y')) ∧
      (∃ x y x' y' : ℝ, cyclePairing (cycleMat x y) (cycleMat x' y') < 0) :=
  ⟨⟨-1, 1, 2, 4, by rw [cyclePairing_cycleMat]; norm_num⟩,
   ⟨-1, 1, -1, 1, by rw [cyclePairing_cycleMat]; norm_num⟩⟩

/-- `GL (Fin 2) ℝ`- and `SL(2, ℝ)`-similarity invariance of `cyclePairing`. -/
theorem cyclePairing_gl_conj (A : GL (Fin 2) ℝ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    cyclePairing
        ((A : Matrix (Fin 2) (Fin 2) ℝ) * M * ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
        ((A : Matrix (Fin 2) (Fin 2) ℝ) * N * ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) =
      cyclePairing M N := by
  have hinv : ((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * A = 1 := A.inv_mul
  have hmul : ((A : Matrix (Fin 2) (Fin 2) ℝ) * M * (A⁻¹ : GL (Fin 2) ℝ)) *
      ((A : Matrix (Fin 2) (Fin 2) ℝ) * N * (A⁻¹ : GL (Fin 2) ℝ)) =
      (A : Matrix (Fin 2) (Fin 2) ℝ) * (M * N) * (A⁻¹ : GL (Fin 2) ℝ) := by
    calc _ = (A : Matrix (Fin 2) (Fin 2) ℝ) * M *
          (((A⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * A) * N * (A⁻¹ : GL (Fin 2) ℝ) := by
            simp [Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [cyclePairing_def, cyclePairing_def, hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

theorem cyclePairing_sl2_conj (g : SL(2, ℝ)) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    cyclePairing
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * M * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * N * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      cyclePairing M N :=
  cyclePairing_gl_conj (Matrix.SpecialLinearGroup.toGL g) M N

/-! ### 3. Transpose / Congruence Variant on Symmetric Cycles -/

/-- Transpose column-intertwiner `tMat [[x₁, y₁], [x₂, y₂]] = [[y₁, y₂], [x₁, x₂]]` intertwining
left multiplication by `A` with right multiplication by `Aᵀ`. -/
def tMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![M 0 1, M 1 1], ![M 0 0, M 1 0]]
theorem tMat_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tMat M = Matrix.of ![![M 0 1, M 1 1], ![M 0 0, M 1 0]] := rfl
@[simp, grind =] theorem tMat_apply_zero_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tMat M 0 0 = M 0 1 := rfl
@[simp, grind =] theorem tMat_apply_zero_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tMat M 0 1 = M 1 1 := rfl
@[simp, grind =] theorem tMat_apply_one_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tMat M 1 0 = M 0 0 := rfl
@[simp, grind =] theorem tMat_apply_one_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    tMat M 1 1 = M 1 0 := rfl

/-- `tMat` intertwines left matrix multiplication by `A` with right multiplication by `Aᵀ`. -/
theorem tMat_mul (A M : Matrix (Fin 2) (Fin 2) ℝ) :
    tMat (A * M) = tMat M * Aᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Symmetric cycle matrix `C^t_{xy} = [[x y, (x + y) / 2], [(x + y) / 2, 1]]`. -/
noncomputable def symmCycleMat (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![x * y, (x + y) / 2], ![(x + y) / 2, 1]]
theorem symmCycleMat_def (x y : ℝ) :
    symmCycleMat x y = Matrix.of ![![x * y, (x + y) / 2], ![(x + y) / 2, 1]] := rfl

/-- Factorization `(1 / 2) • (colMat x y * tMat (colMat x y)) = symmCycleMat x y`. -/
theorem half_smul_colMat_mul_tMat (x y : ℝ) :
    (2⁻¹ : ℝ) • (colMat x y * tMat (colMat x y)) = symmCycleMat x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colMat_def, tMat_def, symmCycleMat_def] <;> ring

/-- Homogeneous symmetric cycle matrix `(1 / 2) • homogColMat u v * tMat (homogColMat u v)`. -/
noncomputable def homogSymmCycleMat (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2⁻¹ : ℝ) • (homogColMat u v * tMat (homogColMat u v))
theorem homogSymmCycleMat_def (u v : Fin 2 → ℝ) :
    homogSymmCycleMat u v = (2⁻¹ : ℝ) • (homogColMat u v * tMat (homogColMat u v)) := rfl

theorem homogSymmCycleMat_apply (u v : Fin 2 → ℝ) :
    homogSymmCycleMat u v =
      Matrix.of ![![u 0 * v 0, (u 0 * v 1 + v 0 * u 1) / 2],
        ![(u 0 * v 1 + v 0 * u 1) / 2, u 1 * v 1]] := by
  ext i j; rw [homogSymmCycleMat_def, Matrix.smul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [homogColMat_def, tMat_def, Fin.sum_univ_two] <;> ring

@[simp, grind =] theorem homogSymmCycleMat_affine (x y : ℝ) :
    homogSymmCycleMat ![x, 1] ![y, 1] = symmCycleMat x y := by
  rw [homogSymmCycleMat_def, homogColMat_affine]; exact half_smul_colMat_mul_tMat x y

@[simp, grind =] theorem symmCycleMat_transpose (x y : ℝ) :
    (symmCycleMat x y)ᵀ = symmCycleMat x y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmCycleMat_def]

@[simp, grind =] theorem homogSymmCycleMat_smul_smul (a b : ℝ) (u v : Fin 2 → ℝ) :
    homogSymmCycleMat (a • u) (b • v) = (a * b) • homogSymmCycleMat u v := by
  rw [homogSymmCycleMat_apply, homogSymmCycleMat_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Homogeneous congruence covariance `g * homogSymmCycleMat u v * gᵀ =
homogSymmCycleMat (g • u) (g • v)`. -/
theorem sl2_congr_homogSymmCycleMat (g : SL(2, ℝ)) (u v : Fin 2 → ℝ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * homogSymmCycleMat u v * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      homogSymmCycleMat ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec u)
        ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
  rw [homogSymmCycleMat_def, homogSymmCycleMat_def, ← mul_homogColMat, tMat_mul]
  simp [Matrix.mul_assoc]

/-- Affine congruence covariance `g * symmCycleMat x y * gᵀ` for `g : SL(2, ℝ)` away from poles. -/
theorem sl2_congr_symmCycleMat (g : SL(2, ℝ)) {x y : ℝ}
    (hx : g 1 0 * x + g 1 1 ≠ 0) (hy : g 1 0 * y + g 1 1 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * symmCycleMat x y * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      ((g 1 0 * x + g 1 1) * (g 1 0 * y + g 1 1)) •
        symmCycleMat ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1))
          ((g 0 0 * y + g 0 1) / (g 1 0 * y + g 1 1)) := by
  rw [← homogSymmCycleMat_affine x y, sl2_congr_homogSymmCycleMat, sl2_mulVec_affine g hx,
    sl2_mulVec_affine g hy, homogSymmCycleMat_smul_smul, homogSymmCycleMat_affine]

end Papers.arxiv_1507_02257
