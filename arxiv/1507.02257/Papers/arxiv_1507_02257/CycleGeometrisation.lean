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

public import Papers.arxiv_1507_02257.GeometricExtension

/-!
# Geometrisation of Cycles and General Möbius Pencil Invariance

This module formalizes the cycle-algebraic geometrisation of $\tau$-isotropic points, explicit
$H_\tau$-transitivity parameters and subgroup elements, the canonical cycle orthogonal to
$\{C_{xx}, C_{yy}, \iota_\tau\}$, normalized real-axis intersection cosines and Euclidean tangent
slopes, and general $\mathrm{SL}(2, \mathbb{R})$ invariance of fixed-angle cycle pencils from
Vladimir V. Kisil, "Poincaré Extension of Möbius Transformations" (`arXiv:1507.02257`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1507.02257».cycleMat_self_eq_normIsoMat`,
  `Papers.«arxiv-1507.02257».cycleMat_self_isTauIsotropic`,
  `Papers.«arxiv-1507.02257».hTauParam`, `Papers.«arxiv-1507.02257».hTauElem`: $\tau$-isotropy of
  real-line point cycles $C_{xx}$ and normalized $H_\tau$ group elements sending
  $\mathrm{ofReal}\,x \mapsto \mathrm{ofReal}\,y$.
* `Papers.«arxiv-1507.02257».geomCycleMat`,
  `Papers.«arxiv-1507.02257».geomCycleMat_orthogonal_triple`,
  `Papers.«arxiv-1507.02257».isTauOrthogonal_triple_iff_exists_smul_geomCycleMat`: canonical cycle
  matrix $(-1)$-orthogonal to $\{C_{xx}, C_{yy}, \iota_\tau\}$ and projective scalar uniqueness for
  $x \neq y$.
* `Papers.«arxiv-1507.02257».realAxisCosine`,
  `Papers.«arxiv-1507.02257».realAxisCosine_geomCycleMat`,
  `Papers.«arxiv-1507.02257».inv_one_add_slope_sq_eq_realAxisCosine_sq`,
  `Papers.«arxiv-1507.02257».poincare_geom_general`,
  `Papers.«arxiv-1507.02257».poincare_geom_general_family`: normalized EPH real-axis pairing cosine,
  Euclidean tangent-slope identity, and general $\mathrm{SL}(2, \mathbb{R})$ invariance of
  fixed-angle pencils through a $\tau$-isotropic point.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 7, Lemma 17 (Eq. (26)), Eq. (27), and Lemma 18:
  `cycleMat_self_eq_normIsoMat`, `cycleMat_self_isTauIsotropic`, `hTauParam`,
  `hTauParam_moebius_eq`, `moebius_eq_iff_eq_hTauParam`, `one_sub_tau_mul_hTauParam_sq`,
  `hTauElem`, `hTauElem_mem_subgroupHFull`, `hTauElem_mem_subgroupH`, `hTauElem_smul_ofReal`,
  `geomCycleMat`, `geomCycleMat_orthogonal_triple`,
  `isTauOrthogonal_triple_iff_exists_smul_geomCycleMat`, `realAxisCosine`,
  `ephPairing_geomCycleMat_realLineMat`, `ephPairing_geomCycleMat_self`,
  `ephPairing_zero_realLineMat_self_eq_zero`, `realAxisCosine_geomCycleMat_counterexample`,
  `realAxisCosine_geomCycleMat`, `realAxisCosine_geomCycleMat_of_pos_or_zero`,
  `abs_realAxisCosine_geomCycleMat`, `realAxisCosine_neg_one_extCycleEquiv`,
  `inv_one_add_slope_sq_eq_realAxisCosine_sq`, `realAxisCosine_sl2_conj`,
  `realAxisCosine_smul_sign`, `poincare_geom_general`, `poincare_geom_general_family`.

## Formalization notes

* Section 7 (Eq. (26), Lemma 17(3), lines 1513–1523 of `poincare-extension.tex` in
  `arXiv:1507.02257`): because $\langle Q, \mathbb{R}\rangle_\tau =
  \frac{\sqrt{2}}{2}\tau(x y - \tau)$ carries the sign of $x y - \tau$ whereas $\sqrt{|\langle Q,
  Q\rangle_\tau|} = \frac{|x y - \tau|}{\sqrt{2}}\sqrt{|t^2 - \tau|}$ takes $|x y - \tau|$,
  Eq. (26) picks up an extra sign $\mathrm{sgn}(x y - \tau)$ when $x y - \tau < 0$
  (`realAxisCosine_geomCycleMat_counterexample`, `realAxisCosine_geomCycleMat`,
  `abs_realAxisCosine_geomCycleMat`), and at $\tau = 0$ one has $\langle\mathbb{R},
  \mathbb{R}\rangle_0 = 0$ (`ephPairing_zero_realLineMat_self_eq_zero`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Subgroup `H_τ`, Orthogonal Cycle, and Real-Axis Cosine -/

/-- Every real-line point cycle `cycleMat x x` coincides with `normIsoMat τ (x, 0)` for all `τ`. -/
theorem cycleMat_self_eq_normIsoMat (τ x : ℝ) : cycleMat x x = normIsoMat τ (x, 0) := by
  rw [← extCycleEquiv_cycleMat x x, normIsoMat_def]
  congr 1; ext r; fin_cases r <;> simp; ring

/-- Every real-line point cycle `cycleMat x x` is `τ`-isotropic for every `τ : ℝ`. -/
theorem cycleMat_self_isTauIsotropic (τ x : ℝ) : IsTauIsotropic τ (cycleMat x x) := by
  rw [cycleMat_self_eq_normIsoMat τ x]; exact normIsoMat_isTauIsotropic τ (x, 0)

/-- Subgroup parameter `t = (x - y) / (x y - τ)` for `x ↦ (x + τ t) / (t x + 1)`. -/
noncomputable def hTauParam (τ x y : ℝ) : ℝ := (x - y) / (x * y - τ)

/-- Definitional unfolding of `hTauParam`. -/
theorem hTauParam_def (τ x y : ℝ) : hTauParam τ x y = (x - y) / (x * y - τ) := rfl

/-- Denominator identity `hTauParam τ x y * x + 1 = (x² - τ) / (x y - τ)` when `x y - τ ≠ 0`. -/
theorem hTauParam_mul_add_one_eq {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0) :
    hTauParam τ x y * x + 1 = (x ^ 2 - τ) / (x * y - τ) := by
  rw [hTauParam_def]; field_simp [hxyτ]; ring

/-- Non-vanishing `hTauParam τ x y * x + 1 ≠ 0` when `x y - τ ≠ 0` and `x² - τ ≠ 0`. -/
theorem hTauParam_mul_add_one_ne_zero {τ x y : ℝ}
    (hxyτ : x * y - τ ≠ 0) (hxτ : x ^ 2 - τ ≠ 0) :
    hTauParam τ x y * x + 1 ≠ 0 := by
  rw [hTauParam_mul_add_one_eq hxyτ]; exact div_ne_zero hxτ hxyτ

/-- Fractional-linear evaluation `(x + τ * hTauParam τ x y) / (hTauParam τ x y * x + 1) = y` when
`x y - τ ≠ 0` and `x² - τ ≠ 0`. -/
theorem hTauParam_moebius_eq {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0) (hxτ : x ^ 2 - τ ≠ 0) :
    (x + τ * hTauParam τ x y) / (hTauParam τ x y * x + 1) = y := by
  rw [hTauParam_mul_add_one_eq hxyτ, hTauParam_def]; field_simp [hxyτ, hxτ]; ring

/-- Uniqueness of the parameter `t`: when `t * x + 1 ≠ 0` and `x * y - τ ≠ 0`,
`(x + τ * t) / (t * x + 1) = y` holds iff `t = hTauParam τ x y`. -/
theorem moebius_eq_iff_eq_hTauParam {τ x y t : ℝ}
    (htx : t * x + 1 ≠ 0) (hxyτ : x * y - τ ≠ 0) :
    (x + τ * t) / (t * x + 1) = y ↔ t = hTauParam τ x y := by
  rw [div_eq_iff htx, hTauParam_def, eq_div_iff hxyτ]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Algebraic factorization `1 - τ * (hTauParam τ x y)² = ((x² - τ)(y² - τ)) / (x y - τ)²` when
`x y - τ ≠ 0`. -/
theorem one_sub_tau_mul_hTauParam_sq {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0) :
    1 - τ * (hTauParam τ x y) ^ 2 = ((x ^ 2 - τ) * (y ^ 2 - τ)) / (x * y - τ) ^ 2 := by
  rw [hTauParam_def]; field_simp [hxyτ]; ring

/-- Normalized `SL(2, ℝ)` element `(1 - τ t²)^{-1/2} [[1, τ t], [t, 1]]` when `0 < 1 - τ t²`. -/
noncomputable def hTauElem (τ t : ℝ) (ht : 0 < 1 - τ * t ^ 2) : SL(2, ℝ) :=
  ⟨(Real.sqrt (1 - τ * t ^ 2))⁻¹ • Matrix.of ![![1, τ * t], ![t, 1]], by
    have hs : Real.sqrt (1 - τ * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq : Real.sqrt (1 - τ * t ^ 2) * Real.sqrt (1 - τ * t ^ 2) = 1 - τ * t ^ 2 :=
      Real.mul_self_sqrt ht.le
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sq]
    field_simp [hs]; linear_combination -hsq⟩

/-- Underlying `2 × 2` matrix of `hTauElem τ t ht`. -/
theorem coe_hTauElem (τ t : ℝ) (ht : 0 < 1 - τ * t ^ 2) :
    (hTauElem τ t ht : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt (1 - τ * t ^ 2))⁻¹ • Matrix.of ![![1, τ * t], ![t, 1]] := rfl

/-- For every `τ : ℝ`, `hTauElem τ t ht` belongs to the full matrix stabilizer `subgroupHFull τ`. -/
theorem hTauElem_mem_subgroupHFull (τ t : ℝ) (ht : 0 < 1 - τ * t ^ 2) :
    hTauElem τ t ht ∈ subgroupHFull τ := by
  change (hTauElem τ t ht : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (hTauElem τ t ht : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
    (hTauElem τ t ht : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      τ * (hTauElem τ t ht : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  simp only [coe_hTauElem, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  exact ⟨trivial, by ring⟩

/-- For `τ ∈ {-1, 0, 1}` and `0 < 1 - τ t²`, `hTauElem τ t ht` belongs to the connected
one-parameter subgroup `subgroupH τ` (`K`, `N'`, or `A'`). -/
theorem hTauElem_mem_subgroupH {τ t : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ))
    (ht : 0 < 1 - τ * t ^ 2) : hTauElem τ t ht ∈ subgroupH τ := by
  rcases hτ with rfl | rfl | rfl
  · rw [subgroupH_neg_one]
    have heq : 1 - -1 * t ^ 2 = 1 + t ^ 2 := by ring
    have hpos : 0 < 1 + t ^ 2 := by linarith
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hso2 : hTauElem (-1) t ht ∈ Matrix.SpecialLinearGroup.so2Subgroup := by
      rw [Matrix.SpecialLinearGroup.mem_so2Subgroup_iff, TauCeti.mem_unitarySubgroup_GL_iff,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_hTauElem, heq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hs0]; linear_combination -hsq
      · ring
      · ring
      · field_simp [hs0]; linear_combination -hsq
    obtain ⟨θ, hθ⟩ := Matrix.SpecialLinearGroup.exists_rotation_eq_of_mem_so2Subgroup hso2
    refine ⟨Multiplicative.ofAdd (-θ), ?_⟩
    change Matrix.SpecialLinearGroup.rotation (- -θ) = hTauElem (-1) t ht
    rw [neg_neg, hθ]
  · rw [subgroupH_zero]
    refine ⟨Multiplicative.ofAdd t, ?_⟩
    apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j
    · change (1 : ℝ) = (Real.sqrt (1 - 0 * t ^ 2))⁻¹ * 1; simp
    · change (0 : ℝ) = (Real.sqrt (1 - 0 * t ^ 2))⁻¹ * (0 * t); simp
    · change t = (Real.sqrt (1 - 0 * t ^ 2))⁻¹ * t; simp
    · change (1 : ℝ) = (Real.sqrt (1 - 0 * t ^ 2))⁻¹ * 1; simp
  · rw [subgroupH_one]
    have ht1 : -1 < t ∧ t < 1 := ⟨by nlinarith, by nlinarith⟩
    set r := Real.sqrt (1 - 1 * t ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht
    have hr_sq : r * r = (1 - t) * (1 + t) := by
      calc r * r = 1 - 1 * t ^ 2 := Real.mul_self_sqrt ht.le
        _ = (1 - t) * (1 + t) := by ring
    let s := Real.log ((1 + t) / r)
    have hexp : Real.exp s = (1 + t) / r := Real.exp_log (div_pos (by linarith) hr_pos)
    have hexp_neg : Real.exp (-s) = (1 - t) / r := by
      rw [Real.exp_neg, hexp, inv_div, div_eq_div_iff (by linarith) hr_pos.ne']
      linear_combination hr_sq
    have hcosh : Real.cosh s = r⁻¹ := by
      rw [Real.cosh_eq, hexp, hexp_neg]; field_simp [hr_pos.ne']; ring
    have hsinh : Real.sinh s = r⁻¹ * t := by
      rw [Real.sinh_eq, hexp, hexp_neg]; field_simp [hr_pos.ne']; ring
    refine ⟨Multiplicative.ofAdd s, ?_⟩
    apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j
    · change Real.cosh s = r⁻¹ * 1; rw [hcosh, mul_one]
    · change Real.sinh s = r⁻¹ * (1 * t); rw [hsinh, one_mul]
    · change Real.sinh s = r⁻¹ * t; exact hsinh
    · change Real.cosh s = r⁻¹ * 1; rw [hcosh, mul_one]

/-- Projective Möbius action of `hTauElem τ (hTauParam τ x y) ht` sends `ofReal x` to `ofReal y`. -/
theorem hTauElem_smul_ofReal {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0)
    (ht : 0 < 1 - τ * (hTauParam τ x y) ^ 2) :
    hTauElem τ (hTauParam τ x y) ht • Projectivization.ofReal x = Projectivization.ofReal y := by
  have hxτ : x ^ 2 - τ ≠ 0 := fun h0 ↦ by
    have hpos := ht; rw [one_sub_tau_mul_hTauParam_sq hxyτ, h0, zero_mul, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hr0 : (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr ht).ne'
  have htx : hTauParam τ x y * x + 1 ≠ 0 := hTauParam_mul_add_one_ne_zero hxyτ hxτ
  have hden : (hTauElem τ (hTauParam τ x y) ht) 1 0 * x +
      (hTauElem τ (hTauParam τ x y) ht) 1 1 ≠ 0 := by
    change (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * hTauParam τ x y * x +
      (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * 1 ≠ 0
    rw [show (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * hTauParam τ x y * x +
        (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * 1 =
      (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * (hTauParam τ x y * x + 1) by ring]
    exact mul_ne_zero hr0 htx
  rw [sl2_smul_ofReal_of_ne_zero _ hden, Projectivization.ofReal_inj]
  change ((Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * 1 * x +
      (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * (τ * hTauParam τ x y)) /
    ((Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * hTauParam τ x y * x +
      (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * 1) = y
  rw [show (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * 1 * x +
        (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * (τ * hTauParam τ x y) =
      (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * (x + τ * hTauParam τ x y) by ring,
    show (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * hTauParam τ x y * x +
        (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * 1 =
      (Real.sqrt (1 - τ * (hTauParam τ x y) ^ 2))⁻¹ * (hTauParam τ x y * x + 1) by ring,
    mul_div_mul_left _ _ hr0, hTauParam_moebius_eq hxyτ hxτ]

/-- Canonical normalized cycle matrix `[[(x + y + x y - τ) / 2, -x y], [1, (-x - y + x y - τ) / 2]]`
`(-1)`-orthogonal to `cycleMat x x`, `cycleMat y y`, and `iotaMat τ`. -/
noncomputable def geomCycleMat (τ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(x + y + x * y - τ) / 2, -(x * y)], ![1, (-x - y + x * y - τ) / 2]]

/-- Definitional unfolding of `geomCycleMat`. -/
theorem geomCycleMat_def (τ x y : ℝ) : geomCycleMat τ x y =
    Matrix.of ![![(x + y + x * y - τ) / 2, -(x * y)], ![1, (-x - y + x * y - τ) / 2]] := rfl

/-- Extended-cycle coordinate representation of `geomCycleMat τ x y`. -/
theorem geomCycleMat_eq_extCycleEquiv (τ x y : ℝ) :
    geomCycleMat τ x y = extCycleEquiv ![(x * y - τ) / 2, (x + y) / 2, 1, x * y] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [geomCycleMat_def] <;> ring

/-- Unconditional `(-1)`-orthogonality of `geomCycleMat τ x y` to `cycleMat x x`, `cycleMat y y`,
and `iotaMat τ`. -/
theorem geomCycleMat_orthogonal_triple (τ x y : ℝ) :
    IsTauOrthogonal (-1) (geomCycleMat τ x y) (cycleMat x x) ∧
      IsTauOrthogonal (-1) (geomCycleMat τ x y) (cycleMat y y) ∧
      IsTauOrthogonal (-1) (geomCycleMat τ x y) (iotaMat τ) := by
  rw [geomCycleMat_eq_extCycleEquiv, cycleMat_self_eq_normIsoMat (-1) x,
    cycleMat_self_eq_normIsoMat (-1) y, ← normIsoMat_zero_one τ,
    isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff,
    isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff,
    isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff]
  exact ⟨by ring, by ring, by ring⟩

/-- For `x ≠ y`, a `2 × 2` real matrix `Q` is `(-1)`-orthogonal to `cycleMat x x`, `cycleMat y y`,
and `iotaMat τ` if and only if `Q = c • geomCycleMat τ x y` for some scalar `c : ℝ`. -/
theorem isTauOrthogonal_triple_iff_exists_smul_geomCycleMat {τ x y : ℝ} (hxy : x ≠ y)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (IsTauOrthogonal (-1) Q (cycleMat x x) ∧ IsTauOrthogonal (-1) Q (cycleMat y y) ∧
        IsTauOrthogonal (-1) Q (iotaMat τ)) ↔ ∃ c : ℝ, Q = c • geomCycleMat τ x y := by
  refine ⟨fun ⟨hx, hy, hi⟩ ↦ ⟨Q 1 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · set v := extCycleEquiv.symm Q
    have hQ : Q = extCycleEquiv ![v 0, v 1, v 2, v 3] := by
      rw [← extCycleEquiv.apply_symm_apply Q]; congr 1
    rw [hQ, cycleMat_self_eq_normIsoMat (-1) x,
      isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff] at hx
    rw [hQ, cycleMat_self_eq_normIsoMat (-1) y,
      isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff] at hy
    rw [hQ, ← normIsoMat_zero_one τ,
      isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff] at hi
    have hdiff : (x - y) * (v 2 * (x + y) - 2 * v 1) = 0 := by linear_combination hx - hy
    have hv1 : v 1 = v 2 * ((x + y) / 2) := by
      have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxy); linarith
    have hv3 : v 3 = v 2 * (x * y) := by rw [hv1] at hx; linarith
    have hv0 : v 0 = v 2 * ((x * y - τ) / 2) := by rw [hv3] at hi; linarith
    have hv2 : v 2 = Q 1 0 := extCycleEquiv_symm_apply_two Q
    rw [hQ, geomCycleMat_eq_extCycleEquiv, ← map_smul]
    congr 1; ext r; fin_cases r <;> simp [hv0, hv1, hv2, hv3]
  · subst hc
    obtain ⟨hx, hy, hi⟩ := geomCycleMat_orthogonal_triple τ x y
    rw [isTauOrthogonal_iff] at hx hy hi
    exact ⟨by rw [isTauOrthogonal_iff, ephPairing_smul_left, hx, mul_zero],
      by rw [isTauOrthogonal_iff, ephPairing_smul_left, hy, mul_zero],
      by rw [isTauOrthogonal_iff, ephPairing_smul_left, hi, mul_zero]⟩

/-- Normalized EPH real-axis pairing ratio `⟨Q, realLineMat⟩_τ / √|⟨Q, Q⟩_τ|`. -/
noncomputable def realAxisCosine (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ephPairing τ Q realLineMat / Real.sqrt |ephPairing τ Q Q|

/-- Definitional unfolding of `realAxisCosine`. -/
theorem realAxisCosine_def (τ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    realAxisCosine τ Q = ephPairing τ Q realLineMat / Real.sqrt |ephPairing τ Q Q| := rfl

/-- Explicit real-line pairing `⟨geomCycleMat τ x y, realLineMat⟩_τ = √2 τ (x y - τ) / 2`. -/
theorem ephPairing_geomCycleMat_realLineMat (τ x y : ℝ) :
    ephPairing τ (geomCycleMat τ x y) realLineMat = Real.sqrt 2 * τ * ((x * y - τ) / 2) := by
  rw [geomCycleMat_eq_extCycleEquiv, ephPairing_extCycleEquiv_realLineMat]

/-- Explicit self-pairing `⟨geomCycleMat τ x y, geomCycleMat τ x y⟩_τ =
(τ (x y - τ)² - (x - y)²) / 2`. -/
theorem ephPairing_geomCycleMat_self (τ x y : ℝ) :
    ephPairing τ (geomCycleMat τ x y) (geomCycleMat τ x y) =
      (τ * (x * y - τ) ^ 2 - (x - y) ^ 2) / 2 := by
  rw [geomCycleMat_eq_extCycleEquiv, ephPairing_extCycleEquiv, ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- At `τ = 0`, `ephPairing 0 realLineMat realLineMat = 0` rather than `±1`. -/
theorem ephPairing_zero_realLineMat_self_eq_zero :
    ephPairing 0 realLineMat realLineMat = 0 ∧ ephPairing 0 realLineMat realLineMat ≠ 1 ∧
      ephPairing 0 realLineMat realLineMat ≠ -1 := by
  rw [ephPairing_realLineMat_self]; norm_num

/-- Counterexample at `τ = 1, x = -2⁻¹, y = 2 / 5` (`t = hTauParam 1 (-2⁻¹) (2 / 5) = 3 / 4`,
`0 < 1 - t² = 7 / 16` so `hTauElem ∈ subgroupH 1`, and `x ≠ y`):
`realAxisCosine 1 (geomCycleMat 1 (-2⁻¹) (2 / 5)) = -4 / √7 ≠ 4 / √7 = 1 / √|t² - 1|`. -/
theorem realAxisCosine_geomCycleMat_counterexample :
    let t := hTauParam 1 (-2⁻¹) (2 / 5)
    t = 3 / 4 ∧ 0 < 1 - 1 * t ^ 2 ∧ (-2⁻¹ : ℝ) ≠ 2 / 5 ∧
      realAxisCosine 1 (geomCycleMat 1 (-2⁻¹) (2 / 5)) = -4 / Real.sqrt 7 ∧
      (1 : ℝ) / Real.sqrt |t ^ 2 - 1| = 4 / Real.sqrt 7 ∧
      realAxisCosine 1 (geomCycleMat 1 (-2⁻¹) (2 / 5)) ≠ (1 : ℝ) / Real.sqrt |t ^ 2 - 1| := by
  intro t
  have ht_eq : t = 3 / 4 := by
    rw [show t = hTauParam 1 (-2⁻¹) (2 / 5) from rfl, hTauParam_def]; norm_num
  have ht_pos : 0 < 1 - 1 * t ^ 2 := by rw [ht_eq]; norm_num
  have hs7 : Real.sqrt 7 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hlhs : realAxisCosine 1 (geomCycleMat 1 (-2⁻¹) (2 / 5)) = -4 / Real.sqrt 7 := by
    rw [realAxisCosine_def, ephPairing_geomCycleMat_realLineMat, ephPairing_geomCycleMat_self]
    have hnum : Real.sqrt 2 * 1 * ((-2⁻¹ * (2 / 5) - 1) / 2) = -(3 / 5 : ℝ) * Real.sqrt 2 := by ring
    have hself : |(1 * (-2⁻¹ * (2 / 5) - 1) ^ 2 - (-2⁻¹ - 2 / 5) ^ 2) / 2| =
        (9 / 400 : ℝ) * (2 * 7) := by norm_num
    have hden : Real.sqrt ((9 / 400 : ℝ) * (2 * 7)) =
        (3 / 20 : ℝ) * Real.sqrt 2 * Real.sqrt 7 := by
      rw [show (9 / 400 : ℝ) = (3 / 20 : ℝ) ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), mul_assoc]
    rw [hnum, hself, hden]; field_simp [hs2, hs7]; ring
  have hrhs : (1 : ℝ) / Real.sqrt |t ^ 2 - 1| = 4 / Real.sqrt 7 := by
    rw [ht_eq, show |(3 / 4 : ℝ) ^ 2 - 1| = (1 / 4 : ℝ) ^ 2 * 7 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hs7]
  refine ⟨ht_eq, ht_pos, by norm_num, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; intro heq
  have h0 : (-4 : ℝ) = 4 := (div_left_inj₀ hs7).mp heq; norm_num at h0

/-- Sharp signed identity for `realAxisCosine τ (geomCycleMat τ x y)` for all `τ, x, y : ℝ` with
`x * y - τ ≠ 0`. -/
theorem realAxisCosine_geomCycleMat {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0) :
    realAxisCosine τ (geomCycleMat τ x y) =
      (if 0 < x * y - τ then 1 else -1) * (τ / Real.sqrt |(hTauParam τ x y) ^ 2 - τ|) := by
  rw [realAxisCosine_def, ephPairing_geomCycleMat_realLineMat, ephPairing_geomCycleMat_self]
  have hself : (τ * (x * y - τ) ^ 2 - (x - y) ^ 2) / 2 =
      -((x * y - τ) ^ 2 * 2⁻¹) * ((hTauParam τ x y) ^ 2 - τ) := by
    rw [hTauParam_def]; field_simp [hxyτ]; ring
  have habs : |(-((x * y - τ) ^ 2 * 2⁻¹)) * ((hTauParam τ x y) ^ 2 - τ)| =
      ((x * y - τ) ^ 2 * 2⁻¹) * |(hTauParam τ x y) ^ 2 - τ| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hsqrt : Real.sqrt (((x * y - τ) ^ 2 * 2⁻¹) * |(hTauParam τ x y) ^ 2 - τ|) =
      (|x * y - τ| * (Real.sqrt 2)⁻¹) * Real.sqrt |(hTauParam τ x y) ^ 2 - τ| := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_inv]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [hs2]; exact Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  rw [hself, habs, hsqrt]
  split_ifs with hpos
  · rw [abs_of_pos hpos, one_mul]
    have hnum : Real.sqrt 2 * τ * ((x * y - τ) / 2) = ((x * y - τ) * (Real.sqrt 2)⁻¹) * τ := by
      calc Real.sqrt 2 * τ * ((x * y - τ) / 2) = τ * (x * y - τ) * (Real.sqrt 2 / 2) := by ring
        _ = ((x * y - τ) * (Real.sqrt 2)⁻¹) * τ := by rw [h2]; ring
    rw [hnum, mul_div_mul_left _ _ (mul_ne_zero hxyτ (inv_ne_zero hs2))]
  · have hneg : x * y - τ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hxyτ
    rw [abs_of_neg hneg]
    have hnum : Real.sqrt 2 * τ * ((x * y - τ) / 2) =
        (-(x * y - τ) * (Real.sqrt 2)⁻¹) * (-τ) := by
      calc Real.sqrt 2 * τ * ((x * y - τ) / 2) = τ * (x * y - τ) * (Real.sqrt 2 / 2) := by ring
        _ = (-(x * y - τ) * (Real.sqrt 2)⁻¹) * (-τ) := by rw [h2]; ring
    rw [hnum, mul_div_mul_left _ _ (mul_ne_zero (neg_ne_zero.mpr hxyτ) (inv_ne_zero hs2))]; ring

/-- Whenever `0 < x * y - τ` or `τ = 0` (with `x * y - τ ≠ 0`),
`realAxisCosine τ (geomCycleMat τ x y)` equals `τ / √|(hTauParam τ x y)² - τ|` without sign flip. -/
theorem realAxisCosine_geomCycleMat_of_pos_or_zero {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0)
    (hpos : 0 < x * y - τ ∨ τ = 0) :
    realAxisCosine τ (geomCycleMat τ x y) = τ / Real.sqrt |(hTauParam τ x y) ^ 2 - τ| := by
  rw [realAxisCosine_geomCycleMat hxyτ]
  rcases hpos with hp | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_mul]
  · simp

/-- Magnitude identity `|realAxisCosine τ (geomCycleMat τ x y)| = |τ| / √|(hTauParam τ x y)² - τ|`
for all `τ, x, y : ℝ` with `x * y - τ ≠ 0`. -/
theorem abs_realAxisCosine_geomCycleMat {τ x y : ℝ} (hxyτ : x * y - τ ≠ 0) :
    |realAxisCosine τ (geomCycleMat τ x y)| = |τ| / Real.sqrt |(hTauParam τ x y) ^ 2 - τ| := by
  rw [realAxisCosine_geomCycleMat hxyτ, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsgn : |(if 0 < x * y - τ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  rw [hsgn, one_mul]

/-! ### 2. Real-Axis Intersection Angle and General Möbius Pencil Invariance -/

/-- Elliptic real-axis cosine formula `realAxisCosine (-1) (extCycleEquiv ![n, l, k, m]) =
-n / √|l² + n² - k m|`. -/
theorem realAxisCosine_neg_one_extCycleEquiv (n l k m : ℝ) :
    realAxisCosine (-1) (extCycleEquiv ![n, l, k, m]) =
      -n / Real.sqrt |l ^ 2 + n ^ 2 - k * m| := by
  rw [realAxisCosine_def, ephPairing_extCycleEquiv_realLineMat, ephPairing_extCycleEquiv,
    ephVecPairing_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hself : |(2 * -1 * n * n - 2 * l * l + k * m + m * k)| =
      2 * |l ^ 2 + n ^ 2 - k * m| := by
    rw [show 2 * -1 * n * n - 2 * l * l + k * m + m * k =
        -(2 * (l ^ 2 + n ^ 2 - k * m)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  rw [hself, Real.sqrt_mul (by positivity),
    show Real.sqrt 2 * -1 * n = Real.sqrt 2 * (-n) by ring,
    mul_div_mul_left _ _ (Real.sqrt_ne_zero'.mpr (by positivity))]

/-- At any real-axis intersection `(u, 0)` of the conic `k (u² - τ v²) - 2 l u - 2 n v + m = 0`
with `k u² - 2 l u + m = 0` and `n ≠ 0`, the discriminant `l² + n² - k m = (k u - l)² + n²` is
strictly positive, and the squared cosine `1 / (1 + ((k u - l) / n)²)` from the implicit tangent
slope `(k u - l) / n` equals `n² / (l² + n² - k m) = (realAxisCosine (-1) Q)²`. -/
theorem inv_one_add_slope_sq_eq_realAxisCosine_sq {n l k m u : ℝ}
    (hu : k * u ^ 2 - 2 * l * u + m = 0) (hn : n ≠ 0) :
    0 < l ^ 2 + n ^ 2 - k * m ∧
      1 / (1 + ((k * u - l) / n) ^ 2) = n ^ 2 / (l ^ 2 + n ^ 2 - k * m) ∧
      n ^ 2 / (l ^ 2 + n ^ 2 - k * m) =
        (realAxisCosine (-1) (extCycleEquiv ![n, l, k, m])) ^ 2 := by
  have hdisc : l ^ 2 + n ^ 2 - k * m = (k * u - l) ^ 2 + n ^ 2 := by linear_combination -k * hu
  have hpos : 0 < l ^ 2 + n ^ 2 - k * m := by rw [hdisc]; positivity
  refine ⟨hpos, ?_, ?_⟩
  · rw [hdisc]; field_simp [hn]; ring
  · rw [realAxisCosine_neg_one_extCycleEquiv, div_pow, neg_sq,
      Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos]

/-- `SL(2, ℝ)`-conjugation invariance of `realAxisCosine τ`. -/
@[grind =] theorem realAxisCosine_sl2_conj (g : SL(2, ℝ)) (τ : ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    realAxisCosine τ
        ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      realAxisCosine τ Q := by
  rw [realAxisCosine_def, realAxisCosine_def, ephPairing_sl2_conj]
  conv_lhs => rw [← sl2_conj_realLineMat g]
  rw [ephPairing_sl2_conj]

/-- Positive scalar invariance of `realAxisCosine τ` (`a > 0`), whereas negative scalars negate
it. -/
theorem realAxisCosine_smul_sign (τ : ℝ) {a : ℝ} (ha : a ≠ 0) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    realAxisCosine τ (a • Q) = (if 0 < a then 1 else -1) * realAxisCosine τ Q := by
  rw [realAxisCosine_def, realAxisCosine_def, ephPairing_smul_left, ephPairing_smul_left,
    ephPairing_smul_right, show a * (a * ephPairing τ Q Q) = a ^ 2 * ephPairing τ Q Q by ring,
    abs_mul, abs_of_nonneg (sq_nonneg a), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  split_ifs with hpos
  · rw [abs_of_pos hpos, mul_div_mul_left _ _ ha, one_mul]
  · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    rw [abs_of_neg hneg]
    have hnum : a * ephPairing τ Q realLineMat = (-a) * (-ephPairing τ Q realLineMat) := by ring
    rw [hnum, mul_div_mul_left _ _ (neg_ne_zero.mpr ha)]; ring

/-- General Möbius invariance of cycle pencils: if `C_hat` is `τ`-isotropic and `C` is
`(-1)`-orthogonal to `C_hat` with `realAxisCosine τ C = c`, then for every `g : SL(2, ℝ)`, the
conjugates `g C_hat g⁻¹` and `g C g⁻¹` remain `τ`-isotropic, `(-1)`-orthogonal, and have the same
`realAxisCosine` value `c`. -/
theorem poincare_geom_general {τ c : ℝ} {C_hat C : Matrix (Fin 2) (Fin 2) ℝ}
    (hiso : IsTauIsotropic τ C_hat) (horth : IsTauOrthogonal (-1) C_hat C)
    (hcos : realAxisCosine τ C = c) (g : SL(2, ℝ)) :
    let C_hat' :=
      (g : Matrix (Fin 2) (Fin 2) ℝ) * C_hat * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    let C' := (g : Matrix (Fin 2) (Fin 2) ℝ) * C * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    IsTauIsotropic τ C_hat' ∧ IsTauOrthogonal (-1) C_hat' C' ∧ realAxisCosine τ C' = c := by
  refine ⟨isTauIsotropic_sl2_conj g τ hiso, isTauOrthogonal_sl2_conj g (-1) horth, ?_⟩
  rw [realAxisCosine_sl2_conj, hcos]

/-- Indexed-family general Möbius pencil invariance: an entire pencil of cycles `(-1)`-orthogonal
to a `τ`-isotropic cycle `C_hat` with fixed `realAxisCosine τ` value `c` maps under any
`g : SL(2, ℝ)` to a pencil `(-1)`-orthogonal to `g C_hat g⁻¹` with the same value `c`. -/
theorem poincare_geom_general_family {ι : Sort*} {τ c : ℝ} {C_hat : Matrix (Fin 2) (Fin 2) ℝ}
    {C : ι → Matrix (Fin 2) (Fin 2) ℝ} (hiso : IsTauIsotropic τ C_hat)
    (hfam : ∀ i : ι, IsTauOrthogonal (-1) C_hat (C i) ∧ realAxisCosine τ (C i) = c)
    (g : SL(2, ℝ)) :
    let C_hat' :=
      (g : Matrix (Fin 2) (Fin 2) ℝ) * C_hat * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    IsTauIsotropic τ C_hat' ∧
      ∀ i : ι,
        IsTauOrthogonal (-1) C_hat'
          ((g : Matrix (Fin 2) (Fin 2) ℝ) * C i * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        realAxisCosine τ
          ((g : Matrix (Fin 2) (Fin 2) ℝ) * C i * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
          c :=
  ⟨isTauIsotropic_sl2_conj g τ hiso, fun i ↦
    let ⟨h1, h2⟩ := hfam i
    ⟨(poincare_geom_general hiso h1 h2 g).2.1, (poincare_geom_general hiso h1 h2 g).2.2⟩⟩

end Papers.arxiv_1507_02257
