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

import Mathlib.Tactic.Group

/-!
# Aligned Triples of Intervals and Associated One-Parameter Subgroups

This module formalizes the first half of Section 6 of Vladimir V. Kisil, "Poincaré Extension of
Möbius Transformations" (`arXiv:1507.02257`), under standard Lean axioms: aligned triples of
projective intervals on $\mathbb{R}\mathrm{P}^1$, the canonical endpoint Möbius transformation
$\phi_{XY} \in \mathrm{PSL}(2, \mathbb{R})$, existence and reparametrization uniqueness of the
continuous one-parameter subgroup of $\mathrm{SL}(2, \mathbb{R})$ passing through any non-identity
element of $\mathrm{PSL}(2, \mathbb{R})$, and the existence and uniqueness of the one-parameter
subgroup transporting an aligned triple of non-degenerate intervals both when $\phi_{XY}$ has at
most one fixed point and (via cycle-reflected dashed and double-dashed intervals) when $\phi_{XY}$
has two real fixed points $x < y$.

## Main declarations

* `Papers.«arxiv-1507.02257».IsAlignedTriple`, `Papers.«arxiv-1507.02257».isAlignedTriple_iff`,
  `Papers.«arxiv-1507.02257».isAlignedTriple_iff_orient`,
  `Papers.«arxiv-1507.02257».isAlignedTriple_ofReal_iff`,
  `Papers.«arxiv-1507.02257».alignedPhi`, `Papers.«arxiv-1507.02257».eq_alignedPhi_iff`:
  aligned triples of projective intervals, orientation and affine polynomial criteria, diagonal
  $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{PSL}(2, \mathbb{R})$ invariance, and the canonical
  endpoint transformation $\phi_{XY}$.
* `Papers.«arxiv-1507.02257».continuousMonoidHom_range_eq_iff`,
  `Papers.«arxiv-1507.02257».exists_continuousMonoidHom_of_psl_ne_one`,
  `Papers.«arxiv-1507.02257».pslOneParamSubgroup`,
  `Papers.«arxiv-1507.02257».pslOneParamSubgroup_conj`: reparametrization equivalence for
  nontrivial continuous one-parameter subgroups of $\mathrm{SL}(2, \mathbb{R})$ with equal range,
  existence and uniqueness of the continuous one-parameter subgroup through any non-identity
  $\gamma \in \mathrm{PSL}(2, \mathbb{R})$, and conjugation equivariance.
* `Papers.«arxiv-1507.02257».alignedTriple_oneParam_of_ncard_fixedPoints_le_one`,
  `Papers.«arxiv-1507.02257».dashedInterval`, `Papers.«arxiv-1507.02257».doubleDashedInterval`,
  `Papers.«arxiv-1507.02257».alignedTriple_oneParam_of_two_fixedPoints`,
  `Papers.«arxiv-1507.02257».tripleSubgroup`, `Papers.«arxiv-1507.02257».tripleSubgroup_sl2_smul`:
  existence and reparametrization uniqueness of the one-parameter subgroup transporting an aligned
  triple of non-degenerate intervals (directly when $\phi_{XY}$ has at most one fixed point and on
  dashed and double-dashed intervals when $\phi_{XY}$ fixes $x < y$), together with the canonical
  subgroup `tripleSubgroup` and its $\mathrm{SL}(2, \mathbb{R})$ conjugation covariance.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 6, Definition 11 (lines 1257–1262): `IsAlignedTriple`,
  `isAlignedTriple_iff`, `isAlignedTriple_iff_orient`, `isAlignedTriple_ofReal_iff`,
  `isAlignedTriple_swap`, `isAlignedTriple_sl2_smul`, `isAlignedTriple_psl_smul`, `alignedPhi`,
  `eq_alignedPhi_iff`, `alignedPhi_ne_one_of_first_ne`.
* Section 6, Proposition 12 (lines 1265–1323): `continuousMonoidHom_range_eq_iff`,
  `exists_continuousMonoidHom_of_psl_ne_one`, `pslOneParamSubgroup`, `mem_pslOneParamSubgroup_iff`,
  `pslOneParamSubgroup_conj`, `alignedTriple_oneParam_of_ncard_fixedPoints_le_one`,
  `dashedInterval`, `doubleDashedInterval`, `alignedTriple_oneParam_of_two_fixedPoints`,
  `tripleSubgroup`, `tripleSubgroup_sl2_smul`.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Aligned Triples of Intervals and Canonical Endpoint Transformation -/

/-- Three ordered projective endpoint pairs `p₁, p₂, p₃` on `ℙ ℝ (Fin 2 → ℝ)` form an aligned
triple of intervals if the left-endpoint triple `(p₁.1, p₂.1, p₃.1)` and right-endpoint triple
`(p₁.2, p₂.2, p₃.2)` are non-degenerate and share the same circular orientation. -/
def IsAlignedTriple (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 ≠ 0 ∧
    Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 = Projectivization.tripleOrient p₁.2 p₂.2 p₃.2

theorem isAlignedTriple_def (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    IsAlignedTriple p₁ p₂ p₃ =
      (Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 ≠ 0 ∧
        Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 =
          Projectivization.tripleOrient p₁.2 p₂.2 p₃.2) := by rfl

@[simp, grind =] theorem isAlignedTriple_iff (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    IsAlignedTriple p₁ p₂ p₃ ↔
      Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 ≠ 0 ∧
        Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 =
          Projectivization.tripleOrient p₁.2 p₂.2 p₃.2 := Iff.rfl

/-- Characterization of `IsAlignedTriple` as simultaneous positive or simultaneous negative
orientation of the left-endpoint and right-endpoint triples. -/
theorem isAlignedTriple_iff_orient (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    IsAlignedTriple p₁ p₂ p₃ ↔
      (IsPositivelyOriented p₁.1 p₂.1 p₃.1 ∧ IsPositivelyOriented p₁.2 p₂.2 p₃.2) ∨
        (IsNegativelyOriented p₁.1 p₂.1 p₃.1 ∧ IsNegativelyOriented p₁.2 p₂.2 p₃.2) := by
  rw [isAlignedTriple_iff, isPositivelyOriented_iff, isPositivelyOriented_iff,
    isNegativelyOriented_iff, isNegativelyOriented_iff]
  generalize Projectivization.tripleOrient p₁.1 p₂.1 p₃.1 = s₁
  generalize Projectivization.tripleOrient p₁.2 p₂.2 p₃.2 = s₂
  fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- In any aligned triple `(p₁, p₂, p₃)`, both `(p₁.1, p₂.1, p₃.1)` and `(p₁.2, p₂.2, p₃.2)`
consist of pairwise distinct projective points. -/
theorem isAlignedTriple_ne {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
    (h : IsAlignedTriple p₁ p₂ p₃) :
    (p₁.1 ≠ p₂.1 ∧ p₂.1 ≠ p₃.1 ∧ p₃.1 ≠ p₁.1) ∧
      (p₁.2 ≠ p₂.2 ∧ p₂.2 ≠ p₃.2 ∧ p₃.2 ≠ p₁.2) := by
  rcases (isAlignedTriple_iff_orient p₁ p₂ p₃).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨isPositivelyOriented_ne h₁, isPositivelyOriented_ne h₂⟩
  · exact ⟨isNegativelyOriented_ne h₁, isNegativelyOriented_ne h₂⟩

/-- Affine polynomial criterion for `IsAlignedTriple` on finite real endpoints:
`([x₁, y₁], [x₂, y₂], [x₃, y₃])` is aligned iff the product of Vandermonde cyclic differences
`((x₁ - x₂)(x₂ - x₃)(x₃ - x₁)) * ((y₁ - y₂)(y₂ - y₃)(y₃ - y₁))` is strictly positive. -/
theorem isAlignedTriple_ofReal_iff (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    IsAlignedTriple (Projectivization.ofReal x₁, Projectivization.ofReal y₁)
      (Projectivization.ofReal x₂, Projectivization.ofReal y₂)
      (Projectivization.ofReal x₃, Projectivization.ofReal y₃) ↔
      0 < ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) * ((y₁ - y₂) * (y₂ - y₃) * (y₃ - y₁)) := by
  have hneg (a b c : ℝ) :
      IsNegativelyOriented (Projectivization.ofReal a) (Projectivization.ofReal b)
        (Projectivization.ofReal c) ↔ (a - b) * (b - c) * (c - a) < 0 := by
    rw [← isPositivelyOriented_swap_12_iff, isPositivelyOriented_ofReal_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [isAlignedTriple_iff_orient]
  simp only [isPositivelyOriented_ofReal_iff, hneg]
  exact mul_pos_iff.symm

/-- Endpoint-swap symmetry: reversing all three intervals simultaneously preserves alignment. -/
theorem isAlignedTriple_swap (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    IsAlignedTriple p₁.swap p₂.swap p₃.swap ↔ IsAlignedTriple p₁ p₂ p₃ := by
  simp only [isAlignedTriple_iff, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2.symm⟩⟩

/-- Diagonal `PSL(2, ℝ)` action invariance of `IsAlignedTriple`. -/
theorem isAlignedTriple_psl_smul (γ : PSL(2, ℝ))
    (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    IsAlignedTriple (γ • p₁) (γ • p₂) (γ • p₃) ↔ IsAlignedTriple p₁ p₂ p₃ := by
  simp only [isAlignedTriple_iff, Prod.smul_fst, Prod.smul_snd,
    Projectivization.tripleOrient_psl_smul]

/-- Diagonal `SL(2, ℝ)` action invariance of `IsAlignedTriple`. -/
theorem isAlignedTriple_sl2_smul (g : SL(2, ℝ))
    (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    IsAlignedTriple (g • p₁) (g • p₂) (g • p₃) ↔ IsAlignedTriple p₁ p₂ p₃ := by
  have hs (p : ℙ ℝ (Fin 2 → ℝ)) : g • p = (g : PSL(2, ℝ)) • p :=
    (Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk g p).symm
  simp only [isAlignedTriple_iff, Prod.smul_fst, Prod.smul_snd, hs,
    Projectivization.tripleOrient_psl_smul]

/-- Canonical Möbius transformation `φ_{XY} ∈ PSL(2, ℝ)` sending the left endpoints
`(p₁.1, p₂.1, p₃.1)` of an aligned triple of intervals to the right endpoints
`(p₁.2, p₂.2, p₃.2)`. -/
noncomputable def alignedPhi (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) : PSL(2, ℝ) :=
  phiXY p₁.1 p₂.1 p₃.1 p₁.2 p₂.2 p₃.2 ((isAlignedTriple_iff p₁ p₂ p₃).mp h)

theorem alignedPhi_def (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) :
    alignedPhi p₁ p₂ p₃ h =
      phiXY p₁.1 p₂.1 p₃.1 p₁.2 p₂.2 p₃.2 ((isAlignedTriple_iff p₁ p₂ p₃).mp h) := by rfl

/-- Specification of `alignedPhi`: it maps `p_j.1` to `p_j.2` for `j = 1, 2, 3`. -/
theorem alignedPhi_spec (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) :
    alignedPhi p₁ p₂ p₃ h • p₁.1 = p₁.2 ∧
      alignedPhi p₁ p₂ p₃ h • p₂.1 = p₂.2 ∧
      alignedPhi p₁ p₂ p₃ h • p₃.1 = p₃.2 :=
  phiXY_spec p₁.1 p₂.1 p₃.1 p₁.2 p₂.2 p₃.2 ((isAlignedTriple_iff p₁ p₂ p₃).mp h)

@[simp, grind =] theorem alignedPhi_smul_first (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) :
    alignedPhi p₁ p₂ p₃ h • p₁.1 = p₁.2 := (alignedPhi_spec p₁ p₂ p₃ h).1

@[simp, grind =] theorem alignedPhi_smul_second (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) :
    alignedPhi p₁ p₂ p₃ h • p₂.1 = p₂.2 := (alignedPhi_spec p₁ p₂ p₃ h).2.1

@[simp, grind =] theorem alignedPhi_smul_third (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) :
    alignedPhi p₁ p₂ p₃ h • p₃.1 = p₃.2 := (alignedPhi_spec p₁ p₂ p₃ h).2.2

/-- Uniqueness characterization of `alignedPhi` among all elements of `PSL(2, ℝ)`. -/
theorem eq_alignedPhi_iff {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
    (h : IsAlignedTriple p₁ p₂ p₃) {φ : PSL(2, ℝ)} :
    φ = alignedPhi p₁ p₂ p₃ h ↔ φ • p₁.1 = p₁.2 ∧ φ • p₂.1 = p₂.2 ∧ φ • p₃.1 = p₃.2 :=
  eq_phiXY_iff ((isAlignedTriple_iff p₁ p₂ p₃).mp h)

/-- If the first interval is non-degenerate (`p₁.1 ≠ p₁.2`), then `alignedPhi p₁ p₂ p₃ h ≠ 1`. -/
theorem alignedPhi_ne_one_of_first_ne {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
    (h : IsAlignedTriple p₁ p₂ p₃) (hp₁ : p₁.1 ≠ p₁.2) :
    alignedPhi p₁ p₂ p₃ h ≠ 1 := by
  intro heq
  have h1 := alignedPhi_smul_first p₁ p₂ p₃ h
  rw [heq, one_smul] at h1
  exact hp₁ h1

/-- Conjugation equivariance of `alignedPhi` under the diagonal `PSL(2, ℝ)` action. -/
theorem alignedPhi_psl_smul (γ : PSL(2, ℝ))
    {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)} (h : IsAlignedTriple p₁ p₂ p₃)
    (h' : IsAlignedTriple (γ • p₁) (γ • p₂) (γ • p₃) :=
      (isAlignedTriple_psl_smul γ p₁ p₂ p₃).mpr h) :
    alignedPhi (γ • p₁) (γ • p₂) (γ • p₃) h' = γ * alignedPhi p₁ p₂ p₃ h * γ⁻¹ := by
  symm
  rw [eq_alignedPhi_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Prod.smul_fst, Prod.smul_snd, mul_smul]

/-- Conjugation equivariance of `alignedPhi` under the diagonal `SL(2, ℝ)` action. -/
theorem alignedPhi_sl2_smul (g : SL(2, ℝ))
    {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)} (h : IsAlignedTriple p₁ p₂ p₃)
    (h' : IsAlignedTriple (g • p₁) (g • p₂) (g • p₃) :=
      (isAlignedTriple_sl2_smul g p₁ p₂ p₃).mpr h) :
    alignedPhi (g • p₁) (g • p₂) (g • p₃) h' =
      (g : PSL(2, ℝ)) * alignedPhi p₁ p₂ p₃ h * (g : PSL(2, ℝ))⁻¹ := by
  symm
  rw [eq_alignedPhi_iff]
  have hs (p : ℙ ℝ (Fin 2 → ℝ)) : g • p = (g : PSL(2, ℝ)) • p :=
    (Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk g p).symm
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Prod.smul_fst, Prod.smul_snd, hs, mul_smul]

/-! ### 2. Unique One-Parameter Subgroup of a Non-Identity Möbius Transformation -/

private noncomputable def conjContinuousMonoidHom (g : SL(2, ℝ))
    (ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) :
    ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun x := g * ψ x * g⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; group
  continuous_toFun := (continuous_const.mul ψ.continuous).mul continuous_const

private noncomputable def reparamContinuousMonoidHom
    (ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (c : ℝ) :
    ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun x := ψ (Multiplicative.ofAdd (c * Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, mul_add, ofAdd_add, map_mul]
  continuous_toFun :=
    ψ.continuous.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd))

private lemma continuousMonoidHom_ne_one_iff
    (ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) :
    ψ ≠ 1 ↔ ∃ t : Multiplicative ℝ, ψ t ≠ 1 := by
  rw [ne_eq, DFunLike.ext_iff, not_forall]; rfl

private lemma exists_beta_ne_zero_exp_smul {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0) :
    ∃ t₀ α β : ℝ, β ≠ 0 ∧
      NormedSpace.exp (t₀ • X) = α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • X := by
  rcases lt_trichotomy X.det 0 with hneg | hzero | hpos
  · set r : ℝ := Real.sqrt (-X.det)
    have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    have hsh : 0 < Real.sinh 1 := by
      rw [Real.sinh_eq, Real.exp_neg]
      have h1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      linarith [inv_lt_one_of_one_lt₀ h1]
    refine ⟨r⁻¹, Real.cosh 1, Real.sinh 1 / r, div_ne_zero hsh.ne' hr.ne', ?_⟩
    simpa [r, mul_inv_cancel₀ hr.ne'] using exp_smul_of_trace_eq_zero_of_det_neg hX hneg r⁻¹
  · exact ⟨1, 1, 1, one_ne_zero,
      by simpa [one_smul] using exp_smul_of_trace_eq_zero_of_det_eq_zero hX hzero 1⟩
  · set r : ℝ := Real.sqrt X.det
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    refine ⟨Real.pi / 2 / r, 0, 1 / r, div_ne_zero one_ne_zero hr.ne', ?_⟩
    have hexp := exp_smul_of_trace_eq_zero_of_det_pos hX hpos (Real.pi / 2 / r)
    rw [mul_div_cancel₀ _ hr.ne', Real.cos_pi_div_two, Real.sin_pi_div_two] at hexp
    simpa [r] using hexp

private lemma exp_smul_genH {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ)) (u : ℝ) :
    NormedSpace.exp (u • Matrix.of ![![(0 : ℝ), τ], ![1, 0]]) =
      (homH τ (Multiplicative.ofAdd u) : Matrix (Fin 2) (Fin 2) ℝ) := by
  set Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), τ], ![1, 0]]
  have hY : Y.trace = 0 := by rw [Matrix.trace_fin_two]; simp [Y]
  rcases hτ with rfl | rfl | rfl
  · have hdet : Y.det = 1 := by rw [Matrix.det_fin_two]; norm_num [Y]
    rw [exp_smul_of_trace_eq_zero_of_det_pos hY (by linarith) u, hdet, Real.sqrt_one, one_mul,
      div_one, homH_neg_one, homK_apply, coe_matK]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  · have hdet : Y.det = 0 := by rw [Matrix.det_fin_two]; norm_num [Y]
    rw [exp_smul_of_trace_eq_zero_of_det_eq_zero hY hdet u, homH_zero, homNPrime_apply,
      coe_matNPrime]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  · have hdet : Y.det = -1 := by rw [Matrix.det_fin_two]; norm_num [Y]
    rw [exp_smul_of_trace_eq_zero_of_det_neg hY (by linarith) u, hdet, neg_neg, Real.sqrt_one,
      one_mul, div_one, homH_one, homAPrime_apply, coe_matAPrime]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y]

private lemma subgroupH_le_subgroupHFull_of_mem {τ : ℝ} (hτ : τ ∈ ({-1, 0, 1} : Set ℝ)) :
    subgroupH τ ≤ subgroupHFull τ := by
  intro g hg; rcases hτ with rfl | rfl | rfl
  · rwa [subgroupH_neg_one, subgroupK_eq_subgroupHFull_neg_one] at hg
  · rw [subgroupH_zero] at hg; exact (mem_subgroupNPrime_iff_mem_subgroupHFull_zero_pos.mp hg).1
  · rw [subgroupH_one] at hg; exact (mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos.mp hg).1

/-- Two nontrivial continuous one-parameter subgroups `ψ₁, ψ₂` of `SL(2, ℝ)` have the same subgroup
range if and only if they differ by a nonzero real reparametrization `t ↦ c * t`. -/
theorem continuousMonoidHom_range_eq_iff
    {ψ₁ ψ₂ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1) :
    ψ₁.toMonoidHom.range = ψ₂.toMonoidHom.range ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℝ,
        ψ₂ (Multiplicative.ofAdd t) = ψ₁ (Multiplicative.ofAdd (c * t)) := by
  constructor
  · intro hrange
    obtain ⟨τ, hτ, g, c₁, hc₁, hconj₁⟩ :=
      exists_conj_homH_of_nontrivial ((continuousMonoidHom_ne_one_iff ψ₁).mp hψ₁)
    let φ₂ := conjContinuousMonoidHom g⁻¹ ψ₂
    have hmem (t : ℝ) : φ₂ (Multiplicative.ofAdd t) ∈ subgroupHFull τ := by
      apply subgroupH_le_subgroupHFull_of_mem hτ
      have hr₂ : ψ₂ (Multiplicative.ofAdd t) ∈ ψ₁.toMonoidHom.range :=
        hrange ▸ ⟨Multiplicative.ofAdd t, rfl⟩
      obtain ⟨x, hx⟩ := hr₂
      change ψ₁ x = ψ₂ (Multiplicative.ofAdd t) at hx
      rw [← ofAdd_toAdd x, hconj₁] at hx
      change g⁻¹ * ψ₂ (Multiplicative.ofAdd t) * (g⁻¹)⁻¹ ∈ subgroupH τ
      rw [← hx, ← homH_range τ]
      refine ⟨Multiplicative.ofAdd (c₁ * Multiplicative.toAdd x), ?_⟩
      change homH τ _ = g⁻¹ * (g * homH τ _ * g⁻¹) * (g⁻¹)⁻¹; group
    obtain ⟨X, ⟨hX, hφ₂eq⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom φ₂
    obtain ⟨t₀, α, β, hβ, hexp⟩ := exists_beta_ne_zero_exp_smul hX
    have ht₀ := (mem_subgroupHFull_iff).mp (hφ₂eq ▸ hmem t₀)
    have hdiag : (NormedSpace.exp (t₀ • X)) 0 0 = (NormedSpace.exp (t₀ • X)) 1 1 := ht₀.1
    have hoff : (NormedSpace.exp (t₀ • X)) 0 1 = τ * (NormedSpace.exp (t₀ • X)) 1 0 := ht₀.2
    rw [hexp] at hdiag hoff
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero,
      zero_add] at hdiag hoff
    have hX11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at hX; linarith
    have hX00 : X 0 0 = 0 := by
      have hsub : β * (X 0 0 - X 1 1) = 0 := by linarith
      linarith [sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hβ)]
    have hX01 : X 0 1 = τ * X 1 0 := by
      have hsub : β * (X 0 1 - τ * X 1 0) = 0 := by linear_combination hoff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hβ)
    set b : ℝ := X 1 0
    have hXmat : X = b • Matrix.of ![![(0 : ℝ), τ], ![1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b, hX00, hX11, hX01, mul_comm]
    have hb_ne : b ≠ 0 := by
      intro hb0
      obtain ⟨x, hx⟩ := (continuousMonoidHom_ne_one_iff ψ₂).mp hψ₂
      apply hx
      have hX0 : X = 0 := by rw [hXmat, hb0, zero_smul]
      have hφ1 : φ₂ x = 1 := by
        rw [← ofAdd_toAdd x, hφ₂eq]
        exact Subtype.ext (by rw [coe_sl2ExpHom, hX0]; simp)
      have hinv : g * φ₂ x * g⁻¹ = ψ₂ x := by
        change g * (g⁻¹ * ψ₂ x * (g⁻¹)⁻¹) * g⁻¹ = ψ₂ x; group
      rw [← hinv, hφ1]; group
    refine ⟨b / c₁, div_ne_zero hb_ne hc₁, fun t ↦ ?_⟩
    have hφ₂_val : φ₂ (Multiplicative.ofAdd t) = homH τ (Multiplicative.ofAdd (b * t)) := by
      rw [hφ₂eq]; apply Subtype.ext
      rw [coe_sl2ExpHom, hXmat, smul_smul, mul_comm t b, exp_smul_genH hτ (b * t)]
    have hψ₂_val : ψ₂ (Multiplicative.ofAdd t) = g * φ₂ (Multiplicative.ofAdd t) * g⁻¹ := by
      change ψ₂ (Multiplicative.ofAdd t) = g * (g⁻¹ * ψ₂ _ * (g⁻¹)⁻¹) * g⁻¹; group
    rw [hψ₂_val, hφ₂_val, hconj₁ (b / c₁ * t), show c₁ * (b / c₁ * t) = b * t by field_simp [hc₁]]
  · rintro ⟨c, hc, hrep⟩
    ext m; simp only [MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨Multiplicative.ofAdd (c⁻¹ * Multiplicative.toAdd x), ?_⟩
      change ψ₂ _ = ψ₁ x; rw [hrep, mul_inv_cancel_left₀ hc, ofAdd_toAdd]
    · rintro ⟨y, rfl⟩
      refine ⟨Multiplicative.ofAdd (c * Multiplicative.toAdd y), ?_⟩
      change ψ₁ _ = ψ₂ y; rw [← hrep, ofAdd_toAdd]

private lemma generator_comm_of_hom_comm {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {m : SL(2, ℝ)} (hcomm : ∀ t : ℝ,
      (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) * (m : Matrix (Fin 2) (Fin 2) ℝ) =
        (m : Matrix (Fin 2) (Fin 2) ℝ) * (φ (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, ∃ hX : X.trace = 0, φ = sl2ExpHom X hX ∧
      X * (m : Matrix (Fin 2) (Fin 2) ℝ) = (m : Matrix (Fin 2) (Fin 2) ℝ) * X := by
  obtain ⟨X, ⟨hX, hφ⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom φ
  obtain ⟨t₀, α, β, hβ, hexp⟩ := exists_beta_ne_zero_exp_smul hX
  refine ⟨X, hX, hφ, ?_⟩
  have hc := hcomm t₀
  rw [hφ, coe_sl2ExpHom, hexp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hc
  have hsub :
      β • (X * (m : Matrix (Fin 2) (Fin 2) ℝ) - (m : Matrix (Fin 2) (Fin 2) ℝ) * X) = 0 := by
    ext i j; have hij := congrFun (congrFun hc i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij ⊢
    linarith
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hβ)

private lemma exp_smul_genA (u : ℝ) :
    NormedSpace.exp (u • Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]) =
      (matA u : Matrix (Fin 2) (Fin 2) ℝ) := by
  set Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]
  have hY : Y.trace = 0 := by rw [Matrix.trace_fin_two]; norm_num [Y]
  have hdet : Y.det = -1 := by rw [Matrix.det_fin_two]; norm_num [Y]
  rw [exp_smul_of_trace_eq_zero_of_det_neg hY (by linarith) u, hdet, neg_neg, Real.sqrt_one,
    one_mul, div_one, coe_matA]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Real.cosh_eq, Real.sinh_eq] <;> ring

private lemma exp_smul_genN (u : ℝ) :
    NormedSpace.exp (u • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) =
      (matN u : Matrix (Fin 2) (Fin 2) ℝ) := by
  set Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have hY : Y.trace = 0 := by rw [Matrix.trace_fin_two]; norm_num [Y]
  have hdet : Y.det = 0 := by rw [Matrix.det_fin_two]; norm_num [Y]
  rw [exp_smul_of_trace_eq_zero_of_det_eq_zero hY hdet u, coe_matN]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Y]

private lemma exp_smul_genK (u : ℝ) :
    NormedSpace.exp (u • Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) =
      (matK u : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa [homH_neg_one, homK_apply] using exp_smul_genH (τ := -1) (by simp) u

private lemma exists_oneParam_eval_one_of_psl (γ : PSL(2, ℝ)) :
    ∃ ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
      (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = γ := by
  induction γ using QuotientGroup.induction_on with | H g₀ =>
  let g : SL(2, ℝ) := if 0 ≤ (g₀ : Matrix (Fin 2) (Fin 2) ℝ).trace then g₀ else -g₀
  have hg_mk : (g : PSL(2, ℝ)) = (g₀ : PSL(2, ℝ)) := by
    dsimp [g]; split_ifs with h0
    · rfl
    · exact Matrix.ProjectiveSpecialLinearGroup.mk_neg g₀
  have hg_tr : 0 ≤ (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    dsimp [g]; split_ifs with h0
    · exact h0
    · change 0 ≤ (-(g₀ : Matrix (Fin 2) (Fin 2) ℝ)).trace; rw [Matrix.trace_neg]; linarith
  rcases lt_trichotomy (g : Matrix (Fin 2) (Fin 2) ℝ).trace 2 with hlt | heq | hgt
  · have habs : |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
      rw [abs_of_nonneg hg_tr]; exact hlt
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupK_iff_trace g).mpr (Or.inl habs)
    obtain ⟨u, hu⟩ := mem_subgroupK_iff.mp hh
    refine ⟨conjContinuousMonoidHom h⁻¹ (reparamContinuousMonoidHom homK u), ?_⟩
    have h1 : h⁻¹ * matK (u * 1) * (h⁻¹)⁻¹ = g := by rw [mul_one, hu]; group
    exact (congrArg (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) h1).trans hg_mk
  · obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupN_iff_trace g).mpr heq
    obtain ⟨u, hu⟩ := mem_subgroupN_iff.mp hh
    refine ⟨conjContinuousMonoidHom h⁻¹ (reparamContinuousMonoidHom homN u), ?_⟩
    have h1 : h⁻¹ * matN (u * 1) * (h⁻¹)⁻¹ = g := by rw [mul_one, hu]; group
    exact (congrArg (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) h1).trans hg_mk
  · obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupA_iff_trace g).mpr (Or.inl hgt)
    obtain ⟨u, hu⟩ := mem_subgroupA_iff.mp hh
    refine ⟨conjContinuousMonoidHom h⁻¹ (reparamContinuousMonoidHom homA u), ?_⟩
    have h1 : h⁻¹ * matA (u * 1) * (h⁻¹)⁻¹ = g := by rw [mul_one, hu]; group
    exact (congrArg (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) h1).trans hg_mk

private lemma reparam_of_generator_comm_ank {ψ ψ' : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {g : SL(2, ℝ)} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hcase : (∀ t : ℝ, ψ (Multiplicative.ofAdd t) = g * matA (c₀ * t) * g⁻¹) ∨
      (∀ t : ℝ, ψ (Multiplicative.ofAdd t) = g * matN (c₀ * t) * g⁻¹) ∨
      (∀ t : ℝ, ψ (Multiplicative.ofAdd t) = g * matK (c₀ * t) * g⁻¹))
    (hm_psl_ne : ((g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) : PSL(2, ℝ)) ≠ 1)
    {X' : Matrix (Fin 2) (Fin 2) ℝ} (hX' : X'.trace = 0)
    (hφ'eq : conjContinuousMonoidHom g⁻¹ ψ' = sl2ExpHom X' hX')
    (hX'comm : X' * ((g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * X') :
    ∃ d : ℝ, ∀ t : ℝ, ψ' (Multiplicative.ofAdd t) = ψ (Multiplicative.ofAdd (d * t)) := by
  let φ' := conjContinuousMonoidHom g⁻¹ ψ'
  let m : SL(2, ℝ) := g⁻¹ * ψ (Multiplicative.ofAdd 1) * g
  have hX'11 : X' 1 1 = -X' 0 0 := by rw [Matrix.trace_fin_two] at hX'; linarith
  have hψ't (t : ℝ) : ψ' (Multiplicative.ofAdd t) = g * φ' (Multiplicative.ofAdd t) * g⁻¹ := by
    change ψ' _ = g * (g⁻¹ * ψ' _ * (g⁻¹)⁻¹) * g⁻¹; group
  rcases hcase with hA | hN | hK
  · have hm_eq : m = matA c₀ := by dsimp [m]; rw [hA 1, mul_one]; group
    rw [show (g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) = m from rfl, hm_eq,
      coe_matA] at hX'comm
    have hexp_ne : Real.exp (-c₀) ≠ Real.exp c₀ :=
      Real.exp_injective.ne (fun h ↦ hc₀ (by linarith))
    have h01 := congrFun (congrFun hX'comm 0) 1
    have h10 := congrFun (congrFun hX'comm 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add] at h01 h10
    have hX'01 : X' 0 1 = 0 :=
      (mul_eq_zero.mp (show (Real.exp c₀ - Real.exp (-c₀)) * X' 0 1 = 0 by
        linear_combination h01)).resolve_left (sub_ne_zero.mpr hexp_ne.symm)
    have hX'10 : X' 1 0 = 0 :=
      (mul_eq_zero.mp (show (Real.exp (-c₀) - Real.exp c₀) * X' 1 0 = 0 by
        linear_combination h10)).resolve_left (sub_ne_zero.mpr hexp_ne)
    set a : ℝ := -X' 0 0
    have hX'mat : X' = a • Matrix.of ![![(-1 : ℝ), 0], ![0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, hX'01, hX'10, hX'11]
    refine ⟨a / c₀, fun t ↦ ?_⟩
    have hφ't : φ' (Multiplicative.ofAdd t) = matA (a * t) := by
      rw [show φ' = _ from hφ'eq]; apply Subtype.ext
      rw [coe_sl2ExpHom, hX'mat, smul_smul, mul_comm t a, exp_smul_genA (a * t)]
    rw [hψ't, hφ't, hA (a / c₀ * t), show c₀ * (a / c₀ * t) = a * t by field_simp [hc₀]]
  · have hm_eq : m = matN c₀ := by dsimp [m]; rw [hN 1, mul_one]; group
    rw [show (g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) = m from rfl, hm_eq,
      coe_matN] at hX'comm
    have h00 := congrFun (congrFun hX'comm 0) 0
    have h01 := congrFun (congrFun hX'comm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, mul_one, mul_zero, one_mul, add_zero] at h00 h01
    have hX'10 : X' 1 0 = 0 :=
      (mul_eq_zero.mp (show c₀ * X' 1 0 = 0 by linear_combination -h00)).resolve_left hc₀
    have hX'00 : X' 0 0 = 0 := by
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp
        (show c₀ * (X' 0 0 - X' 1 1) = 0 by linear_combination h01)).resolve_left hc₀)
      linarith
    set a : ℝ := X' 0 1
    have hX'mat : X' = a • Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, hX'00, hX'10, hX'11]
    refine ⟨a / c₀, fun t ↦ ?_⟩
    have hφ't : φ' (Multiplicative.ofAdd t) = matN (a * t) := by
      rw [show φ' = _ from hφ'eq]; apply Subtype.ext
      rw [coe_sl2ExpHom, hX'mat, smul_smul, mul_comm t a, exp_smul_genN (a * t)]
    rw [hψ't, hφ't, hN (a / c₀ * t), show c₀ * (a / c₀ * t) = a * t by field_simp [hc₀]]
  · have hm_eq : m = matK c₀ := by dsimp [m]; rw [hK 1, mul_one]; group
    have hsin : Real.sin c₀ ≠ 0 := by
      intro hs0
      have hc2 : Real.cos c₀ ^ 2 = 1 := by
        have hsq := Real.cos_sq_add_sin_sq c₀; rw [hs0] at hsq; linarith
      apply hm_psl_ne
      rw [show (g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) = m from rfl, hm_eq]
      rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
      · rw [show matK c₀ = 1 from Subtype.ext (by
          rw [coe_matK, hc1, hs0]; ext i j; fin_cases i <;> fin_cases j <;> simp),
          QuotientGroup.mk_one]
      · rw [show matK c₀ = -1 from Subtype.ext (by
          rw [coe_matK, hcm1, hs0]; ext i j; fin_cases i <;> fin_cases j <;> simp),
          Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
    rw [show (g⁻¹ * ψ (Multiplicative.ofAdd 1) * g : SL(2, ℝ)) = m from rfl, hm_eq,
      coe_matK] at hX'comm
    have h00 := congrFun (congrFun hX'comm 0) 0
    have h01 := congrFun (congrFun hX'comm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at h00 h01
    have hX'00 : X' 0 0 = 0 := by
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp
        (show Real.sin c₀ * (X' 1 1 - X' 0 0) = 0 by linear_combination h01)).resolve_left hsin)
      linarith
    have hX'01 : X' 0 1 = -X' 1 0 := by
      linarith [(mul_eq_zero.mp
        (show Real.sin c₀ * (X' 0 1 + X' 1 0) = 0 by linear_combination h00)).resolve_left hsin]
    set a : ℝ := X' 1 0
    have hX'mat : X' = a • Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, hX'00, hX'01, hX'11]
    refine ⟨a / c₀, fun t ↦ ?_⟩
    have hφ't : φ' (Multiplicative.ofAdd t) = matK (a * t) := by
      rw [show φ' = _ from hφ'eq]; apply Subtype.ext
      rw [coe_sl2ExpHom, hX'mat, smul_smul, mul_comm t a, exp_smul_genK (a * t)]
    rw [hψ't, hφ't, hK (a / c₀ * t), show c₀ * (a / c₀ * t) = a * t by field_simp [hc₀]]

/-- Every non-identity Möbius transformation `γ : PSL(2, ℝ)` lies at parameter `1` on a continuous
one-parameter subgroup `ψ` of `SL(2, ℝ)`, and any continuous one-parameter subgroup `ψ'` passing
through `γ` at any real parameter `s` satisfies `s ≠ 0`, shares the same subgroup range as `ψ`,
and is a nonzero real reparametrization of `ψ`. -/
theorem exists_continuousMonoidHom_of_psl_ne_one {γ : PSL(2, ℝ)} (hγ : γ ≠ 1) :
    ∃ ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
      (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = γ ∧
        ∀ (ψ' : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (s : ℝ),
          (ψ' (Multiplicative.ofAdd s) : PSL(2, ℝ)) = γ →
            s ≠ 0 ∧ ψ'.toMonoidHom.range = ψ.toMonoidHom.range ∧
              ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℝ,
                ψ' (Multiplicative.ofAdd t) = ψ (Multiplicative.ofAdd (c * t)) := by
  obtain ⟨ψ, hψ1⟩ := exists_oneParam_eval_one_of_psl γ
  have hψ_ne1 : ψ (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h1; rw [h1, QuotientGroup.mk_one] at hψ1; exact hγ hψ1.symm
  obtain ⟨g, c₀, hc₀, hcase⟩ := exists_conj_homANK_of_nontrivial ⟨Multiplicative.ofAdd 1, hψ_ne1⟩
  refine ⟨ψ, hψ1, fun ψ' s hs ↦ ?_⟩
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [ofAdd_zero, map_one, QuotientGroup.mk_one] at hs; exact hγ hs.symm
  have hψ'_ne1 : ψ' (Multiplicative.ofAdd s) ≠ 1 := by
    intro h1; rw [h1, QuotientGroup.mk_one] at hs; exact hγ hs.symm
  have hψ_non : ψ ≠ 1 := (continuousMonoidHom_ne_one_iff ψ).mpr ⟨_, hψ_ne1⟩
  have hψ'_non : ψ' ≠ 1 := (continuousMonoidHom_ne_one_iff ψ').mpr ⟨_, hψ'_ne1⟩
  let φ' := conjContinuousMonoidHom g⁻¹ ψ'
  let m : SL(2, ℝ) := g⁻¹ * ψ (Multiplicative.ofAdd 1) * g
  have hm_psl_ne : (m : PSL(2, ℝ)) ≠ 1 := by
    intro hm1
    have hconj : (g : PSL(2, ℝ)) * (m : PSL(2, ℝ)) * (g : PSL(2, ℝ))⁻¹ = γ := by
      change (g : PSL(2, ℝ)) *
        ((g : PSL(2, ℝ))⁻¹ * (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) * (g : PSL(2, ℝ))) *
        (g : PSL(2, ℝ))⁻¹ = γ
      rw [hψ1]; group
    rw [hm1] at hconj; apply hγ; rw [← hconj]; group
  have hφ's : φ' (Multiplicative.ofAdd s) = m ∨ φ' (Multiplicative.ofAdd s) = -m := by
    have hpsl : (φ' (Multiplicative.ofAdd s) : PSL(2, ℝ)) = (m : PSL(2, ℝ)) := by
      change (g : PSL(2, ℝ))⁻¹ * (ψ' (Multiplicative.ofAdd s) : PSL(2, ℝ)) *
          ((g : PSL(2, ℝ))⁻¹)⁻¹ =
        (g : PSL(2, ℝ))⁻¹ * (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) * (g : PSL(2, ℝ))
      rw [inv_inv, hs, hψ1]
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hpsl with h | h
    · exact Or.inl h.symm
    · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
  have hcomm_m (t : ℝ) :
      (φ' (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) * (m : Matrix (Fin 2) (Fin 2) ℝ) =
        (m : Matrix (Fin 2) (Fin 2) ℝ) *
          (φ' (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsl : φ' (Multiplicative.ofAdd t) * φ' (Multiplicative.ofAdd s) =
        φ' (Multiplicative.ofAdd s) * φ' (Multiplicative.ofAdd t) := by
      rw [← map_mul φ', ← map_mul φ', mul_comm]
    have hmat := congrArg (fun x : SL(2, ℝ) ↦ (x : Matrix (Fin 2) (Fin 2) ℝ)) hsl
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hmat
    rcases hφ's with hpos | hneg
    · rwa [hpos] at hmat
    · rw [hneg] at hmat
      change (φ' (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) *
          (-(m : Matrix (Fin 2) (Fin 2) ℝ)) =
        (-(m : Matrix (Fin 2) (Fin 2) ℝ)) *
          (φ' (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) at hmat
      rw [Matrix.mul_neg, Matrix.neg_mul] at hmat
      exact neg_inj.mp hmat
  obtain ⟨X', hX', hφ'eq, hX'comm⟩ := generator_comm_of_hom_comm hcomm_m
  obtain ⟨d, hd⟩ := reparam_of_generator_comm_ank hc₀ hcase hm_psl_ne hX' hφ'eq hX'comm
  have hd_ne : d ≠ 0 := by
    rintro rfl; have h1 := hd s; rw [zero_mul, ofAdd_zero, map_one] at h1; exact hψ'_ne1 h1
  have hrange : ψ'.toMonoidHom.range = ψ.toMonoidHom.range :=
    ((continuousMonoidHom_range_eq_iff hψ_non hψ'_non).mpr ⟨d, hd_ne, hd⟩).symm
  exact ⟨hs0, hrange, d, hd_ne, hd⟩

/-- Chosen continuous one-parameter subgroup `Multiplicative ℝ →ₜ* SL(2, ℝ)` evaluating at `1`
to a given non-identity `γ : PSL(2, ℝ)`. -/
noncomputable def pslOneParamHom (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) :
    ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) :=
  (exists_continuousMonoidHom_of_psl_ne_one hγ).choose

theorem pslOneParamHom_def (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) :
    pslOneParamHom γ hγ = (exists_continuousMonoidHom_of_psl_ne_one hγ).choose := by rfl

@[simp, grind =] theorem pslOneParamHom_apply_one (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) :
    (pslOneParamHom γ hγ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = γ :=
  (exists_continuousMonoidHom_of_psl_ne_one hγ).choose_spec.1

/-- `pslOneParamHom γ hγ` is a nontrivial continuous one-parameter subgroup (`≠ 1`). -/
theorem pslOneParamHom_ne_one (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) :
    pslOneParamHom γ hγ ≠ 1 := by
  refine (continuousMonoidHom_ne_one_iff _).mpr ⟨Multiplicative.ofAdd 1, fun h1 ↦ hγ ?_⟩
  have hm := pslOneParamHom_apply_one γ hγ
  rw [h1, QuotientGroup.mk_one] at hm
  exact hm.symm

/-- Unique continuous one-parameter subgroup of `SL(2, ℝ)` passing through a non-identity Möbius
transformation `γ : PSL(2, ℝ)`. -/
noncomputable def pslOneParamSubgroup (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) : Subgroup SL(2, ℝ) :=
  (pslOneParamHom γ hγ).toMonoidHom.range

theorem pslOneParamSubgroup_def (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) :
    pslOneParamSubgroup γ hγ = (pslOneParamHom γ hγ).toMonoidHom.range := by rfl

/-- Any continuous one-parameter subgroup `ψ'` passing through `γ ≠ 1` at parameter `s` has `s ≠ 0`
and range equal to `pslOneParamSubgroup γ hγ`. -/
theorem range_eq_pslOneParamSubgroup_of_eval_eq {γ : PSL(2, ℝ)} (hγ : γ ≠ 1)
    {ψ' : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)} {s : ℝ}
    (hs : (ψ' (Multiplicative.ofAdd s) : PSL(2, ℝ)) = γ) :
    s ≠ 0 ∧ ψ'.toMonoidHom.range = pslOneParamSubgroup γ hγ := by
  obtain ⟨hs0, hrange, -⟩ := (exists_continuousMonoidHom_of_psl_ne_one hγ).choose_spec.2 ψ' s hs
  exact ⟨hs0, hrange⟩

/-- Canonical characterization of membership in `pslOneParamSubgroup γ hγ`. -/
theorem mem_pslOneParamSubgroup_iff {γ : PSL(2, ℝ)} (hγ : γ ≠ 1) {m : SL(2, ℝ)} :
    m ∈ pslOneParamSubgroup γ hγ ↔
      ∃ ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
        (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = γ ∧ m ∈ ψ.toMonoidHom.range := by
  refine ⟨fun hm ↦ ⟨pslOneParamHom γ hγ, pslOneParamHom_apply_one γ hγ, hm⟩, ?_⟩
  rintro ⟨ψ, hψ, hm⟩; rwa [← (range_eq_pslOneParamSubgroup_of_eval_eq hγ hψ).2]

/-- `pslOneParamSubgroup γ hγ` is nontrivial (`≠ ⊥`). -/
theorem pslOneParamSubgroup_ne_bot (γ : PSL(2, ℝ)) (hγ : γ ≠ 1) :
    pslOneParamSubgroup γ hγ ≠ ⊥ := by
  rw [pslOneParamSubgroup_def, ← nontrivial_continuousMonoidHom_iff_range_ne_bot,
    ← continuousMonoidHom_ne_one_iff]
  exact pslOneParamHom_ne_one γ hγ

/-- Conjugation equivariance of `pslOneParamSubgroup` under `SL(2, ℝ)`. -/
theorem pslOneParamSubgroup_conj (g : SL(2, ℝ)) {γ : PSL(2, ℝ)} (hγ : γ ≠ 1)
    (hγ' : (g : PSL(2, ℝ)) * γ * (g : PSL(2, ℝ))⁻¹ ≠ 1 := by
      intro h1; apply hγ
      have heq : (g : PSL(2, ℝ))⁻¹ * ((g : PSL(2, ℝ)) * γ * (g : PSL(2, ℝ))⁻¹) *
          (g : PSL(2, ℝ)) = γ := by group
      rw [h1] at heq; simpa using heq.symm) :
    Subgroup.map (MulAut.conj g).toMonoidHom (pslOneParamSubgroup γ hγ) =
      pslOneParamSubgroup ((g : PSL(2, ℝ)) * γ * (g : PSL(2, ℝ))⁻¹) hγ' := by
  let ψ := conjContinuousMonoidHom g (pslOneParamHom γ hγ)
  have h1 : (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) =
      (g : PSL(2, ℝ)) * γ * (g : PSL(2, ℝ))⁻¹ := by
    change (g : PSL(2, ℝ)) * (pslOneParamHom γ hγ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) *
        (g : PSL(2, ℝ))⁻¹ = _
    rw [pslOneParamHom_apply_one]
  rw [← (range_eq_pslOneParamSubgroup_of_eval_eq hγ' h1).2, pslOneParamSubgroup_def]
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨pslOneParamHom γ hγ t, ⟨t, rfl⟩, rfl⟩

/-! ### 3. One-Parameter Subgroups of Aligned Triples -/

/-- Canonical continuous one-parameter subgroup of `SL(2, ℝ)` associated to an aligned triple of
intervals `(p₁, p₂, p₃)` with non-degenerate first interval `p₁.1 ≠ p₁.2`. -/
noncomputable def tripleSubgroup (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) (hp₁ : p₁.1 ≠ p₁.2) : Subgroup SL(2, ℝ) :=
  pslOneParamSubgroup (alignedPhi p₁ p₂ p₃ h) (alignedPhi_ne_one_of_first_ne h hp₁)

theorem tripleSubgroup_def (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
    (h : IsAlignedTriple p₁ p₂ p₃) (hp₁ : p₁.1 ≠ p₁.2) :
    tripleSubgroup p₁ p₂ p₃ h hp₁ =
      pslOneParamSubgroup (alignedPhi p₁ p₂ p₃ h) (alignedPhi_ne_one_of_first_ne h hp₁) := by
  rfl

private lemma pslOneParamSubgroup_congr {γ₁ γ₂ : PSL(2, ℝ)} (h : γ₁ = γ₂)
    (h₁ : γ₁ ≠ 1) (h₂ : γ₂ ≠ 1) :
    pslOneParamSubgroup γ₁ h₁ = pslOneParamSubgroup γ₂ h₂ := by
  subst h; rfl

/-- Diagonal `SL(2, ℝ)` covariance of `tripleSubgroup`: acting on all three intervals conjugates
the associated one-parameter subgroup in `SL(2, ℝ)` by `g`. -/
theorem tripleSubgroup_sl2_smul (g : SL(2, ℝ))
    {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)} (h : IsAlignedTriple p₁ p₂ p₃)
    (hp₁ : p₁.1 ≠ p₁.2)
    (h' : IsAlignedTriple (g • p₁) (g • p₂) (g • p₃) :=
      (isAlignedTriple_sl2_smul g p₁ p₂ p₃).mpr h)
    (hp₁' : (g • p₁).1 ≠ (g • p₁).2 := by
      simpa only [Prod.smul_fst, Prod.smul_snd] using (MulAction.injective g).ne hp₁) :
    Subgroup.map (MulAut.conj g).toMonoidHom (tripleSubgroup p₁ p₂ p₃ h hp₁) =
      tripleSubgroup (g • p₁) (g • p₂) (g • p₃) h' hp₁' := by
  have hphi := alignedPhi_sl2_smul g h h'
  have hne : (g : PSL(2, ℝ)) * alignedPhi p₁ p₂ p₃ h * (g : PSL(2, ℝ))⁻¹ ≠ 1 := by
    rw [← hphi]; exact alignedPhi_ne_one_of_first_ne h' hp₁'
  rw [tripleSubgroup_def, tripleSubgroup_def,
    pslOneParamSubgroup_conj g (alignedPhi_ne_one_of_first_ne h hp₁) hne]
  exact pslOneParamSubgroup_congr hphi.symm _ _

private lemma exists_mem_subgroupK_smul_eq_infty (p : ℙ ℝ (Fin 2 → ℝ)) :
    ∃ k ∈ subgroupK, k • p = Projectivization.infty := by
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
  · exact ⟨1, subgroupK.one_mem, one_smul _ _⟩
  · set r : ℝ := Real.sqrt (1 + x ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    let k : SL(2, ℝ) := ⟨Matrix.of ![![x / r, 1 / r], ![-1 / r, x / r]], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hr_pos.ne']; linear_combination -hr2⟩
    have hk_mem : k ∈ subgroupK := by
      rw [subgroupK_eq_subgroupHFull_neg_one, mem_subgroupHFull_iff]; simp [k]; ring
    refine ⟨k, hk_mem, sl2_smul_ofReal_of_eq_zero k ?_⟩; simp [k]; ring

private lemma exists_matK_smul_eq (p q : ℙ ℝ (Fin 2 → ℝ)) :
    ∃ u : ℝ, matK u • p = q := by
  obtain ⟨k₁, hk₁, h₁⟩ := exists_mem_subgroupK_smul_eq_infty p
  obtain ⟨k₂, hk₂, h₂⟩ := exists_mem_subgroupK_smul_eq_infty q
  obtain ⟨u, hu⟩ := mem_subgroupK_iff.mp (subgroupK.mul_mem (subgroupK.inv_mem hk₂) hk₁)
  exact ⟨u, by rw [hu, mul_smul, h₁, ← h₂, inv_smul_smul]⟩

private lemma hom_smul_snd_of_smul_fst
    {ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)} {φ : PSL(2, ℝ)}
    (h1 : (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = φ)
    {a₁ a₂ b₁ b₂ : ℙ ℝ (Fin 2 → ℝ)} (ha : φ • a₁ = a₂) (hb : φ • b₁ = b₂) {t : ℝ}
    (ht : ψ (Multiplicative.ofAdd t) • a₁ = b₁) : ψ (Multiplicative.ofAdd t) • a₂ = b₂ := by
  have hpsl : (ψ (Multiplicative.ofAdd t) : PSL(2, ℝ)) * φ =
      φ * (ψ (Multiplicative.ofAdd t) : PSL(2, ℝ)) := by
    rw [← h1, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← map_mul ψ, ← map_mul ψ, mul_comm]
  rw [← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at ht ⊢
  rw [← ha, ← mul_smul, hpsl, mul_smul, ht, hb]

private noncomputable def orientedCycleMat (p q : ℙ ℝ (Fin 2 → ℝ)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / Projectivization.detFinTwo p.rep q.rep) • homogCycleMat p.rep q.rep

private lemma detFinTwo_rep_ne_zero_of_ne {p q : ℙ ℝ (Fin 2 → ℝ)} (hpq : p ≠ q) :
    Projectivization.detFinTwo p.rep q.rep ≠ 0 := fun h0 ↦ hpq (by
  rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q,
    Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]; exact h0)

private lemma orientedCycleMat_mk {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    orientedCycleMat (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) =
      (2 / Projectivization.detFinTwo u v) • homogCycleMat u v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [orientedCycleMat, ← ha, ← hb, Units.smul_def, Units.smul_def,
    Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right,
    homogCycleMat_smul_smul, smul_smul]
  congr 1; by_cases hd : Projectivization.detFinTwo u v = 0
  · simp [hd]
  · field_simp [a.ne_zero, b.ne_zero, hd]

private lemma trace_orientedCycleMat (p q : ℙ ℝ (Fin 2 → ℝ)) :
    (orientedCycleMat p q).trace = 0 := by
  rw [orientedCycleMat, Matrix.trace_smul, trace_homogCycleMat, smul_zero]

private lemma det_orientedCycleMat {p q : ℙ ℝ (Fin 2 → ℝ)} (hpq : p ≠ q) :
    (orientedCycleMat p q).det = -1 := by
  have hd := detFinTwo_rep_ne_zero_of_ne hpq
  rw [orientedCycleMat, Matrix.det_smul, Fintype.card_fin, det_homogCycleMat]
  field_simp [hd]; norm_num

private lemma orientedCycleMat_sl2_smul (g : SL(2, ℝ)) (p q : ℙ ℝ (Fin 2 → ℝ)) :
    orientedCycleMat (g • p) (g • q) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * orientedCycleMat p q *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  conv_lhs => rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q]
  rw [Projectivization.smul_mk, Projectivization.smul_mk, orientedCycleMat_mk]
  change (2 / Projectivization.detFinTwo ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec p.rep)
      ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec q.rep)) •
      homogCycleMat ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec p.rep)
        ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec q.rep) = _
  rw [Projectivization.detFinTwo_mulVec, show (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 from g.2,
    one_mul, ← sl2_conj_homogCycleMat g p.rep q.rep, orientedCycleMat, Matrix.mul_smul,
    Matrix.smul_mul]

private lemma orientedCycleMat_mulVec_left {p q : ℙ ℝ (Fin 2 → ℝ)} (hpq : p ≠ q) :
    (orientedCycleMat p q).mulVec p.rep = p.rep := by
  have hd := detFinTwo_rep_ne_zero_of_ne hpq
  have hm : (homogCycleMat p.rep q.rep).mulVec p.rep =
      (Projectivization.detFinTwo p.rep q.rep / 2) • p.rep := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Projectivization.detFinTwo_def] <;> ring
  have hs : 2 / Projectivization.detFinTwo p.rep q.rep *
      (Projectivization.detFinTwo p.rep q.rep / 2) = 1 := by field_simp [hd]
  rw [orientedCycleMat, Matrix.smul_mulVec, hm, smul_smul, hs, one_smul]

private lemma orientedCycleMat_mulVec_right {p q : ℙ ℝ (Fin 2 → ℝ)} (hpq : p ≠ q) :
    (orientedCycleMat p q).mulVec q.rep = -q.rep := by
  have hd := detFinTwo_rep_ne_zero_of_ne hpq
  have hm : (homogCycleMat p.rep q.rep).mulVec q.rep =
      (-(Projectivization.detFinTwo p.rep q.rep / 2)) • q.rep := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Projectivization.detFinTwo_def] <;> ring
  have hs : 2 / Projectivization.detFinTwo p.rep q.rep *
      (-(Projectivization.detFinTwo p.rep q.rep / 2)) = -1 := by field_simp [hd]
  rw [orientedCycleMat, Matrix.smul_mulVec, hm, smul_smul, hs, neg_one_smul]

private lemma eq_left_or_right_of_orientedCycleMat_mulVec {p q : ℙ ℝ (Fin 2 → ℝ)} (hpq : p ≠ q)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) {μ : ℝ} (heig : (orientedCycleMat p q).mulVec w = μ • w) :
    (μ = 1 ∧ Projectivization.mk ℝ w hw = p) ∨
      (μ = -1 ∧ Projectivization.mk ℝ w hw = q) := by
  set d := Projectivization.detFinTwo p.rep q.rep
  set a := Projectivization.detFinTwo w q.rep; set b := Projectivization.detFinTwo p.rep w
  have hd := detFinTwo_rep_ne_zero_of_ne hpq
  have hcr : d • w = a • p.rep + b • q.rep := by
    ext i; fin_cases i <;> simp [d, a, b, Projectivization.detFinTwo_def] <;> ring
  have hmul : (μ * a) • p.rep + (μ * b) • q.rep = a • p.rep + (-b) • q.rep := by
    have hL : (μ * a) • p.rep + (μ * b) • q.rep = (orientedCycleMat p q).mulVec (d • w) := by
      rw [Matrix.mulVec_smul, heig, ← smul_comm, hcr]; module
    rw [hL, hcr, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      orientedCycleMat_mulVec_left hpq, orientedCycleMat_mulVec_right hpq, smul_neg, ← neg_smul]
  have hdet_l (x y : ℝ) : Projectivization.detFinTwo (x • p.rep + y • q.rep) q.rep = x * d := by
    simp [d, Projectivization.detFinTwo_def]; ring
  have hdet_r (x y : ℝ) : Projectivization.detFinTwo p.rep (x • p.rep + y • q.rep) = y * d := by
    simp [d, Projectivization.detFinTwo_def]; ring
  have ha_eq : (μ - 1) * a = 0 := by
    have h1 := congrArg (fun v ↦ Projectivization.detFinTwo v q.rep) hmul
    rw [hdet_l, hdet_l] at h1; linear_combination mul_right_cancel₀ hd h1
  have hb_eq : (μ + 1) * b = 0 := by
    have h1 := congrArg (fun v ↦ Projectivization.detFinTwo p.rep v) hmul
    rw [hdet_r, hdet_r] at h1; linear_combination mul_right_cancel₀ hd h1
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := fun hb0 ↦ (smul_ne_zero hd hw)
      (by rw [hcr, ha0, hb0, zero_smul, zero_smul, add_zero])
    exact Or.inr ⟨by linarith [(mul_eq_zero.mp hb_eq).resolve_right hb0], by
      rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero]; exact ha0⟩
  · have hμ : μ = 1 := by linarith [(mul_eq_zero.mp ha_eq).resolve_right ha0]
    have hb0 : Projectivization.detFinTwo p.rep w = 0 :=
      (mul_eq_zero.mp (hμ ▸ hb_eq)).resolve_left (by norm_num)
    exact Or.inl ⟨hμ, by rw [← Projectivization.mk_rep p,
      Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero, Projectivization.detFinTwo_swap,
      hb0, neg_zero]⟩

private lemma orientedCycleMat_eq_imp_fst_eq {a₁ a₂ b₁ b₂ : ℙ ℝ (Fin 2 → ℝ)}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (heq : orientedCycleMat a₁ a₂ = orientedCycleMat b₁ b₂) :
    a₁ = b₁ := by
  have heig : (orientedCycleMat b₁ b₂).mulVec a₁.rep = (1 : ℝ) • a₁.rep := by
    rw [← heq, orientedCycleMat_mulVec_left ha, one_smul]
  rcases eq_left_or_right_of_orientedCycleMat_mulVec hb (Projectivization.rep_ne_zero a₁) heig
    with ⟨-, h⟩ | ⟨hneg, -⟩
  · simpa [Projectivization.mk_rep] using h
  · linarith

private lemma collinear_of_mulVec_eq_zero {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V ≠ 0)
    {w u : Fin 2 → ℝ} (hw : w ≠ 0) (hVw : V.mulVec w = 0) (hVu : V.mulVec u = 0) :
    ∃ μ : ℝ, u = μ • w := by
  by_cases hu : u = 0
  · exact ⟨0, by simp [hu]⟩
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin 2, V i₀ j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hV (Matrix.ext h0)
  have hwr : V i₀ 0 * w 0 + V i₀ 1 * w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hVw i₀
  have hur : V i₀ 0 * u 0 + V i₀ 1 * u 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hVu i₀
  have hdet : Projectivization.detFinTwo u w = 0 := by
    rw [Projectivization.detFinTwo_def]; fin_cases j₀
    · exact (mul_eq_zero.mp (show V i₀ 0 * (u 0 * w 1 - u 1 * w 0) = 0 by
        linear_combination w 1 * hur - u 1 * hwr)).resolve_left hij
    · exact (mul_eq_zero.mp (show V i₀ 1 * (u 0 * w 1 - u 1 * w 0) = 0 by
        linear_combination u 0 * hwr - w 0 * hur)).resolve_left hij
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ u w hu hw).mp
    ((Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero hu hw).mpr hdet)
  rw [Units.smul_def] at hc; exact ⟨c, hc.symm⟩

private lemma orientedCycleMat_sub_linearIndependent
    {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)} (h : IsAlignedTriple p₁ p₂ p₃)
    (hp₁ : p₁.1 ≠ p₁.2) (hp₂ : p₂.1 ≠ p₂.2) (hp₃ : p₃.1 ≠ p₃.2) :
    ∀ a b : ℝ,
      a • (orientedCycleMat p₂.1 p₂.2 - orientedCycleMat p₁.1 p₁.2) +
        b • (orientedCycleMat p₃.1 p₃.2 - orientedCycleMat p₁.1 p₁.2) = 0 →
      a = 0 ∧ b = 0 := by
  set M₁ := orientedCycleMat p₁.1 p₁.2; set M₂ := orientedCycleMat p₂.1 p₂.2
  set M₃ := orientedCycleMat p₃.1 p₃.2
  obtain ⟨⟨h12, h23, h31⟩, ⟨h12', h23', h31'⟩⟩ := isAlignedTriple_ne h
  have hM21 : M₂ ≠ M₁ := fun heq ↦ h12 (orientedCycleMat_eq_imp_fst_eq hp₂ hp₁ heq).symm
  have hM31 : M₃ ≠ M₁ := fun heq ↦ h31 (orientedCycleMat_eq_imp_fst_eq hp₃ hp₁ heq)
  have hM32 : M₃ ≠ M₂ := fun heq ↦ h23 (orientedCycleMat_eq_imp_fst_eq hp₃ hp₂ heq).symm
  intro a b hlin; by_cases hb0 : b = 0
  · subst hb0; rw [zero_smul, add_zero] at hlin
    exact ⟨(smul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr hM21), rfl⟩
  exfalso; set V := M₂ - M₁; set k := -a / b
  have hk_eq : M₃ - M₁ = k • V := by
    rw [← one_smul ℝ (M₃ - M₁), ← inv_mul_cancel₀ hb0, mul_smul,
      eq_neg_of_add_eq_zero_right hlin, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  have hk0 : k ≠ 0 := fun h0 ↦ hM31 (sub_eq_zero.mp (by rw [hk_eq, h0, zero_smul]))
  have hk1 : k ≠ 1 := fun h1 ↦ hM32 (sub_eq_zero.mp (by
    rw [show M₃ - M₂ = (M₃ - M₁) - V from by simp only [V]; abel, hk_eq, h1, one_smul, sub_self]))
  have hV_ne : V ≠ 0 := sub_ne_zero.mpr hM21
  have hV_tr : V.trace = 0 := by simp [V, M₁, M₂, trace_orientedCycleMat]
  have h1 : M₁ 1 1 = -M₁ 0 0 := by
    have ht := trace_orientedCycleMat p₁.1 p₁.2; rw [Matrix.trace_fin_two] at ht; linarith
  have h2 : V 1 1 = -V 0 0 := by rw [Matrix.trace_fin_two] at hV_tr; linarith
  have hdet_poly (t : ℝ) : (M₁ + t • V).det = M₁.det - t * (M₁ * V).trace + t ^ 2 * V.det := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
    ring
  have hM2_det : (M₁ + (1 : ℝ) • V).det = -1 := by
    rw [one_smul, show M₁ + V = M₂ by simp [V]]; exact det_orientedCycleMat hp₂
  have hM3_det : (M₁ + k • V).det = -1 := by
    rw [← hk_eq, show M₁ + (M₃ - M₁) = M₃ by abel]; exact det_orientedCycleMat hp₃
  rw [hdet_poly, det_orientedCycleMat hp₁] at hM2_det hM3_det
  have hV_det : V.det = 0 :=
    (mul_eq_zero.mp (show k * (k - 1) * V.det = 0 by linear_combination hM3_det - k * hM2_det))
      |>.resolve_left (mul_ne_zero hk0 (sub_ne_zero.mpr hk1))
  have hM1V_tr : (M₁ * V).trace = 0 := by linarith
  have hVV : V * V = 0 := by simp [sq_eq_neg_det_smul_one_of_trace_eq_zero hV_tr, hV_det]
  have hanti : V * M₁ = -(M₁ * V) := eq_neg_of_add_eq_zero_right (by
    have hsum : M₁ * V + V * M₁ = (M₁ * V).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two, h1, h2] <;> ring
    rwa [hM1V_tr, zero_smul] at hsum)
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin 2, V i₀ j₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hV_ne (Matrix.ext h0)
  let w : Fin 2 → ℝ := fun i ↦ V i j₀; have hw : w ≠ 0 := fun h0 ↦ hij (congrFun h0 i₀)
  have hVw : V.mulVec w = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using
      congrFun (congrFun hVV i) j₀
  have hVMw : V.mulVec (M₁.mulVec w) = 0 := by
    rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hVw,
      Matrix.mulVec_zero, neg_zero]
  obtain ⟨μ, hμ⟩ := collinear_of_mulVec_eq_zero hV_ne hw hVw hVMw
  have hM2w : M₂.mulVec w = μ • w := by
    rw [show M₂ = M₁ + V by simp [V], Matrix.add_mulVec, hμ, hVw, add_zero]
  have hM3w : M₃.mulVec w = μ • w := by
    rw [show M₃ = M₁ + k • V by rw [← hk_eq]; simp, Matrix.add_mulVec, Matrix.smul_mulVec, hμ,
      hVw, smul_zero, add_zero]
  rcases eq_left_or_right_of_orientedCycleMat_mulVec hp₁ hw hμ with ⟨-, hq1⟩ | ⟨-, hq1⟩ <;>
    rcases eq_left_or_right_of_orientedCycleMat_mulVec hp₂ hw hM2w with ⟨-, hq2⟩ | ⟨-, hq2⟩ <;>
    rcases eq_left_or_right_of_orientedCycleMat_mulVec hp₃ hw hM3w with ⟨-, hq3⟩ | ⟨-, hq3⟩
  all_goals first
    | exact h12 (hq1.symm.trans hq2) | exact h23 (hq2.symm.trans hq3)
    | exact h31 (hq3.symm.trans hq1) | exact h12' (hq1.symm.trans hq2)
    | exact h23' (hq2.symm.trans hq3) | exact h31' (hq3.symm.trans hq1)

private lemma exists_smul_eq_of_trace_mul_eq_zero {A B X X' : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.trace = 0) (hB : B.trace = 0) (hX : X.trace = 0) (hX' : X'.trace = 0)
    (hAB : ∀ a b : ℝ, a • A + b • B = 0 → a = 0 ∧ b = 0) (hX_ne : X ≠ 0)
    (hXA : (X * A).trace = 0) (hXB : (X * B).trace = 0)
    (hX'A : (X' * A).trace = 0) (hX'B : (X' * B).trace = 0) :
    ∃ c : ℝ, X' = c • X := by
  have hA11 : A 1 1 = -A 0 0 := by rw [Matrix.trace_fin_two] at hA; linarith
  have hB11 : B 1 1 = -B 0 0 := by rw [Matrix.trace_fin_two] at hB; linarith
  let v : Fin 3 → ℝ := ![A 0 0, A 0 1, A 1 0]; let w : Fin 3 → ℝ := ![B 0 0, B 0 1, B 1 0]
  let u₀ : Fin 3 → ℝ := ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![u₀ 0 / 2, u₀ 2], ![u₀ 1, -(u₀ 0 / 2)]]
  have hu₀_ne : u₀ ≠ 0 := fun hu₀ ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have hA0 : A = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hA11, show A 0 0 = 0 from h0 0,
          show A 0 1 = 0 from h0 1, show A 1 0 = 0 from h0 2]
      exact one_ne_zero (hAB 1 0 (by rw [hA0, smul_zero, zero_smul, add_zero])).1
    have h0 := congrFun hu₀ 0; have h1 := congrFun hu₀ 1; have h2 := congrFun hu₀ 2
    dsimp only [u₀, v, w] at h0 h1 h2
    exact hi₀ (neg_eq_zero.mp (hAB (w i₀) (-v i₀) (by
      ext i j; fin_cases i <;> fin_cases j <;> fin_cases i₀ <;>
        simp [v, w, hA11, hB11] at h0 h1 h2 ⊢ <;> linarith)).2)
  have hkill (Y : Matrix (Fin 2) (Fin 2) ℝ) (hY : Y.trace = 0)
      (hYA : (Y * A).trace = 0) (hYB : (Y * B).trace = 0) : ∃ r : ℝ, Y = r • U₀ := by
    have hY11 : Y 1 1 = -Y 0 0 := by rw [Matrix.trace_fin_two] at hY; linarith
    let z : Fin 3 → ℝ := ![2 * Y 0 0, Y 1 0, Y 0 1]
    have hzv : z 0 * v 0 + z 1 * v 1 + z 2 * v 2 = 0 := by
      rw [← hYA, Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two, z, v, hY11, hA11]
      ring
    have hzw : z 0 * w 0 + z 1 * w 1 + z 2 * w 2 = 0 := by
      rw [← hYB, Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two, z, w, hY11, hB11]
      ring
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, u₀ k₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hu₀_ne (funext h0)
    have hc01 : u₀ 0 * z 1 - u₀ 1 * z 0 = 0 := by
      change (v 1 * w 2 - v 2 * w 1) * z 1 - (v 2 * w 0 - v 0 * w 2) * z 0 = 0
      linear_combination w 2 * hzv - v 2 * hzw
    have hc12 : u₀ 1 * z 2 - u₀ 2 * z 1 = 0 := by
      change (v 2 * w 0 - v 0 * w 2) * z 2 - (v 0 * w 1 - v 1 * w 0) * z 1 = 0
      linear_combination w 0 * hzv - v 0 * hzw
    have hc20 : u₀ 2 * z 0 - u₀ 0 * z 2 = 0 := by
      change (v 0 * w 1 - v 1 * w 0) * z 0 - (v 1 * w 2 - v 2 * w 1) * z 2 = 0
      linear_combination w 1 * hzv - v 1 * hzw
    set c : ℝ := z k₀ / u₀ k₀
    have hZ (k : Fin 3) : z k = c * u₀ k := by
      have hzk : u₀ k₀ * z k = z k₀ * u₀ k := by
        fin_cases k₀ <;> fin_cases k <;> simp at hk₀ ⊢ <;> linarith
      dsimp only [c]; field_simp [hk₀]; linarith
    refine ⟨c, Matrix.ext fun i j ↦ ?_⟩; change Y i j = c * U₀ i j
    have h0 : 2 * Y 0 0 = c * u₀ 0 := hZ 0
    fin_cases i <;> fin_cases j
    · change Y 0 0 = c * (u₀ 0 / 2); rw [← mul_div_assoc, ← h0]; ring
    · change Y 0 1 = c * u₀ 2; exact hZ 2
    · change Y 1 0 = c * u₀ 1; exact hZ 1
    · change Y 1 1 = c * -(u₀ 0 / 2); rw [hY11, mul_neg, ← mul_div_assoc, ← h0]; ring
  obtain ⟨r, rfl⟩ := hkill X hX hXA hXB; obtain ⟨r', rfl⟩ := hkill X' hX' hX'A hX'B
  have hr0 : r ≠ 0 := fun h0 ↦ hX_ne (by rw [h0, zero_smul])
  exact ⟨r' / r, by rw [smul_smul, div_mul_cancel₀ _ hr0]⟩

private lemma trace_gen_mul_orientedCycleMat_eq
    {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0) (hφ : φ = sl2ExpHom X hX)
    {p₁ p₂ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)} {u : ℝ}
    (hu1 : φ (Multiplicative.ofAdd u) • p₁.1 = p₂.1)
    (hu2 : φ (Multiplicative.ofAdd u) • p₁.2 = p₂.2) :
    (X * orientedCycleMat p₂.1 p₂.2).trace = (X * orientedCycleMat p₁.1 p₁.2).trace := by
  let g : SL(2, ℝ) := φ (Multiplicative.ofAdd u)
  obtain ⟨Y, hY, hφY, hYcomm⟩ := generator_comm_of_hom_comm (φ := φ) (m := g) fun t ↦ by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg
      (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) (show φ (Multiplicative.ofAdd t) * g =
        g * φ (Multiplicative.ofAdd t) by dsimp [g]; rw [← map_mul φ, ← map_mul φ, mul_comm])
  have hXY : X = Y := sl2ExpHom_injective (hφ.symm.trans hφY); subst hXY
  let gm : Matrix (Fin 2) (Fin 2) ℝ := g
  let gmi : Matrix (Fin 2) (Fin 2) ℝ := (g⁻¹ : SL(2, ℝ))
  have hinv : gmi * gm = 1 := by
    change ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [← hu1, ← hu2, orientedCycleMat_sl2_smul g,
    show gm * orientedCycleMat p₁.1 p₁.2 * gmi = gm * orientedCycleMat p₁.1 p₁.2 * gmi from rfl,
    ← Matrix.mul_assoc X (gm * orientedCycleMat p₁.1 p₁.2) gmi,
    show X * (gm * orientedCycleMat p₁.1 p₁.2) = gm * (X * orientedCycleMat p₁.1 p₁.2) by
      rw [← Matrix.mul_assoc, hYcomm, Matrix.mul_assoc],
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- If `(p₁, p₂, p₃)` is an aligned triple of non-degenerate intervals such that `φ_{XY}` has at
most one fixed point on `ℙ ℝ (Fin 2 → ℝ)`, then `tripleSubgroup p₁ p₂ p₃ h hp₁` is the unique
continuous one-parameter subgroup of `SL(2, ℝ)` transporting `p₁` to `p₂` and `p₃` (up to nonzero
real reparametrization). -/
theorem alignedTriple_oneParam_of_ncard_fixedPoints_le_one
    {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
    (h : IsAlignedTriple p₁ p₂ p₃)
    (hp₁ : p₁.1 ≠ p₁.2) (hp₂ : p₂.1 ≠ p₂.2) (hp₃ : p₃.1 ≠ p₃.2)
    (hfix : {p : ℙ ℝ (Fin 2 → ℝ) | alignedPhi p₁ p₂ p₃ h • p = p}.ncard ≤ 1) :
    ∃ ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
      ψ.toMonoidHom.range = tripleSubgroup p₁ p₂ p₃ h hp₁ ∧
        (∃ t₂ t₃ : ℝ,
          ψ (Multiplicative.ofAdd t₂) • p₁.1 = p₂.1 ∧
          ψ (Multiplicative.ofAdd t₂) • p₁.2 = p₂.2 ∧
          ψ (Multiplicative.ofAdd t₃) • p₁.1 = p₃.1 ∧
          ψ (Multiplicative.ofAdd t₃) • p₁.2 = p₃.2) ∧
        ∀ (ψ' : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (s₂ s₃ : ℝ),
          ψ' (Multiplicative.ofAdd s₂) • p₁.1 = p₂.1 →
          ψ' (Multiplicative.ofAdd s₂) • p₁.2 = p₂.2 →
          ψ' (Multiplicative.ofAdd s₃) • p₁.1 = p₃.1 →
          ψ' (Multiplicative.ofAdd s₃) • p₁.2 = p₃.2 →
            ψ'.toMonoidHom.range = ψ.toMonoidHom.range ∧
              ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℝ,
                ψ' (Multiplicative.ofAdd t) = ψ (Multiplicative.ofAdd (c * t)) := by
  let φ := alignedPhi p₁ p₂ p₃ h; have hφ : φ ≠ 1 := alignedPhi_ne_one_of_first_ne h hp₁
  let ψ := pslOneParamHom φ hφ
  have hψ1 : (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = φ := pslOneParamHom_apply_one φ hφ
  have hψ_ne1 : ψ (Multiplicative.ofAdd 1) ≠ 1 := fun h1 ↦
    hφ (by rw [← hψ1, h1, QuotientGroup.mk_one])
  have hψ_non : ψ ≠ 1 := (continuousMonoidHom_ne_one_iff ψ).mpr ⟨_, hψ_ne1⟩
  have hex₁ : ∃ t₂ t₃ : ℝ,
      ψ (Multiplicative.ofAdd t₂) • p₁.1 = p₂.1 ∧ ψ (Multiplicative.ofAdd t₃) • p₁.1 = p₃.1 := by
    obtain ⟨g, c₀, hc₀, hcase⟩ := exists_conj_homANK_of_nontrivial ⟨Multiplicative.ofAdd 1, hψ_ne1⟩
    rcases hcase with hA | hN | hK
    · exfalso
      have hm := congrArg (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) (hA 1)
      have h1 : (g : PSL(2, ℝ))⁻¹ * φ * ((g : PSL(2, ℝ))⁻¹)⁻¹ = (matA c₀ : PSL(2, ℝ)) := by
        rw [← hψ1, hm, mul_one, inv_inv]; change (g : PSL(2, ℝ))⁻¹ * ((g : PSL(2, ℝ)) *
          (matA c₀ : PSL(2, ℝ)) * (g : PSL(2, ℝ))⁻¹) * (g : PSL(2, ℝ)) = _; group
      have hcard := (psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two hφ).mp
        ⟨_, h1 ▸ mem_pslSubgroupA_iff.mpr ⟨c₀, rfl⟩⟩
      change {p : ℙ ℝ (Fin 2 → ℝ) | φ • p = p}.ncard ≤ 1 at hfix; omega
    · have hnot_inf {q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)} (hq : φ • q₁ = q₂) (hne : q₁ ≠ q₂) :
          ∃ u : ℝ, g⁻¹ • q₁ = Projectivization.ofReal u :=
        (Projectivization.eq_infty_or_exists_ofReal (g⁻¹ • q₁)).resolve_left fun hinf ↦ hne (by
          have hφ_eq : φ = ((g * matN c₀ * g⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
            rw [← hψ1]; congr 1; simpa [mul_one] using hN 1
          calc q₁ = g • Projectivization.infty := by rw [← hinf, smul_inv_smul]
            _ = g • (matN c₀ • (g⁻¹ • q₁)) := by rw [hinf, matN_smul_infty]
            _ = φ • q₁ := by
                rw [hφ_eq, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]; simp only [mul_smul]
            _ = q₂ := hq)
      obtain ⟨u₁, hu₁⟩ := hnot_inf (alignedPhi_smul_first p₁ p₂ p₃ h) hp₁
      obtain ⟨u₂, hu₂⟩ := hnot_inf (alignedPhi_smul_second p₁ p₂ p₃ h) hp₂
      obtain ⟨u₃, hu₃⟩ := hnot_inf (alignedPhi_smul_third p₁ p₂ p₃ h) hp₃
      have hmv {u : ℝ} {q : ℙ ℝ (Fin 2 → ℝ)} (hu : g⁻¹ • q = Projectivization.ofReal u) :
          ψ (Multiplicative.ofAdd ((u - u₁) / c₀)) • p₁.1 = q := by
        rw [hN, mul_div_cancel₀ _ hc₀, mul_smul, mul_smul, hu₁, matN_smul_ofReal,
          add_sub_cancel, ← hu, smul_inv_smul]
      exact ⟨(u₂ - u₁) / c₀, (u₃ - u₁) / c₀, hmv hu₂, hmv hu₃⟩
    · obtain ⟨u₂, hu₂⟩ := exists_matK_smul_eq (g⁻¹ • p₁.1) (g⁻¹ • p₂.1)
      obtain ⟨u₃, hu₃⟩ := exists_matK_smul_eq (g⁻¹ • p₁.1) (g⁻¹ • p₃.1)
      have hmv {u : ℝ} {q : ℙ ℝ (Fin 2 → ℝ)} (hu : matK u • (g⁻¹ • p₁.1) = g⁻¹ • q) :
          ψ (Multiplicative.ofAdd (u / c₀)) • p₁.1 = q := by
        rw [hK, mul_div_cancel₀ _ hc₀, mul_smul, mul_smul, hu, smul_inv_smul]
      exact ⟨u₂ / c₀, u₃ / c₀, hmv hu₂, hmv hu₃⟩
  obtain ⟨t₂, t₃, ht₂1, ht₃1⟩ := hex₁
  have ht₂2 := hom_smul_snd_of_smul_fst hψ1 (alignedPhi_smul_first p₁ p₂ p₃ h)
    (alignedPhi_smul_second p₁ p₂ p₃ h) ht₂1
  have ht₃2 := hom_smul_snd_of_smul_fst hψ1 (alignedPhi_smul_first p₁ p₂ p₃ h)
    (alignedPhi_smul_third p₁ p₂ p₃ h) ht₃1
  refine ⟨ψ, rfl, ⟨t₂, t₃, ht₂1, ht₂2, ht₃1, ht₃2⟩, fun ψ' s₂ s₃ hs₂1 hs₂2 hs₃1 hs₃2 ↦ ?_⟩
  obtain ⟨⟨h12, -, -⟩, -⟩ := isAlignedTriple_ne h
  have hψ'_ne1 : ψ' (Multiplicative.ofAdd s₂) ≠ 1 := fun h1 ↦ h12 (by rw [← hs₂1, h1, one_smul])
  have hψ'_non : ψ' ≠ 1 := (continuousMonoidHom_ne_one_iff ψ').mpr ⟨_, hψ'_ne1⟩
  obtain ⟨X, ⟨hX, hψX⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom ψ
  obtain ⟨X', ⟨hX', hψ'X'⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom ψ'
  have hzero {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
      {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.trace = 0) (hφY : φ = sl2ExpHom Y hY)
      (hφ : φ ≠ 1) : Y ≠ 0 := fun h0 ↦ hφ (DFunLike.ext _ _ fun t ↦ Subtype.ext (by
    change (φ t : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [← ofAdd_toAdd t, hφY, coe_sl2ExpHom, h0, smul_zero, NormedSpace.exp_zero]))
  set M₁ := orientedCycleMat p₁.1 p₁.2
  have htr_sub {φ₀ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
      {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.trace = 0) (hφ₀ : φ₀ = sl2ExpHom Y hY) {u : ℝ}
      {q : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)} (h1 : φ₀ (Multiplicative.ofAdd u) • p₁.1 = q.1)
      (h2 : φ₀ (Multiplicative.ofAdd u) • p₁.2 = q.2) :
      (Y * (orientedCycleMat q.1 q.2 - M₁)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, trace_gen_mul_orientedCycleMat_eq hY hφ₀ h1 h2, sub_self]
  obtain ⟨c, hc_eq⟩ := exists_smul_eq_of_trace_mul_eq_zero
    (by simp [trace_orientedCycleMat]) (by simp [trace_orientedCycleMat]) hX hX'
    (orientedCycleMat_sub_linearIndependent h hp₁ hp₂ hp₃) (hzero hX hψX hψ_non)
    (htr_sub hX hψX ht₂1 ht₂2) (htr_sub hX hψX ht₃1 ht₃2)
    (htr_sub hX' hψ'X' hs₂1 hs₂2) (htr_sub hX' hψ'X' hs₃1 hs₃2)
  have hc_ne : c ≠ 0 := fun hc0 ↦ (hzero hX' hψ'X' hψ'_non) (by rw [hc_eq, hc0, zero_smul])
  have hrep : ∀ t : ℝ, ψ' (Multiplicative.ofAdd t) = ψ (Multiplicative.ofAdd (c * t)) := fun t ↦
    Subtype.ext (by rw [hψ'X', hψX, coe_sl2ExpHom, coe_sl2ExpHom, hc_eq, smul_smul, mul_comm t c])
  exact ⟨((continuousMonoidHom_range_eq_iff hψ_non hψ'_non).mpr ⟨c, hc_ne, hrep⟩).symm,
    c, hc_ne, hrep⟩

/-- Dashed interval `[x', y']` relative to two fixed points `x < y`: leaves `p` unchanged when
`p.1 ∈ (x, y)` and otherwise applies the orientation-reversing cycle involution `cycleGL hxy.ne`
to both endpoints. -/
noncomputable def dashedInterval {x y : ℝ} (hxy : x < y)
    (p : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ) := by
  classical exact if ∃ z : ℝ, x < z ∧ z < y ∧ p.1 = Projectivization.ofReal z then p
    else (cycleGL hxy.ne • p.1, cycleGL hxy.ne • p.2)

theorem dashedInterval_def {x y : ℝ} (hxy : x < y)
    (p : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    dashedInterval hxy p = by
      classical exact if ∃ z : ℝ, x < z ∧ z < y ∧ p.1 = Projectivization.ofReal z then p
        else (cycleGL hxy.ne • p.1, cycleGL hxy.ne • p.2) := by rfl

/-- Double-dashed interval `[x'', y'']` relative to two fixed points `x < y`: applies
`cycleGL hxy.ne` to both endpoints when `p.1 ∈ (x, y)` and otherwise leaves `p` unchanged. -/
noncomputable def doubleDashedInterval {x y : ℝ} (hxy : x < y)
    (p : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ) := by
  classical exact if ∃ z : ℝ, x < z ∧ z < y ∧ p.1 = Projectivization.ofReal z then
    (cycleGL hxy.ne • p.1, cycleGL hxy.ne • p.2) else p

theorem doubleDashedInterval_def {x y : ℝ} (hxy : x < y)
    (p : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    doubleDashedInterval hxy p = by
      classical exact if ∃ z : ℝ, x < z ∧ z < y ∧ p.1 = Projectivization.ofReal z then
        (cycleGL hxy.ne • p.1, cycleGL hxy.ne • p.2) else p := by rfl

private lemma doubleDashedInterval_eq_cycleGL_dashedInterval {x y : ℝ} (hxy : x < y)
    (p : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) :
    doubleDashedInterval hxy p =
      (cycleGL hxy.ne • (dashedInterval hxy p).1, cycleGL hxy.ne • (dashedInterval hxy p).2) := by
  classical
  rw [doubleDashedInterval_def, dashedInterval_def]; split_ifs <;> simp [cycleGL_smul_smul]

private lemma dashedInterval_fst_mem_open_interval {x y : ℝ} (hxy : x < y)
    {p : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
    (hpx : p.1 ≠ Projectivization.ofReal x) (hpy : p.1 ≠ Projectivization.ofReal y) :
    ∃ z : ℝ, x < z ∧ z < y ∧ (dashedInterval hxy p).1 = Projectivization.ofReal z := by
  classical rw [dashedInterval_def]; split_ifs with hmem
  · exact hmem
  · change ∃ z : ℝ, x < z ∧ z < y ∧ cycleGL hxy.ne • p.1 = Projectivization.ofReal z
    rw [cycleGL_interval_swap_iff hxy (cycleGL hxy.ne • p.1), cycleGL_smul_smul]
    rintro ⟨w, hxw, hwy, hpw⟩
    exact hmem ⟨w, lt_of_le_of_ne hxw (fun h ↦ hpx (hpw.trans (congrArg _ h.symm))),
      lt_of_le_of_ne hwy (fun h ↦ hpy (hpw.trans (congrArg _ h))), hpw⟩

private noncomputable def intervalPairSL {x y : ℝ} (hxy : x < y) : SL(2, ℝ) :=
  ⟨(Real.sqrt (y - x))⁻¹ • Matrix.of ![![y, x], ![1, 1]], by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [inv_pow, Real.sq_sqrt (sub_pos.mpr hxy).le, inv_mul_cancel₀ (sub_pos.mpr hxy).ne']⟩

private lemma intervalPairSL_smul_ofReal {x y s : ℝ} (hxy : x < y) (hs : s + 1 ≠ 0) :
    intervalPairSL hxy • Projectivization.ofReal s =
      Projectivization.ofReal ((y * s + x) / (s + 1)) := by
  have hr : (Real.sqrt (y - x))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hxy)).ne'
  rw [sl2_smul_ofReal_of_ne_zero (intervalPairSL hxy) (by
    change (Real.sqrt (y - x))⁻¹ * 1 * s + (Real.sqrt (y - x))⁻¹ * 1 ≠ 0
    intro heq; apply mul_ne_zero hr hs; linear_combination heq), Projectivization.ofReal_inj]
  change ((Real.sqrt (y - x))⁻¹ * y * s + (Real.sqrt (y - x))⁻¹ * x) /
      ((Real.sqrt (y - x))⁻¹ * 1 * s + (Real.sqrt (y - x))⁻¹ * 1) = (y * s + x) / (s + 1)
  field_simp [hr, hs]

private lemma intervalPairSL_smul_infty {x y : ℝ} (hxy : x < y) :
    intervalPairSL hxy • Projectivization.infty = Projectivization.ofReal y := by
  have hr : (Real.sqrt (y - x))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hxy)).ne'
  rw [sl2_smul_infty_of_ne_zero (intervalPairSL hxy) (by simp [intervalPairSL, hr])]
  simp [intervalPairSL]; field_simp [hr]

private lemma intervalPairSL_smul_ofReal_pos {x y s : ℝ} (hxy : x < y) (hs : 0 < s) :
    ∃ z : ℝ, x < z ∧ z < y ∧
      intervalPairSL hxy • Projectivization.ofReal s = Projectivization.ofReal z :=
  ⟨(y * s + x) / (s + 1), by rw [lt_div_iff₀ (by linarith)]; nlinarith,
    by rw [div_lt_iff₀ (by linarith)]; nlinarith, intervalPairSL_smul_ofReal hxy (by linarith)⟩

private lemma inv_intervalPairSL_smul_ofReal_mem {x y z : ℝ} (hxy : x < y)
    (hxz : x < z) (hzy : z < y) :
    ∃ s : ℝ, 0 < s ∧
      (intervalPairSL hxy)⁻¹ • Projectivization.ofReal z = Projectivization.ofReal s := by
  refine ⟨(z - x) / (y - z), div_pos (sub_pos.mpr hxz) (sub_pos.mpr hzy), ?_⟩
  rw [← show intervalPairSL hxy • Projectivization.ofReal ((z - x) / (y - z)) =
      Projectivization.ofReal z by
    rw [intervalPairSL_smul_ofReal hxy (by positivity), Projectivization.ofReal_inj]
    field_simp [(sub_pos.mpr hzy).ne']; ring, inv_smul_smul]

private lemma cycleGL_eq_intervalPairSL_conj_reflZeroInftyGL {x y : ℝ} (hxy : x < y)
    (p : ℙ ℝ (Fin 2 → ℝ)) :
    cycleGL hxy.ne • p =
      intervalPairSL hxy • (reflZeroInftyGL • ((intervalPairSL hxy)⁻¹ • p)) := by
  let g₀ := intervalPairSL hxy
  let A : GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.toGL g₀⁻¹ * cycleGL hxy.ne * Matrix.SpecialLinearGroup.toGL g₀
  have hsq : Real.sqrt (y - x) ^ 2 = y - x := Real.sq_sqrt (sub_pos.mpr hxy).le
  have hmat : (A : Matrix (Fin 2) (Fin 2) ℝ) = ((y - x) / 2) • reflZeroInftyMat := by
    change ((g₀⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * cycleMat x y *
        (g₀ : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g₀, intervalPairSL, cycleMat_def, reflZeroInftyMat_def, Matrix.mul_apply,
        Fin.sum_univ_two] <;>
      field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hxy)).ne', (sub_pos.mpr hxy).ne'] <;>
      (rw [hsq]; ring)
  have hconj (q : ℙ ℝ (Fin 2 → ℝ)) :
      g₀⁻¹ • (cycleGL hxy.ne • (g₀ • q)) = reflZeroInftyGL • q := by
    change (Matrix.SpecialLinearGroup.toGL g₀⁻¹) • (cycleGL hxy.ne •
        (Matrix.SpecialLinearGroup.toGL g₀ • q)) = _
    rw [← mul_smul, ← mul_smul]
    induction q using Projectivization.ind with | h v hv =>
    rw [Projectivization.smul_mk, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero,
      show A • v = ((y - x) / 2) • (reflZeroInftyGL • v) by
        change (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec v =
          ((y - x) / 2) • (reflZeroInftyMat.mulVec v)
        rw [hmat, Matrix.smul_mulVec], Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero]
  simpa only [smul_inv_smul] using congrArg (fun q ↦ g₀ • q) (hconj (g₀⁻¹ • p))

private lemma exists_matA_eq_of_psl_smul_zero_infty {φ₀ : PSL(2, ℝ)} (hφ₀ : φ₀ ≠ 1)
    (h0 : φ₀ • Projectivization.ofReal 0 = Projectivization.ofReal 0)
    (hinf : φ₀ • Projectivization.infty = Projectivization.infty) :
    ∃ u : ℝ, u ≠ 0 ∧ (matA u : PSL(2, ℝ)) = φ₀ := by
  induction φ₀ using QuotientGroup.induction_on with | H m₀ =>
  rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at h0 hinf
  have hm10 : m₀ 1 0 = 0 := by
    by_contra hne; rw [sl2_smul_infty_of_ne_zero m₀ hne] at hinf
    exact Projectivization.ofReal_ne_infty _ hinf
  have hm11 : m₀ 1 1 ≠ 0 := fun h11 ↦ Projectivization.infty_ne_ofReal 0
    (by rw [← h0, sl2_smul_ofReal_of_eq_zero m₀ (by simp [h11])])
  have hm01 : m₀ 0 1 = 0 := by
    rw [sl2_smul_ofReal_of_ne_zero m₀ (by simpa using hm11), Projectivization.ofReal_inj] at h0
    simp only [mul_zero, zero_add] at h0; exact (div_eq_zero_iff.mp h0).resolve_right hm11
  have hdet : m₀ 0 0 * m₀ 1 1 = 1 := by
    have h := m₀.2; rw [Matrix.det_fin_two, hm01, hm10] at h; simpa using h
  let m : SL(2, ℝ) := if 0 < m₀ 0 0 then m₀ else -m₀
  have hm_mk : (m : PSL(2, ℝ)) = (m₀ : PSL(2, ℝ)) := by
    dsimp [m]; split_ifs <;> first | rfl | exact Matrix.ProjectiveSpecialLinearGroup.mk_neg m₀
  have hm_mem : m ∈ subgroupA := by
    rw [mem_subgroupA_iff_pos_diag]; dsimp [m]; split_ifs with hpos
    · exact ⟨hm01, hm10, hpos⟩
    · exact ⟨by change -m₀ 0 1 = 0; rw [hm01, neg_zero],
        by change -m₀ 1 0 = 0; rw [hm10, neg_zero], by
          change 0 < -m₀ 0 0
          linarith [lt_of_le_of_ne (not_lt.mp hpos) (left_ne_zero_of_mul_eq_one hdet)]⟩
  obtain ⟨u, hu⟩ := mem_subgroupA_iff.mp hm_mem
  exact ⟨u, fun h ↦ hφ₀ (by rw [← hm_mk, ← hu, h, matA_zero, QuotientGroup.mk_one]),
    by rw [hu, hm_mk]⟩

/-- If `(p₁, p₂, p₃)` is an aligned triple of non-degenerate intervals such that `φ_{XY}` has
exactly two real fixed points `x < y`, then `tripleSubgroup p₁ p₂ p₃ h hp₁` is the unique
continuous one-parameter subgroup of `SL(2, ℝ)` transporting both the dashed interval
`dashedInterval hxy p₁` and the double-dashed interval `doubleDashedInterval hxy p₁` to those of
`p₂` and `p₃` (up to nonzero real reparametrization). -/
theorem alignedTriple_oneParam_of_two_fixedPoints
    {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
    (h : IsAlignedTriple p₁ p₂ p₃)
    (hp₁ : p₁.1 ≠ p₁.2) (hp₂ : p₂.1 ≠ p₂.2) (hp₃ : p₃.1 ≠ p₃.2)
    {x y : ℝ} (hxy : x < y)
    (hfix : {p : ℙ ℝ (Fin 2 → ℝ) | alignedPhi p₁ p₂ p₃ h • p = p} =
      {Projectivization.ofReal x, Projectivization.ofReal y}) :
    ∃ ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
      ψ.toMonoidHom.range = tripleSubgroup p₁ p₂ p₃ h hp₁ ∧
        (∃ t₂ t₃ : ℝ,
          ψ (Multiplicative.ofAdd t₂) • (dashedInterval hxy p₁).1 = (dashedInterval hxy p₂).1 ∧
          ψ (Multiplicative.ofAdd t₂) • (dashedInterval hxy p₁).2 = (dashedInterval hxy p₂).2 ∧
          ψ (Multiplicative.ofAdd t₂) • (doubleDashedInterval hxy p₁).1 =
            (doubleDashedInterval hxy p₂).1 ∧
          ψ (Multiplicative.ofAdd t₂) • (doubleDashedInterval hxy p₁).2 =
            (doubleDashedInterval hxy p₂).2 ∧
          ψ (Multiplicative.ofAdd t₃) • (dashedInterval hxy p₁).1 = (dashedInterval hxy p₃).1 ∧
          ψ (Multiplicative.ofAdd t₃) • (dashedInterval hxy p₁).2 = (dashedInterval hxy p₃).2 ∧
          ψ (Multiplicative.ofAdd t₃) • (doubleDashedInterval hxy p₁).1 =
            (doubleDashedInterval hxy p₃).1 ∧
          ψ (Multiplicative.ofAdd t₃) • (doubleDashedInterval hxy p₁).2 =
            (doubleDashedInterval hxy p₃).2) ∧
        ∀ (ψ' : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) (s₂ s₃ : ℝ),
          ψ' (Multiplicative.ofAdd s₂) • (dashedInterval hxy p₁).1 = (dashedInterval hxy p₂).1 →
          ψ' (Multiplicative.ofAdd s₂) • (dashedInterval hxy p₁).2 = (dashedInterval hxy p₂).2 →
          ψ' (Multiplicative.ofAdd s₂) • (doubleDashedInterval hxy p₁).1 =
            (doubleDashedInterval hxy p₂).1 →
          ψ' (Multiplicative.ofAdd s₂) • (doubleDashedInterval hxy p₁).2 =
            (doubleDashedInterval hxy p₂).2 →
          ψ' (Multiplicative.ofAdd s₃) • (dashedInterval hxy p₁).1 = (dashedInterval hxy p₃).1 →
          ψ' (Multiplicative.ofAdd s₃) • (dashedInterval hxy p₁).2 = (dashedInterval hxy p₃).2 →
          ψ' (Multiplicative.ofAdd s₃) • (doubleDashedInterval hxy p₁).1 =
            (doubleDashedInterval hxy p₃).1 →
          ψ' (Multiplicative.ofAdd s₃) • (doubleDashedInterval hxy p₁).2 =
            (doubleDashedInterval hxy p₃).2 →
            ψ'.toMonoidHom.range = ψ.toMonoidHom.range ∧
              ∃ c : ℝ, c ≠ 0 ∧ ∀ t : ℝ,
                ψ' (Multiplicative.ofAdd t) = ψ (Multiplicative.ofAdd (c * t)) := by
  let φ := alignedPhi p₁ p₂ p₃ h; have hφ : φ ≠ 1 := alignedPhi_ne_one_of_first_ne h hp₁
  let ψ := pslOneParamHom φ hφ
  have hψ1 : (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) = φ := pslOneParamHom_apply_one φ hφ
  have hfix_x : φ • Projectivization.ofReal x = Projectivization.ofReal x := by
    simpa [Set.mem_ofPred_eq] using (Set.ext_iff.mp hfix (Projectivization.ofReal x)).mpr (by simp)
  have hfix_y : φ • Projectivization.ofReal y = Projectivization.ofReal y := by
    simpa [Set.mem_ofPred_eq] using (Set.ext_iff.mp hfix (Projectivization.ofReal y)).mpr (by simp)
  let g₀ := intervalPairSL hxy; let φ₀ : PSL(2, ℝ) := (g₀ : PSL(2, ℝ))⁻¹ * φ * (g₀ : PSL(2, ℝ))
  have hφ₀_ne : φ₀ ≠ 1 := fun h1 ↦ hφ (by
    have hc : (g₀ : PSL(2, ℝ)) * φ₀ * (g₀ : PSL(2, ℝ))⁻¹ = φ := by dsimp [φ₀]; group
    rw [h1] at hc; simpa using hc.symm)
  have hs (m : SL(2, ℝ)) (p : ℙ ℝ (Fin 2 → ℝ)) : (m : PSL(2, ℝ)) • p = m • p :=
    Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk m p
  have h0_eq : g₀ • Projectivization.ofReal 0 = Projectivization.ofReal x := by
    simpa [g₀] using intervalPairSL_smul_ofReal (s := 0) hxy (by norm_num)
  have hφ₀_0 : φ₀ • Projectivization.ofReal 0 = Projectivization.ofReal 0 := by
    dsimp [φ₀]; rw [mul_smul, mul_smul, hs, h0_eq, hfix_x, ← h0_eq, ← hs, inv_smul_smul]
  have hφ₀_inf : φ₀ • Projectivization.infty = Projectivization.infty := by
    dsimp [φ₀]; rw [mul_smul, mul_smul, hs, intervalPairSL_smul_infty hxy, hfix_y,
      ← intervalPairSL_smul_infty hxy, ← hs, inv_smul_smul]
  obtain ⟨u, hu0, hu_eq⟩ := exists_matA_eq_of_psl_smul_zero_infty hφ₀_ne hφ₀_0 hφ₀_inf
  obtain ⟨χ, -, hχ_uniq⟩ := exists_continuousMonoidHom_of_psl_ne_one hφ₀_ne
  obtain ⟨-, -, c₁, hc₁, hη_rep⟩ := hχ_uniq (conjContinuousMonoidHom g₀⁻¹ ψ) 1 (by
    change (g₀ : PSL(2, ℝ))⁻¹ * (ψ (Multiplicative.ofAdd 1) : PSL(2, ℝ)) *
        ((g₀ : PSL(2, ℝ))⁻¹)⁻¹ = φ₀; rw [hψ1, inv_inv])
  obtain ⟨-, -, c₂, hc₂, hθ_rep⟩ := hχ_uniq (reparamContinuousMonoidHom homA u) 1 (by
    change (matA (u * 1) : PSL(2, ℝ)) = φ₀; rw [mul_one, hu_eq])
  set c : ℝ := u * (c₁ / c₂); have hc : c ≠ 0 := mul_ne_zero hu0 (div_ne_zero hc₁ hc₂)
  have hψ_conj (t : ℝ) : ψ (Multiplicative.ofAdd t) = g₀ * matA (c * t) * g₀⁻¹ := by
    have h2 := hθ_rep (c₁ / c₂ * t)
    rw [show c₂ * (c₁ / c₂ * t) = c₁ * t by field_simp [hc₂], ← hη_rep t] at h2
    have hη : conjContinuousMonoidHom g₀⁻¹ ψ (Multiplicative.ofAdd t) = matA (c * t) := by
      rw [← h2]; change matA (u * (c₁ / c₂ * t)) = _; congr 1; ring
    rw [← hη]; change _ = g₀ * (g₀⁻¹ * ψ _ * (g₀⁻¹)⁻¹) * g₀⁻¹; group
  have hψ_comm_cycle (t : ℝ) (p : ℙ ℝ (Fin 2 → ℝ)) :
      ψ (Multiplicative.ofAdd t) • (cycleGL hxy.ne • p) =
        cycleGL hxy.ne • (ψ (Multiplicative.ofAdd t) • p) := by
    have hmatA_comm (a : ℝ) (q : ℙ ℝ (Fin 2 → ℝ)) :
        matA a • (reflZeroInftyGL • q) = reflZeroInftyGL • (matA a • q) := by
      rcases Projectivization.eq_infty_or_exists_ofReal q with rfl | ⟨z, rfl⟩ <;>
        [simp; simp only [reflZeroInftyGL_smul_ofReal, matA_smul_ofReal, mul_neg]]
    rw [cycleGL_eq_intervalPairSL_conj_reflZeroInftyGL hxy,
      cycleGL_eq_intervalPairSL_conj_reflZeroInftyGL hxy, hψ_conj t]
    dsimp only [g₀]; simp only [mul_smul, inv_smul_smul, hmatA_comm]
  have hφ_dashed (q : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) (hq : φ • q.1 = q.2) :
      φ • (dashedInterval hxy q).1 = (dashedInterval hxy q).2 := by
    classical rw [dashedInterval_def]; split_ifs
    · exact hq
    · change φ • (cycleGL hxy.ne • q.1) = cycleGL hxy.ne • q.2
      rw [← hψ1, hs, hψ_comm_cycle 1 q.1, ← hs, hψ1, hq]
  have hs_mem (q : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)) (hq : φ • q.1 ≠ q.1) :
      ∃ z : ℝ, x < z ∧ z < y ∧ (dashedInterval hxy q).1 = Projectivization.ofReal z ∧
        ∃ s : ℝ, 0 < s ∧ g₀⁻¹ • (dashedInterval hxy q).1 = Projectivization.ofReal s := by
    obtain ⟨z, hxz, hzy, hz⟩ := dashedInterval_fst_mem_open_interval hxy
      (fun hx ↦ hq (by rw [hx, hfix_x])) (fun hy ↦ hq (by rw [hy, hfix_y]))
    obtain ⟨s, hs_pos, hs_eq⟩ := inv_intervalPairSL_smul_ofReal_mem hxy hxz hzy
    exact ⟨z, hxz, hzy, hz, s, hs_pos, hz ▸ hs_eq⟩
  obtain ⟨z₁, hz₁x, hz₁y, hz₁, s₁, hs₁_pos, hs₁⟩ :=
    hs_mem p₁ (by rw [alignedPhi_smul_first]; exact hp₁.symm)
  obtain ⟨-, -, -, -, s₂, hs₂_pos, hs₂⟩ :=
    hs_mem p₂ (by rw [alignedPhi_smul_second]; exact hp₂.symm)
  obtain ⟨-, -, -, -, s₃, hs₃_pos, hs₃⟩ :=
    hs_mem p₃ (by rw [alignedPhi_smul_third]; exact hp₃.symm)
  let t₂ : ℝ := -Real.log (s₂ / s₁) / (2 * c); let t₃ : ℝ := -Real.log (s₃ / s₁) / (2 * c)
  have ht_move {s : ℝ} (hs_pos : 0 < s) {q : ℙ ℝ (Fin 2 → ℝ)}
      (hq_eq : g₀⁻¹ • q = Projectivization.ofReal s) :
      ψ (Multiplicative.ofAdd (-Real.log (s / s₁) / (2 * c))) • (dashedInterval hxy p₁).1 = q := by
    rw [hψ_conj, mul_smul, mul_smul, hs₁, matA_smul_ofReal,
      show -2 * (c * (-Real.log (s / s₁) / (2 * c))) = Real.log (s / s₁) by field_simp [hc],
      Real.exp_log (div_pos hs_pos hs₁_pos), div_mul_cancel₀ _ hs₁_pos.ne', ← hq_eq, smul_inv_smul]
  have ht₂_1 := ht_move hs₂_pos hs₂; have ht₃_1 := ht_move hs₃_pos hs₃
  have hφ_p₁' := hφ_dashed p₁ (alignedPhi_smul_first p₁ p₂ p₃ h)
  have ht₂_2 := hom_smul_snd_of_smul_fst hψ1 hφ_p₁'
    (hφ_dashed p₂ (alignedPhi_smul_second p₁ p₂ p₃ h)) ht₂_1
  have ht₃_2 := hom_smul_snd_of_smul_fst hψ1 hφ_p₁'
    (hφ_dashed p₃ (alignedPhi_smul_third p₁ p₂ p₃ h)) ht₃_1
  have hcc {t : ℝ} {a b : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ)}
      (h1 : ψ (Multiplicative.ofAdd t) • (dashedInterval hxy a).1 = (dashedInterval hxy b).1)
      (h2 : ψ (Multiplicative.ofAdd t) • (dashedInterval hxy a).2 = (dashedInterval hxy b).2) :
      ψ (Multiplicative.ofAdd t) • (doubleDashedInterval hxy a).1 =
          (doubleDashedInterval hxy b).1 ∧
        ψ (Multiplicative.ofAdd t) • (doubleDashedInterval hxy a).2 =
          (doubleDashedInterval hxy b).2 := by
    simp only [doubleDashedInterval_eq_cycleGL_dashedInterval, hψ_comm_cycle, h1, h2, and_self]
  refine ⟨ψ, rfl, ⟨t₂, t₃, ht₂_1, ht₂_2, (hcc ht₂_1 ht₂_2).1, (hcc ht₂_1 ht₂_2).2,
    ht₃_1, ht₃_2, (hcc ht₃_1 ht₃_2).1, (hcc ht₃_1 ht₃_2).2⟩,
    fun ψ' s₂ s₃ hs₂_1 hs₂_2 hs₂_1'' _ hs₃_1 hs₃_2 hs₃_1'' _ ↦ ?_⟩
  have hne12 : (dashedInterval hxy p₁).1 ≠ (dashedInterval hxy p₁).2 := fun heq ↦ by
    have hmem : (dashedInterval hxy p₁).1 ∈ {p : ℙ ℝ (Fin 2 → ℝ) | φ • p = p} := by
      simp only [Set.mem_ofPred_eq]; rw [hφ_p₁', ← heq]
    rw [hfix, hz₁] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Projectivization.ofReal_inj] at hmem
    rcases hmem with rfl | rfl <;> linarith
  have hp₁'_snd_mem : ∃ w : ℝ, x < w ∧ w < y ∧
      (dashedInterval hxy p₁).2 = Projectivization.ofReal w := by
    rw [show (dashedInterval hxy p₁).2 = g₀ • (matA c • (g₀⁻¹ • (dashedInterval hxy p₁).1)) by
      rw [← hφ_p₁', ← hψ1, hs, hψ_conj 1, mul_one, mul_smul, mul_smul], hs₁, matA_smul_ofReal]
    exact intervalPairSL_smul_ofReal_pos hxy (mul_pos (Real.exp_pos _) hs₁_pos)
  have hp₁''_not_in : ¬ ∃ w : ℝ, x ≤ w ∧ w ≤ y ∧
      (doubleDashedInterval hxy p₁).1 = Projectivization.ofReal w := by
    rw [doubleDashedInterval_eq_cycleGL_dashedInterval]
    exact (cycleGL_interval_swap_iff hxy (dashedInterval hxy p₁).1).mp ⟨z₁, hz₁x, hz₁y, hz₁⟩
  have hne23 : (dashedInterval hxy p₁).2 ≠ (doubleDashedInterval hxy p₁).1 := fun heq ↦
    let ⟨w, hxw, hwy, hw⟩ := hp₁'_snd_mem; hp₁''_not_in ⟨w, hxw.le, hwy.le, heq ▸ hw⟩
  have hne31 : (doubleDashedInterval hxy p₁).1 ≠ (dashedInterval hxy p₁).1 := fun heq ↦
    hp₁''_not_in ⟨z₁, hz₁x.le, hz₁y.le, heq.trans hz₁⟩
  have hpsl2 : (ψ' (Multiplicative.ofAdd s₂) : PSL(2, ℝ)) =
      (ψ (Multiplicative.ofAdd t₂) : PSL(2, ℝ)) :=
    psl_eq_of_smul_three hne12 hne23 hne31 (by simpa [hs] using hs₂_1.trans ht₂_1.symm)
      (by simpa [hs] using hs₂_2.trans ht₂_2.symm)
      (by simpa [hs] using hs₂_1''.trans (hcc ht₂_1 ht₂_2).1.symm)
  have hpsl3 : (ψ' (Multiplicative.ofAdd s₃) : PSL(2, ℝ)) =
      (ψ (Multiplicative.ofAdd t₃) : PSL(2, ℝ)) :=
    psl_eq_of_smul_three hne12 hne23 hne31 (by simpa [hs] using hs₃_1.trans ht₃_1.symm)
      (by simpa [hs] using hs₃_2.trans ht₃_2.symm)
      (by simpa [hs] using hs₃_1''.trans (hcc ht₃_1 ht₃_2).1.symm)
  have hnot_both_eq : (dashedInterval hxy p₂).1 ≠ (dashedInterval hxy p₁).1 ∨
      (dashedInterval hxy p₃).1 ≠ (dashedInterval hxy p₁).1 := by
    by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
    have hfib (q : ℙ ℝ (Fin 2 → ℝ) × ℙ ℝ (Fin 2 → ℝ))
        (hq : (dashedInterval hxy q).1 = (dashedInterval hxy p₁).1) :
        q.1 = (dashedInterval hxy p₁).1 ∨ q.1 = cycleGL hxy.ne • (dashedInterval hxy p₁).1 := by
      classical rw [dashedInterval_def] at hq; split_ifs at hq <;>
        [exact Or.inl hq; exact Or.inr (by rw [← hq, cycleGL_smul_smul])]
    obtain ⟨⟨h12, h23, h31⟩, -⟩ := isAlignedTriple_ne h
    rcases hfib p₁ rfl with hq1 | hq1 <;> rcases hfib p₂ hboth.1 with hq2 | hq2 <;>
      rcases hfib p₃ hboth.2 with hq3 | hq3
    all_goals first
      | exact h12 (hq1.trans hq2.symm) | exact h23 (hq2.trans hq3.symm)
      | exact h31 (hq3.trans hq1.symm)
  have hpair_uniq {s t : ℝ} (hs_eq : (ψ' (Multiplicative.ofAdd s) : PSL(2, ℝ)) =
      (ψ (Multiplicative.ofAdd t) : PSL(2, ℝ)))
      (h_ne : (ψ (Multiplicative.ofAdd t) : PSL(2, ℝ)) ≠ 1) :
      ψ'.toMonoidHom.range = ψ.toMonoidHom.range ∧ ∃ c' : ℝ, c' ≠ 0 ∧ ∀ u : ℝ,
        ψ' (Multiplicative.ofAdd u) = ψ (Multiplicative.ofAdd (c' * u)) := by
    obtain ⟨η, -, hη_uniq⟩ := exists_continuousMonoidHom_of_psl_ne_one h_ne
    obtain ⟨-, hr', c₁, hc₁, hrep₁⟩ := hη_uniq ψ' s hs_eq
    obtain ⟨-, hr, c₂, hc₂, hrep₂⟩ := hη_uniq ψ t rfl
    exact ⟨hr'.trans hr.symm, c₁ / c₂, div_ne_zero hc₁ hc₂, fun u ↦ by
      rw [hrep₁ u, hrep₂ (c₁ / c₂ * u), show c₂ * (c₁ / c₂ * u) = c₁ * u by field_simp [hc₂]]⟩
  rcases hnot_both_eq with hne2 | hne3
  · exact hpair_uniq hpsl2 fun h1 ↦ hne2 (by rw [← ht₂_1, ← hs, h1, one_smul])
  · exact hpair_uniq hpsl3 fun h1 ↦ hne3 (by rw [← ht₃_1, ← hs, h1, one_smul])

end Papers.arxiv_1507_02257
