module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Wu, Hong-kui Pang, "On the correction
   equation of the Jacobi-Davidson method", arXiv:1510.01073v2, https://arxiv.org/abs/1510.01073.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1510_01073.Projectors

/-!
# Ritz Pairs, Petrov–Galerkin Pairs, and Jacobi–Davidson Correction Equations

Canonical predicates and reduction equivalences for the Jacobi–Davidson correction equations
studied by Wu and Pang (`arXiv:1510.01073v2`, Section 1 and Section 3 Eq. (3.16)):

1. **Ritz and Petrov–Galerkin pairs**: `IsRitzPair` (with coordinate recovery
   `isUnitaryCols_eq_conjTranspose_mulVec_of_mulVec_eq`, reduced projected eigenproblem
   equivalence, and Rayleigh quotient identity) and `IsPetrovGalerkinPair` (with oblique
   Rayleigh quotient identity).
2. **Correction equations**: `IsJDCorrectionSol`, `IsAltJDCorrectionSol`, two-sided unnormalized,
   biorthonormal, and orthogonal correction equations (`IsTwoSidedObliqueRightSol`,
   `IsTwoSidedObliqueLeftSol`, `IsTwoSidedBiorthRightSol`, `IsTwoSidedBiorthLeftSol`,
   `IsTwoSidedOrthRightSol`, `IsTwoSidedOrthLeftSol`), and preconditioned operator equation
   `IsPrecondJDSol`.

## Main declarations

- `Papers.arxiv_1510_01073.IsRitzPair`, `Papers.arxiv_1510_01073.IsPetrovGalerkinPair`.
- `Papers.arxiv_1510_01073.IsJDCorrectionSol`, `Papers.arxiv_1510_01073.IsAltJDCorrectionSol`,
  `Papers.arxiv_1510_01073.IsTwoSidedObliqueRightSol`,
  `Papers.arxiv_1510_01073.IsTwoSidedObliqueLeftSol`,
  `Papers.arxiv_1510_01073.IsTwoSidedBiorthRightSol`,
  `Papers.arxiv_1510_01073.IsTwoSidedBiorthLeftSol`,
  `Papers.arxiv_1510_01073.IsTwoSidedOrthRightSol`,
  `Papers.arxiv_1510_01073.IsTwoSidedOrthLeftSol`,
  `Papers.arxiv_1510_01073.IsPrecondJDSol`.

## Source correspondence

- Gang Wu and Hong-kui Pang, "On the correction equation of the Jacobi-Davidson method",
  `arXiv:1510.01073v2` (`main.tex`), Section 1 (lines 88–179) and Section 3 (Eq. (3.16),
  line 820):
  - Ritz–Galerkin pair and standard correction equation (Eq. (1.1)): `IsRitzPair`,
    `IsJDCorrectionSol`.
  - Alternative correction equations (Eqs. (1.2), (1.3)): `IsAltJDCorrectionSol`,
    `isAltJDCorrectionSol_replicateCol_iff`.
  - Two-sided Petrov–Galerkin pair and correction equations (Eqs. (1.4)–(1.9)):
    `IsPetrovGalerkinPair`, `IsTwoSidedObliqueRightSol`, `IsTwoSidedObliqueLeftSol`,
    `IsTwoSidedBiorthRightSol`, `IsTwoSidedBiorthLeftSol`, `IsTwoSidedOrthRightSol`,
    `IsTwoSidedOrthLeftSol`.
  - Preconditioned operator equation (Eq. (3.16)): `IsPrecondJDSol`.

## Formalization notes

- Section 1, line 145 of `main.tex` states
  $\theta = \frac{{\bf q}^{\rm H} A {\bf p}}{{\bf q}^{\rm H} {\bf p}}$ after imposing the
  Petrov–Galerkin conditions ${\bf r}_q = A{\bf q} - \theta {\bf q} \perp \mathcal{P}$ and
  ${\bf r}_p = A^{\rm H}{\bf p} - \bar{\theta}{\bf p} \perp \mathcal{Q}$ (line 142). For
  non-Hermitian $A$, line 142 yields
  $\theta = \frac{{\bf p}^{\rm H} A {\bf q}}{{\bf p}^{\rm H} {\bf q}}$
  (`IsPetrovGalerkinPair.petrovGalerkin_quotient_eq`).
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace Papers.arxiv_1510_01073

/-! ### 1. Ritz and Petrov–Galerkin pairs -/

/-- Coefficient recovery for `u = V *ᵥ y` when `V.IsUnitaryCols`: `y = Vᴴ *ᵥ u`. -/
theorem isUnitaryCols_eq_conjTranspose_mulVec_of_mulVec_eq {n k 𝕜 : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] [Semiring 𝕜] [StarRing 𝕜]
    {V : Matrix n k 𝕜} (hV : V.IsUnitaryCols) {u : n → 𝕜} {y : k → 𝕜} (hu : u = V *ᵥ y) :
    y = Vᴴ *ᵥ u := by
  rw [hu, mulVec_mulVec, isUnitaryCols_iff.mp hV, one_mulVec]

section RitzPair
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [CommRing 𝕜] [StarRing 𝕜]

/-- A normalized Ritz pair `(μ, u)` of `A` relative to an orthonormal column basis `V`:
`V.IsUnitaryCols`, `u ∈ span{V}`, `star u ⬝ᵥ u = 1`, and `Vᴴ *ᵥ jdResidual A μ u = 0`. -/
def IsRitzPair (A : Matrix n n 𝕜) (V : Matrix n k 𝕜) (μ : 𝕜) (u : n → 𝕜) : Prop :=
  V.IsUnitaryCols ∧ u ∈ LinearMap.range V.mulVecLin ∧ star u ⬝ᵥ u = 1 ∧
    Vᴴ *ᵥ jdResidual A μ u = 0

/-- Definitional expansion of `IsRitzPair`. -/
theorem isRitzPair_def (A : Matrix n n 𝕜) (V : Matrix n k 𝕜) (μ : 𝕜) (u : n → 𝕜) :
    IsRitzPair A V μ u ↔
      V.IsUnitaryCols ∧ u ∈ LinearMap.range V.mulVecLin ∧ star u ⬝ᵥ u = 1 ∧
        Vᴴ *ᵥ jdResidual A μ u = 0 := by rfl

@[simp, grind =] theorem isRitzPair_iff {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜}
    {u : n → 𝕜} :
    IsRitzPair A V μ u ↔
      V.IsUnitaryCols ∧ u ∈ LinearMap.range V.mulVecLin ∧ star u ⬝ᵥ u = 1 ∧
        Vᴴ *ᵥ jdResidual A μ u = 0 := by rfl

/-- Reconstruction `V *ᵥ (Vᴴ *ᵥ u) = u` for a Ritz vector `u`. -/
theorem IsRitzPair.mulVec_conjTranspose_mulVec {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜}
    {u : n → 𝕜} (h : IsRitzPair A V μ u) :
    V *ᵥ (Vᴴ *ᵥ u) = u := by
  rw [mulVec_mulVec]
  exact (isUnitaryCols_mul_conjTranspose_mulVec_eq_self_iff h.1 u).mpr h.2.1

/-- The projected coordinate vector `y = Vᴴ *ᵥ u` of a Ritz pair `(μ, u)` is a unit-norm
eigenvector of the projected matrix `Vᴴ * A * V` with eigenvalue `μ`. -/
theorem IsRitzPair.conjTranspose_mulVec_spec {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜}
    {u : n → 𝕜} (h : IsRitzPair A V μ u) :
    u = V *ᵥ (Vᴴ *ᵥ u) ∧ star (Vᴴ *ᵥ u) ⬝ᵥ (Vᴴ *ᵥ u) = 1 ∧
      (Vᴴ * A * V) *ᵥ (Vᴴ *ᵥ u) = μ • (Vᴴ *ᵥ u) := by
  set y : k → 𝕜 := Vᴴ *ᵥ u
  have huy : u = V *ᵥ y := h.mulVec_conjTranspose_mulVec.symm
  refine ⟨huy, ?_, ?_⟩
  · have hdot : star u ⬝ᵥ u = star y ⬝ᵥ y := by
      rw [huy, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, isUnitaryCols_iff.mp h.1,
        one_mulVec]
    rw [← hdot, h.2.2.1]
  · have hres := h.2.2.2
    simp only [jdResidual_eq_mulVec_sub_smul, mulVec_sub, mulVec_smul, huy, mulVec_mulVec,
      ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, one_mulVec, sub_eq_zero] at hres
    exact hres

/-- Equivalence between `IsRitzPair A V μ u` and the reduced `k × k` eigenproblem
`(Vᴴ * A * V) *ᵥ y = μ • y` with `u = V *ᵥ y` and `star y ⬝ᵥ y = 1`. -/
theorem isRitzPair_iff_exists_eigenvector {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜}
    {u : n → 𝕜} :
    IsRitzPair A V μ u ↔
      V.IsUnitaryCols ∧ ∃ y : k → 𝕜, u = V *ᵥ y ∧ star y ⬝ᵥ y = 1 ∧
        (Vᴴ * A * V) *ᵥ y = μ • y := by
  refine ⟨fun h ↦ ⟨h.1, Vᴴ *ᵥ u, h.conjTranspose_mulVec_spec⟩, ?_⟩
  rintro ⟨hV, y, rfl, hy1, hy2⟩
  refine ⟨hV, ⟨y, rfl⟩, ?_, ?_⟩
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, isUnitaryCols_iff.mp hV, one_mulVec, hy1]
  · simp only [jdResidual_eq_mulVec_sub_smul, mulVec_sub, mulVec_smul, mulVec_mulVec,
      ← Matrix.mul_assoc, hy2, isUnitaryCols_iff.mp hV, one_mulVec, sub_self]

/-- The residual `jdResidual A μ u` of a Ritz pair is orthogonal to `u`. -/
theorem IsRitzPair.inner_jdResidual_self {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜}
    {u : n → 𝕜} (h : IsRitzPair A V μ u) :
    star u ⬝ᵥ jdResidual A μ u = 0 :=
  (conjTranspose_mulVec_eq_zero_iff_forall_range V (jdResidual A μ u)).mp h.2.2.2 u h.2.1

/-- For a Ritz pair `(μ, u)`, `μ` equals the Rayleigh quotient `star u ⬝ᵥ (A *ᵥ u)`. -/
theorem IsRitzPair.rayleigh_eq {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (h : IsRitzPair A V μ u) :
    star u ⬝ᵥ (A *ᵥ u) = μ := by
  have hinner := h.inner_jdResidual_self
  rw [jdResidual_eq_mulVec_sub_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, h.2.2.1,
    mul_one, sub_eq_zero] at hinner
  exact hinner

/-- If `LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin`, then the residual of any
Ritz pair for `V` is orthogonal to `W`. -/
theorem IsRitzPair.conjTranspose_mulVec_jdResidual_of_range_le {m : Type*} [Fintype m]
    {A : Matrix n n 𝕜} {V : Matrix n k 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u : n → 𝕜}
    (h : IsRitzPair A V μ u) (hle : LinearMap.range W.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    Wᴴ *ᵥ jdResidual A μ u = 0 := by
  rw [conjTranspose_mulVec_eq_zero_iff_forall_range]
  intro w hw
  exact (conjTranspose_mulVec_eq_zero_iff_forall_range V _).mp h.2.2.2 w (hle hw)

end RitzPair

section PetrovGalerkinPair
variable {n k 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- A two-sided Petrov–Galerkin pair `(θ, q, p)` of `A` relative to right/left search bases
`Q` and `P`: `q ∈ span{Q}`, `p ∈ span{P}`, `star p ⬝ᵥ q ≠ 0`,
`Pᴴ *ᵥ jdResidual A θ q = 0`, and `Qᴴ *ᵥ jdResidual Aᴴ (star θ) p = 0`. -/
def IsPetrovGalerkinPair [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix n n 𝕜) (Q P : Matrix n k 𝕜) (θ : 𝕜) (q p : n → 𝕜) : Prop :=
  q ∈ LinearMap.range Q.mulVecLin ∧ p ∈ LinearMap.range P.mulVecLin ∧
    star p ⬝ᵥ q ≠ 0 ∧ Pᴴ *ᵥ jdResidual A θ q = 0 ∧ Qᴴ *ᵥ jdResidual Aᴴ (star θ) p = 0

/-- Definitional expansion of `IsPetrovGalerkinPair`. -/
theorem isPetrovGalerkinPair_def [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix n n 𝕜) (Q P : Matrix n k 𝕜) (θ : 𝕜) (q p : n → 𝕜) :
    IsPetrovGalerkinPair A Q P θ q p ↔
      q ∈ LinearMap.range Q.mulVecLin ∧ p ∈ LinearMap.range P.mulVecLin ∧
        star p ⬝ᵥ q ≠ 0 ∧ Pᴴ *ᵥ jdResidual A θ q = 0 ∧ Qᴴ *ᵥ jdResidual Aᴴ (star θ) p = 0 := by
  rfl

@[simp, grind =] theorem isPetrovGalerkinPair_iff [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p : n → 𝕜} :
    IsPetrovGalerkinPair A Q P θ q p ↔
      q ∈ LinearMap.range Q.mulVecLin ∧ p ∈ LinearMap.range P.mulVecLin ∧
        star p ⬝ᵥ q ≠ 0 ∧ Pᴴ *ᵥ jdResidual A θ q = 0 ∧ Qᴴ *ᵥ jdResidual Aᴴ (star θ) p = 0 := by
  rfl

/-- Right residual orthogonality `star p ⬝ᵥ jdResidual A θ q = 0` for a Petrov–Galerkin pair. -/
theorem IsPetrovGalerkinPair.dotProduct_jdResidual_right [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p : n → 𝕜}
    (h : IsPetrovGalerkinPair A Q P θ q p) :
    star p ⬝ᵥ jdResidual A θ q = 0 :=
  (conjTranspose_mulVec_eq_zero_iff_forall_range P (jdResidual A θ q)).mp h.2.2.2.1 p h.2.1

/-- Left residual orthogonality `star q ⬝ᵥ jdResidual Aᴴ (star θ) p = 0` for a Petrov–Galerkin
pair. -/
theorem IsPetrovGalerkinPair.dotProduct_jdResidual_left [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p : n → 𝕜}
    (h : IsPetrovGalerkinPair A Q P θ q p) :
    star q ⬝ᵥ jdResidual Aᴴ (star θ) p = 0 :=
  (conjTranspose_mulVec_eq_zero_iff_forall_range Q (jdResidual Aᴴ (star θ) p)).mp h.2.2.2.2 q h.1

/-- Oblique Rayleigh quotient identity for a Petrov–Galerkin pair:
`θ = (star p ⬝ᵥ (A *ᵥ q)) / (star p ⬝ᵥ q)`. -/
theorem IsPetrovGalerkinPair.petrovGalerkin_quotient_eq [Field 𝕜] [StarRing 𝕜]
    {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p : n → 𝕜}
    (h : IsPetrovGalerkinPair A Q P θ q p) :
    θ = (star p ⬝ᵥ (A *ᵥ q)) / (star p ⬝ᵥ q) := by
  have hr := h.dotProduct_jdResidual_right
  rw [jdResidual_eq_mulVec_sub_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_eq_zero] at hr
  exact eq_div_of_mul_eq h.2.2.1 hr.symm

/-- Dual oblique Rayleigh quotient identity for a Petrov–Galerkin pair:
`star θ = (star q ⬝ᵥ (Aᴴ *ᵥ p)) / (star q ⬝ᵥ p)`. -/
theorem IsPetrovGalerkinPair.star_petrovGalerkin_quotient_eq [Field 𝕜] [StarRing 𝕜]
    {A : Matrix n n 𝕜} {Q P : Matrix n k 𝕜} {θ : 𝕜} {q p : n → 𝕜}
    (h : IsPetrovGalerkinPair A Q P θ q p) :
    star θ = (star q ⬝ᵥ (Aᴴ *ᵥ p)) / (star q ⬝ᵥ p) := by
  have hqp : star q ⬝ᵥ p ≠ 0 := by
    intro h0
    apply h.2.2.1
    rw [star_dotProduct, h0, star_zero]
  have hl := h.dotProduct_jdResidual_left
  rw [jdResidual_eq_mulVec_sub_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_eq_zero] at hl
  exact eq_div_of_mul_eq hqp hl.symm

end PetrovGalerkinPair

/-! ### 2. Jacobi–Davidson correction equation predicates -/

section CorrectionEquations
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

/-- Solution predicate for the standard Jacobi–Davidson correction equation (Eq. (1.1)):
`star u ⬝ᵥ v = 0` and
`(rankOneOrthComplProj u * (A - μ • 1) * rankOneOrthComplProj u) *ᵥ v = -jdResidual A μ u`. -/
def IsJDCorrectionSol (A : Matrix n n 𝕜) (μ : 𝕜) (u v : n → 𝕜) : Prop :=
  star u ⬝ᵥ v = 0 ∧
    (rankOneOrthComplProj u * (A - μ • 1) * rankOneOrthComplProj u) *ᵥ v = -jdResidual A μ u

/-- Definitional expansion of `IsJDCorrectionSol`. -/
theorem isJDCorrectionSol_def (A : Matrix n n 𝕜) (μ : 𝕜) (u v : n → 𝕜) :
    IsJDCorrectionSol A μ u v ↔
      star u ⬝ᵥ v = 0 ∧
        (rankOneOrthComplProj u * (A - μ • 1) * rankOneOrthComplProj u) *ᵥ v =
          -jdResidual A μ u := by rfl

@[simp, grind =] theorem isJDCorrectionSol_iff {A : Matrix n n 𝕜} {μ : 𝕜} {u v : n → 𝕜} :
    IsJDCorrectionSol A μ u v ↔
      star u ⬝ᵥ v = 0 ∧
        (rankOneOrthComplProj u * (A - μ • 1) * rankOneOrthComplProj u) *ᵥ v =
          -jdResidual A μ u := by rfl

/-- Solution predicate for the alternative Jacobi–Davidson correction equation
(Eqs. (1.2), (1.3)): `Wᴴ *ᵥ v = 0` and
`(orthComplProj W * (A - μ • 1) * orthComplProj W) *ᵥ v = -jdResidual A μ u`. -/
def IsAltJDCorrectionSol {m : Type*} [Fintype m]
    (A : Matrix n n 𝕜) (W : Matrix n m 𝕜) (μ : 𝕜) (u v : n → 𝕜) : Prop :=
  Wᴴ *ᵥ v = 0 ∧
    (orthComplProj W * (A - μ • 1) * orthComplProj W) *ᵥ v = -jdResidual A μ u

/-- Definitional expansion of `IsAltJDCorrectionSol`. -/
theorem isAltJDCorrectionSol_def {m : Type*} [Fintype m]
    (A : Matrix n n 𝕜) (W : Matrix n m 𝕜) (μ : 𝕜) (u v : n → 𝕜) :
    IsAltJDCorrectionSol A W μ u v ↔
      Wᴴ *ᵥ v = 0 ∧
        (orthComplProj W * (A - μ • 1) * orthComplProj W) *ᵥ v = -jdResidual A μ u := by rfl

@[simp, grind =] theorem isAltJDCorrectionSol_iff {m : Type*} [Fintype m]
    {A : Matrix n n 𝕜} {W : Matrix n m 𝕜} {μ : 𝕜} {u v : n → 𝕜} :
    IsAltJDCorrectionSol A W μ u v ↔
      Wᴴ *ᵥ v = 0 ∧
        (orthComplProj W * (A - μ • 1) * orthComplProj W) *ᵥ v = -jdResidual A μ u := by rfl

/-- Single-column specialization of `IsAltJDCorrectionSol` to `replicateCol (Fin 1) u`. -/
theorem isAltJDCorrectionSol_replicateCol_iff (A : Matrix n n 𝕜) (μ : 𝕜) (u v : n → 𝕜) :
    IsAltJDCorrectionSol A (replicateCol (Fin 1) u) μ u v ↔ IsJDCorrectionSol A μ u v := by
  simp only [isAltJDCorrectionSol_iff, isJDCorrectionSol_iff, orthComplProj_replicateCol_fin_one,
    conjTranspose_mulVec_eq_zero_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Subspace specialization: if `W.IsUnitaryCols`, `star u ⬝ᵥ u = 1`, and
`LinearMap.range W.mulVecLin = 𝕜 ∙ u`, then `IsAltJDCorrectionSol A W μ u v` is equivalent to
`IsJDCorrectionSol A μ u v`. -/
theorem isAltJDCorrectionSol_iff_isJDCorrectionSol_of_range_eq {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix n n 𝕜) {W : Matrix n m 𝕜} (hW : W.IsUnitaryCols)
    (μ : 𝕜) {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1)
    (hr : LinearMap.range W.mulVecLin = 𝕜 ∙ u) (v : n → 𝕜) :
    IsAltJDCorrectionSol A W μ u v ↔ IsJDCorrectionSol A μ u v := by
  have hproj : orthComplProj W = rankOneOrthComplProj u := by
    rw [← orthComplProj_replicateCol_fin_one]
    exact orthComplProj_eq_of_range_eq hW ((isUnitaryCols_replicateCol_fin_one_iff u).mpr hu)
      (hr.trans (range_mulVecLin_replicateCol_fin_one u).symm)
  have horth : Wᴴ *ᵥ v = 0 ↔ star u ⬝ᵥ v = 0 := by
    rw [conjTranspose_mulVec_eq_zero_iff_forall_range, hr]
    constructor
    · intro h
      exact h u (Submodule.mem_span_singleton_self u)
    · rintro huv _ hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [star_smul, smul_dotProduct, smul_eq_mul, huv, mul_zero]
  rw [isAltJDCorrectionSol_iff, isJDCorrectionSol_iff, horth, hproj]

/-- Solution predicate for the biorthogonal-basis two-sided right correction equation
(Eq. (1.6)): `star p ⬝ᵥ s = 0` and
`((1 - vecMulVec q (star p)) * (A - θ • 1) * (1 - vecMulVec q (star p))) *ᵥ s =
  -jdResidual A θ q`. -/
def IsTwoSidedBiorthRightSol (A : Matrix n n 𝕜) (θ : 𝕜) (q p s : n → 𝕜) : Prop :=
  star p ⬝ᵥ s = 0 ∧
    ((1 - vecMulVec q (star p)) * (A - θ • 1) * (1 - vecMulVec q (star p))) *ᵥ s =
      -jdResidual A θ q

/-- Definitional expansion of `IsTwoSidedBiorthRightSol`. -/
theorem isTwoSidedBiorthRightSol_def (A : Matrix n n 𝕜) (θ : 𝕜) (q p s : n → 𝕜) :
    IsTwoSidedBiorthRightSol A θ q p s ↔
      star p ⬝ᵥ s = 0 ∧
        ((1 - vecMulVec q (star p)) * (A - θ • 1) * (1 - vecMulVec q (star p))) *ᵥ s =
          -jdResidual A θ q := by rfl

@[simp, grind =] theorem isTwoSidedBiorthRightSol_iff {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p s : n → 𝕜} :
    IsTwoSidedBiorthRightSol A θ q p s ↔
      star p ⬝ᵥ s = 0 ∧
        ((1 - vecMulVec q (star p)) * (A - θ • 1) * (1 - vecMulVec q (star p))) *ᵥ s =
          -jdResidual A θ q := by rfl

/-- Solution predicate for the biorthogonal-basis two-sided left correction equation
(Eq. (1.7)): `star q ⬝ᵥ t = 0` and
`((1 - vecMulVec p (star q)) * (Aᴴ - star θ • 1) * (1 - vecMulVec p (star q))) *ᵥ t =
  -jdResidual Aᴴ (star θ) p`. -/
def IsTwoSidedBiorthLeftSol (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) : Prop :=
  star q ⬝ᵥ t = 0 ∧
    ((1 - vecMulVec p (star q)) * (Aᴴ - star θ • 1) * (1 - vecMulVec p (star q))) *ᵥ t =
      -jdResidual Aᴴ (star θ) p

/-- Definitional expansion of `IsTwoSidedBiorthLeftSol`. -/
theorem isTwoSidedBiorthLeftSol_def (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) :
    IsTwoSidedBiorthLeftSol A θ q p t ↔
      star q ⬝ᵥ t = 0 ∧
        ((1 - vecMulVec p (star q)) * (Aᴴ - star θ • 1) * (1 - vecMulVec p (star q))) *ᵥ t =
          -jdResidual Aᴴ (star θ) p := by rfl

@[simp, grind =] theorem isTwoSidedBiorthLeftSol_iff {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p t : n → 𝕜} :
    IsTwoSidedBiorthLeftSol A θ q p t ↔
      star q ⬝ᵥ t = 0 ∧
        ((1 - vecMulVec p (star q)) * (Aᴴ - star θ • 1) * (1 - vecMulVec p (star q))) *ᵥ t =
          -jdResidual Aᴴ (star θ) p := by rfl

/-- Duality reducing `IsTwoSidedBiorthLeftSol` to `IsTwoSidedBiorthRightSol`
on `(Aᴴ, star θ, p, q)`. -/
theorem isTwoSidedBiorthLeftSol_iff_right (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) :
    IsTwoSidedBiorthLeftSol A θ q p t ↔ IsTwoSidedBiorthRightSol Aᴴ (star θ) p q t := by
  rfl

/-- Solution predicate for the preconditioned Jacobi–Davidson operator equation
(Eq. (3.16)): `star u ⬝ᵥ z = 0` and
`(rankOneOrthComplProj u * K * rankOneOrthComplProj u) *ᵥ z = rankOneOrthComplProj u *ᵥ y`. -/
def IsPrecondJDSol (K : Matrix n n 𝕜) (u y z : n → 𝕜) : Prop :=
  star u ⬝ᵥ z = 0 ∧
    (rankOneOrthComplProj u * K * rankOneOrthComplProj u) *ᵥ z = rankOneOrthComplProj u *ᵥ y

/-- Definitional expansion of `IsPrecondJDSol`. -/
theorem isPrecondJDSol_def (K : Matrix n n 𝕜) (u y z : n → 𝕜) :
    IsPrecondJDSol K u y z ↔
      star u ⬝ᵥ z = 0 ∧
        (rankOneOrthComplProj u * K * rankOneOrthComplProj u) *ᵥ z =
          rankOneOrthComplProj u *ᵥ y := by rfl

@[simp, grind =] theorem isPrecondJDSol_iff {K : Matrix n n 𝕜} {u y z : n → 𝕜} :
    IsPrecondJDSol K u y z ↔
      star u ⬝ᵥ z = 0 ∧
        (rankOneOrthComplProj u * K * rankOneOrthComplProj u) *ᵥ z =
          rankOneOrthComplProj u *ᵥ y := by rfl

end CorrectionEquations

section TwoSidedObliqueField
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜] [StarRing 𝕜]

/-- Solution predicate for the unnormalized two-sided right correction equation (Eq. (1.4)):
`star p ⬝ᵥ s = 0` and
`(obliqueComplProj q p * (A - θ • 1) * obliqueComplProj q p) *ᵥ s = -jdResidual A θ q`. -/
def IsTwoSidedObliqueRightSol (A : Matrix n n 𝕜) (θ : 𝕜) (q p s : n → 𝕜) : Prop :=
  star p ⬝ᵥ s = 0 ∧
    (obliqueComplProj q p * (A - θ • 1) * obliqueComplProj q p) *ᵥ s = -jdResidual A θ q

/-- Definitional expansion of `IsTwoSidedObliqueRightSol`. -/
theorem isTwoSidedObliqueRightSol_def (A : Matrix n n 𝕜) (θ : 𝕜) (q p s : n → 𝕜) :
    IsTwoSidedObliqueRightSol A θ q p s ↔
      star p ⬝ᵥ s = 0 ∧
        (obliqueComplProj q p * (A - θ • 1) * obliqueComplProj q p) *ᵥ s =
          -jdResidual A θ q := by rfl

@[simp, grind =] theorem isTwoSidedObliqueRightSol_iff {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p s : n → 𝕜} :
    IsTwoSidedObliqueRightSol A θ q p s ↔
      star p ⬝ᵥ s = 0 ∧
        (obliqueComplProj q p * (A - θ • 1) * obliqueComplProj q p) *ᵥ s =
          -jdResidual A θ q := by rfl

/-- Solution predicate for the unnormalized two-sided left correction equation (Eq. (1.5)):
`star q ⬝ᵥ t = 0` and
`(obliqueComplProj p q * (Aᴴ - star θ • 1) * obliqueComplProj p q) *ᵥ t =
  -jdResidual Aᴴ (star θ) p`. -/
def IsTwoSidedObliqueLeftSol (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) : Prop :=
  star q ⬝ᵥ t = 0 ∧
    (obliqueComplProj p q * (Aᴴ - star θ • 1) * obliqueComplProj p q) *ᵥ t =
      -jdResidual Aᴴ (star θ) p

/-- Definitional expansion of `IsTwoSidedObliqueLeftSol`. -/
theorem isTwoSidedObliqueLeftSol_def (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) :
    IsTwoSidedObliqueLeftSol A θ q p t ↔
      star q ⬝ᵥ t = 0 ∧
        (obliqueComplProj p q * (Aᴴ - star θ • 1) * obliqueComplProj p q) *ᵥ t =
          -jdResidual Aᴴ (star θ) p := by rfl

@[simp, grind =] theorem isTwoSidedObliqueLeftSol_iff {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p t : n → 𝕜} :
    IsTwoSidedObliqueLeftSol A θ q p t ↔
      star q ⬝ᵥ t = 0 ∧
        (obliqueComplProj p q * (Aᴴ - star θ • 1) * obliqueComplProj p q) *ᵥ t =
          -jdResidual Aᴴ (star θ) p := by rfl

/-- Duality reducing `IsTwoSidedObliqueLeftSol` to `IsTwoSidedObliqueRightSol`
on `(Aᴴ, star θ, p, q)`. -/
theorem isTwoSidedObliqueLeftSol_iff_right (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) :
    IsTwoSidedObliqueLeftSol A θ q p t ↔ IsTwoSidedObliqueRightSol Aᴴ (star θ) p q t := by
  rfl

/-- Under `star q ⬝ᵥ p = 1`, `IsTwoSidedObliqueRightSol` reduces to `IsTwoSidedBiorthRightSol`. -/
theorem isTwoSidedObliqueRightSol_iff_isTwoSidedBiorthRightSol (A : Matrix n n 𝕜) (θ : 𝕜)
    {q p : n → 𝕜} (hqp : star q ⬝ᵥ p = 1) (s : n → 𝕜) :
    IsTwoSidedObliqueRightSol A θ q p s ↔ IsTwoSidedBiorthRightSol A θ q p s := by
  rw [isTwoSidedObliqueRightSol_iff, isTwoSidedBiorthRightSol_iff,
    obliqueComplProj_of_dotProduct_symm_eq_one hqp]

/-- Under `star q ⬝ᵥ p = 1`, `IsTwoSidedObliqueLeftSol` reduces to `IsTwoSidedBiorthLeftSol`. -/
theorem isTwoSidedObliqueLeftSol_iff_isTwoSidedBiorthLeftSol (A : Matrix n n 𝕜) (θ : 𝕜)
    {q p : n → 𝕜} (hqp : star q ⬝ᵥ p = 1) (t : n → 𝕜) :
    IsTwoSidedObliqueLeftSol A θ q p t ↔ IsTwoSidedBiorthLeftSol A θ q p t := by
  rw [isTwoSidedObliqueLeftSol_iff, isTwoSidedBiorthLeftSol_iff,
    obliqueComplProj_of_dotProduct_eq_one hqp]

/-- Solution predicate for the orthogonal-basis two-sided right correction equation
(Eq. (1.8)): `star q ⬝ᵥ s = 0` and
`(obliqueComplProj q p * (A - θ • 1) * rankOneOrthComplProj q) *ᵥ s = -jdResidual A θ q`. -/
def IsTwoSidedOrthRightSol (A : Matrix n n 𝕜) (θ : 𝕜) (q p s : n → 𝕜) : Prop :=
  star q ⬝ᵥ s = 0 ∧
    (obliqueComplProj q p * (A - θ • 1) * rankOneOrthComplProj q) *ᵥ s = -jdResidual A θ q

/-- Definitional expansion of `IsTwoSidedOrthRightSol`. -/
theorem isTwoSidedOrthRightSol_def (A : Matrix n n 𝕜) (θ : 𝕜) (q p s : n → 𝕜) :
    IsTwoSidedOrthRightSol A θ q p s ↔
      star q ⬝ᵥ s = 0 ∧
        (obliqueComplProj q p * (A - θ • 1) * rankOneOrthComplProj q) *ᵥ s =
          -jdResidual A θ q := by rfl

@[simp, grind =] theorem isTwoSidedOrthRightSol_iff {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p s : n → 𝕜} :
    IsTwoSidedOrthRightSol A θ q p s ↔
      star q ⬝ᵥ s = 0 ∧
        (obliqueComplProj q p * (A - θ • 1) * rankOneOrthComplProj q) *ᵥ s =
          -jdResidual A θ q := by rfl

/-- Solution predicate for the orthogonal-basis two-sided left correction equation
(Eq. (1.9)): `star p ⬝ᵥ t = 0` and
`(obliqueComplProj p q * (Aᴴ - star θ • 1) * rankOneOrthComplProj p) *ᵥ t =
  -jdResidual Aᴴ (star θ) p`. -/
def IsTwoSidedOrthLeftSol (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) : Prop :=
  star p ⬝ᵥ t = 0 ∧
    (obliqueComplProj p q * (Aᴴ - star θ • 1) * rankOneOrthComplProj p) *ᵥ t =
      -jdResidual Aᴴ (star θ) p

/-- Definitional expansion of `IsTwoSidedOrthLeftSol`. -/
theorem isTwoSidedOrthLeftSol_def (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) :
    IsTwoSidedOrthLeftSol A θ q p t ↔
      star p ⬝ᵥ t = 0 ∧
        (obliqueComplProj p q * (Aᴴ - star θ • 1) * rankOneOrthComplProj p) *ᵥ t =
          -jdResidual Aᴴ (star θ) p := by rfl

@[simp, grind =] theorem isTwoSidedOrthLeftSol_iff {A : Matrix n n 𝕜} {θ : 𝕜}
    {q p t : n → 𝕜} :
    IsTwoSidedOrthLeftSol A θ q p t ↔
      star p ⬝ᵥ t = 0 ∧
        (obliqueComplProj p q * (Aᴴ - star θ • 1) * rankOneOrthComplProj p) *ᵥ t =
          -jdResidual Aᴴ (star θ) p := by rfl

/-- Duality reducing `IsTwoSidedOrthLeftSol` to `IsTwoSidedOrthRightSol`
on `(Aᴴ, star θ, p, q)`. -/
theorem isTwoSidedOrthLeftSol_iff_right (A : Matrix n n 𝕜) (θ : 𝕜) (q p t : n → 𝕜) :
    IsTwoSidedOrthLeftSol A θ q p t ↔ IsTwoSidedOrthRightSol Aᴴ (star θ) p q t := by
  rfl

end TwoSidedObliqueField

end Papers.arxiv_1510_01073
