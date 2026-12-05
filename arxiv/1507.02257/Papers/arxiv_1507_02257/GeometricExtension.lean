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

public import Papers.arxiv_1507_02257.Pairings

/-!
# Geometric Poincaré Extension of Möbius Transformations

This module formalizes the geometric Poincaré extension of Möbius transformations via pencils of
orthogonal semicircles, right-angle hyperbolas, and focally orthogonal parabolas, together with
explicit elliptic, hyperbolic, and parabolic two-interval intersection coordinates, symmetry laws,
and $\mathrm{SL}(2, \mathbb{R})$ pencil common-point invariance from Vladimir V. Kisil, "Poincaré
Extension of Möbius Transformations" (`arXiv:1507.02257`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1507.02257».tauMoebiusDenom`, `Papers.«arxiv-1507.02257».tauMoebius`,
  `Papers.«arxiv-1507.02257».upperSemicircle`, `Papers.«arxiv-1507.02257».projUpperSemicircle`,
  `Papers.«arxiv-1507.02257».upperHalfMoebius`: unified elliptic-parabolic-hyperbolic fractional
  action on normalized $\tau$-isotropic matrices, upper-half-plane semicircles and projective
  geodesics, and classical Poincaré upper-half-plane pencil invariance.
* `Papers.«arxiv-1507.02257».rawPoincarePointEll`, `Papers.«arxiv-1507.02257».poincarePointEll`,
  `Papers.«arxiv-1507.02257».orthHyperbola`, `Papers.«arxiv-1507.02257».poincarePointHyp`,
  `Papers.«arxiv-1507.02257».upperPoincarePointHyp`: explicit elliptic and hyperbolic two-interval
  intersection coordinates, dilation/shift/inversion symmetries, and hyperbolic pencil common-point
  invariance under $\mathrm{SL}(2, \mathbb{R})$.
* `Papers.«arxiv-1507.02257».downFocalParabola`, `Papers.«arxiv-1507.02257».upFocalParabola`,
  `Papers.«arxiv-1507.02257».downFocalParabolaMat`, `Papers.«arxiv-1507.02257».rawPoincarePointPar`,
  `Papers.«arxiv-1507.02257».downPoincarePointPar`: non-orthogonality of non-degenerate vertical
  parabolas to the real line, downward- and upward-opened focally orthogonal parabolas, intersection
  formulas, and parabolic pencil common-point invariance under $\mathrm{SL}(2, \mathbb{R})$.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 2, Eq. (1), Lemma 1, and Eqs. (2)–(4): `tauMoebiusDenom`,
  `tauMoebius`, `sl2_conj_normIsoMat`, `upperSemicircle`, `mem_upperSemicircle_iff_isTauOrthogonal`,
  `projUpperSemicircle`, `projUpperSemicircle_ofReal_ofReal`, `projUpperSemicircle_ofReal_infty`,
  `upperHalfMoebius`, `sl2_conj_normIsoMat_neg_one`, `mem_projUpperSemicircle_smul_of_mem`,
  `projUpperSemicircle_pencil_common_point`, `upperSemicircle_pencil_common_point`,
  `rawPoincarePointEll`, `poincarePointEll`, `upperSemicircle_inter_eq_singleton`,
  `poincarePointEll_smul`, `poincarePointEll_add`, `poincarePointEll_neg_inv`, `orthHyperbola`,
  `poincarePointHyp`, `upperPoincarePointHyp`, `orthHyperbola_inter_eq_pair`,
  `orthHyperbola_pencil_common_point`, `isTauIsotropic_one_pencil_common_point`,
  `no_nondegenerate_parabola_orthogonal_realLineMat`, `downFocalParabola`, `upFocalParabola`,
  `downFocalParabola_vertex_and_focus`, `downFocalParabolaMat`, `sl2_conj_downFocalParabolaMat`,
  `rawPoincarePointPar`, `downPoincarePointPar`, `downPoincarePointPar_mem_inter`,
  `downFocalParabola_inter_eq_pair`, `downFocalParabola_pencil_common_point`,
  `isTauIsotropic_zero_pencil_common_point`.

## Formalization notes

* Section 2 (Eq. (2), lines 549–552 of `poincare-extension.tex` in `arXiv:1507.02257`): for
  $x < x' < y < y'$, the denominator $x + y - x' - y'$ is strictly negative while the square root
  is strictly positive, so the ordinate in Eq. (2) is strictly negative
  (`rawPoincarePointEll_snd_neg`, `rawPoincarePointEll_counterexample`); negating the
  second-coordinate denominator to $x' + y' - x - y$ gives the upper-half-plane intersection point
  (`upperSemicircle_inter_eq_singleton`, `poincarePointEll_neg_inv`).
* Section 2 (Eq. (4), lines 615–626 of `poincare-extension.tex` in `arXiv:1507.02257`): the
  ordinate in Eq. (4) has the sign of the upward-opened focally orthogonal parabola
  $u^2 - (x + y) u + x y - (y - x) v = 0$ rather than the downward-opened parabola
  $u^2 - (x + y) u + x y + (y - x) v = 0$ (`rawPoincarePointPar_counterexample`,
  `rawPoincarePointPar_mem_upFocalParabola_inter`); negating the second coordinate yields the
  intersection of the downward-opened focally orthogonal parabolas
  (`downPoincarePointPar_mem_inter`, `downFocalParabola_inter_eq_pair`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Semicircles, Projective Geodesics, and Poincaré Upper-Half-Plane Action -/

private lemma toGL_smul_ne_zero (g : SL(2, ℝ)) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec u ≠ 0 := by
  intro h0
  have hinv := congrArg ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).mulVec h0
  have hm : ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] at hinv
  exact hu hinv

/-- Left scalar linearity of the EPH matrix pairing `ephPairing τ`. -/
theorem ephPairing_smul_left (τ c : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing τ (c • Q) R = c * ephPairing τ Q R := by
  rw [← extCycleEquiv.apply_symm_apply Q, ← extCycleEquiv.apply_symm_apply R, ← map_smul,
    ephPairing_extCycleEquiv, ephPairing_extCycleEquiv, ephVecPairing_def, ephVecPairing_def]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Right scalar linearity of the EPH matrix pairing `ephPairing τ`. -/
theorem ephPairing_smul_right (τ c : ℝ) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    ephPairing τ Q (c • R) = c * ephPairing τ Q R := by
  rw [ephPairing_comm, ephPairing_smul_left, ephPairing_comm]

/-- Left nonzero scalar invariance of `IsTauOrthogonal τ`. -/
theorem isTauOrthogonal_smul_left_iff {τ c : ℝ} (hc : c ≠ 0) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauOrthogonal τ (c • Q) R ↔ IsTauOrthogonal τ Q R := by
  rw [isTauOrthogonal_iff, isTauOrthogonal_iff, ephPairing_smul_left, mul_eq_zero]; simp [hc]

/-- Right nonzero scalar invariance of `IsTauOrthogonal τ`. -/
theorem isTauOrthogonal_smul_right_iff {τ c : ℝ} (hc : c ≠ 0) (Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsTauOrthogonal τ Q (c • R) ↔ IsTauOrthogonal τ Q R := by
  rw [isTauOrthogonal_iff, isTauOrthogonal_iff, ephPairing_smul_right, mul_eq_zero]; simp [hc]

/-- `SL(2, ℝ)` conjugation preserves `τ`-isotropy of `2 × 2` real matrices. -/
theorem isTauIsotropic_sl2_conj (g : SL(2, ℝ)) (τ : ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : IsTauIsotropic τ Q) : IsTauIsotropic τ
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rwa [isTauIsotropic_iff, ephPairing_sl2_conj, ← isTauIsotropic_iff]

/-- `SL(2, ℝ)` conjugation preserves `τ`-orthogonality of `2 × 2` real matrices. -/
theorem isTauOrthogonal_sl2_conj (g : SL(2, ℝ)) (τ : ℝ) {Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQR : IsTauOrthogonal τ Q R) : IsTauOrthogonal τ
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * Q * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * R * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rwa [isTauOrthogonal_iff, ephPairing_sl2_conj, ← isTauOrthogonal_iff]

/-- Denominator `(g₁₀ u + g₁₁)² - τ (g₁₀ v)²` of the fractional `SL(2, ℝ)` action on normalized
`τ`-isotropic matrices `normIsoMat τ (u, v)`. -/
def tauMoebiusDenom (τ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ :=
  (g 1 0 * p.1 + g 1 1) ^ 2 - τ * (g 1 0 * p.2) ^ 2

/-- Definitional unfolding of `tauMoebiusDenom`. -/
theorem tauMoebiusDenom_def (τ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    tauMoebiusDenom τ g p = (g 1 0 * p.1 + g 1 1) ^ 2 - τ * (g 1 0 * p.2) ^ 2 := rfl

/-- Unified EPH Poincaré fractional-linear action of `g : SL(2, ℝ)` on `(u, v) ∈ ℝ × ℝ` induced
by conjugation on normalized `τ`-isotropic matrices `normIsoMat τ`. -/
noncomputable def tauMoebius (τ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) - τ * g 0 0 * g 1 0 * p.2 ^ 2) /
      tauMoebiusDenom τ g p, p.2 / tauMoebiusDenom τ g p)

/-- Definitional unfolding of `tauMoebius`. -/
theorem tauMoebius_def (τ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    tauMoebius τ g p =
      (((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) - τ * g 0 0 * g 1 0 * p.2 ^ 2) /
          tauMoebiusDenom τ g p, p.2 / tauMoebiusDenom τ g p) := rfl

/-- Away from poles `tauMoebiusDenom τ g p ≠ 0`, `SL(2, ℝ)` conjugation scales `normIsoMat τ p`
to `tauMoebiusDenom τ g p • normIsoMat τ (tauMoebius τ g p)`. -/
theorem sl2_conj_normIsoMat (τ : ℝ) (g : SL(2, ℝ)) {p : ℝ × ℝ}
    (hden : tauMoebiusDenom τ g p ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat τ p *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      tauMoebiusDenom τ g p • normIsoMat τ (tauMoebius τ g p) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hmul : (sl2RepMat g).mulVec ![p.2, p.1, 1, p.1 ^ 2 - τ * p.2 ^ 2] =
      ![p.2,
        (g 1 0 * g 0 1 + g 0 0 * g 1 1) * p.1 + g 0 1 * g 1 1 +
          g 1 0 * g 0 0 * (p.1 ^ 2 - τ * p.2 ^ 2),
        2 * g 1 0 * g 1 1 * p.1 + g 1 1 ^ 2 + g 1 0 ^ 2 * (p.1 ^ 2 - τ * p.2 ^ 2),
        2 * g 0 0 * g 0 1 * p.1 + g 0 1 ^ 2 + g 0 0 ^ 2 * (p.1 ^ 2 - τ * p.2 ^ 2)] := by
    ext r; fin_cases r <;> simp [sl2RepMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [normIsoMat_def, ← extCycleEquiv_sl2RepMat_mulVec, hmul, normIsoMat_def, ← map_smul]
  congr 1; ext r; fin_cases r
  · change p.2 = tauMoebiusDenom τ g p * (p.2 / tauMoebiusDenom τ g p)
    exact (mul_div_cancel₀ p.2 hden).symm
  · change (g 1 0 * g 0 1 + g 0 0 * g 1 1) * p.1 + g 0 1 * g 1 1 +
        g 1 0 * g 0 0 * (p.1 ^ 2 - τ * p.2 ^ 2) =
      tauMoebiusDenom τ g p *
        (((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) - τ * g 0 0 * g 1 0 * p.2 ^ 2) /
          tauMoebiusDenom τ g p)
    rw [mul_div_cancel₀ _ hden]; ring
  · change 2 * g 1 0 * g 1 1 * p.1 + g 1 1 ^ 2 + g 1 0 ^ 2 * (p.1 ^ 2 - τ * p.2 ^ 2) =
      tauMoebiusDenom τ g p * 1
    rw [tauMoebiusDenom_def]; ring
  · change 2 * g 0 0 * g 0 1 * p.1 + g 0 1 ^ 2 + g 0 0 ^ 2 * (p.1 ^ 2 - τ * p.2 ^ 2) =
      tauMoebiusDenom τ g p *
        ((((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) - τ * g 0 0 * g 1 0 * p.2 ^ 2) /
            tauMoebiusDenom τ g p) ^ 2 -
          τ * (p.2 / tauMoebiusDenom τ g p) ^ 2)
    field_simp [hden]; rw [tauMoebiusDenom_def]
    linear_combination -τ * p.2 ^ 2 * (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hdet

/-- Upper-half-plane Euclidean semicircle with real-axis diameter endpoints `x` and `y`. -/
def upperSemicircle (x y : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ (p.1 - (x + y) / 2) ^ 2 + p.2 ^ 2 = ((x - y) / 2) ^ 2}

/-- Definitional unfolding of `upperSemicircle`. -/
theorem upperSemicircle_def (x y : ℝ) : upperSemicircle x y =
    {p : ℝ × ℝ | 0 < p.2 ∧ (p.1 - (x + y) / 2) ^ 2 + p.2 ^ 2 = ((x - y) / 2) ^ 2} := rfl

/-- Pointwise membership criterion for `upperSemicircle x y`. -/
@[simp, grind =] theorem mem_upperSemicircle_iff (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ upperSemicircle x y ↔
      0 < p.2 ∧ (p.1 - (x + y) / 2) ^ 2 + p.2 ^ 2 = ((x - y) / 2) ^ 2 := Iff.rfl

/-- Symmetry of `upperSemicircle x y` under swapping the diameter endpoints `x` and `y`. -/
theorem upperSemicircle_comm (x y : ℝ) : upperSemicircle y x = upperSemicircle x y := by
  ext p; simp only [mem_upperSemicircle_iff]
  exact ⟨fun ⟨hp, heq⟩ ↦ ⟨hp, by linear_combination heq⟩,
    fun ⟨hp, heq⟩ ↦ ⟨hp, by linear_combination heq⟩⟩

/-- When `x = y`, the open upper-half-plane semicircle `upperSemicircle x x` is empty. -/
@[simp, grind =] theorem upperSemicircle_self (x : ℝ) : upperSemicircle x x = ∅ := by
  ext p; simp only [mem_upperSemicircle_iff, mem_empty_iff_false, iff_false, not_and]
  intro hp heq; nlinarith [sq_nonneg (p.1 - (x + x) / 2), sq_pos_of_pos hp]

/-- Equivalence between the Euclidean circle equation with diameter `[x, y]` and
`(-1)`-orthogonality between `cycleMat x y` and `normIsoMat (-1) p`. -/
theorem isTauOrthogonal_neg_one_cycleMat_normIsoMat_neg_one_iff (x y : ℝ) (p : ℝ × ℝ) :
    IsTauOrthogonal (-1) (cycleMat x y) (normIsoMat (-1) p) ↔
      (p.1 - (x + y) / 2) ^ 2 + p.2 ^ 2 = ((x - y) / 2) ^ 2 := by
  rw [← extCycleEquiv_cycleMat x y]
  have h := isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff (-1) 0 ((x + y) / 2) 1 (x * y)
    p.1 p.2
  rw [Prod.mk.eta] at h; rw [h]
  exact ⟨fun heq ↦ by linear_combination heq, fun heq ↦ by linear_combination heq⟩

/-- Characterization of `upperSemicircle x y` via `IsTauOrthogonal (-1)` and `normIsoMat (-1)`. -/
theorem mem_upperSemicircle_iff_isTauOrthogonal (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ upperSemicircle x y ↔
      0 < p.2 ∧ IsTauOrthogonal (-1) (cycleMat x y) (normIsoMat (-1) p) := by
  rw [mem_upperSemicircle_iff, isTauOrthogonal_neg_one_cycleMat_normIsoMat_neg_one_iff]

/-- Homogeneous upper-half-plane geodesic determined by projective endpoints `q₁, q₂` on
`ℙ ℝ (Fin 2 → ℝ)`, unifying Euclidean semicircles and vertical rays. -/
def projUpperSemicircle (q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ IsTauOrthogonal (-1) (homogCycleMat q₁.rep q₂.rep) (normIsoMat (-1) p)}

/-- Definitional unfolding of `projUpperSemicircle`. -/
theorem projUpperSemicircle_def (q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)) : projUpperSemicircle q₁ q₂ =
    {p : ℝ × ℝ |
      0 < p.2 ∧ IsTauOrthogonal (-1) (homogCycleMat q₁.rep q₂.rep) (normIsoMat (-1) p)} := rfl

/-- Representative-independence of `projUpperSemicircle` on nonzero vectors `u, v : Fin 2 → ℝ`. -/
@[simp, grind =] theorem mem_projUpperSemicircle_mk_iff {u v : Fin 2 → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (p : ℝ × ℝ) :
    p ∈ projUpperSemicircle (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) ↔
      0 < p.2 ∧ IsTauOrthogonal (-1) (homogCycleMat u v) (normIsoMat (-1) p) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [projUpperSemicircle_def, Set.mem_ofPred_eq, ← ha, ← hb, Units.smul_def, Units.smul_def,
    homogCycleMat_smul_smul, isTauOrthogonal_smul_left_iff (mul_ne_zero a.ne_zero b.ne_zero)]

/-- Symmetry of `projUpperSemicircle q₁ q₂` in its two projective endpoints. -/
theorem projUpperSemicircle_comm (q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)) :
    projUpperSemicircle q₂ q₁ = projUpperSemicircle q₁ q₂ := by
  ext p; rw [projUpperSemicircle_def, projUpperSemicircle_def, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, homogCycleMat_comm]

/-- For two finite endpoints `ofReal x` and `ofReal y`, `projUpperSemicircle` coincides with
`upperSemicircle x y`. -/
@[simp, grind =] theorem projUpperSemicircle_ofReal_ofReal (x y : ℝ) :
    projUpperSemicircle (Projectivization.ofReal x) (Projectivization.ofReal y) =
      upperSemicircle x y := by
  ext p; rw [Projectivization.ofReal_def, Projectivization.ofReal_def,
    mem_projUpperSemicircle_mk_iff, homogCycleMat_affine, mem_upperSemicircle_iff_isTauOrthogonal]

/-- For `ofReal x` and `infty`, `projUpperSemicircle` is the vertical ray
`{p | 0 < p.2 ∧ p.1 = x}`. -/
@[simp, grind =] theorem projUpperSemicircle_ofReal_infty (x : ℝ) :
    projUpperSemicircle (Projectivization.ofReal x) Projectivization.infty =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.1 = x} := by
  have hmat : homogCycleMat ![x, 1] ![1, 0] = extCycleEquiv ![0, 2⁻¹, 0, x] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  ext p; rw [Projectivization.ofReal_def, Projectivization.infty_def,
    mem_projUpperSemicircle_mk_iff, hmat, Set.mem_ofPred_eq]
  have h := isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff (-1) 0 2⁻¹ 0 x p.1 p.2
  rw [Prod.mk.eta] at h; rw [h]
  exact and_congr_right fun _ ↦ ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩

/-- For `infty` and `ofReal x`, `projUpperSemicircle` is the vertical ray
`{p | 0 < p.2 ∧ p.1 = x}`. -/
@[simp, grind =] theorem projUpperSemicircle_infty_ofReal (x : ℝ) :
    projUpperSemicircle Projectivization.infty (Projectivization.ofReal x) =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.1 = x} := by
  rw [projUpperSemicircle_comm, projUpperSemicircle_ofReal_infty]

/-- For two ideal endpoints `infty`, `projUpperSemicircle infty infty` is empty. -/
@[simp, grind =] theorem projUpperSemicircle_infty_infty :
    projUpperSemicircle Projectivization.infty Projectivization.infty = ∅ := by
  have hmat : homogCycleMat ![(1 : ℝ), 0] ![1, 0] = extCycleEquiv ![0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  ext p; rw [Projectivization.infty_def, mem_projUpperSemicircle_mk_iff, hmat, mem_empty_iff_false,
    iff_false, not_and]; intro _ horth
  have h := (isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff (-1) 0 0 0 1 p.1 p.2).mp
    (by simpa using horth)
  linarith

/-- Classical Poincaré upper-half-plane Möbius action of `g : SL(2, ℝ)` on `p = (u, v) ∈ ℝ × ℝ`. -/
noncomputable def upperHalfMoebius (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) + g 0 0 * g 1 0 * p.2 ^ 2) /
      ((g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2),
    p.2 / ((g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2))

/-- Definitional unfolding of `upperHalfMoebius`. -/
theorem upperHalfMoebius_def (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    upperHalfMoebius g p =
      (((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) + g 0 0 * g 1 0 * p.2 ^ 2) /
          ((g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2),
        p.2 / ((g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2)) := rfl

/-- `tauMoebius (-1)` specializes to the classical upper-half-plane action `upperHalfMoebius`. -/
theorem tauMoebius_neg_one_eq_upperHalfMoebius (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    tauMoebius (-1) g p = upperHalfMoebius g p := by
  apply Prod.ext <;> dsimp only [tauMoebius_def, tauMoebiusDenom_def, upperHalfMoebius_def] <;> ring

/-- Strict positivity of the denominator `(g₁₀ u + g₁₁)² + (g₁₀ v)²` whenever `v ≠ 0`. -/
theorem upperHalfMoebius_denom_pos_of_snd_ne_zero (g : SL(2, ℝ)) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    0 < (g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2 := by
  by_contra hle; push Not at hle
  have hsq : g 1 0 * p.2 = 0 ∧ g 1 0 * p.1 + g 1 1 = 0 :=
    ⟨by nlinarith [sq_nonneg (g 1 0 * p.1 + g 1 1), sq_nonneg (g 1 0 * p.2)],
      by nlinarith [sq_nonneg (g 1 0 * p.1 + g 1 1), sq_nonneg (g 1 0 * p.2)]⟩
  have hg10 : g 1 0 = 0 := (mul_eq_zero.mp hsq.1).resolve_right hp
  have hg11 : g 1 1 = 0 := by simpa [hg10] using hsq.2
  have hdet := g.2; rw [Matrix.det_fin_two, hg10, hg11] at hdet; norm_num at hdet

/-- `upperHalfMoebius g` preserves the open upper half-plane `{p : ℝ × ℝ | 0 < p.2}`. -/
theorem upperHalfMoebius_snd_pos (g : SL(2, ℝ)) {p : ℝ × ℝ} (hp : 0 < p.2) :
    0 < (upperHalfMoebius g p).2 :=
  div_pos hp (upperHalfMoebius_denom_pos_of_snd_ne_zero g hp.ne')

/-- Matrix similarity covariance of `normIsoMat (-1) p` under `SL(2, ℝ)` whenever the denominator
`(g₁₀ u + g₁₁)² + (g₁₀ v)²` is nonzero. -/
theorem sl2_conj_normIsoMat_neg_one_of_denom_ne_zero (g : SL(2, ℝ)) {p : ℝ × ℝ}
    (hden : (g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat (-1) p *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2) •
        normIsoMat (-1) (upperHalfMoebius g p) := by
  have hd : tauMoebiusDenom (-1) g p = (g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2 := by
    rw [tauMoebiusDenom_def]; ring
  rw [← tauMoebius_neg_one_eq_upperHalfMoebius, ← hd]; exact sl2_conj_normIsoMat (-1) g (hd ▸ hden)

/-- Matrix similarity covariance of `normIsoMat (-1) p` under `SL(2, ℝ)` on `0 < p.2`. -/
theorem sl2_conj_normIsoMat_neg_one (g : SL(2, ℝ)) {p : ℝ × ℝ} (hp : 0 < p.2) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat (-1) p *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g 1 0 * p.1 + g 1 1) ^ 2 + (g 1 0 * p.2) ^ 2) •
        normIsoMat (-1) (upperHalfMoebius g p) :=
  sl2_conj_normIsoMat_neg_one_of_denom_ne_zero g
    (upperHalfMoebius_denom_pos_of_snd_ne_zero g hp.ne').ne'

/-- Identity law for `upperHalfMoebius` on `ℝ × ℝ`. -/
@[simp, grind =] theorem upperHalfMoebius_one (p : ℝ × ℝ) : upperHalfMoebius 1 p = p := by
  ext <;> simp [upperHalfMoebius_def]

/-- Associativity of `upperHalfMoebius` on the open upper half-plane `0 < p.2`. -/
theorem upperHalfMoebius_mul (g h : SL(2, ℝ)) {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfMoebius (g * h) p = upperHalfMoebius g (upperHalfMoebius h p) := by
  have hhp : 0 < (upperHalfMoebius h p).2 := upperHalfMoebius_snd_pos h hp
  have hconj :
      ((g * h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat (-1) p *
        (((g * h)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) *
        ((h : Matrix (Fin 2) (Fin 2) ℝ) * normIsoMat (-1) p *
          ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Matrix.mul_assoc]
  rw [sl2_conj_normIsoMat_neg_one (g * h) hp, sl2_conj_normIsoMat_neg_one h hp, Matrix.mul_smul,
    Matrix.smul_mul, sl2_conj_normIsoMat_neg_one g hhp, smul_smul] at hconj
  have hc : ((g * h) 1 0 * p.1 + (g * h) 1 1) ^ 2 + ((g * h) 1 0 * p.2) ^ 2 =
      ((h 1 0 * p.1 + h 1 1) ^ 2 + (h 1 0 * p.2) ^ 2) *
        ((g 1 0 * (upperHalfMoebius h p).1 + g 1 1) ^ 2 +
          (g 1 0 * (upperHalfMoebius h p).2) ^ 2) := by
    simpa only [Pi.smul_apply, Matrix.smul_apply, normIsoMat_one_zero, smul_eq_mul, mul_one]
      using congrFun (congrFun hconj 1) 0
  have hc0 := (upperHalfMoebius_denom_pos_of_snd_ne_zero (g * h) hp.ne').ne'
  rw [← hc] at hconj
  exact (normIsoEquiv (-1)).injective (Subtype.ext (smul_right_injective _ hc0 hconj))

/-- Equivariance of homogeneous upper-half-plane geodesics under `SL(2, ℝ)`: for `0 < p.2`,
`upperHalfMoebius g p ∈ projUpperSemicircle (g • q₁) (g • q₂)` iff
`p ∈ projUpperSemicircle q₁ q₂`. -/
theorem upperHalfMoebius_mem_projUpperSemicircle_iff (g : SL(2, ℝ))
    (q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)) {p : ℝ × ℝ} (hp : 0 < p.2) :
    upperHalfMoebius g p ∈ projUpperSemicircle (g • q₁) (g • q₂) ↔
      p ∈ projUpperSemicircle q₁ q₂ := by
  induction q₁ using Projectivization.ind with | h u hu =>
  induction q₂ using Projectivization.ind with | h v hv =>
  have hsmul₁ : g • Projectivization.mk ℝ u hu =
      Projectivization.mk ℝ ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec u) (toGL_smul_ne_zero g hu) :=
    Projectivization.smul_mk (Matrix.SpecialLinearGroup.toGL g) hu
  have hsmul₂ : g • Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) (toGL_smul_ne_zero g hv) :=
    Projectivization.smul_mk (Matrix.SpecialLinearGroup.toGL g) hv
  rw [hsmul₁, hsmul₂, mem_projUpperSemicircle_mk_iff, mem_projUpperSemicircle_mk_iff]
  have hden := (upperHalfMoebius_denom_pos_of_snd_ne_zero g hp.ne').ne'
  rw [← sl2_conj_homogCycleMat g u v, ← isTauOrthogonal_smul_right_iff hden,
    ← sl2_conj_normIsoMat_neg_one g hp, isTauOrthogonal_iff, ephPairing_sl2_conj,
    ← isTauOrthogonal_iff]
  exact ⟨fun ⟨_, horth⟩ ↦ ⟨hp, horth⟩, fun ⟨_, horth⟩ ↦ ⟨upperHalfMoebius_snd_pos g hp, horth⟩⟩

/-- Forward equivariance of `projUpperSemicircle`: if `p₀ ∈ projUpperSemicircle q₁ q₂`, then
`upperHalfMoebius g p₀ ∈ projUpperSemicircle (g • q₁) (g • q₂)`. -/
theorem mem_projUpperSemicircle_smul_of_mem (g : SL(2, ℝ)) {q₁ q₂ : ℙ ℝ (Fin 2 → ℝ)}
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ projUpperSemicircle q₁ q₂) :
    upperHalfMoebius g p₀ ∈ projUpperSemicircle (g • q₁) (g • q₂) :=
  (upperHalfMoebius_mem_projUpperSemicircle_iff g q₁ q₂ hp₀.1).mpr hp₀

/-- Projective pencil common-point theorem: if an indexed family of homogeneous upper-half-plane
geodesics shares a common point `p₀`, then their `SL(2, ℝ)` images share `upperHalfMoebius g p₀`. -/
theorem projUpperSemicircle_pencil_common_point (g : SL(2, ℝ)) {ι : Sort*}
    {q₁ q₂ : ι → ℙ ℝ (Fin 2 → ℝ)} {p₀ : ℝ × ℝ}
    (hp₀ : ∀ i : ι, p₀ ∈ projUpperSemicircle (q₁ i) (q₂ i)) :
    ∀ i : ι, upperHalfMoebius g p₀ ∈ projUpperSemicircle (g • q₁ i) (g • q₂ i) :=
  fun i ↦ mem_projUpperSemicircle_smul_of_mem g (hp₀ i)

/-- Single-semicircle affine Möbius equivariance away from real poles `g₁₀ x + g₁₁ = 0` and
`g₁₀ y + g₁₁ = 0`. -/
theorem mem_upperSemicircle_moebius_of_mem (g : SL(2, ℝ)) {x y : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ upperSemicircle x y) (hx : g 1 0 * x + g 1 1 ≠ 0) (hy : g 1 0 * y + g 1 1 ≠ 0) :
    upperHalfMoebius g p₀ ∈
      upperSemicircle ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1))
        ((g 0 0 * y + g 0 1) / (g 1 0 * y + g 1 1)) := by
  rw [← projUpperSemicircle_ofReal_ofReal] at hp₀ ⊢
  rw [← sl2_smul_ofReal_of_ne_zero g hx, ← sl2_smul_ofReal_of_ne_zero g hy]
  exact mem_projUpperSemicircle_smul_of_mem g hp₀

/-- Affine pencil common-point theorem: if an indexed pencil of upper-half-plane semicircles shares
a common point `p₀` and none of the diameter endpoints is a pole of `g : SL(2, ℝ)`, then all
Möbius-image semicircles share the common point `upperHalfMoebius g p₀`. -/
theorem upperSemicircle_pencil_common_point (g : SL(2, ℝ)) {ι : Sort*} {x y : ι → ℝ}
    {p₀ : ℝ × ℝ} (hp₀ : ∀ i : ι, p₀ ∈ upperSemicircle (x i) (y i))
    (hx : ∀ i : ι, g 1 0 * x i + g 1 1 ≠ 0) (hy : ∀ i : ι, g 1 0 * y i + g 1 1 ≠ 0) :
    ∀ i : ι, upperHalfMoebius g p₀ ∈
      upperSemicircle ((g 0 0 * x i + g 0 1) / (g 1 0 * x i + g 1 1))
        ((g 0 0 * y i + g 0 1) / (g 1 0 * y i + g 1 1)) :=
  fun i ↦ mem_upperSemicircle_moebius_of_mem g (hp₀ i) (hx i) (hy i)

/-! ### 2. Elliptic Intersection Formula, Symmetries, and Sign Analysis -/

/-- Unrepaired elliptic intersection coordinate pair with denominator `x + y - x' - y'` in both
components. -/
noncomputable def rawPoincarePointEll (x y x' y' : ℝ) : ℝ × ℝ :=
  ((x * y - x' * y') / (x + y - x' - y'),
    Real.sqrt ((x - y') * (x - x') * (x' - y) * (y - y')) / (x + y - x' - y'))

/-- Definitional unfolding of `rawPoincarePointEll`. -/
theorem rawPoincarePointEll_def (x y x' y' : ℝ) :
    rawPoincarePointEll x y x' y' =
      ((x * y - x' * y') / (x + y - x' - y'),
        Real.sqrt ((x - y') * (x - x') * (x' - y) * (y - y')) / (x + y - x' - y')) := rfl

/-- Repaired upper-half-plane elliptic intersection point of `upperSemicircle x y` and
`upperSemicircle x' y'` for overlapping intervals `x < x' < y < y'`. -/
noncomputable def poincarePointEll (x y x' y' : ℝ) : ℝ × ℝ :=
  ((x * y - x' * y') / (x + y - x' - y'),
    Real.sqrt ((x - y') * (x - x') * (x' - y) * (y - y')) / (x' + y' - x - y))

/-- Definitional unfolding of `poincarePointEll`. -/
theorem poincarePointEll_def (x y x' y' : ℝ) :
    poincarePointEll x y x' y' =
      ((x * y - x' * y') / (x + y - x' - y'),
        Real.sqrt ((x - y') * (x - x') * (x' - y) * (y - y')) / (x' + y' - x - y)) := rfl

private lemma ell_radicand_pos {x y x' y' : ℝ}
    (hxx' : x < x') (hx'y : x' < y) (hyy' : y < y') :
    0 < (x - y') * (x - x') * (x' - y) * (y - y') := by
  have h1 : 0 < (x - y') * (x - x') := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h2 : 0 < (x' - y) * (y - y') := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  linear_combination mul_pos h1 h2

private lemma ell_ord_sq_identity {x y x' y' : ℝ} (hden : x + y - x' - y' ≠ 0) :
    (((x * y - x' * y') / (x + y - x' - y') - (x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2) *
        (x' + y' - x - y) ^ 2 =
      -((x - y') * (x - x') * (x' - y) * (y - y')) := by
  field_simp [hden]; ring

/-- For every ordered quadruple `x < x' < y < y'`, `rawPoincarePointEll x y x' y'` has strictly
negative second coordinate and hence lies outside the open upper half-plane `{p | 0 < p.2}`. -/
theorem rawPoincarePointEll_snd_neg {x y x' y' : ℝ}
    (hxx' : x < x') (hx'y : x' < y) (hyy' : y < y') :
    (rawPoincarePointEll x y x' y').2 < 0 ∧
      rawPoincarePointEll x y x' y' ∉ {p : ℝ × ℝ | 0 < p.2} := by
  have hnum := Real.sqrt_pos.mpr (ell_radicand_pos hxx' hx'y hyy')
  have hneg : (rawPoincarePointEll x y x' y').2 < 0 := div_neg_of_pos_of_neg hnum (by linarith)
  exact ⟨hneg, fun hpos ↦ not_lt_of_gt hneg hpos⟩

/-- Concrete counterexample at `x = -2, y = 2⁻¹, x' = -1, y' = 1` (`x < x' < y < y'` with
`y = -x⁻¹` and `y' = -x'⁻¹`), where `rawPoincarePointEll (-2) 2⁻¹ (-1) 1 = (0, -1) ≠ (0, 1)`. -/
theorem rawPoincarePointEll_counterexample :
    (-2 : ℝ) < -1 ∧ (-1 : ℝ) < 2⁻¹ ∧ (2⁻¹ : ℝ) < 1 ∧
      (2⁻¹ : ℝ) = -(-2 : ℝ)⁻¹ ∧ (1 : ℝ) = -(-1 : ℝ)⁻¹ ∧
      rawPoincarePointEll (-2) 2⁻¹ (-1) 1 = (0, -1) ∧
      rawPoincarePointEll (-2) 2⁻¹ (-1) 1 ≠ (0, 1) := by
  have hrad : ((-2 : ℝ) - 1) * (-2 - -1) * (-1 - 2⁻¹) * (2⁻¹ - 1) = (3 / 2 : ℝ) ^ 2 := by norm_num
  have heq : rawPoincarePointEll (-2) 2⁻¹ (-1) 1 = (0, -1) := by
    rw [rawPoincarePointEll_def]; apply Prod.ext
    · norm_num
    · dsimp only; rw [hrad, Real.sqrt_sq (by positivity)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, heq, ?_⟩
  rw [heq]; intro h; have h2 := congrArg Prod.snd h; norm_num at h2

/-- For `x < x' < y < y'`, `poincarePointEll x y x' y'` lies in the open upper half-plane. -/
theorem poincarePointEll_snd_pos {x y x' y' : ℝ}
    (hxx' : x < x') (hx'y : x' < y) (hyy' : y < y') :
    0 < (poincarePointEll x y x' y').2 :=
  div_pos (Real.sqrt_pos.mpr (ell_radicand_pos hxx' hx'y hyy')) (by linarith)

/-- For `x < x' < y < y'`, the exact intersection of `upperSemicircle x y` and
`upperSemicircle x' y'` is the singleton `{poincarePointEll x y x' y'}`. -/
theorem upperSemicircle_inter_eq_singleton {x y x' y' : ℝ}
    (hxx' : x < x') (hx'y : x' < y) (hyy' : y < y') :
    upperSemicircle x y ∩ upperSemicircle x' y' = {poincarePointEll x y x' y'} := by
  have hden : x + y - x' - y' ≠ 0 := by linarith
  have hden' : 0 < x' + y' - x - y := by linarith
  have hrad := (ell_radicand_pos hxx' hx'y hyy').le
  have hvpos := poincarePointEll_snd_pos hxx' hx'y hyy'
  have hvsq :
      ((poincarePointEll x y x' y').1 - (x + y) / 2) ^ 2 + (poincarePointEll x y x' y').2 ^ 2 =
        ((x - y) / 2) ^ 2 := by
    have hid := ell_ord_sq_identity hden
    have hs : (poincarePointEll x y x' y').2 ^ 2 * (x' + y' - x - y) ^ 2 =
        (x - y') * (x - x') * (x' - y) * (y - y') := by
      rw [poincarePointEll_def]; dsimp only
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden'.ne'), Real.sq_sqrt hrad]
    have hmul :
        (((poincarePointEll x y x' y').1 - (x + y) / 2) ^ 2 +
            (poincarePointEll x y x' y').2 ^ 2 - ((x - y) / 2) ^ 2) *
          (x' + y' - x - y) ^ 2 = 0 := by
      rw [poincarePointEll_def]; dsimp only; rw [poincarePointEll_def] at hs; dsimp only at hs
      linear_combination hid + hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hden'.ne'))
  have hvsq' :
      ((poincarePointEll x y x' y').1 - (x' + y') / 2) ^ 2 + (poincarePointEll x y x' y').2 ^ 2 =
        ((x' - y') / 2) ^ 2 := by
    have hlin :
        ((poincarePointEll x y x' y').1 - (x' + y') / 2) ^ 2 - ((x' - y') / 2) ^ 2 =
          ((poincarePointEll x y x' y').1 - (x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 := by
      rw [poincarePointEll_def]; dsimp only; field_simp [hden]; ring
    linarith [hvsq, hlin]
  ext p; simp only [mem_inter_iff, mem_upperSemicircle_iff, mem_singleton_iff]
  refine ⟨fun ⟨⟨hppos, hp1⟩, ⟨_, hp2⟩⟩ ↦ ?_,
    fun hp ↦ by subst hp; exact ⟨⟨hvpos, hvsq⟩, ⟨hvpos, hvsq'⟩⟩⟩
  have hu : (x + y - x' - y') * p.1 = x * y - x' * y' := by linear_combination hp2 - hp1
  have hp1_eq : p.1 = (poincarePointEll x y x' y').1 := by
    rw [poincarePointEll_def]; dsimp only; exact eq_div_of_mul_eq hden (by linarith)
  have hp2_sq : p.2 ^ 2 = (poincarePointEll x y x' y').2 ^ 2 := by
    rw [hp1_eq] at hp1; linarith [hp1, hvsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp2_sq with h | h
  · exact Prod.ext hp1_eq h
  · exfalso; linarith

/-- Positive dilation homogeneity (`a > 0`) of `poincarePointEll`. -/
theorem poincarePointEll_smul {a : ℝ} (ha : 0 < a) (x y x' y' : ℝ) :
    poincarePointEll (a * x) (a * y) (a * x') (a * y') =
      (a * (poincarePointEll x y x' y').1, a * (poincarePointEll x y x' y').2) := by
  have ha0 : a ≠ 0 := ha.ne'
  rw [poincarePointEll_def, poincarePointEll_def]
  apply Prod.ext <;> dsimp only
  · rw [show a * x * (a * y) - a * x' * (a * y') = a * (a * (x * y - x' * y')) by ring,
      show a * x + a * y - a * x' - a * y' = a * (x + y - x' - y') by ring,
      mul_div_mul_left _ _ ha0, mul_div_assoc]
  · have hrad : (a * x - a * y') * (a * x - a * x') * (a * x' - a * y) * (a * y - a * y') =
        (a ^ 2) ^ 2 * ((x - y') * (x - x') * (x' - y) * (y - y')) := by ring
    rw [hrad, Real.sqrt_mul (sq_nonneg (a ^ 2)), Real.sqrt_sq (sq_nonneg a),
      show a ^ 2 * Real.sqrt ((x - y') * (x - x') * (x' - y) * (y - y')) =
        a * (a * Real.sqrt ((x - y') * (x - x') * (x' - y) * (y - y'))) by ring,
      show a * x' + a * y' - a * x - a * y = a * (x' + y' - x - y) by ring,
      mul_div_mul_left _ _ ha0, mul_div_assoc]

/-- Horizontal translation covariance of `poincarePointEll` whenever `x + y - x' - y' ≠ 0`. -/
theorem poincarePointEll_add_of_ne_zero (b : ℝ) {x y x' y' : ℝ}
    (hden : x + y - x' - y' ≠ 0) :
    poincarePointEll (x + b) (y + b) (x' + b) (y' + b) =
      ((poincarePointEll x y x' y').1 + b, (poincarePointEll x y x' y').2) := by
  rw [poincarePointEll_def, poincarePointEll_def]
  apply Prod.ext <;> dsimp only
  · rw [show x + b + (y + b) - (x' + b) - (y' + b) = x + y - x' - y' by ring, div_add' _ _ _ hden]
    congr 1; ring
  · congr 1
    · congr 1; ring
    · ring

/-- Horizontal translation covariance of `poincarePointEll` for `x < x'` and `y < y'`. -/
theorem poincarePointEll_add (b : ℝ) {x y x' y' : ℝ} (hxx' : x < x') (hyy' : y < y') :
    poincarePointEll (x + b) (y + b) (x' + b) (y' + b) =
      ((poincarePointEll x y x' y').1 + b, (poincarePointEll x y x' y').2) :=
  poincarePointEll_add_of_ne_zero b (by linarith)

/-- For `x < x' < 0`, the negative reciprocals satisfy `x < x' < -x⁻¹ < -x'⁻¹`. -/
theorem neg_inv_lt_order {x x' : ℝ} (hxx' : x < x') (hx' : x' < 0) :
    x < x' ∧ x' < -x⁻¹ ∧ -x⁻¹ < -x'⁻¹ := by
  have hx : x < 0 := hxx'.trans hx'
  have hxinv : 0 < -x⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hx)
  have hdiff : -x'⁻¹ - (-x⁻¹) = (x' - x) / (x * x') := by field_simp [hx.ne, hx'.ne]; ring
  have hpos : 0 < -x'⁻¹ - (-x⁻¹) := by
    rw [hdiff]; exact div_pos (by linarith) (mul_pos_of_neg_of_neg hx hx')
  exact ⟨hxx', hx'.trans hxinv, by linarith⟩

/-- For `x < x'` and `x' < 0`, the semicircles with diameters `[x, -x⁻¹]` and `[x', -x'⁻¹]`
intersect at `(0, 1)`. -/
theorem poincarePointEll_neg_inv {x x' : ℝ} (hxx' : x < x') (hx' : x' < 0) :
    poincarePointEll x (-x⁻¹) x' (-x'⁻¹) = (0, 1) := by
  have hx : x < 0 := hxx'.trans hx'
  have hden_eq : x' + -x'⁻¹ - x - -x⁻¹ = (x' - x) * (x * x' + 1) / (x * x') := by
    field_simp [hx.ne, hx'.ne]; ring
  have hprod : 0 < x * x' := mul_pos_of_neg_of_neg hx hx'
  have hden_pos : 0 < (x' - x) * (x * x' + 1) / (x * x') :=
    div_pos (mul_pos (by linarith) (by linarith)) hprod
  have hrad_eq : (x - -x'⁻¹) * (x - x') * (x' - -x⁻¹) * (-x⁻¹ - -x'⁻¹) =
      ((x' - x) * (x * x' + 1) / (x * x')) ^ 2 := by field_simp [hx.ne, hx'.ne]; ring
  rw [poincarePointEll_def]; apply Prod.ext <;> dsimp only
  · simp [mul_neg, mul_inv_cancel₀ hx.ne, mul_inv_cancel₀ hx'.ne]
  · rw [hrad_eq, hden_eq, Real.sqrt_sq hden_pos.le, div_self hden_pos.ne']

/-! ### 3. Orthogonal Hyperbolas, Hyperbolic Intersection, and Pencil Invariance -/

/-- Right-angle hyperbola `(u - (x + y) / 2)² - v² = ((x - y) / 2)²` orthogonal to the real line
with vertices `(x, 0)` and `(y, 0)`. -/
def orthHyperbola (x y : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - (x + y) / 2) ^ 2 - p.2 ^ 2 = ((x - y) / 2) ^ 2}

/-- Definitional unfolding of `orthHyperbola`. -/
theorem orthHyperbola_def (x y : ℝ) :
    orthHyperbola x y =
      {p : ℝ × ℝ | (p.1 - (x + y) / 2) ^ 2 - p.2 ^ 2 = ((x - y) / 2) ^ 2} := rfl

/-- Pointwise membership criterion for `orthHyperbola x y`. -/
@[simp, grind =] theorem mem_orthHyperbola_iff (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ orthHyperbola x y ↔ (p.1 - (x + y) / 2) ^ 2 - p.2 ^ 2 = ((x - y) / 2) ^ 2 := Iff.rfl

/-- Symmetry of `orthHyperbola x y` in its two vertices `x` and `y`. -/
theorem orthHyperbola_comm (x y : ℝ) : orthHyperbola y x = orthHyperbola x y := by
  ext p; simp only [mem_orthHyperbola_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Both real vertices `(x, 0)` and `(y, 0)` lie on `orthHyperbola x y`. -/
theorem vertices_mem_orthHyperbola (x y : ℝ) :
    (x, 0) ∈ orthHyperbola x y ∧ (y, 0) ∈ orthHyperbola x y := by
  simp only [mem_orthHyperbola_iff]; exact ⟨by ring, by ring⟩

/-- Equivalence between membership in `orthHyperbola x y` and `(-1)`-orthogonality between
`cycleMat x y` and the `1`-isotropic form `normIsoMat 1 p`. -/
theorem mem_orthHyperbola_iff_isTauOrthogonal (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ orthHyperbola x y ↔ IsTauOrthogonal (-1) (cycleMat x y) (normIsoMat 1 p) := by
  rw [mem_orthHyperbola_iff, ← extCycleEquiv_cycleMat x y]
  have h := isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff 1 0 ((x + y) / 2) 1 (x * y)
    p.1 p.2
  rw [Prod.mk.eta] at h; rw [h]
  exact ⟨fun heq ↦ by linear_combination heq, fun heq ↦ by linear_combination heq⟩

/-- Hyperbolic intersection coordinate pair with denominator `x + y - x' - y'`, selecting the
lower-half-plane intersection branch for `x < y < x' < y'`. -/
noncomputable def poincarePointHyp (x y x' y' : ℝ) : ℝ × ℝ :=
  ((x * y - x' * y') / (x + y - x' - y'),
    Real.sqrt ((x - y') * (x - x') * (x' - y) * (y' - y)) / (x + y - x' - y'))

/-- Definitional unfolding of `poincarePointHyp`. -/
theorem poincarePointHyp_def (x y x' y' : ℝ) :
    poincarePointHyp x y x' y' =
      ((x * y - x' * y') / (x + y - x' - y'),
        Real.sqrt ((x - y') * (x - x') * (x' - y) * (y' - y)) / (x + y - x' - y')) := rfl

/-- Upper-half-plane hyperbolic intersection branch of `orthHyperbola x y` and
`orthHyperbola x' y'` for disjoint intervals `x < y < x' < y'`. -/
noncomputable def upperPoincarePointHyp (x y x' y' : ℝ) : ℝ × ℝ :=
  ((x * y - x' * y') / (x + y - x' - y'),
    Real.sqrt ((x - y') * (x - x') * (x' - y) * (y' - y)) / (x' + y' - x - y))

/-- Definitional unfolding of `upperPoincarePointHyp`. -/
theorem upperPoincarePointHyp_def (x y x' y' : ℝ) :
    upperPoincarePointHyp x y x' y' =
      ((x * y - x' * y') / (x + y - x' - y'),
        Real.sqrt ((x - y') * (x - x') * (x' - y) * (y' - y)) / (x' + y' - x - y)) := rfl

private lemma hyp_radicand_pos {x y x' y' : ℝ}
    (hxy : x < y) (hyx' : y < x') (hx'y' : x' < y') :
    0 < (x - y') * (x - x') * (x' - y) * (y' - y) := by
  have h1 : 0 < (x - y') * (x - x') := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h2 : 0 < (x' - y) * (y' - y) := mul_pos (by linarith) (by linarith)
  linear_combination mul_pos h1 h2

/-- For disjoint ordered intervals `x < y < x' < y'`, `upperPoincarePointHyp x y x' y'` lies in the
open upper half-plane while `poincarePointHyp x y x' y'` lies in the open lower half-plane. -/
theorem poincarePointHyp_snd_signs {x y x' y' : ℝ}
    (hxy : x < y) (hyx' : y < x') (hx'y' : x' < y') :
    0 < (upperPoincarePointHyp x y x' y').2 ∧ (poincarePointHyp x y x' y').2 < 0 := by
  have hs := Real.sqrt_pos.mpr (hyp_radicand_pos hxy hyx' hx'y')
  exact ⟨div_pos hs (by linarith), div_neg_of_pos_of_neg hs (by linarith)⟩

/-- For disjoint intervals `x < y < x' < y'`, `orthHyperbola x y ∩ orthHyperbola x' y'` equals the
symmetric pair `{upperPoincarePointHyp x y x' y', poincarePointHyp x y x' y'}`. -/
theorem orthHyperbola_inter_eq_pair {x y x' y' : ℝ}
    (hxy : x < y) (hyx' : y < x') (hx'y' : x' < y') :
    orthHyperbola x y ∩ orthHyperbola x' y' =
      {upperPoincarePointHyp x y x' y', poincarePointHyp x y x' y'} := by
  have hden : x + y - x' - y' ≠ 0 := by linarith
  have hden' : 0 < x' + y' - x - y := by linarith
  have hrad := (hyp_radicand_pos hxy hyx' hx'y').le
  have hid := ell_ord_sq_identity (x := x) (y := y) (x' := x') (y' := y') hden
  have hvsq : ((upperPoincarePointHyp x y x' y').1 - (x + y) / 2) ^ 2 -
      (upperPoincarePointHyp x y x' y').2 ^ 2 = ((x - y) / 2) ^ 2 := by
    have hs : (upperPoincarePointHyp x y x' y').2 ^ 2 * (x' + y' - x - y) ^ 2 =
        (x - y') * (x - x') * (x' - y) * (y' - y) := by
      rw [upperPoincarePointHyp_def]; dsimp only
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden'.ne'), Real.sq_sqrt hrad]
    have hmul : (((upperPoincarePointHyp x y x' y').1 - (x + y) / 2) ^ 2 -
          (upperPoincarePointHyp x y x' y').2 ^ 2 - ((x - y) / 2) ^ 2) *
        (x' + y' - x - y) ^ 2 = 0 := by
      rw [upperPoincarePointHyp_def]; dsimp only; rw [upperPoincarePointHyp_def] at hs
      dsimp only at hs; linear_combination hid - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hden'.ne'))
  have hvsq' : ((upperPoincarePointHyp x y x' y').1 - (x' + y') / 2) ^ 2 -
      (upperPoincarePointHyp x y x' y').2 ^ 2 = ((x' - y') / 2) ^ 2 := by
    have hlin : ((upperPoincarePointHyp x y x' y').1 - (x' + y') / 2) ^ 2 - ((x' - y') / 2) ^ 2 =
        ((upperPoincarePointHyp x y x' y').1 - (x + y) / 2) ^ 2 - ((x - y) / 2) ^ 2 := by
      rw [upperPoincarePointHyp_def]; dsimp only; field_simp [hden]; ring
    linarith [hvsq, hlin]
  have hneg : poincarePointHyp x y x' y' =
      ((upperPoincarePointHyp x y x' y').1, -(upperPoincarePointHyp x y x' y').2) := by
    rw [poincarePointHyp_def, upperPoincarePointHyp_def]; refine Prod.ext rfl ?_
    dsimp only; rw [← div_neg]; congr 1; ring
  ext p; simp only [mem_inter_iff, mem_orthHyperbola_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have hu : (x + y - x' - y') * p.1 = x * y - x' * y' := by linear_combination hp2 - hp1
    have hp1_eq : p.1 = (upperPoincarePointHyp x y x' y').1 := by
      rw [upperPoincarePointHyp_def]; dsimp only; exact eq_div_of_mul_eq hden (by linarith)
    have hp2_sq : p.2 ^ 2 = (upperPoincarePointHyp x y x' y').2 ^ 2 := by
      rw [hp1_eq] at hp1; linarith [hp1, hvsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp2_sq with h | h
    · exact Or.inl (Prod.ext hp1_eq h)
    · rw [hneg]; exact Or.inr (Prod.ext hp1_eq h)
  · rcases hp with rfl | rfl
    · exact ⟨hvsq, hvsq'⟩
    · rw [hneg]; dsimp only; rw [neg_sq]; exact ⟨hvsq, hvsq'⟩

/-- Affine hyperbolic pencil common-point theorem: if an indexed pencil of orthogonal right-angle
hyperbolas shares a point `p₀` off the light-cone pole locus `(g₁₀ u₀ + g₁₁)² - (g₁₀ v₀)² = 0`
and none of the vertices is a real pole of `g : SL(2, ℝ)`, then all Möbius-image hyperbolas share
`tauMoebius 1 g p₀`. -/
theorem orthHyperbola_pencil_common_point (g : SL(2, ℝ)) {ι : Sort*} {x y : ι → ℝ}
    {p₀ : ℝ × ℝ} (hp₀ : ∀ i : ι, p₀ ∈ orthHyperbola (x i) (y i))
    (hpole : (g 1 0 * p₀.1 + g 1 1) ^ 2 - (g 1 0 * p₀.2) ^ 2 ≠ 0)
    (hx : ∀ i : ι, g 1 0 * x i + g 1 1 ≠ 0) (hy : ∀ i : ι, g 1 0 * y i + g 1 1 ≠ 0) :
    ∀ i : ι, tauMoebius 1 g p₀ ∈
      orthHyperbola ((g 0 0 * x i + g 0 1) / (g 1 0 * x i + g 1 1))
        ((g 0 0 * y i + g 0 1) / (g 1 0 * y i + g 1 1)) := by
  intro i; rw [mem_orthHyperbola_iff_isTauOrthogonal]
  have hden : tauMoebiusDenom 1 g p₀ ≠ 0 := by simpa [tauMoebiusDenom_def] using hpole
  have hconj := isTauOrthogonal_sl2_conj g (-1)
    ((mem_orthHyperbola_iff_isTauOrthogonal (x i) (y i) p₀).mp (hp₀ i))
  rwa [sl2_conj_cycleMat g (hx i) (hy i), sl2_conj_normIsoMat 1 g hden,
    isTauOrthogonal_smul_left_iff (mul_ne_zero (hx i) (hy i)),
    isTauOrthogonal_smul_right_iff hden] at hconj

private lemma exists_smul_mulVec_rep (g : SL(2, ℝ)) (q : ℙ ℝ (Fin 2 → ℝ)) :
    ∃ c : ℝˣ, (c : ℝ) • ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec q.rep) = (g • q).rep := by
  have hsmul : g • q = Projectivization.mk ℝ ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec q.rep)
      (toGL_smul_ne_zero g q.rep_ne_zero) := by
    conv_lhs => rw [← Projectivization.mk_rep q]
    exact Projectivization.smul_mk (Matrix.SpecialLinearGroup.toGL g) q.rep_ne_zero
  rw [hsmul]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ((g : Matrix (Fin 2) (Fin 2) ℝ).mulVec q.rep) (toGL_smul_ne_zero g q.rep_ne_zero)
  exact ⟨c, by simpa only [Units.smul_def] using hc⟩

/-- Pole-free projective hyperbolic pencil common-point theorem on `1`-isotropic matrices. -/
theorem isTauIsotropic_one_pencil_common_point (g : SL(2, ℝ)) {ι : Sort*}
    {q₁ q₂ : ι → ℙ ℝ (Fin 2 → ℝ)} {C_hat : Matrix (Fin 2) (Fin 2) ℝ}
    (hiso : IsTauIsotropic 1 C_hat)
    (horth : ∀ i : ι, IsTauOrthogonal (-1) (homogCycleMat (q₁ i).rep (q₂ i).rep) C_hat) :
    IsTauIsotropic 1
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * C_hat * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ i : ι, IsTauOrthogonal (-1) (homogCycleMat (g • q₁ i).rep (g • q₂ i).rep)
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * C_hat *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨isTauIsotropic_sl2_conj g 1 hiso, fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_mulVec_rep g (q₁ i)
  obtain ⟨d, hd⟩ := exists_smul_mulVec_rep g (q₂ i)
  rw [← hc, ← hd, homogCycleMat_smul_smul,
    isTauOrthogonal_smul_left_iff (mul_ne_zero c.ne_zero d.ne_zero), ← sl2_conj_homogCycleMat]
  exact isTauOrthogonal_sl2_conj g (-1) (horth i)

/-! ### 4. Focally Orthogonal Parabolas, Parabolic Intersection, and Pencil Invariance -/

/-- A cycle `extCycleEquiv ![n, l, k, m]` is `(-1)`-orthogonal to `realLineMat` iff `n = 0`. -/
theorem isTauOrthogonal_neg_one_extCycleEquiv_realLineMat_iff (n l k m : ℝ) :
    IsTauOrthogonal (-1) (extCycleEquiv ![n, l, k, m]) realLineMat ↔ n = 0 := by
  rw [isTauOrthogonal_iff, ephPairing_extCycleEquiv_realLineMat]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linear_combination -h)).resolve_left hs,
    fun h ↦ by subst h; ring⟩

/-- No non-degenerate vertical-axis parabola (`k = 1, n ≠ 0`) is `(-1)`-orthogonal to
`realLineMat`. -/
theorem no_nondegenerate_parabola_orthogonal_realLineMat :
    ¬ ∃ n l m : ℝ, n ≠ 0 ∧ IsTauOrthogonal (-1) (extCycleEquiv ![n, l, 1, m]) realLineMat := by
  rintro ⟨n, l, m, hn, horth⟩
  exact hn ((isTauOrthogonal_neg_one_extCycleEquiv_realLineMat_iff n l 1 m).mp horth)

/-- Downward-opened vertical-axis parabola `u² - (x + y) u + x y + (y - x) v = 0` with real roots
`x, y` and focus on the real line (when `x < y`). -/
def downFocalParabola (x y : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 - (x + y) * p.1 + x * y + (y - x) * p.2 = 0}

/-- Definitional unfolding of `downFocalParabola`. -/
theorem downFocalParabola_def (x y : ℝ) : downFocalParabola x y =
    {p : ℝ × ℝ | p.1 ^ 2 - (x + y) * p.1 + x * y + (y - x) * p.2 = 0} := rfl

/-- Pointwise membership criterion for `downFocalParabola x y`. -/
@[simp, grind =] theorem mem_downFocalParabola_iff (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ downFocalParabola x y ↔ p.1 ^ 2 - (x + y) * p.1 + x * y + (y - x) * p.2 = 0 := Iff.rfl

/-- Upward-opened vertical-axis parabola `u² - (x + y) u + x y - (y - x) v = 0` with real roots
`x, y` and focus on the real line (when `x < y`). -/
def upFocalParabola (x y : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 - (x + y) * p.1 + x * y - (y - x) * p.2 = 0}

/-- Definitional unfolding of `upFocalParabola`. -/
theorem upFocalParabola_def (x y : ℝ) : upFocalParabola x y =
    {p : ℝ × ℝ | p.1 ^ 2 - (x + y) * p.1 + x * y - (y - x) * p.2 = 0} := rfl

/-- Pointwise membership criterion for `upFocalParabola x y`. -/
@[simp, grind =] theorem mem_upFocalParabola_iff (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ upFocalParabola x y ↔ p.1 ^ 2 - (x + y) * p.1 + x * y - (y - x) * p.2 = 0 := Iff.rfl

/-- Standard vertex-focus equation `(u - (x + y) / 2)² = -4 ((y - x) / 4) (v - (y - x) / 4)` for
`downFocalParabola x y`, displaying vertex `((x + y) / 2, (y - x) / 4)` and focus
`((x + y) / 2, 0)`. -/
theorem mem_downFocalParabola_iff_vertex_focus (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ downFocalParabola x y ↔
      (p.1 - (x + y) / 2) ^ 2 = -4 * ((y - x) / 4) * (p.2 - (y - x) / 4) := by
  rw [mem_downFocalParabola_iff]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Geometric properties of `downFocalParabola x y` for `x < y`: its vertex
`((x + y) / 2, (y - x) / 4)` lies in the upper half-plane on the parabola, its focus ordinate
`(y - x) / 4 + -(y - x) / 4 = 0` lies on the real axis, and its real roots are `{x, y}`. -/
theorem downFocalParabola_vertex_and_focus {x y : ℝ} (hxy : x < y) :
    ((x + y) / 2, (y - x) / 4) ∈ downFocalParabola x y ∧ 0 < (y - x) / 4 ∧
      (y - x) / 4 + -((y - x) / 4) = 0 ∧
      ∀ u : ℝ, (u, 0) ∈ downFocalParabola x y ↔ u = x ∨ u = y := by
  refine ⟨by rw [mem_downFocalParabola_iff_vertex_focus]; ring, by linarith, by ring, fun u ↦ ?_⟩
  rw [mem_downFocalParabola_iff]; dsimp only
  rw [show u ^ 2 - (x + y) * u + x * y + (y - x) * 0 = (u - x) * (u - y) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Extended cycle matrix `extCycleEquiv ![(x - y) / 2, (x + y) / 2, 1, x * y]` representing
`downFocalParabola x y` against `0`-isotropic matrices `normIsoMat 0`. -/
noncomputable def downFocalParabolaMat (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  extCycleEquiv ![(x - y) / 2, (x + y) / 2, 1, x * y]

/-- Definitional unfolding of `downFocalParabolaMat`. -/
theorem downFocalParabolaMat_def (x y : ℝ) :
    downFocalParabolaMat x y = extCycleEquiv ![(x - y) / 2, (x + y) / 2, 1, x * y] := rfl

/-- Characterization of `downFocalParabola x y` via `IsTauOrthogonal (-1)` and `normIsoMat 0`. -/
theorem mem_downFocalParabola_iff_isTauOrthogonal (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ downFocalParabola x y ↔
      IsTauOrthogonal (-1) (downFocalParabolaMat x y) (normIsoMat 0 p) := by
  rw [mem_downFocalParabola_iff, downFocalParabolaMat_def]
  have h := isTauOrthogonal_neg_one_extCycleEquiv_normIsoMat_iff 0 ((x - y) / 2) ((x + y) / 2) 1
    (x * y) p.1 p.2
  rw [Prod.mk.eta] at h; rw [h]
  exact ⟨fun heq ↦ by linear_combination heq, fun heq ↦ by linear_combination heq⟩

/-- Affine `SL(2, ℝ)`-similarity covariance of `downFocalParabolaMat x y` away from poles. -/
theorem sl2_conj_downFocalParabolaMat (g : SL(2, ℝ)) {x y : ℝ}
    (hx : g 1 0 * x + g 1 1 ≠ 0) (hy : g 1 0 * y + g 1 1 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * downFocalParabolaMat x y *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g 1 0 * x + g 1 1) * (g 1 0 * y + g 1 1)) •
        downFocalParabolaMat ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1))
          ((g 0 0 * y + g 0 1) / (g 1 0 * y + g 1 1)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hdecomp (a b : ℝ) :
      downFocalParabolaMat a b = cycleMat a b + ((a - b) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [downFocalParabolaMat_def, ← extCycleEquiv_cycleMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  have hinv : (g : Matrix (Fin 2) (Fin 2) ℝ) * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hres : (g 1 0 * x + g 1 1) * (g 1 0 * y + g 1 1) *
      (((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1) -
          (g 0 0 * y + g 0 1) / (g 1 0 * y + g 1 1)) / 2) = (x - y) / 2 := by
    field_simp [hx, hy]; linear_combination (x - y) * hdet
  rw [hdecomp x y, Matrix.mul_add, Matrix.add_mul, sl2_conj_cycleMat g hx hy, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hinv, hdecomp, smul_add, smul_smul, hres]

/-- Unrepaired parabolic intersection coordinate pair with positive ordinate sign matching the
upward-opened focally orthogonal parabola. -/
noncomputable def rawPoincarePointPar (D x y x' y' : ℝ) : ℝ × ℝ :=
  ((x * y' - y * x' + D) / (x - y - x' + y'),
    ((x' - x) * (y' - y) * (y - x + y' - x') + (x + y - x' - y') * D) / (x - y - x' + y') ^ 2)

/-- Definitional unfolding of `rawPoincarePointPar`. -/
theorem rawPoincarePointPar_def (D x y x' y' : ℝ) : rawPoincarePointPar D x y x' y' =
    ((x * y' - y * x' + D) / (x - y - x' + y'),
      ((x' - x) * (y' - y) * (y - x + y' - x') + (x + y - x' - y') * D) /
        (x - y - x' + y') ^ 2) := rfl

/-- Repaired parabolic intersection point of the downward-opened focally orthogonal parabolas
`downFocalParabola x y` and `downFocalParabola x' y'`. -/
noncomputable def downPoincarePointPar (D x y x' y' : ℝ) : ℝ × ℝ :=
  ((rawPoincarePointPar D x y x' y').1, -(rawPoincarePointPar D x y x' y').2)

/-- Definitional unfolding of `downPoincarePointPar`. -/
theorem downPoincarePointPar_def (D x y x' y' : ℝ) : downPoincarePointPar D x y x' y' =
    ((rawPoincarePointPar D x y x' y').1, -(rawPoincarePointPar D x y x' y').2) := rfl

/-- Counterexample at `x = -4, y = 2, x' = -1, y' = 3` (`x < x' < y < y'`, discriminant `72 > 0`,
`x - y - x' + y' = -2 ≠ 0`): for both square-root signs `D = ±√72`, `rawPoincarePointPar` fails to
lie on `downFocalParabola (-4) 2`. -/
theorem rawPoincarePointPar_counterexample :
    (-4 : ℝ) < -1 ∧ (-1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧
      ((-4 : ℝ) - -1) * (2 - 3) * (2 - -4) * (3 - -1) = 72 ∧ (-4 : ℝ) - 2 - -1 + 3 ≠ 0 ∧
      rawPoincarePointPar (Real.sqrt 72) (-4) 2 (-1) 3 ∉ downFocalParabola (-4) 2 ∧
      rawPoincarePointPar (-Real.sqrt 72) (-4) 2 (-1) 3 ∉ downFocalParabola (-4) 2 := by
  have hnot (D : ℝ) (hD : D ^ 2 = 72) :
      rawPoincarePointPar D (-4) 2 (-1) 3 ∉ downFocalParabola (-4) 2 := by
    rw [mem_downFocalParabola_iff, rawPoincarePointPar_def]; dsimp only; intro heq
    have hlin : D = 15 / 2 := by linear_combination (1 / 48 : ℝ) * hD - (1 / 12 : ℝ) * heq
    rw [hlin] at hD; norm_num at hD
  have hsq : (Real.sqrt 72) ^ 2 = 72 := Real.sq_sqrt (by positivity)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hnot _ hsq,
    hnot _ (by rw [neg_sq, hsq])⟩

private lemma rawPoincarePointPar_mem_upFocalParabola_left {D x y x' y' : ℝ}
    (hD : D ^ 2 = (x - x') * (y - y') * (y - x) * (y' - x'))
    (hden : x - y - x' + y' ≠ 0) :
    rawPoincarePointPar D x y x' y' ∈ upFocalParabola x y := by
  rw [mem_upFocalParabola_iff, rawPoincarePointPar_def]; dsimp only
  field_simp [hden]; linear_combination hD

/-- Whenever `D² = (x - x')(y - y')(y - x)(y' - x')` and `x - y - x' + y' ≠ 0`,
`rawPoincarePointPar D x y x' y'` belongs to `upFocalParabola x y ∩ upFocalParabola x' y'`. -/
theorem rawPoincarePointPar_mem_upFocalParabola_inter {D x y x' y' : ℝ}
    (hD : D ^ 2 = (x - x') * (y - y') * (y - x) * (y' - x'))
    (hden : x - y - x' + y' ≠ 0) :
    rawPoincarePointPar D x y x' y' ∈ upFocalParabola x y ∩ upFocalParabola x' y' := by
  refine ⟨rawPoincarePointPar_mem_upFocalParabola_left hD hden, ?_⟩
  have hsym : rawPoincarePointPar D x y x' y' = rawPoincarePointPar (-D) x' y' x y := by
    rw [rawPoincarePointPar_def, rawPoincarePointPar_def]; apply Prod.ext <;> dsimp only
    · rw [← neg_div_neg_eq]; congr 1 <;> ring
    · congr 1 <;> ring
  rw [hsym]; exact rawPoincarePointPar_mem_upFocalParabola_left
    (by linear_combination hD) (by intro h; exact hden (by linarith))

/-- Whenever `D² = (x - x')(y - y')(y - x)(y' - x')` and `x - y - x' + y' ≠ 0`,
`downPoincarePointPar D x y x' y'` belongs to `downFocalParabola x y ∩ downFocalParabola x' y'`. -/
theorem downPoincarePointPar_mem_inter {D x y x' y' : ℝ}
    (hD : D ^ 2 = (x - x') * (y - y') * (y - x) * (y' - x'))
    (hden : x - y - x' + y' ≠ 0) :
    downPoincarePointPar D x y x' y' ∈ downFocalParabola x y ∩ downFocalParabola x' y' := by
  obtain ⟨h1, h2⟩ := rawPoincarePointPar_mem_upFocalParabola_inter hD hden
  rw [mem_upFocalParabola_iff] at h1 h2
  refine ⟨?_, ?_⟩ <;>
    (rw [mem_downFocalParabola_iff, downPoincarePointPar_def]; dsimp only; linarith)

/-- Complete intersection characterization for downward-opened focally orthogonal parabolas when
`x < y`, `x - y - x' + y' ≠ 0`, and `0 ≤ (x - x')(y - y')(y - x)(y' - x')`. -/
theorem downFocalParabola_inter_eq_pair {x y x' y' : ℝ}
    (hxy : x < y) (hden : x - y - x' + y' ≠ 0)
    (hrad : 0 ≤ (x - x') * (y - y') * (y - x) * (y' - x')) :
    let D := Real.sqrt ((x - x') * (y - y') * (y - x) * (y' - x'))
    downFocalParabola x y ∩ downFocalParabola x' y' =
      {downPoincarePointPar D x y x' y', downPoincarePointPar (-D) x y x' y'} := by
  intro D
  have hDsq : D ^ 2 = (x - x') * (y - y') * (y - x) * (y' - x') := Real.sq_sqrt hrad
  have hmempos := downPoincarePointPar_mem_inter hDsq hden
  have hmemneg := downPoincarePointPar_mem_inter (D := -D) (by rw [neg_sq, hDsq]) hden
  have hyx : y - x ≠ 0 := by linarith
  ext p; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hp1, hp2⟩ ↦ ?_, fun hp ↦ by rcases hp with rfl | rfl; exacts [hmempos, hmemneg]⟩
  rw [mem_downFocalParabola_iff] at hp1 hp2
  have hu_sq : ((x - y - x' + y') * p.1 - (x * y' - y * x')) ^ 2 = D ^ 2 := by
    linear_combination (x - y - x' + y') * ((y' - x') * hp1 - (y - x) * hp2) - hDsq
  have hpt (D' : ℝ) (hD' : D' ^ 2 = (x - x') * (y - y') * (y - x) * (y' - x'))
      (hu : (x - y - x' + y') * p.1 - (x * y' - y * x') = D') :
      p = downPoincarePointPar D' x y x' y' := by
    have hp1_eq : p.1 = (downPoincarePointPar D' x y x' y').1 := by
      rw [downPoincarePointPar_def, rawPoincarePointPar_def]; dsimp only
      exact eq_div_of_mul_eq hden (by linarith)
    have hmem' := (downPoincarePointPar_mem_inter hD' hden).1
    rw [mem_downFocalParabola_iff] at hmem'; rw [hp1_eq] at hp1
    exact Prod.ext hp1_eq (mul_left_cancel₀ hyx (by linarith))
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq).elim (fun hu ↦ Or.inl (hpt D hDsq hu))
    fun hu ↦ Or.inr (hpt (-D) (by rw [neg_sq, hDsq]) hu)

/-- Affine parabolic pencil common-point theorem: if an indexed pencil of downward-opened focally
orthogonal parabolas shares `p₀` with `g₁₀ p₀.1 + g₁₁ ≠ 0` and none of the roots is a pole of
`g : SL(2, ℝ)`, then all Möbius-image focal parabolas share `tauMoebius 0 g p₀`. -/
theorem downFocalParabola_pencil_common_point (g : SL(2, ℝ)) {ι : Sort*} {x y : ι → ℝ}
    {p₀ : ℝ × ℝ} (hp₀ : ∀ i : ι, p₀ ∈ downFocalParabola (x i) (y i))
    (hpole : g 1 0 * p₀.1 + g 1 1 ≠ 0)
    (hx : ∀ i : ι, g 1 0 * x i + g 1 1 ≠ 0) (hy : ∀ i : ι, g 1 0 * y i + g 1 1 ≠ 0) :
    ∀ i : ι, tauMoebius 0 g p₀ ∈
      downFocalParabola ((g 0 0 * x i + g 0 1) / (g 1 0 * x i + g 1 1))
        ((g 0 0 * y i + g 0 1) / (g 1 0 * y i + g 1 1)) := by
  intro i; rw [mem_downFocalParabola_iff_isTauOrthogonal]
  have hden : tauMoebiusDenom 0 g p₀ ≠ 0 := by
    rw [tauMoebiusDenom_def]; simpa using pow_ne_zero 2 hpole
  have hconj := isTauOrthogonal_sl2_conj g (-1)
    ((mem_downFocalParabola_iff_isTauOrthogonal (x i) (y i) p₀).mp (hp₀ i))
  rwa [sl2_conj_downFocalParabolaMat g (hx i) (hy i), sl2_conj_normIsoMat 0 g hden,
    isTauOrthogonal_smul_left_iff (mul_ne_zero (hx i) (hy i)),
    isTauOrthogonal_smul_right_iff hden] at hconj

/-- Pole-free projective parabolic pencil common-point theorem on `0`-isotropic matrices. -/
theorem isTauIsotropic_zero_pencil_common_point (g : SL(2, ℝ)) {ι : Sort*}
    {C : ι → Matrix (Fin 2) (Fin 2) ℝ} {C_hat : Matrix (Fin 2) (Fin 2) ℝ}
    (hiso : IsTauIsotropic 0 C_hat)
    (horth : ∀ i : ι, IsTauOrthogonal (-1) (C i) C_hat) :
    IsTauIsotropic 0
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * C_hat * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ i : ι, IsTauOrthogonal (-1)
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * C i * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      ((g : Matrix (Fin 2) (Fin 2) ℝ) * C_hat *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨isTauIsotropic_sl2_conj g 0 hiso, fun i ↦ isTauOrthogonal_sl2_conj g (-1) (horth i)⟩

end Papers.arxiv_1507_02257
