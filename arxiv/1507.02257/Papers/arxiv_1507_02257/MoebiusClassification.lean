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

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1507_02257.HomogeneousSubgroups

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Group

/-!
# Conjugacy of One-Parameter Subgroups, Fixed-Point Classification, and Iwasawa Decomposition

This module completes the formalization of Section 5 of Vladimir V. Kisil, "Poincaré Extension of
Möbius Transformations" (`arXiv:1507.02257`), under standard Lean axioms: conjugacy of every
nontrivial continuous one-parameter subgroup of $\mathrm{SL}(2, \mathbb{R})$ to a unique model
$H_\tau$ ($\tau \in \{-1, 0, 1\}$) and to a unique one of $A, N, K$; real characteristic roots,
projective fixed-point sets, and $3$-point rigidity; sharp trace criteria in
$\mathrm{SL}(2, \mathbb{R})$ and fixed-point cardinality criteria in $\mathrm{PSL}(2, \mathbb{R})$;
the constructive $K$-$N$-$A$ algorithm for $3$-transitivity on positively oriented triples and the
canonical map $\phi_{XY}$; the opposite-orientation reflection corollary; and the global topological
Iwasawa decomposition $\mathrm{SL}(2, \mathbb{R}) \simeq_t A \times N \times K$.

## Main declarations

* `Papers.«arxiv-1507.02257».homH`,
  `Papers.«arxiv-1507.02257».exists_conj_homH_of_nontrivial`,
  `Papers.«arxiv-1507.02257».existsUnique_tau_conj_subgroupH_of_nontrivial`,
  `Papers.«arxiv-1507.02257».exists_conj_subgroupANK_of_nontrivial`: generator-level and
  subgroup-level conjugacy of nontrivial continuous one-parameter subgroups of
  $\mathrm{SL}(2, \mathbb{R})$ to a unique $H_\tau$ ($\tau \in \{-1, 0, 1\}$) and a unique one of
  $A, N, K$.
* `Papers.«arxiv-1507.02257».fixedPoints_matA`, `Papers.«arxiv-1507.02257».fixedPoints_matN`,
  `Papers.«arxiv-1507.02257».fixedPoints_matK_of_sin_ne_zero`,
  `Papers.«arxiv-1507.02257».matK_pi_counterexample`,
  `Papers.«arxiv-1507.02257».psl_eq_of_smul_three`,
  `Papers.«arxiv-1507.02257».sl2_eq_or_neg_of_smul_three`: characteristic roots and projective fixed
  points of $A, N, K$, the half-turn counterexample $K(\pi) = -I$, and $3$-point rigidity in
  $\mathrm{PSL}(2, \mathbb{R})$ and $\mathrm{SL}(2, \mathbb{R})$.
* `Papers.«arxiv-1507.02257».sl2_mem_conj_subgroupA_iff_trace`,
  `Papers.«arxiv-1507.02257».sl2_mem_conj_subgroupN_iff_trace`,
  `Papers.«arxiv-1507.02257».sl2_mem_conj_subgroupK_iff_trace`,
  `Papers.«arxiv-1507.02257».pslSubgroupA`, `Papers.«arxiv-1507.02257».pslSubgroupN`,
  `Papers.«arxiv-1507.02257».pslSubgroupK`, `Papers.«arxiv-1507.02257».pslSubgroupH`,
  `Papers.«arxiv-1507.02257».psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two`,
  `Papers.«arxiv-1507.02257».psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one`,
  `Papers.«arxiv-1507.02257».psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero`: sharp trace
  classifications in $\mathrm{SL}(2, \mathbb{R})$ and fixed-point cardinality classifications in
  $\mathrm{PSL}(2, \mathbb{R})$.
* `Papers.«arxiv-1507.02257».exists_ank_smul_zero_one_infty`,
  `Papers.«arxiv-1507.02257».existsUnique_psl_smul_three_of_isPositivelyOriented`,
  `Papers.«arxiv-1507.02257».phiXY`,
  `Papers.«arxiv-1507.02257».existsUnique_psl_smul_reflZeroInftyGL_of_opposite_orient`,
  `Papers.«arxiv-1507.02257».iwasawaANKHomeomorph`,
  `Papers.«arxiv-1507.02257».existsUnique_iwasawa_ank`: constructive $K$-$N$-$A$ normalization,
  $\mathrm{PSL}(2, \mathbb{R})$ $3$-transitivity and $\mathrm{SL}(2, \mathbb{R})$ $\pm g$ lifts,
  opposite-orientation reflection corollary, and topological Iwasawa decomposition
  $\mathrm{SL}(2, \mathbb{R}) = ANK$.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 5 (`\label{sec:homog-spac-cycl}`), conjugacy of continuous one-parameter subgroups
  (`\label{eq:ank-subgroup}`, `\label{eq:a1n1-subgroup}`, `\label{eq:a1n1k-universal}`):
  `homH`, `nontrivial_continuousMonoidHom_iff_range_ne_bot`, `exists_conj_homANK_of_nontrivial`,
  `exists_conj_homH_of_nontrivial`, `existsUnique_tau_conj_subgroupH_of_nontrivial`,
  `exists_conj_subgroupANK_of_nontrivial`.
* Section 5, eigenvalues, fixed points, and $3$-point rigidity (lines 1174–1187):
  `charpoly_matA`, `realRoots_charpoly_matA`, `ncard_realRoots_charpoly_matA`, `fixedPoints_matA`,
  `ncard_fixedPoints_matA`, `charpoly_matN`, `realRoots_charpoly_matN`,
  `ncard_realRoots_charpoly_matN`, `fixedPoints_matN`, `ncard_fixedPoints_matN`, `charpoly_matK`,
  `realRoots_charpoly_matK_of_sin_ne_zero`, `ncard_realRoots_charpoly_matK_of_sin_ne_zero`,
  `fixedPoints_matK_of_sin_ne_zero`, `ncard_fixedPoints_matK_of_sin_ne_zero`,
  `psl_eq_of_smul_three`, `sl2_eq_or_neg_of_smul_three`, `sl2_neg_one_smul_eq_and_ne_one`,
  `sl2_mem_conj_subgroupA_iff_trace`, `sl2_mem_conj_subgroupN_iff_trace`,
  `sl2_mem_conj_subgroupK_iff_trace`, `pslSubgroupA`, `pslSubgroupN`, `pslSubgroupK`,
  `pslSubgroupH`, `psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two`,
  `psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one`,
  `psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero`.
* Section 5, Lemma 8 (`\label{le:three-transitive}`), Corollary 9, and Corollary 10
  (`\label{co:Iwasawa-decomp}`): `exists_ank_smul_zero_one_infty`,
  `existsUnique_psl_smul_three_of_isPositivelyOriented`,
  `exists_sl2_smul_three_of_isPositivelyOriented`, `existsUnique_psl_smul_three_of_tripleOrient_eq`,
  `phiXY`, `phiXY_spec`, `eq_phiXY_iff`,
  `existsUnique_psl_smul_reflZeroInftyGL_of_opposite_orient`, `iwasawaANKHomeomorph`,
  `existsUnique_iwasawa_ank`.

## Formalization notes

* Section 5 (lines 1174–1176 of `poincare-extension.tex` in `arXiv:1507.02257`): for $K$, `matK t`
  with $t \ne 0$ has real eigenvalues and fixes all of $\mathbb{R}\mathrm{P}^1$ whenever
  $t \in \pi \mathbb{Z} \setminus \{0\}$ (`matK_pi_counterexample`, repaired under
  `Real.sin t ≠ 0` in `realRoots_charpoly_matK_of_sin_ne_zero` and
  `fixedPoints_matK_of_sin_ne_zero`).
* Section 5 (lines 1183–1187 of `poincare-extension.tex` in `arXiv:1507.02257`): in
  $\mathrm{SL}(2, \mathbb{R})$ (as opposed to $\mathrm{PSL}(2, \mathbb{R})$), having two distinct
  real characteristic roots does not imply membership in a continuous one-parameter subgroup (e.g.
  $\mathrm{diag}(-2, -2^{-1})$, `sl2_hyperbolic_neg_eig_not_mem_one_param`), and having a single
  real characteristic root does not imply membership in a conjugate of $N$ (e.g. $-N(1)$,
  `sl2_parabolic_neg_not_mem_conj_subgroupN`). Also in Lemma 8 (`\label{le:three-transitive}`,
  lines 1191–1196), $\mathrm{SL}(2, \mathbb{R})$ acts with two-element fibers $\{\pm g\}$ whereas
  $\mathrm{PSL}(2, \mathbb{R})$ acts simply transitively on positively oriented triples
  (`exists_sl2_smul_three_of_isPositivelyOriented`,
  `existsUnique_psl_smul_three_of_isPositivelyOriented`). See
  `README.md#formalization-notes`.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Conjugacy Classification of Continuous One-Parameter Subgroups of `SL(2, ℝ)` -/

/-- Canonical continuous one-parameter homomorphism `Multiplicative ℝ →ₜ* SL(2, ℝ)` parametrizing
`subgroupH τ` (`homK`, `homNPrime`, `homAPrime` for `τ < 0`, `τ = 0`, `0 < τ`). -/
noncomputable def homH (τ : ℝ) : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) :=
  if τ < 0 then homK else if τ = 0 then homNPrime else homAPrime

theorem homH_def (τ : ℝ) :
    homH τ = (if τ < 0 then homK else if τ = 0 then homNPrime else homAPrime) := by rfl

@[simp, grind =] theorem homH_neg_one : homH (-1) = homK := by simp [homH]
@[simp, grind =] theorem homH_zero : homH 0 = homNPrime := by simp [homH]
@[simp, grind =] theorem homH_one : homH 1 = homAPrime := by simp [homH]

/-- The subgroup range of `homH τ` is `subgroupH τ`. -/
@[grind =] theorem homH_range (τ : ℝ) : (homH τ).toMonoidHom.range = subgroupH τ := by
  rw [homH_def]
  split_ifs with hlt heq
  · change _ = if τ < 0 then subgroupK else if τ = 0 then subgroupNPrime else subgroupAPrime
    simp only [hlt, ↓reduceIte]; rfl
  · subst heq; rw [subgroupH_zero]; rfl
  · change _ = if τ < 0 then subgroupK else if τ = 0 then subgroupNPrime else subgroupAPrime
    simp only [hlt, heq, ↓reduceIte]; rfl

/-- A continuous one-parameter subgroup `φ` of `SL(2, ℝ)` has a non-identity value if and only if
its range is nontrivial (`≠ ⊥`). -/
theorem nontrivial_continuousMonoidHom_iff_range_ne_bot
    (φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) :
    (∃ t : Multiplicative ℝ, φ t ≠ 1) ↔ φ.toMonoidHom.range ≠ ⊥ := by
  rw [ne_eq, Subgroup.eq_bot_iff_forall]
  simp [MonoidHom.mem_range]

private lemma trace_sl2_conj (h g : SL(2, ℝ)) :
    ((h * g * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have hinv : ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hinv, Matrix.one_mul]

private lemma sl2_conj_linear_comb (g : SL(2, ℝ)) (α β : ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • Y) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      α • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        β • ((g : Matrix (Fin 2) (Fin 2) ℝ) * Y *
          ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hinv : (g : Matrix (Fin 2) (Fin 2) ℝ) * ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hinv,
    Matrix.mul_smul, Matrix.smul_mul]

private lemma exists_sl2_conj_of_trace_eq_zero_of_det_neg {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det < 0) :
    ∃ g : SL(2, ℝ),
      X = (g : Matrix (Fin 2) (Fin 2) ℝ) *
        (Real.sqrt (-X.det) • Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  set r : ℝ := Real.sqrt (-X.det)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hdet)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have h11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at hX; linarith
  have hr2 : X 0 0 ^ 2 + X 0 1 * X 1 0 = r ^ 2 := by
    have hs : r ^ 2 = -X.det := Real.sq_sqrt (neg_pos.mpr hdet).le
    rw [Matrix.det_fin_two, h11] at hs; linarith
  by_cases hb : X 0 1 = 0
  · have ha2 : X 0 0 ^ 2 = r ^ 2 := by rw [hb, zero_mul, add_zero] at hr2; exact hr2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with ha | ha
    · let g : SL(2, ℝ) :=
        ⟨Matrix.of ![![0, -1], ![1, -X 1 0 / (2 * r)]], by rw [Matrix.det_fin_two]; norm_num⟩
      refine ⟨g, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, h11]
      field_simp [hr_ne]; ring
    · let g : SL(2, ℝ) :=
        ⟨Matrix.of ![![1, 0], ![-X 1 0 / (2 * r), 1]], by rw [Matrix.det_fin_two]; norm_num⟩
      refine ⟨g, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, h11]
      field_simp [hr_ne]; ring
  · let g : SL(2, ℝ) :=
      ⟨Matrix.of ![![(2 * r)⁻¹, X 0 1], ![-(X 0 0 + r) / (2 * X 0 1 * r), r - X 0 0]], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hb, hr_ne]; ring⟩
    refine ⟨g, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_two, h11]
    · field_simp [hb, hr_ne]; ring
    · field_simp [hb, hr_ne]; ring
    · field_simp [hb, hr_ne]
      have hprod : X 0 1 * X 1 0 = r ^ 2 - X 0 0 ^ 2 := by linear_combination hr2
      calc X 1 0 * 2 * X 0 1 = 2 * (X 0 1 * X 1 0) := by ring
        _ = 2 * (r ^ 2 - X 0 0 ^ 2) := by rw [hprod]
        _ = (-r + -X 0 0) * (r - X 0 0) * (-1 + -1) := by ring
    · field_simp [hb, hr_ne]; ring

private lemma exists_sl2_conj_of_trace_eq_zero_of_det_eq_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det = 0) (hX0 : X ≠ 0) :
    ∃ (g : SL(2, ℝ)) (c : ℝ), c ≠ 0 ∧
      X = (g : Matrix (Fin 2) (Fin 2) ℝ) * (c • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at hX; linarith
  have hrel : X 0 0 ^ 2 + X 0 1 * X 1 0 = 0 := by
    rw [Matrix.det_fin_two, h11] at hdet; linarith
  by_cases hb : X 0 1 = 0
  · have ha0 : X 0 0 = 0 := sq_eq_zero_iff.mp (by simpa [hb] using hrel)
    have hd : X 1 0 ≠ 0 := by
      intro hd0; apply hX0
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb, hd0, h11]
    let g : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by norm_num [Matrix.det_fin_two]⟩
    refine ⟨g, -X 1 0, neg_ne_zero.mpr hd, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_two, ha0, hb, h11]
  · let g : SL(2, ℝ) :=
      ⟨Matrix.of ![![1, 0], ![-X 0 0 / X 0 1, 1]], by norm_num [Matrix.det_fin_two]⟩
    refine ⟨g, X 0 1, hb, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, h11]
    · field_simp [hb]; ring
    · ring
    · have h10 : X 1 0 = -(X 0 0 ^ 2) / X 0 1 := by
        field_simp [hb]; linear_combination hrel
      rw [h10]; field_simp [hb]; ring
    · field_simp [hb]; ring

private lemma exists_sl2_conj_of_trace_eq_zero_of_det_pos {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : 0 < X.det) :
    ∃ (g : SL(2, ℝ)) (c : ℝ), c ≠ 0 ∧ c ^ 2 = X.det ∧
      X = (g : Matrix (Fin 2) (Fin 2) ℝ) * (c • Matrix.of ![![(0 : ℝ), -1], ![1, 0]]) *
        ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  set r : ℝ := Real.sqrt X.det
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdet
  have h11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at hX; linarith
  have hrel : -X 0 1 * X 1 0 = X 0 0 ^ 2 + r ^ 2 := by
    have hs : r ^ 2 = X.det := Real.sq_sqrt hdet.le
    rw [Matrix.det_fin_two, h11] at hs; linarith
  have hd_ne : X 1 0 ≠ 0 := by
    intro hd0; rw [hd0, mul_zero] at hrel; nlinarith [sq_nonneg (X 0 0)]
  set c : ℝ := if 0 < X 1 0 then r else -r
  have hc_ne : c ≠ 0 := by dsimp [c]; split_ifs <;> linarith
  have hc2 : c ^ 2 = X.det := by dsimp [c]; split_ifs <;> simp [r, Real.sq_sqrt hdet.le]
  have hdc_pos : 0 < X 1 0 / c := by
    dsimp [c]; split_ifs with hd_pos
    · exact div_pos hd_pos hr_pos
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hd_pos) hd_ne) (neg_lt_zero.mpr hr_pos)
  set s : ℝ := Real.sqrt (X 1 0 / c)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hdc_pos).ne'
  have hs2 : s ^ 2 = X 1 0 / c := Real.sq_sqrt hdc_pos.le
  let g : SL(2, ℝ) :=
    ⟨Matrix.of ![![s⁻¹, X 0 0 / (s * c)], ![0, s]], by
      rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ hs_ne]⟩
  refine ⟨g, c, hc_ne, hc2, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hsc : X 0 0 ^ 2 + c ^ 2 = -X 0 1 * X 1 0 := by
    rw [hc2, ← Real.sq_sqrt hdet.le]; exact hrel.symm
  ext i j; fin_cases i <;> fin_cases j
  · simp [g, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs_ne, hc_ne]
  · simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
      mul_zero, mul_neg, mul_one, add_zero, zero_add, neg_zero]
    have hstep : -(X 0 0 / (s * c) * c * (X 0 0 / (s * c))) + -(s⁻¹ * c) * s⁻¹ =
        -(X 0 0 ^ 2 + c ^ 2) / (s ^ 2 * c) := by
      field_simp [hs_ne, hc_ne]; ring
    rw [hstep, hsc, hs2]; field_simp [hd_ne, hc_ne]
  · simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.smul_apply, smul_eq_mul,
      mul_zero, mul_neg, mul_one, add_zero, zero_add, neg_zero]
    calc X 1 0 = X 1 0 / c * c := (div_mul_cancel₀ _ hc_ne).symm
      _ = s ^ 2 * c := by rw [hs2]
      _ = s * c * s := by ring
  · simp [g, Matrix.mul_apply, Fin.sum_univ_two, h11]; field_simp [hs_ne, hc_ne]

/-- Generator-level classification of nontrivial continuous one-parameter subgroups of `SL(2, ℝ)`
by conjugation to `homA`, `homN`, or `homK`. -/
theorem exists_conj_homANK_of_nontrivial {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    (hφ : ∃ t : Multiplicative ℝ, φ t ≠ 1) :
    ∃ (g : SL(2, ℝ)) (c : ℝ), c ≠ 0 ∧
      ((∀ t : ℝ, φ (Multiplicative.ofAdd t) = g * matA (c * t) * g⁻¹) ∨
       (∀ t : ℝ, φ (Multiplicative.ofAdd t) = g * matN (c * t) * g⁻¹) ∨
       (∀ t : ℝ, φ (Multiplicative.ofAdd t) = g * matK (c * t) * g⁻¹)) := by
  obtain ⟨X, ⟨hX, rfl⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom φ
  have hX0 : X ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hφ
    exact ht (Subtype.ext (by
      rw [← ofAdd_toAdd t, coe_sl2ExpHom, smul_zero, NormedSpace.exp_zero,
        Matrix.SpecialLinearGroup.coe_one]))
  rcases lt_trichotomy X.det 0 with hneg | hzero | hpos
  · obtain ⟨g, hconj⟩ := exists_sl2_conj_of_trace_eq_zero_of_det_neg hX hneg
    set r : ℝ := Real.sqrt (-X.det)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    refine ⟨g, r, hr_pos.ne', Or.inl fun t ↦ Subtype.ext ?_⟩
    have hexp : NormedSpace.exp (t • X) =
        Real.cosh (r * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sinh (r * t) / r) • X := exp_smul_of_trace_eq_zero_of_det_neg hX hneg t
    rw [coe_sl2ExpHom, hexp, hconj, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      div_mul_cancel₀ _ hr_pos.ne', ← sl2_conj_linear_comb, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, coe_matA]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Real.cosh_eq, Real.sinh_eq] <;> ring
  · obtain ⟨g, c, hc_ne, hconj⟩ := exists_sl2_conj_of_trace_eq_zero_of_det_eq_zero hX hzero hX0
    refine ⟨g, c, hc_ne, Or.inr (Or.inl fun t ↦ Subtype.ext ?_)⟩
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • X =
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (c * t) • ((g : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.of ![![(0 : ℝ), 1], ![0, 0]] *
            ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hconj, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm t c, one_smul]
    rw [coe_sl2ExpHom, exp_smul_of_trace_eq_zero_of_det_eq_zero hX hzero t, h1,
      ← sl2_conj_linear_comb, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      coe_matN]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨g, c, hc_ne, hc2, hconj⟩ := exists_sl2_conj_of_trace_eq_zero_of_det_pos hX hpos
    set r : ℝ := Real.sqrt X.det
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hrc : c = r ∨ c = -r :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hc2]; exact (Real.sq_sqrt hpos.le).symm)
    refine ⟨g, c, hc_ne, Or.inr (Or.inr fun t ↦ Subtype.ext ?_)⟩
    have hcos : Real.cos (r * t) = Real.cos (c * t) := by
      rcases hrc with rfl | rfl
      · rfl
      · have hneg : -r * t = -(r * t) := by ring
        rw [hneg, Real.cos_neg]
    have hsin : Real.sin (r * t) / r * c = Real.sin (c * t) := by
      rcases hrc with rfl | rfl
      · exact div_mul_cancel₀ _ hr_pos.ne'
      · have hneg : -r * t = -(r * t) := by ring
        rw [hneg, Real.sin_neg, mul_neg, neg_inj, div_mul_cancel₀ _ hr_pos.ne']
    have hexp : NormedSpace.exp (t • X) =
        Real.cos (r * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sin (r * t) / r) • X := exp_smul_of_trace_eq_zero_of_det_pos hX hpos t
    rw [coe_sl2ExpHom, hexp, hconj, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hcos, hsin, ← sl2_conj_linear_comb, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, coe_matK]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Generator-level classification of nontrivial continuous one-parameter subgroups of `SL(2, ℝ)`
by conjugation to `homH τ` for `τ ∈ {-1, 0, 1}`. -/
theorem exists_conj_homH_of_nontrivial {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    (hφ : ∃ t : Multiplicative ℝ, φ t ≠ 1) :
    ∃ τ ∈ ({-1, 0, 1} : Set ℝ), ∃ (g : SL(2, ℝ)) (c : ℝ), c ≠ 0 ∧
      ∀ t : ℝ, φ (Multiplicative.ofAdd t) =
        g * homH τ (Multiplicative.ofAdd (c * t)) * g⁻¹ := by
  obtain ⟨g, c, hc, hcase⟩ := exists_conj_homANK_of_nontrivial hφ
  rcases hcase with hA | hN | hK
  · let s : ℝ := (Real.sqrt 2)⁻¹
    have hs2 : s * s = 2⁻¹ := by dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    let g₀ : SL(2, ℝ) := ⟨Matrix.of ![![s, s], ![-s, s]], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linear_combination 2 * hs2⟩
    have hconj (u : ℝ) : g₀⁻¹ * matAPrime u * g₀ = matA u := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matA, coe_matAPrime]
      fin_cases i <;> fin_cases j <;>
        simp [g₀, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_eq, Real.sinh_eq]
      · linear_combination 2 * Real.exp (-u) * hs2
      · ring
      · ring
      · linear_combination 2 * Real.exp u * hs2
    refine ⟨1, by simp, g * g₀⁻¹, c, hc, fun t ↦ ?_⟩
    rw [homH_one, homAPrime_apply, hA t, ← hconj (c * t)]; group
  · let w : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by norm_num [Matrix.det_fin_two]⟩
    have hconj (u : ℝ) : w⁻¹ * matNPrime (-u) * w = matN u := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN, coe_matNPrime]
      fin_cases i <;> fin_cases j <;> simp [w, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨0, by simp, g * w⁻¹, -c, neg_ne_zero.mpr hc, fun t ↦ ?_⟩
    rw [homH_zero, homNPrime_apply, neg_mul, hN t, ← hconj (c * t)]; group
  · refine ⟨-1, by simp, g, c, hc, fun t ↦ ?_⟩
    rw [homH_neg_one, homK_apply, hK t]

private lemma range_eq_conj_of_forall_conj {φ ψ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    {g : SL(2, ℝ)} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ t : ℝ, φ (Multiplicative.ofAdd t) = g * ψ (Multiplicative.ofAdd (c * t)) * g⁻¹) :
    Subgroup.map (MulAut.conj g⁻¹).toMonoidHom φ.toMonoidHom.range = ψ.toMonoidHom.range := by
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd (c * Multiplicative.toAdd u), ?_⟩
    have hu := h (Multiplicative.toAdd u)
    rw [ofAdd_toAdd] at hu
    change ψ (Multiplicative.ofAdd (c * Multiplicative.toAdd u)) =
      g⁻¹ * φ.toFun u * (g⁻¹)⁻¹
    change φ.toFun u = g * ψ (Multiplicative.ofAdd (c * Multiplicative.toAdd u)) * g⁻¹ at hu
    rw [hu]; group
  · rintro ⟨v, rfl⟩
    refine ⟨φ (Multiplicative.ofAdd (c⁻¹ * Multiplicative.toAdd v)), ⟨_, rfl⟩, ?_⟩
    change g⁻¹ * φ.toFun (Multiplicative.ofAdd (c⁻¹ * Multiplicative.toAdd v)) * (g⁻¹)⁻¹ =
      ψ.toFun v
    have hv : φ.toFun (Multiplicative.ofAdd (c⁻¹ * Multiplicative.toAdd v)) =
        g * ψ (Multiplicative.ofAdd (c * (c⁻¹ * Multiplicative.toAdd v))) * g⁻¹ :=
      h (c⁻¹ * Multiplicative.toAdd v)
    rw [hv, mul_inv_cancel_left₀ hc, ofAdd_toAdd]
    change _ = ψ (Multiplicative.toAdd v |> Multiplicative.ofAdd)
    rw [ofAdd_toAdd]; group

private lemma conj_subgroup_symm {S₁ S₂ : Subgroup SL(2, ℝ)} {g : SL(2, ℝ)}
    (h : Subgroup.map (MulAut.conj g).toMonoidHom S₁ = S₂) :
    Subgroup.map (MulAut.conj g⁻¹).toMonoidHom S₂ = S₁ := by
  rw [← h, Subgroup.map_map]
  have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply]; group
  rw [hid, Subgroup.map_id]

private lemma conj_subgroup_trans {S₁ S₂ S₃ : Subgroup SL(2, ℝ)} {g₁ g₂ : SL(2, ℝ)}
    (h₁ : Subgroup.map (MulAut.conj g₁).toMonoidHom S₁ = S₂)
    (h₂ : Subgroup.map (MulAut.conj g₂).toMonoidHom S₂ = S₃) :
    Subgroup.map (MulAut.conj (g₂ * g₁)).toMonoidHom S₁ = S₃ := by
  have hmul : (MulAut.conj (g₂ * g₁)).toMonoidHom =
      (MulAut.conj g₂).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom :=
    MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply, mul_assoc]
  rw [hmul, ← Subgroup.map_map, h₁, h₂]

private lemma not_exists_conj_eq_of_trace {H₁ H₂ : Subgroup SL(2, ℝ)}
    (h : ∃ m ∈ H₁, ∀ n ∈ H₂,
      (m : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ (n : Matrix (Fin 2) (Fin 2) ℝ).trace) :
    ¬ ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g).toMonoidHom H₁ = H₂ := by
  rintro ⟨g, hg⟩
  obtain ⟨m, hm, htr⟩ := h
  exact htr (g * m * g⁻¹) (hg ▸ Subgroup.mem_map.mpr ⟨m, hm, rfl⟩) (trace_sl2_conj g m).symm

private lemma trace_matA (t : ℝ) :
    (matA t : Matrix (Fin 2) (Fin 2) ℝ).trace = Real.exp (-t) + Real.exp t := by
  rw [coe_matA, Matrix.trace_fin_two]; simp

private lemma trace_matN (t : ℝ) : (matN t : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  rw [coe_matN, Matrix.trace_fin_two]; norm_num

private lemma trace_matK (t : ℝ) :
    (matK t : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos t := by
  rw [coe_matK, Matrix.trace_fin_two]; simp; ring

private lemma trace_matAPrime (t : ℝ) :
    (matAPrime t : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh t := by
  rw [coe_matAPrime, Matrix.trace_fin_two]; simp; ring

private lemma trace_matNPrime (t : ℝ) : (matNPrime t : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  rw [coe_matNPrime, Matrix.trace_fin_two]; norm_num

private lemma two_lt_trace_matA_one : 2 < (matA 1 : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [trace_matA]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hne : Real.exp 1 ≠ 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hid : Real.exp (-1) + Real.exp 1 - 2 = (Real.exp 1 - 1) ^ 2 / Real.exp 1 := by
    rw [Real.exp_neg]; field_simp [hpos.ne']; ring
  linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hpos]

private lemma two_lt_trace_matAPrime_one : 2 < (matAPrime 1 : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [trace_matAPrime, Real.cosh_eq]; linarith [two_lt_trace_matA_one, trace_matA 1]

/-- Every nontrivial continuous one-parameter subgroup of `SL(2, ℝ)` is conjugate in `SL(2, ℝ)`
to `subgroupH τ` for a unique `τ ∈ {-1, 0, 1}`. -/
theorem existsUnique_tau_conj_subgroupH_of_nontrivial
    {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    (hφ : ∃ t : Multiplicative ℝ, φ t ≠ 1) :
    ∃! τ : ℝ, τ ∈ ({-1, 0, 1} : Set ℝ) ∧
      ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g).toMonoidHom φ.toMonoidHom.range = subgroupH τ :=
  by
  obtain ⟨τ, hτ, g, c, hc, hgen⟩ := exists_conj_homH_of_nontrivial hφ
  have hex : Subgroup.map (MulAut.conj g⁻¹).toMonoidHom φ.toMonoidHom.range = subgroupH τ := by
    rw [← homH_range τ]; exact range_eq_conj_of_forall_conj hc hgen
  refine ⟨τ, ⟨hτ, g⁻¹, hex⟩, fun τ' ⟨hτ', g', hex'⟩ ↦ ?_⟩
  have hconj := conj_subgroup_trans (inv_inv g ▸ conj_subgroup_symm hex) hex'
  have hnot_1_neg1 : ¬ ∃ h : SL(2, ℝ),
      Subgroup.map (MulAut.conj h).toMonoidHom (subgroupH 1) = subgroupH (-1) := by
    rw [subgroupH_one, subgroupH_neg_one]
    refine not_exists_conj_eq_of_trace
      ⟨matAPrime 1, mem_subgroupAPrime_iff.mpr ⟨1, rfl⟩, fun n hn ↦ ?_⟩
    obtain ⟨t, rfl⟩ := mem_subgroupK_iff.mp hn
    linarith [two_lt_trace_matAPrime_one, trace_matK t, Real.cos_le_one t]
  have hnot_1_0 : ¬ ∃ h : SL(2, ℝ),
      Subgroup.map (MulAut.conj h).toMonoidHom (subgroupH 1) = subgroupH 0 := by
    rw [subgroupH_one, subgroupH_zero]
    refine not_exists_conj_eq_of_trace
      ⟨matAPrime 1, mem_subgroupAPrime_iff.mpr ⟨1, rfl⟩, fun n hn ↦ ?_⟩
    obtain ⟨t, rfl⟩ := mem_subgroupNPrime_iff.mp hn
    linarith [two_lt_trace_matAPrime_one, trace_matNPrime t]
  have hnot_neg1_0 : ¬ ∃ h : SL(2, ℝ),
      Subgroup.map (MulAut.conj h).toMonoidHom (subgroupH (-1)) = subgroupH 0 := by
    rw [subgroupH_neg_one, subgroupH_zero]
    refine not_exists_conj_eq_of_trace
      ⟨matK Real.pi, mem_subgroupK_iff.mpr ⟨Real.pi, rfl⟩, fun n hn ↦ ?_⟩
    obtain ⟨t, rfl⟩ := mem_subgroupNPrime_iff.mp hn
    rw [trace_matK, Real.cos_pi, trace_matNPrime]; norm_num
  rcases hτ with rfl | rfl | rfl <;> rcases hτ' with rfl | rfl | rfl
  · rfl
  · exact absurd ⟨g' * g, hconj⟩ hnot_neg1_0
  · exact absurd ⟨(g' * g)⁻¹, conj_subgroup_symm hconj⟩ hnot_1_neg1
  · exact absurd ⟨(g' * g)⁻¹, conj_subgroup_symm hconj⟩ hnot_neg1_0
  · rfl
  · exact absurd ⟨(g' * g)⁻¹, conj_subgroup_symm hconj⟩ hnot_1_0
  · exact absurd ⟨g' * g, hconj⟩ hnot_1_neg1
  · exact absurd ⟨g' * g, hconj⟩ hnot_1_0
  · rfl

/-- Every nontrivial continuous one-parameter subgroup of `SL(2, ℝ)` is conjugate in `SL(2, ℝ)`
to a unique one of `subgroupA`, `subgroupN`, `subgroupK`. -/
theorem exists_conj_subgroupANK_of_nontrivial
    {φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)}
    (hφ : ∃ t : Multiplicative ℝ, φ t ≠ 1) :
    ∃! H : Subgroup SL(2, ℝ), H ∈ ({subgroupA, subgroupN, subgroupK} : Set (Subgroup SL(2, ℝ))) ∧
      ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g).toMonoidHom φ.toMonoidHom.range = H := by
  obtain ⟨g, c, hc, hcase⟩ := exists_conj_homANK_of_nontrivial hφ
  have huniq {H₁ H₂ : Subgroup SL(2, ℝ)}
      (h₁ : H₁ ∈ ({subgroupA, subgroupN, subgroupK} : Set (Subgroup SL(2, ℝ))))
      (h₂ : H₂ ∈ ({subgroupA, subgroupN, subgroupK} : Set (Subgroup SL(2, ℝ))))
      (g₁ g₂ : SL(2, ℝ))
      (hg₁ : Subgroup.map (MulAut.conj g₁).toMonoidHom φ.toMonoidHom.range = H₁)
      (hg₂ : Subgroup.map (MulAut.conj g₂).toMonoidHom φ.toMonoidHom.range = H₂) :
      H₁ = H₂ := by
    have hconj := conj_subgroup_trans (conj_subgroup_symm hg₁) hg₂
    have hnot_AN : ¬ ∃ h : SL(2, ℝ),
        Subgroup.map (MulAut.conj h).toMonoidHom subgroupA = subgroupN :=
      not_exists_conj_eq_of_trace ⟨matA 1, mem_subgroupA_iff.mpr ⟨1, rfl⟩, fun n hn ↦ by
        obtain ⟨t, rfl⟩ := mem_subgroupN_iff.mp hn; linarith [two_lt_trace_matA_one, trace_matN t]⟩
    have hnot_AK : ¬ ∃ h : SL(2, ℝ),
        Subgroup.map (MulAut.conj h).toMonoidHom subgroupA = subgroupK :=
      not_exists_conj_eq_of_trace ⟨matA 1, mem_subgroupA_iff.mpr ⟨1, rfl⟩, fun n hn ↦ by
        obtain ⟨t, rfl⟩ := mem_subgroupK_iff.mp hn
        linarith [two_lt_trace_matA_one, trace_matK t, Real.cos_le_one t]⟩
    have hnot_KN : ¬ ∃ h : SL(2, ℝ),
        Subgroup.map (MulAut.conj h).toMonoidHom subgroupK = subgroupN :=
      not_exists_conj_eq_of_trace ⟨matK Real.pi, mem_subgroupK_iff.mpr ⟨Real.pi, rfl⟩, fun n hn ↦ by
        obtain ⟨t, rfl⟩ := mem_subgroupN_iff.mp hn
        rw [trace_matK, Real.cos_pi, trace_matN]; norm_num⟩
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
    · rfl
    · exact absurd ⟨g₂ * g₁⁻¹, hconj⟩ hnot_AN
    · exact absurd ⟨g₂ * g₁⁻¹, hconj⟩ hnot_AK
    · exact absurd ⟨(g₂ * g₁⁻¹)⁻¹, conj_subgroup_symm hconj⟩ hnot_AN
    · rfl
    · exact absurd ⟨(g₂ * g₁⁻¹)⁻¹, conj_subgroup_symm hconj⟩ hnot_KN
    · exact absurd ⟨(g₂ * g₁⁻¹)⁻¹, conj_subgroup_symm hconj⟩ hnot_AK
    · exact absurd ⟨g₂ * g₁⁻¹, hconj⟩ hnot_KN
    · rfl
  rcases hcase with hA | hN | hK
  · have hex : Subgroup.map (MulAut.conj g⁻¹).toMonoidHom φ.toMonoidHom.range = subgroupA :=
      range_eq_conj_of_forall_conj (ψ := homA) hc hA
    exact ⟨subgroupA, ⟨by simp, g⁻¹, hex⟩, fun H' ⟨hH', g', hg'⟩ ↦
      (huniq (by simp) hH' g⁻¹ g' hex hg').symm⟩
  · have hex : Subgroup.map (MulAut.conj g⁻¹).toMonoidHom φ.toMonoidHom.range = subgroupN :=
      range_eq_conj_of_forall_conj (ψ := homN) hc hN
    exact ⟨subgroupN, ⟨by simp, g⁻¹, hex⟩, fun H' ⟨hH', g', hg'⟩ ↦
      (huniq (by simp) hH' g⁻¹ g' hex hg').symm⟩
  · have hex : Subgroup.map (MulAut.conj g⁻¹).toMonoidHom φ.toMonoidHom.range = subgroupK :=
      range_eq_conj_of_forall_conj (ψ := homK) hc hK
    exact ⟨subgroupK, ⟨by simp, g⁻¹, hex⟩, fun H' ⟨hH', g', hg'⟩ ↦
      (huniq (by simp) hH' g⁻¹ g' hex hg').symm⟩

/-! ### 2. Eigenvalues, Fixed Points of `A, N, K`, and `3`-Point Rigidity -/

/-- Characteristic polynomial `(X - exp(-t)) * (X - exp(t))` of `matA t`. -/
theorem charpoly_matA (t : ℝ) :
    (matA t : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.exp (-t))) *
        (Polynomial.X - Polynomial.C (Real.exp t)) := by
  rw [Matrix.charpoly_fin_two, trace_matA, (matA t).2, Polynomial.C_1]
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Polynomial.C_add, sub_mul, mul_sub, mul_sub, ← Polynomial.C_mul, hexp, Polynomial.C_1]; ring

/-- Real roots `{exp(-t), exp(t)}` of the characteristic polynomial of `matA t`. -/
theorem realRoots_charpoly_matA (t : ℝ) :
    {r : ℝ | (matA t : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r} =
      {Real.exp (-t), Real.exp t} := by
  ext r; rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, charpoly_matA]; simp [sub_eq_zero]

/-- For `t ≠ 0`, `matA t` has `2` distinct real characteristic roots. -/
theorem ncard_realRoots_charpoly_matA {t : ℝ} (ht : t ≠ 0) :
    {r : ℝ | (matA t : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r}.ncard = 2 := by
  rw [realRoots_charpoly_matA]
  exact Set.ncard_pair (Real.exp_injective.ne (fun h ↦ ht (by linarith)))

/-- For `t ≠ 0`, the fixed-point set of `matA t` on `ℙ ℝ (Fin 2 → ℝ)` is `{ofReal 0, infty}`. -/
theorem fixedPoints_matA {t : ℝ} (ht : t ≠ 0) :
    {p : ℙ ℝ (Fin 2 → ℝ) | matA t • p = p} =
      {Projectivization.ofReal 0, Projectivization.infty} := by
  ext p; rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
  · simp
  · simp only [Set.mem_ofPred_eq, matA_smul_ofReal, Projectivization.ofReal_inj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Projectivization.ofReal_ne_infty, or_false]
    have hexp : Real.exp (-2 * t) ≠ 1 := by
      rw [ne_eq, Real.exp_eq_one_iff]; exact fun h ↦ ht (by linarith)
    refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; ring⟩
    have h0 : (Real.exp (-2 * t) - 1) * x = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hexp)

/-- For `t ≠ 0`, `matA t` has exactly `2` fixed points on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem ncard_fixedPoints_matA {t : ℝ} (ht : t ≠ 0) :
    {p : ℙ ℝ (Fin 2 → ℝ) | matA t • p = p}.ncard = 2 := by
  rw [fixedPoints_matA ht]; exact Set.ncard_pair (Projectivization.ofReal_ne_infty 0)

/-- Characteristic polynomial `(X - 1) ^ 2` of `matN t`. -/
theorem charpoly_matN (t : ℝ) :
    (matN t : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (Polynomial.X - 1) ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_matN, (matN t).2]
  simp only [Polynomial.C_ofNat, Polynomial.C_1]; ring

/-- The unique real characteristic root of `matN t` is `1`. -/
theorem realRoots_charpoly_matN (t : ℝ) :
    {r : ℝ | (matN t : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r} = {1} := by
  ext r; rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, charpoly_matN]; simp [sub_eq_zero]

/-- `matN t` has `1` real characteristic root. -/
theorem ncard_realRoots_charpoly_matN (t : ℝ) :
    {r : ℝ | (matN t : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r}.ncard = 1 := by
  rw [realRoots_charpoly_matN, Set.ncard_singleton]

/-- For `t ≠ 0`, the unique fixed point of `matN t` on `ℙ ℝ (Fin 2 → ℝ)` is `infty`. -/
theorem fixedPoints_matN {t : ℝ} (ht : t ≠ 0) :
    {p : ℙ ℝ (Fin 2 → ℝ) | matN t • p = p} = {Projectivization.infty} := by
  ext p; rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩ <;> simp [ht]

/-- For `t ≠ 0`, `matN t` has `1` fixed point on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem ncard_fixedPoints_matN {t : ℝ} (ht : t ≠ 0) :
    {p : ℙ ℝ (Fin 2 → ℝ) | matN t • p = p}.ncard = 1 := by
  rw [fixedPoints_matN ht, Set.ncard_singleton]

/-- Characteristic polynomial `X ^ 2 - C (2 * cos t) * X + 1` of `matK t`. -/
theorem charpoly_matK (t : ℝ) :
    (matK t : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos t) * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_matK, (matK t).2, Polynomial.C_1]

/-- Counterexample at `t = π ≠ 0`: `matK π = -1` in `SL(2, ℝ)`, so `matK π` has real characteristic
root `-1` and fixes every point of `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem matK_pi_counterexample :
    Real.pi ≠ 0 ∧
      (matK Real.pi : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
      (matK Real.pi : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot (-1) ∧
      {p : ℙ ℝ (Fin 2 → ℝ) | matK Real.pi • p = p} = Set.univ := by
  have hmat : (matK Real.pi : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    rw [coe_matK, Real.cos_pi, Real.sin_pi]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsl : matK Real.pi = (-1 : SL(2, ℝ)) := Subtype.ext hmat
  refine ⟨Real.pi_ne_zero, hmat, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def, charpoly_matK, Real.cos_pi]; simp; norm_num
  · ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hsl, ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (-1 : SL(2, ℝ)) p,
      Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one, one_smul]

/-- When `Real.sin t ≠ 0`, `matK t` has no real characteristic roots. -/
theorem realRoots_charpoly_matK_of_sin_ne_zero {t : ℝ} (hsin : Real.sin t ≠ 0) :
    {r : ℝ | (matK t : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r} = ∅ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Polynomial.IsRoot.def,
    charpoly_matK, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  intro h0
  have hid : r ^ 2 - 2 * Real.cos t * r + 1 = (r - Real.cos t) ^ 2 + Real.sin t ^ 2 := by
    linear_combination -Real.cos_sq_add_sin_sq t
  nlinarith [sq_pos_of_ne_zero hsin, sq_nonneg (r - Real.cos t)]

/-- When `Real.sin t ≠ 0`, `matK t` has `0` real characteristic roots. -/
theorem ncard_realRoots_charpoly_matK_of_sin_ne_zero {t : ℝ} (hsin : Real.sin t ≠ 0) :
    {r : ℝ | (matK t : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r}.ncard = 0 := by
  rw [realRoots_charpoly_matK_of_sin_ne_zero hsin, Set.ncard_empty]

/-- When `Real.sin t ≠ 0`, `matK t` has no fixed points on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem fixedPoints_matK_of_sin_ne_zero {t : ℝ} (hsin : Real.sin t ≠ 0) :
    {p : ℙ ℝ (Fin 2 → ℝ) | matK t • p = p} = ∅ := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
  · rw [matK_smul_infty_of_ne_zero hsin]; exact Projectivization.ofReal_ne_infty _
  · by_cases hden : Real.sin t * x + Real.cos t = 0
    · rw [matK_smul_ofReal_of_eq_zero hden]; exact Projectivization.infty_ne_ofReal x
    · rw [matK_smul_ofReal_of_ne_zero hden, Projectivization.ofReal_inj]
      intro hx
      have hmul : Real.cos t * x - Real.sin t = x * (Real.sin t * x + Real.cos t) :=
        (div_eq_iff hden).mp hx
      have hsq : Real.sin t * (x ^ 2 + 1) = 0 := by linear_combination -hmul
      exact hsin ((mul_eq_zero.mp hsq).resolve_right (by positivity))

/-- When `Real.sin t ≠ 0`, `matK t` has `0` fixed points on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem ncard_fixedPoints_matK_of_sin_ne_zero {t : ℝ} (hsin : Real.sin t ≠ 0) :
    {p : ℙ ℝ (Fin 2 → ℝ) | matK t • p = p}.ncard = 0 := by
  rw [fixedPoints_matK_of_sin_ne_zero hsin, Set.ncard_empty]

/-- `3`-point rigidity in `PSL(2, ℝ)`: if two Möbius transformations in `PSL(2, ℝ)` agree on three
pairwise distinct points of `ℙ ℝ (Fin 2 → ℝ)`, then they are equal. -/
theorem psl_eq_of_smul_three {g₁ g₂ : PSL(2, ℝ)} {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₃₁ : p₃ ≠ p₁)
    (heq₁ : g₁ • p₁ = g₂ • p₁) (heq₂ : g₁ • p₂ = g₂ • p₂) (heq₃ : g₁ • p₃ = g₂ • p₃) :
    g₁ = g₂ := by
  have hinj : Function.Injective (fun p : ℙ ℝ (Fin 2 → ℝ) ↦ g₁ • p) := MulAction.injective g₁
  obtain ⟨_, -, huniq⟩ := (Projectivization.existsUnique_psl_smul_three_iff_tripleOrient_eq
    h₁₂ h₃₁.symm h₂₃ (hinj.ne h₁₂) (hinj.ne h₃₁.symm) (hinj.ne h₂₃)).mpr
    (Projectivization.tripleOrient_psl_smul g₁ p₁ p₂ p₃).symm
  exact (huniq g₁ ⟨rfl, rfl, rfl⟩).trans (huniq g₂ ⟨heq₁.symm, heq₂.symm, heq₃.symm⟩).symm

/-- `3`-point rigidity up to sign in `SL(2, ℝ)`: if `g₁, g₂ : SL(2, ℝ)` agree on three pairwise
distinct points of `ℙ ℝ (Fin 2 → ℝ)`, then `g₁ = g₂` or `g₁ = -g₂`. -/
theorem sl2_eq_or_neg_of_smul_three {g₁ g₂ : SL(2, ℝ)} {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₃₁ : p₃ ≠ p₁)
    (heq₁ : g₁ • p₁ = g₂ • p₁) (heq₂ : g₁ • p₂ = g₂ • p₂) (heq₃ : g₁ • p₃ = g₂ • p₃) :
    g₁ = g₂ ∨ g₁ = -g₂ := by
  have hpsl : (g₁ : PSL(2, ℝ)) = (g₂ : PSL(2, ℝ)) :=
    psl_eq_of_smul_three h₁₂ h₂₃ h₃₁
      (by simpa only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] using heq₁)
      (by simpa only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] using heq₂)
      (by simpa only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] using heq₃)
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hpsl with h | h
  · exact Or.inl h.symm
  · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)

/-- Non-uniqueness witness in `SL(2, ℝ)`: `-1 ≠ 1` in `SL(2, ℝ)`, yet `-1` and `1` induce the same
action on every point of `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem sl2_neg_one_smul_eq_and_ne_one :
    (-1 : SL(2, ℝ)) ≠ 1 ∧ ∀ p : ℙ ℝ (Fin 2 → ℝ), (-1 : SL(2, ℝ)) • p = (1 : SL(2, ℝ)) • p := by
  refine ⟨fun h ↦ ?_, fun p ↦ ?_⟩
  · have h00 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    norm_num at h00
  · rw [one_smul, ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (-1 : SL(2, ℝ)) p,
      Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one, one_smul]

/-! ### 3. Subgroup Membership Classification by Trace and Fixed Points -/

/-- Counterexample in `SL(2, ℝ)`: `diag(-2, -2⁻¹)` has determinant `1` and two distinct real
characteristic roots `-2` and `-2⁻¹`, yet belongs to no continuous one-parameter subgroup of
`SL(2, ℝ)`. -/
theorem sl2_hyperbolic_neg_eig_not_mem_one_param :
    let g : SL(2, ℝ) :=
      ⟨Matrix.of ![![-2, 0], ![0, -(2⁻¹ : ℝ)]], by norm_num [Matrix.det_fin_two]⟩
    (g : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot (-2) ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot (-(2⁻¹ : ℝ)) ∧
      (-2 : ℝ) ≠ -(2⁻¹ : ℝ) ∧
      ∀ φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ), g ∉ φ.toMonoidHom.range := by
  intro g
  have htr : (g : Matrix (Fin 2) (Fin 2) ℝ).trace = -(5 / 2 : ℝ) := by
    rw [Matrix.trace_fin_two]; norm_num [g]
  refine ⟨?_, ?_, by norm_num, fun φ ⟨t, ht⟩ ↦ ?_⟩
  · rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, htr, g.2]; simp; norm_num
  · rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, htr, g.2]; simp; norm_num
  · obtain ⟨X, ⟨hX, rfl⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom φ
    have hX' : (Multiplicative.toAdd t • X).trace = 0 := by
      rw [Matrix.trace_smul, hX, smul_zero]
    have hge := neg_two_le_trace_exp_of_trace_eq_zero hX'
    have ht1 : sl2ExpHom X hX (Multiplicative.ofAdd (Multiplicative.toAdd t)) = g := by
      rw [ofAdd_toAdd]; exact ht
    have ht' := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) ht1
    rw [coe_sl2ExpHom] at ht'
    rw [ht', htr] at hge
    norm_num at hge

/-- Counterexample in `SL(2, ℝ)`: `-matN 1 = [[-1, -1], [0, -1]] ∈ SL(2, ℝ)` has a single real
characteristic root `-1`, yet lies in no conjugate of `subgroupN` and in no continuous
one-parameter subgroup of `SL(2, ℝ)`. -/
theorem sl2_parabolic_neg_not_mem_conj_subgroupN :
    {r : ℝ | ((-matN 1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).charpoly.IsRoot r} = {-1} ∧
      (¬ ∃ h : SL(2, ℝ), h * (-matN 1) * h⁻¹ ∈ subgroupN) ∧
      ∀ φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ),
        (-matN 1 : SL(2, ℝ)) ∉ φ.toMonoidHom.range := by
  have hcoe : ((-matN 1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![-1, -1], ![0, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_matN]
  have htr : ((-matN 1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 := by
    rw [hcoe, Matrix.trace_fin_two]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext r
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Matrix.charpoly_fin_two, htr, (-matN 1).2]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Set.mem_singleton_iff]
    have hid : r ^ 2 - -2 * r + 1 = (r + 1) ^ 2 := by ring
    rw [hid, sq_eq_zero_iff, add_eq_zero_iff_eq_neg]
  · rintro ⟨h, hh⟩
    obtain ⟨t, ht⟩ := mem_subgroupN_iff.mp hh
    have h1 := trace_sl2_conj h (-matN 1)
    rw [← ht, trace_matN, htr] at h1
    norm_num at h1
  · intro φ ⟨t, ht⟩
    obtain ⟨X, ⟨hX, rfl⟩, -⟩ := existsUnique_trace_zero_sl2ExpHom φ
    set Y : Matrix (Fin 2) (Fin 2) ℝ := Multiplicative.toAdd t • X
    have hY : Y.trace = 0 := by dsimp [Y]; rw [Matrix.trace_smul, hX, smul_zero]
    have hexp : NormedSpace.exp Y = Matrix.of ![![-1, -1], ![0, -1]] := by
      have ht1 : sl2ExpHom X hX (Multiplicative.ofAdd (Multiplicative.toAdd t)) = -matN 1 := by
        rw [ofAdd_toAdd]; exact ht
      have ht' := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ)) ht1
      rw [coe_sl2ExpHom] at ht'
      exact ht'.trans hcoe
    have hexp_tr : (NormedSpace.exp Y).trace = -2 := by rw [hexp, Matrix.trace_fin_two]; norm_num
    rcases le_or_gt Y.det 0 with hle | hgt
    · linarith [trace_exp_of_trace_eq_zero_of_det_nonpos hY hle,
        Real.one_le_cosh (Real.sqrt (-Y.det))]
    · have hcos_eq : Real.cos (Real.sqrt Y.det) = -1 := by
        linarith [trace_exp_of_trace_eq_zero_of_det_nonneg hY hgt.le]
      have hsin_eq : Real.sin (Real.sqrt Y.det) = 0 := by
        have hsq := Real.cos_sq_add_sin_sq (Real.sqrt Y.det)
        rw [hcos_eq] at hsq
        exact sq_eq_zero_iff.mp (by linarith)
      have hval := exp_smul_of_trace_eq_zero_of_det_pos hY hgt 1
      rw [one_smul, mul_one, hcos_eq, hsin_eq, zero_div, zero_smul, add_zero, hexp] at hval
      have h01 := congrFun (congrFun hval 0) 1
      norm_num at h01

private lemma det_traceless_part_sl2 (g : SL(2, ℝ)) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ) -
      (((g : Matrix (Fin 2) (Fin 2) ℝ).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).det =
      (4 - (g : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2) / 4 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
  linear_combination hdet

private lemma trace_traceless_part_sl2 (g : SL(2, ℝ)) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ) -
      (((g : Matrix (Fin 2) (Fin 2) ℝ).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp

private lemma coe_inv_conj_of_sub_eq {g k : SL(2, ℝ)} {α : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : (g : Matrix (Fin 2) (Fin 2) ℝ) - α • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (k : Matrix (Fin 2) (Fin 2) ℝ) * Z * ((k⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) :
    ((k⁻¹ * g * (k⁻¹)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Z := by
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      α • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (k : Matrix (Fin 2) (Fin 2) ℝ) * Z * ((k⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) :=
    eq_add_of_sub_eq' hX
  have hk : ((k⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (k : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, inv_inv, hg,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hk,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.one_mul, Matrix.mul_assoc, hk,
    Matrix.mul_one]

/-- Sharp trace characterization in `SL(2, ℝ)` for conjugacy into `subgroupA`:
`g` is conjugate in `SL(2, ℝ)` to an element of `subgroupA` iff `2 < tr(g)` or `g = 1`. -/
theorem sl2_mem_conj_subgroupA_iff_trace (g : SL(2, ℝ)) :
    (∃ h : SL(2, ℝ), h * g * h⁻¹ ∈ subgroupA) ↔
      2 < (g : Matrix (Fin 2) (Fin 2) ℝ).trace ∨ g = 1 := by
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨t, ht⟩ := mem_subgroupA_iff.mp hh
    by_cases ht0 : t = 0
    · right; rw [ht0, matA_zero] at ht
      have h1 : h⁻¹ * (h * g * h⁻¹) * h = g := by group
      rw [← ht] at h1; simpa using h1.symm
    · left; rw [← trace_sl2_conj h g, ← ht, trace_matA]
      have hpos : 0 < Real.exp t := Real.exp_pos t
      have hne : Real.exp t ≠ 1 := by rw [ne_eq, Real.exp_eq_one_iff]; exact ht0
      have hid : Real.exp (-t) + Real.exp t - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
        rw [Real.exp_neg]; field_simp [hpos.ne']; ring
      linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hpos]
  · rintro (htr | rfl)
    · set τ : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ).trace
      set X : Matrix (Fin 2) (Fin 2) ℝ :=
        (g : Matrix (Fin 2) (Fin 2) ℝ) - (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hX : X.trace = 0 := trace_traceless_part_sl2 g
      have hdet_eq : X.det = (4 - τ ^ 2) / 4 := det_traceless_part_sl2 g
      have hdet : X.det < 0 := by rw [hdet_eq]; nlinarith
      obtain ⟨k, hconj⟩ := exists_sl2_conj_of_trace_eq_zero_of_det_neg hX hdet
      refine ⟨k⁻¹, mem_subgroupA_iff_pos_diag.mpr ?_⟩
      set r : ℝ := Real.sqrt (-X.det)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hdet)
      have hmat := coe_inv_conj_of_sub_eq hconj
      have hr2 : r ^ 2 = (τ ^ 2 - 4) / 4 := by
        dsimp [r]; rw [Real.sq_sqrt (neg_pos.mpr hdet).le, hdet_eq]; ring
      have hprod : (τ / 2 - r) * (τ / 2 + r) = 1 := by linear_combination -hr2
      have hdiff_pos : 0 < τ / 2 - r :=
        pos_of_mul_pos_left (hprod.symm ▸ zero_lt_one) (by linarith)
      exact ⟨by rw [hmat]; simp, by rw [hmat]; simp,
        by rw [hmat]; simpa [sub_eq_add_neg] using hdiff_pos⟩
    · exact ⟨1, by simp [subgroupA.one_mem]⟩

/-- Sharp trace characterization in `SL(2, ℝ)` for conjugacy into `subgroupN`:
`g` is conjugate in `SL(2, ℝ)` to an element of `subgroupN` iff `tr(g) = 2`. -/
theorem sl2_mem_conj_subgroupN_iff_trace (g : SL(2, ℝ)) :
    (∃ h : SL(2, ℝ), h * g * h⁻¹ ∈ subgroupN) ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  constructor
  · rintro ⟨h, hh⟩; obtain ⟨t, ht⟩ := mem_subgroupN_iff.mp hh
    rw [← trace_sl2_conj h g, ← ht, trace_matN]
  · intro htr
    set X : Matrix (Fin 2) (Fin 2) ℝ :=
      (g : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ)
    by_cases hX0 : X = 0
    · have hg1 : g = 1 := Subtype.ext (sub_eq_zero.mp hX0)
      exact ⟨1, by simp [hg1, subgroupN.one_mem]⟩
    · have hXeq : X = (g : Matrix (Fin 2) (Fin 2) ℝ) -
          (((g : Matrix (Fin 2) (Fin 2) ℝ).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [htr]; simp [X]
      have hXtr : X.trace = 0 := hXeq ▸ trace_traceless_part_sl2 g
      have hXdet : X.det = 0 := by rw [hXeq, det_traceless_part_sl2 g, htr]; norm_num
      obtain ⟨k, c, -, hconj⟩ := exists_sl2_conj_of_trace_eq_zero_of_det_eq_zero hXtr hXdet hX0
      have hconj' : (g : Matrix (Fin 2) (Fin 2) ℝ) -
          (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          (k : Matrix (Fin 2) (Fin 2) ℝ) * (c • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) *
            ((k⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
        simpa [X] using hconj
      refine ⟨k⁻¹, mem_subgroupN_iff.mpr ⟨c, Subtype.ext ?_⟩⟩
      rw [coe_inv_conj_of_sub_eq hconj', coe_matN]
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Sharp trace characterization in `SL(2, ℝ)` for conjugacy into `subgroupK`:
`g` is conjugate in `SL(2, ℝ)` to an element of `subgroupK` iff `|tr(g)| < 2`, `g = 1`, or
`g = -1`. -/
theorem sl2_mem_conj_subgroupK_iff_trace (g : SL(2, ℝ)) :
    (∃ h : SL(2, ℝ), h * g * h⁻¹ ∈ subgroupK) ↔
      |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 ∨ g = 1 ∨ g = -1 := by
  constructor
  · rintro ⟨h, hh⟩; obtain ⟨t, ht⟩ := mem_subgroupK_iff.mp hh
    have htr := trace_sl2_conj h g; rw [← ht, trace_matK] at htr
    rcases lt_or_eq_of_le (Real.abs_cos_le_one t) with hlt | heq
    · left; rw [← htr, abs_mul, Nat.abs_ofNat]; linarith
    · right
      have hsin : Real.sin t = 0 := by
        have hsq := Real.cos_sq_add_sin_sq t
        have hc2 : Real.cos t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
        exact sq_eq_zero_iff.mp (by linarith)
      rcases abs_eq (zero_le_one' ℝ) |>.mp heq with hc1 | hcm1
      · left
        have hm1 : matK t = 1 := Subtype.ext (by
          rw [coe_matK, hc1, hsin]; ext i j; fin_cases i <;> fin_cases j <;> simp)
        rw [hm1] at ht; have hg : h⁻¹ * (h * g * h⁻¹) * h = g := by group
        rw [← ht] at hg; simpa using hg.symm
      · right
        have hmm1 : matK t = -1 := Subtype.ext (by
          rw [coe_matK, hcm1, hsin]; ext i j; fin_cases i <;> fin_cases j <;> simp)
        rw [hmm1] at ht; have hg : h⁻¹ * (h * g * h⁻¹) * h = g := by group
        rw [← ht] at hg; ext i j
        have hij := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ) i j) hg.symm
        have hinv : ((h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (h : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        simpa [Matrix.SpecialLinearGroup.coe_mul, hinv] using hij
  · rintro (hlt | rfl | rfl)
    · set τ : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ).trace
      set X : Matrix (Fin 2) (Fin 2) ℝ :=
        (g : Matrix (Fin 2) (Fin 2) ℝ) - (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hX : X.trace = 0 := trace_traceless_part_sl2 g
      have hdet : 0 < X.det := by
        rw [det_traceless_part_sl2 g]
        have h := sq_lt_sq.mpr (show |τ| < |(2 : ℝ)| by simpa using hlt)
        norm_num at h; linarith
      obtain ⟨k, c, -, -, hconj⟩ := exists_sl2_conj_of_trace_eq_zero_of_det_pos hX hdet
      refine ⟨k⁻¹, ?_⟩
      rw [subgroupK_eq_subgroupHFull_neg_one, mem_subgroupHFull_iff]
      have hmat := coe_inv_conj_of_sub_eq hconj
      exact ⟨by rw [hmat]; simp, by rw [hmat]; simp⟩
    · exact ⟨1, by simp [subgroupK.one_mem]⟩
    · exact ⟨1, by simpa using (mem_subgroupK_iff.mpr ⟨Real.pi,
        Subtype.ext matK_pi_counterexample.2.1⟩)⟩

/-- Canonical hyperbolic one-parameter subgroup image `A` in `PSL(2, ℝ)`. -/
noncomputable def pslSubgroupA : Subgroup PSL(2, ℝ) :=
  Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) subgroupA

theorem pslSubgroupA_def :
    pslSubgroupA = Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) subgroupA := by rfl

@[simp, grind =] theorem mem_pslSubgroupA_iff {γ : PSL(2, ℝ)} :
    γ ∈ pslSubgroupA ↔ ∃ t : ℝ, (matA t : PSL(2, ℝ)) = γ := by
  simp only [pslSubgroupA_def, Subgroup.mem_map, QuotientGroup.mk'_apply, mem_subgroupA_iff]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, h⟩, fun ⟨t, h⟩ ↦ ⟨matA t, ⟨t, rfl⟩, h⟩⟩

/-- Canonical parabolic one-parameter subgroup image `N` in `PSL(2, ℝ)`. -/
noncomputable def pslSubgroupN : Subgroup PSL(2, ℝ) :=
  Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) subgroupN

theorem pslSubgroupN_def :
    pslSubgroupN = Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) subgroupN := by rfl

@[simp, grind =] theorem mem_pslSubgroupN_iff {γ : PSL(2, ℝ)} :
    γ ∈ pslSubgroupN ↔ ∃ t : ℝ, (matN t : PSL(2, ℝ)) = γ := by
  simp only [pslSubgroupN_def, Subgroup.mem_map, QuotientGroup.mk'_apply, mem_subgroupN_iff]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, h⟩, fun ⟨t, h⟩ ↦ ⟨matN t, ⟨t, rfl⟩, h⟩⟩

/-- Canonical elliptic one-parameter subgroup image `K` in `PSL(2, ℝ)`. -/
noncomputable def pslSubgroupK : Subgroup PSL(2, ℝ) :=
  Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) subgroupK

theorem pslSubgroupK_def :
    pslSubgroupK = Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) subgroupK := by rfl

@[simp, grind =] theorem mem_pslSubgroupK_iff {γ : PSL(2, ℝ)} :
    γ ∈ pslSubgroupK ↔ ∃ t : ℝ, (matK t : PSL(2, ℝ)) = γ := by
  simp only [pslSubgroupK_def, Subgroup.mem_map, QuotientGroup.mk'_apply, mem_subgroupK_iff]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, h⟩, fun ⟨t, h⟩ ↦ ⟨matK t, ⟨t, rfl⟩, h⟩⟩

/-- Canonical universal one-parameter subgroup image `H_τ` in `PSL(2, ℝ)`. -/
noncomputable def pslSubgroupH (τ : ℝ) : Subgroup PSL(2, ℝ) :=
  Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) (subgroupH τ)

theorem pslSubgroupH_def (τ : ℝ) :
    pslSubgroupH τ =
      Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) (subgroupH τ) := by rfl

private lemma ncard_fixedPoints_psl_conj (h γ : PSL(2, ℝ)) :
    {p : ℙ ℝ (Fin 2 → ℝ) | (h * γ * h⁻¹) • p = p}.ncard =
      {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard := by
  have himg : {p : ℙ ℝ (Fin 2 → ℝ) | (h * γ * h⁻¹) • p = p} =
      (fun q : ℙ ℝ (Fin 2 → ℝ) ↦ h • q) '' {q : ℙ ℝ (Fin 2 → ℝ) | γ • q = q} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hp ↦ ⟨h⁻¹ • p, ?_, smul_inv_smul h p⟩, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
    · calc γ • (h⁻¹ • p) = h⁻¹ • ((h * γ * h⁻¹) • p) := by simp [mul_smul]
        _ = h⁻¹ • p := by rw [hp]
    · subst hqp
      calc (h * γ * h⁻¹) • (h • q) = h • (γ • q) := by simp [mul_smul]
        _ = h • q := by rw [hq]
  rw [himg, Set.ncard_image_of_injective _ (MulAction.injective h)]

private lemma psl_exists_conj_mem_A_or_N_or_K (γ : PSL(2, ℝ)) :
    (∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupA) ∨
      (∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupN) ∨
      (∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupK) := by
  induction γ using QuotientGroup.induction_on with | H g₀ =>
  let g : SL(2, ℝ) := if 0 ≤ (g₀ : Matrix (Fin 2) (Fin 2) ℝ).trace then g₀ else -g₀
  have hg_mk : (g : PSL(2, ℝ)) = (g₀ : PSL(2, ℝ)) := by
    dsimp [g]; split_ifs
    · rfl
    · exact Matrix.ProjectiveSpecialLinearGroup.mk_neg g₀
  have hg_tr : 0 ≤ (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    dsimp [g]; split_ifs with h0
    · exact h0
    · change 0 ≤ (-(g₀ : Matrix (Fin 2) (Fin 2) ℝ)).trace; rw [Matrix.trace_neg]; linarith
  rw [← hg_mk]
  rcases lt_trichotomy (g : Matrix (Fin 2) (Fin 2) ℝ).trace 2 with hlt | heq | hgt
  · right; right
    have habs : |(g : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2 := by
      rw [abs_of_nonneg hg_tr]; exact hlt
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupK_iff_trace g).mpr (Or.inl habs)
    exact ⟨(h : PSL(2, ℝ)), Subgroup.mem_map_of_mem _ hh⟩
  · right; left
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupN_iff_trace g).mpr heq
    exact ⟨(h : PSL(2, ℝ)), Subgroup.mem_map_of_mem _ hh⟩
  · left
    obtain ⟨h, hh⟩ := (sl2_mem_conj_subgroupA_iff_trace g).mpr (Or.inl hgt)
    exact ⟨(h : PSL(2, ℝ)), Subgroup.mem_map_of_mem _ hh⟩

private lemma ncard_fixedPoints_of_mem_conj_pslSubgroupA {γ : PSL(2, ℝ)} (hγ : γ ≠ 1)
    (hA : ∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupA) :
    {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard = 2 := by
  obtain ⟨h, hh⟩ := hA; obtain ⟨t, ht⟩ := mem_pslSubgroupA_iff.mp hh
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [matA_zero, QuotientGroup.mk_one] at ht
    exact hγ (by have heq : h⁻¹ * (h * γ * h⁻¹) * h = γ := by group
                 rw [← ht] at heq; simpa using heq.symm)
  rw [← ncard_fixedPoints_psl_conj h γ, ← ht]
  simpa only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] using ncard_fixedPoints_matA ht0

private lemma ncard_fixedPoints_of_mem_conj_pslSubgroupN {γ : PSL(2, ℝ)} (hγ : γ ≠ 1)
    (hN : ∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupN) :
    {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard = 1 := by
  obtain ⟨h, hh⟩ := hN; obtain ⟨t, ht⟩ := mem_pslSubgroupN_iff.mp hh
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [matN_zero, QuotientGroup.mk_one] at ht
    exact hγ (by have heq : h⁻¹ * (h * γ * h⁻¹) * h = γ := by group
                 rw [← ht] at heq; simpa using heq.symm)
  rw [← ncard_fixedPoints_psl_conj h γ, ← ht]
  simpa only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] using ncard_fixedPoints_matN ht0

private lemma ncard_fixedPoints_of_mem_conj_pslSubgroupK {γ : PSL(2, ℝ)} (hγ : γ ≠ 1)
    (hK : ∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupK) :
    {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard = 0 := by
  obtain ⟨h, hh⟩ := hK; obtain ⟨t, ht⟩ := mem_pslSubgroupK_iff.mp hh
  have hsin : Real.sin t ≠ 0 := by
    intro hs0
    have hc2 : Real.cos t ^ 2 = 1 := by
      have hsq := Real.cos_sq_add_sin_sq t; rw [hs0] at hsq; linarith
    have hmk1 : (matK t : PSL(2, ℝ)) = 1 := by
      rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
      · have hm : matK t = 1 := Subtype.ext (by
          rw [coe_matK, hc1, hs0]; ext i j; fin_cases i <;> fin_cases j <;> simp)
        rw [hm, QuotientGroup.mk_one]
      · have hm : matK t = -1 := Subtype.ext (by
          rw [coe_matK, hcm1, hs0]; ext i j; fin_cases i <;> fin_cases j <;> simp)
        rw [hm, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
    rw [hmk1] at ht
    exact hγ (by have heq : h⁻¹ * (h * γ * h⁻¹) * h = γ := by group
                 rw [← ht] at heq; simpa using heq.symm)
  rw [← ncard_fixedPoints_psl_conj h γ, ← ht]
  simpa only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] using
    ncard_fixedPoints_matK_of_sin_ne_zero hsin

/-- Sharp fixed-point characterization of hyperbolic elements in `PSL(2, ℝ)`:
for `γ ≠ 1`, `γ` is conjugate in `PSL(2, ℝ)` into `pslSubgroupA` iff `γ` has `2` fixed points on
`ℙ ℝ (Fin 2 → ℝ)`. -/
theorem psl_mem_conj_subgroupA_iff_ncard_fixedPoints_eq_two {γ : PSL(2, ℝ)} (hγ : γ ≠ 1) :
    (∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupA) ↔
      {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard = 2 := by
  refine ⟨ncard_fixedPoints_of_mem_conj_pslSubgroupA hγ, fun hcard ↦ ?_⟩
  rcases psl_exists_conj_mem_A_or_N_or_K γ with hA | hN | hK
  · exact hA
  · linarith [ncard_fixedPoints_of_mem_conj_pslSubgroupN hγ hN]
  · linarith [ncard_fixedPoints_of_mem_conj_pslSubgroupK hγ hK]

/-- Sharp fixed-point characterization of parabolic elements in `PSL(2, ℝ)`:
for `γ ≠ 1`, `γ` is conjugate in `PSL(2, ℝ)` into `pslSubgroupN` iff `γ` has `1` fixed point on
`ℙ ℝ (Fin 2 → ℝ)`. -/
theorem psl_mem_conj_subgroupN_iff_ncard_fixedPoints_eq_one {γ : PSL(2, ℝ)} (hγ : γ ≠ 1) :
    (∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupN) ↔
      {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard = 1 := by
  refine ⟨ncard_fixedPoints_of_mem_conj_pslSubgroupN hγ, fun hcard ↦ ?_⟩
  rcases psl_exists_conj_mem_A_or_N_or_K γ with hA | hN | hK
  · linarith [ncard_fixedPoints_of_mem_conj_pslSubgroupA hγ hA]
  · exact hN
  · linarith [ncard_fixedPoints_of_mem_conj_pslSubgroupK hγ hK]

/-- Sharp fixed-point characterization of elliptic elements in `PSL(2, ℝ)`:
for `γ ≠ 1`, `γ` is conjugate in `PSL(2, ℝ)` into `pslSubgroupK` iff `γ` has `0` fixed points on
`ℙ ℝ (Fin 2 → ℝ)`. -/
theorem psl_mem_conj_subgroupK_iff_ncard_fixedPoints_eq_zero {γ : PSL(2, ℝ)} (hγ : γ ≠ 1) :
    (∃ h : PSL(2, ℝ), h * γ * h⁻¹ ∈ pslSubgroupK) ↔
      {p : ℙ ℝ (Fin 2 → ℝ) | γ • p = p}.ncard = 0 := by
  refine ⟨ncard_fixedPoints_of_mem_conj_pslSubgroupK hγ, fun hcard ↦ ?_⟩
  rcases psl_exists_conj_mem_A_or_N_or_K γ with hA | hN | hK
  · linarith [ncard_fixedPoints_of_mem_conj_pslSubgroupA hγ hA]
  · linarith [ncard_fixedPoints_of_mem_conj_pslSubgroupN hγ hN]
  · exact hK

/-! ### 4. Constructive `K`-`N`-`A` `3`-Transitivity, Reflection Corollary, and `ANK` Iwasawa -/

/-- Constructive `K`-`N`-`A` algorithm normalizing any positively oriented triple `(p₁, p₂, p₃)` on
`ℙ ℝ (Fin 2 → ℝ)` to `(ofReal 0, ofReal 1, infty)` via `(a * n * k)` with `k ∈ subgroupK`,
`n ∈ subgroupN`, and `a ∈ subgroupA`. -/
theorem exists_ank_smul_zero_one_infty {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (hp : IsPositivelyOriented p₁ p₂ p₃) :
    ∃ k ∈ subgroupK, ∃ n ∈ subgroupN, ∃ a ∈ subgroupA,
      (a * n * k) • p₁ = Projectivization.ofReal 0 ∧
        (a * n * k) • p₂ = Projectivization.ofReal 1 ∧
        (a * n * k) • p₃ = Projectivization.infty := by
  have hk_ex : ∃ k ∈ subgroupK, k • p₃ = Projectivization.infty := by
    rcases Projectivization.eq_infty_or_exists_ofReal p₃ with rfl | ⟨x₃, rfl⟩
    · exact ⟨1, subgroupK.one_mem, one_smul _ _⟩
    · set r : ℝ := Real.sqrt (1 + x₃ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr2 : r ^ 2 = 1 + x₃ ^ 2 := Real.sq_sqrt (by positivity)
      let k : SL(2, ℝ) := ⟨Matrix.of ![![x₃ / r, 1 / r], ![-1 / r, x₃ / r]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; field_simp [hr_pos.ne']; linear_combination -hr2⟩
      have hk_mem : k ∈ subgroupK := by
        rw [subgroupK_eq_subgroupHFull_neg_one, mem_subgroupHFull_iff]; simp [k]; ring
      refine ⟨k, hk_mem, sl2_smul_ofReal_of_eq_zero k ?_⟩; simp [k]; ring
  obtain ⟨k, hk, hkp₃⟩ := hk_ex
  have hkor : IsPositivelyOriented (k • p₁) (k • p₂) Projectivization.infty := by
    rw [← hkp₃]; exact (isPositivelyOriented_sl2_smul k p₁ p₂ p₃).mpr hp
  obtain ⟨-, hq₂inf, hinfq₁⟩ := isPositivelyOriented_ne hkor
  obtain ⟨x₁', hx₁'⟩ :=
    (Projectivization.eq_infty_or_exists_ofReal (k • p₁)).resolve_left hinfq₁.symm
  obtain ⟨x₂', hx₂'⟩ := (Projectivization.eq_infty_or_exists_ofReal (k • p₂)).resolve_left hq₂inf
  rw [hx₁', hx₂'] at hkor
  have hlt : x₁' < x₂' := (isPositivelyOriented_ofReal_ofReal_infty_iff x₁' x₂').mp hkor
  let n : SL(2, ℝ) := matN (-x₁')
  let d : ℝ := x₂' - x₁'
  have hd_pos : 0 < d := sub_pos.mpr hlt
  let a : SL(2, ℝ) := matA (Real.log d / 2)
  refine ⟨k, hk, n, mem_subgroupN_iff.mpr ⟨-x₁', rfl⟩, a,
    mem_subgroupA_iff.mpr ⟨Real.log d / 2, rfl⟩, ?_, ?_, ?_⟩
  · rw [mul_assoc, mul_smul, mul_smul, hx₁', matN_smul_ofReal, add_neg_cancel, matA_smul_ofReal,
      mul_zero]
  · rw [mul_assoc, mul_smul, mul_smul, hx₂', matN_smul_ofReal, ← sub_eq_add_neg, matA_smul_ofReal]
    have hexp : Real.exp (-2 * (Real.log d / 2)) * d = 1 := by
      have h1 : -2 * (Real.log d / 2) = -Real.log d := by ring
      rw [h1, Real.exp_neg, Real.exp_log hd_pos, inv_mul_cancel₀ hd_pos.ne']
    rw [hexp]
  · rw [mul_assoc, mul_smul, mul_smul, hkp₃, matN_smul_infty, matA_smul_infty]

/-- For any two positively oriented triples `(x₁, x₂, x₃)` and `(y₁, y₂, y₃)` on `ℙ ℝ (Fin 2 → ℝ)`,
there exists a unique Möbius transformation `φ : PSL(2, ℝ)` sending `x_j ↦ y_j` (`j = 1, 2, 3`). -/
theorem existsUnique_psl_smul_three_of_isPositivelyOriented
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsPositivelyOriented x₁ x₂ x₃) (hy : IsPositivelyOriented y₁ y₂ y₃) :
    ∃! φ : PSL(2, ℝ), φ • x₁ = y₁ ∧ φ • x₂ = y₂ ∧ φ • x₃ = y₃ := by
  obtain ⟨kx, -, nx, -, ax, -, hxx₁, hxx₂, hxx₃⟩ := exists_ank_smul_zero_one_infty hx
  obtain ⟨ky, -, ny, -, ay, -, hyy₁, hyy₂, hyy₃⟩ := exists_ank_smul_zero_one_infty hy
  let g : SL(2, ℝ) := (ay * ny * ky)⁻¹ * (ax * nx * kx)
  have hg₁ : (g : PSL(2, ℝ)) • x₁ = y₁ := by
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, mul_smul, hxx₁, ← hyy₁, inv_smul_smul]
  have hg₂ : (g : PSL(2, ℝ)) • x₂ = y₂ := by
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, mul_smul, hxx₂, ← hyy₂, inv_smul_smul]
  have hg₃ : (g : PSL(2, ℝ)) • x₃ = y₃ := by
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, mul_smul, hxx₃, ← hyy₃, inv_smul_smul]
  obtain ⟨hx₁₂, hx₂₃, hx₃₁⟩ := isPositivelyOriented_ne hx
  refine ⟨(g : PSL(2, ℝ)), ⟨hg₁, hg₂, hg₃⟩, fun φ ⟨hφ₁, hφ₂, hφ₃⟩ ↦ ?_⟩
  exact psl_eq_of_smul_three hx₁₂ hx₂₃ hx₃₁ (hφ₁.trans hg₁.symm) (hφ₂.trans hg₂.symm)
    (hφ₃.trans hg₃.symm)

/-- Lift characterization in `SL(2, ℝ)`: for positively oriented triples `(x₁, x₂, x₃)` and
`(y₁, y₂, y₃)`, there exists `g : SL(2, ℝ)` sending `x_j ↦ y_j` (`j = 1, 2, 3`), `-g ≠ g`, and
the fiber of all such `SL(2, ℝ)` matrices is `{g, -g}`. -/
theorem exists_sl2_smul_three_of_isPositivelyOriented
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsPositivelyOriented x₁ x₂ x₃) (hy : IsPositivelyOriented y₁ y₂ y₃) :
    ∃ g : SL(2, ℝ), g • x₁ = y₁ ∧ g • x₂ = y₂ ∧ g • x₃ = y₃ ∧ -g ≠ g ∧
      ∀ h : SL(2, ℝ), (h • x₁ = y₁ ∧ h • x₂ = y₂ ∧ h • x₃ = y₃) ↔ h = g ∨ h = -g := by
  obtain ⟨kx, -, nx, -, ax, -, hxx₁, hxx₂, hxx₃⟩ := exists_ank_smul_zero_one_infty hx
  obtain ⟨ky, -, ny, -, ay, -, hyy₁, hyy₂, hyy₃⟩ := exists_ank_smul_zero_one_infty hy
  let g : SL(2, ℝ) := (ay * ny * ky)⁻¹ * (ax * nx * kx)
  have hg₁ : g • x₁ = y₁ := by rw [mul_smul, hxx₁, ← hyy₁, inv_smul_smul]
  have hg₂ : g • x₂ = y₂ := by rw [mul_smul, hxx₂, ← hyy₂, inv_smul_smul]
  have hg₃ : g • x₃ = y₃ := by rw [mul_smul, hxx₃, ← hyy₃, inv_smul_smul]
  have hneg_ne : -g ≠ g := by
    intro heq
    have hm : (g : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext i j
      have hij := congrArg (fun m : SL(2, ℝ) ↦ (m : Matrix (Fin 2) (Fin 2) ℝ) i j) heq
      change -g i j = g i j at hij; change g i j = 0; linarith
    have hdet := g.2; rw [hm, Matrix.det_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨hx₁₂, hx₂₃, hx₃₁⟩ := isPositivelyOriented_ne hx
  have hneg_smul (p : ℙ ℝ (Fin 2 → ℝ)) : (-g) • p = g • p := by
    rw [← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (-g) p,
      Matrix.ProjectiveSpecialLinearGroup.mk_neg, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
  refine ⟨g, hg₁, hg₂, hg₃, hneg_ne, fun h ↦ ?_⟩
  constructor
  · rintro ⟨hh₁, hh₂, hh₃⟩
    exact sl2_eq_or_neg_of_smul_three hx₁₂ hx₂₃ hx₃₁
      (hh₁.trans hg₁.symm) (hh₂.trans hg₂.symm) (hh₃.trans hg₃.symm)
  · rintro (rfl | rfl)
    · exact ⟨hg₁, hg₂, hg₃⟩
    · rw [hneg_smul, hneg_smul, hneg_smul]; exact ⟨hg₁, hg₂, hg₃⟩

/-- For any two distinct triples `(x₁, x₂, x₃)` and `(y₁, y₂, y₃)` of the same circular orientation,
there exists a unique `φ : PSL(2, ℝ)` sending `x_j ↦ y_j` (`j = 1, 2, 3`). -/
theorem existsUnique_psl_smul_three_of_tripleOrient_eq
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    ∃! φ : PSL(2, ℝ), φ • x₁ = y₁ ∧ φ • x₂ = y₂ ∧ φ • x₃ = y₃ := by
  have hor_cases (s : SignType) (hs : s ≠ 0) : s = 1 ∨ s = -1 := by
    fin_cases s
    · exact absurd rfl hs
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨hx₁₂, hx₂₃, hx₃₁⟩ :=
    Projectivization.tripleOrient_eq_one_or_neg_one_iff.mp (hor_cases _ h.1)
  obtain ⟨hy₁₂, hy₂₃, hy₃₁⟩ :=
    Projectivization.tripleOrient_eq_one_or_neg_one_iff.mp (hor_cases _ (h.2 ▸ h.1))
  exact (Projectivization.existsUnique_psl_smul_three_iff_tripleOrient_eq
    hx₁₂ hx₃₁.symm hx₂₃ hy₁₂ hy₃₁.symm hy₂₃).mpr h.2

/-- The unique Möbius transformation `φ_{XY} ∈ PSL(2, ℝ)` mapping a distinct triple
`X = (x₁, x₂, x₃)` to a same-orientation distinct triple `Y = (y₁, y₂, y₃)`. -/
noncomputable def phiXY (x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ))
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    PSL(2, ℝ) :=
  (existsUnique_psl_smul_three_of_tripleOrient_eq h).choose

theorem phiXY_def (x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ))
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    phiXY x₁ x₂ x₃ y₁ y₂ y₃ h =
      (existsUnique_psl_smul_three_of_tripleOrient_eq h).choose := by rfl

/-- Specification of `phiXY`: it maps `(x₁, x₂, x₃)` to `(y₁, y₂, y₃)`. -/
theorem phiXY_spec (x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ))
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    phiXY x₁ x₂ x₃ y₁ y₂ y₃ h • x₁ = y₁ ∧
      phiXY x₁ x₂ x₃ y₁ y₂ y₃ h • x₂ = y₂ ∧
      phiXY x₁ x₂ x₃ y₁ y₂ y₃ h • x₃ = y₃ :=
  (existsUnique_psl_smul_three_of_tripleOrient_eq h).choose_spec.1

@[simp, grind =] theorem phiXY_smul_first (x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ))
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    phiXY x₁ x₂ x₃ y₁ y₂ y₃ h • x₁ = y₁ := (phiXY_spec x₁ x₂ x₃ y₁ y₂ y₃ h).1

@[simp, grind =] theorem phiXY_smul_second (x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ))
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    phiXY x₁ x₂ x₃ y₁ y₂ y₃ h • x₂ = y₂ := (phiXY_spec x₁ x₂ x₃ y₁ y₂ y₃ h).2.1

@[simp, grind =] theorem phiXY_smul_third (x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ))
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃) :
    phiXY x₁ x₂ x₃ y₁ y₂ y₃ h • x₃ = y₃ := (phiXY_spec x₁ x₂ x₃ y₁ y₂ y₃ h).2.2

/-- Uniqueness characterization of `phiXY`. -/
theorem eq_phiXY_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h : Projectivization.tripleOrient x₁ x₂ x₃ ≠ 0 ∧
      Projectivization.tripleOrient x₁ x₂ x₃ = Projectivization.tripleOrient y₁ y₂ y₃)
    {φ : PSL(2, ℝ)} :
    φ = phiXY x₁ x₂ x₃ y₁ y₂ y₃ h ↔ φ • x₁ = y₁ ∧ φ • x₂ = y₂ ∧ φ • x₃ = y₃ :=
  ⟨fun hφ ↦ hφ ▸ phiXY_spec x₁ x₂ x₃ y₁ y₂ y₃ h,
    fun hφ ↦ (existsUnique_psl_smul_three_of_tripleOrient_eq h).choose_spec.2 φ hφ⟩

/-- Opposite-orientation reflection corollary: for any two triples `(x₁, x₂, x₃)` and `(y₁, y₂, y₃)`
with opposite circular orientations, there exists a unique `φ : PSL(2, ℝ)` such that
`φ • (reflZeroInftyGL • x_j) = y_j` for `j = 1, 2, 3`. -/
theorem existsUnique_psl_smul_reflZeroInftyGL_of_opposite_orient
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℙ ℝ (Fin 2 → ℝ)}
    (hor : (IsPositivelyOriented x₁ x₂ x₃ ∧ IsNegativelyOriented y₁ y₂ y₃) ∨
      (IsNegativelyOriented x₁ x₂ x₃ ∧ IsPositivelyOriented y₁ y₂ y₃)) :
    ∃! φ : PSL(2, ℝ),
      φ • (reflZeroInftyGL • x₁) = y₁ ∧
        φ • (reflZeroInftyGL • x₂) = y₂ ∧
        φ • (reflZeroInftyGL • x₃) = y₃ := by
  refine existsUnique_psl_smul_three_of_tripleOrient_eq ?_
  rw [tripleOrient_reflZeroInftyGL_smul]
  rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [(isPositivelyOriented_iff x₁ x₂ x₃).mp hx, (isNegativelyOriented_iff y₁ y₂ y₃).mp hy]
    exact ⟨by decide, rfl⟩
  · rw [(isNegativelyOriented_iff x₁ x₂ x₃).mp hx, (isPositivelyOriented_iff y₁ y₂ y₃).mp hy]
    exact ⟨by decide, by decide⟩

private lemma subgroupA_eq_comap_posDiagonalSubgroup :
    subgroupA =
      (TauCeti.posDiagonalSubgroup (Fin 2) ℝ).comap
        (Matrix.SpecialLinearGroup.toGL : SL(2, ℝ) →* _) := by
  ext g
  rw [mem_subgroupA_iff_pos_diag, Subgroup.mem_comap, TauCeti.mem_posDiagonalSubgroup_iff,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  constructor
  · rintro ⟨h01, h10, h00⟩
    have hdet : g 0 0 * g 1 1 = 1 := by
      have h := g.2; rw [Matrix.det_fin_two, h01, h10] at h; simpa using h
    have h11 : 0 < g 1 1 := pos_of_mul_pos_right (hdet.symm ▸ zero_lt_one) h00.le
    refine ⟨![g 0 0, g 1 1], fun i ↦ by fin_cases i <;> assumption, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
  · rintro ⟨d, hd, hmat⟩
    exact ⟨by rw [hmat]; simp, by rw [hmat]; simp, by rw [hmat]; simpa using hd 0⟩

private lemma subgroupN_eq_comap_upperUnitriangularGroup :
    subgroupN =
      (TauCeti.upperUnitriangularGroup (Fin 2) ℝ).comap
        (Matrix.SpecialLinearGroup.toGL : SL(2, ℝ) →* _) := by
  ext g
  rw [mem_subgroupN_iff_upper_unitriangular, Subgroup.mem_comap,
    TauCeti.UpperUnitriangularGroup.mem_iff]
  change _ ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).IsUpperUnitriangular
  rw [Matrix.isUpperUnitriangular_def]
  constructor
  · rintro ⟨h00, h10, h11⟩
    exact ⟨fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> assumption⟩
  · rintro ⟨hup, hdiag⟩
    exact ⟨hdiag 0, hup (by decide : (0 : Fin 2) < 1), hdiag 1⟩

private lemma conj_mem_subgroupN_of_mem_subgroupA {a n : SL(2, ℝ)}
    (ha : a ∈ subgroupA) (hn : n ∈ subgroupN) :
    a * n * a⁻¹ ∈ subgroupN := by
  obtain ⟨ha01, ha10, -⟩ := mem_subgroupA_iff_pos_diag.mp ha
  obtain ⟨hn00, hn10, hn11⟩ := mem_subgroupN_iff_upper_unitriangular.mp hn
  have hdet : a 0 0 * a 1 1 = 1 := by
    have h := a.2; rw [Matrix.det_fin_two, ha01, ha10] at h; simpa using h
  rw [mem_subgroupN_iff_upper_unitriangular]
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two])
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha01, ha10, hn00, hn10, hn11]; linear_combination hdet
  · simp [Matrix.mul_apply, Fin.sum_univ_two, ha01, ha10, hn10, hn11]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ha01, ha10, hn00, hn10, hn11]; linear_combination hdet

private noncomputable def ankToKanHomeomorph :
    subgroupA × subgroupN × subgroupK ≃ₜ subgroupK × subgroupA × subgroupN where
  toFun x := (x.2.2⁻¹, x.1⁻¹,
    ⟨x.1.1 * (x.2.1⁻¹).1 * x.1.1⁻¹, conj_mem_subgroupN_of_mem_subgroupA x.1.2 x.2.1⁻¹.2⟩)
  invFun y := (y.2.1⁻¹,
    ⟨y.2.1.1 * (y.2.2⁻¹).1 * y.2.1.1⁻¹, conj_mem_subgroupN_of_mem_subgroupA y.2.1.2 y.2.2⁻¹.2⟩,
    y.1⁻¹)
  left_inv := by
    rintro ⟨a, n, k⟩
    refine Prod.ext (inv_inv a) (Prod.ext (Subtype.ext ?_) (inv_inv k))
    change a.1⁻¹ * (a.1 * n.1⁻¹ * a.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ = n.1; group
  right_inv := by
    rintro ⟨k, a, u⟩
    refine Prod.ext (inv_inv k) (Prod.ext (inv_inv a) (Subtype.ext ?_))
    change a.1⁻¹ * (a.1 * u.1⁻¹ * a.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ = u.1; group
  continuous_toFun := by
    have ha : Continuous (fun x : subgroupA × subgroupN × subgroupK ↦ x.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hn : Continuous (fun x : subgroupA × subgroupN × subgroupK ↦ x.2.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact (continuous_snd.comp continuous_snd).inv.prodMk
      (continuous_fst.inv.prodMk (Continuous.subtype_mk ((ha.mul hn.inv).mul ha.inv) _))
  continuous_invFun := by
    have ha : Continuous (fun y : subgroupK × subgroupA × subgroupN ↦ y.2.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hu : Continuous (fun y : subgroupK × subgroupA × subgroupN ↦ y.2.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (continuous_fst.comp continuous_snd).inv.prodMk
      ((Continuous.subtype_mk ((ha.mul hu.inv).mul ha.inv) _).prodMk continuous_fst.inv)

private lemma subgroupK_eq_comap_unitarySubgroup :
    subgroupK =
      Subgroup.comap Matrix.SpecialLinearGroup.toGL (unitarySubgroup (GL (Fin 2) ℝ)) := by
  ext g
  rw [subgroupK_eq_so2Subgroup, Matrix.SpecialLinearGroup.mem_so2Subgroup_iff, Subgroup.mem_comap]

private noncomputable def iwasawaKANCast :
    subgroupK × subgroupA × subgroupN ≃ₜ
      (Subgroup.comap Matrix.SpecialLinearGroup.toGL (unitarySubgroup (GL (Fin 2) ℝ))) ×
      (Subgroup.comap Matrix.SpecialLinearGroup.toGL (TauCeti.posDiagonalSubgroup (Fin 2) ℝ)) ×
      (Subgroup.comap Matrix.SpecialLinearGroup.toGL
        (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)) where
  toFun y :=
    (⟨y.1.1, subgroupK_eq_comap_unitarySubgroup ▸ y.1.2⟩,
     ⟨y.2.1.1, subgroupA_eq_comap_posDiagonalSubgroup ▸ y.2.1.2⟩,
     ⟨y.2.2.1, subgroupN_eq_comap_upperUnitriangularGroup ▸ y.2.2.2⟩)
  invFun z :=
    (⟨z.1.1, subgroupK_eq_comap_unitarySubgroup.symm ▸ z.1.2⟩,
     ⟨z.2.1.1, subgroupA_eq_comap_posDiagonalSubgroup.symm ▸ z.2.1.2⟩,
     ⟨z.2.2.1, subgroupN_eq_comap_upperUnitriangularGroup.symm ▸ z.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      ((Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        _).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
          _))
  continuous_invFun :=
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      ((Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        _).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
          _))

private noncomputable def iwasawaANKHomeomorphAux : subgroupA × subgroupN × subgroupK ≃ₜ SL(2, ℝ) :=
  ankToKanHomeomorph.trans
    (iwasawaKANCast.trans ((TauCeti.iwasawaSLHomeomorph 2).trans (Homeomorph.inv SL(2, ℝ))))

private lemma iwasawaANKHomeomorphAux_apply (x : subgroupA × subgroupN × subgroupK) :
    iwasawaANKHomeomorphAux x = x.1.1 * x.2.1.1 * x.2.2.1 := by
  dsimp only [iwasawaANKHomeomorphAux, Homeomorph.trans_apply, Homeomorph.inv_apply]
  rw [TauCeti.iwasawaSLHomeomorph_apply]
  change (x.2.2.1⁻¹ * x.1.1⁻¹ * (x.1.1 * x.2.1.1⁻¹ * x.1.1⁻¹))⁻¹ = x.1.1 * x.2.1.1 * x.2.2.1
  group

/-- Global topological `ANK` Iwasawa decomposition `subgroupA × subgroupN × subgroupK ≃ₜ SL(2, ℝ)`
given by `(a, n, k) ↦ a * n * k`. -/
noncomputable def iwasawaANKHomeomorph : subgroupA × subgroupN × subgroupK ≃ₜ SL(2, ℝ) where
  toFun x := x.1.1 * x.2.1.1 * x.2.2.1
  invFun := iwasawaANKHomeomorphAux.symm
  left_inv x := by dsimp only; rw [← iwasawaANKHomeomorphAux_apply, Homeomorph.symm_apply_apply]
  right_inv g := by dsimp only; rw [← iwasawaANKHomeomorphAux_apply, Homeomorph.apply_symm_apply]
  continuous_toFun := iwasawaANKHomeomorphAux.continuous.congr iwasawaANKHomeomorphAux_apply
  continuous_invFun := iwasawaANKHomeomorphAux.symm.continuous

@[simp, grind =] theorem iwasawaANKHomeomorph_apply (x : subgroupA × subgroupN × subgroupK) :
    iwasawaANKHomeomorph x = x.1.1 * x.2.1.1 * x.2.2.1 := by rfl

/-- Unique `ANK` Iwasawa factorization: every `g : SL(2, ℝ)` factors uniquely as `g = a * n * k`
with `a ∈ subgroupA`, `n ∈ subgroupN`, and `k ∈ subgroupK`. -/
theorem existsUnique_iwasawa_ank (g : SL(2, ℝ)) :
    ∃! x : subgroupA × subgroupN × subgroupK, x.1.1 * x.2.1.1 * x.2.2.1 = g :=
  iwasawaANKHomeomorph.bijective.existsUnique g

end Papers.arxiv_1507_02257
