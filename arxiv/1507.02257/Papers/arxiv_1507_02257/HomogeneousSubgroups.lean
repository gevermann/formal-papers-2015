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

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_1507_02257.Pairings

import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Subgroup.SpecialLinear

/-!
# Triple Orientation, Canonical Subgroups, and Matrix Exponentials in $\mathrm{SL}(2, \mathbb{R})$

This module formalizes circular triple orientation and projective cyclic order on
$\mathbb{R}\mathrm{P}^1$, the orientation-reversing reflection $C_{0\infty}$, explicit conjugacies
and universal $H_\tau$ matrix characterizations of the canonical subgroups $A, N, K, A', N'$, and
closed-form matrix exponentials and Lie-algebraic classification of all continuous one-parameter
subgroups of $\mathrm{SL}(2, \mathbb{R})$ from Vladimir V. Kisil, "Poincaré Extension of Möbius
Transformations" (`arXiv:1507.02257`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1507.02257».IsPositivelyOriented`,
  `Papers.«arxiv-1507.02257».IsNegativelyOriented`, `Papers.«arxiv-1507.02257».projLt`,
  `Papers.«arxiv-1507.02257».reflZeroInftyMat`, `Papers.«arxiv-1507.02257».reflZeroInftyGL`:
  circular triple orientation, linear projective order on $\mathbb{R} \cup \{\infty\}$,
  $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{PSL}(2, \mathbb{R})$ invariance, and the
  orientation-reversing reflection $C_{0\infty}$.
* `Papers.«arxiv-1507.02257».exists_conj_subgroupA_eq_subgroupAPrime`,
  `Papers.«arxiv-1507.02257».exists_conj_subgroupN_eq_subgroupNPrime`,
  `Papers.«arxiv-1507.02257».subgroupK_eq_so2Subgroup`,
  `Papers.«arxiv-1507.02257».subgroupK_eq_subgroupHFull_neg_one`,
  `Papers.«arxiv-1507.02257».subgroupNPrime_coe_eq_subgroupHFull_zero_pos`,
  `Papers.«arxiv-1507.02257».subgroupAPrime_coe_eq_subgroupHFull_one_pos`: explicit conjugacies
  $A \sim A'$ and $N \sim N'$ in $\mathrm{SL}(2, \mathbb{R})$ and characterizations inside the
  universal matrix family $H_\tau$.
* `Papers.«arxiv-1507.02257».sl2Exp`, `Papers.«arxiv-1507.02257».sl2ExpHom`,
  `Papers.«arxiv-1507.02257».exp_smul_of_trace_eq_zero_of_det_neg`,
  `Papers.«arxiv-1507.02257».exp_smul_of_trace_eq_zero_of_det_eq_zero`,
  `Papers.«arxiv-1507.02257».exp_smul_of_trace_eq_zero_of_det_pos`,
  `Papers.«arxiv-1507.02257».neg_two_le_trace_exp_of_trace_eq_zero`,
  `Papers.«arxiv-1507.02257».existsUnique_trace_zero_sl2ExpHom`: closed-form exponentials of
  trace-zero $2 \times 2$ real matrices, the trace lower bound $\mathrm{tr}(\exp X) \ge -2$, and
  bijection between continuous one-parameter subgroups of $\mathrm{SL}(2, \mathbb{R})$ and
  $\mathfrak{sl}(2, \mathbb{R})$.

## Source correspondence

Citing `poincare-extension.tex` (`arXiv:1507.02257`):

* Section 5, triple orientation and Eq. (19):
  `IsPositivelyOriented`, `IsNegativelyOriented`, `projLt`, `isPositivelyOriented_iff_projLt`,
  `isPositivelyOriented_ofReal_iff`, `moebius_sub_moebius`, `isPositivelyOriented_sl2_smul`,
  `isNegativelyOriented_sl2_smul`, `reflZeroInftyMat`, `reflZeroInftyGL`,
  `isPositivelyOriented_reflZeroInftyGL_smul_iff`.
* Section 5, canonical one-parameter subgroups (Eqs. (20)–(22)) and Lie exponential parametrization:
  `exists_conj_subgroupA_eq_subgroupAPrime`, `exists_conj_subgroupN_eq_subgroupNPrime`,
  `subgroupK_eq_so2Subgroup`, `subgroupK_eq_subgroupHFull_neg_one`,
  `subgroupNPrime_coe_eq_subgroupHFull_zero_pos`,
  `subgroupAPrime_coe_eq_subgroupHFull_one_pos`, `mem_subgroupA_iff_pos_diag`,
  `mem_subgroupN_iff_upper_unitriangular`, `sl2Exp`, `sl2ExpHom`,
  `exp_smul_of_trace_eq_zero_of_det_neg`, `exp_smul_of_trace_eq_zero_of_det_eq_zero`,
  `exp_smul_of_trace_eq_zero_of_det_pos`, `trace_exp_of_trace_eq_zero_of_det_nonpos`,
  `trace_exp_of_trace_eq_zero_of_det_nonneg`, `neg_two_le_trace_exp_of_trace_eq_zero`,
  `sl2ExpHom_injective`, `existsUnique_trace_zero_sl2ExpHom`.

## Formalization notes

* Section 5 (lines 1103–1105 of `poincare-extension.tex` in `arXiv:1507.02257`): the displayed
  two-clause condition `x_1 < x_2 < x_3` or `x_3 < x_1 < x_2` omits the third cyclic case
  `x_2 < x_3 < x_1`; it fails on `(3, 1, 2)` and fails to be
  $\mathrm{SL}(2, \mathbb{R})$-invariant (`two_clause_order_counterexample`,
  `two_clause_order_not_sl2_invariant`, repaired in `isPositivelyOriented_iff_projLt`).
* Section 5 (line 1116 of `poincare-extension.tex` in `arXiv:1507.02257`): the resolvent
  denominator `(cx+b)(cy+d)` contains a typographical `b` for `d`
  (`moebius_sub_moebius_typo_counterexample`, repaired in `moebius_sub_moebius`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open Matrix Set

namespace Papers.arxiv_1507_02257

/-! ### 1. Triple Orientation, Cyclic Order, and Reflection -/

/-- Positive circular orientation of an ordered triple `(p₁, p₂, p₃)` on `ℙ ℝ (Fin 2 → ℝ)`,
meaning `Projectivization.tripleOrient p₁ p₂ p₃ = 1`. -/
def IsPositivelyOriented (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  Projectivization.tripleOrient p₁ p₂ p₃ = 1

theorem isPositivelyOriented_def (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsPositivelyOriented p₁ p₂ p₃ = (Projectivization.tripleOrient p₁ p₂ p₃ = 1) := rfl

@[simp, grind =] theorem isPositivelyOriented_iff (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsPositivelyOriented p₁ p₂ p₃ ↔ Projectivization.tripleOrient p₁ p₂ p₃ = 1 := Iff.rfl

/-- Negative circular orientation of an ordered triple `(p₁, p₂, p₃)` on `ℙ ℝ (Fin 2 → ℝ)`,
meaning `Projectivization.tripleOrient p₁ p₂ p₃ = -1`. -/
def IsNegativelyOriented (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  Projectivization.tripleOrient p₁ p₂ p₃ = -1

theorem isNegativelyOriented_def (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsNegativelyOriented p₁ p₂ p₃ = (Projectivization.tripleOrient p₁ p₂ p₃ = -1) := rfl

@[simp, grind =] theorem isNegativelyOriented_iff (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsNegativelyOriented p₁ p₂ p₃ ↔ Projectivization.tripleOrient p₁ p₂ p₃ = -1 := Iff.rfl

/-- Any positively oriented triple consists of pairwise distinct points. -/
theorem isPositivelyOriented_ne {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h : IsPositivelyOriented p₁ p₂ p₃) : p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₃ ≠ p₁ :=
  Projectivization.tripleOrient_eq_one_or_neg_one_iff.mp (Or.inl h)

/-- Any negatively oriented triple consists of pairwise distinct points. -/
theorem isNegativelyOriented_ne {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h : IsNegativelyOriented p₁ p₂ p₃) : p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₃ ≠ p₁ :=
  Projectivization.tripleOrient_eq_one_or_neg_one_iff.mp (Or.inr h)

/-- For pairwise distinct points `p₁, p₂, p₃` on `ℙ ℝ (Fin 2 → ℝ)`, negative orientation is the
negation of positive orientation. -/
theorem isNegativelyOriented_iff_not_isPositivelyOriented {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₃₁ : p₃ ≠ p₁) :
    IsNegativelyOriented p₁ p₂ p₃ ↔ ¬ IsPositivelyOriented p₁ p₂ p₃ := by
  have h1 := Projectivization.tripleOrient_eq_one_or_neg_one_iff.mpr ⟨h₁₂, h₂₃, h₃₁⟩
  rw [isNegativelyOriented_iff, isPositivelyOriented_iff]
  rcases h1 with h | h <;> simp [h]

/-- Cyclic permutation preserves positive orientation. -/
theorem isPositivelyOriented_cyclic {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)} :
    IsPositivelyOriented p₂ p₃ p₁ ↔ IsPositivelyOriented p₁ p₂ p₃ := by
  simp only [isPositivelyOriented_iff, Projectivization.tripleOrient_cyclic]

/-- Cyclic permutation preserves negative orientation. -/
theorem isNegativelyOriented_cyclic {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)} :
    IsNegativelyOriented p₂ p₃ p₁ ↔ IsNegativelyOriented p₁ p₂ p₃ := by
  simp only [isNegativelyOriented_iff, Projectivization.tripleOrient_cyclic]

/-- Transposing the last two entries swaps positive and negative orientations. -/
theorem isPositivelyOriented_swap_12_iff {p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)} :
    IsPositivelyOriented p₁ p₃ p₂ ↔ IsNegativelyOriented p₁ p₂ p₃ := by
  rw [isPositivelyOriented_iff, isNegativelyOriented_iff, Projectivization.tripleOrient_swap_12]
  exact neg_eq_iff_eq_neg

/-- Affine polynomial characterization of positive orientation on `Projectivization.ofReal`:
`(ofReal x₁, ofReal x₂, ofReal x₃)` is positively oriented iff
`(x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) > 0`. -/
theorem isPositivelyOriented_ofReal_iff (x₁ x₂ x₃ : ℝ) :
    IsPositivelyOriented (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) ↔ 0 < (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) := by
  rw [isPositivelyOriented_iff, Projectivization.ofReal_def, Projectivization.ofReal_def,
    Projectivization.ofReal_def, Projectivization.tripleOrient_mk, sign_eq_one_iff]
  simp only [Projectivization.detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    one_mul]

/-- Positive orientation of `(ofReal x₁, ofReal x₂, infty)` is equivalent to `x₁ < x₂`. -/
theorem isPositivelyOriented_ofReal_ofReal_infty_iff (x₁ x₂ : ℝ) :
    IsPositivelyOriented (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      Projectivization.infty ↔ x₁ < x₂ := by
  rw [isPositivelyOriented_iff, Projectivization.ofReal_def, Projectivization.ofReal_def,
    Projectivization.infty_def, Projectivization.tripleOrient_mk, sign_eq_one_iff]
  simp only [Projectivization.detFinTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    zero_sub, mul_one, one_mul]
  constructor <;> intro h <;> linarith

/-- `(ofReal 0, ofReal 1, infty)` is positively oriented. -/
theorem isPositivelyOriented_zero_one_infty :
    IsPositivelyOriented (Projectivization.ofReal 0) (Projectivization.ofReal 1)
      Projectivization.infty :=
  Projectivization.tripleOrient_zero_one_infty

/-- Linear strict order on `ℙ ℝ (Fin 2 → ℝ)` extending `<` on `ℝ` with `Projectivization.infty` as
strict greatest element. -/
def projLt (p q : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  (∃ x y : ℝ, p = Projectivization.ofReal x ∧ q = Projectivization.ofReal y ∧ x < y) ∨
    (∃ x : ℝ, p = Projectivization.ofReal x ∧ q = Projectivization.infty)

theorem projLt_def (p q : ℙ ℝ (Fin 2 → ℝ)) :
    projLt p q =
      ((∃ x y : ℝ, p = Projectivization.ofReal x ∧ q = Projectivization.ofReal y ∧ x < y) ∨
        (∃ x : ℝ, p = Projectivization.ofReal x ∧ q = Projectivization.infty)) := rfl

@[simp, grind =] theorem projLt_ofReal_iff (x y : ℝ) :
    projLt (Projectivization.ofReal x) (Projectivization.ofReal y) ↔ x < y := by
  rw [projLt_def]
  constructor
  · rintro (⟨x', y', hx, hy, hxy⟩ | ⟨x', _, hinf⟩)
    · rw [Projectivization.ofReal_inj] at hx hy; subst hx; subst hy; exact hxy
    · exact absurd hinf (Projectivization.ofReal_ne_infty y)
  · intro hxy; exact Or.inl ⟨x, y, rfl, rfl, hxy⟩

@[simp] theorem projLt_ofReal_infty (x : ℝ) :
    projLt (Projectivization.ofReal x) Projectivization.infty :=
  Or.inr ⟨x, rfl, rfl⟩

@[simp] theorem not_projLt_infty (q : ℙ ℝ (Fin 2 → ℝ)) : ¬ projLt Projectivization.infty q := by
  rintro (⟨x, y, hinf, _⟩ | ⟨x, hinf, _⟩) <;> exact Projectivization.infty_ne_ofReal x hinf

/-- Irreflexivity of `projLt`. -/
theorem projLt_irrefl (p : ℙ ℝ (Fin 2 → ℝ)) : ¬ projLt p p := by
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
  · exact not_projLt_infty _
  · rw [projLt_ofReal_iff]; exact lt_irrefl x

/-- Asymmetry of `projLt`. -/
theorem projLt_asymm {p q : ℙ ℝ (Fin 2 → ℝ)} (hpq : projLt p q) : ¬ projLt q p := by
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
  · exact absurd hpq (not_projLt_infty q)
  · rcases Projectivization.eq_infty_or_exists_ofReal q with rfl | ⟨y, rfl⟩
    · exact not_projLt_infty _
    · rw [projLt_ofReal_iff] at hpq ⊢; exact lt_asymm hpq

/-- Transitivity of `projLt`. -/
theorem projLt_trans {p q r : ℙ ℝ (Fin 2 → ℝ)} (hpq : projLt p q) (hqr : projLt q r) :
    projLt p r := by
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩
  · exact absurd hpq (not_projLt_infty q)
  · rcases Projectivization.eq_infty_or_exists_ofReal q with rfl | ⟨y, rfl⟩
    · exact absurd hqr (not_projLt_infty r)
    · rcases Projectivization.eq_infty_or_exists_ofReal r with rfl | ⟨z, rfl⟩
      · exact projLt_ofReal_infty x
      · rw [projLt_ofReal_iff] at hpq hqr ⊢; exact lt_trans hpq hqr

/-- Trichotomy for `projLt`. -/
theorem projLt_trichotomy (p q : ℙ ℝ (Fin 2 → ℝ)) :
    projLt p q ∨ p = q ∨ projLt q p := by
  rcases Projectivization.eq_infty_or_exists_ofReal p with rfl | ⟨x, rfl⟩ <;>
    rcases Projectivization.eq_infty_or_exists_ofReal q with rfl | ⟨y, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (projLt_ofReal_infty y))
  · exact Or.inl (projLt_ofReal_infty x)
  · rcases lt_trichotomy x y with h | rfl | h
    · exact Or.inl ((projLt_ofReal_iff x y).mpr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((projLt_ofReal_iff y x).mpr h))

private lemma isPositivelyOriented_ofReal_iff_projLt (x₁ x₂ x₃ : ℝ) :
    IsPositivelyOriented (Projectivization.ofReal x₁) (Projectivization.ofReal x₂)
      (Projectivization.ofReal x₃) ↔
      (x₁ < x₂ ∧ x₂ < x₃) ∨ (x₂ < x₃ ∧ x₃ < x₁) ∨ (x₃ < x₁ ∧ x₁ < x₂) := by
  rw [isPositivelyOriented_ofReal_iff]
  rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
  · rcases lt_trichotomy x₂ x₃ with h23 | rfl | h32
    · have h13 := lt_trans h12 h23
      have hpos : 0 < (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) :=
        mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr h12) (sub_neg.mpr h23)) (sub_pos.mpr h13)
      exact ⟨fun _ ↦ Or.inl ⟨h12, h23⟩, fun _ ↦ hpos⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · rcases lt_trichotomy x₃ x₁ with h31 | rfl | h13
      · have hpos : 0 < (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) :=
          mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr h12) (sub_pos.mpr h32))
            (sub_neg.mpr h31)
        exact ⟨fun _ ↦ Or.inr (Or.inr ⟨h31, h12⟩), fun _ ↦ hpos⟩
      · exact ⟨fun h ↦ by simp at h, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
      · have hneg : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h12) (sub_pos.mpr h32))
            (sub_pos.mpr h13)
        exact ⟨fun h ↦ by linarith, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  · exact ⟨fun h ↦ by simp at h, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
  · rcases lt_trichotomy x₂ x₃ with h23 | rfl | h32
    · rcases lt_trichotomy x₃ x₁ with h31 | rfl | h13
      · have hpos : 0 < (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h21) (sub_neg.mpr h23))
            (sub_neg.mpr h31)
        exact ⟨fun _ ↦ Or.inr (Or.inl ⟨h23, h31⟩), fun _ ↦ hpos⟩
      · exact ⟨fun h ↦ by simp at h, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
      · have hneg : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h21) (sub_neg.mpr h23))
            (sub_pos.mpr h13)
        exact ⟨fun h ↦ by linarith, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩
    · have h31 := lt_trans h32 h21
      have hneg : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h21) (sub_pos.mpr h32)) (sub_neg.mpr h31)
      exact ⟨fun h ↦ by linarith, fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩

/-- Complete three-clause cyclic-order characterization of positive orientation on
`ℙ ℝ (Fin 2 → ℝ)`: `(p₁, p₂, p₃)` is positively oriented iff `p₁ < p₂ < p₃`, or `p₂ < p₃ < p₁`, or
`p₃ < p₁ < p₂` in `projLt`. -/
theorem isPositivelyOriented_iff_projLt (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsPositivelyOriented p₁ p₂ p₃ ↔
      (projLt p₁ p₂ ∧ projLt p₂ p₃) ∨ (projLt p₂ p₃ ∧ projLt p₃ p₁) ∨
        (projLt p₃ p₁ ∧ projLt p₁ p₂) := by
  rcases Projectivization.eq_infty_or_exists_ofReal p₁ with rfl | ⟨x₁, rfl⟩ <;>
    rcases Projectivization.eq_infty_or_exists_ofReal p₂ with rfl | ⟨x₂, rfl⟩ <;>
    rcases Projectivization.eq_infty_or_exists_ofReal p₃ with rfl | ⟨x₃, rfl⟩
  · exact ⟨fun h ↦ absurd (isPositivelyOriented_ne h).1 (by simp), by simp⟩
  · exact ⟨fun h ↦ absurd (isPositivelyOriented_ne h).1 (by simp), by simp⟩
  · exact ⟨fun h ↦ absurd (isPositivelyOriented_ne h).2.2 (by simp), by simp⟩
  · rw [← isPositivelyOriented_cyclic, isPositivelyOriented_ofReal_ofReal_infty_iff]; simp
  · exact ⟨fun h ↦ absurd (isPositivelyOriented_ne h).2.1 (by simp), by simp⟩
  · rw [isPositivelyOriented_cyclic, isPositivelyOriented_ofReal_ofReal_infty_iff]; simp
  · rw [isPositivelyOriented_ofReal_ofReal_infty_iff]; simp
  · simp only [projLt_ofReal_iff]; exact isPositivelyOriented_ofReal_iff_projLt x₁ x₂ x₃

/-- Counterexample showing that the two-clause condition `(p₁ < p₂ ∧ p₂ < p₃) ∨ (p₃ < p₁ ∧ p₁ < p₂)`
fails on `(ofReal 3, ofReal 1, ofReal 2)`, which is positively oriented. -/
theorem two_clause_order_counterexample :
    IsPositivelyOriented (Projectivization.ofReal 3) (Projectivization.ofReal 1)
      (Projectivization.ofReal 2) ∧
      ¬ ((projLt (Projectivization.ofReal 3) (Projectivization.ofReal 1) ∧
          projLt (Projectivization.ofReal 1) (Projectivization.ofReal 2)) ∨
        (projLt (Projectivization.ofReal 2) (Projectivization.ofReal 3) ∧
          projLt (Projectivization.ofReal 3) (Projectivization.ofReal 1))) := by
  constructor
  · rw [isPositivelyOriented_ofReal_iff]; norm_num
  · simp only [projLt_ofReal_iff]; norm_num

/-- Counterexample showing that the two-clause order condition is not `SL(2, ℝ)`-invariant:
the Möbius inversion `x ↦ -1/x` sends `(0, 1, 2)` (which satisfies `0 < 1 < 2`) to
`(∞, -1, -1/2)`, which violates both two-clause disjuncts. -/
theorem two_clause_order_not_sl2_invariant :
    ∃ (g : SL(2, ℝ)) (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)),
      ((projLt p₁ p₂ ∧ projLt p₂ p₃) ∨ (projLt p₃ p₁ ∧ projLt p₁ p₂)) ∧
      ¬ ((projLt (g • p₁) (g • p₂) ∧ projLt (g • p₂) (g • p₃)) ∨
        (projLt (g • p₃) (g • p₁) ∧ projLt (g • p₁) (g • p₂))) := by
  let g : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by norm_num [Matrix.det_fin_two]⟩
  refine ⟨g, Projectivization.ofReal 0, Projectivization.ofReal 1, Projectivization.ofReal 2,
    ?_, ?_⟩
  · left; simp
  · have hg0 : g • Projectivization.ofReal 0 = Projectivization.infty :=
      sl2_smul_ofReal_of_eq_zero g (by simp [g])
    have hg1 : g • Projectivization.ofReal 1 = Projectivization.ofReal (-1) := by
      rw [sl2_smul_ofReal_of_ne_zero g (by simp [g])]; simp [g]
    have hg2 : g • Projectivization.ofReal 2 = Projectivization.ofReal (-(2⁻¹ : ℝ)) := by
      rw [sl2_smul_ofReal_of_ne_zero g (by simp [g])]
      congr 1; simp [g]; norm_num
    rw [hg0, hg1, hg2]
    simp

/-- Sharp Möbius resolvent difference identity:
`(a x + b)/(c x + d) - (a y + b)/(c y + d) = (x - y)(a d - b c) / ((c x + d)(c y + d))`. -/
theorem moebius_sub_moebius {a b c d x y : ℝ} (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) =
      (x - y) * (a * d - b * c) / ((c * x + d) * (c * y + d)) := by
  rw [div_sub_div _ _ hx hy]; congr 1; ring

/-- Counterexample showing that replacing `(c * x + d)` by `(c * x + b)` in the resolvent
denominator fails at `a = 1, b = 0, c = 1, d = 1, x = 1, y = 0`. -/
theorem moebius_sub_moebius_typo_counterexample :
    let a : ℝ := 1; let b : ℝ := 0; let c : ℝ := 1; let d : ℝ := 1
    let x : ℝ := 1; let y : ℝ := 0
    c * x + d ≠ 0 ∧ c * y + d ≠ 0 ∧
      (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) ≠
        (x - y) * (a * d - b * c) / ((c * x + b) * (c * y + d)) := by
  norm_num

/-- `SL(2, ℝ)` invariance of positive triple orientation. -/
theorem isPositivelyOriented_sl2_smul (g : SL(2, ℝ)) (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsPositivelyOriented (g • p₁) (g • p₂) (g • p₃) ↔ IsPositivelyOriented p₁ p₂ p₃ := by
  have hs (p : ℙ ℝ (Fin 2 → ℝ)) : g • p = (g : PSL(2, ℝ)) • p :=
    (Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk g p).symm
  rw [isPositivelyOriented_iff, isPositivelyOriented_iff, hs p₁, hs p₂, hs p₃,
    Projectivization.tripleOrient_psl_smul]

/-- `SL(2, ℝ)` invariance of negative triple orientation. -/
theorem isNegativelyOriented_sl2_smul (g : SL(2, ℝ)) (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsNegativelyOriented (g • p₁) (g • p₂) (g • p₃) ↔ IsNegativelyOriented p₁ p₂ p₃ := by
  have hs (p : ℙ ℝ (Fin 2 → ℝ)) : g • p = (g : PSL(2, ℝ)) • p :=
    (Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk g p).symm
  rw [isNegativelyOriented_iff, isNegativelyOriented_iff, hs p₁, hs p₂, hs p₃,
    Projectivization.tripleOrient_psl_smul]

/-- `PSL(2, ℝ)` invariance of positive triple orientation. -/
theorem isPositivelyOriented_psl_smul (g : PSL(2, ℝ)) (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsPositivelyOriented (g • p₁) (g • p₂) (g • p₃) ↔ IsPositivelyOriented p₁ p₂ p₃ := by
  rw [isPositivelyOriented_iff, isPositivelyOriented_iff, Projectivization.tripleOrient_psl_smul]

/-- `PSL(2, ℝ)` invariance of negative triple orientation. -/
theorem isNegativelyOriented_psl_smul (g : PSL(2, ℝ)) (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsNegativelyOriented (g • p₁) (g • p₂) (g • p₃) ↔ IsNegativelyOriented p₁ p₂ p₃ := by
  rw [isNegativelyOriented_iff, isNegativelyOriented_iff, Projectivization.tripleOrient_psl_smul]

/-- Reflection cycle matrix `C_{0∞} = [[1, 0], [0, -1]]`. -/
def reflZeroInftyMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]

theorem reflZeroInftyMat_def :
    reflZeroInftyMat = Matrix.of ![![1, 0], ![0, -1]] := rfl

@[simp, grind =] theorem reflZeroInftyMat_det : reflZeroInftyMat.det = -1 := by
  rw [reflZeroInftyMat_def, Matrix.det_fin_two]; norm_num

/-- Connection with `homogCycleMat`: `reflZeroInftyMat = 2 • homogCycleMat ![0, 1] ![1, 0]`. -/
theorem reflZeroInftyMat_eq_two_smul_homogCycleMat :
    reflZeroInftyMat = (2 : ℝ) • homogCycleMat ![0, 1] ![1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflZeroInftyMat_def]

/-- Invertible `GL (Fin 2) ℝ` element `reflZeroInftyGL` representing the reflection `x ↦ -x`
associated to `C_{0∞}`. -/
noncomputable def reflZeroInftyGL : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero reflZeroInftyMat
    (by rw [reflZeroInftyMat_det]; norm_num)

theorem reflZeroInftyGL_def :
    reflZeroInftyGL = Matrix.GeneralLinearGroup.mkOfDetNeZero reflZeroInftyMat
      (by rw [reflZeroInftyMat_det]; norm_num) := rfl

@[simp, grind =] theorem coe_reflZeroInftyGL :
    (reflZeroInftyGL : Matrix (Fin 2) (Fin 2) ℝ) = reflZeroInftyMat := rfl

@[grind =] theorem reflZeroInftyGL_det : reflZeroInftyGL.det.val = -1 :=
  reflZeroInftyMat_det

@[simp, grind =] theorem reflZeroInftyGL_mul_self :
    reflZeroInftyGL * reflZeroInftyGL = 1 := by
  apply Units.ext; rw [Units.val_mul, Units.val_one]
  change reflZeroInftyMat * reflZeroInftyMat = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reflZeroInftyMat_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem reflZeroInftyGL_smul_ofReal (x : ℝ) :
    reflZeroInftyGL • Projectivization.ofReal x = Projectivization.ofReal (-x) := by
  rw [gl_smul_ofReal_of_ne_zero reflZeroInftyGL (by simp [reflZeroInftyMat_def])]
  simp [reflZeroInftyMat_def, div_neg_eq_neg_div]

@[simp, grind =] theorem reflZeroInftyGL_smul_infty :
    reflZeroInftyGL • Projectivization.infty = Projectivization.infty :=
  gl_smul_infty_of_eq_zero reflZeroInftyGL (by simp [reflZeroInftyMat_def])

@[simp, grind =] theorem reflZeroInftyGL_smul_smul (p : ℙ ℝ (Fin 2 → ℝ)) :
    reflZeroInftyGL • (reflZeroInftyGL • p) = p := by
  rw [← mul_smul, reflZeroInftyGL_mul_self, one_smul]

/-- Acting by `reflZeroInftyGL` negates `Projectivization.tripleOrient`. -/
theorem tripleOrient_reflZeroInftyGL_smul (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    Projectivization.tripleOrient (reflZeroInftyGL • p₁) (reflZeroInftyGL • p₂)
      (reflZeroInftyGL • p₃) = -Projectivization.tripleOrient p₁ p₂ p₃ := by
  rw [Projectivization.tripleOrient_gl_smul, reflZeroInftyGL_det]
  simp

/-- `reflZeroInftyGL` swaps positive and negative orientations on `ℙ ℝ (Fin 2 → ℝ)`. -/
theorem isPositivelyOriented_reflZeroInftyGL_smul_iff (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsPositivelyOriented (reflZeroInftyGL • p₁) (reflZeroInftyGL • p₂)
      (reflZeroInftyGL • p₃) ↔ IsNegativelyOriented p₁ p₂ p₃ := by
  rw [isPositivelyOriented_iff, isNegativelyOriented_iff, tripleOrient_reflZeroInftyGL_smul]
  exact neg_eq_iff_eq_neg

/-- `reflZeroInftyGL` sends negatively oriented triples to positively oriented ones. -/
theorem isNegativelyOriented_reflZeroInftyGL_smul_iff (p₁ p₂ p₃ : ℙ ℝ (Fin 2 → ℝ)) :
    IsNegativelyOriented (reflZeroInftyGL • p₁) (reflZeroInftyGL • p₂)
      (reflZeroInftyGL • p₃) ↔ IsPositivelyOriented p₁ p₂ p₃ := by
  rw [isNegativelyOriented_iff, isPositivelyOriented_iff, tripleOrient_reflZeroInftyGL_smul]
  exact neg_inj

/-! ### 2. Conjugacy, Subgroup Characterizations, and One-Parameter Classification -/

/-- Matrix entries of `matA t`. -/
theorem coe_matA (t : ℝ) :
    (matA t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![Real.exp (-t), 0], ![0, Real.exp t]] :=
  rfl

/-- Matrix entries of `matN t`. -/
theorem coe_matN (t : ℝ) :
    (matN t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, t], ![0, 1]] := rfl

/-- Characterization `matK t = Matrix.SpecialLinearGroup.rotation (-t)`. -/
theorem matK_eq_rotation (t : ℝ) :
    matK t = Matrix.SpecialLinearGroup.rotation (-t) := rfl

/-- Matrix entries of `matK t`. -/
theorem coe_matK (t : ℝ) :
    (matK t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]] := by
  rw [matK_eq_rotation, Matrix.SpecialLinearGroup.coe_rotation]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix entries of `matAPrime t`. -/
theorem coe_matAPrime (t : ℝ) :
    (matAPrime t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]] := rfl

/-- Matrix entries of `matNPrime t`. -/
theorem coe_matNPrime (t : ℝ) :
    (matNPrime t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![t, 1]] := rfl

@[simp, grind =] theorem homA_apply (t : ℝ) : homA (Multiplicative.ofAdd t) = matA t := rfl
@[simp, grind =] theorem homN_apply (t : ℝ) : homN (Multiplicative.ofAdd t) = matN t := rfl
@[simp, grind =] theorem homK_apply (t : ℝ) : homK (Multiplicative.ofAdd t) = matK t := rfl
@[simp, grind =] theorem homAPrime_apply (t : ℝ) :
    homAPrime (Multiplicative.ofAdd t) = matAPrime t := rfl
@[simp, grind =] theorem homNPrime_apply (t : ℝ) :
    homNPrime (Multiplicative.ofAdd t) = matNPrime t := rfl

theorem mem_subgroupA_iff {g : SL(2, ℝ)} : g ∈ subgroupA ↔ ∃ t : ℝ, matA t = g := by
  change (∃ x : Multiplicative ℝ, homA x = g) ↔ _
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

theorem mem_subgroupN_iff {g : SL(2, ℝ)} : g ∈ subgroupN ↔ ∃ t : ℝ, matN t = g := by
  change (∃ x : Multiplicative ℝ, homN x = g) ↔ _
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

theorem mem_subgroupK_iff {g : SL(2, ℝ)} : g ∈ subgroupK ↔ ∃ t : ℝ, matK t = g := by
  change (∃ x : Multiplicative ℝ, homK x = g) ↔ _
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

theorem mem_subgroupAPrime_iff {g : SL(2, ℝ)} : g ∈ subgroupAPrime ↔ ∃ t : ℝ, matAPrime t = g := by
  change (∃ x : Multiplicative ℝ, homAPrime x = g) ↔ _
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

theorem mem_subgroupNPrime_iff {g : SL(2, ℝ)} : g ∈ subgroupNPrime ↔ ∃ t : ℝ, matNPrime t = g := by
  change (∃ x : Multiplicative ℝ, homNPrime x = g) ↔ _
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩,
    fun ⟨t, ht⟩ ↦ ⟨Multiplicative.ofAdd t, ht⟩⟩

theorem mem_subgroupHFull_iff {τ : ℝ} {g : SL(2, ℝ)} :
    g ∈ subgroupHFull τ ↔ g 0 0 = g 1 1 ∧ g 0 1 = τ * g 1 0 := Iff.rfl

@[simp, grind =] theorem matA_smul_ofReal (t x : ℝ) :
    matA t • Projectivization.ofReal x = Projectivization.ofReal (Real.exp (-2 * t) * x) := by
  rw [sl2_smul_ofReal_of_ne_zero (matA t) (by rw [coe_matA]; simp [Real.exp_ne_zero])]
  rw [coe_matA]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    add_zero, zero_add, Projectivization.ofReal_inj]
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.exp (-t)) x, mul_assoc, ← Real.exp_add,
    mul_comm x _]
  congr 2; ring

@[simp, grind =] theorem matA_smul_infty (t : ℝ) :
    matA t • Projectivization.infty = Projectivization.infty :=
  sl2_smul_infty_of_eq_zero (matA t) (by rw [coe_matA]; simp)

@[simp, grind =] theorem matN_smul_ofReal (t x : ℝ) :
    matN t • Projectivization.ofReal x = Projectivization.ofReal (x + t) := by
  rw [sl2_smul_ofReal_of_ne_zero (matN t) (by rw [coe_matN]; norm_num)]
  rw [coe_matN]; simp [add_comm]

@[simp, grind =] theorem matN_smul_infty (t : ℝ) :
    matN t • Projectivization.infty = Projectivization.infty :=
  sl2_smul_infty_of_eq_zero (matN t) (by rw [coe_matN]; simp)

theorem matK_smul_ofReal_of_ne_zero {t x : ℝ} (h : Real.sin t * x + Real.cos t ≠ 0) :
    matK t • Projectivization.ofReal x =
      Projectivization.ofReal ((Real.cos t * x - Real.sin t) / (Real.sin t * x + Real.cos t)) := by
  rw [sl2_smul_ofReal_of_ne_zero (matK t) (by simpa [coe_matK] using h)]
  rw [coe_matK]; simp [sub_eq_add_neg]

theorem matK_smul_ofReal_of_eq_zero {t x : ℝ} (h : Real.sin t * x + Real.cos t = 0) :
    matK t • Projectivization.ofReal x = Projectivization.infty :=
  sl2_smul_ofReal_of_eq_zero (matK t) (by simpa [coe_matK] using h)

theorem matK_smul_infty_of_ne_zero {t : ℝ} (h : Real.sin t ≠ 0) :
    matK t • Projectivization.infty = Projectivization.ofReal (Real.cos t / Real.sin t) := by
  rw [sl2_smul_infty_of_ne_zero (matK t) (by simpa [coe_matK] using h)]; simp [coe_matK]

theorem matK_smul_infty_of_eq_zero {t : ℝ} (h : Real.sin t = 0) :
    matK t • Projectivization.infty = Projectivization.infty :=
  sl2_smul_infty_of_eq_zero (matK t) (by simpa [coe_matK] using h)

/-- Explicit conjugation in `SL(2, ℝ)` sending `matA t` to `matAPrime t`. -/
theorem exists_conj_subgroupA_eq_subgroupAPrime :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g).toMonoidHom subgroupA = subgroupAPrime := by
  have h2 : (0 : ℝ) < 2 := by positivity
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s * s = 2⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt h2.le]
  let g : SL(2, ℝ) := ⟨Matrix.of ![![s, s], ![-s, s]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination 2 * hs2⟩
  refine ⟨g, ?_⟩
  have hconj (t : ℝ) : g * matA t * g⁻¹ = matAPrime t := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matA, coe_matAPrime]
    have hc : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
    have hsh : Real.sinh t = (Real.exp t - Real.exp (-t)) / 2 := Real.sinh_eq t
    fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_two, hc, hsh]
    · linear_combination (Real.exp (-t) + Real.exp t) * hs2
    · linear_combination (Real.exp t - Real.exp (-t)) * hs2
    · linear_combination (Real.exp t - Real.exp (-t)) * hs2
    · linear_combination (Real.exp (-t) + Real.exp t) * hs2
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨t, rfl⟩ := mem_subgroupA_iff.mp ha
    exact mem_subgroupAPrime_iff.mpr ⟨t, (hconj t).symm⟩
  · intro hx
    obtain ⟨t, rfl⟩ := mem_subgroupAPrime_iff.mp hx
    exact ⟨matA t, mem_subgroupA_iff.mpr ⟨t, rfl⟩, hconj t⟩

/-- Explicit conjugation in `SL(2, ℝ)` sending `subgroupN` onto `subgroupNPrime`. -/
theorem exists_conj_subgroupN_eq_subgroupNPrime :
    ∃ g : SL(2, ℝ), Subgroup.map (MulAut.conj g).toMonoidHom subgroupN = subgroupNPrime := by
  let g : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by norm_num [Matrix.det_fin_two]⟩
  refine ⟨g, ?_⟩
  have hconj (t : ℝ) : g * matN t * g⁻¹ = matNPrime (-t) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_matN, coe_matNPrime]
    fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Fin.sum_univ_two]
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨t, rfl⟩ := mem_subgroupN_iff.mp hn
    exact mem_subgroupNPrime_iff.mpr ⟨-t, (hconj t).symm⟩
  · intro hx
    obtain ⟨t, rfl⟩ := mem_subgroupNPrime_iff.mp hx
    refine ⟨matN (-t), mem_subgroupN_iff.mpr ⟨-t, rfl⟩, ?_⟩
    simpa [neg_neg] using hconj (-t)

/-- `subgroupK` equals `Matrix.SpecialLinearGroup.so2Subgroup`. -/
theorem subgroupK_eq_so2Subgroup :
    subgroupK = Matrix.SpecialLinearGroup.so2Subgroup := by
  ext g; rw [mem_subgroupK_iff]; constructor
  · rintro ⟨t, rfl⟩
    rw [matK_eq_rotation]
    exact Matrix.SpecialLinearGroup.rotation_mem_so2Subgroup (-t)
  · intro hg
    obtain ⟨θ, hθ⟩ := Matrix.SpecialLinearGroup.exists_rotation_eq_of_mem_so2Subgroup hg
    exact ⟨-θ, by rw [matK_eq_rotation, neg_neg, hθ]⟩

/-- `subgroupK` equals `subgroupHFull (-1)`. -/
theorem subgroupK_eq_subgroupHFull_neg_one :
    subgroupK = subgroupHFull (-1) := by
  rw [subgroupK_eq_so2Subgroup]
  ext g; rw [Matrix.SpecialLinearGroup.mem_so2Subgroup_iff, mem_subgroupHFull_iff,
    TauCeti.mem_unitarySubgroup_GL_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  constructor
  · intro hU
    have h00 := congrFun (congrFun hU 0) 0
    have h11 := congrFun (congrFun hU 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq] at h00 h11
    have hsum : (g 0 0 - g 1 1) ^ 2 + (g 0 1 + g 1 0) ^ 2 = 0 := by
      linear_combination h00 + h11 - 2 * hdet
    have hsq1 : (g 0 0 - g 1 1) ^ 2 = 0 := by nlinarith [sq_nonneg (g 0 1 + g 1 0)]
    have hsq2 : (g 0 1 + g 1 0) ^ 2 = 0 := by nlinarith [sq_nonneg (g 0 0 - g 1 1)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1),
      by linarith [sq_eq_zero_iff.mp hsq2]⟩
  · rintro ⟨hdiag, hoff⟩
    rw [hdiag, hoff] at hdet
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hdiag, hoff]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet

/-- Membership in `subgroupNPrime` characterizes the positive-diagonal component of
`subgroupHFull 0`. -/
theorem mem_subgroupNPrime_iff_mem_subgroupHFull_zero_pos {g : SL(2, ℝ)} :
    g ∈ subgroupNPrime ↔ g ∈ subgroupHFull 0 ∧ 0 < g 0 0 := by
  rw [mem_subgroupNPrime_iff, mem_subgroupHFull_iff]; constructor
  · rintro ⟨t, rfl⟩; simp [coe_matNPrime]
  · rintro ⟨⟨hdiag, hoff⟩, hpos⟩
    have h01 : g 0 1 = 0 := by simpa using hoff
    have hdet : g 0 0 ^ 2 = 1 := by
      have h := g.2; rw [Matrix.det_fin_two, ← hdiag, h01] at h; linear_combination h
    have h00 : g 0 0 = 1 := (sq_eq_one_iff.mp hdet).resolve_right (by linarith)
    refine ⟨g 1 0, Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [coe_matNPrime, h00, ← hdiag, h01]

/-- Carrier set equality `(subgroupNPrime : Set SL(2, ℝ)) = {g | g ∈ subgroupHFull 0 ∧ 0 < g 0 0}`.
-/
theorem subgroupNPrime_coe_eq_subgroupHFull_zero_pos :
    (subgroupNPrime : Set SL(2, ℝ)) = {g : SL(2, ℝ) | g ∈ subgroupHFull 0 ∧ 0 < g 0 0} :=
  Set.ext fun _ ↦ mem_subgroupNPrime_iff_mem_subgroupHFull_zero_pos

/-- Membership in `subgroupAPrime` characterizes the positive-diagonal component of
`subgroupHFull 1`. -/
theorem mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos {g : SL(2, ℝ)} :
    g ∈ subgroupAPrime ↔ g ∈ subgroupHFull 1 ∧ 0 < g 0 0 := by
  rw [mem_subgroupAPrime_iff, mem_subgroupHFull_iff]; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨rfl, by simp [coe_matAPrime]⟩, by simpa [coe_matAPrime] using Real.cosh_pos t⟩
  · rintro ⟨⟨hdiag, hoff⟩, hpos⟩
    have h01 : g 0 1 = g 1 0 := by simpa using hoff
    have hdet : g 0 0 ^ 2 - g 1 0 ^ 2 = 1 := by
      have h := g.2; rw [Matrix.det_fin_two, ← hdiag, h01] at h; linear_combination h
    have hgt : |g 1 0| < g 0 0 := by
      rw [abs_lt]; constructor <;> nlinarith
    have hsum_pos : 0 < g 0 0 + g 1 0 := by linarith [(abs_lt.mp hgt).1]
    have hmul : (g 0 0 + g 1 0) * (g 0 0 - g 1 0) = 1 := by linear_combination hdet
    let t : ℝ := Real.log (g 0 0 + g 1 0)
    have hexp : Real.exp t = g 0 0 + g 1 0 := Real.exp_log hsum_pos
    have hexp_neg : Real.exp (-t) = g 0 0 - g 1 0 := by
      rw [Real.exp_neg, hexp]; exact (eq_inv_of_mul_eq_one_right hmul).symm
    refine ⟨t, Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
    have hch : Real.cosh t = g 0 0 := by rw [Real.cosh_eq, hexp, hexp_neg]; ring
    have hsh : Real.sinh t = g 1 0 := by rw [Real.sinh_eq, hexp, hexp_neg]; ring
    fin_cases i <;> fin_cases j <;> simp [coe_matAPrime, hch, hsh, ← hdiag, h01]

/-- Carrier set equality `(subgroupAPrime : Set SL(2, ℝ)) = {g | g ∈ subgroupHFull 1 ∧ 0 < g 0 0}`.
-/
theorem subgroupAPrime_coe_eq_subgroupHFull_one_pos :
    (subgroupAPrime : Set SL(2, ℝ)) = {g : SL(2, ℝ) | g ∈ subgroupHFull 1 ∧ 0 < g 0 0} :=
  Set.ext fun _ ↦ mem_subgroupAPrime_iff_mem_subgroupHFull_one_pos

/-- Characterization of `subgroupA` as the positive-diagonal matrices in `SL(2, ℝ)`. -/
theorem mem_subgroupA_iff_pos_diag {g : SL(2, ℝ)} :
    g ∈ subgroupA ↔ g 0 1 = 0 ∧ g 1 0 = 0 ∧ 0 < g 0 0 := by
  rw [mem_subgroupA_iff]; constructor
  · rintro ⟨t, rfl⟩; simp [coe_matA, Real.exp_pos]
  · rintro ⟨h01, h10, hpos⟩
    have hdet : g 0 0 * g 1 1 = 1 := by
      have h := g.2; rw [Matrix.det_fin_two, h01, h10] at h; simpa using h
    refine ⟨Real.log (g 1 1), Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
    have h11pos : 0 < g 1 1 := pos_of_mul_pos_right (hdet.symm ▸ zero_lt_one) hpos.le
    have h11 : Real.exp (Real.log (g 1 1)) = g 1 1 := Real.exp_log h11pos
    have h00 : Real.exp (-Real.log (g 1 1)) = g 0 0 := by
      rw [Real.exp_neg, h11]; exact (eq_inv_of_mul_eq_one_left hdet).symm
    fin_cases i <;> fin_cases j <;> simp [coe_matA, h00, h11, h01, h10]

/-- Characterization of `subgroupN` as the upper-unitriangular matrices in `SL(2, ℝ)`. -/
theorem mem_subgroupN_iff_upper_unitriangular {g : SL(2, ℝ)} :
    g ∈ subgroupN ↔ g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1 := by
  rw [mem_subgroupN_iff]; constructor
  · rintro ⟨t, rfl⟩; simp [coe_matN]
  · rintro ⟨h00, h10, h11⟩
    refine ⟨g 0 1, Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [coe_matN, h00, h10, h11]

/-- Every trace-zero `2 × 2` matrix satisfies `X * X = (-X.det) • 1`. -/
theorem sq_eq_neg_det_smul_one_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) :
    X * X = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at hX; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h11] <;> ring

private lemma linear_one_add_mul {X : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hsq : X * X = δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (a b c d : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X) *
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + d • X) =
      (a * c + b * d * δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (a * d + b * c) • X := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq, smul_smul]
  module

private lemma det_exp_smul_eq_one_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = 1 :=
  Matrix.det_exp_eq_one_of_mem_sl (t • X) (by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_smul, hX, smul_zero])

private lemma exp_smul_add_of_commute_matrix {X : Matrix (Fin 2) (Fin 2) ℝ} (s t : ℝ) :
    NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)

section MatrixExponentialHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace
open scoped Matrix.Norms.Operator
open scoped Manifold

private lemma continuous_exp_smul_matrix_aux (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • X)) :=
  (TauCeti.contDiff_exp_smul X).continuous

private lemma eq_of_forall_exp_smul_eq_matrix {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) : X = Y :=
  TauCeti.eq_of_forall_exp_smul_eq h

private lemma exp_smul_eq_of_linear_comb {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {a b : ℝ → ℝ} (ha0 : a 0 = 1) (hb0 : b 0 = 0)
    (ha_deriv : HasDerivAt a 0 0) (hb_deriv : HasDerivAt b 1 0)
    (ha_cont : Continuous a) (hb_cont : Continuous b) {X : R}
    (hmul : ∀ s u : ℝ,
      a (s + u) • (1 : R) + b (s + u) • X =
        (a s • (1 : R) + b s • X) * (a u • (1 : R) + b u • X))
    (t : ℝ) :
    NormedSpace.exp (t • X) = a t • (1 : R) + b t • X := by
  let f : ℝ → R := fun s ↦ a s • (1 : R) + b s • X
  have hf0 : f 0 = 1 := by simp [f, ha0, hb0]
  have hcont : Continuous f :=
    (ha_cont.smul continuous_const).add (hb_cont.smul continuous_const)
  have hderiv : HasDerivAt f X 0 := by
    have h := (ha_deriv.smul_const (1 : R)).fun_add (hb_deriv.smul_const X)
    rwa [zero_smul, one_smul, zero_add] at h
  let fu : ℝ → Rˣ := fun s ↦
    ⟨f s, f (-s), by rw [← hmul, add_neg_cancel]; exact hf0,
      by rw [← hmul, neg_add_cancel]; exact hf0⟩
  let φ : ContinuousMonoidHom (Multiplicative ℝ) Rˣ :=
    { toFun := fun s ↦ fu (Multiplicative.toAdd s)
      map_one' := Units.ext (by simpa [fu] using hf0)
      map_mul' := fun s₁ s₂ ↦ Units.ext (by
        simp only [fu, Units.val_mul, toAdd_mul]
        exact hmul _ _)
      continuous_toFun := Units.continuous_iff.mpr
        ⟨hcont.comp continuous_toAdd, hcont.comp continuous_toAdd.neg⟩ }
  have hφeq : φ = TauCeti.expUnitHom X :=
    TauCeti.continuousMonoidHom_eq_expUnitHom_of_hasDerivAt φ X (by
      simpa [φ, fu] using hderiv)
  have ht := congrArg Units.val (DFunLike.congr_fun hφeq (Multiplicative.ofAdd t))
  simpa [φ, fu, TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] using ht.symm

private lemma exp_smul_of_trace_eq_zero_of_det_neg_aux {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det < 0) (t : ℝ) :
    NormedSpace.exp (t • X) =
      Real.cosh (Real.sqrt (-X.det) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sinh (Real.sqrt (-X.det) * t) / Real.sqrt (-X.det)) • X := by
  let r : ℝ := Real.sqrt (-X.det)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hdet)
  have hr2 : r * r = -X.det := Real.mul_self_sqrt (neg_pos.mpr hdet).le
  have hsq : X * X = (r * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hr2]; exact sq_eq_neg_det_smul_one_of_trace_eq_zero hX
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.cosh (r * s)) 0 0 := by
    have h := (Real.hasDerivAt_cosh (r * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul r)
    rw [mul_zero, Real.sinh_zero, zero_mul] at h
    exact h
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sinh (r * s) / r) 1 0 := by
    have h := ((Real.hasDerivAt_sinh (r * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul r)).div_const r
    rw [mul_zero, Real.cosh_zero, one_mul, mul_one, div_self hr_pos.ne'] at h
    exact h
  refine exp_smul_eq_of_linear_comb (R := Matrix (Fin 2) (Fin 2) ℝ)
    (by simp) (by simp) hd1 hd2 (by fun_prop) (by fun_prop) (fun s u ↦ ?_) t
  rw [linear_one_add_mul hsq, mul_add, Real.cosh_add, Real.sinh_add]
  have hterm1 : Real.cosh (r * s) * Real.cosh (r * u) +
      Real.sinh (r * s) / r * (Real.sinh (r * u) / r) * (r * r) =
      Real.cosh (r * s) * Real.cosh (r * u) + Real.sinh (r * s) * Real.sinh (r * u) := by
    field_simp [hr_pos.ne']
  have hterm2 : Real.cosh (r * s) * (Real.sinh (r * u) / r) +
      Real.sinh (r * s) / r * Real.cosh (r * u) =
      (Real.sinh (r * s) * Real.cosh (r * u) + Real.cosh (r * s) * Real.sinh (r * u)) / r := by
    field_simp [hr_pos.ne']; ring
  rw [hterm1, hterm2]

private lemma exp_smul_of_trace_eq_zero_of_det_eq_zero_aux {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det = 0) (t : ℝ) :
    NormedSpace.exp (t • X) = (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • X := by
  have hsq : X * X = (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sq_eq_neg_det_smul_one_of_trace_eq_zero hX, hdet, neg_zero]
  have h := exp_smul_eq_of_linear_comb (R := Matrix (Fin 2) (Fin 2) ℝ)
    (a := fun _ ↦ 1) (b := fun s ↦ s) rfl rfl (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (hasDerivAt_id (0 : ℝ)) continuous_const continuous_id (X := X) (fun s u ↦ by
      rw [linear_one_add_mul hsq]
      simp only [one_mul, mul_zero, add_zero, mul_one, add_comm s u]) t
  simpa only [one_smul] using h

private lemma exp_smul_of_trace_eq_zero_of_det_pos_aux {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : 0 < X.det) (t : ℝ) :
    NormedSpace.exp (t • X) =
      Real.cos (Real.sqrt X.det * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sin (Real.sqrt X.det * t) / Real.sqrt X.det) • X := by
  let r : ℝ := Real.sqrt X.det
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdet
  have hr2 : r * r = X.det := Real.mul_self_sqrt hdet.le
  have hsq : X * X = (-(r * r)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hr2]; exact sq_eq_neg_det_smul_one_of_trace_eq_zero hX
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.cos (r * s)) 0 0 := by
    have h := (Real.hasDerivAt_cos (r * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul r)
    rw [mul_zero, Real.sin_zero, neg_zero, zero_mul] at h
    exact h
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (r * s) / r) 1 0 := by
    have h := ((Real.hasDerivAt_sin (r * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul r)).div_const r
    rw [mul_zero, Real.cos_zero, one_mul, mul_one, div_self hr_pos.ne'] at h
    exact h
  refine exp_smul_eq_of_linear_comb (R := Matrix (Fin 2) (Fin 2) ℝ)
    (by simp) (by simp) hd1 hd2 (by fun_prop) (by fun_prop) (fun s u ↦ ?_) t
  rw [linear_one_add_mul hsq, mul_add, Real.cos_add, Real.sin_add]
  have hterm1 : Real.cos (r * s) * Real.cos (r * u) +
      Real.sin (r * s) / r * (Real.sin (r * u) / r) * -(r * r) =
      Real.cos (r * s) * Real.cos (r * u) - Real.sin (r * s) * Real.sin (r * u) := by
    field_simp [hr_pos.ne']; ring
  have hterm2 : Real.cos (r * s) * (Real.sin (r * u) / r) +
      Real.sin (r * s) / r * Real.cos (r * u) =
      (Real.sin (r * s) * Real.cos (r * u) + Real.cos (r * s) * Real.sin (r * u)) / r := by
    field_simp [hr_pos.ne']; ring
  rw [hterm1, hterm2, sub_eq_add_neg]

private lemma exists_generator_matrix_of_continuousMonoidHom
    (φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ, ∀ t : ℝ,
      ((φ (Multiplicative.ofAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        NormedSpace.exp (t • X) := by
  let toGLCont : ContinuousMonoidHom SL(2, ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { toMonoidHom := Matrix.SpecialLinearGroup.toGL
      continuous_toFun := Matrix.SpecialLinearGroup.continuous_toGL }
  let ψ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    toGLCont.comp φ
  obtain ⟨v, hv, -⟩ := existsUnique_eq_mulInvariantOneParameterSubgroup
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) ψ
  let X : Matrix (Fin 2) (Fin 2) ℝ := v
  have hψ : ψ = TauCeti.expUnitHom X :=
    hv.trans (mulInvariantOneParameterSubgroup_eq_expUnitHom X)
  refine ⟨X, fun t ↦ ?_⟩
  have ht := congrArg Units.val (DFunLike.congr_fun hψ (Multiplicative.ofAdd t))
  change ((Matrix.SpecialLinearGroup.toGL (φ (Multiplicative.ofAdd t)) :
    (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (TauCeti.expUnitHom X (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) at ht
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, TauCeti.expUnitHom_apply,
    TauCeti.expUnit_coe] at ht
  exact ht

end MatrixExponentialHelpers

/-- Exponential element `exp (t • X)` in `SL(2, ℝ)` for a trace-zero `2 × 2` real matrix `X`. -/
noncomputable def sl2Exp (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0) (t : ℝ) : SL(2, ℝ) :=
  ⟨NormedSpace.exp (t • X), by exact det_exp_smul_eq_one_of_trace_eq_zero hX t⟩

@[simp, grind =] theorem coe_sl2Exp (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0) (t : ℝ) :
    ((sl2Exp X hX t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (t • X) := rfl

/-- Continuous one-parameter subgroup `Multiplicative ℝ →ₜ* SL(2, ℝ)` generated by a trace-zero
`2 × 2` real matrix `X` via `t ↦ exp (t • X)`. -/
noncomputable def sl2ExpHom (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0) :
    ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ) where
  toFun t := sl2Exp X hX (Multiplicative.toAdd t)
  map_one' := by exact Subtype.ext (by simp [sl2Exp])
  map_mul' s t := by
    apply Subtype.ext
    change ((sl2Exp X hX (Multiplicative.toAdd (s * t)) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      ((sl2Exp X hX (Multiplicative.toAdd s) *
        sl2Exp X hX (Multiplicative.toAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_sl2Exp, coe_sl2Exp, coe_sl2Exp, toAdd_mul]
    exact exp_smul_add_of_commute_matrix (Multiplicative.toAdd s) (Multiplicative.toAdd t)
  continuous_toFun := by
    exact Continuous.subtype_mk ((continuous_exp_smul_matrix_aux X).comp continuous_toAdd) _

@[simp, grind =] theorem coe_sl2ExpHom (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.trace = 0)
    (t : ℝ) :
    ((sl2ExpHom X hX (Multiplicative.ofAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • X) := rfl

/-- Closed-form matrix exponential for trace-zero `2 × 2` matrices with `X.det < 0`. -/
theorem exp_smul_of_trace_eq_zero_of_det_neg {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det < 0) (t : ℝ) :
    NormedSpace.exp (t • X) =
      Real.cosh (Real.sqrt (-X.det) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sinh (Real.sqrt (-X.det) * t) / Real.sqrt (-X.det)) • X :=
  exp_smul_of_trace_eq_zero_of_det_neg_aux hX hdet t

/-- Closed-form matrix exponential for trace-zero `2 × 2` matrices with `X.det = 0`. -/
theorem exp_smul_of_trace_eq_zero_of_det_eq_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det = 0) (t : ℝ) :
    NormedSpace.exp (t • X) = (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • X :=
  exp_smul_of_trace_eq_zero_of_det_eq_zero_aux hX hdet t

/-- Closed-form matrix exponential for trace-zero `2 × 2` matrices with `0 < X.det`. -/
theorem exp_smul_of_trace_eq_zero_of_det_pos {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : 0 < X.det) (t : ℝ) :
    NormedSpace.exp (t • X) =
      Real.cos (Real.sqrt X.det * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sin (Real.sqrt X.det * t) / Real.sqrt X.det) • X :=
  exp_smul_of_trace_eq_zero_of_det_pos_aux hX hdet t

/-- Trace of `exp X` when `X.trace = 0` and `X.det ≤ 0`. -/
theorem trace_exp_of_trace_eq_zero_of_det_nonpos {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : X.det ≤ 0) :
    (NormedSpace.exp X).trace = 2 * Real.cosh (Real.sqrt (-X.det)) := by
  rcases lt_or_eq_of_le hdet with hlt | heq
  · have h := exp_smul_of_trace_eq_zero_of_det_neg hX hlt 1
    rw [one_smul, mul_one] at h
    rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX, smul_zero, add_zero,
      Matrix.trace_one, Fintype.card_fin]; norm_num; ring
  · have h := exp_smul_of_trace_eq_zero_of_det_eq_zero hX heq 1
    rw [one_smul] at h
    rw [h, Matrix.trace_add, hX, add_zero, Matrix.trace_one, Fintype.card_fin, heq]; norm_num

/-- Trace of `exp X` when `X.trace = 0` and `0 ≤ X.det`. -/
theorem trace_exp_of_trace_eq_zero_of_det_nonneg {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) (hdet : 0 ≤ X.det) :
    (NormedSpace.exp X).trace = 2 * Real.cos (Real.sqrt X.det) := by
  rcases lt_or_eq_of_le hdet with hlt | heq
  · have h := exp_smul_of_trace_eq_zero_of_det_pos hX hlt 1
    rw [one_smul, mul_one] at h
    rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX, smul_zero, add_zero,
      Matrix.trace_one, Fintype.card_fin]; norm_num; ring
  · have h := exp_smul_of_trace_eq_zero_of_det_eq_zero hX heq.symm 1
    rw [one_smul] at h
    rw [h, Matrix.trace_add, hX, add_zero, Matrix.trace_one, Fintype.card_fin, ← heq]; norm_num

/-- Every matrix exponential of a trace-zero `2 × 2` real matrix has trace at least `-2`. -/
theorem neg_two_le_trace_exp_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.trace = 0) : -2 ≤ (NormedSpace.exp X).trace := by
  rcases le_or_gt X.det 0 with hle | hgt
  · rw [trace_exp_of_trace_eq_zero_of_det_nonpos hX hle]
    have hcosh : 1 ≤ Real.cosh (Real.sqrt (-X.det)) := Real.one_le_cosh _
    linarith
  · rw [trace_exp_of_trace_eq_zero_of_det_nonneg hX hgt.le]
    have hcos : -1 ≤ Real.cos (Real.sqrt X.det) := Real.neg_one_le_cos _
    linarith

/-- Distinct trace-zero generators induce distinct one-parameter subgroups. -/
theorem sl2ExpHom_injective {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    {hX : X.trace = 0} {hY : Y.trace = 0}
    (h : sl2ExpHom X hX = sl2ExpHom Y hY) : X = Y :=
  eq_of_forall_exp_smul_eq_matrix fun t ↦
    congrArg (fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ))
      (DFunLike.congr_fun h (Multiplicative.ofAdd t))

/-- Every continuous one-parameter subgroup `φ : Multiplicative ℝ →ₜ* SL(2, ℝ)` is of the form
`sl2ExpHom X hX` for a unique trace-zero `2 × 2` real matrix `X`. -/
theorem existsUnique_trace_zero_sl2ExpHom
    (φ : ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℝ)) :
    ∃! X : Matrix (Fin 2) (Fin 2) ℝ, ∃ hX : X.trace = 0, φ = sl2ExpHom X hX := by
  obtain ⟨X, hval⟩ := exists_generator_matrix_of_continuousMonoidHom φ
  have hX_mem : X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
    rw [← Matrix.forall_det_exp_smul_eq_one_iff_mem_sl]
    intro t
    have hdet : ((φ (Multiplicative.ofAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
      (φ (Multiplicative.ofAdd t)).2
    have heq : ((φ (Multiplicative.ofAdd t) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        NormedSpace.exp (t • X) := hval t
    rwa [heq] at hdet
  have hX : X.trace = 0 := LieAlgebra.SpecialLinear.mem_sl_iff.mp hX_mem
  have hφ : φ = sl2ExpHom X hX := ContinuousMonoidHom.ext fun t ↦ Subtype.ext (by
    rw [← ofAdd_toAdd t, coe_sl2ExpHom]
    exact hval (Multiplicative.toAdd t))
  refine ⟨X, ⟨hX, hφ⟩, ?_⟩
  rintro Y ⟨hY, hYeq⟩
  exact (sl2ExpHom_injective (hφ.symm.trans hYeq)).symm

end Papers.arxiv_1507_02257
