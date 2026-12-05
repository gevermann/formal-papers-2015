module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1506_03692.BrunDomain
public import Papers.arxiv_1506_03692.Strategy

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Dual Hyperplane Contraction and Pisot Criterion for the 3×3 Brun Monoid

Formalization of Sections 1 (Theorem 2) and 5 of `arXiv:1506.03692v1` (*Some monoids of
Pisot matrices* by Artur Avila and Vincent Delecroix) for the `3 × 3` Brun continued fraction
matrices:
1. **Dual-Hyperplane Non-Expansion and Line 366 Counterexample**: row-permutation norm
   invariance, dual-hyperplane non-expansion `projSetNorm_transpose_brun_le_one`, word-domain
   non-expansion, and `brun_l1_norm_line_366_counterexample`.
2. **Primitivity, Line 372 Counterexamples, Uniform Contraction, and Pisot Criterion**:
   `isStrictlyPositive_brunProd_pow_four_of_mem`, `brunProd_isPrimitive_iff`, `A^3` vs `A^4`
   counterexamples, uniform `w^7` and `[2, 2, 2, 2, 2]` cylinder contractions,
   `brun_primitive_iff_and_pisot`, and `projSetNorm_transpose_matCocycle_brun_le_one`.

## Main declarations

* `brunRowPerm`, `mulVec_transpose_brunMatrix_eq_comp`,
  `norm_mulVec_transpose_brunMatrix_eq_zero`,
  `dualHyperplaneNorm_transpose_brunMatrix_eq_zero`, `brun_dualHyperplane_add_eq`,
  `norm_mulVec_transpose_brunMatrix_le`, `projSetNorm_transpose_brun_le_one`,
  `brun_l1_norm_line_366_counterexample`.
* `isStrictlyPositive_brunProd_pow_four_of_mem`,
  `isStrictlyPositive_brunBaryProd_pow_four_of_mem`,
  `brunProd_singleton_two_pow_three_counterexample`,
  `brunProd_zero_two_pow_three_counterexample`, `brunProd_isPrimitive_iff`.
* `projSetNorm_transpose_brunProd_pow_seven_lt_one`,
  `isStrictlyPositive_brunProd_five_two`, `projSetNorm_transpose_brunProd_five_two_lt_one`,
  `isNonnegPisot_brunProd_of_isPrimitive`, `isPisotMatrix_brunProd_of_isPrimitive`,
  `brun_primitive_iff_and_pisot`, `projSetNorm_transpose_matCocycle_brun_le_one`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 1 (Theorem 2, lines 82–96) and Section 5 (lines 350–380).

## Formalization notes

- Section 1 (line 93): Theorem 2 mixes notation (`A` vs `B`, `B^{(3)}`) for
  `A_{Br}^{(3)}`.
- Section 5 (line 366): writes the `L^1` norm
  `\|B^{(1)} (z_1, z_2, z_3)\|_1 \le \|(z_1, z_2, z_3)\|` instead of the `L^\infty` norm
  (`brun_l1_norm_line_366_counterexample` gives `v = ![2, 1, 0]`, `z = ![-1 / 2, 1, 1]` with
  `L^1` sum `2 > 1 = \|z\|`).
- Section 5 (line 372): claims `A^3` is positive whenever `A_{Br}^{(3)}` appears; in fact
  `(brunProd [2] ^ 3) 2 1 = 0` and `(brunProd [0, 2] ^ 3) 2 1 = 0`, whereas `A^4` is always
  strictly positive (`isStrictlyPositive_brunProd_pow_four_of_mem`).
- Section 5 (lines 376–379): refers to `\|A^3\| < 1` rather than the transposed action on the
  dual hyperplane (requiring 3 copies for the `L^\infty` contraction).
-/

public section

namespace Papers.arxiv_1506_03692

open Function Matrix Polynomial Projectivization Set Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Operator

private lemma map_intCast_one :
    (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul (M N : Matrix (Fin 3) (Fin 3) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma mulVec_transpose_brunMatrix_zero (u : Fin 3 → ℝ) :
    ((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = ![u 0, u 0 + u 1, u 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_transpose_brunMatrix_one (u : Fin 3 → ℝ) :
    ((brunMatrix 1).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = ![u 0 + u 1, u 0, u 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_transpose_brunMatrix_two (u : Fin 3 → ℝ) :
    ((brunMatrix 2).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u = ![u 0 + u 1, u 2, u 0] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunMatrix_zero_mulVec (v : Fin 3 → ℤ) :
    brunMatrix 0 *ᵥ v = ![v 0 + v 1, v 1, v 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunMatrix_one_mulVec (v : Fin 3 → ℤ) :
    brunMatrix 1 *ᵥ v = ![v 0 + v 1, v 0, v 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunMatrix_two_mulVec (v : Fin 3 → ℤ) :
    brunMatrix 2 *ᵥ v = ![v 0 + v 2, v 0, v 1] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunBaryMat_zero_mulVec (μ : Fin 3 → ℤ) :
    brunBaryMat 0 *ᵥ μ = ![μ 0 + μ 1 + μ 2, μ 1, μ 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunBaryMat_one_mulVec (μ : Fin 3 → ℤ) :
    brunBaryMat 1 *ᵥ μ = ![μ 1 + μ 2, μ 0 + μ 1, μ 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunBaryMat_two_mulVec (μ : Fin 3 → ℤ) :
    brunBaryMat 2 *ᵥ μ = ![μ 2, μ 0, μ 1 + μ 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunBaryMat_zero_mulVec_real (μ : Fin 3 → ℝ) :
    ((brunBaryMat 0).map (Int.cast : ℤ → ℝ)) *ᵥ μ = ![μ 0 + μ 1 + μ 2, μ 1, μ 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunBaryMat_one_mulVec_real (μ : Fin 3 → ℝ) :
    ((brunBaryMat 1).map (Int.cast : ℤ → ℝ)) *ᵥ μ = ![μ 1 + μ 2, μ 0 + μ 1, μ 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma brunBaryMat_two_mulVec_real (μ : Fin 3 → ℝ) :
    ((brunBaryMat 2).map (Int.cast : ℤ → ℝ)) *ᵥ μ = ![μ 2, μ 0, μ 1 + μ 2] := by
  ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three]


/-! ### 1. Dual-hyperplane bounds and `L^1` vs `L^∞` counterexample -/


section HyperplaneBounds

/-- Coordinate permutation relating `((brunMatrix i).map Int.cast)ᵀ *ᵥ z` to
`((brunMatrix 0).map Int.cast)ᵀ *ᵥ z`. -/
def brunRowPerm : Fin 3 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2]
theorem brunRowPerm_def :
    brunRowPerm = ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2] := by rfl
@[simp, grind =] theorem brunRowPerm_zero : brunRowPerm 0 = 1 := by rfl
@[simp, grind =] theorem brunRowPerm_one : brunRowPerm 1 = Equiv.swap 0 1 := by rfl
@[simp, grind =] theorem brunRowPerm_two :
    brunRowPerm 2 = Equiv.swap 0 1 * Equiv.swap 1 2 := by rfl

/-- Permutation-of-rows identity: for every `i : Fin 3` and `z : Fin 3 → ℝ`,
`((brunMatrix i).map Int.cast)ᵀ *ᵥ z` is a coordinate permutation of
`((brunMatrix 0).map Int.cast)ᵀ *ᵥ z`. -/
theorem mulVec_transpose_brunMatrix_eq_comp (i : Fin 3) (z : Fin 3 → ℝ) :
    ((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z =
      (((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z) ∘ brunRowPerm i := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def]

private lemma norm_comp_perm {ι : Type*} [Fintype ι] (u : ι → ℝ) (σ : Equiv.Perm ι) :
    ‖u ∘ σ‖ = ‖u‖ := by
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦ norm_le_pi_norm u (σ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (u ∘ σ))).mpr fun j ↦ ?_)
  simpa using norm_le_pi_norm (u ∘ σ) (σ.symm j)

/-- For every `i : Fin 3` and `z : Fin 3 → ℝ`,
`‖(brunMatrix i)ᵀ *ᵥ z‖ = ‖(brunMatrix 0)ᵀ *ᵥ z‖`. -/
theorem norm_mulVec_transpose_brunMatrix_eq_zero (i : Fin 3) (z : Fin 3 → ℝ) :
    ‖((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z‖ =
      ‖((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z‖ := by
  rw [mulVec_transpose_brunMatrix_eq_comp, norm_comp_perm]

/-- For every `i : Fin 3` and `v : Fin 3 → ℝ`,
`dualHyperplaneNorm (brunMatrix i)ᵀ v = dualHyperplaneNorm (brunMatrix 0)ᵀ v`. -/
theorem dualHyperplaneNorm_transpose_brunMatrix_eq_zero (i : Fin 3) (v : Fin 3 → ℝ) :
    dualHyperplaneNorm ((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ v =
      dualHyperplaneNorm ((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ v := by
  simp only [dualHyperplaneNorm_def, norm_mulVec_transpose_brunMatrix_eq_zero]

/-- Hyperplane identity on `v = ∑ i, μ i • brunRay i` (`∑ i, μ i = 1`):
`z ∈ dualHyperplane v → z 0 + z 1 = μ 0 * z 1 - μ 2 * z 2`. -/
theorem brun_dualHyperplane_add_eq {μ z : Fin 3 → ℝ} (hμ_sum : ∑ i : Fin 3, μ i = 1)
    (hz : z ∈ dualHyperplane (∑ i : Fin 3, μ i • brunRay i)) :
    z 0 + z 1 = μ 0 * z 1 - μ 2 * z 2 := by
  rw [mem_dualHyperplane_iff, sum_smul_brunRay, dotProduct, Fin.sum_univ_three] at hz
  rw [Fin.sum_univ_three] at hμ_sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz
  have h12 : μ 1 + μ 2 = 1 - μ 0 := by linarith
  rw [hμ_sum, h12] at hz; linarith

private lemma abs_add_le_of_mem_dualHyperplane_brun {v z : Fin 3 → ℝ} {ε : ℝ}
    {μ : Fin 3 → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1) (hμ1 : ε ≤ μ 1)
    (hv : v = ∑ j, μ j • brunRay j) (hz : z ∈ dualHyperplane v) :
    |z 0 + z 1| ≤ (1 - ε) * ‖z‖ := by
  have hadd := brun_dualHyperplane_add_eq hμ_sum (hv ▸ hz)
  have h1 : μ 0 + μ 2 = 1 - μ 1 := by rw [Fin.sum_univ_three] at hμ_sum; linarith
  rw [hadd]
  calc |μ 0 * z 1 - μ 2 * z 2| ≤ |μ 0 * z 1| + |μ 2 * z 2| := abs_sub _ _
    _ = μ 0 * |z 1| + μ 2 * |z 2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hμ_nn 0), abs_of_nonneg (hμ_nn 2)]
    _ ≤ μ 0 * ‖z‖ + μ 2 * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1) (hμ_nn 0))
      (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2) (hμ_nn 2))
    _ = (1 - μ 1) * ‖z‖ := by rw [← add_mul, h1]
    _ ≤ (1 - ε) * ‖z‖ := mul_le_mul_of_nonneg_right (sub_le_sub_left hμ1 1) (norm_nonneg z)

/-- Single-step dual-hyperplane `L^∞` non-expansion for `(brunMatrix i)ᵀ` on
`∑ j, μ j • brunRay j`. -/
theorem norm_mulVec_transpose_brunMatrix_le {i : Fin 3} {μ z : Fin 3 → ℝ}
    (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1)
    (hz : z ∈ dualHyperplane (∑ j, μ j • brunRay j)) :
    ‖((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z‖ ≤ ‖z‖ := by
  rw [norm_mulVec_transpose_brunMatrix_eq_zero, mulVec_transpose_brunMatrix_zero]
  have hadd := abs_add_le_of_mem_dualHyperplane_brun hμ_nn hμ_sum (hμ_nn 1) rfl hz
  rw [sub_zero, one_mul] at hadd
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun r ↦ ?_
  rw [Real.norm_eq_abs]
  fin_cases r
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
  · simpa using hadd
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2

/-- **Non-expansion of `(A_{Br}^{(i)})ᵀ` on `brunDomain`**. -/
theorem projSetNorm_transpose_brun_le_one (i : Fin 3) :
    projSetNorm ((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ brunDomain ≤ 1 := by
  rw [projSetNorm_le_iff zero_le_one]; intro p hp
  induction p using Projectivization.ind with | h v hv =>
  rw [projHyperplaneNorm_mk]
  obtain ⟨c, hc, μ₀, hμ₀_nn, ⟨i₀, hi₀_pos⟩, hcv⟩ := (mk_mem_brunDomain_iff_barycentric hv).mp hp
  have hs : 0 < ∑ j : Fin 3, μ₀ j :=
    Finset.sum_pos' (fun j _ ↦ hμ₀_nn j) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  let S := ∑ j : Fin 3, μ₀ j
  let μ : Fin 3 → ℝ := fun j ↦ S⁻¹ * μ₀ j
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hμ₀_nn j)
  have hμ_sum : ∑ j : Fin 3, μ j = 1 := by
    simp only [μ, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'
  have hscaled : (S⁻¹ * c) • v = ∑ j : Fin 3, μ j • brunRay j := by
    rw [← smul_smul, hcv, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [← dualHyperplaneNorm_smul _ (mul_ne_zero (inv_ne_zero hs.ne') hc) v, hscaled,
    dualHyperplaneNorm_le_iff zero_le_one]
  intro z hz; rw [one_mul]; exact norm_mulVec_transpose_brunMatrix_le hμ_nn hμ_sum hz

/-- Non-expansion of `(A_{Br}^{(i)})ᵀ` on the cylinder `glIntAct (brunGL i) '' brunDomain`. -/
theorem projSetNorm_transpose_brun_image_le_one (i : Fin 3) :
    projSetNorm ((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ
      (glIntAct (brunGL i) '' brunDomain) ≤ 1 :=
  (projSetNorm_mono (isAdapted_brunDomain.nonempty.image _)
    (isAdapted_brunDomain.image_subset i)).trans (projSetNorm_transpose_brun_le_one i)

/-- Non-expansion of `(brunProd w)ᵀ` on its word cylinder `wordDomain brunGL brunDomain w`. -/
theorem projSetNorm_transpose_brunProd_wordDomain_le_one (w : List (Fin 3)) :
    projSetNorm ((brunProd w).map (Int.cast : ℤ → ℝ))ᵀ (wordDomain brunGL brunDomain w) ≤ 1 := by
  induction w with
  | nil =>
    rw [wordDomain_nil, projSetNorm_le_iff zero_le_one]; intro p _
    induction p using Projectivization.ind with | h v hv =>
    rw [projHyperplaneNorm_mk, dualHyperplaneNorm_le_iff zero_le_one]; intro z _
    rw [brunProd_nil, map_intCast_one, transpose_one, one_mulVec, one_mul]
  | cons i w' ih =>
    rw [wordDomain_cons, projSetNorm_le_iff zero_le_one]; rintro _ ⟨q, hq, rfl⟩
    have hmul : ((brunProd (i :: w')).map (Int.cast : ℤ → ℝ))ᵀ =
        ((brunProd w').map (Int.cast : ℤ → ℝ))ᵀ *
          ((brunGL i : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
      rw [coe_brunGL, brunProd_cons, map_intCast_mul, transpose_mul]
    rw [hmul]; have hq_le := (projHyperplaneNorm_le_projSetNorm hq).trans ih
    have hi_mem : glIntAct (brunGL i) q ∈ glIntAct (brunGL i) '' brunDomain :=
      ⟨q, isAdapted_brunDomain.wordDomain_subset w' hq, rfl⟩
    have hi_le : projHyperplaneNorm
        ((brunGL i : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (brunGL i) q) ≤ 1 := by
      rw [coe_brunGL]
      exact (projHyperplaneNorm_le_projSetNorm hi_mem).trans
        (projSetNorm_transpose_brun_image_le_one i)
    exact (projHyperplaneNorm_mul_transpose_le _ _ q).trans
      ((mul_le_mul hq_le hi_le (projHyperplaneNorm_nonneg _ _) zero_le_one).trans (mul_one 1).le)

/-- **`L^1` vs `L^∞` counterexample**: for `v = ![2, 1, 0]` (`[v] ∈ brunDomain`) and
`z = ![-1 / 2, 1, 1] ∈ dualHyperplane v`, `‖z‖ = 1` whereas the `L^1` sum of
`((brunMatrix 0).map Int.cast)ᵀ *ᵥ z` is `2 > 1 = ‖z‖`. -/
theorem brun_l1_norm_line_366_counterexample :
    let v : Fin 3 → ℝ := ![2, 1, 0]
    let z : Fin 3 → ℝ := ![-1 / 2, 1, 1]
    Projectivization.mk ℝ v (by simp [v]) ∈ brunDomain ∧ z ∈ dualHyperplane v ∧ ‖z‖ = 1 ∧
      (∑ j : Fin 3, |(((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z) j|) = 2 ∧
      ‖z‖ < ∑ j : Fin 3, |(((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z) j| := by
  dsimp only
  let v : Fin 3 → ℝ := ![2, 1, 0]
  let z : Fin 3 → ℝ := ![-1 / 2, 1, 1]
  have hv_mem : Projectivization.mk ℝ v (by simp [v]) ∈ brunDomain :=
    (mk_mem_brunDomain_iff _).mpr ⟨1, one_ne_zero, by norm_num [v], by norm_num [v],
      by norm_num [v], by norm_num [v]⟩
  have hz_mem : z ∈ dualHyperplane v := by
    rw [mem_dualHyperplane_iff, dotProduct, Fin.sum_univ_three]; norm_num [v, z]
  have hz_norm : ‖z‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
    · fin_cases j <;> norm_num [z]
    · simpa [z, Real.norm_eq_abs] using norm_le_pi_norm z 1
  have hl1 : (∑ j : Fin 3, |(((brunMatrix 0).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z) j|) = 2 := by
    rw [mulVec_transpose_brunMatrix_zero, Fin.sum_univ_three]; norm_num [z]
  refine ⟨hv_mem, hz_mem, hz_norm, hl1, ?_⟩
  rw [hz_norm, hl1]; norm_num

end HyperplaneBounds


/-! ### 2. Primitivity, `A^3` vs `A^4` counterexamples, contraction, and Pisot criterion -/


section PisotTheorem

private def brunLevel (v : Fin 3 → ℤ) : ℕ :=
  if 0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 then 4
  else if 0 < v 0 ∧ 0 < v 1 then 3
  else if 0 < v 0 then 2
  else if 0 < v 2 ∧ v 1 ≤ 0 then 1
  else 0

private lemma brunLevel_le_four (v : Fin 3 → ℤ) : brunLevel v ≤ 4 := by
  unfold brunLevel; split_ifs <;> omega

private lemma brunLevel_eq_four_iff {v : Fin 3 → ℤ} :
    brunLevel v = 4 ↔ 0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 := by
  unfold brunLevel; split_ifs <;> simp_all

private lemma brunMatrix_mulVec_pos_nonneg {i : Fin 3} {v : Fin 3 → ℤ}
    (hv : ∀ j, 0 ≤ v j) (hne : v ≠ 0) :
    (∀ j, 0 ≤ (brunMatrix i *ᵥ v) j) ∧ (brunMatrix i *ᵥ v) ≠ 0 := by
  have hnn : ∀ j, 0 ≤ (brunMatrix i *ᵥ v) j := fun j ↦ by
    rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (brunMatrix_nonneg i j k) (hv k)
  refine ⟨hnn, fun h0 ↦ hne (funext fun k ↦ ?_)⟩
  simp only [Pi.zero_apply]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  have hr0 := congrFun h0 0; have hr1 := congrFun h0 1; have hr2 := congrFun h0 2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [brunMatrix_zero_mulVec] at hr0 hr1 hr2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1 hr2
    rcases hk with rfl | rfl | rfl <;> linarith [hv 0, hv 1, hv 2]
  · rw [brunMatrix_one_mulVec] at hr0 hr1 hr2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1 hr2
    rcases hk with rfl | rfl | rfl <;> linarith [hv 0, hv 1, hv 2]
  · rw [brunMatrix_two_mulVec] at hr0 hr1 hr2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1 hr2
    rcases hk with rfl | rfl | rfl <;> linarith [hv 0, hv 1, hv 2]

private lemma brunLevel_mulVec_brunMatrix_ge (i : Fin 3) {v : Fin 3 → ℤ} (hv : ∀ j, 0 ≤ v j) :
    brunLevel v ≤ brunLevel (brunMatrix i *ᵥ v) := by
  have _ := hv 0; have _ := hv 1; have _ := hv 2
  unfold brunLevel
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · simp only [brunMatrix_zero_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega
  · simp only [brunMatrix_one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega
  · simp only [brunMatrix_two_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega

private lemma brunLevel_mulVec_brunMatrix_two {v : Fin 3 → ℤ} (hv : ∀ j, 0 ≤ v j) (hne : v ≠ 0) :
    min 4 (brunLevel v + 1) ≤ brunLevel (brunMatrix 2 *ᵥ v) := by
  have _ := hv 0; have _ := hv 1; have _ := hv 2
  have hv_pos_sum : 0 < v 0 + v 1 + v 2 := by
    by_contra hle; push Not at hle
    refine hne (funext fun j ↦ ?_); simp only [Pi.zero_apply]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl <;> linarith [hv 0, hv 1, hv 2]
  unfold brunLevel
  simp only [brunMatrix_two_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> omega

private lemma brunProd_mulVec_pos_nonneg (w : List (Fin 3)) {v : Fin 3 → ℤ}
    (hv : ∀ j, 0 ≤ v j) (hne : v ≠ 0) :
    (∀ j, 0 ≤ (brunProd w *ᵥ v) j) ∧ (brunProd w *ᵥ v) ≠ 0 := by
  induction w generalizing v with
  | nil => simpa using ⟨hv, hne⟩
  | cons i w' ih =>
    obtain ⟨hnn', hne'⟩ := ih hv hne
    rw [brunProd_cons, ← mulVec_mulVec]; exact brunMatrix_mulVec_pos_nonneg hnn' hne'

private lemma brunLevel_mulVec_brunProd_ge (w : List (Fin 3)) {v : Fin 3 → ℤ}
    (hv : ∀ j, 0 ≤ v j) : brunLevel v ≤ brunLevel (brunProd w *ᵥ v) := by
  induction w generalizing v with
  | nil => simp
  | cons i w' ih =>
    rw [brunProd_cons, ← mulVec_mulVec]
    exact (ih hv).trans (brunLevel_mulVec_brunMatrix_ge i fun j ↦ by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (brunProd_nonneg w' j k) (hv k))

private lemma brunLevel_mulVec_brunProd_of_mem {w : List (Fin 3)} (hw : (2 : Fin 3) ∈ w)
    {v : Fin 3 → ℤ} (hv : ∀ j, 0 ≤ v j) (hne : v ≠ 0) :
    min 4 (brunLevel v + 1) ≤ brunLevel (brunProd w *ᵥ v) := by
  induction w generalizing v with
  | nil => simp at hw
  | cons i w' ih =>
    rw [brunProd_cons, ← mulVec_mulVec]
    rcases List.mem_cons.mp hw with rfl | hw'
    · obtain ⟨hnn', hne'⟩ := brunProd_mulVec_pos_nonneg w' hv hne
      have h1 := brunLevel_mulVec_brunMatrix_two hnn' hne'
      have h2 := brunLevel_mulVec_brunProd_ge w' hv; omega
    · exact (ih hw' hv hne).trans
        (brunLevel_mulVec_brunMatrix_ge i (brunProd_mulVec_pos_nonneg w' hv hne).1)

/-- If `2 ∈ w`, then `brunProd w ^ 4` is entrywise strictly positive. -/
theorem isStrictlyPositive_brunProd_pow_four_of_mem {w : List (Fin 3)} (hw : (2 : Fin 3) ∈ w) :
    (brunProd w ^ 4).IsStrictlyPositive := by
  rw [isStrictlyPositive_iff]; intro r c
  let e : Fin 3 → ℤ := Pi.single c 1
  have he_nn : ∀ j, 0 ≤ e j := fun j ↦ by dsimp only [e]; by_cases hj : j = c <;> simp [hj]
  have he_ne : e ≠ 0 := fun h ↦ by have := congrFun h c; simp [e] at this
  have hstep : ∀ (k : ℕ), ∃ u : Fin 3 → ℤ, u = (brunProd w ^ k) *ᵥ e ∧
      (∀ j, 0 ≤ u j) ∧ u ≠ 0 ∧ min 4 k ≤ brunLevel u := by
    intro k; induction k with
    | zero => exact ⟨e, by simp, he_nn, he_ne, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu_eq, hu_nn, hu_ne, hu_lvl⟩ := ih
      obtain ⟨hnn', hne'⟩ := brunProd_mulVec_pos_nonneg w hu_nn hu_ne
      refine ⟨brunProd w *ᵥ u, by rw [pow_succ', ← mulVec_mulVec, ← hu_eq], hnn', hne', ?_⟩
      have hgain := brunLevel_mulVec_brunProd_of_mem hw hu_nn hu_ne; omega
  obtain ⟨u, hu_eq, _, _, hu_lvl⟩ := hstep 4
  obtain ⟨h0, h1, h2⟩ := brunLevel_eq_four_iff.mp
    (le_antisymm (brunLevel_le_four u) (by simpa using hu_lvl))
  have hrc : (brunProd w ^ 4) r c = u r := by
    rw [hu_eq, mulVec, dotProduct, Finset.sum_eq_single c]
    · simp [e]
    · intro j _ hjc; simp [e, hjc]
    · simp
  rw [hrc]; fin_cases r <;> assumption

private def brunBaryLevel (μ : Fin 3 → ℤ) : ℕ :=
  if 0 < μ 0 ∧ 0 < μ 1 ∧ 0 < μ 2 then 4
  else if 0 < μ 0 ∧ 0 < μ 2 then 3
  else if 0 < μ 2 then 2
  else if 0 < μ 1 then 1
  else 0

private lemma brunBaryLevel_le_four (μ : Fin 3 → ℤ) : brunBaryLevel μ ≤ 4 := by
  unfold brunBaryLevel; split_ifs <;> omega

private lemma brunBaryLevel_eq_four_iff {μ : Fin 3 → ℤ} :
    brunBaryLevel μ = 4 ↔ 0 < μ 0 ∧ 0 < μ 1 ∧ 0 < μ 2 := by
  unfold brunBaryLevel; split_ifs <;> simp_all

private lemma brunBaryMat_mulVec_pos_nonneg {i : Fin 3} {μ : Fin 3 → ℤ}
    (hμ : ∀ j, 0 ≤ μ j) (hne : μ ≠ 0) :
    (∀ j, 0 ≤ (brunBaryMat i *ᵥ μ) j) ∧ (brunBaryMat i *ᵥ μ) ≠ 0 := by
  have hnn : ∀ j, 0 ≤ (brunBaryMat i *ᵥ μ) j := fun j ↦ by
    rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (brunBaryMat_nonneg i j k) (hμ k)
  refine ⟨hnn, fun h0 ↦ hne (funext fun k ↦ ?_)⟩
  simp only [Pi.zero_apply]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  have hr0 := congrFun h0 0; have hr1 := congrFun h0 1; have hr2 := congrFun h0 2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [brunBaryMat_zero_mulVec] at hr0 hr1 hr2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1 hr2
    rcases hk with rfl | rfl | rfl <;> linarith [hμ 0, hμ 1, hμ 2]
  · rw [brunBaryMat_one_mulVec] at hr0 hr1 hr2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1 hr2
    rcases hk with rfl | rfl | rfl <;> linarith [hμ 0, hμ 1, hμ 2]
  · rw [brunBaryMat_two_mulVec] at hr0 hr1 hr2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hr0 hr1 hr2
    rcases hk with rfl | rfl | rfl <;> linarith [hμ 0, hμ 1, hμ 2]

private lemma brunBaryLevel_mulVec_brunBaryMat_ge (i : Fin 3) {μ : Fin 3 → ℤ}
    (hμ : ∀ j, 0 ≤ μ j) : brunBaryLevel μ ≤ brunBaryLevel (brunBaryMat i *ᵥ μ) := by
  have _ := hμ 0; have _ := hμ 1; have _ := hμ 2
  unfold brunBaryLevel
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · simp only [brunBaryMat_zero_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega
  · simp only [brunBaryMat_one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega
  · simp only [brunBaryMat_two_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    split_ifs <;> omega

private lemma brunBaryLevel_mulVec_brunBaryMat_two {μ : Fin 3 → ℤ}
    (hμ : ∀ j, 0 ≤ μ j) (hne : μ ≠ 0) :
    min 4 (brunBaryLevel μ + 1) ≤ brunBaryLevel (brunBaryMat 2 *ᵥ μ) := by
  have _ := hμ 0; have _ := hμ 1; have _ := hμ 2
  have hsum : 0 < μ 0 + μ 1 + μ 2 := by
    by_contra hle; push Not at hle
    refine hne (funext fun j ↦ ?_); simp only [Pi.zero_apply]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl <;> linarith [hμ 0, hμ 1, hμ 2]
  unfold brunBaryLevel
  simp only [brunBaryMat_two_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> omega

private lemma brunBaryProd_mulVec_pos_nonneg (w : List (Fin 3)) {μ : Fin 3 → ℤ}
    (hμ : ∀ j, 0 ≤ μ j) (hne : μ ≠ 0) :
    (∀ j, 0 ≤ (brunBaryProd w *ᵥ μ) j) ∧ (brunBaryProd w *ᵥ μ) ≠ 0 := by
  induction w generalizing μ with
  | nil => simpa using ⟨hμ, hne⟩
  | cons i w' ih =>
    obtain ⟨hnn', hne'⟩ := ih hμ hne
    rw [brunBaryProd_cons, ← mulVec_mulVec]; exact brunBaryMat_mulVec_pos_nonneg hnn' hne'

private lemma brunBaryLevel_mulVec_brunBaryProd_ge (w : List (Fin 3)) {μ : Fin 3 → ℤ}
    (hμ : ∀ j, 0 ≤ μ j) : brunBaryLevel μ ≤ brunBaryLevel (brunBaryProd w *ᵥ μ) := by
  induction w generalizing μ with
  | nil => simp
  | cons i w' ih =>
    rw [brunBaryProd_cons, ← mulVec_mulVec]
    exact (ih hμ).trans (brunBaryLevel_mulVec_brunBaryMat_ge i fun j ↦ by
      rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (brunBaryProd_nonneg w' j k) (hμ k))

private lemma brunBaryLevel_mulVec_brunBaryProd_of_mem {w : List (Fin 3)} (hw : (2 : Fin 3) ∈ w)
    {μ : Fin 3 → ℤ} (hμ : ∀ j, 0 ≤ μ j) (hne : μ ≠ 0) :
    min 4 (brunBaryLevel μ + 1) ≤ brunBaryLevel (brunBaryProd w *ᵥ μ) := by
  induction w generalizing μ with
  | nil => simp at hw
  | cons i w' ih =>
    rw [brunBaryProd_cons, ← mulVec_mulVec]
    rcases List.mem_cons.mp hw with rfl | hw'
    · obtain ⟨hnn', hne'⟩ := brunBaryProd_mulVec_pos_nonneg w' hμ hne
      have h1 := brunBaryLevel_mulVec_brunBaryMat_two hnn' hne'
      have h2 := brunBaryLevel_mulVec_brunBaryProd_ge w' hμ; omega
    · exact (ih hw' hμ hne).trans
        (brunBaryLevel_mulVec_brunBaryMat_ge i (brunBaryProd_mulVec_pos_nonneg w' hμ hne).1)

/-- If `2 ∈ w`, then `brunBaryProd w ^ 4` is entrywise strictly positive. -/
theorem isStrictlyPositive_brunBaryProd_pow_four_of_mem {w : List (Fin 3)}
    (hw : (2 : Fin 3) ∈ w) : (brunBaryProd w ^ 4).IsStrictlyPositive := by
  rw [isStrictlyPositive_iff]; intro r c
  let e : Fin 3 → ℤ := Pi.single c 1
  have he_nn : ∀ j, 0 ≤ e j := fun j ↦ by dsimp only [e]; by_cases hj : j = c <;> simp [hj]
  have he_ne : e ≠ 0 := fun h ↦ by have := congrFun h c; simp [e] at this
  have hstep : ∀ (k : ℕ), ∃ u : Fin 3 → ℤ, u = (brunBaryProd w ^ k) *ᵥ e ∧
      (∀ j, 0 ≤ u j) ∧ u ≠ 0 ∧ min 4 k ≤ brunBaryLevel u := by
    intro k; induction k with
    | zero => exact ⟨e, by simp, he_nn, he_ne, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu_eq, hu_nn, hu_ne, hu_lvl⟩ := ih
      obtain ⟨hnn', hne'⟩ := brunBaryProd_mulVec_pos_nonneg w hu_nn hu_ne
      refine ⟨brunBaryProd w *ᵥ u, by rw [pow_succ', ← mulVec_mulVec, ← hu_eq], hnn', hne', ?_⟩
      have hgain := brunBaryLevel_mulVec_brunBaryProd_of_mem hw hu_nn hu_ne; omega
  obtain ⟨u, hu_eq, _, _, hu_lvl⟩ := hstep 4
  obtain ⟨h0, h1, h2⟩ := brunBaryLevel_eq_four_iff.mp
    (le_antisymm (brunBaryLevel_le_four u) (by simpa using hu_lvl))
  have hrc : (brunBaryProd w ^ 4) r c = u r := by
    rw [hu_eq, mulVec, dotProduct, Finset.sum_eq_single c]
    · simp [e]
    · intro j _ hjc; simp [e, hjc]
    · simp
  rw [hrc]; fin_cases r <;> assumption

/-- When `2 ∉ w`, `brunProd w` fixes the third basis vector `e₂ = Pi.single 2 1`. -/
theorem mulVec_brunProd_single_two_of_notMem {w : List (Fin 3)} (hw : (2 : Fin 3) ∉ w) :
    brunProd w *ᵥ Pi.single (2 : Fin 3) (1 : ℤ) = Pi.single 2 1 := by
  induction w with
  | nil => rw [brunProd_nil]; exact one_mulVec _
  | cons i w' ih =>
    rw [List.mem_cons, not_or] at hw; rw [brunProd_cons, ← mulVec_mulVec, ih hw.2]
    fin_cases i
    · ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
    · ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
    · exact (hw.1 rfl).elim

/-- When `2 ∉ w`, `brunProd w` is not irreducible. -/
theorem not_isIrreducible_brunProd_of_notMem {w : List (Fin 3)} (hw : (2 : Fin 3) ∉ w) :
    ¬ (brunProd w).IsIrreducible := by
  intro hirr; rw [isIrreducible_iff_exists_pow_pos (brunProd_nonneg w)] at hirr
  obtain ⟨k, _, hk⟩ := hirr 0 2
  have hfix : ∀ m : ℕ, (brunProd w ^ m) *ᵥ Pi.single (2 : Fin 3) (1 : ℤ) = Pi.single 2 1 :=
    fun m ↦ Nat.rec (by rw [pow_zero, one_mulVec])
      (fun _ ih ↦ by rw [pow_succ', ← mulVec_mulVec, ih, mulVec_brunProd_single_two_of_notMem hw]) m
  have h0 := congrFun (hfix k) 0; rw [mulVec, dotProduct, Finset.sum_eq_single 2] at h0
  · simp only [Pi.single_eq_same, mul_one] at h0
    have h0' : (brunProd w ^ k) 0 2 = 0 := by simpa using h0
    omega
  · intro j _ hj; simp [hj]
  · simp

/-- When `2 ∉ w`, `brunProd w` is not primitive. -/
theorem not_isPrimitive_brunProd_of_notMem {w : List (Fin 3)} (hw : (2 : Fin 3) ∉ w) :
    ¬ (brunProd w).IsPrimitive :=
  fun hprim ↦ not_isIrreducible_brunProd_of_notMem hw hprim.isIrreducible

/-- **Primitivity characterization for Brun products**:
`(brunProd w).IsPrimitive ↔ (2 : Fin 3) ∈ w`. -/
theorem brunProd_isPrimitive_iff (w : List (Fin 3)) :
    (brunProd w).IsPrimitive ↔ (2 : Fin 3) ∈ w :=
  ⟨fun hprim ↦ by_contra fun hw ↦ not_isPrimitive_brunProd_of_notMem hw hprim,
   fun hw ↦ isPrimitive_iff_nonneg_and_exists_isStrictlyPositive.mpr
     ⟨brunProd_nonneg w, 4, by decide, isStrictlyPositive_brunProd_pow_four_of_mem hw⟩⟩

/-- **Third-power positivity counterexample (1)**: `w = [2]` is primitive, yet
`(brunProd [2] ^ 3) 2 1 = 0` so `(brunProd [2] ^ 3)` is not strictly positive. -/
theorem brunProd_singleton_two_pow_three_counterexample :
    (brunProd [2] ^ 3) 2 1 = 0 ∧ ¬ (brunProd [2] ^ 3).IsStrictlyPositive ∧
      (brunProd [2]).IsPrimitive := by
  have h0 : (brunProd [2] ^ 3) 2 1 = 0 := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h0, fun hpos ↦ ?_, (brunProd_isPrimitive_iff [2]).mpr (by simp)⟩
  have hlt := isStrictlyPositive_iff.mp hpos 2 1; omega

/-- **Third-power positivity counterexample (2)**: `w = [0, 2]` is primitive, yet
`(brunProd [0, 2] ^ 3) 2 1 = 0` so `(brunProd [0, 2] ^ 3)` is not strictly positive. -/
theorem brunProd_zero_two_pow_three_counterexample :
    (brunProd [0, 2] ^ 3) 2 1 = 0 ∧ ¬ (brunProd [0, 2] ^ 3).IsStrictlyPositive ∧
      (brunProd [0, 2]).IsPrimitive := by
  have h0 : (brunProd [0, 2] ^ 3) 2 1 = 0 := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h0, fun hpos ↦ ?_, (brunProd_isPrimitive_iff [0, 2]).mpr (by simp)⟩
  have hlt := isStrictlyPositive_iff.mp hpos 2 1; omega

private lemma sum_mulVec_brunBaryProd_le (L : List (Fin 3)) {μ : Fin 3 → ℝ} (h0 : ∀ j, 0 ≤ μ j) :
    ∑ j : Fin 3, (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ) j ≤
      (2 : ℝ) ^ L.length * ∑ j : Fin 3, μ j := by
  induction L generalizing μ with
  | nil => rw [brunBaryProd_nil, map_intCast_one, one_mulVec]; simp
  | cons i L' ih =>
    let μ' := ((brunBaryProd L').map (Int.cast : ℤ → ℝ)) *ᵥ μ
    have hμ'0 : ∀ j, 0 ≤ μ' j := fun j ↦ by
      dsimp only [μ']; rw [mulVec, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by rw [map_apply]; exact_mod_cast brunBaryProd_nonneg L' j k) (h0 k)
    have hstep : ∑ j : Fin 3, (((brunBaryMat i).map (Int.cast : ℤ → ℝ)) *ᵥ μ') j ≤
        2 * ∑ j : Fin 3, μ' j := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl
      · rw [brunBaryMat_zero_mulVec_real]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith [hμ'0 0, hμ'0 1, hμ'0 2]
      · rw [brunBaryMat_one_mulVec_real]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith [hμ'0 0, hμ'0 1, hμ'0 2]
      · rw [brunBaryMat_two_mulVec_real]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith [hμ'0 0, hμ'0 1, hμ'0 2]
    rw [brunBaryProd_cons, map_intCast_mul, ← mulVec_mulVec, List.length_cons, pow_succ']
    exact hstep.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih h0) zero_le_two)

private lemma le_mulVec_brunBaryProd (L : List (Fin 3)) {μ : Fin 3 → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hμ : ∀ j, m ≤ μ j) (j : Fin 3) :
    m ≤ (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ) j := by
  induction L generalizing j with
  | nil => simpa [brunBaryProd_nil, map_intCast_one] using hμ j
  | cons i L' ih =>
    rw [brunBaryProd_cons, map_intCast_mul, ← mulVec_mulVec]
    set μ' := ((brunBaryProd L').map (Int.cast : ℤ → ℝ)) *ᵥ μ
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [brunBaryMat_zero_mulVec_real]
      fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith [hm, ih 0, ih 1, ih 2]
    · rw [brunBaryMat_one_mulVec_real]
      fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith [hm, ih 0, ih 1, ih 2]
    · rw [brunBaryMat_two_mulVec_real]
      fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith [hm, ih 0, ih 1, ih 2]

private noncomputable def shrinkLevel (z y : Fin 3 → ℝ) (c : ℝ) : ℕ :=
  if |y 0| ≤ c * ‖z‖ then
    if |y 2| ≤ c * ‖z‖ then
      if |y 1| ≤ c * ‖z‖ then 3 else 2
    else 1
  else 0

private lemma three_le_shrinkLevel_iff {z y : Fin 3 → ℝ} {c : ℝ} :
    3 ≤ shrinkLevel z y c ↔ ∀ j : Fin 3, |y j| ≤ c * ‖z‖ := by
  unfold shrinkLevel; constructor
  · split_ifs with h0 h2 h1
    · intro _ j; fin_cases j <;> assumption
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h; simp only [h 0, h 2, h 1, ↓reduceIte]; rfl

private lemma shrinkLevel_step_ge {i : Fin 3} {z y v : Fin 3 → ℝ} {ε : ℝ}
    (hε1 : ε ≤ 1) (hy_norm : ‖y‖ ≤ ‖z‖)
    {μ : Fin 3 → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1) (hμ1 : ε ≤ μ 1)
    (hv : v = ∑ j, μ j • brunRay j) (hyv : y ∈ dualHyperplane v) :
    let y' := ((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y
    ‖y'‖ ≤ ‖z‖ ∧ shrinkLevel z y (1 - ε) ≤ shrinkLevel z y' (1 - ε) ∧
      (i = 2 → min 3 (shrinkLevel z y (1 - ε) + 1) ≤ shrinkLevel z y' (1 - ε)) := by
  intro y'
  have hnorm_y' : ‖y'‖ ≤ ‖z‖ :=
    (norm_mulVec_transpose_brunMatrix_le hμ_nn hμ_sum (hv ▸ hyv)).trans hy_norm
  have hadd : |y 0 + y 1| ≤ (1 - ε) * ‖z‖ :=
    (abs_add_le_of_mem_dualHyperplane_brun hμ_nn hμ_sum hμ1 hv hyv).trans
      (mul_le_mul_of_nonneg_left hy_norm (sub_nonneg.mpr hε1))
  refine ⟨hnorm_y', ?_, ?_⟩
  · unfold shrinkLevel
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · simp only [y', mulVec_transpose_brunMatrix_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hadd, ↓reduceIte]
      split_ifs <;> omega
    · simp only [y', mulVec_transpose_brunMatrix_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hadd, ↓reduceIte]
      split_ifs <;> omega
    · simp only [y', mulVec_transpose_brunMatrix_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hadd, ↓reduceIte]
      split_ifs <;> omega
  · intro hi2; subst hi2; unfold shrinkLevel
    simp only [y', mulVec_transpose_brunMatrix_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hadd, ↓reduceIte]
    split_ifs <;> omega

private lemma brunProd_shrinkLevel_word (u : List (Fin 3)) (v_tail : Fin 3 → ℝ)
    {ε : ℝ} (hε1 : ε ≤ 1)
    (hstep : ∀ L : List (Fin 3), L.length ≤ u.length → L ≠ [] →
      let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ v_tail)
      (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1)
    {z y : Fin 3 → ℝ} (hy_norm : ‖y‖ ≤ ‖z‖)
    (hy_mem : y ∈ dualHyperplane (((brunProd u).map (Int.cast : ℤ → ℝ)) *ᵥ v_tail)) :
    let y_out := ((brunProd u).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y
    ‖y_out‖ ≤ ‖z‖ ∧ shrinkLevel z y (1 - ε) ≤ shrinkLevel z y_out (1 - ε) ∧
      ((2 : Fin 3) ∈ u → min 3 (shrinkLevel z y (1 - ε) + 1) ≤ shrinkLevel z y_out (1 - ε)) := by
  induction u generalizing y with
  | nil =>
    simp only [brunProd_nil, map_intCast_one, transpose_one, one_mulVec]
    exact ⟨hy_norm, le_rfl, fun h ↦ by simp at h⟩
  | cons i u' ih =>
    have hstep' : ∀ L : List (Fin 3), L.length ≤ u'.length → L ≠ [] →
        let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ v_tail)
        (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1 :=
      fun L hL hne ↦ hstep L (hL.trans (Nat.le_succ _)) hne
    obtain ⟨hμ_nn, hS_pos, hμ1_bound⟩ := hstep (i :: u') le_rfl (List.cons_ne_nil _ _)
    set v_cur := ((brunProd (i :: u')).map (Int.cast : ℤ → ℝ)) *ᵥ v_tail
    set μ_raw := brunBarycentric v_cur
    set S := ∑ j : Fin 3, μ_raw j
    let μ : Fin 3 → ℝ := fun j ↦ S⁻¹ * μ_raw j
    have hμ_nn' : ∀ j, 0 ≤ μ j := fun j ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hμ_nn j)
    have hμ_sum : ∑ j : Fin 3, μ j = 1 := by
      simp only [μ, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'
    have hμ1' : ε ≤ μ 1 := by
      dsimp only [μ]; rw [← div_eq_inv_mul, le_div_iff₀ hS_pos]; exact hμ1_bound
    have hv_scaled : S⁻¹ • v_cur = ∑ j : Fin 3, μ j • brunRay j := by
      conv_lhs => rw [← sum_brunBarycentric_smul_ray v_cur]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    have hy_scaled : y ∈ dualHyperplane (∑ j : Fin 3, μ j • brunRay j) := by
      rwa [← hv_scaled, dualHyperplane_smul (inv_ne_zero hS_pos.ne')]
    obtain ⟨hy'_norm, hy'_lvl, hy'_two⟩ :=
      shrinkLevel_step_ge (i := i) hε1 hy_norm hμ_nn' hμ_sum hμ1' rfl hy_scaled
    set y' := ((brunMatrix i).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y
    have hy'_mem : y' ∈ dualHyperplane (((brunProd u').map (Int.cast : ℤ → ℝ)) *ᵥ v_tail) := by
      apply mulVec_transpose_mem_dualHyperplane_iff.mpr
      simpa only [v_cur, brunProd_cons, map_intCast_mul, mulVec_mulVec] using hy_mem
    obtain ⟨hout_norm, hout_lvl, hout_two⟩ := ih hstep' hy'_norm hy'_mem
    have hy_out_eq : ((brunProd (i :: u')).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y =
        ((brunProd u').map (Int.cast : ℤ → ℝ))ᵀ *ᵥ y' := by
      rw [brunProd_cons, map_intCast_mul, transpose_mul, ← mulVec_mulVec]
    rw [hy_out_eq]
    refine ⟨hout_norm, hy'_lvl.trans hout_lvl, fun hmem ↦ ?_⟩
    rcases List.mem_cons.mp hmem with rfl | hu'
    · exact (hy'_two rfl).trans hout_lvl
    · have h1 := hout_two hu'; omega

private lemma dualHyperplaneNorm_transpose_brunProd_triple_le {w : List (Fin 3)}
    (hw : (2 : Fin 3) ∈ w) (u_end : Fin 3 → ℝ) {ε : ℝ} (hε_le : ε ≤ 1)
    (hstep : ∀ L : List (Fin 3), L.length ≤ 3 * w.length → L ≠ [] →
      let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ u_end)
      (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1) :
    dualHyperplaneNorm ((brunProd (w ++ w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ
      (((brunProd (w ++ w ++ w)).map (Int.cast : ℤ → ℝ)) *ᵥ u_end) ≤ 1 - ε := by
  rw [dualHyperplaneNorm_le_iff (sub_nonneg.mpr hε_le)]
  intro z hz
  have hs1 : ∀ L : List (Fin 3), L.length ≤ w.length → L ≠ [] →
      let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ
        (((brunProd (w ++ w)).map (Int.cast : ℤ → ℝ)) *ᵥ u_end))
      (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1 := fun L hL hne ↦ by
    rw [mulVec_mulVec, ← map_intCast_mul, ← brunProd_append]
    exact hstep (L ++ (w ++ w)) (by rw [List.length_append, List.length_append]; omega)
      (by intro h; simp only [List.append_eq_nil_iff] at h; exact hne h.1)
  have hs2 : ∀ L : List (Fin 3), L.length ≤ w.length → L ≠ [] →
      let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ
        (((brunProd w).map (Int.cast : ℤ → ℝ)) *ᵥ u_end))
      (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1 := fun L hL hne ↦ by
    rw [mulVec_mulVec, ← map_intCast_mul, ← brunProd_append]
    exact hstep (L ++ w) (by rw [List.length_append]; omega)
      (by intro h; simp only [List.append_eq_nil_iff] at h; exact hne h.1)
  have hs3 : ∀ L : List (Fin 3), L.length ≤ w.length → L ≠ [] →
      let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ u_end)
      (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1 :=
    fun L hL hne ↦ hstep L (by omega) hne
  have hz1_mem : z ∈ dualHyperplane (((brunProd w).map (Int.cast : ℤ → ℝ)) *ᵥ
      (((brunProd (w ++ w)).map (Int.cast : ℤ → ℝ)) *ᵥ u_end)) := by
    rwa [mulVec_mulVec, ← map_intCast_mul, ← brunProd_append, ← List.append_assoc]
  obtain ⟨hz1_norm, _, hz1_two⟩ :=
    brunProd_shrinkLevel_word w _ hε_le hs1 le_rfl hz1_mem
  set z₁ := ((brunProd w).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z
  have hz2_mem : z₁ ∈ dualHyperplane (((brunProd w).map (Int.cast : ℤ → ℝ)) *ᵥ
      (((brunProd w).map (Int.cast : ℤ → ℝ)) *ᵥ u_end)) := by
    apply mulVec_transpose_mem_dualHyperplane_iff.mpr
    simpa only [mulVec_mulVec, ← map_intCast_mul, ← brunProd_append] using hz1_mem
  obtain ⟨hz2_norm, _, hz2_two⟩ :=
    brunProd_shrinkLevel_word w _ hε_le hs2 hz1_norm hz2_mem
  set z₂ := ((brunProd w).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z₁
  have hz3_mem : z₂ ∈ dualHyperplane (((brunProd w).map (Int.cast : ℤ → ℝ)) *ᵥ u_end) := by
    apply mulVec_transpose_mem_dualHyperplane_iff.mpr
    simpa only [mulVec_mulVec, ← map_intCast_mul, ← brunProd_append] using hz2_mem
  obtain ⟨_, _, hz3_two⟩ :=
    brunProd_shrinkLevel_word w _ hε_le hs3 hz2_norm hz3_mem
  set z₃ := ((brunProd w).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z₂
  have hz3_eq : z₃ = ((brunProd (w ++ w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z := by
    dsimp only [z₃, z₂, z₁]
    rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← map_intCast_mul,
      ← map_intCast_mul, ← brunProd_append, ← brunProd_append, ← List.append_assoc]
  have h1 : 1 ≤ shrinkLevel z z₁ (1 - ε) := by have := hz1_two hw; omega
  have h2 : 2 ≤ shrinkLevel z z₂ (1 - ε) := by have := hz2_two hw; omega
  have h3 : 3 ≤ shrinkLevel z z₃ (1 - ε) := by have := hz3_two hw; omega
  rw [← hz3_eq]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hε_le) (norm_nonneg z))).mpr
    fun j ↦ (Real.norm_eq_abs _).le.trans (three_le_shrinkLevel_iff.mp h3 j)

/-- **Second-eigenvalue contraction for primitive Brun products**: every complex eigenvalue `z` of
`brunProd w` distinct from the Perron root satisfies `‖z‖ < 1`. -/
theorem norm_lt_one_of_mem_spectrum_brunProd {w : List (Fin 3)} (hprim : (brunProd w).IsPrimitive)
    (z : ℂ) (hz : z ∈ spectrum ℂ ((brunProd w).map (Int.cast : ℤ → ℂ)))
    (hne : z ≠ (perronRoot ((brunProd w).map (Int.cast : ℤ → ℝ)) : ℂ)) : ‖z‖ < 1 := by
  by_cases hz0 : z = 0; · simp [hz0]
  have hw : (2 : Fin 3) ∈ w := (brunProd_isPrimitive_iff w).mp hprim
  let A := brunProd w
  let AR : Matrix (Fin 3) (Fin 3) ℝ := A.map (Int.cast : ℤ → ℝ)
  let AC : Matrix (Fin 3) (Fin 3) ℂ := A.map (Int.cast : ℤ → ℂ)
  have hirr_A : AR.IsIrreducible := (isPrimitive_map_intCast_iff.mpr hprim).isIrreducible
  let C : Matrix (Fin 3) (Fin 3) ℝ := (brunBaryProd w).map (Int.cast : ℤ → ℝ)
  have hprim_C : (brunBaryProd w).IsPrimitive :=
    isPrimitive_iff_nonneg_and_exists_isStrictlyPositive.mpr
      ⟨brunBaryProd_nonneg w, 4, by decide, isStrictlyPositive_brunBaryProd_pow_four_of_mem hw⟩
  have hirr_C : C.IsIrreducible := (isPrimitive_map_intCast_iff.mpr hprim_C).isIrreducible
  obtain ⟨s, hs_pos, μ_star, hμ_star_pos, hC_eig⟩ := hirr_C.exists_mulVec_eq_smul
  let v_star : Fin 3 → ℝ := ∑ i : Fin 3, μ_star i • brunRay i
  have hv_star_pos : ∀ j : Fin 3, 0 < v_star j := sum_smul_brunRay_pos hμ_star_pos
  have hAv_star : AR *ᵥ v_star = s • v_star := by
    apply brunBarycentricEquiv.injective
    rw [brunBarycentricEquiv.map_smul, brunBarycentricEquiv_apply, brunBarycentricEquiv_apply,
      brunBarycentric_mulVec_brunProd w v_star]
    dsimp only [C, v_star]
    rw [brunBarycentric_sum_smul_ray, hC_eig]
  have hs_eq := perronRoot_eq_of_isIrreducible_mulVec hirr_A hs_pos.le hv_star_pos hAv_star
  let m : ℝ := min (μ_star 0) (min (μ_star 1) (μ_star 2))
  have hm_pos : 0 < m := lt_min (hμ_star_pos 0) (lt_min (hμ_star_pos 1) (hμ_star_pos 2))
  have hm_le : ∀ j : Fin 3, m ≤ μ_star j := fun j ↦ by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let S_star : ℝ := ∑ j : Fin 3, μ_star j
  have hS_star_pos : 0 < S_star :=
    Finset.sum_pos (fun j _ ↦ hμ_star_pos j) Finset.univ_nonempty
  have hm_le_S : m ≤ S_star := (hm_le 0).trans
    (Finset.single_le_sum (fun j _ ↦ (hμ_star_pos j).le) (Finset.mem_univ 0))
  let ε : ℝ := m / ((2 : ℝ) ^ (3 * w.length) * S_star)
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * w.length) := one_le_pow₀ (by norm_num)
  have hden_pos : 0 < (2 : ℝ) ^ (3 * w.length) * S_star := mul_pos (by positivity) hS_star_pos
  have hε_pos : 0 < ε := div_pos hm_pos hden_pos
  have hε_le : ε ≤ 1 := (div_le_one hden_pos).mpr
    (hm_le_S.trans (le_mul_of_one_le_left hS_star_pos.le hpow_ge_one))
  have hcontr_step : ∀ L : List (Fin 3), L.length ≤ 3 * w.length → L ≠ [] →
      let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ v_star)
      (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1 := by
    intro L hL _
    rw [brunBarycentric_mulVec_brunProd, show brunBarycentric v_star = μ_star from
      brunBarycentric_sum_smul_ray μ_star]
    have hlb : ∀ j, m ≤ (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_star) j :=
      le_mulVec_brunBaryProd L hm_pos.le hm_le
    have hsum_le : ∑ j : Fin 3, (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_star) j ≤
        (2 : ℝ) ^ (3 * w.length) * S_star :=
      (sum_mulVec_brunBaryProd_le L fun j ↦ (hμ_star_pos j).le).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hL) hS_star_pos.le)
    refine ⟨fun j ↦ hm_pos.le.trans (hlb j),
      Finset.sum_pos (fun j _ ↦ hm_pos.trans_le (hlb j)) Finset.univ_nonempty, ?_⟩
    calc ε * ∑ j : Fin 3, (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_star) j
        ≤ ε * ((2 : ℝ) ^ (3 * w.length) * S_star) :=
          mul_le_mul_of_nonneg_left hsum_le hε_pos.le
      _ = m := div_mul_cancel₀ m hden_pos.ne'
      _ ≤ (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_star) 1 := hlb 1
  have hdual_lt : dualHyperplaneNorm ((brunProd (w ++ w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ
      v_star < 1 := by
    have htriple :=
      dualHyperplaneNorm_transpose_brunProd_triple_le hw v_star hε_le hcontr_step
    have hv3 : ((brunProd (w ++ w ++ w)).map (Int.cast : ℤ → ℝ)) *ᵥ v_star =
        (s ^ 3) • v_star := by
      rw [brunProd_append, brunProd_append, map_intCast_mul, map_intCast_mul, ← mulVec_mulVec,
        ← mulVec_mulVec]
      change AR *ᵥ (AR *ᵥ (AR *ᵥ v_star)) = (s ^ 3) • v_star
      rw [hAv_star, mulVec_smul, hAv_star, smul_smul, mulVec_smul, hAv_star, smul_smul]; ring_nf
    rw [hv3, dualHyperplaneNorm_smul _ (pow_ne_zero 3 hs_pos.ne')] at htriple
    linarith
  obtain ⟨u, hu_ne, hAC_u⟩ :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mp (spectrum_transpose AC ▸ hz)
  let vC : Fin 3 → ℂ := fun i ↦ (v_star i : ℂ)
  have hAC_v : AC *ᵥ vC = (s : ℂ) • vC := by
    ext i
    simpa [AC, AR, vC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv_star i)
  have horth : vC ⬝ᵥ u = 0 := by
    have h1 : vC ⬝ᵥ (ACᵀ *ᵥ u) = z * (vC ⬝ᵥ u) := by rw [hAC_u, dotProduct_smul, smul_eq_mul]
    have h2 : vC ⬝ᵥ (ACᵀ *ᵥ u) = (s : ℂ) * (vC ⬝ᵥ u) := by
      rw [dotProduct_mulVec, vecMul_transpose, hAC_v, smul_dotProduct, smul_eq_mul]
    exact (mul_eq_zero.mp (by rw [sub_mul, h1.symm.trans h2, sub_self] :
      (z - (s : ℂ)) * (vC ⬝ᵥ u) = 0)).resolve_left (sub_ne_zero.mpr (hs_eq ▸ hne))
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin 3 ↦ ‖u i‖) Finset.univ_nonempty
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_norm_eq : ‖u‖ = ‖u i₀‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (u i₀))).mpr fun i ↦ hi₀_max i (Finset.mem_univ i))
    (norm_le_pi_norm u i₀)
  let ζ : ℂ := z ^ 3 * u i₀
  have hζ_norm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr
    (mul_ne_zero (pow_ne_zero 3 hz0) (norm_ne_zero_iff.mp (hu_norm_eq ▸ hu_norm_pos.ne')))
  let θ : ℂ := starRingEnd ℂ ζ / (‖ζ‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by simp [θ, Complex.norm_real, div_self hζ_norm_pos.ne']
  let zR : Fin 3 → ℝ := fun j ↦ (θ * u j).re
  have hzR_mem : zR ∈ dualHyperplane v_star := by
    rw [mem_dualHyperplane_iff, dotProduct]
    have hre : ∑ j : Fin 3, v_star j * (θ * u j).re = (θ * (vC ⬝ᵥ u)).re := by
      simp only [dotProduct, Finset.mul_sum]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show θ * (vC j * u j) = (v_star j : ℂ) * (θ * u j) by simp only [vC]; ring,
        Complex.re_ofReal_mul]
    rw [hre, horth, mul_zero, Complex.zero_re]
  have hzR_norm : ‖zR‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦
    (Real.norm_eq_abs _).le.trans <| (Complex.abs_re_le_norm _).trans <|
      by rw [norm_mul, hθ_norm, one_mul]; exact norm_le_pi_norm u j
  let B : Matrix (Fin 3) (Fin 3) ℝ := ((brunProd (w ++ w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ
  have hBzR_i₀ : (B *ᵥ zR) i₀ = ‖z‖ ^ 3 * ‖u‖ := by
    have hB_map : B.map Complex.ofReal = ACᵀ * ACᵀ * ACᵀ := by
      simp only [B, AC, A, brunProd_append, map_intCast_mul, transpose_mul, mul_assoc]
      ext r c; simp [Matrix.mul_apply]
    have hre_apply : (B *ᵥ zR) i₀ = (θ * ((B.map Complex.ofReal) *ᵥ u) i₀).re := by
      simp only [mulVec, dotProduct, zR, Matrix.map_apply, Finset.mul_sum]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show θ * ((B i₀ j : ℂ) * u j) = (B i₀ j : ℂ) * (θ * u j) by ring,
        Complex.re_ofReal_mul]
    have hAC_cu_u : (ACᵀ * ACᵀ * ACᵀ) *ᵥ u = (z ^ 3) • u := by
      rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hAC_u, mulVec_smul, hAC_u, smul_smul,
        mulVec_smul, hAC_u, smul_smul]; ring_nf
    rw [hre_apply, hB_map, hAC_cu_u, Pi.smul_apply, smul_eq_mul]
    have hθζ : θ * ζ = (‖ζ‖ : ℂ) := by
      simp only [θ]; rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ ζ) ζ, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq]; push_cast
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hζ_norm_pos.ne')
    change (θ * ζ).re = ‖z‖ ^ 3 * ‖u‖
    rw [hθζ, Complex.ofReal_re]; simp only [ζ, norm_mul, norm_pow, hu_norm_eq]
  have hnorm_B_le : ‖z‖ ^ 3 * ‖u‖ ≤ dualHyperplaneNorm B v_star * ‖u‖ :=
    calc ‖z‖ ^ 3 * ‖u‖ ≤ |‖z‖ ^ 3 * ‖u‖| := le_abs_self _
      _ = ‖(B *ᵥ zR) i₀‖ := by rw [hBzR_i₀, Real.norm_eq_abs]
      _ ≤ ‖B *ᵥ zR‖ := norm_le_pi_norm (B *ᵥ zR) i₀
      _ ≤ dualHyperplaneNorm B v_star * ‖zR‖ := norm_mulVec_le_dualHyperplaneNorm hzR_mem
      _ ≤ dualHyperplaneNorm B v_star * ‖u‖ :=
          mul_le_mul_of_nonneg_left hzR_norm (dualHyperplaneNorm_nonneg B v_star)
  have hcu_lt_one : ‖z‖ ^ 3 < 1 :=
    (le_of_mul_le_mul_right hnorm_B_le hu_norm_pos).trans_lt hdual_lt
  by_contra hge; push Not at hge
  exact hcu_lt_one.not_ge (one_le_pow₀ hge)

/-- **Pisot property (`IsNonnegPisot`) for primitive Brun products**. -/
theorem isNonnegPisot_brunProd_of_isPrimitive {w : List (Fin 3)}
    (hprim : (brunProd w).IsPrimitive) : IsNonnegPisot (brunProd w) :=
  isNonnegPisot_of_isPrimitive_of_norm_lt_one hprim (norm_lt_one_of_mem_spectrum_brunProd hprim)

/-- **Pisot matrix property (`Matrix.IsPisotMatrix`) for primitive Brun products**. -/
theorem isPisotMatrix_brunProd_of_isPrimitive {w : List (Fin 3)}
    (hprim : (brunProd w).IsPrimitive) : (brunProd w).IsPisotMatrix :=
  isPisotMatrix_of_isPrimitive_of_norm_lt_one hprim (norm_lt_one_of_mem_spectrum_brunProd hprim)

/-- **Pisot property of the Brun monoid**: for any finite word `w : List (Fin 3)`, `brunProd w`
is primitive if and only if `2` appears in `w`, and every primitive product satisfies both
`IsNonnegPisot` and `Matrix.IsPisotMatrix`. -/
theorem brun_primitive_iff_and_pisot (w : List (Fin 3)) :
    ((brunProd w).IsPrimitive ↔ (2 : Fin 3) ∈ w) ∧
      ((brunProd w).IsPrimitive →
        IsNonnegPisot (brunProd w) ∧ (brunProd w).IsPisotMatrix) :=
  ⟨brunProd_isPrimitive_iff w, fun hprim ↦
    ⟨isNonnegPisot_brunProd_of_isPrimitive hprim, isPisotMatrix_brunProd_of_isPrimitive hprim⟩⟩

/-- If `2 ∈ w`, then `brunProd (w ++ w ++ w ++ w ++ w ++ w ++ w)` is entrywise strictly positive.
-/
theorem isStrictlyPositive_brunProd_pow_seven_of_mem {w : List (Fin 3)} (hw : (2 : Fin 3) ∈ w) :
    (brunProd (w ++ w ++ w ++ w ++ w ++ w ++ w)).IsStrictlyPositive := by
  rw [isStrictlyPositive_iff]; intro r c
  have hpow4 : (brunProd w ^ 4).IsStrictlyPositive := isStrictlyPositive_brunProd_pow_four_of_mem hw
  let u : Fin 3 → ℤ := fun j ↦ (brunProd w ^ 4) j c
  have hu_pos : ∀ j, 0 < u j := fun j ↦ isStrictlyPositive_iff.mp hpow4 j c
  have hu_lvl : brunLevel u = 4 := brunLevel_eq_four_iff.mpr ⟨hu_pos 0, hu_pos 1, hu_pos 2⟩
  have hlvl : brunLevel (brunProd (w ++ w ++ w) *ᵥ u) = 4 :=
    le_antisymm (brunLevel_le_four _)
      (hu_lvl ▸ brunLevel_mulVec_brunProd_ge (w ++ w ++ w) fun j ↦ (hu_pos j).le)
  obtain ⟨h0, h1, h2⟩ := brunLevel_eq_four_iff.mp hlvl
  have hsplit : brunProd (w ++ w ++ w ++ w ++ w ++ w ++ w) =
      brunProd (w ++ w ++ w) * (brunProd w ^ 4) := by
    simp only [brunProd_append]
    rw [pow_succ', pow_succ', pow_succ', pow_one]; simp only [mul_assoc]
  have hrc : brunProd (w ++ w ++ w ++ w ++ w ++ w ++ w) r c =
      (brunProd (w ++ w ++ w) *ᵥ u) r := by
    rw [hsplit, Matrix.mul_apply]; rfl
  rw [hrc]; fin_cases r <;> assumption

/-- **Uniform `w^7` cylinder contraction**: for any `w : List (Fin 3)` containing `2`,
let `w_7 := w ++ w ++ w ++ w ++ w ++ w ++ w`. Then
`projSetNorm ((brunProd w_7).map Int.cast)ᵀ (wordDomain brunGL brunDomain w_7) < 1`. -/
theorem projSetNorm_transpose_brunProd_pow_seven_lt_one {w : List (Fin 3)} (hw : (2 : Fin 3) ∈ w) :
    projSetNorm ((brunProd (w ++ w ++ w ++ w ++ w ++ w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain brunGL brunDomain (w ++ w ++ w ++ w ++ w ++ w ++ w)) < 1 := by
  let w₃ := w ++ w ++ w
  let w₄ := w ++ w ++ w ++ w
  have hw₇_eq : w ++ w ++ w ++ w ++ w ++ w ++ w = w₃ ++ w₄ := by
    simp only [w₃, w₄, List.append_assoc]
  let ε : ℝ := ((2 : ℝ) ^ (7 * w.length))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine lt_of_le_of_lt
    ((projSetNorm_le_iff (sub_nonneg.mpr hε_le)).mpr fun p hp ↦ ?_) (by linarith)
  rw [hw₇_eq, wordDomain_append] at hp; obtain ⟨q, hq, rfl⟩ := hp
  have hmul_T : ((brunProd (w₃ ++ w₄)).map (Int.cast : ℤ → ℝ))ᵀ =
      ((brunProd w₄).map (Int.cast : ℤ → ℝ))ᵀ *
        ((wordGL brunGL w₃ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
    rw [coe_wordGL_brunGL, brunProd_append, map_intCast_mul, transpose_mul]
  rw [hw₇_eq, hmul_T]
  have hq_le_one := (projHyperplaneNorm_le_projSetNorm hq).trans
    (projSetNorm_transpose_brunProd_wordDomain_le_one w₄)
  have hstep_le : projHyperplaneNorm
      ((wordGL brunGL w₃ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
      (glIntAct (wordGL brunGL w₃) q) ≤ 1 - ε := by
    obtain ⟨q₀, hq₀, rfl⟩ := mem_wordDomain_iff.mp hq
    induction q₀ using Projectivization.ind with | h v₀ hv₀ =>
    obtain ⟨c, hc, μ_raw, hμ_raw_nn, ⟨m₀, hm₀_pos⟩, hcv₀⟩ :=
      (mk_mem_brunDomain_iff_barycentric hv₀).mp hq₀
    have hs_raw : 0 < ∑ j : Fin 3, μ_raw j :=
      Finset.sum_pos' (fun j _ ↦ hμ_raw_nn j) ⟨m₀, Finset.mem_univ m₀, hm₀_pos⟩
    let S := ∑ j : Fin 3, μ_raw j
    let μ₀ : Fin 3 → ℝ := fun j ↦ S⁻¹ * μ_raw j
    have hμ₀_nn : ∀ j, 0 ≤ μ₀ j := fun j ↦ mul_nonneg (inv_nonneg.mpr hs_raw.le) (hμ_raw_nn j)
    have hμ₀_sum : ∑ j : Fin 3, μ₀ j = 1 := by
      simp only [μ₀, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_raw.ne'
    let v_init : Fin 3 → ℝ := ∑ j : Fin 3, μ₀ j • brunRay j
    have hscale_v₀ : (S⁻¹ * c) • v₀ = v_init := by
      rw [← smul_smul, hcv₀, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    let u_end : Fin 3 → ℝ := ((brunProd w₄).map (Int.cast : ℤ → ℝ)) *ᵥ v_init
    let μ_end : Fin 3 → ℝ := ((brunBaryProd w₄).map (Int.cast : ℤ → ℝ)) *ᵥ μ₀
    have hμ_end_eq : brunBarycentric u_end = μ_end := by
      dsimp only [u_end, μ_end]
      rw [brunBarycentric_mulVec_brunProd, show brunBarycentric v_init = μ₀ from
        brunBarycentric_sum_smul_ray μ₀]
    have hpow4_eq : brunBaryProd w₄ = brunBaryProd w ^ 4 := by
      dsimp only [w₄]; simp only [brunBaryProd_append]
      rw [pow_succ', pow_succ', pow_succ', pow_one]; simp only [mul_assoc]
    have hpos4 := isStrictlyPositive_brunBaryProd_pow_four_of_mem hw
    have hμ_end_ge_one : ∀ j : Fin 3, 1 ≤ μ_end j := fun j ↦ by
      dsimp only [μ_end]; rw [mulVec, dotProduct, ← hμ₀_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : (1 : ℝ) ≤ (brunBaryProd w₄ j k : ℝ) := by
        rw [hpow4_eq]; exact_mod_cast isStrictlyPositive_iff.mp hpos4 j k
      simpa using mul_le_mul_of_nonneg_right h1 (hμ₀_nn k)
    have hsum_end : ∑ j : Fin 3, μ_end j ≤ (2 : ℝ) ^ (4 * w.length) := by
      have hw₄_len : w₄.length = 4 * w.length := by
        dsimp only [w₄]; simp only [List.length_append]; omega
      simpa [μ_end, hμ₀_sum, hw₄_len] using sum_mulVec_brunBaryProd_le w₄ hμ₀_nn
    have hstep_L : ∀ L : List (Fin 3), L.length ≤ 3 * w.length → L ≠ [] →
        let μ := brunBarycentric (((brunProd L).map (Int.cast : ℤ → ℝ)) *ᵥ u_end)
        (∀ j, 0 ≤ μ j) ∧ 0 < ∑ j, μ j ∧ ε * ∑ j, μ j ≤ μ 1 := fun L hL _ ↦ by
      rw [brunBarycentric_mulVec_brunProd, hμ_end_eq]
      have hlb : ∀ j, 1 ≤ (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_end) j :=
        le_mulVec_brunBaryProd L zero_le_one hμ_end_ge_one
      have hsum_L : ∑ j : Fin 3, (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_end) j ≤
          (2 : ℝ) ^ (7 * w.length) := by
        have hlen : (2 : ℝ) ^ L.length ≤ (2 : ℝ) ^ (3 * w.length) :=
          pow_le_pow_right₀ (by norm_num) hL
        calc ∑ j : Fin 3, (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_end) j
            ≤ (2 : ℝ) ^ L.length * ∑ j : Fin 3, μ_end j :=
              sum_mulVec_brunBaryProd_le L fun j ↦ zero_le_one.trans (hμ_end_ge_one j)
          _ ≤ (2 : ℝ) ^ (3 * w.length) * (2 : ℝ) ^ (4 * w.length) :=
              mul_le_mul hlen hsum_end (Finset.sum_nonneg fun j _ ↦ zero_le_one.trans
                (hμ_end_ge_one j)) (by positivity)
          _ = (2 : ℝ) ^ (7 * w.length) := by
              rw [← pow_add, show 3 * w.length + 4 * w.length = 7 * w.length by omega]
      refine ⟨fun j ↦ zero_le_one.trans (hlb j),
        Finset.sum_pos (fun j _ ↦ zero_lt_one.trans_le (hlb j)) Finset.univ_nonempty, ?_⟩
      calc ε * ∑ j : Fin 3, (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_end) j
          ≤ ε * (2 : ℝ) ^ (7 * w.length) := mul_le_mul_of_nonneg_left hsum_L hε_pos.le
        _ = 1 := inv_mul_cancel₀ (by positivity)
        _ ≤ (((brunBaryProd L).map (Int.cast : ℤ → ℝ)) *ᵥ μ_end) 1 := hlb 1
    rw [glIntAct_mk, glIntAct_mk, projHyperplaneNorm_mk, coe_wordGL_brunGL, coe_wordGL_brunGL,
      ← dualHyperplaneNorm_smul _ (mul_ne_zero (inv_ne_zero hs_raw.ne') hc),
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hscale_v₀]
    simpa [w₃, u_end] using dualHyperplaneNorm_transpose_brunProd_triple_le hw u_end hε_le
      hstep_L
  exact (projHyperplaneNorm_mul_transpose_le _ _ q).trans
    ((mul_le_mul hq_le_one hstep_le (projHyperplaneNorm_nonneg _ _) zero_le_one).trans
      (one_mul _).le)

private lemma brunProd_five_two_eq :
    brunProd [2, 2, 2, 2, 2] = Matrix.of ![![4, 2, 3], ![3, 1, 2], ![2, 1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- **Strict positivity of `brunProd [2, 2, 2, 2, 2]`**. -/
theorem isStrictlyPositive_brunProd_five_two :
    (brunProd [2, 2, 2, 2, 2]).IsStrictlyPositive := by
  rw [brunProd_five_two_eq, isStrictlyPositive_iff]
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma mulVec_brunProd_five_two (u : Fin 3 → ℝ) :
    ((brunProd [2, 2, 2, 2, 2]).map (Int.cast : ℤ → ℝ)) *ᵥ u =
      ![4 * u 0 + 2 * u 1 + 3 * u 2, 3 * u 0 + u 1 + 2 * u 2, 2 * u 0 + u 1 + u 2] := by
  rw [brunProd_five_two_eq]
  ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma mulVec_transpose_brunProd_five_two (z : Fin 3 → ℝ) :
    ((brunProd [2, 2, 2, 2, 2]).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z =
      ![4 * z 0 + 3 * z 1 + 2 * z 2, 2 * z 0 + z 1 + z 2, 3 * z 0 + 2 * z 1 + z 2] := by
  rw [brunProd_five_two_eq]
  ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma abs_le_of_pos_mul_eq {M w a b x y c N : ℝ} (hM : 0 < M)
    (heq : M * w = a * x + b * y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ N) (hy : |y| ≤ N) (hab : a + b ≤ c * M) : |w| ≤ c * N := by
  have hN : 0 ≤ N := (abs_nonneg x).trans hx
  have h1 : M * |w| ≤ (a + b) * N := by
    calc M * |w| = |M * w| := by rw [abs_mul, abs_of_pos hM]
      _ = |a * x + b * y| := by rw [heq]
      _ ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * N + b * N :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * N := (add_mul _ _ _).symm
  have h2 : M * |w| ≤ M * (c * N) :=
    h1.trans ((mul_le_mul_of_nonneg_right hab hN).trans_eq (by ring))
  exact le_of_mul_le_mul_left h2 hM

/-- **Strict contraction on `[2, 2, 2, 2, 2]`**: for `w = [2, 2, 2, 2, 2]`,
`projSetNorm ((brunProd w).map Int.cast)ᵀ (wordDomain brunGL brunDomain w) < 1`. -/
theorem projSetNorm_transpose_brunProd_five_two_lt_one :
    projSetNorm ((brunProd [2, 2, 2, 2, 2]).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain brunGL brunDomain [2, 2, 2, 2, 2]) < 1 := by
  refine lt_of_le_of_lt ((projSetNorm_le_iff (by norm_num : (0 : ℝ) ≤ 3 / 4)).mpr ?_)
    (by norm_num)
  intro p hp; obtain ⟨q, hq, rfl⟩ := mem_wordDomain_iff.mp hp
  induction q using Projectivization.ind with | h v₀ hv₀ =>
  obtain ⟨c, hc, μ₀, hμ₀_nn, ⟨i₀, hi₀_pos⟩, hcv₀⟩ := (mk_mem_brunDomain_iff_barycentric hv₀).mp hq
  have hs_raw : 0 < ∑ j : Fin 3, μ₀ j :=
    Finset.sum_pos' (fun j _ ↦ hμ₀_nn j) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  let S := ∑ j : Fin 3, μ₀ j
  let μ : Fin 3 → ℝ := fun j ↦ S⁻¹ * μ₀ j
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ mul_nonneg (inv_nonneg.mpr hs_raw.le) (hμ₀_nn j)
  have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
    rw [← Fin.sum_univ_three]; simp only [μ, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_raw.ne'
  let v_init : Fin 3 → ℝ := ∑ j : Fin 3, μ j • brunRay j
  have hscale_v₀ : (S⁻¹ * c) • v₀ = v_init := by
    rw [← smul_smul, hcv₀, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  rw [glIntAct_mk, projHyperplaneNorm_mk, coe_wordGL_brunGL,
    ← dualHyperplaneNorm_smul _ (mul_ne_zero (inv_ne_zero hs_raw.ne') hc),
    ← Matrix.mulVec_smul, hscale_v₀, dualHyperplaneNorm_le_iff (by norm_num)]
  intro z hz
  rw [mem_dualHyperplane_iff, dotProduct, Fin.sum_univ_three] at hz
  let P : ℝ := 4 + 2 * μ 1 + 5 * μ 2
  let Q : ℝ := 3 + μ 1 + 3 * μ 2
  let R : ℝ := 2 + μ 1 + 2 * μ 2
  have hR_pos : 0 < R := by linarith [hμ_nn 1, hμ_nn 2]
  have hQ_pos : 0 < Q := by linarith [hμ_nn 1, hμ_nn 2]
  have hPQR : P * z 0 + Q * z 1 + R * z 2 = 0 := by
    rw [mulVec_brunProd_five_two] at hz
    dsimp only [v_init] at hz
    rw [sum_smul_brunRay] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hμ_sum] at hz
    dsimp only [P, Q, R]; linear_combination hz
  have hz0 : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0
  have hz1 : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1
  have hz2 : |z 2| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2
  rw [mulVec_transpose_brunProd_five_two]
  have hb0 : |4 * z 0 + 3 * z 1 + 2 * z 2| ≤ (3 / 4 : ℝ) * ‖z‖ :=
    abs_le_of_pos_mul_eq hR_pos
      (by dsimp only [P, Q, R] at hPQR ⊢; linear_combination 2 * hPQR :
        R * (4 * z 0 + 3 * z 1 + 2 * z 2) = (2 * μ 2) * (-z 0) + μ 1 * z 1)
      (by linarith [hμ_nn 2]) (hμ_nn 1) ((abs_neg _).trans_le hz0) hz1
      (by dsimp only [R]; linarith [hμ_nn 0, hμ_nn 1, hμ_nn 2, hμ_sum])
  have hb1 : |2 * z 0 + z 1 + z 2| ≤ (3 / 4 : ℝ) * ‖z‖ :=
    abs_le_of_pos_mul_eq hR_pos
      (by dsimp only [P, Q, R] at hPQR ⊢; linear_combination hPQR :
        R * (2 * z 0 + z 1 + z 2) = μ 2 * (-z 0) + (1 + μ 2) * (-z 1))
      (hμ_nn 2) (by linarith [hμ_nn 2]) ((abs_neg _).trans_le hz0) ((abs_neg _).trans_le hz1)
      (by dsimp only [R]; linarith [hμ_nn 0, hμ_nn 1, hμ_nn 2, hμ_sum])
  have hb2 : |3 * z 0 + 2 * z 1 + z 2| ≤ (3 / 4 : ℝ) * ‖z‖ :=
    abs_le_of_pos_mul_eq hQ_pos
      (by dsimp only [P, Q, R] at hPQR ⊢; linear_combination 2 * hPQR - z 0 * hμ_sum :
        Q * (3 * z 0 + 2 * z 1 + z 2) = μ 0 * z 0 + (1 + μ 1 + μ 2) * (-z 2))
      (hμ_nn 0) (by linarith [hμ_nn 1, hμ_nn 2]) hz0 ((abs_neg _).trans_le hz2)
      (by dsimp only [Q]; linarith [hμ_nn 0, hμ_nn 1, hμ_nn 2, hμ_sum])
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg z))).mpr fun r ↦ ?_
  rw [Real.norm_eq_abs]; fin_cases r
  · simpa using hb0
  · simpa using hb1
  · simpa using hb2

/-- Shift-cocycle non-expansion corollary for Brun matrices: for all `n : ℕ` and `x : ℕ → Fin 3`,
`projSetNorm ((matCocycle brunGL n x).map Int.cast)ᵀ (cocycleDomain brunGL brunDomain n x) ≤ 1`.
-/
theorem projSetNorm_transpose_matCocycle_brun_le_one (n : ℕ) (x : ℕ → Fin 3) :
    projSetNorm
      (((matCocycle brunGL n x : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ))ᵀ)
      (cocycleDomain brunGL brunDomain n x) ≤ 1 := by
  rw [matCocycle_eq_wordGL, coe_wordGL_brunGL, cocycleDomain_eq_wordDomain]
  exact projSetNorm_transpose_brunProd_wordDomain_le_one _

end PisotTheorem

end Papers.arxiv_1506_03692
