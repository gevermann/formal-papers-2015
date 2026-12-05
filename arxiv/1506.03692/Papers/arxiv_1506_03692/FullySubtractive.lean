module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_1506_03692.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Pisot Property and Projective Dynamics for Fully Subtractive (Arnoux-Rauzy) Matrices

Formalization of Sections 1, 2, and 4 of `arXiv:1506.03692v1` (*Some monoids of Pisot matrices* by
Artur Avila and Vincent Delecroix) for the `d`-dimensional fully subtractive algorithm (`d ≥ 2`):
1. **Simplicial Rays, Barycentric Isomorphism, and Adapted Domain**: `fullySubtractiveRay`,
   `mulVec_fullySubtractiveMatrix_ray`, `fullySubtractiveBarycentric`,
   `fullySubtractiveDomain`, facet inequalities, and
   `isAdapted_fullySubtractiveDomain`.
2. **Continued Fraction Map, Disjointness, and Line 176 Counterexamples**:
   `fullySubtractiveCFVec`, `mulVec_inv_fullySubtractiveGL`, open cylinder
   disjointness, `[3 : 4 : 4]` non-partition witness, and the three line 176 counterexamples.
3. **Stochastic Hyperplane Representation, Contraction, and Pisot Theorem**:
   `fullySubtractiveStochastic`, `‖B^{(k)}‖_D ≤ 1`, uniform strict contraction
   `‖B^{(w ++ w)}‖_{D^{(w ++ w)}} < 1`, and `fullySubtractive_primitive_iff_and_pisot`.

## Main declarations

* `fullySubtractiveRay`, `mulVec_fullySubtractiveMatrix_ray`,
  `fullySubtractiveBarycentric`, `sum_fullySubtractiveBarycentric_smul_ray`,
  `fullySubtractiveBarycentric_sum_smul_ray`, `fullySubtractiveBarycentricEquiv`.
* `fullySubtractiveDomain`, `mk_mem_fullySubtractiveDomain_iff`,
  `mk_mem_fullySubtractiveDomain_three_iff`,
  `isAdapted_fullySubtractiveDomain`.
* `fullySubtractiveCFVec`, `mulVec_inv_fullySubtractiveGL`,
  `pairwise_disjoint_image_interior_fullySubtractiveDomain`,
  `fullySubtractiveDomain_three_not_subset_iUnion`,
  `fullySubtractiveStrictTriangleSet`,
  `not_isClosed_fullySubtractiveStrictTriangleSet`,
  `fullySubtractiveUnguardedSet`,
  `not_image_subset_fullySubtractiveUnguardedSet`,
  `dualHyperplaneNorm_fullySubtractive_five_counterexample`.
* `fullySubtractiveStochastic`, `fullySubtractiveStochastic_mem_rowStochastic`,
  `mulVec_transpose_fullySubtractiveMatrix_eq_stochastic`,
  `projSetNorm_transpose_fullySubtractive_le_one`,
  `isStrictlyPositive_fullySubtractiveProd_of_forall_mem`,
  `projSetNorm_transpose_fullySubtractiveProd_append_lt_one`,
  `fullySubtractiveProd_isPrimitive_iff`,
  `isNonnegPisot_fullySubtractiveProd_of_isPrimitive`,
  `isPisotMatrix_fullySubtractiveProd_of_isPrimitive`,
  `fullySubtractive_primitive_iff_and_pisot`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 1 (Theorem 1, lines 71-75), Section 2 (lines 176-186, 238-240),
  and Section 4 (lines 309-349).

## Formalization notes

In Section 2 (line 176) of `arXiv:1506.03692v1`,
`D_{FS, d} = {(x_1, ..., x_d) ∈ ℙ(ℝ₊^d) : ∀ i, j, k, x_i < x_j + x_k}` uses `<` (not closed, so not
`closure (interior ...)`), omits `j ≠ k` (allowing `j = k` breaks forward invariance on
`[1 : 2 : 2]`), and writes `x_i ≤ x_j + x_k` for general `d` instead of Section 4's convex hull of
`ℝ₊ f_i` (line 313, `(d - 2) x_i ≤ ∑_{j ≠ i} x_j`); for `d = 5`, `![6, 6, 6, 11, 11]` satisfies
`x_i < x_j + x_k` (`j ≠ k`) yet `‖(A_{FS, 5}^{(1)})ᵀ‖_v ≥ 15 / 11`.
-/

public section

namespace Papers.arxiv_1506_03692

open Matrix Polynomial Projectivization Set Topology
open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Operator

/-! ### 1. Simplicial rays and barycentric coordinates -/


section RaysAndBarycentric

private lemma map_intCast_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

/-- The `i`-th extreme ray vector `f_i = e - e_i : Fin d → ℝ` (`0` at `i` and `1` elsewhere). -/
def fullySubtractiveRay {d : ℕ} (i : Fin d) : Fin d → ℝ := fun j ↦ if j = i then 0 else 1
theorem fullySubtractiveRay_def {d : ℕ} (i : Fin d) :
    fullySubtractiveRay i = fun j ↦ if j = i then 0 else 1 := by rfl
@[simp, grind =] theorem fullySubtractiveRay_apply {d : ℕ} (i j : Fin d) :
    fullySubtractiveRay i j = if j = i then 0 else 1 := by rfl
theorem fullySubtractiveRay_nonneg {d : ℕ} (i j : Fin d) : 0 ≤ fullySubtractiveRay i j := by
  rw [fullySubtractiveRay_apply]; split_ifs <;> norm_num

/-- Coordinate evaluation of `∑ i, μ i • fullySubtractiveRay i`. -/
theorem sum_smul_fullySubtractiveRay_apply {d : ℕ} (μ : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, μ i • fullySubtractiveRay i) j = (∑ i : Fin d, μ i) - μ j := by
  rw [Finset.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∑ i ∈ Finset.univ.erase j, (μ i • fullySubtractiveRay i) j =
      ∑ i ∈ Finset.univ.erase j, μ i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]
  rw [herase]; simp only [Pi.smul_apply, fullySubtractiveRay_apply, ↓reduceIte, smul_eq_mul,
    mul_zero, zero_add]; linarith [Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j)]

private lemma ray_combo_pos {d : ℕ} (hd : 2 ≤ d) {μ : Fin d → ℝ} (hμ : ∀ i, 0 < μ i) (j : Fin d) :
    0 < (∑ i : Fin d, μ i • fullySubtractiveRay i) j := by
  have _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨k, hkj⟩ := exists_ne j; rw [Finset.sum_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (hμ m).le (fullySubtractiveRay_nonneg m j))
    ⟨k, Finset.mem_univ k, ?_⟩
  rw [Pi.smul_apply, fullySubtractiveRay_apply, smul_eq_mul]
  split_ifs with hjk; exacts [(hkj hjk.symm).elim, mul_pos (hμ k) zero_lt_one]

/-- Coordinate formula for `fullySubtractiveMatrix d k *ᵥ x`. -/
theorem mulVec_fullySubtractiveMatrix_apply {d : ℕ} (k : Fin d) (x : Fin d → ℝ) (i : Fin d) :
    (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ x) i =
      if i = k then x k else x i + x k := by
  rw [mulVec, dotProduct]; by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [hji, hji.symm]
    · simp
  · simp only [hik, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset (Fin d)))]
    · rw [Finset.sum_pair hik]; simp [hik]
    · intro j _ hj; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.2, Ne.symm hj.1]

/-- Action of `fullySubtractiveMatrix d k` on `fullySubtractiveRay m`. -/
theorem mulVec_fullySubtractiveMatrix_ray {d : ℕ} (k m : Fin d) :
    ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ fullySubtractiveRay m =
      if m = k then fullySubtractiveRay k else fullySubtractiveRay k + fullySubtractiveRay m := by
  ext i; rw [mulVec_fullySubtractiveMatrix_apply]; by_cases hmk : m = k
  · subst hmk; by_cases hik : i = m <;> simp [hik]
  · by_cases hik : i = k; · simp [hmk, Ne.symm hmk, hik]
    by_cases him : i = m <;> simp [hmk, Ne.symm hmk, hik, him]

/-- Barycentric coordinate map `μ_i(v) = (d - 1)⁻¹ * (∑ j, v j) - v i` on `Fin d → ℝ`. -/
noncomputable def fullySubtractiveBarycentric {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ((d : ℝ) - 1)⁻¹ * (∑ j : Fin d, v j) - v i
theorem fullySubtractiveBarycentric_def {d : ℕ} (v : Fin d → ℝ) :
    fullySubtractiveBarycentric v =
      fun i ↦ ((d : ℝ) - 1)⁻¹ * (∑ j : Fin d, v j) - v i := by rfl
@[simp, grind =] theorem fullySubtractiveBarycentric_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    fullySubtractiveBarycentric v i =
      ((d : ℝ) - 1)⁻¹ * (∑ j : Fin d, v j) - v i := by rfl

private lemma sub_one_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.mpr hd]

/-- For `2 ≤ d`, `∑ i, fullySubtractiveBarycentric v i = ((d : ℝ) - 1)⁻¹ * ∑ j, v j`. -/
theorem sum_fullySubtractiveBarycentric {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) :
    ∑ i : Fin d, fullySubtractiveBarycentric v i = ((d : ℝ) - 1)⁻¹ * ∑ j : Fin d, v j := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hd).ne'
  simp only [fullySubtractiveBarycentric_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd1]; ring

/-- Reconstruction `∑ i, fullySubtractiveBarycentric v i • fullySubtractiveRay i = v` (`2 ≤ d`). -/
theorem sum_fullySubtractiveBarycentric_smul_ray {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) :
    ∑ i : Fin d, fullySubtractiveBarycentric v i • fullySubtractiveRay i = v := by
  ext j; rw [sum_smul_fullySubtractiveRay_apply, sum_fullySubtractiveBarycentric hd,
    fullySubtractiveBarycentric_apply]; ring

/-- Recovery `fullySubtractiveBarycentric (∑ i, μ i • fullySubtractiveRay i) = μ` (`2 ≤ d`). -/
@[simp] theorem fullySubtractiveBarycentric_sum_smul_ray {d : ℕ} (hd : 2 ≤ d) (μ : Fin d → ℝ) :
    fullySubtractiveBarycentric (∑ i : Fin d, μ i • fullySubtractiveRay i) = μ := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hd).ne'
  ext i; have hsum : ∑ j : Fin d, (∑ k : Fin d, μ k • fullySubtractiveRay k) j =
      ((d : ℝ) - 1) * ∑ k : Fin d, μ k := by
    simp only [sum_smul_fullySubtractiveRay_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [fullySubtractiveBarycentric_apply, hsum, sum_smul_fullySubtractiveRay_apply]
  field_simp [hd1]; ring

/-- Continuous linear isomorphism `(Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)` (`2 ≤ d`) via
`fullySubtractiveBarycentric`. -/
noncomputable def fullySubtractiveBarycentricEquiv {d : ℕ} (hd : 2 ≤ d) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toFun := fullySubtractiveBarycentric
  map_add' x y := by
    ext i; simp only [fullySubtractiveBarycentric_apply, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c x := by
    ext i; simp only [fullySubtractiveBarycentric_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]; ring
  invFun μ := ∑ i : Fin d, μ i • fullySubtractiveRay i
  left_inv := sum_fullySubtractiveBarycentric_smul_ray hd
  right_inv := fullySubtractiveBarycentric_sum_smul_ray hd
  continuous_toFun := by unfold fullySubtractiveBarycentric; fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem fullySubtractiveBarycentricEquiv_apply {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) :
    fullySubtractiveBarycentricEquiv hd v = fullySubtractiveBarycentric v := by rfl
@[simp] theorem fullySubtractiveBarycentricEquiv_symm_apply {d : ℕ} (hd : 2 ≤ d) (μ : Fin d → ℝ) :
    (fullySubtractiveBarycentricEquiv hd).symm μ =
      ∑ i : Fin d, μ i • fullySubtractiveRay i := by rfl

private lemma mulVec_transpose_fullySubtractiveMatrix_apply {d : ℕ} (k : Fin d) (μ : Fin d → ℝ)
    (m : Fin d) :
    (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ μ) m =
      if m = k then ∑ j : Fin d, μ j else μ m := by
  rw [mulVec, dotProduct]; by_cases hmk : m = k; · subst hmk; simp
  simp only [hmk, ↓reduceIte, transpose_apply, map_apply, fullySubtractiveMatrix_apply, false_or]
  rw [Finset.sum_eq_single m]; · simp
  · intro j _ hjm; simp [hjm]
  · simp

/-- In barycentric coordinates (`2 ≤ d`), `fullySubtractiveMatrix d k` acts by its transpose.
-/
theorem fullySubtractiveBarycentric_mulVec_fullySubtractiveMatrix {d : ℕ} (hd : 2 ≤ d)
    (k : Fin d) (v : Fin d → ℝ) :
    fullySubtractiveBarycentric (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ v) =
      ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ fullySubtractiveBarycentric v := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hd).ne'
  set w := ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ v
  have hsum_w : ∑ j : Fin d, w j = (∑ j : Fin d, v j) + ((d : ℝ) - 1) * v k := by
    have h1 := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)).symm
    have hk : w k = v k := by simp [w, mulVec_fullySubtractiveMatrix_apply]
    have h2 : ∑ j ∈ Finset.univ.erase k, w j = ∑ j ∈ Finset.univ.erase k, (v j + v k) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [w, mulVec_fullySubtractiveMatrix_apply, Finset.ne_of_mem_erase hj]
    have hcard : ((Finset.univ.erase k).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at h2
    linarith [Finset.add_sum_erase Finset.univ v (Finset.mem_univ k)]
  ext m; rw [fullySubtractiveBarycentric_apply, hsum_w,
    mulVec_transpose_fullySubtractiveMatrix_apply, sum_fullySubtractiveBarycentric hd]
  by_cases hmk : m = k
  · subst hmk; simp only [w, mulVec_fullySubtractiveMatrix_apply, ↓reduceIte]
    field_simp [hd1]; ring
  · simp only [w, mulVec_fullySubtractiveMatrix_apply, hmk, ↓reduceIte,
      fullySubtractiveBarycentric_apply]; field_simp [hd1]; ring

private lemma fullySubtractiveBarycentric_mulVec_prod {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d))
    (v : Fin d → ℝ) :
    fullySubtractiveBarycentric (((fullySubtractiveProd d w).map (Int.cast : ℤ → ℝ)) *ᵥ v) =
      ((fullySubtractiveProd d w.reverse).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ
        fullySubtractiveBarycentric v := by
  induction w generalizing v with
  | nil => rw [List.reverse_nil, fullySubtractiveProd_nil, map_intCast_one, transpose_one,
      one_mulVec, one_mulVec]
  | cons k w' ih =>
    have hrev : ((fullySubtractiveProd d (k :: w').reverse).map (Int.cast : ℤ → ℝ))ᵀ =
        ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *
          ((fullySubtractiveProd d w'.reverse).map (Int.cast : ℤ → ℝ))ᵀ := by
      rw [List.reverse_cons, fullySubtractiveProd_append, fullySubtractiveProd_cons,
        fullySubtractiveProd_nil, mul_one, map_intCast_mul, transpose_mul]
    rw [fullySubtractiveProd_cons, map_intCast_mul, ← mulVec_mulVec,
      fullySubtractiveBarycentric_mulVec_fullySubtractiveMatrix hd k, ih, hrev, mulVec_mulVec]

end RaysAndBarycentric


/-! ### 2. Projective simplicial domain `D_{FS, d}` and adaptedness -/


section FullySubtractiveDomain

/-- The fully subtractive projective simplicial domain `D_{FS, d} ⊆ ℙ ℝ (Fin d → ℝ)`, defined as
the projectivization of the convex cone generated by `fullySubtractiveRay i`. -/
noncomputable def fullySubtractiveDomain (d : ℕ) : Set (ℙ ℝ (Fin d → ℝ)) :=
  Projectivization.mk' ℝ '' {v : {v : Fin d → ℝ // v ≠ 0} |
    ∃ μ : Fin d → ℝ, (∀ i, 0 ≤ μ i) ∧ (∃ i, 0 < μ i) ∧
      (v : Fin d → ℝ) = ∑ i, μ i • fullySubtractiveRay i}

theorem fullySubtractiveDomain_def (d : ℕ) :
    fullySubtractiveDomain d = Projectivization.mk' ℝ '' {v : {v : Fin d → ℝ // v ≠ 0} |
      ∃ μ : Fin d → ℝ, (∀ i, 0 ≤ μ i) ∧ (∃ i, 0 < μ i) ∧
        (v : Fin d → ℝ) = ∑ i, μ i • fullySubtractiveRay i} := by rfl

/-- Barycentric membership criterion for `fullySubtractiveDomain d`. -/
theorem mk_mem_fullySubtractiveDomain_iff_barycentric {d : ℕ} {v : Fin d → ℝ} {hv : v ≠ 0} :
    Projectivization.mk ℝ v hv ∈ fullySubtractiveDomain d ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ μ : Fin d → ℝ, (∀ i, 0 ≤ μ i) ∧ (∃ i, 0 < μ i) ∧
        c • v = ∑ i, μ i • fullySubtractiveRay i := by
  rw [fullySubtractiveDomain_def, Set.mem_image]
  refine ⟨fun ⟨⟨w, hw⟩, ⟨μ, hμ0, hμpos, hw_eq⟩, hmk⟩ ↦ ?_, fun ⟨c, hc, μ, hμ0, hμpos, hcv⟩ ↦
    ⟨⟨c • v, smul_ne_zero hc hv⟩, ⟨μ, hμ0, hμpos, hcv⟩,
      by rw [mk'_eq_mk, mk_eq_mk_iff']; exact ⟨c, rfl⟩⟩⟩
  rw [mk'_eq_mk, mk_eq_mk_iff'] at hmk; obtain ⟨c, rfl⟩ := hmk
  exact ⟨c, fun hc0 ↦ hw (by simp [hc0]), μ, hμ0, hμpos, hw_eq⟩

private lemma barycentric_nonneg_iff_coord {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℝ) :
    (∀ i : Fin d, 0 ≤ fullySubtractiveBarycentric w i) ↔
      (∀ i : Fin d, 0 ≤ w i) ∧
        ∀ i : Fin d, ((d : ℝ) - 2) * w i ≤ ∑ j ∈ Finset.univ.erase i, w j := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.mpr hd]
  refine ⟨fun hμ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun ⟨_, hfacet⟩ i ↦ ?_⟩
  · rw [← sum_fullySubtractiveBarycentric_smul_ray hd w, Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ k) (fullySubtractiveRay_nonneg k j)
  · have hi := hμ i; rw [fullySubtractiveBarycentric_apply, sub_nonneg,
      le_inv_mul_iff₀ hd1] at hi; linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
  · rw [fullySubtractiveBarycentric_apply, sub_nonneg, le_inv_mul_iff₀ hd1]
    linarith [hfacet i, Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]

private lemma barycentric_pos_iff_coord {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℝ) :
    (∀ i : Fin d, 0 < fullySubtractiveBarycentric w i) ↔
      (∀ i : Fin d, 0 < w i) ∧
        ∀ i : Fin d, ((d : ℝ) - 2) * w i < ∑ j ∈ Finset.univ.erase i, w j := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (d : ℝ) from Nat.ofNat_le_cast.mpr hd]
  refine ⟨fun hμ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun ⟨_, hfacet⟩ i ↦ ?_⟩
  · rw [← sum_fullySubtractiveBarycentric_smul_ray hd w]; exact ray_combo_pos hd hμ j
  · have hi := hμ i; rw [fullySubtractiveBarycentric_apply, sub_pos,
      lt_inv_mul_iff₀ hd1] at hi; linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
  · rw [fullySubtractiveBarycentric_apply, sub_pos, lt_inv_mul_iff₀ hd1]
    linarith [hfacet i, Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]

/-- **Coordinate characterization of `fullySubtractiveDomain d`** (`2 ≤ d`). -/
theorem mk_mem_fullySubtractiveDomain_iff {d : ℕ} (hd : 2 ≤ d) {v : Fin d → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ fullySubtractiveDomain d ↔
      ∃ c : ℝ, c ≠ 0 ∧ (∀ i : Fin d, 0 ≤ (c • v) i) ∧
        ∀ i : Fin d, ((d : ℝ) - 2) * (c • v) i ≤ ∑ j ∈ Finset.univ.erase i, (c • v) j := by
  rw [mk_mem_fullySubtractiveDomain_iff_barycentric]
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  rw [← barycentric_nonneg_iff_coord hd (c • v)]
  refine ⟨fun ⟨μ, hμ0, _, hcv⟩ ↦ by rwa [hcv, fullySubtractiveBarycentric_sum_smul_ray hd],
    fun hμ0 ↦ ⟨fullySubtractiveBarycentric (c • v), hμ0, ?_,
      (sum_fullySubtractiveBarycentric_smul_ray hd (c • v)).symm⟩⟩
  by_contra hall; push Not at hall
  exact smul_ne_zero hc hv (by rw [← sum_fullySubtractiveBarycentric_smul_ray hd (c • v),
    show fullySubtractiveBarycentric (c • v) = 0 from
      funext fun i ↦ le_antisymm (hall i) (hμ0 i)]; simp)

private lemma fin_three_sum_erase (u : Fin 3 → ℝ) {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) : ∑ m ∈ Finset.univ.erase i, u m = u j + u k := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

private lemma fin_three_facet_le_iff (u : Fin 3 → ℝ) :
    (∀ i : Fin 3, ((3 : ℝ) - 2) * u i ≤ ∑ j ∈ Finset.univ.erase i, u j) ↔
      ∀ i : Fin 3, ∀ j ≠ i, ∀ k ≠ i, j ≠ k → u i ≤ u j + u k := by
  simp only [show ((3 : ℝ) - 2) = 1 by norm_num, one_mul]
  refine ⟨fun h i j hji k hki hjk ↦ fin_three_sum_erase u hji hki hjk ▸ h i, fun h i ↦ ?_⟩
  fin_cases i <;> [exact (fin_three_sum_erase u (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide)).symm ▸ h 0 1 (by decide) 2 (by decide) (by decide);
    exact (fin_three_sum_erase u (i := 1) (j := 0) (k := 2) (by decide)
    (by decide) (by decide)).symm ▸ h 1 0 (by decide) 2 (by decide) (by decide);
    exact (fin_three_sum_erase u (i := 2) (j := 0) (k := 1) (by decide)
    (by decide) (by decide)).symm ▸ h 2 0 (by decide) 1 (by decide) (by decide)]

private lemma fin_three_facet_lt_iff (u : Fin 3 → ℝ) :
    (∀ i : Fin 3, ((3 : ℝ) - 2) * u i < ∑ j ∈ Finset.univ.erase i, u j) ↔
      ∀ i : Fin 3, ∀ j ≠ i, ∀ k ≠ i, j ≠ k → u i < u j + u k := by
  simp only [show ((3 : ℝ) - 2) = 1 by norm_num, one_mul]
  refine ⟨fun h i j hji k hki hjk ↦ fin_three_sum_erase u hji hki hjk ▸ h i, fun h i ↦ ?_⟩
  fin_cases i <;> [exact (fin_three_sum_erase u (i := 0) (j := 1) (k := 2) (by decide)
    (by decide) (by decide)).symm ▸ h 0 1 (by decide) 2 (by decide) (by decide);
    exact (fin_three_sum_erase u (i := 1) (j := 0) (k := 2) (by decide)
    (by decide) (by decide)).symm ▸ h 1 0 (by decide) 2 (by decide) (by decide);
    exact (fin_three_sum_erase u (i := 2) (j := 0) (k := 1) (by decide)
    (by decide) (by decide)).symm ▸ h 2 0 (by decide) 1 (by decide) (by decide)]

/-- **Three-dimensional triangle-inequality characterization of `fullySubtractiveDomain 3`**. -/
theorem mk_mem_fullySubtractiveDomain_three_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ fullySubtractiveDomain 3 ↔
      ∃ c : ℝ, c ≠ 0 ∧ (∀ i : Fin 3, 0 ≤ (c • v) i) ∧
        ∀ i : Fin 3, ∀ j ≠ i, ∀ k ≠ i, j ≠ k → (c • v) i ≤ (c • v) j + (c • v) k := by
  rw [mk_mem_fullySubtractiveDomain_iff (by decide)]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ fin_three_facet_le_iff (c • v)

private noncomputable def nonzeroHomeomorph {d : ℕ} (hd : 2 ≤ d) :
    {v : Fin d → ℝ // v ≠ 0} ≃ₜ {μ : Fin d → ℝ // μ ≠ 0} where
  toFun v := ⟨fullySubtractiveBarycentricEquiv hd v.1,
    (map_ne_zero_iff _ (fullySubtractiveBarycentricEquiv hd).injective).mpr v.2⟩
  invFun μ := ⟨(fullySubtractiveBarycentricEquiv hd).symm μ.1,
    (map_ne_zero_iff _ (fullySubtractiveBarycentricEquiv hd).symm.injective).mpr μ.2⟩
  left_inv v := Subtype.ext ((fullySubtractiveBarycentricEquiv hd).left_inv v.1)
  right_inv μ := Subtype.ext ((fullySubtractiveBarycentricEquiv hd).right_inv μ.1)
  continuous_toFun := ((fullySubtractiveBarycentricEquiv hd).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((fullySubtractiveBarycentricEquiv hd).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

private def orthantUnion (d : ℕ) : Set {μ : Fin d → ℝ // μ ≠ 0} :=
  {μ | (∀ i, 0 ≤ μ.1 i) ∨ (∀ i, μ.1 i ≤ 0)}
private def openOrthantUnion (d : ℕ) : Set {μ : Fin d → ℝ // μ ≠ 0} :=
  {μ | (∀ i, 0 < μ.1 i) ∨ (∀ i, μ.1 i < 0)}

private lemma isOpen_openOrthantUnion (d : ℕ) : IsOpen (openOrthantUnion d) := by
  have h1 : IsOpen {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, 0 < μ.1 i} := by
    rw [show {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, 0 < μ.1 i} = ⋂ i, {μ | 0 < μ.1 i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have h2 : IsOpen {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, μ.1 i < 0} := by
    rw [show {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, μ.1 i < 0} = ⋂ i, {μ | μ.1 i < 0} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact h1.union h2

private lemma isClosed_orthantUnion (d : ℕ) : IsClosed (orthantUnion d) := by
  have h1 : IsClosed {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, 0 ≤ μ.1 i} := by
    rw [show {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, 0 ≤ μ.1 i} = ⋂ i, {μ | 0 ≤ μ.1 i} by ext; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have h2 : IsClosed {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, μ.1 i ≤ 0} := by
    rw [show {μ : {μ : Fin d → ℝ // μ ≠ 0} | ∀ i, μ.1 i ≤ 0} = ⋂ i, {μ | μ.1 i ≤ 0} by ext; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact h1.union h2

private lemma interior_orthantUnion_eq (d : ℕ) :
    interior (orthantUnion d) = openOrthantUnion d := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (interior_maximal
    (fun _ h ↦ h.elim (fun p ↦ Or.inl fun i ↦ (p i).le) (fun n ↦ Or.inr fun i ↦ (n i).le))
    (isOpen_openOrthantUnion d))
  have hmem : μ ∈ orthantUnion d := interior_subset hμ
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hμ
  obtain ⟨δ, hδ, hball⟩ := hμ; obtain ⟨i₁, hi₁_ne⟩ := Function.ne_iff.mp μ.2; classical
  have hstep : ∀ (s : ℝ), |s| < δ → (0 < μ.1 i₁ ∧ s < 0 ∨ μ.1 i₁ < 0 ∧ 0 < s) →
      ∀ i₀ : Fin d, μ.1 i₀ ≠ 0 := fun s hs hsign i₀ hi₀ ↦ by
    have hne : i₁ ≠ i₀ := fun h ↦ by
      rw [h, hi₀] at hsign; rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl 0 h1
    let y : Fin d → ℝ := Function.update μ.1 i₀ s
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₁; simp only [y, Function.update_of_ne hne, Pi.zero_apply] at this
      rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hdist : dist (⟨y, hy_ne⟩ : {x : Fin d → ℝ // x ≠ 0}) μ < δ := by
      rw [Subtype.dist_eq, dist_pi_lt_iff hδ]; intro j; by_cases hj : j = i₀
      · subst hj; simpa [y, hi₀, dist_zero_right, Real.norm_eq_abs] using hs
      · simp [y, hj, hδ]
    rcases hball hdist with hp | hn
    · have h0 := hp i₀; have h1 := hp i₁
      dsimp only [y] at h0 h1; simp only [Function.update_self, Function.update_of_ne hne] at h0 h1
      rcases hsign with ⟨_, h2⟩ | ⟨h1', _⟩ <;> linarith
    · have h0 := hn i₀; have h1 := hn i₁
      dsimp only [y] at h0 h1; simp only [Function.update_self, Function.update_of_ne hne] at h0 h1
      rcases hsign with ⟨h1', _⟩ | ⟨_, h2⟩ <;> linarith
  rcases hmem with hp | hn
  · exact Or.inl fun i₀ ↦ lt_of_le_of_ne (hp i₀) (hstep (-(δ / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      (Or.inl ⟨lt_of_le_of_ne (hp i₁) (Ne.symm hi₁_ne), neg_lt_zero.mpr (half_pos hδ)⟩) i₀).symm
  · exact Or.inr fun i₀ ↦ lt_of_le_of_ne (hn i₀) (hstep (δ / 2)
      (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      (Or.inr ⟨lt_of_le_of_ne (hn i₁) hi₁_ne, half_pos hδ⟩) i₀)

private lemma closure_openOrthantUnion_eq {d : ℕ} (hd : 2 ≤ d) :
    closure (openOrthantUnion d) = orthantUnion d := by
  refine Subset.antisymm (closure_minimal
    (fun _ h ↦ h.elim (fun p ↦ Or.inl fun i ↦ (p i).le) (fun n ↦ Or.inr fun i ↦ (n i).le))
    (isClosed_orthantUnion d)) (fun μ hμ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  let i₀ : Fin d := ⟨0, by omega⟩; have hδ : 0 < ε / 2 := half_pos hε
  rcases hμ with hp | hn
  · let w : Fin d → ℝ := fun i ↦ μ.1 i + ε / 2
    refine ⟨⟨w, fun h0 ↦ (add_pos_of_nonneg_of_pos (hp i₀) hδ).ne' (congrFun h0 i₀)⟩,
      Or.inl fun i ↦ add_pos_of_nonneg_of_pos (hp i) hδ, ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_pi_lt_iff hε]; intro i
    rw [dist_eq_norm, Real.norm_eq_abs]; dsimp only [w]
    simpa [abs_of_pos hδ] using half_lt_self hε
  · let w : Fin d → ℝ := fun i ↦ μ.1 i - ε / 2
    refine ⟨⟨w, fun h0 ↦ (sub_lt_zero.mpr (by linarith [hn i₀])).ne (congrFun h0 i₀)⟩,
      Or.inr fun i ↦ sub_lt_zero.mpr (by linarith [hn i]), ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_pi_lt_iff hε]; intro i
    rw [dist_eq_norm, Real.norm_eq_abs]; dsimp only [w]
    simpa [abs_neg, abs_of_pos hδ] using half_lt_self hε

private lemma preimage_mk'_fullySubtractiveDomain {d : ℕ} (hd : 2 ≤ d) :
    (Projectivization.mk' ℝ : {v : Fin d → ℝ // v ≠ 0} → ℙ ℝ (Fin d → ℝ)) ⁻¹'
        fullySubtractiveDomain d = (nonzeroHomeomorph hd) ⁻¹' orthantUnion d := by
  ext ⟨v, hv⟩
  rw [Set.mem_preimage, mk'_eq_mk, mk_mem_fullySubtractiveDomain_iff_barycentric, Set.mem_preimage]
  change _ ↔ (∀ i, 0 ≤ fullySubtractiveBarycentric v i) ∨
    (∀ i, fullySubtractiveBarycentric v i ≤ 0)
  constructor
  · rintro ⟨c, hc, μ, hμ0, _, hcv⟩
    have hlin : c • fullySubtractiveBarycentric v = μ := by
      change c • fullySubtractiveBarycentricEquiv hd v = μ
      rw [← map_smul, fullySubtractiveBarycentricEquiv_apply, hcv,
        fullySubtractiveBarycentric_sum_smul_ray hd]
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · exact Or.inr fun i ↦ nonpos_of_mul_nonneg_right (by simpa [← hlin] using hμ0 i) hneg
    · exact (hc rfl).elim
    · exact Or.inl fun i ↦ nonneg_of_mul_nonneg_right (by simpa [← hlin] using hμ0 i) hpos
  · rintro (hpos | hneg)
    · refine ⟨1, one_ne_zero, fullySubtractiveBarycentric v, hpos, ?_,
        by rw [one_smul, sum_fullySubtractiveBarycentric_smul_ray hd]⟩
      by_contra hall; push Not at hall
      exact hv (by rw [← sum_fullySubtractiveBarycentric_smul_ray hd v,
        show fullySubtractiveBarycentric v = 0 from
          funext fun i ↦ le_antisymm (hall i) (hpos i)]; simp)
    · refine ⟨-1, by norm_num, -fullySubtractiveBarycentric v,
        fun i ↦ neg_nonneg.mpr (hneg i), ?_, ?_⟩
      · by_contra hall; push Not at hall
        exact hv (by rw [← sum_fullySubtractiveBarycentric_smul_ray hd v,
          show fullySubtractiveBarycentric v = 0 from
            funext fun i ↦ le_antisymm (hneg i) (neg_nonpos.mp (hall i))]; simp)
      · have hrec := sum_fullySubtractiveBarycentric_smul_ray hd v
        ext j; have hj := congrFun hrec j
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib] at hj ⊢; rw [hj]; simp

private lemma preimage_mk'_interior_fullySubtractiveDomain {d : ℕ} (hd : 2 ≤ d) :
    (Projectivization.mk' ℝ : {v : Fin d → ℝ // v ≠ 0} → ℙ ℝ (Fin d → ℝ)) ⁻¹'
        interior (fullySubtractiveDomain d) = (nonzeroHomeomorph hd) ⁻¹' openOrthantUnion d := by
  have hq := Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := Fin d → ℝ)
  rw [hq.isOpenMap.preimage_interior_eq_interior_preimage hq.continuous,
    preimage_mk'_fullySubtractiveDomain hd, ← (nonzeroHomeomorph hd).preimage_interior,
    interior_orthantUnion_eq]

/-- **Coordinate characterization of `interior (fullySubtractiveDomain d)`** (`2 ≤ d`). -/
theorem mk_mem_interior_fullySubtractiveDomain_iff {d : ℕ} (hd : 2 ≤ d) {v : Fin d → ℝ}
    (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ interior (fullySubtractiveDomain d) ↔
      ∃ c : ℝ, c ≠ 0 ∧ (∀ i : Fin d, 0 < (c • v) i) ∧
        ∀ i : Fin d, ((d : ℝ) - 2) * (c • v) i < ∑ j ∈ Finset.univ.erase i, (c • v) j := by
  change (⟨v, hv⟩ : {w : Fin d → ℝ // w ≠ 0}) ∈
    (Projectivization.mk' ℝ : {w : Fin d → ℝ // w ≠ 0} → ℙ ℝ (Fin d → ℝ)) ⁻¹'
      interior (fullySubtractiveDomain d) ↔ _
  rw [preimage_mk'_interior_fullySubtractiveDomain hd, Set.mem_preimage]
  change ((∀ i, 0 < fullySubtractiveBarycentric v i) ∨
    (∀ i, fullySubtractiveBarycentric v i < 0)) ↔ _
  constructor
  · rintro (hpos | hneg)
    · exact ⟨1, one_ne_zero, (barycentric_pos_iff_coord hd (1 • v)).mp (by simpa using hpos)⟩
    · refine ⟨-1, by norm_num, (barycentric_pos_iff_coord hd ((-1 : ℝ) • v)).mp fun i ↦ ?_⟩
      have hlin := congrFun ((fullySubtractiveBarycentricEquiv hd).map_smul (-1 : ℝ) v) i
      simp only [fullySubtractiveBarycentricEquiv_apply, Pi.smul_apply, smul_eq_mul,
        neg_one_mul] at hlin
      rw [hlin]; exact neg_pos.mpr (hneg i)
  · rintro ⟨c, hc, hcoord⟩
    have hμ := (barycentric_pos_iff_coord hd (c • v)).mpr hcoord
    have hlin : fullySubtractiveBarycentric (c • v) =
        c • fullySubtractiveBarycentric v :=
      (fullySubtractiveBarycentricEquiv hd).map_smul c v
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · exact Or.inr fun i ↦ neg_of_mul_pos_right (by have hi := hμ i; rwa [hlin] at hi) hlt.le
    · exact (hc rfl).elim
    · exact Or.inl fun i ↦ pos_of_mul_pos_right (by have hi := hμ i; rwa [hlin] at hi) hgt.le

/-- **Three-dimensional strict triangle-inequality characterization of
`interior (fullySubtractiveDomain 3)`**. -/
theorem mk_mem_interior_fullySubtractiveDomain_three_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ interior (fullySubtractiveDomain 3) ↔
      ∃ c : ℝ, c ≠ 0 ∧ (∀ i : Fin 3, 0 < (c • v) i) ∧
        ∀ i : Fin 3, ∀ j ≠ i, ∀ k ≠ i, j ≠ k → (c • v) i < (c • v) j + (c • v) k := by
  rw [mk_mem_interior_fullySubtractiveDomain_iff (by decide)]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ fin_three_facet_lt_iff (c • v)

/-- **Adaptedness of the fully subtractive simplicial domain** (`2 ≤ d`). -/
theorem isAdapted_fullySubtractiveDomain {d : ℕ} (hd : 2 ≤ d) :
    IsAdapted (fullySubtractiveGL d)
      (fullySubtractiveDomain d) := by
  rw [isAdapted_iff]; refine ⟨?_, ?_, ?_⟩
  · let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
    have hf_ne : fullySubtractiveRay i₀ ≠ 0 := fun h ↦ by
      have h1 := congrFun h i₁; simp [i₀, i₁] at h1
    refine ⟨Projectivization.mk ℝ (fullySubtractiveRay i₀) hf_ne,
      mk_mem_fullySubtractiveDomain_iff_barycentric.mpr
        ⟨1, one_ne_zero, Pi.single i₀ 1, fun i ↦ by by_cases hi : i = i₀ <;> simp [hi],
          ⟨i₀, by simp⟩, by
            rw [one_smul, Finset.sum_eq_single i₀]; · simp
            · intro j _ hji; simp [hji]
            · simp⟩⟩
  · have hq := Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := Fin d → ℝ)
    refine hq.surjective.preimage_injective ?_
    rw [hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous,
      preimage_mk'_interior_fullySubtractiveDomain hd,
      ← (nonzeroHomeomorph hd).preimage_closure, closure_openOrthantUnion_eq hd,
      preimage_mk'_fullySubtractiveDomain hd]
  · rintro k _ ⟨p, hp, rfl⟩; induction p using Projectivization.ind with | h v hv =>
    rw [glIntAct_mk, mk_mem_fullySubtractiveDomain_iff_barycentric]
    obtain ⟨c, hc, μ, hμ0, ⟨i₀, hi₀⟩, hcv⟩ := mk_mem_fullySubtractiveDomain_iff_barycentric.mp hp
    let w := ((fullySubtractiveGL d k : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
      (c • v)
    let μ' := fullySubtractiveBarycentric w
    have hμ'_eq : μ' = ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ μ := by
      have hμ_eq : fullySubtractiveBarycentric (c • v) = μ := by
        rw [hcv, fullySubtractiveBarycentric_sum_smul_ray hd]
      simpa [μ', w, hμ_eq] using
        fullySubtractiveBarycentric_mulVec_fullySubtractiveMatrix hd k (c • v)
    have hmat_nn : ∀ r s : Fin d,
        (0 : ℝ) ≤ ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) r s := fun r s ↦ by
      rw [Matrix.map_apply]; exact_mod_cast fullySubtractiveMatrix_nonneg d k r s
    have hμ'_nn : ∀ i, 0 ≤ μ' i := fun i ↦ by
      rw [hμ'_eq, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmat_nn j i) (hμ0 j)
    have hμ'_pos : 0 < μ' k := by
      rw [hμ'_eq, Matrix.mulVec, dotProduct]
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hmat_nn j k) (hμ0 j))
        ⟨i₀, Finset.mem_univ i₀, by simp [hi₀]⟩
    exact ⟨c, hc, μ', hμ'_nn, ⟨k, hμ'_pos⟩, ((Matrix.mulVec_smul _ c v).symm).trans
      (sum_fullySubtractiveBarycentric_smul_ray hd w).symm⟩

end FullySubtractiveDomain


/-! ### 3. Continued fraction inverse map, disjointness, and Section 2 counterexamples -/


section ContinuedFractionMap

/-- The `k`-th branch vector map of the fully subtractive continued fraction algorithm on
`Fin d → ℝ`, subtracting `x k` from every coordinate other than `k`. -/
def fullySubtractiveCFVec {d : ℕ} (k : Fin d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if j = k then x k else x j - x k
theorem fullySubtractiveCFVec_def {d : ℕ} (k : Fin d) (x : Fin d → ℝ) :
    fullySubtractiveCFVec k x = fun j ↦ if j = k then x k else x j - x k := by rfl
@[simp, grind =] theorem fullySubtractiveCFVec_apply {d : ℕ} (k : Fin d) (x : Fin d → ℝ)
    (j : Fin d) : fullySubtractiveCFVec k x j = if j = k then x k else x j - x k := by rfl

@[simp] theorem mulVec_fullySubtractiveMatrix_cfVec {d : ℕ} (k : Fin d) (x : Fin d → ℝ) :
    ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ fullySubtractiveCFVec k x = x := by
  ext j; rw [mulVec_fullySubtractiveMatrix_apply]; by_cases hjk : j = k <;> simp [hjk]

@[simp] theorem fullySubtractiveCFVec_mulVec {d : ℕ} (k : Fin d) (x : Fin d → ℝ) :
    fullySubtractiveCFVec k (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ x) = x := by
  ext j; rw [fullySubtractiveCFVec_apply, mulVec_fullySubtractiveMatrix_apply,
    mulVec_fullySubtractiveMatrix_apply]; by_cases hjk : j = k <;> simp [hjk]

/-- `((fullySubtractiveGL d k)⁻¹ : GL (Fin d) ℤ)` acts on `Fin d → ℝ` as
`fullySubtractiveCFVec k`. -/
theorem mulVec_inv_fullySubtractiveGL {d : ℕ} (k : Fin d) (x : Fin d → ℝ) :
    ((((fullySubtractiveGL d k)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ)) *ᵥ x = fullySubtractiveCFVec k x := by
  have hmul_int : (((fullySubtractiveGL d k)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) *
      (fullySubtractiveGL d k : Matrix (Fin d) (Fin d) ℤ) = 1 := by
    rw [← GeneralLinearGroup.coe_mul, inv_mul_cancel, GeneralLinearGroup.coe_one]
  have hmul_real :
      ((((fullySubtractiveGL d k)⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ)) * ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [← coe_fullySubtractiveGL, ← map_intCast_mul, hmul_int, map_intCast_one]
  conv_lhs => rw [← mulVec_fullySubtractiveMatrix_cfVec k x]
  rw [mulVec_mulVec, hmul_real, one_mulVec]

/-- For `u > 0`, coordinate `k` is the unique strict minimum of
`fullySubtractiveMatrix d k *ᵥ u`. -/
theorem strictMin_mulVec_fullySubtractiveMatrix {d : ℕ} (k : Fin d) {u : Fin d → ℝ}
    (hu : ∀ j, 0 < u j) {j : Fin d} (hj : j ≠ k) :
    (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ u) k <
      (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ u) j := by
  rw [mulVec_fullySubtractiveMatrix_apply, mulVec_fullySubtractiveMatrix_apply]
  simp only [↓reduceIte, hj]; linarith [hu j]

/-- For `u > 0`, `x j ≤ x k ↔ j = k` where `x = fullySubtractiveMatrix d k *ᵥ u`. -/
theorem mulVec_fullySubtractiveMatrix_le_iff_eq {d : ℕ} (k : Fin d) {u : Fin d → ℝ}
    (hu : ∀ j, 0 < u j) (j : Fin d) :
    (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ u) j ≤
      (((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ u) k ↔ j = k :=
  ⟨fun hle ↦ by_contra fun hne ↦ (strictMin_mulVec_fullySubtractiveMatrix k hu hne).not_ge hle,
    fun h ↦ by rw [h]⟩

end ContinuedFractionMap



section DisjointnessAndCounterexamples

/-- Projective action of `(fullySubtractiveGL d k)⁻¹` via `fullySubtractiveCFVec`. -/
theorem glIntAct_inv_fullySubtractiveGL_mk {d : ℕ} (k : Fin d) {x : Fin d → ℝ} (hx : x ≠ 0) :
    glIntAct (fullySubtractiveGL d k)⁻¹ (Projectivization.mk ℝ x hx) =
      Projectivization.mk ℝ (fullySubtractiveCFVec k x) (by
        rw [← mulVec_inv_fullySubtractiveGL]
        exact mulVec_ne_zero_of_glInt (fullySubtractiveGL d k)⁻¹ hx) := by
  rw [glIntAct_mk]; congr 1; exact mulVec_inv_fullySubtractiveGL k x

/-- **Pairwise disjointness of the open fully subtractive cylinder domains**. -/
theorem pairwise_disjoint_image_interior_fullySubtractiveDomain (d : ℕ) :
    Pairwise fun k₁ k₂ : Fin d ↦
      Disjoint (glIntAct (fullySubtractiveGL d k₁) '' interior (fullySubtractiveDomain d))
        (glIntAct (fullySubtractiveGL d k₂) '' interior (fullySubtractiveDomain d)) := by
  intro k₁ k₂ hk
  have hd : 2 ≤ d := by have := k₁.isLt; have := k₂.isLt; have := Fin.val_ne_of_ne hk; omega
  rw [Set.disjoint_left]; rintro p ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
  induction q₁ using Projectivization.ind with | h v₁ hv₁ =>
  induction q₂ using Projectivization.ind with | h v₂ hv₂ =>
  obtain ⟨c₁, hc₁, hu₁, _⟩ := (mk_mem_interior_fullySubtractiveDomain_iff hd hv₁).mp hq₁
  obtain ⟨c₂, hc₂, hu₂, _⟩ := (mk_mem_interior_fullySubtractiveDomain_iff hd hv₂).mp hq₂
  rw [glIntAct_mk, glIntAct_mk, mk_eq_mk_iff', coe_fullySubtractiveGL,
    coe_fullySubtractiveGL] at heq; obtain ⟨a, ha⟩ := heq
  let M₁ := ((fullySubtractiveMatrix d k₁).map (Int.cast : ℤ → ℝ))
  let M₂ := ((fullySubtractiveMatrix d k₂).map (Int.cast : ℤ → ℝ))
  let u₁ := c₁ • v₁; let u₂ := c₂ • v₂; let r : ℝ := c₂ * a * c₁⁻¹
  have hr : r • (M₁ *ᵥ u₁) = M₂ *ᵥ u₂ := by
    simp only [r, u₁, u₂, Matrix.mulVec_smul]
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one, mul_smul, ha]
  have hx₁_pos : 0 < (M₁ *ᵥ u₁) k₁ := by
    dsimp only [M₁]; rw [mulVec_fullySubtractiveMatrix_apply]; simp only [↓reduceIte]
    exact hu₁ k₁
  have hx₂_pos : 0 < (M₂ *ᵥ u₂) k₂ := by
    dsimp only [M₂]; rw [mulVec_fullySubtractiveMatrix_apply]; simp only [↓reduceIte]
    exact hu₂ k₂
  have hx₂_lt := strictMin_mulVec_fullySubtractiveMatrix k₂ hu₂ hk
  have hx₁_lt := strictMin_mulVec_fullySubtractiveMatrix k₁ hu₁ hk.symm
  have hr₁ : r * (M₁ *ᵥ u₁) k₁ = (M₂ *ᵥ u₂) k₁ := congrFun hr k₁
  have hr₂ : r * (M₁ *ᵥ u₁) k₂ = (M₂ *ᵥ u₂) k₂ := congrFun hr k₂
  have hr_pos : 0 < r := pos_of_mul_pos_left (hr₁.symm ▸ (hx₂_pos.trans hx₂_lt)) hx₁_pos.le
  exact (hx₂_lt.trans (by rw [← hr₁, ← hr₂]; exact mul_lt_mul_of_pos_left hx₁_lt hr_pos)).false

/-- **Non-partition witness for `d = 3`** (Section 2, line 186): `[3 : 4 : 4]` lies in
`fullySubtractiveDomain 3` but outside `⋃ k, glIntAct (fullySubtractiveGL 3 k) '' D_{FS, 3}`. -/
theorem fullySubtractiveDomain_three_not_subset_iUnion :
    Projectivization.mk ℝ (![3, 4, 4] : Fin 3 → ℝ) (by simp) ∈ fullySubtractiveDomain 3 ∧
      Projectivization.mk ℝ (![3, 4, 4] : Fin 3 → ℝ) (by simp) ∉
        ⋃ k : Fin 3, glIntAct (fullySubtractiveGL 3 k) '' fullySubtractiveDomain 3 := by
  have hw_ne : (![3, 4, 4] : Fin 3 → ℝ) ≠ 0 := by simp
  refine ⟨(mk_mem_fullySubtractiveDomain_three_iff hw_ne).mpr ⟨1, one_ne_zero,
    fun i ↦ by fin_cases i <;> norm_num,
    fun i j hji k hki hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;>
      norm_num⟩, ?_⟩
  rw [Set.mem_iUnion]; rintro ⟨k, q, hq, heq⟩
  have hinv : q = glIntAct (fullySubtractiveGL 3 k)⁻¹
      (Projectivization.mk ℝ ![3, 4, 4] hw_ne) := by rw [← heq, glIntAct_inv_apply]
  rw [glIntAct_inv_fullySubtractiveGL_mk] at hinv
  obtain ⟨c, hc, hnonneg, htri⟩ := (mk_mem_fullySubtractiveDomain_three_iff _).mp (hinv ▸ hq)
  fin_cases k
  · have hcf : fullySubtractiveCFVec 0 (![3, 4, 4] : Fin 3 → ℝ) = ![3, 1, 1] := by
      ext i; fin_cases i <;> norm_num
    have hc_pos : 0 < c :=
      lt_of_le_of_ne (by linarith [show 0 ≤ c * 3 by simpa [hcf] using hnonneg 0]) (Ne.symm hc)
    linarith [show c * 3 ≤ c * 1 + c * 1 by
      simpa [hcf] using htri 0 1 (by decide) 2 (by decide) (by decide)]
  · have hcf : fullySubtractiveCFVec 1 (![3, 4, 4] : Fin 3 → ℝ) = ![-1, 4, 0] := by
      ext i; fin_cases i <;> norm_num
    exact hc (by linarith [show 0 ≤ c * (-1) by simpa [hcf] using hnonneg 0,
      show 0 ≤ c * 4 by simpa [hcf] using hnonneg 1])
  · have hcf : fullySubtractiveCFVec 2 (![3, 4, 4] : Fin 3 → ℝ) = ![-1, 0, 4] := by
      ext i; fin_cases i <;> norm_num
    exact hc (by linarith [show 0 ≤ c * (-1) by simpa [hcf] using hnonneg 0,
      show 0 ≤ c * 4 by simpa [hcf] using hnonneg 2])

/-- The open strict-triangle-inequality projective locus
`{[x] ∈ ℙ ℝ (Fin 3 → ℝ) | ∀ i, 0 < x i ∧ ∀ j ≠ k, x i < x j + x k}` (Section 2, line 176). -/
def fullySubtractiveStrictTriangleSet : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∃ (x : Fin 3 → ℝ) (hx : x ≠ 0), Projectivization.mk ℝ x hx = p ∧
    (∀ i, 0 < x i) ∧ ∀ i j k : Fin 3, j ≠ k → x i < x j + x k}
theorem fullySubtractiveStrictTriangleSet_def :
    fullySubtractiveStrictTriangleSet = {p | ∃ (x : Fin 3 → ℝ) (hx : x ≠ 0),
      Projectivization.mk ℝ x hx = p ∧ (∀ i, 0 < x i) ∧
        ∀ i j k : Fin 3, j ≠ k → x i < x j + x k} := by rfl
@[simp, grind =] theorem mem_fullySubtractiveStrictTriangleSet_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ fullySubtractiveStrictTriangleSet ↔ ∃ (x : Fin 3 → ℝ) (hx : x ≠ 0),
      Projectivization.mk ℝ x hx = p ∧ (∀ i, 0 < x i) ∧
        ∀ i j k : Fin 3, j ≠ k → x i < x j + x k := by rfl

/-- `fullySubtractiveStrictTriangleSet` equals
`interior (fullySubtractiveDomain 3)`. -/
theorem fullySubtractiveStrictTriangleSet_eq_interior :
    fullySubtractiveStrictTriangleSet = interior (fullySubtractiveDomain 3) := by
  ext p; induction p using Projectivization.ind with | h v hv =>
  rw [mem_fullySubtractiveStrictTriangleSet_iff, mk_mem_interior_fullySubtractiveDomain_three_iff]
  refine ⟨fun ⟨x, hx, hmk, hxpos, htri⟩ ↦ ?_, fun ⟨c, hc, hpos, htri⟩ ↦ ?_⟩
  · rw [mk_eq_mk_iff'] at hmk; obtain ⟨c, rfl⟩ := hmk
    exact ⟨c, fun h0 ↦ hx (by simp [h0]), hxpos, fun i j _ k _ hjk ↦ htri i j k hjk⟩
  · refine ⟨c • v, smul_ne_zero hc hv, (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, rfl⟩,
      hpos, fun i j k hjk ↦ ?_⟩
    by_cases hji : j = i; · subst hji; linarith [hpos k]
    by_cases hki : k = i; · subst hki; linarith [hpos j]
    exact htri i j hji k hki hjk

/-- **Line 176 counterexample (a)**: `fullySubtractiveStrictTriangleSet` is not
closed in `ℙ ℝ (Fin 3 → ℝ)`. -/
theorem not_isClosed_fullySubtractiveStrictTriangleSet :
    ¬ IsClosed fullySubtractiveStrictTriangleSet := by
  intro hclosed; have hcl := hclosed.closure_eq
  rw [fullySubtractiveStrictTriangleSet_eq_interior,
    ← (isAdapted_fullySubtractiveDomain (d := 3) (by decide)).eq_closure_interior] at hcl
  have hf_ne : (![0, 1, 1] : Fin 3 → ℝ) ≠ 0 := by simp
  have hmem : Projectivization.mk ℝ ![0, 1, 1] hf_ne ∈ fullySubtractiveDomain 3 :=
    (mk_mem_fullySubtractiveDomain_three_iff hf_ne).mpr ⟨1, one_ne_zero,
      fun i ↦ by fin_cases i <;> norm_num,
      fun i j hji k hki hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all⟩
  rw [hcl, ← fullySubtractiveStrictTriangleSet_eq_interior,
    mem_fullySubtractiveStrictTriangleSet_iff] at hmem
  obtain ⟨x, _, hmk, hxpos, _⟩ := hmem; rw [mk_eq_mk_iff'] at hmk; obtain ⟨c, rfl⟩ := hmk
  have h0 := hxpos 0; simp at h0

/-- `fullySubtractiveStrictTriangleSet` does not equal `closure (interior ...)`. -/
theorem fullySubtractiveStrictTriangleSet_ne_closure_interior :
    fullySubtractiveStrictTriangleSet ≠ closure (interior fullySubtractiveStrictTriangleSet) :=
  fun heq ↦ not_isClosed_fullySubtractiveStrictTriangleSet (heq ▸ isClosed_closure)

/-- The closed projective locus
`{[x] ∈ ℙ ℝ (Fin 3 → ℝ) | (∀ i, 0 ≤ x i) ∧ ∀ i j k, x i ≤ x j + x k}` without `j ≠ k`. -/
def fullySubtractiveUnguardedSet : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∃ (x : Fin 3 → ℝ) (hx : x ≠ 0), Projectivization.mk ℝ x hx = p ∧
    (∀ i, 0 ≤ x i) ∧ ∀ i j k : Fin 3, x i ≤ x j + x k}
theorem fullySubtractiveUnguardedSet_def :
    fullySubtractiveUnguardedSet = {p | ∃ (x : Fin 3 → ℝ) (hx : x ≠ 0),
      Projectivization.mk ℝ x hx = p ∧ (∀ i, 0 ≤ x i) ∧
        ∀ i j k : Fin 3, x i ≤ x j + x k} := by rfl
@[simp, grind =] theorem mem_fullySubtractiveUnguardedSet_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ fullySubtractiveUnguardedSet ↔ ∃ (x : Fin 3 → ℝ) (hx : x ≠ 0),
      Projectivization.mk ℝ x hx = p ∧ (∀ i, 0 ≤ x i) ∧
        ∀ i j k : Fin 3, x i ≤ x j + x k := by rfl

/-- **Line 176 counterexample (b)**: allowing `j = k` in `x_i ≤ x_j + x_k` breaks forward
invariance under `fullySubtractiveGL 3 0` (witness `[1 : 2 : 2] ↦ [1 : 3 : 3]`). -/
theorem not_image_subset_fullySubtractiveUnguardedSet :
    Projectivization.mk ℝ (![1, 2, 2] : Fin 3 → ℝ) (by simp) ∈ fullySubtractiveUnguardedSet ∧
      glIntAct (fullySubtractiveGL 3 0)
          (Projectivization.mk ℝ (![1, 2, 2] : Fin 3 → ℝ) (by simp)) ∉
        fullySubtractiveUnguardedSet ∧
      ¬ (glIntAct (fullySubtractiveGL 3 0) '' fullySubtractiveUnguardedSet ⊆
          fullySubtractiveUnguardedSet) := by
  have hv_ne : (![1, 2, 2] : Fin 3 → ℝ) ≠ 0 := by simp
  have hmem : Projectivization.mk ℝ ![1, 2, 2] hv_ne ∈ fullySubtractiveUnguardedSet := by
    rw [mem_fullySubtractiveUnguardedSet_iff]
    exact ⟨![1, 2, 2], hv_ne, rfl, fun i ↦ by fin_cases i <;> norm_num,
      fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num⟩
  have himg : glIntAct (fullySubtractiveGL 3 0) (Projectivization.mk ℝ ![1, 2, 2] hv_ne) ∉
      fullySubtractiveUnguardedSet := by
    rw [glIntAct_mk, mem_fullySubtractiveUnguardedSet_iff]
    rintro ⟨x, hx, hmk, hx0, htri⟩; rw [mk_eq_mk_iff'] at hmk; obtain ⟨c, rfl⟩ := hmk
    have hc_ne : c ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hw0 :
        (((fullySubtractiveMatrix 3 0).map (Int.cast : ℤ → ℝ)) *ᵥ ![1, 2, 2]) 0 = 1 := by
      simp [mulVec_fullySubtractiveMatrix_apply]
    have hw1 :
        (((fullySubtractiveMatrix 3 0).map (Int.cast : ℤ → ℝ)) *ᵥ ![1, 2, 2]) 1 = 3 := by
      simp [mulVec_fullySubtractiveMatrix_apply]; norm_num
    have hc_pos : 0 < c :=
      lt_of_le_of_ne (by simpa [Pi.smul_apply, hw0] using hx0 0) (Ne.symm hc_ne)
    have h100 := htri 1 0 0
    simp only [coe_fullySubtractiveGL, Pi.smul_apply, smul_eq_mul, hw0, hw1] at h100
    linarith
  exact ⟨hmem, himg, fun hsub ↦ himg (hsub ⟨_, hmem, rfl⟩)⟩

end DisjointnessAndCounterexamples



/-- **Line 176 counterexample (c)**: in dimension `d = 5`, `v = ![6, 6, 6, 11, 11]` satisfies
`0 < v i` and `v i < v j + v k` (`j ≠ k`), yet
`dualHyperplaneNorm ((fullySubtractiveMatrix 5 0).map Int.cast)ᵀ v ≥ 15 / 11 > 1`. -/
theorem dualHyperplaneNorm_fullySubtractive_five_counterexample :
    let v : Fin 5 → ℝ := ![6, 6, 6, 11, 11]
    (∀ i : Fin 5, 0 < v i) ∧ (∀ i j k : Fin 5, j ≠ k → v i < v j + v k) ∧
      15 / 11 ≤ dualHyperplaneNorm ((fullySubtractiveMatrix 5 0).map (Int.cast : ℤ → ℝ))ᵀ v := by
  dsimp only
  let v : Fin 5 → ℝ := ![6, 6, 6, 11, 11]
  let z : Fin 5 → ℝ := ![1, 1, 1, -9 / 11, -9 / 11]
  let B : Matrix (Fin 5) (Fin 5) ℝ := ((fullySubtractiveMatrix 5 0).map (Int.cast : ℤ → ℝ))ᵀ
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [v],
    fun i j k hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> norm_num [v],
    ?_⟩
  have hz_mem : z ∈ dualHyperplane v := by
    rw [mem_dualHyperplane_iff, dotProduct, Fin.sum_univ_five]; norm_num [v, z]
  have hz_norm_le : ‖z‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num [z]
  have hBz0 : (B *ᵥ z) 0 = 15 / 11 := by
    simp only [B, mulVec, dotProduct, Fin.sum_univ_five, transpose_apply, map_apply,
      fullySubtractiveMatrix_apply, true_or, ↓reduceIte, Int.cast_one, one_mul, z]; norm_num
  calc (15 / 11 : ℝ) = ‖(B *ᵥ z) 0‖ := by rw [hBz0]; norm_num
    _ ≤ ‖B *ᵥ z‖ := norm_le_pi_norm (B *ᵥ z) 0
    _ ≤ dualHyperplaneNorm B v * ‖z‖ := norm_mulVec_le_dualHyperplaneNorm hz_mem
    _ ≤ dualHyperplaneNorm B v * 1 :=
        mul_le_mul_of_nonneg_left hz_norm_le (dualHyperplaneNorm_nonneg B v)
    _ = dualHyperplaneNorm B v := mul_one _

/-! ### 4. Stochastic hyperplane representation, contraction bounds, and Pisot theorem -/

section StochasticAndContraction

/-- The row-stochastic matrix `P(k, μ)` representing `(fullySubtractiveMatrix d k)ᵀ` on the
dual hyperplane of `v = ∑ i, μ i • fullySubtractiveRay i` (`∑ i, μ i = 1`). -/
def fullySubtractiveStochastic {d : ℕ} (k : Fin d) (μ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ if r = k then μ c else if r = c then 1 else 0
theorem fullySubtractiveStochastic_def {d : ℕ} (k : Fin d) (μ : Fin d → ℝ) :
    fullySubtractiveStochastic k μ =
      Matrix.of fun r c ↦ if r = k then μ c else if r = c then 1 else 0 := by rfl
@[simp, grind =] theorem fullySubtractiveStochastic_apply {d : ℕ} (k : Fin d) (μ : Fin d → ℝ)
    (r c : Fin d) :
    fullySubtractiveStochastic k μ r c = if r = k then μ c else if r = c then 1 else 0 := by rfl

/-- When `μ ≥ 0` and `∑ i, μ i = 1`, `fullySubtractiveStochastic k μ` is row-stochastic. -/
theorem fullySubtractiveStochastic_mem_rowStochastic {d : ℕ} (k : Fin d) {μ : Fin d → ℝ}
    (hμ_nonneg : ∀ i, 0 ≤ μ i) (hμ_sum : ∑ i, μ i = 1) :
    fullySubtractiveStochastic k μ ∈ Matrix.rowStochastic ℝ (Fin d) := by
  rw [mem_rowStochastic_iff_sum]; refine ⟨fun r c ↦ ?_, fun r ↦ ?_⟩
  · rw [fullySubtractiveStochastic_apply]; split_ifs; exacts [hμ_nonneg c, zero_le_one, le_refl 0]
  · by_cases hrk : r = k; · subst hrk; simpa using hμ_sum
    · simp [hrk]

/-- On `dualHyperplane (∑ i, μ i • fullySubtractiveRay i)` with `∑ i, μ i = 1`,
`(fullySubtractiveMatrix d k)ᵀ` acts as `fullySubtractiveStochastic k μ`. -/
theorem mulVec_transpose_fullySubtractiveMatrix_eq_stochastic {d : ℕ} (k : Fin d) {μ : Fin d → ℝ}
    (hμ_sum : ∑ i, μ i = 1) {z : Fin d → ℝ}
    (hz : z ∈ dualHyperplane (∑ i, μ i • fullySubtractiveRay i)) :
    ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z =
      fullySubtractiveStochastic k μ *ᵥ z := by
  rw [mem_dualHyperplane_iff, dotProduct] at hz
  have hz_sum : ∑ j : Fin d, z j = ∑ j : Fin d, μ j * z j := by
    have hcalc : ∑ j : Fin d, (∑ i : Fin d, μ i • fullySubtractiveRay i) j * z j =
        (∑ j : Fin d, z j) - ∑ j : Fin d, μ j * z j := by
      simp only [sum_smul_fullySubtractiveRay_apply, hμ_sum, sub_mul, one_mul,
        Finset.sum_sub_distrib]
    linarith
  ext r; rw [mulVec, mulVec, dotProduct, dotProduct]; by_cases hrk : r = k
  · subst hrk; simpa using hz_sum
  · simp only [transpose_apply, map_apply, fullySubtractiveMatrix_apply, hrk, false_or,
      fullySubtractiveStochastic_apply, ↓reduceIte]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; by_cases hrc : r = c <;> simp [hrc, eq_comm]

private lemma norm_mulVec_le_of_mem_rowStochastic {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) (z : Fin d → ℝ) : ‖P *ᵥ z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun r ↦ ?_
  rw [mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ c : Fin d, P r c * z c| ≤ ∑ c : Fin d, |P r c * z c| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : Fin d, P r c * |z c| := Finset.sum_congr rfl fun c _ ↦ by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
    _ ≤ ∑ c : Fin d, P r c * ‖z‖ := Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm z c) (nonneg_of_mem_rowStochastic hP)
    _ = ‖z‖ := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP r, one_mul]

/-- **Non-expansion of `(A_{FS, d}^{(k)})ᵀ` on `D_{FS, d}`** (Section 4, line 318). -/
theorem projSetNorm_transpose_fullySubtractive_le_one {d : ℕ} (k : Fin d) :
    projSetNorm ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ
      (fullySubtractiveDomain d) ≤ 1 := by
  rw [projSetNorm_le_iff zero_le_one]; intro p hp
  induction p using Projectivization.ind with | h v hv =>
  rw [projHyperplaneNorm_mk]
  obtain ⟨c, hc, μ₀, hμ₀_nn, ⟨i₀, hi₀_pos⟩, hcv⟩ :=
    mk_mem_fullySubtractiveDomain_iff_barycentric.mp hp
  have hs : 0 < ∑ i : Fin d, μ₀ i :=
    Finset.sum_pos' (fun i _ ↦ hμ₀_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  let S := ∑ i : Fin d, μ₀ i; let μ : Fin d → ℝ := fun i ↦ S⁻¹ * μ₀ i
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hμ₀_nn i)
  have hμ_sum : ∑ i : Fin d, μ i = 1 := by
    simp only [μ, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'
  have hscaled : (S⁻¹ * c) • v = ∑ i : Fin d, μ i • fullySubtractiveRay i := by
    rw [← smul_smul, hcv, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
  rw [← dualHyperplaneNorm_smul _ (mul_ne_zero (inv_ne_zero hs.ne') hc) v, hscaled,
    dualHyperplaneNorm_le_iff zero_le_one]
  intro z hz; rw [one_mul, mulVec_transpose_fullySubtractiveMatrix_eq_stochastic k hμ_sum hz]
  exact norm_mulVec_le_of_mem_rowStochastic
    (fullySubtractiveStochastic_mem_rowStochastic k hμ_nn hμ_sum) z

/-- Corollary on the cylinder subdomain `D^{(k)} = A^{(k)} D_{FS, d}`. -/
theorem projSetNorm_transpose_fullySubtractive_image_le_one {d : ℕ} (hd : 2 ≤ d) (k : Fin d) :
    projSetNorm ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ
      (glIntAct (fullySubtractiveGL d k) ''
        fullySubtractiveDomain d) ≤ 1 := by
  have hD := isAdapted_fullySubtractiveDomain hd
  exact (projSetNorm_mono (hD.nonempty.image _) (hD.image_subset k)).trans
    (projSetNorm_transpose_fullySubtractive_le_one k)

/-- Non-expansion of `(fullySubtractiveProd d w)ᵀ` on its word cylinder domain `D^{(w)}` (`2 ≤ d`).
-/
theorem projSetNorm_transpose_fullySubtractiveProd_wordDomain_le_one {d : ℕ} (hd : 2 ≤ d)
    (w : List (Fin d)) :
    projSetNorm ((fullySubtractiveProd d w).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain (fullySubtractiveGL d)
        (fullySubtractiveDomain d) w) ≤ 1 := by
  induction w with
  | nil =>
    rw [wordDomain_nil, projSetNorm_le_iff zero_le_one]; intro p _
    induction p using Projectivization.ind with | h v hv =>
    rw [projHyperplaneNorm_mk, dualHyperplaneNorm_le_iff zero_le_one]; intro z _
    rw [fullySubtractiveProd_nil, map_intCast_one, transpose_one, one_mulVec, one_mul]
  | cons k w' ih =>
    rw [wordDomain_cons, projSetNorm_le_iff zero_le_one]; rintro _ ⟨q, hq, rfl⟩
    have hmul : ((fullySubtractiveProd d (k :: w')).map (Int.cast : ℤ → ℝ))ᵀ =
        ((fullySubtractiveProd d w').map (Int.cast : ℤ → ℝ))ᵀ *
          ((fullySubtractiveGL d k : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ := by
      rw [coe_fullySubtractiveGL, fullySubtractiveProd_cons, map_intCast_mul, transpose_mul]
    rw [hmul]; have hq_le := (projHyperplaneNorm_le_projSetNorm hq).trans ih
    have hD := isAdapted_fullySubtractiveDomain hd
    have hk_mem : glIntAct (fullySubtractiveGL d k) q ∈
        glIntAct (fullySubtractiveGL d k) ''
          fullySubtractiveDomain d := ⟨q, hD.wordDomain_subset w' hq, rfl⟩
    have hk_le : projHyperplaneNorm
        ((fullySubtractiveGL d k : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ))ᵀ
        (glIntAct (fullySubtractiveGL d k) q) ≤ 1 := by
      rw [coe_fullySubtractiveGL]
      exact (projHyperplaneNorm_le_projSetNorm hk_mem).trans
        (projSetNorm_transpose_fullySubtractive_image_le_one hd k)
    exact (projHyperplaneNorm_mul_transpose_le _ _ q).trans
      ((mul_le_mul hq_le hk_le (projHyperplaneNorm_nonneg _ _) zero_le_one).trans (mul_one 1).le)

private lemma one_le_diag_fullySubtractiveProd (d : ℕ) (w : List (Fin d)) (c : Fin d) :
    1 ≤ fullySubtractiveProd d w c c := by
  induction w with
  | nil => simp
  | cons k w' ih =>
    rw [fullySubtractiveProd_cons, Matrix.mul_apply]
    have hle := Finset.single_le_sum
      (f := fun l : Fin d ↦ fullySubtractiveMatrix d k c l * fullySubtractiveProd d w' l c)
      (fun l _ ↦ mul_nonneg (fullySubtractiveMatrix_nonneg d k c l)
        (fullySubtractiveProd_nonneg d w' l c)) (Finset.mem_univ c)
    exact ih.trans (by simpa using hle)

private lemma one_le_fullySubtractiveProd_of_mem {d : ℕ} {w : List (Fin d)} {c : Fin d}
    (hc : c ∈ w) (r : Fin d) : 1 ≤ fullySubtractiveProd d w r c := by
  induction w generalizing r with
  | nil => simp at hc
  | cons k w' ih =>
    rw [fullySubtractiveProd_cons, Matrix.mul_apply]
    rcases List.mem_cons.mp hc with rfl | hmem
    · have hle := Finset.single_le_sum
        (f := fun l : Fin d ↦ fullySubtractiveMatrix d c r l * fullySubtractiveProd d w' l c)
        (fun l _ ↦ mul_nonneg (fullySubtractiveMatrix_nonneg d c r l)
          (fullySubtractiveProd_nonneg d w' l c)) (Finset.mem_univ c)
      exact (one_le_diag_fullySubtractiveProd d w' c).trans (by simpa using hle)
    · have hle := Finset.single_le_sum
        (f := fun l : Fin d ↦ fullySubtractiveMatrix d k r l * fullySubtractiveProd d w' l c)
        (fun l _ ↦ mul_nonneg (fullySubtractiveMatrix_nonneg d k r l)
          (fullySubtractiveProd_nonneg d w' l c)) (Finset.mem_univ r)
      exact (ih hmem r).trans (by simpa using hle)

/-- If every letter `k : Fin d` occurs in `w`, then `fullySubtractiveProd d w` is entrywise
strictly positive (`Matrix.IsStrictlyPositive`). -/
theorem isStrictlyPositive_fullySubtractiveProd_of_forall_mem {d : ℕ} {w : List (Fin d)}
    (hw : ∀ k : Fin d, k ∈ w) : (fullySubtractiveProd d w).IsStrictlyPositive :=
  isStrictlyPositive_iff.mpr fun r c ↦
    zero_lt_one.trans_le (one_le_fullySubtractiveProd_of_mem (hw c) r)

private lemma sum_mulVec_transpose_prod_le {d : ℕ} (L : List (Fin d)) {μ : Fin d → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) :
    ∑ i : Fin d, (((fullySubtractiveProd d L).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ μ) i ≤
      (2 : ℝ) ^ L.length * ∑ i : Fin d, μ i := by
  induction L generalizing μ with
  | nil => rw [fullySubtractiveProd_nil, map_intCast_one, transpose_one, one_mulVec]; simp
  | cons k L' ih =>
    let μ' := ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ μ
    have hμ'0 : ∀ i, 0 ≤ μ' i := fun i ↦ by
      dsimp only [μ']; rw [mulVec_transpose_fullySubtractiveMatrix_apply]; split_ifs
      exacts [Finset.sum_nonneg fun j _ ↦ h0 j, h0 i]
    have hsum_μ' : ∑ i : Fin d, μ' i ≤ 2 * ∑ i : Fin d, μ i := by
      have h1 := (Finset.add_sum_erase Finset.univ μ' (Finset.mem_univ k)).symm
      have hk : μ' k = ∑ j : Fin d, μ j := by
        simp [μ', mulVec_transpose_fullySubtractiveMatrix_apply]
      have h2 : ∑ i ∈ Finset.univ.erase k, μ' i = ∑ i ∈ Finset.univ.erase k, μ i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [μ', mulVec_transpose_fullySubtractiveMatrix_apply, Finset.ne_of_mem_erase hi]
      linarith [h0 k, Finset.add_sum_erase Finset.univ μ (Finset.mem_univ k)]
    rw [fullySubtractiveProd_cons, map_intCast_mul, transpose_mul, ← mulVec_mulVec,
      List.length_cons, pow_succ]
    exact (ih hμ'0).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_μ' (by positivity))

private lemma exists_rowStochastic_of_word {d : ℕ} (hd : 2 ≤ d) (u : List (Fin d))
    {μ₁ : Fin d → ℝ} (hμ₁ : ∀ i, 1 ≤ μ₁ i) {B : ℝ} (hB_pos : 0 < B)
    (hsum₁ : ∑ i : Fin d, μ₁ i ≤ B) :
    let v₁ := ∑ i : Fin d, μ₁ i • fullySubtractiveRay i
    let η : ℝ := ((2 : ℝ) ^ u.length * B)⁻¹
    (∀ j, 0 < (((fullySubtractiveProd d u).map (Int.cast : ℤ → ℝ)) *ᵥ v₁) j) ∧
    ∃ P : Matrix (Fin d) (Fin d) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin d) ∧
      (∀ r, r ∉ u → ∀ c, P r c = if r = c then 1 else 0) ∧
      (∀ r ∈ u, ∀ c, η ^ u.length ≤ P r c) ∧
      ∀ z ∈ dualHyperplane (((fullySubtractiveProd d u).map (Int.cast : ℤ → ℝ)) *ᵥ v₁),
        ((fullySubtractiveProd d u).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z = P *ᵥ z := by
  intro v₁ η; have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h1_le_B : 1 ≤ B := (hμ₁ ⟨0, by omega⟩).trans <| (Finset.single_le_sum
    (fun i _ ↦ zero_le_one.trans (hμ₁ i)) (Finset.mem_univ ⟨0, by omega⟩)).trans hsum₁
  have hη_pos : 0 < η := by positivity
  have hη_le_one : η ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h1_le_B)
  have hge_one : ∀ (L : List (Fin d)) (i : Fin d), 1 ≤ fullySubtractiveBarycentric
      (((fullySubtractiveProd d L).map (Int.cast : ℤ → ℝ)) *ᵥ v₁) i := fun L i ↦ by
    rw [fullySubtractiveBarycentric_mulVec_prod hd L v₁,
      show fullySubtractiveBarycentric v₁ = μ₁ from fullySubtractiveBarycentric_sum_smul_ray hd μ₁,
      mulVec, dotProduct]
    have hle := Finset.single_le_sum (f := fun l : Fin d ↦
        (((fullySubtractiveProd d L.reverse).map (Int.cast : ℤ → ℝ))ᵀ i l) * μ₁ l)
      (fun l _ ↦ mul_nonneg (by rw [transpose_apply, map_apply]; exact_mod_cast
        fullySubtractiveProd_nonneg d L.reverse l i) (zero_le_one.trans (hμ₁ l)))
      (Finset.mem_univ i)
    have hdiag : (1 : ℝ) ≤ (fullySubtractiveProd d L.reverse i i : ℝ) := by
      exact_mod_cast one_le_diag_fullySubtractiveProd d L.reverse i
    exact (hμ₁ i).trans ((le_mul_of_one_le_left (zero_le_one.trans (hμ₁ i)) hdiag).trans
      (by simpa using hle))
  refine ⟨fun j ↦ by
    rw [← sum_fullySubtractiveBarycentric_smul_ray hd
      (((fullySubtractiveProd d u).map (Int.cast : ℤ → ℝ)) *ᵥ v₁)]
    exact ray_combo_pos hd (fun i ↦ zero_lt_one.trans_le (hge_one u i)) j, ?_⟩
  have hbuild : ∀ (L : List (Fin d)), L.length ≤ u.length →
      ∃ P : Matrix (Fin d) (Fin d) ℝ, P ∈ Matrix.rowStochastic ℝ (Fin d) ∧
        (∀ r, r ∉ L → ∀ c, P r c = if r = c then 1 else 0) ∧
        (∀ r ∈ L, ∀ c, η ^ L.length ≤ P r c) ∧
        ∀ z ∈ dualHyperplane (((fullySubtractiveProd d L).map (Int.cast : ℤ → ℝ)) *ᵥ v₁),
          ((fullySubtractiveProd d L).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z = P *ᵥ z := by
    intro L hL_len; induction L with
    | nil =>
      refine ⟨1, Submonoid.one_mem _, fun r _ c ↦ by simp [Matrix.one_apply], by simp,
        fun z _ ↦ ?_⟩
      rw [fullySubtractiveProd_nil, map_intCast_one, transpose_one]
    | cons k L' ih =>
      obtain ⟨P', hP'_sto, hP'_off, hP'_lb, hP'_act⟩ := ih ((Nat.le_succ _).trans hL_len)
      set v_cur := ((fullySubtractiveProd d (k :: L')).map (Int.cast : ℤ → ℝ)) *ᵥ v₁
      set μ := fullySubtractiveBarycentric v_cur
      have hs_pos : 0 < ∑ j : Fin d, μ j :=
        Finset.sum_pos (fun j _ ↦ zero_lt_one.trans_le (hge_one (k :: L') j)) Finset.univ_nonempty
      have hs_ub : ∑ j : Fin d, μ j ≤ (2 : ℝ) ^ u.length * B := by
        have hμ_eq : μ = ((fullySubtractiveProd d (k :: L').reverse).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ
            μ₁ := by
          dsimp only [μ, v_cur]; rw [fullySubtractiveBarycentric_mulVec_prod hd]
          dsimp only [v₁]; rw [fullySubtractiveBarycentric_sum_smul_ray hd]
        rw [hμ_eq]; calc ∑ j, (((fullySubtractiveProd d (k :: L').reverse).map
              (Int.cast : ℤ → ℝ))ᵀ *ᵥ μ₁) j
            ≤ (2 : ℝ) ^ (k :: L').reverse.length * ∑ j, μ₁ j :=
              sum_mulVec_transpose_prod_le _ fun i ↦ zero_le_one.trans (hμ₁ i)
          _ ≤ (2 : ℝ) ^ u.length * B := by
              rw [List.length_reverse]; exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hL_len)
                hsum₁ (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hμ₁ i)) (by positivity)
      let ν : Fin d → ℝ := fun i ↦ (∑ j : Fin d, μ j)⁻¹ * μ i
      have hν_nn : ∀ i, 0 ≤ ν i :=
        fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (zero_le_one.trans (hge_one (k :: L') i))
      have hν_sum : ∑ i : Fin d, ν i = 1 := by
        simp only [ν, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_pos.ne'
      have hν_lb : ∀ i, η ≤ ν i := fun i ↦ (le_mul_of_one_le_right hη_pos.le
        (hge_one (k :: L') i)).trans (mul_le_mul_of_nonneg_right (inv_anti₀ hs_pos hs_ub)
        (zero_le_one.trans (hge_one (k :: L') i)))
      have hS_sto := fullySubtractiveStochastic_mem_rowStochastic k hν_nn hν_sum
      refine ⟨P' * fullySubtractiveStochastic k ν, Submonoid.mul_mem _ hP'_sto hS_sto,
        fun r hr c ↦ ?_, fun r hr c ↦ ?_, fun z hz ↦ ?_⟩
      · rw [List.mem_cons, not_or] at hr; rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · simp [hP'_off r hr.2 r, hr.1]
        · intro l _ hlr; simp [hP'_off r hr.2 l, hlr.symm]
        · simp
      · rw [Matrix.mul_apply, List.length_cons, pow_succ]
        have hP'_k : η ^ L'.length ≤ P' k k := by
          by_cases hk : k ∈ L'; · exact hP'_lb k hk k
          · simp [hP'_off k hk k, pow_le_one₀ hη_pos.le hη_le_one]
        have hS_k : ∀ l c, 0 ≤ P' r l * fullySubtractiveStochastic k ν l c := fun l c ↦
          mul_nonneg (nonneg_of_mem_rowStochastic hP'_sto) (nonneg_of_mem_rowStochastic hS_sto)
        by_cases hrk : r = k
        · subst hrk
          have hle := Finset.single_le_sum (fun l _ ↦ hS_k l c) (Finset.mem_univ r)
          simp only [fullySubtractiveStochastic_apply, ↓reduceIte] at hle
          exact (mul_le_mul hP'_k (hν_lb c) hη_pos.le
            (nonneg_of_mem_rowStochastic hP'_sto)).trans hle
        · have hr' : r ∈ L' := (List.mem_cons.mp hr).resolve_left hrk
          by_cases hck : c = k
          · subst hck
            have hle := Finset.single_le_sum (fun l _ ↦ hS_k l c) (Finset.mem_univ c)
            simp only [fullySubtractiveStochastic_apply, ↓reduceIte] at hle
            exact (mul_le_mul (hP'_lb r hr' c) (hν_lb c) hη_pos.le
              (nonneg_of_mem_rowStochastic hP'_sto)).trans hle
          · have hle := Finset.single_le_sum (fun l _ ↦ hS_k l c) (Finset.mem_univ c)
            simp only [fullySubtractiveStochastic_apply, hck, ↓reduceIte, mul_one] at hle
            exact (mul_le_of_le_one_right (pow_nonneg hη_pos.le _) hη_le_one).trans
              ((hP'_lb r hr' c).trans hle)
      · have hv_norm : (∑ j : Fin d, μ j)⁻¹ • v_cur =
            ∑ i : Fin d, ν i • fullySubtractiveRay i := by
          conv_lhs => rw [← sum_fullySubtractiveBarycentric_smul_ray hd v_cur]
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        have hz_norm : z ∈ dualHyperplane (∑ i : Fin d, ν i • fullySubtractiveRay i) := by
          rwa [← hv_norm, dualHyperplane_smul (inv_ne_zero hs_pos.ne')]
        have hstep_z := mulVec_transpose_fullySubtractiveMatrix_eq_stochastic k hν_sum hz_norm
        have hv_step : v_cur = ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ)) *ᵥ
            (((fullySubtractiveProd d L').map (Int.cast : ℤ → ℝ)) *ᵥ v₁) := by
          simp only [v_cur, fullySubtractiveProd_cons, map_intCast_mul, mulVec_mulVec]
        have hz_prev : ((fullySubtractiveMatrix d k).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ z ∈
            dualHyperplane (((fullySubtractiveProd d L').map (Int.cast : ℤ → ℝ)) *ᵥ v₁) :=
          mulVec_transpose_mem_dualHyperplane_iff.mpr (hv_step ▸ hz)
        rw [fullySubtractiveProd_cons, map_intCast_mul, transpose_mul, ← mulVec_mulVec,
          hstep_z, hP'_act _ (by rw [← hstep_z]; exact hz_prev), mulVec_mulVec]
  exact hbuild u le_rfl

private lemma norm_mulVec_le_one_sub_of_pos_rowStochastic {d : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin d)) {δ : ℝ}
    (hP_ge : ∀ r c : Fin d, δ ≤ P r c) {v : Fin d → ℝ} (hv : ∀ j, 0 < v j)
    {z : Fin d → ℝ} (hz : z ∈ dualHyperplane v) : ‖P *ᵥ z‖ ≤ (1 - δ) * ‖z‖ := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hδ_le_one := (hP_ge ⟨0, by omega⟩ ⟨0, by omega⟩).trans (le_one_of_mem_rowStochastic hP)
  rw [mem_dualHyperplane_iff, dotProduct] at hz
  obtain ⟨j_neg, hj_neg⟩ : ∃ j : Fin d, z j ≤ 0 := by
    by_contra hall; push Not at hall
    exact (Finset.sum_pos (fun j _ ↦ mul_pos (hv j) (hall j)) Finset.univ_nonempty).ne' hz
  obtain ⟨j_pos, hj_pos⟩ : ∃ j : Fin d, 0 ≤ z j := by
    by_contra hall; push Not at hall
    exact (Finset.sum_neg (fun j _ ↦ mul_neg_of_pos_of_neg (hv j) (hall j))
      Finset.univ_nonempty).ne hz
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hδ_le_one) (norm_nonneg z))).mpr
    fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_le]; constructor
  · rw [mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun c ↦ P r c * z c) (Finset.mem_univ j_pos)]
    have herase : ∑ c ∈ Finset.univ.erase j_pos, P r c = 1 - P r j_pos := by
      linarith [Finset.add_sum_erase Finset.univ (P r) (Finset.mem_univ j_pos),
        sum_row_of_mem_rowStochastic hP r]
    calc -((1 - δ) * ‖z‖) ≤ -((1 - P r j_pos) * ‖z‖) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (sub_le_sub_left (hP_ge r j_pos) 1)
            (norm_nonneg z))
      _ = ∑ c ∈ Finset.univ.erase j_pos, P r c * (-‖z‖) := by
          simp only [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, herase]
      _ ≤ ∑ c ∈ Finset.univ.erase j_pos, P r c * z c :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (neg_le.mp ((le_abs_self (-z c)).trans (by rw [abs_neg]; exact norm_le_pi_norm z c)))
            (nonneg_of_mem_rowStochastic hP)
      _ ≤ P r j_pos * z j_pos + ∑ c ∈ Finset.univ.erase j_pos, P r c * z c :=
          le_add_of_nonneg_left (mul_nonneg (nonneg_of_mem_rowStochastic hP) hj_pos)
  · rw [mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun c ↦ P r c * z c) (Finset.mem_univ j_neg)]
    have herase : ∑ c ∈ Finset.univ.erase j_neg, P r c = 1 - P r j_neg := by
      linarith [Finset.add_sum_erase Finset.univ (P r) (Finset.mem_univ j_neg),
        sum_row_of_mem_rowStochastic hP r]
    calc P r j_neg * z j_neg + ∑ c ∈ Finset.univ.erase j_neg, P r c * z c
        ≤ 0 + ∑ c ∈ Finset.univ.erase j_neg, P r c * ‖z‖ :=
          add_le_add (mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mem_rowStochastic hP) hj_neg)
            (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self (z c)).trans (norm_le_pi_norm z c)) (nonneg_of_mem_rowStochastic hP))
      _ = (1 - P r j_neg) * ‖z‖ := by rw [zero_add, ← Finset.sum_mul, herase]
      _ ≤ (1 - δ) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left (hP_ge r j_neg) 1) (norm_nonneg z)

/-- **Uniform strict contraction on `w ++ w`** (`2 ≤ d`) whenever every `k : Fin d` occurs in `w`.
-/
theorem projSetNorm_transpose_fullySubtractiveProd_append_lt_one {d : ℕ} (hd : 2 ≤ d)
    {w : List (Fin d)} (hw : ∀ k : Fin d, k ∈ w) :
    projSetNorm ((fullySubtractiveProd d (w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ
      (wordDomain (fullySubtractiveGL d)
        (fullySubtractiveDomain d) (w ++ w)) < 1 := by
  set η : ℝ := ((2 : ℝ) ^ w.length * (2 : ℝ) ^ w.length)⁻¹
  have hη_pos : 0 < η := by positivity
  have hη_le_one : η ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  set δ : ℝ := η ^ w.length
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := pow_le_one₀ hη_pos.le hη_le_one
  refine lt_of_le_of_lt
    ((projSetNorm_le_iff (sub_nonneg.mpr hδ_le_one)).mpr fun p hp ↦ ?_) (by linarith)
  rw [wordDomain_append] at hp; obtain ⟨q, hq, rfl⟩ := hp
  have hmul_T : ((fullySubtractiveProd d (w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ =
      ((fullySubtractiveProd d w).map (Int.cast : ℤ → ℝ))ᵀ *
        ((wordGL (fullySubtractiveGL d) w : Matrix (Fin d) (Fin d) ℤ).map
          (Int.cast : ℤ → ℝ))ᵀ := by
    rw [coe_wordGL_fullySubtractiveGL, fullySubtractiveProd_append, map_intCast_mul,
      transpose_mul]
  rw [hmul_T]; have hq_le_one := (projHyperplaneNorm_le_projSetNorm hq).trans
    (projSetNorm_transpose_fullySubtractiveProd_wordDomain_le_one hd w)
  have hstep_le : projHyperplaneNorm
      ((wordGL (fullySubtractiveGL d) w : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ))ᵀ
      (glIntAct (wordGL (fullySubtractiveGL d) w) q) ≤ 1 - δ := by
    obtain ⟨q₀, hq₀, rfl⟩ := mem_wordDomain_iff.mp hq
    induction q₀ using Projectivization.ind with | h v₀ hv₀ =>
    obtain ⟨c, hc, μ_raw, hμ_raw_nn, ⟨m₀, hm₀_pos⟩, hcv₀⟩ :=
      mk_mem_fullySubtractiveDomain_iff_barycentric.mp hq₀
    have hs_raw : 0 < ∑ j : Fin d, μ_raw j :=
      Finset.sum_pos' (fun j _ ↦ hμ_raw_nn j) ⟨m₀, Finset.mem_univ m₀, hm₀_pos⟩
    let S := ∑ j : Fin d, μ_raw j; let μ₀ : Fin d → ℝ := fun i ↦ S⁻¹ * μ_raw i
    have hμ₀_nn : ∀ i, 0 ≤ μ₀ i := fun i ↦ mul_nonneg (inv_nonneg.mpr hs_raw.le) (hμ_raw_nn i)
    have hμ₀_sum : ∑ i : Fin d, μ₀ i = 1 := by
      simp only [μ₀, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_raw.ne'
    let v_init := ∑ i : Fin d, μ₀ i • fullySubtractiveRay i
    have hscale_v₀ : (S⁻¹ * c) • v₀ = v_init := by
      rw [← smul_smul, hcv₀, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    let μ₁ := ((fullySubtractiveProd d w.reverse).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ μ₀
    have hμ₁_ge_one : ∀ i : Fin d, 1 ≤ μ₁ i := fun i ↦ by
      dsimp only [μ₁]; rw [mulVec, dotProduct, ← hμ₀_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : (1 : ℝ) ≤ (fullySubtractiveProd d w.reverse j i : ℝ) := by
        exact_mod_cast one_le_fullySubtractiveProd_of_mem (List.mem_reverse.mpr (hw i)) j
      simpa using mul_le_mul_of_nonneg_right h1 (hμ₀_nn j)
    have hsum₁ : ∑ i : Fin d, μ₁ i ≤ (2 : ℝ) ^ w.length := by
      simpa [μ₁, hμ₀_sum] using sum_mulVec_transpose_prod_le w.reverse hμ₀_nn
    have hv₁_eq : ((fullySubtractiveProd d w).map (Int.cast : ℤ → ℝ)) *ᵥ v_init =
        ∑ i : Fin d, μ₁ i • fullySubtractiveRay i := by
      rw [← sum_fullySubtractiveBarycentric_smul_ray hd
        (((fullySubtractiveProd d w).map (Int.cast : ℤ → ℝ)) *ᵥ v_init),
        fullySubtractiveBarycentric_mulVec_prod hd]
      dsimp only [v_init]; rw [fullySubtractiveBarycentric_sum_smul_ray hd]
    obtain ⟨hv_final_pos, P, hP_sto, _, hP_lb, hP_act⟩ :=
      exists_rowStochastic_of_word hd w hμ₁_ge_one (by positivity) hsum₁
    rw [glIntAct_mk, glIntAct_mk, projHyperplaneNorm_mk,
      coe_wordGL_fullySubtractiveGL,
      ← dualHyperplaneNorm_smul _ (mul_ne_zero (inv_ne_zero hs_raw.ne') hc),
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hscale_v₀, hv₁_eq,
      dualHyperplaneNorm_le_iff (sub_nonneg.mpr hδ_le_one)]
    intro z hz; rw [hP_act z hz]
    exact norm_mulVec_le_one_sub_of_pos_rowStochastic hd hP_sto
      (fun r c ↦ hP_lb r (hw r) c) hv_final_pos hz
  exact (projHyperplaneNorm_mul_transpose_le _ _ q).trans
    ((mul_le_mul hq_le_one hstep_le (projHyperplaneNorm_nonneg _ _) zero_le_one).trans
      (one_mul _).le)

end StochasticAndContraction

section PisotTheorem

private lemma mulVec_fullySubtractiveProd_single_of_notMem {d : ℕ} {w : List (Fin d)}
    {k : Fin d} (hk : k ∉ w) :
    fullySubtractiveProd d w *ᵥ Pi.single k (1 : ℤ) = Pi.single k 1 := by
  induction w with
  | nil => rw [fullySubtractiveProd_nil]; exact one_mulVec _
  | cons m w' ih =>
    rw [List.mem_cons, not_or] at hk
    rw [fullySubtractiveProd_cons, ← mulVec_mulVec, ih hk.2]; ext i
    rw [mulVec, dotProduct, Finset.sum_eq_single k]; · simp [hk.1, Pi.single_apply, eq_comm]
    · intro j _ hjk; simp [hjk]
    · simp

/-- **Primitivity characterization for fully subtractive products** (Theorem 1, part 1). -/
theorem fullySubtractiveProd_isPrimitive_iff {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d)) :
    (fullySubtractiveProd d w).IsPrimitive ↔ ∀ k : Fin d, k ∈ w := by
  have _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  refine ⟨fun hprim k ↦ ?_, fun hw ↦
    (isStrictlyPositive_fullySubtractiveProd_of_forall_mem hw).isPrimitive⟩
  by_contra hk
  obtain ⟨_, n, _, hpos⟩ := isPrimitive_iff_nonneg_and_exists_isStrictlyPositive.mp hprim
  have hfix : ∀ m : ℕ, (fullySubtractiveProd d w ^ m) *ᵥ Pi.single k (1 : ℤ) = Pi.single k 1 :=
    fun m ↦ Nat.rec (by rw [pow_zero, one_mulVec])
      (fun _ ih ↦ by
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_fullySubtractiveProd_single_of_notMem hk]) m
  obtain ⟨i, hik⟩ := exists_ne k
  have hi := congrFun (hfix n) i; rw [mulVec, dotProduct, Finset.sum_eq_single k] at hi
  · exact (hpos i k).ne' (by simpa [hik] using hi)
  · intro j _ hjk; simp [hjk]
  · simp

private lemma norm_lt_one_of_mem_spectrum_fullySubtractiveProd {d : ℕ} (hd : 2 ≤ d)
    {w : List (Fin d)} (hprim : (fullySubtractiveProd d w).IsPrimitive)
    (z : ℂ) (hz : z ∈ spectrum ℂ ((fullySubtractiveProd d w).map (Int.cast : ℤ → ℂ)))
    (hne : z ≠ (perronRoot ((fullySubtractiveProd d w).map (Int.cast : ℤ → ℝ)) : ℂ)) :
    ‖z‖ < 1 := by
  by_cases hz0 : z = 0; · simp [hz0]
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hw : ∀ k : Fin d, k ∈ w := (fullySubtractiveProd_isPrimitive_iff hd w).mp hprim
  let A := fullySubtractiveProd d w
  let AR : Matrix (Fin d) (Fin d) ℝ := A.map (Int.cast : ℤ → ℝ)
  let AC : Matrix (Fin d) (Fin d) ℂ := A.map (Int.cast : ℤ → ℂ)
  have hirr_A : AR.IsIrreducible := (isPrimitive_map_intCast_iff.mpr hprim).isIrreducible
  have hw_rev : ∀ k : Fin d, k ∈ w.reverse := fun k ↦ List.mem_reverse.mpr (hw k)
  let C : Matrix (Fin d) (Fin d) ℝ := ((fullySubtractiveProd d w.reverse).map (Int.cast : ℤ → ℝ))ᵀ
  have hpos_C : C.IsStrictlyPositive := isStrictlyPositive_iff.mpr fun r c ↦ by
    change (0 : ℝ) < (fullySubtractiveProd d w.reverse c r : ℝ)
    exact Int.cast_pos.mpr (isStrictlyPositive_fullySubtractiveProd_of_forall_mem hw_rev c r)
  obtain ⟨s, hs_pos, μ_star, hμ_star_pos, hC_eig⟩ :=
    hpos_C.isPrimitive.isIrreducible.exists_mulVec_eq_smul
  let v_star : Fin d → ℝ := ∑ i : Fin d, μ_star i • fullySubtractiveRay i
  have hv_star_pos : ∀ j : Fin d, 0 < v_star j := ray_combo_pos hd hμ_star_pos
  have hv_star_ne : v_star ≠ 0 := fun h0 ↦ (hv_star_pos ⟨0, by omega⟩).ne' (congrFun h0 _)
  have hAv_star : AR *ᵥ v_star = s • v_star := by
    apply (fullySubtractiveBarycentricEquiv hd).injective
    rw [fullySubtractiveBarycentricEquiv_apply, fullySubtractiveBarycentric_mulVec_prod hd w v_star]
    change C *ᵥ fullySubtractiveBarycentric v_star =
      fullySubtractiveBarycentricEquiv hd (s • v_star)
    rw [fullySubtractiveBarycentric_sum_smul_ray hd, hC_eig, map_smul,
      fullySubtractiveBarycentricEquiv_apply, fullySubtractiveBarycentric_sum_smul_ray hd]
  have hs_eq := perronRoot_eq_of_isIrreducible_mulVec hirr_A hs_pos.le hv_star_pos hAv_star
  have hmk_D : Projectivization.mk ℝ v_star hv_star_ne ∈
      fullySubtractiveDomain d :=
    mk_mem_fullySubtractiveDomain_iff_barycentric.mpr
      ⟨1, one_ne_zero, μ_star, fun i ↦ (hμ_star_pos i).le, ⟨⟨0, by omega⟩, hμ_star_pos _⟩,
        one_smul ℝ v_star⟩
  have hmk_ww : Projectivization.mk ℝ v_star hv_star_ne ∈
      wordDomain (fullySubtractiveGL d)
        (fullySubtractiveDomain d) (w ++ w) := by
    rw [mem_wordDomain_iff]
    refine ⟨Projectivization.mk ℝ v_star hv_star_ne, hmk_D, ?_⟩
    rw [glIntAct_mk, Projectivization.mk_eq_mk_iff',
      coe_wordGL_fullySubtractiveGL, fullySubtractiveProd_append, map_intCast_mul]
    exact ⟨s * s, by rw [← mulVec_mulVec, hAv_star, mulVec_smul, hAv_star, smul_smul]⟩
  obtain ⟨u, hu_ne, hAC_u⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp (spectrum_transpose AC ▸ hz)
  let vC : Fin d → ℂ := fun i ↦ (v_star i : ℂ)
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
    Finset.exists_max_image Finset.univ (fun i : Fin d ↦ ‖u i‖) Finset.univ_nonempty
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_norm_eq : ‖u‖ = ‖u i₀‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (u i₀))).mpr fun i ↦ hi₀_max i (Finset.mem_univ i))
    (norm_le_pi_norm u i₀)
  let ζ : ℂ := z ^ 2 * u i₀
  have hζ_norm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr
    (mul_ne_zero (pow_ne_zero 2 hz0) (norm_ne_zero_iff.mp (hu_norm_eq ▸ hu_norm_pos.ne')))
  let θ : ℂ := starRingEnd ℂ ζ / (‖ζ‖ : ℂ)
  have hθ_norm : ‖θ‖ = 1 := by simp [θ, Complex.norm_real, div_self hζ_norm_pos.ne']
  let zR : Fin d → ℝ := fun j ↦ (θ * u j).re
  have hzR_mem : zR ∈ dualHyperplane v_star := by
    rw [mem_dualHyperplane_iff, dotProduct]
    have hre : ∑ j : Fin d, v_star j * (θ * u j).re = (θ * (vC ⬝ᵥ u)).re := by
      simp only [dotProduct, Finset.mul_sum]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show θ * (vC j * u j) = (v_star j : ℂ) * (θ * u j) by simp only [vC]; ring,
        Complex.re_ofReal_mul]
    rw [hre, horth, mul_zero, Complex.zero_re]
  have hzR_norm : ‖zR‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦
    (Real.norm_eq_abs _).le.trans <| (Complex.abs_re_le_norm _).trans <|
      by rw [norm_mul, hθ_norm, one_mul]; exact norm_le_pi_norm u j
  let B : Matrix (Fin d) (Fin d) ℝ := ((fullySubtractiveProd d (w ++ w)).map (Int.cast : ℤ → ℝ))ᵀ
  have hBzR_i₀ : (B *ᵥ zR) i₀ = ‖z‖ ^ 2 * ‖u‖ := by
    have hB_map : B.map Complex.ofReal = ACᵀ * ACᵀ := by
      simp only [B, AC, A, fullySubtractiveProd_append, map_intCast_mul, transpose_mul]
      ext r c; simp [Matrix.mul_apply]
    have hre_apply : (B *ᵥ zR) i₀ = (θ * ((B.map Complex.ofReal) *ᵥ u) i₀).re := by
      simp only [mulVec, dotProduct, zR, Matrix.map_apply, Finset.mul_sum]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show θ * ((B i₀ j : ℂ) * u j) = (B i₀ j : ℂ) * (θ * u j) by ring,
        Complex.re_ofReal_mul]
    have hAC_sq_u : (ACᵀ * ACᵀ) *ᵥ u = (z ^ 2) • u := by
      rw [← mulVec_mulVec, hAC_u, mulVec_smul, hAC_u, smul_smul, sq]
    rw [hre_apply, hB_map, hAC_sq_u, Pi.smul_apply, smul_eq_mul]
    have hθζ : θ * ζ = (‖ζ‖ : ℂ) := by
      simp only [θ]; rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ ζ) ζ, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq]; push_cast
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hζ_norm_pos.ne')
    change (θ * ζ).re = ‖z‖ ^ 2 * ‖u‖
    rw [hθζ, Complex.ofReal_re]; simp only [ζ, norm_mul, norm_pow, hu_norm_eq]
  have hnorm_B_le : ‖z‖ ^ 2 * ‖u‖ ≤ dualHyperplaneNorm B v_star * ‖u‖ :=
    calc ‖z‖ ^ 2 * ‖u‖ ≤ |‖z‖ ^ 2 * ‖u‖| := le_abs_self _
      _ = ‖(B *ᵥ zR) i₀‖ := by rw [hBzR_i₀, Real.norm_eq_abs]
      _ ≤ ‖B *ᵥ zR‖ := norm_le_pi_norm (B *ᵥ zR) i₀
      _ ≤ dualHyperplaneNorm B v_star * ‖zR‖ := norm_mulVec_le_dualHyperplaneNorm hzR_mem
      _ ≤ dualHyperplaneNorm B v_star * ‖u‖ :=
          mul_le_mul_of_nonneg_left hzR_norm (dualHyperplaneNorm_nonneg B v_star)
  have hsq_lt_one : ‖z‖ ^ 2 < 1 :=
    (le_of_mul_le_mul_right hnorm_B_le hu_norm_pos).trans_lt <| by
      rw [← projHyperplaneNorm_mk B hv_star_ne]
      exact (projHyperplaneNorm_le_projSetNorm hmk_ww).trans_lt
        (projSetNorm_transpose_fullySubtractiveProd_append_lt_one hd hw)
  nlinarith [norm_nonneg z]

/-- **Pisot property (`Matrix.IsNonnegPisot`) for primitive fully subtractive products**
(Theorem 1, part 2). -/
theorem isNonnegPisot_fullySubtractiveProd_of_isPrimitive {d : ℕ} (hd : 2 ≤ d) {w : List (Fin d)}
    (hprim : (fullySubtractiveProd d w).IsPrimitive) :
    IsNonnegPisot (fullySubtractiveProd d w) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact isNonnegPisot_of_isPrimitive_of_norm_lt_one hprim
    (norm_lt_one_of_mem_spectrum_fullySubtractiveProd hd hprim)

/-- **Pisot matrix property (`Matrix.IsPisotMatrix`) for primitive fully subtractive products**
(Theorem 1, part 2). -/
theorem isPisotMatrix_fullySubtractiveProd_of_isPrimitive {d : ℕ} (hd : 2 ≤ d) {w : List (Fin d)}
    (hprim : (fullySubtractiveProd d w).IsPrimitive) :
    (fullySubtractiveProd d w).IsPisotMatrix := by
  have _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  exact isPisotMatrix_of_isPrimitive_of_norm_lt_one hprim
    (norm_lt_one_of_mem_spectrum_fullySubtractiveProd hd hprim)

/-- **Pisot property of the fully subtractive monoid** (`arXiv:1506.03692v1`, Theorem 1):
for `2 ≤ d` and any finite word `w : List (Fin d)`, `fullySubtractiveProd d w` is primitive
if and only if all letters of `Fin d` occur in `w`, and every primitive product satisfies both
`IsNonnegPisot` and `Matrix.IsPisotMatrix`. -/
theorem fullySubtractive_primitive_iff_and_pisot {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d)) :
    ((fullySubtractiveProd d w).IsPrimitive ↔ ∀ k : Fin d, k ∈ w) ∧
      ((fullySubtractiveProd d w).IsPrimitive →
        IsNonnegPisot (fullySubtractiveProd d w) ∧
          (fullySubtractiveProd d w).IsPisotMatrix) :=
  ⟨fullySubtractiveProd_isPrimitive_iff hd w, fun hprim ↦
    ⟨isNonnegPisot_fullySubtractiveProd_of_isPrimitive hd hprim,
      isPisotMatrix_fullySubtractiveProd_of_isPrimitive hd hprim⟩⟩

end PisotTheorem


/-! ### 5. Shift-cocycle contraction corollaries -/


/-- For `2 ≤ d`, `n : ℕ`, and any infinite word `x : ℕ → Fin d`, the transposed fully subtractive
cocycle `B_n(x) = (A_n(x))ᵀ` is non-expanding (`≤ 1`) on `cocycleDomain ... n x`. -/
theorem projSetNorm_transpose_matCocycle_fullySubtractive_le_one {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (x : ℕ → Fin d) :
    projSetNorm
      (((matCocycle (fullySubtractiveGL d) n x : Matrix (Fin d) (Fin d) ℤ).map
        (Int.cast : ℤ → ℝ))ᵀ)
      (cocycleDomain (fullySubtractiveGL d)
        (fullySubtractiveDomain d) n x) ≤ 1 := by
  rw [matCocycle_eq_wordGL, coe_wordGL_fullySubtractiveGL, cocycleDomain_eq_wordDomain]
  exact projSetNorm_transpose_fullySubtractiveProd_wordDomain_le_one hd _

end Papers.arxiv_1506_03692
