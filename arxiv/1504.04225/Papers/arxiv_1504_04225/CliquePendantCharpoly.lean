module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifang Liu, Jie Xue, and Litao Guo,
   "On the second largest distance eigenvalue of a graph", arXiv:1504.04225v1,
   https://arxiv.org/abs/1504.04225v1. Original paper copyright (c) 2015 Ruifang Liu, Jie Xue,
   and Litao Guo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1504_04225.Preliminaries

/-!
# Distance Characteristic Polynomial of $K_s^t$ (Lemma 3.1)

Formalizes Lemma 3.1 of Section 3 for Ruifang Liu, Jie Xue, and Litao Guo,
*On the second largest distance eigenvalue of a graph* (`arXiv:1504.04225v1`): the distance
characteristic polynomial of the clique-pendant graph `cliquePendantGraph s t ht` (`2 ≤ t ≤ s`
and `1 ≤ t ≤ s`) over any commutative ring `R` and in factored real form over `ℝ`.

## Main declarations

- **Residual polynomials**: `cliquePendantCubicPoly`,
  `cliquePendantCubicPoly_def`, `cliquePendantCubicPoly_eval`, `cliquePendantCubicPoly_monic`,
  `cliquePendantCubicPoly_natDegree`, `cliquePendantQuadPoly`, `cliquePendantQuadPoly_def`,
  `cliquePendantQuadPoly_eval`, `cliquePendantQuadPoly_monic`, `cliquePendantQuadPoly_natDegree`.
- **Distance characteristic polynomials**:
  `distCharpoly_cliquePendantGraph_of_lt`, `distCharpoly_cliquePendantGraph_of_lt_real`,
  `distCharpoly_cliquePendantGraph_eq`, `distCharpoly_cliquePendantGraph_eq_real`.

## Source correspondence

Corresponds to `arXiv:1504.04225v1`, Section 3:
- Lemma 3.1: `cliquePendantCubicPoly`, `cliquePendantQuadPoly`,
  `distCharpoly_cliquePendantGraph_of_lt`, `distCharpoly_cliquePendantGraph_of_lt_real`,
  `distCharpoly_cliquePendantGraph_eq`, `distCharpoly_cliquePendantGraph_eq_real`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1504_04225

open SimpleGraph

section PolynomialFactors

/-- The cubic residual factor
`X^3 + (5 - s - 3*t)*X^2 + (6 - 4*s - 2*t - s*t)*X + (2 - 2*s - s*t)` of `K_s^t` (`s ≥ t + 1`). -/
noncomputable def cliquePendantCubicPoly (s t : ℕ) (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ 3 +
    ((5 : R[X]) - (s : R[X]) - 3 * (t : R[X])) * Polynomial.X ^ 2 +
    ((6 : R[X]) - 4 * (s : R[X]) - 2 * (t : R[X]) - (s : R[X]) * (t : R[X])) * Polynomial.X +
    ((2 : R[X]) - 2 * (s : R[X]) - (s : R[X]) * (t : R[X]))

/-- The quadratic residual factor `X^2 + (4 - 4*t)*X + (2 - 2*t - t^2)` of `K_t^t`. -/
noncomputable def cliquePendantQuadPoly (t : ℕ) (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ 2 + ((4 : R[X]) - 4 * (t : R[X])) * Polynomial.X +
    ((2 : R[X]) - 2 * (t : R[X]) - (t : R[X]) ^ 2)

theorem cliquePendantCubicPoly_def (s t : ℕ) (R : Type*) [CommRing R] :
    cliquePendantCubicPoly s t R =
      Polynomial.X ^ 3 +
        ((5 : R[X]) - (s : R[X]) - 3 * (t : R[X])) * Polynomial.X ^ 2 +
        ((6 : R[X]) - 4 * (s : R[X]) - 2 * (t : R[X]) - (s : R[X]) * (t : R[X])) * Polynomial.X +
        ((2 : R[X]) - 2 * (s : R[X]) - (s : R[X]) * (t : R[X])) := rfl

theorem cliquePendantQuadPoly_def (t : ℕ) (R : Type*) [CommRing R] :
    cliquePendantQuadPoly t R =
      Polynomial.X ^ 2 + ((4 : R[X]) - 4 * (t : R[X])) * Polynomial.X +
        ((2 : R[X]) - 2 * (t : R[X]) - (t : R[X]) ^ 2) := rfl

/-- Evaluation of `cliquePendantCubicPoly s t R` at `x : R`. -/
theorem cliquePendantCubicPoly_eval (s t : ℕ) (R : Type*) [CommRing R] (x : R) :
    (cliquePendantCubicPoly s t R).eval x =
      x ^ 3 + (5 - (s : R) - 3 * (t : R)) * x ^ 2 +
        (6 - 4 * (s : R) - 2 * (t : R) - (s : R) * (t : R)) * x +
        (2 - 2 * (s : R) - (s : R) * (t : R)) := by
  rw [cliquePendantCubicPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast]

/-- Evaluation of `cliquePendantQuadPoly t R` at `x : R`. -/
theorem cliquePendantQuadPoly_eval (t : ℕ) (R : Type*) [CommRing R] (x : R) :
    (cliquePendantQuadPoly t R).eval x =
      x ^ 2 + (4 - 4 * (t : R)) * x + (2 - 2 * (t : R) - (t : R) ^ 2) := by
  rw [cliquePendantQuadPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast]

private lemma cliquePendantCubicPoly_tail_deg_lt (s t : ℕ) (R : Type*) [CommRing R]
    [Nontrivial R] :
    (((5 : R[X]) - (s : R[X]) - 3 * (t : R[X])) * Polynomial.X ^ 2 +
      (((6 : R[X]) - 4 * (s : R[X]) - 2 * (t : R[X]) - (s : R[X]) * (t : R[X])) * Polynomial.X +
      ((2 : R[X]) - 2 * (s : R[X]) - (s : R[X]) * (t : R[X])))).degree <
        (Polynomial.X ^ 3 : R[X]).degree := by
  rw [Polynomial.degree_X_pow]
  compute_degree!

/-- `cliquePendantCubicPoly s t R` is monic over any commutative ring `R`. -/
theorem cliquePendantCubicPoly_monic (s t : ℕ) (R : Type*) [CommRing R] :
    (cliquePendantCubicPoly s t R).Monic := by
  nontriviality R
  rw [cliquePendantCubicPoly_def, add_assoc, add_assoc]
  exact (Polynomial.monic_X_pow 3).add_of_left (cliquePendantCubicPoly_tail_deg_lt s t R)

/-- Over `ℝ`, `cliquePendantCubicPoly s t ℝ` has degree `3`. -/
theorem cliquePendantCubicPoly_natDegree (s t : ℕ) :
    (cliquePendantCubicPoly s t ℝ).natDegree = 3 := by
  rw [cliquePendantCubicPoly_def, add_assoc, add_assoc]
  have hlt :
      (((5 : ℝ[X]) - (s : ℝ[X]) - 3 * (t : ℝ[X])) * Polynomial.X ^ 2 +
        (((6 : ℝ[X]) - 4 * (s : ℝ[X]) - 2 * (t : ℝ[X]) - (s : ℝ[X]) * (t : ℝ[X])) *
          Polynomial.X +
        ((2 : ℝ[X]) - 2 * (s : ℝ[X]) - (s : ℝ[X]) * (t : ℝ[X])))).natDegree <
          (Polynomial.X ^ 3 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    compute_degree!
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma cliquePendantQuadPoly_tail_deg_lt (t : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (((4 : R[X]) - 4 * (t : R[X])) * Polynomial.X +
      ((2 : R[X]) - 2 * (t : R[X]) - (t : R[X]) ^ 2)).degree <
        (Polynomial.X ^ 2 : R[X]).degree := by
  rw [Polynomial.degree_X_pow]
  compute_degree!

/-- `cliquePendantQuadPoly t R` is monic over any commutative ring `R`. -/
theorem cliquePendantQuadPoly_monic (t : ℕ) (R : Type*) [CommRing R] :
    (cliquePendantQuadPoly t R).Monic := by
  nontriviality R
  rw [cliquePendantQuadPoly_def, add_assoc]
  exact (Polynomial.monic_X_pow 2).add_of_left (cliquePendantQuadPoly_tail_deg_lt t R)

/-- Over `ℝ`, `cliquePendantQuadPoly t ℝ` has degree `2`. -/
theorem cliquePendantQuadPoly_natDegree (t : ℕ) :
    (cliquePendantQuadPoly t ℝ).natDegree = 2 := by
  rw [cliquePendantQuadPoly_def, add_assoc]
  have hlt :
      (((4 : ℝ[X]) - 4 * (t : ℝ[X])) * Polynomial.X +
        ((2 : ℝ[X]) - 2 * (t : ℝ[X]) - (t : ℝ[X]) ^ 2)).natDegree <
          (Polynomial.X ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    compute_degree!
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma real_quad_factor_eq :
    (Polynomial.X ^ 2 + 4 * Polynomial.X + 2 : ℝ[X]) =
      (Polynomial.X + 2 - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) := by
  have hsq : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
    rw [← Polynomial.C_pow, Real.sq_sqrt (by norm_num)]
    exact map_ofNat Polynomial.C 2
  ring_nf
  rw [hsq]
  ring

end PolynomialFactors

section CharpolyReduction

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private def cpVertexEquiv {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) :
    (Fin 2 ⊕ Fin (s - t)) ⊕ ({j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2) ≃ Fin s ⊕ Fin t :=
  let m := s - t
  let j0 : Fin t := ⟨0, ht1⟩
  let splitS : Fin t ⊕ Fin m ≃ Fin s := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))
  let toFun : (Fin 2 ⊕ Fin m) ⊕ ({j : Fin t // j ≠ j0} × Fin 2) → Fin s ⊕ Fin t
    | .inl (.inl 0) => .inl (splitS (.inl j0))
    | .inl (.inl 1) => .inr j0
    | .inl (.inr k) => .inl (splitS (.inr k))
    | .inr ⟨j, 0⟩ => .inl (splitS (.inl j.1))
    | .inr ⟨j, 1⟩ => .inr j.1
  let invFun : Fin s ⊕ Fin t → (Fin 2 ⊕ Fin m) ⊕ ({j : Fin t // j ≠ j0} × Fin 2)
    | .inl i =>
        match splitS.symm i with
        | .inl j => if h : j = j0 then .inl (.inl 0) else .inr ⟨⟨j, h⟩, 0⟩
        | .inr k => .inl (.inr k)
    | .inr j =>
        if h : j = j0 then .inl (.inl 1) else .inr ⟨⟨j, h⟩, 1⟩
  have hleft (x : (Fin 2 ⊕ Fin m) ⊕ ({j : Fin t // j ≠ j0} × Fin 2)) : invFun (toFun x) = x := by
    rcases x with (a | k) | ⟨⟨j, hj⟩, a⟩
    · fin_cases a
      · simp [toFun, invFun, splitS]
      · simp [toFun, invFun]
    · simp [toFun, invFun, splitS]
    · fin_cases a
      · simp [toFun, invFun, splitS, hj]
      · simp [toFun, invFun, hj]
  have hright (y : Fin s ⊕ Fin t) : toFun (invFun y) = y := by
    rcases y with i | j
    · dsimp [invFun]
      cases h : splitS.symm i with
      | inl j =>
          by_cases hj : j = j0
          · subst hj
            exact congrArg (Sum.inl (β := Fin t)) ((Equiv.symm_apply_eq splitS).mp h).symm
          · simp [toFun, hj, ← h]
      | inr k => simp [toFun, ← h]
    · dsimp [invFun]
      by_cases hj : j = j0
      · subst hj; simp [toFun]
      · simp [toFun, hj]
  ⟨toFun, invFun, hleft, hright⟩

private lemma splitS_inl_eq_castLE {s t : ℕ} (ht : t ≤ s) (j : Fin t) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inl j) = Fin.castLE ht j := by
  ext; simp

private lemma splitS_inr_ne_castLE {s t : ℕ} (ht : t ≤ s) (k : Fin (s - t)) (j : Fin t) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k) ≠ Fin.castLE ht j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
    Fin.val_natAdd, Fin.val_castLE] at hv
  have hlt : j.1 < t := j.isLt
  omega

private lemma charmatrix_cp_entry_fin2 {s t : ℕ} (ht : t ≤ s) (R : Type*) [CommRing R]
    (j₁ j₂ : Fin t) (a₁ a₂ : Fin 2) :
    let v (j : Fin t) (a : Fin 2) : Fin s ⊕ Fin t :=
      if a = 0 then .inl (Fin.castLE ht j) else .inr j
    ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix (v j₁ a₁) (v j₂ a₂) =
      if j₁ = j₂ then
        match a₁, a₂ with | 0, 0 => Polynomial.X | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => Polynomial.X
      else
        match a₁, a₂ with | 0, 0 => -1 | 0, 1 => -2 | 1, 0 => -2 | 1, 1 => -3 := by
  dsimp only
  by_cases hj : j₁ = j₂
  · subst hj
    rcases fin_two_cases a₁ with rfl | rfl <;> rcases fin_two_cases a₂ with rfl | rfl
    · simp
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr, distanceMatrix_apply,
        dist_cliquePendantGraph_inl_inr]
      simp
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, distanceMatrix_apply,
        dist_cliquePendantGraph_inr_inl]
      simp
    · simp
  · have hcast : Fin.castLE ht j₁ ≠ Fin.castLE ht j₂ := fun h ↦ hj (Fin.castLE_injective ht h)
    rcases fin_two_cases a₁ with rfl | rfl <;> rcases fin_two_cases a₂ with rfl | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
        (.inl (Fin.castLE ht j₁)) (.inl (Fin.castLE ht j₂)) = -1
      rw [Matrix.charmatrix_apply_ne _ _ _ (mt Sum.inl.inj hcast), distanceMatrix_apply,
        dist_cliquePendantGraph_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hcast]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
        (.inl (Fin.castLE ht j₁)) (.inr j₂) = -2
      rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr, distanceMatrix_apply,
        dist_cliquePendantGraph_inl_inr, ite_eq_right_iff.mpr fun h ↦ absurd h hcast]
      simp [Polynomial.C_ofNat]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
        (.inr j₁) (.inl (Fin.castLE ht j₂)) = -2
      rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, distanceMatrix_apply,
        dist_cliquePendantGraph_inr_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hcast.symm]
      simp [Polynomial.C_ofNat]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix (.inr j₁) (.inr j₂) = -3
      rw [Matrix.charmatrix_apply_ne _ _ _ (mt Sum.inr.inj hj), distanceMatrix_apply,
        dist_cliquePendantGraph_inr_inr, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      simp [Polynomial.C_ofNat]

private lemma charmatrix_cp_fin2_tail {s t : ℕ} (ht : t ≤ s) (R : Type*) [CommRing R]
    (j : Fin t) (a : Fin 2) (k : Fin (s - t)) :
    ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
      (if a = 0 then .inl (Fin.castLE ht j) else .inr j)
      (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k))) =
      if a = 0 then -1 else -2 := by
  have hne := (splitS_inr_ne_castLE ht k j).symm
  rcases fin_two_cases a with rfl | rfl
  · change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
      (.inl (Fin.castLE ht j)) (.inl _) = -1
    rw [Matrix.charmatrix_apply_ne _ _ _ (mt Sum.inl.inj hne), distanceMatrix_apply,
      dist_cliquePendantGraph_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp
  · change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix (.inr j) (.inl _) = -2
    rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, distanceMatrix_apply,
      dist_cliquePendantGraph_inr_inl, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    simp [Polynomial.C_ofNat]

private lemma charmatrix_cp_tail_fin2 {s t : ℕ} (ht : t ≤ s) (R : Type*) [CommRing R]
    (k : Fin (s - t)) (j : Fin t) (a : Fin 2) :
    ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
      (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k)))
      (if a = 0 then .inl (Fin.castLE ht j) else .inr j) =
      if a = 0 then -1 else -2 := by
  have hne := splitS_inr_ne_castLE ht k j
  rcases fin_two_cases a with rfl | rfl
  · change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
      (.inl _) (.inl (Fin.castLE ht j)) = -1
    rw [Matrix.charmatrix_apply_ne _ _ _ (mt Sum.inl.inj hne), distanceMatrix_apply,
      dist_cliquePendantGraph_inl_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp
  · change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix (.inl _) (.inr j) = -2
    rw [Matrix.charmatrix_apply_ne _ _ _ Sum.inl_ne_inr, distanceMatrix_apply,
      dist_cliquePendantGraph_inl_inr, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp [Polynomial.C_ofNat]

private lemma charmatrix_cp_tail_tail {s t : ℕ} (ht : t ≤ s) (R : Type*) [CommRing R]
    (k₁ k₂ : Fin (s - t)) :
    ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
      (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₁)))
      (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₂))) =
      if k₁ = k₂ then Polynomial.X else -1 := by
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · have hne : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₁) ≠
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₂) :=
      fun h ↦ hk (Sum.inr.inj ((Equiv.injective _) h))
    change ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix (.inl _) (.inl _) = _
    rw [Matrix.charmatrix_apply_ne _ _ _ (mt Sum.inl.inj hne), distanceMatrix_apply,
      dist_cliquePendantGraph_inl_inl]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    simp

private lemma cp_sum_pair_col {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R]
    (j₀ : Fin t) (a b : Fin 2) :
    (∑ j : Fin t, ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
      (if a = 0 then .inl (Fin.castLE ht j₀) else .inr j₀)
      (if b = 0 then .inl (Fin.castLE ht j) else .inr j)) =
      match a, b with
      | 0, 0 => Polynomial.X - ((t : R[X]) - 1)
      | 0, 1 => -(2 * (t : R[X]) - 1)
      | 1, 0 => -(2 * (t : R[X]) - 1)
      | 1, 1 => Polynomial.X - 3 * ((t : R[X]) - 1) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hdiag := charmatrix_cp_entry_fin2 ht R j₀ j₀ a b
  have hoff : ∀ j ∈ Finset.univ.erase j₀,
      ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix
        (if a = 0 then .inl (Fin.castLE ht j₀) else .inr j₀)
        (if b = 0 then .inl (Fin.castLE ht j) else .inr j) =
        match a, b with | 0, 0 => -1 | 0, 1 => -2 | 1, 0 => -2 | 1, 1 => -3 := by
    intro j hj
    rw [charmatrix_cp_entry_fin2 ht R j₀ j a b]
    have hne : j₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    fin_cases a <;> fin_cases b <;> rfl
  rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub ht1, Nat.cast_one]
  fin_cases a <;> fin_cases b <;> simp only [↓reduceIte] <;> ring

private noncomputable def cpHeadS (s : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    Matrix ({j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2) (Fin 2 ⊕ Fin (s - t)) R[X] :=
  Matrix.of fun p q ↦ match q with | .inl b => if p.2 = b then 1 else 0 | .inr _ => 0

private lemma cp_head_L_row {s t : ℕ} (ht1 : 1 ≤ t) (R : Type*) [CommRing R]
    (Z : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ ({j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2))
      ((Fin 2 ⊕ Fin (s - t)) ⊕ ({j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2)) R[X])
    (p : {j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2)
    (col : (Fin 2 ⊕ Fin (s - t)) ⊕ ({j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2)) :
    let T := {j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2;
    let L : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ T) ((Fin 2 ⊕ Fin (s - t)) ⊕ T) R[X] :=
      Matrix.fromBlocks 1 0 (-cpHeadS s ht1 R) 1;
    (L * Z) (.inr p) col = Z (.inr p) col - Z (.inl (.inl p.2)) col := by
  classical
  dsimp only
  let T := {j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2
  let L : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ T) ((Fin 2 ⊕ Fin (s - t)) ⊕ T) R[X] :=
    Matrix.fromBlocks 1 0 (-cpHeadS s ht1 R) 1
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hleft : (∑ x : Fin 2 ⊕ Fin (s - t), L (.inr p) (.inl x) * Z (.inl x) col) =
      -Z (.inl (.inl p.2)) col := by
    simp only [L, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    rw [Fintype.sum_sum_type, Finset.sum_eq_single p.2]
    · simp [cpHeadS]
    · intro r _ hr; simp [cpHeadS, hr.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hright : (∑ q : T, L (.inr p) (.inr q) * Z (.inr q) col) = Z (.inr p) col := by
    simp [L, Matrix.one_apply]
  rw [hleft, hright]
  ring

private lemma cp_head_NU_col {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R]
    (row : (Fin 2 ⊕ Fin (s - t)) ⊕ ({j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2))
    (q : Fin 2 ⊕ Fin (s - t)) :
    let e := cpVertexEquiv ht ht1;
    let T := {j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2;
    let N : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ T) ((Fin 2 ⊕ Fin (s - t)) ⊕ T) R[X] :=
      ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix.submatrix e e;
    let U : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ T) ((Fin 2 ⊕ Fin (s - t)) ⊕ T) R[X] :=
      Matrix.fromBlocks 1 0 (cpHeadS s ht1 R) 1;
    (N * U) row (.inl q) = match q with
      | .inr k => N row (.inl (.inr k))
      | .inl b =>
          N row (.inl (.inl b)) + ∑ j : {j : Fin t // j ≠ ⟨0, ht1⟩}, N row (.inr (j, b)) := by
  classical
  dsimp only
  let T := {j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2
  let e := cpVertexEquiv ht ht1
  let N : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ T) ((Fin 2 ⊕ Fin (s - t)) ⊕ T) R[X] :=
    ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix.submatrix e e
  let S := cpHeadS s ht1 R
  let U : Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ T) ((Fin 2 ⊕ Fin (s - t)) ⊕ T) R[X] :=
    Matrix.fromBlocks 1 0 S 1
  rcases q with b | k
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft : (∑ x : Fin 2 ⊕ Fin (s - t), N row (.inl x) * U (.inl x) (.inl (.inl b))) =
        N row (.inl (.inl b)) := by
      simp only [U, Matrix.fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single (.inl b)]
      · simp
      · intro x _ hx; simp [Matrix.one_apply_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hright :
        (∑ p : T, N row (.inr p) * U (.inr p) (.inl (.inl b))) =
          ∑ j : {j : Fin t // j ≠ ⟨0, ht1⟩}, N row (.inr (j, b)) := by
      simp only [U, Matrix.fromBlocks_apply₂₁]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp [S, cpHeadS]
      · intro a _ ha
        simp only [S, cpHeadS, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hleft, hright]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft : (∑ x : Fin 2 ⊕ Fin (s - t), N row (.inl x) * U (.inl x) (.inl (.inr k))) =
        N row (.inl (.inr k)) := by
      simp only [U, Matrix.fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single (.inr k)]
      · simp
      · intro x _ hx; simp [Matrix.one_apply_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hright : (∑ p : T, N row (.inr p) * U (.inr p) (.inl (.inr k))) = 0 := by
      simp [U, S, cpHeadS]
    rw [hleft, hright, add_zero]

private abbrev CpHeadTail {t : ℕ} (ht1 : 1 ≤ t) : Type :=
  {j : Fin t // j ≠ ⟨0, ht1⟩} × Fin 2

private noncomputable abbrev cpHeadRawCharmat {s t : ℕ} (ht : t ≤ s)
    (R : Type*) [CommRing R] :
    Matrix (Fin s ⊕ Fin t) (Fin s ⊕ Fin t) R[X] :=
  ((cliquePendantGraph s t ht).distanceMatrix R).charmatrix

private noncomputable abbrev cpHeadCharmat {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t)
    (R : Type*) [CommRing R] :
    Matrix ((Fin 2 ⊕ Fin (s - t)) ⊕ CpHeadTail ht1)
      ((Fin 2 ⊕ Fin (s - t)) ⊕ CpHeadTail ht1) R[X] :=
  (cpHeadRawCharmat ht R).submatrix (cpVertexEquiv ht ht1) (cpVertexEquiv ht ht1)

private noncomputable abbrev cpHeadL {m n : Type*} [DecidableEq m] [DecidableEq n] {α : Type*}
    [Zero α] [One α] [Neg α] (S : Matrix n m α) : Matrix (m ⊕ n) (m ⊕ n) α :=
  Matrix.fromBlocks 1 0 (-S) 1

private noncomputable abbrev cpHeadU {m n : Type*} [DecidableEq m] [DecidableEq n] {α : Type*}
    [Zero α] [One α] (S : Matrix n m α) : Matrix (m ⊕ n) (m ⊕ n) α :=
  Matrix.fromBlocks 1 0 S 1

private lemma cpVertexEquiv_inl_inl {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (c : Fin 2) :
    cpVertexEquiv ht ht1 (.inl (.inl c)) =
      if c = 0 then .inl (Fin.castLE ht ⟨0, ht1⟩) else .inr ⟨0, ht1⟩ := by
  fin_cases c <;> [exact congrArg Sum.inl (splitS_inl_eq_castLE ht ⟨0, ht1⟩); rfl]

private lemma cpVertexEquiv_inr {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t)
    (j : {j : Fin t // j ≠ ⟨0, ht1⟩}) (c : Fin 2) :
    cpVertexEquiv ht ht1 (.inr (j, c)) =
      if c = 0 then .inl (Fin.castLE ht j.1) else .inr j.1 := by
  fin_cases c <;> [exact congrArg Sum.inl (splitS_inl_eq_castLE ht j.1); rfl]

private lemma cp_head_NU_pair {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R]
    (j₀ : {j : Fin t // j ≠ ⟨0, ht1⟩}) (a b : Fin 2) :
    let M := cpHeadRawCharmat ht R;
    let N := cpHeadCharmat ht ht1 R;
    let U := cpHeadU (cpHeadS s ht1 R);
    (N * U) (.inr (j₀, a)) (.inl (.inl b)) =
      ∑ j : Fin t,
        M (if a = 0 then .inl (Fin.castLE ht j₀.1) else .inr j₀.1)
          (if b = 0 then .inl (Fin.castLE ht j) else .inr j) := by
  classical
  dsimp only
  let j0 : Fin t := ⟨0, ht1⟩
  let e := cpVertexEquiv ht ht1
  let M := cpHeadRawCharmat ht R
  have he_inl : ∀ c, e (.inl (.inl c)) = _ := cpVertexEquiv_inl_inl ht ht1
  have he_inr : ∀ j c, e (.inr (j, c)) = _ := cpVertexEquiv_inr ht ht1
  rw [cp_head_NU_col ht ht1 R]
  change M (e (.inr (j₀, a))) (e (.inl (.inl b))) +
      ∑ j : {j : Fin t // j ≠ j0}, M (e (.inr (j₀, a))) (e (.inr (j, b))) = _
  rw [he_inl, he_inr]
  simp_rw [he_inr]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  congr 1
  let eqv : {j : Fin t // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
    Equiv.subtypeEquivRight fun j ↦ by simp [Finset.mem_erase]
  exact ((Fintype.sum_equiv eqv _ (fun j : ↥(Finset.univ.erase j0) ↦
      M (if a = 0 then .inl (Fin.castLE ht j₀.1) else .inr j₀.1)
        (if b = 0 then .inl (Fin.castLE ht j.1) else .inr j.1)) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort (Finset.univ.erase j0) fun j ↦
      M (if a = 0 then .inl (Fin.castLE ht j₀.1) else .inr j₀.1)
        (if b = 0 then .inl (Fin.castLE ht j) else .inr j))).symm

private lemma cp_head_NU_head {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R]
    (a b : Fin 2) :
    let M := cpHeadRawCharmat ht R;
    let N := cpHeadCharmat ht ht1 R;
    let U := cpHeadU (cpHeadS s ht1 R);
    (N * U) (.inl (.inl a)) (.inl (.inl b)) =
      ∑ j : Fin t,
        M (if a = 0 then .inl (Fin.castLE ht ⟨0, ht1⟩) else .inr ⟨0, ht1⟩)
          (if b = 0 then .inl (Fin.castLE ht j) else .inr j) := by
  classical
  dsimp only
  let j0 : Fin t := ⟨0, ht1⟩
  let e := cpVertexEquiv ht ht1
  let M := cpHeadRawCharmat ht R
  have he_inl : ∀ c, e (.inl (.inl c)) = _ := cpVertexEquiv_inl_inl ht ht1
  have he_inr : ∀ j c, e (.inr (j, c)) = _ := cpVertexEquiv_inr ht ht1
  rw [cp_head_NU_col ht ht1 R]
  change M (e (.inl (.inl a))) (e (.inl (.inl b))) +
      ∑ j : {j : Fin t // j ≠ j0}, M (e (.inl (.inl a))) (e (.inr (j, b))) = _
  rw [he_inl, he_inl]
  simp_rw [he_inr]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
  congr 1
  let eqv : {j : Fin t // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
    Equiv.subtypeEquivRight fun j ↦ by simp [Finset.mem_erase]
  exact ((Fintype.sum_equiv eqv _ (fun j : ↥(Finset.univ.erase j0) ↦
      M (if a = 0 then .inl (Fin.castLE ht j0) else .inr j0)
        (if b = 0 then .inl (Fin.castLE ht j.1) else .inr j.1)) fun _ ↦ rfl).trans
    (Finset.sum_coe_sort (Finset.univ.erase j0) fun j ↦
      M (if a = 0 then .inl (Fin.castLE ht j0) else .inr j0)
        (if b = 0 then .inl (Fin.castLE ht j) else .inr j))).symm

private lemma cp_head_LNU {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    let N := cpHeadCharmat ht ht1 R;
    let S := cpHeadS s ht1 R;
    cpHeadL S * N * cpHeadU S = Matrix.fromBlocks (N.toBlocks₁₁ + N.toBlocks₁₂ * S) N.toBlocks₁₂
      (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S))
      (-S * N.toBlocks₁₂ + N.toBlocks₂₂) := by
  dsimp only
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks (cpHeadCharmat ht ht1 R)]
  simp only [cpHeadL, cpHeadU, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

private lemma cp_head_BL_eq_zero {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    let N := cpHeadCharmat ht ht1 R;
    let S := cpHeadS s ht1 R;
    -S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S) = 0 := by
  classical
  dsimp only
  let e := cpVertexEquiv ht ht1
  let M := cpHeadRawCharmat ht R
  let N := cpHeadCharmat ht ht1 R
  let S := cpHeadS s ht1 R
  let L := cpHeadL S
  let U := cpHeadU S
  ext p q : 1
  have hLNU_eq :
      (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S)) p q =
        (L * (N * U)) (.inr p) (.inl q) := by
    rw [← Matrix.mul_assoc, cp_head_LNU ht ht1 R, Matrix.fromBlocks_apply₂₁]
  rw [hLNU_eq, cp_head_L_row ht1 R (N * U) p (.inl q)]
  rcases p with ⟨j₀, a⟩
  rcases q with b | k
  · rw [cp_head_NU_pair ht ht1 R, cp_head_NU_head ht ht1 R, cp_sum_pair_col ht ht1 R j₀.1 a b,
      cp_sum_pair_col ht ht1 R ⟨0, ht1⟩ a b, sub_self]
    rfl
  · rw [cp_head_NU_col ht ht1 R, cp_head_NU_col ht ht1 R]
    change M (e (.inr (j₀, a))) (e (.inl (.inr k))) -
        M (e (.inl (.inl a))) (e (.inl (.inr k))) = 0
    rw [cpVertexEquiv_inr ht ht1, cpVertexEquiv_inl_inl ht ht1]
    change M _ (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k))) -
        M _ (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k))) = 0
    dsimp only [M, cpHeadRawCharmat]
    rw [charmatrix_cp_fin2_tail ht R, charmatrix_cp_fin2_tail ht R, sub_self]

private lemma cp_head_BR_det_eq {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    let N := cpHeadCharmat ht ht1 R;
    let S := cpHeadS s ht1 R;
    (-S * N.toBlocks₁₂ + N.toBlocks₂₂).det =
      (Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) := by
  classical
  dsimp only
  let j0 : Fin t := ⟨0, ht1⟩
  let N := cpHeadCharmat ht ht1 R
  let S := cpHeadS s ht1 R
  let L := cpHeadL S
  let e := cpVertexEquiv ht ht1
  let M := cpHeadRawCharmat ht R
  let M₁ : Matrix (CpHeadTail ht1) (CpHeadTail ht1) R[X] := Matrix.of fun (p q : CpHeadTail ht1) ↦
    if p.1 = q.1 then
      match p.2, q.2 with
      | 0, 0 => Polynomial.X + 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => Polynomial.X + 3
    else 0
  have hBR : -S * N.toBlocks₁₂ + N.toBlocks₂₂ = M₁ := by
    ext ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ : 1
    have hLNU_eq : (-S * N.toBlocks₁₂ + N.toBlocks₂₂) (j₁, a₁) (j₂, a₂) =
        (L * N) (.inr (j₁, a₁)) (.inr (j₂, a₂)) := by
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks N]
      simp only [L, cpHeadL, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.one_mul,
        Matrix.zero_mul, add_zero, Matrix.fromBlocks_apply₂₂]
    rw [hLNU_eq, cp_head_L_row ht1 R N (j₁, a₁) (.inr (j₂, a₂))]
    change M (e (.inr (j₁, a₁))) (e (.inr (j₂, a₂))) -
        M (e (.inl (.inl a₁))) (e (.inr (j₂, a₂))) = _
    rw [cpVertexEquiv_inr ht ht1, cpVertexEquiv_inr ht ht1, cpVertexEquiv_inl_inl ht ht1]
    dsimp only [M, cpHeadRawCharmat]
    rw [charmatrix_cp_entry_fin2, charmatrix_cp_entry_fin2]
    have h0ne : j0 ≠ j₂.1 := j₂.2.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0ne]
    by_cases hj : j₁ = j₂
    · subst hj
      fin_cases a₁ <;> fin_cases a₂ <;> simp [M₁] <;> ring
    · have hjval : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjval]
      simp only [M₁, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      fin_cases a₁ <;> fin_cases a₂ <;> simp
  rw [hBR]
  have hbt : M₁.BlockTriangular Prod.fst := fun p q hpq ↦ by simp [M₁, ne_of_gt hpq]
  rw [hbt.det_fintype]
  have hblock (k : {j : Fin t // j ≠ j0}) :
      (M₁.toSquareBlock Prod.fst k).det = Polynomial.X ^ 2 + 4 * Polynomial.X + 2 := by
    let eqv : Fin 2 ≃ {p : CpHeadTail ht1 // p.1 = k} :=
      { toFun := fun a ↦ ⟨(k, a), rfl⟩, invFun := fun p ↦ p.1.2,
        left_inv := fun _ ↦ rfl, right_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl) }
    rw [← Matrix.det_reindex_self eqv.symm (M₁.toSquareBlock Prod.fst k)]
    have hre : Matrix.reindex eqv.symm eqv.symm (M₁.toSquareBlock Prod.fst k) =
        Matrix.of fun (a b : Fin 2) ↦
          match a, b with
          | 0, 0 => Polynomial.X + 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => Polynomial.X + 3 := by
      ext a b : 1
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.toSquareBlock_def]
      all_goals dsimp [M₁, eqv]; simp
    rw [hre, Matrix.det_fin_two]; simp only [Matrix.of_apply]; ring
  simp_rw [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_subtype_eq]

private lemma cp_head_K_eq {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    let N := cpHeadCharmat ht ht1 R;
    N.toBlocks₁₁ + N.toBlocks₁₂ * cpHeadS s ht1 R =
      Matrix.fromBlocks
        (Matrix.of fun (a b : Fin 2) ↦
          match a, b with
          | 0, 0 => Polynomial.X - ((t : R[X]) - 1)
          | 0, 1 => -(2 * (t : R[X]) - 1)
          | 1, 0 => -(2 * (t : R[X]) - 1)
          | 1, 1 => Polynomial.X - 3 * ((t : R[X]) - 1))
        (Matrix.of fun (a : Fin 2) (_ : Fin (s - t)) ↦ if a = 0 then (-1 : R[X]) else -2)
        (Matrix.of fun (_ : Fin (s - t)) (b : Fin 2) ↦
          if b = 0 then -(t : R[X]) else -2 * (t : R[X]))
        (Matrix.of fun (k₁ k₂ : Fin (s - t)) ↦
          if k₁ = k₂ then Polynomial.X else (-1 : R[X])) := by
  classical
  dsimp only
  let j0 : Fin t := ⟨0, ht1⟩
  let e := cpVertexEquiv ht ht1
  let M := cpHeadRawCharmat ht R
  let N := cpHeadCharmat ht ht1 R
  let S := cpHeadS s ht1 R
  let U := cpHeadU S
  have he_inl : ∀ c, e (.inl (.inl c)) = _ := cpVertexEquiv_inl_inl ht ht1
  have he_inr : ∀ j c, e (.inr (j, c)) = _ := cpVertexEquiv_inr ht ht1
  have hK_entry (r q : Fin 2 ⊕ Fin (s - t)) :
      (N.toBlocks₁₁ + N.toBlocks₁₂ * S) r q = (N * U) (.inl r) (.inl q) := by
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks N]
    simp [U, cpHeadU, Matrix.fromBlocks_multiply]
  ext r q : 1
  rcases r with a | k₁ <;> rcases q with b | k₂
  · rw [hK_entry, cp_head_NU_head ht ht1 R, cp_sum_pair_col ht ht1 R]; simp
  · rw [hK_entry, cp_head_NU_col ht ht1 R]
    change M (e (.inl (.inl a))) (e (.inl (.inr k₂))) = _
    rw [he_inl]
    change M _ (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₂))) = _
    dsimp only [M, cpHeadRawCharmat]; rw [charmatrix_cp_fin2_tail ht R]; simp
  · rw [hK_entry, cp_head_NU_col ht ht1 R]
    change M (e (.inl (.inr k₁))) (e (.inl (.inl b))) +
        ∑ j : {j : Fin t // j ≠ j0}, M (e (.inl (.inr k₁))) (e (.inr (j, b))) = _
    rw [he_inl]
    simp_rw [he_inr]
    change M (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₁))) _ +
        ∑ j : {j : Fin t // j ≠ j0},
          M (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₁))) _ = _
    dsimp only [M, cpHeadRawCharmat]; simp_rw [charmatrix_cp_tail_fin2 ht R]
    have hcard : Fintype.card {j : Fin t // j ≠ j0} = t - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_sub ht1, Nat.cast_one]
    fin_cases b <;> simp <;> ring
  · rw [hK_entry, cp_head_NU_col ht ht1 R]
    change M (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₁)))
        (.inl ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))) (.inr k₂))) = _
    dsimp only [M, cpHeadRawCharmat]; rw [charmatrix_cp_tail_tail ht R]; simp

private lemma cp_head_step_det {s t : ℕ} (ht : t ≤ s) (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    distCharpoly (cliquePendantGraph s t ht) R =
      (Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) *
        (Matrix.fromBlocks
          (Matrix.of fun (a b : Fin 2) ↦
            match a, b with
            | 0, 0 => Polynomial.X - ((t : R[X]) - 1)
            | 0, 1 => -(2 * (t : R[X]) - 1)
            | 1, 0 => -(2 * (t : R[X]) - 1)
            | 1, 1 => Polynomial.X - 3 * ((t : R[X]) - 1))
          (Matrix.of fun (a : Fin 2) (_ : Fin (s - t)) ↦ if a = 0 then (-1 : R[X]) else -2)
          (Matrix.of fun (_ : Fin (s - t)) (b : Fin 2) ↦
            if b = 0 then -(t : R[X]) else -2 * (t : R[X]))
          (Matrix.of fun (k₁ k₂ : Fin (s - t)) ↦
            if k₁ = k₂ then Polynomial.X else (-1 : R[X]))).det := by
  classical
  let N := cpHeadCharmat ht ht1 R
  let S := cpHeadS s ht1 R
  let L := cpHeadL S
  let U := cpHeadU S
  have hchar : distCharpoly (cliquePendantGraph s t ht) R = (L * N * U).det := by
    rw [distCharpoly_def, Matrix.charpoly]
    change (cpHeadRawCharmat ht R).det = (L * N * U).det
    rw [Matrix.det_mul, Matrix.det_mul]
    simp only [L, U, cpHeadL, cpHeadU, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      one_mul, mul_one]
    exact (Matrix.det_submatrix_equiv_self (cpVertexEquiv ht ht1) (cpHeadRawCharmat ht R)).symm
  rw [hchar, cp_head_LNU ht ht1 R, cp_head_BL_eq_zero ht ht1 R, Matrix.det_fromBlocks_zero₂₁,
    cp_head_BR_det_eq ht ht1 R, mul_comm, cp_head_K_eq ht ht1 R]

private def cpTailEquiv {s t : ℕ} (hm : 1 ≤ s - t) :
    (Fin 2 ⊕ Unit) ⊕ {k : Fin (s - t) // k ≠ ⟨0, hm⟩} ≃ Fin 2 ⊕ Fin (s - t) where
  toFun
  | .inl (.inl a) => .inl a
  | .inl (.inr ()) => .inr ⟨0, hm⟩
  | .inr k => .inr k.1
  invFun
  | .inl a => .inl (.inl a)
  | .inr k => if h : k = ⟨0, hm⟩ then .inl (.inr ()) else .inr ⟨k, h⟩
  left_inv
  | .inl (.inl _) => rfl
  | .inl (.inr ()) => by simp
  | .inr ⟨_, hk⟩ => by simp [hk]
  right_inv
  | .inl _ => rfl
  | .inr k => by by_cases h : k = ⟨0, hm⟩ <;> simp [h]

private noncomputable def cpTailK (s t : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin 2 ⊕ Fin (s - t)) (Fin 2 ⊕ Fin (s - t)) R[X] :=
  Matrix.fromBlocks
    (Matrix.of fun (a b : Fin 2) ↦
      match a, b with
      | 0, 0 => Polynomial.X - ((t : R[X]) - 1)
      | 0, 1 => -(2 * (t : R[X]) - 1)
      | 1, 0 => -(2 * (t : R[X]) - 1)
      | 1, 1 => Polynomial.X - 3 * ((t : R[X]) - 1))
    (Matrix.of fun (a : Fin 2) (_ : Fin (s - t)) ↦ if a = 0 then (-1 : R[X]) else -2)
    (Matrix.of fun (_ : Fin (s - t)) (b : Fin 2) ↦
      if b = 0 then -(t : R[X]) else -2 * (t : R[X]))
    (Matrix.of fun (k₁ k₂ : Fin (s - t)) ↦
      if k₁ = k₂ then Polynomial.X else (-1 : R[X]))

private noncomputable def cpTailS {s t : ℕ} (hm : 1 ≤ s - t) (R : Type*) [CommRing R] :
    Matrix {k : Fin (s - t) // k ≠ ⟨0, hm⟩} (Fin 2 ⊕ Unit) R[X] :=
  Matrix.of fun _ q ↦ match q with | .inl _ => 0 | .inr () => 1

private lemma cp_lt_NU_col {s t : ℕ} (hm : 1 ≤ s - t) (R : Type*) [CommRing R]
    (row : (Fin 2 ⊕ Unit) ⊕ {k : Fin (s - t) // k ≠ ⟨0, hm⟩}) (q : Fin 2 ⊕ Unit) :
    let e := cpTailEquiv hm;
    let T := {k : Fin (s - t) // k ≠ ⟨0, hm⟩};
    let N : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] :=
      (cpTailK s t R).submatrix e e;
    let U : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] :=
      Matrix.fromBlocks 1 0 (cpTailS hm R) 1;
    (N * U) row (.inl q) = match q with
      | .inl b => N row (.inl (.inl b))
      | .inr () =>
          N row (.inl (.inr ())) + ∑ p : T, N row (.inr p) := by
  classical
  dsimp only
  let T := {k : Fin (s - t) // k ≠ ⟨0, hm⟩}
  let e := cpTailEquiv hm
  let N : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := (cpTailK s t R).submatrix e e
  let S := cpTailS hm R
  let U : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 S 1
  rcases q with b | _
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft : (∑ x : Fin 2 ⊕ Unit, N row (.inl x) * U (.inl x) (.inl (.inl b))) =
        N row (.inl (.inl b)) := by
      simp only [U, Matrix.fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single (.inl b)]
      · simp
      · intro x _ hx; simp [Matrix.one_apply_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hright : (∑ p : T, N row (.inr p) * U (.inr p) (.inl (.inl b))) = 0 := by
      simp [U, S, cpTailS]
    rw [hleft, hright, add_zero]
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft : (∑ x : Fin 2 ⊕ Unit, N row (.inl x) * U (.inl x) (.inl (.inr ()))) =
        N row (.inl (.inr ())) := by
      simp only [U, Matrix.fromBlocks_apply₁₁]
      rw [Finset.sum_eq_single (.inr ())]
      · simp
      · intro x _ hx; simp [Matrix.one_apply_ne hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hright :
        (∑ p : T, N row (.inr p) * U (.inr p) (.inl (.inr ()))) = ∑ p : T, N row (.inr p) := by
      simp [U, S, cpTailS]
    rw [hleft, hright]

private lemma cp_lt_tail_sum {s t : ℕ} (ht : t < s) (hm : 1 ≤ s - t) (R : Type*) [CommRing R]
    (k₀ : Fin (s - t)) :
    cpTailK s t R (.inr k₀) (.inr ⟨0, hm⟩) +
        ∑ p : {k : Fin (s - t) // k ≠ ⟨0, hm⟩}, cpTailK s t R (.inr k₀) (.inr p.1) =
      Polynomial.X - ((s : R[X]) - (t : R[X]) - 1) := by
  classical
  let k0 : Fin (s - t) := ⟨0, hm⟩
  let eqv : {k : Fin (s - t) // k ≠ k0} ≃ ↥(Finset.univ.erase k0) :=
    Equiv.subtypeEquivRight fun k ↦ by simp [Finset.mem_erase]
  have hsum :
      cpTailK s t R (.inr k₀) (.inr k0) +
          ∑ p : {k : Fin (s - t) // k ≠ k0}, cpTailK s t R (.inr k₀) (.inr p.1) =
        ∑ k : Fin (s - t), cpTailK s t R (.inr k₀) (.inr k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    congr 1
    exact (Fintype.sum_equiv eqv _ (fun k : ↥(Finset.univ.erase k0) ↦
        cpTailK s t R (.inr k₀) (.inr k.1)) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort (Finset.univ.erase k0) (fun k ↦ cpTailK s t R (.inr k₀) (.inr k)))
  rw [hsum]
  change (∑ k : Fin (s - t), if k₀ = k then Polynomial.X else (-1 : R[X])) = _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [↓reduceIte]
  have hrest :
      ∑ k ∈ Finset.univ.erase k₀, (if k₀ = k then Polynomial.X else (-1 : R[X])) =
        -((s : R[X]) - (t : R[X]) - 1) := by
    rw [Finset.sum_congr rfl fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hk).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_sub ht.le, Nat.cast_one]
    ring
  rw [hrest]
  ring

private lemma cp_lt_K1_det_eq {s t : ℕ} (ht : t < s) (hm : 1 ≤ s - t) (R : Type*) [CommRing R] :
    let e := cpTailEquiv hm;
    let T := {k : Fin (s - t) // k ≠ ⟨0, hm⟩};
    let N : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] :=
      (cpTailK s t R).submatrix e e;
    (N.toBlocks₁₁ + N.toBlocks₁₂ * cpTailS hm R).det = cliquePendantCubicPoly s t R := by
  classical
  dsimp only
  let k0 : Fin (s - t) := ⟨0, hm⟩
  let T := {k : Fin (s - t) // k ≠ k0}
  let e := cpTailEquiv hm
  let K := cpTailK s t R
  let N : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := K.submatrix e e
  let S := cpTailS hm R
  let U : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 S 1
  have hK_entry (r q : Fin 2 ⊕ Unit) :
      (N.toBlocks₁₁ + N.toBlocks₁₂ * S) r q = (N * U) (.inl r) (.inl q) := by
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks N]
    simp [U, Matrix.fromBlocks_multiply]
  have hK1_eq : N.toBlocks₁₁ + N.toBlocks₁₂ * S =
      Matrix.of fun (r q : Fin 2 ⊕ Unit) ↦
        match r, q with
        | .inl 0, .inl 0 => Polynomial.X - ((t : R[X]) - 1)
        | .inl 0, .inl 1 => -(2 * (t : R[X]) - 1)
        | .inl 0, .inr () => -((s : R[X]) - (t : R[X]))
        | .inl 1, .inl 0 => -(2 * (t : R[X]) - 1)
        | .inl 1, .inl 1 => Polynomial.X - 3 * ((t : R[X]) - 1)
        | .inl 1, .inr () => -2 * ((s : R[X]) - (t : R[X]))
        | .inr (), .inl 0 => -(t : R[X])
        | .inr (), .inl 1 => -2 * (t : R[X])
        | .inr (), .inr () => Polynomial.X - ((s : R[X]) - (t : R[X]) - 1) := by
    ext r q : 1
    rw [hK_entry, cp_lt_NU_col hm R]
    have hcard : (Fintype.card T : R[X]) = (s : R[X]) - (t : R[X]) - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq,
        Nat.cast_sub hm, Nat.cast_sub ht.le, Nat.cast_one]
    rcases r with a | ⟨⟩ <;> rcases q with b | ⟨⟩
    · fin_cases a <;> fin_cases b <;> simp [cpTailEquiv, cpTailK]
    · fin_cases a
      · change K (.inl 0) (.inr k0) + ∑ p : T, K (.inl 0) (.inr p.1) = _
        simp [K, cpTailK, hcard]; ring
      · change K (.inl 1) (.inr k0) + ∑ p : T, K (.inl 1) (.inr p.1) = _
        simp [K, cpTailK, hcard]; ring
    · fin_cases b <;> simp [cpTailEquiv, cpTailK]
    · change K (.inr k0) (.inr k0) + ∑ p : T, K (.inr k0) (.inr p.1) = _
      exact cp_lt_tail_sum ht hm R k0
  let e3 : Fin 3 ≃ Fin 2 ⊕ Unit :=
    { toFun := fun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr ()
      invFun := fun | .inl 0 => 0 | .inl 1 => 1 | .inr () => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with a | _ <;> [fin_cases a <;> rfl; rfl] }
  rw [← Matrix.det_reindex_self e3.symm _, Matrix.det_fin_three, hK1_eq]
  have h00 : e3 0 = .inl 0 := rfl
  have h01 : e3 1 = .inl 1 := rfl
  have h02 : e3 2 = .inr () := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, h00, h01, h02,
    Matrix.of_apply]
  rw [cliquePendantCubicPoly_def]
  ring

/-- Distance characteristic polynomial of `cliquePendantGraph s t ht.le` (`t < s`) over any
commutative ring `R`:
`distCharpoly (cliquePendantGraph s t ht.le) R =
  (X + 1)^(s - t - 1) * (X^2 + 4*X + 2)^(t - 1) * cliquePendantCubicPoly s t R`. -/
theorem distCharpoly_cliquePendantGraph_of_lt {s t : ℕ} (ht : t < s) (ht1 : 1 ≤ t)
    (R : Type*) [CommRing R] :
    distCharpoly (cliquePendantGraph s t ht.le) R =
      (Polynomial.X + 1) ^ (s - t - 1) * (Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) *
        cliquePendantCubicPoly s t R := by
  classical
  have hm : 1 ≤ s - t := by omega
  let k0 : Fin (s - t) := ⟨0, hm⟩
  let T := {k : Fin (s - t) // k ≠ k0}
  let e := cpTailEquiv hm
  let K := cpTailK s t R
  let N : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := K.submatrix e e
  let S := cpTailS hm R
  let L : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 (-S) 1
  let U : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X] := Matrix.fromBlocks 1 0 S 1
  have hK_det : K.det = (L * N * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    simp only [L, U, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_one]
    exact (Matrix.det_submatrix_equiv_self e K).symm
  have hLNU : L * N * U = Matrix.fromBlocks (N.toBlocks₁₁ + N.toBlocks₁₂ * S) N.toBlocks₁₂
      (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S))
      (-S * N.toBlocks₁₂ + N.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N]
    simp only [L, U, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hL_row (Z : Matrix ((Fin 2 ⊕ Unit) ⊕ T) ((Fin 2 ⊕ Unit) ⊕ T) R[X])
      (p : T) (col : (Fin 2 ⊕ Unit) ⊕ T) :
      (L * Z) (.inr p) col = Z (.inr p) col - Z (.inl (.inr ())) col := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hleft : (∑ x : Fin 2 ⊕ Unit, L (.inr p) (.inl x) * Z (.inl x) col) =
        -Z (.inl (.inr ())) col := by
      simp only [L, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
      rw [Fintype.sum_sum_type]; simp [S, cpTailS]
    have hright : (∑ q : T, L (.inr p) (.inr q) * Z (.inr q) col) = Z (.inr p) col := by
      simp [L, Matrix.one_apply]
    rw [hleft, hright]; ring
  have hBL : -S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S) = 0 := by
    ext p q : 1
    have hLNU_eq :
        (-S * (N.toBlocks₁₁ + N.toBlocks₁₂ * S) + (N.toBlocks₂₁ + N.toBlocks₂₂ * S)) p q =
          (L * (N * U)) (.inr p) (.inl q) := by
      rw [← Matrix.mul_assoc, hLNU, Matrix.fromBlocks_apply₂₁]
    rw [hLNU_eq, hL_row (N * U) p (.inl q), cp_lt_NU_col hm R, cp_lt_NU_col hm R]
    rcases q with b | _
    · simp [cpTailEquiv, cpTailK]
    · change (K (.inr p.1) (.inr k0) + ∑ q : T, K (.inr p.1) (.inr q.1)) -
          (K (.inr k0) (.inr k0) + ∑ q : T, K (.inr k0) (.inr q.1)) = 0
      rw [cp_lt_tail_sum ht hm R, cp_lt_tail_sum ht hm R, sub_self]
  have hBR_det : (-S * N.toBlocks₁₂ + N.toBlocks₂₂).det = (Polynomial.X + 1) ^ (s - t - 1) := by
    have hBR : -S * N.toBlocks₁₂ + N.toBlocks₂₂ = Matrix.scalar T (Polynomial.X + 1) := by
      ext p q : 1
      have hLNU_eq : (-S * N.toBlocks₁₂ + N.toBlocks₂₂) p q = (L * N) (.inr p) (.inr q) := by
        conv_rhs => rw [← Matrix.fromBlocks_toBlocks N]
        simp only [L, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.one_mul,
          Matrix.zero_mul, add_zero, Matrix.fromBlocks_apply₂₂]
      rw [hLNU_eq, hL_row N p (.inr q)]
      change K (.inr p.1) (.inr q.1) - K (.inr k0) (.inr q.1) = _
      have hq0 : k0 ≠ q.1 := q.2.symm
      by_cases hpq : p = q
      · subst hpq; simp [K, cpTailK, hq0]
      · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
        simp [K, cpTailK, hq0, hpq', Matrix.diagonal_apply_ne _ hpq]
    rw [hBR, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  change _ = (Polynomial.X + 1) ^ (s - t - 1) *
    (Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) * cliquePendantCubicPoly s t R
  rw [cp_head_step_det ht.le ht1 R]
  change _ * K.det = _
  rw [hK_det, hLNU, hBL, Matrix.det_fromBlocks_zero₂₁, cp_lt_K1_det_eq ht hm R, hBR_det]
  ring

/-- Factored real distance characteristic polynomial of `cliquePendantGraph s t ht.le` (`t < s`),
splitting `(X^2 + 4*X + 2)` into `(X + 2 - √2) * (X + 2 + √2)` over `ℝ`. -/
theorem distCharpoly_cliquePendantGraph_of_lt_real {s t : ℕ} (ht : t < s) (ht1 : 1 ≤ t) :
    distCharpoly (cliquePendantGraph s t ht.le) ℝ =
      (Polynomial.X + 1) ^ (s - t - 1) *
        (Polynomial.X + 2 - Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
        (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
        cliquePendantCubicPoly s t ℝ := by
  rw [distCharpoly_cliquePendantGraph_of_lt ht ht1 ℝ, real_quad_factor_eq, mul_pow]
  ring

/-- Distance characteristic polynomial of `cliquePendantGraph t t le_rfl` (`s = t`) over any
commutative ring `R`:
`distCharpoly (cliquePendantGraph t t le_rfl) R =
  (X^2 + 4*X + 2)^(t - 1) * cliquePendantQuadPoly t R`. -/
theorem distCharpoly_cliquePendantGraph_eq (t : ℕ) (ht1 : 1 ≤ t) (R : Type*) [CommRing R] :
    distCharpoly (cliquePendantGraph t t le_rfl) R =
      (Polynomial.X ^ 2 + 4 * Polynomial.X + 2) ^ (t - 1) * cliquePendantQuadPoly t R := by
  rw [cp_head_step_det le_rfl ht1 R, Nat.sub_self]
  congr 1
  have hzero : (Matrix.of fun (a : Fin 2) (_ : Fin 0) ↦ if a = 0 then (-1 : R[X]) else -2) = 0 := by
    ext a k; exact k.elim0
  have hdet0 : (Matrix.of fun (k₁ k₂ : Fin 0) ↦
      if k₁ = k₂ then Polynomial.X else (-1 : R[X])).det = 1 := Matrix.det_isEmpty
  rw [hzero, Matrix.det_fromBlocks_zero₁₂, hdet0, mul_one, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [cliquePendantQuadPoly_def]
  ring

/-- Factored real distance characteristic polynomial of `cliquePendantGraph t t le_rfl` (`s = t`),
splitting `(X^2 + 4*X + 2)` into `(X + 2 - √2) * (X + 2 + √2)` over `ℝ`. -/
theorem distCharpoly_cliquePendantGraph_eq_real (t : ℕ) (ht1 : 1 ≤ t) :
    distCharpoly (cliquePendantGraph t t le_rfl) ℝ =
      (Polynomial.X + 2 - Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
        (Polynomial.X + 2 + Polynomial.C (Real.sqrt 2)) ^ (t - 1) *
        cliquePendantQuadPoly t ℝ := by
  rw [distCharpoly_cliquePendantGraph_eq t ht1 ℝ, real_quad_factor_eq, mul_pow]

end CharpolyReduction

end Papers.arxiv_1504_04225
