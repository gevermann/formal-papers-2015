module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1501_00793.ClassA6

/-!
# Coordinate-Pair Parameterization of `[g]_α` on Class A6 (`U1[3]`)

Formalization of the six coordinate-pair unique determination statements in Section 7.1 of Songbo
Hou, *Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`, `main.tex:584`), proved in Lean with standard Lean axioms: prescribing
any two of the four positive initial weights `(λ̄₁, λ̄₂, λ̄₃, λ̄₄)` uniquely determines the
remaining two positive weights satisfying the Lemma 7.1 invariants `λ̄₁² λ̄₂ / λ̄₄ = λ₁² λ₂ / λ₄`
and `λ̄₃ λ̄₄ / λ̄₁ = λ₃ λ₄ / λ₁`.

## Main declarations

* `a6_unique_of_pair_12`, `a6_unique_of_pair_13`, `a6_unique_of_pair_14`,
  `a6_unique_of_pair_23`, `a6_unique_of_pair_24`, `a6_unique_of_pair_34`.

Source: `main.tex`, Section 7.1 (`main.tex:584`);
formalization notes: none.
-/

public noncomputable section

namespace Papers.arxiv_1501_00793

section ClassA6Pairs

/-- **Pair `(1, 2)` unique determination** (`main.tex:584`): prescribing `λ̄₁ > 0` and `λ̄₂ > 0`
uniquely determines positive `λ̄₃` and `λ̄₄` in the A6 quasi-convergence class. -/
theorem a6_unique_of_pair_12 {lam1 lam2 lam3 lam4 lamBar1 lamBar2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar2 : 0 < lamBar2) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      lamBar1 ^ 2 * lamBar2 / p.2 = lam1 ^ 2 * lam2 / lam4 ∧
      p.1 * p.2 / lamBar1 = lam3 * lam4 / lam1 := by
  let x3 := lam1 * lam2 * lam3 / (lamBar1 * lamBar2)
  let x4 := lamBar1 ^ 2 * lamBar2 * lam4 / (lam1 ^ 2 * lam2)
  refine ⟨(x3, x4), ⟨by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · dsimp only [x4]; field_simp [hlam1.ne', hlam2.ne', hlam4.ne', hlamBar1.ne', hlamBar2.ne']
  · dsimp only [x3, x4]
    field_simp [hlam1.ne', hlam2.ne', hlam3.ne', hlam4.ne', hlamBar1.ne', hlamBar2.ne']
  · rintro ⟨y3, y4⟩ ⟨hy3, hy4, h1, h4⟩
    have hy4_eq : y4 = x4 := by
      have h1' := (div_eq_div_iff hy4.ne' hlam4.ne').mp h1
      dsimp only [x4]; rw [eq_div_iff (by positivity)]; linarith
    have hy3_eq : y3 = x3 := by
      rw [hy4_eq] at h4
      have h4' := (div_eq_div_iff hlamBar1.ne' hlam1.ne').mp h4
      dsimp only [x3, x4] at h4' ⊢
      field_simp [hlam1.ne', hlam2.ne', hlam4.ne', hlamBar1.ne', hlamBar2.ne'] at h4' ⊢
      linarith
    exact Prod.ext hy3_eq hy4_eq

/-- **Pair `(1, 3)` unique determination** (`main.tex:584`): prescribing `λ̄₁ > 0` and `λ̄₃ > 0`
uniquely determines positive `λ̄₂` and `λ̄₄` in the A6 quasi-convergence class. -/
theorem a6_unique_of_pair_13 {lam1 lam2 lam3 lam4 lamBar1 lamBar3 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar3 : 0 < lamBar3) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      lamBar1 ^ 2 * p.1 / p.2 = lam1 ^ 2 * lam2 / lam4 ∧
      lamBar3 * p.2 / lamBar1 = lam3 * lam4 / lam1 := by
  let x2 := lam1 * lam2 * lam3 / (lamBar1 * lamBar3)
  let x4 := lam3 * lam4 * lamBar1 / (lam1 * lamBar3)
  refine ⟨(x2, x4), ⟨by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · dsimp only [x2, x4]
    field_simp [hlam1.ne', hlam2.ne', hlam3.ne', hlam4.ne', hlamBar1.ne', hlamBar3.ne']
  · dsimp only [x4]; field_simp [hlam1.ne', hlamBar1.ne', hlamBar3.ne']
  · rintro ⟨y2, y4⟩ ⟨hy2, hy4, h1, h4⟩
    have hy4_eq : y4 = x4 := by
      have h4' := (div_eq_div_iff hlamBar1.ne' hlam1.ne').mp h4
      dsimp only [x4]; rw [eq_div_iff (by positivity)]; linarith
    have hy2_eq : y2 = x2 := by
      rw [hy4_eq] at h1
      have h1' := (div_eq_div_iff (by positivity : x4 ≠ 0) hlam4.ne').mp h1
      dsimp only [x2, x4] at h1' ⊢
      field_simp [hlam1.ne', hlam4.ne', hlamBar1.ne', hlamBar3.ne'] at h1' ⊢
      linarith
    exact Prod.ext hy2_eq hy4_eq

/-- **Pair `(1, 4)` unique determination** (`main.tex:584`): prescribing `λ̄₁ > 0` and `λ̄₄ > 0`
uniquely determines positive `λ̄₂` and `λ̄₃` in the A6 quasi-convergence class. -/
theorem a6_unique_of_pair_14 {lam1 lam2 lam3 lam4 lamBar1 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar1 : 0 < lamBar1) (hlamBar4 : 0 < lamBar4) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      lamBar1 ^ 2 * p.1 / lamBar4 = lam1 ^ 2 * lam2 / lam4 ∧
      p.2 * lamBar4 / lamBar1 = lam3 * lam4 / lam1 := by
  let x2 := lam1 ^ 2 * lam2 * lamBar4 / (lam4 * lamBar1 ^ 2)
  let x3 := lam3 * lam4 * lamBar1 / (lam1 * lamBar4)
  refine ⟨(x2, x3), ⟨by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · dsimp only [x2]; field_simp [hlam4.ne', hlamBar1.ne', hlamBar4.ne']
  · dsimp only [x3]; field_simp [hlam1.ne', hlamBar1.ne', hlamBar4.ne']
  · rintro ⟨y2, y3⟩ ⟨_, _, h1, h4⟩
    have hy2_eq : y2 = x2 := by
      have h1' := (div_eq_div_iff hlamBar4.ne' hlam4.ne').mp h1
      dsimp only [x2]; rw [eq_div_iff (by positivity)]; linarith
    have hy3_eq : y3 = x3 := by
      have h4' := (div_eq_div_iff hlamBar1.ne' hlam1.ne').mp h4
      dsimp only [x3]; rw [eq_div_iff (by positivity)]; linarith
    exact Prod.ext hy2_eq hy3_eq

/-- **Pair `(2, 3)` unique determination** (`main.tex:584`): prescribing `λ̄₂ > 0` and `λ̄₃ > 0`
uniquely determines positive `λ̄₁` and `λ̄₄` in the A6 quasi-convergence class. -/
theorem a6_unique_of_pair_23 {lam1 lam2 lam3 lam4 lamBar2 lamBar3 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar2 : 0 < lamBar2) (hlamBar3 : 0 < lamBar3) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 * lamBar2 / p.2 = lam1 ^ 2 * lam2 / lam4 ∧
      lamBar3 * p.2 / p.1 = lam3 * lam4 / lam1 := by
  let x1 := lam1 * lam2 * lam3 / (lamBar2 * lamBar3)
  let x4 := lam2 * lam3 ^ 2 * lam4 / (lamBar2 * lamBar3 ^ 2)
  refine ⟨(x1, x4), ⟨by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · dsimp only [x1, x4]
    field_simp [hlam1.ne', hlam2.ne', hlam3.ne', hlam4.ne', hlamBar2.ne', hlamBar3.ne']
  · dsimp only [x1, x4]
    field_simp [hlam1.ne', hlam2.ne', hlam3.ne', hlam4.ne', hlamBar2.ne', hlamBar3.ne']
  · rintro ⟨y1, y4⟩ ⟨hy1, hy4, h1, h4⟩
    have hy1_eq : y1 = x1 := by
      have h1' := (div_eq_div_iff hy4.ne' hlam4.ne').mp h1
      have h4' := (div_eq_div_iff hy1.ne' hlam1.ne').mp h4
      dsimp only [x1]; rw [eq_div_iff (by positivity)]
      have hcancel : y1 * lam4 * (y1 * (lamBar2 * lamBar3)) =
          y1 * lam4 * (lam1 * lam2 * lam3) := by
        calc y1 * lam4 * (y1 * (lamBar2 * lamBar3)) =
              (y1 ^ 2 * lamBar2 * lam4) * lamBar3 := by ring
          _ = (lam1 ^ 2 * lam2 * y4) * lamBar3 := by rw [h1']
          _ = lam1 ^ 2 * lam2 * (lamBar3 * y4 * lam1) / lam1 := by field_simp [hlam1.ne']
          _ = lam1 ^ 2 * lam2 * (lam3 * lam4 * y1) / lam1 := by rw [h4']
          _ = y1 * lam4 * (lam1 * lam2 * lam3) := by field_simp [hlam1.ne']
      exact mul_left_cancel₀ (mul_ne_zero hy1.ne' hlam4.ne') hcancel
    have hy4_eq : y4 = x4 := by
      have h4' := (div_eq_div_iff hy1.ne' hlam1.ne').mp h4
      rw [hy1_eq] at h4'
      dsimp only [x1, x4] at h4' ⊢
      field_simp [hlam1.ne', hlamBar2.ne', hlamBar3.ne'] at h4' ⊢
      linarith
    exact Prod.ext hy1_eq hy4_eq

/-- **Pair `(2, 4)` unique determination** (`main.tex:584`): prescribing `λ̄₂ > 0` and `λ̄₄ > 0`
uniquely determines positive `λ̄₁` and `λ̄₃` in the A6 quasi-convergence class. -/
theorem a6_unique_of_pair_24 {lam1 lam2 lam3 lam4 lamBar2 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar2 : 0 < lamBar2) (hlamBar4 : 0 < lamBar4) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 * lamBar2 / lamBar4 = lam1 ^ 2 * lam2 / lam4 ∧
      p.2 * lamBar4 / p.1 = lam3 * lam4 / lam1 := by
  let x1 := Real.sqrt (lam1 ^ 2 * lam2 * lamBar4 / (lamBar2 * lam4))
  let x3 := Real.sqrt (lam2 * lam3 ^ 2 * lam4 / (lamBar2 * lamBar4))
  have hx1_sq : x1 ^ 2 = lam1 ^ 2 * lam2 * lamBar4 / (lamBar2 * lam4) :=
    Real.sq_sqrt (by positivity)
  have hx3_sq : x3 ^ 2 = lam2 * lam3 ^ 2 * lam4 / (lamBar2 * lamBar4) :=
    Real.sq_sqrt (by positivity)
  refine ⟨(x1, x3), ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity),
    ?_, ?_⟩, ?_⟩
  · rw [hx1_sq]; field_simp [hlam4.ne', hlamBar2.ne', hlamBar4.ne']
  · have hposL : 0 < x3 * lamBar4 / x1 :=
      div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hlamBar4)
        (Real.sqrt_pos.mpr (by positivity))
    have hposR : 0 < lam3 * lam4 / lam1 := by positivity
    rw [← sq_eq_sq₀ hposL.le hposR.le, div_pow, mul_pow, hx3_sq, hx1_sq]
    field_simp [hlam1.ne', hlam2.ne', hlam4.ne', hlamBar2.ne', hlamBar4.ne']
  · rintro ⟨y1, y3⟩ ⟨hy1, hy3, h1, h4⟩
    have hy1_eq : y1 = x1 := by
      have h1' := (div_eq_div_iff hlamBar4.ne' hlam4.ne').mp h1
      have hsq : y1 ^ 2 = x1 ^ 2 := by
        rw [hx1_sq, eq_div_iff (by positivity)]; linarith
      exact (sq_eq_sq₀ hy1.le (Real.sqrt_nonneg _)).mp hsq
    have hy3_eq : y3 = x3 := by
      have h4' := (div_eq_div_iff hy1.ne' hlam1.ne').mp h4
      have hsq : y3 ^ 2 = x3 ^ 2 := by
        rw [hx3_sq, eq_div_iff (by positivity)]
        have h1' := (div_eq_div_iff hlamBar4.ne' hlam4.ne').mp h1
        have hcancel : lam1 ^ 2 * lam4 * (y3 ^ 2 * (lamBar2 * lamBar4)) =
            lam1 ^ 2 * lam4 * (lam2 * lam3 ^ 2 * lam4) := by
          calc lam1 ^ 2 * lam4 * (y3 ^ 2 * (lamBar2 * lamBar4)) =
                (y3 * lamBar4 * lam1) ^ 2 * (lamBar2 * lam4) / lamBar4 := by
                  field_simp [hlamBar4.ne']
            _ = (lam3 * lam4 * y1) ^ 2 * (lamBar2 * lam4) / lamBar4 := by rw [h4']
            _ = lam3 ^ 2 * lam4 ^ 2 * (y1 ^ 2 * lamBar2 * lam4) / lamBar4 := by ring
            _ = lam3 ^ 2 * lam4 ^ 2 * (lam1 ^ 2 * lam2 * lamBar4) / lamBar4 := by rw [h1']
            _ = lam1 ^ 2 * lam4 * (lam2 * lam3 ^ 2 * lam4) := by
                  field_simp [hlamBar4.ne']
        exact mul_left_cancel₀ (by positivity) hcancel
      exact (sq_eq_sq₀ hy3.le (Real.sqrt_nonneg _)).mp hsq
    exact Prod.ext hy1_eq hy3_eq

/-- **Pair `(3, 4)` unique determination** (`main.tex:584`): prescribing `λ̄₃ > 0` and `λ̄₄ > 0`
uniquely determines positive `λ̄₁` and `λ̄₂` in the A6 quasi-convergence class. -/
theorem a6_unique_of_pair_34 {lam1 lam2 lam3 lam4 lamBar3 lamBar4 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hlam3 : 0 < lam3) (hlam4 : 0 < lam4)
    (hlamBar3 : 0 < lamBar3) (hlamBar4 : 0 < lamBar4) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 * p.2 / lamBar4 = lam1 ^ 2 * lam2 / lam4 ∧
      lamBar3 * lamBar4 / p.1 = lam3 * lam4 / lam1 := by
  let x1 := lam1 * lamBar3 * lamBar4 / (lam3 * lam4)
  let x2 := lam2 * lam3 ^ 2 * lam4 / (lamBar3 ^ 2 * lamBar4)
  refine ⟨(x1, x2), ⟨by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · dsimp only [x1, x2]
    field_simp [hlam1.ne', hlam3.ne', hlam4.ne', hlamBar3.ne', hlamBar4.ne']
  · dsimp only [x1]; field_simp [hlam3.ne', hlam4.ne', hlamBar3.ne', hlamBar4.ne']
  · rintro ⟨y1, y2⟩ ⟨hy1, _, h1, h4⟩
    have hy1_eq : y1 = x1 := by
      have h4' := (div_eq_div_iff hy1.ne' hlam1.ne').mp h4
      dsimp only [x1]; rw [eq_div_iff (by positivity)]; linarith
    have hy2_eq : y2 = x2 := by
      have h1' := (div_eq_div_iff hlamBar4.ne' hlam4.ne').mp (hy1_eq ▸ h1)
      dsimp only [x1, x2] at h1' ⊢
      field_simp [hlam1.ne', hlam3.ne', hlam4.ne', hlamBar3.ne', hlamBar4.ne'] at h1' ⊢
      linarith
    exact Prod.ext hy1_eq hy2_eq

end ClassA6Pairs

end Papers.arxiv_1501_00793

end
