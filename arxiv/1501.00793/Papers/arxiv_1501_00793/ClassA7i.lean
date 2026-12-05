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

public import Papers.arxiv_1501_00793.UnimodularFlowHelpers
public import Papers.arxiv_1501_00793.SolvableLieGroups4D
public import Papers.arxiv_1501_00793.UnimodularLieGroups4D

/-!
# Ricci Flow Quasi-Convergence for Class A7i (`U3I0`, Section 8.1–8.2)

Formalization in Lean with standard Lean axioms of Subcase (A7i) of Section 8 of Songbo Hou,
*Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`):

1. **Koszul Ricci Curvature and Exact ODEs (Section 8.1)**:
   - Exact diagonal Ricci flow ODE system (`isMetricFlowOn_diagBasisBilin_basisA7_iff`),
   - Conserved quantities `B C D²` (`a7i_conserved_BCD2`) and `A D (B - C)` (`a7i_conserved_ADBC`).
2. **Global Smooth Ricci Flow, Uniqueness, and Asymptotics**:
   - Global smooth Ricci flow weights (`exists_ricciFlowWeightsA7i`, `ricciFlowHorizonA7i`,
     `ricciFlowWeightsA7i`) for arbitrary positive initial data `(λ₁, λ₂, λ₃, λ₄)` with
     `A(t) ~ 4t` and `B(t) ~ C(t) ~ D(t)⁻¹ ~ t^{1/3}`,
   - Uniqueness on `[0, ∞)` (`eq_ricciFlowWeightsA7i_of_ode`) and lift to smooth manifold flows
     `ricciFlowMetricA7i` (`isSmoothRicciFlowOn_ricciFlowMetricA7i`).
3. **Lemma 8.1 and Theorem 8.1 (Sections 8.1–8.2)**:
   - Lemma 8.1 (`lemma_8_1_sameFrame_iff`: `[g]_α` is a 3-parameter family characterized by
     `λ̄₂ λ̄₃ λ̄₄² = λ₂ λ₃ λ₄²`),
   - Relative-frame transition `Λ Λ'⁻¹ = A` (`matLambdaA7i_mul_inv_eq`), 10-term Frobenius norm
     expansion (`lieBilinDiffNormSq_a7i_twoFrames`), and Theorem 8.1 (`theorem_8_1_twoFrames_iff`:
     `[g]` is a 3-parameter family across arbitrary diagonalizing frames).

## Main declarations

* `Papers.arxiv_1501_00793.isMetricFlowOn_diagBasisBilin_basisA7_iff`,
  `Papers.arxiv_1501_00793.a7i_conserved_BCD2`,
  `Papers.arxiv_1501_00793.a7i_conserved_ADBC`,
  `Papers.arxiv_1501_00793.exists_ricciFlowWeightsA7i`,
  `Papers.arxiv_1501_00793.ricciFlowHorizonA7i`,
  `Papers.arxiv_1501_00793.ricciFlowWeightsA7i`,
  `Papers.arxiv_1501_00793.ricciFlowMetricA7i`,
  `Papers.arxiv_1501_00793.isSmoothRicciFlowOn_ricciFlowMetricA7i`,
  `Papers.arxiv_1501_00793.eq_ricciFlowWeightsA7i_of_ode`,
  `Papers.arxiv_1501_00793.lemma_8_1_sameFrame_iff`,
  `Papers.arxiv_1501_00793.matLambdaA7i`,
  `Papers.arxiv_1501_00793.matA7iTransition`,
  `Papers.arxiv_1501_00793.theorem_8_1_twoFrames_iff`

## Source correspondence

* `main.tex`, Section 8.1–8.2 (lines 665–774): Class A7i (`U3I0`).

## Formalization Notes

None in Section 8.1–8.2.
-/

public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### Class A7 (`U3I0`): Subcase (A7i) (Section 8.1–8.2) -/

section ClassA7i

private def a7StructConstLocal : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 2 => 1 | 1, 0, 2 => -1 | 0, 2, 1 => 1 | 2, 0, 1 => -1
  | 1, 2, 3 => -1 | 2, 1, 3 => 1 | _, _, _ => 0

private lemma bracket_basisA7_eq_sum_local (i j : Fin 4) :
    ⁅basisA7 i, basisA7 j⁆ = ∑ k : Fin 4, a7StructConstLocal i j k • basisA7 k := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a7StructConstLocal]

private lemma a7StructConst_eq_local (i j k : Fin 4) :
    a7StructConst i j k = a7StructConstLocal i j k := by
  have h1 := (bracket_basisA7_eq_sum i j).symm.trans (bracket_basisA7_eq_sum_local i j)
  simpa [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply] using
    congr_arg (fun v ↦ basisA7.repr v k) h1

private lemma a7_ricci_offdiag {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (i j : Fin 4) (hij : i ≠ j) :
    LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
      (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 i) (basisA7 j) = 0 := by
  have hlt (a b : Fin 4) (hab : a < b) :
      LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
        (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 a) (basisA7 b) = 0 := by
    have h0 := (hw 0).ne'; have h1 := (hw 1).ne'
    have h2 := (hw 2).ne'; have h3 := (hw 3).ne'
    have hoff_one (x y : Fin 4)
        (hsum : ∑ m : Fin 4, ∑ p : Fin 4,
          (koszulChristoffel a7StructConstLocal w x y p *
            koszulChristoffel a7StructConstLocal w m p m -
            koszulChristoffel a7StructConstLocal w m y p *
            koszulChristoffel a7StructConstLocal w x p m -
            a7StructConstLocal m x p * koszulChristoffel a7StructConstLocal w p y m) = 0) :
        LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
          (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 x) (basisA7 y) = 0 := by
      rw [ricciOfForm_diagBasisBilin_apply basisA7 a7StructConstLocal
        bracket_basisA7_eq_sum_local hw]
      exact hsum
    have htac (x y : Fin 4) (hxy : x < y) :
        x = 0 ∧ y = 1 ∨ x = 0 ∧ y = 2 ∨ x = 0 ∧ y = 3 ∨
          x = 1 ∧ y = 2 ∨ x = 1 ∧ y = 3 ∨ x = 2 ∧ y = 3 := by
      omega
    rcases htac a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine hoff_one _ _ ?_ <;>
      (simp only [Fin.sum_univ_four, koszulChristoffel_def, a7StructConstLocal, mul_zero,
        zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero, zero_div]
       first | done | (field_simp [h0, h1, h2, h3]; ring))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [LieAlgebra.ricciOfForm_symm]; exact hlt j i h

private lemma a7_ricci_diag {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
        (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 0) (basisA7 0) =
      w 1 / w 2 + w 2 / w 1 + 2 ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
        (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 1) (basisA7 1) =
      w 2 / w 0 + w 3 / w 2 - (w 1) ^ 2 / (w 0 * w 2) ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
        (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 2) (basisA7 2) =
      w 1 / w 0 + w 3 / w 1 - (w 2) ^ 2 / (w 0 * w 1) ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA7 w)
        (isInnerProductForm_diagBasisBilin basisA7 hw) (basisA7 3) (basisA7 3) =
      -(w 3) ^ 2 / (w 1 * w 2) := by
  have h0 := (hw 0).ne'; have h1 := (hw 1).ne'
  have h2 := (hw 2).ne'; have h3 := (hw 3).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [ricciOfForm_diagBasisBilin_apply basisA7 a7StructConstLocal
      bracket_basisA7_eq_sum_local hw]
    simp only [Fin.sum_univ_four, koszulChristoffel_def, a7StructConstLocal, mul_zero,
      zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero, zero_div]
    field_simp [h0, h1, h2, h3]; ring

/-- Exact diagonal Ricci flow ODE system on `GroupA7` in `basisA7` (Section 8.1). -/
theorem isMetricFlowOn_diagBasisBilin_basisA7_iff
    (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (hD : ∀ t ∈ s, 0 < D t) :
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i :=
      fun t ht i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, hD t ht]
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin basisA7 ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin basisA7 (hw t ht)) ↔
      ∀ t ∈ s,
        HasDerivAt A (B t / C t + C t / B t + 2) t ∧
        HasDerivAt B (C t / A t + D t / C t - (B t) ^ 2 / (A t * C t)) t ∧
        HasDerivAt C (B t / A t + D t / B t - (C t) ^ 2 / (A t * B t)) t ∧
        HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := by
  intro hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff basisA7 (fun t ↦ ![A t, B t, C t, D t]) s hw]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hd0, hd1, hd2, hd3⟩ := a7_ricci_diag (hw t ht)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hd0 hd1 hd2 hd3
  refine ⟨fun ⟨_, hdiag⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun i j hij ↦ a7_ricci_offdiag (hw t ht) i j hij, fun i ↦ ?_⟩⟩
  · have h0 := hdiag 0; rw [hd0] at h0; exact h0
  · have h1 := hdiag 1; rw [hd1] at h1; exact h1
  · have h2 := hdiag 2; rw [hd2] at h2; exact h2
  · have h3 := hdiag 3; rw [hd3] at h3; exact h3
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hd0]; exact h1
    · rw [hd1]; exact h2
    · rw [hd2]; exact h3
    · rw [hd3]; exact h4

/-- Conservation of `B C D²` along the Class A7i Ricci flow ODEs. -/
theorem a7i_conserved_BCD2 {A B C D : ℝ → ℝ} {s : Set ℝ} (hopen : IsOpen s) (hs : Convex ℝ s)
    (hA : ∀ t ∈ s, A t ≠ 0) (hB : ∀ t ∈ s, B t ≠ 0) (hC : ∀ t ∈ s, C t ≠ 0)
    (hode : ∀ t ∈ s, HasDerivAt A (B t / C t + C t / B t + 2) t ∧
      HasDerivAt B (C t / A t + D t / C t - (B t) ^ 2 / (A t * C t)) t ∧
      HasDerivAt C (B t / A t + D t / B t - (C t) ^ 2 / (A t * B t)) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    B t * C t * (D t) ^ 2 = B t₀ * C t₀ * (D t₀) ^ 2 := by
  have hd0 : ∀ τ ∈ s, HasDerivAt (fun x ↦ B x * C x * (D x) ^ 2) 0 τ := fun τ hτ ↦ by
    obtain ⟨_, hBd, hCd, hDd⟩ := hode τ hτ
    refine ((hBd.fun_mul hCd).fun_mul (hDd.fun_pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hA τ hτ, hB τ hτ, hC τ hτ]; ring
  exact hs.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [fderivWithin_of_isOpen hopen hx, (hd0 x hx).hasFDerivAt.fderiv]; simp)
    ht ht₀

/-- Conservation of `A D (B - C)` along the Class A7i Ricci flow ODEs. -/
theorem a7i_conserved_ADBC {A B C D : ℝ → ℝ} {s : Set ℝ} (hopen : IsOpen s) (hs : Convex ℝ s)
    (hA : ∀ t ∈ s, A t ≠ 0) (hB : ∀ t ∈ s, B t ≠ 0) (hC : ∀ t ∈ s, C t ≠ 0)
    (hode : ∀ t ∈ s, HasDerivAt A (B t / C t + C t / B t + 2) t ∧
      HasDerivAt B (C t / A t + D t / C t - (B t) ^ 2 / (A t * C t)) t ∧
      HasDerivAt C (B t / A t + D t / B t - (C t) ^ 2 / (A t * B t)) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    A t * D t * (B t - C t) = A t₀ * D t₀ * (B t₀ - C t₀) := by
  have hd0 : ∀ τ ∈ s, HasDerivAt (fun x ↦ A x * D x * (B x - C x)) 0 τ := fun τ hτ ↦ by
    obtain ⟨hAd, hBd, hCd, hDd⟩ := hode τ hτ
    refine ((hAd.fun_mul hDd).fun_mul (hBd.fun_sub hCd)).congr_deriv ?_
    field_simp [hA τ hτ, hB τ hτ, hC τ hτ]; ring
  exact hs.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [fderivWithin_of_isOpen hopen hx, (hd0 x hx).hasFDerivAt.fderiv]; simp)
    ht ht₀

private def a7iRatioOfA (lam1 lam2 lam3 a : ℝ) : ℝ :=
  if lam2 = lam3 then 1
  else
    let κ := lam2 * lam3 / (lam1 * (lam2 - lam3)) ^ 2
    let u := κ * a ^ 2
    if lam2 < lam3 then (2 * u + 1 - Real.sqrt (4 * u + 1)) / (2 * u)
    else (2 * u + 1 + Real.sqrt (4 * u + 1)) / (2 * u)

private lemma a7iRatioOfA_props {lam1 lam2 lam3 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) :
    a7iRatioOfA lam1 lam2 lam3 lam1 = lam2 / lam3 ∧
    (∀ a > 0, 0 < a7iRatioOfA lam1 lam2 lam3 a) ∧
    ContDiffOn ℝ ∞ (a7iRatioOfA lam1 lam2 lam3) (Ioi 0) ∧
    (∀ a > 0, HasDerivAt (a7iRatioOfA lam1 lam2 lam3)
      (2 * (1 - (a7iRatioOfA lam1 lam2 lam3 a) ^ 2) /
        (a * (a7iRatioOfA lam1 lam2 lam3 a + 1 / a7iRatioOfA lam1 lam2 lam3 a + 2))) a) ∧
    Tendsto (a7iRatioOfA lam1 lam2 lam3) atTop (𝓝 1) := by
  by_cases heq : lam2 = lam3
  · subst heq
    rw [show a7iRatioOfA lam1 lam2 lam2 = fun _ ↦ 1 from
      funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact ⟨(div_self h2.ne').symm, fun _ _ ↦ zero_lt_one, contDiffOn_const,
      fun a _ ↦ by simpa using hasDerivAt_const a (1 : ℝ), tendsto_const_nhds⟩
  · set κ : ℝ := lam2 * lam3 / (lam1 * (lam2 - lam3)) ^ 2
    have hdiff_ne : lam2 - lam3 ≠ 0 := sub_ne_zero.mpr heq
    have hκ : 0 < κ := div_pos (mul_pos h2 h3) (sq_pos_of_ne_zero (mul_ne_zero h1.ne' hdiff_ne))
    have h1u : ∀ a : ℝ, 0 < 4 * (κ * a ^ 2) + 1 := fun a ↦ by nlinarith [sq_nonneg a]
    have hsqrt_pos : ∀ a : ℝ, 0 < Real.sqrt (4 * (κ * a ^ 2) + 1) :=
      fun a ↦ Real.sqrt_pos.mpr (h1u a)
    have hsqrt_sq : ∀ a : ℝ, Real.sqrt (4 * (κ * a ^ 2) + 1) ^ 2 = 4 * κ * a ^ 2 + 1 :=
      fun a ↦ by have := Real.sq_sqrt (h1u a).le; linear_combination this
    have hpos_sgn : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ a > 0,
        0 < (2 * (κ * a ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * a ^ 2) + 1)) /
          (2 * (κ * a ^ 2)) := fun sgn hsgn a ha ↦ by
      have hu : 0 < κ * a ^ 2 := mul_pos hκ (sq_pos_of_ne_zero ha.ne')
      have hs : (sgn * Real.sqrt (4 * (κ * a ^ 2) + 1)) ^ 2 = 4 * (κ * a ^ 2) + 1 := by
        rw [mul_pow, hsgn, one_mul, Real.sq_sqrt (h1u a).le]
      have hnum : 0 < 2 * (κ * a ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * a ^ 2) + 1) := by
        nlinarith [sq_pos_of_ne_zero hu.ne']
      exact div_pos hnum (by linarith)
    have hderiv_both : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ a > 0,
        let r := (2 * (κ * a ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * a ^ 2) + 1)) /
          (2 * (κ * a ^ 2))
        HasDerivAt (fun x ↦ (2 * (κ * x ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * x ^ 2) + 1)) /
          (2 * (κ * x ^ 2))) (2 * (1 - r ^ 2) / (a * (r + 1 / r + 2))) a :=
        fun sgn hsgn a ha ↦ by
      have hu : 0 < κ * a ^ 2 := mul_pos hκ (sq_pos_of_ne_zero ha.ne')
      have hs_pos := hsqrt_pos a; have hs := hsqrt_sq a; have hr := hpos_sgn sgn hsgn a ha
      have hu_d : HasDerivAt (fun x : ℝ ↦ κ * x ^ 2) (2 * κ * a) a := by
        refine (((hasDerivAt_id a).pow 2).const_mul κ).congr_deriv ?_; simp; ring
      have hsq_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (4 * (κ * x ^ 2) + 1))
          (4 * κ * a / Real.sqrt (4 * (κ * a ^ 2) + 1)) a := by
        refine (((hu_d.const_mul 4).add_const 1).sqrt (h1u a).ne').congr_deriv ?_
        field_simp [hs_pos.ne']
      have hnum_d : HasDerivAt
          (fun x ↦ 2 * (κ * x ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * x ^ 2) + 1))
          (4 * κ * a + sgn * (4 * κ * a / Real.sqrt (4 * (κ * a ^ 2) + 1))) a := by
        refine (((hu_d.const_mul 2).add_const 1).add (hsq_d.const_mul sgn)).congr_deriv ?_; ring
      have hden_d : HasDerivAt (fun x : ℝ ↦ 2 * (κ * x ^ 2)) (4 * κ * a) a := by
        refine (hu_d.const_mul 2).congr_deriv ?_; ring
      refine (hnum_d.div hden_d (by positivity)).congr_deriv ?_
      set s : ℝ := Real.sqrt (4 * (κ * a ^ 2) + 1)
      have hs' : s ^ 2 = 4 * κ * a ^ 2 + 1 := hs
      clear_value s; generalize hκ_def : κ = k at hu hs' hr ⊢
      have hk : 0 < k := hκ_def ▸ hκ
      set D := 2 * (k * a ^ 2); set N := D + 1 + sgn * s; set r' := N / D
      have hD_pos : 0 < D := by positivity
      have hN_pos : 0 < N := by nlinarith [show 0 < N / D from hr]
      have hND : N + D ≠ 0 := (add_pos hN_pos hD_pos).ne'
      have hquad_id : r' + 1 / r' + 2 = (N + D) ^ 2 / (N * D) := by
        dsimp only [r']; field_simp [hN_pos.ne', hD_pos.ne']; ring
      have hnum_id : 1 - r' ^ 2 = (D - N) * (D + N) / D ^ 2 := by
        dsimp only [r']; field_simp [hD_pos.ne']; ring
      have hnum_eq : (4 * k * a + sgn * (4 * k * a / s)) * D - N * (4 * k * a) =
          -4 * k * a * sgn * N / s := by
        field_simp [hs_pos.ne']
        dsimp only [N, D]
        linear_combination s * hsgn - sgn * hs'
      have hDN : s * (D - N) + sgn * (N + D) = 0 := by
        dsimp only [N, D]; linear_combination s * hsgn - sgn * hs'
      have hrhs : 2 * ((D - N) * (D + N) / D ^ 2) / (a * ((N + D) ^ 2 / (N * D))) =
          2 * (D - N) * N / (a * D * (N + D)) := by
        field_simp [ha.ne', hD_pos.ne', hN_pos.ne', hND]; ring
      rw [hnum_eq, div_div, hquad_id, hnum_id, hrhs,
        div_eq_div_iff (mul_ne_zero hs_pos.ne' (pow_ne_zero 2 hD_pos.ne'))
          (mul_ne_zero (mul_ne_zero ha.ne' hD_pos.ne') hND)]
      have hD_eq : D = 2 * k * a ^ 2 := by dsimp only [D]; ring
      linear_combination (-2 * D ^ 2 * N) * hDN + (2 * D * sgn * N * (N + D)) * hD_eq
    have hsmooth_both : ∀ sgn : ℝ, ContDiffOn ℝ ∞
        (fun x ↦ (2 * (κ * x ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * x ^ 2) + 1)) /
          (2 * (κ * x ^ 2))) (Ioi 0) := fun sgn ↦ by
      have hu_s : ContDiff ℝ ∞ (fun x : ℝ ↦ κ * x ^ 2) := contDiff_const.mul (contDiff_id.pow 2)
      have hsq_s : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sqrt (4 * (κ * x ^ 2) + 1)) :=
        ((contDiff_const.mul hu_s).add contDiff_const).sqrt fun x ↦ (h1u x).ne'
      exact (((contDiff_const.mul hu_s).add contDiff_const).add
        (contDiff_const.mul hsq_s)).contDiffOn.div (contDiff_const.mul hu_s).contDiffOn
        fun x hx ↦ by have : 0 < x := hx; positivity
    have hlim_both : ∀ sgn : ℝ, Tendsto
        (fun x ↦ (2 * (κ * x ^ 2) + 1 + sgn * Real.sqrt (4 * (κ * x ^ 2) + 1)) /
          (2 * (κ * x ^ 2))) atTop (𝓝 1) := fun sgn ↦ by
      have h1_lim : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (2 * (κ * x ^ 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
          hκ).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have h2_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (4 * (κ * x ^ 2) + 1) / (2 * (κ * x ^ 2)))
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun x : ℝ ↦ (2 * Real.sqrt κ + 1) / (2 * κ * x)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
          (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hsq_le : Real.sqrt (4 * (κ * x ^ 2) + 1) ≤ (2 * Real.sqrt κ + 1) * x := by
          rw [Real.sqrt_le_left (by positivity)]
          have hκsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
          have h1x : 1 ≤ x ^ 2 := by nlinarith
          nlinarith [mul_nonneg (Real.sqrt_nonneg κ) (by linarith : 0 ≤ x)]
        calc Real.sqrt (4 * (κ * x ^ 2) + 1) / (2 * (κ * x ^ 2))
            ≤ ((2 * Real.sqrt κ + 1) * x) / (2 * (κ * x ^ 2)) := by gcongr
          _ = (2 * Real.sqrt κ + 1) / (2 * κ * x) := by
            field_simp [(by linarith : 0 < x).ne', hκ.ne']
      have htot := (tendsto_const_nhds (x := (1 : ℝ))).add (h1_lim.add (h2_lim.const_mul sgn))
      rw [mul_zero, add_zero, add_zero] at htot
      refine htot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      have hden : 2 * (κ * x ^ 2) ≠ 0 := by positivity
      field_simp [hden]; ring
    have hval0 : 4 * (κ * lam1 ^ 2) + 1 = ((lam2 + lam3) / (lam2 - lam3)) ^ 2 := by
      dsimp only [κ]; field_simp [h1.ne', h2.ne', h3.ne', hdiff_ne]; ring
    by_cases hlt : lam2 < lam3
    · have hfun : a7iRatioOfA lam1 lam2 lam3 = fun a ↦
          (2 * (κ * a ^ 2) + 1 + (-1) * Real.sqrt (4 * (κ * a ^ 2) + 1)) / (2 * (κ * a ^ 2)) :=
        funext fun a ↦ by
          simp only [a7iRatioOfA, ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; ring
      rw [hfun]
      refine ⟨?_, hpos_sgn (-1) (by norm_num), hsmooth_both (-1),
        hderiv_both (-1) (by norm_num), hlim_both (-1)⟩
      dsimp only
      rw [hval0, ← neg_sub lam3 lam2, div_neg, neg_sq,
        Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
      dsimp only [κ]; field_simp [h1.ne', h2.ne', h3.ne', hdiff_ne]; ring
    · have hgt : lam3 < lam2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hfun : a7iRatioOfA lam1 lam2 lam3 = fun a ↦
          (2 * (κ * a ^ 2) + 1 + 1 * Real.sqrt (4 * (κ * a ^ 2) + 1)) / (2 * (κ * a ^ 2)) :=
        funext fun a ↦ by
          simp only [a7iRatioOfA, ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]; ring
      rw [hfun]
      refine ⟨?_, hpos_sgn 1 (by norm_num), hsmooth_both 1,
        hderiv_both 1 (by norm_num), hlim_both 1⟩
      dsimp only; rw [hval0, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
      dsimp only [κ]; field_simp [h1.ne', h2.ne', h3.ne', hdiff_ne]; ring

/-- Existence of global smooth forward Ricci flow weights `(A, B, C, D)` for Class A7i
(`GroupA7`) with arbitrary positive initial data `(λ₁, λ₂, λ₃, λ₄)` (`main.tex:669–710`). -/
theorem exists_ricciFlowWeightsA7i {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∃ δ > 0, ∃ w : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t ∈ Ioi (-δ), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2) ∧
      ((w 0).1 = lam1 ∧ (w 0).2.1 = lam2 ∧ (w 0).2.2.1 = lam3 ∧ (w 0).2.2.2 = lam4) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ))) ∧
      (∀ t ∈ Ioi (-δ),
        HasDerivAt (fun s ↦ (w s).1) ((w t).2.1 / (w t).2.2.1 + (w t).2.2.1 / (w t).2.1 + 2) t ∧
        HasDerivAt (fun s ↦ (w s).2.1)
          ((w t).2.2.1 / (w t).1 + (w t).2.2.2 / (w t).2.2.1 -
            (w t).2.1 ^ 2 / ((w t).1 * (w t).2.2.1)) t ∧
        HasDerivAt (fun s ↦ (w s).2.2.1)
          ((w t).2.1 / (w t).1 + (w t).2.2.2 / (w t).2.1 -
            (w t).2.2.1 ^ 2 / ((w t).1 * (w t).2.1)) t ∧
        HasDerivAt (fun s ↦ (w s).2.2.2) (-(w t).2.2.2 ^ 2 / ((w t).2.1 * (w t).2.2.1)) t) ∧
      (∀ t ∈ Ioi (-δ),
        (w t).2.2.2 = lam4 * (1 + 3 * lam4 / (lam2 * lam3) * t) ^ (-(1 / 3 : ℝ)) ∧
        (w t).2.1 * (w t).2.2.1 * (w t).2.2.2 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
        (w t).1 * (w t).2.2.2 * ((w t).2.1 - (w t).2.2.1) = lam1 * lam4 * (lam2 - lam3)) ∧
      Tendsto (fun t ↦ (w t).1 / (4 * t)) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ (w t).2.1 / (w t).2.2.1) atTop (𝓝 1) := by
  obtain ⟨hR0, hR_pos, hR_smooth, hR_deriv, hR_tendsto⟩ := a7iRatioOfA_props h1 h2 h3
  set R_of : ℝ → ℝ := a7iRatioOfA lam1 lam2 lam3
  set f : ℝ → ℝ := fun a ↦ R_of a + 1 / R_of a + 2
  have hf_smooth : ContDiffOn ℝ ∞ f (Ioi 0) :=
    (hR_smooth.add (contDiffOn_const.div hR_smooth fun a ha ↦ (hR_pos a ha).ne')).add
      contDiffOn_const
  have hf_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < f a := fun a ha ↦ by have := hR_pos a ha; positivity
  have hf_tendsto : Tendsto f atTop (𝓝 4) := by
    have hinv : Tendsto (fun a ↦ 1 / R_of a) atTop (𝓝 1) := by
      simpa only [one_div, inv_one] using hR_tendsto.inv₀ one_ne_zero
    convert (hR_tendsto.add hinv).add_const 2 using 1; norm_num
  obtain ⟨M, hM, hf_le⟩ : ∃ M > 0, ∀ a ≥ lam1, f a ≤ M := by
    obtain ⟨B₀, hB₀⟩ := Metric.tendsto_atTop.mp hf_tendsto 1 zero_lt_one
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_smooth.continuousOn.mono fun x hx ↦ h1.trans_le hx.1 :
        ContinuousOn f (Icc lam1 (max lam1 B₀)))
    refine ⟨max (max M₀ 5) 1, by positivity, fun a ha ↦ ?_⟩
    rcases le_or_gt a (max lam1 B₀) with haT | haT
    · exact (le_abs_self _).trans
        ((hM₀ a ⟨ha, haT⟩).trans ((le_max_left M₀ 5).trans (le_max_left _ 1)))
    · have hd : |f a - 4| < 1 := by
        simpa [Real.dist_eq] using hB₀ a ((le_max_right lam1 B₀).trans haT.le)
      exact (by linarith [(abs_lt.mp hd).2] : f a ≤ 5).trans
        ((le_max_right M₀ 5).trans (le_max_left _ 1))
  have hdiv : Tendsto (fun u ↦ ∫ s in lam1..u, (f s)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -lam1))).atTop_mul_const (inv_pos.mpr hM))
    filter_upwards [eventually_ge_atTop lam1] with u hu
    have hIcc : Icc lam1 u ⊆ Ioi 0 := fun x hx ↦ h1.trans_le hx.1
    have h2_int : IntervalIntegrable (fun s ↦ (f s)⁻¹) volume lam1 u :=
      ((hf_smooth.continuousOn.mono hIcc).inv₀ fun x hx ↦ (hf_pos x (hIcc hx)).ne')
        |>.intervalIntegrable_of_Icc hu
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_eq_add_neg] using
      intervalIntegral.integral_mono_on hu intervalIntegrable_const h2_int fun x hx ↦
        inv_anti₀ (hf_pos x (hIcc hx)) (hf_le x hx.1)
  obtain ⟨δ₀, hδ₀, A, hA_pos, hA0, hA_smooth, hA_deriv, _, hA_tendsto, _⟩ :=
    exists_contDiffOn_ode_of_pos_rate h1 hf_smooth hf_pos hdiv
  set β : ℝ := 3 * lam4 / (lam2 * lam3); have hβ : 0 < β := by positivity
  let δ := min δ₀ (1 / (2 * β)); have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsub₀ : Ioi (-δ) ⊆ Ioi (-δ₀) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsubβ : Ioi (-δ) ⊆ Ioi (-1 / β) := Ioi_subset_Ioi (le_trans (by
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hβ]; linarith)
    (neg_le_neg (min_le_right _ _)))
  set K : ℝ := lam2 * lam3 * lam4 ^ 2; have hK : 0 < K := by positivity
  let D : ℝ → ℝ := fun t ↦ lam4 * (1 + β * t) ^ (-(1 / 3 : ℝ))
  let R : ℝ → ℝ := fun t ↦ R_of (A t)
  let B : ℝ → ℝ := fun t ↦ Real.sqrt (K * R t) / D t
  let C : ℝ → ℝ := fun t ↦ Real.sqrt (K / R t) / D t
  have hD_pos : ∀ t ∈ Ioi (-δ), 0 < D t := fun t ht ↦ mul_pos h4 (Real.rpow_pos_of_pos (by
    have : -1 / β < t := hsubβ ht; rw [div_lt_iff₀ hβ] at this; linarith) _)
  have hR_t_pos : ∀ t ∈ Ioi (-δ), 0 < R t := fun t ht ↦ hR_pos (A t) (hA_pos t (hsub₀ ht))
  have hB_pos : ∀ t ∈ Ioi (-δ), 0 < B t := fun t ht ↦
    div_pos (Real.sqrt_pos.mpr (mul_pos hK (hR_t_pos t ht))) (hD_pos t ht)
  have hC_pos : ∀ t ∈ Ioi (-δ), 0 < C t := fun t ht ↦
    div_pos (Real.sqrt_pos.mpr (div_pos hK (hR_t_pos t ht))) (hD_pos t ht)
  have hD_smooth : ContDiffOn ℝ ∞ D (Ioi (-δ)) :=
    contDiffOn_const.mul ((contDiffOn_linear_rpow hβ).mono hsubβ)
  have hR_t_smooth : ContDiffOn ℝ ∞ R (Ioi (-δ)) :=
    hR_smooth.comp (hA_smooth.mono hsub₀) fun t ht ↦ hA_pos t (hsub₀ ht)
  have hB_smooth : ContDiffOn ℝ ∞ B (Ioi (-δ)) :=
    ((contDiffOn_const.mul hR_t_smooth).sqrt fun t ht ↦ (mul_pos hK (hR_t_pos t ht)).ne').div
      hD_smooth fun t ht ↦ (hD_pos t ht).ne'
  have hC_smooth : ContDiffOn ℝ ∞ C (Ioi (-δ)) :=
    ((contDiffOn_const.div hR_t_smooth fun t ht ↦ (hR_t_pos t ht).ne').sqrt
      fun t ht ↦ (div_pos hK (hR_t_pos t ht)).ne').div hD_smooth fun t ht ↦ (hD_pos t ht).ne'
  have hBCD2 : ∀ t ∈ Ioi (-δ), B t * C t * (D t) ^ 2 = K := fun t ht ↦ by
    dsimp only [B, C]; have hD0 := (hD_pos t ht).ne'; have hR0t := (hR_t_pos t ht).ne'
    have hprod_eq : (K * R t) * (K / R t) = K ^ 2 := by field_simp [hR0t]
    rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hD0),
      ← Real.sqrt_mul (mul_pos hK (hR_t_pos t ht)).le, hprod_eq, Real.sqrt_sq hK.le]
  have hBC_ratio : ∀ t ∈ Ioi (-δ), B t / C t = R t := fun t ht ↦ by
    dsimp only [B, C]; have hR0t := (hR_t_pos t ht).ne'
    have hdiv_eq : (K * R t) / (K / R t) = (R t) ^ 2 := by field_simp [hK.ne', hR0t]
    rw [div_div_div_cancel_right₀ (hD_pos t ht).ne',
      ← Real.sqrt_div (mul_pos hK (hR_t_pos t ht)).le, hdiv_eq, Real.sqrt_sq (hR_t_pos t ht).le]
  have hD0 : D 0 = lam4 := by simp [D]
  have hR0_t : R 0 = lam2 / lam3 := by simp [R, hA0, hR0]
  have hB0 : B 0 = lam2 := by
    dsimp only [B]; rw [hR0_t, hD0]
    rw [show K * (lam2 / lam3) = (lam2 * lam4) ^ 2 by dsimp only [K]; field_simp [h3.ne'],
      Real.sqrt_sq (mul_pos h2 h4).le, mul_div_cancel_right₀ _ h4.ne']
  have hC0 : C 0 = lam3 := by
    dsimp only [C]; rw [hR0_t, hD0]
    rw [show K / (lam2 / lam3) = (lam3 * lam4) ^ 2 by dsimp only [K]; field_simp [h2.ne', h3.ne'],
      Real.sqrt_sq (mul_pos h3 h4).le, mul_div_cancel_right₀ _ h4.ne']
  have hD_deriv : ∀ t ∈ Ioi (-δ), HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := fun t ht ↦ by
    have hlin : 0 < 1 + β * t := by
      have : -1 / β < t := hsubβ ht; rw [div_lt_iff₀ hβ] at this; linarith
    refine ((hasDerivAt_linear_rpow hβ (hsubβ ht)).const_mul lam4).congr_deriv ?_
    have hBC : B t * C t = K / (D t) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 (hD_pos t ht).ne')]; exact hBCD2 t ht
    have hp1 : (1 + β * t) ^ (-(1 / 3 : ℝ) - 1) = ((1 + β * t) ^ (-(1 / 3 : ℝ))) ^ 4 := by
      rw [← Real.rpow_natCast ((1 + β * t) ^ (-(1 / 3 : ℝ))) 4, ← Real.rpow_mul hlin.le]
      congr 1; norm_num
    rw [hBC, div_div_eq_mul_div, show -(D t) ^ 2 * (D t) ^ 2 = -(D t) ^ 4 by ring]
    change lam4 * (-(1 / 3 : ℝ) * β * (1 + β * t) ^ (-(1 / 3 : ℝ) - 1)) = -(D t) ^ 4 / K
    have hD4 : (D t) ^ 4 = lam4 ^ 4 * ((1 + β * t) ^ (-(1 / 3 : ℝ))) ^ 4 := by
      dsimp only [D]; ring
    rw [hp1, hD4]; dsimp only [β, K]
    field_simp [h2.ne', h3.ne', h4.ne', (Real.rpow_pos_of_pos hlin _).ne']
  have hR_deriv_t : ∀ t ∈ Ioi (-δ), HasDerivAt R (2 * (1 - (R t) ^ 2) / A t) t := fun t ht ↦ by
    have hAt : 0 < A t := hA_pos t (hsub₀ ht)
    refine ((hR_deriv (A t) hAt).comp t (hA_deriv t (hsub₀ ht))).congr_deriv ?_
    dsimp only [Function.comp_def, R, f]; have hRt := hR_t_pos t ht
    field_simp [hAt.ne', (by positivity : R_of (A t) + 1 / R_of (A t) + 2 ≠ 0),
      (by positivity : (R_of (A t) ^ 2 + 1) / R_of (A t) + 2 ≠ 0)]
  have hA_deriv_t : ∀ t ∈ Ioi (-δ), HasDerivAt A (B t / C t + C t / B t + 2) t := fun t ht ↦ by
    refine (hA_deriv t (hsub₀ ht)).congr_deriv ?_
    have hbr := hBC_ratio t ht; dsimp only [f, R] at hbr ⊢
    rw [← hbr]; field_simp [(hB_pos t ht).ne', (hC_pos t ht).ne', (hR_t_pos t ht).ne']
  have hB_deriv_t : ∀ t ∈ Ioi (-δ),
      HasDerivAt B (C t / A t + D t / C t - (B t) ^ 2 / (A t * C t)) t := fun t ht ↦ by
    have hAt := (hA_pos t (hsub₀ ht)).ne'; have hBt := (hB_pos t ht).ne'
    have hCt := (hC_pos t ht).ne'; have hDt := (hD_pos t ht).ne'
    have hKR : 0 < K * R t := mul_pos hK (hR_t_pos t ht)
    have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (K * R s))
        (K * (2 * (1 - (R t) ^ 2) / A t) / (2 * Real.sqrt (K * R t))) t := by
      refine (((hR_deriv_t t ht).const_mul K).sqrt hKR.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hKR).ne']
    refine (hsq_d.div (hD_deriv t ht) hDt).congr_deriv ?_
    have hbr := hBC_ratio t ht; have hbcd := hBCD2 t ht
    have hsq_eq : Real.sqrt (K * R t) = B t * D t := by dsimp only [B]; rw [div_mul_cancel₀ _ hDt]
    rw [hsq_eq, ← hbr]; dsimp only [K] at hbcd ⊢; clear_value B C D
    field_simp [hAt, hBt, hCt, hDt, (hR_t_pos t ht).ne']
    linear_combination ((B t) ^ 2 - (C t) ^ 2) * hbcd
  have hC_deriv_t : ∀ t ∈ Ioi (-δ),
      HasDerivAt C (B t / A t + D t / B t - (C t) ^ 2 / (A t * B t)) t := fun t ht ↦ by
    have hAt := (hA_pos t (hsub₀ ht)).ne'; have hBt := (hB_pos t ht).ne'
    have hCt := (hC_pos t ht).ne'; have hRt := (hR_t_pos t ht).ne'
    have hev : (fun s ↦ B s / R s) =ᶠ[𝓝 t] C :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [← hBC_ratio s hs]; field_simp [(hB_pos s hs).ne', (hC_pos s hs).ne']
    refine (((hB_deriv_t t ht).div (hR_deriv_t t ht) hRt).congr_of_eventuallyEq
      hev.symm).congr_deriv ?_
    rw [← hBC_ratio t ht]; field_simp [hAt, hBt, hCt]; ring
  have hode_all : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (B t / C t + C t / B t + 2) t ∧
      HasDerivAt B (C t / A t + D t / C t - (B t) ^ 2 / (A t * C t)) t ∧
      HasDerivAt C (B t / A t + D t / B t - (C t) ^ 2 / (A t * B t)) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t :=
    fun t ht ↦ ⟨hA_deriv_t t ht, hB_deriv_t t ht, hC_deriv_t t ht, hD_deriv t ht⟩
  have hADBC : ∀ t ∈ Ioi (-δ), A t * D t * (B t - C t) = lam1 * lam4 * (lam2 - lam3) := by
    intro t ht
    rw [a7i_conserved_ADBC isOpen_Ioi (convex_Ioi (-δ))
      (fun τ hτ ↦ (hA_pos τ (hsub₀ hτ)).ne') (fun τ hτ ↦ (hB_pos τ hτ).ne')
      (fun τ hτ ↦ (hC_pos τ hτ).ne') hode_all (neg_lt_zero.mpr hδ) ht, hA0, hB0, hC0, hD0]
  have hBC_tendsto : Tendsto (fun t ↦ B t / C t) atTop (𝓝 1) :=
    (hR_tendsto.comp hA_tendsto).congr'
      ((eventually_gt_atTop (-δ)).mono fun t ht ↦ (hBC_ratio t ht).symm)
  have hA_div4 : Tendsto (fun t ↦ A t / (4 * t)) atTop (𝓝 1) := by
    have h4 := (tendsto_div_id_of_hasDerivAt_tendsto
      (fun t ht ↦ hA_deriv t (hsub₀ ht)) (hf_tendsto.comp hA_tendsto)).div_const 4
    rw [div_self (by norm_num : (4 : ℝ) ≠ 0)] at h4
    exact h4.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by rw [div_div, mul_comm t 4])
  refine ⟨δ, hδ, fun t ↦ (A t, B t, C t, D t),
    fun t ht ↦ ⟨hA_pos t (hsub₀ ht), hB_pos t ht, hC_pos t ht, hD_pos t ht⟩,
    ⟨hA0, hB0, hC0, hD0⟩, ⟨hA_smooth.mono hsub₀, hB_smooth, hC_smooth, hD_smooth⟩,
    hode_all, fun t ht ↦ ⟨rfl, hBCD2 t ht, hADBC t ht⟩, hA_div4, hBC_tendsto⟩

/-- Canonical backward extension radius `δ > 0` for Class A7i Ricci flow weights. -/
def ricciFlowHorizonA7i (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) : ℝ :=
  (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose

/-- Definitional unfolding of `ricciFlowHorizonA7i`. -/
theorem ricciFlowHorizonA7i_def (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 =
      (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose := by rfl

/-- Positivity of `ricciFlowHorizonA7i`. -/
theorem ricciFlowHorizonA7i_pos {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    0 < ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 := by
  rw [ricciFlowHorizonA7i_def]; exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.1

/-- Canonical global forward Ricci flow weights `(A(t), B(t), C(t), D(t))` for Class A7i. -/
def ricciFlowWeightsA7i (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ℝ × ℝ × ℝ × ℝ :=
  (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose

/-- Definitional unfolding of `ricciFlowWeightsA7i`. -/
theorem ricciFlowWeightsA7i_def (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 =
      (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose := by rfl

/-- Strict positivity of `ricciFlowWeightsA7i` on `(-ricciFlowHorizonA7i, ∞)`. -/
theorem ricciFlowWeightsA7i_pos {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4)) :
    let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 := by
  rw [ricciFlowWeightsA7i_def]; rw [ricciFlowHorizonA7i_def] at ht
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.1 t ht

/-- Initial values of `ricciFlowWeightsA7i` at `t = 0`. -/
theorem ricciFlowWeightsA7i_init {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w 0).1 = lam1 ∧ (w 0).2.1 = lam2 ∧ (w 0).2.2.1 = lam3 ∧ (w 0).2.2.2 = lam4 := by
  rw [ricciFlowWeightsA7i_def]
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.2.1

/-- Smoothness of `ricciFlowWeightsA7i` on `(-ricciFlowHorizonA7i, ∞)`. -/
theorem ricciFlowWeightsA7i_smooth {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let δ := ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ)) := by
  rw [ricciFlowWeightsA7i_def, ricciFlowHorizonA7i_def]
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.1

/-- `ricciFlowWeightsA7i` solves the Class A7i Ricci flow ODEs on `(-ricciFlowHorizonA7i, ∞)`. -/
theorem ricciFlowWeightsA7i_ode {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4)) :
    let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    HasDerivAt (fun s ↦ (w s).1) ((w t).2.1 / (w t).2.2.1 + (w t).2.2.1 / (w t).2.1 + 2) t ∧
    HasDerivAt (fun s ↦ (w s).2.1)
      ((w t).2.2.1 / (w t).1 + (w t).2.2.2 / (w t).2.2.1 -
        (w t).2.1 ^ 2 / ((w t).1 * (w t).2.2.1)) t ∧
    HasDerivAt (fun s ↦ (w s).2.2.1)
      ((w t).2.1 / (w t).1 + (w t).2.2.2 / (w t).2.1 -
        (w t).2.2.1 ^ 2 / ((w t).1 * (w t).2.1)) t ∧
    HasDerivAt (fun s ↦ (w s).2.2.2) (-(w t).2.2.2 ^ 2 / ((w t).2.1 * (w t).2.2.1)) t := by
  rw [ricciFlowWeightsA7i_def]; rw [ricciFlowHorizonA7i_def] at ht
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.1 t ht

/-- Closed-form `D(t)` and conserved invariants for `ricciFlowWeightsA7i`. -/
theorem ricciFlowWeightsA7i_cons {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4)) :
    let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w t).2.2.2 = lam4 * (1 + 3 * lam4 / (lam2 * lam3) * t) ^ (-(1 / 3 : ℝ)) ∧
    (w t).2.1 * (w t).2.2.1 * (w t).2.2.2 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
    (w t).1 * (w t).2.2.2 * ((w t).2.1 - (w t).2.2.1) = lam1 * lam4 * (lam2 - lam3) := by
  rw [ricciFlowWeightsA7i_def]; rw [ricciFlowHorizonA7i_def] at ht
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.2.1 t ht

/-- Linear growth `A(t) / (4t) → 1` for `ricciFlowWeightsA7i`. -/
theorem ricciFlowWeightsA7i_A_lim {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    Tendsto (fun t ↦ (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 / (4 * t))
      atTop (𝓝 1) := by
  rw [ricciFlowWeightsA7i_def]
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.2.2.1

/-- Ratio convergence `B(t) / C(t) → 1` for `ricciFlowWeightsA7i`. -/
theorem ricciFlowWeightsA7i_BC_lim {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    Tendsto (fun t ↦ (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) atTop (𝓝 1) := by
  rw [ricciFlowWeightsA7i_def]
  exact (exists_ricciFlowWeightsA7i h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.2.2.2

/-- Canonical global forward smooth Ricci flow metric family on `GroupA7` (`U3I0`) diagonal in
a frame `α` with initial weights `(λ₁, λ₂, λ₃, λ₄)`. -/
def ricciFlowMetricA7i
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA7))
    (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Heis ∞ (ℝ × E2 × ℝ)
      (fun x : GroupA7 ↦ TangentSpace I4Heis x) :=
  let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  diagLieMetricFamilyOnFour α (ricciFlowHorizonA7i_pos h1 h2 h3 h4)
    (A := fun t ↦ (w t).1) (B := fun t ↦ (w t).2.1)
    (C := fun t ↦ (w t).2.2.1) (D := fun t ↦ (w t).2.2.2)
    (fun _ ht ↦ ricciFlowWeightsA7i_pos h1 h2 h3 h4 ht)

/-- Definitional unfolding of `ricciFlowMetricA7i`. -/
theorem ricciFlowMetricA7i_def
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA7))
    (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowMetricA7i α lam1 lam2 lam3 lam4 h1 h2 h3 h4 =
      let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
      diagLieMetricFamilyOnFour α (ricciFlowHorizonA7i_pos h1 h2 h3 h4)
        (A := fun t ↦ (w t).1) (B := fun t ↦ (w t).2.1)
        (C := fun t ↦ (w t).2.2.1) (D := fun t ↦ (w t).2.2.2)
        (fun _ ht ↦ ricciFlowWeightsA7i_pos h1 h2 h3 h4 ht) := by rfl

/-- `ricciFlowMetricA7i` is a smooth Ricci flow on `GroupA7` (`U3I0`) on `[0, ∞)` in any frame
`α` preserving `a7StructConst`. -/
theorem isSmoothRicciFlowOn_ricciFlowMetricA7i
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA7))
    (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k : Fin 4, a7StructConst i j k • α k)
    (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA7i α lam1 lam2 lam3 lam4 h1 h2 h3 h4) (Ici 0) := by
  let δ := ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  have hpos : ∀ t ∈ Ioi (-δ),
      0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    fun _ ht ↦ ricciFlowWeightsA7i_pos h1 h2 h3 h4 ht
  have hw : ∀ t ∈ Ioi (-δ), ∀ i : Fin 4,
      0 < (![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2] : Fin 4 → ℝ) i := fun t ht i ↦ by
    obtain ⟨hA, hB, hC, hD⟩ := hpos t ht; fin_cases i <;> simp [hA, hB, hC, hD]
  have hmf_std : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
      (fun t ↦ diagBasisBilin basisA7 ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2])
      (Ioi (-δ)) (fun t ht ↦ isInnerProductForm_diagBasisBilin basisA7 (hw t ht)) :=
    (isMetricFlowOn_diagBasisBilin_basisA7_iff (fun t ↦ (w t).1) (fun t ↦ (w t).2.1)
      (fun t ↦ (w t).2.2.1) (fun t ↦ (w t).2.2.2) (Ioi (-δ))
      (fun _ ht ↦ (hpos _ ht).1) (fun _ ht ↦ (hpos _ ht).2.1)
      (fun _ ht ↦ (hpos _ ht).2.2.1) (fun _ ht ↦ (hpos _ ht).2.2.2)).mpr
      (fun _ ht ↦ ricciFlowWeightsA7i_ode h1 h2 h3 h4 ht)
  have hmf : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
      (fun t ↦ diagBasisBilin α ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2]) (Ioi (-δ))
      (isInnerProductForm_diagBasisBilin_four α hpos) :=
    (isMetricFlowOn_diagBasisBilin_congr α basisA7 a7StructConst hbr bracket_basisA7_eq_sum
      (fun t ↦ ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2]) (Ioi (-δ)) hw).mpr hmf_std
  obtain ⟨hAs, hBs, hCs, hDs⟩ := ricciFlowWeightsA7i_smooth h1 h2 h3 h4
  rw [ricciFlowMetricA7i_def, diagLieMetricFamilyOnFour_def]
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow (ricciFlowHorizonA7i_pos h1 h2 h3 h4) _
    (isInnerProductForm_diagBasisBilin_four α hpos)
    (contDiffOn_diagBasisBilin_four α hAs hBs hCs hDs) hmf

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, B, C, D)` of the Class A7i Ricci flow ODEs
on `[0, ∞)` with initial values `(λ₁, λ₂, λ₃, λ₄)` agrees on `[0, ∞)` with
`ricciFlowWeightsA7i`. -/
theorem eq_ricciFlowWeightsA7i_of_ode {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt A (B t / C t + C t / B t + 2) t ∧
      HasDerivAt B (C t / A t + D t / C t - (B t) ^ 2 / (A t * C t)) t ∧
      HasDerivAt C (B t / A t + D t / B t - (C t) ^ 2 / (A t * B t)) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t) :
    ∀ t ∈ Ici (0 : ℝ),
      (A t, B t, C t, D t) = ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t := by
  set K : ℝ := lam2 * lam3 * lam4 ^ 2
  set β : ℝ := 3 * lam4 / (lam2 * lam3)
  have hK : 0 < K := by positivity
  have hβ : 0 < β := by positivity
  have hBCD2 : ∀ t ∈ Ici (0 : ℝ), B t * C t * (D t) ^ 2 = K := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ B s * C s * (D s) ^ 2)
      (fun s hs ↦ by
        obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs.1
        obtain ⟨_, hBd, hCd, hDd⟩ := hode s hs.1
        refine ((hBd.fun_mul hCd).fun_mul (hDd.fun_pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hAs.ne', hBs.ne', hCs.ne']; ring) ht
    simpa [h0.2.1, h0.2.2.1, h0.2.2.2, K] using hconst
  have hD_eq : ∀ t ∈ Ici (0 : ℝ), D t = lam4 * (1 + β * t) ^ (-(1 / 3 : ℝ)) := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ (D s)⁻¹ ^ 3 - (3 / K) * s)
      (fun s hs ↦ by
        obtain ⟨_, hBs, hCs, hDs⟩ := hpos s hs.1
        obtain ⟨_, _, _, hDd⟩ := hode s hs.1
        refine (((hDd.inv hDs.ne').fun_pow 3).sub ((hasDerivAt_id s).const_mul (3 / K))).congr_deriv
          ?_
        have hbcd := hBCD2 s hs.1
        simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.inv_apply]
        field_simp [hBs.ne', hCs.ne', hDs.ne', hK.ne']
        dsimp only [K] at hbcd ⊢; linear_combination -3 * hbcd) ht
    have hlin : 0 < 1 + β * t := by have : 0 ≤ t := ht; positivity
    have hD_inv_cube : (D t)⁻¹ ^ 3 = (lam4⁻¹ * (1 + β * t) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + β * t) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hlin.le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
      have h0' : (D 0)⁻¹ ^ 3 - (3 / K) * 0 = lam4⁻¹ ^ 3 := by simp [h0.2.2.2]
      rw [h0'] at hconst
      have h3K : 3 / K = lam4⁻¹ ^ 3 * β := by
        dsimp only [K, β]; field_simp [h2.ne', h3.ne', h4.ne']
      linear_combination hconst + t * h3K
    have hxy := (pow_left_inj₀ (inv_pos.mpr (hpos t ht).2.2.2).le
      (mul_pos (inv_pos.mpr h4) (Real.rpow_pos_of_pos hlin _)).le
      (by decide : 3 ≠ 0)).mp hD_inv_cube
    exact inv_inj.mp (by rw [Real.rpow_neg hlin.le, mul_inv, inv_inv]; exact hxy)
  have hADBC : ∀ t ∈ Ici (0 : ℝ), A t * D t * (B t - C t) = lam1 * lam4 * (lam2 - lam3) :=
    fun t ht ↦ by
      have hconst := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A s * D s * (B s - C s))
        (fun s hs ↦ by
          obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs.1
          obtain ⟨hAd, hBd, hCd, hDd⟩ := hode s hs.1
          refine ((hAd.fun_mul hDd).fun_mul (hBd.fun_sub hCd)).congr_deriv ?_
          field_simp [hAs.ne', hBs.ne', hCs.ne']; ring) ht
      simpa [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] using hconst
  have hmem : ∀ {s : ℝ},
      s ∈ Ici (0 : ℝ) → s ∈ Ioi (-ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4) :=
    fun hs ↦ lt_of_lt_of_le (neg_lt_zero.mpr (ricciFlowHorizonA7i_pos h1 h2 h3 h4)) hs
  have h0_w := ricciFlowWeightsA7i_init h1 h2 h3 h4
  intro t ht
  have hw_pos := ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem ht)
  have hDt_eq : D t = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2 := by
    rw [hD_eq t ht, (ricciFlowWeightsA7i_cons h1 h2 h3 h4 (hmem ht)).1]
  by_cases heq : lam2 = lam3
  · have hBC_of : ∀ {B' C' A' D' : ℝ → ℝ}, (∀ s ∈ Ici (0 : ℝ), 0 < A' s ∧ 0 < D' s) →
        (∀ s ∈ Ici (0 : ℝ), A' s * D' s * (B' s - C' s) = lam1 * lam4 * (lam2 - lam3)) →
        ∀ s ∈ Ici (0 : ℝ), B' s = C' s := fun {B' C' A' D'} hp had s hs ↦ by
      have h0' := had s hs; rw [heq, sub_self, mul_zero] at h0'
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp h0').resolve_left (mul_pos (hp s hs).1 (hp s hs).2).ne')
    have hBC1 := hBC_of (fun s hs ↦ ⟨(hpos s hs).1, (hpos s hs).2.2.2⟩) hADBC
    have hBC2 := hBC_of
      (fun s hs ↦ ⟨(ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem hs)).1,
        (ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem hs)).2.2.2⟩)
      (fun s hs ↦ (ricciFlowWeightsA7i_cons h1 h2 h3 h4 (hmem hs)).2.2)
    have hA_lin : ∀ {A' B' C' : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) t, 0 < C' s) → A' 0 = lam1 →
        (∀ s ∈ Icc (0 : ℝ) t, B' s = C' s) →
        (∀ s ∈ Icc (0 : ℝ) t, HasDerivAt A' (B' s / C' s + C' s / B' s + 2) s) →
        A' t = lam1 + 4 * t := fun {A' B' C'} hC0' h0' hbc' had' ↦ by
      have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A' s - 4 * s) (fun s hs ↦
        ((had' s hs).sub ((hasDerivAt_id s).const_mul 4)).congr_deriv
          (by rw [hbc' s hs, div_self (hC0' s hs).ne']; ring)) ht
      simp only [sub_zero, mul_zero, h0'] at hc; linarith
    have hAt1 := hA_lin (fun s hs ↦ (hpos s hs.1).2.2.1) h0.1 (fun s hs ↦ hBC1 s hs.1)
      (fun s hs ↦ (hode s hs.1).1)
    have hAt2 := hA_lin (fun s hs ↦ (ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem hs.1)).2.2.1)
      h0_w.1 (fun s hs ↦ hBC2 s hs.1)
      (fun s hs ↦ (ricciFlowWeightsA7i_ode h1 h2 h3 h4 (hmem hs.1)).1)
    have hBt_sq : B t ^ 2 = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 ^ 2 := by
      have hK1 := hBCD2 t ht; have hK2 := (ricciFlowWeightsA7i_cons h1 h2 h3 h4 (hmem ht)).2.1
      rw [← hBC1 t ht, hDt_eq] at hK1; rw [← hBC2 t ht] at hK2
      exact mul_right_cancel₀ (pow_ne_zero 2 hw_pos.2.2.2.ne') (by linear_combination hK1 - hK2)
    have hBt_eq : B t = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 :=
      (pow_left_inj₀ (hpos t ht).2.1.le hw_pos.2.1.le (by decide : 2 ≠ 0)).mp hBt_sq
    exact Prod.ext (hAt1.trans hAt2.symm)
      (Prod.ext hBt_eq (Prod.ext (by rw [← hBC1 t ht, ← hBC2 t ht]; exact hBt_eq) hDt_eq))
  · have hRatio_eq : ∀ {A' B' C' D' : ℝ → ℝ},
        (∀ s ∈ Ici (0 : ℝ), 0 < A' s ∧ 0 < B' s ∧ 0 < C' s ∧ 0 < D' s) →
        (∀ s ∈ Ici (0 : ℝ), B' s * C' s * (D' s) ^ 2 = K) →
        (∀ s ∈ Ici (0 : ℝ), A' s * D' s * (B' s - C' s) = lam1 * lam4 * (lam2 - lam3)) →
        ∀ s ∈ Ici (0 : ℝ), B' s / C' s = a7iRatioOfA lam1 lam2 lam3 (A' s) :=
      fun {A' B' C' D'} hp hbcd had s hs ↦ by
        obtain ⟨hAs, _, hCs, hDs⟩ := hp s hs
        set R := B' s / C' s
        set κ := lam2 * lam3 / (lam1 * (lam2 - lam3)) ^ 2; set u := κ * (A' s) ^ 2
        have hdiff_ne : lam2 - lam3 ≠ 0 := sub_ne_zero.mpr heq
        have hu : 0 < u := mul_pos (div_pos (mul_pos h2 h3)
          (sq_pos_of_ne_zero (mul_ne_zero h1.ne' hdiff_ne))) (sq_pos_of_ne_zero hAs.ne')
        have hquad : u * (R - 1) ^ 2 - R = 0 := by
          have hcross : B' s * C' s * (D' s) ^ 2 * (lam1 * lam4 * (lam2 - lam3)) ^ 2 =
              K * (A' s * D' s * (B' s - C' s)) ^ 2 := by rw [hbcd s hs, had s hs]
          dsimp only [u, κ, R, K]; field_simp [h1.ne', h4.ne', hCs.ne', hdiff_ne]
          have hcross' : B' s * C' s * (lam1 * (lam2 - lam3)) ^ 2 =
              lam2 * lam3 * (A' s) ^ 2 * (B' s - C' s) ^ 2 :=
            mul_right_cancel₀ (pow_ne_zero 2 (mul_pos hDs h4).ne') (by linear_combination hcross)
          linear_combination -hcross'
        have hsq_id : (2 * u * R - (2 * u + 1)) ^ 2 = 4 * u + 1 := by
          linear_combination 4 * u * hquad
        have had_r : A' s * D' s * C' s * (R - 1) = lam1 * lam4 * (lam2 - lam3) := by
          have ha1 := had s hs; dsimp only [R]; field_simp [hCs.ne']; exact ha1
        have h1u : 0 < 4 * u + 1 := by linarith
        have hs_pos : 0 < Real.sqrt (4 * u + 1) := Real.sqrt_pos.mpr h1u
        have hprod_sq : (2 * u * R - (2 * u + 1) - Real.sqrt (4 * u + 1)) *
            (2 * u * R - (2 * u + 1) + Real.sqrt (4 * u + 1)) = 0 := by
          linear_combination hsq_id - Real.sq_sqrt h1u.le
        by_cases hlt : lam2 < lam3
        · have hR_lt : R - 1 < 0 := by nlinarith [mul_pos (mul_pos hAs hDs) hCs, mul_pos h1 h4]
          have hlin : 2 * u * R - (2 * u + 1) = -Real.sqrt (4 * u + 1) := by
            have : 2 * u * R - (2 * u + 1) < 0 := by nlinarith
            linarith [(mul_eq_zero.mp hprod_sq).resolve_left (by linarith)]
          simp only [a7iRatioOfA, ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          change R = (2 * u + 1 - Real.sqrt (4 * u + 1)) / (2 * u)
          rw [eq_div_iff (by positivity)]; linear_combination hlin
        · have hgt : lam3 < lam2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
          have hR_gt : 0 < R - 1 := by nlinarith [mul_pos (mul_pos hAs hDs) hCs, mul_pos h1 h4]
          have hlin : 2 * u * R - (2 * u + 1) = Real.sqrt (4 * u + 1) := by
            have : 0 < 2 * u * R - (2 * u + 1) := by nlinarith
            linarith [(mul_eq_zero.mp hprod_sq).resolve_right (by linarith)]
          simp only [a7iRatioOfA, ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
          change R = (2 * u + 1 + Real.sqrt (4 * u + 1)) / (2 * u)
          rw [eq_div_iff (by positivity)]; linear_combination hlin
    have hR1 := hRatio_eq hpos hBCD2 hADBC
    have hR2 := hRatio_eq (fun s hs ↦ ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem hs))
      (fun s hs ↦ (ricciFlowWeightsA7i_cons h1 h2 h3 h4 (hmem hs)).2.1)
      (fun s hs ↦ (ricciFlowWeightsA7i_cons h1 h2 h3 h4 (hmem hs)).2.2)
    obtain ⟨_, hR_pos, hR_smooth, _, _⟩ := a7iRatioOfA_props h1 h2 h3
    set R_of := a7iRatioOfA lam1 lam2 lam3
    set f : ℝ → ℝ := fun a ↦ R_of a + 1 / R_of a + 2
    have hf_smooth : ContDiffOn ℝ ∞ f (Ioi 0) :=
      (hR_smooth.add (contDiffOn_const.div hR_smooth fun a ha ↦ (hR_pos a ha).ne')).add
        contDiffOn_const
    have hf_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < f a := fun a ha ↦ by have := hR_pos a ha; positivity
    let F : ℝ → ℝ := fun u ↦ ∫ s in lam1..u, (f s)⁻¹
    have hF_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f u)⁻¹ u := fun u hu ↦ by
      have hcont : ContinuousOn (fun s ↦ (f s)⁻¹) (Ioi 0) :=
        hf_smooth.continuousOn.inv₀ fun s hs ↦ (hf_pos s hs).ne'
      have hIcc : uIcc lam1 u ⊆ Ioi 0 := by
        rcases le_total lam1 u with hle | hle
        · rw [uIcc_of_le hle]; exact fun x hx ↦ h1.trans_le hx.1
        · rw [uIcc_of_ge hle]; exact fun x hx ↦ hu.trans_le hx.1
      have hst := intervalIntegral.integral_hasStrictDerivAt_right
        ((hcont.mono hIcc).intervalIntegrable)
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hu, hcont.aestronglyMeasurable isOpen_Ioi.measurableSet⟩
        (hcont.continuousAt (isOpen_Ioi.mem_nhds hu))
      exact hst.hasDerivAt
    have hF_strict : StrictMonoOn F (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
          rw [(hF_deriv u (interior_subset hu)).deriv]
          exact inv_pos.mpr (hf_pos u (interior_subset hu))
    have hF_of : ∀ {A' : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) t, 0 < A' s) → A' 0 = lam1 →
        (∀ s ∈ Icc (0 : ℝ) t, HasDerivAt A' (f (A' s)) s) → F (A' t) = t :=
      fun {A'} hposA h0A hdA ↦ by
        have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ F (A' s) - s) (fun s hs ↦
          (((hF_deriv (A' s) (hposA s hs)).comp s (hdA s hs)).sub (hasDerivAt_id s)).congr_deriv
            (by rw [inv_mul_cancel₀ (hf_pos (A' s) (hposA s hs)).ne', sub_self])) ht
        dsimp only [F] at hc
        rw [h0A, intervalIntegral.integral_same, sub_zero, sub_eq_zero] at hc; exact hc
    have hF1 : F (A t) = t := hF_of (fun s hs ↦ (hpos s hs.1).1) h0.1 fun s hs ↦
      (hode s hs.1).1.congr_deriv (by
        dsimp only [f]; rw [← hR1 s hs.1]
        field_simp [(hpos s hs.1).2.1.ne', (hpos s hs.1).2.2.1.ne'])
    have hF2 : F ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) = t := hF_of
      (fun s hs ↦ (ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem hs.1)).1) h0_w.1 fun s hs ↦
        (ricciFlowWeightsA7i_ode h1 h2 h3 h4 (hmem hs.1)).1.congr_deriv (by
          have hps := ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hmem hs.1)
          dsimp only [f]; rw [← hR2 s hs.1]; field_simp [hps.2.1.ne', hps.2.2.1.ne'])
    have hAt_eq : A t = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 :=
      hF_strict.injOn (hpos t ht).1 hw_pos.1 (hF1.trans hF2.symm)
    have hRt_eq : B t / C t =
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 /
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 := by
      rw [hR1 t ht, hR2 t ht, hAt_eq]
    have hBt_sq : B t ^ 2 = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 ^ 2 := by
      have hK1 := hBCD2 t ht; have hK2 := (ricciFlowWeightsA7i_cons h1 h2 h3 h4 (hmem ht)).2.1
      rw [hDt_eq] at hK1
      have hBC_prod : B t * C t =
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 :=
        mul_right_cancel₀ (pow_ne_zero 2 hw_pos.2.2.2.ne') (by linear_combination hK1 - hK2)
      have hBt_sq_0 : B t ^ 2 = B t * C t * (B t / C t) := by
        rw [mul_assoc, mul_div_cancel₀ _ (hpos t ht).2.2.1.ne', ← sq]
      calc B t ^ 2 = B t * C t * (B t / C t) := hBt_sq_0
        _ = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 *
            (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 *
            ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 /
            (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) := by
          rw [hBC_prod, hRt_eq]
        _ = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 ^ 2 := by
          rw [mul_assoc, mul_div_cancel₀ _ hw_pos.2.2.1.ne', ← sq]
    have hBt_eq : B t = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 :=
      (pow_left_inj₀ (hpos t ht).2.1.le hw_pos.2.1.le (by decide : 2 ≠ 0)).mp hBt_sq
    have hCt_eq : C t = (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 := by
      rw [hBt_eq] at hRt_eq
      exact mul_left_cancel₀ hw_pos.2.1.ne'
        ((div_eq_div_iff (hpos t ht).2.2.1.ne' hw_pos.2.2.1.ne').mp hRt_eq).symm
    exact Prod.ext hAt_eq (Prod.ext hBt_eq (Prod.ext hCt_eq hDt_eq))

private theorem a7i_asymptotics_iff {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
    let wBar := ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
    Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) ∧
    (Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2) ∧
    (lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 →
      Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1)) ∧
    Tendsto (fun t ↦ (w t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.1 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.1) atTop (𝓝 0) := by
  intro w wBar; dsimp only [w, wBar]
  let δ := ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let δBar := ricciFlowHorizonA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  have hpos : ∀ᶠ t in atTop,
      (0 < (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 ∧
       0 < (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 ∧
       0 < (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 ∧
       0 < (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2) ∧
      (0 < (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).1 ∧
       0 < (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 ∧
       0 < (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 ∧
       0 < (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) :=
    (eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦
      ⟨ricciFlowWeightsA7i_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht),
       ricciFlowWeightsA7i_pos hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)⟩
  have hA_lim := ricciFlowWeightsA7i_A_lim h1 h2 h3 h4
  have hABar_lim := ricciFlowWeightsA7i_A_lim hb1 hb2 hb3 hb4
  have hBC_lim := ricciFlowWeightsA7i_BC_lim h1 h2 h3 h4
  have hBCBar_lim := ricciFlowWeightsA7i_BC_lim hb1 hb2 hb3 hb4
  have hABar_div_A : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).1 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop (𝓝 1) := by
    have hq := hABar_lim.div hA_lim one_ne_zero; rw [div_one] at hq
    refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).and hpos |>.mono fun t ⟨ht0, hp⟩ ↦ ?_)
    simp only [Pi.div_apply]; field_simp [ht0.ne', hp.1.1.ne']
  set β : ℝ := 3 * lam4 / (lam2 * lam3); set βBar : ℝ := 3 * lamBar4 / (lamBar2 * lamBar3)
  have hβ : 0 < β := by positivity
  have hβBar : 0 < βBar := by positivity
  have hD_lim_of : ∀ {l1 l2 l3 l4 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
      (hl4 : 0 < l4),
      Tendsto (fun t ↦ (ricciFlowWeightsA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.2.2) atTop (𝓝 0) :=
    fun {l1 l2 l3 l4} hl1 hl2 hl3 hl4 ↦ by
      have h0 := (tendsto_linear_rpow_nhds_zero (α := 1) (by positivity : 0 < 3 * l4 / (l2 * l3))
        (by norm_num : -(1 / 3 : ℝ) < 0)).const_mul l4
      rw [mul_zero] at h0
      exact h0.congr'
        ((eventually_gt_atTop (-ricciFlowHorizonA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4)).mono
          fun t ht ↦ (ricciFlowWeightsA7i_cons hl1 hl2 hl3 hl4 ht).1.symm)
  have hD_lim := hD_lim_of h1 h2 h3 h4; have hDBar_lim := hD_lim_of hb1 hb2 hb3 hb4
  set L_D : ℝ := (lamBar4 / lam4) * (βBar / β) ^ (-(1 / 3 : ℝ))
  have hLD_pos : 0 < L_D := mul_pos (div_pos hb4 h4) (Real.rpow_pos_of_pos (div_pos hβBar hβ) _)
  have hDBar_div_D : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2) atTop (𝓝 L_D) := by
    have hq := (tendsto_linear_rpow_ratio (α₁ := 1) (α₂ := 1) (p := -(1 / 3 : ℝ))
      hβBar hβ).const_mul (lamBar4 / lam4)
    refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
    dsimp only
    rw [(ricciFlowWeightsA7i_cons h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)).1,
      (ricciFlowWeightsA7i_cons hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)).1]; ring
  have hDBar_iff : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2) atTop (𝓝 1) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := by
    have hcube : L_D ^ 3 = (lamBar2 * lamBar3 * lamBar4 ^ 2) / (lam2 * lam3 * lam4 ^ 2) := by
      dsimp only [L_D]
      rw [mul_pow, ← Real.rpow_natCast ((βBar / β) ^ (-(1 / 3 : ℝ))) 3,
        ← Real.rpow_mul (div_pos hβBar hβ).le, show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, inv_div]
      dsimp only [β, βBar]; field_simp [h2.ne', h3.ne', h4.ne', hb2.ne', hb3.ne', hb4.ne']
    have hLD_iff : L_D = 1 ↔ lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := by
      rw [← pow_left_inj₀ hLD_pos.le zero_le_one (by decide : 3 ≠ 0), one_pow, hcube,
        div_eq_one_iff_eq (by positivity)]
    rw [← hLD_iff]
    exact ⟨fun h1eq ↦ tendsto_nhds_unique hDBar_div_D h1eq, fun h1eq ↦ h1eq ▸ hDBar_div_D⟩
  have hBC_when_K : lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 →
      Tendsto (fun t ↦
        (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 /
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1) atTop (𝓝 1) ∧
      Tendsto (fun t ↦
        (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 /
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) atTop (𝓝 1) := by
    intro hKeq
    have hD_inv := tendsto_inv_nhds_one (hDBar_iff.mpr hKeq)
    have hB2_lim : Tendsto (fun t ↦
        ((ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 /
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1) ^ 2) atTop (𝓝 1) := by
      have hq := ((hD_inv.pow 2).mul (hBCBar_lim.div hBC_lim one_ne_zero))
      rw [one_pow, div_one, one_mul] at hq
      refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
      have ht1 := lt_of_le_of_lt (le_max_left _ _) ht
      have ht2 := lt_of_le_of_lt (le_max_right _ _) ht
      obtain ⟨_, hB, hC, hD⟩ := ricciFlowWeightsA7i_pos h1 h2 h3 h4 ht1
      obtain ⟨_, hBb, hCb, hDb⟩ := ricciFlowWeightsA7i_pos hb1 hb2 hb3 hb4 ht2
      have hBC_eq := (ricciFlowWeightsA7i_cons hb1 hb2 hb3 hb4 ht2).2.1.trans
        (hKeq.trans (ricciFlowWeightsA7i_cons h1 h2 h3 h4 ht1).2.1.symm)
      simp only [Pi.div_apply]; field_simp [hB.ne', hC.ne', hD.ne', hBb.ne', hCb.ne', hDb.ne']
      linear_combination -hBC_eq
    have hB_lim : Tendsto (fun t ↦
        (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 /
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1) atTop (𝓝 1) := by
      simpa using hB2_lim.sqrt.congr' (hpos.mono fun _ hp ↦
        Real.sqrt_sq (div_pos hp.2.2.1 hp.1.2.1).le)
    have hC_lim : Tendsto (fun t ↦
        (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 /
        (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) atTop (𝓝 1) := by
      have hq := hB_lim.mul (hBC_lim.div hBCBar_lim one_ne_zero); norm_num at hq
      refine hq.congr' (hpos.mono fun _ hp ↦ ?_)
      field_simp [hp.1.2.1.ne', hp.1.2.2.1.ne', hp.2.2.1.ne', hp.2.2.2.1.ne']
    exact ⟨hB_lim, hC_lim⟩
  have hAD_atTop : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 *
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2) atTop atTop := by
    have ht_pow : Tendsto (fun t ↦ t * (1 + β * t) ^ (-(1 / 3 : ℝ))) atTop atTop := by
      have hbase := (tendsto_linear_rpow_atTop (α := 0) one_pos
        (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + β) (-(1 / 3 : ℝ)))
      refine tendsto_atTop_mono' atTop (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ ?_) hbase
      have hrp := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith : 1 + β * t ≤ (1 + β) * t) (by norm_num : -(1 / 3 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (by linarith)] at hrp
      have hpow : t * t ^ (-(1 / 3 : ℝ)) = (0 + 1 * t) ^ (2 / 3 : ℝ) := by
        calc t * t ^ (-(1 / 3 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
          _ = t ^ (1 + -(1 / 3 : ℝ)) := by rw [← Real.rpow_add (by linarith)]
          _ = (0 + 1 * t) ^ (2 / 3 : ℝ) := by norm_num
      calc (1 + β) ^ (-(1 / 3 : ℝ)) * (0 + 1 * t) ^ (2 / 3 : ℝ)
          = (1 + β) ^ (-(1 / 3 : ℝ)) * (t * t ^ (-(1 / 3 : ℝ))) := by rw [hpow]
        _ = t * ((1 + β) ^ (-(1 / 3 : ℝ)) * t ^ (-(1 / 3 : ℝ))) := by ring
        _ ≤ t * (1 + β * t) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hrp (by linarith)
    refine ((hA_lim.const_mul (4 * lam4)).pos_mul_atTop (by positivity) ht_pow).congr'
      ((eventually_gt_atTop (max 0 (-δ))).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    dsimp only
    rw [(ricciFlowWeightsA7i_cons h1 h2 h3 h4 (lt_of_le_of_lt (le_max_right _ _) ht)).1]
    dsimp only [β]; field_simp [ht0.ne', h2.ne', h3.ne']
  have hBD_lim_of : ∀ {l1 l2 l3 l4 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
      (hl4 : 0 < l4),
      Tendsto (fun t ↦ (ricciFlowWeightsA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.1 *
        (ricciFlowWeightsA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.2.2)
        atTop (𝓝 (Real.sqrt (l2 * l3 * l4 ^ 2))) := fun {l1 l2 l3 l4} hl1 hl2 hl3 hl4 ↦ by
    have hsq : Tendsto (fun t ↦
        ((ricciFlowWeightsA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.1 *
        (ricciFlowWeightsA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.2.2) ^ 2)
        atTop (𝓝 (l2 * l3 * l4 ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := l2 * l3 * l4 ^ 2)).mul
        (ricciFlowWeightsA7i_BC_lim hl1 hl2 hl3 hl4)).congr'
        ((eventually_gt_atTop (-ricciFlowHorizonA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4)).mono
          fun t ht ↦ by
            obtain ⟨_, _, hC, _⟩ := ricciFlowWeightsA7i_pos hl1 hl2 hl3 hl4 ht
            rw [← (ricciFlowWeightsA7i_cons hl1 hl2 hl3 hl4 ht).2.1]; field_simp [hC.ne'])
    simpa using hsq.sqrt.congr'
      ((eventually_gt_atTop (-ricciFlowHorizonA7i l1 l2 l3 l4 hl1 hl2 hl3 hl4)).mono fun t ht ↦
        Real.sqrt_sq (mul_pos (ricciFlowWeightsA7i_pos hl1 hl2 hl3 hl4 ht).2.1
          (ricciFlowWeightsA7i_pos hl1 hl2 hl3 hl4 ht).2.2.2).le)
  have hBD_lim := hBD_lim_of h1 h2 h3 h4; have hBBarD_lim := hBD_lim_of hb1 hb2 hb3 hb4
  have hBBar_div_A : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop (𝓝 0) := by
    simpa using ((hBBarD_lim.div_atTop hAD_atTop).div hDBar_div_D hLD_pos.ne').congr'
      (hpos.mono fun _ hp ↦ by
        simp only [Pi.div_apply]; field_simp [hp.1.1.ne', hp.1.2.2.2.ne', hp.2.2.2.2.ne'])
  have hCBar_div_A : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop (𝓝 0) := by
    simpa using (hBBar_div_A.div hBCBar_lim one_ne_zero).congr' (hpos.mono fun _ hp ↦ by
      simp only [Pi.div_apply]; field_simp [hp.1.1.ne', hp.2.2.1.ne', hp.2.2.2.1.ne'])
  have hDBar_div_A : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop (𝓝 0) := by
    simpa using (hDBar_div_D.mul ((hD_lim.pow 2).div_atTop hAD_atTop)).congr'
      (hpos.mono fun _ hp ↦ by
        field_simp [hp.1.1.ne', hp.1.2.2.2.ne'])
  have hDBar_div_B : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1) atTop (𝓝 0) := by
    simpa using (hDBar_div_D.mul ((hD_lim.pow 2).div hBD_lim
      (Real.sqrt_pos.mpr (by positivity)).ne')).congr' (hpos.mono fun _ hp ↦ by
        simp only [Pi.div_apply]; field_simp [hp.1.2.1.ne', hp.1.2.2.2.ne'])
  have hDBar_div_C : Tendsto (fun t ↦
      (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2 /
      (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) atTop (𝓝 0) := by
    simpa using (hDBar_div_B.mul hBC_lim).congr' (hpos.mono fun _ hp ↦ by
      field_simp [hp.1.2.1.ne', hp.1.2.2.1.ne'])
  exact ⟨hABar_div_A, hDBar_iff, hBC_when_K, hD_lim, hDBar_lim,
    hBBar_div_A, hCBar_div_A, hDBar_div_A, hDBar_div_B, hDBar_div_C⟩

private lemma quasiConvergesTo_a7i_iff_tendsto
    (α β : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA7))
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4)
    (S : ℝ → ℝ)
    (hS_nn : ∀ t ∈ Ioi (-ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4), 0 ≤ S t)
    (hS : ∀ t,
      let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t
      let wBar := ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t
      ∀ hb : IsInnerProductForm (diagBasisBilin α ![w.1, w.2.1, w.2.2.1, w.2.2.2]),
      lieBilinDiffNormSq (diagBasisBilin β ![wBar.1, wBar.2.1, wBar.2.2.1, wBar.2.2.2])
        (diagBasisBilin α ![w.1, w.2.1, w.2.2.1, w.2.2.2]) hb = S t) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA7i β lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA7i α lam1 lam2 lam3 lam4 h1 h2 h3 h4) ↔
      Tendsto S atTop (𝓝 0) := by
  let δ := ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let δBar := ricciFlowHorizonA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let wBar := ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  let d := min δ δBar
  have hd : 0 < d := lt_min (ricciFlowHorizonA7i_pos h1 h2 h3 h4)
    (ricciFlowHorizonA7i_pos hb1 hb2 hb3 hb4)
  have hsub1 : Ioi (-d) ⊆ Ioi (-δ) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsub2 : Ioi (-d) ⊆ Ioi (-δBar) := Ioi_subset_Ioi (neg_le_neg (min_le_right _ _))
  have hp1 : ∀ t ∈ Ioi (-d), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧
      0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    fun t ht ↦ ricciFlowWeightsA7i_pos h1 h2 h3 h4 (hsub1 ht)
  have hp2 : ∀ t ∈ Ioi (-d), 0 < (wBar t).1 ∧ 0 < (wBar t).2.1 ∧
      0 < (wBar t).2.2.1 ∧ 0 < (wBar t).2.2.2 :=
    fun t ht ↦ ricciFlowWeightsA7i_pos hb1 hb2 hb3 hb4 (hsub2 ht)
  have hc1 : ∀ᶠ t in atTop,
      ricciFlowMetricA7i β lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t =
      diagLieMetricFamilyOnFour β hd hp2 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA7i_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub2 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  have hc2 : ∀ᶠ t in atTop,
      ricciFlowMetricA7i α lam1 lam2 lam3 lam4 h1 h2 h3 h4 t =
      diagLieMetricFamilyOnFour α hd hp1 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA7i_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub1 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  rw [quasiConvergesTo_congr_atTop hc1 hc2, diagLieMetricFamilyOnFour_def,
    diagLieMetricFamilyOnFour_def]
  exact quasiConvergesTo_lieMetricFamilyOn_iff hd _ _ _ _ S
    (fun t ht ↦ hS_nn t (hsub1 ht)) (fun t _ ↦ hS t _)

/-- Frame transformation matrix `Λ` for Class A7i (Section 8.2). -/
def matLambdaA7i (a1 a3 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -a3, a1, a6; 0, 1, 0, a3; 0, 0, 1, a1; 0, 0, 0, 1]

/-- Definitional unfolding of `matLambdaA7i`. -/
theorem matLambdaA7i_def (a1 a3 a6 : ℝ) :
    matLambdaA7i a1 a3 a6 =
      !![1, -a3, a1, a6; 0, 1, 0, a3; 0, 0, 1, a1; 0, 0, 0, 1] := by rfl

/-- `matLambdaA7i a1 a3 a6` has determinant `1`. -/
@[simp] theorem det_matLambdaA7i (a1 a3 a6 : ℝ) : (matLambdaA7i a1 a3 a6).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [matLambdaA7i])]
  simp [Fin.prod_univ_four, matLambdaA7i]

/-- `matLambdaA7i a1 a3 a6` has unit determinant. -/
theorem isUnit_det_matLambdaA7i (a1 a3 a6 : ℝ) : IsUnit (matLambdaA7i a1 a3 a6).det := by
  rw [det_matLambdaA7i]; exact isUnit_one

/-- Relative transition matrix `A = Λ Λ'⁻¹` for Class A7i (Section 8.2). -/
def matA7iTransition (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a, b, c; 0, 1, 0, -a; 0, 0, 1, b; 0, 0, 0, 1]

/-- Definitional unfolding of `matA7iTransition`. -/
theorem matA7iTransition_def (a b c : ℝ) :
    matA7iTransition a b c = !![1, a, b, c; 0, 1, 0, -a; 0, 0, 1, b; 0, 0, 0, 1] := by rfl

/-- Exact formula `Λ * Λ'⁻¹ = matA7iTransition a b c` for Class A7i (Section 8.2). -/
theorem matLambdaA7i_mul_inv_eq (a1 a3 a6 a1' a3' a6' : ℝ) :
    matLambdaA7i a1 a3 a6 * (matLambdaA7i a1' a3' a6')⁻¹ =
      matA7iTransition (-a3 + a3') (a1 - a1')
        (a6 - a6' + a3 * a3' - a1 * a1' - a3' ^ 2 + a1' ^ 2) := by
  have hmul : matLambdaA7i a1 a3 a6 =
      matA7iTransition (-a3 + a3') (a1 - a1')
        (a6 - a6' + a3 * a3' - a1 * a1' - a3' ^ 2 + a1' ^ 2) * matLambdaA7i a1' a3' a6' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matLambdaA7i, matA7iTransition, Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_matLambdaA7i a1' a3' a6'),
    Matrix.mul_one]

/-- Every `matLambdaA7i a1 a3 a6` preserves the `GroupA7` structure constants `a7StructConst`. -/
theorem frameTransform_matLambdaA7i_bracket (a1 a3 a6 : ℝ) (i j : Fin 4) :
    let α := frameTransform basisA7 (matLambdaA7i a1 a3 a6) (isUnit_det_matLambdaA7i a1 a3 a6)
    ⁅α i, α j⁆ = ∑ k : Fin 4, a7StructConst i j k • α k := by
  intro α
  have h1 : ∀ p q : Fin 4,
      ⁅∑ r, matLambdaA7i a1 a3 a6 p r • basisA7 r, ∑ s, matLambdaA7i a1 a3 a6 q s • basisA7 s⁆ =
        ∑ k, a7StructConstLocal p q k • (∑ r, matLambdaA7i a1 a3 a6 k r • basisA7 r) := by
    intro p q; fin_cases p <;> fin_cases q <;>
      simp [matLambdaA7i, Fin.sum_univ_four, a7StructConstLocal,
        add_lie, lie_add, smul_lie, lie_smul]
  dsimp only [α]
  rw [frameTransform_lie_bracket basisA7 a7StructConstLocal bracket_basisA7_eq_sum_local
    (matLambdaA7i a1 a3 a6) (isUnit_det_matLambdaA7i a1 a3 a6) h1 i j]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [a7StructConst_eq_local]

/-- Exact 10-term Frobenius norm expansion `|ḡ - g|²_g` across two Class A7i frames
(Section 8.2). -/
theorem lieBilinDiffNormSq_a7i_twoFrames
    (a1 a3 a6 a1' a3' a6' A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagBasisBilin
      (frameTransform basisA7 (matLambdaA7i a1 a3 a6) (isUnit_det_matLambdaA7i a1 a3 a6))
      ![A, B, C, D])) :
    let α := frameTransform basisA7 (matLambdaA7i a1 a3 a6) (isUnit_det_matLambdaA7i a1 a3 a6)
    let β :=
      frameTransform basisA7 (matLambdaA7i a1' a3' a6') (isUnit_det_matLambdaA7i a1' a3' a6')
    let a := -a3 + a3'; let b := a1 - a1'
    let c := a6 - a6' + a3 * a3' - a1 * a1' - a3' ^ 2 + a1' ^ 2
    lieBilinDiffNormSq (diagBasisBilin β ![ABar, BBar, CBar, DBar])
        (diagBasisBilin α ![A, B, C, D]) hb =
      ((A - ABar - a ^ 2 * BBar - b ^ 2 * CBar - c ^ 2 * DBar) / A) ^ 2 +
      ((B - BBar - a ^ 2 * DBar) / B) ^ 2 +
      ((C - CBar - b ^ 2 * DBar) / C) ^ 2 +
      ((D - DBar) / D) ^ 2 +
      2 * (a * BBar - a * c * DBar) ^ 2 / (A * B) +
      2 * (b * CBar + b * c * DBar) ^ 2 / (A * C) +
      2 * (c * DBar) ^ 2 / (A * D) +
      2 * (a * b * DBar) ^ 2 / (B * C) +
      2 * (a * DBar) ^ 2 / (B * D) +
      2 * (b * DBar) ^ 2 / (C * D) := by
  intro α β a b c
  have hrel : ∀ i, α i = ∑ k, matA7iTransition a b c i k • β k := by
    have hff := (frameTransform_frameTransform basisA7 (matLambdaA7i a1 a3 a6)
      (matLambdaA7i a1' a3' a6') (isUnit_det_matLambdaA7i a1 a3 a6)
      (isUnit_det_matLambdaA7i a1' a3' a6')).2
    rw [matLambdaA7i_mul_inv_eq] at hff; exact hff
  clear_value a b c
  rw [lieBilinDiffNormSq_frameTransform_four α β (matA7iTransition a b c) hrel
    A B C D ABar BBar CBar DBar hb, sum_four_four_eq]
  simp only [matrix_mul_diag_mul_transpose_four]; simp [matA7iTransition]; ring

/-- **Theorem 8.1** (`[g]` for Class A7i across arbitrary diagonalizing frames): for any
`(a1, a3, a6), (a1', a3', a6') ∈ ℝ³`, `gBar ∈ [g]` if and only if
`lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2` (a 3-parameter family). -/
theorem theorem_8_1_twoFrames_iff
    (a1 a3 a6 a1' a3' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    let α := frameTransform basisA7 (matLambdaA7i a1 a3 a6) (isUnit_det_matLambdaA7i a1 a3 a6)
    let β :=
      frameTransform basisA7 (matLambdaA7i a1' a3' a6') (isUnit_det_matLambdaA7i a1' a3' a6')
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA7i β lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA7i α lam1 lam2 lam3 lam4 h1 h2 h3 h4) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := by
  intro α β
  let δ := ricciFlowHorizonA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let w := ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let wBar := ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  obtain ⟨hABar_A, hD_iff, hBC_K, _, _, hBBar_A, hCBar_A, hDBar_A, hDBar_B, hDBar_C⟩ :=
    a7i_asymptotics_iff h1 h2 h3 h4 hb1 hb2 hb3 hb4
  let a := -a3 + a3'; let b := a1 - a1'
  let c := a6 - a6' + a3 * a3' - a1 * a1' - a3' ^ 2 + a1' ^ 2
  rw [quasiConvergesTo_a7i_iff_tendsto α β h1 h2 h3 h4 hb1 hb2 hb3 hb4
    (fun t ↦
      (((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
          c ^ 2 * (wBar t).2.2.2) / (w t).1) ^ 2 +
        (((w t).2.1 - (wBar t).2.1 - a ^ 2 * (wBar t).2.2.2) / (w t).2.1) ^ 2 +
        (((w t).2.2.1 - (wBar t).2.2.1 - b ^ 2 * (wBar t).2.2.2) / (w t).2.2.1) ^ 2 +
        (((w t).2.2.2 - (wBar t).2.2.2) / (w t).2.2.2) ^ 2 +
        2 * (a * (wBar t).2.1 - a * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.1) +
        2 * (b * (wBar t).2.2.1 + b * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.1) +
        2 * (c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.2) +
        2 * (a * b * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.1) +
        2 * (a * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.2) +
        2 * (b * (wBar t).2.2.2) ^ 2 / ((w t).2.2.1 * (w t).2.2.2))
    (fun t ht ↦ by obtain ⟨hA, hB, hC, hD⟩ := ricciFlowWeightsA7i_pos h1 h2 h3 h4 ht; positivity)
    (fun t hb ↦ lieBilinDiffNormSq_a7i_twoFrames a1 a3 a6 a1' a3' a6'
      (w t).1 (w t).2.1 (w t).2.2.1 (w t).2.2.2
      (wBar t).1 (wBar t).2.1 (wBar t).2.2.1 (wBar t).2.2.2 hb)]
  have hpos : ∀ᶠ t in atTop, 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    (eventually_gt_atTop (-δ)).mono fun _ ht ↦ ricciFlowWeightsA7i_pos h1 h2 h3 h4 ht
  have hA_ne : ∀ᶠ t in atTop, (w t).1 ≠ 0 := hpos.mono fun _ h ↦ h.1.ne'
  have hB_ne : ∀ᶠ t in atTop, (w t).2.1 ≠ 0 := hpos.mono fun _ h ↦ h.2.1.ne'
  have hC_ne : ∀ᶠ t in atTop, (w t).2.2.1 ≠ 0 := hpos.mono fun _ h ↦ h.2.2.1.ne'
  have hD_ne : ∀ᶠ t in atTop, (w t).2.2.2 ≠ 0 := hpos.mono fun _ h ↦ h.2.2.2.ne'
  refine ⟨fun hsum ↦ ?_, fun hKeq ↦ ?_⟩
  · have hD_sq : Tendsto (fun t ↦ (((w t).2.2.2 - (wBar t).2.2.2) / (w t).2.2.2) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hpos.mono fun t ⟨_, hB, hC, hD⟩ ↦ ?_) hsum
      have : 0 ≤ (((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
            c ^ 2 * (wBar t).2.2.2) / (w t).1) ^ 2 +
          (((w t).2.1 - (wBar t).2.1 - a ^ 2 * (wBar t).2.2.2) / (w t).2.1) ^ 2 +
          (((w t).2.2.1 - (wBar t).2.2.1 - b ^ 2 * (wBar t).2.2.2) / (w t).2.2.1) ^ 2 := by
        positivity
      have : 0 ≤ 2 * (a * (wBar t).2.1 - a * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.1) +
          2 * (b * (wBar t).2.2.1 + b * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.1) +
          2 * (c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.2) +
          2 * (a * b * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.1) +
          2 * (a * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.2) +
          2 * (b * (wBar t).2.2.2) ^ 2 / ((w t).2.2.1 * (w t).2.2.2) := by
        have := hpos; positivity
      linarith
    exact hD_iff.mp (tendsto_div_eq_one_of_sq_rel_zero (hpos.mono fun _ h ↦ h.2.2.2) hD_sq)
  · dsimp only [w, wBar] at hpos hA_ne hB_ne hC_ne hD_ne ⊢
    obtain ⟨hB_lim, hC_lim⟩ := hBC_K hKeq
    have hD_lim_rat := hD_iff.mpr hKeq
    have ht1 : Tendsto (fun t ↦
        (((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 -
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).1 -
          a ^ 2 * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 -
          b ^ 2 * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 -
          c ^ 2 * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) ^ 2) atTop (𝓝 0) := by
      have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hABar_A).sub
        (hBBar_A.const_mul (a ^ 2))).sub ((hCBar_A.const_mul (b ^ 2)).add
        (hDBar_A.const_mul (c ^ 2)))
      norm_num at hlim
      exact tendsto_sq_zero_of_tendsto_zero (hlim.congr' (hA_ne.mono fun t h ↦ by
        field_simp [h]; ring))
    have ht2 : Tendsto (fun t ↦
        (((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 -
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 -
          a ^ 2 * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1) ^ 2) atTop (𝓝 0) := by
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hB_lim).sub
        (hDBar_B.const_mul (a ^ 2))
      norm_num at hlim
      exact tendsto_sq_zero_of_tendsto_zero (hlim.congr' (hB_ne.mono fun t h ↦ by field_simp [h]))
    have ht3 : Tendsto (fun t ↦
        (((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 -
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 -
          b ^ 2 * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) ^ 2) atTop (𝓝 0) := by
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hC_lim).sub
        (hDBar_C.const_mul (b ^ 2))
      norm_num at hlim
      exact tendsto_sq_zero_of_tendsto_zero (hlim.congr' (hC_ne.mono fun t h ↦ by field_simp [h]))
    have ht4 := tendsto_sq_rel_zero_of_div_eq_one (hpos.mono fun _ h ↦ h.2.2.2) hD_lim_rat
    have ht5 : Tendsto (fun t ↦ 2 * (a *
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 -
          a * c * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) ^
          2 / ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun t ↦ (a *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 - a * c *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
            (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1)
          atTop (𝓝 (a * 1 - a * c * 0)) := by
        simpa [sub_div, mul_div_assoc] using (hB_lim.const_mul a).sub (hDBar_B.const_mul (a * c))
      have h2' : Tendsto (fun t ↦ (a *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.1 - a * c *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
            (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop (𝓝 0) := by
        simpa [sub_div, mul_div_assoc] using (hBBar_A.const_mul a).sub (hDBar_A.const_mul (a * c))
      exact (tendsto_offdiag_term hB_ne hA_ne h1' h2').congr'
        (Eventually.of_forall fun _ ↦ by ring)
    have ht6 : Tendsto (fun t ↦ 2 * (b *
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 +
          b * c * (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) ^
          2 / ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun t ↦ (b *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 + b * c *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
            (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1)
          atTop (𝓝 (b * 1 + b * c * 0)) := by
        simpa [add_div, mul_div_assoc] using (hC_lim.const_mul b).add (hDBar_C.const_mul (b * c))
      have h2' : Tendsto (fun t ↦ (b *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.1 + b * c *
            (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) /
            (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop (𝓝 0) := by
        simpa [add_div, mul_div_assoc] using (hCBar_A.const_mul b).add (hDBar_A.const_mul (b * c))
      exact (tendsto_offdiag_term hC_ne hA_ne h1' h2').congr'
        (Eventually.of_forall fun _ ↦ by ring)
    have ht7 : Tendsto (fun t ↦ 2 * (c *
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) ^ 2 /
          ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2)) atTop (𝓝 0) := by
      simpa using ((tendsto_offdiag_term hD_ne hA_ne hD_lim_rat hDBar_A).const_mul
        (c ^ 2)).congr' (Eventually.of_forall fun _ ↦ by ring)
    have ht8 : Tendsto (fun t ↦ 2 * (a * b *
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) ^ 2 /
          ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1)) atTop (𝓝 0) := by
      simpa using ((tendsto_offdiag_term hB_ne hC_ne hDBar_B hDBar_C).const_mul
        ((a * b) ^ 2)).congr' (Eventually.of_forall fun _ ↦ by ring)
    have ht9 : Tendsto (fun t ↦ 2 * (a *
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) ^ 2 /
          ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2)) atTop (𝓝 0) := by
      simpa using ((tendsto_offdiag_term hD_ne hB_ne hD_lim_rat hDBar_B).const_mul
        (a ^ 2)).congr' (Eventually.of_forall fun _ ↦ by ring)
    have ht10 : Tendsto (fun t ↦ 2 * (b *
          (ricciFlowWeightsA7i lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t).2.2.2) ^ 2 /
          ((ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 *
          (ricciFlowWeightsA7i lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.2)) atTop (𝓝 0) := by
      simpa using ((tendsto_offdiag_term hD_ne hC_ne hD_lim_rat hDBar_C).const_mul
        (b ^ 2)).congr' (Eventually.of_forall fun _ ↦ by ring)
    simpa using (((((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add
      ht9).add ht10)

/-- **Lemma 8.1** (`[g]_α` for Class A7i): in a common diagonalizing frame `basisA7`, a Class A7i
Ricci flow solution `gBar` quasi-converges to `g` if and only if
`lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2` (a 3-parameter family). -/
theorem lemma_8_1_sameFrame_iff {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA7i basisA7 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA7i basisA7 lam1 lam2 lam3 lam4 h1 h2 h3 h4) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := by
  have h0 : matLambdaA7i 0 0 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matLambdaA7i]
  have htr : frameTransform basisA7 (matLambdaA7i 0 0 0) (isUnit_det_matLambdaA7i 0 0 0) =
      basisA7 := by simp only [h0, frameTransform_one]
  simpa only [htr] using theorem_8_1_twoFrames_iff 0 0 0 0 0 0 h1 h2 h3 h4 hb1 hb2 hb3 hb4

end ClassA7i

end Papers.arxiv_1501_00793

end
