module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Avila and Vincent Delecroix,
"Some monoids of Pisot matrices", arXiv:1506.03692 (v1), https://arxiv.org/abs/1506.03692v1.
Original paper copyright (c) 2015 Artur Avila and Vincent Delecroix, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1506_03692.Defs

/-!
# Projective Domain, Cylinder Partition, and Continued Fraction Map for the 3×3 Brun Algorithm

Formalization of the projective geometry and continued-fraction partition for the `3 × 3` Brun
matrices from Section 2 of `arXiv:1506.03692v1` (*Some monoids of Pisot matrices* by Artur Avila
and Vincent Delecroix):
1. **Brun Rays, Barycentric Isomorphism, and Transition Matrices**: `brunRay`,
   `brunBarycentric`, `brunBarycentricEquiv`, `brunBaryMat`, and `brunBaryProd`.
2. **Brun Adapted Domain and Strict-Inequality Locus**: `brunDomain`, `brunStrictSet`,
   `interior_brunDomain_eq`, `isAdapted_brunDomain`, `not_isClosed_brunStrictSet`, and
   `mk_e0_mem_closure_interior_brunStrictSet_diff`.
3. **Cylinder Partition and Continued Fraction Map `f_{Br}`**: exact cylinder inequalities,
   `pairwise_disjoint_image_interior_brunDomain`, `brunDomain_eq_iUnion_image`, `brunCFVec`,
   `glIntAct_inv_brunGL_eq_mk_brunCFVec`, and `mk_brunCFVec_mem_brunDomain`.

## Main declarations

* `brunRay`, `sum_smul_brunRay`, `sum_smul_brunRay_pos`, `brunBarycentric`,
  `sum_brunBarycentric_smul_ray`, `brunBarycentric_sum_smul_ray`, `brunBarycentricEquiv`,
  `brunBaryMat`, `brunBaryProd`, `brunBarycentric_mulVec_brunProd`.
* `brunDomain`, `mk_mem_brunDomain_iff`, `mk_mem_brunDomain_iff_barycentric`,
  `mk_mem_interior_brunDomain_iff`, `interior_brunDomain_eq`, `isAdapted_brunDomain`,
  `brunStrictSet`, `not_isClosed_brunStrictSet`, `mk_e0_mem_closure_interior_brunStrictSet_diff`.
* `pairwise_disjoint_image_interior_brunDomain`, `brunDomain_eq_iUnion_image`, `brunCFVec`,
  `brunCFVec_perm`, `antitone_brunCFVec`, `glIntAct_inv_brunGL_eq_mk_brunCFVec`,
  `mk_brunCFVec_mem_brunDomain`.

## Source correspondence

- `pisot_families.tex` (`arXiv:1506.03692v1`):
  Section 2 (lines 179–235): Brun domain `D_{Br}`, adaptedness, disjoint open cylinder images,
  exact domain partition, and projective continued-fraction map `f_{Br}`.

## Formalization notes

- Section 2 (line 180): `D_{Br} = \{(x, y, z) \in \PP(\RR_+^3) : x > y > z\}` uses strict
  inequalities and is not closed (`[1 : 0 : 0]` lies in `closure (interior brunStrictSet)`
  outside `brunStrictSet`). Defining `brunDomain` with weak inequalities `0 ≤ z ≤ y ≤ x` (`0 < x`)
  yields `brunDomain = closure (interior brunDomain)` with `interior brunDomain = brunStrictSet`.
-/

public section

namespace Papers.arxiv_1506_03692

open Function Matrix Projectivization Set Topology
open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Brun rays, barycentric coordinates, and transition matrices -/


section RaysAndBarycentric

private lemma map_intCast_one :
    (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul (M N : Matrix (Fin 3) (Fin 3) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

/-- The three extreme ray generators of the Brun domain: `(1, 0, 0)`, `(1, 1, 0)`, and
`(1, 1, 1)`. -/
def brunRay : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![1, 1, 0], ![1, 1, 1] ]
theorem brunRay_def : brunRay = ![ ![1, 0, 0], ![1, 1, 0], ![1, 1, 1] ] := by rfl
@[simp, grind =] theorem brunRay_zero : brunRay 0 = ![1, 0, 0] := by rfl
@[simp, grind =] theorem brunRay_one : brunRay 1 = ![1, 1, 0] := by rfl
@[simp, grind =] theorem brunRay_two : brunRay 2 = ![1, 1, 1] := by rfl
theorem brunRay_nonneg (i j : Fin 3) : 0 ≤ brunRay i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit coordinate formula for `∑ i : Fin 3, μ i • brunRay i`. -/
theorem sum_smul_brunRay (μ : Fin 3 → ℝ) :
    ∑ i : Fin 3, μ i • brunRay i = ![μ 0 + μ 1 + μ 2, μ 1 + μ 2, μ 2] := by
  rw [Fin.sum_univ_three]; ext j; fin_cases j <;> simp

private lemma ray_combo_pos_brun {μ : Fin 3 → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i)
    (hμ_pos : ∃ i, 0 < μ i) : 0 < (∑ i : Fin 3, μ i • brunRay i) 0 := by
  rw [sum_smul_brunRay]; obtain ⟨i, hi⟩ := hμ_pos
  fin_cases i <;> simp at hi ⊢ <;> linarith [hμ_nn 0, hμ_nn 1, hμ_nn 2]

/-- Every coordinate of `∑ i : Fin 3, μ i • brunRay i` is strictly positive when `0 < μ i` for all
`i : Fin 3`. -/
theorem sum_smul_brunRay_pos {μ : Fin 3 → ℝ} (hμ : ∀ i, 0 < μ i) (j : Fin 3) :
    0 < (∑ i : Fin 3, μ i • brunRay i) j := by
  rw [sum_smul_brunRay]; fin_cases j <;> simp <;> linarith [hμ 0, hμ 1, hμ 2]

/-- Barycentric coordinates `(x - y, y - z, z)` of `v = (x, y, z)` with respect to `brunRay`. -/
def brunBarycentric (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0 - v 1, v 1 - v 2, v 2]
theorem brunBarycentric_def (v : Fin 3 → ℝ) :
    brunBarycentric v = ![v 0 - v 1, v 1 - v 2, v 2] := by rfl
@[simp, grind =] theorem brunBarycentric_zero (v : Fin 3 → ℝ) :
    brunBarycentric v 0 = v 0 - v 1 := by rfl
@[simp, grind =] theorem brunBarycentric_one (v : Fin 3 → ℝ) :
    brunBarycentric v 1 = v 1 - v 2 := by rfl
@[simp, grind =] theorem brunBarycentric_two (v : Fin 3 → ℝ) :
    brunBarycentric v 2 = v 2 := by rfl

/-- Sum of `brunBarycentric v` equals `v 0`. -/
@[simp] theorem sum_brunBarycentric (v : Fin 3 → ℝ) : ∑ i : Fin 3, brunBarycentric v i = v 0 := by
  rw [Fin.sum_univ_three]; simp

/-- Reconstruction `∑ i : Fin 3, brunBarycentric v i • brunRay i = v`. -/
@[simp] theorem sum_brunBarycentric_smul_ray (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, brunBarycentric v i • brunRay i = v := by
  rw [sum_smul_brunRay]; ext j; fin_cases j <;> simp

/-- Recovery `brunBarycentric (∑ i : Fin 3, μ i • brunRay i) = μ`. -/
@[simp] theorem brunBarycentric_sum_smul_ray (μ : Fin 3 → ℝ) :
    brunBarycentric (∑ i : Fin 3, μ i • brunRay i) = μ := by
  rw [sum_smul_brunRay]; ext j; fin_cases j <;> simp

/-- Linear isomorphism `(Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)` mapping `v` to `brunBarycentric v`. -/
def brunBarycentricEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := brunBarycentric
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp <;> ring
  invFun μ := ∑ i : Fin 3, μ i • brunRay i
  left_inv := sum_brunBarycentric_smul_ray
  right_inv := brunBarycentric_sum_smul_ray

@[simp] theorem brunBarycentricEquiv_apply (v : Fin 3 → ℝ) :
    brunBarycentricEquiv v = brunBarycentric v := by rfl
@[simp] theorem brunBarycentricEquiv_symm_apply (μ : Fin 3 → ℝ) :
    brunBarycentricEquiv.symm μ = ∑ i : Fin 3, μ i • brunRay i := by rfl

private noncomputable def brunBarycentricContinuousEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  brunBarycentricEquiv.toContinuousLinearEquiv

/-- The three `3 × 3` Brun transition matrices in barycentric `brunRay` coordinates. -/
def brunBaryMat : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![Matrix.of ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]],
    Matrix.of ![![0, 1, 1], ![1, 1, 0], ![0, 0, 1]],
    Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 1]]]
theorem brunBaryMat_def :
    brunBaryMat =
      ![Matrix.of ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]],
        Matrix.of ![![0, 1, 1], ![1, 1, 0], ![0, 0, 1]],
        Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 1]]] := by rfl
@[simp, grind =] theorem brunBaryMat_zero :
    brunBaryMat 0 = Matrix.of ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]] := by rfl
@[simp, grind =] theorem brunBaryMat_one :
    brunBaryMat 1 = Matrix.of ![![0, 1, 1], ![1, 1, 0], ![0, 0, 1]] := by rfl
@[simp, grind =] theorem brunBaryMat_two :
    brunBaryMat 2 = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 1]] := by rfl
theorem brunBaryMat_nonneg (i a b : Fin 3) : 0 ≤ brunBaryMat i a b := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> decide

/-- Conjugation identity:
`brunBarycentric (brunMatrix i *ᵥ v) = brunBaryMat i *ᵥ brunBarycentric v`. -/
theorem brunBarycentric_mulVec_brunMatrix (i : Fin 3) (v : Fin 3 → ℝ) :
    brunBarycentric (((brunMatrix i).map (Int.cast : ℤ → ℝ)) *ᵥ v) =
      ((brunBaryMat i).map (Int.cast : ℤ → ℝ)) *ᵥ brunBarycentric v := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Product of `3 × 3` barycentric Brun matrices along a finite word `w : List (Fin 3)`. -/
def brunBaryProd (w : List (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ := (w.map brunBaryMat).prod
theorem brunBaryProd_def (w : List (Fin 3)) :
    brunBaryProd w = (w.map brunBaryMat).prod := by rfl
@[simp, grind =] theorem brunBaryProd_nil : brunBaryProd [] = 1 := by rfl
@[simp, grind =] theorem brunBaryProd_cons (i : Fin 3) (w : List (Fin 3)) :
    brunBaryProd (i :: w) = brunBaryMat i * brunBaryProd w := by rfl
@[simp] theorem brunBaryProd_append (w₁ w₂ : List (Fin 3)) :
    brunBaryProd (w₁ ++ w₂) = brunBaryProd w₁ * brunBaryProd w₂ := by
  induction w₁ with
  | nil => simp
  | cons i w ih => simp [ih, mul_assoc]
theorem brunBaryProd_nonneg (w : List (Fin 3)) (a b : Fin 3) : 0 ≤ brunBaryProd w a b := by
  induction w generalizing a b with
  | nil => rw [brunBaryProd_nil, Matrix.one_apply]; split_ifs <;> decide
  | cons i w ih =>
    rw [brunBaryProd_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (brunBaryMat_nonneg i a c) (ih c b)

/-- Word-level conjugation:
`brunBarycentric (brunProd w *ᵥ v) = brunBaryProd w *ᵥ brunBarycentric v`. -/
theorem brunBarycentric_mulVec_brunProd (w : List (Fin 3)) (v : Fin 3 → ℝ) :
    brunBarycentric (((brunProd w).map (Int.cast : ℤ → ℝ)) *ᵥ v) =
      ((brunBaryProd w).map (Int.cast : ℤ → ℝ)) *ᵥ brunBarycentric v := by
  induction w generalizing v with
  | nil => rw [brunProd_nil, brunBaryProd_nil, map_intCast_one, one_mulVec, one_mulVec]
  | cons i w' ih =>
    rw [brunProd_cons, brunBaryProd_cons, map_intCast_mul, map_intCast_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, brunBarycentric_mulVec_brunMatrix, ih]

end RaysAndBarycentric


/-! ### 2. Brun adapted domain, interior, and strict-inequality locus -/


section BrunDomain

/-- The Brun projective adapted domain `D_{Br} ⊆ ℙ ℝ (Fin 3 → ℝ)`, consisting of classes `[v]`
admitting a representative `(v 0, v 1, v 2)` with `0 ≤ v 2 ≤ v 1 ≤ v 0` and `0 < v 0`. -/
def brunDomain : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧
    0 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 ≤ v 0 ∧ 0 < v 0}
theorem brunDomain_def :
    brunDomain = {p | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧
      0 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 ≤ v 0 ∧ 0 < v 0} := by rfl
@[simp, grind =] theorem mem_brunDomain_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ brunDomain ↔ ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧
      0 ≤ v 2 ∧ v 2 ≤ v 1 ∧ v 1 ≤ v 0 ∧ 0 < v 0 := by rfl

/-- Coordinate characterization of `brunDomain` at `Projectivization.mk ℝ v hv`. -/
theorem mk_mem_brunDomain_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ brunDomain ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 ≤ (c • v) 2 ∧ (c • v) 2 ≤ (c • v) 1 ∧
        (c • v) 1 ≤ (c • v) 0 ∧ 0 < (c • v) 0 := by
  rw [mem_brunDomain_iff]; constructor
  · rintro ⟨w, hw, hmk, hw2, hw21, hw10, hw0⟩
    rw [eq_comm, mk_eq_mk_iff'] at hmk; obtain ⟨c, hc_eq⟩ := hmk
    refine ⟨c, fun hc0 ↦ hw (by simp [← hc_eq, hc0]), ?_⟩
    rw [hc_eq]; exact ⟨hw2, hw21, hw10, hw0⟩
  · rintro ⟨c, hc, h2, h21, h10, h0⟩
    exact ⟨c • v, smul_ne_zero hc hv,
      (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c⁻¹, by simp [smul_smul, hc]⟩, h2, h21, h10, h0⟩

/-- Barycentric membership criterion for `brunDomain`. -/
theorem mk_mem_brunDomain_iff_barycentric {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ brunDomain ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ μ : Fin 3 → ℝ, (∀ i, 0 ≤ μ i) ∧ (∃ i, 0 < μ i) ∧
        c • v = ∑ i, μ i • brunRay i := by
  rw [mk_mem_brunDomain_iff hv]; constructor
  · rintro ⟨c, hc, h2, h21, h10, h0⟩
    have hb : ∀ i, 0 ≤ brunBarycentric (c • v) i := fun i ↦ by
      fin_cases i <;> simp at h2 h21 h10 ⊢ <;> linarith
    refine ⟨c, hc, brunBarycentric (c • v), hb, ?_,
      (sum_brunBarycentric_smul_ray (c • v)).symm⟩
    by_contra hall; push Not at hall
    have hsum : ∑ i, brunBarycentric (c • v) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hb i)
    rw [sum_brunBarycentric] at hsum; linarith
  · rintro ⟨c, hc, μ, hμ_nn, hμ_pos, hcv⟩
    refine ⟨c, hc, ?_⟩
    have h0 := ray_combo_pos_brun hμ_nn hμ_pos
    rw [sum_smul_brunRay] at h0; rw [hcv, sum_smul_brunRay]
    exact ⟨by simpa using hμ_nn 2,
      by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith [hμ_nn 1],
      by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hμ_nn 0], h0⟩

/-- The strict-inequality Brun locus `{[x : y : z] ∈ ℙ(ℝ³) | 0 < z < y < x}`. -/
def brunStrictSet : Set (ℙ ℝ (Fin 3 → ℝ)) :=
  {p | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧
    0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0}
theorem brunStrictSet_def :
    brunStrictSet = {p | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧
      0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0} := by rfl
@[simp, grind =] theorem mem_brunStrictSet_iff {p : ℙ ℝ (Fin 3 → ℝ)} :
    p ∈ brunStrictSet ↔ ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧
      0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 := by rfl

private noncomputable def brunNonzeroHomeomorph :
    {v : Fin 3 → ℝ // v ≠ 0} ≃ₜ {μ : Fin 3 → ℝ // μ ≠ 0} where
  toFun v := ⟨brunBarycentricEquiv v.1,
    (map_ne_zero_iff _ brunBarycentricEquiv.injective).mpr v.2⟩
  invFun μ := ⟨brunBarycentricEquiv.symm μ.1,
    (map_ne_zero_iff _ brunBarycentricEquiv.symm.injective).mpr μ.2⟩
  left_inv v := Subtype.ext (brunBarycentricEquiv.left_inv v.1)
  right_inv μ := Subtype.ext (brunBarycentricEquiv.right_inv μ.1)
  continuous_toFun :=
    (brunBarycentricContinuousEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (brunBarycentricContinuousEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

private def orthantUnion3 : Set {μ : Fin 3 → ℝ // μ ≠ 0} :=
  {μ | (∀ i, 0 ≤ μ.1 i) ∨ (∀ i, μ.1 i ≤ 0)}
private def openOrthantUnion3 : Set {μ : Fin 3 → ℝ // μ ≠ 0} :=
  {μ | (∀ i, 0 < μ.1 i) ∨ (∀ i, μ.1 i < 0)}

private lemma isOpen_openOrthantUnion3 : IsOpen openOrthantUnion3 := by
  have h1 : IsOpen {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, 0 < μ.1 i} := by
    rw [show {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, 0 < μ.1 i} = ⋂ i, {μ | 0 < μ.1 i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have h2 : IsOpen {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, μ.1 i < 0} := by
    rw [show {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, μ.1 i < 0} = ⋂ i, {μ | μ.1 i < 0} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact h1.union h2

private lemma isClosed_orthantUnion3 : IsClosed orthantUnion3 := by
  have h1 : IsClosed {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, 0 ≤ μ.1 i} := by
    rw [show {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, 0 ≤ μ.1 i} = ⋂ i, {μ | 0 ≤ μ.1 i} by ext; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have h2 : IsClosed {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, μ.1 i ≤ 0} := by
    rw [show {μ : {μ : Fin 3 → ℝ // μ ≠ 0} | ∀ i, μ.1 i ≤ 0} = ⋂ i, {μ | μ.1 i ≤ 0} by ext; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact h1.union h2

private lemma interior_orthantUnion3_eq : interior orthantUnion3 = openOrthantUnion3 := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (interior_maximal
    (fun _ h ↦ h.elim (fun p ↦ Or.inl fun i ↦ (p i).le) (fun n ↦ Or.inr fun i ↦ (n i).le))
    isOpen_openOrthantUnion3)
  have hmem : μ ∈ orthantUnion3 := interior_subset hμ
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hμ
  obtain ⟨δ, hδ, hball⟩ := hμ; obtain ⟨i₁, hi₁_ne⟩ := Function.ne_iff.mp μ.2
  have hstep : ∀ (s : ℝ), |s| < δ → (0 < μ.1 i₁ ∧ s < 0 ∨ μ.1 i₁ < 0 ∧ 0 < s) →
      ∀ i₀ : Fin 3, μ.1 i₀ ≠ 0 := fun s hs hsign i₀ hi₀ ↦ by
    have hne : i₁ ≠ i₀ := fun h ↦ by
      rw [h, hi₀] at hsign; rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl 0 h1
    let y : Fin 3 → ℝ := Function.update μ.1 i₀ s
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₁; simp only [y, Function.update_of_ne hne, Pi.zero_apply] at this
      rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hdist : dist (⟨y, hy_ne⟩ : {x : Fin 3 → ℝ // x ≠ 0}) μ < δ := by
      rw [Subtype.dist_eq, dist_pi_lt_iff hδ]; intro j; by_cases hj : j = i₀
      · subst hj; simpa [y, hi₀, dist_zero_right, Real.norm_eq_abs] using hs
      · simp [y, hj, hδ]
    rcases hball hdist with hp | hn
    · have h0 := hp i₀; have h1 := hp i₁
      dsimp only [y] at h0 h1
      simp only [Function.update_self, Function.update_of_ne hne] at h0 h1
      rcases hsign with ⟨_, h2⟩ | ⟨h1', _⟩ <;> linarith
    · have h0 := hn i₀; have h1 := hn i₁
      dsimp only [y] at h0 h1
      simp only [Function.update_self, Function.update_of_ne hne] at h0 h1
      rcases hsign with ⟨h1', _⟩ | ⟨_, h2⟩ <;> linarith
  rcases hmem with hp | hn
  · exact Or.inl fun i₀ ↦ lt_of_le_of_ne (hp i₀) (hstep (-(δ / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      (Or.inl ⟨lt_of_le_of_ne (hp i₁) (Ne.symm hi₁_ne), neg_lt_zero.mpr (half_pos hδ)⟩) i₀).symm
  · exact Or.inr fun i₀ ↦ lt_of_le_of_ne (hn i₀) (hstep (δ / 2)
      (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      (Or.inr ⟨lt_of_le_of_ne (hn i₁) hi₁_ne, half_pos hδ⟩) i₀)

private lemma closure_openOrthantUnion3_eq : closure openOrthantUnion3 = orthantUnion3 := by
  refine Subset.antisymm (closure_minimal
    (fun _ h ↦ h.elim (fun p ↦ Or.inl fun i ↦ (p i).le) (fun n ↦ Or.inr fun i ↦ (n i).le))
    isClosed_orthantUnion3) (fun μ hμ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  have hδ : 0 < ε / 2 := half_pos hε
  rcases hμ with hp | hn
  · let w : Fin 3 → ℝ := fun i ↦ μ.1 i + ε / 2
    refine ⟨⟨w, fun h0 ↦ (add_pos_of_nonneg_of_pos (hp 0) hδ).ne' (congrFun h0 0)⟩,
      Or.inl fun i ↦ add_pos_of_nonneg_of_pos (hp i) hδ, ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_pi_lt_iff hε]; intro i
    rw [dist_eq_norm, Real.norm_eq_abs]; dsimp only [w]
    simpa [abs_of_pos hδ] using half_lt_self hε
  · let w : Fin 3 → ℝ := fun i ↦ μ.1 i - ε / 2
    refine ⟨⟨w, fun h0 ↦ (sub_lt_zero.mpr (by linarith [hn 0])).ne (congrFun h0 0)⟩,
      Or.inr fun i ↦ sub_lt_zero.mpr (by linarith [hn i]), ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_pi_lt_iff hε]; intro i
    rw [dist_eq_norm, Real.norm_eq_abs]; dsimp only [w]
    simpa [abs_neg, abs_of_pos hδ] using half_lt_self hε

private lemma preimage_mk'_brunDomain :
    (Projectivization.mk' ℝ : {v : Fin 3 → ℝ // v ≠ 0} → ℙ ℝ (Fin 3 → ℝ)) ⁻¹' brunDomain =
      brunNonzeroHomeomorph ⁻¹' orthantUnion3 := by
  ext ⟨v, hv⟩
  rw [Set.mem_preimage, mk'_eq_mk, mk_mem_brunDomain_iff_barycentric, Set.mem_preimage]
  change _ ↔ (∀ i, 0 ≤ brunBarycentric v i) ∨ (∀ i, brunBarycentric v i ≤ 0)
  constructor
  · rintro ⟨c, hc, μ, hμ0, _, hcv⟩
    have hlin : c • brunBarycentric v = μ := by
      change c • brunBarycentricEquiv v = μ
      rw [← map_smul, brunBarycentricEquiv_apply, hcv, brunBarycentric_sum_smul_ray]
    rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · exact Or.inr fun i ↦ nonpos_of_mul_nonneg_right (by simpa [← hlin] using hμ0 i) hneg
    · exact (hc rfl).elim
    · exact Or.inl fun i ↦ nonneg_of_mul_nonneg_right (by simpa [← hlin] using hμ0 i) hpos
  · rintro (hpos | hneg)
    · refine ⟨1, one_ne_zero, brunBarycentric v, hpos, ?_,
        by rw [one_smul, sum_brunBarycentric_smul_ray]⟩
      by_contra hall; push Not at hall
      exact hv (by rw [← sum_brunBarycentric_smul_ray v,
        show brunBarycentric v = 0 from funext fun i ↦ le_antisymm (hall i) (hpos i)]; simp)
    · refine ⟨-1, by norm_num, -brunBarycentric v, fun i ↦ neg_nonneg.mpr (hneg i), ?_, ?_⟩
      · by_contra hall; push Not at hall
        exact hv (by rw [← sum_brunBarycentric_smul_ray v,
          show brunBarycentric v = 0 from funext fun i ↦
            le_antisymm (hneg i) (neg_nonpos.mp (hall i))]; simp)
      · have hrec := sum_brunBarycentric_smul_ray v
        ext j; have hj := congrFun hrec j
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib] at hj ⊢; rw [hj]; simp

private lemma preimage_mk'_interior_brunDomain :
    (Projectivization.mk' ℝ : {v : Fin 3 → ℝ // v ≠ 0} → ℙ ℝ (Fin 3 → ℝ)) ⁻¹'
        interior brunDomain = brunNonzeroHomeomorph ⁻¹' openOrthantUnion3 := by
  have hq := Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := Fin 3 → ℝ)
  rw [hq.isOpenMap.preimage_interior_eq_interior_preimage hq.continuous, preimage_mk'_brunDomain,
    ← brunNonzeroHomeomorph.preimage_interior, interior_orthantUnion3_eq]

/-- Coordinate characterization of `interior brunDomain` at `Projectivization.mk ℝ v hv`. -/
theorem mk_mem_interior_brunDomain_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ interior brunDomain ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 < (c • v) 2 ∧ (c • v) 2 < (c • v) 1 ∧ (c • v) 1 < (c • v) 0 := by
  change (⟨v, hv⟩ : {w : Fin 3 → ℝ // w ≠ 0}) ∈
    (Projectivization.mk' ℝ : {w : Fin 3 → ℝ // w ≠ 0} → ℙ ℝ (Fin 3 → ℝ)) ⁻¹'
      interior brunDomain ↔ _
  rw [preimage_mk'_interior_brunDomain, Set.mem_preimage]
  change ((∀ i, 0 < brunBarycentric v i) ∨ (∀ i, brunBarycentric v i < 0)) ↔ _
  constructor
  · rintro (hpos | hneg)
    · refine ⟨1, one_ne_zero, ?_⟩
      have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
      simp only [brunBarycentric_zero, brunBarycentric_one, brunBarycentric_two] at h0 h1 h2
      simp only [one_smul]; exact ⟨h2, by linarith, by linarith⟩
    · refine ⟨-1, by norm_num, ?_⟩
      have h0 := hneg 0; have h1 := hneg 1; have h2 := hneg 2
      simp only [brunBarycentric_zero, brunBarycentric_one, brunBarycentric_two] at h0 h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨c, hc, h2, h21, h10⟩
    have hμ : ∀ i, 0 < brunBarycentric (c • v) i := fun i ↦ by
      fin_cases i <;> simp at h2 h21 h10 ⊢ <;> linarith
    have hlin : brunBarycentric (c • v) = c • brunBarycentric v :=
      brunBarycentricEquiv.map_smul c v
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · exact Or.inr fun i ↦ neg_of_mul_pos_right (by have hi := hμ i; rwa [hlin] at hi) hlt.le
    · exact (hc rfl).elim
    · exact Or.inl fun i ↦ pos_of_mul_pos_right (by have hi := hμ i; rwa [hlin] at hi) hgt.le

/-- Exact coordinate description of `interior brunDomain`:
`0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0`. -/
theorem interior_brunDomain_eq :
    interior brunDomain = {p : ℙ ℝ (Fin 3 → ℝ) | ∃ (v : Fin 3 → ℝ) (hv : v ≠ 0),
      p = Projectivization.mk ℝ v hv ∧ 0 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0} := by
  ext p; induction p using Projectivization.ind with | h v hv =>
  change (Projectivization.mk ℝ v hv ∈ interior brunDomain) ↔
    ∃ (w : Fin 3 → ℝ) (hw : w ≠ 0),
      Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw ∧ 0 < w 2 ∧ w 2 < w 1 ∧ w 1 < w 0
  rw [mk_mem_interior_brunDomain_iff hv]; constructor
  · rintro ⟨c, hc, h2, h21, h10⟩
    exact ⟨c • v, smul_ne_zero hc hv,
      (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c⁻¹, by simp [smul_smul, hc]⟩, h2, h21, h10⟩
  · rintro ⟨w, hw, hmk, h2, h21, h10⟩
    rw [eq_comm, mk_eq_mk_iff'] at hmk; obtain ⟨c, hc_eq⟩ := hmk
    refine ⟨c, fun hc0 ↦ hw (by simp [← hc_eq, hc0]), ?_⟩
    rw [hc_eq]; exact ⟨h2, h21, h10⟩

/-- `brunStrictSet` equals `interior brunDomain`. -/
theorem brunStrictSet_eq_interior : brunStrictSet = interior brunDomain := by
  rw [interior_brunDomain_eq, brunStrictSet_def]

/-- **Adaptedness of the Brun domain**: `brunDomain` is adapted to `brunGL`. -/
theorem isAdapted_brunDomain : IsAdapted brunGL brunDomain := by
  rw [isAdapted_iff]; refine ⟨?_, ?_, ?_⟩
  · refine ⟨Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp),
      (mk_mem_brunDomain_iff _).mpr ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num,
        by norm_num⟩⟩
  · have hq := Projectivization.isOpenQuotientMap_mk' (K := ℝ) (V := Fin 3 → ℝ)
    refine hq.surjective.preimage_injective ?_
    rw [hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous,
      preimage_mk'_interior_brunDomain, ← brunNonzeroHomeomorph.preimage_closure,
      closure_openOrthantUnion3_eq, preimage_mk'_brunDomain]
  · rintro i _ ⟨p, hp, rfl⟩; induction p using Projectivization.ind with | h v hv =>
    obtain ⟨c, hc, h2, h21, h10, h0⟩ := (mk_mem_brunDomain_iff hv).mp hp
    rw [glIntAct_mk, mk_mem_brunDomain_iff]
    refine ⟨c, hc, ?_⟩; rw [← Matrix.mulVec_smul, coe_brunGL]
    set u := c • v
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · have hvec : ((brunMatrix 0).map (Int.cast : ℤ → ℝ)) *ᵥ u = ![u 0 + u 1, u 1, u 2] := by
        ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨h2, h21, by linarith, by linarith⟩
    · have hvec : ((brunMatrix 1).map (Int.cast : ℤ → ℝ)) *ᵥ u = ![u 0 + u 1, u 0, u 2] := by
        ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨h2, by linarith, by linarith, by linarith⟩
    · have hvec : ((brunMatrix 2).map (Int.cast : ℤ → ℝ)) *ᵥ u = ![u 0 + u 2, u 0, u 1] := by
        ext j; fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by linarith, h10, by linarith, by linarith⟩

/-- `brunStrictSet` (defined with strict inequalities `x > y > z > 0`) is not closed in
`ℙ ℝ (Fin 3 → ℝ)`. -/
theorem not_isClosed_brunStrictSet : ¬ IsClosed brunStrictSet := by
  intro hclosed; have hcl := hclosed.closure_eq
  rw [brunStrictSet_eq_interior, ← isAdapted_brunDomain.eq_closure_interior] at hcl
  have he0_ne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by simp
  have hmem : Projectivization.mk ℝ ![1, 0, 0] he0_ne ∈ brunDomain :=
    (mk_mem_brunDomain_iff he0_ne).mpr ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  rw [hcl, ← brunStrictSet_eq_interior, mem_brunStrictSet_iff] at hmem
  obtain ⟨v, _, hmk, hv2, _⟩ := hmem; rw [eq_comm, mk_eq_mk_iff'] at hmk; obtain ⟨c, rfl⟩ := hmk
  simp at hv2

/-- `brunStrictSet` does not equal `closure (interior brunStrictSet)`. -/
theorem brunStrictSet_ne_closure_interior :
    brunStrictSet ≠ closure (interior brunStrictSet) :=
  fun heq ↦ not_isClosed_brunStrictSet (heq ▸ isClosed_closure)

/-- Explicit boundary witness: `[1 : 0 : 0] ∈ closure (interior brunStrictSet) \ brunStrictSet`. -/
theorem mk_e0_mem_closure_interior_brunStrictSet_diff :
    Projectivization.mk ℝ (![1, 0, 0] : Fin 3 → ℝ) (by simp) ∈
      closure (interior brunStrictSet) \ brunStrictSet := by
  have hcl : closure (interior brunStrictSet) = brunDomain := by
    rw [brunStrictSet_eq_interior, interior_interior, ← isAdapted_brunDomain.eq_closure_interior]
  refine ⟨?_, ?_⟩
  · rw [hcl, mk_mem_brunDomain_iff]
    exact ⟨1, one_ne_zero, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [mem_brunStrictSet_iff]; rintro ⟨v, _, hmk, hv2, _⟩
    rw [eq_comm, mk_eq_mk_iff'] at hmk; obtain ⟨c, rfl⟩ := hmk; simp at hv2

end BrunDomain


/-! ### 3. Cylinder partition and Brun continued fraction map `f_{Br}` -/


section ContinuedFractionPartition

private lemma coe_inv_gl_of_mul_eq_one {g : GL (Fin 3) ℤ} {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hmul : B * (g : Matrix (Fin 3) (Fin 3) ℤ) = 1) :
    ((g⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = B := by
  calc ((g⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
      = (B * (g : Matrix (Fin 3) (Fin 3) ℤ)) *
          ((g⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) := by rw [hmul, one_mul]
    _ = B := by
        rw [mul_assoc, ← GeneralLinearGroup.coe_mul, mul_inv_cancel, Units.val_one, mul_one]

private lemma inv_brunGL_zero_mulVec (v : Fin 3 → ℝ) :
    ((((brunGL 0)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v =
      ![v 0 - v 1, v 1, v 2] := by
  have hinv : (((brunGL 0)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![(1 : ℤ), -1, 0], ![0, 1, 0], ![0, 0, 1]] := by
    apply coe_inv_gl_of_mul_eq_one; rw [coe_brunGL, brunMatrix_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hinv]; ext j; fin_cases j <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private lemma inv_brunGL_one_mulVec (v : Fin 3 → ℝ) :
    ((((brunGL 1)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v =
      ![v 1, v 0 - v 1, v 2] := by
  have hinv : (((brunGL 1)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![(0 : ℤ), 1, 0], ![1, -1, 0], ![0, 0, 1]] := by
    apply coe_inv_gl_of_mul_eq_one; rw [coe_brunGL, brunMatrix_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hinv]; ext j; fin_cases j <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private lemma inv_brunGL_two_mulVec (v : Fin 3 → ℝ) :
    ((((brunGL 2)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v =
      ![v 1, v 2, v 0 - v 1] := by
  have hinv : (((brunGL 2)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      Matrix.of ![![(0 : ℤ), 1, 0], ![0, 0, 1], ![1, -1, 0]] := by
    apply coe_inv_gl_of_mul_eq_one; rw [coe_brunGL, brunMatrix_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hinv]; ext j; fin_cases j <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private lemma mem_image_brunGL_iff (i : Fin 3) (S : Set (ℙ ℝ (Fin 3 → ℝ)))
    (p : ℙ ℝ (Fin 3 → ℝ)) : p ∈ glIntAct (brunGL i) '' S ↔ glIntAct (brunGL i)⁻¹ p ∈ S :=
  ⟨fun ⟨_, hq, h⟩ ↦ by rwa [← h, glIntAct_inv_apply], fun h ↦ ⟨_, h, glIntAct_apply_inv _ _⟩⟩

/-- Exact coordinate characterization of the `0`-th Brun cylinder
`glIntAct (brunGL 0) '' brunDomain`: `2 * (c • v) 1 ≤ (c • v) 0`. -/
theorem mk_mem_image_brunGL_zero_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ glIntAct (brunGL 0) '' brunDomain ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 ≤ (c • v) 2 ∧ (c • v) 2 ≤ (c • v) 1 ∧
        2 * (c • v) 1 ≤ (c • v) 0 ∧ 0 < (c • v) 0 := by
  rw [mem_image_brunGL_iff, glIntAct_mk, mk_mem_brunDomain_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul, inv_brunGL_zero_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h2, h21, h10, h0⟩ ↦ ⟨h2, h21, by linarith, by linarith⟩,
    fun ⟨h2, h21, h2y, h0⟩ ↦ ⟨h2, h21, by linarith, by linarith⟩⟩

/-- Exact coordinate characterization of the `1`-st Brun cylinder
`glIntAct (brunGL 1) '' brunDomain`:
`(c • v) 0 ≤ 2 * (c • v) 1 ∧ (c • v) 1 + (c • v) 2 ≤ (c • v) 0`. -/
theorem mk_mem_image_brunGL_one_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ glIntAct (brunGL 1) '' brunDomain ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 ≤ (c • v) 2 ∧ (c • v) 0 ≤ 2 * (c • v) 1 ∧
        (c • v) 1 + (c • v) 2 ≤ (c • v) 0 ∧ 0 < (c • v) 1 := by
  rw [mem_image_brunGL_iff, glIntAct_mk, mk_mem_brunDomain_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul, inv_brunGL_one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h2, h21, h10, h0⟩ ↦ ⟨h2, by linarith, by linarith, h0⟩,
    fun ⟨h2, hx2y, hyzx, h1⟩ ↦ ⟨h2, by linarith, by linarith, h1⟩⟩

/-- Exact coordinate characterization of the `2`-nd Brun cylinder
`glIntAct (brunGL 2) '' brunDomain`:
`(c • v) 2 ≤ (c • v) 1 ∧ (c • v) 1 ≤ (c • v) 0 ∧ (c • v) 0 ≤ (c • v) 1 + (c • v) 2`. -/
theorem mk_mem_image_brunGL_two_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ glIntAct (brunGL 2) '' brunDomain ↔
      ∃ c : ℝ, c ≠ 0 ∧ (c • v) 2 ≤ (c • v) 1 ∧ (c • v) 1 ≤ (c • v) 0 ∧
        (c • v) 0 ≤ (c • v) 1 + (c • v) 2 ∧ 0 < (c • v) 1 := by
  rw [mem_image_brunGL_iff, glIntAct_mk, mk_mem_brunDomain_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul, inv_brunGL_two_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h2, h21, h10, h0⟩ ↦ ⟨h10, by linarith, by linarith, h0⟩,
    fun ⟨h21, h10, hxyz, h1⟩ ↦ ⟨by linarith, by linarith, h21, h1⟩⟩

/-- Exact coordinate characterization of `interior (glIntAct (brunGL 0) '' brunDomain)`. -/
theorem mk_mem_interior_image_brunGL_zero_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ interior (glIntAct (brunGL 0) '' brunDomain) ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 < (c • v) 2 ∧ (c • v) 2 < (c • v) 1 ∧ 2 * (c • v) 1 < (c • v) 0 := by
  rw [← image_interior_glIntAct, mem_image_brunGL_iff, glIntAct_mk, mk_mem_interior_brunDomain_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul, inv_brunGL_zero_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h2, h21, h10⟩ ↦ ⟨h2, h21, by linarith⟩,
    fun ⟨h2, h21, h10⟩ ↦ ⟨h2, h21, by linarith⟩⟩

/-- Exact coordinate characterization of `interior (glIntAct (brunGL 1) '' brunDomain)`. -/
theorem mk_mem_interior_image_brunGL_one_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ interior (glIntAct (brunGL 1) '' brunDomain) ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 < (c • v) 2 ∧ (c • v) 1 + (c • v) 2 < (c • v) 0 ∧
        (c • v) 0 < 2 * (c • v) 1 := by
  rw [← image_interior_glIntAct, mem_image_brunGL_iff, glIntAct_mk, mk_mem_interior_brunDomain_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul, inv_brunGL_one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h2, h21, h10⟩ ↦ ⟨h2, by linarith, by linarith⟩,
    fun ⟨h2, h21, h10⟩ ↦ ⟨h2, by linarith, by linarith⟩⟩

/-- Exact coordinate characterization of `interior (glIntAct (brunGL 2) '' brunDomain)`. -/
theorem mk_mem_interior_image_brunGL_two_iff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ interior (glIntAct (brunGL 2) '' brunDomain) ↔
      ∃ c : ℝ, c ≠ 0 ∧ 0 < (c • v) 2 ∧ (c • v) 2 < (c • v) 1 ∧ (c • v) 1 < (c • v) 0 ∧
        (c • v) 0 < (c • v) 1 + (c • v) 2 := by
  rw [← image_interior_glIntAct, mem_image_brunGL_iff, glIntAct_mk, mk_mem_interior_brunDomain_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul, inv_brunGL_two_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h2, h21, h10⟩ ↦ ⟨by linarith, h10, by linarith, by linarith⟩,
    fun ⟨_, h21, h10, hxyz⟩ ↦ ⟨by linarith, by linarith, h21⟩⟩

private lemma ratio_pos_of_pos_smul {v : Fin 3 → ℝ} {c₁ c₂ : ℝ} (_hc₁ : c₁ ≠ 0)
    (h1 : 0 < (c₁ • v) 2) (h2 : 0 < (c₂ • v) 2) : 0 < c₂ * c₁⁻¹ := by
  have hv2_ne : v 2 ≠ 0 := fun hv0 ↦ by simp [hv0] at h1
  rcases lt_trichotomy (v 2) 0 with hvneg | hv0 | hvpos
  · exact mul_pos_of_neg_of_neg (by nlinarith [show (c₂ • v) 2 = c₂ * v 2 from rfl])
      (inv_lt_zero.mpr (by nlinarith [show (c₁ • v) 2 = c₁ * v 2 from rfl]))
  · exact (hv2_ne hv0).elim
  · exact mul_pos (by nlinarith [show (c₂ • v) 2 = c₂ * v 2 from rfl])
      (inv_pos.mpr (by nlinarith [show (c₁ • v) 2 = c₁ * v 2 from rfl]))

/-- **Pairwise disjointness of the open Brun cylinder domains**. -/
theorem pairwise_disjoint_image_interior_brunDomain :
    Pairwise (Disjoint on fun i : Fin 3 ↦ interior (glIntAct (brunGL i) '' brunDomain)) := by
  have hpair : ∀ {i j : Fin 3}, i < j →
      Disjoint (interior (glIntAct (brunGL i) '' brunDomain))
        (interior (glIntAct (brunGL j) '' brunDomain)) := by
    intro i j hij; rw [Set.disjoint_left]; intro p hpi hpj
    induction p using Projectivization.ind with | h v hv =>
    have hscale_app : ∀ (c₁ c₂ : ℝ), c₁ ≠ 0 → ∀ k : Fin 3,
        (c₂ • v) k = (c₂ * c₁⁻¹) * (c₁ • v) k := fun c₁ c₂ hc₁ k ↦ by
      have h : c₂ • v = (c₂ * c₁⁻¹) • (c₁ • v) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]
      rw [h, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    · obtain ⟨c₁, hc₁, h1z, _, h1yx⟩ := (mk_mem_interior_image_brunGL_zero_iff hv).mp hpi
      obtain ⟨c₂, _, h2z, _, h2x2y⟩ := (mk_mem_interior_image_brunGL_one_iff hv).mp hpj
      have hr := ratio_pos_of_pos_smul hc₁ h1z h2z
      have h1yx' : 2 * (c₂ • v) 1 < (c₂ • v) 0 := by
        rw [hscale_app c₁ c₂ hc₁ 1, hscale_app c₁ c₂ hc₁ 0]; nlinarith
      linarith
    · obtain ⟨c₁, hc₁, h1z, _, h1yx⟩ := (mk_mem_interior_image_brunGL_zero_iff hv).mp hpi
      obtain ⟨c₂, _, h2z, _, _, h2xyz⟩ := (mk_mem_interior_image_brunGL_two_iff hv).mp hpj
      have hr := ratio_pos_of_pos_smul hc₁ h1z h2z
      have h1yx' : 2 * (c₂ • v) 1 < (c₂ • v) 0 := by
        rw [hscale_app c₁ c₂ hc₁ 1, hscale_app c₁ c₂ hc₁ 0]; nlinarith
      linarith
    · obtain ⟨c₁, hc₁, h1z, h1yzx, _⟩ := (mk_mem_interior_image_brunGL_one_iff hv).mp hpi
      obtain ⟨c₂, _, h2z, _, _, h2xyz⟩ := (mk_mem_interior_image_brunGL_two_iff hv).mp hpj
      have hr := ratio_pos_of_pos_smul hc₁ h1z h2z
      have h1yzx' : (c₂ • v) 1 + (c₂ • v) 2 < (c₂ • v) 0 := by
        rw [hscale_app c₁ c₂ hc₁ 1, hscale_app c₁ c₂ hc₁ 2, hscale_app c₁ c₂ hc₁ 0]; nlinarith
      linarith
  intro i j hij; rw [Function.onFun]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hpair hlt
  · exact (hpair hgt).symm

/-- **Exact partition of the Brun domain**:
`brunDomain = ⋃ i : Fin 3, glIntAct (brunGL i) '' brunDomain`. -/
theorem brunDomain_eq_iUnion_image :
    brunDomain = ⋃ i : Fin 3, glIntAct (brunGL i) '' brunDomain := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (Set.iUnion_subset fun i ↦ isAdapted_brunDomain.image_subset i)
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨c, hc, h2, h21, h10, h0⟩ := (mk_mem_brunDomain_iff hv).mp hp
  rw [Set.mem_iUnion]
  by_cases h2y : 2 * (c • v) 1 ≤ (c • v) 0
  · exact ⟨0, (mk_mem_image_brunGL_zero_iff hv).mpr ⟨c, hc, h2, h21, h2y, h0⟩⟩
  · push Not at h2y; have h1_pos : 0 < (c • v) 1 := by linarith
    by_cases hyz : (c • v) 1 + (c • v) 2 ≤ (c • v) 0
    · exact ⟨1, (mk_mem_image_brunGL_one_iff hv).mpr ⟨c, hc, h2, h2y.le, hyz, h1_pos⟩⟩
    · push Not at hyz
      exact ⟨2, (mk_mem_image_brunGL_two_iff hv).mpr ⟨c, hc, h21, h10, hyz.le, h1_pos⟩⟩

/-- The Brun continued-fraction vector map `f_{Br}`: sorts `(v 0 - v 1, v 1, v 2)` in descending
order for `0 ≤ v 0` (and odd-homogeneously negates the descending sort of `-v` when `v 0 < 0` so
that `brunCFVec (-v) = -brunCFVec v`). -/
noncomputable def brunCFVec (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s : ℝ := if 0 ≤ v 0 then 1 else -1
  let a : ℝ := s * (v 0 - v 1)
  let b : ℝ := s * v 1
  let c : ℝ := s * v 2
  s • (if b ≤ a ∧ c ≤ a then if c ≤ b then ![a, b, c] else ![a, c, b]
       else if a ≤ b ∧ c ≤ b then if c ≤ a then ![b, a, c] else ![b, c, a]
       else if b ≤ a then ![c, a, b] else ![c, b, a])

theorem brunCFVec_def (v : Fin 3 → ℝ) :
    brunCFVec v =
      let s : ℝ := if 0 ≤ v 0 then 1 else -1
      let a : ℝ := s * (v 0 - v 1)
      let b : ℝ := s * v 1
      let c : ℝ := s * v 2
      s • (if b ≤ a ∧ c ≤ a then if c ≤ b then ![a, b, c] else ![a, c, b]
           else if a ≤ b ∧ c ≤ b then if c ≤ a then ![b, a, c] else ![b, c, a]
           else if b ≤ a then ![c, a, b] else ![c, b, a]) := by rfl

/-- `brunCFVec v` is a coordinate permutation of `![v 0 - v 1, v 1, v 2]`. -/
theorem brunCFVec_perm (v : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), brunCFVec v = ![v 0 - v 1, v 1, v 2] ∘ σ := by
  have hperm : ∀ (s : ℝ), s * s = 1 → ∀ (a b c : ℝ),
      ∃ σ : Equiv.Perm (Fin 3),
        s • (if s * b ≤ s * a ∧ s * c ≤ s * a then
               if s * c ≤ s * b then ![s * a, s * b, s * c] else ![s * a, s * c, s * b]
             else if s * a ≤ s * b ∧ s * c ≤ s * b then
               if s * c ≤ s * a then ![s * b, s * a, s * c] else ![s * b, s * c, s * a]
             else if s * b ≤ s * a then ![s * c, s * a, s * b]
             else ![s * c, s * b, s * a]) = ![a, b, c] ∘ σ := by
    intro s hs a b c
    have hx : ∀ x : ℝ, s * (s * x) = x := fun x ↦ by rw [← mul_assoc, hs, one_mul]
    split_ifs
    · exact ⟨1, by ext i; fin_cases i <;> simp [hx]⟩
    · exact ⟨Equiv.swap 1 2, by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, hx]⟩
    · exact ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, hx]⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, hx]⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1,
        by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, hx]⟩
    · exact ⟨Equiv.swap 0 2, by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, hx]⟩
  rw [brunCFVec_def]; dsimp only
  exact hperm (if 0 ≤ v 0 then 1 else -1) (by split_ifs <;> norm_num) (v 0 - v 1) (v 1) (v 2)

/-- `brunCFVec v ≠ 0` whenever `v ≠ 0`. -/
theorem brunCFVec_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : brunCFVec v ≠ 0 := by
  intro h0; obtain ⟨σ, hσ⟩ := brunCFVec_perm v
  have hzero : ∀ k : Fin 3, ![v 0 - v 1, v 1, v 2] k = 0 := fun k ↦ by
    have := congrFun (h0 ▸ hσ) (σ.symm k); simpa using this.symm
  have hv1 := hzero 1; have hv2 := hzero 2; have hv01 := hzero 0
  simp at hv1 hv2 hv01
  exact hv (funext fun k ↦ by fin_cases k <;> simp <;> linarith)

/-- For `0 ≤ v 0` (in particular for positive-orthant representatives of `brunDomain`),
`brunCFVec v` is sorted in descending (`Antitone`) order. -/
theorem antitone_brunCFVec {v : Fin 3 → ℝ} (hv0 : 0 ≤ v 0) : Antitone (brunCFVec v) := by
  have hanti : ∀ (a b c : ℝ), c ≤ b → b ≤ a → Antitone (![a, b, c] : Fin 3 → ℝ) :=
    fun _ _ _ hcb hba i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  rw [brunCFVec_def]; dsimp only; simp only [hv0, ↓reduceIte, one_mul, one_smul]
  split_ifs with h1 h2 h3 h4 h5
  · exact hanti _ _ _ h2 h1.1
  · exact hanti _ _ _ (not_le.mp h2).le h1.2
  · exact hanti _ _ _ h4 h3.1
  · exact hanti _ _ _ (not_le.mp h4).le h3.2
  · refine hanti _ _ _ h5 ?_; push Not at h1 h3
    by_cases h : v 1 ≤ v 0 - v 1
    · linarith [h1 h]
    · linarith [h3 (by linarith)]
  · refine hanti _ _ _ (not_le.mp h5).le ?_; push Not at h1 h3 h5
    by_cases h : v 0 - v 1 ≤ v 1
    · linarith [h3 h]
    · linarith [h1 (by linarith)]

private lemma brunCFVec_smul_pos {r : ℝ} (hr : 0 < r) (v : Fin 3 → ℝ) :
    brunCFVec (r • v) = r • brunCFVec v := by
  have haux : ∀ (s : ℝ) (a b c : ℝ),
      s • (if s * (r * b) ≤ s * (r * a) ∧ s * (r * c) ≤ s * (r * a) then
             if s * (r * c) ≤ s * (r * b) then ![s * (r * a), s * (r * b), s * (r * c)]
             else ![s * (r * a), s * (r * c), s * (r * b)]
           else if s * (r * a) ≤ s * (r * b) ∧ s * (r * c) ≤ s * (r * b) then
             if s * (r * c) ≤ s * (r * a) then ![s * (r * b), s * (r * a), s * (r * c)]
             else ![s * (r * b), s * (r * c), s * (r * a)]
           else if s * (r * b) ≤ s * (r * a) then ![s * (r * c), s * (r * a), s * (r * b)]
           else ![s * (r * c), s * (r * b), s * (r * a)]) =
      r • (s • (if s * b ≤ s * a ∧ s * c ≤ s * a then
                  if s * c ≤ s * b then ![s * a, s * b, s * c] else ![s * a, s * c, s * b]
                else if s * a ≤ s * b ∧ s * c ≤ s * b then
                  if s * c ≤ s * a then ![s * b, s * a, s * c] else ![s * b, s * c, s * a]
                else if s * b ≤ s * a then ![s * c, s * a, s * b]
                else ![s * c, s * b, s * a])) := by
    intro s a b c
    have hle : ∀ x y : ℝ, s * (r * x) ≤ s * (r * y) ↔ s * x ≤ s * y := fun x y ↦ by
      rw [mul_left_comm s r x, mul_left_comm s r y]; exact mul_le_mul_iff_right₀ hr
    have hvec : ∀ x y z : ℝ,
        s • (![s * (r * x), s * (r * y), s * (r * z)] : Fin 3 → ℝ) =
          r • (s • ![s * x, s * y, s * z]) := fun x y z ↦ by
      ext i; have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> ring
    simp only [hle]; split_ifs <;> exact hvec _ _ _
  rw [brunCFVec_def, brunCFVec_def]; dsimp only
  simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hr, ← mul_sub r (v 0) (v 1)]
  exact haux (if 0 ≤ v 0 then 1 else -1) (v 0 - v 1) (v 1) (v 2)

private lemma brunCFVec_neg {v : Fin 3 → ℝ} (hv0 : 0 < v 0) : brunCFVec (-v) = -brunCFVec v := by
  rw [brunCFVec_def, brunCFVec_def]; dsimp only
  have hn : ¬ (0 ≤ -v 0) := not_le.mpr (neg_lt_zero.mpr hv0)
  simp only [Pi.neg_apply, hv0.le, hn, ↓reduceIte, one_mul, one_smul, neg_one_mul,
    show -(-v 0 - -v 1) = v 0 - v 1 by ring, neg_neg, neg_smul]

private lemma brunCFVec_eq_mulVec_inv_brunGL_of_pos {i : Fin 3} {u : Fin 3 → ℝ}
    (hu2 : 0 ≤ u 2) (hu21 : u 2 ≤ u 1) (hu10 : u 1 ≤ u 0)
    (h0 : i = 0 → 2 * u 1 ≤ u 0) (h1 : i = 1 → u 0 ≤ 2 * u 1 ∧ u 1 + u 2 ≤ u 0)
    (h2 : i = 2 → u 0 ≤ u 1 + u 2) :
    ((((brunGL i)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map
      (Int.cast : ℤ → ℝ)) *ᵥ u = brunCFVec u := by
  have hu0 : 0 ≤ u 0 := hu2.trans (hu21.trans hu10)
  rw [brunCFVec_def]; dsimp only; simp only [hu0, ↓reduceIte, one_mul, one_smul]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have h2y := h0 rfl; rw [inv_brunGL_zero_mulVec]
    simp only [show u 1 ≤ u 0 - u 1 ∧ u 2 ≤ u 0 - u 1 from ⟨by linarith, by linarith⟩,
      hu21, and_self, ↓reduceIte]
  · obtain ⟨hx2y, hyzx⟩ := h1 rfl; rw [inv_brunGL_one_mulVec]
    by_cases hxy2 : u 0 - u 1 = u 1
    · simp only [show u 1 ≤ u 0 - u 1 ∧ u 2 ≤ u 0 - u 1 from ⟨by linarith, by linarith⟩,
        hu21, and_self, ↓reduceIte]
      ext k; fin_cases k <;> simp [hxy2]
    · have hnot1 : ¬ u 1 ≤ u 0 - u 1 := fun h ↦ hxy2 (by linarith)
      simp only [hnot1, false_and, ↓reduceIte,
        show u 0 - u 1 ≤ u 1 ∧ u 2 ≤ u 1 from ⟨by linarith, hu21⟩,
        show u 2 ≤ u 0 - u 1 by linarith, and_self]
  · have hxyz := h2 rfl; rw [inv_brunGL_two_mulVec]
    have hx2y : u 0 - u 1 ≤ u 2 := by linarith
    by_cases hxy2 : u 0 - u 1 = u 1
    · have hzx : u 1 = u 2 := by linarith
      have hu0_eq : u 0 - u 1 = u 2 := by linarith
      simp only [show u 1 ≤ u 0 - u 1 ∧ u 2 ≤ u 0 - u 1 from ⟨by linarith, by linarith⟩,
        hu21, and_self, ↓reduceIte]
      rw [hu0_eq, hzx]
    · have hnot1 : ¬ u 1 ≤ u 0 - u 1 := fun h ↦ hxy2 (by linarith)
      have hmid : u 0 - u 1 ≤ u 1 ∧ u 2 ≤ u 1 := ⟨by linarith, hu21⟩
      by_cases hxz : u 2 = u 0 - u 1
      · simp only [hnot1, false_and, ↓reduceIte, hmid, hxz.le, and_self]
        rw [hxz]
      · simp only [hnot1, ↓reduceIte, hmid,
          show ¬ u 2 ≤ u 0 - u 1 from fun h ↦ hxz (le_antisymm h hx2y), and_self]

/-- Vector-level branch evaluation: whenever `[v]` lies in `glIntAct (brunGL i) '' brunDomain`,
`(brunGL i)⁻¹ *ᵥ v = brunCFVec v`. -/
theorem brunCFVec_eq_mulVec_inv_brunGL {i : Fin 3} {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hm : Projectivization.mk ℝ v hv ∈ glIntAct (brunGL i) '' brunDomain) :
    ((((brunGL i)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map
        (Int.cast : ℤ → ℝ)) *ᵥ v = brunCFVec v := by
  have finish : ∀ {c : ℝ}, c ≠ 0 → 0 ≤ (c • v) 2 → (c • v) 2 ≤ (c • v) 1 →
      (c • v) 1 ≤ (c • v) 0 → 0 < (c • v) 0 →
      (i = 0 → 2 * (c • v) 1 ≤ (c • v) 0) →
      (i = 1 → (c • v) 0 ≤ 2 * (c • v) 1 ∧ (c • v) 1 + (c • v) 2 ≤ (c • v) 0) →
      (i = 2 → (c • v) 0 ≤ (c • v) 1 + (c • v) 2) →
      ((((brunGL i)⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map
        (Int.cast : ℤ → ℝ)) *ᵥ v = brunCFVec v := by
    intro c hc h2 h21 h10 h0 b0 b1 b2
    have hbase := brunCFVec_eq_mulVec_inv_brunGL_of_pos h2 h21 h10 b0 b1 b2
    rcases lt_or_gt_of_ne hc with hcn | hcp
    · have hc' : 0 < -c := neg_pos.mpr hcn
      have hv_eq : v = -((-c)⁻¹ • (c • v)) := by rw [smul_smul]; simp [hc]
      conv_lhs => rw [hv_eq, Matrix.mulVec_neg, Matrix.mulVec_smul, hbase]
      conv_rhs => rw [hv_eq, brunCFVec_neg (mul_pos (inv_pos.mpr hc') h0),
        brunCFVec_smul_pos (inv_pos.mpr hc')]
    · have hv_eq : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hcp.ne', one_smul]
      conv_lhs => rw [hv_eq, Matrix.mulVec_smul, hbase]
      conv_rhs => rw [hv_eq, brunCFVec_smul_pos (inv_pos.mpr hcp)]
  fin_cases i
  · obtain ⟨c, hc, h2, h21, h2y, h0⟩ := (mk_mem_image_brunGL_zero_iff hv).mp hm
    exact finish hc h2 h21 (by linarith) h0 (fun _ ↦ h2y) (by simp) (by simp)
  · obtain ⟨c, hc, h2, hx2y, hyzx, h1⟩ := (mk_mem_image_brunGL_one_iff hv).mp hm
    exact finish hc h2 (by linarith) (by linarith) (by linarith)
      (by simp) (fun _ ↦ ⟨hx2y, hyzx⟩) (by simp)
  · obtain ⟨c, hc, h21, h10, hxyz, h1⟩ := (mk_mem_image_brunGL_two_iff hv).mp hm
    exact finish hc (by linarith) h21 h10 (by linarith) (by simp) (by simp) (fun _ ↦ hxyz)

/-- **Brun continued fraction map `f_{Br}`**: for every `i : Fin 3` and every
`p ∈ glIntAct (brunGL i) '' brunDomain`, `glIntAct (brunGL i)⁻¹ p` equals
`Projectivization.mk ℝ (brunCFVec p.rep) ...`. -/
theorem glIntAct_inv_brunGL_eq_mk_brunCFVec {i : Fin 3} {p : ℙ ℝ (Fin 3 → ℝ)}
    (hp : p ∈ glIntAct (brunGL i) '' brunDomain) :
    glIntAct (brunGL i)⁻¹ p =
      Projectivization.mk ℝ (brunCFVec p.rep) (brunCFVec_ne_zero p.rep_ne_zero) := by
  have hp' : Projectivization.mk ℝ p.rep p.rep_ne_zero ∈ glIntAct (brunGL i) '' brunDomain := by
    rwa [Projectivization.mk_rep]
  have hvec := brunCFVec_eq_mulVec_inv_brunGL p.rep_ne_zero hp'
  conv_lhs => rw [← Projectivization.mk_rep p, glIntAct_mk]
  congr 1

/-- On any point `p ∈ brunDomain`, `brunCFVec p.rep` represents a point in `brunDomain`. -/
theorem mk_brunCFVec_mem_brunDomain {p : ℙ ℝ (Fin 3 → ℝ)} (hp : p ∈ brunDomain) :
    Projectivization.mk ℝ (brunCFVec p.rep) (brunCFVec_ne_zero p.rep_ne_zero) ∈ brunDomain := by
  have hp' := hp; rw [brunDomain_eq_iUnion_image, Set.mem_iUnion] at hp'
  obtain ⟨i, q, hq, hqp⟩ := hp'
  rw [← glIntAct_inv_brunGL_eq_mk_brunCFVec ⟨q, hq, hqp⟩, ← hqp, glIntAct_inv_apply]; exact hq

end ContinuedFractionPartition

end Papers.arxiv_1506_03692
