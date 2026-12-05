module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Louzari, "Skew polynomial rings
   over idempotent reflexive and abelian rings", arXiv:1503.03461v3,
   https://arxiv.org/abs/1503.03461. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1503_03461.Defs
public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import Mathlib.Data.ZMod.Basic

/-!
# Worked Examples and Counterexamples (Sections 2–3)

Formalization of all examples and remarks in Sections 2 and 3 of M. Louzari,
*Skew polynomial rings over idempotent reflexive and abelian rings*, `arXiv:1503.03461v3` (2017):

1. **Example 2.5 (`main.tex`, lines 130–152)**:
   The constant-diagonal upper-triangular matrix ring `Ex25Ring` over `ZMod 4` equipped with the
   sign-flip endomorphism `ex25Sigma` (`a ↦ a`, `b ↦ -b`) is abelian, idempotent reflexive,
   `σ`-compatible, and `σ`-idempotent reflexive (`example_2_5`).
2. **Example 3.1 (`main.tex`, lines 167–183)**:
   Over `R = T₂(F)`, the polynomial `e = E₀₀ + E₀₁ x ∈ R[x]` is idempotent and non-constant,
   showing `Id(R) ≠ Id(R[x])` (`example_3_1`).
3. **Example 3.5 (`main.tex`, lines 212–263)**:
   Over any field `F`, on the block-diagonal `4 × 4` subring `Ex35Ring F` with upper-triangular
   constant-diagonal blocks `[[a, b], [0, a]]` and `[[u, v], [0, u]]` and block-swap endomorphism
   `ex35Sigma F`, `R` is abelian while `R[x; σ]` is not abelian and condition `(C_σ)` fails
   (`example_3_5`).
4. **Example 3.6 (`main.tex`, lines 265–266)**:
   Over `R = ZMod 2 × ZMod 2` with coordinate swap `ex36Sigma` (`(a, b) ↦ (b, a)`), `R` is abelian
   while `e = (1, 0) + (0, 1)x ∈ Id(R[x; σ])` fails to commute with `(0, 1)`, so `R[x; σ]` is not
   abelian, and condition `(C_σ)` fails (`example_3_6`).
5. **Example 3.11 (`main.tex`, lines 294–298) and Remark 3.10 (`lines 289–290`)**:
   Over `R = K[t]` with `σ(f(t)) = f(0)`, `R` is not `σ`-compatible (hence not `σ`-abelian), yet
   `Id(R) = {0, 1}` forces `Id(R[x; σ]) = {0, 1}`, so `R[x; σ]` is abelian (`example_3_11`).
-/

public section

namespace Papers.arxiv_1503_03461

/-! ### Auxiliary Lemmas for Idempotents in `R[x; σ]` -/

section Aux

/-- **Remark 3.10 (`arXiv:1503.03461v3`, lines 289–290)**: if a ring `R` has no nontrivial
idempotents (`∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1`), then for every endomorphism
`σ : R →+* R`, every idempotent in `SkewPoly σ` is `0` or `1`. -/
theorem isIdempotentElem_skewPoly_eq_zero_or_one {R : Type*} [Ring R] (σ : R →+* R)
    (htriv : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1) {e : SkewPoly σ}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have he0 : IsIdempotentElem (e.coeff 0) := by
    change e.coeff 0 * e.coeff 0 = e.coeff 0
    rw [← PaperLib.OreExtension.coeff_mul_zero_derivation_zero, he.eq]
  rcases htriv (e.coeff 0) he0 with h0 | h1
  · left
    have h := PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed
      IsIdempotentElem.zero (Subring.zero_mem _) (map_zero σ) he h0
    simpa only [h0, map_zero] using h
  · right
    have h := PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed
      IsIdempotentElem.one (Subring.one_mem _) (map_one σ) he h1
    rw [← TauCeti.OreExtension.CRingHom_eq_C (1 : R), map_one] at h
    exact h

/-- Any semiring whose only idempotents are `0` and `1` is abelian (`Ring.IsIdempotentCentral`). -/
theorem isIdempotentCentral_of_isIdempotentElem_eq_zero_or_one {R : Type*} [Semiring R]
    (htriv : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : Ring.IsIdempotentCentral R where
  mem_center_of_isIdempotentElem {e} he := by
    rcases htriv e he with rfl | rfl
    · exact Subsemiring.zero_mem _
    · exact Subsemiring.one_mem _

private theorem skewPoly_C_mul_C {R : Type*} [Ring R] (σ : R →+* R) (a b : R) :
    (TauCeti.OreExtension.C a : SkewPoly σ) * TauCeti.OreExtension.C b =
      TauCeti.OreExtension.C (a * b) := by
  simp only [← TauCeti.OreExtension.CRingHom_eq_C, ← map_mul]

/-- If `e₁, e₂ : R` are orthogonal idempotents (`e₁ * e₁ = e₁`, `e₂ * e₂ = e₂`, `e₁ * e₂ = 0`,
`e₂ * e₁ = 0`) and `σ e₁ = e₂`, `σ e₂ = e₁`, then `C e₁ + C e₂ * X` is idempotent in
`SkewPoly σ` and satisfies `C e₂ * (C e₁ + C e₂ * X) = C e₂ * X` and
`(C e₁ + C e₂ * X) * C e₂ = 0`. -/
private theorem orthogonal_swap_skewPoly_idempotent {R : Type*} [Ring R] (σ : R →+* R)
    {e₁ e₂ : R} (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂) (he₁₂ : e₁ * e₂ = 0)
    (he₂₁ : e₂ * e₁ = 0) (hσ₁ : σ e₁ = e₂) (hσ₂ : σ e₂ = e₁) :
    let p : SkewPoly σ := TauCeti.OreExtension.C e₁ + TauCeti.OreExtension.C e₂ *
      TauCeti.OreExtension.X
    IsIdempotentElem p ∧
      TauCeti.OreExtension.C e₂ * p = TauCeti.OreExtension.C e₂ * TauCeti.OreExtension.X ∧
      p * TauCeti.OreExtension.C e₂ = 0 := by
  intro p
  have hX₁ : (TauCeti.OreExtension.X : SkewPoly σ) * TauCeti.OreExtension.C e₁ =
      TauCeti.OreExtension.C e₂ * TauCeti.OreExtension.X := by
    rw [TauCeti.OreExtension.X_mul_C_zero]
    change TauCeti.OreExtension.C (σ e₁) * TauCeti.OreExtension.X = _
    rw [hσ₁]
  have hX₂ : (TauCeti.OreExtension.X : SkewPoly σ) * TauCeti.OreExtension.C e₂ =
      TauCeti.OreExtension.C e₁ * TauCeti.OreExtension.X := by
    rw [TauCeti.OreExtension.X_mul_C_zero]
    change TauCeti.OreExtension.C (σ e₂) * TauCeti.OreExtension.X = _
    rw [hσ₂]
  refine ⟨?_, ?_, ?_⟩
  · change p * p = p
    dsimp only [p]
    rw [add_mul, mul_add, mul_add, skewPoly_C_mul_C, he₁, ← mul_assoc, skewPoly_C_mul_C, he₁₂,
      map_zero, zero_mul, add_zero, mul_assoc, hX₁, ← mul_assoc, skewPoly_C_mul_C, he₂,
      mul_assoc, ← mul_assoc TauCeti.OreExtension.X, hX₂,
      ← mul_assoc (TauCeti.OreExtension.C e₂), ← mul_assoc (TauCeti.OreExtension.C e₂),
      skewPoly_C_mul_C, he₂₁, map_zero, zero_mul, zero_mul, add_zero]
  · dsimp only [p]
    rw [mul_add, skewPoly_C_mul_C, he₂₁, map_zero, zero_add, ← mul_assoc, skewPoly_C_mul_C, he₂]
  · dsimp only [p]
    rw [add_mul, skewPoly_C_mul_C, he₁₂, map_zero, zero_add, mul_assoc, hX₂, ← mul_assoc,
      skewPoly_C_mul_C, he₂₁, map_zero, zero_mul]

end Aux

/-! ### 1. Example 2.5 (`main.tex`, lines 130–152) -/

section Example25

/-- The ring of `2 × 2` constant-diagonal upper-triangular matrices over `ℤ/4ℤ`
(`arXiv:1503.03461v3`, Example 2.5, lines 130–135). -/
abbrev Ex25Ring := Matrix.constDiagUpperTriangularSubring 2 (ZMod 4)

/-- The sign-flip endomorphism `σ([[a, b], [0, a]]) = [[a, -b], [0, a]]` on `Ex25Ring`
(`arXiv:1503.03461v3`, Example 2.5, lines 135–150). -/
@[expose]
def ex25Sigma : Ex25Ring →+* Ex25Ring where
  toFun M :=
    ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -M.1 0 1 else M.1 i j, by
      obtain ⟨hup, hdiag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp M.2
      refine Matrix.mem_constDiagUpperTriangularSubring.mpr ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij
        have h10 : M.1 1 0 = 0 := hup (by decide : (0 : Fin 2) < 1)
        simp [h10]
      · fin_cases i <;> fin_cases j <;> simp [hdiag 0 1]⟩
  map_one' := Subtype.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := Subtype.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨hAup, _⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp A.2
    obtain ⟨hBup, _⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp B.2
    have hA10 : A.1 1 0 = 0 := hAup (by decide : (0 : Fin 2) < 1)
    have hB10 : B.1 1 0 = 0 := hBup (by decide : (0 : Fin 2) < 1)
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10]; ring
  map_zero' := Subtype.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  map_add' A B := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, Subring.coe_add, Matrix.add_apply]; split_ifs <;> simp; ring

/-- Definitional unfolding of `ex25Sigma`. -/
theorem ex25Sigma_def (M : Ex25Ring) :
    (ex25Sigma M : Matrix (Fin 2) (Fin 2) (ZMod 4)) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -M.1 0 1 else M.1 i j := rfl

@[simp] theorem ex25Sigma_apply_zero_zero (M : Ex25Ring) : (ex25Sigma M).1 0 0 = M.1 0 0 := by
  simp [ex25Sigma_def]

@[simp] theorem ex25Sigma_apply_zero_one (M : Ex25Ring) : (ex25Sigma M).1 0 1 = -M.1 0 1 := by
  simp [ex25Sigma_def]

@[simp] theorem ex25Sigma_apply_one_zero (M : Ex25Ring) : (ex25Sigma M).1 1 0 = 0 := by
  obtain ⟨hup, _⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp M.2
  have h10 : M.1 1 0 = 0 := hup (by decide : (0 : Fin 2) < 1); simp [ex25Sigma_def, h10]

@[simp] theorem ex25Sigma_apply_one_one (M : Ex25Ring) : (ex25Sigma M).1 1 1 = M.1 0 0 := by
  obtain ⟨_, hdiag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp M.2
  simp [ex25Sigma_def, hdiag 1 0]

private theorem zmod4_mul_flip_iff :
    ∀ a b c d : ZMod 4, (a * c = 0 ∧ a * d + b * c = 0) ↔ (a * c = 0 ∧ a * (-d) + b * c = 0) := by
  decide

private theorem ex25Ring_eq_zero_iff (M : Ex25Ring) : M = 0 ↔ M.1 0 0 = 0 ∧ M.1 0 1 = 0 := by
  obtain ⟨hup, hdiag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp M.2
  have h10 : M.1 1 0 = 0 := hup (by decide : (0 : Fin 2) < 1)
  refine ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun ⟨h00, h01⟩ ↦ ?_⟩
  exact Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hdiag 1 0]

/-- **Example 2.5** (`arXiv:1503.03461v3`, lines 130–152): `Ex25Ring` is
nontrivial, abelian, idempotent reflexive, `ex25Sigma`-compatible, and `ex25Sigma`-idempotent
reflexive. -/
theorem example_2_5 :
    Nontrivial Ex25Ring ∧ Ring.IsIdempotentCentral Ex25Ring ∧ Ring.IsIdempotentReflexive Ex25Ring ∧
      IsSigmaCompatible ex25Sigma ∧ IsSigmaIdempotentReflexive ex25Sigma := by
  have hcompat : IsSigmaCompatible ex25Sigma := by
    refine isSigmaCompatible_iff.mpr fun A B ↦ ?_
    obtain ⟨hAup, hAdiag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp A.2
    obtain ⟨hBup, hBdiag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp B.2
    have hB10 : B.1 1 0 = 0 := hBup (by decide : (0 : Fin 2) < 1)
    rw [ex25Ring_eq_zero_iff (A * B), ex25Ring_eq_zero_iff (A * ex25Sigma B)]
    simp only [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hB10, hBdiag 1 0,
      ex25Sigma_apply_zero_zero, ex25Sigma_apply_zero_one, ex25Sigma_apply_one_zero,
      ex25Sigma_apply_one_one, mul_zero, add_zero]
    exact zmod4_mul_flip_iff (A.1 0 0) (A.1 0 1) (B.1 0 0) (B.1 0 1)
  have hab : IsSigmaAbelian ex25Sigma := isSigmaAbelian_iff.mpr ⟨inferInstance, hcompat⟩
  exact ⟨⟨⟨0, 1, Subtype.coe_ne_coe.mp (by decide : (0 : Matrix (Fin 2) (Fin 2) (ZMod 4)) ≠ 1)⟩⟩,
    inferInstance, inferInstance, hcompat, hab.isSigmaIdempotentReflexive⟩

end Example25

/-! ### 2. Example 3.1 (`main.tex`, lines 167–183) -/

section Example31

/-- The matrix unit `E₀₀` in `Matrix.upperTriangularSubring (Fin 2) F`. -/
@[expose] def ex31E00 (F : Type*) [Ring F] : Matrix.upperTriangularSubring (Fin 2) F :=
  ⟨Matrix.single 0 0 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩

/-- The matrix unit `E₀₁` in `Matrix.upperTriangularSubring (Fin 2) F`. -/
@[expose] def ex31E01 (F : Type*) [Ring F] : Matrix.upperTriangularSubring (Fin 2) F :=
  ⟨Matrix.single 0 1 1, Matrix.single_mem_upperTriangularSubring (by decide) 1⟩

/-- The non-constant idempotent `e = E₀₀ + E₀₁ x` in `(T₂(F))[x]` (`arXiv:1503.03461v3`,
Example 3.1, lines 174–182). -/
@[expose] noncomputable def ex31Idem (F : Type*) [Ring F] :
    Polynomial (Matrix.upperTriangularSubring (Fin 2) F) :=
  Polynomial.C (ex31E00 F) + Polynomial.C (ex31E01 F) * Polynomial.X

/-- **Example 3.1** (`arXiv:1503.03461v3`, lines 167–183): over any nontrivial ring `F` (in
particular any field), `e = E₀₀ + E₀₁ x` is an idempotent in `(T₂(F))[x]` not lying in the
image of `Polynomial.C`. -/
theorem example_3_1 (F : Type*) [Ring F] [Nontrivial F] :
    IsIdempotentElem (ex31Idem F) ∧ ex31Idem F ∉ Set.range Polynomial.C := by
  have h00_00 : ex31E00 F * ex31E00 F = ex31E00 F := Subtype.ext <| by
    change Matrix.single (0 : Fin 2) 0 (1 : F) * Matrix.single 0 0 1 = Matrix.single 0 0 1; simp
  have h00_01 : ex31E00 F * ex31E01 F = ex31E01 F := Subtype.ext <| by
    change Matrix.single (0 : Fin 2) 0 (1 : F) * Matrix.single 0 1 1 = Matrix.single 0 1 1; simp
  have h01_00 : ex31E01 F * ex31E00 F = 0 := Subtype.ext <| by
    change Matrix.single (0 : Fin 2) 1 (1 : F) * Matrix.single 0 0 1 = 0; simp
  have h01_01 : ex31E01 F * ex31E01 F = 0 := Subtype.ext <| by
    change Matrix.single (0 : Fin 2) 1 (1 : F) * Matrix.single 0 1 1 = 0; simp
  refine ⟨?_, ?_⟩
  · change ex31Idem F * ex31Idem F = ex31Idem F
    dsimp only [ex31Idem]
    rw [add_mul, mul_add, mul_add, ← Polynomial.C_mul, h00_00, ← mul_assoc, ← Polynomial.C_mul,
      h00_01, mul_assoc (Polynomial.C (ex31E01 F)) Polynomial.X, Polynomial.X_mul_C, ← mul_assoc,
      ← Polynomial.C_mul, h01_00, map_zero, zero_mul, zero_add, mul_assoc,
      ← mul_assoc Polynomial.X, Polynomial.X_mul_C, ← mul_assoc (Polynomial.C (ex31E01 F)),
      ← mul_assoc (Polynomial.C (ex31E01 F)), ← Polynomial.C_mul, h01_01, map_zero, zero_mul,
      zero_mul, add_zero]
  · rintro ⟨r, hr⟩
    have hc1 := congrArg (fun p : Polynomial (Matrix.upperTriangularSubring (Fin 2) F) ↦
      (p.coeff 1).1 0 1) hr
    simp [ex31Idem, ex31E01] at hc1

end Example31

/-! ### 3. Example 3.5 (`main.tex`, lines 212–263) -/

section Example35

/-- Block-diagonal matrix `diag([[a, b], [0, a]], [[u, v], [0, u]])` for Example 3.5
(`arXiv:1503.03461v3`, lines 213–220; cf. Agayev–Harmanci–Halicioglu 2009, Example 2.17). -/
@[expose] def ex35Mat {F : Type*} [Field F] (a b u v : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j : Fin 4 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 1 => a | 2, 2 => u | 2, 3 => v | 3, 3 => u | _, _ => 0

private theorem ex35Mat_mul {F : Type*} [Field F] (a₁ b₁ u₁ v₁ a₂ b₂ u₂ v₂ : F) :
    ex35Mat a₁ b₁ u₁ v₁ * ex35Mat a₂ b₂ u₂ v₂ =
      ex35Mat (a₁ * a₂) (a₁ * b₂ + b₁ * a₂) (u₁ * u₂) (u₁ * v₂ + v₁ * u₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex35Mat, Matrix.mul_apply, Fin.sum_univ_four]

private theorem eq_ex35Mat_of_entries {F : Type*} [Field F] {M : Matrix (Fin 4) (Fin 4) F}
    (h01 : M 0 0 = M 1 1) (h23 : M 2 2 = M 3 3) (h10 : M 1 0 = 0) (h32 : M 3 2 = 0)
    (hblk : ∀ i j : Fin 4, (i < 2 ↔ 2 ≤ j) → M i j = 0) :
    M = ex35Mat (M 0 0) (M 0 1) (M 2 2) (M 2 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex35Mat, h01, h23, h10, h32,
      hblk 0 2 (by decide), hblk 0 3 (by decide), hblk 1 2 (by decide), hblk 1 3 (by decide),
      hblk 2 0 (by decide), hblk 2 1 (by decide), hblk 3 0 (by decide), hblk 3 1 (by decide)]

/-- Membership proof for `ex35Mat a b u v` in `Ex35Ring F`. -/
theorem ex35Mat_mem {F : Type*} [Field F] (a b u v : F) :
    ex35Mat a b u v 0 0 = ex35Mat a b u v 1 1 ∧
      ex35Mat a b u v 2 2 = ex35Mat a b u v 3 3 ∧
      ex35Mat a b u v 1 0 = 0 ∧ ex35Mat a b u v 3 2 = 0 ∧
      ∀ i j : Fin 4, (i < 2 ↔ 2 ≤ j) → ex35Mat a b u v i j = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;> rfl

/-- The subring of `Matrix (Fin 4) (Fin 4) F` for Example 3.5 consisting of
block-diagonal `2 × 2` constant-diagonal upper-triangular matrices
`diag([[a, b], [0, a]], [[u, v], [0, u]])`. -/
@[expose] def Ex35Ring (F : Type*) [Field F] : Subring (Matrix (Fin 4) (Fin 4) F) where
  carrier := {M | M 0 0 = M 1 1 ∧ M 2 2 = M 3 3 ∧ M 1 0 = 0 ∧ M 3 2 = 0 ∧
    ∀ i j : Fin 4, (i < 2 ↔ 2 ≤ j) → M i j = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA0, hA2, hA10, hA32, hAblk⟩; rcases hB with ⟨hB0, hB2, hB10, hB32, hBblk⟩
    rw [eq_ex35Mat_of_entries hA0 hA2 hA10 hA32 hAblk,
      eq_ex35Mat_of_entries hB0 hB2 hB10 hB32 hBblk, ex35Mat_mul]
    exact ex35Mat_mem _ _ _ _
  zero_mem' := ⟨rfl, rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hA0, hA2, hA10, hA32, hAblk⟩; rcases hB with ⟨hB0, hB2, hB10, hB32, hBblk⟩
    exact ⟨by simp [hA0, hB0], by simp [hA2, hB2], by simp [hA10, hB10], by simp [hA32, hB32],
      fun i j hij ↦ by simp [hAblk i j hij, hBblk i j hij]⟩
  neg_mem' {A} hA := by
    rcases hA with ⟨hA0, hA2, hA10, hA32, hAblk⟩
    exact ⟨by simp [hA0], by simp [hA2], by simp [hA10], by simp [hA32],
      fun i j hij ↦ by simp [hAblk i j hij]⟩

/-- Constructor for elements of `Ex35Ring F`. -/
@[expose] def ex35Elem {F : Type*} [Field F] (a b u v : F) : Ex35Ring F :=
  ⟨ex35Mat a b u v, ex35Mat_mem a b u v⟩

/-- The block-swap ring endomorphism on `Ex35Ring F` exchanging `(a, b)` and `(u, v)`. -/
@[expose] def ex35Sigma (F : Type*) [Field F] : Ex35Ring F →+* Ex35Ring F where
  toFun M := ex35Elem (M.1 2 2) (M.1 2 3) (M.1 0 0) (M.1 0 1)
  map_one' := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex35Elem, ex35Mat]
  map_mul' A B := by
    rcases A.2 with ⟨hA0, hA2, hA10, hA32, hAblk⟩; rcases B.2 with ⟨hB0, hB2, hB10, hB32, hBblk⟩
    have hA := eq_ex35Mat_of_entries hA0 hA2 hA10 hA32 hAblk
    have hB := eq_ex35Mat_of_entries hB0 hB2 hB10 hB32 hBblk
    apply Subtype.ext; simp only [ex35Elem, Subring.coe_mul]
    rw [ex35Mat_mul, hA, hB, ex35Mat_mul]; rfl
  map_zero' := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex35Elem, ex35Mat]
  map_add' A B := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex35Elem, ex35Mat]

@[simp] theorem ex35Sigma_apply (F : Type*) [Field F] (a b u v : F) :
    ex35Sigma F (ex35Elem a b u v) = ex35Elem u v a b := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [ex35Sigma, ex35Elem, ex35Mat]

private def ex35RingEquiv (F : Type*) [Field F] :
    Ex35Ring F ≃+*
      Matrix.constDiagUpperTriangularSubring 2 F × Matrix.constDiagUpperTriangularSubring 2 F where
  toFun M :=
    (⟨Matrix.of fun i j : Fin 2 ↦ M.1 (i.castAdd 2) (j.castAdd 2),
      Matrix.mem_constDiagUpperTriangularSubring.mpr
        ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; exact M.2.2.2.1,
         fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M.2.1]⟩⟩,
     ⟨Matrix.of fun i j : Fin 2 ↦ M.1 (i.natAdd 2) (j.natAdd 2),
      Matrix.mem_constDiagUpperTriangularSubring.mpr
        ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij; exact M.2.2.2.2.1,
         fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M.2.2.1]⟩⟩)
  invFun P := ex35Elem (P.1.1 0 0) (P.1.1 0 1) (P.2.1 0 0) (P.2.1 0 1)
  left_inv M := by
    rcases M.2 with ⟨h0, h2, h10, h32, hblk⟩
    exact Subtype.ext <| (eq_ex35Mat_of_entries h0 h2 h10 h32 hblk).symm
  right_inv P := by
    obtain ⟨P₁, P₂⟩ := P
    obtain ⟨h1up, h1diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp P₁.2
    obtain ⟨h2up, h2diag⟩ := Matrix.mem_constDiagUpperTriangularSubring.mp P₂.2
    refine Prod.ext (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
      (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
    · fin_cases i <;> fin_cases j <;>
        simp [ex35Elem, ex35Mat, h1up (by decide : (0 : Fin 2) < 1), h1diag 1 0]
    · fin_cases i <;> fin_cases j <;>
        simp [ex35Elem, ex35Mat, h2up (by decide : (0 : Fin 2) < 1), h2diag 1 0]
  map_mul' A B := by
    rcases A.2 with ⟨hA0, hA2, hA10, hA32, hAblk⟩; rcases B.2 with ⟨hB0, hB2, hB10, hB32, hBblk⟩
    have hA := eq_ex35Mat_of_entries hA0 hA2 hA10 hA32 hAblk
    have hB := eq_ex35Mat_of_entries hB0 hB2 hB10 hB32 hBblk
    refine Prod.ext (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
      (Subtype.ext <| Matrix.ext fun i j ↦ ?_)
    · dsimp only [Subring.coe_mul, Prod.fst_mul]; rw [hA, hB]
      fin_cases i <;> fin_cases j <;>
        simp [ex35Mat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    · dsimp only [Subring.coe_mul, Prod.snd_mul]; rw [hA, hB]
      fin_cases i <;> fin_cases j <;>
        simp [ex35Mat, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  map_add' A B :=
    Prod.ext (Subtype.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
      (Subtype.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

private theorem ex35Elem_mul {F : Type*} [Field F] (a₁ b₁ u₁ v₁ a₂ b₂ u₂ v₂ : F) :
    ex35Elem a₁ b₁ u₁ v₁ * ex35Elem a₂ b₂ u₂ v₂ =
      ex35Elem (a₁ * a₂) (a₁ * b₂ + b₁ * a₂) (u₁ * u₂) (u₁ * v₂ + v₁ * u₂) :=
  Subtype.ext (ex35Mat_mul a₁ b₁ u₁ v₁ a₂ b₂ u₂ v₂)

/-- **Example 3.5** (`arXiv:1503.03461v3`, lines 212–263): over any field `F`, `Ex35Ring F` is
nontrivial and abelian, `SkewPoly (ex35Sigma F)` is not abelian, the idempotent `e₁ = diag(I₂, 0)`
is not fixed by `ex35Sigma F`, and condition `(C_σ)` fails. -/
theorem example_3_5 (F : Type*) [Field F] :
    Nontrivial (Ex35Ring F) ∧ Ring.IsIdempotentCentral (Ex35Ring F) ∧
      ¬ Ring.IsIdempotentCentral (SkewPoly (ex35Sigma F)) ∧
      (∃ e : Ex35Ring F, IsIdempotentElem e ∧ ex35Sigma F e ≠ e) ∧
      ¬ IsConditionC (ex35Sigma F) := by
  have hab : Ring.IsIdempotentCentral (Ex35Ring F) :=
    (ex35RingEquiv F).isIdempotentCentral_iff.mpr inferInstance
  let e₁ : Ex35Ring F := ex35Elem 1 0 0 0
  let e₂ : Ex35Ring F := ex35Elem 0 0 1 0
  have he₁_sq : e₁ * e₁ = e₁ := by simp [e₁, ex35Elem_mul]
  have he₂_sq : e₂ * e₂ = e₂ := by simp [e₂, ex35Elem_mul]
  have he₁₂ : e₁ * e₂ = 0 := by
    rw [ex35Elem_mul]; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [ex35Elem, ex35Mat]
  have he₂₁ : e₂ * e₁ = 0 := by
    rw [ex35Elem_mul]; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [ex35Elem, ex35Mat]
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by
    have h22 := congrFun (congrFun (congrArg Subtype.val h) 2) 2
    simp [e₂, ex35Elem, ex35Mat] at h22
  have he₁_not_fix : ex35Sigma F e₁ ≠ e₁ := by
    rw [ex35Sigma_apply]; intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp [e₁, ex35Elem, ex35Mat] at h00
  obtain ⟨hp_idem, hcomm_l, hcomm_r⟩ := orthogonal_swap_skewPoly_idempotent
    (ex35Sigma F) he₁_sq he₂_sq he₁₂ he₂₁
    (ex35Sigma_apply F 1 0 0 0) (ex35Sigma_apply F 0 0 1 0)
  have hnot_ab : ¬ Ring.IsIdempotentCentral (SkewPoly (ex35Sigma F)) := by
    intro hcent
    have hc := (hcent.commute_of_isIdempotentElem hp_idem (TauCeti.OreExtension.C e₂)).eq
    rw [hcomm_l, hcomm_r] at hc
    have hc1 := congrArg (fun q : SkewPoly (ex35Sigma F) ↦ q.coeff 1) hc
    simp at hc1; exact he₂_ne hc1.symm
  exact ⟨inferInstance, hab, hnot_ab, ⟨e₁, he₁_sq, he₁_not_fix⟩,
    fun hC ↦ he₁_not_fix (hC.map_idempotent he₁_sq)⟩

end Example35

/-! ### 4. Example 3.6 (`main.tex`, lines 265–266) -/

section Example36

/-- The coordinate-swap automorphism `σ(a, b) = (b, a)` on `ZMod 2 × ZMod 2`
(`arXiv:1503.03461v3`, Example 3.6, line 265). -/
@[expose] def ex36Sigma : (ZMod 2 × ZMod 2) →+* (ZMod 2 × ZMod 2) :=
  (RingEquiv.prodComm : ZMod 2 × ZMod 2 ≃+* ZMod 2 × ZMod 2).toRingHom

/-- Definitional unfolding of `ex36Sigma`. -/
theorem ex36Sigma_def :
    ex36Sigma = (RingEquiv.prodComm : ZMod 2 × ZMod 2 ≃+* ZMod 2 × ZMod 2).toRingHom := rfl

@[simp] theorem ex36Sigma_apply (p : ZMod 2 × ZMod 2) : ex36Sigma p = (p.2, p.1) := rfl

/-- **Example 3.6** (`arXiv:1503.03461v3`, lines 265–266): for `R = ℤ/2ℤ × ℤ/2ℤ` with coordinate
swap `σ`, `R` is abelian, `e = (1, 0) + (0, 1)x ∈ Id(R[x; σ])` fails to commute with `(0, 1)` (so
`R[x; σ]` is not abelian), and `R` fails condition `(C_σ)`. -/
theorem example_3_6 :
    Ring.IsIdempotentCentral (ZMod 2 × ZMod 2) ∧
      (let e : SkewPoly ex36Sigma :=
        TauCeti.OreExtension.C ((1 : ZMod 2), (0 : ZMod 2)) +
          TauCeti.OreExtension.C ((0 : ZMod 2), (1 : ZMod 2)) * TauCeti.OreExtension.X
       IsIdempotentElem e ∧
        TauCeti.OreExtension.C ((0 : ZMod 2), (1 : ZMod 2)) * e ≠
          e * TauCeti.OreExtension.C ((0 : ZMod 2), (1 : ZMod 2))) ∧
      ¬ Ring.IsIdempotentCentral (SkewPoly ex36Sigma) ∧
      ¬ IsConditionC ex36Sigma := by
  obtain ⟨hp_idem, hcomm_l, hcomm_r⟩ := orthogonal_swap_skewPoly_idempotent ex36Sigma
    (by decide : ((1 : ZMod 2), (0 : ZMod 2)) * (1, 0) = (1, 0))
    (by decide : ((0 : ZMod 2), (1 : ZMod 2)) * (0, 1) = (0, 1))
    (by decide : ((1 : ZMod 2), (0 : ZMod 2)) * (0, 1) = 0)
    (by decide : ((0 : ZMod 2), (1 : ZMod 2)) * (1, 0) = 0)
    rfl rfl
  have hne : (TauCeti.OreExtension.C (0, 1) : SkewPoly ex36Sigma) *
      (TauCeti.OreExtension.C (1, 0) + TauCeti.OreExtension.C (0, 1) * TauCeti.OreExtension.X) ≠
      (TauCeti.OreExtension.C (1, 0) + TauCeti.OreExtension.C (0, 1) * TauCeti.OreExtension.X) *
        (TauCeti.OreExtension.C (0, 1) : SkewPoly ex36Sigma) := by
    rw [hcomm_l, hcomm_r]; intro h
    have hc1 := congrArg (fun q : SkewPoly ex36Sigma ↦ q.coeff 1) h; simp at hc1
  have hnot_ab : ¬ Ring.IsIdempotentCentral (SkewPoly ex36Sigma) := fun hcent ↦
    hne (hcent.commute_of_isIdempotentElem hp_idem
      (TauCeti.OreExtension.C (0, 1) : SkewPoly ex36Sigma)).symm.eq
  have hnotC : ¬ IsConditionC ex36Sigma := by
    intro hC
    have h0 : ((0 : ZMod 2), (1 : ZMod 2)) * ex36Sigma (0, 1) = 0 := by decide
    exact absurd (isConditionC_iff.mp hC _ _ h0) (by decide)
  exact ⟨inferInstance, ⟨hp_idem, hne⟩, hnot_ab, hnotC⟩

end Example36

/-! ### 5. Example 3.11 (`main.tex`, lines 294–298) -/

section Example311

/-- The evaluation-at-zero endomorphism `σ(f(t)) = f(0)` on `Polynomial K`
(`arXiv:1503.03461v3`, Example 3.11, lines 294–296). -/
@[expose] noncomputable def ex311Sigma (K : Type*) [Field K] : Polynomial K →+* Polynomial K :=
  Polynomial.C.comp (Polynomial.evalRingHom 0)

/-- Definitional unfolding of `ex311Sigma`. -/
theorem ex311Sigma_def (K : Type*) [Field K] :
    ex311Sigma K = Polynomial.C.comp (Polynomial.evalRingHom 0) := rfl

@[simp] theorem ex311Sigma_apply (K : Type*) [Field K] (f : Polynomial K) :
    ex311Sigma K f = Polynomial.C (f.eval 0) := rfl

/-- **Example 3.11** (`arXiv:1503.03461v3`, lines 294–298): over any field `K`,
`K[t]` is abelian but neither `σ`-compatible nor `σ`-abelian for `σ(f(t)) = f(0)`, while
`Id(K[t]) = {0, 1}` forces `Id(K[t][x; σ]) = {0, 1}`, so `K[t][x; σ]` is abelian. -/
theorem example_3_11 (K : Type*) [Field K] :
    Ring.IsIdempotentCentral (Polynomial K) ∧ ¬ IsSigmaCompatible (ex311Sigma K) ∧
      ¬ IsSigmaAbelian (ex311Sigma K) ∧ (∀ e : Polynomial K, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      (∀ e : SkewPoly (ex311Sigma K), IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      Ring.IsIdempotentCentral (SkewPoly (ex311Sigma K)) := by
  have hnot_compat : ¬ IsSigmaCompatible (ex311Sigma K) := by
    intro hcompat
    have h0 : (1 : Polynomial K) * ex311Sigma K Polynomial.X = 0 := by simp
    have h1 : (1 : Polynomial K) * Polynomial.X = 0 :=
      (isSigmaCompatible_iff.mp hcompat 1 Polynomial.X).mpr h0
    simp at h1
  have hidem_K : ∀ e : Polynomial K, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he ↦ by
    rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, he.eq, sub_self] : e * (e - 1) = 0) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hidem_skew : ∀ e : SkewPoly (ex311Sigma K), IsIdempotentElem e → e = 0 ∨ e = 1 :=
    fun _ he ↦ isIdempotentElem_skewPoly_eq_zero_or_one (ex311Sigma K) hidem_K he
  exact ⟨inferInstance, hnot_compat, fun h ↦ hnot_compat (isSigmaAbelian_iff.mp h).2,
    hidem_K, hidem_skew, isIdempotentCentral_of_isIdempotentElem_eq_zero_or_one hidem_skew⟩

end Example311

end Papers.arxiv_1503_03461
