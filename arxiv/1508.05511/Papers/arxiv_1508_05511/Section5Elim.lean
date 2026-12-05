module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, Dorin Popescu, "A method to
   compute the General Neron Desingularization in the frame of one dimensional local domains",
   arXiv:1508.05511, https://arxiv.org/abs/1508.05511. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_1508_05511.ExampleKernels
public import Papers.arxiv_1508_05511.Examples
public import Papers.arxiv_1508_05511.JacobianTaylor

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.FinCases

/-!
# Section 5 Elimination Isomorphisms and Taylor Evaluation Helpers (`arXiv:1508.05511` `v1`)

Provides the common elimination isomorphisms and quadratic-remainder evaluation helpers used by the
Section 5 worked examples (`main.tex:637-1033`):

* `sec5_linearElimAlgEquiv`, `algEquiv_localizationAway`, `mvPolynomial_fin4_elim03_equiv`,
  `rename_inl_ideal_le_of_s_one`: `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)` (`main.tex:732, 891, 994`),
  localization invariance, and elimination of zeroed variables `T₁, T₄`.
* `quadTrunc_add`, `quadTrunc_of_totalDegree_le_one`, `quadTrunc_monomial`,
  `totalDegree_linear_form`: algebraic decomposition helpers for `taylorScaledQuadRemainder`.
* `cuspTargetToPS`, `cuspPowerSeries_x2_pow_ne_zero`, `algebraMap_ex4Target_x2_pow_ne_zero`,
  `ex4Target_x2_pow_mul_algebraMap_ne_zero`: nonvanishing lemmas in `ex4TargetRing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section GeneralSection5Elimination

/-- Over any commutative ring `D`, when `h_k = s Y_k - p_k(T)` with `IsUnit s`, eliminating
`Y_k ↦ s⁻¹ p_k(T)` gives `D[Y, T] / (h, g) ≃ₐ[D] D[T] / (g)` (`main.tex:732, 891, 994`). -/
noncomputable def sec5_linearElimAlgEquiv {D : Type*} [CommRing D] {n r : ℕ}
    (s : D) (hs : IsUnit s) (p : Fin n → MvPolynomial (Fin n) D)
    (g : Fin r → MvPolynomial (Fin n) D) :
    (MvPolynomial (Fin n ⊕ Fin n) D ⧸
      Ideal.span (Set.range (Sum.elim (fun k ↦ C s * X (Sum.inl k) - rename Sum.inr (p k))
        (fun i ↦ rename Sum.inr (g i))))) ≃ₐ[D]
      (MvPolynomial (Fin n) D ⧸ Ideal.span (Set.range g)) := by
  let h : Fin n → MvPolynomial (Fin n ⊕ Fin n) D :=
    fun k ↦ C s * X (Sum.inl k) - rename Sum.inr (p k)
  let I_hg : Ideal (MvPolynomial (Fin n ⊕ Fin n) D) :=
    Ideal.span (Set.range (Sum.elim h fun i ↦ rename Sum.inr (g i)))
  let I_g : Ideal (MvPolynomial (Fin n) D) := Ideal.span (Set.range g)
  let Q_hg := MvPolynomial (Fin n ⊕ Fin n) D ⧸ I_hg
  let Q_g := MvPolynomial (Fin n) D ⧸ I_g
  let mkG : MvPolynomial (Fin n) D →ₐ[D] Q_g := Ideal.Quotient.mkₐ D I_g
  let mkHG : MvPolynomial (Fin n ⊕ Fin n) D →ₐ[D] Q_hg := Ideal.Quotient.mkₐ D I_hg
  let Φ₀ : MvPolynomial (Fin n ⊕ Fin n) D →ₐ[D] Q_g :=
    aeval (Sum.elim (fun k ↦ algebraMap D Q_g (↑hs.unit⁻¹) * mkG (p k)) fun j ↦ mkG (X j))
  have hΦ₀_inr : ∀ q : MvPolynomial (Fin n) D, Φ₀ (rename Sum.inr q) = mkG q := fun q ↦ by
    have hcomp : Φ₀.comp (rename Sum.inr) = mkG := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      change Φ₀ (rename Sum.inr (X j)) = mkG (X j)
      simp [Φ₀]
    exact AlgHom.congr_fun hcomp q
  have hΦ₀_ker : ∀ z ∈ I_hg, Φ₀ z = 0 := by
    have hle : I_hg ≤ RingHom.ker Φ₀.toRingHom := by
      rw [Ideal.span_le, Set.range_subset_iff]
      rintro (k | i)
      · change Φ₀ (C s * X (Sum.inl k) - rename Sum.inr (p k)) = 0
        rw [map_sub, map_mul, aeval_C, hΦ₀_inr]
        have hX : Φ₀ (X (Sum.inl k)) = algebraMap D Q_g (↑hs.unit⁻¹) * mkG (p k) := by
          simp [Φ₀]
        rw [hX, ← mul_assoc, ← map_mul, hs.mul_val_inv, map_one, one_mul, sub_self]
      · change Φ₀ (rename Sum.inr (g i)) = 0
        rw [hΦ₀_inr]; change Ideal.Quotient.mk I_g (g i) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    exact fun z hz ↦ hle hz
  let Φ : Q_hg →ₐ[D] Q_g := Ideal.Quotient.liftₐ I_hg Φ₀ hΦ₀_ker
  let Ψ₀ : MvPolynomial (Fin n) D →ₐ[D] Q_hg := mkHG.comp (rename Sum.inr)
  have hΨ₀_ker : ∀ q ∈ I_g, Ψ₀ q = 0 := by
    have hle : I_g ≤ RingHom.ker Ψ₀.toRingHom := by
      rw [Ideal.span_le, Set.range_subset_iff]
      intro i; change Ideal.Quotient.mk I_hg (rename Sum.inr (g i)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inr i, rfl⟩)
    exact fun q hq ↦ hle hq
  let Ψ : Q_g →ₐ[D] Q_hg := Ideal.Quotient.liftₐ I_g Ψ₀ hΨ₀_ker
  have hΦΨ : Φ.comp Ψ = AlgHom.id D Q_g := by
    refine Ideal.Quotient.algHom_ext D (MvPolynomial.algHom_ext fun j ↦ ?_)
    change Φ (Ψ (mkG (X j))) = mkG (X j)
    have hΨj : Ψ (mkG (X j)) = mkHG (rename Sum.inr (X j)) := rfl
    rw [hΨj]; change Φ₀ (rename Sum.inr (X j)) = _; exact hΦ₀_inr (X j)
  have hΨΦ : Ψ.comp Φ = AlgHom.id D Q_hg := by
    refine Ideal.Quotient.algHom_ext D (MvPolynomial.algHom_ext fun a ↦ ?_)
    rcases a with k | j
    · change Ψ (Φ (mkHG (X (Sum.inl k)))) = mkHG (X (Sum.inl k))
      have hΦk : Φ (mkHG (X (Sum.inl k))) =
          algebraMap D Q_g (↑hs.unit⁻¹) * mkG (p k) := by
        change Φ₀ (X (Sum.inl k)) = _; simp [Φ₀]
      rw [hΦk, map_mul, Ψ.commutes]
      have hrel : algebraMap D Q_hg s * mkHG (X (Sum.inl k)) = mkHG (rename Sum.inr (p k)) := by
        rw [← sub_eq_zero]
        have hs' : algebraMap D Q_hg s = mkHG (C s) := by
          dsimp only [Q_hg, mkHG]
          rw [← (Ideal.Quotient.mkₐ D I_hg).commutes s]
          simp [algebraMap_eq]
        rw [hs', ← map_mul, ← map_sub]
        change Ideal.Quotient.mk I_hg (h k) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Sum.inl k, rfl⟩)
      have hΨp : Ψ (mkG (p k)) = mkHG (rename Sum.inr (p k)) := rfl
      rw [hΨp, ← hrel, ← mul_assoc, ← map_mul, hs.val_inv_mul, map_one, one_mul]
    · change Ψ (Φ (mkHG (X (Sum.inr j)))) = mkHG (X (Sum.inr j))
      have hΦj : Φ (mkHG (X (Sum.inr j))) = mkG (X j) := by
        change Φ₀ (X (Sum.inr j)) = _; simp [Φ₀]
      rw [hΦj]; change mkHG (rename Sum.inr (X j)) = _; simp [mkHG]
  exact AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ

/-- Lifting any `D`-algebra equivalence `e : A₁ ≃ₐ[D] A₂` to
`Localization.Away u ≃ₐ[D] Localization.Away (e u)` (`main.tex:732, 994`). -/
noncomputable def algEquiv_localizationAway {D A₁ A₂ : Type*} [CommRing D] [CommRing A₁]
    [CommRing A₂] [Algebra D A₁] [Algebra D A₂] (e : A₁ ≃ₐ[D] A₂) (u : A₁) :
    Localization.Away u ≃ₐ[D] Localization.Away (e u) := by
  have hu₁ : IsUnit (((algebraMap A₂ (Localization.Away (e u))).comp e.toRingHom) u) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (e u)
  have hu₂ : IsUnit (((algebraMap A₁ (Localization.Away u)).comp e.symm.toRingHom) (e u)) := by
    simpa [e.symm_apply_apply] using IsLocalization.Away.algebraMap_isUnit u
  let φ_hom : Localization.Away u →+* Localization.Away (e u) :=
    IsLocalization.Away.lift u hu₁
  let ψ_hom : Localization.Away (e u) →+* Localization.Away u :=
    IsLocalization.Away.lift (e u) hu₂
  let φ : Localization.Away u →ₐ[D] Localization.Away (e u) :=
    { toRingHom := φ_hom
      commutes' := fun d ↦ by
        rw [IsScalarTower.algebraMap_apply D A₁ (Localization.Away u),
          IsScalarTower.algebraMap_apply D A₂ (Localization.Away (e u))]
        change φ_hom (algebraMap A₁ _ (algebraMap D A₁ d)) = _
        dsimp only [φ_hom]
        rw [IsLocalization.Away.lift_eq]
        simp }
  let ψ : Localization.Away (e u) →ₐ[D] Localization.Away u :=
    { toRingHom := ψ_hom
      commutes' := fun d ↦ by
        rw [IsScalarTower.algebraMap_apply D A₂ (Localization.Away (e u)),
          IsScalarTower.algebraMap_apply D A₁ (Localization.Away u)]
        change ψ_hom (algebraMap A₂ _ (algebraMap D A₂ d)) = _
        dsimp only [ψ_hom]
        rw [IsLocalization.Away.lift_eq]
        simp }
  have h1 : φ.comp ψ = AlgHom.id D (Localization.Away (e u)) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers (e u))
    ext x
    change φ_hom (ψ_hom (algebraMap A₂ _ x)) = algebraMap A₂ _ x
    have hx : ψ_hom (algebraMap A₂ _ x) = algebraMap A₁ (Localization.Away u) (e.symm x) := by
      dsimp only [ψ_hom]; rw [IsLocalization.Away.lift_eq]; rfl
    rw [hx]
    dsimp only [φ_hom]; rw [IsLocalization.Away.lift_eq]; simp
  have h2 : ψ.comp φ = AlgHom.id D (Localization.Away u) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (.powers u)
    ext x
    change ψ_hom (φ_hom (algebraMap A₁ _ x)) = algebraMap A₁ _ x
    have hx : φ_hom (algebraMap A₁ _ x) = algebraMap A₂ (Localization.Away (e u)) (e x) := by
      dsimp only [φ_hom]; rw [IsLocalization.Away.lift_eq]; rfl
    rw [hx]
    dsimp only [ψ_hom]; rw [IsLocalization.Away.lift_eq]; simp
  exact AlgEquiv.ofAlgHom φ ψ h1 h2

/-- Quotienting `D[T₁, T₂, T₃, T₄]` by `(u₀ T₁, u₃ T₄)` for units `u₀, u₃` yields the free
polynomial algebra `D[T₂, T₃]` (`main.tex:891` corrected). -/
noncomputable def mvPolynomial_fin4_elim03_equiv {D : Type*} [CommRing D] {u₀ u₃ : D}
    (hu₀ : IsUnit u₀) (hu₃ : IsUnit u₃) :
    (MvPolynomial (Fin 4) D ⧸ Ideal.span ({C u₀ * X 0, C u₃ * X 3} :
      Set (MvPolynomial (Fin 4) D))) ≃ₐ[D] MvPolynomial (Fin 2) D := by
  let J : Ideal (MvPolynomial (Fin 4) D) := Ideal.span {C u₀ * X 0, C u₃ * X 3}
  let Φ₀ : MvPolynomial (Fin 4) D →ₐ[D] MvPolynomial (Fin 2) D :=
    aeval ![0, X 0, X 1, 0]
  have hker : ∀ p ∈ J, Φ₀ p = 0 := by
    have hle : J ≤ RingHom.ker Φ₀.toRingHom := by
      rw [Ideal.span_le]
      rintro q (rfl | rfl) <;> simp [Φ₀]
    exact fun p hp ↦ hle hp
  let Φ : (MvPolynomial (Fin 4) D ⧸ J) →ₐ[D] MvPolynomial (Fin 2) D :=
    Ideal.Quotient.liftₐ J Φ₀ hker
  let Ψ : MvPolynomial (Fin 2) D →ₐ[D] (MvPolynomial (Fin 4) D ⧸ J) :=
    (Ideal.Quotient.mkₐ D J).comp (aeval ![X 1, X 2])
  have hX0 : Ideal.Quotient.mk J (X 0 : MvPolynomial (Fin 4) D) = 0 := by
    apply (IsUnit.map (algebraMap D (MvPolynomial (Fin 4) D ⧸ J)) hu₀).mul_right_eq_zero.mp
    rw [← (Ideal.Quotient.mkₐ D J).commutes u₀, Ideal.Quotient.mkₐ_eq_mk,
      algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl rfl)
  have hX3 : Ideal.Quotient.mk J (X 3 : MvPolynomial (Fin 4) D) = 0 := by
    apply (IsUnit.map (algebraMap D (MvPolynomial (Fin 4) D ⧸ J)) hu₃).mul_right_eq_zero.mp
    rw [← (Ideal.Quotient.mkₐ D J).commutes u₃, Ideal.Quotient.mkₐ_eq_mk,
      algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr rfl)
  refine AlgEquiv.ofAlgHom Φ Ψ (MvPolynomial.algHom_ext fun k ↦ ?_)
    (Ideal.Quotient.algHom_ext D (MvPolynomial.algHom_ext fun k ↦ ?_))
  · fin_cases k
    · change Φ (Ideal.Quotient.mkₐ D J (aeval ![X 1, X 2] (X 0))) = X 0
      rw [Ideal.Quotient.mkₐ_eq_mk, aeval_X, Matrix.cons_val_zero]
      change Φ₀ (X 1) = X 0; simp [Φ₀]
    · change Φ (Ideal.Quotient.mkₐ D J (aeval ![X 1, X 2] (X 1))) = X 1
      rw [Ideal.Quotient.mkₐ_eq_mk, aeval_X, Matrix.cons_val_one]
      change Φ₀ (X 2) = X 1; simp [Φ₀]
  · fin_cases k
    · change Ψ (Φ₀ (X 0)) = Ideal.Quotient.mk J (X 0); simp [Φ₀, hX0]
    · change Ψ (Φ₀ (X 1)) = Ideal.Quotient.mk J (X 1)
      have hv : Φ₀ (X 1) = X 0 := by simp [Φ₀]
      rw [hv]; simp [Ψ]
    · change Ψ (Φ₀ (X 2)) = Ideal.Quotient.mk J (X 2)
      have hv : Φ₀ (X 2) = X 1 := by simp [Φ₀]
      rw [hv]; simp [Ψ]
    · change Ψ (Φ₀ (X 3)) = Ideal.Quotient.mk J (X 3); simp [Φ₀, hX3]

/-- Congruence `I(Y) ⊆ (h, g)` whenever `s = 1` and `f_i(Y) - d² g_i(T) ∈ (h)`
(`main.tex:550, 732`). -/
theorem rename_inl_ideal_le_of_s_one {D : Type*} [CommRing D] {n r : ℕ}
    {I : Ideal (MvPolynomial (Fin n) D)} (f : Fin r → I)
    (hgen : Ideal.span (Set.range fun i ↦ (f i).1) = I)
    (d : D) (h : Fin n → MvPolynomial (Fin n ⊕ Fin n) D) (g : Fin r → MvPolynomial (Fin n) D)
    (hcong : ∀ i : Fin r,
      rename Sum.inl (f i).1 - C (d ^ 2) * rename Sum.inr (g i) ∈ Ideal.span (Set.range h)) :
    Ideal.map (rename Sum.inl) I ≤
      Ideal.span (Set.range (Sum.elim h fun i ↦ rename Sum.inr (g i))) := by
  let J := Ideal.span (Set.range (Sum.elim h fun i ↦ rename Sum.inr (g i)))
  rw [Ideal.map_le_iff_le_comap, ← hgen, Ideal.span_le, Set.range_subset_iff]
  intro i
  change rename Sum.inl (f i).1 ∈ J
  have h1 : rename Sum.inl (f i).1 - C (d ^ 2) * rename Sum.inr (g i) ∈ J :=
    Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩) (hcong i)
  have h2 : C (d ^ 2) * rename Sum.inr (g i) ∈ J :=
    J.mul_mem_left _ (Ideal.subset_span ⟨Sum.inr i, rfl⟩)
  simpa using J.add_mem h1 h2

end GeneralSection5Elimination

section TaylorQuadRemainderEval

/-- Quadratic-and-higher truncation sum on a Taylor-shifted polynomial `R ∈ D[T]`. -/
@[expose] noncomputable def taylorQuadTrunc {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (R : MvPolynomial (Fin n) D) : MvPolynomial (Fin n) D :=
  ∑ α ∈ R.support with 2 ≤ α.sum (fun _ m ↦ m),
    C (R.coeff α * s ^ (p - α.sum (fun _ m ↦ m)) * d ^ (α.sum (fun _ m ↦ m) - 2)) *
      ∏ k : Fin n, (∑ j : Fin n, C (G k j) * X j) ^ α k

/-- Rewrites `taylorScaledQuadRemainder` as `taylorQuadTrunc` applied to `taylor y' F`. -/
theorem taylorScaledQuadRemainder_eq_quadTrunc {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (y' : Fin n → D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (F : MvPolynomial (Fin n) D) :
    taylorScaledQuadRemainder s d y' G p F = taylorQuadTrunc s d G p (taylor y' F) := by
  rw [taylorScaledQuadRemainder_def]; rfl

/-- Additivity of `taylorQuadTrunc` over `Fin n`. -/
theorem taylorQuadTrunc_add {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (P Q : MvPolynomial (Fin n) D) :
    taylorQuadTrunc s d G p (P + Q) = taylorQuadTrunc s d G p P + taylorQuadTrunc s d G p Q := by
  classical
  let term : (Fin n →₀ ℕ) → MvPolynomial (Fin n) D → MvPolynomial (Fin n) D := fun α R ↦
    C (R.coeff α * s ^ (p - α.sum (fun _ m ↦ m)) * d ^ (α.sum (fun _ m ↦ m) - 2)) *
      ∏ k : Fin n, (∑ j : Fin n, C (G k j) * X j) ^ α k
  let S := (P.support ∪ Q.support).filter (fun α ↦ 2 ≤ α.sum (fun _ m ↦ m))
  have hsub (R : MvPolynomial (Fin n) D) (hRS : R.support ⊆ P.support ∪ Q.support) :
      taylorQuadTrunc s d G p R = ∑ α ∈ S, term α R := by
    refine Finset.sum_subset (Finset.filter_subset_filter _ hRS) fun α hαS hαR ↦ ?_
    have hge : 2 ≤ α.sum (fun _ m ↦ m) := (Finset.mem_filter.mp hαS).2
    have hnot : α ∉ R.support := fun h ↦ hαR (Finset.mem_filter.mpr ⟨h, hge⟩)
    simp [notMem_support_iff.mp hnot]
  rw [hsub (P + Q) support_add, hsub P Finset.subset_union_left, hsub Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [term]
  have hca : (P + Q).coeff α = P.coeff α + Q.coeff α := by simp
  rw [hca, add_mul, add_mul, map_add, add_mul]

/-- Vanishing of `taylorQuadTrunc` on polynomials of `totalDegree ≤ 1`. -/
theorem taylorQuadTrunc_of_totalDegree_le_one {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    {P : MvPolynomial (Fin n) D} (hP : P.totalDegree ≤ 1) :
    taylorQuadTrunc s d G p P = 0 := by
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hle : α.sum (fun _ m ↦ m) ≤ 1 :=
    (Finset.le_sup (f := fun β : Fin n →₀ ℕ ↦ β.sum fun _ m ↦ m)
      (Finset.mem_filter.mp hα).1).trans hP
  rw [Finset.mem_filter] at hα; omega

/-- Evaluation of `taylorQuadTrunc` on a single monomial of degree `≥ 2`. -/
theorem taylorQuadTrunc_monomial {D : Type*} [CommRing D] {n : ℕ}
    (s d : D) (G : Matrix (Fin n) (Fin n) D) (p : ℕ)
    (α : Fin n →₀ ℕ) (c : D) (hα : 2 ≤ α.sum (fun _ m ↦ m)) :
    taylorQuadTrunc s d G p (monomial α c) =
      C (c * s ^ (p - α.sum (fun _ m ↦ m)) * d ^ (α.sum (fun _ m ↦ m) - 2)) *
        ∏ k : Fin n, (∑ j : Fin n, C (G k j) * X j) ^ α k := by
  classical
  dsimp only [taylorQuadTrunc]
  by_cases hc : c = 0
  · subst hc; simp
  · have hsup : (monomial α c).support = {α} := by
      ext β; simp [mem_support_iff, coeff_monomial, hc, eq_comm]
    rw [hsup, Finset.filter_singleton, ite_eq_left hα, Finset.sum_singleton]
    simp

/-- Degree bound `≤ 1` for a single indeterminate `X k` in `MvPolynomial σ R`. -/
theorem totalDegree_X_le_one {R : Type*} [CommRing R] {σ : Type*} (k : σ) :
    (X k : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _ <;> [simp [Subsingleton.elim (X k) 0]; simp]

/-- Degree bound `≤ d` for a pure variable power `X k ^ d` in `MvPolynomial σ R`. -/
theorem totalDegree_X_pow_le {R : Type*} [CommRing R] {σ : Type*} (d : ℕ) (k : σ) :
    (X k ^ d : MvPolynomial σ R).totalDegree ≤ d :=
  (totalDegree_pow _ _).trans <| by
    have h := Nat.mul_le_mul_right d (totalDegree_X_le_one (R := R) k)
    simpa [mul_comm, one_mul] using h

/-- Degree bound `≤ 1` for affine linear combinations in `MvPolynomial (Fin n) D`. -/
theorem totalDegree_linear_form {D : Type*} [CommRing D] {n : ℕ}
    (c₀ : D) (c : Fin n → D) :
    (C c₀ + ∑ k : Fin n, C (c k) * X k).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le 1) ?_)
  classical
  have hsum : ∀ s : Finset (Fin n), (∑ k ∈ s, C (c k) * X k).totalDegree ≤ 1 := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ih)
      rw [totalDegree_C, zero_add]
      exact totalDegree_X_le_one a
  exact hsum Finset.univ

end TaylorQuadRemainderEval

section CuspTargetLowerBounds

private lemma cuspMvPSToPS_hasSubst (K : Type*) [Field K] :
    MvPowerSeries.HasSubst ![(PowerSeries.X : PowerSeries K) ^ 2, PowerSeries.X ^ 3] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i
    · change PowerSeries.constantCoeff (PowerSeries.X ^ 2 : PowerSeries K) = 0
      simp [PowerSeries.constantCoeff_X]
    · change PowerSeries.constantCoeff (PowerSeries.X ^ 3 : PowerSeries K) = 0
      simp [PowerSeries.constantCoeff_X]

private noncomputable def cuspMvPSToPS (K : Type*) [Field K] :
    MvPowerSeries (Fin 2) K →ₐ[K] PowerSeries K :=
  MvPowerSeries.substAlgHom (cuspMvPSToPS_hasSubst K)

private lemma cuspMvPSToPS_X (K : Type*) [Field K] (i : Fin 2) :
    cuspMvPSToPS K (MvPowerSeries.X i) =
      ![(PowerSeries.X : PowerSeries K) ^ 2, PowerSeries.X ^ 3] i :=
  MvPowerSeries.substAlgHom_X (cuspMvPSToPS_hasSubst K) i

/-- Canonical `K`-algebra map `cuspPowerSeriesRing K →ₐ[K] PowerSeries K` sending
`(x₁, x₂) ↦ (T², T³)`. -/
noncomputable def cuspTargetToPS (K : Type*) [Field K] :
    cuspPowerSeriesRing K →ₐ[K] PowerSeries K :=
  let I : Ideal (MvPowerSeries (Fin 2) K) :=
    Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2}
  Ideal.Quotient.liftₐ I (cuspMvPSToPS K) fun p hp ↦ by
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    change cuspMvPSToPS K ((MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2) * q) = 0
    rw [map_mul, map_sub, map_pow, map_pow, cuspMvPSToPS_X K 0, cuspMvPSToPS_X K 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Image of `x₂` under `cuspTargetToPS K` equals `T³`. -/
theorem cuspTargetToPS_x2 (K : Type*) [Field K] :
    cuspTargetToPS K (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2 :
          MvPowerSeries (Fin 2) K)}) (MvPowerSeries.X 1)) = PowerSeries.X ^ 3 :=
  cuspMvPSToPS_X K 1

/-- Any power `x₂^k` is nonzero in `cuspPowerSeriesRing K`. -/
theorem cuspPowerSeries_x2_pow_ne_zero (K : Type*) [Field K] (k : ℕ) :
    (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2 :
          MvPowerSeries (Fin 2) K)}) (MvPowerSeries.X 1)) ^ k ≠ 0 := by
  intro h0
  have hps := congrArg (cuspTargetToPS K) h0
  rw [map_pow, cuspTargetToPS_x2, map_zero, ← pow_mul] at hps
  exact pow_ne_zero (3 * k) PowerSeries.X_ne_zero hps

/-- Any power `x₂^k` is nonzero in `ex4TargetRing`. -/
theorem algebraMap_ex4Target_x2_pow_ne_zero (k : ℕ) :
    algebraMap cuspLocalRing ex4TargetRing (cuspLocalX2 ^ k) ≠ 0 := by
  rw [map_pow, show algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 =
    Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
      (MvPowerSeries.X 1) from cuspLocalToPowerSeries_cuspLocalX2 ex4Field]
  exact cuspPowerSeries_x2_pow_ne_zero ex4Field k

/-- In `cuspPowerSeriesRing K`, `x₂^k * c ≠ 0` whenever `c : K` is nonzero. -/
theorem cuspPowerSeries_x2_pow_mul_algebraMap_ne_zero (K : Type*) [Field K] (k : ℕ)
    {c : K} (hc : c ≠ 0) :
    (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2 :
          MvPowerSeries (Fin 2) K)}) (MvPowerSeries.X 1)) ^ k *
        algebraMap K (cuspPowerSeriesRing K) c ≠ 0 := by
  intro h0
  have hps := congrArg (cuspTargetToPS K) h0
  rw [map_mul, map_pow, cuspTargetToPS_x2, AlgHom.commutes, map_zero, ← pow_mul, mul_comm,
    Algebra.algebraMap_eq_smul_one, PowerSeries.smul_eq_C_mul, mul_assoc, one_mul] at hps
  have hcoeff := congrArg (PowerSeries.coeff (3 * k)) hps
  simp [hc] at hcoeff

/-- In `ex4TargetRing`, `x₂^k * c ≠ 0` whenever `c : ex4Field` is nonzero. -/
theorem ex4Target_x2_pow_mul_algebraMap_ne_zero (k : ℕ) {c : ex4Field} (hc : c ≠ 0) :
    algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 ^ k *
        algebraMap ex4Field ex4TargetRing c ≠ 0 := by
  rw [show algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 =
      Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
        (MvPowerSeries.X 1) from cuspLocalToPowerSeries_cuspLocalX2 ex4Field]
  exact cuspPowerSeries_x2_pow_mul_algebraMap_ne_zero ex4Field k hc

end CuspTargetLowerBounds

end Papers.arxiv_1508_05511
