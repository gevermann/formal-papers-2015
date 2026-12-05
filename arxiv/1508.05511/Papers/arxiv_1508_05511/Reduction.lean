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

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_1508_05511.Defs
public import Papers.arxiv_1508_05511.DimOneDomains

import PaperLib.AlgebraicGeometry.ArtinModuli.JacobianLocalization
import PaperLib.AlgebraicGeometry.ArtinModuli.SeparatingTranscendence
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Reduction to the Case `H_{B/A} ∩ A ≠ 0`

This module formalizes Section 2 (`main.tex:267-280`) of `arXiv:1508.05511` (`v1`), reducing
any `A`-algebra morphism `v : B → A'` (`B = A[Y₁, ..., Yₙ] / I`) to the case where
`H_{B/A} ∩ A` contains a nonzero element of `maximalIdeal A` (witnessed by a single minor-colon
product `M * N ≡ C d`).

## Main declarations

* `Papers.arxiv_1508_05511.elkikQuotientStep`,
  `Papers.arxiv_1508_05511.reduction_step_quotient_elkik`: quotient factoring step when
  `v(H_{B/A}) = 0`.
* `Papers.arxiv_1508_05511.exists_minor_colon_ne_zero_of_prime`,
  `Papers.arxiv_1508_05511.elkikIdeal_image_ne_bot`: nonvanishing of `H_{(Im v)/A}` for a
  Noetherian domain `A` over `ℚ`.
* `Papers.arxiv_1508_05511.exists_elkik_quotient_ne_zero`: ACC termination at an ideal `I' ≥ I`
  with factoring `v'` satisfying `v'(H_{B'/A}) ≠ 0`, plus single-minor witness extraction.
* `Papers.arxiv_1508_05511.exists_nonzero_mul_eq_algebraMap_maximalIdeal`: for 1-dimensional
  Noetherian local domains `A, A'`, every nonzero `x : A'` divides a nonzero `d' ∈ maximalIdeal A`.
* `Papers.arxiv_1508_05511.reduction_elkikIdeal_inter_base_ne_zero`,
  `Papers.arxiv_1508_05511.reduction_to_elkikIdeal_inter_base_ne_zero`: adjoining `Z` with
  `P' * Z - d' = 0` yields `d' ^ 2 ∈ H_{B₁/A} ∩ A`.

## Source correspondence

* Section 2 (`main.tex:270`): `elkikQuotientStep`, `reduction_step_quotient_elkik`,
  `exists_minor_colon_ne_zero_of_prime`, `elkikIdeal_image_ne_bot`, `exists_elkik_quotient_ne_zero`.
* Section 2 (`main.tex:273-279`): `exists_nonzero_mul_eq_algebraMap_maximalIdeal`,
  `reduction_elkikIdeal_inter_base_ne_zero`, `reduction_to_elkikIdeal_inter_base_ne_zero`.

## Formalization notes

None.
-/

public section

universe u v

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing

section ElkikQuotientStep

/-- Characterization of `v` killing `elkikIdeal A I` in terms of `Ideal.map`. -/
@[simp]
theorem map_elkikIdeal_eq_bot_iff {A : Type u} {A' : Type v} [CommRing A] [CommRing A']
    [Algebra A A'] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    Ideal.map (v : MvPolynomial (Fin n) A ⧸ I →+* A') (elkikIdeal A I) = ⊥ ↔
      ∀ x ∈ elkikIdeal A I, v x = 0 := by
  rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- When `v : A[Y]/I →ₐ[A] A'` kills `elkikIdeal A I`, `v` factors uniquely through
`A[Y] / (elkikIdeal A I).comap (mk I)` (`main.tex:270`). -/
@[expose]
noncomputable def elkikQuotientStep {A : Type u} {A' : Type v} [CommRing A] [CommRing A']
    [Algebra A A'] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') (hv : ∀ x ∈ elkikIdeal A I, v x = 0) :
    MvPolynomial (Fin n) A ⧸ (elkikIdeal A I).comap (Ideal.Quotient.mk I) →ₐ[A] A' :=
  Ideal.Quotient.liftₐ ((elkikIdeal A I).comap (Ideal.Quotient.mk I))
    (v.comp (Ideal.Quotient.mkₐ A I)) fun _ hp ↦ hv _ hp

/-- Evaluation of `elkikQuotientStep` on quotient classes. -/
@[simp]
theorem elkikQuotientStep_mk {A : Type u} {A' : Type v} [CommRing A] [CommRing A'] [Algebra A A']
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') (hv : ∀ x ∈ elkikIdeal A I, v x = 0)
    (p : MvPolynomial (Fin n) A) :
    elkikQuotientStep v hv
        (Ideal.Quotient.mk ((elkikIdeal A I).comap (Ideal.Quotient.mk I)) p) =
      v (Ideal.Quotient.mk I p) :=
  rfl

/-- Quotient reduction step (`main.tex:270`): if `Ideal.map v.toRingHom (elkikIdeal A I) = ⊥`, then
`I ≤ I'` for `I' := (elkikIdeal A I).comap (Ideal.Quotient.mk I)` and `v` factors through the
surjective quotient map `A[Y]/I →ₐ[A] A[Y]/I'`. -/
theorem reduction_step_quotient_elkik {A : Type u} {A' : Type v} [CommRing A] [CommRing A']
    [Algebra A A'] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A')
    (hv : Ideal.map v.toRingHom (elkikIdeal A I) = ⊥) :
    let I' : Ideal (MvPolynomial (Fin n) A) := (elkikIdeal A I).comap (Ideal.Quotient.mk I)
    I ≤ I' ∧
      ∃ (q : MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin n) A ⧸ I')
        (v' : MvPolynomial (Fin n) A ⧸ I' →ₐ[A] A'),
        Function.Surjective q ∧ v'.comp q = v := by
  intro I'
  have hle : I ≤ I' := fun p hp ↦ by
    change Ideal.Quotient.mk I p ∈ elkikIdeal A I
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact (elkikIdeal A I).zero_mem
  let q : MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin n) A ⧸ I' :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ A I') fun p hp ↦ by
      change Ideal.Quotient.mk I' p = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hp)
  refine ⟨hle, q, elkikQuotientStep v ((map_elkikIdeal_eq_bot_iff v).mp hv),
    fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I p, rfl⟩,
    AlgHom.ext fun b ↦ by obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b; rfl⟩

end ElkikQuotientStep

section SeparatingElkikNonzero

/-- For a Noetherian domain `A` over `ℚ` and a prime `P : Ideal (MvPolynomial (Fin n) A)` with
`P ∩ A = ⊥`, separating transcendence basis + Jacobian localization gives `r ≤ n`, `f : Fin r → P`,
`σ : Fin r ↪ Fin n`, and `N ∈ ((f) : P)` with `det (∂f/∂Y_σ) * N ∉ P` (`main.tex:270`). -/
theorem exists_minor_colon_ne_zero_of_prime {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra ℚ A] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) A))
    [P.IsPrime] (hP : P.comap MvPolynomial.C = ⊥) :
    ∃ (r : ℕ) (_ : r ≤ n) (f : Fin r → P) (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
      N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon P ∧
        Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N ∉ P := by
  classical
  let S := MvPolynomial (Fin n) A ⧸ P
  let φ : A →+* S := (Ideal.Quotient.mk P).comp MvPolynomial.C
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    change Ideal.Quotient.mk P (C a) = 0 at ha
    rw [← Ideal.mem_bot, ← hP]
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  let w : Fin n → S := fun j ↦ Ideal.Quotient.mk P (X j)
  have heval_mk : ∀ p : MvPolynomial (Fin n) A, eval₂Hom φ w p = Ideal.Quotient.mk P p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; rfl
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p₁ j hp₁ => simp [map_mul, hp₁, w]
  let K := FractionRing A
  let Ω := FractionRing S
  let φK : K →+* Ω := IsFractionRing.map (K := K) (L := Ω) hφ
  let _ : Algebra K Ω := RingHom.toAlgebra φK
  have hQK_inj : Function.Injective ((algebraMap A K).comp (algebraMap ℚ A)) :=
    RingHom.injective _
  let _ : CharZero K := (RingHom.charZero_iff hQK_inj).mp inferInstance
  have hsepRel : TauCeti.AlgebraicGeometry.HasSeparableMinimalRelations K Ω :=
    TauCeti.AlgebraicGeometry.hasSeparableMinimalRelations_of_charZero K Ω
  let wΩ : Fin n → Ω := fun j ↦ algebraMap S Ω (w j)
  obtain ⟨r, σ, fK, _, _, hfK_eval, hdetK, hind_univ, hsep_univ⟩ :=
    TauCeti.AlgebraicGeometry.exists_separating_jacobian_system hsepRel wΩ Finset.univ
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective σ σ.injective
  let coeffs : Finset K :=
    Finset.univ.biUnion fun i : Fin r ↦ (fK i).support.image (fK i).coeff
  obtain ⟨⟨d, hd⟩, hmult⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) coeffs
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hlift_f : ∀ i : Fin r, ∃ fA : MvPolynomial (Fin n) A,
      MvPolynomial.map (algebraMap A K) fA = C (algebraMap A K d) * fK i := by
    intro i
    have hce : ∀ e : Fin n →₀ ℕ,
        ∃ a : A, algebraMap A K a = algebraMap A K d * (fK i).coeff e := by
      intro e
      by_cases he : e ∈ (fK i).support
      · obtain ⟨a, ha⟩ := hmult ((fK i).coeff e)
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ he⟩)
        exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
      · exact ⟨0, by rw [notMem_support_iff.mp he, mul_zero, map_zero]⟩
    choose a ha using hce
    refine ⟨∑ e ∈ (fK i).support, monomial e (a e), ?_⟩
    rw [map_sum]
    conv_rhs => rw [(fK i).as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by rw [map_monomial, C_mul_monomial, ha e]
  choose fA hfA using hlift_f
  have hcomm : ∀ p : MvPolynomial (Fin n) A,
      aeval wΩ (MvPolynomial.map (algebraMap A K) p) = algebraMap S Ω (eval₂Hom φ w p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [map_C, aeval_C, eval₂Hom_C]
      exact IsLocalization.map_eq (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ) a
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p₁ j hp₁ => simp [map_mul, hp₁, wΩ]
  have hfA_eval : ∀ i : Fin r, eval₂Hom φ w (fA i) = 0 := fun i ↦
    IsFractionRing.injective S Ω (by rw [← hcomm, hfA i, map_mul, hfK_eval i, mul_zero, map_zero])
  let f : Fin r → P := fun i ↦
    ⟨fA i, by rw [← Ideal.Quotient.eq_zero_iff_mem, ← heval_mk]; exact hfA_eval i⟩
  let M : MvPolynomial (Fin n) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
  have hdetA : eval₂Hom φ w M ≠ 0 := by
    let mapK : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) K :=
      MvPolynomial.map (algebraMap A K)
    let J_A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) K) :=
      Matrix.of fun i j : Fin r ↦ pderiv (σ j) (fK i)
    have hmat : mapK.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) =
        (C (algebraMap A K d) : MvPolynomial (Fin n) K) • J_A := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, J_A, f, mapK]
      rw [← pderiv_map, hfA i, pderiv_mul, pderiv_C, zero_mul, zero_add]
    have hdet_map : mapK M = C (algebraMap A K d) ^ r * J_A.det := by
      change mapK (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)) = _
      rw [RingHom.map_det mapK, hmat, Matrix.det_smul, Fintype.card_fin]
    have haeval_M : aeval wΩ (mapK M) = (φK (algebraMap A K d)) ^ r * aeval wΩ J_A.det := by
      rw [hdet_map, map_mul, map_pow, aeval_C]; rfl
    have hd_Ω : φK (algebraMap A K d) ≠ 0 := fun h0 ↦
      hd_ne (IsFractionRing.injective A K (φK.injective (by simpa using h0)))
    intro hM0
    have h0 : aeval wΩ (mapK M) = 0 := by
      rw [show mapK M = MvPolynomial.map (algebraMap A K) M from rfl, hcomm, hM0, map_zero]
    rw [haeval_M] at h0
    rcases mul_eq_zero.mp h0 with hd0 | hdet0
    · exact pow_ne_zero r hd_Ω hd0
    · exact hdetK hdet0
  let e_other : {ν : Fin n // ν ∈ Finset.univ ∧ ν ∉ Set.range σ} ≃
      {ν : Fin n // ν ∉ Set.range σ} :=
    { toFun := fun ν ↦ ⟨ν.1, ν.2.2⟩, invFun := fun ν ↦ ⟨ν.1, Finset.mem_univ _, ν.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hind : AlgebraicIndependent K (fun ν : {ν : Fin n // ν ∉ Set.range σ} ↦ wΩ ν.1) :=
    hind_univ.comp e_other.symm e_other.symm.injective
  have hrange_other :
      Set.range (fun ν : {ν : Fin n // ν ∉ Set.range σ} ↦ wΩ ν.1) =
        Set.range (fun ν : {ν : Fin n // ν ∈ Finset.univ ∧ ν ∉ Set.range σ} ↦ wΩ ν.1) :=
    Set.ext fun y ↦ ⟨fun ⟨ν, h⟩ ↦ ⟨e_other.symm ν, h⟩, fun ⟨ν, h⟩ ↦ ⟨e_other ν, h⟩⟩
  have hsep : ∀ j : Fin n, IsSeparable
      (IntermediateField.adjoin K
        (Set.range (fun ν : {ν : Fin n // ν ∉ Set.range σ} ↦ wΩ ν.1))) (wΩ j) := fun j ↦ by
    rw [hrange_other]; exact hsep_univ j (Finset.mem_univ j)
  obtain ⟨N, hN_ne, hN_mem⟩ :=
    TauCeti.AlgebraicGeometry.jacobian_localization_domain φ hφ w σ (fun i ↦ (f i).1)
      hfA_eval hdetA ⟨hind, hsep⟩
  refine ⟨r, hrn, f, σ, N, ?_, ?_⟩
  · rw [Submodule.mem_colon]
    intro q hq
    rw [smul_eq_mul]
    exact hN_mem q (by rw [heval_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hq)
  · intro hMN
    have hMN0 : eval₂Hom φ w (M * N) = 0 := by
      rw [heval_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hMN
    rw [map_mul] at hMN0
    exact (mul_eq_zero.mp hMN0).elim hdetA hN_ne

/-- For a prime `P : Ideal (MvPolynomial (Fin n) A)` with `P ∩ A = ⊥` over a Noetherian domain `A`
containing `ℚ`, Elkik's ideal `elkikIdeal A P` is nonzero. -/
theorem elkikIdeal_ne_bot_of_prime {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℚ A] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) A)) [P.IsPrime]
    (hP : P.comap MvPolynomial.C = ⊥) : elkikIdeal A P ≠ ⊥ := by
  obtain ⟨r, hrn, f, σ, N, hN, hMN⟩ := exists_minor_colon_ne_zero_of_prime P hP
  have hmem := mk_minor_mul_colon_mem_elkikIdeal hrn f σ hN
  intro hbot; rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem; exact hMN hmem

/-- For any `A`-algebra morphism `v : A[Y]/I →ₐ[A] A'` into a domain `A'` with injective
`A →+* A'`, letting `P = ker (v ∘ mk I)` (so `A[Y]/P ≅ Im v`), we have `P.IsPrime`,
`P ∩ A = ⊥`, `elkikIdeal A P ≠ ⊥`, and the image of `elkikIdeal A P` in `A'` is nonzero
(`main.tex:270`). -/
theorem elkikIdeal_image_ne_bot {A : Type u} {A' : Type v} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra ℚ A] [CommRing A'] [IsDomain A'] [Algebra A A']
    [FaithfulSMul A A'] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    let P := RingHom.ker (v.toRingHom.comp (Ideal.Quotient.mk I))
    I ≤ P ∧ P.IsPrime ∧ P.comap MvPolynomial.C = ⊥ ∧ elkikIdeal A P ≠ ⊥ ∧
      ∃ x ∈ elkikIdeal A P,
        Ideal.Quotient.liftₐ P (v.comp (Ideal.Quotient.mkₐ A I)) (fun _ hp ↦ hp) x ≠ 0 := by
  intro P
  have hIP : I ≤ P := fun p hp ↦ by
    change v (Ideal.Quotient.mk I p) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hP_comap : P.comap MvPolynomial.C = ⊥ := by
    rw [eq_bot_iff]; intro a ha
    have h0 : v (algebraMap A (MvPolynomial (Fin n) A ⧸ I) a) = 0 := ha
    rw [AlgHom.commutes] at h0
    exact (FaithfulSMul.algebraMap_injective A A') (by simpa using h0)
  have _ : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨r, hrn, f, σ, N, hN, hMN⟩ := exists_minor_colon_ne_zero_of_prime P hP_comap
  exact ⟨hIP, inferInstance, hP_comap, elkikIdeal_ne_bot_of_prime P hP_comap,
    _, mk_minor_mul_colon_mem_elkikIdeal hrn f σ hN, fun h0 ↦ hMN h0⟩

private noncomputable def finsetUnivEquiv (m : ℕ) : (Finset.univ : Finset (Fin m)) ≃ Fin m where
  toFun := Subtype.val; invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl; right_inv _ := rfl

private lemma exists_single_minor_of_elkikIdeal_ne_zero {A : Type u} {A' : Type v}
    [CommRing A] [CommRing A'] [IsDomain A'] [Algebra A A'] {n : ℕ}
    {I' : Ideal (MvPolynomial (Fin n) A)} (v' : MvPolynomial (Fin n) A ⧸ I' →ₐ[A] A')
    (hx : ∃ x ∈ elkikIdeal A I', v' x ≠ 0) :
    ∃ (r : ℕ) (_ : r ≤ n) (f : Fin r → I') (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
      N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I' ∧
        v' (Ideal.Quotient.mk I'
          (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N)) ≠ 0 := by
  classical
  by_contra hno; push Not at hno
  let K : Ideal (MvPolynomial (Fin n) A) := RingHom.ker (v'.toRingHom.comp (Ideal.Quotient.mk I'))
  have hle_K : elkikJacobianPolyIdeal A I' ≤ K := by
    rw [elkikJacobianPolyIdeal_def]
    refine iSup_le fun ⟨r, hrn⟩ ↦ iSup_le fun f ↦ ?_
    rw [Ideal.mul_le]; intro m hm N hN; rw [jacobianMinorsIdeal_eq_span] at hm
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact K.zero_mem)
      (fun x y _ _ hxK hyK ↦ by rw [add_mul]; exact K.add_mem hxK hyK)
      (fun c x _ hxK ↦ by rw [smul_eq_mul, mul_assoc]; exact K.mul_mem_left c hxK) hm
    rintro _ ⟨col, rfl⟩; dsimp only
    by_cases hcol : Function.Injective (fun j : Fin r ↦ col ⟨j, Finset.mem_univ j⟩)
    · let σ : Fin r ↪ Fin n := ⟨fun j ↦ col ⟨j, Finset.mem_univ j⟩, hcol⟩
      have hdet : Matrix.det (Matrix.of fun i j : (Finset.univ : Finset (Fin r)) ↦
          pderiv (col j) (f i.1).1) =
          Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) := by
        rw [← Matrix.det_reindex_self (finsetUnivEquiv r).symm]; congr 1
      rw [hdet]; exact hno r hrn f σ N hN
    · obtain ⟨j₁, j₂, hj, hne⟩ := Function.not_injective_iff.mp hcol
      have hzero : Matrix.det (Matrix.of fun i j : (Finset.univ : Finset (Fin r)) ↦
          pderiv (col j) (f i.1).1) = 0 := by
        apply Matrix.det_zero_of_column_eq (i := ⟨j₁, Finset.mem_univ j₁⟩)
          (j := ⟨j₂, Finset.mem_univ j₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
        intro i; simp [hj]
      rw [hzero, zero_mul]; exact K.zero_mem
  have hrad_le : elkikIdeal A I' ≤ RingHom.ker v'.toRingHom := by
    rw [elkikIdeal_def, ← (RingHom.ker_isPrime v'.toRingHom).isRadical.radical]
    exact Ideal.radical_mono (Ideal.map_le_iff_le_comap.mpr hle_K)
  obtain ⟨x, hx_mem, hx_ne⟩ := hx; exact hx_ne (hrad_le hx_mem)

private lemma not_fixedPoint_elkikIdeal {A : Type u} {A' : Type v}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℚ A]
    [CommRing A'] [IsDomain A'] [Algebra A A'] [FaithfulSMul A A']
    {n : ℕ} (J : Ideal (MvPolynomial (Fin n) A))
    (vJ : MvPolynomial (Fin n) A ⧸ J →ₐ[A] A')
    (hfix : (elkikIdeal A J).comap (Ideal.Quotient.mk J) = J) : False := by
  classical
  let K : Ideal (MvPolynomial (Fin n) A) := RingHom.ker (vJ.toRingHom.comp (Ideal.Quotient.mk J))
  have _ : K.IsPrime := RingHom.ker_isPrime _
  have hJK : J ≤ K := fun p hp ↦ by
    change vJ (Ideal.Quotient.mk J p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hJ_rad : J.IsRadical := by rw [← hfix]; exact (Ideal.radical_isRadical _).comap _
  obtain ⟨P₁, hP₁_min, hP₁_le⟩ := Ideal.exists_minimalPrimes_le hJK
  have hP₁_prime : P₁.IsPrime := hP₁_min.1.1
  have hJP₁ : J ≤ P₁ := hP₁_min.1.2
  have hP₁_comap : P₁.comap MvPolynomial.C = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have h0 : vJ (Ideal.Quotient.mk J (C a)) = 0 := hP₁_le ha
    change vJ (algebraMap A (MvPolynomial (Fin n) A ⧸ J) a) = 0 at h0
    rw [AlgHom.commutes] at h0
    exact (FaithfulSMul.algebraMap_injective A A') (by simpa using h0)
  let _ : Fintype J.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) A) J).fintype
  let F : Finset J.minimalPrimes := Finset.univ.filter fun P : J.minimalPrimes ↦ P.1 ≠ P₁
  have hchoose : ∀ P : J.minimalPrimes, P.1 ≠ P₁ →
      ∃ x : MvPolynomial (Fin n) A, x ∈ P.1 ∧ x ∉ P₁ := by
    intro P hne
    by_contra hall
    push Not at hall
    have hle : P.1 ≤ P₁ := fun x hx ↦ hall x hx
    exact hne (le_antisymm hle (hP₁_min.2 P.2.1 hle))
  choose xP hxP using fun P : F ↦ hchoose P.1 (Finset.mem_filter.mp P.2).2
  let u : MvPolynomial (Fin n) A := ∏ P ∈ F.attach, xP P
  have hu_not_P₁ : u ∉ P₁ := by
    intro huP₁
    rw [hP₁_prime.prod_mem_iff] at huP₁
    obtain ⟨P, _, hmem⟩ := huP₁
    exact (hxP P).2 hmem
  have hu_mem_other : ∀ P : J.minimalPrimes, P.1 ≠ P₁ → u ∈ P.1 := by
    intro P hne
    have hPF : P ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ P, hne⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem xP (Finset.mem_attach F ⟨P, hPF⟩)
    change (∏ i ∈ F.attach, xP i) ∈ P.1
    rw [hc]
    exact P.1.mul_mem_right c (hxP ⟨P, hPF⟩).1
  have huy_J : ∀ y ∈ P₁, u * y ∈ J := by
    intro y hy
    rw [← hJ_rad.radical, Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.mpr fun Q ⟨hJQ, _⟩ ↦ ?_
    obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le hJQ
    refine hPQ ?_
    by_cases hPP₁ : P = P₁
    · subst hPP₁; exact P.mul_mem_left u hy
    · exact P.mul_mem_right y (hu_mem_other ⟨P, hP_min⟩ hPP₁)
  obtain ⟨r, hrn, f, σ, s, hs, hMs⟩ := exists_minor_colon_ne_zero_of_prime P₁ hP₁_comap
  let f' : Fin r → J := fun i ↦ ⟨u * (f i).1, huy_J (f i).1 (f i).2⟩
  let N := u * s
  have hN : N ∈ (Ideal.span (Set.range fun i ↦ (f' i).1)).colon J := by
    rw [Submodule.mem_colon]; intro q hq; rw [smul_eq_mul]
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      ((Submodule.mem_colon.mp hs) q (hJP₁ hq))
    rw [Ideal.mem_span_range_iff_exists_fun]
    exact ⟨c, calc ∑ i : Fin r, c i * (f' i).1
        = ∑ i : Fin r, u * (c i * (f i).1) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [f']; ring
      _ = u * ∑ i : Fin r, c i * (f i).1 := (Finset.mul_sum _ _ _).symm
      _ = N * q := by rw [hc]; ring⟩
  let M := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
  let M' := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f' i).1)
  let mkP₁ := Ideal.Quotient.mk P₁
  have hM'_eq : mkP₁ M' = mkP₁ (u ^ r * M) := by
    let A_mat : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) A ⧸ P₁) :=
      Matrix.of fun i j ↦ mkP₁ (pderiv (σ j) (f i).1)
    have hmat : mkP₁.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f' i).1) =
        mkP₁ u • A_mat := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, A_mat, f']
      rw [pderiv_mul, map_add, map_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (f i).2, mul_zero, zero_add]
    change mkP₁ (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f' i).1)) = _
    rw [RingHom.map_det mkP₁, hmat, Matrix.det_smul, Fintype.card_fin]
    change (mkP₁ u) ^ r * (mkP₁.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)).det =
      _
    rw [← RingHom.map_det mkP₁]; simp [M]
  have hMN_not_P₁ : M' * N ∉ P₁ := by
    intro hmem
    have h0 : mkP₁ (M' * N) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_mul, hM'_eq, ← map_mul] at h0
    have hid : u ^ (r + 1) * (M * s) = (u ^ r * M) * (u * s) := by ring
    have hmem2 : u ^ (r + 1) * (M * s) ∈ P₁ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hid]; exact h0
    rcases hP₁_prime.mem_or_mem hmem2 with hu_pow | hMs_mem
    · exact hu_not_P₁ (hP₁_prime.mem_of_pow_mem (r + 1) hu_pow)
    · exact hMs hMs_mem
  exact hMN_not_P₁ (hJP₁ (by rw [← hfix]; exact mk_minor_mul_colon_mem_elkikIdeal hrn f' σ hN))

/-- Iterating `I ↦ (elkikIdeal A I).comap (mk I)` terminates by ACC in `MvPolynomial (Fin n) A`
at an ideal `I' ≥ I` with a factoring `v' : A[Y]/I' →ₐ[A] A'` satisfying
`∃ x ∈ elkikIdeal A I', v' x ≠ 0`, and extracts a single-minor witness
`M * N` with `N ∈ ((f) : I')` and `v' (mk I' (M * N)) ≠ 0` (`main.tex:270`). -/
theorem exists_elkik_quotient_ne_zero {A : Type u} {A' : Type v}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra ℚ A]
    [CommRing A'] [IsDomain A'] [Algebra A A'] [FaithfulSMul A A']
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    ∃ (I' : Ideal (MvPolynomial (Fin n) A)) (_ : I ≤ I')
      (v' : MvPolynomial (Fin n) A ⧸ I' →ₐ[A] A'),
      (∀ p : MvPolynomial (Fin n) A, v' (Ideal.Quotient.mk I' p) = v (Ideal.Quotient.mk I p)) ∧
        (∃ x ∈ elkikIdeal A I', v' x ≠ 0) ∧
        (∃ (r : ℕ) (_ : r ≤ n) (f : Fin r → I') (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
          N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I' ∧
            v' (Ideal.Quotient.mk I'
              (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N)) ≠ 0) := by
  classical
  let ker_v : Ideal (MvPolynomial (Fin n) A) := RingHom.ker (v.toRingHom.comp (Ideal.Quotient.mk I))
  have hI_ker : I ≤ ker_v := fun p hp ↦ by
    change v (Ideal.Quotient.mk I p) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  suffices hrec : ∀ J : Ideal (MvPolynomial (Fin n) A), I ≤ J → J ≤ ker_v →
      ∃ (I' : Ideal (MvPolynomial (Fin n) A)) (_ : I ≤ I')
        (v' : MvPolynomial (Fin n) A ⧸ I' →ₐ[A] A'),
        (∀ p : MvPolynomial (Fin n) A, v' (Ideal.Quotient.mk I' p) = v (Ideal.Quotient.mk I p)) ∧
          (∃ x ∈ elkikIdeal A I', v' x ≠ 0) by
    obtain ⟨I', hII', v', hfac, hx⟩ := hrec I le_rfl hI_ker
    exact ⟨I', hII', v', hfac, hx, exists_single_minor_of_elkikIdeal_ne_zero v' hx⟩
  intro J
  induction J using (wellFounded_gt : WellFounded (fun a b : Ideal (MvPolynomial (Fin n) A) ↦
      b < a)).induction with
  | h J ih =>
    intro hIJ hJK
    let vJ : MvPolynomial (Fin n) A ⧸ J →ₐ[A] A' :=
      Ideal.Quotient.liftₐ J (v.comp (Ideal.Quotient.mkₐ A I)) hJK
    have hvJ_mk : ∀ p : MvPolynomial (Fin n) A,
        vJ (Ideal.Quotient.mk J p) = v (Ideal.Quotient.mk I p) := fun _ ↦ rfl
    by_cases hx : ∃ x ∈ elkikIdeal A J, vJ x ≠ 0
    · exact ⟨J, hIJ, vJ, hvJ_mk, hx⟩
    · push Not at hx
      let J' := (elkikIdeal A J).comap (Ideal.Quotient.mk J)
      have hJJ' : J ≤ J' := fun p hp ↦ by
        change Ideal.Quotient.mk J p ∈ elkikIdeal A J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact (elkikIdeal A J).zero_mem
      have hJ'K : J' ≤ ker_v := fun p hp ↦ by
        change v (Ideal.Quotient.mk I p) = 0; rw [← hvJ_mk p]; exact hx _ hp
      exact ih J' (lt_of_le_of_ne hJJ' (fun heq ↦ not_fixedPoint_elkikIdeal J vJ heq.symm))
        (hIJ.trans hJJ') hJ'K

end SeparatingElkikNonzero

section BaseIdealReduction

/-- In 1-dimensional local domains `A, A'` (`A'` Noetherian) with
`(maximalIdeal A).map ≤ maximalIdeal A'`, every nonzero element `x : A'` divides
`algebraMap A A' d'` for some nonzero `d' ∈ maximalIdeal A` (`main.tex:273`). -/
theorem exists_nonzero_mul_eq_algebraMap_maximalIdeal
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A]
    (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A']
    (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A')
    {x : A'} (hx : x ≠ 0) :
    ∃ d' ∈ maximalIdeal A, d' ≠ 0 ∧ ∃ z : A', algebraMap A A' d' = x * z := by
  have hmA_ne : maximalIdeal A ≠ ⊥ := by
    rw [Ne, ← isField_iff_maximalIdeal_eq]
    exact (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hdimA).1
  obtain ⟨d₀, hd₀m, hd₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmA_ne
  by_cases hxm : x ∈ maximalIdeal A'
  · obtain ⟨_, _, N, hN⟩ := artinian_quotient_of_dim_one_local_domain hdimA' hx hxm
    have hN0 : N ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero, Ideal.one_eq_top] at hN; exact bot_ne_top hN.symm
    let mkx := Ideal.Quotient.mk (Ideal.span {x})
    have hd₀'_mem : mkx (algebraMap A A' d₀) ∈ maximalIdeal (A' ⧸ Ideal.span {x}) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A' ⧸ Ideal.span {x})
      have h1 : mkx (algebraMap A A' d₀ * b - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self]
      have hspan_le : Ideal.span {x} ≤ maximalIdeal A' :=
        (Ideal.span_singleton_le_iff_mem (maximalIdeal A')).mpr hxm
      have h1_mem : (1 : A') ∈ maximalIdeal A' := by
        have hsub := (maximalIdeal A').sub_mem
          ((maximalIdeal A').mul_mem_right b (hm (Ideal.mem_map_of_mem _ hd₀m)))
          (hspan_le (Ideal.Quotient.eq_zero_iff_mem.mp h1))
        simp at hsub
      exact (IsLocalRing.maximalIdeal.isMaximal A').ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
    have hpow0 : mkx (algebraMap A A' (d₀ ^ N)) = 0 := by
      have hmem : mkx (algebraMap A A' d₀) ^ N ∈
          (maximalIdeal (A' ⧸ Ideal.span {x})) ^ N := Ideal.pow_mem_pow hd₀'_mem N
      rw [hN, Ideal.mem_bot] at hmem; simpa [map_pow] using hmem
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpow0)
    refine ⟨d₀ ^ N, ?_, pow_ne_zero N hd₀0, z, hz⟩
    rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)), pow_succ]
    exact (maximalIdeal A).mul_mem_left _ hd₀m
  · obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hxm
    refine ⟨d₀, hd₀m, hd₀0, (↑u⁻¹ : A') * algebraMap A A' d₀, ?_⟩
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- The adjoining polynomial `f_{r+1} = P' * Z - d'` (`main.tex:273`). -/
@[expose]
noncomputable def elkikExtPoly {A : Type u} [CommRing A] {n : ℕ}
    (P' : MvPolynomial (Fin n) A) (d' : A) : MvPolynomial (Fin (n + 1)) A :=
  rename Fin.castSucc P' * X (Fin.last n) - C d'

/-- The extended ideal `I₁ = (I, P' * Z - d')` in `A[Y₁, ..., Yₙ, Z]` (`main.tex:273-274`). -/
@[expose]
noncomputable def elkikExtIdeal {A : Type u} [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) (P' : MvPolynomial (Fin n) A) (d' : A) :
    Ideal (MvPolynomial (Fin (n + 1)) A) :=
  Ideal.map (rename Fin.castSucc) I ⊔ Ideal.span {elkikExtPoly P' d'}

/-- Canonical `A`-algebra map `B = A[Y]/I →ₐ[A] B₁ = A[Y, Z]/I₁` (`main.tex:273-274`). -/
@[expose]
noncomputable def elkikExtIncl {A : Type u} [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) (P' : MvPolynomial (Fin n) A) (d' : A) :
    MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin (n + 1)) A ⧸ elkikExtIdeal I P' d' :=
  Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ A (elkikExtIdeal I P' d')).comp
      (rename Fin.castSucc : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin (n + 1)) A))
    fun p hp ↦ by
      change Ideal.Quotient.mk (elkikExtIdeal I P' d') (rename Fin.castSucc p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))

private lemma aeval_snoc_castSucc_eq {A : Type u} {A' : Type v} [CommRing A] [CommRing A']
    [Algebra A A'] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) A))
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') (z : A') (p : MvPolynomial (Fin n) A) :
    aeval (Fin.snoc (fun j : Fin n ↦ v (Ideal.Quotient.mk I (X j))) z)
        (rename Fin.castSucc p) =
      v (Ideal.Quotient.mk I p) := by
  rw [aeval_rename]
  have heq : (Fin.snoc (fun j : Fin n ↦ v (Ideal.Quotient.mk I (X j))) z) ∘ Fin.castSucc =
      fun j : Fin n ↦ v (Ideal.Quotient.mk I (X j)) := by ext j; simp
  rw [heq]
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact (v.commutes a).symm
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
  | mul_X p₁ j hp₁ => simp [map_mul, hp₁]

/-- Extended `A`-algebra morphism `v₁ : B₁ →ₐ[A] A'` sending `Z ↦ z` when
`algebraMap A A' d' = v (mk I P') * z` (`main.tex:274`). -/
@[expose]
noncomputable def elkikExtEval {A : Type u} {A' : Type v} [CommRing A] [CommRing A']
    [Algebra A A'] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') (P' : MvPolynomial (Fin n) A) (d' : A) (z : A')
    (hz : algebraMap A A' d' = v (Ideal.Quotient.mk I P') * z) :
    MvPolynomial (Fin (n + 1)) A ⧸ elkikExtIdeal I P' d' →ₐ[A] A' :=
  Ideal.Quotient.liftₐ (elkikExtIdeal I P' d')
    (aeval (Fin.snoc (fun j : Fin n ↦ v (Ideal.Quotient.mk I (X j))) z))
    fun q hq ↦ RingHom.mem_ker.mp ((sup_le
      (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ by
        change aeval _ (rename Fin.castSucc p) = 0
        rw [aeval_snoc_castSucc_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero])
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change aeval _ (elkikExtPoly P' d') = 0
        simp only [elkikExtPoly, map_sub, map_mul, aeval_X, Fin.snoc_last, aeval_C]
        rw [aeval_snoc_castSucc_eq, ← hz, sub_self]))) :
      elkikExtIdeal I P' d' ≤ RingHom.ker
        (aeval (Fin.snoc (fun j : Fin n ↦ v (Ideal.Quotient.mk I (X j))) z)).toRingHom) hq)

/-- Extended polynomial system `(f, P' * Z - d')` in `I₁` (`main.tex:274`). -/
@[expose]
noncomputable def elkikExtSystem {A : Type u} [CommRing A] {n r : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I) (P' : MvPolynomial (Fin n) A) (d' : A) :
    Fin (r + 1) → elkikExtIdeal I P' d' :=
  Fin.snoc
    (fun i : Fin r ↦ ⟨rename Fin.castSucc (f i).1,
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (f i).2)⟩)
    ⟨elkikExtPoly P' d', Ideal.mem_sup_right (Ideal.subset_span rfl)⟩

/-- Extended Jacobian column selection `(σ, Fin.last n)` (`main.tex:275-278`). -/
@[expose]
def elkikExtCols {n r : ℕ} (σ : Fin r ↪ Fin n) : Fin (r + 1) ↪ Fin (n + 1) where
  toFun := Fin.snoc (fun j : Fin r ↦ (σ j).castSucc) (Fin.last n)
  inj' := by
    intro a b hab
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (Fin.castSucc_lt_last _).ne
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (Fin.castSucc_lt_last _).ne
    · simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (σ.injective (Fin.castSucc_injective _ hab))

/-- Extended colon multiplier `N₁ = N * Z ^ 2` (`main.tex:274`). -/
@[expose]
noncomputable def elkikExtMul {A : Type u} [CommRing A] {n : ℕ} (N : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin (n + 1)) A :=
  rename Fin.castSucc N * X (Fin.last n) ^ 2

private lemma pderiv_last_rename_castSucc {A : Type u} [CommRing A] {n : ℕ}
    (p : MvPolynomial (Fin n) A) :
    pderiv (Fin.last n) (rename Fin.castSucc p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  have h := vars_rename Fin.castSucc p hmem
  rw [Finset.mem_image] at h
  obtain ⟨j, _, hj⟩ := h
  exact (Fin.castSucc_lt_last j).ne hj

/-- Reduction to `H_{B₁/A} ∩ A ≠ 0` (`main.tex:273-279`): given `r ≤ n`, `f : Fin r → I`,
`σ : Fin r ↪ Fin n`, `N ∈ ((f) : I)`, `P' = M * N`, `0 ≠ d' ∈ maximalIdeal A`, and
`z : A'` with `algebraMap A A' d' = v (mk I P') * z`, adjoining `Z` with relation `P' * Z - d'`
yields `B₁ = A[Y, Z] / I₁` with `v₁ : B₁ →ₐ[A] A'` factoring `v`, `N₁ ∈ ((f₁) : I₁)`,
`det₁ = rename Fin.castSucc (M * P')`, `mk I₁ (C (d' ^ 2)) = mk I₁ (det₁ * N₁)`,
and `0 ≠ d' ^ 2 ∈ maximalIdeal A` with `mk I₁ (C (d' ^ 2)) ∈ elkikIdeal A I₁`. -/
theorem reduction_elkikIdeal_inter_base_ne_zero
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing A'] [Algebra A A']
    {n r : ℕ} (hr : r ≤ n) {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A')
    (f : Fin r → I) (σ : Fin r ↪ Fin n) {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    {d' : A} (hd'0 : d' ≠ 0) (hd'm : d' ∈ maximalIdeal A) {z : A'}
    (hz : algebraMap A A' d' =
      v (Ideal.Quotient.mk I
        (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N)) * z) :
    let M : MvPolynomial (Fin n) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
    let P' : MvPolynomial (Fin n) A := M * N
    let I₁ : Ideal (MvPolynomial (Fin (n + 1)) A) := elkikExtIdeal I P' d'
    let ι : MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin (n + 1)) A ⧸ I₁ :=
      elkikExtIncl I P' d'
    let v₁ : MvPolynomial (Fin (n + 1)) A ⧸ I₁ →ₐ[A] A' := elkikExtEval v P' d' z hz
    let f₁ : Fin (r + 1) → I₁ := elkikExtSystem f P' d'
    let σ₁ : Fin (r + 1) ↪ Fin (n + 1) := elkikExtCols σ
    let N₁ : MvPolynomial (Fin (n + 1)) A := elkikExtMul N
    let det₁ : MvPolynomial (Fin (n + 1)) A :=
      Matrix.det (Matrix.of fun i j : Fin (r + 1) ↦ pderiv (σ₁ j) (f₁ i).1)
    v₁.comp ι = v ∧
      v₁ (Ideal.Quotient.mk I₁ (X (Fin.last n))) = z ∧
      N₁ ∈ (Ideal.span (Set.range fun i ↦ (f₁ i).1)).colon I₁ ∧
      det₁ = rename Fin.castSucc (M * P') ∧
      Ideal.Quotient.mk I₁ (C (d' ^ 2)) = Ideal.Quotient.mk I₁ (det₁ * N₁) ∧
      d' ^ 2 ≠ 0 ∧ d' ^ 2 ∈ maximalIdeal A ∧
      Ideal.Quotient.mk I₁ (C (d' ^ 2)) ∈ elkikIdeal A I₁ := by
  intro M P' I₁ ι v₁ f₁ σ₁ N₁ det₁
  have hcomp : v₁.comp ι = v := by
    apply AlgHom.ext; intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [AlgHom.comp_apply]
    exact aeval_snoc_castSucc_eq I v z p
  have hv₁_Z : v₁ (Ideal.Quotient.mk I₁ (X (Fin.last n))) = z := by
    change aeval (Fin.snoc (fun j : Fin n ↦ v (Ideal.Quotient.mk I (X j))) z)
      (X (Fin.last n)) = z
    simp
  have hN₁ : N₁ ∈ (Ideal.span (Set.range fun i ↦ (f₁ i).1)).colon I₁ := by
    rw [Submodule.mem_colon]; intro q hq; rw [smul_eq_mul]
    have hNq : rename Fin.castSucc N * q ∈ Ideal.span (Set.range fun i ↦ (f₁ i).1) := by
      rcases Submodule.mem_sup.mp hq with ⟨a, ha, b, hb, rfl⟩
      rw [mul_add]
      refine Ideal.add_mem _ ?_ ?_
      · rw [Ideal.map] at ha
        refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Ideal.zero_mem _)
          (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Ideal.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hx) ha
        rintro _ ⟨p, hp, rfl⟩; rw [← map_mul]
        have hmap : Ideal.map (rename Fin.castSucc) (Ideal.span (Set.range fun i ↦ (f i).1)) ≤
            Ideal.span (Set.range fun i ↦ (f₁ i).1) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact Ideal.subset_span ⟨i.castSucc, by simp [f₁, elkikExtSystem]⟩
        exact hmap (Ideal.mem_map_of_mem _ ((Submodule.mem_colon.mp hN) p hp))
      · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        rw [mul_left_comm]
        exact Ideal.mul_mem_right _ _
          (Ideal.subset_span ⟨Fin.last r, by simp [f₁, elkikExtSystem]⟩)
    change (rename Fin.castSucc N * X (Fin.last n) ^ 2) * q ∈
      Ideal.span (Set.range fun i ↦ (f₁ i).1)
    rw [mul_comm (rename Fin.castSucc N) (X (Fin.last n) ^ 2), mul_assoc]
    exact Ideal.mul_mem_left _ _ hNq
  have hdet₁ : det₁ = rename Fin.castSucc (M * P') := by
    let J₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin (n + 1)) A) :=
      Matrix.of fun i j ↦ pderiv (σ₁ j) (f₁ i).1
    change J₁.det = rename Fin.castSucc (M * P')
    rw [Matrix.det_succ_column J₁ (Fin.last r), Fin.sum_univ_castSucc]
    have htop_zero : ∀ i : Fin r, J₁ i.castSucc (Fin.last r) = 0 := fun i ↦ by
      simp only [J₁, Matrix.of_apply, σ₁, elkikExtCols, f₁, elkikExtSystem, Fin.snoc_last,
        Fin.snoc_castSucc, Function.Embedding.coeFn_mk]
      exact pderiv_last_rename_castSucc (f i).1
    have hsum_zero : ∑ i : Fin r, (-1 : MvPolynomial (Fin (n + 1)) A) ^
        (i.castSucc.val + (Fin.last r).val) * J₁ i.castSucc (Fin.last r) *
        (J₁.submatrix i.castSucc.succAbove (Fin.last r).succAbove).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [htop_zero i, mul_zero, zero_mul]
    rw [hsum_zero, zero_add]
    have hsign : (-1 : MvPolynomial (Fin (n + 1)) A) ^
        ((Fin.last r).val + (Fin.last r).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hlast : J₁ (Fin.last r) (Fin.last r) = rename Fin.castSucc P' := by
      simp only [J₁, Matrix.of_apply, σ₁, elkikExtCols, f₁, elkikExtSystem, Fin.snoc_last,
        Function.Embedding.coeFn_mk, elkikExtPoly]
      rw [map_sub, pderiv_C, sub_zero, pderiv_mul, pderiv_X_self,
        pderiv_last_rename_castSucc, zero_mul, zero_add, mul_one]
    have hsub : (J₁.submatrix (Fin.last r).succAbove (Fin.last r).succAbove).det =
        rename Fin.castSucc M := by
      let rfn : MvPolynomial (Fin n) A →+* MvPolynomial (Fin (n + 1)) A :=
        (rename Fin.castSucc : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin (n + 1)) A).toRingHom
      have hmat : J₁.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
          rfn.mapMatrix (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) := by
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, J₁, Matrix.of_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, σ₁, elkikExtCols, f₁, elkikExtSystem,
          Fin.snoc_castSucc, Function.Embedding.coeFn_mk, rfn]
        exact pderiv_rename (Fin.castSucc_injective n) (σ j) (f i).1
      rw [hmat, ← RingHom.map_det rfn]; rfl
    rw [hsign, one_mul, hlast, hsub, ← map_mul, mul_comm P' M]
  have hmk_eq : Ideal.Quotient.mk I₁ (C (d' ^ 2)) = Ideal.Quotient.mk I₁ (det₁ * N₁) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hdet₁]
    have hid : rename Fin.castSucc (M * P') * N₁ - C (d' ^ 2) =
        (rename Fin.castSucc P' * X (Fin.last n) + C d') * elkikExtPoly P' d' := by
      simp only [N₁, elkikExtMul, P', elkikExtPoly, map_mul, map_pow]; ring
    rw [hid]
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hd_mem : d' ^ 2 ∈ maximalIdeal A := by
    rw [pow_two]; exact (maximalIdeal A).mul_mem_left d' hd'm
  have helkik : Ideal.Quotient.mk I₁ (C (d' ^ 2)) ∈ elkikIdeal A I₁ := by
    rw [hmk_eq]; exact mk_minor_mul_colon_mem_elkikIdeal (Nat.succ_le_succ hr) f₁ σ₁ hN₁
  exact ⟨hcomp, hv₁_Z, hN₁, hdet₁, hmk_eq, pow_ne_zero 2 hd'0, hd_mem, helkik⟩

/-- Full Section 2 reduction (`main.tex:267-280`): given 1-dimensional Noetherian local domains
`A, A'` over `ℚ` with `[Algebra A A'] [FaithfulSMul A A']` and
`(maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A'`, any `A`-algebra morphism
`v : A[Y]/I →ₐ[A] A'` factors through `B₁ = A[Y₁, ..., Y_{n₁}] / I₁` (`n₁ = n + 1`) equipped with
a single minor-colon witness `det₁ * N₁ ≡ C d` in `I₁` for a nonzero `d ∈ maximalIdeal A`
(hence `mk I₁ (C d) ∈ elkikIdeal A I₁`). -/
theorem reduction_to_elkikIdeal_inter_base_ne_zero
    {A : Type u} {A' : Type v} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra ℚ A] (hdimA : ringKrullDim A = 1)
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A']
    [Algebra A A'] [FaithfulSMul A A'] (hdimA' : ringKrullDim A' = 1)
    (hm : (maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A')
    {n : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (v : MvPolynomial (Fin n) A ⧸ I →ₐ[A] A') :
    ∃ (n₁ : ℕ) (I₁ : Ideal (MvPolynomial (Fin n₁) A))
      (ι : MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin n₁) A ⧸ I₁)
      (v₁ : MvPolynomial (Fin n₁) A ⧸ I₁ →ₐ[A] A')
      (r₁ : ℕ) (_ : r₁ ≤ n₁) (f₁ : Fin r₁ → I₁) (σ₁ : Fin r₁ ↪ Fin n₁)
      (N₁ : MvPolynomial (Fin n₁) A) (d : A),
      v₁.comp ι = v ∧ d ≠ 0 ∧ d ∈ maximalIdeal A ∧
        N₁ ∈ (Ideal.span (Set.range fun i ↦ (f₁ i).1)).colon I₁ ∧
        Ideal.Quotient.mk I₁ (C d) =
          Ideal.Quotient.mk I₁
            (Matrix.det (Matrix.of fun i j : Fin r₁ ↦ pderiv (σ₁ j) (f₁ i).1) * N₁) ∧
        Ideal.Quotient.mk I₁ (C d) ∈ elkikIdeal A I₁ := by
  obtain ⟨I', hII', v', hfac, _, r, hrn, f, σ, N, hN, hMN_ne⟩ := exists_elkik_quotient_ne_zero v
  obtain ⟨d', hd'm, hd'0, z, hz⟩ :=
    exists_nonzero_mul_eq_algebraMap_maximalIdeal hdimA hdimA' hm hMN_ne
  let P' := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N
  let q : MvPolynomial (Fin n) A ⧸ I →ₐ[A] MvPolynomial (Fin n) A ⧸ I' :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ A I') fun p hp ↦ by
      change Ideal.Quotient.mk I' p = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hII' hp)
  have hvq : v'.comp q = v := AlgHom.ext fun b ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b; exact hfac p
  obtain ⟨hcomp, _, hN₁, _, hmk_eq, hd_ne, hd_mem, helkik⟩ :=
    reduction_elkikIdeal_inter_base_ne_zero hrn v' f σ hN hd'0 hd'm hz
  refine ⟨n + 1, elkikExtIdeal I' P' d', (elkikExtIncl I' P' d').comp q,
    elkikExtEval v' P' d' z hz, r + 1, Nat.succ_le_succ hrn,
    elkikExtSystem f P' d', elkikExtCols σ, elkikExtMul N, d' ^ 2,
    ?_, hd_ne, hd_mem, hN₁, hmk_eq, helkik⟩
  rw [← AlgHom.comp_assoc, hcomp, hvq]

end BaseIdealReduction

end Papers.arxiv_1508_05511
