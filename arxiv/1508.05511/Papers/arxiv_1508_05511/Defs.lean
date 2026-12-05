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

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Minors

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Smooth.Flat

/-!
# Elkik's Ideal and Popescu's Standard Smoothness Criterion

This module formalizes Elkik's Jacobian ideal $H_{B/A}$ and Popescu's definition of standard
smoothness from Section 1 of `arXiv:1508.05511` (`v1`), together with bidirectional bridges to
Mathlib's `Algebra.IsStandardSmooth` and `Algebra.Smooth`.

## Main declarations

* `Papers.arxiv_1508_05511.elkikJacobianPolyIdeal`: polynomial preimage
  `∑_f ((f) : I) Δ_f` inside `A[Y₁, ..., Yₙ]`.
* `Papers.arxiv_1508_05511.elkikIdeal`: Elkik's non-smoothness ideal `H_{B/A}` in `A[Y]/I`.
* `Papers.arxiv_1508_05511.IsPopescuStandardSmooth`: Popescu's standard smoothness condition
  `1 ∈ ((f) : I) Δ_f B`.
* `Papers.arxiv_1508_05511.isStandardSmooth_of_single_minor`: single minor-colon unit implies
  `Algebra.IsStandardSmooth A (A[Y] / I)`.
* `Papers.arxiv_1508_05511.smooth_of_isPopescuStandardSmooth`: `IsPopescuStandardSmooth`
  implies `Algebra.Smooth A (A[Y] / I)`.
* `Papers.arxiv_1508_05511.exists_isPopescuStandardSmooth_of_isStandardSmooth`: any
  `Algebra.IsStandardSmooth A B` admits a finite presentation satisfying `IsPopescuStandardSmooth`.

## Source correspondence

* Section 1 (`main.tex:251-257`): `elkikIdeal`, `IsPopescuStandardSmooth`,
  `isStandardSmooth_of_single_minor`, `smooth_of_isPopescuStandardSmooth`,
  `exists_isPopescuStandardSmooth_of_isStandardSmooth`.

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_1508_05511

open MvPolynomial

section ElkikAndSmooth

/-- Polynomial preimage of Elkik's Jacobian ideal for `B = A[Y₁, ..., Yₙ] / I`:
`∑_f ((f) : I) Δ_f`, taken over all `r ≤ n` and systems `f = (f₁, ..., f_r)` in `I`. -/
@[expose]
noncomputable def elkikJacobianPolyIdeal (A : Type u) [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) : Ideal (MvPolynomial (Fin n) A) :=
  ⨆ (r : {r : ℕ // r ≤ n}) (f : Fin r.1 → I),
    jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ *
      (Ideal.span (Set.range fun i ↦ (f i).1)).colon I

/-- Definitional equality for `elkikJacobianPolyIdeal`. -/
theorem elkikJacobianPolyIdeal_def (A : Type u) [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) :
    elkikJacobianPolyIdeal A I =
      ⨆ (r : {r : ℕ // r ≤ n}) (f : Fin r.1 → I),
        jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ *
          (Ideal.span (Set.range fun i ↦ (f i).1)).colon I :=
  rfl

/-- Elkik's non-smoothness ideal `H_{B/A}` in `B = A[Y₁, ..., Yₙ] / I`, defined as the radical
of the image of `∑_f ((f) : I) Δ_f`. -/
@[expose]
noncomputable def elkikIdeal (A : Type u) [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) : Ideal (MvPolynomial (Fin n) A ⧸ I) :=
  (Ideal.map (Ideal.Quotient.mk I) (elkikJacobianPolyIdeal A I)).radical

/-- Definitional equality for `elkikIdeal`. -/
theorem elkikIdeal_def (A : Type u) [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) :
    elkikIdeal A I = (Ideal.map (Ideal.Quotient.mk I) (elkikJacobianPolyIdeal A I)).radical :=
  rfl

private noncomputable def finsetUnivEquiv (m : ℕ) : (Finset.univ : Finset (Fin m)) ≃ Fin m where
  toFun := Subtype.val
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A minor-colon product `M * N` from an `r ≤ n` subsystem `f` of `I` lies in
`elkikJacobianPolyIdeal A I`. -/
theorem minor_mul_colon_mem_elkikJacobianPolyIdeal {A : Type u} [CommRing A] {n r : ℕ}
    (hr : r ≤ n) {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I)
    (σ : Fin r → Fin n) {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I) :
    Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N ∈
      elkikJacobianPolyIdeal A I := by
  classical
  let U := (Finset.univ : Finset (Fin r))
  let col : U → Fin n := fun j ↦ σ j.1
  have hdet : Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) =
      Matrix.det (Matrix.of fun i j : U ↦ pderiv (col j) (f i.1).1) := by
    rw [← Matrix.det_reindex_self (finsetUnivEquiv r)]
    congr 1
  have hM : Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) ∈
      jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ := by
    rw [hdet]
    exact det_mem_jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ col
  exact Submodule.mem_iSup_of_mem ⟨r, hr⟩
    (Submodule.mem_iSup_of_mem f (Ideal.mul_mem_mul hM hN))

/-- The quotient image of a minor-colon product `M * N` lies in `elkikIdeal A I`. -/
theorem mk_minor_mul_colon_mem_elkikIdeal {A : Type u} [CommRing A] {n r : ℕ} (hr : r ≤ n)
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I) (σ : Fin r → Fin n)
    {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I) :
    Ideal.Quotient.mk I (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N) ∈
      elkikIdeal A I :=
  Ideal.le_radical (Ideal.mem_map_of_mem _ (minor_mul_colon_mem_elkikJacobianPolyIdeal hr f σ hN))

/-- Bridge from `MvPolynomial.elkikJacobianIdeal` for a generating system `f : Fin r → I`
of `I` with `r ≤ n`. -/
theorem elkikJacobianIdeal_subset_elkikJacobianPolyIdeal {A : Type u} [CommRing A] {n r : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I)
    (hI : Ideal.span (Set.range fun i ↦ (f i).1) = I) (s : Finset (Fin r)) (hs : s.card ≤ n) :
    jacobianMinorsIdeal (fun i ↦ (f i).1) s *
        (Ideal.span ((fun i ↦ (f i).1) '' (s : Set (Fin r)))).colon
          (Ideal.span (Set.range fun i ↦ (f i).1)) ≤
      elkikJacobianPolyIdeal A I := by
  classical
  have hsc : Fintype.card s ≤ n := by simpa using hs
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let g : Fin (Fintype.card s) → I := fun k ↦ f (e k).1
  refine le_trans ?_ (le_iSup_of_le ⟨Fintype.card s, hsc⟩ (le_iSup_of_le g le_rfl))
  refine Ideal.mul_mono ?_ ?_
  · rw [jacobianMinorsIdeal_le_iff]
    intro col
    let e' : (Finset.univ : Finset (Fin (Fintype.card s))) ≃ s :=
      (finsetUnivEquiv (Fintype.card s)).trans e
    have hdet : Matrix.det (Matrix.of fun i j : s ↦ pderiv (col j) (f i.1).1) =
        Matrix.det (Matrix.of fun i j : (Finset.univ : Finset (Fin (Fintype.card s))) ↦
          pderiv (col (e j.1)) (g i.1).1) := by
      rw [← Matrix.det_reindex_self e']
      congr 1
      ext i j
      simp [e', g, finsetUnivEquiv]
    rw [hdet]
    exact det_mem_jacobianMinorsIdeal (fun i ↦ (g i).1) Finset.univ (fun j ↦ col (e j.1))
  · have hsp : Ideal.span (Set.range fun k ↦ (g k).1) =
        Ideal.span ((fun i ↦ (f i).1) '' (s : Set (Fin r))) := by
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(e k).1, (e k).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨e.symm ⟨i, hi⟩, by simp [g]⟩
    rw [hI, hsp]

/-- Popescu's definition of standard smoothness: `B = A[Y₁, ..., Yₙ] / I` is standard smooth
over `A` if there exists `r ≤ n` and `f = (f₁, ..., f_r)` in `I` such that `1 ∈ ((f) : I) Δ_f B`.
-/
@[expose]
def IsPopescuStandardSmooth (A : Type u) [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) : Prop :=
  ∃ (r : ℕ) (_ : r ≤ n) (f : Fin r → I),
    (1 : MvPolynomial (Fin n) A ⧸ I) ∈
      Ideal.map (Ideal.Quotient.mk I)
        (jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ *
          (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)

/-- Characterization of `IsPopescuStandardSmooth`. -/
@[simp]
theorem isPopescuStandardSmooth_iff (A : Type u) [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) A)) :
    IsPopescuStandardSmooth A I ↔
      ∃ (r : ℕ) (_ : r ≤ n) (f : Fin r → I),
        (1 : MvPolynomial (Fin n) A ⧸ I) ∈
          Ideal.map (Ideal.Quotient.mk I)
            (jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ *
              (Ideal.span (Set.range fun i ↦ (f i).1)).colon I) :=
  Iff.rfl

/-- Sufficient single-minor criterion for `IsPopescuStandardSmooth`: if `mk I (M * N)` is a unit
in `A[Y]/I` for an `r × r` minor `M` of `f` (`r ≤ n`) and `N ∈ ((f) : I)`, then `I` is
Popescu standard smooth. -/
theorem isPopescuStandardSmooth_of_single_minor {A : Type u} [CommRing A] {n r : ℕ} (hr : r ≤ n)
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I) (σ : Fin r → Fin n)
    {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    (hu : IsUnit (Ideal.Quotient.mk I
      (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N))) :
    IsPopescuStandardSmooth A I := by
  classical
  refine ⟨r, hr, f, ?_⟩
  let U := (Finset.univ : Finset (Fin r))
  let col : U → Fin n := fun j ↦ σ j.1
  have hdet : Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) =
      Matrix.det (Matrix.of fun i j : U ↦ pderiv (col j) (f i.1).1) := by
    rw [← Matrix.det_reindex_self (finsetUnivEquiv r)]
    congr 1
  have hM : Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) ∈
      jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ := by
    rw [hdet]
    exact det_mem_jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ col
  have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (Ideal.mul_mem_mul hM hN)
  exact Ideal.eq_top_of_isUnit_mem _ hmem hu ▸ Submodule.mem_top

private lemma sub_one_dvd_pow_sub_one {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (a - 1) ∣ (a ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : a ^ (k + 1) - 1 = a ^ k * (a - 1) + (a ^ k - 1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_left _ _) ih

private lemma clear_inr_pow_mem_sup {A : Type u} [CommRing A] {n : ℕ}
    (t₀ : MvPolynomial (Fin n) A) (S_rel : Ideal (MvPolynomial (Fin n ⊕ Unit) A))
    (hZ : X (Sum.inr ()) * rename Sum.inl t₀ - 1 ∈ S_rel)
    (q : MvPolynomial (Fin n ⊕ Unit) A) :
    ∃ (D : ℕ) (Q : MvPolynomial (Fin n) A),
      rename Sum.inl t₀ ^ D * q - rename Sum.inl Q ∈ S_rel := by
  classical
  let D : ℕ := q.support.sup fun e ↦ e (Sum.inr ())
  have hclear_mon : ∀ e ∈ q.support, ∃ Qₑ : MvPolynomial (Fin n) A,
      rename Sum.inl t₀ ^ D * monomial e (q.coeff e) - rename Sum.inl Qₑ ∈ S_rel := by
    intro e he
    let k := e (Sum.inr ())
    have hkD : k ≤ D := Finset.le_sup (f := fun e : Fin n ⊕ Unit →₀ ℕ ↦ e (Sum.inr ())) he
    let P₀ : MvPolynomial (Fin n) A := C (q.coeff e) * ∏ j : Fin n, X j ^ e (Sum.inl j)
    refine ⟨t₀ ^ (D - k) * P₀, ?_⟩
    have hmon : monomial e (q.coeff e) = X (Sum.inr ()) ^ k * rename Sum.inl P₀ := by
      rw [monomial_eq]
      have hprod : (e.prod fun x m ↦ (X x : MvPolynomial (Fin n ⊕ Unit) A) ^ m) =
          X (Sum.inr ()) ^ k * ∏ j : Fin n, X (Sum.inl j) ^ e (Sum.inl j) := by
        have h1 : (e.prod fun x m ↦ (X x : MvPolynomial (Fin n ⊕ Unit) A) ^ m) =
            ∏ x : Fin n ⊕ Unit, X x ^ e x := by
          rw [Finsupp.prod, ← Finset.prod_subset (Finset.subset_univ e.support)]
          intro x _ hx
          simp [Finsupp.notMem_support_iff.mp hx]
        let g_inr : Unit → MvPolynomial (Fin n ⊕ Unit) A := fun b ↦ X (Sum.inr b) ^ e (Sum.inr b)
        rw [h1, Fintype.prod_sum_type, Fintype.prod_unique (f := g_inr), mul_comm]
      rw [hprod]
      simp [P₀, map_mul, map_prod, rename_X, map_pow]
      ring
    have hpow_diff : rename Sum.inl t₀ ^ D * X (Sum.inr ()) ^ k =
        rename Sum.inl (t₀ ^ (D - k)) * (X (Sum.inr ()) * rename Sum.inl t₀) ^ k := by
      have hD : D = (D - k) + k := by omega
      calc
        rename Sum.inl t₀ ^ D * X (Sum.inr ()) ^ k
            = rename Sum.inl t₀ ^ ((D - k) + k) * X (Sum.inr ()) ^ k := by rw [← hD]
        _ = (rename Sum.inl (t₀ ^ (D - k)) * rename Sum.inl t₀ ^ k) * X (Sum.inr ()) ^ k := by
              rw [pow_add, map_pow]
        _ = rename Sum.inl (t₀ ^ (D - k)) * (X (Sum.inr ()) * rename Sum.inl t₀) ^ k := by
              rw [mul_pow]; ring
    have hstep : rename Sum.inl t₀ ^ D * monomial e (q.coeff e) -
        rename Sum.inl (t₀ ^ (D - k) * P₀) =
        rename Sum.inl (t₀ ^ (D - k) * P₀) *
          ((X (Sum.inr ()) * rename Sum.inl t₀) ^ k - 1) := by
      rw [hmon, ← mul_assoc, hpow_diff]
      simp only [map_mul]
      ring
    rw [hstep]
    obtain ⟨u, hu_eq⟩ := sub_one_dvd_pow_sub_one (X (Sum.inr ()) * rename Sum.inl t₀) k
    rw [hu_eq]
    exact S_rel.mul_mem_left _ (S_rel.mul_mem_right _ hZ)
  choose Qₑ hQₑ using fun e : (q.support : Set (Fin n ⊕ Unit →₀ ℕ)) ↦ hclear_mon e.1 e.2
  refine ⟨D, ∑ e ∈ q.support.attach, Qₑ e, ?_⟩
  have hmul : rename Sum.inl t₀ ^ D * q =
      ∑ e ∈ q.support.attach, rename Sum.inl t₀ ^ D * monomial e.1 (q.coeff e.1) := by
    conv_lhs =>
      rhs
      rw [q.as_sum, ← Finset.sum_attach q.support (fun e ↦ monomial e (q.coeff e))]
    rw [Finset.mul_sum]
  rw [hmul, map_sum, ← Finset.sum_sub_distrib]
  exact S_rel.sum_mem fun e _ ↦ hQₑ e

private lemma mem_of_pow_mul_mem_of_z_mul_sub_one {A : Type u} [CommRing A] {n : ℕ}
    (t₀ : MvPolynomial (Fin n) A) (S_rel : Ideal (MvPolynomial (Fin n ⊕ Unit) A))
    (hZ : X (Sum.inr ()) * rename Sum.inl t₀ - 1 ∈ S_rel)
    {q : MvPolynomial (Fin n ⊕ Unit) A} {K : ℕ}
    (hK : rename Sum.inl t₀ ^ K * q ∈ S_rel) :
    q ∈ S_rel := by
  obtain ⟨u, hu_eq⟩ := sub_one_dvd_pow_sub_one (X (Sum.inr ()) * rename Sum.inl t₀) K
  have h1 : 1 - (X (Sum.inr ()) * rename Sum.inl t₀) ^ K ∈ S_rel := by
    rw [← neg_sub, hu_eq]
    exact S_rel.neg_mem (S_rel.mul_mem_right _ hZ)
  have hdecomp : q =
      (1 - (X (Sum.inr ()) * rename Sum.inl t₀) ^ K) * q +
        X (Sum.inr ()) ^ K * (rename Sum.inl t₀ ^ K * q) := by
    rw [mul_pow]
    ring
  rw [hdecomp]
  exact S_rel.add_mem (S_rel.mul_mem_right _ h1) (S_rel.mul_mem_left _ hK)

private lemma aeval_rename_inl_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {n : ℕ} (val : Fin n ⊕ Unit → B) (f : Fin n → B)
    (hval : ∀ j, val (Sum.inl j) = f j) (p : MvPolynomial (Fin n) A) :
    aeval val (rename Sum.inl p) = aeval f p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp, hval j]

private lemma pderiv_inr_rename_inl {A : Type*} [CommRing A] {n : ℕ}
    (p : MvPolynomial (Fin n) A) :
    pderiv (Sum.inr () : Fin n ⊕ Unit) (rename Sum.inl p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  have h := vars_rename Sum.inl p hmem
  simp at h

/-- Bridge to Mathlib's `Algebra.IsStandardSmooth`: if a single minor `M` of `f : Fin r → I`
(`σ : Fin r ↪ Fin n`) multiplied by `N ∈ ((f) : I)` becomes a unit in `B = A[Y] / I`, then
`B` admits a global `Algebra.SubmersivePresentation` (and hence `Algebra.IsStandardSmooth A B`).
-/
theorem isStandardSmooth_of_single_minor {A : Type u} [CommRing A] {n r : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I) (σ : Fin r ↪ Fin n)
    {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    (hu : IsUnit (Ideal.Quotient.mk I
      (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N))) :
    Algebra.IsStandardSmooth A (MvPolynomial (Fin n) A ⧸ I) := by
  classical
  let B := MvPolynomial (Fin n) A ⧸ I
  have hu_split : IsUnit (Ideal.Quotient.mk I
      (Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1))) ∧
      IsUnit (Ideal.Quotient.mk I N) := by
    simpa [map_mul, IsUnit.mul_iff] using hu
  obtain ⟨uN, huN⟩ := hu_split.2
  obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective (↑uN⁻¹ : B)
  have hNz₀ : N * z₀ - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hz₀, ← huN, Units.mul_inv,
      sub_self]
  let rel : Fin r ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) A :=
    Sum.elim (fun i ↦ rename Sum.inl (f i).1)
      (fun _ ↦ X (Sum.inr ()) * rename Sum.inl N - 1)
  let val : Fin n ⊕ Unit → B :=
    Sum.elim (fun j ↦ Ideal.Quotient.mk I (X j)) (fun _ ↦ Ideal.Quotient.mk I z₀)
  have h_aeval_rename : ∀ p : MvPolynomial (Fin n) A,
      aeval val (rename Sum.inl p) = Ideal.Quotient.mk I p := by
    intro p
    rw [aeval_rename_inl_eq val (fun j ↦ Ideal.Quotient.mk I (X j)) (fun _ ↦ rfl)]
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) B]
      rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp]
  have haeval_surj : Function.Surjective (aeval (R := A) val) := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨rename Sum.inl p, h_aeval_rename p⟩
  let S_rel : Ideal (MvPolynomial (Fin n ⊕ Unit) A) := Ideal.span (Set.range rel)
  have hZrel : X (Sum.inr ()) * rename Sum.inl N - 1 ∈ S_rel :=
    Ideal.subset_span ⟨Sum.inr (), rfl⟩
  have hle_ker : S_rel ≤ RingHom.ker (aeval val) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    rintro (i | ⟨⟨⟩⟩)
    · change aeval val (rename Sum.inl (f i).1) = 0
      rw [h_aeval_rename]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (f i).2
    · change aeval val (X (Sum.inr ()) * rename Sum.inl N - 1) = 0
      rw [map_sub, map_mul, map_one, aeval_X, h_aeval_rename]
      change Ideal.Quotient.mk I z₀ * Ideal.Quotient.mk I N - 1 = 0
      rw [← map_one (Ideal.Quotient.mk I), ← map_mul, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, mul_comm]
      exact hNz₀
  have hker : S_rel = RingHom.ker (aeval (R := A) val) := by
    apply le_antisymm hle_ker
    intro q hq
    change aeval val q = 0 at hq
    obtain ⟨D, Q, hQ_sub⟩ := clear_inr_pow_mem_sup N S_rel hZrel q
    have hQ_in_I : Q ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← h_aeval_rename Q]
      have h0 : aeval val (rename Sum.inl N ^ D * q - rename Sum.inl Q) = 0 := hle_ker hQ_sub
      rw [map_sub, map_mul, hq, mul_zero, zero_sub, neg_eq_zero] at h0
      exact h0
    have hNQ_rel : rename Sum.inl (N * Q) ∈ S_rel := by
      have hmap : Ideal.map (rename Sum.inl) (Ideal.span (Set.range fun i ↦ (f i).1)) ≤
          S_rel := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
      exact hmap (Ideal.mem_map_of_mem _ ((Submodule.mem_colon.mp hN) Q hQ_in_I))
    have hND1 : rename Sum.inl N ^ (D + 1) * q ∈ S_rel := by
      have hid : rename Sum.inl N ^ (D + 1) * q =
          rename Sum.inl N * (rename Sum.inl N ^ D * q - rename Sum.inl Q) +
            rename Sum.inl (N * Q) := by
        rw [map_mul, pow_succ']
        ring
      rw [hid]
      exact S_rel.add_mem (S_rel.mul_mem_left _ hQ_sub) hNQ_rel
    exact mem_of_pow_mul_mem_of_z_mul_sub_one N S_rel hZrel hND1
  let gens : Algebra.Generators A B (Fin n ⊕ Unit) :=
    Algebra.Generators.ofSurjective val haeval_surj
  let pres : Algebra.Presentation A B (Fin n ⊕ Unit) (Fin r ⊕ Unit) :=
    { toGenerators := gens
      relation := rel
      span_range_relation_eq_ker := by
        change S_rel = RingHom.ker (aeval (R := A) val)
        exact hker }
  let mapFn : Fin r ⊕ Unit → Fin n ⊕ Unit := Sum.elim (fun j ↦ Sum.inl (σ j)) Sum.inr
  let prepres : Algebra.PreSubmersivePresentation A B (Fin n ⊕ Unit) (Fin r ⊕ Unit) :=
    { toPresentation := pres
      map := mapFn
      map_inj := Function.Injective.sumElim (Sum.inl_injective.comp σ.injective)
        Sum.inr_injective (by simp) }
  have hjac : IsUnit prepres.jacobian := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have h11 : prepres.jacobiMatrix.toBlocks₁₁ =
        Matrix.of fun i j : Fin r ↦ rename Sum.inl (pderiv (σ i) (f j).1) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, prepres, pres, rel, mapFn,
        Sum.elim_inl]
      exact pderiv_rename Sum.inl_injective _ _
    have h21 : prepres.jacobiMatrix.toBlocks₂₁ = 0 := by
      refine Matrix.ext fun ⟨⟩ j ↦ ?_
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, prepres, pres, rel, mapFn,
        Sum.elim_inr, Sum.elim_inl, Matrix.zero_apply]
      exact pderiv_inr_rename_inl (f j).1
    have h22 : prepres.jacobiMatrix.toBlocks₂₂ =
        Matrix.diagonal (fun _ : Unit ↦ rename Sum.inl N) := by
      refine Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_apply, prepres, pres, rel, mapFn,
        Sum.elim_inr, Matrix.diagonal_apply_eq]
      simp [pderiv_X, pderiv_inr_rename_inl N]
    have hdet_mat : prepres.jacobiMatrix.det =
        (Matrix.of fun i j : Fin r ↦ rename Sum.inl (pderiv (σ i) (f j).1)).det *
          rename Sum.inl N := by
      rw [← Matrix.fromBlocks_toBlocks prepres.jacobiMatrix, h21, Matrix.det_fromBlocks_zero₂₁,
        h11, h22, Matrix.det_diagonal]
      simp
    rw [prepres.algebraMap_eq, hdet_mat, map_mul]
    have hdet_trans :
        (Matrix.of fun i j : Fin r ↦ rename Sum.inl (pderiv (σ i) (f j).1)).det =
          rename (Sum.inl : Fin n → Fin n ⊕ Unit)
            (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1).det := by
      rw [← Matrix.det_transpose (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1),
        ← RingHom.coe_coe (rename (Sum.inl : Fin n → Fin n ⊕ Unit)), RingHom.map_det]
      congr 1
    have hval : prepres.val = val := rfl
    rw [hdet_trans]
    simp only [RingHom.coe_coe, hval, h_aeval_rename]
    rw [← map_mul]
    exact hu
  exact ({ toPreSubmersivePresentation := prepres, jacobian_isUnit := hjac } :
    Algebra.SubmersivePresentation A B (Fin n ⊕ Unit) (Fin r ⊕ Unit)).isStandardSmooth

private lemma isStandardSmooth_away_single_minor {A : Type u} [CommRing A] {n r : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I) (σ : Fin r ↪ Fin n)
    (N : MvPolynomial (Fin n) A) (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I) :
    let M : MvPolynomial (Fin n) A := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
    let B_loc := Localization.Away (Ideal.Quotient.mk I (M * N))
    Algebra.IsStandardSmooth A B_loc := by
  classical
  intro M B_loc
  let B := MvPolynomial (Fin n) A ⧸ I
  let I_loc : Ideal (MvPolynomial (Fin n ⊕ Unit) A) :=
    Ideal.map (rename Sum.inl) I ⊔ Ideal.span {X (Sum.inr ()) * rename Sum.inl (M * N) - 1}
  let ψ_loc : MvPolynomial (Fin n ⊕ Unit) A →ₐ[A] B_loc :=
    aeval (Sum.elim (fun j ↦ algebraMap B B_loc (Ideal.Quotient.mk I (X j)))
      (fun _ ↦ IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * N))))
  have hψ_rename : ∀ p : MvPolynomial (Fin n) A,
      ψ_loc (rename Sum.inl p) = algebraMap B B_loc (Ideal.Quotient.mk I p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [rename_C, aeval_C, IsScalarTower.algebraMap_apply A B B_loc]
      rfl
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [map_mul, hp]; simp [ψ_loc]
  have hψ_surj : Function.Surjective ψ_loc := by
    intro x
    obtain ⟨⟨b, m⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (.powers (Ideal.Quotient.mk I (M * N))) x
    obtain ⟨k, hk⟩ := m.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨rename Sum.inl p * X (Sum.inr ()) ^ k, ?_⟩
    rw [map_mul, map_pow, hψ_rename, show ψ_loc (X (Sum.inr ())) =
      IsLocalization.Away.invSelf (Ideal.Quotient.mk I (M * N)) from aeval_X _ _]
    apply (IsLocalization.map_units B_loc m).mul_left_cancel
    change algebraMap B B_loc (m : B) * _ = algebraMap B B_loc (m : B) * _
    rw [IsLocalization.mk'_spec', ← hk, map_pow, mul_left_comm, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hZloc : X (Sum.inr ()) * rename Sum.inl (M * N) - 1 ∈ I_loc :=
    Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hψ_unit : ψ_loc (X (Sum.inr ()) * rename Sum.inl (M * N)) = 1 := by
    rw [map_mul, aeval_X, hψ_rename]
    simp only [Sum.elim_inr]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Ideal.Quotient.mk I (M * N))
  have hI_le : I_loc ≤ RingHom.ker ψ_loc := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change ψ_loc (rename Sum.inl p) = 0
      rw [hψ_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ψ_loc (X (Sum.inr ()) * rename Sum.inl (M * N) - 1) = 0
      rw [map_sub, hψ_unit, map_one, sub_self]
  have hψ_ker : RingHom.ker ψ_loc = I_loc := by
    refine le_antisymm ?_ hI_le
    intro q hq
    change ψ_loc q = 0 at hq
    obtain ⟨D, Q, hQ_sub⟩ := clear_inr_pow_mem_sup (M * N) I_loc hZloc q
    have hQ_zero_loc : algebraMap B B_loc (Ideal.Quotient.mk I Q) = 0 := by
      have h0 : ψ_loc (rename Sum.inl (M * N) ^ D * q - rename Sum.inl Q) = 0 := hI_le hQ_sub
      have hq' : ψ_loc (rename Sum.inl (M * N) ^ D * q) = 0 := by rw [map_mul, hq, mul_zero]
      have h1 : ψ_loc (rename Sum.inl Q) = 0 := by
        calc
          ψ_loc (rename Sum.inl Q)
              = ψ_loc (rename Sum.inl (M * N) ^ D * q) -
                  ψ_loc (rename Sum.inl (M * N) ^ D * q - rename Sum.inl Q) := by
                rw [map_sub]; ring
          _ = 0 := by rw [hq', h0, sub_self]
      rwa [hψ_rename] at h1
    obtain ⟨⟨_, K, rfl⟩, hK⟩ :=
      (IsLocalization.map_eq_zero_iff (.powers (Ideal.Quotient.mk I (M * N))) B_loc _).mp
        hQ_zero_loc
    have hK_mem : (M * N) ^ K * Q ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
      exact hK
    have hDK : rename Sum.inl (M * N) ^ (D + K) * q ∈ I_loc := by
      have hid : rename Sum.inl (M * N) ^ (D + K) * q =
          rename Sum.inl ((M * N) ^ K) *
            (rename Sum.inl (M * N) ^ D * q - rename Sum.inl Q) +
            rename Sum.inl ((M * N) ^ K * Q) := by
        simp only [map_pow, map_mul, pow_add]
        ring
      rw [hid]
      exact I_loc.add_mem (I_loc.mul_mem_left _ hQ_sub)
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hK_mem))
    exact mem_of_pow_mul_mem_of_z_mul_sub_one (M * N) I_loc hZloc hDK
  let e_quot : (MvPolynomial (Fin n ⊕ Unit) A ⧸ I_loc) ≃ₐ[A] B_loc :=
    (Ideal.quotientEquivAlgOfEq A hψ_ker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)
  let e_unit_fin : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ()
      left_inv := fun () ↦ rfl
      right_inv := fun x ↦ Fin.ext (by omega) }
  let e_fin : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) e_unit_fin).trans finSumFinEquiv
  let e_r : Fin r ⊕ Unit ≃ Fin (r + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin r)) e_unit_fin).trans finSumFinEquiv
  let e_mv := renameEquiv A e_fin
  let I' := I_loc.map e_mv.toRingHom
  let e_top : (MvPolynomial (Fin (n + 1)) A ⧸ I') ≃ₐ[A] B_loc :=
    (Ideal.quotientEquivAlg I_loc I' e_mv rfl).symm.trans e_quot
  let f' : Fin (r + 1) → I' := fun i ↦
    Fin.lastCases
      ⟨e_mv (X (Sum.inr ()) * rename Sum.inl (M * N) - 1),
        Ideal.mem_map_of_mem _ hZloc⟩
      (fun j ↦ ⟨e_mv (rename Sum.inl (f j).1),
        Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (f j).2))⟩)
      i
  let σ' : Fin (r + 1) ↪ Fin (n + 1) :=
    { toFun := Fin.lastCases (e_fin (Sum.inr ())) (fun j ↦ e_fin (Sum.inl (σ j)))
      inj' := by
        intro a b hab
        cases a using Fin.lastCases <;> cases b using Fin.lastCases
        · rfl
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd (e_fin.injective hab) (by simp)
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd (e_fin.injective hab) (by simp)
        · simp only [Fin.lastCases_castSucc] at hab
          exact congrArg _ (σ.injective (Sum.inl.inj (e_fin.injective hab))) }
  have hN' : e_mv (rename Sum.inl N) ∈ (Ideal.span (Set.range fun i ↦ (f' i).1)).colon I' := by
    rw [Submodule.mem_colon]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := (Ideal.mem_map_iff_of_surjective e_mv.toRingHom e_mv.surjective).mp hx
    have h1 : ∀ x ∈ I_loc, rename Sum.inl N * x ∈
        Ideal.span (Set.range (Sum.elim (fun j : Fin r ↦ rename Sum.inl (f j).1)
          (fun _ : Unit ↦ X (Sum.inr ()) * rename Sum.inl (M * N) - 1))) := by
      intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [mul_add]
      refine Ideal.add_mem _ ?_ ?_
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨p, hp, rfl⟩
          rw [← map_mul]
          have hmap : Ideal.map (rename Sum.inl)
              (Ideal.span (Set.range fun j : Fin r ↦ (f j).1)) ≤
              Ideal.span (Set.range (Sum.elim (fun j : Fin r ↦ rename Sum.inl (f j).1)
                (fun _ : Unit ↦ X (Sum.inr ()) * rename Sum.inl (M * N) - 1))) := by
            rw [Ideal.map_span, Ideal.span_le]
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            exact Ideal.subset_span ⟨Sum.inl j, rfl⟩
          exact hmap (Ideal.mem_map_of_mem _ ((Submodule.mem_colon.mp hN) p hp))
        · rw [mul_zero]; exact Ideal.zero_mem _
        · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
        · intro c x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
      · rw [Ideal.mem_span_singleton] at hb
        obtain ⟨c, rfl⟩ := hb
        rw [mul_left_comm]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Sum.inr (), rfl⟩)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h1 q hq)
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨Fin.lastCases (e_mv (c (Sum.inr ()))) (fun j ↦ e_mv (c (Sum.inl j))), ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, f']
    have hsum : (∑ x : Fin r ⊕ Unit, c x * Sum.elim (fun j ↦ rename Sum.inl (f j).1)
        (fun _ ↦ X (Sum.inr ()) * rename Sum.inl (M * N) - 1) x) =
        (∑ j : Fin r, c (Sum.inl j) * rename Sum.inl (f j).1) +
          c (Sum.inr ()) * (X (Sum.inr ()) * rename Sum.inl (M * N) - 1) := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Fintype.sum_unique (f := fun x : Unit ↦
        c (Sum.inr x) * (X (Sum.inr ()) * rename Sum.inl (M * N) - 1))]
    have hc' := congrArg (e_mv : MvPolynomial (Fin n ⊕ Unit) A → MvPolynomial (Fin (n + 1)) A) hc
    rw [hsum] at hc'
    simp only [map_add, map_sum, map_mul] at hc' ⊢
    rw [smul_eq_mul]
    exact hc'
  have hu' : IsUnit (Ideal.Quotient.mk I'
      (Matrix.det (Matrix.of fun i j : Fin (r + 1) ↦ pderiv (σ' j) (f' i).1) *
        e_mv (rename Sum.inl N))) := by
    have hmat_det : Matrix.det (Matrix.of fun i j : Fin (r + 1) ↦ pderiv (σ' j) (f' i).1) =
        e_mv (rename Sum.inl M * rename Sum.inl (M * N)) := by
      let blk : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (MvPolynomial (Fin (n + 1)) A) :=
        Matrix.of fun i j ↦ pderiv (σ' (e_r j)) (f' (e_r i)).1
      have hre : Matrix.det (Matrix.of fun i j : Fin (r + 1) ↦ pderiv (σ' j) (f' i).1) =
          blk.det := by
        rw [← Matrix.det_reindex_self e_r.symm]
        congr 1
      have her_inl : ∀ i : Fin r, e_r (Sum.inl i) = i.castSucc := fun _ ↦ Fin.ext rfl
      have her_inr : e_r (Sum.inr ()) = Fin.last r := Fin.ext rfl
      have hσ_last : σ' (Fin.last r) = e_fin (Sum.inr ()) :=
        Fin.lastCases_last (motive := fun _ ↦ Fin (n + 1))
      have hσ_cast : ∀ j : Fin r, σ' j.castSucc = e_fin (Sum.inl (σ j)) := fun j ↦
        Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n + 1)) j
      have hf_last : (f' (Fin.last r)).1 =
          e_mv (X (Sum.inr ()) * rename Sum.inl (M * N) - 1) :=
        congrArg Subtype.val (Fin.lastCases_last (motive := fun _ ↦ (I' : Type u)))
      have hf_cast : ∀ i : Fin r, (f' i.castSucc).1 = e_mv (rename Sum.inl (f i).1) := fun i ↦
        congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ ↦ (I' : Type u)) i)
      have hblk12 : blk.toBlocks₁₂ = 0 := by
        refine Matrix.ext fun i ⟨⟩ ↦ ?_
        change pderiv (σ' (e_r (Sum.inr ()))) (f' (e_r (Sum.inl i))).1 = 0
        rw [her_inl, her_inr, hσ_last, hf_cast]
        rw [show (e_mv : MvPolynomial (Fin n ⊕ Unit) A → MvPolynomial (Fin (n + 1)) A) =
          rename e_fin from rfl, pderiv_rename e_fin.injective,
          pderiv_inr_rename_inl (f i).1, map_zero]
      have hblk22 : blk.toBlocks₂₂ =
          Matrix.diagonal (fun _ : Unit ↦ e_mv (rename Sum.inl (M * N))) := by
        refine Matrix.ext fun ⟨⟩ ⟨⟩ ↦ ?_
        change pderiv (σ' (e_r (Sum.inr ()))) (f' (e_r (Sum.inr ()))).1 =
          Matrix.diagonal (fun _ : Unit ↦ e_mv (rename Sum.inl (M * N))) () ()
        rw [her_inr, Matrix.diagonal_apply_eq, hσ_last, hf_last]
        rw [show (e_mv : MvPolynomial (Fin n ⊕ Unit) A → MvPolynomial (Fin (n + 1)) A) =
          rename e_fin from rfl, pderiv_rename e_fin.injective]
        simp [pderiv_X, pderiv_inr_rename_inl]
      have hblk11 : blk.toBlocks₁₁ =
          Matrix.of fun i j : Fin r ↦ e_mv (rename Sum.inl (pderiv (σ j) (f i).1)) := by
        refine Matrix.ext fun i j ↦ ?_
        change pderiv (σ' (e_r (Sum.inl j))) (f' (e_r (Sum.inl i))).1 =
          e_mv (rename Sum.inl (pderiv (σ j) (f i).1))
        rw [her_inl, her_inl, hσ_cast, hf_cast]
        rw [show (e_mv : MvPolynomial (Fin n ⊕ Unit) A → MvPolynomial (Fin (n + 1)) A) =
          rename e_fin from rfl, pderiv_rename e_fin.injective, pderiv_rename Sum.inl_injective]
      rw [hre, ← Matrix.fromBlocks_toBlocks blk, hblk12, Matrix.det_fromBlocks_zero₁₂, hblk11,
        hblk22, Matrix.det_diagonal]
      simp only [Fintype.prod_unique, map_mul]
      congr 1
      rw [show (e_mv : MvPolynomial (Fin n ⊕ Unit) A → MvPolynomial (Fin (n + 1)) A) =
        rename e_fin from rfl]
      simp_rw [← RingHom.coe_coe (rename e_fin), ← RingHom.coe_coe (rename Sum.inl)]
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
    rw [hmat_det, ← map_mul, ← map_mul, ← map_mul]
    have he_top_mk : ∀ q : MvPolynomial (Fin n ⊕ Unit) A,
        e_top (Ideal.Quotient.mk I' (e_mv q)) = ψ_loc q := by
      intro q
      change e_quot ((I_loc.quotientEquivAlg I' e_mv rfl).symm
        (Ideal.Quotient.mk I' (e_mv q))) = ψ_loc q
      have h1 : (I_loc.quotientEquivAlg I' e_mv rfl).symm (Ideal.Quotient.mk I' (e_mv q)) =
          Ideal.Quotient.mk I_loc q := by
        rw [(I_loc.quotientEquivAlg I' e_mv rfl).symm_apply_eq]
        rfl
      rw [h1]
      change Ideal.quotientKerAlgEquivOfSurjective hψ_surj
        (Ideal.quotientEquivAlgOfEq A hψ_ker.symm (Ideal.Quotient.mk I_loc q)) = ψ_loc q
      rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]
    have heval : e_top (Ideal.Quotient.mk I' (e_mv (rename Sum.inl (M * (M * N) * N)))) =
        algebraMap B B_loc (Ideal.Quotient.mk I (M * N) ^ 2) := by
      rw [he_top_mk, hψ_rename]
      have hid : M * (M * N) * N = (M * N) ^ 2 := by ring
      rw [hid, map_pow]
    have hunit_top : IsUnit (e_top (Ideal.Quotient.mk I'
        (e_mv (rename Sum.inl (M * (M * N) * N))))) := by
      rw [heval, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := B_loc)
        (Ideal.Quotient.mk I (M * N))).pow 2
    simpa using RingHom.isUnit_map e_top.symm.toRingHom hunit_top
  have hstd_I' : Algebra.IsStandardSmooth A (MvPolynomial (Fin (n + 1)) A ⧸ I') :=
    isStandardSmooth_of_single_minor f' σ' hN' hu'
  exact Algebra.IsStandardSmooth.of_algEquiv (R := A) e_top

/-- Every algebra satisfying Popescu's standard smoothness condition `IsPopescuStandardSmooth A I`
is `Algebra.Smooth A (A[Y] / I)` (via localizing at the individual minor-colon summands). -/
theorem smooth_of_isPopescuStandardSmooth {A : Type u} [CommRing A] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) A)} (h : IsPopescuStandardSmooth A I) :
    Algebra.Smooth A (MvPolynomial (Fin n) A ⧸ I) := by
  classical
  let B := MvPolynomial (Fin n) A ⧸ I
  obtain ⟨r, _, f, h1⟩ := h
  let S_gen : Set (MvPolynomial (Fin n) A) :=
    {t | ∃ (σ : Fin r ↪ Fin n) (N : MvPolynomial (Fin n) A),
      N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I ∧
        t = Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) * N}
  have hle : jacobianMinorsIdeal (fun i ↦ (f i).1) Finset.univ *
      (Ideal.span (Set.range fun i ↦ (f i).1)).colon I ≤ Ideal.span S_gen := by
    rw [Ideal.mul_le]
    intro m hm N hN
    rw [jacobianMinorsIdeal_eq_span] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨col, rfl⟩
      dsimp only
      by_cases hcol : Function.Injective (fun j : Fin r ↦ col ⟨j, Finset.mem_univ j⟩)
      · let σ : Fin r ↪ Fin n := ⟨fun j ↦ col ⟨j, Finset.mem_univ j⟩, hcol⟩
        have hdet : Matrix.det (Matrix.of fun i j : (Finset.univ : Finset (Fin r)) ↦
            pderiv (col j) (f i.1).1) =
            Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1) := by
          rw [← Matrix.det_reindex_self (finsetUnivEquiv r).symm]
          congr 1
        rw [hdet]
        exact Ideal.subset_span ⟨σ, N, hN, rfl⟩
      · obtain ⟨j₁, j₂, hj, hne⟩ := Function.not_injective_iff.mp hcol
        have hzero : Matrix.det (Matrix.of fun i j : (Finset.univ : Finset (Fin r)) ↦
            pderiv (col j) (f i.1).1) = 0 := by
          apply Matrix.det_zero_of_column_eq (i := ⟨j₁, Finset.mem_univ j₁⟩)
            (j := ⟨j₂, Finset.mem_univ j₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
          intro i
          simp [hj]
        rw [hzero, zero_mul]
        exact Ideal.zero_mem _
    · rw [zero_mul]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [add_mul]; exact Ideal.add_mem _ hx hy
    · intro c x _ hx; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
  have htop : Ideal.span (Ideal.Quotient.mk I '' S_gen) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr
      ((Ideal.map_span (Ideal.Quotient.mk I) S_gen).symm ▸ Ideal.map_mono hle h1)
  rw [← RingHom.smooth_algebraMap, RingHom.smooth_iff_locally_isStandardSmooth]
  refine ⟨Ideal.Quotient.mk I '' S_gen, htop, ?_⟩
  rintro b ⟨t, ⟨σ, N, hN, rfl⟩, rfl⟩
  have hstd_loc := isStandardSmooth_away_single_minor f σ N hN
  rw [← IsScalarTower.algebraMap_eq A B
    (Localization.Away (Ideal.Quotient.mk I _)), RingHom.isStandardSmooth_algebraMap]
  exact hstd_loc

/-- Every `Algebra.IsStandardSmooth A B` admits a finite presentation `A[Y₁, ..., Yₙ] / I`
satisfying Popescu's standard smoothness condition `IsPopescuStandardSmooth A I`. -/
theorem exists_isPopescuStandardSmooth_of_isStandardSmooth {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsStandardSmooth A B] :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) A)),
      Nonempty ((MvPolynomial (Fin n) A ⧸ I) ≃ₐ[A] B) ∧ IsPopescuStandardSmooth A I := by
  classical
  obtain ⟨ι, σ, hσ_fin, hι_fin, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth A B›.out
  let _ : Finite σ := hσ_fin
  let _ : Finite ι := hι_fin
  let eι : ι ≃ Fin (Nat.card ι) := (Finite.equivFin ι)
  let eσ : σ ≃ Fin (Nat.card σ) := (Finite.equivFin σ)
  let P' := P.reindex eι.symm eσ.symm
  let n := Nat.card ι
  let r := Nat.card σ
  let I : Ideal (MvPolynomial (Fin n) A) := RingHom.ker (aeval P'.val)
  have hrn : r ≤ n := by
    have := Fintype.card_le_of_injective P'.map P'.map_inj
    simpa [n, r] using this
  let eB : (MvPolynomial (Fin n) A ⧸ I) ≃ₐ[A] B :=
    Ideal.quotientKerAlgEquivOfSurjective P'.algebraMap_surjective
  refine ⟨n, I, ⟨eB⟩, isPopescuStandardSmooth_of_single_minor hrn
    (fun i ↦ ⟨P'.relation i, by
      change P'.relation i ∈ P'.ker
      rw [← P'.span_range_relation_eq_ker]
      exact Ideal.subset_span ⟨i, rfl⟩⟩)
    P'.map (N := 1) ?_ ?_⟩
  · rw [Submodule.mem_colon]
    intro q hq
    rw [smul_eq_mul, one_mul, P'.span_range_relation_eq_ker]
    exact hq
  · have hjac := P'.jacobian_isUnit
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, P'.algebraMap_eq] at hjac
    have hdet : (Matrix.of fun i j : Fin r ↦ pderiv (P'.map j) (P'.relation i)).det =
        P'.jacobiMatrix.det := by
      rw [← Matrix.det_transpose]
      congr 1
      ext i j
      simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    rw [mul_one, hdet]
    have hunit : IsUnit (eB (Ideal.Quotient.mk I P'.jacobiMatrix.det)) := by
      change IsUnit (aeval P'.val P'.jacobiMatrix.det)
      exact hjac
    simpa using RingHom.isUnit_map eB.symm.toRingHom hunit

end ElkikAndSmooth

end Papers.arxiv_1508_05511
