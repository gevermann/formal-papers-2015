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

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_1508_05511.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.GRing

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPopescu
import PaperLib.RingTheory.Smooth.Henselian
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Papers.arxiv_1508_05511.ErrataWitnesses
import Papers.arxiv_1508_05511.SmoothExtension
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic

/-!
# Repaired Section 4 Greenberg-Type Approximation Theorems

This module formalizes the repaired Greenberg-type approximation theorems from Section 4
(`main.tex:556-595`) of `arXiv:1508.05511` (`v1`) over 1-dimensional Cohen–Macaulay and
excellent Henselian local rings `(A, m)`.

## Main declarations

* `Papers.arxiv_1508_05511.adicCompletionQuotPowAlgEquiv`: canonical `A`-algebra isomorphism
  `(AdicCompletion m A ⧸ (m ^ c).map (algebraMap A _)) ≃ₐ[A] (A ⧸ m ^ c)` for a Noetherian
  ring `A`.
* `Papers.arxiv_1508_05511.regularAlgebraMap_adicCompletion_of_isGRing`: the completion map
  `A → AdicCompletion (maximalIdeal A) A` of a local G-ring is a regular ring map.
* `Papers.arxiv_1508_05511.repaired_theorem_gr`: lifting modulo `m ^ (2 * e + c)` (`1 ≤ c`)
  to `AdicCompletion m A` over a 1-dimensional Cohen–Macaulay local ring.
* `Papers.arxiv_1508_05511.repaired_corollary_gr`: lifting modulo `m ^ (2 * e + c)` (`1 ≤ c`)
  to `A` when `A` is additionally excellent Henselian.
* `Papers.arxiv_1508_05511.repaired_theorem_gr1`: equivalence between solvability modulo
  `m ^ (3 * e + 1)` and exact solvability in `A` with congruence modulo `m ^ (e + 1)`.
* `Papers.arxiv_1508_05511.repaired_section4_powerSeries_rat_witness`: non-vacuity sanity check
  instantiating all three repaired theorems on `ℚ⟦X⟧`.

## Source correspondence

* Section 4 (`main.tex:558-579`): `repaired_theorem_gr` (repaired with `1 ≤ c`; `r ≤ n` follows
  from `σ : Fin r ↪ Fin n`).
* Section 4 (`main.tex:581-585`): `repaired_corollary_gr` (repaired with `1 ≤ c`; `r ≤ n` follows
  from `σ : Fin r ↪ Fin n`).
* Section 4 (`main.tex:587-595`): `repaired_theorem_gr1` (repaired with `m ^ (3 * e + 1)` and
  `m ^ (e + 1)`; `r ≤ n` follows from `σ`, and `I(y') ⊆ m ^ e` follows from either side of `↔`).

## Formalization notes

* In `arXiv:1508.05511` (`v1`), Theorem 20 (`main.tex:558-563`) and Corollary 21
  (`main.tex:581-582`) omit `1 ≤ c`, and Theorem 22 (`main.tex:587-593`) uses `m ^ (3e)`
  and `modulo m ^ e` in place of `m ^ (3e + 1)` and `modulo m ^ (e + 1)`.
-/

public section

universe u

namespace Papers.arxiv_1508_05511

open MvPolynomial IsLocalRing

section AdicCompletionAndGRingHelpers

private lemma adicCompletion_map_pow_eq_ker {A : Type u} [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) (c : ℕ) :
    (m ^ c).map (algebraMap A (AdicCompletion m A)) =
      RingHom.ker (AdicCompletion.evalₐ m c) := by
  ext x
  rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval (M := A) (n := c) m.fg_of_isNoetherianRing,
    LinearMap.mem_ker, RingHom.mem_ker]
  have h : (m ^ c • ⊤ : Ideal A) = m ^ c := by ext y; simp
  exact (Ideal.quotientEquivAlgOfEq A h).map_eq_zero_iff.symm

/-- Canonical `A`-algebra isomorphism between `AdicCompletion m A ⧸ (m ^ c) AdicCompletion m A`
and `A ⧸ m ^ c` for a Noetherian ring `A` and ideal `m`. -/
noncomputable def adicCompletionQuotPowAlgEquiv {A : Type u} [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) (c : ℕ) :
    (AdicCompletion m A ⧸ (m ^ c).map (algebraMap A (AdicCompletion m A))) ≃ₐ[A]
      (A ⧸ m ^ c) :=
  (Ideal.quotientEquivAlgOfEq A (adicCompletion_map_pow_eq_ker m c)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.surjective_evalₐ m c))

/-- Forward evaluation of `adicCompletionQuotPowAlgEquiv` on quotient classes. -/
@[simp]
theorem adicCompletionQuotPowAlgEquiv_mk {A : Type u} [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) (c : ℕ) (x : AdicCompletion m A) :
    adicCompletionQuotPowAlgEquiv m c
        (Ideal.Quotient.mk ((m ^ c).map (algebraMap A (AdicCompletion m A))) x) =
      AdicCompletion.evalₐ m c x := by
  unfold adicCompletionQuotPowAlgEquiv
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- Inverse evaluation of `adicCompletionQuotPowAlgEquiv` on quotient classes of `A`. -/
@[simp]
theorem adicCompletionQuotPowAlgEquiv_symm_mk {A : Type u} [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) (c : ℕ) (a : A) :
    (adicCompletionQuotPowAlgEquiv m c).symm (Ideal.Quotient.mk (m ^ c) a) =
      Ideal.Quotient.mk ((m ^ c).map (algebraMap A (AdicCompletion m A)))
        (algebraMap A (AdicCompletion m A) a) := by
  apply (adicCompletionQuotPowAlgEquiv m c).injective
  rw [AlgEquiv.apply_symm_apply, adicCompletionQuotPowAlgEquiv_mk,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  rfl

/-- For a local G-ring `A`, the completion homomorphism `A → AdicCompletion (maximalIdeal A) A`
is a regular ring map. -/
theorem regularAlgebraMap_adicCompletion_of_isGRing {A : Type u} [CommRing A] [IsLocalRing A]
    [TauCeti.Excellence.IsGRing A] :
    TauCeti.Excellence.RegularAlgebraMap A (AdicCompletion (maximalIdeal A) A) := by
  let e : A ≃ₐ[A] Localization.AtPrime (maximalIdeal A) :=
    IsLocalization.atUnits A (maximalIdeal A).primeCompl
      fun _ hx ↦ notMem_maximalIdeal.mp hx
  exact e.toRingEquiv.symm.regularAlgebraMap_adicCompletion
    (map_ringEquiv_maximalIdeal e.toRingEquiv.symm)

end AdicCompletionAndGRingHelpers

section RepairedGreenberg

private lemma exists_mem_mul_of_mem_span_singleton_mul {R : Type*} [CommRing R]
    (a : R) (J : Ideal R) {q : R} (hq : q ∈ Ideal.span {a} * J) :
    ∃ b ∈ J, q = a * b := by
  refine Submodule.mul_induction_on hq (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨c * y, J.mul_mem_left c hy, by ring⟩
  · obtain ⟨b₁, hb₁, rfl⟩ := hx
    obtain ⟨b₂, hb₂, rfl⟩ := hy
    exact ⟨b₁ + b₂, J.add_mem hb₁ hb₂, by ring⟩

private lemma exists_mem_maximalIdeal_nonZeroDivisor {A : Type u} [CommRing A] [IsLocalRing A]
    [TauCeti.Ring.IsCohenMacaulay A] (hdimA : ringKrullDim A = 1) :
    ∃ x ∈ maximalIdeal A, x ∈ nonZeroDivisors A := by
  have hCM : Module.IsCohenMacaulay A A :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hassoc : associatedPrimes A A = minimalPrimes A := by
    rw [hCM.associatedPrimes_eq_minimalPrimes]
    congr 1
    ext r
    simp only [Module.mem_annihilator, Submodule.mem_bot, smul_eq_mul]
    exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩
  have hm_not_min : maximalIdeal A ∉ minimalPrimes A := by
    intro hm_min
    have hdim0 : Ring.KrullDimLE 0 A := by
      rw [Ring.krullDimLE_zero_iff]
      intro p hp
      have hle : p ≤ maximalIdeal A := le_maximalIdeal hp.ne_top
      have hge : maximalIdeal A ≤ p := hm_min.2 ⟨hp, bot_le⟩ hle
      rw [le_antisymm hle hge]
      exact maximalIdeal.isMaximal A
    have hle0 : ringKrullDim A ≤ 0 := Ring.krullDimLE_iff.mp hdim0
    rw [hdimA] at hle0
    exact absurd hle0 (by decide)
  have hno : ∀ p ∈ associatedPrimes A A, ¬ maximalIdeal A ≤ p := by
    intro p hp hmp
    rw [hassoc] at hp
    have hpm : p ≤ maximalIdeal A := le_maximalIdeal hp.1.1.ne_top
    exact hm_not_min (le_antisymm hpm hmp ▸ hp)
  obtain ⟨x, hx_m, hx_reg⟩ := (maximalIdeal A).exists_mem_isSMulRegular_iff.mpr hno
  refine ⟨x, hx_m, mem_nonZeroDivisors_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · exact isSMulRegular_iff_right_eq_zero_of_smul.mp hx_reg z
      (by rw [smul_eq_mul, hz])
  · exact isSMulRegular_iff_right_eq_zero_of_smul.mp hx_reg z
      (by rw [smul_eq_mul, mul_comm, hz])

private lemma eval_sub_eval_mem_of_sub_mem {A : Type u} [CommRing A] {n : ℕ}
    (J : Ideal A) {y₁ y₂ : Fin n → A} (hy : ∀ j : Fin n, y₁ j - y₂ j ∈ J)
    (p : MvPolynomial (Fin n) A) :
    eval y₁ p - eval y₂ p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    have hid : eval y₁ p * y₁ j - eval y₂ p * y₂ j =
        (eval y₁ p - eval y₂ p) * y₁ j + eval y₂ p * (y₁ j - y₂ j) := by ring
    rw [hid]
    exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hy j))

private lemma ideal_pow_le_span_of_mod_le {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {e k : ℕ} (hk : e + 1 ≤ k) {d : A}
    (hmod : Ideal.map (Ideal.Quotient.mk (maximalIdeal A ^ k)) (maximalIdeal A ^ e) ≤
      Ideal.span {Ideal.Quotient.mk (maximalIdeal A ^ k) d}) :
    maximalIdeal A ^ e ≤ Ideal.span {d} := by
  refine Submodule.le_of_le_smul_of_le_jacobson
    ((maximalIdeal A ^ e).fg_of_isNoetherianRing) (ringJacobson_eq_maximalIdeal A).ge ?_
  intro z hz
  have hzm : Ideal.Quotient.mk (maximalIdeal A ^ k) z ∈
      Ideal.span {Ideal.Quotient.mk (maximalIdeal A ^ k) d} :=
    hmod (Ideal.mem_map_of_mem _ hz)
  obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_singleton.mp hzm
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  have hsub : z - d * a ∈ maximalIdeal A ^ (e + 1) := by
    refine Ideal.pow_le_pow_right hk ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ha₀, sub_self]
  have hsmul : z - d * a ∈ maximalIdeal A • maximalIdeal A ^ e := by
    rw [Ideal.smul_eq_mul, mul_comm, ← pow_succ]
    exact hsub
  have hdecomp : z = d * a + (z - d * a) := by ring
  rw [hdecomp]
  exact Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩) hsmul

private lemma isUnit_aeval_zero_of_sub_mem {A : Type u} [CommRing A] {n : ℕ}
    (m_quot : Ideal A) (q : MvPolynomial (Fin n) A) (k : ℕ)
    (hq : q - C ((1 : A) ^ k) ∈ Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) A))) :
    IsUnit (aeval (0 : Fin n → A ⧸ m_quot) q) := by
  have hker : Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) A)) ≤
      RingHom.ker (aeval (0 : Fin n → A ⧸ m_quot)).toRingHom :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ by simp)
  have h0 : aeval (0 : Fin n → A ⧸ m_quot) (q - C ((1 : A) ^ k)) = 0 := hker hq
  rw [one_pow, map_one, map_sub, map_one, sub_eq_zero] at h0
  rw [h0]
  exact isUnit_one

/-- Repaired Theorem `gr` (`main.tex:558-563`): over a 1-dimensional Cohen–Macaulay local ring
`(A, m)`, if `1 ≤ c`, `N ∈ ((f) : I)`, and `v : A[Y]/I →ₐ[A] A / m ^ (2e + c)` satisfies
`(v(MN)) ⊇ m ^ e / m ^ (2e + c)`, then `v` lifts to `v' : A[Y]/I →ₐ[A] AdicCompletion m A`
agreeing with `v` modulo `m ^ c`. -/
theorem repaired_theorem_gr {A : Type u} [CommRing A] [IsLocalRing A]
    [TauCeti.Ring.IsCohenMacaulay A] (hdimA : ringKrullDim A = 1) {n r c e : ℕ}
    (hc : 1 ≤ c) {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I)
    (σ : Fin r ↪ Fin n) {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] (A ⧸ maximalIdeal A ^ (2 * e + c)))
    (hv : let M := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
      Ideal.map (Ideal.Quotient.mk (maximalIdeal A ^ (2 * e + c))) (maximalIdeal A ^ e) ≤
        Ideal.span {v (Ideal.Quotient.mk I (M * N))}) :
    ∃ v' : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] AdicCompletion (maximalIdeal A) A,
      ∀ j : Fin n,
        AdicCompletion.evalₐ (maximalIdeal A) c (v' (Ideal.Quotient.mk I (X j))) =
          Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_add_left c (2 * e)))
            (v (Ideal.Quotient.mk I (X j))) := by
  classical
  let m := maximalIdeal A
  let M : MvPolynomial (Fin n) A :=
    Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
  choose y' hy' using fun j : Fin n ↦
    Ideal.Quotient.mk_surjective (v (Ideal.Quotient.mk I (X j)))
  have hv_eval : ∀ p : MvPolynomial (Fin n) A,
      Ideal.Quotient.mk (m ^ (2 * e + c)) (eval y' p) = v (Ideal.Quotient.mk I p) := by
    have hcomp : (Ideal.Quotient.mkₐ A (m ^ (2 * e + c))).comp (aeval y') =
        v.comp (Ideal.Quotient.mkₐ A I) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X]
      exact hy' j
    exact fun p ↦ AlgHom.congr_fun hcomp p
  let d : A := eval y' (M * N)
  have hm_le_d : m ^ e ≤ Ideal.span {d} := by
    have hv_d : Ideal.map (Ideal.Quotient.mk (m ^ (2 * e + c))) (m ^ e) ≤
        Ideal.span {Ideal.Quotient.mk (m ^ (2 * e + c)) d} := by
      dsimp only [d]
      rw [hv_eval (M * N)]
      exact hv
    exact ideal_pow_le_span_of_mod_le (show e + 1 ≤ 2 * e + c by omega) hv_d
  obtain ⟨x, hx_m, hx_nzd⟩ := exists_mem_maximalIdeal_nonZeroDivisor hdimA
  have hxe_m : x ^ e ∈ m ^ e := Ideal.pow_mem_pow hx_m e
  have hxe_nzd : x ^ e ∈ nonZeroDivisors A := pow_mem hx_nzd e
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hm_le_d hxe_m)
  have hd_reg : d ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · refine (mem_nonZeroDivisors_iff.mp hxe_nzd).1 z ?_
      calc x ^ e * z = d * u * z := by rw [hu]
        _ = u * (d * z) := by ring
        _ = 0 := by rw [hz, mul_zero]
    · refine (mem_nonZeroDivisors_iff.mp hxe_nzd).2 z ?_
      calc z * x ^ e = z * (d * u) := by rw [hu]
        _ = (z * d) * u := by ring
        _ = 0 := by rw [hz, zero_mul]
  have hf_mem : ∀ i : Fin r, eval y' (f i).1 ∈ Ideal.span {d ^ 2} * m ^ c := by
    intro i
    have hfi : eval y' (f i).1 ∈ m ^ (2 * e + c) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hv_eval,
        Ideal.Quotient.eq_zero_iff_mem.mpr (f i).2, map_zero]
    have hle : m ^ (2 * e + c) ≤ Ideal.span {d ^ 2} * m ^ c := by
      rw [pow_add, show 2 * e = e * 2 by ring, pow_mul]
      refine Ideal.mul_mono_left ?_
      rw [← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono hm_le_d 2
    exact hle hfi
  choose b hb_mem hb_eq using fun i ↦
    exists_mem_mul_of_mem_span_singleton_mul (d ^ 2) (m ^ c) (hf_mem i)
  have hP_eval : eval y' (M * N) = d * 1 := (mul_one d).symm
  have hstd : Algebra.IsStandardSmooth A
      (Localization.Away (scaledTaylorLocEl f σ N 1 d y' b)) :=
    isStandardSmooth_away_scaledTaylorQuot f σ N 1 d y' b hd_reg hN hP_eval hb_eq
  let y_target : Fin n → A ⧸ m ^ c := fun j ↦ Ideal.Quotient.mk (m ^ c) (y' j)
  have hy_target : ∀ p : MvPolynomial (Fin n) A,
      aeval y_target p = Ideal.Quotient.mk (m ^ c) (eval y' p) := by
    have hcomp : aeval y_target = (Ideal.Quotient.mkₐ A (m ^ c)).comp (aeval y') := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp [y_target]
    exact fun p ↦ AlgHom.congr_fun hcomp p
  have hy : ∀ p ∈ I, aeval y_target p = 0 := fun p hp ↦ by
    rw [hy_target, Ideal.Quotient.eq_zero_iff_mem]
    have hp_mem : eval y' p ∈ m ^ (2 * e + c) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hv_eval, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
        map_zero]
    exact Ideal.pow_le_pow_right (Nat.le_add_left c (2 * e)) hp_mem
  have hh : ∀ k : Fin n, aeval (Sum.elim y_target (0 : Fin n → A ⧸ m ^ c))
      (scaledTaylorH 1 d y' ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y')) k) = 0 :=
    fun k ↦ by simp [y_target]
  have hg : ∀ i : Fin r, aeval (0 : Fin n → A ⧸ m ^ c) (scaledTaylorG f σ N 1 d y' b i) = 0 := by
    intro i
    rw [scaledTaylorG_def]
    have hbi : Ideal.Quotient.mk (m ^ c) (b i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hb_mem i)
    have hQ : aeval (0 : Fin n → A ⧸ m ^ c) (taylorScaledQuadRemainder 1 d y'
        ((borderedJacobianAdj σ N (fun j ↦ (f j).1)).map (eval y'))
        (scaledTaylorDegree (fun j ↦ (f j).1)) (f i).1) = 0 := by
      have hker : Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) A)) ≤
          RingHom.ker (aeval (0 : Fin n → A ⧸ m ^ c)).toRingHom :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ by simp)
      exact hker (Ideal.pow_le_self (by decide) (taylorScaledQuadRemainder_mem_sq _ _ _ _ _ _))
    simp only [map_add, map_mul, aeval_C, one_pow, one_mul, aeval_X, Pi.zero_apply, mul_zero,
      hQ, add_zero]
    exact hbi
  have hs : IsUnit (algebraMap A (A ⧸ m ^ c) 1) := by rw [map_one]; exact isUnit_one
  have hs' : IsUnit (aeval (0 : Fin n → A ⧸ m ^ c) (scaledTaylorSPrime f σ N 1 d y' b)) :=
    isUnit_aeval_zero_of_sub_mem (m ^ c) _ _ (scaledTaylorSPrime_sub_mem f σ N 1 d y' b)
  have hs'' : IsUnit (aeval (0 : Fin n → A ⧸ m ^ c) (scaledTaylorSDoublePrime f σ N 1 d y')) :=
    isUnit_aeval_zero_of_sub_mem (m ^ c) _ _ (scaledTaylorSDoublePrime_sub_mem f σ N 1 d y')
  let β' := scaledTaylorLift f σ N 1 d y' b y_target 0 hy hh hg hs hs' hs''
  let Â := AdicCompletion m A
  let J : Ideal Â := (m ^ c).map (algebraMap A Â)
  have _ : HenselianLocalRing Â := TauCeti.IsAdicComplete.henselianLocalRing Â
  have hJ_le : J ≤ maximalIdeal Â := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (Ideal.pow_le_self (by omega))
  have _ : HenselianRing Â J := Ideal.henselianRing_of_le hJ_le
  obtain ⟨w, hw⟩ := TauCeti.HenselianRing.comp_surjective_of_isStandardSmooth J
    ((adicCompletionQuotPowAlgEquiv m c).symm.toAlgHom.comp β')
  refine ⟨w.comp (scaledTaylorIncl f σ N 1 d y' b), fun j ↦ ?_⟩
  have hw_j : AdicCompletion.evalₐ m c
      (w (scaledTaylorIncl f σ N 1 d y' b (Ideal.Quotient.mk I (X j)))) =
      β' (scaledTaylorIncl f σ N 1 d y' b (Ideal.Quotient.mk I (X j))) := by
    have h0 := congrArg (adicCompletionQuotPowAlgEquiv m c)
      (AlgHom.congr_fun hw (scaledTaylorIncl f σ N 1 d y' b (Ideal.Quotient.mk I (X j))))
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply] at h0
    rwa [adicCompletionQuotPowAlgEquiv_mk] at h0
  change AdicCompletion.evalₐ m c
      (w (scaledTaylorIncl f σ N 1 d y' b (Ideal.Quotient.mk I (X j)))) = _
  rw [hw_j, show β' (scaledTaylorIncl f σ N 1 d y' b (Ideal.Quotient.mk I (X j))) =
      (β'.comp (scaledTaylorIncl f σ N 1 d y' b)) (Ideal.Quotient.mk I (X j)) from rfl,
    scaledTaylorLift_comp_incl,
    show (Ideal.Quotient.liftₐ I (aeval y_target) hy) (Ideal.Quotient.mk I (X j)) =
      aeval y_target (X j) from rfl,
    aeval_X, ← hy' j]
  rfl

/-- Repaired Corollary (`main.tex:581-582`): under the assumptions of `repaired_theorem_gr`
with `A` additionally excellent and Henselian, `v` lifts to an `A`-algebra morphism
`v'' : A[Y]/I →ₐ[A] A` agreeing with `v` modulo `m ^ c`. -/
theorem repaired_corollary_gr {A : Type u} [CommRing A]
    [TauCeti.Ring.IsCohenMacaulay A] [TauCeti.Excellence.IsExcellentRing A] [HenselianLocalRing A]
    (hdimA : ringKrullDim A = 1) {n r c e : ℕ} (hc : 1 ≤ c)
    {I : Ideal (MvPolynomial (Fin n) A)} (f : Fin r → I) (σ : Fin r ↪ Fin n)
    {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    (v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] (A ⧸ maximalIdeal A ^ (2 * e + c)))
    (hv : let M := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
      Ideal.map (Ideal.Quotient.mk (maximalIdeal A ^ (2 * e + c))) (maximalIdeal A ^ e) ≤
        Ideal.span {v (Ideal.Quotient.mk I (M * N))}) :
    ∃ v'' : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A,
      ∀ j : Fin n,
        Ideal.Quotient.mk (maximalIdeal A ^ c) (v'' (Ideal.Quotient.mk I (X j))) =
          Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.le_add_left c (2 * e)))
            (v (Ideal.Quotient.mk I (X j))) := by
  let m := maximalIdeal A
  let Â := AdicCompletion m A
  let B := MvPolynomial (Fin n) A ⧸ I
  obtain ⟨v', hv'⟩ := repaired_theorem_gr hdimA hc f σ hN v hv
  have _ : TauCeti.Excellence.RegularAlgebraMap A Â := regularAlgebraMap_adicCompletion_of_isGRing
  have _ : IsNoetherianRing Â := Ideal.isNoetherianRing_adicCompletion m
  have _ : Algebra.FiniteType A B :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr
      ⟨n, Ideal.Quotient.mkₐ A I, Ideal.Quotient.mk_surjective⟩
  have _ : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨C, _, _, g_hom, k_hom, hsmoothC, hfac⟩ :=
    Algebra.exists_smooth_factorization_of_finitePresentation v'
  let π_res : C →ₐ[A] A ⧸ m := (AdicCompletion.evalOneₐ m).comp k_hom
  have _ : (maximalIdeal A).IsMaximal := maximalIdeal.isMaximal A
  let p : Ideal C := RingHom.ker π_res.toRingHom
  have _ : p.IsPrime := RingHom.ker_isPrime π_res.toRingHom
  obtain ⟨f_s, hf_s_notMem, hstd⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A p
  let ψ : C →ₐ[A] A ⧸ m ^ c := (AdicCompletion.evalₐ m c).comp k_hom
  have hu_ψ : IsUnit (ψ f_s) := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ f_s)
    have ha_mod : Ideal.Quotient.mk m a = π_res f_s := by
      have hfac1 : Ideal.Quotient.factor (show m ^ 1 ≤ m by simp)
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right hc) (ψ f_s)) = π_res f_s := by
        change Ideal.Quotient.factor _
            (Ideal.Quotient.factor _ (AdicCompletion.evalₐ m c (k_hom f_s))) =
          AdicCompletion.evalOneₐ m (k_hom f_s)
        rw [AdicCompletion.factor_evalₐ hc, AdicCompletion.factorₐ_evalₐ_one]
      rw [← ha] at hfac1
      exact hfac1
    have ha_notMem : a ∉ m := by
      intro ham
      apply hf_s_notMem
      change π_res f_s = 0
      rw [← ha_mod, Ideal.Quotient.eq_zero_iff_mem]
      exact ham
    rw [← ha]
    exact (notMem_maximalIdeal.mp ha_notMem).map (Ideal.Quotient.mk (m ^ c))
  let ψ_loc : Localization.Away f_s →ₐ[A] A ⧸ m ^ c :=
    IsLocalization.Away.liftAlgHom f_s hu_ψ
  have _ : HenselianRing A (m ^ c) := Ideal.henselianRing_of_le (Ideal.pow_le_self (by omega))
  obtain ⟨φ_loc, hφ_loc⟩ :=
    TauCeti.HenselianRing.comp_surjective_self_of_isStandardSmooth (m ^ c) ψ_loc
  refine ⟨(φ_loc.comp (IsScalarTower.toAlgHom A C (Localization.Away f_s))).comp g_hom,
    fun j ↦ ?_⟩
  have h1 := AlgHom.congr_fun hφ_loc
    (algebraMap C (Localization.Away f_s) (g_hom (Ideal.Quotient.mk I (X j))))
  change Ideal.Quotient.mk (m ^ c)
      (((φ_loc.comp (IsScalarTower.toAlgHom A C (Localization.Away f_s))).comp g_hom)
        (Ideal.Quotient.mk I (X j))) =
    ψ_loc (algebraMap C (Localization.Away f_s) (g_hom (Ideal.Quotient.mk I (X j)))) at h1
  rw [h1, show ψ_loc (algebraMap C (Localization.Away f_s) (g_hom (Ideal.Quotient.mk I (X j)))) =
    ψ (g_hom (Ideal.Quotient.mk I (X j))) from IsLocalization.Away.lift_eq f_s hu_ψ _]
  change AdicCompletion.evalₐ m c ((k_hom.comp g_hom) (Ideal.Quotient.mk I (X j))) = _
  rw [hfac, hv' j]

/-- Repaired Theorem `gr1` (`main.tex:587-593`): over a 1-dimensional excellent Henselian
Cohen–Macaulay local ring `(A, m)`, solvability of `I(y'') ≡ 0 mod m ^ (3e + 1)` with
`y'' ≡ y' mod m ^ (e + 1)` is equivalent to exact solvability `I(y) = 0` with
`y ≡ y' mod m ^ (e + 1)`. -/
theorem repaired_theorem_gr1 {A : Type u} [CommRing A]
    [TauCeti.Ring.IsCohenMacaulay A] [TauCeti.Excellence.IsExcellentRing A] [HenselianLocalRing A]
    (hdimA : ringKrullDim A = 1) {n r e : ℕ} {I : Ideal (MvPolynomial (Fin n) A)}
    (f : Fin r → I) (σ : Fin r ↪ Fin n) {N : MvPolynomial (Fin n) A}
    (hN : N ∈ (Ideal.span (Set.range fun i ↦ (f i).1)).colon I)
    (y' : Fin n → A)
    (hNM : let M := Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
      maximalIdeal A ^ e ≤ Ideal.span {eval y' (N * M)}) :
    (∃ y'' : Fin n → A,
        (∀ p ∈ I, eval y'' p ∈ maximalIdeal A ^ (3 * e + 1)) ∧
          (∀ j : Fin n, y'' j - y' j ∈ maximalIdeal A ^ (e + 1))) ↔
      (∃ y : Fin n → A,
        (∀ p ∈ I, eval y p = 0) ∧
          (∀ j : Fin n, y j - y' j ∈ maximalIdeal A ^ (e + 1))) := by
  let m := maximalIdeal A
  let M : MvPolynomial (Fin n) A :=
    Matrix.det (Matrix.of fun i j : Fin r ↦ pderiv (σ j) (f i).1)
  refine ⟨?_, fun ⟨y, hy0, hy_diff⟩ ↦ ⟨y, fun p hp ↦ by simp [hy0 p hp], hy_diff⟩⟩
  rintro ⟨y'', hy''_I, hy''_diff⟩
  have hMN_mod : Ideal.map (Ideal.Quotient.mk (m ^ (2 * e + (e + 1)))) (m ^ e) ≤
      Ideal.span {Ideal.Quotient.mk (m ^ (2 * e + (e + 1))) (eval y'' (M * N))} := by
    have hdiff : eval y' (N * M) - eval y'' (N * M) ∈ m ^ (e + 1) :=
      eval_sub_eval_mem_of_sub_mem (m ^ (e + 1))
        (fun j ↦ by simpa using (m ^ (e + 1)).neg_mem (hy''_diff j)) (N * M)
    have hle_span : m ^ e ≤ Ideal.span {eval y'' (M * N)} := by
      refine Submodule.le_of_le_smul_of_le_jacobson
        ((m ^ e).fg_of_isNoetherianRing) (ringJacobson_eq_maximalIdeal A).ge ?_
      intro z hz
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hNM hz)
      have hdecomp : z = eval y'' (M * N) * a + (eval y' (N * M) - eval y'' (N * M)) * a := by
        rw [ha, show eval y'' (M * N) = eval y'' (N * M) by simp [mul_comm]]; ring
      rw [hdecomp]
      refine Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩) ?_
      rw [Ideal.smul_eq_mul, mul_comm, ← pow_succ]
      exact Ideal.mul_mem_right a _ hdiff
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hle_span hz)
    exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ a, by simp [ha]⟩
  let v : (MvPolynomial (Fin n) A ⧸ I) →ₐ[A] A ⧸ m ^ (2 * e + (e + 1)) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ A (m ^ (2 * e + (e + 1)))).comp (aeval y''))
      fun p hp ↦ by
        change Ideal.Quotient.mk (m ^ (2 * e + (e + 1))) (eval y'' p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, show 2 * e + (e + 1) = 3 * e + 1 by omega]
        exact hy''_I p hp
  have hv : Ideal.map (Ideal.Quotient.mk (m ^ (2 * e + (e + 1)))) (m ^ e) ≤
      Ideal.span {v (Ideal.Quotient.mk I (M * N))} := by
    change _ ≤ Ideal.span {Ideal.Quotient.mk (m ^ (2 * e + (e + 1))) (eval y'' (M * N))}
    exact hMN_mod
  obtain ⟨v'', hv''⟩ := repaired_corollary_gr hdimA (Nat.le_add_left 1 e) f σ hN v hv
  let y : Fin n → A := fun j ↦ v'' (Ideal.Quotient.mk I (X j))
  refine ⟨y, fun p hp ↦ ?_, fun j ↦ ?_⟩
  · have heval : eval y p = v'' (Ideal.Quotient.mk I p) := by
      have hcomp : aeval y = v''.comp (Ideal.Quotient.mkₐ A I) := by
        refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp [y]
      exact AlgHom.congr_fun hcomp p
    rw [heval, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · have hmod := hv'' j
    have hv_X : v (Ideal.Quotient.mk I (X j)) =
        Ideal.Quotient.mk (m ^ (2 * e + (e + 1))) (y'' j) := by
      change ((Ideal.Quotient.mkₐ A (m ^ (2 * e + (e + 1)))).comp (aeval y'')) (X j) = _
      simp
    rw [hv_X, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk] at hmod
    have hyy'' : y j - y'' j ∈ m ^ (e + 1) := Ideal.Quotient.eq.mp hmod
    simpa [sub_eq_add_neg, add_assoc] using (m ^ (e + 1)).add_mem hyy'' (hy''_diff j)

end RepairedGreenberg

section NonVacuityWitness

/-- Non-vacuity sanity check instantiating `repaired_theorem_gr`, `repaired_corollary_gr`, and
`repaired_theorem_gr1` on the 1-dimensional excellent Henselian Cohen–Macaulay local domain
`ℚ⟦X⟧` with `f₀ = Y² + X Y + X³` (`e = 1`, `c = 1`, `y' = ![0]`, `y'' = ![-X²]`). -/
theorem repaired_section4_powerSeries_rat_witness :
    let A := PowerSeries ℚ
    let m := maximalIdeal A
    let f₀ : MvPolynomial (Fin 1) A :=
      X 0 ^ 2 + C PowerSeries.X * X 0 + C (PowerSeries.X ^ 3)
    let I : Ideal (MvPolynomial (Fin 1) A) := Ideal.span {f₀}
    let y' : Fin 1 → A := ![0]
    (∃ v' : (MvPolynomial (Fin 1) A ⧸ I) →ₐ[A] AdicCompletion m A,
        ∀ j : Fin 1, AdicCompletion.evalₐ m 1 (v' (Ideal.Quotient.mk I (X j))) = 0) ∧
      (∃ v'' : (MvPolynomial (Fin 1) A ⧸ I) →ₐ[A] A,
        ∀ j : Fin 1, Ideal.Quotient.mk (m ^ 1) (v'' (Ideal.Quotient.mk I (X j))) = 0) ∧
      (∃ y : Fin 1 → A, (∀ p ∈ I, eval y p = 0) ∧ (∀ j : Fin 1, y j - y' j ∈ m ^ 2)) := by
  intro A m f₀ I y'
  let f : Fin 1 → I := fun _ ↦ ⟨f₀, Ideal.subset_span rfl⟩
  let σ : Fin 1 ↪ Fin 1 := Function.Embedding.refl (Fin 1)
  let y'' : Fin 1 → A := ![-(PowerSeries.X ^ 2)]
  have _ : TauCeti.Excellence.IsExcellentRing A := isExcellentRing_powerSeries_rat
  have _ : HenselianLocalRing A := henselianLocalRing_powerSeries_rat
  have _ : TauCeti.Ring.IsCohenMacaulay A := isCohenMacaulay_powerSeries_rat
  have hdim : ringKrullDim A = 1 := ringKrullDim_powerSeries_rat
  have hX : (PowerSeries.X : A) ∈ m := by
    change (PowerSeries.X : PowerSeries ℚ) ∈ maximalIdeal (PowerSeries ℚ)
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  have hN : (1 : MvPolynomial (Fin 1) A) ∈
      (Ideal.span (Set.range fun i ↦ (f i).1)).colon I := by
    rw [Submodule.mem_colon]; intro q hq; rwa [smul_eq_mul, one_mul, Set.range_const]
  have hM : Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1) =
      2 * X 0 + C PowerSeries.X := by
    change Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv j f₀) = _
    rw [Matrix.det_fin_one]; simp [f₀]
  have hm_span : m ^ 1 ≤ Ideal.span {eval y' (1 *
      Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1))} := by
    rw [hM, show eval y' (1 * (2 * X 0 + C PowerSeries.X)) = PowerSeries.X by simp [y'],
      pow_one]
    change maximalIdeal (PowerSeries ℚ) ≤ _
    rw [PowerSeries.maximalIdeal_eq_span_X]
  let v : (MvPolynomial (Fin 1) A ⧸ I) →ₐ[A] A ⧸ m ^ (2 * 1 + 1) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ A (m ^ 3)).comp (aeval y')) fun p hp ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change Ideal.Quotient.mk (m ^ 3) (eval y' (f₀ * r)) = 0
      rw [map_mul, show eval y' f₀ = PowerSeries.X ^ 3 by simp [f₀, y'],
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX 3)
  have hv_eval : ∀ p, v (Ideal.Quotient.mk I p) = Ideal.Quotient.mk (m ^ 3) (eval y' p) := by
    intro p
    rfl
  have hv : Ideal.map (Ideal.Quotient.mk (m ^ (2 * 1 + 1))) (m ^ 1) ≤
      Ideal.span {v (Ideal.Quotient.mk I
        (Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1) * 1))} := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hm_span hz)
    have hcomm : v (Ideal.Quotient.mk I
        (Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1) * 1)) =
        Ideal.Quotient.mk (m ^ (2 * 1 + 1)) (eval y' (1 *
          Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1))) := by
      change v (Ideal.Quotient.mk I _) = Ideal.Quotient.mk (m ^ 3) _
      rw [hv_eval, show Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1) * 1 =
        1 * Matrix.det (Matrix.of fun i j : Fin 1 ↦ pderiv (σ j) (f i).1) from mul_comm _ _]
    exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ a, by rw [hcomm, ← map_mul, ← ha]⟩
  obtain ⟨v', hv'⟩ := repaired_theorem_gr hdim (le_refl 1) f σ hN v hv
  obtain ⟨v'', hv''⟩ := repaired_corollary_gr hdim (le_refl 1) f σ hN v hv
  have hy''_I : ∀ p ∈ I, eval y'' p ∈ m ^ (3 * 1 + 1) := fun p hp ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, show eval y'' f₀ = PowerSeries.X ^ 4 by simp [f₀, y'']; ring]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX 4)
  have hy''_diff : ∀ j : Fin 1, y'' j - y' j ∈ m ^ (1 + 1) := fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [show y'' 0 - y' 0 = -(PowerSeries.X ^ 2) by simp [y'', y']]
    exact (m ^ 2).neg_mem (Ideal.pow_mem_pow hX 2)
  have hgr1 := (repaired_theorem_gr1 hdim f σ hN y' hm_span).mp
    ⟨y'', hy''_I, hy''_diff⟩
  refine ⟨⟨v', fun j ↦ ?_⟩, ⟨v'', fun j ↦ ?_⟩, hgr1⟩
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [hv' 0]
    change Ideal.Quotient.factorₐ A _ (v (Ideal.Quotient.mk I (X 0))) = 0
    rw [hv_eval]
    simp [y']
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [hv'' 0]
    change Ideal.Quotient.factorₐ A _ (v (Ideal.Quotient.mk I (X 0))) = 0
    rw [hv_eval]
    simp [y']

end NonVacuityWitness

end Papers.arxiv_1508_05511
