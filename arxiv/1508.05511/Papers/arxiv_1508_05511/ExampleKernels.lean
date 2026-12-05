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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_1508_05511.Examples

import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Full Kernel Computations and Parameter Connections (`ex 4`, `tutorial`)

Formalizes the full target field, degree-50 series evaluation, kernel equality, parameter-ring
embedding, and `B₁` extension from Sections 2 and 5 of `arXiv:1508.05511` (`v1`):

* `ex4BaseField`, `ex4Field`, `ex4a1`, `ex4a2`, `ex4a3`: constructs
  `k' = ℚ(a₁, a₂)[a₃] / (a₃² + a₃ + 1)` with algebraically independent `a₁, a₂` over `ℚ`.
* `ex4TargetRing`, `ex4Y3Series`, `ex4B`, `ex4V`, `ex4V_ker_eq`: defines the full morphism
  `v : B →ₐ[A] A'` including the degree-50 truncated series `ex4Y3Series` (`main.tex:288, 608`)
  and proves `RingHom.ker ex4V.toRingHom = Ideal.span {mk (Y₁² + Y₁Y₂ + Y₂²)}` (`main.tex:299`).
* `ex4ParamToField`, `ex4ParamToField_injective`: injects `ex4ParamRing` into `ex4Field`
  (`Y₄ ↦ a = (2a₁a₃ + a₁)⁻¹`, `main.tex:304`).
* `ex4B₁`, `ex4V₁`, `ex4V₁_comp_ex4BToB₁`, `ex4B₁_d_eq`, `ex4V_factors_smoothModel`: constructs
  `B₁ = B / Ker v [Y₄] / (-x₂ + (Y₁ + 2Y₂)Y₄)`, extends `ex4V` to `ex4V₁` sending `Y₄ ↦ a`,
  verifies `x₂² = (Y₁ + 2Y₂)² Y₄²` in `ex4B₁` (`main.tex:302-304`), and factors `ex4V` through
  `B''_{2T+1}` (`main.tex:293`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1508_05511

open MvPolynomial

section FieldHelpers

private lemma poly_coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Every nonzero polynomial in `ℚ[X₀, ..., X_{n-1}]` has a nonvanishing rational evaluation. -/
theorem mvPoly_rat_exists_eval_ne_zero :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℚ), p ≠ 0 → ∃ x : Fin n → ℚ, eval x p ≠ 0
  | 0, p, hp => by
      have hC : p = C (eval Fin.elim0 p) := by
        clear hp
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
        | mul_X _ k => exact Fin.elim0 k
      refine ⟨Fin.elim0, fun h0 ↦ hp ?_⟩
      rw [hC, h0, map_zero]
  | n + 1, p, hp => by
      let q : Polynomial (MvPolynomial (Fin n) ℚ) := finSuccEquiv ℚ n p
      have hq : q ≠ 0 := fun h0 ↦ hp ((finSuccEquiv ℚ n).injective (by simpa [q] using h0))
      obtain ⟨v, hv⟩ := mvPoly_rat_exists_eval_ne_zero q.leadingCoeff
        (Polynomial.leadingCoeff_ne_zero.mpr hq)
      let qv : Polynomial ℚ := q.map (eval v)
      have hqv : qv ≠ 0 := fun h0 ↦ hv <| by
        have := congrArg (fun r : Polynomial ℚ ↦ r.coeff q.natDegree) h0
        simpa [qv] using this
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset qv.roots.toFinset
      have hav : qv.eval a ≠ 0 := fun h0 ↦ ha (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hqv).mpr h0))
      refine ⟨Fin.cons a v, fun h0 ↦ hav ?_⟩
      let lhs : Polynomial (MvPolynomial (Fin n) ℚ) →+* ℚ :=
        (eval (Fin.cons a v) : MvPolynomial (Fin (n + 1)) ℚ →+* ℚ).comp
          (finSuccEquiv ℚ n).symm.toRingHom
      let rhs : Polynomial (MvPolynomial (Fin n) ℚ) →+* ℚ :=
        (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (eval v : _ →+* ℚ))
      have hC_eq : lhs.comp Polynomial.C = rhs.comp Polynomial.C := MvPolynomial.ringHom_ext
        (fun s ↦ by
          have hc : (finSuccEquiv ℚ n).symm (Polynomial.C (C s)) = C s :=
            (finSuccEquiv ℚ n).symm_apply_eq.mpr (by simp [finSuccEquiv_apply])
          change eval (Fin.cons a v) ((finSuccEquiv ℚ n).symm (Polynomial.C (C s))) =
            (Polynomial.map (eval v) (Polynomial.C (C s))).eval a
          rw [hc, Polynomial.map_C]; simp)
        (fun j ↦ by
          have hj : (finSuccEquiv ℚ n).symm (Polynomial.C (X j)) = X j.succ :=
            (finSuccEquiv ℚ n).symm_apply_eq.mpr finSuccEquiv_X_succ.symm
          change eval (Fin.cons a v) ((finSuccEquiv ℚ n).symm (Polynomial.C (X j))) =
            (Polynomial.map (eval v) (Polynomial.C (X j))).eval a
          rw [hj, Polynomial.map_C]; simp)
      have hlhs_rhs : lhs = rhs := Polynomial.ringHom_ext
        (fun r ↦ RingHom.congr_fun hC_eq r)
        (by
          have hx : (finSuccEquiv ℚ n).symm Polynomial.X = X 0 :=
            (finSuccEquiv ℚ n).symm_apply_eq.mpr finSuccEquiv_X_zero.symm
          change eval (Fin.cons a v) ((finSuccEquiv ℚ n).symm Polynomial.X) =
            (Polynomial.map (eval v) Polynomial.X).eval a
          rw [hx, Polynomial.map_X]; simp)
      have hev : eval (Fin.cons a v) p = qv.eval a := by
        have hpq : (finSuccEquiv ℚ n).symm q = p := (finSuccEquiv ℚ n).symm_apply_apply p
        have h1 := RingHom.congr_fun hlhs_rhs q
        simpa [lhs, rhs, qv, hpq, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom] using h1
      rw [hev] at h0; exact h0

/-- If `K` is a field with no root of `T² + T + 1`, then `X² + X + 1` is irreducible over `K`. -/
theorem irreducible_X_sq_add_X_add_one {K : Type*} [Field K]
    (hno : ∀ t : K, t ^ 2 + t + 1 ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K) := by
  have hm : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).Monic := by monicity!
  have hnd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).natDegree = 2 := by
    compute_degree!
  refine by_contra fun h ↦ ?_
  obtain ⟨c₁, c₂, hmul, hadd⟩ :=
    (Polynomial.Monic.not_irreducible_iff_exists_add_mul_eq_coeff hm hnd).mp h
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one] at hmul hadd
  norm_num at hmul hadd
  exact hno (-c₁) (by linear_combination -c₁ * hadd + hmul)

private lemma poly_mod_quad_ex4 {R : Type*} [CommRing R] (q : MvPolynomial (Fin 3) R) :
    ∃ P₀ P₁ : MvPolynomial (Fin 2) R,
      q - (aeval ![X 0, X 2] P₀ + X 1 * aeval ![X 0, X 2] P₁) ∈
        Ideal.span {X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2} := by
  let I : Ideal (MvPolynomial (Fin 3) R) := Ideal.span {X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2}
  let E (a b : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
    aeval ![X 0, X 2] a + X 1 * aeval ![X 0, X 2] b
  induction q using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, by simp⟩
  | add r s hr hs =>
    obtain ⟨a₁, b₁, hr⟩ := hr; obtain ⟨a₂, b₂, hs⟩ := hs
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [show (r + s) - E (a₁ + a₂) (b₁ + b₂) = (r - E a₁ b₁) + (s - E a₂ b₂) by
      dsimp only [E]; simp only [map_add]; ring]
    exact I.add_mem hr hs
  | mul_X r k hr =>
    obtain ⟨a, b, hr⟩ := hr; fin_cases k
    · refine ⟨X 0 * a, X 0 * b, ?_⟩
      change r * X 0 - E (X 0 * a) (X 0 * b) ∈ I
      rw [show r * X 0 - E (X 0 * a) (X 0 * b) = X 0 * (r - E a b) by
        dsimp only [E]; simp only [map_mul, aeval_X, Matrix.cons_val_zero]; ring]
      exact I.mul_mem_left _ hr
    · refine ⟨-(X 0 ^ 2 * b), a - X 0 * b, ?_⟩
      change r * X 1 - E (-(X 0 ^ 2 * b)) (a - X 0 * b) ∈ I
      rw [show r * X 1 - E (-(X 0 ^ 2 * b)) (a - X 0 * b) =
          X 1 * (r - E a b) + (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) * aeval ![X 0, X 2] b by
        dsimp only [E]; simp only [map_sub, map_neg, map_mul, map_pow, aeval_X,
          Matrix.cons_val_zero]; ring]
      exact I.add_mem (I.mul_mem_left _ hr) (I.mul_mem_right _ (Ideal.subset_span rfl))
    · refine ⟨X 1 * a, X 1 * b, ?_⟩
      change r * X 2 - E (X 1 * a) (X 1 * b) ∈ I
      rw [show r * X 2 - E (X 1 * a) (X 1 * b) = X 2 * (r - E a b) by
        dsimp only [E]; simp only [map_mul, aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring]
      exact I.mul_mem_left _ hr

private lemma subst_mvPS_fin2_to_PS {K : Type*} [CommRing K]
    (a b : PowerSeries K) (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) :
    ∃ φ : MvPowerSeries (Fin 2) K →ₐ[K] PowerSeries K,
      φ (MvPowerSeries.X 0) = a ∧ φ (MvPowerSeries.X 1) = b ∧
        ∀ p : MvPolynomial (Fin 2) K, φ p = aeval ![a, b] p := by
  let hsub : MvPowerSeries.HasSubst ![a, b] := MvPowerSeries.hasSubst_of_constantCoeff_zero
    fun i ↦ by fin_cases i <;> [exact ha; exact hb]
  refine ⟨MvPowerSeries.substAlgHom hsub, MvPowerSeries.substAlgHom_X hsub 0,
    MvPowerSeries.substAlgHom_X hsub 1,
    fun p ↦ MvPowerSeries.substAlgHom_coe hsub p⟩

private lemma poly_fin1_scale_inj {D : Type*} [CommRing D] [IsDomain D] {a : D} (ha : a ≠ 0) :
    Function.Injective
      (eval₂Hom (C : D →+* MvPolynomial (Fin 1) D) (fun _ : Fin 1 ↦ X 0 * C a)) := by
  let f : MvPolynomial (Fin 1) D →+* MvPolynomial (Fin 1) D := eval₂Hom C fun _ ↦ X 0 * C a
  let e : MvPolynomial (Fin 1) D →+* Polynomial D := (aeval ![Polynomial.X]).toRingHom
  let eInv : Polynomial D →+* MvPolynomial (Fin 1) D := (Polynomial.aeval (X 0)).toRingHom
  let f₁ : Polynomial D →+* Polynomial D :=
    (Polynomial.aeval (Polynomial.C a * Polynomial.X)).toRingHom
  have he_id : eInv.comp e = RingHom.id _ := MvPolynomial.ringHom_ext
    (fun c ↦ by simp [e, eInv]) (fun k ↦ by fin_cases k; simp [e, eInv])
  have he_inj : Function.Injective e := fun p q hpq ↦ by
    have hp := RingHom.congr_fun he_id p
    have hq := RingHom.congr_fun he_id q
    change eInv (e p) = p at hp; change eInv (e q) = q at hq
    rw [← hp, ← hq, hpq]
  have hcomp_hom : e.comp f = f₁.comp e := MvPolynomial.ringHom_ext
    (fun r ↦ by simp [e, f, f₁])
    (fun k ↦ by fin_cases k; simp [e, f, f₁, mul_comm Polynomial.X])
  have hcomp (p : MvPolynomial (Fin 1) D) : e (f p) = f₁ (e p) :=
    RingHom.congr_fun hcomp_hom p
  have hcoeff (P : Polynomial D) (n : ℕ) : (f₁ P).coeff n = a ^ n * P.coeff n := by
    induction P using Polynomial.induction_on' generalizing n with
    | add _ _ h₁ h₂ => simp only [map_add, Polynomial.coeff_add, h₁, h₂, mul_add]
    | monomial k r =>
      simp only [f₁, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
        Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases h : k = n
      · subst h; simp [mul_comm r]
      · simp [Ne.symm h]
  intro p q hpq
  apply he_inj
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_
  have hc := congrArg (fun g : Polynomial D ↦ g.coeff n)
    ((hcomp p).symm.trans ((congrArg e hpq).trans (hcomp q)))
  rw [hcoeff, hcoeff] at hc
  exact mul_left_cancel₀ (pow_ne_zero n ha) hc

private lemma poly_coeff_pow_linear {R : Type*} [CommRing R] (u v : R) :
    ∀ k : ℕ, ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ k).coeff k = v ^ k ∧
      ∀ n : ℕ, k < n → ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ k).coeff n = 0
  | 0 => ⟨by simp, fun n hn ↦ by simp [Polynomial.coeff_one, Nat.ne_of_gt hn]⟩
  | k + 1 => by
      obtain ⟨hk1, hk2⟩ := poly_coeff_pow_linear u v k
      have hmul : (Polynomial.C u + Polynomial.C v * Polynomial.X) ^ (k + 1) =
          Polynomial.C u * (Polynomial.C u + Polynomial.C v * Polynomial.X) ^ k +
            Polynomial.C v * (Polynomial.X *
              (Polynomial.C u + Polynomial.C v * Polynomial.X) ^ k) := by ring
      refine ⟨?_, fun n hn ↦ ?_⟩
      · rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hk2 (k + 1) (Nat.lt_succ_self k),
          mul_zero, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hk1, pow_succ']
      · rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hk2 n (by omega), mul_zero,
          zero_add, Polynomial.coeff_C_mul]
        rcases n with _ | n
        · omega
        · rw [Polynomial.coeff_X_mul, hk2 n (by omega), mul_zero]

private lemma poly_fin2_algIndep_shift_inj {D : Type*} [CommRing D] [IsDomain D]
    {a b c : D} (ha : a ≠ 0) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) D)
    (hR : eval ![X 0 * C a, X 0 * C b + X 1 * C c]
      (MvPolynomial.map C R : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) D)) = 0) :
    R = 0 := by
  let sw := renameEquiv D (Equiv.swap (0 : Fin 2) 1)
  let eqv := sw.toRingEquiv.trans (finSuccEquiv D 1).toRingEquiv
  let g : MvPolynomial (Fin 1) D →+* MvPolynomial (Fin 1) D := eval₂Hom C fun _ ↦ X 0 * C a
  let P : Polynomial (MvPolynomial (Fin 1) D) := eqv R
  let evalB : Polynomial (MvPolynomial (Fin 1) D) →+* Polynomial (MvPolynomial (Fin 1) D) :=
    Polynomial.eval₂RingHom (Polynomial.C.comp g)
      (Polynomial.C (X 0 * C b) + Polynomial.C (C c) * Polynomial.X)
  let evP : Polynomial (MvPolynomial (Fin 1) D) := evalB P
  have heqv_C (r : D) : eqv (C r) = Polynomial.C (C r) := by
    change finSuccEquiv D 1 (sw (C r)) = _; simp [sw, finSuccEquiv_apply]
  have heqv_X0 : eqv (X 0) = Polynomial.C (X 0) := by
    change finSuccEquiv D 1 (rename _ (X 0)) = _
    rw [rename_X, show Equiv.swap (0 : Fin 2) 1 0 = Fin.succ 0 by decide, finSuccEquiv_X_succ]
  have heqv_X1 : eqv (X 1) = Polynomial.X := by
    change finSuccEquiv D 1 (rename _ (X 1)) = _
    rw [rename_X, show Equiv.swap (0 : Fin 2) 1 1 = 0 by decide, finSuccEquiv_X_zero]
  have hev_hom :
      eqv.toRingHom.comp ((eval ![X 0 * C a, X 0 * C b + X 1 * C c]).comp
        (MvPolynomial.map (C : D →+* MvPolynomial (Fin 2) D))) =
      evalB.comp eqv.toRingHom := MvPolynomial.ringHom_ext
    (fun r ↦ by simp [heqv_C, evalB, g])
    (fun k ↦ by
      fin_cases k
      · simp [heqv_X0, heqv_C, evalB, g]
      · simp [heqv_X0, heqv_X1, heqv_C, evalB])
  have hev0 : evP = 0 := by
    have h1 := RingHom.congr_fun hev_hom R
    change eqv (eval ![X 0 * C a, X 0 * C b + X 1 * C c] (MvPolynomial.map C R)) = evP at h1
    rw [hR, map_zero] at h1; exact h1.symm
  have hP0 : P = 0 := by_contra fun hne ↦ by
    let d := P.natDegree
    have hc_d : evP.coeff d = g P.leadingCoeff * C c ^ d := by
      dsimp only [evP, evalB]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, poly_coeff_finset_sum,
        Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      · simp only [RingHom.comp_apply, Polynomial.coeff_C_mul, Polynomial.leadingCoeff]
        rw [show P.natDegree = d from rfl, (poly_coeff_pow_linear _ _ d).1]
      · intro k hk; rw [Finset.mem_range] at hk
        simp only [RingHom.comp_apply, Polynomial.coeff_C_mul,
          (poly_coeff_pow_linear _ _ k).2 d hk, mul_zero]
    rw [hev0, Polynomial.coeff_zero] at hc_d
    have hc0 : (C c : MvPolynomial (Fin 1) D) ^ d ≠ 0 := pow_ne_zero d (C_ne_zero.mpr hc)
    have hg0 : g P.leadingCoeff = 0 := (mul_eq_zero.mp hc_d.symm).resolve_right hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
      ((RingHom.injective_iff_ker_eq_bot g).mp (poly_fin1_scale_inj ha) |>.le hg0)
  exact eqv.injective (hP0.trans (map_zero eqv).symm)

private lemma poly_fin2_polyQ_to_polyMvQ_inj :
    Function.Injective (eval₂Hom
      (Polynomial.mapRingHom (C : ℚ →+* MvPolynomial (Fin 2) ℚ))
      ![Polynomial.C (X 0), Polynomial.C (X 1)] :
        MvPolynomial (Fin 2) (Polynomial ℚ) →+* Polynomial (MvPolynomial (Fin 2) ℚ)) := by
  let ι₀ : MvPolynomial (Fin 2) (Polynomial ℚ) →+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
    eval₂Hom (Polynomial.mapRingHom C) ![Polynomial.C (X 0), Polynomial.C (X 1)]
  have hcoeff (F : MvPolynomial (Fin 2) (Polynomial ℚ)) (n : ℕ) (e : Fin 2 →₀ ℕ) :
      ((ι₀ F).coeff n).coeff e = (F.coeff e).coeff n := by
    induction F using MvPolynomial.induction_on generalizing e with
    | C p =>
      simp only [ι₀, eval₂Hom_C, coeff_C]
      split_ifs with h
      · subst h; simp
      · simp [h]
    | add _ _ hf hg =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
    | mul_X f k hf =>
      fin_cases k
      · change ((ι₀ (f * X 0)).coeff n).coeff e = ((f * X 0).coeff e).coeff n
        have hx0 : ι₀ (X 0) = Polynomial.C (X 0) := by simp [ι₀]
        rw [map_mul, hx0, Polynomial.coeff_mul_C, MvPolynomial.coeff_mul_X',
          MvPolynomial.coeff_mul_X']
        split_ifs <;> simp [hf]
      · change ((ι₀ (f * X 1)).coeff n).coeff e = ((f * X 1).coeff e).coeff n
        have hx1 : ι₀ (X 1) = Polynomial.C (X 1) := by simp [ι₀]
        rw [map_mul, hx1, Polynomial.coeff_mul_C, MvPolynomial.coeff_mul_X',
          MvPolynomial.coeff_mul_X']
        split_ifs <;> simp [hf]
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro F hF; ext e n
  rw [← hcoeff F n e, hF]; simp

end FieldHelpers

section Ex4AndTutorial

/-- Rational function field `ℚ(a₁, a₂) = Frac(ℚ[a₁, a₂])` (`main.tex:281, 321`). -/
@[expose] noncomputable def ex4BaseField : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- Field instance on `ex4BaseField`. -/
noncomputable instance instFieldEx4BaseField : Field ex4BaseField :=
  inferInstanceAs (Field (FractionRing (MvPolynomial (Fin 2) ℚ)))

/-- `ℚ`-algebra instance on `ex4BaseField`. -/
noncomputable instance instAlgebraRatEx4BaseField : Algebra ℚ ex4BaseField :=
  inferInstanceAs (Algebra ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)))

/-- `MvPolynomial (Fin 2) ℚ`-algebra instance on `ex4BaseField`. -/
noncomputable instance instAlgebraMvPolyEx4BaseField :
    Algebra (MvPolynomial (Fin 2) ℚ) ex4BaseField :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)))

/-- `IsFractionRing` instance on `ex4BaseField`. -/
instance instIsFractionRingEx4BaseField :
    IsFractionRing (MvPolynomial (Fin 2) ℚ) ex4BaseField :=
  inferInstanceAs (IsFractionRing (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)))

/-- Scalar tower `ℚ → ℚ[a₁, a₂] → ex4BaseField`. -/
instance instIsScalarTowerRatMvPolyEx4BaseField :
    IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) ex4BaseField :=
  inferInstanceAs
    (IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)))

/-- Characteristic zero instance on `ex4BaseField`. -/
instance instCharZeroEx4BaseField : CharZero ex4BaseField :=
  (RingHom.charZero_iff (algebraMap ℚ ex4BaseField).injective).mp inferInstance

private lemma ex4BaseField_no_omega_root (t : ex4BaseField) : t ^ 2 + t + 1 ≠ 0 := by
  intro ht
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) t
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hqm : (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField q) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hpq : (2 * p + q) ^ 2 + 3 * q ^ 2 = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
      ex4BaseField <| by
    have h4 : (2 * (algebraMap _ ex4BaseField p /
        algebraMap _ ex4BaseField q) + 1) ^ 2 + 3 = 0 := by
      linear_combination 4 * ht
    have hm := congrArg (· * (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField q) ^ 2) h4
    field_simp [hqm] at hm
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]
    linear_combination hm
  obtain ⟨x, hx⟩ := mvPoly_rat_exists_eval_ne_zero q hq0
  have hrat := congrArg (eval x) hpq
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hrat
  nlinarith [sq_nonneg (2 * eval x p + eval x q), sq_pos_of_ne_zero hx]

/-- Ideal `(a₃² + a₃ + 1)` in `ℚ(a₁, a₂)[a₃]`. -/
@[expose] noncomputable def ex4FieldIdeal : Ideal (Polynomial ex4BaseField) :=
  Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1}

/-- Maximality of `ex4FieldIdeal` in `ex4BaseField[a₃]`. -/
theorem ex4FieldIdeal_isMaximal : ex4FieldIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible <|
    irreducible_X_sq_add_X_add_one ex4BaseField_no_omega_root

/-- Field `k' = ℚ(a₁, a₂)[a₃] / (a₃² + a₃ + 1)` of `ex 4` and `tutorial` (`main.tex:281, 601`). -/
@[expose] noncomputable def ex4Field : Type := Polynomial ex4BaseField ⧸ ex4FieldIdeal

/-- Field instance on `ex4Field`. -/
noncomputable instance instFieldEx4Field : Field ex4Field :=
  let _ : ex4FieldIdeal.IsMaximal := ex4FieldIdeal_isMaximal
  Ideal.Quotient.field ex4FieldIdeal

/-- `ex4BaseField`-algebra instance on `ex4Field`. -/
noncomputable instance instAlgebraBaseEx4Field : Algebra ex4BaseField ex4Field :=
  inferInstanceAs (Algebra ex4BaseField (Polynomial ex4BaseField ⧸ ex4FieldIdeal))

/-- Characteristic zero instance on `ex4Field`. -/
instance instCharZeroEx4Field : CharZero ex4Field :=
  (RingHom.charZero_iff (algebraMap ex4BaseField ex4Field).injective).mp inferInstance

/-- Scalar tower `ℚ → ex4BaseField → ex4Field`. -/
instance instIsScalarTowerRatEx4Field : IsScalarTower ℚ ex4BaseField ex4Field :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦
    (RingHom.map_rat_algebraMap (algebraMap ex4BaseField ex4Field) r).symm)

/-- Transcendental parameter `a₁ ∈ ex4Field` (`main.tex:281`). -/
@[expose] noncomputable def ex4a1 : ex4Field :=
  algebraMap ex4BaseField ex4Field (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0))

/-- Transcendental parameter `a₂ ∈ ex4Field` (`main.tex:281`). -/
@[expose] noncomputable def ex4a2 : ex4Field :=
  algebraMap ex4BaseField ex4Field (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1))

/-- Primitive cube root of unity `a₃ ∈ ex4Field` (`main.tex:281`). -/
@[expose] noncomputable def ex4a3 : ex4Field :=
  Ideal.Quotient.mk ex4FieldIdeal Polynomial.X

/-- `ex4a3` satisfies `a₃² + a₃ + 1 = 0` (`main.tex:281`). -/
theorem ex4a3_sq : ex4a3 ^ 2 + ex4a3 + 1 = 0 := by
  have h : (Ideal.Quotient.mk ex4FieldIdeal
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ex4BaseField) : ex4Field) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_add, map_add, map_pow, map_one] at h
  exact h

/-- The elements `ex4a1, ex4a2` in `ex4Field` are algebraically independent over `ℚ`
(`main.tex:281`). -/
theorem ex4_a1_a2_algIndep : AlgebraicIndependent ℚ ![ex4a1, ex4a2] := by
  rw [algebraicIndependent_iff_injective_aeval]
  have hcomp : (aeval ![ex4a1, ex4a2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ex4Field).toRingHom =
      (algebraMap ex4BaseField ex4Field).comp
        (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField) :=
    MvPolynomial.ringHom_ext
      (fun r ↦ by
        simp [IsScalarTower.algebraMap_apply ℚ ex4BaseField ex4Field,
          IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) ex4BaseField])
      (fun i ↦ by fin_cases i <;> simp [ex4a1, ex4a2])
  change Function.Injective
    (aeval ![ex4a1, ex4a2] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ex4Field).toRingHom
  rw [hcomp]
  exact (algebraMap ex4BaseField ex4Field).injective.comp
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) ex4BaseField)

/-- `2 * ex4a1 * ex4a3 + ex4a1` is a unit in `ex4Field` (`main.tex:302`). -/
theorem ex4_isUnit_deriv : IsUnit (2 * ex4a1 * ex4a3 + ex4a1) := by
  have ha1 : ex4a1 ≠ 0 := by simpa using ex4_a1_a2_algIndep.ne_zero 0
  have h2a3 : 2 * ex4a3 + 1 ≠ 0 := fun h0 ↦ by
    have h3 : (3 : ex4Field) = 0 := by linear_combination 4 * ex4a3_sq - (2 * ex4a3 + 1) * h0
    have h3q : (3 : ℚ) = 0 := (algebraMap ℚ ex4Field).injective (by simp [h3])
    norm_num at h3q
  exact IsUnit.mk0 _ (by
    rw [show 2 * ex4a1 * ex4a3 + ex4a1 = ex4a1 * (2 * ex4a3 + 1) by ring]
    exact mul_ne_zero ha1 h2a3)

/-- Target formal power series ring `A' = ex4Field⟦x₁, x₂⟧ / (x₁³ - x₂²)` (`main.tex:282`). -/
@[expose] noncomputable def ex4TargetRing : Type := cuspPowerSeriesRing ex4Field

/-- Commutative ring instance on `ex4TargetRing`. -/
noncomputable instance instCommRingEx4TargetRing : CommRing ex4TargetRing :=
  inferInstanceAs (CommRing (cuspPowerSeriesRing ex4Field))

/-- `ex4Field`-algebra instance on `ex4TargetRing`. -/
noncomputable instance instAlgebraFieldEx4TargetRing : Algebra ex4Field ex4TargetRing :=
  inferInstanceAs (Algebra ex4Field (cuspPowerSeriesRing ex4Field))

/-- `cuspLocalRing`-algebra instance on `ex4TargetRing`. -/
noncomputable instance instAlgebraCuspLocalEx4TargetRing : Algebra cuspLocalRing ex4TargetRing :=
  (cuspLocalToPowerSeries ex4Field).toAlgebra

private lemma algebraMap_ex4Target_x1 :
    algebraMap cuspLocalRing ex4TargetRing cuspLocalX1 =
      Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
        (MvPowerSeries.X 0) :=
  cuspLocalToPowerSeries_cuspLocalX1 ex4Field

private lemma algebraMap_ex4Target_x2 :
    algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 =
      Ideal.Quotient.mk (Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2})
        (MvPowerSeries.X 1) :=
  cuspLocalToPowerSeries_cuspLocalX2 ex4Field

/-- Degree-50 series `y₃ = a₁ ∑_{i=0}^{30} x₁^i/i! + a₂ x₂ ∑_{i=31}^{50} x₁^i/i!`
(`main.tex:288, 608`). -/
@[expose] noncomputable def ex4Y3Series (a₁ a₂ : ex4Field) : ex4TargetRing :=
  let x₁ : ex4TargetRing := algebraMap cuspLocalRing ex4TargetRing cuspLocalX1
  let x₂ : ex4TargetRing := algebraMap cuspLocalRing ex4TargetRing cuspLocalX2
  algebraMap ex4Field ex4TargetRing a₁ *
      (∑ i ∈ Finset.range 31,
        algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (1 / (Nat.factorial i : ℚ))) *
          x₁ ^ i) +
    algebraMap ex4Field ex4TargetRing a₂ * x₂ *
      (∑ i ∈ Finset.Icc 31 50,
        algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field (1 / (Nat.factorial i : ℚ))) *
          x₁ ^ i)

/-- Defining ideal `(Y₁³ - Y₂³)` of `ex4B` (`main.tex:282`). -/
@[expose] noncomputable def ex4RelIdeal : Ideal (MvPolynomial (Fin 3) cuspLocalRing) :=
  Ideal.span {X 0 ^ 3 - X 1 ^ 3}

/-- Source algebra `B = A[Y₁, Y₂, Y₃] / (Y₁³ - Y₂³)` of `ex 4` (`main.tex:282`). -/
@[expose] noncomputable def ex4B : Type :=
  MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4RelIdeal

/-- Commutative ring instance on `ex4B`. -/
noncomputable instance instCommRingEx4B : CommRing ex4B :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4RelIdeal))

/-- `cuspLocalRing`-algebra instance on `ex4B`. -/
noncomputable instance instAlgebraCuspLocalEx4B : Algebra cuspLocalRing ex4B :=
  inferInstanceAs (Algebra cuspLocalRing (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4RelIdeal))

private noncomputable def ex4BMk : MvPolynomial (Fin 3) cuspLocalRing →ₐ[cuspLocalRing] ex4B :=
  Ideal.Quotient.mkₐ cuspLocalRing ex4RelIdeal

/-- Full `ex 4` morphism `v : B →ₐ[A] A'` including `ex4Y3Series` (`main.tex:285-289`). -/
@[expose] noncomputable def ex4V : ex4B →ₐ[cuspLocalRing] ex4TargetRing :=
  (Ideal.Quotient.liftₐ ex4RelIdeal
    (ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1) (algebraMap ex4Field ex4TargetRing ex4a3)
      (ex4Y3Series ex4a1 ex4a2)) fun p hp ↦ by
    rw [ex4RelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    have ha3 : (algebraMap ex4Field ex4TargetRing ex4a3) ^ 2 +
        algebraMap ex4Field ex4TargetRing ex4a3 + 1 = 0 := by
      have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
      rwa [map_add, map_add, map_pow, map_one, map_zero] at h
    simp [(ex4_eval_vanishes (A' := ex4TargetRing) ha3 _).1] :
      (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4RelIdeal) →ₐ[cuspLocalRing] ex4TargetRing)

/-- `{1, a₃}` is `ex4BaseField`-linearly independent inside `ex4Field`. -/
theorem ex4BaseField_linearIndep_one_a3 {c₀ c₁ : ex4BaseField}
    (h : algebraMap ex4BaseField ex4Field c₀ + algebraMap ex4BaseField ex4Field c₁ * ex4a3 = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  let P : Polynomial ex4BaseField := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
  have hdvd : Polynomial.X ^ 2 + Polynomial.X + 1 ∣ P := by
    rw [← Ideal.mem_span_singleton]
    change P ∈ ex4FieldIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mk ex4FieldIdeal (Polynomial.C c₀ +
      Polynomial.C c₁ * Polynomial.X) : ex4Field) = 0
    rw [map_add, map_mul]
    exact h
  have hP0 : P = 0 := by_contra fun hne ↦ by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hne
    have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ex4BaseField).natDegree = 2 := by
      compute_degree!
    have h3 : P.natDegree ≤ 1 := by dsimp [P]; compute_degree!
    omega
  exact ⟨by simpa [P] using congrArg (·.coeff 0) hP0,
    by simpa [P] using congrArg (·.coeff 1) hP0⟩

private lemma ex4_twoVar_poly_eq_zero (R : MvPolynomial (Fin 2) cuspCoordRing)
    (P₀_T P₁_T : Polynomial ℚ) (hP₁ : P₁_T ≠ 0)
    (hev : eval
        ![Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) *
            (Polynomial.X ^ 3 : Polynomial ex4BaseField),
          Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) *
              P₀_T.map (algebraMap ℚ ex4BaseField) +
            Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1)) *
              P₁_T.map (algebraMap ℚ ex4BaseField)]
        (MvPolynomial.map ((Polynomial.mapRingHom (algebraMap ℚ ex4BaseField)).comp
          cuspParamHom.toRingHom) R) = 0) :
    R = 0 := by
  let R_D : MvPolynomial (Fin 2) (Polynomial ℚ) := MvPolynomial.map cuspParamHom.toRingHom R
  let ι₀ : MvPolynomial (Fin 2) (Polynomial ℚ) →+* Polynomial (MvPolynomial (Fin 2) ℚ) :=
    eval₂Hom (Polynomial.mapRingHom C) ![Polynomial.C (X 0), Polynomial.C (X 1)]
  let ι_B : MvPolynomial (Fin 2) (Polynomial ℚ) →+* Polynomial ex4BaseField :=
    (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField)).comp ι₀
  have hι_inj : Function.Injective ι_B :=
    (Polynomial.map_injective (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField)
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) ex4BaseField)).comp
      poly_fin2_polyQ_to_polyMvQ_inj
  let f_l : MvPolynomial (Fin 2) cuspCoordRing →+* Polynomial ex4BaseField :=
    ι_B.comp ((eval ![X 0 * C (Polynomial.X ^ 3), X 0 * C P₀_T + X 1 * C P₁_T]).comp
      ((MvPolynomial.map (C : Polynomial ℚ →+* MvPolynomial (Fin 2) (Polynomial ℚ))).comp
        (MvPolynomial.map cuspParamHom.toRingHom)))
  let f_r : MvPolynomial (Fin 2) cuspCoordRing →+* Polynomial ex4BaseField :=
    (eval ![Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) *
        Polynomial.X ^ 3,
      Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) *
          P₀_T.map (algebraMap ℚ ex4BaseField) +
        Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1)) *
          P₁_T.map (algebraMap ℚ ex4BaseField)]).comp
      (MvPolynomial.map ((Polynomial.mapRingHom (algebraMap ℚ ex4BaseField)).comp
        cuspParamHom.toRingHom))
  have hcc : (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField).comp
      (C : ℚ →+* MvPolynomial (Fin 2) ℚ) = algebraMap ℚ ex4BaseField :=
    RingHom.ext fun q ↦
      (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) ex4BaseField q).symm
  have hflr : f_l = f_r := MvPolynomial.ringHom_ext
    (fun c ↦ by simp [f_l, f_r, ι_B, ι₀, hcc])
    (fun k ↦ by fin_cases k <;> simp [f_l, f_r, ι_B, ι₀, hcc])
  have hev_eq : ι_B (eval ![X 0 * C (Polynomial.X ^ 3), X 0 * C P₀_T + X 1 * C P₁_T]
      (MvPolynomial.map C R_D : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) (Polynomial ℚ)))) = 0 :=
    (RingHom.congr_fun hflr R).trans hev
  have hR_D0 : R_D = 0 := poly_fin2_algIndep_shift_inj (pow_ne_zero 3 Polynomial.X_ne_zero) hP₁ R_D
    (hι_inj (hev_eq.trans (map_zero ι_B).symm))
  ext d
  have hd := congrArg (fun f : MvPolynomial (Fin 2) (Polynomial ℚ) ↦ f.coeff d) hR_D0
  rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hd
  exact cuspParamHom_injective (hd.trans (map_zero cuspParamHom).symm)

/-- **Exact kernel equality for `ex 4` (`main.tex:299`)**:
`Ker ex4V = Ideal.span {mk (Y₁² + Y₁Y₂ + Y₂²)}` inside `B = A[Y₁, Y₂, Y₃] / (Y₁³ - Y₂³)`. -/
theorem ex4V_ker_eq :
    RingHom.ker ex4V.toRingHom =
      Ideal.span {(Ideal.Quotient.mk ex4RelIdeal (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) : ex4B)} := by
  let J₀ : Ideal (MvPolynomial (Fin 3) cuspLocalRing) := Ideal.span {X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2}
  have ha3 : (algebraMap ex4Field ex4TargetRing ex4a3) ^ 2 +
      algebraMap ex4Field ex4TargetRing ex4a3 + 1 = 0 := by
    have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
    rwa [map_add, map_add, map_pow, map_one, map_zero] at h
  refine le_antisymm ?_ (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
  · intro b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex4RelIdeal) b
    have hq_ev : ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
        (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2) q = 0 := hb
    have hsurj_A : ∀ p : MvPolynomial (Fin 3) cuspLocalRing,
        ∃ (s : cuspCoordRing), s ∈ cuspMaxIdeal.primeCompl ∧
          ∃ p₀ : MvPolynomial (Fin 3) cuspCoordRing,
            C (algebraMap cuspCoordRing cuspLocalRing s) * p =
              MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing) p₀ := fun p ↦ by
      choose x hx using fun e : Fin 3 →₀ ℕ ↦
        IsLocalization.mk'_surjective cuspMaxIdeal.primeCompl (p.coeff e)
      let num : (Fin 3 →₀ ℕ) → cuspCoordRing := fun e ↦ (x e).1
      let den : (Fin 3 →₀ ℕ) → cuspMaxIdeal.primeCompl := fun e ↦ (x e).2
      let S_prod : cuspMaxIdeal.primeCompl := ∏ e ∈ p.support, den e
      refine ⟨S_prod.1, S_prod.2, ∑ e ∈ p.support, monomial e
          (num e * (∏ f ∈ p.support.erase e, (den f).1)), ?_⟩
      rw [map_sum]; conv_lhs => rhs; rw [p.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [map_monomial, C_mul_monomial]; congr 1
      have hfac : (S_prod : cuspCoordRing) = (den e : cuspCoordRing) *
          ∏ f ∈ p.support.erase e, (den f : cuspCoordRing) := by
        change cuspMaxIdeal.primeCompl.subtype (∏ f ∈ p.support, den f) = _
        rw [map_prod]
        exact (Finset.mul_prod_erase p.support (fun f ↦ (den f : cuspCoordRing)) he).symm
      have hmke : (fun p ↦ match p with
          | (r, m) => IsLocalization.mk' cuspLocalRing r m) (x e) =
          IsLocalization.mk' cuspLocalRing (num e) (den e) := rfl
      rw [← hx e, hmke, hfac, map_mul, map_mul, mul_comm (algebraMap _ _ (den e : cuspCoordRing)),
        mul_assoc, IsLocalization.mk'_spec', mul_comm]
    obtain ⟨s, hs, q₀, hsq⟩ := hsurj_A q
    have hu_s : IsUnit (algebraMap cuspCoordRing cuspLocalRing s) :=
      IsLocalization.map_units cuspLocalRing ⟨s, hs⟩
    have hq₀_ev : ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
        (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)
        (MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing) q₀) = 0 := by
      rw [← hsq, map_mul, hq_ev, mul_zero]
    obtain ⟨R₀, R₁, hmod⟩ := poly_mod_quad_ex4 q₀
    have hJ : MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing)
        (q₀ - (aeval ![X 0, X 2] R₀ + X 1 * aeval ![X 0, X 2] R₁)) ∈ J₀ := by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmod
      rw [hw, map_mul]
      simp only [map_add, map_mul, map_pow, map_X]
      exact J₀.mul_mem_right _ (Ideal.subset_span rfl)
    have hJ0 : ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
        (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)
        (MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing)
          (q₀ - (aeval ![X 0, X 2] R₀ + X 1 * aeval ![X 0, X 2] R₁))) = 0 := by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hJ
      rw [hw, map_mul, (ex4_eval_vanishes (A' := ex4TargetRing) ha3 _).2, zero_mul]
    have hR₀₁_ev : ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
        (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)
        (MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing)
          (aeval ![X 0, X 2] R₀ + X 1 * aeval ![X 0, X 2] R₁)) = 0 := by
      rw [map_sub, map_sub, hq₀_ev, zero_sub, neg_eq_zero] at hJ0
      exact hJ0
    obtain ⟨φ_sub, hφ0, hφ1, _⟩ := subst_mvPS_fin2_to_PS (K := ex4Field)
      (PowerSeries.X ^ 2) (PowerSeries.X ^ 3) (by simp) (by simp)
    let I_ps : Ideal (MvPowerSeries (Fin 2) ex4Field) :=
      Ideal.span {MvPowerSeries.X 0 ^ 3 - MvPowerSeries.X 1 ^ 2}
    have hφ_ker : I_ps ≤ RingHom.ker φ_sub.toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; change φ_sub _ = 0
      rw [map_sub, map_pow, map_pow, hφ0, hφ1]; ring
    let toPS : ex4TargetRing →ₐ[ex4Field] PowerSeries ex4Field :=
      Ideal.Quotient.liftₐ I_ps φ_sub hφ_ker
    have htoPS_x1 : toPS (algebraMap cuspLocalRing ex4TargetRing cuspLocalX1) =
        PowerSeries.X ^ 2 := by rw [algebraMap_ex4Target_x1]; exact hφ0
    have htoPS_x2 : toPS (algebraMap cuspLocalRing ex4TargetRing cuspLocalX2) =
        PowerSeries.X ^ 3 := by rw [algebraMap_ex4Target_x2]; exact hφ1
    let P₀_T : Polynomial ℚ := ∑ i ∈ Finset.range 31,
      Polynomial.C (1 / (Nat.factorial i : ℚ) : ℚ) * Polynomial.X ^ (2 * i)
    let P₁_T : Polynomial ℚ := ∑ i ∈ Finset.Icc 31 50,
      Polynomial.C (1 / (Nat.factorial i : ℚ) : ℚ) * Polynomial.X ^ (2 * i + 3)
    have hP₁_ne : P₁_T ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun f : Polynomial ℚ ↦ f.coeff 103) h0
      have hsum : P₁_T.coeff 103 = 1 / (Nat.factorial 50 : ℚ) := by
        dsimp only [P₁_T]; rw [poly_coeff_finset_sum, Finset.sum_eq_single 50]
        · simp [show 2 * 50 + 3 = 103 by norm_num]
        · intro b _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
          intro hbd; exact hne (by omega)
        · intro h50; exact absurd (by simp : 50 ∈ Finset.Icc 31 50) h50
      rw [hsum, Polynomial.coeff_zero] at hc
      exact ne_of_gt (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos 50))) hc
    let P₀_B : Polynomial ex4BaseField :=
      Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) *
          P₀_T.map (algebraMap ℚ ex4BaseField) +
        Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 1)) *
          P₁_T.map (algebraMap ℚ ex4BaseField)
    let y1_B : Polynomial ex4BaseField :=
      Polynomial.C (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) * Polynomial.X ^ 3
    let polyB_to_PS : Polynomial ex4BaseField →+* PowerSeries ex4Field :=
      (PowerSeries.map (algebraMap ex4BaseField ex4Field)).comp Polynomial.coeToPowerSeries.ringHom
    have hpolyB_C (r : ex4BaseField) : polyB_to_PS (Polynomial.C r) =
        algebraMap ex4Field (PowerSeries ex4Field) (algebraMap ex4BaseField ex4Field r) := by
      simp [polyB_to_PS]
    have hpolyB_X : polyB_to_PS Polynomial.X = PowerSeries.X := by simp [polyB_to_PS]
    have hpolyB_coeff (P : Polynomial ex4BaseField) (n : ℕ) :
        PowerSeries.coeff n (polyB_to_PS P) =
          algebraMap ex4BaseField ex4Field (P.coeff n) := by
      simp [polyB_to_PS]
    have hpolyB_y3 : polyB_to_PS P₀_B = toPS (ex4Y3Series ex4a1 ex4a2) := by
      have hC_rat (q : ℚ) : polyB_to_PS (Polynomial.C (algebraMap ℚ ex4BaseField q)) =
          algebraMap ex4Field (PowerSeries ex4Field) (algebraMap ℚ ex4Field q) := by
        rw [hpolyB_C, ← IsScalarTower.algebraMap_apply ℚ ex4BaseField ex4Field]
      have hterm (q : ℚ) (k : ℕ) :
          polyB_to_PS (Polynomial.map (algebraMap ℚ ex4BaseField)
              (Polynomial.C q * Polynomial.X ^ k)) =
            algebraMap ex4Field (PowerSeries ex4Field) (algebraMap ℚ ex4Field q) *
              PowerSeries.X ^ k := by
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
          map_pow, hC_rat, hpolyB_X]
      dsimp only [P₀_B, ex4Y3Series, P₀_T, P₁_T]
      rw [map_add, map_mul, map_mul, hpolyB_C, hpolyB_C, map_add, map_mul, map_mul,
        map_mul, toPS.commutes, toPS.commutes, htoPS_x2, Polynomial.map_sum, Polynomial.map_sum,
        map_sum, map_sum, map_sum, map_sum]
      change algebraMap ex4Field (PowerSeries ex4Field) ex4a1 * _ +
          algebraMap ex4Field (PowerSeries ex4Field) ex4a2 * _ = _
      congr 1
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hterm, map_mul, map_pow, toPS.commutes, htoPS_x1, ← pow_mul, mul_comm 2 i, pow_mul]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hterm, map_mul, map_pow, toPS.commutes, htoPS_x1, pow_add, ← pow_mul]
        ring
    have hpolyB_cusp (c : cuspCoordRing) :
        polyB_to_PS ((cuspParamHom c).map (algebraMap ℚ ex4BaseField)) =
          toPS (algebraMap cuspLocalRing ex4TargetRing
            (algebraMap cuspCoordRing cuspLocalRing c)) := by
      let cuspMkL : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] cuspCoordRing :=
        Ideal.Quotient.mkₐ ℚ cuspRelIdeal
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := cuspRelIdeal) c
      change polyB_to_PS ((cuspParamHom (cuspMkL p)).map (algebraMap ℚ ex4BaseField)) =
        toPS (algebraMap cuspLocalRing ex4TargetRing
          (algebraMap cuspCoordRing cuspLocalRing (cuspMkL p)))
      let h1 : MvPolynomial (Fin 2) ℚ →+* PowerSeries ex4Field :=
        polyB_to_PS.comp ((Polynomial.mapRingHom (algebraMap ℚ ex4BaseField)).comp
          (cuspParamHom.toRingHom.comp cuspMkL.toRingHom))
      let h2 : MvPolynomial (Fin 2) ℚ →+* PowerSeries ex4Field :=
        toPS.toRingHom.comp ((algebraMap cuspLocalRing ex4TargetRing).comp
          ((algebraMap cuspCoordRing cuspLocalRing).comp cuspMkL.toRingHom))
      have hcomp : h1 = h2 := MvPolynomial.ringHom_ext
        (fun r ↦ by
          dsimp only [h1, h2]; simp only [RingHom.comp_apply]
          change polyB_to_PS (Polynomial.map (algebraMap ℚ ex4BaseField)
              (cuspParamHom (algebraMap ℚ cuspCoordRing r))) =
            toPS (algebraMap cuspLocalRing ex4TargetRing
              (algebraMap cuspCoordRing cuspLocalRing (cuspMkL (C r))))
          rw [cuspParamHom.commutes, Polynomial.algebraMap_eq, Polynomial.map_C, hpolyB_C,
            ← IsScalarTower.algebraMap_apply ℚ ex4BaseField ex4Field,
            show cuspMkL (C r) = algebraMap ℚ cuspCoordRing r from rfl,
            ← IsScalarTower.algebraMap_apply ℚ cuspCoordRing cuspLocalRing]
          change _ = toPS (cuspLocalToPowerSeries ex4Field
            (algebraMap cuspCoordRing cuspLocalRing (algebraMap ℚ cuspCoordRing r)))
          have hc_eq : cuspLocalToPowerSeries ex4Field
              (algebraMap cuspCoordRing cuspLocalRing (algebraMap ℚ cuspCoordRing r)) =
              algebraMap ex4Field ex4TargetRing (algebraMap ℚ ex4Field r) := by
            change cuspLocalToPowerSeries ex4Field
              (algebraMap cuspCoordRing cuspLocalRing (Ideal.Quotient.mk cuspRelIdeal (C r))) = _
            rw [cuspLocalToPowerSeries_algebraMap, eval₂Hom_C, RingHom.comp_apply,
              MvPowerSeries.c_eq_algebraMap]
            rfl
          rw [hc_eq, toPS.commutes])
        (fun k ↦ by
          dsimp only [h1, h2]; simp only [RingHom.comp_apply]
          fin_cases k
          · change polyB_to_PS (Polynomial.map (algebraMap ℚ ex4BaseField)
                (cuspParamHom (cuspMkL (X 0)))) =
              toPS (algebraMap cuspLocalRing ex4TargetRing cuspLocalX1)
            have hx1 : cuspParamHom (cuspMkL (X 0)) = Polynomial.X ^ 2 := by
              change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (X 0) = _; simp
            rw [htoPS_x1, hx1]; simp [polyB_to_PS]
          · change polyB_to_PS (Polynomial.map (algebraMap ℚ ex4BaseField)
                (cuspParamHom (cuspMkL (X 1)))) =
              toPS (algebraMap cuspLocalRing ex4TargetRing cuspLocalX2)
            have hx2 : cuspParamHom (cuspMkL (X 1)) = Polynomial.X ^ 3 := by
              change aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3] (X 1) = _; simp
            rw [htoPS_x2, hx2]; simp [polyB_to_PS])
      exact RingHom.congr_fun hcomp p
    let evB (S : MvPolynomial (Fin 2) cuspCoordRing) : Polynomial ex4BaseField :=
      eval ![y1_B, P₀_B] (MvPolynomial.map
        ((Polynomial.mapRingHom (algebraMap ℚ ex4BaseField)).comp cuspParamHom.toRingHom) S)
    have hcomp_R (S : MvPolynomial (Fin 2) cuspCoordRing) :
        toPS (ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
          (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)
          (MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing) (aeval ![X 0, X 2] S))) =
          polyB_to_PS (evB S) := by
      let ev_l : MvPolynomial (Fin 2) cuspCoordRing →+* PowerSeries ex4Field :=
        toPS.toRingHom.comp ((ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
          (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)).toRingHom.comp
          ((MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing)).comp
            (aeval ![X 0, X 2]).toRingHom))
      let ev_r : MvPolynomial (Fin 2) cuspCoordRing →+* PowerSeries ex4Field :=
        polyB_to_PS.comp ((eval ![y1_B, P₀_B]).comp
          (MvPolynomial.map ((Polynomial.mapRingHom (algebraMap ℚ ex4BaseField)).comp
            cuspParamHom.toRingHom)))
      have hev_hom : ev_l = ev_r := MvPolynomial.ringHom_ext
        (fun c ↦ by
          dsimp only [ev_l, ev_r]
          change toPS (ex4Eval _ _ _ (MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing)
              (aeval ![X 0, X 2] (C c)))) =
            polyB_to_PS (eval ![y1_B, P₀_B] (MvPolynomial.map _ (C c)))
          rw [aeval_C, algebraMap_eq (R := cuspCoordRing) (σ := Fin 3),
            MvPolynomial.map_C, MvPolynomial.map_C, ← algebraMap_eq (R := cuspLocalRing),
            AlgHom.commutes, eval_C]
          exact (hpolyB_cusp c).symm)
        (fun k ↦ by
          dsimp only [ev_l, ev_r]; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          fin_cases k
          · change toPS (ex4Eval _ _ _ (MvPolynomial.map _ (aeval ![X 0, X 2] (X 0)))) =
              polyB_to_PS (eval ![y1_B, P₀_B] (MvPolynomial.map _ (X 0)))
            rw [aeval_X]; dsimp; rw [map_X, map_X, eval_X]; dsimp; rw [ex4Eval_X]; dsimp
            rw [map_mul, toPS.commutes, htoPS_x2]
            dsimp only [y1_B]; rw [map_mul, map_pow, hpolyB_C, hpolyB_X]; rfl
          · change toPS (ex4Eval _ _ _ (MvPolynomial.map _ (aeval ![X 0, X 2] (X 1)))) =
              polyB_to_PS (eval ![y1_B, P₀_B] (MvPolynomial.map _ (X 1)))
            rw [aeval_X]; dsimp; rw [map_X, map_X, eval_X]; dsimp; rw [ex4Eval_X]; dsimp
            exact hpolyB_y3.symm)
      exact RingHom.congr_fun hev_hom S
    have hps0 : polyB_to_PS (evB R₀) +
        algebraMap ex4BaseField ex4Field (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) •
          ex4a3 • (PowerSeries.X ^ 3 * polyB_to_PS (evB R₁)) = 0 := by
      have h1 := congrArg toPS hR₀₁_ev
      simp only [map_zero, map_add, map_mul] at h1
      have hX1 : toPS (ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
          (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)
          (MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing) (X 1))) =
          algebraMap ex4Field (PowerSeries ex4Field)
            (algebraMap ex4BaseField ex4Field
              (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0))) *
            algebraMap ex4Field (PowerSeries ex4Field) ex4a3 * PowerSeries.X ^ 3 := by
        rw [map_X, ex4Eval_X]; dsimp
        rw [map_mul, map_mul, toPS.commutes, toPS.commutes, htoPS_x2]; rfl
      rw [hcomp_R R₀, hX1, hcomp_R R₁] at h1
      convert h1 using 1; simp [Algebra.smul_def]; ring
    have hev0_B : evB R₀ = 0 ∧ evB R₁ = 0 := by
      have hcoeff_B (n : ℕ) :
          algebraMap ex4BaseField ex4Field ((evB R₀).coeff n) +
            algebraMap ex4BaseField ex4Field
              (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0) *
                (Polynomial.X ^ 3 * evB R₁).coeff n) * ex4a3 = 0 := by
        have hc := congrArg (PowerSeries.coeff n) hps0
        simp only [map_add, map_zero, PowerSeries.coeff_smul, smul_eq_mul] at hc
        have hc0 : PowerSeries.coeff n (polyB_to_PS (evB R₀)) =
            algebraMap ex4BaseField ex4Field ((evB R₀).coeff n) := hpolyB_coeff (evB R₀) n
        have hc1 : PowerSeries.coeff n (PowerSeries.X ^ 3 * polyB_to_PS (evB R₁)) =
            algebraMap ex4BaseField ex4Field ((Polynomial.X ^ 3 * evB R₁).coeff n) := by
          have hmul : PowerSeries.X ^ 3 * polyB_to_PS (evB R₁) =
              polyB_to_PS (Polynomial.X ^ 3 * evB R₁) := by
            rw [map_mul, map_pow, hpolyB_X]
          rw [hmul, hpolyB_coeff]
        rw [hc0, hc1] at hc
        convert hc using 1; rw [map_mul]; ring
      have hev₀ : evB R₀ = 0 :=
        AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ (ex4BaseField_linearIndep_one_a3 (hcoeff_B n)).1
      have ha1_ne : algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0) ≠ 0 :=
        fun h0 ↦ ex4_a1_a2_algIndep.ne_zero 0 (by change ex4a1 = 0; simp [ex4a1, h0])
      have hev₁' : Polynomial.X ^ 3 * evB R₁ = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦
        (mul_eq_zero.mp (ex4BaseField_linearIndep_one_a3 (hcoeff_B n)).2).resolve_left ha1_ne
      exact ⟨hev₀, (mul_eq_zero.mp hev₁').resolve_left (pow_ne_zero 3 Polynomial.X_ne_zero)⟩
    have hR0 : R₀ = 0 := ex4_twoVar_poly_eq_zero R₀ P₀_T P₁_T hP₁_ne hev0_B.1
    have hR1 : R₁ = 0 := ex4_twoVar_poly_eq_zero R₁ P₀_T P₁_T hP₁_ne hev0_B.2
    rw [hR0, hR1, map_zero, mul_zero, add_zero, sub_zero] at hmod
    have hq₀_mem : MvPolynomial.map (algebraMap cuspCoordRing cuspLocalRing) q₀ ∈ J₀ := by
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmod
      rw [hw, map_mul]
      simp only [map_add, map_mul, map_pow, map_X]
      exact J₀.mul_mem_right _ (Ideal.subset_span rfl)
    have hq_mem : q ∈ J₀ := by
      have h1 : C (algebraMap cuspCoordRing cuspLocalRing s) * q ∈ J₀ := hsq ▸ hq₀_mem
      have h2 := J₀.mul_mem_left (C (↑(hu_s.unit⁻¹) : cuspLocalRing)) h1
      simpa only [← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul] using h2
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hq_mem
    have hmk : ex4BMk q = ex4BMk w * ex4BMk (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) := by
      change Ideal.Quotient.mk ex4RelIdeal q = _
      rw [hw, map_mul, mul_comm]; rfl
    change ex4BMk q ∈ Ideal.span {ex4BMk (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)}
    rw [hmk, Ideal.mem_span_singleton]
    exact ⟨ex4BMk w, mul_comm _ _⟩
  · change ex4BMk (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) ∈ RingHom.ker ex4V.toRingHom
    change ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
        (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2)
        (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) = 0
    exact (ex4_eval_vanishes (A' := ex4TargetRing) ha3 _).2

/-- `ℚ`-algebra homomorphism `ex4ParamRing →ₐ[ℚ] ex4Field` sending `(a₁, a₃, a)` to
`(ex4a1, ex4a3, (2 * ex4a1 * ex4a3 + ex4a1)⁻¹)` (`main.tex:304`). -/
@[expose] noncomputable def ex4ParamToField : ex4ParamRing →ₐ[ℚ] ex4Field :=
  (Ideal.Quotient.liftₐ ex4ParamIdeal
    (aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)]) fun p hp ↦ by
      change p ∈ Ideal.span {X 1 ^ 2 + X 1 + 1, 2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1} at hp
      refine Submodule.span_induction (by
        rintro q (rfl | rfl)
        · change aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)]
            (X 1 ^ 2 + X 1 + 1) = 0
          simpa using ex4a3_sq
        · have hX0 : (aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)] :
              MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex4Field) (X 0) = ex4a1 := by simp
          have hX1 : (aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)] :
              MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex4Field) (X 1) = ex4a3 := by simp
          have hX2 : (aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)] :
              MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex4Field) (X 2) =
              (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field) := by simp
          rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_one,
            hX0, hX1, hX2]
          rw [show 2 * ex4a1 * ex4a3 * (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field) +
              ex4a1 * (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field) =
              (2 * ex4a1 * ex4a3 + ex4a1) * (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field) by ring,
            ex4_isUnit_deriv.mul_val_inv, sub_self])
        (by simp) (fun _ _ _ _ ha hb ↦ by simp_all) (fun r _ _ ha ↦ by simp_all) hp :
      (MvPolynomial (Fin 3) ℚ ⧸ ex4ParamIdeal) →ₐ[ℚ] ex4Field)

/-- `ex4ParamToField` maps `X 2` (`a`) to `(2 * ex4a1 * ex4a3 + ex4a1)⁻¹`. -/
theorem ex4ParamToField_X2 :
    ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2)) =
      (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field) := by
  change (aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)] :
      MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex4Field) (X 2) = _
  simp

/-- `ex4ParamToField : ex4ParamRing →ₐ[ℚ] ex4Field` is injective (`main.tex:304`). -/
theorem ex4ParamToField_injective : Function.Injective ex4ParamToField := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro y hy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex4ParamIdeal) y
  have h3rel : 3 * X 0 * X 2 + 2 * X 1 + 1 ∈ ex4ParamIdeal := by
    rw [show (3 * X 0 * X 2 + 2 * X 1 + 1 : MvPolynomial (Fin 3) ℚ) =
        4 * X 0 * X 2 * (X 1 ^ 2 + X 1 + 1) -
          (2 * X 1 + 1) * (2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1) by ring]
    exact ex4ParamIdeal.sub_mem
      (ex4ParamIdeal.mul_mem_left _ (Ideal.subset_span (Or.inl rfl)))
      (ex4ParamIdeal.mul_mem_left _ (Ideal.subset_span (Or.inr rfl)))
  have hclear_x2 : (X 0 * X 2 + C (1 / 3 : ℚ) * (2 * X 1 + 1) : MvPolynomial (Fin 3) ℚ) ∈
      ex4ParamIdeal := by
    have hmul : (X 0 * X 2 + C (1 / 3 : ℚ) * (2 * X 1 + 1) : MvPolynomial (Fin 3) ℚ) =
        C (1 / 3 : ℚ) * (3 * X 0 * X 2 + 2 * X 1 + 1) := by
      have h13 : C (1 / 3 : ℚ) * (3 : MvPolynomial (Fin 3) ℚ) = 1 := by
        rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 3) ℚ) 3, ← map_mul,
          show (1 / 3 : ℚ) * 3 = 1 by norm_num, map_one]
      calc (X 0 * X 2 + C (1 / 3 : ℚ) * (2 * X 1 + 1) : MvPolynomial (Fin 3) ℚ)
          = 1 * (X 0 * X 2) + C (1 / 3 : ℚ) * (2 * X 1 + 1) := by rw [one_mul]
        _ = C (1 / 3 : ℚ) * (3 : MvPolynomial (Fin 3) ℚ) * (X 0 * X 2) +
            C (1 / 3 : ℚ) * (2 * X 1 + 1) := by rw [← h13]
        _ = C (1 / 3 : ℚ) * (3 * X 0 * X 2 + 2 * X 1 + 1) := by ring
    rw [hmul]; exact ex4ParamIdeal.mul_mem_left _ h3rel
  have hred3 : ∀ r : MvPolynomial (Fin 3) ℚ,
      ∃ (K : ℕ) (q : MvPolynomial (Fin 2) ℚ),
        X 0 ^ K * r - aeval ![X 0, X 1] q ∈ ex4ParamIdeal := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, by simp⟩
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨K₁, q₁, hq₁⟩ := h₁; obtain ⟨K₂, q₂, hq₂⟩ := h₂
      refine ⟨K₁ + K₂, X 0 ^ K₂ * q₁ + X 0 ^ K₁ * q₂, ?_⟩
      rw [show X 0 ^ (K₁ + K₂) * (p₁ + p₂) - aeval ![X 0, X 1] (X 0 ^ K₂ * q₁ + X 0 ^ K₁ * q₂) =
          X 0 ^ K₂ * (X 0 ^ K₁ * p₁ - aeval ![X 0, X 1] q₁) +
            X 0 ^ K₁ * (X 0 ^ K₂ * p₂ - aeval ![X 0, X 1] q₂) by
        simp [pow_add]; ring]
      exact ex4ParamIdeal.add_mem (ex4ParamIdeal.mul_mem_left _ hq₁)
        (ex4ParamIdeal.mul_mem_left _ hq₂)
    | mul_X p₁ k h₁ =>
      obtain ⟨K, q, hq⟩ := h₁; fin_cases k
      · refine ⟨K, q * X 0, ?_⟩
        change X 0 ^ K * (p₁ * X 0) - aeval ![X 0, X 1] (q * X 0) ∈ ex4ParamIdeal
        rw [show X 0 ^ K * (p₁ * X 0) - aeval ![X 0, X 1] (q * X 0) =
            X 0 * (X 0 ^ K * p₁ - aeval ![X 0, X 1] q) by simp; ring]
        exact ex4ParamIdeal.mul_mem_left _ hq
      · refine ⟨K, q * X 1, ?_⟩
        change X 0 ^ K * (p₁ * X 1) - aeval ![X 0, X 1] (q * X 1) ∈ ex4ParamIdeal
        rw [show X 0 ^ K * (p₁ * X 1) - aeval ![X 0, X 1] (q * X 1) =
            X 1 * (X 0 ^ K * p₁ - aeval ![X 0, X 1] q) by simp; ring]
        exact ex4ParamIdeal.mul_mem_left _ hq
      · refine ⟨K + 1, q * (-C (1 / 3 : ℚ) * (2 * X 1 + 1)), ?_⟩
        change X 0 ^ (K + 1) * (p₁ * X 2) -
            aeval ![X 0, X 1] (q * (-C (1 / 3 : ℚ) * (2 * X 1 + 1))) ∈ ex4ParamIdeal
        have hstep : X 0 ^ (K + 1) * (p₁ * X 2) -
            aeval ![X 0, X 1] (q * (-C (1 / 3 : ℚ) * (2 * X 1 + 1))) =
            (X 0 * X 2) * (X 0 ^ K * p₁ - aeval ![X 0, X 1] q) +
              aeval ![X 0, X 1] q * (X 0 * X 2 + C (1 / 3 : ℚ) * (2 * X 1 + 1)) := by
          simp only [map_mul, map_neg, map_add, aeval_C, aeval_X, algebraMap_eq, map_ofNat,
            map_one, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ]; ring
        rw [hstep]
        exact ex4ParamIdeal.add_mem (ex4ParamIdeal.mul_mem_left _ hq)
          (ex4ParamIdeal.mul_mem_left _ hclear_x2)
  have hred2 : ∀ q : MvPolynomial (Fin 2) ℚ, ∃ P₀ P₁ : Polynomial ℚ,
      q - (Polynomial.aeval (X 0) P₀ + X 1 * Polynomial.aeval (X 0) P₁) ∈
        Ideal.span {X 1 ^ 2 + X 1 + 1} := fun q ↦ by
    let E (a b : Polynomial ℚ) : MvPolynomial (Fin 2) ℚ :=
      Polynomial.aeval (X 0) a + X 1 * Polynomial.aeval (X 0) b
    induction q using MvPolynomial.induction_on with
    | C r => exact ⟨Polynomial.C r, 0, by simp⟩
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨a₁, b₁, h₁⟩ := h₁; obtain ⟨a₂, b₂, h₂⟩ := h₂
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [show (p₁ + p₂) - E (a₁ + a₂) (b₁ + b₂) = (p₁ - E a₁ b₁) + (p₂ - E a₂ b₂) by
        dsimp only [E]; simp only [map_add]; ring]
      exact Ideal.add_mem _ h₁ h₂
    | mul_X p₁ k h₁ =>
      obtain ⟨a, b, h₁⟩ := h₁; fin_cases k
      · refine ⟨Polynomial.X * a, Polynomial.X * b, ?_⟩
        change p₁ * X 0 - E (Polynomial.X * a) (Polynomial.X * b) ∈ _
        rw [show p₁ * X 0 - E (Polynomial.X * a) (Polynomial.X * b) = X 0 * (p₁ - E a b) by
          dsimp only [E]; simp only [map_mul, Polynomial.aeval_X]; ring]
        exact Ideal.mul_mem_left _ _ h₁
      · refine ⟨-b, a - b, ?_⟩
        change p₁ * X 1 - E (-b) (a - b) ∈ _
        rw [show p₁ * X 1 - E (-b) (a - b) =
            X 1 * (p₁ - E a b) + (X 1 ^ 2 + X 1 + 1) * Polynomial.aeval (X 0) b by
          dsimp only [E]; simp only [map_neg, map_sub]; ring]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁)
          (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  obtain ⟨K, q, hK⟩ := hred3 p
  obtain ⟨P₀, P₁, hP⟩ := hred2 q
  let rhs : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (X 0) P₀ + X 1 * Polynomial.aeval (X 0) P₁
  have hP_ideal : aeval ![X 0, X 1] (q - rhs) ∈ ex4ParamIdeal := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hP
    rw [show q - rhs = (X 1 ^ 2 + X 1 + 1) * w from hw, map_mul]
    simp only [map_add, map_pow, aeval_X, Matrix.cons_val_one, map_one]
    exact ex4ParamIdeal.mul_mem_right _ (Ideal.subset_span (Or.inl rfl))
  have hmem_tot : X 0 ^ K * p - aeval ![X 0, X 1] rhs ∈ ex4ParamIdeal := by
    convert ex4ParamIdeal.add_mem hK hP_ideal using 1
    rw [map_sub]; ring
  let mkP : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex4ParamRing := Ideal.Quotient.mkₐ ℚ ex4ParamIdeal
  let φ₀ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ex4Field :=
    ex4ParamToField.comp (mkP.comp (aeval ![X 0, X 1]))
  have hex4mk (r : MvPolynomial (Fin 3) ℚ) :
      ex4ParamToField (mkP r) =
        (aeval ![ex4a1, ex4a3, (↑(ex4_isUnit_deriv.unit⁻¹) : ex4Field)] :
          MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ex4Field) r := rfl
  have hev0 : φ₀ rhs = 0 := by
    have h0 := congrArg ex4ParamToField (Ideal.Quotient.eq_zero_iff_mem.mpr hmem_tot)
    change ex4ParamToField (mkP (X 0 ^ K * p - aeval ![X 0, X 1] rhs)) = ex4ParamToField 0 at h0
    have hp0 : ex4ParamToField (mkP p) = 0 := hy
    simp only [map_sub, map_mul, map_pow, map_zero, hp0, mul_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  have haeval_base (P : Polynomial ℚ) :
      φ₀ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) P) =
        algebraMap ex4BaseField ex4Field (Polynomial.aeval
          (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) P) := by
    let lhsAlg : Polynomial ℚ →ₐ[ℚ] ex4Field :=
      φ₀.comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ))
    let rhsAlg : Polynomial ℚ →ₐ[ℚ] ex4Field :=
      (Algebra.ofId ex4BaseField ex4Field).restrictScalars ℚ |>.comp
        (Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)))
    refine AlgHom.congr_fun (show lhsAlg = rhsAlg from Polynomial.algHom_ext ?_) P
    simp only [lhsAlg, rhsAlg, AlgHom.comp_apply, AlgHom.coe_restrictScalars', Algebra.ofId_apply,
      Polynomial.aeval_X]
    change ex4ParamToField (mkP (aeval ![X 0, X 1] (X 0))) = ex4a1
    rw [hex4mk]; simp
  have hφ₀_X1 : φ₀ (X 1) = ex4a3 := by
    change ex4ParamToField (mkP (aeval ![X 0, X 1] (X 1))) = ex4a3
    rw [hex4mk]; simp
  have hlhs : algebraMap ex4BaseField ex4Field
      (Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) P₀) +
      algebraMap ex4BaseField ex4Field
        (Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) P₁) *
        ex4a3 = 0 := by
    rw [← haeval_base P₀, ← haeval_base P₁, ← hφ₀_X1]
    simpa only [rhs, map_add, map_mul, mul_comm (φ₀ (X 1))] using hev0
  obtain ⟨hP₀_b, hP₁_b⟩ := ex4BaseField_linearIndep_one_a3 hlhs
  have hP_zero (P : Polynomial ℚ)
      (hP : Polynomial.aeval (algebraMap (MvPolynomial (Fin 2) ℚ) ex4BaseField (X 0)) P = 0) :
      P = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
    have hmv : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) P = 0 :=
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) ex4BaseField) <| by
        simpa [← IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) ex4BaseField,
          Polynomial.hom_eval₂] using hP
    have hcoeff (Q : Polynomial ℚ) : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) Q).coeff
        (Finsupp.single 0 n) = Q.coeff n := by
      induction Q using Polynomial.induction_on' with
      | add _ _ h₁ h₂ =>
        simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, algebraMap_eq, coeff_C_mul, coeff_X_pow,
          Polynomial.coeff_monomial]
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [hkn, Finsupp.ext_iff]
    rw [← hcoeff P, hmv]; simp
  have hP₀0 : P₀ = 0 := hP_zero P₀ hP₀_b
  have hP₁0 : P₁ = 0 := hP_zero P₁ hP₁_b
  dsimp only [rhs] at hmem_tot
  rw [hP₀0, hP₁0, map_zero, mul_zero, add_zero, map_zero, sub_zero] at hmem_tot
  have hx0_unit : IsUnit (Ideal.Quotient.mk ex4ParamIdeal (X 0) : ex4ParamRing) :=
    IsUnit.of_mul_eq_one (Ideal.Quotient.mk ex4ParamIdeal ((2 * X 1 + 1) * X 2)) <| by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk ex4ParamIdeal), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      rw [show (X 0 * ((2 * X 1 + 1) * X 2) - 1 : MvPolynomial (Fin 3) ℚ) =
        2 * X 0 * X 1 * X 2 + X 0 * X 2 - 1 by ring]
      exact Ideal.subset_span (Or.inr rfl)
  have hxp0 : (Ideal.Quotient.mk ex4ParamIdeal (X 0) : ex4ParamRing) ^ K *
      (Ideal.Quotient.mk ex4ParamIdeal p : ex4ParamRing) = 0 := by
    rw [← map_pow, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem_tot
  exact ((hx0_unit.pow K).mul_right_eq_zero.mp (by simpa using hxp0))

/-- Defining ideal `(Y₁² + Y₁Y₂ + Y₂², -x₂ + (Y₁ + 2Y₂)Y₄)` of `ex4B₁` (`main.tex:304`). -/
@[expose] noncomputable def ex4B₁Ideal : Ideal (MvPolynomial (Fin 4) cuspLocalRing) :=
  Ideal.span {X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2, -C cuspLocalX2 + (X 0 + 2 * X 1) * X 3}

/-- Extended `A`-algebra `B₁ = B / Ker v [Y₄] / (-x₂ + (Y₁ + 2Y₂)Y₄)` (`main.tex:304`). -/
@[expose] noncomputable def ex4B₁ : Type :=
  MvPolynomial (Fin 4) cuspLocalRing ⧸ ex4B₁Ideal

/-- Commutative ring instance on `ex4B₁`. -/
noncomputable instance instCommRingEx4B₁ : CommRing ex4B₁ :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 4) cuspLocalRing ⧸ ex4B₁Ideal))

/-- `cuspLocalRing`-algebra instance on `ex4B₁`. -/
noncomputable instance instAlgebraCuspLocalEx4B₁ : Algebra cuspLocalRing ex4B₁ :=
  inferInstanceAs (Algebra cuspLocalRing (MvPolynomial (Fin 4) cuspLocalRing ⧸ ex4B₁Ideal))

private noncomputable def ex4B₁Mk : MvPolynomial (Fin 4) cuspLocalRing →ₐ[cuspLocalRing] ex4B₁ :=
  Ideal.Quotient.mkₐ cuspLocalRing ex4B₁Ideal

/-- Canonical `A`-algebra map `ex4B →ₐ[cuspLocalRing] ex4B₁` factoring through
`ex4B ⧸ RingHom.ker ex4V.toRingHom` (`main.tex:304`). -/
@[expose] noncomputable def ex4BToB₁ : ex4B →ₐ[cuspLocalRing] ex4B₁ :=
  (Ideal.Quotient.liftₐ ex4RelIdeal
    ((Ideal.Quotient.mkₐ cuspLocalRing ex4B₁Ideal).comp (rename Fin.castSucc)) fun p hp ↦ by
      rw [ex4RelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
      change (Ideal.Quotient.mk ex4B₁Ideal (rename Fin.castSucc ((X 0 ^ 3 - X 1 ^ 3) * q)) :
        ex4B₁) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul,
        show rename Fin.castSucc (X 0 ^ 3 - X 1 ^ 3 : MvPolynomial (Fin 3) cuspLocalRing) =
            (X 0 - X 1) * (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) by simp; ring]
      exact ex4B₁Ideal.mul_mem_right _
        (ex4B₁Ideal.mul_mem_left _ (Ideal.subset_span (Or.inl rfl))) :
      (MvPolynomial (Fin 3) cuspLocalRing ⧸ ex4RelIdeal) →ₐ[cuspLocalRing] ex4B₁)

/-- Induced `A`-algebra map `(ex4B ⧸ Ker ex4V) →ₐ[cuspLocalRing] ex4B₁` (`main.tex:304`). -/
@[expose] noncomputable def ex4BModKerToB₁ :
    (ex4B ⧸ RingHom.ker ex4V.toRingHom) →ₐ[cuspLocalRing] ex4B₁ :=
  Ideal.Quotient.liftₐ (RingHom.ker ex4V.toRingHom) ex4BToB₁ fun b hb ↦ by
    have hb' : b ∈ Ideal.span {ex4BMk (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)} := ex4V_ker_eq ▸ hb
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hb'
    rw [map_mul]
    have hq0 : ex4BToB₁ (ex4BMk (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)) = 0 := by
      change ex4B₁Mk (rename Fin.castSucc (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)) = 0
      change Ideal.Quotient.mk ex4B₁Ideal _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem,
        show rename (Fin.castSucc : Fin 3 → Fin 4) (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) =
          X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 by simp]
      exact Ideal.subset_span (Or.inl rfl)
    rw [hq0, zero_mul]

/-- Extended morphism `ex4V₁ : ex4B₁ →ₐ[A] A'` sending `Y₄ ↦ a = ex4ParamToField(X 2)`
(`main.tex:304`). -/
@[expose] noncomputable def ex4V₁ : ex4B₁ →ₐ[cuspLocalRing] ex4TargetRing :=
  (Ideal.Quotient.liftₐ ex4B₁Ideal
    (aeval ![algebraMap ex4Field ex4TargetRing ex4a1 *
        algebraMap cuspLocalRing ex4TargetRing cuspLocalX2,
      algebraMap ex4Field ex4TargetRing (ex4a1 * ex4a3) *
        algebraMap cuspLocalRing ex4TargetRing cuspLocalX2,
      ex4Y3Series ex4a1 ex4a2,
      algebraMap ex4Field ex4TargetRing
        (ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2)))]) fun p hp ↦ by
      rw [ex4B₁Ideal] at hp
      refine Submodule.span_induction (by
        rintro q (rfl | rfl)
        · have ha3 : (algebraMap ex4Field ex4TargetRing ex4a3) ^ 2 +
              algebraMap ex4Field ex4TargetRing ex4a3 + 1 = 0 := by
            have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
            rwa [map_add, map_add, map_pow, map_one, map_zero] at h
          simp only [map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          linear_combination
            (algebraMap ex4Field ex4TargetRing ex4a1 *
              algebraMap cuspLocalRing ex4TargetRing cuspLocalX2) ^ 2 * ha3
        · have hderiv : (2 * ex4a1 * ex4a3 + ex4a1) *
              ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2)) = 1 := by
            rw [ex4ParamToField_X2]
            exact ex4_isUnit_deriv.mul_val_inv
          have hderiv' : algebraMap ex4Field ex4TargetRing (2 * ex4a1 * ex4a3 + ex4a1) *
              algebraMap ex4Field ex4TargetRing
                (ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2))) = 1 := by
            rw [← map_mul, hderiv, map_one]
          let v₄ : Fin 4 → ex4TargetRing := ![algebraMap ex4Field ex4TargetRing ex4a1 *
              algebraMap cuspLocalRing ex4TargetRing cuspLocalX2,
            algebraMap ex4Field ex4TargetRing (ex4a1 * ex4a3) *
              algebraMap cuspLocalRing ex4TargetRing cuspLocalX2,
            ex4Y3Series ex4a1 ex4a2,
            algebraMap ex4Field ex4TargetRing
              (ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2)))]
          have hv0 : (aeval v₄ : MvPolynomial (Fin 4) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing)
              (X 0) = algebraMap ex4Field ex4TargetRing ex4a1 *
              algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 := by simp [v₄]
          have hv1 : (aeval v₄ : MvPolynomial (Fin 4) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing)
              (X 1) = algebraMap ex4Field ex4TargetRing (ex4a1 * ex4a3) *
              algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 := by simp [v₄]
          have hv3 : (aeval v₄ : MvPolynomial (Fin 4) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing)
              (X 3) = algebraMap ex4Field ex4TargetRing
              (ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2))) := by simp [v₄]
          change (aeval v₄ : MvPolynomial (Fin 4) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing)
            (-C cuspLocalX2 + (X 0 + 2 * X 1) * X 3) = 0
          rw [map_add, map_neg, map_mul, map_add, map_mul, map_ofNat, aeval_C, hv0, hv1, hv3,
            map_mul]
          rw [map_add, map_mul, map_mul, map_ofNat] at hderiv'
          linear_combination algebraMap cuspLocalRing ex4TargetRing cuspLocalX2 * hderiv')
        (by simp) (fun _ _ _ _ ha hb ↦ by simp_all) (fun r _ _ ha ↦ by simp_all) hp :
      (MvPolynomial (Fin 4) cuspLocalRing ⧸ ex4B₁Ideal) →ₐ[cuspLocalRing] ex4TargetRing)

/-- `ex4V₁` maps `Y₄` to `ex4ParamToField (X 2) = (2a₁a₃ + a₁)⁻¹` (`main.tex:304`). -/
theorem ex4V₁_Y4 :
    ex4V₁ (Ideal.Quotient.mk ex4B₁Ideal (X 3)) =
      algebraMap ex4Field ex4TargetRing
        (ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2))) := by
  change (aeval ![algebraMap ex4Field ex4TargetRing ex4a1 *
        algebraMap cuspLocalRing ex4TargetRing cuspLocalX2,
      algebraMap ex4Field ex4TargetRing (ex4a1 * ex4a3) *
        algebraMap cuspLocalRing ex4TargetRing cuspLocalX2,
      ex4Y3Series ex4a1 ex4a2,
      algebraMap ex4Field ex4TargetRing
        (ex4ParamToField (Ideal.Quotient.mk ex4ParamIdeal (X 2)))] :
      MvPolynomial (Fin 4) cuspLocalRing →ₐ[cuspLocalRing] ex4TargetRing) (X 3) = _
  simp

/-- `ex4V₁ : ex4B₁ →ₐ[A] A'` extends `ex4V : ex4B →ₐ[A] A'` along `ex4BToB₁` (`main.tex:304`). -/
theorem ex4V₁_comp_ex4BToB₁ : ex4V₁.comp ex4BToB₁ = ex4V := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex4RelIdeal) x
  refine AlgHom.congr_fun
    (show (ex4V₁.comp ex4BToB₁).comp (Ideal.Quotient.mkₐ cuspLocalRing ex4RelIdeal) =
        ex4V.comp (Ideal.Quotient.mkₐ cuspLocalRing ex4RelIdeal) from
      MvPolynomial.algHom_ext fun k ↦ by
        fin_cases k
        · change ex4V₁ (ex4B₁Mk (rename Fin.castSucc (X 0))) =
              ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
                (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2) (X 0)
          change aeval _ (rename Fin.castSucc (X 0)) = _
          rw [rename_X, ex4Eval_X]; simp
        · change ex4V₁ (ex4B₁Mk (rename Fin.castSucc (X 1))) =
              ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
                (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2) (X 1)
          change aeval _ (rename Fin.castSucc (X 1)) = _
          rw [rename_X, ex4Eval_X]; simp [map_mul]
        · change ex4V₁ (ex4B₁Mk (rename Fin.castSucc (X 2))) =
              ex4Eval (algebraMap ex4Field ex4TargetRing ex4a1)
                (algebraMap ex4Field ex4TargetRing ex4a3) (ex4Y3Series ex4a1 ex4a2) (X 2)
          change aeval _ (rename Fin.castSucc (X 2)) = _
          rw [rename_X, ex4Eval_X]; simp) p

/-- Inside `ex4B₁`, `d = x₂² ≡ (Y₁ + 2Y₂)² Y₄²` (`main.tex:302-304`). -/
theorem ex4B₁_d_eq :
    (Ideal.Quotient.mk ex4B₁Ideal (C (cuspLocalX2 ^ 2)) : ex4B₁) =
      Ideal.Quotient.mk ex4B₁Ideal ((X 0 + 2 * X 1) ^ 2 * X 3 ^ 2) := by
  have hmem : -C cuspLocalX2 + (X 0 + 2 * X 1) * X 3 ∈ ex4B₁Ideal :=
    Ideal.subset_span (Or.inr rfl)
  have h0 : ex4B₁Mk (-C cuspLocalX2 + (X 0 + 2 * X 1) * X 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have h1 : ex4B₁Mk (C cuspLocalX2) = ex4B₁Mk ((X 0 + 2 * X 1) * X 3) := by
    change Ideal.Quotient.mk ex4B₁Ideal _ = 0 at h0
    rw [map_add, map_neg, neg_add_eq_zero] at h0
    exact h0
  change ex4B₁Mk (C (cuspLocalX2 ^ 2)) = ex4B₁Mk ((X 0 + 2 * X 1) ^ 2 * X 3 ^ 2)
  calc ex4B₁Mk (C (cuspLocalX2 ^ 2))
      = ex4B₁Mk (C cuspLocalX2 ^ 2) := by rw [map_pow]
    _ = ex4B₁Mk (C cuspLocalX2) ^ 2 := map_pow ex4B₁Mk (C cuspLocalX2) 2
    _ = ex4B₁Mk ((X 0 + 2 * X 1) * X 3) ^ 2 := congrArg (· ^ 2) h1
    _ = ex4B₁Mk (((X 0 + 2 * X 1) * X 3) ^ 2) := (map_pow ex4B₁Mk _ 2).symm
    _ = ex4B₁Mk ((X 0 + 2 * X 1) ^ 2 * X 3 ^ 2) := by rw [mul_pow]

/-- The full `ex4V : ex4B →ₐ[A] A'` factors through the standard smooth algebra `B''_{2T+1}`
(`main.tex:293`). -/
theorem ex4V_factors_smoothModel :
    let I₀ : Ideal (MvPolynomial (Fin 3) cuspLocalRing) := Ideal.span {X 0 ^ 2 + X 0 + 1}
    let t : MvPolynomial (Fin 3) cuspLocalRing ⧸ I₀ := Ideal.Quotient.mk I₀ (2 * X 0 + 1)
    ∃ (α : ex4B →ₐ[cuspLocalRing] Localization.Away t)
      (β : Localization.Away t →ₐ[cuspLocalRing] ex4TargetRing),
      Algebra.IsStandardSmooth cuspLocalRing (Localization.Away t) ∧ β.comp α = ex4V := by
  intro I₀ t
  have hu : IsUnit (2 * algebraMap ex4Field ex4TargetRing ex4a1 *
      algebraMap ex4Field ex4TargetRing ex4a3 + algebraMap ex4Field ex4TargetRing ex4a1) := by
    rw [← map_ofNat (algebraMap ex4Field ex4TargetRing) 2, ← map_mul, ← map_mul, ← map_add]
    exact (algebraMap ex4Field ex4TargetRing).isUnit_map ex4_isUnit_deriv
  have ha3 : (algebraMap ex4Field ex4TargetRing ex4a3) ^ 2 +
      algebraMap ex4Field ex4TargetRing ex4a3 + 1 = 0 := by
    have h := congrArg (algebraMap ex4Field ex4TargetRing) ex4a3_sq
    rwa [map_add, map_add, map_pow, map_one, map_zero] at h
  obtain ⟨α₀, β, hker0, hcomp⟩ := ex4_eval_factors_smoothModel (A' := ex4TargetRing) ha3 hu
    (ex4Y3Series ex4a1 ex4a2)
  refine ⟨Ideal.Quotient.liftₐ ex4RelIdeal α₀ fun p hp ↦ ?_, β,
    ex4_smoothModel_isStandardSmooth cuspLocalRing, ?_⟩
  · rw [ex4RelIdeal, Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp
    change α₀ ((X 0 ^ 3 - X 1 ^ 3) * q) = 0
    rw [map_mul, hker0, zero_mul]
  · ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex4RelIdeal) x
    exact AlgHom.congr_fun hcomp p

end Ex4AndTutorial

end Papers.arxiv_1508_05511
