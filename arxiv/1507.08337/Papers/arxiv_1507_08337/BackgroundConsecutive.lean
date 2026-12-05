module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah El Farissi, Zinelâabidine
   Latreuch, Benharrat Belaïdi, Asim Asiri, "On The Problem Of Entire Functions That Share a
   Small Function With Their Difference Operators", arXiv:1507.08337 (v1),
   https://arxiv.org/abs/1507.08337. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1507_08337.AnalyticPrelims

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift

/-!
# Background Uniqueness Theorems for Consecutive Differences (Theorems B, E, F)

Self-contained proofs under standard Lean axioms of the cited consecutive-difference uniqueness
theorems stated in Section 1 of `arXiv:1507.08337v1`:

* `Papers.arxiv_1507_08337.theorem_F` — Theorem F (`[13]`, `main.tex:210-215`): if `f`,
  `Δ_c^n f`, and `Δ_c^{n+1} f` share `0` CM, then `Δ_c^{n+1} f = C * Δ_c^n f` for some `C ≠ 0`.
* `Papers.arxiv_1507_08337.theorem_E` — Theorem E (`[13]`, `main.tex:199-206`): if `f`,
  `Δ_c^n f`, and `Δ_c^{n+1} f` share a nonzero `c`-periodic entire small function `a` CM, then
  `Δ_c^{n+1} f = Δ_c^n f`.
* `Papers.arxiv_1507_08337.theorem_B` — Theorem B (`[2]`, `main.tex:165-171`): the `n = 1`
  specialization of Theorem E.

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (Theorems B, E, F; lines 165–171, 199–215).
-/

@[expose] public section

open Filter Function Polynomial Set ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Shared Exponential-Polynomial Recurrence Engine -/

section ConsecutiveEngine

/-- Propagator `U(P, D, c, k, z) = exp(P(z) - P(z + k c)) * ∏_{j<k} (exp(D(z + j c)) + 1)`. -/
private noncomputable def propU (P D : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (P.eval z - P.eval (z + (k : ℂ) * c)) *
    ∏ j ∈ Finset.range k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)

/-- Inhomogeneous propagator
`W(P, D, c, k, z) = exp(-P(z + k c)) * ∑_{r<k} ∏_{j ∈ [r+1, k)} (exp(D(z + j c)) + 1)`. -/
private noncomputable def propW (P D : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-P.eval (z + (k : ℂ) * c)) *
    ∑ r ∈ Finset.range k, ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)

private lemma propU_zero (P D : ℂ[X]) (c z : ℂ) : propU P D c 0 z = 1 := by simp [propU]
private lemma propW_zero (P D : ℂ[X]) (c z : ℂ) : propW P D c 0 z = 0 := by simp [propW]

private lemma propU_succ (P D : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propU P D c (k + 1) z =
      Complex.exp (P.eval (z + (k : ℂ) * c) - P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) *
        (Complex.exp (D.eval (z + (k : ℂ) * c)) + 1) * propU P D c k z := by
  unfold propU
  rw [Finset.prod_range_succ]
  have hexp : Complex.exp (P.eval z - P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) =
      Complex.exp (P.eval (z + (k : ℂ) * c) - P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) *
        Complex.exp (P.eval z - P.eval (z + (k : ℂ) * c)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma propW_succ (P D : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propW P D c (k + 1) z =
      Complex.exp (P.eval (z + (k : ℂ) * c) - P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) *
        (Complex.exp (D.eval (z + (k : ℂ) * c)) + 1) * propW P D c k z +
      Complex.exp (-P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) := by
  unfold propW
  rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_add, mul_one]
  congr 1
  have hexp : Complex.exp (-P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) =
      Complex.exp (P.eval (z + (k : ℂ) * c) - P.eval (z + ((k + 1 : ℕ) : ℂ) * c)) *
        Complex.exp (-P.eval (z + (k : ℂ) * c)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsum : ∑ r ∈ Finset.range k,
        ∏ j ∈ Finset.Ico (r + 1) (k + 1), (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) =
      (Complex.exp (D.eval (z + (k : ℂ) * c)) + 1) *
        ∑ r ∈ Finset.range k,
          ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hr)), mul_comm]
  rw [hexp, hsum]; ring

private lemma differentiable_propU (P D : ℂ[X]) (c : ℂ) (k : ℕ) :
    Differentiable ℂ (propU P D c k) := by
  unfold propU
  refine (Complex.differentiable_exp.comp
    (P.differentiable.sub (P.differentiable.comp (differentiable_id.add_const _)))).mul ?_
  exact differentiable_finset_prod _ fun j _ ↦
    (Complex.differentiable_exp.comp
      (D.differentiable.comp (differentiable_id.add_const _))).add_const 1

private lemma differentiable_propW (P D : ℂ[X]) (c : ℂ) (k : ℕ) :
    Differentiable ℂ (propW P D c k) := by
  unfold propW
  refine (Complex.differentiable_exp.comp
    (P.differentiable.comp (differentiable_id.add_const _)).neg).mul ?_
  exact Differentiable.fun_sum fun r _ ↦ differentiable_finset_prod _ fun j _ ↦
    (Complex.differentiable_exp.comp
      (D.differentiable.comp (differentiable_id.add_const _))).add_const 1

/-- Expansion of `exp(-P(z)) * propU P D c k z` as a sum of `exp (poly.eval z)`. -/
private lemma exp_neg_mul_propU_eq (P D : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    Complex.exp (-P.eval z) * propU P D c k z =
      ∑ S ∈ (Finset.range k).powerset,
        Complex.exp ((-(polyShift P ((k : ℂ) * c)) +
          ∑ j ∈ S, polyShift D ((j : ℂ) * c)).eval z) := by
  unfold propU
  have h1 : Complex.exp (-P.eval z) * Complex.exp (P.eval z - P.eval (z + (k : ℂ) * c)) =
      Complex.exp (-P.eval (z + (k : ℂ) * c)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← mul_assoc, h1, Finset.prod_add (fun j : ℕ ↦ Complex.exp (D.eval (z + (j : ℂ) * c)))
    (fun _ : ℕ ↦ (1 : ℂ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [eval_add, eval_neg, eval_polyShift]
  congr 1
  change _ = (Polynomial.evalRingHom z) (∑ j ∈ S, polyShift D ((j : ℂ) * c))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ (eval_polyShift D _ z).symm

/-- Expansion of `propW P D c k z` as a double sum of `exp (poly.eval z)`. -/
private lemma propW_eq_sum (P D : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propW P D c k z =
      ∑ r ∈ Finset.range k, ∑ S ∈ (Finset.Ico (r + 1) k).powerset,
        Complex.exp ((-(polyShift P ((k : ℂ) * c)) +
          ∑ j ∈ S, polyShift D ((j : ℂ) * c)).eval z) := by
  unfold propW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.prod_add (fun j : ℕ ↦ Complex.exp (D.eval (z + (j : ℂ) * c)))
    (fun _ : ℕ ↦ (1 : ℂ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [eval_add, eval_neg, eval_polyShift]
  congr 1
  change _ = (Polynomial.evalRingHom z) (∑ j ∈ S, polyShift D ((j : ℂ) * c))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ (eval_polyShift D _ z).symm

private lemma coeff_expPoly_eq (P D : ℂ[X]) (c : ℂ) (k : ℕ) (S : Finset ℕ) {d : ℕ}
    (hPd : P.natDegree ≤ d) (hDd : D.natDegree ≤ d) :
    (-(polyShift P ((k : ℂ) * c)) + ∑ j ∈ S, polyShift D ((j : ℂ) * c)).coeff d =
      -(P.coeff d) + (S.card : ℂ) * D.coeff d := by
  rw [coeff_add, coeff_neg, coeff_polyShift_of_natDegree_le hPd]
  have hsum : (∑ j ∈ S, polyShift D ((j : ℂ) * c)).coeff d =
      ∑ j ∈ S, (polyShift D ((j : ℂ) * c)).coeff d :=
    map_sum (Polynomial.lcoeff ℂ d) _ _
  rw [hsum]
  have hconst : ∑ j ∈ S, (polyShift D ((j : ℂ) * c)).coeff d = ∑ _j ∈ S, D.coeff d :=
    Finset.sum_congr rfl fun j _ ↦ coeff_polyShift_of_natDegree_le hDd _
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private lemma nevanlinnaOrder_propU_le (P D : ℂ[X]) (c : ℂ) (k : ℕ) :
    nevanlinnaOrder (propU P D c k) ≤ ((max (P.natDegree - 1) D.natDegree : ℕ) : ℝ≥0∞) := by
  set M : ℕ := max (P.natDegree - 1) D.natDegree
  have hm_exp : Meromorphic (fun z ↦ Complex.exp (P.eval z - P.eval (z + (k : ℂ) * c))) :=
    meromorphic_of_differentiable (Complex.differentiable_exp.comp
      (P.differentiable.sub (P.differentiable.comp (differentiable_id.add_const _))))
  have hord_exp : nevanlinnaOrder (fun z ↦ Complex.exp (P.eval z - P.eval (z + (k : ℂ) * c))) ≤
      (M : ℝ≥0∞) := by
    have heq : (fun z ↦ Complex.exp (P.eval z - P.eval (z + (k : ℂ) * c))) =
        fun z ↦ Complex.exp ((-(polyShift P ((k : ℂ) * c) - P)).eval z) := by
      ext z; simp
    rw [heq, nevanlinnaOrder_cexp_polynomial_eval, natDegree_neg]
    exact Nat.cast_le.mpr ((polyShift_sub_natDegree_le P _).trans (le_max_left _ _))
  have hord_prod : ∀ s : Finset ℕ,
      Meromorphic (fun z ↦ ∏ j ∈ s, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) ∧
      nevanlinnaOrder (fun z ↦ ∏ j ∈ s, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) ≤
        (M : ℝ≥0∞) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨Meromorphic.const 1, ?_⟩
      rw [show (fun z : ℂ ↦ ∏ j ∈ (∅ : Finset ℕ),
        (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) = (Polynomial.C 1).eval by
        ext z; simp, nevanlinnaOrder_polynomial_eval]
      exact zero_le
    | insert a s ha ih =>
      have hfac_m : Meromorphic (fun z ↦ Complex.exp (D.eval (z + (a : ℂ) * c)) + 1) :=
        meromorphic_of_differentiable ((Complex.differentiable_exp.comp
          (D.differentiable.comp (differentiable_id.add_const _))).add_const 1)
      have hfac_ord : nevanlinnaOrder (fun z ↦ Complex.exp (D.eval (z + (a : ℂ) * c)) + 1) ≤
          (M : ℝ≥0∞) := by
        have he1 : nevanlinnaOrder (fun z ↦ Complex.exp (D.eval (z + (a : ℂ) * c))) ≤
            (M : ℝ≥0∞) := by
          have heq : (fun z ↦ Complex.exp (D.eval (z + (a : ℂ) * c))) =
              fun z ↦ Complex.exp ((polyShift D ((a : ℂ) * c)).eval z) := by ext z; simp
          rw [heq, nevanlinnaOrder_cexp_polynomial_eval, natDegree_polyShift]
          exact Nat.cast_le.mpr (le_max_right _ _)
        have h1_ord : nevanlinnaOrder (fun _ : ℂ ↦ (1 : ℂ)) ≤ (M : ℝ≥0∞) := by
          have : (fun _ : ℂ ↦ (1 : ℂ)) = (Polynomial.C 1).eval := funext fun _ ↦ by simp
          rw [this, nevanlinnaOrder_polynomial_eval]; exact zero_le
        exact (nevanlinnaOrder_add_le
          (meromorphic_of_differentiable (Complex.differentiable_exp.comp
            (D.differentiable.comp (differentiable_id.add_const _))))
          (Meromorphic.const 1)).trans (max_le he1 h1_ord)
      have hrew : (fun z ↦ ∏ j ∈ insert a s, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) =
          (fun z ↦ Complex.exp (D.eval (z + (a : ℂ) * c)) + 1) *
            fun z ↦ ∏ j ∈ s, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) := by
        ext z; simp [Finset.prod_insert ha]
      rw [hrew]
      exact ⟨hfac_m.mul ih.1,
        (nevanlinnaOrder_mul_le hfac_m ih.1).trans (max_le hfac_ord ih.2)⟩
  exact (nevanlinnaOrder_mul_le hm_exp (hord_prod (Finset.range k)).1).trans
    (max_le hord_exp (hord_prod (Finset.range k)).2)

/-- Core algebraic constraint from `∑_{k≤n} (-1)^{n-k} C(n,k) propU(P,D,c,k,z) = exp(P(z))`:
either `P` and `D` are both constant, or `1 ≤ P.natDegree = D.natDegree` and
`P.leadingCoeff = n * D.leadingCoeff`. -/
private lemma consecutive_A_constraints {P D : ℂ[X]} {c : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hA : ∀ z : ℂ,
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) -
        Complex.exp (P.eval z) = 0) :
    (P.natDegree = 0 ∧ D.natDegree = 0) ∨
      (1 ≤ D.natDegree ∧ P.natDegree = D.natDegree ∧
        P.leadingCoeff = (n : ℂ) * D.leadingCoeff) := by
  have hsum_ord_le : ∀ s : Finset ℕ,
      Meromorphic (fun z ↦ ∑ k ∈ s,
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) ∧
      nevanlinnaOrder (fun z ↦ ∑ k ∈ s,
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) ≤
        ((max (P.natDegree - 1) D.natDegree : ℕ) : ℝ≥0∞) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨Meromorphic.const 0, ?_⟩
      have h0 : (fun _ : ℂ ↦ (0 : ℂ)) = (Polynomial.C 0).eval := funext fun _ ↦ by simp
      simp [h0, nevanlinnaOrder_polynomial_eval]
    | insert a s ha ih =>
      have hm_a : Meromorphic (fun z ↦ ((-1 : ℂ) ^ (n - a) * (n.choose a : ℂ)) *
          propU P D c a z) :=
        (Meromorphic.const _).mul (meromorphic_of_differentiable (differentiable_propU P D c a))
      have hord_c : nevanlinnaOrder (fun _ : ℂ ↦ (-1 : ℂ) ^ (n - a) * (n.choose a : ℂ)) ≤
          ((max (P.natDegree - 1) D.natDegree : ℕ) : ℝ≥0∞) := by
        have : (fun _ : ℂ ↦ (-1 : ℂ) ^ (n - a) * (n.choose a : ℂ)) =
            (Polynomial.C ((-1 : ℂ) ^ (n - a) * (n.choose a : ℂ))).eval :=
          funext fun _ ↦ by simp
        rw [this, nevanlinnaOrder_polynomial_eval]; exact zero_le
      have hord_a := (nevanlinnaOrder_mul_le (Meromorphic.const _)
        (meromorphic_of_differentiable (differentiable_propU P D c a))).trans
        (max_le hord_c (nevanlinnaOrder_propU_le P D c a))
      have hrew : (fun z ↦ ∑ k ∈ insert a s,
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) =
          (fun z ↦ ((-1 : ℂ) ^ (n - a) * (n.choose a : ℂ)) * propU P D c a z) +
            fun z ↦ ∑ k ∈ s, ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z := by
        ext z; simp [Finset.sum_insert ha]
      rw [hrew]
      exact ⟨hm_a.add ih.1, (nevanlinnaOrder_add_le hm_a ih.1).trans (max_le hord_a ih.2)⟩
  have hle_pd : P.natDegree ≤ D.natDegree := by
    by_contra hlt
    push Not at hlt
    have hP_pos : 1 ≤ P.natDegree := by omega
    have hP_eq : (fun z ↦ Complex.exp (P.eval z)) = fun z ↦
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z := by
      ext z; exact (sub_eq_zero.mp (hA z)).symm
    have hord := (hsum_ord_le (Finset.range (n + 1))).2
    rw [← hP_eq, nevanlinnaOrder_cexp_polynomial_eval, Nat.cast_le] at hord
    omega
  by_cases hD0 : D.natDegree = 0
  · exact Or.inl ⟨by omega, hD0⟩
  · have hD_pos : 1 ≤ D.natDegree := Nat.pos_of_ne_zero hD0
    have hD_lead : D.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hD_pos)
    let pairs : Finset ((k : ℕ) × Finset ℕ) :=
      (Finset.range (n + 1)).sigma fun k ↦ (Finset.range k).powerset
    let idx : Finset (Option ((k : ℕ) × Finset ℕ)) := insert none (pairs.image some)
    let coeffA : Option ((k : ℕ) × Finset ℕ) → ℂ
      | none => -1
      | some ⟨k, _⟩ => (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)
    let polyA : Option ((k : ℕ) × Finset ℕ) → ℂ[X]
      | none => 0
      | some ⟨k, S⟩ => -(polyShift P ((k : ℂ) * c)) + ∑ j ∈ S, polyShift D ((j : ℂ) * c)
    have hsum0 : ∀ z : ℂ, (∑ i ∈ idx, coeffA i * Complex.exp ((polyA i).eval z)) = 0 := by
      intro z
      have hnone : none ∉ pairs.image some := by simp
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      simp only [coeffA, polyA, eval_zero, Complex.exp_zero, mul_one]
      rw [Finset.sum_sigma]
      have hinner : ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.range k).powerset,
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
              Complex.exp ((-(polyShift P ((k : ℂ) * c)) +
                ∑ j ∈ S, polyShift D ((j : ℂ) * c)).eval z) =
          Complex.exp (-P.eval z) *
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, ← exp_neg_mul_propU_eq]; ring
      rw [hinner, sub_eq_zero.mp (hA z), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; ring
    let topIdx : Option ((k : ℕ) × Finset ℕ) := some ⟨n, Finset.range n⟩
    have htop_mem : topIdx ∈ idx :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
          Finset.mem_powerset.mpr Subset.rfl⟩))
    have htop_ne : ∀ p ∈ pairs, p ≠ ⟨n, Finset.range n⟩ → p.2.card < n := by
      intro ⟨k, S⟩ hp hne
      obtain ⟨hk, hS⟩ := Finset.mem_sigma.mp hp
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hSsub : S ⊆ Finset.range k := Finset.mem_powerset.mp hS
      rcases eq_or_lt_of_le hkn with rfl | hklt
      · have hSssub : S ⊂ Finset.range k := lt_of_le_of_ne hSsub fun heq ↦
          hne (Sigma.ext rfl (heq_of_eq heq))
        simpa [Finset.card_range] using Finset.card_lt_card hSssub
      · exact (Finset.card_le_card hSsub).trans_lt (by simpa [Finset.card_range] using hklt)
    have htop_coeff : P.coeff D.natDegree = (n : ℂ) * D.leadingCoeff := by
      by_contra hne_lead
      have hiso : ∀ i ∈ idx, polyZeroPart (polyA i) = polyZeroPart (polyA topIdx) → i = topIdx := by
        intro i hi heq
        have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff D.natDegree) heq
        rw [coeff_polyZeroPart_of_pos _ hD_pos, coeff_polyZeroPart_of_pos _ hD_pos] at hcd
        rcases Finset.mem_insert.mp hi with rfl | himg
        · simp only [polyA, coeff_zero, topIdx] at hcd
          rw [coeff_expPoly_eq P D c n (Finset.range n) hle_pd le_rfl, Finset.card_range] at hcd
          exact absurd
            (by change P.coeff D.natDegree = (n : ℂ) * D.coeff D.natDegree; linear_combination hcd)
            hne_lead
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp himg
          by_contra hne_top
          have hcard_lt := htop_ne p hp (fun h ↦ hne_top (congrArg some h))
          rcases p with ⟨k, S⟩
          simp only [polyA, topIdx] at hcd
          rw [coeff_expPoly_eq P D c k S hle_pd le_rfl,
            coeff_expPoly_eq P D c n (Finset.range n) hle_pd le_rfl, Finset.card_range] at hcd
          have hcard_eq : (S.card : ℂ) = (n : ℂ) :=
            mul_right_cancel₀ hD_lead
              (by change _ * D.coeff D.natDegree = _ * D.coeff D.natDegree; linear_combination hcd)
          exact hcard_lt.ne (Nat.cast_injective hcard_eq)
      have h0 := sum_cexp_poly_isolated_eq_zero idx coeffA polyA hsum0 htop_mem hiso
      simp only [coeffA, topIdx, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one] at h0
      exact one_ne_zero h0
    have hP_coeff_ne : P.coeff D.natDegree ≠ 0 := by
      rw [htop_coeff]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hD_lead
    have hP_eq_D : P.natDegree = D.natDegree :=
      le_antisymm hle_pd (le_natDegree_of_ne_zero hP_coeff_ne)
    refine Or.inr ⟨hD_pos, hP_eq_D, ?_⟩
    rw [Polynomial.leadingCoeff, hP_eq_D]; exact htop_coeff

end ConsecutiveEngine

/-! ### Theorem F (`[13]`) -/

/-- **Theorem F (`[13]`, `main.tex:210-215`)**: If `f` is an entire function of finite order,
`1 ≤ n`, and `f`, `(Δ_[c])^[n] f`, `(Δ_[c])^[n + 1] f` share `0` CM, then
`(Δ_[c])^[n + 1] f = C * (Δ_[c])^[n] f` for some nonzero constant `C : ℂ`. -/
theorem theorem_F {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f) (hn : 1 ≤ n)
    (hsh_n : ShareZeroCM f ((Δ_[c])^[n] f))
    (hsh_n1 : ShareZeroCM f ((Δ_[c])^[n + 1] f)) :
    ∃ C : ℂ, C ≠ 0 ∧ (Δ_[c])^[n + 1] f = fun z ↦ C * (Δ_[c])^[n] f z := by
  by_cases hΔ : (Δ_[c])^[n] f = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [fwdDiff_iter_eq_zero_of_le hΔ (Nat.le_succ n), hΔ]; ext z; simp
  · have hc : c ≠ 0 := step_ne_zero_of_fwdDiff_iter_ne_zero hn hΔ
    have hf0 : f ≠ 0 := by
      intro h0; apply hΔ; rw [h0]
      exact fwdDiff_iter_eq_zero_of_periodic (fun _ ↦ rfl) hn
    obtain ⟨P, hP⟩ := hsh_n.exists_polynomial_cexp_mul hf (differentiable_fwdDiff_iter hf c n)
      hf0 hof (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c n)
    obtain ⟨Q, hQ⟩ := hsh_n1.exists_polynomial_cexp_mul hf
      (differentiable_fwdDiff_iter hf c (n + 1)) hf0 hof
      (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c (n + 1))
    let D : ℂ[X] := Q - P
    have hf_step : ∀ z : ℂ, f (z + c) =
        Complex.exp (P.eval z - P.eval (z + c)) * (Complex.exp (D.eval z) + 1) * f z := by
      intro z
      have hdiff : (Δ_[c])^[n + 1] f z = (Δ_[c])^[n] f (z + c) - (Δ_[c])^[n] f z := by
        rw [Function.iterate_succ_apply']; rfl
      rw [hQ z, hP (z + c), hP z] at hdiff
      have hQD : Complex.exp (Q.eval z) = Complex.exp (P.eval z) * Complex.exp (D.eval z) := by
        rw [← Complex.exp_add]; congr 1; simp [D]
      have h1 : Complex.exp (P.eval (z + c)) * f (z + c) =
          Complex.exp (P.eval z) * (Complex.exp (D.eval z) + 1) * f z := by
        rw [hQD] at hdiff; linear_combination -hdiff
      have hmul := congrArg (fun w ↦ Complex.exp (-P.eval (z + c)) * w) h1
      simp only [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
      rw [hmul]; congr 3; ring
    have hf_shift : ∀ (k : ℕ) (z : ℂ), f (z + (k : ℂ) * c) = propU P D c k z * f z := by
      intro k
      induction k with
      | zero => intro z; simp [propU_zero]
      | succ k ih =>
        intro z
        have hadd : z + ((k + 1 : ℕ) : ℂ) * c = (z + (k : ℂ) * c) + c := by push_cast; ring
        rw [hadd, hf_step (z + (k : ℂ) * c), ih z, propU_succ, hadd]; ring
    have hA_diff : Differentiable ℂ (fun z ↦
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) -
          Complex.exp (P.eval z)) :=
      (Differentiable.fun_sum fun k _ ↦
        (differentiable_propU P D c k).const_mul _).sub
        (Complex.differentiable_exp.comp P.differentiable)
    have hA : ∀ z : ℂ,
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) -
          Complex.exp (P.eval z) = 0 :=
      eq_zero_of_mul_eq_zero_entire hA_diff hf hf0 fun z ↦ by
        have h1 := hP z
        rw [fwdDiff_iter_eq_sum_complex] at h1
        have h2 : ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * f (z + (k : ℂ) * c) =
            (∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) * f z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hf_shift k z]; ring
        rw [h2] at h1
        linear_combination h1
    rcases consecutive_A_constraints hn hA with ⟨_, hD0⟩ | ⟨hD_pos, hP_eq_D, hlead_eq⟩
    · have hDC := Polynomial.eq_C_of_natDegree_eq_zero hD0
      refine ⟨Complex.exp (D.coeff 0), Complex.exp_ne_zero _, ?_⟩
      ext z
      have hDe : D.eval z = D.coeff 0 := by conv_lhs => rw [hDC]; simp
      have hQz : Q.eval z = D.coeff 0 + P.eval z := by
        have : D.eval z = Q.eval z - P.eval z := by simp [D]
        linear_combination hDe - this
      rw [hQ z, hP z, hQz, Complex.exp_add, mul_assoc]
    · exfalso
      have hD_lead : D.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hD_pos)
      have hP_pos : 1 ≤ P.natDegree := by omega
      have hP_lead : P.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP_pos)
      let pairs : Finset ((k : ℕ) × Finset ℕ) :=
        (Finset.range (n + 1)).sigma fun k ↦ (Finset.range k).powerset
      let idx : Finset (Option ((k : ℕ) × Finset ℕ)) := insert none (pairs.image some)
      let coeffA : Option ((k : ℕ) × Finset ℕ) → ℂ
        | none => -1
        | some ⟨k, _⟩ => (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)
      let polyA : Option ((k : ℕ) × Finset ℕ) → ℂ[X]
        | none => 0
        | some ⟨k, S⟩ => -(polyShift P ((k : ℂ) * c)) + ∑ j ∈ S, polyShift D ((j : ℂ) * c)
      have hsum0 : ∀ z : ℂ, (∑ i ∈ idx, coeffA i * Complex.exp ((polyA i).eval z)) = 0 := by
        intro z
        have hnone : none ∉ pairs.image some := by simp
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        simp only [coeffA, polyA, eval_zero, Complex.exp_zero, mul_one]
        rw [Finset.sum_sigma]
        have hinner : ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.range k).powerset,
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
                Complex.exp ((-(polyShift P ((k : ℂ) * c)) +
                  ∑ j ∈ S, polyShift D ((j : ℂ) * c)).eval z) =
            Complex.exp (-P.eval z) *
              ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, ← exp_neg_mul_propU_eq]; ring
        rw [hinner, sub_eq_zero.mp (hA z), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        ring
      by_cases hd2 : 2 ≤ D.natDegree
      · let zeroIdx : Option ((k : ℕ) × Finset ℕ) := some ⟨0, ∅⟩
        have hzero_mem : zeroIdx ∈ idx :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
              Finset.empty_mem_powerset _⟩))
        have hiso : ∀ i ∈ idx,
            polyZeroPart (polyA i) = polyZeroPart (polyA zeroIdx) → i = zeroIdx := by
          intro i hi heq
          have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff D.natDegree) heq
          rw [coeff_polyZeroPart_of_pos _ hD_pos, coeff_polyZeroPart_of_pos _ hD_pos] at hcd
          rcases Finset.mem_insert.mp hi with rfl | himg
          · simp only [polyA, zeroIdx, coeff_zero, Nat.cast_zero, zero_mul, polyShift_zero,
              Finset.sum_empty, add_zero, coeff_neg] at hcd
            exact absurd (by change P.coeff P.natDegree = 0; rw [hP_eq_D]; linear_combination hcd)
              hP_lead
          · obtain ⟨⟨k, S⟩, _, rfl⟩ := Finset.mem_image.mp himg
            simp only [polyA, zeroIdx, Nat.cast_zero, zero_mul, polyShift_zero, Finset.sum_empty,
              add_zero] at hcd heq
            rw [coeff_expPoly_eq P D c k S hP_eq_D.le le_rfl, coeff_neg] at hcd
            have hS0 : S = ∅ := by
              have hcard0 : (S.card : ℂ) = 0 :=
                mul_right_cancel₀ hD_lead (by
                  change _ * D.coeff D.natDegree = 0 * D.coeff D.natDegree
                  linear_combination hcd)
              exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hcard0)
            subst hS0
            simp only [Finset.sum_empty, add_zero] at heq
            have hk0 : k = 0 := by
              by_contra hkne
              have hdeg0 : (-(polyShift P ((k : ℂ) * c)) - (-P)).natDegree = 0 :=
                (polyZeroPart_eq_iff _ _).mp heq
              have hrew : -(polyShift P ((k : ℂ) * c)) - (-P) =
                  -(polyShift P ((k : ℂ) * c) - P) := by ring
              rw [hrew, natDegree_neg,
                polyShift_sub_natDegree_eq hP_pos
                  (mul_ne_zero (Nat.cast_ne_zero.mpr hkne) hc)] at hdeg0
              omega
            subst hk0; rfl
        have h0 := sum_cexp_poly_isolated_eq_zero idx coeffA polyA hsum0 hzero_mem hiso
        simp only [coeffA, zeroIdx, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one] at h0
        exact pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0) h0
      · have hD1 : D.natDegree = 1 := by omega
        have hP1 : P.natDegree = 1 := by omega
        set aD : ℂ := D.coeff 1
        set bD : ℂ := D.coeff 0
        set bP : ℂ := P.coeff 0
        have haD : aD ≠ 0 := by rwa [Polynomial.leadingCoeff, hD1] at hD_lead
        have haP : P.coeff 1 = (n : ℂ) * aD := by
          simpa [Polynomial.leadingCoeff, hP1, hD1, aD] using hlead_eq
        have hD_lin : D = C aD * X + C bD := by
          ext m
          match m with
          | 0 => simp [bD]
          | 1 => simp [aD]
          | m + 2 =>
            rw [coeff_add, coeff_C_mul_X, coeff_C]
            simp [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < m + 2)]
        have hP_lin : P = C ((n : ℂ) * aD) * X + C bP := by
          ext m
          match m with
          | 0 => simp [bP]
          | 1 => simp [haP]
          | m + 2 =>
            rw [coeff_add, coeff_C_mul_X, coeff_C]
            simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 2)]
        have hD_eval : ∀ z : ℂ, D.eval z = aD * z + bD := fun z ↦ by rw [hD_lin]; simp
        have hP_eval : ∀ z : ℂ, P.eval z = (n : ℂ) * aD * z + bP := fun z ↦ by rw [hP_lin]; simp
        let qTarget : ℂ[X] := polyZeroPart (-P)
        have hgrp := sum_cexp_poly_group_coeff_eq_zero idx coeffA polyA hsum0 qTarget
        have hfilt : idx.filter (fun i ↦ polyZeroPart (polyA i) = qTarget) =
            (Finset.range (n + 1)).image (fun k ↦ some (⟨k, ∅⟩ : (k : ℕ) × Finset ℕ)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨hi, hq⟩
            have hc1 := congrArg (fun R : ℂ[X] ↦ R.coeff 1) hq
            rw [coeff_polyZeroPart_of_pos _ (by omega : 1 ≤ 1),
              coeff_polyZeroPart_of_pos _ (by omega : 1 ≤ 1)] at hc1
            rcases Finset.mem_insert.mp hi with rfl | himg
            · simp only [polyA, coeff_zero, coeff_neg, haP] at hc1
              exact absurd (by linear_combination hc1 : (n : ℂ) * aD = 0)
                (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) haD)
            · obtain ⟨⟨k, S⟩, hp, rfl⟩ := Finset.mem_image.mp himg
              obtain ⟨hk, _⟩ := Finset.mem_sigma.mp hp
              simp only [polyA] at hc1
              rw [coeff_expPoly_eq P D c k S (by omega) (by omega), coeff_neg] at hc1
              have hS0 : S = ∅ := by
                have hcard0 : (S.card : ℂ) = 0 :=
                  mul_right_cancel₀ haD (by linear_combination hc1)
                exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hcard0)
              subst hS0
              exact ⟨k, Finset.mem_range.mp hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk, Finset.empty_mem_powerset _⟩)), ?_⟩
            simp only [polyA, Finset.sum_empty, add_zero, qTarget]
            rw [polyZeroPart_eq_iff]
            have hsub : -(polyShift P ((k : ℂ) * c)) - (-P) =
                -(polyShift P ((k : ℂ) * c) - P) := by ring
            rw [hsub, natDegree_neg]
            exact Nat.eq_zero_of_le_zero
              (by simpa [hP1] using polyShift_sub_natDegree_le P ((k : ℂ) * c))
        rw [hfilt, Finset.sum_image (by
          intro k₁ _ k₂ _ heq; exact congrArg Sigma.fst (Option.some.inj heq))] at hgrp
        have hbinom : ∑ k ∈ Finset.range (n + 1),
              coeffA (some ⟨k, ∅⟩) * Complex.exp ((polyA (some ⟨k, ∅⟩)).coeff 0) =
            Complex.exp (-bP) * (Complex.exp (-(n : ℂ) * aD * c) - 1) ^ n := by
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hc0 : (polyA (some ⟨k, ∅⟩)).coeff 0 = -bP + (k : ℂ) * (-(n : ℂ) * aD * c) := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            simp only [polyA, Finset.sum_empty, add_zero, eval_neg, eval_polyShift, zero_add,
              hP_eval]
            ring
          simp only [coeffA, hc0, Complex.exp_add, ← Complex.exp_nat_mul]
          ring
        rw [hbinom] at hgrp
        have hexp_eq1 : Complex.exp (-(n : ℂ) * aD * c) = 1 :=
          sub_eq_zero.mp (eq_zero_of_pow_eq_zero
            ((mul_eq_zero.mp hgrp).resolve_left (Complex.exp_ne_zero _)))
        let z₀ : ℂ := (Real.pi * Complex.I - bD) / aD
        refine not_entire_mul_periodic_zero_step hf (differentiable_propU P D c n) hf0
          (hf_shift n) (z₀ := z₀) fun m ↦ ?_
        unfold propU
        have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have hfac0 : Complex.exp (D.eval (z₀ - (m : ℂ) * ((n : ℂ) * c) + ((0 : ℕ) : ℂ) * c)) + 1 =
            0 := by
          rw [Nat.cast_zero, zero_mul, add_zero, hD_eval]
          have harg : aD * (z₀ - (m : ℂ) * ((n : ℂ) * c)) + bD =
              Real.pi * Complex.I + (m : ℂ) * (-(n : ℂ) * aD * c) := by
            dsimp only [z₀]; field_simp [haD]; ring
          rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, hexp_eq1, one_pow]
          ring
        rw [Finset.prod_eq_zero h0mem hfac0, mul_zero]

/-! ### Theorem E (`[13]`) and Theorem B (`[2]`) -/

/-- **Theorem E (`[13]`, `main.tex:199-206`)**: Let `f` be a nonconstant entire function of finite
order, `a ≠ 0` a `c`-periodic entire small function of `f`, and `1 ≤ n`. If `f`, `(Δ_[c])^[n] f`,
and `(Δ_[c])^[n + 1] f` share `a` CM, then `(Δ_[c])^[n + 1] f = (Δ_[c])^[n] f`. -/
theorem theorem_E {f a : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hnc : ∃ z w : ℂ, f z ≠ f w)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a) (hn : 1 ≤ n)
    (hsh_n : ShareCM f ((Δ_[c])^[n] f) a)
    (hsh_n1 : ShareCM f ((Δ_[c])^[n + 1] f) a) :
    (Δ_[c])^[n + 1] f = (Δ_[c])^[n] f := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [fwdDiff_iter_zero_step f (by omega : 1 ≤ n + 1), fwdDiff_iter_zero_step f hn]
  · have hf_tr : IsTranscendental f :=
      isTranscendental_of_shareCM_fwdDiff_iter hf hnc ha_diff ha_sm hn hsh_n
    let g : ℂ → ℂ := f - a
    have hg_diff : Differentiable ℂ g := hf.sub ha_diff
    have ha_ord := isFiniteNevanlinnaOrder_of_isSmallFunction hf hof ha_diff ha_sm
    have hg_ord := isFiniteNevanlinnaOrder_sub hf ha_diff hof ha_ord
    have hg0 : g ≠ 0 := sub_small_ne_zero hf hnc ha_diff ha_sm
    have hg_all := isTranscendental_and_isSubnormal_sub_small hf_tr hof.isSubnormal
      ha_sm.meromorphic ha_sm.isSmallError
    have hg_tr : IsTranscendental g := hg_all.2.1
    have hg_sub : IsSubnormal g := hg_all.2.2.1
    have ha_sm_g : IsSmallFunction g a := isSmallFunction_sub_right hf_tr hof ha_sm
    have hΔg_n : (Δ_[c])^[n] g = (Δ_[c])^[n] f := by
      simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_periodic ha_per hn]
    have hΔg_n1 : (Δ_[c])^[n + 1] g = (Δ_[c])^[n + 1] f := by
      simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_periodic ha_per (by omega : 1 ≤ n + 1)]
    obtain ⟨P, hP⟩ := hsh_n.exists_polynomial_cexp_mul hg_diff
      ((differentiable_fwdDiff_iter hf c n).sub ha_diff) hg0 hg_ord
      (isFiniteNevanlinnaOrder_sub (differentiable_fwdDiff_iter hf c n) ha_diff
        (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c n) ha_ord)
    obtain ⟨Q, hQ⟩ := hsh_n1.exists_polynomial_cexp_mul hg_diff
      ((differentiable_fwdDiff_iter hf c (n + 1)).sub ha_diff) hg0 hg_ord
      (isFiniteNevanlinnaOrder_sub (differentiable_fwdDiff_iter hf c (n + 1)) ha_diff
        (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c (n + 1)) ha_ord)
    by_contra hne_Δ
    have hne_exp : (fun z ↦ Complex.exp (Q.eval z)) ≠ fun z ↦ Complex.exp (P.eval z) := by
      intro heq; apply hne_Δ; ext z
      have h1 := hP z; have h2 := hQ z; have hez := congrFun heq z
      simp only [Pi.sub_apply] at h1 h2
      linear_combination h2 - h1 + g z * hez
    let φ : ℂ → ℂ := fun z ↦ Complex.exp (Q.eval z) - Complex.exp (P.eval z)
    have hφ_sm_g : IsSmallFunction g φ :=
      isSmallFunction_diff_fwdDiff_div hg_diff hg_tr hg_sub hg0
        ((Complex.differentiable_exp.comp Q.differentiable).sub
          (Complex.differentiable_exp.comp P.differentiable)) c n (n + 1) fun z ↦ by
        rw [hΔg_n, hΔg_n1]
        have h1 : (Δ_[c])^[n] f z - a z = Complex.exp (P.eval z) * g z := hP z
        have h2 : (Δ_[c])^[n + 1] f z - a z = Complex.exp (Q.eval z) * g z := hQ z
        dsimp only [φ]; linear_combination h2 - h1
    obtain ⟨hP_sm, hQ_sm⟩ := isSmallFunction_cexp_of_sub_small hg_tr hne_exp hφ_sm_g
    let D : ℂ[X] := Q - P
    have hPneg_sm : IsSmallFunction g (fun z ↦ Complex.exp (-P.eval z)) := by
      have hinv : (fun z ↦ Complex.exp (-P.eval z)) = (fun z ↦ Complex.exp (P.eval z))⁻¹ := by
        ext z; simp [Complex.exp_neg]
      rw [hinv]; exact isSmallFunction_inv hg_tr hP_sm
    have hD_sm : IsSmallFunction g (fun z ↦ Complex.exp (D.eval z)) := by
      have hmul : (fun z ↦ Complex.exp (D.eval z)) =
          (fun z ↦ Complex.exp (Q.eval z)) * fun z ↦ Complex.exp (-P.eval z) := by
        ext z; simp [D, ← Complex.exp_add, sub_eq_add_neg]
      rw [hmul]; exact hQ_sm.mul hPneg_sm
    have hPneg_shift_sm : ∀ s : ℂ, IsSmallFunction g (fun z ↦ Complex.exp (-P.eval (z + s))) :=
      fun s ↦ hPneg_sm.shift_of_differentiable hg_tr hg_sub
        (Complex.differentiable_exp.comp P.differentiable.neg) s
    have hD_shift_sm : ∀ s : ℂ, IsSmallFunction g (fun z ↦ Complex.exp (D.eval (z + s))) :=
      fun s ↦ hD_sm.shift_of_differentiable hg_tr hg_sub
        (Complex.differentiable_exp.comp D.differentiable) s
    have hprod_sm : ∀ s : Finset ℕ,
        IsSmallFunction g (fun z ↦ ∏ j ∈ s, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simpa using IsSmallFunction.const hg_tr 1
      | insert j s hj ih =>
        have hrew : (fun z ↦ ∏ i ∈ insert j s, (Complex.exp (D.eval (z + (i : ℂ) * c)) + 1)) =
            (fun z ↦ Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) *
              fun z ↦ ∏ i ∈ s, (Complex.exp (D.eval (z + (i : ℂ) * c)) + 1) := by
          ext z; simp [Finset.prod_insert hj]
        rw [hrew]
        exact ((hD_shift_sm ((j : ℂ) * c)).add hg_tr (IsSmallFunction.const hg_tr 1)).mul ih
    have hU_sm : ∀ k : ℕ, IsSmallFunction g (propU P D c k) := fun k ↦ by
      have hrew : propU P D c k =
          ((fun z ↦ Complex.exp (P.eval z)) * fun z ↦ Complex.exp (-P.eval (z + (k : ℂ) * c))) *
            fun z ↦ ∏ j ∈ Finset.range k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) := by
        ext z; simp [propU, ← Complex.exp_add, sub_eq_add_neg]
      rw [hrew]
      exact (hP_sm.mul (hPneg_shift_sm ((k : ℂ) * c))).mul (hprod_sm (Finset.range k))
    have hW_sm : ∀ k : ℕ, IsSmallFunction g (propW P D c k) := fun k ↦ by
      have hsum_sm : ∀ s : Finset ℕ,
          IsSmallFunction g (fun z ↦ ∑ r ∈ s,
            ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simpa using IsSmallFunction.const hg_tr 0
        | insert r s hr ih =>
          have hrew : (fun z ↦ ∑ i ∈ insert r s,
                ∏ j ∈ Finset.Ico (i + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) =
              (fun z ↦ ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1)) +
                fun z ↦ ∑ i ∈ s,
                  ∏ j ∈ Finset.Ico (i + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) := by
            ext z; simp [Finset.sum_insert hr]
          rw [hrew]
          exact (hprod_sm (Finset.Ico (r + 1) k)).add hg_tr ih
      have hrew : propW P D c k =
          (fun z ↦ Complex.exp (-P.eval (z + (k : ℂ) * c))) *
            fun z ↦ ∑ r ∈ Finset.range k,
              ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (D.eval (z + (j : ℂ) * c)) + 1) := rfl
      rw [hrew]
      exact (hPneg_shift_sm ((k : ℂ) * c)).mul (hsum_sm (Finset.range k))
    have hg_step : ∀ z : ℂ, g (z + c) =
        Complex.exp (P.eval z - P.eval (z + c)) * (Complex.exp (D.eval z) + 1) * g z +
          Complex.exp (-P.eval (z + c)) * a z := by
      intro z
      have hdiff : (Δ_[c])^[n + 1] f z = (Δ_[c])^[n] f (z + c) - (Δ_[c])^[n] f z := by
        rw [Function.iterate_succ_apply']; rfl
      have h1 : (Δ_[c])^[n] f z - a z = Complex.exp (P.eval z) * g z := hP z
      have h1c : (Δ_[c])^[n] f (z + c) - a (z + c) =
          Complex.exp (P.eval (z + c)) * g (z + c) := hP (z + c)
      have h2 : (Δ_[c])^[n + 1] f z - a z = Complex.exp (Q.eval z) * g z := hQ z
      rw [ha_per z] at h1c
      have hQD : Complex.exp (Q.eval z) = Complex.exp (P.eval z) * Complex.exp (D.eval z) := by
        rw [← Complex.exp_add]; congr 1; simp [D]
      have hlin : Complex.exp (P.eval (z + c)) * g (z + c) =
          Complex.exp (P.eval z) * (Complex.exp (D.eval z) + 1) * g z + a z := by
        rw [hQD] at h2; linear_combination -h1c + h1 + h2 - hdiff
      have hmul := congrArg (fun w ↦ Complex.exp (-P.eval (z + c)) * w) hlin
      simp only [mul_add] at hmul
      have hl : Complex.exp (-P.eval (z + c)) * (Complex.exp (P.eval (z + c)) * g (z + c)) =
          g (z + c) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      have hr : Complex.exp (-P.eval (z + c)) *
            (Complex.exp (P.eval z) * (Complex.exp (D.eval z) + 1) * g z) =
          Complex.exp (P.eval z - P.eval (z + c)) * (Complex.exp (D.eval z) + 1) * g z := by
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
        congr 3; ring
      rw [hl] at hmul
      rw [hmul, ← hr]
      ring
    have hg_shift : ∀ (k : ℕ) (z : ℂ),
        g (z + (k : ℂ) * c) = propU P D c k z * g z + propW P D c k z * a z := by
      intro k
      induction k with
      | zero => intro z; simp [propU_zero, propW_zero]
      | succ k ih =>
        intro z
        have hadd : z + ((k + 1 : ℕ) : ℂ) * c = (z + (k : ℂ) * c) + c := by push_cast; ring
        have ha_k : a (z + (k : ℂ) * c) = a z := by
          clear ih hadd
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [show z + ((k + 1 : ℕ) : ℂ) * c = (z + (k : ℂ) * c) + c by push_cast; ring,
              ha_per, ihk]
        rw [hadd, hg_step (z + (k : ℂ) * c), ih z, ha_k, propU_succ, propW_succ, hadd]; ring
    let An : ℂ → ℂ := fun z ↦
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) - Complex.exp (P.eval z)
    let Cn : ℂ → ℂ := fun z ↦
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k z) - 1
    have hAn_diff : Differentiable ℂ An :=
      (Differentiable.fun_sum fun k _ ↦ (differentiable_propU P D c k).const_mul _).sub
        (Complex.differentiable_exp.comp P.differentiable)
    have hCn_diff : Differentiable ℂ Cn :=
      (Differentiable.fun_sum fun k _ ↦ (differentiable_propW P D c k).const_mul _).sub_const 1
    have hAn_sm : IsSmallFunction g An := by
      have hsum_sm : ∀ s : Finset ℕ, IsSmallFunction g (fun z ↦ ∑ k ∈ s,
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simpa using IsSmallFunction.const hg_tr 0
        | insert k s hk ih =>
          have hrew : (fun z ↦ ∑ i ∈ insert k s,
                ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propU P D c i z) =
              (fun z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) +
                fun z ↦ ∑ i ∈ s, ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propU P D c i z := by
            ext z; simp [Finset.sum_insert hk]
          rw [hrew]; exact ((IsSmallFunction.const hg_tr _).mul (hU_sm k)).add hg_tr ih
      exact (hsum_sm (Finset.range (n + 1))).sub hg_tr hP_sm
    have hCn_sm : IsSmallFunction g Cn := by
      have hsum_sm : ∀ s : Finset ℕ, IsSmallFunction g (fun z ↦ ∑ k ∈ s,
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k z) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simpa using IsSmallFunction.const hg_tr 0
        | insert k s hk ih =>
          have hrew : (fun z ↦ ∑ i ∈ insert k s,
                ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propW P D c i z) =
              (fun z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k z) +
                fun z ↦ ∑ i ∈ s, ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propW P D c i z := by
            ext z; simp [Finset.sum_insert hk]
          rw [hrew]; exact ((IsSmallFunction.const hg_tr _).mul (hW_sm k)).add hg_tr ih
      exact (hsum_sm (Finset.range (n + 1))).sub hg_tr (IsSmallFunction.const hg_tr 1)
    have hlin_eq : ∀ z : ℂ, An z * g z + (Cn z * a z) = 0 := fun z ↦ by
      have h1 : (Δ_[c])^[n] g z = Complex.exp (P.eval z) * g z + a z := by
        rw [hΔg_n]
        have := hP z; simp only [Pi.sub_apply] at this; linear_combination this
      rw [fwdDiff_iter_eq_sum_complex] at h1
      have h2 : ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * g (z + (k : ℂ) * c) =
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propU P D c k z) * g z +
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k z) * a z := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hg_shift k z]; ring
      rw [h2] at h1; dsimp only [An, Cn]; linear_combination h1
    obtain ⟨hAn0, hCna0⟩ := eq_zero_of_small_mul_add_small_eq_zero hg_tr hAn_diff hAn_sm
      (hCn_sm.mul ha_sm_g) hlin_eq
    have hA : ∀ z : ℂ, An z = 0 := fun z ↦ congrFun hAn0 z
    have hC : ∀ z : ℂ, Cn z = 0 :=
      eq_zero_of_mul_eq_zero_entire hCn_diff ha_diff ha0 fun z ↦ congrFun hCna0 z
    rcases consecutive_A_constraints hn hA with ⟨hP0, hD0⟩ | ⟨hD_pos, hP_eq_D, hlead_eq⟩
    · have hPC := Polynomial.eq_C_of_natDegree_eq_zero hP0
      have hDC := Polynomial.eq_C_of_natDegree_eq_zero hD0
      set c₁ : ℂ := Complex.exp (P.coeff 0)
      set C : ℂ := Complex.exp (D.coeff 0)
      have hPe : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by conv_lhs => rw [hPC]; simp
      have hDe : ∀ z : ℂ, D.eval z = D.coeff 0 := fun z ↦ by conv_lhs => rw [hDC]; simp
      have hUk : ∀ k : ℕ, propU P D c k 0 = (C + 1) ^ k := fun k ↦ by
        simp [propU, hPe, hDe, C]
      have hWk : ∀ k : ℕ, C * c₁ * propW P D c k 0 = (C + 1) ^ k - 1 := fun k ↦ by
        induction k with
        | zero => simp [propW_zero]
        | succ k ih =>
          rw [propW_succ]
          simp only [hPe, hDe, sub_self, Complex.exp_zero, one_mul]
          have hcinv : c₁ * Complex.exp (-P.coeff 0) = 1 := by
            dsimp only [c₁]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          calc C * c₁ * ((C + 1) * propW P D c k 0 + Complex.exp (-P.coeff 0))
              = (C + 1) * (C * c₁ * propW P D c k 0) + C * (c₁ * Complex.exp (-P.coeff 0)) := by
                ring
            _ = (C + 1) * ((C + 1) ^ k - 1) + C * 1 := by rw [ih, hcinv]
            _ = (C + 1) ^ (k + 1) - 1 := by rw [pow_succ']; ring
      have hc1_eq : c₁ = C ^ n := by
        have hA0 := hA 0; dsimp only [An] at hA0; simp only [hUk, hPe] at hA0
        have hbin : ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (C + 1) ^ k = C ^ n := by
          have := add_pow (C + 1) (-1 : ℂ) n
          rw [show (C + 1 : ℂ) + (-1 : ℂ) = C by ring] at this
          rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hbin] at hA0; exact (sub_eq_zero.mp hA0).symm
      have hC_eq1 : C = 1 := by
        have hC0 := congrArg (fun w ↦ C * c₁ * w) (hC 0)
        dsimp only [Cn] at hC0; rw [mul_zero, mul_sub, mul_one, Finset.mul_sum] at hC0
        have hsum_w : ∑ k ∈ Finset.range (n + 1),
              C * c₁ * (((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k 0) = C ^ n := by
          have h1 : ∑ k ∈ Finset.range (n + 1),
                C * c₁ * (((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k 0) =
              ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (C + 1) ^ k -
              ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (1 : ℂ) ^ k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by
              linear_combination ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * hWk k
          have hbin1 : ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (C + 1) ^ k = C ^ n := by
            have := add_pow (C + 1) (-1 : ℂ) n
            rw [show (C + 1 : ℂ) + (-1 : ℂ) = C by ring] at this
            rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hbin0 : ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (1 : ℂ) ^ k = 0 := by
            have := add_pow (1 : ℂ) (-1 : ℂ) n
            rw [add_neg_cancel, zero_pow (by omega : n ≠ 0)] at this
            rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h1, hbin1, hbin0, sub_zero]
        rw [hsum_w, hc1_eq] at hC0
        have hfac : C ^ n * (1 - C) = 0 := by linear_combination hC0
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (pow_ne_zero n (Complex.exp_ne_zero _)))).symm
      apply hne_exp; ext z
      have hQz : Q.eval z = P.eval z + D.coeff 0 := by
        have : D.eval z = Q.eval z - P.eval z := by simp [D]
        linear_combination hDe z - this
      rw [hQz, Complex.exp_add, show Complex.exp (D.coeff 0) = 1 from hC_eq1, mul_one]
    · have hD_lead : D.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hD_pos)
      let triples : Finset ((k : ℕ) × (r : ℕ) × Finset ℕ) :=
        (Finset.range (n + 1)).sigma fun k ↦
          (Finset.range k).sigma fun r ↦ (Finset.Ico (r + 1) k).powerset
      let idxC : Finset (Option ((k : ℕ) × (r : ℕ) × Finset ℕ)) :=
        insert none (triples.image some)
      let coeffC : Option ((k : ℕ) × (r : ℕ) × Finset ℕ) → ℂ
        | none => -1
        | some ⟨k, _, _⟩ => (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)
      let polyC : Option ((k : ℕ) × (r : ℕ) × Finset ℕ) → ℂ[X]
        | none => 0
        | some ⟨k, _, S⟩ => -(polyShift P ((k : ℂ) * c)) + ∑ j ∈ S, polyShift D ((j : ℂ) * c)
      have hsumC : ∀ z : ℂ, (∑ i ∈ idxC, coeffC i * Complex.exp ((polyC i).eval z)) = 0 := by
        intro z
        have hnone : none ∉ triples.image some := by simp
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        simp only [coeffC, polyC, eval_zero, Complex.exp_zero, mul_one]
        rw [Finset.sum_sigma]
        have hinner : ∑ k ∈ Finset.range (n + 1),
              ∑ x ∈ (Finset.range k).sigma (fun r ↦ (Finset.Ico (r + 1) k).powerset),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
                  Complex.exp ((-(polyShift P ((k : ℂ) * c)) +
                    ∑ j ∈ x.2, polyShift D ((j : ℂ) * c)).eval z) =
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propW P D c k z := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_sigma, propW_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hinner]
        have hCz := hC z; dsimp only [Cn] at hCz; linear_combination hCz
      have hiso : ∀ i ∈ idxC, polyZeroPart (polyC i) = polyZeroPart (polyC none) → i = none := by
        intro i hi heq
        rcases Finset.mem_insert.mp hi with rfl | himg
        · rfl
        · exfalso
          obtain ⟨⟨k, r, S⟩, ht, rfl⟩ := Finset.mem_image.mp himg
          obtain ⟨hk, hrt⟩ := Finset.mem_sigma.mp ht
          obtain ⟨hr, hS⟩ := Finset.mem_sigma.mp hrt
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hrk : r < k := Finset.mem_range.mp hr
          have hcard_lt : S.card < n := by
            have h1 := Finset.card_le_card (Finset.mem_powerset.mp hS)
            dsimp only at h1
            rw [Nat.card_Ico] at h1; omega
          have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff D.natDegree) heq
          rw [coeff_polyZeroPart_of_pos _ hD_pos, coeff_polyZeroPart_of_pos _ hD_pos] at hcd
          simp only [polyC, coeff_zero] at hcd
          rw [coeff_expPoly_eq P D c k S hP_eq_D.le le_rfl] at hcd
          have hPc : P.coeff D.natDegree = (n : ℂ) * D.coeff D.natDegree := by
            conv_lhs => rw [← hP_eq_D]
            exact hlead_eq
          rw [hPc] at hcd
          have hcard_eq : (S.card : ℂ) = (n : ℂ) :=
            mul_right_cancel₀ hD_lead
              (by change _ * D.coeff D.natDegree = _ * D.coeff D.natDegree; linear_combination hcd)
          exact hcard_lt.ne (Nat.cast_injective hcard_eq)
      have h0 := sum_cexp_poly_isolated_eq_zero idxC coeffC polyC hsumC
        (Finset.mem_insert_self none _) hiso
      simp only [coeffC] at h0
      exact (neg_ne_zero.mpr one_ne_zero) h0

/-- **Theorem B (`[2]`, `main.tex:165-171`)**: Let `f` be a nonconstant entire function of finite
order and `a ≠ 0` a `c`-periodic entire small function of `f`. If `f`, `Δ_[c] f`, and
`(Δ_[c])^[2] f` share `a` CM, then `(Δ_[c])^[2] f = Δ_[c] f`. -/
theorem theorem_B {f a : ℂ → ℂ} {c : ℂ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hnc : ∃ z w : ℂ, f z ≠ f w)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a)
    (hsh₁ : ShareCM f (Δ_[c] f) a)
    (hsh₂ : ShareCM f ((Δ_[c])^[2] f) a) :
    (Δ_[c])^[2] f = Δ_[c] f := by
  simpa using theorem_E hf hof hnc ha_diff ha0 ha_per ha_sm (n := 1) le_rfl
    (by simpa using hsh₁) hsh₂

end Papers.arxiv_1507_08337
