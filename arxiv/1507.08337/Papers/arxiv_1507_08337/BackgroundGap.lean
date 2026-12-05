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
# Background Uniqueness Theorems for Gap Differences (Theorems C and D)

Self-contained proofs under standard Lean axioms of the cited gap-difference uniqueness theorems
stated in Section 1 of `arXiv:1507.08337v1`:

* `Papers.arxiv_1507_08337.theorem_D` — Theorem D (`[3]`, `main.tex:185-190`): if `f`,
  `Δ_c f`, and `Δ_c^n f` (`n ≥ 2`) share `0` CM, then `Δ_c^n f = C * Δ_c f` for some `C ≠ 0`.
* `Papers.arxiv_1507_08337.theorem_C` — Theorem C (`[3]`, `main.tex:175-181`): if `f`,
  `Δ_c f`, and `Δ_c^n f` (`n ≥ 2`) share a nonzero `c`-periodic entire small function `a` CM, then
  `Δ_c f = Δ_c^n f`.

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (Theorems C and D; lines 175–190).
-/

@[expose] public section

open Filter Function Polynomial Set ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Propagators for `f(z + c) = (exp(P(z)) + 1) f(z) + a(z)` -/

section GapEngine

private noncomputable def propV (P : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1)

private noncomputable def propY (P : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range k, ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1)

private lemma propV_zero (P : ℂ[X]) (c z : ℂ) : propV P c 0 z = 1 := by simp [propV]
private lemma propY_zero (P : ℂ[X]) (c z : ℂ) : propY P c 0 z = 0 := by simp [propY]

private lemma propV_succ (P : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propV P c (k + 1) z = (Complex.exp (P.eval (z + (k : ℂ) * c)) + 1) * propV P c k z := by
  unfold propV; rw [Finset.prod_range_succ, mul_comm]

private lemma propY_succ (P : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propY P c (k + 1) z = (Complex.exp (P.eval (z + (k : ℂ) * c)) + 1) * propY P c k z + 1 := by
  unfold propY
  rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hr)), mul_comm]

private lemma differentiable_propV (P : ℂ[X]) (c : ℂ) (k : ℕ) : Differentiable ℂ (propV P c k) :=
  differentiable_finset_prod _ fun _ _ ↦
    (Complex.differentiable_exp.comp
      (P.differentiable.comp (differentiable_id.add_const _))).add_const 1

private lemma differentiable_propY (P : ℂ[X]) (c : ℂ) (k : ℕ) : Differentiable ℂ (propY P c k) :=
  Differentiable.fun_sum fun _ _ ↦ differentiable_finset_prod _ fun _ _ ↦
    (Complex.differentiable_exp.comp
      (P.differentiable.comp (differentiable_id.add_const _))).add_const 1

private lemma propV_eq_sum (P : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propV P c k z =
      ∑ S ∈ (Finset.range k).powerset,
        Complex.exp ((∑ j ∈ S, polyShift P ((j : ℂ) * c)).eval z) := by
  unfold propV
  rw [Finset.prod_add (fun j : ℕ ↦ Complex.exp (P.eval (z + (j : ℂ) * c)))
    (fun _ : ℕ ↦ (1 : ℂ))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, ← Complex.exp_sum]
  congr 1
  change _ = (Polynomial.evalRingHom z) (∑ j ∈ S, polyShift P ((j : ℂ) * c))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ (eval_polyShift P _ z).symm

private lemma propY_eq_sum (P : ℂ[X]) (c : ℂ) (k : ℕ) (z : ℂ) :
    propY P c k z =
      ∑ r ∈ Finset.range k, ∑ S ∈ (Finset.Ico (r + 1) k).powerset,
        Complex.exp ((∑ j ∈ S, polyShift P ((j : ℂ) * c)).eval z) := by
  unfold propY
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.prod_add (fun j : ℕ ↦ Complex.exp (P.eval (z + (j : ℂ) * c)))
    (fun _ : ℕ ↦ (1 : ℂ))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, ← Complex.exp_sum]
  congr 1
  change _ = (Polynomial.evalRingHom z) (∑ j ∈ S, polyShift P ((j : ℂ) * c))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ (eval_polyShift P _ z).symm

private lemma coeff_sum_polyShift (P : ℂ[X]) (c : ℂ) (S : Finset ℕ) {d : ℕ}
    (hPd : P.natDegree ≤ d) :
    (∑ j ∈ S, polyShift P ((j : ℂ) * c)).coeff d = (S.card : ℂ) * P.coeff d := by
  have hsum : (∑ j ∈ S, polyShift P ((j : ℂ) * c)).coeff d =
      ∑ j ∈ S, (polyShift P ((j : ℂ) * c)).coeff d :=
    map_sum (Polynomial.lcoeff ℂ d) _ _
  rw [hsum]
  have hconst : ∑ j ∈ S, (polyShift P ((j : ℂ) * c)).coeff d = ∑ _j ∈ S, P.coeff d :=
    Finset.sum_congr rfl fun j _ ↦ coeff_polyShift_of_natDegree_le hPd _
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

end GapEngine

/-! ### Theorem D (`[3]`) -/

/-- **Theorem D (`[3]`, `main.tex:185-190`)**: If `f` is an entire function of finite order,
`2 ≤ n`, and `f`, `Δ_[c] f`, `(Δ_[c])^[n] f` share `0` CM, then `(Δ_[c])^[n] f = C * Δ_[c] f`
for some nonzero constant `C : ℂ`. -/
theorem theorem_D {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f) (hn : 2 ≤ n)
    (hsh₁ : ShareZeroCM f (Δ_[c] f))
    (hsh_n : ShareZeroCM f ((Δ_[c])^[n] f)) :
    ∃ C : ℂ, C ≠ 0 ∧ (Δ_[c])^[n] f = fun z ↦ C * Δ_[c] f z := by
  by_cases hΔ : Δ_[c] f = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    have h1 : (Δ_[c])^[1] f = 0 := by simpa using hΔ
    rw [fwdDiff_iter_eq_zero_of_le h1 (by omega : 1 ≤ n), hΔ]; ext z; simp
  · have hc : c ≠ 0 := step_ne_zero_of_fwdDiff_iter_ne_zero (n := 1) le_rfl (by simpa using hΔ)
    have hf0 : f ≠ 0 := by
      intro h0; apply hΔ; rw [h0]; exact fwdDiff_eq_zero_of_periodic (fun _ ↦ rfl)
    obtain ⟨P, hP⟩ := hsh₁.exists_polynomial_cexp_mul hf (differentiable_fwdDiff hf c) hf0 hof
      (by simpa using isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c 1)
    obtain ⟨Q, hQ⟩ := hsh_n.exists_polynomial_cexp_mul hf (differentiable_fwdDiff_iter hf c n)
      hf0 hof (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c n)
    have hf_step : ∀ z : ℂ, f (z + c) = (Complex.exp (P.eval z) + 1) * f z := fun z ↦ by
      have h1 : f (z + c) - f z = Complex.exp (P.eval z) * f z := hP z
      linear_combination h1
    have hf_shift : ∀ (k : ℕ) (z : ℂ), f (z + (k : ℂ) * c) = propV P c k z * f z := by
      intro k
      induction k with
      | zero => intro z; simp [propV_zero]
      | succ k ih =>
        intro z
        have hadd : z + ((k + 1 : ℕ) : ℂ) * c = (z + (k : ℂ) * c) + c := by push_cast; ring
        rw [hadd, hf_step (z + (k : ℂ) * c), ih z, propV_succ, mul_assoc]
    have hA_diff : Differentiable ℂ (fun z ↦
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) - Complex.exp (Q.eval z)) :=
      (Differentiable.fun_sum fun k _ ↦ (differentiable_propV P c k).const_mul _).sub
        (Complex.differentiable_exp.comp Q.differentiable)
    have hA : ∀ z : ℂ,
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) -
          Complex.exp (Q.eval z) = 0 :=
      eq_zero_of_mul_eq_zero_entire hA_diff hf hf0 fun z ↦ by
        have h1 := hQ z
        rw [fwdDiff_iter_eq_sum_complex] at h1
        have h2 : ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * f (z + (k : ℂ) * c) =
            (∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) * f z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hf_shift k z]; ring
        rw [h2] at h1; linear_combination h1
    have hP0 : P.natDegree = 0 := by
      by_contra hP_ne0
      have hP_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_ne0
      have hP_lead : P.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP_pos)
      let pairs : Finset ((k : ℕ) × Finset ℕ) :=
        (Finset.range (n + 1)).sigma fun k ↦ (Finset.range k).powerset
      let idx : Finset (Option ((k : ℕ) × Finset ℕ)) := insert none (pairs.image some)
      let coeffA : Option ((k : ℕ) × Finset ℕ) → ℂ
        | none => -1
        | some ⟨k, _⟩ => (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)
      let polyA : Option ((k : ℕ) × Finset ℕ) → ℂ[X]
        | none => Q
        | some ⟨_, S⟩ => ∑ j ∈ S, polyShift P ((j : ℂ) * c)
      have hsum0 : ∀ z : ℂ, (∑ i ∈ idx, coeffA i * Complex.exp ((polyA i).eval z)) = 0 := by
        intro z
        have hnone : none ∉ pairs.image some := by simp
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        simp only [coeffA, polyA]; rw [Finset.sum_sigma]
        have hinner : ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.range k).powerset,
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
                Complex.exp ((∑ j ∈ S, polyShift P ((j : ℂ) * c)).eval z) =
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, ← propV_eq_sum]
        rw [hinner]; linear_combination hA z
      have hQP_le : Q.natDegree ≤ P.natDegree := by
        by_contra hgt; push Not at hgt
        have hQ_pos : 1 ≤ Q.natDegree := by omega
        have hQ_lead : Q.leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hQ_pos)
        have hiso : ∀ i ∈ idx, polyZeroPart (polyA i) = polyZeroPart (polyA none) → i = none := by
          intro i hi heq
          rcases Finset.mem_insert.mp hi with rfl | himg
          · rfl
          · exfalso
            obtain ⟨⟨_, S⟩, _, rfl⟩ := Finset.mem_image.mp himg
            have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff Q.natDegree) heq
            rw [coeff_polyZeroPart_of_pos _ hQ_pos, coeff_polyZeroPart_of_pos _ hQ_pos] at hcd
            simp only [polyA] at hcd
            rw [coeff_sum_polyShift P c S hgt.le, coeff_eq_zero_of_natDegree_lt hgt,
              mul_zero] at hcd
            exact hQ_lead hcd.symm
        have h0 := sum_cexp_poly_isolated_eq_zero idx coeffA polyA hsum0
          (Finset.mem_insert_self none _) hiso
        simp only [coeffA] at h0; exact (neg_ne_zero.mpr one_ne_zero) h0
      have hQ_coeff : Q.coeff P.natDegree = (n : ℂ) * P.leadingCoeff := by
        by_contra hne_lead
        let topIdx : Option ((k : ℕ) × Finset ℕ) := some ⟨n, Finset.range n⟩
        have htop_mem : topIdx ∈ idx :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
            (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
              Finset.mem_powerset.mpr Subset.rfl⟩))
        have hiso : ∀ i ∈ idx,
            polyZeroPart (polyA i) = polyZeroPart (polyA topIdx) → i = topIdx := by
          intro i hi heq
          have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff P.natDegree) heq
          rw [coeff_polyZeroPart_of_pos _ hP_pos, coeff_polyZeroPart_of_pos _ hP_pos] at hcd
          rcases Finset.mem_insert.mp hi with rfl | himg
          · simp only [polyA, topIdx] at hcd
            rw [coeff_sum_polyShift P c (Finset.range n) le_rfl, Finset.card_range] at hcd
            exact absurd hcd hne_lead
          · obtain ⟨⟨k, S⟩, hp, rfl⟩ := Finset.mem_image.mp himg
            by_contra hne_top
            obtain ⟨hk, hS⟩ := Finset.mem_sigma.mp hp
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hSsub : S ⊆ Finset.range k := Finset.mem_powerset.mp hS
            have hcard_lt : S.card < n := by
              rcases eq_or_lt_of_le hkn with rfl | hklt
              · have hSssub : S ⊂ Finset.range k := lt_of_le_of_ne hSsub fun h ↦
                  hne_top (by subst h; rfl)
                simpa [Finset.card_range] using Finset.card_lt_card hSssub
              · exact (Finset.card_le_card hSsub).trans_lt (by simpa [Finset.card_range] using hklt)
            simp only [polyA, topIdx] at hcd
            rw [coeff_sum_polyShift P c S le_rfl,
              coeff_sum_polyShift P c (Finset.range n) le_rfl, Finset.card_range] at hcd
            have hcard_eq : (S.card : ℂ) = (n : ℂ) :=
              mul_right_cancel₀ hP_lead (by change _ * P.coeff P.natDegree = _; exact hcd)
            exact hcard_lt.ne (Nat.cast_injective hcard_eq)
        have h0 := sum_cexp_poly_isolated_eq_zero idx coeffA polyA hsum0 htop_mem hiso
        simp only [coeffA, topIdx, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
          mul_one] at h0
        exact one_ne_zero h0
      have hgrp := sum_cexp_poly_group_coeff_eq_zero idx coeffA polyA hsum0 (polyZeroPart P)
      by_cases hp2 : 2 ≤ P.natDegree
      · have hfilt : idx.filter (fun i ↦ polyZeroPart (polyA i) = polyZeroPart P) =
            (Finset.Icc 1 n).image (fun k ↦ some (⟨k, {0}⟩ : (k : ℕ) × Finset ℕ)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
          constructor
          · rintro ⟨hi, heq⟩
            have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff P.natDegree) heq
            rw [coeff_polyZeroPart_of_pos _ hP_pos, coeff_polyZeroPart_of_pos _ hP_pos] at hcd
            rcases Finset.mem_insert.mp hi with rfl | himg
            · simp only [polyA] at hcd
              rw [hQ_coeff] at hcd
              have hn1 : (n : ℂ) = (1 : ℕ) := by
                have h1 : (n : ℂ) * P.leadingCoeff = 1 * P.leadingCoeff := by
                  rw [one_mul]; exact hcd
                simpa using mul_right_cancel₀ hP_lead h1
              have : n = 1 := Nat.cast_injective hn1
              omega
            · obtain ⟨⟨k, S⟩, hp, rfl⟩ := Finset.mem_image.mp himg
              obtain ⟨hk, hS⟩ := Finset.mem_sigma.mp hp
              simp only [polyA] at hcd heq
              rw [coeff_sum_polyShift P c S le_rfl] at hcd
              have hcard1 : S.card = 1 := Nat.cast_injective (by
                have h1 : (S.card : ℂ) * P.leadingCoeff = 1 * P.leadingCoeff := by
                  rw [one_mul]; exact hcd
                simpa using mul_right_cancel₀ hP_lead h1 : (S.card : ℂ) = (1 : ℕ))
              obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
              simp only [Finset.sum_singleton] at heq
              have hj0 : j = 0 := by
                by_contra hjne
                have hdeg0 : (polyShift P ((j : ℂ) * c) - P).natDegree = 0 :=
                  (polyZeroPart_eq_iff _ _).mp heq
                rw [polyShift_sub_natDegree_eq hP_pos
                  (mul_ne_zero (Nat.cast_ne_zero.mpr hjne) hc)] at hdeg0
                omega
              subst hj0
              have h0k : 0 < k := Finset.mem_range.mp ((Finset.mem_powerset.mp hS) (by simp))
              exact ⟨k, ⟨h0k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩
          · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn),
                Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
                  (Finset.mem_range.mpr hk1))⟩)), ?_⟩
            simp [polyA]
        rw [hfilt, Finset.sum_image (by
          intro k₁ _ k₂ _ heq; exact congrArg Sigma.fst (Option.some.inj heq))] at hgrp
        have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
              coeffA (some ⟨k, {0}⟩) * Complex.exp ((polyA (some ⟨k, {0}⟩)).coeff 0) =
            -((-1 : ℂ) ^ n) * Complex.exp (P.coeff 0) := by
          have hpull : ∑ k ∈ Finset.Icc 1 n,
                coeffA (some ⟨k, {0}⟩) * Complex.exp ((polyA (some ⟨k, {0}⟩)).coeff 0) =
              (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
                Complex.exp (P.coeff 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by simp [coeffA, polyA]
          rw [hpull]
          have hbin0 : ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) = 0 := by
            have := add_pow (1 : ℂ) (-1 : ℂ) n
            rw [add_neg_cancel, zero_pow (by omega : n ≠ 0)] at this
            rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hsplit : ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) =
              (-1 : ℂ) ^ n + ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) := by
            have hdecomp : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hdecomp, Finset.sum_insert (by simp)]; simp
          rw [show ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) = -((-1 : ℂ) ^ n) by
            linear_combination hbin0 - hsplit]
        rw [hsum_eq] at hgrp
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by norm_num)))
          (Complex.exp_ne_zero _) hgrp
      · have hP1 : P.natDegree = 1 := by omega
        set aP : ℂ := P.coeff 1
        set bP : ℂ := P.coeff 0
        have haP : aP ≠ 0 := by rwa [Polynomial.leadingCoeff, hP1] at hP_lead
        have hP_lin : P = C aP * X + C bP := by
          ext m
          match m with
          | 0 => simp [bP]
          | 1 => simp [aP]
          | m + 2 =>
            rw [coeff_add, coeff_C_mul_X, coeff_C]
            simp [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m + 2)]
        have hP_eval : ∀ z : ℂ, P.eval z = aP * z + bP := fun z ↦ by rw [hP_lin]; simp
        let kjPairs : Finset ((k : ℕ) × ℕ) := (Finset.Icc 1 n).sigma fun k ↦ Finset.range k
        have hfilt : idx.filter (fun i ↦ polyZeroPart (polyA i) = polyZeroPart P) =
            kjPairs.image (fun x ↦ some (⟨x.1, {x.2}⟩ : (k : ℕ) × Finset ℕ)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc,
            Finset.mem_range, kjPairs]
          constructor
          · rintro ⟨hi, heq⟩
            have hc1 := congrArg (fun R : ℂ[X] ↦ R.coeff 1) heq
            rw [coeff_polyZeroPart_of_pos _ (by omega : 1 ≤ 1),
              coeff_polyZeroPart_of_pos _ (by omega : 1 ≤ 1)] at hc1
            rcases Finset.mem_insert.mp hi with rfl | himg
            · simp only [polyA] at hc1
              rw [hP1] at hQ_coeff
              rw [hQ_coeff] at hc1
              have hn1 : (n : ℂ) = (1 : ℕ) := by
                have h1 : (n : ℂ) * aP = 1 * aP := by
                  rw [one_mul]; simpa [Polynomial.leadingCoeff, hP1, aP] using hc1
                simpa using mul_right_cancel₀ haP h1
              have : n = 1 := Nat.cast_injective hn1
              omega
            · obtain ⟨⟨k, S⟩, hp, rfl⟩ := Finset.mem_image.mp himg
              obtain ⟨hk, hS⟩ := Finset.mem_sigma.mp hp
              simp only [polyA] at hc1
              rw [coeff_sum_polyShift P c S (by omega)] at hc1
              have hcard1 : S.card = 1 := Nat.cast_injective (by
                have h1 : (S.card : ℂ) * aP = 1 * aP := by rw [one_mul]; exact hc1
                simpa using mul_right_cancel₀ haP h1 : (S.card : ℂ) = (1 : ℕ))
              obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
              have hjk : j < k := Finset.mem_range.mp ((Finset.mem_powerset.mp hS) (by simp))
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hk1 : 1 ≤ k := by omega
              exact ⟨⟨k, j⟩, ⟨⟨hk1, hkn⟩, hjk⟩, rfl⟩
          · rintro ⟨⟨k, j⟩, ⟨⟨hk1, hkn⟩, hjk⟩, rfl⟩
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
              (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn),
                Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
                  (Finset.mem_range.mpr hjk))⟩)), ?_⟩
            simp only [polyA, Finset.sum_singleton]
            rw [polyZeroPart_eq_iff]
            exact Nat.eq_zero_of_le_zero
              (by simpa [hP1] using polyShift_sub_natDegree_le P ((j : ℂ) * c))
        rw [hfilt, Finset.sum_image (by
          intro x₁ _ x₂ _ heq
          have hsig := Option.some.inj heq
          rcases x₁ with ⟨k₁, j₁⟩; rcases x₂ with ⟨k₂, j₂⟩
          have hk_eq : k₁ = k₂ := congrArg Sigma.fst hsig
          subst hk_eq
          have hset : ({j₁} : Finset ℕ) = {j₂} := eq_of_heq (Sigma.mk.inj hsig).2
          exact Sigma.ext rfl (heq_of_eq (Finset.singleton_injective hset)))] at hgrp
        rw [Finset.sum_sigma] at hgrp
        set ζ : ℂ := Complex.exp (aP * c)
        have hgeom : (ζ - 1) * ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k,
              coeffA (some ⟨k, {j}⟩) * Complex.exp ((polyA (some ⟨k, {j}⟩)).coeff 0) =
            Complex.exp bP * (ζ - 1) ^ n := by
          have hpull : ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k,
                coeffA (some ⟨k, {j}⟩) * Complex.exp ((polyA (some ⟨k, {j}⟩)).coeff 0) =
              Complex.exp bP * ∑ k ∈ Finset.Icc 1 n,
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * ∑ j ∈ Finset.range k, ζ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hc0 : (polyA (some ⟨k, {j}⟩)).coeff 0 = bP + (j : ℂ) * (aP * c) := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simp only [polyA, Finset.sum_singleton, eval_polyShift, zero_add, hP_eval]; ring
            simp only [coeffA, hc0, Complex.exp_add, Complex.exp_nat_mul, ζ]; ring
          rw [hpull]
          have hmul_in : (ζ - 1) * (Complex.exp bP * ∑ k ∈ Finset.Icc 1 n,
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * ∑ j ∈ Finset.range k, ζ ^ j) =
              Complex.exp bP * ∑ k ∈ Finset.Icc 1 n,
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (ζ ^ k - 1) := by
            have : (ζ - 1) * (Complex.exp bP * ∑ k ∈ Finset.Icc 1 n,
                  ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * ∑ j ∈ Finset.range k, ζ ^ j) =
                Complex.exp bP * ∑ k ∈ Finset.Icc 1 n,
                  ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
                    ((ζ - 1) * ∑ j ∈ Finset.range k, ζ ^ j) := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [this]; congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (ζ - 1), geom_sum_mul]
          rw [hmul_in]; congr 1
          have hadd0 : ∑ k ∈ Finset.Icc 1 n,
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (ζ ^ k - 1) =
              ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (ζ ^ k - 1) := by
            have hdecomp : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hdecomp, Finset.sum_insert (by simp)]; simp
          rw [hadd0]
          have hbin_z : ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * ζ ^ k = (ζ - 1) ^ n := by
            have := add_pow ζ (-1 : ℂ) n
            rw [show ζ + (-1 : ℂ) = ζ - 1 by ring] at this
            rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hbin_1 : ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * 1 = 0 := by
            have := add_pow (1 : ℂ) (-1 : ℂ) n
            rw [add_neg_cancel, zero_pow (by omega : n ≠ 0)] at this
            rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hsub : ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (ζ ^ k - 1) =
              (∑ k ∈ Finset.range (n + 1), ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * ζ ^ k) -
              (∑ k ∈ Finset.range (n + 1), ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * 1) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsub, hbin_z, hbin_1, sub_zero]
        rw [hgrp, mul_zero] at hgeom
        have hζ1 : ζ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp hgeom.symm).resolve_left (Complex.exp_ne_zero _)))
        have hζinv : Complex.exp (-(aP * c)) = 1 := by
          rw [Complex.exp_neg, show Complex.exp (aP * c) = 1 from hζ1, inv_one]
        let z₀ : ℂ := (Real.pi * Complex.I - bP) / aP
        refine not_entire_mul_periodic_zero_step hf
          ((Complex.differentiable_exp.comp P.differentiable).add_const 1) hf0 hf_step (z₀ := z₀)
          fun m ↦ ?_
        simp only [Function.comp_apply, hP_eval]
        have harg : aP * (z₀ - (m : ℂ) * c) + bP = Real.pi * Complex.I + (m : ℂ) * (-(aP * c)) := by
          dsimp only [z₀]; field_simp [haP]; ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, hζinv, one_pow]
        ring
    have hPC := Polynomial.eq_C_of_natDegree_eq_zero hP0
    set c₁ : ℂ := Complex.exp (P.coeff 0)
    have hPe : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by conv_lhs => rw [hPC]; simp
    have hQ_eq : ∀ z : ℂ, Complex.exp (Q.eval z) = c₁ ^ n := fun z ↦ by
      have hAz := sub_eq_zero.mp (hA z)
      have hVk : ∀ k : ℕ, propV P c k z = (c₁ + 1) ^ k := fun k ↦ by simp [propV, hPe, c₁]
      simp only [hVk] at hAz
      have hbin : ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (c₁ + 1) ^ k = c₁ ^ n := by
        have := add_pow (c₁ + 1) (-1 : ℂ) n
        rw [show (c₁ + 1 : ℂ) + (-1 : ℂ) = c₁ by ring] at this
        rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hAz, hbin]
    refine ⟨c₁ ^ (n - 1), pow_ne_zero _ (Complex.exp_ne_zero _), ?_⟩
    ext z
    rw [hQ z, hP z, hQ_eq z, hPe z]
    have hpow : c₁ ^ n = c₁ ^ (n - 1) * c₁ := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_assoc]

/-! ### Theorem C (`[3]`) -/

/-- **Theorem C (`[3]`, `main.tex:175-181`)**: Let `f` be a nonconstant entire function of finite
order, `a ≠ 0` a `c`-periodic entire small function of `f`, and `2 ≤ n`. If `f`, `Δ_[c] f`, and
`(Δ_[c])^[n] f` share `a` CM, then `Δ_[c] f = (Δ_[c])^[n] f`. -/
theorem theorem_C {f a : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hnc : ∃ z w : ℂ, f z ≠ f w)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a) (hn : 2 ≤ n)
    (hsh₁ : ShareCM f (Δ_[c] f) a)
    (hsh_n : ShareCM f ((Δ_[c])^[n] f) a) :
    Δ_[c] f = (Δ_[c])^[n] f := by
  by_cases hc0 : c = 0
  · subst hc0
    have h1 : (Δ_[(0 : ℂ)])^[1] f = 0 := fwdDiff_iter_zero_step f le_rfl
    rw [show Δ_[(0 : ℂ)] f = 0 by simpa using h1, fwdDiff_iter_zero_step f (by omega : 1 ≤ n)]
  · have hf_tr : IsTranscendental f :=
      isTranscendental_of_shareCM_fwdDiff_iter hf hnc ha_diff ha_sm (n := 1) le_rfl
        (by simpa using hsh₁)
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
    have hΔg_1 : Δ_[c] g = Δ_[c] f := by
      have := fwdDiff_iter_sub c f a 1
      simp only [Function.iterate_one, fwdDiff_eq_zero_of_periodic ha_per, sub_zero] at this
      exact this
    have hΔg_n : (Δ_[c])^[n] g = (Δ_[c])^[n] f := by
      simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_periodic ha_per (by omega : 1 ≤ n)]
    obtain ⟨P, hP⟩ := hsh₁.exists_polynomial_cexp_mul hg_diff
      ((differentiable_fwdDiff hf c).sub ha_diff) hg0 hg_ord
      (isFiniteNevanlinnaOrder_sub (differentiable_fwdDiff hf c) ha_diff
        (by simpa using isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c 1) ha_ord)
    obtain ⟨Q, hQ⟩ := hsh_n.exists_polynomial_cexp_mul hg_diff
      ((differentiable_fwdDiff_iter hf c n).sub ha_diff) hg0 hg_ord
      (isFiniteNevanlinnaOrder_sub (differentiable_fwdDiff_iter hf c n) ha_diff
        (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c n) ha_ord)
    by_contra hne_Δ
    have hne_exp : (fun z ↦ Complex.exp (Q.eval z)) ≠ fun z ↦ Complex.exp (P.eval z) := by
      intro heq; apply hne_Δ; ext z
      have h1 := hP z; have h2 := hQ z; have hez := congrFun heq z
      simp only [Pi.sub_apply] at h1 h2
      linear_combination h1 - h2 - g z * hez
    let φ : ℂ → ℂ := fun z ↦ Complex.exp (Q.eval z) - Complex.exp (P.eval z)
    have hφ_sm_g : IsSmallFunction g φ :=
      isSmallFunction_diff_fwdDiff_div hg_diff hg_tr hg_sub hg0
        ((Complex.differentiable_exp.comp Q.differentiable).sub
          (Complex.differentiable_exp.comp P.differentiable)) c 1 n fun z ↦ by
        rw [Function.iterate_one, hΔg_1, hΔg_n]
        have h1 : Δ_[c] f z - a z = Complex.exp (P.eval z) * g z := hP z
        have h2 : (Δ_[c])^[n] f z - a z = Complex.exp (Q.eval z) * g z := hQ z
        dsimp only [φ]; linear_combination h2 - h1
    obtain ⟨hP_sm, hQ_sm⟩ := isSmallFunction_cexp_of_sub_small hg_tr hne_exp hφ_sm_g
    have hP_shift_sm : ∀ s : ℂ, IsSmallFunction g (fun z ↦ Complex.exp (P.eval (z + s))) :=
      fun s ↦ hP_sm.shift_of_differentiable hg_tr hg_sub
        (Complex.differentiable_exp.comp P.differentiable) s
    have hprod_sm : ∀ s : Finset ℕ,
        IsSmallFunction g (fun z ↦ ∏ j ∈ s, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1)) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simpa using IsSmallFunction.const hg_tr 1
      | insert j s hj ih =>
        have hrew : (fun z ↦ ∏ i ∈ insert j s, (Complex.exp (P.eval (z + (i : ℂ) * c)) + 1)) =
            (fun z ↦ Complex.exp (P.eval (z + (j : ℂ) * c)) + 1) *
              fun z ↦ ∏ i ∈ s, (Complex.exp (P.eval (z + (i : ℂ) * c)) + 1) := by
          ext z; simp [Finset.prod_insert hj]
        rw [hrew]
        exact ((hP_shift_sm ((j : ℂ) * c)).add hg_tr (IsSmallFunction.const hg_tr 1)).mul ih
    have hV_sm : ∀ k : ℕ, IsSmallFunction g (propV P c k) := fun k ↦ hprod_sm (Finset.range k)
    have hY_sm : ∀ k : ℕ, IsSmallFunction g (propY P c k) := fun k ↦ by
      have hsum_sm : ∀ s : Finset ℕ,
          IsSmallFunction g (fun z ↦ ∑ r ∈ s,
            ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1)) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simpa using IsSmallFunction.const hg_tr 0
        | insert r s hr ih =>
          have hrew : (fun z ↦ ∑ i ∈ insert r s,
                ∏ j ∈ Finset.Ico (i + 1) k, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1)) =
              (fun z ↦ ∏ j ∈ Finset.Ico (r + 1) k, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1)) +
                fun z ↦ ∑ i ∈ s,
                  ∏ j ∈ Finset.Ico (i + 1) k, (Complex.exp (P.eval (z + (j : ℂ) * c)) + 1) := by
            ext z; simp [Finset.sum_insert hr]
          rw [hrew]; exact (hprod_sm (Finset.Ico (r + 1) k)).add hg_tr ih
      exact hsum_sm (Finset.range k)
    have hg_step : ∀ z : ℂ, g (z + c) = (Complex.exp (P.eval z) + 1) * g z + a z := fun z ↦ by
      have h1 : g (z + c) - g z = Complex.exp (P.eval z) * g z + a z := by
        have := hP z; simp only [Pi.sub_apply] at this
        have hΔ : Δ_[c] g z = Δ_[c] f z := congrFun hΔg_1 z
        change Δ_[c] g z = _; rw [hΔ]; linear_combination this
      linear_combination h1
    have hg_shift : ∀ (k : ℕ) (z : ℂ),
        g (z + (k : ℂ) * c) = propV P c k z * g z + propY P c k z * a z := by
      intro k
      induction k with
      | zero => intro z; simp [propV_zero, propY_zero]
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
        rw [hadd, hg_step (z + (k : ℂ) * c), ih z, ha_k, propV_succ, propY_succ]; ring
    let An : ℂ → ℂ := fun z ↦
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) - Complex.exp (Q.eval z)
    let Cn : ℂ → ℂ := fun z ↦
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k z) - 1
    have hAn_diff : Differentiable ℂ An :=
      (Differentiable.fun_sum fun k _ ↦ (differentiable_propV P c k).const_mul _).sub
        (Complex.differentiable_exp.comp Q.differentiable)
    have hCn_diff : Differentiable ℂ Cn :=
      (Differentiable.fun_sum fun k _ ↦ (differentiable_propY P c k).const_mul _).sub_const 1
    have hAn_sm : IsSmallFunction g An := by
      have hsum_sm : ∀ s : Finset ℕ, IsSmallFunction g (fun z ↦ ∑ k ∈ s,
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simpa using IsSmallFunction.const hg_tr 0
        | insert k s hk ih =>
          have hrew : (fun z ↦ ∑ i ∈ insert k s,
                ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propV P c i z) =
              (fun z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) +
                fun z ↦ ∑ i ∈ s, ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propV P c i z := by
            ext z; simp [Finset.sum_insert hk]
          rw [hrew]; exact ((IsSmallFunction.const hg_tr _).mul (hV_sm k)).add hg_tr ih
      exact (hsum_sm (Finset.range (n + 1))).sub hg_tr hQ_sm
    have hCn_sm : IsSmallFunction g Cn := by
      have hsum_sm : ∀ s : Finset ℕ, IsSmallFunction g (fun z ↦ ∑ k ∈ s,
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k z) := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => simpa using IsSmallFunction.const hg_tr 0
        | insert k s hk ih =>
          have hrew : (fun z ↦ ∑ i ∈ insert k s,
                ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propY P c i z) =
              (fun z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k z) +
                fun z ↦ ∑ i ∈ s, ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * propY P c i z := by
            ext z; simp [Finset.sum_insert hk]
          rw [hrew]; exact ((IsSmallFunction.const hg_tr _).mul (hY_sm k)).add hg_tr ih
      exact (hsum_sm (Finset.range (n + 1))).sub hg_tr (IsSmallFunction.const hg_tr 1)
    have hlin_eq : ∀ z : ℂ, An z * g z + (Cn z * a z) = 0 := fun z ↦ by
      have h1 : (Δ_[c])^[n] g z = Complex.exp (Q.eval z) * g z + a z := by
        rw [hΔg_n]; have := hQ z; simp only [Pi.sub_apply] at this; linear_combination this
      rw [fwdDiff_iter_eq_sum_complex] at h1
      have h2 : ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * g (z + (k : ℂ) * c) =
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z) * g z +
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k z) * a z := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hg_shift k z]; ring
      rw [h2] at h1; dsimp only [An, Cn]; linear_combination h1
    obtain ⟨hAn0, hCna0⟩ := eq_zero_of_small_mul_add_small_eq_zero hg_tr hAn_diff hAn_sm
      (hCn_sm.mul ha_sm_g) hlin_eq
    have hA : ∀ z : ℂ, An z = 0 := fun z ↦ congrFun hAn0 z
    have hC : ∀ z : ℂ, Cn z = 0 :=
      eq_zero_of_mul_eq_zero_entire hCn_diff ha_diff ha0 fun z ↦ congrFun hCna0 z
    have hP0 : P.natDegree = 0 := by
      by_contra hP_ne0
      have hP_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP_ne0
      have hP_lead : P.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hP_pos)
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
        | some ⟨_, _, S⟩ => ∑ j ∈ S, polyShift P ((j : ℂ) * c)
      have hsumC : ∀ z : ℂ, (∑ i ∈ idxC, coeffC i * Complex.exp ((polyC i).eval z)) = 0 := by
        intro z
        have hnone : none ∉ triples.image some := by simp
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        simp only [coeffC, polyC, eval_zero, Complex.exp_zero, mul_one]; rw [Finset.sum_sigma]
        have hinner : ∑ k ∈ Finset.range (n + 1),
              ∑ x ∈ (Finset.range k).sigma (fun r ↦ (Finset.Ico (r + 1) k).powerset),
                ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
                  Complex.exp ((∑ j ∈ x.2, polyShift P ((j : ℂ) * c)).eval z) =
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k z := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_sigma, propY_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hinner]; have hCz := hC z; dsimp only [Cn] at hCz; linear_combination hCz
      let topIdx : Option ((k : ℕ) × (r : ℕ) × Finset ℕ) := some ⟨n, 0, Finset.Ico 1 n⟩
      have htop_mem : topIdx ∈ idxC :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
            Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_powerset.mpr Subset.rfl⟩⟩))
      have hiso : ∀ i ∈ idxC,
          polyZeroPart (polyC i) = polyZeroPart (polyC topIdx) → i = topIdx := by
        intro i hi heq
        have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff P.natDegree) heq
        rw [coeff_polyZeroPart_of_pos _ hP_pos, coeff_polyZeroPart_of_pos _ hP_pos] at hcd
        rcases Finset.mem_insert.mp hi with rfl | himg
        · simp only [polyC, topIdx, coeff_zero] at hcd
          rw [coeff_sum_polyShift P c (Finset.Ico 1 n) le_rfl, Nat.card_Ico] at hcd
          exact absurd hcd.symm (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hP_lead)
        · obtain ⟨⟨k, r, S⟩, ht, rfl⟩ := Finset.mem_image.mp himg
          obtain ⟨hk, hrt⟩ := Finset.mem_sigma.mp ht
          obtain ⟨hr, hS⟩ := Finset.mem_sigma.mp hrt
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hrk : r < k := Finset.mem_range.mp hr
          have hSsub : S ⊆ Finset.Ico (r + 1) k := Finset.mem_powerset.mp hS
          simp only [polyC, topIdx] at hcd
          rw [coeff_sum_polyShift P c S le_rfl,
            coeff_sum_polyShift P c (Finset.Ico 1 n) le_rfl, Nat.card_Ico] at hcd
          have hcard_eq : S.card = n - 1 := Nat.cast_injective <|
            mul_right_cancel₀ hP_lead (by change _ * P.coeff P.natDegree = _; exact hcd)
          have hcard_le := Finset.card_le_card hSsub
          rw [Nat.card_Ico] at hcard_le
          have hk_eq : k = n := by omega
          have hr_eq : r = 0 := by omega
          have hS_eq : S = Finset.Ico 1 n := by
            rw [hk_eq, hr_eq] at hSsub
            exact Finset.eq_of_subset_of_card_le hSsub (by rw [Nat.card_Ico]; omega)
          rw [hk_eq, hr_eq, hS_eq]
      have h0 := sum_cexp_poly_isolated_eq_zero idxC coeffC polyC hsumC htop_mem hiso
      simp only [coeffC, topIdx, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one] at h0
      exact one_ne_zero h0
    have hPC := Polynomial.eq_C_of_natDegree_eq_zero hP0
    set c₁ : ℂ := Complex.exp (P.coeff 0)
    have hPe : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by conv_lhs => rw [hPC]; simp
    have hYk : ∀ k : ℕ, c₁ * propY P c k 0 = (c₁ + 1) ^ k - 1 := fun k ↦ by
      induction k with
      | zero => simp [propY_zero]
      | succ k ih =>
        rw [propY_succ, hPe]
        calc c₁ * ((c₁ + 1) * propY P c k 0 + 1)
            = (c₁ + 1) * (c₁ * propY P c k 0) + c₁ := by ring
          _ = (c₁ + 1) * ((c₁ + 1) ^ k - 1) + c₁ := by rw [ih]
          _ = (c₁ + 1) ^ (k + 1) - 1 := by rw [pow_succ']; ring
    have hQ_eq : ∀ z : ℂ, Complex.exp (Q.eval z) = c₁ ^ n := fun z ↦ by
      have hAz := sub_eq_zero.mp (hA z)
      have hVkz : ∀ k : ℕ, propV P c k z = (c₁ + 1) ^ k := fun k ↦ by simp [propV, hPe, c₁]
      change ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propV P c k z = Complex.exp (Q.eval z) at hAz
      simp only [hVkz] at hAz
      have hbin : ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (c₁ + 1) ^ k = c₁ ^ n := by
        have := add_pow (c₁ + 1) (-1 : ℂ) n
        rw [show (c₁ + 1 : ℂ) + (-1 : ℂ) = c₁ by ring] at this
        rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hAz, hbin]
    have hc1_pow : c₁ ^ n = c₁ := by
      have hC0 := congrArg (fun w ↦ c₁ * w) (hC 0)
      dsimp only [Cn] at hC0
      rw [mul_zero, mul_sub, mul_one, Finset.mul_sum] at hC0
      have hsum_y : ∑ k ∈ Finset.range (n + 1),
            c₁ * (((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k 0) = c₁ ^ n := by
        have h1 : ∑ k ∈ Finset.range (n + 1),
              c₁ * (((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * propY P c k 0) =
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (c₁ + 1) ^ k -
            ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (1 : ℂ) ^ k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by
            linear_combination ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * hYk k
        have hbin1 : ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (c₁ + 1) ^ k = c₁ ^ n := by
          have := add_pow (c₁ + 1) (-1 : ℂ) n
          rw [show (c₁ + 1 : ℂ) + (-1 : ℂ) = c₁ by ring] at this
          rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hbin0 : ∑ k ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (1 : ℂ) ^ k = 0 := by
          have := add_pow (1 : ℂ) (-1 : ℂ) n
          rw [add_neg_cancel, zero_pow (by omega : n ≠ 0)] at this
          rw [this]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hbin1, hbin0, sub_zero]
      rw [hsum_y] at hC0; exact sub_eq_zero.mp hC0
    apply hne_exp; ext z
    rw [hQ_eq z, hc1_pow, hPe z]

end Papers.arxiv_1507_08337
