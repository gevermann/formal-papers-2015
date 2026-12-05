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

public import PaperLib.Analysis.Nevanlinna.DiffDiffMohonko
public import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
public import PaperLib.Analysis.Nevanlinna.ZeroExponent
public import Papers.arxiv_1507_08337.DifferencePrelims

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Analytic and Nevanlinna Preliminaries for `arXiv:1507.08337v1`

Nevanlinna-theoretic and complex-analytic helper lemmas supporting the formalization of *On The
Problem Of Entire Functions That Share a Small Function With Their Difference Operators*
(`arXiv:1507.08337v1`), kept strictly inside `namespace Papers.arxiv_1507_08337`:

1. Small-function finiteness and nonvanishing (`f - a ≠ 0`, `IsFiniteNevanlinnaOrder a`).
2. Transcendence of entire functions sharing a small function CM with a forward difference.
3. Logarithmic-difference proximity bound `m(r, (Δ_[c])^[n] f / f) = S(r, f)`.
4. Linear independence `a * f + b = 0`, smallness of `exp ∘ P, exp ∘ Q` from small
   `exp ∘ Q - exp ∘ P`, and the backwards zero-multiplicity obstruction for
   `f(z + ω) = H(z) f(z)`.

## Main declarations

* `Papers.arxiv_1507_08337.sub_small_ne_zero`
* `Papers.arxiv_1507_08337.isFiniteNevanlinnaOrder_of_isSmallFunction`
* `Papers.arxiv_1507_08337.isTranscendental_of_shareCM_fwdDiff_iter`
* `Papers.arxiv_1507_08337.proximity_fwdDiff_iter_div_isSmallError`
* `Papers.arxiv_1507_08337.eq_zero_of_small_mul_add_small_eq_zero`
* `Papers.arxiv_1507_08337.isSmallFunction_cexp_of_sub_small`
* `Papers.arxiv_1507_08337.not_entire_mul_periodic_zero_step`

## Source correspondence

Internal analytic support for `main.tex` (`arXiv:1507.08337v1`).
-/

@[expose] public section

open Asymptotics Filter Function Polynomial Real Set Topology ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-- If `f` is a nonconstant entire function and `a` is an entire small function of `f`, then
`f - a ≠ 0`. -/
theorem sub_small_ne_zero {f a : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z w : ℂ, f z ≠ f w) (ha_diff : Differentiable ℂ a)
    (ha_sm : IsSmallFunction f a) : f - a ≠ 0 := by
  intro h0
  have hfa : f = a := sub_eq_zero.mp h0
  rcases exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | hf_tr
  · obtain ⟨c, hc⟩ := ha_sm.exists_const_of_polynomial ha_diff
    obtain ⟨z, w, hzw⟩ := hnc
    exact hzw (by rw [hfa, hc])
  · exact hf_tr.not_isSmallError_characteristic (hfa ▸ ha_sm.isSmallError)

/-- An entire small function `a` of a finite-order entire function `f` has finite Nevanlinna order.
-/
theorem isFiniteNevanlinnaOrder_of_isSmallFunction {f a : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hof : IsFiniteNevanlinnaOrder f) (ha_diff : Differentiable ℂ a)
    (ha_sm : IsSmallFunction f a) : IsFiniteNevanlinnaOrder a := by
  rcases exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | hf_tr
  · obtain ⟨c, rfl⟩ := ha_sm.exists_const_of_polynomial ha_diff
    rw [← nevanlinnaOrder_lt_top_iff]
    have hconst : (fun _ : ℂ ↦ c) = (Polynomial.C c).eval := funext fun _ ↦ by simp
    rw [hconst, nevanlinnaOrder_polynomial_eval]
    exact ENNReal.zero_lt_top
  · rw [← nevanlinnaOrder_lt_top_iff] at hof ⊢
    exact (ha_sm.nevanlinnaOrder_le hf_tr).trans_lt hof

/-- If a nonzero complex polynomial shares `0` CM with another complex polynomial, they have the
same `natDegree`. -/
theorem natDegree_eq_of_shareZeroCM_poly {p q : ℂ[X]} (hp : p ≠ 0)
    (hsh : ShareZeroCM p.eval q.eval) : p.natDegree = q.natDegree := by
  have hop : IsFiniteNevanlinnaOrder p.eval := by
    rw [← nevanlinnaOrder_lt_top_iff, nevanlinnaOrder_polynomial_eval]; exact ENNReal.zero_lt_top
  have hoq : IsFiniteNevanlinnaOrder q.eval := by
    rw [← nevanlinnaOrder_lt_top_iff, nevanlinnaOrder_polynomial_eval]; exact ENNReal.zero_lt_top
  have hp_ne : p.eval ≠ 0 := fun h0 ↦ hp (Polynomial.funext fun z ↦ by simpa using congrFun h0 z)
  obtain ⟨P, hP⟩ := hsh.exists_polynomial_cexp_mul p.differentiable q.differentiable hp_ne hop hoq
  have hord0 : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (P.eval z)) = 0 := by
    have hrat : (fun z : ℂ ↦ Complex.exp (P.eval z)) =ᶠ[codiscrete ℂ]
        fun z : ℂ ↦ q.eval z / p.eval z := by
      have hp_nz : ∀ᶠ z in codiscrete ℂ, p.eval z ≠ 0 :=
        (meromorphic_of_differentiable
          p.differentiable).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
          fun z _ hz ↦ hp_ne (by
            have hcod0 : p.eval =ᶠ[codiscrete ℂ] 0 :=
              (meromorphic_of_differentiable
                p.differentiable).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, hz⟩
            ext w
            have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
            have hc := p.differentiable.continuous.continuousAt (x := w)
            exact ((hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
              continuousAt_const).mp hnhds).eq_of_nhds)
      filter_upwards [hp_nz] with z hz
      rw [hP z, mul_div_cancel_right₀ _ hz]
    have hle : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (P.eval z)) ≤ 0 := by
      have hdiv : nevanlinnaOrder (fun z : ℂ ↦ q.eval z / p.eval z) ≤ 0 := by
        have hq0 : nevanlinnaOrder q.eval = 0 := nevanlinnaOrder_polynomial_eval q
        have hp0 : nevanlinnaOrder p.eval = 0 := nevanlinnaOrder_polynomial_eval p
        have hinv0 : nevanlinnaOrder p.eval⁻¹ = 0 := by
          rw [nevanlinnaOrder_inv (meromorphic_of_differentiable p.differentiable), hp0]
        have hmul := nevanlinnaOrder_mul_le (meromorphic_of_differentiable q.differentiable)
          (meromorphic_of_differentiable p.differentiable).inv
        have hdiv_eq : (fun z : ℂ ↦ q.eval z / p.eval z) = q.eval * p.eval⁻¹ := by
          ext z; exact div_eq_mul_inv _ _
        rw [hdiv_eq]
        simpa [hq0, hinv0] using hmul
      have hchar_eq : ∀ r : ℝ, 0 < r →
          characteristic (fun z : ℂ ↦ Complex.exp (P.eval z)) ⊤ r =
            characteristic (fun z : ℂ ↦ q.eval z / p.eval z) ⊤ r :=
        fun r hr ↦ characteristic_congr_codiscrete hrat hr.ne'
      refine nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_
      have hord_div := (nevanlinnaOrder_le_coe_iff.mp hdiv) σ' hσ'
      refine hord_div.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (hchar_eq r hr).symm
    exact nonpos_iff_eq_zero.mp hle
  rw [nevanlinnaOrder_cexp_polynomial_eval, Nat.cast_eq_zero] at hord0
  have hPC := Polynomial.eq_C_of_natDegree_eq_zero hord0
  have hq_eq : q = C (Complex.exp (P.coeff 0)) * p := by
    apply Polynomial.funext; intro z
    have hPe : P.eval z = P.coeff 0 := by conv_lhs => rw [hPC]; simp
    rw [eval_mul, eval_C, hP z, hPe]
  rw [hq_eq, natDegree_C_mul (Complex.exp_ne_zero _)]

/-- If `f` is nonconstant entire, `a` is an entire small function of `f`, `1 ≤ n`, and
`f` shares `a` CM with `(Δ_[c])^[n] f`, then `f` is transcendental. -/
theorem isTranscendental_of_shareCM_fwdDiff_iter {f a : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hnc : ∃ z w : ℂ, f z ≠ f w)
    (ha_diff : Differentiable ℂ a) (ha_sm : IsSmallFunction f a)
    (hn : 1 ≤ n) (hsh : ShareCM f ((Δ_[c])^[n] f) a) :
    IsTranscendental f := by
  rcases exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | hf_tr
  · exfalso
    obtain ⟨a₀, rfl⟩ := ha_sm.exists_const_of_polynomial ha_diff
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra hlt
      have h0 : p.natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      obtain ⟨z, w, hzw⟩ := hnc
      exact hzw (by rw [hC]; simp)
    obtain ⟨q, hq_eq, hq_deg⟩ := exists_poly_fwdDiff_iter_natDegree_lt p c hn hp_deg
    have hp_sub_ne : p - C a₀ ≠ 0 := by
      intro h0
      have hpC : p = C a₀ := sub_eq_zero.mp h0
      rw [hpC, natDegree_C] at hp_deg; omega
    have hsh_poly : ShareZeroCM (p - C a₀).eval (q - C a₀).eval := by
      have h1 : (p - C a₀).eval = p.eval - fun _ ↦ a₀ := funext fun z ↦ by simp
      have h2 : (q - C a₀).eval = (Δ_[c])^[n] p.eval - fun _ ↦ a₀ :=
        funext fun z ↦ by rw [hq_eq]; simp
      rw [h1, h2]
      exact hsh
    have hdeg_eq := natDegree_eq_of_shareZeroCM_poly hp_sub_ne hsh_poly
    have hd1 : (p - C a₀).natDegree = p.natDegree := by
      rw [sub_eq_add_neg, ← map_neg, natDegree_add_C]
    have hd2 : (q - C a₀).natDegree ≤ q.natDegree := by
      rw [sub_eq_add_neg, ← map_neg, natDegree_add_C]
    omega
  · exact hf_tr

/-- If `f` is a transcendental subnormal meromorphic function, `n : ℕ`, and `c : ℂ`, then
`m(r, (Δ_[c])^[n] f / f) = S(r, f)`. -/
theorem proximity_fwdDiff_iter_div_isSmallError {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hf_sub : IsSubnormal f) (c : ℂ) (n : ℕ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ (Δ_[c])^[n] f z / f z) ⊤ r) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      IsSmallError f (fun r ↦
        proximity (fun z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) *
          (f (z + (k : ℂ) * c) / f z)) ⊤ r) := by
    intro k _
    let Ck : ℂ := (-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)
    have hsh := proximity_shift_div_isSmallError hf_tr hf_sub ((k : ℂ) * c)
    have hm_shift : Meromorphic (fun z : ℂ ↦ f (z + (k : ℂ) * c)) :=
      (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic (c := (k : ℂ) * c)).mpr
        hf_tr.meromorphic
    refine IsSmallError.of_abs_le ?_ (hsh.add (IsSmallError.of_const hf_tr (posLog ‖Ck‖)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    rw [abs_of_nonneg (proximity_nonneg r)]
    have hm1 := proximity_mul_top_le (Meromorphic.const Ck) (hm_shift.div hf_tr.meromorphic) r
    have hpc : proximity (fun _ : ℂ ↦ Ck) ⊤ r = posLog ‖Ck‖ := congrFun proximity_const r
    have hle : proximity (fun z ↦ Ck * (f (z + (k : ℂ) * c) / f z)) ⊤ r ≤
        proximity (fun z ↦ f (z + (k : ℂ) * c) / f z) ⊤ r + posLog ‖Ck‖ := by
      change proximity ((fun _ ↦ Ck) * ((fun z ↦ f (z + (k : ℂ) * c)) / f)) ⊤ r ≤ _
      simp only [Pi.add_apply] at hm1
      change proximity ((fun _ ↦ Ck) * ((fun z ↦ f (z + (k : ℂ) * c)) / f)) ⊤ r ≤
        proximity ((fun z ↦ f (z + (k : ℂ) * c)) / f) ⊤ r + posLog ‖Ck‖
      linarith [hm1, hpc]
    exact hle.trans (le_abs_self _)
  refine IsSmallError.of_abs_le ?_
    ((IsSmallError.sum (Finset.range (n + 1)) hterm).add
      (IsSmallError.of_const hf_tr (Real.log (n + 1 : ℝ))))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
  rw [abs_of_nonneg (proximity_nonneg r)]
  have hfn : (fun z ↦ (Δ_[c])^[n] f z / f z) =
      ∑ k ∈ Finset.range (n + 1),
        fun z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (f (z + (k : ℂ) * c) / f z) := by
    ext z
    rw [Finset.sum_apply, fwdDiff_iter_eq_sum_complex, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfn]
  have hsum_le := proximity_sum_top_le (Finset.range (n + 1))
    (fun k z ↦ ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ)) * (f (z + (k : ℂ) * c) / f z))
    (fun k _ ↦ (Meromorphic.const _).mul
      (((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic (c := (k : ℂ) * c)).mpr
        hf_tr.meromorphic).div hf_tr.meromorphic)) r
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one] at hsum_le
  simpa only [Pi.add_apply, Finset.sum_apply] using hsum_le.trans (le_abs_self _)

/-- If `f` is transcendental and `a, b` are small functions of `f` with `a` entire and
`a * f + b = 0`, then `a = 0` and `b = 0`. -/
theorem eq_zero_of_small_mul_add_small_eq_zero {f a b : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (ha_diff : Differentiable ℂ a) (ha_sm : IsSmallFunction f a)
    (hb_sm : IsSmallFunction f b) (heq : ∀ z : ℂ, a z * f z + b z = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    by_contra ha_ne
    have hcod : f =ᶠ[codiscrete ℂ] (-b) * a⁻¹ := by
      have ha_nz : ∀ᶠ z in codiscrete ℂ, a z ≠ 0 :=
        (meromorphic_of_differentiable ha_diff).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
          fun z _ hz ↦ ha_ne (by
            have hcod0 : a =ᶠ[codiscrete ℂ] 0 :=
              (meromorphic_of_differentiable
                ha_diff).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, hz⟩
            ext w
            have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
            exact ((ha_diff.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
              continuousAt_const).mp hnhds).eq_of_nhds)
      filter_upwards [ha_nz] with z hz
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply]
      have h1 : a z * f z = -b z := eq_neg_of_add_eq_zero_left (heq z)
      calc f z = (a z)⁻¹ * (a z * f z) := (inv_mul_cancel_left₀ hz (f z)).symm
        _ = (a z)⁻¹ * (-b z) := by rw [h1]
        _ = -b z * (a z)⁻¹ := mul_comm _ _
    set Ka := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
    have hinv_sm : IsSmallError f (characteristic a⁻¹ ⊤) := by
      refine IsSmallError.of_abs_le ?_ (ha_sm.isSmallError.add (IsSmallError.of_const hf_tr Ka))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (characteristic_nonneg hr1)]
      have hfmt :=
        (abs_le.mp (characteristic_sub_characteristic_inv_le ha_sm.meromorphic (R := r))).1
      exact (by linarith : characteristic a⁻¹ ⊤ r ≤ characteristic a ⊤ r + Ka).trans (le_abs_self _)
    have hf_sm : IsSmallError f (characteristic f ⊤) := by
      refine IsSmallError.of_abs_le ?_ (hb_sm.isSmallError.add hinv_sm)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (characteristic_nonneg hr1),
        characteristic_congr_codiscrete hcod (by linarith)]
      have hmul := characteristic_mul_top_le_add hb_sm.meromorphic.neg ha_sm.meromorphic.inv hr1
      rw [characteristic_neg] at hmul
      exact hmul.trans (le_abs_self _)
    exact hf_tr.not_isSmallError_characteristic hf_sm
  refine ⟨ha0, ?_⟩
  ext z
  simpa [ha0] using heq z

/-- If `f` is transcendental meromorphic, `P, Q : ℂ[X]` satisfy `exp ∘ Q ≠ exp ∘ P`, and
`φ := exp ∘ Q - exp ∘ P` is a small function of `f`, then both `exp ∘ P` and `exp ∘ Q` are
small functions of `f`. -/
theorem isSmallFunction_cexp_of_sub_small {f : ℂ → ℂ} (hf_tr : IsTranscendental f)
    {P Q : ℂ[X]} (hne : (fun z ↦ Complex.exp (Q.eval z)) ≠ fun z ↦ Complex.exp (P.eval z))
    (hφ : IsSmallFunction f (fun z ↦ Complex.exp (Q.eval z) - Complex.exp (P.eval z))) :
    IsSmallFunction f (fun z ↦ Complex.exp (P.eval z)) ∧
      IsSmallFunction f (fun z ↦ Complex.exp (Q.eval z)) := by
  let φ : ℂ → ℂ := fun z ↦ Complex.exp (Q.eval z) - Complex.exp (P.eval z)
  have hP_diff : Differentiable ℂ (fun z ↦ Complex.exp (P.eval z)) :=
    Complex.differentiable_exp.comp P.differentiable
  have hP_sm : IsSmallFunction f (fun z ↦ Complex.exp (P.eval z)) := by
    by_cases hdeg : (Q - P).natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      let κ : ℂ := Complex.exp ((Q - P).coeff 0)
      have hκ1 : κ ≠ 1 := by
        intro h1
        apply hne; ext z
        have hqp : Q.eval z = P.eval z + (Q - P).coeff 0 := by
          have := congrArg (fun R : ℂ[X] ↦ R.eval z) hC
          simp only [eval_sub, eval_C] at this; linear_combination this
        rw [hqp, Complex.exp_add, show Complex.exp ((Q - P).coeff 0) = 1 from h1, mul_one]
      have hmul_eq : (fun z ↦ Complex.exp (P.eval z)) = (fun _ ↦ (κ - 1)⁻¹) * φ := by
        ext z
        have hqp : Q.eval z = P.eval z + (Q - P).coeff 0 := by
          have := congrArg (fun R : ℂ[X] ↦ R.eval z) hC
          simp only [eval_sub, eval_C] at this; linear_combination this
        simp only [Pi.mul_apply, φ, hqp, Complex.exp_add]
        have : Complex.exp (P.eval z) * κ - Complex.exp (P.eval z) =
            (κ - 1) * Complex.exp (P.eval z) := by ring
        rw [this, inv_mul_cancel_left₀ (sub_ne_zero.mpr hκ1)]
      rw [hmul_eq]
      exact (IsSmallFunction.const hf_tr (κ - 1)⁻¹).mul hφ
    · let D : ℂ[X] := Q - P
      let h : ℂ → ℂ := fun z ↦ Complex.exp (D.eval z)
      have hh_diff : Differentiable ℂ h := Complex.differentiable_exp.comp D.differentiable
      have hh_tr : IsTranscendental h := by
        rcases exists_eq_polynomial_eval_or_isTranscendental hh_diff with ⟨r, hr⟩ | hh_tr
        · exfalso
          have hord := congrArg nevanlinnaOrder hr
          rw [nevanlinnaOrder_cexp_polynomial_eval D, nevanlinnaOrder_polynomial_eval r,
            Nat.cast_eq_zero] at hord
          exact hdeg hord
        · exact hh_tr
      have hφ_ne : φ ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0)
      have hprod_pt : ∀ z : ℂ, φ z = Complex.exp (P.eval z) * (h z - 1) := fun z ↦ by
        dsimp only [φ, h, D]
        rw [eval_sub, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
      have hh1_le : ∀ r : ℝ, 1 ≤ r →
          logCounting (fun z ↦ (h z - 1)⁻¹) ⊤ r ≤ logCounting φ⁻¹ ⊤ r := by
        intro r _
        have hprod : φ = (fun z ↦ Complex.exp (P.eval z)) * (fun z ↦ h z - 1) := funext hprod_pt
        have hdiv : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ h w - 1) z = meromorphicOrderAt φ z := by
          intro z
          rw [hprod, meromorphicOrderAt_mul (meromorphic_of_differentiable hP_diff z)
              (meromorphic_of_differentiable (hh_diff.sub_const 1) z),
            (hP_diff.analyticAt z).meromorphicOrderAt_eq,
            (hP_diff.analyticAt z).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)]
          simp
        have hdiv_eq : MeromorphicOn.divisor (fun w ↦ h w - 1) univ =
            MeromorphicOn.divisor φ univ := by
          ext z
          rw [MeromorphicOn.divisor_apply
              (meromorphic_of_differentiable (hh_diff.sub_const 1)).meromorphicOn (mem_univ z),
            MeromorphicOn.divisor_apply hφ.meromorphic.meromorphicOn (mem_univ z),
            hdiv z]
        have hinv1 : (fun z ↦ (h z - 1)⁻¹) = (fun z ↦ h z - 1)⁻¹ := rfl
        have heq_log : logCounting (fun z ↦ (h z - 1)⁻¹) ⊤ r = logCounting φ⁻¹ ⊤ r := by
          rw [hinv1, logCounting_inv, logCounting_inv, logCounting_zero, logCounting_zero, hdiv_eq]
        exact heq_log.le
      obtain ⟨S_h, hS_h, hsmt⟩ := second_main_theorem_entire hh_diff hh_tr ({0, 1} : Finset ℂ)
      have hcard : ({0, 1} : Finset ℂ).card = 2 := Finset.card_pair zero_ne_one
      have hN0 : ∀ r : ℝ, logCounting (fun z ↦ (h z - 0)⁻¹) ⊤ r = 0 := fun r ↦ by
        have hdiff_inv : Differentiable ℂ (fun z ↦ (h z - 0)⁻¹) :=
          (hh_diff.sub_const 0).inv fun z hz ↦ by
            simp [h] at hz
        exact logCounting_top_of_differentiable hdiff_inv r
      set Kφ := max |Real.log ‖φ 0‖| |Real.log ‖meromorphicTrailingCoeffAt φ 0‖|
      have hh_sm : IsSmallFunction f h := by
        refine ⟨meromorphic_of_differentiable hh_diff, ?_⟩
        obtain ⟨Eh, hEh, hbdh⟩ := (isSmallError_def h S_h).mp hS_h
        obtain ⟨Eφ, hEφ, hbdφ⟩ := (isSmallError_def f _).mp hφ.isSmallError
        refine (isSmallError_def f _).mpr
          ⟨Eh ∪ Eφ, hasZeroUpperDensity_union hEh hEφ, fun ε hε ↦ ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ), hbdh (1 / 2) (by norm_num),
          hbdφ (ε / 4) (by positivity),
          hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (4 * Kφ / ε + 1)]
          with r hr1 hsh_r hφ_r hT_large hrE
        have h1 := hsh_r fun hx ↦ hrE (Or.inl hx)
        have h2 := hφ_r fun hx ↦ hrE (Or.inr hx)
        have hbound := hsmt r hr1
        rw [hcard, Nat.cast_ofNat, Finset.sum_pair zero_ne_one, hN0 r, zero_add] at hbound
        have hNd_nn : 0 ≤ logCounting (fun z ↦ (deriv h z)⁻¹) ⊤ r := logCounting_nonneg hr1
        have hNφ_le : logCounting φ⁻¹ ⊤ r ≤ characteristic φ ⊤ r + Kφ := by
          have hfmt :=
            (abs_le.mp (characteristic_sub_characteristic_inv_le hφ.meromorphic (R := r))).1
          have hm_nn : 0 ≤ proximity φ⁻¹ ⊤ r := proximity_nonneg r
          have hch : characteristic φ⁻¹ ⊤ r = proximity φ⁻¹ ⊤ r + logCounting φ⁻¹ ⊤ r := rfl
          linarith
        have hTh_nn : 0 ≤ characteristic h ⊤ r := characteristic_nonneg hr1
        have hK_le : 2 * Kφ ≤ (ε / 2) * characteristic f ⊤ r := by
          have : 4 * Kφ / ε ≤ characteristic f ⊤ r := by linarith
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ε / 2)
          have hsimp : (ε / 2) * (4 * Kφ / ε) = 2 * Kφ := by field_simp [hε.ne']; ring
          linarith
        rw [abs_of_nonneg hTh_nn]
        have hS_le : S_h r ≤ (1 / 2) * characteristic h ⊤ r := (le_abs_self _).trans h1
        have hφ_le : characteristic φ ⊤ r ≤ (ε / 4) * characteristic f ⊤ r :=
          (le_abs_self _).trans h2
        linarith [hh1_le r hr1]
      have hhm1_sm : IsSmallFunction f (fun z ↦ h z - 1) :=
        hh_sm.sub hf_tr (IsSmallFunction.const hf_tr 1)
      have hhm1_inv_sm : IsSmallFunction f (fun z ↦ h z - 1)⁻¹ := by
        refine ⟨hhm1_sm.meromorphic.inv, ?_⟩
        set Kh := max |Real.log ‖(h 0 - 1)‖|
          |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ h z - 1) 0‖|
        refine IsSmallError.of_abs_le ?_ (hhm1_sm.isSmallError.add (IsSmallError.of_const hf_tr Kh))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
        rw [abs_of_nonneg (characteristic_nonneg hr1)]
        have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le
          hhm1_sm.meromorphic (R := r))).1
        exact (by linarith : characteristic (fun z ↦ h z - 1)⁻¹ ⊤ r ≤
          characteristic (fun z ↦ h z - 1) ⊤ r + Kh).trans (le_abs_self _)
      have hP_cod : (fun z ↦ Complex.exp (P.eval z)) =ᶠ[codiscrete ℂ]
          φ * (fun z ↦ h z - 1)⁻¹ := by
        have hnz : ∀ᶠ z in codiscrete ℂ, h z - 1 ≠ 0 :=
          (meromorphic_of_differentiable
            (hh_diff.sub_const 1)).meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ hz ↦ by
            have hcod0 : (fun w ↦ h w - 1) =ᶠ[codiscrete ℂ] 0 :=
              (meromorphic_of_differentiable
                (hh_diff.sub_const 1)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp
                ⟨z, hz⟩
            have h0 : (fun w ↦ h w - 1) = 0 := by
              ext w
              have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
              have hc := (hh_diff.sub_const 1).continuous.continuousAt (x := w)
              exact ((hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
                continuousAt_const).mp hnhds).eq_of_nhds
            apply hφ_ne; ext w
            have hw : h w = 1 := sub_eq_zero.mp (congrFun h0 w)
            rw [hprod_pt w, hw, sub_self, mul_zero]; rfl
        filter_upwards [hnz] with z hz
        simp only [Pi.mul_apply, Pi.inv_apply]
        rw [hprod_pt z, mul_assoc, mul_inv_cancel₀ hz, mul_one]
      have hmul_sm := hφ.mul hhm1_inv_sm
      refine ⟨meromorphic_of_differentiable hP_diff, ?_⟩
      refine hmul_sm.isSmallError.congr_eventually ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      exact (characteristic_congr_codiscrete hP_cod (by linarith)).symm
  refine ⟨hP_sm, ?_⟩
  have hQ_eq : (fun z ↦ Complex.exp (Q.eval z)) = (fun z ↦ Complex.exp (P.eval z)) + φ := by
    ext z; simp [φ]
  rw [hQ_eq]
  exact hP_sm.add hf_tr hφ

/-- **Backwards zero-multiplicity obstruction**: if `f, H : ℂ → ℂ` are entire with `f ≠ 0`,
`f (z + ω) = H z * f z` for all `z : ℂ`, and there exists `z₀ : ℂ` such that
`H (z₀ - (m : ℂ) * ω) = 0` for every `m : ℕ`, then `False`. -/
theorem not_entire_mul_periodic_zero_step {f H : ℂ → ℂ} {ω : ℂ}
    (hf : Differentiable ℂ f) (hH : Differentiable ℂ H) (hf0 : f ≠ 0)
    (heq : ∀ z : ℂ, f (z + ω) = H z * f z)
    {z₀ : ℂ} (hzero : ∀ m : ℕ, H (z₀ - (m : ℂ) * ω) = 0) : False := by
  have hH0 : H ≠ 0 := by
    intro h0
    apply hf0; ext z
    have hz := heq (z - ω)
    rw [sub_add_cancel, h0, Pi.zero_apply, zero_mul] at hz
    exact hz
  have hntop : ∀ g : ℂ → ℂ, Differentiable ℂ g → g ≠ 0 → ∀ w : ℂ, analyticOrderAt g w ≠ ⊤ := by
    intro g hg hg0 w htop
    have hev := analyticOrderAt_eq_top.mp htop
    exact hg0 (funext fun z ↦
      (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ w) hev (mem_univ z))
  have hstep : ∀ m : ℕ,
      analyticOrderNatAt f (z₀ - ((m + 1 : ℕ) : ℂ) * ω) + 1 ≤
        analyticOrderNatAt f (z₀ - (m : ℂ) * ω) := by
    intro m
    set w := z₀ - ((m + 1 : ℕ) : ℂ) * ω
    have hw_shift : w + ω = z₀ - (m : ℂ) * ω := by dsimp [w]; push_cast; ring
    have hord_shift : analyticOrderNatAt (fun z ↦ f (z + ω)) w =
        analyticOrderNatAt f (w + ω) := by
      have h1 : analyticOrderAt (fun z ↦ f (z + ω)) w = analyticOrderAt f (w + ω) := by
        have hcomp := (hf.analyticAt (w + ω)).analyticOrderAt_comp
          (g := fun z : ℂ ↦ z + ω) (analyticAt_id.add analyticAt_const)
        have hlin : analyticOrderAt (fun z : ℂ ↦ (z + ω) - (w + ω)) w = (1 : ℕ) :=
          (((analyticAt_id.add analyticAt_const).sub
              analyticAt_const).analyticOrderAt_eq_natCast).mpr
            ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z ↦ by
              simp [smul_eq_mul]⟩
        simpa [Function.comp_def, hlin] using hcomp
      simp [analyticOrderNatAt, h1]
    have hfun : (fun z ↦ f (z + ω)) = H * f := funext heq
    rw [← hw_shift, ← hord_shift, hfun,
      analyticOrderNatAt_mul (hH.analyticAt w) (hf.analyticAt w)
        (hntop H hH hH0 w) (hntop f hf hf0 w)]
    have hH_pos : 1 ≤ analyticOrderNatAt H w := by
      have hne0 : analyticOrderAt H w ≠ 0 :=
        (hH.analyticAt w).analyticOrderAt_ne_zero.mpr (hzero (m + 1))
      have hcast := Nat.cast_analyticOrderNatAt (hntop H hH hH0 w)
      by_contra hlt
      have h0 : analyticOrderNatAt H w = 0 := by omega
      rw [h0, Nat.cast_zero] at hcast
      exact hne0 hcast.symm
    omega
  have hind : ∀ m : ℕ,
      analyticOrderNatAt f (z₀ - (m : ℂ) * ω) + m ≤ analyticOrderNatAt f z₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => linarith [hstep m]
  have hcontra := hind (analyticOrderNatAt f z₀ + 1)
  omega

/-- **Entire zero-divisor cancellation**: if `f, g : ℂ → ℂ` are entire with `g ≠ 0` and
`∀ z, f z * g z = 0`, then `∀ z, f z = 0`. -/
theorem eq_zero_of_mul_eq_zero_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hg0 : g ≠ 0) (h : ∀ z : ℂ, f z * g z = 0) :
    ∀ z : ℂ, f z = 0 := by
  have hg_nz : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
    (meromorphic_of_differentiable hg).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
      fun z _ hz ↦ hg0 (by
        have hcod0 : g =ᶠ[codiscrete ℂ] 0 :=
          (meromorphic_of_differentiable
            hg).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, hz⟩
        ext w
        have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
        have hc_at := hg.continuous.continuousAt (x := w)
        exact ((hc_at.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          continuousAt_const).mp hnhds).eq_of_nhds)
  have hf_cod : f =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hg_nz] with z hz
    exact (mul_eq_zero.mp (h z)).resolve_right hz
  intro w
  have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hf_cod w
  have hc_at := hf.continuous.continuousAt (x := w)
  exact ((hc_at.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).mp hnhds).eq_of_nhds

/-- The reciprocal of a small function of a transcendental meromorphic function is a small
function. -/
theorem isSmallFunction_inv {f a : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (ha : IsSmallFunction f a) : IsSmallFunction f a⁻¹ := by
  refine ⟨ha.meromorphic.inv, ?_⟩
  set Ka := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
  refine IsSmallError.of_abs_le ?_ (ha.isSmallError.add (IsSmallError.of_const hf_tr Ka))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  rw [abs_of_nonneg (characteristic_nonneg hr1)]
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le ha.meromorphic (R := r))).1
  exact (by linarith : characteristic a⁻¹ ⊤ r ≤ characteristic a ⊤ r + Ka).trans (le_abs_self _)

/-- If `f` is transcendental of finite order and `a` is a small function of `f`, then `a` is also
a small function of `f - a`. -/
theorem isSmallFunction_sub_right {f a : ℂ → ℂ} (hf_tr : IsTranscendental f)
    (hof : IsFiniteNevanlinnaOrder f) (ha_sm : IsSmallFunction f a) :
    IsSmallFunction (f - a) a := by
  have hiff := (isTranscendental_and_isSubnormal_sub_small hf_tr hof.isSubnormal
    ha_sm.meromorphic ha_sm.isSmallError).2.2.2
  exact ⟨ha_sm.meromorphic, (hiff _).mpr ha_sm.isSmallError⟩

/-- If `g` is transcendental, subnormal, and entire with `g ≠ 0`, and an entire function `φ`
satisfies `(Δ_[c])^[n] g z - (Δ_[c])^[m] g z = φ z * g z` for all `z : ℂ`, then `φ` is a small
function of `g`. -/
theorem isSmallFunction_diff_fwdDiff_div {g φ : ℂ → ℂ} (hg_diff : Differentiable ℂ g)
    (hg_tr : IsTranscendental g) (hg_sub : IsSubnormal g) (hg0 : g ≠ 0)
    (hφ_diff : Differentiable ℂ φ) (c : ℂ) (m n : ℕ)
    (heq : ∀ z : ℂ, (Δ_[c])^[n] g z - (Δ_[c])^[m] g z = φ z * g z) :
    IsSmallFunction g φ := by
  have hg_nz : ∀ᶠ z in codiscrete ℂ, g z ≠ 0 :=
    (meromorphic_of_differentiable hg_diff).meromorphicOn.codiscreteWithin_setOfPred_ne_zero
      fun z _ hz ↦ hg0 (by
        have hcod0 : g =ᶠ[codiscrete ℂ] 0 :=
          (meromorphic_of_differentiable
            hg_diff).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, hz⟩
        ext w
        have hnhds := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod0 w
        have hc_at := hg_diff.continuous.continuousAt (x := w)
        exact ((hc_at.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          continuousAt_const).mp hnhds).eq_of_nhds)
  have hφ_cod : φ =ᶠ[codiscrete ℂ]
      (fun z ↦ (Δ_[c])^[n] g z / g z) + (fun z ↦ -((Δ_[c])^[m] g z / g z)) := by
    filter_upwards [hg_nz] with z hz
    simp only [Pi.add_apply]
    rw [← sub_eq_add_neg, ← sub_div, heq z, mul_div_cancel_right₀ _ hz]
  have hm_n := proximity_fwdDiff_iter_div_isSmallError hg_tr hg_sub c n
  have hm_m := proximity_fwdDiff_iter_div_isSmallError hg_tr hg_sub c m
  refine ⟨meromorphic_of_differentiable hφ_diff, ?_⟩
  refine IsSmallError.of_abs_le ?_ ((hm_n.add hm_m).add (IsSmallError.of_const hg_tr (Real.log 2)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  rw [abs_of_nonneg (characteristic_nonneg hr1)]
  have hchar_eq : characteristic φ ⊤ r = proximity φ ⊤ r := by
    change proximity φ ⊤ r + logCounting φ ⊤ r = proximity φ ⊤ r
    rw [logCounting_top_of_differentiable hφ_diff r, add_zero]
  have hprox_eq : proximity φ ⊤ r =
      proximity ((fun z ↦ (Δ_[c])^[n] g z / g z) + fun z ↦ -((Δ_[c])^[m] g z / g z)) ⊤ r :=
    proximity_congr_codiscrete hφ_cod (by linarith)
  have hm_add := proximity_add_top_le
    ((meromorphic_of_differentiable (differentiable_fwdDiff_iter hg_diff c n)).div
      hg_tr.meromorphic)
    (((meromorphic_of_differentiable (differentiable_fwdDiff_iter hg_diff c m)).div
      hg_tr.meromorphic).neg) r
  have hneg_prox : proximity (-(Δ_[c]^[m] g / g)) ⊤ r = proximity (Δ_[c]^[m] g / g) ⊤ r :=
    congrFun (proximity_neg _) r
  rw [hchar_eq, hprox_eq]
  have hle : proximity ((fun z ↦ (Δ_[c])^[n] g z / g z) + fun z ↦ -((Δ_[c])^[m] g z / g z)) ⊤ r ≤
      proximity (fun z ↦ (Δ_[c])^[n] g z / g z) ⊤ r +
        proximity (fun z ↦ (Δ_[c])^[m] g z / g z) ⊤ r + Real.log 2 := by
    change proximity (Δ_[c]^[n] g / g + -(Δ_[c]^[m] g / g)) ⊤ r ≤
      proximity (Δ_[c]^[n] g / g) ⊤ r + proximity (Δ_[c]^[m] g / g) ⊤ r + Real.log 2
    simp only [Pi.add_apply] at hm_add
    linarith [hm_add, hneg_prox]
  exact hle.trans (le_abs_self _)

end Papers.arxiv_1507_08337
