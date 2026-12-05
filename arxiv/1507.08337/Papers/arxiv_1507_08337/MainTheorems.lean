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

public import Papers.arxiv_1507_08337.Theorem1_1

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorems 1.2–1.4 and Corollaries 1.1–1.2 of `arXiv:1507.08337v1`

Formalization of `Theorem 1.2`, `Corollary 1.1`, `Theorem 1.3`, `Corollary 1.2`, and the repaired
`Theorem 1.4` (together with an explicit counterexample to the printed conclusion of `Theorem 1.4`
in `arXiv:1507.08337v1`) of *On The Problem Of Entire Functions That Share a Small Function With
Their Difference Operators* (`arXiv:1507.08337v1`):

* `Papers.arxiv_1507_08337.theorem_1_2` — Theorem 1.2 (`main.tex:289-299, 1057-1081`):
  generalization where `f - a`, `(Δ_[c])^[n] f - b`, `(Δ_[c])^[n + 1] f - b` share `0` CM with
  `b ≠ 0` `c`-periodic and `(Δ_[c])^[m] a = 0` (`1 ≤ m ≤ n`), concluding
  `Δ_[c] f = fun z ↦ f z + b z + Δ_[c] a z - a z`.
* `Papers.arxiv_1507_08337.corollary_1_1` — Corollary 1.1 (`main.tex:319-327`): the `m = 1`
  specialization of Theorem 1.2 for `c`-periodic `a`.
* `Papers.arxiv_1507_08337.theorem_1_3` — Theorem 1.3 (`main.tex:347-353`, `(3.22)–(3.26)`):
  zero-sharing analogue concluding `∃ C ≠ 0, Δ_[c] f = fun z ↦ C * f z`.
* `Papers.arxiv_1507_08337.corollary_1_2` — Corollary 1.2 (`main.tex:376-383`, `(3.27)–(3.28)`):
  if in addition `(Δ_[c])^[m] f z₀ = f z₀ ≠ 0` for some `m ≥ 1` and `z₀ : ℂ`, then
  `(Δ_[c])^[m] f = f`.
* `Papers.arxiv_1507_08337.theorem_1_4_repaired` — repaired Theorem 1.4
  (`main.tex:392-401, 1159-1181`), concluding `Δ_[c] f = fun z ↦ C * f z + Δ_[c] a z - C * a z`.
* `Papers.arxiv_1507_08337.theorem_1_4_printed_counterexample` — explicit counterexample showing
  that the printed conclusion `Δ_[c] f = C * f + Δ_[c] a - a` in `arXiv:1507.08337v1` fails when
  `C ≠ 1` and `a ≠ 0`.

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (`Theorems 1.2–1.4`, `Corollaries 1.1–1.2`,
lines 289–401) and Section 3 (lines 1057–1181, equations `(3.22)–(3.28)`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the missing factor `C` on `- a(z)` in `Theorem 1.4`
of `arXiv:1507.08337v1`.
-/

@[expose] public section

open Filter Function Polynomial Real Set ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Theorem 1.2 and Corollary 1.1 (`main.tex:289-299, 319-327, 1057-1081`) -/

/-- **Theorem 1.2 (`main.tex:289-299, 1057-1081`)**: Let `f` be an entire function of finite order
with `(Δ_[c])^[n] f ≠ 0`, and let `a, b ∈ S(f)` with `b ≠ 0` `c`-periodic entire and
`(Δ_[c])^[m] a = 0` (`1 ≤ m ≤ n`). If `f - a`, `(Δ_[c])^[n] f - b`, and
`(Δ_[c])^[n + 1] f - b` share `0` CM, then `Δ_[c] f = fun z ↦ f z + b z + Δ_[c] a z - a z`.

The compiled statement at `main.tex:291-295` omits `"entire"` on `a(z) ∈ S(f)`, while the paper's
proof (`main.tex:1057-1081`) tacitly assumes `a` is entire so that `g = f + b - a` is entire and
Theorem 1.1 applies (consistent with Remark 1.4 and Corollary 1.1); here `ha_diff` makes this
tacit entireness hypothesis explicit. -/
theorem theorem_1_2 {f a b : ℂ → ℂ} {c : ℂ} {m n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hΔ : (Δ_[c])^[n] f ≠ 0)
    (ha_diff : Differentiable ℂ a) (hb_diff : Differentiable ℂ b)
    (hb0 : b ≠ 0) (hb_per : Function.Periodic b c)
    (ha_sm : IsSmallFunction f a) (hb_sm : IsSmallFunction f b)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (haΔ : (Δ_[c])^[m] a = 0)
    (hsh_n : ShareZeroCM (f - a) ((Δ_[c])^[n] f - b))
    (hsh_n1 : ShareZeroCM (f - a) ((Δ_[c])^[n + 1] f - b)) :
    Δ_[c] f = fun z ↦ f z + b z + Δ_[c] a z - a z := by
  have hn : 1 ≤ n := hm1.trans hmn
  have hnc : ∃ z w : ℂ, f z ≠ f w := nonconst_of_fwdDiff_iter_ne_zero hn hΔ
  have hf_tr : IsTranscendental f := by
    rcases exists_eq_polynomial_eval_or_isTranscendental hf with ⟨p, rfl⟩ | hf_tr
    · exfalso
      obtain ⟨a₀, rfl⟩ := ha_sm.exists_const_of_polynomial ha_diff
      obtain ⟨b₀, rfl⟩ := hb_sm.exists_const_of_polynomial hb_diff
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra hlt
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
        obtain ⟨z, w, hzw⟩ := hnc
        exact hzw (by rw [hC]; simp)
      obtain ⟨q, hq_eq, hq_deg⟩ := exists_poly_fwdDiff_iter_natDegree_lt p c hn hp_deg
      have hp_sub_ne : p - C a₀ ≠ 0 := fun h0 ↦ by
        have hpC := sub_eq_zero.mp h0; rw [hpC, natDegree_C] at hp_deg; omega
      have hsh_poly : ShareZeroCM (p - C a₀).eval (q - C b₀).eval := by
        have h1 : (p - C a₀).eval = p.eval - fun _ ↦ a₀ := funext fun z ↦ by simp
        have h2 : (q - C b₀).eval = (Δ_[c])^[n] p.eval - fun _ ↦ b₀ :=
          funext fun z ↦ by rw [hq_eq]; simp
        rw [h1, h2]; exact hsh_n
      have hdeg_eq := natDegree_eq_of_shareZeroCM_poly hp_sub_ne hsh_poly
      have hd1 : (p - C a₀).natDegree = p.natDegree := by
        rw [sub_eq_add_neg, ← map_neg, natDegree_add_C]
      have hd2 : (q - C b₀).natDegree ≤ q.natDegree := by
        rw [sub_eq_add_neg, ← map_neg, natDegree_add_C]
      omega
    · exact hf_tr
  let g : ℂ → ℂ := f + b - a
  have hg_diff : Differentiable ℂ g := (hf.add hb_diff).sub ha_diff
  have ha_ord := isFiniteNevanlinnaOrder_of_isSmallFunction hf hof ha_diff ha_sm
  have hb_ord := isFiniteNevanlinnaOrder_of_isSmallFunction hf hof hb_diff hb_sm
  have hg_ord : IsFiniteNevanlinnaOrder g :=
    isFiniteNevanlinnaOrder_sub (hf.add hb_diff) ha_diff
      (isFiniteNevanlinnaOrder_add hf hb_diff hof hb_ord) ha_ord
  have hg_eq_sub : g = f - (a - b) := by ext z; simp [g]; ring
  have hs_sm : IsSmallFunction f (a - b) := ha_sm.sub hf_tr hb_sm
  have hb_sm_g : IsSmallFunction g b := by
    rw [hg_eq_sub]
    have hiff := (isTranscendental_and_isSubnormal_sub_small hf_tr hof.isSubnormal
      hs_sm.meromorphic hs_sm.isSmallError).2.2.2
    exact ⟨hb_sm.meromorphic, (hiff _).mpr hb_sm.isSmallError⟩
  have hΔg_n : (Δ_[c])^[n] g = (Δ_[c])^[n] f := by
    simp [g, fwdDiff_iter_sub, fwdDiff_iter_add,
      fwdDiff_iter_eq_zero_of_periodic hb_per hn, fwdDiff_iter_eq_zero_of_le haΔ hmn]
  have hΔg_n1 : (Δ_[c])^[n + 1] g = (Δ_[c])^[n + 1] f := by
    simp [g, fwdDiff_iter_sub, fwdDiff_iter_add,
      fwdDiff_iter_eq_zero_of_periodic hb_per (by omega : 1 ≤ n + 1),
      fwdDiff_iter_eq_zero_of_le haΔ (hmn.trans (Nat.le_succ n))]
  have hgb : g - b = f - a := by ext z; simp [g]; ring
  have hΔg_eq : Δ_[c] g = g :=
    theorem_1_1 hg_diff hg_ord hn (hΔg_n.symm ▸ hΔ) hb_diff hb0 hb_per hb_sm_g
      (by change ShareZeroCM (g - b) ((Δ_[c])^[n] g - b); rw [hgb, hΔg_n]; exact hsh_n)
      (by change ShareZeroCM (g - b) ((Δ_[c])^[n + 1] g - b); rw [hgb, hΔg_n1]; exact hsh_n1)
  ext z
  have hz := congrFun hΔg_eq z
  have hΔg_z : Δ_[c] g z = Δ_[c] f z - Δ_[c] a z := by
    simp only [g, fwdDiff, Pi.sub_apply, Pi.add_apply, hb_per z]; ring
  rw [hΔg_z] at hz
  dsimp only [g] at hz
  simp only [Pi.sub_apply, Pi.add_apply] at hz
  linear_combination hz

/-- **Corollary 1.1 (`main.tex:319-327`)**: Specialization of Theorem 1.2 for `m = 1` when `a` is
`c`-periodic, yielding `Δ_[c] f = fun z ↦ f z + b z - a z`. -/
theorem corollary_1_1 {f a b : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0)
    (ha_diff : Differentiable ℂ a) (hb_diff : Differentiable ℂ b)
    (hb0 : b ≠ 0) (ha_per : Function.Periodic a c) (hb_per : Function.Periodic b c)
    (ha_sm : IsSmallFunction f a) (hb_sm : IsSmallFunction f b)
    (hsh_n : ShareZeroCM (f - a) ((Δ_[c])^[n] f - b))
    (hsh_n1 : ShareZeroCM (f - a) ((Δ_[c])^[n + 1] f - b)) :
    Δ_[c] f = fun z ↦ f z + b z - a z := by
  have haΔ1 : (Δ_[c])^[1] a = 0 := by
    rw [Function.iterate_one]; exact fwdDiff_eq_zero_of_periodic ha_per
  have h := theorem_1_2 hf hof hΔ ha_diff hb_diff hb0 hb_per ha_sm hb_sm le_rfl hn haΔ1
    hsh_n hsh_n1
  rw [h]; ext z
  rw [fwdDiff_eq_zero_of_periodic ha_per]; simp

/-! ### Theorem 1.3 and Corollary 1.2 (`main.tex:347-353, 376-383`, `(3.22)–(3.28)`) -/

/-- **Theorem 1.3 (`main.tex:347-353`, `(3.22)–(3.26)`)**: Let `f` be an entire function of finite
order such that `(Δ_[c])^[n] f ≠ 0` (`1 ≤ n`). If `f`, `(Δ_[c])^[n] f`, and `(Δ_[c])^[n + 1] f`
share `0` CM, then `Δ_[c] f = fun z ↦ C * f z` for some nonzero constant `C : ℂ`. -/
theorem theorem_1_3 {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0)
    (hsh_n : ShareZeroCM f ((Δ_[c])^[n] f))
    (hsh_n1 : ShareZeroCM f ((Δ_[c])^[n + 1] f)) :
    ∃ C : ℂ, C ≠ 0 ∧ Δ_[c] f = fun z ↦ C * f z := by
  obtain ⟨C, hC0, hF⟩ := theorem_F hf hof hn hsh_n hsh_n1
  have hf0 : f ≠ 0 := by
    intro h0; apply hΔ; rw [h0]; exact fwdDiff_iter_eq_zero_of_periodic (fun _ ↦ rfl) hn
  -- Equations `(3.22)` and `(3.23)`.
  obtain ⟨P, hP⟩ := hsh_n.exists_polynomial_cexp_mul hf (differentiable_fwdDiff_iter hf c n)
    hf0 hof (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c n)
  have h323 : ∀ z : ℂ, (Δ_[c])^[n + 1] f z = C * Complex.exp (P.eval z) * f z := fun z ↦ by
    rw [congrFun hF z, hP z]; ring
  -- Equation `(3.24)`: `f(z + i c) = (C + 1)^i * exp(P(z) - P(z + i c)) * f(z)`.
  have hf_step : ∀ z : ℂ,
      f (z + c) = (C + 1) * Complex.exp (P.eval z - P.eval (z + c)) * f z := fun z ↦ by
    have hdiff : (Δ_[c])^[n + 1] f z = (Δ_[c])^[n] f (z + c) - (Δ_[c])^[n] f z := by
      rw [Function.iterate_succ_apply']; rfl
    rw [h323 z, hP (z + c), hP z] at hdiff
    have hlin : Complex.exp (P.eval (z + c)) * f (z + c) =
        (C + 1) * Complex.exp (P.eval z) * f z := by linear_combination -hdiff
    have hmul := congrArg (fun w ↦ Complex.exp (-P.eval (z + c)) * w) hlin
    have hcanc : Complex.exp (-P.eval (z + c)) * Complex.exp (P.eval (z + c)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hsub : Complex.exp (-P.eval (z + c)) * Complex.exp (P.eval z) =
        Complex.exp (P.eval z - P.eval (z + c)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination hmul - f (z + c) * hcanc + (C + 1) * f z * hsub
  have h324 : ∀ (i : ℕ) (z : ℂ), f (z + (i : ℂ) * c) =
      (C + 1) ^ i * Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) * f z := by
    intro i
    induction i with
    | zero => intro z; simp
    | succ i ih =>
      intro z
      have hadd : z + ((i + 1 : ℕ) : ℂ) * c = (z + (i : ℂ) * c) + c := by push_cast; ring
      rw [hadd, hf_step (z + (i : ℂ) * c), ih z, pow_succ]
      have he : Complex.exp (P.eval (z + (i : ℂ) * c) - P.eval (z + (i : ℂ) * c + c)) *
            Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) =
          Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c + c)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (C + 1) ^ i * (C + 1) * f z * he
  -- Equation `(3.25)`: cancel `f ≠ 0`.
  have h325_diff : Differentiable ℂ (fun z ↦
      (∑ i ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (C + 1) ^ i *
          Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) - Complex.exp (P.eval z)) :=
    (Differentiable.fun_sum fun i _ ↦
      (Complex.differentiable_exp.comp
        (P.differentiable.sub
          (P.differentiable.comp (differentiable_id.add_const _)))).const_mul _).sub
      (Complex.differentiable_exp.comp P.differentiable)
  have h325 : ∀ z : ℂ,
      (∑ i ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (C + 1) ^ i *
          Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) = Complex.exp (P.eval z) := by
    have h0 := eq_zero_of_mul_eq_zero_entire h325_diff hf hf0 fun z ↦ by
      have h1 := hP z
      rw [fwdDiff_iter_eq_sum_complex] at h1
      have hsum : ∑ i ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * f (z + (i : ℂ) * c) =
          (∑ i ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (C + 1) ^ i *
              Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) * f z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [h324 i z]; ring
      rw [hsum] at h1
      linear_combination h1
    intro z; exact sub_eq_zero.mp (h0 z)
  -- Compare Nevanlinna orders in `(3.25)` to deduce `P.natDegree = 0`.
  have hP0 : P.natDegree = 0 := by
    have hord_lhs : nevanlinnaOrder (fun z ↦ Complex.exp (P.eval z)) ≤
        ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
      have hfn : (fun z ↦ Complex.exp (P.eval z)) = fun z ↦
          ∑ i ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (C + 1) ^ i *
              Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) := funext fun z ↦ (h325 z).symm
      rw [hfn]
      refine nevanlinnaOrder_finset_sum_le (Finset.range (n + 1)) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      · exact (Meromorphic.const _).mul (meromorphic_of_differentiable
          (Complex.differentiable_exp.comp
            (P.differentiable.sub (P.differentiable.comp (differentiable_id.add_const _)))))
      · have hord_i : nevanlinnaOrder (fun z ↦ Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
          simpa only [add_zero] using nevanlinnaOrder_cexp_polyShift_sub_le P 0 ((i : ℂ) * c)
        have hm_i : Meromorphic (fun z ↦ Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) :=
          meromorphic_of_differentiable (Complex.differentiable_exp.comp
            (P.differentiable.sub (P.differentiable.comp (differentiable_id.add_const _))))
        exact (nevanlinnaOrder_mul_le (Meromorphic.const _) hm_i).trans
          (max_le (nevanlinnaOrder_const_le _ _) hord_i)
    rw [nevanlinnaOrder_cexp_polynomial_eval, Nat.cast_le] at hord_lhs
    omega
  -- Equation `(3.26)`: `exp(P) = C^n`, hence `Δ_c^n f = C^n f` and `C^n Δ_c f = C^{n+1} f`.
  have hPC := Polynomial.eq_C_of_natDegree_eq_zero hP0
  have hPe : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by conv_lhs => rw [hPC]; simp
  have h326 : Complex.exp (P.coeff 0) = C ^ n := by
    have h0 := h325 0
    simp only [hPe, sub_self, Complex.exp_zero, mul_one] at h0
    have hbin := add_pow (C + 1) (-1 : ℂ) n
    rw [show (C + 1 : ℂ) + (-1 : ℂ) = C by ring] at hbin
    rw [← h0, hbin]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hΔn : (Δ_[c])^[n] f = fun z ↦ C ^ n * f z := by
    ext z; rw [hP z, hPe z, h326]
  refine ⟨C, hC0, ?_⟩
  ext z
  have h1 : (Δ_[c])^[n + 1] f z = C ^ n * Δ_[c] f z := by
    have : (Δ_[c])^[n + 1] f = Δ_[c] ((Δ_[c])^[n] f) := Function.iterate_succ_apply' _ n f
    rw [this, hΔn]
    have hmul := fwdDiff_iter_const_mul c (C ^ n) f 1
    simpa [Function.iterate_one] using congrFun hmul z
  have h2 : (Δ_[c])^[n + 1] f z = C ^ n * (C * f z) := by
    rw [congrFun hF z, hΔn]; ring
  exact mul_left_cancel₀ (pow_ne_zero n hC0) (h1.symm.trans h2)

/-- **Corollary 1.2 (`main.tex:376-383`, `(3.27)–(3.28)`)**: Under the hypotheses of Theorem 1.3,
if there exist `m ≥ 1` and `z₀ : ℂ` with `(Δ_[c])^[m] f z₀ = f z₀` and `f z₀ ≠ 0`, then
`(Δ_[c])^[m] f = f`. -/
theorem corollary_1_2 {f : ℂ → ℂ} {c : ℂ} {n m : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0)
    (hsh_n : ShareZeroCM f ((Δ_[c])^[n] f))
    (hsh_n1 : ShareZeroCM f ((Δ_[c])^[n + 1] f))
    (hm : 1 ≤ m) {z₀ : ℂ} (hz₀_eq : (Δ_[c])^[m] f z₀ = f z₀) (hz₀_ne : f z₀ ≠ 0) :
    (Δ_[c])^[m] f = f := by
  obtain ⟨C, _, hΔf⟩ := theorem_1_3 hf hof hn hΔ hsh_n hsh_n1
  have hpow : ∀ k : ℕ, (Δ_[c])^[k] f = fun z ↦ C ^ k * f z := by
    intro k
    induction k with
    | zero => ext z; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmul := fwdDiff_iter_const_mul c (C ^ k) f 1
      rw [Function.iterate_one] at hmul
      rw [hmul, hΔf]; ext z; rw [pow_succ]; ring
  -- Equation `(3.27)` using `m = 1 + (m - 1)`.
  have h327 : (Δ_[c])^[m] f = fun z ↦ C ^ m * f z := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hpow (1 + k)
  -- Equation `(3.28)`: evaluating at `z₀` gives `C ^ m = 1`.
  have hCm : C ^ m = 1 := by
    have h0 := congrFun h327 z₀
    rw [hz₀_eq] at h0
    exact mul_right_cancel₀ hz₀_ne (by linear_combination -h0)
  rw [h327, hCm]; ext z; simp

/-! ### Theorem 1.4 (Repaired) and Counterexample to the Printed Statement -/

/-- **Theorem 1.4 (repaired; `main.tex:392-401, 1159-1181`)**: Let `f` be an entire function of
finite order with `(Δ_[c])^[n] f ≠ 0`, and let `a ∈ S(f)` with `(Δ_[c])^[m] a = 0`
(`1 ≤ m ≤ n`). If `f - a`, `(Δ_[c])^[n] f`, and `(Δ_[c])^[n + 1] f` share `0` CM, then there
exists `C ≠ 0` such that `Δ_[c] f = fun z ↦ C * f z + Δ_[c] a z - C * a z`.

The compiled statement at `main.tex:394-396` omits `"entire"` on `a(z) ∈ S(f)`, while the paper's
proof (`main.tex:1159-1181`) tacitly assumes `a` is entire so that `g = f - a` is entire and
Theorem 1.3 applies; here `ha_diff` makes this tacit entireness hypothesis explicit. See
`theorem_1_4_printed_counterexample` and `README.md` (`## Formalization Notes`) for why the
printed conclusion `C * f + Δ_[c] a - a` in `arXiv:1507.08337v1` is missing the factor `C` on
`- a`. -/
theorem theorem_1_4_repaired {f a : ℂ → ℂ} {c : ℂ} {m n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hΔ : (Δ_[c])^[n] f ≠ 0)
    (ha_diff : Differentiable ℂ a) (ha_sm : IsSmallFunction f a)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (haΔ : (Δ_[c])^[m] a = 0)
    (hsh_n : ShareZeroCM (f - a) ((Δ_[c])^[n] f))
    (hsh_n1 : ShareZeroCM (f - a) ((Δ_[c])^[n + 1] f)) :
    ∃ C : ℂ, C ≠ 0 ∧ Δ_[c] f = fun z ↦ C * f z + Δ_[c] a z - C * a z := by
  have hn : 1 ≤ n := hm1.trans hmn
  let g : ℂ → ℂ := f - a
  have hg_diff : Differentiable ℂ g := hf.sub ha_diff
  have ha_ord := isFiniteNevanlinnaOrder_of_isSmallFunction hf hof ha_diff ha_sm
  have hg_ord : IsFiniteNevanlinnaOrder g := isFiniteNevanlinnaOrder_sub hf ha_diff hof ha_ord
  have hΔg_n : (Δ_[c])^[n] g = (Δ_[c])^[n] f := by
    simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_le haΔ hmn]
  have hΔg_n1 : (Δ_[c])^[n + 1] g = (Δ_[c])^[n + 1] f := by
    simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_le haΔ (hmn.trans (Nat.le_succ n))]
  obtain ⟨C, hC0, hΔg⟩ := theorem_1_3 hg_diff hg_ord hn (hΔg_n.symm ▸ hΔ)
    (hΔg_n.symm ▸ hsh_n) (hΔg_n1.symm ▸ hsh_n1)
  refine ⟨C, hC0, ?_⟩
  ext z
  have hz := congrFun hΔg z
  have hΔg_z : Δ_[c] g z = Δ_[c] f z - Δ_[c] a z := by
    simp only [g, fwdDiff, Pi.sub_apply]; ring
  rw [hΔg_z] at hz
  dsimp only [g] at hz
  simp only [Pi.sub_apply] at hz
  linear_combination hz

/-- **Counterexample to the printed conclusion of Theorem 1.4 (`arXiv:1507.08337v1`)**: With
`f(z) = 2 * exp(z * log 3) + 1`, `a(z) = 1`, `c = 1`, `m = n = 1`, every hypothesis of Theorem 1.4
is satisfied, while `Δ_[1] f z = 2 * f z + Δ_[1] a z - 2 * a z` and there is no `C : ℂ` with
`Δ_[1] f = fun z ↦ C * f z + Δ_[1] a z - a z`. -/
theorem theorem_1_4_printed_counterexample :
    ∃ (f a : ℂ → ℂ) (c : ℂ) (m n : ℕ),
      Differentiable ℂ f ∧ IsFiniteNevanlinnaOrder f ∧ (∃ z w : ℂ, f z ≠ f w) ∧
      (Δ_[c])^[n] f ≠ 0 ∧ Differentiable ℂ a ∧ IsSmallFunction f a ∧
      1 ≤ m ∧ m ≤ n ∧ (Δ_[c])^[m] a = 0 ∧
      ShareZeroCM (f - a) ((Δ_[c])^[n] f) ∧
      ShareZeroCM (f - a) ((Δ_[c])^[n + 1] f) ∧
      (∀ C : ℂ, Δ_[c] f ≠ fun z ↦ C * f z + Δ_[c] a z - a z) := by
  let α : ℂ := (Real.log 3 : ℂ)
  let f : ℂ → ℂ := fun z ↦ 2 * Complex.exp (α * z) + 1
  let a : ℂ → ℂ := fun _ ↦ 1
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hexp_α : Complex.exp α = 3 := by
    dsimp only [α]; rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hf_diff : Differentiable ℂ f :=
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul α)).const_mul 2).add_const 1
  have hP_ord : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z)) = 1 := by
    have heq : (fun z : ℂ ↦ Complex.exp (α * z)) =
        fun z ↦ Complex.exp ((C α * X).eval z) := by ext z; simp
    rw [heq, nevanlinnaOrder_cexp_polynomial_eval, natDegree_C_mul_X _ hα_ne]; simp
  have hof : IsFiniteNevanlinnaOrder f := by
    rw [← nevanlinnaOrder_lt_top_iff]
    have hme := meromorphic_of_differentiable
      (Complex.differentiable_exp.comp (differentiable_id.const_mul α))
    have h1 : nevanlinnaOrder f ≤ 1 :=
      (nevanlinnaOrder_add_le ((Meromorphic.const 2).mul hme) (Meromorphic.const 1)).trans
        (max_le ((nevanlinnaOrder_mul_le (Meromorphic.const 2) hme).trans
          (max_le (nevanlinnaOrder_const_le 2 1) hP_ord.le)) (nevanlinnaOrder_const_le 1 1))
    exact h1.trans_lt ENNReal.one_lt_top
  have hf_tr : IsTranscendental f := by
    rcases exists_eq_polynomial_eval_or_isTranscendental hf_diff with ⟨p, hp⟩ | htr
    · exfalso
      have hord_f : nevanlinnaOrder f = 0 := by rw [hp, nevanlinnaOrder_polynomial_eval]
      have hrew : (fun z : ℂ ↦ Complex.exp (α * z)) = fun z ↦ (1 / 2 : ℂ) * (f z - 1) := by
        ext z; dsimp only [f]; ring
      have hle : nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (α * z)) ≤ 0 := by
        rw [hrew]
        exact (nevanlinnaOrder_mul_le (Meromorphic.const _)
          ((meromorphic_of_differentiable hf_diff).sub (Meromorphic.const 1))).trans
          (max_le (nevanlinnaOrder_const_le _ 0)
            ((nevanlinnaOrder_sub_le (meromorphic_of_differentiable hf_diff)
              (Meromorphic.const 1)).trans (max_le hord_f.le (nevanlinnaOrder_const_le _ 0))))
      rw [hP_ord] at hle
      exact not_lt_of_ge hle zero_lt_one
    · exact htr
  have hΔ1 : Δ_[(1 : ℂ)] f = fun z ↦ 4 * Complex.exp (α * z) := by
    ext z; simp only [fwdDiff, f, mul_add, mul_one, Complex.exp_add, hexp_α]; ring
  have hΔ2 : (Δ_[(1 : ℂ)])^[2] f = fun z ↦ 8 * Complex.exp (α * z) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hΔ1]
    ext z; simp only [fwdDiff, mul_add, mul_one, Complex.exp_add, hexp_α]; ring
  have hfa : f - a = fun z ↦ 2 * Complex.exp (α * z) := by ext z; simp [f, a]
  have horder_nz : ∀ (K : ℂ), K ≠ 0 → ∀ z : ℂ,
      meromorphicOrderAt (fun w : ℂ ↦ K * Complex.exp (α * w)) z = 0 := fun K hK z ↦ by
    have han : AnalyticAt ℂ (fun w : ℂ ↦ K * Complex.exp (α * w)) z :=
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul α)).const_mul K).analyticAt z
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (mul_ne_zero hK
      (Complex.exp_ne_zero _))]
    rfl
  refine ⟨f, a, 1, 1, 1, hf_diff, hof, ?_, ?_, differentiable_const 1,
    IsSmallFunction.const hf_tr 1, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 1, ?_⟩
    simp only [f, mul_zero, Complex.exp_zero, mul_one, hexp_α]
    norm_num
  · intro h0
    have hz := congrFun h0 0
    rw [Function.iterate_one, hΔ1] at hz
    simp only [mul_zero, Complex.exp_zero, mul_one, Pi.zero_apply] at hz
    norm_num at hz
  · rw [Function.iterate_one]; exact fwdDiff_eq_zero_of_periodic fun _ ↦ rfl
  · intro z
    rw [hfa, Function.iterate_one, hΔ1, horder_nz 2 (by norm_num) z, horder_nz 4 (by norm_num) z]
  · intro z
    rw [hfa, hΔ2, horder_nz 2 (by norm_num) z, horder_nz 8 (by norm_num) z]
  · intro C hC
    have h0 := congrFun hC 0
    have h1 := congrFun hC 1
    rw [hΔ1, fwdDiff_eq_zero_of_periodic (f := a) (c := 1) (fun _ ↦ rfl)] at h0 h1
    simp only [f, a, mul_zero, Complex.exp_zero, mul_one, hexp_α, Pi.zero_apply] at h0 h1
    have hcontra : (35 : ℂ) = 39 := by linear_combination 7 * h0 - 3 * h1
    norm_num at hcontra

end Papers.arxiv_1507_08337
