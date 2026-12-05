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

public import Papers.arxiv_1507_08337.Section2Lemmas

/-!
# Theorem 1.1 of `arXiv:1507.08337v1`

Formalization of `Theorem 1.1` of *On The Problem Of Entire Functions That Share a Small Function
With Their Difference Operators* (`arXiv:1507.08337v1`), following Section 3 (`(3.1)–(3.21)`) of
`main.tex`:

* `Papers.arxiv_1507_08337.theorem_1_1` — if `f` is a finite-order entire function with
  `(Δ_[c])^[n] f ≠ 0` (`1 ≤ n`), `a ≠ 0` is a `c`-periodic entire small function of `f`, and
  `f`, `(Δ_[c])^[n] f`, `(Δ_[c])^[n + 1] f` share `a` CM, then `Δ_[c] f = f`.

Also exposes three compact Nevanlinna order-bound helpers used by both `Theorem1_1` and
`MainTheorems`:

* `Papers.arxiv_1507_08337.nevanlinnaOrder_const_le`
* `Papers.arxiv_1507_08337.nevanlinnaOrder_finset_sum_le`
* `Papers.arxiv_1507_08337.nevanlinnaOrder_cexp_polyShift_sub_le`

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (`Theorem 1.1`, lines 248–256) and
Section 3 (`Proof of the Theorem 1.1`, lines 645–1053, equations `(3.1)–(3.21)`).
-/

@[expose] public section

open Filter Function Polynomial Real Set ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Order-Bound Helpers -/

/-- A constant function has Nevanlinna order at most any `B : ℝ≥0∞`. -/
theorem nevanlinnaOrder_const_le (C : ℂ) (B : ℝ≥0∞) :
    nevanlinnaOrder (fun _ : ℂ ↦ C) ≤ B := by
  have : (fun _ : ℂ ↦ C) = (Polynomial.C C).eval := funext fun _ ↦ by simp
  rw [this, nevanlinnaOrder_polynomial_eval]
  exact zero_le

/-- A finite sum of meromorphic functions of order at most `B` has order at most `B`. -/
theorem nevanlinnaOrder_finset_sum_le {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ} {B : ℝ≥0∞}
    (hm : ∀ i ∈ s, Meromorphic (F i))
    (hord : ∀ i ∈ s, nevanlinnaOrder (F i) ≤ B) :
    nevanlinnaOrder (fun z ↦ ∑ i ∈ s, F i z) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using nevanlinnaOrder_const_le 0 B
  | insert a s ha ih =>
    have hrew : (fun z ↦ ∑ i ∈ insert a s, F i z) = F a + fun z ↦ ∑ i ∈ s, F i z := by
      ext z; simp [Finset.sum_insert ha]
    have hms : Meromorphic (fun z ↦ ∑ i ∈ s, F i z) :=
      Meromorphic.fun_sum fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
    rw [hrew]
    exact (nevanlinnaOrder_add_le (hm a (Finset.mem_insert_self a s)) hms).trans
      (max_le (hord a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hord i (Finset.mem_insert_of_mem hi))))

/-- For any polynomial `P : ℂ[X]` and shifts `u, v : ℂ`, the entire function
`z ↦ exp(P(z + u) - P(z + v))` has Nevanlinna order at most `P.natDegree - 1`. -/
theorem nevanlinnaOrder_cexp_polyShift_sub_le (P : ℂ[X]) (u v : ℂ) :
    nevanlinnaOrder (fun z ↦ Complex.exp (P.eval (z + u) - P.eval (z + v))) ≤
      ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
  have heq : (fun z ↦ Complex.exp (P.eval (z + u) - P.eval (z + v))) =
      fun z ↦ Complex.exp ((polyShift P u - polyShift P v).eval z) := by
    ext z; simp
  rw [heq, nevanlinnaOrder_cexp_polynomial_eval]
  have hshift : polyShift P u - polyShift P v = polyShift (polyShift P (u - v) - P) v := by
    apply Polynomial.funext; intro z
    simp only [eval_sub, eval_polyShift]
    rw [show z + v + (u - v) = z + u by ring]
  rw [hshift, natDegree_polyShift]
  exact Nat.cast_le.mpr (polyShift_sub_natDegree_le P (u - v))

/-! ### Theorem 1.1 (`main.tex:248-256`, `(3.1)–(3.21)`) -/

/-- **Theorem 1.1 (`main.tex:248-256`, `(3.1)–(3.21)`)**: Let `f` be an entire function of finite
order such that `(Δ_[c])^[n] f ≠ 0` (`1 ≤ n`), and let `a ≠ 0` be a `c`-periodic entire small
function of `f`. If `f`, `(Δ_[c])^[n] f`, and `(Δ_[c])^[n + 1] f` share `a` CM, then
`Δ_[c] f = f`. -/
theorem theorem_1_1 {f a : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hn : 1 ≤ n) (hΔ : (Δ_[c])^[n] f ≠ 0)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a)
    (hsh_n : ShareCM f ((Δ_[c])^[n] f) a)
    (hsh_n1 : ShareCM f ((Δ_[c])^[n + 1] f) a) :
    Δ_[c] f = f := by
  have hc : c ≠ 0 := step_ne_zero_of_fwdDiff_iter_ne_zero hn hΔ
  have hnp : ¬ Function.Periodic f c := not_periodic_of_fwdDiff_iter_ne_zero hn hΔ
  have hnc : ∃ z w : ℂ, f z ≠ f w := nonconst_of_fwdDiff_iter_ne_zero hn hΔ
  have hE : (Δ_[c])^[n + 1] f = (Δ_[c])^[n] f :=
    theorem_E hf hof hnc ha_diff ha0 ha_per ha_sm hn hsh_n hsh_n1
  by_contra hne
  let g : ℂ → ℂ := f - a
  have hg_diff : Differentiable ℂ g := hf.sub ha_diff
  have ha_ord := isFiniteNevanlinnaOrder_of_isSmallFunction hf hof ha_diff ha_sm
  have hg_ord := isFiniteNevanlinnaOrder_sub hf ha_diff hof ha_ord
  have hg0 : g ≠ 0 := sub_small_ne_zero hf hnc ha_diff ha_sm
  -- Equations `(3.1)` and `(3.2)`: `(Δ_c^n f - a) = exp(P) * (f - a) = (Δ_c^{n+1} f - a)`.
  obtain ⟨P, hP⟩ := hsh_n.exists_polynomial_cexp_mul hg_diff
    ((differentiable_fwdDiff_iter hf c n).sub ha_diff) hg0 hg_ord
    (isFiniteNevanlinnaOrder_sub (differentiable_fwdDiff_iter hf c n) ha_diff
      (isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c n) ha_ord)
  have hP1 : ∀ z : ℂ, (Δ_[c])^[n + 1] f z - a z = Complex.exp (P.eval z) * g z := fun z ↦ by
    rw [hE]; exact hP z
  -- Shared reduction `(3.19)–(3.21)` for both Case 1(ii)(B) and Case 2: if `exp ∘ P` is
  -- `c`-periodic, then `Δ_c^2 f = Δ_c f`, so `f, Δ_c f, Δ_c^2 f` share `a` CM and Lemma 2.4 gives
  -- `Δ_c f = f`, contradicting `hne`.
  have contradict_of_cexp_periodic :
      Function.Periodic (fun z : ℂ ↦ Complex.exp (P.eval z)) c → False := by
    intro hexp_per
    have h319 : (Δ_[c])^[n] f = fun z ↦ Complex.exp (P.eval z) * (f z - a z) + a z := by
      ext z; have := hP z; dsimp only [g] at this; simp only [Pi.sub_apply] at this
      linear_combination this
    have h320 : ∀ z : ℂ, (Δ_[c])^[n + 1] f z = Complex.exp (P.eval z) * Δ_[c] f z := by
      intro z
      have h1 : (Δ_[c])^[n + 1] f = Δ_[c] ((Δ_[c])^[n] f) := Function.iterate_succ_apply' _ n f
      rw [h1, h319]
      have hadd : Δ_[c] (fun w ↦ Complex.exp (P.eval w) * (f w - a w) + a w) =
          Δ_[c] (fun w ↦ Complex.exp (P.eval w) * (f w - a w)) + Δ_[c] a :=
        fwdDiff_add c _ _
      have hmul : Δ_[c] (fun w ↦ Complex.exp (P.eval w) * (f w - a w)) =
          fun w ↦ Complex.exp (P.eval w) * Δ_[c] (fun t ↦ f t - a t) w :=
        fwdDiff_mul_of_periodic_left hexp_per
      have hfa : Δ_[c] (fun t ↦ f t - a t) = Δ_[c] f := by
        ext w; simp only [fwdDiff, ha_per w]; ring
      rw [hadd, hmul, hfa, fwdDiff_eq_zero_of_periodic ha_per, add_zero]
    have hΔf_eq : Δ_[c] f = fun z ↦ (f z - a z) + a z * Complex.exp (-P.eval z) := by
      ext z
      have hcomb : Complex.exp (P.eval z) * Δ_[c] f z =
          Complex.exp (P.eval z) * (f z - a z) + a z := by
        rw [← h320 z]; have := hP1 z; dsimp only [g] at this; simp only [Pi.sub_apply] at this
        linear_combination this
      have hmul := congrArg (fun w ↦ Complex.exp (-P.eval z) * w) hcomb
      have hcanc : Complex.exp (-P.eval z) * Complex.exp (P.eval z) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination hmul + (f z - a z - Δ_[c] f z) * hcanc
    have hsq : (Δ_[c])^[2] f = Δ_[c] f := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      conv_lhs => rw [hΔf_eq]
      ext z
      have hper_z : Complex.exp (P.eval (z + c)) = Complex.exp (P.eval z) := hexp_per z
      have hexp_neg_per : Complex.exp (-P.eval (z + c)) = Complex.exp (-P.eval z) := by
        rw [Complex.exp_neg, Complex.exp_neg, hper_z]
      simp only [fwdDiff, ha_per z, hexp_neg_per]; ring
    have hΔn_eq : (Δ_[c])^[n] f = Δ_[c] f := fwdDiff_iter_eq_fwdDiff_of_sq_eq hsq hn
    have hsh₁ : ShareCM f (Δ_[c] f) a := hΔn_eq ▸ hsh_n
    have hsh₂ : ShareCM f ((Δ_[c])^[2] f) a := hsq.symm ▸ hsh₁
    exact hne (lemma_2_4 hf hof hnp ha_diff ha0 ha_per ha_sm hsh₁ hsh₂)
  -- Case split: Case 2 (`P` constant) vs Case 1 (`P` nonconstant).
  by_cases hP0 : P.natDegree = 0
  · -- Case 2 (`main.tex:1022-1053`, `(3.21)`): `P` is constant.
    have hPC := Polynomial.eq_C_of_natDegree_eq_zero hP0
    exact contradict_of_cexp_periodic fun z ↦ by dsimp only; rw [hPC]; simp
  · -- Case 1 (`main.tex:662-1020`, `(3.3)–(3.20)`): `P` is nonconstant (`1 ≤ P.natDegree`).
    have hP_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP0
    have ha_shift : ∀ (i : ℕ) (z : ℂ), a (z + (i : ℂ) * c) = a z := fun i ↦ by
      induction i with
      | zero => intro z; simp
      | succ i ih =>
        intro z
        rw [show z + ((i + 1 : ℕ) : ℂ) * c = (z + (i : ℂ) * c) + c by push_cast; ring,
          ha_per, ih]
    have h33 : ∀ z : ℂ, (Δ_[c])^[n] g z = Complex.exp (P.eval z) * g z + a z := fun z ↦ by
      have hΔg : (Δ_[c])^[n] g = (Δ_[c])^[n] f := by
        simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_periodic ha_per hn]
      rw [hΔg]; have := hP z; simp only [Pi.sub_apply] at this; linear_combination this
    have h34 : ∀ z : ℂ, (Δ_[c])^[n + 1] g z = Complex.exp (P.eval z) * g z + a z := fun z ↦ by
      have hΔg : (Δ_[c])^[n + 1] g = (Δ_[c])^[n + 1] f := by
        simp [g, fwdDiff_iter_sub, fwdDiff_iter_eq_zero_of_periodic ha_per (by omega : 1 ≤ n + 1)]
      rw [hΔg]; linear_combination hP1 z
    -- Step recurrence and `(3.5)` by induction on `i : ℕ`.
    have hg_step : ∀ z : ℂ, g (z + c) =
        2 * Complex.exp (P.eval z - P.eval (z + c)) * g z +
          a z * Complex.exp (-P.eval (z + c)) := fun z ↦ by
      have hdiff : (Δ_[c])^[n + 1] g z = (Δ_[c])^[n] g (z + c) - (Δ_[c])^[n] g z := by
        rw [Function.iterate_succ_apply']; rfl
      rw [h34 z, h33 (z + c), h33 z, ha_per z] at hdiff
      have hlin : Complex.exp (P.eval (z + c)) * g (z + c) =
          2 * Complex.exp (P.eval z) * g z + a z := by linear_combination -hdiff
      have hmul := congrArg (fun w ↦ Complex.exp (-P.eval (z + c)) * w) hlin
      have hcanc : Complex.exp (-P.eval (z + c)) * Complex.exp (P.eval (z + c)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have hsub : Complex.exp (-P.eval (z + c)) * Complex.exp (P.eval z) =
          Complex.exp (P.eval z - P.eval (z + c)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination hmul - g (z + c) * hcanc + 2 * g z * hsub
    have h35 : ∀ (i : ℕ) (z : ℂ), g (z + (i : ℂ) * c) =
        (2 : ℂ) ^ i * Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) * g z +
          a z * ((2 : ℂ) ^ i - 1) * Complex.exp (-P.eval (z + (i : ℂ) * c)) := by
      intro i
      induction i with
      | zero => intro z; simp
      | succ i ih =>
        intro z
        have hadd : z + ((i + 1 : ℕ) : ℂ) * c = (z + (i : ℂ) * c) + c := by push_cast; ring
        rw [hadd, hg_step (z + (i : ℂ) * c), ih z, ha_shift i z, pow_succ]
        have he1 : Complex.exp (P.eval (z + (i : ℂ) * c) - P.eval (z + (i : ℂ) * c + c)) *
              Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) =
            Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c + c)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have he2 : Complex.exp (P.eval (z + (i : ℂ) * c) - P.eval (z + (i : ℂ) * c + c)) *
              Complex.exp (-P.eval (z + (i : ℂ) * c)) =
            Complex.exp (-P.eval (z + (i : ℂ) * c + c)) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination 2 * (2 : ℂ) ^ i * g z * he1 +
          2 * a z * ((2 : ℂ) ^ i - 1) * he2
    -- Coefficients `A_k`, `B_k` (`(3.6)–(3.10)`).
    let A : ℕ → ℂ → ℂ := fun k z ↦
      (∑ i ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i *
          Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) - Complex.exp (P.eval z)
    let B : ℕ → ℂ → ℂ := fun k z ↦
      a z * ((∑ i ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * ((2 : ℂ) ^ i - 1) *
          Complex.exp (-P.eval (z + (i : ℂ) * c))) - 1)
    have hAB_eq : ∀ (k : ℕ) (z : ℂ),
        (Δ_[c])^[k] g z - (Complex.exp (P.eval z) * g z + a z) = A k z * g z + B k z := by
      intro k z
      rw [fwdDiff_iter_eq_sum_complex]
      have hsplit : ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * g (z + (i : ℂ) * c) =
          (∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i *
              Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) * g z +
          a z * ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * ((2 : ℂ) ^ i - 1) *
              Complex.exp (-P.eval (z + (i : ℂ) * c)) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [h35 i z]; ring
      rw [hsplit]; dsimp only [A, B]; ring
    have h36 : ∀ z : ℂ, A n z * g z + B n z = 0 := fun z ↦ by
      rw [← hAB_eq n z, h33 z, sub_self]
    have h37 : ∀ z : ℂ, A (n + 1) z * g z + B (n + 1) z = 0 := fun z ↦ by
      rw [← hAB_eq (n + 1) z, h34 z, sub_self]
    have h38 : ∀ z : ℂ, A n z * B (n + 1) z - A (n + 1) z * B n z = 0 := fun z ↦ by
      linear_combination A n z * h37 z - A (n + 1) z * h36 z
    -- Identities `(3.9)` and `(3.10)` expressing `B_k` in terms of `A_k` and `Δ_c^k (e^{-P})`.
    let Eneg : ℂ → ℂ := fun z ↦ Complex.exp (-P.eval z)
    have hEneg_diff : Differentiable ℂ Eneg := Complex.differentiable_exp.comp P.differentiable.neg
    have hB_rel : ∀ (k : ℕ) (z : ℂ),
        B k z = a z * (Eneg z * A k z - (Δ_[c])^[k] Eneg z) := by
      intro k z
      dsimp only [B, A, Eneg]
      rw [fwdDiff_iter_eq_sum_complex]
      have hmul : Complex.exp (-P.eval z) *
            ((∑ i ∈ Finset.range (k + 1),
              ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i *
                Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c))) - Complex.exp (P.eval z)) =
          (∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i *
              Complex.exp (-P.eval (z + (i : ℂ) * c))) - 1 := by
        rw [mul_sub, Finset.mul_sum]
        have h1 : Complex.exp (-P.eval z) * Complex.exp (P.eval z) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2 : Complex.exp (-P.eval z) * Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) =
            Complex.exp (-P.eval (z + (i : ℂ) * c)) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i * h2
      rw [hmul]
      congr 1
      have hsub : (∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i *
              Complex.exp (-P.eval (z + (i : ℂ) * c))) -
          (∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) *
              Complex.exp (-P.eval (z + (i : ℂ) * c))) =
          ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * ((2 : ℂ) ^ i - 1) *
              Complex.exp (-P.eval (z + (i : ℂ) * c)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination -hsub
    have hA_diff : ∀ k : ℕ, Differentiable ℂ (A k) := fun k ↦
      (Differentiable.fun_sum fun i _ ↦
        (Complex.differentiable_exp.comp
          (P.differentiable.sub
            (P.differentiable.comp (differentiable_id.add_const _)))).const_mul _).sub
        (Complex.differentiable_exp.comp P.differentiable)
    have hAD_eq : ∀ z : ℂ,
        A (n + 1) z * (Δ_[c])^[n] Eneg z - A n z * (Δ_[c])^[n + 1] Eneg z = 0 :=
      eq_zero_of_mul_eq_zero_entire
        (((hA_diff (n + 1)).mul (differentiable_fwdDiff_iter hEneg_diff c n)).sub
          ((hA_diff n).mul (differentiable_fwdDiff_iter hEneg_diff c (n + 1)))) ha_diff ha0
        fun z ↦ by
          have h := h38 z
          rw [hB_rel (n + 1) z, hB_rel n z] at h
          linear_combination h
    -- Equations `(3.11)–(3.14)`: linear difference equation for `Eneg = exp(-P)`.
    let α : ℕ → ℂ → ℂ := fun i z ↦
      (-1 : ℂ) ^ (n + 1 - i) * (2 : ℂ) ^ i *
        Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) - P.eval (z + (i : ℂ) * c))
    let α_rhs : ℂ → ℂ := fun z ↦
      Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
        (Δ_[c])^[n] (fun w ↦ 2 * Eneg w - Eneg (w + c)) z
    let M : ℂ → ℂ := fun z ↦
      (∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℂ) * α i z) + (2 : ℂ) ^ (n + 1)
    let N : ℂ → ℂ := fun z ↦
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * α i z
    have h312 : ∀ z : ℂ, M z * (Δ_[c])^[n] Eneg z + N z * (Δ_[c])^[n + 1] Eneg z = α_rhs z := by
      intro z
      have hmul := congrArg
        (fun w ↦ Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) * (Eneg z * w)) (hAD_eq z)
      rw [mul_zero, mul_zero] at hmul
      have hEA : ∀ k : ℕ, Eneg z * A k z =
          (∑ i ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i *
              Complex.exp (-P.eval (z + (i : ℂ) * c))) - 1 := fun k ↦ by
        dsimp only [Eneg, A]
        rw [mul_sub, Finset.mul_sum]
        have h1 : Complex.exp (-P.eval z) * Complex.exp (P.eval z) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        rw [h1]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2 : Complex.exp (-P.eval z) * Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) =
            Complex.exp (-P.eval (z + (i : ℂ) * c)) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) * (2 : ℂ) ^ i * h2
      have hEA_n1 : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) * (Eneg z * A (n + 1) z) =
          M z - Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) := by
        rw [hEA (n + 1), mul_sub, mul_one, Finset.sum_range_succ, mul_add]
        have hlast : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
            (((-1 : ℂ) ^ (n + 1 - (n + 1)) * ((n + 1).choose (n + 1) : ℂ)) *
              (2 : ℂ) ^ (n + 1) * Complex.exp (-P.eval (z + ((n + 1 : ℕ) : ℂ) * c))) =
            (2 : ℂ) ^ (n + 1) := by
          rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]
          have h1 : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
              Complex.exp (-P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) = 1 := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          linear_combination (2 : ℂ) ^ (n + 1) * h1
        have hsum : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
            ∑ i ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n + 1 - i) * ((n + 1).choose i : ℂ)) * (2 : ℂ) ^ i *
                Complex.exp (-P.eval (z + (i : ℂ) * c)) =
            ∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℂ) * α i z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [α]
          have h2 : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
              Complex.exp (-P.eval (z + (i : ℂ) * c)) =
            Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) - P.eval (z + (i : ℂ) * c)) := by
            rw [← Complex.exp_add, sub_eq_add_neg]
          linear_combination ((-1 : ℂ) ^ (n + 1 - i) * ((n + 1).choose i : ℂ)) * (2 : ℂ) ^ i * h2
        rw [hlast, hsum]
      have hEA_n : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) * (Eneg z * A n z) =
          -N z - Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) := by
        rw [hEA n, mul_sub, mul_one]
        have hsum : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
            ∑ i ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (2 : ℂ) ^ i *
                Complex.exp (-P.eval (z + (i : ℂ) * c)) = -N z := by
          dsimp only [N]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : (-1 : ℂ) ^ (n + 1 - i) = -((-1 : ℂ) ^ (n - i)) := by
            rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
          dsimp only [α]
          have h2 : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
              Complex.exp (-P.eval (z + (i : ℂ) * c)) =
            Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) - P.eval (z + (i : ℂ) * c)) := by
            rw [← Complex.exp_add, sub_eq_add_neg]
          rw [hpow]
          linear_combination ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (2 : ℂ) ^ i * h2
        rw [hsum]
      have hΔ_rhs : (Δ_[c])^[n] Eneg z - (Δ_[c])^[n + 1] Eneg z =
          (Δ_[c])^[n] (fun w ↦ 2 * Eneg w - Eneg (w + c)) z := by
        have hfn : (fun w ↦ 2 * Eneg w - Eneg (w + c)) = Eneg - Δ_[c] Eneg := by
          ext w; simp [fwdDiff]; ring
        rw [hfn, fwdDiff_iter_sub, Function.iterate_succ_apply]; rfl
      dsimp only [α_rhs]
      rw [← hΔ_rhs]
      have hmul' :
          (Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) * (Eneg z * A (n + 1) z)) *
              (Δ_[c])^[n] Eneg z -
            (Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) * (Eneg z * A n z)) *
              (Δ_[c])^[n + 1] Eneg z = 0 := by
        linear_combination hmul
      rw [hEA_n1, hEA_n] at hmul'
      linear_combination hmul'
    -- Rewrite `(3.12)` in standard linear difference form `(3.14)`.
    let coeff_a : Fin (n + 2) → ℂ → ℂ := fun j z ↦
      if j.val ≤ n then
        ((n.choose j.val : ℂ) * M z - ((n + 1).choose j.val : ℂ) * N z) *
          (-1 : ℂ) ^ (n - j.val)
      else N z
    let shift_c : Fin (n + 2) → ℂ := fun j ↦ (j.val : ℂ) * c
    have h314 : ∀ z : ℂ,
        (∑ j : Fin (n + 2), coeff_a j z * Eneg (z + shift_c j)) = α_rhs z := by
      intro z
      rw [← h312 z, fwdDiff_iter_eq_sum_complex, fwdDiff_iter_eq_sum_complex,
        Finset.sum_range_succ (n := n + 1), mul_add, ← add_assoc, Fin.sum_univ_castSucc]
      have hlast : coeff_a (Fin.last (n + 1)) z * Eneg (z + shift_c (Fin.last (n + 1))) =
          N z * (((-1 : ℂ) ^ (n + 1 - (n + 1)) * ((n + 1).choose (n + 1) : ℂ)) *
            Eneg (z + ((n + 1 : ℕ) : ℂ) * c)) := by
        simp [coeff_a, shift_c]
      rw [hlast]
      congr 1
      have hcast : ∑ j : Fin (n + 1), coeff_a j.castSucc z * Eneg (z + shift_c j.castSucc) =
          ∑ k ∈ Finset.range (n + 1),
            (if k ≤ n then
              ((n.choose k : ℂ) * M z - ((n + 1).choose k : ℂ) * N z) * (-1 : ℂ) ^ (n - k)
            else N z) * Eneg (z + (k : ℂ) * c) := by
        simp only [coeff_a, shift_c, Fin.val_castSucc]
        exact Fin.sum_univ_eq_sum_range (fun k ↦
          (if k ≤ n then
            ((n.choose k : ℂ) * M z - ((n + 1).choose k : ℂ) * N z) * (-1 : ℂ) ^ (n - k)
          else N z) * Eneg (z + (k : ℂ) * c)) (n + 1)
      rw [hcast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (-1 : ℂ) ^ (n + 1 - k) = -((-1 : ℂ) ^ (n - k)) := by
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
      simp only [hkn, ↓reduceIte, hpow]
      ring
    -- Order bounds `(3.15)`: all `coeff_a j` and `α_rhs` have order `≤ deg P - 1 < deg P`.
    have hα_diff : ∀ i : ℕ, Differentiable ℂ (α i) := fun i ↦
      (Complex.differentiable_exp.comp
        ((P.differentiable.comp (differentiable_id.add_const _)).sub
          (P.differentiable.comp (differentiable_id.add_const _)))).const_mul _
    have hα_ord : ∀ i : ℕ, nevanlinnaOrder (α i) ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := fun i ↦
      (nevanlinnaOrder_mul_le (Meromorphic.const _)
        (meromorphic_of_differentiable (Complex.differentiable_exp.comp
          ((P.differentiable.comp (differentiable_id.add_const _)).sub
            (P.differentiable.comp (differentiable_id.add_const _)))))).trans
        (max_le (nevanlinnaOrder_const_le _ _)
          (nevanlinnaOrder_cexp_polyShift_sub_le P (((n + 1 : ℕ) : ℂ) * c) ((i : ℂ) * c)))
    have hM_diff : Differentiable ℂ M :=
      (Differentiable.fun_sum fun i _ ↦ (hα_diff i).const_mul _).add_const _
    have hN_diff : Differentiable ℂ N :=
      Differentiable.fun_sum fun i _ ↦ (hα_diff i).const_mul _
    have hM_ord : nevanlinnaOrder M ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
      have hs : nevanlinnaOrder (fun z ↦ ∑ i ∈ Finset.range (n + 1),
            ((n + 1).choose i : ℂ) * α i z) ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
        nevanlinnaOrder_finset_sum_le (Finset.range (n + 1))
          (fun i _ ↦ (Meromorphic.const _).mul (meromorphic_of_differentiable (hα_diff i)))
          (fun i _ ↦ (nevanlinnaOrder_mul_le (Meromorphic.const _)
            (meromorphic_of_differentiable (hα_diff i))).trans
            (max_le (nevanlinnaOrder_const_le _ _) (hα_ord i)))
      exact (nevanlinnaOrder_add_le
        (Meromorphic.fun_sum fun i _ ↦ (Meromorphic.const _).mul
          (meromorphic_of_differentiable (hα_diff i)))
        (Meromorphic.const _)).trans (max_le hs (nevanlinnaOrder_const_le _ _))
    have hN_ord : nevanlinnaOrder N ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
      nevanlinnaOrder_finset_sum_le (Finset.range (n + 1))
        (fun i _ ↦ (Meromorphic.const _).mul (meromorphic_of_differentiable (hα_diff i)))
        (fun i _ ↦ (nevanlinnaOrder_mul_le (Meromorphic.const _)
          (meromorphic_of_differentiable (hα_diff i))).trans
          (max_le (nevanlinnaOrder_const_le _ _) (hα_ord i)))
    have ha_mero : ∀ j : Fin (n + 2), Meromorphic (coeff_a j) := fun j ↦ by
      by_cases hj : j.val ≤ n
      · have hfn : coeff_a j = fun z ↦
            (((n.choose j.val : ℂ) * M z - ((n + 1).choose j.val : ℂ) * N z) *
              (-1 : ℂ) ^ (n - j.val)) := by ext z; simp [coeff_a, hj]
        rw [hfn]
        exact (((Meromorphic.const _).mul (meromorphic_of_differentiable hM_diff)).sub
          ((Meromorphic.const _).mul (meromorphic_of_differentiable hN_diff))).mul
          (Meromorphic.const _)
      · have hfn : coeff_a j = N := by ext z; simp [coeff_a, hj]
        rw [hfn]; exact meromorphic_of_differentiable hN_diff
    have ha_ord_le : ∀ j : Fin (n + 2),
        nevanlinnaOrder (coeff_a j) ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := fun j ↦ by
      by_cases hj : j.val ≤ n
      · have hfn : coeff_a j = fun z ↦
            (((n.choose j.val : ℂ) * M z - ((n + 1).choose j.val : ℂ) * N z) *
              (-1 : ℂ) ^ (n - j.val)) := by ext z; simp [coeff_a, hj]
        rw [hfn]
        have hm1 : nevanlinnaOrder (fun z ↦ (n.choose j.val : ℂ) * M z) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
          (nevanlinnaOrder_mul_le (Meromorphic.const _)
            (meromorphic_of_differentiable hM_diff)).trans
            (max_le (nevanlinnaOrder_const_le _ _) hM_ord)
        have hm2 : nevanlinnaOrder (fun z ↦ ((n + 1).choose j.val : ℂ) * N z) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
          (nevanlinnaOrder_mul_le (Meromorphic.const _)
            (meromorphic_of_differentiable hN_diff)).trans
            (max_le (nevanlinnaOrder_const_le _ _) hN_ord)
        have hsub : nevanlinnaOrder (fun z ↦
              (n.choose j.val : ℂ) * M z - ((n + 1).choose j.val : ℂ) * N z) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
          (nevanlinnaOrder_sub_le
            ((Meromorphic.const _).mul (meromorphic_of_differentiable hM_diff))
            ((Meromorphic.const _).mul (meromorphic_of_differentiable hN_diff))).trans
            (max_le hm1 hm2)
        exact (nevanlinnaOrder_mul_le
          (((Meromorphic.const _).mul (meromorphic_of_differentiable hM_diff)).sub
            ((Meromorphic.const _).mul (meromorphic_of_differentiable hN_diff)))
          (Meromorphic.const _)).trans (max_le hsub (nevanlinnaOrder_const_le _ _))
      · have hfn : coeff_a j = N := by ext z; simp [coeff_a, hj]
        rw [hfn]; exact hN_ord
    have hα_rhs_diff : Differentiable ℂ α_rhs :=
      (Complex.differentiable_exp.comp
        (P.differentiable.comp (differentiable_id.add_const _))).mul
        (differentiable_fwdDiff_iter
          ((hEneg_diff.const_mul 2).sub (hEneg_diff.comp (differentiable_id.add_const c))) c n)
    have hα_rhs_ord : nevanlinnaOrder α_rhs ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
      have hexp : α_rhs = fun z ↦ ∑ i ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) *
            (2 * Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) - P.eval (z + (i : ℂ) * c)) -
              Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) -
                P.eval (z + ((i + 1 : ℕ) : ℂ) * c)))) := by
        ext z
        dsimp only [α_rhs]
        rw [fwdDiff_iter_eq_sum_complex, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Eneg]
        have h1 : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
            Complex.exp (-P.eval (z + (i : ℂ) * c)) =
            Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) - P.eval (z + (i : ℂ) * c)) := by
          rw [← Complex.exp_add, sub_eq_add_neg]
        have h2 : Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c)) *
            Complex.exp (-P.eval (z + (i : ℂ) * c + c)) =
            Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) -
              P.eval (z + ((i + 1 : ℕ) : ℂ) * c)) := by
          rw [← Complex.exp_add, show z + (i : ℂ) * c + c = z + ((i + 1 : ℕ) : ℂ) * c by
            push_cast; ring, sub_eq_add_neg]
        linear_combination ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (2 * h1 - h2)
      rw [hexp]
      refine nevanlinnaOrder_finset_sum_le (Finset.range (n + 1)) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      · exact (Meromorphic.const _).mul (((Meromorphic.const 2).mul
          (meromorphic_of_differentiable (Complex.differentiable_exp.comp
            ((P.differentiable.comp (differentiable_id.add_const _)).sub
              (P.differentiable.comp (differentiable_id.add_const _)))))).sub
          (meromorphic_of_differentiable (Complex.differentiable_exp.comp
            ((P.differentiable.comp (differentiable_id.add_const _)).sub
              (P.differentiable.comp (differentiable_id.add_const _))))))
      · have h1 := nevanlinnaOrder_cexp_polyShift_sub_le P (((n + 1 : ℕ) : ℂ) * c) ((i : ℂ) * c)
        have h2 := nevanlinnaOrder_cexp_polyShift_sub_le P (((n + 1 : ℕ) : ℂ) * c)
          (((i + 1 : ℕ) : ℂ) * c)
        have hm1 : Meromorphic (fun z ↦
            Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) - P.eval (z + (i : ℂ) * c))) :=
          meromorphic_of_differentiable (Complex.differentiable_exp.comp
            ((P.differentiable.comp (differentiable_id.add_const (((n + 1 : ℕ) : ℂ) * c))).sub
              (P.differentiable.comp (differentiable_id.add_const ((i : ℂ) * c)))))
        have hm2 : Meromorphic (fun z ↦
            Complex.exp (P.eval (z + ((n + 1 : ℕ) : ℂ) * c) -
              P.eval (z + ((i + 1 : ℕ) : ℂ) * c))) :=
          meromorphic_of_differentiable (Complex.differentiable_exp.comp
            ((P.differentiable.comp (differentiable_id.add_const (((n + 1 : ℕ) : ℂ) * c))).sub
              (P.differentiable.comp (differentiable_id.add_const (((i + 1 : ℕ) : ℂ) * c)))))
        exact (nevanlinnaOrder_mul_le (Meromorphic.const _)
          (((Meromorphic.const 2).mul hm1).sub hm2)).trans
          (max_le (nevanlinnaOrder_const_le _ _)
            ((nevanlinnaOrder_sub_le ((Meromorphic.const 2).mul hm1) hm2).trans
              (max_le ((nevanlinnaOrder_mul_le (Meromorphic.const 2) hm1).trans
                (max_le (nevanlinnaOrder_const_le _ _) h1)) h2)))
    -- Prove `α_rhs ≠ 0` in Subcase (i) (`deg P > 1`, via Lemma 2.3) and Subcase (ii) (`deg P = 1`).
    have hα_rhs_ne : α_rhs ≠ 0 := by
      intro hα0
      have hΔ0 : ∀ z : ℂ, (Δ_[c])^[n] (fun w ↦ 2 * Eneg w - Eneg (w + c)) z = 0 := fun z ↦
        (mul_eq_zero.mp (congrFun hα0 z)).resolve_left (Complex.exp_ne_zero _)
      by_cases hP2 : 2 ≤ P.natDegree
      · -- Subcase (i) (`main.tex:884-920`, `(3.16)`): apply Lemma 2.3 (`lemma_2_3`).
        let b : Fin (n + 2) → ℂ := fun j ↦
          (if j.val ≤ n then 2 * (-1 : ℂ) ^ (n - j.val) * (n.choose j.val : ℂ) else 0) -
          (if 1 ≤ j.val then (-1 : ℂ) ^ (n - (j.val - 1)) * (n.choose (j.val - 1) : ℂ) else 0)
        let fB : Fin (n + 3) → ℂ → ℂ := fun j ↦
          if h : j.val < n + 2 then fun _ ↦ b ⟨j.val, h⟩ else fun _ ↦ 0
        let gB : Fin (n + 2) → ℂ → ℂ := fun j z ↦ -P.eval (z + (j.val : ℂ) * c)
        have hsumB : ∀ z : ℂ,
            (∑ j : Fin (n + 2), fB j.castSucc z * Complex.exp (gB j z)) =
              fB (Fin.last (n + 2)) z := by
          intro z
          have hlast0 : fB (Fin.last (n + 2)) z = 0 := by simp [fB]
          rw [hlast0, ← hΔ0 z, fwdDiff_iter_eq_sum_complex]
          have hsub_sum : ∑ j : Fin (n + 2), fB j.castSucc z * Complex.exp (gB j z) =
              (∑ j : Fin (n + 2),
                (if j.val ≤ n then 2 * (-1 : ℂ) ^ (n - j.val) * (n.choose j.val : ℂ) else 0) *
                  Eneg (z + (j.val : ℂ) * c)) -
              (∑ j : Fin (n + 2),
                (if 1 ≤ j.val then (-1 : ℂ) ^ (n - (j.val - 1)) * (n.choose (j.val - 1) : ℂ)
                  else 0) * Eneg (z + (j.val : ℂ) * c)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hfB_eq : fB j.castSucc z = b j := by
              simp [fB, j.isLt]
            rw [hfB_eq]; dsimp only [b, gB, Eneg]; ring
          rw [hsub_sum]
          have hs1 : ∑ j : Fin (n + 2),
                (if j.val ≤ n then 2 * (-1 : ℂ) ^ (n - j.val) * (n.choose j.val : ℂ) else 0) *
                  Eneg (z + (j.val : ℂ) * c) =
              ∑ i ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * (2 * Eneg (z + (i : ℂ) * c)) := by
            rw [Fin.sum_univ_castSucc]
            have h0 : ¬ ((Fin.last (n + 1)).val ≤ n) := by simp
            simp only [h0, ↓reduceIte, zero_mul, add_zero, Fin.val_castSucc]
            rw [Fin.sum_univ_eq_sum_range (fun i ↦
              (if i ≤ n then 2 * (-1 : ℂ) ^ (n - i) * (n.choose i : ℂ) else 0) *
                Eneg (z + (i : ℂ) * c)) (n + 1)]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [hin, ↓reduceIte]; ring
          have hs2 : ∑ j : Fin (n + 2),
                (if 1 ≤ j.val then (-1 : ℂ) ^ (n - (j.val - 1)) * (n.choose (j.val - 1) : ℂ)
                  else 0) * Eneg (z + (j.val : ℂ) * c) =
              ∑ i ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ (n - i) * (n.choose i : ℂ)) * Eneg (z + (i : ℂ) * c + c) := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, zero_mul,
              zero_add, Fin.val_succ]
            rw [Fin.sum_univ_eq_sum_range (fun i ↦
              (if 1 ≤ i + 1 then (-1 : ℂ) ^ (n - (i + 1 - 1)) * (n.choose (i + 1 - 1) : ℂ)
                else 0) * Eneg (z + ((i + 1 : ℕ) : ℂ) * c)) (n + 1)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1i : 1 ≤ i + 1 := by omega
            simp only [h1i, ↓reduceIte, Nat.add_sub_cancel]
            rw [show z + ((i + 1 : ℕ) : ℂ) * c = z + (i : ℂ) * c + c by push_cast; ring]
          rw [hs1, hs2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hB_zero := lemma_2_3 (n := n + 2) (by omega)
          (fun j ↦ by by_cases h : j.val < n + 2 <;> simp [fB, h])
          (fun k ↦ (P.differentiable.comp (differentiable_id.add_const _)).neg)
          hsumB
          (fun j k ↦ by
            have hfj : nevanlinnaOrder (fB j) = 0 := by
              by_cases h : j.val < n + 2
              · have heq : fB j = (Polynomial.C (b ⟨j.val, h⟩)).eval := by
                  ext z; simp [fB, h]
                rw [heq, nevanlinnaOrder_polynomial_eval]
              · have heq : fB j = (Polynomial.C (0 : ℂ)).eval := by ext z; simp [fB, h]
                rw [heq, nevanlinnaOrder_polynomial_eval]
            have hgk : nevanlinnaOrder (fun z ↦ Complex.exp (gB k z)) = (P.natDegree : ℝ≥0∞) := by
              have heq : (fun z ↦ Complex.exp (gB k z)) =
                  fun z ↦ Complex.exp ((-(polyShift P ((k.val : ℂ) * c))).eval z) := by
                ext z; simp [gB]
              rw [heq, nevanlinnaOrder_cexp_polynomial_eval, natDegree_neg, natDegree_polyShift]
            change nevanlinnaOrder (fB j) < nevanlinnaOrder (fun z ↦ Complex.exp (gB k z))
            rw [hfj, hgk]
            exact Nat.cast_pos.mpr (by omega))
          (fun j {h k} hlt ↦ by
            have hfj : nevanlinnaOrder (fB j) = 0 := by
              by_cases hj : j.val < n + 2
              · have heq : fB j = (Polynomial.C (b ⟨j.val, hj⟩)).eval := by
                  ext z; simp [fB, hj]
                rw [heq, nevanlinnaOrder_polynomial_eval]
              · have heq : fB j = (Polynomial.C (0 : ℂ)).eval := by ext z; simp [fB, hj]
                rw [heq, nevanlinnaOrder_polynomial_eval]
            have hdiff_ne : ((k.val : ℂ) * c) ≠ ((h.val : ℂ) * c) := fun heq ↦
              hlt.ne' (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hc heq)))
            have hord_diff : nevanlinnaOrder (fun z ↦ Complex.exp (gB h z - gB k z)) =
                ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
              have heq : (fun z ↦ Complex.exp (gB h z - gB k z)) = fun z ↦
                  Complex.exp ((polyShift P ((k.val : ℂ) * c) -
                    polyShift P ((h.val : ℂ) * c)).eval z) := by
                ext z; simp only [gB, eval_sub, eval_polyShift]; ring_nf
              rw [heq, nevanlinnaOrder_cexp_polynomial_eval,
                polyShift_sub_polyShift_natDegree_eq hP_pos hdiff_ne]
            change nevanlinnaOrder (fB j) <
              nevanlinnaOrder (fun z ↦ Complex.exp (gB h z - gB k z))
            rw [hfj, hord_diff]
            exact Nat.cast_pos.mpr (by omega))
        have hlast := congrFun (hB_zero (Fin.last (n + 1)).castSucc) 0
        have hfB_last : fB (Fin.last (n + 1)).castSucc 0 = b (Fin.last (n + 1)) := by
          simp [fB]; rfl
        rw [hfB_last] at hlast
        simp only [b, Fin.val_last, show ¬ (n + 1 ≤ n) by omega, show 1 ≤ n + 1 by omega,
          Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
          zero_sub, Pi.zero_apply, ↓reduceIte] at hlast
        exact neg_ne_zero.mpr one_ne_zero hlast
      · -- Subcase (ii) (`main.tex:924-1020`, `(3.17)–(3.20)`): `deg P = 1`.
        have hP1_deg : P.natDegree = 1 := by omega
        set μ : ℂ := P.coeff 1
        set η : ℂ := P.coeff 0
        have hP_eval : ∀ z : ℂ, P.eval z = μ * z + η := fun z ↦ by
          have hP_eq : P = C μ * X + C η := by
            ext k
            rcases k with _ | _ | k
            · simp [η]
            · simp [μ]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]
              simp
          conv_lhs => rw [hP_eq]; simp
        have hEneg_lin : Eneg = fun w ↦ Complex.exp ((-μ) * w + (-η)) := by
          ext w; dsimp only [Eneg]; rw [hP_eval w]; congr 1; ring
        have hfac_eq : (Δ_[c])^[n] (fun w ↦ 2 * Eneg w - Eneg (w + c)) 0 =
            (2 - Complex.exp (-μ * c)) * (Complex.exp (-μ * c) - 1) ^ n * Eneg 0 := by
          have hfn : (fun w ↦ 2 * Eneg w - Eneg (w + c)) =
              fun w ↦ (2 - Complex.exp (-μ * c)) * Eneg w := by
            ext w; rw [hEneg_lin]; dsimp only
            have hsh : Complex.exp (-μ * (w + c) + -η) =
                Complex.exp (-μ * c) * Complex.exp (-μ * w + -η) := by
              rw [← Complex.exp_add]; congr 1; ring
            rw [hsh]; ring
          rw [hfn, fwdDiff_iter_const_mul, hEneg_lin]; dsimp only
          rw [fwdDiff_iter_cexp_linear]; ring
        have hprod0 : (2 - Complex.exp (-μ * c)) * (Complex.exp (-μ * c) - 1) ^ n = 0 :=
          (mul_eq_zero.mp (hfac_eq.symm.trans (hΔ0 0))).resolve_right (Complex.exp_ne_zero _)
        rcases mul_eq_zero.mp hprod0 with hA_case | hB_case
        · -- Subcase (ii)(A) (`(3.17)`): `exp(-μ * c) = 2`.
          have h2 : Complex.exp (-μ * c) = 2 := (sub_eq_zero.mp hA_case).symm
          have hpow_i : ∀ i : ℕ, Complex.exp (-((i : ℂ) * μ * c)) = (2 : ℂ) ^ i := fun i ↦ by
            rw [show -((i : ℂ) * μ * c) = (i : ℂ) * (-μ * c) by ring, Complex.exp_nat_mul, h2]
          have hA_val : ∀ (k : ℕ) (z : ℂ), A k z = (3 : ℂ) ^ k - Complex.exp (P.eval z) := by
            intro k z
            dsimp only [A]
            congr 1
            have hterm : ∀ i : ℕ,
                Complex.exp (P.eval z - P.eval (z + (i : ℂ) * c)) = (2 : ℂ) ^ i := fun i ↦ by
              rw [hP_eval z, hP_eval (z + (i : ℂ) * c),
                show μ * z + η - (μ * (z + (i : ℂ) * c) + η) = -((i : ℂ) * μ * c) by ring,
                hpow_i i]
            have hbin := add_pow (4 : ℂ) (-1 : ℂ) k
            rw [show (4 : ℂ) + (-1 : ℂ) = 3 by norm_num] at hbin
            rw [hbin]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hterm i, show (4 : ℂ) ^ i = (2 : ℂ) ^ i * (2 : ℂ) ^ i by
              rw [← mul_pow]; norm_num]
            ring
          have hB_val : ∀ (k : ℕ) (z : ℂ),
              B k z = a z * (((3 : ℂ) ^ k - 1) * Eneg z - 1) := by
            intro k z
            dsimp only [B, Eneg]
            congr 1; congr 1
            have hterm : ∀ i : ℕ,
                Complex.exp (-P.eval (z + (i : ℂ) * c)) = (2 : ℂ) ^ i * Complex.exp (-P.eval z) :=
              fun i ↦ by
                rw [hP_eval (z + (i : ℂ) * c), hP_eval z,
                  show -(μ * (z + (i : ℂ) * c) + η) = -((i : ℂ) * μ * c) + -(μ * z + η) by ring,
                  Complex.exp_add, hpow_i i]
            have hbin4 : (3 : ℂ) ^ k =
                ∑ i ∈ Finset.range (k + 1), (4 : ℂ) ^ i * (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) :=
              by simpa [show (4 : ℂ) + (-1 : ℂ) = 3 by norm_num] using add_pow (4 : ℂ) (-1 : ℂ) k
            have hbin2 : (1 : ℂ) =
                ∑ i ∈ Finset.range (k + 1), (2 : ℂ) ^ i * (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) :=
              by simpa [show (2 : ℂ) + (-1 : ℂ) = 1 by norm_num] using add_pow (2 : ℂ) (-1 : ℂ) k
            have hsub_bin : (3 : ℂ) ^ k - 1 =
                ∑ i ∈ Finset.range (k + 1),
                  ((4 : ℂ) ^ i - (2 : ℂ) ^ i) * (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) := by
              calc (3 : ℂ) ^ k - 1
                  = (∑ i ∈ Finset.range (k + 1),
                      (4 : ℂ) ^ i * (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) -
                    (∑ i ∈ Finset.range (k + 1),
                      (2 : ℂ) ^ i * (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) :=
                    congrArg₂ Sub.sub hbin4 hbin2
                _ = ∑ i ∈ Finset.range (k + 1),
                      ((4 : ℂ) ^ i - (2 : ℂ) ^ i) * (-1 : ℂ) ^ (k - i) * (k.choose i : ℂ) := by
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hsub_bin, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hterm i, show (4 : ℂ) ^ i = (2 : ℂ) ^ i * (2 : ℂ) ^ i by
              rw [← mul_pow]; norm_num]
            ring
          apply ha0; ext z
          have hz := h38 z
          rw [hA_val n z, hA_val (n + 1) z, hB_val n z, hB_val (n + 1) z] at hz
          have hcanc : Complex.exp (P.eval z) * Eneg z = 1 := by
            dsimp only [Eneg]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          have hsimp : a z * (2 * (3 : ℂ) ^ n * Eneg z) = 0 := by
            rw [pow_succ] at hz
            linear_combination hz + a z * (2 * (3 : ℂ) ^ n) * hcanc
          exact (mul_eq_zero.mp hsimp).resolve_right
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero n (by norm_num)))
              (Complex.exp_ne_zero _))
        · -- Subcase (ii)(B) (`(3.18)–(3.20)`): `exp(-μ * c) = 1`, so `exp ∘ P` is `c`-periodic.
          have h1 : Complex.exp (-μ * c) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hB_case)
          have hpos1 : Complex.exp (μ * c) = 1 := by
            have := congrArg Inv.inv h1
            rw [← Complex.exp_neg, show -(-μ * c) = μ * c by ring, inv_one] at this
            exact this
          exact contradict_of_cexp_periodic fun z ↦ by
            dsimp only
            rw [hP_eval (z + c), hP_eval z,
              show μ * (z + c) + η = (μ * z + η) + μ * c by ring,
              Complex.exp_add, hpos1, mul_one]
    -- Apply Lemma 2.2 (`lemma_2_2`) to `(3.14)` to get `λ(exp(-P)) = deg P ≥ 1`, contradiction.
    have hEneg_ord : nevanlinnaOrder Eneg = (P.natDegree : ℝ≥0∞) := by
      have : Eneg = fun z ↦ Complex.exp ((-P).eval z) := by ext z; simp [Eneg]
      rw [this, nevanlinnaOrder_cexp_polynomial_eval, natDegree_neg]
    have hlt_deg : ((P.natDegree - 1 : ℕ) : ℝ≥0∞) < nevanlinnaOrder Eneg := by
      rw [hEneg_ord]; exact Nat.cast_lt.mpr (by omega)
    have hzero_eq := lemma_2_2 (n := n + 1) (a := coeff_a) (F := α_rhs) (c := shift_c) (f := Eneg)
      ha_mero (meromorphic_of_differentiable hα_rhs_diff)
      (not_eventuallyEq_codiscrete_zero_of_differentiable hα_rhs_diff hα_rhs_ne)
      (meromorphic_of_differentiable hEneg_diff)
      (nevanlinnaOrder_lt_top_iff.mp (hEneg_ord ▸ ENNReal.natCast_lt_top P.natDegree))
      (EventuallyEq.of_eq (funext h314))
      (fun j ↦ (ha_ord_le j).trans_lt hlt_deg)
      (hα_rhs_ord.trans_lt hlt_deg)
    have hzero0 : zeroExponent Eneg = 0 := by
      have : Eneg = fun z ↦ Complex.exp ((-P).eval z) := by ext z; simp [Eneg]
      rw [this, zeroExponent_cexp_polynomial_eval]
    rw [hzero0, hEneg_ord, ← Nat.cast_zero] at hzero_eq
    have : (0 : ℕ) = P.natDegree := Nat.cast_injective hzero_eq
    omega

end Papers.arxiv_1507_08337
