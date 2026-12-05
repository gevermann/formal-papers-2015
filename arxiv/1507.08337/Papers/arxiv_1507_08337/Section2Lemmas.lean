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

public import PaperLib.Analysis.MeromorphicDifference.ChiangFeng
public import Papers.arxiv_1507_08337.BackgroundConsecutive

import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

/-!
# Section 2 Lemmas and Theorem G for `arXiv:1507.08337v1`

Formalization of Section 2 (`Some lemmas`) and `Theorem G` / `Remark 1.1` of *On The Problem Of
Entire Functions That Share a Small Function With Their Difference Operators*
(`arXiv:1507.08337v1`):

* `Papers.arxiv_1507_08337.lemma_2_1` — Lemma 2.1 (`[5]`, `main.tex:405-413`): Chiang–Feng
  logarithmic difference proximity estimate `m(r, f(z + η₁) / f(z + η₂)) = O(r^{σ - 1 + ε})`.
* `Papers.arxiv_1507_08337.lemma_2_2` — Lemma 2.2 (`[4, 12]`, `main.tex:420-479`, `(2.1)–(2.4)`):
  exponent of convergence `λ(f) = ρ(f)` for finite-order meromorphic solutions of inhomogeneous
  linear difference equations with lower-order coefficients and forcing term.
* `Papers.arxiv_1507_08337.lemma_2_3` — Lemma 2.3 (`[17]`, `main.tex:488-505`): Borel's lemma
  for sums of exponentials with strictly lower-order entire coefficients.
* `Papers.arxiv_1507_08337.lemma_2_4` / `Papers.arxiv_1507_08337.theorem_G` — Lemma 2.4 /
  Theorem G (`[6]`, `main.tex:224-230, 509-641`, `(2.5)–(2.11)`): if `f` is a non-periodic entire
  function of finite order and `f, Δ_c f, Δ_c^2 f` share a nonzero `c`-periodic entire small
  function `a` CM, then `Δ_c f = f`.

## Source correspondence

`main.tex` (`arXiv:1507.08337v1`), Section 1 (`Theorem G`, `Remark 1.1`, lines 224–235)
and Section 2 (`Lemmas 2.1–2.4`, lines 403–641).
-/

@[expose] public section

open Asymptotics Filter Function Polynomial Real Set ValueDistribution
open scoped ENNReal NNReal fwdDiff

namespace Papers.arxiv_1507_08337

/-! ### Lemma 2.1 (`[5]`, `main.tex:405-413`) -/

/-- **Lemma 2.1 (`[5]`, `main.tex:405-413`)**: Let `f` be a meromorphic function of finite
Nevanlinna order at most `σ` (`0 ≤ σ`), and let `η₁, η₂ : ℂ`. For every `ε > 0`,
`m(r, f(z + η₁) / f(z + η₂)) = O(r^{σ - 1 + ε})` as `r → ∞`. -/
theorem lemma_2_1 {f : ℂ → ℂ} (hf : Meromorphic f) {σ : ℝ} (hσ : 0 ≤ σ)
    (hord : HasOrderLE f σ) (η₁ η₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    proximity (fun z ↦ f (z + η₁) / f (z + η₂)) ⊤ =O[atTop] fun r : ℝ ↦ r ^ (σ - 1 + ε) :=
  proximity_shift_div_shift_isBigO_rpow hf hσ hord η₁ η₂ hε

/-! ### Lemma 2.2 (`[4, 12]`, `main.tex:420-479`, `(2.1)–(2.4)`) -/

/-- **Lemma 2.2 (`main.tex:420-479`, `(2.1)–(2.4)`)**: Let `a₀, …, aₙ` and `F` (`F ≢ 0`
codiscretely) be meromorphic functions, `c₀, …, cₙ : ℂ` be shifts, and `f` be a finite-order
meromorphic solution of `∑ j, a j z * f (z + c j) = F z` with
`nevanlinnaOrder (a j) < nevanlinnaOrder f` for all `j` and
`nevanlinnaOrder F < nevanlinnaOrder f`. Then `zeroExponent f = nevanlinnaOrder f`. -/
theorem lemma_2_2 {n : ℕ} {a : Fin (n + 1) → ℂ → ℂ} {F : ℂ → ℂ} {c : Fin (n + 1) → ℂ}
    {f : ℂ → ℂ}
    (ha : ∀ j, Meromorphic (a j)) (hF : Meromorphic F) (hF0 : ¬ (F =ᶠ[codiscrete ℂ] 0))
    (hf : Meromorphic f) (hof : IsFiniteNevanlinnaOrder f)
    (heq : (fun z ↦ ∑ j : Fin (n + 1), a j z * f (z + c j)) =ᶠ[codiscrete ℂ] F)
    (ha_lt : ∀ j, nevanlinnaOrder (a j) < nevanlinnaOrder f)
    (hF_lt : nevanlinnaOrder F < nevanlinnaOrder f) :
    zeroExponent f = nevanlinnaOrder f := by
  have hof_lt_top : nevanlinnaOrder f < ⊤ := nevanlinnaOrder_lt_top_iff.mpr hof
  set σ : ℝ≥0 := (nevanlinnaOrder f).toNNReal
  have hσ_eq : (σ : ℝ≥0∞) = nevanlinnaOrder f := ENNReal.coe_toNNReal hof_lt_top.ne
  have hf_ord : HasOrderLE f (σ : ℝ) := nevanlinnaOrder_le_coe_iff.mp hσ_eq.ge
  set β_enn : ℝ≥0∞ := max (Finset.univ.sup fun j ↦ nevanlinnaOrder (a j)) (nevanlinnaOrder F)
  have hβ_lt : β_enn < nevanlinnaOrder f := by
    refine max_lt ?_ hF_lt
    exact (Finset.sup_lt_iff (bot_lt_of_lt hF_lt)).mpr fun j _ ↦ ha_lt j
  have hβ_top : β_enn ≠ ⊤ := (hβ_lt.trans hof_lt_top).ne
  set β : ℝ≥0 := β_enn.toNNReal
  have hβ_eq : (β : ℝ≥0∞) = β_enn := ENNReal.coe_toNNReal hβ_top
  have hβ_lt_σ : (β : ℝ) < (σ : ℝ) := by
    have hcoe : (β : ℝ≥0∞) < (σ : ℝ≥0∞) := by rwa [hβ_eq, hσ_eq]
    exact NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hcoe)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := lt_of_le_of_lt β.coe_nonneg hβ_lt_σ
  have ha_ord : ∀ j, HasOrderLE (a j) (β : ℝ) := fun j ↦
    nevanlinnaOrder_le_coe_iff.mp (by
      rw [hβ_eq]
      exact (Finset.le_sup (f := fun j ↦ nevanlinnaOrder (a j)) (Finset.mem_univ j)).trans
        (le_max_left _ _))
  have hF_ord : HasOrderLE F (β : ℝ) :=
    nevanlinnaOrder_le_coe_iff.mp (by rw [hβ_eq]; exact le_max_right _ _)
  set γ : ℝ := max (β : ℝ) (max ((σ : ℝ) - 1) 0)
  have hγ_nn : 0 ≤ γ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hγ_lt_σ : γ < (σ : ℝ) := max_lt hβ_lt_σ (max_lt (by linarith) hσ_pos)
  have hγ_lt_ord : ENNReal.ofReal γ < nevanlinnaOrder f := by
    rw [← hσ_eq, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff hσ_pos |>.mpr hγ_lt_σ
  refine zeroExponent_eq_nevanlinnaOrder_of_lt hf hγ_nn ?_ hγ_lt_ord
  intro ε hε
  have hbigO := characteristic_sub_logCounting_zero_isBigO_of_linear_shift_eq
    ha hF hF0 hf heq β.coe_nonneg ha_ord hF_ord σ.coe_nonneg hf_ord hε
  obtain ⟨C, hC_bound⟩ := hbigO.bound
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  filter_upwards [hC_bound, eventually_ge_atTop (1 : ℝ)] with r hr hr1
  have hr_pos : 0 < r := by linarith
  have hexp_le : max (β : ℝ) ((σ : ℝ) - 1) + ε ≤ γ + ε := by
    gcongr
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hrpow_le : r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε) ≤ r ^ (γ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr1 hexp_le
  have hrpow_nn : 0 ≤ r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε) := Real.rpow_nonneg hr_pos.le _
  have h1 : characteristic f ⊤ r - logCounting f 0 r ≤
      C * r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε) := by
    have habs : |characteristic f ⊤ r - logCounting f 0 r| ≤
        C * |r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε)| := by
      simpa [Real.norm_eq_abs] using hr
    rw [abs_of_nonneg hrpow_nn] at habs
    exact (le_abs_self _).trans habs
  have h2 : C * r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε) ≤ max C 1 * r ^ (γ + ε) := by
    calc C * r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε)
        ≤ max C 1 * r ^ (max (β : ℝ) ((σ : ℝ) - 1) + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn
      _ ≤ max C 1 * r ^ (γ + ε) :=
          mul_le_mul_of_nonneg_left hrpow_le (le_trans zero_le_one (le_max_right C 1))
  linarith

/-! ### Lemma 2.3 (`[17]`, `main.tex:488-505`) -/

/-- **Lemma 2.3 (`[17]`, `main.tex:488-505`, Borel's Lemma)**: Suppose `f : Fin (n + 1) → ℂ → ℂ`
and `g : Fin n → ℂ → ℂ` (`1 ≤ n`) are entire functions satisfying
`(i)` `∑ j : Fin n, f j.castSucc z * exp (g j z) = f (Fin.last n) z`, and
`(ii)` `nevanlinnaOrder (f j) < nevanlinnaOrder (exp ∘ g k)` for all `j, k` and
`nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ exp (g h z - g k z))` for all `h < k`.
Then `f j = 0` for every `j : Fin (n + 1)`. -/
theorem lemma_2_3 {n : ℕ} (hn : 1 ≤ n)
    {f : Fin (n + 1) → ℂ → ℂ} {g : Fin n → ℂ → ℂ}
    (hf : ∀ j : Fin (n + 1), Differentiable ℂ (f j))
    (hg : ∀ k : Fin n, Differentiable ℂ (g k))
    (hsum : ∀ z : ℂ, (∑ j : Fin n, f j.castSucc z * Complex.exp (g j z)) = f (Fin.last n) z)
    (hord₁ : ∀ (j : Fin (n + 1)) (k : Fin n),
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g k z)))
    (hord₂ : ∀ (j : Fin (n + 1)) {h k : Fin n}, h < k →
      nevanlinnaOrder (f j) < nevanlinnaOrder (fun z ↦ Complex.exp (g h z - g k z))) :
    ∀ j : Fin (n + 1), f j = 0 := by
  refine borel_sum_eq_zero hn hf hg hsum hord₁ fun j h k hne ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord₂ j hlt
  · have hinv : (fun z ↦ Complex.exp (g h z - g k z)) =
        (fun z ↦ Complex.exp (g k z - g h z))⁻¹ := by
      ext z; simp [← Complex.exp_neg]
    have hme : Meromorphic (fun z ↦ Complex.exp (g k z - g h z)) :=
      meromorphic_of_differentiable (Complex.differentiable_exp.comp ((hg k).sub (hg h)))
    rw [hinv, nevanlinnaOrder_inv hme]
    exact hord₂ j hgt

/-! ### Lemma 2.4 / Theorem G (`[6]`, `main.tex:224-230, 509-641`, `(2.5)–(2.11)`) -/

/-- **Lemma 2.4 / Theorem G (`[6]`, `main.tex:224-230, 509-641`)**: Let `f` be a non-periodic
entire function of finite order with respect to `c`, and let `a ≠ 0` be a `c`-periodic entire
small function of `f`. If `f`, `Δ_[c] f`, and `(Δ_[c])^[2] f` share `a` CM, then
`Δ_[c] f = f`. -/
theorem lemma_2_4 {f a : ℂ → ℂ} {c : ℂ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hnp : ¬ Function.Periodic f c)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a)
    (hsh₁ : ShareCM f (Δ_[c] f) a)
    (hsh₂ : ShareCM f ((Δ_[c])^[2] f) a) :
    Δ_[c] f = f := by
  obtain ⟨hc, hnc⟩ := step_ne_zero_and_nonconst_of_not_periodic hnp
  by_contra hne
  let g : ℂ → ℂ := f - a
  have hg_diff : Differentiable ℂ g := hf.sub ha_diff
  have ha_ord := isFiniteNevanlinnaOrder_of_isSmallFunction hf hof ha_diff ha_sm
  have hg_ord := isFiniteNevanlinnaOrder_sub hf ha_diff hof ha_ord
  have hg0 : g ≠ 0 := sub_small_ne_zero hf hnc ha_diff ha_sm
  obtain ⟨P, hP⟩ := hsh₁.exists_polynomial_cexp_mul hg_diff
    ((differentiable_fwdDiff hf c).sub ha_diff) hg0 hg_ord
    (isFiniteNevanlinnaOrder_sub (differentiable_fwdDiff hf c) ha_diff
      (by simpa using isFiniteNevanlinnaOrder_fwdDiff_iter hf hof c 1) ha_ord)
  -- By Theorem B, `Δ_c^2 f = Δ_c f`, so `α := Δ_c f - f` (`(2.5)`) is `c`-periodic and nonzero.
  have hB : (Δ_[c])^[2] f = Δ_[c] f :=
    theorem_B hf hof hnc ha_diff ha0 ha_per ha_sm hsh₁ hsh₂
  let α : ℂ → ℂ := Δ_[c] f - f
  have hα_diff : Differentiable ℂ α := (differentiable_fwdDiff hf c).sub hf
  have hα0 : α ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0)
  have hα_per : Function.Periodic α c := by
    rw [periodic_iff_fwdDiff_eq_zero]
    have : Δ_[c] α = (Δ_[c])^[2] f - Δ_[c] f := by
      have := fwdDiff_iter_sub c (Δ_[c] f) f 1
      simpa [α, Function.iterate_succ_apply'] using this
    rw [this, hB, sub_self]
  -- From `(2.6)`: `(exp(P(z)) - 1) * (f z - a z) = α z`.
  have h26 : ∀ z : ℂ, (Complex.exp (P.eval z) - 1) * g z = α z := fun z ↦ by
    have hPz : Δ_[c] f z - a z = Complex.exp (P.eval z) * g z := hP z
    dsimp only [α, g] at hPz ⊢; simp only [Pi.sub_apply] at hPz ⊢; linear_combination -hPz
  have hP_ne1 : (fun z ↦ Complex.exp (P.eval z) - 1) ≠ 0 := by
    intro h0; apply hα0; ext z
    have hz := h26 z
    rw [show Complex.exp (P.eval z) - 1 = 0 from congrFun h0 z, zero_mul] at hz
    exact hz.symm
  -- Subcase (i): `P` is constant.
  by_cases hP0 : P.natDegree = 0
  · have hPC := Polynomial.eq_C_of_natDegree_eq_zero hP0
    have hPe : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by conv_lhs => rw [hPC]; simp
    have he1 : Complex.exp (P.coeff 0) - 1 ≠ 0 := by
      intro h0; apply hP_ne1; ext z; simp [hPe z, h0]
    apply hnp; intro z
    have h1 := h26 (z + c)
    have h2 := h26 z
    rw [hα_per z, hPe (z + c)] at h1
    rw [hPe z] at h2
    have hgeq : g (z + c) = g z := mul_left_cancel₀ he1 (h1.trans h2.symm)
    dsimp only [g] at hgeq
    simp only [Pi.sub_apply] at hgeq
    rw [ha_per z] at hgeq
    linear_combination hgeq
  · -- Subcase (ii): `P` is nonconstant (`1 ≤ P.natDegree`).
    -- From `Δ_c^2 f = Δ_c f`, `f(z + 2c) - 3 f(z + c) + 2 f(z) = 0`, and since `a` is
    -- `c`-periodic, `g(z + 2c) - 3 g(z + c) + 2 g(z) = 0`.
    have hg_rec : ∀ z : ℂ, g (z + 2 * c) - 3 * g (z + c) + 2 * g z = 0 := fun z ↦ by
      have hB_z := congrFun hB z
      have h2_eval : (Δ_[c])^[2] f z = f (z + 2 * c) - 2 * f (z + c) + f z := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        simp only [fwdDiff]
        have : z + c + c = z + 2 * c := by ring
        rw [this]; ring
      have h1_eval : Δ_[c] f z = f (z + c) - f z := rfl
      rw [h2_eval, h1_eval] at hB_z
      have ha2 : a (z + 2 * c) = a z := by
        rw [show z + 2 * c = (z + c) + c by ring, ha_per, ha_per]
      dsimp only [g]; simp only [Pi.sub_apply]; rw [ha2, ha_per z]; linear_combination hB_z
    -- Clear denominators using `(2.6)` and `c`-periodicity of `α`:
    -- `α(z) * (e^{P_c+P} - 3 e^{P_{2c}+P} + 2 e^{P_{2c}+P_c} + e^{P_{2c}} - 3 e^{P_c} + 2 e^P) = 0`
    let E : ℂ → ℂ := fun z ↦
      Complex.exp (P.eval (z + c) + P.eval z) -
      3 * Complex.exp (P.eval (z + 2 * c) + P.eval z) +
      2 * Complex.exp (P.eval (z + 2 * c) + P.eval (z + c)) +
      Complex.exp (P.eval (z + 2 * c)) -
      3 * Complex.exp (P.eval (z + c)) +
      2 * Complex.exp (P.eval z)
    have hE_diff : Differentiable ℂ E := by
      have hP0' := P.differentiable
      have hP1' := P.differentiable.comp (differentiable_id.add_const c)
      have hP2' := P.differentiable.comp (differentiable_id.add_const (2 * c))
      exact (((((Complex.differentiable_exp.comp (hP1'.add hP0')).sub
        ((Complex.differentiable_exp.comp (hP2'.add hP0')).const_mul 3)).add
        ((Complex.differentiable_exp.comp (hP2'.add hP1')).const_mul 2)).add
        (Complex.differentiable_exp.comp hP2')).sub
        ((Complex.differentiable_exp.comp hP1').const_mul 3)).add
        ((Complex.differentiable_exp.comp hP0').const_mul 2)
    have hE0 : ∀ z : ℂ, E z = 0 :=
      eq_zero_of_mul_eq_zero_entire hE_diff hα_diff hα0 fun z ↦ by
        have h0 := h26 z
        have h1 := h26 (z + c)
        have h2 := h26 (z + 2 * c)
        have hα2 : α (z + 2 * c) = α z := by
          rw [show z + 2 * c = (z + c) + c by ring, hα_per, hα_per]
        rw [hα_per z] at h1
        rw [hα2] at h2
        set e0 := Complex.exp (P.eval z)
        set e1 := Complex.exp (P.eval (z + c))
        set e2 := Complex.exp (P.eval (z + 2 * c))
        have hEz : E z = e1 * e0 - 3 * (e2 * e0) + 2 * (e2 * e1) + e2 - 3 * e1 + 2 * e0 := by
          dsimp only [E, e0, e1, e2]; simp only [Complex.exp_add]
        have hrec := hg_rec z
        rw [hEz]
        linear_combination -((e1 - 1) * (e0 - 1) * h2) + 3 * (e2 - 1) * (e0 - 1) * h1 -
          2 * (e2 - 1) * (e1 - 1) * h0 + (e2 - 1) * (e1 - 1) * (e0 - 1) * hrec
    -- Equation `(2.9)`: divide `E z = 0` by `exp(P z)`.
    let ΔP : ℂ[X] := polyShift P c - P
    let ΔPc : ℂ[X] := polyShift P (2 * c) - polyShift P c
    let rhs : ℂ → ℂ := fun z ↦
      -Complex.exp (ΔPc.eval z + ΔP.eval z) + 3 * Complex.exp (ΔP.eval z) - 2
    let fac : ℂ → ℂ := fun z ↦
      1 + (2 * Complex.exp (ΔP.eval z) - 3) * Complex.exp (ΔPc.eval z)
    have h29 : ∀ z : ℂ, Complex.exp (P.eval (z + c)) * fac z = rhs z := fun z ↦ by
      have hmul := congrArg (fun w ↦ Complex.exp (-P.eval z) * w) (hE0 z)
      rw [mul_zero] at hmul
      have hΔP_ev : ΔP.eval z = P.eval (z + c) - P.eval z := by simp [ΔP]
      have hΔPc_ev : ΔPc.eval z = P.eval (z + 2 * c) - P.eval (z + c) := by simp [ΔPc]
      dsimp only [E, fac, rhs] at hmul ⊢
      rw [hΔP_ev, hΔPc_ev]
      have hsub1 : Complex.exp (P.eval (z + c) - P.eval z) =
          Complex.exp (P.eval (z + c)) * Complex.exp (-P.eval z) := by
        rw [← Complex.exp_add, sub_eq_add_neg]
      have hsub2 : Complex.exp (P.eval (z + 2 * c) - P.eval (z + c)) =
          Complex.exp (P.eval (z + 2 * c)) * Complex.exp (-P.eval (z + c)) := by
        rw [← Complex.exp_add, sub_eq_add_neg]
      have hsub12 : Complex.exp (P.eval (z + 2 * c) - P.eval (z + c) +
            (P.eval (z + c) - P.eval z)) =
          Complex.exp (P.eval (z + 2 * c)) * Complex.exp (-P.eval z) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he_c : Complex.exp (P.eval (z + c)) * Complex.exp (-P.eval (z + c)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have he_0 : Complex.exp (P.eval z) * Complex.exp (-P.eval z) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      simp only [Complex.exp_add] at hmul
      rw [hsub12, hsub1, hsub2]
      linear_combination hmul + (2 * Complex.exp (P.eval (z + 2 * c)) *
        Complex.exp (P.eval (z + c)) * Complex.exp (-P.eval z) -
        3 * Complex.exp (P.eval (z + 2 * c))) * he_c -
        (Complex.exp (P.eval (z + c)) - 3 * Complex.exp (P.eval (z + 2 * c)) + 2) * he_0
    have hP_pos : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hP0
    have hΔP_deg : ΔP.natDegree = P.natDegree - 1 := polyShift_sub_natDegree_eq hP_pos hc
    have hΔPc_deg : ΔPc.natDegree = P.natDegree - 1 := by
      have hne21 : (2 * c : ℂ) ≠ c := fun h ↦ hc (by linear_combination h)
      exact polyShift_sub_polyShift_natDegree_eq hP_pos hne21
    -- Split on whether `rhs = 0` or `rhs ≠ 0`.
    by_cases hrhs0 : rhs = 0
    · -- If `rhs = 0`, then `fac = 0` as well (`exp(P(z + c)) ≠ 0`).
      have hfac0 : ∀ z : ℂ, fac z = 0 := fun z ↦
        (mul_eq_zero.mp ((h29 z).trans (congrFun hrhs0 z))).resolve_left (Complex.exp_ne_zero _)
      by_cases hP2 : 2 ≤ P.natDegree
      · -- For `deg P ≥ 2`, `deg ΔP = deg ΔPc = deg P - 1 ≥ 1` with equal leading coefficients,
        -- so `ΔPc + ΔP` has leading coeff `2 * ΔP.leadingCoeff`, isolating `-exp(ΔPc + ΔP)`.
        have hΔP_pos : 1 ≤ ΔP.natDegree := by omega
        have hΔP_lead : ΔP.leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hΔP_pos)
        have hΔPc_lead : ΔPc.coeff ΔP.natDegree = ΔP.leadingCoeff := by
          have hsh : ΔPc = polyShift ΔP c := by
            apply Polynomial.funext; intro z; simp [ΔPc, ΔP, show z + 2 * c = z + c + c by ring]
          rw [hsh, coeff_natDegree_polyShift]
        let s : Finset (Fin 3) := Finset.univ
        let a3 : Fin 3 → ℂ := fun i ↦ match i with | 0 => -1 | 1 => 3 | 2 => -2
        let Q3 : Fin 3 → ℂ[X] := fun i ↦ match i with | 0 => ΔPc + ΔP | 1 => ΔP | 2 => 0
        have hsum3 : ∀ z : ℂ, (∑ i ∈ s, a3 i * Complex.exp ((Q3 i).eval z)) = 0 := fun z ↦ by
          have hz : rhs z = 0 := congrFun hrhs0 z
          simp only [s, Fin.sum_univ_three, a3, Q3, eval_add, eval_zero, Complex.exp_zero]
          dsimp only [rhs] at hz; linear_combination hz
        have h0 : a3 0 = 0 := by
          refine sum_cexp_poly_isolated_eq_zero s a3 Q3 hsum3 (i₀ := (0 : Fin 3))
            (Finset.mem_univ _) fun i _ heq ↦ ?_
          have hcd := congrArg (fun R : ℂ[X] ↦ R.coeff ΔP.natDegree) heq
          rw [coeff_polyZeroPart_of_pos _ hΔP_pos, coeff_polyZeroPart_of_pos _ hΔP_pos] at hcd
          fin_cases i
          · rfl
          · exfalso
            change ΔP.coeff ΔP.natDegree = (ΔPc + ΔP).coeff ΔP.natDegree at hcd
            rw [coeff_add, hΔPc_lead] at hcd
            exact hΔP_lead (by linear_combination -hcd)
          · exfalso
            change (0 : ℂ[X]).coeff ΔP.natDegree = (ΔPc + ΔP).coeff ΔP.natDegree at hcd
            rw [coeff_zero, coeff_add, hΔPc_lead, ← Polynomial.leadingCoeff] at hcd
            have h20 : (2 : ℂ) * ΔP.leadingCoeff = 0 := by linear_combination -hcd
            exact hΔP_lead ((mul_eq_zero.mp h20).resolve_left (by norm_num))
        simp [a3] at h0
      · -- For `deg P = 1`, `ΔP = ΔPc = μ * c` (constant), so `rhs = 0` and `fac = 0` force
        -- `t := exp(μ * c)` to satisfy `-t^2 + 3t - 2 = 0` and `2t^2 - 3t + 1 = 0`, hence `t = 1`.
        -- Then `exp ∘ P` is `c`-periodic, giving `(exp ∘ P - 1) * Δ_c f = 0 ⇒ Δ_c f = 0`.
        have hP1 : P.natDegree = 1 := by omega
        have hΔP0 : ΔP.natDegree = 0 := by omega
        have hΔPc0 : ΔPc.natDegree = 0 := by omega
        have hsh_eq : ΔPc = ΔP := by
          have h1 : ΔPc = polyShift ΔP c := by
            apply Polynomial.funext; intro z; simp [ΔPc, ΔP, show z + 2 * c = z + c + c by ring]
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hΔP0
          rw [h1, hC, polyShift_def]; simp
        set t : ℂ := Complex.exp (ΔP.eval 0)
        have h1 : -t ^ 2 + 3 * t - 2 = 0 := by
          have hz : rhs 0 = 0 := congrFun hrhs0 0
          dsimp only [rhs] at hz
          rw [hsh_eq, Complex.exp_add] at hz
          dsimp only [t]; linear_combination hz
        have h2 : 1 + (2 * t - 3) * t = 0 := by
          have hz := hfac0 0
          dsimp only [fac] at hz
          rw [hsh_eq] at hz; exact hz
        have ht1 : t = 1 := by
          have hlin : 3 * (t - 1) = 0 := by linear_combination 2 * h1 + h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by norm_num))
        have hΔP_const : ∀ z : ℂ, ΔP.eval z = ΔP.eval 0 := fun z ↦ by
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hΔP0
          conv_lhs => rw [hC]
          conv_rhs => rw [hC]
          simp
        have hexp_per :
            ∀ z : ℂ, Complex.exp (P.eval (z + c)) = Complex.exp (P.eval z) := fun z ↦ by
          have hsub : P.eval (z + c) = P.eval z + ΔP.eval z := by simp [ΔP]
          rw [hsub, hΔP_const z, Complex.exp_add, show Complex.exp (ΔP.eval 0) = 1 from ht1,
            mul_one]
        have hΔf0 : ∀ z : ℂ, Δ_[c] f z = 0 :=
          eq_zero_of_mul_eq_zero_entire (differentiable_fwdDiff hf c)
            ((Complex.differentiable_exp.comp P.differentiable).sub_const 1) hP_ne1 fun z ↦ by
            have h26c := h26 (z + c)
            have h26z := h26 z
            rw [hexp_per z, hα_per z] at h26c
            have hdiff : (Complex.exp (P.eval z) - 1) * (g (z + c) - g z) = 0 := by
              linear_combination h26c - h26z
            have hgd : g (z + c) - g z = Δ_[c] f z := by
              dsimp only [g, fwdDiff]; simp only [Pi.sub_apply]; rw [ha_per z]; ring
            rw [hgd, mul_comm] at hdiff; exact hdiff
        exact hnp (periodic_iff_fwdDiff_eq_zero.mpr (funext hΔf0))
    · -- `rhs ≠ 0`: `(2.10)`–`(2.11)`: `exp(-P_c) = fac / rhs` has order `≤ deg P - 1`,
      -- contradicting `nevanlinnaOrder (exp(-P_c)) = deg P`.
      have hrhs_diff : Differentiable ℂ rhs :=
        (((Complex.differentiable_exp.comp (ΔPc.differentiable.add ΔP.differentiable)).neg).add
          ((Complex.differentiable_exp.comp ΔP.differentiable).const_mul 3)).sub_const 2
      have hfac_diff : Differentiable ℂ fac :=
        ((((Complex.differentiable_exp.comp ΔP.differentiable).const_mul 2).sub_const 3).mul
          (Complex.differentiable_exp.comp ΔPc.differentiable)).const_add 1
      have hord_c : ∀ C : ℂ, nevanlinnaOrder (fun _ : ℂ ↦ C) ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
        fun C ↦ by
          have : (fun _ : ℂ ↦ C) = (Polynomial.C C).eval := funext fun _ ↦ by simp
          rw [this, nevanlinnaOrder_polynomial_eval]; exact zero_le
      have hord_ΔP : nevanlinnaOrder (fun z ↦ Complex.exp (ΔP.eval z)) ≤
          ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        rw [nevanlinnaOrder_cexp_polynomial_eval, hΔP_deg]
      have hord_ΔPc : nevanlinnaOrder (fun z ↦ Complex.exp (ΔPc.eval z)) ≤
          ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        rw [nevanlinnaOrder_cexp_polynomial_eval, hΔPc_deg]
      have hord_sum : nevanlinnaOrder (fun z ↦ Complex.exp ((ΔPc + ΔP).eval z)) ≤
          ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        rw [nevanlinnaOrder_cexp_polynomial_eval]
        exact Nat.cast_le.mpr
          ((Polynomial.natDegree_add_le ΔPc ΔP).trans (max_le hΔPc_deg.le hΔP_deg.le))
      have hm_ΔP :=
        meromorphic_of_differentiable (Complex.differentiable_exp.comp ΔP.differentiable)
      have hm_ΔPc :=
        meromorphic_of_differentiable (Complex.differentiable_exp.comp ΔPc.differentiable)
      have hm_sum := meromorphic_of_differentiable
        (Complex.differentiable_exp.comp (ΔPc + ΔP).differentiable)
      have hord_fac : nevanlinnaOrder fac ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        have h1 : nevanlinnaOrder (fun z ↦ 2 * Complex.exp (ΔP.eval z) - 3) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
          (nevanlinnaOrder_sub_le ((Meromorphic.const 2).mul hm_ΔP) (Meromorphic.const 3)).trans
            (max_le ((nevanlinnaOrder_mul_le (Meromorphic.const 2) hm_ΔP).trans
              (max_le (hord_c 2) hord_ΔP)) (hord_c 3))
        have h2 : nevanlinnaOrder (fun z ↦
              (2 * Complex.exp (ΔP.eval z) - 3) * Complex.exp (ΔPc.eval z)) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
          (nevanlinnaOrder_mul_le (((Meromorphic.const 2).mul hm_ΔP).sub (Meromorphic.const 3))
            hm_ΔPc).trans (max_le h1 hord_ΔPc)
        exact (nevanlinnaOrder_add_le (Meromorphic.const 1)
          ((((Meromorphic.const 2).mul hm_ΔP).sub (Meromorphic.const 3)).mul hm_ΔPc)).trans
          (max_le (hord_c 1) h2)
      have hord_rhs : nevanlinnaOrder rhs ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        have hneg : nevanlinnaOrder (fun z ↦ -Complex.exp ((ΔPc + ΔP).eval z)) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
          have hfn : (fun z ↦ -Complex.exp ((ΔPc + ΔP).eval z)) =
              (fun _ ↦ (-1 : ℂ)) * fun z ↦ Complex.exp ((ΔPc + ΔP).eval z) := by ext z; simp
          rw [hfn]
          exact (nevanlinnaOrder_mul_le (Meromorphic.const (-1)) hm_sum).trans
            (max_le (hord_c (-1)) hord_sum)
        have h3 : nevanlinnaOrder (fun z ↦ 3 * Complex.exp (ΔP.eval z)) ≤
            ((P.natDegree - 1 : ℕ) : ℝ≥0∞) :=
          (nevanlinnaOrder_mul_le (Meromorphic.const 3) hm_ΔP).trans (max_le (hord_c 3) hord_ΔP)
        have hrhs_eq : rhs = (-(fun z ↦ Complex.exp ((ΔPc + ΔP).eval z)) +
            fun z ↦ 3 * Complex.exp (ΔP.eval z)) - fun _ ↦ 2 := by
          ext z; simp [rhs]
        rw [hrhs_eq]
        exact (nevanlinnaOrder_sub_le (hm_sum.neg.add ((Meromorphic.const 3).mul hm_ΔP))
          (Meromorphic.const 2)).trans
          (max_le ((nevanlinnaOrder_add_le hm_sum.neg ((Meromorphic.const 3).mul hm_ΔP)).trans
            (max_le hneg h3)) (hord_c 2))
      -- Compare `exp(-polyShift P c)` with `fac * rhs⁻¹` codiscretely.
      have hcod : (fun z ↦ Complex.exp ((-(polyShift P c)).eval z)) =ᶠ[codiscrete ℂ]
          fac * rhs⁻¹ := by
        have hrhs_nz : ∀ᶠ z in codiscrete ℂ, rhs z ≠ 0 := by
          have h := not_eventuallyEq_codiscrete_zero_of_differentiable hrhs_diff hrhs0
          have hm_rhs := meromorphic_of_differentiable hrhs_diff
          exact hm_rhs.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ hz ↦
            h ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hm_rhs).mp ⟨z, hz⟩)
        filter_upwards [hrhs_nz] with z hz
        simp only [Pi.mul_apply, Pi.inv_apply, eval_neg, eval_polyShift]
        have h29z := h29 z
        have hmul := congrArg (fun w ↦ Complex.exp (-P.eval (z + c)) * w * (rhs z)⁻¹) h29z
        have hl : Complex.exp (-P.eval (z + c)) *
            (Complex.exp (P.eval (z + c)) * fac z) = fac z := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        rw [hl, mul_assoc, mul_inv_cancel₀ hz, mul_one] at hmul
        exact hmul.symm
      have hord_mul : nevanlinnaOrder (fac * rhs⁻¹) ≤ ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        have hinv : nevanlinnaOrder rhs⁻¹ = nevanlinnaOrder rhs :=
          nevanlinnaOrder_inv (meromorphic_of_differentiable hrhs_diff)
        exact (nevanlinnaOrder_mul_le (meromorphic_of_differentiable hfac_diff)
          (meromorphic_of_differentiable hrhs_diff).inv).trans
          (max_le hord_fac (hinv.le.trans hord_rhs))
      have hord_exp : nevanlinnaOrder (fun z ↦ Complex.exp ((-(polyShift P c)).eval z)) ≤
          ((P.natDegree - 1 : ℕ) : ℝ≥0∞) := by
        refine nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_
        have h1 := (nevanlinnaOrder_le_coe_iff.mp hord_mul) σ' hσ'
        refine h1.congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact (characteristic_congr_codiscrete hcod hr.ne').symm
      rw [nevanlinnaOrder_cexp_polynomial_eval, natDegree_neg, natDegree_polyShift,
        Nat.cast_le] at hord_exp
      omega

/-- **Theorem G (`[6]`, `main.tex:224-230`, `Remark 1.1`)**: alias of `lemma_2_4`. -/
theorem theorem_G {f a : ℂ → ℂ} {c : ℂ}
    (hf : Differentiable ℂ f) (hof : IsFiniteNevanlinnaOrder f)
    (hnp : ¬ Function.Periodic f c)
    (ha_diff : Differentiable ℂ a) (ha0 : a ≠ 0) (ha_per : Function.Periodic a c)
    (ha_sm : IsSmallFunction f a)
    (hsh₁ : ShareCM f (Δ_[c] f) a)
    (hsh₂ : ShareCM f ((Δ_[c])^[2] f) a) :
    Δ_[c] f = f :=
  lemma_2_4 hf hof hnp ha_diff ha0 ha_per ha_sm hsh₁ hsh₂

end Papers.arxiv_1507_08337
