module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. Pukhta, "Zygmund's type inequality to
   the polar derivative of a polynomial", arXiv:1502.05904, https://arxiv.org/abs/1502.05904.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Polynomial.MahlerMeasure

import PaperLib.Analysis.Polynomial.Norm
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Arestov's Mahler-Measure and $L^p$ ($p \ge 0$) Polar-Derivative Operator Inequality

This module formalizes V. V. Arestov's (1981) Mahler-measure and $L^p$ ($0 \le p$) unit-circle
inequalities for the polar-derivative linear operator
$L_{n,u}(Q) = n Q + (u - 1) X Q'$ ($\lvert u \rvert = 1$), providing the full $p \ge 0$ foundation
for the conjugate-reciprocal derivative double-integral bound in M. S. Pukhta, *Zygmund's type
inequality to the polar derivative of a polynomial* (`arXiv:1502.05904`), proved in Lean with
standard axioms:

1. **Unit-circle polar-derivative operator**: `polarDerivOp` as a $\mathbb{C}$-linear endomorphism
   of $\mathbb{C}[X]$, together with its unfolding and evaluation APIs.
2. **Disk-free Mahler-measure identity**: if all zeros of $Q$ satisfy $\lvert r \rvert \ge 1$ and
   coefficients above $n$ vanish, then $L_{n,u}(Q)$ also has no zeros in the open unit disk and
   $M(L_{n,u}(Q)) = n M(Q)$ (`mahlerMeasure_polarDerivOp_eq_of_one_le_roots`).
3. **General Mahler-measure inequality**: induction on the number of open-unit-disk zeros via
   Möbius reflection and Tonelli's theorem on $[0, 2\pi]^2$ establishes
   $M(L_{n,u}(Q)) \le n M(Q)$ (`mahlerMeasure_polarDerivOp_le`).
4. **Full $L^p$ ($0 \le p$) integral inequality**: applying the Mahler-measure bound to level shifts
   $P - \zeta$ and integrating $\mathrm{log}^+$ over polar coordinates yields
   $\int_0^{2\pi} \lvert n P(e^{i\theta}) + (u - 1) e^{i\theta} P'(e^{i\theta}) \rvert^p\,d\theta
   \le n^p \int_0^{2\pi} \lvert P(e^{i\theta}) \rvert^p\,d\theta$ for every $p \ge 0$
   (`arestov_integral_polarDerivOp_le`).

## Main declarations

- `Papers.«arxiv-1502.05904».polarDerivOp`, `Papers.«arxiv-1502.05904».polarDerivOp_def`,
  `Papers.«arxiv-1502.05904».eval_polarDerivOp`, `Papers.«arxiv-1502.05904».polarDerivOp_C`.
- `Papers.«arxiv-1502.05904».mahlerMeasure_polarDerivOp_eq_of_one_le_roots`,
  `Papers.«arxiv-1502.05904».mahlerMeasure_polarDerivOp_le`.
- `Papers.«arxiv-1502.05904».arestov_integral_polarDerivOp_le`.

## Source correspondence

- Section 2, Lemma 3 (line 221, $p \ge 0$ generality via Arestov's $L^p$ inequality for
  $n P(z) + (u - 1) z P'(z)$): `mahlerMeasure_polarDerivOp_le`, `arestov_integral_polarDerivOp_le`.
  See `README.md#formalization-notes` for the Lemma 3 integrand and $2\pi$ factor discrepancy.
-/

public section

noncomputable section

open Polynomial
open scoped ENNReal Polynomial Real

namespace Papers.arxiv_1502_05904

/-! ### Unit-Circle Polar-Derivative Linear Operator -/

/-- The unit-circle polar-derivative linear operator $L_{n,u}(Q) = n Q + (u - 1) X Q'$ on
$\mathbb{C}[X]$. -/
@[expose]
def polarDerivOp (n : ℕ) (u : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun Q := C (n : ℂ) * Q + C (u - 1) * X * Q.derivative
  map_add' P Q := by simp only [derivative_add]; ring
  map_smul' c Q := by
    simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply]
    ring

/-- Unfolding equation for `polarDerivOp`. -/
theorem polarDerivOp_def (n : ℕ) (u : ℂ) (Q : ℂ[X]) :
    polarDerivOp n u Q = C (n : ℂ) * Q + C (u - 1) * X * Q.derivative :=
  rfl

/-- Pointwise evaluation of `polarDerivOp n u Q` at `z : ℂ`. -/
@[simp, grind =]
theorem eval_polarDerivOp (n : ℕ) (u : ℂ) (Q : ℂ[X]) (z : ℂ) :
    (polarDerivOp n u Q).eval z =
      (n : ℂ) * Q.eval z + (u - 1) * z * Q.derivative.eval z := by
  simp [polarDerivOp_def, mul_assoc]

/-- Action of `polarDerivOp` on constant polynomials. -/
@[simp, grind =]
theorem polarDerivOp_C (n : ℕ) (u c : ℂ) :
    polarDerivOp n u (C c) = C ((n : ℂ) * c) := by
  simp [polarDerivOp_def, map_mul]

private lemma polarDerivOp_C_mul (n : ℕ) (u c : ℂ) (Q : ℂ[X]) :
    polarDerivOp n u (C c * Q) = C c * polarDerivOp n u Q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

/-! ### Step 1: Disk-Free Root Preservation and Mahler-Measure Identity -/

private lemma mahlerMeasure_eq_norm_eval_zero_of_one_le_roots {R : ℂ[X]}
    (h : ∀ r ∈ R.roots, 1 ≤ ‖r‖) :
    R.mahlerMeasure = ‖R.eval 0‖ := by
  by_cases hR : R = 0
  · simp [hR]
  have hev := congrArg norm ((IsAlgClosed.splits R).eval_eq_prod_roots (x := (0 : ℂ)))
  rw [norm_mul, Multiset.norm_prod, Multiset.map_map] at hev
  have hmap : R.roots.map (fun a : ℂ ↦ max 1 ‖a‖) =
      R.roots.map (norm ∘ fun a : ℂ ↦ (0 : ℂ) - a) :=
    Multiset.map_congr rfl fun r hr ↦ by simp [max_eq_right (h r hr)]
  rw [R.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmap, ← hev]

private lemma multiset_sum_lt_card_mul {s : Multiset ℝ} (hs : s ≠ 0) {c : ℝ}
    (h : ∀ x ∈ s, x < c) :
    s.sum < (s.card : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    have ha : a < c := h a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht
      simpa using ha
    · have ht_lt : t.sum < (t.card : ℝ) * c :=
        ih ht fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma one_sub_inv_re_eq_half {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    ((1 - u)⁻¹).re = 1 / 2 := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hsq_u : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply] at h
    linarith
  have hnsq_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
  have hnsq_eq : Complex.normSq (1 - u) = 2 * (1 - u.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  have hre_ne : 1 - u.re ≠ 0 := by linarith
  rw [Complex.inv_re, hnsq_eq, Complex.sub_re, Complex.one_re]
  field_simp [hre_ne]

private lemma div_sub_re_lt_half {ζ r : ℂ} (hζ : ‖ζ‖ < 1) (hr : 1 ≤ ‖r‖) :
    (ζ / (ζ - r)).re < 1 / 2 := by
  have hsub_ne : ζ - r ≠ 0 := by
    intro h0
    have heq : ζ = r := sub_eq_zero.mp h0
    linarith [heq ▸ hζ]
  have hnsq_pos : 0 < Complex.normSq (ζ - r) := Complex.normSq_pos.mpr hsub_ne
  have hdiff : 1 / 2 - (ζ / (ζ - r)).re =
      (‖r‖ ^ 2 - ‖ζ‖ ^ 2) / (2 * Complex.normSq (ζ - r)) := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq r, ← Complex.normSq_eq_norm_sq ζ]
    have hd : Complex.normSq (ζ - r) ≠ 0 := hnsq_pos.ne'
    field_simp [hd]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hnum_pos : 0 < ‖r‖ ^ 2 - ‖ζ‖ ^ 2 := by
    have hζ_sq : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    have hr_sq : 1 ≤ ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
    linarith
  have hpos : 0 < 1 / 2 - (ζ / (ζ - r)).re := by
    rw [hdiff]
    exact div_pos hnum_pos (by positivity)
  linarith

private lemma polarDerivOp_ne_zero_and_one_le_roots {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : ‖u‖ = 1)
    (hu1 : u ≠ 1) {Q : ℂ[X]} (hQ0 : Q ≠ 0) (hdeg : Q.natDegree ≤ n)
    (hroots : ∀ r ∈ Q.roots, 1 ≤ ‖r‖) :
    polarDerivOp n u Q ≠ 0 ∧ ∀ ζ ∈ (polarDerivOp n u Q).roots, 1 ≤ ‖ζ‖ := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_eval0 : Q.eval 0 ≠ 0 := by
    intro h0
    have hmem : (0 : ℂ) ∈ Q.roots := (mem_roots hQ0).mpr h0
    have h1 := hroots 0 hmem
    rw [norm_zero] at h1
    linarith
  have hL_eval0 : (polarDerivOp n u Q).eval 0 ≠ 0 := by
    rw [eval_polarDerivOp]
    simp [hn_ne, hQ_eval0]
  have hL0 : polarDerivOp n u Q ≠ 0 := fun h ↦ hL_eval0 (by simp [h])
  refine ⟨hL0, fun ζ hζ_mem ↦ ?_⟩
  by_contra! hζ_lt
  have hLζ : (polarDerivOp n u Q).eval ζ = 0 := (mem_roots hL0).mp hζ_mem
  have hQζ : Q.eval ζ ≠ 0 := fun h0 ↦
    not_le.mpr hζ_lt (hroots ζ ((mem_roots hQ0).mpr h0))
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hquot : ζ * (Q.derivative.eval ζ / Q.eval ζ) = (n : ℂ) / (1 - u) := by
    rw [eval_polarDerivOp] at hLζ
    field_simp [hQζ, h1u]
    linear_combination -hLζ
  have hRHS_re : ((n : ℂ) / (1 - u)).re = (n : ℝ) / 2 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
      one_sub_inv_re_eq_half hu hu1]
    ring
  have hmul_sum : ∀ m : Multiset ℂ,
      ζ * (m.map fun r ↦ 1 / (ζ - r)).sum = (m.map fun r ↦ ζ / (ζ - r)).sum := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        mul_add, mul_one_div, ih]
  have hre_sum : ∀ m : Multiset ℂ, m.sum.re = (m.map Complex.re).sum := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have hLHS_eq : ζ * (Q.derivative.eval ζ / Q.eval ζ) =
      (Q.roots.map fun r ↦ ζ / (ζ - r)).sum := by
    rw [(IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero hQζ, hmul_sum]
  have hLHS_re : (ζ * (Q.derivative.eval ζ / Q.eval ζ)).re =
      (Q.roots.map fun r ↦ (ζ / (ζ - r)).re).sum := by
    rw [hLHS_eq, hre_sum, Multiset.map_map]
    rfl
  have heq_re : (Q.roots.map fun r ↦ (ζ / (ζ - r)).re).sum = (n : ℝ) / 2 := by
    rw [← hLHS_re, hquot, hRHS_re]
  by_cases hroots_emp : Q.roots = 0
  · rw [hroots_emp, Multiset.map_zero, Multiset.sum_zero] at heq_re
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  · have hmap_ne : (Q.roots.map fun r ↦ (ζ / (ζ - r)).re) ≠ 0 := by
      simpa using hroots_emp
    have hlt := multiset_sum_lt_card_mul hmap_ne (c := 1 / 2) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact div_sub_re_lt_half hζ_lt (hroots r hr))
    rw [Multiset.card_map] at hlt
    have hcard : (Q.roots.card : ℝ) ≤ n := by
      exact_mod_cast (card_roots' Q).trans hdeg
    linarith

/-- **Disk-free Mahler-measure identity for `polarDerivOp`**: if `‖u‖ = 1`, all coefficients of
`Q` above `n` vanish, and every root `r` of `Q` satisfies `1 ≤ ‖r‖`, then
`M(polarDerivOp n u Q) = n M(Q)`. -/
theorem mahlerMeasure_polarDerivOp_eq_of_one_le_roots {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) {Q : ℂ[X]}
    (hdeg : ∀ j > n, Q.coeff j = 0) (hroots : ∀ r ∈ Q.roots, 1 ≤ ‖r‖) :
    (polarDerivOp n u Q).mahlerMeasure = (n : ℝ) * Q.mahlerMeasure := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hQ : Q = C (Q.coeff 0) :=
      eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (natDegree_le_iff_coeff_eq_zero.mpr hdeg))
    rw [hQ, polarDerivOp_C]
    simp
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  by_cases hu1 : u = 1
  · subst hu1
    have hL : polarDerivOp n 1 Q = C (n : ℂ) * Q := by simp [polarDerivOp_def]
    rw [hL, mahlerMeasure_mul, mahlerMeasure_const, Complex.norm_natCast]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hQ_nat : Q.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hdeg
  obtain ⟨_, hL_roots⟩ := polarDerivOp_ne_zero_and_one_le_roots hn1 hu hu1 hQ0 hQ_nat hroots
  rw [mahlerMeasure_eq_norm_eval_zero_of_one_le_roots hL_roots,
    mahlerMeasure_eq_norm_eval_zero_of_one_le_roots hroots, eval_polarDerivOp]
  simp

/-! ### Step 2: Möbius Reflection, Tonelli's Theorem, and General Mahler-Measure Bound -/

private lemma integral_log_norm_eval_eq {P : ℂ[X]} :
    ∫ x in (0 : ℝ)..2 * Real.pi, Real.log ‖P.eval (circleMap 0 1 x)‖ =
      2 * Real.pi * Real.log P.mahlerMeasure := by
  have havg : P.logMahlerMeasure =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, Real.log ‖P.eval (circleMap 0 1 x)‖ := by
    simp [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
  rw [P.logMahlerMeasure_eq_log_MahlerMeasure] at havg
  linarith [mul_inv_cancel_left₀ Real.two_pi_pos.ne'
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.log ‖P.eval (circleMap 0 1 x)‖),
    congrArg (2 * Real.pi * ·) havg]

private lemma log_norm_sub_nonneg {M t : ℝ} (hM1 : 1 ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    0 ≤ Real.log M - Real.log t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simpa using Real.log_nonneg hM1
  · exact sub_nonneg.mpr (Real.log_le_log ht_pos htM)

private lemma lintegral_log_sub_log_norm_eval {P : ℂ[X]} {M : ℝ} (hM1 : 1 ≤ M)
    (hMP : P.circleSupNorm ≤ M) :
    ∫⁻ x in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.log M - Real.log ‖P.eval (circleMap 0 1 x)‖) =
      ENNReal.ofReal (2 * Real.pi * (Real.log M - Real.log P.mahlerMeasure)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hnonneg : ∀ x : ℝ, 0 ≤ Real.log M - Real.log ‖P.eval (circleMap 0 1 x)‖ := fun x ↦ by
    have hx : ‖circleMap 0 1 x‖ = 1 := by simp [circleMap]
    exact log_norm_sub_nonneg hM1 (norm_nonneg _)
      ((P.norm_eval_le_circleSupNorm_of_norm_eq_one hx).trans hMP)
  have hint_log : MeasureTheory.Integrable
      (fun x ↦ Real.log ‖P.eval (circleMap 0 1 x)‖) μ := by
    have hi := P.intervalIntegrable_mahlerMeasure.1
    rwa [MeasureTheory.IntegrableOn] at hi
  have hint : MeasureTheory.Integrable
      (fun x ↦ Real.log M - Real.log ‖P.eval (circleMap 0 1 x)‖) μ :=
    (MeasureTheory.integrable_const (Real.log M)).sub hint_log
  change ∫⁻ x, ENNReal.ofReal (Real.log M - Real.log ‖P.eval (circleMap 0 1 x)‖) ∂μ = _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall hnonneg)]
  congr 1
  calc
    ∫ x, (Real.log M - Real.log ‖P.eval (circleMap 0 1 x)‖) ∂μ
      = ∫ x in (0 : ℝ)..2 * Real.pi,
          (Real.log M - Real.log ‖P.eval (circleMap 0 1 x)‖) :=
        (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
    _ = (∫ _x in (0 : ℝ)..2 * Real.pi, Real.log M) -
          ∫ x in (0 : ℝ)..2 * Real.pi, Real.log ‖P.eval (circleMap 0 1 x)‖ :=
        intervalIntegral.integral_sub intervalIntegrable_const P.intervalIntegrable_mahlerMeasure
    _ = 2 * Real.pi * (Real.log M - Real.log P.mahlerMeasure) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_log_norm_eval_eq]
        ring

private lemma ae_eval_circleMap_ne_zero {A : ℂ[X]} (hA : A ≠ 0) :
    ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      A.eval (circleMap 0 1 θ) ≠ 0 := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  refine Set.Finite.measure_zero ?_ _
  have hcompl : {θ : ℝ | θ ∈ Set.Ioc 0 (2 * Real.pi) → A.eval (circleMap 0 1 θ) ≠ 0}ᶜ =
      {θ ∈ Set.Ioc 0 (2 * Real.pi) | A.eval (circleMap 0 1 θ) = 0} := by
    ext θ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, Decidable.not_not]
  rw [hcompl]
  refine Set.Finite.of_finite_image (f := circleMap 0 1) (A.roots.finite_toSet.subset ?_) ?_
  · rintro z ⟨θ, ⟨_, heval⟩, rfl⟩
    exact (mem_roots hA).mpr heval
  · have hinj := injOn_circleMap_of_abs_sub_le (c := (0 : ℂ)) one_ne_zero (a := 0)
      (b := 2 * Real.pi) (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hinj
    exact hinj.mono fun θ hθ ↦ hθ.1

private lemma ae_linear_pencil_ne_zero {A B : ℂ[X]} (hA : A ≠ 0) :
    ∀ᵐ α : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      A - C (circleMap 0 1 α) * B ≠ 0 := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  refine Set.Finite.measure_zero ?_ _
  have hcompl : {α : ℝ | α ∈ Set.Ioc 0 (2 * Real.pi) → A - C (circleMap 0 1 α) * B ≠ 0}ᶜ =
      {α ∈ Set.Ioc 0 (2 * Real.pi) | A - C (circleMap 0 1 α) * B = 0} := by
    ext α; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, Decidable.not_not]
  rw [hcompl]
  refine Set.Subsingleton.finite fun α₁ h₁ α₂ h₂ ↦ ?_
  have hB : B ≠ 0 := by
    intro hB0
    apply hA
    simpa [hB0] using h₁.2
  have hdiff : C (circleMap 0 1 α₂ - circleMap 0 1 α₁) * B = 0 := by
    rw [map_sub, sub_mul]
    linear_combination h₁.2 - h₂.2
  have hC0 : C (circleMap 0 1 α₂ - circleMap 0 1 α₁) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right hB
  have heq : circleMap 0 1 α₁ = circleMap 0 1 α₂ :=
    (sub_eq_zero.mp (C_eq_zero.mp hC0)).symm
  have hinj := injOn_circleMap_of_abs_sub_le (c := (0 : ℂ)) one_ne_zero (a := 0)
    (b := 2 * Real.pi) (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hinj
  exact hinj h₁.1 h₂.1 heq

private lemma mobius_unit_circle {w ξ : ℂ} (hw : ‖w‖ < 1) (hξ : ‖ξ‖ = 1) :
    1 + starRingEnd ℂ w * ξ ≠ 0 ∧ ‖(ξ + w) / (1 + starRingEnd ℂ w * ξ)‖ = 1 := by
  have hd_pos : 0 < ‖1 + starRingEnd ℂ w * ξ‖ := by
    have hprod : ‖starRingEnd ℂ w * ξ‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, hξ, mul_one]
      exact hw
    have htri := norm_add_le (1 + starRingEnd ℂ w * ξ) (-(starRingEnd ℂ w * ξ))
    rw [add_neg_cancel_right, norm_one, norm_neg] at htri
    linarith
  have hd_ne : 1 + starRingEnd ℂ w * ξ ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  have hξ_sq : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq ξ
    rw [hξ, one_pow, Complex.normSq_apply] at h
    linarith
  have hnsq : Complex.normSq (ξ + w) = Complex.normSq (1 + starRingEnd ℂ w * ξ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    linear_combination (1 - w.re ^ 2 - w.im ^ 2) * hξ_sq
  have hnorm_eq : ‖ξ + w‖ = ‖1 + starRingEnd ℂ w * ξ‖ := by
    rw [Complex.norm_def, Complex.norm_def, hnsq]
  exact ⟨hd_ne, by rw [norm_div, hnorm_eq, div_self hd_pos.ne']⟩

/-- **Arestov's Mahler-measure inequality**: for `‖u‖ = 1` and any complex polynomial `Q` whose
coefficients above `n` vanish, `M(polarDerivOp n u Q) ≤ n M(Q)`. -/
theorem mahlerMeasure_polarDerivOp_le {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) {Q : ℂ[X]}
    (hdeg : ∀ j > n, Q.coeff j = 0) :
    (polarDerivOp n u Q).mahlerMeasure ≤ (n : ℝ) * Q.mahlerMeasure := by
  suffices ∀ k : ℕ, ∀ Q : ℂ[X], (∀ j > n, Q.coeff j = 0) →
      (Q.roots.filter fun r ↦ ‖r‖ < 1).card = k →
      (polarDerivOp n u Q).mahlerMeasure ≤ (n : ℝ) * Q.mahlerMeasure from
    this _ Q hdeg rfl
  intro k
  induction k with
  | zero =>
    intro Q hQdeg hcard
    have hemp : Q.roots.filter (fun r ↦ ‖r‖ < 1) = 0 := Multiset.card_eq_zero.mp hcard
    have hroots : ∀ r ∈ Q.roots, 1 ≤ ‖r‖ := fun r hr ↦ by
      by_contra! hlt
      have hmem : r ∈ Q.roots.filter (fun r ↦ ‖r‖ < 1) := Multiset.mem_filter.mpr ⟨hr, hlt⟩
      simp [hemp] at hmem
    exact (mahlerMeasure_polarDerivOp_eq_of_one_le_roots hu hQdeg hroots).le
  | succ k ih =>
    intro Q hQdeg hcard
    rcases eq_or_ne n 0 with rfl | hn0
    · have hQ : Q = C (Q.coeff 0) :=
        eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (natDegree_le_iff_coeff_eq_zero.mpr hQdeg))
      rw [hQ, polarDerivOp_C]
      simp
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    by_cases hA0 : polarDerivOp n u Q = 0
    · rw [hA0, mahlerMeasure_zero]
      exact mul_nonneg (Nat.cast_nonneg n) Q.mahlerMeasure_nonneg
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hfilt_ne : Q.roots.filter (fun r ↦ ‖r‖ < 1) ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨w, hw_filt⟩ := Multiset.exists_mem_of_ne_zero hfilt_ne
    obtain ⟨hw_mem, hw_lt⟩ := Multiset.mem_filter.mp hw_filt
    obtain ⟨H, hQH⟩ := dvd_iff_isRoot.mpr ((mem_roots hQ0).mp hw_mem)
    have hH0 : H ≠ 0 := fun h0 ↦ hQ0 (by simp [hQH, h0])
    have hQ_nat : Q.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr hQdeg
    have hH_nat : H.natDegree + 1 ≤ n := by
      have hmul : Q.natDegree = 1 + H.natDegree := by
        rw [hQH, natDegree_mul (X_sub_C_ne_zero w) hH0, natDegree_X_sub_C]
      omega
    have hH_card : (H.roots.filter fun r ↦ ‖r‖ < 1).card = k := by
      have hroots_eq : Q.roots = {w} + H.roots := by
        rw [hQH, roots_mul (hQH ▸ hQ0), roots_X_sub_C]
      have hfilt_eq : Q.roots.filter (fun r ↦ ‖r‖ < 1) =
          ({w} : Multiset ℂ).filter (fun r ↦ ‖r‖ < 1) +
            H.roots.filter (fun r ↦ ‖r‖ < 1) := by
        rw [hroots_eq, Multiset.filter_add]
      have hsing : ({w} : Multiset ℂ).filter (fun r ↦ ‖r‖ < 1) = {w} := by
        rw [Multiset.filter_singleton]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hw_lt h
      rw [hsing] at hfilt_eq
      have hc := congrArg Multiset.card hfilt_eq
      rw [hcard, Multiset.card_add, Multiset.card_singleton] at hc
      omega
    have hH_mahler : Q.mahlerMeasure = H.mahlerMeasure := by
      rw [hQH, mahlerMeasure_mul, mahlerMeasure_X_sub_C, max_eq_left hw_lt.le, one_mul]
    let A : ℂ[X] := polarDerivOp n u Q
    let B : ℂ[X] := polarDerivOp n u ((1 - C (starRingEnd ℂ w) * X) * H)
    have hpencil_le : ∀ ξ : ℂ, ‖ξ‖ = 1 →
        (A - C ξ * B).mahlerMeasure ≤
          ‖1 + starRingEnd ℂ w * ξ‖ * ((n : ℝ) * Q.mahlerMeasure) := fun ξ hξ ↦ by
      obtain ⟨hd_ne, hτ_norm⟩ := mobius_unit_circle hw_lt hξ
      let τ : ℂ := (ξ + w) / (1 + starRingEnd ℂ w * ξ)
      let Qξ : ℂ[X] := (X - C τ) * H
      have hQξ_ne : Qξ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero τ) hH0
      have hQξ_deg : ∀ j > n, Qξ.coeff j = 0 := fun j hj ↦ by
        refine coeff_eq_zero_of_natDegree_lt ?_
        have hnat : Qξ.natDegree = 1 + H.natDegree := by
          dsimp [Qξ]
          rw [natDegree_mul (X_sub_C_ne_zero τ) hH0, natDegree_X_sub_C]
        omega
      have hQξ_card : (Qξ.roots.filter fun r ↦ ‖r‖ < 1).card = k := by
        have hroots_eq : Qξ.roots = {τ} + H.roots := by
          change ((X - C τ) * H).roots = {τ} + H.roots
          rw [roots_mul hQξ_ne, roots_X_sub_C]
        have hsing : ({τ} : Multiset ℂ).filter (fun r ↦ ‖r‖ < 1) = 0 := by
          rw [Multiset.filter_singleton]
          exact ite_eq_right_iff.mpr fun hlt ↦ absurd hτ_norm (by dsimp [τ] at hlt; linarith)
        rw [hroots_eq, Multiset.filter_add, hsing, zero_add]
        exact hH_card
      have hQξ_mahler : Qξ.mahlerMeasure = Q.mahlerMeasure := by
        dsimp [Qξ]
        rw [mahlerMeasure_mul, mahlerMeasure_X_sub_C, hτ_norm, max_self, one_mul, hH_mahler]
      have hih := ih Qξ hQξ_deg hQξ_card
      rw [hQξ_mahler] at hih
      have hlin_poly : Q - C ξ * ((1 - C (starRingEnd ℂ w) * X) * H) =
          C (1 + starRingEnd ℂ w * ξ) * Qξ := by
        rw [hQH]
        dsimp [Qξ, τ]
        have hcancel : C (1 + starRingEnd ℂ w * ξ) *
            C ((ξ + w) / (1 + starRingEnd ℂ w * ξ)) = C (ξ + w) := by
          rw [← map_mul, mul_div_cancel₀ _ hd_ne]
        calc
          (X - C w) * H - C ξ * ((1 - C (starRingEnd ℂ w) * X) * H)
            = ((1 + C (starRingEnd ℂ w) * C ξ) * X - (C ξ + C w)) * H := by ring
          _ = (C (1 + starRingEnd ℂ w * ξ) * X - C (ξ + w)) * H := by
              simp only [map_add, map_mul, map_one]
          _ = (C (1 + starRingEnd ℂ w * ξ) * X -
                C (1 + starRingEnd ℂ w * ξ) * C ((ξ + w) / (1 + starRingEnd ℂ w * ξ))) * H := by
              rw [hcancel]
          _ = C (1 + starRingEnd ℂ w * ξ) *
                ((X - C ((ξ + w) / (1 + starRingEnd ℂ w * ξ))) * H) := by ring
      have hAB : A - C ξ * B = C (1 + starRingEnd ℂ w * ξ) * polarDerivOp n u Qξ := by
        dsimp [A, B]
        rw [← polarDerivOp_C_mul, ← map_sub, hlin_poly, polarDerivOp_C_mul]
      rw [hAB, mahlerMeasure_mul, mahlerMeasure_const]
      exact mul_le_mul_of_nonneg_left hih (norm_nonneg _)
    let M : ℝ := max 1 (max (A.circleSupNorm + B.circleSupNorm + 1)
      (2 * ((n : ℝ) * Q.mahlerMeasure) + 1))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_AB : A.circleSupNorm + B.circleSupNorm ≤ M :=
      (by linarith :
        A.circleSupNorm + B.circleSupNorm ≤ A.circleSupNorm + B.circleSupNorm + 1).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hM_A : A.circleSupNorm ≤ M :=
      (le_add_of_nonneg_right B.circleSupNorm_nonneg).trans hM_AB
    have hM_nQ : 2 * ((n : ℝ) * Q.mahlerMeasure) ≤ M :=
      (by linarith : 2 * ((n : ℝ) * Q.mahlerMeasure) ≤
        2 * ((n : ℝ) * Q.mahlerMeasure) + 1).trans ((le_max_right _ _).trans (le_max_right _ _))
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    let g : ℝ → ℝ → ℝ≥0∞ := fun θ α ↦
      ENNReal.ofReal (Real.log M -
        Real.log ‖A.eval (circleMap 0 1 θ) - circleMap 0 1 α * B.eval (circleMap 0 1 θ)‖)
    have hg_meas : Measurable (Function.uncurry g) := by
      refine ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp ?_))
      have hcont : Continuous fun p : ℝ × ℝ ↦
          ‖A.eval (circleMap 0 1 p.1) - circleMap 0 1 p.2 * B.eval (circleMap 0 1 p.1)‖ := by
        fun_prop
      exact hcont.measurable
    have hupper_ae : ∀ᵐ θ : ℝ ∂μ,
        ∫⁻ α, g θ α ∂μ ≤
          ENNReal.ofReal (2 * Real.pi) *
            ENNReal.ofReal (Real.log M - Real.log ‖A.eval (circleMap 0 1 θ)‖) := by
      filter_upwards [ae_eval_circleMap_ne_zero hA0] with θ hθ_ne
      let a : ℂ := A.eval (circleMap 0 1 θ)
      let b : ℂ := B.eval (circleMap 0 1 θ)
      let L : ℂ[X] := C (-b) * X + C a
      have hz_norm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      have hL_sup : L.circleSupNorm ≤ M := by
        have htri : L.circleSupNorm ≤ ‖b‖ + ‖a‖ := by
          refine (circleSupNorm_add_le (C (-b) * X) (C a)).trans ?_
          rw [circleSupNorm_C_mul, circleSupNorm_X, mul_one, circleSupNorm_C, norm_neg]
        have ha_le := A.norm_eval_le_circleSupNorm_of_norm_eq_one hz_norm
        have hb_le := B.norm_eval_le_circleSupNorm_of_norm_eq_one hz_norm
        linarith
      have hL_eval : ∀ α : ℝ, g θ α =
          ENNReal.ofReal (Real.log M - Real.log ‖L.eval (circleMap 0 1 α)‖) := fun α ↦ by
        have hev : L.eval (circleMap 0 1 α) = a - circleMap 0 1 α * b := by
          dsimp [L]
          rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
          ring
        dsimp [g, a, b]
        rw [hev]
      simp_rw [hL_eval]
      change ∫⁻ α in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.log M - Real.log ‖L.eval (circleMap 0 1 α)‖) ≤ _
      rw [lintegral_log_sub_log_norm_eval hM1 hL_sup, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hθ_ne
      have ha_le_L : ‖a‖ ≤ L.mahlerMeasure := by
        dsimp [L]
        rw [mahlerMeasure_C_mul_X_add_C, norm_neg]
        exact le_max_right _ _
      linarith [Real.log_le_log ha_pos ha_le_L]
    have hupper : ∫⁻ θ, ∫⁻ α, g θ α ∂μ ∂μ ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 * (Real.log M - Real.log A.mahlerMeasure)) := by
      calc
        ∫⁻ θ, ∫⁻ α, g θ α ∂μ ∂μ
          ≤ ∫⁻ θ, ENNReal.ofReal (2 * Real.pi) *
              ENNReal.ofReal (Real.log M - Real.log ‖A.eval (circleMap 0 1 θ)‖) ∂μ :=
            MeasureTheory.lintegral_mono_ae hupper_ae
        _ = ENNReal.ofReal (2 * Real.pi) *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (Real.log M - Real.log ‖A.eval (circleMap 0 1 θ)‖) := by
            rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
        _ = ENNReal.ofReal (4 * Real.pi ^ 2 * (Real.log M - Real.log A.mahlerMeasure)) := by
            rw [lintegral_log_sub_log_norm_eval hM1 hM_A,
              ← ENNReal.ofReal_mul Real.two_pi_pos.le]
            congr 1
            ring
    have hnQ_pos : 0 < (n : ℝ) * Q.mahlerMeasure :=
      mul_pos hn_pos (mahlerMeasure_pos_of_ne_zero hQ0)
    have hlower_ae : ∀ᵐ α : ℝ ∂μ,
        ENNReal.ofReal (2 * Real.pi * (Real.log M -
          Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ -
          Real.log ((n : ℝ) * Q.mahlerMeasure))) ≤
          ∫⁻ θ, g θ α ∂μ := by
      filter_upwards [ae_linear_pencil_ne_zero (B := B) hA0] with α hPα_ne
      let ξ : ℂ := circleMap 0 1 α
      have hξ_norm : ‖ξ‖ = 1 := by simp [ξ, circleMap]
      let Pα : ℂ[X] := A - C ξ * B
      have hPα_sup : Pα.circleSupNorm ≤ M := by
        have htri : Pα.circleSupNorm ≤ A.circleSupNorm + B.circleSupNorm := by
          refine (A.circleSupNorm_sub_le (C ξ * B)).trans ?_
          rw [circleSupNorm_C_mul, hξ_norm, one_mul]
        exact htri.trans hM_AB
      have hg_eq : ∀ θ : ℝ, g θ α =
          ENNReal.ofReal (Real.log M - Real.log ‖Pα.eval (circleMap 0 1 θ)‖) := fun θ ↦ by
        dsimp [g, Pα, ξ]
        simp
      simp_rw [hg_eq]
      change _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.log M - Real.log ‖Pα.eval (circleMap 0 1 θ)‖)
      rw [lintegral_log_sub_log_norm_eval hM1 hPα_sup]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
      obtain ⟨hd_ne, _⟩ := mobius_unit_circle hw_lt hξ_norm
      have hd_pos : 0 < ‖1 + starRingEnd ℂ w * ξ‖ := norm_pos_iff.mpr hd_ne
      have hlog_le := Real.log_le_log (mahlerMeasure_pos_of_ne_zero hPα_ne)
        (hpencil_le ξ hξ_norm)
      rw [Real.log_mul hd_pos.ne' hnQ_pos.ne'] at hlog_le
      dsimp [Pα, ξ] at hlog_le
      linarith
    let W : ℂ[X] := C (starRingEnd ℂ w) * X + C 1
    have hW_mahler : W.mahlerMeasure = 1 := by
      dsimp [W]
      rw [mahlerMeasure_C_mul_X_add_C, Complex.norm_conj, norm_one, max_eq_right hw_lt.le]
    have hW_eval_norm : ∀ α : ℝ,
        ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ = ‖W.eval (circleMap 0 1 α)‖ := fun α ↦ by
      simp [W, add_comm]
    have hlog_W_int : ∫ α in (0 : ℝ)..2 * Real.pi,
        Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ = 0 := by
      simp_rw [hW_eval_norm]
      rw [integral_log_norm_eval_eq, hW_mahler, Real.log_one, mul_zero]
    have hlower_fn_nonneg : ∀ α : ℝ,
        0 ≤ 2 * Real.pi * (Real.log M -
          Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ -
          Real.log ((n : ℝ) * Q.mahlerMeasure)) := fun α ↦ by
      have hξ_norm : ‖circleMap 0 1 α‖ = 1 := by simp [circleMap]
      obtain ⟨hd_ne, _⟩ := mobius_unit_circle hw_lt hξ_norm
      have hd_pos : 0 < ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ := norm_pos_iff.mpr hd_ne
      have hd_le : ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ ≤ 2 := by
        have htri := norm_add_le (1 : ℂ) (starRingEnd ℂ w * circleMap 0 1 α)
        rw [norm_one, norm_mul, Complex.norm_conj, hξ_norm, mul_one] at htri
        linarith
      have hprod_le : ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ * ((n : ℝ) * Q.mahlerMeasure) ≤ M :=
        (mul_le_mul_of_nonneg_right hd_le hnQ_pos.le).trans hM_nQ
      have hlog_le := Real.log_le_log (mul_pos hd_pos hnQ_pos) hprod_le
      rw [Real.log_mul hd_pos.ne' hnQ_pos.ne'] at hlog_le
      exact mul_nonneg Real.two_pi_pos.le (by linarith)
    have hlower : ENNReal.ofReal
        (4 * Real.pi ^ 2 * (Real.log M - Real.log ((n : ℝ) * Q.mahlerMeasure))) ≤
          ∫⁻ α, ∫⁻ θ, g θ α ∂μ ∂μ := by
      have hW_int : MeasureTheory.Integrable
          (fun α ↦ Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖) μ := by
        simp_rw [hW_eval_norm]
        exact W.intervalIntegrable_mahlerMeasure.1
      have hfn_int : MeasureTheory.Integrable
          (fun α ↦ 2 * Real.pi * (Real.log M -
            Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ -
            Real.log ((n : ℝ) * Q.mahlerMeasure))) μ :=
        (((MeasureTheory.integrable_const (Real.log M)).sub hW_int).sub
          (MeasureTheory.integrable_const _)).const_mul (2 * Real.pi)
      have hlhs_eq : ∫⁻ α, ENNReal.ofReal (2 * Real.pi * (Real.log M -
          Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ -
          Real.log ((n : ℝ) * Q.mahlerMeasure))) ∂μ =
          ENNReal.ofReal
            (4 * Real.pi ^ 2 * (Real.log M - Real.log ((n : ℝ) * Q.mahlerMeasure))) := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfn_int
          (Filter.Eventually.of_forall hlower_fn_nonneg)]
        congr 1
        have hintW' : IntervalIntegrable
            (fun α ↦ Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖)
            MeasureTheory.volume 0 (2 * Real.pi) := by
          simp_rw [hW_eval_norm]
          exact W.intervalIntegrable_mahlerMeasure
        calc
          ∫ α, 2 * Real.pi * (Real.log M -
              Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ -
              Real.log ((n : ℝ) * Q.mahlerMeasure)) ∂μ
            = ∫ α in (0 : ℝ)..2 * Real.pi, 2 * Real.pi * (Real.log M -
                Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖ -
                Real.log ((n : ℝ) * Q.mahlerMeasure)) :=
              (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
          _ = 2 * Real.pi * (((∫ _α in (0 : ℝ)..2 * Real.pi, Real.log M) -
                ∫ α in (0 : ℝ)..2 * Real.pi,
                  Real.log ‖1 + starRingEnd ℂ w * circleMap 0 1 α‖) -
                ∫ _α in (0 : ℝ)..2 * Real.pi, Real.log ((n : ℝ) * Q.mahlerMeasure)) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_sub (intervalIntegrable_const.sub hintW')
                  intervalIntegrable_const,
                intervalIntegral.integral_sub intervalIntegrable_const hintW']
          _ = 4 * Real.pi ^ 2 * (Real.log M - Real.log ((n : ℝ) * Q.mahlerMeasure)) := by
              rw [hlog_W_int, intervalIntegral.integral_const, intervalIntegral.integral_const,
                sub_zero, smul_eq_mul, smul_eq_mul]
              ring
      rw [← hlhs_eq]
      exact MeasureTheory.lintegral_mono_ae hlower_ae
    have hswap : ∫⁻ θ, ∫⁻ α, g θ α ∂μ ∂μ = ∫⁻ α, ∫⁻ θ, g θ α ∂μ ∂μ :=
      MeasureTheory.lintegral_lintegral_swap hg_meas.aemeasurable
    have hineq : ENNReal.ofReal
        (4 * Real.pi ^ 2 * (Real.log M - Real.log ((n : ℝ) * Q.mahlerMeasure))) ≤
          ENNReal.ofReal (4 * Real.pi ^ 2 * (Real.log M - Real.log A.mahlerMeasure)) :=
      hlower.trans (hswap.symm.trans_le hupper)
    have hA_pos : 0 < A.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hA0
    have hA_le_M : A.mahlerMeasure ≤ M := A.mahlerMeasure_le_circleSupNorm.trans hM_A
    have hrhs_nn : 0 ≤ 4 * Real.pi ^ 2 * (Real.log M - Real.log A.mahlerMeasure) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log hA_pos hA_le_M))
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hineq
    have hpi2_pos : 0 < 4 * Real.pi ^ 2 := by positivity
    have hlog_ineq : Real.log A.mahlerMeasure ≤ Real.log ((n : ℝ) * Q.mahlerMeasure) := by
      nlinarith
    exact (Real.log_le_log_iff hA_pos hnQ_pos).mp hlog_ineq

/-! ### Step 3: From Mahler Measure of Shifts to the $L^p$ ($p \ge 0$) Integral Inequality -/

private lemma mahlerMeasure_rpow_le_circleAverage {P : ℂ[X]} (hP : P ≠ 0) {p : ℝ} (hp : 0 < p) :
    2 * Real.pi * P.mahlerMeasure ^ p ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (circleMap 0 1 θ)‖ ^ p := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]; infer_instance
  have : NeZero (MeasureTheory.volume (Set.uIoc 0 (2 * Real.pi))) := ⟨by simp [Real.pi_pos]⟩
  have hae_ne : ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      P.eval (circleMap 0 1 θ) ≠ 0 := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact ae_eval_circleMap_ne_zero hP
  have hexp_ae : ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      Real.exp (p * Real.log ‖P.eval (circleMap 0 1 θ)‖) = ‖P.eval (circleMap 0 1 θ)‖ ^ p := by
    filter_upwards [hae_ne] with θ hθ
    rw [mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hθ)]
  have hcont_p : Continuous fun θ : ℝ ↦ ‖P.eval (circleMap 0 1 θ)‖ ^ p :=
    (Real.continuous_rpow_const hp.le).comp (by fun_prop)
  have hint_log : MeasureTheory.IntegrableOn
      (fun θ ↦ p * Real.log ‖P.eval (circleMap 0 1 θ)‖) (Set.uIoc 0 (2 * Real.pi)) := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact P.intervalIntegrable_mahlerMeasure.1.const_mul p
  have hint_exp : MeasureTheory.IntegrableOn
      (fun θ ↦ Real.exp (p * Real.log ‖P.eval (circleMap 0 1 θ)‖))
      (Set.uIoc 0 (2 * Real.pi)) :=
    (MeasureTheory.integrable_congr hexp_ae).mpr hcont_p.integrableOn_uIoc
  have hjensen := convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp) hint_log hint_exp
  have havg_log : ⨍ θ in (0 : ℝ)..2 * Real.pi, p * Real.log ‖P.eval (circleMap 0 1 θ)‖ =
      p * Real.log P.mahlerMeasure := by
    rw [MeasureTheory.average_eq, MeasureTheory.integral_const_mul, smul_eq_mul, mul_left_comm]
    congr 1
    rw [← smul_eq_mul, ← MeasureTheory.average_eq,
      ← Real.circleAverage_eq_intervalAverage (f := fun z ↦ Real.log ‖P.eval z‖),
      ← Polynomial.logMahlerMeasure_def, P.logMahlerMeasure_eq_log_MahlerMeasure]
  have havg_rpow : ⨍ θ in (0 : ℝ)..2 * Real.pi,
      Real.exp (p * Real.log ‖P.eval (circleMap 0 1 θ)‖) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (circleMap 0 1 θ)‖ ^ p := by
    rw [MeasureTheory.average_congr hexp_ae,
      ← Real.circleAverage_eq_intervalAverage (f := fun z ↦ ‖P.eval z‖ ^ p),
      Real.circleAverage_def, smul_eq_mul]
  have hpow_eq : Real.exp (p * Real.log P.mahlerMeasure) = P.mahlerMeasure ^ p := by
    rw [mul_comm, ← Real.rpow_def_of_pos (mahlerMeasure_pos_of_ne_zero hP)]
  change Real.exp (⨍ θ in (0 : ℝ)..2 * Real.pi, p * Real.log ‖P.eval (circleMap 0 1 θ)‖) ≤
    ⨍ θ in (0 : ℝ)..2 * Real.pi, Real.exp (p * Real.log ‖P.eval (circleMap 0 1 θ)‖) at hjensen
  rw [havg_log, hpow_eq, havg_rpow] at hjensen
  linarith [mul_le_mul_of_nonneg_left hjensen Real.two_pi_pos.le,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne'
      (∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (circleMap 0 1 θ)‖ ^ p)]

private lemma integral_posLog_le_of_mahlerMeasure_shifts_le {L P : ℂ[X]}
    (hL_deg : 1 ≤ L.natDegree) (hP_deg : 1 ≤ P.natDegree)
    (hmahler : ∀ ζ : ℂ, (L - C ζ).mahlerMeasure ≤ (P - C ζ).mahlerMeasure)
    {r : ℝ} (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖L.eval (circleMap 0 1 θ)‖) ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖P.eval (circleMap 0 1 θ)‖) := by
  let M : ℝ := max 1 (max L.circleSupNorm P.circleSupNorm + r + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hL_r_M : L.circleSupNorm + r ≤ M := by
    linarith [le_max_left L.circleSupNorm P.circleSupNorm,
      le_max_right (1 : ℝ) (max L.circleSupNorm P.circleSupNorm + r + 1)]
  have hP_r_M : P.circleSupNorm + r ≤ M := by
    linarith [le_max_right L.circleSupNorm P.circleSupNorm,
      le_max_right (1 : ℝ) (max L.circleSupNorm P.circleSupNorm + r + 1)]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have htonelli : ∀ Q : ℂ[X], 1 ≤ Q.natDegree → Q.circleSupNorm + r ≤ M →
      ∫⁻ ψ, ENNReal.ofReal (2 * Real.pi *
          (Real.log M - Real.log (Q - C ((r : ℂ) * circleMap 0 1 ψ)).mahlerMeasure)) ∂μ =
        ENNReal.ofReal (2 * Real.pi * (2 * Real.pi * (Real.log M - Real.log r) -
          ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖))) ∧
        0 ≤ 2 * Real.pi * (2 * Real.pi * (Real.log M - Real.log r) -
          ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := by
    intro Q _ hQM
    let gQ : ℝ → ℝ → ℝ≥0∞ := fun θ ψ ↦
      ENNReal.ofReal (Real.log M -
        Real.log ‖Q.eval (circleMap 0 1 θ) - (r : ℂ) * circleMap 0 1 ψ‖)
    have hgQ_meas : Measurable (Function.uncurry gQ) := by
      refine ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp ?_))
      have hcont : Continuous fun p : ℝ × ℝ ↦
          ‖Q.eval (circleMap 0 1 p.1) - (r : ℂ) * circleMap 0 1 p.2‖ := by fun_prop
      exact hcont.measurable
    have hinner_theta : ∀ ψ : ℝ, ∫⁻ θ, gQ θ ψ ∂μ =
        ENNReal.ofReal (2 * Real.pi *
          (Real.log M - Real.log (Q - C ((r : ℂ) * circleMap 0 1 ψ)).mahlerMeasure)) := fun ψ ↦ by
      let Qψ : ℂ[X] := Q - C ((r : ℂ) * circleMap 0 1 ψ)
      have hQψ_sup : Qψ.circleSupNorm ≤ M := by
        have htri := Q.circleSupNorm_sub_le (C ((r : ℂ) * circleMap 0 1 ψ))
        have hc_norm : ‖(r : ℂ) * circleMap 0 1 ψ‖ = r := by
          rw [norm_mul, Complex.norm_of_nonneg hr.le]
          simp [circleMap]
        rw [circleSupNorm_C, hc_norm] at htri
        exact htri.trans hQM
      have heq : ∀ θ : ℝ, gQ θ ψ =
          ENNReal.ofReal (Real.log M - Real.log ‖Qψ.eval (circleMap 0 1 θ)‖) := fun θ ↦ by
        simp [gQ, Qψ]
      simp_rw [heq]
      exact lintegral_log_sub_log_norm_eval hM1 hQψ_sup
    have hpt_nn : ∀ θ : ℝ,
        0 ≤ Real.log M - Real.log r - Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖) := fun θ ↦ by
      have hz_norm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      have ha_le : ‖Q.eval (circleMap 0 1 θ)‖ ≤ Q.circleSupNorm :=
        Q.norm_eval_le_circleSupNorm_of_norm_eq_one hz_norm
      have hmax_le : max r ‖Q.eval (circleMap 0 1 θ)‖ ≤ M :=
        max_le (by linarith [Q.circleSupNorm_nonneg]) (by linarith)
      have hmax_eq : max r ‖Q.eval (circleMap 0 1 θ)‖ =
          r * max 1 (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖) := by
        rw [mul_max_of_nonneg _ _ hr.le, mul_one, mul_inv_cancel_left₀ hr.ne']
      have hlog_eq : Real.log (max r ‖Q.eval (circleMap 0 1 θ)‖) =
          Real.log r + Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖) := by
        rw [hmax_eq, Real.log_mul hr.ne' (by positivity),
          Real.posLog_eq_log_max_one (by positivity)]
      have hlog_le := Real.log_le_log (lt_max_of_lt_left hr) hmax_le
      linarith
    have hinner_psi : ∀ θ : ℝ, ∫⁻ ψ, gQ θ ψ ∂μ =
        ENNReal.ofReal (2 * Real.pi *
          (Real.log M - Real.log r - Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖))) := fun θ ↦ by
      let a : ℂ := Q.eval (circleMap 0 1 θ)
      let Rpoly : ℂ[X] := C (r : ℂ) * X + C (-a)
      have hz_norm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      have hR_sup : Rpoly.circleSupNorm ≤ M := by
        have htri : Rpoly.circleSupNorm ≤ r + ‖a‖ := by
          refine (circleSupNorm_add_le (C (r : ℂ) * X) (C (-a))).trans ?_
          rw [circleSupNorm_C_mul, circleSupNorm_X, mul_one, circleSupNorm_C, norm_neg,
            Complex.norm_of_nonneg hr.le]
        have ha_le := Q.norm_eval_le_circleSupNorm_of_norm_eq_one hz_norm
        linarith
      have heq : ∀ ψ : ℝ, gQ θ ψ =
          ENNReal.ofReal (Real.log M - Real.log ‖Rpoly.eval (circleMap 0 1 ψ)‖) := fun ψ ↦ by
        dsimp [gQ, Rpoly, a]
        congr 2
        rw [eval_add, eval_mul, eval_C, eval_X, eval_C, ← sub_eq_add_neg, norm_sub_rev]
      simp_rw [heq]
      change ∫⁻ ψ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.log M - Real.log ‖Rpoly.eval (circleMap 0 1 ψ)‖) = _
      rw [lintegral_log_sub_log_norm_eval hM1 hR_sup]
      have hR_mahler : Real.log Rpoly.mahlerMeasure =
          Real.log r + Real.posLog (r⁻¹ * ‖a‖) := by
        dsimp [Rpoly]
        rw [mahlerMeasure_C_mul_X_add_C, Complex.norm_of_nonneg hr.le, norm_neg]
        have hmax_eq : max r ‖a‖ = r * max 1 (r⁻¹ * ‖a‖) := by
          rw [mul_max_of_nonneg _ _ hr.le, mul_one, mul_inv_cancel_left₀ hr.ne']
        rw [hmax_eq, Real.log_mul hr.ne' (by positivity),
          Real.posLog_eq_log_max_one (by positivity)]
      rw [hR_mahler]
      congr 2
      ring
    have hcont_pos : Continuous fun θ : ℝ ↦ Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖) := by
      fun_prop
    have hcont_fn : Continuous fun θ : ℝ ↦
        2 * Real.pi * (Real.log M - Real.log r -
          Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := by
      fun_prop
    have hint_fn : MeasureTheory.Integrable
        (fun θ ↦ 2 * Real.pi * (Real.log M - Real.log r -
          Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖))) μ :=
      (hcont_fn.intervalIntegrable 0 (2 * Real.pi)).1
    have houter_theta : ∫⁻ θ, ∫⁻ ψ, gQ θ ψ ∂μ ∂μ =
        ENNReal.ofReal (2 * Real.pi * (2 * Real.pi * (Real.log M - Real.log r) -
          ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖))) := by
      simp_rw [hinner_psi]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_fn
        (Filter.Eventually.of_forall fun θ ↦ mul_nonneg Real.two_pi_pos.le (hpt_nn θ))]
      congr 1
      calc
        ∫ θ, 2 * Real.pi * (Real.log M - Real.log r -
            Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) ∂μ
          = ∫ θ in (0 : ℝ)..2 * Real.pi, 2 * Real.pi * (Real.log M - Real.log r -
              Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) :=
            (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
        _ = 2 * Real.pi * ((∫ _θ in (0 : ℝ)..2 * Real.pi, (Real.log M - Real.log r)) -
              ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_sub intervalIntegrable_const
                (hcont_pos.intervalIntegrable 0 (2 * Real.pi))]
        _ = 2 * Real.pi * (2 * Real.pi * (Real.log M - Real.log r) -
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hnn_int : 0 ≤ 2 * Real.pi * (2 * Real.pi * (Real.log M - Real.log r) -
        ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := by
      have hle : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖) ≤
          ∫ _θ in (0 : ℝ)..2 * Real.pi, (Real.log M - Real.log r) :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hcont_pos.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
          fun θ _ ↦ by linarith [hpt_nn θ]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hle)
    refine ⟨?_, hnn_int⟩
    rw [← MeasureTheory.lintegral_congr hinner_theta,
      ← MeasureTheory.lintegral_lintegral_swap hgQ_meas.aemeasurable, houter_theta]
  obtain ⟨hL_eq, hL_nn⟩ := htonelli L hL_deg hL_r_M
  obtain ⟨hP_eq, _⟩ := htonelli P hP_deg hP_r_M
  have hshift_ne : ∀ Q : ℂ[X], 1 ≤ Q.natDegree → ∀ ζ : ℂ, Q - C ζ ≠ 0 := by
    intro Q hQ ζ h0
    have heq : Q = C ζ := sub_eq_zero.mp h0
    rw [heq, natDegree_C] at hQ
    omega
  have hmono : ∫⁻ ψ, ENNReal.ofReal (2 * Real.pi *
      (Real.log M - Real.log (P - C ((r : ℂ) * circleMap 0 1 ψ)).mahlerMeasure)) ∂μ ≤
      ∫⁻ ψ, ENNReal.ofReal (2 * Real.pi *
        (Real.log M - Real.log (L - C ((r : ℂ) * circleMap 0 1 ψ)).mahlerMeasure)) ∂μ := by
    refine MeasureTheory.lintegral_mono fun ψ ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    have hL_pos := mahlerMeasure_pos_of_ne_zero (hshift_ne L hL_deg ((r : ℂ) * circleMap 0 1 ψ))
    have hlog := Real.log_le_log hL_pos (hmahler ((r : ℂ) * circleMap 0 1 ψ))
    linarith
  rw [hP_eq, hL_eq] at hmono
  have hreal := (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hmono
  nlinarith [Real.two_pi_pos]

private lemma hasDerivAt_rpow_mul_log_sub {p a r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t ↦ p * t ^ p * (Real.log a - Real.log t) + t ^ p)
      (p ^ 2 * r ^ (p - 1) * (Real.log a - Real.log r)) r := by
  have ht1 : HasDerivAt (fun t ↦ p * t ^ p) (p * (p * r ^ (p - 1))) r :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')).const_mul p
  have ht2 : HasDerivAt (fun t ↦ Real.log a - Real.log t) (0 - r⁻¹) r :=
    (hasDerivAt_const r (Real.log a)).sub (Real.hasDerivAt_log hr.ne')
  have ht3 : HasDerivAt (fun t ↦ t ^ p) (p * r ^ (p - 1)) r :=
    Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')
  have hsum := (ht1.mul ht2).add ht3
  refine hsum.congr_deriv ?_
  have hrp : r ^ p = r ^ (p - 1) * r := by
    have h := Real.rpow_add_one hr.ne' (p - 1)
    rwa [sub_add_cancel] at h
  rw [hrp]
  field_simp [hr.ne']
  ring

private lemma lintegral_rpow_mul_posLog_eq {p R₀ a : ℝ} (hp : 0 < p) (ha0 : 0 ≤ a)
    (haR : a ≤ R₀) :
    ∫⁻ r in Set.Ioc (0 : ℝ) R₀,
        ENNReal.ofReal (p ^ 2 * r ^ (p - 1) * Real.posLog (r⁻¹ * a)) =
      ENNReal.ofReal (a ^ p) := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow hp.ne']
  let fn : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (p ^ 2 * r ^ (p - 1) * Real.posLog (r⁻¹ * a))
  have hunion_R : Set.Ioc (0 : ℝ) R₀ = Set.Ioc 0 a ∪ Set.Ioc a R₀ :=
    (Set.Ioc_union_Ioc_eq_Ioc ha_pos.le haR).symm
  have hdisj_R : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a R₀) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hzero_tail : ∫⁻ r in Set.Ioc a R₀, fn r = 0 := by
    have hcongr : ∀ r ∈ Set.Ioc a R₀, fn r = 0 := fun r hr ↦ by
      have hr_pos : 0 < r := ha_pos.trans hr.1
      have hquot_le : |r⁻¹ * a| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact inv_mul_le_one_of_le₀ hr.1.le hr_pos.le
      simp [fn, (Real.posLog_eq_zero_iff _).mpr hquot_le]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hcongr]
    simp
  change ∫⁻ r in Set.Ioc (0 : ℝ) R₀, fn r = ENNReal.ofReal (a ^ p)
  rw [hunion_R, MeasureTheory.lintegral_union measurableSet_Ioc hdisj_R, hzero_tail, add_zero]
  let c : ℕ → ℝ := fun m ↦ a / ((m : ℝ) + 2)
  let s : ℕ → Set ℝ := fun m ↦ Set.Ioc (c m) a
  have hc_pos : ∀ m : ℕ, 0 < c m := fun m ↦ div_pos ha_pos (by positivity)
  have hc_lt : ∀ m : ℕ, c m < a := fun m ↦
    div_lt_self ha_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hs_mono : Monotone s := fun m₁ m₂ hm ↦ by
    refine Set.Ioc_subset_Ioc_left ?_
    exact div_le_div_of_nonneg_left ha_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hm 2)
  have hs_union : (⋃ m : ℕ, s m) = Set.Ioc (0 : ℝ) a := by
    ext r
    simp only [Set.mem_iUnion, s, Set.mem_Ioc]
    refine ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨(hc_pos m).trans hm1, hm2⟩, fun ⟨hr0, hra⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (a / r)
    refine ⟨m, ?_, hra⟩
    dsimp [c]
    rw [div_lt_iff₀ (by positivity)]
    have hmr : a < (m : ℝ) * r := (div_lt_iff₀ hr0).mp hm
    nlinarith
  rw [← hs_union, MeasureTheory.setLIntegral_iUnion_of_directed fn hs_mono.directed_le]
  let F : ℝ → ℝ := fun t ↦ p * t ^ p * (Real.log a - Real.log t) + t ^ p
  have hFa : F a = a ^ p := by simp [F]
  have hstep : ∀ m : ℕ, ∫⁻ r in s m, fn r = ENNReal.ofReal (a ^ p - F (c m)) ∧
      0 ≤ a ^ p - F (c m) ∧ 0 ≤ F (c m) := fun m ↦ by
    let hreal_fn : ℝ → ℝ := fun r ↦ p ^ 2 * r ^ (p - 1) * (Real.log a - Real.log r)
    have hcm_pos : 0 < c m := hc_pos m
    have hcm_le : c m ≤ a := (hc_lt m).le
    have hcongr : ∀ r ∈ s m, fn r = ENNReal.ofReal (hreal_fn r) := fun r hr ↦ by
      have hr_pos : 0 < r := hcm_pos.trans hr.1
      have h1_le : 1 ≤ |r⁻¹ * a| := by
        rw [abs_of_nonneg (by positivity)]
        exact (one_le_inv_mul₀ hr_pos).mpr hr.2
      dsimp [fn, hreal_fn]
      rw [Real.posLog_eq_log h1_le, Real.log_mul (inv_ne_zero hr_pos.ne') ha_pos.ne',
        Real.log_inv]
      ring_nf
    have hcont_on : ContinuousOn hreal_fn (Set.uIcc (c m) a) := by
      rw [Set.uIcc_of_le hcm_le]
      intro r hr
      have hr_ne : r ≠ 0 := (hcm_pos.trans_le hr.1).ne'
      refine ContinuousAt.continuousWithinAt ?_
      dsimp [hreal_fn]
      exact ((continuousAt_const.mul (Real.continuousAt_rpow_const r (p - 1)
        (Or.inl hr_ne))).mul (continuousAt_const.sub (Real.continuousAt_log hr_ne)))
    have hint_on : IntervalIntegrable hreal_fn MeasureTheory.volume (c m) a :=
      hcont_on.intervalIntegrable
    have hnn_on : ∀ r ∈ s m, 0 ≤ hreal_fn r := fun r hr ↦ by
      have hr_pos : 0 < r := hcm_pos.trans hr.1
      exact mul_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg hr_pos.le _))
        (sub_nonneg.mpr (Real.log_le_log hr_pos hr.2))
    have hftc : ∫ r in (c m)..a, hreal_fn r = a ^ p - F (c m) := by
      have hd : ∀ r ∈ Set.uIcc (c m) a, HasDerivAt F (hreal_fn r) r := fun r hr ↦ by
        rw [Set.uIcc_of_le hcm_le] at hr
        exact hasDerivAt_rpow_mul_log_sub (hcm_pos.trans_le hr.1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_on, hFa]
    have hsub_nn : 0 ≤ a ^ p - F (c m) := by
      rw [← hftc]
      exact intervalIntegral.integral_nonneg hcm_le fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hgt
        · exact mul_nonneg (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg hcm_pos.le _))
            (sub_nonneg.mpr (Real.log_le_log hcm_pos hcm_le))
        · exact hnn_on r ⟨hgt, hr.2⟩
    have hFcm_nn : 0 ≤ F (c m) := by
      dsimp [F]
      exact add_nonneg (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hcm_pos.le p))
        (sub_nonneg.mpr (Real.log_le_log hcm_pos hcm_le))) (Real.rpow_nonneg hcm_pos.le p)
    have hlint : ∫⁻ r in s m, fn r = ENNReal.ofReal (a ^ p - F (c m)) := by
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hcongr,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on.1
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall hnn_on)),
        ← intervalIntegral.integral_of_le hcm_le, hftc]
    exact ⟨hlint, hsub_nn, hFcm_nn⟩
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    obtain ⟨hlint, _, hFcm_nn⟩ := hstep m
    rw [hlint]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let B : ℝ := max 1 (3 * a ^ p / (ε : ℝ))
    have hB1 : 1 ≤ B := le_max_left _ _
    have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨m, hm⟩ := exists_nat_gt (B ^ (2 / p))
    let x : ℝ := (m : ℝ) + 2
    have hx1 : 1 < x := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hB_lt_x : B ^ (2 / p) ≤ x := by linarith
    have hB_le_xp2 : B ≤ x ^ (p / 2) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hB1) _) hB_lt_x
        (half_pos hp).le
      have hmul_p : 2 / p * (p / 2) = 1 := by field_simp [hp.ne']
      rw [← Real.rpow_mul (zero_le_one.trans hB1), hmul_p, Real.rpow_one] at hr
      exact hr
    have hlog_x : p * Real.log x + 1 ≤ 3 * x ^ (p / 2) := by
      have hexp := Real.add_one_le_exp ((p / 2) * Real.log x)
      rw [mul_comm (p / 2), ← Real.rpow_def_of_pos hx_pos] at hexp
      have h1_le : 1 ≤ x ^ (p / 2) := Real.one_le_rpow hx1.le (half_pos hp).le
      linarith
    have hF_le : F (c m) ≤ (ε : ℝ) := by
      have hlog_div : Real.log a - Real.log (c m) = Real.log x := by
        dsimp [c, x]
        rw [Real.log_div ha_pos.ne' hx_pos.ne']
        ring
      have hcp : (c m) ^ p = a ^ p / x ^ p := Real.div_rpow ha_pos.le hx_pos.le p
      have hF_eq : F (c m) = (a ^ p / x ^ p) * (p * Real.log x + 1) := by
        dsimp [F]
        rw [hlog_div, hcp]
        ring
      have hxp_split : x ^ p = x ^ (p / 2) * x ^ (p / 2) := by
        rw [← Real.rpow_add hx_pos, add_halves]
      have hxp2_pos : 0 < x ^ (p / 2) := Real.rpow_pos_of_pos hx_pos _
      calc
        F (c m) = (a ^ p / x ^ p) * (p * Real.log x + 1) := hF_eq
        _ ≤ (a ^ p / x ^ p) * (3 * x ^ (p / 2)) :=
            mul_le_mul_of_nonneg_left hlog_x (by positivity)
        _ = 3 * a ^ p / x ^ (p / 2) := by
            rw [hxp_split]
            field_simp [hxp2_pos.ne']
        _ ≤ (ε : ℝ) := by
            rw [div_le_iff₀ hxp2_pos]
            have h3 : 3 * a ^ p / (ε : ℝ) ≤ x ^ (p / 2) :=
              (le_max_right _ _).trans hB_le_xp2
            rw [div_le_iff₀ hε_pos] at h3
            linarith
    obtain ⟨hlint, hsub_nn, _⟩ := hstep m
    have hle_sup : ENNReal.ofReal (a ^ p - F (c m)) ≤ ⨆ i : ℕ, ∫⁻ r in s i, fn r :=
      hlint ▸ le_iSup (fun i : ℕ ↦ ∫⁻ r in s i, fn r) m
    calc
      ENNReal.ofReal (a ^ p)
        ≤ ENNReal.ofReal ((a ^ p - F (c m)) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (a ^ p - F (c m)) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add hsub_nn hε_pos.le
      _ ≤ (⨆ i : ℕ, ∫⁻ r in s i, fn r) + ε := by
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr

/-- **Arestov's $L^p$ polar-derivative operator inequality** ($p \ge 0$): for every real $p \ge 0$,
every `u : ℂ` with `‖u‖ = 1`, and every complex polynomial `P` whose coefficients above `n` vanish,
$\int_0^{2\pi} |n P(e^{i\theta}) + (u - 1) e^{i\theta} P'(e^{i\theta})|^p\,d\theta
\le n^p \int_0^{2\pi} |P(e^{i\theta})|^p\,d\theta$. -/
theorem arestov_integral_polarDerivOp_le {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {P : ℂ[X]}
    (hdeg : ∀ k > n, P.coeff k = 0) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (u - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
            P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p ≤
      (n : ℝ) ^ p *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · have hP : P = C (P.coeff 0) :=
      eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (natDegree_le_iff_coeff_eq_zero.mpr hdeg))
    rw [hP, derivative_C]
    simp [Real.zero_rpow hp_pos.ne']
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_c_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rcases Nat.eq_zero_or_pos P.natDegree with hP_const | hP_deg
  · have hP : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hP_const
    rw [hP, derivative_C]
    have hfun : (fun θ : ℝ ↦
        ‖(n : ℂ) * (C (P.coeff 0)).eval (Complex.exp ((θ : ℂ) * Complex.I)) +
          (u - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
            (0 : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) =
        fun θ : ℝ ↦ (n : ℝ) ^ p *
          ‖(C (P.coeff 0)).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
      ext θ
      simp [Real.mul_rpow hn_pos.le (norm_nonneg _)]
    rw [hfun, intervalIntegral.integral_const_mul]
  let L : ℂ[X] := C ((n : ℂ)⁻¹) * polarDerivOp n u P
  have hLP_eval : ∀ θ : ℝ,
      ‖(n : ℂ) * P.eval (Complex.exp ((θ : ℂ) * Complex.I)) +
        (u - 1) * Complex.exp ((θ : ℂ) * Complex.I) *
          P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p =
        (n : ℝ) ^ p * ‖L.eval (circleMap 0 1 θ)‖ ^ p := fun θ ↦ by
    have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
    rw [← hcm, ← eval_polarDerivOp]
    have hmul : (polarDerivOp n u P).eval (circleMap 0 1 θ) =
        (n : ℂ) * L.eval (circleMap 0 1 θ) := by
      dsimp [L]
      rw [eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hn_c_ne, one_mul]
    rw [hmul, norm_mul, Complex.norm_natCast, Real.mul_rpow hn_pos.le (norm_nonneg _)]
  have hP_cm : ∀ θ : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p =
        ‖P.eval (circleMap 0 1 θ)‖ ^ p := fun θ ↦ by
    simp [circleMap]
  simp_rw [hLP_eval, hP_cm, intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le p)
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_deg
  rcases Nat.eq_zero_or_pos L.natDegree with hL_const | hL_deg
  · have hL_eq : L = C (L.coeff 0) := eq_C_of_natDegree_eq_zero hL_const
    have hc_le : ‖L.coeff 0‖ ≤ P.mahlerMeasure := by
      have hm := mahlerMeasure_polarDerivOp_le hu hdeg
      have hLm : L.mahlerMeasure = (n : ℝ)⁻¹ * (polarDerivOp n u P).mahlerMeasure := by
        dsimp [L]
        rw [mahlerMeasure_mul, mahlerMeasure_const, norm_inv, Complex.norm_natCast]
      have hcm : L.mahlerMeasure = ‖L.coeff 0‖ := by
        conv_lhs => rw [hL_eq, mahlerMeasure_const]
      rw [hcm] at hLm
      rw [hLm]
      exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hn_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hn_pos.ne' _)
    have hevL : ∀ θ : ℝ, ‖L.eval (circleMap 0 1 θ)‖ ^ p = ‖L.coeff 0‖ ^ p := fun θ ↦ by
      conv_lhs => rw [hL_eq, eval_C]
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖L.eval (circleMap 0 1 θ)‖ ^ p
        = 2 * Real.pi * ‖L.coeff 0‖ ^ p := by
          simp_rw [hevL]
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ 2 * Real.pi * P.mahlerMeasure ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hc_le hp_pos.le)
            Real.two_pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (circleMap 0 1 θ)‖ ^ p :=
          mahlerMeasure_rpow_le_circleAverage hP_ne hp_pos
  · have hmahler_shifts : ∀ ζ : ℂ, (L - C ζ).mahlerMeasure ≤ (P - C ζ).mahlerMeasure := fun ζ ↦ by
      have hPζ_deg : ∀ k > n, (P - C ζ).coeff k = 0 := fun k hk ↦ by
        have hk0 : k ≠ 0 := by omega
        rw [coeff_sub, hdeg k hk, coeff_C_of_ne_zero hk0, sub_zero]
      have hshift_op : polarDerivOp n u (P - C ζ) = C (n : ℂ) * (L - C ζ) := by
        rw [map_sub, polarDerivOp_C]
        dsimp [L]
        rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn_c_ne, map_one, one_mul, map_mul]
      have hm := mahlerMeasure_polarDerivOp_le hu hPζ_deg
      rw [hshift_op, mahlerMeasure_mul, mahlerMeasure_const, Complex.norm_natCast] at hm
      exact le_of_mul_le_mul_left hm hn_pos
    let R₀ : ℝ := max 1 (max L.circleSupNorm P.circleSupNorm)
    have hL_R₀ : L.circleSupNorm ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hP_R₀ : P.circleSupNorm ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
    let μ_θ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let μ_r : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 R₀)
    have : MeasureTheory.IsFiniteMeasure μ_θ := by dsimp [μ_θ]; infer_instance
    have : MeasureTheory.IsFiniteMeasure μ_r := by dsimp [μ_r]; infer_instance
    let K_fn : ℂ[X] → ℝ → ℝ → ℝ≥0∞ := fun Q r θ ↦
      ENNReal.ofReal (p ^ 2 * r ^ (p - 1) * Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖))
    have hK_meas : ∀ Q : ℂ[X], Measurable (Function.uncurry (K_fn Q)) := fun Q ↦ by
      refine ENNReal.measurable_ofReal.comp ?_
      refine ((measurable_const.mul (measurable_fst.pow_const (p - 1))).mul ?_)
      refine Real.continuous_posLog.measurable.comp (measurable_fst.inv.mul ?_)
      have hcont : Continuous fun x : ℝ × ℝ ↦ ‖Q.eval (circleMap 0 1 x.2)‖ := by fun_prop
      exact hcont.measurable
    have hK_eval : ∀ Q : ℂ[X], Q.circleSupNorm ≤ R₀ →
        ∫⁻ r, ∫⁻ θ, K_fn Q r θ ∂μ_θ ∂μ_r =
          ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q.eval (circleMap 0 1 θ)‖ ^ p) := by
      intro Q hQR
      rw [MeasureTheory.lintegral_lintegral_swap (hK_meas Q).aemeasurable]
      have hinner_r : ∀ θ : ℝ, ∫⁻ r, K_fn Q r θ ∂μ_r =
          ENNReal.ofReal (‖Q.eval (circleMap 0 1 θ)‖ ^ p) := fun θ ↦ by
        have hz_norm : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
        exact lintegral_rpow_mul_posLog_eq hp_pos (norm_nonneg _)
          ((Q.norm_eval_le_circleSupNorm_of_norm_eq_one hz_norm).trans hQR)
      simp_rw [hinner_r]
      have hcont_Qp : Continuous fun θ : ℝ ↦ ‖Q.eval (circleMap 0 1 θ)‖ ^ p :=
        (Real.continuous_rpow_const hp_pos.le).comp (by fun_prop)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont_Qp.intervalIntegrable 0 (2 * Real.pi)).1
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hinner_theta_eq : ∀ Q : ℂ[X], ∀ r : ℝ, 0 < r →
        ∫⁻ θ, K_fn Q r θ ∂μ_θ =
          ENNReal.ofReal (p ^ 2 * r ^ (p - 1)) *
            ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * Real.pi,
              Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := by
      intro Q r hr
      have hcoef_nn : 0 ≤ p ^ 2 * r ^ (p - 1) :=
        mul_nonneg (sq_nonneg p) (Real.rpow_nonneg hr.le _)
      have hsplit : ∀ θ : ℝ, K_fn Q r θ =
          ENNReal.ofReal (p ^ 2 * r ^ (p - 1)) *
            ENNReal.ofReal (Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) := fun θ ↦
        ENNReal.ofReal_mul hcoef_nn
      simp_rw [hsplit]
      have hcont_pl : Continuous fun θ : ℝ ↦ Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖) := by
        fun_prop
      have hmeas_pl : Measurable fun θ : ℝ ↦
          ENNReal.ofReal (Real.posLog (r⁻¹ * ‖Q.eval (circleMap 0 1 θ)‖)) :=
        ENNReal.measurable_ofReal.comp hcont_pl.measurable
      rw [MeasureTheory.lintegral_const_mul _ hmeas_pl,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (hcont_pl.intervalIntegrable 0 (2 * Real.pi)).1
          (Filter.Eventually.of_forall fun _ ↦ Real.posLog_nonneg),
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hmono_r : ∫⁻ r, ∫⁻ θ, K_fn L r θ ∂μ_θ ∂μ_r ≤ ∫⁻ r, ∫⁻ θ, K_fn P r θ ∂μ_θ ∂μ_r := by
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
      rw [hinner_theta_eq L r hr.1, hinner_theta_eq P r hr.1]
      gcongr
      exact integral_posLog_le_of_mahlerMeasure_shifts_le hL_deg hP_deg hmahler_shifts hr.1
    rw [hK_eval L hL_R₀, hK_eval P hP_R₀] at hmono_r
    have hrhs_nn : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖P.eval (circleMap 0 1 θ)‖ ^ p :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hmono_r

end Papers.arxiv_1502_05904

end
