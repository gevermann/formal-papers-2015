module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Aydemir and O. Sh. Mukhtarov,
   "$\alpha$-Parameterized Differential Transform Method", arXiv:1507.03803 (v1),
   https://arxiv.org/abs/1507.03803. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Classical and α-Parameterized Differential Transform Foundations

Definitions and core properties for Sections 2 and 3 of K. Aydemir and O. Sh. Mukhtarov,
*$\alpha$-Parameterized Differential Transform Method* (`arXiv:1507.03803v1`, `Submision.tex`,
lines 255–338), formalized on Mathlib's `iteratedDeriv`, `iteratedDerivWithin`,
`taylorCoeffWithin`, `FormalMultilinearSeries`, `HasFPowerSeriesOnBall`, and `AnalyticOn`.

## Main declarations

- **Classical differential transform (Section 2)**:
  `DiffTransform.classicalDTM`,
  `DiffTransform.classicalDTM_def`,
  `DiffTransform.classicalDTM_eq_taylorCoeffWithin`,
  `DiffTransform.classicalDTM_zero`,
  `DiffTransform.classicalInverseDTM`,
  `DiffTransform.classicalInverseDTM_def`,
  `DiffTransform.classicalInverseDTM_self`,
  `DiffTransform.hasSum_classicalDTM_of_hasFPowerSeriesOnBall`,
  `DiffTransform.summable_classicalDTM_of_hasFPowerSeriesOnBall`,
  `DiffTransform.classicalInverseDTM_classicalDTM_eq`,
  `DiffTransform.classicalInverseDTM_classicalDTM_eq_of_analyticOn`.
- **Classical fundamental operations i)–v)**:
  `DiffTransform.classicalDTM_add`,
  `DiffTransform.classicalDTM_sub`,
  `DiffTransform.classicalDTM_const_mul`,
  `DiffTransform.classicalDTM_iteratedDeriv`,
  `DiffTransform.classicalDTM_iteratedDeriv_ascFactorial`,
  `DiffTransform.classicalDTM_pow`,
  `DiffTransform.classicalDTM_pow_zero`,
  `DiffTransform.classicalDTM_sub_pow`,
  `DiffTransform.classicalDTM_pow_ne_kronecker`,
  `DiffTransform.classicalDTM_mul`.
- **α-Parameterized differential transform (Section 3)**:
  `DiffTransform.endpointDTM`,
  `DiffTransform.endpointDTM_def`,
  `DiffTransform.endpointDTM_eq_iteratedDerivWithin_div`,
  `DiffTransform.endpointDTM_zero`,
  `DiffTransform.endpointDTM_congr`,
  `DiffTransform.endpointDTM_eq_classicalDTM`,
  `DiffTransform.alphaCenter`,
  `DiffTransform.alphaCenter_def`,
  `DiffTransform.alphaCenter_zero`,
  `DiffTransform.alphaCenter_one`,
  `DiffTransform.alphaCenter_zero_one`,
  `DiffTransform.alphaCenter_mem_Icc`,
  `DiffTransform.alphaDTM`,
  `DiffTransform.alphaDTM_def`,
  `DiffTransform.alphaDTM_zero_index`,
  `DiffTransform.alphaDTM_congr`,
  `DiffTransform.alphaDTM_eq_classicalDTM`,
  `DiffTransform.alphaInverseDTM`,
  `DiffTransform.alphaInverseDTM_def`,
  `DiffTransform.alphaInverseDTM_center`,
  `DiffTransform.alphaApprox`,
  `DiffTransform.alphaApprox_def`,
  `DiffTransform.alphaApprox_center`,
  `DiffTransform.alphaInverseDTMTrunc`,
  `DiffTransform.alphaInverseDTMTrunc_def`,
  `DiffTransform.alphaInverseDTMTrunc_zero`,
  `DiffTransform.alphaInverseDTMTrunc_succ`,
  `DiffTransform.alphaInverseDTMTrunc_center`,
  `DiffTransform.alphaApproxTrunc`,
  `DiffTransform.alphaApproxTrunc_def`,
  `DiffTransform.alphaApproxTrunc_zero`,
  `DiffTransform.alphaApproxTrunc_succ`,
  `DiffTransform.alphaApproxTrunc_center`,
  `DiffTransform.tendsto_alphaApproxTrunc`.
- **Endpoint specialization & smoothness boundary**:
  `DiffTransform.alphaDTM_one`,
  `DiffTransform.alphaDTM_zero`,
  `DiffTransform.summable_alphaDTM_one`,
  `DiffTransform.alphaApprox_one_eq`,
  `DiffTransform.summable_alphaDTM_zero`,
  `DiffTransform.alphaApprox_zero_eq`,
  `DiffTransform.counterexample_alphaApprox_one_expNegInvGlue`,
  `DiffTransform.exists_smooth_alphaApprox_one_ne`,
  `DiffTransform.counterexample_alphaApprox_zero_expNegInvGlue`,
  `DiffTransform.exists_smooth_alphaApprox_zero_ne`.

## Source correspondence

From `Submision.tex` (`arXiv:1507.03803v1`, lines 255–338):
- Section 2 (Eqs. (1)–(3)): `DiffTransform.classicalDTM`,
  `DiffTransform.classicalInverseDTM`,
  `DiffTransform.hasSum_classicalDTM_of_hasFPowerSeriesOnBall`,
  `DiffTransform.classicalInverseDTM_classicalDTM_eq`,
  `DiffTransform.classicalInverseDTM_classicalDTM_eq_of_analyticOn`.
- Section 2, items i)–v): `DiffTransform.classicalDTM_add`,
  `DiffTransform.classicalDTM_sub`,
  `DiffTransform.classicalDTM_const_mul`,
  `DiffTransform.classicalDTM_iteratedDeriv`,
  `DiffTransform.classicalDTM_iteratedDeriv_ascFactorial`,
  `DiffTransform.classicalDTM_pow`,
  `DiffTransform.classicalDTM_pow_zero`,
  `DiffTransform.classicalDTM_sub_pow`,
  `DiffTransform.classicalDTM_mul`.
- Section 3 (Eqs. (4)–(5), Definition 1, Eq. (6)): `DiffTransform.endpointDTM`,
  `DiffTransform.alphaCenter`,
  `DiffTransform.alphaDTM`,
  `DiffTransform.alphaInverseDTM`,
  `DiffTransform.alphaApprox`.
- Section 3, Remark 1: `DiffTransform.alphaDTM_one`,
  `DiffTransform.alphaDTM_zero`,
  `DiffTransform.alphaApprox_one_eq`,
  `DiffTransform.alphaApprox_zero_eq`.
- Section 3, Remark 2 (Eq. (7)):
  `DiffTransform.alphaInverseDTMTrunc`,
  `DiffTransform.alphaApproxTrunc`,
  `DiffTransform.tendsto_alphaApproxTrunc`.

## Formalization notes

Two statement discrepancies occur in `arXiv:1507.03803v1` Sections 2–3 (`Submision.tex`):
1. **Section 2, item iv (lines 279–284)**: States `F(k) = δ(k - m)` for `f(x) = x^m` even when the
   expansion center `x₀` in Eqs. (1)–(2) is nonzero; the Kronecker formula holds for `x₀ = 0`
   (`classicalDTM_pow_zero`) or `(x - x₀)^m` (`classicalDTM_sub_pow`), while general `x₀` requires
   the binomial formula `classicalDTM_pow` (refuted at `x₀ = 1, m = 1, k = 0` by
   `classicalDTM_pow_ne_kronecker`).
2. **Section 3, Remark 1 (lines 324–329)**: Claims $\widetilde{f_\alpha}(x) = f(x)$ at
   `α = 0, 1` under the standing `C^∞` hypothesis without assuming real analyticity inside the
   radius of convergence (`alphaApprox_one_eq`, `alphaApprox_zero_eq`); `expNegInvGlue` on `[0, 1]`
   and `fun t ↦ expNegInvGlue (1 - t)` give `C^∞` counterexamples with convergent series
   (`exists_smooth_alphaApprox_one_ne`, `exists_smooth_alphaApprox_zero_ne`).
-/

@[expose] public section

open scoped ContDiff Nat Topology

namespace Papers.arxiv_1507_03803.DiffTransform

section ClassicalDTM

/-- The `k`-th classical differential transform of `f : ℝ → ℝ` at `x₀ : ℝ`, defined as
`iteratedDeriv k f x₀ / k !`. -/
noncomputable def classicalDTM (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k f x₀ / k !

/-- Unfolding lemma for `classicalDTM`. -/
theorem classicalDTM_def (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM f x₀ k = iteratedDeriv k f x₀ / k ! :=
  rfl

/-- The classical differential transform agrees with `taylorCoeffWithin` on `Set.univ`. -/
theorem classicalDTM_eq_taylorCoeffWithin (f : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM f x₀ k = taylorCoeffWithin f k Set.univ x₀ := by
  simp [classicalDTM, taylorCoeffWithin, iteratedDerivWithin_univ, div_eq_inv_mul]

/-- The zeroth classical differential transform at `x₀` equals `f x₀`. -/
@[simp, grind =]
theorem classicalDTM_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    classicalDTM f x₀ 0 = f x₀ := by
  simp [classicalDTM]

/-- The classical inverse differential transform of a coefficient sequence `F : ℕ → ℝ`
centered at `x₀ : ℝ`, evaluated at `x : ℝ`. -/
noncomputable def classicalInverseDTM (F : ℕ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∑' k, F k * (x - x₀) ^ k

/-- Unfolding lemma for `classicalInverseDTM`. -/
theorem classicalInverseDTM_def (F : ℕ → ℝ) (x₀ x : ℝ) :
    classicalInverseDTM F x₀ x = ∑' k, F k * (x - x₀) ^ k :=
  rfl

/-- Evaluating the classical inverse differential transform at its center yields `F 0`. -/
@[simp, grind =]
theorem classicalInverseDTM_self (F : ℕ → ℝ) (x₀ : ℝ) :
    classicalInverseDTM F x₀ x₀ = F 0 := by
  rw [classicalInverseDTM_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- If `f` has a power series expansion on `Metric.eball x₀ r` and `x` lies in that ball, then
its classical differential transform series at `x` has sum `f x`. -/
theorem hasSum_classicalDTM_of_hasFPowerSeriesOnBall
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {x₀ x : ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p x₀ r) (hx : x ∈ Metric.eball x₀ r) :
    HasSum (fun k ↦ classicalDTM f x₀ k * (x - x₀) ^ k) (f x) := by
  have hsum := hp.hasSum_sub hx
  refine hsum.congr_fun fun k ↦ ?_
  have hfact := hp.factorial_smul (1 : ℝ) k
  simp only [nsmul_eq_mul] at hfact
  have hp_eval : (p k fun _ ↦ x - x₀) = (x - x₀) ^ k * (p k fun _ ↦ 1) := by
    have hsmul : (fun _ : Fin k ↦ x - x₀) = fun _ : Fin k ↦ (x - x₀) • (1 : ℝ) := by
      ext
      simp
    rw [hsmul, ContinuousMultilinearMap.map_smul_univ (p k) (fun _ ↦ x - x₀) (fun _ ↦ (1 : ℝ))]
    simp
  have hp_one : (p k fun _ ↦ 1) = iteratedDeriv k f x₀ / k ! := by
    rw [eq_div_iff (by positivity), mul_comm, hfact, iteratedDeriv_eq_iteratedFDeriv]
  rw [hp_eval, hp_one, classicalDTM_def, mul_comm]

/-- If `f` has a power series expansion on `Metric.eball x₀ r` and `x` lies in that ball, then
its classical differential transform series at `x` is summable. -/
theorem summable_classicalDTM_of_hasFPowerSeriesOnBall
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {x₀ x : ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p x₀ r) (hx : x ∈ Metric.eball x₀ r) :
    Summable (fun k ↦ classicalDTM f x₀ k * (x - x₀) ^ k) :=
  (hasSum_classicalDTM_of_hasFPowerSeriesOnBall hp hx).summable

/-- On any ball where `f` admits a power series expansion, the classical inverse differential
transform of `classicalDTM f x₀` recovers `f x`. -/
theorem classicalInverseDTM_classicalDTM_eq
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {x₀ x : ℝ} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p x₀ r) (hx : x ∈ Metric.eball x₀ r) :
    classicalInverseDTM (classicalDTM f x₀) x₀ x = f x :=
  (hasSum_classicalDTM_of_hasFPowerSeriesOnBall hp hx).tsum_eq

/-- If `f` is analytic on `Metric.eball x₀ r` of positive radius `r` bounded by the radius of
convergence of its Taylor series, then the classical inverse differential transform recovers `f`
on that ball. -/
theorem classicalInverseDTM_classicalDTM_eq_of_analyticOn
    {f : ℝ → ℝ} {x₀ x : ℝ} {r : ENNReal} (hr_pos : 0 < r)
    (hf : AnalyticOn ℝ f (Metric.eball x₀ r))
    (hr : r ≤ (FormalMultilinearSeries.ofScalars ℝ (classicalDTM f x₀)).radius)
    (hx : x ∈ Metric.eball x₀ r) :
    classicalInverseDTM (classicalDTM f x₀) x₀ x = f x :=
  classicalInverseDTM_classicalDTM_eq (hf.hasFPowerSeriesOnSubball hr_pos hr) hx

/-- Additivity of the classical differential transform for `k`-times continuously differentiable
functions at `x₀`. -/
theorem classicalDTM_add {g h : ℝ → ℝ} {x₀ : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g x₀) (hh : ContDiffAt ℝ k h x₀) :
    classicalDTM (fun x ↦ g x + h x) x₀ k = classicalDTM g x₀ k + classicalDTM h x₀ k := by
  simp [classicalDTM, iteratedDeriv_fun_add hg hh, add_div]

/-- Subtractivity of the classical differential transform for `k`-times continuously differentiable
functions at `x₀`. -/
theorem classicalDTM_sub {g h : ℝ → ℝ} {x₀ : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g x₀) (hh : ContDiffAt ℝ k h x₀) :
    classicalDTM (fun x ↦ g x - h x) x₀ k = classicalDTM g x₀ k - classicalDTM h x₀ k := by
  simp [classicalDTM, iteratedDeriv_fun_sub hg hh, sub_div]

/-- Scalar multiplication law for the classical differential transform. -/
@[simp]
theorem classicalDTM_const_mul (c : ℝ) (g : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM (fun x ↦ c * g x) x₀ k = c * classicalDTM g x₀ k := by
  simp [classicalDTM, mul_div_assoc]

/-- Classical differential transform of the `m`-th iterated derivative, expressed using
factorials. -/
theorem classicalDTM_iteratedDeriv (g : ℝ → ℝ) (m : ℕ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM (iteratedDeriv m g) x₀ k = ((k + m)! : ℝ) / k ! * classicalDTM g x₀ (k + m) := by
  have hiter : iteratedDeriv k (iteratedDeriv m g) x₀ = iteratedDeriv (k + m) g x₀ := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
  rw [classicalDTM_def, hiter, classicalDTM_def]
  field_simp

/-- Classical differential transform of the `m`-th iterated derivative, expressed using the
ascending factorial `(k + 1)(k + 2)⋯(k + m)`. -/
theorem classicalDTM_iteratedDeriv_ascFactorial (g : ℝ → ℝ) (m : ℕ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM (iteratedDeriv m g) x₀ k =
      ((k + 1).ascFactorial m : ℝ) * classicalDTM g x₀ (k + m) := by
  rw [classicalDTM_iteratedDeriv]
  have hnat : (k ! : ℝ) * ((k + 1).ascFactorial m : ℝ) = ((k + m)! : ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial k m
  have hdiv : ((k + 1).ascFactorial m : ℝ) = ((k + m)! : ℝ) / k ! := by
    rw [eq_div_iff (by positivity), mul_comm, hnat]
  rw [hdiv]

/-- Classical differential transform of the monomial `x ↦ x ^ m` around an arbitrary center `x₀`.
-/
theorem classicalDTM_pow (m : ℕ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM (fun x ↦ x ^ m) x₀ k =
      if k < m then (m.choose k : ℝ) * x₀ ^ (m - k) else if k = m then 1 else 0 := by
  rw [classicalDTM_def, iteratedDeriv_pow, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · simp [hlt]
  · simp
  · simp [hgt.not_gt, hgt.ne', Nat.choose_eq_zero_of_lt hgt]

/-- Classical differential transform of the monomial `x ↦ x ^ m` centered at `0`. -/
theorem classicalDTM_pow_zero (m k : ℕ) :
    classicalDTM (fun x ↦ x ^ m) 0 k = if k = m then 1 else 0 := by
  rw [classicalDTM_def, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    exact div_self (by positivity)
  · simp

/-- Classical differential transform of the shifted monomial `x ↦ (x - x₀) ^ m` centered at
`x₀`. -/
theorem classicalDTM_sub_pow (m : ℕ) (x₀ : ℝ) (k : ℕ) :
    classicalDTM (fun x ↦ (x - x₀) ^ m) x₀ k = if k = m then 1 else 0 := by
  have hshift : iteratedDeriv k (fun x ↦ (x - x₀) ^ m) x₀ = iteratedDeriv k (· ^ m) 0 := by
    simpa using congrFun (iteratedDeriv_comp_sub_const k (· ^ m) x₀) x₀
  rw [classicalDTM_def, hshift]
  simpa [classicalDTM_def] using classicalDTM_pow_zero m k

/-- Counterexample showing that the Kronecker-delta monomial rule fails at nonzero centers
(`x₀ = 1`, `m = 1`, `k = 0`). -/
theorem classicalDTM_pow_ne_kronecker :
    classicalDTM (fun x ↦ x ^ (1 : ℕ)) 1 0 ≠ if (0 : ℕ) = 1 then 1 else 0 := by
  simp

/-- Leibniz product rule for the classical differential transform of `k`-times continuously
differentiable functions at `x₀`. -/
theorem classicalDTM_mul {g h : ℝ → ℝ} {x₀ : ℝ} {k : ℕ}
    (hg : ContDiffAt ℝ k g x₀) (hh : ContDiffAt ℝ k h x₀) :
    classicalDTM (fun x ↦ g x * h x) x₀ k =
      ∑ m ∈ Finset.range (k + 1), classicalDTM h x₀ m * classicalDTM g x₀ (k - m) := by
  have hcomm : (fun x ↦ g x * h x) = h * g := by
    ext x
    exact mul_comm (g x) (h x)
  rw [classicalDTM_def, hcomm, iteratedDeriv_mul hh hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hchoose : ((k.choose m : ℝ) * m ! * (k - m)!) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  rw [classicalDTM_def, classicalDTM_def]
  have hmne : (m ! : ℝ) ≠ 0 := by positivity
  have hkmne : ((k - m)! : ℝ) ≠ 0 := by positivity
  have hkne : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    (k.choose m : ℝ) * iteratedDeriv m h x₀ * iteratedDeriv (k - m) g x₀ *
        (m ! : ℝ) * ((k - m)! : ℝ)
      = ((k.choose m : ℝ) * m ! * (k - m)!) *
          (iteratedDeriv m h x₀ * iteratedDeriv (k - m) g x₀) := by ring
    _ = (k ! : ℝ) * (iteratedDeriv m h x₀ * iteratedDeriv (k - m) g x₀) := by rw [hchoose]
    _ = iteratedDeriv m h x₀ * iteratedDeriv (k - m) g x₀ * (k ! : ℝ) := by ring

end ClassicalDTM

section AlphaDTM

/-- The `k`-th endpoint differential transform of `f : ℝ → ℝ` at `x₀ : ℝ` within `[a, b]`,
defined as `taylorCoeffWithin f k (Set.Icc a b) x₀`. -/
noncomputable def endpointDTM (f : ℝ → ℝ) (a b x₀ : ℝ) (k : ℕ) : ℝ :=
  taylorCoeffWithin f k (Set.Icc a b) x₀

/-- Unfolding lemma for `endpointDTM`. -/
theorem endpointDTM_def (f : ℝ → ℝ) (a b x₀ : ℝ) (k : ℕ) :
    endpointDTM f a b x₀ k = taylorCoeffWithin f k (Set.Icc a b) x₀ :=
  rfl

/-- Expresses `endpointDTM` in terms of `iteratedDerivWithin` divided by `k !`. -/
theorem endpointDTM_eq_iteratedDerivWithin_div (f : ℝ → ℝ) (a b x₀ : ℝ) (k : ℕ) :
    endpointDTM f a b x₀ k = iteratedDerivWithin k f (Set.Icc a b) x₀ / k ! := by
  simp [endpointDTM, taylorCoeffWithin, div_eq_inv_mul]

/-- The zeroth endpoint differential transform at `x₀` equals `f x₀`. -/
@[simp, grind =]
theorem endpointDTM_zero (f : ℝ → ℝ) (a b x₀ : ℝ) :
    endpointDTM f a b x₀ 0 = f x₀ := by
  simp [endpointDTM, taylorCoeffWithin]

/-- Agreement of two functions on `[a, b]` implies equality of their endpoint differential
transforms at any `x₀ ∈ [a, b]`. -/
theorem endpointDTM_congr {f g : ℝ → ℝ} {a b x₀ : ℝ} {k : ℕ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hx₀ : x₀ ∈ Set.Icc a b) :
    endpointDTM f a b x₀ k = endpointDTM g a b x₀ k := by
  simp only [endpointDTM_eq_iteratedDerivWithin_div, iteratedDerivWithin_congr hfg hx₀]

/-- When `a < b` and `f` is `C^k` at `x₀ ∈ [a, b]`, the endpoint differential transform coincides
with `classicalDTM f x₀ k`. -/
theorem endpointDTM_eq_classicalDTM {f : ℝ → ℝ} {a b x₀ : ℝ} {k : ℕ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b) (hf : ContDiffAt ℝ k f x₀) :
    endpointDTM f a b x₀ k = classicalDTM f x₀ k := by
  rw [endpointDTM_eq_iteratedDerivWithin_div, classicalDTM_def,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf hx₀]

/-- The `α`-parameterized expansion center `x_α = α * a + (1 - α) * b` on `[a, b]`. -/
def alphaCenter (a b α : ℝ) : ℝ :=
  α * a + (1 - α) * b

/-- Unfolding lemma for `alphaCenter`. -/
theorem alphaCenter_def (a b α : ℝ) :
    alphaCenter a b α = α * a + (1 - α) * b :=
  rfl

/-- At `α = 0`, the expansion center is the right endpoint `b`. -/
@[simp, grind =]
theorem alphaCenter_zero (a b : ℝ) :
    alphaCenter a b 0 = b := by
  simp [alphaCenter]

/-- At `α = 1`, the expansion center is the left endpoint `a`. -/
@[simp, grind =]
theorem alphaCenter_one (a b : ℝ) :
    alphaCenter a b 1 = a := by
  simp [alphaCenter]

/-- On the unit interval `[0, 1]`, `alphaCenter 0 1 α = 1 - α`. -/
@[simp, grind =]
theorem alphaCenter_zero_one (α : ℝ) :
    alphaCenter 0 1 α = 1 - α := by
  simp [alphaCenter]

/-- When `a ≤ b` and `α ∈ [0, 1]`, the center `alphaCenter a b α` lies in `[a, b]`. -/
theorem alphaCenter_mem_Icc {a b α : ℝ} (hab : a ≤ b) (hα : α ∈ Set.Icc 0 1) :
    alphaCenter a b α ∈ Set.Icc a b := by
  rw [alphaCenter_def]
  rcases hα with ⟨h0, h1⟩
  constructor <;> nlinarith

/-- The `k`-th `α`-parameterized differential transform of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def alphaDTM (f : ℝ → ℝ) (a b α : ℝ) (k : ℕ) : ℝ :=
  α * endpointDTM f a b a k + (1 - α) * endpointDTM f a b b k

/-- Unfolding lemma for `alphaDTM`. -/
theorem alphaDTM_def (f : ℝ → ℝ) (a b α : ℝ) (k : ℕ) :
    alphaDTM f a b α k = α * endpointDTM f a b a k + (1 - α) * endpointDTM f a b b k :=
  rfl

/-- The zeroth `α`-parameterized differential transform equals `α * f a + (1 - α) * f b`. -/
@[simp, grind =]
theorem alphaDTM_zero_index (f : ℝ → ℝ) (a b α : ℝ) :
    alphaDTM f a b α 0 = α * f a + (1 - α) * f b := by
  simp [alphaDTM]

/-- Agreement of two functions on `[a, b]` (with `a ≤ b`) implies equality of their
`α`-parameterized differential transforms. -/
theorem alphaDTM_congr {f g : ℝ → ℝ} {a b α : ℝ} {k : ℕ}
    (hab : a ≤ b) (hfg : Set.EqOn f g (Set.Icc a b)) :
    alphaDTM f a b α k = alphaDTM g a b α k := by
  simp only [alphaDTM_def, endpointDTM_congr hfg (Set.left_mem_Icc.mpr hab),
    endpointDTM_congr hfg (Set.right_mem_Icc.mpr hab)]

/-- When `a < b` and `f` is `C^k` at both endpoints `a` and `b`, `alphaDTM` reduces to the
convex combination of classical differential transforms at `a` and `b`. -/
theorem alphaDTM_eq_classicalDTM {f : ℝ → ℝ} {a b α : ℝ} {k : ℕ}
    (hab : a < b) (hfa : ContDiffAt ℝ k f a) (hfb : ContDiffAt ℝ k f b) :
    alphaDTM f a b α k = α * classicalDTM f a k + (1 - α) * classicalDTM f b k := by
  simp only [alphaDTM_def,
    endpointDTM_eq_classicalDTM hab (Set.left_mem_Icc.mpr hab.le) hfa,
    endpointDTM_eq_classicalDTM hab (Set.right_mem_Icc.mpr hab.le) hfb]

/-- The `α`-parameterized inverse differential transform of a coefficient sequence `D : ℕ → ℝ`
on `[a, b]`. -/
noncomputable def alphaInverseDTM (D : ℕ → ℝ) (a b α x : ℝ) : ℝ :=
  ∑' k, D k * (x - alphaCenter a b α) ^ k

/-- Unfolding lemma for `alphaInverseDTM`. -/
theorem alphaInverseDTM_def (D : ℕ → ℝ) (a b α x : ℝ) :
    alphaInverseDTM D a b α x = ∑' k, D k * (x - alphaCenter a b α) ^ k :=
  rfl

/-- Evaluating `alphaInverseDTM` at `alphaCenter a b α` yields `D 0`. -/
@[simp, grind =]
theorem alphaInverseDTM_center (D : ℕ → ℝ) (a b α : ℝ) :
    alphaInverseDTM D a b α (alphaCenter a b α) = D 0 := by
  rw [alphaInverseDTM_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- The `α`-parameterized approximation $\widetilde{f_\alpha}(x)$ of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def alphaApprox (f : ℝ → ℝ) (a b α x : ℝ) : ℝ :=
  alphaInverseDTM (alphaDTM f a b α) a b α x

/-- Unfolding lemma for `alphaApprox`. -/
theorem alphaApprox_def (f : ℝ → ℝ) (a b α x : ℝ) :
    alphaApprox f a b α x = alphaInverseDTM (alphaDTM f a b α) a b α x :=
  rfl

/-- Evaluating `alphaApprox` at `alphaCenter a b α` yields `α * f a + (1 - α) * f b`. -/
@[simp, grind =]
theorem alphaApprox_center (f : ℝ → ℝ) (a b α : ℝ) :
    alphaApprox f a b α (alphaCenter a b α) = α * f a + (1 - α) * f b := by
  simp [alphaApprox]

/-- The `N`-term truncated `α`-parameterized inverse differential transform of `D : ℕ → ℝ`
on `[a, b]`. -/
def alphaInverseDTMTrunc (D : ℕ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), D k * (x - alphaCenter a b α) ^ k

/-- Unfolding lemma for `alphaInverseDTMTrunc`. -/
theorem alphaInverseDTMTrunc_def (D : ℕ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    alphaInverseDTMTrunc D a b α N x =
      ∑ k ∈ Finset.range (N + 1), D k * (x - alphaCenter a b α) ^ k :=
  rfl

/-- The `0`-term truncated inverse transform equals `D 0`. -/
@[simp, grind =]
theorem alphaInverseDTMTrunc_zero (D : ℕ → ℝ) (a b α x : ℝ) :
    alphaInverseDTMTrunc D a b α 0 x = D 0 := by
  simp [alphaInverseDTMTrunc]

/-- Recurrence relation for increasing the truncation order `N` in `alphaInverseDTMTrunc`. -/
theorem alphaInverseDTMTrunc_succ (D : ℕ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    alphaInverseDTMTrunc D a b α (N + 1) x =
      alphaInverseDTMTrunc D a b α N x + D (N + 1) * (x - alphaCenter a b α) ^ (N + 1) := by
  simp [alphaInverseDTMTrunc, Finset.sum_range_succ]

/-- Evaluating `alphaInverseDTMTrunc` at `alphaCenter a b α` yields `D 0` for any `N`. -/
@[simp, grind =]
theorem alphaInverseDTMTrunc_center (D : ℕ → ℝ) (a b α : ℝ) (N : ℕ) :
    alphaInverseDTMTrunc D a b α N (alphaCenter a b α) = D 0 := by
  induction N with
  | zero => simp
  | succ N ih => simp [alphaInverseDTMTrunc_succ, ih]

/-- The `N`-term `α`-parameterized approximation $\widetilde{f}_{\alpha, N}(x)$ of `f : ℝ → ℝ` on
`[a, b]`. -/
noncomputable def alphaApproxTrunc (f : ℝ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  alphaInverseDTMTrunc (alphaDTM f a b α) a b α N x

/-- Unfolding lemma for `alphaApproxTrunc`. -/
theorem alphaApproxTrunc_def (f : ℝ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    alphaApproxTrunc f a b α N x = alphaInverseDTMTrunc (alphaDTM f a b α) a b α N x :=
  rfl

/-- The `0`-term `α`-parameterized approximation equals `α * f a + (1 - α) * f b`. -/
@[simp, grind =]
theorem alphaApproxTrunc_zero (f : ℝ → ℝ) (a b α x : ℝ) :
    alphaApproxTrunc f a b α 0 x = α * f a + (1 - α) * f b := by
  simp [alphaApproxTrunc]

/-- Recurrence relation for increasing the truncation order `N` in `alphaApproxTrunc`. -/
theorem alphaApproxTrunc_succ (f : ℝ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    alphaApproxTrunc f a b α (N + 1) x =
      alphaApproxTrunc f a b α N x +
        alphaDTM f a b α (N + 1) * (x - alphaCenter a b α) ^ (N + 1) := by
  simp [alphaApproxTrunc, alphaInverseDTMTrunc_succ]

/-- Evaluating `alphaApproxTrunc` at `alphaCenter a b α` yields `α * f a + (1 - α) * f b`. -/
@[simp, grind =]
theorem alphaApproxTrunc_center (f : ℝ → ℝ) (a b α : ℝ) (N : ℕ) :
    alphaApproxTrunc f a b α N (alphaCenter a b α) = α * f a + (1 - α) * f b := by
  simp [alphaApproxTrunc]

/-- Whenever the `α`-parameterized differential transform series converges at `x`, the truncated
approximations `alphaApproxTrunc f a b α N x` converge to `alphaApprox f a b α x` as
`N → ∞`. -/
theorem tendsto_alphaApproxTrunc {f : ℝ → ℝ} {a b α x : ℝ}
    (hs : Summable (fun k ↦ alphaDTM f a b α k * (x - alphaCenter a b α) ^ k)) :
    Filter.Tendsto (fun N ↦ alphaApproxTrunc f a b α N x) Filter.atTop
      (nhds (alphaApprox f a b α x)) := by
  simpa [alphaApproxTrunc, alphaInverseDTMTrunc, alphaApprox, alphaInverseDTM,
    Function.comp_def] using hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- Specialization of `alphaDTM` to `α = 1` gives the left endpoint transform. -/
@[simp, grind =]
theorem alphaDTM_one (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    alphaDTM f a b 1 k = endpointDTM f a b a k := by
  simp [alphaDTM]

/-- Specialization of `alphaDTM` to `α = 0` gives the right endpoint transform. -/
@[simp, grind =]
theorem alphaDTM_zero (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    alphaDTM f a b 0 k = endpointDTM f a b b k := by
  simp [alphaDTM]

private theorem hasSum_alphaDTM_one
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b x : ℝ} {r : ENNReal}
    (hab : a < b) (hp : HasFPowerSeriesOnBall f p a r) (hx : x ∈ Metric.eball a r) :
    HasSum (fun k ↦ alphaDTM f a b 1 k * (x - alphaCenter a b 1) ^ k) (f x) := by
  have hsum := hasSum_classicalDTM_of_hasFPowerSeriesOnBall hp hx
  refine hsum.congr_fun fun k ↦ ?_
  have hcont : ContDiffAt ℝ k f a := hp.analyticAt.contDiffAt
  rw [alphaDTM_one, alphaCenter_one,
    endpointDTM_eq_classicalDTM hab (Set.left_mem_Icc.mpr hab.le) hcont]

/-- When `a < b` and `f` has a power series expansion centered at `a`, the `α = 1` differential
transform series is summable on `Metric.eball a r`. -/
theorem summable_alphaDTM_one
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b x : ℝ} {r : ENNReal}
    (hab : a < b) (hp : HasFPowerSeriesOnBall f p a r) (hx : x ∈ Metric.eball a r) :
    Summable (fun k ↦ alphaDTM f a b 1 k * (x - alphaCenter a b 1) ^ k) :=
  (hasSum_alphaDTM_one hab hp hx).summable

/-- When `a < b` and `f` has a power series expansion centered at `a`, the `α = 1` approximation
recovers `f x` on `Metric.eball a r`. -/
theorem alphaApprox_one_eq
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b x : ℝ} {r : ENNReal}
    (hab : a < b) (hp : HasFPowerSeriesOnBall f p a r) (hx : x ∈ Metric.eball a r) :
    alphaApprox f a b 1 x = f x :=
  (hasSum_alphaDTM_one hab hp hx).tsum_eq

private theorem hasSum_alphaDTM_zero
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b x : ℝ} {r : ENNReal}
    (hab : a < b) (hp : HasFPowerSeriesOnBall f p b r) (hx : x ∈ Metric.eball b r) :
    HasSum (fun k ↦ alphaDTM f a b 0 k * (x - alphaCenter a b 0) ^ k) (f x) := by
  have hsum := hasSum_classicalDTM_of_hasFPowerSeriesOnBall hp hx
  refine hsum.congr_fun fun k ↦ ?_
  have hcont : ContDiffAt ℝ k f b := hp.analyticAt.contDiffAt
  rw [alphaDTM_zero, alphaCenter_zero,
    endpointDTM_eq_classicalDTM hab (Set.right_mem_Icc.mpr hab.le) hcont]

/-- When `a < b` and `f` has a power series expansion centered at `b`, the `α = 0` differential
transform series is summable on `Metric.eball b r`. -/
theorem summable_alphaDTM_zero
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b x : ℝ} {r : ENNReal}
    (hab : a < b) (hp : HasFPowerSeriesOnBall f p b r) (hx : x ∈ Metric.eball b r) :
    Summable (fun k ↦ alphaDTM f a b 0 k * (x - alphaCenter a b 0) ^ k) :=
  (hasSum_alphaDTM_zero hab hp hx).summable

/-- When `a < b` and `f` has a power series expansion centered at `b`, the `α = 0` approximation
recovers `f x` on `Metric.eball b r`. -/
theorem alphaApprox_zero_eq
    {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a b x : ℝ} {r : ENNReal}
    (hab : a < b) (hp : HasFPowerSeriesOnBall f p b r) (hx : x ∈ Metric.eball b r) :
    alphaApprox f a b 0 x = f x :=
  (hasSum_alphaDTM_zero hab hp hx).tsum_eq

private theorem iteratedDeriv_expNegInvGlue_zero (k : ℕ) :
    iteratedDeriv k expNegInvGlue 0 = 0 := by
  have hcont : Continuous (iteratedDeriv k expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := k)).continuous_iteratedDeriv' k
  have hzero : Set.EqOn expNegInvGlue (fun _ ↦ (0 : ℝ)) (Set.Iio 0) := fun x hx ↦
    expNegInvGlue.zero_of_nonpos hx.le
  have hderiv_zero : Set.EqOn (iteratedDeriv k expNegInvGlue) (fun _ ↦ (0 : ℝ)) (Set.Iio 0) :=
    fun x hx ↦ by
      simpa using hzero.iteratedDeriv_of_isOpen isOpen_Iio k hx
  have hlim1 : Filter.Tendsto (iteratedDeriv k expNegInvGlue) (𝓝[<] 0)
      (nhds (iteratedDeriv k expNegInvGlue 0)) :=
    hcont.continuousWithinAt.tendsto
  have hlim2 : Filter.Tendsto (iteratedDeriv k expNegInvGlue) (𝓝[<] 0) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦
      (hderiv_zero hx).symm)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Concrete counterexample on `[0, 1]` at `α = 1`, `x = 1` using `expNegInvGlue`: the function
is `C^∞` on `ℝ` and on `[0, 1]`, its `α = 1` transform series is summable, and yet
`alphaApprox expNegInvGlue 0 1 1 1 ≠ expNegInvGlue 1`. -/
theorem counterexample_alphaApprox_one_expNegInvGlue :
    ContDiff ℝ ∞ expNegInvGlue ∧ ContDiffOn ℝ ∞ expNegInvGlue (Set.Icc 0 1) ∧
      Summable (fun k ↦ alphaDTM expNegInvGlue 0 1 1 k * (1 - alphaCenter 0 1 1) ^ k) ∧
      alphaApprox expNegInvGlue 0 1 1 1 ≠ expNegInvGlue 1 := by
  have hcd : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hterm : ∀ k : ℕ, alphaDTM expNegInvGlue 0 1 1 k = 0 := fun k ↦ by
    rw [alphaDTM_one, endpointDTM_eq_classicalDTM zero_lt_one (Set.left_mem_Icc.mpr zero_le_one)
      (hcd.contDiffAt.of_le (by simp)), classicalDTM_def, iteratedDeriv_expNegInvGlue_zero,
      zero_div]
  have hsum : Summable (fun k ↦ alphaDTM expNegInvGlue 0 1 1 k * (1 - alphaCenter 0 1 1) ^ k) := by
    simp [hterm]
  have happ : alphaApprox expNegInvGlue 0 1 1 1 = 0 := by
    simp [alphaApprox, alphaInverseDTM, hterm]
  refine ⟨hcd, hcd.contDiffOn, hsum, ?_⟩
  rw [happ]
  exact (expNegInvGlue.pos_of_pos zero_lt_one).ne

/-- Existential witness on `[0, 1]` at `α = 1`, `x = 1` showing that `C^∞` regularity and series
convergence alone do not guarantee `alphaApprox f 0 1 1 1 = f 1`. -/
theorem exists_smooth_alphaApprox_one_ne :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiffOn ℝ ∞ f (Set.Icc 0 1) ∧
      Summable (fun k ↦ alphaDTM f 0 1 1 k * (1 - alphaCenter 0 1 1) ^ k) ∧
      alphaApprox f 0 1 1 1 ≠ f 1 :=
  ⟨expNegInvGlue, counterexample_alphaApprox_one_expNegInvGlue⟩

/-- Symmetric counterexample on `[0, 1]` at `α = 0`, `x = 0` using `fun t ↦ expNegInvGlue (1 - t)`:
the function is `C^∞` on `ℝ` and on `[0, 1]`, its `α = 0` transform series is summable, and yet
`alphaApprox (fun t ↦ expNegInvGlue (1 - t)) 0 1 0 0 ≠ expNegInvGlue (1 - 0)`. -/
theorem counterexample_alphaApprox_zero_expNegInvGlue :
    ContDiff ℝ ∞ (fun t ↦ expNegInvGlue (1 - t)) ∧
      ContDiffOn ℝ ∞ (fun t ↦ expNegInvGlue (1 - t)) (Set.Icc 0 1) ∧
      Summable (fun k ↦ alphaDTM (fun t ↦ expNegInvGlue (1 - t)) 0 1 0 k *
        (0 - alphaCenter 0 1 0) ^ k) ∧
      alphaApprox (fun t ↦ expNegInvGlue (1 - t)) 0 1 0 0 ≠ expNegInvGlue (1 - 0) := by
  let g : ℝ → ℝ := fun t ↦ expNegInvGlue (1 - t)
  have hcd : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hterm : ∀ k : ℕ, alphaDTM g 0 1 0 k = 0 := fun k ↦ by
    rw [alphaDTM_zero, endpointDTM_eq_classicalDTM zero_lt_one (Set.right_mem_Icc.mpr zero_le_one)
      (hcd.contDiffAt.of_le (by simp)), classicalDTM_def]
    have hshift : iteratedDeriv k g 1 = (-1 : ℝ) ^ k • iteratedDeriv k expNegInvGlue (1 - 1) :=
      congrFun (iteratedDeriv_comp_const_sub k expNegInvGlue 1) 1
    rw [hshift, sub_self, iteratedDeriv_expNegInvGlue_zero, smul_zero, zero_div]
  have hsum : Summable (fun k ↦ alphaDTM g 0 1 0 k * (0 - alphaCenter 0 1 0) ^ k) := by
    simp [hterm]
  have happ : alphaApprox g 0 1 0 0 = 0 := by
    simp [alphaApprox, alphaInverseDTM, hterm]
  refine ⟨hcd, hcd.contDiffOn, hsum, ?_⟩
  change alphaApprox g 0 1 0 0 ≠ g 0
  rw [happ]
  have hpos : 0 < g 0 := by
    simpa [g] using expNegInvGlue.pos_of_pos zero_lt_one
  exact hpos.ne

/-- Existential witness on `[0, 1]` at `α = 0`, `x = 0` showing that `C^∞` regularity and series
convergence alone do not guarantee `alphaApprox f 0 1 0 0 = f 0`. -/
theorem exists_smooth_alphaApprox_zero_ne :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiffOn ℝ ∞ f (Set.Icc 0 1) ∧
      Summable (fun k ↦ alphaDTM f 0 1 0 k * (0 - alphaCenter 0 1 0) ^ k) ∧
      alphaApprox f 0 1 0 0 ≠ f 0 :=
  ⟨fun t ↦ expNegInvGlue (1 - t), counterexample_alphaApprox_zero_expNegInvGlue⟩

end AlphaDTM

end Papers.arxiv_1507_03803.DiffTransform
