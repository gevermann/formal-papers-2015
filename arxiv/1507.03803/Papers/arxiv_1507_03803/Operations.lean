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

public import Papers.arxiv_1507_03803.Defs

/-!
# Fundamental Operations of the α-Parameterized Differential Transform

Operational calculus for Section 3 of K. Aydemir and O. Sh. Mukhtarov,
*$\alpha$-Parameterized Differential Transform Method* (`arXiv:1507.03803v1`, `Submision.tex`,
lines 339–453), covering constant functions, scalar multiplication, linearity (sum and difference),
iterated derivatives and termwise differentiation of inverse transform power series, monomials and
low-degree polynomial benchmarks, and the Leibniz product rule.

## Main declarations

- **Constant functions**:
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_const`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_alphaDTM_const`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_alphaDTM_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_of_eqOn_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_eq_self_of_eqOn_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_of_eqOn_const`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_eq_self_of_eqOn_const`.
- **Scalar multiplication**:
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_const_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_const_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_alphaDTM_const_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_alphaDTM_const_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_const_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_const_mul`.
- **Addition and subtraction**:
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_add`,
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_sub`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_add`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_sub`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_add`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_sub`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_alphaDTM_add`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_alphaDTM_sub`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_alphaDTM_add`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_alphaDTM_sub`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_add`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_sub`.
- **Iterated derivatives and termwise differentiation**:
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_iteratedDerivWithin`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_iteratedDerivWithin`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_iteratedDerivWithin_ascFactorial`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_iteratedDerivWithin`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_iteratedDeriv`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_iteratedDeriv_ascFactorial`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_iteratedDeriv`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaInverseDTMTrunc`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaApproxTrunc`,
  `Papers.arxiv_1507_03803.DiffTransform.hasFPowerSeriesOnBall_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_deriv_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_deriv_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_iteratedDeriv_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.iteratedDeriv_alphaInverseDTM`,
  `Papers.arxiv_1507_03803.DiffTransform.hasSum_deriv_alphaApprox`,
  `Papers.arxiv_1507_03803.DiffTransform.summable_deriv_alphaApprox`,
  `Papers.arxiv_1507_03803.DiffTransform.deriv_alphaApprox`,
  `Papers.arxiv_1507_03803.DiffTransform.iteratedDeriv_alphaApprox_eq_tsum`,
  `Papers.arxiv_1507_03803.DiffTransform.iteratedDeriv_alphaApprox`.
- **Monomials and polynomial benchmarks**:
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_pow`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_pow`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_pow_lt`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_pow_self`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_pow_gt`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_id`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_id`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApproxTrunc_id`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_affine`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_sq`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaApprox_sq_ne`.
- **Leibniz product rule**:
  `Papers.arxiv_1507_03803.DiffTransform.endpointDTM_mul`,
  `Papers.arxiv_1507_03803.DiffTransform.alphaDTM_mul`.

## Source correspondence

From `Submision.tex` (`arXiv:1507.03803v1`, lines 339–453):
- Section 3, Theorem 1 (lines 339–345): `endpointDTM_const`, `alphaDTM_const`,
  `alphaApprox_const`, `alphaApproxTrunc_const`, `alphaApprox_of_eqOn_const`,
  `alphaApprox_eq_self_of_eqOn_const`, `alphaApproxTrunc_of_eqOn_const`,
  `alphaApproxTrunc_eq_self_of_eqOn_const`.
- Section 3, Theorem 2 (lines 346–362, Eq. (8)): `endpointDTM_const_mul`, `alphaDTM_const_mul`,
  `hasSum_alphaDTM_const_mul`, `summable_alphaDTM_const_mul`, `alphaApprox_const_mul`,
  `alphaApproxTrunc_const_mul`.
- Section 3, Theorem 3 (lines 363–377, Eq. (9)): `endpointDTM_add`, `endpointDTM_sub`,
  `alphaDTM_add`, `alphaDTM_sub`, `alphaApproxTrunc_add`, `alphaApproxTrunc_sub`,
  `hasSum_alphaDTM_add`, `hasSum_alphaDTM_sub`, `summable_alphaDTM_add`,
  `summable_alphaDTM_sub`, `alphaApprox_add`, `alphaApprox_sub`.
- Section 3, Theorem 4 (lines 379–396): `endpointDTM_iteratedDerivWithin`,
  `alphaDTM_iteratedDerivWithin`, `alphaDTM_iteratedDerivWithin_ascFactorial`,
  `alphaApprox_iteratedDerivWithin`, `alphaDTM_iteratedDeriv`, `alphaApprox_iteratedDeriv`,
  `deriv_alphaInverseDTMTrunc`, `deriv_alphaApproxTrunc`,
  `hasFPowerSeriesOnBall_alphaInverseDTM`, `deriv_alphaInverseDTM`,
  `iteratedDeriv_alphaInverseDTM`, `deriv_alphaApprox`, `iteratedDeriv_alphaApprox`.
- Section 3, Theorem 5 (lines 397–426, Eq. (10)): `endpointDTM_pow`, `alphaDTM_pow`,
  `alphaDTM_pow_lt`, `alphaDTM_pow_self`, `alphaDTM_pow_gt`, `alphaDTM_id`, `alphaApprox_id`,
  `alphaApproxTrunc_id`, `alphaApprox_affine`, `alphaApprox_sq`, `alphaApprox_sq_ne`.
- Section 3, Theorem 6 (lines 427–452, Eq. (11)): `endpointDTM_mul`, `alphaDTM_mul`.
-/

@[expose] public section

open scoped ContDiff Nat Topology

namespace Papers.arxiv_1507_03803.DiffTransform

section Const

/-- The endpoint differential transform of a constant function `fun _ ↦ c` equals `c` at index `0`
and `0` at all positive indices. -/
theorem endpointDTM_const (c a b x₀ : ℝ) (k : ℕ) :
    endpointDTM (fun _ ↦ c) a b x₀ k = if k = 0 then c else 0 := by
  rw [endpointDTM_eq_iteratedDerivWithin_div, iteratedDerivWithin_const]
  split_ifs with hk
  · subst hk
    simp
  · simp

/-- The `α`-parameterized differential transform of a constant function `fun _ ↦ c` equals `c` at
index `0` and `0` at all positive indices. -/
theorem alphaDTM_const (c a b α : ℝ) (k : ℕ) :
    alphaDTM (fun _ ↦ c) a b α k = if k = 0 then c else 0 := by
  rw [alphaDTM_def, endpointDTM_const, endpointDTM_const]
  split_ifs <;> ring

/-- The `α`-parameterized differential transform series of a constant function `fun _ ↦ c` has sum
`c` at every point `x`. -/
theorem hasSum_alphaDTM_const (c a b α x : ℝ) :
    HasSum (fun k ↦ alphaDTM (fun _ ↦ c) a b α k * (x - alphaCenter a b α) ^ k) c := by
  convert hasSum_single 0 (f := fun k ↦ alphaDTM (fun _ ↦ c) a b α k *
      (x - alphaCenter a b α) ^ k) ?_ using 1
  · rw [alphaDTM_zero_index, pow_zero, mul_one]
    ring
  · intro k hk
    simp [alphaDTM_const, hk]

/-- The `α`-parameterized differential transform series of a constant function `fun _ ↦ c` is
summable at every point `x`. -/
theorem summable_alphaDTM_const (c a b α x : ℝ) :
    Summable (fun k ↦ alphaDTM (fun _ ↦ c) a b α k * (x - alphaCenter a b α) ^ k) :=
  (hasSum_alphaDTM_const c a b α x).summable

/-- The `α`-parameterized approximation of a constant function `fun _ ↦ c` equals `c` everywhere.
-/
@[simp]
theorem alphaApprox_const (c a b α x : ℝ) :
    alphaApprox (fun _ ↦ c) a b α x = c := by
  rw [alphaApprox_def, alphaInverseDTM_def]
  exact (hasSum_alphaDTM_const c a b α x).tsum_eq

/-- The `N`-term `α`-parameterized approximation of a constant function `fun _ ↦ c` equals `c` for
every truncation order `N` and point `x`. -/
@[simp]
theorem alphaApproxTrunc_const (c a b α : ℝ) (N : ℕ) (x : ℝ) :
    alphaApproxTrunc (fun _ ↦ c) a b α N x = c := by
  rw [alphaApproxTrunc_def, alphaInverseDTMTrunc_def, Finset.sum_eq_single 0]
  · rw [alphaDTM_zero_index, pow_zero, mul_one]
    ring
  · intro k _ hk
    simp [alphaDTM_const, hk]
  · simp

/-- If `f` agrees with the constant `c` on `[a, b]` (with `a ≤ b`), then `alphaApprox f a b α x`
equals `c` for every `x : ℝ`. -/
theorem alphaApprox_of_eqOn_const {f : ℝ → ℝ} {c a b α : ℝ}
    (hab : a ≤ b) (hf : Set.EqOn f (fun _ ↦ c) (Set.Icc a b)) (x : ℝ) :
    alphaApprox f a b α x = c := by
  have hcongr : alphaDTM f a b α = alphaDTM (fun _ ↦ c) a b α :=
    funext fun k ↦ alphaDTM_congr hab hf
  rw [alphaApprox_def, hcongr, ← alphaApprox_def, alphaApprox_const]

/-- If `f` agrees with the constant `c` on `[a, b]` (with `a ≤ b`), then `alphaApprox f a b α x`
recovers `f x` at every `x ∈ [a, b]`. -/
theorem alphaApprox_eq_self_of_eqOn_const {f : ℝ → ℝ} {c a b α x : ℝ}
    (hab : a ≤ b) (hf : Set.EqOn f (fun _ ↦ c) (Set.Icc a b)) (hx : x ∈ Set.Icc a b) :
    alphaApprox f a b α x = f x := by
  rw [alphaApprox_of_eqOn_const hab hf, hf hx]

/-- If `f` agrees with the constant `c` on `[a, b]` (with `a ≤ b`), then
`alphaApproxTrunc f a b α N x` equals `c` for every `N : ℕ` and `x : ℝ`. -/
theorem alphaApproxTrunc_of_eqOn_const {f : ℝ → ℝ} {c a b α : ℝ}
    (hab : a ≤ b) (hf : Set.EqOn f (fun _ ↦ c) (Set.Icc a b)) (N : ℕ) (x : ℝ) :
    alphaApproxTrunc f a b α N x = c := by
  have hcongr : alphaDTM f a b α = alphaDTM (fun _ ↦ c) a b α :=
    funext fun k ↦ alphaDTM_congr hab hf
  rw [alphaApproxTrunc_def, hcongr, ← alphaApproxTrunc_def, alphaApproxTrunc_const]

/-- If `f` agrees with the constant `c` on `[a, b]` (with `a ≤ b`), then
`alphaApproxTrunc f a b α N x` recovers `f x` for every `N : ℕ` and `x ∈ [a, b]`. -/
theorem alphaApproxTrunc_eq_self_of_eqOn_const {f : ℝ → ℝ} {c a b α : ℝ}
    (hab : a ≤ b) (hf : Set.EqOn f (fun _ ↦ c) (Set.Icc a b)) (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    alphaApproxTrunc f a b α N x = f x := by
  rw [alphaApproxTrunc_of_eqOn_const hab hf, hf hx]

end Const

section ConstMul

/-- Scalar multiplication law for `endpointDTM`. -/
@[simp]
theorem endpointDTM_const_mul (c : ℝ) (g : ℝ → ℝ) (a b x₀ : ℝ) (k : ℕ) :
    endpointDTM (fun x ↦ c * g x) a b x₀ k = c * endpointDTM g a b x₀ k := by
  rw [endpointDTM_eq_iteratedDerivWithin_div, endpointDTM_eq_iteratedDerivWithin_div,
    iteratedDerivWithin_const_mul_field, mul_div_assoc]

/-- Scalar multiplication law for `alphaDTM`. -/
@[simp]
theorem alphaDTM_const_mul (c : ℝ) (g : ℝ → ℝ) (a b α : ℝ) (k : ℕ) :
    alphaDTM (fun x ↦ c * g x) a b α k = c * alphaDTM g a b α k := by
  rw [alphaDTM_def, alphaDTM_def, endpointDTM_const_mul, endpointDTM_const_mul]
  ring

/-- Scalar multiplication preserves `HasSum` of the `α`-parameterized differential transform
series. -/
theorem hasSum_alphaDTM_const_mul (c : ℝ) {g : ℝ → ℝ} {a b α x l : ℝ}
    (hg : HasSum (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k) l) :
    HasSum (fun k ↦ alphaDTM (fun y ↦ c * g y) a b α k * (x - alphaCenter a b α) ^ k)
      (c * l) := by
  simpa only [alphaDTM_const_mul, mul_assoc] using hg.mul_left c

/-- Scalar multiplication preserves summability of the `α`-parameterized differential transform
series. -/
theorem summable_alphaDTM_const_mul (c : ℝ) {g : ℝ → ℝ} {a b α x : ℝ}
    (hg : Summable (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k)) :
    Summable (fun k ↦ alphaDTM (fun y ↦ c * g y) a b α k * (x - alphaCenter a b α) ^ k) :=
  (hasSum_alphaDTM_const_mul c hg.hasSum).summable

/-- Scalar multiplication law for the `α`-parameterized approximation `alphaApprox`. -/
@[simp]
theorem alphaApprox_const_mul (c : ℝ) (g : ℝ → ℝ) (a b α x : ℝ) :
    alphaApprox (fun y ↦ c * g y) a b α x = c * alphaApprox g a b α x := by
  simp only [alphaApprox_def, alphaInverseDTM_def, alphaDTM_const_mul, mul_assoc, tsum_mul_left]

/-- Scalar multiplication law for the `N`-term truncated approximation `alphaApproxTrunc`. -/
@[simp]
theorem alphaApproxTrunc_const_mul (c : ℝ) (g : ℝ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    alphaApproxTrunc (fun y ↦ c * g y) a b α N x = c * alphaApproxTrunc g a b α N x := by
  simp only [alphaApproxTrunc_def, alphaInverseDTMTrunc_def, alphaDTM_const_mul, mul_assoc,
    ← Finset.mul_sum]

end ConstMul

section AddSub

/-- Additivity of `endpointDTM` on `[a, b]` (with `a < b`) for functions that are `C^k` within
`[a, b]` at `x₀ ∈ [a, b]`. -/
theorem endpointDTM_add {g h : ℝ → ℝ} {a b x₀ : ℝ} {k : ℕ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b)
    (hg : ContDiffWithinAt ℝ k g (Set.Icc a b) x₀)
    (hh : ContDiffWithinAt ℝ k h (Set.Icc a b) x₀) :
    endpointDTM (fun x ↦ g x + h x) a b x₀ k =
      endpointDTM g a b x₀ k + endpointDTM h a b x₀ k := by
  rw [endpointDTM_eq_iteratedDerivWithin_div, endpointDTM_eq_iteratedDerivWithin_div,
    endpointDTM_eq_iteratedDerivWithin_div,
    iteratedDerivWithin_fun_add hx₀ (uniqueDiffOn_Icc hab) hg hh, add_div]

/-- Subtractivity of `endpointDTM` on `[a, b]` (with `a < b`) for functions that are `C^k` within
`[a, b]` at `x₀ ∈ [a, b]`. -/
theorem endpointDTM_sub {g h : ℝ → ℝ} {a b x₀ : ℝ} {k : ℕ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b)
    (hg : ContDiffWithinAt ℝ k g (Set.Icc a b) x₀)
    (hh : ContDiffWithinAt ℝ k h (Set.Icc a b) x₀) :
    endpointDTM (fun x ↦ g x - h x) a b x₀ k =
      endpointDTM g a b x₀ k - endpointDTM h a b x₀ k := by
  have hsub : (fun x ↦ g x - h x) = g - h := rfl
  rw [endpointDTM_eq_iteratedDerivWithin_div, endpointDTM_eq_iteratedDerivWithin_div,
    endpointDTM_eq_iteratedDerivWithin_div, hsub,
    iteratedDerivWithin_sub hx₀ (uniqueDiffOn_Icc hab) hg hh, sub_div]

/-- Additivity of `alphaDTM` on `[a, b]` (with `a < b`) for `C^k` functions on `[a, b]`. -/
theorem alphaDTM_add {g h : ℝ → ℝ} {a b α : ℝ} {k : ℕ}
    (hab : a < b) (hg : ContDiffOn ℝ k g (Set.Icc a b))
    (hh : ContDiffOn ℝ k h (Set.Icc a b)) :
    alphaDTM (fun x ↦ g x + h x) a b α k = alphaDTM g a b α k + alphaDTM h a b α k := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  rw [alphaDTM_def, alphaDTM_def, alphaDTM_def,
    endpointDTM_add hab ha (hg a ha) (hh a ha),
    endpointDTM_add hab hb (hg b hb) (hh b hb)]
  ring

/-- Subtractivity of `alphaDTM` on `[a, b]` (with `a < b`) for `C^k` functions on `[a, b]`. -/
theorem alphaDTM_sub {g h : ℝ → ℝ} {a b α : ℝ} {k : ℕ}
    (hab : a < b) (hg : ContDiffOn ℝ k g (Set.Icc a b))
    (hh : ContDiffOn ℝ k h (Set.Icc a b)) :
    alphaDTM (fun x ↦ g x - h x) a b α k = alphaDTM g a b α k - alphaDTM h a b α k := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  rw [alphaDTM_def, alphaDTM_def, alphaDTM_def,
    endpointDTM_sub hab ha (hg a ha) (hh a ha),
    endpointDTM_sub hab hb (hg b hb) (hh b hb)]
  ring

/-- Additivity of `alphaApproxTrunc` of order `N` on `[a, b]` (with `a < b`) for `C^N` functions
on `[a, b]`. -/
theorem alphaApproxTrunc_add {g h : ℝ → ℝ} {a b α : ℝ} {N : ℕ} {x : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ N g (Set.Icc a b))
    (hh : ContDiffOn ℝ N h (Set.Icc a b)) :
    alphaApproxTrunc (fun y ↦ g y + h y) a b α N x =
      alphaApproxTrunc g a b α N x + alphaApproxTrunc h a b α N x := by
  simp only [alphaApproxTrunc_def, alphaInverseDTMTrunc_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : (k : ℕ∞ω) ≤ (N : ℕ∞ω) := mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [alphaDTM_add hab (hg.of_le hkN) (hh.of_le hkN), add_mul]

/-- Subtractivity of `alphaApproxTrunc` of order `N` on `[a, b]` (with `a < b`) for `C^N`
functions on `[a, b]`. -/
theorem alphaApproxTrunc_sub {g h : ℝ → ℝ} {a b α : ℝ} {N : ℕ} {x : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ N g (Set.Icc a b))
    (hh : ContDiffOn ℝ N h (Set.Icc a b)) :
    alphaApproxTrunc (fun y ↦ g y - h y) a b α N x =
      alphaApproxTrunc g a b α N x - alphaApproxTrunc h a b α N x := by
  simp only [alphaApproxTrunc_def, alphaInverseDTMTrunc_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : (k : ℕ∞ω) ≤ (N : ℕ∞ω) := mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [alphaDTM_sub hab (hg.of_le hkN) (hh.of_le hkN), sub_mul]

/-- Additivity of `HasSum` for the `α`-parameterized differential transform series of `C^∞`
functions on `[a, b]` (with `a < b`). -/
theorem hasSum_alphaDTM_add {g h : ℝ → ℝ} {a b α x lg lh : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Set.Icc a b))
    (hsg : HasSum (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k) lg)
    (hsh : HasSum (fun k ↦ alphaDTM h a b α k * (x - alphaCenter a b α) ^ k) lh) :
    HasSum (fun k ↦ alphaDTM (fun y ↦ g y + h y) a b α k * (x - alphaCenter a b α) ^ k)
      (lg + lh) := by
  refine (hsg.add hsh).congr_fun fun k ↦ ?_
  rw [alphaDTM_add hab (hg.of_le (by simp)) (hh.of_le (by simp)), add_mul]

/-- Subtractivity of `HasSum` for the `α`-parameterized differential transform series of `C^∞`
functions on `[a, b]` (with `a < b`). -/
theorem hasSum_alphaDTM_sub {g h : ℝ → ℝ} {a b α x lg lh : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Set.Icc a b))
    (hsg : HasSum (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k) lg)
    (hsh : HasSum (fun k ↦ alphaDTM h a b α k * (x - alphaCenter a b α) ^ k) lh) :
    HasSum (fun k ↦ alphaDTM (fun y ↦ g y - h y) a b α k * (x - alphaCenter a b α) ^ k)
      (lg - lh) := by
  refine (hsg.sub hsh).congr_fun fun k ↦ ?_
  rw [alphaDTM_sub hab (hg.of_le (by simp)) (hh.of_le (by simp)), sub_mul]

/-- Summability of the `α`-parameterized differential transform series for the sum of two `C^∞`
functions on `[a, b]` (with `a < b`) whose individual transform series are summable at `x`. -/
theorem summable_alphaDTM_add {g h : ℝ → ℝ} {a b α x : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Set.Icc a b))
    (hsg : Summable (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k))
    (hsh : Summable (fun k ↦ alphaDTM h a b α k * (x - alphaCenter a b α) ^ k)) :
    Summable (fun k ↦ alphaDTM (fun y ↦ g y + h y) a b α k * (x - alphaCenter a b α) ^ k) :=
  (hasSum_alphaDTM_add hab hg hh hsg.hasSum hsh.hasSum).summable

/-- Summability of the `α`-parameterized differential transform series for the difference of two
`C^∞` functions on `[a, b]` (with `a < b`) whose individual transform series are summable at `x`.
-/
theorem summable_alphaDTM_sub {g h : ℝ → ℝ} {a b α x : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Set.Icc a b))
    (hsg : Summable (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k))
    (hsh : Summable (fun k ↦ alphaDTM h a b α k * (x - alphaCenter a b α) ^ k)) :
    Summable (fun k ↦ alphaDTM (fun y ↦ g y - h y) a b α k * (x - alphaCenter a b α) ^ k) :=
  (hasSum_alphaDTM_sub hab hg hh hsg.hasSum hsh.hasSum).summable

/-- Additivity of `alphaApprox` on `[a, b]` (with `a < b`) for `C^∞` functions whose individual
`α`-parameterized differential transform series converge at `x`. -/
theorem alphaApprox_add {g h : ℝ → ℝ} {a b α x : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Set.Icc a b))
    (hsg : Summable (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k))
    (hsh : Summable (fun k ↦ alphaDTM h a b α k * (x - alphaCenter a b α) ^ k)) :
    alphaApprox (fun y ↦ g y + h y) a b α x =
      alphaApprox g a b α x + alphaApprox h a b α x := by
  rw [alphaApprox_def, alphaApprox_def, alphaApprox_def,
    alphaInverseDTM_def, alphaInverseDTM_def, alphaInverseDTM_def]
  exact (hasSum_alphaDTM_add hab hg hh hsg.hasSum hsh.hasSum).tsum_eq

/-- Subtractivity of `alphaApprox` on `[a, b]` (with `a < b`) for `C^∞` functions whose individual
`α`-parameterized differential transform series converge at `x`. -/
theorem alphaApprox_sub {g h : ℝ → ℝ} {a b α x : ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ ∞ g (Set.Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Set.Icc a b))
    (hsg : Summable (fun k ↦ alphaDTM g a b α k * (x - alphaCenter a b α) ^ k))
    (hsh : Summable (fun k ↦ alphaDTM h a b α k * (x - alphaCenter a b α) ^ k)) :
    alphaApprox (fun y ↦ g y - h y) a b α x =
      alphaApprox g a b α x - alphaApprox h a b α x := by
  rw [alphaApprox_def, alphaApprox_def, alphaApprox_def,
    alphaInverseDTM_def, alphaInverseDTM_def, alphaInverseDTM_def]
  exact (hasSum_alphaDTM_sub hab hg hh hsg.hasSum hsh.hasSum).tsum_eq

end AddSub

section IteratedDeriv

/-- Endpoint differential transform of the `m`-th iterated derivative within `[a, b]`, expressed
using factorials. -/
theorem endpointDTM_iteratedDerivWithin (f : ℝ → ℝ) (m : ℕ) (a b x₀ : ℝ) (k : ℕ) :
    endpointDTM (iteratedDerivWithin m f (Set.Icc a b)) a b x₀ k =
      ((k + m)! : ℝ) / k ! * endpointDTM f a b x₀ (k + m) := by
  have hiter :
      iteratedDerivWithin k (iteratedDerivWithin m f (Set.Icc a b)) (Set.Icc a b) x₀ =
        iteratedDerivWithin (k + m) f (Set.Icc a b) x₀ := by
    have hfun : iteratedDerivWithin m f (Set.Icc a b) =
        (fun g : ℝ → ℝ ↦ derivWithin g (Set.Icc a b))^[m] f := by
      ext y
      exact iteratedDerivWithin_eq_iterate
    rw [iteratedDerivWithin_eq_iterate, hfun, ← Function.iterate_add_apply,
      ← iteratedDerivWithin_eq_iterate]
  rw [endpointDTM_eq_iteratedDerivWithin_div, hiter, endpointDTM_eq_iteratedDerivWithin_div]
  field_simp

/-- `α`-parameterized differential transform of the `m`-th iterated derivative within `[a, b]`,
expressed using factorials. -/
theorem alphaDTM_iteratedDerivWithin (f : ℝ → ℝ) (m : ℕ) (a b α : ℝ) (k : ℕ) :
    alphaDTM (iteratedDerivWithin m f (Set.Icc a b)) a b α k =
      ((k + m)! : ℝ) / k ! * alphaDTM f a b α (k + m) := by
  rw [alphaDTM_def, endpointDTM_iteratedDerivWithin, endpointDTM_iteratedDerivWithin, alphaDTM_def]
  ring

/-- `α`-parameterized differential transform of the `m`-th iterated derivative within `[a, b]`,
expressed using the ascending factorial `(k + 1)(k + 2)⋯(k + m)`. -/
theorem alphaDTM_iteratedDerivWithin_ascFactorial (f : ℝ → ℝ) (m : ℕ) (a b α : ℝ) (k : ℕ) :
    alphaDTM (iteratedDerivWithin m f (Set.Icc a b)) a b α k =
      ((k + 1).ascFactorial m : ℝ) * alphaDTM f a b α (k + m) := by
  rw [alphaDTM_iteratedDerivWithin]
  have hnat : (k ! : ℝ) * ((k + 1).ascFactorial m : ℝ) = ((k + m)! : ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial k m
  have hdiv : ((k + 1).ascFactorial m : ℝ) = ((k + m)! : ℝ) / k ! := by
    rw [eq_div_iff (by positivity), mul_comm, hnat]
  rw [hdiv]

/-- `α`-parameterized approximation of the `m`-th iterated derivative within `[a, b]`. -/
theorem alphaApprox_iteratedDerivWithin (f : ℝ → ℝ) (m : ℕ) (a b α x : ℝ) :
    alphaApprox (iteratedDerivWithin m f (Set.Icc a b)) a b α x =
      ∑' k, ((k + m)! : ℝ) / k ! * alphaDTM f a b α (k + m) * (x - alphaCenter a b α) ^ k := by
  simp only [alphaApprox_def, alphaInverseDTM_def, alphaDTM_iteratedDerivWithin]

private lemma contDiffAt_iteratedDeriv_of_add {f : ℝ → ℝ} {x₀ : ℝ} {k m : ℕ}
    (hf : ContDiffAt ℝ (k + m : ℕ) f x₀) :
    ContDiffAt ℝ k (iteratedDeriv m f) x₀ := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.toContinuousLinearEquiv
    : (ℝ [×m]→L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp x₀
    (hf.iteratedFDeriv_right (by norm_cast))

/-- `α`-parameterized differential transform of the global `m`-th iterated derivative
`iteratedDeriv m f` on `[a, b]` (with `a < b`), assuming `f` is `C^{k + m}` at both endpoints `a`
and `b`. -/
theorem alphaDTM_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} {a b α : ℝ} {k : ℕ}
    (hab : a < b) (hfa : ContDiffAt ℝ (k + m : ℕ) f a) (hfb : ContDiffAt ℝ (k + m : ℕ) f b) :
    alphaDTM (iteratedDeriv m f) a b α k =
      ((k + m)! : ℝ) / k ! * alphaDTM f a b α (k + m) := by
  rw [alphaDTM_eq_classicalDTM hab (contDiffAt_iteratedDeriv_of_add hfa)
      (contDiffAt_iteratedDeriv_of_add hfb),
    classicalDTM_iteratedDeriv, classicalDTM_iteratedDeriv,
    alphaDTM_eq_classicalDTM hab hfa hfb]
  ring

/-- `α`-parameterized differential transform of the global `m`-th iterated derivative on `[a, b]`
(with `a < b`), expressed using the ascending factorial `(k + 1).ascFactorial m`. -/
theorem alphaDTM_iteratedDeriv_ascFactorial {f : ℝ → ℝ} {m : ℕ} {a b α : ℝ} {k : ℕ}
    (hab : a < b) (hfa : ContDiffAt ℝ (k + m : ℕ) f a) (hfb : ContDiffAt ℝ (k + m : ℕ) f b) :
    alphaDTM (iteratedDeriv m f) a b α k =
      ((k + 1).ascFactorial m : ℝ) * alphaDTM f a b α (k + m) := by
  rw [alphaDTM_iteratedDeriv hab hfa hfb]
  have hnat : (k ! : ℝ) * ((k + 1).ascFactorial m : ℝ) = ((k + m)! : ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial k m
  have hdiv : ((k + 1).ascFactorial m : ℝ) = ((k + m)! : ℝ) / k ! := by
    rw [eq_div_iff (by positivity), mul_comm, hnat]
  rw [hdiv]

/-- `α`-parameterized approximation of the global `m`-th iterated derivative `iteratedDeriv m f`
on `[a, b]` (with `a < b`), assuming `f` is `C^∞` at both endpoints `a` and `b`. -/
theorem alphaApprox_iteratedDeriv {f : ℝ → ℝ} {m : ℕ} {a b α x : ℝ}
    (hab : a < b) (hfa : ContDiffAt ℝ ∞ f a) (hfb : ContDiffAt ℝ ∞ f b) :
    alphaApprox (iteratedDeriv m f) a b α x =
      ∑' k, ((k + m)! : ℝ) / k ! * alphaDTM f a b α (k + m) * (x - alphaCenter a b α) ^ k := by
  simp only [alphaApprox_def, alphaInverseDTM_def]
  refine tsum_congr fun k ↦ ?_
  rw [alphaDTM_iteratedDeriv hab (hfa.of_le (by simp)) (hfb.of_le (by simp))]

/-- Termwise derivative of the `N`-term truncated inverse transform `alphaInverseDTMTrunc`. -/
theorem deriv_alphaInverseDTMTrunc (D : ℕ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    deriv (alphaInverseDTMTrunc D a b α N) x =
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * D k * (x - alphaCenter a b α) ^ (k - 1) := by
  have hfun : alphaInverseDTMTrunc D a b α N =
      fun y ↦ ∑ k ∈ Finset.range (N + 1), D k * (y - alphaCenter a b α) ^ k :=
    funext (alphaInverseDTMTrunc_def D a b α N)
  rw [hfun]
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ ∑ k ∈ Finset.range (N + 1), D k * (y - alphaCenter a b α) ^ k)
      (∑ k ∈ Finset.range (N + 1), (k : ℝ) * D k * (x - alphaCenter a b α) ^ (k - 1)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - alphaCenter a b α) ^ k)
        ((k : ℝ) * (x - alphaCenter a b α) ^ (k - 1) * 1) x :=
      ((hasDerivAt_id' x).sub_const (alphaCenter a b α)).pow k
    convert hpow.const_mul (D k) using 1
    ring
  exact hderiv.deriv

/-- Termwise derivative of the `N`-term `α`-parameterized approximation `alphaApproxTrunc`. -/
theorem deriv_alphaApproxTrunc (f : ℝ → ℝ) (a b α : ℝ) (N : ℕ) (x : ℝ) :
    deriv (alphaApproxTrunc f a b α N) x =
      ∑ k ∈ Finset.range (N + 1),
        (k : ℝ) * alphaDTM f a b α k * (x - alphaCenter a b α) ^ (k - 1) := by
  have hfun : alphaApproxTrunc f a b α N = alphaInverseDTMTrunc (alphaDTM f a b α) a b α N :=
    funext (alphaApproxTrunc_def f a b α N)
  rw [hfun, deriv_alphaInverseDTMTrunc]

/-- When `(FormalMultilinearSeries.ofScalars ℝ D).radius` is positive, `alphaInverseDTM D a b α`
has formal power series `FormalMultilinearSeries.ofScalars ℝ D` on the open ball of convergence
centered at `alphaCenter a b α`. -/
theorem hasFPowerSeriesOnBall_alphaInverseDTM {D : ℕ → ℝ} (a b α : ℝ)
    (hr : 0 < (FormalMultilinearSeries.ofScalars ℝ D).radius) :
    HasFPowerSeriesOnBall (alphaInverseDTM D a b α)
      (FormalMultilinearSeries.ofScalars ℝ D) (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ D).radius := by
  set p := FormalMultilinearSeries.ofScalars ℝ D
  have hp : HasFPowerSeriesOnBall (fun z ↦ p.sum (z - alphaCenter a b α)) p
      (alphaCenter a b α) p.radius := by
    simpa using (p.hasFPowerSeriesOnBall hr).comp_sub (alphaCenter a b α)
  refine hp.congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum D (z - alphaCenter a b α) =
    alphaInverseDTM D a b α z
  rw [alphaInverseDTM_def, FormalMultilinearSeries.ofScalars_sum_eq]
  simp

private lemma hasFPowerSeriesOnBall_deriv_ofScalars {g : ℝ → ℝ} {D : ℕ → ℝ} {c : ℝ} {r : ENNReal}
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ D) c r) :
    HasFPowerSeriesOnBall (deriv g)
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ ((k + 1 : ℕ) : ℝ) * D (k + 1))) c r := by
  have hfderiv := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hg.fderiv
  have hfun : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) ∘ fderiv ℝ g) = deriv g := rfl
  have hser : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries
      (FormalMultilinearSeries.ofScalars ℝ D).derivSeries =
      FormalMultilinearSeries.ofScalars ℝ (fun k ↦ ((k + 1 : ℕ) : ℝ) * D (k + 1)) := by
    ext k
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    congr 1
    change ((FormalMultilinearSeries.ofScalars ℝ D).derivSeries.coeff k) 1 =
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ ((n + 1 : ℕ) : ℝ) * D (n + 1))).coeff k
    rw [FormalMultilinearSeries.derivSeries_coeff_one, FormalMultilinearSeries.coeff_ofScalars,
      FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul]
  rwa [hfun, hser] at hfderiv

private lemma hasFPowerSeriesOnBall_iteratedDeriv_ofScalars {g : ℝ → ℝ} {D : ℕ → ℝ} {c : ℝ}
    {r : ENNReal} (m : ℕ)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ D) c r) :
    HasFPowerSeriesOnBall (iteratedDeriv m g)
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ ((k + m)! : ℝ) / k ! * D (k + m))) c r := by
  induction m with
  | zero =>
    have hD : (fun k ↦ ((k + 0)! : ℝ) / k ! * D (k + 0)) = D := by
      ext k
      have hkne : (k ! : ℝ) ≠ 0 := by positivity
      simp [div_self hkne]
    rw [iteratedDeriv_zero, hD]
    exact hg
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hstep := hasFPowerSeriesOnBall_deriv_ofScalars ih
    have hcoeff :
        (fun k ↦ ((k + 1 : ℕ) : ℝ) * (((k + 1 + m)! : ℝ) / (k + 1)! * D (k + 1 + m))) =
          fun k ↦ ((k + (m + 1))! : ℝ) / k ! * D (k + (m + 1)) := by
      ext k
      have hadd : k + 1 + m = k + (m + 1) := by omega
      rw [hadd, Nat.factorial_succ]
      push_cast
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k ! : ℝ) ≠ 0 := by positivity
      field_simp
    rwa [hcoeff] at hstep

/-- Inside the open ball of convergence of `FormalMultilinearSeries.ofScalars ℝ D` around
`alphaCenter a b α`, the termwise derivative series has sum `deriv (alphaInverseDTM D a b α) x`. -/
theorem hasSum_deriv_alphaInverseDTM {D : ℕ → ℝ} {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ D).radius) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * D k * (x - alphaCenter a b α) ^ (k - 1))
      (deriv (alphaInverseDTM D a b α) x) := by
  have hr : 0 < (FormalMultilinearSeries.ofScalars ℝ D).radius :=
    pos_of_gt (Metric.mem_eball.mp hx)
  have hp := hasFPowerSeriesOnBall_deriv_ofScalars (hasFPowerSeriesOnBall_alphaInverseDTM a b α hr)
  have hsum := hp.hasSum_sub hx
  have hshift : HasSum
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * D (k + 1) * (x - alphaCenter a b α) ^ k)
      (deriv (alphaInverseDTM D a b α) x) := by
    refine hsum.congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [smul_eq_mul]
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

/-- Inside the open ball of convergence, the termwise derivative series of
`alphaInverseDTM D a b α` is summable. -/
theorem summable_deriv_alphaInverseDTM {D : ℕ → ℝ} {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ D).radius) :
    Summable (fun k : ℕ ↦ (k : ℝ) * D k * (x - alphaCenter a b α) ^ (k - 1)) :=
  (hasSum_deriv_alphaInverseDTM hx).summable

/-- Termwise differentiation of the infinite inverse transform `alphaInverseDTM D a b α` inside its
open ball of convergence. -/
theorem deriv_alphaInverseDTM {D : ℕ → ℝ} {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ D).radius) :
    deriv (alphaInverseDTM D a b α) x =
      ∑' k : ℕ, (k : ℝ) * D k * (x - alphaCenter a b α) ^ (k - 1) :=
  (hasSum_deriv_alphaInverseDTM hx).tsum_eq.symm

/-- Inside the open ball of convergence of `FormalMultilinearSeries.ofScalars ℝ D` around
`alphaCenter a b α`, the `m`-th termwise derivative series has sum
`iteratedDeriv m (alphaInverseDTM D a b α) x`. -/
theorem hasSum_iteratedDeriv_alphaInverseDTM {D : ℕ → ℝ} (m : ℕ) {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ D).radius) :
    HasSum (fun k : ℕ ↦ ((k + m)! : ℝ) / k ! * D (k + m) * (x - alphaCenter a b α) ^ k)
      (iteratedDeriv m (alphaInverseDTM D a b α) x) := by
  have hr : 0 < (FormalMultilinearSeries.ofScalars ℝ D).radius :=
    pos_of_gt (Metric.mem_eball.mp hx)
  have hp := hasFPowerSeriesOnBall_iteratedDeriv_ofScalars m
    (hasFPowerSeriesOnBall_alphaInverseDTM a b α hr)
  refine (hp.hasSum_sub hx).congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [smul_eq_mul]

/-- Termwise `m`-th iterated derivative of `alphaInverseDTM D a b α` inside its open ball of
convergence. -/
theorem iteratedDeriv_alphaInverseDTM {D : ℕ → ℝ} (m : ℕ) {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ D).radius) :
    iteratedDeriv m (alphaInverseDTM D a b α) x =
      ∑' k : ℕ, ((k + m)! : ℝ) / k ! * D (k + m) * (x - alphaCenter a b α) ^ k :=
  (hasSum_iteratedDeriv_alphaInverseDTM m hx).tsum_eq.symm

/-- Inside the open ball of convergence of the `α`-parameterized transform series of `f`, the
termwise derivative series has sum `deriv (alphaApprox f a b α) x`. -/
theorem hasSum_deriv_alphaApprox {f : ℝ → ℝ} {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ (alphaDTM f a b α)).radius) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * alphaDTM f a b α k * (x - alphaCenter a b α) ^ (k - 1))
      (deriv (alphaApprox f a b α) x) := by
  have hfun : alphaApprox f a b α = alphaInverseDTM (alphaDTM f a b α) a b α :=
    funext (alphaApprox_def f a b α)
  rw [hfun]
  exact hasSum_deriv_alphaInverseDTM hx

/-- Inside the open ball of convergence of the `α`-parameterized transform series of `f`, the
termwise derivative series is summable. -/
theorem summable_deriv_alphaApprox {f : ℝ → ℝ} {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ (alphaDTM f a b α)).radius) :
    Summable (fun k : ℕ ↦ (k : ℝ) * alphaDTM f a b α k * (x - alphaCenter a b α) ^ (k - 1)) :=
  (hasSum_deriv_alphaApprox hx).summable

/-- Termwise first derivative of `alphaApprox f a b α` inside the open ball of convergence of its
transform series. -/
theorem deriv_alphaApprox {f : ℝ → ℝ} {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ (alphaDTM f a b α)).radius) :
    deriv (alphaApprox f a b α) x =
      ∑' k : ℕ, (k : ℝ) * alphaDTM f a b α k * (x - alphaCenter a b α) ^ (k - 1) :=
  (hasSum_deriv_alphaApprox hx).tsum_eq.symm

/-- Termwise `m`-th iterated derivative expansion of `alphaApprox f a b α` inside the open ball of
convergence of its transform series. -/
theorem iteratedDeriv_alphaApprox_eq_tsum {f : ℝ → ℝ} (m : ℕ) {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ (alphaDTM f a b α)).radius) :
    iteratedDeriv m (alphaApprox f a b α) x =
      ∑' k : ℕ, ((k + m)! : ℝ) / k ! * alphaDTM f a b α (k + m) * (x - alphaCenter a b α) ^ k := by
  have hfun : alphaApprox f a b α = alphaInverseDTM (alphaDTM f a b α) a b α :=
    funext (alphaApprox_def f a b α)
  rw [hfun, iteratedDeriv_alphaInverseDTM m hx]

/-- Inside the open ball of convergence of the transform series of `f`, the `m`-th iterated
derivative of `alphaApprox f a b α` coincides with `alphaApprox` of the within-interval `m`-th
iterated derivative `iteratedDerivWithin m f (Set.Icc a b)`. -/
theorem iteratedDeriv_alphaApprox {f : ℝ → ℝ} (m : ℕ) {a b α x : ℝ}
    (hx : x ∈ Metric.eball (alphaCenter a b α)
      (FormalMultilinearSeries.ofScalars ℝ (alphaDTM f a b α)).radius) :
    iteratedDeriv m (alphaApprox f a b α) x =
      alphaApprox (iteratedDerivWithin m f (Set.Icc a b)) a b α x := by
  rw [iteratedDeriv_alphaApprox_eq_tsum m hx, alphaApprox_iteratedDerivWithin]

end IteratedDeriv

section Monomials

/-- Endpoint differential transform of the monomial `fun x ↦ x ^ m` on `[a, b]` (with `a < b`) at
`x₀ ∈ [a, b]`. -/
theorem endpointDTM_pow {m : ℕ} {a b x₀ : ℝ} {k : ℕ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b) :
    endpointDTM (fun x ↦ x ^ m) a b x₀ k =
      if k < m then (m.choose k : ℝ) * x₀ ^ (m - k) else if k = m then 1 else 0 := by
  rw [endpointDTM_eq_classicalDTM hab hx₀ (by fun_prop), classicalDTM_pow]

/-- `α`-parameterized differential transform of the monomial `fun x ↦ x ^ m` on `[a, b]` (with
`a < b`). -/
theorem alphaDTM_pow {m : ℕ} {a b α : ℝ} {k : ℕ} (hab : a < b) :
    alphaDTM (fun x ↦ x ^ m) a b α k =
      if k < m then (m.choose k : ℝ) * (α * a ^ (m - k) + (1 - α) * b ^ (m - k))
      else if k = m then 1 else 0 := by
  rw [alphaDTM_eq_classicalDTM hab (by fun_prop) (by fun_prop),
    classicalDTM_pow, classicalDTM_pow]
  split_ifs <;> ring

/-- For `k < m` and `a < b`, the `k`-th `α`-parameterized differential transform of `fun x ↦ x ^ m`
equals `(m.choose k) * (α * a ^ (m - k) + (1 - α) * b ^ (m - k))`. -/
theorem alphaDTM_pow_lt {m : ℕ} {a b α : ℝ} {k : ℕ} (hab : a < b) (hkm : k < m) :
    alphaDTM (fun x ↦ x ^ m) a b α k =
      (m.choose k : ℝ) * (α * a ^ (m - k) + (1 - α) * b ^ (m - k)) := by
  simp only [alphaDTM_pow hab, hkm, ↓reduceIte]

/-- For `a < b`, the `m`-th `α`-parameterized differential transform of `fun x ↦ x ^ m` equals `1`.
-/
theorem alphaDTM_pow_self {m : ℕ} {a b α : ℝ} (hab : a < b) :
    alphaDTM (fun x ↦ x ^ m) a b α m = 1 := by
  simp only [alphaDTM_pow hab, lt_irrefl, ↓reduceIte]

/-- For `m < k` and `a < b`, the `k`-th `α`-parameterized differential transform of `fun x ↦ x ^ m`
vanishes. -/
theorem alphaDTM_pow_gt {m : ℕ} {a b α : ℝ} {k : ℕ} (hab : a < b) (hmk : m < k) :
    alphaDTM (fun x ↦ x ^ m) a b α k = 0 := by
  simp only [alphaDTM_pow hab, hmk.not_gt, hmk.ne', ↓reduceIte]

/-- `α`-parameterized differential transform of the identity function `fun x ↦ x` on `[a, b]`
(with `a < b`). -/
theorem alphaDTM_id {a b α : ℝ} {k : ℕ} (hab : a < b) :
    alphaDTM (fun x ↦ x) a b α k =
      if k = 0 then alphaCenter a b α else if k = 1 then 1 else 0 := by
  have hid : (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ (1 : ℕ) := by
    ext x
    simp
  rw [hid, alphaDTM_pow hab]
  rcases k with _ | _ | k
  · simp [alphaCenter_def]
  · simp
  · simp

private lemma hasSum_alphaDTM_id {a b α x : ℝ} (hab : a < b) :
    HasSum (fun k ↦ alphaDTM (fun y ↦ y) a b α k * (x - alphaCenter a b α) ^ k) x := by
  have hsupp : ∀ k ∉ Finset.range 2,
      alphaDTM (fun y ↦ y) a b α k * (x - alphaCenter a b α) ^ k = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    rw [alphaDTM_id hab]
    split_ifs <;> first | omega | exact zero_mul _
  have heval : x = ∑ k ∈ Finset.range 2,
      alphaDTM (fun y ↦ y) a b α k * (x - alphaCenter a b α) ^ k := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, alphaDTM_id hab, alphaDTM_id hab]
    simp only [↓reduceIte, one_ne_zero, pow_zero, mul_one, pow_one, one_mul]
    ring
  nth_rw 2 [heval]
  exact hasSum_sum_of_ne_finset_zero hsupp

/-- For `a < b`, the `α`-parameterized approximation reproduces the identity function `fun y ↦ y`
identically for all `α, x : ℝ`. -/
theorem alphaApprox_id {a b α x : ℝ} (hab : a < b) :
    alphaApprox (fun y ↦ y) a b α x = x := by
  rw [alphaApprox_def, alphaInverseDTM_def]
  exact (hasSum_alphaDTM_id hab).tsum_eq

/-- For `a < b` and truncation order `1 ≤ N`, the `N`-term `α`-parameterized approximation
reproduces the identity function `fun y ↦ y` identically for all `α, x : ℝ`. -/
theorem alphaApproxTrunc_id {a b α : ℝ} {N : ℕ} {x : ℝ} (hab : a < b) (hN : 1 ≤ N) :
    alphaApproxTrunc (fun y ↦ y) a b α N x = x := by
  rw [alphaApproxTrunc_def, alphaInverseDTMTrunc_def,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, alphaDTM_id hab, alphaDTM_id hab]
    simp only [↓reduceIte, one_ne_zero, pow_zero, mul_one, pow_one, one_mul]
    ring
  · intro k _ hk2
    have hge : 2 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk2)
    rw [alphaDTM_id hab]
    split_ifs <;> first | omega | exact zero_mul _

/-- For `a < b`, the `α`-parameterized approximation reproduces every affine function
`fun y ↦ c * y + d` identically for all `α, x : ℝ`. -/
theorem alphaApprox_affine (c d : ℝ) {a b α x : ℝ} (hab : a < b) :
    alphaApprox (fun y ↦ c * y + d) a b α x = c * x + d := by
  have hlin : ContDiffOn ℝ ∞ (fun y : ℝ ↦ c * y) (Set.Icc a b) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hsum_lin :
      Summable (fun k ↦ alphaDTM (fun y ↦ c * y) a b α k * (x - alphaCenter a b α) ^ k) :=
    summable_alphaDTM_const_mul c (hasSum_alphaDTM_id hab).summable
  rw [alphaApprox_add hab hlin contDiffOn_const hsum_lin (summable_alphaDTM_const d a b α x),
    alphaApprox_const_mul, alphaApprox_id hab, alphaApprox_const]

/-- For `a < b`, the `α`-parameterized approximation of `fun y ↦ y ^ 2` equals
`x ^ 2 + α * (1 - α) * (b - a) ^ 2`, shifting `x ^ 2` by the endpoint variance term
`α * (1 - α) * (b - a) ^ 2`. -/
theorem alphaApprox_sq {a b α x : ℝ} (hab : a < b) :
    alphaApprox (fun y ↦ y ^ 2) a b α x = x ^ 2 + α * (1 - α) * (b - a) ^ 2 := by
  rw [alphaApprox_def, alphaInverseDTM_def]
  have hsupp : ∀ k ∉ Finset.range 3,
      alphaDTM (fun y ↦ y ^ 2) a b α k * (x - alphaCenter a b α) ^ k = 0 := by
    intro k hk
    have hk3 : 2 < k := Nat.lt_of_not_ge (by
      have := Finset.mem_range.not.mp hk
      omega)
    rw [alphaDTM_pow_gt hab hk3, zero_mul]
  rw [tsum_eq_sum hsupp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    alphaDTM_pow_lt hab (by omega : 0 < 2), alphaDTM_pow_lt hab (by omega : 1 < 2),
    alphaDTM_pow_self hab, alphaCenter_def]
  norm_num [Nat.choose]
  ring

/-- For `a < b` and any strict interior parameter `α ∈ (0, 1)`, the `α`-parameterized approximation
of `fun y ↦ y ^ 2` differs strictly from `x ^ 2` at every point `x : ℝ`. -/
theorem alphaApprox_sq_ne {a b α : ℝ} (hab : a < b) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    alphaApprox (fun y ↦ y ^ 2) a b α x ≠ x ^ 2 := by
  rw [alphaApprox_sq hab]
  have hpos : 0 < α * (1 - α) * (b - a) ^ 2 := by
    have hα0 : 0 < α := hα.1
    have hα1 : 0 < 1 - α := sub_pos.mpr hα.2
    have hba : 0 < b - a := sub_pos.mpr hab
    positivity
  linarith

end Monomials

section Mul

/-- Leibniz product rule for `endpointDTM` on `[a, b]` (with `a < b`) at `x₀ ∈ [a, b]` for
functions that are `C^k` within `[a, b]` at `x₀`. -/
theorem endpointDTM_mul {g h : ℝ → ℝ} {a b x₀ : ℝ} {k : ℕ}
    (hab : a < b) (hx₀ : x₀ ∈ Set.Icc a b)
    (hg : ContDiffWithinAt ℝ k g (Set.Icc a b) x₀)
    (hh : ContDiffWithinAt ℝ k h (Set.Icc a b) x₀) :
    endpointDTM (fun x ↦ g x * h x) a b x₀ k =
      ∑ m ∈ Finset.range (k + 1), endpointDTM g a b x₀ m * endpointDTM h a b x₀ (k - m) := by
  have hmul : (fun x ↦ g x * h x) = g * h := rfl
  rw [endpointDTM_eq_iteratedDerivWithin_div, hmul,
    iteratedDerivWithin_mul hx₀ (uniqueDiffOn_Icc hab) hg hh, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hchoose : ((k.choose m : ℝ) * m ! * (k - m)!) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  rw [endpointDTM_eq_iteratedDerivWithin_div, endpointDTM_eq_iteratedDerivWithin_div]
  have hmne : (m ! : ℝ) ≠ 0 := by positivity
  have hkmne : ((k - m)! : ℝ) ≠ 0 := by positivity
  have hkne : (k ! : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    (k.choose m : ℝ) * iteratedDerivWithin m g (Set.Icc a b) x₀ *
        iteratedDerivWithin (k - m) h (Set.Icc a b) x₀ * (m ! : ℝ) * ((k - m)! : ℝ)
      = ((k.choose m : ℝ) * m ! * (k - m)!) *
          (iteratedDerivWithin m g (Set.Icc a b) x₀ *
            iteratedDerivWithin (k - m) h (Set.Icc a b) x₀) := by ring
    _ = (k ! : ℝ) *
          (iteratedDerivWithin m g (Set.Icc a b) x₀ *
            iteratedDerivWithin (k - m) h (Set.Icc a b) x₀) := by rw [hchoose]
    _ = iteratedDerivWithin m g (Set.Icc a b) x₀ *
          iteratedDerivWithin (k - m) h (Set.Icc a b) x₀ * (k ! : ℝ) := by ring

/-- Product rule for `alphaDTM` on `[a, b]` (with `a < b`) for `C^k` functions on `[a, b]`. -/
theorem alphaDTM_mul {g h : ℝ → ℝ} {a b α : ℝ} {k : ℕ}
    (hab : a < b) (hg : ContDiffOn ℝ k g (Set.Icc a b))
    (hh : ContDiffOn ℝ k h (Set.Icc a b)) :
    alphaDTM (fun x ↦ g x * h x) a b α k =
      ∑ m ∈ Finset.range (k + 1),
        (α * endpointDTM g a b a m * endpointDTM h a b a (k - m) +
          (1 - α) * endpointDTM g a b b m * endpointDTM h a b b (k - m)) := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab.le
  rw [alphaDTM_def, endpointDTM_mul hab ha (hg a ha) (hh a ha),
    endpointDTM_mul hab hb (hg b hb) (hh b hb), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

end Mul

end Papers.arxiv_1507_03803.DiffTransform
