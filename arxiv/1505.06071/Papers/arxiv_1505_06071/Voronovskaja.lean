module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meenu Goyal, P. N. Agrawal, "Bivaraiate
   Generalized Baskakov Kantorovich Operators", arXiv:1505.06071,
   https://arxiv.org/abs/1505.06071. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1505_06071.MomentBounds
public import Papers.arxiv_1505_06071.TaylorRemainder
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Voronovskaja Asymptotic Theorem and Operator Differentiation

This module develops higher weighted central moment estimates, a polynomial-growth predicate
`IsPolyBounded` with linearity, monotonicity, and symmetry (`baskakovKantorovich2D_swap`) for the
bivariate generalized Baskakov-Kantorovich operator $K_{n_1,n_2}^a$, the repaired Voronovskaja
asymptotic theorem (`\label{t9}`, `main.tex` lines 488--529), a full disproof of the printed
asymptotic formula (see `README.md`, `## Formalization Notes` §2), and termwise differentiation of
$K_{n_1,n_2}^a$ with respect to the first variable (`hasDerivAt_baskakovKantorovich2D_fst`).

## Main declarations

* `Papers.arxiv_1505_06071.baskakovKantorovich1D_sub_pow_div_weight1D_abs_le`:
  order $O((n+1)^{-\lfloor (p+1)/2 \rfloor})$ estimate for
  $K_n^a((t-x)^p / \omega_\gamma(t); x)$.
* `Papers.arxiv_1505_06071.IsPolyBounded`: continuity and polynomial growth bound on $I$.
* `Papers.arxiv_1505_06071.tendsto_voronovskaja_baskakovKantorovich2D`:
  Voronovskaja-type asymptotic formula for $K_{n,n}^a(f; x, y)$ on $C_{\gamma_1,\gamma_2}^2(I)$.
* `Papers.arxiv_1505_06071.not_tendsto_voronovskaja_printed`:
  disproof of the printed coefficient $\frac{x}{2}(x+2)$ in the Voronovskaja formula.
* `Papers.arxiv_1505_06071.hasDerivAt_baskakovKantorovich2D_fst`:
  termwise differentiation of $\omega \mapsto K_{n_1,n_2}^a(g; \omega, y)$ at $x > 0$.
* `Papers.arxiv_1505_06071.baskakovKantorovich2D_swap`:
  coordinate-swap symmetry of $K_{n_1,n_2}^a$ on polynomially bounded functions.
-/

public section

namespace Papers.arxiv_1505_06071

open Set Filter Topology MeasureTheory BigOperators

/-! ### Higher Weighted Central Moment Bounds -/

/-- Squared inverse weight estimate: $(1 + t^\gamma)^2 \le 2(1 + t^{2\gamma})$ for $t \ge 0$. -/
lemma inv_weight1D_sq_le (γ : ℕ) {t : ℝ} (_ht : 0 ≤ t) :
    (weight1D γ t)⁻¹ ^ 2 ≤ 2 * (weight1D (2 * γ) t)⁻¹ := by
  simp only [inv_weight1D]
  have hpow : t ^ (2 * γ) = (t ^ γ) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hpow]
  nlinarith [sq_nonneg (1 - t ^ γ)]

private lemma sub_pow_div_weight1D_eq_add_sum (γ p : ℕ) (x t : ℝ) :
    (t - x) ^ p / weight1D γ t =
      (t - x) ^ p +
        ∑ j ∈ Finset.range (γ + 1),
          (Nat.choose γ j : ℝ) * x ^ (γ - j) * (t - x) ^ (j + p) := by
  rw [div_eq_mul_inv, inv_weight1D, mul_add, mul_one]
  congr 1
  have ht : t = (t - x) + x := by ring
  conv_lhs => rw [ht, add_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

private lemma intervalIntegrable_finset_sum_cell {ι : Type*} (n k : ℕ) (s : Finset ι)
    (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma kantorovichCellAvg1D_finset_sum_cell {ι : Type*} (n k : ℕ) (s : Finset ι)
    (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) :
    kantorovichCellAvg1D n k (fun t ↦ ∑ i ∈ s, f i t) =
      ∑ i ∈ s, kantorovichCellAvg1D n k (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [kantorovichCellAvg1D_const]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume
        ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) :=
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [kantorovichCellAvg1D_add n k hfa (intervalIntegrable_finset_sum_cell n k s f hfs), ih hfs]

private lemma kantorovichCellAvg1D_sub_pow_div_weight1D (n k γ p : ℕ) (x : ℝ) :
    kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ p / weight1D γ t) =
      kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ p) +
        ∑ j ∈ Finset.range (γ + 1), (Nat.choose γ j : ℝ) * x ^ (γ - j) *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p)) := by
  have hcont : ∀ r : ℕ, Continuous (fun t : ℝ ↦ (t - x) ^ r) :=
    fun r ↦ (continuous_id.sub continuous_const).pow r
  have hint : ∀ j ∈ Finset.range (γ + 1), IntervalIntegrable
      (fun t ↦ (Nat.choose γ j : ℝ) * x ^ (γ - j) * (t - x) ^ (j + p)) volume
      ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) :=
    fun j _ ↦ (continuous_const.mul (hcont (j + p))).intervalIntegrable _ _
  simp_rw [sub_pow_div_weight1D_eq_add_sum γ p x]
  rw [kantorovichCellAvg1D_add n k ((hcont p).intervalIntegrable _ _)
    (intervalIntegrable_finset_sum_cell n k _ _ hint),
    kantorovichCellAvg1D_finset_sum_cell n k _ _ hint]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ kantorovichCellAvg1D_smul n k _ _

/-- Summability of the generalized Baskakov-Kantorovich series for $(t - x)^p / \omega_\gamma(t)$.
-/
theorem summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow_div_weight1D (a : ℝ) (n γ p : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦
      baskakovWeight1D a n k x *
        kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ p / weight1D γ t)) := by
  simp_rw [kantorovichCellAvg1D_sub_pow_div_weight1D, mul_add, Finset.mul_sum]
  refine (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n p hx).add
    (summable_sum fun j _ ↦ ?_)
  have heq : (fun k : ℕ ↦ baskakovWeight1D a n k x *
        ((Nat.choose γ j : ℝ) * x ^ (γ - j) *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p)))) =
      fun k : ℕ ↦ ((Nat.choose γ j : ℝ) * x ^ (γ - j)) *
        (baskakovWeight1D a n k x *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p))) := by ext k; ring
  rw [heq]
  exact (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n (j + p) hx).mul_left _

/-- Binomial expansion of $K_n^a((t - x)^p / \omega_\gamma(t); x)$ in terms of central moments. -/
theorem baskakovKantorovich1D_sub_pow_div_weight1D_eq (a : ℝ) (n γ p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    baskakovKantorovich1D a n (fun t ↦ (t - x) ^ p / weight1D γ t) x =
      centralMoment1D a n p x + ∑ j ∈ Finset.range (γ + 1),
        (Nat.choose γ j : ℝ) * x ^ (γ - j) * centralMoment1D a n (j + p) x := by
  rw [baskakovKantorovich1D_def]
  simp_rw [kantorovichCellAvg1D_sub_pow_div_weight1D, mul_add, Finset.mul_sum]
  have hpart : ∀ j ∈ Finset.range (γ + 1),
      Summable (fun k : ℕ ↦ ((Nat.choose γ j : ℝ) * x ^ (γ - j)) *
        (baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p)))) :=
    fun j _ ↦ (summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n (j + p) hx).mul_left _
  have heq : (fun k : ℕ ↦ ∑ j ∈ Finset.range (γ + 1),
        baskakovWeight1D a n k x * ((Nat.choose γ j : ℝ) * x ^ (γ - j) *
          kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p)))) =
      fun k : ℕ ↦ ∑ j ∈ Finset.range (γ + 1), ((Nat.choose γ j : ℝ) * x ^ (γ - j)) *
        (baskakovWeight1D a n k x * kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p))) := by
    ext k; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum2 : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (γ + 1),
      baskakovWeight1D a n k x * ((Nat.choose γ j : ℝ) * x ^ (γ - j) *
        kantorovichCellAvg1D n k (fun t ↦ (t - x) ^ (j + p)))) := by
    rw [heq]; exact summable_sum hpart
  rw [(summable_baskakovWeight1D_kantorovichCellAvg1D_sub_pow a n p hx).tsum_add hsum2,
    ← baskakovKantorovich1D_def, ← centralMoment1D_def]
  congr 1
  rw [heq, (hasSum_sum fun j hj ↦ (hpart j hj).hasSum).tsum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, ← baskakovKantorovich1D_def, ← centralMoment1D_def]

/-- Pointwise asymptotic order bound for higher weighted central moments:
$|K_n^a((t - x)^p / \omega_\gamma(t); x)| \le C / (n + 1)^{\lfloor (p + 1) / 2 \rfloor}$. -/
theorem baskakovKantorovich1D_sub_pow_div_weight1D_abs_le {a : ℝ} (ha : 0 ≤ a) (γ p : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ C > 0, ∀ n : ℕ,
      |baskakovKantorovich1D a n (fun t ↦ (t - x) ^ p / weight1D γ t) x| ≤
        C / ((n : ℝ) + 1) ^ ((p + 1) / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := centralMoment1D_abs_le_order ha p
  have hC : ∀ j : ℕ, ∃ Cj > 0, ∀ n : ℕ,
      |centralMoment1D a n (j + p) x| ≤
        Cj * (1 + x) ^ (j + p) / ((n : ℝ) + 1) ^ ((j + p + 1) / 2) := fun j ↦ by
    obtain ⟨Cj, hCj_pos, hCj⟩ := centralMoment1D_abs_le_order ha (j + p)
    exact ⟨Cj, hCj_pos, fun n ↦ hCj n hx⟩
  choose Cj hCj_pos hCj using hC
  let C : ℝ := C₀ * (1 + x) ^ p +
    ∑ j ∈ Finset.range (γ + 1),
      (Nat.choose γ j : ℝ) * x ^ (γ - j) * (Cj j * (1 + x) ^ (j + p))
  have hC_pos : 0 < C := by
    have h0 : 0 < C₀ * (1 + x) ^ p := mul_pos hC₀_pos (pow_pos (by linarith) p)
    have hsum : 0 ≤ ∑ j ∈ Finset.range (γ + 1),
        (Nat.choose γ j : ℝ) * x ^ (γ - j) * (Cj j * (1 + x) ^ (j + p)) :=
      Finset.sum_nonneg fun j _ ↦ by
        have h1 : 0 ≤ (Nat.choose γ j : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ x ^ (γ - j) := pow_nonneg hx _
        have h3 : 0 ≤ Cj j := le_of_lt (hCj_pos j)
        have h4 : 0 ≤ (1 + x) ^ (j + p) := pow_nonneg (by linarith) _
        positivity
    linarith
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  rw [baskakovKantorovich1D_sub_pow_div_weight1D_eq a n γ p hx]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hterm : ∀ j ∈ Finset.range (γ + 1),
      |(Nat.choose γ j : ℝ) * x ^ (γ - j) * centralMoment1D a n (j + p) x| ≤
        (Nat.choose γ j : ℝ) * x ^ (γ - j) * (Cj j * (1 + x) ^ (j + p)) /
          ((n : ℝ) + 1) ^ ((p + 1) / 2) := fun j _ ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hx _)]
    have hpow_le : ((n : ℝ) + 1) ^ ((p + 1) / 2) ≤ ((n : ℝ) + 1) ^ ((j + p + 1) / 2) :=
      pow_le_pow_right₀ hn1 (Nat.div_le_div_right (by omega))
    have hdiv_le : Cj j * (1 + x) ^ (j + p) / ((n : ℝ) + 1) ^ ((j + p + 1) / 2) ≤
        Cj j * (1 + x) ^ (j + p) / ((n : ℝ) + 1) ^ ((p + 1) / 2) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (le_of_lt (hCj_pos j)) (pow_nonneg (by linarith) _))
        (by positivity) hpow_le
    calc
      (Nat.choose γ j : ℝ) * x ^ (γ - j) * |centralMoment1D a n (j + p) x|
        ≤ (Nat.choose γ j : ℝ) * x ^ (γ - j) *
            (Cj j * (1 + x) ^ (j + p) / ((n : ℝ) + 1) ^ ((p + 1) / 2)) :=
          mul_le_mul_of_nonneg_left ((hCj j n).trans hdiv_le)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))
      _ = (Nat.choose γ j : ℝ) * x ^ (γ - j) * (Cj j * (1 + x) ^ (j + p)) /
            ((n : ℝ) + 1) ^ ((p + 1) / 2) := by ring
  calc
    |centralMoment1D a n p x + ∑ j ∈ Finset.range (γ + 1),
        (Nat.choose γ j : ℝ) * x ^ (γ - j) * centralMoment1D a n (j + p) x|
      ≤ |centralMoment1D a n p x| +
          |∑ j ∈ Finset.range (γ + 1),
            (Nat.choose γ j : ℝ) * x ^ (γ - j) * centralMoment1D a n (j + p) x| :=
        abs_add_le _ _
    _ ≤ C₀ * (1 + x) ^ p / ((n : ℝ) + 1) ^ ((p + 1) / 2) +
          ∑ j ∈ Finset.range (γ + 1),
            |(Nat.choose γ j : ℝ) * x ^ (γ - j) * centralMoment1D a n (j + p) x| :=
        add_le_add (hC₀ n hx) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ C₀ * (1 + x) ^ p / ((n : ℝ) + 1) ^ ((p + 1) / 2) +
          ∑ j ∈ Finset.range (γ + 1),
            (Nat.choose γ j : ℝ) * x ^ (γ - j) * (Cj j * (1 + x) ^ (j + p)) /
              ((n : ℝ) + 1) ^ ((p + 1) / 2) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ = C / ((n : ℝ) + 1) ^ ((p + 1) / 2) := by
        simp only [C, add_div, Finset.sum_div]

/-! ### Polynomial Growth Predicate and 2D Operator Linearity / Monotonicity -/

/-- A function $g : \mathbb{R}^2 \to \mathbb{R}$ is polynomially bounded of weight $(\gamma_1,
\gamma_2)$ on $I = [0, \infty)^2$ if it is continuous on $I$ and satisfies
$|g(u, v)| \le M / \omega_{\gamma_1,\gamma_2}(u, v)$ on $I$ for some $M \ge 0$. -/
def IsPolyBounded (γ₁ γ₂ : ℕ) (g : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn g quadrantI ∧
    ∃ M ≥ 0, ∀ p ∈ quadrantI, |g p| ≤ M / weight2D γ₁ γ₂ p.1 p.2

lemma isPolyBounded_def (γ₁ γ₂ : ℕ) (g : ℝ × ℝ → ℝ) :
    IsPolyBounded γ₁ γ₂ g ↔
      ContinuousOn g quadrantI ∧
        ∃ M ≥ 0, ∀ p ∈ quadrantI, |g p| ≤ M / weight2D γ₁ γ₂ p.1 p.2 :=
  Iff.rfl

lemma IsPolyBounded.continuousOn {γ₁ γ₂ : ℕ} {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) :
    ContinuousOn g quadrantI :=
  hg.1

lemma IsPolyBounded.exists_bound {γ₁ γ₂ : ℕ} {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) :
    ∃ M ≥ 0, ∀ p ∈ quadrantI, |g p| ≤ M / weight2D γ₁ γ₂ p.1 p.2 :=
  hg.2

/-- Every function in the weighted space $C_{\gamma_1,\gamma_2}(I)$ is polynomially bounded of
weight $(\gamma_1, \gamma_2)$. -/
theorem IsWeightedContinuous.isPolyBounded {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedContinuous γ₁ γ₂ f) : IsPolyBounded γ₁ γ₂ f :=
  ⟨hf.continuousOn, weightedNorm γ₁ γ₂ f, weightedNorm_nonneg γ₁ γ₂ f,
    fun _ hp ↦
      abs_le_weightedNorm_div_weight2D hf.bounded (mem_quadrantI.mp hp).1 (mem_quadrantI.mp hp).2⟩

private lemma inv_weight1D_le_two_mul_of_le {γ γ' : ℕ} (h : γ ≤ γ') {u : ℝ} (hu : 0 ≤ u) :
    (weight1D γ u)⁻¹ ≤ 2 * (weight1D γ' u)⁻¹ := by
  simp only [inv_weight1D]
  have hpow : u ^ γ ≤ 1 + u ^ γ' := pow_le_one_add_pow hu h
  have hnn : 0 ≤ u ^ γ' := pow_nonneg hu γ'
  linarith

/-- Monotonicity of `IsPolyBounded` in the polynomial exponents $(\gamma_1, \gamma_2)$. -/
theorem isPolyBounded_mono {γ₁ γ₂ γ₁' γ₂' : ℕ} (h₁ : γ₁ ≤ γ₁') (h₂ : γ₂ ≤ γ₂')
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) : IsPolyBounded γ₁' γ₂' g := by
  rcases hg with ⟨hcont, M, hM, hbound⟩
  refine ⟨hcont, 4 * M, by positivity, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := mem_quadrantI.mp hp
  have h1 : (weight1D γ₁ p.1)⁻¹ ≤ 2 * (weight1D γ₁' p.1)⁻¹ := inv_weight1D_le_two_mul_of_le h₁ hp1
  have h2 : (weight1D γ₂ p.2)⁻¹ ≤ 2 * (weight1D γ₂' p.2)⁻¹ := inv_weight1D_le_two_mul_of_le h₂ hp2
  have hprod : (weight2D γ₁ γ₂ p.1 p.2)⁻¹ ≤ 4 * (weight2D γ₁' γ₂' p.1 p.2)⁻¹ := by
    rw [weight2D_def, weight2D_def, mul_inv, mul_inv]
    nlinarith [mul_le_mul h1 h2 (inv_nonneg.mpr (weight1D_nonneg γ₂ hp2))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (weight1D_nonneg γ₁' hp1)))]
  calc
    |g p| ≤ M / weight2D γ₁ γ₂ p.1 p.2 := hbound p hp
    _ = M * (weight2D γ₁ γ₂ p.1 p.2)⁻¹ := div_eq_mul_inv _ _
    _ ≤ M * (4 * (weight2D γ₁' γ₂' p.1 p.2)⁻¹) := mul_le_mul_of_nonneg_left hprod hM
    _ = 4 * M / weight2D γ₁' γ₂' p.1 p.2 := by rw [div_eq_mul_inv]; ring

theorem isPolyBounded_const (γ₁ γ₂ : ℕ) (c : ℝ) : IsPolyBounded γ₁ γ₂ (fun _ ↦ c) := by
  refine ⟨continuousOn_const, |c|, abs_nonneg c, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := mem_quadrantI.mp hp
  have h1 : (1 : ℝ) ≤ (weight2D γ₁ γ₂ p.1 p.2)⁻¹ := by
    rw [inv_weight2D]
    have h1' : (1 : ℝ) ≤ 1 + p.1 ^ γ₁ := by linarith [pow_nonneg hp1 γ₁]
    have h2' : (1 : ℝ) ≤ 1 + p.2 ^ γ₂ := by linarith [pow_nonneg hp2 γ₂]
    nlinarith
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_right (abs_nonneg c) h1

theorem isPolyBounded_add {γ₁ γ₂ : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : IsPolyBounded γ₁ γ₂ f) (hg : IsPolyBounded γ₁ γ₂ g) :
    IsPolyBounded γ₁ γ₂ (fun p ↦ f p + g p) := by
  rcases hf with ⟨hcf, M₁, hM₁, hbf⟩
  rcases hg with ⟨hcg, M₂, hM₂, hbg⟩
  refine ⟨hcf.add hcg, M₁ + M₂, by linarith, fun p hp ↦ ?_⟩
  calc
    |f p + g p| ≤ |f p| + |g p| := abs_add_le _ _
    _ ≤ M₁ / weight2D γ₁ γ₂ p.1 p.2 + M₂ / weight2D γ₁ γ₂ p.1 p.2 :=
      add_le_add (hbf p hp) (hbg p hp)
    _ = (M₁ + M₂) / weight2D γ₁ γ₂ p.1 p.2 := by ring

theorem isPolyBounded_smul {γ₁ γ₂ : ℕ} (c : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : IsPolyBounded γ₁ γ₂ g) : IsPolyBounded γ₁ γ₂ (fun p ↦ c * g p) := by
  rcases hg with ⟨hcg, M, hM, hbg⟩
  refine ⟨continuousOn_const.mul hcg, |c| * M, mul_nonneg (abs_nonneg c) hM, fun p hp ↦ ?_⟩
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbg p hp) (abs_nonneg c)

theorem isPolyBounded_sub {γ₁ γ₂ : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : IsPolyBounded γ₁ γ₂ f) (hg : IsPolyBounded γ₁ γ₂ g) :
    IsPolyBounded γ₁ γ₂ (fun p ↦ f p - g p) := by
  have heq : (fun p ↦ f p - g p) = fun p ↦ f p + (-1 : ℝ) * g p := by ext p; ring
  rw [heq]
  exact isPolyBounded_add hf (isPolyBounded_smul (-1) hg)

theorem isPolyBounded_abs {γ₁ γ₂ : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : IsPolyBounded γ₁ γ₂ g) : IsPolyBounded γ₁ γ₂ (fun p ↦ |g p|) := by
  rcases hg with ⟨hcg, M, hM, hbg⟩
  refine ⟨hcg.abs, M, hM, fun p hp ↦ ?_⟩
  rw [abs_abs]
  exact hbg p hp

theorem isPolyBounded_mul_split {γ₁ γ₂ : ℕ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ halfLine) (hf₂ : ContinuousOn f₂ halfLine)
    (hM₁ : ∃ M₁ ≥ 0, ∀ u ≥ 0, |f₁ u| ≤ M₁ / weight1D γ₁ u)
    (hM₂ : ∃ M₂ ≥ 0, ∀ v ≥ 0, |f₂ v| ≤ M₂ / weight1D γ₂ v) :
    IsPolyBounded γ₁ γ₂ (fun p ↦ f₁ p.1 * f₂ p.2) := by
  rcases hM₁ with ⟨M₁, hM₁_nn, hb₁⟩
  rcases hM₂ with ⟨M₂, hM₂_nn, hb₂⟩
  have hc₁ : ContinuousOn (fun p : ℝ × ℝ ↦ f₁ p.1) quadrantI :=
    hf₁.comp continuous_fst.continuousOn (fun _ hp ↦ mem_halfLine.mpr (mem_quadrantI.mp hp).1)
  have hc₂ : ContinuousOn (fun p : ℝ × ℝ ↦ f₂ p.2) quadrantI :=
    hf₂.comp continuous_snd.continuousOn (fun _ hp ↦ mem_halfLine.mpr (mem_quadrantI.mp hp).2)
  refine ⟨hc₁.mul hc₂, M₁ * M₂, mul_nonneg hM₁_nn hM₂_nn, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := mem_quadrantI.mp hp
  rw [abs_mul, weight2D_def, mul_div_mul_comm]
  exact mul_le_mul (hb₁ p.1 hp1) (hb₂ p.2 hp2) (abs_nonneg _)
    (div_nonneg hM₁_nn (weight1D_nonneg γ₁ hp1))

theorem isPolyBounded_testMonomial (i j : ℕ) : IsPolyBounded i j (testMonomial i j) := by
  have heq : testMonomial i j = fun p : ℝ × ℝ ↦ p.1 ^ i * p.2 ^ j := by
    ext p; exact testMonomial_def i j p
  rw [heq]
  refine isPolyBounded_mul_split (f₁ := fun u : ℝ ↦ u ^ i) (f₂ := fun v : ℝ ↦ v ^ j)
    (continuous_pow i).continuousOn (continuous_pow j).continuousOn
    ⟨1, zero_le_one, fun u hu ↦ ?_⟩ ⟨1, zero_le_one, fun v hv ↦ ?_⟩
  · rw [one_div, inv_weight1D, abs_of_nonneg (pow_nonneg hu i)]; linarith
  · rw [one_div, inv_weight1D, abs_of_nonneg (pow_nonneg hv j)]; linarith

private lemma abs_sub_pow_le_div_weight1D (r : ℕ) (x : ℝ) :
    ∃ M ≥ 0, ∀ u ≥ 0, |(u - x) ^ r| ≤ M / weight1D r u := by
  refine ⟨(2 * (1 + |x|)) ^ r, by positivity, fun u hu ↦ ?_⟩
  rw [abs_pow, div_eq_mul_inv, inv_weight1D]
  have h1 : |u - x| ≤ (1 + |x|) * (1 + u) := by
    have htri : |u - x| ≤ |u| + |x| := abs_sub u x
    rw [abs_of_nonneg hu] at htri
    nlinarith [abs_nonneg x]
  have h2 : (1 + u) ^ r ≤ 2 ^ r * (1 + u ^ r) := by
    by_cases hu1 : u ≤ 1
    · have : 1 + u ≤ 2 := by linarith
      calc (1 + u) ^ r ≤ 2 ^ r := pow_le_pow_left₀ (by linarith) this r
        _ ≤ 2 ^ r * (1 + u ^ r) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg hu r])
    · push Not at hu1
      have : 1 + u ≤ 2 * u := by linarith
      calc (1 + u) ^ r ≤ (2 * u) ^ r := pow_le_pow_left₀ (by linarith) this r
        _ = 2 ^ r * u ^ r := mul_pow 2 u r
        _ ≤ 2 ^ r * (1 + u ^ r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    |u - x| ^ r ≤ ((1 + |x|) * (1 + u)) ^ r := pow_le_pow_left₀ (abs_nonneg _) h1 r
    _ = (1 + |x|) ^ r * (1 + u) ^ r := mul_pow _ _ r
    _ ≤ (1 + |x|) ^ r * (2 ^ r * (1 + u ^ r)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * (1 + |x|)) ^ r * (1 + u ^ r) := by rw [mul_pow]; ring

theorem isPolyBounded_sub_pow_fst (r : ℕ) (x : ℝ) :
    IsPolyBounded r 0 (fun p : ℝ × ℝ ↦ (p.1 - x) ^ r) := by
  have heq : (fun p : ℝ × ℝ ↦ (p.1 - x) ^ r) = fun p ↦ (p.1 - x) ^ r * (1 : ℝ) := by ext; ring
  rw [heq]
  exact isPolyBounded_mul_split
    ((continuous_id.sub continuous_const).pow r).continuousOn continuousOn_const
    (abs_sub_pow_le_div_weight1D r x)
    ⟨1, zero_le_one, fun v _ ↦ by rw [one_div, inv_weight1D, pow_zero, abs_one]; norm_num⟩

theorem isPolyBounded_sub_pow_snd (r : ℕ) (y : ℝ) :
    IsPolyBounded 0 r (fun p : ℝ × ℝ ↦ (p.2 - y) ^ r) := by
  have heq : (fun p : ℝ × ℝ ↦ (p.2 - y) ^ r) = fun p ↦ (1 : ℝ) * (p.2 - y) ^ r := by ext; ring
  rw [heq]
  exact isPolyBounded_mul_split
    continuousOn_const ((continuous_id.sub continuous_const).pow r).continuousOn
    ⟨1, zero_le_one, fun u _ ↦ by rw [one_div, inv_weight1D, pow_zero, abs_one]; norm_num⟩
    (abs_sub_pow_le_div_weight1D r y)

theorem isPolyBounded_swap {γ₁ γ₂ : ℕ} {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) :
    IsPolyBounded γ₂ γ₁ (fun p ↦ g (p.2, p.1)) := by
  rcases hg with ⟨hcg, M, hM, hbg⟩
  refine ⟨hcg.comp continuous_swap.continuousOn
      (fun p hp ↦ mem_quadrantI.mpr ⟨(mem_quadrantI.mp hp).2, (mem_quadrantI.mp hp).1⟩),
    M, hM, fun p hp ↦ ?_⟩
  refine (hbg (p.2, p.1)
      (mem_quadrantI.mpr ⟨(mem_quadrantI.mp hp).2, (mem_quadrantI.mp hp).1⟩)).trans_eq ?_
  rw [weight2D_def, weight2D_def, mul_comm]

private lemma continuousOn_inner_integral {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g quadrantI)
    (n₁ n₂ k₁ k₂ : ℕ) :
    ContinuousOn
      (fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), g (u, v))
      (Set.uIcc ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1))) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ g (max p.1 0, max p.2 0)
  have hψ : Continuous ψ :=
    hg.comp_continuous
      ((continuous_fst.max continuous_const).prodMk (continuous_snd.max continuous_const))
      (fun p ↦ mem_quadrantI.mpr ⟨le_max_right p.1 0, le_max_right p.2 0⟩)
  let F : ℝ → ℝ → ℝ := fun v u ↦ ψ (u, v)
  have hF : Continuous F.uncurry := hψ.comp (continuous_snd.prodMk continuous_fst)
  have hcont_param : Continuous
      (fun v ↦ ∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), ψ (u, v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  apply hcont_param.continuousOn.congr
  intro v hv
  rw [Set.uIcc_of_le (cellLeft_le_cellRight n₂ k₂)] at hv
  have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (cellLeft_le_cellRight n₁ k₁)] at hu
  have hu0 : 0 ≤ u := (cellLeft_nonneg n₁ k₁).trans hu.1
  dsimp [ψ]
  rw [max_eq_left hu0, max_eq_left hv0]

private lemma intervalIntegrable_slice {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g quadrantI)
    (n₁ k₁ : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    IntervalIntegrable (fun u ↦ g (u, v)) volume
      ((k₁ : ℝ) / ((n₁ : ℝ) + 1)) (((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1)) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (cellLeft_le_cellRight n₁ k₁)]
  refine hg.comp (continuous_id.prodMk continuous_const).continuousOn ?_
  intro u hu
  exact mem_quadrantI.mpr ⟨(cellLeft_nonneg n₁ k₁).trans hu.1, hv⟩

private lemma kantorovichCellAvg2D_add_of_continuousOn {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (hg : ContinuousOn g quadrantI) (n₁ n₂ k₁ k₂ : ℕ) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p) =
      kantorovichCellAvg2D n₁ n₂ k₁ k₂ f + kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, ← mul_add]
  congr 1
  have hinner : ∀ v ∈ Set.uIcc ((k₂ : ℝ) / ((n₂ : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1)),
      (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), (f (u, v) + g (u, v))) =
      (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), f (u, v)) +
      (∫ u in (k₁ : ℝ) / ((n₁ : ℝ) + 1)..((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1), g (u, v)) := by
    intro v hv
    rw [Set.uIcc_of_le (cellLeft_le_cellRight n₂ k₂)] at hv
    have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
    exact intervalIntegral.integral_add (intervalIntegrable_slice hf n₁ k₁ hv0)
      (intervalIntegrable_slice hg n₁ k₁ hv0)
  rw [intervalIntegral.integral_congr hinner]
  exact intervalIntegral.integral_add
    (continuousOn_inner_integral hf n₁ n₂ k₁ k₂).intervalIntegrable
    (continuousOn_inner_integral hg n₁ n₂ k₁ k₂).intervalIntegrable

private lemma kantorovichCellAvg2D_mono_of_continuousOn {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f quadrantI) (hg : ContinuousOn g quadrantI)
    (hfg : ∀ p ∈ quadrantI, f p ≤ g p) (n₁ n₂ k₁ k₂ : ℕ) :
    kantorovichCellAvg2D n₁ n₂ k₁ k₂ f ≤ kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₂ k₂)
    (continuousOn_inner_integral hf n₁ n₂ k₁ k₂).intervalIntegrable
    (continuousOn_inner_integral hg n₁ n₂ k₁ k₂).intervalIntegrable fun v hv ↦ ?_
  have hv0 : 0 ≤ v := (cellLeft_nonneg n₂ k₂).trans hv.1
  refine intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₁ k₁)
    (intervalIntegrable_slice hf n₁ k₁ hv0) (intervalIntegrable_slice hg n₁ k₁ hv0) fun u hu ↦ ?_
  exact hfg (u, v) (mem_quadrantI.mpr ⟨(cellLeft_nonneg n₁ k₁).trans hu.1, hv0⟩)

private lemma abs_kantorovichCellAvg2D_le_of_continuousOn {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g quadrantI) (n₁ n₂ k₁ k₂ : ℕ) :
    |kantorovichCellAvg2D n₁ n₂ k₁ k₂ g| ≤ kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |g p|) := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.abs_integral_le_integral_abs (cellLeft_le_cellRight n₂ k₂)).trans ?_
  refine intervalIntegral.integral_mono_on (cellLeft_le_cellRight n₂ k₂)
    (continuousOn_inner_integral hg n₁ n₂ k₁ k₂).abs.intervalIntegrable
    (continuousOn_inner_integral hg.abs n₁ n₂ k₁ k₂).intervalIntegrable fun v hv ↦ ?_
  exact intervalIntegral.abs_integral_le_integral_abs (cellLeft_le_cellRight n₁ k₁)

private lemma abs_kantorovichCellAvg2D_le_of_bound {γ₁ γ₂ : ℕ} {g : ℝ × ℝ → ℝ}
    (hcg : ContinuousOn g quadrantI) {M : ℝ} (_hM : 0 ≤ M)
    (hbg : ∀ p ∈ quadrantI, |g p| ≤ M / weight2D γ₁ γ₂ p.1 p.2) (n₁ n₂ k₁ k₂ : ℕ) :
    |kantorovichCellAvg2D n₁ n₂ k₁ k₂ g| ≤
      M * kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹) *
        kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹) := by
  have hcont_rhs : ContinuousOn (fun p : ℝ × ℝ ↦ M * ((weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹))
      quadrantI := by
    simp_rw [inv_weight1D]
    exact continuousOn_const.mul
      ((continuousOn_const.add (continuous_fst.pow γ₁).continuousOn).mul
        (continuousOn_const.add (continuous_snd.pow γ₂).continuousOn))
  calc
    |kantorovichCellAvg2D n₁ n₂ k₁ k₂ g|
      ≤ kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ |g p|) :=
        abs_kantorovichCellAvg2D_le_of_continuousOn hcg n₁ n₂ k₁ k₂
    _ ≤ kantorovichCellAvg2D n₁ n₂ k₁ k₂
          (fun p ↦ M * ((weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹)) := by
        refine kantorovichCellAvg2D_mono_of_continuousOn hcg.abs hcont_rhs (fun p hp ↦ ?_) _ _ _ _
        refine (hbg p hp).trans_eq ?_
        rw [weight2D_def, div_eq_mul_inv, mul_inv]
    _ = M * kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹) *
          kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹) := by
        have hsmul : kantorovichCellAvg2D n₁ n₂ k₁ k₂
            (fun p ↦ M * ((weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹)) =
            M * kantorovichCellAvg2D n₁ n₂ k₁ k₂
              (fun p ↦ (weight1D γ₁ p.1)⁻¹ * (weight1D γ₂ p.2)⁻¹) := by
          rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def]
          simp_rw [intervalIntegral.integral_const_mul]
          ring
        rw [hsmul,
          kantorovichCellAvg2D_mul_split n₁ n₂ k₁ k₂
            (fun u ↦ (weight1D γ₁ u)⁻¹) (fun v ↦ (weight1D γ₂ v)⁻¹),
          mul_assoc]

/-- Inner series summability of $K_{n_1,n_2}^a(g; x, y)$ for polynomially bounded $g$. -/
theorem summable_baskakovKantorovich2D_inner {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ k₁ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable (fun k₂ : ℕ ↦
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g) := by
  rcases hg with ⟨hcg, M, hM, hbg⟩
  refine Summable.of_norm ?_
  have hs2 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy
  have hdom : Summable (fun k₂ : ℕ ↦
      (M * (baskakovWeight1D a n₁ k₁ x *
        kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹))) *
        (baskakovWeight1D a n₂ k₂ y *
          kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹))) :=
    hs2.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k₂ ↦ ?_) hdom
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)]
  have hcell := abs_kantorovichCellAvg2D_le_of_bound hcg hM hbg n₁ n₂ k₁ k₂
  refine (mul_le_mul_of_nonneg_left hcell
    (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)).trans_eq ?_
  rw [baskakovWeight2D_def]; ring

/-- Outer series summability of $K_{n_1,n_2}^a(g; x, y)$ for polynomially bounded $g$. -/
theorem summable_baskakovKantorovich2D_outer {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ,
      baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g) := by
  rcases hg with ⟨hcg, M, hM, hbg⟩
  refine Summable.of_norm ?_
  have hs1 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₁ γ₁ hx
  have hs2 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy
  have hdom : Summable (fun k₁ : ℕ ↦
      (M * baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y) *
        (baskakovWeight1D a n₁ k₁ x *
          kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹))) :=
    hs1.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k₁ ↦ ?_) hdom
  rw [Real.norm_eq_abs]
  have hterm : ∀ k₂ : ℕ,
      ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖ ≤
        (M * (baskakovWeight1D a n₁ k₁ x *
          kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹))) *
          (baskakovWeight1D a n₂ k₂ y *
            kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹)) := fun k₂ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)]
    refine (mul_le_mul_of_nonneg_left
      (abs_kantorovichCellAvg2D_le_of_bound hcg hM hbg n₁ n₂ k₁ k₂)
      (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)).trans_eq ?_
    rw [baskakovWeight2D_def]; ring
  have hnorm_sum : Summable (fun k₂ : ℕ ↦
      ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs2.mul_left _)
  calc
    |∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g|
      = ‖∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' k₂ : ℕ, ‖baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k₂ : ℕ,
          (M * (baskakovWeight1D a n₁ k₁ x *
            kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹))) *
            (baskakovWeight1D a n₂ k₂ y *
              kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹)) :=
        hnorm_sum.tsum_le_tsum hterm (hs2.mul_left _)
    _ = (M * baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y) *
          (baskakovWeight1D a n₁ k₁ x *
            kantorovichCellAvg1D n₁ k₁ (fun u ↦ (weight1D γ₁ u)⁻¹)) := by
        rw [tsum_mul_left, ← baskakovKantorovich1D_def]; ring

/-- Additivity of $K_{n_1,n_2}^a$ on polynomially bounded functions. -/
theorem baskakovKantorovich2D_add_of_isPolyBounded {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : IsPolyBounded γ₁ γ₂ f) (hg : IsPolyBounded γ₁ γ₂ g)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p + g p) x y =
      baskakovKantorovich2D a n₁ n₂ f x y + baskakovKantorovich2D a n₁ n₂ g x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  have hinner : ∀ k₁ : ℕ,
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y *
        kantorovichCellAvg2D n₁ n₂ k₁ k₂ (fun p ↦ f p + g p)) =
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ f) +
      (∑' k₂ : ℕ, baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g) :=
    fun k₁ ↦ by
      simp_rw [kantorovichCellAvg2D_add_of_continuousOn hf.1 hg.1, mul_add]
      exact (summable_baskakovKantorovich2D_inner ha hf n₁ n₂ k₁ hx hy).tsum_add
        (summable_baskakovKantorovich2D_inner ha hg n₁ n₂ k₁ hx hy)
  simp_rw [hinner]
  exact (summable_baskakovKantorovich2D_outer ha hf n₁ n₂ hx hy).tsum_add
    (summable_baskakovKantorovich2D_outer ha hg n₁ n₂ hx hy)

/-- Subtractivity of $K_{n_1,n_2}^a$ on polynomially bounded functions. -/
theorem baskakovKantorovich2D_sub_of_isPolyBounded {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : IsPolyBounded γ₁ γ₂ f) (hg : IsPolyBounded γ₁ γ₂ g)
    (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ (fun p ↦ f p - g p) x y =
      baskakovKantorovich2D a n₁ n₂ f x y - baskakovKantorovich2D a n₁ n₂ g x y := by
  have heq : (fun p ↦ f p - g p) = fun p ↦ f p + (-1 : ℝ) * g p := by ext p; ring
  rw [heq, baskakovKantorovich2D_add_of_isPolyBounded ha hf (isPolyBounded_smul (-1) hg)
      n₁ n₂ hx hy, baskakovKantorovich2D_smul]
  ring

/-- Monotonicity of $K_{n_1,n_2}^a$ on polynomially bounded functions. -/
theorem baskakovKantorovich2D_mono_of_isPolyBounded {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : IsPolyBounded γ₁ γ₂ f) (hg : IsPolyBounded γ₁ γ₂ g)
    (hfg : ∀ p ∈ quadrantI, f p ≤ g p) (n₁ n₂ : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₁ n₂ f x y ≤ baskakovKantorovich2D a n₁ n₂ g x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  refine (summable_baskakovKantorovich2D_outer ha hf n₁ n₂ hx hy).tsum_le_tsum (fun k₁ ↦ ?_)
    (summable_baskakovKantorovich2D_outer ha hg n₁ n₂ hx hy)
  refine (summable_baskakovKantorovich2D_inner ha hf n₁ n₂ k₁ hx hy).tsum_le_tsum (fun k₂ ↦ ?_)
    (summable_baskakovKantorovich2D_inner ha hg n₁ n₂ k₁ hx hy)
  exact mul_le_mul_of_nonneg_left
    (kantorovichCellAvg2D_mono_of_continuousOn hf.1 hg.1 hfg n₁ n₂ k₁ k₂)
    (baskakovWeight2D_nonneg ha n₁ n₂ k₁ k₂ hx hy)

/-- Triangle inequality for $K_{n_1,n_2}^a$ on polynomially bounded functions:
$|K_{n_1,n_2}^a(g; x, y)| \le K_{n_1,n_2}^a(|g|; x, y)$. -/
theorem abs_baskakovKantorovich2D_le_of_isPolyBounded {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |baskakovKantorovich2D a n₁ n₂ g x y| ≤
      baskakovKantorovich2D a n₁ n₂ (fun p ↦ |g p|) x y := by
  have habs := isPolyBounded_abs hg
  rw [abs_le]
  constructor
  · have hneg : -baskakovKantorovich2D a n₁ n₂ (fun p ↦ |g p|) x y =
        baskakovKantorovich2D a n₁ n₂ (fun p ↦ (-1 : ℝ) * |g p|) x y := by
      rw [baskakovKantorovich2D_smul]; ring
    rw [hneg]
    exact baskakovKantorovich2D_mono_of_isPolyBounded ha (isPolyBounded_smul (-1) habs) hg
      (fun p _ ↦ by linarith [neg_abs_le (g p)]) n₁ n₂ hx hy
  · exact baskakovKantorovich2D_mono_of_isPolyBounded ha hg habs
      (fun p _ ↦ le_abs_self (g p)) n₁ n₂ hx hy

/-! ### Voronovskaja Asymptotic Theorem and Disproof of Printed Formula -/

private lemma tendsto_nat_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
      fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
    ext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h0

private lemma tendsto_mul_centralMoment1D_one (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x x)
      atTop (𝓝 (-x + a * x / (1 + x) + 1 / 2)) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x x) =
      fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * (-x + a * x / (1 + x) + 1 / 2) := by
    ext n
    rw [baskakovKantorovich2D_sub_fst a n n hx hx]
    ring
  rw [heq]
  simpa using tendsto_nat_div_add_one.mul_const (-x + a * x / (1 + x) + 1 / 2)

private lemma tendsto_mul_sq_sub_1D (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2) * baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x)
      atTop (𝓝 ((x / 2) * (x + 1))) := by
  let c : ℝ := -2 * x + a ^ 2 * x ^ 2 / (1 + x) ^ 2 + 2 * a * x * ((1 - x) / (1 + x)) + 1 / 3
  have heq : (fun n : ℕ ↦ (n : ℝ) * (1 / 2) * baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x) =
      fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ((x / 2) * (x + 1)) +
        (((n : ℝ) / ((n : ℝ) + 1)) * (c / 2)) * (1 / ((n : ℝ) + 1)) := by
    ext n
    have hsq : baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x =
        (((n : ℝ) + 1) * x ^ 2 + ((n : ℝ) - 1) * x + a ^ 2 * x ^ 2 / (1 + x) ^ 2 +
          2 * a * x * ((1 - x) / (1 + x)) + 1 / 3) / ((n : ℝ) + 1) ^ 2 := by
      have h2 := baskakovKantorovich2D_sq_sub_fst a n n hx hx
      rwa [baskakovKantorovich2D_fst a n n (fun t ↦ (t - x) ^ 2) x hx] at h2
    rw [hsq]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [c]
    field_simp
    ring
  rw [heq]
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ((x / 2) * (x + 1))) atTop
      (𝓝 ((x / 2) * (x + 1))) := by
    simpa using tendsto_nat_div_add_one.mul_const ((x / 2) * (x + 1))
  have h2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) / ((n : ℝ) + 1)) * (c / 2)) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_nat_div_add_one.mul_const (c / 2)).mul hinv
  simpa using h1.add h2

private lemma isPolyBounded_taylorRemainder2 {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : IsWeightedC2 γ₁ γ₂ f) (x y : ℝ) :
    IsPolyBounded (max γ₁ 2) (max γ₂ 2) (taylorRemainder2 f x y) := by
  have hf_pb : IsPolyBounded (max γ₁ 2) (max γ₂ 2) f :=
    isPolyBounded_mono (le_max_left _ _) (le_max_left _ _) hf.toIsWeightedContinuous.isPolyBounded
  have h0 : IsPolyBounded (max γ₁ 2) (max γ₂ 2) (fun _ ↦ f (x, y)) :=
    isPolyBounded_const _ _ _
  have h1x : IsPolyBounded (max γ₁ 2) (max γ₂ 2) (fun p ↦ partialDerivX f (x, y) * (p.1 - x)) := by
    have h := isPolyBounded_sub_pow_fst 1 x
    simp only [pow_one] at h
    exact isPolyBounded_smul _ (isPolyBounded_mono (le_trans (by omega) (le_max_right _ _))
      (Nat.zero_le _) h)
  have h1y : IsPolyBounded (max γ₁ 2) (max γ₂ 2) (fun p ↦ partialDerivY f (x, y) * (p.2 - y)) := by
    have h := isPolyBounded_sub_pow_snd 1 y
    simp only [pow_one] at h
    exact isPolyBounded_smul _ (isPolyBounded_mono (Nat.zero_le _)
      (le_trans (by omega) (le_max_right _ _)) h)
  have h2xx : IsPolyBounded (max γ₁ 2) (max γ₂ 2)
      (fun p ↦ partialDerivXX f (x, y) * (p.1 - x) ^ 2) :=
    isPolyBounded_smul _ (isPolyBounded_mono (le_max_right _ _) (Nat.zero_le _)
      (isPolyBounded_sub_pow_fst 2 x))
  have h2xy : IsPolyBounded (max γ₁ 2) (max γ₂ 2)
      (fun p ↦ 2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y)) := by
    have hmul : IsPolyBounded 1 1 (fun p : ℝ × ℝ ↦ (p.1 - x) * (p.2 - y)) := by
      have h1 := abs_sub_pow_le_div_weight1D 1 x
      have h2 := abs_sub_pow_le_div_weight1D 1 y
      simp only [pow_one] at h1 h2
      exact isPolyBounded_mul_split
        (continuous_id.sub continuous_const).continuousOn
        (continuous_id.sub continuous_const).continuousOn h1 h2
    have hmul' := isPolyBounded_mono (le_trans (by omega) (le_max_right γ₁ 2))
      (le_trans (by omega) (le_max_right γ₂ 2)) hmul
    have heq : (fun p : ℝ × ℝ ↦ 2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y)) =
        fun p ↦ (2 * partialDerivXY f (x, y)) * ((p.1 - x) * (p.2 - y)) := by ext p; ring
    rw [heq]
    exact isPolyBounded_smul _ hmul'
  have h2yy : IsPolyBounded (max γ₁ 2) (max γ₂ 2)
      (fun p ↦ partialDerivYY f (x, y) * (p.2 - y) ^ 2) :=
    isPolyBounded_smul _ (isPolyBounded_mono (Nat.zero_le _) (le_max_right _ _)
      (isPolyBounded_sub_pow_snd 2 y))
  have heq : taylorRemainder2 f x y = fun p ↦
      f p - (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y) +
        (1 / 2) * (partialDerivXX f (x, y) * (p.1 - x) ^ 2 +
          2 * partialDerivXY f (x, y) * (p.1 - x) * (p.2 - y) +
          partialDerivYY f (x, y) * (p.2 - y) ^ 2)) := by
    ext p; exact taylorRemainder2_def f x y p
  rw [heq]
  exact isPolyBounded_sub hf_pb
    (isPolyBounded_add (isPolyBounded_add (isPolyBounded_add h0 h1x) h1y)
      (isPolyBounded_smul (1 / 2) (isPolyBounded_add (isPolyBounded_add h2xx h2xy) h2yy)))

private lemma isPolyBounded_fourth_div_weight1D_fst (γ₁ γ₂ : ℕ) (x : ℝ) :
    IsPolyBounded (γ₁ + 4) γ₂ (fun p : ℝ × ℝ ↦ ((p.1 - x) ^ 4 / weight1D γ₁ p.1) *
      (weight1D γ₂ p.2)⁻¹) := by
  obtain ⟨M, hM, hb⟩ := abs_sub_pow_le_div_weight1D 4 x
  have hc1 : ContinuousOn (fun u : ℝ ↦ (u - x) ^ 4 / weight1D γ₁ u) halfLine := by
    simp_rw [div_eq_mul_inv, inv_weight1D]
    exact (((continuous_id.sub continuous_const).pow 4).mul
      (continuous_const.add (continuous_pow γ₁))).continuousOn
  have hc2 : ContinuousOn (fun v : ℝ ↦ (weight1D γ₂ v)⁻¹) halfLine := by
    simp_rw [inv_weight1D]
    exact (continuous_const.add (continuous_pow γ₂)).continuousOn
  refine isPolyBounded_mul_split hc1 hc2 ⟨4 * M, by positivity, fun u hu ↦ ?_⟩
    ⟨1, zero_le_one, fun v hv ↦ ?_⟩
  · rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (weight1D_nonneg γ₁ hu))]
    have h4 := hb u hu
    rw [div_eq_mul_inv] at h4
    have hprod : (weight1D 4 u)⁻¹ * (weight1D γ₁ u)⁻¹ ≤ 4 * (weight1D (γ₁ + 4) u)⁻¹ := by
      simp only [inv_weight1D]
      have h4_le : u ^ 4 ≤ 1 + u ^ (γ₁ + 4) := pow_le_one_add_pow hu (by omega)
      have hγ_le : u ^ γ₁ ≤ 1 + u ^ (γ₁ + 4) := pow_le_one_add_pow hu (by omega)
      have hpow : u ^ 4 * u ^ γ₁ = u ^ (γ₁ + 4) := by rw [← pow_add, add_comm]
      nlinarith [pow_nonneg hu (γ₁ + 4)]
    calc
      |(u - x) ^ 4| * (weight1D γ₁ u)⁻¹
        ≤ (M * (weight1D 4 u)⁻¹) * (weight1D γ₁ u)⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (weight1D_nonneg γ₁ hu))
      _ = M * ((weight1D 4 u)⁻¹ * (weight1D γ₁ u)⁻¹) := by ring
      _ ≤ M * (4 * (weight1D (γ₁ + 4) u)⁻¹) := mul_le_mul_of_nonneg_left hprod hM
      _ = 4 * M / weight1D (γ₁ + 4) u := by rw [div_eq_mul_inv]; ring
  · rw [one_div, abs_of_nonneg (inv_nonneg.mpr (weight1D_nonneg γ₂ hv))]

private lemma isPolyBounded_fourth_div_weight1D_snd (γ₁ γ₂ : ℕ) (y : ℝ) :
    IsPolyBounded γ₁ (γ₂ + 4) (fun p : ℝ × ℝ ↦ (weight1D γ₁ p.1)⁻¹ *
      ((p.2 - y) ^ 4 / weight1D γ₂ p.2)) := by
  have h := isPolyBounded_swap (isPolyBounded_fourth_div_weight1D_fst γ₂ γ₁ y)
  have heq : (fun p : ℝ × ℝ ↦ (weight1D γ₁ p.1)⁻¹ * ((p.2 - y) ^ 4 / weight1D γ₂ p.2)) =
      fun p ↦ ((p.2 - y) ^ 4 / weight1D γ₂ p.2) * (weight1D γ₁ p.1)⁻¹ := by ext p; ring
  rw [heq]
  exact h

private lemma tendsto_mul_baskakovKantorovich2D_taylorRemainder2 {a : ℝ} (ha : 0 ≤ a)
    {γ₁ γ₂ : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsWeightedC2 γ₁ γ₂ f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * baskakovKantorovich2D a n n (taylorRemainder2 f x y) x y)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := x * (1 + x) + y * (1 + y) + 2 * (1 + a) ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  let ε' : ℝ := ε / (2 * B)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨C, hC_pos, hR⟩ := abs_taylorRemainder2_le hf (mem_quadrantI.mpr ⟨hx, hy⟩) hε'
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha γ₁ 4 hx
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := baskakovKantorovich1D_sub_pow_div_weight1D_abs_le ha γ₂ 4 hy
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := weight1D_mul_baskakovKantorovich1D_inv_weight1D_le ha γ₁
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := weight1D_mul_baskakovKantorovich1D_inv_weight1D_le ha γ₂
  let D : ℝ := C * (C₁ * (M₂ / weight1D γ₂ y) + (M₁ / weight1D γ₁ x) * C₂)
  have hD_pos : 0 < D := by
    have hw1 : 0 < weight1D γ₁ x := weight1D_pos γ₁ hx
    have hw2 : 0 < weight1D γ₂ y := weight1D_pos γ₂ hy
    positivity
  let N : ℕ := Nat.ceil (2 * D / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  let Γ₁ : ℕ := γ₁ + 4
  let Γ₂ : ℕ := γ₂ + 4
  have hpb_R : IsPolyBounded Γ₁ Γ₂ (taylorRemainder2 f x y) :=
    isPolyBounded_mono (by omega) (by omega) (isPolyBounded_taylorRemainder2 hf x y)
  have hpb_x2 : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ (p.1 - x) ^ 2) :=
    isPolyBounded_mono (by omega) (Nat.zero_le _) (isPolyBounded_sub_pow_fst 2 x)
  have hpb_y2 : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ (p.2 - y) ^ 2) :=
    isPolyBounded_mono (Nat.zero_le _) (by omega) (isPolyBounded_sub_pow_snd 2 y)
  have hpb_q1 : IsPolyBounded Γ₁ Γ₂
      (fun p : ℝ × ℝ ↦ ((p.1 - x) ^ 4 / weight1D γ₁ p.1) * (weight1D γ₂ p.2)⁻¹) :=
    isPolyBounded_mono le_rfl (by omega) (isPolyBounded_fourth_div_weight1D_fst γ₁ γ₂ x)
  have hpb_q2 : IsPolyBounded Γ₁ Γ₂
      (fun p : ℝ × ℝ ↦ (weight1D γ₁ p.1)⁻¹ * ((p.2 - y) ^ 4 / weight1D γ₂ p.2)) :=
    isPolyBounded_mono (by omega) le_rfl (isPolyBounded_fourth_div_weight1D_snd γ₁ γ₂ y)
  have hpb_rhs : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦
      ε' * ((p.1 - x) ^ 2 + (p.2 - y) ^ 2) +
        C * (((p.1 - x) ^ 4 / weight1D γ₁ p.1) * (weight1D γ₂ p.2)⁻¹ +
          (weight1D γ₁ p.1)⁻¹ * ((p.2 - y) ^ 4 / weight1D γ₂ p.2))) :=
    isPolyBounded_add (isPolyBounded_smul ε' (isPolyBounded_add hpb_x2 hpb_y2))
      (isPolyBounded_smul C (isPolyBounded_add hpb_q1 hpb_q2))
  have hpt : ∀ p ∈ quadrantI,
      |taylorRemainder2 f x y p| ≤
        ε' * ((p.1 - x) ^ 2 + (p.2 - y) ^ 2) +
          C * (((p.1 - x) ^ 4 / weight1D γ₁ p.1) * (weight1D γ₂ p.2)⁻¹ +
            (weight1D γ₁ p.1)⁻¹ * ((p.2 - y) ^ 4 / weight1D γ₂ p.2)) := fun p hp ↦ by
    refine (hR hp).trans_eq ?_
    rw [weight2D_def, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hK_le : |baskakovKantorovich2D a n n (taylorRemainder2 f x y) x y| ≤
      ε' * (baskakovKantorovich2D a n n (fun p ↦ (p.1 - x) ^ 2) x y +
        baskakovKantorovich2D a n n (fun p ↦ (p.2 - y) ^ 2) x y) +
      C * (baskakovKantorovich1D a n (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) x *
          baskakovKantorovich1D a n (fun v ↦ (weight1D γ₂ v)⁻¹) y +
        baskakovKantorovich1D a n (fun u ↦ (weight1D γ₁ u)⁻¹) x *
          baskakovKantorovich1D a n (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) y) := by
    calc
      |baskakovKantorovich2D a n n (taylorRemainder2 f x y) x y|
        ≤ baskakovKantorovich2D a n n (fun p ↦ |taylorRemainder2 f x y p|) x y :=
          abs_baskakovKantorovich2D_le_of_isPolyBounded ha hpb_R n n hx hy
      _ ≤ baskakovKantorovich2D a n n (fun p ↦
            ε' * ((p.1 - x) ^ 2 + (p.2 - y) ^ 2) +
              C * (((p.1 - x) ^ 4 / weight1D γ₁ p.1) * (weight1D γ₂ p.2)⁻¹ +
                (weight1D γ₁ p.1)⁻¹ * ((p.2 - y) ^ 4 / weight1D γ₂ p.2))) x y :=
          baskakovKantorovich2D_mono_of_isPolyBounded ha (isPolyBounded_abs hpb_R) hpb_rhs
            hpt n n hx hy
      _ = _ := by
          rw [baskakovKantorovich2D_add_of_isPolyBounded ha
              (isPolyBounded_smul ε' (isPolyBounded_add hpb_x2 hpb_y2))
              (isPolyBounded_smul C (isPolyBounded_add hpb_q1 hpb_q2)) n n hx hy,
            baskakovKantorovich2D_smul, baskakovKantorovich2D_smul,
            baskakovKantorovich2D_add_of_isPolyBounded ha hpb_x2 hpb_y2 n n hx hy,
            baskakovKantorovich2D_add_of_isPolyBounded ha hpb_q1 hpb_q2 n n hx hy,
            baskakovKantorovich2D_mul_split a n n
              (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) (fun v ↦ (weight1D γ₂ v)⁻¹) x y,
            baskakovKantorovich2D_mul_split a n n
              (fun u ↦ (weight1D γ₁ u)⁻¹) (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) x y]
  have hsq_x : baskakovKantorovich2D a n n (fun p ↦ (p.1 - x) ^ 2) x y ≤
      (x * (1 + x) + (1 + a) ^ 2) / ((n : ℝ) + 1) := by
    refine (baskakovKantorovich2D_sq_sub_fst_le ha n n hx hy).trans ?_
    rw [deltaSqBaskakov_eq n hx]
    have hdiv : (1 + a) ^ 2 / ((n : ℝ) + 1) ≤ (1 + a) ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsq_y : baskakovKantorovich2D a n n (fun p ↦ (p.2 - y) ^ 2) x y ≤
      (y * (1 + y) + (1 + a) ^ 2) / ((n : ℝ) + 1) := by
    refine (baskakovKantorovich2D_sq_sub_snd_le ha n n hx hy).trans ?_
    rw [deltaSqBaskakov_eq n hy]
    have hdiv : (1 + a) ^ 2 / ((n : ℝ) + 1) ≤ (1 + a) ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hfirst : (n : ℝ) * (ε' * (baskakovKantorovich2D a n n (fun p ↦ (p.1 - x) ^ 2) x y +
      baskakovKantorovich2D a n n (fun p ↦ (p.2 - y) ^ 2) x y)) ≤ ε / 2 := by
    have hsum : baskakovKantorovich2D a n n (fun p ↦ (p.1 - x) ^ 2) x y +
        baskakovKantorovich2D a n n (fun p ↦ (p.2 - y) ^ 2) x y ≤ B / ((n : ℝ) + 1) := by
      have hadd := add_le_add hsq_x hsq_y
      rw [← add_div] at hadd
      refine hadd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      dsimp [B]; linarith
    have hn_le : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    calc
      (n : ℝ) * (ε' * (baskakovKantorovich2D a n n (fun p ↦ (p.1 - x) ^ 2) x y +
          baskakovKantorovich2D a n n (fun p ↦ (p.2 - y) ^ 2) x y))
        ≤ (n : ℝ) * (ε' * (B / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (le_of_lt hε'))
            (Nat.cast_nonneg n)
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * (ε' * B) := by ring
      _ ≤ 1 * (ε' * B) :=
          mul_le_mul_of_nonneg_right hn_le (mul_nonneg (le_of_lt hε') (le_of_lt hB_pos))
      _ = ε / 2 := by dsimp [ε']; field_simp
  have h4x_nn : 0 ≤ baskakovKantorovich1D a n (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) x :=
    baskakovKantorovich1D_nonneg ha n hx fun u hu ↦
      div_nonneg (by positivity) (weight1D_nonneg γ₁ hu)
  have h4y_nn : 0 ≤ baskakovKantorovich1D a n (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) y :=
    baskakovKantorovich1D_nonneg ha n hy fun v hv ↦
      div_nonneg (by positivity) (weight1D_nonneg γ₂ hv)
  have hw1_nn : 0 ≤ baskakovKantorovich1D a n (fun u ↦ (weight1D γ₁ u)⁻¹) x :=
    baskakovKantorovich1D_nonneg ha n hx fun u hu ↦ inv_nonneg.mpr (weight1D_nonneg γ₁ hu)
  have hw2_nn : 0 ≤ baskakovKantorovich1D a n (fun v ↦ (weight1D γ₂ v)⁻¹) y :=
    baskakovKantorovich1D_nonneg ha n hy fun v hv ↦ inv_nonneg.mpr (weight1D_nonneg γ₂ hv)
  have h4x : baskakovKantorovich1D a n (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) x ≤
      C₁ / ((n : ℝ) + 1) ^ 2 := by
    simpa [abs_of_nonneg h4x_nn] using hC₁ n
  have h4y : baskakovKantorovich1D a n (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) y ≤
      C₂ / ((n : ℝ) + 1) ^ 2 := by
    simpa [abs_of_nonneg h4y_nn] using hC₂ n
  have hw1_le : baskakovKantorovich1D a n (fun u ↦ (weight1D γ₁ u)⁻¹) x ≤ M₁ / weight1D γ₁ x := by
    rw [le_div_iff₀ (weight1D_pos γ₁ hx), mul_comm]
    exact hM₁ n hx
  have hw2_le : baskakovKantorovich1D a n (fun v ↦ (weight1D γ₂ v)⁻¹) y ≤ M₂ / weight1D γ₂ y := by
    rw [le_div_iff₀ (weight1D_pos γ₂ hy), mul_comm]
    exact hM₂ n hy
  have hsecond : (n : ℝ) * (C *
      (baskakovKantorovich1D a n (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) x *
          baskakovKantorovich1D a n (fun v ↦ (weight1D γ₂ v)⁻¹) y +
        baskakovKantorovich1D a n (fun u ↦ (weight1D γ₁ u)⁻¹) x *
          baskakovKantorovich1D a n (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) y)) < ε / 2 := by
    have hp1 := mul_le_mul h4x hw2_le hw2_nn (by positivity)
    have hp2 := mul_le_mul hw1_le h4y h4y_nn (div_nonneg (le_of_lt hM₁_pos) (weight1D_nonneg γ₁ hx))
    have hprod_sum :
        C * (baskakovKantorovich1D a n (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) x *
            baskakovKantorovich1D a n (fun v ↦ (weight1D γ₂ v)⁻¹) y +
          baskakovKantorovich1D a n (fun u ↦ (weight1D γ₁ u)⁻¹) x *
            baskakovKantorovich1D a n (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) y) ≤
          D / ((n : ℝ) + 1) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (le_of_lt hC_pos)).trans_eq ?_
      dsimp [D]; ring
    have hn_bound : (n : ℝ) * (D / ((n : ℝ) + 1) ^ 2) ≤ D / ((n : ℝ) + 1) := by
      have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        (n : ℝ) * (D / ((n : ℝ) + 1) ^ 2)
          = ((n : ℝ) / ((n : ℝ) + 1)) * (D / ((n : ℝ) + 1)) := by field_simp
        _ ≤ 1 * (D / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = D / ((n : ℝ) + 1) := one_mul _
    have hlt : D / ((n : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hN : 2 * D / ε ≤ (N : ℝ) := Nat.le_ceil _
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2D : 2 * D < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (by linarith)
      linarith
    calc
      (n : ℝ) * (C *
          (baskakovKantorovich1D a n (fun u ↦ (u - x) ^ 4 / weight1D γ₁ u) x *
              baskakovKantorovich1D a n (fun v ↦ (weight1D γ₂ v)⁻¹) y +
            baskakovKantorovich1D a n (fun u ↦ (weight1D γ₁ u)⁻¹) x *
              baskakovKantorovich1D a n (fun v ↦ (v - y) ^ 4 / weight1D γ₂ v) y))
        ≤ (n : ℝ) * (D / ((n : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_sum (Nat.cast_nonneg n)
      _ ≤ D / ((n : ℝ) + 1) := hn_bound
      _ < ε / 2 := hlt
  have hmul_le := mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg n)
  rw [mul_add] at hmul_le
  linarith

/-- Voronovskaja-type asymptotic theorem for the bivariate generalized Baskakov-Kantorovich
operators $K_{n,n}^a$ on $C_{\gamma_1,\gamma_2}^2(I)$. -/
theorem tendsto_voronovskaja_baskakovKantorovich2D {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : IsWeightedC2 γ₁ γ₂ f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (baskakovKantorovich2D a n n f x y - f (x, y))) atTop
      (𝓝 ((-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y) +
        (-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y) +
        (x / 2) * (x + 1) * partialDerivXX f (x, y) +
        (y / 2) * (y + 1) * partialDerivYY f (x, y))) := by
  let Γ₁ : ℕ := max γ₁ 2
  let Γ₂ : ℕ := max γ₂ 2
  have hpb_c : IsPolyBounded Γ₁ Γ₂ (fun _ ↦ f (x, y)) := isPolyBounded_const _ _ _
  have hpb_x : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ p.1 - x) := by
    have h := isPolyBounded_sub_pow_fst 1 x
    simp only [pow_one] at h
    exact isPolyBounded_mono (le_trans (by omega) (le_max_right _ _)) (Nat.zero_le _) h
  have hpb_y : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ p.2 - y) := by
    have h := isPolyBounded_sub_pow_snd 1 y
    simp only [pow_one] at h
    exact isPolyBounded_mono (Nat.zero_le _) (le_trans (by omega) (le_max_right _ _)) h
  have hpb_x2 : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ (p.1 - x) ^ 2) :=
    isPolyBounded_mono (le_max_right _ _) (Nat.zero_le _) (isPolyBounded_sub_pow_fst 2 x)
  have hpb_y2 : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ (p.2 - y) ^ 2) :=
    isPolyBounded_mono (Nat.zero_le _) (le_max_right _ _) (isPolyBounded_sub_pow_snd 2 y)
  have hpb_xy : IsPolyBounded Γ₁ Γ₂ (fun p : ℝ × ℝ ↦ (p.1 - x) * (p.2 - y)) := by
    have h1 := abs_sub_pow_le_div_weight1D 1 x
    have h2 := abs_sub_pow_le_div_weight1D 1 y
    simp only [pow_one] at h1 h2
    exact isPolyBounded_mono (le_trans (by omega) (le_max_right _ _))
      (le_trans (by omega) (le_max_right _ _))
      (isPolyBounded_mul_split (continuous_id.sub continuous_const).continuousOn
        (continuous_id.sub continuous_const).continuousOn h1 h2)
  have hpb_R : IsPolyBounded Γ₁ Γ₂ (taylorRemainder2 f x y) :=
    isPolyBounded_taylorRemainder2 hf x y
  have hdecomp : ∀ n : ℕ,
      (n : ℝ) * (baskakovKantorovich2D a n n f x y - f (x, y)) =
        ((n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x y) * partialDerivX f (x, y) +
        ((n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.2 - y) x y) * partialDerivY f (x, y) +
        ((n : ℝ) * (1 / 2) * baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x) *
          partialDerivXX f (x, y) +
        ((n : ℝ) * (1 / 2) * baskakovKantorovich1D a n (fun t ↦ (t - y) ^ 2) y) *
          partialDerivYY f (x, y) +
        ((n : ℝ) * baskakovKantorovich1D a n (fun t ↦ t - x) x *
          baskakovKantorovich1D a n (fun t ↦ t - y) y) * partialDerivXY f (x, y) +
        (n : ℝ) * baskakovKantorovich2D a n n (taylorRemainder2 f x y) x y := fun n ↦ by
    have hf_eq : f = fun p ↦
        (f (x, y) + partialDerivX f (x, y) * (p.1 - x) + partialDerivY f (x, y) * (p.2 - y) +
          ((1 / 2 * partialDerivXX f (x, y)) * (p.1 - x) ^ 2 +
            partialDerivXY f (x, y) * ((p.1 - x) * (p.2 - y)) +
            (1 / 2 * partialDerivYY f (x, y)) * (p.2 - y) ^ 2)) +
          taylorRemainder2 f x y p := by
      ext p
      rw [taylorRemainder2_def]
      ring
    have hfx := isPolyBounded_smul (partialDerivX f (x, y)) hpb_x
    have hfy := isPolyBounded_smul (partialDerivY f (x, y)) hpb_y
    have hfxx := isPolyBounded_smul (1 / 2 * partialDerivXX f (x, y)) hpb_x2
    have hfxy := isPolyBounded_smul (partialDerivXY f (x, y)) hpb_xy
    have hfyy := isPolyBounded_smul (1 / 2 * partialDerivYY f (x, y)) hpb_y2
    have hP1 := isPolyBounded_add (isPolyBounded_add hpb_c hfx) hfy
    have hP2 := isPolyBounded_add (isPolyBounded_add hfxx hfxy) hfyy
    have hK : baskakovKantorovich2D a n n f x y =
        f (x, y) +
          partialDerivX f (x, y) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x y +
          partialDerivY f (x, y) * baskakovKantorovich2D a n n (fun p ↦ p.2 - y) x y +
          (1 / 2 * partialDerivXX f (x, y)) *
            baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x +
          partialDerivXY f (x, y) *
            (baskakovKantorovich1D a n (fun t ↦ t - x) x *
              baskakovKantorovich1D a n (fun t ↦ t - y) y) +
          (1 / 2 * partialDerivYY f (x, y)) *
            baskakovKantorovich1D a n (fun t ↦ (t - y) ^ 2) y +
          baskakovKantorovich2D a n n (taylorRemainder2 f x y) x y := by
      conv_lhs => rw [hf_eq]
      rw [baskakovKantorovich2D_add_of_isPolyBounded ha (isPolyBounded_add hP1 hP2) hpb_R n n hx hy,
        baskakovKantorovich2D_add_of_isPolyBounded ha hP1 hP2 n n hx hy,
        baskakovKantorovich2D_add_of_isPolyBounded ha (isPolyBounded_add hpb_c hfx) hfy n n hx hy,
        baskakovKantorovich2D_add_of_isPolyBounded ha hpb_c hfx n n hx hy,
        baskakovKantorovich2D_add_of_isPolyBounded ha (isPolyBounded_add hfxx hfxy) hfyy n n hx hy,
        baskakovKantorovich2D_add_of_isPolyBounded ha hfxx hfxy n n hx hy,
        baskakovKantorovich2D_const a n n _ hx hy,
        baskakovKantorovich2D_smul, baskakovKantorovich2D_smul, baskakovKantorovich2D_smul,
        baskakovKantorovich2D_smul, baskakovKantorovich2D_smul,
        baskakovKantorovich2D_fst a n n (fun t ↦ (t - x) ^ 2) x hy,
        baskakovKantorovich2D_snd a n n (fun t ↦ (t - y) ^ 2) hx y,
        baskakovKantorovich2D_mul_split a n n (fun t ↦ t - x) (fun t ↦ t - y) x y]
      ring
    rw [hK]
    ring
  simp_rw [hdecomp]
  have htx : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x y) *
        partialDerivX f (x, y)) atTop
      (𝓝 ((-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y))) := by
    have heq : ∀ n : ℕ,
        (n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x y =
          (n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - x) x x := fun n ↦ by
      rw [baskakovKantorovich2D_sub_fst a n n hx hy, baskakovKantorovich2D_sub_fst a n n hx hx]
    simp_rw [heq]
    exact (tendsto_mul_centralMoment1D_one a hx).mul_const _
  have hty : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.2 - y) x y) *
        partialDerivY f (x, y)) atTop
      (𝓝 ((-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y))) := by
    have heq : ∀ n : ℕ,
        (n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.2 - y) x y =
          (n : ℝ) * baskakovKantorovich2D a n n (fun p ↦ p.1 - y) y y := fun n ↦ by
      rw [baskakovKantorovich2D_sub_snd a n n hx hy, baskakovKantorovich2D_sub_fst a n n hy hy]
    simp_rw [heq]
    exact (tendsto_mul_centralMoment1D_one a hy).mul_const _
  have htxx : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (1 / 2) * baskakovKantorovich1D a n (fun t ↦ (t - x) ^ 2) x) *
        partialDerivXX f (x, y)) atTop
      (𝓝 ((x / 2) * (x + 1) * partialDerivXX f (x, y))) :=
    (tendsto_mul_sq_sub_1D a hx).mul_const _
  have htyy : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * (1 / 2) * baskakovKantorovich1D a n (fun t ↦ (t - y) ^ 2) y) *
        partialDerivYY f (x, y)) atTop
      (𝓝 ((y / 2) * (y + 1) * partialDerivYY f (x, y))) :=
    (tendsto_mul_sq_sub_1D a hy).mul_const _
  have htxy : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * baskakovKantorovich1D a n (fun t ↦ t - x) x *
        baskakovKantorovich1D a n (fun t ↦ t - y) y) * partialDerivXY f (x, y)) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ,
        (n : ℝ) * baskakovKantorovich1D a n (fun t ↦ t - x) x *
            baskakovKantorovich1D a n (fun t ↦ t - y) y =
          ((n : ℝ) / ((n : ℝ) + 1) * (-x + a * x / (1 + x) + 1 / 2)) *
            ((-y + a * y / (1 + y) + 1 / 2) / ((n : ℝ) + 1)) := fun n ↦ by
      have hx1 : baskakovKantorovich1D a n (fun t ↦ t - x) x =
          (-x + a * x / (1 + x) + 1 / 2) / ((n : ℝ) + 1) := by
        simpa [centralMoment1D_def] using centralMoment1D_one a n hx
      have hy1 : baskakovKantorovich1D a n (fun t ↦ t - y) y =
          (-y + a * y / (1 + y) + 1 / 2) / ((n : ℝ) + 1) := by
        simpa [centralMoment1D_def] using centralMoment1D_one a n hy
      rw [hx1, hy1]; ring
    simp_rw [heq]
    have h1 := tendsto_nat_div_add_one.mul_const (-x + a * x / (1 + x) + 1 / 2)
    have h2 : Tendsto (fun n : ℕ ↦ (-y + a * y / (1 + y) + 1 / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (h1.mul h2).mul_const (partialDerivXY f (x, y))
  have htR := tendsto_mul_baskakovKantorovich2D_taylorRemainder2 ha hf hx hy
  simpa using ((((htx.add hty).add htxx).add htyy).add htxy).add htR

/-- Full disproof of the printed Voronovskaja limit formula with $\frac{x}{2}(x+2)$ and
$\frac{y}{2}(y+2)$: for $f(u, v) = u^2 \in C_{2,0}^2(I)$ at $(x, y) = (1, 0)$ and $a = 0$, the
sequence $n(K_{n,n}^a(f; x, y) - f(x, y))$ converges to $1$, not $2$. -/
theorem not_tendsto_voronovskaja_printed :
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
    let x : ℝ := 1
    let y : ℝ := 0
    let a : ℝ := 0
    IsWeightedC2 2 0 f ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (baskakovKantorovich2D a n n f x y - f (x, y))) atTop
        (𝓝 ((-x + a * x / (1 + x) + 1 / 2) * partialDerivX f (x, y) +
          (-y + a * y / (1 + y) + 1 / 2) * partialDerivY f (x, y) +
          (x / 2) * (x + 2) * partialDerivXX f (x, y) +
          (y / 2) * (y + 2) * partialDerivYY f (x, y))) := by
  dsimp only
  obtain ⟨hC2, _, _, _, _, _, _, hne⟩ := counterexample_theorem5_printed
  refine ⟨hC2, fun hprinted ↦ ?_⟩
  have htrue := tendsto_voronovskaja_baskakovKantorovich2D le_rfl hC2
    (by norm_num : (0 : ℝ) ≤ 1) (le_refl (0 : ℝ))
  exact hne (tendsto_nhds_unique hprinted htrue)

/-! ### Termwise Differentiation and Swap Symmetry -/

private lemma baskakovWeight1D_le_const_mul_two_mul {a : ℝ} (ha : 0 ≤ a) (n k : ℕ)
    {x ω : ℝ} (hx : 0 < x) (hω0 : 0 < ω) (hω : ω ≤ 2 * x) :
    baskakovWeight1D a n k ω ≤
      (Real.exp (a * (2 * x) / (1 + 2 * x)) * (1 + 2 * x) ^ n) *
        baskakovWeight1D a n k (2 * x) := by
  rw [baskakovWeight1D_def, baskakovWeight1D_def]
  have hP : 0 ≤ baskakovPoly n a k / (Nat.factorial k : ℝ) :=
    div_nonneg (baskakovPoly_nonneg n ha k) (Nat.cast_nonneg _)
  have hexp : Real.exp (-a * ω / (1 + ω)) ≤
      Real.exp (a * (2 * x) / (1 + 2 * x)) * Real.exp (-a * (2 * x) / (1 + 2 * x)) := by
    rw [← Real.exp_add]
    have hzero : a * (2 * x) / (1 + 2 * x) + -a * (2 * x) / (1 + 2 * x) = 0 := by ring
    rw [hzero, Real.exp_zero, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  have hfrac : ω / (1 + ω) ≤ 2 * x / (1 + 2 * x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpowk : (ω / (1 + ω)) ^ k ≤ (2 * x / (1 + 2 * x)) ^ k :=
    pow_le_pow_left₀ (div_nonneg (le_of_lt hω0) (by linarith)) hfrac k
  have hpown : 1 / (1 + ω) ^ n ≤ (1 + 2 * x) ^ n * (1 / (1 + 2 * x) ^ n) := by
    have h1 : 1 / (1 + ω) ^ n ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
    have h2 : (1 + 2 * x) ^ n * (1 / (1 + 2 * x) ^ n) = 1 := by
      have : (1 + 2 * x) ^ n ≠ 0 := by positivity
      field_simp
    linarith
  have hsplit1 : ω ^ k / (1 + ω) ^ (n + k) = (ω / (1 + ω)) ^ k * (1 / (1 + ω) ^ n) := by
    rw [div_pow, pow_add]; ring
  have hsplit2 : (2 * x) ^ k / (1 + 2 * x) ^ (n + k) =
      (2 * x / (1 + 2 * x)) ^ k * (1 / (1 + 2 * x) ^ n) := by
    rw [div_pow, pow_add]; ring
  have hpow_le : ω ^ k / (1 + ω) ^ (n + k) ≤
      (1 + 2 * x) ^ n * ((2 * x) ^ k / (1 + 2 * x) ^ (n + k)) := by
    rw [hsplit1, hsplit2]
    calc
      (ω / (1 + ω)) ^ k * (1 / (1 + ω) ^ n)
        ≤ (2 * x / (1 + 2 * x)) ^ k * ((1 + 2 * x) ^ n * (1 / (1 + 2 * x) ^ n)) :=
          mul_le_mul hpowk hpown (by positivity) (by positivity)
      _ = (1 + 2 * x) ^ n * ((2 * x / (1 + 2 * x)) ^ k * (1 / (1 + 2 * x) ^ n)) := by ring
  calc
    Real.exp (-a * ω / (1 + ω)) * (baskakovPoly n a k / (Nat.factorial k : ℝ)) *
        (ω ^ k / (1 + ω) ^ (n + k))
      ≤ (Real.exp (a * (2 * x) / (1 + 2 * x)) * Real.exp (-a * (2 * x) / (1 + 2 * x))) *
          (baskakovPoly n a k / (Nat.factorial k : ℝ)) *
          ((1 + 2 * x) ^ n * ((2 * x) ^ k / (1 + 2 * x) ^ (n + k))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hexp hP) hpow_le (by positivity) ?_
        exact mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))) hP
    _ = (Real.exp (a * (2 * x) / (1 + 2 * x)) * (1 + 2 * x) ^ n) *
          (Real.exp (-a * (2 * x) / (1 + 2 * x)) * (baskakovPoly n a k / (Nat.factorial k : ℝ)) *
            ((2 * x) ^ k / (1 + 2 * x) ^ (n + k))) := by ring

private lemma kantorovichCellAvg1D_inv_weight1D_le (n k γ : ℕ) :
    kantorovichCellAvg1D n k (fun u ↦ (weight1D γ u)⁻¹) ≤ 2 * ((k : ℝ) + 1) ^ γ := by
  have hcont : Continuous (fun u : ℝ ↦ (weight1D γ u)⁻¹) := by
    simp_rw [inv_weight1D]; exact continuous_const.add (continuous_pow γ)
  have hle : kantorovichCellAvg1D n k (fun u ↦ (weight1D γ u)⁻¹) ≤
      kantorovichCellAvg1D n k (fun _ ↦ 2 * ((k : ℝ) + 1) ^ γ) := by
    refine kantorovichCellAvg1D_mono n k (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun u hu ↦ ?_
    rw [inv_weight1D]
    have hu0 : 0 ≤ u := (cellLeft_nonneg n k).trans hu.1
    have hu1 : u ≤ (k : ℝ) + 1 :=
      hu.2.trans (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hpow : u ^ γ ≤ ((k : ℝ) + 1) ^ γ := pow_le_pow_left₀ hu0 hu1 γ
    have hone : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ γ :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  simpa [kantorovichCellAvg1D_const] using hle

/-- Termwise differentiation of $\omega \mapsto K_{n_1,n_2}^a(g; \omega, y)$ at $x > 0$ for any
polynomially bounded function $g$. -/
theorem hasDerivAt_baskakovKantorovich2D_fst {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt (fun ω ↦ baskakovKantorovich2D a n₁ n₂ g ω y)
      (∑' k₁ : ℕ, ((((k₁ : ℝ) - (n₁ : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2)) *
        baskakovWeight1D a n₁ k₁ x *
        ∑' k₂ : ℕ, baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g) x := by
  let c : ℕ → ℝ := fun k₁ ↦
    ∑' k₂ : ℕ, baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g
  have hfun : (fun ω ↦ baskakovKantorovich2D a n₁ n₂ g ω y) =
      fun ω ↦ ∑' k₁ : ℕ, baskakovWeight1D a n₁ k₁ ω * c k₁ := by
    ext ω
    rw [baskakovKantorovich2D_def]
    refine tsum_congr fun k₁ ↦ ?_
    simp_rw [baskakovWeight2D_def, mul_assoc, tsum_mul_left]
    rfl
  rw [hfun]
  rcases hg with ⟨hcg, M, hM, hbg⟩
  have hs2 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy
  let B₂ : ℝ := baskakovKantorovich1D a n₂ (fun v ↦ (weight1D γ₂ v)⁻¹) y
  have hB₂_nn : 0 ≤ B₂ :=
    baskakovKantorovich1D_nonneg ha n₂ hy fun v hv ↦ inv_nonneg.mpr (weight1D_nonneg γ₂ hv)
  have hc_le : ∀ k₁ : ℕ, |c k₁| ≤ (2 * M * B₂) * ((k₁ : ℝ) + 1) ^ γ₁ := fun k₁ ↦ by
    have hterm : ∀ k₂ : ℕ,
        ‖baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖ ≤
          (M * (2 * ((k₁ : ℝ) + 1) ^ γ₁)) *
            (baskakovWeight1D a n₂ k₂ y *
              kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹)) := fun k₂ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight1D_nonneg ha n₂ k₂ hy)]
      have hcell := abs_kantorovichCellAvg2D_le_of_bound hcg hM hbg n₁ n₂ k₁ k₂
      have h1 := kantorovichCellAvg1D_inv_weight1D_le n₁ k₁ γ₁
      have h2_nn : 0 ≤ kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹) :=
        kantorovichCellAvg1D_nonneg n₂ k₂ fun v hv ↦
          inv_nonneg.mpr (weight1D_nonneg γ₂ ((cellLeft_nonneg n₂ k₂).trans hv.1))
      have hcell' : |kantorovichCellAvg2D n₁ n₂ k₁ k₂ g| ≤
          M * (2 * ((k₁ : ℝ) + 1) ^ γ₁) *
            kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹) :=
        hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM) h2_nn)
      refine (mul_le_mul_of_nonneg_left hcell'
        (baskakovWeight1D_nonneg ha n₂ k₂ hy)).trans_eq ?_
      ring
    have hnorm_s : Summable (fun k₂ : ℕ ↦
        ‖baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs2.mul_left _)
    calc
      |c k₁| = ‖∑' k₂ : ℕ, baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k₂ : ℕ, ‖baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g‖ :=
          norm_tsum_le_tsum_norm hnorm_s
      _ ≤ ∑' k₂ : ℕ, (M * (2 * ((k₁ : ℝ) + 1) ^ γ₁)) *
            (baskakovWeight1D a n₂ k₂ y *
              kantorovichCellAvg1D n₂ k₂ (fun v ↦ (weight1D γ₂ v)⁻¹)) :=
          hnorm_s.tsum_le_tsum hterm (hs2.mul_left _)
      _ = (2 * M * B₂) * ((k₁ : ℝ) + 1) ^ γ₁ := by
          rw [tsum_mul_left, ← baskakovKantorovich1D_def]; ring
  let C₁ : ℝ := Real.exp (a * (2 * x) / (1 + 2 * x)) * (1 + 2 * x) ^ n₁
  let C₂ : ℝ := ((1 + 2 * x) + (n₁ : ℝ) * (2 * x) * (1 + 2 * x) + a * (2 * x)) / (x / 2)
  let C₃ : ℝ := 2 * M * B₂
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  let u : ℕ → ℝ := fun k₁ ↦
    (C₂ * C₁ * C₃) * (baskakovWeight1D a n₁ k₁ (2 * x) * ((k₁ : ℝ) + 1) ^ (γ₁ + 1))
  have hu : Summable u :=
    (summable_baskakovWeight1D_mul_add_one_pow ha n₁ (γ₁ + 1) (by linarith)).mul_left (C₂ * C₁ * C₃)
  have hderiv : ∀ k₁ : ℕ, ∀ ω ∈ Set.Ioo (x / 2) (2 * x),
      HasDerivAt (fun z ↦ baskakovWeight1D a n₁ k₁ z * c k₁)
        (((((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω) / (ω * (1 + ω) ^ 2)) *
          baskakovWeight1D a n₁ k₁ ω * c k₁) ω := fun k₁ ω hω ↦
    (hasDerivAt_baskakovWeight1D a n₁ k₁ (by linarith [hω.1])).mul_const (c k₁)
  have hbound : ∀ k₁ : ℕ, ∀ ω ∈ Set.Ioo (x / 2) (2 * x),
      ‖((((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω) / (ω * (1 + ω) ^ 2)) *
        baskakovWeight1D a n₁ k₁ ω * c k₁‖ ≤ u k₁ := fun k₁ ω hω ↦ by
    have hω0 : 0 < ω := by linarith [hω.1]
    have hlog : |(((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω) / (ω * (1 + ω) ^ 2)| ≤
        C₂ * ((k₁ : ℝ) + 1) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < ω * (1 + ω) ^ 2)]
      have hden : x / 2 ≤ ω * (1 + ω) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (1 + ω) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith [hω.1]
      have hnum : |((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω| ≤
          ((1 + 2 * x) + (n₁ : ℝ) * (2 * x) * (1 + 2 * x) + a * (2 * x)) * ((k₁ : ℝ) + 1) := by
        have htri1 : |((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω| ≤
            |((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω)| + |a * ω| := abs_sub _ _
        have htri2 : |(k₁ : ℝ) - (n₁ : ℝ) * ω| ≤ (k₁ : ℝ) + (n₁ : ℝ) * ω := by
          calc
            |(k₁ : ℝ) - (n₁ : ℝ) * ω| ≤ |(k₁ : ℝ)| + |(n₁ : ℝ) * ω| := abs_sub _ _
            _ = (k₁ : ℝ) + (n₁ : ℝ) * ω := by
              rw [abs_of_nonneg (Nat.cast_nonneg k₁),
                abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n₁) (le_of_lt hω0))]
        have hmul1 : |((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω)| ≤
            ((k₁ : ℝ) + (n₁ : ℝ) * (2 * x)) * (1 + 2 * x) := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + ω)]
          have hsub_le : (k₁ : ℝ) + (n₁ : ℝ) * ω ≤ (k₁ : ℝ) + (n₁ : ℝ) * (2 * x) := by
            nlinarith [hω.2, Nat.cast_nonneg (α := ℝ) n₁]
          exact mul_le_mul (htri2.trans hsub_le) (by linarith [hω.2]) (by linarith) (by positivity)
        have hmul2 : |a * ω| ≤ a * (2 * x) := by
          rw [abs_of_nonneg (mul_nonneg ha (le_of_lt hω0))]
          nlinarith [hω.2]
        have hk1 : (k₁ : ℝ) * (1 + 2 * x) ≤ (1 + 2 * x) * ((k₁ : ℝ) + 1) := by
          nlinarith [hx]
        have hterm2 : (n₁ : ℝ) * (2 * x) * (1 + 2 * x) ≤
            (n₁ : ℝ) * (2 * x) * (1 + 2 * x) * ((k₁ : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k₁])
        have hterm3 : a * (2 * x) ≤ a * (2 * x) * ((k₁ : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k₁])
        calc
          |((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω|
            ≤ ((k₁ : ℝ) + (n₁ : ℝ) * (2 * x)) * (1 + 2 * x) + a * (2 * x) :=
              htri1.trans (add_le_add hmul1 hmul2)
          _ = (k₁ : ℝ) * (1 + 2 * x) + (n₁ : ℝ) * (2 * x) * (1 + 2 * x) + a * (2 * x) := by ring
          _ ≤ (1 + 2 * x) * ((k₁ : ℝ) + 1) + (n₁ : ℝ) * (2 * x) * (1 + 2 * x) * ((k₁ : ℝ) + 1) +
                a * (2 * x) * ((k₁ : ℝ) + 1) := by linarith
          _ = ((1 + 2 * x) + (n₁ : ℝ) * (2 * x) * (1 + 2 * x) + a * (2 * x)) * ((k₁ : ℝ) + 1) := by
              ring
      calc
        |((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω| / (ω * (1 + ω) ^ 2)
          ≤ (((1 + 2 * x) + (n₁ : ℝ) * (2 * x) * (1 + 2 * x) + a * (2 * x)) * ((k₁ : ℝ) + 1)) /
              (x / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = C₂ * ((k₁ : ℝ) + 1) := by dsimp [C₂]; ring
    have hw_le : baskakovWeight1D a n₁ k₁ ω ≤ C₁ * baskakovWeight1D a n₁ k₁ (2 * x) :=
      baskakovWeight1D_le_const_mul_two_mul ha n₁ k₁ hx hω0 (le_of_lt hω.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (baskakovWeight1D_nonneg ha n₁ k₁ (le_of_lt hω0))]
    calc
      |(((k₁ : ℝ) - (n₁ : ℝ) * ω) * (1 + ω) - a * ω) / (ω * (1 + ω) ^ 2)| *
          baskakovWeight1D a n₁ k₁ ω * |c k₁|
        ≤ (C₂ * ((k₁ : ℝ) + 1)) * (C₁ * baskakovWeight1D a n₁ k₁ (2 * x)) *
            (C₃ * ((k₁ : ℝ) + 1) ^ γ₁) :=
          mul_le_mul
            (mul_le_mul hlog hw_le (baskakovWeight1D_nonneg ha n₁ k₁ (le_of_lt hω0))
              (by positivity))
            (hc_le k₁) (abs_nonneg _)
            (mul_nonneg (by positivity)
              (mul_nonneg hC₁_nn (baskakovWeight1D_nonneg ha n₁ k₁ (by linarith))))
      _ = u k₁ := by dsimp [u]; rw [pow_succ]; ring
  have hsum_x : Summable (fun k₁ : ℕ ↦ baskakovWeight1D a n₁ k₁ x * c k₁) := by
    have houter := summable_baskakovKantorovich2D_outer ha ⟨hcg, M, hM, hbg⟩ n₁ n₂
      (le_of_lt hx) hy
    refine houter.congr fun k₁ ↦ ?_
    simp_rw [baskakovWeight2D_def, mul_assoc, tsum_mul_left]
    rfl
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hderiv hbound ⟨by linarith, by linarith⟩ hsum_x ⟨by linarith, by linarith⟩

/-- Explicit formula for the derivative of $\omega \mapsto K_{n_1,n_2}^a(g; \omega, y)$ at $x > 0$.
-/
theorem deriv_baskakovKantorovich2D_fst {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    deriv (fun ω ↦ baskakovKantorovich2D a n₁ n₂ g ω y) x =
      ∑' k₁ : ℕ, ((((k₁ : ℝ) - (n₁ : ℝ) * x) * (1 + x) - a * x) / (x * (1 + x) ^ 2)) *
        baskakovWeight1D a n₁ k₁ x *
        ∑' k₂ : ℕ, baskakovWeight1D a n₂ k₂ y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g :=
  (hasDerivAt_baskakovKantorovich2D_fst ha hg n₁ n₂ hx hy).deriv

private lemma kantorovichCellAvg2D_swap_of_continuousOn {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g quadrantI) (n₁ n₂ k₁ k₂ : ℕ) :
    kantorovichCellAvg2D n₂ n₁ k₂ k₁ (fun p ↦ g (p.2, p.1)) =
      kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := by
  rw [kantorovichCellAvg2D_def, kantorovichCellAvg2D_def, mul_comm ((n₂ : ℝ) + 1)]
  congr 1
  let a₁ : ℝ := (k₁ : ℝ) / ((n₁ : ℝ) + 1)
  let b₁ : ℝ := ((k₁ : ℝ) + 1) / ((n₁ : ℝ) + 1)
  let a₂ : ℝ := (k₂ : ℝ) / ((n₂ : ℝ) + 1)
  let b₂ : ℝ := ((k₂ : ℝ) + 1) / ((n₂ : ℝ) + 1)
  have hle1 : a₁ ≤ b₁ := cellLeft_le_cellRight n₁ k₁
  have hle2 : a₂ ≤ b₂ := cellLeft_le_cellRight n₂ k₂
  change (∫ u in a₁..b₁, ∫ v in a₂..b₂, g (u, v)) = ∫ v in a₂..b₂, ∫ u in a₁..b₁, g (u, v)
  simp_rw [intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2]
  have hint : Integrable (Function.uncurry fun u v ↦ g (u, v))
      ((volume.restrict (Set.Ioc a₁ b₁)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
    rw [Measure.prod_restrict]
    have hsub : Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ⊆ quadrantI := fun p hp ↦
      mem_quadrantI.mpr ⟨(cellLeft_nonneg n₁ k₁).trans hp.1.1, (cellLeft_nonneg n₂ k₂).trans hp.2.1⟩
    have hcont_rect : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := hg.mono hsub
    have hcompact : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hcont_rect.integrableOn_compact hcompact).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- Coordinate-swap symmetry of $K_{n_1,n_2}^a$ on polynomially bounded functions:
$K_{n_2,n_1}^a(g \circ \mathrm{swap}; y, x) = K_{n_1,n_2}^a(g; x, y)$. -/
theorem baskakovKantorovich2D_swap {a : ℝ} (ha : 0 ≤ a) {γ₁ γ₂ : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : IsPolyBounded γ₁ γ₂ g) (n₁ n₂ : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    baskakovKantorovich2D a n₂ n₁ (fun p ↦ g (p.2, p.1)) y x =
      baskakovKantorovich2D a n₁ n₂ g x y := by
  rw [baskakovKantorovich2D_def, baskakovKantorovich2D_def]
  have heq : ∀ k₂ k₁ : ℕ,
      baskakovWeight2D a n₂ n₁ k₂ k₁ y x *
          kantorovichCellAvg2D n₂ n₁ k₂ k₁ (fun p ↦ g (p.2, p.1)) =
        baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g := fun k₂ k₁ ↦ by
    rw [kantorovichCellAvg2D_swap_of_continuousOn hg.1, baskakovWeight2D_def, baskakovWeight2D_def,
      mul_comm (baskakovWeight1D a n₂ k₂ y)]
  simp_rw [heq]
  rcases hg with ⟨hcg, M, hM, hbg⟩
  have hs1 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₁ γ₁ hx
  have hs2 := summable_baskakovWeight1D_kantorovichCellAvg1D_inv_weight1D ha n₂ γ₂ hy
  have hprod : Summable (fun p : ℕ × ℕ ↦
      M * ((baskakovWeight1D a n₁ p.2 x *
          kantorovichCellAvg1D n₁ p.2 (fun u ↦ (weight1D γ₁ u)⁻¹)) *
        (baskakovWeight1D a n₂ p.1 y *
          kantorovichCellAvg1D n₂ p.1 (fun v ↦ (weight1D γ₂ v)⁻¹)))) :=
    (hs2.mul_of_nonneg hs1
      (fun k₂ ↦ mul_nonneg (baskakovWeight1D_nonneg ha n₂ k₂ hy)
        (kantorovichCellAvg1D_nonneg n₂ k₂ fun v hv ↦
          inv_nonneg.mpr (weight1D_nonneg γ₂ ((cellLeft_nonneg n₂ k₂).trans hv.1))))
      (fun k₁ ↦ mul_nonneg (baskakovWeight1D_nonneg ha n₁ k₁ hx)
        (kantorovichCellAvg1D_nonneg n₁ k₁ fun u hu ↦
          inv_nonneg.mpr (weight1D_nonneg γ₁ ((cellLeft_nonneg n₁ k₁).trans hu.1))))).congr
      (fun p ↦ mul_comm _ _) |>.mul_left M
  let F : ℕ → ℕ → ℝ := fun k₂ k₁ ↦
    baskakovWeight2D a n₁ n₂ k₁ k₂ x y * kantorovichCellAvg2D n₁ n₂ k₁ k₂ g
  have hsummable_prod : Summable (Function.uncurry F) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod
    change ‖baskakovWeight2D a n₁ n₂ p.2 p.1 x y * kantorovichCellAvg2D n₁ n₂ p.2 p.1 g‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (baskakovWeight2D_nonneg ha n₁ n₂ p.2 p.1 hx hy)]
    refine (mul_le_mul_of_nonneg_left
      (abs_kantorovichCellAvg2D_le_of_bound hcg hM hbg n₁ n₂ p.2 p.1)
      (baskakovWeight2D_nonneg ha n₁ n₂ p.2 p.1 hx hy)).trans_eq ?_
    rw [baskakovWeight2D_def]; ring
  exact (Summable.tsum_comm' (f := F) hsummable_prod
    (fun k₂ ↦ (summable_baskakovKantorovich2D_inner ha (isPolyBounded_swap ⟨hcg, M, hM, hbg⟩)
      n₂ n₁ k₂ hy hx).congr fun k₁ ↦ heq k₂ k₁)
    (fun k₁ ↦ summable_baskakovKantorovich2D_inner ha ⟨hcg, M, hM, hbg⟩ n₁ n₂ k₁ hx hy)).symm

end Papers.arxiv_1505_06071

end
