module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Wen Deng, Ji-Qing Han, "Ramanujan
   subspace pursuit for signal periodic decomposition", arXiv:1512.08112 (v1),
   https://arxiv.org/abs/1512.08112. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_1512_08112.Defs
public import Papers.arxiv_1512_08112.OrthogonalDecomp
public import Papers.arxiv_1512_08112.Projection

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Ramanujan Subspace Pursuit and Exponential Convergence

This module formalizes Section 4 of Shi-Wen Deng and Ji-Qing Han, *Ramanujan subspace pursuit
for signal periodic decomposition* (`arXiv:1512.08112v1`), proved under standard Lean axioms.

## Main declarations

* `acf`, `acf_zero`, `acf_eq_zero_of_le`, `periodicityMetric`: finite-signal autocorrelation
  function $\varphi_{\mathbf{x}}(k)$ and periodicity metric
  $P(\mathbf{x}_q, q) = \sum_{l=0}^{\lceil N / q \rceil - 1} \varphi_{\mathbf{x}_q}(l q)$.
* `periodicityMetric_periodicExtend`, `periodicityMetric_eq_of_dvd_of_mem_periodicSubspace`,
  `periodicityMetric_eq_of_dvd`, `periodicityMetric_starProjection_eq_of_dvd`: exact general-$N$
  periodicity-metric identity for $q$-periodic signals and closed-form energy identity
  $P(\mathbf{x}_q, q) = \frac{N + q}{2 q} \|\mathbf{x}_q\|^2$ when $q \mid N$.
* `norm_sq_le_periodicityMetric`, `periodicityMetric_le_of_mem_periodicSubspace`,
  `norm_sq_le_periodicityMetric_of_mem_ramanujanSubspace`,
  `periodicityMetric_le_of_mem_ramanujanSubspace`: general-$N$ two-sided energy bounds
  $\|\mathbf{x}_q\|^2 \le P(\mathbf{x}_q, q) \le \frac{\lceil N / q \rceil + 1}{2}
  \|\mathbf{x}_q\|^2$.
* `periodicityMetric_ne_formula_when_not_dvd`: concrete counterexample ($N = 4$, $q = 3$) showing
  that $P(\mathbf{x}_q, q) = \frac{N + q}{2 q} \|\mathbf{x}_q\|^2$ fails when $q \nmid N$.
* `selectMaxPeriod`, `rspSelectPeriod`, `rspResidual`, `rspPeriod`, `rspComponent`: canonical
  deterministic greedy period selector and iterative Ramanujan subspace pursuit (RSP) residuals,
  selected periods, and projected periodic components.
* `rspResidual_norm_sq_succ`, `rsp_partial_sum`, `rsp_energy_partial_sum`: step Pythagorean
  identity and finite-$K$ signal and energy decomposition identities.
* `periodicityRatio_ge_alpha`, `rsp_exponential_convergence`, `rspResidual_tendsto_zero`,
  `rsp_hasSum`, `rsp_tendsto_tsum`, `rsp_energy_hasSum`, `rsp_energy_tsum`: uniform exponential
  decay of the RSP residual and unconditional infinite signal and energy decompositions when
  $\Phi(Q) \ge N$.

## Source correspondence (`arXiv:1512.08112v1`, `script_RSP.tex`)

* Definition 3, Equations (20)–(21) (`script_RSP.tex:963-973`): `acf`, `periodicityMetric`.
* Theorem 2, Equation (22) (`script_RSP.tex:978-983`): `periodicityMetric_periodicExtend`,
  `periodicityMetric_eq_of_dvd_of_mem_periodicSubspace`, `periodicityMetric_eq_of_dvd`,
  `periodicityMetric_starProjection_eq_of_dvd`, `norm_sq_le_periodicityMetric`,
  `periodicityMetric_le_of_mem_periodicSubspace`.
* Section 4.2, Equations (24), (26) (`script_RSP.tex:1059-1081`): `rspSelectPeriod`,
  `rspResidual`, `rspPeriod`, `rspComponent`, `rspResidual_norm_sq_succ`, `rsp_partial_sum`,
  `rsp_energy_partial_sum`.
* Theorem 3, Equations (30)–(31), (33), (40) (`script_RSP.tex:1086-1148`):
  `periodicityRatio_ge_alpha`, `rsp_exponential_convergence`, `rspResidual_tendsto_zero`,
  `rsp_hasSum`, `rsp_tendsto_tsum`, `rsp_energy_hasSum`, `rsp_energy_tsum`.

## Formalization notes

* In Theorem 2, Equation (22) (`script_RSP.tex:978-1033`), the proof partitions
  $\mathbf{x}_q \in \mathbb{R}^N$ into $M = \lceil N / q \rceil$ full blocks of length $q$
  (`Mq = N`), implicitly assuming $q \mid N$. When $q \nmid N$, the last block is truncated and
  the identity fails in general, as witnessed by `periodicityMetric_ne_formula_when_not_dvd`
  ($N = 4$, $q = 3$, where $P(\mathbf{x}_3, 3) = 4$ while
  $\frac{N + q}{2 q} \|\mathbf{x}_3\|^2 = \frac{7}{2}$). Nevertheless, for arbitrary $N$ and
  $q \ge 1$, `norm_sq_le_periodicityMetric` and `periodicityMetric_le_of_mem_periodicSubspace`
  establish two-sided comparability with $\|\mathbf{x}_q\|^2$, so Theorem 3
  (`rsp_exponential_convergence`, `rsp_tendsto_tsum`, `rsp_energy_tsum`) holds unconditionally
  for every signal length $N$ satisfying $\Phi(Q) \ge N$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1512_08112

open scoped InnerProductSpace

/-! ### Autocorrelation function and periodicity metric -/

/-- Definition 3, Equation (21) (`script_RSP.tex:970-972`): finite-signal autocorrelation
function at non-negative lag `k` for a length-`N` signal `x : EuclideanSpace ℝ (Fin N)`. -/
noncomputable def acf {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N - k),
    (if h1 : j < N then x ⟨j, h1⟩ else 0) * (if h2 : j + k < N then x ⟨j + k, h2⟩ else 0)

/-- Unapplied definition lemma for `acf`. -/
theorem acf_def {N : ℕ} :
    acf (N := N) = fun x k ↦ ∑ j ∈ Finset.range (N - k),
      (if h1 : j < N then x ⟨j, h1⟩ else 0) *
        (if h2 : j + k < N then x ⟨j + k, h2⟩ else 0) := by
  rfl

/-- Evaluation formula for `acf`. -/
theorem acf_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    acf x k = ∑ j ∈ Finset.range (N - k),
      (if h1 : j < N then x ⟨j, h1⟩ else 0) *
        (if h2 : j + k < N then x ⟨j + k, h2⟩ else 0) := by
  rfl

/-- Index-typed sum representation of `acf` over `Fin (N - k)` without conditional bounds. -/
theorem acf_eq_sum_fin {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    acf x k = ∑ j : Fin (N - k),
      x ⟨j.1, by omega⟩ * x ⟨j.1 + k, by omega⟩ := by
  rw [acf_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : j.1 < N := by omega
  have h2 : j.1 + k < N := by omega
  simp [h1, h2]

/-- At lag `0`, the autocorrelation function equals the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp]
theorem acf_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    acf x 0 = ‖x‖ ^ 2 := by
  rw [acf_eq_sum_fin, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_bij (fun (j : Fin (N - 0)) _ ↦ (⟨j.1, by omega⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq]

/-- Whenever `N ≤ k`, the autocorrelation function at lag `k` vanishes. -/
theorem acf_eq_zero_of_le {N k : ℕ} (x : EuclideanSpace ℝ (Fin N)) (hk : N ≤ k) :
    acf x k = 0 := by
  rw [acf_apply, Nat.sub_eq_zero_of_le hk, Finset.range_zero, Finset.sum_empty]

/-- For the zero signal, `acf 0 k = 0` at every lag `k`. -/
@[simp]
theorem acf_zero_signal {N : ℕ} (k : ℕ) :
    acf (0 : EuclideanSpace ℝ (Fin N)) k = 0 := by
  rw [acf_eq_sum_fin]
  simp

/-- For any `q`-periodic signal `x`, the autocorrelation at a multiple lag `l * q` equals the sum
of squared prefix entries of length `N - l * q`. -/
theorem acf_mul_of_isPeriodicSignal {N q : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : IsPeriodicSignal q x) (l : ℕ) :
    acf x (l * q) = ∑ j : Fin (N - l * q), (x ⟨j.1, by omega⟩) ^ 2 := by
  rw [acf_eq_sum_fin]
  by_cases hl : l = 0
  · subst hl
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  · have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
    have hper : IsPeriodicSignal (q * l) x := hx.mul_right hl1
    rw [isPeriodicSignal_iff] at hper
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : j.1 < N := by omega
    have h2 : j.1 + l * q < N := by omega
    have hshift : x ⟨j.1 + l * q, h2⟩ = x ⟨j.1, h1⟩ := by
      have hcomm : j.1 + l * q = j.1 + q * l := by ring
      simpa [hcomm] using hper.2 j.1 h1 (by omega)
    rw [hshift, sq]

/-- For any signal in `periodicSubspace q N`, the autocorrelation at lag `l * q` is
non-negative. -/
theorem acf_mul_nonneg_of_mem_periodicSubspace {N q : ℕ} [NeZero q]
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ periodicSubspace q N) (l : ℕ) :
    0 ≤ acf x (l * q) := by
  rw [acf_mul_of_isPeriodicSignal ((mem_periodicSubspace_iff x).mp hx)]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Definition 3, Equations (20)–(21) (`script_RSP.tex:963-973`): periodicity metric
`P(x, q) = ∑_{l = 0}^{⌈N / q⌉ - 1} acf x (l * q)` over lags that are non-negative multiples of
`q`. -/
noncomputable def periodicityMetric {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ l ∈ Finset.range ((N + q - 1) / q), acf x (l * q)

/-- Unapplied definition lemma for `periodicityMetric`. -/
theorem periodicityMetric_def {N : ℕ} :
    periodicityMetric (N := N) =
      fun q x ↦ ∑ l ∈ Finset.range ((N + q - 1) / q), acf x (l * q) := by
  rfl

/-- Evaluation formula for `periodicityMetric`. -/
theorem periodicityMetric_apply {N : ℕ} (q : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    periodicityMetric q x = ∑ l ∈ Finset.range ((N + q - 1) / q), acf x (l * q) := by
  rfl

/-- For the zero signal, the periodicity metric vanishes. -/
@[simp]
theorem periodicityMetric_zero_signal {N : ℕ} (q : ℕ) :
    periodicityMetric q (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [periodicityMetric_apply]

/-! ### Exact general-length formula, closed-form energy theorem, and counterexample -/

private lemma sum_range_mod_periodic {q : ℕ} [NeZero q] (g : Fin q → ℝ) :
    ∀ (k r : ℕ), r ≤ q →
      ∑ i ∈ Finset.range (k * q + r), g ⟨i % q, Nat.mod_lt i (NeZero.pos q)⟩ =
        (k : ℝ) * (∑ j : Fin q, g j) + ∑ j : Fin q, if j.1 < r then g j else 0
  | 0, r, hr => by
    let G : ℕ → ℝ := fun i ↦ g ⟨i % q, Nat.mod_lt i (NeZero.pos q)⟩
    change ∑ i ∈ Finset.range (0 * q + r), G i = _
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hrew : (∑ j : Fin q, if j.1 < r then g j else 0) =
        ∑ i ∈ Finset.range q, if i < r then G i else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if i < r then G i else 0) q]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (⟨j.1 % q, Nat.mod_lt j.1 (NeZero.pos q)⟩ : Fin q) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.2)
      simp [G, hj]
    rw [hrew]
    have hq_split : q = r + (q - r) := (Nat.add_sub_of_le hr).symm
    conv_rhs => rw [hq_split, Finset.sum_range_add]
    have hleft : (∑ i ∈ Finset.range r, if i < r then G i else 0) =
        ∑ i ∈ Finset.range r, G i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h
    have hright : (∑ i ∈ Finset.range (q - r), if r + i < r then G (r + i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hleft, hright, add_zero]
  | k + 1, r, hr => by
    let G : ℕ → ℝ := fun i ↦ g ⟨i % q, Nat.mod_lt i (NeZero.pos q)⟩
    have hlen : (k + 1) * q + r = q + (k * q + r) := by ring
    change ∑ i ∈ Finset.range ((k + 1) * q + r), G i = _
    rw [hlen, Finset.sum_range_add]
    have hfirst : ∑ i ∈ Finset.range q, G i = ∑ j : Fin q, g j := by
      rw [← Fin.sum_univ_eq_sum_range G q]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg g (Fin.ext (Nat.mod_eq_of_lt j.2))
    have hshift : ∑ i ∈ Finset.range (k * q + r), G (q + i) =
        ∑ i ∈ Finset.range (k * q + r), G i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg g (Fin.ext (Nat.add_mod_left q i))
    rw [hfirst, hshift]
    change (∑ j : Fin q, g j) +
        ∑ i ∈ Finset.range (k * q + r), g ⟨i % q, Nat.mod_lt i (NeZero.pos q)⟩ = _
    rw [sum_range_mod_periodic g k r hr]
    push_cast
    ring

private lemma sum_range_sub_pred_cast :
    ∀ m : ℕ, (∑ l ∈ Finset.range m, ((m - 1 - l : ℕ) : ℝ)) =
      (m : ℝ) * ((m : ℝ) - 1) / 2
  | 0 => by simp
  | m + 1 => by
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    have hshift : (∑ k ∈ Finset.range m, ((m - (k + 1) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range m, ((m - 1 - k : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      omega
    rw [hshift, sum_range_sub_pred_cast m, Nat.sub_zero]
    push_cast
    ring

/-- Exact general-length formula for the periodicity metric of a periodically extended signal
`periodicExtend q N v`: writing `M = (N + q - 1) / q`, the periodicity metric equals
`((M + 1) / 2) * ‖periodicExtend q N v‖ ^ 2` minus `((M - 1) / 2)` times the tail energy on the
incomplete final block. -/
theorem periodicityMetric_periodicExtend {q N : ℕ} [NeZero q] (hN : 1 ≤ N)
    (v : EuclideanSpace ℝ (Fin q)) :
    periodicityMetric q (periodicExtend q N v) =
      (((((N + q - 1) / q : ℕ) : ℝ) + 1) / 2) * ‖periodicExtend q N v‖ ^ 2 -
        (((((N + q - 1) / q : ℕ) : ℝ) - 1) / 2) *
          ∑ j : Fin q, if N ≤ ((N + q - 1) / q - 1) * q + j.1 then (v j) ^ 2 else 0 := by
  have hq : 1 ≤ q := NeZero.pos q
  let M : ℕ := (N + q - 1) / q
  have hM_eq : M = (N - 1) / q + 1 := by
    have hNq : N + q - 1 = (N - 1) + q := by omega
    dsimp [M]
    rw [hNq, Nat.add_div_right _ hq]
  have hM1 : 1 ≤ M := by
    rw [hM_eq]
    exact Nat.le_add_left 1 _
  let r : ℕ := N - (M - 1) * q
  have hMq_eq : (M - 1) * q = q * ((N - 1) / q) := by
    rw [hM_eq, Nat.add_sub_cancel, mul_comm]
  have hr_eq : r = (N - 1) % q + 1 := by
    have hdiv := Nat.div_add_mod (N - 1) q
    dsimp [r]
    rw [hMq_eq]
    omega
  have hr_le : r ≤ q := by
    have hmod : (N - 1) % q < q := Nat.mod_lt (N - 1) hq
    rw [hr_eq]
    omega
  have hMq_le : (M - 1) * q ≤ N - 1 := by
    rw [hMq_eq]
    exact Nat.mul_div_le (N - 1) q
  have hN_decomp : (M - 1) * q + r = N := by
    dsimp [r]
    omega
  let x := periodicExtend q N v
  let g : Fin q → ℝ := fun j ↦ (v j) ^ 2
  let S : ℝ := ∑ j : Fin q, g j
  let R : ℝ := ∑ j : Fin q, if j.1 < r then g j else 0
  let D : ℝ := ∑ j : Fin q, if N ≤ (M - 1) * q + j.1 then g j else 0
  have hSRD : S = R + D := by
    dsimp [S, R, D]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < r
    · have hnot : ¬ (N ≤ (M - 1) * q + j.1) := by
        dsimp [r] at hj
        omega
      simp [hj, hnot]
    · have hge : N ≤ (M - 1) * q + j.1 := by
        dsimp [r] at hj
        omega
      simp [hj, hge]
  have hnorm : ‖x‖ ^ 2 = ((M - 1 : ℕ) : ℝ) * S + R := by
    rw [EuclideanSpace.norm_sq_eq]
    have hfin : ∑ i : Fin N, ‖x i‖ ^ 2 =
        ∑ i ∈ Finset.range N, g ⟨i % q, Nat.mod_lt i hq⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g ⟨i % q, Nat.mod_lt i hq⟩) N]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [x, g]
    rw [hfin, ← hN_decomp]
    exact sum_range_mod_periodic g (M - 1) r hr_le
  have hx_mem_per : x ∈ periodicSubspace q N := by
    rw [periodicSubspace_def]
    exact ⟨v, rfl⟩
  have hx_per : IsPeriodicSignal q x :=
    (mem_periodicSubspace_iff x).mp hx_mem_per
  have hacf : ∀ l ∈ Finset.range M,
      acf x (l * q) = ((M - 1 - l : ℕ) : ℝ) * S + R := by
    intro l hl
    have hl_lt : l < M := Finset.mem_range.mp hl
    rw [acf_mul_of_isPeriodicSignal hx_per l]
    have hfin : (∑ j : Fin (N - l * q), (x ⟨j.1, by omega⟩) ^ 2) =
        ∑ i ∈ Finset.range (N - l * q), g ⟨i % q, Nat.mod_lt i hq⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g ⟨i % q, Nat.mod_lt i hq⟩) (N - l * q)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, g]
    have hlen : N - l * q = (M - 1 - l) * q + r := by
      have hsub : (M - 1 - l) * q = (M - 1) * q - l * q := Nat.sub_mul (M - 1) l q
      have hle_mul : l * q ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
      rw [← hN_decomp, hsub]
      omega
    rw [hfin, hlen]
    exact sum_range_mod_periodic g (M - 1 - l) r hr_le
  have hpm : periodicityMetric q x = ((M : ℝ) * ((M : ℝ) - 1) / 2) * S + (M : ℝ) * R := by
    rw [periodicityMetric_apply]
    change ∑ l ∈ Finset.range M, acf x (l * q) = _
    rw [Finset.sum_congr rfl hacf, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_range_sub_pred_cast M, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change periodicityMetric q x =
    (((M : ℝ) + 1) / 2) * ‖x‖ ^ 2 - (((M : ℝ) - 1) / 2) * D
  rw [hpm, hnorm, Nat.cast_sub hM1, Nat.cast_one, hSRD]
  ring

/-- Closed-form periodicity-metric identity on `periodicSubspace q N` when `q ∣ N`:
`periodicityMetric q x = ((N + q) / (2 * q)) * ‖x‖ ^ 2`. -/
theorem periodicityMetric_eq_of_dvd_of_mem_periodicSubspace {q N : ℕ} [NeZero q]
    (hdvd : q ∣ N) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ periodicSubspace q N) :
    periodicityMetric q x = ((N + q : ℝ) / (2 * (q : ℝ))) * ‖x‖ ^ 2 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases hN0 : N = 0
  · subst hN0
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    rw [periodicSubspace_def] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [periodicityMetric_periodicExtend hN v]
    obtain ⟨K, rfl⟩ := hdvd
    have hK_pos : 1 ≤ K := by
      by_contra hK0
      have hK_zero : K = 0 := by omega
      subst hK_zero
      omega
    have hM : (q * K + q - 1) / q = K := by
      have hrew : q * K + q - 1 = q * K + (q - 1) := by
        have hq_pos : 1 ≤ q := NeZero.pos q
        omega
      rw [hrew, Nat.mul_add_div (NeZero.pos q)]
      have hlt : (q - 1) / q = 0 := Nat.div_eq_of_lt (Nat.sub_lt (NeZero.pos q) Nat.zero_lt_one)
      omega
    rw [hM]
    have htail :
        (∑ j : Fin q, if q * K ≤ (K - 1) * q + j.1 then (v j) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      refine ite_eq_right_iff.mpr fun hge ↦ ?_
      have hlt : (K - 1) * q + j.1 < q * K := by
        calc
          (K - 1) * q + j.1 < (K - 1) * q + q := Nat.add_lt_add_left j.2 _
          _ = K * q := by
            have : (K - 1) * q + q = ((K - 1) + 1) * q := by ring
            rw [this, Nat.sub_add_cancel hK_pos]
          _ = q * K := mul_comm K q
      omega
    rw [htail, mul_zero, sub_zero]
    congr 1
    push_cast
    field_simp [hq_ne]

/-- Theorem 2, Equation (22) (`script_RSP.tex:978-983`): closed-form periodicity-metric identity
on `ramanujanSubspace q N` when `q ∣ N`:
`periodicityMetric q x = ((N + q) / (2 * q)) * ‖x‖ ^ 2`. -/
theorem periodicityMetric_eq_of_dvd {q N : ℕ} [NeZero q] (hdvd : q ∣ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ramanujanSubspace q N) :
    periodicityMetric q x = ((N + q : ℝ) / (2 * (q : ℝ))) * ‖x‖ ^ 2 :=
  periodicityMetric_eq_of_dvd_of_mem_periodicSubspace hdvd
    (ramanujanSubspace_le_periodicSubspace q N hx)

/-- Closed-form periodicity-metric identity for the orthogonal projection of any signal onto
`ramanujanSubspace q N` when `q ∣ N`. -/
theorem periodicityMetric_starProjection_eq_of_dvd {q N : ℕ} [NeZero q] (hdvd : q ∣ N)
    (x : EuclideanSpace ℝ (Fin N)) :
    periodicityMetric q ((ramanujanSubspace q N).starProjection x) =
      ((N + q : ℝ) / (2 * (q : ℝ))) * ‖(ramanujanSubspace q N).starProjection x‖ ^ 2 :=
  periodicityMetric_eq_of_dvd hdvd (Submodule.starProjection_apply_mem _ x)

/-- General-length lower bound `‖x‖ ^ 2 ≤ periodicityMetric q x` for any `q`-periodic signal
`x ∈ periodicSubspace q N`. -/
theorem norm_sq_le_periodicityMetric {q N : ℕ} [NeZero q]
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ periodicSubspace q N) :
    ‖x‖ ^ 2 ≤ periodicityMetric q x := by
  have hq : 1 ≤ q := NeZero.pos q
  by_cases hN0 : N = 0
  · subst hN0
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hM_pos : 0 < (N + q - 1) / q := Nat.div_pos (by omega : q ≤ N + q - 1) hq
    rw [periodicityMetric_apply]
    have hmem0 : 0 ∈ Finset.range ((N + q - 1) / q) := Finset.mem_range.mpr hM_pos
    calc
      ‖x‖ ^ 2 = acf x (0 * q) := by simp
      _ ≤ ∑ l ∈ Finset.range ((N + q - 1) / q), acf x (l * q) :=
        Finset.single_le_sum (fun l _ ↦ acf_mul_nonneg_of_mem_periodicSubspace hx l) hmem0

/-- General-length upper bound
`periodicityMetric q x ≤ ((((N + q - 1) / q : ℕ) + 1) / 2) * ‖x‖ ^ 2` for any `q`-periodic
signal `x ∈ periodicSubspace q N`. -/
theorem periodicityMetric_le_of_mem_periodicSubspace {q N : ℕ} [NeZero q]
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ periodicSubspace q N) :
    periodicityMetric q x ≤ (((((N + q - 1) / q : ℕ) : ℝ) + 1) / 2) * ‖x‖ ^ 2 := by
  have hq : 1 ≤ q := NeZero.pos q
  by_cases hN0 : N = 0
  · subst hN0
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    rw [periodicSubspace_def] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [periodicityMetric_periodicExtend hN v]
    have hM1 : (1 : ℝ) ≤ (((N + q - 1) / q : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (by omega : q ≤ N + q - 1) hq
    have hnonneg_sum :
        0 ≤ ∑ j : Fin q,
          if N ≤ ((N + q - 1) / q - 1) * q + j.1 then (v j) ^ 2 else 0 := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    have hnonneg :
        0 ≤ (((((N + q - 1) / q : ℕ) : ℝ) - 1) / 2) *
          ∑ j : Fin q,
            if N ≤ ((N + q - 1) / q - 1) * q + j.1 then (v j) ^ 2 else 0 :=
      mul_nonneg (by linarith) hnonneg_sum
    linarith

/-- General-length lower bound `‖x‖ ^ 2 ≤ periodicityMetric q x` on `ramanujanSubspace q N`. -/
theorem norm_sq_le_periodicityMetric_of_mem_ramanujanSubspace {q N : ℕ} [NeZero q]
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ramanujanSubspace q N) :
    ‖x‖ ^ 2 ≤ periodicityMetric q x :=
  norm_sq_le_periodicityMetric (ramanujanSubspace_le_periodicSubspace q N hx)

/-- General-length upper bound
`periodicityMetric q x ≤ ((((N + q - 1) / q : ℕ) + 1) / 2) * ‖x‖ ^ 2` on
`ramanujanSubspace q N`. -/
theorem periodicityMetric_le_of_mem_ramanujanSubspace {q N : ℕ} [NeZero q]
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ramanujanSubspace q N) :
    periodicityMetric q x ≤ (((((N + q - 1) / q : ℕ) : ℝ) + 1) / 2) * ‖x‖ ^ 2 :=
  periodicityMetric_le_of_mem_periodicSubspace (ramanujanSubspace_le_periodicSubspace q N hx)

/-- Concrete counterexample at `N = 4`, `q = 3` (`3 ∤ 4`) showing that for
`x = (1, -1, 0, 1) ∈ ramanujanSubspace 3 4`, `periodicityMetric 3 x = 4` whereas
`((4 + 3) / (2 * 3)) * ‖x‖ ^ 2 = 7 / 2`, so the divisibility hypothesis `q ∣ N` in the
closed-form energy formula cannot be omitted. -/
theorem periodicityMetric_ne_formula_when_not_dvd :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 0, 1]
    x ∈ ramanujanSubspace 3 4 ∧
      periodicityMetric 3 x = 4 ∧
      ((4 + 3 : ℝ) / (2 * (3 : ℝ))) * ‖x‖ ^ 2 = 7 / 2 ∧
      periodicityMetric 3 x ≠ ((4 + 3 : ℝ) / (2 * (3 : ℝ))) * ‖x‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 0, 1]
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 3, -1 / 3, 0]
  have hc3 : ∀ n : ℤ, ZMod.intRamanujanSum 3 n = if (3 : ℤ) ∣ n then 2 else -1 :=
    fun n ↦ by simpa using intRamanujanSum_prime Nat.prime_three n
  have hv_mem : v ∈ ramanujanSubspaceBase 3 := by
    rw [ramanujanSubspaceBase_def]
    refine ⟨u, ?_⟩
    ext i
    fin_cases i <;>
      simp [v, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, ramanujanMatrix_apply, hc3] <;>
      norm_num
  have hx_ext : periodicExtend 3 4 v = x := by
    ext i
    fin_cases i <;> simp [x, v, periodicExtend_apply]
  have hx_mem : x ∈ ramanujanSubspace 3 4 :=
    mem_ramanujanSubspace_iff.mpr ⟨v, hv_mem, hx_ext⟩
  have hnorm : ‖x‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [x]
    norm_num
  have hpm : periodicityMetric 3 x = 4 := by
    rw [← hx_ext, periodicityMetric_periodicExtend (by omega : 1 ≤ 4) v, hx_ext, hnorm,
      Fin.sum_univ_three]
    simp [v]
    norm_num
  have hform : ((4 + 3 : ℝ) / (2 * (3 : ℝ))) * ‖x‖ ^ 2 = 7 / 2 := by
    rw [hnorm]
    norm_num
  exact ⟨hx_mem, hpm, hform, by rw [hpm, hform]; norm_num⟩

/-! ### Greedy period selection and Ramanujan subspace pursuit iteration -/

/-- Canonical deterministic argmax over candidate periods in `Finset.Icc 1 Q`, selecting the
smallest period in `Finset.Icc 1 Q` that attains the maximum of `score`. -/
noncomputable def selectMaxPeriod (Q : ℕ) [NeZero Q] (score : Finset.Icc 1 Q → ℝ) : ℕ := by
  classical
  let hne : (Finset.Icc 1 Q).attach.Nonempty :=
    (Finset.nonempty_Icc.mpr (NeZero.pos Q)).attach
  let topVal : ℝ := (Finset.Icc 1 Q).attach.sup' hne score
  let maximizers : Finset ℕ :=
    ((Finset.Icc 1 Q).attach.filter fun q ↦ score q = topVal).image Subtype.val
  have hmax_ne : maximizers.Nonempty := by
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hne score
    exact ⟨q₀.1,
      Finset.mem_image.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_mem, hq₀_eq.symm⟩, rfl⟩⟩
  exact maximizers.min' hmax_ne

private lemma selectMaxPeriod_spec (Q : ℕ) [NeZero Q] (score : Finset.Icc 1 Q → ℝ) :
    ∃ qStar : Finset.Icc 1 Q,
      qStar.1 = selectMaxPeriod Q score ∧
        ∀ q : Finset.Icc 1 Q, score q ≤ score qStar := by
  classical
  let hne : (Finset.Icc 1 Q).attach.Nonempty :=
    (Finset.nonempty_Icc.mpr (NeZero.pos Q)).attach
  let topVal : ℝ := (Finset.Icc 1 Q).attach.sup' hne score
  let maximizers : Finset ℕ :=
    ((Finset.Icc 1 Q).attach.filter fun q ↦ score q = topVal).image Subtype.val
  have hmax_ne : maximizers.Nonempty := by
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hne score
    exact ⟨q₀.1,
      Finset.mem_image.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_mem, hq₀_eq.symm⟩, rfl⟩⟩
  have hmem : maximizers.min' hmax_ne ∈ maximizers := Finset.min'_mem maximizers hmax_ne
  obtain ⟨qStar, hqStar_filt, hqStar_val⟩ := Finset.mem_image.mp hmem
  have hqStar_eq : score qStar = topVal := (Finset.mem_filter.mp hqStar_filt).2
  refine ⟨qStar, hqStar_val, fun q ↦ ?_⟩
  rw [hqStar_eq]
  exact Finset.le_sup' score (Finset.mem_attach _ q)

/-- The period returned by `selectMaxPeriod Q score` lies in `Finset.Icc 1 Q`. -/
theorem selectMaxPeriod_mem (Q : ℕ) [NeZero Q] (score : Finset.Icc 1 Q → ℝ) :
    selectMaxPeriod Q score ∈ Finset.Icc 1 Q := by
  obtain ⟨qStar, hval, _⟩ := selectMaxPeriod_spec Q score
  rw [← hval]
  exact qStar.2

/-- Scoped `NeZero` instance for `selectMaxPeriod Q score`. -/
scoped instance instNeZeroSelectMaxPeriod (Q : ℕ) [NeZero Q]
    (score : Finset.Icc 1 Q → ℝ) : NeZero (selectMaxPeriod Q score) :=
  ⟨Nat.ne_of_gt (Finset.mem_Icc.mp (selectMaxPeriod_mem Q score)).1⟩

/-- Every candidate period in `Finset.Icc 1 Q` has score at most that of
`selectMaxPeriod Q score`. -/
theorem le_selectMaxPeriod (Q : ℕ) [NeZero Q] (score : Finset.Icc 1 Q → ℝ)
    (q : Finset.Icc 1 Q) :
    score q ≤ score ⟨selectMaxPeriod Q score, selectMaxPeriod_mem Q score⟩ := by
  obtain ⟨qStar, hval, hmax⟩ := selectMaxPeriod_spec Q score
  have hsub : (⟨selectMaxPeriod Q score, selectMaxPeriod_mem Q score⟩ : Finset.Icc 1 Q) =
      qStar := Subtype.ext hval.symm
  rw [hsub]
  exact hmax q

/-- Pointwise agreement of score functions on `Finset.Icc 1 Q` yields identical selected
periods. -/
theorem selectMaxPeriod_congr (Q : ℕ) [NeZero Q] {f g : Finset.Icc 1 Q → ℝ}
    (hfg : ∀ q : Finset.Icc 1 Q, f q = g q) :
    selectMaxPeriod Q f = selectMaxPeriod Q g := by
  rw [funext hfg]

/-- Canonical deterministic RSP period selector choosing `q ∈ Finset.Icc 1 Q` maximizing
`periodicityMetric q ((ramanujanSubspace q N).starProjection r)`. -/
noncomputable def rspSelectPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) : ℕ :=
  selectMaxPeriod Q fun q ↦
    periodicityMetric q.1 ((ramanujanSubspace q.1 N).starProjection r)

/-- Unapplied definition lemma for `rspSelectPeriod`. -/
theorem rspSelectPeriod_def {N : ℕ} (Q : ℕ) [NeZero Q] :
    rspSelectPeriod (N := N) Q = fun r ↦
      selectMaxPeriod Q fun q ↦
        periodicityMetric q.1 ((ramanujanSubspace q.1 N).starProjection r) := by
  rfl

/-- Evaluation of `rspSelectPeriod` via `selectMaxPeriod`. -/
theorem rspSelectPeriod_eq_selectMaxPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) :
    rspSelectPeriod Q r = selectMaxPeriod Q (fun q ↦
      periodicityMetric q.1 ((ramanujanSubspace q.1 N).starProjection r)) := by
  rfl

/-- The period selected by `rspSelectPeriod Q r` lies in `Finset.Icc 1 Q`. -/
theorem rspSelectPeriod_mem {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) :
    rspSelectPeriod Q r ∈ Finset.Icc 1 Q :=
  selectMaxPeriod_mem Q _

/-- Scoped `NeZero` instance for `rspSelectPeriod Q r`. -/
scoped instance instNeZeroRspSelectPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) : NeZero (rspSelectPeriod Q r) :=
  ⟨Nat.ne_of_gt (Finset.mem_Icc.mp (rspSelectPeriod_mem Q r)).1⟩

/-- Optimality of `rspSelectPeriod`: for every candidate period `q ∈ Finset.Icc 1 Q`, the
periodicity metric of the projection onto `ramanujanSubspace q N` is at most that of the
selected period `rspSelectPeriod Q r`. -/
theorem periodicityMetric_le_rspSelectPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (r : EuclideanSpace ℝ (Fin N)) (q : ℕ) [NeZero q] (hq : q ∈ Finset.Icc 1 Q) :
    periodicityMetric q ((ramanujanSubspace q N).starProjection r) ≤
      periodicityMetric (rspSelectPeriod Q r)
        ((ramanujanSubspace (rspSelectPeriod Q r) N).starProjection r) :=
  le_selectMaxPeriod Q
    (fun p : Finset.Icc 1 Q ↦
      periodicityMetric p.1 ((ramanujanSubspace p.1 N).starProjection r)) ⟨q, hq⟩

/-- Equation (24) (`script_RSP.tex:1061-1064`): residual signal sequence `r^k` generated by
Ramanujan subspace pursuit with maximum period `Q` starting from `r^0 = x`. -/
noncomputable def rspResidual {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x
  | k + 1 =>
    let r := rspResidual Q x k
    let q := rspSelectPeriod Q r
    r - (ramanujanSubspace q N).starProjection r

/-- Dominant period `q_k ∈ {1, ..., Q}` selected at step `k` of Ramanujan subspace pursuit. -/
noncomputable def rspPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : ℕ :=
  rspSelectPeriod Q (rspResidual Q x k)

/-- Scoped `NeZero` instance for `rspPeriod Q x k`. -/
scoped instance instNeZeroRspPeriod {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : NeZero (rspPeriod Q x k) :=
  instNeZeroRspSelectPeriod Q (rspResidual Q x k)

/-- Periodic component `x_{q_k} = Proj_{S_{q_k}}(r^k)` extracted at step `k` of Ramanujan
subspace pursuit. -/
noncomputable def rspComponent {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (ramanujanSubspace (rspPeriod Q x k) N).starProjection (rspResidual Q x k)

/-- Initial residual identity `rspResidual Q x 0 = x`. -/
@[simp]
theorem rspResidual_zero {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) :
    rspResidual Q x 0 = x := by
  rfl

/-- Unapplied definition lemma for `rspPeriod`. -/
theorem rspPeriod_def {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) :
    rspPeriod Q x = fun k ↦ rspSelectPeriod Q (rspResidual Q x k) := by
  rfl

/-- Evaluation formula for `rspPeriod`. -/
theorem rspPeriod_apply {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    rspPeriod Q x k = rspSelectPeriod Q (rspResidual Q x k) := by
  rfl

/-- Every selected RSP period `rspPeriod Q x k` belongs to `Finset.Icc 1 Q`. -/
theorem rspPeriod_mem {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    rspPeriod Q x k ∈ Finset.Icc 1 Q :=
  rspSelectPeriod_mem Q (rspResidual Q x k)

/-- Unapplied definition lemma for `rspComponent`. -/
theorem rspComponent_def {N : ℕ} (Q : ℕ) [NeZero Q] (x : EuclideanSpace ℝ (Fin N)) :
    rspComponent Q x = fun k ↦
      (ramanujanSubspace (rspPeriod Q x k) N).starProjection (rspResidual Q x k) := by
  rfl

/-- Evaluation formula for `rspComponent`. -/
theorem rspComponent_apply {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    rspComponent Q x k =
      (ramanujanSubspace (rspPeriod Q x k) N).starProjection (rspResidual Q x k) := by
  rfl

/-- Every extracted RSP component lies in its selected Ramanujan subspace. -/
theorem rspComponent_mem {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    rspComponent Q x k ∈ ramanujanSubspace (rspPeriod Q x k) N := by
  rw [rspComponent_apply]
  exact Submodule.starProjection_apply_mem _ _

/-- Step recurrence `rspResidual Q x (k + 1) = rspResidual Q x k - rspComponent Q x k`. -/
@[simp]
theorem rspResidual_succ {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    rspResidual Q x (k + 1) = rspResidual Q x k - rspComponent Q x k := by
  rfl

/-! ### Step orthogonality, finite partial sums, and exponential convergence -/

/-- At each RSP step, the updated residual `rspResidual Q x (k + 1)` is orthogonal to the
extracted periodic component `rspComponent Q x k`. -/
theorem inner_rspResidual_succ_rspComponent {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    ⟪rspResidual Q x (k + 1), rspComponent Q x k⟫_ℝ = 0 := by
  rw [rspResidual_succ, rspComponent_apply]
  have horth :
      rspResidual Q x k -
          (ramanujanSubspace (rspPeriod Q x k) N).starProjection (rspResidual Q x k) ∈
        (ramanujanSubspace (rspPeriod Q x k) N)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have hmem :
      (ramanujanSubspace (rspPeriod Q x k) N).starProjection (rspResidual Q x k) ∈
        ramanujanSubspace (rspPeriod Q x k) N :=
    Submodule.starProjection_apply_mem _ _
  exact Submodule.inner_left_of_mem_orthogonal hmem horth

/-- Equation (26) (`script_RSP.tex:1071-1073`): step energy conservation
`‖r^{k+1}‖ ^ 2 = ‖r^k‖ ^ 2 - ‖x_{q_k}‖ ^ 2` for Ramanujan subspace pursuit. -/
theorem rspResidual_norm_sq_succ {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    ‖rspResidual Q x (k + 1)‖ ^ 2 =
      ‖rspResidual Q x k‖ ^ 2 - ‖rspComponent Q x k‖ ^ 2 := by
  have hdecomp : rspResidual Q x k = rspResidual Q x (k + 1) + rspComponent Q x k := by
    rw [rspResidual_succ]
    abel
  have hpyth : ‖rspResidual Q x k‖ ^ 2 =
      ‖rspResidual Q x (k + 1)‖ ^ 2 + ‖rspComponent Q x k‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, inner_rspResidual_succ_rspComponent, mul_zero, add_zero]
  linarith

/-- Finite telescoping signal decomposition
`x = (∑ k ∈ Finset.range K, rspComponent Q x k) + rspResidual Q x K`. -/
theorem rsp_partial_sum {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (K : ℕ) :
    x = (∑ k ∈ Finset.range K, rspComponent Q x k) + rspResidual Q x K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, rspResidual_succ]
    conv_lhs => rw [ih]
    abel

/-- Finite telescoping energy conservation
`‖x‖ ^ 2 = (∑ k ∈ Finset.range K, ‖rspComponent Q x k‖ ^ 2) + ‖rspResidual Q x K‖ ^ 2`. -/
theorem rsp_energy_partial_sum {N : ℕ} (Q : ℕ) [NeZero Q]
    (x : EuclideanSpace ℝ (Fin N)) (K : ℕ) :
    ‖x‖ ^ 2 = (∑ k ∈ Finset.range K, ‖rspComponent Q x k‖ ^ 2) + ‖rspResidual Q x K‖ ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, rspResidual_norm_sq_succ, ih]
    ring

/-- Equations (33) and (40) (`script_RSP.tex:1114-1148`): uniform positive lower bound on the
periodicity-weight ratio `((N + q) * q') / ((N + q') * q) ≥ (N / Q + 1) / (N + 1)` across
candidate periods `q, q' ∈ Finset.Icc 1 Q`. -/
theorem periodicityRatio_ge_alpha {N Q q q' : ℕ} (hq : q ∈ Finset.Icc 1 Q)
    (hq' : q' ∈ Finset.Icc 1 Q) :
    ((N : ℝ) / (Q : ℝ) + 1) / ((N : ℝ) + 1) ≤
      (((N + q : ℝ) * (q' : ℝ)) / (((N + q' : ℝ) * (q : ℝ)))) := by
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hq'1, _⟩ := Finset.mem_Icc.mp hq'
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'1
  have hqQ_real : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
  have hq'1_real : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hnum : (N : ℝ) / (Q : ℝ) + 1 ≤ (N : ℝ) / (q : ℝ) + 1 := by
    linarith [div_le_div_of_nonneg_left hN_nonneg hq_pos hqQ_real]
  have hden : (N : ℝ) / (q' : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    linarith [div_le_self hN_nonneg hq'1_real]
  have hrhs :
      ((N : ℝ) / (q : ℝ) + 1) / ((N : ℝ) / (q' : ℝ) + 1) =
        (((N + q : ℝ) * (q' : ℝ)) / (((N + q' : ℝ) * (q : ℝ)))) := by
    field_simp [hq_pos.ne', hq'_pos.ne']
  rw [← hrhs]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

private lemma ceil_div_le_self {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) :
    (N + q - 1) / q ≤ N := by
  have hNq : N + q - 1 = (N - 1) + q := by omega
  rw [hNq, Nat.add_div_right _ hq]
  have hle : (N - 1) / q ≤ N - 1 := Nat.div_le_self (N - 1) q
  omega

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) :
    ∀ k : ℕ, Real.sqrt (a ^ k) = Real.sqrt a ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Real.sqrt_mul (pow_nonneg ha k), sqrt_pow_eq ha k, pow_succ]

/-- **Exponential convergence of Ramanujan subspace pursuit** (Theorem 3, Equations (39) and (44),
`script_RSP.tex:1086-1101`, `1141-1164`): whenever the cumulative totient dimension satisfies
`N ≤ totientSum Q`, there exists a constant `μ ∈ (0, 1]` (depending only on `N` and `Q`) such that
`‖rspResidual Q x k‖ ^ 2 ≤ (1 - μ) ^ k * ‖x‖ ^ 2` for every signal `x` and iteration `k`. -/
theorem rsp_exponential_convergence {N Q : ℕ} [NeZero Q] (hPhi : N ≤ totientSum Q) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
      ∀ (x : EuclideanSpace ℝ (Fin N)) (k : ℕ),
        ‖rspResidual Q x k‖ ^ 2 ≤ (1 - μ) ^ k * ‖x‖ ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨1, zero_lt_one, le_rfl, fun x k ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hr0 : rspResidual Q x k = 0 := Subsingleton.elim _ 0
    rw [hr0, hx0]
    simp
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    obtain ⟨c, hc_pos, hc_bound⟩ :=
      exists_max_starProjection_norm_sq_pos_of_totient_sum_ge hN hPhi
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let μ : ℝ := min 1 ((2 * c) / ((N : ℝ) + 1))
    have hμ_pos : 0 < μ := lt_min zero_lt_one (div_pos (by linarith) hN1_pos)
    have hμ_le_one : μ ≤ 1 := min_le_left _ _
    have hμ_le_ratio : μ ≤ (2 * c) / ((N : ℝ) + 1) := min_le_right _ _
    refine ⟨μ, hμ_pos, hμ_le_one, fun x k ↦ ?_⟩
    have hstep : ∀ m : ℕ,
        ‖rspResidual Q x (m + 1)‖ ^ 2 ≤ (1 - μ) * ‖rspResidual Q x m‖ ^ 2 := by
      intro m
      let r := rspResidual Q x m
      let qStar := rspPeriod Q x m
      have hqStar_pos : 1 ≤ qStar := (Finset.mem_Icc.mp (rspPeriod_mem Q x m)).1
      have hceil_le : (((N + qStar - 1) / qStar : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast ceil_div_le_self hN hqStar_pos
      have hpm_upper :
          periodicityMetric qStar (rspComponent Q x m) ≤
            (((N : ℝ) + 1) / 2) * ‖rspComponent Q x m‖ ^ 2 := by
        have h1 :
            periodicityMetric qStar (rspComponent Q x m) ≤
              (((((N + qStar - 1) / qStar : ℕ) : ℝ) + 1) / 2) *
                ‖rspComponent Q x m‖ ^ 2 :=
          periodicityMetric_le_of_mem_ramanujanSubspace (rspComponent_mem Q x m)
        have h2 : (((((N + qStar - 1) / qStar : ℕ) : ℝ) + 1) / 2) ≤ ((N : ℝ) + 1) / 2 := by
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      have hmax_le :
          (Finset.Icc 1 Q).attach.sup'
              (nonempty_Icc_of_one_le_of_le_totientSum hN hPhi).attach
              (fun q ↦ ‖(ramanujanSubspace q.1 N).starProjection r‖ ^ 2) ≤
            (((N : ℝ) + 1) / 2) * ‖rspComponent Q x m‖ ^ 2 := by
        refine Finset.sup'_le _ _ fun q _ ↦ ?_
        have hlow : ‖(ramanujanSubspace q.1 N).starProjection r‖ ^ 2 ≤
            periodicityMetric q.1 ((ramanujanSubspace q.1 N).starProjection r) :=
          norm_sq_le_periodicityMetric_of_mem_ramanujanSubspace
            (Submodule.starProjection_apply_mem _ r)
        have hopt :
            periodicityMetric q.1 ((ramanujanSubspace q.1 N).starProjection r) ≤
              periodicityMetric qStar (rspComponent Q x m) := by
          rw [rspComponent_apply]
          exact periodicityMetric_le_rspSelectPeriod Q r q.1 q.2
        exact (hlow.trans hopt).trans hpm_upper
      have hc_le : c * ‖r‖ ^ 2 ≤ (((N : ℝ) + 1) / 2) * ‖rspComponent Q x m‖ ^ 2 :=
        (hc_bound r).trans hmax_le
      have hcomp_lower : μ * ‖r‖ ^ 2 ≤ ‖rspComponent Q x m‖ ^ 2 := by
        have hdiv_le : ((2 * c) / ((N : ℝ) + 1)) * ‖r‖ ^ 2 ≤ ‖rspComponent Q x m‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hN1_pos]
          linarith
        exact (mul_le_mul_of_nonneg_right hμ_le_ratio (sq_nonneg _)).trans hdiv_le
      rw [rspResidual_norm_sq_succ]
      change ‖r‖ ^ 2 - ‖rspComponent Q x m‖ ^ 2 ≤ (1 - μ) * ‖r‖ ^ 2
      linarith
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖rspResidual Q x (k + 1)‖ ^ 2 ≤ (1 - μ) * ‖rspResidual Q x k‖ ^ 2 := hstep k
        _ ≤ (1 - μ) * ((1 - μ) ^ k * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - μ) ^ (k + 1) * ‖x‖ ^ 2 := by rw [pow_succ']; ring

/-- Under the spanning condition `N ≤ totientSum Q`, the RSP residual converges to `0` as
`k → ∞`. -/
theorem rspResidual_tendsto_zero {N Q : ℕ} [NeZero Q] (hPhi : N ≤ totientSum Q)
    (x : EuclideanSpace ℝ (Fin N)) :
    Filter.Tendsto (fun k ↦ rspResidual Q x k) Filter.atTop (nhds 0) := by
  obtain ⟨μ, hμ_pos, hμ_le, hbound⟩ := rsp_exponential_convergence (Q := Q) hPhi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let ρ : ℝ := Real.sqrt (1 - μ)
  have h1μ_nonneg : 0 ≤ 1 - μ := by linarith
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt_one : ρ < 1 := by
    calc
      ρ = Real.sqrt (1 - μ) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1μ_nonneg (by linarith)
      _ = 1 := Real.sqrt_one
  have hnorm_le : ∀ k : ℕ, ‖rspResidual Q x k‖ ≤ ρ ^ k * ‖x‖ := by
    intro k
    have hsq := hbound x k
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (pow_nonneg h1μ_nonneg k),
      sqrt_pow_eq h1μ_nonneg k, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  have htend_upper : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * ‖x‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).mul_const ‖x‖
  exact squeeze_zero (fun k ↦ norm_nonneg _) hnorm_le htend_upper

/-- Theorem 3, Equations (30)–(31) (`script_RSP.tex:1086-1101`): under `N ≤ totientSum Q`, the
sequence of extracted periodic components `rspComponent Q x` is unconditionally summable to
`x`. -/
theorem rsp_hasSum {N Q : ℕ} [NeZero Q] (hPhi : N ≤ totientSum Q)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun k ↦ rspComponent Q x k) x := by
  obtain ⟨μ, hμ_pos, hμ_le, hbound⟩ := rsp_exponential_convergence (Q := Q) hPhi
  let ρ : ℝ := Real.sqrt (1 - μ)
  have h1μ_nonneg : 0 ≤ 1 - μ := by linarith
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt_one : ρ < 1 := by
    calc
      ρ = Real.sqrt (1 - μ) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1μ_nonneg (by linarith)
      _ = 1 := Real.sqrt_one
  have hcomp_le : ∀ k : ℕ, ‖rspComponent Q x k‖ ≤ ρ ^ k * ‖x‖ := by
    intro k
    have hsq_comp : ‖rspComponent Q x k‖ ^ 2 ≤ ‖rspResidual Q x k‖ ^ 2 := by
      have hsucc := rspResidual_norm_sq_succ Q x k
      have hnonneg : 0 ≤ ‖rspResidual Q x (k + 1)‖ ^ 2 := sq_nonneg _
      linarith
    have hsq : ‖rspComponent Q x k‖ ^ 2 ≤ (1 - μ) ^ k * ‖x‖ ^ 2 :=
      hsq_comp.trans (hbound x k)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (pow_nonneg h1μ_nonneg k),
      sqrt_pow_eq h1μ_nonneg k, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  have hsum_norm : Summable (fun k ↦ ‖rspComponent Q x k‖) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_right ‖x‖)
      fun k ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hcomp_le k
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have hsub : (fun K ↦ ∑ k ∈ Finset.range K, rspComponent Q x k) =
      fun K ↦ x - rspResidual Q x K := by
    funext K
    exact eq_sub_of_add_eq (rsp_partial_sum Q x K).symm
  rw [hsub]
  simpa using tendsto_const_nhds.sub (rspResidual_tendsto_zero hPhi x)

/-- Infinite periodic signal decomposition (`x = ∑' k, rspComponent Q x k`) under the spanning
condition `N ≤ totientSum Q`. -/
theorem rsp_tendsto_tsum {N Q : ℕ} [NeZero Q] (hPhi : N ≤ totientSum Q)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun k ↦ rspComponent Q x k) x ∧ ∑' k, rspComponent Q x k = x := by
  have h := rsp_hasSum hPhi x
  exact ⟨h, h.tsum_eq⟩

/-- Theorem 3, Equation (31) (`script_RSP.tex:1098-1101`): under `N ≤ totientSum Q`, the squared
norms `‖rspComponent Q x k‖ ^ 2` sum unconditionally to the signal energy `‖x‖ ^ 2`. -/
theorem rsp_energy_hasSum {N Q : ℕ} [NeZero Q] (hPhi : N ≤ totientSum Q)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun k ↦ ‖rspComponent Q x k‖ ^ 2) (‖x‖ ^ 2) := by
  obtain ⟨μ, hμ_pos, hμ_le, hbound⟩ := rsp_exponential_convergence (Q := Q) hPhi
  have h1μ_nonneg : 0 ≤ 1 - μ := by linarith
  have h1μ_lt_one : 1 - μ < 1 := by linarith
  have hsq_le : ∀ k : ℕ, ‖rspComponent Q x k‖ ^ 2 ≤ (1 - μ) ^ k * ‖x‖ ^ 2 := by
    intro k
    have hsucc := rspResidual_norm_sq_succ Q x k
    have hnonneg : 0 ≤ ‖rspResidual Q x (k + 1)‖ ^ 2 := sq_nonneg _
    exact (by linarith : ‖rspComponent Q x k‖ ^ 2 ≤ ‖rspResidual Q x k‖ ^ 2).trans (hbound x k)
  have hsum_norm : Summable (fun k ↦ ‖‖rspComponent Q x k‖ ^ 2‖) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one h1μ_nonneg h1μ_lt_one).mul_right (‖x‖ ^ 2)) fun k ↦ ?_
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq_le k
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have hsub : (fun K ↦ ∑ k ∈ Finset.range K, ‖rspComponent Q x k‖ ^ 2) =
      fun K ↦ ‖x‖ ^ 2 - ‖rspResidual Q x K‖ ^ 2 := by
    funext K
    linarith [rsp_energy_partial_sum Q x K]
  rw [hsub]
  have hres_sq :
      Filter.Tendsto (fun K ↦ ‖rspResidual Q x K‖ ^ 2) Filter.atTop (nhds 0) := by
    have htend := (rspResidual_tendsto_zero hPhi x).norm.pow 2
    simpa using htend
  simpa using tendsto_const_nhds.sub hres_sq

/-- Infinite periodic energy conservation (`‖x‖ ^ 2 = ∑' k, ‖rspComponent Q x k‖ ^ 2`) under the
spanning condition `N ≤ totientSum Q`. -/
theorem rsp_energy_tsum {N Q : ℕ} [NeZero Q] (hPhi : N ≤ totientSum Q)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasSum (fun k ↦ ‖rspComponent Q x k‖ ^ 2) (‖x‖ ^ 2) ∧
      ∑' k, ‖rspComponent Q x k‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := rsp_energy_hasSum hPhi x
  exact ⟨h, h.tsum_eq⟩

end Papers.arxiv_1512_08112
