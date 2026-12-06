module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Babai, "Graph Isomorphism in
   Quasipolynomial Time", arXiv:1512.03547 (v2), https://arxiv.org/abs/1512.03547. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Colored Partitions and a Binomial Inequality

Lemma `lem:effect-on-tuples`, Claim `claim:binom`, Proposition `prop:binom-ineq` and Corollary
`cor:binom-ineq` (`main.tex:2800–2919`) of Babai, *Graph Isomorphism in Quasipolynomial Time*.

All inequalities are stated over `ℕ` with denominators cleared: `x ≤ (2/3) y` is `3 x ≤ 2 y`.

Lemma `lem:effect-on-tuples` concerns the coloring of `Φ = (Γ choose t)`, `|Γ| = m`, induced by a
partition `Γ = Δ₁ ⊔ ⋯ ⊔ Δ_k`: the color of `T` is the vector `(|T ∩ Δ_i|)_i`. The color class of
the vector `(t_i)` has `∏ (|Δ_i| choose t_i)` elements, and the classes `(Δ_i choose t)` are those
whose vector has a single nonzero entry. We formalize the lemma at the level of these class
sizes. Part (a) needs the hypothesis `t ≤ m / 2`, which the source omits
(`lem_effect_on_tuples_a_counterexample`); it is the standing hypothesis of
`prop:binom-ineq`, through which the source proves (a).

## Main declarations

- `claim_binom`: `C(n, k)² ≤ 4 C(n, k - 1) C(n, k + 1)` for `1 ≤ k ≤ n - 1`.
- `prop_binom_ineq`: `C(m₁, t₁) C(m₂, t₂) ≤ (2/3) C(m, t)` for `t_i ≥ 1`, `t ≤ m / 2`.
- `cor_binom_ineq`: `C(m, t)^r ≤ (2/3)^(r-1) C(m r, t r)` for `r, t ≥ 1`, `m ≥ 2 t`.
- `lem_effect_on_tuples_a`, `lem_effect_on_tuples_a_unique`, `lem_effect_on_tuples_b`.
-/

public section

open Finset

namespace Papers.arxiv_1512_03547

/-- **Claim `claim:binom`.** For `1 ≤ k ≤ n - 1`, `C(n, k)² ≤ 4 C(n, k - 1) C(n, k + 1)`. -/
theorem claim_binom {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    n.choose k ^ 2 ≤ 4 * n.choose (k - 1) * n.choose (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, n = j + 2 + N := ⟨n - j - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : n.choose (j + 1) * (j + 1) = n.choose j * (N + 2) := by
    rw [Nat.choose_succ_right_eq, show n - j = N + 2 by omega]
  have h2 : n.choose (j + 1 + 1) * (j + 2) = n.choose (j + 1) * (N + 1) := by
    rw [Nat.choose_succ_right_eq, show n - (j + 1) = N + 1 by omega]
  refine Nat.le_of_mul_le_mul_right (c := (N + 2) * (j + 2)) ?_ (by positivity)
  calc n.choose (j + 1) ^ 2 * ((N + 2) * (j + 2))
        ≤ n.choose (j + 1) ^ 2 * (4 * (j + 1) * (N + 1)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = 4 * (n.choose (j + 1) * (j + 1)) * (n.choose (j + 1) * (N + 1)) := by ring
    _ = 4 * (n.choose j * (N + 2)) * (n.choose (j + 1 + 1) * (j + 2)) := by rw [h1, h2]
    _ = 4 * n.choose j * n.choose (j + 1 + 1) * ((N + 2) * (j + 2)) := by ring

/-- Binomial coefficients increase up to the middle: `C(N, a) ≤ C(N, b)` for `a ≤ b ≤ N / 2`. -/
theorem choose_le_choose_of_le_half {N a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ N) :
    N.choose a ≤ N.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `C(a, b) C(c, d) ≤ C(a + c, b + d)`: one term of Vandermonde's identity. -/
theorem choose_mul_choose_le (a b c d : ℕ) : a.choose b * c.choose d ≤ (a + c).choose (b + d) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ ↦ a.choose ij.1 * c.choose ij.2)
    (fun _ _ ↦ Nat.zero_le _) (show (b, d) ∈ antidiagonal (b + d) from mem_antidiagonal.mpr rfl)

/-- The boundary case `t₁ ≥ m₁` of `prop_binom_ineq`. -/
theorem binom_ineq_boundary {m₁ m₂ t₁ t₂ : ℕ} (ht : 2 * (t₁ + t₂) ≤ m₁ + m₂) (h1 : 1 ≤ t₁)
    (h2 : 1 ≤ t₂) (hm : m₁ ≤ t₁) :
    3 * (m₁.choose t₁ * m₂.choose t₂) ≤ 2 * (m₁ + m₂).choose (t₁ + t₂) := by
  rcases hm.lt_or_eq with hlt | heq
  · simp [Nat.choose_eq_zero_of_lt hlt]
  subst heq
  rw [Nat.choose_self, one_mul]
  obtain ⟨m, hm⟩ : ∃ m, m = m₁ + m₂ := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = m₁ + t₂ := ⟨_, rfl⟩
  rw [← hm, ← ht']
  -- `C(m₂, t₂) ≤ C(m - 1, t₂) ≤ C(m - 1, t - 1) = (t / m) C(m, t) ≤ C(m, t) / 2`
  have hA : m₂.choose t₂ ≤ (m - 1).choose t₂ := Nat.choose_le_choose _ (by omega)
  have hB : (m - 1).choose t₂ ≤ (m - 1).choose (t - 1) :=
    choose_le_choose_of_le_half (by omega) (by omega)
  have hC : m * (m - 1).choose (t - 1) = m.choose t * t := by
    have := Nat.add_one_mul_choose_eq (m - 1) (t - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
  have hD : 2 * (m - 1).choose (t - 1) ≤ m.choose t := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
    have h2t : 2 * t ≤ m := by omega
    calc m * (2 * (m - 1).choose (t - 1)) = 2 * (m * (m - 1).choose (t - 1)) := by ring
      _ = 2 * t * m.choose t := by rw [hC]; ring
      _ ≤ m * m.choose t := Nat.mul_le_mul_right _ h2t
  omega

/-- **Proposition `prop:binom-ineq`.** Let `m = m₁ + m₂` and `t = t₁ + t₂` with `t ≤ m / 2` and
`t₁, t₂ ≥ 1`. Then `C(m₁, t₁) C(m₂, t₂) ≤ (2/3) C(m, t)`. -/
theorem prop_binom_ineq {m₁ m₂ t₁ t₂ : ℕ} (ht : 2 * (t₁ + t₂) ≤ m₁ + m₂) (h1 : 1 ≤ t₁)
    (h2 : 1 ≤ t₂) : 3 * (m₁.choose t₁ * m₂.choose t₂) ≤ 2 * (m₁ + m₂).choose (t₁ + t₂) := by
  by_cases hm₁ : m₁ ≤ t₁
  · exact binom_ineq_boundary ht h1 h2 hm₁
  by_cases hm₂ : m₂ ≤ t₂
  · have := binom_ineq_boundary (m₁ := m₂) (m₂ := m₁) (t₁ := t₂) (t₂ := t₁) (by omega) h2 h1 hm₂
    rwa [mul_comm (m₂.choose t₂), add_comm m₂, add_comm t₂] at this
  -- the main case `1 ≤ t_i ≤ m_i - 1`
  set a₀ := m₁.choose (t₁ - 1) * m₂.choose (t₂ + 1)
  set a₁ := m₁.choose t₁ * m₂.choose t₂
  set a₂ := m₁.choose (t₁ + 1) * m₂.choose (t₂ - 1)
  have c1 := claim_binom (n := m₁) h1 (by omega)
  have c2 := claim_binom (n := m₂) h2 (by omega)
  have hsq : a₁ ^ 2 ≤ 16 * a₀ * a₂ := by
    calc a₁ ^ 2 = m₁.choose t₁ ^ 2 * m₂.choose t₂ ^ 2 := by ring
      _ ≤ (4 * m₁.choose (t₁ - 1) * m₁.choose (t₁ + 1)) *
          (4 * m₂.choose (t₂ - 1) * m₂.choose (t₂ + 1)) := Nat.mul_le_mul c1 c2
      _ = 16 * a₀ * a₂ := by ring
  have hlin : a₁ ≤ 2 * (a₀ + a₂) := by
    by_contra! hc
    nlinarith [sq_nonneg ((a₀ : ℤ) - a₂)]
  have hsum : a₀ + a₁ + a₂ ≤ (m₁ + m₂).choose (t₁ + t₂) := by
    rw [Nat.add_choose_eq]
    have hsub : ({(t₁ - 1, t₂ + 1), (t₁, t₂), (t₁ + 1, t₂ - 1)} : Finset (ℕ × ℕ)) ⊆
        antidiagonal (t₁ + t₂) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rw [mem_antidiagonal]
      rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    ring
  omega

/-- The induction step of `cor_binom_ineq`, in the form `3^s C(m,t)^(s+1) ≤ 2^s C(m(s+1),t(s+1))`.
-/
theorem cor_binom_ineq_aux {m t : ℕ} (ht : 1 ≤ t) (hm : 2 * t ≤ m) (s : ℕ) :
    3 ^ s * m.choose t ^ (s + 1) ≤ 2 ^ s * (m * (s + 1)).choose (t * (s + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hp := prop_binom_ineq (m₁ := m * (s + 1)) (m₂ := m) (t₁ := t * (s + 1)) (t₂ := t)
      (by nlinarith) (by nlinarith) ht
    have e1 : m * (s + 1) + m = m * (s + 1 + 1) := by ring
    have e2 : t * (s + 1) + t = t * (s + 1 + 1) := by ring
    rw [e1, e2] at hp
    calc 3 ^ (s + 1) * m.choose t ^ (s + 1 + 1)
        = 3 * ((3 ^ s * m.choose t ^ (s + 1)) * m.choose t) := by ring
      _ ≤ 3 * ((2 ^ s * (m * (s + 1)).choose (t * (s + 1))) * m.choose t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ = 2 ^ s * (3 * ((m * (s + 1)).choose (t * (s + 1)) * m.choose t)) := by ring
      _ ≤ 2 ^ s * (2 * (m * (s + 1 + 1)).choose (t * (s + 1 + 1))) :=
          Nat.mul_le_mul_left _ hp
      _ = 2 ^ (s + 1) * (m * (s + 1 + 1)).choose (t * (s + 1 + 1)) := by ring

/-- **Corollary `cor:binom-ineq`.** For `r ≥ 1`, `t ≥ 1` and `m ≥ 2 t`,
`C(m, t)^r ≤ (2/3)^(r - 1) C(m r, t r)`. -/
theorem cor_binom_ineq {m t r : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 2 * t ≤ m) :
    3 ^ (r - 1) * m.choose t ^ r ≤ 2 ^ (r - 1) * (m * r).choose (t * r) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simpa using cor_binom_ineq_aux ht hm s

/-- A product of binomial coefficients is at most the binomial coefficient of the sums. -/
theorem prod_choose_le_choose_sum {ι : Type*} (s : Finset ι) (m t : ι → ℕ) :
    ∏ l ∈ s, (m l).choose (t l) ≤ (∑ l ∈ s, m l).choose (∑ l ∈ s, t l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (choose_mul_choose_le _ _ _ _)

/-- **Lemma `lem:effect-on-tuples` (a) (with `t ≤ m / 2`).** Let `Γ = Δ₁ ⊔ ⋯ ⊔ Δ_k` with
`|Δ_l| = m l`, and let `(t l)_l` be a color of `(Γ choose t)`, `t = ∑ t l ≤ |Γ| / 2`, with at
least two nonzero entries (i.e. the class is not one of the sets `(Δ_i choose t)`). Then the
class has at most `(2/3) |Φ|` elements. -/
theorem lem_effect_on_tuples_a {k : ℕ} (m t : Fin k → ℕ) (ht : 2 * ∑ l, t l ≤ ∑ l, m l)
    {i j : Fin k} (hij : i ≠ j) (hi : 1 ≤ t i) (hj : 1 ≤ t j) :
    3 * ∏ l, (m l).choose (t l) ≤ 2 * (∑ l, m l).choose (∑ l, t l) := by
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hT : 1 ≤ ∑ l ∈ univ.erase i, t l :=
    hj.trans (single_le_sum (fun _ _ ↦ Nat.zero_le _) hj')
  rw [← mul_prod_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i)]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)] at ht
  calc 3 * ((m i).choose (t i) * ∏ l ∈ univ.erase i, (m l).choose (t l))
      ≤ 3 * ((m i).choose (t i) *
          (∑ l ∈ univ.erase i, m l).choose (∑ l ∈ univ.erase i, t l)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prod_choose_le_choose_sum _ _ _))
    _ ≤ _ := prop_binom_ineq ht hi hT

/-- **Lemma `lem:effect-on-tuples` (a), the exceptional class is unique.** For `t ≥ 1`, at most
one of the sets `(Δ_i choose t)` has more than `(2/3) |Φ|` elements. -/
theorem lem_effect_on_tuples_a_unique {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    {i j : Fin k} (hij : i ≠ j) :
    3 * (m i).choose t ≤ 2 * (∑ l, m l).choose t ∨
      3 * (m j).choose t ≤ 2 * (∑ l, m l).choose t := by
  have hsum : (m i).choose t + (m j).choose t ≤ (∑ l, m l).choose t := by
    have h1 : (m i + m j).choose t ≤ (∑ l, m l).choose t := by
      apply Nat.choose_le_choose
      rw [← sum_pair hij]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    refine le_trans ?_ h1
    rw [Nat.add_choose_eq]
    have hsub : ({(t, 0), (0, t)} : Finset (ℕ × ℕ)) ⊆ antidiagonal t := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
    rw [sum_insert (by simp; omega), sum_singleton]
    simp [Nat.choose_zero_right]
  omega

/-- **Lemma `lem:effect-on-tuples` (b).** `|(Δ choose t)| / |(Γ choose t)| ≤ (|Δ| / |Γ|)^t`,
i.e. `C(d, t) m^t ≤ d^t C(m, t)` for `d ≤ m`. -/
theorem lem_effect_on_tuples_b {d m : ℕ} (hdm : d ≤ m) (t : ℕ) :
    d.choose t * m ^ t ≤ d ^ t * m.choose t := by
  have key : d.descFactorial t * m ^ t ≤ d ^ t * m.descFactorial t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hstep : (d - t) * m ≤ d * (m - t) := by
        rcases le_or_gt t d with htd | htd
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le htd
          obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hdm
          rw [Nat.add_sub_cancel_left, show t + a + b - t = a + b by omega]
          nlinarith
        · simp [Nat.sub_eq_zero_of_le htd.le]
      calc (d - t) * d.descFactorial t * (m ^ t * m)
          = ((d - t) * m) * (d.descFactorial t * m ^ t) := by ring
        _ ≤ (d * (m - t)) * (d ^ t * m.descFactorial t) := Nat.mul_le_mul hstep ih
        _ = d ^ t * d * ((m - t) * m.descFactorial t) := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at key
  refine Nat.le_of_mul_le_mul_left (?_ : t.factorial * _ ≤ t.factorial * _)
    (Nat.factorial_pos t)
  calc t.factorial * (d.choose t * m ^ t) = t.factorial * d.choose t * m ^ t := by ring
    _ ≤ d ^ t * (t.factorial * m.choose t) := key
    _ = t.factorial * (d ^ t * m.choose t) := by ring

/-- **Lemma `lem:effect-on-tuples` (a) fails without `t ≤ m / 2`.** Take `|Δ₁| = 3`,
`|Δ₂| = 1` and `t = 3`: the class `(2, 1)` has `3` of the `4` elements of `(Γ choose 3)`, and
`3 > (2/3) · 4`, although it is not one of the sets `(Δ_i choose 3)`. -/
theorem lem_effect_on_tuples_a_counterexample :
    let m : Fin 2 → ℕ := ![3, 1]
    let t : Fin 2 → ℕ := ![2, 1]
    (0 : Fin 2) ≠ 1 ∧ 1 ≤ t 0 ∧ 1 ≤ t 1 ∧
      ¬3 * ∏ l, (m l).choose (t l) ≤ 2 * (∑ l, m l).choose (∑ l, t l) := by
  decide

end Papers.arxiv_1512_03547
