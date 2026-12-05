module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, Jennifer H. Watkins,
   "Quantum Walks with Gremlin", arXiv:1511.06278, https://arxiv.org/abs/1511.06278. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1511_06278.CoinsAndShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Classical and Quantum Walks on the Line Graph

This module formalizes Sections 3.1–3.3 of Rodriguez and Watkins, *Quantum Walks with Gremlin*
(`arXiv:1511.06278`, `main.tex`, lines 241–514), including exact
verifications of Tables 1–4 and a complete mathematical analysis of the balanced $Y$-coin walk in
Section 3.3.

## Main definitions

- `Papers.arxiv_1511_06278.classicalBulkStep`, `classicalWalk`, `classicalProb`: Gremlin
  frequentist bulking walk and normalized classical simple random walk on $\mathbb{Z}$
  (`main.tex:256-298`).
- `Papers.arxiv_1511_06278.lineWalkStep`, `lineWalkStepInv`, `lineWalk`, `lineWalkProb`:
  unbounded 1D coined quantum walk, reverse traversal, and Born vertex probability distribution on
  $\mathbb{Z}$ (`main.tex:229, 340-391, 419-437`).
- `Papers.arxiv_1511_06278.leftSpin`, `symSpin`, `hadamardSymSpin`, `localizedInit`: initial
  classical/superposition spin vectors localized at the origin (`main.tex:336, 481`).
- `Papers.arxiv_1511_06278.gaugeTransform` and `reflectState`: unitary diagonal phase gauge
  linking `Y` to `H`, and spatial-spin reflection symmetry.

## Main results

- `Papers.arxiv_1511_06278.classicalWalk_eq_choose`, `sum_classicalWalk`,
  `sum_classicalProb`, `table1_classical_frequency`, `table2_classical_prob`, and
  `classicalWalk_fifty_counts`: closed-form binomial distribution, total bulk $2^t$, and exact
  verification of Tables 1–2 and the 50-step counts (`main.tex:270-298`).
- `Papers.arxiv_1511_06278.lineWalkStepInv_iterate_lineWalk` and
  `sum_lineWalkProb_eq_one`: exact $n$-step reversibility (including $n = 50$ for the Hadamard
  walk, `main.tex:419-437`) and conservation of total Born probability (`main.tex:188`).
- `Papers.arxiv_1511_06278.table3_hadamard_prob` and `hadamard_leftSpin_asymmetric`: exact
  verification of Table 3 (`main.tex:380-390`) and left-bias asymmetry.
- **Formalization Note 2 (Section 3.3, `main.tex:481, 491, 511`)**:
  - `Papers.arxiv_1511_06278.lineWalkProb_balancedCoin_leftSpin_eq_hadamard`: exact gauge
    equivalence proving that starting from `[1, 0]ᵀ`, the $Y$-coin walk has the *identical*
    probability distribution to the Hadamard walk at every step $t \in \mathbb{N}$ and vertex
    $x \in \mathbb{Z}$.
  - `Papers.arxiv_1511_06278.not_symmetric_balancedCoin_leftSpin` and
    `lineWalkProb_equalModulus_leftSpin_step3`: disproof of left-right symmetry and Table 4 for
    `Y` with `[1, 0]ᵀ`, plus the general no-go theorem showing *no* $2\times 2$ unitary coin with
    equal-modulus entries yields symmetry at step 3 from `[1, 0]ᵀ`.
  - `Papers.arxiv_1511_06278.lineWalkProb_balancedCoin_symSpin_neg`,
    `lineWalkProb_balancedCoin_symSpin_eq_hadamardSymSpin`, and `table4_balanced_repaired`:
    sharp repair proving exact reflection symmetry for all $t \in \mathbb{N}, x \in \mathbb{Z}$
    and reproducing every entry of Table 4 (`main.tex:501-512`) when initialized with the balanced
    spin $\frac{1}{\sqrt{2}}[1, 1]^\top$ (equivalently $H$ with $\frac{1}{\sqrt{2}}[1, i]^\top$).
-/

public section

namespace Papers.arxiv_1511_06278

open scoped BigOperators Matrix

/-! ### Private interval-shift helpers for finite-support sums on `ℤ` -/

private theorem sum_Icc_shift_sub_one {M : Type*} [AddCommMonoid M] {f : ℤ → M} {R : ℕ}
    (hf : ∀ k : ℤ, (R : ℤ) < |k| → f k = 0) :
    ∑ k ∈ Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ), f (k - 1) =
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f k := by
  let e : ℤ ↪ ℤ := (Equiv.addRight (1 : ℤ)).toEmbedding
  have hsub : (Finset.Icc (-(R : ℤ)) (R : ℤ)).map e ⊆
      Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    simp only [Finset.mem_Icc] at hj ⊢
    change -((R + 1 : ℕ) : ℤ) ≤ j + 1 ∧ j + 1 ≤ ((R + 1 : ℕ) : ℤ)
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change f (j + 1 - 1) = f j
    rw [add_sub_cancel_right]
  · intro k _ hnot
    apply hf
    by_contra hle
    apply hnot
    refine Finset.mem_map.mpr ⟨k - 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      rw [not_lt, abs_le] at hle
      exact hle
    · change k - 1 + 1 = k
      omega

private theorem sum_Icc_shift_add_one {M : Type*} [AddCommMonoid M] {f : ℤ → M} {R : ℕ}
    (hf : ∀ k : ℤ, (R : ℤ) < |k| → f k = 0) :
    ∑ k ∈ Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ), f (k + 1) =
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f k := by
  let e : ℤ ↪ ℤ := (Equiv.subRight (1 : ℤ)).toEmbedding
  have hsub : (Finset.Icc (-(R : ℤ)) (R : ℤ)).map e ⊆
      Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    simp only [Finset.mem_Icc] at hj ⊢
    change -((R + 1 : ℕ) : ℤ) ≤ j - 1 ∧ j - 1 ≤ ((R + 1 : ℕ) : ℤ)
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change f (j - 1 + 1) = f j
    rw [sub_add_cancel]
  · intro k _ hnot
    apply hf
    by_contra hle
    apply hnot
    refine Finset.mem_map.mpr ⟨k + 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      rw [not_lt, abs_le] at hle
      exact hle
    · change k + 1 - 1 = k
      omega

/-! ### Section 3.1: Classical bulk walk on a line graph -/

/-- One step of Gremlin's bulking classical walk on $\mathbb{Z}$: each vertex merges incoming
bulks from its left and right neighbors (`main.tex:256-282`). -/
def classicalBulkStep (f : ℤ → ℕ) (x : ℤ) : ℕ :=
  f (x - 1) + f (x + 1)

/-- Classical Gremlin bulk distribution after `t` steps starting from a single traverser at the
origin `0` (representing vertex $v_{50}$ by translation, `main.tex:243-282`). -/
def classicalWalk (t : ℕ) : ℤ → ℕ :=
  classicalBulkStep^[t] (fun x ↦ if x = 0 then 1 else 0)

/-- Normalized classical random walk vertex probability at offset `k` after `t` steps
(`main.tex:252, 286-298`). -/
noncomputable def classicalProb (t : ℕ) (k : ℤ) : ℝ :=
  (classicalWalk t k : ℝ) / (2 ^ t : ℝ)

/-- Step recurrence for `classicalWalk`. -/
theorem classicalWalk_succ (t : ℕ) (k : ℤ) :
    classicalWalk (t + 1) k = classicalWalk t (k - 1) + classicalWalk t (k + 1) := by
  rw [classicalWalk, Function.iterate_succ_apply']
  rfl

/-- Initial state of `classicalWalk` at `t = 0`. -/
@[simp]
theorem classicalWalk_zero (k : ℤ) :
    classicalWalk 0 k = if k = 0 then 1 else 0 := by
  rfl

/-- Exact closed-form binomial formula for the classical Gremlin bulk walk on $\mathbb{Z}$:
after `t` steps, the bulk at offset `k` is $\binom{t}{(t + k)/2}$ when $|k| \le t$ and
$t + k$ is even, and `0` otherwise (`main.tex:270-282`). -/
theorem classicalWalk_eq_choose (t : ℕ) (k : ℤ) :
    classicalWalk t k =
      if |k| ≤ (t : ℤ) ∧ (t + k) % 2 = 0 then Nat.choose t ((t + k).toNat / 2) else 0 := by
  induction t generalizing k with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hnot : ¬(|k| ≤ ((0 : ℕ) : ℤ) ∧ (((0 : ℕ) : ℤ) + k) % 2 = 0) := by
        intro ⟨habs, _⟩
        exact hk (abs_nonpos_iff.mp (by simpa using habs))
      simp only [classicalWalk_zero, hk, hnot, ↓reduceIte]
  | succ n ih =>
    rw [classicalWalk_succ, ih (k - 1), ih (k + 1)]
    have hpar1 : ((n : ℤ) + (k - 1)) % 2 = ((n + 1 : ℕ) + k) % 2 := by
      push_cast
      omega
    have hpar2 : ((n : ℤ) + (k + 1)) % 2 = ((n + 1 : ℕ) + k) % 2 := by
      push_cast
      omega
    by_cases hcond : |k| ≤ ((n + 1 : ℕ) : ℤ) ∧ (((n + 1 : ℕ) : ℤ) + k) % 2 = 0
    · rcases hcond with ⟨habs, hpar⟩
      simp only [habs, hpar, and_self, ↓reduceIte]
      have hbounds : -((n + 1 : ℕ) : ℤ) ≤ k ∧ k ≤ ((n + 1 : ℕ) : ℤ) := abs_le.mp habs
      have hleft_even : ((n : ℤ) + (k - 1)) % 2 = 0 := hpar1.trans hpar
      have hright_even : ((n : ℤ) + (k + 1)) % 2 = 0 := hpar2.trans hpar
      by_cases hlow : k = -((n + 1 : ℕ) : ℤ)
      · subst hlow
        have h1 : ¬ |(-(↑(n + 1) : ℤ) - 1)| ≤ (n : ℤ) := by
          rw [abs_le]
          omega
        have h2 : |(-(↑(n + 1) : ℤ) + 1)| ≤ (n : ℤ) := by
          rw [abs_le]
          omega
        have hz1 : ((n : ℤ) + (-(↑(n + 1) : ℤ) + 1)).toNat / 2 = 0 := by omega
        have hz2 : (((n + 1 : ℕ) : ℤ) + -(↑(n + 1) : ℤ)).toNat / 2 = 0 := by omega
        simp only [h1, false_and, ↓reduceIte, h2, hright_even, and_self, hz1, hz2, zero_add,
          Nat.choose_zero_right]
      · by_cases hhigh : k = ((n + 1 : ℕ) : ℤ)
        · subst hhigh
          have h1 : |(((n + 1 : ℕ) : ℤ) - 1)| ≤ (n : ℤ) := by
            rw [abs_le]
            omega
          have h2 : ¬ |(((n + 1 : ℕ) : ℤ) + 1)| ≤ (n : ℤ) := by
            rw [abs_le]
            omega
          have ht1 : ((n : ℤ) + (((n + 1 : ℕ) : ℤ) - 1)).toNat / 2 = n := by omega
          have ht2 : (((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ)).toNat / 2 = n + 1 := by omega
          simp only [h1, hleft_even, and_self, ↓reduceIte, h2, false_and, add_zero, ht1, ht2,
            Nat.choose_self]
        · have h1 : |k - 1| ≤ (n : ℤ) := by
            rw [abs_le]
            omega
          have h2 : |k + 1| ≤ (n : ℤ) := by
            rw [abs_le]
            omega
          have hm_pos : 0 < (((n + 1 : ℕ) : ℤ) + k).toNat / 2 := by omega
          set m := (((n + 1 : ℕ) : ℤ) + k).toNat / 2 - 1
          have hm1 : ((n : ℤ) + (k - 1)).toNat / 2 = m := by omega
          have hm2 : ((n : ℤ) + (k + 1)).toNat / 2 = m + 1 := by omega
          have hm3 : (((n + 1 : ℕ) : ℤ) + k).toNat / 2 = m + 1 := by omega
          simp only [h1, h2, hleft_even, hright_even, and_self, ↓reduceIte, hm1, hm2, hm3]
          exact (Nat.choose_succ_succ n m).symm
    · simp only [hcond, ↓reduceIte]
      have h1 : ¬(|k - 1| ≤ (n : ℤ) ∧ ((n : ℤ) + (k - 1)) % 2 = 0) := by
        intro ⟨habs1, hpar1'⟩
        apply hcond
        refine ⟨?_, hpar1.symm.trans hpar1'⟩
        rw [abs_le] at habs1 ⊢
        omega
      have h2 : ¬(|k + 1| ≤ (n : ℤ) ∧ ((n : ℤ) + (k + 1)) % 2 = 0) := by
        intro ⟨habs2, hpar2'⟩
        apply hcond
        refine ⟨?_, hpar2.symm.trans hpar2'⟩
        rw [abs_le] at habs2 ⊢
        omega
      simp only [h1, h2, ↓reduceIte, add_zero]

/-- `classicalWalk t` vanishes outside `[-t, t]`. -/
theorem classicalWalk_eq_zero_of_lt_abs {t : ℕ} {k : ℤ} (hk : (t : ℤ) < |k|) :
    classicalWalk t k = 0 := by
  rw [classicalWalk_eq_choose]
  have hnot : ¬(|k| ≤ (t : ℤ) ∧ ((t : ℤ) + k) % 2 = 0) := fun ⟨h, _⟩ ↦ not_lt_of_ge h hk
  simp only [hnot, ↓reduceIte]

/-- Total Gremlin bulk across all vertices at step `t` equals $2^t$ (`main.tex:270`). -/
theorem sum_classicalWalk (t : ℕ) :
    ∑ k ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), classicalWalk t k = 2 ^ t := by
  induction t with
  | zero => simp
  | succ n ih =>
    simp_rw [classicalWalk_succ, Finset.sum_add_distrib]
    rw [sum_Icc_shift_sub_one (fun _ hk ↦ classicalWalk_eq_zero_of_lt_abs hk),
      sum_Icc_shift_add_one (fun _ hk ↦ classicalWalk_eq_zero_of_lt_abs hk), ih, pow_succ]
    omega

/-- The normalized classical walk probabilities are nonnegative and sum to `1` (`main.tex:252`). -/
theorem sum_classicalProb (t : ℕ) :
    (∀ k : ℤ, 0 ≤ classicalProb t k) ∧
    ∑ k ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), classicalProb t k = 1 := by
  constructor
  · intro k
    unfold classicalProb
    positivity
  · simp only [classicalProb, ← Finset.sum_div]
    have hsum : (∑ k ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), (classicalWalk t k : ℝ)) = (2 ^ t : ℝ) := by
      exact_mod_cast sum_classicalWalk t
    rw [hsum, div_self (by positivity)]

/-- Exact verification of Table 1 (`tab:classic-frequency-line`, `main.tex:273-282`):
frequency rows for `t = 0, 1, 2, 3, 4` (`n = 1, ..., 5`). -/
theorem table1_classical_frequency :
    (classicalWalk 0 0 = 1) ∧
    (classicalWalk 1 (-1) = 1 ∧ classicalWalk 1 0 = 0 ∧ classicalWalk 1 1 = 1) ∧
    (classicalWalk 2 (-2) = 1 ∧ classicalWalk 2 0 = 2 ∧ classicalWalk 2 2 = 1) ∧
    (classicalWalk 3 (-3) = 1 ∧ classicalWalk 3 (-1) = 3 ∧
      classicalWalk 3 1 = 3 ∧ classicalWalk 3 3 = 1) ∧
    (classicalWalk 4 (-4) = 1 ∧ classicalWalk 4 (-2) = 4 ∧ classicalWalk 4 0 = 6 ∧
      classicalWalk 4 2 = 4 ∧ classicalWalk 4 4 = 1) := by
  simp only [classicalWalk_eq_choose]
  decide

/-- Exact verification of Table 2 (`tab:classic-line`, `main.tex:287-298`) for steps `t = 0..4`. -/
theorem table2_classical_prob :
    (classicalProb 0 0 = 1) ∧
    (classicalProb 1 (-1) = 1 / 2 ∧ classicalProb 1 1 = 1 / 2) ∧
    (classicalProb 2 (-2) = 1 / 4 ∧ classicalProb 2 0 = 1 / 2 ∧ classicalProb 2 2 = 1 / 4) ∧
    (classicalProb 3 (-3) = 1 / 8 ∧ classicalProb 3 (-1) = 3 / 8 ∧
      classicalProb 3 1 = 3 / 8 ∧ classicalProb 3 3 = 1 / 8) ∧
    (classicalProb 4 (-4) = 1 / 16 ∧ classicalProb 4 (-2) = 4 / 16 ∧
      classicalProb 4 0 = 6 / 16 ∧ classicalProb 4 2 = 4 / 16 ∧
      classicalProb 4 4 = 1 / 16) := by
  rcases table1_classical_frequency with
    ⟨h0, ⟨h1a, _, h1b⟩, ⟨h2a, h2b, h2c⟩, ⟨h3a, h3b, h3c, h3d⟩, ⟨h4a, h4b, h4c, h4d, h4e⟩⟩
  simp only [classicalProb, h0, h1a, h1b, h2a, h2b, h2c, h3a, h3b, h3c, h3d,
    h4a, h4b, h4c, h4d, h4e]
  norm_num

/-- Exact verification of the 50-step classical walk counts and Table 2 row `50`
(`main.tex:270, 295`): `126,410,606,437,752` traversers at vertex `v₅₀`,
`1,125,899,906,842,624` total traversers, and probabilities rounding to `0.112`, `0.108`,
`0.096` at offsets `0, ±2, ±4`. -/
theorem classicalWalk_fifty_counts :
    classicalWalk 50 0 = 126410606437752 ∧
    ∑ k ∈ Finset.Icc (-50 : ℤ) 50, classicalWalk 50 k = 1125899906842624 ∧
    |classicalProb 50 0 - 0.112| < 0.0005 ∧
    |classicalProb 50 2 - 0.108| < 0.0005 ∧
    |classicalProb 50 4 - 0.096| < 0.0005 := by
  have h50_0 : classicalWalk 50 0 = 126410606437752 := by
    rw [classicalWalk_eq_choose]
    norm_num
    decide
  have h50_2 : classicalWalk 50 2 = 121548660036300 := by
    rw [classicalWalk_eq_choose]
    norm_num
    decide
  have h50_4 : classicalWalk 50 4 = 108043253365600 := by
    rw [classicalWalk_eq_choose]
    norm_num
    decide
  refine ⟨h50_0, ?_, ?_, ?_, ?_⟩
  · rw [show (-50 : ℤ) = -((50 : ℕ) : ℤ) from rfl, show (50 : ℤ) = ((50 : ℕ) : ℤ) from rfl,
      sum_classicalWalk 50]
    norm_num
  · rw [classicalProb, h50_0]; norm_num
  · rw [classicalProb, h50_2]; norm_num
  · rw [classicalProb, h50_4]; norm_num

/-! ### Sections 3.2–3.3: Unbounded 1D coined quantum walks on `ℤ` -/

/-- One step of the unbounded 1D coined quantum walk on $\mathbb{Z}$ (`main.tex:229, 340-350`):
apply coin `C` at every vertex, shift left spin component `0` by `-1`, and shift right spin
component `1` by `+1`. -/
def lineWalkStep (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℤ → Fin 2 → ℂ) (x : ℤ) (s : Fin 2) : ℂ :=
  if s = 0 then (C *ᵥ ψ (x + 1)) 0 else (C *ᵥ ψ (x - 1)) 1

/-- One reverse step of the unbounded 1D coined quantum walk (`main.tex:430-435`):
shift back along incoming edges (`in('left')`, `in('right')`) and apply `Cᴴ`. -/
def lineWalkStepInv (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℤ → Fin 2 → ℂ) (x : ℤ) : Fin 2 → ℂ :=
  Cᴴ *ᵥ ![ψ (x - 1) 0, ψ (x + 1) 1]

/-- State of the 1D coined quantum walk after `t` steps from initial state `ψ₀`. -/
def lineWalk (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : ℤ → Fin 2 → ℂ) (t : ℕ) : ℤ → Fin 2 → ℂ :=
  (lineWalkStep C)^[t] ψ₀

/-- Born probability of observing the walker at vertex `x : ℤ` after `t` steps
(`main.tex:178-189`). -/
noncomputable def lineWalkProb (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : ℤ → Fin 2 → ℂ)
    (t : ℕ) (x : ℤ) : ℝ :=
  vertexProb (lineWalk C ψ₀ t) x

/-- Initial state localized at the origin `0` (representing `v₅₀`) with spin `spin`. -/
def localizedInit (spin : Fin 2 → ℂ) (x : ℤ) : Fin 2 → ℂ :=
  if x = 0 then spin else 0

/-- Left basis spin $[1, 0]^\top = |\!\leftarrow\rangle$ (`main.tex:336, 481`). -/
def leftSpin : Fin 2 → ℂ := ![1, 0]

/-- Balanced symmetric unit spin $\frac{1}{\sqrt{2}}[1, 1]^\top$ for the repaired `Y`-coin walk. -/
noncomputable def symSpin : Fin 2 → ℂ := ![invSqrtTwo, invSqrtTwo]

/-- Symmetric unit spin $\frac{1}{\sqrt{2}}[1, i]^\top$ for the Hadamard coin `H`. -/
noncomputable def hadamardSymSpin : Fin 2 → ℂ := ![invSqrtTwo, Complex.I * invSqrtTwo]

/-- Step equation for `lineWalk`. -/
theorem lineWalk_succ (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : ℤ → Fin 2 → ℂ) (t : ℕ) :
    lineWalk C ψ₀ (t + 1) = lineWalkStep C (lineWalk C ψ₀ t) :=
  Function.iterate_succ_apply' (lineWalkStep C) t ψ₀

/-- Base equation for `lineWalk`. -/
@[simp]
theorem lineWalk_zero (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : ℤ → Fin 2 → ℂ) :
    lineWalk C ψ₀ 0 = ψ₀ := by
  rfl

/-- Unfolding `lineWalkProb` as `‖c₀‖² + ‖c₁‖²`. -/
theorem lineWalkProb_eq (C : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ : ℤ → Fin 2 → ℂ) (t : ℕ) (x : ℤ) :
    lineWalkProb C ψ₀ t x = ‖lineWalk C ψ₀ t x 0‖ ^ 2 + ‖lineWalk C ψ₀ t x 1‖ ^ 2 := by
  simp [lineWalkProb, vertexProb_eq_sum, Fin.sum_univ_two]

/-- One reverse step inverts one forward step for any unitary coin `C` (`main.tex:419-437`). -/
theorem lineWalkStepInv_lineWalkStep {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ψ : ℤ → Fin 2 → ℂ) :
    lineWalkStepInv C (lineWalkStep C ψ) = ψ := by
  have hstar : Cᴴ * C = 1 := (Matrix.mem_unitaryGroup_iff').mp hC
  ext x s
  have hvec : ![lineWalkStep C ψ (x - 1) 0, lineWalkStep C ψ (x + 1) 1] = C *ᵥ ψ x := by
    ext i
    fin_cases i <;> simp [lineWalkStep]
  change (Cᴴ *ᵥ ![lineWalkStep C ψ (x - 1) 0, lineWalkStep C ψ (x + 1) 1]) s = ψ x s
  rw [hvec, Matrix.mulVec_mulVec, hstar, Matrix.one_mulVec]

/-- Exact `n`-step reversibility on $\mathbb{Z}$ (`main.tex:419-437`, including `n = 50` with
`hadamardCoin`): `n` forward steps followed by `n` inverse steps recover the initial state. -/
theorem lineWalkStepInv_iterate_lineWalk {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ψ₀ : ℤ → Fin 2 → ℂ) (n : ℕ) :
    (lineWalkStepInv C)^[n] (lineWalk C ψ₀ n) = ψ₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [lineWalk_succ, Function.iterate_succ_apply, lineWalkStepInv_lineWalkStep hC, ih]

/-- Specific 50-step Hadamard reversibility claimed at `main.tex:419-437`. -/
theorem hadamard_fifty_step_reversible :
    (lineWalkStepInv hadamardCoin)^[50] (lineWalk hadamardCoin (localizedInit leftSpin) 50) =
      localizedInit leftSpin :=
  lineWalkStepInv_iterate_lineWalk hadamardCoin_mem_unitaryGroup (localizedInit leftSpin) 50

/-- Light-cone support bound: after `t` steps from `localizedInit spin`, all amplitudes vanish
strictly outside `[-t, t]`. -/
theorem lineWalk_eq_zero_of_lt_abs (C : Matrix (Fin 2) (Fin 2) ℂ) (spin : Fin 2 → ℂ)
    {t : ℕ} {x : ℤ} (hx : (t : ℤ) < |x|) :
    lineWalk C (localizedInit spin) t x = 0 := by
  induction t generalizing x with
  | zero =>
    have hne : x ≠ 0 := by
      intro h0
      subst h0
      simp at hx
    simp [localizedInit, hne]
  | succ n ih =>
    rw [lineWalk_succ]
    ext s
    have hx1 : (n : ℤ) < |x + 1| := by
      rw [lt_abs] at hx ⊢
      omega
    have hx2 : (n : ℤ) < |x - 1| := by
      rw [lt_abs] at hx ⊢
      omega
    simp only [lineWalkStep, Pi.zero_apply]
    split_ifs <;> simp [ih hx1, ih hx2]

/-- A unitary 2×2 coin preserves the squared Euclidean norm of every 2D spin vector. -/
private theorem coin_preserves_spin_norm_sq {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ‖(C *ᵥ v) 0‖ ^ 2 + ‖(C *ᵥ v) 1‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  have hnorm := norm_toLp_mulVec_of_unitary hC (WithLp.toLp 2 v)
  have hsq : ‖WithLp.toLp 2 (C *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by rw [hnorm]
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using hsq

/-- Total Born probability across `[-t, t]` is conserved at `1` for any unitary coin `C` and any
unit-norm initial spin (`main.tex:186-190, 210`). -/
theorem sum_lineWalkProb_eq_one {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ) {spin : Fin 2 → ℂ}
    (hspin : ‖spin 0‖ ^ 2 + ‖spin 1‖ ^ 2 = 1) (t : ℕ) :
    ∑ x ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), lineWalkProb C (localizedInit spin) t x = 1 := by
  induction t with
  | zero =>
    simpa [lineWalkProb_eq, localizedInit] using hspin
  | succ n ih =>
    have hsplit :
        ∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            lineWalkProb C (localizedInit spin) (n + 1) x =
          (∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            ‖(C *ᵥ lineWalk C (localizedInit spin) n (x + 1)) 0‖ ^ 2) +
          (∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            ‖(C *ᵥ lineWalk C (localizedInit spin) n (x - 1)) 1‖ ^ 2) := by
      simp only [lineWalkProb_eq, lineWalk_succ, lineWalkStep, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Finset.sum_add_distrib]
    rw [hsplit]
    have hsupp0 : ∀ k : ℤ, (n : ℤ) < |k| →
        ‖(C *ᵥ lineWalk C (localizedInit spin) n k) 0‖ ^ 2 = 0 := by
      intro k hk
      rw [lineWalk_eq_zero_of_lt_abs C spin hk]
      simp
    have hsupp1 : ∀ k : ℤ, (n : ℤ) < |k| →
        ‖(C *ᵥ lineWalk C (localizedInit spin) n k) 1‖ ^ 2 = 0 := by
      intro k hk
      rw [lineWalk_eq_zero_of_lt_abs C spin hk]
      simp
    rw [sum_Icc_shift_add_one hsupp0, sum_Icc_shift_sub_one hsupp1, ← Finset.sum_add_distrib]
    have hcongr :
        ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (‖(C *ᵥ lineWalk C (localizedInit spin) n x) 0‖ ^ 2 +
            ‖(C *ᵥ lineWalk C (localizedInit spin) n x) 1‖ ^ 2) =
        ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), lineWalkProb C (localizedInit spin) n x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [coin_preserves_spin_norm_sq hC, lineWalkProb_eq]
    rw [hcongr, ih]

/-! ### Exact Table 3 verification for the Hadamard walk (`main.tex:380-391`) -/

private theorem fin2_cases : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide

private theorem hadamard_mulVec (v : Fin 2 → ℂ) :
    (hadamardCoin *ᵥ v) 0 = invSqrtTwo * (v 0 + v 1) ∧
    (hadamardCoin *ᵥ v) 1 = invSqrtTwo * (v 0 - v 1) := by
  constructor <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem hadamard_step1 (x : ℤ) :
    lineWalk hadamardCoin (localizedInit leftSpin) 1 x =
      if x = -1 then ![invSqrtTwo, 0]
      else if x = 1 then ![0, invSqrtTwo]
      else 0 := by
  rw [lineWalk_succ, lineWalk_zero]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (hadamard_mulVec _).1, (hadamard_mulVec _).2, localizedInit, leftSpin]
  · by_cases h1 : x = -1
    · subst h1; simp
    · have h1' : x + 1 ≠ 0 := by omega
      by_cases h2 : x = 1 <;> simp [h1, h1', h2]
  · by_cases h2 : x = 1
    · subst h2; simp
    · have h2' : x - 1 ≠ 0 := by omega
      by_cases h1 : x = -1 <;> simp [h1, h2, h2']

private theorem hadamard_step2 (x : ℤ) :
    lineWalk hadamardCoin (localizedInit leftSpin) 2 x =
      if x = -2 then ![(2 : ℂ)⁻¹, 0]
      else if x = 0 then ![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹]
      else if x = 2 then ![0, -(2 : ℂ)⁻¹]
      else 0 := by
  rw [lineWalk_succ]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (hadamard_mulVec _).1, (hadamard_mulVec _).2, hadamard_step1]
  · by_cases hm2 : x = -2
    · subst hm2; simp
    · by_cases h0 : x = 0
      · subst h0; simp
      · by_cases h2 : x = 2
        · subst h2; simp
        · have ha : x + 1 ≠ -1 := by omega
          have hb : x + 1 ≠ 1 := by omega
          simp [hm2, h0, h2, ha, hb]
  · by_cases hm2 : x = -2
    · subst hm2; simp
    · by_cases h0 : x = 0
      · subst h0; simp
      · by_cases h2 : x = 2
        · subst h2; simp
        · have ha : x - 1 ≠ -1 := by omega
          have hb : x - 1 ≠ 1 := by omega
          simp [hm2, h0, h2, ha, hb]

private theorem hadamard_step3 (x : ℤ) :
    lineWalk hadamardCoin (localizedInit leftSpin) 3 x =
      if x = -3 then ![invSqrtTwo * (2 : ℂ)⁻¹, 0]
      else if x = -1 then ![invSqrtTwo, invSqrtTwo * (2 : ℂ)⁻¹]
      else if x = 1 then ![-(invSqrtTwo * (2 : ℂ)⁻¹), 0]
      else if x = 3 then ![0, invSqrtTwo * (2 : ℂ)⁻¹]
      else 0 := by
  rw [lineWalk_succ]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (hadamard_mulVec _).1, (hadamard_mulVec _).2, hadamard_step2]
  · by_cases hm3 : x = -3
    · subst hm3; simp
    · by_cases hm1 : x = -1
      · subst hm1; simp; ring
      · by_cases h1 : x = 1
        · subst h1; simp
        · by_cases h3 : x = 3
          · subst h3; simp
          · have ha : x + 1 ≠ -2 := by omega
            have hb : x + 1 ≠ 0 := by omega
            have hc : x + 1 ≠ 2 := by omega
            simp [hm3, hm1, h1, h3, ha, hb, hc]
  · by_cases hm3 : x = -3
    · subst hm3; simp
    · by_cases hm1 : x = -1
      · subst hm1; simp
      · by_cases h1 : x = 1
        · subst h1; simp
        · by_cases h3 : x = 3
          · subst h3; simp
          · have ha : x - 1 ≠ -2 := by omega
            have hb : x - 1 ≠ 0 := by omega
            have hc : x - 1 ≠ 2 := by omega
            simp [hm3, hm1, h1, h3, ha, hb, hc]

private theorem hadamard_step4 (x : ℤ) :
    lineWalk hadamardCoin (localizedInit leftSpin) 4 x =
      if x = -4 then ![(4 : ℂ)⁻¹, 0]
      else if x = -2 then ![(3 : ℂ) / 4, (4 : ℂ)⁻¹]
      else if x = 0 then ![-(4 : ℂ)⁻¹, (4 : ℂ)⁻¹]
      else if x = 2 then ![(4 : ℂ)⁻¹, -(4 : ℂ)⁻¹]
      else if x = 4 then ![0, -(4 : ℂ)⁻¹]
      else 0 := by
  rw [lineWalk_succ]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (hadamard_mulVec _).1, (hadamard_mulVec _).2, hadamard_step3]
  · by_cases hm4 : x = -4
    · subst hm4; simp [← mul_assoc]; norm_num
    · by_cases hm2 : x = -2
      · subst hm2; simp only [show (-2 : ℤ) + 1 = -1 by norm_num, ↓reduceIte,
          show (-1 : ℤ) ≠ -3 by norm_num, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        calc invSqrtTwo * (invSqrtTwo + invSqrtTwo * 2⁻¹)
          _ = (invSqrtTwo * invSqrtTwo) * (1 + 2⁻¹) := by ring
          _ = (2 : ℂ)⁻¹ * (1 + 2⁻¹) := by rw [invSqrtTwo_mul_self]
          _ = 3 / 4 := by norm_num
      · by_cases h0 : x = 0
        · subst h0; simp [← mul_assoc]; norm_num
        · by_cases h2 : x = 2
          · subst h2; simp [← mul_assoc]; norm_num
          · by_cases h4 : x = 4
            · subst h4; simp
            · have ha : x + 1 ≠ -3 := by omega
              have hb : x + 1 ≠ -1 := by omega
              have hc : x + 1 ≠ 1 := by omega
              have hd : x + 1 ≠ 3 := by omega
              simp [hm4, hm2, h0, h2, h4, ha, hb, hc, hd]
  · by_cases hm4 : x = -4
    · subst hm4; simp
    · by_cases hm2 : x = -2
      · subst hm2; simp [← mul_assoc]; norm_num
      · by_cases h0 : x = 0
        · subst h0; simp only [show (0 : ℤ) - 1 = -1 by norm_num, ↓reduceIte,
            show (-1 : ℤ) ≠ -3 by norm_num, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          calc invSqrtTwo * (invSqrtTwo - invSqrtTwo * 2⁻¹)
            _ = (invSqrtTwo * invSqrtTwo) * (1 - 2⁻¹) := by ring
            _ = (2 : ℂ)⁻¹ * (1 - 2⁻¹) := by rw [invSqrtTwo_mul_self]
            _ = 4⁻¹ := by norm_num
        · by_cases h2 : x = 2
          · subst h2; simp [← mul_assoc]; norm_num
          · by_cases h4 : x = 4
            · subst h4; simp [← mul_assoc]; norm_num
            · have ha : x - 1 ≠ -3 := by omega
              have hb : x - 1 ≠ -1 := by omega
              have hc : x - 1 ≠ 1 := by omega
              have hd : x - 1 ≠ 3 := by omega
              simp [hm4, hm2, h0, h2, h4, ha, hb, hc, hd]

/-- Exact verification of Table 3 (`tab:hadamard-line`, `main.tex:380-390`) for steps `t = 0..4`
(`n = 1, ..., 5`). -/
theorem table3_hadamard_prob :
    (lineWalkProb hadamardCoin (localizedInit leftSpin) 0 0 = 1) ∧
    (lineWalkProb hadamardCoin (localizedInit leftSpin) 1 (-1) = 1 / 2 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 1 1 = 1 / 2) ∧
    (lineWalkProb hadamardCoin (localizedInit leftSpin) 2 (-2) = 1 / 4 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 2 0 = 1 / 2 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 2 2 = 1 / 4) ∧
    (lineWalkProb hadamardCoin (localizedInit leftSpin) 3 (-3) = 1 / 8 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 3 (-1) = 5 / 8 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 3 1 = 1 / 8 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 3 3 = 1 / 8) ∧
    (lineWalkProb hadamardCoin (localizedInit leftSpin) 4 (-4) = 1 / 16 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 4 (-2) = 10 / 16 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 4 0 = 2 / 16 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 4 2 = 2 / 16 ∧
      lineWalkProb hadamardCoin (localizedInit leftSpin) 4 4 = 1 / 16) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [lineWalkProb_eq, localizedInit, leftSpin]
  · simp [lineWalkProb_eq, hadamard_step1, norm_invSqrtTwo_sq]
  · simp [lineWalkProb_eq, hadamard_step1, norm_invSqrtTwo_sq]
  · simp [lineWalkProb_eq, hadamard_step2]; norm_num
  · simp [lineWalkProb_eq, hadamard_step2]; norm_num
  · simp [lineWalkProb_eq, hadamard_step2]; norm_num
  · simp [lineWalkProb_eq, hadamard_step3, mul_pow, norm_invSqrtTwo_sq]; norm_num
  · simp [lineWalkProb_eq, hadamard_step3, mul_pow, norm_invSqrtTwo_sq]; norm_num
  · simp [lineWalkProb_eq, hadamard_step3, mul_pow, norm_invSqrtTwo_sq]; norm_num
  · simp [lineWalkProb_eq, hadamard_step3, mul_pow, norm_invSqrtTwo_sq]; norm_num
  · simp [lineWalkProb_eq, hadamard_step4]; norm_num
  · simp [lineWalkProb_eq, hadamard_step4]; norm_num
  · simp [lineWalkProb_eq, hadamard_step4]; norm_num
  · simp [lineWalkProb_eq, hadamard_step4]; norm_num
  · simp [lineWalkProb_eq, hadamard_step4]; norm_num

/-- Left bias of the unbalanced Hadamard walk from `[1, 0]ᵀ` (`main.tex:377, 393`):
strictly more probability lies to the left at steps `3` and `4`. -/
theorem hadamard_leftSpin_asymmetric :
    lineWalkProb hadamardCoin (localizedInit leftSpin) 3 (-1) >
      lineWalkProb hadamardCoin (localizedInit leftSpin) 3 1 ∧
    lineWalkProb hadamardCoin (localizedInit leftSpin) 4 (-2) >
      lineWalkProb hadamardCoin (localizedInit leftSpin) 4 2 := by
  rcases table3_hadamard_prob with ⟨_, _, _, ⟨_, h3m1, h3p1, _⟩, ⟨_, h4m2, _, h4p2, _⟩⟩
  rw [h3m1, h3p1, h4m2, h4p2]
  norm_num

/-! ### Formalization Note 2 (Section 3.3): Gauge equivalence, disproof, no-go & sharp repair -/

/-- Unitary diagonal phase gauge on $\mathbb{Z} \times \mathrm{Fin}\, 2$ intertwining the balanced
coin walk $U_Y$ and the Hadamard walk $(-i) U_H$:
`(gaugeTransform ψ) x s = (-i)^x * (if s = 0 then 1 else -i) * ψ x s`. -/
noncomputable def gaugeTransform (ψ : ℤ → Fin 2 → ℂ) (x : ℤ) (s : Fin 2) : ℂ :=
  (-Complex.I) ^ x * (if s = 0 then 1 else -Complex.I) * ψ x s

private theorem neg_I_ne_zero : (-Complex.I : ℂ) ≠ 0 :=
  neg_ne_zero.mpr Complex.I_ne_zero

private theorem norm_neg_I_zpow (x : ℤ) : ‖(-Complex.I : ℂ) ^ x‖ = 1 := by
  rw [norm_zpow, norm_neg, Complex.norm_I, one_zpow]

/-- One-step intertwining law $U_Y \circ G = (-i) \cdot (G \circ U_H)$. -/
theorem lineWalkStep_balancedCoin_gaugeTransform (ψ : ℤ → Fin 2 → ℂ) (x : ℤ) (s : Fin 2) :
    lineWalkStep balancedCoin (gaugeTransform ψ) x s =
      (-Complex.I) * gaugeTransform (lineWalkStep hadamardCoin ψ) x s := by
  have hz_add : (-Complex.I : ℂ) ^ (x + 1) = (-Complex.I) ^ x * (-Complex.I) := by
    rw [zpow_add₀ neg_I_ne_zero, zpow_one]
  have hz_sub : (-Complex.I : ℂ) ^ (x - 1) = (-Complex.I) ^ x * Complex.I := by
    rw [zpow_sub₀ neg_I_ne_zero, zpow_one, div_eq_mul_inv]
    congr 1
    rw [inv_neg, Complex.inv_I, neg_neg]
  fin_cases s
  · simp only [lineWalkStep, gaugeTransform, ↓reduceIte, Fin.isValue, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, balancedCoin_apply_00, balancedCoin_apply_01, hadamardCoin_apply_00,
      hadamardCoin_apply_01, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hz_add]
    calc invSqrtTwo * ((-Complex.I) ^ x * -Complex.I * 1 * ψ (x + 1) 0) +
          Complex.I * invSqrtTwo * ((-Complex.I) ^ x * -Complex.I * -Complex.I * ψ (x + 1) 1)
      _ = (-Complex.I) * ((-Complex.I) ^ x * 1 *
            (invSqrtTwo * ψ (x + 1) 0 +
              (-(Complex.I * Complex.I)) * (invSqrtTwo * ψ (x + 1) 1))) := by ring
      _ = (-Complex.I) * ((-Complex.I) ^ x * 1 *
            (invSqrtTwo * ψ (x + 1) 0 + invSqrtTwo * ψ (x + 1) 1)) := by
          rw [Complex.I_mul_I]; ring
  · simp only [lineWalkStep, gaugeTransform, ↓reduceIte, Fin.isValue, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, balancedCoin_apply_10, balancedCoin_apply_11, hadamardCoin_apply_10,
      hadamardCoin_apply_11, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, hz_sub]
    calc Complex.I * invSqrtTwo * ((-Complex.I) ^ x * Complex.I * 1 * ψ (x - 1) 0) +
          invSqrtTwo * ((-Complex.I) ^ x * Complex.I * -Complex.I * ψ (x - 1) 1)
      _ = (-Complex.I) ^ x * ((Complex.I * Complex.I) * (invSqrtTwo * ψ (x - 1) 0) -
            (Complex.I * Complex.I) * (invSqrtTwo * ψ (x - 1) 1)) := by ring
      _ = (-Complex.I) ^ x * ((-1) * (invSqrtTwo * ψ (x - 1) 0) -
            (-1) * (invSqrtTwo * ψ (x - 1) 1)) := by rw [Complex.I_mul_I]
      _ = (-Complex.I) * ((-Complex.I) ^ x * -Complex.I *
            (invSqrtTwo * ψ (x - 1) 0 + -invSqrtTwo * ψ (x - 1) 1)) := by
          have hsq : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
            rw [neg_mul_neg, Complex.I_mul_I]
          calc (-Complex.I) ^ x * ((-1) * (invSqrtTwo * ψ (x - 1) 0) -
                (-1) * (invSqrtTwo * ψ (x - 1) 1))
            _ = (-1) * ((-Complex.I) ^ x *
                  (invSqrtTwo * ψ (x - 1) 0 + -invSqrtTwo * ψ (x - 1) 1)) := by ring
            _ = ((-Complex.I) * (-Complex.I)) * ((-Complex.I) ^ x *
                  (invSqrtTwo * ψ (x - 1) 0 + -invSqrtTwo * ψ (x - 1) 1)) := by rw [hsq]
            _ = (-Complex.I) * ((-Complex.I) ^ x * -Complex.I *
                  (invSqrtTwo * ψ (x - 1) 0 + -invSqrtTwo * ψ (x - 1) 1)) := by ring

/-- Exact `t`-step gauge equivalence $U_Y^t (G \psi_0) = (-i)^t G (U_H^t \psi_0)$. -/
theorem lineWalk_balancedCoin_gaugeTransform (ψ₀ : ℤ → Fin 2 → ℂ) (t : ℕ) (x : ℤ) (s : Fin 2) :
    lineWalk balancedCoin (gaugeTransform ψ₀) t x s =
      (-Complex.I) ^ t * gaugeTransform (lineWalk hadamardCoin ψ₀ t) x s := by
  induction t generalizing x s with
  | zero => simp
  | succ k ih =>
    have hfun : lineWalk balancedCoin (gaugeTransform ψ₀) k =
        fun y r ↦ (-Complex.I) ^ k * gaugeTransform (lineWalk hadamardCoin ψ₀ k) y r := by
      ext y r
      exact ih y r
    have hstep_smul : ∀ (c : ℂ) (φ : ℤ → Fin 2 → ℂ),
        lineWalkStep balancedCoin (fun y r ↦ c * φ y r) x s =
          c * lineWalkStep balancedCoin φ x s := by
      intro c φ
      fin_cases s <;> simp [lineWalkStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [lineWalk_succ, hfun, hstep_smul, lineWalkStep_balancedCoin_gaugeTransform,
      ← lineWalk_succ, pow_succ]
    ring

/-- The diagonal gauge `gaugeTransform` preserves all vertex Born probabilities at every step `t`
and vertex `x`. -/
theorem lineWalkProb_balancedCoin_gaugeTransform (ψ₀ : ℤ → Fin 2 → ℂ) (t : ℕ) (x : ℤ) :
    lineWalkProb balancedCoin (gaugeTransform ψ₀) t x =
      lineWalkProb hadamardCoin ψ₀ t x := by
  rw [lineWalkProb_eq, lineWalkProb_eq,
    lineWalk_balancedCoin_gaugeTransform, lineWalk_balancedCoin_gaugeTransform]
  simp only [gaugeTransform, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_mul,
    norm_pow, norm_neg, Complex.norm_I, one_pow, norm_neg_I_zpow, norm_one, one_mul]

/-- The gauge fixes the basis initial state $|0, \leftarrow\rangle$. -/
theorem gaugeTransform_localizedInit_leftSpin :
    gaugeTransform (localizedInit leftSpin) = localizedInit leftSpin := by
  ext x s
  by_cases hx : x = 0
  · subst hx
    fin_cases s <;> simp [gaugeTransform, localizedInit, leftSpin]
  · simp [gaugeTransform, localizedInit, hx]

/-- Exact equivalence theorem (Formalization Note 2, `main.tex:481, 491, 511`):
starting from the basis spin `[1, 0]ᵀ`, the balanced `Y`-coin walk produces the **exact same**
vertex probability distribution as the unbalanced Hadamard walk at every step `t` and every
vertex `x`. -/
theorem lineWalkProb_balancedCoin_leftSpin_eq_hadamard (t : ℕ) (x : ℤ) :
    lineWalkProb balancedCoin (localizedInit leftSpin) t x =
      lineWalkProb hadamardCoin (localizedInit leftSpin) t x := by
  conv_lhs => rw [← gaugeTransform_localizedInit_leftSpin]
  exact lineWalkProb_balancedCoin_gaugeTransform (localizedInit leftSpin) t x

/-- Disproof of the literal Section 3.3 symmetry claim and Table 4 caption (`main.tex:481, 491,
511`): starting from `[1, 0]ᵀ` with the `Y`-coin yields probabilities `5/8` at offset `-1` and
`1/8` at offset `+1` at step `3` (`n = 4`), so left and right distributions are not identical
and do not match Table 4's `3/8, 3/8`. -/
theorem not_symmetric_balancedCoin_leftSpin :
    lineWalkProb balancedCoin (localizedInit leftSpin) 3 (-1) = 5 / 8 ∧
    lineWalkProb balancedCoin (localizedInit leftSpin) 3 1 = 1 / 8 ∧
    lineWalkProb balancedCoin (localizedInit leftSpin) 3 (-1) ≠
      lineWalkProb balancedCoin (localizedInit leftSpin) 3 1 := by
  rw [lineWalkProb_balancedCoin_leftSpin_eq_hadamard,
    lineWalkProb_balancedCoin_leftSpin_eq_hadamard]
  rcases table3_hadamard_prob with ⟨_, _, _, ⟨_, h3m1, h3p1, _⟩, _⟩
  refine ⟨h3m1, h3p1, ?_⟩
  rw [h3m1, h3p1]
  norm_num

/-- General no-go theorem: for **every** 2×2 unitary coin `C` whose four entries all have equal
modulus $1/\sqrt{2}$ (`‖C i j‖² = 1/2`), starting from the pure basis spin `[1, 0]ᵀ` yields
`P(3, -1) = 5/8` and `P(3, 1) = 1/8` at step `3`, so no equal-modulus unitary coin produces a
symmetric distribution from `[1, 0]ᵀ`. -/
theorem lineWalkProb_equalModulus_leftSpin_step3 {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hmod : ∀ i j : Fin 2, ‖C i j‖ ^ 2 = (2 : ℝ)⁻¹) :
    lineWalkProb C (localizedInit leftSpin) 3 (-1) = 5 / 8 ∧
    lineWalkProb C (localizedInit leftSpin) 3 1 = 1 / 8 ∧
    lineWalkProb C (localizedInit leftSpin) 3 (-1) ≠
      lineWalkProb C (localizedInit leftSpin) 3 1 := by
  set a := C 0 0
  set b := C 0 1
  set c := C 1 0
  set d := C 1 1
  have hstar : Cᴴ * C = 1 := (Matrix.mem_unitaryGroup_iff').mp hC
  have horth : star a * b + star c * d = 0 := by
    have h01 := congr_fun (congr_fun hstar 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, a, b, c, d] using h01
  have hnorm_a : star a * a = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hmod 0 0]
    norm_num
  have hnorm_c : star c * c = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hmod 1 0]
    norm_num
  have hdet_zero : b * c + a * d = 0 := by
    have hmul : (a * c) * (star a * b + star c * d) = 0 := by rw [horth, mul_zero]
    have hrearr : (a * c) * (star a * b + star c * d) =
        (star a * a) * (b * c) + (star c * c) * (a * d) := by ring
    rw [hrearr, hnorm_a, hnorm_c, ← mul_add] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have h1 : ∀ x : ℤ, lineWalk C (localizedInit leftSpin) 1 x =
      if x = -1 then ![a, 0] else if x = 1 then ![0, c] else 0 := by
    intro x
    rw [lineWalk_succ, lineWalk_zero]
    ext s
    rcases fin2_cases s with rfl | rfl <;>
      simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, localizedInit, leftSpin]
    · by_cases hm1 : x = -1
      · subst hm1; simp [a]
      · have hne : x + 1 ≠ 0 := by omega
        by_cases h1' : x = 1 <;> simp [hm1, h1', hne]
    · by_cases h1' : x = 1
      · subst h1'; simp [c]
      · have hne : x - 1 ≠ 0 := by omega
        by_cases hm1 : x = -1 <;> simp [hm1, h1', hne]
  have h2 : ∀ x : ℤ, lineWalk C (localizedInit leftSpin) 2 x =
      if x = -2 then ![a * a, 0]
      else if x = 0 then ![b * c, c * a]
      else if x = 2 then ![0, d * c]
      else 0 := by
    intro x
    rw [lineWalk_succ]
    ext s
    rcases fin2_cases s with rfl | rfl <;>
      simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1]
    · by_cases hm2 : x = -2
      · subst hm2; simp [a]
      · by_cases h0 : x = 0
        · subst h0; simp [b, c]
        · by_cases h2' : x = 2
          · subst h2'; simp
          · have ha : x + 1 ≠ -1 := by omega
            have hb : x + 1 ≠ 1 := by omega
            simp [hm2, h0, h2', ha, hb]
    · by_cases hm2 : x = -2
      · subst hm2; simp
      · by_cases h0 : x = 0
        · subst h0; simp [c, a]
        · by_cases h2' : x = 2
          · subst h2'; simp [d, c]
          · have ha : x - 1 ≠ -1 := by omega
            have hb : x - 1 ≠ 1 := by omega
            simp [hm2, h0, h2', ha, hb]
  have hm1_val : lineWalk C (localizedInit leftSpin) 3 (-1) = ![2 * a * b * c, c * (a * a)] := by
    rw [lineWalk_succ]
    ext s
    rcases fin2_cases s with rfl | rfl
    · simp [lineWalkStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2, a, b, c]; ring
    · simp [lineWalkStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2, a, c]
  have hp1_val : lineWalk C (localizedInit leftSpin) 3 1 = ![b * (d * c), 0] := by
    rw [lineWalk_succ]
    ext s
    rcases fin2_cases s with rfl | rfl <;>
      simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2,
        show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
        show (2 : ℤ) ≠ -2 by norm_num, show (2 : ℤ) ≠ 0 by norm_num,
        show (0 : ℤ) ≠ -2 by norm_num, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add]
    · rfl
    · calc C 1 0 * (b * c) + C 1 1 * (c * a)
        _ = c * (b * c + a * d) := by ring
        _ = 0 := by rw [hdet_zero, mul_zero]
  have hp_m1 : lineWalkProb C (localizedInit leftSpin) 3 (-1) = 5 / 8 := by
    rw [lineWalkProb_eq, hm1_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
      mul_pow, Complex.norm_ofNat]
    rw [hmod 0 0, hmod 0 1, hmod 1 0]
    norm_num
  have hp_p1 : lineWalkProb C (localizedInit leftSpin) 3 1 = 1 / 8 := by
    rw [lineWalkProb_eq, hp1_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
      mul_pow, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [hmod 0 1, hmod 1 1, hmod 1 0]
    norm_num
  refine ⟨hp_m1, hp_p1, ?_⟩
  rw [hp_m1, hp_p1]
  norm_num

/-! ### Sharp repair of Section 3.3: exact reflection symmetry and Table 4 -/

/-- Spatial-and-spin reflection swapping `x ↦ -x` and left/right spin `0 ↔ 1`. -/
def reflectState (ψ : ℤ → Fin 2 → ℂ) (x : ℤ) (s : Fin 2) : ℂ :=
  ψ (-x) (if s = 0 then 1 else 0)

/-- The balanced `Y`-coin walk commutes with spatial-and-spin reflection. -/
theorem lineWalkStep_balancedCoin_reflectState (ψ : ℤ → Fin 2 → ℂ) :
    lineWalkStep balancedCoin (reflectState ψ) = reflectState (lineWalkStep balancedCoin ψ) := by
  ext x s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, reflectState, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      balancedCoin_apply_00, balancedCoin_apply_01, balancedCoin_apply_10, balancedCoin_apply_11,
      show -(x + 1) = -x - 1 by omega, show -(x - 1) = -x + 1 by omega] <;> ring

/-- Exact reflection symmetry of the repaired `Y`-coin walk (`main.tex:491`):
starting from the balanced unit spin `symSpin = (1/√2)[1, 1]ᵀ`, the vertex probability
distribution is strictly symmetric (`P(t, -x) = P(t, x)`) for all `t : ℕ` and all `x : ℤ`. -/
theorem lineWalkProb_balancedCoin_symSpin_neg (t : ℕ) (x : ℤ) :
    lineWalkProb balancedCoin (localizedInit symSpin) t (-x) =
      lineWalkProb balancedCoin (localizedInit symSpin) t x := by
  have hinit : reflectState (localizedInit symSpin) = localizedInit symSpin := by
    ext y s
    by_cases hy : y = 0
    · subst hy
      rcases fin2_cases s with rfl | rfl <;> simp [reflectState, localizedInit, symSpin]
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      simp [reflectState, localizedInit, hy, hny]
  have hwalk : ∀ k, reflectState (lineWalk balancedCoin (localizedInit symSpin) k) =
      lineWalk balancedCoin (localizedInit symSpin) k := by
    intro k
    induction k with
    | zero => exact hinit
    | succ m ih =>
      rw [lineWalk_succ, ← lineWalkStep_balancedCoin_reflectState, ih]
  have h0 := congr_fun (congr_fun (hwalk t) x) 0
  have h1 := congr_fun (congr_fun (hwalk t) x) 1
  simp only [reflectState, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
  rw [lineWalkProb_eq, lineWalkProb_eq, h0, h1, add_comm]

/-- The repaired `Y`-coin walk with `symSpin = (1/√2)[1, 1]ᵀ` has the exact same vertex
probability distribution for all `t` and `x` as the Hadamard walk with
`hadamardSymSpin = (1/√2)[1, i]ᵀ`. -/
theorem lineWalkProb_balancedCoin_symSpin_eq_hadamardSymSpin (t : ℕ) (x : ℤ) :
    lineWalkProb balancedCoin (localizedInit symSpin) t x =
      lineWalkProb hadamardCoin (localizedInit hadamardSymSpin) t x := by
  have hgauge : gaugeTransform (localizedInit hadamardSymSpin) = localizedInit symSpin := by
    ext y s
    by_cases hy : y = 0
    · subst hy
      rcases fin2_cases s with rfl | rfl
      · simp [gaugeTransform, localizedInit, hadamardSymSpin, symSpin]
      · simp only [gaugeTransform, localizedInit, hadamardSymSpin, symSpin, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zpow_zero, one_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc -Complex.I * (Complex.I * invSqrtTwo)
          _ = -(Complex.I * Complex.I) * invSqrtTwo := by ring
          _ = invSqrtTwo := by rw [Complex.I_mul_I]; ring
    · simp [gaugeTransform, localizedInit, hy]
  rw [← hgauge, lineWalkProb_balancedCoin_gaugeTransform]

private theorem balanced_mulVec (v : Fin 2 → ℂ) :
    (balancedCoin *ᵥ v) 0 = invSqrtTwo * (v 0 + Complex.I * v 1) ∧
    (balancedCoin *ᵥ v) 1 = invSqrtTwo * (Complex.I * v 0 + v 1) := by
  constructor <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem balanced_sym_step1 (x : ℤ) :
    lineWalk balancedCoin (localizedInit symSpin) 1 x =
      if x = -1 then ![(1 + Complex.I) / 2, 0]
      else if x = 1 then ![0, (1 + Complex.I) / 2]
      else 0 := by
  rw [lineWalk_succ, lineWalk_zero]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (balanced_mulVec _).1, (balanced_mulVec _).2, localizedInit, symSpin]
  · by_cases hm1 : x = -1
    · subst hm1
      simp only [show (-1 : ℤ) + 1 = 0 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc invSqrtTwo * (invSqrtTwo + Complex.I * invSqrtTwo)
        _ = (invSqrtTwo * invSqrtTwo) * (1 + Complex.I) := by ring
        _ = (1 + Complex.I) / 2 := by rw [invSqrtTwo_mul_self]; ring
    · have hne : x + 1 ≠ 0 := by omega
      by_cases h1 : x = 1 <;> simp [hm1, h1, hne]
  · by_cases h1 : x = 1
    · subst h1
      simp only [show (1 : ℤ) - 1 = 0 by norm_num, ↓reduceIte, show (1 : ℤ) ≠ -1 by norm_num,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc invSqrtTwo * (Complex.I * invSqrtTwo + invSqrtTwo)
        _ = (invSqrtTwo * invSqrtTwo) * (1 + Complex.I) := by ring
        _ = (1 + Complex.I) / 2 := by rw [invSqrtTwo_mul_self]; ring
    · have hne : x - 1 ≠ 0 := by omega
      by_cases hm1 : x = -1 <;> simp [hm1, h1, hne]

private theorem balanced_sym_step2 (x : ℤ) :
    lineWalk balancedCoin (localizedInit symSpin) 2 x =
      if x = -2 then ![invSqrtTwo * (1 + Complex.I) / 2, 0]
      else if x = 0 then ![invSqrtTwo * (-1 + Complex.I) / 2, invSqrtTwo * (-1 + Complex.I) / 2]
      else if x = 2 then ![0, invSqrtTwo * (1 + Complex.I) / 2]
      else 0 := by
  rw [lineWalk_succ]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (balanced_mulVec _).1, (balanced_mulVec _).2, balanced_sym_step1]
  · by_cases hm2 : x = -2
    · subst hm2; simp; ring
    · by_cases h0 : x = 0
      · subst h0
        simp only [show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) ≠ -1 by norm_num, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
        calc invSqrtTwo * (Complex.I * ((1 + Complex.I) / 2))
          _ = invSqrtTwo * (Complex.I + Complex.I * Complex.I) / 2 := by ring
          _ = invSqrtTwo * (-1 + Complex.I) / 2 := by rw [Complex.I_mul_I]; ring
      · by_cases h2 : x = 2
        · subst h2; simp
        · have ha : x + 1 ≠ -1 := by omega
          have hb : x + 1 ≠ 1 := by omega
          simp [hm2, h0, h2, ha, hb]
  · by_cases hm2 : x = -2
    · subst hm2; simp
    · by_cases h0 : x = 0
      · subst h0
        simp only [show (0 : ℤ) - 1 = -1 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
        calc invSqrtTwo * (Complex.I * ((1 + Complex.I) / 2))
          _ = invSqrtTwo * (Complex.I + Complex.I * Complex.I) / 2 := by ring
          _ = invSqrtTwo * (-1 + Complex.I) / 2 := by rw [Complex.I_mul_I]; ring
      · by_cases h2 : x = 2
        · subst h2; simp; ring
        · have ha : x - 1 ≠ -1 := by omega
          have hb : x - 1 ≠ 1 := by omega
          simp [hm2, h0, h2, ha, hb]

private theorem balanced_sym_step3 (x : ℤ) :
    lineWalk balancedCoin (localizedInit symSpin) 3 x =
      if x = -3 then ![(1 + Complex.I) / 4, 0]
      else if x = -1 then ![-(2 : ℂ)⁻¹, (-1 + Complex.I) / 4]
      else if x = 1 then ![(-1 + Complex.I) / 4, -(2 : ℂ)⁻¹]
      else if x = 3 then ![0, (1 + Complex.I) / 4]
      else 0 := by
  rw [lineWalk_succ]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (balanced_mulVec _).1, (balanced_mulVec _).2, balanced_sym_step2]
  · by_cases hm3 : x = -3
    · subst hm3
      simp only [show (-3 : ℤ) + 1 = -2 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      calc invSqrtTwo * (invSqrtTwo * (1 + Complex.I) / 2)
        _ = (invSqrtTwo * invSqrtTwo) * (1 + Complex.I) / 2 := by ring
        _ = (1 + Complex.I) / 4 := by rw [invSqrtTwo_mul_self]; ring
    · by_cases hm1 : x = -1
      · subst hm1
        simp only [show (-1 : ℤ) + 1 = 0 by norm_num, show (0 : ℤ) ≠ -2 by norm_num, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc invSqrtTwo * (invSqrtTwo * (-1 + Complex.I) / 2 +
              Complex.I * (invSqrtTwo * (-1 + Complex.I) / 2))
          _ = (invSqrtTwo * invSqrtTwo) * (-1 + Complex.I * Complex.I) / 2 := by ring
          _ = -(2 : ℂ)⁻¹ := by rw [invSqrtTwo_mul_self, Complex.I_mul_I]; ring
      · by_cases h1 : x = 1
        · subst h1
          simp only [show (1 : ℤ) + 1 = 2 by norm_num, show (2 : ℤ) ≠ -2 by norm_num,
            show (2 : ℤ) ≠ 0 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
          calc invSqrtTwo * (Complex.I * (invSqrtTwo * (1 + Complex.I) / 2))
            _ = (invSqrtTwo * invSqrtTwo) * (Complex.I + Complex.I * Complex.I) / 2 := by ring
            _ = (-1 + Complex.I) / 4 := by rw [invSqrtTwo_mul_self, Complex.I_mul_I]; ring
        · by_cases h3 : x = 3
          · subst h3; simp
          · have ha : x + 1 ≠ -2 := by omega
            have hb : x + 1 ≠ 0 := by omega
            have hc : x + 1 ≠ 2 := by omega
            simp [hm3, hm1, h1, h3, ha, hb, hc]
  · by_cases hm3 : x = -3
    · subst hm3; simp
    · by_cases hm1 : x = -1
      · subst hm1
        simp only [show (-1 : ℤ) - 1 = -2 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
        calc invSqrtTwo * (Complex.I * (invSqrtTwo * (1 + Complex.I) / 2))
          _ = (invSqrtTwo * invSqrtTwo) * (Complex.I + Complex.I * Complex.I) / 2 := by ring
          _ = (-1 + Complex.I) / 4 := by rw [invSqrtTwo_mul_self, Complex.I_mul_I]; ring
      · by_cases h1 : x = 1
        · subst h1
          simp only [show (1 : ℤ) - 1 = 0 by norm_num, show (0 : ℤ) ≠ -2 by norm_num, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          calc invSqrtTwo * (Complex.I * (invSqrtTwo * (-1 + Complex.I) / 2) +
                invSqrtTwo * (-1 + Complex.I) / 2)
            _ = (invSqrtTwo * invSqrtTwo) * (-1 + Complex.I * Complex.I) / 2 := by ring
            _ = -(2 : ℂ)⁻¹ := by rw [invSqrtTwo_mul_self, Complex.I_mul_I]; ring
        · by_cases h3 : x = 3
          · subst h3
            simp only [show (3 : ℤ) - 1 = 2 by norm_num, show (2 : ℤ) ≠ -2 by norm_num,
              show (2 : ℤ) ≠ 0 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add]
            calc invSqrtTwo * (invSqrtTwo * (1 + Complex.I) / 2)
              _ = (invSqrtTwo * invSqrtTwo) * (1 + Complex.I) / 2 := by ring
              _ = (1 + Complex.I) / 4 := by rw [invSqrtTwo_mul_self]; ring
          · have ha : x - 1 ≠ -2 := by omega
            have hb : x - 1 ≠ 0 := by omega
            have hc : x - 1 ≠ 2 := by omega
            simp [hm3, hm1, h1, h3, ha, hb, hc]

private theorem balanced_sym_step4 (x : ℤ) :
    lineWalk balancedCoin (localizedInit symSpin) 4 x =
      if x = -4 then ![invSqrtTwo * (1 + Complex.I) / 4, 0]
      else if x = -2 then ![invSqrtTwo * (-3 - Complex.I) / 4, invSqrtTwo * (-1 + Complex.I) / 4]
      else if x = 0 then ![invSqrtTwo * (-1 - Complex.I) / 4, invSqrtTwo * (-1 - Complex.I) / 4]
      else if x = 2 then ![invSqrtTwo * (-1 + Complex.I) / 4, invSqrtTwo * (-3 - Complex.I) / 4]
      else if x = 4 then ![0, invSqrtTwo * (1 + Complex.I) / 4]
      else 0 := by
  rw [lineWalk_succ]
  ext s
  rcases fin2_cases s with rfl | rfl <;>
    simp only [lineWalkStep, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      (balanced_mulVec _).1, (balanced_mulVec _).2, balanced_sym_step3]
  · by_cases hm4 : x = -4
    · subst hm4; simp; ring
    · by_cases hm2 : x = -2
      · subst hm2
        simp only [show (-2 : ℤ) + 1 = -1 by norm_num, show (-1 : ℤ) ≠ -3 by norm_num, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc invSqrtTwo * (-(2 : ℂ)⁻¹ + Complex.I * ((-1 + Complex.I) / 4))
          _ = invSqrtTwo * (-2 - Complex.I + Complex.I * Complex.I) / 4 := by ring
          _ = invSqrtTwo * (-3 - Complex.I) / 4 := by rw [Complex.I_mul_I]; ring
      · by_cases h0 : x = 0
        · subst h0
          simp only [hm4, hm2, show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) ≠ -3 by norm_num,
            show (1 : ℤ) ≠ -1 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        · by_cases h2 : x = 2
          · subst h2
            simp only [show (2 : ℤ) + 1 = 3 by norm_num, show (3 : ℤ) ≠ -3 by norm_num,
              show (3 : ℤ) ≠ -1 by norm_num, show (3 : ℤ) ≠ 1 by norm_num, ↓reduceIte,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
            calc invSqrtTwo * (Complex.I * ((1 + Complex.I) / 4))
              _ = invSqrtTwo * (Complex.I + Complex.I * Complex.I) / 4 := by ring
              _ = invSqrtTwo * (-1 + Complex.I) / 4 := by rw [Complex.I_mul_I]; ring
          · by_cases h4 : x = 4
            · subst h4; simp
            · have ha : x + 1 ≠ -3 := by omega
              have hb : x + 1 ≠ -1 := by omega
              have hc : x + 1 ≠ 1 := by omega
              have hd : x + 1 ≠ 3 := by omega
              simp [hm4, hm2, h0, h2, h4, ha, hb, hc, hd]
  · by_cases hm4 : x = -4
    · subst hm4; simp
    · by_cases hm2 : x = -2
      · subst hm2
        simp only [show (-2 : ℤ) - 1 = -3 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
        calc invSqrtTwo * (Complex.I * ((1 + Complex.I) / 4))
          _ = invSqrtTwo * (Complex.I + Complex.I * Complex.I) / 4 := by ring
          _ = invSqrtTwo * (-1 + Complex.I) / 4 := by rw [Complex.I_mul_I]; ring
      · by_cases h0 : x = 0
        · subst h0
          simp only [hm4, hm2, show (0 : ℤ) - 1 = -1 by norm_num, show (-1 : ℤ) ≠ -3 by norm_num,
            ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        · by_cases h2 : x = 2
          · subst h2
            simp only [show (2 : ℤ) - 1 = 1 by norm_num, show (1 : ℤ) ≠ -3 by norm_num,
              show (1 : ℤ) ≠ -1 by norm_num, ↓reduceIte, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            calc invSqrtTwo * (Complex.I * ((-1 + Complex.I) / 4) + -(2 : ℂ)⁻¹)
              _ = invSqrtTwo * (-2 - Complex.I + Complex.I * Complex.I) / 4 := by ring
              _ = invSqrtTwo * (-3 - Complex.I) / 4 := by rw [Complex.I_mul_I]; ring
          · by_cases h4 : x = 4
            · subst h4; simp; ring
            · have ha : x - 1 ≠ -3 := by omega
              have hb : x - 1 ≠ -1 := by omega
              have hc : x - 1 ≠ 1 := by omega
              have hd : x - 1 ≠ 3 := by omega
              simp [hm4, hm2, h0, h2, h4, ha, hb, hc, hd]

private theorem norm_sq_add_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

/-- Exact verification of Table 4 (`tab:balanced-line`, `main.tex:501-512`) under the repaired
symmetric initial spin `symSpin = (1/√2)[1, 1]ᵀ` with the `Y`-coin for steps `t = 0..4`
(`n = 1, ..., 5`). -/
theorem table4_balanced_repaired :
    (lineWalkProb balancedCoin (localizedInit symSpin) 0 0 = 1) ∧
    (lineWalkProb balancedCoin (localizedInit symSpin) 1 (-1) = 1 / 2 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 1 1 = 1 / 2) ∧
    (lineWalkProb balancedCoin (localizedInit symSpin) 2 (-2) = 1 / 4 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 2 0 = 1 / 2 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 2 2 = 1 / 4) ∧
    (lineWalkProb balancedCoin (localizedInit symSpin) 3 (-3) = 1 / 8 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 3 (-1) = 3 / 8 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 3 1 = 3 / 8 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 3 3 = 1 / 8) ∧
    (lineWalkProb balancedCoin (localizedInit symSpin) 4 (-4) = 1 / 16 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 4 (-2) = 6 / 16 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 4 0 = 2 / 16 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 4 2 = 6 / 16 ∧
      lineWalkProb balancedCoin (localizedInit symSpin) 4 4 = 1 / 16) := by
  have hn1pI : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [show (1 + Complex.I : ℂ) = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I by simp,
      norm_sq_add_I]
    norm_num
  have hnm1pI : ‖(-1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [show (-1 + Complex.I : ℂ) = ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I by simp,
      norm_sq_add_I]
    norm_num
  have hnm1mI : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [show (-1 - Complex.I : ℂ) = ((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_sq_add_I]
    norm_num
  have hnm3mI : ‖(-3 - Complex.I : ℂ)‖ ^ 2 = 10 := by
    rw [show (-3 - Complex.I : ℂ) = ((-3 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_sq_add_I]
    norm_num
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [lineWalkProb_eq, localizedInit, symSpin, norm_invSqrtTwo_sq]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step1, div_pow, hn1pI]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step1, div_pow, hn1pI]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step2, div_pow, mul_pow, norm_invSqrtTwo_sq, hn1pI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step2, div_pow, mul_pow, norm_invSqrtTwo_sq, hnm1pI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step2, div_pow, mul_pow, norm_invSqrtTwo_sq, hn1pI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step3, div_pow, hn1pI]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step3, div_pow, hnm1pI]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step3, div_pow, hnm1pI]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step3, div_pow, hn1pI]; norm_num
  · simp [lineWalkProb_eq, balanced_sym_step4, div_pow, mul_pow, norm_invSqrtTwo_sq, hn1pI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step4, div_pow, mul_pow, norm_invSqrtTwo_sq, hnm3mI,
      hnm1pI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step4, div_pow, mul_pow, norm_invSqrtTwo_sq, hnm1mI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step4, div_pow, mul_pow, norm_invSqrtTwo_sq, hnm3mI,
      hnm1pI]
    norm_num
  · simp [lineWalkProb_eq, balanced_sym_step4, div_pow, mul_pow, norm_invSqrtTwo_sq, hn1pI]
    norm_num

end Papers.arxiv_1511_06278
