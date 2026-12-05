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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.SymmDiff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Quantum Semantics in Classical Gremlin Traversals (Frequentist Spin)

This module formalizes Section 4 ("Quantum Semantics in Classical Traversals") of Rodriguez and
Watkins, *Quantum Walks with Gremlin* (`arXiv:1511.06278`,
`main.tex`, lines 656–876).

## Main definitions

- `Papers.arxiv_1511_06278.spinMerge`, `spinShift`, `spinSplit`, `spinNorm`: frequentist
  spin-vector operations for `k`-branch Gremlin traversals (`main.tex:688-695, 777-778`).
- `Papers.arxiv_1511_06278.spinIntersect`, `spinSymDiffSum`, `spinSymDiffCount`: intersection
  and symmetric-difference spin filter predicates (`main.tex:721-735, 745, 760`).
- `Papers.arxiv_1511_06278.multiBranchSpin`: merged vertex spin after
  `sack(split).union(shift e_0 . branch_0, ..., shift e_{k-1} . branch_{k-1}).barrier()`
  (`main.tex:701-707, 807-814`).
- `Papers.arxiv_1511_06278.toyGraphEdgeCount`: the 4-vertex, 8-edge property graph of
  Figure 7 (`main.tex:678-824`).
- `Papers.arxiv_1511_06278.globalDiffSet` and `statelessDiffSpin`: global side-effect
  `aggregate`/`where` difference versus stateless spin-based encoding (`main.tex:832-855`).

## Main results

- `Papers.arxiv_1511_06278.multiBranchSpin_apply`: exact branch-multiplicity characterization
  $\varsigma(w)_j = (\sum_i s_{0,i}) \cdot m_j(v_0, w)$.
- `Papers.arxiv_1511_06278.spinIntersect_multiBranchSpin_iff`: spin `intersect` equals the
  exact `k`-way reachability intersection (`main.tex:721-755`).
- `Papers.arxiv_1511_06278.spinSymDiffSum_iff_spinSymDiffCount_of_ne_zero`,
  `spinSymDiffSum_zero_not_count`, and `spinSymDiff_two_eq_symmDiff`: equivalence between the
  sum-equation and nonzero-count definitions on active traversers, zero-vector boundary note,
  and exact equality with `symmDiff` for two branches (`main.tex:729-772`).
- `Papers.arxiv_1511_06278.statelessDiffFilter_eq_globalDiffSet`: exact equivalence between
  the stateless spin traversal and the global `aggregate`/`where` traversal on every finite
  directed multigraph (`main.tex:828-856`).
-/

public section

namespace Papers.arxiv_1511_06278

open scoped BigOperators

/-! ### Section 4.1: Frequentist spin primitives (`merge`, `shift`, `split`, `norm`) -/

/-- Pairwise vector addition merging two `k`-dimensional frequentist spin vectors
(`main.tex:688-689`). -/
def spinMerge {k : ℕ} (a b : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ a i + b i

/-- Entrywise multiplication shifting/projecting a `k`-dimensional spin vector by a mask `b`
(`main.tex:690-691`). -/
def spinShift {k : ℕ} (a b : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ a i * b i

/-- Frequentist split operator copying the total bulk $\sum_j a_j$ into every branch coordinate
(`main.tex:692-693`). -/
def spinSplit {k : ℕ} (a : Fin k → ℕ) : Fin k → ℕ :=
  fun _ ↦ ∑ j : Fin k, a j

/-- Standard `j`-th basis projection mask `e_j : Fin k → ℕ` (`1` at `j`, `0` elsewhere). -/
def basisMask {k : ℕ} (j : Fin k) : Fin k → ℕ :=
  fun i ↦ if i = j then 1 else 0

/-- Frequentist spin-collapse (`norm`) operator folding the total bulk into coordinate `0` and
zeroing all remaining coordinates (`main.tex:777-778`). -/
def spinNorm {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ if i = ⟨0, hk⟩ then ∑ j : Fin k, a j else 0

/-- Coordinate evaluation of `spinMerge`. -/
@[simp]
theorem spinMerge_apply {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) :
    spinMerge a b i = a i + b i := by
  rfl

/-- Coordinate evaluation of `spinShift`. -/
@[simp]
theorem spinShift_apply {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) :
    spinShift a b i = a i * b i := by
  rfl

/-- Coordinate evaluation of `spinSplit`. -/
@[simp]
theorem spinSplit_apply {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    spinSplit a i = ∑ j : Fin k, a j := by
  rfl

/-- Coordinate evaluation of `basisMask`. -/
@[simp]
theorem basisMask_apply {k : ℕ} (j i : Fin k) :
    basisMask j i = if i = j then 1 else 0 := by
  rfl

/-- Total bulk of a basis mask is `1`. -/
theorem sum_basisMask {k : ℕ} (j : Fin k) :
    ∑ i : Fin k, basisMask j i = 1 := by
  simp [basisMask]

/-- `spinNorm` preserves total bulk across all coordinates (`main.tex:773-801`). -/
theorem sum_spinNorm {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) :
    ∑ i : Fin k, spinNorm hk a i = ∑ j : Fin k, a j := by
  simp [spinNorm]

/-- `spinNorm` collapses every coordinate beyond index `0` to `0` (`main.tex:777-778`). -/
theorem spinNorm_eq_zero_of_ne_zero {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ) {i : Fin k}
    (hi : i ≠ ⟨0, hk⟩) :
    spinNorm hk a i = 0 := by
  simp [spinNorm, hi]

/-! ### Intersection and symmetric-difference spin predicates -/

/-- Spin intersection predicate (`main.tex:721-727`): every branch component is positive. -/
def spinIntersect {k : ℕ} (s : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, 0 < s i

/-- The Gremlin filter `not(sack().unfold().is(eq(0)))` (`main.tex:745`) is equivalent to
`spinIntersect`. -/
theorem spinIntersect_iff_not_exists_zero {k : ℕ} (s : Fin k → ℕ) :
    spinIntersect s ↔ ¬ ∃ i : Fin k, s i = 0 := by
  simp only [spinIntersect, not_exists, Nat.pos_iff_ne_zero]

/-- Symbolic symmetric-difference predicate from `main.tex:729-735`:
some component equals the sum of all components ($\exists i,\, s_i = \sum_j s_j$). -/
def spinSymDiffSum {k : ℕ} (s : Fin k → ℕ) : Prop :=
  ∃ i : Fin k, s i = ∑ j : Fin k, s j

/-- Gremlin filter symmetric-difference predicate from `main.tex:760`:
one and only one spin component is strictly positive. -/
def spinSymDiffCount {k : ℕ} (s : Fin k → ℕ) : Prop :=
  (Finset.univ.filter fun i : Fin k ↦ 0 < s i).card = 1

/-- On every nonzero frequentist spin vector (which holds for every active merged traverser after
`barrier()`), the symbolic sum formula (`main.tex:732`) and the Gremlin positive-count filter
(`main.tex:760`) are equivalent. -/
theorem spinSymDiffSum_iff_spinSymDiffCount_of_ne_zero {k : ℕ} {s : Fin k → ℕ} (hs : s ≠ 0) :
    spinSymDiffSum s ↔ spinSymDiffCount s := by
  have hsum_pos : 0 < ∑ j : Fin k, s j := by
    by_contra h
    have hzero : ∑ j : Fin k, s j = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hzero
    apply hs
    ext i
    exact hzero i (Finset.mem_univ i)
  constructor
  · rintro ⟨i, hi⟩
    have hother : ∀ j : Fin k, j ≠ i → s j = 0 := by
      intro j hj
      have hsplit : ∑ x : Fin k, s x = s i + ∑ x ∈ Finset.univ.erase i, s x :=
        (Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)).symm
      have hrem : ∑ x ∈ Finset.univ.erase i, s x = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hrem
      exact hrem j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hsi : 0 < s i := by omega
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ 0 < s j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hpos
        by_contra hne
        have := hother j hne
        omega
      · rintro rfl
        exact hsi
    simp [spinSymDiffCount, hfilt]
  · intro hcard
    rw [spinSymDiffCount, Finset.card_eq_one] at hcard
    rcases hcard with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    symm
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
    by_contra hne
    have hpos : 0 < s j := Nat.pos_of_ne_zero hne
    have hmem : j ∈ Finset.univ.filter (fun x : Fin k ↦ 0 < s x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
    rw [hi, Finset.mem_singleton] at hmem
    exact hj hmem

/-- Formalization note (`main.tex:732` vs. `main.tex:760`): on the zero vector `0 : Fin k → ℕ`
(for `0 < k`), the sum formula `∃ i, s i = ∑ j, s j` holds spuriously while the Gremlin filter
`count(> 0) = 1` rejects `0`. -/
theorem spinSymDiffSum_zero_not_count {k : ℕ} (hk : 0 < k) :
    spinSymDiffSum (0 : Fin k → ℕ) ∧ ¬ spinSymDiffCount (0 : Fin k → ℕ) := by
  refine ⟨⟨⟨0, hk⟩, by simp⟩, ?_⟩
  simp [spinSymDiffCount]

/-! ### General `k`-branch frequentist spin traversal -/

/-- Merged vertex spin vector at `w` produced by running the `k`-branch Gremlin traversal
`withSack(s₀, merge).V(v₀).sack(split).union(shift e_j . branch_j).barrier()`,
where `m j v₀ w` is the number of branch-`j` paths/edges from `v₀` to `w`
(`main.tex:701-708, 807-814`). -/
def multiBranchSpin {V : Type*} {k : ℕ} (m : Fin k → V → V → ℕ)
    (v₀ : V) (s₀ : Fin k → ℕ) (w : V) : Fin k → ℕ :=
  fun i ↦ ∑ j : Fin k, m j v₀ w * spinShift (spinSplit s₀) (basisMask j) i

/-- Exact branch-multiplicity characterization: the `j`-th spin component at vertex `w` equals the
initial total bulk times the branch-`j` edge/path multiplicity `m j v₀ w`. -/
theorem multiBranchSpin_apply {V : Type*} {k : ℕ} (m : Fin k → V → V → ℕ)
    (v₀ : V) (s₀ : Fin k → ℕ) (w : V) (j : Fin k) :
    multiBranchSpin m v₀ s₀ w j = (∑ i : Fin k, s₀ i) * m j v₀ w := by
  simp only [multiBranchSpin, spinShift_apply, spinSplit_apply, basisMask_apply]
  rw [Finset.sum_eq_single j]
  · simp [Nat.mul_comm]
  · intro b _ hbj
    simp [Ne.symm hbj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Starting from any unit basis spin `basisMask j₀` (such as `[1, 0]` or `[1, 0, 0]`), the merged
spin vector at `w` directly records the exact branch multiplicities `fun j ↦ m j v₀ w`. -/
theorem multiBranchSpin_basisMask {V : Type*} {k : ℕ} (m : Fin k → V → V → ℕ)
    (v₀ : V) (j₀ : Fin k) (w : V) (j : Fin k) :
    multiBranchSpin m v₀ (basisMask j₀) w j = m j v₀ w := by
  rw [multiBranchSpin_apply, sum_basisMask, one_mul]

/-- Exactness of spin-based intersection (`main.tex:721-755`): for positive initial bulk, a vertex
`w` passes `spinIntersect` iff it is reachable along every branch `j : Fin k`. -/
theorem spinIntersect_multiBranchSpin_iff {V : Type*} {k : ℕ} (m : Fin k → V → V → ℕ)
    (v₀ : V) {s₀ : Fin k → ℕ} (hs₀ : 0 < ∑ i : Fin k, s₀ i) (w : V) :
    spinIntersect (multiBranchSpin m v₀ s₀ w) ↔
      w ∈ ⋂ j : Fin k, {u : V | 0 < m j v₀ u} := by
  simp only [spinIntersect, multiBranchSpin_apply, Set.mem_iInter, Set.mem_ofPred_eq]
  exact forall_congr' fun j ↦
    ⟨fun h ↦ Nat.pos_of_mul_pos_left h, fun h ↦ Nat.mul_pos hs₀ h⟩

/-- Exactness of spin-based symmetric-difference count (`main.tex:756-772`): for positive initial
bulk, a vertex `w` passes `spinSymDiffCount` iff it is reachable along exactly one branch. -/
theorem spinSymDiffCount_multiBranchSpin_iff {V : Type*} {k : ℕ} (m : Fin k → V → V → ℕ)
    (v₀ : V) {s₀ : Fin k → ℕ} (hs₀ : 0 < ∑ i : Fin k, s₀ i) (w : V) :
    spinSymDiffCount (multiBranchSpin m v₀ s₀ w) ↔
      (Finset.univ.filter fun j : Fin k ↦ 0 < m j v₀ w).card = 1 := by
  simp only [spinSymDiffCount, multiBranchSpin_apply]
  have hfilt :
      (Finset.univ.filter fun j : Fin k ↦ 0 < (∑ i : Fin k, s₀ i) * m j v₀ w) =
        Finset.univ.filter fun j : Fin k ↦ 0 < m j v₀ w := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ Nat.pos_of_mul_pos_left h, fun h ↦ Nat.mul_pos hs₀ h⟩
  rw [hfilt]

/-- For two branches (`k = 2`) and positive initial bulk, the spin symmetric-difference filter
recovers the exact set-theoretic symmetric difference `symmDiff R₀ R₁` (`main.tex:729-772`). -/
theorem spinSymDiff_two_eq_symmDiff {V : Type*} (m : Fin 2 → V → V → ℕ)
    (v₀ : V) {s₀ : Fin 2 → ℕ} (hs₀ : 0 < ∑ i : Fin 2, s₀ i) :
    {w : V | spinSymDiffCount (multiBranchSpin m v₀ s₀ w)} =
      symmDiff {w : V | 0 < m 0 v₀ w} {w : V | 0 < m 1 v₀ w} := by
  ext w
  simp only [Set.mem_ofPred_eq, spinSymDiffCount_multiBranchSpin_iff m v₀ hs₀, Set.mem_symmDiff]
  have hcard :
      (Finset.univ.filter fun j : Fin 2 ↦ 0 < m j v₀ w).card =
        (if 0 < m 0 v₀ w then 1 else 0) + (if 0 < m 1 v₀ w then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_two]
  rw [hcard]
  by_cases h0 : 0 < m 0 v₀ w <;> by_cases h1 : 0 < m 1 v₀ w <;> simp [h0, h1]

/-! ### Exact verification of the 4-vertex / 8-edge property graph (`main.tex:678-824`) -/

/-- Edge multiplicities of the 4-vertex, 8-edge property graph of Figure 7 (`main.tex:678-824`),
with labels `0 = read`, `1 = wrote`, `2 = liked` and vertices `0, 1, 2, 3`. -/
def toyGraphEdgeCount (l : Fin 3) (u v : Fin 4) : ℕ :=
  match l.val, u.val, v.val with
  | 0, 0, 1 => 1
  | 0, 0, 2 => 1
  | 0, 0, 3 => 2
  | 1, 0, 1 => 1
  | 2, 0, 1 => 1
  | 2, 0, 2 => 1
  | 2, 0, 3 => 1
  | _, _, _ => 0

/-- The toy property graph of Figure 7 has exactly 8 directed edges (`main.tex:681`). -/
theorem toyGraph_total_edges :
    ∑ l : Fin 3, ∑ u : Fin 4, ∑ v : Fin 4, toyGraphEdgeCount l u v = 8 := by
  decide

/-- Two-branch (`read`, `wrote`) restriction of `toyGraphEdgeCount`. -/
def toyGraphTwoBranch : Fin 2 → Fin 4 → Fin 4 → ℕ :=
  fun l u v ↦ toyGraphEdgeCount ⟨l.val, Nat.lt_trans l.isLt (by decide)⟩ u v

/-- Exact 2-branch output on Figure 7 (`main.tex:714-716`):
`v[1] ↦ [1, 1]`, `v[2] ↦ [1, 0]`, `v[3] ↦ [2, 0]`, `v[0] ↦ [0, 0]`. -/
theorem toyGraph_twoBranch_output :
    multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) 0 = ![0, 0] ∧
    multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) 1 = ![1, 1] ∧
    multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) 2 = ![1, 0] ∧
    multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) 3 = ![2, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [multiBranchSpin_basisMask, toyGraphTwoBranch, toyGraphEdgeCount]

/-- Exact 2-branch intersection and `norm` collapse on Figure 7 (`main.tex:752, 799`):
only `v[1]` passes `spinIntersect`, and `spinNorm` collapses its spin `[1, 1]` to `[2, 0]`. -/
theorem toyGraph_twoBranch_intersect_and_norm :
    {w : Fin 4 | spinIntersect (multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) w)} = {1} ∧
    spinNorm (by decide : 0 < 2) (multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) 1) =
      ![2, 0] := by
  constructor
  · ext w
    fin_cases w <;>
      simp [spinIntersect, multiBranchSpin_basisMask, toyGraphTwoBranch, toyGraphEdgeCount,
        Fin.forall_fin_two]
  · ext i
    fin_cases i <;>
      simp [spinNorm, multiBranchSpin_basisMask, toyGraphTwoBranch, toyGraphEdgeCount,
        Fin.sum_univ_two]

/-- Exact 2-branch symmetric difference on Figure 7 (`main.tex:768-769`):
vertices `v[2]` and `v[3]` pass `spinSymDiffCount`. -/
theorem toyGraph_twoBranch_symDiff :
    {w : Fin 4 | spinSymDiffCount (multiBranchSpin toyGraphTwoBranch 0 (basisMask 0) w)} =
      {2, 3} := by
  rw [spinSymDiff_two_eq_symmDiff toyGraphTwoBranch 0 (by simp)]
  ext w
  fin_cases w <;>
    simp [Set.mem_symmDiff, toyGraphTwoBranch, toyGraphEdgeCount]

/-- Exact 3-branch (`read`, `wrote`, `liked`) output on Figure 7 (`main.tex:820-822`):
`v[1] ↦ [1, 1, 1]`, `v[2] ↦ [1, 0, 1]`, `v[3] ↦ [2, 0, 1]`. -/
theorem toyGraph_threeBranch_output :
    multiBranchSpin toyGraphEdgeCount 0 (basisMask 0) 1 = ![1, 1, 1] ∧
    multiBranchSpin toyGraphEdgeCount 0 (basisMask 0) 2 = ![1, 0, 1] ∧
    multiBranchSpin toyGraphEdgeCount 0 (basisMask 0) 3 = ![2, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [multiBranchSpin_basisMask, toyGraphEdgeCount]

/-- On 3 branches, `spinSymDiffCount` implements 1-of-3 exclusive reachability rather than
iterated parity symmetric difference: vertex `v[1]` (spin `[1, 1, 1]`) lies in
`symmDiff (symmDiff R₀ R₁) R₂` but fails `spinSymDiffCount` (`main.tex:820`). -/
theorem toyGraph_threeBranch_symDiff_vs_iterated :
    (1 : Fin 4) ∈
      symmDiff (symmDiff {w | 0 < toyGraphEdgeCount 0 0 w} {w | 0 < toyGraphEdgeCount 1 0 w})
        {w | 0 < toyGraphEdgeCount 2 0 w} ∧
    ¬ spinSymDiffCount (multiBranchSpin toyGraphEdgeCount 0 (basisMask 0) 1) := by
  constructor
  · simp only [Set.mem_symmDiff, Set.mem_ofPred_eq]
    decide
  · rw [spinSymDiffCount_multiBranchSpin_iff toyGraphEdgeCount 0 (by simp)]
    decide

/-! ### Section 4.2: Distributing global `aggregate`/`where` across local traverser spin -/

/-- Global side-effect traversal output (`main.tex:836-837`), generalized to any two directed
multigraph step kernels `m₁, m₂ : V → V → ℕ`: vertices reachable via `m₁` followed by `m₂` that
are not directly reachable via `m₁` (for `m₁ = m₂ = knows`, friends-of-friends who are not
direct friends). -/
def globalDiffSet {V : Type*} (m₁ m₂ : V → V → ℕ) (v₀ : V) : Set V :=
  {w : V | (∃ u : V, 0 < m₁ v₀ u ∧ 0 < m₂ u w) ∧ m₁ v₀ w = 0}

/-- Merged spin vector at vertex `w` after the purely functional spin traversal
`V(v₀).step(m₁).sack(split).union(shift [1,0], shift [0,1].step(m₂)).barrier()`
(`main.tex:845-851`). -/
def statelessDiffSpin {V : Type*} [Fintype V] (m₁ m₂ : V → V → ℕ) (v₀ w : V) : Fin 2 → ℕ :=
  spinMerge
    (fun i ↦ m₁ v₀ w * spinShift (spinSplit (basisMask (0 : Fin 2))) (basisMask 0) i)
    (fun i ↦ ∑ u : V, m₁ v₀ u * m₂ u w *
      spinShift (spinSplit (basisMask (0 : Fin 2))) (basisMask 1) i)

/-- Coordinate `0` of `statelessDiffSpin` records the exact direct-step multiplicity `m₁ v₀ w`. -/
@[simp]
theorem statelessDiffSpin_zero {V : Type*} [Fintype V] (m₁ m₂ : V → V → ℕ) (v₀ w : V) :
    statelessDiffSpin m₁ m₂ v₀ w 0 = m₁ v₀ w := by
  simp [statelessDiffSpin, spinMerge, spinShift, spinSplit, basisMask]

/-- Coordinate `1` of `statelessDiffSpin` records the exact two-step path count
$\sum_u m_1(v_0, u)\, m_2(u, w)$. -/
@[simp]
theorem statelessDiffSpin_one {V : Type*} [Fintype V] (m₁ m₂ : V → V → ℕ) (v₀ w : V) :
    statelessDiffSpin m₁ m₂ v₀ w 1 = ∑ u : V, m₁ v₀ u * m₂ u w := by
  simp [statelessDiffSpin, spinMerge, spinShift, spinSplit, basisMask]

/-- Main equivalence theorem for Section 4.2 (`main.tex:828-856`): on every finite directed
multigraph, the stateless spin traversal filtered by `sack[0] = 0` on active merged traversers
(`s w ≠ 0`) returns the exact same vertex set as the global side-effect `aggregate`/`where`
traversal `globalDiffSet m₁ m₂ v₀`. -/
theorem statelessDiffFilter_eq_globalDiffSet {V : Type*} [Fintype V]
    (m₁ m₂ : V → V → ℕ) (v₀ : V) :
    {w : V | statelessDiffSpin m₁ m₂ v₀ w ≠ 0 ∧ statelessDiffSpin m₁ m₂ v₀ w 0 = 0} =
      globalDiffSet m₁ m₂ v₀ := by
  ext w
  simp only [Set.mem_ofPred_eq, globalDiffSet, statelessDiffSpin_zero]
  constructor
  · rintro ⟨hne, h0⟩
    refine ⟨?_, h0⟩
    have h1_ne : statelessDiffSpin m₁ m₂ v₀ w 1 ≠ 0 := by
      intro h1
      apply hne
      ext i
      fin_cases i
      · simpa using h0
      · exact h1
    rw [statelessDiffSpin_one] at h1_ne
    have h1_pos : 0 < ∑ u : V, m₁ v₀ u * m₂ u w := Nat.pos_of_ne_zero h1_ne
    rcases Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1_pos) with ⟨u, _, hu⟩
    exact ⟨u, Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hu).1,
      Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hu).2⟩
  · rintro ⟨⟨u, hu1, hu2⟩, h0⟩
    refine ⟨?_, h0⟩
    intro hzero
    have h1 : statelessDiffSpin m₁ m₂ v₀ w 1 = 0 := congr_fun hzero 1
    rw [statelessDiffSpin_one] at h1
    have hpos : 0 < m₁ v₀ u * m₂ u w := Nat.mul_pos hu1 hu2
    have hle : m₁ v₀ u * m₂ u w ≤ ∑ x : V, m₁ v₀ x * m₂ x w :=
      Finset.single_le_sum (f := fun x ↦ m₁ v₀ x * m₂ x w)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    omega

/-- Specialization to friends-of-friends who are not friends (`m₁ = m₂ = knows`,
`main.tex:832-855`). -/
theorem friendsOfFriends_stateless_eq_global {V : Type*} [Fintype V]
    (knows : V → V → ℕ) (v₀ : V) :
    {w : V | statelessDiffSpin knows knows v₀ w ≠ 0 ∧ statelessDiffSpin knows knows v₀ w 0 = 0} =
      {w : V | (∃ u : V, 0 < knows v₀ u ∧ 0 < knows u w) ∧ knows v₀ w = 0} :=
  statelessDiffFilter_eq_globalDiffSet knows knows v₀

/-- Concrete non-vacuity witness for Section 4.2: a 4-person `knows` graph where vertex `0`
knows `1` and `2`, `1` knows `2` and `3`, and `2` knows `3`, so the unique friend-of-a-friend
who is not a direct friend is `3` (with two 2-step paths). -/
theorem friendsOfFriends_nonvacuity_witness :
    let knows : Fin 4 → Fin 4 → ℕ := fun u v ↦
      if (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 3) then 1 else 0
    {w : Fin 4 | statelessDiffSpin knows knows 0 w ≠ 0 ∧ statelessDiffSpin knows knows 0 w 0 = 0} =
      {3} ∧ statelessDiffSpin knows knows 0 3 1 = 2 := by
  intro knows
  constructor
  · rw [friendsOfFriends_stateless_eq_global]
    ext w
    fin_cases w <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide
  · rw [statelessDiffSpin_one]
    decide

end Papers.arxiv_1511_06278
