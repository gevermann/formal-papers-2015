module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Walter Murray, "Finding
   a Hamiltonian cycle by finding the global minimizer of a linearly constrained problem",
   arXiv:1503.01815, https://arxiv.org/abs/1503.01815. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1503_01815.Defs
public import PaperLib.Combinatorics.Digraph.BipartiteCycle
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arc Deletion, Vertex Deflation, Rebalancing LP, and 1-Factor Rounding

This module formalizes Section 5 (`Deletion and deflation` and `Rounding`,
`dipa_algorithm_revised_final.tex:606-689`) of Haythorpe and Murray (`arXiv:1503.01815v2`):

1. **Arc deletion & stochastic rebalancing**: `Digraph.deleteArc` helpers and `stochasticRebalance`.
2. **Deflation & cycle correspondence**: doubly stochastic forcing (`P i j = 1`), no `(j, i)`
   after `(i, j)` in length `≥ 3` cycles, `deflateDigraph`, `liftIndexedCycleOfDeflate`, and
   `projectIndexedCycleToDeflate`.
3. **Residuals & rebalancing LP** (`eq-LP_scaling1`–`eq-LP_scaling4`): `scalingResidual`,
   `deflateMatrix` row/col residuals, `ScalingLPFeasible`, `scalingLPObj`, `γ = 1` / `γ = 0`
   recovery and characterization, and the forced-zero obstruction.
4. **Rounding & 1-factors**: permutation extraction for binary doubly stochastic matrices,
   `indexedCycle_iff_transitive_of_perm`, and `not_single_cycle_fin_four`.

## Main declarations

* `Papers.«arxiv-1503.01815».not_deleteArc_adj_self`,
  `Papers.«arxiv-1503.01815».deleteArc_isLoopless`,
  `Papers.«arxiv-1503.01815».stochasticRebalance`
* `Papers.«arxiv-1503.01815».eq_zero_of_mem_doublyStochastic_of_eq_one`,
  `Papers.«arxiv-1503.01815».deflateDigraph`,
  `Papers.«arxiv-1503.01815».liftIndexedCycleOfDeflate`,
  `Papers.«arxiv-1503.01815».projectIndexedCycleToDeflate`
* `Papers.«arxiv-1503.01815».scalingResidual`, `Papers.«arxiv-1503.01815».deflateMatrix`,
  `Papers.«arxiv-1503.01815».ScalingLPFeasible`, `Papers.«arxiv-1503.01815».scalingLPObj`,
  `Papers.«arxiv-1503.01815».scalingLP_gamma_zero_iff_of_xMin_zero`,
  `Papers.«arxiv-1503.01815».scalingLP_no_gamma_zero_of_forced_zero`,
  `Papers.«arxiv-1503.01815».scalingLP_sign_discrepancy`
* `Papers.«arxiv-1503.01815».indexedCycle_iff_transitive_of_perm`,
  `Papers.«arxiv-1503.01815».not_single_cycle_fin_four`

## Source correspondence

* Section 5 (`dipa_algorithm_revised_final.tex:606-689`, `eq-LP_scaling1`–`eq-LP_scaling4`)

## Formalization notes

Line `619` writes `x = xbar + v - u` in prose, whereas equations `eq-LP_scaling2`–`eq-LP_scaling3`
(`626-627`) use `u - v`, corresponding to `x = xbar + u - v`; see
`Papers.«arxiv-1503.01815».scalingLP_sign_discrepancy` and `Papers/arxiv-1503.01815/README.md`.
-/

public section

namespace Papers.arxiv_1503_01815

open Matrix Finset

section DeletionAndRebalancing

/-- The deleted arc `(u, v)` is not adjacent in `D.deleteArc u v`. -/
theorem not_deleteArc_adj_self {V : Type*} (D : Digraph V) (u v : V) :
    ¬(D.deleteArc u v).Adj u v := by simp

/-- Arc deletion preserves looplessness. -/
theorem deleteArc_isLoopless {V : Type*} {D : Digraph V} (hD : D.IsLoopless) (u v : V) :
    (D.deleteArc u v).IsLoopless := hD.anti (Digraph.deleteArc_le D u v)

/-- Stochastic row rebalancing (`dipa_algorithm_revised_final.tex:614-615`): deleting a subset `Kᶜ`
of total weight `s < 1` from a nonnegative row summing to `1` and scaling kept entries on `K` by
`(1 - s)⁻¹` restores sum `1` and never decreases any entry. -/
theorem stochasticRebalance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx_nn : ∀ j, 0 ≤ x j) (hx_sum : ∑ j, x j = 1)
    (K : Finset ι) (hs : ∑ j ∈ Kᶜ, x j < 1) :
    (∀ j ∈ K, 0 ≤ (1 - ∑ k ∈ Kᶜ, x k)⁻¹ * x j) ∧
      (∑ j ∈ K, (1 - ∑ k ∈ Kᶜ, x k)⁻¹ * x j = 1) ∧
      (∀ j, x j ≤ (1 - ∑ k ∈ Kᶜ, x k)⁻¹ * x j) := by
  set s : ℝ := ∑ k ∈ Kᶜ, x k
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ hx_nn k
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs
  have hinv : 1 ≤ (1 - s)⁻¹ := by
    rw [le_inv_comm₀ zero_lt_one h1s_pos, inv_one]; exact sub_le_self 1 hs_nn
  have hsum_K : ∑ j ∈ K, x j = 1 - s := by linarith [Finset.sum_add_sum_compl K x]
  refine ⟨fun j _ ↦ mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hx_nn j), ?_, fun j ↦ ?_⟩
  · rw [← Finset.mul_sum, hsum_K, inv_mul_cancel₀ h1s_pos.ne']
  · simpa using mul_le_mul_of_nonneg_right hinv (hx_nn j)

/-- Single-arc specialization of `stochasticRebalance` when deleting one entry `j₀` with
`x j₀ < 1`. -/
theorem stochasticRebalance_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx_nn : ∀ j, 0 ≤ x j) (hx_sum : ∑ j, x j = 1)
    (j₀ : ι) (hj₀ : x j₀ < 1) :
    (∀ j ∈ ({j₀}ᶜ : Finset ι), 0 ≤ (1 - x j₀)⁻¹ * x j) ∧
      (∑ j ∈ ({j₀}ᶜ : Finset ι), (1 - x j₀)⁻¹ * x j = 1) ∧
      (∀ j, x j ≤ (1 - x j₀)⁻¹ * x j) := by
  have hs : ∑ k ∈ ({j₀}ᶜ : Finset ι)ᶜ, x k = x j₀ := by simp
  simpa [hs] using stochasticRebalance hx_nn hx_sum ({j₀}ᶜ : Finset ι) (by simpa [hs] using hj₀)

end DeletionAndRebalancing

section DeflationCorrespondence

/-- Fixing `P i j = 1` in a doubly stochastic matrix forces all other entries in row `i` to `0`. -/
theorem row_eq_zero_of_mem_doublyStochastic_of_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V) {i j : V} (hij : P i j = 1)
    {k : V} (hk : k ≠ j) : P i k = 0 := by
  have hrow := sum_row_of_mem_doublyStochastic hP i
  have hnn : ∀ l : V, 0 ≤ P i l := fun l ↦ nonneg_of_mem_doublyStochastic hP
  have hle : P i j + P i k ≤ ∑ l : V, P i l := by
    rw [← Finset.sum_pair hk.symm]; exact Finset.sum_le_univ_sum_of_nonneg hnn
  linarith [hnn k]

/-- Fixing `P i j = 1` in a doubly stochastic matrix forces all other entries in column `j`
to `0`. -/
theorem col_eq_zero_of_mem_doublyStochastic_of_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V) {i j : V} (hij : P i j = 1)
    {k : V} (hk : k ≠ i) : P k j = 0 :=
  row_eq_zero_of_mem_doublyStochastic_of_eq_one (transpose_mem_doublyStochastic_iff.mpr hP)
    (by simpa using hij) hk

/-- Doubly stochastic forcing when `P i j = 1`: all other entries in row `i` and column `j`
vanish (`dipa_algorithm_revised_final.tex:612`). -/
theorem eq_zero_of_mem_doublyStochastic_of_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V) {i j : V} (hij : P i j = 1) :
    (∀ k ≠ j, P i k = 0) ∧ (∀ k ≠ i, P k j = 0) :=
  ⟨fun _ hk ↦ row_eq_zero_of_mem_doublyStochastic_of_eq_one hP hij hk,
    fun _ hk ↦ col_eq_zero_of_mem_doublyStochastic_of_eq_one hP hij hk⟩

private def succFin {t : ℕ} (k : Fin t) : Fin t :=
  ⟨(k.1 + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

private lemma succFin_succFin_ne {t : ℕ} (ht : 3 ≤ t) (k : Fin t) : succFin (succFin k) ≠ k := by
  intro h; have hval : ((k.1 + 1) % t + 1) % t = k.1 := congrArg Fin.val h
  rw [Nat.mod_add_mod] at hval; have hk := k.isLt
  by_cases hlt : k.1 + 2 < t
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- In a directed cycle of length `t ≥ 3`, traversing `(i, j)` precludes traversing `(j, i)`
(`dipa_algorithm_revised_final.tex:612`). -/
theorem indexedCycle_not_traverses_swap {V : Type*} {D : Digraph V} {t : ℕ}
    (ht : 3 ≤ t) (C : D.IndexedCycle t) {i j : V}
    (hij : ∃ k : Fin t, C.vertex k = i ∧
      C.vertex ⟨(k.1 + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = j) :
    ¬ ∃ l : Fin t, C.vertex l = j ∧
      C.vertex ⟨(l.1 + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt l.isLt)⟩ = i := by
  rintro ⟨l, hlj, hli⟩; obtain ⟨k, hki, hkj⟩ := hij
  have hkl : succFin k = l := C.injective (hkj.trans hlj.symm)
  have hlk : succFin l = k := C.injective (hli.trans hki.symm)
  exact succFin_succFin_ne ht k (by rw [hkl, hlk])

/-- For a permutation `σ` tracing a spanning `D.IndexedCycle (Fintype.card V)` with
`3 ≤ Fintype.card V`, traversing `(i, j)` forces `σ.permMatrix ℝ i j = 1`, zero elsewhere in
row `i` and column `j`, and `σ.permMatrix ℝ j i = 0`. -/
theorem permMatrix_reverse_eq_zero_of_indexedCycle {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) {D : Digraph V} (C : D.IndexedCycle (Fintype.card V))
    {σ : Equiv.Perm V}
    (hσ : ∀ k : Fin (Fintype.card V),
      C.vertex ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ =
        σ (C.vertex k))
    {i j : V}
    (hij : ∃ k : Fin (Fintype.card V), C.vertex k = i ∧
      C.vertex ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = j) :
    σ.permMatrix ℝ i j = 1 ∧ (∀ k ≠ j, σ.permMatrix ℝ i k = 0) ∧
      (∀ k ≠ i, σ.permMatrix ℝ k j = 0) ∧ σ.permMatrix ℝ j i = 0 := by
  obtain ⟨k₀, rfl, hkj⟩ := hij
  have hpij : σ.permMatrix ℝ (C.vertex k₀) j = 1 := by
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, (hσ k₀).symm.trans hkj]
  have hforce := eq_zero_of_mem_doublyStochastic_of_eq_one
    (permMatrix_mem_doublyStochastic (R := ℝ) (σ := σ)) hpij
  refine ⟨hpij, hforce.1, hforce.2, ?_⟩
  have hnot := indexedCycle_not_traverses_swap hcard C ⟨k₀, rfl, hkj⟩
  have hbij := (Fintype.bijective_iff_injective_and_card C.vertex).mpr
    ⟨C.injective, Fintype.card_fin _⟩
  obtain ⟨l₀, hl₀⟩ := hbij.surjective j
  have hσj_ne : σ j ≠ C.vertex k₀ := fun heq ↦ hnot ⟨l₀, hl₀, by rw [hσ l₀, hl₀, heq]⟩
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσj_ne]

/-- Deflated digraph obtained by contracting arc `(i, j)` (`hij : i ≠ j`): vertex `i` is removed,
arcs `(k, j)` for `k ≠ i` and `(j, i)` are deleted, and incoming arcs `(k, i)` for `k ≠ i, j`
are redirected to `(k, j)` (`dipa_algorithm_revised_final.tex:610-612`). -/
def deflateDigraph {V : Type*} (D : Digraph V) {i j : V} (_hij : i ≠ j) :
    Digraph {v : V // v ≠ i} :=
  ⟨fun a b ↦ (b.1 ≠ j ∧ D.Adj a.1 b.1) ∨ (b.1 = j ∧ a.1 ≠ j ∧ D.Adj a.1 i)⟩

/-- Adjacency characterization for `deflateDigraph`. -/
@[simp]
theorem deflateDigraph_adj {V : Type*} (D : Digraph V) {i j : V} (hij : i ≠ j)
    (a b : {v : V // v ≠ i}) :
    (deflateDigraph D hij).Adj a b ↔
      (b.1 ≠ j ∧ D.Adj a.1 b.1) ∨ (b.1 = j ∧ a.1 ≠ j ∧ D.Adj a.1 i) := by rfl

/-- Deflating a loopless digraph yields a loopless digraph. -/
theorem deflateDigraph_isLoopless {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    {i j : V} (hij : i ≠ j) : (deflateDigraph D hij).IsLoopless := by
  intro a h; rcases h with ⟨_, hadj⟩ | ⟨hb, ha, _⟩; exacts [hD a.1 hadj, ha hb]

/-- Every `D.IndexedCycle (Fintype.card V)` has a bijective (spanning) vertex map. -/
theorem indexedCycle_vertex_bijective_of_card {V : Type*} [Fintype V] {D : Digraph V}
    (C : D.IndexedCycle (Fintype.card V)) : Function.Bijective C.vertex :=
  (Fintype.bijective_iff_injective_and_card C.vertex).mpr ⟨C.injective, Fintype.card_fin _⟩

private lemma mod_add_cancel_lt {t k a b : ℕ} (hk : k < t) (ha : a < t) (hb : b < t)
    (h : (k + a) % t = (k + b) % t) : a = b := by
  have hm : ∀ x < t, (k + x) % t = if k + x < t then k + x else k + x - t := fun x hx ↦ by
    split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt;
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
  rw [hm a ha, hm b hb] at h; split_ifs at h <;> omega

private def rotateIndexedCycle {V : Type*} {D : Digraph V} {t : ℕ}
    (C : D.IndexedCycle t) (k₀ : Fin t) : D.IndexedCycle t where
  vertex r := C.vertex ⟨(k₀.1 + r.1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)⟩
  injective r₁ r₂ h := Fin.ext <|
    mod_add_cancel_lt k₀.isLt r₁.isLt r₂.isLt (congrArg Fin.val (C.injective h))
  adj_step r := by
    have heq : ((k₀.1 + r.1) % t + 1) % t = (k₀.1 + (r.1 + 1) % t) % t := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]
    simpa [Fin.ext_iff, heq] using
      C.adj_step ⟨(k₀.1 + r.1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt)⟩

private lemma rotateIndexedCycle_vertex_zero {V : Type*} {D : Digraph V} {t : ℕ}
    (C : D.IndexedCycle t) (k₀ : Fin t) :
    (rotateIndexedCycle C k₀).vertex ⟨0, Nat.zero_lt_of_lt k₀.isLt⟩ = C.vertex k₀ :=
  congrArg C.vertex (Fin.ext (by simp [Nat.mod_eq_of_lt k₀.isLt]))

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n + 1) (i : V) :
    let _ := Classical.decEq V; Fintype.card {v : V // v ≠ i} = n := by
  classical
  simp [Fintype.card_subtype_compl, Fintype.card_unique, hcard]

private lemma bijective_deflate_vertex {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m + 2) {D : Digraph V} {i j : V} (hij : i ≠ j)
    (C' : (deflateDigraph D hij).IndexedCycle (m + 1)) : Function.Bijective C'.vertex :=
  let _ := Classical.decEq V
  (Fintype.bijective_iff_injective_and_card C'.vertex).mpr
    ⟨C'.injective, by rw [Fintype.card_fin, card_subtype_ne_eq hcard i]⟩

/-- Lifting a Hamiltonian cycle from `deflateDigraph D hij` back to `D`
(`dipa_algorithm_revised_final.tex:612`): splicing `i` before `j` turns
`C' : (deflateDigraph D hij).IndexedCycle (m + 1)` with `D.Adj i j`
(`Fintype.card V = m + 2`) into a spanning `D.IndexedCycle (m + 2)` traversing `(i, j)`. -/
noncomputable def liftIndexedCycleOfDeflate {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m + 2) (D : Digraph V) {i j : V} (hij : i ≠ j)
    (hadj : D.Adj i j) (C' : (deflateDigraph D hij).IndexedCycle (m + 1)) :
    D.IndexedCycle (m + 2) :=
  let k₀ := Classical.choose ((bijective_deflate_vertex hcard hij C').surjective ⟨j, hij.symm⟩)
  let R' := rotateIndexedCycle C' k₀
  have hR0 : R'.vertex 0 = ⟨j, hij.symm⟩ := (rotateIndexedCycle_vertex_zero C' k₀).trans
    (Classical.choose_spec ((bijective_deflate_vertex hcard hij C').surjective ⟨j, hij.symm⟩))
  have hlast_adj : D.Adj (R'.vertex ⟨m, Nat.lt_succ_self m⟩).1 i := by
    have hs : (deflateDigraph D hij).Adj (R'.vertex ⟨m, Nat.lt_succ_self m⟩) (R'.vertex 0) := by
      simpa [Fin.ext_iff, Nat.mod_self] using R'.adj_step ⟨m, Nat.lt_succ_self m⟩
    rw [deflateDigraph_adj] at hs
    exact hs.elim (fun h ↦ absurd (congrArg Subtype.val hR0) h.1) (fun h ↦ h.2.2)
  { vertex := fun s ↦ if _ : s.1 = 0 then i else (R'.vertex ⟨s.1 - 1, by omega⟩).1
    injective := fun s₁ s₂ h ↦ Fin.ext <| by
      by_cases hs₁ : s₁.1 = 0 <;> by_cases hs₂ : s₂.1 = 0 <;>
        simp only [hs₁, ↓reduceDIte, hs₂] at h
      · omega
      · exact absurd h.symm (R'.vertex ⟨s₂.1 - 1, by omega⟩).2
      · exact absurd h (R'.vertex ⟨s₁.1 - 1, by omega⟩).2
      · have hinj := congrArg Fin.val (R'.injective (Subtype.ext h))
        dsimp only at hinj; have := s₁.isLt; have := s₂.isLt; omega
    adj_step := fun s ↦ by
      by_cases hs0 : s.1 = 0
      · simp only [hs0, ↓reduceDIte]
        simpa [Nat.mod_eq_of_lt (by omega : 1 < m + 2), congrArg Subtype.val hR0] using hadj
      · by_cases hsm : s.1 < m + 1
        · simp only [hs0, ↓reduceDIte, Nat.mod_eq_of_lt (by omega : s.1 + 1 < m + 2),
            Nat.add_sub_cancel]
          have hne_j : (R'.vertex ⟨s.1, by omega⟩).1 ≠ j := fun heq ↦
            (by simp [Fin.ext_iff, hs0] : (⟨s.1, by omega⟩ : Fin (m + 1)) ≠ 0)
              (R'.injective (by rw [hR0]; exact Subtype.ext heq))
          have hstep' : (deflateDigraph D hij).Adj (R'.vertex ⟨s.1 - 1, by omega⟩)
              (R'.vertex ⟨s.1, by omega⟩) := by
            simpa [Fin.ext_iff, Nat.sub_add_cancel (by omega : 1 ≤ s.1),
              Nat.mod_eq_of_lt hsm] using R'.adj_step ⟨s.1 - 1, by omega⟩
          rw [deflateDigraph_adj] at hstep'
          exact hstep'.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hne_j)
        · have hmod : (s.1 + 1) % (m + 2) = 0 := by rw [show s.1 = m + 1 by omega]; simp
          simp only [hs0, ↓reduceDIte, hmod]
          simpa [show s.1 - 1 = m by omega] using hlast_adj }

/-- The lifted cycle `liftIndexedCycleOfDeflate` is spanning (bijective) and traverses `(i, j)`. -/
theorem liftIndexedCycleOfDeflate_spec {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m + 2) (D : Digraph V) {i j : V} (hij : i ≠ j)
    (hadj : D.Adj i j) (C' : (deflateDigraph D hij).IndexedCycle (m + 1)) :
    Function.Bijective (liftIndexedCycleOfDeflate hcard D hij hadj C').vertex ∧
      ∃ k : Fin (m + 2), (liftIndexedCycleOfDeflate hcard D hij hadj C').vertex k = i ∧
        (liftIndexedCycleOfDeflate hcard D hij hadj C').vertex
          ⟨(k.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = j := by
  let C := liftIndexedCycleOfDeflate hcard D hij hadj C'
  refine ⟨(Fintype.bijective_iff_injective_and_card C.vertex).mpr
    ⟨C.injective, by rw [Fintype.card_fin, hcard]⟩, 0, rfl, ?_⟩
  rw [show (⟨((0 : Fin (m + 2)).1 + 1) % (m + 2),
      Nat.mod_lt _ (Nat.zero_lt_of_lt (0 : Fin (m + 2)).isLt)⟩ : Fin (m + 2)) = ⟨1, by omega⟩
    from Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])]
  exact congrArg Subtype.val ((rotateIndexedCycle_vertex_zero C' _).trans
    (Classical.choose_spec ((bijective_deflate_vertex hcard hij C').surjective ⟨j, hij.symm⟩)))

/-- Projecting a cycle `C : D.IndexedCycle (m + 3)` traversing `(i, j)` to `(deflateDigraph D hij)`
by deleting vertex `i` (`dipa_algorithm_revised_final.tex:610-612`). -/
noncomputable def projectIndexedCycleToDeflate {V : Type*} {m : ℕ} {D : Digraph V}
    {i j : V} (hij : i ≠ j) (C : D.IndexedCycle (m + 3))
    (htrav : ∃ k : Fin (m + 3), C.vertex k = i ∧
      C.vertex ⟨(k.1 + 1) % (m + 3), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = j) :
    (deflateDigraph D hij).IndexedCycle (m + 2) :=
  let k₀ := Classical.choose htrav
  let R := rotateIndexedCycle C k₀
  have hR0 : R.vertex 0 = i :=
    (rotateIndexedCycle_vertex_zero C k₀).trans (Classical.choose_spec htrav).1
  have hR1 : R.vertex ⟨1, by omega⟩ = j := (Classical.choose_spec htrav).2
  { vertex := fun s ↦ ⟨R.vertex ⟨s.1 + 1, by omega⟩, fun heq ↦ by
      have h0 := congrArg Fin.val (R.injective (heq.trans hR0.symm))
      simp only [Fin.val_zero] at h0; omega⟩
    injective := fun s₁ s₂ h ↦ Fin.ext <| by
      have hinj := congrArg Fin.val (R.injective (congrArg Subtype.val h))
      dsimp only at hinj; omega
    adj_step := fun s ↦ by
      rw [deflateDigraph_adj]
      by_cases hsm : s.1 + 1 < m + 2
      · simp only [Nat.mod_eq_of_lt hsm]
        refine Or.inl ⟨fun heq ↦ ?_, ?_⟩
        · have h1 := congrArg Fin.val (R.injective (heq.trans hR1.symm)); dsimp only at h1; omega
        · simpa [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : s.1 + 1 + 1 < m + 3)] using
            R.adj_step ⟨s.1 + 1, by omega⟩
      · have hs_eq : s.1 = m + 1 := by omega
        have hmod : (s.1 + 1) % (m + 2) = 0 := by rw [hs_eq]; simp
        simp only [hmod, zero_add]
        refine Or.inr ⟨hR1, fun heq ↦ ?_, ?_⟩
        · have h1 := congrArg Fin.val (R.injective (heq.trans hR1.symm)); dsimp only at h1; omega
        · have hmod' : (s.1 + 1 + 1) % (m + 3) = 0 := by rw [hs_eq]; simp
          simpa [Fin.ext_iff, hmod', hR0] using R.adj_step ⟨s.1 + 1, by omega⟩ }

/-- When `Fintype.card V = m + 3`, `projectIndexedCycleToDeflate` is a spanning (bijective) cycle
on `{v : V // v ≠ i}`. -/
theorem projectIndexedCycleToDeflate_bijective {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m + 3) {D : Digraph V} {i j : V} (hij : i ≠ j)
    (C : D.IndexedCycle (m + 3))
    (htrav : ∃ k : Fin (m + 3), C.vertex k = i ∧
      C.vertex ⟨(k.1 + 1) % (m + 3), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ = j) :
    Function.Bijective (projectIndexedCycleToDeflate hij C htrav).vertex :=
  let _ := Classical.decEq V
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(projectIndexedCycleToDeflate hij C htrav).injective,
      by rw [Fintype.card_fin, card_subtype_ne_eq hcard i]⟩

end DeflationCorrespondence

section ScalingResidualAndLP

/-- The infeasibility residual `s := e - A *ᵥ xbar` after deletion or deflation
(`dipa_algorithm_revised_final.tex:615`). -/
def scalingResidual {r c : Type*} [Fintype c] (A : Matrix r c ℝ) (xbar : c → ℝ) : r → ℝ :=
  1 - A *ᵥ xbar

/-- Componentwise evaluation of `scalingResidual`. -/
theorem scalingResidual_apply {r c : Type*} [Fintype c] (A : Matrix r c ℝ) (xbar : c → ℝ)
    (a : r) : scalingResidual A xbar a = 1 - (A *ᵥ xbar) a := by rfl

/-- If `A` has nonnegative entries and `xbar ≤ x` for a feasible vector `x` (`A *ᵥ x = 1`),
then `s = 1 - A *ᵥ xbar ≥ 0` entrywise (`dipa_algorithm_revised_final.tex:615-616`). -/
theorem scalingResidual_nonneg_of_le {r c : Type*} [Fintype c]
    {A : Matrix r c ℝ} (hA : ∀ a b, 0 ≤ A a b) {xbar x : c → ℝ}
    (hle : ∀ d, xbar d ≤ x d) (hx : A *ᵥ x = 1) (a : r) :
    0 ≤ scalingResidual A xbar a := by
  rw [scalingResidual_apply, sub_nonneg, ← show (A *ᵥ x) a = 1 by simpa using congrFun hx a]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hle d) (hA a d)

/-- Restricted matrix on `{v : V // v ≠ i}` produced by deflating `(i, j)` on `P`
(`dipa_algorithm_revised_final.tex:610-616`). -/
def deflateMatrix {V : Type*} [DecidableEq V] (P : Matrix V V ℝ) (i j : V) :
    Matrix {v : V // v ≠ i} {v : V // v ≠ i} ℝ :=
  Matrix.of fun a b ↦ if b.1 = j then (if a.1 = j then 0 else P a.1 i) else P a.1 b.1

/-- Entry of `deflateMatrix` at `(j, j)` is `0`. -/
@[simp]
theorem deflateMatrix_apply_eq_self {V : Type*} [DecidableEq V] (P : Matrix V V ℝ) {i j : V}
    {a b : {v : V // v ≠ i}} (ha : a.1 = j) (hb : b.1 = j) :
    deflateMatrix P i j a b = 0 := by
  unfold deflateMatrix
  simp [ha, hb]

/-- Entry of `deflateMatrix` into `j` from `a ≠ j` is the redirected weight `P a.1 i`. -/
@[simp]
theorem deflateMatrix_apply_eq_ne {V : Type*} [DecidableEq V] (P : Matrix V V ℝ) {i j : V}
    {a b : {v : V // v ≠ i}} (ha : a.1 ≠ j) (hb : b.1 = j) :
    deflateMatrix P i j a b = P a.1 i := by
  unfold deflateMatrix
  simp [ha, hb]

/-- Entry of `deflateMatrix` to `b ≠ j` equals `P a.1 b.1`. -/
@[simp]
theorem deflateMatrix_apply_ne {V : Type*} [DecidableEq V] (P : Matrix V V ℝ) {i j : V}
    {a b : {v : V // v ≠ i}} (hb : b.1 ≠ j) :
    deflateMatrix P i j a b = P a.1 b.1 := by
  unfold deflateMatrix
  simp [hb]

/-- If `P` vanishes off `D`, then `deflateMatrix P i j` vanishes off `deflateDigraph D hij`. -/
theorem deflateMatrix_eq_zero_of_not_adj {V : Type*} [DecidableEq V] {D : Digraph V}
    {P : Matrix V V ℝ} (hsupp : ∀ u v, ¬D.Adj u v → P u v = 0)
    {i j : V} (hij : i ≠ j) {a b : {v : V // v ≠ i}}
    (hnot : ¬(deflateDigraph D hij).Adj a b) : deflateMatrix P i j a b = 0 := by
  rw [deflateDigraph_adj] at hnot; push Not at hnot
  by_cases hb : b.1 = j
  · by_cases ha : a.1 = j
    exacts [deflateMatrix_apply_eq_self P ha hb,
      by rw [deflateMatrix_apply_eq_ne P ha hb]; exact hsupp a.1 i (hnot.2 hb ha)]
  · rw [deflateMatrix_apply_ne P hb]; exact hsupp a.1 b.1 (hnot.1 hb)

/-- Every entry of `deflateMatrix P i j` is nonnegative when `P ∈ doublyStochastic ℝ V`. -/
theorem deflateMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ doublyStochastic ℝ V) (i j : V) (a b : {v : V // v ≠ i}) :
    0 ≤ deflateMatrix P i j a b := by
  by_cases hb : b.1 = j <;> [by_cases ha : a.1 = j; skip] <;>
    simp [*, nonneg_of_mem_doublyStochastic hP]

private lemma sum_inj_le_univ {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → β) (hφ : Function.Injective φ) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a : α, g (φ a) ≤ ∑ b : β, g b := by
  classical
  rw [← Finset.sum_image (fun x _ y _ h ↦ hφ h)]; exact Finset.sum_le_univ_sum_of_nonneg hg

/-- Every row sum of `deflateMatrix P i j` is at most `1`
(`dipa_algorithm_revised_final.tex:615-616`). -/
theorem deflateMatrix_rowSum_le_one {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ doublyStochastic ℝ V) (i j : V) (a : {v : V // v ≠ i}) :
    ∑ b : {v : V // v ≠ i}, deflateMatrix P i j a b ≤ 1 := by
  let φ : {v : V // v ≠ i} → V := fun b ↦ if b.1 = j then i else b.1
  have hφ_inj : Function.Injective φ := fun b₁ b₂ h ↦ Subtype.ext <| by
    by_cases hb₁ : b₁.1 = j <;> by_cases hb₂ : b₂.1 = j <;>
      simp only [φ, hb₁, ↓reduceIte, hb₂] at h
    exacts [hb₁.trans hb₂.symm, absurd h.symm b₂.2, absurd h b₁.2, h]
  calc ∑ b, deflateMatrix P i j a b ≤ ∑ b, P a.1 (φ b) := Finset.sum_le_sum fun b _ ↦ by
        by_cases hb : b.1 = j <;> [by_cases ha : a.1 = j; skip] <;>
          simp [φ, *, nonneg_of_mem_doublyStochastic hP]
    _ ≤ ∑ v : V, P a.1 v :=
        sum_inj_le_univ φ hφ_inj (P a.1) fun _ ↦ nonneg_of_mem_doublyStochastic hP
    _ = 1 := sum_row_of_mem_doublyStochastic hP a.1

/-- Every column sum of `deflateMatrix P i j` is at most `1`
(`dipa_algorithm_revised_final.tex:615-616`). -/
theorem deflateMatrix_colSum_le_one {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ doublyStochastic ℝ V) (i j : V) (b : {v : V // v ≠ i}) :
    ∑ a : {v : V // v ≠ i}, deflateMatrix P i j a b ≤ 1 := by
  let v₀ : V := if b.1 = j then i else b.1
  calc ∑ a, deflateMatrix P i j a b ≤ ∑ a : {v : V // v ≠ i}, P a.1 v₀ :=
        Finset.sum_le_sum fun a _ ↦ by
          by_cases hb : b.1 = j <;> [by_cases ha : a.1 = j; skip] <;>
            simp [v₀, *, nonneg_of_mem_doublyStochastic hP]
    _ ≤ ∑ v : V, P v v₀ := sum_inj_le_univ Subtype.val Subtype.val_injective
        (fun v ↦ P v v₀) fun _ ↦ nonneg_of_mem_doublyStochastic hP
    _ = 1 := sum_col_of_mem_doublyStochastic hP v₀

/-- Doubly-stochastic row residual nonnegativity after deflation. -/
theorem deflateMatrix_rowResidual_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V) (i j : V) (a : {v : V // v ≠ i}) :
    0 ≤ 1 - ∑ b : {v : V // v ≠ i}, deflateMatrix P i j a b :=
  sub_nonneg.mpr (deflateMatrix_rowSum_le_one hP i j a)

/-- Doubly-stochastic column residual nonnegativity after deflation. -/
theorem deflateMatrix_colResidual_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V) (i j : V) (b : {v : V // v ≠ i}) :
    0 ≤ 1 - ∑ a : {v : V // v ≠ i}, deflateMatrix P i j a b :=
  sub_nonneg.mpr (deflateMatrix_colSum_le_one hP i j b)

/-- Feasibility predicate for the rebalancing linear program (`eq-LP_scaling2`–`eq-LP_scaling4`,
`dipa_algorithm_revised_final.tex:626-629`), recovering `x = xbar + u - v`. -/
def ScalingLPFeasible {r c : Type*} [Fintype c] (A : Matrix r c ℝ) (xbar : c → ℝ)
    (xMin : ℝ) (u v : c → ℝ) (gamma : ℝ) : Prop :=
  (A *ᵥ u - A *ᵥ v + gamma • scalingResidual A xbar = scalingResidual A xbar) ∧
    (∀ d, xMin - xbar d ≤ u d - v d ∧ u d - v d ≤ 1 - xbar d) ∧
    (∀ d, 0 ≤ u d ∧ u d ≤ 1 ∧ 0 ≤ v d ∧ v d ≤ 1) ∧ 0 ≤ gamma ∧ gamma ≤ 1

/-- Characterization of `ScalingLPFeasible`. -/
theorem scalingLPFeasible_iff {r c : Type*} [Fintype c] {A : Matrix r c ℝ} {xbar : c → ℝ}
    {xMin : ℝ} {u v : c → ℝ} {gamma : ℝ} :
    ScalingLPFeasible A xbar xMin u v gamma ↔
      (A *ᵥ u - A *ᵥ v + gamma • scalingResidual A xbar = scalingResidual A xbar) ∧
        (∀ d, xMin - xbar d ≤ u d - v d ∧ u d - v d ≤ 1 - xbar d) ∧
        (∀ d, 0 ≤ u d ∧ u d ≤ 1 ∧ 0 ≤ v d ∧ v d ≤ 1) ∧ 0 ≤ gamma ∧ gamma ≤ 1 := by rfl

/-- Objective function of the rebalancing LP
(`eq-LP_scaling1`, `dipa_algorithm_revised_final.tex:624`). -/
def scalingLPObj {c : Type*} [Fintype c] (rho : ℝ) (u v : c → ℝ) (gamma : ℝ) : ℝ :=
  rho * gamma + ∑ d, (u d + v d)

/-- Evaluation of `scalingLPObj`. -/
theorem scalingLPObj_apply {c : Type*} [Fintype c] (rho : ℝ) (u v : c → ℝ) (gamma : ℝ) :
    scalingLPObj rho u v gamma = rho * gamma + ∑ d, (u d + v d) := by rfl

/-- Trivial feasibility of the rebalancing LP at `(u = 0, v = 0, gamma = 1)` whenever
`xMin ≤ xbar d ≤ 1` for all `d`. -/
theorem scalingLP_trivial_feasible {r c : Type*} [Fintype c]
    (A : Matrix r c ℝ) {xbar : c → ℝ} {xMin : ℝ} (hxbar : ∀ d, xMin ≤ xbar d ∧ xbar d ≤ 1) :
    ScalingLPFeasible A xbar xMin 0 0 1 :=
  ⟨by simp, fun d ↦ ⟨by linarith [hxbar d], by linarith [hxbar d]⟩,
    fun _ ↦ by simp [zero_le_one], zero_le_one, le_rfl⟩

/-- Any `gamma = 0` solution of `ScalingLPFeasible` with `0 ≤ xMin` recovers a feasible vector
`x = xbar + u - v` satisfying `A *ᵥ x = 1` and `0 ≤ xMin ≤ x d ≤ 1`
(`dipa_algorithm_revised_final.tex:633`). -/
theorem scalingLP_recovery_of_gamma_zero {r c : Type*} [Fintype c]
    {A : Matrix r c ℝ} {xbar : c → ℝ} {xMin : ℝ} {u v : c → ℝ}
    (h : ScalingLPFeasible A xbar xMin u v 0) (hxMin : 0 ≤ xMin) :
    A *ᵥ (xbar + u - v) = 1 ∧
      ∀ d, 0 ≤ (xbar + u - v) d ∧ xMin ≤ (xbar + u - v) d ∧ (xbar + u - v) d ≤ 1 := by
  rcases h with ⟨heq, hbox, _, _, _⟩; simp only [zero_smul, add_zero] at heq
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [add_sub_assoc, Matrix.mulVec_add, Matrix.mulVec_sub,
      show A *ᵥ u - A *ᵥ v = 1 - A *ᵥ xbar from funext fun a ↦ by
        simpa [scalingResidual_apply] using congrFun heq a,
      add_sub_cancel]
  · dsimp only [Pi.add_apply, Pi.sub_apply]
    have hmin : xMin ≤ xbar d + u d - v d := by linarith [(hbox d).1]
    exact ⟨hxMin.trans hmin, hmin, by linarith [(hbox d).2]⟩

/-- When `0 ≤ xbar d ≤ 1` for all `d`, the rebalancing LP admits a `gamma = 0` solution at
`xMin = 0` if and only if there exists `x` with `A *ᵥ x = 1` and `0 ≤ x ≤ 1`. -/
theorem scalingLP_gamma_zero_iff_of_xMin_zero {r c : Type*} [Fintype c]
    {A : Matrix r c ℝ} {xbar : c → ℝ} (hxbar : ∀ d, 0 ≤ xbar d ∧ xbar d ≤ 1) :
    (∃ u v, ScalingLPFeasible A xbar 0 u v 0) ↔
      ∃ x, A *ᵥ x = 1 ∧ ∀ d, 0 ≤ x d ∧ x d ≤ 1 := by
  constructor
  · rintro ⟨u, v, h⟩; have hrec := scalingLP_recovery_of_gamma_zero h le_rfl
    exact ⟨xbar + u - v, hrec.1, fun d ↦ ⟨(hrec.2 d).1, (hrec.2 d).2.2⟩⟩
  · rintro ⟨x, hx_eq, hx_bounds⟩
    have hdiff : ∀ d, max (x d - xbar d) 0 - max (xbar d - x d) 0 = x d - xbar d := fun d ↦ by
      rcases le_or_gt (xbar d) (x d) with hle | hgt
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr hgt.le), max_eq_left (sub_nonneg.mpr hgt.le), zero_sub,
          neg_sub]
    have huv : (fun d ↦ max (x d - xbar d) 0) - (fun d ↦ max (xbar d - x d) 0) = x - xbar :=
      funext hdiff
    refine ⟨fun d ↦ max (x d - xbar d) 0, fun d ↦ max (xbar d - x d) 0, ?_, fun d ↦ ?_,
      fun d ↦ ?_, le_rfl, zero_le_one⟩
    · rw [zero_smul, add_zero, ← Matrix.mulVec_sub, huv, Matrix.mulVec_sub, hx_eq]; rfl
    · rw [hdiff d]; constructor <;> linarith [hx_bounds d]
    · exact ⟨le_max_right _ _, max_le (by linarith [(hx_bounds d).2, (hxbar d).1]) zero_le_one,
        le_max_right _ _, max_le (by linarith [(hxbar d).2, (hx_bounds d).1]) zero_le_one⟩

/-- Forced-zero obstruction (`dipa_algorithm_revised_final.tex:635`): if every feasible `0 ≤ x ≤ 1`
solution to `A *ᵥ x = 1` satisfies `x d₀ = 0`, then for every `0 < xMin`, no `(u, v)` can achieve
`gamma = 0` in `ScalingLPFeasible`. -/
theorem scalingLP_no_gamma_zero_of_forced_zero {r c : Type*} [Fintype c]
    {A : Matrix r c ℝ} (d₀ : c)
    (hforced : ∀ x, A *ᵥ x = 1 → (∀ d, 0 ≤ x d ∧ x d ≤ 1) → x d₀ = 0)
    (xbar : c → ℝ) {xMin : ℝ} (hxMin : 0 < xMin) :
    ¬ ∃ u v, ScalingLPFeasible A xbar xMin u v 0 := by
  rintro ⟨u, v, h⟩; have hrec := scalingLP_recovery_of_gamma_zero h hxMin.le
  have hzero := hforced (xbar + u - v) hrec.1 fun d ↦ ⟨(hrec.2 d).1, (hrec.2 d).2.2⟩
  linarith [(hrec.2 d₀).2.1]

/-- Concrete sign-convention counterexample for `dipa_algorithm_revised_final.tex:619` vs `626–627`:
prose line `619` writes `x = xbar + v - u`, whereas `eq-LP_scaling2` (`A u - A v + γ s = s`) and
`eq-LP_scaling3` (`xMin - xbar ≤ u - v ≤ 1 - xbar`) recover `x = xbar + u - v`; here
`ScalingLPFeasible 1 0 0 1 0 0` holds and `xbar + u - v = 1` is feasible, while `xbar + v - u = -1`
is negative and violates `A *ᵥ x = 1`. -/
theorem scalingLP_sign_discrepancy :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let xbar : Fin 1 → ℝ := 0
    let u : Fin 1 → ℝ := 1
    let v : Fin 1 → ℝ := 0
    ScalingLPFeasible A xbar 0 u v 0 ∧
      A *ᵥ (xbar + u - v) = 1 ∧ (∀ i, 0 ≤ (xbar + u - v) i ∧ (xbar + u - v) i ≤ 1) ∧
      (xbar + v - u) 0 < 0 ∧ A *ᵥ (xbar + v - u) ≠ 1 := by
  intro A xbar u v
  refine ⟨⟨by ext a; simp [A, xbar, u, v, scalingResidual_apply],
      fun d ↦ by simp [xbar, u, v], fun d ↦ by simp [u, v], le_rfl, zero_le_one⟩,
    by simp [A, xbar, u, v], fun i ↦ by simp [xbar, u, v], by norm_num [xbar, u, v], fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp [A, xbar, u, v] at h0
  norm_num at h0

end ScalingResidualAndLP

section RoundingAndOneFactor

private lemma existsUnique_eq_one_of_binary_sum_eq_one {α : Type*} [Fintype α]
    {f : α → ℝ} (hnn : ∀ a, 0 ≤ f a) (hsum : ∑ a, f a = 1) (hbin : ∀ a, f a = 0 ∨ f a = 1) :
    ∃! a, f a = 1 := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a, f a = 1 := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun a _ ↦ (hbin a).resolve_right (hnone a)]
  refine ⟨a₀, ha₀, fun a ha ↦ by_contra fun hne ↦ ?_⟩
  have hle : f a + f a₀ ≤ ∑ b, f b := by
    rw [← Finset.sum_pair hne]; exact Finset.sum_le_univ_sum_of_nonneg hnn
  linarith

/-- Every binary doubly stochastic matrix is the permutation matrix of a permutation `σ`, and if
its support lies in `D`, then `∀ v, D.Adj v (σ v)` (`dipa_algorithm_revised_final.tex:640`). -/
theorem exists_perm_of_binary_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V)
    (hbin : ∀ u v, P u v = 0 ∨ P u v = 1) (hsupp : ∀ u v, P u v ≠ 0 → D.Adj u v) :
    ∃ σ : Equiv.Perm V, P = σ.permMatrix ℝ ∧ ∀ v : V, D.Adj v (σ v) := by
  have hex_row : ∀ u : V, ∃! v : V, P u v = 1 := fun u ↦
    existsUnique_eq_one_of_binary_sum_eq_one (fun v ↦ nonneg_of_mem_doublyStochastic hP)
      (sum_row_of_mem_doublyStochastic hP u) (hbin u)
  have hex_col : ∀ v : V, ∃! u : V, P u v = 1 := fun v ↦
    existsUnique_eq_one_of_binary_sum_eq_one (fun u ↦ nonneg_of_mem_doublyStochastic hP)
      (sum_col_of_mem_doublyStochastic hP v) (fun u ↦ hbin u v)
  let toFun : V → V := fun u ↦ Classical.choose (hex_row u).exists
  let invFun : V → V := fun v ↦ Classical.choose (hex_col v).exists
  have hto : ∀ u, P u (toFun u) = 1 := fun u ↦ Classical.choose_spec (hex_row u).exists
  have hinv : ∀ v, P (invFun v) v = 1 := fun v ↦ Classical.choose_spec (hex_col v).exists
  let σ : Equiv.Perm V :=
    { toFun := toFun, invFun := invFun
      left_inv := fun u ↦ (hex_col (toFun u)).unique (hinv (toFun u)) (hto u)
      right_inv := fun v ↦ (hex_row (invFun v)).unique (hto (invFun v)) (hinv v) }
  have hσ_app : ∀ u, σ u = toFun u := fun _ ↦ rfl
  refine ⟨σ, ?_, fun v ↦ hsupp v (σ v) (by rw [hσ_app v, hto v]; norm_num)⟩
  ext u v; by_cases huv : σ u = v
  · rw [← huv, hσ_app u, hto u]; simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ_app]
  · rw [(hbin u v).resolve_right fun h1 ↦ huv ((hex_row u).unique (hto u) h1)]
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, huv]

/-- Every binary vector in `doublyStochasticFeasible G` defines a graph-supported permutation. -/
theorem exists_perm_of_binary_doublyStochasticFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : G.Dart → ℝ} (hx : x ∈ doublyStochasticFeasible G)
    (hbin : ∀ d : G.Dart, x d = 0 ∨ x d = 1) :
    ∃ σ : Equiv.Perm V, dartMatrix G x = σ.permMatrix ℝ ∧ ∀ v : V, G.Adj v (σ v) := by
  rw [mem_doublyStochasticFeasible_iff_doublyStochastic] at hx
  refine exists_perm_of_binary_mem_doublyStochastic (D := G.toDigraph) hx.2
    (fun u v ↦ by
      by_cases huv : G.Adj u v
      · simpa [dartMatrix_apply_of_adj x huv] using hbin ⟨(u, v), huv⟩
      · simp [dartMatrix_apply_of_not_adj x huv])
    (fun u v hne ↦ by
      rw [SimpleGraph.toDigraph_adj]
      by_contra hnot; exact hne (dartMatrix_apply_of_not_adj x hnot))

/-- A permutation `σ` supported on `D` (`∀ v, D.Adj v (σ v)`) induces a spanning
`D.IndexedCycle (Fintype.card V)` if and only if `σ` acts transitively on `V`
(`dipa_algorithm_revised_final.tex:640-689`). -/
theorem indexedCycle_iff_transitive_of_perm {V : Type*} [Fintype V]
    (hn : 0 < Fintype.card V) {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : ∀ v : V, D.Adj v (σ v)) :
    (∃ C : D.IndexedCycle (Fintype.card V), ∀ k : Fin (Fintype.card V),
      C.vertex ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ =
        σ (C.vertex k)) ↔
      ∀ u v : V, ∃ k : ℕ, (σ ^ k) u = v := by
  have hpow_add : ∀ (a b : ℕ) (x : V), (σ ^ (a + b)) x = (σ ^ a) ((σ ^ b) x) :=
    fun a b x ↦ by rw [pow_add, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨C, hstep⟩ u v
    have hbij : Function.Bijective C.vertex := indexedCycle_vertex_bijective_of_card C
    have hpow : ∀ (r : ℕ) (k : Fin (Fintype.card V)),
        (σ ^ r) (C.vertex k) = C.vertex ⟨(k.1 + r) % Fintype.card V, Nat.mod_lt _ hn⟩ := by
      intro r; induction r with
      | zero => intro k; simp [Nat.mod_eq_of_lt k.isLt]
      | succ r ih =>
        intro k; rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih k,
          ← hstep ⟨(k.1 + r) % Fintype.card V, Nat.mod_lt _ hn⟩]
        exact congrArg C.vertex (Fin.ext (by simp [Nat.mod_add_mod, Nat.add_assoc]))
    obtain ⟨k₁, rfl⟩ := hbij.surjective u; obtain ⟨k₂, rfl⟩ := hbij.surjective v
    refine ⟨k₂.1 + (Fintype.card V - k₁.1), ?_⟩; rw [hpow]
    exact congrArg C.vertex (Fin.ext (by
      have hk₁ : k₁.1 ≤ Fintype.card V := k₁.isLt.le; dsimp only
      rw [show k₁.1 + (k₂.1 + (Fintype.card V - k₁.1)) = Fintype.card V + k₂.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt k₂.isLt]))
  · intro htrans; classical
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hn
    let f : Fin (Fintype.card V) → V := fun k ↦ (σ ^ k.1) v₀
    have hlt_false : ∀ {k₁ k₂ : Fin (Fintype.card V)}, k₁ < k₂ → f k₁ = f k₂ → False := by
      intro k₁ k₂ hlt hkk; let d := k₂.1 - k₁.1; have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
      have hfixed : (σ ^ d) v₀ = v₀ := (σ ^ k₁.1).injective <| by
        rw [← hpow_add, show k₁.1 + d = k₂.1 by omega]; exact hkk.symm
      have hdiv : ∀ q : ℕ, (σ ^ (d * q)) v₀ = v₀ := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, add_comm (d * q) d, hpow_add, ih, hfixed]
      have hpow_mod : ∀ k : ℕ, (σ ^ k) v₀ = (σ ^ (k % d)) v₀ := fun k ↦ by
        rw [show (σ ^ k) v₀ = (σ ^ (k % d + d * (k / d))) v₀ by
              rw [add_comm (k % d) (d * (k / d)), Nat.div_add_mod],
          hpow_add, hdiv]
      have huniv_sub : Finset.univ ⊆ (Finset.range d).image (fun r ↦ (σ ^ r) v₀) :=
        fun w _ ↦ let ⟨k, hk⟩ := htrans v₀ w
        Finset.mem_image.mpr
          ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd_pos), by rw [← hpow_mod, hk]⟩
      have hcard_le : Fintype.card V ≤ d := (Finset.card_le_card huniv_sub).trans
        (Finset.card_image_le.trans (Finset.card_range d).le)
      omega
    have hf_inj : Function.Injective f := fun k₁ k₂ hkk ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      exacts [absurd hkk (hlt_false hlt), rfl, absurd hkk.symm (hlt_false hgt)]
    have hf_bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
    have hpow_n : (σ ^ Fintype.card V) v₀ = v₀ := by
      obtain ⟨r, hr⟩ := hf_bij.surjective ((σ ^ Fintype.card V) v₀)
      have hr0 : r.1 = 0 := by
        by_contra hr_ne
        have hpow_split : (σ ^ Fintype.card V) v₀ =
            (σ ^ r.1) ((σ ^ (Fintype.card V - r.1)) v₀) := by
          rw [← hpow_add, Nat.add_sub_of_le r.isLt.le]
        have hdiff : (σ ^ (Fintype.card V - r.1)) v₀ = v₀ :=
          (σ ^ r.1).injective (by rw [← hpow_split, ← hr])
        have hk0 : (⟨Fintype.card V - r.1, by omega⟩ : Fin (Fintype.card V)) = ⟨0, hn⟩ :=
          hf_inj (by simpa [f] using hdiff)
        have : Fintype.card V - r.1 = 0 := congrArg Fin.val hk0; omega
      have hr' : r = ⟨0, hn⟩ := Fin.ext hr0; rw [← hr, hr']; rfl
    have hstep_f : ∀ k : Fin (Fintype.card V),
        f ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ =
          σ (f k) := fun k ↦ by
      by_cases hk : k.1 + 1 < Fintype.card V
      · simp only [f, Nat.mod_eq_of_lt hk]; rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      · have hkn : k.1 + 1 = Fintype.card V := by omega
        simp only [f, hkn, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
        symm; calc σ ((σ ^ k.1) v₀)
            = (σ ^ (k.1 + 1)) v₀ := by rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
          _ = v₀ := by rw [hkn, hpow_n]
    exact ⟨⟨f, hf_inj, fun k ↦ by rw [hstep_f k]; exact hσ (f k)⟩, hstep_f⟩

/-- For `2 ≤ Fintype.card V`, transitivity of a permutation `σ` is equivalent to `σ.IsCycle`
with full support `σ.support = Finset.univ`. -/
theorem transitive_iff_isCycle_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (σ : Equiv.Perm V) :
    (∀ u v : V, ∃ k : ℕ, (σ ^ k) u = v) ↔ σ.IsCycle ∧ σ.support = Finset.univ := by
  constructor
  · intro htrans
    have hnofix : ∀ v : V, σ v ≠ v := fun v hv ↦ by
      have hfix : ∀ k : ℕ, (σ ^ k) v = v := fun k ↦ Nat.rec rfl (fun _ ih ↦ by
        rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hv]) k
      obtain ⟨u, w, huw⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      by_cases hvu : v = u
      · obtain ⟨k, hk⟩ := htrans v w; rw [hfix k] at hk; exact huw (hvu.symm.trans hk)
      · obtain ⟨k, hk⟩ := htrans v u; rw [hfix k] at hk; exact hvu hk
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    refine ⟨⟨v₀, hnofix v₀, fun {y} _ ↦ ?_⟩, by ext v; simp [hnofix v]⟩
    obtain ⟨k, hk⟩ := htrans v₀ y; exact ⟨(k : ℤ), by simpa using hk⟩
  · rintro ⟨hcyc, hsupp⟩ u v
    exact hcyc.exists_pow_eq (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ u))
      (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ v))

/-- Cycle characterization of `D.IndexedCycle (Fintype.card V)` for `2 ≤ Fintype.card V`. -/
theorem indexedCycle_iff_isCycle_of_perm {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) {D : Digraph V} {σ : Equiv.Perm V}
    (hσ : ∀ v : V, D.Adj v (σ v)) :
    (∃ C : D.IndexedCycle (Fintype.card V), ∀ k : Fin (Fintype.card V),
      C.vertex ⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ =
        σ (C.vertex k)) ↔
      σ.IsCycle ∧ σ.support = Finset.univ :=
  (indexedCycle_iff_transitive_of_perm (by omega) hσ).trans
    (transitive_iff_isCycle_of_two_le hcard σ)

/-- Concrete `Fin 4` counterexample `(0 1)(2 3)` showing that binary doubly stochastic feasibility
does not suffice for a single Hamiltonian cycle (`dipa_algorithm_revised_final.tex:640-689`). -/
theorem not_single_cycle_fin_four :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin 4) ∧
      (∀ i j : Fin 4, σ.permMatrix ℝ i j = 0 ∨ σ.permMatrix ℝ i j = 1) ∧
      (¬ ∃ k : ℕ, (σ ^ k) 0 = 2) ∧ ¬ σ.IsCycle := by
  intro σ
  have h0 : σ 0 = 1 := by decide
  have h1 : σ 1 = 0 := by decide
  have horb : ∀ k : ℕ, (σ ^ k) 0 = 0 ∨ (σ ^ k) 0 = 1 := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      rcases ih with hk | hk <;> [right; left] <;> [rw [hk, h0]; rw [hk, h1]]
  have hntrans : ¬ ∃ k : ℕ, (σ ^ k) 0 = 2 := by
    rintro ⟨k, hk⟩; rcases horb k with h0 | h1 <;> omega
  refine ⟨permMatrix_mem_doublyStochastic, fun i j ↦ ?_, hntrans, fun hcyc ↦ hntrans ?_⟩
  · by_cases h : σ i = j <;> simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]
  · exact (transitive_iff_isCycle_of_two_le (by decide : 2 ≤ Fintype.card (Fin 4)) σ).mpr
      ⟨hcyc, by decide⟩ 0 2

end RoundingAndOneFactor

end Papers.arxiv_1503_01815
