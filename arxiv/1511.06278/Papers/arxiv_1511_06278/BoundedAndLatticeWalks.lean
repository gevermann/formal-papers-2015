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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Bounded Line Graph and Two-Dimensional Double-Slit Lattice Quantum Walks

This module formalizes Sections 3.4 and 3.5 of Rodriguez and Watkins, *Quantum Walks with Gremlin*
(`arXiv:1511.06278`, `main.tex`, lines 515–655): reflecting boundary
conditions on a finite line graph (with heterogeneous vertex-dependent unitary coins) and the
two-dimensional lattice double-slit experiment with the 4×4 Grover coin `R`.

## Main definitions

- `Papers.arxiv_1511_06278.boundedLineAxisGraph`: finite line graph on `Fin N` with reflecting
  boundaries at `0` and `N - 1` (`main.tex:515-552`).
- `Papers.arxiv_1511_06278.opp2D` and `latticeAxisGraph`: 4-direction (`left`, `right`, `up`,
  `down`) 2D lattice on `Fin W × Fin H` with arbitrary symmetric barriers and axis reflection
  (`lr` / `ud`, `main.tex:588-655`).
- `Papers.arxiv_1511_06278.doubleSlitActive`, `doubleSlitGraph`, and `doubleSlitInit`: the
  20×20 double-slit lattice (two 2-vertex slits on the 10th and 11th rows) and bottom-center
  spin-up initial state `[0, 0, 1, 0]ᵀ` (`main.tex:557-563, 609-635`).

## Main results

- `Papers.arxiv_1511_06278.boundedLine_shift_left_boundary` and
  `boundedLine_shift_right_boundary`: exact boundary spin reflection at the endpoints of `Fin N`
  (`main.tex:517, 533-538`).
- `Papers.arxiv_1511_06278.boundedLine_heterogeneous_unitary_and_prob` and
  `boundedLine_hundred_hadamard_conservation`: unitarity, probability conservation, and exact
  reversibility for arbitrary heterogeneous vertex-dependent unitary coins on `Fin N` and for the
  100-vertex, 100-iteration Hadamard walk (`main.tex:529-552`).
- `Papers.arxiv_1511_06278.lattice_grover_unitary_and_prob`,
  `doubleSlit_grover_unitary_prob_reversible`, and `doubleSlit_barrier_and_slit_witness`:
  unitarity, probability conservation, reversibility, and barrier-reflection vs. slit-transmission
  semantics for the 2D Grover double-slit walk (`main.tex:613-655`).
-/

public section

namespace Papers.arxiv_1511_06278

open scoped BigOperators Matrix

/-! ### Section 3.4: Bounded line graph with reflecting boundaries -/

/-- Opposite direction on the 1D line (`0 = left`, `1 = right`). -/
def opp1D (d : Fin 2) : Fin 2 :=
  if d = 0 then 1 else 0

/-- Partial neighbor map on the bounded line `Fin N` (`0 = left`, `1 = right`), returning `none`
at endpoints `0` (going left) and `N - 1` (going right). -/
def boundedLineStep (N : ℕ) (v : Fin N) (d : Fin 2) : Option (Fin N) :=
  if d = 0 then
    if h : 0 < v.val then some ⟨v.val - 1, by omega⟩ else none
  else
    if h : v.val + 1 < N then some ⟨v.val + 1, h⟩ else none

/-- The finite line graph on `Fin N` as an `AxisGraph (Fin N) (Fin 2)` (`main.tex:515-552`). -/
def boundedLineAxisGraph (N : ℕ) : AxisGraph (Fin N) (Fin 2) where
  opp := opp1D
  opp_involutive d := by
    fin_cases d <;> rfl
  step := boundedLineStep N
  step_symm v w d := by
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hfin2 d with rfl | rfl
    · simp only [boundedLineStep, opp1D, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      constructor
      · intro h
        split_ifs at h with hv
        simp only [Option.some.injEq] at h
        have hval : v.val - 1 = w.val := congr_arg Fin.val h
        have hw : w.val + 1 < N := by omega
        simp only [hw, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp; omega)
      · intro h
        split_ifs at h with hw
        simp only [Option.some.injEq] at h
        have hval : w.val + 1 = v.val := congr_arg Fin.val h
        have hv : 0 < v.val := by omega
        simp only [hv, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp; omega)
    · simp only [boundedLineStep, opp1D, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      constructor
      · intro h
        split_ifs at h with hv
        simp only [Option.some.injEq] at h
        have hval : v.val + 1 = w.val := congr_arg Fin.val h
        have hw : 0 < w.val := by omega
        simp only [hw, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp; omega)
      · intro h
        split_ifs at h with hw
        simp only [Option.some.injEq] at h
        have hval : w.val - 1 = v.val := congr_arg Fin.val h
        have hv : v.val + 1 < N := by omega
        simp only [hv, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by dsimp; omega)

/-- At the left boundary `v = 0`, a left-moving traverser stays at `0` and reflects to right spin
(`main.tex:517, 535`). -/
theorem boundedLine_shift_left_boundary {N : ℕ} (hN : 0 < N) :
    (boundedLineAxisGraph N).shiftEquiv (⟨0, hN⟩, 0) = (⟨0, hN⟩, 1) := by
  apply AxisGraph.shiftEquiv_of_step_none
  simp [boundedLineAxisGraph, boundedLineStep]

/-- At the right boundary `v = N - 1`, a right-moving traverser stays at `N - 1` and reflects to
left spin (`main.tex:538`). -/
theorem boundedLine_shift_right_boundary {N : ℕ} (hN : 0 < N) :
    (boundedLineAxisGraph N).shiftEquiv (⟨N - 1, by omega⟩, 1) = (⟨N - 1, by omega⟩, 0) := by
  have hnone : (boundedLineAxisGraph N).step ⟨N - 1, by omega⟩ 1 = none := by
    simp only [boundedLineAxisGraph, boundedLineStep, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ↓reduceIte]
    have hnot : ¬ (N - 1 + 1 < N) := by omega
    simp [hnot]
  simpa [boundedLineAxisGraph, opp1D] using
    (boundedLineAxisGraph N).shiftEquiv_of_step_none hnone

/-- At an interior vertex `0 < v.val`, a left-moving traverser steps to `v - 1` keeping left spin
(`main.tex:534`). -/
theorem boundedLine_shift_interior_left {N : ℕ} (v : Fin N) (hv : 0 < v.val) :
    (boundedLineAxisGraph N).shiftEquiv (v, 0) = (⟨v.val - 1, by omega⟩, 0) := by
  apply AxisGraph.shiftEquiv_of_step_some
  simp [boundedLineAxisGraph, boundedLineStep, hv]

/-- At an interior vertex `v.val + 1 < N`, a right-moving traverser steps to `v + 1` keeping right
spin (`main.tex:537`). -/
theorem boundedLine_shift_interior_right {N : ℕ} (v : Fin N) (hv : v.val + 1 < N) :
    (boundedLineAxisGraph N).shiftEquiv (v, 1) = (⟨v.val + 1, hv⟩, 1) := by
  apply AxisGraph.shiftEquiv_of_step_some
  simp [boundedLineAxisGraph, boundedLineStep, hv]

/-- Unitarity, total probability conservation, and exact reversibility of a bounded-line quantum
walk on `Fin N` with arbitrary heterogeneous vertex-dependent unitary coins `C v`
(`main.tex:551`). -/
theorem boundedLine_heterogeneous_unitary_and_prob (N : ℕ)
    {C : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hC : ∀ v, C v ∈ Matrix.unitaryGroup (Fin 2) ℂ) (n : ℕ) (ψ : Fin N → Fin 2 → ℂ) :
    (boundedLineAxisGraph N).stepMatrix C ^ n ∈ Matrix.unitaryGroup (Fin N × Fin 2) ℂ ∧
    (∑ v : Fin N, vertexProb (((boundedLineAxisGraph N).gremlinStep C)^[n] ψ) v =
      ∑ v : Fin N, vertexProb ψ v) ∧
    ((boundedLineAxisGraph N).gremlinStepInv C)^[n]
      (((boundedLineAxisGraph N).gremlinStep C)^[n] ψ) = ψ :=
  ⟨(boundedLineAxisGraph N).stepMatrix_pow_mem_unitaryGroup hC n,
   (boundedLineAxisGraph N).sum_vertexProb_gremlinStep_iterate hC n ψ,
   (boundedLineAxisGraph N).gremlinStepInv_iterate_gremlinStep_iterate hC n ψ⟩

/-- Initial classical state at vertex `50` with left spin `[1, 0]ᵀ` on the 100-vertex bounded line
(`main.tex:529`). -/
def boundedLineHundredInit : Fin 100 → Fin 2 → ℂ :=
  fun v ↦ if v = (50 : Fin 100) then ![1, 0] else 0

/-- The 100-vertex, 100-iteration reverberant Hadamard quantum walk (`main.tex:529-540`) is
unitary, conserves total Born probability `= 1`, and is exactly reversible. -/
theorem boundedLine_hundred_hadamard_conservation :
    let G := boundedLineAxisGraph 100
    let C : Fin 100 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ hadamardCoin
    G.stepMatrix C ^ 100 ∈ Matrix.unitaryGroup (Fin 100 × Fin 2) ℂ ∧
    ∑ v : Fin 100, vertexProb ((G.gremlinStep C)^[100] boundedLineHundredInit) v = 1 ∧
    (G.gremlinStepInv C)^[100] ((G.gremlinStep C)^[100] boundedLineHundredInit) =
      boundedLineHundredInit := by
  intro G C
  have hC : ∀ v : Fin 100, C v ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦
    hadamardCoin_mem_unitaryGroup
  rcases boundedLine_heterogeneous_unitary_and_prob 100 hC 100 boundedLineHundredInit with
    ⟨hU, hprob, hrev⟩
  refine ⟨hU, ?_, hrev⟩
  rw [hprob]
  rw [Finset.sum_eq_single (50 : Fin 100)]
  · simp [vertexProb_eq_sum, boundedLineHundredInit, Fin.sum_univ_two]
  · intro v _ hv
    simp [vertexProb_eq_sum, boundedLineHundredInit, hv]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### Section 3.5: 2D lattice with arbitrary symmetric barriers & double-slit experiment -/

/-- Opposite direction involution on a 2D lattice (`0 = left`, `1 = right`, `2 = up`, `3 = down`),
encoding `reflect` along `lr` (`0 ↔ 1`) and `ud` (`2 ↔ 3`) (`main.tex:602-605`). -/
def opp2D (d : Fin 4) : Fin 4 :=
  match d.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

/-- `opp2D` is involutive. -/
theorem opp2D_involutive : Function.Involutive opp2D := by
  intro d
  fin_cases d <;> rfl

/-- Raw 4-neighbor step on the rectangular grid `Fin W × Fin H` without interior barriers
(`0 = left`, `1 = right`, `2 = up`, `3 = down`). -/
def latticeStepRaw (W H : ℕ) (p : Fin W × Fin H) (d : Fin 4) : Option (Fin W × Fin H) :=
  match d.val with
  | 0 => if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none
  | 1 => if h : p.1.val + 1 < W then some (⟨p.1.val + 1, h⟩, p.2) else none
  | 2 => if h : p.2.val + 1 < H then some (p.1, ⟨p.2.val + 1, h⟩) else none
  | _ => if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none

private theorem latticeStepRaw_symm (W H : ℕ) (p q : Fin W × Fin H) (d : Fin 4) :
    latticeStepRaw W H p d = some q ↔ latticeStepRaw W H q (opp2D d) = some p := by
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hfin4 d with rfl | rfl | rfl | rfl
  · simp only [latticeStepRaw, opp2D, Fin.val_zero, Fin.val_one]
    constructor <;> intro h
    · split_ifs at h with hp
      simp only [Option.some.injEq] at h
      subst h
      have hq : p.1.val - 1 + 1 < W := by omega
      simp only [hq, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · split_ifs at h with hq
      simp only [Option.some.injEq] at h
      subst h
      have hp : 0 < q.1.val + 1 := by omega
      simp only [hp, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl
  · simp only [latticeStepRaw, opp2D, Fin.val_zero, Fin.val_one]
    constructor <;> intro h
    · split_ifs at h with hp
      simp only [Option.some.injEq] at h
      subst h
      have hq : 0 < p.1.val + 1 := by omega
      simp only [hq, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl
    · split_ifs at h with hq
      simp only [Option.some.injEq] at h
      subst h
      have hp : q.1.val - 1 + 1 < W := by omega
      simp only [hp, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · simp only [latticeStepRaw, opp2D, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl]
    constructor <;> intro h
    · split_ifs at h with hp
      simp only [Option.some.injEq] at h
      subst h
      have hq : 0 < p.2.val + 1 := by omega
      simp only [hq, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel _ _))
    · split_ifs at h with hq
      simp only [Option.some.injEq] at h
      subst h
      have hp : q.2.val - 1 + 1 < H := by omega
      simp only [hp, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · simp only [latticeStepRaw, opp2D, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl]
    constructor <;> intro h
    · split_ifs at h with hp
      simp only [Option.some.injEq] at h
      subst h
      have hq : p.2.val - 1 + 1 < H := by omega
      simp only [hq, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · split_ifs at h with hq
      simp only [Option.some.injEq] at h
      subst h
      have hp : 0 < q.2.val + 1 := by omega
      simp only [hp, ↓reduceDIte, Option.some.injEq]
      exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel _ _))

private theorem latticeStepMasked_eq_some_iff (W H : ℕ) (active : Fin W × Fin H → Prop)
    [DecidablePred active] (p q : Fin W × Fin H) (d : Fin 4) :
    (if active p then
      match latticeStepRaw W H p d with
      | some r => if active r then some r else none
      | none => none
    else none) = some q ↔ active p ∧ active q ∧ latticeStepRaw W H p d = some q := by
  by_cases hp : active p
  · simp only [hp, ↓reduceIte, true_and]
    cases hraw : latticeStepRaw W H p d with
    | none => simp
    | some r =>
      by_cases hr : active r
      · simp only [hr, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨hr, rfl⟩
        · rintro ⟨_, h⟩
          exact h
      · simp only [hr, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff, not_and]
        intro hq hrq
        subst hrq
        exact hr hq
  · simp [hp]

/-- 2D lattice `Fin W × Fin H` with arbitrary barrier mask `active : Fin W × Fin H → Prop`
(vertices with `¬ active p` act as barriers whose incident edges are removed symmetrically, so
traversers reflect along `lr` or `ud`, `main.tex:557-655`). -/
def latticeAxisGraph (W H : ℕ) (active : Fin W × Fin H → Prop) [DecidablePred active] :
    AxisGraph (Fin W × Fin H) (Fin 4) where
  opp := opp2D
  opp_involutive := opp2D_involutive
  step p d :=
    if active p then
      match latticeStepRaw W H p d with
      | some q => if active q then some q else none
      | none => none
    else none
  step_symm p q d := by
    rw [latticeStepMasked_eq_some_iff, latticeStepMasked_eq_some_iff, latticeStepRaw_symm]
    tauto

/-- Unitarity, total probability conservation, and exact reversibility of the 2D Grover quantum
walk on any rectangular lattice with arbitrary symmetric barriers (`main.tex:613-655`). -/
theorem lattice_grover_unitary_and_prob (W H : ℕ) (active : Fin W × Fin H → Prop)
    [DecidablePred active] (n : ℕ) (ψ : Fin W × Fin H → Fin 4 → ℂ) :
    let G := latticeAxisGraph W H active
    let C : Fin W × Fin H → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ groverCoin
    G.stepMatrix C ^ n ∈ Matrix.unitaryGroup ((Fin W × Fin H) × Fin 4) ℂ ∧
    (∑ v : Fin W × Fin H, vertexProb ((G.gremlinStep C)^[n] ψ) v =
      ∑ v : Fin W × Fin H, vertexProb ψ v) ∧
    (G.gremlinStepInv C)^[n] ((G.gremlinStep C)^[n] ψ) = ψ := by
  intro G C
  have hC : ∀ v : Fin W × Fin H, C v ∈ Matrix.unitaryGroup (Fin 4) ℂ := fun _ ↦
    groverCoin_mem_unitaryGroup
  exact ⟨G.stepMatrix_pow_mem_unitaryGroup hC n,
    G.sum_vertexProb_gremlinStep_iterate hC n ψ,
    G.gremlinStepInv_iterate_gremlinStep_iterate hC n ψ⟩

/-- Active-vertex mask for the 20×20 double-slit lattice (Figure 4, `main.tex:557-563`):
all vertices outside the 10th and 11th rows (`y = 9, 10`) are open, and on those two screen rows
only the two 2-vertex-wide slits (`x ∈ {6, 7}` and `x ∈ {12, 13}`) are open. -/
def doubleSlitActive (p : Fin 20 × Fin 20) : Prop :=
  (p.2.val ≠ 9 ∧ p.2.val ≠ 10) ∨
    p.1.val = 6 ∨ p.1.val = 7 ∨ p.1.val = 12 ∨ p.1.val = 13

/-- Decidability of `doubleSlitActive`. -/
instance instDecidablePredDoubleSlitActive : DecidablePred doubleSlitActive :=
  fun p ↦ inferInstanceAs (Decidable ((p.2.val ≠ 9 ∧ p.2.val ≠ 10) ∨
    p.1.val = 6 ∨ p.1.val = 7 ∨ p.1.val = 12 ∨ p.1.val = 13))

/-- The 20×20 double-slit lattice as an `AxisGraph` (`main.tex:557-563`). -/
def doubleSlitGraph : AxisGraph (Fin 20 × Fin 20) (Fin 4) :=
  latticeAxisGraph 20 20 doubleSlitActive

/-- Each barrier row (`y = 9` and `y = 10`, i.e., 10th and 11th rows) contains exactly 4 open
slit vertices (`main.tex:562`). -/
theorem doubleSlit_slit_vertex_counts :
    (Finset.univ.filter fun x : Fin 20 ↦ doubleSlitActive (x, ⟨9, by decide⟩)).card = 4 ∧
    (Finset.univ.filter fun x : Fin 20 ↦ doubleSlitActive (x, ⟨10, by decide⟩)).card = 4 := by
  have hrow : ∀ r : Fin 20, r.val = 9 ∨ r.val = 10 →
      (Finset.univ.filter fun x : Fin 20 ↦ doubleSlitActive (x, r)) =
        {⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩} := by
    intro r hr
    ext x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, doubleSlitActive, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hrow ⟨9, by decide⟩ (Or.inl rfl), hrow ⟨10, by decide⟩ (Or.inr rfl)]
  decide

/-- Initial classical state of the double-slit experiment (`main.tex:562, 609, 613`):
single traverser at bottom-center `(10, 0)` with spin-up `[0, 0, 1, 0]ᵀ`. -/
def doubleSlitInit : Fin 20 × Fin 20 → Fin 4 → ℂ :=
  fun p ↦ if p = ((10 : Fin 20), (0 : Fin 20)) then ![0, 0, 1, 0] else 0

/-- The 26-iteration 2D double-slit Grover walk (`main.tex:613-655`) is unitary, conserves total
Born probability `= 1`, and is exactly reversible. -/
theorem doubleSlit_grover_unitary_prob_reversible :
    let C : Fin 20 × Fin 20 → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ groverCoin
    doubleSlitGraph.stepMatrix C ^ 26 ∈
      Matrix.unitaryGroup ((Fin 20 × Fin 20) × Fin 4) ℂ ∧
    ∑ v : Fin 20 × Fin 20, vertexProb ((doubleSlitGraph.gremlinStep C)^[26] doubleSlitInit) v =
      1 ∧
    (doubleSlitGraph.gremlinStepInv C)^[26]
      ((doubleSlitGraph.gremlinStep C)^[26] doubleSlitInit) = doubleSlitInit := by
  intro C
  rcases lattice_grover_unitary_and_prob 20 20 doubleSlitActive 26 doubleSlitInit with
    ⟨hU, hprob, hrev⟩
  refine ⟨hU, ?_, hrev⟩
  dsimp only [doubleSlitGraph]
  rw [hprob]
  rw [Finset.sum_eq_single ((10, 0) : Fin 20 × Fin 20)]
  · simp [vertexProb_eq_sum, doubleSlitInit, Fin.sum_univ_four]
  · intro v _ hv
    simp [vertexProb_eq_sum, doubleSlitInit, hv]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Concrete barrier-reflection vs. slit-transmission witness on `doubleSlitGraph`:
an upward-moving (`d = 2`) traverser below the mid-screen barrier at `(10, 8)` reflects in place
to downward spin (`d = 3`), whereas an upward-moving traverser aligned with a slit at `(6, 8)`
passes straight through into the slit at `(6, 9)` (`main.tex:625-646`). -/
theorem doubleSlit_barrier_and_slit_witness :
    doubleSlitGraph.shiftEquiv ((⟨10, by decide⟩, ⟨8, by decide⟩), 2) =
      ((⟨10, by decide⟩, ⟨8, by decide⟩), 3) ∧
    doubleSlitGraph.shiftEquiv ((⟨6, by decide⟩, ⟨8, by decide⟩), 2) =
      ((⟨6, by decide⟩, ⟨9, by decide⟩), 2) := by
  constructor
  · apply AxisGraph.shiftEquiv_of_step_none
    simp [doubleSlitGraph, latticeAxisGraph, latticeStepRaw, doubleSlitActive]
  · apply AxisGraph.shiftEquiv_of_step_some
    simp [doubleSlitGraph, latticeAxisGraph, latticeStepRaw, doubleSlitActive]

end Papers.arxiv_1511_06278
