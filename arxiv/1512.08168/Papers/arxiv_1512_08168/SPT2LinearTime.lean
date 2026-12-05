module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1512_08168.Defs
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import CslibFrontier.Algorithms.WordRAM.DFS.ForwardDFS
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.WordRAM.Time

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Turing
import Mathlib.Data.List.GetD

/-!
# Linear-Time Algorithm for `2-SPT` Pangram and Perfect Pangram Problems (Proposition 6.1)

Formalization of **Proposition 6.1** (`main.tex:425-445`) of Kazuhiro Inaba, *Quick Brown Fox in
Formal Languages* (`arXiv:1512.08168`): both `SPTPerfectPangram 2` and `SPTPangram 2` (which
coincide by downward closure, `sptPangram_eq_sptPerfectPangram 2`) are decidable in linear time
on the standard-basis Word RAM (`Cslib.WordRAM.UniformLinearTime .standard`) and belong to `P`
on multi-tape Turing machines (`Cslib.Complexity.P encSPT`).

Note: in a perfect pangram every letter occurs once, so a repeated length-2 forbidden pair
`[x, x] ∈ F` never occurs as a subsequence and imposes no ordering constraint; accordingly
`spt2Adj` includes only distinct forbidden pairs `(x, y)` with `x ≠ y`.

## Main definitions

* `spt2HasShortForb`: checks whether `[] ∈ F` or `[a] ∈ F` for some `a < |Σ|`.
* `spt2Adj`: directed graph on `Fin s.alphaSize` with arcs `(x, y)` for `[x, y] ∈ F`, `x ≠ y`.
* `spt2Size`, `encodeSPT2WordRAM`: linear-size Word-RAM input representation of a `2-SPT`
  instance.
* `spt2PangramCode`, `spt2PangramProgram`: standard-basis Word-RAM program running
  `Cslib.Algorithms.WordRAM.DFS.forwardDFSCode` and verifying in linear time that the reverse
  DFS finishing order is a valid topological order.

## Main results

* `spt2PerfectPangram_iff_acyclic`: exact graph-acyclicity characterization of `2-SPT` perfect
  pangram existence.
* `spt2Pangram_uniformLinearTime`, `spt2PerfectPangram_uniformLinearTime`: **Proposition 6.1**
  in `Cslib.WordRAM.UniformLinearTime .standard`.
* `spt2Pangram_mem_P`, `spt2PerfectPangram_mem_P`: **Table 1** corollaries in
  `Cslib.Complexity.P encSPT`.
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.DFS.Reg Cslib.WordRAM Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Acyclicity Characterization of `2-SPT` Perfect Pangrams -/

/-- Whether `s.forbidden` contains `[]` or a length-1 letter `[a]` (`a < s.alphaSize`), which
immediately excludes all pangrams over `Fin s.alphaSize`. -/
def spt2HasShortForb (s : SPTInstance) : Bool :=
  s.forbidden.any fun f =>
    match f with
    | [] => true
    | [x] => decide (x < s.alphaSize)
    | _ => false

theorem spt2HasShortForb_eq_true_iff (s : SPTInstance) :
    spt2HasShortForb s = true ↔
      [] ∈ s.forbidden ∨ ∃ a : Fin s.alphaSize, [a.val] ∈ s.forbidden := by
  simp only [spt2HasShortForb, List.any_eq_true]
  constructor
  · rintro ⟨f, hf, hcond⟩
    cases f with
    | nil => exact Or.inl hf
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [decide_eq_true_eq] at hcond
        exact Or.inr ⟨⟨x, hcond⟩, hf⟩
      | cons _ _ => simp at hcond
  · rintro (hnil | ⟨a, ha⟩)
    · exact ⟨[], hnil, rfl⟩
    · exact ⟨[a.val], ha, by simp [a.isLt]⟩

/-- Directed constraint graph on `Fin s.alphaSize`: edge `u → v` when `[u.val, v.val] ∈ F` and
`u ≠ v` (`u` must appear after `v` in any valid perfect pangram, equivalently `u` before `v` in
its reverse). -/
def spt2Adj (s : SPTInstance) (u : Fin s.alphaSize) : List (Fin s.alphaSize) :=
  s.forbidden.flatMap fun f =>
    match f with
    | [x, y] =>
      if x = u.val then
        if x ≠ y then
          if hy : y < s.alphaSize then [⟨y, hy⟩] else []
        else []
      else []
    | _ => []

private def spt2AdjRaw (s : SPTInstance) (u : ℕ) : List ℕ :=
  s.forbidden.flatMap fun f =>
    match f with
    | [x, y] =>
      if decide (x = u) && decide (x ≠ y) && decide (y < s.alphaSize) then [y] else []
    | _ => []

private theorem spt2AdjRaw_eq_map (s : SPTInstance) (u : Fin s.alphaSize) :
    spt2AdjRaw s u.val = (spt2Adj s u).map Fin.val := by
  simp only [spt2AdjRaw, spt2Adj, List.map_flatMap]
  congr 1
  funext f
  cases f with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      cases rest' with
      | nil =>
        by_cases hx : x = u.val
        · subst hx
          by_cases hxy : u.val = y <;> by_cases hy : y < s.alphaSize <;> simp [hxy, hy]
        · simp [hx]
      | cons _ _ => rfl

theorem edge_spt2Adj_iff {s : SPTInstance} {u v : Fin s.alphaSize} :
    Edge (spt2Adj s) u v ↔ [u.val, v.val] ∈ s.forbidden ∧ u ≠ v := by
  simp only [Edge, spt2Adj, List.mem_flatMap]
  constructor
  · rintro ⟨f, hf, hmem⟩
    cases f with
    | nil => simp at hmem
    | cons x rest =>
      cases rest with
      | nil => simp at hmem
      | cons y rest' =>
        cases rest' with
        | nil =>
          dsimp only at hmem
          split_ifs at hmem with hx hxy hy
          · simp only [List.mem_singleton] at hmem
            have hy' : y = v.val := congrArg Fin.val hmem.symm
            refine ⟨by simpa [hx, hy'] using hf, fun huv => hxy ?_⟩
            rw [hx, hy', huv]
          · simp at hmem
          · simp at hmem
          · simp at hmem
        | cons _ _ => simp at hmem
  · rintro ⟨hf, hne⟩
    refine ⟨[u.val, v.val], hf, ?_⟩
    have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
    simp [hval, v.isLt]

/-- Helper: in any duplicate-free list `w`, `[a, b] <+ w` iff `a, b ∈ w` and
`w.idxOf a < w.idxOf b`. -/
private theorem sublist_pair_iff_idxOf_lt {α : Type*} [DecidableEq α] {w : List α}
    (hnd : w.Nodup) {a b : α} (ha : a ∈ w) (hb : b ∈ w) :
    List.Sublist [a, b] w ↔ w.idxOf a < w.idxOf b := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa
      by_cases hxb : x = b
      · subst hxb
        simp only [List.idxOf_cons_self, lt_self_iff_false, iff_false]
        intro hsub
        rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, hrl⟩
        · exact hnd.1 (h.subset List.mem_cons_self)
        · obtain ⟨-, rfl⟩ : x = x ∧ r = [x] := by simpa using hr.symm
          exact hnd.1 (List.singleton_sublist.mp hrl)
      · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb, Nat.succ_pos, iff_true]
        exact List.Sublist.cons_cons x (List.singleton_sublist.mpr hb')
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      by_cases hxb : x = b
      · subst hxb
        simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hxa, Nat.not_lt_zero, iff_false]
        intro hsub
        rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, _⟩
        · exact hnd.1 (h.subset (by simp))
        · have : x = a := by simpa using (List.cons.inj hr.symm).1
          exact hxa this
      · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb, Nat.succ_lt_succ_iff,
          ← ih hnd.2 ha' hb']
        constructor
        · intro hsub
          rcases List.sublist_cons_iff.mp hsub with h | ⟨r, hr, _⟩
          · exact h
          · exact absurd (by simpa using (List.cons.inj hr.symm).1) hxa
        · exact List.Sublist.cons x

/-- **Graph acyclicity characterization of `2-SPT` (`main.tex:431-445`)**:
`s ∈ SPTPerfectPangram 2` iff `s` forbids neither `[]` nor any singleton `[a]` (`a < |Σ|`) and
the directed constraint graph `spt2Adj s` is acyclic. -/
theorem spt2PerfectPangram_iff_acyclic (s : SPTInstance) :
    s ∈ SPTPerfectPangram 2 ↔
      spt2HasShortForb s = false ∧ Relation.Acyclic (Edge (spt2Adj s)) := by
  rw [mem_sptPerfectPangram_iff]
  constructor
  · rintro ⟨w, hwL, hwE⟩
    rw [SPTInstance.mem_language_iff] at hwL
    rw [mem_perfectPangramLanguage_iff] at hwE
    have hnoShort : spt2HasShortForb s = false := by
      cases hb : spt2HasShortForb s with
      | false => rfl
      | true =>
        exfalso
        rcases (spt2HasShortForb_eq_true_iff s).mp hb with hnil | ⟨a, ha⟩
        · exact hwL [] hnil (by simp) (List.nil_sublist _)
        · exact hwL [a.val] ha (by simp)
            (List.singleton_sublist.mpr (List.mem_map_of_mem (hwE.2 a)))
    refine ⟨hnoShort, ?_⟩
    have htopo : IsTopologicalOrder (spt2Adj s) w.reverse := by
      refine ⟨List.nodup_reverse.mpr hwE.1, fun v => List.mem_reverse.mpr (hwE.2 v),
        fun u v huv => ?_⟩
      obtain ⟨hforb, hne⟩ := edge_spt2Adj_iff.mp huv
      have hidx_ne : w.idxOf u ≠ w.idxOf v := fun h =>
        hne (by
          have hu := List.idxOf_lt_length_iff.mpr (hwE.2 u)
          have hv := List.idxOf_lt_length_iff.mpr (hwE.2 v)
          have := List.getElem_idxOf hu
          rw [← this, ← List.getElem_idxOf hv]
          congr 1)
      have hgt : w.idxOf v < w.idxOf u := by
        by_contra hle
        have hlt : w.idxOf u < w.idxOf v := by omega
        have hsub : List.Sublist [u, v] w :=
          (sublist_pair_iff_idxOf_lt hwE.1 (hwE.2 u) (hwE.2 v)).mpr hlt
        exact hwL [u.val, v.val] hforb (by simp) (by simpa using hsub.map Fin.val)
      have hvu : List.Sublist [v, u] w :=
        (sublist_pair_iff_idxOf_lt hwE.1 (hwE.2 v) (hwE.2 u)).mpr hgt
      simpa using hvu.reverse
    exact htopo.acyclic
  · rintro ⟨hnoShort, hacyc⟩
    obtain ⟨l, hl⟩ := acyclic_iff_exists_isTopologicalOrder.mp hacyc
    let w := l.reverse
    have hwE' : w.Nodup ∧ ∀ a : Fin s.alphaSize, a ∈ w :=
      ⟨List.nodup_reverse.mpr hl.nodup, fun a => List.mem_reverse.mpr (hl.mem a)⟩
    have hwE : w ∈ perfectPangramLanguage (Fin s.alphaSize) :=
      mem_perfectPangramLanguage_iff.mpr hwE'
    refine ⟨w, (SPTInstance.mem_language_iff 2 s w).mpr fun f hf hlen hsub => ?_, hwE⟩
    cases f with
    | nil =>
      have : spt2HasShortForb s = true := (spt2HasShortForb_eq_true_iff s).mpr (Or.inl hf)
      rw [hnoShort] at this; cases this
    | cons x rest =>
      cases rest with
      | nil =>
        have hx : x ∈ w.map Fin.val := List.singleton_sublist.mp hsub
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        have : spt2HasShortForb s = true := (spt2HasShortForb_eq_true_iff s).mpr (Or.inr ⟨a, hf⟩)
        rw [hnoShort] at this; cases this
      | cons y rest' =>
        cases rest' with
        | nil =>
          have hmem_x : x ∈ w.map Fin.val := hsub.subset List.mem_cons_self
          have hmem_y : y ∈ w.map Fin.val := hsub.subset (by simp)
          obtain ⟨u, -, rfl⟩ := List.mem_map.mp hmem_x
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp hmem_y
          have hnd_map : (w.map Fin.val).Nodup :=
            (List.nodup_map_iff_inj_on hwE'.1).mpr fun _ _ _ _ h => Fin.ext h
          have hlt_map := (sublist_pair_iff_idxOf_lt hnd_map hmem_x hmem_y).mp hsub
          have hne : u ≠ v := fun huv => by subst huv; exact lt_irrefl _ hlt_map
          have hedge : Edge (spt2Adj s) u v := edge_spt2Adj_iff.mpr ⟨hf, hne⟩
          have huv_l : List.Sublist [u, v] l := hl.sublist u v hedge
          have hvu_w : List.Sublist [v, u] w := by simpa [w] using huv_l.reverse
          have hvu_map : List.Sublist [v.val, u.val] (w.map Fin.val) := by
            simpa using hvu_w.map Fin.val
          have hgt_map := (sublist_pair_iff_idxOf_lt hnd_map hmem_y hmem_x).mp hvu_map
          omega
        | cons _ _ => simp at hlen

/-! ### Linear-Size Word-RAM Input Encoding & Program (`O(|Σ| + |F|)`) -/

/-- Natural input size `|Σ| + |F|` of a `2-SPT` instance (`main.tex:95-96, 417-418`). -/
def spt2Size (s : SPTInstance) : ℕ :=
  s.alphaSize + s.forbidden.length

/-- Flat directed edge list `[u₀, v₀, u₁, v₁, ...]` for linear verification of topological order. -/
def spt2FlatEdges (s : SPTInstance) : List ℕ :=
  (List.finRange s.alphaSize).flatMap fun u =>
    (spt2Adj s u).flatMap fun v => [u.val, v.val]

/-- Base address `wb` of the CSR arrays inside `encodeSPT2WordRAM s`. -/
def spt2WorkBase (s : SPTInstance) : ℕ :=
  4 + 2 * csrOffset (spt2Adj s) s.alphaSize

/-- Word-RAM input word list for a `2-SPT` instance `s`:
`[n, m, badFlag] ++ flatEdges ++ csrOffsets ++ csrArcs`. -/
def encodeSPT2WordRAM (s : SPTInstance) : List ℕ :=
  let n := s.alphaSize
  let m := csrOffset (spt2Adj s) n
  let bad := if spt2HasShortForb s then 1 else 0
  n :: m :: bad ::
    (spt2FlatEdges s ++
      (List.range (n + 1)).map (csrOffset (spt2Adj s)) ++
      (List.finRange n).flatMap fun u => (spt2Adj s u).map Fin.val)

private theorem csrOffset_spt2Adj_le (s : SPTInstance) :
    csrOffset (spt2Adj s) s.alphaSize ≤ s.forbidden.length := by
  have hsum : csrOffset (spt2Adj s) s.alphaSize =
      ((List.finRange s.alphaSize).map fun u => (spt2Adj s u).length).sum := by
    simp [csrOffset, List.take_of_length_le]
  rw [hsum]
  let elemFn : Fin s.alphaSize → List ℕ → List (Fin s.alphaSize) := fun u f =>
    match f with
    | [x, y] =>
      if x = u.val then
        if x ≠ y then
          if hy : y < s.alphaSize then [⟨y, hy⟩] else []
        else []
      else []
    | _ => []
  have haux : ∀ (fs : List (List ℕ)),
      ((List.finRange s.alphaSize).map fun u => (fs.flatMap (elemFn u)).length).sum ≤
        fs.length := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have hsplit : ((List.finRange s.alphaSize).map fun u =>
          ((f :: fs).flatMap (elemFn u)).length).sum =
          ((List.finRange s.alphaSize).map fun u => (elemFn u f).length).sum +
          ((List.finRange s.alphaSize).map fun u => (fs.flatMap (elemFn u)).length).sum := by
        have hadd : ∀ l : List (Fin s.alphaSize),
            (l.map fun u => ((f :: fs).flatMap (elemFn u)).length).sum =
              (l.map fun u => (elemFn u f).length).sum +
              (l.map fun u => (fs.flatMap (elemFn u)).length).sum := by
          intro l
          induction l with
          | nil => simp
          | cons u us ihu =>
            rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
              List.sum_cons, List.flatMap_cons, List.length_append, ihu]
            omega
        exact hadd _
      have hone : ((List.finRange s.alphaSize).map fun u => (elemFn u f).length).sum ≤ 1 := by
        cases f with
        | nil => simp [elemFn]
        | cons x rest =>
          cases rest with
          | nil => simp [elemFn]
          | cons y rest' =>
            cases rest' with
            | nil =>
              have hle : ∀ (l : List (Fin s.alphaSize)), l.Nodup →
                  (l.map fun u => (elemFn u [x, y]).length).sum ≤ 1 := by
                intro l
                induction l with
                | nil => intro _; simp
                | cons u us ihu =>
                  intro hnd
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons, elemFn]
                  by_cases hxu : x = u.val
                  · have hrest0 : (us.map fun v => (elemFn v [x, y]).length).sum = 0 := by
                      apply List.sum_eq_zero
                      intro k hk
                      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
                      have hne : x ≠ v.val := fun h => hnd.1 ((Fin.ext (hxu.symm.trans h)) ▸ hv)
                      simp [elemFn, hne]
                    rw [hrest0]; split_ifs <;> simp
                  · simp only [hxu, ↓reduceIte, List.length_nil, Nat.zero_add]
                    exact ihu hnd.2
              exact hle _ (List.nodup_finRange _)
            | cons _ _ => simp [elemFn]
      rw [hsplit, List.length_cons]
      omega
  exact haux s.forbidden

private theorem length_spt2FlatEdges (s : SPTInstance) :
    (spt2FlatEdges s).length = 2 * csrOffset (spt2Adj s) s.alphaSize := by
  simp only [spt2FlatEdges, List.length_flatMap, csrOffset,
    List.take_of_length_le (by simp : (List.finRange s.alphaSize).length ≤ s.alphaSize)]
  induction List.finRange s.alphaSize with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have h2 : ((spt2Adj s u).map fun v => [u.val, v.val].length).sum =
        2 * (spt2Adj s u).length := by
      induction spt2Adj s u with
      | nil => simp
      | cons _ xs ihx =>
        rw [List.map_cons, List.sum_cons, List.length_cons, ihx]
        dsimp only [List.length]
        omega
    rw [h2, ih]; omega

private theorem length_spt2Arcs (s : SPTInstance) :
    ((List.finRange s.alphaSize).flatMap fun u => (spt2Adj s u).map Fin.val).length =
      csrOffset (spt2Adj s) s.alphaSize := by
  simp [csrOffset, List.length_flatMap, List.take_of_length_le]

/-- Upper bound on all words used during execution of `spt2PangramCode s`. -/
def spt2WordBound (s : SPTInstance) : ℕ :=
  16 * (spt2Size s + 1)

private theorem fits_spt2WordBound_of_logWidth (s : SPTInstance) {w : ℕ}
    (hw : logWidth 6 (spt2Size s) ≤ w) : Fits w (spt2WordBound s) := by
  rw [fits_iff]
  unfold spt2WordBound
  have hmono : 2 ^ logWidth 6 (spt2Size s) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  by_cases h0 : spt2Size s = 0
  · rw [h0] at hmono ⊢
    simp only [logWidth, Nat.log_zero_right] at hmono
    omega
  · have hpow := fits_of_lt_pow (k := 6) (n := spt2Size s) (v := 16 * (spt2Size s + 1)) ?_
    · rw [fits_iff] at hpow
      exact lt_of_lt_of_le hpow hmono
    · have h2 : 2 ≤ spt2Size s + 1 := by omega
      have h32 : 32 ≤ (spt2Size s + 1) ^ 5 := by
        calc 32 = 2 ^ 5 := by decide
          _ ≤ (spt2Size s + 1) ^ 5 := Nat.pow_le_pow_left h2 5
      calc 16 * (spt2Size s + 1) < 32 * (spt2Size s + 1) := by omega
        _ ≤ (spt2Size s + 1) ^ 5 * (spt2Size s + 1) := Nat.mul_le_mul_right _ h32
        _ = (spt2Size s + 1) ^ 6 := by ring

private theorem inputFits_encodeSPT2WordRAM (s : SPTInstance) {w : ℕ}
    (hfit : Fits w (spt2WordBound s)) : InputFits w (encodeSPT2WordRAM s) := by
  have hm := csrOffset_spt2Adj_le s
  refine ⟨hfit.of_le ?_, fun v hv => hfit.of_le ?_⟩
  · simp only [encodeSPT2WordRAM, List.length_cons, List.length_append, length_spt2FlatEdges,
      List.length_map, List.length_range, length_spt2Arcs, spt2WordBound, spt2Size]
    omega
  · simp only [encodeSPT2WordRAM, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, spt2FlatEdges] at hv
    rcases hv with rfl | rfl | rfl |
        ((⟨u, -, w', -, hv⟩ | ⟨k, hk, rfl⟩) | ⟨u, -, w', -, rfl⟩)
    · unfold spt2WordBound spt2Size; omega
    · unfold spt2WordBound spt2Size; omega
    · split_ifs <;> unfold spt2WordBound spt2Size <;> omega
    · simp only [List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have := u.isLt; unfold spt2WordBound spt2Size; omega
      · have := w'.isLt; unfold spt2WordBound spt2Size; omega
    · have := csrOffset_mono (spt2Adj s) (by omega : k ≤ s.alphaSize)
      unfold spt2WordBound spt2Size; omega
    · have := w'.isLt; unfold spt2WordBound spt2Size; omega

private abbrev sptMArcs : Fin 28 := ⟨2, by decide⟩
private abbrev sptBad : Fin 28 := ⟨4, by decide⟩

private def spt2SetupCode : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1; cThree ← #3;
  nVerts ← *cOne;
  addr ← cOne + cOne; sptMArcs ← *addr;
  sptBad ← *cThree;
  offB ← cThree + cOne; offB ← offB + sptMArcs; offB ← offB + sptMArcs;
  edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  revOffB ← edgeB + sptMArcs;
  revEdgeB ← revOffB + nVerts; revEdgeB ← revEdgeB + cOne;
  curB ← revEdgeB + sptMArcs;
  visB ← curB + nVerts; visB ← visB + cOne;
  ordB ← visB + nVerts;
  finB ← ordB;
  stkB ← ordB + nVerts; stkB ← stkB + nVerts;
  compB ← stkB + nVerts; compB ← compB + nVerts; compB ← compB + nVerts ]

/-- Loop 1 body: `compB[ordB[i]] := i` (inverse position of DFS finishing order). -/
private def invPosBody : Code .standard 28 := ram[
  addr ← ordB + iReg; uReg ← *addr;
  addr ← compB + uReg; *addr ← iReg;
  iReg ← iReg + cOne ]

/-- Loop 2 body: read `(u, v)` from `flatEdges` at `pReg`; if `¬ (compB[v] < compB[u])`, set
`outReg := 0`. -/
private def checkTopoEdgeBody : Code .standard 28 :=
  (ram[ uReg ← *pReg; pReg ← pReg + cOne; vReg ← *pReg; pReg ← pReg + cOne;
        addr ← compB + uReg; jReg ← *addr;
        addr ← compB + vReg; jEndReg ← *addr ]).seq
    ((Code.branch (.lt jEndReg jReg) (ram[ iReg ← iReg ]) (ram[ outReg ← cZero ])).seq
      (ram[ iReg ← iReg + cOne ]))

/-- Structured linear-time Word-RAM program deciding `SPTPerfectPangram 2` (`= SPTPangram 2`). -/
def spt2PangramCode : Code .standard 28 :=
  spt2SetupCode.seq
    (Code.branch (.eq sptBad cOne)
      (ram[ outReg ← cZero ])
      (Code.branch (.eq nVerts cZero)
        (ram[ outReg ← cOne ])
        (forwardDFSCode.seq
          ((ram[ iReg ← cZero ]).seq
          ((Code.loop (.lt iReg nVerts) invPosBody).seq
          ((ram[ outReg ← cOne; pReg ← cThree + cOne; iReg ← cZero ]).seq
            (Code.loop (.lt iReg sptMArcs) checkTopoEdgeBody)))))))

/-- Flat linear-time Word-RAM program deciding `SPTPerfectPangram 2` (`= SPTPangram 2`). -/
def spt2PangramProgram : Program .standard 28 :=
  spt2PangramCode.program outReg

private theorem spt2_csrAt_init (s : SPTInstance) :
    CSRAt (spt2Adj s) (kOffAddr (spt2WorkBase s)) (kEdgeAddr (spt2WorkBase s) s.alphaSize)
      (Data.init (encodeSPT2WordRAM s) : Data 28).mem := by
  set n := s.alphaSize
  set m := csrOffset (spt2Adj s) n
  set fe := spt2FlatEdges s
  set offs := (List.range (n + 1)).map (csrOffset (spt2Adj s))
  set arcs := (List.finRange n).flatMap fun u => (spt2Adj s u).map Fin.val
  have hfe_len : fe.length = 2 * m := length_spt2FlatEdges s
  have hoffs_len : offs.length = n + 1 := by simp [offs]
  have hget_arcs : ∀ (u : Fin n) (k : ℕ) (hk : k < (spt2Adj s u).length),
      arcs[csrOffset (spt2Adj s) u.val + k]? = some ((spt2Adj s u)[k]).val := by
    intro u k hk
    have htake :
        (((List.finRange n).take u.val).flatMap fun v => (spt2Adj s v).map Fin.val).length =
        csrOffset (spt2Adj s) u.val := by
      simp [csrOffset, List.length_flatMap, n]
    have hsplit : List.finRange n =
        (List.finRange n).take u.val ++ u :: (List.finRange n).drop (u.val + 1) := by
      conv_lhs => rw [← List.take_append_drop u.val (List.finRange n)]
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    dsimp only [arcs]
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake]; omega), htake, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
  · have hadr : kOffAddr (spt2WorkBase s) + u = (2 * m + u) + 4 := by
      simp only [kOffAddr, spt2WorkBase, n, m]; omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeSPT2WordRAM, List.getElem?_cons_succ]
    change (fe ++ offs ++ arcs)[2 * m + u]?.getD 0 = _
    rw [List.append_assoc, List.getElem?_append_right (by rw [hfe_len]; omega), hfe_len,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [hoffs_len]; omega)]
    have hu' : u < n + 1 := by omega
    simp [offs, hu']
  · have hadr : kEdgeAddr (spt2WorkBase s) n + csrOffset (spt2Adj s) u.val + k =
        (2 * m + (n + 1) + (csrOffset (spt2Adj s) u.val + k)) + 4 := by
      simp only [kEdgeAddr, spt2WorkBase, n, m]; omega
    rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [encodeSPT2WordRAM, List.getElem?_cons_succ]
    change (fe ++ offs ++ arcs)[2 * m + (n + 1) + (csrOffset (spt2Adj s) u.val + k)]?.getD 0 = _
    rw [List.append_assoc, List.getElem?_append_right (by rw [hfe_len]; omega), hfe_len,
      Nat.add_assoc, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [hoffs_len]; omega), hoffs_len, Nat.add_sub_cancel_left,
      hget_arcs u k hk]
    rfl

private theorem spt2_mem_flatEdges (s : SPTInstance) {k : ℕ}
    (hk : k < 2 * csrOffset (spt2Adj s) s.alphaSize) :
    (Data.init (encodeSPT2WordRAM s) : Data 28).mem (4 + k) =
      (spt2FlatEdges s)[k]'(length_spt2FlatEdges s ▸ hk) := by
  have hadr : 4 + k = k + 4 := by omega
  rw [hadr, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  simp only [encodeSPT2WordRAM, List.getElem?_cons_succ, List.append_assoc]
  rw [List.getElem?_append_left (length_spt2FlatEdges s ▸ hk),
    List.getElem?_eq_getElem (length_spt2FlatEdges s ▸ hk)]
  rfl

private theorem spt2FlatEdges_pairs_iff (s : SPTInstance) :
    (∀ i (hi : i < csrOffset (spt2Adj s) s.alphaSize),
      ∃ u v : Fin s.alphaSize,
        (spt2FlatEdges s)[2 * i]'(by rw [length_spt2FlatEdges]; omega) = u.val ∧
        (spt2FlatEdges s)[2 * i + 1]'(by rw [length_spt2FlatEdges]; omega) = v.val ∧
        Edge (spt2Adj s) u v) ∧
    (∀ u v : Fin s.alphaSize, Edge (spt2Adj s) u v →
      ∃ (i : ℕ) (hi : i < csrOffset (spt2Adj s) s.alphaSize),
        (spt2FlatEdges s)[2 * i]'(by rw [length_spt2FlatEdges]; omega) = u.val ∧
        (spt2FlatEdges s)[2 * i + 1]'(by rw [length_spt2FlatEdges]; omega) = v.val) := by
  let pairs : List (Fin s.alphaSize × Fin s.alphaSize) :=
    (List.finRange s.alphaSize).flatMap fun u => (spt2Adj s u).map fun v => (u, v)
  have hpairs_len : pairs.length = csrOffset (spt2Adj s) s.alphaSize := by
    simp [pairs, csrOffset, List.length_flatMap, List.take_of_length_le]
  have hflat : spt2FlatEdges s = pairs.flatMap fun p => [p.1.val, p.2.val] := by
    simp only [spt2FlatEdges, pairs]
    induction List.finRange s.alphaSize with
    | nil => rfl
    | cons u us ih =>
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map, ih]
  have hpair_len : ∀ l : List (Fin s.alphaSize × Fin s.alphaSize),
      (l.flatMap fun p => [p.1.val, p.2.val]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  have hpair_get : ∀ (l : List (Fin s.alphaSize × Fin s.alphaSize)) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun p => [p.1.val, p.2.val])[2 * i]'(by rw [hpair_len]; omega) = (l[i]'hi).1.val ∧
      (l.flatMap fun p => [p.1.val, p.2.val])[2 * i + 1]'(by rw [hpair_len]; omega) =
        (l[i]'hi).2.val := by
    intro l
    induction l with
    | nil => intro _ hi; simp at hi
    | cons p ps ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i' =>
        have hi' : i' < ps.length := by simpa using hi
        have h := ih i' hi'
        have h1 : 2 * (i' + 1) = (2 * i') + 2 := by omega
        have h2 : 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 := by omega
        constructor
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, h1,
            List.getElem_cons_succ]
          exact h.1
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, h2,
            List.getElem_cons_succ]
          exact h.2
  have hmem_pairs : ∀ u v : Fin s.alphaSize, (u, v) ∈ pairs ↔ Edge (spt2Adj s) u v := by
    intro u v
    simp only [pairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq,
      Edge]
    constructor
    · rintro ⟨u', v', hv', rfl, rfl⟩; exact hv'
    · intro h; exact ⟨u, v, h, rfl, rfl⟩
  constructor
  · intro i hi
    have hi' : i < pairs.length := hpairs_len.symm ▸ hi
    obtain ⟨h1, h2⟩ := hpair_get pairs i hi'
    refine ⟨(pairs[i]'hi').1, (pairs[i]'hi').2, ?_, ?_, (hmem_pairs _ _).mp (List.getElem_mem hi')⟩
    · simpa [hflat] using h1
    · simpa [hflat] using h2
  · intro u v huv
    obtain ⟨i, hi', hpi⟩ := List.mem_iff_getElem.mp ((hmem_pairs u v).mpr huv)
    obtain ⟨h1, h2⟩ := hpair_get pairs i hi'
    refine ⟨i, hpairs_len ▸ hi', ?_, ?_⟩
    · simpa [hflat, hpi] using h1
    · simpa [hflat, hpi] using h2

private theorem spt2SetupCode_spec (s : SPTInstance) {w : ℕ} (hfit : Fits w (spt2WordBound s)) :
    let n := s.alphaSize
    let m := csrOffset (spt2Adj s) n
    let wb := spt2WorkBase s
    ∃ st, ExecWithin w spt2SetupCode (Data.init (encodeSPT2WordRAM s)) st 25 ∧
      st.mem = (Data.init (encodeSPT2WordRAM s) : Data 28).mem ∧
      st.regs nVerts = n ∧ st.regs sptMArcs = m ∧
      st.regs sptBad = (if spt2HasShortForb s then 1 else 0) ∧
      DfsRegs (kOffAddr wb) (kEdgeAddr wb n) (kVisAddr wb n m) (kOrdAddr wb n m)
        (kStkAddr wb n m) st ∧
      st.regs ordB = kOrdAddr wb n m ∧ st.regs compB = kCompAddr wb n m := by
  dsimp only
  have hm1 : (Data.init (encodeSPT2WordRAM s) : Data 28).mem 1 = s.alphaSize := rfl
  have hm2 : (Data.init (encodeSPT2WordRAM s) : Data 28).mem 2 =
      csrOffset (spt2Adj s) s.alphaSize := rfl
  have hm3 : (Data.init (encodeSPT2WordRAM s) : Data 28).mem 3 =
      (if spt2HasShortForb s then 1 else 0) := rfl
  have hm := csrOffset_spt2Adj_le s
  unfold spt2SetupCode
  wram_exec [Data.init_regs, hm1, hm2, hm3]
  · refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> wram_simp <;>
      dsimp only [spt2WorkBase, kOffAddr, kEdgeAddr, kRevOffAddr, kRevEdgeAddr, kCurAddr, kVisAddr,
        kOrdAddr, kStkAddr, kCompAddr] <;> omega
  all_goals exact hfit.of_le (by unfold spt2WordBound spt2Size; omega)

private theorem invPosLoop_spec {N w : ℕ} (O C : ℕ) (hOC : O + N ≤ C) (hfit : Fits w (C + N + 1))
    (ord : ℕ → ℕ) (hord_lt : ∀ k < N, ord k < N)
    (hord_inj : ∀ i < N, ∀ j < N, ord i = ord j → i = j) :
    ∀ (rem k : ℕ) (x : Data 28) (_ : k + rem = N),
      (∀ q < N, x.mem (O + q) = ord q) →
      (∀ q < k, x.mem (C + ord q) = q) →
      x.regs cOne = 1 → x.regs nVerts = N → x.regs ordB = O → x.regs compB = C →
      x.regs iReg = k →
      ∃ y, ExecWithin w (.loop (.lt iReg nVerts) invPosBody) x y (7 * rem + 2) ∧
        (∀ q < N, y.mem (C + ord q) = q) ∧
        (∀ a, a < C ∨ C + N ≤ a → y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | 0, k, x, hk, _, hinv, _, hN, _, _, hi => by
    have hend : ¬ (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, fun q hq => hinv q (by omega),
      fun _ _ => rfl, fun _ _ => rfl⟩
  | rem + 1, k, x, hk, hord, hinv, hc1, hN, hO, hC, hi => by
    have hmo : x.mem (O + k) = ord k := hord k (by omega)
    have hok_lt : ord k < N := hord_lt k (by omega)
    have hfit_ok : Fits w (O + k) := hfit.of_le (by omega)
    have hfit_ck : Fits w (C + ord k) := hfit.of_le (by omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    let x₁ :=
      ((((x.set addr (O + k)).set uReg (ord k)).set addr (C + ord k)).write (C + ord k) k).set
        iReg (k + 1)
    have hstep : ExecWithin (B := .standard) w invPosBody x x₁ 5 := by
      unfold invPosBody
      wram_exec [hO, hC, hi, hc1, hmo, hfit_ok, hfit_ck, hfit_k1]
    obtain ⟨y, hy_ex, hy_inv, hy_out, hy_fr⟩ :=
      invPosLoop_spec O C hOC hfit ord hord_lt hord_inj rem (k + 1) x₁ (by omega)
        (fun q hq => by
          simp only [x₁, Data.set_mem, Data.set_mem_apply, Data.write_mem]
          rw [Function.update_of_ne (by omega)]; exact hord q hq)
        (fun q hq => by
          simp only [x₁, Data.set_mem, Data.set_mem_apply, Data.write_mem]
          rcases eq_or_ne q k with rfl | hqk
          · exact Function.update_self _ _ _
          · have hne_ord : ord q ≠ ord k := fun h => hqk (hord_inj q (by omega) k (by omega) h)
            rw [Function.update_of_ne (by omega)]
            exact hinv q (by omega))
        (by wram_simp [x₁, hc1]) (by wram_simp [x₁, hN]) (by wram_simp [x₁, hO])
        (by wram_simp [x₁, hC]) (by wram_simp [x₁])
    have hlt : (Cond.lt iReg nVerts).Holds x := by rw [Cond.holds_lt]; omega
    refine ⟨y, (hstep.loop_iter hlt hy_ex).mono (by omega), hy_inv, fun a ha => ?_,
      fun r hr => (hy_fr r hr).trans (by wram_simp [x₁])⟩
    rw [hy_out a ha]
    simp only [x₁, Data.set_mem, Data.set_mem_apply, Data.write_mem]
    exact Function.update_of_ne (by omega) _ _

private theorem checkTopoEdgeLoop_spec {M N w : ℕ} (E C : ℕ)
    (hEC : E + 2 * M ≤ C) (hfit : Fits w (C + N + 1))
    (edgeU edgeV invP : ℕ → ℕ)
    (heU : ∀ i < M, edgeU i < N) (heV : ∀ i < M, edgeV i < N) :
    ∀ (rem k ok : ℕ) (x : Data 28) (_ : k + rem = M),
      (∀ i < M, x.mem (E + 2 * i) = edgeU i ∧ x.mem (E + 2 * i + 1) = edgeV i) →
      (∀ u < N, x.mem (C + u) = invP u) →
      (ok = 0 ∨ ok = 1) →
      (ok = 1 ↔ ∀ i < k, invP (edgeV i) < invP (edgeU i)) →
      x.regs cZero = 0 → x.regs cOne = 1 → x.regs sptMArcs = M → x.regs compB = C →
      x.regs pReg = E + 2 * k → x.regs iReg = k → x.regs outReg = ok →
      ∃ y, ExecWithin w (.loop (.lt iReg sptMArcs) checkTopoEdgeBody) x y (14 * rem + 2) ∧
        y.regs outReg ≤ 1 ∧
        (y.regs outReg = 1 ↔ ∀ i < M, invP (edgeV i) < invP (edgeU i))
  | 0, k, ok, x, hk, _, _, hok01, hok_iff, _, _, hM, _, _, hi, hok => by
    have hend : ¬ (Cond.lt iReg sptMArcs).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨x, ExecWithin.loop_exit hend, by rw [hok]; rcases hok01 with rfl | rfl <;> omega,
      by rw [hok, hok_iff]; simp [show k = M by omega]⟩
  | rem + 1, k, ok, x, hk, hedge, hinv, hok01, hok_iff, hc0, hc1, hM, hC, hp, hi, hok => by
    have hmu : x.mem (E + 2 * k) = edgeU k := (hedge k (by omega)).1
    have hmv : x.mem (E + 2 * k + 1) = edgeV k := (hedge k (by omega)).2
    have hiu : x.mem (C + edgeU k) = invP (edgeU k) := hinv _ (heU k (by omega))
    have hiv : x.mem (C + edgeV k) = invP (edgeV k) := hinv _ (heV k (by omega))
    have hfit_p1 : Fits w (E + 2 * k + 1) := hfit.of_le (by omega)
    have hfit_p2 : Fits w (E + 2 * k + 2) := hfit.of_le (by omega)
    have hfit_cu : Fits w (C + edgeU k) := hfit.of_le (by have := heU k (by omega); omega)
    have hfit_cv : Fits w (C + edgeV k) := hfit.of_le (by have := heV k (by omega); omega)
    have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
    let x0 := (((((((x.set uReg (edgeU k)).set pReg (E + 2 * k + 1)).set vReg (edgeV k)).set
        pReg (E + 2 * k + 2)).set addr (C + edgeU k)).set jReg (invP (edgeU k))).set
        addr (C + edgeV k)).set jEndReg (invP (edgeV k))
    have h0 : ExecWithin (B := .standard) w
        (ram[ uReg ← *pReg; pReg ← pReg + cOne; vReg ← *pReg; pReg ← pReg + cOne;
              addr ← compB + uReg; jReg ← *addr;
              addr ← compB + vReg; jEndReg ← *addr ]) x x0 8 := by
      wram_exec [hp, hc1, hC, hmu, hmv, hiu, hiv, hfit_p1, hfit_p2, hfit_cu, hfit_cv]
    let ok' := if invP (edgeV k) < invP (edgeU k) then ok else 0
    have hstep : ∃ x₁, ExecWithin w checkTopoEdgeBody x x₁ 12 ∧
        x₁.mem = x.mem ∧ x₁.regs pReg = E + 2 * (k + 1) ∧ x₁.regs iReg = k + 1 ∧
        x₁.regs outReg = ok' ∧
        x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs sptMArcs = M ∧ x₁.regs compB = C := by
      unfold checkTopoEdgeBody
      by_cases hlt : invP (edgeV k) < invP (edgeU k)
      · have hcond : (Cond.lt jEndReg jReg).Holds x0 := by rw [Cond.holds_lt]; wram_simp [x0, hlt]
        let x1 := x0.set iReg k
        have h1 : ExecWithin (B := .standard) w (ram[ iReg ← iReg ]) x0 x1 1 := by
          wram_exec [x0, hi]
        let x2 := x1.set iReg (k + 1)
        have h2 : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) x1 x2 1 := by
          wram_exec [x1, x0, hc1, hfit_k1]
        refine ⟨x2, (h0.seq ((h1.branch_pos hcond).seq h2)).mono (by omega), rfl,
          by wram_simp [x2, x1, x0]; omega, by wram_simp [x2],
          by wram_simp [x2, x1, x0, hok, ok', hlt],
          by wram_simp [x2, x1, x0, hc0], by wram_simp [x2, x1, x0, hc1],
          by wram_simp [x2, x1, x0, hM], by wram_simp [x2, x1, x0, hC]⟩
      · have hcond : ¬ (Cond.lt jEndReg jReg).Holds x0 := by rw [Cond.holds_lt]; wram_simp [x0, hlt]
        let x1 := x0.set outReg 0
        have h1 : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) x0 x1 1 := by
          wram_exec [x0, hc0]
        let x2 := x1.set iReg (k + 1)
        have h2 : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) x1 x2 1 := by
          wram_exec [x1, x0, hi, hc1, hfit_k1]
        refine ⟨x2, (h0.seq ((h1.branch_neg hcond).seq h2)).mono (by omega), rfl,
          by wram_simp [x2, x1, x0]; omega, by wram_simp [x2], by wram_simp [x2, x1, ok', hlt],
          by wram_simp [x2, x1, x0, hc0], by wram_simp [x2, x1, x0, hc1],
          by wram_simp [x2, x1, x0, hM], by wram_simp [x2, x1, x0, hC]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_mem, hx₁_p, hx₁_i, hx₁_ok, hx₁_0, hx₁_1, hx₁_M, hx₁_C⟩ := hstep
    obtain ⟨y, hy_ex, hy_le, hy_iff⟩ :=
      checkTopoEdgeLoop_spec E C hEC hfit edgeU edgeV invP heU heV rem (k + 1) ok' x₁ (by omega)
        (fun i hi' => ⟨hx₁_mem ▸ (hedge i hi').1, hx₁_mem ▸ (hedge i hi').2⟩)
        (fun u hu => hx₁_mem ▸ hinv u hu)
        (by dsimp only [ok']; by_cases h : invP (edgeV k) < invP (edgeU k) <;> simp [h, hok01])
        (by
          dsimp only [ok']
          by_cases hlt : invP (edgeV k) < invP (edgeU k)
          · simp only [hlt, ↓reduceIte, hok_iff]
            constructor
            · intro hall i hi'
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt' | rfl
              · exact hall i hlt'
              · exact hlt
            · intro hall i hi'; exact hall i (Nat.lt_succ_of_lt hi')
          · simp only [hlt, ↓reduceIte, zero_ne_one, false_iff, not_forall]
            exact ⟨k, Nat.lt_succ_self k, hlt⟩)
        hx₁_0 hx₁_1 hx₁_M hx₁_C hx₁_p hx₁_i hx₁_ok
    have hlt_loop : (Cond.lt iReg sptMArcs).Holds x := by rw [Cond.holds_lt]; omega
    exact ⟨y, (hx₁_ex.loop_iter hlt_loop hy_ex).mono (by omega), hy_le, hy_iff⟩

/-- **Linear-time Word-RAM specification of `spt2PangramCode`** (`main.tex:425-445`):
decides `s ∈ SPTPerfectPangram 2` in at most `120 * (spt2Size s + 1) - 1` instructions at every
word width admitting `spt2WordBound s`. -/
theorem spt2PangramCode_spec (s : SPTInstance) {w : ℕ} (hfit : Fits w (spt2WordBound s)) :
    ∃ y, ExecWithin w spt2PangramCode (Data.init (encodeSPT2WordRAM s)) y
        (120 * (spt2Size s + 1) - 1) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ s ∈ SPTPerfectPangram 2) := by
  let n := s.alphaSize
  let m := csrOffset (spt2Adj s) s.alphaSize
  let wb := spt2WorkBase s
  have hm := csrOffset_spt2Adj_le s
  obtain ⟨st, hst_ex, hst_mem, hst_n, hst_m, hst_bad, hst_dfs, hst_ord, hst_comp⟩ :=
    spt2SetupCode_spec s hfit
  rw [spt2PerfectPangram_iff_acyclic]
  by_cases hbad : spt2HasShortForb s = true
  · have hcond : (Cond.eq sptBad cOne).Holds st := by
      rw [Cond.holds_eq, hst_bad, hst_dfs.cone, hbad]; rfl
    let y := st.set outReg 0
    have hy_ex : ExecWithin (B := .standard) w (ram[ outReg ← cZero ]) st y 1 := by
      wram_exec [hst_dfs.czero]
    refine ⟨y, (hst_ex.seq (hy_ex.branch_pos hcond)).mono (by unfold spt2Size; omega),
      by wram_simp [y], by simp [y, hbad]⟩
  · have hbadF : spt2HasShortForb s = false := Bool.eq_false_iff.mpr hbad
    have hnbad : ¬ (Cond.eq sptBad cOne).Holds st := by
      rw [Cond.holds_eq, hst_bad, hst_dfs.cone, hbadF]; simp
    by_cases hn0 : n = 0
    · have hcond0 : (Cond.eq nVerts cZero).Holds st := by
        have hn0' : s.alphaSize = 0 := hn0
        rw [Cond.holds_eq, hst_n, hst_dfs.czero, hn0']
      let y := st.set outReg 1
      have hy_ex : ExecWithin (B := .standard) w (ram[ outReg ← cOne ]) st y 1 := by
        wram_exec [hst_dfs.cone]
      refine ⟨y, (hst_ex.seq ((hy_ex.branch_pos hcond0).branch_neg hnbad)).mono
        (by unfold spt2Size; omega), by wram_simp [y], ?_⟩
      simp only [y, Data.set_regs_self, hbadF, true_and, true_iff]
      exact ⟨fun v _ => absurd v.isLt (by omega)⟩
    · have hN : 0 < n := Nat.pos_of_ne_zero hn0
      have hncond0 : ¬ (Cond.eq nVerts cZero).Holds st := by
        rw [Cond.holds_eq, hst_n, hst_dfs.czero]; exact hn0
      have hfit_top : Fits w (kTopAddr wb n m + m + 4) := hfit.of_le (by
        simp only [kTopAddr, wb, spt2WorkBase, spt2WordBound, spt2Size]; omega)
      obtain ⟨s₁, hs₁_ex, hs₁_olen, hs₁_ord, _, hs₁_out, hs₁_fr⟩ :=
        forwardDFSCode_spec hN (spt2Adj s) wb m le_rfl hfit_top hst_dfs hst_n
          (hst_mem ▸ spt2_csrAt_init s)
      set ord := topologicalSort (spt2Adj s) (List.finRange n)
      have hord_nd : ord.Nodup := nodup_topologicalSort List.mem_finRange
      have hord_mem : ∀ v : Fin n, v ∈ ord := mem_topologicalSort List.mem_finRange
      let ordNat : ℕ → ℕ := fun k =>
        if hk : k < n then (ord[n - 1 - k]'(by omega)).val else 0
      have hord_lt : ∀ k < n, ordNat k < n := fun k hk => by
        simp only [ordNat, hk, ↓reduceDIte]; exact (ord[n - 1 - k]'(by omega)).isLt
      have hord_inj : ∀ i < n, ∀ j < n, ordNat i = ordNat j → i = j := by
        intro i hi j hj hij
        simp only [ordNat, hi, hj, ↓reduceDIte] at hij
        have hfin : ord[n - 1 - i]'(by omega) = ord[n - 1 - j]'(by omega) := Fin.ext hij
        have heq := (List.Nodup.getElem_inj_iff hord_nd).mp hfin
        omega
      let s₂ := s₁.set iReg 0
      have hs₂_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₁ s₂ 1 := by
        wram_exec [hs₁_fr, hst_dfs.czero]
      have hOC : kOrdAddr wb n m + n ≤ kCompAddr wb n m := by
        simp only [kOrdAddr, kCompAddr]; omega
      have hfit_comp : Fits w (kCompAddr wb n m + n + 1) :=
        hfit_top.of_le (by simp only [kCompAddr, kTopAddr]; omega)
      obtain ⟨s₃, hs₃_ex, hs₃_inv, hs₃_out, hs₃_fr⟩ :=
        invPosLoop_spec (kOrdAddr wb n m) (kCompAddr wb n m) hOC hfit_comp ordNat hord_lt hord_inj
          n 0 s₂ (by omega)
          (fun q hq => by
            simp only [s₂, Data.set_mem, ordNat, hq, ↓reduceDIte]
            have h1 := hs₁_ord (n - 1 - q) (by omega)
            have hsub : n - 1 - (n - 1 - q) = q := by omega
            simpa [hsub] using h1)
          (fun _ hq => absurd hq (Nat.not_lt_zero _))
          (by wram_simp [s₂, hs₁_fr, hst_dfs.cone]) (by wram_simp [s₂, hs₁_fr, hst_n]; rfl)
          (by wram_simp [s₂, hs₁_fr, hst_ord]; rfl) (by wram_simp [s₂, hs₁_fr, hst_comp]; rfl)
          (by wram_simp [s₂])
      let invP : ℕ → ℕ := fun u => if hu : u < n then n - 1 - ord.idxOf ⟨u, hu⟩ else 0
      have hs₃_invP : ∀ u < n, s₃.mem (kCompAddr wb n m + u) = invP u := by
        intro u hu
        have hidx_lt : ord.idxOf ⟨u, hu⟩ < n :=
          hs₁_olen ▸ List.idxOf_lt_length_iff.mpr (hord_mem ⟨u, hu⟩)
        let q := n - 1 - ord.idxOf ⟨u, hu⟩
        have hq_lt : q < n := by omega
        have hord_q : ordNat q = u := by
          simp only [ordNat, hq_lt, ↓reduceDIte]
          have hsub : n - 1 - q = ord.idxOf ⟨u, hu⟩ := by omega
          simp only [hsub, List.getElem_idxOf]
        have := hs₃_inv q hq_lt
        rw [hord_q] at this
        simpa [invP, hu, q] using this
      have hs₃_fr1 : ∀ r : Fin 28, r.val < 18 → s₃.regs r = st.regs r := fun r hr =>
        (hs₃_fr r hr).trans ((by wram_simp [s₂] : s₂.regs r = s₁.regs r).trans (hs₁_fr r hr))
      have hfit_4 : Fits w 4 := hfit.of_le (by unfold spt2WordBound; omega)
      let s₄ := ((s₃.set outReg 1).set pReg 4).set iReg 0
      have hs₄_ex : ExecWithin (B := .standard) w
          (ram[ outReg ← cOne; pReg ← cThree + cOne; iReg ← cZero ]) s₃ s₄ 3 := by
        wram_exec [hs₃_fr1, hst_dfs.cone, hst_dfs.cthree, hst_dfs.czero, hfit_4]
      let edgeU : ℕ → ℕ := fun i => (spt2FlatEdges s).getD (2 * i) 0
      let edgeV : ℕ → ℕ := fun i => (spt2FlatEdges s).getD (2 * i + 1) 0
      have hfe_pairs := spt2FlatEdges_pairs_iff s
      have heU : ∀ i < m, edgeU i < n := fun i hi => by
        obtain ⟨u, _, hu, _, _⟩ := hfe_pairs.1 i hi
        simp only [edgeU]
        rw [List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega), hu]
        exact u.isLt
      have heV : ∀ i < m, edgeV i < n := fun i hi => by
        obtain ⟨_, v, _, hv, _⟩ := hfe_pairs.1 i hi
        simp only [edgeV]
        rw [List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega), hv]
        exact v.isLt
      have hEC : 4 + 2 * m ≤ kCompAddr wb n m := by
        simp only [kCompAddr, wb, spt2WorkBase]; omega
      obtain ⟨y, hy_ex, hy_le, hy_iff⟩ :=
        checkTopoEdgeLoop_spec 4 (kCompAddr wb n m) hEC hfit_comp edgeU edgeV invP heU heV m 0 1 s₄
          (by omega)
          (fun i hi => by
            have hlow : ∀ a < wb,
                s₄.mem a = (Data.init (encodeSPT2WordRAM s) : Data 28).mem a := fun a ha => by
              rw [show s₄.mem a = s₃.mem a from rfl,
                hs₃_out a (Or.inl (by simp only [kCompAddr]; omega)),
                show s₂.mem a = s₁.mem a from rfl,
                hs₁_out a (by simp only [kVisAddr, kOrdAddr, kStkAddr]; omega), hst_mem]
            constructor
            · dsimp only [edgeU]
              rw [hlow _ (by simp only [wb, spt2WorkBase]; omega),
                spt2_mem_flatEdges s (by omega),
                List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega)]
            · dsimp only [edgeV]
              rw [show 4 + 2 * i + 1 = 4 + (2 * i + 1) by omega,
                hlow _ (by simp only [wb, spt2WorkBase]; omega),
                spt2_mem_flatEdges s (by omega),
                List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega)])
          (fun u hu => hs₃_invP u hu) (Or.inr rfl) (by simp)
          (by wram_simp [s₄, hs₃_fr1, hst_dfs.czero]) (by wram_simp [s₄, hs₃_fr1, hst_dfs.cone])
          (by wram_simp [s₄, hs₃_fr1, hst_m]; rfl) (by wram_simp [s₄, hs₃_fr1, hst_comp]; rfl)
          (by wram_simp [s₄]) (by wram_simp [s₄]) (by wram_simp [s₄])
      have htot : ExecWithin w spt2PangramCode (Data.init (encodeSPT2WordRAM s)) y
          (120 * (spt2Size s + 1) - 1) := by
        unfold spt2PangramCode
        exact (hst_ex.seq
          (((hs₁_ex.seq (hs₂_ex.seq (hs₃_ex.seq (hs₄_ex.seq hy_ex)))).branch_neg hncond0).branch_neg
            hnbad)).mono (by unfold spt2Size; omega)
      refine ⟨y, htot, hy_le, ?_⟩
      rw [hy_iff, hbadF]
      simp only [true_and]
      rw [← isTopologicalOrder_topologicalSort_iff (adj := spt2Adj s) List.mem_finRange]
      have hinv_eq : ∀ x : Fin s.alphaSize, invP x.val = n - 1 - ord.idxOf x := fun x => by
        dsimp only [invP]
        split_ifs with h
        · rfl
        · exact absurd x.isLt h
      constructor
      · intro hall
        refine ⟨hord_nd, hord_mem, fun u v huv => ?_⟩
        obtain ⟨i, hi, hu, hv⟩ := hfe_pairs.2 u v huv
        have hlt := hall i hi
        have hu_eq : edgeU i = u.val := by
          simp only [edgeU]
          rw [List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega), hu]
        have hv_eq : edgeV i = v.val := by
          simp only [edgeV]
          rw [List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega), hv]
        rw [hu_eq, hv_eq, hinv_eq u, hinv_eq v] at hlt
        have hidx_u : ord.idxOf u < n := hs₁_olen ▸ List.idxOf_lt_length_iff.mpr (hord_mem u)
        have hidx_v : ord.idxOf v < n := hs₁_olen ▸ List.idxOf_lt_length_iff.mpr (hord_mem v)
        exact (sublist_pair_iff_idxOf_lt hord_nd (hord_mem u) (hord_mem v)).mpr (by omega)
      · intro htopo i hi
        obtain ⟨u, v, hu, hv, huv⟩ := hfe_pairs.1 i hi
        have hsub := htopo.sublist u v huv
        have hlt := (sublist_pair_iff_idxOf_lt hord_nd (hord_mem u) (hord_mem v)).mp hsub
        have hidx_v : ord.idxOf v < n := hs₁_olen ▸ List.idxOf_lt_length_iff.mpr (hord_mem v)
        have hu_eq : edgeU i = u.val := by
          simp only [edgeU]
          rw [List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega), hu]
        have hv_eq : edgeV i = v.val := by
          simp only [edgeV]
          rw [List.getD_eq_getElem _ 0 (by rw [length_spt2FlatEdges]; omega), hv]
        rw [hu_eq, hv_eq, hinv_eq u, hinv_eq v]
        omega

/-- **Proposition 6.1 (`main.tex:425-445`)**: the perfect pangram problem for `2-SPT` is
decidable in uniform linear time (`O(|Σ| + |F|)` instructions) on the standard-basis Word RAM. -/
theorem spt2PerfectPangram_uniformLinearTime :
    UniformLinearTime .standard (SPTPerfectPangram 2) (fun _ => encodeSPT2WordRAM) spt2Size := by
  refine ⟨120, 6, by decide, 28, spt2PangramProgram, ?_, ?_⟩
  · intro s w hw _
    have hfit := fits_spt2WordBound_of_logWidth s hw
    obtain ⟨y, ⟨steps, hsteps, hexec⟩, hy_le, hy_iff⟩ := spt2PangramCode_spec s hfit
    exact ⟨y.regs outReg, steps + 1, hexec.executes outReg, by dsimp only; omega, hy_le, hy_iff⟩
  · exact InputAdmissible.of_width (fun s => logWidth 6 (spt2Size s))
      (fun _ => le_rfl)
      (fun s => inputFits_encodeSPT2WordRAM s (fits_spt2WordBound_of_logWidth s le_rfl))

/-- **Proposition 6.1 (`main.tex:425-445`)**: the pangram problem for `2-SPT` is decidable in
uniform linear time (`O(|Σ| + |F|)` instructions) on the standard-basis Word RAM. -/
theorem spt2Pangram_uniformLinearTime :
    UniformLinearTime .standard (SPTPangram 2) (fun _ => encodeSPT2WordRAM) spt2Size := by
  rw [sptPangram_eq_sptPerfectPangram 2]
  exact spt2PerfectPangram_uniformLinearTime

/-! ### Multi-Tape Turing-Machine Corollaries (`SPTPerfectPangram 2, SPTPangram 2 ∈ P encSPT`) -/

private theorem computableInPolyTime_spt2HasShortForb :
    ComputableInPolyTime spt2HasShortForb encSPT encBool := by
  let encP := encPair encUnary (encList encNat)
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length) encP encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp (snd _ _)
  have h0 : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 0) 0
  have hcond := bool_or' (decide_eq' hlen (const 0))
    (bool_and' (decide_eq' hlen (const 1)) (binary_lt' h0 (unary_to_binary.comp (fst _ _))))
  have hstep : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        match p.2 with
        | [] => true
        | [x] => decide (x < p.1)
        | _ => false) encP encBool :=
    hcond.of_enc_eq fun p => congrArg encBool (by
      rcases p with ⟨a, f⟩
      cases f with
      | nil => simp
      | cons x rest => cases rest with | nil => simp | cons _ _ => simp)
  exact (anyWith hstep computableInPolyTime_spt_alphaSize
    computableInPolyTime_spt_forbidden).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_spt2AdjRaw :
    ComputableInPolyTime (fun p : SPTInstance × ℕ => spt2AdjRaw p.1 p.2)
      (encPair encSPT encUnary) (encList encNat) := by
  let encP := encPair (encPair encUnary encUnary) (encList encNat)
  have hlen2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => decide (p.2.length = 2))
      encP encBool :=
    decide_eq' ((length (enc := encNat) (encL := encList encNat)).comp (snd _ _)) (const 2)
  have h0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 0) 0
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.getD 1 0) encP encNat :=
    listGetDWithInput (snd _ _) (const 1) 0
  have hcond := bool_and' hlen2
    (bool_and' (bool_and' (decide_eq' h0 (unary_to_binary.comp (fst _ _).snd'))
      (bool_not.comp (decide_eq' h0 h1)))
      (binary_lt' h1 (unary_to_binary.comp (fst _ _).fst')))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        match p.2 with
        | [x, y] =>
          if decide (x = p.1.2) && decide (x ≠ y) && decide (y < p.1.1) then [y] else []
        | _ => []) encP (encList encNat) :=
    (ComputableInPolyTime.ite' hcond ((cons encNat).comp (h1.prod (const []))) (const [])).of_enc_eq
      fun p => congrArg (encList encNat) (by
        rcases p with ⟨⟨a, u⟩, f⟩
        cases f with
        | nil => rfl
        | cons x rest =>
          cases rest with
          | nil => rfl
          | cons y rest' => cases rest' with | nil => simp | cons _ _ => rfl)
  exact (flatMapWith hstep
    ((computableInPolyTime_spt_alphaSize.comp (fst encSPT encUnary)).prod (snd encSPT encUnary))
    (computableInPolyTime_spt_forbidden.comp (fst encSPT encUnary))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_encodeSPT2WordRAM :
    ComputableInPolyTime encodeSPT2WordRAM encSPT (encList encNat) := by
  have hn := computableInPolyTime_spt_alphaSize
  have hbad : ComputableInPolyTime (fun s : SPTInstance => if spt2HasShortForb s then 1 else 0)
      encSPT encNat :=
    ComputableInPolyTime.ite' computableInPolyTime_spt2HasShortForb (const 1) (const 0)
  have hdeg : ComputableInPolyTime (fun p : SPTInstance × ℕ => (spt2AdjRaw p.1 p.2).length)
      (encPair encSPT encUnary) encNat :=
    unary_to_binary.comp
      ((length (enc := encNat) (encL := encList encNat)).comp computableInPolyTime_spt2AdjRaw)
  have hoff_at : ComputableInPolyTime
      (fun p : SPTInstance × ℕ => ((List.range p.2).map fun u => (spt2AdjRaw p.1 u).length).sum)
      (encPair encSPT encUnary) encNat :=
    binary_sum.comp (mapWith hdeg (fst _ _) (ComputableInPolyTime.range.comp (snd _ _)))
  have hoff_eq : ∀ (s : SPTInstance) (k : ℕ) (hk : k ≤ s.alphaSize),
      ((List.range k).map fun u => (spt2AdjRaw s u).length).sum = csrOffset (spt2Adj s) k := by
    intro s k hk
    simp only [csrOffset]
    congr 1
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i hi1 hi2
      have hi_lt : i < s.alphaSize := by simp at hi1; omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_finRange]
      simpa using congrArg List.length (spt2AdjRaw_eq_map s ⟨i, hi_lt⟩)
  have hoffs : ComputableInPolyTime
      (fun s : SPTInstance => (List.range (s.alphaSize + 1)).map (csrOffset (spt2Adj s)))
      encSPT (encList encNat) := by
    have h1 := mapWith hoff_at id' (ComputableInPolyTime.range.comp (unary_add' hn (const 1)))
    refine h1.of_enc_eq fun s => congrArg (encList encNat) (List.map_congr_left fun k hk => ?_)
    exact (hoff_eq s k (by simp at hk; omega)).symm
  have hm : ComputableInPolyTime (fun s : SPTInstance => csrOffset (spt2Adj s) s.alphaSize)
      encSPT encNat :=
    (hoff_at.comp (id'.prod hn)).of_enc_eq fun s =>
      congrArg encNat (hoff_eq s s.alphaSize le_rfl).symm
  have harcs : ComputableInPolyTime
      (fun s : SPTInstance =>
        (List.finRange s.alphaSize).flatMap fun u => (spt2Adj s u).map Fin.val)
      encSPT (encList encNat) := by
    have h1 := flatMapWith computableInPolyTime_spt2AdjRaw id' (ComputableInPolyTime.range.comp hn)
    refine h1.of_enc_eq fun s => congrArg (encList encNat) ?_
    simp only [Function.comp_apply]
    have hr : List.range s.alphaSize = (List.finRange s.alphaSize).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hr, List.flatMap_map]
    congr 1; funext u; exact (spt2AdjRaw_eq_map s u).symm
  have hflat : ComputableInPolyTime spt2FlatEdges encSPT (encList encNat) := by
    have hpair : ComputableInPolyTime (fun p : ℕ × ℕ => [p.1, p.2])
        (encPair encNat encNat) (encList encNat) :=
      (cons encNat).comp ((fst encNat encNat).prod
        ((cons encNat).comp ((snd encNat encNat).prod (const []))))
    have hinner := flatMapWith hpair (unary_to_binary.comp (snd encSPT encUnary))
      computableInPolyTime_spt2AdjRaw
    have h1 : ComputableInPolyTime
        (fun s : SPTInstance =>
          (List.range s.alphaSize).flatMap fun u =>
            (spt2AdjRaw s u).flatMap fun v => [u, v]) encSPT (encList encNat) :=
      (flatMapWith hinner (id' (encIn := encSPT))
        (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => rfl
    refine h1.of_enc_eq fun s => congrArg (encList encNat) ?_
    symm
    unfold spt2FlatEdges
    have hr : List.range s.alphaSize = (List.finRange s.alphaSize).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hr, List.flatMap_map]
    congr 1; funext u
    rw [spt2AdjRaw_eq_map s u, List.flatMap_map]
  unfold encodeSPT2WordRAM
  exact (cons encNat).comp ((unary_to_binary.comp hn).prod
    ((cons encNat).comp (hm.prod
      ((cons encNat).comp (hbad.prod
        ((listAppend encNat).comp
          (((listAppend encNat).comp (hflat.prod hoffs)).prod harcs)))))))

/-- **Proposition 6.1 / Table 1 (`main.tex:425, 539`)**: `SPTPerfectPangram 2 ∈ P encSPT`. -/
theorem spt2PerfectPangram_mem_P :
    SPTPerfectPangram 2 ∈ P encSPT := by
  classical
  obtain ⟨c, k, _, r, p, hp, _⟩ := spt2PerfectPangram_uniformLinearTime
  have hsize : PolyBounded (fun s : SPTInstance => (encSPT s).length) spt2Size := by
    have hcomp : ComputableInPolyTime spt2Size encSPT encUnary :=
      unary_add' computableInPolyTime_spt_alphaSize
        ((length (enc := encList encNat) (encL := encList (encList encNat))).comp
          computableInPolyTime_spt_forbidden)
    exact hcomp.polyBounded
  have hcomp_ind : ComputableInPolyTime
      (fun s : SPTInstance => if s ∈ SPTPerfectPangram 2 then 1 else 0) encSPT encNat :=
    hp.computesInTime.turingComputableInPolyTime checkedOp_polyTime (T := fun n => c * (n + 1))
      (Cslib.polynomiallyBounded_iff_le.2 ⟨c, 1, fun n => by simp⟩)
      hsize computableInPolyTime_encodeSPT2WordRAM
  refine ⟨fun s => decide ((if s ∈ SPTPerfectPangram 2 then (1 : ℕ) else 0) = 1),
    decide_eq' hcomp_ind (const 1), fun s => by dsimp only; split_ifs <;> simp [*]⟩

/-- **Proposition 6.1 / Table 1 (`main.tex:425, 539`)**: `SPTPangram 2 ∈ P encSPT`. -/
theorem spt2Pangram_mem_P :
    SPTPangram 2 ∈ P encSPT := by
  rw [sptPangram_eq_sptPerfectPangram 2]
  exact spt2PerfectPangram_mem_P

end Papers.arxiv_1512_08168
