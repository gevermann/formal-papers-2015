module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_1512_08168.Defs
public import Papers.arxiv_1512_08168.CFGBinarize

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Generalized CYK CFG Membership and Theorem 3.5 (`CFG` Perfect Pangram ∈ NP)

Formalization of combined-complexity polynomial-time CFG membership (`cfgMemBool`) and
**Theorem 3.5** (`thm:cfg-e-np`, `main.tex:200-208`): `CFGPerfectPangram ∈ NP encCFG`.

## Main definitions

* `nullableTable`, `unitReachTable`, `cykTable`, `cfgMemBool`: polynomial-time CFG membership
  algorithm on binarized grammars.
* `isPerfectPangramRaw`: polynomial-time perfect-pangram predicate on raw symbol lists.

## Main results

* `cfgMemBool_eq_true_iff`, `computableInPolyTime_cfgMemBool`: correctness and combined
  polynomial-time computability of `cfgMemBool`.
* `cfgPerfectPangram_mem_NP`: `CFGPerfectPangram ∈ NP encCFG` (Theorem 3.5).
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Nullability, Effective Unit Closure, and Generalized CYK Table -/

/-- One monotone relaxation step for nullability in `B`. -/
def nullStep (B : BinCFG) (cur : List Bool) : List Bool :=
  (List.range B.numNT).map fun A =>
    cur.getD A false ||
    B.eps.any (· == A) ||
    B.unit.any (fun p => p.1 == A && cur.getD p.2 false) ||
    B.bin.any (fun t => t.1 == A && cur.getD t.2.1 false && cur.getD t.2.2 false)

/-- Bitvector of nullable nonterminals of `B` (length `B.numNT`). -/
def nullableTable (B : BinCFG) : List Bool :=
  (nullStep B)^[B.numNT] (List.replicate B.numNT false)

private theorem length_nullStep (B : BinCFG) (cur : List Bool) :
    (nullStep B cur).length = B.numNT := by
  simp [nullStep]

private theorem length_nullableTable (B : BinCFG) :
    (nullableTable B).length = B.numNT := by
  have h : ∀ k, ((nullStep B)^[k] (List.replicate B.numNT false)).length = B.numNT := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', length_nullStep]
  exact h B.numNT

private theorem nullStep_getD_eq_true {B : BinCFG} {cur : List Bool} {A : ℕ} (hA : A < B.numNT) :
    (nullStep B cur).getD A false = true ↔
      cur.getD A false = true ∨ A ∈ B.eps ∨
        (∃ C, (A, C) ∈ B.unit ∧ cur.getD C false = true) ∨
        (∃ C D, (A, C, D) ∈ B.bin ∧ cur.getD C false = true ∧ cur.getD D false = true) := by
  rw [List.getD_eq_getElem _ false (by rw [length_nullStep]; exact hA)]
  simp only [nullStep, List.getElem_map, List.getElem_range, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro (((h | ⟨x, hx, rfl⟩) | ⟨x, y, hxy, rfl, hy⟩) | ⟨x, y, z, hxyz, ⟨rfl, hy⟩, hz⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hxy, hy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y, z, hxyz, hy, hz⟩))
  · rintro (h | h | ⟨C, hAC, hC⟩ | ⟨C, D, hACD, hC, hD⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨A, h, rfl⟩))
    · exact Or.inl (Or.inr ⟨A, C, hAC, rfl, hC⟩)
    · exact Or.inr ⟨A, C, D, hACD, ⟨rfl, hC⟩, hD⟩

private theorem nullStep_mono {B : BinCFG} {cur : List Bool} {A : ℕ} (hA : A < B.numNT)
    (h : cur.getD A false = true) : (nullStep B cur).getD A false = true :=
  (nullStep_getD_eq_true hA).mpr (Or.inl h)

/-- Monotone iteration on `Fin N → Bool` stabilizes within `N` steps. -/
private theorem iterate_bool_stabilizes {N : ℕ} (step : List Bool → List Bool)
    (hlen : ∀ cur, (step cur).length = N)
    (hmono : ∀ cur, ∀ i < N, cur.getD i false = true → (step cur).getD i false = true)
    (init : List Bool) (hinit : init.length = N) :
    step (step^[N] init) = step^[N] init := by
  let S : ℕ → Finset (Fin N) := fun k =>
    Finset.univ.filter fun i : Fin N => (step^[k] init).getD i.val false = true
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := by
    intro k i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [Function.iterate_succ_apply']
    exact hmono _ i.val i.isLt hi
  have hS_eq_implies : ∀ k, S k = S (k + 1) → step (step^[k] init) = step^[k] init := by
    intro k hEq
    have hl1 : (step (step^[k] init)).length = N := hlen _
    have hl2 : (step^[k] init).length = N := by
      cases k with
      | zero => exact hinit
      | succ k' => rw [Function.iterate_succ_apply']; exact hlen _
    apply List.ext_getElem (by omega)
    intro i hi _
    have hiN : i < N := by omega
    have hmem : (⟨i, hiN⟩ : Fin N) ∈ S (k + 1) ↔ (⟨i, hiN⟩ : Fin N) ∈ S k := by rw [hEq]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.iterate_succ_apply'] at hmem
    rw [List.getD_eq_getElem _ false (by omega), List.getD_eq_getElem _ false (by omega)] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  -- If `S k ≠ S (k + 1)` for all `k < N`, then `(S k).card ≥ k`, contradicting `S N ⊆ univ` or
  -- wait: `S 0` could have card 0, then `S N` has card `N`, so `S N = univ = S (N + 1)`!
  by_cases hst : ∃ k ≤ N, S k = S (k + 1)
  · obtain ⟨k, hk, hEq⟩ := hst
    have hfix : ∀ m, step^[m] (step^[k] init) = step^[k] init := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hS_eq_implies k hEq]
    have hN : step^[N] init = step^[k] init := by
      have : N = (N - k) + k := by omega
      rw [this, Function.iterate_add_apply, hfix]
    rw [hN, hS_eq_implies k hEq]
  · push Not at hst
    have hcard : ∀ k ≤ N, k ≤ (S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : S k ⊂ S (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono k, hst k (by omega)⟩
        have := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have hle : (S N).card ≤ N := by
      simpa using Finset.card_le_univ (S N)
    have hEqN : (S N).card = N := le_antisymm hle (hcard N le_rfl)
    have hEqN1 : S N = S (N + 1) := by
      apply Finset.eq_of_subset_of_card_le (hS_mono N)
      have hle1 : (S (N + 1)).card ≤ N := by simpa using Finset.card_le_univ (S (N + 1))
      omega
    exact absurd hEqN1 (hst N le_rfl)

/-- Correctness of `nullableTable`: `nullableTable B` marks exactly the nullable nonterminals
of `B` (under well-scopedness of `B`). -/
theorem nullableTable_getD_eq_true_iff {B : BinCFG}
    (heps : ∀ A ∈ B.eps, A < B.numNT)
    (hunit : ∀ p ∈ B.unit, p.1 < B.numNT ∧ p.2 < B.numNT)
    (hbin : ∀ p ∈ B.bin, p.1 < B.numNT ∧ p.2.1 < B.numNT ∧ p.2.2 < B.numNT)
    {A : ℕ} (hA : A < B.numNT) :
    (nullableTable B).getD A false = true ↔ B.DerivesWord A [] := by
  constructor
  · have hsound : ∀ k X, X < B.numNT →
        ((nullStep B)^[k] (List.replicate B.numNT false)).getD X false = true →
        B.DerivesWord X [] := by
      intro k
      induction k with
      | zero =>
        intro X hX h
        rw [Function.iterate_zero_apply, List.getD_eq_getElem _ false (by simp [hX])] at h
        simp at h
      | succ k ih =>
        intro X hX h
        rw [Function.iterate_succ_apply', nullStep_getD_eq_true hX] at h
        rcases h with h | h | ⟨C, hAC, hC⟩ | ⟨C, D, hACD, hC, hD⟩
        · exact ih X hX h
        · exact .eps h
        · exact .unit hAC (ih C (hunit _ hAC).2 hC)
        · simpa using BinCFG.DerivesWord.bin hACD
            (ih C (hbin _ hACD).2.1 hC) (ih D (hbin _ hACD).2.2 hD)
    exact hsound B.numNT A hA
  · have hfix : nullStep B (nullableTable B) = nullableTable B :=
      iterate_bool_stabilizes (nullStep B) (length_nullStep B)
        (fun _ _ h => nullStep_mono h) (List.replicate B.numNT false) (List.length_replicate)
    have hcomp : ∀ X w, B.DerivesWord X w → w = [] → (nullableTable B).getD X false = true := by
      intro X w hd
      induction hd with
      | eps h =>
        intro _
        rw [← hfix, nullStep_getD_eq_true (heps _ h)]
        exact Or.inr (Or.inl h)
      | term _ => intro h; cases h
      | unit hAC _ ih =>
        intro hw
        rw [← hfix, nullStep_getD_eq_true (hunit _ hAC).1]
        exact Or.inr (Or.inr (Or.inl ⟨_, hAC, ih hw⟩))
      | bin hACD _ _ ih1 ih2 =>
        intro hw
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hw
        rw [← hfix, nullStep_getD_eq_true (hbin _ hACD).1]
        exact Or.inr (Or.inr (Or.inr ⟨_, _, hACD, ih1 rfl, ih2 rfl⟩))
    intro hd
    exact hcomp A [] hd rfl

/-- One relaxation step for effective unit reachability (`N × N` flat Boolean matrix). -/
def unitReachStep (B : BinCFG) (nullTab : List Bool) (cur : List Bool) : List Bool :=
  let N := B.numNT
  (List.range (N * N)).map fun idx =>
    let A := idx / N
    let C := idx % N
    cur.getD idx false ||
    (A == C) ||
    B.unit.any (fun p => p.1 == A && cur.getD (p.2 * N + C) false) ||
    B.bin.any (fun t =>
      t.1 == A &&
        ((nullTab.getD t.2.2 false && cur.getD (t.2.1 * N + C) false) ||
         (nullTab.getD t.2.1 false && cur.getD (t.2.2 * N + C) false)))

/-- Flat `N × N` Boolean matrix of effective unit reachability `B.UnitStar A C`. -/
def unitReachTable (B : BinCFG) (nullTab : List Bool) : List Bool :=
  (unitReachStep B nullTab)^[B.numNT * B.numNT] (List.replicate (B.numNT * B.numNT) false)

private theorem length_unitReachStep (B : BinCFG) (nullTab cur : List Bool) :
    (unitReachStep B nullTab cur).length = B.numNT * B.numNT := by
  simp [unitReachStep]

private theorem unitReachStep_getD_eq_true {B : BinCFG} {nullTab cur : List Bool}
    {A C : ℕ} (hA : A < B.numNT) (hC : C < B.numNT) :
    (unitReachStep B nullTab cur).getD (A * B.numNT + C) false = true ↔
      cur.getD (A * B.numNT + C) false = true ∨ A = C ∨
        (∃ X, (A, X) ∈ B.unit ∧ cur.getD (X * B.numNT + C) false = true) ∨
        (∃ X Y, (A, X, Y) ∈ B.bin ∧
          ((nullTab.getD Y false = true ∧ cur.getD (X * B.numNT + C) false = true) ∨
           (nullTab.getD X false = true ∧ cur.getD (Y * B.numNT + C) false = true))) := by
  have hN : 0 < B.numNT := by omega
  have hidx : A * B.numNT + C < B.numNT * B.numNT := by
    have h1 : (A + 1) * B.numNT ≤ B.numNT * B.numNT := Nat.mul_le_mul_right _ hA
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hdiv : (A * B.numNT + C) / B.numNT = A := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hC, Nat.add_zero]
  have hmod : (A * B.numNT + C) % B.numNT = C := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hC]
  rw [List.getD_eq_getElem _ false (by rw [length_unitReachStep]; exact hidx)]
  simp only [unitReachStep, List.getElem_map, List.getElem_range, hdiv, hmod, Bool.or_eq_true,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro (((h | h) | ⟨x, y, hxy, rfl, hy⟩) | ⟨x, y, z, hxyz, rfl, h1 | h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hxy, hy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y, z, hxyz, Or.inl h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y, z, hxyz, Or.inr h2⟩))
  · rintro (h | h | ⟨X, hAX, hX⟩ | ⟨X, Y, hAXY, h1 | h2⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨A, X, hAX, rfl, hX⟩)
    · exact Or.inr ⟨A, X, Y, hAXY, rfl, Or.inl h1⟩
    · exact Or.inr ⟨A, X, Y, hAXY, rfl, Or.inr h2⟩

/-- Correctness of `unitReachTable`. -/
theorem unitReachTable_getD_eq_true_iff {B : BinCFG}
    (heps : ∀ A ∈ B.eps, A < B.numNT)
    (hunit : ∀ p ∈ B.unit, p.1 < B.numNT ∧ p.2 < B.numNT)
    (hbin : ∀ p ∈ B.bin, p.1 < B.numNT ∧ p.2.1 < B.numNT ∧ p.2.2 < B.numNT)
    {A C : ℕ} (hA : A < B.numNT) (hC : C < B.numNT) :
    (unitReachTable B (nullableTable B)).getD (A * B.numNT + C) false = true ↔
      B.UnitStar A C := by
  have hnull := fun {X} (hX : X < B.numNT) =>
    nullableTable_getD_eq_true_iff heps hunit hbin hX
  constructor
  · have hsound : ∀ k X Y, X < B.numNT → Y < B.numNT →
        ((unitReachStep B (nullableTable B))^[k]
          (List.replicate (B.numNT * B.numNT) false)).getD (X * B.numNT + Y) false = true →
        B.UnitStar X Y := by
      intro k
      induction k with
      | zero =>
        intro X Y hX hY h
        have hidx : X * B.numNT + Y < B.numNT * B.numNT := by
          have h1 : (X + 1) * B.numNT ≤ B.numNT * B.numNT := Nat.mul_le_mul_right _ hX
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [Function.iterate_zero_apply, List.getD_eq_getElem _ false (by simp [hidx])] at h
        simp at h
      | succ k ih =>
        intro X Y hX hY h
        rw [Function.iterate_succ_apply', unitReachStep_getD_eq_true hX hY] at h
        rcases h with h | rfl | ⟨Z, hXZ, hZ⟩ | ⟨Z, W, hXZW, ⟨hW, hZ⟩ | ⟨hZ, hW⟩⟩
        · exact ih X Y hX hY h
        · exact .refl
        · exact .head ((B.unitStep_iff X Z).mpr (Or.inl hXZ)) (ih Z Y (hunit _ hXZ).2 hY hZ)
        · exact .head
            ((B.unitStep_iff X Z).mpr
              (Or.inr (Or.inl ⟨W, hXZW, (hnull (hbin _ hXZW).2.2).mp hW⟩)))
            (ih Z Y (hbin _ hXZW).2.1 hY hZ)
        · exact .head
            ((B.unitStep_iff X W).mpr
              (Or.inr (Or.inr ⟨Z, hXZW, (hnull (hbin _ hXZW).2.1).mp hZ⟩)))
            (ih W Y (hbin _ hXZW).2.2 hY hW)
    exact hsound (B.numNT * B.numNT) A C hA hC
  · have hfix : unitReachStep B (nullableTable B) (unitReachTable B (nullableTable B)) =
        unitReachTable B (nullableTable B) := by
      refine iterate_bool_stabilizes (unitReachStep B (nullableTable B))
        (length_unitReachStep B (nullableTable B)) (fun cur idx hidx hcur => ?_)
        (List.replicate (B.numNT * B.numNT) false) (List.length_replicate)
      have hN : 0 < B.numNT := by
        rcases Nat.eq_zero_or_pos B.numNT with h0 | hp
        · simp [h0] at hidx
        · exact hp
      have hA' : idx / B.numNT < B.numNT := Nat.div_lt_of_lt_mul hidx
      have hC' : idx % B.numNT < B.numNT := Nat.mod_lt _ hN
      have hidx_eq : idx / B.numNT * B.numNT + idx % B.numNT = idx := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      rw [← hidx_eq] at hcur ⊢
      exact (unitReachStep_getD_eq_true hA' hC').mpr (Or.inl hcur)
    intro hstar
    induction hstar using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [← hfix, unitReachStep_getD_eq_true hC hC]
      exact Or.inr (Or.inl rfl)
    | @head X Y hstep _ ih =>
      rw [B.unitStep_iff] at hstep
      have hX : X < B.numNT := by
        rcases hstep with hu | ⟨D, hb, _⟩ | ⟨D, hb, _⟩
        · exact (hunit _ hu).1
        · exact (hbin _ hb).1
        · exact (hbin _ hb).1
      have hY : Y < B.numNT := by
        rcases hstep with hu | ⟨D, hb, _⟩ | ⟨D, hb, _⟩
        · exact (hunit _ hu).2
        · exact (hbin _ hb).2.1
        · exact (hbin _ hb).2.2
      rw [← hfix, unitReachStep_getD_eq_true hX hC]
      rcases hstep with hu | ⟨D, hb, hD⟩ | ⟨D, hb, hD⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Y, hu, ih hY⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Y, D, hb,
          Or.inl ⟨(hnull (hbin _ hb).2.2).mpr hD, ih hY⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨D, Y, hb,
          Or.inr ⟨(hnull (hbin _ hb).2.1).mpr hD, ih hY⟩⟩))

/-- One level of the generalized CYK DP table: given previous levels `dp` (flat bitvector of
length `lIdx * L * N`) for substring lengths `1 .. lIdx`, append level `lIdx` (substring length
`lIdx + 1`) of length `L * N`. -/
def cykLevelStep (B : BinCFG) (unitTab : List Bool) (w : List ℕ)
    (dp : List Bool) (lIdx : ℕ) : List Bool :=
  let L := w.length
  let N := B.numNT
  let levelBits := (List.range (L * N)).map fun pos =>
    let i := pos / N
    let A := pos % N
    if lIdx == 0 then
      decide (i < L) &&
        B.term.any fun p => unitTab.getD (A * N + p.1) false && (p.2 == w.getD i 0)
    else
      decide (i + lIdx < L) &&
        B.bin.any fun t =>
          unitTab.getD (A * N + t.1) false &&
            (List.range lIdx).any fun k =>
              dp.getD ((k * L + i) * N + t.2.1) false &&
              dp.getD (((lIdx - 1 - k) * L + (i + k + 1)) * N + t.2.2) false
  dp ++ levelBits

/-- Complete generalized CYK DP table (flat bitvector of length `w.length * w.length * B.numNT`). -/
def cykTable (B : BinCFG) (unitTab : List Bool) (w : List ℕ) : List Bool :=
  (List.range w.length).foldl (cykLevelStep B unitTab w) []

/-- Combined-complexity polynomial-time CFG membership decider. -/
def cfgMemBool (g : CFGInstance) (w : List ℕ) : Bool :=
  let B := binarize g
  let nullTab := nullableTable B
  if w.isEmpty then
    nullTab.getD B.initial false
  else
    let unitTab := unitReachTable B nullTab
    let dp := cykTable B unitTab w
    dp.getD (((w.length - 1) * w.length) * B.numNT + B.initial) false

private theorem length_cykLevelStep (B : BinCFG) (unitTab : List Bool) (w : List ℕ)
    (dp : List Bool) (lIdx : ℕ) :
    (cykLevelStep B unitTab w dp lIdx).length = dp.length + w.length * B.numNT := by
  simp [cykLevelStep]

private theorem cykTable_prefix_spec (B : BinCFG)
    (heps : ∀ A ∈ B.eps, A < B.numNT)
    (hterm : ∀ p ∈ B.term, p.1 < B.numNT)
    (hunit : ∀ p ∈ B.unit, p.1 < B.numNT ∧ p.2 < B.numNT)
    (hbin : ∀ p ∈ B.bin, p.1 < B.numNT ∧ p.2.1 < B.numNT ∧ p.2.2 < B.numNT)
    (w : List ℕ) :
    ∀ m, m ≤ w.length →
      let dp := (List.range m).foldl (cykLevelStep B (unitReachTable B (nullableTable B)) w) []
      dp.length = m * (w.length * B.numNT) ∧
      ∀ lIdx i A, lIdx < m → i + (lIdx + 1) ≤ w.length → A < B.numNT →
        (dp.getD ((lIdx * w.length + i) * B.numNT + A) false = true ↔
          B.DerivesWord A ((w.drop i).take (lIdx + 1))) := by
  set unitTab := unitReachTable B (nullableTable B)
  have hunitTab := fun {X Y} (hX : X < B.numNT) (hY : Y < B.numNT) =>
    unitReachTable_getD_eq_true_iff heps hunit hbin hX hY
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨by simp, fun lIdx _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨hlen_prev, hspec_prev⟩ := ih (by omega)
    set dpPrev := (List.range m).foldl (cykLevelStep B unitTab w) []
    have hfold : (List.range (m + 1)).foldl (cykLevelStep B unitTab w) [] =
        cykLevelStep B unitTab w dpPrev m := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hfold]
    refine ⟨?_, ?_⟩
    · rw [length_cykLevelStep, hlen_prev, Nat.add_mul, Nat.one_mul]
    · intro lIdx i A hlIdx hi hA
      have hN : 0 < B.numNT := by omega
      have hi_lt : i < w.length := by omega
      by_cases hlt : lIdx < m
      · have hpos_lt : (lIdx * w.length + i) * B.numNT + A < dpPrev.length := by
          rw [hlen_prev]
          have h1 : lIdx * w.length + i < m * w.length := by
            have h2 : (lIdx + 1) * w.length ≤ m * w.length := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have h3 : (lIdx * w.length + i + 1) * B.numNT ≤ m * w.length * B.numNT :=
            Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h3
          omega
        simp only [cykLevelStep]
        rw [List.getD_eq_getElem _ false (by simp; omega),
          List.getElem_append_left hpos_lt,
          ← List.getD_eq_getElem _ false hpos_lt]
        exact hspec_prev lIdx i A hlt hi hA
      · have heq : lIdx = m := by omega
        subst lIdx
        have hpos_ge : dpPrev.length ≤ (m * w.length + i) * B.numNT + A := by
          rw [hlen_prev, Nat.add_mul, Nat.mul_assoc]; omega
        have hsub : (m * w.length + i) * B.numNT + A - dpPrev.length = i * B.numNT + A := by
          rw [hlen_prev, Nat.add_mul, Nat.mul_assoc]; omega
        have hloc_lt : i * B.numNT + A < w.length * B.numNT := by
          have h1 : (i + 1) * B.numNT ≤ w.length * B.numNT := Nat.mul_le_mul_right _ hi_lt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hdiv : (i * B.numNT + A) / B.numNT = i := by
          rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hA, Nat.add_zero]
        have hmod : (i * B.numNT + A) % B.numNT = A := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hA]
        simp only [cykLevelStep]
        rw [List.getD_eq_getElem _ false (by simp [hlen_prev]; omega),
          List.getElem_append_right hpos_ge]
        simp only [hsub, List.getElem_map, List.getElem_range, hdiv, hmod]
        by_cases hm0 : m = 0
        · subst hm0
          have htake : (w.drop i).take 1 = [w[i]'hi_lt] := by
            rw [List.drop_eq_getElem_cons hi_lt]; rfl
          rw [htake]
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            List.any_eq_true, Prod.exists, beq_iff_eq, hi_lt, true_and,
            List.getD_eq_getElem _ 0 hi_lt]
          constructor
          · rintro ⟨C, a, hCa, hAC, ha⟩
            rw [← ha]
            exact BinCFG.derivesWord_of_unitStar
              ((hunitTab hA (hterm _ hCa)).mp hAC) (.term hCa)
          · intro hd
            rcases BinCFG.derivesWord_ne_nil_decomp hd (List.cons_ne_nil _ _) with
              ⟨C, a, hEq, hst, hCa⟩ | ⟨_, _, _, u, v, _, _, hu, hv, hEq, _, _⟩
            · have ha_eq : a = w[i]'hi_lt := (List.cons.inj hEq).1.symm
              subst ha_eq
              exact ⟨C, w[i]'hi_lt, hCa, (hunitTab hA (hterm _ hCa)).mpr hst, rfl⟩
            · have := congrArg List.length hEq
              simp only [List.length_singleton, List.length_append] at this
              have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
              have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
              omega
        · have hm0_b : (m == 0) = false := beq_false_of_ne hm0
          simp only [hm0_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            List.any_eq_true, List.mem_range, Prod.exists]
          have him : i + m < w.length := by omega
          simp only [him, true_and]
          constructor
          · rintro ⟨C, D, E, hCDE, hAC, k, hk, hD, hE⟩
            have hD' := (hspec_prev k i D hk (by omega) (hbin _ hCDE).2.1).mp hD
            have hE' := (hspec_prev (m - 1 - k) (i + k + 1) E (by omega) (by omega)
              (hbin _ hCDE).2.2).mp hE
            have hsplit : (w.drop i).take (m + 1) =
                (w.drop i).take (k + 1) ++ (w.drop (i + k + 1)).take (m - 1 - k + 1) := by
              have hsum : m + 1 = (k + 1) + (m - 1 - k + 1) := by omega
              rw [hsum, List.take_add, List.drop_drop, Nat.add_assoc]
            rw [hsplit]
            exact BinCFG.derivesWord_of_unitStar
              ((hunitTab hA (hbin _ hCDE).1).mp hAC) (.bin hCDE hD' hE')
          · intro hd
            have hne : (w.drop i).take (m + 1) ≠ [] := by
              intro hnil
              have := congrArg List.length hnil
              simp only [List.length_take, List.length_drop, List.length_nil] at this
              omega
            rcases BinCFG.derivesWord_ne_nil_decomp hd hne with
              ⟨_, _, hEq, _, _⟩ | ⟨C, D, E, u, v, hst, hCDE, hu, hv, hEq, hdD, hdE⟩
            · have := congrArg List.length hEq
              simp only [List.length_take, List.length_drop, List.length_singleton] at this
              omega
            · have hlen_sub : ((w.drop i).take (m + 1)).length = m + 1 := by
                simp only [List.length_take, List.length_drop]; omega
              have hlen_uv : u.length + v.length = m + 1 := by
                rw [← List.length_append, ← hEq, hlen_sub]
              have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
              have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
              set k := u.length - 1
              have hk : k < m := by omega
              have hu_eq : u = (w.drop i).take (k + 1) := by
                have h1 := congrArg (List.take u.length) hEq
                rw [List.take_left, List.take_take, Nat.min_eq_left (by omega)] at h1
                simpa [k, Nat.sub_add_cancel hu_pos] using h1.symm
              have hv_eq : v = (w.drop (i + k + 1)).take (m - 1 - k + 1) := by
                have h1 := congrArg (List.drop u.length) hEq
                rw [List.drop_left, List.drop_take, List.drop_drop] at h1
                have hlen_v : m + 1 - u.length = m - 1 - k + 1 := by omega
                have hidx_v : i + u.length = i + k + 1 := by omega
                rw [hlen_v, hidx_v] at h1
                exact h1.symm
              refine ⟨C, D, E, hCDE, (hunitTab hA (hbin _ hCDE).1).mpr hst, k, hk, ?_, ?_⟩
              · exact (hspec_prev k i D hk (by omega) (hbin _ hCDE).2.1).mpr (hu_eq ▸ hdD)
              · exact (hspec_prev (m - 1 - k) (i + k + 1) E (by omega) (by omega)
                  (hbin _ hCDE).2.2).mpr (hv_eq ▸ hdE)

/-- `cfgMemBool` exactly decides CFG membership for every `g : CFGInstance` and word `w` over
`Fin g.alphaSize`. -/
theorem cfgMemBool_eq_true_iff (g : CFGInstance) (w : List (Fin g.alphaSize)) :
    cfgMemBool g (w.map Fin.val) = true ↔ w ∈ g.language := by
  rw [← binarize_derivesWord_iff]
  obtain ⟨hinit, heps, hterm, hunit, hbin⟩ := binarize_all_nt_lt g
  simp only [cfgMemBool]
  by_cases hw : w = []
  · subst hw
    simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
    exact nullableTable_getD_eq_true_iff heps hunit hbin hinit
  · have hwne : (w.map Fin.val).isEmpty = false := by
      cases w with
      | nil => exact absurd rfl hw
      | cons _ _ => rfl
    simp only [hwne, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (w.map Fin.val).length := by
      rw [List.length_map]; exact List.length_pos_iff.mpr hw
    obtain ⟨_, hspec⟩ := cykTable_prefix_spec (binarize g) heps
      (fun p hp => (hterm p hp).1) hunit hbin (w.map Fin.val) (w.map Fin.val).length le_rfl
    have hfin := hspec ((w.map Fin.val).length - 1) 0 (binarize g).initial
      (by omega) (by omega) hinit
    rw [List.drop_zero, Nat.sub_add_cancel hpos, List.take_length, Nat.add_zero] at hfin
    exact hfin


private theorem computableInPolyTime_nullStep :
    ComputableInPolyTime (fun p : BinCFG × List Bool => nullStep p.1 p.2)
      (encPair encBinCFG encBits) encBits := by
  unfold nullStep
  have hlist : ComputableInPolyTime (fun p : BinCFG × List Bool => List.range p.1.numNT)
      (encPair encBinCFG encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp (computableInPolyTime_binCFG_numNT.comp (fst _ _))
  refine mapToBitsWithInput hlist ?_
  have hcur : ComputableInPolyTime
      (fun q : (BinCFG × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encBinCFG encBits) encUnary) encBool :=
    bitsGetDWithInput (fst _ _).snd' (snd _ _) false
  have heps : ComputableInPolyTime
      (fun q : (BinCFG × List Bool) × ℕ => q.1.1.eps.any (· == q.2))
      (encPair (encPair encBinCFG encBits) encUnary) encBool :=
    anyWith (unary_beq (snd _ _) (fst _ _)) (snd _ _)
      (computableInPolyTime_binCFG_eps.comp (fst _ _).fst')
  have hunit : ComputableInPolyTime
      (fun q : (BinCFG × List Bool) × ℕ =>
        q.1.1.unit.any fun p => p.1 == q.2 && q.1.2.getD p.2 false)
      (encPair (encPair encBinCFG encBits) encUnary) encBool :=
    anyWith (par := fun q : (BinCFG × List Bool) × ℕ => (q.1.2, q.2))
      (bool_and' (unary_beq (snd _ _).fst' (fst _ _).snd')
        (bitsGetDWithInput (fst _ _).fst' (snd _ _).snd' false))
      (pairEnc (fst _ _).snd' (snd _ _))
      (computableInPolyTime_binCFG_unit.comp (fst _ _).fst')
  have hbin : ComputableInPolyTime
      (fun q : (BinCFG × List Bool) × ℕ =>
        q.1.1.bin.any fun t =>
          t.1 == q.2 && q.1.2.getD t.2.1 false && q.1.2.getD t.2.2 false)
      (encPair (encPair encBinCFG encBits) encUnary) encBool :=
    anyWith (par := fun q : (BinCFG × List Bool) × ℕ => (q.1.2, q.2))
      (bool_and'
        (bool_and' (unary_beq (snd _ _).fst' (fst _ _).snd')
          (bitsGetDWithInput (fst _ _).fst' (snd _ _).snd'.fst' false))
        (bitsGetDWithInput (fst _ _).fst' (snd _ _).snd'.snd' false))
      (pairEnc (fst _ _).snd' (snd _ _))
      (computableInPolyTime_binCFG_bin.comp (fst _ _).fst')
  exact bool_or' (bool_or' (bool_or' hcur heps) hunit) hbin

private theorem computableInPolyTime_nullableTable :
    ComputableInPolyTime nullableTable encBinCFG encBits := by
  unfold nullableTable
  refine iterateWith_of_bounded_growth id' computableInPolyTime_binCFG_numNT
    ((bitsReplicate false).comp computableInPolyTime_binCFG_numNT)
    computableInPolyTime_nullStep
    (growth := fun B => B.numNT)
    computableInPolyTime_binCFG_numNT.polyBounded ?_
  intro B state
  simp only [encBits_apply, length_nullStep]
  omega

private theorem computableInPolyTime_unitReachStep :
    ComputableInPolyTime
      (fun p : (BinCFG × List Bool) × List Bool => unitReachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBinCFG encBits) encBits) encBits := by
  unfold unitReachStep
  have hNN : ComputableInPolyTime
      (fun p : (BinCFG × List Bool) × List Bool => p.1.1.numNT * p.1.1.numNT)
      (encPair (encPair encBinCFG encBits) encBits) encUnary :=
    unary_mul' (computableInPolyTime_binCFG_numNT.comp (fst _ _).fst')
      (computableInPolyTime_binCFG_numNT.comp (fst _ _).fst')
  refine mapToBitsWithInput (ComputableInPolyTime.range.comp hNN) ?_
  have hN : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ => q.1.1.1.numNT)
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encUnary :=
    computableInPolyTime_binCFG_numNT.comp (fst _ _).fst'.fst'
  have hA : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ => q.2 / q.1.1.1.numNT)
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encUnary :=
    unary_div' (snd _ _) hN
  have hC : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ => q.2 % q.1.1.1.numNT)
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encUnary :=
    unary_mod' (snd _ _) hN
  have hcur : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encBool :=
    bitsGetDWithInput (fst _ _).snd' (snd _ _) false
  have heq : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ =>
        (q.2 / q.1.1.1.numNT) == (q.2 % q.1.1.1.numNT))
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encBool :=
    unary_beq hA hC
  let encUPar := encPair encUnary (encPair encUnary (encPair encUnary encBits))
  have hunit : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ =>
        q.1.1.1.unit.any fun p =>
          p.1 == (q.2 / q.1.1.1.numNT) &&
            q.1.2.getD (p.2 * q.1.1.1.numNT + (q.2 % q.1.1.1.numNT)) false)
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encBool :=
    anyWith (par := fun q : ((BinCFG × List Bool) × List Bool) × ℕ =>
        (q.1.1.1.numNT, q.2 / q.1.1.1.numNT, q.2 % q.1.1.1.numNT, q.1.2))
      (bool_and' (unary_beq (snd _ _).fst' (fst _ _).snd'.fst')
        (bitsGetDWithInput (fst _ _).snd'.snd'.snd'
          (unary_add' (unary_mul' (snd _ _).snd' (fst _ _).fst') (fst _ _).snd'.snd'.fst') false))
      (pairEnc hN (pairEnc hA (pairEnc hC (fst _ _).snd')))
      (computableInPolyTime_binCFG_unit.comp (fst _ _).fst'.fst')
  let encBPar := encPair encBits encUPar
  have hbin : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool) × List Bool) × ℕ =>
        q.1.1.1.bin.any fun t =>
          t.1 == (q.2 / q.1.1.1.numNT) &&
            ((q.1.1.2.getD t.2.2 false &&
              q.1.2.getD (t.2.1 * q.1.1.1.numNT + (q.2 % q.1.1.1.numNT)) false) ||
             (q.1.1.2.getD t.2.1 false &&
              q.1.2.getD (t.2.2 * q.1.1.1.numNT + (q.2 % q.1.1.1.numNT)) false)))
      (encPair (encPair (encPair encBinCFG encBits) encBits) encUnary) encBool :=
    anyWith (par := fun q : ((BinCFG × List Bool) × List Bool) × ℕ =>
        (q.1.1.2, q.1.1.1.numNT, q.2 / q.1.1.1.numNT, q.2 % q.1.1.1.numNT, q.1.2))
      (bool_and' (unary_beq (snd _ _).fst' (fst _ _).snd'.snd'.fst')
        (bool_or'
          (bool_and' (bitsGetDWithInput (fst _ _).fst' (snd _ _).snd'.snd' false)
            (bitsGetDWithInput (fst _ _).snd'.snd'.snd'.snd'
              (unary_add' (unary_mul' (snd _ _).snd'.fst' (fst _ _).snd'.fst')
                (fst _ _).snd'.snd'.snd'.fst') false))
          (bool_and' (bitsGetDWithInput (fst _ _).fst' (snd _ _).snd'.fst' false)
            (bitsGetDWithInput (fst _ _).snd'.snd'.snd'.snd'
              (unary_add' (unary_mul' (snd _ _).snd'.snd' (fst _ _).snd'.fst')
                (fst _ _).snd'.snd'.snd'.fst') false))))
      (pairEnc (fst _ _).fst'.snd' (pairEnc hN (pairEnc hA (pairEnc hC (fst _ _).snd'))))
      (computableInPolyTime_binCFG_bin.comp (fst _ _).fst'.fst')
  exact bool_or' (bool_or' (bool_or' hcur heq) hunit) hbin

private theorem computableInPolyTime_unitReachTable :
    ComputableInPolyTime (fun p : BinCFG × List Bool => unitReachTable p.1 p.2)
      (encPair encBinCFG encBits) encBits := by
  unfold unitReachTable
  have hNN : ComputableInPolyTime (fun p : BinCFG × List Bool => p.1.numNT * p.1.numNT)
      (encPair encBinCFG encBits) encUnary :=
    unary_mul' (computableInPolyTime_binCFG_numNT.comp (fst _ _))
      (computableInPolyTime_binCFG_numNT.comp (fst _ _))
  refine iterateWith_of_bounded_growth id' hNN
    ((bitsReplicate false).comp hNN)
    computableInPolyTime_unitReachStep
    (growth := fun p => p.1.numNT * p.1.numNT)
    hNN.polyBounded ?_
  intro p state
  simp only [encBits_apply, length_unitReachStep]
  omega

private theorem computableInPolyTime_cykLevelStep :
    ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ =>
        cykLevelStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encBinCFG (encPair encBits (encList encUnary))) encBits) encUnary)
      encBits := by
  unfold cykLevelStep
  let encPar := encPair encBinCFG (encPair encBits (encList encUnary))
  let encIn := encPair (encPair encPar encBits) encUnary
  have hB : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ => q.1.1.1) encIn encBinCFG :=
    (fst _ _).fst'.fst'
  have hN : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ => q.1.1.1.numNT) encIn encUnary :=
    computableInPolyTime_binCFG_numNT.comp hB
  have hW : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ => q.1.1.2.2)
      encIn (encList encUnary) := (fst _ _).fst'.snd'.snd'
  have hL : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ => q.1.1.2.2.length)
      encIn encUnary := (length (enc := encUnary) (encL := encList encUnary)).comp hW
  have hLN : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ => q.1.1.2.2.length * q.1.1.1.numNT)
      encIn encUnary := unary_mul' hL hN
  have hlevel : ComputableInPolyTime
      (fun q : ((BinCFG × List Bool × List ℕ) × List Bool) × ℕ =>
        let L := q.1.1.2.2.length
        let N := q.1.1.1.numNT
        (List.range (L * N)).map fun pos =>
          let i := pos / N
          let A := pos % N
          if q.2 == 0 then
            decide (i < L) &&
              q.1.1.1.term.any fun p =>
                q.1.1.2.1.getD (A * N + p.1) false && (p.2 == q.1.1.2.2.getD i 0)
          else
            decide (i + q.2 < L) &&
              q.1.1.1.bin.any fun t =>
                q.1.1.2.1.getD (A * N + t.1) false &&
                  (List.range q.2).any fun k =>
                    q.1.2.getD ((k * L + i) * N + t.2.1) false &&
                    q.1.2.getD (((q.2 - 1 - k) * L + (i + k + 1)) * N + t.2.2) false)
      encIn encBits := by
    refine mapToBitsWithInput (ComputableInPolyTime.range.comp hLN) ?_
    let encQ := encPair encIn encUnary
    have hqN : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ => r.1.1.1.1.numNT)
        encQ encUnary := hN.comp (fst _ _)
    have hqW : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ => r.1.1.1.2.2)
        encQ (encList encUnary) := hW.comp (fst _ _)
    have hqL : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ => r.1.1.1.2.2.length)
        encQ encUnary := hL.comp (fst _ _)
    have hqI : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ =>
          r.2 / r.1.1.1.1.numNT) encQ encUnary := unary_div' (snd _ _) hqN
    have hqA : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ =>
          r.2 % r.1.1.1.1.numNT) encQ encUnary := unary_mod' (snd _ _) hqN
    have hqlIdx : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ => r.1.2)
        encQ encUnary := (fst _ _).snd'
    have hqUnit : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ => r.1.1.1.2.1)
        encQ encBits := (fst _ _).fst'.fst'.snd'.fst'
    have hqDp : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ => r.1.1.2)
        encQ encBits := (fst _ _).fst'.snd'
    have hcase0 : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ =>
          decide (r.2 / r.1.1.1.1.numNT < r.1.1.1.2.2.length) &&
            r.1.1.1.1.term.any fun p =>
              r.1.1.1.2.1.getD ((r.2 % r.1.1.1.1.numNT) * r.1.1.1.1.numNT + p.1) false &&
                (p.2 == r.1.1.1.2.2.getD (r.2 / r.1.1.1.1.numNT) 0))
        encQ encBool := by
      refine bool_and' (unary_lt' hqI hqL) ?_
      have hch : ComputableInPolyTime
          (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ =>
            r.1.1.1.2.2.getD (r.2 / r.1.1.1.1.numNT) 0) encQ encUnary :=
        listGetDWithInput hqW hqI 0
      refine anyWith
        (par := fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ =>
          (r.1.1.1.2.1, (r.2 % r.1.1.1.1.numNT) * r.1.1.1.1.numNT,
            r.1.1.1.2.2.getD (r.2 / r.1.1.1.1.numNT) 0))
        (bool_and'
          (bitsGetDWithInput (fst _ _).fst'
            (unary_add' (fst _ _).snd'.fst' (snd _ _).fst') false)
          (unary_beq (snd _ _).snd' (fst _ _).snd'.snd'))
        (pairEnc hqUnit (pairEnc (unary_mul' hqA hqN) hch))
        (computableInPolyTime_binCFG_term.comp (hB.comp (fst _ _)))
    have hcase1 : ComputableInPolyTime
        (fun r : (((BinCFG × List Bool × List ℕ) × List Bool) × ℕ) × ℕ =>
          decide (r.2 / r.1.1.1.1.numNT + r.1.2 < r.1.1.1.2.2.length) &&
            r.1.1.1.1.bin.any fun t =>
              r.1.1.1.2.1.getD ((r.2 % r.1.1.1.1.numNT) * r.1.1.1.1.numNT + t.1) false &&
                (List.range r.1.2).any fun k =>
                  r.1.1.2.getD ((k * r.1.1.1.2.2.length + r.2 / r.1.1.1.1.numNT) *
                    r.1.1.1.1.numNT + t.2.1) false &&
                  r.1.1.2.getD (((r.1.2 - 1 - k) * r.1.1.1.2.2.length +
                    (r.2 / r.1.1.1.1.numNT + k + 1)) * r.1.1.1.1.numNT + t.2.2) false)
        encQ encBool := by
      refine bool_and' (unary_lt' (unary_add' hqI hqlIdx) hqL) ?_
      let encTPar := encPair encBits (encPair encUnary
        (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encBits)))))
      let encTP := encPair encTPar (encPair encUnary (encPair encUnary encUnary))
      have h1 : ComputableInPolyTime
          (fun z : (List Bool × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool) × (ℕ × ℕ × ℕ) =>
            z.1.1.getD (z.1.2.1 + z.2.1) false) encTP encBool :=
        bitsGetDWithInput (fst _ _).fst' (unary_add' (fst _ _).snd'.fst' (snd _ _).fst') false
      have h2 : ComputableInPolyTime
          (fun z : (List Bool × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool) × (ℕ × ℕ × ℕ) =>
            (List.range z.1.2.2.1).any fun k =>
              z.1.2.2.2.2.2.2.getD
                ((k * z.1.2.2.2.1 + z.1.2.2.2.2.1) * z.1.2.2.2.2.2.1 + z.2.2.1) false &&
              z.1.2.2.2.2.2.2.getD
                (((z.1.2.2.1 - 1 - k) * z.1.2.2.2.1 + (z.1.2.2.2.2.1 + k + 1)) *
                  z.1.2.2.2.2.2.1 + z.2.2.2) false)
          encTP encBool := by
        let encKPar := encPair encBits (encPair encUnary (encPair encUnary
          (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))
        have hk := snd encKPar encUnary
        have hdp := (fst encKPar encUnary).fst'
        have hlx := (fst encKPar encUnary).snd'.fst'
        have hL' := (fst encKPar encUnary).snd'.snd'.fst'
        have hi' := (fst encKPar encUnary).snd'.snd'.snd'.fst'
        have hN' := (fst encKPar encUnary).snd'.snd'.snd'.snd'.fst'
        have hD' := (fst encKPar encUnary).snd'.snd'.snd'.snd'.snd'.fst'
        have hE' := (fst encKPar encUnary).snd'.snd'.snd'.snd'.snd'.snd'
        have hbody : ComputableInPolyTime
            (fun y : (List Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
              y.1.1.getD ((y.2 * y.1.2.2.1 + y.1.2.2.2.1) *
                y.1.2.2.2.2.1 + y.1.2.2.2.2.2.1) false &&
              y.1.1.getD (((y.1.2.1 - 1 - y.2) * y.1.2.2.1 + (y.1.2.2.2.1 + y.2 + 1)) *
                y.1.2.2.2.2.1 + y.1.2.2.2.2.2.2) false)
            (encPair encKPar encUnary) encBool :=
          bool_and'
            (bitsGetDWithInput hdp
              (unary_add' (unary_mul' (unary_add' (unary_mul' hk hL') hi') hN') hD') false)
            (bitsGetDWithInput hdp
              (unary_add' (unary_mul'
                (unary_add'
                  (unary_mul' (unary_sub' (unary_sub' hlx (const 1)) hk) hL')
                  (unary_add' (unary_add' hi' hk) (const 1))) hN') hE') false)
        exact anyWith hbody
          (pairEnc (fst _ _).snd'.snd'.snd'.snd'.snd'.snd'
            (pairEnc (fst _ _).snd'.snd'.fst'
              (pairEnc (fst _ _).snd'.snd'.snd'.fst'
                (pairEnc (fst _ _).snd'.snd'.snd'.snd'.fst'
                  (pairEnc (fst _ _).snd'.snd'.snd'.snd'.snd'.fst'
                    (pairEnc (snd _ _).snd'.fst' (snd _ _).snd'.snd'))))))
          (ComputableInPolyTime.range.comp (fst _ _).snd'.snd'.fst')
      exact anyWith (bool_and' h1 h2)
        (pairEnc hqUnit (pairEnc (unary_mul' hqA hqN)
          (pairEnc hqlIdx (pairEnc hqL (pairEnc hqI (pairEnc hqN hqDp))))))
        (computableInPolyTime_binCFG_bin.comp (hB.comp (fst _ _)))
    exact ComputableInPolyTime.ite' (unary_beq hqlIdx (const 0)) hcase0 hcase1
  exact bitsAppend (fst _ _).snd' hlevel

private theorem computableInPolyTime_cykTable :
    ComputableInPolyTime (fun p : BinCFG × List Bool × List ℕ => cykTable p.1 p.2.1 p.2.2)
      (encPair encBinCFG (encPair encBits (encList encUnary))) encBits := by
  unfold cykTable
  have hW : ComputableInPolyTime
      (fun p : BinCFG × List Bool × List ℕ => p.2.2)
      (encPair encBinCFG (encPair encBits (encList encUnary))) (encList encUnary) := (snd _ _).snd'
  have hL : ComputableInPolyTime
      (fun p : BinCFG × List Bool × List ℕ => p.2.2.length)
      (encPair encBinCFG (encPair encBits (encList encUnary))) encUnary :=
    (length (enc := encUnary) (encL := encList encUnary)).comp hW
  have hLN : ComputableInPolyTime
      (fun p : BinCFG × List Bool × List ℕ => p.2.2.length * p.1.numNT)
      (encPair encBinCFG (encPair encBits (encList encUnary))) encUnary :=
    unary_mul' hL (computableInPolyTime_binCFG_numNT.comp (fst _ _))
  refine foldlWith_of_bounded_growth id' (ComputableInPolyTime.range.comp hL) (const [])
    computableInPolyTime_cykLevelStep
    (growth := fun p => p.2.2.length * p.1.numNT)
    hLN.polyBounded ?_
  intro p state lIdx _
  simp only [encBits_apply, length_cykLevelStep, le_refl]

/-- `cfgMemBool` is computable in combined polynomial time in `|g| + |w|` (for unary symbols). -/
@[fun_prop]
theorem computableInPolyTime_cfgMemBool :
    ComputableInPolyTime (fun p : CFGInstance × List ℕ => cfgMemBool p.1 p.2)
      (encPair encCFG (encList encUnary)) encBool := by
  unfold cfgMemBool
  have hB : ComputableInPolyTime (fun p : CFGInstance × List ℕ => binarize p.1)
      (encPair encCFG (encList encUnary)) encBinCFG :=
    computableInPolyTime_binarize.comp (fst _ _)
  have hNull : ComputableInPolyTime (fun p : CFGInstance × List ℕ => nullableTable (binarize p.1))
      (encPair encCFG (encList encUnary)) encBits :=
    computableInPolyTime_nullableTable.comp hB
  have hInit : ComputableInPolyTime (fun p : CFGInstance × List ℕ => (binarize p.1).initial)
      (encPair encCFG (encList encUnary)) encUnary :=
    computableInPolyTime_binCFG_initial.comp hB
  have hN : ComputableInPolyTime (fun p : CFGInstance × List ℕ => (binarize p.1).numNT)
      (encPair encCFG (encList encUnary)) encUnary :=
    computableInPolyTime_binCFG_numNT.comp hB
  have hW : ComputableInPolyTime (fun p : CFGInstance × List ℕ => p.2)
      (encPair encCFG (encList encUnary)) (encList encUnary) := snd _ _
  have hL : ComputableInPolyTime (fun p : CFGInstance × List ℕ => p.2.length)
      (encPair encCFG (encList encUnary)) encUnary :=
    (length (enc := encUnary) (encL := encList encUnary)).comp hW
  have hUnit : ComputableInPolyTime
      (fun p : CFGInstance × List ℕ => unitReachTable (binarize p.1) (nullableTable (binarize p.1)))
      (encPair encCFG (encList encUnary)) encBits :=
    computableInPolyTime_unitReachTable.comp (pairEnc hB hNull)
  have hDp : ComputableInPolyTime
      (fun p : CFGInstance × List ℕ =>
        cykTable (binarize p.1) (unitReachTable (binarize p.1) (nullableTable (binarize p.1))) p.2)
      (encPair encCFG (encList encUnary)) encBits :=
    computableInPolyTime_cykTable.comp (pairEnc hB (pairEnc hUnit hW))
  exact ComputableInPolyTime.ite'
    ((listIsEmpty' encUnary).comp hW)
    (bitsGetDWithInput hNull hInit false)
    (bitsGetDWithInput hDp
      (unary_add' (unary_mul' (unary_mul' (unary_sub' hL (const 1)) hL) hN) hInit) false)

/-! ### Theorem 3.5: Perfect Pangram Problem for `CFG` is in `NP` -/

/-- Executable check that a raw list `w : List ℕ` represents a perfect pangram over `Fin a`. -/
def isPerfectPangramRaw (a : ℕ) (w : List ℕ) : Bool :=
  (w.length == a) && (List.range a).all (fun c => w.any (· == c))

/-- `isPerfectPangramRaw a w = true` iff `w` is the `Fin.val`-image of a perfect pangram over
`Fin a`. -/
theorem isPerfectPangramRaw_eq_true_iff {a : ℕ} {w : List ℕ} :
    isPerfectPangramRaw a w = true ↔
      ∃ w' : List (Fin a), w'.map Fin.val = w ∧ w' ∈ perfectPangramLanguage (Fin a) := by
  simp only [isPerfectPangramRaw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    have hsub : Finset.range a ⊆ w.toFinset := by
      intro c hc
      rw [Finset.mem_range] at hc
      obtain ⟨x, hx, rfl⟩ := hall c hc
      exact List.mem_toFinset.mpr hx
    have hcard_le : w.toFinset.card ≤ a := by
      rw [← hlen]
      exact List.toFinset_card_le w
    have hcard_ge : a ≤ w.toFinset.card := by
      simpa using Finset.card_le_card hsub
    have hfin_eq : w.toFinset = Finset.range a := by
      have hcr : (Finset.range a).card = a := Finset.card_range a
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hbound : ∀ x ∈ w, x < a := by
      intro x hx
      have : x ∈ Finset.range a := hfin_eq ▸ List.mem_toFinset.mpr hx
      exact Finset.mem_range.mp this
    have hnd : w.Nodup := by
      have hlen_dedup : w.dedup.length = w.length := by
        rw [← List.card_toFinset, hfin_eq, Finset.card_range, hlen]
      have heq : w.dedup = w := List.Sublist.eq_of_length (List.dedup_sublist w) hlen_dedup
      exact heq ▸ List.nodup_dedup w
    let w' : List (Fin a) := w.pmap (fun x hx => ⟨x, hx⟩) hbound
    have hw'_map : w'.map Fin.val = w := by
      simp only [w', List.map_pmap]
      exact List.pmap_eq_self.mpr fun _ _ => rfl
    refine ⟨w', hw'_map, mem_perfectPangramLanguage_iff.mpr ⟨?_, ?_⟩⟩
    · exact List.Nodup.of_map Fin.val (hw'_map.symm ▸ hnd)
    · intro c
      obtain ⟨x, hx, rfl⟩ := hall c.val c.isLt
      have hmem : c.val ∈ w'.map Fin.val := hw'_map.symm ▸ hx
      obtain ⟨d, hd, hdc⟩ := List.mem_map.mp hmem
      have : d = c := Fin.ext hdc
      exact this ▸ hd
  · rintro ⟨w', rfl, hw'⟩
    have hw'E := mem_perfectPangramLanguage_iff.mp hw'
    refine ⟨by simpa using length_eq_card_of_mem_perfectPangramLanguage hw', fun c hc => ?_⟩
    exact ⟨c, List.mem_map.mpr ⟨⟨c, hc⟩, hw'E.2 ⟨c, hc⟩, rfl⟩, rfl⟩

/-- `isPerfectPangramRaw` is polynomial-time on unary-encoded words. -/
@[fun_prop]
theorem computableInPolyTime_isPerfectPangramRaw :
    ComputableInPolyTime (fun p : ℕ × List ℕ => isPerfectPangramRaw p.1 p.2)
      (encPair encUnary (encList encUnary)) encBool := by
  unfold isPerfectPangramRaw
  have hany : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.any (· == q.2))
      (encPair (encList encUnary) encUnary) encBool :=
    anyWith (unary_beq (snd _ _) (fst _ _)) (snd _ _) (fst _ _)
  exact bool_and'
    (unary_beq ((length (enc := encUnary) (encL := encList encUnary)).comp (snd _ _)) (fst _ _))
    (allWith hany (snd _ _) (ComputableInPolyTime.range.comp (fst _ _)))

/-- **Theorem 3.5 (`thm:cfg-e-np`, `main.tex:200-208`)**: the perfect pangram problem for `CFG`
is in `NP`. -/
theorem cfgPerfectPangram_mem_NP :
    CFGPerfectPangram ∈ NP encCFG := by
  let check : CFGInstance × List ℕ → Bool := fun p =>
    isPerfectPangramRaw p.1.alphaSize p.2 && cfgMemBool p.1 p.2
  have hcheck : ComputableInPolyTime check (encPair encCFG (encList encUnary)) encBool :=
    bool_and'
      (computableInPolyTime_isPerfectPangramRaw.comp
        (pairEnc (computableInPolyTime_cfg_alphaSize.comp (fst _ _)) (snd _ _)))
      computableInPolyTime_cfgMemBool
  let p : Polynomial ℕ := 2 * Polynomial.X ^ 2 + 2 * Polynomial.X
  refine mem_NP_of_check (p := p) (Decoder.list Decoder.unary) hcheck ?_ ?_
  · intro g w h
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨w', rfl, hw'E⟩ := isPerfectPangramRaw_eq_true_iff.mp h.1
    rw [mem_cfgPerfectPangram_iff]
    exact ⟨w', (cfgMemBool_eq_true_iff g w').mp h.2, hw'E⟩
  · intro g hg
    obtain ⟨w', hw'L, hw'E⟩ := mem_cfgPerfectPangram_iff.mp hg
    refine ⟨w'.map Fin.val, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true]
      exact ⟨isPerfectPangramRaw_eq_true_iff.mpr ⟨w', rfl, hw'E⟩,
        (cfgMemBool_eq_true_iff g w').mpr hw'L⟩
    · have hlen_w' : w'.length = g.alphaSize := by
        simpa using length_eq_card_of_mem_perfectPangramLanguage hw'E
      have hbound : ∀ x ∈ w'.map Fin.val, (encUnary x).length ≤ g.alphaSize := by
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        simp only [encUnary_apply, List.length_replicate]
        exact Nat.le_of_lt c.isLt
      have hlist_len : ∀ l : List ℕ, (∀ x ∈ l, (encUnary x).length ≤ g.alphaSize) →
          (encList encUnary l).length ≤ l.length * (2 * g.alphaSize + 1) := by
        intro l
        induction l with
        | nil => intro _; simp [encList_nil]
        | cons x xs ih =>
          intro hb
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          have hx := hb x List.mem_cons_self
          have hxs := ih fun y hy => hb y (List.mem_cons_of_mem _ hy)
          rw [Nat.add_mul, Nat.one_mul]
          omega
      have hle1 := hlist_len (w'.map Fin.val) hbound
      rw [List.length_map, hlen_w'] at hle1
      have ha : g.alphaSize ≤ (encCFG g).length := g.alphaSize_le_encCFG
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      nlinarith


end Papers.arxiv_1512_08168
