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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Context-Free Grammar Binarization

Binarizes an arbitrary `CFGInstance` into a `BinCFG` with rules of forms `A → ε`, `A → a`,
`A → B`, and `A → B C`, preserving derived terminal strings (`binarize_derivesWord_iff`) in
polynomial time (`computableInPolyTime_binarize`), as the first stage of Theorem 3.5
(`main.tex:200-208`).

## Main definitions

* `BinCFG`, `encBinCFG`: binarized context-free grammars and their binary encoding.
* `binarize`: polynomial-time binarization of a `CFGInstance`.

## Main results

* `binarize_all_nt_lt`: all nonterminals occurring in `binarize g` are `< (binarize g).numNT`.
* `binarize_derivesWord_iff`: `(binarize g).DerivesWord (binarize g).initial (w.map Fin.val) ↔
  w ∈ g.language`.
* `computableInPolyTime_binarize`: `ComputableInPolyTime binarize encCFG encBinCFG`.
-/

public section

namespace Papers.arxiv_1512_08168

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binarized Context-Free Grammars -/

/-- A binarized context-free grammar with nonterminals `0 .. numNT - 1`, whose productions are
split into epsilon rules `A → ε`, terminal rules `A → a`, unit rules `A → B`, and binary rules
`A → B C`. -/
@[ext]
structure BinCFG where
  /-- Number of nonterminals (`0 .. numNT - 1`). -/
  numNT : ℕ
  /-- Start nonterminal index (`< numNT`). -/
  initial : ℕ
  /-- Epsilon rules `A → ε`. -/
  eps : List ℕ
  /-- Terminal rules `A → a`. -/
  term : List (ℕ × ℕ)
  /-- Unit rules `A → B`. -/
  unit : List (ℕ × ℕ)
  /-- Binary rules `A → B C`. -/
  bin : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace BinCFG

/-- Direct inductive derivation of a terminal word `w : List ℕ` from nonterminal `A` in a
`BinCFG`. -/
inductive DerivesWord (B : BinCFG) : ℕ → List ℕ → Prop where
  | eps {A : ℕ} : A ∈ B.eps → DerivesWord B A []
  | term {A a : ℕ} : (A, a) ∈ B.term → DerivesWord B A [a]
  | unit {A C : ℕ} {w : List ℕ} : (A, C) ∈ B.unit → DerivesWord B C w → DerivesWord B A w
  | bin {A C D : ℕ} {u v : List ℕ} :
      (A, C, D) ∈ B.bin → DerivesWord B C u → DerivesWord B D v → DerivesWord B A (u ++ v)

/-- One effective unit step `A ⟶₁ C`: either `(A, C) ∈ B.unit`, or `(A, C, D) ∈ B.bin` with
`D ⇒* ε`, or `(A, D, C) ∈ B.bin` with `D ⇒* ε`. -/
def UnitStep (B : BinCFG) (A C : ℕ) : Prop :=
  (A, C) ∈ B.unit ∨
    (∃ D, (A, C, D) ∈ B.bin ∧ B.DerivesWord D []) ∨
    (∃ D, (A, D, C) ∈ B.bin ∧ B.DerivesWord D [])

/-- Characterization of `BinCFG.UnitStep`. -/
theorem unitStep_iff (B : BinCFG) (A C : ℕ) :
    B.UnitStep A C ↔
      (A, C) ∈ B.unit ∨
        (∃ D, (A, C, D) ∈ B.bin ∧ B.DerivesWord D []) ∨
        (∃ D, (A, D, C) ∈ B.bin ∧ B.DerivesWord D []) := by
  rfl

/-- Reflexive-transitive closure of effective unit steps. -/
abbrev UnitStar (B : BinCFG) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen B.UnitStep

/-- Effective unit steps preserve word derivations. -/
theorem derivesWord_of_unitStep {B : BinCFG} {A C : ℕ} {w : List ℕ}
    (hstep : B.UnitStep A C) (hC : B.DerivesWord C w) : B.DerivesWord A w := by
  rcases hstep with hu | ⟨D, hbin, hD⟩ | ⟨D, hbin, hD⟩
  · exact .unit hu hC
  · simpa using DerivesWord.bin hbin hC hD
  · simpa using DerivesWord.bin hbin hD hC

/-- Reflexive-transitive effective unit steps preserve word derivations. -/
theorem derivesWord_of_unitStar {B : BinCFG} {A C : ℕ} {w : List ℕ}
    (hstar : B.UnitStar A C) (hC : B.DerivesWord C w) : B.DerivesWord A w := by
  induction hstar using Relation.ReflTransGen.head_induction_on with
  | refl => exact hC
  | head hstep _ ih => exact derivesWord_of_unitStep hstep ih

/-- Every nonempty derivation in a `BinCFG` decomposes into an effective unit chain followed by
either a single terminal rule or a strictly splitting binary rule. -/
theorem derivesWord_ne_nil_decomp {B : BinCFG} {A : ℕ} {w : List ℕ}
    (hd : B.DerivesWord A w) (hw : w ≠ []) :
    (∃ C a, w = [a] ∧ B.UnitStar A C ∧ (C, a) ∈ B.term) ∨
      (∃ C D E u v, B.UnitStar A C ∧ (C, D, E) ∈ B.bin ∧ u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
        B.DerivesWord D u ∧ B.DerivesWord E v) := by
  induction hd with
  | eps _ => exact absurd rfl hw
  | term ht => exact Or.inl ⟨_, _, rfl, .refl, ht⟩
  | unit hu _ ih =>
    rcases ih hw with ⟨C, a, rfl, hst, ht⟩ | ⟨C, D, E, u, v, hst, hb, hu', hv', rfl, hd1, hd2⟩
    · exact Or.inl ⟨C, a, rfl, .head (Or.inl hu) hst, ht⟩
    · exact Or.inr ⟨C, D, E, u, v, .head (Or.inl hu) hst, hb, hu', hv', rfl, hd1, hd2⟩
  | bin hb h1 h2 ih1 ih2 =>
    rename_i A C D u v
    by_cases hu : u = []
    · subst hu
      simp only [List.nil_append] at hw ⊢
      rcases ih2 hw with ⟨X, a, rfl, hst, ht⟩ | ⟨X, Y, Z, u', v', hst, hb', hu', hv', rfl, hx, hy⟩
      · exact Or.inl ⟨X, a, rfl, .head (Or.inr (Or.inr ⟨C, hb, h1⟩)) hst, ht⟩
      · exact Or.inr ⟨X, Y, Z, u', v', .head (Or.inr (Or.inr ⟨C, hb, h1⟩)) hst,
          hb', hu', hv', rfl, hx, hy⟩
    · by_cases hv : v = []
      · subst hv
        simp only [List.append_nil] at hw ⊢
        rcases ih1 hw with ⟨X, a, rfl, hst, ht⟩ | ⟨X, Y, Z, u', v', hst, hb', hu', hv', rfl, hx, hy⟩
        · exact Or.inl ⟨X, a, rfl, .head (Or.inr (Or.inl ⟨D, hb, h2⟩)) hst, ht⟩
        · exact Or.inr ⟨X, Y, Z, u', v', .head (Or.inr (Or.inl ⟨D, hb, h2⟩)) hst,
            hb', hu', hv', rfl, hx, hy⟩
      · exact Or.inr ⟨A, C, D, u, v, .refl, hb, hu, hv, rfl, h1, h2⟩

end BinCFG

private abbrev binCFGFieldsEnc :
    (ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair (encList encUnary)
        (encPair (encList (encPair encUnary encUnary))
          (encPair (encList (encPair encUnary encUnary))
            (encList (encPair encUnary (encPair encUnary encUnary)))))))

private def binCFGToTuple (B : BinCFG) :
    ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  (B.numNT, B.initial, B.eps, B.term, B.unit, B.bin)

private theorem binCFGToTuple_injective : Function.Injective binCFGToTuple := by
  intro a b h
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp only [binCFGToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Unary-index binary encoding of `BinCFG`. -/
def encBinCFG : BinCFG ↪ List Bool :=
  ⟨fun B => binCFGFieldsEnc (binCFGToTuple B),
    binCFGFieldsEnc.injective.comp binCFGToTuple_injective⟩

@[fun_prop]
theorem computableInPolyTime_binCFG_numNT :
    ComputableInPolyTime BinCFG.numNT encBinCFG encUnary :=
  (ComputableInPolyTime.of_eq (f := binCFGToTuple) (fun _ => rfl)).fst'

@[fun_prop]
theorem computableInPolyTime_binCFG_initial :
    ComputableInPolyTime BinCFG.initial encBinCFG encUnary :=
  (ComputableInPolyTime.of_eq (f := binCFGToTuple) (fun _ => rfl)).snd'.fst'

@[fun_prop]
theorem computableInPolyTime_binCFG_eps :
    ComputableInPolyTime BinCFG.eps encBinCFG (encList encUnary) :=
  (ComputableInPolyTime.of_eq (f := binCFGToTuple) (fun _ => rfl)).snd'.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_binCFG_term :
    ComputableInPolyTime BinCFG.term encBinCFG (encList (encPair encUnary encUnary)) :=
  (ComputableInPolyTime.of_eq (f := binCFGToTuple) (fun _ => rfl)).snd'.snd'.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_binCFG_unit :
    ComputableInPolyTime BinCFG.unit encBinCFG (encList (encPair encUnary encUnary)) :=
  (ComputableInPolyTime.of_eq (f := binCFGToTuple) (fun _ => rfl)).snd'.snd'.snd'.snd'.fst'

@[fun_prop]
theorem computableInPolyTime_binCFG_bin :
    ComputableInPolyTime BinCFG.bin encBinCFG
      (encList (encPair encUnary (encPair encUnary encUnary))) :=
  (ComputableInPolyTime.of_eq (f := binCFGToTuple) (fun _ => rfl)).snd'.snd'.snd'.snd'.snd'

private theorem computableInPolyTime_binCFG_mk {γ : Type} {encIn : γ ↪ List Bool}
    {n init : γ → ℕ} {ep : γ → List ℕ} {tm un : γ → List (ℕ × ℕ)}
    {bn : γ → List (ℕ × ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encUnary)
    (hep : ComputableInPolyTime ep encIn (encList encUnary))
    (htm : ComputableInPolyTime tm encIn (encList (encPair encUnary encUnary)))
    (hun : ComputableInPolyTime un encIn (encList (encPair encUnary encUnary)))
    (hbn : ComputableInPolyTime bn encIn
      (encList (encPair encUnary (encPair encUnary encUnary)))) :
    ComputableInPolyTime (fun x => BinCFG.mk (n x) (init x) (ep x) (tm x) (un x) (bn x))
      encIn encBinCFG := by
  have htup : ComputableInPolyTime (fun x => (n x, init x, ep x, tm x, un x, bn x))
      encIn binCFGFieldsEnc :=
    pairEnc hn (pairEnc hinit (pairEnc hep (pairEnc htm (pairEnc hun hbn))))
  exact (ComputableInPolyTime.of_eq
    (f := fun t : ℕ × ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      BinCFG.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) (fun _ => rfl)).comp htup

/-! ### Polynomial-Time Binarization of `CFGInstance` -/

private def validSymBool (a m : ℕ) : Bool × ℕ → Bool
  | (false, t) => decide (t < a)
  | (true, nt) => decide (nt < m)

private def validRuleBool (a m : ℕ) (r : ℕ × List (Bool × ℕ)) : Bool :=
  decide (r.1 < m) && r.2.all (validSymBool a m)

private def symToNT (a m : ℕ) : Bool × ℕ → ℕ
  | (false, t) => m + min a t
  | (true, nt) => min m nt

private def maxRHSLen (rules : List (ℕ × List (Bool × ℕ))) : ℕ :=
  rules.foldl (fun acc r => max acc r.2.length) 0

private theorem length_le_maxRHSLen_aux (rules : List (ℕ × List (Bool × ℕ))) (init : ℕ) :
    init ≤ rules.foldl (fun acc r => max acc r.2.length) init ∧
      ∀ r ∈ rules, r.2.length ≤ rules.foldl (fun acc r => max acc r.2.length) init := by
  induction rules generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init hd.2.length)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro r (rfl | hr)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 r hr

private theorem length_le_maxRHSLen {rules : List (ℕ × List (Bool × ℕ))}
    {r : ℕ × List (Bool × ℕ)} (hr : r ∈ rules) :
    r.2.length ≤ maxRHSLen rules :=
  (length_le_maxRHSLen_aux rules 0).2 r hr

/-- Binarize an arbitrary `CFGInstance` into a `BinCFG` in polynomial time.
Nonterminals `0 .. m - 1` (`m = g.numNT + 1`) represent the original nonterminals;
`m .. m + a - 1` (`a = g.alphaSize`) are terminal wrappers `T_t → t`;
`m + a + rIdx * stride + j` are fresh suffix nonterminals for rules of length `≥ 3`. -/
def binarize (g : CFGInstance) : BinCFG :=
  let m := g.numNT + 1
  let a := g.alphaSize
  let stride := maxRHSLen g.rules + 1
  let base := m + a
  let indexed := g.rules.zipIdx
  let epsList := indexed.flatMap fun p =>
    if validRuleBool a m p.1 && p.1.2.isEmpty then [min m p.1.1] else []
  let termList := (List.range a).map fun t => (m + t, t)
  let unitList := indexed.flatMap fun p =>
    if validRuleBool a m p.1 && decide (p.1.2.length = 1) then
      [(min m p.1.1, symToNT a m (p.1.2.headD (false, 0)))]
    else []
  let binList := indexed.flatMap fun p =>
    if validRuleBool a m p.1 && decide (2 ≤ p.1.2.length) then
      let lhs := min m p.1.1
      let nts := p.1.2.map (symToNT a m)
      let bStart := base + p.2 * stride
      (List.range (nts.length - 1)).map fun j =>
        let curLHS := if j == 0 then lhs else bStart + (j - 1)
        let leftC := nts.getD j 0
        let rightC := if j + 2 == nts.length then nts.getD (j + 1) 0 else bStart + j
        (curLHS, leftC, rightC)
    else []
  { numNT := base + g.rules.length * stride
    initial := min m (g.initial % m)
    eps := epsList
    term := termList
    unit := unitList
    bin := binList }

private theorem validSymBool_eq_true_iff {a m : ℕ} {s : Bool × ℕ} :
    validSymBool a (m + 1) s = true ↔
      (∃ t : Fin a, s = (false, t.val)) ∨ (∃ nt : Fin (m + 1), s = (true, nt.val)) := by
  rcases s with ⟨b, idx⟩
  cases b <;> simp only [validSymBool, decide_eq_true_eq, Prod.mk.injEq, false_and, exists_false,
    or_false, true_and, false_or, Bool.false_eq_true, Bool.true_eq_false]
  · exact ⟨fun h => ⟨⟨idx, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  · exact ⟨fun h => ⟨⟨idx, h⟩, rfl⟩, fun ⟨nt, hnt⟩ => hnt ▸ nt.isLt⟩

private theorem validRuleBool_iff_decodeRule {a m : ℕ} {r : ℕ × List (Bool × ℕ)} :
    validRuleBool a (m + 1) r = true ↔ (CFGInstance.decodeRule a m r).isSome := by
  have hrhs : ∀ l : List (Bool × ℕ),
      l.all (validSymBool a (m + 1)) = true ↔ (CFGInstance.decodeRHS a m l).isSome := by
    intro l
    induction l with
    | nil => simp [CFGInstance.decodeRHS_nil]
    | cons s rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, CFGInstance.decodeRHS_cons, ih]
      rcases s with ⟨b, idx⟩
      cases b
      · simp only [validSymBool, CFGInstance.decodeSymbol_false, decide_eq_true_eq]
        split_ifs with h
        · cases CFGInstance.decodeRHS a m rest <;> simp [h]
        · simp [h]
      · simp only [validSymBool, CFGInstance.decodeSymbol_true, decide_eq_true_eq]
        split_ifs with h
        · cases CFGInstance.decodeRHS a m rest <;> simp [h]
        · simp [h]
  simp only [validRuleBool, Bool.and_eq_true, decide_eq_true_eq, CFGInstance.decodeRule_eq, hrhs]
  split_ifs with h
  · cases CFGInstance.decodeRHS a m r.2 <;> simp [h]
  · simp [h]

private def symVal (a m : ℕ) : Symbol (Fin a) (Fin (m + 1)) → ℕ
  | .terminal t => (m + 1) + t.val
  | .nonterminal nt => nt.val

private theorem symToNT_encodeSymbol {a m : ℕ} (s : Symbol (Fin a) (Fin (m + 1))) :
    symToNT a (m + 1) (CFGInstance.encodeSymbol s) = symVal a m s := by
  cases s with
  | terminal t =>
    simp only [CFGInstance.encodeSymbol_terminal, symToNT, symVal]
    rw [Nat.min_eq_right (Nat.le_of_lt t.isLt)]
  | nonterminal nt =>
    simp only [CFGInstance.encodeSymbol_nonterminal, symToNT, symVal]
    rw [Nat.min_eq_right (Nat.le_of_lt nt.isLt)]

/-- All nonterminals occurring in `binarize g` are strictly less than `(binarize g).numNT`. -/
theorem binarize_all_nt_lt (g : CFGInstance) :
    (binarize g).initial < (binarize g).numNT ∧
    (∀ A ∈ (binarize g).eps, A < (binarize g).numNT) ∧
    (∀ p ∈ (binarize g).term, p.1 < (binarize g).numNT ∧ p.2 < g.alphaSize) ∧
    (∀ p ∈ (binarize g).unit, p.1 < (binarize g).numNT ∧ p.2 < (binarize g).numNT) ∧
    (∀ p ∈ (binarize g).bin,
      p.1 < (binarize g).numNT ∧ p.2.1 < (binarize g).numNT ∧ p.2.2 < (binarize g).numNT) := by
  have hsym : ∀ s, symToNT g.alphaSize (g.numNT + 1) s ≤ g.numNT + 1 + g.alphaSize := by
    rintro ⟨b, idx⟩
    cases b <;> simp only [symToNT] <;> omega
  have hsym_lt : ∀ s, validSymBool g.alphaSize (g.numNT + 1) s = true →
      symToNT g.alphaSize (g.numNT + 1) s < g.numNT + 1 + g.alphaSize := by
    rintro ⟨b, idx⟩ hs
    cases b <;> simp only [validSymBool, decide_eq_true_eq] at hs <;> simp only [symToNT] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [binarize]
    have hm : g.initial % (g.numNT + 1) < g.numNT + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    omega
  · intro A hA
    simp only [binarize, List.mem_flatMap] at hA
    obtain ⟨p, -, hp⟩ := hA
    split_ifs at hp with h
    · simp only [List.mem_singleton] at hp
      subst hp
      simp only [validRuleBool, Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt : p.1.1 < g.numNT + 1 := h.1.1
      simp only [binarize]
      omega
    · simp at hp
  · intro p hp
    simp only [binarize, List.mem_map, List.mem_range] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    simp only [binarize]
    omega
  · intro p hp
    simp only [binarize, List.mem_flatMap] at hp
    obtain ⟨q, -, hq⟩ := hp
    split_ifs at hq with h
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [validRuleBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have hne : q.1.2 ≠ [] := by
        intro hnil; rw [hnil] at h; simp at h
      have hhd_mem : q.1.2.headD (false, 0) ∈ q.1.2 := by
        cases hq2 : q.1.2 with
        | nil => exact absurd hq2 hne
        | cons x xs => simp
      have hlt2 := hsym_lt _ (h.1.2 _ hhd_mem)
      simp only [binarize]
      omega
    · simp at hq
  · intro p hp
    simp only [binarize, List.mem_flatMap] at hp
    obtain ⟨q, hq_mem, hp_in⟩ := hp
    split_ifs at hp_in with h
    · simp only [List.mem_map, List.mem_range] at hp_in
      obtain ⟨j, hj, rfl⟩ := hp_in
      simp only [validRuleBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have hq_idx : q.2 < g.rules.length := by
        have := List.mem_zipIdx hq_mem
        omega
      have hq_in : q.1 ∈ g.rules := by
        have h := List.mem_zipIdx hq_mem
        rw [h.2.2]
        exact List.getElem_mem _
      have hlen_le : q.1.2.length ≤ maxRHSLen g.rules := length_le_maxRHSLen hq_in
      simp only [List.length_map] at hj
      have hj_stride : j < maxRHSLen g.rules + 1 := by omega
      have hget_lt : ∀ k (hk : k < q.1.2.length),
          (q.1.2.map (symToNT g.alphaSize (g.numNT + 1))).getD k 0 <
            g.numNT + 1 + g.alphaSize := by
        intro k hk
        rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_map]
        exact hsym_lt _ (h.1.2 _ (List.getElem_mem hk))
      have hmul : q.2 * (maxRHSLen g.rules + 1) + j <
          g.rules.length * (maxRHSLen g.rules + 1) := by
        have h1 : (q.2 + 1) * (maxRHSLen g.rules + 1) ≤
            g.rules.length * (maxRHSLen g.rules + 1) :=
          Nat.mul_le_mul_right _ hq_idx
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hmul_prev : q.2 * (maxRHSLen g.rules + 1) + (j - 1) <
          g.rules.length * (maxRHSLen g.rules + 1) := by omega
      have hleft : (q.1.2.map (symToNT g.alphaSize (g.numNT + 1))).getD j 0 <
          g.numNT + 1 + g.alphaSize := hget_lt j (by omega)
      have hright : (q.1.2.map (symToNT g.alphaSize (g.numNT + 1))).getD (j + 1) 0 <
          g.numNT + 1 + g.alphaSize := hget_lt (j + 1) (by omega)
      simp only [binarize, List.length_map]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs <;> omega
      · omega
      · split_ifs <;> omega
    · simp at hp_in

/-- Helper: every valid rule in `g` gives a corresponding `BinCFG.DerivesWord` step in
`binarize g`. -/
private theorem binarize_derivesWord_of_rule (g : CFGInstance)
    {r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))}
    (hr : r ∈ g.toCFG.rules)
    {ws : List (List ℕ)}
    (hlen : ws.length = r.output.length)
    (hws : ∀ (i : ℕ) (hi : i < r.output.length),
      (binarize g).DerivesWord (symVal g.alphaSize g.numNT (r.output[i]'hi))
        (ws[i]'(hlen.symm ▸ hi))) :
    (binarize g).DerivesWord r.input.val ws.flatten := by
  have hr_mem : (r.input.val, r.output.map CFGInstance.encodeSymbol) ∈ g.rules :=
    (g.mem_toCFG_rules_iff).mp hr
  obtain ⟨rIdx, hrIdx_lt, hrIdx_eq⟩ := List.mem_iff_getElem.mp hr_mem
  have hzip_mem : ((r.input.val, r.output.map CFGInstance.encodeSymbol), rIdx) ∈
      g.rules.zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨rIdx, by simp [hrIdx_lt], ?_⟩
    simp [hrIdx_eq]
  have hvalid : validRuleBool g.alphaSize (g.numNT + 1)
      (r.input.val, r.output.map CFGInstance.encodeSymbol) = true := by
    rw [validRuleBool_iff_decodeRule, CFGInstance.decodeRule_eq]
    simp [r.input.isLt, CFGInstance.decodeRHS_map_encodeSymbol]
  have hmin_lhs : min (g.numNT + 1) r.input.val = r.input.val :=
    Nat.min_eq_right (Nat.le_of_lt r.input.isLt)
  match hout : r.output with
  | [] =>
    have hws_nil : ws = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hout])
    subst hws_nil
    apply BinCFG.DerivesWord.eps
    simp only [binarize, List.mem_flatMap]
    refine ⟨((r.input.val, []), rIdx), by simpa [hout] using hzip_mem, ?_⟩
    have hvalid0 : validRuleBool g.alphaSize (g.numNT + 1) (r.input.val, []) = true := by
      simpa [hout] using hvalid
    simp [hvalid0]
  | [s] =>
    rcases ws with _ | ⟨w0, _ | ⟨_, _⟩⟩
    · simp [hout] at hlen
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have hw0 : (binarize g).DerivesWord (symVal g.alphaSize g.numNT s) w0 := by
        simpa [hout] using hws 0 (by simp [hout])
      apply BinCFG.DerivesWord.unit _ hw0
      simp only [binarize, List.mem_flatMap]
      refine ⟨((r.input.val, [CFGInstance.encodeSymbol s]), rIdx), by simpa [hout] using hzip_mem,
        ?_⟩
      have hvalid1 : validRuleBool g.alphaSize (g.numNT + 1)
          (r.input.val, [CFGInstance.encodeSymbol s]) = true := by
        simpa [hout] using hvalid
      simp [hvalid1, symToNT_encodeSymbol]
    · simp [hout] at hlen
  | s₀ :: s₁ :: rest =>
    set nts := (r.output.map CFGInstance.encodeSymbol).map (symToNT g.alphaSize (g.numNT + 1))
    have hnts_len : nts.length = r.output.length := by simp [nts]
    have hnts_get : ∀ k (hk : k < r.output.length),
        nts.getD k 0 = symVal g.alphaSize g.numNT (r.output[k]'hk) := by
      intro k hk
      rw [List.getD_eq_getElem _ 0 (by rw [hnts_len]; exact hk)]
      simp [nts, symToNT_encodeSymbol]
    set stride := maxRHSLen g.rules + 1
    set base := g.numNT + 1 + g.alphaSize
    set bStart := base + rIdx * stride
    have hbin_edge : ∀ j (hj : j < r.output.length - 1),
        (if j == 0 then r.input.val else bStart + (j - 1),
          symVal g.alphaSize g.numNT (r.output[j]'(by omega)),
          if j + 2 == r.output.length then
            symVal g.alphaSize g.numNT (r.output[j + 1]'(by omega))
          else bStart + j) ∈ (binarize g).bin := by
      intro j hj
      simp only [binarize, List.mem_flatMap]
      refine ⟨((r.input.val, r.output.map CFGInstance.encodeSymbol), rIdx), hzip_mem, ?_⟩
      have hlen2 : 2 ≤ (r.output.map CFGInstance.encodeSymbol).length := by simp [hout]
      simp only [hvalid, hlen2, decide_true, Bool.and_self, ↓reduceIte, List.mem_map,
        List.mem_range]
      refine ⟨j, by simpa [nts, hnts_len] using hj, ?_⟩
      have hget1 := hnts_get j (by omega)
      have hget2 := hnts_get (j + 1) (by omega)
      simp only [hmin_lhs, List.length_map, bStart, base, stride]
      change (if j == 0 then r.input.val else bStart + (j - 1), nts.getD j 0,
        if j + 2 == r.output.length then nts.getD (j + 1) 0 else bStart + j) = _
      rw [hget1, hget2]
    -- Show by descending induction on `j` that the suffix starting at `j` is derived.
    have hsuf : ∀ (k : ℕ) (hk : k ≤ r.output.length - 2),
        (binarize g).DerivesWord
          (if (r.output.length - 2) - k == 0 then r.input.val
           else bStart + ((r.output.length - 2) - k - 1))
          (ws.drop ((r.output.length - 2) - k)).flatten := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [Nat.sub_zero]
        set j := r.output.length - 2
        have hj_lt : j < r.output.length - 1 := by simp [j, hout]
        have hj2 : j + 2 = r.output.length := by simp [j, hout]
        have hedge := hbin_edge j hj_lt
        simp only [hj2, beq_self_eq_true, ↓reduceIte] at hedge
        have hdrop : ws.drop j = [ws[j]'(by omega), ws[j + 1]'(by omega)] := by
          apply List.ext_getElem
          · simp only [List.length_drop, List.length_cons, List.length_nil]
            omega
          · intro t ht _
            rcases t with _ | _ | t
            · simp
            · simp
            · simp only [List.length_drop] at ht; omega
        rw [hdrop, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil]
        exact BinCFG.DerivesWord.bin hedge (hws j (by omega)) (hws (j + 1) (by omega))
      | succ k ih =>
        intro hk
        set j := (r.output.length - 2) - (k + 1)
        have hj_lt : j < r.output.length - 1 := by omega
        have hj2 : (j + 2 == r.output.length) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        have hedge := hbin_edge j hj_lt
        simp only [hj2, Bool.false_eq_true, ↓reduceIte] at hedge
        have hih := ih (by omega)
        have hj_succ : (r.output.length - 2) - k = j + 1 := by omega
        simp only [hj_succ] at hih
        have hneq : (j + 1 == 0) = false := by simp
        simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hih
        have hdrop : ws.drop j = ws[j]'(by omega) :: ws.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
        rw [hdrop, List.flatten_cons]
        exact BinCFG.DerivesWord.bin hedge (hws j (by omega)) hih
    have h0 := hsuf (r.output.length - 2) le_rfl
    have hsub : r.output.length - 2 - (r.output.length - 2) = 0 := Nat.sub_self _
    simpa [hsub] using h0

/-- Forward direction of binarization: every derivation in `g.toCFG` lifts to `BinCFG.DerivesWord`
in `binarize g`. -/
private theorem binarize_derivesWord_of_cfg (g : CFGInstance)
    {u : List (Symbol (Fin g.alphaSize) g.toCFG.NT)}
    {w : List (Fin g.alphaSize)}
    (hd : g.toCFG.Derives u (w.map .terminal)) :
    ∃ (ws : List (List ℕ)), ∃ (hlen : ws.length = u.length), ws.flatten = w.map Fin.val ∧
      ∀ i (hi : i < u.length),
        (binarize g).DerivesWord (symVal g.alphaSize g.numNT (u[i]'hi))
          (ws[i]'(hlen.symm ▸ hi)) := by
  induction hd using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨w.map fun t => [t.val], by rw [List.length_map, List.length_map], ?_, ?_⟩
    · induction w with
      | nil => rfl
      | cons a l ih => simp [ih]
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      apply BinCFG.DerivesWord.term
      simp only [binarize, symVal, List.mem_map, List.mem_range]
      exact ⟨(w[i]'hi).val, (w[i]'hi).isLt, rfl⟩
  | head hprod _ ih =>
    obtain ⟨ws, hws_len, hws_flat, hws_der⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    subst hpq
    have hlen_tot : ws.length = p.length + r.output.length + q.length := by
      rw [hws_len, List.length_append, List.length_append]
    let wsP := ws.take p.length
    let wsMid := (ws.drop p.length).take r.output.length
    let wsQ := ws.drop (p.length + r.output.length)
    have hws_split : ws = wsP ++ wsMid ++ wsQ := by
      simp only [wsP, wsMid, wsQ]
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hlenP : wsP.length = p.length := by simp [wsP]; omega
    have hlenMid : wsMid.length = r.output.length := by simp [wsMid]; omega
    have hlenQ : wsQ.length = q.length := by simp [wsQ]; omega
    have hmid_der : (binarize g).DerivesWord r.input.val wsMid.flatten := by
      apply binarize_derivesWord_of_rule g hr hlenMid
      intro i hi
      have hi_mid : i < wsMid.length := hlenMid.symm ▸ hi
      have hget : wsMid[i]'hi_mid = ws[p.length + i]'(by omega) := by
        simp [wsMid]
      rw [hget]
      have hidx_lt : p.length + i < (p ++ r.output ++ q).length := by
        rw [List.length_append, List.length_append]; omega
      have hidx : (p ++ r.output ++ q)[p.length + i]'hidx_lt = r.output[i]'hi := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rfl
      have := hws_der (p.length + i) hidx_lt
      rwa [hidx] at this
    have hlen_out : (wsP ++ [wsMid.flatten] ++ wsQ).length =
        (p ++ [Symbol.nonterminal r.input] ++ q).length := by
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        List.length_singleton, List.length_singleton, hlenP, hlenQ]
    refine ⟨wsP ++ [wsMid.flatten] ++ wsQ, hlen_out, ?_, ?_⟩
    · rw [← hws_flat, hws_split]
      simp [List.flatten_append]
    · intro i hi
      have hi_b : i < p.length + 1 + q.length := by
        rw [List.length_append, List.length_append, List.length_singleton] at hi; exact hi
      by_cases hi1 : i < p.length
      · have hu_i : (p ++ [Symbol.nonterminal r.input] ++ q)[i]'hi = p[i]'hi1 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hi1]
        have hws_i : (wsP ++ [wsMid.flatten] ++ wsQ)[i]'(hlen_out.symm ▸ hi) =
            ws[i]'(by omega) := by
          rw [List.getElem_append_left (by simp [hlenP]; omega),
            List.getElem_append_left (by omega)]
          simp [wsP]
        rw [hu_i, hws_i]
        have hlt' : i < (p ++ r.output ++ q).length := by
          rw [List.length_append, List.length_append]; omega
        have := hws_der i hlt'
        have hu_i' : (p ++ r.output ++ q)[i]'hlt' = p[i]'hi1 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hi1]
        rwa [hu_i'] at this
      · by_cases hi2 : i = p.length
        · subst hi2
          have hu_i : (p ++ [Symbol.nonterminal r.input] ++ q)[p.length]'hi =
              Symbol.nonterminal r.input := by
            rw [List.getElem_append_left (by rw [List.length_append, List.length_singleton]; omega),
              List.getElem_append_right le_rfl]
            simp
          have hws_i : (wsP ++ [wsMid.flatten] ++ wsQ)[p.length]'(hlen_out.symm ▸ hi) =
              wsMid.flatten := by
            rw [List.getElem_append_left (by simp [hlenP]),
              List.getElem_append_right (by omega)]
            simp [hlenP]
          rw [hu_i, hws_i]
          exact hmid_der
        · have hi3 : i - (p.length + 1) < q.length := by omega
          have hu_i : (p ++ [Symbol.nonterminal r.input] ++ q)[i]'hi =
              q[i - (p.length + 1)]'hi3 := by
            have hge : (p ++ [Symbol.nonterminal r.input]).length ≤ i := by
              rw [List.length_append, List.length_singleton]; omega
            rw [List.getElem_append_right hge]
            congr 1; rw [List.length_append, List.length_singleton]
          have hws_i : (wsP ++ [wsMid.flatten] ++ wsQ)[i]'(hlen_out.symm ▸ hi) =
              ws[p.length + r.output.length + (i - (p.length + 1))]'(by omega) := by
            rw [List.getElem_append_right (by simp [hlenP]; omega)]
            simp [wsQ, hlenP, Nat.add_assoc]
          rw [hu_i, hws_i]
          have hlt' : p.length + r.output.length + (i - (p.length + 1)) <
              (p ++ r.output ++ q).length := by
            rw [List.length_append, List.length_append]; omega
          have := hws_der (p.length + r.output.length + (i - (p.length + 1))) hlt'
          have hu_i' : (p ++ r.output ++ q)[p.length + r.output.length + (i - (p.length + 1))]'
              hlt' = q[i - (p.length + 1)]'hi3 := by
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            congr 1; rw [List.length_append]; omega
          rwa [hu_i'] at this

/-- Intended sentential form represented by nonterminal `X` of `binarize g`. -/
private def binSentForm (g : CFGInstance) (X : ℕ) :
    List (Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) :=
  let m := g.numNT + 1
  let a := g.alphaSize
  let stride := maxRHSLen g.rules + 1
  let base := m + a
  if h1 : X < m then [.nonterminal ⟨X, h1⟩]
  else if h2 : X < base then [.terminal ⟨X - m, by omega⟩]
  else
    let off := X - base
    let rIdx := off / stride
    let j := off % stride
    match g.rules[rIdx]? with
    | some r =>
      match CFGInstance.decodeRHS g.alphaSize g.numNT r.2 with
      | some rhs => rhs.drop (j + 1)
      | none => []
    | none => []

private theorem binSentForm_symVal (g : CFGInstance)
    (s : Symbol (Fin g.alphaSize) (Fin (g.numNT + 1))) :
    binSentForm g (symVal g.alphaSize g.numNT s) = [s] := by
  cases s with
  | nonterminal nt =>
    simp [binSentForm, symVal, nt.isLt]
  | terminal t =>
    dsimp only [binSentForm, symVal]
    have h1 : ¬ (g.numNT + 1 + t.val < g.numNT + 1) := by omega
    have h2 : g.numNT + 1 + t.val < g.numNT + 1 + g.alphaSize := by omega
    simp only [h1, h2, ↓reduceDIte, List.cons.injEq, Symbol.terminal.injEq, and_true]
    ext
    simp

/-- Backward direction of binarization: every `BinCFG.DerivesWord` in `binarize g` corresponds
to a genuine derivation in `g.toCFG` from `binSentForm g X`. -/
private theorem cfg_derives_of_binarize_derivesWord (g : CFGInstance) {X : ℕ} {w : List ℕ}
    (hd : (binarize g).DerivesWord X w) :
    ∃ w' : List (Fin g.alphaSize), w'.map Fin.val = w ∧
      g.toCFG.Derives (binSentForm g X) (w'.map .terminal) := by
  induction hd with
  | eps heps =>
    rename_i A
    simp only [binarize, List.mem_flatMap] at heps
    obtain ⟨⟨r, rIdx⟩, hr_zip, hmem⟩ := heps
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
      obtain ⟨hval, hr2⟩ := hcond
      have hr_in : r ∈ g.rules := by
        have h := List.mem_zipIdx hr_zip; rw [h.2.2]; exact List.getElem_mem _
      have hlhs : r.1 < g.numNT + 1 := by
        simp only [validRuleBool, Bool.and_eq_true, decide_eq_true_eq] at hval
        exact hval.1
      have hmin : min (g.numNT + 1) r.1 = r.1 := Nat.min_eq_right (Nat.le_of_lt hlhs)
      refine ⟨[], rfl, ?_⟩
      rw [hmin]
      have hsf : binSentForm g r.1 = [.nonterminal ⟨r.1, hlhs⟩] := by simp [binSentForm, hlhs]
      rw [hsf, List.map_nil]
      have hrule : (⟨⟨r.1, hlhs⟩, []⟩ : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈
          g.toCFG.rules := by
        rw [g.mem_toCFG_rules_iff]
        rcases r with ⟨r1, r2⟩
        simp only at hr2 ⊢
        subst hr2
        exact hr_in
      exact Relation.ReflTransGen.single
        ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩
    · simp at hmem
  | term hterm =>
    rename_i A t
    simp only [binarize, List.mem_map, List.mem_range] at hterm
    obtain ⟨k, hk, heq⟩ := hterm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨[⟨k, hk⟩], rfl, ?_⟩
    have hsf : binSentForm g (g.numNT + 1 + k) = [.terminal ⟨k, hk⟩] :=
      binSentForm_symVal g (.terminal ⟨k, hk⟩)
    rw [hsf]
    exact ContextFreeGrammar.Derives.refl _
  | unit hunit _ ih =>
    rename_i A C w
    obtain ⟨w', hw', hdC⟩ := ih
    simp only [binarize, List.mem_flatMap] at hunit
    obtain ⟨⟨r, rIdx⟩, hr_zip, hmem⟩ := hunit
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hval, hrlen⟩ := hcond
      have hr_in : r ∈ g.rules := by
        have h := List.mem_zipIdx hr_zip; rw [h.2.2]; exact List.getElem_mem _
      obtain ⟨rule, hdec⟩ := Option.isSome_iff_exists.mp (validRuleBool_iff_decodeRule.mp hval)
      rw [CFGInstance.decodeRule_eq] at hdec
      split_ifs at hdec with hlhs
      cases hrhs : CFGInstance.decodeRHS g.alphaSize g.numNT r.2 with
      | none => simp [hrhs] at hdec
      | some syms =>
        simp only [hrhs, Option.some.injEq] at hdec
        subst hdec
        have hr2_eq := CFGInstance.decodeRHS_eq_some_iff.mp hrhs
        rcases syms with _ | ⟨s, _ | ⟨_, _⟩⟩
        · simp [hr2_eq] at hrlen
        · have hrule_mem : (⟨⟨r.1, hlhs⟩, [s]⟩ :
              ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈ g.toCFG.rules := by
            rw [g.mem_toCFG_rules_iff]
            rcases r with ⟨r1, r2⟩
            simp only at hr2_eq ⊢
            rw [← hr2_eq]
            exact hr_in
          have hmin : min (g.numNT + 1) r.1 = r.1 := Nat.min_eq_right (Nat.le_of_lt hlhs)
          have hsym_eq : symToNT g.alphaSize (g.numNT + 1) (r.2.headD (false, 0)) =
              symVal g.alphaSize g.numNT s := by
            simp [hr2_eq, symToNT_encodeSymbol]
          rw [hsym_eq, binSentForm_symVal] at hdC
          refine ⟨w', hw', ?_⟩
          rw [hmin]
          have hsf : binSentForm g r.1 = [.nonterminal ⟨r.1, hlhs⟩] := by simp [binSentForm, hlhs]
          rw [hsf]
          exact Relation.ReflTransGen.head ⟨_, hrule_mem, ContextFreeRule.Rewrites.input_output⟩ hdC
        · simp [hr2_eq] at hrlen
    · simp at hmem
  | bin hbin _ _ ih1 ih2 =>
    rename_i A C D u v
    obtain ⟨u', hu', hdC⟩ := ih1
    obtain ⟨v', hv', hdD⟩ := ih2
    simp only [binarize, List.mem_flatMap] at hbin
    obtain ⟨⟨r, rIdx⟩, hr_zip, hmem⟩ := hbin
    split_ifs at hmem with hcond
    · simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨j, hj, heq⟩ := hmem
      obtain ⟨rfl, hCD⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hCD
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hval, hrlen2⟩ := hcond
      have hzip_info := List.mem_zipIdx hr_zip
      have hrIdx_lt : rIdx < g.rules.length := by omega
      have hr_at : g.rules[rIdx]? = some r := by
        rw [List.getElem?_eq_getElem hrIdx_lt]
        exact congrArg some (by simpa using hzip_info.2.2.symm)
      have hr_in : r ∈ g.rules := by
        rw [hzip_info.2.2]; exact List.getElem_mem _
      obtain ⟨rule, hdec⟩ := Option.isSome_iff_exists.mp (validRuleBool_iff_decodeRule.mp hval)
      rw [CFGInstance.decodeRule_eq] at hdec
      split_ifs at hdec with hlhs
      cases hrhs : CFGInstance.decodeRHS g.alphaSize g.numNT r.2 with
      | none => simp [hrhs] at hdec
      | some syms =>
        simp only [hrhs, Option.some.injEq] at hdec
        subst hdec
        have hr2_eq := CFGInstance.decodeRHS_eq_some_iff.mp hrhs
        have hsyms_len : syms.length = r.2.length := by rw [hr2_eq, List.length_map]
        simp only [List.length_map] at hj
        set stride := maxRHSLen g.rules + 1
        set base := g.numNT + 1 + g.alphaSize
        have hlen_le : r.2.length ≤ maxRHSLen g.rules := length_le_maxRHSLen hr_in
        have hsf_chain : ∀ k (hk : k < r.2.length),
            binSentForm g (base + rIdx * stride + k) = syms.drop (k + 1) := by
          intro k hk
          have hk_lt : k < stride := by omega
          have hge1 : ¬ (base + rIdx * stride + k < g.numNT + 1) := by omega
          have hge2 : ¬ (base + rIdx * stride + k < g.numNT + 1 + g.alphaSize) := by omega
          dsimp only [binSentForm]
          simp only [hge1, hge2, ↓reduceDIte]
          have hoff : base + rIdx * stride + k - (g.numNT + 1 + g.alphaSize) =
              rIdx * stride + k := by omega
          have hdiv : (rIdx * stride + k) / stride = rIdx := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < stride),
              Nat.div_eq_of_lt hk_lt, Nat.add_zero]
          have hmod : (rIdx * stride + k) % stride = k := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
          rw [hoff, hdiv, hmod, hr_at]
          dsimp only
          rw [hrhs]
        have hnts_get : ∀ k (hk : k < syms.length),
            (r.2.map (symToNT g.alphaSize (g.numNT + 1))).getD k 0 =
              symVal g.alphaSize g.numNT (syms[k]'hk) := by
          intro k hk
          rw [hr2_eq, List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_map, List.getElem_map,
            symToNT_encodeSymbol]
        have hC_sf : binSentForm g ((r.2.map (symToNT g.alphaSize (g.numNT + 1))).getD j 0) =
            [syms[j]'(by omega)] := by
          rw [hnts_get j (by omega), binSentForm_symVal]
        rw [hC_sf] at hdC
        have hD_sf : binSentForm g
            (if (j + 2 == (r.2.map (symToNT g.alphaSize (g.numNT + 1))).length)
             then (r.2.map (symToNT g.alphaSize (g.numNT + 1))).getD (j + 1) 0
             else base + rIdx * stride + j) = syms.drop (j + 1) := by
          simp only [List.length_map]
          by_cases hj2 : j + 2 = r.2.length
          · simp only [hj2, beq_self_eq_true, ↓reduceIte]
            rw [hnts_get (j + 1) (by omega), binSentForm_symVal]
            symm
            apply List.ext_getElem (by simp; omega)
            intro t ht _
            have ht0 : t = 0 := by simp at ht; omega
            subst ht0
            simp
          · have hne : (j + 2 == r.2.length) = false := beq_false_of_ne hj2
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact hsf_chain j (by omega)
        rw [hD_sf] at hdD
        have hdrop_eq : syms.drop j = [syms[j]'(by omega)] ++ syms.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]; rfl
        have happ : g.toCFG.Derives (syms.drop j) ((u' ++ v').map .terminal) := by
          have h : g.toCFG.Derives ([syms[j]'(by omega)] ++ syms.drop (j + 1))
              (u'.map .terminal ++ v'.map .terminal) :=
            (hdC.append_right _).trans (hdD.append_left _)
          rw [← hdrop_eq, ← List.map_append] at h
          exact h
        refine ⟨u' ++ v', by rw [List.map_append, hu', hv'], ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          simp only [beq_self_eq_true, ↓reduceIte]
          have happ0 : g.toCFG.Derives syms ((u' ++ v').map .terminal) := happ
          have hmin : min (g.numNT + 1) r.1 = r.1 := Nat.min_eq_right (Nat.le_of_lt hlhs)
          rw [hmin]
          have hsf : binSentForm g r.1 = [.nonterminal ⟨r.1, hlhs⟩] := by simp [binSentForm, hlhs]
          rw [hsf]
          have hrule_mem : (⟨⟨r.1, hlhs⟩, syms⟩ :
              ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))) ∈ g.toCFG.rules := by
            rw [g.mem_toCFG_rules_iff]
            rcases r with ⟨r1, r2⟩
            simp only at hr2_eq ⊢
            rw [← hr2_eq]
            exact hr_in
          exact Relation.ReflTransGen.head ⟨_, hrule_mem, ContextFreeRule.Rewrites.input_output⟩
            happ0
        · have hj0_b : (j == 0) = false := beq_false_of_ne hj0
          simp only [hj0_b, Bool.false_eq_true, ↓reduceIte]
          have hsf_prev := hsf_chain (j - 1) (by omega)
          have hj_add : j - 1 + 1 = j := by omega
          rw [hj_add] at hsf_prev
          rwa [hsf_prev]
    · simp at hmem

/-- `binarize g` preserves the language of `g` exactly. -/
theorem binarize_derivesWord_iff (g : CFGInstance) (w : List (Fin g.alphaSize)) :
    (binarize g).DerivesWord (binarize g).initial (w.map Fin.val) ↔ w ∈ g.language := by
  rw [CFGInstance.mem_language_iff]
  have hinit : (binarize g).initial = g.initial % (g.numNT + 1) := by
    simp only [binarize]
    exact Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)))
  rw [hinit]
  constructor
  · intro hd
    obtain ⟨w', hw', hcfg⟩ := cfg_derives_of_binarize_derivesWord g hd
    have hweq : w' = w := List.map_injective_iff.mpr Fin.val_injective hw'
    subst hweq
    have hsf : binSentForm g (g.initial % (g.numNT + 1)) = [.nonterminal g.toCFG.initial] := by
      simp [binSentForm, CFGInstance.toCFG_initial, Nat.mod_lt _ (Nat.succ_pos _)]
    rw [hsf] at hcfg
    exact hcfg
  · intro hw
    have hw' : g.toCFG.Derives
        ([.nonterminal g.toCFG.initial] : List (Symbol (Fin g.alphaSize) g.toCFG.NT))
        (w.map .terminal) := hw
    obtain ⟨ws, hlen, hflat, hder⟩ := binarize_derivesWord_of_cfg g hw'
    rcases ws with _ | ⟨w0, _ | ⟨w1, ws'⟩⟩
    · simp at hlen
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
      have := hder 0 (by simp)
      simpa [hflat, symVal, CFGInstance.toCFG_initial] using this
    · simp at hlen

private theorem computableInPolyTime_maxRHSLen :
    ComputableInPolyTime maxRHSLen
      (encList (encPair encNat (encList (encPair encBool encNat)))) encUnary := by
  unfold maxRHSLen
  let encRule := encPair encNat (encList (encPair encBool encNat))
  have hstep : ComputableInPolyTime
      (fun p : (Bool × ℕ) × (ℕ × List (Bool × ℕ)) => max p.1.2 p.2.2.length)
      (encPair (encPair encBool encUnary) encRule) encUnary := by
    have h1 : ComputableInPolyTime (fun p : (Bool × ℕ) × (ℕ × List (Bool × ℕ)) => p.1.2)
        (encPair (encPair encBool encUnary) encRule) encUnary := (fst _ _).snd'
    have h2 : ComputableInPolyTime (fun p : (Bool × ℕ) × (ℕ × List (Bool × ℕ)) => p.2.2.length)
        (encPair (encPair encBool encUnary) encRule) encUnary :=
      (length (enc := encPair encBool encNat)
        (encL := encList (encPair encBool encNat))).comp (snd _ _).snd'
    exact unary_max.comp (pairEnc h1 h2)
  refine foldlWith_of_bounded_growth
    (par := fun _ : List (ℕ × List (Bool × ℕ)) => false)
    (step := fun _ acc r => max acc r.2.length)
    (const false) id' (const 0) hstep
    (growth := fun l => (encList encRule l).length)
    id'.polyBounded_length ?_
  intro l state r hr
  simp only [encUnary_apply, List.length_replicate]
  have hrlen : r.2.length ≤ (encList encRule l).length := by
    have h1 : r.2.length ≤ (encList (encPair encBool encNat) r.2).length :=
      length_le_length_encList _ _
    have h2 : (encList (encPair encBool encNat) r.2).length ≤ (encRule r).length :=
      length_le_encPair_right _ _ r
    have h3 : (encRule r).length ≤ (encList encRule l).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans (sum_length_le_length_encList encRule l)
    omega
  omega

private theorem computableInPolyTime_validSymBool :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => validSymBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encBool := by
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.1)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encBool :=
    (snd _ _).fst'
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.1)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat :=
    unary_to_binary.comp (fst _ _).fst'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat :=
    unary_to_binary.comp (fst _ _).snd'
  have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat :=
    (snd _ _).snd'
  have hite := ComputableInPolyTime.ite' h1 (binary_lt' hidx hm) (binary_lt' hidx ha)
  exact hite.of_enc_eq fun p => by
    rcases p with ⟨⟨a, m⟩, ⟨b, idx⟩⟩
    cases b <;> rfl

private theorem computableInPolyTime_validRuleBool :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) => validRuleBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary)
        (encPair encNat (encList (encPair encBool encNat)))) encBool := by
  unfold validRuleBool
  have h1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) => decide (p.2.1 < p.1.2))
      (encPair (encPair encUnary encUnary)
        (encPair encNat (encList (encPair encBool encNat)))) encBool :=
    binary_lt' (snd _ _).fst' (unary_to_binary.comp (fst _ _).snd')
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) =>
        p.2.2.all (validSymBool p.1.1 p.1.2))
      (encPair (encPair encUnary encUnary)
        (encPair encNat (encList (encPair encBool encNat)))) encBool :=
    allWith computableInPolyTime_validSymBool (fst _ _) (snd _ _).snd'
  exact bool_and' h1 h2

private theorem computableInPolyTime_symToNT :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => symToNT p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encUnary := by
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.1)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encBool := (snd _ _).fst'
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.1)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encUnary := (fst _ _).fst'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.1.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encUnary := (fst _ _).snd'
  have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Bool × ℕ) => p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBool encNat)) encNat := (snd _ _).snd'
  have hite := ComputableInPolyTime.ite' hb
    (binary_min_unary' hm hidx) (unary_add' hm (binary_min_unary' ha hidx))
  exact hite.of_enc_eq fun p => by
    rcases p with ⟨⟨a, m⟩, ⟨b, idx⟩⟩
    cases b <;> rfl

private def binRuleGenInner (r : (ℕ × List ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  (if r.2 == 0 then r.1.1 else r.1.2.2 + (r.2 - 1),
   r.1.2.1.getD r.2 0,
   if r.2 + 2 == r.1.2.1.length then r.1.2.1.getD (r.2 + 1) 0 else r.1.2.2 + r.2)

private theorem computableInPolyTime_binRuleGenInner :
    ComputableInPolyTime binRuleGenInner
      (encPair (encPair encUnary (encPair (encList encUnary) encUnary)) encUnary)
      (encPair encUnary (encPair encUnary encUnary)) := by
  let encInnerPar := encPair encUnary (encPair (encList encUnary) encUnary)
  have hj : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ => r.2) (encPair encInnerPar encUnary) encUnary :=
    snd _ _
  have hl : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ => r.1.1) (encPair encInnerPar encUnary) encUnary :=
    (fst _ _).fst'
  have hn : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ => r.1.2.1)
      (encPair encInnerPar encUnary) (encList encUnary) := (fst _ _).snd'.fst'
  have hb : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ => r.1.2.2) (encPair encInnerPar encUnary) encUnary :=
    (fst _ _).snd'.snd'
  have hc1 : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ => if r.2 == 0 then r.1.1 else r.1.2.2 + (r.2 - 1))
      (encPair encInnerPar encUnary) encUnary :=
    ComputableInPolyTime.ite' (unary_beq hj (const 0)) hl
      (unary_add' hb (unary_sub' hj (const 1)))
  have hc2 : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ => r.1.2.1.getD r.2 0)
      (encPair encInnerPar encUnary) encUnary :=
    listGetDWithInput hn hj 0
  have hc3 : ComputableInPolyTime
      (fun r : (ℕ × List ℕ × ℕ) × ℕ =>
        if r.2 + 2 == r.1.2.1.length then r.1.2.1.getD (r.2 + 1) 0 else r.1.2.2 + r.2)
      (encPair encInnerPar encUnary) encUnary :=
    ComputableInPolyTime.ite'
      (unary_beq (unary_add' hj (const 2))
        ((length (enc := encUnary) (encL := encList encUnary)).comp hn))
      (listGetDWithInput hn (unary_add' hj (const 1)) 0)
      (unary_add' hb hj)
  exact pairEnc hc1 (pairEnc hc2 hc3)

private def binRuleGen (q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ)) :
    List (ℕ × ℕ × ℕ) :=
  if validRuleBool q.1.1.1 q.1.1.2 q.2.1 && decide (2 ≤ q.2.1.2.length) then
    let lhs := min q.1.1.2 q.2.1.1
    let nts := q.2.1.2.map (symToNT q.1.1.1 q.1.1.2)
    let bStart := q.1.1.2 + q.1.1.1 + q.2.2 * q.1.2
    (List.range (nts.length - 1)).map fun j => binRuleGenInner ((lhs, nts, bStart), j)
  else []

private theorem computableInPolyTime_binRuleGen :
    ComputableInPolyTime binRuleGen
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encPair encNat (encList (encPair encBool encNat))) encUnary))
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  unfold binRuleGen
  let encRule := encPair encNat (encList (encPair encBool encNat))
  let encIdxRule := encPair encRule encUnary
  let encPar := encPair (encPair encUnary encUnary) encUnary
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        validRuleBool q.1.1.1 q.1.1.2 q.2.1 && decide (2 ≤ q.2.1.2.length))
      (encPair encPar encIdxRule) encBool :=
    bool_and'
      (computableInPolyTime_validRuleBool.comp (pairEnc (fst _ _).fst' (snd _ _).fst'))
      (unary_le' (const 2) ((length (enc := encPair encBool encNat)
        (encL := encList (encPair encBool encNat))).comp (snd _ _).fst'.snd'))
  have hnts : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        q.2.1.2.map (symToNT q.1.1.1 q.1.1.2))
      (encPair encPar encIdxRule) (encList encUnary) :=
    mapWith computableInPolyTime_symToNT (fst _ _).fst' (snd _ _).fst'.snd'
  have hlhs : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => min q.1.1.2 q.2.1.1)
      (encPair encPar encIdxRule) encUnary :=
    binary_min_unary' (fst _ _).fst'.snd' (snd _ _).fst'.fst'
  have hbStart : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        q.1.1.2 + q.1.1.1 + q.2.2 * q.1.2)
      (encPair encPar encIdxRule) encUnary :=
    unary_add' (unary_add' (fst _ _).fst'.snd' (fst _ _).fst'.fst')
      (unary_mul' (snd _ _).snd' (fst _ _).snd')
  have hntsLen : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        (q.2.1.2.map (symToNT q.1.1.1 q.1.1.2)).length)
      (encPair encPar encIdxRule) encUnary :=
    (length (enc := encUnary) (encL := encList encUnary)).comp hnts
  have hrange : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        List.range ((q.2.1.2.map (symToNT q.1.1.1 q.1.1.2)).length - 1))
      (encPair encPar encIdxRule) (encList encUnary) :=
    ComputableInPolyTime.range.comp (unary_sub' hntsLen (const 1))
  have hinner := mapWith computableInPolyTime_binRuleGenInner
    (pairEnc hlhs (pairEnc hnts hbStart)) hrange
  exact ComputableInPolyTime.ite' hcond hinner (const [])

private theorem computableInPolyTime_cfg_alpha_numNT :
    ComputableInPolyTime (fun g : CFGInstance => (g.alphaSize, g.numNT + 1))
      encCFG (encPair encUnary encUnary) :=
  pairEnc computableInPolyTime_cfg_alphaSize
    (unary_add' computableInPolyTime_cfg_numNT (const 1))

private theorem computableInPolyTime_cfg_zipIdxRules :
    ComputableInPolyTime (fun g : CFGInstance => g.rules.zipIdx)
      encCFG (encList (encPair (encPair encNat (encList (encPair encBool encNat))) encUnary)) :=
  (zipIdx (encPair encNat (encList (encPair encBool encNat)))).comp computableInPolyTime_cfg_rules

private theorem computableInPolyTime_binarize_eps :
    ComputableInPolyTime (fun g : CFGInstance =>
      g.rules.zipIdx.flatMap fun p =>
        if validRuleBool g.alphaSize (g.numNT + 1) p.1 && p.1.2.isEmpty then
          [min (g.numNT + 1) p.1.1]
        else []) encCFG (encList encUnary) := by
  let encRule := encPair encNat (encList (encPair encBool encNat))
  let encIdxRule := encPair encRule encUnary
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        validRuleBool q.1.1 q.1.2 q.2.1 && q.2.1.2.isEmpty)
      (encPair (encPair encUnary encUnary) encIdxRule) encBool :=
    bool_and'
      (computableInPolyTime_validRuleBool.comp (pairEnc (fst _ _) (snd _ _).fst'))
      ((listIsEmpty' (encPair encBool encNat)).comp (snd _ _).fst'.snd')
  have hval : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => [min q.1.2 q.2.1.1])
      (encPair (encPair encUnary encUnary) encIdxRule) (encList encUnary) :=
    (cons encUnary).comp
      (pairEnc (binary_min_unary' (fst _ _).snd' (snd _ _).fst'.fst') (const []))
  exact flatMapWith (ComputableInPolyTime.ite' hcond hval (const []))
    computableInPolyTime_cfg_alpha_numNT computableInPolyTime_cfg_zipIdxRules

private def unitRuleGen (q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ)) : List (ℕ × ℕ) :=
  if validRuleBool q.1.1 q.1.2 q.2.1 && decide (q.2.1.2.length = 1) then
    [(min q.1.2 q.2.1.1, symToNT q.1.1 q.1.2 (q.2.1.2.headD (false, 0)))]
  else []

private theorem computableInPolyTime_unitRuleGen :
    ComputableInPolyTime unitRuleGen
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encNat (encList (encPair encBool encNat))) encUnary))
      (encList (encPair encUnary encUnary)) := by
  unfold unitRuleGen
  let encSym := encPair encBool encNat
  let encRule := encPair encNat (encList encSym)
  let encIdxRule := encPair encRule encUnary
  let encQ := encPair (encPair encUnary encUnary) encIdxRule
  have hq1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => q.1)
      encQ (encPair encUnary encUnary) := fst (encPair encUnary encUnary) encIdxRule
  have hq2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => q.2)
      encQ encIdxRule := snd (encPair encUnary encUnary) encIdxRule
  have hr : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => q.2.1)
      encQ encRule := hq2.fst'
  have hrhs : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => q.2.1.2)
      encQ (encList encSym) := hr.snd'
  have hlen1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => decide (q.2.1.2.length = 1))
      encQ encBool :=
    (unary_beq ((length (enc := encSym) (encL := encList encSym)).comp hrhs)
      (const 1)).of_enc_eq fun q => by by_cases h : q.2.1.2.length = 1 <;> simp [h]
  have hcond : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        validRuleBool q.1.1 q.1.2 q.2.1 && decide (q.2.1.2.length = 1))
      encQ encBool :=
    bool_and' (computableInPolyTime_validRuleBool.comp (pairEnc hq1 hr)) hlen1
  have hhd : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => q.2.1.2.headD (false, 0))
      encQ encSym :=
    (headD (encA := encSym) (encL := encList encSym) (false, 0)).comp hrhs
  have hval1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => min q.1.2 q.2.1.1)
      encQ encUnary :=
    binary_min_unary' hq1.snd' hr.fst'
  have hval2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        symToNT q.1.1 q.1.2 (q.2.1.2.headD (false, 0)))
      encQ encUnary :=
    computableInPolyTime_symToNT.comp (pairEnc hq1 hhd)
  have hnil : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) => ([] : List (ℕ × ℕ)))
      encQ (encList (encPair encUnary encUnary)) := const []
  have hval : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ((ℕ × List (Bool × ℕ)) × ℕ) =>
        [(min q.1.2 q.2.1.1, symToNT q.1.1 q.1.2 (q.2.1.2.headD (false, 0)))])
      encQ (encList (encPair encUnary encUnary)) :=
    (pairEnc hval1 hval2).cons' hnil
  exact ComputableInPolyTime.ite' hcond hval hnil

private theorem computableInPolyTime_binarize_unit :
    ComputableInPolyTime (fun g : CFGInstance =>
      g.rules.zipIdx.flatMap fun p => unitRuleGen ((g.alphaSize, g.numNT + 1), p))
      encCFG (encList (encPair encUnary encUnary)) :=
  flatMapWith computableInPolyTime_unitRuleGen
    computableInPolyTime_cfg_alpha_numNT computableInPolyTime_cfg_zipIdxRules

/-- `binarize` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_binarize :
    ComputableInPolyTime binarize encCFG encBinCFG := by
  let encRule := encPair encNat (encList (encPair encBool encNat))
  let encIdxRule := encPair encRule encUnary
  have ha : ComputableInPolyTime CFGInstance.alphaSize encCFG encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun g : CFGInstance => g.numNT + 1) encCFG encUnary :=
    unary_add' computableInPolyTime_cfg_numNT (const 1)
  have hrules : ComputableInPolyTime CFGInstance.rules encCFG (encList encRule) := by fun_prop
  have hmax : ComputableInPolyTime (fun g : CFGInstance => maxRHSLen g.rules) encCFG encUnary :=
    computableInPolyTime_maxRHSLen.comp hrules
  have hstride : ComputableInPolyTime (fun g : CFGInstance => maxRHSLen g.rules + 1)
      encCFG encUnary := unary_add' hmax (const 1)
  have hbase : ComputableInPolyTime (fun g : CFGInstance => g.numNT + 1 + g.alphaSize)
      encCFG encUnary := unary_add' hm ha
  have hindexed : ComputableInPolyTime (fun g : CFGInstance => g.rules.zipIdx)
      encCFG (encList encIdxRule) := (zipIdx encRule).comp hrules
  have hnumNT : ComputableInPolyTime
      (fun g : CFGInstance => g.numNT + 1 + g.alphaSize + g.rules.length * (maxRHSLen g.rules + 1))
      encCFG encUnary :=
    unary_add' hbase (unary_mul' ((length (enc := encRule) (encL := encList encRule)).comp hrules)
      hstride)
  have hinit : ComputableInPolyTime
      (fun g : CFGInstance => min (g.numNT + 1) (g.initial % (g.numNT + 1))) encCFG encUnary :=
    binary_min_unary' hm
      (binary_mod.comp (pairEnc computableInPolyTime_cfg_initial (unary_to_binary.comp hm)))
  have hterm : ComputableInPolyTime (fun g : CFGInstance =>
      (List.range g.alphaSize).map fun t => (g.numNT + 1 + t, t))
      encCFG (encList (encPair encUnary encUnary)) :=
    mapWith (pairEnc (unary_add' (fst encUnary encUnary) (snd encUnary encUnary))
      (snd encUnary encUnary)) hm (ComputableInPolyTime.range.comp ha)
  have hbin : ComputableInPolyTime (fun g : CFGInstance =>
      g.rules.zipIdx.flatMap fun p =>
        binRuleGen (((g.alphaSize, g.numNT + 1), maxRHSLen g.rules + 1), p))
      encCFG (encList (encPair encUnary (encPair encUnary encUnary))) :=
    flatMapWith computableInPolyTime_binRuleGen (pairEnc (pairEnc ha hm) hstride) hindexed
  have hmk := computableInPolyTime_binCFG_mk hnumNT hinit
    computableInPolyTime_binarize_eps hterm computableInPolyTime_binarize_unit hbin
  exact hmk.of_enc_eq fun g => by
    congr 1


end Papers.arxiv_1512_08168
