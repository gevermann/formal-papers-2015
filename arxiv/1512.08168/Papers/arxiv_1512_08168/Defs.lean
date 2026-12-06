module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sublists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Pangram Languages, Language Acceptor Classes, and Concrete Encodings

Core definitions from Sections 1–2 of Kazuhiro Inaba, *Quick Brown Fox in Formal Languages*
(`arXiv:1512.08168`), together with canonical concrete encodings for deterministic finite
automata (`DFA`, `FinDFA`, `CofinDFA`), nondeterministic finite automata (`NFA`), context-free
grammars (`CFG`), `k`-strictly locally testable (`k-SLT`), and `k`-strictly piecewise testable
(`k-SPT`) acceptors bridging directly to Mathlib's `DFA`, `NFA`, and `ContextFreeGrammar`.

## Main definitions

* `pangramLanguage` (`P_Σ`), `perfectPangramLanguage` (`E_Σ`): Definition 1.1 (`main.tex:45-50`).
* `downwardClosure` (`L_↓`): subsequence downward closure (`main.tex:234-235`).
* `LanguageAcceptorClass`: Definition 2.1 (`main.tex:73-77`), together with pangram, perfect
  pangram, pangram-cover, and always-pangram decision predicates (Definition 2.2, `main.tex:87-91`).
* `DFAInstance`, `FinDFA`, `CofinDFA`, `NFAInstance`, `CFGInstance`, `SLTInstance`,
  `SPTInstance` and their binary encodings `encDFA`, `encFinDFA`, `encCofinDFA`, `encNFA`,
  `encCFG`, `encSLT`, `encSPT` measuring input size in `|x| + |Σ|` (`main.tex:95-96`).
* Decision problem sets for every acceptor class and pangram problem variant studied in
  `arXiv:1512.08168`.

## Main results

* Basic characterizations of `pangramLanguage`, `perfectPangramLanguage`, `downwardClosure`,
  finiteness of `E_Σ`, infinitude of `P_Σ` (for nonempty `Σ`), and polynomial-time projection
  and constructor certificates for every acceptor encoding.
-/

public section

namespace Papers.arxiv_1512_08168

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Pangrams, Perfect Pangrams, and Downward Closure -/

/-- The language `P_Σ` of all pangrams over an alphabet `α`: strings in which every letter
`a : α` appears at least once (Definition 1.1, `main.tex:45-50`). -/
def pangramLanguage (α : Type*) : Set (List α) :=
  {w : List α | ∀ a : α, a ∈ w}

/-- The language `E_Σ` of all perfect pangrams over an alphabet `α`: strings in which every letter
`a : α` appears exactly once (Definition 1.1, `main.tex:45-50`). -/
def perfectPangramLanguage (α : Type*) : Set (List α) :=
  {w : List α | w.Nodup ∧ ∀ a : α, a ∈ w}

/-- Membership characterization for `pangramLanguage`. -/
theorem mem_pangramLanguage_iff {α : Type*} {w : List α} :
    w ∈ pangramLanguage α ↔ ∀ a : α, a ∈ w :=
  Iff.rfl

/-- Membership characterization for `perfectPangramLanguage`. -/
theorem mem_perfectPangramLanguage_iff {α : Type*} {w : List α} :
    w ∈ perfectPangramLanguage α ↔ w.Nodup ∧ ∀ a : α, a ∈ w :=
  Iff.rfl

/-- On any decidable alphabet, a string is a perfect pangram iff every letter has count `1`. -/
theorem mem_perfectPangramLanguage_iff_count {α : Type*} [DecidableEq α] {w : List α} :
    w ∈ perfectPangramLanguage α ↔ ∀ a : α, w.count a = 1 := by
  constructor
  · rintro ⟨hnd, hall⟩ a
    have hle : w.count a ≤ 1 := List.nodup_iff_count_le_one.mp hnd a
    have hpos : 0 < w.count a := List.count_pos_iff.mpr (hall a)
    omega
  · intro hcnt
    refine ⟨List.nodup_iff_count_le_one.mpr fun a => (hcnt a).le, fun a => ?_⟩
    exact List.count_pos_iff.mp (by rw [hcnt a]; exact Nat.zero_lt_one)

/-- Every perfect pangram is a pangram. -/
theorem perfectPangramLanguage_subset_pangramLanguage (α : Type*) :
    perfectPangramLanguage α ⊆ pangramLanguage α :=
  fun _ hw => hw.2

/-- Every perfect pangram over a finite alphabet `α` has length `Fintype.card α`. -/
theorem length_eq_card_of_mem_perfectPangramLanguage {α : Type*} [Fintype α] {w : List α}
    (hw : w ∈ perfectPangramLanguage α) : w.length = Fintype.card α := by
  classical
  have hfin : w.toFinset = Finset.univ := by
    ext a
    simp [hw.2 a]
  rw [← List.toFinset_card_of_nodup hw.1, hfin, Finset.card_univ]

/-- Every pangram over a finite alphabet `α` has length at least `Fintype.card α`. -/
theorem card_le_length_of_mem_pangramLanguage {α : Type*} [Fintype α] {w : List α}
    (hw : w ∈ pangramLanguage α) : Fintype.card α ≤ w.length := by
  classical
  have hfin : w.toFinset = Finset.univ := by
    ext a
    simp [hw a]
  calc Fintype.card α = Finset.univ.card := (Finset.card_univ).symm
    _ = w.toFinset.card := by rw [hfin]
    _ ≤ w.length := List.toFinset_card_le w

/-- A string over a finite alphabet `α` is a perfect pangram iff it is a pangram of length
`Fintype.card α` (`main.tex:161-163`, `main.tex:500-501`). -/
theorem mem_perfectPangramLanguage_iff_pangram_and_length {α : Type*} [Fintype α] {w : List α} :
    w ∈ perfectPangramLanguage α ↔ w ∈ pangramLanguage α ∧ w.length = Fintype.card α := by
  constructor
  · intro hw
    exact ⟨hw.2, length_eq_card_of_mem_perfectPangramLanguage hw⟩
  · rintro ⟨hp, hlen⟩
    classical
    refine ⟨?_, hp⟩
    have hfin : w.toFinset = Finset.univ := by
      ext a
      simp [hp a]
    rw [List.nodup_iff_count_le_one]
    have hcard : w.toFinset.card = w.length := by
      rw [hfin, Finset.card_univ, hlen]
    have hnd : w.Nodup := by
      have hlen_dedup : w.dedup.length = w.length := by
        simpa [List.card_toFinset] using hcard
      exact List.nodup_iff_sublist.mpr <| by
        intro a ha
        have heq : w.dedup = w := List.Sublist.eq_of_length (List.dedup_sublist w) hlen_dedup
        have hnd' : w.Nodup := heq ▸ List.nodup_dedup w
        exact List.nodup_iff_sublist.mp hnd' a ha
    exact List.nodup_iff_count_le_one.mp hnd

/-- Every pangram contains a perfect pangram as a subsequence (by deduplicating). -/
theorem exists_sublist_perfectPangram_of_pangram {α : Type*} {w : List α}
    (hw : w ∈ pangramLanguage α) :
    ∃ u ∈ perfectPangramLanguage α, u.Sublist w := by
  classical
  refine ⟨w.dedup, ⟨List.nodup_dedup w, fun a => ?_⟩, List.dedup_sublist w⟩
  rw [List.mem_dedup]
  exact hw a

/-- The set `E_Σ` of perfect pangrams over a finite alphabet is finite (`main.tex:105`). -/
theorem finite_perfectPangramLanguage (α : Type*) [Finite α] :
    (perfectPangramLanguage α).Finite := by
  have := Fintype.ofFinite α
  have hsub : perfectPangramLanguage α ⊆ {w : List α | w.length = Fintype.card α} :=
    fun _ hw => length_eq_card_of_mem_perfectPangramLanguage hw
  refine Set.Finite.subset ?_ hsub
  have heq : {w : List α | w.length = Fintype.card α} =
      Set.range (fun f : Fin (Fintype.card α) → α => List.ofFn f) := by
    ext w
    constructor
    · intro hw
      have hwl : w.length = Fintype.card α := hw
      refine ⟨fun i => w[i.val]'(by omega), ?_⟩
      apply List.ext_getElem (by simp [hwl])
      intro i hi _
      simp
    · rintro ⟨f, rfl⟩
      simp
  rw [heq]
  exact Set.finite_range _

/-- Over a nonempty finite alphabet `α`, there are infinitely many pangrams (`main.tex:181`). -/
theorem infinite_pangramLanguage (α : Type*) [Finite α] [Nonempty α] :
    (pangramLanguage α).Infinite := by
  have := Fintype.ofFinite α
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let base : List α := Finset.univ.toList
  have hbase : base ∈ pangramLanguage α := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  let f : ℕ → List α := fun k => List.replicate k a₀ ++ base
  have hf_mem : ∀ k, f k ∈ pangramLanguage α := fun k a =>
    List.mem_append_right _ (hbase a)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hlen := congrArg List.length h
    simp only [f, List.length_append, List.length_replicate] at hlen
    omega
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-- Every cofinite language over a nonempty finite alphabet contains a pangram
(`main.tex:180-181`). -/
theorem cofinite_inter_pangramLanguage_nonempty {α : Type*} [Finite α] [Nonempty α]
    {L : Set (List α)} (hL : Lᶜ.Finite) :
    (L ∩ pangramLanguage α).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : pangramLanguage α ⊆ Lᶜ := by
    intro w hw hmem
    have : w ∈ L ∩ pangramLanguage α := ⟨hmem, hw⟩
    rw [h] at this
    exact this
  exact infinite_pangramLanguage α (hL.subset hsub)

/-- No finite language over a nonempty finite alphabet can contain all pangrams. -/
theorem not_pangramLanguage_subset_of_finite {α : Type*} [Finite α] [Nonempty α]
    {L : Set (List α)} (hL : L.Finite) :
    ¬ pangramLanguage α ⊆ L :=
  fun hsub => infinite_pangramLanguage α (hL.subset hsub)

/-- The downward closure `L_↓` of a language `L` under the subsequence relation (`main.tex:234`). -/
def downwardClosure {α : Type*} (L : Set (List α)) : Set (List α) :=
  {u : List α | ∃ w ∈ L, u.Sublist w}

/-- Membership characterization for `downwardClosure`. -/
theorem mem_downwardClosure_iff {α : Type*} {L : Set (List α)} {u : List α} :
    u ∈ downwardClosure L ↔ ∃ w ∈ L, u.Sublist w :=
  Iff.rfl

/-- Key equivalence (`main.tex:236-237`): a language `L` contains a pangram iff its downward
closure `L_↓` contains a perfect pangram. -/
theorem downwardClosure_inter_perfectPangram_nonempty_iff {α : Type*} (L : Set (List α)) :
    (downwardClosure L ∩ perfectPangramLanguage α).Nonempty ↔
      (L ∩ pangramLanguage α).Nonempty := by
  constructor
  · rintro ⟨u, ⟨w, hwL, huw⟩, huE⟩
    exact ⟨w, hwL, fun a => huw.subset (huE.2 a)⟩
  · rintro ⟨w, hwL, hwP⟩
    obtain ⟨u, huE, huw⟩ := exists_sublist_perfectPangram_of_pangram hwP
    exact ⟨u, ⟨w, hwL, huw⟩, huE⟩

/-- For any downward-closed language `L`, containing a pangram is equivalent to containing a
perfect pangram (`main.tex:420-422`). -/
theorem inter_pangram_nonempty_iff_perfectPangram_of_downwardClosed {α : Type*}
    {L : Set (List α)} (hdown : ∀ {u w : List α}, w ∈ L → u.Sublist w → u ∈ L) :
    (L ∩ pangramLanguage α).Nonempty ↔ (L ∩ perfectPangramLanguage α).Nonempty := by
  constructor
  · rintro ⟨w, hwL, hwP⟩
    obtain ⟨u, huE, huw⟩ := exists_sublist_perfectPangram_of_pangram hwP
    exact ⟨u, hdown hwL huw, huE⟩
  · rintro ⟨u, huL, huE⟩
    exact ⟨u, huL, huE.2⟩

/-! ### Section 2: Language Acceptor Classes and Pangram Problems -/

/-- A language acceptor class `X` specifies, for each alphabet `α`, a type of acceptors
`Acceptor α` and the language `lang x ⊆ α*` recognized by each acceptor (Definition 2.1,
`main.tex:73-77`). -/
structure LanguageAcceptorClass where
  /-- The type of acceptors over alphabet `α`. -/
  Acceptor : Type → Type
  /-- The language `L(x) ⊆ α*` recognized by each acceptor `x`. -/
  lang : ∀ {α : Type}, Acceptor α → Set (List α)

namespace LanguageAcceptorClass

/-- The membership relation `mem_X(x, w)` (`main.tex:73-77`, `main.tex:85`): `w ∈ L(x)`. -/
def mem (X : LanguageAcceptorClass) {α : Type} (x : X.Acceptor α) (w : List α) : Prop :=
  w ∈ X.lang x

/-- The pangram problem for class `X`: does `L(x) ∩ P_Σ` contain a string?
(Definition 2.2, `main.tex:87-91`). -/
def HasPangram (X : LanguageAcceptorClass) {α : Type} (x : X.Acceptor α) : Prop :=
  (X.lang x ∩ pangramLanguage α).Nonempty

/-- The perfect pangram problem for class `X`: does `L(x) ∩ E_Σ` contain a string?
(Definition 2.2, `main.tex:87-91`). -/
def HasPerfectPangram (X : LanguageAcceptorClass) {α : Type}
    (x : X.Acceptor α) : Prop :=
  (X.lang x ∩ perfectPangramLanguage α).Nonempty

/-- The pangram-cover problem for class `X`: does `L(x) ⊇ P_Σ` hold? (`main.tex:288-289`). -/
def CoversPangrams (X : LanguageAcceptorClass) {α : Type}
    (x : X.Acceptor α) : Prop :=
  pangramLanguage α ⊆ X.lang x

/-- The perfect pangram-cover problem for class `X`: does `L(x) ⊇ E_Σ` hold?
(`main.tex:269-270`). -/
def CoversPerfectPangrams (X : LanguageAcceptorClass) {α : Type}
    (x : X.Acceptor α) : Prop :=
  perfectPangramLanguage α ⊆ X.lang x

/-- The always-pangram problem for class `X`: does `L(x) ⊆ P_Σ` hold? (`main.tex:483`). -/
def AlwaysPangram (X : LanguageAcceptorClass) {α : Type}
    (x : X.Acceptor α) : Prop :=
  X.lang x ⊆ pangramLanguage α

/-- The always-perfect-pangram problem for class `X`: does `L(x) ⊆ E_Σ` hold?
(`main.tex:496`). -/
def AlwaysPerfectPangram (X : LanguageAcceptorClass) {α : Type}
    (x : X.Acceptor α) : Prop :=
  X.lang x ⊆ perfectPangramLanguage α

end LanguageAcceptorClass

/-- Specialized pairing combinator for `encPair` (avoids metavariable stuckness in nested pairs). -/
theorem pairEnc {α β₁ β₂ : Type} {encIn : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime f encIn enc₁) (hg : ComputableInPolyTime g encIn enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair enc₁ enc₂) :=
  hf.pair hg

/-! ### Concrete Encoded Acceptors: DFA, FinDFA, CofinDFA -/

/-- A concrete finite-state deterministic finite automaton over `Fin alphaSize` with
`numStates + 1` states (`Fin (numStates + 1)`), bridging directly to Mathlib's `DFA`.
`alphaSize` and `numStates` are encoded in unary so the encoding length reflects `|x| + |Σ|`
(`main.tex:95-96`). -/
@[ext]
structure DFAInstance where
  /-- Cardinality `|Σ|` of the finite alphabet `Fin alphaSize`. -/
  alphaSize : ℕ
  /-- Number of states minus one (the state set is `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Start state index (taken modulo `numStates + 1`). -/
  start : ℕ
  /-- Acceptance bits indexed by state. -/
  accept : List Bool
  /-- Transition table: entry `(q, a)` gives `δ(q, a) mod (numStates + 1)`. -/
  trans : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace DFAInstance

/-- The total transition index `δ(q, a) mod (numStates + 1)`. -/
def stepVal (d : DFAInstance) (q a : ℕ) : ℕ :=
  ((d.trans.getD q []).getD a 0) % (d.numStates + 1)

/-- The canonical Mathlib `DFA` over alphabet `Fin d.alphaSize` and state set
`Fin (d.numStates + 1)`. -/
def toDFA (d : DFAInstance) : DFA (Fin d.alphaSize) (Fin (d.numStates + 1)) where
  step q a := ⟨d.stepVal q.val a.val, Nat.mod_lt _ (Nat.succ_pos _)⟩
  start := ⟨d.start % (d.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept := {q | d.accept.getD q.val false = true}

/-- The language recognized by `d` via Mathlib's `DFA.accepts`. -/
def language (d : DFAInstance) : Set (List (Fin d.alphaSize)) :=
  d.toDFA.accepts

/-- Membership in `d.language` is acceptance by `d.toDFA`. -/
theorem mem_language_iff (d : DFAInstance) (w : List (Fin d.alphaSize)) :
    w ∈ d.language ↔ w ∈ d.toDFA.accepts := by rfl

theorem stepVal_eq (d : DFAInstance) (q a : ℕ) :
    d.stepVal q a = ((d.trans.getD q []).getD a 0) % (d.numStates + 1) := by rfl

theorem stepVal_lt (d : DFAInstance) (q a : ℕ) : d.stepVal q a < d.numStates + 1 := by
  rw [d.stepVal_eq]; exact Nat.mod_lt _ (Nat.succ_pos _)

@[simp] theorem toDFA_start (d : DFAInstance) :
    d.toDFA.start = ⟨d.start % (d.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by rfl

@[simp] theorem toDFA_step (d : DFAInstance) (q : Fin (d.numStates + 1)) (a : Fin d.alphaSize) :
    d.toDFA.step q a = ⟨d.stepVal q.val a.val, d.stepVal_lt q.val a.val⟩ := by rfl

theorem mem_toDFA_accept (d : DFAInstance) (q : Fin (d.numStates + 1)) :
    q ∈ d.toDFA.accept ↔ d.accept.getD q.val false = true := by rfl

/-- Executable state evaluation on a raw word of symbol indices. -/
def evalRaw (d : DFAInstance) (w : List ℕ) : ℕ :=
  w.foldl (fun q a => d.stepVal q a) (d.start % (d.numStates + 1))

/-- Executable acceptance test on a raw word of symbol indices. -/
def acceptsRaw (d : DFAInstance) (w : List ℕ) : Bool :=
  d.accept.getD (d.evalRaw w) false

theorem acceptsRaw_eq (d : DFAInstance) (w : List ℕ) :
    d.acceptsRaw w = d.accept.getD (d.evalRaw w) false := by rfl

/-- `evalRaw` agrees with `d.toDFA.eval` on words over `Fin d.alphaSize`. -/
theorem evalRaw_map_val (d : DFAInstance) (w : List (Fin d.alphaSize)) :
    d.evalRaw (w.map Fin.val) = (d.toDFA.eval w).val := by
  have haux : ∀ (q : Fin (d.numStates + 1)) (u : List (Fin d.alphaSize)),
      (u.map Fin.val).foldl (fun s a => d.stepVal s a) q.val = (d.toDFA.evalFrom q u).val := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (d.toDFA.step q a)
  exact haux d.toDFA.start w

/-- `acceptsRaw` decides membership in `d.language`. -/
theorem acceptsRaw_eq_true_iff (d : DFAInstance) (w : List (Fin d.alphaSize)) :
    d.acceptsRaw (w.map Fin.val) = true ↔ w ∈ d.language := by
  rw [acceptsRaw, evalRaw_map_val]
  rfl

/-- Complement a `DFAInstance` by flipping its acceptance bits across all `numStates + 1`
states. -/
@[expose] def complement (d : DFAInstance) : DFAInstance where
  alphaSize := d.alphaSize
  numStates := d.numStates
  start := d.start
  accept := (List.range (d.numStates + 1)).map fun q => !(d.accept.getD q false)
  trans := d.trans

/-- Complementing a `DFAInstance` complements its recognized language unconditionally. -/
theorem complement_language (d : DFAInstance) :
    d.complement.language = d.languageᶜ := by
  refine Set.ext fun (w : List (Fin d.alphaSize)) => ?_
  have h1 : w ∈ d.complement.language ↔ d.complement.acceptsRaw (w.map Fin.val) = true :=
    (d.complement.acceptsRaw_eq_true_iff w).symm
  have h2 : w ∈ d.language ↔ d.acceptsRaw (w.map Fin.val) = true :=
    (d.acceptsRaw_eq_true_iff w).symm
  have hev : d.complement.evalRaw (w.map Fin.val) = d.evalRaw (w.map Fin.val) := by rfl
  have hlt : d.evalRaw (w.map Fin.val) < d.numStates + 1 := by
    rw [evalRaw_map_val]
    exact (d.toDFA.eval w).isLt
  have hacc : d.complement.acceptsRaw (w.map Fin.val) = !(d.acceptsRaw (w.map Fin.val)) := by
    rw [acceptsRaw, acceptsRaw, hev]
    simp only [complement]
    rw [List.getD_eq_getElem _ false (by simp [hlt])]
    simp
  change w ∈ d.complement.language ↔ w ∉ d.language
  rw [h1, h2, hacc]
  cases d.acceptsRaw (w.map Fin.val) <;> simp

end DFAInstance

private abbrev dfaFieldsEnc :
    (ℕ × ℕ × ℕ × List Bool × List (List ℕ)) ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair encNat
        (encPair encBits (encList (encList encNat)))))

private def dfaToTuple (d : DFAInstance) : ℕ × ℕ × ℕ × List Bool × List (List ℕ) :=
  (d.alphaSize, d.numStates, d.start, d.accept, d.trans)

private theorem dfaToTuple_injective : Function.Injective dfaToTuple := by
  intro a b h
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  rcases b with ⟨b1, b2, b3, b4, b5⟩
  simp only [dfaToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical binary encoding of `DFAInstance` (with `alphaSize` and `numStates` in unary). -/
def encDFA : DFAInstance ↪ List Bool :=
  ⟨fun d => dfaFieldsEnc (dfaToTuple d), dfaFieldsEnc.injective.comp dfaToTuple_injective⟩

/-- `d.alphaSize` is bounded by the encoded bit-length of `d`. -/
theorem DFAInstance.alphaSize_le_encDFA (d : DFAInstance) :
    d.alphaSize ≤ (encDFA d).length := by
  have _ := d.alphaSize
  simp only [encDFA, dfaFieldsEnc, dfaToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- `d.numStates` is bounded by the encoded bit-length of `d`. -/
theorem DFAInstance.numStates_le_encDFA (d : DFAInstance) :
    d.numStates ≤ (encDFA d).length := by
  have _ := d.numStates
  simp only [encDFA, dfaFieldsEnc, dfaToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- Projection `DFAInstance.alphaSize` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_dfa_alphaSize :
    ComputableInPolyTime DFAInstance.alphaSize encDFA encUnary := by
  have h : ComputableInPolyTime dfaToTuple encDFA dfaFieldsEnc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.fst'

/-- Projection `DFAInstance.numStates` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_dfa_numStates :
    ComputableInPolyTime DFAInstance.numStates encDFA encUnary := by
  have h : ComputableInPolyTime dfaToTuple encDFA dfaFieldsEnc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.snd'.fst'

/-- Projection `DFAInstance.start` is polynomial-time in binary. -/
@[fun_prop]
theorem computableInPolyTime_dfa_start :
    ComputableInPolyTime DFAInstance.start encDFA encNat := by
  have h : ComputableInPolyTime dfaToTuple encDFA dfaFieldsEnc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.snd'.snd'.fst'

/-- Projection `DFAInstance.accept` is polynomial-time as a bitstring. -/
@[fun_prop]
theorem computableInPolyTime_dfa_accept :
    ComputableInPolyTime DFAInstance.accept encDFA encBits := by
  have h : ComputableInPolyTime dfaToTuple encDFA dfaFieldsEnc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.snd'.snd'.snd'.fst'

/-- Projection `DFAInstance.trans` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_dfa_trans :
    ComputableInPolyTime DFAInstance.trans encDFA (encList (encList encNat)) := by
  have h : ComputableInPolyTime dfaToTuple encDFA dfaFieldsEnc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.snd'.snd'.snd'.snd'

/-- Constructing a `DFAInstance` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_dfa_mk {γ : Type} {encIn : γ ↪ List Bool}
    {a q s : γ → ℕ} {acc : γ → List Bool} {tr : γ → List (List ℕ)}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hs : ComputableInPolyTime s encIn encNat)
    (hacc : ComputableInPolyTime acc encIn encBits)
    (htr : ComputableInPolyTime tr encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => DFAInstance.mk (a x) (q x) (s x) (acc x) (tr x))
      encIn encDFA := by
  have htup : ComputableInPolyTime (fun x => (a x, q x, s x, acc x, tr x)) encIn dfaFieldsEnc :=
    pairEnc ha (pairEnc hq (pairEnc hs (pairEnc hacc htr)))
  exact (ComputableInPolyTime.of_eq (f := fun t : ℕ × ℕ × ℕ × List Bool × List (List ℕ) =>
    DFAInstance.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun _ => rfl)).comp htup

/-- The subclass `FinDFA` of DFAs recognizing finite languages (`main.tex:173-174`). -/
abbrev FinDFA : Type :=
  {d : DFAInstance // d.language.Finite}

/-- The subclass `CofinDFA` of DFAs recognizing cofinite languages (`main.tex:184-185`). -/
abbrev CofinDFA : Type :=
  {d : DFAInstance // d.languageᶜ.Finite}

/-- Inherited binary encoding of `FinDFA` as a subclass of `DFA`. -/
def encFinDFA : FinDFA ↪ List Bool :=
  ⟨fun d => encDFA d.val, encDFA.injective.comp Subtype.val_injective⟩

/-- Inherited binary encoding of `CofinDFA` as a subclass of `DFA`. -/
def encCofinDFA : CofinDFA ↪ List Bool :=
  ⟨fun d => encDFA d.val, encDFA.injective.comp Subtype.val_injective⟩

/-- Coercing `FinDFA` to `DFAInstance` is polynomial-time (identity on bitstrings). -/
@[fun_prop]
theorem computableInPolyTime_finDFA_val :
    ComputableInPolyTime (Subtype.val : FinDFA → DFAInstance) encFinDFA encDFA :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Coercing `CofinDFA` to `DFAInstance` is polynomial-time (identity on bitstrings). -/
@[fun_prop]
theorem computableInPolyTime_cofinDFA_val :
    ComputableInPolyTime (Subtype.val : CofinDFA → DFAInstance) encCofinDFA encDFA :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Lifting a polynomial-time `DFAInstance`-valued function into `FinDFA` is polynomial-time. -/
theorem computableInPolyTime_finDFA_mk {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DFAInstance} (hf : ComputableInPolyTime f encIn encDFA)
    (hfin : ∀ x, (f x).language.Finite) :
    ComputableInPolyTime (fun x => (⟨f x, hfin x⟩ : FinDFA)) encIn encFinDFA := by
  obtain ⟨t, s, ht, hs, k, State, hfinS, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, State, hfinS, tm, htm⟩

/-- Lifting a polynomial-time `DFAInstance`-valued function into `CofinDFA` is polynomial-time. -/
theorem computableInPolyTime_cofinDFA_mk {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → DFAInstance} (hf : ComputableInPolyTime f encIn encDFA)
    (hcofin : ∀ x, (f x).languageᶜ.Finite) :
    ComputableInPolyTime (fun x => (⟨f x, hcofin x⟩ : CofinDFA)) encIn encCofinDFA := by
  obtain ⟨t, s, ht, hs, k, State, hfinS, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, State, hfinS, tm, htm⟩

/-! ### Concrete Encoded Acceptors: NFA -/

/-- A concrete finite-state nondeterministic finite automaton over `Fin alphaSize` with
`numStates` states (`Fin numStates`), bridging directly to Mathlib's `NFA`. -/
@[ext]
structure NFAInstance where
  /-- Cardinality `|Σ|` of the finite alphabet `Fin alphaSize`. -/
  alphaSize : ℕ
  /-- Number of states `|Q|` (the state set is `Fin numStates`). -/
  numStates : ℕ
  /-- Initial states. -/
  start : List ℕ
  /-- Accepting states. -/
  accept : List ℕ
  /-- Transitions `(q, a, q')` representing `q' ∈ δ(q, a)`. -/
  trans : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace NFAInstance

/-- The canonical Mathlib `NFA` over alphabet `Fin n.alphaSize` and states `Fin n.numStates`. -/
def toNFA (n : NFAInstance) : NFA (Fin n.alphaSize) (Fin n.numStates) where
  step q a := {q' : Fin n.numStates | (q.val, a.val, q'.val) ∈ n.trans}
  start := {q : Fin n.numStates | q.val ∈ n.start}
  accept := {q : Fin n.numStates | q.val ∈ n.accept}

/-- The language recognized by `n` via Mathlib's `NFA.accepts`. -/
def language (n : NFAInstance) : Set (List (Fin n.alphaSize)) :=
  n.toNFA.accepts

/-- Membership in `n.language` is acceptance by `n.toNFA`. -/
theorem mem_language_iff (n : NFAInstance) (w : List (Fin n.alphaSize)) :
    w ∈ n.language ↔ w ∈ n.toNFA.accepts := by rfl

theorem mem_toNFA_start (n : NFAInstance) (q : Fin n.numStates) :
    q ∈ n.toNFA.start ↔ q.val ∈ n.start := by rfl

theorem mem_toNFA_accept (n : NFAInstance) (q : Fin n.numStates) :
    q ∈ n.toNFA.accept ↔ q.val ∈ n.accept := by rfl

theorem mem_toNFA_step (n : NFAInstance) (q q' : Fin n.numStates) (a : Fin n.alphaSize) :
    q' ∈ n.toNFA.step q a ↔ (q.val, a.val, q'.val) ∈ n.trans := by rfl

end NFAInstance

private abbrev nfaFieldsEnc :
    (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair (encList encNat)
        (encPair (encList encNat)
          (encList (encPair encNat (encPair encNat encNat))))))

private def nfaToTuple (n : NFAInstance) : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ) :=
  (n.alphaSize, n.numStates, n.start, n.accept, n.trans)

private theorem nfaToTuple_injective : Function.Injective nfaToTuple := by
  intro a b h
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  rcases b with ⟨b1, b2, b3, b4, b5⟩
  simp only [nfaToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical binary encoding of `NFAInstance`. -/
def encNFA : NFAInstance ↪ List Bool :=
  ⟨fun n => nfaFieldsEnc (nfaToTuple n), nfaFieldsEnc.injective.comp nfaToTuple_injective⟩

/-- `n.alphaSize` is bounded by the encoded bit-length of `n`. -/
theorem NFAInstance.alphaSize_le_encNFA (n : NFAInstance) :
    n.alphaSize ≤ (encNFA n).length := by
  simp only [encNFA, nfaFieldsEnc, nfaToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- `n.numStates` is bounded by the encoded bit-length of `n`. -/
theorem NFAInstance.numStates_le_encNFA (n : NFAInstance) :
    n.numStates ≤ (encNFA n).length := by
  simp only [encNFA, nfaFieldsEnc, nfaToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- Projection `NFAInstance.alphaSize` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_nfa_alphaSize :
    ComputableInPolyTime NFAInstance.alphaSize encNFA encUnary :=
  (ComputableInPolyTime.of_eq (f := nfaToTuple) (fun _ => rfl)).fst'

/-- Projection `NFAInstance.numStates` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_nfa_numStates :
    ComputableInPolyTime NFAInstance.numStates encNFA encUnary :=
  (ComputableInPolyTime.of_eq (f := nfaToTuple) (fun _ => rfl)).snd'.fst'

/-- Projection `NFAInstance.start` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nfa_start :
    ComputableInPolyTime NFAInstance.start encNFA (encList encNat) :=
  (ComputableInPolyTime.of_eq (f := nfaToTuple) (fun _ => rfl)).snd'.snd'.fst'

/-- Projection `NFAInstance.accept` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nfa_accept :
    ComputableInPolyTime NFAInstance.accept encNFA (encList encNat) :=
  (ComputableInPolyTime.of_eq (f := nfaToTuple) (fun _ => rfl)).snd'.snd'.snd'.fst'

/-- Projection `NFAInstance.trans` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nfa_trans :
    ComputableInPolyTime NFAInstance.trans encNFA
      (encList (encPair encNat (encPair encNat encNat))) :=
  (ComputableInPolyTime.of_eq (f := nfaToTuple) (fun _ => rfl)).snd'.snd'.snd'.snd'

/-- Constructing an `NFAInstance` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nfa_mk {γ : Type} {encIn : γ ↪ List Bool}
    {a q : γ → ℕ} {st acc : γ → List ℕ} {tr : γ → List (ℕ × ℕ × ℕ)}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hst : ComputableInPolyTime st encIn (encList encNat))
    (hacc : ComputableInPolyTime acc encIn (encList encNat))
    (htr : ComputableInPolyTime tr encIn (encList (encPair encNat (encPair encNat encNat)))) :
    ComputableInPolyTime (fun x => NFAInstance.mk (a x) (q x) (st x) (acc x) (tr x))
      encIn encNFA := by
  have htup : ComputableInPolyTime (fun x => (a x, q x, st x, acc x, tr x)) encIn nfaFieldsEnc :=
    pairEnc ha (pairEnc hq (pairEnc hst (pairEnc hacc htr)))
  exact (ComputableInPolyTime.of_eq
    (f := fun t : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ) =>
      NFAInstance.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun _ => rfl)).comp htup

/-! ### Concrete Encoded Acceptors: CFG -/

/-- A concrete context-free grammar over terminals `Fin alphaSize` and nonterminals
`Fin (numNT + 1)`. Each right-hand-side symbol `(false, a)` denotes terminal `a` and
`(true, B)` denotes nonterminal `B`. -/
@[ext]
structure CFGInstance where
  /-- Cardinality `|Σ|` of the terminal alphabet `Fin alphaSize`. -/
  alphaSize : ℕ
  /-- Number of nonterminals minus one (`NT = Fin (numNT + 1)`). -/
  numNT : ℕ
  /-- Start nonterminal index (taken modulo `numNT + 1`). -/
  initial : ℕ
  /-- Production rules `(A, rhs)` where `(false, a)` is terminal `a` and `(true, B)` is
  nonterminal `B`. -/
  rules : List (ℕ × List (Bool × ℕ))
  deriving DecidableEq, Repr, Inhabited

namespace CFGInstance

/-- Convert a raw symbol `(isNT, idx)` into a Mathlib `Symbol`, returning `none` if out of
bounds. -/
def decodeSymbol (a m : ℕ) : Bool × ℕ → Option (Symbol (Fin a) (Fin (m + 1)))
  | (false, t) => if h : t < a then some (.terminal ⟨t, h⟩) else none
  | (true, nt) => if h : nt < m + 1 then some (.nonterminal ⟨nt, h⟩) else none

/-- Convert a raw RHS list into a Mathlib symbol list, returning `none` if any symbol is out of
bounds. -/
def decodeRHS (a m : ℕ) : List (Bool × ℕ) → Option (List (Symbol (Fin a) (Fin (m + 1))))
  | [] => some []
  | s :: rest =>
    match decodeSymbol a m s, decodeRHS a m rest with
    | some sym, some syms => some (sym :: syms)
    | _, _ => none

/-- Convert a raw production rule `(lhs, rhs)` into a Mathlib `ContextFreeRule`. -/
def decodeRule (a m : ℕ) (r : ℕ × List (Bool × ℕ)) :
    Option (ContextFreeRule (Fin a) (Fin (m + 1))) :=
  if h : r.1 < m + 1 then
    match decodeRHS a m r.2 with
    | some rhs => some ⟨⟨r.1, h⟩, rhs⟩
    | none => none
  else none

/-- The canonical Mathlib `ContextFreeGrammar` associated with `g`. -/
@[expose] def toCFG (g : CFGInstance) : ContextFreeGrammar (Fin g.alphaSize) where
  NT := Fin (g.numNT + 1)
  initial := ⟨g.initial % (g.numNT + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  rules := (g.rules.filterMap (decodeRule g.alphaSize g.numNT)).toFinset

/-- The language recognized by `g` via Mathlib's `ContextFreeGrammar.language`. -/
def language (g : CFGInstance) : Set (List (Fin g.alphaSize)) :=
  g.toCFG.language

/-- Membership in `g.language` is membership in `g.toCFG.language`. -/
theorem mem_language_iff (g : CFGInstance) (w : List (Fin g.alphaSize)) :
    w ∈ g.language ↔ w ∈ g.toCFG.language := by rfl

@[simp] theorem toCFG_initial (g : CFGInstance) :
    g.toCFG.initial = ⟨g.initial % (g.numNT + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by rfl

/-- Encode a Mathlib `Symbol` back into a raw `(Bool × ℕ)` pair. -/
def encodeSymbol {a m : ℕ} : Symbol (Fin a) (Fin (m + 1)) → Bool × ℕ
  | .terminal t => (false, t.val)
  | .nonterminal nt => (true, nt.val)

@[simp] theorem encodeSymbol_terminal {a m : ℕ} (t : Fin a) :
    encodeSymbol (m := m) (.terminal t) = (false, t.val) := by
  rfl

@[simp] theorem encodeSymbol_nonterminal {a m : ℕ} (nt : Fin (m + 1)) :
    encodeSymbol (a := a) (.nonterminal nt) = (true, nt.val) := by
  rfl

@[simp] theorem decodeSymbol_false (a m t : ℕ) :
    decodeSymbol a m (false, t) = if h : t < a then some (.terminal ⟨t, h⟩) else none := by
  rfl

@[simp] theorem decodeSymbol_true (a m nt : ℕ) :
    decodeSymbol a m (true, nt) = if h : nt < m + 1 then some (.nonterminal ⟨nt, h⟩) else none := by
  rfl

@[simp] theorem decodeRHS_nil (a m : ℕ) : decodeRHS a m [] = some [] := by
  rfl

@[simp] theorem decodeRHS_cons (a m : ℕ) (s : Bool × ℕ) (rest : List (Bool × ℕ)) :
    decodeRHS a m (s :: rest) =
      match decodeSymbol a m s, decodeRHS a m rest with
      | some sym, some syms => some (sym :: syms)
      | _, _ => none := by
  rfl

theorem decodeRule_eq (a m : ℕ) (r : ℕ × List (Bool × ℕ)) :
    decodeRule a m r =
      if h : r.1 < m + 1 then
        match decodeRHS a m r.2 with
        | some rhs => some ⟨⟨r.1, h⟩, rhs⟩
        | none => none
      else none := by
  rfl

/-- Decoding an encoded symbol recovers it identically. -/
theorem decodeSymbol_encodeSymbol {a m : ℕ} (s : Symbol (Fin a) (Fin (m + 1))) :
    decodeSymbol a m (encodeSymbol s) = some s := by
  cases s with
  | terminal t => simp [encodeSymbol, decodeSymbol, t.isLt]
  | nonterminal nt => simp [encodeSymbol, decodeSymbol, nt.isLt]

/-- Decoding an encoded RHS list recovers it identically. -/
theorem decodeRHS_map_encodeSymbol {a m : ℕ} (rhs : List (Symbol (Fin a) (Fin (m + 1)))) :
    decodeRHS a m (rhs.map encodeSymbol) = some rhs := by
  induction rhs with
  | nil => rfl
  | cons s rest ih => simp [decodeSymbol_encodeSymbol, ih]

/-- Characterize `decodeRHS a m l = some rhs`. -/
theorem decodeRHS_eq_some_iff {a m : ℕ} {l : List (Bool × ℕ)}
    {rhs : List (Symbol (Fin a) (Fin (m + 1)))} :
    decodeRHS a m l = some rhs ↔ l = rhs.map encodeSymbol := by
  constructor
  · induction l generalizing rhs with
    | nil =>
      intro h
      simp only [decodeRHS, Option.some.injEq] at h
      subst h
      rfl
    | cons s rest ih =>
      intro h
      simp only [decodeRHS] at h
      cases hs : decodeSymbol a m s with
      | none => simp [hs] at h
      | some sym =>
        cases hr : decodeRHS a m rest with
        | none => simp [hs, hr] at h
        | some syms =>
          simp only [hs, hr, Option.some.injEq] at h
          subst h
          rw [List.map_cons, ← ih hr]
          congr 1
          rcases s with ⟨b, idx⟩
          cases b <;> simp only [decodeSymbol] at hs
          · split_ifs at hs with hlt
            obtain rfl := Option.some.inj hs
            rfl
          · split_ifs at hs with hlt
            obtain rfl := Option.some.inj hs
            rfl
  · rintro rfl
    exact decodeRHS_map_encodeSymbol rhs

/-- Characterize `decodeRule a m r = some cr`. -/
theorem decodeRule_eq_some_iff {a m : ℕ} {r : ℕ × List (Bool × ℕ)}
    {cr : ContextFreeRule (Fin a) (Fin (m + 1))} :
    decodeRule a m r = some cr ↔ r = (cr.input.val, cr.output.map encodeSymbol) := by
  constructor
  · intro h
    rw [decodeRule_eq] at h
    split_ifs at h with hlt
    cases hr : decodeRHS a m r.2 with
    | none => simp [hr] at h
    | some rhs =>
      simp only [hr, Option.some.injEq] at h
      subst h
      exact Prod.ext rfl (by simpa using (decodeRHS_eq_some_iff.mp hr))
  · rintro rfl
    rw [decodeRule_eq]
    simp [cr.input.isLt, decodeRHS_map_encodeSymbol]

/-- Characterize rule membership in `g.toCFG.rules`. -/
theorem mem_toCFG_rules_iff (g : CFGInstance)
    {r : ContextFreeRule (Fin g.alphaSize) (Fin (g.numNT + 1))} :
    r ∈ g.toCFG.rules ↔ (r.input.val, r.output.map encodeSymbol) ∈ g.rules := by
  change r ∈ (g.rules.filterMap (decodeRule g.alphaSize g.numNT)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨lhs, rhs⟩, hmem, hdec⟩
    simp only [decodeRule] at hdec
    split_ifs at hdec with hlt
    cases hr : decodeRHS g.alphaSize g.numNT rhs with
    | none => simp [hr] at hdec
    | some syms =>
      simp only [hr, Option.some.injEq] at hdec
      subst hdec
      rw [decodeRHS_eq_some_iff.mp hr] at hmem
      exact hmem
  · intro hmem
    refine ⟨(r.input.val, r.output.map encodeSymbol), hmem, ?_⟩
    simp [decodeRule, r.input.isLt, decodeRHS_map_encodeSymbol]

end CFGInstance

private abbrev cfgFieldsEnc :
    (ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ))) ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair encNat
        (encList (encPair encNat (encList (encPair encBool encNat))))))

private def cfgToTuple (g : CFGInstance) : ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ)) :=
  (g.alphaSize, g.numNT, g.initial, g.rules)

private theorem cfgToTuple_injective : Function.Injective cfgToTuple := by
  intro a b h
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [cfgToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical binary encoding of `CFGInstance`. -/
def encCFG : CFGInstance ↪ List Bool :=
  ⟨fun g => cfgFieldsEnc (cfgToTuple g), cfgFieldsEnc.injective.comp cfgToTuple_injective⟩

/-- `g.alphaSize` is bounded by the encoded bit-length of `g`. -/
theorem CFGInstance.alphaSize_le_encCFG (g : CFGInstance) :
    g.alphaSize ≤ (encCFG g).length := by
  simp only [encCFG, cfgFieldsEnc, cfgToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- `g.numNT` is bounded by the encoded bit-length of `g`. -/
theorem CFGInstance.numNT_le_encCFG (g : CFGInstance) :
    g.numNT ≤ (encCFG g).length := by
  simp only [encCFG, cfgFieldsEnc, cfgToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- Projection `CFGInstance.alphaSize` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_cfg_alphaSize :
    ComputableInPolyTime CFGInstance.alphaSize encCFG encUnary :=
  (ComputableInPolyTime.of_eq (f := cfgToTuple) (fun _ => rfl)).fst'

/-- Projection `CFGInstance.numNT` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_cfg_numNT :
    ComputableInPolyTime CFGInstance.numNT encCFG encUnary :=
  (ComputableInPolyTime.of_eq (f := cfgToTuple) (fun _ => rfl)).snd'.fst'

/-- Projection `CFGInstance.initial` is polynomial-time in binary. -/
@[fun_prop]
theorem computableInPolyTime_cfg_initial :
    ComputableInPolyTime CFGInstance.initial encCFG encNat :=
  (ComputableInPolyTime.of_eq (f := cfgToTuple) (fun _ => rfl)).snd'.snd'.fst'

/-- Projection `CFGInstance.rules` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_cfg_rules :
    ComputableInPolyTime CFGInstance.rules encCFG
      (encList (encPair encNat (encList (encPair encBool encNat)))) :=
  (ComputableInPolyTime.of_eq (f := cfgToTuple) (fun _ => rfl)).snd'.snd'.snd'

/-- Constructing a `CFGInstance` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_cfg_mk {γ : Type} {encIn : γ ↪ List Bool}
    {a m init : γ → ℕ} {rs : γ → List (ℕ × List (Bool × ℕ))}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encNat)
    (hrs : ComputableInPolyTime rs encIn
      (encList (encPair encNat (encList (encPair encBool encNat))))) :
    ComputableInPolyTime (fun x => CFGInstance.mk (a x) (m x) (init x) (rs x)) encIn encCFG := by
  have htup : ComputableInPolyTime (fun x => (a x, m x, init x, rs x)) encIn cfgFieldsEnc :=
    pairEnc ha (pairEnc hm (pairEnc hinit hrs))
  exact (ComputableInPolyTime.of_eq
    (f := fun t : ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ)) =>
      CFGInstance.mk t.1 t.2.1 t.2.2.1 t.2.2.2) (fun _ => rfl)).comp htup

/-! ### Concrete Encoded Acceptors: `k`-SLT and `k`-SPT -/

/-- A `k`-strictly locally testable (`k-SLT`) language acceptor `(S, I, E)` over `Fin alphaSize`
(`main.tex:339-346`). -/
@[ext]
structure SLTInstance where
  /-- Cardinality `|Σ|` of the finite alphabet `Fin alphaSize`. -/
  alphaSize : ℕ
  /-- Permitted prefixes `S ⊆ Σ^{k-1}`. -/
  startSet : List (List ℕ)
  /-- Permitted interior `k`-factors `I ⊆ Σ^k`. -/
  interiorSet : List (List ℕ)
  /-- Permitted suffixes `E ⊆ Σ^{k-1}`. -/
  endSet : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace SLTInstance

/-- The `k`-SLT language denoted by `(S, I, E)`: strings `w` of length at least `k - 1` whose
length-`(k - 1)` prefix lies in `S`, length-`(k - 1)` suffix lies in `E`, and every contiguous
length-`k` substring lies in `I` (`main.tex:342-344`). -/
def language (k : ℕ) (s : SLTInstance) : Set (List (Fin s.alphaSize)) :=
  {w : List (Fin s.alphaSize) |
    k - 1 ≤ w.length ∧
    (w.take (k - 1)).map Fin.val ∈ s.startSet ∧
    (w.drop (w.length - (k - 1))).map Fin.val ∈ s.endSet ∧
    ∀ i, i + k ≤ w.length → ((w.drop i).take k).map Fin.val ∈ s.interiorSet}

theorem mem_language_iff (k : ℕ) (s : SLTInstance) (w : List (Fin s.alphaSize)) :
    w ∈ s.language k ↔
      k - 1 ≤ w.length ∧
      (w.take (k - 1)).map Fin.val ∈ s.startSet ∧
      (w.drop (w.length - (k - 1))).map Fin.val ∈ s.endSet ∧
      ∀ i, i + k ≤ w.length → ((w.drop i).take k).map Fin.val ∈ s.interiorSet := by rfl

end SLTInstance

private abbrev sltFieldsEnc :
    (ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encPair encUnary
    (encPair (encList (encList encNat))
      (encPair (encList (encList encNat)) (encList (encList encNat))))

private def sltToTuple (s : SLTInstance) : ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  (s.alphaSize, s.startSet, s.interiorSet, s.endSet)

private theorem sltToTuple_injective : Function.Injective sltToTuple := by
  intro a b h
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [sltToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical binary encoding of `SLTInstance`. -/
def encSLT : SLTInstance ↪ List Bool :=
  ⟨fun s => sltFieldsEnc (sltToTuple s), sltFieldsEnc.injective.comp sltToTuple_injective⟩

/-- `s.alphaSize` is bounded by the encoded bit-length of `s`. -/
theorem SLTInstance.alphaSize_le_encSLT (s : SLTInstance) :
    s.alphaSize ≤ (encSLT s).length := by
  have _ := s.alphaSize
  simp only [encSLT, sltFieldsEnc, sltToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- Projection `SLTInstance.alphaSize` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_slt_alphaSize :
    ComputableInPolyTime SLTInstance.alphaSize encSLT encUnary :=
  (ComputableInPolyTime.of_eq (f := sltToTuple) (fun _ => rfl)).fst'

/-- Projection `SLTInstance.startSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_slt_startSet :
    ComputableInPolyTime SLTInstance.startSet encSLT (encList (encList encNat)) :=
  (ComputableInPolyTime.of_eq (f := sltToTuple) (fun _ => rfl)).snd'.fst'

/-- Projection `SLTInstance.interiorSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_slt_interiorSet :
    ComputableInPolyTime SLTInstance.interiorSet encSLT (encList (encList encNat)) :=
  (ComputableInPolyTime.of_eq (f := sltToTuple) (fun _ => rfl)).snd'.snd'.fst'

/-- Projection `SLTInstance.endSet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_slt_endSet :
    ComputableInPolyTime SLTInstance.endSet encSLT (encList (encList encNat)) :=
  (ComputableInPolyTime.of_eq (f := sltToTuple) (fun _ => rfl)).snd'.snd'.snd'

/-- Constructing an `SLTInstance` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_slt_mk {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → ℕ} {st int ed : γ → List (List ℕ)}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hst : ComputableInPolyTime st encIn (encList (encList encNat)))
    (hint : ComputableInPolyTime int encIn (encList (encList encNat)))
    (hed : ComputableInPolyTime ed encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => SLTInstance.mk (a x) (st x) (int x) (ed x)) encIn encSLT := by
  have htup : ComputableInPolyTime (fun x => (a x, st x, int x, ed x)) encIn sltFieldsEnc :=
    pairEnc ha (pairEnc hst (pairEnc hint hed))
  exact (ComputableInPolyTime.of_eq
    (f := fun t : ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ) =>
      SLTInstance.mk t.1 t.2.1 t.2.2.1 t.2.2.2) (fun _ => rfl)).comp htup

/-- A `k`-strictly piecewise testable (`k-SPT`) language acceptor given by a finite set of
forbidden subsequences `F ⊆ Σ^{\le k}` over `Fin alphaSize` (`main.tex:414-418`). -/
@[ext]
structure SPTInstance where
  /-- Cardinality `|Σ|` of the finite alphabet `Fin alphaSize`. -/
  alphaSize : ℕ
  /-- List of forbidden subsequences (entries of length `≤ k` constrain the `k-SPT` language). -/
  forbidden : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace SPTInstance

/-- The `k`-SPT language `{w | ∀ u ∈ F, |u| ≤ k → ¬ (u <+ w)}` (`main.tex:416`). -/
def language (k : ℕ) (s : SPTInstance) : Set (List (Fin s.alphaSize)) :=
  {w : List (Fin s.alphaSize) | ∀ u ∈ s.forbidden, u.length ≤ k → ¬ u.Sublist (w.map Fin.val)}

theorem mem_language_iff (k : ℕ) (s : SPTInstance) (w : List (Fin s.alphaSize)) :
    w ∈ s.language k ↔ ∀ u ∈ s.forbidden, u.length ≤ k → ¬ u.Sublist (w.map Fin.val) := by rfl

/-- Every `k`-SPT language is downward closed under subsequences (`main.tex:420`). -/
theorem language_downwardClosed (k : ℕ) (s : SPTInstance) {u w : List (Fin s.alphaSize)}
    (hw : w ∈ s.language k) (huw : u.Sublist w) : u ∈ s.language k := by
  have _ := s.forbidden
  exact fun f hf hlen hfu => hw f hf hlen (hfu.trans (huw.map Fin.val))

end SPTInstance

private abbrev sptFieldsEnc : (ℕ × List (List ℕ)) ↪ List Bool :=
  encPair encUnary (encList (encList encNat))

private def sptToTuple (s : SPTInstance) : ℕ × List (List ℕ) :=
  (s.alphaSize, s.forbidden)

private theorem sptToTuple_injective : Function.Injective sptToTuple := by
  intro a b h
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [sptToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

/-- Canonical binary encoding of `SPTInstance`. -/
def encSPT : SPTInstance ↪ List Bool :=
  ⟨fun s => sptFieldsEnc (sptToTuple s), sptFieldsEnc.injective.comp sptToTuple_injective⟩

/-- `s.alphaSize` is bounded by the encoded bit-length of `s`. -/
theorem SPTInstance.alphaSize_le_encSPT (s : SPTInstance) :
    s.alphaSize ≤ (encSPT s).length := by
  have _ := s.alphaSize
  simp only [encSPT, sptFieldsEnc, sptToTuple, Function.Embedding.coeFn_mk, length_encPair,
    encUnary_apply, List.length_replicate]
  omega

/-- Projection `SPTInstance.alphaSize` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_spt_alphaSize :
    ComputableInPolyTime SPTInstance.alphaSize encSPT encUnary :=
  (ComputableInPolyTime.of_eq (f := sptToTuple) (fun _ => rfl)).fst'

/-- Projection `SPTInstance.forbidden` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_spt_forbidden :
    ComputableInPolyTime SPTInstance.forbidden encSPT (encList (encList encNat)) :=
  (ComputableInPolyTime.of_eq (f := sptToTuple) (fun _ => rfl)).snd'

/-- Constructing an `SPTInstance` from polynomial-time fields is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_spt_mk {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → ℕ} {forb : γ → List (List ℕ)}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hforb : ComputableInPolyTime forb encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => SPTInstance.mk (a x) (forb x)) encIn encSPT := by
  have htup : ComputableInPolyTime (fun x => (a x, forb x)) encIn sptFieldsEnc :=
    pairEnc ha hforb
  exact (ComputableInPolyTime.of_eq
    (f := fun t : ℕ × List (List ℕ) => SPTInstance.mk t.1 t.2) (fun _ => rfl)).comp htup

/-! ### Decision Problem Sets across All Acceptor Classes -/

/-- Pangram problem for `DFA`: `L(d) ∩ P_Σ ≠ ∅`. -/
def DFAPangram : Set DFAInstance :=
  {d | (d.language ∩ pangramLanguage (Fin d.alphaSize)).Nonempty}

/-- Perfect pangram problem for `DFA`: `L(d) ∩ E_Σ ≠ ∅`. -/
def DFAPerfectPangram : Set DFAInstance :=
  {d | (d.language ∩ perfectPangramLanguage (Fin d.alphaSize)).Nonempty}

/-- Pangram problem for `FinDFA`. -/
def FinDFAPangram : Set FinDFA :=
  {d | d.val ∈ DFAPangram}

/-- Perfect pangram problem for `FinDFA`. -/
def FinDFAPerfectPangram : Set FinDFA :=
  {d | d.val ∈ DFAPerfectPangram}

/-- Pangram problem for `CofinDFA`. -/
def CofinDFAPangram : Set CofinDFA :=
  {d | d.val ∈ DFAPangram}

/-- Perfect pangram problem for `CofinDFA`. -/
def CofinDFAPerfectPangram : Set CofinDFA :=
  {d | d.val ∈ DFAPerfectPangram}

/-- Pangram problem for `NFA`: `L(n) ∩ P_Σ ≠ ∅`. -/
def NFAPangram : Set NFAInstance :=
  {n | (n.language ∩ pangramLanguage (Fin n.alphaSize)).Nonempty}

/-- Perfect pangram problem for `NFA`: `L(n) ∩ E_Σ ≠ ∅`. -/
def NFAPerfectPangram : Set NFAInstance :=
  {n | (n.language ∩ perfectPangramLanguage (Fin n.alphaSize)).Nonempty}

/-- Pangram problem for `CFG`: `L(g) ∩ P_Σ ≠ ∅`. -/
def CFGPangram : Set CFGInstance :=
  {g | (g.language ∩ pangramLanguage (Fin g.alphaSize)).Nonempty}

/-- Perfect pangram problem for `CFG`: `L(g) ∩ E_Σ ≠ ∅`. -/
def CFGPerfectPangram : Set CFGInstance :=
  {g | (g.language ∩ perfectPangramLanguage (Fin g.alphaSize)).Nonempty}

/-- Pangram-cover problem for `DFA`: `P_Σ ⊆ L(d)`. -/
def DFAPangramCover : Set DFAInstance :=
  {d | pangramLanguage (Fin d.alphaSize) ⊆ d.language}

/-- Perfect pangram-cover problem for `DFA`: `E_Σ ⊆ L(d)`. -/
def DFAPerfectPangramCover : Set DFAInstance :=
  {d | perfectPangramLanguage (Fin d.alphaSize) ⊆ d.language}

/-- Perfect pangram-cover problem for `FinDFA`: `E_Σ ⊆ L(d)`. -/
def FinDFAPerfectPangramCover : Set FinDFA :=
  {d | d.val ∈ DFAPerfectPangramCover}

/-- Pangram-cover problem for `CofinDFA`: `P_Σ ⊆ L(d)`. -/
def CofinDFAPangramCover : Set CofinDFA :=
  {d | d.val ∈ DFAPangramCover}

/-- Perfect pangram-cover problem for `CofinDFA`: `E_Σ ⊆ L(d)`. -/
def CofinDFAPerfectPangramCover : Set CofinDFA :=
  {d | d.val ∈ DFAPerfectPangramCover}

/-- Pangram-cover problem for `NFA`: `P_Σ ⊆ L(n)`. -/
def NFAPangramCover : Set NFAInstance :=
  {n | pangramLanguage (Fin n.alphaSize) ⊆ n.language}

/-- Perfect pangram-cover problem for `NFA`: `E_Σ ⊆ L(n)`. -/
def NFAPerfectPangramCover : Set NFAInstance :=
  {n | perfectPangramLanguage (Fin n.alphaSize) ⊆ n.language}

/-- Universality problem for `NFA`: `L(n) = Σ*`. -/
def NFAUniversality : Set NFAInstance :=
  {n | n.language = Set.univ}

/-- Pangram-cover problem for `CFG`: `P_Σ ⊆ L(g)`. -/
def CFGPangramCover : Set CFGInstance :=
  {g | pangramLanguage (Fin g.alphaSize) ⊆ g.language}

/-- Perfect pangram-cover problem for `CFG`: `E_Σ ⊆ L(g)`. -/
def CFGPerfectPangramCover : Set CFGInstance :=
  {g | perfectPangramLanguage (Fin g.alphaSize) ⊆ g.language}

/-- Universality problem for `CFG`: `L(g) = Σ*`. -/
def CFGUniversality : Set CFGInstance :=
  {g | g.language = Set.univ}

/-- Pangram problem for `k-SLT`: `L_k(s) ∩ P_Σ ≠ ∅`. -/
def SLTPangram (k : ℕ) : Set SLTInstance :=
  {s | (s.language k ∩ pangramLanguage (Fin s.alphaSize)).Nonempty}

/-- Perfect pangram problem for `k-SLT`: `L_k(s) ∩ E_Σ ≠ ∅`. -/
def SLTPerfectPangram (k : ℕ) : Set SLTInstance :=
  {s | (s.language k ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty}

/-- Pangram problem for `k-SPT`: `L_k(s) ∩ P_Σ ≠ ∅`. -/
def SPTPangram (k : ℕ) : Set SPTInstance :=
  {s | (s.language k ∩ pangramLanguage (Fin s.alphaSize)).Nonempty}

/-- Perfect pangram problem for `k-SPT`: `L_k(s) ∩ E_Σ ≠ ∅`. -/
def SPTPerfectPangram (k : ℕ) : Set SPTInstance :=
  {s | (s.language k ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty}

/-- Always-pangram problem for `CFG`: `L(g) ⊆ P_Σ`. -/
def CFGAlwaysPangram : Set CFGInstance :=
  {g | g.language ⊆ pangramLanguage (Fin g.alphaSize)}

/-- Always-perfect-pangram problem for `CFG`: `L(g) ⊆ E_Σ`. -/
def CFGAlwaysPerfectPangram : Set CFGInstance :=
  {g | g.language ⊆ perfectPangramLanguage (Fin g.alphaSize)}

/-- Always-pangram problem for `NFA`: `L(n) ⊆ P_Σ`. -/
def NFAAlwaysPangram : Set NFAInstance :=
  {n | n.language ⊆ pangramLanguage (Fin n.alphaSize)}

/-- Always-perfect-pangram problem for `NFA`: `L(n) ⊆ E_Σ`. -/
def NFAAlwaysPerfectPangram : Set NFAInstance :=
  {n | n.language ⊆ perfectPangramLanguage (Fin n.alphaSize)}

/-- Always-pangram problem for `DFA`: `L(d) ⊆ P_Σ`. -/
def DFAAlwaysPangram : Set DFAInstance :=
  {d | d.language ⊆ pangramLanguage (Fin d.alphaSize)}

/-- Always-perfect-pangram problem for `DFA`: `L(d) ⊆ E_Σ`. -/
def DFAAlwaysPerfectPangram : Set DFAInstance :=
  {d | d.language ⊆ perfectPangramLanguage (Fin d.alphaSize)}

/-- Always-pangram problem for `FinDFA`: `L(d) ⊆ P_Σ`. -/
def FinDFAAlwaysPangram : Set FinDFA :=
  {d | d.val ∈ DFAAlwaysPangram}

/-- Always-perfect-pangram problem for `FinDFA`: `L(d) ⊆ E_Σ`. -/
def FinDFAAlwaysPerfectPangram : Set FinDFA :=
  {d | d.val ∈ DFAAlwaysPerfectPangram}

/-- Always-pangram problem for `k-SLT`: `L_k(s) ⊆ P_Σ`. -/
def SLTAlwaysPangram (k : ℕ) : Set SLTInstance :=
  {s | s.language k ⊆ pangramLanguage (Fin s.alphaSize)}

/-- Always-perfect-pangram problem for `k-SLT`: `L_k(s) ⊆ E_Σ`. -/
def SLTAlwaysPerfectPangram (k : ℕ) : Set SLTInstance :=
  {s | s.language k ⊆ perfectPangramLanguage (Fin s.alphaSize)}

theorem mem_dfaPangram_iff {d : DFAInstance} :
    d ∈ DFAPangram ↔ (d.language ∩ pangramLanguage (Fin d.alphaSize)).Nonempty := by rfl
theorem mem_dfaPerfectPangram_iff {d : DFAInstance} :
    d ∈ DFAPerfectPangram ↔ (d.language ∩ perfectPangramLanguage (Fin d.alphaSize)).Nonempty := by
  rfl
theorem mem_finDFAPangram_iff {d : FinDFA} :
    d ∈ FinDFAPangram ↔ d.val ∈ DFAPangram := by rfl
theorem mem_finDFAPerfectPangram_iff {d : FinDFA} :
    d ∈ FinDFAPerfectPangram ↔ d.val ∈ DFAPerfectPangram := by rfl
theorem mem_cofinDFAPangram_iff {d : CofinDFA} :
    d ∈ CofinDFAPangram ↔ d.val ∈ DFAPangram := by rfl
theorem mem_cofinDFAPerfectPangram_iff {d : CofinDFA} :
    d ∈ CofinDFAPerfectPangram ↔ d.val ∈ DFAPerfectPangram := by rfl
theorem mem_nfaPangram_iff {n : NFAInstance} :
    n ∈ NFAPangram ↔ (n.language ∩ pangramLanguage (Fin n.alphaSize)).Nonempty := by rfl
theorem mem_nfaPerfectPangram_iff {n : NFAInstance} :
    n ∈ NFAPerfectPangram ↔ (n.language ∩ perfectPangramLanguage (Fin n.alphaSize)).Nonempty := by
  rfl
theorem mem_cfgPangram_iff {g : CFGInstance} :
    g ∈ CFGPangram ↔ (g.language ∩ pangramLanguage (Fin g.alphaSize)).Nonempty := by rfl
theorem mem_cfgPerfectPangram_iff {g : CFGInstance} :
    g ∈ CFGPerfectPangram ↔ (g.language ∩ perfectPangramLanguage (Fin g.alphaSize)).Nonempty := by
  rfl
theorem mem_dfaPangramCover_iff {d : DFAInstance} :
    d ∈ DFAPangramCover ↔ pangramLanguage (Fin d.alphaSize) ⊆ d.language := by rfl
theorem mem_dfaPerfectPangramCover_iff {d : DFAInstance} :
    d ∈ DFAPerfectPangramCover ↔ perfectPangramLanguage (Fin d.alphaSize) ⊆ d.language := by rfl
theorem mem_finDFAPerfectPangramCover_iff {d : FinDFA} :
    d ∈ FinDFAPerfectPangramCover ↔ d.val ∈ DFAPerfectPangramCover := by rfl
theorem mem_cofinDFAPangramCover_iff {d : CofinDFA} :
    d ∈ CofinDFAPangramCover ↔ d.val ∈ DFAPangramCover := by rfl
theorem mem_cofinDFAPerfectPangramCover_iff {d : CofinDFA} :
    d ∈ CofinDFAPerfectPangramCover ↔ d.val ∈ DFAPerfectPangramCover := by rfl
theorem mem_nfaPangramCover_iff {n : NFAInstance} :
    n ∈ NFAPangramCover ↔ pangramLanguage (Fin n.alphaSize) ⊆ n.language := by rfl
theorem mem_nfaPerfectPangramCover_iff {n : NFAInstance} :
    n ∈ NFAPerfectPangramCover ↔ perfectPangramLanguage (Fin n.alphaSize) ⊆ n.language := by rfl
theorem mem_nfaUniversality_iff {n : NFAInstance} :
    n ∈ NFAUniversality ↔ n.language = Set.univ := by rfl
theorem mem_cfgPangramCover_iff {g : CFGInstance} :
    g ∈ CFGPangramCover ↔ pangramLanguage (Fin g.alphaSize) ⊆ g.language := by rfl
theorem mem_cfgPerfectPangramCover_iff {g : CFGInstance} :
    g ∈ CFGPerfectPangramCover ↔ perfectPangramLanguage (Fin g.alphaSize) ⊆ g.language := by rfl
theorem mem_cfgUniversality_iff {g : CFGInstance} :
    g ∈ CFGUniversality ↔ g.language = Set.univ := by rfl
theorem mem_sltPangram_iff {k : ℕ} {s : SLTInstance} :
    s ∈ SLTPangram k ↔ (s.language k ∩ pangramLanguage (Fin s.alphaSize)).Nonempty := by rfl
theorem mem_sltPerfectPangram_iff {k : ℕ} {s : SLTInstance} :
    s ∈ SLTPerfectPangram k ↔
      (s.language k ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty := by rfl
theorem mem_sptPangram_iff {k : ℕ} {s : SPTInstance} :
    s ∈ SPTPangram k ↔ (s.language k ∩ pangramLanguage (Fin s.alphaSize)).Nonempty := by rfl
theorem mem_sptPerfectPangram_iff {k : ℕ} {s : SPTInstance} :
    s ∈ SPTPerfectPangram k ↔
      (s.language k ∩ perfectPangramLanguage (Fin s.alphaSize)).Nonempty := by rfl
theorem mem_cfgAlwaysPangram_iff {g : CFGInstance} :
    g ∈ CFGAlwaysPangram ↔ g.language ⊆ pangramLanguage (Fin g.alphaSize) := by rfl
theorem mem_cfgAlwaysPerfectPangram_iff {g : CFGInstance} :
    g ∈ CFGAlwaysPerfectPangram ↔ g.language ⊆ perfectPangramLanguage (Fin g.alphaSize) := by rfl
theorem mem_nfaAlwaysPangram_iff {n : NFAInstance} :
    n ∈ NFAAlwaysPangram ↔ n.language ⊆ pangramLanguage (Fin n.alphaSize) := by rfl
theorem mem_nfaAlwaysPerfectPangram_iff {n : NFAInstance} :
    n ∈ NFAAlwaysPerfectPangram ↔ n.language ⊆ perfectPangramLanguage (Fin n.alphaSize) := by rfl
theorem mem_dfaAlwaysPangram_iff {d : DFAInstance} :
    d ∈ DFAAlwaysPangram ↔ d.language ⊆ pangramLanguage (Fin d.alphaSize) := by rfl
theorem mem_dfaAlwaysPerfectPangram_iff {d : DFAInstance} :
    d ∈ DFAAlwaysPerfectPangram ↔ d.language ⊆ perfectPangramLanguage (Fin d.alphaSize) := by rfl
theorem mem_finDFAAlwaysPangram_iff {d : FinDFA} :
    d ∈ FinDFAAlwaysPangram ↔ d.val ∈ DFAAlwaysPangram := by rfl
theorem mem_finDFAAlwaysPerfectPangram_iff {d : FinDFA} :
    d ∈ FinDFAAlwaysPerfectPangram ↔ d.val ∈ DFAAlwaysPerfectPangram := by rfl
theorem mem_sltAlwaysPangram_iff {k : ℕ} {s : SLTInstance} :
    s ∈ SLTAlwaysPangram k ↔ s.language k ⊆ pangramLanguage (Fin s.alphaSize) := by rfl
theorem mem_sltAlwaysPerfectPangram_iff {k : ℕ} {s : SLTInstance} :
    s ∈ SLTAlwaysPerfectPangram k ↔ s.language k ⊆ perfectPangramLanguage (Fin s.alphaSize) := by
  rfl

/-- For `k-SPT`, the pangram problem and the perfect pangram problem coincide
(`main.tex:420-422`). -/
theorem sptPangram_eq_sptPerfectPangram (k : ℕ) :
    SPTPangram k = SPTPerfectPangram k := by
  ext s
  exact inter_pangram_nonempty_iff_perfectPangram_of_downwardClosed
    (fun hw huw => s.language_downwardClosed k hw huw)

end Papers.arxiv_1512_08168
