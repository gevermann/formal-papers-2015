module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Inaba, "Quick Brown Fox in Formal
   Languages", arXiv:1512.08168, https://arxiv.org/abs/1512.08168. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1512_08168.CFGDownwardClosure
public import Papers.arxiv_1512_08168.CFGMembership
public import Papers.arxiv_1512_08168.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.List.GetD

/-!
# NP-Hardness and NP-Completeness of Pangram Problems

Formalization of Section 3 of Kazuhiro Inaba, *Quick Brown Fox in Formal Languages*
(`arXiv:1512.08168`, `main.tex:119-258`):

## Main definitions

* `DFAInstance.toNFAInstance`, `NFAInstance.toCFGInstance`: polynomial-time language-preserving
  conversions `DFA → NFA → CFG`.
* `hamPathToDFA`: reduction from `Cslib.Complexity.DirHamPathAny` to `DFAPerfectPangram`
  (Theorem 3.1, `main.tex:123-148`).
* `DFAInstance.product`, `lengthEqDFA`, `lengthNeDFA`, `restrictToAlphaLen`,
  `extendOutsideAlphaLen`: DFA product constructions for Theorems 3.2 and Propositions 3.3–3.4.

## Main results

* `dfaPerfectPangram_npHard`: Theorem 3.1 (`thm:dfa-e-nph`, `main.tex:123-125`).
* `dfaPangram_npHard`: Theorem 3.2 (`thm:dfa-p-nph`, `main.tex:150-152`).
* `finDFAPerfectPangram_npHard`, `finDFAPangram_npHard`: Proposition 3.3 (`main.tex:172-175`).
* `cofinDFAPerfectPangram_npHard`, `cofinDFAPangram_of_pos`: Proposition 3.4 & remark
  (`main.tex:180-195`).
* `finDFAPerfectPangram_npComplete`, `cofinDFAPerfectPangram_npComplete`,
  `dfaPerfectPangram_npComplete`, `nfaPerfectPangram_npComplete`, `cfgPerfectPangram_npComplete`,
  `finDFAPangram_npComplete`, `dfaPangram_npComplete`, `nfaPangram_npComplete`,
  `cfgPangram_npComplete`: Corollary 3.7 (`main.tex:253-258`).
-/

public section

namespace Papers.arxiv_1512_08168

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Language-Preserving Conversions `DFA → NFA → CFG` -/

/-- Convert a `DFAInstance` into an equivalent `NFAInstance` in polynomial time. -/
@[expose] def DFAInstance.toNFAInstance (d : DFAInstance) : NFAInstance where
  alphaSize := d.alphaSize
  numStates := d.numStates + 1
  start := [d.start % (d.numStates + 1)]
  accept := (List.range (d.numStates + 1)).filter fun q => d.accept.getD q false
  trans := (List.range (d.numStates + 1)).flatMap fun q =>
    (List.range d.alphaSize).map fun a => (q, a, d.stepVal q a)

/-- `DFAInstance.toNFAInstance` preserves the recognized language exactly. -/
theorem DFAInstance.toNFAInstance_language (d : DFAInstance) :
    d.toNFAInstance.language = d.language := by
  have heval : ∀ (q : Fin (d.numStates + 1)) (w : List (Fin d.alphaSize)),
      d.toNFAInstance.toNFA.evalFrom {q} w = {d.toDFA.evalFrom q w} := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      have hcons : d.toNFAInstance.toNFA.evalFrom {q} (a :: w) =
          d.toNFAInstance.toNFA.evalFrom (d.toNFAInstance.toNFA.stepSet {q} a) w :=
        NFA.evalFrom_cons d.toNFAInstance.toNFA {q} a w
      have hdcons : d.toDFA.evalFrom q (a :: w) = d.toDFA.evalFrom (d.toDFA.step q a) w :=
        DFA.evalFrom_cons d.toDFA q a w
      have hstep : d.toNFAInstance.toNFA.stepSet {q} a =
          {(d.toDFA.step q a : Fin d.toNFAInstance.numStates)} := by
        refine Set.ext fun (q' : Fin d.toNFAInstance.numStates) => ?_
        let q_n : Fin d.toNFAInstance.numStates := q
        let a_n : Fin d.toNFAInstance.alphaSize := a
        have h1 : q' ∈ d.toNFAInstance.toNFA.stepSet {q_n} a_n ↔
            ∃ s ∈ ({q_n} : Set (Fin d.toNFAInstance.numStates)),
              q' ∈ d.toNFAInstance.toNFA.step s a_n := NFA.mem_stepSet
        refine h1.trans ?_
        simp only [Set.mem_singleton_iff, exists_eq_left]
        refine (d.toNFAInstance.mem_toNFA_step q_n q' a_n).trans ?_
        simp only [DFAInstance.toNFAInstance, List.mem_flatMap, List.mem_range, List.mem_map,
          Prod.mk.injEq, DFAInstance.toDFA_step]
        constructor
        · rintro ⟨q0, _, a0, _, h1, h2, h3⟩
          exact Fin.ext (by subst h1; subst h2; exact h3.symm)
        · intro hq'
          exact ⟨q.val, q.isLt, a.val, a.isLt, rfl, rfl, (congrArg Fin.val hq').symm⟩
      exact hcons.trans ((congrArg (fun S => d.toNFAInstance.toNFA.evalFrom S w) hstep).trans
        ((ih (d.toDFA.step q a)).trans (congrArg (fun x => ({x} : Set _)) hdcons.symm)))
  refine Set.ext fun (w : List (Fin d.alphaSize)) => ?_
  refine (d.toNFAInstance.mem_language_iff w).trans
    ((NFA.mem_accepts (M := d.toNFAInstance.toNFA) (x := w)).trans
      (Iff.trans ?_ (d.mem_language_iff w).symm))
  have hstart : d.toNFAInstance.toNFA.start = {d.toDFA.start} := by
    refine Set.ext fun (q : Fin d.toNFAInstance.numStates) => ?_
    refine (d.toNFAInstance.mem_toNFA_start q).trans ?_
    simp only [DFAInstance.toNFAInstance, List.mem_singleton]
    exact ⟨fun h => Fin.ext (h.trans (congrArg Fin.val d.toDFA_start).symm),
      fun h => (congrArg Fin.val h).trans (congrArg Fin.val d.toDFA_start)⟩
  let ew : Fin d.toNFAInstance.numStates := d.toDFA.eval w
  have heval' : d.toNFAInstance.toNFA.evalFrom d.toNFAInstance.toNFA.start w = {ew} :=
    (congrArg (fun S => d.toNFAInstance.toNFA.evalFrom S w) hstart).trans (heval d.toDFA.start w)
  have hlhs : (∃ S ∈ d.toNFAInstance.toNFA.accept,
      S ∈ d.toNFAInstance.toNFA.evalFrom d.toNFAInstance.toNFA.start w) ↔
      d.toDFA.eval w ∈ d.toDFA.accept := by
    rw [heval']
    simp only [Set.mem_singleton_iff, exists_eq_right]
    refine (d.toNFAInstance.mem_toNFA_accept ew).trans ?_
    simp only [DFAInstance.toNFAInstance, List.mem_filter, List.mem_range]
    exact ⟨fun h => (d.mem_toDFA_accept (d.toDFA.eval w)).mpr h.2,
      fun h => ⟨(d.toDFA.eval w).isLt, (d.mem_toDFA_accept (d.toDFA.eval w)).mp h⟩⟩
  exact hlhs.trans (DFA.mem_accepts (M := d.toDFA) (x := w)).symm

/-- `DFAInstance.stepVal` is polynomial-time on unary state and letter indices. -/
@[fun_prop]
theorem computableInPolyTime_dfa_stepVal :
    ComputableInPolyTime (fun p : (DFAInstance × ℕ) × ℕ => p.1.1.stepVal p.1.2 p.2)
      (encPair (encPair encDFA encUnary) encUnary) encNat := by
  have htr : ComputableInPolyTime (fun p : (DFAInstance × ℕ) × ℕ => p.1.1.trans)
      (encPair (encPair encDFA encUnary) encUnary) (encList (encList encNat)) :=
    computableInPolyTime_dfa_trans.comp (fst _ _).fst'
  have hrow : ComputableInPolyTime (fun p : (DFAInstance × ℕ) × ℕ => p.1.1.trans.getD p.1.2 [])
      (encPair (encPair encDFA encUnary) encUnary) (encList encNat) :=
    listGetDWithInput htr (fst _ _).snd' []
  have hcell : ComputableInPolyTime
      (fun p : (DFAInstance × ℕ) × ℕ => (p.1.1.trans.getD p.1.2 []).getD p.2 0)
      (encPair (encPair encDFA encUnary) encUnary) encNat :=
    listGetDWithInput hrow (snd _ _) 0
  have hmod : ComputableInPolyTime (fun p : (DFAInstance × ℕ) × ℕ => p.1.1.numStates + 1)
      (encPair (encPair encDFA encUnary) encUnary) encNat :=
    unary_to_binary.comp (unary_add' (computableInPolyTime_dfa_numStates.comp (fst _ _).fst')
      (const 1))
  exact (binary_mod.comp (pairEnc hcell hmod)).of_enc_eq fun p => by
    dsimp [Function.comp]
    rw [DFAInstance.stepVal_eq]

/-- `DFAInstance.toNFAInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dfa_toNFAInstance :
    ComputableInPolyTime DFAInstance.toNFAInstance encDFA encNFA := by
  unfold DFAInstance.toNFAInstance
  have ha : ComputableInPolyTime DFAInstance.alphaSize encDFA encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun d : DFAInstance => d.numStates + 1) encDFA encUnary :=
    unary_add' computableInPolyTime_dfa_numStates (const 1)
  have hst : ComputableInPolyTime (fun d : DFAInstance => [d.start % (d.numStates + 1)])
      encDFA (encList encNat) :=
    (cons encNat).comp
      (pairEnc (binary_mod.comp (pairEnc computableInPolyTime_dfa_start (unary_to_binary.comp hq)))
        (const []))
  have hacc : ComputableInPolyTime
      (fun d : DFAInstance =>
        (List.range (d.numStates + 1)).filter fun q => d.accept.getD q false)
      encDFA (encList encNat) := by
    have hfilt : ComputableInPolyTime
        (fun d : DFAInstance =>
          (List.range (d.numStates + 1)).filter fun q => d.accept.getD q false)
        encDFA (encList encUnary) :=
      filterWith (bitsGetDWithInput (fst _ _) (snd _ _) false) computableInPolyTime_dfa_accept
        (ComputableInPolyTime.range.comp hq)
    have hmap : ComputableInPolyTime
        (fun l : List ℕ => l.map id) (encList encUnary) (encList encNat) :=
      map unary_to_binary
    exact (hmap.comp hfilt).of_enc_eq fun d => by simp
  have htr : ComputableInPolyTime
      (fun d : DFAInstance =>
        (List.range (d.numStates + 1)).flatMap fun q =>
          (List.range d.alphaSize).map fun a => (q, a, d.stepVal q a))
      encDFA (encList (encPair encNat (encPair encNat encNat))) := by
    have hrQ : ComputableInPolyTime (fun d : DFAInstance => List.range (d.numStates + 1))
        encDFA (encList encUnary) := ComputableInPolyTime.range.comp hq
    refine flatMapWithInput hrQ ?_
    have hrA : ComputableInPolyTime (fun x : DFAInstance × ℕ => List.range x.1.alphaSize)
        (encPair encDFA encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (computableInPolyTime_dfa_alphaSize.comp (fst _ _))
    refine mapWith (f := fun p : (DFAInstance × ℕ) × ℕ => (p.1.2, p.2, p.1.1.stepVal p.1.2 p.2))
      (par := id) ?_ id' hrA
    exact pairEnc (unary_to_binary.comp (fst _ _).snd')
      (pairEnc (unary_to_binary.comp (snd _ _)) computableInPolyTime_dfa_stepVal)
  exact computableInPolyTime_nfa_mk ha hq hst hacc htr

/-- Convert an `NFAInstance` into an equivalent `CFGInstance` in polynomial time.
Nonterminal `0` is the start symbol; nonterminal `q + 1` represents NFA state `q`. -/
@[expose] def NFAInstance.toCFGInstance (n : NFAInstance) : CFGInstance where
  alphaSize := n.alphaSize
  numNT := n.numStates
  initial := 0
  rules :=
    (n.start.flatMap fun q =>
      if decide (q < n.numStates) then [(0, [(true, q + 1)])] else []) ++
    (n.trans.flatMap fun t =>
      if decide (t.1 < n.numStates) && decide (t.2.1 < n.alphaSize) &&
          decide (t.2.2 < n.numStates) then
        [(t.1 + 1, [(false, t.2.1), (true, t.2.2 + 1)])]
      else []) ++
    (n.accept.flatMap fun q =>
      if decide (q < n.numStates) then [(q + 1, [])] else [])

/-- `NFAInstance.toCFGInstance` preserves the recognized language exactly. -/
theorem NFAInstance.toCFGInstance_language (n : NFAInstance) :
    n.toCFGInstance.language = n.language := by
  have hrule_start : ∀ q : Fin n.numStates,
      (⟨⟨0, Nat.succ_pos _⟩, [.nonterminal ⟨q.val + 1, by omega⟩]⟩ :
        ContextFreeRule (Fin n.alphaSize) (Fin (n.numStates + 1))) ∈ n.toCFGInstance.toCFG.rules ↔
      q ∈ n.toNFA.start := by
    intro q
    refine n.toCFGInstance.mem_toCFG_rules_iff.trans ?_
    rw [NFAInstance.mem_toNFA_start]
    simp only [NFAInstance.toCFGInstance, CFGInstance.encodeSymbol_nonterminal, List.map_cons,
      List.map_nil, List.mem_append, List.mem_flatMap]
    constructor
    · rintro ((⟨q0, hq0, heq⟩ | ⟨t, _, heq⟩) | ⟨q0, _, heq⟩)
      · split_ifs at heq with hlt
        · simp only [List.mem_singleton, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at heq
          have : q0 = q.val := by omega
          exact this ▸ hq0
        · simp at heq
      · split_ifs at heq <;> simp at heq
      · split_ifs at heq <;> simp at heq
    · intro hq
      left; left
      exact ⟨q.val, hq, by simp [q.isLt]⟩
  have hrule_step : ∀ (q q' : Fin n.numStates) (a : Fin n.alphaSize),
      (⟨⟨q.val + 1, by omega⟩, [.terminal a, .nonterminal ⟨q'.val + 1, by omega⟩]⟩ :
        ContextFreeRule (Fin n.alphaSize) (Fin (n.numStates + 1))) ∈ n.toCFGInstance.toCFG.rules ↔
      q' ∈ n.toNFA.step q a := by
    intro q q' a
    refine n.toCFGInstance.mem_toCFG_rules_iff.trans ?_
    rw [NFAInstance.mem_toNFA_step]
    simp only [NFAInstance.toCFGInstance, CFGInstance.encodeSymbol_terminal,
      CFGInstance.encodeSymbol_nonterminal, List.map_cons, List.map_nil, List.mem_append,
      List.mem_flatMap]
    constructor
    · rintro ((⟨q0, _, heq⟩ | ⟨t, ht, heq⟩) | ⟨q0, _, heq⟩)
      · split_ifs at heq <;> simp at heq
      · split_ifs at heq with hcond
        · rcases t with ⟨t1, t2, t3⟩
          simp only [List.mem_singleton, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at heq
          have h1 : t1 = q.val := by omega
          have h2 : t2 = a.val := heq.2.1.symm
          have h3 : t3 = q'.val := by omega
          subst h1; subst h2; subst h3; exact ht
        · simp at heq
      · split_ifs at heq <;> simp at heq
    · intro ht
      left; right
      exact ⟨(q.val, a.val, q'.val), ht, by simp [q.isLt, a.isLt, q'.isLt]⟩
  have hrule_acc : ∀ q : Fin n.numStates,
      (⟨⟨q.val + 1, by omega⟩, []⟩ :
        ContextFreeRule (Fin n.alphaSize) (Fin (n.numStates + 1))) ∈ n.toCFGInstance.toCFG.rules ↔
      q ∈ n.toNFA.accept := by
    intro q
    refine n.toCFGInstance.mem_toCFG_rules_iff.trans ?_
    rw [NFAInstance.mem_toNFA_accept]
    simp only [NFAInstance.toCFGInstance, List.map_nil, List.mem_append, List.mem_flatMap]
    constructor
    · rintro ((⟨q0, _, heq⟩ | ⟨t, _, heq⟩) | ⟨q0, hq0, heq⟩)
      · split_ifs at heq <;> simp at heq
      · split_ifs at heq <;> simp at heq
      · split_ifs at heq with hlt
        · simp only [List.mem_singleton, Prod.mk.injEq, and_true] at heq
          have : q0 = q.val := by omega
          exact this ▸ hq0
        · simp at heq
    · intro hq
      right
      exact ⟨q.val, hq, by simp [q.isLt]⟩
  have hrule_cases : ∀ (r : ContextFreeRule (Fin n.alphaSize) (Fin (n.numStates + 1))),
      r ∈ n.toCFGInstance.toCFG.rules →
      (∃ q : Fin n.numStates, q ∈ n.toNFA.start ∧ r.input = ⟨0, Nat.succ_pos _⟩ ∧
        r.output = [.nonterminal ⟨q.val + 1, by omega⟩]) ∨
      (∃ (q q' : Fin n.numStates) (a : Fin n.alphaSize), q' ∈ n.toNFA.step q a ∧
        r.input = ⟨q.val + 1, by omega⟩ ∧
        r.output = [.terminal a, .nonterminal ⟨q'.val + 1, by omega⟩]) ∨
      (∃ q : Fin n.numStates, q ∈ n.toNFA.accept ∧ r.input = ⟨q.val + 1, by omega⟩ ∧
        r.output = []) := by
    intro r hr
    replace hr := n.toCFGInstance.mem_toCFG_rules_iff.mp hr
    simp only [NFAInstance.toCFGInstance, List.mem_append, List.mem_flatMap] at hr
    rcases hr with (⟨q0, hq0, heq⟩ | ⟨t, ht, heq⟩) | ⟨q0, hq0, heq⟩
    · split_ifs at heq with hlt
      · simp only [decide_eq_true_eq] at hlt
        simp only [List.mem_singleton, Prod.mk.injEq] at heq
        left
        refine ⟨⟨q0, hlt⟩, (n.mem_toNFA_start _).mpr hq0, Fin.ext heq.1, ?_⟩
        cases ho : r.output with
        | nil => simp [ho] at heq
        | cons s rest =>
          simp only [ho, List.map_cons, List.cons.injEq] at heq
          have hrest : rest = [] := List.map_eq_nil_iff.mp heq.2.2
          subst hrest
          cases s with
          | terminal _ => simp [CFGInstance.encodeSymbol_terminal] at heq
          | nonterminal nt =>
            simp only [CFGInstance.encodeSymbol_nonterminal, Prod.mk.injEq, true_and] at heq
            exact congrArg (fun x => [Symbol.nonterminal x]) (Fin.ext heq.2.1)
      · simp at heq
    · split_ifs at heq with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton, Prod.mk.injEq] at heq
        right; left
        refine ⟨⟨t.1, hcond.1.1⟩, ⟨t.2.2, hcond.2⟩, ⟨t.2.1, hcond.1.2⟩,
          (n.mem_toNFA_step _ _ _).mpr ht, Fin.ext heq.1, ?_⟩
        rcases ho : r.output with _ | ⟨s1, _ | ⟨s2, rest⟩⟩
        · simp [ho] at heq
        · simp [ho] at heq
        · simp only [ho, List.map_cons, List.cons.injEq] at heq
          have hrest : rest = [] := List.map_eq_nil_iff.mp heq.2.2.2
          subst hrest
          cases s1 with
          | nonterminal _ => simp [CFGInstance.encodeSymbol_nonterminal] at heq
          | terminal a1 =>
            cases s2 with
            | terminal _ => simp [CFGInstance.encodeSymbol_terminal] at heq
            | nonterminal nt2 =>
              simp only [CFGInstance.encodeSymbol_terminal, CFGInstance.encodeSymbol_nonterminal,
                Prod.mk.injEq, true_and] at heq
              have ha1 : a1 = ⟨t.2.1, hcond.1.2⟩ := Fin.ext heq.2.1
              have hnt2 : nt2 = ⟨t.2.2 + 1, by omega⟩ := Fin.ext heq.2.2.1
              rw [ha1, hnt2]
      · simp at heq
    · split_ifs at heq with hlt
      · simp only [decide_eq_true_eq] at hlt
        simp only [List.mem_singleton, Prod.mk.injEq] at heq
        right; right
        exact ⟨⟨q0, hlt⟩, (n.mem_toNFA_accept _).mpr hq0, Fin.ext heq.1,
          List.map_eq_nil_iff.mp heq.2⟩
      · simp at heq
  -- Equivalence for state nonterminals `q + 1`:
  have hstate : ∀ (w : List (Fin n.alphaSize)) (q : Fin n.numStates),
      n.toCFGInstance.toCFG.Derives
        [.nonterminal ⟨q.val + 1, by simp only [NFAInstance.toCFGInstance]; omega⟩]
        (w.map .terminal) ↔
      ∃ qf ∈ n.toNFA.accept, qf ∈ n.toNFA.evalFrom {q} w := by
    intro w
    induction w with
    | nil =>
      intro q
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_right]
      constructor
      · intro hd
        replace hd := ContextFreeGrammar.derives_nonterminal_iff.mp hd
        rcases hd with h | ⟨r, hr, hin, hd'⟩
        · cases h
        · rcases hrule_cases r hr with
            ⟨_, _, hin0, _⟩ | ⟨q1, q2, a, _, _, hout⟩ | ⟨q1, hacc, hin1, _⟩
          · have := congrArg Fin.val (hin.symm.trans hin0); simp at this
          · rw [hout] at hd'
            have hd'' : n.toCFGInstance.toCFG.Derives
                ([.terminal a] ++
                  [.nonterminal ⟨q2.val + 1, by simp only [NFAInstance.toCFGInstance]; omega⟩])
                [] := hd'
            have h1 := ContextFreeGrammar.derives_append_iff.mp hd''
            obtain ⟨x, y, hx, -, hxy⟩ := h1
            have hx_eq : x = [.terminal a] :=
              (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx
            subst hx_eq
            cases hxy
          · have hq1 : q1 = q := Fin.ext (by
              have := congrArg Fin.val (hin.symm.trans hin1); dsimp at this; omega)
            exact hq1 ▸ hacc
      · intro hacc
        exact Relation.ReflTransGen.single
          ⟨_, (hrule_acc q).mpr hacc, ContextFreeRule.Rewrites.input_output⟩
    | cons a w ih =>
      intro q
      constructor
      · intro hd
        replace hd := ContextFreeGrammar.derives_nonterminal_iff.mp hd
        rcases hd with h | ⟨r, hr, hin, hd'⟩
        · cases h
        · rcases hrule_cases r hr with
            ⟨_, _, hin0, _⟩ | ⟨q1, q2, b, hstep, hin1, hout⟩ | ⟨_, _, _, hout⟩
          · have := congrArg Fin.val (hin.symm.trans hin0); simp at this
          · have hq1 : q1 = q := Fin.ext (by
              have := congrArg Fin.val (hin.symm.trans hin1); dsimp at this; omega)
            subst hq1
            rw [hout] at hd'
            have hd'' : n.toCFGInstance.toCFG.Derives
                ([.terminal b] ++
                  [.nonterminal ⟨q2.val + 1, by simp only [NFAInstance.toCFGInstance]; omega⟩])
                ((a :: w).map .terminal) := hd'
            have h1 := ContextFreeGrammar.derives_append_iff.mp hd''
            obtain ⟨x, y, hx, hy, hxy⟩ := h1
            have hx_eq : x = [.terminal b] :=
              (ContextFreeGrammar.derives_map_terminal_iff (w := [b])).mp hx
            subst hx_eq
            obtain ⟨hba, hy_eq⟩ := List.cons.inj hxy
            have hba' : a = b := Symbol.terminal.inj hba
            subst hba'
            subst hy_eq
            obtain ⟨qf, hqfa, hqfe⟩ := (ih q2).mp hy
            refine ⟨qf, hqfa, ?_⟩
            rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton]
            exact Set.mem_iUnion₂.mpr
              ⟨q2, NFA.mem_stepSet.mpr ⟨q1, Set.mem_singleton q1, hstep⟩, hqfe⟩
          · rw [hout] at hd'
            have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hd'
            cases hnil
      · rintro ⟨qf, hqfa, hqfe⟩
        rw [NFA.evalFrom_cons, NFA.evalFrom_eq_biUnion_singleton] at hqfe
        simp only [Set.mem_iUnion, NFA.mem_stepSet, Set.mem_singleton_iff, exists_eq_left] at hqfe
        obtain ⟨q2, hstep, hqfe2⟩ := hqfe
        have hd2 := (ih q2).mpr ⟨qf, hqfa, hqfe2⟩
        have hrule := (hrule_step q q2 a).mpr hstep
        refine Relation.ReflTransGen.head ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩ ?_
        have happ := hd2.append_left [Symbol.terminal a]
        exact happ
  refine Set.ext fun (w : List (Fin n.alphaSize)) => ?_
  refine (n.toCFGInstance.mem_language_iff w).trans (Iff.trans ?_ (n.mem_language_iff w).symm)
  change n.toCFGInstance.toCFG.Derives [.nonterminal n.toCFGInstance.toCFG.initial]
      (w.map .terminal) ↔
    ∃ qf ∈ n.toNFA.accept, qf ∈ n.toNFA.evalFrom n.toNFA.start w
  have hinit : n.toCFGInstance.toCFG.initial = ⟨0, Nat.succ_pos _⟩ :=
    Fin.ext (by simp [CFGInstance.toCFG_initial, NFAInstance.toCFGInstance])
  rw [hinit]
  constructor
  · intro hd
    replace hd := ContextFreeGrammar.derives_nonterminal_iff.mp hd
    rcases hd with h | ⟨r, hr, hin, hd'⟩
    · cases w <;> cases h
    · rcases hrule_cases r hr with
        ⟨q, hqs, _, hout⟩ | ⟨_, _, _, _, hin1, _⟩ | ⟨_, _, hin1, _⟩
      · rw [hout] at hd'
        obtain ⟨qf, hqfa, hqfe⟩ := (hstate w q).mp hd'
        refine ⟨qf, hqfa, ?_⟩
        rw [NFA.evalFrom_eq_biUnion_singleton]
        exact Set.mem_iUnion₂.mpr ⟨q, hqs, hqfe⟩
      · have := congrArg Fin.val (hin.symm.trans hin1); simp at this
      · have := congrArg Fin.val (hin.symm.trans hin1); simp at this
  · rintro ⟨qf, hqfa, hqfe⟩
    rw [NFA.evalFrom_eq_biUnion_singleton] at hqfe
    simp only [Set.mem_iUnion] at hqfe
    obtain ⟨q, hqs, hqfe'⟩ := hqfe
    have hd' := (hstate w q).mpr ⟨qf, hqfa, hqfe'⟩
    exact Relation.ReflTransGen.head
      ⟨_, (hrule_start q).mpr hqs, ContextFreeRule.Rewrites.input_output⟩ hd'

/-- `NFAInstance.toCFGInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nfa_toCFGInstance :
    ComputableInPolyTime NFAInstance.toCFGInstance encNFA encCFG := by
  unfold NFAInstance.toCFGInstance
  let encSym := encPair encBool encNat
  let encRule := encPair encNat (encList encSym)
  have ha : ComputableInPolyTime NFAInstance.alphaSize encNFA encUnary := by fun_prop
  have hq : ComputableInPolyTime NFAInstance.numStates encNFA encUnary := by fun_prop
  have hqBin : ComputableInPolyTime NFAInstance.numStates encNFA encNat :=
    unary_to_binary.comp hq
  have haBin : ComputableInPolyTime NFAInstance.alphaSize encNFA encNat :=
    unary_to_binary.comp ha
  have hrStart : ComputableInPolyTime
      (fun n : NFAInstance => n.start.flatMap fun q =>
        if decide (q < n.numStates) then [(0, [(true, q + 1)])] else [])
      encNFA (encList encRule) := by
    have hq1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1) (encPair encNat encNat) encNat :=
      binary_add' (snd _ _) (const 1)
    have hrhs : ComputableInPolyTime (fun p : ℕ × ℕ => [(true, p.2 + 1)])
        (encPair encNat encNat) (encList encSym) :=
      (pairEnc (const true) hq1).cons' (const [])
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ => if decide (p.2 < p.1) then [(0, [(true, p.2 + 1)])] else [])
        (encPair encNat encNat) (encList encRule) :=
      ComputableInPolyTime.ite' (binary_lt' (snd _ _) (fst _ _))
        ((pairEnc (const 0) hrhs).cons' (const [])) (const [])
    exact flatMapWith hbody hqBin computableInPolyTime_nfa_start
  have hrTrans : ComputableInPolyTime
      (fun n : NFAInstance => n.trans.flatMap fun t =>
        if decide (t.1 < n.numStates) && decide (t.2.1 < n.alphaSize) &&
            decide (t.2.2 < n.numStates) then
          [(t.1 + 1, [(false, t.2.1), (true, t.2.2 + 1)])]
        else [])
      encNFA (encList encRule) := by
    let encIn := encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat))
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          decide (p.2.1 < p.1.1) && decide (p.2.2.1 < p.1.2) && decide (p.2.2.2 < p.1.1))
        encIn encBool :=
      bool_and'
        (bool_and' (binary_lt' (snd _ _).fst' (fst _ _).fst')
          (binary_lt' (snd _ _).snd'.fst' (fst _ _).snd'))
        (binary_lt' (snd _ _).snd'.snd' (fst _ _).fst')
    have hlhs : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1 + 1)
        encIn encNat := binary_add' (snd _ _).fst' (const 1)
    have hq'1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2 + 1)
        encIn encNat := binary_add' (snd _ _).snd'.snd' (const 1)
    have hrhs : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => [(false, p.2.2.1), (true, p.2.2.2 + 1)])
        encIn (encList encSym) :=
      (pairEnc (const false) (snd _ _).snd'.fst').cons'
        ((pairEnc (const true) hq'1).cons' (const []))
    have hbody : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
          if decide (p.2.1 < p.1.1) && decide (p.2.2.1 < p.1.2) && decide (p.2.2.2 < p.1.1) then
            [(p.2.1 + 1, [(false, p.2.2.1), (true, p.2.2.2 + 1)])]
          else []) encIn (encList encRule) :=
      ComputableInPolyTime.ite' hcond ((pairEnc hlhs hrhs).cons' (const [])) (const [])
    exact flatMapWith hbody (pairEnc hqBin haBin) computableInPolyTime_nfa_trans
  have hrAcc : ComputableInPolyTime
      (fun n : NFAInstance => n.accept.flatMap fun q =>
        if decide (q < n.numStates) then [(q + 1, [])] else [])
      encNFA (encList encRule) := by
    have hq1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1) (encPair encNat encNat) encNat :=
      binary_add' (snd _ _) (const 1)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ => if decide (p.2 < p.1) then [(p.2 + 1, ([] : List (Bool × ℕ)))] else [])
        (encPair encNat encNat) (encList encRule) :=
      ComputableInPolyTime.ite' (binary_lt' (snd _ _) (fst _ _))
        ((pairEnc hq1 (const [])).cons' (const [])) (const [])
    exact flatMapWith hbody hqBin computableInPolyTime_nfa_accept
  exact computableInPolyTime_cfg_mk ha hq (const 0)
    ((hrStart.listAppend' hrTrans).listAppend' hrAcc)

/-! ### Theorem 3.1: Perfect Pangram Problem for `DFA` is `NP`-Hard -/

/-- Reduction from `DirHamPathAny` to `DFAPerfectPangram` (Theorem 3.1, `main.tex:123-148`).
For a directed graph `G` with `n = |G.distinctVertices|` distinct vertices, the alphabet is
`Fin n`, the state set is `Fin (n + 2)` (`0 .. n - 1` = vertices, `n = q_src`, `n + 1 = q_fail`),
and accepting states are `0 .. n - 1`. -/
@[expose] def hamPathToDFA (G : Graph) : DFAInstance :=
  let vs := G.distinctVertices
  let n := vs.length
  let rowSrc := List.range n
  let rowFail := List.replicate n (n + 1)
  let rowsV := (List.range n).map fun q =>
    (List.range n).map fun u =>
      if G.arcBool (vs.getD q 0) (vs.getD u 0) then u else n + 1
  { alphaSize := n
    numStates := n + 1
    start := n
    accept := List.replicate n true ++ [false, false]
    trans := rowsV ++ [rowSrc, rowFail] }

/-- `hamPathToDFA G` has a perfect pangram in its language iff `G ∈ DirHamPathAny`. -/
theorem hamPathToDFA_mem_iff (G : Graph) :
    hamPathToDFA G ∈ DFAPerfectPangram ↔ G ∈ DirHamPathAny := by
  set vs := G.distinctVertices
  set n := vs.length
  have hvs_eq : G.distinctVertices = vs := rfl
  have hvs_len : G.distinctVertices.length = n := rfl
  have hnum : (hamPathToDFA G).numStates = n + 1 := rfl
  have hnd_vs : vs.Nodup := G.nodup_distinctVertices
  have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ G.vertices := fun _ => G.mem_distinctVertices
  have hstep_src : ∀ u : Fin n,
      (hamPathToDFA G).toDFA.step ⟨n, by rw [hnum]; omega⟩ u = ⟨u.val, by rw [hnum]; omega⟩ := by
    intro u
    ext
    simp only [hamPathToDFA, DFAInstance.toDFA_step, DFAInstance.stepVal_eq]
    rw [List.getD_eq_getElem _ [] (by simp [hvs_len]),
      List.getElem_append_right (by simp [hvs_len])]
    have hsub : n - G.distinctVertices.length = 0 := Nat.sub_self n
    simp only [List.length_map, List.length_range, hsub, List.getElem_cons_zero]
    rw [List.getD_eq_getElem _ 0 (by simp [hvs_len, u.isLt])]
    simp [hvs_len, Nat.mod_eq_of_lt (by omega : u.val < n + 1 + 1)]
  have hstep_fail : ∀ u : Fin n,
      (hamPathToDFA G).toDFA.step ⟨n + 1, by rw [hnum]; omega⟩ u =
        ⟨n + 1, by rw [hnum]; omega⟩ := by
    intro u
    ext
    simp only [hamPathToDFA, DFAInstance.toDFA_step, DFAInstance.stepVal_eq]
    rw [List.getD_eq_getElem _ [] (by simp [hvs_len]),
      List.getElem_append_right (by simp [hvs_len])]
    have hsub : n + 1 - G.distinctVertices.length = 1 := by omega
    simp only [List.length_map, List.length_range, hsub, List.getElem_cons_succ,
      List.getElem_cons_zero]
    rw [List.getD_eq_getElem _ 0 (by simp [hvs_len, u.isLt])]
    simp [hvs_len, Nat.mod_eq_of_lt (by omega : n + 1 < n + 1 + 1)]
  have hstep_v : ∀ (q u : Fin n),
      (hamPathToDFA G).toDFA.step ⟨q.val, by rw [hnum]; omega⟩ u =
        if (vs[q.val], vs[u.val]) ∈ G.edges then ⟨u.val, by rw [hnum]; omega⟩
        else ⟨n + 1, by rw [hnum]; omega⟩ := by
    intro q u
    have hq_lt : q.val < n := q.isLt
    have hu_lt : u.val < n := u.isLt
    have hgq : vs.getD q.val 0 = vs[q.val] := List.getD_eq_getElem _ 0 hq_lt
    have hgu : vs.getD u.val 0 = vs[u.val] := List.getD_eq_getElem _ 0 hu_lt
    by_cases hedge : (vs[q.val], vs[u.val]) ∈ G.edges
    · simp only [hedge, ↓reduceIte]
      ext
      simp only [hamPathToDFA, DFAInstance.toDFA_step, DFAInstance.stepVal_eq]
      rw [List.getD_eq_getElem _ [] (by simp [hvs_len]; omega),
        List.getElem_append_left (by simp [hvs_len, hq_lt])]
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ 0 (by simp [hvs_len, hu_lt]), List.getElem_map, List.getElem_range]
      simp only [hvs_eq, hgq, hgu, (G.arcBool_eq_true_iff _ _).mpr hedge, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [hedge, ↓reduceIte]
      ext
      simp only [hamPathToDFA, DFAInstance.toDFA_step, DFAInstance.stepVal_eq]
      rw [List.getD_eq_getElem _ [] (by simp [hvs_len]; omega),
        List.getElem_append_left (by simp [hvs_len, hq_lt])]
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ 0 (by simp [hvs_len, hu_lt]), List.getElem_map, List.getElem_range]
      have hf : G.arcBool vs[q.val] vs[u.val] = false := by
        cases hb : G.arcBool vs[q.val] vs[u.val] with
        | false => rfl
        | true => exact absurd ((G.arcBool_eq_true_iff _ _).mp hb) hedge
      simp only [hvs_eq, hgq, hgu, hf, Bool.false_eq_true, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  have heval_fail : ∀ w : List (Fin n),
      (hamPathToDFA G).toDFA.evalFrom ⟨n + 1, by rw [hnum]; omega⟩ w =
        ⟨n + 1, by rw [hnum]; omega⟩ := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      exact (DFA.evalFrom_cons (hamPathToDFA G).toDFA _ a w).trans
        ((congrArg (fun s => (hamPathToDFA G).toDFA.evalFrom s w) (hstep_fail a)).trans ih)
  have hacc_iff : ∀ s : Fin ((hamPathToDFA G).numStates + 1),
      s ∈ (hamPathToDFA G).toDFA.accept ↔ s.val < n := by
    intro s
    refine ((hamPathToDFA G).mem_toDFA_accept s).trans ?_
    simp only [hamPathToDFA]
    have hs_lt : s.val < n + 2 := by have := s.isLt; omega
    rw [List.getD_eq_getElem _ false (by simp [hvs_len]; omega)]
    by_cases hs : s.val < n
    · rw [List.getElem_append_left (by simp [hvs_len, hs])]
      simp [hs]
    · rw [List.getElem_append_right (by simp [hvs_len]; omega)]
      have hsub : s.val - G.distinctVertices.length = 0 ∨
          s.val - G.distinctVertices.length = 1 := by omega
      rcases hsub with h0 | h1
      · simp [h0, hs]
      · simp [h1, hs]
  have heval_cons : ∀ (a : Fin n) (w : List (Fin n)),
      (hamPathToDFA G).toDFA.evalFrom ⟨a.val, by rw [hnum]; omega⟩ w ∈
          (hamPathToDFA G).toDFA.accept ↔
        (a :: w).IsChain fun u v => (vs[u.val], vs[v.val]) ∈ G.edges := by
    intro a w
    induction w generalizing a with
    | nil =>
      have hnil : (hamPathToDFA G).toDFA.evalFrom ⟨a.val, by rw [hnum]; omega⟩ [] =
          ⟨a.val, by rw [hnum]; omega⟩ := rfl
      refine (congrArg (· ∈ (hamPathToDFA G).toDFA.accept) hnil).to_iff.trans ?_
      rw [hacc_iff]
      simp [a.isLt]
    | cons b w ih =>
      have hcons := DFA.evalFrom_cons (hamPathToDFA G).toDFA
        ⟨a.val, by rw [hnum]; omega⟩ b w
      have hst := congrArg (fun s => (hamPathToDFA G).toDFA.evalFrom s w) (hstep_v a b)
      refine (congrArg (· ∈ (hamPathToDFA G).toDFA.accept) (hcons.trans hst)).to_iff.trans ?_
      rw [List.isChain_cons_cons]
      by_cases hedge : (vs[a.val], vs[b.val]) ∈ G.edges
      · simp only [hedge, ↓reduceIte, ih b, true_and]
      · simp only [hedge, ↓reduceIte]
        refine (congrArg (· ∈ (hamPathToDFA G).toDFA.accept) (heval_fail w)).to_iff.trans ?_
        rw [hacc_iff]
        simp
  have hlang : ∀ w : List (Fin n), w ∈ (hamPathToDFA G).language ↔
      w ≠ [] ∧ w.IsChain fun u v => (vs[u.val], vs[v.val]) ∈ G.edges := by
    intro w
    refine ((hamPathToDFA G).mem_language_iff w).trans
      ((DFA.mem_accepts (M := (hamPathToDFA G).toDFA) (x := w)).trans ?_)
    have hst : (hamPathToDFA G).toDFA.start = ⟨n, by rw [hnum]; omega⟩ := by
      ext
      simp only [DFAInstance.toDFA_start, hamPathToDFA]
      exact Nat.mod_eq_of_lt (by omega)
    have hev : (hamPathToDFA G).toDFA.eval w =
        (hamPathToDFA G).toDFA.evalFrom ⟨n, by rw [hnum]; omega⟩ w :=
      congrArg (fun s => (hamPathToDFA G).toDFA.evalFrom s w) hst
    refine (congrArg (· ∈ (hamPathToDFA G).toDFA.accept) hev).to_iff.trans ?_
    cases w with
    | nil =>
      have hnil : (hamPathToDFA G).toDFA.evalFrom ⟨n, by rw [hnum]; omega⟩ [] =
          ⟨n, by rw [hnum]; omega⟩ := rfl
      refine (congrArg (· ∈ (hamPathToDFA G).toDFA.accept) hnil).to_iff.trans ?_
      rw [hacc_iff]
      simp
    | cons a w =>
      have hcons := DFA.evalFrom_cons (hamPathToDFA G).toDFA ⟨n, by rw [hnum]; omega⟩ a w
      have hstep := congrArg (fun s => (hamPathToDFA G).toDFA.evalFrom s w) (hstep_src a)
      refine (congrArg (· ∈ (hamPathToDFA G).toDFA.accept) (hcons.trans hstep)).to_iff.trans ?_
      rw [heval_cons]
      simp
  rw [mem_dfaPerfectPangram_iff]
  constructor
  · rintro ⟨w, hwL, hwE⟩
    let w' : List (Fin n) := w
    obtain ⟨hwE_nd, hwE_cov⟩ :=
      mem_perfectPangramLanguage_iff.mp (hwE : w' ∈ perfectPangramLanguage (Fin n))
    obtain ⟨hne, hch⟩ := (hlang w').mp hwL
    refine ⟨w'.map fun i : Fin n => vs[i.val], ?_, ?_, by simp [hne], ?_⟩
    · refine (List.nodup_map_iff_inj_on hwE_nd).mpr ?_
      intro i _ j _ hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hij)
    · intro v
      rw [← hmem_vs]
      constructor
      · intro hv
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
        exact List.getElem_mem _
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
        exact List.mem_map.mpr ⟨⟨k, hk⟩, hwE_cov ⟨k, hk⟩, rfl⟩
    · rw [List.isChain_map]
      exact hch
  · rintro ⟨p, hnd_p, hcov_p, hne_p, hch_p⟩
    have hp_mem : ∀ x ∈ p, x ∈ vs := fun x hx => (hmem_vs x).mpr ((hcov_p x).mp hx)
    let toIdx : (x : ℕ) → x ∈ p → Fin n := fun x hx =>
      ⟨vs.idxOf x, List.idxOf_lt_length_iff.mpr (hp_mem x hx)⟩
    let w : List (Fin n) := p.pmap toIdx (fun _ hx => hx)
    have hw_map : w.map (fun i : Fin n => vs[i.val]) = p := by
      have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ∈ p),
          (l.pmap toIdx hl).map (fun i : Fin n => vs[i.val]) = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hl
          simp only [List.pmap, List.map_cons]
          congr 1
          · exact List.getElem_idxOf
              (List.idxOf_lt_length_iff.mpr (hp_mem x (hl x List.mem_cons_self)))
          · exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      exact haux p fun _ hx => hx
    refine ⟨w, (hlang w).mpr ⟨?_, ?_⟩, mem_perfectPangramLanguage_iff.mpr ⟨?_, ?_⟩⟩
    · intro hnil
      rw [hnil] at hw_map
      exact hne_p hw_map.symm
    · exact (List.isChain_map (f := fun i : Fin n => vs[i.val])
        (R := fun u v => (u, v) ∈ G.edges)).mp (hw_map.symm ▸ hch_p)
    · exact List.Nodup.of_map (fun i : Fin n => vs[i.val]) (hw_map.symm ▸ hnd_p)
    · intro i
      have hv_in_p : vs[i.val] ∈ p := (hcov_p _).mpr ((hmem_vs _).mp (List.getElem_mem _))
      rw [← hw_map] at hv_in_p
      obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hv_in_p
      have : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd_vs).mp hjeq)
      exact this ▸ hj

/-- `hamPathToDFA` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hamPathToDFA :
    ComputableInPolyTime hamPathToDFA encGraph encDFA := by
  unfold hamPathToDFA
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by
    unfold Graph.distinctVertices
    have hverts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by
      unfold encGraph; fun_prop
    have hlen : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
      (length (enc := encNat) (encL := encList encNat)).comp hverts
    exact (computableInPolyTime_selectDistinct encNat).comp
      (pairEnc hverts ((bitsReplicate true).comp hlen))
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length (enc := encNat) (encL := encList encNat)).comp hvs
  have hn1 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 1)
      encGraph encUnary := unary_add' hn (const 1)
  have hst : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encNat :=
    unary_to_binary.comp hn
  have hacc : ComputableInPolyTime
      (fun G : Graph => List.replicate G.distinctVertices.length true ++ [false, false])
      encGraph encBits :=
    bitsAppend ((bitsReplicate true).comp hn) (const [false, false])
  have hrowSrc : ComputableInPolyTime
      (fun G : Graph => List.range G.distinctVertices.length) encGraph (encList encNat) :=
    (map unary_to_binary).comp (ComputableInPolyTime.range.comp hn) |>.of_enc_eq fun G => by simp
  have hrowFail : ComputableInPolyTime
      (fun G : Graph => List.replicate G.distinctVertices.length (G.distinctVertices.length + 1))
      encGraph (encList encNat) :=
    ComputableInPolyTime.replicate hn (unary_to_binary.comp hn1)
  have hrowsV : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).map fun q =>
          (List.range G.distinctVertices.length).map fun u =>
            if G.arcBool (G.distinctVertices.getD q 0) (G.distinctVertices.getD u 0) then u
            else G.distinctVertices.length + 1)
      encGraph (encList (encList encNat)) := by
    let encPar := encPair encGraph (encPair (encList encNat) encUnary)
    have hrn : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
        encGraph (encList encUnary) := ComputableInPolyTime.range.comp hn
    refine mapWith
      (f := fun p : (Graph × List ℕ × ℕ) × ℕ =>
        (List.range p.1.2.2).map fun u =>
          if p.1.1.arcBool (p.1.2.1.getD p.2 0) (p.1.2.1.getD u 0) then u else p.1.2.2 + 1)
      (par := fun G : Graph => (G, G.distinctVertices, G.distinctVertices.length))
      ?_ (pairEnc id' (pairEnc hvs hn)) hrn
    have hrn2 : ComputableInPolyTime
        (fun x : (Graph × List ℕ × ℕ) × ℕ => List.range x.1.2.2)
        (encPair encPar encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (fst _ _).snd'.snd'
    refine mapWith
      (f := fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
        if x.1.1.1.arcBool (x.1.1.2.1.getD x.1.2 0) (x.1.1.2.1.getD x.2 0) then x.2
        else x.1.1.2.2 + 1)
      (par := id) ?_ id' hrn2
    let encQ := encPair (encPair encPar encUnary) encUnary
    have hG : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.1) encQ encGraph :=
      (fst _ _).fst'.fst'
    have hvs' : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1) encQ (encList encNat) :=
      (fst _ _).fst'.snd'.fst'
    have hn' : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.2) encQ encUnary :=
      (fst _ _).fst'.snd'.snd'
    have hq' : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.2) encQ encUnary := (fst _ _).snd'
    have hu' : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.2) encQ encUnary := snd _ _
    have hvq : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1.getD x.1.2 0) encQ encNat :=
      listGetDWithInput hvs' hq' 0
    have hvu : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2.1.getD x.2 0) encQ encNat :=
      listGetDWithInput hvs' hu' 0
    have harc : ComputableInPolyTime
        (fun x : ((Graph × List ℕ × ℕ) × ℕ) × ℕ =>
          x.1.1.1.arcBool (x.1.1.2.1.getD x.1.2 0) (x.1.1.2.1.getD x.2 0)) encQ encBool :=
      Graph.computableInPolyTime_arcBool.comp (pairEnc (pairEnc hG hvq) hvu)
    exact ComputableInPolyTime.ite' harc
      (unary_to_binary.comp hu') (unary_to_binary.comp (unary_add' hn' (const 1)))
  have htr : ComputableInPolyTime
      (fun G : Graph =>
        ((List.range G.distinctVertices.length).map fun q =>
          (List.range G.distinctVertices.length).map fun u =>
            if G.arcBool (G.distinctVertices.getD q 0) (G.distinctVertices.getD u 0) then u
            else G.distinctVertices.length + 1) ++
          [List.range G.distinctVertices.length,
            List.replicate G.distinctVertices.length (G.distinctVertices.length + 1)])
      encGraph (encList (encList encNat)) :=
    hrowsV.listAppend' (hrowSrc.cons' (hrowFail.cons' (const [])))
  exact computableInPolyTime_dfa_mk hn hn1 hst hacc htr

/-- **Theorem 3.1 (`thm:dfa-e-nph`, `main.tex:123-125`)**: the perfect pangram problem for `DFA`
is `NP`-hard. -/
theorem dfaPerfectPangram_npHard :
    NPHard encDFA DFAPerfectPangram :=
  DirHamPathAny_npHard.trans
    ⟨hamPathToDFA, computableInPolyTime_hamPathToDFA, fun G => (hamPathToDFA_mem_iff G).symm⟩

/-! ### DFA Product Construction, Theorem 3.2, and Propositions 3.3–3.4 -/

/-- Product construction of two `DFAInstance`s over the same alphabet with Boolean combination
`op` (`and` for intersection, `or` for union). -/
@[expose] def DFAInstance.product (op : Bool → Bool → Bool) (d₁ d₂ : DFAInstance) : DFAInstance :=
  let Q₁ := d₁.numStates + 1
  let Q₂ := d₂.numStates + 1
  let Q := Q₁ * Q₂
  { alphaSize := d₁.alphaSize
    numStates := Q - 1
    start := (d₁.start % Q₁) * Q₂ + (d₂.start % Q₂)
    accept := (List.range Q).map fun idx =>
      op (d₁.accept.getD (idx / Q₂) false) (d₂.accept.getD (idx % Q₂) false)
    trans := (List.range Q).map fun idx =>
      (List.range d₁.alphaSize).map fun a =>
        d₁.stepVal (idx / Q₂) a * Q₂ + d₂.stepVal (idx % Q₂) a }

/-- Evaluation of `d₁.product op d₂` tracks `(d₁.evalRaw w, d₂.evalRaw w)`. -/
theorem DFAInstance.product_acceptsRaw (op : Bool → Bool → Bool) (d₁ d₂ : DFAInstance)
    (hα : d₂.alphaSize = d₁.alphaSize) (w : List (Fin d₁.alphaSize)) :
    (d₁.product op d₂).acceptsRaw (w.map Fin.val) =
      op (d₁.acceptsRaw (w.map Fin.val)) (d₂.acceptsRaw (w.map Fin.val)) := by
  have hQ₁ : 0 < d₁.numStates + 1 := Nat.succ_pos _
  have hQ₂ : 0 < d₂.numStates + 1 := Nat.succ_pos _
  have hQ : 0 < (d₁.numStates + 1) * (d₂.numStates + 1) := Nat.mul_pos hQ₁ hQ₂
  have hQsub : (d₁.numStates + 1) * (d₂.numStates + 1) - 1 + 1 =
      (d₁.numStates + 1) * (d₂.numStates + 1) := Nat.sub_add_cancel hQ
  have hpair_lt : ∀ {x y}, x < d₁.numStates + 1 → y < d₂.numStates + 1 →
      x * (d₂.numStates + 1) + y < (d₁.numStates + 1) * (d₂.numStates + 1) := by
    intro x y hx hy
    have h1 : (x + 1) * (d₂.numStates + 1) ≤ (d₁.numStates + 1) * (d₂.numStates + 1) :=
      Nat.mul_le_mul_right _ hx
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hfold : ∀ (s₁ : Fin (d₁.numStates + 1)) (s₂ : Fin (d₂.numStates + 1))
      (u : List (Fin d₁.alphaSize)),
      let s : Fin ((d₁.product op d₂).numStates + 1) :=
        ⟨s₁.val * (d₂.numStates + 1) + s₂.val, by
          simp only [DFAInstance.product, hQsub]
          exact hpair_lt s₁.isLt s₂.isLt⟩
      ((d₁.product op d₂).toDFA.evalFrom s u).val =
        (d₁.toDFA.evalFrom s₁ u).val * (d₂.numStates + 1) +
          (d₂.toDFA.evalFrom s₂ (u.map (Fin.cast hα.symm))).val := by
    intro s₁ s₂ u
    induction u generalizing s₁ s₂ with
    | nil => rfl
    | cons a u ih =>
      simp only [DFA.evalFrom_cons, List.map_cons]
      have hidx : s₁.val * (d₂.numStates + 1) + s₂.val <
          (d₁.numStates + 1) * (d₂.numStates + 1) := hpair_lt s₁.isLt s₂.isLt
      have hdiv : (s₁.val * (d₂.numStates + 1) + s₂.val) / (d₂.numStates + 1) = s₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hQ₂, Nat.div_eq_of_lt s₂.isLt, Nat.add_zero]
      have hmod : (s₁.val * (d₂.numStates + 1) + s₂.val) % (d₂.numStates + 1) = s₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s₂.isLt]
      have hst1 : d₁.stepVal s₁.val a.val < d₁.numStates + 1 := d₁.stepVal_lt _ _
      have hst2 : d₂.stepVal s₂.val a.val < d₂.numStates + 1 := d₂.stepVal_lt _ _
      have hst_lt : d₁.stepVal s₁.val a.val * (d₂.numStates + 1) + d₂.stepVal s₂.val a.val <
          (d₁.numStates + 1) * (d₂.numStates + 1) := hpair_lt hst1 hst2
      have hstep_eq : (d₁.product op d₂).stepVal (s₁.val * (d₂.numStates + 1) + s₂.val) a.val =
          d₁.stepVal s₁.val a.val * (d₂.numStates + 1) + d₂.stepVal s₂.val a.val := by
        rw [DFAInstance.stepVal_eq]
        simp only [DFAInstance.product, hQsub]
        rw [List.getD_eq_getElem _ [] (by simp [hidx]), List.getElem_map, List.getElem_range,
          List.getD_eq_getElem _ 0 (by simp [a.isLt]), List.getElem_map, List.getElem_range,
          hdiv, hmod, Nat.mod_eq_of_lt hst_lt]
      have hnext : (d₁.product op d₂).toDFA.step
          ⟨s₁.val * (d₂.numStates + 1) + s₂.val, by
            simp only [DFAInstance.product, hQsub]; exact hidx⟩ a =
          ⟨(d₁.toDFA.step s₁ a).val * (d₂.numStates + 1) +
            (d₂.toDFA.step s₂ (Fin.cast hα.symm a)).val, by
            simp only [DFAInstance.product, hQsub, DFAInstance.toDFA_step, Fin.val_cast]
            exact hst_lt⟩ := by
        ext
        have hval : ((d₁.product op d₂).toDFA.step
            ⟨s₁.val * (d₂.numStates + 1) + s₂.val, by
              simp only [DFAInstance.product, hQsub]; exact hidx⟩ a).val =
            (d₁.product op d₂).stepVal (s₁.val * (d₂.numStates + 1) + s₂.val) a.val :=
          congrArg Fin.val ((d₁.product op d₂).toDFA_step _ _)
        exact hval.trans (hstep_eq.trans (by simp only [DFAInstance.toDFA_step, Fin.val_cast]))
      have hcons := DFA.evalFrom_cons (d₁.product op d₂).toDFA
        ⟨s₁.val * (d₂.numStates + 1) + s₂.val, by
          simp only [DFAInstance.product, hQsub]; exact hidx⟩ a u
      exact (congrArg Fin.val (hcons.trans
        (congrArg (fun s => (d₁.product op d₂).toDFA.evalFrom s u) hnext))).trans
        (ih (d₁.toDFA.step s₁ a) (d₂.toDFA.step s₂ (Fin.cast hα.symm a)))
  have hs1 : d₁.start % (d₁.numStates + 1) < d₁.numStates + 1 := Nat.mod_lt _ hQ₁
  have hs2 : d₂.start % (d₂.numStates + 1) < d₂.numStates + 1 := Nat.mod_lt _ hQ₂
  have hst_lt : (d₁.start % (d₁.numStates + 1)) * (d₂.numStates + 1) +
      (d₂.start % (d₂.numStates + 1)) < (d₁.numStates + 1) * (d₂.numStates + 1) :=
    hpair_lt hs1 hs2
  have hstart_eq : (d₁.product op d₂).toDFA.start =
      ⟨(d₁.start % (d₁.numStates + 1)) * (d₂.numStates + 1) + (d₂.start % (d₂.numStates + 1)), by
        simp only [DFAInstance.product, hQsub]; exact hst_lt⟩ := by
    ext
    simp only [DFAInstance.toDFA_start, DFAInstance.product, hQsub, Nat.mod_eq_of_lt hst_lt]
  have hcast_val : (w.map (Fin.cast hα.symm)).map Fin.val = w.map Fin.val := by
    rw [List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hev : (d₁.product op d₂).evalRaw (w.map Fin.val) =
      d₁.evalRaw (w.map Fin.val) * (d₂.numStates + 1) + d₂.evalRaw (w.map Fin.val) := by
    have h1 := (d₁.product op d₂).evalRaw_map_val w
    rw [← hcast_val, d₂.evalRaw_map_val, hcast_val, d₁.evalRaw_map_val]
    refine h1.trans ?_
    have hst_eq : (d₁.product op d₂).toDFA.start =
        ⟨d₁.toDFA.start.val * (d₂.numStates + 1) + d₂.toDFA.start.val, by
          simp only [DFAInstance.product, hQsub, DFAInstance.toDFA_start]; exact hst_lt⟩ :=
      hstart_eq.trans (Fin.ext (by simp [DFAInstance.toDFA_start]))
    rw [DFA.eval, DFA.eval, DFA.eval, hst_eq]
    exact hfold d₁.toDFA.start d₂.toDFA.start w
  have hev1 : d₁.evalRaw (w.map Fin.val) < d₁.numStates + 1 := by
    rw [d₁.evalRaw_map_val]; exact (d₁.toDFA.eval w).isLt
  have hev2 : d₂.evalRaw (w.map Fin.val) < d₂.numStates + 1 := by
    rw [← hcast_val, d₂.evalRaw_map_val]; exact (d₂.toDFA.eval _).isLt
  have hfin_lt : d₁.evalRaw (w.map Fin.val) * (d₂.numStates + 1) + d₂.evalRaw (w.map Fin.val) <
      (d₁.numStates + 1) * (d₂.numStates + 1) := hpair_lt hev1 hev2
  have hdiv : (d₁.evalRaw (w.map Fin.val) * (d₂.numStates + 1) + d₂.evalRaw (w.map Fin.val)) /
      (d₂.numStates + 1) = d₁.evalRaw (w.map Fin.val) := by
    rw [Nat.mul_comm, Nat.mul_add_div hQ₂, Nat.div_eq_of_lt hev2, Nat.add_zero]
  have hmod : (d₁.evalRaw (w.map Fin.val) * (d₂.numStates + 1) + d₂.evalRaw (w.map Fin.val)) %
      (d₂.numStates + 1) = d₂.evalRaw (w.map Fin.val) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hev2]
  rw [DFAInstance.acceptsRaw_eq, DFAInstance.acceptsRaw_eq, DFAInstance.acceptsRaw_eq, hev]
  simp only [DFAInstance.product]
  rw [List.getD_eq_getElem _ false (by simp [hfin_lt]), List.getElem_map, List.getElem_range,
    hdiv, hmod]

/-- `DFAInstance.product` is computable in polynomial time. -/
theorem computableInPolyTime_dfa_product (op : Bool → Bool → Bool) :
    ComputableInPolyTime (fun p : DFAInstance × DFAInstance => p.1.product op p.2)
      (encPair encDFA encDFA) encDFA := by
  unfold DFAInstance.product
  have ha : ComputableInPolyTime (fun p : DFAInstance × DFAInstance => p.1.alphaSize)
      (encPair encDFA encDFA) encUnary := computableInPolyTime_dfa_alphaSize.comp (fst _ _)
  have hQ₁ : ComputableInPolyTime (fun p : DFAInstance × DFAInstance => p.1.numStates + 1)
      (encPair encDFA encDFA) encUnary :=
    unary_add' (computableInPolyTime_dfa_numStates.comp (fst _ _)) (const 1)
  have hQ₂ : ComputableInPolyTime (fun p : DFAInstance × DFAInstance => p.2.numStates + 1)
      (encPair encDFA encDFA) encUnary :=
    unary_add' (computableInPolyTime_dfa_numStates.comp (snd _ _)) (const 1)
  have hQ : ComputableInPolyTime
      (fun p : DFAInstance × DFAInstance => (p.1.numStates + 1) * (p.2.numStates + 1))
      (encPair encDFA encDFA) encUnary := unary_mul' hQ₁ hQ₂
  have hnumStates := unary_sub' hQ (const 1)
  have hst : ComputableInPolyTime
      (fun p : DFAInstance × DFAInstance =>
        (p.1.start % (p.1.numStates + 1)) * (p.2.numStates + 1) +
          (p.2.start % (p.2.numStates + 1)))
      (encPair encDFA encDFA) encNat :=
    binary_add'
      (binary_mul.comp
        (pairEnc (binary_mod.comp
            (pairEnc (computableInPolyTime_dfa_start.comp (fst _ _))
              (unary_to_binary.comp hQ₁)))
          (unary_to_binary.comp hQ₂)))
      (binary_mod.comp
        (pairEnc (computableInPolyTime_dfa_start.comp (snd _ _)) (unary_to_binary.comp hQ₂)))
  have hop : ComputableInPolyTime (fun b : Bool × Bool => op b.1 b.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hacc : ComputableInPolyTime
      (fun p : DFAInstance × DFAInstance =>
        (List.range ((p.1.numStates + 1) * (p.2.numStates + 1))).map fun idx =>
          op (p.1.accept.getD (idx / (p.2.numStates + 1)) false)
            (p.2.accept.getD (idx % (p.2.numStates + 1)) false))
      (encPair encDFA encDFA) encBits := by
    refine mapToBitsWithInput (ComputableInPolyTime.range.comp hQ) ?_
    have hq2 : ComputableInPolyTime
        (fun x : (DFAInstance × DFAInstance) × ℕ => x.1.2.numStates + 1)
        (encPair (encPair encDFA encDFA) encUnary) encUnary := hQ₂.comp (fst _ _)
    have hb1 : ComputableInPolyTime
        (fun x : (DFAInstance × DFAInstance) × ℕ =>
          x.1.1.accept.getD (x.2 / (x.1.2.numStates + 1)) false)
        (encPair (encPair encDFA encDFA) encUnary) encBool :=
      bitsGetDWithInput (computableInPolyTime_dfa_accept.comp (fst _ _).fst')
        (unary_div' (snd _ _) hq2) false
    have hb2 : ComputableInPolyTime
        (fun x : (DFAInstance × DFAInstance) × ℕ =>
          x.1.2.accept.getD (x.2 % (x.1.2.numStates + 1)) false)
        (encPair (encPair encDFA encDFA) encUnary) encBool :=
      bitsGetDWithInput (computableInPolyTime_dfa_accept.comp (fst _ _).snd')
        (unary_mod' (snd _ _) hq2) false
    exact hop.comp (pairEnc hb1 hb2)
  have htr : ComputableInPolyTime
      (fun p : DFAInstance × DFAInstance =>
        (List.range ((p.1.numStates + 1) * (p.2.numStates + 1))).map fun idx =>
          (List.range p.1.alphaSize).map fun a =>
            p.1.stepVal (idx / (p.2.numStates + 1)) a * (p.2.numStates + 1) +
              p.2.stepVal (idx % (p.2.numStates + 1)) a)
      (encPair encDFA encDFA) (encList (encList encNat)) := by
    have hrQ : ComputableInPolyTime
        (fun p : DFAInstance × DFAInstance =>
          List.range ((p.1.numStates + 1) * (p.2.numStates + 1)))
        (encPair encDFA encDFA) (encList encUnary) := ComputableInPolyTime.range.comp hQ
    refine mapWith
      (f := fun p : (DFAInstance × DFAInstance) × ℕ =>
        (List.range p.1.1.alphaSize).map fun a =>
          p.1.1.stepVal (p.2 / (p.1.2.numStates + 1)) a * (p.1.2.numStates + 1) +
            p.1.2.stepVal (p.2 % (p.1.2.numStates + 1)) a)
      (par := id) ?_ id' hrQ
    have hrA : ComputableInPolyTime
        (fun x : (DFAInstance × DFAInstance) × ℕ => List.range x.1.1.alphaSize)
        (encPair (encPair encDFA encDFA) encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (ha.comp (fst _ _))
    refine mapWith
      (f := fun x : ((DFAInstance × DFAInstance) × ℕ) × ℕ =>
        x.1.1.1.stepVal (x.1.2 / (x.1.1.2.numStates + 1)) x.2 * (x.1.1.2.numStates + 1) +
          x.1.1.2.stepVal (x.1.2 % (x.1.1.2.numStates + 1)) x.2)
      (par := id) ?_ id' hrA
    let encX := encPair (encPair (encPair encDFA encDFA) encUnary) encUnary
    have hq2 : ComputableInPolyTime
        (fun x : ((DFAInstance × DFAInstance) × ℕ) × ℕ => x.1.1.2.numStates + 1) encX encUnary :=
      hQ₂.comp (fst _ _).fst'
    have hs1 : ComputableInPolyTime
        (fun x : ((DFAInstance × DFAInstance) × ℕ) × ℕ =>
          x.1.1.1.stepVal (x.1.2 / (x.1.1.2.numStates + 1)) x.2) encX encNat :=
      computableInPolyTime_dfa_stepVal.comp
        (pairEnc (pairEnc (fst _ _).fst'.fst' (unary_div' (fst _ _).snd' hq2)) (snd _ _))
    have hs2 : ComputableInPolyTime
        (fun x : ((DFAInstance × DFAInstance) × ℕ) × ℕ =>
          x.1.1.2.stepVal (x.1.2 % (x.1.1.2.numStates + 1)) x.2) encX encNat :=
      computableInPolyTime_dfa_stepVal.comp
        (pairEnc (pairEnc (fst _ _).fst'.snd' (unary_mod' (fst _ _).snd' hq2)) (snd _ _))
    exact binary_add' (binary_mul.comp (pairEnc hs1 (unary_to_binary.comp hq2))) hs2
  exact computableInPolyTime_dfa_mk ha hnumStates hst hacc htr

/-- The `(a + 2)`-state DFA `s_Σ` recognizing `{w ∈ (Fin a)* | |w| = a}` (`main.tex:156-158`). -/
@[expose] def lengthEqDFA (a : ℕ) : DFAInstance where
  alphaSize := a
  numStates := a + 1
  start := 0
  accept := (List.range (a + 2)).map (· == a)
  trans := (List.range (a + 2)).map fun q => List.replicate a (min (a + 1) (q + 1))

/-- `(lengthEqDFA a).language` is exact `{w : List (Fin a) | w.length = a}`. -/
theorem lengthEqDFA_language (a : ℕ) :
    (lengthEqDFA a).language = {w : List (Fin a) | w.length = a} := by
  have hev : ∀ (s : Fin (a + 2)) (u : List (Fin a)),
      ((lengthEqDFA a).toDFA.evalFrom s u).val = min (a + 1) (s.val + u.length) := by
    intro s u
    induction u generalizing s with
    | nil =>
      have hnil : ((lengthEqDFA a).toDFA.evalFrom s []).val = s.val := rfl
      have hmin : s.val = min (a + 1) (s.val + ([] : List (Fin a)).length) := by
        simp only [List.length_nil, Nat.add_zero]
        exact (Nat.min_eq_right (by omega)).symm
      exact hnil.trans hmin
    | cons c u ih =>
      have hstep : (lengthEqDFA a).stepVal s.val c.val = min (a + 1) (s.val + 1) := by
        rw [DFAInstance.stepVal_eq]
        simp only [lengthEqDFA]
        rw [List.getD_eq_getElem _ [] (by simp), List.getElem_map, List.getElem_range,
          List.getD_eq_getElem _ 0 (by simp [c.isLt]), List.getElem_replicate]
        exact Nat.mod_eq_of_lt (by omega)
      have hnext : ((lengthEqDFA a).toDFA.step s c).val = min (a + 1) (s.val + 1) :=
        (congrArg Fin.val ((lengthEqDFA a).toDFA_step s c)).trans hstep
      have hcons := DFA.evalFrom_cons (lengthEqDFA a).toDFA s c u
      have hval := (congrArg Fin.val hcons).trans (ih ((lengthEqDFA a).toDFA.step s c))
      exact hval.trans (by rw [hnext, List.length_cons]; omega)
  refine Set.ext fun (w : List (Fin a)) => ?_
  refine ((lengthEqDFA a).acceptsRaw_eq_true_iff w).symm.trans ?_
  have hst : (lengthEqDFA a).toDFA.start = ⟨0, by simp only [lengthEqDFA]; omega⟩ := by
    ext; simp [DFAInstance.toDFA_start, lengthEqDFA]
  have heval : (lengthEqDFA a).evalRaw (w.map Fin.val) = min (a + 1) w.length := by
    have h1 := (lengthEqDFA a).evalRaw_map_val w
    have h2 : ((lengthEqDFA a).toDFA.eval w).val =
        ((lengthEqDFA a).toDFA.evalFrom ⟨0, by simp only [lengthEqDFA]; omega⟩ w).val :=
      congrArg (fun s => ((lengthEqDFA a).toDFA.evalFrom s w).val) hst
    exact h1.trans (h2.trans ((hev ⟨0, by omega⟩ w).trans (by dsimp; rw [Nat.zero_add])))
  have hacc : (lengthEqDFA a).acceptsRaw (w.map Fin.val) = decide (min (a + 1) w.length = a) := by
    rw [DFAInstance.acceptsRaw_eq, heval]
    simp only [lengthEqDFA]
    rw [List.getD_eq_getElem _ false (by simp), List.getElem_map, List.getElem_range]
    rfl
  refine (congrArg (· = true) hacc).to_iff.trans ?_
  simp only [decide_eq_true_eq]
  change min (a + 1) w.length = a ↔ w.length = a
  omega

/-- `lengthEqDFA` is computable in polynomial time from unary `a`. -/
@[fun_prop]
theorem computableInPolyTime_lengthEqDFA :
    ComputableInPolyTime lengthEqDFA encUnary encDFA := by
  unfold lengthEqDFA
  have ha2 : ComputableInPolyTime (fun a : ℕ => a + 2) encUnary encUnary :=
    unary_add' id' (const 2)
  have hacc : ComputableInPolyTime (fun a : ℕ => (List.range (a + 2)).map (· == a))
      encUnary encBits :=
    mapToBitsWithInput (ComputableInPolyTime.range.comp ha2) (unary_beq (snd _ _) (fst _ _))
  have htr : ComputableInPolyTime
      (fun a : ℕ => (List.range (a + 2)).map fun q => List.replicate a (min (a + 1) (q + 1)))
      encUnary (encList (encList encNat)) := by
    have hra2 : ComputableInPolyTime (fun a : ℕ => List.range (a + 2))
        encUnary (encList encUnary) := ComputableInPolyTime.range.comp ha2
    refine mapWith (f := fun p : ℕ × ℕ => List.replicate p.1 (min (p.1 + 1) (p.2 + 1)))
      (par := id) ?_ id' hra2
    have hval : ComputableInPolyTime (fun p : ℕ × ℕ => min (p.1 + 1) (p.2 + 1))
        (encPair encUnary encUnary) encNat :=
      unary_to_binary.comp
        (unary_min.comp (pairEnc (unary_add' (fst _ _) (const 1)) (unary_add' (snd _ _) (const 1))))
    exact ComputableInPolyTime.replicate (fst _ _) hval
  exact computableInPolyTime_dfa_mk id' (unary_add' id' (const 1)) (const 0) hacc htr

/-- Intersect a DFA `d` with `{w | |w| = |Σ|}`, yielding a finite-language DFA
(`main.tex:160-170`). -/
@[expose] def restrictToAlphaLen (d : DFAInstance) : DFAInstance :=
  d.product and (lengthEqDFA d.alphaSize)

/-- `(restrictToAlphaLen d).language` is `d.language ∩ {w | w.length = d.alphaSize}`. -/
theorem restrictToAlphaLen_language (d : DFAInstance) :
    (restrictToAlphaLen d).language =
      d.language ∩ {w : List (Fin d.alphaSize) | w.length = d.alphaSize} := by
  refine Set.ext fun (w : List (Fin d.alphaSize)) => ?_
  refine ((restrictToAlphaLen d).acceptsRaw_eq_true_iff w).symm.trans ?_
  have hprod := DFAInstance.product_acceptsRaw and d (lengthEqDFA d.alphaSize) rfl w
  have h1 : (d.product and (lengthEqDFA d.alphaSize)).acceptsRaw (w.map Fin.val) = true ↔
      d.acceptsRaw (w.map Fin.val) = true ∧
        (lengthEqDFA d.alphaSize).acceptsRaw (w.map Fin.val) = true := by
    rw [hprod, Bool.and_eq_true]
  refine h1.trans (and_congr (d.acceptsRaw_eq_true_iff w) ?_)
  exact ((lengthEqDFA d.alphaSize).acceptsRaw_eq_true_iff w).trans
    (by rw [lengthEqDFA_language]; rfl)

/-- `(restrictToAlphaLen d).language` is always finite (`main.tex:168-169`). -/
theorem restrictToAlphaLen_finite (d : DFAInstance) :
    (restrictToAlphaLen d).language.Finite := by
  rw [restrictToAlphaLen_language]
  have hfin : {w : List (Fin d.alphaSize) | w.length = d.alphaSize}.Finite := by
    have heq : {w : List (Fin d.alphaSize) | w.length = d.alphaSize} =
        Set.range (fun f : Fin d.alphaSize → Fin d.alphaSize => List.ofFn f) := by
      ext w
      constructor
      · intro hw
        rw [Set.mem_ofPred_eq] at hw
        refine ⟨fun i => w[i.val]'(by omega), ?_⟩
        apply List.ext_getElem (by simp [hw])
        intro i _ _; simp
      · rintro ⟨f, rfl⟩; simp
    rw [heq]
    exact Set.finite_range _
  exact hfin.subset Set.inter_subset_right

/-- `restrictToAlphaLen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_restrictToAlphaLen :
    ComputableInPolyTime restrictToAlphaLen encDFA encDFA :=
  (computableInPolyTime_dfa_product and).comp
    (pairEnc id' (computableInPolyTime_lengthEqDFA.comp computableInPolyTime_dfa_alphaSize))

/-- `restrictToAlphaLen d` contains a pangram iff `d` contains a perfect pangram. -/
theorem restrictToAlphaLen_mem_pangram_iff (d : DFAInstance) :
    restrictToAlphaLen d ∈ DFAPangram ↔ d ∈ DFAPerfectPangram := by
  rw [mem_dfaPangram_iff, mem_dfaPerfectPangram_iff]
  change ((restrictToAlphaLen d).language ∩ pangramLanguage (Fin d.alphaSize)).Nonempty ↔ _
  rw [restrictToAlphaLen_language]
  constructor
  · rintro ⟨w, ⟨hwL, hwLen⟩, hwP⟩
    have hwLen' : w.length = d.alphaSize := hwLen
    exact ⟨w, hwL, mem_perfectPangramLanguage_iff_pangram_and_length.mpr
      ⟨hwP, hwLen'.trans (Fintype.card_fin d.alphaSize).symm⟩⟩
  · rintro ⟨w, hwL, hwE⟩
    obtain ⟨hwP, hwLen⟩ := mem_perfectPangramLanguage_iff_pangram_and_length.mp hwE
    exact ⟨w, ⟨hwL, by simpa using hwLen⟩, hwP⟩

/-- `restrictToAlphaLen d` contains a perfect pangram iff `d` contains a perfect pangram. -/
theorem restrictToAlphaLen_mem_perfectPangram_iff (d : DFAInstance) :
    restrictToAlphaLen d ∈ DFAPerfectPangram ↔ d ∈ DFAPerfectPangram := by
  rw [mem_dfaPerfectPangram_iff, mem_dfaPerfectPangram_iff]
  change ((restrictToAlphaLen d).language ∩ perfectPangramLanguage (Fin d.alphaSize)).Nonempty ↔ _
  rw [restrictToAlphaLen_language]
  constructor
  · rintro ⟨w, ⟨hwL, _⟩, hwE⟩
    exact ⟨w, hwL, hwE⟩
  · rintro ⟨w, hwL, hwE⟩
    exact ⟨w, ⟨hwL, by simpa using length_eq_card_of_mem_perfectPangramLanguage hwE⟩, hwE⟩

/-- **Theorem 3.2 (`thm:dfa-p-nph`, `main.tex:150-152`)**: the pangram problem for `DFA` is
`NP`-hard. -/
theorem dfaPangram_npHard :
    NPHard encDFA DFAPangram :=
  dfaPerfectPangram_npHard.trans
    ⟨restrictToAlphaLen, computableInPolyTime_restrictToAlphaLen,
      fun d => (restrictToAlphaLen_mem_pangram_iff d).symm⟩

/-- **Proposition 3.3 (perfect pangram part, `main.tex:172-175`)**: the perfect pangram problem
is `NP`-hard for `FinDFA`. -/
theorem finDFAPerfectPangram_npHard :
    NPHard encFinDFA FinDFAPerfectPangram :=
  dfaPerfectPangram_npHard.trans
    ⟨fun d => ⟨restrictToAlphaLen d, restrictToAlphaLen_finite d⟩,
      computableInPolyTime_finDFA_mk computableInPolyTime_restrictToAlphaLen
        restrictToAlphaLen_finite,
      fun d => by
        rw [mem_finDFAPerfectPangram_iff]
        exact (restrictToAlphaLen_mem_perfectPangram_iff d).symm⟩

/-- **Proposition 3.3 (pangram part, `main.tex:172-175`)**: the pangram problem is `NP`-hard for
`FinDFA`. -/
theorem finDFAPangram_npHard :
    NPHard encFinDFA FinDFAPangram :=
  dfaPerfectPangram_npHard.trans
    ⟨fun d => ⟨restrictToAlphaLen d, restrictToAlphaLen_finite d⟩,
      computableInPolyTime_finDFA_mk computableInPolyTime_restrictToAlphaLen
        restrictToAlphaLen_finite,
      fun d => by
        rw [mem_finDFAPangram_iff]
        exact (restrictToAlphaLen_mem_pangram_iff d).symm⟩

/-- `DFAInstance.complement` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dfa_complement :
    ComputableInPolyTime DFAInstance.complement encDFA encDFA := by
  have hacc : ComputableInPolyTime
      (fun d : DFAInstance =>
        (List.range (d.numStates + 1)).map fun q => !(d.accept.getD q false))
      encDFA encBits :=
    mapToBitsWithInput
      (ComputableInPolyTime.range.comp (unary_add' computableInPolyTime_dfa_numStates (const 1)))
      (bool_not.comp (bitsGetDWithInput (computableInPolyTime_dfa_accept.comp (fst _ _))
        (snd _ _) false))
  exact (computableInPolyTime_dfa_mk computableInPolyTime_dfa_alphaSize
    computableInPolyTime_dfa_numStates computableInPolyTime_dfa_start hacc
    computableInPolyTime_dfa_trans).of_enc_eq fun _ => rfl

/-- Union a DFA `d` with `{w | |w| ≠ |Σ|}`, yielding a cofinite-language DFA
(`main.tex:189-195`). -/
@[expose] def extendOutsideAlphaLen (d : DFAInstance) : DFAInstance :=
  d.product or (lengthEqDFA d.alphaSize).complement

/-- `(extendOutsideAlphaLen d).language` is `d.language ∪ {w | w.length ≠ d.alphaSize}`. -/
theorem extendOutsideAlphaLen_language (d : DFAInstance) :
    (extendOutsideAlphaLen d).language =
      d.language ∪ {w : List (Fin d.alphaSize) | w.length ≠ d.alphaSize} := by
  refine Set.ext fun (w : List (Fin d.alphaSize)) => ?_
  refine ((extendOutsideAlphaLen d).acceptsRaw_eq_true_iff w).symm.trans ?_
  have hprod := DFAInstance.product_acceptsRaw or d (lengthEqDFA d.alphaSize).complement rfl w
  have h1 : (d.product or (lengthEqDFA d.alphaSize).complement).acceptsRaw (w.map Fin.val) = true ↔
      d.acceptsRaw (w.map Fin.val) = true ∨
        (lengthEqDFA d.alphaSize).complement.acceptsRaw (w.map Fin.val) = true := by
    rw [hprod, Bool.or_eq_true]
  refine h1.trans (or_congr (d.acceptsRaw_eq_true_iff w) ?_)
  exact ((lengthEqDFA d.alphaSize).complement.acceptsRaw_eq_true_iff w).trans
    (by rw [DFAInstance.complement_language, lengthEqDFA_language]; rfl)

/-- `(extendOutsideAlphaLen d).languageᶜ` is always finite (`main.tex:194`). -/
theorem extendOutsideAlphaLen_cofinite (d : DFAInstance) :
    (extendOutsideAlphaLen d).languageᶜ.Finite := by
  rw [extendOutsideAlphaLen_language]
  have hsub : (d.language ∪ {w : List (Fin d.alphaSize) | w.length ≠ d.alphaSize})ᶜ ⊆
      {w : List (Fin d.alphaSize) | w.length = d.alphaSize} := by
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hw
    exact hw.2
  have hfin : {w : List (Fin d.alphaSize) | w.length = d.alphaSize}.Finite := by
    have heq : {w : List (Fin d.alphaSize) | w.length = d.alphaSize} =
        Set.range (fun f : Fin d.alphaSize → Fin d.alphaSize => List.ofFn f) := by
      ext w
      constructor
      · intro hw
        rw [Set.mem_ofPred_eq] at hw
        refine ⟨fun i => w[i.val]'(by omega), ?_⟩
        apply List.ext_getElem (by simp [hw])
        intro i _ _; simp
      · rintro ⟨f, rfl⟩; simp
    rw [heq]
    exact Set.finite_range _
  exact hfin.subset hsub

/-- `extendOutsideAlphaLen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_extendOutsideAlphaLen :
    ComputableInPolyTime extendOutsideAlphaLen encDFA encDFA :=
  (computableInPolyTime_dfa_product or).comp
    (pairEnc id' (computableInPolyTime_dfa_complement.comp
      (computableInPolyTime_lengthEqDFA.comp computableInPolyTime_dfa_alphaSize)))

/-- `extendOutsideAlphaLen d` contains a perfect pangram iff `d` contains a perfect pangram
(`main.tex:193`). -/
theorem extendOutsideAlphaLen_mem_perfectPangram_iff (d : DFAInstance) :
    extendOutsideAlphaLen d ∈ DFAPerfectPangram ↔ d ∈ DFAPerfectPangram := by
  rw [mem_dfaPerfectPangram_iff, mem_dfaPerfectPangram_iff]
  change ((extendOutsideAlphaLen d).language ∩
      perfectPangramLanguage (Fin d.alphaSize)).Nonempty ↔ _
  rw [extendOutsideAlphaLen_language]
  constructor
  · rintro ⟨w, hwL | hwNe, hwE⟩
    · exact ⟨w, hwL, hwE⟩
    · exact absurd (by simpa using length_eq_card_of_mem_perfectPangramLanguage hwE) hwNe
  · rintro ⟨w, hwL, hwE⟩
    exact ⟨w, Or.inl hwL, hwE⟩

/-- **Proposition 3.4 (`main.tex:183-186`)**: the perfect pangram problem is `NP`-hard for
`CofinDFA`. -/
theorem cofinDFAPerfectPangram_npHard :
    NPHard encCofinDFA CofinDFAPerfectPangram :=
  dfaPerfectPangram_npHard.trans
    ⟨fun d => ⟨extendOutsideAlphaLen d, extendOutsideAlphaLen_cofinite d⟩,
      computableInPolyTime_cofinDFA_mk computableInPolyTime_extendOutsideAlphaLen
        extendOutsideAlphaLen_cofinite,
      fun d => by
        rw [mem_cofinDFAPerfectPangram_iff]
        exact (extendOutsideAlphaLen_mem_perfectPangram_iff d).symm⟩

/-- Remark (`main.tex:180-181`): over any nonempty alphabet, every cofinite DFA trivially
contains a pangram. -/
theorem cofinDFAPangram_of_pos (d : CofinDFA) (hpos : 0 < d.val.alphaSize) :
    d ∈ CofinDFAPangram := by
  rw [mem_cofinDFAPangram_iff, mem_dfaPangram_iff]
  have : Nonempty (Fin d.val.alphaSize) := ⟨⟨0, hpos⟩⟩
  exact cofinite_inter_pangramLanguage_nonempty d.property

/-! ### Corollary 3.7: `NP`-Completeness across `FinDFA`, `CofinDFA`, `DFA`, `NFA`, `CFG` -/

/-- `NFA` perfect pangram reduces in polynomial time to `CFG` perfect pangram. -/
theorem polyTimeReducible_nfaPerfectPangram_cfg :
    PolyTimeReducible encNFA encCFG NFAPerfectPangram CFGPerfectPangram :=
  ⟨NFAInstance.toCFGInstance, computableInPolyTime_nfa_toCFGInstance, fun n => by
    rw [mem_nfaPerfectPangram_iff, mem_cfgPerfectPangram_iff]
    change (n.language ∩ perfectPangramLanguage (Fin n.alphaSize)).Nonempty ↔
      (n.toCFGInstance.language ∩ perfectPangramLanguage (Fin n.alphaSize)).Nonempty
    rw [n.toCFGInstance_language]
    rfl⟩

/-- `NFA` pangram reduces in polynomial time to `CFG` pangram. -/
theorem polyTimeReducible_nfaPangram_cfg :
    PolyTimeReducible encNFA encCFG NFAPangram CFGPangram :=
  ⟨NFAInstance.toCFGInstance, computableInPolyTime_nfa_toCFGInstance, fun n => by
    rw [mem_nfaPangram_iff, mem_cfgPangram_iff]
    change (n.language ∩ pangramLanguage (Fin n.alphaSize)).Nonempty ↔
      (n.toCFGInstance.language ∩ pangramLanguage (Fin n.alphaSize)).Nonempty
    rw [n.toCFGInstance_language]
    rfl⟩

/-- `DFA` perfect pangram reduces in polynomial time to `NFA` perfect pangram. -/
theorem polyTimeReducible_dfaPerfectPangram_nfa :
    PolyTimeReducible encDFA encNFA DFAPerfectPangram NFAPerfectPangram :=
  ⟨DFAInstance.toNFAInstance, computableInPolyTime_dfa_toNFAInstance, fun d => by
    rw [mem_dfaPerfectPangram_iff, mem_nfaPerfectPangram_iff]
    change (d.language ∩ perfectPangramLanguage (Fin d.alphaSize)).Nonempty ↔
      (d.toNFAInstance.language ∩ perfectPangramLanguage (Fin d.alphaSize)).Nonempty
    rw [d.toNFAInstance_language]
    rfl⟩

/-- `DFA` pangram reduces in polynomial time to `NFA` pangram. -/
theorem polyTimeReducible_dfaPangram_nfa :
    PolyTimeReducible encDFA encNFA DFAPangram NFAPangram :=
  ⟨DFAInstance.toNFAInstance, computableInPolyTime_dfa_toNFAInstance, fun d => by
    rw [mem_dfaPangram_iff, mem_nfaPangram_iff]
    change (d.language ∩ pangramLanguage (Fin d.alphaSize)).Nonempty ↔
      (d.toNFAInstance.language ∩ pangramLanguage (Fin d.alphaSize)).Nonempty
    rw [d.toNFAInstance_language]
    rfl⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Perfect pangram problem is `NP`-complete for
`CFG`. -/
theorem cfgPerfectPangram_npComplete :
    NPComplete encCFG CFGPerfectPangram :=
  ⟨cfgPerfectPangram_mem_NP,
    dfaPerfectPangram_npHard.trans
      (polyTimeReducible_dfaPerfectPangram_nfa.trans polyTimeReducible_nfaPerfectPangram_cfg)⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Perfect pangram problem is `NP`-complete for
`NFA`. -/
theorem nfaPerfectPangram_npComplete :
    NPComplete encNFA NFAPerfectPangram :=
  ⟨polyTimeReducible_nfaPerfectPangram_cfg.mem_NP cfgPerfectPangram_mem_NP,
    dfaPerfectPangram_npHard.trans polyTimeReducible_dfaPerfectPangram_nfa⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Perfect pangram problem is `NP`-complete for
`DFA`. -/
theorem dfaPerfectPangram_npComplete :
    NPComplete encDFA DFAPerfectPangram :=
  ⟨polyTimeReducible_dfaPerfectPangram_nfa.mem_NP nfaPerfectPangram_npComplete.1,
    dfaPerfectPangram_npHard⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Perfect pangram problem is `NP`-complete for
`FinDFA`. -/
theorem finDFAPerfectPangram_npComplete :
    NPComplete encFinDFA FinDFAPerfectPangram :=
  ⟨PolyTimeReducible.mem_NP
      ⟨Subtype.val, computableInPolyTime_finDFA_val,
        fun d => by rw [mem_finDFAPerfectPangram_iff, mem_dfaPerfectPangram_iff]⟩
      dfaPerfectPangram_npComplete.1,
    finDFAPerfectPangram_npHard⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Perfect pangram problem is `NP`-complete for
`CofinDFA`. -/
theorem cofinDFAPerfectPangram_npComplete :
    NPComplete encCofinDFA CofinDFAPerfectPangram :=
  ⟨PolyTimeReducible.mem_NP
      ⟨Subtype.val, computableInPolyTime_cofinDFA_val,
        fun d => by rw [mem_cofinDFAPerfectPangram_iff, mem_dfaPerfectPangram_iff]⟩
      dfaPerfectPangram_npComplete.1,
    cofinDFAPerfectPangram_npHard⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Pangram problem is `NP`-complete for `CFG`. -/
theorem cfgPangram_npComplete :
    NPComplete encCFG CFGPangram :=
  ⟨cfgPangram_mem_NP,
    dfaPangram_npHard.trans
      (polyTimeReducible_dfaPangram_nfa.trans polyTimeReducible_nfaPangram_cfg)⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Pangram problem is `NP`-complete for `NFA`. -/
theorem nfaPangram_npComplete :
    NPComplete encNFA NFAPangram :=
  ⟨polyTimeReducible_nfaPangram_cfg.mem_NP cfgPangram_mem_NP,
    dfaPangram_npHard.trans polyTimeReducible_dfaPangram_nfa⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Pangram problem is `NP`-complete for `DFA`. -/
theorem dfaPangram_npComplete :
    NPComplete encDFA DFAPangram :=
  ⟨polyTimeReducible_dfaPangram_nfa.mem_NP nfaPangram_npComplete.1, dfaPangram_npHard⟩

/-- **Corollary 3.7 (`main.tex:253-258`)**: Pangram problem is `NP`-complete for `FinDFA`. -/
theorem finDFAPangram_npComplete :
    NPComplete encFinDFA FinDFAPangram :=
  ⟨PolyTimeReducible.mem_NP
      ⟨Subtype.val, computableInPolyTime_finDFA_val,
        fun d => by rw [mem_finDFAPangram_iff, mem_dfaPangram_iff]⟩
      dfaPangram_npComplete.1,
    finDFAPangram_npHard⟩

end Papers.arxiv_1512_08168
